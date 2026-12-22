import Trjitt.AxiomGate

/-!
# AVX-512 (`EVEX`) `ZMM` + opmask encoder (`Trjitt.Emit.X64Avx512Encoder`)

Byte encoder for the 512-bit `EVEX` instructions and `VEX` opmask (`k0..k7`) instructions that
the 8-lane lockstep sBPF backend (`Trjitt.Backend.X64Simd8Emit`) emits.

* An instruction is an `EvexOp` descriptor (opcode map, SIMD prefix, `W`, opcode, vector length,
  `disp8*N` scales) plus operands; `evexRR` / `evexRM` (and the `…I` immediate forms) push its
  bytes onto a `ByteArray`.
* Register numbers are `Nat` (`zmm0..zmm31`, `k0..k7`, GPR `0..15`).
* Memory operands use Intel's compressed `disp8*N` when the displacement is a multiple of the
  operand's tuple size `N` and the quotient fits a signed byte, as `llvm-mc` does.

`tests/avx512_encoder_llvm_mc.py` compares every instruction form here, over operand sweeps,
byte for byte with `llvm-mc`. The theorems below state what holds for all operands: prefix bytes
stay in byte range, the `EVEX` fields decode back to the operands (so the encoding is injective),
instruction lengths, and exactness of the compressed displacement.
-/

namespace Trjitt.Emit.X64Avx512Encoder

/-! ## 1. Descriptors -/

/-- SIMD prefix selector (`EVEX.pp` / `VEX.pp`). -/
inductive Pp where
  | none | p66 | pF3 | pF2
  deriving Repr, DecidableEq, Inhabited

def Pp.code : Pp → Nat
  | .none => 0 | .p66 => 1 | .pF3 => 2 | .pF2 => 3

/-- Opcode map (`EVEX.mmm`). -/
inductive OpMap where
  | m0F | m0F38 | m0F3A
  deriving Repr, DecidableEq, Inhabited

def OpMap.code : OpMap → Nat
  | .m0F => 1 | .m0F38 => 2 | .m0F3A => 3

/-- Vector length (`EVEX.L'L`). -/
inductive VecLen where
  | v128 | v256 | v512
  deriving Repr, DecidableEq, Inhabited

def VecLen.code : VecLen → Nat
  | .v128 => 0 | .v256 => 1 | .v512 => 2

/-- Static part of an `EVEX` instruction. `n` is the `disp8*N` scale of a full memory operand,
    `nb` the scale under embedded broadcast. -/
structure EvexOp where
  map : OpMap
  pp  : Pp
  w   : Bool
  opc : Nat
  len : VecLen := .v512
  n   : Nat := 64
  nb  : Nat := 8
  deriving Repr, Inhabited

/-- Memory operand `[base + index * 2^scale + disp]`. `index` is a GPR, or a vector register
    (`0..31`) for the `VSIB` gather and scatter forms. -/
structure Mem where
  base  : Nat
  disp  : Int := 0
  index : Option Nat := none
  scale : Nat := 0
  deriving Repr, Inhabited

/-! ## 2. Prefix and ModRM bytes -/

/-- `EVEX` payload byte 0: `R̄ X̄ B̄ R̄' 0 m m m`. -/
def evexP0 (op : EvexOp) (reg x b : Nat) : Nat :=
  (reg / 8 + 1) % 2 * 128 + (x + 1) % 2 * 64 + (b + 1) % 2 * 32 + (reg / 16 + 1) % 2 * 16 +
    op.map.code

/-- `EVEX` payload byte 1: `W v̄v̄v̄v̄ 1 p p`. -/
def evexP1 (op : EvexOp) (v : Nat) : Nat :=
  (if op.w then 128 else 0) + (15 - v % 16) * 8 + 4 + op.pp.code

/-- `EVEX` payload byte 2: `z L'L b V̄' a a a`. -/
def evexP2 (op : EvexOp) (v k : Nat) (z bc : Bool) : Nat :=
  (if z then 128 else 0) + op.len.code * 32 + (if bc then 16 else 0) + (v / 16 + 1) % 2 * 8 +
    k % 8

def modrm (md reg rm : Nat) : Nat :=
  md % 4 * 64 + reg % 8 * 8 + rm % 8

def sib (scale index base : Nat) : Nat :=
  scale % 4 * 64 + index % 8 * 8 + base % 8

@[inline] def push (b : ByteArray) (n : Nat) : ByteArray := b.push n.toUInt8

def pushLe32 (b : ByteArray) (n : Nat) : ByteArray :=
  push (push (push (push b n) (n / 256)) (n / 65536)) (n / 16777216)

/-- How a displacement is encoded. -/
inductive DispMode where
  | d0
  | d8 (q : Int)
  | d32
  deriving Repr, DecidableEq

/-- Displacement mode for tuple size `n`: none, compressed `disp8*N`, or `disp32`. -/
def Mem.dispMode (m : Mem) (n : Nat) : DispMode :=
  if m.disp = 0 ∧ m.base % 8 ≠ 5 then .d0
  else if m.disp % (n : Int) = 0 ∧ -128 ≤ m.disp / (n : Int) ∧ m.disp / (n : Int) ≤ 127 then
    .d8 (m.disp / (n : Int))
  else .d32

def Mem.needsSib (m : Mem) : Bool :=
  m.index.isSome || m.base % 8 == 4

/-- ModRM, optional SIB, and displacement for register field `reg` and memory operand `m`. -/
def pushModrmMem (b : ByteArray) (reg : Nat) (m : Mem) (n : Nat) : ByteArray :=
  let rm := if m.needsSib then 4 else m.base % 8
  let head (md : Nat) : ByteArray :=
    let b := push b (modrm md reg rm)
    if m.needsSib then push b (sib m.scale (m.index.getD 4) m.base) else b
  match m.dispMode n with
  | .d0 => head 0
  | .d8 q => push (head 1) (q % 256).toNat
  | .d32 => pushLe32 (head 2) (m.disp % 4294967296).toNat

def Mem.x (m : Mem) : Nat := (m.index.getD 0) / 8

/-! ## 3. `EVEX` instruction forms -/

/-- Register-register form: `reg` in `ModRM.reg`, `v` in `EVEX.vvvv`, `rm` in `ModRM.rm`. -/
def evexRR (op : EvexOp) (b : ByteArray) (reg v rm : Nat) (k : Nat := 0) (z : Bool := false) :
    ByteArray :=
  push (push (push (push (push (push b 0x62) (evexP0 op reg (rm / 16) (rm / 8)))
    (evexP1 op v)) (evexP2 op v k z false)) op.opc) (modrm 3 reg rm)

/-- Register-memory form. `bc` selects embedded broadcast. -/
def evexRM (op : EvexOp) (b : ByteArray) (reg v : Nat) (m : Mem) (k : Nat := 0)
    (z : Bool := false) (bc : Bool := false) : ByteArray :=
  pushModrmMem
    (push (push (push (push (push b 0x62) (evexP0 op reg m.x (m.base / 8)))
      (evexP1 op v)) (evexP2 op v k z bc)) op.opc)
    reg m (if bc then op.nb else op.n)

def evexRRI (op : EvexOp) (b : ByteArray) (reg v rm imm : Nat) (k : Nat := 0)
    (z : Bool := false) : ByteArray :=
  push (evexRR op b reg v rm k z) imm

def evexRMI (op : EvexOp) (b : ByteArray) (reg v : Nat) (m : Mem) (imm : Nat) (k : Nat := 0)
    (z : Bool := false) (bc : Bool := false) : ByteArray :=
  push (evexRM op b reg v m k z bc) imm

/-- `VSIB` form (`vpgatherqq` / `vpscatterqq`): the index register's bit 4 goes in `EVEX.V'`. -/
def evexVsib (op : EvexOp) (b : ByteArray) (reg : Nat) (m : Mem) (k : Nat) : ByteArray :=
  evexRM op b reg ((m.index.getD 0) / 16 % 2 * 16) m k

/-! ## 4. `VEX` opmask instruction forms (map `0F`) -/

/-- `VEX` prefix for map `0F`: two bytes when `W = 0` and `X = B = 0`, else three. -/
def pushVex (b : ByteArray) (pp : Pp) (w l : Bool) (reg v x bx : Nat) : ByteArray :=
  let lo := (15 - v % 16) * 8 + (if l then 4 else 0) + pp.code
  if !w && x % 2 == 0 && bx % 2 == 0 then
    push (push b 0xC5) ((reg / 8 + 1) % 2 * 128 + lo)
  else
    push (push (push b 0xC4)
      ((reg / 8 + 1) % 2 * 128 + (x + 1) % 2 * 64 + (bx + 1) % 2 * 32 + 1))
      ((if w then 128 else 0) + lo)

/-- Static part of an opmask instruction. -/
structure KOp where
  pp  : Pp
  w   : Bool := false
  l   : Bool := false
  opc : Nat
  deriving Repr, Inhabited

def vexRR (op : KOp) (b : ByteArray) (reg v rm : Nat) : ByteArray :=
  push (push (pushVex b op.pp op.w op.l reg v 0 (rm / 8)) op.opc) (modrm 3 reg rm)

def vexRM (op : KOp) (b : ByteArray) (reg : Nat) (m : Mem) : ByteArray :=
  pushModrmMem (push (pushVex b op.pp op.w op.l reg 0 m.x (m.base / 8)) op.opc) reg m 1

/-! ## 4b. Legacy-encoded GPR forms with a memory operand

The scalar glue of the 8-lane backend (pending-mask bytes, tile metadata, runtime-struct fields)
needs a few `REX` forms that take the same `Mem` operand as the vector forms. -/

/-- `REX` prefix (always emitted when `w`; otherwise only when an extension bit is set). -/
def pushRex (b : ByteArray) (w : Bool) (reg x bx : Nat) : ByteArray :=
  let ext := reg / 8 % 2 * 4 + x % 2 * 2 + bx % 2
  if w || ext != 0 then push b (0x40 + (if w then 8 else 0) + ext) else b

/-- `[REX] opc /r` with a memory operand; `reg` is a register number or an opcode extension. -/
def gprRM (b : ByteArray) (w : Bool) (opc reg : Nat) (m : Mem) : ByteArray :=
  pushModrmMem (push (pushRex b w reg m.x (m.base / 8)) opc) reg m 1

/-- `or byte ptr [m], imm8`. -/
def orMem8Imm (b : ByteArray) (m : Mem) (imm : Nat) : ByteArray := push (gprRM b false 0x80 1 m) imm
/-- `and byte ptr [m], imm8`. -/
def andMem8Imm (b : ByteArray) (m : Mem) (imm : Nat) : ByteArray := push (gprRM b false 0x80 4 m) imm
/-- `mov byte ptr [m], imm8`. -/
def movMem8Imm (b : ByteArray) (m : Mem) (imm : Nat) : ByteArray := push (gprRM b false 0xC6 0 m) imm
/-- `cmp r64, qword ptr [m]`. -/
def cmpRegMem64 (b : ByteArray) (reg : Nat) (m : Mem) : ByteArray := gprRM b true 0x3B reg m
/-- `add r64, qword ptr [m]`. -/
def addRegMem64 (b : ByteArray) (reg : Nat) (m : Mem) : ByteArray := gprRM b true 0x03 reg m
/-- `mov r64, qword ptr [m]`. -/
def movRegMem64 (b : ByteArray) (reg : Nat) (m : Mem) : ByteArray := gprRM b true 0x8B reg m
/-- `call qword ptr [m]`. -/
def callMem (b : ByteArray) (m : Mem) : ByteArray := gprRM b false 0xFF 2 m
/-- `jmp qword ptr [m]`. -/
def jmpMem (b : ByteArray) (m : Mem) : ByteArray := gprRM b false 0xFF 4 m
/-- `tzcnt r64, r64`. -/
def tzcnt64 (b : ByteArray) (dst src : Nat) : ByteArray :=
  push (push (push (push (push b 0xF3) (0x48 + dst / 8 % 2 * 4 + src / 8 % 2)) 0x0F) 0xBC)
    (modrm 3 dst src)
/-- `vzeroupper`. -/
def vzeroupper (b : ByteArray) : ByteArray := push (push (push b 0xC5) 0xF8) 0x77

/-! ## 5. Instruction table -/

namespace Op

private def fv (map : OpMap) (opc : Nat) : EvexOp := { map, pp := .p66, w := true, opc }
private def fv32 (map : OpMap) (opc : Nat) : EvexOp :=
  { map, pp := .p66, w := false, opc, nb := 4 }

/- 64-bit lane arithmetic and logic: `op zmm {k}{z}, zmm, zmm/m512/m64bcst`. -/
def vpaddq    := fv .m0F 0xD4
def vpsubq    := fv .m0F 0xFB
def vpmuludq  := fv .m0F 0xF4
def vpandq    := fv .m0F 0xDB
def vpandnq   := fv .m0F 0xDF
def vporq     := fv .m0F 0xEB
def vpxorq    := fv .m0F 0xEF
def vpmullq   := fv .m0F38 0x40
def vpsllvq   := fv .m0F38 0x47
def vpsrlvq   := fv .m0F38 0x45
def vpsravq   := fv .m0F38 0x46
def vpblendmq := fv .m0F38 0x64
def vpminuq   := fv .m0F38 0x3B
def vpmaxuq   := fv .m0F38 0x3F
def vpermq    := fv .m0F38 0x36
/-- `vpternlogq zmm {k}{z}, zmm, zmm/m512/m64bcst, imm8`. -/
def vpternlogq := fv .m0F3A 0x25
/-- `valignq zmm {k}{z}, zmm, zmm/m512/m64bcst, imm8`. -/
def valignq   := fv .m0F3A 0x03

/- 32-bit lane arithmetic: `op zmm {k}{z}, zmm, zmm/m512/m32bcst`. -/
def vpaddd    := fv32 .m0F 0xFE
def vpsubd    := fv32 .m0F 0xFA
def vpmulld   := fv32 .m0F38 0x40
def vpsllvd   := fv32 .m0F38 0x47
def vpsrlvd   := fv32 .m0F38 0x45
def vpsravd   := fv32 .m0F38 0x46
/-- `vpshufb zmm {k}{z}, zmm, zmm/m512` (AVX-512BW; no broadcast form). -/
def vpshufb   : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x00 }

/- Immediate shifts `op zmm(vvvv) {k}{z}, zmm/m512/bcst, imm8`: the opcode extension goes in
   `ModRM.reg` (`shiftExt`). -/
def vpshiftqImm  := fv .m0F 0x73
def vpsraqImm    := fv .m0F 0x72
def vpshiftdImm  := fv32 .m0F 0x72
def extSll : Nat := 6
def extSrl : Nat := 2
def extSra : Nat := 4

/- Shifts by the low quadword of an `xmm`: `op zmm {k}{z}, zmm, xmm/m128`. -/
def vpsllqX : EvexOp := { map := .m0F, pp := .p66, w := true, opc := 0xF3, n := 16 }
def vpsrlqX : EvexOp := { map := .m0F, pp := .p66, w := true, opc := 0xD3, n := 16 }
def vpsraqX : EvexOp := { map := .m0F, pp := .p66, w := true, opc := 0xE2, n := 16 }

/- Moves. Load form `zmm {k}{z}, zmm/m512`; store form `zmm/m512 {k}, zmm`. -/
def vmovdqa64Ld : EvexOp := { map := .m0F, pp := .p66, w := true, opc := 0x6F }
def vmovdqa64St : EvexOp := { map := .m0F, pp := .p66, w := true, opc := 0x7F }
def vmovdqu64Ld : EvexOp := { map := .m0F, pp := .pF3, w := true, opc := 0x6F }
def vmovdqu64St : EvexOp := { map := .m0F, pp := .pF3, w := true, opc := 0x7F }
def vmovdqa32Ld : EvexOp := { map := .m0F, pp := .p66, w := false, opc := 0x6F }
def vmovdqa32St : EvexOp := { map := .m0F, pp := .p66, w := false, opc := 0x7F }
def vmovdqu8Ld  : EvexOp := { map := .m0F, pp := .pF2, w := false, opc := 0x6F }
def vmovdqu8St  : EvexOp := { map := .m0F, pp := .pF2, w := false, opc := 0x7F }

/-- `vpbroadcastq zmm {k}{z}, r64`. -/
def vpbroadcastqGpr : EvexOp := { map := .m0F38, pp := .p66, w := true, opc := 0x7C }
/-- `vpbroadcastq zmm {k}{z}, xmm/m64`. -/
def vpbroadcastq    : EvexOp := { map := .m0F38, pp := .p66, w := true, opc := 0x59, n := 8 }
/-- `vpbroadcastd zmm {k}{z}, r32`. -/
def vpbroadcastdGpr : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x7C }

/- Widening `zmm {k}{z}, ymm/m256 | xmm/m128 | xmm/m64`. -/
def vpmovzxdq : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x35, n := 32 }
def vpmovsxdq : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x25, n := 32 }
def vpmovzxwq : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x34, n := 16 }
def vpmovsxwq : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x24, n := 16 }
def vpmovzxbq : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x32, n := 8 }
def vpmovsxbq : EvexOp := { map := .m0F38, pp := .p66, w := false, opc := 0x22, n := 8 }
/- Narrowing, store form `ymm/m256 {k}{z}, zmm` (the `zmm` source is in `ModRM.reg`). -/
def vpmovqd   : EvexOp := { map := .m0F38, pp := .pF3, w := false, opc := 0x35, n := 32 }
def vpmovqw   : EvexOp := { map := .m0F38, pp := .pF3, w := false, opc := 0x34, n := 16 }
def vpmovqb   : EvexOp := { map := .m0F38, pp := .pF3, w := false, opc := 0x32, n := 8 }

/-- `vpcompressq zmm/m512 {k}{z}, zmm` (store form). -/
def vpcompressq : EvexOp := { map := .m0F38, pp := .p66, w := true, opc := 0x8B, n := 8 }
/-- `vpexpandq zmm {k}{z}, zmm/m512`. -/
def vpexpandq   : EvexOp := { map := .m0F38, pp := .p66, w := true, opc := 0x89, n := 8 }

/-- `vpgatherqq zmm {k}, [base + zmm*scale + disp]`. -/
def vpgatherqq  : EvexOp := { map := .m0F38, pp := .p66, w := true, opc := 0x91, n := 8 }
/-- `vpscatterqq [base + zmm*scale + disp] {k}, zmm`. -/
def vpscatterqq : EvexOp := { map := .m0F38, pp := .p66, w := true, opc := 0xA1, n := 8 }

/- Comparisons into an opmask: `op k {k}, zmm, zmm/m512/bcst, imm8` (the destination `k` is in
   `ModRM.reg`). -/
def vpcmpuq := fv .m0F3A 0x1E
def vpcmpq  := fv .m0F3A 0x1F
def vpcmpud := fv32 .m0F3A 0x1E
def vpcmpd  := fv32 .m0F3A 0x1F
/-- `vptestmq k {k}, zmm, zmm/m512/m64bcst`. -/
def vptestmq  := fv .m0F38 0x27
/-- `vptestnmq k {k}, zmm, zmm/m512/m64bcst`. -/
def vptestnmq : EvexOp := { map := .m0F38, pp := .pF3, w := true, opc := 0x27 }
def vptestmd  := fv32 .m0F38 0x27
def vptestnmd : EvexOp := { map := .m0F38, pp := .pF3, w := false, opc := 0x27, nb := 4 }

/-- `vpmovm2q zmm, k` (AVX-512DQ). -/
def vpmovm2q : EvexOp := { map := .m0F38, pp := .pF3, w := true, opc := 0x38 }
/-- `vpmovq2m k, zmm` (AVX-512DQ). -/
def vpmovq2m : EvexOp := { map := .m0F38, pp := .pF3, w := true, opc := 0x39 }

/-- `vmovq xmm, r64` (`EVEX.128`). -/
def vmovqFromGpr : EvexOp :=
  { map := .m0F, pp := .p66, w := true, opc := 0x6E, len := .v128, n := 8 }
/-- `vmovq r64, xmm` (`EVEX.128`, store form: the `xmm` is in `ModRM.reg`). -/
def vmovqToGpr : EvexOp :=
  { map := .m0F, pp := .p66, w := true, opc := 0x7E, len := .v128, n := 8 }
/-- `vextracti64x4 ymm/m256 {k}{z}, zmm, imm8` (store form). -/
def vextracti64x4 : EvexOp := { map := .m0F3A, pp := .p66, w := true, opc := 0x3B, n := 32 }

/- Opmask instructions. -/
def kandb    : KOp := { pp := .p66, l := true, opc := 0x41 }
def kandnb   : KOp := { pp := .p66, l := true, opc := 0x42 }
def korb     : KOp := { pp := .p66, l := true, opc := 0x45 }
def kxnorb   : KOp := { pp := .p66, l := true, opc := 0x46 }
def kxorb    : KOp := { pp := .p66, l := true, opc := 0x47 }
def knotb    : KOp := { pp := .p66, opc := 0x44 }
def kortestb : KOp := { pp := .p66, opc := 0x98 }
def ktestb   : KOp := { pp := .p66, opc := 0x99 }
/-- `kmovb k, k/m8`. -/
def kmovbLd  : KOp := { pp := .p66, opc := 0x90 }
/-- `kmovb m8, k`. -/
def kmovbSt  : KOp := { pp := .p66, opc := 0x91 }
/-- `kmovb k, r32`. -/
def kmovbFromGpr : KOp := { pp := .p66, opc := 0x92 }
/-- `kmovb r32, k`. -/
def kmovbToGpr   : KOp := { pp := .p66, opc := 0x93 }
/-- `kmovw k, r32`. -/
def kmovwFromGpr : KOp := { pp := .none, opc := 0x92 }
/-- `kmovw r32, k`. -/
def kmovwToGpr   : KOp := { pp := .none, opc := 0x93 }
/-- `kmovq k, r64`. -/
def kmovqFromGpr : KOp := { pp := .pF2, w := true, opc := 0x92 }

end Op

/-- `vpcmp[u]q` / `vpcmp[u]d` predicate immediates. -/
inductive CmpPred where
  | eq | lt | le | ne | nlt | nle
  deriving Repr, DecidableEq, Inhabited

def CmpPred.imm : CmpPred → Nat
  | .eq => 0 | .lt => 1 | .le => 2 | .ne => 4 | .nlt => 5 | .nle => 6

/-! ## 6. Theorems -/

theorem OpMap.code_pos (m : OpMap) : 1 ≤ m.code ∧ m.code ≤ 3 := by cases m <;> decide
theorem Pp.code_le (p : Pp) : p.code ≤ 3 := by cases p <;> decide
theorem VecLen.code_le (l : VecLen) : l.code ≤ 2 := by cases l <;> decide

theorem evexP0_lt (op : EvexOp) (reg x b : Nat) : evexP0 op reg x b < 256 := by
  have := op.map.code_pos
  unfold evexP0; omega

theorem evexP1_lt (op : EvexOp) (v : Nat) : evexP1 op v < 256 := by
  have := op.pp.code_le
  unfold evexP1; split <;> omega

theorem evexP2_lt (op : EvexOp) (v k : Nat) (z bc : Bool) : evexP2 op v k z bc < 256 := by
  have := op.len.code_le
  unfold evexP2; split <;> split <;> omega

theorem modrm_lt (md reg rm : Nat) : modrm md reg rm < 256 := by
  unfold modrm; omega

theorem sib_lt (scale index base : Nat) : sib scale index base < 256 := by
  unfold sib; omega

/-- The operand and descriptor fields an `EVEX` register-register encoding carries. -/
structure EvexFields where
  mapCode : Nat
  ppCode  : Nat
  lenCode : Nat
  w       : Bool
  z       : Bool
  bc      : Bool
  reg     : Nat
  v       : Nat
  rm      : Nat
  k       : Nat
  deriving Repr, DecidableEq

/-- Field decoder for the register-register form, following the Intel SDM bit layout. -/
def decodeRR (p0 p1 p2 mrm : Nat) : EvexFields where
  mapCode := p0 % 8
  ppCode  := p1 % 4
  lenCode := p2 / 32 % 4
  w       := decide (p1 / 128 = 1)
  z       := decide (p2 / 128 = 1)
  bc      := decide (p2 / 16 % 2 = 1)
  reg     := (p0 / 16 % 2 + 1) % 2 * 16 + (p0 / 128 + 1) % 2 * 8 + mrm / 8 % 8
  v       := (p2 / 8 % 2 + 1) % 2 * 16 + (15 - p1 / 8 % 16)
  rm      := (p0 / 64 % 2 + 1) % 2 * 16 + (p0 / 32 % 2 + 1) % 2 * 8 + mrm % 8
  k       := p2 % 8

private theorem bits_p0 (a b c d e : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2)
    (he : e < 8) :
    (a * 128 + b * 64 + c * 32 + d * 16 + e) / 128 = a ∧
    (a * 128 + b * 64 + c * 32 + d * 16 + e) / 64 % 2 = b ∧
    (a * 128 + b * 64 + c * 32 + d * 16 + e) / 32 % 2 = c ∧
    (a * 128 + b * 64 + c * 32 + d * 16 + e) / 16 % 2 = d ∧
    (a * 128 + b * 64 + c * 32 + d * 16 + e) % 8 = e := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
    rcases hd' with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem bits_p1 (w x p : Nat) (hw : w < 2) (hx : x < 16) (hp : p < 4) :
    (w * 128 + x * 8 + 4 + p) / 128 = w ∧ (w * 128 + x * 8 + 4 + p) / 8 % 16 = x ∧
    (w * 128 + x * 8 + 4 + p) % 4 = p := by
  have hw' : w = 0 ∨ w = 1 := by omega
  rcases hw' with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem bits_p2 (z l bc vb k : Nat) (hz : z < 2) (hl : l < 4) (hbc : bc < 2)
    (hvb : vb < 2) (hk : k < 8) :
    (z * 128 + l * 32 + bc * 16 + vb * 8 + k) / 128 = z ∧
    (z * 128 + l * 32 + bc * 16 + vb * 8 + k) / 32 % 4 = l ∧
    (z * 128 + l * 32 + bc * 16 + vb * 8 + k) / 16 % 2 = bc ∧
    (z * 128 + l * 32 + bc * 16 + vb * 8 + k) / 8 % 2 = vb ∧
    (z * 128 + l * 32 + bc * 16 + vb * 8 + k) % 8 = k := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hbc' : bc = 0 ∨ bc = 1 := by omega
  have hvb' : vb = 0 ∨ vb = 1 := by omega
  rcases hz' with rfl | rfl <;> rcases hbc' with rfl | rfl <;> rcases hvb' with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The `EVEX` prefix and ModRM bytes of a register-register encoding decode back to the
    descriptor and operands. -/
theorem decodeRR_encode (op : EvexOp) (reg v rm k : Nat) (z : Bool)
    (hreg : reg < 32) (hv : v < 32) (hrm : rm < 32) (hk : k < 8) :
    decodeRR (evexP0 op reg (rm / 16) (rm / 8)) (evexP1 op v) (evexP2 op v k z false)
        (modrm 3 reg rm) =
      { mapCode := op.map.code, ppCode := op.pp.code, lenCode := op.len.code, w := op.w, z := z,
        bc := false, reg := reg, v := v, rm := rm, k := k } := by
  have hm := op.map.code_pos
  have hp := op.pp.code_le
  have hl := op.len.code_le
  obtain ⟨a1, a2, a3, a4, a5⟩ := bits_p0 ((reg / 8 + 1) % 2) ((rm / 16 + 1) % 2)
    ((rm / 8 + 1) % 2) ((reg / 16 + 1) % 2) op.map.code (by omega) (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := bits_p1 (if op.w then 1 else 0) (15 - v % 16) op.pp.code
    (by split <;> omega) (by omega) (by omega)
  obtain ⟨c1, c2, c3, c4, c5⟩ := bits_p2 (if z then 1 else 0) op.len.code 0 ((v / 16 + 1) % 2)
    (k % 8) (by split <;> omega) (by omega) (by omega) (by omega) (by omega)
  have hw128 : (if op.w then 128 else 0) = (if op.w then 1 else 0) * 128 := by split <;> rfl
  have hz128 : (if z then 128 else 0) = (if z then 1 else 0) * 128 := by split <;> rfl
  simp only [decodeRR, evexP0, evexP1, evexP2, modrm, hw128, hz128, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero, EvexFields.mk.injEq]
  simp only [Nat.zero_mul, Nat.add_zero] at c1 c2 c3 c4 c5
  rw [a1, a2, a3, a4, a5, b1, b2, b3, c1, c2, c3, c4, c5]
  clear a1 a2 a3 a4 a5 b1 b2 b3 c1 c2 c3 c4 c5 hw128 hz128
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases op.w <;> simp
  · cases z <;> simp
  · simp
  · omega
  · omega
  · omega
  · omega

/-- Two register-register encodings with the same prefix and ModRM bytes have the same
    operands. -/
theorem evexRR_operands_inj (op : EvexOp) (reg v rm k reg' v' rm' k' : Nat) (z z' : Bool)
    (hreg : reg < 32) (hv : v < 32) (hrm : rm < 32) (hk : k < 8)
    (hreg' : reg' < 32) (hv' : v' < 32) (hrm' : rm' < 32) (hk' : k' < 8)
    (h0 : evexP0 op reg (rm / 16) (rm / 8) = evexP0 op reg' (rm' / 16) (rm' / 8))
    (h1 : evexP1 op v = evexP1 op v')
    (h2 : evexP2 op v k z false = evexP2 op v' k' z' false)
    (hm : modrm 3 reg rm = modrm 3 reg' rm') :
    reg = reg' ∧ v = v' ∧ rm = rm' ∧ k = k' ∧ z = z' := by
  have e := decodeRR_encode op reg v rm k z hreg hv hrm hk
  have e' := decodeRR_encode op reg' v' rm' k' z' hreg' hv' hrm' hk'
  rw [h0, h1, h2, hm, e'] at e
  simp only [EvexFields.mk.injEq, true_and] at e
  exact ⟨e.2.1.symm, e.2.2.1.symm, e.2.2.2.1.symm, e.2.2.2.2.symm, e.1.symm⟩

@[simp] theorem push_size (b : ByteArray) (n : Nat) : (push b n).size = b.size + 1 := by
  simp [push, ByteArray.size_push]

@[simp] theorem pushLe32_size (b : ByteArray) (n : Nat) : (pushLe32 b n).size = b.size + 4 := by
  simp [pushLe32]

/-- A register-register `EVEX` instruction is six bytes. -/
theorem evexRR_size (op : EvexOp) (b : ByteArray) (reg v rm k : Nat) (z : Bool) :
    (evexRR op b reg v rm k z).size = b.size + 6 := by
  simp [evexRR]

theorem evexRRI_size (op : EvexOp) (b : ByteArray) (reg v rm imm k : Nat) (z : Bool) :
    (evexRRI op b reg v rm imm k z).size = b.size + 7 := by
  simp [evexRRI, evexRR_size]

/-- Byte length of the ModRM / SIB / displacement tail. -/
def Mem.tailLen (m : Mem) (n : Nat) : Nat :=
  1 + (if m.needsSib then 1 else 0) +
    (match m.dispMode n with | .d0 => 0 | .d8 _ => 1 | .d32 => 4)

theorem pushModrmMem_size (b : ByteArray) (reg : Nat) (m : Mem) (n : Nat) :
    (pushModrmMem b reg m n).size = b.size + m.tailLen n := by
  unfold pushModrmMem Mem.tailLen
  cases m.dispMode n <;> cases m.needsSib <;> simp

theorem evexRM_size (op : EvexOp) (b : ByteArray) (reg v : Nat) (m : Mem) (k : Nat)
    (z bc : Bool) :
    (evexRM op b reg v m k z bc).size =
      b.size + 5 + m.tailLen (if bc then op.nb else op.n) := by
  simp [evexRM, pushModrmMem_size]

/-- A compressed displacement is exact: the stored byte times the tuple size is the requested
    displacement, and the stored value is in signed-byte range. -/
theorem Mem.dispMode_d8_exact (m : Mem) (n : Nat) (q : Int) (h : m.dispMode n = .d8 q) :
    q * (n : Int) = m.disp ∧ -128 ≤ q ∧ q ≤ 127 := by
  unfold Mem.dispMode at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      cases h
      exact ⟨Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hc.1), hc.2.1, hc.2.2⟩
    · cases h

/-- `disp0` is chosen only for a zero displacement off a base other than `rbp` / `r13`. -/
theorem Mem.dispMode_d0 (m : Mem) (n : Nat) (h : m.dispMode n = .d0) :
    m.disp = 0 ∧ m.base % 8 ≠ 5 := by
  unfold Mem.dispMode at h
  split at h
  · assumption
  · split at h <;> cases h

#trjitt_verify_axioms decodeRR_encode
#trjitt_verify_axioms evexRR_operands_inj
#trjitt_verify_axioms evexRR_size
#trjitt_verify_axioms evexRM_size
#trjitt_verify_axioms Mem.dispMode_d8_exact

end Trjitt.Emit.X64Avx512Encoder
