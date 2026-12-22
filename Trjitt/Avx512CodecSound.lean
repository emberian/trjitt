import Trjitt.Emit.X64Avx512Encoder

/-!
# A decoder for the AVX-512 instructions the 8-lane backend emits (`Trjitt.Avx512CodecSound`)

`Trjitt.Emit.X64Avx512Encoder` turns instructions into bytes. This module reads the bytes back.
The decoder follows the instruction format of the Intel SDM (volume 2, sections 2.3 and 2.7), not
the encoder: the four-byte `EVEX` prefix, the two- and three-byte `VEX` prefixes, `ModRM`, `SIB`,
the compressed displacement `disp8*N`, `disp32` and the immediate. The proofs are about the
encoder functions the backend calls (`evexRR`, `evexRM`, `evexVsib`, `vexRR`, `vexRM`,
`vzeroupper`), so there is no second encoder to keep in step.

* `ETag` names every `EVEX` instruction of the encoder's table and `KTag` every opmask
  instruction. `ETag.form` says what the instruction's fields hold: which register file, whether
  `vvvv` is an operand, whether a memory operand, embedded broadcast, a vector index, an
  immediate, masking or zeroing is allowed.
* `Insn.Wf` is what makes an instruction encodable: registers of the right file, a displacement
  of 32 bits, no index register `rsp`, no zeroing without a mask, a mask on every gather and
  scatter. The decoder rejects bytes that violate it.
* `decode_encode`: decoding an instruction's bytes gives the instruction and its length, whatever
  bytes follow. `encode_injective` and `encode_prefix_free` are consequences.
* `decodeStream_encodeStream`: a sequence of instructions is recovered from its bytes.

What this does not say: what an instruction computes. That is `LOp.eval` and `MOp.eval` in
`Trjitt.Backend.Simd8Select`, tied to decoded bytes in `Trjitt.Avx512EmitSound`.
-/

namespace Trjitt.Avx512CodecSound

open Trjitt.Emit.X64Avx512Encoder

/-! ## 1. Instructions -/

/-- The register file an operand field selects from; `ext e` is an opcode extension. -/
inductive RegKind where
  | zmm | kreg | gpr | ext (e : Nat)
  deriving Repr, DecidableEq

def RegKind.Ok : RegKind → Nat → Prop
  | .zmm, r => r < 32
  | .kreg, r => r < 8
  | .gpr, r => r < 16
  | .ext e, r => r = e

instance (c : RegKind) (r : Nat) : Decidable (c.Ok r) := by
  cases c <;> unfold RegKind.Ok <;> infer_instance

/-- Whether the instruction takes an opmask: not at all, optionally, or always. -/
inductive MaskUse where
  | never | optional | always
  deriving Repr, DecidableEq

/-- What the fields of an `EVEX` instruction hold. -/
structure Form where
  /-- `ModRM.reg`, extended by `EVEX.R` and `EVEX.R'`. -/
  reg   : RegKind := .zmm
  /-- `EVEX.V'vvvv` is a register operand (otherwise it is zero). -/
  useV  : Bool := true
  /-- The register file of `ModRM.rm` in the register form; `none` when there is no such form. -/
  rm    : Option RegKind := some .zmm
  mem   : Bool := true
  bcast : Bool := false
  /-- The index of the memory operand is a vector register. -/
  vsib  : Bool := false
  imm   : Bool := false
  mask  : MaskUse := .optional
  /-- Zeroing is allowed. -/
  zero  : Bool := true
  /-- `ModRM.rm` is the destination: no zeroing when it is memory. -/
  store : Bool := false
  deriving Repr, DecidableEq

/-- The `EVEX` instructions of the encoder's table. -/
inductive ETag where
  | vpaddq | vpsubq | vpmuludq | vpandq | vpandnq | vporq | vpxorq | vpmullq
  | vpsllvq | vpsrlvq | vpsravq | vpblendmq | vpminuq | vpmaxuq | vpermq
  | vpternlogq | valignq
  | vpaddd | vpsubd | vpmulld | vpsllvd | vpsrlvd | vpsravd | vpshufb
  | vpsllqI | vpsrlqI | vpsraqI | vpslldI | vpsrldI | vpsradI
  | vpsllqX | vpsrlqX | vpsraqX
  | vmovdqa64Ld | vmovdqa64St | vmovdqu64Ld | vmovdqu64St
  | vmovdqa32Ld | vmovdqa32St | vmovdqu8Ld | vmovdqu8St
  | vpbroadcastqGpr | vpbroadcastdGpr | vpbroadcastq
  | vpmovzxdq | vpmovsxdq | vpmovzxwq | vpmovsxwq | vpmovzxbq | vpmovsxbq
  | vpmovqd | vpmovqw | vpmovqb | vpcompressq | vpexpandq
  | vpgatherqq | vpscatterqq
  | vpcmpuq | vpcmpq | vpcmpud | vpcmpd
  | vptestmq | vptestnmq | vptestmd | vptestnmd
  | vpmovm2q | vpmovq2m | vmovqFromGpr | vmovqToGpr | vextracti64x4
  deriving Repr, DecidableEq

def ETag.all : List ETag :=
  [.vpaddq, .vpsubq, .vpmuludq, .vpandq, .vpandnq, .vporq, .vpxorq, .vpmullq,
   .vpsllvq, .vpsrlvq, .vpsravq, .vpblendmq, .vpminuq, .vpmaxuq, .vpermq,
   .vpternlogq, .valignq,
   .vpaddd, .vpsubd, .vpmulld, .vpsllvd, .vpsrlvd, .vpsravd, .vpshufb,
   .vpsllqI, .vpsrlqI, .vpsraqI, .vpslldI, .vpsrldI, .vpsradI,
   .vpsllqX, .vpsrlqX, .vpsraqX,
   .vmovdqa64Ld, .vmovdqa64St, .vmovdqu64Ld, .vmovdqu64St,
   .vmovdqa32Ld, .vmovdqa32St, .vmovdqu8Ld, .vmovdqu8St,
   .vpbroadcastqGpr, .vpbroadcastdGpr, .vpbroadcastq,
   .vpmovzxdq, .vpmovsxdq, .vpmovzxwq, .vpmovsxwq, .vpmovzxbq, .vpmovsxbq,
   .vpmovqd, .vpmovqw, .vpmovqb, .vpcompressq, .vpexpandq,
   .vpgatherqq, .vpscatterqq,
   .vpcmpuq, .vpcmpq, .vpcmpud, .vpcmpd,
   .vptestmq, .vptestnmq, .vptestmd, .vptestnmd,
   .vpmovm2q, .vpmovq2m, .vmovqFromGpr, .vmovqToGpr, .vextracti64x4]

theorem ETag.mem_all (t : ETag) : t ∈ ETag.all := by cases t <;> decide

/-- The encoder's descriptor. -/
def ETag.op : ETag → EvexOp
  | .vpaddq => Op.vpaddq | .vpsubq => Op.vpsubq | .vpmuludq => Op.vpmuludq
  | .vpandq => Op.vpandq | .vpandnq => Op.vpandnq | .vporq => Op.vporq
  | .vpxorq => Op.vpxorq | .vpmullq => Op.vpmullq | .vpsllvq => Op.vpsllvq
  | .vpsrlvq => Op.vpsrlvq | .vpsravq => Op.vpsravq | .vpblendmq => Op.vpblendmq
  | .vpminuq => Op.vpminuq | .vpmaxuq => Op.vpmaxuq | .vpermq => Op.vpermq
  | .vpternlogq => Op.vpternlogq | .valignq => Op.valignq
  | .vpaddd => Op.vpaddd | .vpsubd => Op.vpsubd | .vpmulld => Op.vpmulld
  | .vpsllvd => Op.vpsllvd | .vpsrlvd => Op.vpsrlvd | .vpsravd => Op.vpsravd
  | .vpshufb => Op.vpshufb
  | .vpsllqI => Op.vpshiftqImm | .vpsrlqI => Op.vpshiftqImm | .vpsraqI => Op.vpsraqImm
  | .vpslldI => Op.vpshiftdImm | .vpsrldI => Op.vpshiftdImm | .vpsradI => Op.vpshiftdImm
  | .vpsllqX => Op.vpsllqX | .vpsrlqX => Op.vpsrlqX | .vpsraqX => Op.vpsraqX
  | .vmovdqa64Ld => Op.vmovdqa64Ld | .vmovdqa64St => Op.vmovdqa64St
  | .vmovdqu64Ld => Op.vmovdqu64Ld | .vmovdqu64St => Op.vmovdqu64St
  | .vmovdqa32Ld => Op.vmovdqa32Ld | .vmovdqa32St => Op.vmovdqa32St
  | .vmovdqu8Ld => Op.vmovdqu8Ld | .vmovdqu8St => Op.vmovdqu8St
  | .vpbroadcastqGpr => Op.vpbroadcastqGpr | .vpbroadcastdGpr => Op.vpbroadcastdGpr
  | .vpbroadcastq => Op.vpbroadcastq
  | .vpmovzxdq => Op.vpmovzxdq | .vpmovsxdq => Op.vpmovsxdq | .vpmovzxwq => Op.vpmovzxwq
  | .vpmovsxwq => Op.vpmovsxwq | .vpmovzxbq => Op.vpmovzxbq | .vpmovsxbq => Op.vpmovsxbq
  | .vpmovqd => Op.vpmovqd | .vpmovqw => Op.vpmovqw | .vpmovqb => Op.vpmovqb
  | .vpcompressq => Op.vpcompressq | .vpexpandq => Op.vpexpandq
  | .vpgatherqq => Op.vpgatherqq | .vpscatterqq => Op.vpscatterqq
  | .vpcmpuq => Op.vpcmpuq | .vpcmpq => Op.vpcmpq | .vpcmpud => Op.vpcmpud | .vpcmpd => Op.vpcmpd
  | .vptestmq => Op.vptestmq | .vptestnmq => Op.vptestnmq
  | .vptestmd => Op.vptestmd | .vptestnmd => Op.vptestnmd
  | .vpmovm2q => Op.vpmovm2q | .vpmovq2m => Op.vpmovq2m
  | .vmovqFromGpr => Op.vmovqFromGpr | .vmovqToGpr => Op.vmovqToGpr
  | .vextracti64x4 => Op.vextracti64x4

def ETag.form : ETag → Form
  | .vpaddq | .vpsubq | .vpmuludq | .vpandq | .vpandnq | .vporq | .vpxorq | .vpmullq
  | .vpsllvq | .vpsrlvq | .vpsravq | .vpblendmq | .vpminuq | .vpmaxuq | .vpermq
  | .vpaddd | .vpsubd | .vpmulld | .vpsllvd | .vpsrlvd | .vpsravd => { bcast := true }
  | .vpternlogq | .valignq => { bcast := true, imm := true }
  | .vpshufb | .vpsllqX | .vpsrlqX | .vpsraqX => {}
  | .vpsllqI | .vpslldI => { reg := .ext Op.extSll, bcast := true, imm := true }
  | .vpsrlqI | .vpsrldI => { reg := .ext Op.extSrl, bcast := true, imm := true }
  | .vpsraqI | .vpsradI => { reg := .ext Op.extSra, bcast := true, imm := true }
  | .vmovdqa64Ld | .vmovdqu64Ld | .vmovdqa32Ld | .vmovdqu8Ld | .vpbroadcastq
  | .vpmovzxdq | .vpmovsxdq | .vpmovzxwq | .vpmovsxwq | .vpmovzxbq | .vpmovsxbq
  | .vpexpandq => { useV := false }
  | .vmovdqa64St | .vmovdqu64St | .vmovdqa32St | .vmovdqu8St
  | .vpmovqd | .vpmovqw | .vpmovqb | .vpcompressq => { useV := false, store := true }
  | .vextracti64x4 => { useV := false, store := true, imm := true }
  | .vpbroadcastqGpr | .vpbroadcastdGpr => { useV := false, rm := some .gpr, mem := false }
  | .vpgatherqq => { useV := false, rm := none, vsib := true, mask := .always, zero := false }
  | .vpscatterqq =>
    { useV := false, rm := none, vsib := true, mask := .always, zero := false, store := true }
  | .vpcmpuq | .vpcmpq | .vpcmpud | .vpcmpd =>
    { reg := .kreg, bcast := true, imm := true, zero := false }
  | .vptestmq | .vptestnmq | .vptestmd | .vptestnmd =>
    { reg := .kreg, bcast := true, zero := false }
  | .vpmovm2q => { useV := false, rm := some .kreg, mem := false, mask := .never }
  | .vpmovq2m => { reg := .kreg, useV := false, mem := false, mask := .never }
  | .vmovqFromGpr => { useV := false, rm := some .gpr, mem := false, mask := .never }
  | .vmovqToGpr => { useV := false, rm := some .gpr, mem := false, mask := .never, store := true }

/-- The opmask instructions of the encoder's table, and the 16-bit forms of the logical ones. -/
inductive KTag where
  | kandb | kandnb | korb | kxnorb | kxorb | knotb | kortestb | ktestb
  | kandw | kandnw | korw | kxnorw | kxorw | knotw | kortestw | ktestw
  | kmovbLd | kmovbSt | kmovbFromGpr | kmovbToGpr | kmovwFromGpr | kmovwToGpr | kmovqFromGpr
  deriving Repr, DecidableEq

def KTag.all : List KTag :=
  [.kandb, .kandnb, .korb, .kxnorb, .kxorb, .knotb, .kortestb, .ktestb,
   .kandw, .kandnw, .korw, .kxnorw, .kxorw, .knotw, .kortestw, .ktestw,
   .kmovbLd, .kmovbSt, .kmovbFromGpr, .kmovbToGpr, .kmovwFromGpr, .kmovwToGpr, .kmovqFromGpr]

theorem KTag.mem_all (t : KTag) : t ∈ KTag.all := by cases t <;> decide

def KTag.op : KTag → KOp
  | .kandb => Op.kandb | .kandnb => Op.kandnb | .korb => Op.korb | .kxnorb => Op.kxnorb
  | .kxorb => Op.kxorb | .knotb => Op.knotb | .kortestb => Op.kortestb | .ktestb => Op.ktestb
  | .kandw => { Op.kandb with pp := .none } | .kandnw => { Op.kandnb with pp := .none }
  | .korw => { Op.korb with pp := .none } | .kxnorw => { Op.kxnorb with pp := .none }
  | .kxorw => { Op.kxorb with pp := .none } | .knotw => { Op.knotb with pp := .none }
  | .kortestw => { Op.kortestb with pp := .none } | .ktestw => { Op.ktestb with pp := .none }
  | .kmovbLd => Op.kmovbLd | .kmovbSt => Op.kmovbSt
  | .kmovbFromGpr => Op.kmovbFromGpr | .kmovbToGpr => Op.kmovbToGpr
  | .kmovwFromGpr => Op.kmovwFromGpr | .kmovwToGpr => Op.kmovwToGpr
  | .kmovqFromGpr => Op.kmovqFromGpr

def KTag.form : KTag → Form
  | .kandb | .kandnb | .korb | .kxnorb | .kxorb | .kandw | .kandnw | .korw | .kxnorw | .kxorw =>
    { reg := .kreg, rm := some .kreg, mem := false, mask := .never }
  | .knotb | .kortestb | .ktestb | .knotw | .kortestw | .ktestw =>
    { reg := .kreg, useV := false, rm := some .kreg, mem := false, mask := .never }
  | .kmovbLd => { reg := .kreg, useV := false, rm := some .kreg, mask := .never }
  | .kmovbSt => { reg := .kreg, useV := false, rm := none, mask := .never, store := true }
  | .kmovbFromGpr | .kmovwFromGpr | .kmovqFromGpr =>
    { reg := .kreg, useV := false, rm := some .gpr, mem := false, mask := .never }
  | .kmovbToGpr | .kmovwToGpr =>
    { reg := .gpr, useV := false, rm := some .kreg, mem := false, mask := .never }

/-- The `ModRM.rm` operand: a register, or memory with or without embedded broadcast. -/
inductive Rm where
  | reg (r : Nat)
  | mem (m : Mem) (bc : Bool)
  deriving Repr

/-- An `EVEX` instruction. `reg` is the register of `ModRM.reg` (the opcode extension for the
    immediate shifts, whose destination is `v`), `v` that of `EVEX.V'vvvv`. -/
structure EInsn where
  tag : ETag
  reg : Nat
  v   : Nat := 0
  rm  : Rm
  k   : Nat := 0
  z   : Bool := false
  imm : Nat := 0
  deriving Repr

/-- An opmask instruction. -/
structure KInsn where
  tag : KTag
  reg : Nat
  v   : Nat := 0
  rm  : Rm
  deriving Repr

inductive Insn where
  | evex (i : EInsn)
  | kop (i : KInsn)
  | vzeroupper
  deriving Repr

/-! ## 2. Encodable instructions -/

/-- A memory operand the format can express: a general base register, an index that is a general
    register other than `rsp` (a vector register with `vsib`), a scale only with an index, and a
    displacement of 32 bits. -/
def MemWf (vsib : Bool) (m : Mem) : Prop :=
  m.base < 16 ∧ -2147483648 ≤ m.disp ∧ m.disp < 2147483648 ∧ m.scale < 4 ∧
  match m.index with
  | none => vsib = false ∧ m.scale = 0
  | some i => if vsib then i < 32 else i < 16 ∧ i ≠ 4

instance (vsib : Bool) (m : Mem) : Decidable (MemWf vsib m) := by
  unfold MemWf; cases m.index <;> dsimp only <;> infer_instance

/-- The `ModRM.rm` operand fits the form. -/
def RmWf (f : Form) : Rm → Prop
  | .reg r => match f.rm with | some c => c.Ok r | none => False
  | .mem m bc => f.mem = true ∧ MemWf f.vsib m ∧ (bc = true → f.bcast = true)

instance (f : Form) (rm : Rm) : Decidable (RmWf f rm) := by
  cases rm with
  | reg r => unfold RmWf; cases f.rm <;> dsimp only <;> infer_instance
  | mem m bc => unfold RmWf; infer_instance

def Rm.isMem : Rm → Bool
  | .reg _ => false
  | .mem _ _ => true

/-- The register a gather writes is not its index. -/
def Rm.indexNe (r : Nat) : Rm → Bool
  | .reg _ => true
  | .mem m _ => m.index != some r

def EInsn.Wf (i : EInsn) : Prop :=
  i.tag.form.reg.Ok i.reg ∧
  (if i.tag.form.useV then i.v < 32 else i.v = 0) ∧
  RmWf i.tag.form i.rm ∧
  i.k < 8 ∧
  (i.tag.form.mask = .never → i.k = 0) ∧
  (i.tag.form.mask = .always → i.k ≠ 0) ∧
  (i.z = true → i.k ≠ 0 ∧ i.tag.form.zero = true ∧ (i.tag.form.store && i.rm.isMem) = false) ∧
  (i.tag = .vpgatherqq → i.rm.indexNe i.reg = true) ∧
  (if i.tag.form.imm then i.imm < 256 else i.imm = 0)

instance (i : EInsn) : Decidable i.Wf := by unfold EInsn.Wf; infer_instance

def KInsn.Wf (i : KInsn) : Prop :=
  i.tag.form.reg.Ok i.reg ∧ (if i.tag.form.useV then i.v < 8 else i.v = 0) ∧ RmWf i.tag.form i.rm

instance (i : KInsn) : Decidable i.Wf := by unfold KInsn.Wf; infer_instance

def Insn.Wf : Insn → Prop
  | .evex i => i.Wf
  | .kop i => i.Wf
  | .vzeroupper => True

instance (i : Insn) : Decidable i.Wf := by cases i <;> unfold Insn.Wf <;> infer_instance

/-! ## 3. Encoding, by the backend's encoder functions -/

def EInsn.push (b : ByteArray) (i : EInsn) : ByteArray :=
  let b := match i.rm with
    | .reg r => evexRR i.tag.op b i.reg i.v r i.k i.z
    | .mem m bc =>
      if i.tag.form.vsib then evexVsib i.tag.op b i.reg m i.k
      else evexRM i.tag.op b i.reg i.v m i.k i.z bc
  if i.tag.form.imm then Emit.X64Avx512Encoder.push b i.imm else b

def KInsn.push (b : ByteArray) (i : KInsn) : ByteArray :=
  match i.rm with
  | .reg r => vexRR i.tag.op b i.reg i.v r
  | .mem m _ => vexRM i.tag.op b i.reg m

/-- Append the bytes of `i` to `b`. -/
def Insn.push (b : ByteArray) : Insn → ByteArray
  | .evex i => i.push b
  | .kop i => i.push b
  | .vzeroupper => Emit.X64Avx512Encoder.vzeroupper b

/-- The bytes of one instruction. -/
def encodeEvex (i : Insn) : ByteArray := i.push ByteArray.empty

/-- The bytes of a sequence of instructions, each appended to those before it. -/
def encodeEvexStream (prog : List Insn) : ByteArray := prog.foldl Insn.push ByteArray.empty

/-! ## 4. Decoding -/

/-- The value of a two's complement field of `2 * half` values. -/
def signed (half u : Nat) : Int := if u < half then (u : Int) else (u : Int) - (2 * half : Nat)

/-- The displacement after `ModRM` and `SIB`, by `ModRM.mod`: none, one byte scaled by `n`, or
    four bytes. -/
def decodeDisp (n md : Nat) : List UInt8 → Option (Int × List UInt8)
  | bs =>
    if md = 0 then some (0, bs)
    else if md = 1 then
      match bs with
      | d :: rest => some (signed 128 d.toNat * (n : Int), rest)
      | _ => none
    else
      match bs with
      | d0 :: d1 :: d2 :: d3 :: rest =>
        some (signed 2147483648
          (d0.toNat + 256 * d1.toNat + 65536 * d2.toNat + 16777216 * d3.toNat), rest)
      | _ => none

/-- The memory operand for `ModRM.mod = md < 3` and `ModRM.rm = rm`. `xb`, `bb` are the
    extension bits of index and base, `vb` the fifth index bit of a vector index, `n` the
    displacement scale. Addressing without a base register (`rip`-relative, or `SIB` with base
    `rbp` and no displacement) is not among the operands the encoder has. -/
def decodeMem (vsib : Bool) (n xb bb vb md rm : Nat) (bs : List UInt8) :
    Option (Mem × List UInt8) :=
  if rm = 4 then
    match bs with
    | s :: bs =>
      if md = 0 ∧ s.toNat % 8 = 5 then none
      else
        match decodeDisp n md bs with
        | none => none
        | some (disp, rest) =>
          let idx := vb * 16 + xb * 8 + s.toNat / 8 % 8
          if vsib = false ∧ idx = 4 then
            some ({ base := bb * 8 + s.toNat % 8, disp, scale := s.toNat / 64 }, rest)
          else
            some ({ base := bb * 8 + s.toNat % 8, disp, index := some idx,
                    scale := s.toNat / 64 }, rest)
    | [] => none
  else if md = 0 ∧ rm = 5 then none
  else
    match decodeDisp n md bs with
    | none => none
    | some (disp, rest) => some ({ base := bb * 8 + rm, disp }, rest)

/-- The instruction with these opcode fields. `r3` is `ModRM.reg`, which selects among the
    immediate shifts. -/
def ETag.lookup (mapc ppc w len opc r3 : Nat) : Option ETag :=
  ETag.all.find? fun t =>
    t.op.opc == opc && t.op.map.code == mapc && t.op.pp.code == ppc && t.op.w.toNat == w &&
      t.op.len.code == len && (match t.form.reg with | .ext e => e == r3 | _ => true)

def KTag.lookup (ppc w l opc : Nat) (isMem : Bool) : Option KTag :=
  KTag.all.find? fun t =>
    t.op.opc == opc && t.op.pp.code == ppc && t.op.w.toNat == w && t.op.l.toNat == l &&
      (if isMem then t.form.mem else t.form.rm.isSome)

/-- An `EVEX` instruction after its `62` byte. The prefix bits `R X B R' V'` and `vvvv` are
    stored inverted. -/
def decodeEvexBody : List UInt8 → Option (EInsn × List UInt8)
  | p0 :: p1 :: p2 :: opc :: mrm :: bs =>
    let p0 := p0.toNat
    let p1 := p1.toNat
    let p2 := p2.toNat
    let mrm := mrm.toNat
    if p0 / 8 % 2 ≠ 0 ∨ p1 / 4 % 2 ≠ 1 then none
    else
      match ETag.lookup (p0 % 8) (p1 % 4) (p1 / 128) (p2 / 32 % 4) opc.toNat (mrm / 8 % 8) with
      | none => none
      | some tag =>
        let xb := 1 - p0 / 64 % 2
        let bb := 1 - p0 / 32 % 2
        let vb := 1 - p2 / 8 % 2
        let reg := (1 - p0 / 16 % 2) * 16 + (1 - p0 / 128) * 8 + mrm / 8 % 8
        let vlow := 15 - p1 / 8 % 16
        let bc := decide (p2 / 16 % 2 = 1)
        let rm? : Option (Rm × List UInt8) :=
          if mrm / 64 = 3 then
            if bc then none else some (.reg (xb * 16 + bb * 8 + mrm % 8), bs)
          else
            (decodeMem tag.form.vsib (if bc then tag.op.nb else tag.op.n) xb bb
              (if tag.form.vsib then vb else 0) (mrm / 64) (mrm % 8) bs).map
              fun (m, rest) => (.mem m bc, rest)
        match rm? with
        | none => none
        | some (rm, bs) =>
          let imm? : Option (Nat × List UInt8) :=
            if tag.form.imm then (match bs with | i :: rest => some (i.toNat, rest) | [] => none)
            else some (0, bs)
          match imm? with
          | none => none
          | some (imm, rest) =>
            let i : EInsn :=
              { tag, reg, v := (if tag.form.vsib then 0 else vb * 16) + vlow, rm, k := p2 % 8,
                z := decide (p2 / 128 = 1), imm }
            if i.Wf then some (i, rest) else none
  | _ => none

/-- An opmask instruction after its `VEX` prefix: `rb xb bb` the (upright) extension bits, `w`,
    and the byte `v̄v̄v̄v̄ L p p`. -/
def decodeKBody (rb xb bb w lo : Nat) : List UInt8 → Option (KInsn × List UInt8)
  | opc :: mrm :: bs =>
    let mrm := mrm.toNat
    match KTag.lookup (lo % 4) w (lo / 4 % 2) opc.toNat (decide (mrm / 64 ≠ 3)) with
    | none => none
    | some tag =>
      let rm? : Option (Rm × List UInt8) :=
        if mrm / 64 = 3 then some (.reg (bb * 8 + mrm % 8), bs)
        else (decodeMem false 1 xb bb 0 (mrm / 64) (mrm % 8) bs).map
          fun (m, rest) => (.mem m false, rest)
      match rm? with
      | none => none
      | some (rm, rest) =>
        let i : KInsn := { tag, reg := rb * 8 + mrm / 8 % 8, v := 15 - lo / 8 % 16, rm }
        if i.Wf then some (i, rest) else none
  | _ => none

/-- One instruction at the head of `bs`, and the bytes after it. -/
def decodeList : List UInt8 → Option (Insn × List UInt8)
  | b0 :: bs =>
    if b0.toNat = 0x62 then (decodeEvexBody bs).map fun (i, rest) => (.evex i, rest)
    else if b0.toNat = 0xC5 then
      match bs with
      | p :: opc :: rest =>
        if p.toNat = 0xF8 ∧ opc.toNat = 0x77 then some (.vzeroupper, rest)
        else (decodeKBody (1 - p.toNat / 128) 0 0 0 (p.toNat % 128) (opc :: rest)).map
          fun (i, rest) => (.kop i, rest)
      | _ => none
    else if b0.toNat = 0xC4 then
      match bs with
      | p :: q :: rest =>
        if p.toNat % 32 ≠ 1 then none
        else (decodeKBody (1 - p.toNat / 128) (1 - p.toNat / 64 % 2) (1 - p.toNat / 32 % 2)
          (q.toNat / 128) (q.toNat % 128) rest).map fun (i, rest) => (.kop i, rest)
      | _ => none
    else none
  | [] => none

/-- **The decoder**: the instruction at the start of `b` and its length in bytes. -/
def decodeEvex (b : ByteArray) : Option (Insn × Nat) :=
  (decodeList b.data.toList).map fun (i, rest) => (i, b.size - rest.length)

/-- Decode instructions until the bytes run out. `fuel` bounds the number of instructions. -/
def decodeStreamList : Nat → List UInt8 → Option (List Insn)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    match decodeList (b :: bs) with
    | none => none
    | some (i, rest) => (decodeStreamList fuel rest).map (i :: ·)

/-- **The stream decoder.** No instruction is empty, so the length of the stream bounds the number
    of instructions. -/
def decodeEvexStream (b : ByteArray) : Option (List Insn) :=
  decodeStreamList b.size b.data.toList

/-! ## 5. The bytes the encoder functions append -/

/-- The bytes of `b`. -/
abbrev bytes (b : ByteArray) : List UInt8 := b.data.toList

theorem bytes_push (b : ByteArray) (n : Nat) :
    bytes (Emit.X64Avx512Encoder.push b n) = bytes b ++ [n.toUInt8] := by
  simp [bytes, Emit.X64Avx512Encoder.push, ByteArray.push]

theorem bytes_ext {a b : ByteArray} (h : bytes a = bytes b) : a = b := by
  cases a; cases b; simp only [bytes, Array.toList_inj] at h; rw [h]

theorem bytes_length (b : ByteArray) : (bytes b).length = b.size :=
  Array.length_toList

theorem toNat_toUInt8 {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- `ModRM.mod` for a memory operand. -/
def modOf (m : Mem) (n : Nat) : Nat :=
  match m.dispMode n with | .d0 => 0 | .d8 _ => 1 | .d32 => 2

/-- `ModRM.rm` for a memory operand. -/
def rmOf (m : Mem) : Nat := if m.needsSib then 4 else m.base % 8

/-- The displacement bytes. -/
def dispBytes (m : Mem) (n : Nat) : List UInt8 :=
  match m.dispMode n with
  | .d0 => []
  | .d8 q => [(q % 256).toNat.toUInt8]
  | .d32 =>
    [(m.disp % 4294967296).toNat.toUInt8, ((m.disp % 4294967296).toNat / 256).toUInt8,
      ((m.disp % 4294967296).toNat / 65536).toUInt8, ((m.disp % 4294967296).toNat / 16777216).toUInt8]

/-- The bytes after `ModRM`. -/
def tailBytes (m : Mem) (n : Nat) : List UInt8 :=
  (if m.needsSib then [(sib m.scale (m.index.getD 4) m.base).toUInt8] else []) ++ dispBytes m n

theorem bytes_pushModrmMem (b : ByteArray) (reg : Nat) (m : Mem) (n : Nat) :
    bytes (pushModrmMem b reg m n) =
      bytes b ++ ((modrm (modOf m n) reg (rmOf m)).toUInt8 :: tailBytes m n) := by
  unfold pushModrmMem tailBytes modOf rmOf dispBytes
  cases m.dispMode n <;> cases m.needsSib <;>
    simp [bytes_push, pushLe32, List.append_assoc]

/-- The register operand or memory operand of `evexRR` / `evexRM`, as the extension bits, the
    `ModRM.mod` and `ModRM.rm` fields and the bytes after `ModRM`. -/
def evexBytes (op : EvexOp) (reg v x b k : Nat) (z bc : Bool) (md rm : Nat) (tail : List UInt8) :
    List UInt8 :=
  98 :: (evexP0 op reg x b).toUInt8 :: (evexP1 op v).toUInt8 :: (evexP2 op v k z bc).toUInt8 ::
    op.opc.toUInt8 :: (modrm md reg rm).toUInt8 :: tail

theorem bytes_evexRR (op : EvexOp) (b : ByteArray) (reg v rm k : Nat) (z : Bool) :
    bytes (evexRR op b reg v rm k z) =
      bytes b ++ evexBytes op reg v (rm / 16) (rm / 8) k z false 3 rm [] := by
  unfold evexRR evexBytes
  rw [bytes_push, bytes_push, bytes_push, bytes_push, bytes_push, bytes_push]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem bytes_evexRM (op : EvexOp) (b : ByteArray) (reg v : Nat) (m : Mem) (k : Nat)
    (z bc : Bool) :
    bytes (evexRM op b reg v m k z bc) =
      bytes b ++ evexBytes op reg v m.x (m.base / 8) k z bc
        (modOf m (if bc then op.nb else op.n)) (rmOf m)
        (tailBytes m (if bc then op.nb else op.n)) := by
  simp only [evexRM, bytes_pushModrmMem, bytes_push, evexBytes, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

/-- The bytes of the `VEX` prefix. -/
def vexBytes (pp : Pp) (w l : Bool) (reg v x bx : Nat) : List UInt8 :=
  if !w && x % 2 == 0 && bx % 2 == 0 then
    [197, ((reg / 8 + 1) % 2 * 128 + ((15 - v % 16) * 8 + (if l then 4 else 0) + pp.code)).toUInt8]
  else
    [196, ((reg / 8 + 1) % 2 * 128 + (x + 1) % 2 * 64 + (bx + 1) % 2 * 32 + 1).toUInt8,
      ((if w then 128 else 0) + ((15 - v % 16) * 8 + (if l then 4 else 0) + pp.code)).toUInt8]

theorem bytes_pushVex (b : ByteArray) (pp : Pp) (w l : Bool) (reg v x bx : Nat) :
    bytes (pushVex b pp w l reg v x bx) = bytes b ++ vexBytes pp w l reg v x bx := by
  unfold pushVex vexBytes
  dsimp only
  split <;> simp [bytes_push]

theorem bytes_vexRR (op : KOp) (b : ByteArray) (reg v rm : Nat) :
    bytes (vexRR op b reg v rm) =
      bytes b ++ (vexBytes op.pp op.w op.l reg v 0 (rm / 8) ++
        [op.opc.toUInt8, (modrm 3 reg rm).toUInt8]) := by
  simp [vexRR, bytes_push, bytes_pushVex]

theorem bytes_vexRM (op : KOp) (b : ByteArray) (reg : Nat) (m : Mem) :
    bytes (vexRM op b reg m) =
      bytes b ++ (vexBytes op.pp op.w op.l reg 0 m.x (m.base / 8) ++
        (op.opc.toUInt8 :: (modrm (modOf m 1) reg (rmOf m)).toUInt8 :: tailBytes m 1)) := by
  simp [vexRM, bytes_pushModrmMem, bytes_push, bytes_pushVex]

/-! ## 6. Memory operands decode -/

theorem modOf_lt (m : Mem) (n : Nat) : modOf m n < 3 := by
  unfold modOf; split <;> omega

theorem rmOf_lt (m : Mem) : rmOf m < 8 := by
  unfold rmOf; split <;> omega

theorem decodeDisp_dispBytes (m : Mem) (n : Nat) (rest : List UInt8)
    (hlo : -2147483648 ≤ m.disp) (hhi : m.disp < 2147483648) :
    decodeDisp n (modOf m n) (dispBytes m n ++ rest) = some (m.disp, rest) := by
  unfold modOf dispBytes decodeDisp
  cases h : m.dispMode n with
  | d0 => simp [(m.dispMode_d0 n h).1]
  | d8 q =>
    obtain ⟨hq, h1, h2⟩ := m.dispMode_d8_exact n q h
    have hs : signed 128 (q % 256).toNat = q := by
      unfold signed
      split <;> omega
    simp only [Nat.one_ne_zero, ↓reduceIte, List.cons_append, List.nil_append]
    rw [toNat_toUInt8 (by omega), hs, hq]
  | d32 =>
    simp only [List.cons_append, List.nil_append, Nat.reduceEqDiff, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, and_true, reduceCtorEq]
    generalize hu : (m.disp % 4294967296).toNat = u
    have hb : ∀ x : Nat, x.toUInt8.toNat = x % 256 := fun x => by
      simp [Nat.toUInt8, UInt8.toNat_ofNat']
    rw [hb, hb, hb, hb]
    have : u % 256 + 256 * (u / 256 % 256) + 65536 * (u / 65536 % 256) +
        16777216 * (u / 16777216 % 256) = u := by omega
    rw [this]
    unfold signed
    split <;> omega

theorem sib_fields (s i b : Nat) (hs : s < 4) :
    sib s i b / 64 = s ∧ sib s i b / 8 % 8 = i % 8 ∧ sib s i b % 8 = b % 8 := by
  unfold sib; omega

/-- A memory operand is recovered from its extension bits, `ModRM` fields and tail. `vb` is the
    fifth index bit of a vector index, which the encoder puts in `EVEX.V'`. -/
theorem decodeMem_tailBytes (vsib : Bool) (n : Nat) (m : Mem) (rest : List UInt8)
    (hm : MemWf vsib m) :
    decodeMem vsib n (m.x % 2) (m.base / 8) (if vsib then m.index.getD 0 / 16 % 2 else 0)
      (modOf m n) (rmOf m) (tailBytes m n ++ rest) = some (m, rest) := by
  obtain ⟨hbase, hlo, hhi, hscale, hidx⟩ := hm
  have hdisp := decodeDisp_dispBytes m n rest hlo hhi
  have hd0 : modOf m n = 0 → m.base % 8 ≠ 5 := by
    unfold modOf
    cases h : m.dispMode n with
    | d0 => exact fun _ => (m.dispMode_d0 n h).2
    | _ => intro h'; cases h'
  unfold decodeMem rmOf tailBytes
  cases hneed : m.needsSib with
  | true =>
    obtain ⟨s1, s2, s3⟩ := sib_fields m.scale (m.index.getD 4) m.base hscale
    simp only [↓reduceIte, List.cons_append, List.nil_append]
    rw [toNat_toUInt8 (sib_lt _ _ _), s1, s2, s3, hdisp]
    have hn : ¬ (modOf m n = 0 ∧ m.base % 8 = 5) := fun h => hd0 h.1 h.2
    simp only [hn, ↓reduceIte]
    obtain ⟨base, disp, index, scale⟩ := m
    have hb : base / 8 * 8 + base % 8 = base := by omega
    simp only [Mem.x] at *
    cases index with
    | none =>
      obtain ⟨rfl, rfl⟩ := hidx
      simp [hb]
    | some i =>
      simp only [Option.getD_some]
      cases vsib with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hidx ⊢
        have hi : 0 * 16 + i / 8 % 2 * 8 + i % 8 = i := by omega
        simp only [hi, hb, hidx.2, and_false, ↓reduceIte]
      | true =>
        simp only [↓reduceIte] at hidx ⊢
        have hi : i / 16 % 2 * 16 + i / 8 % 2 * 8 + i % 8 = i := by omega
        simp only [hi, hb, Bool.true_eq_false, false_and, ↓reduceIte]
  | false =>
    obtain ⟨base, disp, index, scale⟩ := m
    simp only [Mem.needsSib, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none, beq_eq_false_iff_ne] at hneed
    obtain ⟨rfl, h4⟩ := hneed
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    simp only at hd0 h4 hidx hbase
    obtain ⟨rfl, rfl⟩ := hidx
    have hn : ¬ (modOf ⟨base, disp, none, 0⟩ n = 0 ∧ base % 8 = 5) := fun h => hd0 h.1 h.2
    have hb : base / 8 * 8 + base % 8 = base := by omega
    simp only [h4, hn, ↓reduceIte, hdisp, hb]

/-! ## 7. Prefix fields decode -/

theorem ETag.opc_lt (t : ETag) : t.op.opc < 256 := by cases t <;> decide

theorem KTag.opc_lt (t : KTag) : t.op.opc < 256 := by cases t <;> decide

/-- The opcode fields determine the instruction. -/
theorem ETag.lookup_op (t : ETag) (r3 : Nat) (hr : r3 < 8)
    (hext : ∀ e, t.form.reg = .ext e → e = r3) :
    ETag.lookup t.op.map.code t.op.pp.code t.op.w.toNat t.op.len.code t.op.opc r3 = some t := by
  have key : ∀ t ∈ ETag.all, ∀ r3 < 8,
      (match t.form.reg with | .ext e => e == r3 | _ => true) = true →
      ETag.lookup t.op.map.code t.op.pp.code t.op.w.toNat t.op.len.code t.op.opc r3 = some t := by
    decide +kernel
  refine key t t.mem_all r3 hr ?_
  split
  · rename_i e he; simp [hext e he]
  · rfl

theorem KTag.lookup_op (t : KTag) (isMem : Bool)
    (h : (if isMem then t.form.mem else t.form.rm.isSome) = true) :
    KTag.lookup t.op.pp.code t.op.w.toNat t.op.l.toNat t.op.opc isMem = some t := by
  cases t <;> cases isMem <;> first | rfl | exact absurd h (by decide)

theorem modrm_fields (md reg rm : Nat) (hmd : md < 4) :
    modrm md reg rm / 64 = md ∧ modrm md reg rm / 8 % 8 = reg % 8 ∧
      modrm md reg rm % 8 = rm % 8 := by
  unfold modrm; omega

theorem evexP0_fields (op : EvexOp) (reg x b : Nat) :
    evexP0 op reg x b % 8 = op.map.code ∧ evexP0 op reg x b / 8 % 2 = 0 ∧
    1 - evexP0 op reg x b / 16 % 2 = reg / 16 % 2 ∧
    1 - evexP0 op reg x b / 32 % 2 = b % 2 ∧ 1 - evexP0 op reg x b / 64 % 2 = x % 2 ∧
    1 - evexP0 op reg x b / 128 = reg / 8 % 2 := by
  have := op.map.code_pos
  unfold evexP0
  have h1 := Nat.mod_two_eq_zero_or_one (reg / 8)
  have h2 := Nat.mod_two_eq_zero_or_one x
  have h3 := Nat.mod_two_eq_zero_or_one b
  have h4 := Nat.mod_two_eq_zero_or_one (reg / 16)
  have e1 : (reg / 8 + 1) % 2 = 1 - reg / 8 % 2 := by omega
  have e2 : (x + 1) % 2 = 1 - x % 2 := by omega
  have e3 : (b + 1) % 2 = 1 - b % 2 := by omega
  have e4 : (reg / 16 + 1) % 2 = 1 - reg / 16 % 2 := by omega
  rw [e1, e2, e3, e4]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rw [h1, h2, h3, h4] <;> omega

theorem evexP1_fields (op : EvexOp) (v : Nat) :
    evexP1 op v % 4 = op.pp.code ∧ evexP1 op v / 4 % 2 = 1 ∧
    15 - evexP1 op v / 8 % 16 = v % 16 ∧ evexP1 op v / 128 = op.w.toNat := by
  have := op.pp.code_le
  unfold evexP1
  cases op.w <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] <;>
    omega

theorem evexP2_fields (op : EvexOp) (v k : Nat) (z bc : Bool) :
    evexP2 op v k z bc % 8 = k % 8 ∧ 1 - evexP2 op v k z bc / 8 % 2 = v / 16 % 2 ∧
    decide (evexP2 op v k z bc / 16 % 2 = 1) = bc ∧
    evexP2 op v k z bc / 32 % 4 = op.len.code ∧
    decide (evexP2 op v k z bc / 128 = 1) = z := by
  have := op.len.code_le
  unfold evexP2
  have e : (v / 16 + 1) % 2 = 1 - v / 16 % 2 := by omega
  have h := Nat.mod_two_eq_zero_or_one (v / 16)
  rw [e]
  cases z <;> cases bc <;>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;>
    rcases h with h | h <;> rw [h] <;> omega

theorem RegKind.Ok.lt {c : RegKind} {r : Nat} (h : c.Ok r) (hc : ∀ e, c = .ext e → e < 32) :
    r < 32 := by
  cases c <;> simp only [RegKind.Ok] at h
  · exact h
  · omega
  · omega
  · rw [h]; exact hc _ rfl

theorem ETag.ext_lt (t : ETag) (e : Nat) (h : t.form.reg = .ext e) : e < 8 := by
  revert h; cases t <;> simp only [ETag.form, reduceCtorEq, false_implies] <;>
    (intro h; cases h; decide)

theorem ETag.form_vsib (t : ETag) (h : t.form.vsib = true) :
    t.form.useV = false ∧ t.form.zero = false ∧ t.form.bcast = false ∧ t.form.rm = none := by
  revert h; cases t <;> decide

theorem KTag.form_facts (t : KTag) : t.form.vsib = false ∧ (∀ e, t.form.reg ≠ .ext e) ∧
    t.form.bcast = false ∧ t.form.imm = false ∧ (t.form.mem = true → t.form.useV = false) ∧
    (∀ e, t.form.rm ≠ some (.ext e)) ∧ t.form.rm ≠ some .zmm ∧ t.form.reg ≠ .zmm := by
  cases t <;> simp [KTag.form]

theorem ETag.form_rm (t : ETag) (e : Nat) : t.form.rm ≠ some (.ext e) := by
  cases t <;> simp [ETag.form]

/-! ## 8. Round trip -/

/-- The decoder on the bytes of an `EVEX` encoding whose fields are those of `i`. `hrm` says the
    `ModRM.rm` operand and the bytes after it decode. -/
theorem decodeEvexBody_evexBytes (i : EInsn) (hwf : i.Wf) (v x b md rm : Nat) (bc : Bool)
    (tail rest : List UInt8) (hmd : md < 4)
    (hv : (if i.tag.form.vsib then 0 else v / 16 % 2 * 16) + v % 16 = i.v)
    (hop : (if md = 3 then
              if bc then none else some (Rm.reg (x % 2 * 16 + b % 2 * 8 + rm % 8), tail)
            else
              (decodeMem i.tag.form.vsib (if bc then i.tag.op.nb else i.tag.op.n) (x % 2) (b % 2)
                (if i.tag.form.vsib then v / 16 % 2 else 0) md (rm % 8) tail).map
                fun (m, r) => (Rm.mem m bc, r)) =
      some (i.rm, (if i.tag.form.imm then [i.imm.toUInt8] else []) ++ rest)) :
    decodeEvexBody ((evexBytes i.tag.op i.reg v x b i.k i.z bc md rm tail).drop 1) =
      some (i, rest) := by
  obtain ⟨hreg, _, _, hk, _, _, _, _, himm⟩ := id hwf
  have hreg32 : i.reg < 32 := hreg.lt fun e he => by have := i.tag.ext_lt e he; omega
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := evexP0_fields i.tag.op i.reg x b
  obtain ⟨b1, b2, b3, b4⟩ := evexP1_fields i.tag.op v
  obtain ⟨c1, c2, c3, c4, c5⟩ := evexP2_fields i.tag.op v i.k i.z bc
  obtain ⟨d1, d2, d3⟩ := modrm_fields md i.reg rm hmd
  have hlook := i.tag.lookup_op (i.reg % 8) (Nat.mod_lt _ (by decide)) (fun e he => by
    have hlt := i.tag.ext_lt e he
    rw [he] at hreg
    have hr : i.reg = e := hreg
    omega)
  have hregEq : i.reg / 16 % 2 * 16 + i.reg / 8 % 2 * 8 + i.reg % 8 = i.reg := by omega
  simp only [evexBytes, List.drop_succ_cons, List.drop_zero, decodeEvexBody]
  rw [toNat_toUInt8 (evexP0_lt _ _ _ _), toNat_toUInt8 (evexP1_lt _ _),
    toNat_toUInt8 (evexP2_lt _ _ _ _ _), toNat_toUInt8 (modrm_lt _ _ _),
    toNat_toUInt8 i.tag.opc_lt, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, c1, c2, c3, c4, c5,
    d1, d2, d3, hlook]
  simp only [ne_eq, not_true_eq_false, or_self, ↓reduceIte, hregEq, hv, Nat.mod_eq_of_lt hk]
  rw [hop]
  obtain ⟨tag, reg, v', rm', k, z, imm⟩ := i
  simp only at himm hwf ⊢
  cases hi : tag.form.imm with
  | true =>
    simp only [hi, ↓reduceIte] at himm ⊢
    simp only [List.cons_append, List.nil_append, toNat_toUInt8 himm, hwf, ↓reduceIte]
  | false =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at himm ⊢
    subst himm
    simp only [List.nil_append, hwf, ↓reduceIte]

/-- The bytes of an `EVEX` instruction, appended to anything, are the bytes of the instruction
    alone; and they decode to it. -/
theorem EInsn.push_spec (i : EInsn) (hwf : i.Wf) :
    ∃ l, (∀ b, bytes (i.push b) = bytes b ++ l) ∧
      ∀ rest, decodeList (l ++ rest) = some (.evex i, rest) := by
  obtain ⟨_, hv, hrm, hk, _, _, hz, _, himm⟩ := id hwf
  -- the immediate is one more byte
  have himmB : ∀ (b' : ByteArray), bytes (if i.tag.form.imm then
      Emit.X64Avx512Encoder.push b' i.imm else b') =
      bytes b' ++ (if i.tag.form.imm then [i.imm.toUInt8] else []) := fun b' => by
    split
    · exact bytes_push _ _
    · simp
  suffices h : ∃ (v x b md rm : Nat) (bc : Bool) (tail : List UInt8),
      (∀ b', bytes (match i.rm with
        | .reg r => evexRR i.tag.op b' i.reg i.v r i.k i.z
        | .mem m bc =>
          if i.tag.form.vsib then evexVsib i.tag.op b' i.reg m i.k
          else evexRM i.tag.op b' i.reg i.v m i.k i.z bc) =
        bytes b' ++ evexBytes i.tag.op i.reg v x b i.k i.z bc md rm tail) ∧
      ∀ rest, decodeEvexBody ((evexBytes i.tag.op i.reg v x b i.k i.z bc md rm (tail ++
        ((if i.tag.form.imm then [i.imm.toUInt8] else []) ++ rest))).drop 1) = some (i, rest) by
    obtain ⟨v, x, b, md, rm, bc, tail, h1, h2⟩ := h
    refine ⟨evexBytes i.tag.op i.reg v x b i.k i.z bc md rm tail ++
      (if i.tag.form.imm then [i.imm.toUInt8] else []), fun b' => ?_, fun rest => ?_⟩
    · unfold EInsn.push
      rw [himmB, h1, List.append_assoc]
    · have := h2 rest
      simp only [evexBytes, List.drop_succ_cons, List.drop_zero] at this
      simp only [evexBytes, List.cons_append, List.append_assoc, decodeList]
      rw [this]
      rfl
  cases hr : i.rm with
  | reg r =>
    rw [hr] at hrm
    have hr32 : r < 32 := by
      unfold RmWf at hrm
      cases hc : i.tag.form.rm with
      | none => rw [hc] at hrm; exact hrm.elim
      | some c =>
        rw [hc] at hrm
        exact RegKind.Ok.lt hrm fun e he => absurd (he ▸ hc) (i.tag.form_rm e)
    have hvs : i.tag.form.vsib = false := by
      cases h : i.tag.form.vsib with
      | false => rfl
      | true =>
        have := (i.tag.form_vsib h).2.2.2
        unfold RmWf at hrm
        rw [this] at hrm; exact hrm.elim
    have hv32 : i.v < 32 := by split at hv <;> omega
    refine ⟨i.v, r / 16, r / 8, 3, r, false, [], fun b' => bytes_evexRR _ _ _ _ _ _ _,
      fun rest => ?_⟩
    refine decodeEvexBody_evexBytes i hwf _ _ _ _ _ _ _ _ (by decide) ?_ ?_
    · rw [hvs]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have : r / 16 % 2 * 16 + r / 8 % 2 * 8 + r % 8 = r := by omega
      simp only [↓reduceIte, Bool.false_eq_true, this, hr, List.nil_append]
  | mem m bc =>
    rw [hr] at hrm
    obtain ⟨_, hm, hbc⟩ := hrm
    have hbase : m.base / 8 % 2 = m.base / 8 := by have := hm.1; omega
    have h8 : rmOf m % 8 = rmOf m := Nat.mod_eq_of_lt (rmOf_lt m)
    cases hvs : i.tag.form.vsib with
    | false =>
      rw [hvs] at hm
      have hv32 : i.v < 32 := by split at hv <;> omega
      refine ⟨i.v, m.x, m.base / 8, modOf m (if bc then i.tag.op.nb else i.tag.op.n), rmOf m, bc,
        tailBytes m (if bc then i.tag.op.nb else i.tag.op.n),
        fun b' => bytes_evexRM _ _ _ _ _ _ _ _, fun rest => ?_⟩
      have hmd := modOf_lt m (if bc then i.tag.op.nb else i.tag.op.n)
      refine decodeEvexBody_evexBytes i hwf _ _ _ _ _ _ _ _ (by omega) ?_ ?_
      · rw [hvs]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have := decodeMem_tailBytes false (if bc then i.tag.op.nb else i.tag.op.n) m
          ((if i.tag.form.imm then [i.imm.toUInt8] else []) ++ rest) hm
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [ite_eq_right (by omega), h8, hbase, hvs]
        simp only [Bool.false_eq_true, ↓reduceIte, this, Option.map_some, hr]
    | true =>
      obtain ⟨huse, hzero, hbcast, _⟩ := i.tag.form_vsib hvs
      rw [hvs] at hm
      have hz0 : i.z = false := by
        cases h : i.z with
        | false => rfl
        | true => have := (hz h).2.1; rw [hzero] at this; cases this
      have hbc0 : bc = false := by
        cases bc with
        | false => rfl
        | true => have := hbc rfl; rw [hbcast] at this; cases this
      have hv0 : i.v = 0 := by simpa [huse] using hv
      subst hbc0
      refine ⟨(m.index.getD 0) / 16 % 2 * 16, m.x, m.base / 8, modOf m i.tag.op.n, rmOf m, false,
        tailBytes m i.tag.op.n, fun b' => ?_, fun rest => ?_⟩
      · simp only [↓reduceIte, evexVsib]
        rw [bytes_evexRM, hz0]
        rfl
      have hmd := modOf_lt m i.tag.op.n
      refine decodeEvexBody_evexBytes i hwf _ _ _ _ _ _ _ _ (by omega) ?_ ?_
      · rw [hvs, hv0]; simp only [↓reduceIte]; omega
      · have := decodeMem_tailBytes true i.tag.op.n m
          ((if i.tag.form.imm then [i.imm.toUInt8] else []) ++ rest) hm
        have e : m.index.getD 0 / 16 % 2 * 16 / 16 % 2 = m.index.getD 0 / 16 % 2 := by omega
        simp only [↓reduceIte] at this
        rw [ite_eq_right (by omega), h8, hbase, hvs, e]
        simp only [Bool.false_eq_true, ↓reduceIte, this, Option.map_some, hr]

/-- The two `VEX` prefix forms decode to the same extension bits, `W` and `vvvv L pp` byte. -/
theorem decodeList_vex (t : KTag) (reg v x bx : Nat) (tail : List UInt8)
    (hx : x < 2) (hbx : bx < 2) :
    decodeList (vexBytes t.op.pp t.op.w t.op.l reg v x bx ++ t.op.opc.toUInt8 :: tail) =
      (decodeKBody (reg / 8 % 2) x bx t.op.w.toNat
        ((15 - v % 16) * 8 + (if t.op.l then 4 else 0) + t.op.pp.code)
        (t.op.opc.toUInt8 :: tail)).map fun (i, rest) => (.kop i, rest) := by
  have hp := t.op.pp.code_le
  have h77 : t.op.opc ≠ 0x77 := by cases t <;> decide
  have hopc := toNat_toUInt8 t.opc_lt
  have h2 := Nat.mod_two_eq_zero_or_one (reg / 8)
  generalize hlo : (15 - v % 16) * 8 + (if t.op.l then 4 else 0) + t.op.pp.code = lo
  have hlo128 : lo < 128 := by rw [← hlo]; split <;> omega
  have er : (reg / 8 + 1) % 2 = 1 - reg / 8 % 2 := by omega
  unfold vexBytes
  rw [hlo, er]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨⟨hw, hx0⟩, hb0⟩ := hc
    have hx' : x = 0 := by omega
    have hb' : bx = 0 := by omega
    subst hx' hb'
    have h := toNat_toUInt8 (n := (1 - reg / 8 % 2) * 128 + lo) (by omega)
    have e1 : 1 - ((1 - reg / 8 % 2) * 128 + lo) / 128 = reg / 8 % 2 := by omega
    have e2 : ((1 - reg / 8 % 2) * 128 + lo) % 128 = lo := by omega
    simp only [List.cons_append, List.nil_append, decodeList, h, e1, e2, hopc, h77, hw,
      and_false, ↓reduceIte, Bool.toNat_false]
    rfl
  · have ex : (x + 1) % 2 = 1 - x := by omega
    have eb : (bx + 1) % 2 = 1 - bx := by omega
    rw [ex, eb]
    generalize hq : (1 - reg / 8 % 2) * 128 + (1 - x) * 64 + (1 - bx) * 32 + 1 = q
    have h := toNat_toUInt8 (n := q) (by omega)
    have h' := toNat_toUInt8 (n := (if t.op.w then 128 else 0) + lo) (by split <;> omega)
    have e0 : q % 32 = 1 := by omega
    have e1 : 1 - q / 128 = reg / 8 % 2 := by omega
    have e2 : 1 - q / 64 % 2 = x := by omega
    have e3 : 1 - q / 32 % 2 = bx := by omega
    have e4 : ((if t.op.w then 128 else 0) + lo) / 128 = t.op.w.toNat := by
      cases t.op.w <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
        Bool.toNat_true] <;> omega
    have e5 : ((if t.op.w then 128 else 0) + lo) % 128 = lo := by split <;> omega
    simp only [List.cons_append, List.nil_append, decodeList, h, h', e0, e1, e2, e3, e4, e5]
    rfl

/-- As `EInsn.push_spec`, for opmask instructions. -/
theorem KInsn.push_spec (i : KInsn) (hwf : i.Wf) :
    ∃ l, (∀ b, bytes (i.push b) = bytes b ++ l) ∧
      ∀ rest, decodeList (l ++ rest) = some (.kop i, rest) := by
  obtain ⟨hreg, hv, hrm⟩ := id hwf
  obtain ⟨fvs, fext, fbc, _, fmv, frext, frz, frz'⟩ := i.tag.form_facts
  have hreg16 : i.reg < 16 := by
    unfold RegKind.Ok at hreg
    split at hreg <;> first | omega | (rename_i h; first | exact absurd h frz' | exact absurd h (fext _))
  have hv8 : i.v < 8 := by split at hv <;> omega
  have hp := i.tag.op.pp.code_le
  have hregEq : i.reg / 8 % 2 * 8 + i.reg % 8 = i.reg := by omega
  -- the fields of the last prefix byte
  have hlo : ∀ lo, (15 - i.v % 16) * 8 + (if i.tag.op.l then 4 else 0) + i.tag.op.pp.code = lo →
      lo % 4 = i.tag.op.pp.code ∧ lo / 4 % 2 = i.tag.op.l.toNat ∧ 15 - lo / 8 % 16 = i.v := by
    intro lo h
    cases hl : i.tag.op.l <;> rw [hl] at h <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] at h ⊢ <;>
      omega
  obtain ⟨l1, l2, l3⟩ := hlo _ rfl
  cases hr : i.rm with
  | reg r =>
    rw [hr] at hrm
    have hlook := i.tag.lookup_op false (by
      unfold RmWf at hrm
      cases hc : i.tag.form.rm with
      | none => rw [hc] at hrm; exact hrm.elim
      | some c => rfl)
    have hr16 : r < 16 := by
      unfold RmWf at hrm
      cases hc : i.tag.form.rm with
      | none => rw [hc] at hrm; exact hrm.elim
      | some c =>
        rw [hc] at hrm
        cases c with
        | zmm => exact absurd hc frz
        | ext e => exact absurd hc (frext e)
        | kreg => have h : r < 8 := hrm; omega
        | gpr => exact hrm
    obtain ⟨d1, d2, d3⟩ := modrm_fields 3 i.reg r (by decide)
    refine ⟨_, fun b => by unfold KInsn.push; rw [hr]; exact bytes_vexRR _ _ _ _ _, fun rest => ?_⟩
    have hrEq : r / 8 * 8 + r % 8 = r := by omega
    rw [List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [decodeList_vex i.tag i.reg i.v 0 (r / 8) _ (by decide) (by omega)]
    simp only [decodeKBody, toNat_toUInt8 (modrm_lt _ _ _), toNat_toUInt8 i.tag.opc_lt, d1, d2, d3,
      l1, l2, l3, ne_eq, not_true_eq_false, decide_false, hlook, ↓reduceIte, hrEq, hregEq]
    obtain ⟨tag, reg, v, rm⟩ := i
    simp only at hr hwf ⊢
    subst hr
    simp only [hwf, ↓reduceIte, Option.map_some]
  | mem m bc =>
    rw [hr] at hrm
    obtain ⟨hmem, hm, hbc⟩ := hrm
    have hbc0 : bc = false := by
      cases bc with
      | false => rfl
      | true => have := hbc rfl; rw [fbc] at this; cases this
    subst hbc0
    have hv0 : i.v = 0 := by simpa [fmv hmem] using hv
    have hlook := i.tag.lookup_op true hmem
    have hmd := modOf_lt m 1
    obtain ⟨d1, d2, d3⟩ := modrm_fields (modOf m 1) i.reg (rmOf m) (by omega)
    rw [fvs] at hm
    have hx2 : m.x < 2 := by
      have := hm.2.2.2.2
      unfold Mem.x
      cases hi : m.index with
      | none => simp
      | some j => rw [hi] at this; simp only [Bool.false_eq_true, ↓reduceIte] at this; simp; omega
    have hb2 : m.base / 8 < 2 := by have := hm.1; omega
    refine ⟨_, fun b => by unfold KInsn.push; rw [hr]; exact bytes_vexRM _ _ _ _, fun rest => ?_⟩
    have hdec := decodeMem_tailBytes false 1 m rest hm
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx2] at hdec
    rw [List.append_assoc]
    simp only [List.cons_append]
    rw [decodeList_vex i.tag i.reg 0 m.x (m.base / 8) _ hx2 hb2]
    rw [hv0] at l1 l2 l3
    have hne : ¬ modOf m 1 = 3 := by omega
    simp only [decodeKBody, toNat_toUInt8 (modrm_lt _ _ _), toNat_toUInt8 i.tag.opc_lt, d1, d2, d3,
      l1, l2, l3, ne_eq, hne, not_false_eq_true, decide_true, hlook, ↓reduceIte, hregEq,
      Nat.mod_eq_of_lt (rmOf_lt m), hdec, Option.map_some]
    obtain ⟨tag, reg, v, rm⟩ := i
    simp only at hr hwf hv0 ⊢
    subst hr hv0
    simp only [hwf, ↓reduceIte, Option.map_some]

/-- Every encodable instruction appends the same bytes to any buffer, at least one of them, and
    those bytes decode to it whatever follows. -/
theorem Insn.push_spec (i : Insn) (hwf : i.Wf) :
    ∃ l, l ≠ [] ∧ (∀ b, bytes (i.push b) = bytes b ++ l) ∧
      ∀ rest, decodeList (l ++ rest) = some (i, rest) := by
  suffices h : ∃ l, (∀ b, bytes (i.push b) = bytes b ++ l) ∧
      ∀ rest, decodeList (l ++ rest) = some (i, rest) by
    obtain ⟨l, h1, h2⟩ := h
    refine ⟨l, fun he => ?_, h1, h2⟩
    have := h2 []
    rw [he] at this
    cases this
  cases i with
  | evex i => exact i.push_spec hwf
  | kop i => exact i.push_spec hwf
  | vzeroupper =>
    exact ⟨[0xC5, 0xF8, 0x77], fun b => by
      simp only [Insn.push, Emit.X64Avx512Encoder.vzeroupper, bytes_push, List.append_assoc]; rfl, fun rest => rfl⟩

/-- The decoder's equation at the bytes of `i`. -/
theorem decodeList_encode (i : Insn) (hwf : i.Wf) (rest : List UInt8) :
    decodeList (bytes (encodeEvex i) ++ rest) = some (i, rest) := by
  obtain ⟨l, _, h1, h2⟩ := i.push_spec hwf
  rw [encodeEvex, h1]
  exact h2 rest

/-- Appending to a buffer is appending the instruction's own bytes. -/
theorem push_eq_append (i : Insn) (hwf : i.Wf) (b : ByteArray) :
    i.push b = b ++ encodeEvex i := by
  obtain ⟨l, _, h1, _⟩ := i.push_spec hwf
  apply bytes_ext
  have : bytes (encodeEvex i) = l := by rw [encodeEvex, h1]; rfl
  rw [h1, ← this]
  simp [bytes]

/-- **Decoding inverts encoding, whatever follows.** The instruction and its length are recovered
    from its bytes at the head of any code. -/
theorem decode_encode_append (i : Insn) (hwf : i.Wf) (rest : ByteArray) :
    decodeEvex (encodeEvex i ++ rest) = some (i, (encodeEvex i).size) := by
  have h : (encodeEvex i ++ rest).data.toList = bytes (encodeEvex i) ++ bytes rest := by
    simp [bytes]
  rw [decodeEvex, h, decodeList_encode i hwf]
  simp only [Option.map_some, bytes_length, ByteArray.size_append, Nat.add_sub_cancel]

/-- **Round trip**: `decodeEvex (encodeEvex i) = some (i, (encodeEvex i).size)` for every
    encodable instruction: all registers, masks, broadcasts, displacements and immediates. -/
theorem decode_encode (i : Insn) (hwf : i.Wf) :
    decodeEvex (encodeEvex i) = some (i, (encodeEvex i).size) := by
  have := decode_encode_append i hwf ByteArray.empty
  rwa [ByteArray.append_empty] at this

/-- Two encodable instructions with the same bytes are the same instruction. -/
theorem encode_injective (i j : Insn) (hi : i.Wf) (hj : j.Wf) (h : encodeEvex i = encodeEvex j) :
    i = j := by
  have e := decode_encode i hi
  rw [h, decode_encode j hj] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e.1.symm

/-- **No instruction's bytes begin with another's.** -/
theorem encode_prefix_free (i j : Insn) (hi : i.Wf) (hj : j.Wf) (r : ByteArray)
    (h : encodeEvex j = encodeEvex i ++ r) : i = j ∧ r = ByteArray.empty := by
  have e := decode_encode j hj
  rw [h, decode_encode_append i hi] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  refine ⟨e.1, bytes_ext ?_⟩
  have hs := e.2
  rw [ByteArray.size_append] at hs
  exact List.eq_nil_of_length_eq_zero (by rw [bytes_length]; omega)

theorem encodeEvex_size_pos (i : Insn) (hwf : i.Wf) : 0 < (encodeEvex i).size := by
  obtain ⟨l, h0, h1, _⟩ := i.push_spec hwf
  rw [← bytes_length, encodeEvex, h1]
  exact List.length_pos_iff.mpr (by simpa [bytes] using h0)

/-! ## 9. Streams -/

/-- Pushing a sequence of instructions appends its stream. -/
theorem foldl_push (prog : List Insn) (hwf : ∀ i ∈ prog, i.Wf) :
    ∃ l, prog.length ≤ l.length ∧ (∀ b, bytes (prog.foldl Insn.push b) = bytes b ++ l) ∧
      ∀ fuel, prog.length ≤ fuel → decodeStreamList fuel l = some prog := by
  induction prog with
  | nil => exact ⟨[], Nat.le_refl _, fun b => by simp, fun fuel _ => by cases fuel <;> rfl⟩
  | cons i is ih =>
    obtain ⟨l, h0, h1, h2⟩ := i.push_spec (hwf i (List.mem_cons_self ..))
    obtain ⟨ls, hs0, hs1, hs2⟩ := ih fun j hj => hwf j (List.mem_cons_of_mem _ hj)
    have hpos := List.length_pos_iff.mpr h0
    refine ⟨l ++ ls, by simp only [List.length_cons, List.length_append]; omega,
      fun b => by rw [List.foldl_cons, hs1, h1, List.append_assoc], fun fuel hf => ?_⟩
    obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil h0
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hd := h2 ls
      rw [List.cons_append] at hd ⊢
      simp only [decodeStreamList, hd]
      rw [hs2 fuel (by simpa using hf)]
      rfl

/-- What a run of the emitter appends to a buffer is the stream of the instructions it pushed. -/
theorem foldl_push_eq_append (prog : List Insn) (hwf : ∀ i ∈ prog, i.Wf) (b : ByteArray) :
    prog.foldl Insn.push b = b ++ encodeEvexStream prog := by
  obtain ⟨l, _, h1, _⟩ := foldl_push prog hwf
  apply bytes_ext
  have : bytes (encodeEvexStream prog) = l := by rw [encodeEvexStream, h1]; rfl
  rw [h1, ← this]
  simp [bytes]

/-- **Stream round trip**: a sequence of encodable instructions is recovered from its bytes. -/
theorem decodeStream_encodeStream (prog : List Insn) (hwf : ∀ i ∈ prog, i.Wf) :
    decodeEvexStream (encodeEvexStream prog) = some prog := by
  obtain ⟨l, h0, h1, h2⟩ := foldl_push prog hwf
  have hb : bytes (encodeEvexStream prog) = l := by rw [encodeEvexStream, h1]; rfl
  have hsz : l.length = (encodeEvexStream prog).size := by rw [← hb, bytes_length]
  exact (congrArg (decodeStreamList _) hb).trans (h2 _ (by omega))

/-- Two sequences of encodable instructions with the same bytes are the same sequence. -/
theorem encodeStream_injective (p q : List Insn) (hp : ∀ i ∈ p, i.Wf) (hq : ∀ i ∈ q, i.Wf)
    (h : encodeEvexStream p = encodeEvexStream q) : p = q := by
  have e := decodeStream_encodeStream p hp
  rw [h, decodeStream_encodeStream q hq] at e
  exact (Option.some.inj e).symm

/-! ## 10. The hypotheses are met, and needed -/

/-- `vpaddq zmm31 {k7}{z}, zmm17, qword ptr [r13 + r9*4 - 1024]{1to8}`. -/
def sampleBroadcast : Insn :=
  .evex { tag := .vpaddq, reg := 31, v := 17,
          rm := .mem { base := 13, disp := -1024, index := some 9, scale := 2 } true, k := 7,
          z := true }

/-- The bytes `llvm-mc` gives for that text. -/
theorem sampleBroadcast_bytes : sampleBroadcast.Wf ∧
    (encodeEvex sampleBroadcast).data.toList =
      [0x62, 0x01, 0xF5, 0xD7, 0xD4, 0x7C, 0x8D, 0x80] := by
  decide +kernel

/-- The 16-bit opmask forms, which `tests/avx512_encoder_llvm_mc.py` does not generate, against the
    bytes `llvm-mc` gives: `kandw`, `kandnw`, `korw`, `kxnorw`, `kxorw` of `k3, k2, k1`, and
    `knotw k3, k2`, `kortestw k2, k2`, `ktestw k1, k2`. -/
theorem word_mask_bytes :
    (encodeEvexStream
      (([.kandw, .kandnw, .korw, .kxnorw, .kxorw].map fun t =>
        .kop { tag := t, reg := 3, v := 2, rm := .reg 1 }) ++
      [.kop { tag := .knotw, reg := 3, rm := .reg 2 },
       .kop { tag := .kortestw, reg := 2, rm := .reg 2 },
       .kop { tag := .ktestw, reg := 1, rm := .reg 2 }])).data.toList =
      [0xC5, 0xEC, 0x41, 0xD9, 0xC5, 0xEC, 0x42, 0xD9, 0xC5, 0xEC, 0x45, 0xD9,
       0xC5, 0xEC, 0x46, 0xD9, 0xC5, 0xEC, 0x47, 0xD9, 0xC5, 0xF8, 0x44, 0xDA,
       0xC5, 0xF8, 0x98, 0xD2, 0xC5, 0xF8, 0x99, 0xCA] := by
  decide +kernel

/-- The memory operand of a decoded instruction. -/
def memOf (r : Option (Insn × Nat)) : Option Mem :=
  match r with
  | some (.evex i, _) => match i.rm with | .mem m _ => some m | .reg _ => none
  | _ => none

/-- `vmovdqa64 zmm0, [m]`. -/
def loadOf (m : Mem) : Insn := .evex { tag := .vmovdqa64Ld, reg := 0, rm := .mem m false }

/-- Without the bound on the displacement the round trip fails: `disp32` keeps 32 bits. -/
theorem disp_bound_needed :
    (memOf (decodeEvex (encodeEvex (loadOf { base := 0, disp := 4294971392 })))).map (·.disp) =
      some 4096 := by
  decide +kernel

/-- `rsp` cannot be an index: its number means "no index". -/
theorem index_rsp_needed :
    (memOf (decodeEvex (encodeEvex (loadOf { base := 0, index := some 4 })))).map (·.index) =
      some none := by
  decide +kernel

/-- A decoder that read `disp8` without the scale `N` would be wrong: the byte is `1`, the
    displacement `64`. -/
theorem disp8_is_scaled :
    (encodeEvex (loadOf { base := 0, disp := 64 })).data.toList.getLast? = some 1 ∧
    (memOf (decodeEvex (encodeEvex (loadOf { base := 0, disp := 64 })))).map (·.disp) =
      some 64 := by
  decide +kernel

/-- Bytes no encodable instruction has are rejected: `vpaddq` with zeroing and no mask, and a
    gather without a mask. -/
theorem decoder_rejects :
    (decodeEvex ⟨#[0x62, 0xF1, 0xF5, 0xC8, 0xD4, 0xC2]⟩).isNone ∧
    (decodeEvex ⟨#[0x62, 0xF2, 0xFD, 0x48, 0x91, 0x04, 0xC8]⟩).isNone ∧
    (decodeEvex ⟨#[0x62, 0xF1, 0xF5, 0xC9, 0xD4, 0xC2]⟩).isSome ∧
    (decodeEvex ⟨#[0x62, 0xF2, 0xFD, 0x49, 0x91, 0x04, 0xC8]⟩).isSome := by
  decide +kernel

#trjitt_verify_axioms decodeMem_tailBytes
#trjitt_verify_axioms ETag.lookup_op
#trjitt_verify_axioms KTag.lookup_op
#trjitt_verify_axioms EInsn.push_spec
#trjitt_verify_axioms KInsn.push_spec
#trjitt_verify_axioms Insn.push_spec
#trjitt_verify_axioms push_eq_append
#trjitt_verify_axioms decode_encode_append
#trjitt_verify_axioms decode_encode
#trjitt_verify_axioms encode_injective
#trjitt_verify_axioms encode_prefix_free
#trjitt_verify_axioms foldl_push_eq_append
#trjitt_verify_axioms decodeStream_encodeStream
#trjitt_verify_axioms encodeStream_injective
#trjitt_verify_axioms sampleBroadcast_bytes
#trjitt_verify_axioms word_mask_bytes
#trjitt_verify_axioms disp_bound_needed
#trjitt_verify_axioms index_rsp_needed
#trjitt_verify_axioms disp8_is_scaled
#trjitt_verify_axioms decoder_rejects

end Trjitt.Avx512CodecSound
