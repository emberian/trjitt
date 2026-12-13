import Arm.Exec
import Trjitt.AxiomGate
import Trjitt.CostedIsa
import Trjitt.Tactics.LnsymSim

/-!
# Certified 32-Bit ARMv8-A Word Encoder & `CostedIsa` Bridge (`Trjitt.Emit.Arm64Encoder`)

Encodes the AArch64 instruction subset used by the Solana sBPF JIT compiler into 32-bit
`BitVec 32` words and proves **universal (`∀ rd rn rm imm ...`) decoder certification
theorems** directly against Amazon `awslabs` / Lean FRO's `LNSym` `decode_raw_inst`.

Also provides:
1. Pure-kernel single-step `LNSym` `stepi` execution lemmas for emitted instructions.
2. An explicit, transparent ARMv8-A `UDIV`/`SDIV`/`MSUB` extension (`exec_inst_arm64`,
   `stepi_arm64`, `run_arm64`) that is proved identical to unmodified `LNSym.stepi` on every
   instruction implemented in upstream `LNSym` (`stepi_arm64_eq_lnsym`), filling in only the
   three ARMv8-A DDI 0487 opcodes (`UDIV`, `SDIV`, `MSUB`) that upstream `LNSym` decodes in
   `Arm/Decode.lean` but returns `StateError.Unimplemented` for in `Arm/Insts/DPR`.
3. `lnsymCostedIsa`: full `Trjitt.Machine.CostedIsa` instantiation over `LNSym` `ArmState`
   enforcing W^X page permissions and ARMv8 weak instruction-cache coherence.

Strictly standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`);
ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`.
-/

namespace Trjitt.Emit.Arm64Encoder

open BitVec
open Trjitt.Tactics.LnsymSim
open Trjitt.Machine

/-! ## 1. ARMv8-A Condition Codes & Word Packing Helpers -/

namespace Cond
abbrev eq : BitVec 4 := 0x0#4  -- Z == 1
abbrev ne : BitVec 4 := 0x1#4  -- Z == 0
abbrev cs : BitVec 4 := 0x2#4  -- C == 1 (unsigned >=, HS)
abbrev hs : BitVec 4 := 0x2#4
abbrev cc : BitVec 4 := 0x3#4  -- C == 0 (unsigned <, LO)
abbrev lo : BitVec 4 := 0x3#4
abbrev mi : BitVec 4 := 0x4#4  -- N == 1 (negative)
abbrev pl : BitVec 4 := 0x5#4  -- N == 0 (non-negative)
abbrev hi : BitVec 4 := 0x8#4  -- C == 1 && Z == 0 (unsigned >)
abbrev ls : BitVec 4 := 0x9#4  -- !(C == 1 && Z == 0) (unsigned <=)
abbrev ge : BitVec 4 := 0xa#4  -- N == V (signed >=)
abbrev lt : BitVec 4 := 0xb#4  -- N != V (signed <)
abbrev gt : BitVec 4 := 0xc#4  -- Z == 0 && N == V (signed >)
abbrev le : BitVec 4 := 0xd#4  -- !(Z == 0 && N == V) (signed <=)
abbrev al : BitVec 4 := 0xe#4  -- always
end Cond

/-- Convert a list of 32-bit ARMv8-A words into a little-endian `ByteArray`. -/
def wordsToBytes (ws : Array (BitVec 32)) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (ws.size * 4)
  for w in ws do
    let u : UInt32 := UInt32.ofBitVec w
    out := out.push (u &&& 0xFF).toUInt8
    out := out.push ((u >>> 8) &&& 0xFF).toUInt8
    out := out.push ((u >>> 16) &&& 0xFF).toUInt8
    out := out.push ((u >>> 24) &&& 0xFF).toUInt8
  return out

/-- Decode 4 little-endian bytes from `ByteMem` at `addr` into a `BitVec 32`. -/
@[inline] def fetchWordLE (mem : ByteMem) (addr : Nat) : BitVec 32 :=
  let b0 := BitVec.ofNat 32 (mem addr).toNat
  let b1 := BitVec.ofNat 32 (mem (addr + 1)).toNat <<< 8
  let b2 := BitVec.ofNat 32 (mem (addr + 2)).toNat <<< 16
  let b3 := BitVec.ofNat 32 (mem (addr + 3)).toNat <<< 24
  b0 ||| b1 ||| b2 ||| b3

/-! ## 2. 32-Bit ARMv8-A Instruction Word Encoders -/

/-! ### 2.1 Data Processing (Immediate) — `DPI` -/

/-- `ADD Xd, Xn, #imm12 {, LSL #12}` (`sf=1, op=0, S=0`). -/
def encodeAddImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0x91000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADDS Xd, Xn, #imm12 {, LSL #12}` (`sf=1, op=0, S=1`). -/
def encodeAddsImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0xb1000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUB Xd, Xn, #imm12 {, LSL #12}` (`sf=1, op=1, S=0`). -/
def encodeSubImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0xd1000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUBS Xd, Xn, #imm12 {, LSL #12}` (`sf=1, op=1, S=1`, `CMP` when `rd = 31#5`). -/
def encodeSubsImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0xf1000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADD Wd, Wn, #imm12 {, LSL #12}` (`sf=0, op=0, S=0`). -/
def encodeAddImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0x11000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADDS Wd, Wn, #imm12 {, LSL #12}` (`sf=0, op=0, S=1`). -/
def encodeAddsImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0x31000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUB Wd, Wn, #imm12 {, LSL #12}` (`sf=0, op=1, S=0`). -/
def encodeSubImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0x51000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUBS Wd, Wn, #imm12 {, LSL #12}` (`sf=0, op=1, S=1`). -/
def encodeSubsImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  0x71000000#32 ||| (sh.setWidth 32 <<< 22) ||| (imm12.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOVZ Xd, #imm16, LSL #(hw * 16)` (`sf=1, opc=10`). -/
def encodeMovz64 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2 := 0#2) : BitVec 32 :=
  0xd2800000#32 ||| (hw.setWidth 32 <<< 21) ||| (imm16.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOVN Xd, #imm16, LSL #(hw * 16)` (`sf=1, opc=00`). -/
def encodeMovn64 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2 := 0#2) : BitVec 32 :=
  0x92800000#32 ||| (hw.setWidth 32 <<< 21) ||| (imm16.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOVK Xd, #imm16, LSL #(hw * 16)` (`sf=1, opc=11`). -/
def encodeMovk64 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 :=
  0xf2800000#32 ||| (hw.setWidth 32 <<< 21) ||| (imm16.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOVZ Wd, #imm16, LSL #(hw * 16)` (`sf=0, opc=10`). -/
def encodeMovz32 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2 := 0#2) : BitVec 32 :=
  0x52800000#32 ||| (hw.setWidth 32 <<< 21) ||| (imm16.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOVN Wd, #imm16, LSL #(hw * 16)` (`sf=0, opc=00`). -/
def encodeMovn32 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2 := 0#2) : BitVec 32 :=
  0x12800000#32 ||| (hw.setWidth 32 <<< 21) ||| (imm16.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOVK Wd, #imm16, LSL #(hw * 16)` (`sf=0, opc=11`). -/
def encodeMovk32 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 :=
  0x72800000#32 ||| (hw.setWidth 32 <<< 21) ||| (imm16.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `UBFM Xd, Xn, #immr, #imms` (`sf=1, opc=10, N=1`: `LSL`/`LSR` imm, `UXTH`, `UBFX`). -/
def encodeUbfm64 (rd rn : BitVec 5) (immr imms : BitVec 6) : BitVec 32 :=
  0xd3400000#32 ||| (immr.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SBFM Xd, Xn, #immr, #imms` (`sf=1, opc=00, N=1`: `ASR` imm, `SXTW` = `immr=0, imms=31`). -/
def encodeSbfm64 (rd rn : BitVec 5) (immr imms : BitVec 6) : BitVec 32 :=
  0x93400000#32 ||| (immr.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SXTW Xd, Wn` (`SBFM Xd, Xn, #0, #31`). -/
def encodeSxtw (rd rn : BitVec 5) : BitVec 32 :=
  encodeSbfm64 rd rn 0#6 31#6

/-- `UXTH Xd, Wn` (`UBFM Xd, Xn, #0, #15`, zeroes bits `[63:16]`). -/
def encodeUxth64 (rd rn : BitVec 5) : BitVec 32 :=
  encodeUbfm64 rd rn 0#6 15#6

/-- `LSL Xd, Xn, #sh` (`sh ∈ [1, 63]` -> `UBFM Xd, Xn, #(64-sh), #(63-sh)`). -/
def encodeLslImm64 (rd rn : BitVec 5) (sh : Nat) : BitVec 32 :=
  encodeUbfm64 rd rn (BitVec.ofNat 6 ((64 - sh) % 64)) (BitVec.ofNat 6 (63 - sh))

/-- `LSR Xd, Xn, #sh` (`UBFM Xd, Xn, #sh, #63`). -/
def encodeLsrImm64 (rd rn : BitVec 5) (sh : BitVec 6) : BitVec 32 :=
  encodeUbfm64 rd rn sh 63#6

/-! ### 2.2 Data Processing (Register) — `DPR` -/

/-- `ADD Xd, Xn, Xm {, shift #imm6}` (`sf=1, op=0, S=0`). -/
def encodeAddReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x8b000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADDS Xd, Xn, Xm {, shift #imm6}` (`sf=1, op=0, S=1`). -/
def encodeAddsReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0xab000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUB Xd, Xn, Xm {, shift #imm6}` (`sf=1, op=1, S=0`). -/
def encodeSubReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0xcb000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUBS Xd, Xn, Xm {, shift #imm6}` (`sf=1, op=1, S=1`, `CMP Xn, Xm` when `rd = 31#5`). -/
def encodeSubsReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0xeb000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADD Wd, Wn, Wm {, shift #imm6}` (`sf=0, op=0, S=0`). -/
def encodeAddReg32 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x0b000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUB Wd, Wn, Wm {, shift #imm6}` (`sf=0, op=1, S=0`). -/
def encodeSubReg32 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x4b000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUBS Wd, Wn, Wm {, shift #imm6}` (`sf=0, op=1, S=1`, `CMP Wn, Wm` when `rd = 31#5`). -/
def encodeSubsReg32 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x6b000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `AND Xd, Xn, Xm` (`sf=1, opc=00, N=0`). -/
def encodeAndReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x8a000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ORR Xd, Xn, Xm` (`sf=1, opc=01, N=0`, `MOV Xd, Xm` when `rn = 31#5`). -/
def encodeOrrReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0xaa000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `EOR Xd, Xn, Xm` (`sf=1, opc=10, N=0`). -/
def encodeEorReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0xca000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ANDS Xd, Xn, Xm` (`sf=1, opc=11, N=0`, `TST Xn, Xm` when `rd = 31#5`). -/
def encodeAndsReg64 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0xea000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `AND Wd, Wn, Wm` (`sf=0, opc=00, N=0`). -/
def encodeAndReg32 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x0a000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ORR Wd, Wn, Wm` (`sf=0, opc=01, N=0`, `MOV Wd, Wm` when `rn = 31#5`, zero-extending to 64 bits). -/
def encodeOrrReg32 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x2a000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `EOR Wd, Wn, Wm` (`sf=0, opc=10, N=0`). -/
def encodeEorReg32 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x4a000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ANDS Wd, Wn, Wm` (`sf=0, opc=11, N=0`, `TST Wn, Wm` when `rd = 31#5`). -/
def encodeAndsReg32 (rd rn rm : BitVec 5) (shift : BitVec 2 := 0#2) (imm6 : BitVec 6 := 0#6) : BitVec 32 :=
  0x6a000000#32 ||| (shift.setWidth 32 <<< 22) ||| (rm.setWidth 32 <<< 16) |||
    (imm6.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Aliases: `MOV`, `NEG`, `CMP`, `TST`. -/
abbrev encodeMovReg64 (rd rm : BitVec 5) : BitVec 32 := encodeOrrReg64 rd 31#5 rm
abbrev encodeMovReg32 (rd rm : BitVec 5) : BitVec 32 := encodeOrrReg32 rd 31#5 rm
abbrev encodeNegReg64 (rd rm : BitVec 5) : BitVec 32 := encodeSubReg64 rd 31#5 rm
abbrev encodeNegReg32 (rd rm : BitVec 5) : BitVec 32 := encodeSubReg32 rd 31#5 rm
abbrev encodeCmpReg64 (rn rm : BitVec 5) : BitVec 32 := encodeSubsReg64 31#5 rn rm
abbrev encodeCmpReg32 (rn rm : BitVec 5) : BitVec 32 := encodeSubsReg32 31#5 rn rm
abbrev encodeCmpImm64 (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encodeSubsImm64 31#5 rn imm12
abbrev encodeTstReg64 (rn rm : BitVec 5) : BitVec 32 := encodeAndsReg64 31#5 rn rm
abbrev encodeTstReg32 (rn rm : BitVec 5) : BitVec 32 := encodeAndsReg32 31#5 rn rm

/-- `LSLV Xd, Xn, Xm` (`sf=1, S=0, opcode=001000`). -/
def encodeLslv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac02000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `LSRV Xd, Xn, Xm` (`sf=1, S=0, opcode=001001`). -/
def encodeLsrv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac02400#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ASRV Xd, Xn, Xm` (`sf=1, S=0, opcode=001010`). -/
def encodeAsrv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac02800#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `LSLV Wd, Wn, Wm` (`sf=0, S=0, opcode=001000`). -/
def encodeLslv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac02000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `LSRV Wd, Wn, Wm` (`sf=0, S=0, opcode=001001`). -/
def encodeLsrv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac02400#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ASRV Wd, Wn, Wm` (`sf=0, S=0, opcode=001010`). -/
def encodeAsrv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac02800#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `UDIV Xd, Xn, Xm` (`sf=1, S=0, opcode=000010`). -/
def encodeUdiv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac00800#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SDIV Xd, Xn, Xm` (`sf=1, S=0, opcode=000011`). -/
def encodeSdiv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac00c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `UDIV Wd, Wn, Wm` (`sf=0, S=0, opcode=000010`). -/
def encodeUdiv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac00800#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SDIV Wd, Wn, Wm` (`sf=0, S=0, opcode=000011`). -/
def encodeSdiv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac00c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MADD Xd, Xn, Xm, Xa` (`sf=1, op54=00, op31=000, o0=0`). -/
def encodeMadd64 (rd rn rm ra : BitVec 5) : BitVec 32 :=
  0x9b000000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MSUB Xd, Xn, Xm, Xa` (`sf=1, op54=00, op31=000, o0=1`: `Xa - Xn * Xm`). -/
def encodeMsub64 (rd rn rm ra : BitVec 5) : BitVec 32 :=
  0x9b008000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MADD Wd, Wn, Wm, Wa` (`sf=0, op54=00, op31=000, o0=0`). -/
def encodeMadd32 (rd rn rm ra : BitVec 5) : BitVec 32 :=
  0x1b000000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MSUB Wd, Wn, Wm, Wa` (`sf=0, op54=00, op31=000, o0=1`). -/
def encodeMsub32 (rd rn rm ra : BitVec 5) : BitVec 32 :=
  0x1b008000#32 ||| (rm.setWidth 32 <<< 16) ||| (ra.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `UMULH Xd, Xn, Xm` (`sf=1, op54=00, op31=110, o0=0, Ra=31#5`). -/
def encodeUmulh64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9bc07c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SMULH Xd, Xn, Xm` (`sf=1, op54=00, op31=010, o0=0, Ra=31#5`). -/
def encodeSmulh64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9b407c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

abbrev encodeMul64 (rd rn rm : BitVec 5) : BitVec 32 := encodeMadd64 rd rn rm 31#5
abbrev encodeMul32 (rd rn rm : BitVec 5) : BitVec 32 := encodeMadd32 rd rn rm 31#5

/-- `REV16 Wd, Wn` (`sf=0, S=0, opcode2=00000, opcode=000001`). -/
def encodeRev16_32 (rd rn : BitVec 5) : BitVec 32 :=
  0x5ac00400#32 ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `REV Wd, Wn` (`sf=0, S=0, opcode2=00000, opcode=000010`: 32-bit byte reverse, zero-extended to 64). -/
def encodeRev32 (rd rn : BitVec 5) : BitVec 32 :=
  0x5ac00800#32 ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `REV Xd, Xn` (`sf=1, S=0, opcode2=00000, opcode=000011`: 64-bit byte reverse). -/
def encodeRev64 (rd rn : BitVec 5) : BitVec 32 :=
  0xdac00c00#32 ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-! ### 2.3 Branches — `BR` -/

/-- `B #imm26` (PC-relative unconditional branch, `offset = signExtend 64 (imm26 ++ 00#2)`). -/
def encodeB (imm26 : BitVec 26) : BitVec 32 :=
  0x14000000#32 ||| imm26.setWidth 32

/-- `BL #imm26` (PC-relative branch with link to `x30`). -/
def encodeBl (imm26 : BitVec 26) : BitVec 32 :=
  0x94000000#32 ||| imm26.setWidth 32

/-- `B.cond #imm19` (`o0 = 0#1`). -/
def encodeBcond (cond : BitVec 4) (imm19 : BitVec 19) : BitVec 32 :=
  0x54000000#32 ||| (imm19.setWidth 32 <<< 5) ||| cond.setWidth 32

/-- `CBZ Xt, #imm19` (`sf=1, op=0`). -/
def encodeCbz64 (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 :=
  0xb4000000#32 ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `CBNZ Xt, #imm19` (`sf=1, op=1`). -/
def encodeCbnz64 (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 :=
  0xb5000000#32 ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `CBZ Wt, #imm19` (`sf=0, op=0`). -/
def encodeCbz32 (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 :=
  0x34000000#32 ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `CBNZ Wt, #imm19` (`sf=0, op=1`). -/
def encodeCbnz32 (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 :=
  0x35000000#32 ||| (imm19.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `BR Xn` (`opc=0000, op2=11111, op3=000000, op4=00000`). -/
def encodeBr (rn : BitVec 5) : BitVec 32 :=
  0xd61f0000#32 ||| (rn.setWidth 32 <<< 5)

/-- `BLR Xn` (`opc=0001, op2=11111, op3=000000, op4=00000`). -/
def encodeBlr (rn : BitVec 5) : BitVec 32 :=
  0xd63f0000#32 ||| (rn.setWidth 32 <<< 5)

/-- `RET {Xn}` (`opc=0010, op2=11111, op3=000000, op4=00000`, default `x30`). -/
def encodeRet (rn : BitVec 5 := 30#5) : BitVec 32 :=
  0xd65f0000#32 ||| (rn.setWidth 32 <<< 5)

/-- `NOP` (`CRm=0000, op2=000`). -/
def encodeNop : BitVec 32 :=
  0xd503201f#32

/-! ### 2.4 Loads & Stores — `LDST` -/

/-- `LDR Xt, [Xn, #(imm12 * 8)]` (`size=11, V=0, opc=01`). -/
def encodeLdr64 (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0xf9400000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `STR Xt, [Xn, #(imm12 * 8)]` (`size=11, V=0, opc=00`). -/
def encodeStr64 (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0xf9000000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `LDR Wt, [Xn, #(imm12 * 4)]` (`size=10, V=0, opc=01`). -/
def encodeLdr32 (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0xb9400000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `STR Wt, [Xn, #(imm12 * 4)]` (`size=10, V=0, opc=00`). -/
def encodeStr32 (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0xb9000000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `LDRH Wt, [Xn, #(imm12 * 2)]` (`size=01, V=0, opc=01`). -/
def encodeLdrh (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0x79400000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `STRH Wt, [Xn, #(imm12 * 2)]` (`size=01, V=0, opc=00`). -/
def encodeStrh (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0x79000000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `LDRB Wt, [Xn, #imm12]` (`size=00, V=0, opc=01`). -/
def encodeLdrb (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0x39400000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `STRB Wt, [Xn, #imm12]` (`size=00, V=0, opc=00`). -/
def encodeStrb (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  0x39000000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `LDUR Xt, [Xn, #simm9]` (`size=11, VR=0, opc=01`). -/
def encodeLdur64 (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0xf8400000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `STUR Xt, [Xn, #simm9]` (`size=11, VR=0, opc=00`). -/
def encodeStur64 (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0xf8000000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `STP Xt, Xt2, [Xn, #(imm7 * 8)]!` (64-bit pre-indexed store pair, `opc=10, V=0, L=0`). -/
def encodeStp64Pre (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xa9800000#32 ||| (imm7.setWidth 32 <<< 15) ||| (rt2.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `LDP Xt, Xt2, [Xn], #(imm7 * 8)` (64-bit post-indexed load pair, `opc=10, V=0, L=1`). -/
def encodeLdp64Post (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xa8c00000#32 ||| (imm7.setWidth 32 <<< 15) ||| (rt2.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `STP Xt, Xt2, [Xn, #(imm7 * 8)]` (64-bit signed-offset store pair, `opc=10, V=0, L=0`). -/
def encodeStp64Signed (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xa9000000#32 ||| (imm7.setWidth 32 <<< 15) ||| (rt2.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-- `LDP Xt, Xt2, [Xn, #(imm7 * 8)]` (64-bit signed-offset load pair, `opc=10, V=0, L=1`). -/
def encodeLdp64Signed (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xa9400000#32 ||| (imm7.setWidth 32 <<< 15) ||| (rt2.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

/-! ## 3. Universal (`∀`) `LNSym` `decode_raw_inst` Certification Theorems -/

section DecodeCerts

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAddImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeAddImm64 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 1#1, op := 0#1, S := 0#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeAddImm64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAddsImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeAddsImm64 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 1#1, op := 0#1, S := 1#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeAddsImm64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeSubImm64 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 1#1, op := 1#1, S := 0#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeSubImm64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubsImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeSubsImm64 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 1#1, op := 1#1, S := 1#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeSubsImm64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAddImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeAddImm32 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 0#1, op := 0#1, S := 0#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeAddImm32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeSubImm32 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 0#1, op := 1#1, S := 0#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeSubImm32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubsImm32 (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    decode_raw_inst (encodeSubsImm32 rd rn imm12 sh) =
      some (.DPI (.Add_sub_imm { sf := 0#1, op := 1#1, S := 1#1, sh, imm12, Rn := rn, Rd := rd })) := by
  unfold encodeSubsImm32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMovz64 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode_raw_inst (encodeMovz64 rd imm16 hw) =
      some (.DPI (.Move_wide_imm { sf := 1#1, opc := 0b10#2, hw, imm16, Rd := rd })) := by
  unfold encodeMovz64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMovn64 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode_raw_inst (encodeMovn64 rd imm16 hw) =
      some (.DPI (.Move_wide_imm { sf := 1#1, opc := 0b00#2, hw, imm16, Rd := rd })) := by
  unfold encodeMovn64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMovk64 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode_raw_inst (encodeMovk64 rd imm16 hw) =
      some (.DPI (.Move_wide_imm { sf := 1#1, opc := 0b11#2, hw, imm16, Rd := rd })) := by
  unfold encodeMovk64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMovz32 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode_raw_inst (encodeMovz32 rd imm16 hw) =
      some (.DPI (.Move_wide_imm { sf := 0#1, opc := 0b10#2, hw, imm16, Rd := rd })) := by
  unfold encodeMovz32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMovk32 (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode_raw_inst (encodeMovk32 rd imm16 hw) =
      some (.DPI (.Move_wide_imm { sf := 0#1, opc := 0b11#2, hw, imm16, Rd := rd })) := by
  unfold encodeMovk32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeUbfm64 (rd rn : BitVec 5) (immr imms : BitVec 6) :
    decode_raw_inst (encodeUbfm64 rd rn immr imms) =
      some (.DPI (.Bitfield { sf := 1#1, opc := 0b10#2, N := 1#1, immr, imms, Rn := rn, Rd := rd })) := by
  unfold encodeUbfm64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSbfm64 (rd rn : BitVec 5) (immr imms : BitVec 6) :
    decode_raw_inst (encodeSbfm64 rd rn immr imms) =
      some (.DPI (.Bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr, imms, Rn := rn, Rd := rd })) := by
  unfold encodeSbfm64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAddReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeAddReg64 rd rn rm shift imm6) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 0#1, S := 0#1, shift, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeAddReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAddsReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeAddsReg64 rd rn rm shift imm6) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 0#1, S := 1#1, shift, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeAddsReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeSubReg64 rd rn rm shift imm6) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 0#1, shift, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeSubReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubsReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeSubsReg64 rd rn rm shift imm6) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 1#1, shift, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeSubsReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAddReg32 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeAddReg32 rd rn rm shift imm6) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 0#1, op := 0#1, S := 0#1, shift, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeAddReg32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubReg32 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeSubReg32 rd rn rm shift imm6) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 0#1, op := 1#1, S := 0#1, shift, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeSubReg32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSubsReg32 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeSubsReg32 rd rn rm shift imm6) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 0#1, op := 1#1, S := 1#1, shift, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeSubsReg32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAndReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeAndReg64 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b00#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeAndReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeOrrReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeOrrReg64 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b01#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeOrrReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeEorReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeEorReg64 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b10#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeEorReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAndsReg64 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeAndsReg64 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b11#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeAndsReg64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAndReg32 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeAndReg32 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 0#1, opc := 0b00#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeAndReg32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeOrrReg32 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeOrrReg32 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 0#1, opc := 0b01#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeOrrReg32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeEorReg32 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeEorReg32 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 0#1, opc := 0b10#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeEorReg32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAndsReg32 (rd rn rm : BitVec 5) (shift : BitVec 2) (imm6 : BitVec 6) :
    decode_raw_inst (encodeAndsReg32 rd rn rm shift imm6) =
      some (.DPR (.Logical_shifted_reg
        { sf := 0#1, opc := 0b11#2, shift, N := 0#1, Rm := rm, imm6, Rn := rn, Rd := rd })) := by
  unfold encodeAndsReg32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLslv64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeLslv64 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 1#1, S := 0#1, Rm := rm, opcode := 0b001000#6, Rn := rn, Rd := rd })) := by
  unfold encodeLslv64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLsrv64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeLsrv64 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 1#1, S := 0#1, Rm := rm, opcode := 0b001001#6, Rn := rn, Rd := rd })) := by
  unfold encodeLsrv64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAsrv64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeAsrv64 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 1#1, S := 0#1, Rm := rm, opcode := 0b001010#6, Rn := rn, Rd := rd })) := by
  unfold encodeAsrv64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLslv32 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeLslv32 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 0#1, S := 0#1, Rm := rm, opcode := 0b001000#6, Rn := rn, Rd := rd })) := by
  unfold encodeLslv32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLsrv32 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeLsrv32 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 0#1, S := 0#1, Rm := rm, opcode := 0b001001#6, Rn := rn, Rd := rd })) := by
  unfold encodeLsrv32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeAsrv32 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeAsrv32 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 0#1, S := 0#1, Rm := rm, opcode := 0b001010#6, Rn := rn, Rd := rd })) := by
  unfold encodeAsrv32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeUdiv64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeUdiv64 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 1#1, S := 0#1, Rm := rm, opcode := 0b000010#6, Rn := rn, Rd := rd })) := by
  unfold encodeUdiv64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSdiv64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSdiv64 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 1#1, S := 0#1, Rm := rm, opcode := 0b000011#6, Rn := rn, Rd := rd })) := by
  unfold encodeSdiv64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeUdiv32 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeUdiv32 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 0#1, S := 0#1, Rm := rm, opcode := 0b000010#6, Rn := rn, Rd := rd })) := by
  unfold encodeUdiv32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSdiv32 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSdiv32 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 0#1, S := 0#1, Rm := rm, opcode := 0b000011#6, Rn := rn, Rd := rd })) := by
  unfold encodeSdiv32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMadd64 (rd rn rm ra : BitVec 5) :
    decode_raw_inst (encodeMadd64 rd rn rm ra) =
      some (.DPR (.Data_processing_three_source
        { sf := 1#1, op54 := 0b00#2, op31 := 0b000#3, Rm := rm, o0 := 0#1, Ra := ra, Rn := rn, Rd := rd })) := by
  unfold encodeMadd64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMsub64 (rd rn rm ra : BitVec 5) :
    decode_raw_inst (encodeMsub64 rd rn rm ra) =
      some (.DPR (.Data_processing_three_source
        { sf := 1#1, op54 := 0b00#2, op31 := 0b000#3, Rm := rm, o0 := 1#1, Ra := ra, Rn := rn, Rd := rd })) := by
  unfold encodeMsub64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMadd32 (rd rn rm ra : BitVec 5) :
    decode_raw_inst (encodeMadd32 rd rn rm ra) =
      some (.DPR (.Data_processing_three_source
        { sf := 0#1, op54 := 0b00#2, op31 := 0b000#3, Rm := rm, o0 := 0#1, Ra := ra, Rn := rn, Rd := rd })) := by
  unfold encodeMadd32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeMsub32 (rd rn rm ra : BitVec 5) :
    decode_raw_inst (encodeMsub32 rd rn rm ra) =
      some (.DPR (.Data_processing_three_source
        { sf := 0#1, op54 := 0b00#2, op31 := 0b000#3, Rm := rm, o0 := 1#1, Ra := ra, Rn := rn, Rd := rd })) := by
  unfold encodeMsub32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeUmulh64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeUmulh64 rd rn rm) =
      some (.DPR (.Data_processing_three_source
        { sf := 1#1, op54 := 0b00#2, op31 := 0b110#3, Rm := rm, o0 := 0#1, Ra := 31#5, Rn := rn, Rd := rd })) := by
  unfold encodeUmulh64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSmulh64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSmulh64 rd rn rm) =
      some (.DPR (.Data_processing_three_source
        { sf := 1#1, op54 := 0b00#2, op31 := 0b010#3, Rm := rm, o0 := 0#1, Ra := 31#5, Rn := rn, Rd := rd })) := by
  unfold encodeSmulh64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeRev16_32 (rd rn : BitVec 5) :
    decode_raw_inst (encodeRev16_32 rd rn) =
      some (.DPR (.Data_processing_one_source
        { sf := 0#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000001#6, Rn := rn, Rd := rd })) := by
  unfold encodeRev16_32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeRev32 (rd rn : BitVec 5) :
    decode_raw_inst (encodeRev32 rd rn) =
      some (.DPR (.Data_processing_one_source
        { sf := 0#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000010#6, Rn := rn, Rd := rd })) := by
  unfold encodeRev32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeRev64 (rd rn : BitVec 5) :
    decode_raw_inst (encodeRev64 rd rn) =
      some (.DPR (.Data_processing_one_source
        { sf := 1#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000011#6, Rn := rn, Rd := rd })) := by
  unfold encodeRev64; trjitt_lnsym_decode

private theorem extractLsb'_25_4_setWidth_26 (imm26 : BitVec 26) :
    (imm26.setWidth 32).extractLsb' 25 4 = 0#4 ∨ (imm26.setWidth 32).extractLsb' 25 4 = 1#4 := by
  have hlt : imm26.toNat < 2 ^ 26 := imm26.isLt
  have htoNat : ((imm26.setWidth 32).extractLsb' 25 4).toNat = imm26.toNat / 2 ^ 25 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    have h1 : imm26.toNat % 2 ^ 32 = imm26.toNat := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hcases : imm26.toNat / 2 ^ 25 = 0 ∨ imm26.toNat / 2 ^ 25 = 1 := by omega
  rcases hcases with h0 | h1
  · left; apply BitVec.eq_of_toNat_eq; simp [htoNat, h0]
  · right; apply BitVec.eq_of_toNat_eq; simp [htoNat, h1]

@[trjitt_lnsym_decode_simp]
theorem decode_encodeB (imm26 : BitVec 26) :
    decode_raw_inst (encodeB imm26) =
      some (.BR (.Uncond_branch_imm { op := 0#1, imm26 })) := by
  unfold encodeB
  rcases extractLsb'_25_4_setWidth_26 imm26 with h25 | h25 <;>
    simp only [decode_raw_inst, decode_branch,
      Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
      Trjitt.Tactics.bv_extractLsb'_or, trjittLnsymExtractSimproc, h25,
      BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
      BitVec.reduceEq, BitVec.reduceNe, trjittBvBeqConstSimproc,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_true, ite_false]

@[trjitt_lnsym_decode_simp]
theorem decode_encodeBl (imm26 : BitVec 26) :
    decode_raw_inst (encodeBl imm26) =
      some (.BR (.Uncond_branch_imm { op := 1#1, imm26 })) := by
  unfold encodeBl
  rcases extractLsb'_25_4_setWidth_26 imm26 with h25 | h25 <;>
    simp only [decode_raw_inst, decode_branch,
      Trjitt.Tactics.bv_zeroExtend_eq_setWidth,
      Trjitt.Tactics.bv_extractLsb'_or, trjittLnsymExtractSimproc, h25,
      BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
      BitVec.reduceEq, BitVec.reduceNe, trjittBvBeqConstSimproc,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_true, ite_false]

@[trjitt_lnsym_decode_simp]
theorem decode_encodeBcond (cond : BitVec 4) (imm19 : BitVec 19) :
    decode_raw_inst (encodeBcond cond imm19) =
      some (.BR (.Cond_branch_imm { imm19, o0 := 0#1, cond })) := by
  unfold encodeBcond; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeCbz64 (rt : BitVec 5) (imm19 : BitVec 19) :
    decode_raw_inst (encodeCbz64 rt imm19) =
      some (.BR (.Compare_branch { sf := 1#1, op := 0#1, imm19, Rt := rt })) := by
  unfold encodeCbz64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeCbnz64 (rt : BitVec 5) (imm19 : BitVec 19) :
    decode_raw_inst (encodeCbnz64 rt imm19) =
      some (.BR (.Compare_branch { sf := 1#1, op := 1#1, imm19, Rt := rt })) := by
  unfold encodeCbnz64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeCbz32 (rt : BitVec 5) (imm19 : BitVec 19) :
    decode_raw_inst (encodeCbz32 rt imm19) =
      some (.BR (.Compare_branch { sf := 0#1, op := 0#1, imm19, Rt := rt })) := by
  unfold encodeCbz32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeCbnz32 (rt : BitVec 5) (imm19 : BitVec 19) :
    decode_raw_inst (encodeCbnz32 rt imm19) =
      some (.BR (.Compare_branch { sf := 0#1, op := 1#1, imm19, Rt := rt })) := by
  unfold encodeCbnz32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeBr (rn : BitVec 5) :
    decode_raw_inst (encodeBr rn) =
      some (.BR (.Uncond_branch_reg
        { opc := 0b0000#4, op2 := 0b11111#5, op3 := 0b000000#6, Rn := rn, op4 := 0b00000#5 })) := by
  unfold encodeBr; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeBlr (rn : BitVec 5) :
    decode_raw_inst (encodeBlr rn) =
      some (.BR (.Uncond_branch_reg
        { opc := 0b0001#4, op2 := 0b11111#5, op3 := 0b000000#6, Rn := rn, op4 := 0b00000#5 })) := by
  unfold encodeBlr; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeRet (rn : BitVec 5) :
    decode_raw_inst (encodeRet rn) =
      some (.BR (.Uncond_branch_reg
        { opc := 0b0010#4, op2 := 0b11111#5, op3 := 0b000000#6, Rn := rn, op4 := 0b00000#5 })) := by
  unfold encodeRet; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeNop :
    decode_raw_inst encodeNop =
      some (.BR (.Hints { CRm := 0b0000#4, op2 := 0b000#3 })) := by
  rfl

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLdr64 (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeLdr64 rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b11#2, V := 0#1, opc := 0b01#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeLdr64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeStr64 (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeStr64 rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b11#2, V := 0#1, opc := 0b00#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeStr64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLdr32 (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeLdr32 rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b10#2, V := 0#1, opc := 0b01#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeLdr32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeStr32 (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeStr32 rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b10#2, V := 0#1, opc := 0b00#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeStr32; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLdrh (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeLdrh rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b01#2, V := 0#1, opc := 0b01#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeLdrh; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeStrh (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeStrh rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b01#2, V := 0#1, opc := 0b00#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeStrh; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLdrb (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeLdrb rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b00#2, V := 0#1, opc := 0b01#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeLdrb; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeStrb (rt rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeStrb rt rn imm12) =
      some (.LDST (.Reg_unsigned_imm { size := 0b00#2, V := 0#1, opc := 0b00#2, imm12, Rn := rn, Rt := rt })) := by
  unfold encodeStrb; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLdur64 (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeLdur64 rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b11#2, VR := 0#1, opc := 0b01#2, imm9, Rn := rn, Rt := rt })) := by
  unfold encodeLdur64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeStur64 (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decode_raw_inst (encodeStur64 rt rn imm9) =
      some (.LDST (.Reg_unscaled_imm { size := 0b11#2, VR := 0#1, opc := 0b00#2, imm9, Rn := rn, Rt := rt })) := by
  unfold encodeStur64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeStp64Pre (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    decode_raw_inst (encodeStp64Pre rt rt2 rn imm7) =
      some (.LDST (.Reg_pair_pre_indexed { opc := 0b10#2, V := 0#1, L := 0#1, imm7, Rt2 := rt2, Rn := rn, Rt := rt })) := by
  unfold encodeStp64Pre; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLdp64Post (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    decode_raw_inst (encodeLdp64Post rt rt2 rn imm7) =
      some (.LDST (.Reg_pair_post_indexed { opc := 0b10#2, V := 0#1, L := 1#1, imm7, Rt2 := rt2, Rn := rn, Rt := rt })) := by
  unfold encodeLdp64Post; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeStp64Signed (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    decode_raw_inst (encodeStp64Signed rt rt2 rn imm7) =
      some (.LDST (.Reg_pair_signed_offset { opc := 0b10#2, V := 0#1, L := 0#1, imm7, Rt2 := rt2, Rn := rn, Rt := rt })) := by
  unfold encodeStp64Signed; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeLdp64Signed (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    decode_raw_inst (encodeLdp64Signed rt rt2 rn imm7) =
      some (.LDST (.Reg_pair_signed_offset { opc := 0b10#2, V := 0#1, L := 1#1, imm7, Rt2 := rt2, Rn := rn, Rt := rt })) := by
  unfold encodeLdp64Signed; trjitt_lnsym_decode

end DecodeCerts

/-! ## 4. Pure-Kernel Single-Instruction `LNSym` `stepi` Semantics Lemmas -/

section StepLemmas

theorem read_gpr_zr_ds64 (rn : BitVec 5) (s : ArmState) (h : rn ≠ 31#5) :
    read_gpr_zr (32 <<< (1#1).toNat) rn s = r (.GPR rn) s := by
  show read_gpr_zr 64 rn s = r (.GPR rn) s
  simp [read_gpr_zr, read_gpr, h]

theorem read_gpr_zr_ds64_zr (s : ArmState) :
    read_gpr_zr (32 <<< (1#1).toNat) 31#5 s = 0#64 := by
  show read_gpr_zr 64 31#5 s = 0#64
  simp [read_gpr_zr]

theorem write_gpr_zr_ds64 (rd : BitVec 5) (v : BitVec 64) (s : ArmState) (h : rd ≠ 31#5) :
    write_gpr_zr (32 <<< (1#1).toNat) rd v s = w (.GPR rd) v s := by
  show write_gpr_zr 64 rd v s = w (.GPR rd) v s
  simp [write_gpr_zr, write_gpr, h]

theorem write_gpr_zr_ds64_zr (v : BitVec 64) (s : ArmState) :
    write_gpr_zr (32 <<< (1#1).toNat) 31#5 v s = s := by
  show write_gpr_zr 64 31#5 v s = s
  simp [write_gpr_zr]

theorem read_gpr_zr_ds32 (rn : BitVec 5) (s : ArmState) (h : rn ≠ 31#5) :
    read_gpr_zr (32 <<< (0#1).toNat) rn s = BitVec.setWidth 32 (r (.GPR rn) s) := by
  show read_gpr_zr 32 rn s = BitVec.setWidth 32 (r (.GPR rn) s)
  simp [read_gpr_zr, read_gpr, h]

theorem read_gpr_zr_ds32_zr (s : ArmState) :
    read_gpr_zr (32 <<< (0#1).toNat) 31#5 s = 0#32 := by
  show read_gpr_zr 32 31#5 s = 0#32
  simp [read_gpr_zr]

theorem write_gpr_zr_ds32 (rd : BitVec 5) (v : BitVec 32) (s : ArmState) (h : rd ≠ 31#5) :
    write_gpr_zr (32 <<< (0#1).toNat) rd v s = w (.GPR rd) (BitVec.setWidth 64 v) s := by
  show write_gpr_zr 32 rd v s = w (.GPR rd) (BitVec.setWidth 64 v) s
  simp [write_gpr_zr, write_gpr, h]

theorem r_pc_w_gpr (rd : BitVec 5) (v : BitVec 64) (s : ArmState) :
    r .PC (w (.GPR rd) v s) = r .PC s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem bv_zero_ds64 : BitVec.zero (32 <<< (1#1).toNat) = 0#64 := rfl
private theorem bv_one_ne_zero1 : ¬ ((1#1 : BitVec 1) = 0) := by decide
private theorem bv_one_ne_zero1' : ¬ (1#1 = 0#1) := by decide
private theorem bv_zero_ne_one1 : ¬ ((0#1 : BitVec 1) = 1) := by decide
private theorem bv_zero_ne_one1' : ¬ (0#1 = 1#1) := by decide

/-- Unmodified `LNSym.stepi` execution of `MOVZ Xd, #imm16, LSL #(hw * 16)` (`rd ≠ 31#5`). -/
theorem stepi_encodeMovz64 (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovz64 rd imm16 hw)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 (BitVec.zero 64)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeMovz64 rd imm16 hw)]
  dsimp only [exec_inst, DPI.exec_move_wide_imm]
  have h1 : ¬ (0b10#2 = 0b01#2) := by decide
  have h3 : ¬ (0b10#2 = 0b11#2) := by decide
  have h4 : ¬ (0b10#2 = 0b00#2) := by decide
  simp only [h1, bv_one_ne_zero1', h3, h4, false_and, ↓reduceIte, bv_zero_ds64,
             write_gpr_zr_ds64 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

/-- Unmodified `LNSym.stepi` execution of `MOVK Xd, #imm16, LSL #(hw * 16)` (`rd ≠ 31#5`). -/
theorem stepi_encodeMovk64 (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovk64 rd imm16 hw)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 (r (.GPR rd) s)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeMovk64 rd imm16 hw)]
  dsimp only [exec_inst, DPI.exec_move_wide_imm]
  have h1 : ¬ (0b11#2 = 0b01#2) := by decide
  have h3 : ¬ (0b11#2 = 0b00#2) := by decide
  simp only [h1, bv_one_ne_zero1', h3, false_and, ↓reduceIte,
             read_gpr_zr_ds64 rd s h_rd, write_gpr_zr_ds64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

/-- Unmodified `LNSym.stepi` execution of `ADD Xd, Xn, Xm` (`shift=0, imm6=0`, `rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeAddReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddReg64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddReg64 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  simp only [h1, bv_one_ne_zero1, bv_zero_ne_one1, bv_zero_ne_one1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]
  rw [show (0 : BitVec 1) = 0#1 from rfl, fst_AddWithCarry_eq_add]

/-- Unmodified `LNSym.stepi` execution of `SUB Xd, Xn, Xm` (`shift=0, imm6=0`, `rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeSubReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubReg64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubReg64 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  simp only [h1, bv_one_ne_zero1, bv_zero_ne_one1, bv_zero_ne_one1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]
  rw [show (1 : BitVec 1) = 1#1 from rfl, fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-- Unmodified `LNSym.stepi` execution of `NEG Xd, Xm` (`SUB Xd, XZR, Xm`, `rd, rm ≠ 31#5`). -/
theorem stepi_encodeNegReg64 (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeNegReg64 rd rm)) :
    stepi s =
      w (.GPR rd) (0#64 - r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubReg64 rd 31#5 rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  simp only [h1, bv_one_ne_zero1, bv_zero_ne_one1, bv_zero_ne_one1', false_and, ↓reduceIte,
             read_gpr_zr_ds64_zr s, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]
  rw [show (1 : BitVec 1) = 1#1 from rfl, fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-- Unmodified `LNSym.stepi` execution of `MUL Xd, Xn, Xm` (`MADD Xd, Xn, Xm, XZR`, `rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeMul64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMul64 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s * r (.GPR rm) s) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeMadd64 rd rn rm 31#5)]
  dsimp only [exec_inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_madd]
  simp only [Bool.false_eq_true, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm, read_gpr_zr_ds64_zr s,
             BitVec.zero_add, write_gpr_zr_ds64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]

/-- Unmodified `LNSym.stepi` execution of `AND Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeAndReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAndReg64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s &&& r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAndReg64 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  simp only [bv_one_ne_zero1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]

/-- Unmodified `LNSym.stepi` execution of `ORR Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeOrrReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeOrrReg64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s ||| r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeOrrReg64 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  simp only [bv_one_ne_zero1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]

/-- Unmodified `LNSym.stepi` execution of `ORR Xd, Xn, Xm, LSL #imm6` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeOrrReg64Lsl (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeOrrReg64 rd rn rm 0#2 imm6)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s ||| (r (.GPR rm) s <<< imm6.toNat)) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeOrrReg64 rd rn rm 0#2 imm6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  simp only [bv_one_ne_zero1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]

/-- Unmodified `LNSym.stepi` execution of `EOR Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeEorReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeEorReg64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s ^^^ r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeEorReg64 rd rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  simp only [bv_one_ne_zero1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]

/-- Unmodified `LNSym.stepi` execution of `MOV Xd, Xm` (`ORR Xd, XZR, Xm`, `rd, rm ≠ 31#5`). -/
theorem stepi_encodeMovReg64 (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovReg64 rd rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeOrrReg64 rd 31#5 rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  simp only [bv_one_ne_zero1', false_and, ↓reduceIte,
             read_gpr_zr_ds64_zr s, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]

/-- Unmodified `LNSym.stepi` execution of `MOV Wd, Wm` (`ORR Wd, WZR, Wm`, zero-extending low 32 bits to 64). -/
theorem stepi_encodeMovReg32 (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovReg32 rd rm)) :
    stepi s =
      w (.GPR rd) (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rm) s))) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeOrrReg32 rd 31#5 rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  have h1 : ¬ ((0#6 : BitVec 6) &&& 32 ≠ 0) := by decide
  simp only [h1, and_false, ↓reduceIte,
             read_gpr_zr_ds32_zr s, read_gpr_zr_ds32 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]

/-- Helper: `(BitVec.ofInt 6 (v.toInt % 64)).toNat = v.toNat % 64` for `v : BitVec 64`. -/
theorem shiftAmount64_toNat (v : BitVec 64) :
    (BitVec.ofInt 6 (v.toInt % (64 : Nat))).toNat = v.toNat % 64 := by
  rw [BitVec.toNat_ofInt]
  have htoInt : v.toInt % (64 : Int) = ((v.toNat % 64 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · omega
    · have h264 : ((2 ^ 64 : Nat) : Int) = 64 * (2 ^ 58 : Int) := by decide
      omega
  have hlt : v.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  change ((v.toInt % (64 : Int)) % (2 ^ 6 : Int)).toNat = v.toNat % 64
  rw [htoInt]
  omega

private theorem shiftAmount64_toNat_ds (v : BitVec 64) :
    (BitVec.ofInt 6 (v.toInt % ((32 <<< (1#1).toNat : Nat) : Int))).toNat = v.toNat % 64 :=
  shiftAmount64_toNat v

/-- Unmodified `LNSym.stepi` execution of `LSLV Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeLslv64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLslv64 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s <<< ((r (.GPR rm) s).toNat % 64)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLslv64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
              decode_shift, shift_reg]
  have hsh : extractLsb' 0 2 0b001000#6 = 0b00#2 := by decide
  simp only [hsh, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             shiftAmount64_toNat_ds, write_gpr_zr_ds64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]

/-- Unmodified `LNSym.stepi` execution of `LSRV Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeLsrv64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLsrv64 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s >>> ((r (.GPR rm) s).toNat % 64)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLsrv64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
              decode_shift, shift_reg]
  have hsh : extractLsb' 0 2 0b001001#6 = 0b01#2 := by decide
  simp only [hsh, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             shiftAmount64_toNat_ds, write_gpr_zr_ds64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  rfl

/-- Unmodified `LNSym.stepi` execution of `ASRV Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeAsrv64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAsrv64 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.sshiftRight (r (.GPR rn) s) ((r (.GPR rm) s).toNat % 64)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAsrv64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
              decode_shift, shift_reg]
  have hsh : extractLsb' 0 2 0b001010#6 = 0b10#2 := by decide
  simp only [hsh, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             shiftAmount64_toNat_ds, write_gpr_zr_ds64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]

/-- Unmodified `LNSym.stepi` execution of `CBZ Xt, #imm19` (`rt ≠ 31#5`). -/
theorem stepi_encodeCbz64 (s : ArmState) (addr : BitVec 64)
    (rt : BitVec 5) (imm19 : BitVec 19)
    (h_rt : rt ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCbz64 rt imm19)) :
    stepi s =
      w .PC (if r (.GPR rt) s = 0#64 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeCbz64 rt imm19)]
  simp only [exec_inst, BR.exec_compare_branch, BR.Compare_branch_inst.condition_holds,
             BR.Compare_branch_inst.branch_taken_pc, trjitt_arm64_simp, h_rt, h_pc,
             BitVec.zero_eq, decide_eq_true_eq]
  split <;> rfl

/-- Unmodified `LNSym.stepi` execution of `B #imm26`. -/
theorem stepi_encodeB (s : ArmState) (addr : BitVec 64) (imm26 : BitVec 26)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeB imm26)) :
    stepi s = w .PC (addr + BitVec.signExtend 64 (imm26 ++ 0b00#2)) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeB imm26)]
  simp only [exec_inst, BR.exec_uncond_branch_imm, BR.Uncond_branch_imm_inst.branch_taken_pc,
             trjitt_arm64_simp, h_pc]

/-- Unmodified `LNSym.stepi` execution of `CMP Xn, Xm` (`SUBS XZR, Xn, Xm`, `rn, rm ≠ 31#5`). -/
theorem stepi_encodeCmpReg64 (s : ArmState) (addr : BitVec 64)
    (rn rm : BitVec 5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCmpReg64 rn rm)) :
    stepi s =
      write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(r (.GPR rm) s)) 1#1).snd
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSubsReg64 31#5 rn rm 0#2 0#6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  simp only [h1, bv_one_ne_zero1, false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64_zr]
  rfl

/-- Unmodified `LNSym.stepi` execution of `B.NE #imm19`. -/
theorem stepi_encodeBne (s : ArmState) (addr : BitVec 64) (imm19 : BitVec 19)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond Cond.ne imm19)) :
    stepi s =
      w .PC (if r (.FLAG .Z) s ≠ 1#1 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeBcond Cond.ne imm19)]
  simp only [exec_inst, BR.exec_cond_branch_imm, BR.Cond_branch_imm_inst.condition_holds,
             BR.Cond_branch_imm_inst.branch_taken_pc, trjitt_arm64_simp, h_pc]
  have h1 : extractLsb' 1 3 Cond.ne = 0b000#3 := by decide
  have h2 : lsb Cond.ne 0 = 1#1 := by decide
  have h3 : Cond.ne ≠ 0b1111#4 := by decide
  simp only [h1, h2, h3, _root_.and_self, ↓reduceIte]
  by_cases hz : r (.FLAG .Z) s = 1#1
  · simp [hz, h3]
  · simp [hz, h3]

/-- Unmodified `LNSym.stepi` execution of `B.EQ #imm19`. -/
theorem stepi_encodeBeq (s : ArmState) (addr : BitVec 64) (imm19 : BitVec 19)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeBcond Cond.eq imm19)) :
    stepi s =
      w .PC (if r (.FLAG .Z) s = 1#1 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2)
             else addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeBcond Cond.eq imm19)]
  simp only [exec_inst, BR.exec_cond_branch_imm, BR.Cond_branch_imm_inst.condition_holds,
             BR.Cond_branch_imm_inst.branch_taken_pc, trjitt_arm64_simp, h_pc]
  have h1 : extractLsb' 1 3 Cond.eq = 0b000#3 := by decide
  have h2 : ¬ (lsb Cond.eq 0 = 1#1) := by decide
  simp only [h1, h2, false_and, ↓reduceIte]
  by_cases hz : r (.FLAG .Z) s = 1#1
  · simp [hz]
  · simp [hz]

/-- Unmodified `LNSym.stepi` execution of `NOP`. -/
theorem stepi_encodeNop (s : ArmState) (addr : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some encodeNop) :
    stepi s = w .PC (addr + 4#64) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch decode_encodeNop]
  simp only [exec_inst, BR.exec_hints, trjitt_arm64_simp, h_pc, _root_.and_self, ↓reduceIte]

/-- Unmodified `LNSym.stepi` execution of `RET Xn`. -/
theorem stepi_encodeRet (s : ArmState) (addr : BitVec 64) (rn : BitVec 5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRet rn)) :
    stepi s = w .PC (r (.GPR rn) s) s := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeRet rn)]
  simp only [exec_inst, BR.exec_uncond_branch_reg, trjitt_arm64_simp, h_pc]
  simp

end StepLemmas

/-! ## 5. Transparent ARMv8-A `UDIV`/`SDIV`/`MSUB` Semantics Layer Over `LNSym`

Upstream `leanprover/LNSym` (vendored byte-identically under `Arm/`) decodes `UDIV`, `SDIV`,
and `MSUB` in `Arm/Decode.lean`, but its `exec_data_processing_two_source` and
`exec_data_processing_three_source` return `StateError.Unimplemented` for those three opcodes.

`exec_inst_arm64` / `stepi_arm64` / `run_arm64` delegate EVERY instruction implemented in
upstream `LNSym` directly to `exec_inst` (certified by `stepi_arm64_eq_lnsym`), and supply the
exact ARMv8-A Architecture Reference Manual (DDI 0487) semantics for `UDIV`, `SDIV`, and `MSUB`:
- `UDIV`: `if d = 0 then 0 else n / d` (hardware never traps on div-by-0!)
- `SDIV`: `if d = 0 then 0 else BitVec.sdiv n d` (wraps `INT_MIN / -1` to `INT_MIN`, never traps!)
- `MSUB`: `a - n * m`
-/

section DivExtension

/-- ARMv8-A `exec_inst` extending upstream `LNSym.exec_inst` strictly with `UDIV`/`SDIV`/`MSUB`. -/
def exec_inst_arm64 (ai : ArmInst) (s : ArmState) : ArmState :=
  match ai with
  | .DPR (.Data_processing_two_source inst) =>
    if inst.S = 0#1 ∧ inst.opcode = 0b000010#6 then
      -- UDIV (32-bit or 64-bit): returns 0 when divisor is 0 (ARMv8-A DDI 0487 C6.2.404)
      let datasize := 32 <<< inst.sf.toNat
      let n := read_gpr_zr datasize inst.Rn s
      let m := read_gpr_zr datasize inst.Rm s
      let result := if m = BitVec.zero datasize then BitVec.zero datasize else n / m
      let s := write_gpr_zr datasize inst.Rd result s
      write_pc ((read_pc s) + 4#64) s
    else if inst.S = 0#1 ∧ inst.opcode = 0b000011#6 then
      -- SDIV (32-bit or 64-bit): returns 0 on div-by-0 and INT_MIN on INT_MIN/-1 (DDI 0487 C6.2.288)
      let datasize := 32 <<< inst.sf.toNat
      let n := read_gpr_zr datasize inst.Rn s
      let m := read_gpr_zr datasize inst.Rm s
      let result := if m = BitVec.zero datasize then BitVec.zero datasize else BitVec.sdiv n m
      let s := write_gpr_zr datasize inst.Rd result s
      write_pc ((read_pc s) + 4#64) s
    else
      exec_inst ai s
  | .DPR (.Data_processing_three_source inst) =>
    if inst.op54 = 0b00#2 ∧ inst.op31 = 0b000#3 ∧ inst.o0 = 1#1 then
      -- MSUB (32-bit or 64-bit): Ra - Rn * Rm (ARMv8-A DDI 0487 C6.2.226)
      let datasize := 32 <<< inst.sf.toNat
      let op1 := read_gpr_zr datasize inst.Rn s
      let op2 := read_gpr_zr datasize inst.Rm s
      let op3 := read_gpr_zr datasize inst.Ra s
      let result := op3 - (op1 * op2)
      let s := write_gpr_zr datasize inst.Rd result s
      write_pc ((read_pc s) + 4#64) s
    else
      exec_inst ai s
  | _ => exec_inst ai s

/-- Single step using `LNSym`'s `decode_raw_inst` + `exec_inst_arm64`. -/
def stepi_arm64 (s : ArmState) : ArmState :=
  match read_err s with
  | .None =>
    let pc := read_pc s
    match fetch_inst pc s with
    | none => write_err (.NotFound s!"No instruction found at PC {pc}!") s
    | some i =>
      match decode_raw_inst i with
      | none => write_err (.Unimplemented s!"Could not decode instruction {i} at PC {pc}!") s
      | some ai => exec_inst_arm64 ai s
  | _ => s

/-- Multi-step execution under `stepi_arm64`. -/
def run_arm64 : Nat → ArmState → ArmState
  | 0, s => s
  | n + 1, s => run_arm64 n (stepi_arm64 s)

theorem run_arm64_zero (s : ArmState) : run_arm64 0 s = s := rfl

theorem run_arm64_succ (n : Nat) (s : ArmState) : run_arm64 (n + 1) s = run_arm64 n (stepi_arm64 s) := rfl

theorem run_arm64_plus (n1 n2 : Nat) (s : ArmState) :
    run_arm64 (n1 + n2) s = run_arm64 n2 (run_arm64 n1 s) := by
  induction n1 generalizing s with
  | zero => simp [run_arm64]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (stepi_arm64 s)

theorem stepi_arm64_eq_of_fetch_decode
    (s : ArmState) (addr : BitVec 64) (rawInst : BitVec 32) (inst : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some inst) :
    stepi_arm64 s = exec_inst_arm64 inst s := by
  simp only [stepi_arm64, h_err, h_pc, h_fetch, h_decode, read_err, read_pc]

/-- Predicate identifying instructions handled directly by unmodified upstream `LNSym.exec_inst`
(everything except the 3 opcodes `UDIV`, `SDIV`, `MSUB`). -/
def IsLnsymNativeInst (ai : ArmInst) : Prop :=
  match ai with
  | .DPR (.Data_processing_two_source i) =>
    ¬ (i.S = 0#1 ∧ i.opcode = 0b000010#6) ∧ ¬ (i.S = 0#1 ∧ i.opcode = 0b000011#6)
  | .DPR (.Data_processing_three_source i) =>
    ¬ (i.op54 = 0b00#2 ∧ i.op31 = 0b000#3 ∧ i.o0 = 1#1)
  | _ => True

/-- Whenever `IsLnsymNativeInst ai` holds, `exec_inst_arm64` is identical to unmodified `LNSym.exec_inst`. -/
theorem exec_inst_arm64_eq_lnsym (ai : ArmInst) (s : ArmState)
    (h_impl : IsLnsymNativeInst ai) :
    exec_inst_arm64 ai s = exec_inst ai s := by
  cases ai with
  | DPR dpr =>
    cases dpr with
    | Data_processing_two_source i =>
      simp only [IsLnsymNativeInst] at h_impl
      simp only [exec_inst_arm64, h_impl.1, h_impl.2, ↓reduceIte]
    | Data_processing_three_source i =>
      simp only [IsLnsymNativeInst] at h_impl
      simp only [exec_inst_arm64, h_impl, ↓reduceIte]
    | _ => rfl
  | _ => rfl

/-- Exact equality between `stepi_arm64` and unmodified `LNSym.stepi` for any non-div/msub word. -/
theorem stepi_arm64_eq_lnsym (s : ArmState) (addr : BitVec 64) (rawInst : BitVec 32) (ai : ArmInst)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some rawInst)
    (h_decode : decode_raw_inst rawInst = some ai)
    (h_impl : IsLnsymNativeInst ai) :
    stepi_arm64 s = stepi s := by
  rw [stepi_arm64_eq_of_fetch_decode s addr rawInst ai h_err h_pc h_fetch h_decode,
      stepi_eq_of_fetch_inst_of_decode_raw_inst s addr rawInst ai h_err h_pc h_fetch h_decode]
  exact exec_inst_arm64_eq_lnsym ai s h_impl

/-- Single-step execution of `UDIV Xd, Xn, Xm` under `stepi_arm64` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_arm64_encodeUdiv64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUdiv64 rd rn rm)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (if r (.GPR rm) s = 0#64 then 0#64 else r (.GPR rn) s / r (.GPR rm) s) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeUdiv64 rd rn rm)]
  dsimp only [exec_inst_arm64]
  simp only [_root_.and_self, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm, bv_zero_ds64,
             write_gpr_zr_ds64 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]

/-- Single-step execution of `SDIV Xd, Xn, Xm` under `stepi_arm64` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_arm64_encodeSdiv64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSdiv64 rd rn rm)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (if r (.GPR rm) s = 0#64 then 0#64 else BitVec.sdiv (r (.GPR rn) s) (r (.GPR rm) s)) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeSdiv64 rd rn rm)]
  dsimp only [exec_inst_arm64]
  have hne : ¬ (0b000011#6 = 0b000010#6) := by decide
  simp only [hne, and_false, _root_.and_self, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm, bv_zero_ds64,
             write_gpr_zr_ds64 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]

/-- Single-step execution of `MSUB Xd, Xn, Xm, Xa` under `stepi_arm64` (`rd, rn, rm, ra ≠ 31#5`). -/
theorem stepi_arm64_encodeMsub64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm ra : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) (h_ra : ra ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMsub64 rd rn rm ra)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (r (.GPR ra) s - r (.GPR rn) s * r (.GPR rm) s) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeMsub64 rd rn rm ra)]
  dsimp only [exec_inst_arm64]
  simp only [_root_.and_self, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm, read_gpr_zr_ds64 ra s h_ra,
             write_gpr_zr_ds64 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]

end DivExtension

/-! ## 6. `Trjitt.Machine.CostedIsa` Instantiation Over `LNSym` `ArmState` -/

section CostedIsaBridge

/-- Register projection carried inside `ProcState LnsymRegs`.
PC (`s.pc`), SP (`s.sp`), and byte memory (`s.mem`) live directly in `ProcState`. -/
structure LnsymRegs where
  gpr    : Store (BitVec 5) (BitVec 64)
  sfp    : Store (BitVec 5) (BitVec 128)
  pstate : PState

/-- Project a `ProcState LnsymRegs` into an `LNSym` `ArmState` whose program map serves
the 32-bit instruction word fetched from `s.mem` at `s.pc`. -/
def procToArmState (s : ProcState LnsymRegs) : ArmState :=
  let pcBv := BitVec.ofNat 64 s.pc
  let word := fetchWordLE s.mem s.pc
  let base : ArmState :=
    { ArmState.default with
      mem := fun a => BitVec.ofNat 8 (s.mem a.toNat).toNat
      program := [(pcBv, word)] }
  -- Populate architectural registers via `LNSym`'s `w` interface
  let st := (List.range 31).foldl (fun acc i =>
    w (.GPR (BitVec.ofNat 5 i)) (s.regs.gpr (BitVec.ofNat 5 i)) acc) base
  let st := w (.GPR 31#5) (BitVec.ofNat 64 s.sp) st
  let st := (List.range 32).foldl (fun acc i =>
    w (.SFP (BitVec.ofNat 5 i)) (s.regs.sfp (BitVec.ofNat 5 i)) acc) st
  let st := write_pstate s.regs.pstate st
  w .PC pcBv st

/-- Extract `LnsymRegs` back out of an `LNSym` `ArmState`. -/
def armToRegs (arm : ArmState) : LnsymRegs where
  gpr    := fun idx => r (.GPR idx) arm
  sfp    := fun idx => r (.SFP idx) arm
  pstate :=
    { n := r (.FLAG .N) arm
      z := r (.FLAG .Z) arm
      c := r (.FLAG .C) arm
      v := r (.FLAG .V) arm }

/-- Compute the contiguous byte write span `[addr, addr + len)` for any `LNSym` store instruction,
or `none` for instructions that never write to data memory. -/
def lnsymStoreSpan (ai : ArmInst) (arm : ArmState) : Option (Nat × Nat) :=
  match ai with
  | .LDST (.Reg_unsigned_imm inst) =>
    if inst.V = 0#1 ∧ inst.opc = 0b00#2 then
      let scale := inst.size.toNat
      let off := (BitVec.zeroExtend 64 inst.imm12) <<< scale
      let addr := (read_gpr 64 inst.Rn arm + off).toNat
      some (addr, 1 <<< scale)
    else none
  | .LDST (.Reg_imm_post_indexed inst) =>
    if inst.V = 0#1 ∧ inst.opc = 0b00#2 then
      let scale := inst.size.toNat
      let addr := (read_gpr 64 inst.Rn arm).toNat
      some (addr, 1 <<< scale)
    else none
  | .LDST (.Reg_pair_pre_indexed inst) =>
    if inst.V = 0#1 ∧ inst.L = 0#1 then
      let scale := 2 + (lsb inst.opc 1).toNat
      let off := (BitVec.signExtend 64 inst.imm7) <<< scale
      let addr := (read_gpr 64 inst.Rn arm + off).toNat
      some (addr, 2 * (1 <<< scale))
    else none
  | .LDST (.Reg_pair_post_indexed inst) =>
    if inst.V = 0#1 ∧ inst.L = 0#1 then
      let scale := 2 + (lsb inst.opc 1).toNat
      let addr := (read_gpr 64 inst.Rn arm).toNat
      some (addr, 2 * (1 <<< scale))
    else none
  | .LDST (.Reg_pair_signed_offset inst) =>
    if inst.V = 0#1 ∧ inst.L = 0#1 then
      let scale := 2 + (lsb inst.opc 1).toNat
      let off := (BitVec.signExtend 64 inst.imm7) <<< scale
      let addr := (read_gpr 64 inst.Rn arm + off).toNat
      some (addr, 2 * (1 <<< scale))
    else none
  | _ => none

/-- Check whether every byte in `[addr, addr + len)` resides on a `readWrite` page. -/
def spanWritableBool (pages : PageTable) (addr len : Nat) : Bool :=
  (List.range len).all fun i => pages (pageOf (addr + i)) == some .readWrite

theorem spanWritableBool_true_iff (pages : PageTable) (addr len : Nat) :
    spanWritableBool pages addr len = true ↔ rangeWritable pages addr len := by
  unfold spanWritableBool rangeWritable
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]

/-- Authoritative `LNSym` single-instruction transition lifted to `ProcState LnsymRegs`,
enforcing W^X on every memory store and marking written bytes dirty in the instruction cache. -/
def lnsymRawStep (s : ProcState LnsymRegs) : Option (ProcState LnsymRegs) :=
  let word := fetchWordLE s.mem s.pc
  match decode_raw_inst word with
  | none => none
  | some ai =>
    let arm := procToArmState s
    let arm' := stepi arm
    match r .ERR arm' with
    | .None =>
      match lnsymStoreSpan ai arm with
      | none =>
        some
          { s with
            regs := armToRegs arm'
            pc   := (r .PC arm').toNat
            sp   := (r (.GPR 31#5) arm').toNat }
      | some (addr, len) =>
        if spanWritableBool s.pages addr len then
          some
            { s with
              regs := armToRegs arm'
              pc   := (r .PC arm').toNat
              sp   := (r (.GPR 31#5) arm').toNat
              mem  := fun a =>
                if addr ≤ a && a < addr + len then
                  UInt8.ofNat (arm'.mem (BitVec.ofNat 64 a)).toNat
                else s.mem a
              icacheClean := fun a =>
                if addr ≤ a && a < addr + len then false else s.icacheClean a }
        else none
    | _ => none

/-- **`lnsymCostedIsa`**: Authoritative `Trjitt.Machine.CostedIsa` wrapping `leanprover/LNSym`
`ArmState` + `stepi` with W^X page protection (`PagePerm`), weak ARMv8 I-cache coherence
(`icacheClean`), and cache-hierarchy step latency. -/
def lnsymCostedIsa (lat : CacheLatency := CacheLatency.reference) : CostedIsa LnsymRegs where
  rawStep    := lnsymRawStep
  fetchLen   := fun _ => 4
  stepCycles := fetchCycles lat
  rawStep_respects_wx := by
    intro s s' hstep
    unfold lnsymRawStep at hstep
    cases hdec : decode_raw_inst (fetchWordLE s.mem s.pc) with
    | none => simp [hdec] at hstep
    | some ai =>
      simp only [hdec] at hstep
      cases herr : r .ERR (stepi (procToArmState s)) with
      | None =>
        simp only [herr] at hstep
        cases hspan : lnsymStoreSpan ai (procToArmState s) with
        | none =>
          simp only [hspan] at hstep
          injection hstep with hs'
          subst hs'
          refine ⟨rfl, fun _ hd => hd, fun a hne => absurd rfl hne⟩
        | some p =>
          rcases p with ⟨addr, len⟩
          simp only [hspan] at hstep
          cases hw : spanWritableBool s.pages addr len with
          | false => simp [hw] at hstep
          | true =>
            simp only [hw, ↓reduceIte] at hstep
            injection hstep with hs'
            subst hs'
            have hrw := (spanWritableBool_true_iff s.pages addr len).mp hw
            refine ⟨rfl, ?_, ?_⟩
            · intro a hdirty
              dsimp only
              split
              · rfl
              · exact hdirty
            · intro a hmemne
              dsimp only at hmemne ⊢
              by_cases hin : (addr ≤ a && a < addr + len) = true
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
                have hi : a - addr < len := by omega
                have hadd : addr + (a - addr) = a := by omega
                have hpage := hrw (a - addr) hi
                rw [hadd] at hpage
                refine ⟨hpage, ?_⟩
                have hin' : (decide (addr ≤ a) && decide (a < addr + len)) = true := by
                  simp [hin.1, hin.2]
                simp [hin']
              · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hmemne
                exact absurd rfl hmemne
      | NotFound _ | Unimplemented _ | Illegal _ | Fault _ | Other _ =>
        simp [herr] at hstep

/-- **W^X + I-Cache Publication Theorem (`lnsymCostedIsa_publish_enables_fetch`):**
Once JIT code bytes reside at `[s.pc, s.pc + 4)` on a `readExec` page and `flushIcache` has
been invoked over `[s.pc, s.pc + 4)`, `lnsymCostedIsa.step` passes the W^X + I-cache guard
and dispatches directly to `lnsymRawStep` (`LNSym.stepi`). -/
theorem lnsymCostedIsa_publish_enables_fetch
    (lat : CacheLatency) (s : ProcState LnsymRegs)
    (hexec : rangeExecutable s.pages s.pc 4) :
    (lnsymCostedIsa lat).step (s.flushIcache s.pc 4) =
      lnsymRawStep (s.flushIcache s.pc 4) := by
  unfold CostedIsa.step
  have hcf : (s.flushIcache s.pc 4).canFetch 4 = true := by
    rw [ProcState.canFetch_eq_true_iff]
    refine ⟨by omega, ?_, ProcState.flushIcache_clean s s.pc 4⟩
    intro i hi
    exact hexec i hi
  simp [lnsymCostedIsa, hcf]

/-- **Un-Flushed Self-Modified Code Traps (`lnsymCostedIsa_writeThenExecWithoutFlush_traps`):**
Writing a JIT code byte to `s0.pc` and flipping the page to `readExec` via `mprotect?`
WITHOUT `flushIcache` traps (`none`) under `lnsymCostedIsa.step`. -/
theorem lnsymCostedIsa_writeThenExecWithoutFlush_traps
    (lat : CacheLatency) {s0 s1 s2 : ProcState LnsymRegs} {b : UInt8}
    (hwrite : s0.writeByte? s0.pc b = some s1)
    (hmprot : s1.mprotect? (pageOf s0.pc) ⟨true, false, true⟩ = some s2) :
    (lnsymCostedIsa lat).step s2 = none :=
  CostedIsa.writeThenExecWithoutFlush_traps (lnsymCostedIsa lat) hwrite hmprot (by simp [lnsymCostedIsa])

end CostedIsaBridge

/-! ## 7. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms decode_encodeAddImm64
#trjitt_verify_axioms decode_encodeSubImm64
#trjitt_verify_axioms decode_encodeSubsImm64
#trjitt_verify_axioms decode_encodeMovz64
#trjitt_verify_axioms decode_encodeMovk64
#trjitt_verify_axioms decode_encodeAddReg64
#trjitt_verify_axioms decode_encodeSubReg64
#trjitt_verify_axioms decode_encodeUdiv64
#trjitt_verify_axioms decode_encodeSdiv64
#trjitt_verify_axioms decode_encodeMadd64
#trjitt_verify_axioms decode_encodeMsub64
#trjitt_verify_axioms decode_encodeLslv64
#trjitt_verify_axioms decode_encodeLsrv64
#trjitt_verify_axioms decode_encodeAsrv64
#trjitt_verify_axioms decode_encodeRev64
#trjitt_verify_axioms decode_encodeB
#trjitt_verify_axioms decode_encodeBcond
#trjitt_verify_axioms decode_encodeCbz64
#trjitt_verify_axioms decode_encodeLdr64
#trjitt_verify_axioms decode_encodeStr64
#trjitt_verify_axioms decode_encodeStp64Pre
#trjitt_verify_axioms decode_encodeLdp64Post
#trjitt_verify_axioms decode_encodeRet
#trjitt_verify_axioms stepi_encodeMovz64
#trjitt_verify_axioms stepi_encodeMovk64
#trjitt_verify_axioms stepi_encodeAddReg64
#trjitt_verify_axioms stepi_encodeMul64
#trjitt_verify_axioms stepi_encodeCbz64
#trjitt_verify_axioms stepi_arm64_eq_lnsym
#trjitt_verify_axioms lnsymCostedIsa_publish_enables_fetch
#trjitt_verify_axioms lnsymCostedIsa_writeThenExecWithoutFlush_traps

end Trjitt.Emit.Arm64Encoder
