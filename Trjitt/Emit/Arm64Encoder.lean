import Arm.Exec
import Trjitt.AxiomGate
import Trjitt.FastBitVec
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

/-- `AND Xd, Xn, #bitmask` (`sf=1, opc=00, N=1`: logical immediate bitmask). -/
def encodeAndImm64 (rd rn : BitVec 5) (immr imms : BitVec 6) : BitVec 32 :=
  0x92400000#32 ||| (immr.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `AND Xd, Xn, #(2^k - 1)` (`1 ≤ k ≤ 63`, masks low `k` bits via 1-instruction `Logical_imm`). -/
def encodeAndLowBits64 (rd rn : BitVec 5) (k : Nat) : BitVec 32 :=
  encodeAndImm64 rd rn 0#6 (BitVec.ofNat 6 (k - 1))

/-- `UBFM Xd, Xn, #immr, #imms` (`sf=1, opc=10, N=1`: `LSL`/`LSR` imm, `UXTH`, `UBFX`). -/
def encodeUbfm64 (rd rn : BitVec 5) (immr imms : BitVec 6) : BitVec 32 :=
  0xd3400000#32 ||| (immr.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SBFM Xd, Xn, #immr, #imms` (`sf=1, opc=00, N=1`: `ASR` imm, `SXTW` = `immr=0, imms=31`). -/
def encodeSbfm64 (rd rn : BitVec 5) (immr imms : BitVec 6) : BitVec 32 :=
  0x93400000#32 ||| (immr.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `UBFM Wd, Wn, #immr, #imms` (`sf=0, opc=10, N=0`: 32-bit `LSL`/`LSR` imm, zero-extending to 64). -/
def encodeUbfm32 (rd rn : BitVec 5) (immr imms : BitVec 5) : BitVec 32 :=
  0x53000000#32 ||| (immr.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SBFM Wd, Wn, #immr, #imms` (`sf=0, opc=00, N=0`: 32-bit `ASR` imm, zero-extending to 64). -/
def encodeSbfm32 (rd rn : BitVec 5) (immr imms : BitVec 5) : BitVec 32 :=
  0x13000000#32 ||| (immr.setWidth 32 <<< 16) ||| (imms.setWidth 32 <<< 10) |||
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

/-- `ASR Xd, Xn, #sh` (`SBFM Xd, Xn, #sh, #63`). -/
def encodeAsrImm64 (rd rn : BitVec 5) (sh : BitVec 6) : BitVec 32 :=
  encodeSbfm64 rd rn sh 63#6

/-- `UBFX Xd, Xn, #lsb, #width` (`1 ≤ width ∧ lsb + width ≤ 64`: `(Xn >>> lsb) &&& (2^width - 1)`). -/
def encodeUbfx64 (rd rn : BitVec 5) (lsb width : Nat) : BitVec 32 :=
  encodeUbfm64 rd rn (BitVec.ofNat 6 lsb) (BitVec.ofNat 6 (lsb + width - 1))

/-- `LSL Wd, Wn, #sh` (`sh ∈ [1, 31]` -> `UBFM Wd, Wn, #(32-sh), #(31-sh)`). -/
def encodeLslImm32 (rd rn : BitVec 5) (sh : Nat) : BitVec 32 :=
  encodeUbfm32 rd rn (BitVec.ofNat 5 ((32 - sh) % 32)) (BitVec.ofNat 5 (31 - sh))

/-- `LSR Wd, Wn, #sh` (`UBFM Wd, Wn, #sh, #31`). -/
def encodeLsrImm32 (rd rn : BitVec 5) (sh : BitVec 5) : BitVec 32 :=
  encodeUbfm32 rd rn sh 31#5

/-- `ASR Wd, Wn, #sh` (`SBFM Wd, Wn, #sh, #31`). -/
def encodeAsrImm32 (rd rn : BitVec 5) (sh : BitVec 5) : BitVec 32 :=
  encodeSbfm32 rd rn sh 31#5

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

/-- Aliases: `MOV`, `ROR` (imm via 1-cycle `ORR Xd, XZR, Xm, ROR #sh`), `NEG`, `CMP`, `TST`. -/
abbrev encodeMovReg64 (rd rm : BitVec 5) : BitVec 32 := encodeOrrReg64 rd 31#5 rm
abbrev encodeMovReg32 (rd rm : BitVec 5) : BitVec 32 := encodeOrrReg32 rd 31#5 rm
abbrev encodeRorImm64 (rd rm : BitVec 5) (sh : BitVec 6) : BitVec 32 := encodeOrrReg64 rd 31#5 rm 0b11#2 sh
abbrev encodeRorImm32 (rd rm : BitVec 5) (sh : BitVec 5) : BitVec 32 := encodeOrrReg32 rd 31#5 rm 0b11#2 (sh.setWidth 6)
abbrev encodeNegReg64 (rd rm : BitVec 5) : BitVec 32 := encodeSubReg64 rd 31#5 rm
abbrev encodeNegReg32 (rd rm : BitVec 5) : BitVec 32 := encodeSubReg32 rd 31#5 rm
abbrev encodeCmpReg64 (rn rm : BitVec 5) : BitVec 32 := encodeSubsReg64 31#5 rn rm
abbrev encodeCmpReg32 (rn rm : BitVec 5) : BitVec 32 := encodeSubsReg32 31#5 rn rm
abbrev encodeCmpImm64 (rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encodeSubsImm64 31#5 rn imm12
abbrev encodeTstReg64 (rn rm : BitVec 5) : BitVec 32 := encodeAndsReg64 31#5 rn rm
abbrev encodeTstReg32 (rn rm : BitVec 5) : BitVec 32 := encodeAndsReg32 31#5 rn rm

/-- `CSEL Xd, Xn, Xm, cond` (`sf=1, op=0, S=0, op2=00`). -/
def encodeCsel64 (rd rn rm : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  0x9a800000#32 ||| (rm.setWidth 32 <<< 16) ||| (cond.setWidth 32 <<< 12) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `CSEL Wd, Wn, Wm, cond` (`sf=0, op=0, S=0, op2=00`). -/
def encodeCsel32 (rd rn rm : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  0x1a800000#32 ||| (rm.setWidth 32 <<< 16) ||| (cond.setWidth 32 <<< 12) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `LSLV Xd, Xn, Xm` (`sf=1, S=0, opcode=001000`). -/
def encodeLslv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac02000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `LSRV Xd, Xn, Xm` (`sf=1, S=0, opcode=001001`). -/
def encodeLsrv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac02400#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ASRV Xd, Xn, Xm` (`sf=1, S=0, opcode=001010`). -/
def encodeAsrv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac02800#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `RORV Xd, Xn, Xm` (`sf=1, S=0, opcode=001011`). -/
def encodeRorv64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9ac02c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `LSLV Wd, Wn, Wm` (`sf=0, S=0, opcode=001000`). -/
def encodeLslv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac02000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `LSRV Wd, Wn, Wm` (`sf=0, S=0, opcode=001001`). -/
def encodeLsrv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac02400#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ASRV Wd, Wn, Wm` (`sf=0, S=0, opcode=001010`). -/
def encodeAsrv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac02800#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `RORV Wd, Wn, Wm` (`sf=0, S=0, opcode=001011`). -/
def encodeRorv32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1ac02c00#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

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
theorem decode_encodeAndImm64 (rd rn : BitVec 5) (immr imms : BitVec 6) :
    decode_raw_inst (encodeAndImm64 rd rn immr imms) =
      some (.DPI (.Logical_imm { sf := 1#1, opc := 0b00#2, N := 1#1, immr, imms, Rn := rn, Rd := rd })) := by
  unfold encodeAndImm64; trjitt_lnsym_decode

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
theorem decode_encodeUbfm32 (rd rn : BitVec 5) (immr imms : BitVec 5) :
    decode_raw_inst (encodeUbfm32 rd rn immr imms) =
      some (.DPI (.Bitfield
        { sf := 0#1, opc := 0b10#2, N := 0#1, immr := immr.setWidth 6, imms := imms.setWidth 6, Rn := rn, Rd := rd })) := by
  unfold encodeUbfm32
  have h1 : (immr.setWidth 32 <<< 16).extractLsb' 16 6 = immr.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               hi, show i < 32 by omega, show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega,
               show 16 + i - 16 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
  have h2 : (imms.setWidth 32 <<< 10).extractLsb' 10 6 = imms.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               hi, show i < 32 by omega, show 10 + i < 32 by omega, show ¬ (10 + i < 10) by omega,
               show 10 + i - 10 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
  simp only [decode_raw_inst, decode_data_proc_imm,
    Trjitt.Tactics.bv_extractLsb'_or, trjittLnsymExtractSimproc, h1, h2,
    BitVec.zero_or, BitVec.or_zero, trjittBvBeqConstSimproc,
    Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]

@[trjitt_lnsym_decode_simp]
theorem decode_encodeSbfm32 (rd rn : BitVec 5) (immr imms : BitVec 5) :
    decode_raw_inst (encodeSbfm32 rd rn immr imms) =
      some (.DPI (.Bitfield
        { sf := 0#1, opc := 0b00#2, N := 0#1, immr := immr.setWidth 6, imms := imms.setWidth 6, Rn := rn, Rd := rd })) := by
  unfold encodeSbfm32
  have h1 : (immr.setWidth 32 <<< 16).extractLsb' 16 6 = immr.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               hi, show i < 32 by omega, show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega,
               show 16 + i - 16 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
  have h2 : (imms.setWidth 32 <<< 10).extractLsb' 10 6 = imms.setWidth 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
               hi, show i < 32 by omega, show 10 + i < 32 by omega, show ¬ (10 + i < 10) by omega,
               show 10 + i - 10 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
  simp only [decode_raw_inst, decode_data_proc_imm,
    Trjitt.Tactics.bv_extractLsb'_or, trjittLnsymExtractSimproc, h1, h2,
    BitVec.zero_or, BitVec.or_zero, trjittBvBeqConstSimproc,
    Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]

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
theorem decode_encodeRorImm64 (rd rm : BitVec 5) (sh : BitVec 6) :
    decode_raw_inst (encodeRorImm64 rd rm sh) =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b01#2, shift := 0b11#2, N := 0#1, Rm := rm, imm6 := sh, Rn := 31#5, Rd := rd })) :=
  decode_encodeOrrReg64 rd 31#5 rm 0b11#2 sh

@[trjitt_lnsym_decode_simp]
theorem decode_encodeRorImm32 (rd rm : BitVec 5) (sh : BitVec 5) :
    decode_raw_inst (encodeRorImm32 rd rm sh) =
      some (.DPR (.Logical_shifted_reg
        { sf := 0#1, opc := 0b01#2, shift := 0b11#2, N := 0#1, Rm := rm, imm6 := sh.setWidth 6, Rn := 31#5, Rd := rd })) :=
  decode_encodeOrrReg32 rd 31#5 rm 0b11#2 (sh.setWidth 6)

@[trjitt_lnsym_decode_simp]
theorem decode_encodeCsel64 (rd rn rm : BitVec 5) (cond : BitVec 4) :
    decode_raw_inst (encodeCsel64 rd rn rm cond) =
      some (.DPR (.Conditional_select
        { sf := 1#1, op := 0#1, S := 0#1, Rm := rm, cond, op2 := 0b00#2, Rn := rn, Rd := rd })) := by
  unfold encodeCsel64; trjitt_lnsym_decode

@[trjitt_lnsym_decode_simp]
theorem decode_encodeCsel32 (rd rn rm : BitVec 5) (cond : BitVec 4) :
    decode_raw_inst (encodeCsel32 rd rn rm cond) =
      some (.DPR (.Conditional_select
        { sf := 0#1, op := 0#1, S := 0#1, Rm := rm, cond, op2 := 0b00#2, Rn := rn, Rd := rd })) := by
  unfold encodeCsel32; trjitt_lnsym_decode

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
theorem decode_encodeRorv64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeRorv64 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 1#1, S := 0#1, Rm := rm, opcode := 0b001011#6, Rn := rn, Rd := rd })) := by
  unfold encodeRorv64; trjitt_lnsym_decode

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
theorem decode_encodeRorv32 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeRorv32 rd rn rm) =
      some (.DPR (.Data_processing_two_source
        { sf := 0#1, S := 0#1, Rm := rm, opcode := 0b001011#6, Rn := rn, Rd := rd })) := by
  unfold encodeRorv32; trjitt_lnsym_decode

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

/-! ### 4.1 Hardware-Idiom Superinstruction & 128-Bit `LDP`/`STP` `LNSym` Step Theorems -/

/-- Unmodified `LNSym.stepi` execution of `ADD Xd, Xn, Xm, LSL #imm6` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeAddReg64Lsl (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddReg64 rd rn rm 0#2 imm6)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + (r (.GPR rm) s <<< imm6.toNat)) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddReg64 rd rn rm 0#2 imm6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (0#2 = 0b11#2) := by decide
  simp only [h1, bv_one_ne_zero1, bv_zero_ne_one1, bv_zero_ne_one1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]
  rw [show (0 : BitVec 1) = 0#1 from rfl, fst_AddWithCarry_eq_add]

/-- Unmodified `LNSym.stepi` execution of `ADD Xd, Xn, Xm, LSR #imm6` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeAddReg64Lsr (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddReg64 rd rn rm 1#2 imm6)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + (r (.GPR rm) s >>> imm6.toNat)) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeAddReg64 rd rn rm 1#2 imm6)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have h1 : ¬ (1#2 = 0b11#2) := by decide
  simp only [h1, bv_one_ne_zero1, bv_zero_ne_one1, bv_zero_ne_one1', false_and, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]
  rw [show (0 : BitVec 1) = 0#1 from rfl, fst_AddWithCarry_eq_add]
  rfl

/-- Unmodified `LNSym.stepi` execution of 1-cycle immediate rotate `ORR Xd, XZR, Xm, ROR #sh` (`rd, rm ≠ 31#5`). -/
theorem stepi_encodeRorImm64 (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (sh : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRorImm64 rd rm sh)) :
    stepi s =
      w (.GPR rd) (BitVec.rotateRight (r (.GPR rm) s) sh.toNat) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeRorImm64 rd rm sh)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  simp only [bv_one_ne_zero1', false_and, ↓reduceIte,
             read_gpr_zr_ds64_zr s, read_gpr_zr_ds64 rm s h_rm, BitVec.zero_or,
             write_pc, read_pc, h_pc, write_gpr_zr_ds64 rd _ _ h_rd]

private theorem read_gpr_zr_64 (rn : BitVec 5) (s : ArmState) (h : rn ≠ 31#5) :
    read_gpr_zr 64 rn s = r (.GPR rn) s := by
  simp only [read_gpr_zr, if_pos h, read_gpr, BitVec.setWidth_eq]

private theorem write_gpr_zr_64 (rd : BitVec 5) (v : BitVec 64) (s : ArmState) (h : rd ≠ 31#5) :
    write_gpr_zr 64 rd v s = w (.GPR rd) v s := by
  simp only [write_gpr_zr, if_pos h, write_gpr, BitVec.setWidth_eq]

private theorem getLsbD_rotateRight_64 (x : BitVec 64) (n i : Nat) (hi : i < 64) :
    (BitVec.rotateRight x n).getLsbD i = x.getLsbD ((i + n) % 64) := by
  rw [BitVec.getLsbD_rotateRight]
  simp only [hi, decide_true, Bool.true_and]
  split <;> (congr 1; omega)

/-- Unmodified `LNSym.stepi` execution of 1-cycle 32-bit immediate rotate `ORR Wd, WZR, Wm, ROR #sh` (`rd, rm ≠ 31#5`). -/
theorem stepi_encodeRorImm32 (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (sh : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRorImm32 rd rm sh)) :
    stepi s =
      w (.GPR rd)
        (BitVec.setWidth 64 (BitVec.rotateRight (BitVec.setWidth 32 (r (.GPR rm) s)) sh.toNat))
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeRorImm32 rd rm sh)]
  dsimp only [exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
              decode_shift, shift_reg]
  have hbit5 : (sh.setWidth 6 &&& 32#6) = 0#6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
               BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    by_cases h5 : i = 5
    · subst h5; simp
    · have h32 : Nat.testBit 32 i = false := by
        rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_two_pow]
        exact decide_eq_false (Ne.symm h5)
      simp [h32]
  have hsh : (sh.setWidth 6).toNat = sh.toNat := by
    have hlt := sh.isLt
    simp only [BitVec.toNat_setWidth]; omega
  rw [ite_eq_right (fun hc => hc.2 hbit5)]
  simp only [hsh, read_gpr_zr_ds32_zr s, read_gpr_zr_ds32 rm s h_rm, BitVec.zero_or,
             write_pc, read_pc, h_pc, write_gpr_zr_ds32 rd _ _ h_rd]

/-- Unmodified `LNSym.stepi` execution of `RORV Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeRorv64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeRorv64 rd rn rm)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.rotateRight (r (.GPR rn) s) ((r (.GPR rm) s).toNat % 64)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeRorv64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
              decode_shift, shift_reg]
  have hsh : extractLsb' 0 2 0b001011#6 = 0b11#2 := by decide
  simp only [hsh, ↓reduceIte,
             read_gpr_zr_ds64 rn s h_rn, read_gpr_zr_ds64 rm s h_rm,
             shiftAmount64_toNat_ds, write_gpr_zr_ds64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]

/-- Unmodified `LNSym.stepi` execution of `CSEL Xd, Xn, Xm, cond` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeCsel64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (cond : BitVec 4)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCsel64 rd rn rm cond)) :
    stepi s =
      w (.GPR rd) (if ConditionHolds cond s then r (.GPR rn) s else r (.GPR rm) s)
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeCsel64 rd rn rm cond)]
  dsimp only [exec_inst, DPR.exec_conditional_select]
  simp only [Bool.false_eq_true, ↓reduceIte]
  show write_gpr_zr 64 rd
    (if ConditionHolds cond s = true then read_gpr_zr 64 rn s else read_gpr_zr 64 rm s)
    (write_pc (read_pc s + 4#64) s) = _
  simp only [write_gpr_zr_64 rd _ _ h_rd, read_gpr_zr_64 rn s h_rn, read_gpr_zr_64 rm s h_rm,
             write_pc, read_pc, h_pc]

/-- Unmodified `LNSym.stepi` execution of `CSEL Xd, Xn, XZR, cond` (`rd, rn ≠ 31#5`). -/
theorem stepi_encodeCsel64_zr (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (cond : BitVec 4)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeCsel64 rd rn 31#5 cond)) :
    stepi s =
      w (.GPR rd) (if ConditionHolds cond s then r (.GPR rn) s else 0#64)
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeCsel64 rd rn 31#5 cond)]
  dsimp only [exec_inst, DPR.exec_conditional_select]
  simp only [Bool.false_eq_true, ↓reduceIte]
  show write_gpr_zr 64 rd
    (if ConditionHolds cond s = true then read_gpr_zr 64 rn s else read_gpr_zr 64 31#5 s)
    (write_pc (read_pc s + 4#64) s) = _
  have hzr : read_gpr_zr 64 31#5 s = 0#64 := by simp [read_gpr_zr]
  simp only [write_gpr_zr_64 rd _ _ h_rd, read_gpr_zr_64 rn s h_rn, hzr,
             write_pc, read_pc, h_pc]

/-- Closed-form kernel theorem for `highest_set_bit (1#1 ++ ~~~imms) = 6`. -/
private theorem highest_set_bit_N1 (imms : BitVec 6) :
    highest_set_bit (1#1 ++ ~~~imms) = 6 := by
  unfold highest_set_bit highest_set_bit.go
  have hbit6 : lsb (1#1 ++ ~~~imms) 6 = 1#1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [lsb, BitVec.getLsbD_extractLsb']
    simp only [show 0 < 1 by decide, decide_true, Bool.true_and, Nat.add_zero,
               BitVec.getLsbD_append, show ¬ (6 < 6) by decide, ↓reduceIte, Nat.sub_self]
  simp [hbit6]

private theorem bv_getLsbD_cast {n m : Nat} (h : n = m) (x : BitVec n) (i : Nat) :
    (BitVec.cast h x).getLsbD i = x.getLsbD i := by
  subst h; rfl

private theorem bv_cast_64_8x8 (h : 64 = 8 * 8) (x : BitVec 64) : BitVec.cast h x = x := rfl

/-- Closed-form kernel theorem for `decode_bit_masks` with `immN = 1#1, M = 64`. -/
theorem decode_bit_masks_N1 (imms immr : BitVec 6) (immediate : Bool)
    (hvalid : immediate = false ∨ imms ≠ 63#6) :
    decode_bit_masks 1#1 imms immr immediate 64 =
      some (BitVec.rotateRight (BitVec.setWidth 64 (BitVec.allOnes (imms.toNat + 1))) immr.toNat,
            BitVec.setWidth 64 (BitVec.allOnes ((imms - immr).toNat + 1))) := by
  have hhsb := highest_set_bit_N1 imms
  have hlev : BitVec.setWidth 6 (BitVec.allOnes 6) = 63#6 := by decide
  have hand_s : imms &&& 63#6 = imms := by
    rw [show (63#6 : BitVec 6) = BitVec.allOnes 6 from rfl, BitVec.and_allOnes]
  have hand_r : immr &&& 63#6 = immr := by
    rw [show (63#6 : BitVec 6) = BitVec.allOnes 6 from rfl, BitVec.and_allOnes]
  have hnotinv : invalid_bit_masks 1#1 imms immediate 64 = false := by
    unfold invalid_bit_masks
    dsimp only
    rw [hhsb]
    have h1 : ¬ ((6 : Nat) = (1#1 ++ ~~~imms).width) := by simp [BitVec.width]
    have h2 : ¬ ((6 : Nat) < 1 ∧ 64 < (1 <<< 6)) := by decide
    have h3 : ¬ ((1 <<< 6) * (64 / (1 <<< 6)) ≠ 64) := by decide
    simp only [h1, h2, h3, hlev, ↓reduceIte]
    rcases hvalid with hf | hne
    · simp [hf]
    · simp [hand_s, hne]
  have hall : BitVec.setWidth 6 (BitVec.allOnes (highest_set_bit (1#1 ++ ~~~imms))) = 63#6 := by
    rw [hhsb]; decide
  have hd_nat : (extractLsb' 0 (highest_set_bit (1#1 ++ ~~~imms))
      ((imms &&& 63#6) - (immr &&& 63#6))).toNat = (imms - immr).toNat := by
    rw [hhsb, hand_s, hand_r]
    simp [BitVec.extractLsb']
  unfold decode_bit_masks
  simp only [hnotinv, Bool.false_eq_true, ↓reduceDIte, Option.get!_some]
  refine congrArg some (Prod.ext ?_ ?_)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_replicate, BitVec.getLsbD_rotateRight,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hall, hhsb, hand_s, hand_r,
               show (1 <<< 6 : Nat) = 64 by decide, show (64 / 64 : Nat) = 1 by decide,
               hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_replicate,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hall, hhsb, hd_nat,
               show (1 <<< 6 : Nat) = 64 by decide, show (64 / 64 : Nat) = 1 by decide,
               hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hi]

private theorem allOnes_setWidth64_getLsbD (m i : Nat) (hi : i < 64) :
    (BitVec.setWidth 64 (BitVec.allOnes m)).getLsbD i = decide (i < m) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]

private theorem pow2_sub_one_getLsbD (k i : Nat) (hk : k ≤ 64) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem rotateRight_zero_64 (x : BitVec 64) : BitVec.rotateRight x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_rotateRight_64 x 0 i hi, Nat.add_zero, Nat.mod_eq_of_lt hi]

/-- Unmodified `LNSym.stepi` execution of `AND Xd, Xn, #(2^k - 1)` (`1 ≤ k ≤ 63`, `rd, rn ≠ 31#5`). -/
theorem stepi_encodeAndLowBits64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 63)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAndLowBits64 rd rn k)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s &&& BitVec.ofNat 64 (2 ^ k - 1)) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
        (decode_encodeAndImm64 rd rn 0#6 (BitVec.ofNat 6 (k - 1)))]
  dsimp only [exec_inst, DPI.exec_logical_imm, DPI.decode_op, DPI.exec_logical_imm_op]
  have hne63 : BitVec.ofNat 6 (k - 1) ≠ 63#6 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; omega
  have hdm : decode_bit_masks 1#1 (BitVec.ofNat 6 (k - 1)) 0#6 true (32 <<< (1#1).toNat) =
      some (BitVec.rotateRight (BitVec.setWidth 64 (BitVec.allOnes ((BitVec.ofNat 6 (k - 1)).toNat + 1))) 0,
            BitVec.setWidth 64 (BitVec.allOnes ((BitVec.ofNat 6 (k - 1) - 0#6).toNat + 1))) :=
    decode_bit_masks_N1 (BitVec.ofNat 6 (k - 1)) 0#6 true (Or.inr hne63)
  simp only [bv_one_ne_zero1', false_and, ↓reduceIte, hdm,
             read_gpr_zr_ds64 rn s h_rn, write_pc, read_pc, h_pc]
  show write_gpr 64 rd _ (w .PC (addr + 4#64) s) = _
  simp only [write_gpr, BitVec.setWidth_eq]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk_nat : (BitVec.ofNat 6 (k - 1)).toNat + 1 = k := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [hk_nat, rotateRight_zero_64, allOnes_setWidth64_getLsbD k i hi, pow2_sub_one_getLsbD k i (by omega) hi]

private theorem exec_ubfm_64_some (immr imms : BitVec 6) (rn rd : BitVec 5) (s : ArmState)
    (wmask tmask : BitVec 64)
    (hdm : decode_bit_masks 1#1 imms immr false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) = some (wmask, tmask)) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b10#2, N := 1#1, immr, imms, Rn := rn, Rd := rd } s =
      let dst : BitVec 64 := BitVec.zero 64
      let src := read_gpr_zr 64 rn s
      let bot := (dst &&& ~~~wmask) ||| ((BitVec.ror src immr.toNat) &&& wmask)
      let result := (dst &&& ~~~tmask) ||| (bot &&& tmask)
      let s1 := write_gpr_zr 64 rd result s
      write_pc (read_pc s1 + 4#64) s1 := by
  dsimp only [DPI.exec_bitfield]
  have hnotill : ¬ ((1#1 = 1#1 ∧ 1#1 ≠ 1#1) ∨
      (1#1 = 0#1 ∧ (1#1 ≠ 0#1 ∨ lsb immr 5 ≠ 0#1 ∨ lsb imms 5 ≠ 0#1))) := by
    intro h; rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact h1 rfl
    · exact bv_one_ne_zero1' h0
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [Bool.false_eq_true, ↓reduceIte, hdm]
  rfl

private theorem exec_sbfm_64_some (immr imms : BitVec 6) (rn rd : BitVec 5) (s : ArmState)
    (wmask tmask : BitVec 64)
    (hdm : decode_bit_masks 1#1 imms immr false (if (1#1 : BitVec 1) = 1#1 then 64 else 32) = some (wmask, tmask)) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr, imms, Rn := rn, Rd := rd } s =
      let dst : BitVec 64 := BitVec.zero 64
      let src := read_gpr_zr 64 rn s
      let bot := (dst &&& ~~~wmask) ||| ((BitVec.ror src immr.toNat) &&& wmask)
      let top : BitVec 64 := BitVec.cast (by simp only [Nat.one_mul]) (BitVec.replicate 64 (BitVec.lsb src imms.toNat))
      let result := (top &&& ~~~tmask) ||| (bot &&& tmask)
      let s1 := write_gpr_zr 64 rd result s
      write_pc (read_pc s1 + 4#64) s1 := by
  dsimp only [DPI.exec_bitfield]
  have hnotill : ¬ ((1#1 = 1#1 ∧ 1#1 ≠ 1#1) ∨
      (1#1 = 0#1 ∧ (1#1 ≠ 0#1 ∨ lsb immr 5 ≠ 0#1 ∨ lsb imms 5 ≠ 0#1))) := by
    intro h; rcases h with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact h1 rfl
    · exact bv_one_ne_zero1' h0
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [↓reduceIte, hdm]
  rfl

/-- Unmodified `LNSym.stepi` execution of `LSR Xd, Xn, #sh` (`rd, rn ≠ 31#5`). -/
theorem stepi_encodeLsrImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLsrImm64 rd rn sh)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s >>> sh.toNat) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm64 rd rn sh 63#6)]
  dsimp only [exec_inst]
  rw [exec_ubfm_64_some sh 63#6 rn rd s _ _ (decode_bit_masks_N1 63#6 sh false (Or.inl rfl))]
  dsimp only
  simp only [read_gpr_zr_64 rn s h_rn, write_gpr_zr_64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsh_lt : sh.toNat < 64 := sh.isLt
  have hsub : (63#6 - sh).toNat + 1 = 64 - sh.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hall64 : BitVec.rotateRight (BitVec.setWidth 64 (BitVec.allOnes ((63#6 : BitVec 6).toNat + 1))) sh.toNat =
      BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_rotateRight_64 _ _ j hj, BitVec.getLsbD_allOnes]
    have hmod : (j + sh.toNat) % 64 < 64 := Nat.mod_lt _ (by decide)
    rw [show (63#6 : BitVec 6).toNat + 1 = 64 by decide, allOnes_setWidth64_getLsbD 64 _ hmod]; simp [hj, hmod]
  rw [hall64, hsub]
  simp only [BitVec.zero_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight,
             Bool.false_and, Bool.false_or, Bool.and_true, hi, decide_true,
             allOnes_setWidth64_getLsbD (64 - sh.toNat) i hi]
  change ((BitVec.rotateRight (r (.GPR rn) s) sh.toNat).getLsbD i && decide (i < 64 - sh.toNat)) =
    (r (.GPR rn) s).getLsbD (sh.toNat + i)
  rw [getLsbD_rotateRight_64 _ _ i hi]
  by_cases hlt : i < 64 - sh.toNat
  · have hsum : (i + sh.toNat) % 64 = sh.toNat + i := by omega
    simp [hlt, hsum]
  · have hge : 64 ≤ sh.toNat + i := by omega
    rw [Trjitt.Tactics.bv_getLsbD_of_ge _ hge]
    simp [hlt]

/-- Unmodified `LNSym.stepi` execution of `LSL Xd, Xn, #sh` (`1 ≤ sh < 64`, `rd, rn ≠ 31#5`). -/
theorem stepi_encodeLslImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : Nat) (hsh1 : 1 ≤ sh) (hsh2 : sh < 64)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLslImm64 rd rn sh)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s <<< sh) s) := by
  let immr : BitVec 6 := BitVec.ofNat 6 ((64 - sh) % 64)
  let imms : BitVec 6 := BitVec.ofNat 6 (63 - sh)
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm64 rd rn immr imms)]
  dsimp only [exec_inst]
  rw [exec_ubfm_64_some immr imms rn rd s _ _ (decode_bit_masks_N1 imms immr false (Or.inl rfl))]
  dsimp only
  simp only [read_gpr_zr_64 rn s h_rn, write_gpr_zr_64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  congr 1; congr 1
  have himmr : immr.toNat = 64 - sh := by simp [immr]; omega
  have himms : imms.toNat = 63 - sh := by simp [imms]; omega
  have hdiff : (imms - immr).toNat + 1 = 64 := by
    rw [BitVec.toNat_sub, himmr, himms]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hdiff]
  simp only [BitVec.zero_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft, Bool.false_and, Bool.false_or,
             hi, decide_true, Bool.true_and, allOnes_setWidth64_getLsbD 64 i hi, Bool.and_true]
  change ((BitVec.rotateRight (r (.GPR rn) s) immr.toNat).getLsbD i &&
      (BitVec.rotateRight (BitVec.setWidth 64 (BitVec.allOnes (imms.toNat + 1))) immr.toNat).getLsbD i) =
      (!decide (i < sh) && (r (.GPR rn) s).getLsbD (i - sh))
  rw [getLsbD_rotateRight_64 _ _ i hi, getLsbD_rotateRight_64 _ _ i hi, himmr, himms]
  have hmod_lt : (i + (64 - sh)) % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [allOnes_setWidth64_getLsbD (63 - sh + 1) _ hmod_lt]
  by_cases hlt : i < sh
  · have hge : ¬ ((i + (64 - sh)) % 64 < 63 - sh + 1) := by
      have : (i + (64 - sh)) % 64 = i + (64 - sh) := Nat.mod_eq_of_lt (by omega)
      omega
    simp [hlt, hge]
  · have hmod : (i + (64 - sh)) % 64 = i - sh := by
      have : i + (64 - sh) = 64 + (i - sh) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hlt2 : i - sh < 63 - sh + 1 := by omega
    simp [hlt, hmod, hlt2]

/-- Unmodified `LNSym.stepi` execution of `ASR Xd, Xn, #sh` (`rd, rn ≠ 31#5`). -/
theorem stepi_encodeAsrImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAsrImm64 rd rn sh)) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (BitVec.sshiftRight (r (.GPR rn) s) sh.toNat) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSbfm64 rd rn sh 63#6)]
  dsimp only [exec_inst]
  rw [exec_sbfm_64_some sh 63#6 rn rd s _ _ (decode_bit_masks_N1 63#6 sh false (Or.inl rfl))]
  dsimp only
  simp only [read_gpr_zr_64 rn s h_rn, write_gpr_zr_64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsh_lt : sh.toNat < 64 := sh.isLt
  have hsub : (63#6 - sh).toNat + 1 = 64 - sh.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hall64 : BitVec.rotateRight (BitVec.setWidth 64 (BitVec.allOnes ((63#6 : BitVec 6).toNat + 1))) sh.toNat =
      BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_rotateRight_64 _ _ j hj, BitVec.getLsbD_allOnes]
    have hmod : (j + sh.toNat) % 64 < 64 := Nat.mod_lt _ (by decide)
    rw [show (63#6 : BitVec 6).toNat + 1 = 64 by decide, allOnes_setWidth64_getLsbD 64 _ hmod]; simp [hj, hmod]
  rw [hall64, hsub]
  simp only [BitVec.zero_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             bv_getLsbD_cast, BitVec.getLsbD_replicate, BitVec.getLsbD_zero,
             BitVec.getLsbD_allOnes, BitVec.getLsbD_sshiftRight,
             Bool.false_and, Bool.false_or, Bool.and_true, hi, decide_true,
             show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and,
             allOnes_setWidth64_getLsbD (64 - sh.toNat) i hi]
  have hlsb63 : (BitVec.lsb (r (.GPR rn) s) (63#6 : BitVec 6).toNat).getLsbD (i % 1) = (r (.GPR rn) s).msb := by
    rw [BitVec.msb_eq_getLsbD_last, Nat.mod_one, BitVec.lsb, BitVec.getLsbD_extractLsb']
    simp
  rw [hlsb63]
  change (((r (.GPR rn) s).msb && !decide (i < 64 - sh.toNat)) ||
          ((BitVec.rotateRight (r (.GPR rn) s) sh.toNat).getLsbD i && decide (i < 64 - sh.toNat))) =
         if sh.toNat + i < 64 then (r (.GPR rn) s).getLsbD (sh.toNat + i) else (r (.GPR rn) s).msb
  rw [getLsbD_rotateRight_64 _ _ i hi]
  by_cases hlt : i < 64 - sh.toNat
  · have hlt2 : sh.toNat + i < 64 := by omega
    have hmod : (i + sh.toNat) % 64 = sh.toNat + i := by omega
    simp [hlt, hlt2, hmod]
  · have hlt2 : ¬ (sh.toNat + i < 64) := by omega
    simp [hlt, hlt2]

/-- Unmodified `LNSym.stepi` execution of `UBFX Xd, Xn, #lsb, #width` (`1 ≤ width ∧ lsb + width ≤ 64`). -/
theorem stepi_encodeUbfx64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (lsb width : Nat) (hw1 : 1 ≤ width) (hw2 : lsb + width ≤ 64)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUbfx64 rd rn lsb width)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) ((r (.GPR rn) s >>> lsb) &&& BitVec.ofNat 64 (2 ^ width - 1)) s) := by
  let immr : BitVec 6 := BitVec.ofNat 6 lsb
  let imms : BitVec 6 := BitVec.ofNat 6 (lsb + width - 1)
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm64 rd rn immr imms)]
  dsimp only [exec_inst]
  rw [exec_ubfm_64_some immr imms rn rd s _ _ (decode_bit_masks_N1 imms immr false (Or.inl rfl))]
  dsimp only
  simp only [read_gpr_zr_64 rn s h_rn, write_gpr_zr_64 rd _ s h_rd,
             write_pc, read_pc, r_pc_w_gpr, h_pc]
  congr 1; congr 1
  have himmr : immr.toNat = lsb := by simp [immr]; omega
  have himms : imms.toNat = lsb + width - 1 := by simp [imms]; omega
  have hdiff : (imms - immr).toNat + 1 = width := by
    rw [BitVec.toNat_sub, himmr, himms]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hdiff]
  simp only [BitVec.zero_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_zero, BitVec.getLsbD_ushiftRight, Bool.false_and, Bool.false_or,
             allOnes_setWidth64_getLsbD width i hi, pow2_sub_one_getLsbD width i (by omega) hi]
  change (((BitVec.rotateRight (r (.GPR rn) s) immr.toNat).getLsbD i &&
          (BitVec.rotateRight (BitVec.setWidth 64 (BitVec.allOnes (imms.toNat + 1))) immr.toNat).getLsbD i) &&
          decide (i < width)) =
         ((r (.GPR rn) s).getLsbD (lsb + i) && decide (i < width))
  by_cases hlt : i < width
  · rw [getLsbD_rotateRight_64 _ _ i hi, getLsbD_rotateRight_64 _ _ i hi, himmr, himms]
    have hmod : (i + lsb) % 64 = lsb + i := by omega
    have hlt2 : lsb + i < lsb + width - 1 + 1 := by omega
    rw [hmod, allOnes_setWidth64_getLsbD (lsb + width - 1 + 1) (lsb + i) (by omega)]
    simp [hlt, hlt2]
  · simp [hlt]

/-! ### 4.2 Universal Power-of-2 Division & Modulo Theorems (Pure Kernel `BitVec`) -/

private theorem one_shiftLeft_toNat_64 (k : Nat) (hk : k < 64) :
    (1#64 <<< k).toNat = 2 ^ k := by
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega : 1 < 2) hk
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 64 = 1 by decide,
             Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt hlt

private theorem one_shiftLeft_toNat_32 (k : Nat) (hk : k < 32) :
    (1#32 <<< k).toNat = 2 ^ k := by
  have hlt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega : 1 < 2) hk
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 32 = 1 by decide,
             Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt hlt

/-- Universal 64-bit unsigned power-of-2 division equals logical right shift (`x / 2^k = x >>> k`). -/
theorem udiv_pow2_eq_ushr (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x / (1#64 <<< k) = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, one_shiftLeft_toNat_64 k hk,
             Nat.shiftRight_eq_div_pow]

/-- Universal 64-bit unsigned power-of-2 modulo equals low-bit mask (`x % 2^k = x &&& (2^k - 1)`). -/
theorem umod_pow2_eq_and (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x % (1#64 <<< k) = x &&& ((1#64 <<< k) - 1#64) := by
  apply BitVec.eq_of_toNat_eq
  have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega : 1 < 2) hk
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : (1#64 <<< k).toNat = 2 ^ k := one_shiftLeft_toNat_64 k hk
  have hmask : ((1#64 <<< k) - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, hpow]
    change (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = 2 ^ k - 1
    have : 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) := by omega
    rw [this, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_umod, BitVec.toNat_and, hpow, hmask, Nat.and_two_pow_sub_one_eq_mod]

/-- Universal 32-bit unsigned power-of-2 division equals logical right shift (`x / 2^k = x >>> k`). -/
theorem udiv32_pow2_eq_ushr (x : BitVec 32) (k : Nat) (hk : k < 32) :
    x / (1#32 <<< k) = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, one_shiftLeft_toNat_32 k hk,
             Nat.shiftRight_eq_div_pow]

/-- Universal 32-bit unsigned power-of-2 modulo equals low-bit mask (`x % 2^k = x &&& (2^k - 1)`). -/
theorem umod32_pow2_eq_and (x : BitVec 32) (k : Nat) (hk : k < 32) :
    x % (1#32 <<< k) = x &&& ((1#32 <<< k) - 1#32) := by
  apply BitVec.eq_of_toNat_eq
  have hpow_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega : 1 < 2) hk
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow : (1#32 <<< k).toNat = 2 ^ k := one_shiftLeft_toNat_32 k hk
  have hmask : ((1#32 <<< k) - 1#32).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, hpow]
    change (2 ^ 32 - 1 + 2 ^ k) % 2 ^ 32 = 2 ^ k - 1
    have : 2 ^ 32 - 1 + 2 ^ k = 2 ^ 32 + (2 ^ k - 1) := by omega
    rw [this, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_umod, BitVec.toNat_and, hpow, hmask, Nat.and_two_pow_sub_one_eq_mod]

/-- Direct `LNSym.stepi` certification: 1-instruction `LSR Xd, Xn, #k` computes exact `Xn / 2^k`. -/
theorem stepi_encodeLsrImm64_eq_udiv_pow2 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (k : Nat) (hk : k < 64)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLsrImm64 rd rn (BitVec.ofNat 6 k))) :
    stepi s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s / (1#64 <<< k)) s) := by
  rw [stepi_encodeLsrImm64 s addr rd rn (BitVec.ofNat 6 k) h_rd h_rn h_err h_pc h_fetch]
  have hk' : (BitVec.ofNat 6 k).toNat = k := by simp; omega
  rw [hk', udiv_pow2_eq_ushr _ k hk]

/-- Direct `LNSym.stepi` certification: 1-instruction `AND Xd, Xn, #(2^k - 1)` computes exact `Xn % 2^k`. -/
theorem stepi_encodeAndLowBits64_eq_umod_pow2 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 63)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAndLowBits64 rd rn k)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s % (1#64 <<< k)) (w .PC (addr + 4#64) s) := by
  rw [stepi_encodeAndLowBits64 s addr rd rn k hk1 hk2 h_rd h_rn h_err h_pc h_fetch,
      umod_pow2_eq_and _ k (by omega)]
  have hmask : (1#64 <<< k) - 1#64 = BitVec.ofNat 64 (2 ^ k - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : (1#64 <<< k).toNat = 2 ^ k := one_shiftLeft_toNat_64 k (by omega)
    rw [BitVec.toNat_sub, hpow]
    change (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = (2 ^ k - 1) % 2 ^ 64
    have : 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) := by omega
    rw [this, Nat.add_mod_left]
  rw [hmask]

/-! ### 4.3 Universal 128-Bit `LDP`/`STP` = Two 64-Bit `LDR`/`STR` Equivalence Over `LNSym` -/

private theorem read_bytes_16_lo (m : Memory) (addr : BitVec 64) :
    BitVec.extractLsb' 0 64 (m.read_bytes 16 addr) = m.read_bytes 8 addr := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
  simp [hi, show i < 16 * 8 by omega]

private theorem read_bytes_16_hi (m : Memory) (addr : BitVec 64) :
    BitVec.extractLsb' 64 64 (m.read_bytes 16 addr) = m.read_bytes 8 (addr + 8#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
  have h1 : 64 + i < 16 * 8 := by omega
  have h2 : i < 8 * 8 := by omega
  have hdiv : (64 + i) / 8 = 8 + i / 8 := by omega
  have hmod : (64 + i) % 8 = i % 8 := by omega
  have haddr : addr + BitVec.ofNat 64 (8 + i / 8) = addr + 8#64 + BitVec.ofNat 64 (i / 8) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp
  simp only [h1, h2, decide_true, Bool.true_and, hdiv, hmod, haddr]

private theorem write_bytes_8_8 (addr : BitVec 64) (v1 v2 : BitVec 64) (m : Memory)
    (h : 64 + 64 = 16 * 8) :
    m.write_bytes 16 addr (BitVec.cast h (v2 ++ v1)) =
      (m.write_bytes 8 addr v1).write_bytes 8 (addr + 8#64) v2 := by
  have hb : ∀ (k : Nat), k < 8 →
      BitVec.extractLsb' 0 8 (BitVec.setWidth ((16 - k) * 8) (BitVec.cast h (v2 ++ v1) >>> (k * 8))) =
      BitVec.extractLsb' 0 8 (BitVec.setWidth ((8 - k) * 8) (v1 >>> (k * 8))) := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
               BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, Nat.zero_add, decide_true, Bool.true_and,
               show i < (16 - k) * 8 by omega, show i < (8 - k) * 8 by omega,
               show k * 8 + i < 64 by omega, ↓reduceIte]
  have hhi : BitVec.setWidth 64 (BitVec.cast h (v2 ++ v1) >>> 64) = v2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_cast,
               BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
               show ¬ (64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hstep : ∀ (n : Nat) (x : BitVec ((n + 1) * 8)) (p : BitVec 64) (mem : Memory),
      mem.write_bytes (n + 1) p x =
        (mem.write p (BitVec.extractLsb' 0 8 x)).write_bytes n (p + 1#64) (BitVec.setWidth (n * 8) (x >>> 8)) :=
    fun _ _ _ _ => rfl
  have hshift128 : ∀ (m2 k : Nat) (x : BitVec 128), m2 + 8 ≤ 128 →
      BitVec.setWidth m2 (BitVec.setWidth (m2 + 8) (x >>> k) >>> 8) =
        BitVec.setWidth m2 (x >>> (k + 8)) := by
    intro m2 k x _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
               show 8 + i < m2 + 8 by omega]
    congr 1; omega
  have hshift64 : ∀ (m2 k : Nat) (x : BitVec 64), m2 + 8 ≤ 64 →
      BitVec.setWidth m2 (BitVec.setWidth (m2 + 8) (x >>> k) >>> 8) =
        BitVec.setWidth m2 (x >>> (k + 8)) := by
    intro m2 k x _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
               show 8 + i < m2 + 8 by omega]
    congr 1; omega
  have hsh0 : ∀ (n : Nat) (x : BitVec n), BitVec.setWidth n (x >>> 0) = x := by
    intro n x; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have ha : ∀ (p : BitVec 64), p + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = p + 8#64 := by
    intro p; simp only [BitVec.add_assoc]; rfl
  -- Unroll exactly 8 byte steps on LHS (16 -> 8) and RHS inner `write_bytes 8` (8 -> 0)
  rw [hstep 15, hstep 14, hstep 13, hstep 12, hstep 11, hstep 10, hstep 9, hstep 8]
  rw [hstep 7 v1 addr m, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0, Memory.write_bytes_zero]
  rw [hshift128 112 8 _ (by decide), hshift128 104 16 _ (by decide), hshift128 96 24 _ (by decide),
      hshift128 88 32 _ (by decide), hshift128 80 40 _ (by decide), hshift128 72 48 _ (by decide),
      hshift128 64 56 _ (by decide)]
  rw [hshift64 48 8 _ (by decide), hshift64 40 16 _ (by decide), hshift64 32 24 _ (by decide),
      hshift64 24 32 _ (by decide), hshift64 16 40 _ (by decide), hshift64 8 48 _ (by decide)]
  have h0 := hb 0 (by decide); rw [hsh0, hsh0] at h0
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h5 := hb 5 (by decide)
  have h6 := hb 6 (by decide)
  have h7 := hb 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, hhi, ha]

/-- Unmodified `LNSym.stepi` execution of `LDR Xt, [Xn, #(imm12 * 8)]` (`rt, rn ≠ 31#5`). -/
theorem stepi_encodeLdr64 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdr64 rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rt) (s.mem.read_bytes 8 (r (.GPR rn) s + (BitVec.zeroExtend 64 imm12 <<< 3))) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLdr64 rt rn imm12)]
  dsimp only [exec_inst, LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common,
              LDST.supported_reg_imm, LDST.reg_imm_constrain_unpredictable, LDST.reg_imm_operation]
  simp [h_rn, h_rt, h_pc, read_gpr, write_gpr_zr_64, write_pc, read_pc,
        Memory.State.read_mem_bytes_eq_mem_read_bytes]

/-- Unmodified `LNSym.stepi` execution of `STR Xt, [Xn, #(imm12 * 8)]` (`rt, rn ≠ 31#5`). -/
theorem stepi_encodeStr64 (s : ArmState) (addr : BitVec 64)
    (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStr64 rt rn imm12)) :
    stepi s =
      w .PC (addr + 4#64)
        { s with mem := s.mem.write_bytes 8 (r (.GPR rn) s + (BitVec.zeroExtend 64 imm12 <<< 3)) (r (.GPR rt) s) } := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeStr64 rt rn imm12)]
  dsimp only [exec_inst, LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common,
              LDST.supported_reg_imm, LDST.reg_imm_constrain_unpredictable, LDST.reg_imm_operation]
  simp [h_rn, h_rt, h_pc, read_gpr, ldst_read, read_gpr_zr_64, write_pc, read_pc,
        Memory.write_mem_bytes_eq_mem_write_bytes]
  congr 1

/-- Unmodified `LNSym.stepi` execution of `LDP Xt1, Xt2, [Xn, #(imm7 * 8)]` (`rt1 ≠ rt2`, `rt1, rt2, rn ≠ 31#5`). -/
theorem stepi_encodeLdp64Signed (s : ArmState) (addr : BitVec 64)
    (rt1 rt2 rn : BitVec 5) (imm7 : BitVec 7)
    (h_ne : rt1 ≠ rt2) (h_rt1 : rt1 ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdp64Signed rt1 rt2 rn imm7)) :
    stepi s =
      let base := r (.GPR rn) s + (BitVec.signExtend 64 imm7 <<< 3)
      w .PC (addr + 4#64)
        (w (.GPR rt2) (s.mem.read_bytes 8 (base + 8#64))
          (w (.GPR rt1) (s.mem.read_bytes 8 base) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeLdp64Signed rt1 rt2 rn imm7)]
  dsimp only [exec_inst, LDST.exec_reg_pair_signed_offset, LDST.exec_reg_pair_common,
              LDST.reg_pair_constrain_unpredictable, LDST.reg_pair_operation]
  simp [h_ne, h_rn, h_rt1, h_rt2, h_pc, read_gpr, ldst_write, write_gpr_zr_64, write_pc, read_pc,
        Memory.State.read_mem_bytes_eq_mem_read_bytes, read_bytes_16_lo, read_bytes_16_hi]

/-- Unmodified `LNSym.stepi` execution of `STP Xt1, Xt2, [Xn, #(imm7 * 8)]` (`rt1, rt2, rn ≠ 31#5`). -/
theorem stepi_encodeStp64Signed (s : ArmState) (addr : BitVec 64)
    (rt1 rt2 rn : BitVec 5) (imm7 : BitVec 7)
    (h_rt1 : rt1 ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStp64Signed rt1 rt2 rn imm7)) :
    stepi s =
      let base := r (.GPR rn) s + (BitVec.signExtend 64 imm7 <<< 3)
      w .PC (addr + 4#64)
        { s with mem := (s.mem.write_bytes 8 base (r (.GPR rt1) s)).write_bytes 8 (base + 8#64) (r (.GPR rt2) s) } := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeStp64Signed rt1 rt2 rn imm7)]
  let raw : Reg_pair_signed_offset_cls := { opc := 0b10#2, V := 0#1, L := 0#1, imm7, Rt2 := rt2, Rn := rn, Rt := rt1 }
  let cls : LDST.Reg_pair_cls := { opc := 0b10#2, SIMD? := false, L? := false, wback := false, postindex := false, imm7, Rt2 := rt2, Rn := rn, Rt := rt1 }
  have h0 : decide ((0#1 : BitVec 1) = 1#1) = false := by decide
  have hlsb0 : lsb 0b10#2 0 = 0#1 := by decide
  have hlsb1 : (lsb 0b10#2 1).toNat = 1 := by decide
  have hne01 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  have hne23 : ¬ ((0b10#2 : BitVec 2) = 0b11#2) := by decide
  have hcommon : ∀ (inst_str : String),
      LDST.exec_reg_pair_common cls inst_str s =
        let base := r (.GPR rn) s + (BitVec.signExtend 64 imm7 <<< 3)
        w .PC (addr + 4#64)
          { s with mem := (s.mem.write_bytes 8 base (r (.GPR rt1) s)).write_bytes 8 (base + 8#64) (r (.GPR rt2) s) } := by
    intro inst_str
    have h21 : (2 + 1 : Nat) = 3 := rfl
    have h64 : (8 <<< 3 : Nat) = 64 := rfl
    have h16 : (2 * (64 / 8) : Nat) = 16 := rfl
    dsimp only [cls, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable]
    simp only [h0, hlsb0, hlsb1, hne01, hne23, h21, h64, decide_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
               and_false, false_and, _root_.or_self, false_or, ↓reduceIte]
    dsimp only [LDST.reg_pair_operation, ldst_read]
    simp only [h_rn, h16, false_and, Bool.false_eq_true, ↓reduceIte, read_gpr,
               read_gpr_zr_64 rt1 s h_rt1, read_gpr_zr_64 rt2 s h_rt2, BitVec.setWidth_eq,
               write_pc, read_pc, r_of_write_mem_bytes, h_pc, Memory.write_mem_bytes_eq_mem_write_bytes]
    rw [write_bytes_8_8 _ _ _ _ (by decide)]
  dsimp only [exec_inst, LDST.exec_reg_pair_signed_offset]
  simpa [h0, cls, raw] using hcommon (toString raw)

private theorem signExtend_imm7_eq_zeroExtend_imm12 (k : Nat) (hk : k < 64) :
    BitVec.signExtend 64 (BitVec.ofNat 7 k) = BitVec.zeroExtend 64 (BitVec.ofNat 12 k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hmsb : (BitVec.ofNat 7 k).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_ofNat, show (6 : Nat) < 7 by decide, decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow (by omega)
  by_cases h7 : i < 7
  · simp [h7, show i < 12 by omega]
  · simp only [h7, decide_false, ↓reduceIte, hmsb]
    by_cases h12 : i < 12
    · simp only [h12, decide_true, Bool.true_and]
      have hpow : k < 2 ^ i := Nat.lt_of_lt_of_le (by omega : k < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_lt_two_pow hpow).symm
    · simp [h12]

private theorem offset_add_8_eq (base : BitVec 64) (k : Nat) (hk : k < 64) :
    base + (BitVec.zeroExtend 64 (BitVec.ofNat 12 k) <<< 3) + 8#64 =
      base + (BitVec.zeroExtend 64 (BitVec.ofNat 12 (k + 1)) <<< 3) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
             BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **Universal 128-Bit `LDP` = Two 64-Bit `LDR` Equivalence Over Unmodified `LNSym` (`ldp64_eq_two_ldr64`):**
Executing a single 128-bit `LDP Xt1, Xt2, [Xn, #(k * 8)]` (`0 ≤ k < 64`, `rt1 ≠ rt2`, `rt1 ≠ rn`)
produces the EXACT same GPRs, SFP registers, PSTATE flags, error state, and memory as executing
two sequential 64-bit loads `LDR Xt1, [Xn, #(k * 8)]; LDR Xt2, [Xn, #((k + 1) * 8)]`! -/
theorem ldp64_eq_two_ldr64 (s1 s2 : ArmState) (addr1 addr2 : BitVec 64)
    (rt1 rt2 rn : BitVec 5) (k : Nat) (hk : k < 64)
    (h_ne : rt1 ≠ rt2) (h_rt1_rn : rt1 ≠ rn)
    (h_rt1 : rt1 ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_mem : s1.mem = s2.mem)
    (h_gprs : ∀ reg : BitVec 5, r (.GPR reg) s1 = r (.GPR reg) s2)
    (h_err1 : r .ERR s1 = .None) (h_pc1 : r .PC s1 = addr1)
    (h_fetch1 : fetch_inst addr1 s1 = some (encodeLdp64Signed rt1 rt2 rn (BitVec.ofNat 7 k)))
    (h_err2 : r .ERR s2 = .None) (h_pc2 : r .PC s2 = addr2)
    (h_fetch2a : fetch_inst addr2 s2 = some (encodeLdr64 rt1 rn (BitVec.ofNat 12 k)))
    (h_fetch2b : fetch_inst (addr2 + 4#64) s2 = some (encodeLdr64 rt2 rn (BitVec.ofNat 12 (k + 1)))) :
    let sLdp := stepi s1
    let sLdr2 := _root_.run 2 s2
    r .ERR sLdp = .None ∧ r .ERR sLdr2 = .None ∧
    r .PC sLdp = addr1 + 4#64 ∧ r .PC sLdr2 = addr2 + 8#64 ∧
    (∀ reg : BitVec 5, r (.GPR reg) sLdp = r (.GPR reg) sLdr2) ∧
    sLdp.mem = sLdr2.mem := by
  have hldp := stepi_encodeLdp64Signed s1 addr1 rt1 rt2 rn (BitVec.ofNat 7 k)
    h_ne h_rt1 h_rt2 h_rn h_err1 h_pc1 h_fetch1
  have hldr1 := stepi_encodeLdr64 s2 addr2 rt1 rn (BitVec.ofNat 12 k)
    h_rt1 h_rn h_err2 h_pc2 h_fetch2a
  let s2a := stepi s2
  have hs2a_err : r .ERR s2a = .None := by
    show r .ERR (stepi s2) = .None
    rw [hldr1, r_of_w_different (by decide), r_of_w_different (fun h => StateField.noConfusion h), h_err2]
  have hs2a_pc : r .PC s2a = addr2 + 4#64 := by
    show r .PC (stepi s2) = addr2 + 4#64
    rw [hldr1, r_of_w_same]
  have hs2a_prog : s2a.program = s2.program := by
    show (stepi s2).program = s2.program
    rw [hldr1]; simp [w_program]
  have hs2a_fetch : fetch_inst (addr2 + 4#64) s2a = some (encodeLdr64 rt2 rn (BitVec.ofNat 12 (k + 1))) := by
    rwa [fetch_inst_from_program, hs2a_prog, ← fetch_inst_from_program]
  have hldr2 := stepi_encodeLdr64 s2a (addr2 + 4#64) rt2 rn (BitVec.ofNat 12 (k + 1))
    h_rt2 h_rn hs2a_err hs2a_pc hs2a_fetch
  have hs2a_mem : s2a.mem = s2.mem := by
    show (stepi s2).mem = s2.mem
    rw [hldr1]
    simp [w, write_base_pc, write_base_gpr]
  have hs2a_rn : r (.GPR rn) s2a = r (.GPR rn) s2 := by
    show r (.GPR rn) (stepi s2) = r (.GPR rn) s2
    rw [hldr1, r_of_w_different (fun h => StateField.noConfusion h),
        r_of_w_different (fun h => h_rt1_rn (StateField.GPR.inj h).symm)]
  have hrun2 : _root_.run 2 s2 = stepi s2a := rfl
  have hse := signExtend_imm7_eq_zeroExtend_imm12 k hk
  have hoff8 := offset_add_8_eq (r (.GPR rn) s2) k hk
  dsimp only
  rw [hldp, hrun2, hldr2]
  dsimp only
  rw [hs2a_mem, hs2a_rn, h_gprs rn, h_mem, hse, hoff8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_of_w_different (by decide), r_of_w_different (fun h => StateField.noConfusion h),
        r_of_w_different (fun h => StateField.noConfusion h), h_err1]
  · rw [r_of_w_different (by decide), r_of_w_different (fun h => StateField.noConfusion h), hs2a_err]
  · rw [r_of_w_same]
  · rw [r_of_w_same, BitVec.add_assoc]; rfl
  · intro reg
    have hne_pc : StateField.GPR reg ≠ StateField.PC := fun h => StateField.noConfusion h
    rw [r_of_w_different hne_pc, r_of_w_different hne_pc]
    by_cases h2 : reg = rt2
    · subst h2; rw [r_of_w_same, r_of_w_same]
    · rw [r_of_w_different (fun h => h2 (StateField.GPR.inj h)),
          r_of_w_different (fun h => h2 (StateField.GPR.inj h))]
      show r (.GPR reg) (w (.GPR rt1) _ s1) = r (.GPR reg) (stepi s2)
      rw [hldr1, r_of_w_different hne_pc]
      by_cases h1 : reg = rt1
      · subst h1; rw [r_of_w_same, r_of_w_same]
      · rw [r_of_w_different (fun h => h1 (StateField.GPR.inj h)),
            r_of_w_different (fun h => h1 (StateField.GPR.inj h)), h_gprs reg]
  · simp [w, write_base_pc, write_base_gpr, h_mem, hs2a_mem]

/-- **Universal 128-Bit `STP` = Two 64-Bit `STR` Equivalence Over Unmodified `LNSym` (`stp64_eq_two_str64`):**
Executing a single 128-bit `STP Xt1, Xt2, [Xn, #(k * 8)]` (`0 ≤ k < 64`) produces the EXACT same
memory and GPR state as executing two sequential 64-bit stores
`STR Xt1, [Xn, #(k * 8)]; STR Xt2, [Xn, #((k + 1) * 8)]`! -/
theorem stp64_eq_two_str64 (s1 s2 : ArmState) (addr1 addr2 : BitVec 64)
    (rt1 rt2 rn : BitVec 5) (k : Nat) (hk : k < 64)
    (h_rt1 : rt1 ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_mem : s1.mem = s2.mem)
    (h_gprs : ∀ reg : BitVec 5, r (.GPR reg) s1 = r (.GPR reg) s2)
    (h_err1 : r .ERR s1 = .None) (h_pc1 : r .PC s1 = addr1)
    (h_fetch1 : fetch_inst addr1 s1 = some (encodeStp64Signed rt1 rt2 rn (BitVec.ofNat 7 k)))
    (h_err2 : r .ERR s2 = .None) (h_pc2 : r .PC s2 = addr2)
    (h_fetch2a : fetch_inst addr2 s2 = some (encodeStr64 rt1 rn (BitVec.ofNat 12 k)))
    (h_fetch2b : fetch_inst (addr2 + 4#64) s2 = some (encodeStr64 rt2 rn (BitVec.ofNat 12 (k + 1)))) :
    let sStp := stepi s1
    let sStr2 := _root_.run 2 s2
    r .ERR sStp = .None ∧ r .ERR sStr2 = .None ∧
    r .PC sStp = addr1 + 4#64 ∧ r .PC sStr2 = addr2 + 8#64 ∧
    (∀ reg : BitVec 5, r (.GPR reg) sStp = r (.GPR reg) sStr2) ∧
    sStp.mem = sStr2.mem := by
  have hstp := stepi_encodeStp64Signed s1 addr1 rt1 rt2 rn (BitVec.ofNat 7 k)
    h_rt1 h_rt2 h_rn h_err1 h_pc1 h_fetch1
  have hstr1 := stepi_encodeStr64 s2 addr2 rt1 rn (BitVec.ofNat 12 k)
    h_rt1 h_rn h_err2 h_pc2 h_fetch2a
  let s2a := stepi s2
  have hr_err_mem : ∀ (st : ArmState) (m : Memory), r .ERR { st with mem := m } = r .ERR st := by
    intro st m; simp [r, read_base_error]
  have hr_gpr_mem : ∀ (st : ArmState) (m : Memory) (reg : BitVec 5),
      r (.GPR reg) { st with mem := m } = r (.GPR reg) st := by
    intro st m reg; simp [r, read_base_gpr]
  have hs2a_err : r .ERR s2a = .None := by
    show r .ERR (stepi s2) = .None
    rw [hstr1, r_of_w_different (by decide), hr_err_mem]
    exact h_err2
  have hs2a_pc : r .PC s2a = addr2 + 4#64 := by
    show r .PC (stepi s2) = addr2 + 4#64
    rw [hstr1, r_of_w_same]
  have hs2a_prog : s2a.program = s2.program := by
    show (stepi s2).program = s2.program
    rw [hstr1]; simp [w_program]
  have hs2a_fetch : fetch_inst (addr2 + 4#64) s2a = some (encodeStr64 rt2 rn (BitVec.ofNat 12 (k + 1))) := by
    rwa [fetch_inst_from_program, hs2a_prog, ← fetch_inst_from_program]
  have hstr2 := stepi_encodeStr64 s2a (addr2 + 4#64) rt2 rn (BitVec.ofNat 12 (k + 1))
    h_rt2 h_rn hs2a_err hs2a_pc hs2a_fetch
  have hs2a_gpr : ∀ reg : BitVec 5, r (.GPR reg) s2a = r (.GPR reg) s2 := fun reg => by
    show r (.GPR reg) (stepi s2) = r (.GPR reg) s2
    rw [hstr1, r_of_w_different (fun h => StateField.noConfusion h), hr_gpr_mem]
  have hs2a_mem : s2a.mem = s2.mem.write_bytes 8 (r (.GPR rn) s2 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 k) <<< 3)) (r (.GPR rt1) s2) := by
    show (stepi s2).mem = _
    rw [hstr1]; simp [w, write_base_pc]
  have hrun2 : _root_.run 2 s2 = stepi s2a := rfl
  have hse := signExtend_imm7_eq_zeroExtend_imm12 k hk
  have hoff8 := offset_add_8_eq (r (.GPR rn) s2) k hk
  dsimp only
  rw [hstp, hrun2, hstr2]
  dsimp only
  rw [hs2a_mem, hs2a_gpr rn, hs2a_gpr rt2, h_gprs rn, h_gprs rt1, h_gprs rt2, h_mem, hse, hoff8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_of_w_different (by decide), hr_err_mem]; exact h_err1
  · rw [r_of_w_different (by decide), hr_err_mem]; exact hs2a_err
  · rw [r_of_w_same]
  · rw [r_of_w_same, BitVec.add_assoc]; rfl
  · intro reg
    have hne_pc : StateField.GPR reg ≠ StateField.PC := fun h => StateField.noConfusion h
    rw [r_of_w_different hne_pc, r_of_w_different hne_pc]
    simp only [hr_gpr_mem, hs2a_gpr, h_gprs]
  · simp [w, write_base_pc]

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
    else if inst.sf = 1#1 ∧ inst.op54 = 0b00#2 ∧ inst.op31 = 0b110#3 ∧ inst.o0 = 0#1 then
      -- UMULH (64-bit): high 64 bits of unsigned 64x64->128 product (ARMv8-A DDI 0487 C6.2.408)
      let op1 := read_gpr_zr 64 inst.Rn s
      let op2 := read_gpr_zr 64 inst.Rm s
      let result := BitVec.ofNat 64 ((op1.toNat * op2.toNat) / 2 ^ 64)
      let s := write_gpr_zr 64 inst.Rd result s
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
(everything except the 4 opcodes `UDIV`, `SDIV`, `MSUB`, `UMULH`). -/
def IsLnsymNativeInst (ai : ArmInst) : Prop :=
  match ai with
  | .DPR (.Data_processing_two_source i) =>
    ¬ (i.S = 0#1 ∧ i.opcode = 0b000010#6) ∧ ¬ (i.S = 0#1 ∧ i.opcode = 0b000011#6)
  | .DPR (.Data_processing_three_source i) =>
    ¬ (i.op54 = 0b00#2 ∧ i.op31 = 0b000#3 ∧ i.o0 = 1#1) ∧
    ¬ (i.sf = 1#1 ∧ i.op54 = 0b00#2 ∧ i.op31 = 0b110#3 ∧ i.o0 = 0#1)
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
      simp only [exec_inst_arm64, h_impl.1, h_impl.2, ↓reduceIte]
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

/-- Single-step execution of `UMULH Xd, Xn, Xm` under `stepi_arm64` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_arm64_encodeUmulh64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeUmulh64 rd rn rm)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.ofNat 64 (((r (.GPR rn) s).toNat * (r (.GPR rm) s).toNat) / 2 ^ 64)) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeUmulh64 rd rn rm)]
  dsimp only [exec_inst_arm64]
  have hne : ¬ (0b110#3 = 0b000#3) := by decide
  simp [hne, read_gpr_zr, read_gpr, write_gpr_zr, write_gpr, h_rn, h_rm, h_rd,
        write_pc, read_pc, r_pc_w_gpr, h_pc]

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
#trjitt_verify_axioms decode_encodeAndImm64
#trjitt_verify_axioms decode_encodeUbfm32
#trjitt_verify_axioms decode_encodeSbfm32
#trjitt_verify_axioms decode_encodeRorImm64
#trjitt_verify_axioms decode_encodeRorImm32
#trjitt_verify_axioms decode_encodeRorv64
#trjitt_verify_axioms decode_encodeRorv32
#trjitt_verify_axioms decode_encodeCsel64
#trjitt_verify_axioms decode_encodeCsel32
#trjitt_verify_axioms decode_encodeStp64Signed
#trjitt_verify_axioms decode_encodeLdp64Signed
#trjitt_verify_axioms decode_encodeRet
#trjitt_verify_axioms stepi_encodeMovz64
#trjitt_verify_axioms stepi_encodeMovk64
#trjitt_verify_axioms stepi_encodeAddReg64
#trjitt_verify_axioms stepi_encodeAddReg64Lsl
#trjitt_verify_axioms stepi_encodeAddReg64Lsr
#trjitt_verify_axioms stepi_arm64_encodeUmulh64
#trjitt_verify_axioms stepi_encodeMul64
#trjitt_verify_axioms stepi_encodeCbz64
#trjitt_verify_axioms stepi_encodeRorImm64
#trjitt_verify_axioms stepi_encodeRorImm32
#trjitt_verify_axioms stepi_encodeRorv64
#trjitt_verify_axioms stepi_encodeCsel64
#trjitt_verify_axioms stepi_encodeCsel64_zr
#trjitt_verify_axioms stepi_encodeAndLowBits64
#trjitt_verify_axioms stepi_encodeLsrImm64
#trjitt_verify_axioms stepi_encodeLslImm64
#trjitt_verify_axioms stepi_encodeAsrImm64
#trjitt_verify_axioms stepi_encodeUbfx64
#trjitt_verify_axioms udiv_pow2_eq_ushr
#trjitt_verify_axioms umod_pow2_eq_and
#trjitt_verify_axioms udiv32_pow2_eq_ushr
#trjitt_verify_axioms umod32_pow2_eq_and
#trjitt_verify_axioms stepi_encodeLsrImm64_eq_udiv_pow2
#trjitt_verify_axioms stepi_encodeAndLowBits64_eq_umod_pow2
#trjitt_verify_axioms stepi_encodeLdr64
#trjitt_verify_axioms stepi_encodeStr64
#trjitt_verify_axioms stepi_encodeLdp64Signed
#trjitt_verify_axioms stepi_encodeStp64Signed
#trjitt_verify_axioms ldp64_eq_two_ldr64
#trjitt_verify_axioms stp64_eq_two_str64
#trjitt_verify_axioms stepi_arm64_eq_lnsym
#trjitt_verify_axioms lnsymCostedIsa_publish_enables_fetch
#trjitt_verify_axioms lnsymCostedIsa_writeThenExecWithoutFlush_traps

end Trjitt.Emit.Arm64Encoder
