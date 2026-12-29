import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.X64IsaLemmas
import Trjitt.Backend.X64CodeBuf
import Trjitt.Backend.X64Packed
import Trjitt.Emit.ConstDiv

/-!
# Zen 5 Straight-Line Code Generation Primitives (`Trjitt.Backend.X64EmitOps`)

Single-source straight-line Zen 5 x86-64 `CodeBuf` emitters consumed directly by `X64Emit` and
proved directly by `X64Proofs` (`0` mirror functions, `0` `String` labels, `0` intermediate
`List Byte` allocations on hot paths):

- **Zen 5 Register ABI (`X64IsaLemmas`):**
  * `r0..r9` permanently pinned in `rbx, rdi, rsi, r8..r14`.
  * `rbp` (`x64FrameTop`) = `stack_ptr + (r10 - 0x200000000) - frame bias` (`1`-instruction `.fastFrame*`!).
  * `r15` (`x64Cu`) = compute-unit counter (`1` coalesced `SUB` per block).
  * `rdx` (`x64Win0`), `rcx` (`x64Win1`) = live window host pointers (`1`-instruction `.fastWin*`!).
  * `rax` = primary scratch.
- **Uniform 16-Byte-Aligned Host Stack Frame (at every call depth `0..maxCallDepth`):**
  * `[rsp + 0]`  = return IP (`0` at depth `0`, hardware `CALL` return IP at depth `> 0`)
  * `[rsp + 8]`  = `ctx : TrjittNativeCtx*`
  * `[rsp + 16..31]` = cold stepper scratch. Hot windows spill to XMM5 and XMM6.
  * `[rsp + 32]` = current frame's guest `r10` virtual address
  * `[rsp + 40]` = current `call_depth` (`0` at entry)
  * `[rsp + 48]` = `entry_rsp` (depth-`0` `rsp` for 1-instruction `MOV rsp, [rsp + 48]` fault unwind)
- **Complete `TrjittNativeCtx` (`sizeof = 0x918 = 2328` bytes):**
  * `+0x00..+0x50` `regs[0..10]`, `+0x58` `cu`, `+0x60` `exit_code`, `+0x64` `syscall_id`,
  * `+0x68..+0xA0` `rodata/stack/heap/input` `(ptr, len)`, `+0xA8` `rodata_vaddr`,
  * `+0xB0` `syscall_trampoline`, `+0xB8` `user_data`, `+0xC0` `halt_pc`,
  * `+0xC8..+0xF0` `stack/heap/input` `(wptr, wlen)`,
  * `+0xF8` `fault_vaddr`, `+0x100` `fault_len`, `+0x104` `fault_kind`,
  * `+0x108` `ext_regions_ptr`, `+0x110` `ext_regions_count`.
-/

namespace Trjitt.Backend.X64EmitOps

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.ConstDiv
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf

/-! ## 1. `TrjittNativeCtx` & Host Stack Layout Constants -/

abbrev ctxOffRegs            : Int32 := 0x00
abbrev ctxOffCu              : Int32 := 0x58
abbrev ctxOffExitCode        : Int32 := 0x60
abbrev ctxOffSyscallId       : Int32 := 0x64
abbrev ctxOffRodataPtr       : Int32 := 0x68
abbrev ctxOffRodataLen       : Int32 := 0x70
abbrev ctxOffStackPtr        : Int32 := 0x78
abbrev ctxOffStackLen        : Int32 := 0x80
abbrev ctxOffHeapPtr         : Int32 := 0x88
abbrev ctxOffHeapLen         : Int32 := 0x90
abbrev ctxOffInputPtr        : Int32 := 0x98
abbrev ctxOffInputLen        : Int32 := 0xA0
abbrev ctxOffRodataVaddr     : Int32 := 0xA8
abbrev ctxOffSyscallTramp    : Int32 := 0xB0
abbrev ctxOffUserData        : Int32 := 0xB8
abbrev ctxOffHaltPc          : Int32 := 0xC0
abbrev ctxOffStackWptr       : Int32 := 0xC8
abbrev ctxOffStackWlen       : Int32 := 0xD0
abbrev ctxOffHeapWptr        : Int32 := 0xD8
abbrev ctxOffHeapWlen        : Int32 := 0xE0
abbrev ctxOffInputWptr       : Int32 := 0xE8
abbrev ctxOffInputWlen       : Int32 := 0xF0
abbrev ctxOffFaultVaddr      : Int32 := 0xF8
abbrev ctxOffFaultLen        : Int32 := 0x100
abbrev ctxOffFaultKind       : Int32 := 0x104
abbrev ctxOffExtRegionsPtr   : Int32 := 0x108
abbrev ctxOffExtRegionsCount : Int32 := 0x110

/-- Canonical `fault_kind` ordinals written to `ctx + 0x104`. -/
abbrev faultKindNone           : UInt8 := 0
abbrev faultKindLoadAv         : UInt8 := 1
abbrev faultKindStoreAv        : UInt8 := 2
abbrev faultKindStackGapAv     : UInt8 := 3
abbrev faultKindDivZero        : UInt8 := 4
abbrev faultKindDivOverflow    : UInt8 := 5
abbrev faultKindUnsupported    : UInt8 := 6

/-- Uniform per-frame host stack offsets (identical at every call depth `0..maxCallDepth`).
    The depth-0 entry frame additionally reserves `160 B` (`[rsp+56..216)`) for the two 5-entry
    `(adj_base, eff_len)` indexed region tables `roTbl` (`80 B`) and `wrTbl` (`80 B`); callees at
    depth `> 0` keep the compact `48 B` header and address `[entry_rsp + 56/136]` via
    `[rsp + frameOffEntryRsp]`. (`6` callee pushes + return IP + `216` = `272 ≡ 0 mod 16`!) -/
abbrev frameOffRetAddr   : Int32 := 0
abbrev frameOffCtx       : Int32 := 8
abbrev frameOffWin0Spill : Int32 := 16
abbrev frameOffWin1Spill : Int32 := 24
abbrev frameOffGuestR10  : Int32 := 32
abbrev frameOffCallDepth : Int32 := 40
abbrev frameOffEntryRsp  : Int32 := 48
abbrev frameOffRoWinTbl  : Int32 := 56
abbrev frameOffWrWinTbl  : Int32 := 136
abbrev entryFrameBytes   : Int32 := 216
abbrev calleeHeaderBytes : Int32 := 48

/-- Invert an x86-64 condition code (exact bit-0 flip). -/
@[inline] def invertCond : X64Cond → X64Cond
  | .o  => .no | .no => .o
  | .b  => .ae | .ae => .b
  | .e  => .ne | .ne => .e
  | .be => .a  | .a  => .be
  | .s  => .ns | .ns => .s
  | .p  => .np | .np => .p
  | .l  => .ge | .ge => .l
  | .le => .g  | .g  => .le

@[simp] theorem invertCond_invert (cc : X64Cond) : invertCond (invertCond cc) = cc := by
  cases cc <;> rfl

@[inline] def winSpillXmm (slot : UInt8) : UInt8 := if slot == 0 then 5 else 6

/-- Host register for a live window slot (`0 → rdx`, `1 → rcx`, `2 → rbp`). -/
@[inline] def winHostReg (winSlot : UInt8) : X64Reg :=
  if winSlot == 0 then x64Win0
  else if winSlot == 1 then x64Win1
  else x64FrameTop

/-- Load a guest register `r` (`0..10`) into a chosen destination host register `dst`.
    For `r = 10` reads `[rsp + 32]` (`guest_r10`), avoiding any `ctx` reload! -/
@[inline] def emitLoadGuestReg (b : CodeBuf) (dst : X64Reg) (r : Reg) : CodeBuf :=
  if r.toNat < 10 then
    let hr := hostRegOf r
    if hr == dst then b else emitMov64rr b dst hr
  else
    emitMov64rm b dst rsp frameOffGuestR10

/-- Resolve a guest source operand (`r < 10` in-place; `r = 10` materialized into `scratch`). -/
@[inline] def resolveGuestSrc (b : CodeBuf) (r : Reg) (scratch : X64Reg) : CodeBuf × X64Reg :=
  if r.toNat < 10 then (b, hostRegOf r)
  else (emitMov64rm b scratch rsp frameOffGuestR10, scratch)

/-- Materialize a 64-bit constant into `dst` using the shortest Zen 5 encoding:
    `0 → XOR r32, r32 (2-3 B)`, `[1, 2^32) → MOV r32, imm32 (5-6 B)`,
    `[-2^31, -1] → MOV r64, imm32 (7 B)`, else `MOVABS r64, imm64 (10 B)`. -/
@[inline] def emitImm64Compact (b : CodeBuf) (dst : X64Reg) (v : UInt64) : CodeBuf :=
  if v == 0 then
    emitAlu32rr b .xor dst dst
  else if v < 0x100000000 then
    emitMov32ri b dst v.toUInt32
  else if v ≥ 0xFFFFFFFF80000000 then
    emitMov64ri32 b dst (Int32.ofUInt32 v.toUInt32)
  else
    emitMov64ri b dst v

/-- Materialize a sign-extended 32-bit immediate (`sext32To64 imm`) compactly into `dst`. -/
def emitSext32Compact (b : CodeBuf) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  if imm == 0 then
    emitAlu32rr b .xor dst dst
  else if imm.toInt ≥ 0 then
    emitMov32ri b dst imm.toUInt32
  else
    emitMov64ri32 b dst imm

@[inline] private def emitSext32CompactFast (b : CodeBuf) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  if imm == 0 then
    emitAlu32rr b .xor dst dst
  else if imm ≥ 0 then
    emitMov32ri b dst imm.toUInt32
  else
    emitMov64ri32 b dst imm

@[csimp] private theorem emitSext32Compact_eq_fast : emitSext32Compact = emitSext32CompactFast := by
  funext b dst imm
  unfold emitSext32Compact emitSext32CompactFast
  by_cases h0 : (imm == 0) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (0 : Int32) ≤ imm
    · have hi : 0 ≤ imm.toInt := by simpa [Int32.le_iff_toInt_le] using h
      simp only [ge_iff_le, h, hi, ↓reduceIte]
    · have hi : ¬ (0 ≤ imm.toInt) := by simpa [Int32.le_iff_toInt_le] using h
      simp only [ge_iff_le, h, hi, ↓reduceIte]

#trjitt_verify_axioms emitSext32Compact_eq_fast

/-- Emit a single-instruction 1/2/4/8-byte memory load `dst := mem[base + disp]`. -/
@[inline] def emitMemLoadWidth (b : CodeBuf) (w : MemWidth) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  match w with
  | .b1 => emitMovzx8rm b dst base disp
  | .b2 => emitMovzx16rm b dst base disp
  | .b4 => emitMov32rm b dst base disp
  | .b8 => emitMov64rm b dst base disp

/-- Emit a single-instruction 1/2/4/8-byte memory store `mem[base + disp] := src`. -/
@[inline] def emitMemStoreWidth (b : CodeBuf) (w : MemWidth) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  match w with
  | .b1 => emitMov8mr b base disp src
  | .b2 => emitMov16mr b base disp src
  | .b4 => emitMov32mr b base disp src
  | .b8 => emitMov64mr b base disp src

/-- How often the frame accesses in the slots from `pc` to `stop` have each offset, a word for each of the 4096.
    One read a slot: the tag is the lowest byte and the offset the fifth and sixth. -/
private def frameOffsets (slots : ByteArray) (stop pc : UInt32) (hist : ByteArray) : ByteArray :=
  if h : pc < stop then
    let w := Trjitt.FastByteSlab.baReadU64LE slots (pc.toUInt64 <<< 4).toNat
    if w.toUInt8 - 21 < 3 && w &&& 0xF00000000000 == 0xF00000000000 then
      let at_ := ((w >>> 30) &&& 0x3FFC).toNat
      frameOffsets slots stop (pc + 1) (Trjitt.FastByteSlab.baWriteU32LE hist at_ (Trjitt.FastByteSlab.baReadU32LE hist at_ + 1))
    else frameOffsets slots stop (pc + 1) hist
  else hist
termination_by stop.toNat - pc.toNat
decreasing_by all_goals
  have h := UInt32.lt_iff_toNat_lt.mp h
  have := stop.toNat_lt
  have : (pc + 1).toNat = pc.toNat + 1 := by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
  omega

/-- One of the next slots from byte `off` on is a frame access. -/
private def anyFrameAccess (slots : ByteArray) : Nat → UInt64 → Bool
  | 0, _ => false
  | n + 1, off =>
    if (Trjitt.FastByteSlab.baReadU64LE slots off.toNat).toUInt8 - 21 < 3 then true else anyFrameAccess slots n (off + 16)

/-- The count of offset `i`, and none for an `i` that is not below 4096. -/
@[inline] private def frameCount (hist : ByteArray) (i : UInt32) : UInt32 := Trjitt.FastByteSlab.baReadU32LE hist (i.toUInt64 <<< 2).toNat

/-- The first offset in use, or the one before it. -/
private def firstFrameOffset (hist : ByteArray) : Nat → UInt32 → UInt32
  | 0, i => i
  | n + 1, i => if Trjitt.FastByteSlab.baReadU64LE hist (i.toUInt64 <<< 2).toNat == 0 then firstFrameOffset hist n (i + 2) else i

/-- The accesses at the offsets from `i` on, for `n` offsets. -/
private def frameTail (hist : ByteArray) : Nat → UInt32 → UInt32 → UInt32
  | 0, _, sum => sum
  | n + 1, i, sum => frameTail hist n (i + 1) (sum + frameCount hist i)

/-- `cur` counts the accesses in the 256 bytes that end in front of `i`. `i - 256` wraps to an offset with no count for the first ones. -/
private def slideFrame (hist : ByteArray) : Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32
  | 0, _, _, _, bias => bias
  | n + 1, i, cur, best, bias =>
    let cur := cur + frameCount hist i - frameCount hist (i - 256)
    if cur > best && i ≥ 255 then slideFrame hist n (i + 1) cur cur (4096 + 127 - i)
    else slideFrame hist n (i + 1) cur best bias

/-- Pick the densest 256-byte interval of a fixed frame. The packed
    fast-frame tags 21..23 all carry the original offset in bytes 4..5.
    This scan only chooses a layout, so even unreachable slots are safe
    to count. Keep rbp unbiased unless the savings cover setup. -/
@[irreducible] private def bestFrameBias (ir : PackedIrProg) (cfg : AgaveConfig) : Nat :=
  if !fixedFrame4K ir.version cfg || ir.slots.size != 16 * ir.numSlots || ir.numSlots ≥ 2 ^ 32 then 0
  -- Nothing to count. The kernel, too, comes through here with its small programs, and the table is large for it.
  else if !anyFrameAccess ir.slots ir.numSlots 0 then 0
  else
    let hist := frameOffsets ir.slots ir.numSlots.toUInt32 0 (Trjitt.ElfReloc.zeroByteArray 16384)
    let first := firstFrameOffset hist 2048 0
    -- The accesses that reach without a bias, and one pair of instructions to set it up.
    (slideFrame hist (4096 - first.toNat) first 0 (frameTail hist 128 3968 2) 0).toNat

@[inline] def x64FrameBias (ir : PackedIrProg) (cfg : AgaveConfig) : Nat :=
  min (bestFrameBias ir cfg) 3968

theorem x64FrameBias_bound (ir : PackedIrProg) (cfg : AgaveConfig) :
    x64FrameBias ir cfg ≤ 3968 := Nat.min_le_right _ _

private theorem int32_ofInt_int16 (x : Int16) : Int32.ofInt x.toInt = x.toInt32 := by
  apply Int32.toInt_inj.mp
  rw [Int16.toInt_toInt32]
  have h1 : -2 ^ 15 ≤ x.toInt := x.le_toInt
  have h2 : x.toInt < 2 ^ 15 := x.toInt_lt
  exact Int32.toInt_ofInt_of_le (by omega) (by omega)

private theorem int32_ofInt_uint16 (x : UInt16) : Int32.ofInt x.toNat = Int32.ofUInt32 x.toUInt32 := by
  apply Int32.toBitVec_inj.mp
  rw [Int32.toBitVec_ofInt]
  change BitVec.ofInt 32 (x.toNat : Int) = x.toUInt32.toBitVec
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  change x.toNat % 2 ^ 32 = x.toUInt32.toNat
  rw [UInt16.toNat_toUInt32]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.toNat_lt (by decide))

def x64FrameDisp (bias : Nat) (off : Int16) : Int16 :=
  Int16.ofInt (off.toInt + bias)

@[inline] private def x64FrameDispFast (bias : Nat) (off : Int16) : Int16 :=
  off + Int16.ofUInt16 bias.toUInt16

@[csimp] private theorem x64FrameDisp_eq_fast : x64FrameDisp = x64FrameDispFast := by
  funext bias off
  unfold x64FrameDisp x64FrameDispFast
  apply Int16.toBitVec_inj.mp
  rw [Int16.toBitVec_ofInt, Int16.toBitVec_add]
  change BitVec.ofInt 16 (off.toBitVec.toInt + (bias : Int)) = off.toBitVec + bias.toUInt16.toBitVec
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  congr 1

@[inline] def emitX64PinFrame (b : CodeBuf) (idx : X64Reg) (bias : Nat) : CodeBuf :=
  if bias == 0 then emitAlu64rr b .add rbp idx
  else emitLea64Sib b rbp rbp idx 0 (Int32.ofInt (-(bias : Int)))

#trjitt_verify_axioms x64FrameBias_bound
#trjitt_verify_axioms x64FrameDisp_eq_fast

/-- Emit a 1-instruction `fastFrameLoad`: `dst := mem[rbp + off]` (`4–7 B`, `0` bounds check!). -/
def emitX64FastFrameLoad (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) : CodeBuf :=
  if dst.toNat < 10 then
    emitMemLoadWidth b w (hostRegOf dst) x64FrameTop (Int32.ofInt off.toInt)
  else b

@[inline] private def emitX64FastFrameLoadFast (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) : CodeBuf :=
  if dst.toNat < 10 then
    emitMemLoadWidth b w (hostRegOf dst) x64FrameTop off.toInt32
  else b

@[csimp] private theorem emitX64FastFrameLoad_eq_fast : emitX64FastFrameLoad = emitX64FastFrameLoadFast := by
  funext b w dst off
  unfold emitX64FastFrameLoad emitX64FastFrameLoadFast
  rw [int32_ofInt_int16]

/-- Emit a 1-instruction `fastFrameStoreReg`: `mem[rbp + off] := src` (`4–7 B`, `0` bounds check!). -/
def emitX64FastFrameStoreReg (b : CodeBuf) (w : MemWidth) (src : Reg) (off : Int16) : CodeBuf :=
  let (b1, hSrc) := resolveGuestSrc b src rax
  emitMemStoreWidth b1 w x64FrameTop (Int32.ofInt off.toInt) hSrc

@[inline] private def emitX64FastFrameStoreRegFast (b : CodeBuf) (w : MemWidth) (src : Reg) (off : Int16) : CodeBuf :=
  let (b1, hSrc) := resolveGuestSrc b src rax
  emitMemStoreWidth b1 w x64FrameTop off.toInt32 hSrc

@[csimp] private theorem emitX64FastFrameStoreReg_eq_fast : emitX64FastFrameStoreReg = emitX64FastFrameStoreRegFast := by
  funext b w src off
  unfold emitX64FastFrameStoreReg emitX64FastFrameStoreRegFast
  rw [int32_ofInt_int16]

/-- A dword immediate already has the desired encoding. REX.W C7 sign extends
    a nonzero immediate for a qword store. For zero, XOR plus MOV saves two bytes. -/
@[inline] def emitFastStoreImmAt (b : CodeBuf) (w : MemWidth) (base : X64Reg)
    (disp imm : Int32) : CodeBuf :=
  match w with
  | .b4 => emitMov32mi b base disp imm.toUInt32
  | .b8 => if imm == 0 then emitMemStoreWidth (emitSext32Compact b rax imm) .b8 base disp rax
           else emitMov64mi b base disp imm
  | _ => emitMemStoreWidth (emitSext32Compact b rax imm) w base disp rax

/-- Emit a `fastFrameStoreImm`: `mem[rbp + off] := sext32(imm)` (`0` bounds check!). -/
def emitX64FastFrameStoreImm (b : CodeBuf) (w : MemWidth) (off : Int16) (imm : Int32) : CodeBuf :=
  emitFastStoreImmAt b w x64FrameTop (Int32.ofInt off.toInt) imm

@[inline] private def emitX64FastFrameStoreImmFast (b : CodeBuf) (w : MemWidth) (off : Int16) (imm : Int32) : CodeBuf :=
  emitFastStoreImmAt b w x64FrameTop off.toInt32 imm

@[csimp] private theorem emitX64FastFrameStoreImm_eq_fast : emitX64FastFrameStoreImm = emitX64FastFrameStoreImmFast := by
  funext b w off imm
  unfold emitX64FastFrameStoreImm emitX64FastFrameStoreImmFast
  rw [int32_ofInt_int16]

/-- Emit a 1-instruction `fastWinLoad`: `dst := mem[winReg + delta]` (`0` `test rcx; je`!). -/
def emitX64FastWinLoad (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (dst : Reg) (delta : UInt16) : CodeBuf :=
  if dst.toNat < 10 then
    emitMemLoadWidth b w (hostRegOf dst) (winHostReg winSlot) (Int32.ofInt delta.toNat)
  else b

@[inline] private def emitX64FastWinLoadFast (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (dst : Reg) (delta : UInt16) : CodeBuf :=
  if dst.toNat < 10 then
    emitMemLoadWidth b w (hostRegOf dst) (winHostReg winSlot) (Int32.ofUInt32 delta.toUInt32)
  else b

@[csimp] private theorem emitX64FastWinLoad_eq_fast : emitX64FastWinLoad = emitX64FastWinLoadFast := by
  funext b winSlot w dst delta
  unfold emitX64FastWinLoad emitX64FastWinLoadFast
  rw [int32_ofInt_uint16]

/-- Emit a 1-instruction `fastWinStoreReg`: `mem[winReg + delta] := src` (`0` `test rcx; je`!). -/
def emitX64FastWinStoreReg (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (src : Reg) (delta : UInt16) : CodeBuf :=
  let (b1, hSrc) := resolveGuestSrc b src rax
  emitMemStoreWidth b1 w (winHostReg winSlot) (Int32.ofInt delta.toNat) hSrc

@[inline] private def emitX64FastWinStoreRegFast (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (src : Reg) (delta : UInt16) : CodeBuf :=
  let (b1, hSrc) := resolveGuestSrc b src rax
  emitMemStoreWidth b1 w (winHostReg winSlot) (Int32.ofUInt32 delta.toUInt32) hSrc

@[csimp] private theorem emitX64FastWinStoreReg_eq_fast : emitX64FastWinStoreReg = emitX64FastWinStoreRegFast := by
  funext b winSlot w src delta
  unfold emitX64FastWinStoreReg emitX64FastWinStoreRegFast
  rw [int32_ofInt_uint16]

/-- Emit a `fastWinStoreImm`: `mem[winReg + delta] := sext32(imm)` (`0` `test rcx; je`!). -/
def emitX64FastWinStoreImm (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (delta : UInt16) (imm : Int32) : CodeBuf :=
  emitFastStoreImmAt b w (winHostReg winSlot) (Int32.ofInt delta.toNat) imm

@[inline] private def emitX64FastWinStoreImmFast (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (delta : UInt16) (imm : Int32) : CodeBuf :=
  emitFastStoreImmAt b w (winHostReg winSlot) (Int32.ofUInt32 delta.toUInt32) imm

@[csimp] private theorem emitX64FastWinStoreImm_eq_fast : emitX64FastWinStoreImm = emitX64FastWinStoreImmFast := by
  funext b winSlot w delta imm
  unfold emitX64FastWinStoreImm emitX64FastWinStoreImmFast
  rw [int32_ofInt_uint16]

#trjitt_verify_axioms emitX64FastFrameLoad_eq_fast
#trjitt_verify_axioms emitX64FastFrameStoreReg_eq_fast
#trjitt_verify_axioms emitX64FastFrameStoreImm_eq_fast
#trjitt_verify_axioms emitX64FastWinLoad_eq_fast
#trjitt_verify_axioms emitX64FastWinStoreReg_eq_fast
#trjitt_verify_axioms emitX64FastWinStoreImm_eq_fast

/-! ## 2. Granlund-Montgomery Constant Division & Modulo on Zen 5 (`0` 30-Cycle `DIV`!) -/

/-- Emit verified 64-bit unsigned constant division `dst := dst / d` using `ConstDiv.Udiv64Magic`.
    Uses ONLY `rax` and `rdx` (preserving `rcx` and all other guest registers!). -/
def emitX64ConstUdiv64Plan (b : CodeBuf) (dst : X64Reg) (plan : Udiv64Magic) : CodeBuf :=
  match plan with
  | .one => b
  | .pow2 k => emitShift64imm b .shr dst k.toUInt8
  | .mulShift m sh =>
    let b := emitImm64Compact b rax m
    let b := emitMul64 b dst
    let b := emitMov64rr b dst rdx
    if sh == 0 then b else emitShift64imm b .shr dst sh.toUInt8
  | .mulAddShift mLow sh =>
    let b := emitImm64Compact b rax mLow
    let b := emitMul64 b dst
    let b := emitAlu64rr b .sub dst rdx
    let b := emitShift64imm b .shr dst 1
    let b := emitAlu64rr b .add dst rdx
    if sh ≤ 1 then b else emitShift64imm b .shr dst (sh - 1).toUInt8

/-- Emit verified 64-bit unsigned constant modulo `dst := dst % d` using `ConstDiv.Udiv64Magic`.
    Uses ONLY `rax` and `rdx` (preserving `rcx` and all other guest registers!). -/
def emitX64ConstUmod64Plan (b : CodeBuf) (dst : X64Reg) (d : UInt64) (plan : Udiv64Magic) : CodeBuf :=
  match plan with
  | .one => emitAlu32rr b .xor dst dst
  | .pow2 k =>
    if k == 8 then emitMovzx8_64 b dst dst
    else if k == 16 then emitMovzx16_64 b dst dst
    else if k == 32 then emitMov32rr b dst dst
    else if k < 31 then emitAlu64ri32 b .and dst (Int32.ofInt ((1 <<< k) - 1))
    else
      let b := emitImm64Compact b rax (((1 : UInt64) <<< k.toUInt64) - 1)
      emitAlu64rr b .and dst rax
  | .mulShift m sh =>
    let b := emitImm64Compact b rax m
    let b := emitMul64 b dst
    let b := if sh == 0 then b else emitShift64imm b .shr rdx sh.toUInt8
    let b :=
      if d < 0x80000000 then emitImul64rri32 b rdx rdx (Int32.ofInt d.toNat)
      else
        let b := emitImm64Compact b rax d
        emitImul64rr b rdx rax
    emitAlu64rr b .sub dst rdx
  | .mulAddShift mLow sh =>
    let b := emitImm64Compact b rax mLow
    let b := emitMul64 b dst
    let b := emitMov64rr b rax dst
    let b := emitAlu64rr b .sub rax rdx
    let b := emitShift64imm b .shr rax 1
    let b := emitAlu64rr b .add rax rdx
    let b := if sh ≤ 1 then b else emitShift64imm b .shr rax (sh - 1).toUInt8
    let b :=
      if d < 0x80000000 then emitImul64rri32 b rax rax (Int32.ofInt d.toNat)
      else
        let b := emitImm64Compact b rdx d
        emitImul64rr b rax rdx
    emitAlu64rr b .sub dst rax

/-- Emit verified 32-bit unsigned constant division `dst := zext32(dst.toUInt32 / d)`.
    Zero post-shift `MUL64` for all non-power-of-two 32-bit divisors! Uses ONLY `rax`, `rdx`. -/
def emitX64ConstUdiv32Plan (b : CodeBuf) (dst : X64Reg) (plan : Udiv32Magic) : CodeBuf :=
  match plan with
  | .one => emitMov32rr b dst dst
  | .pow2 k => emitShift32imm b .shr dst k.toUInt8
  | .umulh m =>
    let b := emitMov32rr b rax dst
    let b := emitImm64Compact b rdx m
    let b := emitMul64 b rdx
    emitMov64rr b dst rdx

/-- Emit verified 32-bit unsigned constant modulo `dst := zext32(dst.toUInt32 % d)`.
    Uses ONLY `rax`, `rdx`. -/
def emitX64ConstUmod32Plan (b : CodeBuf) (dst : X64Reg) (d : UInt32) (plan : Udiv32Magic) : CodeBuf :=
  match plan with
  | .one => emitAlu32rr b .xor dst dst
  | .pow2 k =>
    if k == 8 then emitMovzx8_64 b dst dst
    else if k == 16 then emitMovzx16_64 b dst dst
    else emitAlu32ri32 b .and dst (Int32.ofInt ((1 <<< k) - 1))
  | .umulh m =>
    let b := emitMov32rr b rax dst
    let b := emitImm64Compact b rdx m
    let b := emitMul64 b rdx
    let b :=
      if d < 0x80000000 then emitImul32rri32 b rdx rdx (Int32.ofInt d.toNat)
      else
        let b := emitMov32ri b rax d
        emitImul32rr b rdx rax
    emitAlu32rr b .sub dst rdx

/-! ## 3. Core sBPF v0..v3 ALU64, ALU32, Endian, & LDDW Emitters -/

/-- Emit sBPF `LDDW dst, imm64` using shortest Zen 5 immediate form. -/
@[inline] def emitX64Lddw (b : CodeBuf) (dst : Reg) (imm64 : UInt64) : CodeBuf :=
  if dst.toNat < 10 then emitImm64Compact b (hostRegOf dst) imm64 else b

/-- Emit sBPF `endian` (`le16/le32/le64/be16/be32/be64`) on `dst`. -/
def emitX64Endian (b : CodeBuf) (kind : EndianKind) (dst : Reg) : CodeBuf :=
  if dst.toNat ≥ 10 then b
  else
    let hDst := hostRegOf dst
    match kind with
    | .le16 => emitMovzx16_64 b hDst hDst
    | .le32 => emitMov32rr b hDst hDst
    | .le64 => b
    | .be16 =>
      let b := emitRor16imm b hDst 8
      emitMovzx16_64 b hDst hDst
    | .be32 => emitBswap32 b hDst
    | .be64 => emitBswap64 b hDst

/-- Emit pure (non-trapping) 64-bit immediate ALU operation on `dst`.
    Returns `(code, clobbersWin0, clobbersWin1)`. -/
@[inline] def emitX64Alu64ImmPure (ver : Version) (b : CodeBuf) (op : AluOp) (dst : X64Reg) (imm : Int32) :
    CodeBuf × Bool × Bool :=
  match op with
  | .add => (if imm == 0 then b else emitAlu64ri32 b .add dst imm, false, false)
  | .sub =>
    if ver.swapSubImm then
      if imm == 0 then (emitNeg64 b dst, false, false)
      else
        let b := emitSext32Compact b rax imm
        let b := emitAlu64rr b .sub rax dst
        (emitMov64rr b dst rax, false, false)
    else
      (if imm == 0 then b else emitAlu64ri32 b .sub dst imm, false, false)
  | .mul => (emitImul64rri32 b dst dst imm, false, false)
  | .or  => (if imm == 0 then b else emitAlu64ri32 b .or dst imm, false, false)
  | .and => (emitAlu64ri32 b .and dst imm, false, false)
  | .xor => (if imm == 0 then b else emitAlu64ri32 b .xor dst imm, false, false)
  | .mov => (emitSext32Compact b dst imm, false, false)
  | .neg => (emitNeg64 b dst, false, false)
  | .lsh =>
    let sh := imm.toUInt32.toUInt8 &&& 63
    (if sh == 0 then b else emitShift64imm b .shl dst sh, false, false)
  | .rsh =>
    let sh := imm.toUInt32.toUInt8 &&& 63
    (if sh == 0 then b else emitShift64imm b .shr dst sh, false, false)
  | .arsh =>
    let sh := imm.toUInt32.toUInt8 &&& 63
    (if sh == 0 then b else emitShift64imm b .sar dst sh, false, false)
  | .hor64 =>
    if imm == 0 then (b, false, false)
    else
      let b := emitMov32ri b rax imm.toUInt32
      let b := emitShift64imm b .shl rax 32
      (emitAlu64rr b .or dst rax, false, false)
  | .uhmul =>
    let b := emitMov32ri b rax imm.toUInt32
    let b := emitMul64 b dst
    (emitMov64rr b dst rdx, true, false)
  | .shmul =>
    let b := emitSext32Compact b rax imm
    let b := emitImul64Wide b dst
    (emitMov64rr b dst rdx, true, false)
  | .div | .mod | .sdiv | .smod => (b, false, false)

/-- Emit full 64-bit immediate ALU operation (including `#DE`-free division/modulo with
    Granlund-Montgomery strength reduction and cold fault jumps). -/
@[inline] def emitX64Alu64Imm (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then
    if dst.toNat == 10 && ver.manualStackFrameBump && op == .add then
      let b := emitAlu64ri32 b .add x64FrameTop imm
      let b := emitMov64rm b rax rsp frameOffGuestR10
      let b := emitAlu64ri32 b .add rax imm
      (emitMov64mr b rsp frameOffGuestR10 rax, false, false)
    else (b, false, false)
  else
    let hDst := hostRegOf dst
    match op with
    | .div | .mod =>
      let bVal := sext32To64 imm
      let d := if ver.enablePqr then zext32 bVal else bVal
      if d == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else
        match chooseUdiv64Magic d with
        | some plan =>
          let b' := if op == .div then emitX64ConstUdiv64Plan b hDst plan
                    else emitX64ConstUmod64Plan b hDst d plan
          let clob0 := match plan with | .one | .pow2 _ => false | _ => true
          (b', clob0, false)
        | none =>
          let b := emitMov64rr b rax hDst
          let b := emitAlu32rr b .xor rdx rdx
          let b := emitImm64Compact b rcx d
          let b := emitDiv64 b rcx
          let b := emitMov64rr b hDst (if op == .div then rax else rdx)
          (b, true, true)
    | .sdiv | .smod =>
      let d := sext32To64 imm
      if d == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else if d == 0xFFFFFFFFFFFFFFFF then
        let b := emitMov64ri b rax 0x8000000000000000
        let b := emitAlu64rr b .cmp hDst rax
        let b := emitJccFixup b .e divOvfTgt
        let b := if op == .sdiv then emitNeg64 b hDst else emitAlu32rr b .xor hDst hDst
        (b, false, false)
      else
        let b := emitMov64rr b rax hDst
        let b := emitCqo b
        let b := emitSext32Compact b rcx imm
        let b := emitIdiv64 b rcx
        let b := emitMov64rr b hDst (if op == .sdiv then rax else rdx)
        (b, true, true)
    | _ => emitX64Alu64ImmPure ver b op hDst imm

/-- Emit pure (non-trapping) 64-bit register-register ALU operation (`dst`, `src` already resolved). -/
@[inline] def emitX64Alu64RegPure (b : CodeBuf) (op : AluOp) (dst src : X64Reg) : CodeBuf × Bool × Bool :=
  match op with
  | .add  => (emitAlu64rr b .add dst src, false, false)
  | .sub  => (emitAlu64rr b .sub dst src, false, false)
  | .mul  => (emitImul64rr b dst src, false, false)
  | .or   => (emitAlu64rr b .or dst src, false, false)
  | .and  => (emitAlu64rr b .and dst src, false, false)
  | .xor  => (emitAlu64rr b .xor dst src, false, false)
  | .mov  => (if dst == src then b else emitMov64rr b dst src, false, false)
  | .neg  => (emitNeg64 b dst, false, false)
  | .lsh  => (emitShift64cl (emitMov64rr b rcx src) .shl dst, false, true)
  | .rsh  => (emitShift64cl (emitMov64rr b rcx src) .shr dst, false, true)
  | .arsh => (emitShift64cl (emitMov64rr b rcx src) .sar dst, false, true)
  | .uhmul =>
    let b := emitMov64rr b rax dst
    let b := emitMul64 b src
    (emitMov64rr b dst rdx, true, false)
  | .shmul =>
    let b := emitMov64rr b rax dst
    let b := emitImul64Wide b src
    (emitMov64rr b dst rdx, true, false)
  | .hor64 | .div | .mod | .sdiv | .smod => (b, false, false)

/-- Emit full 64-bit register-register ALU operation (including `#DE`-free `div`/`mod`/`sdiv`/`smod`). -/
@[inline] def emitX64Alu64Reg (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then (b, false, false)
  else
    let hDst := hostRegOf dst
    let useRcx := src.toNat ≥ 10
    match op with
    | .div | .mod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest64rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      let b := emitMov64rr b rax hDst
      let b := emitAlu32rr b .xor rdx rdx
      let b := emitDiv64 b hSrc
      let b := emitMov64rr b hDst (if op == .div then rax else rdx)
      (b, true, useRcx)
    | .sdiv | .smod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest64rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      -- Guard `INT64_MIN / -1`: `cmp hSrc, -1; jne +19; movabs rax, INT64_MIN; cmp hDst, rax; je divOvfTgt`
      let b := emitAlu64ri32 b .cmp hSrc (-1)
      let b := emitJccRel8 b .ne 19
      let b := emitMov64ri b rax 0x8000000000000000
      let b := emitAlu64rr b .cmp hDst rax
      let b := emitJccFixup b .e divOvfTgt
      let b := emitMov64rr b rax hDst
      let b := emitCqo b
      let b := emitIdiv64 b hSrc
      let b := emitMov64rr b hDst (if op == .sdiv then rax else rdx)
      (b, true, useRcx)
    | _ =>
      let (b, hSrc) := resolveGuestSrc b src rax
      match op with
      | .uhmul | .shmul =>
        -- Avoid `hSrc == rax` clobber when `src == 10`: use `rcx` instead.
        let (b0, hSrc') := resolveGuestSrc b src rcx
        let (b1, c0, _) := emitX64Alu64RegPure b0 op hDst hSrc'
        (b1, c0, useRcx)
      | _ => emitX64Alu64RegPure b op hDst hSrc

/-- Emit full 32-bit immediate ALU operation matching `SbpfSem.evalAlu32` for v0..v3. -/
@[inline] def emitX64Alu32Imm (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then (b, false, false)
  else
    let hDst := hostRegOf dst
    let ext32 (b : CodeBuf) : CodeBuf :=
      if ver.explicitSignExt then b else emitMovsxd b hDst hDst
    match op with
    | .add => (ext32 (emitAlu32ri32 b .add hDst imm), false, false)
    | .sub =>
      let b1 :=
        if ver.swapSubImm then
          if imm == 0 then emitNeg32 b hDst
          else
            let b := emitMov32ri b rax imm.toUInt32
            let b := emitAlu32rr b .sub rax hDst
            emitMov32rr b hDst rax
        else emitAlu32ri32 b .sub hDst imm
      (ext32 b1, false, false)
    | .mul =>
      let b1 := emitImul32rri32 b hDst hDst imm
      (if ver.enablePqr then b1 else ext32 b1, false, false)
    | .or  => (emitAlu32ri32 b .or hDst imm, false, false)
    | .and => (emitAlu32ri32 b .and hDst imm, false, false)
    | .xor => (emitAlu32ri32 b .xor hDst imm, false, false)
    | .mov =>
      if imm == 0 then (emitAlu32rr b .xor hDst hDst, false, false)
      else (emitMov32ri b hDst imm.toUInt32, false, false)
    | .neg => (emitNeg32 b hDst, false, false)
    | .lsh =>
      let sh := imm.toUInt32.toUInt8 &&& 31
      (if sh == 0 then emitMov32rr b hDst hDst else emitShift32imm b .shl hDst sh, false, false)
    | .rsh =>
      let sh := imm.toUInt32.toUInt8 &&& 31
      (if sh == 0 then emitMov32rr b hDst hDst else emitShift32imm b .shr hDst sh, false, false)
    | .arsh =>
      let sh := imm.toUInt32.toUInt8 &&& 31
      (if sh == 0 then emitMov32rr b hDst hDst else emitShift32imm b .sar hDst sh, false, false)
    | .div | .mod =>
      let d32 := imm.toUInt32
      if d32 == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else
        match chooseUdiv32Magic d32 with
        | some plan =>
          let b' := if op == .div then emitX64ConstUdiv32Plan b hDst plan
                    else emitX64ConstUmod32Plan b hDst d32 plan
          let clob0 := match plan with | .one | .pow2 _ => false | _ => true
          (b', clob0, false)
        | none =>
          let b := emitMov32rr b rax hDst
          let b := emitAlu32rr b .xor rdx rdx
          let b := emitMov32ri b rcx d32
          let b := emitDiv32 b rcx
          let b := emitMov32rr b hDst (if op == .div then rax else rdx)
          (b, true, true)
    | .sdiv | .smod =>
      let d32 := imm.toUInt32
      if d32 == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else if d32 == 0xFFFFFFFF then
        let b := emitMov32ri b rax 0x80000000
        let b := emitAlu32rr b .cmp hDst rax
        let b := emitJccFixup b .e divOvfTgt
        let b := if op == .sdiv then emitNeg32 b hDst else emitAlu32rr b .xor hDst hDst
        (b, false, false)
      else
        let b := emitMov32rr b rax hDst
        let b := emitCdq b
        let b := emitMov32ri b rcx d32
        let b := emitIdiv32 b rcx
        let b := emitMov32rr b hDst (if op == .sdiv then rax else rdx)
        (b, true, true)
    | .uhmul | .shmul | .hor64 => (b, false, false)

/-- Emit full 32-bit register-register ALU operation matching `SbpfSem.evalAlu32` for v0..v3. -/
@[inline] def emitX64Alu32Reg (ver : Version) (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then (b, false, false)
  else
    let hDst := hostRegOf dst
    let ext32 (b : CodeBuf) : CodeBuf :=
      if ver.explicitSignExt then b else emitMovsxd b hDst hDst
    let useRcx := src.toNat ≥ 10
    match op with
    | .div | .mod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest32rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      let b := emitMov32rr b rax hDst
      let b := emitAlu32rr b .xor rdx rdx
      let b := emitDiv32 b hSrc
      let b := emitMov32rr b hDst (if op == .div then rax else rdx)
      (b, true, useRcx)
    | .sdiv | .smod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest32rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      -- Guard `INT32_MIN / -1`: `cmp r32, -1; jne +13; mov eax, 0x80000000; cmp hDst32, eax; je divOvfTgt`
      let b := emitAlu32ri32 b .cmp hSrc (-1)
      let b := emitJccRel8 b .ne (if hDst.val ≥ 8 then 14 else 13)
      let b := emitMov32ri b rax 0x80000000
      let b := emitAlu32rr b .cmp hDst rax
      let b := emitJccFixup b .e divOvfTgt
      let b := emitMov32rr b rax hDst
      let b := emitCdq b
      let b := emitIdiv32 b hSrc
      let b := emitMov32rr b hDst (if op == .sdiv then rax else rdx)
      (b, true, useRcx)
    | _ =>
      let (b, hSrc) := resolveGuestSrc b src rax
      match op with
      | .add  => (ext32 (emitAlu32rr b .add hDst hSrc), false, false)
      | .sub  => (ext32 (emitAlu32rr b .sub hDst hSrc), false, false)
      | .mul  =>
        let b1 := emitImul32rr b hDst hSrc
        (if ver.enablePqr then b1 else ext32 b1, false, false)
      | .or   => (emitAlu32rr b .or hDst hSrc, false, false)
      | .and  => (emitAlu32rr b .and hDst hSrc, false, false)
      | .xor  => (emitAlu32rr b .xor hDst hSrc, false, false)
      | .mov  =>
        if ver.explicitSignExt then (emitMovsxd b hDst hSrc, false, false)
        else (emitMov32rr b hDst hSrc, false, false)
      | .neg  => (emitNeg32 b hDst, false, false)
      | .lsh  => (emitShift32cl (emitMov64rr b rcx hSrc) .shl hDst, false, true)
      | .rsh  => (emitShift32cl (emitMov64rr b rcx hSrc) .shr hDst, false, true)
      | .arsh => (emitShift32cl (emitMov64rr b rcx hSrc) .sar hDst, false, true)
      | .uhmul | .shmul | .hor64 | .div | .mod | .sdiv | .smod => (b, false, false)

/-! ## 4. Compact Compare/Test Emitters (`TEST r, r` for Zero, `3 B` vs `4 B`) -/

/-- Emit 64-bit compare/test setting `RFLAGS` for `JmpCond` with immediate operand. -/
@[inline] def emitX64Cmp64Imm (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) : CodeBuf :=
  let (b, hLhs) := resolveGuestSrc b lhs rax
  match cond with
  | .set => emitTest64ri32 b hLhs imm
  | _ =>
    if imm == 0 then emitTest64rr b hLhs hLhs
    else emitAlu64ri32 b .cmp hLhs imm

/-- Emit 64-bit compare/test setting `RFLAGS` for `JmpCond` with register operand. -/
@[inline] def emitX64Cmp64Reg (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) : CodeBuf :=
  if lhs.toNat < 10 && rhs.toNat < 10 then
    let hLhs := hostRegOf lhs
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest64rr b hLhs hRhs
    | _    => emitAlu64rr b .cmp hLhs hRhs
  else if lhs.toNat ≥ 10 && rhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest64rr b rax rax
    | _    => emitAlu64rr b .cmp rax rax
  else if lhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest64rr b rax hRhs
    | _    => emitAlu64rr b .cmp rax hRhs
  else
    let hLhs := hostRegOf lhs
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest64rr b hLhs rax
    | _    => emitAlu64rr b .cmp hLhs rax

/-- Emit 32-bit compare/test setting `RFLAGS` for `JmpCond` with immediate operand. -/
@[inline] def emitX64Cmp32Imm (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) : CodeBuf :=
  let (b, hLhs) := resolveGuestSrc b lhs rax
  match cond with
  | .set => emitTest32ri32 b hLhs imm.toUInt32
  | _ =>
    if imm == 0 then emitTest32rr b hLhs hLhs
    else emitAlu32ri32 b .cmp hLhs imm

/-- Emit 32-bit compare/test setting `RFLAGS` for `JmpCond` with register operand. -/
@[inline] def emitX64Cmp32Reg (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) : CodeBuf :=
  if lhs.toNat < 10 && rhs.toNat < 10 then
    let hLhs := hostRegOf lhs
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest32rr b hLhs hRhs
    | _    => emitAlu32rr b .cmp hLhs hRhs
  else if lhs.toNat ≥ 10 && rhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest32rr b rax rax
    | _    => emitAlu32rr b .cmp rax rax
  else if lhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest32rr b rax hRhs
    | _    => emitAlu32rr b .cmp rax hRhs
  else
    let hLhs := hostRegOf lhs
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest32rr b hLhs rax
    | _    => emitAlu32rr b .cmp hLhs rax

/-- Flags for the branch of a `fusedCmpBranch` whose ALU op is `and`, with no guest register
    written. With `a` the value of `dst` and `b` the immediate or the value of `src`, the branch
    compares `a &&& b` against `cmpImm`.

    Against zero, `TEST a, b` sets the flags of comparing `a &&& b` with `0`: one instruction.
    Any other comparison (`cmpImm ≠ 0`, `jset`, or `dst = r10`) first forms `a &&& b` in the
    scratch register `rax`, then compares `rax`. -/
@[inline] def emitX64FusedAndTest (b : CodeBuf) (is32 isImm : Bool) (cond : JmpCond)
    (dst src : Reg) (aluImm cmpImm : Int32) : CodeBuf :=
  if cmpImm == 0 && cond != .set && dst.toNat < 10 then
    let hDst := hostRegOf dst
    if isImm then
      if is32 then emitTest32ri32 b hDst aluImm.toUInt32 else emitTest64ri32 b hDst aluImm
    else
      let (b, hSrc) := resolveGuestSrc b src rax
      if is32 then emitTest32rr b hDst hSrc else emitTest64rr b hDst hSrc
  else
    let b :=
      if isImm then
        let b := emitLoadGuestReg b rax dst
        if is32 then emitAlu32ri32 b .and rax aluImm else emitAlu64ri32 b .and rax aluImm
      else if src.toNat < 10 then
        let b := emitLoadGuestReg b rax dst
        if is32 then emitAlu32rr b .and rax (hostRegOf src) else emitAlu64rr b .and rax (hostRegOf src)
      else
        let b := emitLoadGuestReg b rax src
        if dst.toNat < 10 then
          if is32 then emitAlu32rr b .and rax (hostRegOf dst) else emitAlu64rr b .and rax (hostRegOf dst)
        else b
    match cond with
    | .set => if is32 then emitTest32ri32 b rax cmpImm.toUInt32 else emitTest64ri32 b rax cmpImm
    | _ =>
      if cmpImm == 0 then (if is32 then emitTest32rr b rax rax else emitTest64rr b rax rax)
      else if is32 then emitAlu32ri32 b .cmp rax cmpImm else emitAlu64ri32 b .cmp rax cmpImm

/-! ## 5. All 19 Native Zen 5 `MacroKind` Emitters -/

/-- Decode 4-bit macro CU cost (`0` encodes `16`, matching `PackedSem.decodeMacroCu`). -/
@[inline] def decodeMacroCuX64 (raw : UInt8) : Nat :=
  if raw == 0 then 16 else raw.toNat

/-- Branchless 2-instruction (`8 B`) macro CU refund (`LEA tmp, [r15 + diff]; CMOVcc r15, tmp`).
    Preserves ALL `RFLAGS`! Assumes `blockMaxCu` pre-deducted `max(ct, ca)` and `RFLAGS` reflects `ccTaken`. -/
@[inline] def emitX64MacroCuRefund (b : CodeBuf) (tmp : X64Reg) (ccTaken : X64Cond)
    (cuTaken cuAlt : UInt8) : CodeBuf :=
  let ct := decodeMacroCuX64 cuTaken
  let ca := decodeMacroCuX64 cuAlt
  if ct == ca then b
  else if ct < ca then
    let b := emitLea64Disp b tmp x64Cu (Int32.ofInt (ca - ct))
    emitCmovcc64rr b ccTaken x64Cu tmp
  else
    let b := emitLea64Disp b tmp x64Cu (Int32.ofInt (ct - ca))
    emitCmovcc64rr b (invertCond ccTaken) x64Cu tmp

/-- Emit any of the 18 non-branching `MacroKind`s natively on Zen 5 (`pubkeyEqBranch` is handled
    at the block level with its branch target fixup).
    Returns `(code, clobbersWin0, clobbersWin1)`. -/
@[inline] def emitX64MacroStraightLine (b : CodeBuf) (kind : MacroKind) (cuTaken cuAlt : UInt8)
    (r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32) : CodeBuf × Bool × Bool :=
  match kind with
  | .rot64Imm =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b := emitLoadGuestReg b hDst r1
      let k := arg0.toNat % 64
      let rorAmt := ((64 - k) % 64).toUInt8
      (if rorAmt == 0 then b else emitRor64ri8 b hDst rorAmt, false, false)
  | .rot32Imm =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      let k := arg0.toNat % 32
      let rorAmt := ((32 - k) % 32).toUInt8
      let b := if hDst == hSrc && rorAmt != 0 then b else emitMov32rr b hDst hSrc
      (if rorAmt == 0 then b else emitRor32ri8 b hDst rorAmt, false, false)
  | .csel64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let cond := jmpCondOfU8 arg0.toUInt8
      let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
      let cmpRhsReg := (arg0 >>> 16).toUInt8
      let cmpImm := Int32.ofUInt32 arg1
      let cc := jmpCondToX64 cond
      let b :=
        if isImmCmp then emitX64Cmp64Imm b cond r1 cmpImm
        else emitX64Cmp64Reg b cond r1 cmpRhsReg
      -- `MOV` and `CMOV` do not modify `RFLAGS`, so compare flags stay intact through value selection + CU refund!
      let b :=
        if r0 == r2 then
          let (b, hFalse) := resolveGuestSrc b r3 rax
          emitCmovcc64rr b (invertCond cc) hDst hFalse
        else if r0 == r3 then
          let (b, hTrue) := resolveGuestSrc b r2 rax
          emitCmovcc64rr b cc hDst hTrue
        else
          let b := emitLoadGuestReg b hDst r3
          let (b, hTrue) := resolveGuestSrc b r2 rax
          emitCmovcc64rr b cc hDst hTrue
      (emitX64MacroCuRefund b rax cc cuTaken cuAlt, false, false)
  | .boolCset64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let cond := jmpCondOfU8 arg0.toUInt8
      let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
      let invert := ((arg0 >>> 16) &&& 1) == 1
      let cmpImm := Int32.ofUInt32 arg1
      let cc := jmpCondToX64 cond
      let setCc := if invert then invertCond cc else cc
      let b :=
        if isImmCmp then emitX64Cmp64Imm b cond r1 cmpImm
        else emitX64Cmp64Reg b cond r1 r2
      -- `SETcc` and `MOVZX8_64` preserve `RFLAGS`, so `emitX64MacroCuRefund` still observes exact `cc`!
      let b := emitSetcc8r b setCc hDst
      let b := emitMovzx8_64 b hDst hDst
      (emitX64MacroCuRefund b rax cc cuTaken cuAlt, false, false)
  | .satSub64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      if r2.toNat < 10 then
        let hRhs := hostRegOf r2
        let b :=
          if r0 == r2 then
            if r1 == r2 then
              let b := emitAlu32rr b .xor hDst hDst
              let ct := decodeMacroCuX64 cuTaken
              let ca := decodeMacroCuX64 cuAlt
              if ct < ca then emitLea64Disp b x64Cu x64Cu (Int32.ofInt (ca - ct)) else b
            else
              let b := emitLoadGuestReg b rax r1
              let b := emitAlu64rr b .sub rax hRhs
              let b := emitMov32ri b hDst 0
              let b := emitCmovcc64rr b .ae hDst rax
              emitX64MacroCuRefund b rax .ae cuTaken cuAlt
          else
            let b := emitAlu32rr b .xor rax rax
            let b := emitLoadGuestReg b hDst r1
            let b := emitAlu64rr b .sub hDst hRhs
            let b := emitCmovcc64rr b .b hDst rax
            emitX64MacroCuRefund b rax .ae cuTaken cuAlt
        (b, false, false)
      else
        let b := emitLoadGuestReg b hDst r1
        let b := emitMov64rm b rax rsp frameOffGuestR10
        let b := emitAlu64rr b .sub hDst rax
        -- `MOV eax, 0` (NOT `XOR eax, eax`!) preserves `CF` from `SUB` for `CMOVB` + CU refund!
        let b := emitMov32ri b rax 0
        let b := emitCmovcc64rr b .b hDst rax
        (emitX64MacroCuRefund b rax .ae cuTaken cuAlt, false, false)
  | .uMin64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b :=
        if r0 == r1 then
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .a hDst hRhs
        else if r0 == r2 then
          let (b, hLhs) := resolveGuestSrc b r1 rax
          let b := emitAlu64rr b .cmp hLhs hDst
          emitCmovcc64rr b .b hDst hLhs
        else
          let b := emitLoadGuestReg b hDst r1
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .a hDst hRhs
      (emitX64MacroCuRefund b rax .b cuTaken cuAlt, false, false)
  | .uMax64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b :=
        if r0 == r1 then
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .b hDst hRhs
        else if r0 == r2 then
          let (b, hLhs) := resolveGuestSrc b r1 rax
          let b := emitAlu64rr b .cmp hLhs hDst
          emitCmovcc64rr b .a hDst hLhs
        else
          let b := emitLoadGuestReg b hDst r1
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .b hDst hRhs
      (emitX64MacroCuRefund b rax .a cuTaken cuAlt, false, false)
  | .zextShift64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      match arg0.toNat with
      | 8  => (emitMovzx8_64 b hDst hSrc, false, false)
      | 16 => (emitMovzx16_64 b hDst hSrc, false, false)
      | 32 => (emitMov32rr b hDst hSrc, false, false)
      | w =>
        let sh := ((64 - w) % 64).toUInt8
        let b := if hDst == hSrc then b else emitMov64rr b hDst hSrc
        let b := if sh == 0 then b else emitShift64imm (emitShift64imm b .shl hDst sh) .shr hDst sh
        (b, false, false)
  | .sextShift64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      match arg0.toNat with
      | 8  => (emitMovsx8_64 b hDst hSrc, false, false)
      | 16 => (emitMovsx16_64 b hDst hSrc, false, false)
      | 32 => (emitMovsxd b hDst hSrc, false, false)
      | w =>
        let sh := ((64 - w) % 64).toUInt8
        let b := if hDst == hSrc then b else emitMov64rr b hDst hSrc
        let b := if sh == 0 then b else emitShift64imm (emitShift64imm b .shl hDst sh) .sar hDst sh
        (b, false, false)
  | .ubfx64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b := emitLoadGuestReg b hDst r1
      let lsb := arg0.toNat % 64
      let width := arg1.toNat
      let b := if lsb == 0 then b else emitShift64imm b .shr hDst lsb.toUInt8
      let b :=
        if width == 8 then emitMovzx8_64 b hDst hDst
        else if width == 16 then emitMovzx16_64 b hDst hDst
        else if width == 32 then emitMov32rr b hDst hDst
        else if width == 0 then emitAlu32rr b .xor hDst hDst
        else if width < 31 then emitAlu64ri32 b .and hDst (Int32.ofInt ((1 <<< width) - 1))
        else if width < 64 then
          let b := emitImm64Compact b rax (((1 : UInt64) <<< width.toUInt64) - 1)
          emitAlu64rr b .and hDst rax
        else b
      (b, false, false)
  | .shiftAdd64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let sh := arg0.toNat
      if h : sh < 4 then
        if r1.toNat < 10 && r2.toNat < 10 then
          -- Pure 1-instruction 3-operand `LEA hDst, [hBase + hIdx*(1<<sh)]` (`4–5 B`)!
          (emitLea64Sib b hDst (hostRegOf r1) (hostRegOf r2) ⟨sh, h⟩ 0, false, false)
        else if r1.toNat ≥ 10 && r2.toNat < 10 then
          let b := emitMov64rm b rax rsp frameOffGuestR10
          (emitLea64Sib b hDst rax (hostRegOf r2) ⟨sh, h⟩ 0, false, false)
        else if r1.toNat < 10 then
          let b := emitMov64rm b rax rsp frameOffGuestR10
          (emitLea64Sib b hDst (hostRegOf r1) rax ⟨sh, h⟩ 0, false, false)
        else
          let b := emitMov64rm b rax rsp frameOffGuestR10
          (emitLea64Sib b hDst rax rax ⟨sh, h⟩ 0, false, false)
      else
        let b := emitLoadGuestReg b rax r2
        let b := emitShift64imm b .shl rax (sh % 64).toUInt8
        if r1.toNat < 10 then
          (emitLea64Sib b hDst (hostRegOf r1) rax ⟨0, by decide⟩ 0, false, false)
        else
          let b := emitMov64rm b hDst rsp frameOffGuestR10
          (emitAlu64rr b .add hDst rax, false, false)
  | .leaImm64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let disp := Int32.ofUInt32 arg0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      -- Pure 1-instruction 3-operand `LEA hDst, [hSrc + disp]` (`4–7 B`)!
      (emitLea64Disp b hDst hSrc disp, false, false)
  | .u128Add =>
    if r0.toNat ≥ 10 || r1.toNat ≥ 10 then (b, false, false)
    else
      let hLoDst := hostRegOf r0
      let hHiDst := hostRegOf r1
      let hasCuDiff := decodeMacroCuX64 cuTaken != decodeMacroCuX64 cuAlt
      if r0 == r3 || r3.toNat ≥ 10 then
        -- Save `hiSrc` into `rax` before `ADD` mutates `loDst`; `LEA`/`CMOV` preserve `CF` for `ADC`!
        let b := emitLoadGuestReg b rax r3
        let (b, hLoSrc) := if r2.toNat < 10 then (b, hostRegOf r2) else (emitMov64rm b rcx rsp frameOffGuestR10, rcx)
        let b := emitAlu64rr b .add hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rcx .ae cuTaken cuAlt
        let b := emitAdc64rr b hHiDst rax
        (b, false, r2.toNat ≥ 10 || hasCuDiff)
      else
        let (b, hLoSrc) := resolveGuestSrc b r2 rax
        let hHiSrc := hostRegOf r3
        let b := emitAlu64rr b .add hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rax .ae cuTaken cuAlt
        let b := emitAdc64rr b hHiDst hHiSrc
        (b, false, false)
  | .u128Sub =>
    if r0.toNat ≥ 10 || r1.toNat ≥ 10 then (b, false, false)
    else
      let hLoDst := hostRegOf r0
      let hHiDst := hostRegOf r1
      let hasCuDiff := decodeMacroCuX64 cuTaken != decodeMacroCuX64 cuAlt
      if r0 == r3 || r3.toNat ≥ 10 then
        let b := emitLoadGuestReg b rax r3
        let (b, hLoSrc) := if r2.toNat < 10 then (b, hostRegOf r2) else (emitMov64rm b rcx rsp frameOffGuestR10, rcx)
        let b := emitAlu64rr b .sub hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rcx .ae cuTaken cuAlt
        let b := emitSbb64rr b hHiDst rax
        (b, false, r2.toNat ≥ 10 || hasCuDiff)
      else
        let (b, hLoSrc) := resolveGuestSrc b r2 rax
        let hHiSrc := hostRegOf r3
        let b := emitAlu64rr b .sub hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rax .ae cuTaken cuAlt
        let b := emitSbb64rr b hHiDst hHiSrc
        (b, false, false)
  | .constUdiv64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let isMod := (arg0 &&& 1) == 1
      let zextImm := ((arg0 >>> 1) &&& 1) == 1
      let d : UInt64 := if zextImm then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
      match chooseUdiv64Magic d with
      | some plan =>
        let b' := if !isMod then emitX64ConstUdiv64Plan b hDst plan
                  else emitX64ConstUmod64Plan b hDst d plan
        let clob0 := match plan with | .one | .pow2 _ => false | _ => true
        (b', clob0, false)
      | none => (b, false, false)
  | .constUdiv32 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let isMod := (arg0 &&& 1) == 1
      let d := arg1
      match chooseUdiv32Magic d with
      | some plan =>
        let b' := if !isMod then emitX64ConstUdiv32Plan b hDst plan
                  else emitX64ConstUmod32Plan b hDst d plan
        let clob0 := match plan with | .one | .pow2 _ => false | _ => true
        (b', clob0, false)
      | none => (b, false, false)
  | .pubkeyEqBranch => (b, false, false)
  | .winLoadPair64 =>
    let wr := winHostReg r0
    let d0 := Int32.ofInt arg0.toNat
    let b := if r1.toNat < 10 then emitMov64rm b (hostRegOf r1) wr d0 else b
    let b := if r2.toNat < 10 then emitMov64rm b (hostRegOf r2) wr (d0 + 8) else b
    (b, false, false)
  | .winStorePair64 =>
    let wr := winHostReg r0
    let d0 := Int32.ofInt arg0.toNat
    let (b, hSrc1) := resolveGuestSrc b r1 rax
    let b := emitMov64mr b wr d0 hSrc1
    let (b, hSrc2) := resolveGuestSrc b r2 rax
    let b := emitMov64mr b wr (d0 + 8) hSrc2
    (b, false, false)

/-- Consume clobber bits where they are produced. The instruction proofs
    use the pair projections, while the hot emitters return just a cursor. -/
@[inline] def reloadWindows (cb : CodeBuf) (c0 c1 spill0 spill1 : Bool) : CodeBuf :=
  let cb := if c0 && spill0 then emitMovqGprFromXmm cb x64Win0 5 else cb
  if c1 && spill1 then emitMovqGprFromXmm cb x64Win1 6 else cb

@[noinline] def emitX64Alu64ImmToBuf (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroTgt divOvfTgt : UInt32)
    (spill0 spill1 : Bool) : CodeBuf :=
  let (cb, c0, c1) := emitX64Alu64Imm ver b op dst imm divZeroTgt divOvfTgt
  reloadWindows cb c0 c1 spill0 spill1

@[noinline] def emitX64Alu64RegToBuf (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (divZeroTgt divOvfTgt : UInt32)
    (spill0 spill1 : Bool) : CodeBuf :=
  let (cb, c0, c1) := emitX64Alu64Reg b op dst src divZeroTgt divOvfTgt
  reloadWindows cb c0 c1 spill0 spill1

@[noinline] def emitX64Alu32ImmToBuf (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroTgt divOvfTgt : UInt32)
    (spill0 spill1 : Bool) : CodeBuf :=
  let (cb, c0, c1) := emitX64Alu32Imm ver b op dst imm divZeroTgt divOvfTgt
  reloadWindows cb c0 c1 spill0 spill1

@[noinline] def emitX64Alu32RegToBuf (ver : Version) (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (divZeroTgt divOvfTgt : UInt32)
    (spill0 spill1 : Bool) : CodeBuf :=
  let (cb, c0, c1) := emitX64Alu32Reg ver b op dst src divZeroTgt divOvfTgt
  reloadWindows cb c0 c1 spill0 spill1

@[noinline] def emitX64MacroStraightLineToBuf (b : CodeBuf) (kind : MacroKind) (cuTaken cuAlt : UInt8)
    (r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (spill0 spill1 : Bool) : CodeBuf :=
  let (cb, c0, c1) := emitX64MacroStraightLine b kind cuTaken cuAlt r0 r1 r2 r3 arg0 arg1
  reloadWindows cb c0 c1 spill0 spill1

/-! ## 6. 1-Branch `WindowGuardPlan` Slice Guard (`0` Clobber of Sibling Window Reg!) -/

/-- Emit a 1-branch `WindowGuardPlan` guard setting `wReg` (`rdx` for slot `0`, `rcx` for slot `1`)
    to the validated host pointer of `[baseReg + minOff, baseReg + minOff + span)`, or jumping
    to `deoptTgt` on any miss/overflow/RO violation.
    Checks flat `input`/`heap`/`stack`/`rodata` inline first; on flat-region miss, if
    `ctx.ext_regions_count > 0` (direct-mapping multi-region tables), delegates once per slice
    to `translateTgt` (`translateLoad`/`translateStore`) and caches the matched host pointer in
    `wReg` so the slice body executes 1-instruction `[rdx/rcx + delta]` loads/stores at full speed!
    Preserves the sibling window register untouched (`g0` never touches `rcx`, `g1` never touches `rdx`)! -/
@[inline] private def emitWinStartHelper (b : CodeBuf) (wReg : X64Reg) (baseReg : Reg) (minOff : Int32) : CodeBuf :=
  if baseReg.toNat < 10 then
    if minOff == 0 then emitMov64rr b wReg (hostRegOf baseReg)
    else emitLea64Disp b wReg (hostRegOf baseReg) minOff
  else
    let b := emitMov64rm b wReg rsp frameOffGuestR10
    if minOff == 0 then b else emitLea64Disp b wReg wReg minOff

@[inline] private def emitFixedRegionCheckHelper (b : CodeBuf) (wReg : X64Reg) (span : UInt32) (spanI32 : Int32)
    (needSpill : Bool) (spillXmm : UInt8) (ptrOff lenOff : Int32) : CodeBuf × Nat × Nat :=
  let b := emitMov64rm b rax rsp frameOffCtx
  let b := emitMov64rm b rax rax lenOff
  let b :=
    if span < 0x80000000 then emitAlu64ri32 b .sub rax spanI32
    else
      let b := emitPush64 b r11
      let b := emitMov32ri b r11 span
      let b := emitAlu64rr b .sub rax r11
      emitPop64 b r11
  let jbPatchOff := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitMov32rr b wReg wReg
  let b := emitAlu64rr b .cmp wReg rax
  let jaPatchOff := b.bytes.size + 2
  let b := emitJccRel32 b .a 0
  let b := emitMov64rm b rax rsp frameOffCtx
  let b := emitMov64rm b rax rax ptrOff
  let b := emitAlu64rr b .add wReg rax
  let b := if needSpill then emitMovqXmmFromGpr b spillXmm wReg else b
  (b, jbPatchOff, jaPatchOff)

@[inline] def patchRel8At (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
  let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
  buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8

@[inline] def patchRel32At (buf : ByteArray) (patchOff tgtOff : Nat) : ByteArray :=
  let delta : Int := (tgtOff : Int) - ((patchOff + 4 : Nat) : Int)
  CodeBuf.patchI32LE buf patchOff (Int32.ofInt delta)

def emitX64WinGuard (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (g : WindowGuardPlan)
    (translateTgt deoptTgt : UInt32) (needSpill : Bool) : CodeBuf :=
  let wReg := winHostReg g.winSlot
  let siblingWinReg := if g.winSlot == 0 then x64Win1 else x64Win0
  let spillXmm := winSpillXmm g.winSlot
  let spanI32 : Int32 := Int32.ofUInt32 g.span
  -- 1. Compute `winStart := baseVal + sext32(g.minOff)` into `wReg`.
  let b := emitWinStartHelper b wReg g.baseReg g.minOff
  -- 2. Extract region tag `rax := winStart >>> 32`.
  let b := emitMov64rr b rax wReg
  let b := emitShift64imm b .shr rax 32
  -- 3. Dispatch on region tag (`4 = input`, `3 = heap`, `2 = stack`, `0/1 = rodata` if `!writable`).
  let inpPtr := if g.writable then ctxOffInputWptr else ctxOffInputPtr
  let inpLen := if g.writable then ctxOffInputWlen else ctxOffInputLen
  let hpPtr  := if g.writable then ctxOffHeapWptr  else ctxOffHeapPtr
  let hpLen  := if g.writable then ctxOffHeapWlen  else ctxOffHeapLen
  let stPtr  := if g.writable then ctxOffStackWptr else ctxOffStackPtr
  let stLen  := if g.writable then ctxOffStackWlen else ctxOffStackLen
  let roTag : Int32 := if ver.lowerRodataVaddr then 0 else 1
  -- Arm 1: `cmp rax, 4` (`input`)
  let b := emitAlu64ri32 b .cmp rax 4
  let skipInpOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let (b, inpJbOff, inpJaOff) := emitFixedRegionCheckHelper b wReg g.span spanI32 needSpill spillXmm inpPtr inpLen
  let doneInpOff := b.bytes.size
  let b := emitJmpRel8 b 0
  let afterInpOff := b.bytes.size
  -- Arm 2: `cmp rax, 3` (`heap`)
  let b := emitAlu64ri32 b .cmp rax 3
  let skipHpOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let (b, hpJbOff, hpJaOff) := emitFixedRegionCheckHelper b wReg g.span spanI32 needSpill spillXmm hpPtr hpLen
  let doneHpOff := b.bytes.size
  let b := emitJmpRel8 b 0
  let afterHpOff := b.bytes.size
  -- Arm 3: `cmp rax, 2` (`stack`)
  let b := emitAlu64ri32 b .cmp rax 2
  let skipStOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let (b, stMissOffs?) :=
    if cfg.enableStackFrameGaps then (emitJmpFixup b deoptTgt, none)
    else
      let (b', jb, ja) := emitFixedRegionCheckHelper b wReg g.span spanI32 needSpill spillXmm stPtr stLen
      (b', some (jb, ja))
  let doneStOff := b.bytes.size
  let b := emitJmpRel8 b 0
  let afterStOff := b.bytes.size
  -- Arm 4: `rodata` (only when `!g.writable`), else jump straight to `tryExt` (`wReg` intact!).
  let (b, roExtPatches, roRecompPatches, doneRoOff?) :=
    if g.writable then
      let jmpExtPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, [jmpExtPatch], ([] : List Nat), none)
    else
      let b := if roTag == 0 then emitTest64rr b rax rax else emitAlu64ri32 b .cmp rax roTag
      let jneExtPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      if ver.lowerRodataVaddr then
        let (b, jb, ja) := emitFixedRegionCheckHelper b wReg g.span spanI32 needSpill spillXmm ctxOffRodataPtr ctxOffRodataLen
        let doneRo := b.bytes.size
        let b := emitJmpRel8 b 0
        (b, [jneExtPatch, jb], [ja], some doneRo)
      else
        let b := emitMov64rm b rax rsp frameOffCtx
        let b := emitMov64rm b rax rax ctxOffRodataVaddr
        let b := emitAlu64rr b .sub wReg rax
        let jb1 := b.bytes.size + 2
        let b := emitJccRel32 b .b 0
        let b := emitMov64rm b rax rsp frameOffCtx
        let b := emitMov64rm b rax rax ctxOffRodataLen
        let b :=
          if g.span < 0x80000000 then emitAlu64ri32 b .sub rax spanI32
          else
            let b := emitPush64 b r11
            let b := emitMov32ri b r11 g.span
            let b := emitAlu64rr b .sub rax r11
            emitPop64 b r11
        let jb2 := b.bytes.size + 2
        let b := emitJccRel32 b .b 0
        let b := emitAlu64rr b .cmp wReg rax
        let ja2 := b.bytes.size + 2
        let b := emitJccRel32 b .a 0
        let b := emitMov64rm b rax rsp frameOffCtx
        let b := emitMov64rm b rax rax ctxOffRodataPtr
        let b := emitAlu64rr b .add wReg rax
        let b := if needSpill then emitMovqXmmFromGpr b spillXmm wReg else b
        let doneRo := b.bytes.size
        let b := emitJmpRel8 b 0
        (b, [jneExtPatch], [jb1, jb2, ja2], some doneRo)
  -- 4. Multi-region `ext_regions` fallback (zero call overhead when `ext_regions_count == 0`):
  --    On `direct_mapping`, caches the matched subregion host pointer into `wReg` once per slice!
  let tryExtRecompOff := b.bytes.size
  let b := emitWinStartHelper b wReg g.baseReg g.minOff
  let tryExtOff := b.bytes.size
  let b := emitMov64rm b rax rsp frameOffCtx
  let b := emitMov64rm b rax rax ctxOffExtRegionsCount
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e deoptTgt
  let b := emitMov64rr b rax wReg
  let b := emitPush64 b siblingWinReg
  let b := emitMov32ri b rcx g.span
  let b := emitCallFixup b translateTgt
  let b := emitPop64 b siblingWinReg
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e deoptTgt
  let b := emitMov64rr b wReg rax
  let b := if needSpill then emitMovqXmmFromGpr b spillXmm wReg else b
  let endOff := b.bytes.size
  b.withBytes fun bytes0 =>
    let bytes := patchRel8At bytes0 skipInpOff afterInpOff
    let bytes := patchRel8At bytes skipHpOff afterHpOff
    let bytes := patchRel8At bytes skipStOff afterStOff
    -- Chain `doneInp -> doneHp -> doneSt -> (doneRo ->) endOff` (`≤ 80 B` per hop!).
    let bytes := patchRel8At bytes doneInpOff doneHpOff
    let bytes := patchRel8At bytes doneHpOff doneStOff
    let bytes := match doneRoOff? with
      | some doneRo =>
        let bytes := patchRel8At bytes doneStOff doneRo
        patchRel8At bytes doneRo endOff
      | none => patchRel8At bytes doneStOff endOff
    -- Patch all local `rel32` branches into `tryExtOff` and `tryExtRecompOff`.
    let bytes := patchRel32At bytes inpJbOff tryExtOff
    let bytes := patchRel32At bytes inpJaOff tryExtRecompOff
    let bytes := patchRel32At bytes hpJbOff tryExtOff
    let bytes := patchRel32At bytes hpJaOff tryExtRecompOff
    let bytes := match stMissOffs? with
      | some (jb, ja) => patchRel32At (patchRel32At bytes jb tryExtOff) ja tryExtRecompOff
      | none => bytes
    let bytes := roExtPatches.foldl (fun acc po => patchRel32At acc po tryExtOff) bytes
    roRecompPatches.foldl (fun acc po => patchRel32At acc po tryExtRecompOff) bytes

/-! ## 6B. Single-Source 5-Entry Indexed Region Table `WinGuard` (`~49 B` Hot Path!) -/

/-- Canonical tag index for `.rodata`: `0` on sBPF v3 (`ver.lowerRodataVaddr = true`,
    `rodata.vaddr = 0x0`), `1` on sBPF v0..v2 (`ver.lowerRodataVaddr = false`,
    `rodata.vaddr = 0x1_0000_0000`). -/
@[inline] def rodataTagOf (ver : Version) : Nat :=
  if ver.lowerRodataVaddr then 0 else 1

/-- Canonical 4 GiB-aligned base virtual address `tag * 2^32` for region tag `tag ∈ {0..4}`. -/
@[inline] def canonicalTagVaddr (tag : Nat) : UInt64 :=
  UInt64.ofNat (tag * 0x100000000)

/-- `ADD r64, [base + disp]` (`REX.W 03 /r`, compact `disp0`/`disp8`/`disp32`). -/
def add64rm (dst base : X64Reg) (disp : Int32) : List ZellicX86.Byte :=
  [rexByte true (dst.val ≥ 8) false (base.val ≥ 8), 0x03#8] ++ encodeMemRM dst.val base disp

/-- `ADD r64, [base + idx * (1 << scaleLog2) + disp]` (`REX.W 03 /r` with SIB, `idx ≠ rsp`). -/
def add64rmSib (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32 := 0) : List ZellicX86.Byte :=
  [rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8), 0x03#8] ++
    encodeSibRM dst.val base idx scaleLog2 disp

@[inline] def emitAdd64rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) false (base.val ≥ 8))).push 0x03
    pushMemRM b0 dst.val base disp

@[inline] def emitAdd64rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := mem64Fast b 0x03 dst base disp
@[csimp] theorem emitAdd64rm_eq_fast : emitAdd64rm = emitAdd64rmFast := by
  funext b dst base disp; cases b
  simp only [emitAdd64rm, emitAdd64rmFast, mem64Fast, mem64Bytes_eq, CodeBuf.withBytes, pushPacked_mem2]
#trjitt_verify_axioms emitAdd64rm_eq_fast

@[inline] def emitAdd64rmSib (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4)
    (disp : Int32 := 0) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8))).push 0x03
    pushSibRM b0 dst.val base idx scaleLog2 disp

/-- Size in bytes of one 5-entry `(adj_base, eff_len)` region table (`5 × 16 B = 80 B`). -/
abbrev x64RegionTableBytes : Nat := 80

/-- Total 16-byte-aligned stack reservation for both `roTbl` and `wrTbl` (`2 × 80 B = 160 B`). -/
abbrev x64RegionTablesTotalBytes : Nat := 160

/-- Emit Zen 5 code populating one 16-byte slot `[tblBase + tblOff + tag * 16]`
    (`adj_base = host_ptr - (tag <<< 32)`, `eff_len = if len ≤ 2^32 then len else 0`)
    from `ctx` in `ctxBase` (neither `ctxBase` nor `tblBase` may be `rax`/`rcx`/`rdx`).
    Clobbers only `rax`, `rcx`, `rdx`, and `RFLAGS`. -/
def emitX64InitRegionSlot (b : CodeBuf) (tblOff : Int32) (tag : Nat)
    (ctxBase : X64Reg) (ptrCtxOff lenCtxOff : Int32)
    (checkRoVaddr : Bool := false) (tblBase : X64Reg := rsp) : CodeBuf :=
  let slotOff : Int32 := tblOff + Int32.ofInt (tag * 16)
  let b := emitMov64rm b rax ctxBase ptrCtxOff
  let b := emitMov64rm b rdx ctxBase lenCtxOff
  -- `rcx := 0x1_0000_0000`; if `rdx > rcx`, clamp `eff_len := 0`
  let b := emitMov64ri b rcx 0x100000000
  let b := emitAlu64rr b .cmp rdx rcx
  let b := emitMov32ri b rcx 0 -- preserve flags from the length comparison
  let b := emitCmovcc64rr b .a rdx rcx
  -- Optional `.rodata` canonical vaddr guard (`ctx.rodata_vaddr == tag * 2^32`):
  -- `movabs rcx, (tag <<< 32); xor rcx, [ctxBase + ctxOffRodataVaddr]; mov ecx, 0; cmovne rdx, rcx`
  let b :=
    if checkRoVaddr then
      let b :=
        if tag == 0 then
          let b := emitMov64rm b rcx ctxBase ctxOffRodataVaddr
          emitTest64rr b rcx rcx
        else
          let b := emitMov64ri b rcx (canonicalTagVaddr tag)
          emitXor64rm b rcx ctxBase ctxOffRodataVaddr
      let b := emitMov32ri b rcx 0
      emitCmovcc64rr b .ne rdx rcx
    else b
  -- `rax := host_ptr - (tag <<< 32)` (no-op when `tag == 0`)
  let b :=
    if tag == 0 then b
    else
      let b := emitMov64ri b rcx (canonicalTagVaddr tag)
      emitAlu64rr b .sub rax rcx
  let b := emitMov64mr b tblBase slotOff rax
  emitMov64mr b tblBase (slotOff + 8) rdx

/-- Emit Zen 5 code populating BOTH 5-entry `(adj_base, eff_len)` tables
    `roTbl` (`[tblBase + roTblOff .. +80)`) and `wrTbl` (`[tblBase + wrTblOff .. +80)`).
    Uses `rodataTagOf ver` (`0` on `v3`, `1` on `v0/v1/v2`), skips `rodata_vaddr` check on `v3`
    (matching `trjitt_host.h` & ARM64), and leaves `wrTbl[roTag].eff_len = 0` (and `stack.eff_len = 0`
    when `cfg.enableStackFrameGaps = true`). Zeroes only the entries no region fills. Clobbers only `rax`, `rcx`, `rdx`, and `RFLAGS`. -/
def emitX64InitRegionTables (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (ctxBase : X64Reg) (roTblOff wrTblOff : Int32) (tblBase : X64Reg := rsp) : CodeBuf :=
  let roTag := rodataTagOf ver
  -- Zero the entries nothing below fills: the low tag without rodata, both low tags of `wrTbl`, a gapped stack.
  let b := emitAlu32rr b .xor rax rax
  let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((1 - roTag : Nat) * 16)) rax
  let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((1 - roTag : Nat) * 16) + 8) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((0 : Nat) * 16)) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((0 : Nat) * 16) + 8) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((1 : Nat) * 16)) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((1 : Nat) * 16) + 8) rax
  let b := if cfg.enableStackFrameGaps then
      let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((2 : Nat) * 16)) rax
      let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((2 : Nat) * 16) + 8) rax
      let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((2 : Nat) * 16)) rax
      emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((2 : Nat) * 16) + 8) rax
    else b
  -- Populate `roTbl`: `rodata` at `rodataTagOf ver`, `stack` (if flat) at 2, `heap` at 3, `input` at 4
  let b := emitX64InitRegionSlot b roTblOff roTag ctxBase ctxOffRodataPtr ctxOffRodataLen
    (checkRoVaddr := !ver.lowerRodataVaddr) (tblBase := tblBase)
  let b := if cfg.enableStackFrameGaps then b
           else emitX64InitRegionSlot b roTblOff 2 ctxBase ctxOffStackPtr ctxOffStackLen (tblBase := tblBase)
  let b := emitX64InitRegionSlot b roTblOff 3 ctxBase ctxOffHeapPtr ctxOffHeapLen (tblBase := tblBase)
  let b := emitX64InitRegionSlot b roTblOff 4 ctxBase ctxOffInputPtr ctxOffInputLen (tblBase := tblBase)
  -- Populate `wrTbl`: `stack` (if flat) at 2, `heap` at 3, `input` at 4 (`.rodata` stays `eff_len = 0`)
  let b := if cfg.enableStackFrameGaps then b
           else emitX64InitRegionSlot b wrTblOff 2 ctxBase ctxOffStackWptr ctxOffStackWlen (tblBase := tblBase)
  let b := emitX64InitRegionSlot b wrTblOff 3 ctxBase ctxOffHeapWptr ctxOffHeapWlen (tblBase := tblBase)
  emitX64InitRegionSlot b wrTblOff 4 ctxBase ctxOffInputWptr ctxOffInputWlen (tblBase := tblBase)

/-- Decompose any `span : UInt32` into 1–3 non-negative `Int32` immediate chunks whose sum equals
    `span.toNat` (`1` chunk for all `span < 2^31`, `2–3` chunks for `2^31 ≤ span < 2^32`). -/
def x64SpanSubChunks (span : UInt32) : List Int32 :=
  if span < 0x80000000 then [Int32.ofUInt32 span]
  else
    let rem := span - 0x80000000
    if rem == 0 then [0x40000000, 0x40000000]
    else [0x40000000, 0x40000000, Int32.ofUInt32 rem]

/-- Emit Zen 5 `winStart := baseVal + sext32(minOff)` into `wReg` (`3–7 B`). -/
def emitX64WinStart (b : CodeBuf) (wReg : X64Reg) (baseReg : Sbpf.Reg) (minOff : Int32) : CodeBuf :=
  if baseReg.toNat < 10 then
    if minOff == 0 then emitMov64rr b wReg (hostRegOf baseReg)
    else emitLea64Disp b wReg (hostRegOf baseReg) minOff
  else
    let b1 := emitMov64rm b wReg rsp frameOffGuestR10
    if minOff == 0 then b1 else emitLea64Disp b1 wReg wReg minOff

/-- Emit `sub rax, c; jb missTarget` for each non-negative `Int32` chunk in `chunks`. -/
def emitX64SubSpanChunks (b : CodeBuf) (chunks : List Int32) (missTarget : UInt32) : CodeBuf :=
  match chunks with
  | [] => b
  | c :: cs =>
    let b1 := emitAlu64ri32 b .sub rax c
    let b2 := emitJccFixup b1 .b missTarget
    emitX64SubSpanChunks b2 cs missTarget

/-- Emit `add rax, c` for each non-negative `Int32` chunk in `chunks` (`0` branches). -/
def emitX64AddSpanChunks (b : CodeBuf) (chunks : List Int32) : CodeBuf :=
  match chunks with
  | [] => b
  | c :: cs => emitX64AddSpanChunks (emitAlu64ri32 b .add rax c) cs

/-- **Production Single-Source Zen 5 x86-64 Indexed `WinGuard` (`~49 B` hot path, down from `295 B`!):**
    Uses ONLY `rax` + `wReg` (`rdx` or `rcx`) so sibling window and all 10 guest GPRs are
    100% untouched! On MISS, branches to `missTarget` with `wReg = winStart` already computed.
    Supports both leaf mode (`[rsp + rax + tblOff]`) and internal-call mode (`entry_rsp = [rsp + 48]`),
    arbitrary `span : UInt32`, and optional XMM spill. The indexed guard theorem
    covers the common prefix. Its optional stack spill is a separate suffix. -/
def emitX64IndexedWinGuard (b : CodeBuf) (g : WindowGuardPlan) (tblAdjOff : Int32)
    (missTarget : UInt32) (hasInternalCalls needSpill : Bool) : CodeBuf :=
  let wReg := winHostReg g.winSlot
  let spillXmm := winSpillXmm g.winSlot
  let tblLenOff : Int32 := tblAdjOff + 8
  -- 1. `wReg := baseVal + sext32(minOff)`
  let b1 := emitX64WinStart b wReg g.baseReg g.minOff
  -- 2. `mov rax, wReg; shr rax, 32; cmp eax, 4; ja missTarget`
  let b2 := emitMov64rr b1 rax wReg
  let b3 := emitShift64imm b2 .shr rax 32
  let b4 := emitAlu32ri32 b3 .cmp rax 4
  let b5 := emitJccFixup b4 .a missTarget
  -- 3. `shl eax, 4; mov rax, [tblBase + rax + tblLenOff]`
  let b6 := emitShift32imm b5 .shl rax 4
  let b7 :=
    if hasInternalCalls then
      let b6a := emitAdd64rm b6 rax rsp frameOffEntryRsp
      emitMov64rm b6a rax rax tblLenOff
    else
      emitMov64rmSib b6 rax rsp rax ⟨0, by decide⟩ tblLenOff
  -- 4. `sub rax, span; jb missTarget` (1 pair for all `span < 2^31`, 2–3 pairs for `span ≥ 2^31`)
  let b8 := emitX64SubSpanChunks b7 (x64SpanSubChunks g.span) missTarget
  -- 5. `cmp wReg_32, eax; ja missTarget` (`2 B` compare! `off32 ≤ eff_len - span`, `wReg` intact!)
  let b9 := emitAlu32rr b8 .cmp wReg rax
  let b10 := emitJccFixup b9 .a missTarget
  -- 6. `mov rax, wReg; shr rax, 32; shl eax, 4; add wReg, [tblBase + rax + tblAdjOff]` (+ optional spill)
  let b11 := emitMov64rr b10 rax wReg
  let b12 := emitShift64imm b11 .shr rax 32
  let b13 := emitShift32imm b12 .shl rax 4
  let b14 :=
    if hasInternalCalls then
      let b13a := emitAdd64rm b13 rax rsp frameOffEntryRsp
      emitAdd64rm b13a wReg rax tblAdjOff
    else
      emitAdd64rmSib b13 wReg rsp rax ⟨0, by decide⟩ tblAdjOff
  if needSpill then emitMovqXmmFromGpr b14 spillXmm wReg else b14

/-- CMP r64, [base + disp] -/
def cmp64rm (dst base : X64Reg) (disp : Int32) : List ZellicX86.Byte :=
  [rexByte true (dst.val ≥ 8) false (base.val ≥ 8), 0x3B#8] ++ encodeMemRM dst.val base disp

@[inline] def emitCmp64rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) false (base.val ≥ 8))).push 0x3B
    pushMemRM b0 dst.val base disp

@[inline] def emitCmp64rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := mem64Fast b 0x3B dst base disp
@[csimp] theorem emitCmp64rm_eq_fast : emitCmp64rm = emitCmp64rmFast := by
  funext b dst base disp; cases b
  simp only [emitCmp64rm, emitCmp64rmFast, mem64Fast, mem64Bytes_eq, CodeBuf.withBytes, pushPacked_mem2]
#trjitt_verify_axioms emitCmp64rm_eq_fast

/-- `SUB r64, [base + disp]` -/
def sub64rm (dst base : X64Reg) (disp : Int32) : List ZellicX86.Byte :=
  [rexByte true (dst.val ≥ 8) false (base.val ≥ 8), 0x2B#8] ++ encodeMemRM dst.val base disp

@[inline] def emitSub64rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) false (base.val ≥ 8))).push 0x2B
    pushMemRM b0 dst.val base disp

@[inline] def emitSub64rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := mem64Fast b 0x2B dst base disp
@[csimp] theorem emitSub64rm_eq_fast : emitSub64rm = emitSub64rmFast := by
  funext b dst base disp; cases b
  simp only [emitSub64rm, emitSub64rmFast, mem64Fast, mem64Bytes_eq, CodeBuf.withBytes, pushPacked_mem2]
#trjitt_verify_axioms emitSub64rm_eq_fast

/-- The guess table: behind the context, one packed `2 × u16` `(row0, row1)` `ext_regions` index pair
    (`u32`) for each of `512` pages of `2 ^ 13` guest bytes; pages that many apart share a word.
    Low 16 bits (`+0x118`) hold MRU `row0`, high 16 bits (`+0x11A`) hold 2nd-MRU `row1`.
    The host fills it with the entries it lays out, and a lookup that had to search shifts the
    old `row0` into `row1` and writes what it found. Any 32-bit value is only a guess. -/
abbrev ctxOffRegionGuess : Int32 := 0x118
abbrev ctxOffRegionGuessHi : Int32 := 0x11A
/-- `(vaddr >> guessShift) & guessMask` is the byte offset of the word of `vaddr`. -/
abbrev guessShift : UInt8 := 11
abbrev guessMask : Int32 := 0x7FC

/-- `dst := &guess[page of src] - 0x118`, with the context in `ctx`. -/
def emitGuessSlot (b : CodeBuf) (dst src ctx : X64Reg) : CodeBuf :=
  let b := emitMov64rr b dst src
  let b := emitShift64imm b .shr dst guessShift
  let b := emitAlu32ri32 b .and dst guessMask
  emitAlu64rr b .add dst ctx

/-- Fast path in front of a lookup helper (`emitX64TranslateHelper _ _ writable` or
    `emitX64ResolveWindowExtHelper writable`): resolves an access that lies inside one
    `ext_regions` entry and falls through into the helper for everything else.
    - Entry as for the helper: `rax = vaddr`, `rcx = width`, `ctx` at `[rsp + ctxOff]`.
    - Both packed 16-bit entries `(row0, row1)` the guess table names for the page are tried
      first (promoting `row1` via a 16-bit rotate on a `row1` hit), then the same binary search
      the helper runs (shifting `old_row0` into `row1` when `idx < 65536`). An entry is taken
      only when `[vaddr, vaddr + width)` lies inside it, and any entry that holds the access
      gives the same pointer. A hit returns `rax = host_ptr + (vaddr - vm_addr)`.
    - A store additionally needs `(flags & 3) == 1`, the helper's own test for a direct store.
      Read-only and pending copy-on-write entries reach the helper, which faults or calls the host.
    - An empty table, an address below the first entry (every flat region), an address between
      or past the entries, and a range that leaves its entry all reach the helper with `rax`,
      `rcx` and the stack as at entry.
    - Preserves every register except `rax` and `RFLAGS`. -/
def emitX64ExtFast (writable : Bool) (b : CodeBuf) (ctxOff : Int32) : CodeBuf :=
  let b := emitPush64 b r11
  let b := emitPush64 b r10
  -- Way 0: primary 16-bit MRU guess `row0` at `+0x118`.
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitGuessSlot b r10 rax r11
  let b := emitMovzx16rm b r10 r10 ctxOffRegionGuess         -- `r10 := row0`
  let b := emitCmp64rm b r10 r11 ctxOffExtRegionsCount
  let miss1 := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitShift64imm b .shl r10 5
  let b := emitAdd64rm b r10 r11 ctxOffExtRegionsPtr         -- `r10 := &ext_regions[row0]`
  let b := emitMov64rr b r11 rax
  let b := emitSub64rm b r11 r10 0                           -- `r11 := vaddr - vm_addr`
  let miss2 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitAlu64rr b .add r11 rcx                        -- one past the access
  let miss3 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitCmp64rm b r11 r10 8                           -- `len`
  let miss4 := b.bytes.size
  let b := emitJccRel8 b .a 0
  let (b, miss5?) :=
    if writable then
      let b := emitMov32rm b r11 r10 24                      -- `flags`
      let b := emitAlu32ri32 b .and r11 3
      let b := emitAlu32ri32 b .cmp r11 1
      let miss5 := b.bytes.size
      (emitJccRel8 b .ne 0, some miss5)
    else (b, none)
  let b := emitSub64rm b rax r10 0
  let b := emitAdd64rm b rax r10 16
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  -- Way 1: secondary 16-bit guess `row1` at `+0x11A`, promoting `(row1, row0)` on hit.
  let way1Off := b.bytes.size
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitGuessSlot b r10 rax r11
  let b := emitMovzx16rm b r10 r10 ctxOffRegionGuessHi       -- `r10 := row1`
  let b := emitCmp64rm b r10 r11 ctxOffExtRegionsCount
  let w1miss1 := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitShift64imm b .shl r10 5
  let b := emitAdd64rm b r10 r11 ctxOffExtRegionsPtr         -- `r10 := &ext_regions[row1]`
  let b := emitMov64rr b r11 rax
  let b := emitSub64rm b r11 r10 0                           -- `r11 := vaddr - vm_addr`
  let w1miss2 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitAlu64rr b .add r11 rcx                        -- one past the access
  let w1miss3 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitCmp64rm b r11 r10 8                           -- `len`
  let w1miss4 := b.bytes.size
  let b := emitJccRel8 b .a 0
  let (b, w1miss5?) :=
    if writable then
      let b := emitMov32rm b r11 r10 24                      -- `flags`
      let b := emitAlu32ri32 b .and r11 3
      let b := emitAlu32ri32 b .cmp r11 1
      let w1miss5 := b.bytes.size
      (emitJccRel8 b .ne 0, some w1miss5)
    else (b, none)
  let b := emitMov64rr b r11 rax
  let b := emitSub64rm b rax r10 0
  let b := emitAdd64rm b rax r10 16
  let b := emitShift64imm b .shr r11 guessShift
  let b := emitAlu32ri32 b .and r11 guessMask
  let b := emitAdd64rm b r11 rsp (ctxOff + 16)
  let b := emitMov32rm b r10 r11 ctxOffRegionGuess
  let b := emitRor32ri8 b r10 16
  let b := emitMov32mr b r11 ctxOffRegionGuess r10
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  -- Neither guess serves the access: run the sorted table binary search.
  let slowOff := b.bytes.size
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsCount
  let b := emitTest64rr b r11 r11
  let none1 := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsPtr         -- `r11 := ptr`
  let b := emitTest64rr b r11 r11
  let none2 := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitCmp64rm b rax r11 0                           -- below `ext_regions[0]`: not ext
  let none3 := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitMov64rm b r12 rsp (ctxOff + 40)
  let b := emitMov64rm b r12 r12 ctxOffExtRegionsCount       -- `r12 := hi = count`
  -- Binary search (`lo = r13`, `hi = r12`), as in the helper.
  let b := emitAlu32rr b .xor r13 r13
  let loopOff := b.bytes.size
  let b := emitAlu64rr b .cmp r13 r12
  let doneJcc := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitMov64rr b r14 r12
  let b := emitAlu64rr b .sub r14 r13
  let b := emitShift64imm b .shr r14 1
  let b := emitAlu64rr b .add r14 r13                        -- `r14 := mid`
  let b := emitMov64rr b r10 r14
  let b := emitShift64imm b .shl r10 5
  let b := emitAlu64rr b .add r10 r11
  let b := emitMov64rm b r10 r10 0                           -- `entry[mid].vm_addr`
  let b := emitAlu64rr b .cmp rax r10
  let b := emitCmovcc64rr b .b r12 r14                       -- `vaddr < vm_addr => hi := mid`
  let b := emitLea64Disp b r14 r14 1
  let b := emitCmovcc64rr b .ae r13 r14                      -- `vaddr >= vm_addr => lo := mid + 1`
  let backJmp := b.bytes.size
  let b := emitJmpRel8 b 0
  let doneOff := b.bytes.size
  -- Candidate `idx = lo - 1`. `lo > 0` on a sorted table, since `vaddr >= ext_regions[0].vm_addr`.
  let b := emitTest64rr b r13 r13
  let out0 := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitAlu64ri32 b .sub r13 1
  let b := emitMov64rr b r12 r13                             -- `r12 := idx`
  let b := emitShift64imm b .shl r13 5
  let b := emitAlu64rr b .add r13 r11                        -- `r13 := &ext_regions[idx]`
  let b := emitMov64rr b r10 rax
  let b := emitMov64rm b r14 r13 0
  let b := emitAlu64rr b .sub r10 r14                        -- `r10 := off`
  let out1 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitMov64rm b r14 r13 8
  let b := emitAlu64rr b .sub r14 rcx
  let out2 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitAlu64rr b .cmp r10 r14
  let out3 := b.bytes.size
  let b := emitJccRel8 b .a 0
  let b := emitAlu64ri32 b .cmp r12 0x10000
  let skipRem := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitMov64rm b r11 rsp (ctxOff + 40)
  let b := emitGuessSlot b r14 rax r11
  let b := emitMov32rm b r11 r14 ctxOffRegionGuess
  let b := emitShift32imm b .shl r11 16
  let b := emitAlu32rr b .or r11 r12
  let b := emitMov32mr b r14 ctxOffRegionGuess r11           -- shift `(old_row0 << 16) | idx`
  let afterRem := b.bytes.size
  -- Hit: `r13 = &ext_regions[idx]`, `r10 = off`.
  let (b, deny?) :=
    if writable then
      let b := emitMov32rm b r14 r13 24                      -- `flags`
      let b := emitAlu32ri32 b .and r14 3
      let b := emitAlu32ri32 b .cmp r14 1
      let deny := b.bytes.size
      (emitJccRel8 b .ne 0, some deny)
    else (b, none)
  let b := emitMov64rm b rax r13 16
  let b := emitAlu64rr b .add rax r10
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  -- Not resolved here: restore and continue in the helper.
  let out5Off := b.bytes.size
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let out2Off := b.bytes.size
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  b.withBytes fun bytes0 =>
    let bytes := patchRel8At bytes0 miss1 way1Off
    let bytes := patchRel8At bytes miss2 way1Off
    let bytes := patchRel8At bytes miss3 way1Off
    let bytes := patchRel8At bytes miss4 way1Off
    let bytes := match miss5? with
      | some miss5 => patchRel8At bytes miss5 way1Off
      | none => bytes
    let bytes := patchRel8At bytes w1miss1 slowOff
    let bytes := patchRel8At bytes w1miss2 slowOff
    let bytes := patchRel8At bytes w1miss3 slowOff
    let bytes := patchRel8At bytes w1miss4 slowOff
    let bytes := match w1miss5? with
      | some w1miss5 => patchRel8At bytes w1miss5 slowOff
      | none => bytes
    let bytes := patchRel32At bytes none1 out2Off
    let bytes := patchRel32At bytes none2 out2Off
    let bytes := patchRel32At bytes none3 out2Off
    let bytes := patchRel8At bytes doneJcc doneOff
    let bytes := patchRel8At bytes backJmp loopOff
    let bytes := patchRel32At bytes out0 out5Off
    let bytes := patchRel8At bytes out1 out5Off
    let bytes := patchRel8At bytes out2 out5Off
    let bytes := patchRel8At bytes out3 out5Off
    let bytes := patchRel8At bytes skipRem afterRem
    match deny? with
    | some deny => patchRel8At bytes deny out5Off
    | none => bytes

/-- What a shared check does with an address outside the flat regions, before it asks a helper: try both
    packed 16-bit `(row0, row1)` `ext_regions` entries the guess table names (promoting `row1` on hit).
    The address is in `w`, the caller's `o` on top of the stack, a return address under it. If either
    entry holds `span` bytes there (and may be stored to when `write`), this returns the host address
    in `w` and `ZF` tells whether it is 0. Else it falls through with `w` and the stack as at entry.
    Clobbers `rax` and, on the fall-through, `o`. `w` and `o` are `rdx` and `rcx` in either order: the
    jumps, to way 1 and to the end, count on their short encodings. -/
def emitGuessTry (b : CodeBuf) (write : Bool) (span : UInt32) (w o : X64Reg) : CodeBuf :=
  if span == 1 then
    -- Way 0 (`span == 1`: in-place `sub w, [rax]`, `cmp w, [rax+8]; jae`, 3B restore on miss)
    let b := emitMov64rm b o rsp (frameOffCtx + 16)
    let b := emitGuessSlot b rax w o
    let b := emitMovzx16rm b rax rax ctxOffRegionGuess
    let b := emitCmp64rm b rax o ctxOffExtRegionsCount
    let b := emitJccRel8 b .ae (if write then 42 else 31)
    let b := emitShift64imm b .shl rax 5
    let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
    let b := emitSub64rm b w rax 0
    let b := emitJccRel8 b .b (if write then 23 else 12)
    let b := emitCmp64rm b w rax 8
    let b := emitJccRel8 b .ae (if write then 17 else 6)
    let b :=
      if write then
        let b := emitMov32rm b o rax 24
        let b := emitAlu32ri32 b .and o 3
        emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 6
      else b
    let b := emitAdd64rm b w rax 16
    let b := emitRet (emitPop64 b o)
    let b := emitAdd64rm b w rax 0
    -- Way 1 (`span == 1`, promoting `(row1, row0)` on hit)
    let b := emitMov64rm b o rsp (frameOffCtx + 16)
    let b := emitGuessSlot b rax w o
    let b := emitMovzx16rm b rax rax ctxOffRegionGuessHi
    let b := emitCmp64rm b rax o ctxOffExtRegionsCount
    let b := emitJccRel8 b .ae (if write then 81 else 70)
    let b := emitShift64imm b .shl rax 5
    let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
    let b := emitSub64rm b w rax 0
    let b := emitJccRel8 b .b (if write then 62 else 51)
    let b := emitCmp64rm b w rax 8
    let b := emitJccRel8 b .ae (if write then 56 else 45)
    let b :=
      if write then
        let b := emitMov32rm b o rax 24
        let b := emitAlu32ri32 b .and o 3
        emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 45
      else b
    let b := emitMov64rr b o w
    let b := emitAdd64rm b o rax 0
    let b := emitAdd64rm b w rax 16
    let b := emitShift64imm b .shr o guessShift
    let b := emitAlu32ri32 b .and o guessMask
    let b := emitAdd64rm b o rsp (frameOffCtx + 16)
    let b := emitMov32rm b rax o ctxOffRegionGuess
    let b := emitRor32ri8 b rax 16
    let b := emitMov32mr b o ctxOffRegionGuess rax
    let b := emitTest64rr b w w
    let b := emitRet (emitPop64 b o)
    emitAdd64rm b w rax 0
  else if span < 128 then
    let sp := Int32.ofUInt32 span
    -- Way 0 (`1 < span < 128`: parallel `sub w, [rax]` & `mov o, [rax+8]; sub o, span`, macro-fused `cmp w, o; ja`)
    let b := emitMov64rm b o rsp (frameOffCtx + 16)
    let b := emitGuessSlot b rax w o
    let b := emitMovzx16rm b rax rax ctxOffRegionGuess
    let b := emitCmp64rm b rax o ctxOffExtRegionsCount
    let b := emitJccRel8 b .ae (if write then 51 else 40)
    let b := emitShift64imm b .shl rax 5
    let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
    let b := emitSub64rm b w rax 0
    let b := emitJccRel8 b .b (if write then 32 else 21)
    let b := emitMov64rm b o rax 8
    let b := emitAlu64ri32 b .sub o sp
    let b := emitJccRel8 b .b (if write then 22 else 11)
    let b := emitAlu64rr b .cmp w o
    let b := emitJccRel8 b .a (if write then 17 else 6)
    let b :=
      if write then
        let b := emitMov32rm b o rax 24
        let b := emitAlu32ri32 b .and o 3
        emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 6
      else b
    let b := emitAdd64rm b w rax 16
    let b := emitRet (emitPop64 b o)
    let b := emitAdd64rm b w rax 0
    -- Way 1 (`1 < span < 128`, promoting `(row1, row0)` on hit)
    let b := emitMov64rm b o rsp (frameOffCtx + 16)
    let b := emitGuessSlot b rax w o
    let b := emitMovzx16rm b rax rax ctxOffRegionGuessHi
    let b := emitCmp64rm b rax o ctxOffExtRegionsCount
    let b := emitJccRel8 b .ae (if write then 90 else 79)
    let b := emitShift64imm b .shl rax 5
    let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
    let b := emitSub64rm b w rax 0
    let b := emitJccRel8 b .b (if write then 71 else 60)
    let b := emitMov64rm b o rax 8
    let b := emitAlu64ri32 b .sub o sp
    let b := emitJccRel8 b .b (if write then 61 else 50)
    let b := emitAlu64rr b .cmp w o
    let b := emitJccRel8 b .a (if write then 56 else 45)
    let b :=
      if write then
        let b := emitMov32rm b o rax 24
        let b := emitAlu32ri32 b .and o 3
        emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 45
      else b
    let b := emitMov64rr b o w
    let b := emitAdd64rm b o rax 0
    let b := emitAdd64rm b w rax 16
    let b := emitShift64imm b .shr o guessShift
    let b := emitAlu32ri32 b .and o guessMask
    let b := emitAdd64rm b o rsp (frameOffCtx + 16)
    let b := emitMov32rm b rax o ctxOffRegionGuess
    let b := emitRor32ri8 b rax 16
    let b := emitMov32mr b o ctxOffRegionGuess rax
    let b := emitTest64rr b w w
    let b := emitRet (emitPop64 b o)
    emitAdd64rm b w rax 0
  else
      -- Way 0 (`row0` at `+0x118`)
      let b := emitMov64rm b o rsp (frameOffCtx + 16)
      let b := emitGuessSlot b rax w o
      let b := emitMovzx16rm b rax rax ctxOffRegionGuess
      let b := emitCmp64rm b rax o ctxOffExtRegionsCount
      let b := emitJccRel8 b .ae (if write then 55 else 44)
      let b := emitShift64imm b .shl rax 5
      let b := emitAdd64rm b rax o ctxOffExtRegionsPtr         -- `rax := &ext_regions[row0]`
      let b := emitCmp64rm b w rax 0
      let b := emitJccRel8 b .b (if write then 39 else 28)
      let b := emitMov32ri b o span
      let b := emitAlu64rr b .add o w                        -- one past the access
      let b := emitJccRel8 b .b (if write then 29 else 18)
      let b := emitSub64rm b o rax 0
      let b := emitCmp64rm b o rax 8
      let b := emitJccRel8 b .a (if write then 20 else 9)
      let b :=
        if write then
          let b := emitMov32rm b o rax 24
          let b := emitAlu32ri32 b .and o 3
          emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 9
        else b
      let b := emitSub64rm b w rax 0
      let b := emitAdd64rm b w rax 16
      let b := emitRet (emitPop64 b o)
      -- Way 1 (`row1` at `+0x11A`, promoting `(row1, row0)` via 16-bit rotate on hit)
      let b := emitMov64rm b o rsp (frameOffCtx + 16)
      let b := emitGuessSlot b rax w o
      let b := emitMovzx16rm b rax rax ctxOffRegionGuessHi
      let b := emitCmp64rm b rax o ctxOffExtRegionsCount
      let b := emitJccRel8 b .ae (if write then 91 else 80)
      let b := emitShift64imm b .shl rax 5
      let b := emitAdd64rm b rax o ctxOffExtRegionsPtr         -- `rax := &ext_regions[row1]`
      let b := emitCmp64rm b w rax 0
      let b := emitJccRel8 b .b (if write then 75 else 64)
      let b := emitMov32ri b o span
      let b := emitAlu64rr b .add o w                        -- one past the access
      let b := emitJccRel8 b .b (if write then 65 else 54)
      let b := emitSub64rm b o rax 0
      let b := emitCmp64rm b o rax 8
      let b := emitJccRel8 b .a (if write then 56 else 45)
      let b :=
        if write then
          let b := emitMov32rm b o rax 24
          let b := emitAlu32ri32 b .and o 3
          emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 45
        else b
      let b := emitMov64rr b o w
      let b := emitSub64rm b w rax 0
      let b := emitAdd64rm b w rax 16
      let b := emitShift64imm b .shr o guessShift
      let b := emitAlu32ri32 b .and o guessMask
      let b := emitAdd64rm b o rsp (frameOffCtx + 16)
      let b := emitMov32rm b rax o ctxOffRegionGuess
      let b := emitRor32ri8 b rax 16
      let b := emitMov32mr b o ctxOffRegionGuess rax
      let b := emitTest64rr b w w
      emitRet (emitPop64 b o)
/-! ## 7. Shared Out-Of-Line Slow-Path Memory Translation Helpers (Zero Inline Bloat!) -/

/-- Emit the shared out-of-line memory translation subroutine (called via `CALL rel32`).
    - Entry: `rax = vaddr`, `rcx = widthBytes` (or window `span`); caller pushed 1 saved qword
      immediately before `CALL`, so at entry `rsp ≡ 0 mod 16`, `[rsp + 0]` is return IP,
      `[rsp + 24]` is `ctx`, and `[rsp + 64]` is `entry_rsp`
      (after `PUSH r11`, `ctx` sits at `[rsp + frameOffCtx + 24] = [rsp + 32]`).
    - Extended regions (`ext_regions`, sorted ascending by `vm_addr`, 32 B/entry) use a branchless
      `CMOV` `O(log R)` binary search!
    - When `writable = true` and the matched `ext_region` has `(flags & 3) == 2` (`EXT_REGION_COW`),
      invokes `ctx.syscall_trampoline(ctx)` with `fault_kind = FAULT_STORE_AV (2)`,
      `fault_vaddr = vaddr`, `fault_len = width`, refreshes `[entry_rsp + frameOffRoWinTbl/WrWinTbl]`
      via `refreshWinTablesTgt?`, and retries translation from the upgraded regions!
    - Exit: `rax = hostPtr` on success, or `rax = 0` on access violation.
    - Preserves ALL guest regs `rbx, rdi, rsi, r8..r14`, `rbp`, `r15` (synced with `ctx.cu` across COW),
      AND `rdx`! Clobbers only `rax`, `rcx`, and `RFLAGS`. -/
def emitX64TranslateHelper (ver : Version) (cfg : AgaveConfig) (writable : Bool) (b : CodeBuf)
    (refreshWinTablesTgt? : Option UInt32 := none) : CodeBuf :=
  let retryTopOff := b.bytes.size
  let helperCtxOff : Int32 := frameOffCtx + 24
  let b := emitPush64 b r11
  -- 64-bit wrap guard: if `width != 0` and `vaddr + (width - 1)` overflows 64 bits -> AV (`rax = 0`)!
  let b := emitTest64rr b rcx rcx
  let wrapSkipOff := b.bytes.size
  let b := emitJccRel8 b .e 0
  let b := emitLea64Disp b r11 rcx (-1)
  let b := emitAlu64rr b .add r11 rax
  let wrapOkOff := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitPop64 b r11
  let b := emitAlu32rr b .xor rax rax
  let b := emitRet b
  let wrapDoneOff := b.bytes.size
  let b :=
    let d1 : Int := (wrapDoneOff : Int) - ((wrapSkipOff + 2 : Nat) : Int)
    let d2 : Int := (wrapDoneOff : Int) - ((wrapOkOff + 2 : Nat) : Int)
    b.withBytes fun bytes0 =>
      let bs := bytes0.set! (wrapSkipOff + 1) (Int8.ofInt d1).toUInt8
      bs.set! (wrapOkOff + 1) (Int8.ofInt d2).toUInt8
  let b := emitMov64rm b r11 rsp helperCtxOff
  let emitRegionTry (b : CodeBuf) (tag : Int32) (ptrOff lenOff : Int32) (checkStackGap : Bool) : CodeBuf :=
    let b := emitPush64 b rax
    let b := emitShift64imm b .shr rax 32
    let b := if tag == 0 then emitTest64rr b rax rax else emitAlu64ri32 b .cmp rax tag
    let b := emitPop64 b rax
    let skipOff := b.bytes.size
    let b := emitJccRel8 b .ne 0
    let b := emitPush64 b rax
    let b := emitMov32rr b rax rax
    let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
    let b := emitMov64rm b r11 r11 lenOff
    let b := emitAlu64rr b .sub r11 rcx
    let miss1Off := b.bytes.size
    let b := emitJccRel8 b .b 0
    let b := emitAlu64rr b .cmp rax r11
    let miss2Off := b.bytes.size
    let b := emitJccRel8 b .a 0
    -- Optional stack-frame gap check (`enableStackFrameGaps`): odd frame index `(off / frameSize) % 2 == 1` faults!
    let (b, gapMissOff?) :=
      if checkStackGap && cfg.stackFrameSize > 0 then
        let b := emitPush64 b rax
        let sh := Nat.log2 cfg.stackFrameSize
        let b := emitShift64imm b .shr rax sh.toUInt8
        let b := emitTest64ri32 b rax 1
        let b := emitPop64 b rax
        let goff := b.bytes.size
        let b := emitJccRel8 b .ne 0
        (b, some goff)
      else (b, none)
    let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
    let b := emitMov64rm b r11 r11 ptrOff
    let b := emitAlu64rr b .add rax r11
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitPop64 b r11
    let b := emitRet b
    let missLandOff := b.bytes.size
    let b := emitPop64 b rax
    let b := emitMov64rm b r11 rsp helperCtxOff
    let afterOff := b.bytes.size
    let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
      let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
      buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
    b.withBytes fun bytes0 =>
      let bytes := patchRel8 bytes0 skipOff afterOff
      let bytes := patchRel8 bytes miss1Off missLandOff
      let bytes := patchRel8 bytes miss2Off missLandOff
      match gapMissOff? with
      | some goff => patchRel8 bytes goff missLandOff
      | none => bytes
  let inpPtr := if writable then ctxOffInputWptr else ctxOffInputPtr
  let inpLen := if writable then ctxOffInputWlen else ctxOffInputLen
  let hpPtr  := if writable then ctxOffHeapWptr  else ctxOffHeapPtr
  let hpLen  := if writable then ctxOffHeapWlen  else ctxOffHeapLen
  let stPtr  := if writable then ctxOffStackWptr else ctxOffStackPtr
  let stLen  := if writable then ctxOffStackWlen else ctxOffStackLen
  let b := emitRegionTry b 2 stPtr stLen cfg.enableStackFrameGaps
  let b := emitRegionTry b 4 inpPtr inpLen false
  let b := emitRegionTry b 3 hpPtr hpLen false
  let b :=
    if writable then b
    else if ver.lowerRodataVaddr then
      emitRegionTry b 0 ctxOffRodataPtr ctxOffRodataLen false
    else
      -- v0..v2 rodata at arbitrary `ctx.rodata_vaddr` (`+0xA8`):
      let b := emitPush64 b rax
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataVaddr
      let b := emitAlu64rr b .sub rax r11
      let miss1Off := b.bytes.size
      let b := emitJccRel8 b .b 0
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataLen
      let b := emitAlu64rr b .sub r11 rcx
      let miss2Off := b.bytes.size
      let b := emitJccRel8 b .b 0
      let b := emitAlu64rr b .cmp rax r11
      let miss3Off := b.bytes.size
      let b := emitJccRel8 b .a 0
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataPtr
      let b := emitAlu64rr b .add rax r11
      let b := emitAlu64ri32 b .add rsp 8
      let b := emitPop64 b r11
      let b := emitRet b
      let missLandOff := b.bytes.size
      let b := emitPop64 b rax
      let b := emitMov64rm b r11 rsp helperCtxOff
      let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
        let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
        buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
      b.withBytes fun bytes0 =>
        let bytes := patchRel8 bytes0 miss1Off missLandOff
        let bytes := patchRel8 bytes miss2Off missLandOff
        patchRel8 bytes miss3Off missLandOff
  -- Extended regions branchless `O(log R)` binary search (`ctx.ext_regions_ptr` at `+0x108`,
  -- `ctx.ext_regions_count` at `+0x110`, sorted ascending by `vm_addr`, 32 B/entry):
  -- Entry layout: `+0 vm_addr: u64`, `+8 len: u64`, `+16 host_ptr: u64`,
  --               `+24 flags: u32` (bit 0 = `EXT_REGION_WRITABLE`, bit 1 = `EXT_REGION_COW`).
  -- Push 4 more regs (`r10, r12, r13, r14`; 5 pushes total = `40 B` -> `rsp ≡ 8 mod 16`):
  --   `ctx` is at `[rsp + frameOffCtx + 56]`, `entry_rsp` is at `[rsp + frameOffEntryRsp + 56]`.
  let extCtxOff : Int32 := helperCtxOff + 32
  let extEntryRspOff : Int32 := frameOffEntryRsp + 56
  let b := emitPush64 b r10
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitMov64rm b r11 rsp extCtxOff
  let b := emitMov64rm b r12 r11 ctxOffExtRegionsCount       -- `r12 := hi = count`
  let b := emitTest64rr b r12 r12
  let skipExtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsPtr         -- `r11 := ptr`
  let b := emitTest64rr b r11 r11
  let nullExtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitAlu32rr b .xor r13 r13                        -- `r13 := lo = 0`
  let bsLoopOff := b.bytes.size
  let b := emitAlu64rr b .cmp r13 r12                        -- `lo >= hi`?
  let bsDonePatch := b.bytes.size + 2
  let b := emitJccRel32 b .ae 0
  let b := emitMov64rr b r14 r12
  let b := emitAlu64rr b .sub r14 r13
  let b := emitShift64imm b .shr r14 1
  let b := emitAlu64rr b .add r14 r13                        -- `r14 := mid = lo + ((hi - lo) >>> 1)`
  let b := emitMov64rr b r10 r14
  let b := emitShift64imm b .shl r10 5                       -- `mid * 32`
  let b := emitAlu64rr b .add r10 r11                        -- `&ext_regions[mid]`
  let b := emitMov64rm b r10 r10 0                           -- `entry[mid].vm_addr`
  let b := emitAlu64rr b .cmp rax r10                        -- `vaddr` vs `vm_addr`
  let b := emitCmovcc64rr b .b r12 r14                       -- `vaddr < vm_addr => hi := mid`
  let b := emitLea64Disp b r14 r14 1                         -- `r14 := mid + 1` (preserves RFLAGS!)
  let b := emitCmovcc64rr b .ae r13 r14                      -- `vaddr >= vm_addr => lo := mid + 1`
  let bsBackPatch := b.bytes.size + 1
  let b := emitJmpRel32 b 0
  let bsDoneOff := b.bytes.size
  -- Unique candidate is `idx = lo - 1` iff `lo > 0`.
  let b := emitTest64rr b r13 r13
  let loZeroPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitAlu64ri32 b .sub r13 1
  let b := emitShift64imm b .shl r13 5
  let b := emitAlu64rr b .add r11 r13                        -- `r11 := &ext_regions[lo - 1]`
  -- Bounds check keeping `rax = vaddr` intact (in case of COW callback):
  let b := emitMov64rr b r12 rax
  let b := emitMov64rm b r13 r11 0                           -- `vm_addr`
  let b := emitAlu64rr b .sub r12 r13                        -- `r12 := off = vaddr - vm_addr`
  let belowPatch := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitMov64rm b r13 r11 8                           -- `len`
  let b := emitAlu64rr b .sub r13 rcx                        -- `len - width`
  let lenLtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitAlu64rr b .cmp r12 r13                        -- `off <= len - width`
  let offGtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .a 0
  -- Permission check when `writable = true`:
  --   `(flags & 3) == 1` => writable hit; `(flags & 3) == 2` => pending COW redirect; else AV!
  let (b, wrPatches?) :=
    if writable then
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 3
      let b := emitAlu32ri32 b .cmp r13 1
      let hitP := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      let b := emitAlu32ri32 b .cmp r13 2
      let cowP := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      let failP := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, some (hitP, cowP, failP))
    else (b, none)
  -- Extended region hit! `rax := host_ptr + off`.
  let hitOff := b.bytes.size
  let b := emitMov64rm b rax r11 16
  let b := emitAlu64rr b .add rax r12
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  -- Miss: return `rax = 0` (`fault_vaddr` is preserved by caller before call).
  let failOff := b.bytes.size
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitAlu32rr b .xor rax rax
  let b := emitRet b
  -- Cold Copy-on-Write (`EXT_REGION_COW`) redirect path (only emitted for `writable = true`):
  -- Invokes `ctx.syscall_trampoline(ctx)` with `fault_kind = FAULT_STORE_AV (2)`,
  -- `fault_vaddr = vaddr`, `fault_len = width`, refreshes the indexed region tables, and retries!
  let (b, cowInfo?) :=
    if writable then
      let cowOff := b.bytes.size
      let b := emitMov64rm b r13 rsp extCtxOff               -- `r13 := ctx` (SysV callee-saved!)
      let b := emitMov64rm b r14 r13 ctxOffSyscallTramp      -- `r14 := syscall_trampoline`
      -- Behind the end of its units the guest asks the host for nothing: the store misses, and the way out says out of units.
      let b := emitAlu32rr (emitJccRel8 (emitTest64rr b x64Cu x64Cu) .ge 3) .xor r14 r14
      let b := emitTest64rr b r14 r14
      let cowNullPatch := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      -- Push remaining 7 SysV caller-saved regs (`56 B`; `40 + 56 = 96 B` => `rsp ≡ 0 mod 16`!).
      let b := emitPush64 b rax                              -- `vaddr`
      let b := emitPush64 b rcx                              -- `width`
      let b := emitPush64 b rdx
      let b := emitPush64 b rsi
      let b := emitPush64 b rdi
      let b := emitPush64 b r8
      let b := emitPush64 b r9
      -- Set up `TrjittNativeCtx` COW protocol (`solana-sbpf/src/trjitt_jit.rs`):
      let b := emitMov64rr b rdi r13                         -- `rdi := ctx` (SysV arg 0)
      let b := emitMov64mr b rdi ctxOffCu x64Cu              -- `ctx.cu := r15`
      let b := emitMov64mr b rdi ctxOffFaultVaddr rax        -- `ctx.fault_vaddr := vaddr`
      let b := emitMov32mr b rdi ctxOffFaultLen rcx          -- `ctx.fault_len := width`
      let b := emitMov32mi b rdi ctxOffFaultKind faultKindStoreAv.toUInt32
      let b := emitMov32mi b rdi ctxOffExitCode 0
      -- A raw store can call C even within a guarded slice. Keep both
      -- window spills (also singleton PC/refund in XMM6) through COW.
      -- The pair of pushes preserves alignment and is gone before retry.
      let b := emitPush64 (emitMovqGprFromXmm b rax 5) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 6) rax
      let b := emitCallReg b r14                             -- `ctx.syscall_trampoline(ctx)`
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 6 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 5 rax
      -- Reload `r15 := ctx.cu` and check `ctx.exit_code == 0`:
      let b := emitMov64rm b x64Cu r13 ctxOffCu
      let b := emitMov32rm b rax r13 ctxOffExitCode
      let b := emitTest32rr b rax rax
      let cowErrPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      -- Refresh `[entry_rsp + frameOffRoWinTbl/WrWinTbl]` so subsequent `IndexedWinGuard`s see upgraded regions!
      let b :=
        match refreshWinTablesTgt? with
        | some refTgt =>
          let b := emitMov64rr b rdi r13
          let b := emitMov64rm b rsi rsp (extEntryRspOff + 56)
          emitCallFixup b refTgt
        | none => b
      -- Restore all 7 inner + 5 outer saved regs and retry from `retryTopOff`!
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let b := emitPop64 b r14
      let b := emitPop64 b r13
      let b := emitPop64 b r12
      let b := emitPop64 b r10
      let b := emitPop64 b r11
      let cowRetryPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      let cowFailPopOff := b.bytes.size
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let cowFailJmpPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      -- Direct-mapping account growth check (`lenLtPatch` / `offGtPatch`):
      -- Only consult the host `FAULT_STORE_AV` handler when this matched region
      -- carries `TRJITT_EXT_REGION_COW (2)` or `TRJITT_EXT_REGION_GROWABLE (4)`.
      let growCheckOff := b.bytes.size
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 6
      let growCowPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      let growFailPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, some (cowOff, cowNullPatch, cowErrPatch, cowRetryPatch, cowFailPopOff, cowFailJmpPatch,
                growCheckOff, growCowPatch, growFailPatch))
    else
      -- Cold Lazy-Read (`TRJITT_EXT_REGION_LAZY_READ = 0x8`) redirect path (`writable = false`):
      -- Invokes `ctx.syscall_trampoline(ctx)` with `fault_kind = FAULT_LOAD_AV (1)`,
      -- `fault_vaddr = vaddr`, `fault_len = width`, preserves all 16 XMM low qwords across C,
      -- refreshes the indexed region tables, and retries once!
      let cowOff := b.bytes.size
      let b := emitMov64rm b r13 rsp extCtxOff               -- `r13 := ctx` (SysV callee-saved!)
      let b := emitMov64rm b r14 r13 ctxOffSyscallTramp      -- `r14 := syscall_trampoline`
      -- The block has prepaid its suffix. A negative r15 can still fund this
      -- load. A read only changes the mapping and must preserve ctx.cu.
      let b := emitTest64rr b r14 r14
      let cowNullPatch := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      -- Push remaining 7 SysV caller-saved regs (`56 B`; `40 + 56 = 96 B` => `rsp ≡ 0 mod 16`!).
      let b := emitPush64 b rax                              -- `vaddr`
      let b := emitPush64 b rcx                              -- `width`
      let b := emitPush64 b rdx
      let b := emitPush64 b rsi
      let b := emitPush64 b rdi
      let b := emitPush64 b r8
      let b := emitPush64 b r9
      let b := emitMov64rr b rdi r13                         -- `rdi := ctx` (SysV arg 0)
      let b := emitMov64mr b rdi ctxOffCu x64Cu              -- `ctx.cu := r15`
      let b := emitMov64mr b rdi ctxOffFaultVaddr rax        -- `ctx.fault_vaddr := vaddr`
      let b := emitMov32mr b rdi ctxOffFaultLen rcx          -- `ctx.fault_len := width`
      let b := emitMov32mi b rdi ctxOffFaultKind faultKindLoadAv.toUInt32
      let b := emitMov32mi b rdi ctxOffExitCode 0
      -- Preserve all 16 XMM low qwords (`128 B` = `8 * 16`, keeping `rsp ≡ 0 mod 16`!).
      let b := emitPush64 (emitMovqGprFromXmm b rax 0) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 1) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 2) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 3) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 4) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 5) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 6) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 7) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 8) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 9) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 10) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 11) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 12) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 13) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 14) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 15) rax
      let b := emitCallReg b r14                             -- `ctx.syscall_trampoline(ctx)`
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 15 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 14 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 13 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 12 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 11 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 10 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 9 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 8 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 7 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 6 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 5 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 4 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 3 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 2 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 1 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 0 rax
      -- Reload `r15 := ctx.cu` and check `ctx.exit_code == 0`:
      let b := emitMov64rm b x64Cu r13 ctxOffCu
      let b := emitMov32rm b rax r13 ctxOffExitCode
      let b := emitTest32rr b rax rax
      let cowErrPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      -- Refresh `[entry_rsp + frameOffRoWinTbl/WrWinTbl]` so subsequent `IndexedWinGuard`s see opened regions!
      let b :=
        match refreshWinTablesTgt? with
        | some refTgt =>
          let b := emitMov64rr b rdi r13
          let b := emitMov64rm b rsi rsp (extEntryRspOff + 56)
          emitCallFixup b refTgt
        | none => b
      -- Restore all 7 inner + 5 outer saved regs and retry from `retryTopOff`!
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let b := emitPop64 b r14
      let b := emitPop64 b r13
      let b := emitPop64 b r12
      let b := emitPop64 b r10
      let b := emitPop64 b r11
      let cowRetryPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      let cowFailPopOff := b.bytes.size
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let cowFailJmpPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      -- Lazy-read check (`lenLtPatch` / `offGtPatch`):
      -- Only consult the host `FAULT_LOAD_AV` handler when this matched region
      -- carries `TRJITT_EXT_REGION_LAZY_READ (8)`.
      let growCheckOff := b.bytes.size
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 8
      let growCowPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      let growFailPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, some (cowOff, cowNullPatch, cowErrPatch, cowRetryPatch, cowFailPopOff, cowFailJmpPatch,
                growCheckOff, growCowPatch, growFailPatch))
  b.withBytes fun bytes0 =>
    let bytes := patchRel32At bytes0 skipExtPatch failOff
    let bytes := patchRel32At bytes nullExtPatch failOff
    let bytes := patchRel32At bytes bsDonePatch bsDoneOff
    let bytes := patchRel32At bytes bsBackPatch bsLoopOff
    let bytes := patchRel32At bytes loZeroPatch failOff
    let bytes := patchRel32At bytes belowPatch failOff
    let bytes := match wrPatches?, cowInfo? with
      | some (hitP, cowP, failP),
        some (cowOff, cowNullP, cowErrP, cowRetryP, cowFailPopOff, cowFailJmpP,
              growCheckOff, growCowP, growFailP) =>
        let bytes := patchRel32At bytes lenLtPatch growCheckOff
        let bytes := patchRel32At bytes offGtPatch growCheckOff
        let bytes := patchRel32At bytes growCowP cowOff
        let bytes := patchRel32At bytes growFailP failOff
        let bytes := patchRel32At bytes hitP hitOff
        let bytes := patchRel32At bytes cowP cowOff
        let bytes := patchRel32At bytes failP failOff
        let bytes := patchRel32At bytes cowNullP failOff
        let bytes := patchRel32At bytes cowErrP cowFailPopOff
        let bytes := patchRel32At bytes cowRetryP retryTopOff
        patchRel32At bytes cowFailJmpP failOff
      | none,
        some (cowOff, cowNullP, cowErrP, cowRetryP, cowFailPopOff, cowFailJmpP,
              growCheckOff, growCowP, growFailP) =>
        let bytes := patchRel32At bytes lenLtPatch growCheckOff
        let bytes := patchRel32At bytes offGtPatch growCheckOff
        let bytes := patchRel32At bytes growCowP cowOff
        let bytes := patchRel32At bytes growFailP failOff
        let bytes := patchRel32At bytes cowNullP failOff
        let bytes := patchRel32At bytes cowErrP cowFailPopOff
        let bytes := patchRel32At bytes cowRetryP retryTopOff
        patchRel32At bytes cowFailJmpP failOff
      | _, _ =>
        let bytes := patchRel32At bytes lenLtPatch failOff
        patchRel32At bytes offGtPatch failOff
    bytes

/-- Return the translated load pointer in RAX. The saved virtual address
    also puts the context at the offset expected by the shared helper. -/
def emitCheckedLoadPtr (b : CodeBuf) (w : MemWidth) (src : Reg) (disp : Int32)
    (translateLoadTgt faultAvTgt : UInt32) : CodeBuf :=
  let b :=
    if src.toNat < 10 then
      if disp == 0 then emitMov64rr b rax (hostRegOf src)
      else emitLea64Disp b rax (hostRegOf src) disp
    else
      let b := emitMov64rm b rax rsp frameOffGuestR10
      if disp == 0 then b else emitLea64Disp b rax rax disp
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitPush64 b rax              -- save `vaddr` in case of AV fault
  let b := emitCallFixup b translateLoadTgt
  let b := emitTest64rr b rax rax
  let okOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  -- Fault path: store `fault_vaddr` into `ctx + 0xF8` and jump to cold AV fault stub!
  let b := emitPop64 b rax
  let b := emitMov64rm b rcx rsp frameOffCtx
  let b := emitMov64mr b rcx ctxOffFaultVaddr rax
  let b := emitJmpFixup b faultAvTgt
  let okLandOff := b.bytes.size
  let b := emitAlu64ri32 b .add rsp 8    -- drop saved `vaddr`
  let delta : Int := (okLandOff : Int) - ((okOff + 2 : Nat) : Int)
  let ⟨bytes0, pcOffs0, fixups0⟩ := b
  { bytes := bytes0.set! (okOff + 1) (Int8.ofInt delta).toUInt8, pcOffs := pcOffs0, fixupData := fixups0 }

/-- Emit compact slow-path load (`ldx w dst src off`): `~22 B`, calls shared `translateLoadTgt`.
    Writes `fault_vaddr` on miss before jumping to `faultAvTgt`. -/
def emitX64SlowLoad (b : CodeBuf) (w : MemWidth) (dst src : Reg) (off : Int16)
    (translateLoadTgt faultAvTgt : UInt32) : CodeBuf :=
  let b := emitCheckedLoadPtr b w src (Int32.ofInt off.toInt) translateLoadTgt faultAvTgt
  if dst.toNat < 10 then emitMemLoadWidth b w (hostRegOf dst) rax 0 else b

/-- Emit compact slow-path store (`stx w dst src off` or `stImm w dst off imm`), calling `translateStoreTgt`. -/
def emitX64SlowStoreReg (b : CodeBuf) (w : MemWidth) (dst src : Reg) (off : Int16)
    (translateStoreTgt faultAvTgt : UInt32) : CodeBuf :=
  let disp := Int32.ofInt off.toInt
  let b :=
    if dst.toNat < 10 then
      if disp == 0 then emitMov64rr b rax (hostRegOf dst)
      else emitLea64Disp b rax (hostRegOf dst) disp
    else
      let b := emitMov64rm b rax rsp frameOffGuestR10
      if disp == 0 then b else emitLea64Disp b rax rax disp
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitPush64 b rax
  let b := emitCallFixup b translateStoreTgt
  let b := emitTest64rr b rax rax
  let okOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let b := emitPop64 b rax
  let b := emitMov64rm b rcx rsp frameOffCtx
  let b := emitMov64mr b rcx ctxOffFaultVaddr rax
  let b := emitJmpFixup b faultAvTgt
  let okLandOff := b.bytes.size
  let b := emitAlu64ri32 b .add rsp 8
  let b :=
    if src.toNat < 10 then emitMemStoreWidth b w rax 0 (hostRegOf src)
    else
      let b := emitMov64rm b rcx rsp frameOffGuestR10
      emitMemStoreWidth b w rax 0 rcx
  let delta : Int := (okLandOff : Int) - ((okOff + 2 : Nat) : Int)
  let ⟨bytes0, pcOffs0, fixups0⟩ := b
  { bytes := bytes0.set! (okOff + 1) (Int8.ofInt delta).toUInt8, pcOffs := pcOffs0, fixupData := fixups0 }

def emitX64SlowStoreImm (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32)
    (translateStoreTgt faultAvTgt : UInt32) : CodeBuf :=
  let disp := Int32.ofInt off.toInt
  let b :=
    if dst.toNat < 10 then
      if disp == 0 then emitMov64rr b rax (hostRegOf dst)
      else emitLea64Disp b rax (hostRegOf dst) disp
    else
      let b := emitMov64rm b rax rsp frameOffGuestR10
      if disp == 0 then b else emitLea64Disp b rax rax disp
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitPush64 b rax
  let b := emitCallFixup b translateStoreTgt
  let b := emitTest64rr b rax rax
  let okOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let b := emitPop64 b rax
  let b := emitMov64rm b rcx rsp frameOffCtx
  let b := emitMov64mr b rcx ctxOffFaultVaddr rax
  let b := emitJmpFixup b faultAvTgt
  let okLandOff := b.bytes.size
  let b := emitAlu64ri32 b .add rsp 8
  let b :=
    match w with
    | .b4 => emitMov32mi b rax 0 imm.toUInt32
    | _ =>
      let b := emitSext32Compact b rcx imm
      emitMemStoreWidth b w rax 0 rcx
  let delta : Int := (okLandOff : Int) - ((okOff + 2 : Nat) : Int)
  let ⟨bytes0, pcOffs0, fixups0⟩ := b
  { bytes := bytes0.set! (okOff + 1) (Int8.ofInt delta).toUInt8, pcOffs := pcOffs0, fixupData := fixups0 }

#trjitt_verify_axioms invertCond_invert

/-! ## 8. Pre-Baked Runtime Helper `ByteArray` Templates (`0` per-compile instruction encoding!) -/

section RuntimeTemplates

instance shifted_emitAdd64rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (d base : X64Reg) (disp : Int32) [ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (emitAdd64rm be d base disp) (emitAdd64rm bf d base disp) := by
  x64_shift_pure emitAdd64rm

instance shifted_emitAdd64rmSib {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (d base idx : X64Reg) (sc : Fin 4) (disp : Int32) [ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (emitAdd64rmSib be d base idx sc disp) (emitAdd64rmSib bf d base idx sc disp) := by
  x64_shift_pure emitAdd64rmSib

instance shifted_emitCmp64rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (d base : X64Reg) (disp : Int32) [ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (emitCmp64rm be d base disp) (emitCmp64rm bf d base disp) := by
  x64_shift_pure emitCmp64rm

instance shifted_emitSub64rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (d base : X64Reg) (disp : Int32) [ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (emitSub64rm be d base disp) (emitSub64rm bf d base disp) := by
  x64_shift_pure emitSub64rm

instance shifted_emitGuessSlot {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (dst src ctx : X64Reg) [ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (emitGuessSlot be dst src ctx) (emitGuessSlot bf dst src ctx) := by
  unfold emitGuessSlot; infer_instance

instance nofx_emitAdd64rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] :
    NoFixups (emitAdd64rm b d base disp) := by x64_nofx emitAdd64rm
instance nofx_emitCmp64rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] :
    NoFixups (emitCmp64rm b d base disp) := by x64_nofx emitCmp64rm
instance nofx_emitSub64rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] :
    NoFixups (emitSub64rm b d base disp) := by x64_nofx emitSub64rm
instance nofx_emitGuessSlot (b : CodeBuf) (dst src ctx : X64Reg) [NoFixups b] :
    NoFixups (emitGuessSlot b dst src ctx) := by unfold emitGuessSlot; infer_instance

instance BytesShift.of_patchRel8At {b₀ : CodeBuf} {m : UInt32 → UInt32} {ye yf : ByteArray}
    (Xe Xf Te Tf : CodeBuf) [BytesShift b₀ m ye yf]
    [ShiftedFx b₀ m Xe Xf] [ShiftedFx b₀ m Te Tf] :
    BytesShift b₀ m (patchRel8At ye Xe.bytes.size Te.bytes.size)
                    (patchRel8At yf Xf.bytes.size Tf.bytes.size) := by
  unfold Trjitt.Backend.X64EmitOps.patchRel8At; infer_instance

instance BytesShift.of_patchRel32At {b₀ : CodeBuf} {m : UInt32 → UInt32} {ye yf : ByteArray}
    (Xe Xf Te Tf : CodeBuf) (k : Nat) [BytesShift b₀ m ye yf]
    [ShiftedFx b₀ m Xe Xf] [ShiftedFx b₀ m Te Tf] :
    BytesShift b₀ m (patchRel32At ye (Xe.bytes.size + k) Te.bytes.size)
                    (patchRel32At yf (Xf.bytes.size + k) Tf.bytes.size) := by
  unfold Trjitt.Backend.X64EmitOps.patchRel32At; infer_instance

instance BytesShift.of_patchRel32At_empty {b₀ : CodeBuf} {m : UInt32 → UInt32} {ye yf : ByteArray}
    (Xe Xf : CodeBuf) (k : Nat) [BytesShift b₀ m ye yf]
    [ShiftedFx b₀ m Xe Xf] :
    BytesShift b₀ m (patchRel32At ye (Xe.bytes.size + k) ByteArray.empty.size)
                    (patchRel32At yf (Xf.bytes.size + k) b₀.bytes.size) :=
  BytesShift.of_patchRel32At (b₀ := b₀) (m := m) Xe Xf emptyCodeBuf b₀ k

instance BytesShift.of_patchRel32At_zero {b₀ : CodeBuf} {m : UInt32 → UInt32} {ye yf : ByteArray}
    (Xe Xf : CodeBuf) (k : Nat) [BytesShift b₀ m ye yf]
    [ShiftedFx b₀ m Xe Xf] :
    BytesShift b₀ m (patchRel32At ye (Xe.bytes.size + k) 0)
                    (patchRel32At yf (Xf.bytes.size + k) b₀.bytes.size) :=
  BytesShift.of_patchRel32At (b₀ := b₀) (m := m) Xe Xf emptyCodeBuf b₀ k

/-! ### 8.1 Pre-baked `emitX64InitRegionTables` (4 constant `ByteArray`s, 0 fixups) -/

instance nofx_emitX64InitRegionSlot (b : CodeBuf) (tblOff : Int32) (tag : Nat)
    (ctxBase : X64Reg) (pOff lOff : Int32) (chk : Bool) (tblBase : X64Reg) [NoFixups b] :
    NoFixups (emitX64InitRegionSlot b tblOff tag ctxBase pOff lOff chk tblBase) := by
  unfold emitX64InitRegionSlot; infer_instance

instance shifted_emitX64InitRegionSlot {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (tblOff : Int32) (tag : Nat) (ctxBase : X64Reg) (pOff lOff : Int32) (chk : Bool) (tblBase : X64Reg)
    [ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (emitX64InitRegionSlot be tblOff tag ctxBase pOff lOff chk tblBase)
                   (emitX64InitRegionSlot bf tblOff tag ctxBase pOff lOff chk tblBase) := by
  unfold emitX64InitRegionSlot
  cases chk <;> by_cases ht : (tag == 0) = true <;>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private theorem initRegionTables_shifted (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) :
    let vTmpl : Version := if ver.lowerRodataVaddr then .v3 else .v2
    let cTmpl : AgaveConfig := { AgaveConfig.forVersion vTmpl with enableStackFrameGaps := cfg.enableStackFrameGaps }
    emitX64InitRegionTables ver cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi =
      b.emitByteArray (emitX64InitRegionTables vTmpl cTmpl emptyCodeBuf rdi frameOffRoWinTbl frameOffWrWinTbl rsi).bytes := by
  dsimp only
  have hS : ShiftedFx b id
      (emitX64InitRegionTables (if ver.lowerRodataVaddr then .v3 else .v2)
        { AgaveConfig.forVersion (if ver.lowerRodataVaddr then .v3 else .v2) with enableStackFrameGaps := cfg.enableStackFrameGaps }
        emptyCodeBuf rdi frameOffRoWinTbl frameOffWrWinTbl rsi)
      (emitX64InitRegionTables ver cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi) := by
    unfold emitX64InitRegionTables rodataTagOf
    cases h1 : ver.lowerRodataVaddr <;> cases h2 : cfg.enableStackFrameGaps <;>
      simp only [h1, h2, Version.lowerRodataVaddr, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;>
      infer_instance
  have hfx : NoFixups (emitX64InitRegionTables (if ver.lowerRodataVaddr then .v3 else .v2)
      { AgaveConfig.forVersion (if ver.lowerRodataVaddr then .v3 else .v2) with enableStackFrameGaps := cfg.enableStackFrameGaps }
      emptyCodeBuf rdi frameOffRoWinTbl frameOffWrWinTbl rsi) := by
    unfold emitX64InitRegionTables
    infer_instance
  exact hS.to_emitByteArray hfx.eq

private def initRegTbl00 : ByteArray :=
  (emitX64InitRegionTables .v2 { AgaveConfig.forVersion .v2 with enableStackFrameGaps := false } emptyCodeBuf rdi frameOffRoWinTbl frameOffWrWinTbl rsi).bytes
private def initRegTbl01 : ByteArray :=
  (emitX64InitRegionTables .v2 { AgaveConfig.forVersion .v2 with enableStackFrameGaps := true } emptyCodeBuf rdi frameOffRoWinTbl frameOffWrWinTbl rsi).bytes
private def initRegTbl10 : ByteArray :=
  (emitX64InitRegionTables .v3 { AgaveConfig.forVersion .v3 with enableStackFrameGaps := false } emptyCodeBuf rdi frameOffRoWinTbl frameOffWrWinTbl rsi).bytes
private def initRegTbl11 : ByteArray :=
  (emitX64InitRegionTables .v3 { AgaveConfig.forVersion .v3 with enableStackFrameGaps := true } emptyCodeBuf rdi frameOffRoWinTbl frameOffWrWinTbl rsi).bytes

private def emitX64InitRegionTablesSlow (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (ctxBase : X64Reg) (roTblOff wrTblOff : Int32) (tblBase : X64Reg) : CodeBuf :=
  let roTag := rodataTagOf ver
  let b := emitAlu32rr b .xor rax rax
  let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((1 - roTag : Nat) * 16)) rax
  let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((1 - roTag : Nat) * 16) + 8) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((0 : Nat) * 16)) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((0 : Nat) * 16) + 8) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((1 : Nat) * 16)) rax
  let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((1 : Nat) * 16) + 8) rax
  let b := if cfg.enableStackFrameGaps then
      let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((2 : Nat) * 16)) rax
      let b := emitMov64mr b tblBase (roTblOff + Int32.ofInt ((2 : Nat) * 16) + 8) rax
      let b := emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((2 : Nat) * 16)) rax
      emitMov64mr b tblBase (wrTblOff + Int32.ofInt ((2 : Nat) * 16) + 8) rax
    else b
  let b := emitX64InitRegionSlot b roTblOff roTag ctxBase ctxOffRodataPtr ctxOffRodataLen
    (checkRoVaddr := !ver.lowerRodataVaddr) (tblBase := tblBase)
  let b := if cfg.enableStackFrameGaps then b
           else emitX64InitRegionSlot b roTblOff 2 ctxBase ctxOffStackPtr ctxOffStackLen (tblBase := tblBase)
  let b := emitX64InitRegionSlot b roTblOff 3 ctxBase ctxOffHeapPtr ctxOffHeapLen (tblBase := tblBase)
  let b := emitX64InitRegionSlot b roTblOff 4 ctxBase ctxOffInputPtr ctxOffInputLen (tblBase := tblBase)
  let b := if cfg.enableStackFrameGaps then b
           else emitX64InitRegionSlot b wrTblOff 2 ctxBase ctxOffStackWptr ctxOffStackWlen (tblBase := tblBase)
  let b := emitX64InitRegionSlot b wrTblOff 3 ctxBase ctxOffHeapWptr ctxOffHeapWlen (tblBase := tblBase)
  emitX64InitRegionSlot b wrTblOff 4 ctxBase ctxOffInputWptr ctxOffInputWlen (tblBase := tblBase)

private def emitX64InitRegionTablesFast (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (ctxBase : X64Reg) (roTblOff wrTblOff : Int32) (tblBase : X64Reg) : CodeBuf :=
  if ctxBase == rdi && roTblOff == frameOffRoWinTbl && wrTblOff == frameOffWrWinTbl && tblBase == rsi then
    let tmpl :=
      if ver.lowerRodataVaddr then
        if cfg.enableStackFrameGaps then initRegTbl11 else initRegTbl10
      else
        if cfg.enableStackFrameGaps then initRegTbl01 else initRegTbl00
    b.emitByteArray tmpl
  else emitX64InitRegionTablesSlow ver cfg b ctxBase roTblOff wrTblOff tblBase

@[csimp] theorem emitX64InitRegionTables_eq_fast :
    @emitX64InitRegionTables = @emitX64InitRegionTablesFast := by
  funext ver cfg b ctxBase roOff wrOff tblBase
  unfold emitX64InitRegionTablesFast
  by_cases hc : (ctxBase == rdi && roOff == frameOffRoWinTbl && wrOff == frameOffWrWinTbl && tblBase == rsi) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    subst h1; subst h2; subst h3; subst h4
    rw [initRegionTables_shifted ver cfg b]
    cases hv : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
      simp [hv, hg, initRegTbl00, initRegTbl01, initRegTbl10, initRegTbl11]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rfl

#trjitt_verify_axioms emitX64InitRegionTables_eq_fast

/-! ### 8.2 Pre-baked `emitX64ExtFast` (4 constant `ByteArray`s, 0 fixups) -/

private def extFastBytes00 : ByteArray := (emitX64ExtFast false emptyCodeBuf (frameOffCtx + 16)).bytes
private def extFastBytes01 : ByteArray := (emitX64ExtFast false emptyCodeBuf (frameOffCtx + 24)).bytes
private def extFastBytes10 : ByteArray := (emitX64ExtFast true emptyCodeBuf (frameOffCtx + 16)).bytes
private def extFastBytes11 : ByteArray := (emitX64ExtFast true emptyCodeBuf (frameOffCtx + 24)).bytes

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4000000 in
set_option synthInstance.maxHeartbeats 8000000 in
set_option maxHeartbeats 8000000 in
private theorem extFast_shifted (writable : Bool) (b : CodeBuf) (ctxOff : Int32) :
    emitX64ExtFast writable b ctxOff =
      b.emitByteArray (emitX64ExtFast writable emptyCodeBuf ctxOff).bytes := by
  have hS : ShiftedFx b id (emitX64ExtFast writable emptyCodeBuf ctxOff)
      (emitX64ExtFast writable b ctxOff) := by
    unfold emitX64ExtFast
    cases writable <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  have hfx : NoFixups (emitX64ExtFast writable emptyCodeBuf ctxOff) := by
    unfold emitX64ExtFast
    cases writable <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  exact hS.to_emitByteArray hfx.eq

private def emitX64ExtFastSlow (writable : Bool) (b : CodeBuf) (ctxOff : Int32) : CodeBuf :=
  let b := emitPush64 b r11
  let b := emitPush64 b r10
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitGuessSlot b r10 rax r11
  let b := emitMovzx16rm b r10 r10 ctxOffRegionGuess
  let b := emitCmp64rm b r10 r11 ctxOffExtRegionsCount
  let miss1 := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitShift64imm b .shl r10 5
  let b := emitAdd64rm b r10 r11 ctxOffExtRegionsPtr
  let b := emitMov64rr b r11 rax
  let b := emitSub64rm b r11 r10 0
  let miss2 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitAlu64rr b .add r11 rcx
  let miss3 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitCmp64rm b r11 r10 8
  let miss4 := b.bytes.size
  let b := emitJccRel8 b .a 0
  let (b, miss5?) :=
    if writable then
      let b := emitMov32rm b r11 r10 24
      let b := emitAlu32ri32 b .and r11 3
      let b := emitAlu32ri32 b .cmp r11 1
      let miss5 := b.bytes.size
      (emitJccRel8 b .ne 0, some miss5)
    else (b, none)
  let b := emitSub64rm b rax r10 0
  let b := emitAdd64rm b rax r10 16
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  let way1Off := b.bytes.size
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitGuessSlot b r10 rax r11
  let b := emitMovzx16rm b r10 r10 ctxOffRegionGuessHi
  let b := emitCmp64rm b r10 r11 ctxOffExtRegionsCount
  let w1miss1 := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitShift64imm b .shl r10 5
  let b := emitAdd64rm b r10 r11 ctxOffExtRegionsPtr
  let b := emitMov64rr b r11 rax
  let b := emitSub64rm b r11 r10 0
  let w1miss2 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitAlu64rr b .add r11 rcx
  let w1miss3 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitCmp64rm b r11 r10 8
  let w1miss4 := b.bytes.size
  let b := emitJccRel8 b .a 0
  let (b, w1miss5?) :=
    if writable then
      let b := emitMov32rm b r11 r10 24
      let b := emitAlu32ri32 b .and r11 3
      let b := emitAlu32ri32 b .cmp r11 1
      let w1miss5 := b.bytes.size
      (emitJccRel8 b .ne 0, some w1miss5)
    else (b, none)
  let b := emitMov64rr b r11 rax
  let b := emitSub64rm b rax r10 0
  let b := emitAdd64rm b rax r10 16
  let b := emitShift64imm b .shr r11 guessShift
  let b := emitAlu32ri32 b .and r11 guessMask
  let b := emitAdd64rm b r11 rsp (ctxOff + 16)
  let b := emitMov32rm b r10 r11 ctxOffRegionGuess
  let b := emitRor32ri8 b r10 16
  let b := emitMov32mr b r11 ctxOffRegionGuess r10
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  let slowOff := b.bytes.size
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsCount
  let b := emitTest64rr b r11 r11
  let none1 := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitMov64rm b r11 rsp (ctxOff + 16)
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsPtr
  let b := emitTest64rr b r11 r11
  let none2 := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitCmp64rm b rax r11 0
  let none3 := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitMov64rm b r12 rsp (ctxOff + 40)
  let b := emitMov64rm b r12 r12 ctxOffExtRegionsCount
  let b := emitAlu32rr b .xor r13 r13
  let loopOff := b.bytes.size
  let b := emitAlu64rr b .cmp r13 r12
  let doneJcc := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitMov64rr b r14 r12
  let b := emitAlu64rr b .sub r14 r13
  let b := emitShift64imm b .shr r14 1
  let b := emitAlu64rr b .add r14 r13
  let b := emitMov64rr b r10 r14
  let b := emitShift64imm b .shl r10 5
  let b := emitAlu64rr b .add r10 r11
  let b := emitMov64rm b r10 r10 0
  let b := emitAlu64rr b .cmp rax r10
  let b := emitCmovcc64rr b .b r12 r14
  let b := emitLea64Disp b r14 r14 1
  let b := emitCmovcc64rr b .ae r13 r14
  let backJmp := b.bytes.size
  let b := emitJmpRel8 b 0
  let doneOff := b.bytes.size
  let b := emitTest64rr b r13 r13
  let out0 := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitAlu64ri32 b .sub r13 1
  let b := emitMov64rr b r12 r13
  let b := emitShift64imm b .shl r13 5
  let b := emitAlu64rr b .add r13 r11
  let b := emitMov64rr b r10 rax
  let b := emitMov64rm b r14 r13 0
  let b := emitAlu64rr b .sub r10 r14
  let out1 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitMov64rm b r14 r13 8
  let b := emitAlu64rr b .sub r14 rcx
  let out2 := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitAlu64rr b .cmp r10 r14
  let out3 := b.bytes.size
  let b := emitJccRel8 b .a 0
  let b := emitAlu64ri32 b .cmp r12 0x10000
  let skipRem := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitMov64rm b r11 rsp (ctxOff + 40)
  let b := emitGuessSlot b r14 rax r11
  let b := emitMov32rm b r11 r14 ctxOffRegionGuess
  let b := emitShift32imm b .shl r11 16
  let b := emitAlu32rr b .or r11 r12
  let b := emitMov32mr b r14 ctxOffRegionGuess r11
  let afterRem := b.bytes.size
  let (b, deny?) :=
    if writable then
      let b := emitMov32rm b r14 r13 24
      let b := emitAlu32ri32 b .and r14 3
      let b := emitAlu32ri32 b .cmp r14 1
      let deny := b.bytes.size
      (emitJccRel8 b .ne 0, some deny)
    else (b, none)
  let b := emitMov64rm b rax r13 16
  let b := emitAlu64rr b .add rax r10
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  let out5Off := b.bytes.size
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let out2Off := b.bytes.size
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  b.withBytes fun bytes0 =>
    let bytes := patchRel8At bytes0 miss1 way1Off
    let bytes := patchRel8At bytes miss2 way1Off
    let bytes := patchRel8At bytes miss3 way1Off
    let bytes := patchRel8At bytes miss4 way1Off
    let bytes := match miss5? with
      | some miss5 => patchRel8At bytes miss5 way1Off
      | none => bytes
    let bytes := patchRel8At bytes w1miss1 slowOff
    let bytes := patchRel8At bytes w1miss2 slowOff
    let bytes := patchRel8At bytes w1miss3 slowOff
    let bytes := patchRel8At bytes w1miss4 slowOff
    let bytes := match w1miss5? with
      | some w1miss5 => patchRel8At bytes w1miss5 slowOff
      | none => bytes
    let bytes := patchRel32At bytes none1 out2Off
    let bytes := patchRel32At bytes none2 out2Off
    let bytes := patchRel32At bytes none3 out2Off
    let bytes := patchRel8At bytes doneJcc doneOff
    let bytes := patchRel8At bytes backJmp loopOff
    let bytes := patchRel32At bytes out0 out5Off
    let bytes := patchRel8At bytes out1 out5Off
    let bytes := patchRel8At bytes out2 out5Off
    let bytes := patchRel8At bytes out3 out5Off
    let bytes := patchRel8At bytes skipRem afterRem
    match deny? with
    | some deny => patchRel8At bytes deny out5Off
    | none => bytes

private def emitX64ExtFastFast (writable : Bool) (b : CodeBuf) (ctxOff : Int32) : CodeBuf :=
  if ctxOff == frameOffCtx + 16 then
    b.emitByteArray (if writable then extFastBytes10 else extFastBytes00)
  else if ctxOff == frameOffCtx + 24 then
    b.emitByteArray (if writable then extFastBytes11 else extFastBytes01)
  else emitX64ExtFastSlow writable b ctxOff

@[csimp] theorem emitX64ExtFast_eq_fast : @emitX64ExtFast = @emitX64ExtFastFast := by
  funext writable b ctxOff
  unfold emitX64ExtFastFast
  by_cases h16 : (ctxOff == frameOffCtx + 16) = true
  · simp only [h16, ↓reduceIte]
    have hc : ctxOff = frameOffCtx + 16 := beq_iff_eq.mp h16
    subst hc
    rw [extFast_shifted]
    cases writable <;> rfl
  · simp only [h16, Bool.false_eq_true, ↓reduceIte]
    by_cases h24 : (ctxOff == frameOffCtx + 24) = true
    · simp only [h24, ↓reduceIte]
      have hc : ctxOff = frameOffCtx + 24 := beq_iff_eq.mp h24
      subst hc
      rw [extFast_shifted]
      cases writable <;> rfl
    · simp only [h24, Bool.false_eq_true, ↓reduceIte]
      rfl

#trjitt_verify_axioms emitX64ExtFast_eq_fast

/-! ### 8.3 Pre-baked `emitX64TranslateHelper` (8 constant `(ByteArray × Array Entry)` pairs) -/

private def trCfg (ver : Version) (gaps : Bool) : AgaveConfig :=
  { AgaveConfig.forVersion ver with enableStackFrameGaps := gaps }

private def mkTrTmpl (ver : Version) (gaps writable : Bool) : ByteArray × Array Trjitt.Tactics.FrameSpec.FixupSlab.Entry :=
  let c := emitX64TranslateHelper ver (trCfg ver gaps) writable emptyCodeBuf (some 0)
  (c.bytes, c.fixups)

private def trTmpl000 := mkTrTmpl .v2 false false
private def trTmpl001 := mkTrTmpl .v2 false true
private def trTmpl010 := mkTrTmpl .v2 true  false
private def trTmpl011 := mkTrTmpl .v2 true  true
private def trTmpl100 := mkTrTmpl .v3 false false
private def trTmpl101 := mkTrTmpl .v3 false true
private def trTmpl110 := mkTrTmpl .v3 true  false
private def trTmpl111 := mkTrTmpl .v3 true  true

instance shifted_emitCallFixup_zero {b₀ : CodeBuf} (refTgt : UInt32) (be bf : CodeBuf)
    [h : ShiftedFx b₀ (fun _ => refTgt) be bf] :
    ShiftedFx b₀ (fun _ => refTgt) (emitCallFixup be 0) (emitCallFixup bf refTgt) :=
  shifted_emitCallFixup (b₀ := b₀) (m := fun _ => refTgt) be bf 0

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 16000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
private theorem translateHelper_store_shifted (ver : Version) (cfg : AgaveConfig)
    (b : CodeBuf) (refTgt : UInt32) :
    ShiftedFx b (fun _ => refTgt)
      (emitX64TranslateHelper ver cfg true emptyCodeBuf (some 0))
      (emitX64TranslateHelper ver cfg true b (some refTgt)) := by
  unfold emitX64TranslateHelper
  cases hg : cfg.enableStackFrameGaps
  · simp only [eq_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      (by decide : ((2 : Int32) == 0) = false),
      (by decide : ((4 : Int32) == 0) = false),
      (by decide : ((3 : Int32) == 0) = false),
      (by decide : ((0 : Int32) == 0) = true)]
    infer_instance
  · by_cases hs : cfg.stackFrameSize > 0 <;>
      simp only [hs, eq_self, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        (by decide : ((2 : Int32) == 0) = false),
        (by decide : ((4 : Int32) == 0) = false),
        (by decide : ((3 : Int32) == 0) = false),
        (by decide : ((0 : Int32) == 0) = true)] <;>
      infer_instance

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 16000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
private theorem translateHelper_load_shifted_v2 (ver : Version) (cfg : AgaveConfig)
    (b : CodeBuf) (refTgt : UInt32) (hv : ver.lowerRodataVaddr = false) :
    ShiftedFx b (fun _ => refTgt)
      (emitX64TranslateHelper ver cfg false emptyCodeBuf (some 0))
      (emitX64TranslateHelper ver cfg false b (some refTgt)) := by
  unfold emitX64TranslateHelper
  cases hg : cfg.enableStackFrameGaps
  · simp only [hv, eq_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      (by decide : ((2 : Int32) == 0) = false),
      (by decide : ((4 : Int32) == 0) = false),
      (by decide : ((3 : Int32) == 0) = false),
      (by decide : ((0 : Int32) == 0) = true)]
    infer_instance
  · by_cases hs : cfg.stackFrameSize > 0 <;>
      simp only [hv, hs, eq_self, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        (by decide : ((2 : Int32) == 0) = false),
        (by decide : ((4 : Int32) == 0) = false),
        (by decide : ((3 : Int32) == 0) = false),
        (by decide : ((0 : Int32) == 0) = true)] <;>
      infer_instance

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 16000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
private theorem translateHelper_load_shifted_v3 (ver : Version) (cfg : AgaveConfig)
    (b : CodeBuf) (refTgt : UInt32) (hv : ver.lowerRodataVaddr = true) :
    ShiftedFx b (fun _ => refTgt)
      (emitX64TranslateHelper ver cfg false emptyCodeBuf (some 0))
      (emitX64TranslateHelper ver cfg false b (some refTgt)) := by
  unfold emitX64TranslateHelper
  cases hg : cfg.enableStackFrameGaps
  · simp only [hv, eq_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      (by decide : ((2 : Int32) == 0) = false),
      (by decide : ((4 : Int32) == 0) = false),
      (by decide : ((3 : Int32) == 0) = false),
      (by decide : ((0 : Int32) == 0) = true)]
    infer_instance
  · by_cases hs : cfg.stackFrameSize > 0 <;>
      simp only [hv, hs, eq_self, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        (by decide : ((2 : Int32) == 0) = false),
        (by decide : ((4 : Int32) == 0) = false),
        (by decide : ((3 : Int32) == 0) = false),
        (by decide : ((0 : Int32) == 0) = true)] <;>
      infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem translateHelper_cfg_norm (ver : Version) (cfg : AgaveConfig) (writable : Bool)
    (hstd : cfg.enableStackFrameGaps = false ∨ (cfg.stackFrameSize > 0 ∧ Nat.log2 cfg.stackFrameSize = 12)) :
    let vTmpl : Version := if ver.lowerRodataVaddr then .v3 else .v2
    emitX64TranslateHelper ver cfg writable emptyCodeBuf (some 0) =
      emitX64TranslateHelper vTmpl (trCfg vTmpl cfg.enableStackFrameGaps) writable emptyCodeBuf (some 0) := by
  dsimp only
  have h4096_pos : (4096 : Nat) > 0 := by decide
  have h4096_log : Nat.log2 4096 = 12 := by decide
  unfold emitX64TranslateHelper trCfg
  rcases hstd with hg0 | ⟨hpos, hlog⟩
  · cases hv : ver.lowerRodataVaddr <;> cases writable <;>
      simp only [hg0, hv, Version.lowerRodataVaddr, AgaveConfig.forVersion,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · cases hg : cfg.enableStackFrameGaps
    · cases hv : ver.lowerRodataVaddr <;> cases writable <;>
        simp only [hg, hv, Version.lowerRodataVaddr, AgaveConfig.forVersion,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · cases hv : ver.lowerRodataVaddr <;> cases writable <;>
        simp only [hg, hv, hpos, hlog, h4096_pos, h4096_log,
          Version.lowerRodataVaddr, AgaveConfig.forVersion,
          decide_true, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

private theorem translateHelper_shifted (ver : Version) (cfg : AgaveConfig)
    (writable : Bool) (b : CodeBuf) (refTgt : UInt32)
    (hstd : cfg.enableStackFrameGaps = false ∨ (cfg.stackFrameSize > 0 ∧ Nat.log2 cfg.stackFrameSize = 12)) :
    let vTmpl : Version := if ver.lowerRodataVaddr then .v3 else .v2
    let tmpl := mkTrTmpl vTmpl cfg.enableStackFrameGaps writable
    emitX64TranslateHelper ver cfg writable b (some refTgt) =
      ⟨b.bytes ++ tmpl.1, b.pcOffs,
       replayFixups b.bytes.size.toUInt32 (fun _ => refTgt) tmpl.2 b.fixupData⟩ := by
  dsimp only [mkTrTmpl]
  rw [← translateHelper_cfg_norm ver cfg writable hstd]
  cases writable
  · cases hv : ver.lowerRodataVaddr
    · exact (translateHelper_load_shifted_v2 ver cfg b refTgt hv).to_template
    · exact (translateHelper_load_shifted_v3 ver cfg b refTgt hv).to_template
  · exact (translateHelper_store_shifted ver cfg b refTgt).to_template

@[noinline] private def emitX64TranslateHelperSlow (ver : Version) (cfg : AgaveConfig)
    (writable : Bool) (b : CodeBuf) (refreshWinTablesTgt? : Option UInt32) : CodeBuf :=
  let retryTopOff := b.bytes.size
  let helperCtxOff : Int32 := frameOffCtx + 24
  let b := emitPush64 b r11
  let b := emitTest64rr b rcx rcx
  let wrapSkipOff := b.bytes.size
  let b := emitJccRel8 b .e 0
  let b := emitLea64Disp b r11 rcx (-1)
  let b := emitAlu64rr b .add r11 rax
  let wrapOkOff := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitPop64 b r11
  let b := emitAlu32rr b .xor rax rax
  let b := emitRet b
  let wrapDoneOff := b.bytes.size
  let b :=
    let d1 : Int := (wrapDoneOff : Int) - ((wrapSkipOff + 2 : Nat) : Int)
    let d2 : Int := (wrapDoneOff : Int) - ((wrapOkOff + 2 : Nat) : Int)
    b.withBytes fun bytes0 =>
      let bs := bytes0.set! (wrapSkipOff + 1) (Int8.ofInt d1).toUInt8
      bs.set! (wrapOkOff + 1) (Int8.ofInt d2).toUInt8
  let b := emitMov64rm b r11 rsp helperCtxOff
  let emitRegionTry (b : CodeBuf) (tag : Int32) (ptrOff lenOff : Int32) (checkStackGap : Bool) : CodeBuf :=
    let b := emitPush64 b rax
    let b := emitShift64imm b .shr rax 32
    let b := if tag == 0 then emitTest64rr b rax rax else emitAlu64ri32 b .cmp rax tag
    let b := emitPop64 b rax
    let skipOff := b.bytes.size
    let b := emitJccRel8 b .ne 0
    let b := emitPush64 b rax
    let b := emitMov32rr b rax rax
    let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
    let b := emitMov64rm b r11 r11 lenOff
    let b := emitAlu64rr b .sub r11 rcx
    let miss1Off := b.bytes.size
    let b := emitJccRel8 b .b 0
    let b := emitAlu64rr b .cmp rax r11
    let miss2Off := b.bytes.size
    let b := emitJccRel8 b .a 0
    let (b, gapMissOff?) :=
      if checkStackGap && cfg.stackFrameSize > 0 then
        let b := emitPush64 b rax
        let sh := Nat.log2 cfg.stackFrameSize
        let b := emitShift64imm b .shr rax sh.toUInt8
        let b := emitTest64ri32 b rax 1
        let b := emitPop64 b rax
        let goff := b.bytes.size
        let b := emitJccRel8 b .ne 0
        (b, some goff)
      else (b, none)
    let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
    let b := emitMov64rm b r11 r11 ptrOff
    let b := emitAlu64rr b .add rax r11
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitPop64 b r11
    let b := emitRet b
    let missLandOff := b.bytes.size
    let b := emitPop64 b rax
    let b := emitMov64rm b r11 rsp helperCtxOff
    let afterOff := b.bytes.size
    let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
      let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
      buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
    b.withBytes fun bytes0 =>
      let bytes := patchRel8 bytes0 skipOff afterOff
      let bytes := patchRel8 bytes miss1Off missLandOff
      let bytes := patchRel8 bytes miss2Off missLandOff
      match gapMissOff? with
      | some goff => patchRel8 bytes goff missLandOff
      | none => bytes
  let inpPtr := if writable then ctxOffInputWptr else ctxOffInputPtr
  let inpLen := if writable then ctxOffInputWlen else ctxOffInputLen
  let hpPtr  := if writable then ctxOffHeapWptr  else ctxOffHeapPtr
  let hpLen  := if writable then ctxOffHeapWlen  else ctxOffHeapLen
  let stPtr  := if writable then ctxOffStackWptr else ctxOffStackPtr
  let stLen  := if writable then ctxOffStackWlen else ctxOffStackLen
  let b := emitRegionTry b 2 stPtr stLen cfg.enableStackFrameGaps
  let b := emitRegionTry b 4 inpPtr inpLen false
  let b := emitRegionTry b 3 hpPtr hpLen false
  let b :=
    if writable then b
    else if ver.lowerRodataVaddr then
      emitRegionTry b 0 ctxOffRodataPtr ctxOffRodataLen false
    else
      let b := emitPush64 b rax
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataVaddr
      let b := emitAlu64rr b .sub rax r11
      let miss1Off := b.bytes.size
      let b := emitJccRel8 b .b 0
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataLen
      let b := emitAlu64rr b .sub r11 rcx
      let miss2Off := b.bytes.size
      let b := emitJccRel8 b .b 0
      let b := emitAlu64rr b .cmp rax r11
      let miss3Off := b.bytes.size
      let b := emitJccRel8 b .a 0
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataPtr
      let b := emitAlu64rr b .add rax r11
      let b := emitAlu64ri32 b .add rsp 8
      let b := emitPop64 b r11
      let b := emitRet b
      let missLandOff := b.bytes.size
      let b := emitPop64 b rax
      let b := emitMov64rm b r11 rsp helperCtxOff
      let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
        let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
        buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
      b.withBytes fun bytes0 =>
        let bytes := patchRel8 bytes0 miss1Off missLandOff
        let bytes := patchRel8 bytes miss2Off missLandOff
        patchRel8 bytes miss3Off missLandOff
  let extCtxOff : Int32 := helperCtxOff + 32
  let extEntryRspOff : Int32 := frameOffEntryRsp + 56
  let b := emitPush64 b r10
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitMov64rm b r11 rsp extCtxOff
  let b := emitMov64rm b r12 r11 ctxOffExtRegionsCount
  let b := emitTest64rr b r12 r12
  let skipExtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsPtr
  let b := emitTest64rr b r11 r11
  let nullExtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitAlu32rr b .xor r13 r13
  let bsLoopOff := b.bytes.size
  let b := emitAlu64rr b .cmp r13 r12
  let bsDonePatch := b.bytes.size + 2
  let b := emitJccRel32 b .ae 0
  let b := emitMov64rr b r14 r12
  let b := emitAlu64rr b .sub r14 r13
  let b := emitShift64imm b .shr r14 1
  let b := emitAlu64rr b .add r14 r13
  let b := emitMov64rr b r10 r14
  let b := emitShift64imm b .shl r10 5
  let b := emitAlu64rr b .add r10 r11
  let b := emitMov64rm b r10 r10 0
  let b := emitAlu64rr b .cmp rax r10
  let b := emitCmovcc64rr b .b r12 r14
  let b := emitLea64Disp b r14 r14 1
  let b := emitCmovcc64rr b .ae r13 r14
  let bsBackPatch := b.bytes.size + 1
  let b := emitJmpRel32 b 0
  let bsDoneOff := b.bytes.size
  let b := emitTest64rr b r13 r13
  let loZeroPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitAlu64ri32 b .sub r13 1
  let b := emitShift64imm b .shl r13 5
  let b := emitAlu64rr b .add r11 r13
  let b := emitMov64rr b r12 rax
  let b := emitMov64rm b r13 r11 0
  let b := emitAlu64rr b .sub r12 r13
  let belowPatch := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitMov64rm b r13 r11 8
  let b := emitAlu64rr b .sub r13 rcx
  let lenLtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitAlu64rr b .cmp r12 r13
  let offGtPatch := b.bytes.size + 2
  let b := emitJccRel32 b .a 0
  let (b, wrPatches?) :=
    if writable then
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 3
      let b := emitAlu32ri32 b .cmp r13 1
      let hitP := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      let b := emitAlu32ri32 b .cmp r13 2
      let cowP := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      let failP := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, some (hitP, cowP, failP))
    else (b, none)
  let hitOff := b.bytes.size
  let b := emitMov64rm b rax r11 16
  let b := emitAlu64rr b .add rax r12
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitRet b
  let failOff := b.bytes.size
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r10
  let b := emitPop64 b r11
  let b := emitAlu32rr b .xor rax rax
  let b := emitRet b
  let (b, cowInfo?) :=
    if writable then
      let cowOff := b.bytes.size
      let b := emitMov64rm b r13 rsp extCtxOff
      let b := emitMov64rm b r14 r13 ctxOffSyscallTramp
      let b := emitAlu32rr (emitJccRel8 (emitTest64rr b x64Cu x64Cu) .ge 3) .xor r14 r14
      let b := emitTest64rr b r14 r14
      let cowNullPatch := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      let b := emitPush64 b rax
      let b := emitPush64 b rcx
      let b := emitPush64 b rdx
      let b := emitPush64 b rsi
      let b := emitPush64 b rdi
      let b := emitPush64 b r8
      let b := emitPush64 b r9
      let b := emitMov64rr b rdi r13
      let b := emitMov64mr b rdi ctxOffCu x64Cu
      let b := emitMov64mr b rdi ctxOffFaultVaddr rax
      let b := emitMov32mr b rdi ctxOffFaultLen rcx
      let b := emitMov32mi b rdi ctxOffFaultKind faultKindStoreAv.toUInt32
      let b := emitMov32mi b rdi ctxOffExitCode 0
      let b := emitPush64 (emitMovqGprFromXmm b rax 5) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 6) rax
      let b := emitCallReg b r14
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 6 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 5 rax
      let b := emitMov64rm b x64Cu r13 ctxOffCu
      let b := emitMov32rm b rax r13 ctxOffExitCode
      let b := emitTest32rr b rax rax
      let cowErrPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      let b :=
        match refreshWinTablesTgt? with
        | some refTgt =>
          let b := emitMov64rr b rdi r13
          let b := emitMov64rm b rsi rsp (extEntryRspOff + 56)
          emitCallFixup b refTgt
        | none => b
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let b := emitPop64 b r14
      let b := emitPop64 b r13
      let b := emitPop64 b r12
      let b := emitPop64 b r10
      let b := emitPop64 b r11
      let cowRetryPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      let cowFailPopOff := b.bytes.size
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let cowFailJmpPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      let growCheckOff := b.bytes.size
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 6
      let growCowPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      let growFailPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, some (cowOff, cowNullPatch, cowErrPatch, cowRetryPatch, cowFailPopOff, cowFailJmpPatch,
                growCheckOff, growCowPatch, growFailPatch))
    else
      let cowOff := b.bytes.size
      let b := emitMov64rm b r13 rsp extCtxOff
      let b := emitMov64rm b r14 r13 ctxOffSyscallTramp
      let b := emitTest64rr b r14 r14
      let cowNullPatch := b.bytes.size + 2
      let b := emitJccRel32 b .e 0
      let b := emitPush64 b rax
      let b := emitPush64 b rcx
      let b := emitPush64 b rdx
      let b := emitPush64 b rsi
      let b := emitPush64 b rdi
      let b := emitPush64 b r8
      let b := emitPush64 b r9
      let b := emitMov64rr b rdi r13
      let b := emitMov64mr b rdi ctxOffCu x64Cu
      let b := emitMov64mr b rdi ctxOffFaultVaddr rax
      let b := emitMov32mr b rdi ctxOffFaultLen rcx
      let b := emitMov32mi b rdi ctxOffFaultKind faultKindLoadAv.toUInt32
      let b := emitMov32mi b rdi ctxOffExitCode 0
      let b := emitPush64 (emitMovqGprFromXmm b rax 0) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 1) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 2) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 3) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 4) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 5) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 6) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 7) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 8) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 9) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 10) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 11) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 12) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 13) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 14) rax
      let b := emitPush64 (emitMovqGprFromXmm b rax 15) rax
      let b := emitCallReg b r14
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 15 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 14 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 13 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 12 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 11 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 10 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 9 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 8 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 7 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 6 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 5 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 4 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 3 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 2 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 1 rax
      let b := emitMovqXmmFromGpr (emitPop64 b rax) 0 rax
      let b := emitMov64rm b x64Cu r13 ctxOffCu
      let b := emitMov32rm b rax r13 ctxOffExitCode
      let b := emitTest32rr b rax rax
      let cowErrPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      let b :=
        match refreshWinTablesTgt? with
        | some refTgt =>
          let b := emitMov64rr b rdi r13
          let b := emitMov64rm b rsi rsp (extEntryRspOff + 56)
          emitCallFixup b refTgt
        | none => b
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let b := emitPop64 b r14
      let b := emitPop64 b r13
      let b := emitPop64 b r12
      let b := emitPop64 b r10
      let b := emitPop64 b r11
      let cowRetryPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      let cowFailPopOff := b.bytes.size
      let b := emitPop64 b r9
      let b := emitPop64 b r8
      let b := emitPop64 b rdi
      let b := emitPop64 b rsi
      let b := emitPop64 b rdx
      let b := emitPop64 b rcx
      let b := emitPop64 b rax
      let cowFailJmpPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      let growCheckOff := b.bytes.size
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 8
      let growCowPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      let growFailPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, some (cowOff, cowNullPatch, cowErrPatch, cowRetryPatch, cowFailPopOff, cowFailJmpPatch,
                growCheckOff, growCowPatch, growFailPatch))
  b.withBytes fun bytes0 =>
    let bytes := patchRel32At bytes0 skipExtPatch failOff
    let bytes := patchRel32At bytes nullExtPatch failOff
    let bytes := patchRel32At bytes bsDonePatch bsDoneOff
    let bytes := patchRel32At bytes bsBackPatch bsLoopOff
    let bytes := patchRel32At bytes loZeroPatch failOff
    let bytes := patchRel32At bytes belowPatch failOff
    let bytes := match wrPatches?, cowInfo? with
      | some (hitP, cowP, failP),
        some (cowOff, cowNullP, cowErrP, cowRetryP, cowFailPopOff, cowFailJmpP,
              growCheckOff, growCowP, growFailP) =>
        let bytes := patchRel32At bytes lenLtPatch growCheckOff
        let bytes := patchRel32At bytes offGtPatch growCheckOff
        let bytes := patchRel32At bytes growCowP cowOff
        let bytes := patchRel32At bytes growFailP failOff
        let bytes := patchRel32At bytes hitP hitOff
        let bytes := patchRel32At bytes cowP cowOff
        let bytes := patchRel32At bytes failP failOff
        let bytes := patchRel32At bytes cowNullP failOff
        let bytes := patchRel32At bytes cowErrP cowFailPopOff
        let bytes := patchRel32At bytes cowRetryP retryTopOff
        patchRel32At bytes cowFailJmpP failOff
      | none,
        some (cowOff, cowNullP, cowErrP, cowRetryP, cowFailPopOff, cowFailJmpP,
              growCheckOff, growCowP, growFailP) =>
        let bytes := patchRel32At bytes lenLtPatch growCheckOff
        let bytes := patchRel32At bytes offGtPatch growCheckOff
        let bytes := patchRel32At bytes growCowP cowOff
        let bytes := patchRel32At bytes growFailP failOff
        let bytes := patchRel32At bytes cowNullP failOff
        let bytes := patchRel32At bytes cowErrP cowFailPopOff
        let bytes := patchRel32At bytes cowRetryP retryTopOff
        patchRel32At bytes cowFailJmpP failOff
      | _, _ =>
        let bytes := patchRel32At bytes lenLtPatch failOff
        patchRel32At bytes offGtPatch failOff
    bytes

private def emitX64TranslateHelperFast (ver : Version) (cfg : AgaveConfig) (writable : Bool)
    (b : CodeBuf) (refreshWinTablesTgt? : Option UInt32) : CodeBuf :=
  match refreshWinTablesTgt? with
  | some refTgt =>
    if !cfg.enableStackFrameGaps || (decide (cfg.stackFrameSize > 0) && Nat.log2 cfg.stackFrameSize == 12) then
      let tmpl :=
        if ver.lowerRodataVaddr then
          if cfg.enableStackFrameGaps then
            if writable then trTmpl111 else trTmpl110
          else
            if writable then trTmpl101 else trTmpl100
        else
          if cfg.enableStackFrameGaps then
            if writable then trTmpl011 else trTmpl010
          else
            if writable then trTmpl001 else trTmpl000
      match b with
      | ⟨bytes, pcOffs, fixups⟩ =>
        let base := bytes.size.toUInt32
        ⟨bytes ++ tmpl.1, pcOffs, replayFixups base (fun _ => refTgt) tmpl.2 fixups⟩
    else emitX64TranslateHelperSlow ver cfg writable b (some refTgt)
  | none => emitX64TranslateHelperSlow ver cfg writable b none

@[csimp] theorem emitX64TranslateHelper_eq_fast :
    @emitX64TranslateHelper = @emitX64TranslateHelperFast := by
  funext ver cfg writable b refresh?
  unfold emitX64TranslateHelperFast
  cases refresh? with
  | none => rfl
  | some refTgt =>
    dsimp only
    by_cases hc : (!cfg.enableStackFrameGaps || (decide (cfg.stackFrameSize > 0) && Nat.log2 cfg.stackFrameSize == 12)) = true
    · simp only [hc, ↓reduceIte]
      have hstd : cfg.enableStackFrameGaps = false ∨ (cfg.stackFrameSize > 0 ∧ Nat.log2 cfg.stackFrameSize = 12) := by
        rcases Bool.or_eq_true_iff.mp hc with h1 | h2
        · left; simpa using h1
        · right
          rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
          exact ⟨of_decide_eq_true ha, beq_iff_eq.mp hb⟩
      rw [translateHelper_shifted ver cfg writable b refTgt hstd]
      cases b
      cases hv : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;> cases writable <;>
        simp [hv, hg, trTmpl000, trTmpl001, trTmpl010, trTmpl011, trTmpl100, trTmpl101, trTmpl110, trTmpl111]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl

#trjitt_verify_axioms emitX64TranslateHelper_eq_fast

end RuntimeTemplates

end Trjitt.Backend.X64EmitOps

