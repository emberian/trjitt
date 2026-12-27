import Trjitt.Backend.Arm64EmitCore

namespace Trjitt.Backend.Arm64Emit

open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Emit.Arm64Encoder Trjitt.Tactics.FrameSpec

/-- Apply the bias once per reconstructed pointer. Calls advance the
    pinned pointer and r10 by the same stride, returns restore both. -/
@[inline] def biasFrame (b : CodeBuf) (fixed : Bool) : CodeBuf :=
  if fixed then b.emitArm64Word (encodeSubImm64 xFrameTop xFrameTop 1#12 1#1)
  else b

/-- Use the unsigned addressing mode for naturally aligned fixed offsets
    and aligned manual offsets above the signed imm9 range. -/
inductive FrameAddr where
  | signed (v : Int16)
  | scaled (d : Nat)

@[inline] def frameAddr (fixed : Bool) (w : MemWidth) (off : Int16) : FrameAddr :=
  if fixed then
    let v := off.toInt + 4096
    if 0 ≤ v && v.toNat % memWidthScale w == 0 then .scaled v.toNat
    else .signed (Int16.ofInt v)
  else if 255 < off.toInt && off.toInt.toNat % memWidthScale w == 0 then
    .scaled off.toInt.toNat
  else .signed off

theorem frameAddr_scaled (w : MemWidth) (off : Int16) (hi : 255 < off.toInt)
    (aligned : off.toInt.toNat % memWidthScale w = 0) :
    frameAddr false w off = .scaled off.toInt.toNat := by
  have ok : (decide (255 < off.toInt) && off.toInt.toNat % memWidthScale w == 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hi, aligned⟩
  simp only [frameAddr, Bool.false_eq_true, ↓reduceIte, ok]

#trjitt_verify_axioms frameAddr_scaled

/-- A selected pair has one common base and ascending register order in
    memory, even if the instructions appear in descending order. -/
structure Pair64 where
  load : Bool
  rn : BitVec 5
  lo : Reg
  hi : Reg
  d : Nat

def Pair64.word (p : Pair64) : BitVec 32 :=
  let imm := BitVec.ofInt 7 (Int.ofNat (p.d / 8))
  if p.load then encodeLdp64Signed (gprOf p.lo) (gprOf p.hi) p.rn imm
  else encodeStp64Signed (gprOf p.lo) (gprOf p.hi) p.rn imm

@[inline] def adjacent64 (load : Bool) (rn : BitVec 5) (r s : Reg) (a b : Int) : Option Pair64 :=
  let low := min a b
  if (load && r == s) || low < 0 || low > 504 || low % 8 != 0 then none
  else if a + 8 == b then some ⟨load, rn, r, s, low.toNat⟩
  else if b + 8 == a then some ⟨load, rn, s, r, low.toNat⟩
  else none

/-- Only inspect a second scalar within the same guarded slice. The
    original slots are still used by deopt, OOC, and indirect entry. -/
def selectPair64 (ir : PackedIrProg) (fixed : Bool) (pc stop : Nat) (op : IrOpView) : Option Pair64 :=
  if pc + 1 ≥ stop then none else
  match op with
  | .fastFrameLoad .b8 r a =>
    if !fixed then none else
    match ir.getSlot (pc + 1) with
    | .fastFrameLoad .b8 s b => adjacent64 true xFrameTop r s (a.toInt + 4096) (b.toInt + 4096)
    | _ => none
  | .fastFrameStoreReg .b8 r a =>
    if !fixed then none else
    match ir.getSlot (pc + 1) with
    | .fastFrameStoreReg .b8 s b => adjacent64 false xFrameTop r s (a.toInt + 4096) (b.toInt + 4096)
    | _ => none
  | .fastWinLoad ws .b8 r base _ a =>
    match ir.getSlot (pc + 1) with
    | .fastWinLoad wt .b8 s base' _ b =>
      if ws == wt && base == base' && r != base then
        adjacent64 true (winRegOf ws) r s a.toNat b.toNat
      else none
    | _ => none
  | .fastWinStoreReg ws .b8 base r _ a =>
    match ir.getSlot (pc + 1) with
    | .fastWinStoreReg wt .b8 base' s _ b =>
      if ws == wt && base == base' then
        adjacent64 false (winRegOf ws) r s a.toNat b.toNat
      else none
    | _ => none
  | _ => none

@[inline] def zeroTest (cond : JmpCond) (imm : Int32) : Bool :=
  imm == 0 && (cond == .eq || cond == .ne)

def emitZeroBranch (b : CodeBuf) (is32 ne : Bool) (rt : BitVec 5) (tgt : UInt32) (near : Bool) : CodeBuf :=
  if is32 then
    if near then
      if ne then emitFixupWord b (encodeCbnz32 rt 0#19) tgt 7
      else emitFixupWord b (encodeCbz32 rt 0#19) tgt 6
    else
      emitBToTarget (b.emitArm64Word (if ne then encodeCbz32 rt 2#19 else encodeCbnz32 rt 2#19)) tgt
  else if ne then emitCbnzToTarget b rt tgt near
  else emitCbzToTarget b rt tgt near

/-- TBZ/TBNZ on bit zero. Both 32- and 64-bit AND use the same encoding. -/
def encodeTestBit0 (ne : Bool) (rt : BitVec 5) (imm : BitVec 14) : BitVec 32 :=
  (if ne then 0x37000000#32 else 0x36000000#32) ||| (imm.setWidth 32 <<< 5) ||| rt.setWidth 32

def emitBitBranch (b : CodeBuf) (ne : Bool) (rt : BitVec 5) (tgt : UInt32) (near : Bool) : CodeBuf :=
  if near then emitFixupWord b (encodeTestBit0 ne rt 0#14) tgt (if ne then 9 else 8)
  else emitBToTarget (b.emitArm64Word (encodeTestBit0 (!ne) rt 2#14)) tgt

@[simp] theorem emitZeroBranch_size (b : CodeBuf) (is32 ne : Bool) (rt : BitVec 5)
    (tgt : UInt32) (near : Bool) :
    (emitZeroBranch b is32 ne rt tgt near).bytes.size = b.bytes.size + 4 * measureBcondWords near := by
  cases is32 <;> cases near <;> cases ne <;> simp [emitZeroBranch, measureBcondWords]

@[simp] theorem emitBitBranch_size (b : CodeBuf) (ne : Bool) (rt : BitVec 5)
    (tgt : UInt32) (near : Bool) :
    (emitBitBranch b ne rt tgt near).bytes.size = b.bytes.size + 4 * measureBcondWords near := by
  cases near <;> simp [emitBitBranch, measureBcondWords]

#trjitt_verify_axioms selectPair64
#trjitt_verify_axioms emitZeroBranch_size
#trjitt_verify_axioms emitBitBranch_size

end Trjitt.Backend.Arm64Emit
