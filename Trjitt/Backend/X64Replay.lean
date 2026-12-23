import Trjitt.Backend.ColdOp

/-!
# Which blocks the shared stepper may replay

The optimizer fuses instructions into one slot and leaves the others in the slots behind it. The shared stepper runs the instructions one at
a time, so it may have a block only if those slots still hold them and running them does what the fused slot does, to every register. `replays`
decides that. For a block it refuses the emitter writes a native copy. Paired window accesses and the comparison of two keys are not looked at.
-/

namespace Trjitt.Backend.ColdOp

open Trjitt.Sbpf Trjitt.Ir

/-- A slot that is one instruction to the guest: not a fused compare-and-branch, not a macro. -/
def unitSlot : IrOpView → Bool
  | .fusedCmpBranch .. | .macroOp .. => false
  | _ => true

end Trjitt.Backend.ColdOp

namespace Trjitt.Backend.X64ColdMacro

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.ColdOp

/-- The instruction whose immediate is a shift by `64 - a`. -/
abbrev up (a : UInt32) : Int32 := Int32.ofUInt32 (64 - a)

/-- Slot `q` is this instruction. -/
def isImm (p : PackedIrProg) (q : Nat) (op : AluOp) (d : Reg) (imm : Int32) : Bool :=
  match p.getSlot q with
  | .alu64Imm op' d' imm' => decide (op' = op) && (decide (d' = d) && decide (imm' = imm))
  | _ => false

/-- The fixed-price macros of one register whose tail slots are intact, with the instructions they are. -/
def macroInsns (p : PackedIrProg) (pc : Nat) : List Insn :=
  match p.getSlot pc with
  | .macroOp .leaImm64 2 2 2 d s _ _ a _ => if isImm p (pc + 1) .add d (Int32.ofUInt32 a) then [.alu64Reg .mov d s, .alu64Imm .add d (Int32.ofUInt32 a)] else []
  | .macroOp .zextShift64 2 2 2 d s _ _ a _ =>
    if d == s && isImm p (pc + 1) .rsh d (up a) then [.alu64Imm .lsh d (up a), .alu64Imm .rsh d (up a)] else []
  | .macroOp .zextShift64 3 3 3 d s _ _ a _ =>
    if isImm p (pc + 1) .lsh d (up a) && isImm p (pc + 2) .rsh d (up a) then
      [.alu64Reg .mov d s, .alu64Imm .lsh d (up a), .alu64Imm .rsh d (up a)] else []
  | .macroOp .sextShift64 2 2 2 d s _ _ a _ =>
    if (a == 8 || a == 16 || a == 32) && (d == s && isImm p (pc + 1) .arsh d (up a)) then
      [.alu64Imm .lsh d (up a), .alu64Imm .arsh d (up a)] else []
  | .macroOp .sextShift64 3 3 3 d s _ _ a _ =>
    if (a == 8 || a == 16 || a == 32) && (isImm p (pc + 1) .lsh d (up a) && isImm p (pc + 2) .arsh d (up a)) then
      [.alu64Reg .mov d s, .alu64Imm .lsh d (up a), .alu64Imm .arsh d (up a)] else []
  | .macroOp .ubfx64 3 3 3 d s _ _ a w =>
    if decide (a.toNat < 64) && (decide (w.toNat < 32) && (isImm p (pc + 1) .rsh d (Int32.ofUInt32 a) &&
        isImm p (pc + 2) .and d (Int32.ofUInt32 ((1 <<< w) - 1)))) then
      [.alu64Reg .mov d s, .alu64Imm .rsh d (Int32.ofUInt32 a), .alu64Imm .and d (Int32.ofUInt32 ((1 <<< w) - 1))] else []
  | .macroOp .ubfx64 2 2 2 d s _ _ a w =>
    if d == s && (decide (a.toNat < 64) && (decide (w.toNat < 32) && isImm p (pc + 1) .and d (Int32.ofUInt32 ((1 <<< w) - 1)))) then
      [.alu64Imm .rsh d (Int32.ofUInt32 a), .alu64Imm .and d (Int32.ofUInt32 ((1 <<< w) - 1))] else []
  | .macroOp .constUdiv64 1 1 1 d _ _ _ a b =>
    if (a &&& 2 != 0) == p.version.enablePqr && b != 0 then [.alu64Imm (if a &&& 1 == 1 then .mod else .div) d (Int32.ofUInt32 b)] else []
  | .macroOp .constUdiv32 1 1 1 d _ _ _ a b => if b != 0 then [.alu32Imm (if a &&& 1 == 1 then .mod else .div) d (Int32.ofUInt32 b)] else []
  | _ => []

/-- The words of such a macro, when its instructions have words. -/
def fixedToks (p : PackedIrProg) (pc : Nat) : Option (List (UInt64 × Option UInt64)) :=
  if (macroInsns p pc).isEmpty then none else (macroInsns p pc).mapM (encodeColdInsn p.version)

/-- The arithmetic half of a fused slot, or none for the test `and`. -/
def fusedInsn (w32 isImm : Bool) (op : AluOp) (d s : Reg) (imm : Int32) : Insn :=
  if w32 then (if isImm then .alu32Imm op d imm else .alu32Reg op d s) else (if isImm then .alu64Imm op d imm else .alu64Reg op d s)

/-- The word of a fused slot in front of its branch. -/
def fusedTok (p : PackedIrProg) (pc : Nat) : Option (UInt64 × Option UInt64) :=
  match p.getSlot pc with
  | .fusedCmpBranch w32 isImm op _ d s _ imm _ =>
    match p.getSlot (pc + 1) with
    | .jcc64Imm .. | .jcc32Imm .. => if fusedWritesDst op then encodeColdInsn p.version (fusedInsn w32 isImm op d s imm) else some (packColdWord coldOpcNop 0 0 0 0, none)
    | _ => none
  | _ => none

/-- The slots `[pc, pc + n)` are single instructions. -/
def unitSlots (p : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => unitSlot (p.getSlot pc) && unitSlots p n (pc + 1)

/-- `unitSlots` from the tags alone. -/
def unitSlotsFast (p : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc =>
    if 16 * pc + 16 ≤ p.slots.size then IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc)) < 28 && unitSlotsFast p n (pc + 1)
    else unitSlotsFast p n (pc + 1)

theorem unit_tag (lo hi : UInt64) : unitSlot (IrOpView.decodeSlot lo hi) = decide (IrOpView.byte0 lo < 28) := by
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = t
  split <;> first | rfl | grind [unitSlot]

@[csimp] theorem unitSlots_eq_fast : @unitSlots = @unitSlotsFast := by
  funext p n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext pc
    rw [unitSlots, unitSlotsFast, ih]
    unfold PackedIrProg.getSlot
    rw [PackedIrProg.getSlotRaw_eq_fast]
    unfold PackedIrProg.getSlotRawFast
    dsimp only
    split
    · dsimp only; rw [unit_tag]
    · rfl

/-- What the slot at `pc` asks: a fused comparison has its branch behind it, a macro is its instructions, and nothing hides behind an `lddw`. -/
def replaysAt (p : PackedIrProg) (pc : Nat) : Bool := match p.getSlot pc with
  | .fusedCmpBranch .. => (fusedTok p pc).isSome
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. => true
  | .macroOp .. => (fixedToks p pc).isSome
  | .lddw .. => unitSlot (p.getSlot (pc + 1))
  | _ => true

/-- Over the operations from `pc` on, in front of `e`. -/
def replaysFrom (p : PackedIrProg) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => e ≤ pc || (replaysAt p pc && replaysFrom p e n (pc + (p.getSlot pc).slotStride))

/-- **The shared stepper may replay the slots `[s, e)`.** A block of single instructions costs one look at each tag. -/
def replays (p : PackedIrProg) (s e : Nat) : Bool := unitSlots p (e - s) s || replaysFrom p e (e - s + 1) s

#trjitt_verify_axioms unitSlots_eq_fast

end Trjitt.Backend.X64ColdMacro
