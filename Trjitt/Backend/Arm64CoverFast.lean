import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize
import Trjitt.Backend.Arm64FastFinalize

/-!
# The ARM64 checks, as the compiler runs them

The checks of `Arm64Cover` look for cached windows in the whole program at every pair, and emit the program once more to look at its branches. `...W` takes the
first answer as an argument, and `tryCode` checks the buffer it then returns. `targetBytes_eq`: together they write the bytes of `compileArm64Target`.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp
open Trjitt.Backend.X64CoverCheck (walkAll wholeAll)
open Trjitt.Backend.X64ColdBroke (coldTakes)
open Trjitt.Backend.X64ColdMacro
open Trjitt.Backend.X64PlannerCover (planIn)

namespace Trjitt.Backend.Arm64TargetCompile

open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Cold Trjitt.Backend.Arm64CoverCheck

def pairInsnsW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winLoadPair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 t base off _ =>
      if t == r2 && (r1 != base && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && w)) then
        some (.ldx .b8 r1 base (Int16.ofInt (off.toInt - 8)), .ldx .b8 r2 base off) else none
    | _ => none
  | _ => none

def pairToksW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match pairInsnsW w p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

def storePairInsnsW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winStorePair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base t off _ =>
      if t == r2 && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && w) then
        some (.stx .b8 base r1 (Int16.ofInt (off.toInt - 8)), .stx .b8 base r2 off) else none
    | _ => none
  | _ => none

def storePairToksW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match storePairInsnsW w p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

def pairAtBW (w : Bool) (p : PackedIrProg) (pc : Nat) : Bool := (pairInsnsW w p pc).isSome || (storePairInsnsW w p pc).isSome

def macroToksW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (List Token) := (fixedToks p pc).or ((pairToksW w p pc).or (storePairToksW w p pc))

def wholeBW (w : Bool) (ir : PackedIrProg) (e q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || match macroToksW w ir q with
    | some toks => decide (q + toks.length ≤ e)
    | none => false

def wholeAllW (w : Bool) (ir : PackedIrProg) (e : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => wholeBW w ir e pc && wholeAllW w ir e n (pc + 1)

def coldBW (w : Bool) (ir : PackedIrProg) (q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || ((macroToksW w ir q).isSome || (fusedTok ir q).isSome)

section
variable {ir : PackedIrProg}

theorem wholeAllW_eq (e : Nat) : ∀ n pc, wholeAllW (windowlessB ir) ir e n pc = wholeAll ir e n pc
  | 0, _ => rfl
  | n + 1, pc => by unfold wholeAllW wholeAll; rw [wholeAllW_eq e n]; rfl

end

def coldAllW (w : Bool) (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => coldBW w ir pc && coldAllW w ir n (pc + 1)

def sliceW (w : Bool) (ir : PackedIrProg) (sl : MachSlice) : Bool :=
  let gs := guardsOf sl.kind
  let a := sl.startPc.toNat
  let z := sl.endPc.toNat
  if gs.isEmpty then walkAll ir (fun _ => slotB ir.cfg.stackFrameSize) z (z - a + 1) a
  else walkAll ir (heldB ir gs z) z (z - a + 1) a && (gs.all (fun g => decide (g.baseReg.toNat < 11) && decide (0 < g.span.toNat)) &&
    ((match gs with | [g, h] => winRegOf g.winSlot != winRegOf h.winSlot | _ => true) && (coldTakes ir a z 0 && (linearDeoptEnd ir a z == z && wholeAllW w ir z (z - a) a))))

def blockW (w : Bool) (ir : PackedIrProg) (plan : MachPlan) (edges : Array WindowEdges.Entry) (i : Nat) : Bool :=
  (List.range plan.blocks[i]!.slices.size).all fun k => sliceW w ir (edgeSlice plan edges i k)

def servedW (w : Bool) (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  brokeB ir plan i || (decide (1 < c) && !isPureSingleSlotBlock ir s e && coldAllW w ir (e - s) s && coldTakes ir s e c)

/-- The rejected blocks. -/
def badW (ir : PackedIrProg) (plan : MachPlan) : List Nat :=
  let w := windowlessB ir
  let edges := WindowEdges.plan ir plan.blocks
  (List.range plan.blocks.size).filter fun i => !(blockW w ir plan edges i && servedW w ir plan i)

theorem coldAllW_eq (ir : PackedIrProg) : ∀ n pc, coldAllW (windowlessB ir) ir n pc = X64CoverCheck.coldAll ir n pc
  | 0, _ => rfl
  | n + 1, pc => by unfold coldAllW X64CoverCheck.coldAll; rw [coldAllW_eq ir n]; rfl

theorem sliceW_eq (ir : PackedIrProg) : sliceW (windowlessB ir) ir = sliceB ir := by
  funext sl; unfold sliceW sliceB; simp only [wholeAllW_eq]; rfl

theorem blockW_eq (ir : PackedIrProg) (plan : MachPlan) (edges : Array WindowEdges.Entry) : blockW (windowlessB ir) ir plan edges = blockB ir plan edges := by
  funext i; unfold blockW blockB; rw [sliceW_eq]

theorem servedW_eq (ir : PackedIrProg) (plan : MachPlan) : servedW (windowlessB ir) ir plan = servedB ir plan := by
  funext i; unfold servedW servedB coldB; simp only [coldAllW_eq]

theorem badW_eq (ir : PackedIrProg) (plan : MachPlan) : badW ir plan = rejectedBlocks ir plan := by
  unfold badW rejectedBlocks; simp only [blockW_eq, servedW_eq]

theorem all_and_filter {α : Type} (l : List α) (p q : α → Bool) : (l.all p && l.all q) = (l.filter fun a => !(p a && q a)).isEmpty := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all

/-- The check of the plan alone, from the list of rejected blocks. -/
def planOk (ir : PackedIrProg) (plan : MachPlan) (bad : List Nat) : Bool :=
  bad.isEmpty && (!(ir.getSlot ir.entryPc == .empty) && (!decide (CallxLive ir plan) || tableB ir plan) && middleB ir plan)

theorem fastB_eq (ir : PackedIrProg) (plan : MachPlan) :
    fastB ir plan = (planOk ir plan (rejectedBlocks ir plan) && outputOk ir plan (compileArm64Body ir plan)) := by
  unfold fastB arm64CoverB planB stepperB outputB planOk rejectedBlocks
  rw [← all_and_filter]
  dsimp only
  cases (List.range plan.blocks.size).all (blockB ir plan (WindowEdges.plan ir plan.blocks)) <;>
    cases (List.range plan.blocks.size).all (servedB ir plan) <;>
    cases (!(ir.getSlot ir.entryPc == .empty) && (!decide (CallxLive ir plan) || tableB ir plan)) <;>
    cases middleB ir plan <;> cases outputOk ir plan (compileArm64Body ir plan) <;> rfl

/-- The code of a covered program, and the rejected blocks of any other. -/
def tryCode (ir : PackedIrProg) (plan : MachPlan) : Except (List Nat) ByteArray :=
  let bad := badW ir plan
  if planOk ir plan bad then
    let out := compileArm64Body ir plan
    if outputOk ir plan out then .ok (FastFinalize.applyArm64FixupsFast out.1 out.2) else .error bad
  else .error bad

/-- `writeRejected`, given the blocks. -/
def writeBad (ir : PackedIrProg) (plan : MachPlan) (bad : List Nat) : PackedIrProg :=
  lowerIr ir true fun pc => bad.any fun i => decide (plan.blocks[i]!.startPc.toNat ≤ pc) && decide (pc < plan.blocks[i]!.endPc.toNat)

theorem tryCode_eq (ir : PackedIrProg) (plan : MachPlan) :
    tryCode ir plan = if fastB ir plan then .ok (compileArm64 ir plan).code else .error (rejectedBlocks ir plan) := by
  rw [fastB_eq, FastFinalize.compileArm64Bytes_eq_fast]
  unfold tryCode FastFinalize.compileArm64BytesFast
  rw [badW_eq]
  dsimp only
  cases planOk ir plan (rejectedBlocks ir plan) <;> cases outputOk ir plan (compileArm64Body ir plan) <;> rfl

def writtenCode (order : Array UInt32) : Nat → PackedIrProg → Option ByteArray
  | 0, _ => none
  | n + 1, ir => let plan := planIn order ir; match tryCode ir plan with
    | .ok code => some code
    | .error bad => writtenCode order n (writeBad ir plan bad)

theorem writtenCode_eq (order : Array UInt32) : ∀ n ir, writtenCode order n ir = (written order n ir).map fun q => (compileArm64 q (planIn order q)).code
  | 0, _ => rfl
  | n + 1, ir => by
    unfold writtenCode written
    dsimp only
    rw [tryCode_eq]
    cases fastB ir (planIn order ir) with
    | true => rfl
    | false => exact writtenCode_eq order n _

/-- `compileLaid`, without the maps nobody asked for. -/
def targetBytes (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  match tryCode ir plan with
  | .ok code => code
  | .error bad => match writtenCode order 4 (writeBad ir plan bad) with
    | some code => code
    | none => match recover ir with
      | some b => FastFinalize.compileArm64BytesFast b (planIn order b)
      | none => FastFinalize.compileArm64BytesFast ir plan

theorem targetBytes_eq (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : targetBytes order ir plan = (compileLaid order ir plan).code := by
  unfold targetBytes compileLaid
  rw [tryCode_eq]
  cases fastB ir plan with
  | true => rfl
  | false =>
    show (match writtenCode order 4 (writeRejected ir plan) with | some code => code | none => _) = _
    rw [writtenCode_eq]
    cases written order 4 (writeRejected ir plan) with
    | some q => rfl
    | none => cases recover ir <;> exact (FastFinalize.compileArm64Bytes_eq_fast _ _).symm

#trjitt_verify_axioms targetBytes_eq

end Trjitt.Backend.Arm64TargetCompile
