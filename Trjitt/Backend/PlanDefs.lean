import Trjitt.Ir.Lower
import Trjitt.Ir.OpClass
import Trjitt.Ir.TargetIrWf
import Trjitt.Ir.FastFrontend
import Trjitt.Backend.ColdStepperProofs
import Trjitt.Backend.X64Replay
import Trjitt.Backend.MachPlan

/-!
# What both backends compute from a plan

The plan of the production compiler, the words the shared stepper replays, and the tests of a slice's guards. No target enters, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.ColdOp

namespace Trjitt.Backend.TargetCfgSim

/-- Canonical 4-byte fixup record stored in `CodeBuf.fixups`: `(patchByteOff, targetId, kind)`. -/
abbrev Fixup := UInt32 × UInt32 × UInt8

end Trjitt.Backend.TargetCfgSim

namespace Trjitt.Backend

open Trjitt.Backend.TargetCfgSim

/-- **An indirect call can run**: the program has one, and the planner's walk from the entry met it. When all are dead code the planner
    prunes, and the call table has no entry for the blocks it drops. -/
def CallxLive (ir : PackedIrProg) (plan : MachPlan) : Prop :=
  plan.hasCallReg = true ∧ Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir) = none

instance (ir : PackedIrProg) (plan : MachPlan) : Decidable (CallxLive ir plan) := inferInstanceAs (Decidable (_ ∧ _))

end Trjitt.Backend

namespace Trjitt.Backend.FrameGuest

open Trjitt.Backend.TargetCfgSim Trjitt.Backend

/-- The access at displacement `off` of width `mw` lies in the frame below `r10`. This is the
    condition under which the optimizer selects a fast-frame op on versions with fixed frames. -/
def frameFits (F : Nat) (mw : MemWidth) (off : Int16) : Bool :=
  decide (-(F : Int) ≤ off.toInt) && decide (off.toInt + mw.bytes.toNat ≤ 0)

end Trjitt.Backend.FrameGuest

namespace Trjitt.Backend.X64ColdMacro

open Trjitt.Backend.TargetCfgSim Trjitt.Backend Trjitt.Backend.FrameGuest

/-- `Windowless`. -/
def windowlessB (p : PackedIrProg) : Bool :=
  (List.range p.numSlots).all fun q => match p.getSlot q with
    | .checkedWindow .. => false
    | _ => true


/-- The two loads of a `winLoadPair64` in a program that caches no window. The first must not write the base of the second. -/
def pairInsns (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winLoadPair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 t base off _ =>
      if t == r2 && (r1 != base && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && windowlessB p)) then
        some (.ldx .b8 r1 base (Int16.ofInt (off.toInt - 8)), .ldx .b8 r2 base off) else none
    | _ => none
  | _ => none

/-- Their words. -/
def pairToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match pairInsns p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

/-- The two stores of a `winStorePair64` in a program that caches no window. -/
def storePairInsns (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winStorePair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base t off _ =>
      if t == r2 && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && windowlessB p) then
        some (.stx .b8 base r1 (Int16.ofInt (off.toInt - 8)), .stx .b8 base r2 off) else none
    | _ => none
  | _ => none

/-- Their words. -/
def storePairToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match storePairInsns p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

/-- Whether slot `pc` is such a pair. -/
def pairAtB (p : PackedIrProg) (pc : Nat) : Bool := (pairInsns p pc).isSome || (storePairInsns p pc).isSome

/-- The words of a macro. -/
def macroToks (p : PackedIrProg) (pc : Nat) : Option (List Token) := (fixedToks p pc).or ((pairToks p pc).or (storePairToks p pc))

end Trjitt.Backend.X64ColdMacro

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Backend.TargetCfgSim Trjitt.Backend Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro

/-- An unsigned division by a constant other than zero, which cannot trap. -/
def udivOk (a : AluOp) (imm : Int32) : Bool := (a == .div || a == .mod) && imm != 0

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.X64ColdBroke

open Trjitt.Backend.TargetCfgSim Trjitt.Backend Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64BlockRun

/-- The pool takes the instructions of `[s, e)` as the run of a block that charges `cost`. -/
def coldTakes (ir : PackedIrProg) (s e cost : Nat) : Bool := ((ColdPool.init 0).appendRun ir s e cost).2

end Trjitt.Backend.X64ColdBroke

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Backend.TargetCfgSim Trjitt.Backend Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdBroke

/-- The guards of a slice kind. -/
def guardsOf : SliceKind → List WindowGuardPlan
  | .plain => []
  | .guarded1 g => [g]
  | .guarded2 g h => [g, h]

/-- The guards of a slice. -/
abbrev guardPair (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) : List WindowGuardPlan := g0 :: g1.toList

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.RegMacro

open Trjitt.Backend.TargetCfgSim Trjitt.Backend Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ColdBroke

/-- What the code of a macro asks of its constants. -/
def constOk (k : MacroKind) (a0 a1 : UInt32) : Bool := match k with
  | .rot64Imm => decide (1 ≤ a0.toNat) && decide (a0.toNat < 64)
  | .rot32Imm => decide (1 ≤ a0.toNat) && decide (a0.toNat < 32)
  | .sextShift64 => a0 == 8 || a0 == 16 || a0 == 32
  | .ubfx64 => decide (a0.toNat < 64) && (decide (0 < a1.toNat) && decide (a1.toNat < 64))
  | .shiftAdd64 => decide (a0.toNat < 64)
  | .constUdiv64 | .constUdiv32 => a1 != 0
  | .pubkeyEqBranch | .winLoadPair64 | .winStorePair64 => false
  | _ => true

end Trjitt.Backend.RegMacro

namespace Trjitt.Backend.X64ColdMacro

open Trjitt.Backend.TargetCfgSim Trjitt.Backend Trjitt.Backend.FrameGuest Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro

/-- The register slot 0 of a comparison loads: of the two that slot 2 names, the one slot 1 does not load. -/
abbrev firstTemp (x y tB : Reg) : Reg := if x == tB then y else x

/-- `TailOk` of a pubkey comparison at `pc`. -/
def pkTailB (p : PackedIrProg) (pc : Nat) : Bool :=
  match p.getSlot (pc + 1), p.getSlot (pc + 2), p.getSlot (pc + 3) with
  | .fastWinLoad _ .b8 tB b ob _, .alu64Reg .xor x y, .fastWinLoad _ .b8 _ a oa _ =>
    firstTemp x y tB != a && (firstTemp x y tB != b && (decide (-32760 ≤ oa.toInt) &&
      (List.range 15).all fun k => pkSlotOk a b (oa.toInt - 8) ob.toInt (k + 1) (p.getSlot (pc + (k + 1)))))
  | _, _, _ => false

/-- The words of the `n` slots from `pc` on, if each has one. -/
def wordsFrom (p : PackedIrProg) : Nat → Nat → Option (List Token)
  | _, 0 => some []
  | pc, n + 1 => match decodeColdIrSlot p pc false with
    | .ok (1, some t) => (wordsFrom p (pc + 1) n).map (t :: ·)
    | _ => none

/-- The words of a pubkey comparison in a program that caches no window. -/
def pubkeyToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match p.getSlot pc with
  | .macroOp .pubkeyEqBranch 16 0 0 _ _ _ _ _ _ => if pkTailB p pc && windowlessB p then wordsFrom p pc 15 else none
  | _ => none

end Trjitt.Backend.X64ColdMacro

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Backend.TargetCfgSim Trjitt.Backend Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro

/-- The plan of the production compiler. -/
abbrev planOf (ir : PackedIrProg) : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- The same plan with the blocks that start at the slots `order` first. `order` is a hint from a profile of what ran, or empty. -/
abbrev planIn (order : Array UInt32) (ir : PackedIrProg) : MachPlan :=
  buildMachPlan ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }

theorem planIn_empty (ir : PackedIrProg) : planIn #[] ir = planOf ir := rfl

end Trjitt.Backend.X64PlannerCover

