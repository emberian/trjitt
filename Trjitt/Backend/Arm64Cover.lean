import Trjitt.Backend.Arm64PlanDefs
import Trjitt.Backend.X64Cover
import Trjitt.Backend.TextImage
import Trjitt.Ir.LowerMem

/-!
# The ARM64 compiler

`compileArm64Target` is the compiler the C interface calls and `pipeline_adequate` (`Trjitt/Backend/Arm64TargetCompile.lean`) is about. The definitions keep the
names of the proof modules that speak of them, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.TargetCfgSim Trjitt.Tactics.FrameSpec
open Trjitt.Backend.FrameGuest (frameFits)
open Trjitt.Backend.X64CoverCheck (rangeAll)
open Trjitt.Backend.X64PlannerCover (planIn)

namespace Trjitt.Backend.Arm64ProgramSim

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64OpSimFrame

/-- A memory access through the lookup helpers. -/
def memSlot : IrOpView → Bool
  | .ldx .. | .stx .. | .stImm .. => true
  | _ => false

/-- An access through the window of guard `g`, inside the window. -/
def winB (g : WindowGuardPlan) : IrOpView → Bool
  | .fastWinLoad ws w _ base off d => ws == g.winSlot && base == g.baseReg && decide (g.minOff.toInt + (d.toNat : Int) = off.toInt) && decide (d.toNat + w.bytes.toNat ≤ g.span.toNat)
  | .fastWinStoreReg ws w base _ off d | .fastWinStoreImm ws w base off d _ =>
    ws == g.winSlot && base == g.baseReg && decide (g.minOff.toInt + (d.toNat : Int) = off.toInt) && decide (d.toNat + w.bytes.toNat ≤ g.span.toNat) && g.writable
  | _ => false

/-- A load through the lookup helper. -/
def loadSlot : IrOpView → Bool
  | .ldx .. => true
  | _ => false

/-- What stands behind the window checks `gs` of a slice: operations that neither transfer control nor move a region. Loads and divisions may trap. -/
def heldSlot (F : Nat) (gs : List WindowGuardPlan) (op : IrOpView) : Bool :=
  aluSlot op || macroSlot op || frameSlot F op || (gs.any fun g => winB g op) || divSlot op || loadSlot op || condSlot op

/-- Slot `q` is a paired access inside one of the windows `gs`. The slot behind it holds the second half, which names the base register and the offset. -/
def pairHeld (ir : PackedIrProg) (gs : List WindowGuardPlan) (q : Nat) : Bool :=
  match ir.getSlot q with
  | .macroOp .winLoadPair64 2 2 2 ws _ _ _ a _ => match ir.getSlot (q + 1) with
    | .fastWinLoad _ .b8 _ base off _ => decide (a.toNat < 2 ^ 16) && gs.any fun g =>
        g.winSlot == ws && (g.baseReg == base && (decide (g.minOff.toInt + (a.toNat : Int) + 8 = off.toInt) && decide (a.toNat + 16 ≤ g.span.toNat)))
    | _ => false
  | .macroOp .winStorePair64 2 2 2 ws _ _ _ a _ => match ir.getSlot (q + 1) with
    | .fastWinStoreReg _ .b8 base _ off _ => decide (a.toNat < 2 ^ 16) && gs.any fun g => g.writable &&
        (g.winSlot == ws && (g.baseReg == base && (decide (g.minOff.toInt + (a.toNat : Int) + 8 = off.toInt) && decide (a.toNat + 16 ≤ g.span.toNat))))
    | _ => false
  | _ => false

end Trjitt.Backend.Arm64ProgramSim

namespace Trjitt.Backend.Arm64Cold

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64OpSimFrame Trjitt.Backend.Arm64ProgramSim

/-- An instruction of the program's text the stepper runs, at slot `pc`. A callee has to return to a block or the end of the program. -/
def textB (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) (i : Insn) : Bool :=
  (IrOpView.ofInsn i).operandOk ir.version ir.numSlots pc &&
  match i with
  | .ja d | .jcc64Imm _ _ d _ | .jcc64Reg _ _ _ d | .jcc32Imm _ _ d _ | .jcc32Reg _ _ _ d => decide (0 ≤ (pc : Int) + 1 + d.toInt)
  | .exit => true
  | .callImm t => decide (t < 2 ^ 32) && afterB ir (pc + 1)
  | .callReg _ => afterB ir (pc + 1)
  | .callSyscall _ => plan.hasSyscalls && afterB ir (pc + 1)
  | i => (encodeColdInsn ir.version i).isSome

end Trjitt.Backend.Arm64Cold

namespace Trjitt.Backend.Arm64CoverCheck

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64OpSimFrame Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Cold

def slotB (F : Nat) (op : IrOpView) : Bool :=
  aluSlot op || divSlot op || branchSlot op || memSlot op || frameSlot F op || macroSlot op || condSlot op || wideSlot op || (bumpOf op).isSome ||
    match op with
    | .exit | .empty | .callImm _ | .callSyscall _ | .callReg _ => true
    | _ => false

/-- The check of the compiler's output, over the buffer and target table `out`. -/
def outputOk (ir : PackedIrProg) (plan : MachPlan) (out : CodeBuf × Array UInt32) : Bool :=
  let e := plan.entryBlockId.toNat
  decide (out.1.bytes.size < 2 ^ 31) && decide (out.2.size < 2 ^ 32) && relocOk out.1 out.2 &&
  decide (e < plan.blocks.size) && plan.blocks[e]!.startPc.toNat == ir.entryPc

def outputB (ir : PackedIrProg) (plan : MachPlan) : Bool := outputOk ir plan (compileArm64Body ir plan)

end Trjitt.Backend.Arm64CoverCheck

namespace Trjitt.Backend.Arm64TargetCompile

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64OpSimFrame Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Cold Trjitt.Backend.Arm64CoverCheck

/-- The programs agree in every field. -/
def sameB (p q : PackedIrProg) : Bool :=
  decide (p.version = q.version) && decide (p.cfg = q.cfg) && decide (p.entryPc = q.entryPc) && decide (p.numSlots = q.numSlots) &&
    decide (p.slots = q.slots) && decide (p.leaders.numBits = q.leaders.numBits) && decide (p.leaders.bytes = q.leaders.bytes) && decide (p.rawText = q.rawText)

/-- `ir` is `b`, or what one of the pipelines makes of it. -/
def madeB (ir b : PackedIrProg) : Bool := sameB ir b || (sameB ir (OptPreset.quick.pass.run b) || sameB ir (OptPreset.full.pass.run b))

/-- **The program `ir` was made from**: its text, verified again and lifted, if `ir` is what a pipeline makes of that. -/
def recover (ir : PackedIrProg) : Option PackedIrProg :=
  match verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg with
  | .error _ => none
  | .ok prog => if madeB ir (liftVerifiedProgramWithRaw prog ir.rawText) then some (liftVerifiedProgramWithRaw prog ir.rawText) else none

/-- The program compares no two keys at once (`pubkeyEqBranch`). -/
def keyFree (ir : PackedIrProg) : Bool := rangeAll ir (fun op => !op.isKey) ir.numSlots 0

/-- No image. The C interface answers it with a status that is not 0. -/
def refused : CompiledArtifact := { code := ByteArray.empty, entryOffset := 0, pcOffsets := #[] }

/-- The image of `ir`, if its branches reach their targets. -/
def imageB (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact := if outputB ir plan then compileArm64 ir plan else refused

/-- **The compiler.** Every program is compiled as the optimizer left it. Two things have no proof on this target: a comparison of two keys at once, and a branch the image is too large for. A program with one of
    them is compiled from its text, without the optimizer. If a branch of that image does not reach either, there is no image: a block can be as long as the text, and then its stubs are too far away.
    `plan` is laid out already; `order` is for the plan of that other program. -/
def compileLaid (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if keyFree ir && outputB ir plan then compileArm64 ir plan else
    match recover ir with
    | some b => imageB b (planIn order b)
    | none => refused

/-- **The compiler**, with a hint of which blocks to place first. -/
def compileArm64Target (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact := compileLaid order ir (X64Safe.laid order ir plan)

end Trjitt.Backend.Arm64TargetCompile
