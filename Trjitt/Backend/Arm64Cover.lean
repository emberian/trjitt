import Trjitt.Backend.Arm64PlanDefs
import Trjitt.Backend.X64Cover
import Trjitt.Backend.TextImage
import Trjitt.Ir.LowerMem

/-!
# The ARM64 compiler and the checks it runs

`compileArm64Target` is the compiler the C interface calls and `pipeline_adequate` (`Trjitt/Backend/Arm64TargetCompile.lean`) is about. The definitions keep the
names of the proof modules that speak of them, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.TargetCfgSim Trjitt.Tactics.FrameSpec
open Trjitt.Backend.FrameGuest (frameFits)
open Trjitt.Backend.X64CoverCheck (walkAll rangeAll wholeAll coldAll)
open Trjitt.Backend.X64ColdBroke (coldTakes)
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
  aluSlot op || macroSlot op || frameSlot F op || (gs.any fun g => winB g op) || divSlot op || loadSlot op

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

/-- Slice `k` of block `i`, with its checks from the edge plan `edges`. -/
def edgeSlice (plan : MachPlan) (edges : Array WindowEdges.Entry) (i k : Nat) : MachSlice :=
  if k == 0 then { plan.blocks[i]!.slices[k]! with kind := edges[i]!.kind } else plan.blocks[i]!.slices[k]!

/-- A slot behind the checks `gs` of a slice that ends at `z`. -/
def heldB (ir : PackedIrProg) (gs : List WindowGuardPlan) (z q : Nat) (op : IrOpView) : Bool :=
  (heldSlot ir.cfg.stackFrameSize gs op || pairHeld ir gs q) && (decide (z ≤ q + op.slotStride) || gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0)

/-- A slice holds slots the simulation has. One with checks holds what may stand behind them, and the cold stepper can replay all of it. -/
def sliceB (ir : PackedIrProg) (sl : MachSlice) : Bool :=
  let gs := guardsOf sl.kind
  let a := sl.startPc.toNat
  let z := sl.endPc.toNat
  if gs.isEmpty then walkAll ir (fun _ => slotB ir.cfg.stackFrameSize) z (z - a + 1) a
  else walkAll ir (heldB ir gs z) z (z - a + 1) a && (gs.all (fun g => decide (g.baseReg.toNat < 11) && decide (0 < g.span.toNat)) &&
    ((match gs with | [g, h] => winRegOf g.winSlot != winRegOf h.winSlot | _ => true) && (coldTakes ir a z 0 && (linearDeoptEnd ir a z == z && wholeAll ir z (z - a) a))))

/-- Each slice of block `i` passes. -/
def blockB (ir : PackedIrProg) (plan : MachPlan) (edges : Array WindowEdges.Entry) (i : Nat) : Bool :=
  (List.range plan.blocks[i]!.slices.size).all fun k => sliceB ir (edgeSlice plan edges i k)

/-- The planner's table has the block of every leader. -/
def tableB (ir : PackedIrProg) (plan : MachPlan) : Bool :=
  (List.range ir.numSlots).all fun pc => !ir.isLeader pc || (decide (pc < plan.callxTable.size) &&
    match plan.callxTable[pc]! with
    | .directLeader bid => decide (bid.toNat < plan.blocks.size) && plan.blocks[bid.toNat]!.startPc.toNat == pc
    | _ => false)

/-- The check of the program and its plan. -/
def planB (ir : PackedIrProg) (plan : MachPlan) : Bool :=
  !(ir.getSlot ir.entryPc == .empty) && (!decide (CallxLive ir plan) || tableB ir plan) &&
  (let edges := WindowEdges.plan ir plan.blocks
   (List.range plan.blocks.size).all (blockB ir plan edges))

/-- The check of the compiler's output, over the buffer and target table `out`. -/
def outputOk (ir : PackedIrProg) (plan : MachPlan) (out : CodeBuf × Array UInt32) : Bool :=
  let e := plan.entryBlockId.toNat
  decide (out.1.bytes.size < 2 ^ 31) && decide (out.2.size < 2 ^ 32) && relocOk out.1 out.2 &&
  decide (e < plan.blocks.size) && plan.blocks[e]!.startPc.toNat == ir.entryPc

def outputB (ir : PackedIrProg) (plan : MachPlan) : Bool := outputOk ir plan (compileArm64Body ir plan)

/-- **The check.** -/
def arm64CoverB (ir : PackedIrProg) (plan : MachPlan) : Bool := planB ir plan && outputB ir plan

/-- The slots in front of a pure block's last fall through and touch no memory but the frame. -/
def innerB (F : Nat) : IrOpView → Bool
  | .nop c => decide (c ≤ 1)
  | .fastFrameLoad w _ off => FrameGuest.frameFits F w off
  | .alu64Imm op _ _ | .alu64Reg op _ _ => !(op == .div || op == .mod || op == .sdiv || op == .smod)
  | .alu32Imm op _ _ | .alu32Reg op _ _ => !(op == .div || op == .mod || op == .sdiv || op == .smod || op == .uhmul || op == .shmul || op == .hor64)
  | .endian .. => true
  | _ => false

/-- The guest's halt in block `i`, if it cannot pay, is one `Arm64PureOoc` serves: the block costs one unit, or
    it touches no memory. -/
def brokeB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  c == 1 || (isPureSingleSlotBlock ir s e && c == e - s && rangeAll ir (innerB ir.cfg.stackFrameSize) (e - s - 1) s && decide (1 < c))

end Trjitt.Backend.Arm64CoverCheck

namespace Trjitt.Backend.Arm64Cold

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64OpSimFrame Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64CoverCheck

/-- The block costs more than one unit, is not one of the pure blocks, holds slots the cold path goes over, and the pool takes it. -/
def coldB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  decide (1 < c) && !isPureSingleSlotBlock ir s e && coldAll ir (e - s) s && coldTakes ir s e c

/-- An underfunded entry into the block is served, by a stub or by the shared stepper. -/
def servedB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool := brokeB ir plan i || coldB ir plan i


/-- What the slot behind slot `pc` is, the planner's entry for `pc`, and the instruction there. -/
def midSlotB (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : Bool :=
  (match ir.getSlot pc with
    | .callImm _ | .callReg _ => afterB ir (pc + 1)
    | _ => true) &&
  (ir.isLeader pc || if ir.getSlot pc == .empty then (match plan.callxTable[pc]! with | .invalidTarget => true | _ => false) else
    (match plan.callxTable[pc]! with | .coldMidBlock q _ => q.toNat == pc | _ => false) &&
    match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .ok i => textB ir plan pc i
    | .error _ => true)

/-- `TextOk`, for a program with indirect calls. -/
def middleB (ir : PackedIrProg) (plan : MachPlan) : Bool :=
  !decide (CallxLive ir plan) || (decide (plan.callxTable.size = ir.numSlots) && (decide (ir.numSlots < 2 ^ 30) && (List.range ir.numSlots).all (midSlotB ir plan)))

/-- **The check of the cold stepper**: every underfunded block is served, and so is the text behind an indirect call. -/
def stepperB (ir : PackedIrProg) (plan : MachPlan) : Bool := (List.range plan.blocks.size).all (servedB ir plan) && middleB ir plan

end Trjitt.Backend.Arm64Cold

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

/-- **The program is covered as it is.** -/
def fastB (ir : PackedIrProg) (plan : MachPlan) : Bool := arm64CoverB ir plan && stepperB ir plan

/-- The blocks a check of blocks rejects. -/
def rejectedBlocks (ir : PackedIrProg) (plan : MachPlan) : List Nat :=
  let edges := WindowEdges.plan ir plan.blocks
  (List.range plan.blocks.size).filter fun i => !(blockB ir plan edges i && servedB ir plan i)

/-- `ir` with the memory operations of the rejected blocks written out. -/
def writeRejected (ir : PackedIrProg) (plan : MachPlan) : PackedIrProg :=
  let bad := rejectedBlocks ir plan
  lowerIr ir true fun pc => bad.any fun i => decide (plan.blocks[i]!.startPc.toNat ≤ pc) && decide (pc < plan.blocks[i]!.endPc.toNat)

/-- `ir` with memory operations written out until it is covered, in at most `n` rounds. The plans have the blocks that start at the slots `order` first. -/
def written (order : Array UInt32) : Nat → PackedIrProg → Option PackedIrProg
  | 0, _ => none
  | n + 1, ir => if fastB ir (planIn order ir) then some ir else written order n (writeRejected ir (planIn order ir))

/-- **The compiler.** A program that passes the check keeps the bytes of `compileArm64`. In any other the rejected blocks are written out, and if that does
    not help the text it came from is compiled without the optimizer. `plan` is laid out already; `order` is for the plans of those other programs. -/
def compileLaid (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if fastB ir plan then compileArm64 ir plan else
    match (written order 4 (writeRejected ir plan)).or (recover ir) with
    | some b => compileArm64 b (planIn order b)
    | none => compileArm64 ir plan

/-- **The compiler**, with a hint of which blocks to place first. -/
def compileArm64Target (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact := compileLaid order ir (X64Safe.laid order ir plan)

end Trjitt.Backend.Arm64TargetCompile
