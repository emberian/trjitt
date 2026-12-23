import Trjitt.Backend.X64PlanDefs

/-!
# The x86-64 compiler, and which operations its simulation covers

`compileIn` is the compiler the C interface calls and the target theorem is about (`X64Safe.target` in `Trjitt/Backend/X64Inst.lean`). `slotB`, `guardOpB` and `nativeB` decide
whether an operation is one the simulation knows, by itself, behind window checks, or in an unguarded copy. `X64PlannedCover` shows that the operations of a planned
program always are. The definitions keep the names of the proof modules that speak of them, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.ColdOp

namespace Trjitt.Backend.X64CoverCheck

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro Trjitt.Backend.X64ProgramSim

/-- An eight-byte frame access the vector plan leaves in memory. -/
def frameHomeB (xmm : X64Xmm.Plan) (pc : Nat) : MemWidth → Bool
  | .b8 => (X64Xmm.hint xmm pc).frame == 0
  | _ => true

/-- `MacroSlot`. -/
def fixedB : IrOpView → Bool
  | .macroOp .leaImm64 _ ct ca d s _ _ _ _ => wregOk d && (rregOk s && decide (decodeMacroCu ca ≤ decodeMacroCu ct))
  | .macroOp .zextShift64 _ ct ca d s _ _ a _ | .macroOp .sextShift64 _ ct ca d s _ _ a _ =>
    wregOk d && (wregOk s && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && ((a == 8 || a == 16) || a == 32)))
  | .macroOp .ubfx64 _ ct ca d s _ _ a w =>
    wregOk d && (wregOk s && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && (decide (a.toNat < 64) && (decide (0 < w.toNat) && decide (w.toNat < 64)))))
  | .macroOp .rot64Imm _ ct ca d s _ _ _ _ => wregOk d && (wregOk s && decide (decodeMacroCu ca ≤ decodeMacroCu ct))
  | .macroOp .shiftAdd64 _ ct ca d s i _ a _ =>
    wregOk d && (wregOk s && (wregOk i && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && decide (a.toNat < 64))))
  | _ => false

/-- A division by a constant (`QuotSlot`). -/
def quotB : IrOpView → Bool
  | .macroOp .constUdiv64 _ ct ca d _ _ _ _ a1 | .macroOp .constUdiv32 _ ct ca d _ _ _ _ a1 =>
    wregOk d && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && a1 != 0)
  | _ => false

/-- A macro whose price depends on a comparison (`ForkSlot`). -/
def forkB : IrOpView → Bool
  | .macroOp .csel64 _ _ _ d l t f a0 _ => wregOk d && (wregOk l && (wregOk t && (wregOk f &&
      (((a0 >>> 8) &&& 1) == 1 || decide ((a0 >>> 16).toUInt8.toNat < 10)))))
  | .macroOp .boolCset64 _ _ _ d l r _ _ _ | .macroOp .uMin64 _ _ _ d l r _ _ _ | .macroOp .uMax64 _ _ _ d l r _ _ _ =>
    wregOk d && (wregOk l && wregOk r)
  | _ => false

/-- `RegMacro.Ok`: a macro that computes in registers. -/
def macroB : IrOpView → Bool
  | .macroOp k _ ct ca r0 r1 r2 r3 a0 a1 => macroOperandOk k ct ca r0 r1 r2 r3 a0 && RegMacro.constOk k a0 a1
  | _ => false

/-- `SlotOk`, given that the operands are admissible. -/
def slotB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d _ => wregOk d || (!fast && (op == .add && d == 10))
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja ..
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. | .nop _ | .checkedWindow ..
  | .empty | .callImm _ | .callSyscall _ | .callReg _ | .exit => true
  | .frameBump _ => !fast
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | op => macroB op

/-- Every slot the walk from `pc` meets in front of `e` passes `P`. -/
def walkAll (ir : PackedIrProg) (P : Nat → IrOpView → Bool) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => if e ≤ pc then true else P pc (ir.getSlot pc) && walkAll ir P e n (pc + (ir.getSlot pc).slotStride)

/-- The slots `[pc, pc + n)` pass `P`. -/
def rangeAll (ir : PackedIrProg) (P : IrOpView → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => P (ir.getSlot pc) && rangeAll ir P n (pc + 1)

/-- `MacroIn`: slot `q` is one instruction, or a macro that is its words and ends in front of `e`. -/
def wholeB (ir : PackedIrProg) (e q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || match X64ColdMacro.macroToks ir q with
    | some toks => decide (q + toks.length ≤ e)
    | none => false

def wholeAll (ir : PackedIrProg) (e : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => wholeB ir e pc && wholeAll ir e n (pc + 1)

/-- `ColdSlot`: a slot the cold path of a block goes over. -/
def coldB (ir : PackedIrProg) (q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || ((X64ColdMacro.macroToks ir q).isSome || (X64ColdMacro.fusedTok ir q).isSome)

def coldAll (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => coldB ir pc && coldAll ir n (pc + 1)

/-- A slot that ends the copy: an empty one or a call. -/
def closesB : IrOpView → Bool
  | .empty | .callImm _ | .callSyscall _ | .callReg _ => true
  | _ => false

/-- `NativeSlot`, given that the operands are admissible. -/
def nativeB : IrOpView → Bool
  | .alu64Imm op d _ => wregOk d || (op == .add && d == 10)
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja .. | .exit
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm ..
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. | .frameBump _ | .checkedWindow .. | .fusedCmpBranch .. => true
  | .nop c => decide (c.toNat ≤ 1)
  | op => macroB op && decide (op.maxCu ≤ op.slotSpan)

/-- The access of a lone slice behind guard `g`. -/
def loneOpB (g : WindowGuardPlan) : IrOpView → Bool
  | .fastWinLoad ws w d base off delta =>
    ws == 0 && delta == 0 && wregOk d && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && !g.writable
  | .fastWinStoreReg ws w base src off delta =>
    ws == 0 && delta == 0 && rregOk src && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | .fastWinStoreImm ws w base off delta _ =>
    ws == 0 && delta == 0 && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | _ => false

/-- An access through guard `g`: slot, base, offset, bytes and permission. -/
def throughB (g : WindowGuardPlan) (ws : UInt8) (w : MemWidth) (base : Sbpf.Reg) (off : Int16) (delta : UInt16) (wr : Bool) : Bool :=
  g.winSlot == ws && g.baseReg == base && decide (g.minOff.toInt + (delta.toNat : Int) = off.toInt) &&
    decide (delta.toNat + w.bytes.toNat ≤ g.span.toNat) && (!wr || g.writable)

/-- A paired access through one of the guards `gs`. -/
def pairB (ir : PackedIrProg) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .macroOp .winLoadPair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 _ base off _ => decide (a0.toNat < 2 ^ 16) && ((gs.any fun g => g.winSlot == ws && (g.baseReg == base &&
        (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat)))) && X64ColdMacro.windowlessB ir)
    | _ => false
  | .macroOp .winStorePair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base _ off _ => (decide (a0.toNat < 2 ^ 16) && decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8)) &&
        ((gs.any fun g => g.winSlot == ws && (g.baseReg == base && (g.writable &&
          (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat))))) && X64ColdMacro.windowlessB ir)
    | _ => false
  | _ => false

/-- An operation of a slice behind the guards `gs`, given that its operands are admissible. -/
def guardOpB (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d imm => wregOk d && (!trapsOnDiv op || udivOk op imm)
  | .alu32Imm op _ imm => !trapsOnDiv op || udivOk op imm
  | .alu64Reg op _ _ | .alu32Reg op _ _ => !trapsOnDiv op
  | .endian .. | .lddw .. | .nop _ | .checkedWindow .. => true
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | .fastWinLoad ws w d base off delta => wregOk d && gs.any fun g => throughB g ws w base off delta false
  | .fastWinStoreReg ws w base src off delta => rregOk src && gs.any fun g => throughB g ws w base off delta true
  | .fastWinStoreImm ws w base off delta _ => gs.any fun g => throughB g ws w base off delta true
  | op => fixedB op || (forkB op || (quotB op || pairB ir gs pc op))

/-- A slot that falls through as it branches. -/
def branchyB : IrOpView → Bool
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. => true
  | _ => false

/-- An operation that can halt and never calls the host (`TrapOp`), given that its operands are admissible. -/
def trapB : IrOpView → Bool
  | .ldx _ d .. => wregOk d
  | .alu64Imm op d _ => wregOk d && trapsOnDiv op
  | .alu32Imm op .. | .alu64Reg op .. | .alu32Reg op .. => trapsOnDiv op
  | _ => false

/-- Block `i` takes window checks from the block in front of it. -/
def takesB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool := i != 0 && routedAt ir (drvInp plan) (i - 1)

/-- Slice `sl` opens block `i`. -/
def opensB (plan : MachPlan) (i : Nat) (sl : MachSlice) : Bool := sl.startPc == ((drvInp plan).block i).startPc

end Trjitt.Backend.X64CoverCheck

namespace Trjitt.Backend.X64Safe

open Trjitt.Backend.X64PlannerCover (planIn)

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64PlannerCover

/-- Unchecked frame accesses are for programs with fixed frames. -/
abbrev fastOf (ir : PackedIrProg) : Bool := !ir.version.manualStackFrameBump

/-- `plan`, or the plan in the order of the hint if there is one. -/
def laid (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : MachPlan := if order.isEmpty then plan else planIn order ir

theorem laid_eq (order : Array UInt32) (ir : PackedIrProg) : laid order ir (X64PlannerCover.planOf ir) = planIn order ir := by
  unfold laid
  split
  · rename_i h; rw [Array.isEmpty_iff.mp h]; rfl
  · rfl

/-- **The compiler**: `compileX64` of the plan, laid out as `order` says, a hint of which blocks to place first. Nothing is asked of it. Irreducible, so
    that nobody compares two images by running the compiler. -/
@[irreducible] def compileIn (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact := compileX64 ir (laid order ir plan)

theorem compileIn_eq (order : Array UInt32) (ir : PackedIrProg) : compileIn order ir (X64PlannerCover.planOf ir) = compileX64 ir (planIn order ir) := by
  unfold compileIn; rw [laid_eq]

end Trjitt.Backend.X64Safe
