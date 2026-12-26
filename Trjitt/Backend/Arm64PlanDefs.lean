import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.TextImage
import Trjitt.Backend.Arm64Emit

/-!
# What the ARM64 checks compute with

The definitions keep the names of the proof modules that speak of them, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.TargetCfgSim Trjitt.Tactics.FrameSpec
open Trjitt.Backend.FrameGuest (frameFits)
open Trjitt.Backend.X64ColdBroke (coldTakes)
open Trjitt.Backend.X64PlannerCover (planOf)

namespace Trjitt.Backend.Arm64OpSimAlu

/-- ALU ops that cannot trap. -/
def trapFree : AluOp → Bool
  | .div | .mod | .sdiv | .smod => false
  | _ => true


/-- An ALU, `lddw` or byte-order slot that cannot trap. `add64 r10, imm` is the manual stack bump
    and belongs to the frame family. -/
def aluSlot : IrOpView → Bool
  | .alu64Imm aop dst _ => trapFree aop && !(dst == 10 && aop == .add)
  | .alu64Reg aop _ _ | .alu32Imm aop _ _ | .alu32Reg aop _ _ => trapFree aop
  | .endian _ _ | .lddw _ _ => true
  | _ => false

end Trjitt.Backend.Arm64OpSimAlu

namespace Trjitt.Backend.Arm64OpSimMacro

open Trjitt.Backend.Arm64OpSimAlu

/-- The divisor of a `constUdiv64`: its immediate, extended with zeros or with the sign. -/
abbrev divisor64 (a0 a1 : UInt32) : UInt64 := if ((a0 >>> 1) &&& 1) == 1 then a1.toUInt64 else sext32To64 (Int32.ofUInt32 a1)

/-- The macros of this file, with the operands their words compute correctly. -/
def macroSlot : IrOpView → Bool
  | .nop _ => true
  | .macroOp .rot64Imm _ _ _ _ _ _ _ a0 _ => decide (1 ≤ a0.toNat) && decide (a0.toNat < 64)
  | .macroOp .rot32Imm _ _ _ _ _ _ _ a0 _ => decide (1 ≤ a0.toNat) && decide (a0.toNat < 32)
  | .macroOp .zextShift64 _ _ _ _ _ _ _ a0 _ | .macroOp .sextShift64 _ _ _ _ _ _ _ a0 _ => a0 == 8 || a0 == 16 || a0 == 32
  | .macroOp .ubfx64 _ _ _ _ _ _ _ a0 a1 => decide (1 ≤ a1.toNat) && decide (a1.toNat < 64) && decide (a0.toNat + a1.toNat ≤ 64)
  | .macroOp .shiftAdd64 _ _ _ _ _ _ _ a0 _ => decide (a0.toNat < 64)
  | .macroOp .leaImm64 _ _ _ _ _ _ _ _ _ => true
  | .macroOp .constUdiv64 _ _ _ _ _ _ _ a0 a1 => (Trjitt.Emit.ConstDiv.chooseUdiv64Magic (divisor64 a0 a1)).isSome
  | .macroOp .constUdiv32 _ _ _ _ _ _ _ _ a1 => (Trjitt.Emit.ConstDiv.chooseUdiv32Magic a1).isSome
  | _ => false


/-- The selecting macros. A price of 16 is encoded as 0, which the words that settle the price do not read. -/
def condSlot : IrOpView → Bool
  | .macroOp .csel64 _ cT cA _ _ _ _ a0 _ => cT != 0 && cA != 0 && decide (((a0 >>> 16) &&& 0xFF).toUInt8.toNat < 11)
  | .macroOp .boolCset64 _ cT cA _ _ r2 _ _ _ => cT != 0 && cA != 0 && decide (r2.toNat < 11)
  | .macroOp .satSub64 _ cT cA _ _ _ _ _ _ | .macroOp .uMin64 _ cT cA _ _ _ _ _ _ | .macroOp .uMax64 _ cT cA _ _ _ _ _ _ => cT != 0 && cA != 0
  | _ => false


/-- The 128-bit macros. -/
def wideSlot : IrOpView → Bool
  | .macroOp .u128Add _ cT cA _ _ _ _ _ _ | .macroOp .u128Sub _ cT cA _ _ _ _ _ _ => cT != 0 && cA != 0
  | _ => false

end Trjitt.Backend.Arm64OpSimMacro

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro

variable (ir : PackedIrProg) (plan : MachPlan)

/-- The window checks in front of a slice. -/
def guardsOf : SliceKind → List WindowGuardPlan
  | .plain => []
  | .guarded1 g => [g]
  | .guarded2 g h => [g, h]

end Trjitt.Backend.Arm64Driver

namespace Trjitt.Backend.Arm64OpSimBranch

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver

/-- Direct branch slots. The ALU half of a fused branch must be trap free, which every op the
    fusion pass emits is. -/
def branchSlot : IrOpView → Bool
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => true
  | .fusedCmpBranch _ _ aop _ _ _ _ _ _ => trapFree aop
  | _ => false

end Trjitt.Backend.Arm64OpSimBranch

namespace Trjitt.Backend.Arm64OpSimDiv

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch

/-- A slot that divides. -/
def divSlot : IrOpView → Bool
  | .alu64Imm aop _ _ | .alu64Reg aop _ _ | .alu32Imm aop _ _ | .alu32Reg aop _ _ => !trapFree aop
  | _ => false

end Trjitt.Backend.Arm64OpSimDiv

namespace Trjitt.Backend.Arm64Relocation

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv

/-- Signed word reach of a branch kind; `none` for `ADR`, whose field counts bytes. -/
def kindBits (kind : UInt8) : Option Nat :=
  if kind ≤ 1 then some 25 else if kind = 5 then none
  else if kind ≤ 7 then some 18 else if kind ≤ 9 then some 13 else none

/-- Words to spare on both sides, so that a target in reach of one word of a slot is in reach of
    every word of it. -/
abbrev slack : Nat := 32

/-- The slack of a reach. A `TBZ` reaches 32 KiB, and the driver chooses its sites by an estimate with little to spare:
    a block of 8165 words may end in a `TBZ` back to its start. Its slot has at most 3 words. -/
def slackOf (bits : Nat) : Nat := if bits = 13 then 3 else slack

/-- One recorded word: its target is resolved, both are word aligned, and the distance fits. -/
@[inline] def reaches (offs : Array UInt32) (f : Fixup) : Bool :=
  let i := f.1.toNat / 4
  let j := offs[f.2.1.toNat]!.toNat / 4
  f.1.toNat % 4 == 0 && decide (f.2.1.toNat < offs.size) && offs[f.2.1.toNat]!.toNat % 4 == 0 &&
  match kindBits f.2.2 with
  | some bits => decide (i + slackOf bits ≤ j + 2 ^ bits) && decide (j + slackOf bits ≤ i + 2 ^ bits)
  | none => decide (4 * i ≤ 4 * j + 2 ^ 20) && decide (4 * j < 4 * i + 2 ^ 20)

/-- The recorded words follow one another without overlap and end inside the buffer. -/
def chained (size : Nat) : List Fixup → Bool
  | [] => true
  | [f] => decide (f.1.toNat + 4 ≤ size)
  | f :: g :: rest => decide (f.1.toNat + 4 ≤ g.1.toNat) && chained size (g :: rest)

/-- **No branch of the final code was truncated.** -/
def relocOk (cb : CodeBuf) (offs : Array UInt32) : Bool :=
  decide (cb.bytes.size < 2 ^ 32) && chained cb.bytes.size cb.fixups.toList &&
    cb.fixups.toList.all (reaches offs)

/-- Walk the packed records backwards. The next patch position (initially the end
    of the buffer) bounds the current patch, so no adjacent record is read twice. -/
private def checkPacked (s : FixupSlab) (offs : Array UInt32) : Nat → Nat → Bool
  | 0, _ => true
  | i + 1, limit =>
    let f := s.read i
    decide (f.1.toNat + 4 ≤ limit) && reaches offs f && checkPacked s offs i f.1.toNat

private theorem chained_snoc (fs : List Fixup) (f : Fixup) (limit : Nat) :
    chained limit (fs ++ [f]) = (chained f.1.toNat fs && decide (f.1.toNat + 4 ≤ limit)) := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    cases fs with
    | nil => rfl
    | cons b bs =>
      rw [List.cons_append] at ih
      simp only [List.cons_append, chained, ih, Bool.and_assoc]

private theorem checkPacked_spec (s : FixupSlab) (offs : Array UInt32) (n limit : Nat) :
    let fs := List.ofFn (fun i : Fin n => s.read i.val)
    checkPacked s offs n limit = (chained limit fs && fs.all (reaches offs)) := by
  induction n generalizing limit with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [checkPacked]
    dsimp only
    rw [ih, List.ofFn_succ_last, chained_snoc, List.all_append]
    simp only [Fin.val_last, Fin.val_castSucc, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
      Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

def relocOkPacked (cb : CodeBuf) (offs : Array UInt32) : Bool :=
  decide (cb.bytes.size < 2 ^ 32) && checkPacked cb.fixupData offs cb.fixupData.size cb.bytes.size

@[csimp] theorem relocOk_eq_packed : relocOk = relocOkPacked := by
  funext cb offs
  unfold relocOk relocOkPacked CodeBuf.fixups FixupSlab.toArray
  rw [Array.toList_ofFn, checkPacked_spec, Bool.and_assoc]

#trjitt_verify_axioms relocOk_eq_packed

end Trjitt.Backend.Arm64Relocation

namespace Trjitt.Backend.Arm64OpSimFrame

open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64Relocation

/-- Fast-frame accesses inside the frame of size `F`. -/
def frameSlot (F : Nat) : IrOpView → Bool
  | .fastFrameLoad mw _ off | .fastFrameStoreReg mw _ off | .fastFrameStoreImm mw off _ =>
    frameFits F mw off
  | _ => false

/-- The two forms of a manual frame bump: `add64 r10, imm`, and `frameBump`. -/
def bumpOf : IrOpView → Option Int32
  | .frameBump delta => some delta
  | .alu64Imm aop dst imm => if dst == 10 && aop == .add then some imm else none
  | _ => none

end Trjitt.Backend.Arm64OpSimFrame
