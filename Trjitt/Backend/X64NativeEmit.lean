import Trjitt.Backend.X64NativeSteps
import Trjitt.Backend.X64GuardParts

/-!
# What the emitter writes for a block copied slot by slot

`emitX64ColdOocDesc` writes such a copy when the shared stepper has no word for one of the block's macros. The equations `go_unit`,
`go_test`, `go_fixed` and `go_cond` take its loop apart, one slot each, into the pieces `X64NativeSteps` runs. `placed_ooc` says the copy
lies in the final buffer and `ooc_label` that a label bound in it stays where it was bound.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64SliceSim Trjitt.Backend.X64IsaLemmas

/-! ## The pieces, with their stubs -/

/-- The meter is looked at in front of slot `pc`. -/
def enter (s : EmitState) (pc : Nat) : EmitState :=
  (s.allocFaultStub pc.toUInt32 0 .outOfCompute).1.withCb fun b => door b (s.allocFaultStub pc.toUInt32 0 .outOfCompute).2

/-- One unit is taken in front of slot `pc`. -/
def tick (s : EmitState) (pc : Nat) : EmitState :=
  (s.allocFaultStub pc.toUInt32 0 .outOfCompute).1.withCb fun b => pay (door b (s.allocFaultStub pc.toUInt32 0 .outOfCompute).2) 1

/-- With exactly `k` units left the guest is out of compute at `pc`. -/
def rungAt (s : EmitState) (k pc : Nat) : EmitState :=
  let s1 := s.allocFaultStub pc.toUInt32 0 .outOfCompute
  let s2 := s1.1.allocTarget
  (s2.1.withCb fun b => rung b k s1.2 s2.2).markTargetHere s2.2

/-- The rungs `1 .. n` for the slots behind `pc`. -/
def ladder (s : EmitState) (pc : Nat) : Nat → EmitState
  | 0 => s
  | n + 1 => rungAt (ladder s pc n) (n + 1) (pc + (n + 1))

/-- The emitter's loop over the rungs. -/
theorem ladder_eq (s : EmitState) (pc cost : Nat) (f : Nat → EmitState → Id (ForInStep EmitState))
    (hf : ∀ k t, f k t = pure (.yield (rungAt t k (pc + k)))) :
    (forIn [1:cost] s f : Id EmitState).run = ladder s pc (cost - 1) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have e : Std.Legacy.Range.size [1:cost] = cost - 1 := by simp [Std.Legacy.Range.size]
  rw [e]
  have key : ∀ m k, (forIn (List.range' (k + 1) m 1) (ladder s pc k) f : Id EmitState).run = ladder s pc (k + m) := by
    intro m
    induction m with
    | zero => intro k; rfl
    | succ m ih =>
      intro k
      rw [List.range'_succ, List.forIn_cons, hf]
      show (forIn (List.range' (k + 1 + 1) m 1) (ladder s pc (k + 1)) f : Id EmitState).run = _
      rw [ih (k + 1), show k + 1 + m = k + (m + 1) by omega]
  have := key (cost - 1) 0
  rw [Nat.zero_add, Nat.zero_add] at this
  exact this

/-- Behind a comparison and branch written by `cmp` on condition `cc`: the rungs of either outcome, then the whole price is taken. -/
def forked (s : EmitState) (cmp : CodeBuf → CodeBuf) (cc : X64Cond) (pc ca ct : Nat) : EmitState :=
  let t := s.allocTarget
  let r := t.1.allocTarget
  let s1 := ladder (r.1.withCb fun b => emitJccFixup (cmp b) cc t.2) pc (ca - 1)
  let s2 := (s1.withCb fun b => emitJmpFixup b r.2).markTargetHere t.2
  (ladder s2 pc (ct - 1)).markTargetHere r.2

/-! ## The loop, slot by slot -/

section Go
variable {ir : PackedIrProg} {p : MachPlan} {e pc fuel : Nat} {T : FixedTargets} (s : EmitState)

theorem not_empty {op : IrOpView} (h : op ≠ .empty) : (op == .empty) = false := by
  cases op <;> first | rfl | exact absurd rfl h

/-- The emission of an operation in the copy. -/
abbrev slowOp (ir : PackedIrProg) (p : MachPlan) (s : EmitState) (pc : Nat) : EmitState := emitX64Op ir p s pc (ir.getSlot pc) 0 0 false false true

theorem go_end (h : e ≤ pc) : emitX64ColdOocDesc.go ir p e T pc fuel s = s := by
  cases fuel with
  | zero => rw [emitX64ColdOocDesc.go]
  | succ n => rw [emitX64ColdOocDesc.go]; exact ite_eq_left h

theorem go_unit (h : pc < e) (hne : ir.getSlot pc ≠ .empty) (h1 : opCuMax (ir.getSlot pc) ≤ 1) :
    emitX64ColdOocDesc.go ir p e T pc (fuel + 1) s =
      emitX64ColdOocDesc.go ir p e T (pc + (ir.getSlot pc).slotSpan) fuel (slowOp ir p (tick s pc) pc) := by
  have h2 : (ir.getSlot pc == .empty) = false := not_empty hne
  rw [emitX64ColdOocDesc.go, ite_eq_right (Nat.not_le.mpr h)]
  simp only [h2, h1, Bool.false_eq_true, ↓reduceIte]
  rw [opSlotAdvance_eq_slotSpan]
  rfl

theorem go_test (h : pc < e) {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {d src : Sbpf.Reg} {off : Int16} {a c : Int32}
    (hs : ir.getSlot pc = .fusedCmpBranch w32 isImm op cond d src off a c) (hw : fusedWritesDst op = false) :
    emitX64ColdOocDesc.go ir p e T pc (fuel + 1) s =
      emitX64ColdOocDesc.go ir p e T (pc + 2) fuel (slowOp ir p (tick (tick s pc) (pc + 1)) pc) := by
  rw [emitX64ColdOocDesc.go, ite_eq_right (Nat.not_le.mpr h)]
  unfold slowOp
  have h2 : (IrOpView.fusedCmpBranch w32 isImm op cond d src off a c == .empty) = false := rfl
  have h1 : ¬ opCuMax (.fusedCmpBranch w32 isImm op cond d src off a c) ≤ 1 := by show ¬ 2 ≤ 1; decide
  simp only [hs, h2, h1, hw, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem span_eq (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    (if sp.toNat == 0 then 1 else sp.toNat) = (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotSpan := by
  show _ = if sp == 0 then 1 else sp.toNat
  by_cases h0 : sp = 0
  · subst h0; rfl
  · have h1 : sp.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
    rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h0)]

/-- The macros of a fixed price that the copy expands. -/
def FixedKind : MacroKind → Prop
  | .leaImm64 | .zextShift64 | .sextShift64 | .ubfx64 => True
  | _ => False

theorem go_fixed (h : pc < e) {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : ir.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) (hk : FixedKind k) (h1 : ¬ opCuMax (ir.getSlot pc) ≤ 1) :
    emitX64ColdOocDesc.go ir p e T pc (fuel + 1) s =
      emitX64ColdOocDesc.go ir p e T (pc + (ir.getSlot pc).slotSpan) fuel
        (slowOp ir p ((ladder (enter s pc) pc (opCuMax (ir.getSlot pc) - 1)).withCb fun b => pay b (opCuMax (ir.getSlot pc))) pc) := by
  rw [hs] at h1 ⊢
  rw [emitX64ColdOocDesc.go, ite_eq_right (Nat.not_le.mpr h)]
  unfold slowOp
  have h2 : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1 == .empty) = false := rfl
  have e1 := span_eq k sp ct ca r0 r1 r2 r3 a0 a1
  rw [← e1]
  cases k <;> first
    | exact hk.elim
    | (simp only [hs, h2, h1, Bool.false_eq_true, ↓reduceIte]
       rw [← ladder_eq (enter s pc) pc _ _ (fun k t => rfl)]
       rfl)

/-- The comparison a conditional macro's copy makes, and its condition. -/
def forkCmp (r1 r2 : UInt8) (a0 a1 : UInt32) : MacroKind → CodeBuf → CodeBuf
  | .csel64, b => if ((a0 >>> 8) &&& 1) == 1 then emitX64Cmp64Imm b (jmpCondOfU8 a0.toUInt8) r1 (Int32.ofUInt32 a1)
      else emitX64Cmp64Reg b (jmpCondOfU8 a0.toUInt8) r1 (a0 >>> 16).toUInt8
  | .boolCset64, b => if ((a0 >>> 8) &&& 1) == 1 then emitX64Cmp64Imm b (jmpCondOfU8 a0.toUInt8) r1 (Int32.ofUInt32 a1)
      else emitX64Cmp64Reg b (jmpCondOfU8 a0.toUInt8) r1 r2
  | .uMax64, b => emitX64Cmp64Reg b .gt r1 r2
  | _, b => emitX64Cmp64Reg b .lt r1 r2

def forkCc (a0 : UInt32) : MacroKind → X64Cond
  | .csel64 | .boolCset64 => jmpCondToX64 (jmpCondOfU8 a0.toUInt8)
  | .uMax64 => .a
  | _ => .b

/-- The macros whose price depends on a comparison. -/
def ForkKind : MacroKind → Prop
  | .csel64 | .boolCset64 | .uMin64 | .uMax64 => True
  | _ => False

theorem go_cond (h : pc < e) {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : ir.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) (hk : ForkKind k) (h1 : ¬ opCuMax (ir.getSlot pc) ≤ 1)
    (hsp : (if sp.toNat == 0 then 1 else sp.toNat) ≠ 4) :
    emitX64ColdOocDesc.go ir p e T pc (fuel + 1) s =
      emitX64ColdOocDesc.go ir p e T (pc + (ir.getSlot pc).slotSpan) fuel
        (slowOp ir p ((forked (enter s pc) (forkCmp r1 r2 a0 a1 k) (forkCc a0 k) pc (decodeMacroCu ca) (decodeMacroCu ct)).withCb
          fun b => pay b (opCuMax (ir.getSlot pc))) pc) := by
  rw [hs] at h1 ⊢
  rw [emitX64ColdOocDesc.go, ite_eq_right (Nat.not_le.mpr h)]
  unfold slowOp
  have h2 : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1 == .empty) = false := rfl
  have e1 := span_eq k sp ct ca r0 r1 r2 r3 a0 a1
  have h4 : ((if sp.toNat == 0 then 1 else sp.toNat) == 4) = false := beq_eq_false_iff_ne.mpr hsp
  rw [← e1]
  unfold forked
  dsimp only
  cases k <;> first
    | exact hk.elim
    | (simp only [hs, h2, h1, h4, Bool.false_eq_true, ↓reduceIte]
       rw [← ladder_eq _ pc (decodeMacroCu ca) _ (fun k t => rfl), ← ladder_eq _ pc (decodeMacroCu ct) _ (fun k t => rfl)]
       rfl)

end Go

#trjitt_verify_axioms go_unit
#trjitt_verify_axioms go_test
#trjitt_verify_axioms go_fixed
#trjitt_verify_axioms go_cond

end Trjitt.Backend.X64Native
