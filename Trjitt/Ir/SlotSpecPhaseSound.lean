-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecPhaseRun

/-!
# Residuals with phases are sound (`Trjitt.Ir.SlotSpec`)

`phases_sound`: a residual that `certPhases` accepts ends every matching call as the original program does, in the same units, or gives up before the program has invoked
another one, or both run out of compute units.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend

/-! ## 1. One step in both programs -/

/-- The handler does not look at the pc and the return addresses, and leaves them alone. -/
def Blind (sys : SyscallHandler) : Prop :=
  ∀ (f : Nat → Nat) (h : UInt32) (s : VmState), sys h (relabel f s) = match sys h s with
    | .cont s' => .cont (relabel f s')
    | .halt c v => .halt c (relabel f v)

/-- The state of the original that a state of the residual stands for. -/
def Origin.up (φ : Origin) (s : PackedIrState) : PackedIrState := { s with vm := φ.map s.vm }

def SameStep (φ : Origin) : PackedStepOutcome → PackedStepOutcome → Prop
  | .cont s, .cont u => u = φ.up s
  | .halt c v, .halt c' v' => c' = c ∧ v' = φ.map v
  | _, _ => False

/-- What the two programs have in common. -/
structure Pair (φ : Origin) (B R : PackedIrProg) : Prop where
  ver  : R.version = B.version
  cfg  : R.cfg = B.cfg
  n    : φ.n = B.numSlots
  le   : B.numSlots ≤ R.numSlots
  lead : ∀ x, x < B.numSlots → B.isLeader x = true

theorem Pair.low {φ : Origin} {B R : PackedIrProg} (h : Pair φ B R) {x : Nat} (hx : x < B.numSlots) : φ.at x = x := by
  unfold Origin.at; rw [h.n]; simp only [hx, ↓reduceIte]

theorem Origin.at_ite (φ : Origin) (c : Prop) [Decidable c] (a b : Nat) : φ.at (if c then a else b) = if c then φ.at a else φ.at b := by split <;> rfl

variable {φ : Origin} {B R : PackedIrProg} {sys : SyscallHandler}

/-- **A slot that follows the original's does the same.** -/
theorem follows_step (hp : Pair φ B R) (hb : Blind sys) {op o : IrOpView} {s : PackedIrState} (hs : NoCache s) (hf : slotFollows φ B R s.vm.pc op o = true)
    (hr : ∀ r, o = .callReg r → ¬ s.vm.getReg r < R.cfg.textVaddr → callxTarget R (s.vm.getReg r) < R.numSlots →
      callxTarget R (s.vm.getReg r) < B.numSlots ∧ R.isLeader (callxTarget R (s.vm.getReg r)) = true) :
    SameStep φ (stepOpView R sys o s false) (stepOpView B sys op (φ.up s) false) := by
  obtain ⟨⟨regs, pc, cu, frames, mem, fv, fl, fk, rd, rp⟩, w0, w1, wm⟩ := s
  obtain ⟨rfl, rfl, rfl⟩ : wm = false ∧ w0 = none ∧ w1 = none := ⟨hs.warm, hs.win0, hs.win1⟩
  have hver := hp.ver
  have hcfg := hp.cfg
  unfold slotFollows at hf
  dsimp only at hf
  split at hf
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := hf
    rename_i c d f i f'
    cases hc : evalJcc64 c regs[d.toNat]! (sext32To64 i) <;>
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, PackedIrState.clearWins, IrOpView.slotSpan, VmState.getReg, Bool.false_and, hc, h1, h2, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := hf
    rename_i c d r f f'
    cases hc : evalJcc64 c regs[d.toNat]! regs[r.toNat]! <;>
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, PackedIrState.clearWins, IrOpView.slotSpan, VmState.getReg, Bool.false_and, hc, h1, h2, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := hf
    rename_i c d f i f'
    cases hc : evalJcc32 c regs[d.toNat]! (sext32To64 i) <;>
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, PackedIrState.clearWins, IrOpView.slotSpan, VmState.getReg, Bool.false_and, hc, h1, h2, ↓reduceIte, Bool.false_eq_true]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := hf
    rename_i c d r f f'
    cases hc : evalJcc32 c regs[d.toNat]! regs[r.toNat]! <;>
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, PackedIrState.clearWins, IrOpView.slotSpan, VmState.getReg, Bool.false_and, hc, h1, h2, ↓reduceIte, Bool.false_eq_true]
  · simp only [decide_eq_true_eq] at hf
    simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, PackedIrState.clearWins, Bool.false_and, hf]
  · rename_i g g'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hf
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hf
    have e1 : ¬ g'.toNat ≥ R.numSlots := by omega
    have e2 : ¬ g.toNat ≥ B.numSlots := by omega
    by_cases hd : frames.size + 1 ≥ B.cfg.maxCallDepth <;>
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, PackedIrState.clearWins, IrOpView.slotSpan, VmState.getReg, VmState.setReg, Bool.false_and, e1, e2, h5, h6,
        decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Array.size_map, hcfg, hver, hd, and_self, Array.map_push, h1, h2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨rfl, rfl⟩, h1⟩ := hf
    simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, IrOpView.slotSpan, PackedIrState.setReg, PackedIrState.invalidateWin, VmState.setReg, Bool.false_and, h1]
  · -- exit
    by_cases h0 : frames.size > 0
    · have hk := relabel_back φ.at ⟨regs, pc, cu, frames, mem, fv, fl, fk, rd, rp⟩ h0
      simp only [relabel] at hk
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, PackedIrState.clearWins, VmState.setReg, Bool.false_and, Array.size_map, h0, ↓reduceIte, hk, Array.map_pop]
    · simp only [stepOpView, Origin.up, Origin.map_eq, relabel, SameStep, Array.size_map, h0, ↓reduceIte, and_self]
  · simp only [stepOpView]; exact ⟨rfl, rfl⟩
  · rename_i hdef
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨rfl, h1⟩, h2⟩ := hf
    cases op with
    | callSyscall h =>
      have e := hb φ.at h ⟨regs, pc + 1, cu - 1, frames, mem, fv, fl, fk, rd, rp⟩
      simp only [relabel, h1] at e
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, IrOpView.slotSpan]
      rw [e]
      cases sys h ⟨regs, pc + 1, cu - 1, frames, mem, fv, fl, fk, rd, rp⟩ with
      | cont v => simp only [SameStep, PackedIrState.clearWins, Bool.false_and, Origin.up, Origin.map_eq, relabel]
      | halt k v => exact ⟨rfl, rfl⟩
    | callReg r =>
      have hr := hr r rfl
      simp only [VmState.getReg, callxTarget] at hr
      rw [hcfg] at hr
      by_cases hd : frames.size + 1 ≥ B.cfg.maxCallDepth
      · simp only [stepOpView, Origin.up, Origin.map_eq, relabel, Array.size_map, hcfg, hd, ↓reduceIte, SameStep, and_self]
      by_cases hlo : regs[r.toNat]! < B.cfg.textVaddr
      · simp only [stepOpView, Origin.up, Origin.map_eq, relabel, VmState.getReg, Array.size_map, hcfg, hd, hlo, ↓reduceIte, SameStep, and_self]
      have hr := hr hlo
      by_cases ht : (regs[r.toNat]! - B.cfg.textVaddr).toNat / 8 < R.numSlots
      · obtain ⟨t1, t2⟩ := hr ht
        have e1 : ¬ (regs[r.toNat]! - B.cfg.textVaddr).toNat / 8 ≥ R.numSlots := by omega
        have e2 : ¬ (regs[r.toNat]! - B.cfg.textVaddr).toNat / 8 ≥ B.numSlots := by omega
        simp only [stepOpView, Origin.up, Origin.map_eq, relabel, IrOpView.slotSpan, VmState.getReg, Array.size_map, hcfg, hver, hd, hlo, e1, e2, ↓reduceIte, SameStep,
          PackedIrState.clearWins, t2, hp.lead _ t1, Bool.not_true, VmState.setReg, Array.map_push, h1, hp.low t1]
      · have e1 : (regs[r.toNat]! - B.cfg.textVaddr).toNat / 8 ≥ R.numSlots := by omega
        have e2 : (regs[r.toNat]! - B.cfg.textVaddr).toNat / 8 ≥ B.numSlots := by have := hp.le; omega
        simp only [stepOpView, Origin.up, Origin.map_eq, relabel, VmState.getReg, Array.size_map, hcfg, hd, hlo, e1, e2, ↓reduceIte, SameStep, and_self]
    | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, IrOpView.slotSpan, VmState.getReg, hcfg, hver]
      split <;>
        simp only [SameStep, Origin.up, Origin.map_eq, relabel, PackedIrState.setReg, PackedIrState.invalidateWin, VmState.setReg, loadFaultVm, storeFaultVm, Bool.false_and, h1, and_self]
    | endian _ _ =>
      simp only [stepOpView, Origin.up, Origin.map_eq, relabel, IrOpView.slotSpan, VmState.getReg, SameStep, PackedIrState.setReg, PackedIrState.invalidateWin, VmState.setReg, Bool.false_and, h1]
    | _ => simp only [Bool.false_eq_true] at h2

/-- A direct call in place of an indirect one. -/
theorem follows_direct (hp : Pair φ B R) {r : Reg} {g : UInt32} {s : PackedIrState} (hs : NoCache s) (hlo : ¬ s.vm.getReg r < B.cfg.textVaddr)
    (hg : φ.at g.toNat = callxTarget B (s.vm.getReg r)) (h1 : φ.at (s.vm.pc + 1) = φ.at s.vm.pc + 1) (hB : callxTarget B (s.vm.getReg r) < B.numSlots) (hR : g.toNat < R.numSlots)
    (he : (R.getSlot g.toNat == .empty) = false) (hd : ¬ s.vm.frames.size + 1 ≥ B.cfg.maxCallDepth) :
    SameStep φ (stepOpView R sys (.callImm g) s false) (stepOpView B sys (.callReg r) (φ.up s) false) := by
  obtain ⟨⟨regs, pc, cu, frames, mem, fv, fl, fk, rd, rp⟩, w0, w1, wm⟩ := s
  obtain ⟨rfl, rfl, rfl⟩ : wm = false ∧ w0 = none ∧ w1 = none := ⟨hs.warm, hs.win0, hs.win1⟩
  have hver := hp.ver
  have hcfg := hp.cfg
  simp only [VmState.getReg, callxTarget] at hlo hg hB
  dsimp only at h1 hd
  have e1 : ¬ g.toNat ≥ R.numSlots := by omega
  have e2 : ¬ (regs[r.toNat]! - B.cfg.textVaddr).toNat / 8 ≥ B.numSlots := by omega
  simp only [stepOpView, Origin.up, Origin.map_eq, relabel, IrOpView.slotSpan, VmState.getReg, Array.size_map, hcfg, hver, hd, hlo, e1, e2, he, ↓reduceIte, SameStep,
    PackedIrState.clearWins, hp.lead _ hB, Bool.not_true, VmState.setReg, Array.map_push, h1, hg, decide_false, Bool.or_false, Bool.false_eq_true, Bool.false_and]

/-- The state after a step keeps its caches empty, except that an indirect call may land between two instructions. -/
theorem step_plain {o : IrOpView} {s s' : PackedIrState} (hs : NoCache s) (hf : ∃ i, o = IrOpView.ofInsn i) (h : stepOpView R sys o s false = .cont s') :
    s'.win0 = none ∧ s'.win1 = none := by
  obtain ⟨i, rfl⟩ := hf
  have h0 := hs.win0
  have h1 := hs.win1
  cases i <;> simp only [stepOpView, IrOpView.ofInsn] at h <;> (repeat' split at h) <;> cases h <;>
    simp only [PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin, h0, h1, and_self]

/-! ## 2. What the certificate establishes -/

section
variable (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B R : PackedIrProg) (C : PhCert)

/-- From the state `t` with the marks `T` the residual stands for the original along every path, up to a kept state, the end of the program, a place where it gives up, or a state
of `V`. The flag says that the program may have invoked another one. -/
inductive PreP (V : Bool → PrefixState → Prop) : Bool → VmState → Marks → Prop where
  | kept (i : Bool) (t : VmState) (T : Marks) : isKept R C.K t = true → PreP V i t T
  | bail (t : VmState) (T : Marks) : t.pc < R.numSlots → R.getSlot t.pc = .callSyscall SYS_BAIL → PreP V false t T
  | phase (i : Bool) (t : VmState) (T : Marks) (n m : Nat) (z : PrefixState) : 0 < n → 0 < m → t.pc < R.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      glue c allow M C.φ B R n m ⟨t, T⟩ = some z → PreP V i z.t z.T → PreP V i t T
  | step (i : Bool) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks) : t.pc < R.numSlots → C.φ.at t.pc < B.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true → cstepOp M R (R.getSlot t.pc) t T = some (t', T') →
      PreP V (i || invokes (R.getSlot t.pc)) t' T' → PreP V i t T
  | stop (i : Bool) (t : VmState) (T : Marks) : t.pc < R.numSlots → C.φ.at t.pc < B.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true → (stopsAt M (R.getSlot t.pc) || ends R (R.getSlot t.pc) t T) = true → PreP V i t T
  | fork (i : Bool) (t : VmState) (T : Marks) (off : Int16) : t.pc < R.numSlots → C.φ.at t.pc < B.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true → condOff (R.getSlot t.pc) = some off →
      PreP V i { t with pc := jumpTargetPc t.pc off } T → PreP V i { t with pc := t.pc + 1 } T → PreP V i t T
  | widen (i : Bool) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks) : (∀ s, PrefixRel T s t → PrefixRel T' s t') → PreP V i t' T' → PreP V i t T
  | back (i j : Bool) (t : VmState) (T : Marks) (v : PrefixState) : (i = true → j = true) → V j v → (∀ s, PrefixRel T s t → PrefixRel v.T s v.t) → PreP V i t T

/-- `PreP` at a state that is not replaced by another one. -/
inductive HeadP (V : Bool → PrefixState → Prop) : Bool → VmState → Marks → Prop where
  | kept (i : Bool) (t : VmState) (T : Marks) : isKept R C.K t = true → HeadP V i t T
  | bail (t : VmState) (T : Marks) : t.pc < R.numSlots → R.getSlot t.pc = .callSyscall SYS_BAIL → HeadP V false t T
  | phase (i : Bool) (t : VmState) (T : Marks) (n m : Nat) (z : PrefixState) : 0 < n → 0 < m → t.pc < R.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      glue c allow M C.φ B R n m ⟨t, T⟩ = some z → PreP c allow M B R C V i z.t z.T → HeadP V i t T
  | step (i : Bool) (t : VmState) (T : Marks) (t' : VmState) (T' : Marks) : t.pc < R.numSlots → C.φ.at t.pc < B.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true → cstepOp M R (R.getSlot t.pc) t T = some (t', T') →
      PreP c allow M B R C V (i || invokes (R.getSlot t.pc)) t' T' → HeadP V i t T
  | stop (i : Bool) (t : VmState) (T : Marks) : t.pc < R.numSlots → C.φ.at t.pc < B.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true → (stopsAt M (R.getSlot t.pc) || ends R (R.getSlot t.pc) t T) = true → HeadP V i t T
  | fork (i : Bool) (t : VmState) (T : Marks) (off : Int16) : t.pc < R.numSlots → C.φ.at t.pc < B.numSlots → R.getSlot t.pc ≠ .callSyscall SYS_BAIL →
      followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true → condOff (R.getSlot t.pc) = some off →
      PreP c allow M B R C V i { t with pc := jumpTargetPc t.pc off } T → PreP c allow M B R C V i { t with pc := t.pc + 1 } T → HeadP V i t T
end

section
variable {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {C : PhCert}

/-- What is right after an invocation is right before one. -/
theorem PreP.weaken {V : Bool → PrefixState → Prop} {i : Bool} {t : VmState} {T : Marks} (h : PreP c allow M B R C V i t T) : ∀ j : Bool, (j = true → i = true) → PreP c allow M B R C V j t T := by
  induction h with
  | kept i t T h1 => exact fun j _ => .kept j t T h1
  | bail t T h1 h2 => intro j hj; cases j with
    | false => exact .bail t T h1 h2
    | true => exact absurd (hj rfl) (by decide)
  | phase i t T n m z h1 h2 h3 h4 h5 _ ih => exact fun j hj => .phase j t T n m z h1 h2 h3 h4 h5 (ih j hj)
  | step i t T t' T' h1 h2 h3 h4 h5 _ ih =>
    exact fun j hj => .step j t T t' T' h1 h2 h3 h4 h5 (ih _ fun h => by
      rw [Bool.or_eq_true] at h ⊢; exact h.imp hj id)
  | stop i t T h1 h2 h3 h4 h5 => exact fun j _ => .stop j t T h1 h2 h3 h4 h5
  | fork i t T off h1 h2 h3 h4 h5 _ _ ih1 ih2 => exact fun j hj => .fork j t T off h1 h2 h3 h4 h5 (ih1 j hj) (ih2 j hj)
  | widen i t T t' T' h1 _ ih => exact fun j hj => .widen j t T t' T' h1 (ih j hj)
  | back i k t T v h1 h2 h3 => exact fun j hj => .back j k t T v (fun h => h1 (hj h)) h2 h3

theorem HeadP.pre {V : Bool → PrefixState → Prop} {i : Bool} {t : VmState} {T : Marks} (h : HeadP c allow M B R C V i t T) : PreP c allow M B R C V i t T := by
  cases h with
  | kept _ _ _ h1 => exact .kept _ _ _ h1
  | bail _ _ h1 h2 => exact .bail _ _ h1 h2
  | phase _ _ _ n m z h1 h2 h3 h4 h5 h6 => exact .phase _ _ _ n m z h1 h2 h3 h4 h5 h6
  | step _ _ _ t' T' h1 h2 h3 h4 h5 h6 => exact .step _ _ _ t' T' h1 h2 h3 h4 h5 h6
  | stop _ _ _ h1 h2 h3 h4 h5 => exact .stop _ _ _ h1 h2 h3 h4 h5
  | fork _ _ _ off h1 h2 h3 h4 h5 h6 h7 => exact .fork _ _ _ off h1 h2 h3 h4 h5 h6 h7

theorem HeadP.weaken {V : Bool → PrefixState → Prop} {i : Bool} {t : VmState} {T : Marks} (h : HeadP c allow M B R C V i t T) (j : Bool) (hj : j = true → i = true) :
    HeadP c allow M B R C V j t T := by
  cases h with
  | kept _ _ _ h1 => exact .kept _ _ _ h1
  | bail _ _ h1 h2 => cases j with
    | false => exact .bail _ _ h1 h2
    | true => exact absurd (hj rfl) (by decide)
  | phase _ _ _ n m z h1 h2 h3 h4 h5 h6 => exact .phase _ _ _ n m z h1 h2 h3 h4 h5 (h6.weaken j hj)
  | step _ _ _ t' T' h1 h2 h3 h4 h5 h6 =>
    exact .step _ _ _ t' T' h1 h2 h3 h4 h5 (h6.weaken _ fun h => by rw [Bool.or_eq_true] at h ⊢; exact h.imp hj id)
  | stop _ _ _ h1 h2 h3 h4 h5 => exact .stop _ _ _ h1 h2 h3 h4 h5
  | fork _ _ _ off h1 h2 h3 h4 h5 h6 h7 => exact .fork _ _ _ off h1 h2 h3 h4 h5 (h6.weaken j hj) (h7.weaken j hj)

theorem PreP.mono {V W : Bool → PrefixState → Prop} (hVW : ∀ i v, V i v → W i v) {i : Bool} {t : VmState} {T : Marks} (h : PreP c allow M B R C V i t T) : PreP c allow M B R C W i t T := by
  induction h with
  | kept i t T h1 => exact .kept i t T h1
  | bail t T h1 h2 => exact .bail t T h1 h2
  | phase i t T n m z h1 h2 h3 h4 h5 _ ih => exact .phase i t T n m z h1 h2 h3 h4 h5 ih
  | step i t T t' T' h1 h2 h3 h4 h5 _ ih => exact .step i t T t' T' h1 h2 h3 h4 h5 ih
  | stop i t T h1 h2 h3 h4 h5 => exact .stop i t T h1 h2 h3 h4 h5
  | fork i t T off h1 h2 h3 h4 h5 _ _ ih1 ih2 => exact .fork i t T off h1 h2 h3 h4 h5 ih1 ih2
  | widen i t T t' T' h1 _ ih => exact .widen i t T t' T' h1 ih
  | back i j t T v h1 h2 h3 => exact .back i j t T v h1 (hVW _ _ h2) h3

theorem HeadP.mono {V W : Bool → PrefixState → Prop} (hVW : ∀ i v, V i v → W i v) {i : Bool} {t : VmState} {T : Marks} (h : HeadP c allow M B R C V i t T) : HeadP c allow M B R C W i t T := by
  cases h with
  | kept _ _ _ h1 => exact .kept _ _ _ h1
  | bail _ _ h1 h2 => exact .bail _ _ h1 h2
  | phase _ _ _ n m z h1 h2 h3 h4 h5 h6 => exact .phase _ _ _ n m z h1 h2 h3 h4 h5 (h6.mono hVW)
  | step _ _ _ t' T' h1 h2 h3 h4 h5 h6 => exact .step _ _ _ t' T' h1 h2 h3 h4 h5 (h6.mono hVW)
  | stop _ _ _ h1 h2 h3 h4 h5 => exact .stop _ _ _ h1 h2 h3 h4 h5
  | fork _ _ _ off h1 h2 h3 h4 h5 h6 h7 => exact .fork _ _ _ off h1 h2 h3 h4 h5 (h6.mono hVW) (h7.mono hVW)

/-- A covered state is covered by one that is not replaced. -/
theorem PreP.head {V : Bool → PrefixState → Prop} (hV : ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T) {i : Bool} {t : VmState} {T : Marks} (h : PreP c allow M B R C V i t T) :
    ∀ {s : VmState}, PrefixRel T s t → ∃ t' T', HeadP c allow M B R C V i t' T' ∧ PrefixRel T' s t' := by
  induction h with
  | kept i t T h1 => exact fun hr => ⟨t, T, .kept i t T h1, hr⟩
  | bail t T h1 h2 => exact fun hr => ⟨t, T, .bail t T h1 h2, hr⟩
  | phase i t T n m z h1 h2 h3 h4 h5 h6 _ => exact fun hr => ⟨t, T, .phase i t T n m z h1 h2 h3 h4 h5 h6, hr⟩
  | step i t T t' T' h1 h2 h3 h4 h5 h6 _ => exact fun hr => ⟨t, T, .step i t T t' T' h1 h2 h3 h4 h5 h6, hr⟩
  | stop i t T h1 h2 h3 h4 h5 => exact fun hr => ⟨t, T, .stop i t T h1 h2 h3 h4 h5, hr⟩
  | fork i t T off h1 h2 h3 h4 h5 h6 h7 _ _ => exact fun hr => ⟨t, T, .fork i t T off h1 h2 h3 h4 h5 h6 h7, hr⟩
  | widen i t T t' T' h1 _ ih => exact fun hr => ih (h1 _ hr)
  | back i j t T v h1 h2 h3 => exact fun hr => ⟨v.t, v.T, (hV j v h2).weaken i h1, h3 _ hr⟩

/-! ### The replay -/

def PhBudget.states (b : PhBudget) (i : Bool) : Array PrefixState := if i then b.headsI.states else b.heads.states
def PhBudget.recorded (b : PhBudget) (i : Bool) (v : PrefixState) : Prop := v ∈ b.states i

def GrownP (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B R : PackedIrProg) (C : PhCert) (a r : PhBudget) : Prop :=
  (∀ i v, a.recorded i v → r.recorded i v) ∧ ∀ i v, r.recorded i v → a.recorded i v ∨ HeadP c allow M B R C r.recorded i v.t v.T

theorem GrownP.trans {a b r : PhBudget} (h1 : GrownP c allow M B R C a b) (h2 : GrownP c allow M B R C b r) : GrownP c allow M B R C a r := by
  refine ⟨fun i v h => h2.1 i v (h1.1 i v h), fun i v h => ?_⟩
  rcases h2.2 i v h with h | h
  · rcases h1.2 i v h with h | h
    · exact .inl h
    · exact .inr (h.mono h2.1)
  · exact .inr h

/-- What an arrival establishes. -/
theorem arriveAt_spec (h hI : Heads) (i : Bool) (x : PrefixState) (a b : Nat) :
    (arriveAt h hI i x = none → ∃ v, (⟨a, b, h, hI⟩ : PhBudget).recorded i v ∧ covers v x = true) ∧
    ∀ y h' hI', arriveAt h hI i x = some (y, h', hI') →
      (∀ s, PrefixRel x.T s x.t → PrefixRel y.T s y.t) ∧
      (∀ j v, (⟨a, b, h', hI'⟩ : PhBudget).recorded j v ↔ (⟨a, b, h, hI⟩ : PhBudget).recorded j v ∨ ((⟨a, b, h', hI'⟩ : PhBudget).recorded j v ∧ j = i ∧ v = y)) := by
  unfold arriveAt
  cases i with
  | false =>
    obtain ⟨h1, h2⟩ := h.arrive_spec x
    refine ⟨fun hn => ?_, fun y h' hI' he => ?_⟩
    · obtain ⟨v, hv, hc⟩ := h1 (by simpa using hn)
      exact ⟨v, hv, hc⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at he
      obtain ⟨⟨y1, k⟩, he, e⟩ := he
      cases e
      obtain ⟨g1, g2⟩ := h2 _ _ he
      refine ⟨g1, fun j v => ⟨fun hv => ?_, fun hv => hv.elim (fun hv => ?_) (·.1)⟩⟩
      · cases j with
        | true => exact .inl hv
        | false =>
          rcases g2 with ⟨-, rfl⟩ | g2
          · exact .inl hv
          · have hv' : v ∈ k.states := hv
            rw [g2, Array.mem_push] at hv'
            exact hv'.elim .inl fun e => .inr ⟨hv, rfl, e⟩
      · cases j with
        | true => exact hv
        | false =>
          rcases g2 with ⟨-, rfl⟩ | g2
          · exact hv
          · show v ∈ k.states; rw [g2]; exact Array.mem_push_of_mem _ hv
  | true =>
    obtain ⟨h1, h2⟩ := hI.arrive_spec x
    refine ⟨fun hn => ?_, fun y h' hI' he => ?_⟩
    · obtain ⟨v, hv, hc⟩ := h1 (by simpa using hn)
      exact ⟨v, hv, hc⟩
    · simp only [↓reduceIte, Option.map_eq_some_iff] at he
      obtain ⟨⟨y1, k⟩, he, e⟩ := he
      cases e
      obtain ⟨g1, g2⟩ := h2 _ _ he
      refine ⟨g1, fun j v => ⟨fun hv => ?_, fun hv => hv.elim (fun hv => ?_) (·.1)⟩⟩
      · cases j with
        | false => exact .inl hv
        | true =>
          rcases g2 with ⟨-, rfl⟩ | g2
          · exact .inl hv
          · have hv' : v ∈ k.states := hv
            rw [g2, Array.mem_push] at hv'
            exact hv'.elim .inl fun e => .inr ⟨hv, rfl, e⟩
      · cases j with
        | false => exact hv
        | true =>
          rcases g2 with ⟨-, rfl⟩ | g2
          · exact hv
          · show v ∈ k.states; rw [g2]; exact Array.mem_push_of_mem _ hv

/-- One step of the certificate, seen from its result `r`. -/
theorem phStep_pre (y : PhState) (b b' : PhBudget) (o : JoinExplore.Out PhState) (h : phStep c allow M B R C y b = .ok (o, b')) (r : PhBudget) (hr : GrownP c allow M B R C b' r)
    (hs : ∀ z ∈ o.succs, PreP c allow M B R C r.recorded z.inv z.x.t z.x.T) :
    GrownP c allow M B R C b r ∧ PreP c allow M B R C r.recorded y.inv y.x.t y.x.T := by
  obtain ⟨steps, forks, h0, hI⟩ := b
  obtain ⟨x, i, l⟩ := y
  obtain ⟨hnone, hsome⟩ := arriveAt_spec h0 hI i x steps forks
  simp only [phStep] at h
  split at h
  · rename_i hn
    cases h
    obtain ⟨v, hv, hc⟩ := hnone hn
    exact ⟨hr, .back _ _ _ _ v id (hr.1 _ v hv) (covers_sound hc)⟩
  rename_i t T h1 hI1 ha
  obtain ⟨hw, hrec⟩ := hsome _ _ _ ha
  have key : (∀ j, b'.states j = (⟨steps, forks, h1, hI1⟩ : PhBudget).states j) → HeadP c allow M B R C r.recorded i t T →
      GrownP c allow M B R C ⟨steps, forks, h0, hI⟩ r ∧ PreP c allow M B R C r.recorded i x.t x.T := by
    intro hst hp
    have e : ∀ j v, b'.recorded j v ↔ (⟨steps, forks, h1, hI1⟩ : PhBudget).recorded j v := fun j v => by unfold PhBudget.recorded; rw [hst]
    refine ⟨⟨fun j v hv => hr.1 j v ((e j v).mpr ((hrec j v).mpr (.inl hv))), fun j v hv => ?_⟩, .widen _ _ _ _ _ hw hp.pre⟩
    rcases hr.2 j v hv with h | h
    · rcases (hrec j v).mp ((e j v).mp h) with h | ⟨-, rfl, rfl⟩
      · exact .inl h
      · exact .inr hp
    · exact .inr h
  have note : ∀ (op : IrOpView) (k : Bool) (p q : Nat) (j : Bool),
      (⟨p, q, h1.note C.G op t k, hI1.note C.G op t k⟩ : PhBudget).states j = (⟨steps, forks, h1, hI1⟩ : PhBudget).states j := by
    intro op k p q j; unfold PhBudget.states; cases j <;> exact Heads.note_states _ _ _ _ _
  split at h
  · rename_i hk; cases h
    exact key (fun _ => rfl) (.kept _ _ _ hk)
  split at h
  · cases h
  rename_i hg
  simp only [not_or, Decidable.not_not] at hg
  split at h
  · rename_i hb
    split at h
    · cases h
    · rename_i hi; cases h
      have hi : i = false := by simpa using hi
      subst hi
      exact key (fun _ => rfl) (.bail _ _ hg.1 hb)
  rename_i hnb
  split at h
  · rename_i n m hH
    split at h
    · cases h
    rename_i hnm
    simp only [not_or] at hnm
    split at h
    · rename_i z hz; cases h
      exact key (fun _ => rfl) (.phase _ _ _ n m z (Nat.pos_of_ne_zero hnm.1) (Nat.pos_of_ne_zero hnm.2) hg.1 hnb hz (hs _ List.mem_cons_self))
    · cases h
  split at h
  rotate_left
  · cases h
  rename_i hf
  split at h
  · rename_i off hoff
    split at h
    · cases h
    · cases h
      exact key (fun j => note _ _ _ _ j) (.fork _ _ _ off hg.1 hg.2.1 hnb hf (forkOff_condOff hoff) (hs _ List.mem_cons_self) (hs _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  split at h
  · rename_i he; cases h
    exact key (fun _ => rfl) (.stop _ _ _ hg.1 hg.2.1 hnb hf he)
  split at h
  · cases h
  · rename_i t' T' hstep; cases h
    exact key (fun j => note _ _ _ _ j) (.step _ _ _ t' T' hg.1 hg.2.1 hnb hf hstep (hs _ List.mem_cons_self))

/-- What an accepted certificate says. -/
structure Accepted (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (B R : PackedIrProg) (C : PhCert) (L : BitSet) (t : VmState) (T : Marks) : Prop where
  pair : Pair C.φ B R
  tab  : C.φ.n + C.φ.tab.size ≤ R.numSlots
  kept : keptOk C.φ M.stops L B R C.K = true
  pre  : ∃ V, PreP c allow M B R C V false t T ∧ ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T

theorem certPhases_accepted {L : BitSet} {lim : PrefixLimits} {t : VmState} {T : Marks} (h : certPhases c allow M B R C L lim t T = none) : Accepted c allow M B R C L t T := by
  unfold certPhases at h
  split at h
  · cases h
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hg
  split at h
  rotate_left
  · cases h
  rename_i r hr
  obtain ⟨k1, k2⟩ := JoinExplore.explore_good' _ prefixPolicy (GrownP c allow M B R C) (fun r (y : PhState) => PreP c allow M B R C r.recorded y.inv y.x.t y.x.T)
    (fun _ => ⟨fun _ _ h => h, fun _ _ h => .inl h⟩) (fun _ _ _ h1 h2 => h1.trans h2) (fun _ => ⟨fun _ _ h => h, fun _ _ h => .inl h⟩)
    (fun y a o a' hs r hr hg => phStep_pre y a a' o hs r hr hg) (by
      intro x y z hj r hz
      simp only [phMachine, Option.map_eq_some_iff] at hj
      obtain ⟨⟨t', T'⟩, hj, rfl⟩ := hj
      obtain ⟨h1, h2⟩ := joinState_sound hj
      dsimp only at hz
      exact ⟨.widen _ _ _ _ _ h1 (hz.weaken _ fun h => by rw [h]; rfl), .widen _ _ _ _ _ h2 (hz.weaken _ fun h => by rw [h, Bool.or_true])⟩) _ ⟨⟨t, T⟩, false, []⟩ _ r hr
  refine ⟨⟨g1, g2, g3, g4, fun x hx => allBelow_spec _ _ g6 x hx⟩, g5, g7, r.recorded, k2, fun i v hv => (k1.2 i v hv).resolve_left ?_⟩
  intro h0
  have h0 : v ∈ (#[] : Array PrefixState) := by cases i <;> exact h0
  cases h0 with
  | mk h0 => cases h0

end

#trjitt_verify_axioms follows_step
#trjitt_verify_axioms certPhases_accepted

end Trjitt.Ir.SlotSpec
