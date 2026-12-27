-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecPhaseSound

/-!
# A residual with phases stands for the original program (`Trjitt.Ir.SlotSpec`)

`phases_sound` is the guarantee, for every budget. `SlotSpecPhaseSound` has what a certificate establishes (`certPhases_accepted`) and one step in both programs (`follows_step`).
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend

variable {φ : Origin} {B R : PackedIrProg} {sys : SyscallHandler}

/-! ## 1. Ends of the program -/

theorem ends_halt {o : IrOpView} {s : PackedIrState} {t : VmState} {T : Marks} (hr : PrefixRel T s.vm t) (h : ends R o t T = true) : ∃ c v, stepOpView R sys o s false = .halt c v := by
  have hreg : ∀ r, T.reg r = false → s.vm.regs[r.toNat]! = t.getReg r := fun r h => hr.regs.vals r h
  unfold ends at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · unfold faults at h
    split at h
    · rename_i w d r f
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
      have e : ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.loadWithCfg R.cfg w (({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg r + sextInt64 f.toInt) = none := by
        show s.vm.mem.loadWithCfg R.cfg w (s.vm.regs[r.toNat]! + _) = none
        rw [hreg r h.1, loadWithCfg_eq_locateAll _ _ _ _, hr.mem.locateAll_eq, h.2]; rfl
      simp only [stepOpView, e]; exact ⟨_, _, rfl⟩
    · rename_i w r q f
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have e : ∀ v, s.vm.mem.storeWithCfg R.cfg w (s.vm.regs[r.toNat]! + sextInt64 f.toInt) v = none := fun v => by
        rw [hreg r h.1, storeWithCfg_eq_locateAll _ _ _ _ _, hr.mem.locateAll_eq]
        have h2 := h.2
        split at h2
        · rename_i hl; rw [hl]; rfl
        · rename_i loc o hl
          rw [hl]
          cases loc with
          | flat rid =>
            cases rid <;> simp only [getLoc, getRegion, Bool.or_false, Bool.or_true, Bool.not_eq_true'] at h2 <;>
              simp only [Option.bind, storeAtAll, storeAt, hr.mem.stack.writable, hr.mem.input.writable, hr.mem.heap.writable, h2, Bool.false_eq_true, ↓reduceIte]
          | ext idx =>
            obtain ⟨_, hidx⟩ := locateAll_bound _ _ _ _ _ _ hl
            have hwr := (hr.mem.ext idx (hidx idx rfl)).writable
            simp only [getLoc, Bool.or_false, Bool.not_eq_true'] at h2
            simp only [Option.bind, storeAtAll, hwr, h2, Bool.false_eq_true, ↓reduceIte]
      simp only [stepOpView, VmState.getReg, e]; exact ⟨_, _, rfl⟩
    · rename_i w r f i
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have e : ∀ v, s.vm.mem.storeWithCfg R.cfg w (s.vm.regs[r.toNat]! + sextInt64 f.toInt) v = none := fun v => by
        rw [hreg r h.1, storeWithCfg_eq_locateAll _ _ _ _ _, hr.mem.locateAll_eq]
        have h2 := h.2
        split at h2
        · rename_i hl; rw [hl]; rfl
        · rename_i loc o hl
          rw [hl]
          cases loc with
          | flat rid =>
            cases rid <;> simp only [getLoc, getRegion, Bool.or_false, Bool.or_true, Bool.not_eq_true'] at h2 <;>
              simp only [Option.bind, storeAtAll, storeAt, hr.mem.stack.writable, hr.mem.input.writable, hr.mem.heap.writable, h2, Bool.false_eq_true, ↓reduceIte]
          | ext idx =>
            obtain ⟨_, hidx⟩ := locateAll_bound _ _ _ _ _ _ hl
            have hwr := (hr.mem.ext idx (hidx idx rfl)).writable
            simp only [getLoc, Bool.or_false, Bool.not_eq_true'] at h2
            simp only [Option.bind, storeAtAll, hwr, h2, Bool.false_eq_true, ↓reduceIte]
      simp only [stepOpView, VmState.getReg, e]; exact ⟨_, _, rfl⟩
    · cases h
  · split at h
    · have h0 : s.vm.frames.size = 0 := by rw [hr.frames.size]; simpa using h
      have h1 : ¬ s.vm.frames.size > 0 := by omega
      simp only [stepOpView, h1, ↓reduceIte]; exact ⟨_, _, rfl⟩
    · cases h

theorem follows_canon {p : Nat} {op o : IrOpView} (h : slotFollows φ B R p op o = true) : o = .empty ∨ ∃ i, o = IrOpView.ofInsn i := by
  unfold slotFollows at h
  dsimp only at h
  split at h
  · exact .inr ⟨.jcc64Imm _ _ _ _, rfl⟩
  · exact .inr ⟨.jcc64Reg _ _ _ _, rfl⟩
  · exact .inr ⟨.jcc32Imm _ _ _ _, rfl⟩
  · exact .inr ⟨.jcc32Reg _ _ _ _, rfl⟩
  · exact .inr ⟨.ja _, rfl⟩
  · rename_i g g'; exact .inr ⟨.callImm g'.toNat, by simp [IrOpView.ofInsn]⟩
  · exact .inr ⟨.lddw _ _, rfl⟩
  · exact .inr ⟨.exit, rfl⟩
  · exact .inl rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, h2⟩ := h
    cases op with
    | alu64Imm a b c => exact .inr ⟨.alu64Imm a b c, rfl⟩
    | alu64Reg a b c => exact .inr ⟨.alu64Reg a b c, rfl⟩
    | alu32Imm a b c => exact .inr ⟨.alu32Imm a b c, rfl⟩
    | alu32Reg a b c => exact .inr ⟨.alu32Reg a b c, rfl⟩
    | endian a b => exact .inr ⟨.endian a b, rfl⟩
    | ldx a b c d => exact .inr ⟨.ldx a b c d, rfl⟩
    | stx a b c d => exact .inr ⟨.stx a b c d, rfl⟩
    | stImm a b c d => exact .inr ⟨.stImm a b c d, rfl⟩
    | callSyscall a => exact .inr ⟨.callSyscall a, rfl⟩
    | callReg a => exact .inr ⟨.callReg a, rfl⟩
    | _ => simp only [Bool.false_eq_true] at h2

/-- A slot follows the original's, or is a direct call in place of an indirect one. -/
theorem followsAt_cases {op o : IrOpView} {t : VmState} {T : Marks} (h : followsAt φ B R op o t T = true) :
    (slotFollows φ B R t.pc op o = true ∧ ∀ r, o = .callReg r → T.reg r = false ∧ callxTarget B (t.getReg r) < φ.n) ∨
    ∃ r g, op = .callReg r ∧ o = .callImm g ∧ T.reg r = false ∧ ¬ t.getReg r < B.cfg.textVaddr ∧ φ.at g.toNat = callxTarget B (t.getReg r) ∧ φ.at g.toNat < B.numSlots ∧ φ.at (t.pc + 1) = φ.at t.pc + 1 := by
  unfold followsAt at h
  split at h
  · rename_i r g
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
    exact .inr ⟨r, g, rfl, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · rename_i r q
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    refine .inl ⟨?_, fun r' e => by cases e; exact ⟨h1, h2⟩⟩
    unfold slotFollows
    simp only [h3, decide_true, Bool.and_self]
  · rename_i hn1 hn2
    refine .inl ⟨h, fun r e => ?_⟩
    subst e
    -- the original's slot is the same indirect call then
    unfold slotFollows at h
    split at h <;> try (first | contradiction | (rename_i e; cases e; done))
    all_goals first
      | (rename_i e _; cases e; done)
      | skip
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h
    exact absurd rfl (hn2 r r rfl)

/-! ## 2. The invariant -/

section
variable {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {C : PhCert} {L : BitSet}

/-- What the host asserts of indirect calls in kept code: they enter one of the slots `L` of the original. -/
def KeptLand (R : PackedIrProg) (K L : BitSet) (n : Nat) (sys : SyscallHandler) (init : PackedIrState) : Prop :=
  ∀ m vm, packedSemantics.runState R sys m init = .halt .outOfCompute vm → vm.pc < R.numSlots → K.test vm.pc = true → ∀ r, R.getSlot vm.pc = .callReg r →
    ¬ vm.getReg r < R.cfg.textVaddr → callxTarget R (vm.getReg r) < R.numSlots →
      L.test (callxTarget R (vm.getReg r)) = true ∧ callxTarget R (vm.getReg r) < n ∧ R.isLeader (callxTarget R (vm.getReg r)) = true

variable (c allow M B R C) in
/-- What holds of every state of the residual between two moves. -/
structure InvP (V : Bool → PrefixState → Prop) (sys : SyscallHandler) (init : PackedIrState) (i : Bool) (s : PackedIrState) : Prop where
  plain : NoCache s
  wf    : RegsWf s.vm
  trace : ∃ n, ∀ m, packedSemantics.runState R sys (n + m) init = packedSemantics.runState R sys m s
  at'   : (∃ t T, PreP c allow M B R C V i t T ∧ PrefixRel T s.vm t) ∨ (inS C.K R.numSlots s.vm.pc = true ∧ FramesIn C.K R.numSlots s.vm.frames)

/-- What the residual and the original do next. -/
def SameCalls (R B : PackedIrProg) (p q : Nat) : Prop :=
  ∀ h, (p < R.numSlots ∧ R.getSlot p = .callSyscall h) ↔ (q < B.numSlots ∧ B.getSlot q = .callSyscall h)

private theorem calls_follow {p : Nat} (hr : p < R.numSlots) (hb : φ.at p < B.numSlots)
    (h : slotFollows φ B R p (B.getSlot (φ.at p)) (R.getSlot p) = true) :
    SameCalls R B p (φ.at p) := by
  intro hash
  simp only [hr, hb, true_and]
  generalize R.getSlot p = o at h ⊢
  generalize B.getSlot (φ.at p) = op at h ⊢
  unfold slotFollows at h
  dsimp only at h
  split at h
  rotate_right
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1]
  all_goals exact ⟨(fun e => by cases e), (fun e => by cases e)⟩

inductive Move (c : SyscallCfg) (allow : UInt32 → Bool) (φ : Origin) (B R : PackedIrProg) (sys sys' : SyscallHandler) (I : Bool → PackedIrState → Prop) (i : Bool) (s : PackedIrState) : Prop where
  | bail : i = false → s.vm.pc < R.numSlots → R.getSlot s.vm.pc = .callSyscall SYS_BAIL → Move c allow φ B R sys sys' I i s
  | lock (j : Bool) : SameCalls R B s.vm.pc (φ.at s.vm.pc) → (s.vm.pc < R.numSlots → R.getSlot s.vm.pc ≠ .callSyscall SYS_BAIL) → (i = true → j = true) → (j = false → invokes (R.getSlot s.vm.pc) = false) →
      (∀ k v, stepPackedIr R sys s = .halt k v → v.pc = s.vm.pc) →
      SameStep φ (stepPackedIr R sys s) (stepPackedIr B sys (φ.up s)) → (∀ s', stepPackedIr R sys s = .cont s' → I j s') → Move c allow φ B R sys sys' I i s
  | phase (s' : PackedIrState) : I i s' → Twin R sys sys' s s' → Leads B sys (φ.up s) (φ.up s') → Move c allow φ B R sys sys' I i s
  | die : Dies c allow R sys s → Dies c allow B sys (φ.up s) → Move c allow φ B R sys sys' I i s

theorem Origin.at_high (φ : Origin) {n p : Nat} (h : φ.n + φ.tab.size ≤ n) (hp : n ≤ p) : φ.at p = p := by
  unfold Origin.at
  have h1 : ¬ p < φ.n := by omega
  simp only [h1, ↓reduceIte]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

theorem steps_eq (hp : Pair φ B R) {s : PackedIrState} (hs : NoCache s) (hcu : ¬ s.vm.cu ≤ 0) (h1 : s.vm.pc < R.numSlots) (h2 : φ.at s.vm.pc < B.numSlots) :
    stepPackedIr R sys s = stepOpView R sys (R.getSlot s.vm.pc) s false ∧ stepPackedIr B sys (φ.up s) = stepOpView B sys (B.getSlot (φ.at s.vm.pc)) (φ.up s) false := by
  have e : ∀ u : PackedIrState, u.coldMidBlock = false → ({ u with coldMidBlock := false } : PackedIrState) = u := fun u h => by cases u; simp only at h; subst h; rfl
  constructor
  · rw [step_warm R sys s hcu h1 hs.warm, e _ hs.warm]
  · rw [step_warm B sys (φ.up s) hcu h2 hs.warm, e (φ.up s) hs.warm]; rfl

theorem InvP.next {V : Bool → PrefixState → Prop} {init s s' : PackedIrState} {i : Bool} (h : InvP B R c allow M C V sys init i s) (hs : stepPackedIr R sys s = .cont s') :
    ∃ n, ∀ m, packedSemantics.runState R sys (n + m) init = packedSemantics.runState R sys m s' := by
  obtain ⟨n, hn⟩ := h.trace
  exact ⟨n + 1, fun m => by rw [show n + 1 + m = n + (m + 1) by omega, hn (m + 1), runState_succ_cont R sys m s s' hs]⟩

/-- A halt keeps the pc of the slot it happened at. -/
theorem halt_pc {s : PackedIrState} {k : ExitCode} {v : VmState} (hs : NoCache s) (hc : s.vm.pc < R.numSlots → R.getSlot s.vm.pc = .empty ∨ ∃ i, R.getSlot s.vm.pc = IrOpView.ofInsn i)
    (h : stepPackedIr R sys s = .halt k v) : v.pc = s.vm.pc := by
  by_cases hcu : s.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte] at h; cases h; rfl
  by_cases hlt : s.vm.pc < R.numSlots
  · rw [step_warm R sys s hcu hlt hs.warm] at h
    rcases hc hlt with e | ⟨i, e⟩
    · rw [e] at h; simp only [stepOpView] at h; cases h; rfl
    · rw [e] at h
      cases i <;> simp only [stepOpView, IrOpView.ofInsn] at h <;> (repeat' split at h) <;> cases h <;> rfl
  · simp only [stepPackedIr, hcu, Nat.le_of_not_gt hlt, ↓reduceIte] at h; cases h; rfl

theorem followsAt_canon {op o : IrOpView} {t : VmState} {T : Marks} (h : followsAt φ B R op o t T = true) : o = .empty ∨ ∃ i, o = IrOpView.ofInsn i := by
  rcases followsAt_cases h with ⟨h1, _⟩ | ⟨r, g, _, e, _⟩
  · exact follows_canon h1
  · exact .inr ⟨.callImm g.toNat, by rw [e]; simp [IrOpView.ofInsn]⟩

/-- **The next move**, from any state of the invariant that has units left. -/
theorem InvP.move {t0 : VmState} {T0 : Marks} (ha : Accepted c allow M B R C L t0 T0) {sys' : SyscallHandler} (hq : SameOutside sys sys') (hM : M.Sound sys) (hX : Exact c allow sys) (hY : ExactPoor c allow sys) (hsys : SyscallPcWf sys) (hb : Blind sys)
    {V : Bool → PrefixState → Prop} (hV : ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T) {init : PackedIrState} (hland : KeptLand R C.K L C.φ.n sys init)
    {i : Bool} {s : PackedIrState} (h : InvP B R c allow M C V sys init i s) (hcu : ¬ s.vm.cu ≤ 0) : Move c allow C.φ B R sys sys' (InvP B R c allow M C V sys init) i s := by
  have hp := ha.pair
  have kept : inS C.K R.numSlots s.vm.pc = true → FramesIn C.K R.numSlots s.vm.frames → Move c allow C.φ B R sys sys' (InvP B R c allow M C V sys init) i s := by
    intro hin hfr
    by_cases hlt : s.vm.pc < R.numSlots
    rotate_left
    · have e := C.φ.at_high ha.tab (Nat.le_of_not_lt hlt)
      have hB : (C.φ.up s).vm.pc ≥ B.numSlots := by show C.φ.at s.vm.pc ≥ _; rw [e]; have := hp.le; omega
      have hR : s.vm.pc ≥ R.numSlots := by omega
      have hcu' : ¬ (C.φ.up s).vm.cu ≤ 0 := hcu
      refine .lock true (fun _ => ⟨fun h => absurd h.1 hlt, fun h => absurd h.1 (Nat.not_lt.mpr hB)⟩) (fun h => absurd h hlt) (fun _ => rfl) (fun e => by cases e) (fun k v => halt_pc h.plain fun h => absurd h hlt) ?_ fun s' hs' => ?_
      · simp only [stepPackedIr, hcu, hcu', hB, hR, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · simp only [stepPackedIr, hcu, hR, ↓reduceIte] at hs'; cases hs'
    have hK := inS_test hin hlt
    have hk := allBelow_spec _ _ ha.kept _ hlt
    simp only [hK, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
    obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hk
    have hnb : R.getSlot s.vm.pc ≠ .callSyscall SYS_BAIL := fun e => by rw [e] at k2; revert k2; decide
    obtain ⟨eR, eB⟩ := steps_eq (sys := sys) hp h.plain hcu hlt k1
    obtain ⟨n0, hn0⟩ := h.trace
    have stand : packedSemantics.runState R sys n0 init = .halt .outOfCompute s.vm := (hn0 0).trans (runState_zero R sys s)
    have hr : ∀ r, R.getSlot s.vm.pc = .callReg r → ¬ s.vm.getReg r < R.cfg.textVaddr → callxTarget R (s.vm.getReg r) < R.numSlots →
        L.test (callxTarget R (s.vm.getReg r)) = true ∧ callxTarget R (s.vm.getReg r) < C.φ.n ∧ R.isLeader (callxTarget R (s.vm.getReg r)) = true := hland n0 s.vm stand hlt hK
    refine .lock true (calls_follow hlt k1 k3) (fun _ => hnb) (fun _ => rfl) (fun e => by cases e) (fun k v => halt_pc h.plain fun _ => follows_canon k3) ?_ fun s' hs' => ?_
    · rw [eR, eB]
      exact follows_step hp hb h.plain k3 fun r e g1 g2 => by have := hr r e g1 g2; rw [hp.n] at this; exact ⟨this.2.1, this.2.2⟩
    · have hs0 := hs'
      rw [eR] at hs'
      rcases follows_canon k3 with he | hi
      · rw [he] at hs'; simp only [stepOpView] at hs'; cases hs'
      have hw := step_plain h.plain hi hs'
      have hwf := (stepOpView_preserves_regsWf R sys hsys _ (st := s) false h.wf).1 hs'
      obtain ⟨j, hj⟩ := hi
      rw [hj] at hs' k4
      have htr := h.next hs0
      rcases stepOpView_ofInsn_kept M.stops R sys hsys hM.halt C.K j s s' h.wf k4 hfr hs' with ⟨r, rfl, hflag, hpc', hlo, hhi, hfr'⟩ | ⟨hwm, hin', hfr'⟩
      · obtain ⟨l1, l2, l3⟩ := hr r hj hlo (by rw [hpc'] at hhi; exact hhi)
        rw [show R.getSlot s.vm.pc = .callReg r from hj] at k5
        have hKt : C.K.test s'.vm.pc = true := by
          have := allBelow_spec _ _ k5 _ l2
          rw [hpc']; simpa only [l1, Bool.not_true, Bool.false_or] using this
        exact ⟨⟨by rw [hflag, hpc', l3]; rfl, hw.1, hw.2⟩, hwf, htr, .inr ⟨by simp only [inS, hKt, Bool.or_true], hfr'⟩⟩
      · exact ⟨⟨hwm, hw.1, hw.2⟩, hwf, htr, .inr ⟨hin', hfr'⟩⟩
  rcases h.at' with ⟨t, T, hpre, hrel⟩ | ⟨hin, hfr⟩
  rotate_left
  · exact kept hin hfr
  obtain ⟨t, T, hh, hrel⟩ := hpre.head hV hrel
  have hpc := hrel.pc
  -- a slot that is no direct call in place of an indirect one
  have same : ∀ (_ : t.pc < R.numSlots) (_ : C.φ.at t.pc < B.numSlots), followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true →
      (∀ r, R.getSlot t.pc = .callReg r → R.isLeader (callxTarget R (t.getReg r)) = true) → (∀ g, R.getSlot t.pc ≠ .callImm g) →
      SameStep C.φ (stepPackedIr R sys s) (stepPackedIr B sys (C.φ.up s)) := by
    intro h1 h2 hf hl hg
    rcases followsAt_cases hf with ⟨f1, f2⟩ | ⟨r, g, _, e, _⟩
    · obtain ⟨eR, eB⟩ := steps_eq (sys := sys) hp h.plain hcu (by rw [hpc]; exact h1) (by rw [hpc]; exact h2)
      rw [eR, eB, hpc]
      refine follows_step hp hb h.plain (by rw [hpc]; exact f1) fun r e _ _ => ?_
      obtain ⟨e1, e2⟩ := f2 r e
      have hreg : s.vm.getReg r = t.getReg r := hrel.regs.vals r e1
      have hct : callxTarget R (t.getReg r) = callxTarget B (t.getReg r) := by unfold callxTarget; rw [hp.cfg]
      rw [hreg]
      exact ⟨by rw [hct, ← hp.n]; exact e2, hl r e⟩
    · exact absurd e (hg g)
  have calls (h1 : t.pc < R.numSlots) (h2 : C.φ.at t.pc < B.numSlots)
      (hf : followsAt C.φ B R (B.getSlot (C.φ.at t.pc)) (R.getSlot t.pc) t T = true) :
      SameCalls R B s.vm.pc (C.φ.at s.vm.pc) := by
    rw [hpc]
    rcases followsAt_cases hf with ⟨h, _⟩ | ⟨_, _, e1, e2, _⟩
    · exact calls_follow h1 h2 h
    · intro hash
      rw [e1, e2]
      exact ⟨(fun h => by cases h.2), (fun h => by cases h.2)⟩
  cases hh with
  | kept _ _ _ hk =>
    simp only [isKept, Bool.and_eq_true] at hk
    exact kept (by rw [hpc]; exact hk.1) (framesIn_of_rel hrel.frames hk.2)
  | bail _ _ h1 h2 => exact .bail rfl (by rw [hpc]; exact h1) (by rw [hpc]; exact h2)
  | phase _ _ _ n m z h1 h2 h3 h4 h5 h6 =>
    rcases glue_sound hq hM hX hY h5 h1 h2 h.plain hrel with ⟨s', p1, p2, p3, p4⟩ | ⟨d1, d2⟩
    · refine .phase s' ⟨p1, by show 11 ≤ s'.vm.regs.size; rw [p2.regs.size]; exact p2.regs.wf, ?_, .inl ⟨_, _, h6, p2⟩⟩ p3 p4
      obtain ⟨n0, hn0⟩ := h.trace
      obtain ⟨J, _, hJ, _⟩ := p3.leads
      exact ⟨n0 + J, fun q => by rw [Nat.add_assoc, hn0, hJ]⟩
    · exact .die d1 d2
  | stop _ _ _ h1 h2 h3 h4 h5 =>
    obtain ⟨eR, _⟩ := steps_eq (sys := sys) hp h.plain hcu (by rw [hpc]; exact h1) (by rw [hpc]; exact h2)
    have hhalt : ∃ k v, stepPackedIr R sys s = .halt k v := by
      rw [eR, hpc]
      rw [Bool.or_eq_true] at h5
      rcases h5 with h5 | h5
      · cases hop : R.getSlot t.pc with
        | callSyscall q =>
          rw [hop] at h5
          simp only [stepOpView]
          cases hcall : sys q { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + IrOpView.slotSpan (.callSyscall q) } with
          | cont s' => exact absurd hcall (hM.halt q _ s' h5)
          | halt k v => exact ⟨_, _, rfl⟩
        | _ => rw [hop] at h5; cases h5
      · exact ends_halt hrel h5
    obtain ⟨k, v, hk⟩ := hhalt
    refine .lock true (calls h1 h2 h4) (fun _ => by rw [hpc]; exact h3) (fun _ => rfl) (fun e => by cases e) (fun k v => halt_pc h.plain fun _ => by rw [hpc]; exact followsAt_canon h4) (same h1 h2 h4 ?_ ?_) fun s' hs' => by rw [hk] at hs'; cases hs'
    · intro r e; rw [e] at h5; exact absurd h5 (by simp [stopsAt, ends, faults])
    · intro g e; rw [e] at h5; exact absurd h5 (by simp [stopsAt, ends, faults])
  | fork _ _ _ off h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨eR, _⟩ := steps_eq (sys := sys) hp h.plain hcu (by rw [hpc]; exact h1) (by rw [hpc]; exact h2)
    obtain ⟨b, hb'⟩ := fork_step R sys (R.getSlot s.vm.pc) s off (by rw [hpc]; exact h5)
    refine .lock i (calls h1 h2 h4) (fun _ => by rw [hpc]; exact h3) id (fun _ => by rw [hpc]; revert h5; cases R.getSlot t.pc <;> simp [condOff, invokes]) (fun k v => halt_pc h.plain fun _ => by rw [hpc]; exact followsAt_canon h4) (same h1 h2 h4 (fun r e => by rw [e] at h5; cases h5) (fun g e => by rw [e] at h5; cases h5)) fun s' hs' => ?_
    have htr := h.next hs'
    rw [eR, hb'] at hs'
    cases hs'
    refine ⟨⟨rfl, rfl, rfl⟩, h.wf, htr, .inl ?_⟩
    cases b with
    | true => exact ⟨_, T, h6, hrel.jump (s.vm.cu - 1) _ _ (by simp only [↓reduceIte]; rw [hpc])⟩
    | false => exact ⟨_, T, h7, hrel.jump (s.vm.cu - 1) _ _ (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpc])⟩
  | step _ _ _ t' T' h1 h2 h3 h4 h5 h6 =>
    obtain ⟨eR, eB⟩ := steps_eq (sys := sys) hp h.plain hcu (by rw [hpc]; exact h1) (by rw [hpc]; exact h2)
    have hstep : SameStep C.φ (stepPackedIr R sys s) (stepPackedIr B sys (C.φ.up s)) := by
      rcases followsAt_cases h4 with ⟨f1, f2⟩ | ⟨r, g, eB', eR', e1, e2, e3, e5, e4⟩
      · by_cases hg : ∃ g, R.getSlot t.pc = .callImm g
        · obtain ⟨g, hg⟩ := hg
          rw [eR, eB, hpc]
          exact follows_step hp hb h.plain (by rw [hpc]; exact f1) fun r e => by rw [hg] at e; cases e
        · refine same h1 h2 h4 (fun r e => ?_) fun g e => hg ⟨g, e⟩
          rw [e] at h5
          simp only [cstepOp] at h5
          split at h5
          · cases h5
          split at h5
          · rename_i hc; exact hc.2.2.2.2
          · cases h5
      · rw [eR, eB, hpc, eB', eR']
        rw [eR'] at h5
        simp only [cstepOp] at h5
        split at h5
        · cases h5
        rename_i hg1
        split at h5
        · cases h5
        rename_i hg2
        simp only [ge_iff_le, Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, Bool.not_eq_true] at hg1
        have hreg : s.vm.getReg r = t.getReg r := hrel.regs.vals r e1
        refine follows_direct hp h.plain (by rw [hreg]; exact e2) (by rw [hreg]; exact e3) (by rw [hpc]; exact e4) ?_ hg1.1 hg1.2 (by rw [hrel.frames.size, ← hp.cfg]; exact hg2)
        rw [hreg, ← e3]; exact e5
    refine .lock (i || invokes (R.getSlot t.pc)) (calls h1 h2 h4) (fun _ => by rw [hpc]; exact h3) (fun e => by rw [e]; rfl) (fun e => by rw [hpc]; exact (Bool.or_eq_false_iff.mp e).2)
      (fun k v => halt_pc h.plain fun _ => by rw [hpc]; exact followsAt_canon h4) hstep fun s' hs' => ?_
    have htr := h.next hs'
    rw [eR, hpc] at hs'
    obtain ⟨r1, r2⟩ := cstepOp_sound M R sys hM (R.getSlot t.pc) s t T t' T' hrel h5 s' hs'
    have hcan : ∃ j, R.getSlot t.pc = IrOpView.ofInsn j := by
      rcases followsAt_cases h4 with ⟨f1, _⟩ | ⟨r, g, _, e, _⟩
      · rcases follows_canon f1 with e | e
        · rw [e] at h5; simp only [cstepOp] at h5; cases h5
        · exact e
      · exact ⟨.callImm g.toNat, by rw [e]; simp [IrOpView.ofInsn]⟩
    have hw := step_plain h.plain hcan hs'
    exact ⟨⟨r2, hw.1, hw.2⟩, (stepOpView_preserves_regsWf R sys hsys _ (st := s) false h.wf).1 hs', htr, .inl ⟨t', T', h6, r1⟩⟩

/-! ## 3. The guarantee -/

/-- The residual stopped to give up: the host runs the original program instead. -/
def GaveUp (R : PackedIrProg) (v : VmState) : Prop := v.pc < R.numSlots ∧ R.getSlot v.pc = .callSyscall SYS_BAIL

/-- What a host asserts of its system calls. -/
structure PhaseHost (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (sys : SyscallHandler) : Prop where
  /-- The calls the model steps through have the effect it says. -/
  model : M.Sound sys
  /-- The calls a phase skips do what the reference handler does, for its price. -/
  exact : Exact c allow sys
  poor  : ExactPoor c allow sys
  pcWf  : SyscallPcWf sys
  /-- No call looks at the pc or the return addresses. -/
  blind : Blind sys
  /-- Giving up ends the run. -/
  bail  : ∀ s s', sys SYS_BAIL s ≠ .cont s'

theorem bail_step (hbail : ∀ s s', sys SYS_BAIL s ≠ .cont s') {s : PackedIrState} (hs : NoCache s) (hcu : ¬ s.vm.cu ≤ 0) (h1 : s.vm.pc < R.numSlots)
    (h2 : R.getSlot s.vm.pc = .callSyscall SYS_BAIL) : ∃ k v, stepPackedIr R sys s = .halt k v ∧ GaveUp R v := by
  rw [step_warm R sys s hcu h1 hs.warm, h2]
  simp only [stepOpView]
  cases hc : sys SYS_BAIL { s.vm with cu := s.vm.cu - 1, pc := s.vm.pc + IrOpView.slotSpan (.callSyscall SYS_BAIL) } with
  | cont s' => exact absurd hc (hbail _ s')
  | halt k v => exact ⟨_, _, rfl, h1, h2⟩

variable {t0 : VmState} {T0 : Marks} {V : Bool → PrefixState → Prop} {init : PackedIrState}

/-- What the residual ends with, the original ends with. -/
theorem forth (ha : Accepted c allow M B R C L t0 T0) (hh : PhaseHost c allow M sys) (hV : ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T) (hland : KeptLand R C.K L C.φ.n sys init) :
    ∀ (f : Nat) (i : Bool) (s : PackedIrState) (k : ExitCode) (v : VmState), InvP B R c allow M C V sys init i s → packedSemantics.runState R sys f s = .halt k v → k ≠ .outOfCompute →
      GaveUp R v ∨ (∃ f', packedSemantics.runState B sys f' (C.φ.up s) = .halt k (C.φ.map v)) ∨ (Dies c allow R sys s ∧ Dies c allow B sys (C.φ.up s)) := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro i s k v hi hr hk
    by_cases hcu : s.vm.cu ≤ 0
    · obtain ⟨w, hw⟩ := stops_cu (P := R) (sys := sys) hcu f
      rw [hw] at hr; cases hr; exact absurd rfl hk
    cases f with
    | zero => rw [runState_zero] at hr; cases hr; exact absurd rfl hk
    | succ f =>
      rcases hi.move ha (sys' := sys) (fun _ _ _ => rfl) hh.model hh.exact hh.poor hh.pcWf hh.blind hV hland hcu with ⟨-, h1, h2⟩ | ⟨j, -, -, -, -, -, hstep, hnext⟩ | ⟨s', hi', l1, l2⟩ | ⟨d1, d2⟩
      · obtain ⟨k', v', hs, hg⟩ := bail_step (sys := sys) hh.bail hi.plain hcu h1 h2
        simp only [PackedSemantics.runState, packedSemantics, hs] at hr
        cases hr; exact .inl hg
      · cases hs : stepPackedIr R sys s with
        | cont s' =>
          rw [runState_succ_cont R sys f s s' hs] at hr
          rw [hs] at hstep
          cases hb : stepPackedIr B sys (C.φ.up s) with
          | cont u =>
            rw [hb] at hstep
            have hstep : u = C.φ.up s' := hstep
            subst hstep
            exact (ih f (Nat.lt_succ_self f) j s' k v (hnext s' hs) hr hk).imp id
              (Or.imp (fun ⟨f', h⟩ => ⟨f' + 1, by rw [runState_succ_cont B sys f' _ _ hb]; exact h⟩) fun ⟨h1, h2⟩ => ⟨(leads_cont hs).dies h1, (leads_cont hb).dies h2⟩)
          | _ => rw [hb] at hstep; exact hstep.elim
        | halt k' v' =>
          simp only [PackedSemantics.runState, packedSemantics, hs] at hr
          cases hr
          rw [hs] at hstep
          cases hb : stepPackedIr B sys (C.φ.up s) with
          | halt k2 v2 =>
            rw [hb] at hstep
            obtain ⟨rfl, rfl⟩ : k2 = k ∧ v2 = C.φ.map v := hstep
            exact .inr (.inl ⟨1, by simp only [PackedSemantics.runState, packedSemantics, hb]⟩)
          | _ => rw [hb] at hstep; exact hstep.elim
        | _ => rw [hs] at hstep; cases stepPackedIr B sys (C.φ.up s) <;> exact hstep.elim
      · obtain ⟨J, j0, j1, j2⟩ := l1.leads
        by_cases g : f + 1 < J
        · obtain ⟨w, hw⟩ := j2 _ g; rw [hw] at hr; cases hr; exact absurd rfl hk
        rw [show f + 1 = J + (f + 1 - J) by omega, j1] at hr
        have l3 := l2
        obtain ⟨J', -, q1, -⟩ := l2
        exact (ih _ (by omega) i s' k v hi' hr hk).imp id (Or.imp (fun ⟨f', h⟩ => ⟨J' + f', by rw [q1]; exact h⟩) fun ⟨h1, h2⟩ => ⟨l1.leads.dies h1, l3.dies h2⟩)
      · exact .inr (.inr ⟨d1, d2⟩)

/-- What the original ends with, the residual ends with, if it does not give up. -/
theorem back (ha : Accepted c allow M B R C L t0 T0) (hh : PhaseHost c allow M sys) (hV : ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T) (hland : KeptLand R C.K L C.φ.n sys init) :
    ∀ (f : Nat) (i : Bool) (s : PackedIrState) (k : ExitCode) (v : VmState), InvP B R c allow M C V sys init i s → packedSemantics.runState B sys f (C.φ.up s) = .halt k v →
      k ≠ .outOfCompute → (∃ f' k' v', packedSemantics.runState R sys f' s = .halt k' v' ∧ (GaveUp R v' ∨ (k' = k ∧ v = C.φ.map v'))) ∨ (Dies c allow B sys (C.φ.up s) ∧ Dies c allow R sys s) := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro i s k v hi hr hk
    by_cases hcu : s.vm.cu ≤ 0
    · obtain ⟨w, hw⟩ := stops_cu (P := B) (sys := sys) (s := C.φ.up s) hcu f
      rw [hw] at hr; cases hr; exact absurd rfl hk
    cases f with
    | zero => rw [runState_zero] at hr; cases hr; exact absurd rfl hk
    | succ f =>
      rcases hi.move ha (sys' := sys) (fun _ _ _ => rfl) hh.model hh.exact hh.poor hh.pcWf hh.blind hV hland hcu with ⟨-, h1, h2⟩ | ⟨j, -, -, -, -, -, hstep, hnext⟩ | ⟨s', hi', l1, l2⟩ | ⟨d1, d2⟩
      · obtain ⟨k', v', hs, hg⟩ := bail_step (sys := sys) hh.bail hi.plain hcu h1 h2
        exact .inl ⟨1, k', v', by simp only [PackedSemantics.runState, packedSemantics, hs], .inl hg⟩
      · cases hb : stepPackedIr B sys (C.φ.up s) with
        | cont u =>
          rw [runState_succ_cont B sys f _ u hb] at hr
          rw [hb] at hstep
          cases hs : stepPackedIr R sys s with
          | cont s' =>
            rw [hs] at hstep
            have hstep : u = C.φ.up s' := hstep
            subst hstep
            rcases ih f (Nat.lt_succ_self f) j s' k v (hnext s' hs) hr hk with ⟨f', k', v', h1, h2⟩ | ⟨h1, h2⟩
            rotate_left
            · exact .inr ⟨(leads_cont hb).dies h1, (leads_cont hs).dies h2⟩
            exact .inl ⟨f' + 1, k', v', by rw [runState_succ_cont R sys f' s s' hs]; exact h1, h2⟩
          | _ => rw [hs] at hstep; exact hstep.elim
        | halt k2 v2 =>
          simp only [PackedSemantics.runState, packedSemantics, hb] at hr
          cases hr
          rw [hb] at hstep
          cases hs : stepPackedIr R sys s with
          | halt k' v' =>
            rw [hs] at hstep
            obtain ⟨rfl, rfl⟩ : k = k' ∧ v = C.φ.map v' := hstep
            exact .inl ⟨1, k, v', by simp only [PackedSemantics.runState, packedSemantics, hs], .inr ⟨rfl, rfl⟩⟩
          | _ => rw [hs] at hstep; exact hstep.elim
        | _ => rw [hb] at hstep; cases hs : stepPackedIr R sys s <;> rw [hs] at hstep <;> exact hstep.elim
      · have lb := l2
        obtain ⟨J, j0, j1, j2⟩ := l2
        by_cases g : f + 1 < J
        · obtain ⟨w, hw⟩ := j2 _ g; rw [hw] at hr; cases hr; exact absurd rfl hk
        rw [show f + 1 = J + (f + 1 - J) by omega, j1] at hr
        obtain ⟨J', -, q1, -⟩ := l1.leads
        rcases ih _ (by omega) i s' k v hi' hr hk with ⟨f', k', v', h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨J' + f', k', v', by rw [q1]; exact h1, h2⟩
        · exact .inr ⟨lb.dies h1, l1.leads.dies h2⟩
      · exact .inr ⟨d2, d1⟩

/-- After an invocation the residual does not give up. -/
theorem never (ha : Accepted c allow M B R C L t0 T0) (hh : PhaseHost c allow M sys) (hV : ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T) (hland : KeptLand R C.K L C.φ.n sys init) :
    ∀ (f : Nat) (s : PackedIrState) (k : ExitCode) (v : VmState), InvP B R c allow M C V sys init true s → packedSemantics.runState R sys f s = .halt k v → k ≠ .outOfCompute → ¬ GaveUp R v := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro s k v hi hr hk hg
    by_cases hcu : s.vm.cu ≤ 0
    · obtain ⟨w, hw⟩ := stops_cu (P := R) (sys := sys) hcu f
      rw [hw] at hr; cases hr; exact absurd rfl hk
    cases f with
    | zero => rw [runState_zero] at hr; cases hr; exact absurd rfl hk
    | succ f =>
      rcases hi.move ha (sys' := sys) (fun _ _ _ => rfl) hh.model hh.exact hh.poor hh.pcWf hh.blind hV hland hcu with ⟨h0, -, -⟩ | ⟨j, -, hb, hj, -, hpc, hstep, hnext⟩ | ⟨s', hi', l1, -⟩ | ⟨d1, -⟩
      · cases h0
      · cases hs : stepPackedIr R sys s with
        | cont s' =>
          rw [runState_succ_cont R sys f s s' hs] at hr
          have := hnext s' hs
          rw [hj rfl] at this
          exact ih f (Nat.lt_succ_self f) s' k v this hr hk hg
        | halt k' v' =>
          simp only [PackedSemantics.runState, packedSemantics, hs] at hr
          cases hr
          have e := hpc _ _ hs
          unfold GaveUp at hg
          rw [e] at hg
          exact hb hg.1 hg.2
        | _ => rw [hs] at hstep; cases stepPackedIr B sys (C.φ.up s) <;> exact hstep.elim
      · obtain ⟨J, j0, j1, j2⟩ := l1.leads
        by_cases g : f + 1 < J
        · obtain ⟨w, hw⟩ := j2 _ g; rw [hw] at hr; cases hr; exact absurd rfl hk
        rw [show f + 1 = J + (f + 1 - J) by omega, j1] at hr
        exact ih _ (by omega) s' k v hi' hr hk hg
      · obtain ⟨e, w, hw, hd⟩ := d1.outcome (f + 1); rw [hw] at hr; cases hr
        rcases hd with hd | ⟨-, -, hd⟩
        · exact absurd hd hk
        · exact absurd hg.2 hd

/-- A run that ends in giving up is the same whatever invocations would do: it has made none. -/
theorem untouched (ha : Accepted c allow M B R C L t0 T0) (hh : PhaseHost c allow M sys) (hV : ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T) (hland : KeptLand R C.K L C.φ.n sys init)
    {sys' : SyscallHandler} (hq : SameOutside sys sys') :
    ∀ (f : Nat) (s : PackedIrState) (k : ExitCode) (v : VmState), InvP B R c allow M C V sys init false s → packedSemantics.runState R sys f s = .halt k v → k ≠ .outOfCompute → GaveUp R v →
      packedSemantics.runState R sys' f s = .halt k v := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro s k v hi hr hk hg
    by_cases hcu : s.vm.cu ≤ 0
    · obtain ⟨w, hw⟩ := stops_cu (P := R) (sys := sys) hcu f
      rw [hw] at hr; cases hr; exact absurd rfl hk
    cases f with
    | zero => rw [runState_zero] at hr; cases hr; exact absurd rfl hk
    | succ f =>
      rcases hi.move ha hq hh.model hh.exact hh.poor hh.pcWf hh.blind hV hland hcu with ⟨-, h1, h2⟩ | ⟨j, -, hb, -, hj, hpc, hstep, hnext⟩ | ⟨s', hi', l1, -⟩ | ⟨d1, -⟩
      · have e := step_same (P := R) hq hi.plain.warm fun _ => by rw [h2]; decide
        simp only [PackedSemantics.runState, packedSemantics] at hr ⊢
        rw [e]
        obtain ⟨k', v', hs, -⟩ := bail_step (sys := sys) hh.bail hi.plain hcu h1 h2
        rw [hs] at hr ⊢; exact hr
      · cases hs : stepPackedIr R sys s with
        | cont s' =>
          rw [runState_succ_cont R sys f s s' hs] at hr
          have hn := hnext s' hs
          cases j with
          | true => exact absurd hg (never ha hh hV hland f s' k v hn hr hk)
          | false =>
            have e := step_same (P := R) hq hi.plain.warm fun _ => hj rfl
            rw [runState_succ_cont R sys' f s s' (e.trans hs)]
            exact ih f (Nat.lt_succ_self f) s' k v hn hr hk hg
        | halt k' v' =>
          simp only [PackedSemantics.runState, packedSemantics, hs] at hr
          cases hr
          have e := hpc _ _ hs
          unfold GaveUp at hg
          rw [e] at hg
          exact absurd hg.2 (hb hg.1)
        | _ => rw [hs] at hstep; cases stepPackedIr B sys (C.φ.up s) <;> exact hstep.elim
      · obtain ⟨J, j0, j1, j1', j2⟩ := l1
        by_cases g : f + 1 < J
        · obtain ⟨w, hw⟩ := j2 _ g; rw [hw] at hr; cases hr; exact absurd rfl hk
        rw [show f + 1 = J + (f + 1 - J) by omega, j1] at hr
        rw [show f + 1 = J + (f + 1 - J) by omega, j1']
        exact ih _ (by omega) s' k v hi' hr hk hg
      · obtain ⟨e, w, hw, hd⟩ := d1.outcome (f + 1); rw [hw] at hr; cases hr
        rcases hd with hd | ⟨-, -, hd⟩
        · exact absurd hd hk
        · exact absurd hg.2 hd

/-- The bailout exception requires a stable end, not a fuel cutoff at the bail PC. -/
def Bails (R : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState) : Prop :=
  ∃ j k v, GaveUp R v ∧ ∀ m, packedSemantics.runState R sys (j + m) s = .halt k v

theorem dies_iff_halt {P : PackedIrProg} {s : PackedIrState} {k : ExitCode} {v : VmState}
    (h : stepPackedIr P sys s = .halt k v) :
    Dies c allow P sys s ↔ Broke c allow P s.vm k v := by
  refine ⟨?_, dies_halt h⟩
  rintro ⟨n, early, u, e, w, pre, post, why⟩
  have fin := post 0
  simp only [Nat.add_zero, PackedSemantics.runState, packedSemantics, h] at fin
  cases fin
  cases n with
  | zero => rw [runState_zero] at pre; cases pre; exact why
  | succ n =>
    simp only [PackedSemantics.runState, packedSemantics, h] at pre
    cases pre
    exact .inl (why.resolve_right (fun g => by cases g.1))

private theorem broke_map {s v : VmState} {k : ExitCode}
    (calls : SameCalls R B s.pc (φ.at s.pc)) (pc : v.pc = s.pc) :
    Broke c allow R s k v ↔ Broke c allow B (φ.map s) k (φ.map v) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨eq, z, _, lt, hash, price, t, T, S, S', u, op, rest⟩
    obtain ⟨lt', op'⟩ := (calls hash).mp ⟨lt, op⟩
    exact ⟨eq, z, congrArg φ.at pc, lt', hash, price, t, T, S, S', u, op', rest⟩
  · rintro ⟨eq, z, _, lt, hash, price, t, T, S, S', u, op, rest⟩
    obtain ⟨lt', op'⟩ := (calls hash).mpr ⟨lt, op⟩
    exact ⟨eq, z, pc, lt', hash, price, t, T, S, S', u, op', rest⟩

/-- Induct on the cutoff on whichever side has evidence of exhaustion.
A paid phase consumes positive fuel on each side, possibly in different amounts. -/
theorem budget_pair (ha : Accepted c allow M B R C L t0 T0) (hh : PhaseHost c allow M sys)
    (hV : ∀ i v, V i v → HeadP c allow M B R C V i v.t v.T) (hland : KeptLand R C.K L C.φ.n sys init)
    (n : Nat) (i : Bool) (s : PackedIrState) (hi : InvP B R c allow M C V sys init i s)
    (hd : BudgetAt c allow R sys s n ∨ BudgetAt c allow B sys (C.φ.up s) n) :
    Bails R sys s ∨ (Dies c allow R sys s ∧ Dies c allow B sys (C.φ.up s)) := by
  induction n using Nat.strongRecOn generalizing i s with
  | ind n ih =>
    by_cases hz : s.vm.cu ≤ 0
    · exact .inr ⟨dies_cu hz, dies_cu hz⟩
    have advance (j : Bool) (s' : PackedIrState) (hj : InvP B R c allow M C V sys init j s')
        (lr : Leads R sys s s') (lb : Leads B sys (C.φ.up s) (C.φ.up s')) :
        Bails R sys s ∨ (Dies c allow R sys s ∧ Dies c allow B sys (C.φ.up s)) := by
      have next : s'.vm.cu ≤ 0 ∨ ∃ m, m < n ∧
          (BudgetAt c allow R sys s' m ∨ BudgetAt c allow B sys (C.φ.up s') m) := by
        rcases hd with h | h
        · exact (lr.peel h).imp_right fun ⟨m, lt, d⟩ => ⟨m, lt, .inl d⟩
        · exact (lb.peel h).imp_right fun ⟨m, lt, d⟩ => ⟨m, lt, .inr d⟩
      rcases next with zero | ⟨m, lt, d⟩
      · exact .inr ⟨lr.dies (dies_cu zero), lb.dies (dies_cu zero)⟩
      rcases ih m lt j s' hj d with ⟨a, k, v, hg, run⟩ | ⟨dr, db⟩
      · obtain ⟨b, _, pref, _⟩ := lr
        exact .inl ⟨b + a, k, v, hg, fun f => by rw [Nat.add_assoc, pref, run]⟩
      · exact .inr ⟨lr.dies dr, lb.dies db⟩
    rcases hi.move ha (sys' := sys) (fun _ _ _ => rfl) hh.model hh.exact hh.poor hh.pcWf hh.blind hV hland hz with
      ⟨-, h1, h2⟩ | ⟨j, calls, -, -, -, pc, same, more⟩ | ⟨s', hj, lr, lb⟩ | ⟨dr, db⟩
    · obtain ⟨k, v, hs, hg⟩ := bail_step (sys := sys) hh.bail hi.plain hz h1 h2
      exact .inl ⟨1, k, v, hg, fun m => by rw [Nat.add_comm]; simp only [PackedSemantics.runState, packedSemantics, hs]⟩
    · cases hr : stepPackedIr R sys s <;> rw [hr] at same <;>
        cases hb : stepPackedIr B sys (C.φ.up s) <;> rw [hb] at same <;> try exact False.elim same
      · rename_i t u
        have eq : u = C.φ.up t := same
        rw [eq] at hb
        exact advance j t (more t hr) (leads_cont hr) (leads_cont hb)
      · rename_i k v k' v'
        obtain ⟨rfl, rfl⟩ : k' = k ∧ v' = C.φ.map v := same
        have both : Dies c allow R sys s ↔ Dies c allow B sys (C.φ.up s) :=
          (dies_iff_halt hr).trans ((broke_map calls (pc _ _ hr)).trans (dies_iff_halt hb).symm)
        rcases hd with h | h
        · exact .inr ⟨⟨n, h⟩, both.mp ⟨n, h⟩⟩
        · exact .inr ⟨both.mpr ⟨n, h⟩, ⟨n, h⟩⟩
    · exact advance i s' hj lr.leads lb
    · exact .inr ⟨dr, db⟩

/-- **Residuals with phases, for every budget.** Let `certPhases` accept the residual `R` of `B` for the template `t` with the marks `T`, and let `st` be a call that matches it. Then
* whatever `R` ends with other than running out of compute units, `B` ends with, in the same state up to the names of slots, unless `R` gave up;
* whatever `B` ends with other than running out of compute units, `R` ends with too, or it gives up;
* running out covers an end inside a system call that the units do not pay for (`Broke`): one of the two may end so where the other ends at an instruction;
* if `R` gives up, it has invoked nothing: its run is the same under every handler that differs in invocations only.
* apart from stable bailout, exhaustion is equivalent. A syscall needs a checked price above the actual remaining budget.
The runtime tells
`ComputationalBudgetExceeded`, from a call, from `ProgramFailedToComplete`. A host that reports the error has to run `B` then. -/
theorem phases_sound {lim : PrefixLimits} (hc : certPhases c allow M B R C L lim t0 T0 = none) (hh : PhaseHost c allow M sys) {st : VmState} (hm : PrefixRel T0 st t0)
    (hland : KeptLand R C.K L C.φ.n sys { vm := st }) :
    (∀ f k v, packedSemantics.runFuel R sys f st = .halt k v → k ≠ .outOfCompute →
      GaveUp R v ∨ (∃ f', packedSemantics.runFuel B sys f' (C.φ.map st) = .halt k (C.φ.map v)) ∨ (Dies c allow R sys { vm := st } ∧ Dies c allow B sys { vm := C.φ.map st })) ∧
    (∀ f k v, packedSemantics.runFuel B sys f (C.φ.map st) = .halt k v → k ≠ .outOfCompute →
      (∃ f' k' v', packedSemantics.runFuel R sys f' st = .halt k' v' ∧ (GaveUp R v' ∨ (k' = k ∧ v = C.φ.map v'))) ∨ (Dies c allow B sys { vm := C.φ.map st } ∧ Dies c allow R sys { vm := st })) ∧
    (¬ Bails R sys { vm := st } → (Dies c allow R sys { vm := st } ↔ Dies c allow B sys { vm := C.φ.map st })) ∧
    ∀ sys', SameOutside sys sys' → ∀ f k v, packedSemantics.runFuel R sys f st = .halt k v → k ≠ .outOfCompute → GaveUp R v → packedSemantics.runFuel R sys' f st = .halt k v := by
  have ha := certPhases_accepted hc
  obtain ⟨V, hpre, hV⟩ := ha.pre
  have hi : InvP B R c allow M C V sys { vm := st } false { vm := st } :=
    ⟨⟨rfl, rfl, rfl⟩, by show 11 ≤ st.regs.size; rw [hm.regs.size]; exact hm.regs.wf, ⟨0, fun m => by rw [Nat.zero_add]⟩, .inl ⟨t0, T0, hpre, hm⟩⟩
  exact ⟨fun f k v h hk => forth ha hh hV hland f false _ k v hi h hk, fun f k v h hk => back ha hh hV hland f false _ k v hi h hk,
    fun no => ⟨fun ⟨n, d⟩ => ((budget_pair ha hh hV hland n false _ hi (.inl d)).resolve_left no).2,
      fun ⟨n, d⟩ => ((budget_pair ha hh hV hland n false _ hi (.inr d)).resolve_left no).1⟩,
    fun sys' hq f k v h hk hg => untouched ha hh hV hland hq f _ k v hi h hk hg⟩

end

#trjitt_verify_axioms ends_halt
#trjitt_verify_axioms InvP.move
#trjitt_verify_axioms phases_sound

end Trjitt.Ir.SlotSpec
