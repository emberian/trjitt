import Trjitt.Ir.TargetIrWfPasses

/-!
# Control stands at operations (`Trjitt.Ir.OnPath`)

`OnPath p st`: unless the state runs raw text, whole operations lead from slot 0 to its pc, and to every return address on the call stack.
`step_onPath`: every step keeps it, for a program a backend compiles. What the slots inside an operation hold does not matter then.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf Trjitt.Backend.Reach

set_option autoImplicit false

structure OnPath (p : PackedIrProg) (st : PackedIrState) : Prop where
  hot  : st.coldMidBlock = false → st.vm.pc < p.numSlots → Strides p 0 st.vm.pc
  back : ∀ f ∈ st.vm.frames, f.returnPc < p.numSlots → Strides p 0 f.returnPc

/-- The state a step goes on in, if it does. -/
def Goes (P : PackedIrState → Prop) : PackedStepOutcome → Prop
  | .cont st | .contSpan _ st _ => P st
  | _ => True

section
variable {p : PackedIrProg} {P : PackedIrState → Prop}

theorem goes_cond {st nx : PackedIrState} {c : Nat} {f : Nat → Nat} (h : P nx) : Goes P (stepMacroCond st c f nx) := by
  unfold stepMacroCond; dsimp only
  repeat' split
  all_goals first | exact trivial | exact h

theorem goes_fault {st : PackedIrState} {k : Nat} {c : ExitCode} {v : VmState} {m : Nat → GuestMem} : Goes P (stepMacroFaultAt st k c v m) := by
  unfold stepMacroFaultAt; dsimp only
  repeat' split
  all_goals exact trivial

theorem mem_pop {f : CallFrame} {a : Array CallFrame} (h : f ∈ a.pop) : f ∈ a := by
  rw [← Array.mem_toList_iff, Array.toList_pop] at h
  exact Array.mem_toList_iff.mp (List.dropLast_subset _ h)

theorem back_mem {a : Array CallFrame} (h : a.size > 0) : a.back! ∈ a := by
  unfold Array.back!
  rw [getElem!_pos a _ (by omega)]
  exact Array.getElem_mem _

theorem hot_leader {q : Nat} (h : (!p.isLeader q) = false) : p.isLeader q = true := by simpa using h

theorem hot_leader' {q : Nat} (h : (true && !p.isLeader q) = false) : p.isLeader q = true := by simpa using h

variable {sys : SyscallHandler}

/-- An operation at a boundary leads to boundaries. -/
theorem opStep_onPath (F : HeadsWf p) (hsys : SyscallPcWf sys) {st : PackedIrState} (hr : RegsWf st.vm) (hc : st.coldMidBlock = false) (hpc : st.vm.pc < p.numSlots)
    (hs : Strides p 0 st.vm.pc) (hb : ∀ f ∈ st.vm.frames, f.returnPc < p.numSlots → Strides p 0 f.returnPc) :
    Goes (OnPath p) (stepOpView p sys (p.getSlot st.vm.pc) st false) := by
  have next := hs.snoc
  have lands : (p.getSlot st.vm.pc).isBlockTerminator = true → ∀ i ∈ starts p st.vm.pc (p.getSlot st.vm.pc), i < p.numSlots → Strides p 0 i :=
    fun ht i hi hn => F.lands hs hpc ht hi hn
  have fall : ∀ {t : PackedIrState}, t.vm.pc = st.vm.pc + (p.getSlot st.vm.pc).slotStride → t.vm.frames = st.vm.frames → OnPath p t := fun h1 h2 =>
    ⟨fun _ _ => h1 ▸ next, by rw [h2]; exact hb⟩
  have to : ∀ {t : PackedIrState} (i : Nat), t.vm.pc = i → t.vm.frames = st.vm.frames → (i < p.numSlots → Strides p 0 i) → OnPath p t := fun i h1 h2 h3 =>
    ⟨fun _ hn => h1 ▸ h3 (h1 ▸ hn), by rw [h2]; exact hb⟩
  have either : ∀ {b : Bool} {x y : Nat}, (x < p.numSlots → Strides p 0 x) → (y < p.numSlots → Strides p 0 y) →
      (if b = true then x else y) < p.numSlots → Strides p 0 (if b = true then x else y) := fun {b x y} h1 h2 => by
    cases b <;> simpa using (by assumption)
  have push : ∀ {t : PackedIrState} {f : CallFrame}, t.vm.frames = st.vm.frames.push f → f.returnPc = st.vm.pc + 1 → (st.vm.pc + 1 < p.numSlots → Strides p 0 (st.vm.pc + 1)) →
      ∀ g ∈ t.vm.frames, g.returnPc < p.numSlots → Strides p 0 g.returnPc := fun {t f} h1 h2 h3 g hg hn => by
    rw [h1] at hg
    rcases Array.mem_push.mp hg with hg | rfl
    · exact hb g hg hn
    · rw [h2] at hn ⊢; exact h3 hn
  generalize hop : p.getSlot st.vm.pc = op at next lands fall ⊢
  cases op with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    have hsp : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotStride = if sp == 0 then 1 else sp.toNat := by
      show (if sp.toNat == 0 then 1 else sp.toNat) = _
      by_cases h0 : sp = 0
      · subst h0; rfl
      · have : sp.toNat ≠ 0 := fun hc => h0 (UInt8.toNat_inj.mp hc)
        simp [h0, this]
    rw [hsp] at next fall
    show Goes _ (stepMacroOp p _ k sp ct ca r0 r1 r2 r3 a0 a1)
    cases k with
    | pubkeyEqBranch =>
      have l1 := lands rfl _ (List.mem_cons_self ..)
      unfold stepMacroOp
      dsimp only
      generalize (if (sp == 0) = true then 1 else sp.toNat) = w at next l1 ⊢
      repeat' split
      all_goals first
        | exact goes_cond (to _ rfl rfl l1)
        | exact goes_cond (to _ rfl rfl fun _ => next)
        | exact goes_fault
        | exact trivial
    | _ =>
      unfold stepMacroOp
      dsimp only
      (try unfold stepMacroFixed)
      (try unfold stepWinStorePairCold)
      generalize (if (sp == 0) = true then 1 else sp.toNat) = w at fall ⊢
      repeat' split
      all_goals first
        | exact goes_cond (fall rfl rfl)
        | exact goes_fault
        | exact trivial
        | exact fall rfl rfl
        | (dsimp only; repeat' split
           all_goals first
             | exact trivial
             | exact goes_fault
             | exact fall rfl rfl)
  | nop c => exact goes_cond (fall rfl rfl)
  | fusedCmpBranch a b c d e f g h i =>
    have l1 := lands rfl _ (List.mem_cons_self ..)
    simp only [stepOpView]
    repeat' split
    all_goals first
      | exact trivial
      | exact to _ rfl rfl (either l1 fun _ => next)
      | exact to _ rfl rfl l1
      | exact fall rfl rfl
  | ja off =>
    exact to _ rfl rfl (lands rfl _ (List.mem_cons_self ..))
  | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
    exact to _ rfl rfl (either (lands rfl _ (List.mem_cons_self ..)) fun _ => next)
  | callImm t =>
    simp only [stepOpView]
    split
    · exact trivial
    · rename_i hne
      split
      · exact trivial
      · simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hne
        refine ⟨fun _ hn => lands rfl t.toNat ?_ hn, push rfl rfl fun _ => next⟩
        show t.toNat ∈ (if p.getSlot t.toNat == .empty then _ else _)
        rw [ite_eq_right hne.2]
        exact List.mem_cons_self ..
  | callReg r =>
    simp only [stepOpView]
    repeat' split
    all_goals first
      | exact trivial
      | exact ⟨fun hcold hn => F.leader hn (hot_leader hcold), push rfl rfl fun _ => next⟩
  | callSyscall h =>
    simp only [stepOpView]
    split
    · rename_i vm' hv
      obtain ⟨-, h1, h2⟩ := hsys _ _ _ (by exact hr) hv
      exact fall h1 h2
    · exact trivial
  | exit =>
    simp only [stepOpView]
    split
    · rename_i hf
      exact ⟨fun _ hn => hb _ (back_mem hf) hn, fun g hg hn => hb g (mem_pop hg) hn⟩
    · exact trivial
  | checkedWindow ws =>
    simp only [stepOpView, PackedIrState.setWin]
    split <;> exact fall rfl rfl
  | _ =>
    simp only [stepOpView]
    repeat' split
    all_goals first
      | exact trivial
      | exact fall rfl rfl

/-- **Every step keeps control at operations.** -/
theorem step_onPath (h : TargetIrWf p) (F : HeadsWf p) (hsys : SyscallPcWf sys) {st : PackedIrState} (hr : RegsWf st.vm)
    (hx : st.coldMidBlock = true → ∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r) (O : OnPath p st) : Goes (OnPath p) (stepPackedIr p sys st) := by
  unfold stepPackedIr
  split; · trivial
  split; · trivial
  rename_i hpc
  have hpc : st.vm.pc < p.numSlots := by omega
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split; · trivial
    rename_i he
    split
    · rename_i i hd
      have hw := (h.text (hx hc.1)).words _ hpc (by simpa using he) i hd
      have lead : ∀ {t : PackedIrState}, t.coldMidBlock = !p.isLeader t.vm.pc → t.vm.frames = st.vm.frames → OnPath p t := fun h1 h2 =>
        ⟨fun h3 hn => F.leader hn (by rw [h1] at h3; simpa using h3), by rw [h2]; exact O.back⟩
      have behind : afterB p (st.vm.pc + 1) = true → st.vm.pc + 1 < p.numSlots → Strides p 0 (st.vm.pc + 1) := fun ha hn => by
        unfold afterB at ha
        simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
        exact F.leader hn (ha.resolve_left (by omega))
      have push : ∀ {t : PackedIrState} {f : CallFrame}, t.vm.frames = st.vm.frames.push f → f.returnPc = st.vm.pc + 1 → afterB p (st.vm.pc + 1) = true →
          ∀ g ∈ t.vm.frames, g.returnPc < p.numSlots → Strides p 0 g.returnPc := fun {t f} h1 h2 h3 g hg hn => by
        rw [h1] at hg
        rcases Array.mem_push.mp hg with hg | rfl
        · exact O.back g hg hn
        · rw [h2] at hn ⊢; exact behind h3 hn
      cases i with
      | callImm t =>
        simp only [flowB, Bool.and_eq_true] at hw
        simp only [IrOpView.ofInsn, stepOpView]
        repeat' split
        all_goals first
          | exact trivial
          | exact ⟨fun h3 hn => F.leader hn (hot_leader' h3), push rfl rfl hw.2⟩
      | callReg r =>
        simp only [IrOpView.ofInsn, stepOpView]
        repeat' split
        all_goals first
          | exact trivial
          | exact ⟨fun h3 hn => F.leader hn (hot_leader h3), push rfl rfl hw⟩
      | callSyscall x =>
        simp only [IrOpView.ofInsn, stepOpView]
        split
        · rename_i vm' hv
          obtain ⟨-, -, h2⟩ := hsys _ _ _ (by exact hr) hv
          exact lead (Bool.true_and _) h2
        · exact trivial
      | exit =>
        simp only [IrOpView.ofInsn, stepOpView]
        split
        · rename_i hf
          exact ⟨fun h3 hn => F.leader hn (hot_leader' h3), fun g hg hn => O.back g (mem_pop hg) hn⟩
        · exact trivial
      | _ =>
        simp only [IrOpView.ofInsn, stepOpView]
        repeat' split
        all_goals first
          | exact trivial
          | exact lead (Bool.true_and _) rfl
    · trivial
  · rename_i hc
    refine opStep_onPath (st := { st with coldMidBlock := false }) F hsys hr rfl hpc ?_ O.back
    cases hm : st.coldMidBlock with
    | false => exact O.hot hm hpc
    | true => rw [hm] at hc; exact F.leader hpc (by simpa using hc)

theorem onPath_entry (F : HeadsWf p) {vm : VmState} (he : EntryState p vm) : OnPath p { vm := vm } :=
  ⟨fun _ hn => by have e := he.pc; dsimp only at hn ⊢; rw [e] at hn ⊢; exact F.entry hn, fun f hf => by have := he.frames; dsimp only at hf; rw [this] at hf; exact absurd hf (by simp)⟩

end

#trjitt_verify_axioms step_onPath

end Trjitt.Ir
