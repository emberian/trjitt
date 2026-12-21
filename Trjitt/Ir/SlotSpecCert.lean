import Trjitt.AxiomGate
import Trjitt.Ir.PassBase
import Trjitt.Ir.FastFrontend
import Trjitt.Ir.SlotSpecPrefix

/-!
# Certified residual programs (`Trjitt.Ir.SlotSpec`)

A *residual* `R` of a base program `B` has the same header (version, config, entry, leaders,
raw text) and differs only in packed slots. This file states what a residual must satisfy to
be exchangeable for `B` on every state that follows a frozen template, and proves it.

The certificate has an environment-independent part (`Certified`):
* every base slot is empty or the lift of its raw instruction;
* the residual is empty exactly where the base is;
* a *kept set* `S` is closed under the static successors of the base, and the residual equals
  the base on `S`;
* the only landing point for indirect calls is the designated entry `e`;

and a per-environment part (`certPrefix`): replaying the marker-tracking template prefix, the
residual slot at every visited pc acts like the base slot (identical, or a conditional branch
replaced by the jump it is known to take), and the prefix ends inside `S`.

`certified_sim` then shows the residual and the base run in lockstep, with identical states,
from every state related to the template, provided the run never comes back to `e`.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.Backend

/-! ## 1. Bounded universal checks -/

/-- `f i` holds for every `i < n` (tail-recursive, early exit). -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => if f n then allBelow f n else false

theorem allBelow_spec (f : Nat → Bool) : ∀ n, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    rw [allBelow] at h
    split at h
    · rename_i hf
      by_cases hin : i = n
      · subst hin; exact hf
      · exact allBelow_spec f n h i (by omega)
    · cases h

/-- Membership in the kept set, with every out-of-range pc counted as kept (it halts). -/
@[inline] def inS (S : BitSet) (n x : Nat) : Bool := decide (n ≤ x) || S.test x

/-- Every return address of the call stack is kept. -/
def FramesIn (S : BitSet) (n : Nat) (fr : Array CallFrame) : Prop :=
  ∀ i, (h : i < fr.size) → inS S n fr[i].returnPc = true

/-- Static successors of a base slot stay in the kept set. An indirect call needs no successor:
    its target is entered through the raw text and never rejoins the packed slots. -/
def succsOk (S : BitSet) (n pc : Nat) : IrOpView → Bool
  | .ja off => inS S n (jumpTargetPc pc off)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    inS S n (jumpTargetPc pc off) && inS S n (pc + 1)
  | .callImm tgt => inS S n tgt.toNat && inS S n (pc + 1)
  | .callReg _ | .exit | .empty => true
  | .lddw _ _ => inS S n (pc + 2)
  | _ => inS S n (pc + 1)

/-! ## 2. The certificate -/

/-- Environment-independent certificate relating a base program `B`, a residual `R` and a kept
    set `S`. -/
structure Certified (B R : PackedIrProg) (S : BitSet) : Prop where
  hdr     : ProgHeaderEq R B
  canon   : ∀ pc, pc < B.numSlots → B.getSlot pc = .empty ∨
    ∃ i, decodeAtWithMode B.version B.rawText pc B.version.staticSyscalls = .ok i ∧
      B.getSlot pc = IrOpView.ofInsn i
  emp     : ∀ q, (R.getSlot q == .empty) = (B.getSlot q == .empty)
  same    : ∀ pc, pc < B.numSlots → S.test pc = true → R.getSlot pc = B.getSlot pc
  closed  : ∀ pc, pc < B.numSlots → S.test pc = true → succsOk S B.numSlots pc (B.getSlot pc) = true

/-- The residual slot acts like the base slot on the template state: identical, or a
    conditional branch on unmarked operands replaced by the jump the template takes. -/
def opAgrees (B R : PackedIrProg) (t : VmState) (T : Marks) : Bool :=
  if R.getSlot t.pc = B.getSlot t.pc then true
  else
    match B.getSlot t.pc, R.getSlot t.pc with
    | .jcc64Imm c dst off imm, .ja off' =>
      T.reg dst == false &&
        decide (off' = if evalJcc64 c (t.getReg dst) (sext32To64 imm) then off else 0)
    | .jcc64Reg c dst src off, .ja off' =>
      T.reg dst == false && T.reg src == false &&
        decide (off' = if evalJcc64 c (t.getReg dst) (t.getReg src) then off else 0)
    | .jcc32Imm c dst off imm, .ja off' =>
      T.reg dst == false &&
        decide (off' = if evalJcc32 c (t.getReg dst) (sext32To64 imm) then off else 0)
    | .jcc32Reg c dst src off, .ja off' =>
      T.reg dst == false && T.reg src == false &&
        decide (off' = if evalJcc32 c (t.getReg dst) (t.getReg src) then off else 0)
    | _, _ => false

/-- Replay `n` template steps, checking the residual at every visited pc; the prefix must end
    at a kept pc with a kept call stack. -/
def certPrefix (B R : PackedIrProg) (S : BitSet) : Nat → VmState → Marks → Bool
  | 0, t, _ =>
    inS S B.numSlots t.pc && t.frames.all (fun f => inS S B.numSlots f.returnPc)
  | n + 1, t, T =>
    if t.pc < B.numSlots then
      if opAgrees B R t T then
        match cstepOp B (B.getSlot t.pc) t T with
        | none => false
        | some (t', T') => certPrefix B R S n t' T'
      else false
    else false

/-! ## 3. Step lemmas over lifted instructions -/

theorem jumpTargetPc_zero (pc : Nat) : jumpTargetPc pc 0 = pc + 1 := by
  simp [jumpTargetPc]

theorem ofInsn_not_macro (i : Insn) :
    ¬ ∃ kind sp ct ca r0 r1 r2 r3 a0 a1,
      IrOpView.ofInsn i = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  cases i <;> cases h

/-- A lifted instruction steps to `.cont` or `.halt` only. -/
theorem stepOpView_ofInsn_noSpan (B : PackedIrProg) (sys : SyscallHandler) (i : Insn)
    (s : PackedIrState) (c : Bool) :
    (∀ e s' sv, stepOpView B sys (.ofInsn i) s c ≠ .contSpan e s' sv) ∧
    (∀ e code vm sv, stepOpView B sys (.ofInsn i) s c ≠ .haltSpan e code vm sv) := by
  cases i <;> simp only [stepOpView, IrOpView.ofInsn] <;>
    (refine ⟨fun e s' sv => ?_, fun e code vm sv => ?_⟩) <;>
    (repeat' split) <;> exact fun h => by cases h

/-- After a cold lifted step the cold flag is exactly "not at a landing point". -/
theorem stepOpView_ofInsn_cold_flag (B : PackedIrProg) (sys : SyscallHandler) (i : Insn)
    (s s' : PackedIrState) (h : stepOpView B sys (.ofInsn i) s true = .cont s') :
    s'.coldMidBlock = !B.isLeader s'.vm.pc := by
  cases i <;> simp only [stepOpView, IrOpView.ofInsn] at h <;>
    (repeat' split at h) <;>
    first
      | (injection h with h; subst h; rfl)
      | cases h

theorem framesIn_push {S : BitSet} {n : Nat} {fr : Array CallFrame} (h : FramesIn S n fr)
    (f : CallFrame) (hf : inS S n f.returnPc = true) : FramesIn S n (fr.push f) := by
  intro i hi
  rw [Array.getElem_push]
  split
  · exact h i _
  · exact hf

theorem framesIn_pop {S : BitSet} {n : Nat} {fr : Array CallFrame} (h : FramesIn S n fr) :
    FramesIn S n fr.pop := by
  intro i hi
  rw [Array.getElem_pop]
  exact h i (by simp only [Array.size_pop] at hi; omega)

theorem framesIn_back {S : BitSet} {n : Nat} {fr : Array CallFrame} (h : FramesIn S n fr)
    (hsz : fr.size > 0) : inS S n fr.back!.returnPc = true := by
  have hb : fr.back! = fr[fr.size - 1]'(by omega) := by
    simp only [Array.back!]
    exact getElem!_pos fr (fr.size - 1) (by omega)
  rw [hb]
  exact h _ _

/-- A warm lifted step from a kept pc with a kept call stack either enters the raw text (the
    cold flag is then "not at a landing point") or stays warm inside the kept set. -/
theorem stepOpView_ofInsn_kept (B : PackedIrProg) (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (S : BitSet) (i : Insn) (s s' : PackedIrState) (hwf : RegsWf s.vm)
    (hsucc : succsOk S B.numSlots s.vm.pc (.ofInsn i) = true)
    (hfr : FramesIn S B.numSlots s.vm.frames)
    (h : stepOpView B sys (.ofInsn i) s false = .cont s') :
    ((∃ r, i = Insn.callReg r) ∧ s'.coldMidBlock = (!B.isLeader s'.vm.pc)) ∨
      (s'.coldMidBlock = false ∧ inS S B.numSlots s'.vm.pc = true ∧
        FramesIn S B.numSlots s'.vm.frames) := by
  cases i with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · injection h with h; subst h
      exact Or.inr ⟨rfl, hsucc, hfr⟩
  | endian _ _ | lddw _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    injection h with h; subst h
    exact Or.inr ⟨rfl, hsucc, hfr⟩
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · injection h with h; subst h
      exact Or.inr ⟨rfl, hsucc, hfr⟩
  | ja off =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    injection h with h; subst h
    exact Or.inr ⟨rfl, hsucc, hfr⟩
  | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    injection h with h; subst h
    simp only [succsOk, IrOpView.ofInsn, Bool.and_eq_true] at hsucc
    refine Or.inr ⟨rfl, ?_, hfr⟩
    show inS S B.numSlots (if _ then _ else _) = true
    split
    · exact hsucc.1
    · exact hsucc.2
  | callImm tgt =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · injection h with h; subst h
        simp only [succsOk, IrOpView.ofInsn, Bool.and_eq_true] at hsucc
        exact Or.inr ⟨rfl, hsucc.1, framesIn_push hfr _ hsucc.2⟩
  | callSyscall hash =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · rename_i vm' hs
      injection h with h; subst h
      obtain ⟨_, hpc, hfrm⟩ := hsys hash _ vm' (by exact hwf) hs
      simp only [succsOk, IrOpView.ofInsn] at hsucc
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · show inS S B.numSlots vm'.pc = true
        rw [hpc]; exact hsucc
      · show FramesIn S B.numSlots vm'.frames
        rw [hfrm]; exact hfr
    · cases h
  | callReg r =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with h; subst h
          exact Or.inl ⟨⟨r, rfl⟩, rfl⟩
  | exit =>
    simp only [stepOpView, IrOpView.ofInsn] at h
    split at h
    · rename_i hsz
      injection h with h; subst h
      exact Or.inr ⟨rfl, framesIn_back hfr hsz, framesIn_pop hfr⟩
    · cases h

/-- Where `opAgrees` holds, the residual slot and the base slot take the same step from every
    state related to the template. -/
theorem opAgrees_step (B R : PackedIrProg) (S : BitSet) (hc : Certified B R S)
    (sys : SyscallHandler) (s : PackedIrState) (t : VmState) (T : Marks)
    (hrel : PrefixRel T s.vm t) (hlt : t.pc < B.numSlots) (hag : opAgrees B R t T = true) :
    stepOpView R sys (R.getSlot s.vm.pc) s false = stepOpView B sys (B.getSlot s.vm.pc) s false := by
  have hpc := hrel.pc
  rw [hpc]
  unfold opAgrees at hag
  split at hag
  · rename_i heq
    rw [heq]
    refine stepOpView_congr_prog R B sys _ s false hc.hdr hc.emp ?_
    intro hm
    rcases hc.canon t.pc hlt with he | ⟨i, _, hi⟩
    · rw [he] at hm; obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hm; cases h
    · rw [hi] at hm; exact absurd hm (ofInsn_not_macro i)
  · have hL : ∀ x, R.isLeader x = B.isLeader x := hc.hdr.isLeader_eq
    split at hag
    · rename_i c dst off imm off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨hd, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1)]
      cases hcnd : evalJcc64 c (t.getReg dst) (sext32To64 imm) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · rename_i c dst src off off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨⟨hd, hs⟩, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1),
        hrel.getReg_eq src hs (s.vm.cu - 1)]
      cases hcnd : evalJcc64 c (t.getReg dst) (t.getReg src) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · rename_i c dst off imm off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨hd, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1)]
      cases hcnd : evalJcc32 c (t.getReg dst) (sext32To64 imm) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · rename_i c dst src off off' hB hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hag
      obtain ⟨⟨hd, hs⟩, hoff⟩ := hag
      subst hoff
      rw [hB, hR]
      simp only [stepOpView, hL, hrel.getReg_eq dst hd (s.vm.cu - 1),
        hrel.getReg_eq src hs (s.vm.cu - 1)]
      cases hcnd : evalJcc32 c (t.getReg dst) (t.getReg src) <;>
        simp only [↓reduceIte, Bool.false_eq_true, jumpTargetPc_zero, IrOpView.slotSpan, hpc]
    · cases hag

/-! ## 4. The lockstep invariant -/

/-- What holds of every state of the run: it is `n` steps from `init`, its cold flag is
    canonical, and it is either still following the template prefix, or inside the raw text,
    or warm inside the kept set. -/
structure Inv (B R : PackedIrProg) (S : BitSet) (sys : SyscallHandler) (init : PackedIrState)
    (s : PackedIrState) : Prop where
  wf    : RegsWf s.vm
  canon : s.coldMidBlock = true → B.isLeader s.vm.pc = false
  trace : ∃ n, ∀ m, packedSemantics.runState B sys (n + m) init = packedSemantics.runState B sys m s
  phase :
    (s.coldMidBlock = false ∧ ∃ n t T, certPrefix B R S n t T = true ∧ PrefixRel T s.vm t) ∨
    s.coldMidBlock = true ∨
    (inS S B.numSlots s.vm.pc = true ∧ FramesIn S B.numSlots s.vm.frames)

theorem runState_succ_cont (B : PackedIrProg) (sys : SyscallHandler) (m : Nat)
    (s s' : PackedIrState) (h : stepPackedIr B sys s = .cont s') :
    packedSemantics.runState B sys (m + 1) s = packedSemantics.runState B sys m s' := by
  simp only [PackedSemantics.runState, packedSemantics, h]

theorem Inv.trace_step {B R : PackedIrProg} {S : BitSet} {sys : SyscallHandler}
    {init s : PackedIrState} (h : Inv B R S sys init s) (s' : PackedIrState)
    (hs : stepPackedIr B sys s = .cont s') :
    ∃ n, ∀ m, packedSemantics.runState B sys (n + 1 + m) init =
      packedSemantics.runState B sys m s' := by
  obtain ⟨n, hn⟩ := h.trace
  refine ⟨n, fun m => ?_⟩
  rw [show n + 1 + m = n + (m + 1) by omega, hn (m + 1), runState_succ_cont B sys m s s' hs]

theorem Inv.trace_next {B R : PackedIrProg} {S : BitSet} {sys : SyscallHandler}
    {init s : PackedIrState} (h : Inv B R S sys init s) (s' : PackedIrState)
    (hs : stepPackedIr B sys s = .cont s') :
    ∃ n, ∀ m, packedSemantics.runState B sys (n + m) init =
      packedSemantics.runState B sys m s' :=
  let ⟨n, hn⟩ := h.trace_step s' hs
  ⟨n + 1, hn⟩

/-- The run never comes back to pc `e` after its first step. -/
def NeverBack (B : PackedIrProg) (sys : SyscallHandler) (init : PackedIrState) (e : Nat) : Prop :=
  ∀ n vm, packedSemantics.runState B sys (n + 1) init = .halt .outOfCompute vm → vm.pc ≠ e

theorem Inv.next_pc_ne {B R : PackedIrProg} {S : BitSet} {sys : SyscallHandler}
    {init s : PackedIrState} {e : Nat} (h : Inv B R S sys init s)
    (hnb : NeverBack B sys init e) (s' : PackedIrState) (hs : stepPackedIr B sys s = .cont s') :
    s'.vm.pc ≠ e := by
  obtain ⟨n, hn⟩ := h.trace_step s' hs
  have h0 := hn 0
  simp only [Nat.add_zero] at h0
  have h1 : packedSemantics.runState B sys 0 s' = .halt .outOfCompute s'.vm := by
    simp only [PackedSemantics.runState]
  exact hnb n s'.vm (h0.trans h1)

theorem framesIn_of_all {S : BitSet} {n : Nat} {fr : Array CallFrame}
    (h : fr.all (fun f => inS S n f.returnPc) = true) : FramesIn S n fr := by
  intro i hi
  rw [Array.all_eq_true] at h
  exact h i hi

/-- **One lockstep step.** From a state satisfying the invariant, the residual and the base
    take the same step, and a continuing step re-establishes the invariant. -/
theorem certified_step (B R : PackedIrProg) (S : BitSet) (e : Nat) (hc : Certified B R S)
    (hland : ∀ x, B.isLeader x = true → x = e) (sys : SyscallHandler) (hsys : SyscallPcWf sys) (init : PackedIrState)
    (hnb : NeverBack B sys init e) (s : PackedIrState) (hinv : Inv B R S sys init s) :
    StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ Inv B R S sys init s1)
      (stepPackedIr R sys s) (stepPackedIr B sys s) := by
  have hL : ∀ x, R.isLeader x = B.isLeader x := hc.hdr.isLeader_eq
  -- A continuing base step that ends cold-canonical keeps the invariant in the raw text.
  have hcoldNext : ∀ s', stepPackedIr B sys s = .cont s' → RegsWf s'.vm →
      s'.coldMidBlock = (!B.isLeader s'.vm.pc) → Inv B R S sys init s' := by
    intro s' hs hwf' hflag
    have hne := hinv.next_pc_ne hnb s' hs
    have hcold : s'.coldMidBlock = true := by
      cases hl : B.isLeader s'.vm.pc with
      | true => exact absurd (hland _ hl) hne
      | false => rw [hflag, hl]; rfl
    exact
      { wf := hwf'
        canon := fun _ => by
          cases hl : B.isLeader s'.vm.pc with
          | true => exact absurd (hland _ hl) hne
          | false => rfl
        trace := hinv.trace_next s' hs
        phase := Or.inr (Or.inl hcold) }
  by_cases hcu : s.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte]; exact ⟨rfl, rfl⟩
  by_cases hlt : s.vm.pc < B.numSlots
  rotate_left
  · simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, Nat.le_of_not_gt hlt, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  have hge : ¬ s.vm.pc ≥ B.numSlots := Nat.not_le.mpr hlt
  cases hcoldb : (s.coldMidBlock && !B.isLeader s.vm.pc) with
  | true =>
    -- Raw-text step: both programs decode the same instruction.
    have hemp := hc.emp s.vm.pc
    cases hem : (B.getSlot s.vm.pc == .empty) with
    | true =>
      simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, hge, hL, hcoldb, hemp, hem, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    | false =>
      cases hd : decodeAtWithMode B.version B.rawText s.vm.pc B.version.staticSyscalls with
      | error err =>
        simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, hge, hL, hcoldb, hemp, hem, ↓reduceIte,
          hc.hdr.version_eq, hc.hdr.rawText_eq, hd, Bool.false_eq_true]
        exact ⟨rfl, rfl⟩
      | ok i =>
        have hR : stepPackedIr R sys s = stepOpView R sys (.ofInsn i) s true := by
          simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, hge, hL, hcoldb, hemp, hem,
            ↓reduceIte, hc.hdr.version_eq, hc.hdr.rawText_eq, hd, Bool.false_eq_true]
        have hB : stepPackedIr B sys s = stepOpView B sys (.ofInsn i) s true := by
          simp only [stepPackedIr, hcu, hge, hcoldb, hem, ↓reduceIte, hd, Bool.false_eq_true]
        have hcong : stepOpView R sys (.ofInsn i) s true = stepOpView B sys (.ofInsn i) s true :=
          stepOpView_congr_prog R B sys _ s true hc.hdr hc.emp
            (fun hm => absurd hm (ofInsn_not_macro i))
        rw [hR, hcong, ← hB]
        cases ho : stepPackedIr B sys s with
        | halt c vm => exact ⟨rfl, rfl⟩
        | cont s' =>
          refine ⟨rfl, hcoldNext s' ho ?_ ?_⟩
          · exact (stepOpView_preserves_regsWf B sys hsys _ true hinv.wf).1 (hB ▸ ho)
          · exact stepOpView_ofInsn_cold_flag B sys i s s' (hB ▸ ho)
        | contSpan ex s' sv =>
          exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i s true).1 ex s' sv)
        | haltSpan ex c vm sv =>
          exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i s true).2 ex c vm sv)
  | false =>
    -- Packed-slot step.
    have hwarm : s.coldMidBlock = false := by
      cases hcm : s.coldMidBlock with
      | false => rfl
      | true =>
        rw [hcm, hinv.canon hcm] at hcoldb
        cases hcoldb
    have hR : stepPackedIr R sys s =
        stepOpView R sys (R.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
      simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, hge, hL, hcoldb, ↓reduceIte,
        Bool.false_eq_true]
    have hB : stepPackedIr B sys s =
        stepOpView B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
      simp only [stepPackedIr, hcu, hge, hcoldb, ↓reduceIte, Bool.false_eq_true]
    -- Kept-set step, shared by the end of the prefix and the suffix.
    have hkept : inS S B.numSlots s.vm.pc = true → FramesIn S B.numSlots s.vm.frames →
        StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ Inv B R S sys init s1)
          (stepPackedIr R sys s) (stepPackedIr B sys s) := by
      intro hin hfr
      have htest : S.test s.vm.pc = true := by
        simp only [inS, Bool.or_eq_true, decide_eq_true_eq] at hin
        rcases hin with hin | hin
        · omega
        · exact hin
      have hsame := hc.same s.vm.pc hlt htest
      have hclosed := hc.closed s.vm.pc hlt htest
      rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
      · rw [hR, hB, hsame, he]
        simp only [stepOpView]
        exact ⟨rfl, rfl⟩
      · have hcong : stepOpView R sys (.ofInsn i) { s with coldMidBlock := false } false =
            stepOpView B sys (.ofInsn i) { s with coldMidBlock := false } false :=
          stepOpView_congr_prog R B sys _ _ false hc.hdr hc.emp
            (fun hm => absurd hm (ofInsn_not_macro i))
        rw [hi] at hB hclosed
        rw [hR, hsame, hi, hcong, ← hB]
        cases ho : stepPackedIr B sys s with
        | halt c vm => exact ⟨rfl, rfl⟩
        | cont s' =>
          have hwf' : RegsWf s'.vm :=
            (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false })
              false hinv.wf).1 (hB ▸ ho)
          refine ⟨rfl, ?_⟩
          rcases stepOpView_ofInsn_kept B sys hsys S i { s with coldMidBlock := false } s'
              hinv.wf hclosed hfr (hB ▸ ho) with ⟨_, hflag⟩ | ⟨hw, hin', hfr'⟩
          · exact hcoldNext s' ho hwf' hflag
          · exact
              { wf := hwf'
                canon := fun h => by rw [hw] at h; cases h
                trace := hinv.trace_next s' ho
                phase := Or.inr (Or.inr ⟨hin', hfr'⟩) }
        | contSpan ex s' sv =>
          exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).1 ex s' sv)
        | haltSpan ex c vm sv =>
          exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).2 ex c vm sv)
    rcases hinv.phase with ⟨_, n, t, T, hcert, hrel⟩ | hcoldp | ⟨hin, hfr⟩
    · cases n with
      | zero =>
        simp only [certPrefix, Bool.and_eq_true] at hcert
        exact hkept (by rw [hrel.pc]; exact hcert.1) (by rw [hrel.frames]; exact framesIn_of_all hcert.2)
      | succ n =>
        simp only [certPrefix] at hcert
        split at hcert
        rotate_left
        · cases hcert
        rename_i hlt'
        split at hcert
        rotate_left
        · cases hcert
        rename_i hag
        split at hcert
        · cases hcert
        rename_i t' T' hstep
        have hrel0 : PrefixRel T ({ s with coldMidBlock := false } : PackedIrState).vm t := hrel
        obtain ⟨s', hs', hrel', hw'⟩ :=
          cstepOp_sound B sys (B.getSlot t.pc) { s with coldMidBlock := false } t T t' T' hrel0 hstep
        have hagree := opAgrees_step B R S hc sys { s with coldMidBlock := false } t T hrel0 hlt' hag
        have hpcs : ({ s with coldMidBlock := false } : PackedIrState).vm.pc = s.vm.pc := rfl
        rw [hpcs] at hagree
        rw [← hrel.pc] at hs'
        have hBs : stepPackedIr B sys s = .cont s' := hB.trans hs'
        rw [hR, hagree, ← hB, hBs]
        refine ⟨rfl, ?_⟩
        exact
          { wf := (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false })
              false hinv.wf).1 hs'
            canon := fun h => by rw [hw'] at h; cases h
            trace := hinv.trace_next s' hBs
            phase := Or.inl ⟨hw', n, t', T', hcert, hrel'⟩ }
    · rw [hwarm] at hcoldp; cases hcoldp
    · exact hkept hin hfr

/-- **Certified residuals are exchangeable.** For every state related to the template whose
    run never returns to the landing pc, the residual and the base agree at every fuel. -/
theorem certified_sim (B R : PackedIrProg) (S : BitSet) (e : Nat) (hc : Certified B R S)
    (hland : ∀ x, B.isLeader x = true → x = e) (sys : SyscallHandler) (hsys : SyscallPcWf sys) (k : Nat) (t : VmState) (T : Marks)
    (hcert : certPrefix B R S k t T = true) (st : VmState) (hrel : PrefixRel T st t)
    (hnb : NeverBack B sys { vm := st } e) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel R sys fuel st) (packedSemantics.runFuel B sys fuel st) := by
  refine runFuel_obsEq_of_stepRel (fun s2 s1 => s2 = s1 ∧ Inv B R S sys { vm := st } s1)
    (fun _ _ h => by rw [h.1]) ?_ fuel st ⟨rfl, ?_⟩
  · intro s2 s1 ⟨heq, hinv⟩
    subst heq
    exact certified_step B R S e hc hland sys hsys _ hnb s2 hinv
  · exact
      { wf := by
          show 11 ≤ st.regs.size
          rw [hrel.regs.size]; exact hrel.regs.wf
        canon := fun h => by cases h
        trace := ⟨0, fun m => by rw [Nat.zero_add]⟩
        phase := Or.inl ⟨rfl, k, t, T, hcert, hrel⟩ }

/-! ## 5. Residuals without a kept indirect call: no landing-set condition, no run premise -/

/-- Warm-only invariant: the run never enters the raw text. -/
structure InvW (B R : PackedIrProg) (S : BitSet) (s : PackedIrState) : Prop where
  wf    : RegsWf s.vm
  warm  : s.coldMidBlock = false
  phase :
    (∃ n t T, certPrefix B R S n t T = true ∧ PrefixRel T s.vm t) ∨
    (inS S B.numSlots s.vm.pc = true ∧ FramesIn S B.numSlots s.vm.frames)

/-- One lockstep step when no kept slot is an indirect call. The landing set of `B` is
    arbitrary: it is never consulted because the run stays in the packed slots. -/
theorem certified_step_warm (B R : PackedIrProg) (S : BitSet) (hc : Certified B R S)
    (hfree : ∀ pc, pc < B.numSlots → S.test pc = true → ∀ r, B.getSlot pc ≠ .callReg r)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (s : PackedIrState) (hinv : InvW B R S s) :
    StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ InvW B R S s1)
      (stepPackedIr R sys s) (stepPackedIr B sys s) := by
  have hL : ∀ x, R.isLeader x = B.isLeader x := hc.hdr.isLeader_eq
  by_cases hcu : s.vm.cu ≤ 0
  · simp only [stepPackedIr, hcu, ↓reduceIte]; exact ⟨rfl, rfl⟩
  by_cases hlt : s.vm.pc < B.numSlots
  rotate_left
  · simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, Nat.le_of_not_gt hlt, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  have hge : ¬ s.vm.pc ≥ B.numSlots := Nat.not_le.mpr hlt
  have hcoldb : (s.coldMidBlock && !B.isLeader s.vm.pc) = false := by rw [hinv.warm]; rfl
  have hR : stepPackedIr R sys s =
      stepOpView R sys (R.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
    simp only [stepPackedIr, hcu, hc.hdr.numSlots_eq, hge, hL, hcoldb, ↓reduceIte,
      Bool.false_eq_true]
  have hB : stepPackedIr B sys s =
      stepOpView B sys (B.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
    simp only [stepPackedIr, hcu, hge, hcoldb, ↓reduceIte, Bool.false_eq_true]
  have hkept : inS S B.numSlots s.vm.pc = true → FramesIn S B.numSlots s.vm.frames →
      StepOutcomeRel (fun s2 s1 => s2 = s1 ∧ InvW B R S s1)
        (stepPackedIr R sys s) (stepPackedIr B sys s) := by
    intro hin hfr
    have htest : S.test s.vm.pc = true := by
      simp only [inS, Bool.or_eq_true, decide_eq_true_eq] at hin
      rcases hin with hin | hin
      · omega
      · exact hin
    have hsame := hc.same s.vm.pc hlt htest
    have hclosed := hc.closed s.vm.pc hlt htest
    rcases hc.canon s.vm.pc hlt with he | ⟨i, _, hi⟩
    · rw [hR, hB, hsame, he]
      simp only [stepOpView]
      exact ⟨rfl, rfl⟩
    · have hcong : stepOpView R sys (.ofInsn i) { s with coldMidBlock := false } false =
          stepOpView B sys (.ofInsn i) { s with coldMidBlock := false } false :=
        stepOpView_congr_prog R B sys _ _ false hc.hdr hc.emp
          (fun hm => absurd hm (ofInsn_not_macro i))
      have hnocall := hfree s.vm.pc hlt htest
      rw [hi] at hB hclosed hnocall
      rw [hR, hsame, hi, hcong, ← hB]
      cases ho : stepPackedIr B sys s with
      | halt c vm => exact ⟨rfl, rfl⟩
      | cont s' =>
        have hwf' : RegsWf s'.vm :=
          (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false })
            false hinv.wf).1 (hB ▸ ho)
        refine ⟨rfl, ?_⟩
        rcases stepOpView_ofInsn_kept B sys hsys S i { s with coldMidBlock := false } s'
            hinv.wf hclosed hfr (hB ▸ ho) with ⟨⟨r, hr⟩, _⟩ | ⟨hw, hin', hfr'⟩
        · subst hr
          exact absurd rfl (hnocall r)
        · exact { wf := hwf', warm := hw, phase := Or.inr ⟨hin', hfr'⟩ }
      | contSpan ex s' sv =>
        exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).1 ex s' sv)
      | haltSpan ex c vm sv =>
        exact absurd (hB ▸ ho) ((stepOpView_ofInsn_noSpan B sys i _ false).2 ex c vm sv)
  rcases hinv.phase with ⟨n, t, T, hcert, hrel⟩ | ⟨hin, hfr⟩
  · cases n with
    | zero =>
      simp only [certPrefix, Bool.and_eq_true] at hcert
      exact hkept (by rw [hrel.pc]; exact hcert.1) (by rw [hrel.frames]; exact framesIn_of_all hcert.2)
    | succ n =>
      simp only [certPrefix] at hcert
      split at hcert
      rotate_left
      · cases hcert
      rename_i hlt'
      split at hcert
      rotate_left
      · cases hcert
      rename_i hag
      split at hcert
      · cases hcert
      rename_i t' T' hstep
      have hrel0 : PrefixRel T ({ s with coldMidBlock := false } : PackedIrState).vm t := hrel
      obtain ⟨s', hs', hrel', hw'⟩ :=
        cstepOp_sound B sys (B.getSlot t.pc) { s with coldMidBlock := false } t T t' T' hrel0 hstep
      have hagree := opAgrees_step B R S hc sys { s with coldMidBlock := false } t T hrel0 hlt' hag
      have hpcs : ({ s with coldMidBlock := false } : PackedIrState).vm.pc = s.vm.pc := rfl
      rw [hpcs] at hagree
      rw [← hrel.pc] at hs'
      have hBs : stepPackedIr B sys s = .cont s' := hB.trans hs'
      rw [hR, hagree, ← hB, hBs]
      refine ⟨rfl, ?_⟩
      exact
        { wf := (stepOpView_preserves_regsWf B sys hsys _ (st := { s with coldMidBlock := false })
            false hinv.wf).1 hs'
          warm := hw'
          phase := Or.inl ⟨n, t', T', hcert, hrel'⟩ }
  · exact hkept hin hfr

/-- **Certified residuals without a kept indirect call are exchangeable unconditionally.** -/
theorem certified_sim_warm (B R : PackedIrProg) (S : BitSet) (hc : Certified B R S)
    (hfree : ∀ pc, pc < B.numSlots → S.test pc = true → ∀ r, B.getSlot pc ≠ .callReg r)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (k : Nat) (t : VmState) (T : Marks)
    (hcert : certPrefix B R S k t T = true) (st : VmState) (hrel : PrefixRel T st t) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel R sys fuel st) (packedSemantics.runFuel B sys fuel st) := by
  refine runFuel_obsEq_of_stepRel (fun s2 s1 => s2 = s1 ∧ InvW B R S s1)
    (fun _ _ h => by rw [h.1]) ?_ fuel st ⟨rfl, ?_⟩
  · intro s2 s1 ⟨heq, hinv⟩
    subst heq
    exact certified_step_warm B R S hc hfree sys hsys s2 hinv
  · exact
      { wf := by
          show 11 ≤ st.regs.size
          rw [hrel.regs.size]; exact hrel.regs.wf
        warm := rfl
        phase := Or.inl ⟨k, t, T, hcert, hrel⟩ }

#trjitt_verify_axioms certified_step
#trjitt_verify_axioms certified_sim
#trjitt_verify_axioms certified_step_warm
#trjitt_verify_axioms certified_sim_warm

end Trjitt.Ir.SlotSpec
