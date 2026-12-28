import Trjitt.Backend.X64ColdMacro

/-!
# The guest along a cold run

A run of the cold stepper goes over one-unit slots, over macros, whose words are the instructions they were fused from, and over the first
half of a fused compare-and-branch. `fated_run`: a guest that cannot pay for the run halts where the words do, in a state the C caller
cannot tell from theirs. The guest may halt in the middle of a macro.
-/

namespace Trjitt.Backend.X64ColdMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.ColdOp Trjitt.Backend.X64ColdSim Trjitt.Backend.X64BlockRun

set_option maxHeartbeats 1000000

/-- **A macro at slot `pc` that ends in a branch.** Its words are the slots in front of the branch, and no word is made of the branch: a guest
    that runs over the words cannot pay for the macro, and halts where they do. -/
structure BranchAt (p : PackedIrProg) (pc : Nat) (toks : List Token) : Prop where
  pos   : 0 < toks.length
  words : WordsAt p pc toks
  valid : ∀ t ∈ toks, ColdTok p.version t
  last  : ∀ st tok', decodeColdIrSlot p (pc + toks.length) false ≠ .ok (st, some tok')
  sem   : ∀ (sys : SyscallHandler) {E r : List Token} {s t : PackedIrState} {code : ExitCode} {vm : VmState}, toks = E ++ r → SameVm s t → t.vm.pc = pc →
    11 ≤ t.vm.regs.size → Cacheless p t → t.vm.cu.toInt ≤ E.length → replay p sys E s = .halt code vm → ∃ vm', HaltsAt p sys code vm' t ∧ Alike code vm vm'

/-- A slot the cold path goes over. -/
def ColdSlot (p : PackedIrProg) (q : Nat) : Prop :=
  unitSlot (p.getSlot q) = true ∨ (∃ toks, MacroAt p q toks) ∨ ∃ toks, BranchAt p q toks

/-- Without units both halt at once. -/
theorem broke_words {p : PackedIrProg} (sys : SyscallHandler) {E : List Token} {s t : PackedIrState} {code : ExitCode} {vm : VmState} (hz : t.vm.cu ≤ 0)
    (h1 : s.vm = t.vm) (hr : replay p sys E s = .halt code vm) : ∃ vm', HaltsAt p sys code vm' t ∧ Alike code vm vm' := by
  cases E with
  | nil => cases hr; exact ⟨t.vm, .now (stepPackedIr_cu_le_zero p sys t hz), by rw [h1]; exact .refl _ _⟩
  | cons e E =>
    rw [replay] at hr
    unfold stepToken at hr
    rw [h1, ite_eq_left hz] at hr
    cases hr
    exact ⟨t.vm, .now (stepPackedIr_cu_le_zero p sys t hz), .refl _ _⟩

theorem fused_sound {p : PackedIrProg} (hop : OperandWf p) {pc : Nat} (lt : pc < p.numSlots) {tok : Token} (h : fusedTok p pc = some tok) :
    BranchAt p pc [tok] := by
  have ho := hop pc lt
  unfold fusedTok at h
  split at h
  case h_2 => cases h
  rename_i w32 isImm op cond d s off imm cmp hs
  rw [hs] at ho
  have hr : RegsIn (fusedInsn w32 isImm op d s imm) := by
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := ho
    unfold fusedInsn
    cases w32 <;> cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte, RegsIn] <;> (try simp only [Bool.false_eq_true, false_or] at h2) <;> omega
  have last : ∀ (o : IrOpView), p.getSlot (pc + 1) = o → (∀ stride tok', (match o with | .jcc64Imm .. | .jcc32Imm .. => True | _ => False) →
      decodeColdIrSlot p (pc + 1) false ≠ .ok (stride, some tok')) := fun o e stride tok' hj hd => by
    unfold decodeColdIrSlot at hd
    split at hd
    · cases hd
    · rw [e] at hd
      cases o <;> first | exact hj.elim | (simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at hd)
  have hlast : ∀ st tok', decodeColdIrSlot p (pc + 1) false ≠ .ok (st, some tok') := fun st tok' => by
    split at h
    · rename_i e; exact last _ e st tok' trivial
    · rename_i e; exact last _ e st tok' trivial
    · cases h
  replace h : (if fusedWritesDst op then encodeColdInsn p.version (fusedInsn w32 isImm op d s imm) else some nopTok) = some tok := by
    split at h
    · exact h
    · exact h
    · cases h
  have dec : decodeColdIrSlot p pc false = .ok (1, some tok) := by
    unfold decodeColdIrSlot
    rw [ite_eq_right (Nat.not_le.mpr lt), hs]
    dsimp only
    cases hw : fusedWritesDst op with
    | true =>
      rw [hw, ite_eq_left rfl] at h
      rw [ite_eq_left rfl, ← h]; unfold fusedInsn
      cases w32 <;> cases isImm <;> rfl
    | false =>
      rw [hw, ite_eq_right (by decide)] at h
      rw [ite_eq_right (by decide)]; exact congrArg (fun x => Except.ok (1, x)) h
  refine ⟨by simp, ⟨lt, dec, trivial⟩, fun t ht => ?_, hlast, fun sys {E r s0 t code vm} hE hsm hpc hsz _ hcu hr0 => ?_⟩
  · rw [List.mem_singleton] at ht
    subst ht
    cases hw : fusedWritesDst op with
    | true =>
      rw [hw, ite_eq_left rfl] at h
      exact .insn hr h
    | false => rw [hw, ite_eq_right (by decide)] at h; rw [← Option.some.inj h]; exact .nop
  · obtain ⟨h1, h2, h3⟩ := hsm
    subst hpc
    by_cases hz : t.vm.cu ≤ 0
    · exact broke_words sys hz h1 hr0
    obtain rfl : E = [tok] := by
      rcases E with _ | ⟨e, E⟩
      · exact absurd (by rw [Int64.le_iff_toInt_le]; simpa using hcu) hz
      · obtain ⟨rfl, h⟩ := List.cons.inj hE
        rw [(List.append_eq_nil_iff.mp h.symm).1]
    rw [List.length_singleton] at hcu
    have hz' : ¬ s0.vm.cu ≤ 0 := by rw [h1]; exact hz
    have c0 : t.vm.cu - 1 ≤ 0 := by rw [Int64.le_iff_toInt_le, (cu_step hz).1]; show t.vm.cu.toInt - 1 ≤ 0; omega
    have et : ({ t with coldMidBlock := false } : PackedIrState) = t := by rw [← h3]
    have hstep := packed_step p sys h3 hz lt
    rw [hs] at hstep
    rw [replay, token_step p sys tok h2 hz'] at hr0
    cases hw : fusedWritesDst op with
    | true =>
      rw [hw, ite_eq_left rfl] at h
      rw [decode_encodeColdInsn _ _ (hr.fits h) h] at hr0
      revert hr0 hstep
      unfold fusedInsn
      cases w32 with
      | true =>
        cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte, IrOpView.ofInsn, stepOpView, h1, hw, c0, replay, Bool.false_and] <;> intro hr0 e <;>
          generalize evalAlu32 _ _ _ _ _ = E at hr0 e <;> cases E <;> cases hr0 <;> exact ⟨_, .now e, .refl _ _⟩
      | false =>
        cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte, IrOpView.ofInsn, stepOpView, h1, hw, c0, replay, Bool.false_and] <;> intro hr0 e <;>
          generalize evalAlu64 _ _ _ _ _ = E at hr0 e <;> cases E <;> cases hr0 <;> exact ⟨_, .now e, .refl _ _⟩
    | false =>
      rw [hw, ite_eq_right (by decide)] at h
      obtain rfl := Option.some.inj h
      rw [show decodeCold nopTok = .nop 1 from nop_word, nop_step p sys (by decide) hz'] at hr0
      dsimp only at hr0
      rw [replay] at hr0
      cases hr0
      have hand : op = .and := by cases op <;> first | rfl | (exact absurd hw (by decide))
      subst hand
      revert hstep
      cases w32 <;> cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte, stepOpView, evalAlu64, evalAlu32, hw, c0] <;>
        exact fun e => ⟨_, .now e, by rw [h1]; exact ⟨rfl, rfl, fun h => by cases h⟩⟩

theorem words_head {p : PackedIrProg} {pc stride : Nat} {tok : Token} {toks : List Token} (hp : 0 < toks.length) (hw : WordsAt p pc toks)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) : stride = 1 ∧ ∃ rest, toks = tok :: rest := by
  cases toks with
  | nil => cases hp
  | cons a rest =>
    obtain ⟨-, e, -⟩ := hw
    rw [e] at dec
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at dec
    exact ⟨dec.1.symm, rest, by rw [dec.2]⟩

theorem cold_tok {p : PackedIrProg} (hop : OperandWf p) {pc stride : Nat} {tok : Token} (lt : pc < p.numSlots) (h : ColdSlot p pc)
    (dec : decodeColdIrSlot p pc false = .ok (stride, some tok)) : ColdTok p.version tok := by
  rcases h with hu | ⟨toks, h⟩ | ⟨toks, h⟩
  · obtain ⟨-, ⟨i, hi, he⟩ | ⟨rfl, -⟩⟩ := slot_word hu dec
    · have hr := slot_regs (hop _ lt) hi
      exact .insn (by cases i <;> exact hr) he
    · exact .nop
  · obtain ⟨-, rest, rfl⟩ := words_head h.pos h.words dec
    exact h.valid _ List.mem_cons_self
  · obtain ⟨-, rest, rfl⟩ := words_head h.pos h.words dec
    exact h.valid _ List.mem_cons_self

/-- **The words of a macro along a path**: all of them, or as many as the path has left. -/
theorem path_split {p : PackedIrProg} {last : Nat} : ∀ (E : List Token) {pc : Nat} {toks : List Token}, WordsAt p pc E → ColdPath p last pc toks →
    (∃ rest, toks = E ++ rest ∧ ColdPath p last (pc + E.length) rest) ∨ ∃ rest, rest ≠ [] ∧ E = toks ++ rest
  | [], pc, toks, _, h => .inl ⟨toks, rfl, h⟩
  | e :: E, pc, toks, ⟨_, d, w⟩, h => by
    cases h with
    | stop => exact .inr ⟨e :: E, by simp, rfl⟩
    | @next _ stride tok rest lt hlt dec tail =>
      rw [d] at dec
      simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at dec
      obtain ⟨rfl, rfl⟩ := dec
      rcases path_split E w tail with ⟨r, h1, h2⟩ | ⟨r, h1, h2⟩
      · exact .inl ⟨r, by rw [h1]; rfl, by rw [List.length_cons, show pc + (E.length + 1) = pc + 1 + E.length by omega]; exact h2⟩
      · exact .inr ⟨r, h1, by rw [h2]; rfl⟩

/-- **The words of a macro that ends in a branch, along a path**: the path has no more. -/
theorem branch_path {p : PackedIrProg} {last pc : Nat} {E toks : List Token} (h : BranchAt p pc E) (hp : ColdPath p last pc toks) :
    ∃ r, E = toks ++ r := by
  rcases path_split E h.words hp with ⟨rest, e, tl⟩ | ⟨r, -, e⟩
  · cases tl with
    | stop => exact ⟨[], by rw [e]; simp⟩
    | next _ _ d => exact absurd d (h.last _ _)
  · exact ⟨r, e⟩

theorem replay_append {p : PackedIrProg} (sys : SyscallHandler) : ∀ (E rest : List Token) (s : PackedIrState), (∀ t ∈ E, ColdTok p.version t) →
    replay p sys (E ++ rest) s = match runToks p sys E s with
      | .cont s1 => replay p sys rest s1
      | .halt code vm => .halt code vm
      | _ => .halt .invalidCallTarget s.vm
  | [], _, _, _ => rfl
  | e :: E, rest, s, h => by
    have hs := (h e List.mem_cons_self).step sys s
    rw [List.cons_append, replay, runToks]
    revert hs
    cases stepToken p sys e s false with
    | cont s1 =>
      intro _
      have := replay_append sys E rest s1 fun t ht => h t (List.mem_cons_of_mem _ ht)
      dsimp only
      rw [this]
      have hr : ∀ E : List Token, (∀ t ∈ E, ColdTok p.version t) → ∀ s, (∃ x, runToks p sys E s = .cont x) ∨ ∃ c v, runToks p sys E s = .halt c v := by
        intro E
        induction E with
        | nil => exact fun _ s => .inl ⟨s, rfl⟩
        | cons a E ih =>
          intro h s
          have hs := (h a List.mem_cons_self).step sys s
          rw [runToks]
          revert hs
          cases stepToken p sys a s false with
          | cont s2 => exact fun _ => ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) s2
          | halt c v => exact fun _ => .inr ⟨c, v, rfl⟩
          | contSpan => exact fun h => h.elim
          | haltSpan => exact fun h => h.elim
      rcases hr E (fun t ht => h t (List.mem_cons_of_mem _ ht)) s1 with ⟨x, e⟩ | ⟨c, v, e⟩ <;> rw [e]
    | halt => intro _; rfl
    | contSpan => exact fun h => h.elim
    | haltSpan => exact fun h => h.elim

/-- **A run cut short by the meter** halts where the longer run does. -/
theorem replay_cut {p : PackedIrProg} (sys : SyscallHandler) : ∀ (toks rest : List Token) (s : PackedIrState), rest ≠ [] → (∀ t ∈ toks, ColdTok p.version t) →
    s.vm.cu.toInt ≤ toks.length → ∀ {code : ExitCode} {vm : VmState}, replay p sys toks s = .halt code vm →
    runToks p sys (toks ++ rest) s = .halt code vm
  | [], [], _, h, _, _, _, _ => absurd rfl h
  | [], r :: rest, s, _, _, hcu, code, vm => fun hr => by
    cases hr
    have hz : s.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; simpa using hcu
    rw [List.nil_append, runToks]
    unfold stepToken; rw [ite_eq_left hz]
  | a :: toks, rest, s, hne, h, hcu, code, vm => fun hr => by
    have hs := (h a List.mem_cons_self).step sys s
    rw [List.cons_append, runToks]
    rw [replay] at hr
    revert hs hr
    cases stepToken p sys a s false with
    | cont s1 =>
      intro hr hs
      obtain ⟨hz, g⟩ : _ ∧ Straightened s s1 := hs
      refine replay_cut sys toks rest s1 hne (fun t ht => h t (List.mem_cons_of_mem _ ht)) ?_ hr
      rw [g.cu, (cu_step hz).1]
      rw [List.length_cons] at hcu; omega
    | halt => intro hr _; dsimp only at hr ⊢; cases hr; rfl
    | contSpan => exact fun _ h => h.elim
    | haltSpan => exact fun _ h => h.elim

end Trjitt.Backend.X64ColdMacro
