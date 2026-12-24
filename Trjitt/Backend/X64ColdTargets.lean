import Trjitt.Backend.X64ColdEmit

/-!
# The jump targets of the listed stepper

Every branch, call and address of the stepper aims at one of its own labels or at a fixed helper.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Every relocated target of the items satisfies `P`. -/
def Aims (P : UInt32 → Prop) (is : List Item) : Prop := ∀ opc t, Item.rel opc t ∈ is → P t

section

variable {P : UInt32 → Prop}

theorem aims_nil : Aims P [] := fun _ _ h => nomatch h

theorem aims_ins {bs : List Byte} {is : List Item} (h : Aims P is) : Aims P (.ins bs :: is) := fun opc t hm => by
  rcases List.mem_cons.mp hm with e | hm
  · cases e
  · exact h opc t hm

theorem aims_rel {opc : List Byte} {t : UInt32} {is : List Item} (ht : P t) (h : Aims P is) : Aims P (.rel opc t :: is) :=
  fun opc' t' hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ht
    · exact h opc' t' hm

theorem aims_append {xs ys : List Item} (h : Aims P xs) (h' : Aims P ys) : Aims P (xs ++ ys) := fun opc t hm =>
  (List.mem_append.mp hm).elim (h opc t) (h' opc t)

theorem aims_code {xs ys : List L} (h : Aims P (code xs)) (h' : Aims P (code ys)) : Aims P (code (xs ++ ys)) := by
  rw [code_append]; exact aims_append h h'

theorem aims_items {is : List Item} (h : Aims P is) : Aims P (code (is.map L.i)) := by rw [code_items]; exact h

theorem aims_jc {cc : X64Cond} {t : UInt32} {is : List Item} (ht : P t) (h : Aims P is) : Aims P (jc cc t :: is) := aims_rel ht h
theorem aims_jm {t : UInt32} {is : List Item} (ht : P t) (h : Aims P is) : Aims P (jm t :: is) := aims_rel ht h
theorem aims_cnil : Aims P (code []) := aims_nil
theorem aims_ci {x : Item} {r : List L} (h : Aims P (x :: code r)) : Aims P (code (.i x :: r)) := h
theorem aims_clab {k : Nat} {r : List L} (h : Aims P (code r)) : Aims P (code (.lab k :: r)) := h
theorem aims_cal {r : List L} (h : Aims P (code r)) : Aims P (code (.al :: r)) := h

/-- Walk a list of items or code. -/
macro "aim" : tactic => `(tactic| repeat (with_reducible first
  | exact aims_nil | exact aims_cnil | refine aims_ci ?_ | refine aims_clab ?_ | refine aims_cal ?_
  | refine aims_ins ?_ | refine aims_jc ?_ ?_ | refine aims_jm ?_ ?_ | refine aims_rel ?_ ?_
  | assumption | refine aims_code ?_ ?_ | refine aims_items ?_ | refine aims_append ?_ ?_))

theorem aims_reload (bias : Nat) : Aims P (reloadItems bias) := by unfold reloadItems; aim

theorem aims_leave {epi : UInt32} (he : P epi) (bias : Nat) (ec : UInt32) : Aims P (leaveItems bias epi ec) := by
  have h := aims_reload (P := P) bias
  unfold leaveItems; aim

theorem aims_lookup {t : UInt32} (h : P t) (r : X64Reg) : Aims P (lookupItems t r) := by unfold lookupItems; aim

theorem aims_trap {epi : UInt32} (he : P epi) (bias : Nat) (k ec : UInt32) : Aims P (trapItems bias epi k ec) := by
  have v := aims_leave he bias ec
  unfold trapItems; aim

theorem aims_frame (x : Int32) : Aims P (indirectFrameItems x) := by
  intro opc t hx
  unfold indirectFrameItems at hx
  simp [optIns, indirectHead] at hx
  try (split at hx <;> simp at hx)

theorem aims_pop : Aims P (popItems .indirect) := by
  intro opc t hx
  simp [popItems, Trjitt.Backend.X64Rel.popTail] at hx

theorem aims_dispatchItems {t : UInt32} (h : P t) : Aims P (dispatchItems t) := by unfold dispatchItems; aim

variable {n c : Nat} (hl : ∀ k, k < c → P (lid n k))
include hl

theorem aims_cases {done : UInt32} (hd : P done) : ∀ (tab : List (UInt8 × List Item)) (m : Nat), (∀ x ∈ tab, Aims P x.2) →
    m + tab.length ≤ c → Aims P (code (casesL n done m tab)) := by
  intro tab
  induction tab with
  | nil => intro m _ _; exact aims_nil
  | cons x r ih =>
    intro m hx hm
    rw [List.length_cons] at hm
    rw [casesL]
    refine aims_code ?_ (ih (m + 1) (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by omega))
    unfold caseL
    show Aims P (.ins _ :: jc .ne (lid n m) :: code (x.2.map .i ++ [.i (jm done), .lab m]))
    exact aims_ins (aims_rel (hl m (by omega)) (aims_code (aims_items (hx x List.mem_cons_self)) (aims_rel hd aims_nil)))

theorem aims_sdiv {m : Nat} {tag : UInt8} {w32 isMod : Bool} {z o d : UInt32} (hz : P z) (ho : P o) (hd : P d) (hm : m + 2 ≤ c) :
    Aims P (code (sdivL n m tag w32 isMod z o d)) := by
  have h1 := hl m (by omega)
  have h2 := hl (m + 1) (by omega)
  unfold sdivL
  cases w32 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> aim

theorem aims_alu64 {m : Nat} {s z o : UInt32} (hs : P s) (hz : P z) (ho : P o) (hm : m + 23 ≤ c) :
    Aims P (code (alu64L n m s z o)) := by
  unfold alu64L
  refine aims_code (aims_code (aims_code (aims_cases hl hs _ _ ?_ (by show m + 16 ≤ c; omega)) (aims_sdiv hl hz ho hs (by omega)))
    (aims_sdiv hl hz ho hs (by omega))) (aims_cases hl hs _ _ ?_ (by show m + 20 + 3 ≤ c; omega))
  · unfold tab64a udiv64
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> aim
  · unfold tab64b
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> aim

theorem aims_alu32 {m : Nat} {s z o : UInt32} (hs : P s) (hz : P z) (ho : P o) (hm : m + 18 ≤ c) :
    Aims P (code (alu32L n m s z o)) := by
  unfold alu32L
  refine aims_code (aims_code (aims_cases hl hs _ _ ?_ (by show m + 14 ≤ c; omega)) (aims_sdiv hl hz ho hs (by omega)))
    (aims_sdiv hl hz ho hs (by omega))
  unfold tab32 udiv32
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> aim

theorem aims_mem {m : Nat} {lo st nx av aS tl ts : UInt32} (h1 : P lo) (h2 : P st) (h3 : P nx) (h4 : P av) (h5 : P aS) (h6 : P tl)
    (h7 : P ts) (hm : m + 16 ≤ c) : Aims P (code (memL n m lo st nx av aS tl ts)) := by
  unfold memL
  refine aims_code (aims_code (aims_code (aims_code (aims_code (aims_code (aims_cases hl h3 _ _ ?_ (by show m + 1 ≤ c; omega))
    (aims_cases hl h1 _ _ ?_ (by show m + 1 + 1 ≤ c; omega))) (aims_cases hl h2 _ _ ?_ (by show m + 2 + 2 ≤ c; omega)))
    (aims_cases hl h3 _ _ ?_ (by show m + 4 + 1 ≤ c; omega))) (aims_cases hl h2 _ _ ?_ (by show m + 5 + 3 ≤ c; omega)))
    (aims_cases hl h2 _ _ ?_ (by show m + 8 + 4 ≤ c; omega))) (aims_cases hl h3 _ _ ?_ (by show m + 12 + 4 ≤ c; omega))
  all_goals
    simp only [tabMemA, tabMemB, tabEnd1, tabEnd2, tabLd, tabSt, ldxItems, stItems, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · aim
  · aim
  · exact ⟨by aim, by aim⟩
  · aim
  · exact ⟨by aim, by aim, by aim⟩
  · exact ⟨by aim, by aim, by aim, by aim⟩
  · exact ⟨by aim, by aim, by aim, by aim⟩

theorem aims_jcc {m : Nat} {tag : UInt8} {w32 : Bool} {t f : UInt32} (ht : P t) (hf : P f) (hm : m + 12 ≤ c) :
    Aims P (code (jccCaseL n m tag w32 t f)) := by
  have h1 := hl m (by omega)
  have hc : Aims P (code (casesL n f (m + 1) (condTab w32 t))) := by
    refine aims_cases hl hf _ _ ?_ (by show m + 1 + 11 ≤ c; omega)
    intro x hx
    unfold condTab at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · aim
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      aim
  unfold jccCaseL jccL jccHead
  aim

theorem aims_mid {m bias : Nat} {mc : X64ColdMidConfig} {t f dc hot top em dp inv : UInt32} (h1 : P t) (h2 : P f) (h3 : P dc)
    (h4 : P hot) (h5 : P top) (h6 : P em) (h7 : P dp) (h8 : P inv) (h9 : P mc.syscallTrampTgt) (hm : m + 29 + sysN mc ≤ c) :
    Aims P (code (midL n m bias mc t f dc hot top em dp inv)) := by
  have hr := aims_reload (P := P) bias
  have hx : P (lid n (m + 28 + sysN mc)) := hl _ (by omega)
  have one : ∀ {k : Nat} {tag : UInt8} {ys : List Item} {d : UInt32}, P d → Aims P ys → k + 1 ≤ c →
      Aims P (code (casesL n d k [(tag, ys)])) := fun hd hy hk =>
    aims_cases hl hd _ _ (fun x hx => by rw [List.mem_singleton.mp hx]; exact hy) hk
  unfold midL
  refine aims_code (aims_code (aims_code (aims_code (aims_code (aims_code (aims_code (one h6 aims_nil (by omega))
    (one h1 aims_nil (by omega))) (aims_jcc hl h1 h2 (by omega))) (aims_jcc hl h1 h2 (by omega)))
    (one h3 ?_ (by omega))) ?_) (one h3 ?_ (by omega))) ?_
  · unfold callImmItems; aim
  · split
    · refine one h4 ?_ (by omega)
      unfold callSysItems; aim
    · exact aims_nil
  · unfold callRegItems; aim
  · have hp : Aims P exitPopRetItems := by unfold exitPopRetItems; aim
    unfold exitCaseL; aim

end

section

variable {P : UInt32 → Prop} {n : Nat}

/-- The stepper's front, tail and halts. -/
theorem aims_head {pool : UInt32} (dict : Nat) (m : Bool) (hl : ∀ k, k < 88 → P (lid n k)) (h1 : P pool) :
    Aims P (code (headL n pool dict m)) := by
  have l1 := hl 1 (by decide)
  have l2 := hl 2 (by decide)
  have l3 := hl 3 (by decide)
  have l4 := hl 4 (by decide)
  have l5 := hl 5 (by decide)
  have l9 := hl 9 (by decide)
  have l10 := hl 10 (by decide)
  have l17 := hl 17 (by decide)
  have l26 := hl 26 (by decide)
  have l27 := hl 27 (by decide)
  have ha : Aims P (code (List.replicate 29 L.al)) := aims_nil
  unfold headL spillItems entryItems fetchItems indexItems meterItems chargeItems deoptItems decodeItems
  cases m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> aim

theorem aims_next (m : Bool) (hl : ∀ k, k < 88 → P (lid n k)) : Aims P (code (nextL n m)) := by
  have l0 := hl 0 (by decide)
  have l7 := hl 7 (by decide)
  have l10 := hl 10 (by decide)
  have l17 := hl 17 (by decide)
  unfold nextL
  cases m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> aim

theorem aims_halt {epi : UInt32} {c : Nat} (bias : Nat) (hl : ∀ k, k < 88 → P (lid n k)) (c0 : P (lid n c)) (c1 : P (lid n (c + 1)))
    (h4 : P epi) : Aims P (code (haltL n c bias epi)) := by
  have l13 := hl 13 (by decide)
  have l16 := hl 16 (by decide)
  have hr := aims_reload (P := P) bias
  have v1 := aims_leave h4 bias ExitCode.outOfCompute.toUInt32
  have v2 := aims_leave h4 bias ExitCode.divByZeroOrOverflow.toUInt32
  have v3 := aims_leave h4 bias ExitCode.accessViolation.toUInt32
  unfold haltL refundL
  aim

theorem aims_jump {pool : UInt32} {c : Nat} (bias : Nat) {mc : X64ColdMidConfig} (hl : ∀ k, k < 88 → P (lid n k)) (h1 : P pool)
    (c0 : P (lid n c)) (c1 : P (lid n (c + 1))) (m2 : P mc.pcTableTgt) (m5 : P mc.overrunStubTgt) :
    Aims P (code (jumpL n c bias pool mc)) := by
  have l10 := hl 10 (by decide)
  have l17 := hl 17 (by decide)
  have l26 := hl 26 (by decide)
  have hr := aims_reload (P := P) bias
  have hk := aims_lookup m2 rsi
  unfold jumpL; aim

theorem aims_dispatch {epi : UInt32} {c : Nat} {mc : X64ColdMidConfig} (h4 : P epi) (c0 : P (lid n c)) (c1 : P (lid n (c + 1)))
    (c2 : P (lid n (c + 2))) (m2 : P mc.pcTableTgt) (m3 : P mc.coldMidTgt) (m4 : P mc.coldStepCoreTgt) (m5 : P mc.overrunStubTgt) :
    Aims P (code (dispatchL n c epi mc)) := by
  have hk := aims_lookup m2 rdx
  have hdi := aims_dispatchItems m3
  have hif := aims_frame (P := P) (x64CallFrameStep mc.ver mc.cfg)
  have hpo := aims_pop (P := P)
  unfold dispatchL; aim

theorem aims_midHalt {epi : UInt32} (bias : Nat) (h4 : P epi) : Aims P (code (midHaltL bias epi)) := by
  have hr := aims_reload (P := P) bias
  have u1 := aims_trap h4 bias faultKindUnsupported.toUInt32 ExitCode.invalidCallTarget.toUInt32
  have u2 := aims_trap h4 bias 0 ExitCode.callDepthExceeded.toUInt32
  have u3 := aims_trap h4 bias 0 ExitCode.invalidCallTarget.toUInt32
  unfold midHaltL; aim

/-- **Where the stepper aims**: at its own labels and at the ids it is given. -/
theorem aims_core {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} (dict bias : Nat)
    (hl : ∀ k, k < midEnd mid + 2 → P (lid n k)) (hl' : ∀ mc, mid = some mc → ∀ k, k < midEnd mid + 7 → P (lid n k))
    (h1 : P pool) (h2 : P tl) (h3 : P ts) (h4 : P epi)
    (hm : ∀ mc, mid = some mc → P mc.syscallTrampTgt ∧ P mc.pcTableTgt ∧ P mc.coldMidTgt ∧ P mc.coldStepCoreTgt ∧ P mc.overrunStubTgt) :
    Aims P (code (coreL n pool tl ts epi mid dict bias)) := by
  have he : 86 ≤ midEnd mid := by cases mid <;> simp [midEnd]; omega
  have h88 : ∀ k, k < 88 → P (lid n k) := fun k hk => hl k (by omega)
  have l6 := h88 6 (by decide)
  have l7 := h88 7 (by decide)
  have l11 := h88 11 (by decide)
  have l12 := h88 12 (by decide)
  unfold coreL
  refine aims_code (aims_code (aims_code (aims_code (aims_code (aims_code (aims_code (aims_head dict _ h88 h1)
    (aims_alu64 hl l7 l11 l12 (by omega))) (aims_alu32 hl l6 l11 l12 (by omega)))
    (aims_mem hl (h88 28 (by decide)) l7 (h88 8 (by decide)) (h88 14 (by decide)) (h88 15 (by decide)) h2 h3 (by omega))) ?_)
    (aims_next _ h88)) (aims_halt bias h88 (hl _ (by omega)) (hl _ (by omega)) h4)) ?_
  · cases mid with
    | none => exact aims_nil
    | some mc =>
      have e : midEnd (some mc) = 115 + sysN mc := rfl
      exact aims_mid hl (h88 18 (by decide)) (h88 19 (by decide)) (h88 20 (by decide)) (h88 21 (by decide)) (h88 22 (by decide))
        (h88 23 (by decide)) (h88 24 (by decide)) (h88 25 (by decide)) (hm mc rfl).1 (by omega)
  · cases mid with
    | none => exact aims_nil
    | some mc =>
      obtain ⟨-, m2, m3, m4, m5⟩ := hm mc rfl
      have h7 := hl' mc rfl
      exact aims_code (aims_code (aims_jump bias h88 h1 (h7 _ (by omega)) (h7 _ (by omega)) m2 m5)
        (aims_dispatch h4 (h7 _ (by omega)) (h7 _ (by omega)) (h7 _ (by omega)) m2 m3 m4 m5)) (aims_midHalt bias h4)

/-- How many ids the stepper owns. -/
theorem core_allocs (n : Nat) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat) :
    midEnd mid + 2 ≤ allocs (labs (coreL n pool tl ts epi mid dict bias)) ∧
      ∀ mc, mid = some mc → midEnd mid + 7 ≤ allocs (labs (coreL n pool tl ts epi mid dict bias)) := by
  cases mid with
  | none =>
    have e : allocs (labs (coreL n pool tl ts epi none dict bias)) = 88 := by kernel_rfl
    rw [e]
    exact ⟨by decide, fun mc h => by cases h⟩
  | some mc =>
    obtain ⟨v, cg, ns, sysc, t1, t2, t3, t4, t5⟩ := mc
    have h : allocs (labs (coreL n pool tl ts epi (some ⟨v, cg, ns, sysc, t1, t2, t3, t4, t5⟩) dict bias)) =
        midEnd (some ⟨v, cg, ns, sysc, t1, t2, t3, t4, t5⟩) + 7 := by
      simp only [coreL, labs_append, dispatch_labs]
      cases sysc <;> kernel_rfl
    rw [h]
    exact ⟨by omega, fun _ _ => Nat.le_refl _⟩

#trjitt_verify_axioms aims_core
#trjitt_verify_axioms core_allocs

end

end Trjitt.Backend.X64ColdSim
