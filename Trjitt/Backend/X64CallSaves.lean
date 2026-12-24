import Trjitt.Backend.X64CallKit

/-!
# Pushing and popping a list of registers

A direct call saves the registers its callee writes, so the pushes of its thunk and the pops of its tail are lists.
`pushes_run` and `pops_run` run them.
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 : State} {off : UInt32 → Nat}

theorem itemsLen_cons (x : Item) (l : List Item) : itemsLen (x :: l) = x.len + itemsLen l := by simp [itemsLen]

theorem itemsLen_append (l l' : List Item) : itemsLen (l ++ l') = itemsLen l + itemsLen l' := by simp [itemsLen]

/-- The words the registers `l` go to, pushed from `rsp = stackBase + o`. -/
def savedFacts (v : X64Reg → BitVec 64) (o : Nat) : List X64Reg → List Fact
  | [] => []
  | r :: l => .w64 (.stk (o - 8)) (v r) :: savedFacts v (o - 8) l

theorem savedFacts_mem (v : X64Reg → BitVec 64) : ∀ (l : List X64Reg) (o i : Nat) (r : X64Reg), l[i]? = some r →
    Fact.w64 (.stk (o - 8 * (i + 1))) (v r) ∈ savedFacts v o l
  | [], _, _, _, h => by simp at h
  | x :: l, o, 0, r, h => by simp at h; subst h; exact List.mem_cons_self
  | x :: l, o, i + 1, r, h => by
    have := savedFacts_mem v l (o - 8) i r (by simpa using h)
    rw [show o - 8 * (i + 1 + 1) = o - 8 - 8 * (i + 1) by omega]
    exact List.mem_cons_of_mem _ this

/-- They all lie at or above the last one. -/
theorem savedFacts_clear {n x : Nat} (v : X64Reg → BitVec 64) : ∀ (l : List X64Reg) (o : Nat), x + n + 8 * l.length ≤ o →
    Clear n (.stk x) (savedFacts v o l)
  | [], _, _ => clear_nil
  | r :: l, o, h => by
    rw [List.length_cons] at h
    exact clear_ss (savedFacts_clear v l (o - 8) (by omega)) (.inr (by omega))

theorem pushes_run (z : RunIn prof a img hi s0) (v : X64Reg → BitVec 64) : ∀ (l : List X64Reg) (o k : Nat) (g : Gprs) (F : List Fact) (s : State),
    CS a lo hi c s0 k g F s → (∀ r ∈ l, r ≠ rsp ∧ g.get r = v r) → g.get rsp = a.stackBase.add o → lo + 8 * l.length ≤ o → o ≤ hi →
    (∀ x, x + 8 ≤ o → Clear 8 (.stk x) F) → ItemsAt img off k (l.map fun r => .ins (Trjitt.Emit.X64Encoder.push64 r)) →
    ExecReach prof s (CS a lo hi c s0 (k + itemsLen (l.map fun r => .ins (Trjitt.Emit.X64Encoder.push64 r)))
      (g.set rsp (a.stackBase.add (o - 8 * l.length))) (savedFacts v o l ++ F))
  | [], o, k, g, F, s, h, _, hsp, _, _, _, _ => by
    refine ExecReach.refl (h.cast rfl ?_ fun _ hf => hf)
    rw [show o - 8 * ([] : List X64Reg).length = o from rfl, ← hsp, gprs_set_get]
  | r :: l, o, k, g, F, s, h, hv, hsp, hlo, ho, hcl, hc => by
    rw [List.length_cons] at hlo
    rw [List.map_cons] at hc ⊢
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨hr, hv1⟩ := hv r List.mem_cons_self
    refine ExecReach.step (h.push z r (o - 8) (by rw [hsp]; exact congrArg _ (by omega)) (by omega) (by omega) (hcl _ (by omega)) c1) fun s1 h1 => ?_
    refine (pushes_run z v l (o - 8) _ _ _ s1 h1 (fun x hx => ⟨(hv x (List.mem_cons_of_mem _ hx)).1, ?_⟩) (gprs_get_set_self _ _ _) (by omega) (by omega)
      (fun x hx => clear_ss (hcl x (by omega)) (.inr (by omega))) c2).mono fun s2 h2 => h2.cast ?_ ?_ fun f hf => ?_
    · rw [gprs_get_set_ne _ (Ne.symm (hv x (List.mem_cons_of_mem _ hx)).1)]; exact (hv x (List.mem_cons_of_mem _ hx)).2
    · rw [itemsLen_cons]; show _ = k + ((Trjitt.Emit.X64Encoder.push64 r).length + _); omega
    · rw [List.length_cons, show o - 8 - 8 * l.length = o - 8 * (l.length + 1) by omega]
      apply gprs_ext; intro x
      by_cases e : x = rsp
      · subst e; rw [gprs_get_set_self, gprs_get_set_self]
      · rw [gprs_get_set_ne _ (Ne.symm e), gprs_get_set_ne _ (Ne.symm e), gprs_get_set_ne _ (Ne.symm e)]
    · rw [hv1]
      simp only [savedFacts, List.cons_append, List.mem_cons, List.mem_append] at hf ⊢
      rcases hf with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

/-- The registers after popping `l`: each has its word, the others are untouched. -/
theorem pops_run (z : RunIn prof a img hi s0) (v : X64Reg → BitVec 64) {F : List Fact} : ∀ (l : List X64Reg) (o k : Nat) (g : Gprs) (s : State),
    CS a lo hi c s0 k g F s → rsp ∉ l → g.get rsp = a.stackBase.add o →
    (∀ i r, l[i]? = some r → Fact.w64 (.stk (o + 8 * i)) (v r) ∈ F) → ItemsAt img off k (l.map fun r => .ins (Trjitt.Emit.X64Encoder.pop64 r)) →
    ExecReach prof s (fun s' => ∃ g', CS a lo hi c s0 (k + itemsLen (l.map fun r => .ins (Trjitt.Emit.X64Encoder.pop64 r))) g' F s' ∧
      g'.get rsp = a.stackBase.add (o + 8 * l.length) ∧ ∀ r, r ≠ rsp → g'.get r = if r ∈ l then v r else g.get r)
  | [], o, k, g, s, h, _, hsp, _, _ => ExecReach.refl ⟨g, h, hsp, fun r _ => by simp⟩
  | r :: l, o, k, g, s, h, hr, hsp, hF, hc => by
    rw [List.map_cons] at hc ⊢
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨n1, n2⟩ := not_or.mp (mt List.mem_cons.mpr hr)
    refine ExecReach.step (h.pop z r o (v r) (hF 0 r rfl) hsp c1) fun s1 h1 => ?_
    refine (pops_run z v l (o + 8) _ _ s1 h1 n2 ?_ (fun i x hi => ?_) c2).mono fun s2 ⟨g', h2, h3, h4⟩ => ⟨g', h2.cast ?_ rfl fun _ hf => hf, ?_, fun x hx => ?_⟩
    · rw [gprs_get_set_ne _ (Ne.symm n1), gprs_get_set_self]
    · have := hF (i + 1) x (by simpa using hi)
      rwa [show o + 8 + 8 * i = o + 8 * (i + 1) by omega]
    · rw [itemsLen_cons]; show _ = k + ((Trjitt.Emit.X64Encoder.pop64 r).length + _); omega
    · rw [h3, List.length_cons]; exact congrArg _ (by omega)
    · rw [h4 x hx]
      by_cases e : x = r
      · subst e; rw [gprs_get_set_self]; simp
      · rw [gprs_get_set_ne _ (Ne.symm e), gprs_get_set_ne _ (Ne.symm hx)]
        simp only [List.mem_cons, e, false_or]

end

#trjitt_verify_axioms pushes_run
#trjitt_verify_axioms pops_run

end Trjitt.Backend.X64OpSimCall
