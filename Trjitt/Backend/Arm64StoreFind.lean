import Trjitt.Backend.Arm64StoreWalk

/-!
# The whole store walk

`storeWalk` runs the store helper's loop over a table of any length and matches it with
`storeFind`, the first decisive verdict in table order.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle (add_toNat read_congr)

/-- The low word of a 16-byte read. -/
theorem read16_split' {a : BitVec 64} {s : ArmState} {hi lo : BitVec 64} :
    read_mem_bytes 16 a s = (hi ++ lo).cast (by decide) → read_mem_bytes 8 a s = lo := by
  intro h
  rw [← pair_lo hi lo, ← h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', Memory.State.read_mem_bytes_eq_mem_read_bytes,
    Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by decide),
    Memory.getLsbD_read_bytes (by decide)]
  have h1 : j < 8 * 8 := hj
  have h2 : 0 + j < 16 * 8 := by omega
  simp only [hj, h1, h2, Nat.zero_add, decide_true, Bool.true_and]
  simp only [show j < 16 * 8 by omega, decide_true, Bool.true_and]

/-- One entry of the table as the store loop reads it. -/
structure StoreEntry extends Entry where
  flags : BitVec 32

/-- How the store search ends. -/
inductive Found where
  | hit (host : BitVec 64)
  | cow
  | refuse

/-- The first decisive verdict in table order. A store no entry decides is refused. -/
def storeFind (v n : BitVec 64) : List StoreEntry → Found
  | [] => .refuse
  | e :: es =>
    match verdict e.vm e.len v n e.flags (es.head?.map (·.vm)) with
    | .hit => .hit (e.host + (v - e.vm))
    | .cow => .cow
    | .refuse => .refuse
    | .next => storeFind v n es

/-- Where the loop at word `i` ends for each result. -/
def StoreDone (base : BitVec 64) (i : Nat) (s : ArmState) : Found → Prop
  | .hit h => ∃ t, Cur base loopMask s (i + 37) t ∧ r (.GPR xTmp1) t = h
  | .cow => ∃ t, Cur base loopMask s (i + 41) t
  | .refuse => ∃ t, Cur base loopMask s (i + 30) t

theorem StoreDone.after {base : BitVec 64} {i j : Nat} {s t : ArmState} {f : Found}
    (c : Cur base loopMask s j t) (h : StoreDone base i t f) : StoreDone base i s f := by
  cases f with
  | hit h0 => obtain ⟨u, cu, hu⟩ := h; exact ⟨u, c.then cu, hu⟩
  | cow => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then cu⟩
  | refuse => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then cu⟩

/-- **The store walk**, for a table of any length. -/
theorem storeWalk (base : BitVec 64) (i : Nat) (es : List StoreEntry) :
    ∀ (s : ArmState), r .PC s = wordAddr base i → r .ERR s = .None →
      HasWords base i s storeLoopWords →
      (r (.GPR xFrameTop) s).toNat = (r (.GPR xCallDepth) s).toNat + 32 * es.length →
      (∀ k (hk : k < es.length), StoreEntryIs s (r (.GPR xCallDepth) s + BitVec.ofNat 64 (32 * k))
        es[k].vm es[k].len es[k].host es[k].flags) →
      StoreDone base i s (storeFind (r (.GPR xWin0) s) (r (.GPR xWin1) s) es) := by
  induction es with
  | nil =>
    intro s hpc herr hw hend _
    obtain ⟨s1, c1, _, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
      (stepSpec_cmpReg64 _ (wordAddr base i) xCallDepth xFrameTop (by decide) (by decide))
      ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have cs1 : ConditionHolds Cond.cs s1 = true :=
      (q1 .ge (by decide)).trans (decide_eq_true (show (r (.GPR xFrameTop) s).toNat ≤
        (r (.GPR xCallDepth) s).toNat by simp at hend; omega))
    obtain ⟨s2, c2, _⟩ := c1.step (j := i + 30) (stepSpec_bcond _ (wordAddr base (i + 1)) Cond.cs _)
      ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
        rw [hu, cs1, ite_eq_left rfl]; exact branch19 base (i + 1) 29 (by decide))
    exact ⟨s2, c2.widen (by decide)⟩
  | cons e es ih =>
    intro s hpc herr hw hend hes
    have h0 := hes 0 (by simp)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at h0
    simp only [List.length_cons] at hend
    have ht := (r (.GPR xFrameTop) s).isLt
    have hstep := storeIter base i s hpc herr hw (after := es.head?.map (·.vm)) (by omega) h0 (by
      cases es with
      | nil => simpa using hend
      | cons a as =>
        simp only [List.length_cons] at hend
        refine ⟨by omega, ?_⟩
        have h1 := (hes 1 (by simp)).pair
        simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        exact read16_split' h1)
    unfold storeFind
    generalize verdict e.vm e.len (r (.GPR xWin0) s) (r (.GPR xWin1) s) e.flags (es.head?.map (·.vm)) = o at hstep ⊢
    cases o with
    | hit => exact hstep
    | cow => exact hstep
    | refuse => exact hstep
    | next =>
      obtain ⟨t, ct, xt⟩ := hstep
      have mt : t.mem = s.mem := ct.frame.mem_eq_of_pure
      have hx : (r (.GPR xCallDepth) s + 32#64).toNat = (r (.GPR xCallDepth) s).toNat + 32 :=
        add_toNat (i := 32) (by omega)
      have h := ih t ct.pc ct.frame.err (hw.keep ct)
        (by rw [ct.frame.gpr xFrameTop (by decide), xt, hx]; omega)
        (fun k hk => by
          have hk1 := hes (k + 1) (by simp; omega)
          rw [xt, BitVec.add_assoc, show 32#64 + BitVec.ofNat 64 (32 * k) = BitVec.ofNat 64 (32 * (k + 1)) by
            rw [show 32#64 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]; congr 1; omega]
          exact ⟨⟨(read_congr (by decide) (fun j _ => congrFun mt _)).trans hk1.pair,
            (read_congr (by decide) (fun j _ => congrFun mt _)).trans hk1.host⟩,
            (read_congr (by decide) (fun j _ => congrFun mt _)).trans hk1.flags⟩)
      rw [ct.frame.gpr xWin0 (by decide), ct.frame.gpr xWin1 (by decide)] at h
      exact h.after ct

#trjitt_verify_axioms storeWalk

end Trjitt.Backend.Arm64SlowMem
