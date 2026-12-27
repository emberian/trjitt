-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewPatch

/-! In-place opening of the last candidate of a successful external read.
An account can have several overlapping rows. The callback log contains
physical indices, in order, and charges the full width of a request to the
row selected by its first byte. -/

namespace Trjitt.Backend.SkewReadTrace
open Sbpf X64HostOracle

structure Access where
  account : Nat
  addr : UInt64
  width : Nat
  deriving DecidableEq

def Access.Valid (x : Access) (m : GuestMem) : Prop :=
  1 ≤ x.width ∧ x.width ≤ 8 ∧ x.account < m.extRegions.size ∧
  (m.extRegions[x.account]!).vaddr.toNat ≤ x.addr.toNat ∧
  x.addr.toNat + x.width ≤
    (m.extRegions[x.account]!).vaddr.toNat + (m.extRegions[x.account]!).data.size

instance (x : Access) (m : GuestMem) : Decidable (x.Valid m) := by
  unfold Access.Valid
  infer_instance

def Short (L : HostLayout) (x : Access) (k : Nat) : Prop :=
  (L.ext k).len.toNat < x.addr.toNat - (L.ext k).vmAddr.toNat + x.width

/-- Only actual misses add a callback. The second probe must hit. -/
inductive Run (C : Capacity) (m : GuestMem) :
    HostLayout → List Access → HostLayout → List Nat → Prop
  | done (L) : Run C m L [] L []
  | hit {L : HostLayout} {x : Access} {xs K log} (fits : L.LoadHit m x.addr x.width)
      (tail : Run C m L xs K log) : Run C m L (x :: xs) K log
  | openOne {L : HostLayout} {x : Access} {k xs K log} (miss : ¬ L.LoadHit m x.addr x.width)
      (request : Opens C L x.addr x.width k)
      (retry : (L.openRow C k).LoadHit m x.addr x.width)
      (tail : Run C m (L.openRow C k) xs K log) : Run C m L (x :: xs) K (k :: log)

variable {C : Capacity} {L K : HostLayout} {m : GuestMem} {x : Access}
  {xs : List Access} {log : List Nat} {k : Nat}

theorem Access.Valid.ok (h : x.Valid m) : GuestLoadOk m x.addr x.width :=
  ⟨h.1, h.2.1, .inr ⟨x.account, h.2.2.1, h.2.2.2.1, by
    have := h.2.2.2.1
    have := h.2.2.2.2
    omega⟩⟩

theorem Access.Valid.row (h : x.Valid m) (t : SkewTableOk C L m) :
    ∃ j, Opens C L x.addr x.width j ∧ L.home j = .ext x.account := by
  obtain ⟨one, eight, i, lo, stop⟩ := h
  obtain ⟨j, c, home, reach⟩ := t.logical.covers x.account i x.addr x.width one eight lo stop
  change x.addr.toNat + x.width ≤ (L.ext j).vmAddr.toNat + ((L.ext j).reveal C).len.toNat at reach
  have := c.physical.le
  exact ⟨j, ⟨c.physical, by omega⟩, home⟩

theorem Access.Valid.miss (h : x.Valid m) (r : Regions m) (cand : Candidate L x.addr k)
    (short : Short L x k) : ¬ L.LoadHit m x.addr x.width := by
  rintro (⟨rid, lo, stop⟩ | ⟨j, c, fits⟩)
  · have disj := r.ext_flat_disj x.account h.2.2.1 rid
    unfold guestDisjoint at disj
    obtain ⟨one, _, _, low, high⟩ := h
    omega
  · obtain rfl := c.unique cand
    exact (Nat.not_le_of_lt short) fits

theorem run (t : SkewTableOk C L m) (valid : ∀ x ∈ xs, x.Valid m) :
    ∃ K log, Run C m L xs K log := by
  induction xs generalizing L with
  | nil => exact ⟨_, _, .done L⟩
  | cons x xs ih =>
    have vx := valid x (by simp)
    have vt : ∀ y ∈ xs, y.Valid m := fun y hy => valid y (List.mem_cons_of_mem _ hy)
    by_cases hit : L.LoadHit m x.addr x.width
    · obtain ⟨K, log, h⟩ := ih t vt
      exact ⟨K, log, .hit hit h⟩
    · obtain ⟨j, o⟩ := t.opens hit vx.ok
      obtain ⟨K, log, h⟩ := ih (t.openRow j) vt
      exact ⟨K, j :: log, .openOne hit o (o.hit m) h⟩

/-- Every row not named in the log is byte-for-byte unchanged. -/
theorem Run.rows (h : Run C m L xs K log) :
    K.reveal C = L.reveal C ∧
    ∀ j, K.ext j = if j ∈ log then (L.ext j).reveal C else L.ext j := by
  induction h with
  | done => exact ⟨rfl, by simp⟩
  | hit _ _ ih => exact ih
  | @openOne L x k xs K log _ _ _ _ ih =>
    refine ⟨ih.1.trans (L.openRow_same C k), fun j => ?_⟩
    rw [ih.2]
    have same : ((L.openRow C k).ext j).reveal C = (L.ext j).reveal C :=
      congrArg (fun T => T.ext j) (L.openRow_same C k)
    rw [same]
    by_cases e : j = k
    · subst j
      simp [HostLayout.openRow, ExtEntry.reveal]
    · simp [HostLayout.openRow, e]

def Demand (L : HostLayout) (xs : List Access) (j : Nat) : Prop :=
  ∃ y ∈ xs, Candidate L y.addr j ∧ Short L y j

theorem demand_open (L : HostLayout) (C : Capacity) (j k : Nat) (ne : j ≠ k) :
    Demand (L.openRow C k) xs j ↔ Demand L xs j := by
  have e : (L.openRow C k).ext j = L.ext j := by simp [HostLayout.openRow, ne]
  have a : ∀ y, Short (L.openRow C k) y j ↔ Short L y j := by
    intro y; unfold Short; rw [e]
  constructor
  · rintro ⟨y, hy, c, sh⟩
    exact ⟨y, hy, ⟨c.lt, c.le, c.last⟩, (a y).mp sh⟩
  · rintro ⟨y, hy, c, sh⟩
    exact ⟨y, hy, ⟨c.lt, c.le, c.last⟩, (a y).mpr sh⟩

theorem no_repeat (t : SkewTableOk C L m) (valid : ∀ x ∈ xs, x.Valid m) (k : Nat) :
    ¬ Demand (L.openRow C k) xs k := by
  rintro ⟨y, hy, c, sh⟩
  obtain ⟨j, o, _⟩ := (valid y hy).row t
  have eq : j = k := o.cand.unique ⟨c.lt, c.le, c.last⟩
  subst j
  simp only [Short, HostLayout.openRow, ↓reduceIte] at sh
  exact Nat.not_lt_of_le o.fits sh

/-- Exact callback cost for any stream of scalar external loads. -/
theorem Run.cost (h : Run C m L xs K log) (r : Regions m)
    (t : SkewTableOk C L m) (valid : ∀ x ∈ xs, x.Valid m) :
    log.Nodup ∧ ∀ j, j ∈ log ↔ Demand L xs j := by
  induction h with
  | done => simp [Demand]
  | @hit L x xs K log fits _ ih =>
    obtain ⟨nd, mem⟩ := ih t fun y hy => valid y (List.mem_cons_of_mem _ hy)
    refine ⟨nd, fun j => (mem j).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy, a⟩; exact ⟨y, List.mem_cons_of_mem _ hy, a⟩
    · rintro ⟨y, hy, a⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ((valid y (by simp)).miss r a.1 a.2 fits).elim
      · exact ⟨y, hy, a⟩
  | @openOne L x k xs K log miss req _ _ ih =>
    have vt : ∀ y ∈ xs, y.Valid m := fun y hy => valid y (List.mem_cons_of_mem _ hy)
    obtain ⟨nd, mem⟩ := ih (t.openRow k) vt
    have short : Short L x k :=
      Nat.lt_of_not_le fun le => miss (.inr ⟨k, req.cand, le⟩)
    refine ⟨List.nodup_cons.mpr ⟨fun hk => no_repeat t vt k ((mem k).mp hk), nd⟩, fun j => ?_⟩
    by_cases eq : j = k
    · subst j
      exact ⟨fun _ => ⟨x, by simp, req.cand, short⟩, fun _ => by simp⟩
    rw [List.mem_cons, or_iff_right eq, mem j, demand_open L C j k eq]
    constructor
    · rintro ⟨y, hy, a⟩; exact ⟨y, List.mem_cons_of_mem _ hy, a⟩
    · rintro ⟨y, hy, c, a⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (eq (c.unique req.cand)).elim
      · exact ⟨y, hy, c, a⟩

#trjitt_verify_axioms Access.Valid.ok
#trjitt_verify_axioms Access.Valid.row
#trjitt_verify_axioms Access.Valid.miss
#trjitt_verify_axioms run
#trjitt_verify_axioms Run.rows
#trjitt_verify_axioms demand_open
#trjitt_verify_axioms no_repeat
#trjitt_verify_axioms Run.cost

end Trjitt.Backend.SkewReadTrace
