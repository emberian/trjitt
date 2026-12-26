import Trjitt.Backend.X64DeadRun
import Trjitt.Backend.X64MeterScan

/-!
# The ways out of a block, from the plan

For each end a block may have, what a right plan says of the block behind it: the constant it wants of the meter, and that the way there is one of
those `dead_back` counts (`Way`).
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64MeterCheck

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit.Meter
open Trjitt.Backend.MachPlanSliceProofs

variable {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool} {ms : Array At}

/-- Blocks start at different slots. -/
def Apart (hs : Array X64Stream.Header) : Prop :=
  ∀ i j, i < hs.size → j < hs.size → hs[i]!.startPc.toNat = hs[j]!.startPc.toNat → i = j

open Classical in
/-- What the plan has for the block that starts at `pc`. Where none starts nothing runs on without a look. -/
noncomputable def siteOf (hs : Array X64Stream.Header) (ms : Array At) (pc : Nat) : At :=
  if h : ∃ j, j < hs.size ∧ hs[j]!.startPc.toNat = pc then ms[h.choose]! else { test := true }

theorem siteOf_eq (A : Apart hs) {j : Nat} (hj : j < hs.size) : siteOf hs ms hs[j]!.startPc.toNat = ms[j]! := by
  have h : ∃ k, k < hs.size ∧ hs[k]!.startPc.toNat = hs[j]!.startPc.toNat := ⟨j, hj, rfl⟩
  unfold siteOf
  rw [dif_pos h, A _ _ h.choose_spec.1 hj h.choose_spec.2]

theorem siteOf_none {pc : Nat} (h : ∀ j, j < hs.size → hs[j]!.startPc.toNat ≠ pc) : siteOf hs ms pc = { test := true } := by
  unfold siteOf
  rw [dif_neg fun ⟨j, h1, h2⟩ => h j h1 h2]

/-- The meter less the guest's units at the end of block `i`. -/
abbrev behind (hs : Array X64Stream.Header) (ms : Array At) (i : Nat) : Int := ms[i]!.phi - ms[i]!.charge + hs[i]!.blockMaxCu.toNat

/-- The units since the last look at the end of block `i`. -/
abbrev since (hs : Array X64Stream.Header) (ms : Array At) (i : Nat) : Nat := (if ms[i]!.test then 0 else ms[i]!.run) + hs[i]!.blockMaxCu.toNat

/-- A right plan at a return site. -/
theorem EdgeOk.site {i more r : Nat} {b : Int} (A : Apart hs) (E : EdgeOk hs ms ms[i]! b (since hs ms i + more) r) : Fits hs ms i 0 (siteOf hs ms r) := by
  by_cases h : ∃ j, j < hs.size ∧ hs[j]!.startPc.toNat = r
  · obtain ⟨j, hj, rfl⟩ := h
    rw [siteOf_eq A hj]
    rcases (E.1 j hj rfl).2 with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr (Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) _) h)
  · rw [siteOf_none fun j h1 h2 => h ⟨j, h1, h2⟩]
    exact .inl rfl

section
variable {i : Nat} {rs : List At} {u : Nat}

/-- **On to a block of the same activation.** -/
theorem near_way {j t : Nat} {b : Int} (E : EdgeOk hs ms ms[i]! b (since hs ms i) t) (hj : j < hs.size) (ht : hs[j]!.startPc.toNat = t)
    (hu : u ≤ hs[i]!.blockMaxCu.toNat) : ms[j]!.phi = b ∧ Way hs ms i rs j rs u := by
  obtain ⟨h1, h2⟩ := E.1 j hj ht
  exact ⟨h1, .near (h2.imp id fun h => h.1) (h2.imp id fun h => h.2.2) hu⟩

/-- **Into a direct callee**, and what the block at the return slot wants. -/
theorem call_way {j t r : Nat} (A : Apart hs) (M : MeterOk ir hs callee ms) (hi : i < hs.size) (he : (scanOf ir hs[i]!).1 = .call t r)
    (hj : j < hs.size) (ht : hs[j]!.startPc.toNat = t) (hc : callee t = true) (hu : u ≤ hs[i]!.blockMaxCu.toNat) :
    behind hs ms i = 0 ∧ ms[j]!.phi = 0 ∧ (∀ k, k < hs.size → hs[k]!.startPc.toNat = r → ms[k]!.phi = 0) ∧
      Way hs ms i rs j (siteOf hs ms r :: rs) u := by
  have B := M.block i hi
  have C := M.block j hj
  have hE := B.end_ok
  dsimp only at hE
  rw [he] at hE
  obtain ⟨h1, h2, h3, -⟩ := hE
  have E := h3 j hj ht
  refine ⟨h2, C.entry_phi (.inl (by rw [ht]; exact hc)), fun k hk hr => (E.1 k hk hr).1, ?_⟩
  exact .call h1 ((C.callee_test (by rw [ht]; exact hc)).imp id fun h => h.1) (EdgeOk.site A E) hu

/-- **Over a direct callee** whose work the block does itself. -/
theorem over_way {j t r : Nat} (M : MeterOk ir hs callee ms) (hi : i < hs.size) (he : (scanOf ir hs[i]!).1 = .call t r) (hj : j < hs.size)
    (hr : hs[j]!.startPc.toNat = r) (ht : ∃ k, k < hs.size ∧ hs[k]!.startPc.toNat = t) (hu : u ≤ hs[i]!.blockMaxCu.toNat + 2 ^ 19) :
    ms[j]!.phi = 0 ∧ Way hs ms i rs j rs u := by
  have hE := (M.block i hi).end_ok
  dsimp only at hE
  rw [he] at hE
  obtain ⟨h1, -, h3, -⟩ := hE
  obtain ⟨k, hk, hkt⟩ := ht
  obtain ⟨p1, p2⟩ := (h3 k hk hkt).1 j hj hr
  refine ⟨p1, .over (p2.imp id fun h => ?_) (p2.imp id fun h => h.2.2) h1 hu⟩
  exact Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) _) h.1

/-- **Into the target of an indirect call**, any block. -/
theorem far_way {j r : Nat} {rs' : List At} (M : MeterOk ir hs callee ms) (hi : i < hs.size) (he : (scanOf ir hs[i]!).1 = .callx r) :
    behind hs ms i = 0 ∧ (∀ k, k < hs.size → hs[k]!.startPc.toNat = r → ms[k]!.phi = 0) ∧ Way hs ms i rs j rs' u := by
  have hE := (M.block i hi).end_ok
  dsimp only at hE
  rw [he] at hE
  exact ⟨hE.2.2.1, fun k hk hr => (hE.2.2.2.1 k hk hr).1, .far hE.2.1⟩

/-- **Back to a caller**, whatever pushed the frame. -/
theorem back_way {j : Nat} {rs' : List At} (A : Apart hs) (M : MeterOk ir hs callee ms) (hi : i < hs.size) (he : (scanOf ir hs[i]!).1 = .exit)
    (hj : j < hs.size) (hu : u ≤ hs[i]!.blockMaxCu.toNat) :
    behind hs ms i = 0 ∧ Way hs ms i (siteOf hs ms hs[j]!.startPc.toNat :: rs') j rs' u := by
  have hE := (M.block i hi).end_ok
  dsimp only at hE
  rw [he] at hE
  exact ⟨hE.1, .back (by rw [siteOf_eq A hj]) hu⟩

/-- **Behind a system call** the meter is exact, and what follows wants it so. -/
theorem host_way {j r : Nat} (M : MeterOk ir hs callee ms) (hi : i < hs.size) (he : (scanOf ir hs[i]!).1 = .host r) (hj : j < hs.size)
    (hr : hs[j]!.startPc.toNat = r) : behind hs ms i = 0 ∧ ms[j]!.phi = 0 := by
  have hE := (M.block i hi).end_ok
  dsimp only at hE
  rw [he] at hE
  exact ⟨hE.1, (hE.2.1 j hj hr).1⟩

end

#trjitt_verify_axioms call_way
#trjitt_verify_axioms over_way
#trjitt_verify_axioms far_way
#trjitt_verify_axioms back_way

end Trjitt.Backend.X64MeterCheck
