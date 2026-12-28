-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.MemSyscalls
import Trjitt.Backend.Arm64MemBytes
import Trjitt.Backend.Arm64GuestWrite
import Trjitt.Backend.Arm64WinCheck
import Trjitt.DiscreteExtRegions

/-!
# Slices as the system calls see them, on ARM64

A slice the lookup found is the slice `resolveReadSlice` reads and `locateWrite` writes (`read_slice`, `write_slice`), and new
bytes in it are the guest memory `setSlice` gives (`mapped_setSlice`).
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec Trjitt.Sbpf Trjitt.Ir
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.X64HostOracle (HostLayout Owner Apart span guestDisjoint)
open Trjitt.Backend.X64StoreFaultGuest (getElem!_set!_self getElem!_set!_ne)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls Trjitt.DiscreteExtRegions Trjitt.Backend.MemSyscalls

section
variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : ArmState} {va len : UInt64} {n : Nat} {p : BitVec 64} {wr : Bool}

theorem add_add (a : BitVec 64) (i j : Nat) : ZellicX86.Addr.add a i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  show a + BitVec.ofNat 64 i + _ = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## Regions apart -/

theorem flat_disj (hm : GuestMapped ver env L m s) {r r' : MemRegionId} (h : r ≠ r') :
    MemRegion.disjoint (getRegion m r) (getRegion m r') := by
  have v2 : (getRegion m .stack).vaddr.toNat = 2 * 2 ^ 32 := by rw [hm.flat_vaddr .stack (by decide)]; rfl
  have v3 : (getRegion m .heap).vaddr.toNat = 3 * 2 ^ 32 := by rw [hm.flat_vaddr .heap (by decide)]; rfl
  have v4 : (getRegion m .input).vaddr.toNat = 4 * 2 ^ 32 := by rw [hm.flat_vaddr .input (by decide)]; rfl
  have z2 := hm.flat_size .stack (by decide)
  have z3 := hm.flat_size .heap (by decide)
  have lo : (getRegion m .rodata).vaddr.toNat + (getRegion m .rodata).data.size ≤ 2 * 2 ^ 32 := hm.rodata_low
  unfold MemRegion.disjoint
  cases r <;> cases r' <;> first | exact absurd rfl h | omega

theorem ext_disj (hm : GuestMapped ver env L m s) : ExtRegionsPairwiseDisjoint m.extRegions := by
  intro i j hi hj hne
  have key : ∀ i j (hi : i < m.extRegions.size) (hj : j < m.extRegions.size), i < j → MemRegion.disjoint m.extRegions[i] m.extRegions[j] := fun i j hi hj h => by
    have := hm.ext_sorted i j h hj
    rw [getElem!_pos m.extRegions i (by omega), getElem!_pos m.extRegions j hj] at this
    exact .inl this
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j hi hj h
  · exact (key j i hj hi h).symm

/-! ## Reading -/

theorem read_slice (hm : GuestMapped ver env L m s) (hg : cfg.enableStackFrameGaps = false) (w : WinPtr L m va.toNat n wr p)
    (hn : 0 < n) (hl : len.toNat = n) :
    ∃ buf off, resolveReadSlice cfg m va len = some (buf, off) ∧ off + n ≤ buf.size ∧
      ∀ i, i < n → s.mem (p + BitVec.ofNat 64 i) = (buf.get! (off + i)).toBitVec := by
  have h0 : (len == 0) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; simp at hl; omega
  have hp : 0 < len.toNat := by omega
  unfold resolveReadSlice
  rw [h0, slice_flat hg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  haveI := hm.policy_ok
  obtain ⟨o, hv, hne, lo, hi, -, he⟩ := w.region hm.ext_ok
  cases o with
  | table => exact absurd rfl hne
  | flat rid =>
    simp only [X64HostOracle.regionOf, HostLayout.base] at lo hi he
    have H := offset_hit (len := len) lo (by omega)
    have miss : ∀ r', rid ≠ r' → (getRegion m r').offsetOf va len = none := fun r' h =>
      memRegion_offsetOf_none_of_disjoint (flat_disj hm h) hp H
    have done : ∀ i, i < n → s.mem (p + BitVec.ofNat 64 i) = ((getRegion m rid).data.get! (va.toNat - (getRegion m rid).vaddr.toNat + i)).toBitVec := by
      intro i hi'
      rw [he, add_add]
      exact hm.flat_sync rid _ (by omega)
    refine ⟨(getRegion m rid).data, _, ?_, hi, done⟩
    cases rid with
    | stack => rw [show m.stack.offsetOf va len = _ from H]; rfl
    | input => rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from H]; rfl
    | heap => rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from miss .input (by decide), show m.heap.offsetOf va len = _ from H]; rfl
    | rodata => rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from miss .input (by decide), show m.heap.offsetOf va len = _ from miss .heap (by decide), show m.rodata.offsetOf va len = _ from H]; rfl
  | ext i =>
    have hi' : i < m.extRegions.size := hv
    simp only [X64HostOracle.regionOf, HostLayout.base] at lo hi he
    have H := offset_hit (r := m.extRegions[i]!) (len := len) (va := va) (by omega) (by omega)
    have miss : ∀ r', (getRegion m r').offsetOf va len = none := fun r' =>
      memRegion_offsetOf_none_of_disjoint (hm.ext_flat_disj i hi' r') hp H
    have F := findExtRegionIdx_unique_of_disjoint (ext_disj hm) hp hi' (by rw [← getElem!_pos m.extRegions i hi']; exact H)
    refine ⟨(m.extRegions[i]!).data, va.toNat - (m.extRegions[i]!).vaddr.toNat, ?_, by omega, fun j hj => ?_⟩
    · rw [show m.stack.offsetOf va len = _ from miss .stack, show m.input.offsetOf va len = _ from miss .input,
        show m.heap.offsetOf va len = _ from miss .heap, show m.rodata.offsetOf va len = _ from miss .rodata, F]
    · rw [he, add_add]
      exact hm.ext_sync i _ hi' (by omega)

/-! ## Writing -/

/-- The owner of the bytes a write destination names. -/
def ownerOf : SliceDst → Owner
  | .stack => .flat .stack
  | .input => .flat .input
  | .heap => .flat .heap
  | .ext i => .ext i

theorem write_slice (hm : GuestMapped ver env L m s) (hg : cfg.enableStackFrameGaps = false) (w : WinPtr L m va.toNat n true p)
    (hn : 0 < n) (hl : len.toNat = n) :
    ∃ d off, locateWrite cfg m va len = some (d, off) ∧ (d.region m).writable = true ∧ off + n ≤ (d.region m).data.size ∧
      (ownerOf d).Valid m ∧ p = (span L m (ownerOf d)).base + BitVec.ofNat 64 off ∧ off + n ≤ (span L m (ownerOf d)).len := by
  have hp : 0 < len.toNat := by omega
  unfold locateWrite
  rw [slice_flat hg]
  haveI := hm.policy_ok
  obtain ⟨o, hv, hne, lo, hi, hwr, he⟩ := w.region hm.ext_ok
  cases o with
  | table => exact absurd rfl hne
  | flat rid =>
    simp only [X64HostOracle.regionOf, HostLayout.base] at lo hi he hwr
    have H := offset_hit (len := len) lo (by omega)
    have miss : ∀ r', rid ≠ r' → (getRegion m r').offsetOf va len = none := fun r' h =>
      memRegion_offsetOf_none_of_disjoint (flat_disj hm h) hp H
    cases rid with
    | rodata => exact absurd ((hwr trivial).symm.trans hm.rodata_ro) (by decide)
    | stack =>
      refine ⟨.stack, _, ?_, hwr trivial, hi, trivial, he, hi⟩
      rw [show m.stack.offsetOf va len = _ from H]
    | input =>
      refine ⟨.input, _, ?_, hwr trivial, hi, trivial, he, hi⟩
      rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from H]
    | heap =>
      refine ⟨.heap, _, ?_, hwr trivial, hi, trivial, he, hi⟩
      rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from miss .input (by decide), show m.heap.offsetOf va len = _ from H]
  | ext i =>
    have hi' : i < m.extRegions.size := hv
    simp only [X64HostOracle.regionOf, HostLayout.base] at lo hi he hwr
    have H := offset_hit (r := m.extRegions[i]!) (len := len) (va := va) (by omega) (by omega)
    have miss : ∀ r', (getRegion m r').offsetOf va len = none := fun r' =>
      memRegion_offsetOf_none_of_disjoint (hm.ext_flat_disj i hi' r') hp H
    have F := findExtRegionIdx_unique_of_disjoint (ext_disj hm) hp hi' (by rw [← getElem!_pos m.extRegions i hi']; exact H)
    refine ⟨.ext i, va.toNat - (m.extRegions[i]!).vaddr.toNat, ?_, hwr trivial, hi, hi', he, hi⟩
    rw [show m.stack.offsetOf va len = _ from miss .stack, show m.input.offsetOf va len = _ from miss .input,
      show m.heap.offsetOf va len = _ from miss .heap, show m.rodata.offsetOf va len = _ from miss .rodata, F]
    rfl

/-- Host memory with new bytes in a writable slice holds the guest memory with the same new bytes. -/
theorem mapped_setSlice (hm : GuestMapped ver env L m s) (hwf : EnvWf env) {d : SliceDst} {off : Nat}
    (hv : (ownerOf d).Valid m) (hf : off + n ≤ (span L m (ownerOf d)).len) {data : ByteArray} {V : Nat → BitVec 8}
    (hsz : data.size = (d.region m).data.size)
    (hin : ∀ i, i < n → (data.get! (off + i)).toBitVec = V i)
    (hout : ∀ j, j < data.size → (j < off ∨ off + n ≤ j) → data.get! j = (d.region m).data.get! j)
    {t : ArmState} (hd : Done s.mem t.mem ((span L m (ownerOf d)).base + BitVec.ofNat 64 off) V 0 n) :
    GuestMapped ver env L (m.setSlice d data) t := by
  have hcan := hm.owned_canon _ (X64HostOracle.owns_of_valid hv)
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  have hD : ((span L m (ownerOf d)).base + BitVec.ofNat 64 off).toNat = (span L m (ownerOf d)).base.toNat + off := add_toNat (by omega)
  have out : ∀ x : BitVec 64, x.toNat < (span L m (ownerOf d)).base.toNat ∨ (span L m (ownerOf d)).base.toNat + (span L m (ownerOf d)).len ≤ x.toNat → t.mem x = s.mem x :=
    fun x hx => hd.other (by omega)
  -- a region with its new bytes, seen from the host
  have sync : ∀ {len : Nat}, len ≤ data.size → len ≤ (span L m (ownerOf d)).len →
      (∀ k, k < len → s.mem ((span L m (ownerOf d)).base + BitVec.ofNat 64 k) = ((d.region m).data.get! k).toBitVec) →
      ∀ k, k < len → t.mem ((span L m (ownerOf d)).base + BitVec.ofNat 64 k) = (data.get! k).toBitVec := by
    intro len h1 h2 h3 k hk
    have hk' : ((span L m (ownerOf d)).base + BitVec.ofNat 64 k).toNat = (span L m (ownerOf d)).base.toNat + k := add_toNat (by omega)
    by_cases hin' : off ≤ k ∧ k < off + n
    · have e : (span L m (ownerOf d)).base + BitVec.ofNat 64 k = (span L m (ownerOf d)).base + BitVec.ofNat 64 off + BitVec.ofNat 64 (k - off) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [e, hd.byte (by omega) (by omega), ← hin _ (by omega)]
      congr 2; omega
    · rw [hd.other (by omega), h3 k hk, hout k (by omega) (by omega)]
  cases d with
  | ext i =>
    have hi : i < m.extRegions.size := hv
    have hsz' : data.size = (m.extRegions[i]!).data.size := hsz
    refine mapped_of_write (o₀ := .ext i) hm hwf hi (by intro h; cases h) out (fun rid => by cases rid <;> exact ⟨rfl, rfl, rfl⟩)
      (by show (m.extRegions.set! i _).size = _; simp [Array.set!_eq_setIfInBounds]) (fun j hj => ?_) (fun rid _ => by cases rid <;> rfl)
      (fun j hj h => ?_) (fun rid h => by cases h) (fun j hj h => ?_)
    · show ((m.extRegions.set! i _)[j]!).vaddr = _ ∧ ((m.extRegions.set! i _)[j]!).data.size = _ ∧ ((m.extRegions.set! i _)[j]!).writable = _
      by_cases h : j = i
      · subst h; rw [getElem!_set!_self _ _ _ hj]; exact ⟨rfl, hsz', rfl⟩
      · rw [getElem!_set!_ne _ _ _ _ h]; exact ⟨rfl, rfl, rfl⟩
    · have hne : j ≠ i := fun he => h (by rw [he])
      show ((m.extRegions.set! i _)[j]!).data = _
      rw [getElem!_set!_ne _ _ _ _ hne]
    · have he : j = i := by injection h
      subst he
      show ∀ k, k < ((m.extRegions.set! j _)[j]!).data.size → _ = (((m.extRegions.set! j _)[j]!).data.get! k).toBitVec
      rw [getElem!_set!_self _ _ _ hj]
      exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz') (fun k hk => hm.ext_sync j k hj (Nat.lt_of_lt_of_eq hk hsz')) k hk
  | stack =>
    refine mapped_of_write (o₀ := .flat .stack) hm hwf trivial (by intro h; cases h) out (fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩)
      rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun rid h => by cases rid <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun rid h => ?_) (fun _ _ h => by cases h)
    injection h with h; subst h
    exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz) (fun k hk => hm.flat_sync .stack k (Nat.lt_of_lt_of_eq hk hsz)) k hk
  | input =>
    refine mapped_of_write (o₀ := .flat .input) hm hwf trivial (by intro h; cases h) out (fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩)
      rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun rid h => by cases rid <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun rid h => ?_) (fun _ _ h => by cases h)
    injection h with h; subst h
    exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz) (fun k hk => hm.flat_sync .input k (Nat.lt_of_lt_of_eq hk hsz)) k hk
  | heap =>
    refine mapped_of_write (o₀ := .flat .heap) hm hwf trivial (by intro h; cases h) out (fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩)
      rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun rid h => by cases rid <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun rid h => ?_) (fun _ _ h => by cases h)
    injection h with h; subst h
    exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz) (fun k hk => hm.flat_sync .heap k (Nat.lt_of_lt_of_eq hk hsz)) k hk

end

#trjitt_verify_axioms read_slice
#trjitt_verify_axioms write_slice
#trjitt_verify_axioms mapped_setSlice

end Trjitt.Backend.Arm64MemRoutine
