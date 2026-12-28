import Trjitt.Backend.X64MemWholeCmp
import Trjitt.Backend.BackwardBuf
import Trjitt.DiscreteExtRegions
import Trjitt.Ir.ByteFrame

/-!
# Slices as the system calls see them

A slice the lookup found is the slice `resolveReadSlice` reads and `locateWrite` writes
(`read_slice`, `write_slice`), and new bytes in it are the guest memory `setSlice` gives
(`mapped_setSlice`).
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64StoreFaultGuest Trjitt.Backend.X64MemFill
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls
open Trjitt.DiscreteExtRegions Trjitt.Tactics.ZellicX86Sim

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {s : State} {va len : UInt64} {n : Nat} {p : Addr} {wr : Bool}

/-! ## Regions apart -/

theorem flat_disj (hm : GuestMapped ver prof.feat env HL m s) {r r' : MemRegionId} (h : r ≠ r') :
    MemRegion.disjoint (getRegion m r) (getRegion m r') := by
  have v2 : (getRegion m .stack).vaddr.toNat = 2 * 2 ^ 32 := by rw [hm.flat_vaddr .stack (by decide)]; rfl
  have v3 : (getRegion m .heap).vaddr.toNat = 3 * 2 ^ 32 := by rw [hm.flat_vaddr .heap (by decide)]; rfl
  have v4 : (getRegion m .input).vaddr.toNat = 4 * 2 ^ 32 := by rw [hm.flat_vaddr .input (by decide)]; rfl
  have z2 := hm.flat_size .stack (by decide)
  have z3 := hm.flat_size .heap (by decide)
  have lo : (getRegion m .rodata).vaddr.toNat + (getRegion m .rodata).data.size ≤ 2 * 2 ^ 32 := hm.rodata_low
  unfold MemRegion.disjoint
  cases r <;> cases r' <;> first | exact absurd rfl h | omega

theorem ext_disj (hm : GuestMapped ver prof.feat env HL m s) : ExtRegionsPairwiseDisjoint m.extRegions := by
  intro i j hi hj hne
  have key : ∀ i j (hi : i < m.extRegions.size) (hj : j < m.extRegions.size), i < j → MemRegion.disjoint m.extRegions[i] m.extRegions[j] := fun i j hi hj h => by
    have := hm.ext_sorted i j h hj
    rw [getElem!_pos m.extRegions i (by omega), getElem!_pos m.extRegions j hj] at this
    exact .inl this
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j hi hj h
  · exact (key j i hj hi h).symm

theorem offset_hit {r : MemRegion} (h1 : r.vaddr.toNat ≤ va.toNat) (h2 : va.toNat - r.vaddr.toNat + len.toNat ≤ r.data.size) :
    r.offsetOf va len = some (va.toNat - r.vaddr.toNat) := by
  have hge : va ≥ r.vaddr := UInt64.le_iff_toNat_le.mpr h1
  have hs := UInt64.toNat_sub_of_le va r.vaddr hge
  unfold MemRegion.offsetOf
  simp only [hge, ↓reduceIte, hs, h2]

theorem slice_flat (hg : cfg.enableStackFrameGaps = false) (r : MemRegion) : r.sliceOffset cfg va len = r.offsetOf va len := by
  unfold MemRegion.sliceOffset; simp [hg]

/-! ## Reading -/

theorem read_slice (hm : GuestMapped ver prof.feat env HL m s) (hg : cfg.enableStackFrameGaps = false) (w : WinPtr HL m va.toNat n wr p)
    (hn : 0 < n) (hl : len.toNat = n) :
    ∃ buf off, resolveReadSlice cfg m va len = some (buf, off) ∧ off + n ≤ buf.size ∧
      ∀ i, i < n → s.proc.mm.mem.readByte (Addr.add p i) = (buf.get! (off + i)).toBitVec := by
  have h0 : (len == 0) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; simp at hl; omega
  have hp : 0 < len.toNat := by omega
  unfold resolveReadSlice
  rw [h0, slice_flat hg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  haveI := hm.policy_ok.toReadableTable
  obtain ⟨o, hv, hne, lo, hi, -, he⟩ := w.region hm.ext_ok
  cases o with
  | table => exact absurd rfl hne
  | flat rid =>
    simp only [regionOf, HostLayout.base] at lo hi he
    have H := offset_hit (len := len) lo (by omega)
    have miss : ∀ r', rid ≠ r' → (getRegion m r').offsetOf va len = none := fun r' h =>
      memRegion_offsetOf_none_of_disjoint (flat_disj hm h) hp H
    have done : ∀ i, i < n → s.proc.mm.mem.readByte (Addr.add p i) = ((getRegion m rid).data.get! (va.toNat - (getRegion m rid).vaddr.toNat + i)).toBitVec := by
      intro i hi'
      rw [he, addr_add_add]
      exact hm.flat_sync rid _ (by omega)
    refine ⟨(getRegion m rid).data, _, ?_, hi, done⟩
    cases rid with
    | stack => rw [show m.stack.offsetOf va len = _ from H]; rfl
    | input => rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from H]; rfl
    | heap => rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from miss .input (by decide), show m.heap.offsetOf va len = _ from H]; rfl
    | rodata => rw [show m.stack.offsetOf va len = _ from miss .stack (by decide), show m.input.offsetOf va len = _ from miss .input (by decide), show m.heap.offsetOf va len = _ from miss .heap (by decide), show m.rodata.offsetOf va len = _ from H]; rfl
  | ext i =>
    have hi' : i < m.extRegions.size := hv
    simp only [regionOf, HostLayout.base] at lo hi he
    have H := offset_hit (r := m.extRegions[i]!) (len := len) (va := va) (by omega) (by omega)
    have miss : ∀ r', (getRegion m r').offsetOf va len = none := fun r' =>
      memRegion_offsetOf_none_of_disjoint (hm.ext_flat_disj i hi' r') hp H
    have F := findExtRegionIdx_unique_of_disjoint (ext_disj hm) hp hi' (by rw [← getElem!_pos m.extRegions i hi']; exact H)
    refine ⟨(m.extRegions[i]!).data, va.toNat - (m.extRegions[i]!).vaddr.toNat, ?_, by omega, fun j hj => ?_⟩
    · rw [show m.stack.offsetOf va len = _ from miss .stack, show m.input.offsetOf va len = _ from miss .input,
        show m.heap.offsetOf va len = _ from miss .heap, show m.rodata.offsetOf va len = _ from miss .rodata, F]
    · rw [he, addr_add_add]
      exact hm.ext_sync i hi' _ (by omega)

/-! ## Writing -/

/-- The owner of the bytes a write destination names. -/
def ownerOf : SliceDst → Owner
  | .stack => .flat .stack
  | .input => .flat .input
  | .heap => .flat .heap
  | .ext i => .ext i

theorem write_slice (hm : GuestMapped ver prof.feat env HL m s) (hg : cfg.enableStackFrameGaps = false) (w : WinPtr HL m va.toNat n true p)
    (hn : 0 < n) (hl : len.toNat = n) :
    ∃ d off, locateWrite cfg m va len = some (d, off) ∧ (d.region m).writable = true ∧ off + n ≤ (d.region m).data.size ∧
      (ownerOf d).Valid m ∧ p = Addr.add (span HL m (ownerOf d)).base off ∧ off + n ≤ (span HL m (ownerOf d)).len := by
  have hp : 0 < len.toNat := by omega
  unfold locateWrite
  rw [slice_flat hg]
  haveI := hm.policy_ok.toReadableTable
  obtain ⟨o, hv, hne, lo, hi, hwr, he⟩ := w.region hm.ext_ok
  cases o with
  | table => exact absurd rfl hne
  | flat rid =>
    simp only [regionOf, HostLayout.base] at lo hi he hwr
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
    simp only [regionOf, HostLayout.base] at lo hi he hwr
    have H := offset_hit (r := m.extRegions[i]!) (len := len) (va := va) (by omega) (by omega)
    have miss : ∀ r', (getRegion m r').offsetOf va len = none := fun r' =>
      memRegion_offsetOf_none_of_disjoint (hm.ext_flat_disj i hi' r') hp H
    have F := findExtRegionIdx_unique_of_disjoint (ext_disj hm) hp hi' (by rw [← getElem!_pos m.extRegions i hi']; exact H)
    refine ⟨.ext i, va.toNat - (m.extRegions[i]!).vaddr.toNat, ?_, hwr trivial, hi, hi', he, hi⟩
    rw [show m.stack.offsetOf va len = _ from miss .stack, show m.input.offsetOf va len = _ from miss .input,
      show m.heap.offsetOf va len = _ from miss .heap, show m.rodata.offsetOf va len = _ from miss .rodata, F]
    rfl

/-- Host memory with new bytes in a writable slice holds the guest memory with the same new bytes. -/
theorem mapped_setSlice (hm : GuestMapped ver prof.feat env HL m s) (henv : EnvOk prof.feat env s) {d : SliceDst} {off : Nat}
    (hv : (ownerOf d).Valid m) (hf : off + n ≤ (span HL m (ownerOf d)).len) {data : ByteArray} {V : Nat → Byte}
    (hsz : data.size = (d.region m).data.size)
    (hin : ∀ i, i < n → (data.get! (off + i)).toBitVec = V i)
    (hout : ∀ j, j < data.size → (j < off ∨ off + n ≤ j) → data.get! j = (d.region m).data.get! j)
    {s' : State} (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hfr : MemFrame (InBuf (Addr.add (span HL m (ownerOf d)).base off) n) s.proc.mm.mem s'.proc.mm.mem)
    (hV : ∀ i, i < n → s'.proc.mm.mem.readByte (Addr.add (Addr.add (span HL m (ownerOf d)).base off) i) = V i) :
    GuestMapped ver prof.feat env HL (m.setSlice d data) s' := by
  have hcan := hm.owned_canon _ (owns_of_valid hv)
  -- the same bytes written at once
  let bs : List Byte := (List.range n).map V
  have hbl : bs.length = n := by simp [bs]
  have hbs : ∀ i (h : i < bs.length), bs[i] = V i := fun i h => by simp [bs]
  let sW := s.withMem (writeBytes s.proc.mm.mem (Addr.add (span HL m (ownerOf d)).base off) bs)
  have hw : WroteIn s sW (span HL m (ownerOf d)) off bs := ⟨rfl, rfl, by rw [hbl]; exact hf⟩
  have hmapd : ∀ j, j < n → (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add (span HL m (ownerOf d)).base off) j))).isSome = true := fun j hj => by
    rw [addr_add_add]
    exact x86_mapped_of_check_none ((hm.owned_read _ (owns_of_valid hv)) (off + j) (by omega)).2
  have hnw : (Addr.add (span HL m (ownerOf d)).base off).toNat + n ≤ 2 ^ 47 := by
    rw [span_add_toNat hcan (by omega)]
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    omega
  have rin : ∀ i, i < n → sW.proc.mm.mem.readByte (Addr.add (Addr.add (span HL m (ownerOf d)).base off) i) = V i := fun i hi => by
    show (writeBytes _ _ _).readByte _ = _
    rw [x86_readByte_writeBytes_hit _ _ bs i (by omega) henv.noalias (by rw [hbl]; omega) (hmapd i hi)]
    exact hbs i (by omega)
  have rout : ∀ x, ¬ InBuf (Addr.add (span HL m (ownerOf d)).base off) n x → sW.proc.mm.mem.readByte x = s.proc.mm.mem.readByte x := fun x hx => by
    refine x86_readByte_writeBytes_other _ _ _ bs henv.noalias fun i hi heq => hx ⟨i, by omega, heq⟩
  -- a region with its new bytes, seen from the host
  have sync : ∀ {len : Nat}, len ≤ data.size → len ≤ (span HL m (ownerOf d)).len →
      (∀ k, k < len → s.proc.mm.mem.readByte (Addr.add (span HL m (ownerOf d)).base k) = ((d.region m).data.get! k).toBitVec) →
      ∀ k, k < len → sW.proc.mm.mem.readByte (Addr.add (span HL m (ownerOf d)).base k) = (data.get! k).toBitVec := by
    intro len h1 h2 h3 k hk
    by_cases hin' : off ≤ k ∧ k < off + n
    · have e : Addr.add (span HL m (ownerOf d)).base k = Addr.add (Addr.add (span HL m (ownerOf d)).base off) (k - off) := by
        rw [addr_add_add]; congr 1; omega
      rw [e, rin _ (by omega), ← hin _ (by omega)]
      congr 2; omega
    · rw [rout, h3 k hk, hout k (by omega) (by omega)]
      rintro ⟨j, hj, he⟩
      rw [addr_add_add] at he
      have := congrArg BitVec.toNat he
      rw [span_add_toNat hcan (by omega), span_add_toNat hcan (by omega)] at this
      omega
  have G : GuestMapped ver prof.feat env HL (m.setSlice d data) sW := by
    cases d with
    | ext i =>
      have hi : i < m.extRegions.size := hv
      have hsz' : data.size = (m.extRegions[i]!).data.size := hsz
      refine guestMapped_of_write hm henv hv (by intro h; cases h) hw (fun rid => by cases rid <;> exact ⟨rfl, rfl, rfl⟩)
        (by show (m.extRegions.set! i _).size = _; simp [Array.set!_eq_setIfInBounds]) (fun j hj => ?_) (fun rid _ => by cases rid <;> rfl)
        (fun j hj h => ?_) (fun rid h => by cases h) (fun j hj h => ?_)
      · show ((m.extRegions.set! i _)[j]!).vaddr = _ ∧ ((m.extRegions.set! i _)[j]!).data.size = _ ∧ ((m.extRegions.set! i _)[j]!).writable = _
        by_cases h : j = i
        · subst h; rw [getElem!_set!_self _ _ _ hj]; exact ⟨rfl, hsz', rfl⟩
        · rw [getElem!_set!_ne _ _ _ _ h]; exact ⟨rfl, rfl, rfl⟩
      · have hne : j ≠ i := fun he => h (by rw [he]; rfl)
        show ((m.extRegions.set! i _)[j]!).data = _
        rw [getElem!_set!_ne _ _ _ _ hne]
      · have he : j = i := by injection h
        subst he
        show X86RegionBytesSynced _ ((m.extRegions.set! j _)[j]!) _
        rw [getElem!_set!_self _ _ _ hj]
        exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz') (fun k hk => hm.ext_sync j hj k (Nat.lt_of_lt_of_eq hk hsz')) k hk
    | stack =>
      refine guestMapped_of_write hm henv hv (by intro h; cases h) hw (fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩)
        rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun rid h => by cases rid <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun rid h => ?_) (fun _ _ h => by cases h)
      injection h with h; subst h
      exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz) (fun k hk => hm.flat_sync .stack k (by have := hsz; exact Nat.lt_of_lt_of_eq hk this)) k hk
    | input =>
      refine guestMapped_of_write hm henv hv (by intro h; cases h) hw (fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩)
        rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun rid h => by cases rid <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun rid h => ?_) (fun _ _ h => by cases h)
      injection h with h; subst h
      exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz) (fun k hk => hm.flat_sync .input k (by have := hsz; exact Nat.lt_of_lt_of_eq hk this)) k hk
    | heap =>
      refine guestMapped_of_write hm henv hv (by intro h; cases h) hw (fun rid => by cases rid <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz, rfl⟩)
        rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun rid h => by cases rid <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun rid h => ?_) (fun _ _ h => by cases h)
      injection h with h; subst h
      exact fun k hk => sync (Nat.le_refl _) (Nat.le_of_eq hsz) (fun k hk => hm.flat_sync .heap k (by have := hsz; exact Nat.lt_of_lt_of_eq hk this)) k hk
  refine G.frame (hw.envOk henv) hpk (fun feat pk acc x => (hfr.check feat pk acc x).trans (hw.check henv.noalias feat pk acc x).symm) fun x _ => ?_
  by_cases hx : InBuf (Addr.add (span HL m (ownerOf d)).base off) n x
  · obtain ⟨i, hi, rfl⟩ := hx
    exact (hV i hi).trans (rin i hi).symm
  · exact (hfr.read x hx).trans (rout x hx).symm

theorem setSlice_ext_eq {m : GuestMem} {d : SliceDst} {data : ByteArray}
    (hsz : data.size = (d.region m).data.size) :
    (m.setSlice d data).extRegions.size = m.extRegions.size ∧
    ∀ i, i < m.extRegions.size → ((m.setSlice d data).extRegions[i]!).data.size = (m.extRegions[i]!).data.size := by
  cases d with
  | stack | input | heap => exact ⟨rfl, fun _ _ => rfl⟩
  | ext i =>
    refine ⟨by show (m.extRegions.set! i _).size = _; simp [Array.set!_eq_setIfInBounds], fun j hj => ?_⟩
    show ((m.extRegions.set! i _)[j]!).data.size = _
    by_cases h : j = i
    · subst h; rw [getElem!_set!_self _ _ _ hj]; exact hsz
    · rw [getElem!_set!_ne _ _ _ _ h]

end

#trjitt_verify_axioms read_slice
#trjitt_verify_axioms write_slice
#trjitt_verify_axioms mapped_setSlice

end Trjitt.Backend.X64MemRoutine
