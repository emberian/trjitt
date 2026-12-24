import Trjitt.Backend.Arm64StoreLookup
import Trjitt.Backend.Arm64StoreGuest
import Trjitt.Backend.GuestStore

/-!
# Guest stores and the ARM64 store lookup

`store_found` relates the result of the store search to the guest's store: a hit is the store the
guest performs, at its host address, and a refusal is a store the guest refuses.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.GuestStore
open Trjitt.Backend.X64HostOracle (HostLayout GuestExtStoreOk flatPtrOff regionOf)
open Trjitt.Backend.X64StoreFaultGuest (Within)

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}

/-- The store view of a flat region: its real length if writable, else 0. -/
def viewOf (L : HostLayout) (m : GuestMem) (rid : MemRegionId) : Entry :=
  ⟨(getRegion m rid).vaddr.toBitVec,
    BitVec.ofNat 64 (if (getRegion m rid).writable then (getRegion m rid).data.size else 0), L.flatPtr rid⟩

theorem inView_iff (hm : GuestMapped ver env L m s) {rid : MemRegionId} (hr : rid ≠ .rodata)
    {v : UInt64} {n : BitVec 64} (hn : 1 ≤ n.toNat) :
    InRegion (viewOf L m rid).vm (viewOf L m rid).len v.toBitVec n ↔
      (getRegion m rid).writable = true ∧ Within (getRegion m rid) v n.toNat := by
  have hs := hm.flat_size rid hr
  have e1 : (getRegion m rid).vaddr.toBitVec.toNat = (getRegion m rid).vaddr.toNat := rfl
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  rw [inRegion_nat]
  unfold viewOf Within
  cases hw : (getRegion m rid).writable
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false, BitVec.toNat_ofNat, e1, e2]
    omega
  · have hmod : (getRegion m rid).data.size % 2 ^ 64 = (getRegion m rid).data.size :=
      Nat.mod_eq_of_lt (by omega)
    simp only [↓reduceIte, true_and, BitVec.toNat_ofNat, e1, e2, hmod]

/-- The guest region a hit writes, and what the guest's memory becomes. -/
inductive WritesTo (L : HostLayout) (m : GuestMem) (v : UInt64) (w : MemWidth) (h : BitVec 64) : Prop
  | flat (rid : MemRegionId) (hr : rid ≠ .rodata) (hw : (getRegion m rid).writable = true)
      (hin : Within (getRegion m rid) v w.bytes.toNat)
      (hh : h = L.flatPtr rid + BitVec.ofNat 64 (v.toNat - (getRegion m rid).vaddr.toNat))
      (hs : ∀ (cfg : AgaveConfig) (x : UInt64), cfg.enableStackFrameGaps = false →
        m.storeWithCfg cfg w v x =
          some (writeRegionBytes m rid (v.toNat - (getRegion m rid).vaddr.toNat) w x))
  | ext (i : Nat) (hi : i < m.extRegions.size) (hw : (m.extRegions[i]!).writable = true)
      (hin : Within (m.extRegions[i]!) v w.bytes.toNat)
      (hh : h = L.acct i + BitVec.ofNat 64 (v.toNat - (m.extRegions[i]!).vaddr.toNat))
      (hs : ∀ (cfg : AgaveConfig) (x : UInt64), cfg.enableStackFrameGaps = false →
        m.storeWithCfg cfg w v x =
          some (writeExtRegionBytes m i (v.toNat - (m.extRegions[i]!).vaddr.toNat) w x))

/-- A store through an entry that takes stores directly and holds the bytes writes the region the entry shows. -/
theorem WritesTo.entry (hm : GuestMapped ver env L m s) {k : Nat} (hk : k < L.count) (hfl : (L.ext k).flags &&& 3 = 1) {v : UInt64} {w : MemWidth}
    (hle : (L.ext k).vmAddr.toNat ≤ v.toNat) (hb : v.toNat - (L.ext k).vmAddr.toNat + w.bytes.toNat ≤ (L.ext k).len.toNat) :
    WritesTo L m v w ((L.ext k).hostPtr + (v.toBitVec - (L.ext k).vmAddr)) := by
  have hg := GuestMapped.regions hm
  have p := hm.ext_ok.piece k hk
  have hh := hm.ext_ok.home k hk
  have h1 := p.lo
  have h2 := p.hi
  have hw := p.writable_iff.mpr (.inl hfl)
  have hin : Within (regionOf m (L.home k)) v w.bytes.toNat := ⟨by omega, by omega⟩
  have e : (L.ext k).hostPtr + (v.toBitVec - (L.ext k).vmAddr) = L.base (L.home k) + BitVec.ofNat 64 (v.toNat - (regionOf m (L.home k)).vaddr.toNat) := by
    refine Eq.trans ?_ (p.at_ hle)
    refine congrArg ((L.ext k).hostPtr + ·) (BitVec.eq_of_toNat_eq ?_)
    have h3 := v.toBitVec.isLt
    have e2 : v.toBitVec.toNat = v.toNat := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2]
    omega
  rw [e]
  cases ho : L.home k with
  | table => exact absurd ho hh.2.1
  | flat rid =>
    rw [ho] at hw hin hh
    have hr : rid ≠ .rodata := fun x => hh.2.2 (by rw [x])
    exact .flat rid hr hw hin rfl (fun cfg x hc => by rw [store_flat hg hc hr x hin]; exact ite_eq_left hw)
  | ext i =>
    rw [ho] at hw hin hh
    exact .ext i hh.1 hw hin rfl (fun cfg x hc => by rw [store_ext hg hc hh.1 x hin]; exact ite_eq_left hw)

/-- **The store search decides the guest's store.** -/
theorem store_found (hm : GuestMapped ver env L m s) (w : MemWidth) (v : UInt64) :
    match storeAll [viewOf L m .stack, viewOf L m .input, viewOf L m .heap]
        (rawTable L L.count) v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) with
    | .hit h => WritesTo L m v w h
    | .refuse => ∀ (cfg : AgaveConfig) (x : UInt64), cfg.enableStackFrameGaps = false →
        m.storeWithCfg cfg w v x = none
    | .cow => True := by
  have hg := GuestMapped.regions hm
  have hn : (BitVec.ofNat 64 w.bytes.toNat).toNat = w.bytes.toNat := width_toNat w
  have hpos : 1 ≤ (BitVec.ofNat 64 w.bytes.toNat).toNat := by rw [hn]; exact (memWidth_bytes_pos w).1
  -- a hit in a flat view
  have flat : ∀ rid, rid ≠ .rodata →
      InRegion (viewOf L m rid).vm (viewOf L m rid).len v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) →
      WritesTo L m v w ((viewOf L m rid).host + (v.toBitVec - (viewOf L m rid).vm)) := by
    intro rid hr hin
    obtain ⟨hw, hwi⟩ := (inView_iff hm hr hpos).mp hin
    rw [hn] at hwi
    refine .flat rid hr hw hwi ?_ (fun cfg x hc => by rw [store_flat hg hc hr x hwi, ite_eq_left hw])
    refine congrArg (L.flatPtr rid + ·) (BitVec.eq_of_toNat_eq ?_)
    show (v.toBitVec - (getRegion m rid).vaddr.toBitVec).toNat = _
    have h1 := hwi.1
    have h2 := v.toBitVec.isLt
    have e1 : (getRegion m rid).vaddr.toBitVec.toNat = (getRegion m rid).vaddr.toNat := rfl
    have e2 : v.toBitVec.toNat = v.toNat := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e1, e2]
    omega
  unfold storeAll serve
  by_cases s1 : InRegion (viewOf L m .stack).vm (viewOf L m .stack).len v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)
  · simp only [List.find?_cons, s1, decide_true]; exact flat .stack (by decide) s1
  by_cases s2 : InRegion (viewOf L m .input).vm (viewOf L m .input).len v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)
  · simp only [List.find?_cons, s1, s2, decide_true, decide_false]; exact flat .input (by decide) s2
  by_cases s3 : InRegion (viewOf L m .heap).vm (viewOf L m .heap).len v.toBitVec (BitVec.ofNat 64 w.bytes.toNat)
  · simp only [List.find?_cons, s1, s2, s3, decide_true, decide_false]; exact flat .heap (by decide) s3
  simp only [List.find?_cons, List.find?_nil, s1, s2, s3, decide_false]
  cases hf : storeFind v.toBitVec (BitVec.ofNat 64 w.bytes.toNat) (rawTable L L.count) with
  | cow => trivial
  | hit h =>
    obtain ⟨k, hk, hfl, hle, hlen, rfl⟩ := find_hit hf
    rw [hn] at hlen
    exact .entry hm hk hfl hle hlen
  | refuse =>
    intro cfg x hc
    have hno := find_refuse hm hpos (by rw [hn]; exact X64StoreFaultGuest.memWidth_bytes_le w) hf
    rw [hn] at hno
    have hsome := store_isSome_iff hg hc w v x
    cases hst : m.storeWithCfg cfg w v x with
    | none => rfl
    | some m' =>
      rw [hst] at hsome
      rcases hsome.mp rfl with ⟨rid, hr, hw, hin⟩ | hext
      · have hv := (inView_iff hm hr hpos).mpr ⟨hw, by rw [hn]; exact hin⟩
        cases rid with
        | rodata => exact absurd rfl hr
        | stack => exact absurd hv s1
        | input => exact absurd hv s2
        | heap => exact absurd hv s3
      · exact absurd hext hno

#trjitt_verify_axioms store_found

end Trjitt.Backend.Arm64SlowMem
