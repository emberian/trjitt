import Trjitt.Backend.Arm64StoreFound
import Trjitt.Backend.Arm64StoreSave

/-!
# Guest stores keep the ARM64 memory mapping

`mapped_store` performs the host store that `store_found` names and shows that the guest memory
after the guest's own store is mapped again, under the same layout.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout Owner Apart span guestDisjoint)
open Trjitt.Backend.X64StoreFaultGuest (owns_span getElem!_set!_self getElem!_set!_ne memWidth_bytes_le)

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m m' : GuestMem} {s t : ArmState}

/-- A byte written by a store of the low `n` bytes of `x`. -/
theorem mem_write_hit {n k : Nat} (a : BitVec 64) (x : UInt64) (s : ArmState) (hn : n ≤ 8)
    (ha : a.toNat + n ≤ 2 ^ 64) (hk : k < n) :
    (write_mem_bytes n a (BitVec.setWidth (n * 8) x.toBitVec) s).mem (a + BitVec.ofNat 64 k) =
      (u64ByteLE x k).toBitVec := by
  have hadd : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := add_toNat (by omega)
  have hnlt : ¬ a + BitVec.ofNat 64 k < a := by rw [BitVec.lt_def, hadd]; omega
  have hnge : ¬ (a + BitVec.ofNat 64 k).toNat ≥ a.toNat + n := by rw [hadd]; omega
  have hsub : (a + BitVec.ofNat 64 k - a).toNat = k := by rw [BitVec.toNat_sub, hadd]; omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.write_mem_bytes_eq_mem_write_bytes, Memory.getLsbD_write_bytes ha, ite_eq_right hnlt,
    ite_eq_right hnge, hsub, BitVec.getLsbD_extractLsByte, u64ByteLE_toBitVec x k (by omega),
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  have h1 : j ≤ 7 := by omega
  have h2 : k * 8 + j < n * 8 := by omega
  simp [hj, h1, h2]

/-- A write inside the span of one data owner keeps the mapping, for any guest memory with the same
    layout whose other owners kept their bytes and whose written owner is back in step. -/
theorem mapped_of_write {o₀ : Owner} (hm : GuestMapped ver env L m s) (hwf : EnvWf env)
    (hv : o₀.Valid m) (hne : o₀ ≠ .table)
    (hout : ∀ x : BitVec 64, x.toNat < (span L m o₀).base.toNat ∨
      (span L m o₀).base.toNat + (span L m o₀).len ≤ x.toNat → t.mem x = s.mem x)
    (hflatL : ∀ rid, (getRegion m' rid).vaddr = (getRegion m rid).vaddr ∧
      (getRegion m' rid).data.size = (getRegion m rid).data.size ∧
      (getRegion m' rid).writable = (getRegion m rid).writable)
    (hextSz : m'.extRegions.size = m.extRegions.size)
    (hextL : ∀ i, i < m.extRegions.size →
      (m'.extRegions[i]!).vaddr = (m.extRegions[i]!).vaddr ∧
      (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size ∧
      (m'.extRegions[i]!).writable = (m.extRegions[i]!).writable)
    (hflatD : ∀ rid, Owner.flat rid ≠ o₀ → (getRegion m' rid).data = (getRegion m rid).data)
    (hextD : ∀ i, i < m.extRegions.size → Owner.ext i ≠ o₀ →
      (m'.extRegions[i]!).data = (m.extRegions[i]!).data)
    (hflatS : ∀ rid, Owner.flat rid = o₀ → ∀ k, k < (getRegion m' rid).data.size →
      t.mem (L.flatPtr rid + BitVec.ofNat 64 k) = ((getRegion m' rid).data.get! k).toBitVec)
    (hextS : ∀ i, i < m.extRegions.size → Owner.ext i = o₀ →
      (∀ k, k < (L.ext i).len.toNat →
        t.mem ((L.ext i).hostPtr + BitVec.ofNat 64 k) = ((m'.extRegions[i]!).data.get! k).toBitVec) ∧
      (∀ k, (L.ext i).len.toNat ≤ k → k < (m'.extRegions[i]!).data.size →
        (m'.extRegions[i]!).data.get! k = 0)) :
    GuestMapped ver env L m' t := by
  have hap := hm.apart
  have hsep₀ := hm.owned_sep _ (owns_span hv)
  have hf : ∀ o, o + 8 ≤ 0x118 → env.field64 t o = env.field64 s o := by
    intro o ho
    refine read_congr (by decide) (fun k hk => hout _ ?_)
    have hd := hsep₀.1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]
    omega
  have hother : ∀ o, o.Valid m → o ≠ o₀ → ∀ k, k < (span L m o).len →
      t.mem ((span L m o).base + BitVec.ofNat 64 k) = s.mem ((span L m o).base + BitVec.ofNat 64 k) := by
    intro o ho hno k hk
    refine hout _ ?_
    have hc := hm.owned_canon _ (owns_span ho)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    have hd := hap o₀ o hv ho (Ne.symm hno)
    unfold HostSpan.disjoint at hd
    rw [add_toNat (by omega)]
    omega
  have hspan : ∀ o, span L m' o = span L m o := by
    intro o
    cases o with
    | flat rid => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [(hflatL rid).2.1]
    | table => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [hextSz]
    | ext i => rfl
  have hvalid : ∀ o : Owner, o.Valid m' ↔ o.Valid m := by
    intro o
    cases o with
    | flat rid => exact Iff.rfl
    | table => exact Iff.rfl
    | ext i => show i < m'.extRegions.size ↔ i < m.extRegions.size; rw [hextSz]
  have hOwns : ∀ sp, L.Owns m' sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [(hflatL rid).2.1]; exact .flat rid
    | table => rw [hextSz]; exact .table
    | ext i h => exact .ext i (by rw [← hextSz]; exact h)
  have hvv : m'.rodata.vaddr = m.rodata.vaddr := (hflatL .rodata).1
  have hss : m'.rodata.data.size = m.rodata.data.size := (hflatL .rodata).2.1
  refine
    { flat_vaddr := fun rid hr => (hflatL rid).1.trans (hm.flat_vaddr rid hr)
      flat_size := fun rid hr => by rw [(hflatL rid).2.1]; exact hm.flat_size rid hr
      rodata_vaddr := ?_
      rodata_ro := (hflatL .rodata).2.2.trans hm.rodata_ro
      rodata_nowrap := by rw [hvv, hss]; exact hm.rodata_nowrap
      rodata_low := by rw [hvv, hss]; exact hm.rodata_low
      rodata_size := Nat.le_trans (Nat.le_of_eq hss) hm.rodata_size
      flat_ptr := fun rid => (hf _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
      flat_len := fun rid => by
        rw [hf _ (by cases rid <;> decide), (hflatL rid).2.1]; exact hm.flat_len rid
      flat_wptr := fun rid hr => (hf _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
      flat_wlen := fun rid hr => by
        rw [hf _ (by cases rid <;> decide), (hflatL rid).2.1, (hflatL rid).2.2]
        exact hm.flat_wlen rid hr
      leave := fun e => hm.leave ((hf _ (by decide)).symm.trans e)
      flat_sync := ?_
      ext_count := by rw [hf _ (by decide), hextSz]; exact hm.ext_count
      ext_ptr := (hf _ (by decide)).trans hm.ext_ptr
      ext_ptr_ne := fun h => hm.ext_ptr_ne (by rw [← hextSz]; exact h)
      ext_at := ?_
      ext_rel := ?_
      ext_sorted := ?_
      ext_nowrap := ?_
      ext_flat_disj := ?_
      owned_canon := fun sp h => hm.owned_canon sp (hOwns sp h)
      owned_sep := fun sp h => hm.owned_sep sp (hOwns sp h)
      owned_code := fun sp h => hm.owned_code sp (hOwns sp h)
      owned_nonnull := fun sp h => hm.owned_nonnull sp (hOwns sp h)
      apart := ?_ }
  · have h0 := hm.rodata_vaddr
    split
    · rename_i hc; rw [hvv]; simpa [hc] using h0
    · rename_i hc; rw [hvv, hf _ (by decide)]; simpa [hc] using h0
  · intro rid
    by_cases h : Owner.flat rid = o₀
    · exact hflatS rid h
    · intro k hk
      have hk' : k < (getRegion m rid).data.size := by rw [← (hflatL rid).2.1]; exact hk
      rw [hflatD rid h]
      exact (hother (.flat rid) trivial h k hk').trans (hm.flat_sync rid k hk')
  · intro i hi
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    have tab : ∀ j n, j + n ≤ 32 →
        read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t =
          read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
      intro j n hj
      refine read_congr (by omega) (fun k hk => ?_)
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hother .table trivial (Ne.symm hne) _
        (show 32 * i + (j + k) < 32 * m.extRegions.size by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi'
    have h0 := tab 0 8 (by omega)
    simp only [BitVec.add_zero] at h0
    exact ⟨h0.trans h1, (tab 8 8 (by omega)).trans h2, (tab 16 8 (by omega)).trans h3,
      (tab 24 4 (by omega)).trans h4⟩
  · intro i hi
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    have hr := hm.ext_rel i hi'
    obtain ⟨hva, hsz, hwr⟩ := hextL i hi'
    refine
      { vaddr_eq := by rw [hva]; exact hr.vaddr_eq
        writable_iff := by rw [hwr]; exact hr.writable_iff
        len_le := by rw [hsz]; exact hr.len_le
        len_eq := fun h => by rw [hsz]; exact hr.len_eq h
        synced := ?_
        tail_zero := ?_ }
    · by_cases h : Owner.ext i = o₀
      · exact (hextS i hi' h).1
      · intro k hk
        rw [hextD i hi' h]
        exact (hother (.ext i) hi' h k hk).trans (hr.synced k hk)
    · by_cases h : Owner.ext i = o₀
      · exact (hextS i hi' h).2
      · intro k h1 h2
        rw [hextD i hi' h]
        exact hr.tail_zero k h1 (by rw [← hsz]; exact h2)
  · intro i j hij hj
    have hj' : j < m.extRegions.size := by rw [← hextSz]; exact hj
    rw [(hextL i (by omega)).1, (hextL i (by omega)).2.1, (hextL j hj').1]
    exact hm.ext_sorted i j hij hj'
  · intro i hi
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    rw [(hextL i hi').1, (hextL i hi').2.1]
    exact hm.ext_nowrap i hi'
  · intro i hi rid
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    have hd := hm.ext_flat_disj i hi' rid
    unfold guestDisjoint at hd ⊢
    rw [(hextL i hi').1, (hextL i hi').2.1, (hflatL rid).1, (hflatL rid).2.1]
    exact hd
  · intro o o' ho ho' hoo
    rw [hspan o, hspan o']
    exact hap o o' ((hvalid o).mp ho) ((hvalid o').mp ho') hoo

/-- The first `N` bytes of a buffer after a store into it, in step with the guest's bytes. -/
theorem synced_write {p : BitVec 64} {data : ByteArray} {N off : Nat} (w : MemWidth) (x : UInt64)
    (hfit : p.toNat + N ≤ 2 ^ 64) (hN : N ≤ data.size) (hb : off + w.bytes.toNat ≤ N)
    (hsync : ∀ i, i < N → s.mem (p + BitVec.ofNat 64 i) = (data.get! i).toBitVec)
    (hmem : t.mem = (write_mem_bytes w.bytes.toNat (p + BitVec.ofNat 64 off)
      (BitVec.setWidth (w.bytes.toNat * 8) x.toBitVec) s).mem) (i : Nat) (hi : i < N) :
    t.mem (p + BitVec.ofNat 64 i) = ((writeBytesLE data off w x).get! i).toBitVec := by
  have hw8 := memWidth_bytes_le w
  have hw1 := (memWidth_bytes_pos w).1
  have ho : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := add_toNat (by omega)
  have hx : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := add_toNat (by omega)
  rw [byteArray_get!_writeBytesLE data off w x (by omega) i, hmem]
  by_cases hin : off ≤ i ∧ i < off + w.bytes.toNat
  · rw [ite_eq_left hin, show p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 off + BitVec.ofNat 64 (i - off) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]
    exact mem_write_hit _ x s hw8 (by omega) (by omega)
  · rw [ite_eq_right hin, mem_write_other _ _ _ _ (by omega) (by omega)]
    exact hsync i hi

/-- What a completed guest store leaves: the new guest memory is mapped, and the host bytes
    written lie in one span the guest memory owns. -/
structure Stored (ver : Version) (env : HostEnv) (L : HostLayout) (m m' : GuestMem) (s t : ArmState) : Prop where
  mapped : GuestMapped ver env L m' t
  fixed  : L.Fixed m → L.Fixed m'
  layout : ExtMemLayoutEq m m'
  mem    : ∀ x : BitVec 64, (∀ sp, L.Owns m sp → x.toNat < sp.base.toNat ∨ sp.base.toNat + sp.len ≤ x.toNat) →
             t.mem x = s.mem x

/-- **The host store at the address the search found is the guest's store.** -/
theorem mapped_store (hm : GuestMapped ver env L m s) (hwf : EnvWf env) {v : UInt64} {w : MemWidth}
    {h : BitVec 64} (hs : WritesTo L m v w h) (x : UInt64) {cfg : AgaveConfig}
    (hg : cfg.enableStackFrameGaps = false)
    (hmem : t.mem = (write_mem_bytes w.bytes.toNat h (BitVec.setWidth (w.bytes.toNat * 8) x.toBitVec) s).mem) :
    ∃ m', m.storeWithCfg cfg w v x = some m' ∧ Stored ver env L m m' s t := by
  cases hs with
  | flat rid hr hw hin hh hst =>
    obtain ⟨h1, h2⟩ := hin
    have hc := hm.owned_canon _ (.flat rid)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    have hself : getRegion (writeRegionBytes m rid (v.toNat - (getRegion m rid).vaddr.toNat) w x) rid =
        { getRegion m rid with
            data := writeBytesLE (getRegion m rid).data (v.toNat - (getRegion m rid).vaddr.toNat) w x } := by
      cases rid <;> first | rfl | exact absurd rfl hr
    have hoth : ∀ rid', rid' ≠ rid → ∀ o, getRegion (writeRegionBytes m rid o w x) rid' = getRegion m rid' := by
      intro rid' hne o
      cases rid <;> cases rid' <;> first | rfl | exact absurd rfl hne
    have hexts : ∀ o, (writeRegionBytes m rid o w x).extRegions = m.extRegions := by
      intro o; cases rid <;> rfl
    generalize ho : v.toNat - (getRegion m rid).vaddr.toNat = off at h2 hh hst hself
    have hadd : (L.flatPtr rid + BitVec.ofNat 64 off).toNat = (L.flatPtr rid).toNat + off := add_toNat (by omega)
    have hout : ∀ y : BitVec 64, y.toNat < (L.flatPtr rid).toNat ∨
        (L.flatPtr rid).toNat + (getRegion m rid).data.size ≤ y.toNat → t.mem y = s.mem y := fun y hy => by
      rw [hmem]
      exact mem_write_other _ _ _ _ (by rw [hh, hadd]; omega) (by rw [hh, hadd]; omega)
    refine ⟨_, hst cfg x hg, ⟨?_, fun hf i hi => hf i (by rw [hexts] at hi; exact hi),
      extMemLayoutEq_guestMem_storeWithCfg (hst cfg x hg), fun y hy => hout y (hy _ (.flat rid))⟩⟩
    refine mapped_of_write (o₀ := .flat rid) hm hwf trivial (by intro h; cases h) hout ?_ (by rw [hexts])
      (by intro i _; rw [hexts]; exact ⟨rfl, rfl, rfl⟩) ?_ (by intro i _ _; rw [hexts]) ?_ (by intro i _ h; cases h)
    · intro rid'
      by_cases h : rid' = rid
      · subst h; rw [hself]; exact ⟨rfl, writeBytesLE_size _ _ _ _, rfl⟩
      · rw [hoth rid' h]; exact ⟨rfl, rfl, rfl⟩
    · intro rid' h
      rw [hoth rid' (fun he => h (by rw [he]))]
    · intro rid' h
      have he : rid' = rid := by injection h
      subst he
      rw [hself]
      intro k hk
      have hk : k < (getRegion m rid').data.size := by
        rw [← writeBytesLE_size (getRegion m rid').data off w x]; exact hk
      exact synced_write w x (by omega) (Nat.le_refl _) h2 (hm.flat_sync rid') (by rw [hmem, hh]) k hk
  | ext i hi hw hfl hlen hin hh hst =>
    obtain ⟨h1, h2⟩ := hin
    have hc := hm.owned_canon _ (.ext i hi)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    have hr := hm.ext_rel i hi
    rw [ext_vm hm hi] at hlen
    have hexts : ∀ o, (writeExtRegionBytes m i o w x).extRegions =
        m.extRegions.set! i { m.extRegions[i]! with data := writeBytesLE (m.extRegions[i]!).data o w x } := fun _ => rfl
    have hsz : ∀ o, (writeExtRegionBytes m i o w x).extRegions.size = m.extRegions.size := by
      intro o; rw [hexts]; simp [Array.set!_eq_setIfInBounds]
    generalize ho : v.toNat - (m.extRegions[i]!).vaddr.toNat = off at h2 hlen hh hst
    have hadd : ((L.ext i).hostPtr + BitVec.ofNat 64 off).toNat = (L.ext i).hostPtr.toNat + off := add_toNat (by omega)
    have hout : ∀ y : BitVec 64, y.toNat < (L.ext i).hostPtr.toNat ∨
        (L.ext i).hostPtr.toNat + (L.ext i).len.toNat ≤ y.toNat → t.mem y = s.mem y := fun y hy => by
      rw [hmem]
      exact mem_write_other _ _ _ _ (by rw [hh, hadd]; omega) (by rw [hh, hadd]; omega)
    refine ⟨_, hst cfg x hg, ⟨?_, fun hf j hj => hf j (by rw [hsz] at hj; exact hj),
      extMemLayoutEq_guestMem_storeWithCfg (hst cfg x hg), fun y hy => hout y (hy _ (.ext i hi))⟩⟩
    refine mapped_of_write (o₀ := .ext i) hm hwf hi (by intro h; cases h) hout
      (fun _ => ⟨by rename_i r; cases r <;> rfl, by rename_i r; cases r <;> rfl, by rename_i r; cases r <;> rfl⟩)
      (hsz off) ?_ (fun rid _ => by cases rid <;> rfl) ?_ (by intro rid h; cases h) ?_
    · intro j hj
      rw [hexts]
      by_cases h : j = i
      · subst h; rw [getElem!_set!_self _ _ _ hj]; exact ⟨rfl, writeBytesLE_size _ _ _ _, rfl⟩
      · rw [getElem!_set!_ne _ _ _ _ h]; exact ⟨rfl, rfl, rfl⟩
    · intro j hj h
      rw [hexts, getElem!_set!_ne _ _ _ _ (fun he => h (by rw [he]))]
    · intro j hj h
      have he : j = i := by injection h
      subst he
      rw [hexts, getElem!_set!_self _ _ _ hj]
      refine ⟨fun k hk => ?_, fun k k1 k2 => ?_⟩
      · exact synced_write w x (by omega) hr.len_le hlen hr.synced (by rw [hmem, hh]) k hk
      · have hle := hr.len_le
        rw [writeBytesLE_size] at k2
        rw [byteArray_get!_writeBytesLE _ off w x (by omega) k,
          ite_eq_right (by omega : ¬ (off ≤ k ∧ k < off + w.bytes.toNat))]
        exact hr.tail_zero k k1 k2

#trjitt_verify_axioms mapped_of_write
#trjitt_verify_axioms mapped_store

end Trjitt.Backend.Arm64SlowMem
