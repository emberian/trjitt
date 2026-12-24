import Trjitt.Backend.Arm64OracleHost
import Trjitt.Ir.MemorySyscalls

/-!
# An ARM64 host for syscalls that write guest memory

`memoryHost` is a `HostCallContract` for every `MemorySyscalls` handler, the built-in Solana syscalls among
them. It writes the new contents of the writable regions, marks the accounts it wrote as private, as
`servingHost` does for a store, answers in the context and returns. The ARM64 model has no page
permissions, so an account is made private in place.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.LnsymSim
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide SideResult GuestExtStoreOk Owner Apart span guestDisjoint)

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L L' : HostLayout} {m m' n : GuestMem} {s : ArmState}

/-! ## 1. What a host state says about the guest -/

theorem flat_le (h : GuestMapped ver env L m s) (rid : MemRegionId) : (getRegion m rid).data.size ≤ 2 ^ 32 := by
  by_cases hr : rid = .rodata
  · subst hr; exact h.rodata_size
  · exact h.flat_size rid hr

/-- Without growable regions, a host state determines the guest memory up to the access right of empty regions. -/
theorem sameMem_of_mapped (h : GuestMapped ver env L m s) (h' : GuestMapped ver env L' m' s) (hf : L.Fixed m) :
    SameMem m m' ∧ L'.flatPtr = L.flatPtr := by
  obtain ⟨-, hn, hx⟩ := table_unique h h'
  have hp : L'.flatPtr = L.flatPtr := funext fun rid => (h'.flat_ptr rid).symm.trans (h.flat_ptr rid)
  have hl : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size := fun rid => by
    have e := congrArg BitVec.toNat ((h'.flat_len rid).symm.trans (h.flat_len rid))
    have b := flat_le h rid
    have b' := flat_le h' rid
    simp only [BitVec.toNat_ofNat] at e
    omega
  have bytes : ∀ {x y : ByteArray}, y.size = x.size → (∀ i, i < x.size → (x.get! i).toBitVec = (y.get! i).toBitVec) → x = y := by
    intro x y hs hb
    refine ByteArray.ext (Array.ext hs.symm fun i h1 h2 => ?_)
    have e := UInt8.toBitVec_inj.mp (hb i h1)
    have e1 : x.get! i = x.data[i] := getElem!_pos x.data i h1
    have e2 : y.get! i = y.data[i] := getElem!_pos y.data i h2
    rw [← e1, ← e2]; exact e
  have data : ∀ rid, (getRegion m rid).data = (getRegion m' rid).data := fun rid =>
    bytes (hl rid) fun i hi => by
      have e := h'.flat_sync rid i (by rw [hl rid]; exact hi)
      rw [hp] at e
      exact (h.flat_sync rid i hi).symm.trans e
  have flat : ∀ rid, rid ≠ .rodata → SameRegion (getRegion m rid) (getRegion m' rid) := by
    intro rid hr
    refine ⟨(h.flat_vaddr rid hr).trans (h'.flat_vaddr rid hr).symm, data rid, fun hz => ?_⟩
    have b := h.flat_size rid hr
    have e := (h.flat_wlen rid hr).symm.trans (h'.flat_wlen rid hr)
    rw [hl rid] at e
    cases hw : (getRegion m rid).writable <;> cases hw' : (getRegion m' rid).writable <;> first
      | rfl
      | (rw [hw, hw'] at e
         have e := congrArg BitVec.toNat e
         simp at e
         omega)
  refine ⟨⟨?_, flat .stack (by decide), flat .heap (by decide), flat .input (by decide), ?_⟩, hp⟩
  · have ev : m.rodata.vaddr = m'.rodata.vaddr := by
      have h1 := h.rodata_vaddr
      have h2 := h'.rodata_vaddr
      by_cases hv : ver.lowerRodataVaddr = true
      · rw [if_pos hv] at h1 h2; rw [h1, h2]
      · rw [if_neg hv] at h1 h2; exact UInt64.toBitVec_inj.mp (h1.symm.trans h2)
    have ed : m.rodata.data = m'.rodata.data := data .rodata
    have ew : m.rodata.writable = m'.rodata.writable := h.rodata_ro.trans h'.rodata_ro.symm
    cases hx : m.rodata; cases hy : m'.rodata
    rw [hx, hy] at ev ed ew
    cases ev; cases ed; cases ew; rfl
  · refine Array.ext hn.symm fun i h1 h2 => ?_
    have r := h.ext_rel i h1
    have r' := h'.ext_rel i h2
    rw [hx i h1] at r'
    have l := r.len_eq (hf i h1)
    have l' := r'.len_eq (hf i h1)
    rw [getElem!_pos _ i h1] at r l
    rw [getElem!_pos _ i h2] at r' l'
    have ev := UInt64.toBitVec_inj.mp (r.vaddr_eq.symm.trans r'.vaddr_eq)
    have ew : m.extRegions[i].writable = m'.extRegions[i].writable := by
      have := r.writable_iff.trans r'.writable_iff.symm
      cases h3 : m.extRegions[i].writable <;> cases h4 : m'.extRegions[i].writable <;> simp_all
    have ed := bytes (x := m.extRegions[i].data) (y := m'.extRegions[i].data) (l'.symm.trans l)
      fun k hk => (r.synced k (by omega)).symm.trans (r'.synced k (by omega))
    cases hx : m.extRegions[i]; cases hy : m'.extRegions[i]
    rw [hx, hy] at ev ed ew
    cases ev; cases ed; cases ew; rfl

/-- The access right of an empty region is not in the host state. -/
theorem mapped_same (h : GuestMapped ver env L m s) (e : SameMem m n) : GuestMapped ver env L n s := by
  have hd : ∀ rid, (getRegion n rid).data = (getRegion m rid).data := fun rid => (e.region rid).data.symm
  have hv : ∀ rid, (getRegion n rid).vaddr = (getRegion m rid).vaddr := fun rid => (e.region rid).vaddr.symm
  have hsp : ∀ o, span L n o = span L m o := by
    intro o
    cases o with
    | flat rid => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [hd rid]
    | table => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [e.ext]
    | ext i => rfl
  have ho : ∀ sp, L.Owns n sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [hd rid]; exact .flat rid
    | table => rw [← e.ext]; exact .table
    | ext i hi => exact .ext i (by rw [e.ext]; exact hi)
  have hval : ∀ o : Owner, o.Valid n → o.Valid m := by
    intro o hv
    cases o with
    | ext i => show i < m.extRegions.size; rw [e.ext]; exact hv
    | flat _ => trivial
    | table => trivial
  exact
    { flat_vaddr := fun rid hr => (hv rid).trans (h.flat_vaddr rid hr)
      flat_size := fun rid hr => by rw [hd rid]; exact h.flat_size rid hr
      rodata_vaddr := by rw [← e.rodata]; exact h.rodata_vaddr
      rodata_ro := by rw [← e.rodata]; exact h.rodata_ro
      rodata_nowrap := by rw [← e.rodata]; exact h.rodata_nowrap
      rodata_low := by rw [← e.rodata]; exact h.rodata_low
      rodata_size := by rw [← e.rodata]; exact h.rodata_size
      leave := h.leave
      flat_ptr := h.flat_ptr
      flat_len := fun rid => by rw [hd rid]; exact h.flat_len rid
      flat_wptr := h.flat_wptr
      flat_wlen := fun rid hr => by
        rw [h.flat_wlen rid hr, hd rid]
        by_cases hz : (getRegion m rid).data.size = 0
        · rw [hz]; simp
        · rw [(e.region rid).writable hz]
      flat_sync := fun rid i hi => by
        have hi' : i < (getRegion m rid).data.size := by rw [← hd rid]; exact hi
        rw [hd rid]; exact h.flat_sync rid i hi'
      ext_count := by rw [← e.ext]; exact h.ext_count
      ext_ptr := h.ext_ptr
      ext_ptr_ne := by rw [← e.ext]; exact h.ext_ptr_ne
      ext_at := by rw [← e.ext]; exact h.ext_at
      ext_rel := by rw [← e.ext]; exact h.ext_rel
      ext_sorted := by rw [← e.ext]; exact h.ext_sorted
      ext_nowrap := by rw [← e.ext]; exact h.ext_nowrap
      ext_flat_disj := fun i hi rid => by
        have := h.ext_flat_disj i (by rw [e.ext]; exact hi) rid
        unfold guestDisjoint at this ⊢
        rw [hv rid, hd rid, ← e.ext]; exact this
      owned_canon := fun sp hs => h.owned_canon sp (ho sp hs)
      owned_sep := fun sp hs => h.owned_sep sp (ho sp hs)
      owned_code := fun sp hs => h.owned_code sp (ho sp hs)
      owned_nonnull := fun sp hs => h.owned_nonnull sp (ho sp hs)
      apart := fun o o' h1 h2 hne => by rw [hsp, hsp]; exact h.apart o o' (hval o h1) (hval o' h2) hne }

/-! ## 2. Writing the guest regions -/

open Classical in
/-- `mem` with `f i` in each run `[base i, base i + len i)` that `valid` admits. -/
noncomputable def put {ι : Type} (mem : Memory) (valid : ι → Prop) (base len : ι → Nat) (f : ι → Nat → BitVec 8) : Memory := fun x =>
  if h : ∃ i, valid i ∧ base i ≤ x.toNat ∧ x.toNat < base i + len i then f h.choose (x.toNat - base h.choose) else mem x

section
variable {ι : Type} {mem : Memory} {valid : ι → Prop} {base len : ι → Nat} {f : ι → Nat → BitVec 8} {x : BitVec 64}

theorem put_other (h : ∀ i, valid i → x.toNat < base i ∨ base i + len i ≤ x.toNat) : put mem valid base len f x = mem x := by
  unfold put
  rw [dif_neg]
  rintro ⟨i, h1, h2, h3⟩
  have := h i h1
  omega

theorem put_hit (apart : ∀ i j, valid i → valid j → i ≠ j → base i + len i ≤ base j ∨ base j + len j ≤ base i) {i : ι} (hi : valid i) {k : Nat}
    (hk : k < len i) (hx : x.toNat = base i + k) : put mem valid base len f x = f i k := by
  have h : ∃ i, valid i ∧ base i ≤ x.toNat ∧ x.toNat < base i + len i := ⟨i, hi, by omega, by omega⟩
  unfold put
  rw [dif_pos h]
  obtain ⟨c1, c2, c3⟩ := h.choose_spec
  have e : h.choose = i := Classical.byContradiction fun hne => by
    have := apart _ _ c1 hi hne
    omega
  rw [e, hx, Nat.add_sub_cancel_left]

end

/-- An account the syscall changed while a copy was pending. -/
def Fresh (L : HostLayout) (m m' : GuestMem) (i : Nat) : Prop :=
  i < m.extRegions.size ∧ (m'.extRegions[i]!).data ≠ (m.extRegions[i]!).data ∧ (L.ext i).flags &&& 3 = 2

open Classical in
/-- The layout after the call: accounts that were written are private. -/
noncomputable def freshLayout (L : HostLayout) (m m' : GuestMem) : HostLayout :=
  { L with ext := fun i => if Fresh L m m' i then { L.ext i with flags := ownedFlags (L.ext i).flags } else L.ext i }

theorem fresh_ext (i : Nat) : ((freshLayout L m m').ext i).vmAddr = (L.ext i).vmAddr ∧ ((freshLayout L m m').ext i).len = (L.ext i).len ∧
    ((freshLayout L m m').ext i).hostPtr = (L.ext i).hostPtr ∧
    (Fresh L m m' i → ((freshLayout L m m').ext i).flags = ownedFlags (L.ext i).flags) ∧ (¬ Fresh L m m' i → (freshLayout L m m').ext i = L.ext i) := by
  unfold freshLayout
  by_cases h : Fresh L m m' i
  · simp [h]
  · simp [h]

/-- The writable data: flat regions and accounts. -/
def Written (m : GuestMem) : Owner → Prop
  | .flat rid => (getRegion m rid).writable = true
  | .table => False
  | .ext i => i < m.extRegions.size ∧ (m.extRegions[i]!).writable = true

def ownerData (m : GuestMem) : Owner → ByteArray
  | .flat rid => (getRegion m rid).data
  | .table => ByteArray.empty
  | .ext i => (m.extRegions[i]!).data

/-- The host's memory after the syscall left the guest with `m'`. -/
noncomputable def afterMem (L : HostLayout) (m m' : GuestMem) (mem : Memory) : Memory :=
  put (put mem (Written m) (fun o => (span L m o).base.toNat) (fun o => (span L m o).len) fun o k => ((ownerData m' o).get! k).toBitVec)
    (Fresh L m m') (fun i => L.extPtr.toNat + 32 * i + 24) (fun _ => 4) fun i k => (ownedFlags (L.ext i).flags).extractLsByte k

section After
variable (hm : GuestMapped ver env L m s) (hf : L.Fixed m) (hw : MemWrites m m')
include hm

theorem written_owned {o : Owner} (h : Written m o) : o.Valid m ∧ L.Owns m (span L m o) := by
  cases o with
  | flat rid => exact ⟨trivial, .flat rid⟩
  | table => exact h.elim
  | ext i => exact ⟨h.1, .ext i h.1⟩

theorem owner_canon {sp : HostSpan} (h : L.Owns m sp) : sp.base.toNat + sp.len < 2 ^ 47 := by
  have := hm.owned_canon sp h
  unfold HostSpan.canonicalLa48 la48UserLimit at this
  omega

/-- Off guest memory nothing changes. -/
theorem after_other {x : BitVec 64} (h : ∀ sp, L.Owns m sp → x.toNat < sp.base.toNat ∨ sp.base.toNat + sp.len ≤ x.toNat) :
    afterMem L m m' s.mem x = s.mem x := by
  unfold afterMem
  rw [put_other fun i hi => ?_, put_other fun o ho => h _ (written_owned hm ho).2]
  have ht := h _ .table
  have := hi.1
  dsimp only at ht
  omega

/-- The data of an owner that is written. -/
theorem after_data {o : Owner} (ho : Written m o) {k : Nat} (hk : k < (span L m o).len) :
    afterMem L m m' s.mem ((span L m o).base + BitVec.ofNat 64 k) = ((ownerData m' o).get! k).toBitVec := by
  obtain ⟨hv, hown⟩ := written_owned hm ho
  have hc := owner_canon hm hown
  have e : ((span L m o).base + BitVec.ofNat 64 k).toNat = (span L m o).base.toNat + k := add_toNat (by omega)
  unfold afterMem
  rw [put_other fun i hi => ?_]
  · exact put_hit (fun a b ha hb hne => hm.apart a b (written_owned hm ha).1 (written_owned hm hb).1 hne) ho hk e
  · have := hm.apart o .table hv trivial (fun h => by rw [h] at ho; exact ho)
    have := hi.1
    unfold HostSpan.disjoint at *
    simp only [span] at *
    omega

/-- The data of an owner that is not. -/
theorem after_kept {o : Owner} (hv : o.Valid m) (hne : o ≠ .table) (ho : ¬ Written m o) {k : Nat} (hk : k < (span L m o).len) :
    afterMem L m m' s.mem ((span L m o).base + BitVec.ofNat 64 k) = s.mem ((span L m o).base + BitVec.ofNat 64 k) := by
  have hown : L.Owns m (span L m o) := by
    cases o with
    | flat rid => exact .flat rid
    | table => exact absurd rfl hne
    | ext i => exact .ext i hv
  have hc := owner_canon hm hown
  have e : ((span L m o).base + BitVec.ofNat 64 k).toNat = (span L m o).base.toNat + k := add_toNat (by omega)
  unfold afterMem
  rw [put_other fun i hi => ?_, put_other fun o' ho' => ?_]
  · have := hm.apart o o' hv (written_owned hm ho').1 (fun h => ho (h ▸ ho'))
    unfold HostSpan.disjoint at this
    omega
  · have := hm.apart o .table hv trivial hne
    have := hi.1
    unfold HostSpan.disjoint at *
    simp only [span] at *
    omega

/-- A byte of the table. -/
theorem after_table {i k : Nat} (hi : i < m.extRegions.size) (hk : k < 32) :
    (Fresh L m m' i → 24 ≤ k → k < 28 → afterMem L m m' s.mem (L.extPtr + BitVec.ofNat 64 (32 * i + k)) = (ownedFlags (L.ext i).flags).extractLsByte (k - 24)) ∧
      ((¬ Fresh L m m' i ∨ k < 24 ∨ 28 ≤ k) → afterMem L m m' s.mem (L.extPtr + BitVec.ofNat 64 (32 * i + k)) = s.mem (L.extPtr + BitVec.ofNat 64 (32 * i + k))) := by
  have hc := owner_canon hm .table
  dsimp only at hc
  have e : (L.extPtr + BitVec.ofNat 64 (32 * i + k)).toNat = L.extPtr.toNat + (32 * i + k) := add_toNat (by omega)
  refine ⟨fun h h1 h2 => ?_, fun h => ?_⟩
  · unfold afterMem
    exact put_hit (fun a b _ _ hne => by omega) h (k := k - 24) (by omega) (by omega)
  · unfold afterMem
    rw [put_other fun j hj => ?_, put_other fun o ho => ?_]
    · have := hm.apart o .table (written_owned hm ho).1 trivial (fun h => by rw [h] at ho; exact ho)
      unfold HostSpan.disjoint at this
      have ht : (span L m .table).base.toNat = L.extPtr.toNat := rfl
      have ht' : (span L m .table).len = 32 * m.extRegions.size := rfl
      omega
    · by_cases hij : j = i
      · subst hij
        rcases h with h | h
        · exact absurd hj h
        · omega
      · omega

include hf hw

/-- **The guest the syscall left is mapped.** -/
theorem after_mapped (hwf : EnvWf env) {t : ArmState} (ht : t.mem = afterMem L m m' s.mem) : GuestMapped ver env (freshLayout L m m') m' t := by
  have hcc := ctx_fits hwf
  have ctx : ∀ i, i < 0x118 → t.mem (env.ctx + BitVec.ofNat 64 i) = s.mem (env.ctx + BitVec.ofNat 64 i) := by
    intro i hi
    rw [ht]
    refine after_other hm fun sp hsp => ?_
    have := (hm.owned_sep sp hsp).1
    unfold HostSpan.disjoint HostEnv.ctxSpan at this
    dsimp only at this
    rw [hwf.ctx_add (by omega)]
    omega
  have fld : ∀ off, off + 8 ≤ 0x118 → env.field64 t off = env.field64 s off := by
    intro off ho
    refine read_congr (by omega) fun k hk => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctx _ (by omega)
  have tab : ∀ i, i < m.extRegions.size → ∀ j n, n < 2 ^ 64 → j + n ≤ 24 ∨ (¬ Fresh L m m' i ∧ j + n ≤ 32) →
      read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t = read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
    intro i hi j n hn hj
    refine read_congr hn fun k hk => ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ht]
    refine (after_table hm hi (k := j + k) (by omega)).2 ?_
    rcases hj with h | h
    · exact .inr (.inl (by omega))
    · exact .inl h.1
  have spans : ∀ o : Owner, span (freshLayout L m m') m' o = span L m o := by
    intro o
    cases o with
    | flat rid => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [(hw.flat rid).size]; rfl
    | table => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [hw.count]; rfl
    | ext i => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [(fresh_ext i).2.1, (fresh_ext i).2.2.1]
  have valid : ∀ o : Owner, o.Valid m' → o.Valid m := by
    intro o h
    cases o with
    | ext i => show i < m.extRegions.size; rw [← hw.count]; exact h
    | flat _ => trivial
    | table => trivial
  have owns : ∀ sp, (freshLayout L m m').Owns m' sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [(hw.flat rid).size]; exact .flat rid
    | table => rw [hw.count]; exact .table
    | ext i hi => rw [(fresh_ext i).2.1, (fresh_ext i).2.2.1]; exact .ext i (by rw [← hw.count]; exact hi)
  have hv := hm.rodata_vaddr
  exact
    { flat_vaddr := fun rid hr => (hw.flat rid).vaddr.trans (hm.flat_vaddr rid hr)
      flat_size := fun rid hr => by rw [(hw.flat rid).size]; exact hm.flat_size rid hr
      rodata_vaddr := by
        rw [hw.rodata]
        by_cases h : ver.lowerRodataVaddr = true
        · rw [if_pos h] at hv ⊢; exact hv
        · rw [if_neg h] at hv ⊢; exact (fld _ (by decide)).trans hv
      rodata_ro := by rw [hw.rodata]; exact hm.rodata_ro
      rodata_nowrap := by rw [hw.rodata]; exact hm.rodata_nowrap
      rodata_low := by rw [hw.rodata]; exact hm.rodata_low
      rodata_size := by rw [hw.rodata]; exact hm.rodata_size
      leave := fun e => hm.leave ((fld _ (by decide)).symm.trans e)
      flat_ptr := fun rid => (fld _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
      flat_len := fun rid => by rw [(hw.flat rid).size]; exact (fld _ (by cases rid <;> decide)).trans (hm.flat_len rid)
      flat_wptr := fun rid hr => (fld _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
      flat_wlen := fun rid hr => by
        rw [(hw.flat rid).size, (hw.flat rid).writable]; exact (fld _ (by cases rid <;> decide)).trans (hm.flat_wlen rid hr)
      flat_sync := fun rid k hk => by
        have hk' : k < (getRegion m rid).data.size := by rw [← (hw.flat rid).size]; exact hk
        rw [ht]
        by_cases hx : (getRegion m rid).writable = true
        · exact after_data hm (o := .flat rid) hx hk'
        · rw [(hw.flat rid).kept (Bool.eq_false_iff.mpr hx)]
          exact (after_kept hm (o := .flat rid) trivial (by simp) hx hk').trans (hm.flat_sync rid k hk')
      ext_count := by rw [hw.count]; exact (fld _ (by decide)).trans hm.ext_count
      ext_ptr := (fld _ (by decide)).trans hm.ext_ptr
      ext_ptr_ne := by rw [hw.count]; exact hm.ext_ptr_ne
      ext_at := fun i hi => by
        rw [hw.count] at hi
        obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi
        have h0 := tab i hi 0 8 (by omega) (.inl (by omega))
        simp only [BitVec.add_zero] at h0
        obtain ⟨f1, f2, f3, f4, f5⟩ := fresh_ext (L := L) (m := m) (m' := m') i
        refine ⟨by rw [f1]; exact h0.trans h1, by rw [f2]; exact (tab i hi 8 8 (by omega) (.inl (by omega))).trans h2,
          by rw [f3]; exact (tab i hi 16 8 (by omega) (.inl (by omega))).trans h3, ?_⟩
        by_cases hfr : Fresh L m m' i
        · rw [f4 hfr]
          apply BitVec.eq_of_getLsbD_eq
          intro b hb
          show (read_mem_bytes 4 (L.extPtr + BitVec.ofNat 64 (32 * i) + 24#64) t).getLsbD b = _
          rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega), ht]
          have e : L.extPtr + BitVec.ofNat 64 (32 * i) + 24#64 + BitVec.ofNat 64 (b / 8) = L.extPtr + BitVec.ofNat 64 (32 * i + (24 + b / 8)) := by
            rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          rw [e, (after_table hm hi (k := 24 + b / 8) (by omega)).1 hfr (by omega) (by omega), Nat.add_sub_cancel_left, BitVec.getLsbD_extractLsByte]
          have h1 : b % 8 ≤ 7 := by omega
          have h2 : b / 8 * 8 + b % 8 = b := by omega
          simp [hb, h1, h2]
        · rw [f5 hfr]
          exact (tab i hi 24 4 (by omega) (.inr ⟨hfr, by omega⟩)).trans h4
      ext_rel := fun i hi => by
        rw [hw.count] at hi
        have r := hm.ext_rel i hi
        have w := hw.ext i hi
        obtain ⟨f1, f2, f3, f4, f5⟩ := fresh_ext (L := L) (m := m) (m' := m') i
        refine ⟨by rw [f1]; exact r.vaddr_eq.trans (congrArg _ w.vaddr.symm), ?_, by rw [f2, w.size]; exact r.len_le,
          fun h => by rw [f2, w.size]; exact r.len_eq (hf i hi), fun k hk => ?_, fun k h1 h2 => ?_⟩
        · rw [w.writable]
          by_cases hfr : Fresh L m m' i
          · rw [f4 hfr]
            exact ⟨fun _ => .inl (ownedFlags_low _), fun _ => r.writable_iff.mpr (.inr hfr.2.2)⟩
          · rw [f5 hfr]; exact r.writable_iff
        · rw [f2] at hk
          rw [f3, ht]
          by_cases hx : (m.extRegions[i]!).writable = true
          · exact after_data hm (o := .ext i) ⟨hi, hx⟩ hk
          · rw [w.kept (Bool.eq_false_iff.mpr hx)]
            exact (after_kept hm (o := .ext i) hi (by simp) (fun h => hx h.2) hk).trans (r.synced k hk)
        · rw [f2, r.len_eq (hf i hi)] at h1
          rw [w.size] at h2
          omega
      ext_sorted := fun i j h1 h2 => by
        rw [hw.count] at h2
        rw [(hw.ext i (by omega)).vaddr, (hw.ext i (by omega)).size, (hw.ext j h2).vaddr]; exact hm.ext_sorted i j h1 h2
      ext_nowrap := fun i hi => by
        rw [hw.count] at hi
        rw [(hw.ext i hi).vaddr, (hw.ext i hi).size]; exact hm.ext_nowrap i hi
      ext_flat_disj := fun i hi rid => by
        rw [hw.count] at hi
        have := hm.ext_flat_disj i hi rid
        unfold guestDisjoint at this ⊢
        rw [(hw.ext i hi).vaddr, (hw.ext i hi).size, (hw.flat rid).vaddr, (hw.flat rid).size]; exact this
      owned_canon := fun sp h => hm.owned_canon sp (owns sp h)
      owned_sep := fun sp h => hm.owned_sep sp (owns sp h)
      owned_code := fun sp h => hm.owned_code sp (owns sp h)
      owned_nonnull := fun sp h => hm.owned_nonnull sp (owns sp h)
      apart := fun o o' h1 h2 hne => by rw [spans, spans]; exact hm.apart o o' (valid o h1) (valid o' h2) hne }

omit hm in
theorem fresh_fixed : (freshLayout L m m').Fixed m' := by
  intro i hi
  rw [hw.count] at hi
  obtain ⟨-, -, -, f4, f5⟩ := fresh_ext (L := L) (m := m) (m' := m') i
  by_cases hfr : Fresh L m m' i
  · rw [f4 hfr, ownedFlags_grow]; exact hf i hi
  · rw [f5 hfr]; exact hf i hi

end After

/-! ## 3. The host -/

theorem r_with_mem (f : StateField) (mem : Memory) (s : ArmState) : r f { s with mem := mem } = r f s := by cases f <;> with_unfolding_all rfl

/-- **A host answers with any guest the syscall may leave.** -/
theorem answer_exists (hwf : EnvWf env) {hash : UInt32} {vm vm' : VmState} (he : SyscallEntry ver env L vm hash s) (hw : MemWrites vm.mem vm'.mem) (code : BitVec 32) :
    ∃ t L1, AapcsReturn env s t ∧ env.exitCode t = code ∧ CtxHolds env vm' t ∧ L1.flatPtr = L.flatPtr ∧ GuestMapped ver env L1 vm'.mem t ∧ L1.Fixed vm'.mem := by
  let q : ArmState := { s with mem := afterMem L vm.mem vm'.mem s.mem }
  have hr : ∀ f, r f q = r f s := fun f => r_with_mem f _ s
  have hq := after_mapped he.mapped he.fixed hw hwf (t := q) rfl
  have habi : CallAbi env q := ⟨(hr _).trans he.abi.x0, by rw [hr]; exact he.abi.align, by rw [hr]; exact he.abi.sp_in, (hr _).trans he.abi.err⟩
  have a := answer_aapcs (vm := vm') (code := code) hwf habi
  have off : ∀ {x : BitVec 64}, (∀ sp, L.Owns vm.mem sp → x.toNat < sp.base.toNat ∨ sp.base.toNat + sp.len ≤ x.toNat) → q.mem x = s.mem x :=
    fun h => after_other he.mapped h
  refine ⟨_, freshLayout L vm.mem vm'.mem, ⟨a.pc.trans (hr _), a.sp.trans (hr _), fun i h1 h2 => (a.saved i h1 h2).trans (hr _), a.err, a.program, fun x h1 h2 => ?_, fun h => a.ready ?_⟩,
    answer_exit hwf, answer_holds hwf, rfl, answer_mapped hwf hq, fresh_fixed he.fixed hw⟩
  · refine (a.frames x (by rw [hr]; exact h1) h2).trans (off fun sp hsp => ?_)
    have := (he.mapped.owned_sep sp hsp).2
    have := he.abi.sp_in
    unfold HostSpan.disjoint at *
    omega
  · exact h.congr hwf fun x hx => off fun sp hsp => he.mapped.ready_apart hx hsp

/-- **A host for every handler that writes guest memory.** -/
def memoryHost (ver : Version) (env : HostEnv) (hwf : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys := by exact fun h => (Bool.false_ne_true h).elim) : HostCallContract ver env sys where
  mem := hmem
  call s g t g' := AapcsReturn env s t ∧
    (∀ L m v width cu, FaultEntry ver env L m v width cu s → FaultResult ver env L m v width cu s t ∧ g' = g) ∧
    (∀ L vm hash, SyscallEntry ver env L vm hash s → g = .of vm → SyscallResult ver env sys L vm hash t ∧ SideResult sys vm hash g') ∧
    (CanTake ver env s → env.exitCode t = 0)
  canServe s := ∀ L m v width cu, FaultEntry ver env L m v width cu s → GuestExtStoreOk m v width → CanTake ver env s
  aapcs h := h.1
  fault_sound h he := h.2.1 _ _ _ _ _ he
  fault_live h he hok hs := h.2.2.2 (hs _ _ _ _ _ he hok)
  sys_sound h he := h.2.2.1 _ _ _ he rfl
  returns := by
    intro s g h
    have split : ∀ {L m v width cu L' vm hash} {P : Prop}, FaultEntry ver env L m v width cu s → SyscallEntry ver env L' vm hash s → P :=
      fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
    rcases h with ⟨L0, m0, v0, w0, cu0, he0⟩ | ⟨L0, vm0, hash0, he0, hg⟩
    · -- a store fault is served as for any other handler
      obtain ⟨t, g', h1, h2, -, h4⟩ := registerCall_returns hwf defaultSyscallHandler_registerSyscalls (s := s) (g := g) (.inl ⟨L0, m0, v0, w0, cu0, he0⟩)
      exact ⟨t, g', h1, h2, fun _ _ _ he _ => split he0 he, h4⟩
    · have nofault : ¬ CanTake ver env s := fun ⟨_, _, _, _, _, _, he, _⟩ => split he he0
      -- every guest this state may stand for gets the same answer
      have same : ∀ {L vm hash}, SyscallEntry ver env L vm hash s → g = .of vm →
          SameReply (sys hash0 vm0) (sys hash vm) ∧ L.flatPtr = L0.flatPtr := fun he hg' => by
        obtain ⟨hr, hc⟩ := holds_agree he0.holds he.holds
        rw [← UInt32.toBitVec_inj.mp (he0.id.symm.trans he.id)]
        obtain ⟨hm, hp⟩ := sameMem_of_mapped he0.mapped he.mapped he0.fixed
        have hs := hg.symm.trans hg'
        exact ⟨hsys.visible hash0 vm0 _ he0.regs he.regs ⟨hr, hc, hm⟩ (congrArg HostSide.returnData hs) (congrArg HostSide.returnProgramId hs), hp⟩
      have w0 := hsys.writes hash0 vm0 he0.regs
      cases ho : sys hash0 vm0 with
      | cont vm' =>
        rw [ho] at w0
        obtain ⟨t, L1, h1, h2, h3, h5, h6, h7⟩ := answer_exists hwf he0 (vm' := vm') w0 0
        refine ⟨t, .of vm', h1, fun _ _ _ _ _ he => split he he0, fun L vm hash he hg' => ?_, fun h => absurd h nofault⟩
        obtain ⟨hs, hp⟩ := same he hg'
        rw [ho] at hs
        cases hv : sys hash vm with
        | halt c vm2 => rw [hv] at hs; exact hs.elim
        | cont vm2 =>
          rw [hv] at hs
          obtain ⟨⟨r1, r2, r3⟩, r4, r5⟩ := hs
          refine ⟨?_, fun vm3 h3' => ?_⟩
          · unfold SyscallResult
            rw [hv]
            refine ⟨h2, holds_of_agree h3 r1 r2, L1, mapped_same h6 r3, fun _ i hi => h7 i (by rw [r3.ext]; exact hi), by rw [h5, hp], fun _ => ⟨by rw [h5, hp], fun rid => ?_⟩⟩
            have w := hsys.writes hash vm he.regs
            rw [hv] at w
            have w := w.flat rid
            exact ⟨w.vaddr, w.size, w.writable⟩
          · rw [hv] at h3'
            cases h3'
            unfold HostSide.of
            rw [r4, r5]
      | halt c vm' =>
        rw [ho] at w0
        obtain ⟨hne, w0⟩ := w0
        obtain ⟨t, L1, h1, h2, h3, h5, h6, -⟩ := answer_exists hwf he0 (vm' := vm') w0 c.toUInt32.toBitVec
        refine ⟨t, g, h1, fun _ _ _ _ _ he => split he he0, fun L vm hash he hg' => ?_, fun h => absurd h nofault⟩
        obtain ⟨hs, -⟩ := same he hg'
        rw [ho] at hs
        cases hv : sys hash vm with
        | cont vm2 => rw [hv] at hs; exact hs.elim
        | halt c2 vm2 =>
          rw [hv] at hs
          obtain ⟨rfl, r1, r2, r3⟩ := hs
          refine ⟨?_, fun vm3 h3' => by rw [hv] at h3'; cases h3'⟩
          unfold SyscallResult
          rw [hv]
          exact ⟨by rw [h2]; exact exitCode_ne_zero hne, fun _ => h2, holds_of_agree h3 r1 r2, L1, mapped_same h6 r3⟩

theorem memoryHost_serves (ver : Version) (env : HostEnv) (hwf : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys := by exact fun h => (Bool.false_ne_true h).elim) : ServesFaults (memoryHost ver env hwf hsys hmem) :=
  takes_served

#trjitt_verify_axioms sameMem_of_mapped
#trjitt_verify_axioms after_mapped
#trjitt_verify_axioms answer_exists
#trjitt_verify_axioms memoryHost
#trjitt_verify_axioms memoryHost_serves

end Trjitt.Backend.Arm64SlowMem
