import Trjitt.Backend.Arm64OracleHost
import Trjitt.Backend.RegionTableSame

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
open Trjitt.Backend.X64HostOracle (HostLayout HostSide SideResult GuestStoreOk Owner Apart span guestDisjoint OneTable owns_of_valid)

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L L' : HostLayout} {m m' n : GuestMem} {s : ArmState}

/-! ## 1. What a host state says about the guest -/

/-- A host state determines the guest memory up to the access right of empty regions. -/
theorem sameMem_of_mapped (h : GuestMapped ver env L m s) (h' : GuestMapped ver env L' m' s) :
    SameMem m m' ∧ L'.flatPtr = L.flatPtr := by
  obtain ⟨hl, o, -, hrw⟩ := flat_unique h h'
  have hp : L'.flatPtr = L.flatPtr := funext fun rid => (h'.flat_ptr rid).symm.trans (h.flat_ptr rid)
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
    exact (hrw rid hr hz).symm
  refine ⟨⟨?_, flat .stack (by decide), flat .heap (by decide), flat .input (by decide), ?_⟩, hp⟩
  · have ev : m.rodata.vaddr = m'.rodata.vaddr := by
      have h1 := h.rodata_vaddr
      have h2 := h'.rodata_vaddr
      by_cases hv : ver.lowerRodataVaddr = true
      · rw [ite_eq_left hv] at h1 h2; rw [h1, h2]
      · rw [ite_eq_right hv] at h1 h2; exact UInt64.toBitVec_inj.mp (h1.symm.trans h2)
    have ed : m.rodata.data = m'.rodata.data := data .rodata
    have ew : m.rodata.writable = m'.rodata.writable := h.rodata_ro.trans h'.rodata_ro.symm
    cases hx : m.rodata; cases hy : m'.rodata
    rw [hx, hy] at ev ed ew
    cases ev; cases ed; cases ew; rfl
  · refine Array.ext o.size.symm fun i h1 h2 => ?_
    obtain ⟨ev, ez, ew, ep⟩ := o.same h1
    have r := fun k => h.ext_sync i k h1
    have r' := fun k => h'.ext_sync i k h2
    rw [ep] at r'
    rw [getElem!_pos m.extRegions i h1] at r ev ez ew
    rw [getElem!_pos m'.extRegions i h2] at r' ev ez ew
    have ed := bytes (x := m.extRegions[i].data) (y := m'.extRegions[i].data) ez
      fun k hk => (r k hk).symm.trans (r' k (by rw [ez]; exact hk))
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
    | table => rfl
    | ext i => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [e.ext]
  have ho : ∀ sp, L.Owns n sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [hd rid]; exact .flat rid
    | table => exact .table
    | ext i hi => rw [← e.ext]; exact .ext i (by rw [e.ext]; exact hi)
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
      flat_wlen := h.flat_wlen
      flat_sync := fun rid i hi => by
        have hi' : i < (getRegion m rid).data.size := by rw [← hd rid]; exact hi
        rw [hd rid]; exact h.flat_sync rid i hi'
      ext_count := h.ext_count
      ext_ptr := h.ext_ptr
      ext_ptr_ne := h.ext_ptr_ne
      ext_at := h.ext_at
      ext_ok := h.ext_ok.same e
      ext_sync := by rw [← e.ext]; exact h.ext_sync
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
  rw [dite_eq_right]
  rintro ⟨i, h1, h2, h3⟩
  have := h i h1
  omega

theorem put_hit (apart : ∀ i j, valid i → valid j → i ≠ j → base i + len i ≤ base j ∨ base j + len j ≤ base i) {i : ι} (hi : valid i) {k : Nat}
    (hk : k < len i) (hx : x.toNat = base i + k) : put mem valid base len f x = f i k := by
  have h : ∃ i, valid i ∧ base i ≤ x.toNat ∧ x.toNat < base i + len i := ⟨i, hi, by omega, by omega⟩
  unfold put
  rw [dite_eq_left h]
  obtain ⟨c1, c2, c3⟩ := h.choose_spec
  have e : h.choose = i := Classical.byContradiction fun hne => by
    have := apart _ _ c1 hi hne
    omega
  rw [e, hx, Nat.add_sub_cancel_left]

end

/-- The writable data: flat regions and accounts. -/
def Written (m : GuestMem) : Owner → Prop
  | .flat rid => (getRegion m rid).writable = true
  | .table => False
  | .ext i => i < m.extRegions.size ∧ (m.extRegions[i]!).writable = true

def ownerData (m : GuestMem) : Owner → ByteArray
  | .flat rid => (getRegion m rid).data
  | .table => ByteArray.empty
  | .ext i => (m.extRegions[i]!).data

/-- The host's memory after the syscall left the guest with `m'`. This model of a host writes accounts in place, also those whose entries still
    ask before a store, so the table stays as it is. -/
noncomputable def afterMem (L : HostLayout) (m m' : GuestMem) (mem : Memory) : Memory :=
  put mem (Written m) (fun o => (span L m o).base.toNat) (fun o => (span L m o).len) fun o k => ((ownerData m' o).get! k).toBitVec

section After
variable (hm : GuestMapped ver env L m s) (hw : MemWrites m m')
include hm

omit hm in
theorem written_owned {o : Owner} (h : Written m o) : o.Valid m ∧ L.Owns m (span L m o) := by
  cases o with
  | flat rid => exact ⟨trivial, .flat rid⟩
  | table => exact h.elim
  | ext i => exact ⟨h.1, .ext i h.1⟩

theorem owner_canon {sp : HostSpan} (h : L.Owns m sp) : sp.base.toNat + sp.len < 2 ^ 47 := by
  have := hm.owned_canon sp h
  unfold HostSpan.canonicalLa48 la48UserLimit at this
  omega

omit hm in
/-- Off guest memory nothing changes. -/
theorem after_other {x : BitVec 64} (h : ∀ sp, L.Owns m sp → x.toNat < sp.base.toNat ∨ sp.base.toNat + sp.len ≤ x.toNat) :
    afterMem L m m' s.mem x = s.mem x := by
  unfold afterMem
  exact put_other fun o ho => h _ (written_owned ho).2

/-- The data of an owner that is written. -/
theorem after_data {o : Owner} (ho : Written m o) {k : Nat} (hk : k < (span L m o).len) :
    afterMem L m m' s.mem ((span L m o).base + BitVec.ofNat 64 k) = ((ownerData m' o).get! k).toBitVec := by
  obtain ⟨hv, hown⟩ := written_owned ho
  have hc := owner_canon hm hown
  have e : ((span L m o).base + BitVec.ofNat 64 k).toNat = (span L m o).base.toNat + k := add_toNat (by omega)
  unfold afterMem
  exact put_hit (fun a b ha hb hne => hm.apart a b (written_owned (L := L) ha).1 (written_owned (L := L) hb).1 hne) ho hk e

/-- The data of an owner that is not. -/
theorem after_kept {o : Owner} (hv : o.Valid m) (ho : ¬ Written m o) {k : Nat} (hk : k < (span L m o).len) :
    afterMem L m m' s.mem ((span L m o).base + BitVec.ofNat 64 k) = s.mem ((span L m o).base + BitVec.ofNat 64 k) := by
  have hc := owner_canon hm (owns_of_valid (L := L) hv)
  have e : ((span L m o).base + BitVec.ofNat 64 k).toNat = (span L m o).base.toNat + k := add_toNat (by omega)
  unfold afterMem
  refine put_other fun o' ho' => ?_
  have := hm.apart o o' hv (written_owned (L := L) ho').1 (fun h => ho (h ▸ ho'))
  unfold HostSpan.disjoint at this
  omega

include hw

/-- **The guest the syscall left is mapped.** -/
theorem after_mapped (hwf : EnvWf env) {t : ArmState} (ht : t.mem = afterMem L m m' s.mem) : GuestMapped ver env L m' t := by
  have hcc := ctx_fits hwf
  have ctx : ∀ i, i < 0x118 → t.mem (env.ctx + BitVec.ofNat 64 i) = s.mem (env.ctx + BitVec.ofNat 64 i) := by
    intro i hi
    rw [ht]
    refine after_other fun sp hsp => ?_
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
  have tab : ∀ i, i < L.count → ∀ j n, j + n ≤ 32 →
      read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t = read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
    intro i hi j n hj
    refine read_congr (by omega) fun k hk => ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ht]
    exact after_kept hm (o := .table) trivial (fun h => h) (show 32 * i + (j + k) < 32 * L.count by omega)
  have spans : ∀ o : Owner, span L m' o = span L m o := by
    intro o
    cases o with
    | flat rid => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [(hw.flat rid).size]
    | table => rfl
    | ext i =>
      show HostSpan.mk _ _ = HostSpan.mk _ _
      by_cases hi : i < m.extRegions.size
      · rw [(hw.ext i hi).size]
      · rw [getElem!_neg m.extRegions i hi, getElem!_neg m'.extRegions i (by rw [hw.count]; exact hi)]
  have valid : ∀ o : Owner, o.Valid m' → o.Valid m := by
    intro o h
    cases o with
    | ext i => show i < m.extRegions.size; rw [← hw.count]; exact h
    | flat _ => trivial
    | table => trivial
  have owns : ∀ sp, L.Owns m' sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [(hw.flat rid).size]; exact .flat rid
    | table => exact .table
    | ext i hi =>
      have hi' : i < m.extRegions.size := by rw [← hw.count]; exact hi
      rw [(hw.ext i hi').size]; exact .ext i hi'
  have hv := hm.rodata_vaddr
  exact
    { flat_vaddr := fun rid hr => (hw.flat rid).vaddr.trans (hm.flat_vaddr rid hr)
      flat_size := fun rid hr => by rw [(hw.flat rid).size]; exact hm.flat_size rid hr
      rodata_vaddr := by
        rw [hw.rodata]
        by_cases h : ver.lowerRodataVaddr = true
        · rw [ite_eq_left h] at hv ⊢; exact hv
        · rw [ite_eq_right h] at hv ⊢; exact (fld _ (by decide)).trans hv
      rodata_ro := by rw [hw.rodata]; exact hm.rodata_ro
      rodata_nowrap := by rw [hw.rodata]; exact hm.rodata_nowrap
      rodata_low := by rw [hw.rodata]; exact hm.rodata_low
      rodata_size := by rw [hw.rodata]; exact hm.rodata_size
      leave := fun e => hm.leave ((fld _ (by decide)).symm.trans e)
      flat_ptr := fun rid => (fld _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
      flat_len := fun rid => by rw [(hw.flat rid).size]; exact (fld _ (by cases rid <;> decide)).trans (hm.flat_len rid)
      flat_wptr := fun rid hr => (fld _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
      flat_wlen := fun rid hr => (fld _ (by cases rid <;> decide)).trans (hm.flat_wlen rid hr)
      flat_sync := fun rid k hk => by
        have hk' : k < (getRegion m rid).data.size := by rw [← (hw.flat rid).size]; exact hk
        rw [ht]
        by_cases hx : (getRegion m rid).writable = true
        · exact after_data hm (o := .flat rid) hx hk'
        · rw [(hw.flat rid).kept (Bool.eq_false_iff.mpr hx)]
          exact (after_kept hm (o := .flat rid) trivial hx hk').trans (hm.flat_sync rid k hk')
      ext_count := (fld _ (by decide)).trans hm.ext_count
      ext_ptr := (fld _ (by decide)).trans hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := fun i hi => by
        obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi
        have h0 := tab i hi 0 8 (by omega)
        simp only [BitVec.add_zero] at h0
        exact ⟨h0.trans h1, (tab i hi 8 8 (by omega)).trans h2, (tab i hi 16 8 (by omega)).trans h3, (tab i hi 24 4 (by omega)).trans h4⟩
      ext_ok := hm.ext_ok.congr ⟨fun rid => ⟨(hw.flat rid).vaddr, (hw.flat rid).size, (hw.flat rid).writable⟩, hw.count,
        fun i hi => ⟨(hw.ext i hi).vaddr, (hw.ext i hi).size, (hw.ext i hi).writable⟩⟩
      ext_sync := fun i k hi hk => by
        rw [hw.count] at hi
        have w := hw.ext i hi
        have hk' : k < (m.extRegions[i]!).data.size := by rw [← w.size]; exact hk
        rw [ht]
        by_cases hx : (m.extRegions[i]!).writable = true
        · exact after_data hm (o := .ext i) ⟨hi, hx⟩ hk'
        · rw [w.kept (Bool.eq_false_iff.mpr hx)]
          exact (after_kept hm (o := .ext i) hi (fun h => hx h.2) hk').trans (hm.ext_sync i k hi hk')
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

end After

/-! ## 3. The host -/

theorem r_with_mem (f : StateField) (mem : Memory) (s : ArmState) : r f { s with mem := mem } = r f s := by cases f <;> with_unfolding_all rfl

/-- **A host answers with any guest the syscall may leave.** -/
theorem answer_exists_same (hwf : EnvWf env) {hash : UInt32} {vm vm' : VmState} (he : SyscallEntry ver env L vm hash s) (hw : MemWrites vm.mem vm'.mem) (code : BitVec 32) :
    ∃ t, AapcsReturn env s t ∧ env.exitCode t = code ∧ CtxHolds env vm' t ∧ GuestMapped ver env L vm'.mem t := by
  let q : ArmState := { s with mem := afterMem L vm.mem vm'.mem s.mem }
  have hr : ∀ f, r f q = r f s := fun f => r_with_mem f _ s
  have hq := after_mapped he.mapped hw hwf (t := q) rfl
  have habi : CallAbi env q := ⟨(hr _).trans he.abi.x0, by rw [hr]; exact he.abi.align, by rw [hr]; exact he.abi.sp_in, (hr _).trans he.abi.err⟩
  have a := answer_aapcs (vm := vm') (code := code) hwf habi
  have off : ∀ {x : BitVec 64}, (∀ sp, L.Owns vm.mem sp → x.toNat < sp.base.toNat ∨ sp.base.toNat + sp.len ≤ x.toNat) → q.mem x = s.mem x :=
    fun h => after_other h
  refine ⟨_, ⟨a.pc.trans (hr _), a.sp.trans (hr _), fun i h1 h2 => (a.saved i h1 h2).trans (hr _), a.err, a.program, fun x h1 h2 => ?_, fun h => a.ready ?_⟩,
    answer_exit hwf, answer_holds hwf, answer_mapped hwf hq⟩
  · refine (a.frames x (by rw [hr]; exact h1) h2).trans (off fun sp hsp => ?_)
    have := (he.mapped.owned_sep sp hsp).2
    have := he.abi.sp_in
    unfold HostSpan.disjoint at *
    omega
  · exact h.congr hwf fun x hx => off fun sp hsp => he.mapped.ready_apart hx hsp

theorem answer_exists (hwf : EnvWf env) {hash : UInt32} {vm vm' : VmState} (he : SyscallEntry ver env L vm hash s) (hw : MemWrites vm.mem vm'.mem) (code : BitVec 32) :
    ∃ t L1, AapcsReturn env s t ∧ env.exitCode t = code ∧ CtxHolds env vm' t ∧ L1.flatPtr = L.flatPtr ∧ L1.opened = L.opened ∧ GuestMapped ver env L1 vm'.mem t := by
  obtain ⟨t, a, b, c, d⟩ := answer_exists_same hwf he (vm' := vm') hw code
  exact ⟨t, L, a, b, c, rfl, rfl, d⟩

#trjitt_verify_axioms answer_exists_same

/-- **A host for every handler that writes guest memory.** -/
def memoryHost (ver : Version) (env : HostEnv) (hwf : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys := by exact fun h => (Bool.false_ne_true h).elim) : HostCallContract ver env sys where
  mem := hmem
  call s g t g' := AapcsReturn env s t ∧
    (∀ L m v width cu, FaultEntry ver env L m v width cu s → FaultResult ver env L m v width cu s t ∧ g' = g) ∧
    (∀ L m v width cu, LoadFaultEntry ver env L m v width cu s → LoadFaultResult ver env L m v width cu s t ∧ g' = g) ∧
    (∀ L vm hash, SyscallEntry ver env L vm hash s → g = .of vm → SyscallResult ver env sys L vm hash t ∧ SideResult sys vm hash g') ∧
    (CanTake ver env s → env.exitCode t = 0)
  canServe s := ∀ L m v width cu, FaultEntry ver env L m v width cu s → GuestStoreOk m v width → CanTake ver env s
  aapcs h := h.1
  fault_sound h he := h.2.1 _ _ _ _ _ he
  load_sound h he := h.2.2.1 _ _ _ _ _ he
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live h he hok hs := h.2.2.2.2 (hs _ _ _ _ _ he hok)
  sys_sound h he := h.2.2.2.1 _ _ _ he rfl
  returns := by
    intro s g h
    have splitFS : ∀ {L m v width cu L' vm hash} {P : Prop}, FaultEntry ver env L m v width cu s → SyscallEntry ver env L' vm hash s → P :=
      fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
    have splitLS : ∀ {L m v width cu L' vm hash} {P : Prop}, LoadFaultEntry ver env L m v width cu s → SyscallEntry ver env L' vm hash s → P :=
      fun h1 h2 => absurd (h1.kind.symm.trans h2.kind) (by decide)
    rcases h with hfl | ⟨L0, vm0, hash0, he0, hg⟩
    · -- a store or load fault is served as for any other handler
      obtain ⟨t, g', h1, h2, h3, -, h5⟩ := registerCall_returns hwf defaultSyscallHandler_registerSyscalls (s := s) (g := g) (.inl hfl)
      refine ⟨t, g', h1, h2, h3, fun _ _ _ he _ => ?_, h5⟩
      rcases hfl with ⟨_, _, _, _, _, he0⟩ | ⟨_, _, _, _, _, hl0⟩
      · exact splitFS he0 he
      · exact splitLS hl0 he
    · have nofault : ¬ CanTake ver env s := fun ⟨_, h⟩ => let ⟨_, _, _, _, _, he⟩ := h.fault; splitFS he he0
      -- every guest this state may stand for gets the same answer
      have same : ∀ {L vm hash}, SyscallEntry ver env L vm hash s → g = .of vm →
          SameReply (sys hash0 vm0) (sys hash vm) ∧ L.flatPtr = L0.flatPtr ∧ L.opened = L0.opened := fun he hg' => by
        obtain ⟨hr, hc⟩ := holds_agree he0.holds he.holds
        rw [← UInt32.toBitVec_inj.mp (he0.id.symm.trans he.id)]
        obtain ⟨hm, hp⟩ := sameMem_of_mapped he0.mapped he.mapped
        have hs := hg.symm.trans hg'
        exact ⟨hsys.visible hash0 vm0 _ he0.regs he.regs ⟨hr, hc, hm⟩ (congrArg HostSide.returnData hs) (congrArg HostSide.returnProgramId hs), hp, (flat_unique he0.mapped he.mapped).2.2.1⟩
      have w0 := hsys.writes hash0 vm0 he0.regs
      cases ho : sys hash0 vm0 with
      | cont vm' =>
        rw [ho] at w0
        obtain ⟨t, L1, h1, h2, h3, h5, h5', h6⟩ := answer_exists hwf he0 (vm' := vm') w0 0
        refine ⟨t, .of vm', h1, fun _ _ _ _ _ he => splitFS he he0, fun _ _ _ _ _ hl => splitLS hl he0, fun L vm hash he hg' => ?_, fun h => absurd h nofault⟩
        obtain ⟨hs, hp, ho'⟩ := same he hg'
        rw [ho] at hs
        cases hv : sys hash vm with
        | halt c vm2 => rw [hv] at hs; exact hs.elim
        | cont vm2 =>
          rw [hv] at hs
          obtain ⟨⟨r1, r2, r3⟩, r4, r5⟩ := hs
          refine ⟨?_, fun vm3 h3' => ?_⟩
          · unfold SyscallResult
            rw [hv]
            refine ⟨h2, holds_of_agree h3 r1 r2, L1, mapped_same h6 r3, by rw [h5, hp], fun _ => ⟨by rw [h5, hp], by rw [h5', ho'], fun rid => ?_⟩⟩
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
        obtain ⟨t, L1, h1, h2, h3, h5, -, h6⟩ := answer_exists hwf he0 (vm' := vm') w0 c.toUInt32.toBitVec
        refine ⟨t, g, h1, fun _ _ _ _ _ he => splitFS he he0, fun _ _ _ _ _ hl => splitLS hl he0, fun L vm hash he hg' => ?_, fun h => absurd h nofault⟩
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
