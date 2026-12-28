import Trjitt.Backend.Arm64StoreCall

/-!
# A host that serves ARM64 store faults

`servingHost` privatizes a pending copy-on-write entry in place, or opens a flat region that was open in part: it marks the entry
writable or writes the length of the store view, clears the fault fields and returns. It meets `HostCallContract` and `ServesFaults`, so the store helper's
theorems have an instance in which the callback path is taken and succeeds.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide GuestStoreOk GuestExtStoreOk ExtEntry Owner Apart span TableOk Candidate
  OneTable openAll openAll_owns openAll_table flatPtrOff flatLenOff flatWptrOff flatWlenOff)

variable {ver : Version} {env : HostEnv} {L L' : HostLayout} {m m' : GuestMem} {s : ArmState}

/-- The flags of an entry once it is private: writable, no copy pending. -/
def ownedFlags (f : BitVec 32) : BitVec 32 := (f &&& ~~~3#32) ||| 1#32

theorem ownedFlags_low (f : BitVec 32) : ownedFlags f &&& 3 = 1 := by
  unfold ownedFlags
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, show (~~~3#32 &&& 3 : BitVec 32) = 0#32 by decide,
    BitVec.and_zero, BitVec.zero_or]
  decide

/-- Entry `c` of the table takes the store once it is private. -/
structure Takes (L : HostLayout) (v : UInt64) (width c : Nat) : Prop where
  cand  : Candidate L v c
  write : (L.ext c).flags &&& 3 = 1 ∨ (L.ext c).flags &&& 3 = 2
  hi    : v.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat

/-- A store the guest accepts has such an entry. -/
theorem takes_of_ok (hm : GuestMapped ver env L m s) {v : UInt64} {width : Nat} (h1 : 1 ≤ width) (h8 : width ≤ 8)
    (h : GuestExtStoreOk m v width) : ∃ c, Takes L v width c := by
  obtain ⟨i, hi, hw, h3, h4⟩ := h
  obtain ⟨c, hc, hh, he⟩ := hm.ext_ok.covers i hi v width h1 h8 h3 (by omega)
  have w := (hm.ext_ok.piece c hc.lt).writable_iff
  rw [hh] at w
  exact ⟨c, hc, w.mp hw, by have := hc.le; omega⟩

/-- Two layouts of one state have the same table. -/
theorem table_unique (h : GuestMapped ver env L m s) (h' : GuestMapped ver env L' m' s) :
    L'.extPtr = L.extPtr ∧ L'.count = L.count ∧
      ∀ i, i < L.count → L'.ext i = L.ext i := by
  have e1 : L'.extPtr = L.extPtr := h'.ext_ptr.symm.trans h.ext_ptr
  have c1 := h.owned_canon _ .table
  have c2 := h'.owned_canon _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at c1 c2
  dsimp only at c1 c2
  have e2 : L'.count = L.count := by
    have := congrArg BitVec.toNat (h'.ext_count.symm.trans h.ext_count)
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine ⟨e1, e2, fun i hi => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h.ext_at i hi
  obtain ⟨b1, b2, b3, b4⟩ := h'.ext_at i (by omega)
  rw [e1] at b1 b2 b3 b4
  have h1 := b1.symm.trans a1
  have h2 := b2.symm.trans a2
  have h3 := b3.symm.trans a3
  have h4 := b4.symm.trans a4
  cases hA : L'.ext i
  cases hB : L.ext i
  rw [hA, hB] at h1 h2 h3 h4
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem flat_le (h : GuestMapped ver env L m s) (rid : MemRegionId) : (getRegion m rid).data.size ≤ 2 ^ 32 := by
  by_cases hr : rid = .rodata
  · subst hr; exact h.rodata_size
  · exact h.flat_size rid hr

/-- Two guests of one state have flat regions of the same sizes, open as far, and with the same access rights where they have bytes. -/
theorem flat_unique (h : GuestMapped ver env L m s) (h' : GuestMapped ver env L' m' s) :
    (∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size) ∧ OneTable L m L' m' ∧ L'.opened = L.opened ∧
      (∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≠ 0 → (getRegion m' rid).writable = (getRegion m rid).writable) := by
  obtain ⟨-, hn, hx⟩ := table_unique h h'
  have hl : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size := fun rid => by
    have e := congrArg BitVec.toNat ((h'.flat_len rid).symm.trans (h.flat_len rid))
    have b := flat_le h rid
    have b' := flat_le h' rid
    simp only [BitVec.toNat_ofNat] at e
    omega
  have o : OneTable L m L' m' := ⟨h.ext_ok, h'.ext_ok, GuestMapped.regions h, GuestMapped.regions h', hn, hx, fun rid _ => hl rid⟩
  have hop : L'.opened = L.opened := by
    funext rid
    by_cases hr : rid = .rodata
    · subst hr
      have b := h.ext_ok.opened .rodata
      have b' := h'.ext_ok.opened .rodata
      rw [show (getRegion m .rodata).writable = false from h.rodata_ro] at b
      rw [show (getRegion m' .rodata).writable = false from h'.rodata_ro] at b'
      exact (Nat.le_zero.mp b').trans (Nat.le_zero.mp b).symm
    have e := congrArg BitVec.toNat ((h'.flat_wlen rid hr).symm.trans (h.flat_wlen rid hr))
    have b := Nat.le_trans (h.ext_ok.opened_le rid) (flat_le h rid)
    have b' := Nat.le_trans (h'.ext_ok.opened_le rid) (flat_le h' rid)
    simp only [BitVec.toNat_ofNat] at e
    omega
  exact ⟨hl, o, hop, fun rid hr hz => o.flat_rw hr (congrFun hop rid) hz⟩

/-- The state after serving: entry `c` of the table at `tab`, whose flags were `f`, is private, the
    fault fields are zero, and the processor is back at the caller. -/
def servedState (env : HostEnv) (tab : BitVec 64) (c : Nat) (f : BitVec 32) (s : ArmState) : ArmState :=
  w .PC (r (.GPR 30#5) s)
    (write_mem_bytes 4 (BitVec.ofNat 64 (tab.toNat + 32 * c + 24)) (ownedFlags f)
      (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32
        (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32
          (write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s))))

/-- The bytes serving writes. -/
def ServedArea (C T c a : Nat) : Prop := (C + 0xF8 ≤ a ∧ a < C + 0x108) ∨ (T + 32 * c + 24 ≤ a ∧ a < T + 32 * c + 28)

theorem served_mem (hC : env.ctx.toNat + 0x118 ≤ 2 ^ 64) {tab : BitVec 64} {c : Nat} {f : BitVec 32}
    (hT : tab.toNat + 32 * c + 32 ≤ 2 ^ 64) (hsep : env.ctx.toNat + 0x118 ≤ tab.toNat ∨ tab.toNat + 32 * c + 32 ≤ env.ctx.toNat) :
    Cells (servedState env tab c f s)
        [⟨BitVec.ofNat 64 (tab.toNat + 32 * c + 24), tab.toNat + 32 * c + 24, 4, ownedFlags f⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0x104), env.ctx.toNat + 0x104, 4, 0#32⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0x100), env.ctx.toNat + 0x100, 4, 0#32⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0xF8), env.ctx.toNat + 0xF8, 8, 0#64⟩] ∧
      ∀ x : BitVec 64, ¬ ServedArea env.ctx.toNat tab.toNat c x.toNat → (servedState env tab c f s).mem x = s.mem x := by
  obtain ⟨l1, m1⟩ := Track.store (P := ServedArea env.ctx.toNat tab.toNat c) (Cells.nil s) (fun _ _ => rfl)
    (t := write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s) rfl (env.ctx.toNat + 0xF8) rfl
    (by omega) (by simp) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l2, m2⟩ := Track.store l1 m1 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32 _) rfl
    (env.ctx.toNat + 0x100) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l3, m3⟩ := Track.store l2 m2 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32 _) rfl
    (env.ctx.toNat + 0x104) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l4, m4⟩ := Track.store l3 m3
    (t := write_mem_bytes 4 (BitVec.ofNat 64 (tab.toNat + 32 * c + 24)) (ownedFlags f) _) rfl
    (tab.toNat + 32 * c + 24) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (by omega))
  have e : (servedState env tab c f s).mem = _ := ArmState.mem_w_eq_mem _ _ _
  exact ⟨l4.keep e, fun x hx => (congrFun e x).trans (m4 x hx)⟩

/-- `L` with entry `c` private. -/
def owned (L : HostLayout) (c : Nat) : HostLayout :=
  { L with ext := fun i => if i = c then { L.ext c with flags := ownedFlags (L.ext c).flags } else L.ext i }

theorem owned_ext (L : HostLayout) (c i : Nat) :
    ((owned L c).ext i).vmAddr = (L.ext i).vmAddr ∧ ((owned L c).ext i).len = (L.ext i).len ∧
      ((owned L c).ext i).hostPtr = (L.ext i).hostPtr ∧
      ((owned L c).ext i).flags = if i = c then ownedFlags (L.ext i).flags else (L.ext i).flags := by
  unfold owned
  by_cases h : i = c
  · subst h; simp
  · simp [h]

theorem owned_owns {c : Nat} {sp : HostSpan} (h : (owned L c).Owns m sp) : L.Owns m sp := by
  cases h with
  | flat rid => exact .flat rid
  | table => exact .table
  | ext i hi => exact .ext i hi

/-- The table shows the same pieces, one more of them for direct stores. -/
theorem owned_table {c : Nat} (T : TableOk L m) (hw : (L.ext c).flags &&& 3 = 1 ∨ (L.ext c).flags &&& 3 = 2) : TableOk (owned L c) m := by
  have o := owned_ext L c
  refine ⟨T.home, fun k hk => ?_, fun j k h1 h2 => by rw [(o j).1, (o k).1]; exact T.mono j k h1 h2, fun i hi a n h1 h2 h3 h4 => ?_, T.seen, T.order,
    fun k hk => by rw [(o k).2.1]; exact T.full k hk, T.opened, fun rid hr hw h a n h1 h2 h3 h4 => ?_⟩
  rotate_right
  · obtain ⟨k, hc, h5, h6⟩ := T.shut rid hr hw h a n h1 h2 h3 h4
    exact ⟨k, ⟨hc.lt, by rw [(o k).1]; exact hc.le, fun x h7 h8 => by rw [(o x).1]; exact hc.last x h7 h8⟩, h5, by rw [(o k).1, (o k).2.1]; exact h6⟩
  · have p := T.piece k hk
    refine ⟨by rw [(o k).1]; exact p.lo, by rw [(o k).1, (o k).2.1]; exact p.hi, by rw [(o k).1, (o k).2.2.1]; exact p.host, ?_⟩
    rw [(o k).2.2.2]
    by_cases hc : k = c
    · subst hc
      rw [ite_eq_left rfl]
      exact ⟨fun _ => .inl (ownedFlags_low _), fun _ => p.writable_iff.mpr hw⟩
    · rw [ite_eq_right hc]; exact p.writable_iff
  · obtain ⟨k, hc, h5, h6⟩ := T.covers i hi a n h1 h2 h3 h4
    exact ⟨k, ⟨hc.lt, by rw [(o k).1]; exact hc.le, fun x h7 h8 => by rw [(o x).1]; exact hc.last x h7 h8⟩, h5, by rw [(o k).1, (o k).2.1]; exact h6⟩

/-- **Serving is sound.** The same guest memory is mapped, and entry `c` now takes the store. -/
theorem served_result_with {P : HostLayout → GuestMem → Prop} [X64HostOracle.TablePolicy P] (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : FaultEntry ver env L m v width cu s) (ht : Takes L v width c)
    (check : TableOk (owned L c) m → P (owned L c) m) :
    FaultResult ver env L m v width cu s (servedState env L.extPtr c (L.ext c).flags s) P ∧
      env.exitCode (servedState env L.extPtr c (L.ext c).flags s) = 0 := by
  have hm := he.mapped
  have hcc := hwf.ctx_canon
  have htc := hm.owned_canon _ .table
  have hts := (hm.owned_sep _ .table).1
  unfold HostSpan.canonicalLa48 la48UserLimit at hcc htc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hts
  unfold HostEnv.ctxSpan at hcc
  dsimp only at hcc htc hts
  have hlt := ht.cand.lt
  obtain ⟨cells, mem⟩ := served_mem (s := s) (env := env) (tab := L.extPtr) (c := c) (f := (L.ext c).flags)
    (by omega) (by omega) (by omega)
  generalize servedState env L.extPtr c (L.ext c).flags s = t at cells mem ⊢
  have ctxAt : ∀ d, env.ctx + BitVec.ofNat 64 d = BitVec.ofNat 64 (env.ctx.toNat + d) := fun d => by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ctxMem : ∀ d, d < 0xF8 ∨ (0x108 ≤ d ∧ d < 0x118) → t.mem (env.ctx + BitVec.ofNat 64 d) = s.mem (env.ctx + BitVec.ofNat 64 d) :=
    fun d hd => mem _ (by unfold ServedArea; rw [hwf.ctx_add (by omega)]; omega)
  have field : ∀ (n off : Nat), off + n ≤ 0xF8 ∨ (0x108 ≤ off ∧ off + n ≤ 0x118) →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) t = read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) s :=
    fun n off h => read_congr (by omega) (fun k hk => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctxMem _ (by omega))
  -- the table outside the one flags word
  have tabMem : ∀ d, d < 32 * L.count → ¬ (32 * c + 24 ≤ d ∧ d < 32 * c + 28) →
      t.mem (L.extPtr + BitVec.ofNat 64 d) = s.mem (L.extPtr + BitVec.ofNat 64 d) := fun d h1 h2 =>
    mem _ (by unfold ServedArea; rw [add_toNat (by omega)]; omega)
  have tabRead : ∀ i j n, i < L.count → j + n ≤ 32 → (i ≠ c ∨ j + n ≤ 24) →
      read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t =
        read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
    intro i j n hi hj hne
    refine read_congr (by omega) (fun k hk => ?_)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact tabMem _ (by omega) (by omega)
  -- the buffers
  have data : ∀ o : Owner, o.Valid m → o ≠ .table → ∀ k, k < (span L m o).len →
      t.mem ((span L m o).base + BitVec.ofNat 64 k) = s.mem ((span L m o).base + BitVec.ofNat 64 k) := by
    intro o ho hne k hk
    have hd := hm.apart o .table ho trivial hne
    have hs := (hm.owned_sep _ (X64HostOracle.owns_of_valid ho)).1
    have hc := hm.owned_canon _ (X64HostOracle.owns_of_valid ho)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hs
    unfold HostSpan.disjoint at hd
    dsimp only at hs
    have ht1 : (span L m .table).base = L.extPtr := rfl
    have ht2 : (span L m .table).len = 32 * L.count := rfl
    rw [ht1, ht2] at hd
    exact mem _ (by unfold ServedArea; rw [add_toNat (by omega)]; omega)
  have hmap : GuestMapped ver env (owned L c) m t := by
    refine
      { hm with
        rodata_vaddr := ?_
        leave := fun e => hm.leave ((field 8 0xC0 (by decide)).symm.trans e)
        flat_ptr := fun rid => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
        flat_len := fun rid => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_len rid)
        flat_wptr := fun rid hr => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
        flat_wlen := fun rid hr => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_wlen rid hr)
        flat_sync := fun rid k hk => (data (.flat rid) trivial (by intro h; cases h) k hk).trans (hm.flat_sync rid k hk)
        ext_count := (field 8 0x110 (by decide)).trans hm.ext_count
        ext_ptr := (field 8 0x108 (by decide)).trans hm.ext_ptr
        ext_at := fun i hi => ?_
        ext_ok := owned_table hm.ext_ok ht.write
        ext_sync := fun i k hi hk => (data (.ext i) hi (by intro h; cases h) k hk).trans (hm.ext_sync i k hi hk)
        owned_canon := fun sp h => hm.owned_canon sp (owned_owns h)
        owned_sep := fun sp h => hm.owned_sep sp (owned_owns h)
        owned_code := fun sp h => hm.owned_code sp (owned_owns h)
        owned_nonnull := fun sp h => hm.owned_nonnull sp (owned_owns h)
        apart := ?_ }
    · have h0 := hm.rodata_vaddr
      split
      · rename_i hv; simpa [hv] using h0
      · rename_i hv
        rw [show env.field64 t 0xA8 = env.field64 s 0xA8 from field 8 0xA8 (by decide)]
        simpa [hv] using h0
    · obtain ⟨a1, a2, a3, a4⟩ := hm.ext_at i hi
      obtain ⟨o1, o2, o3, o4⟩ := owned_ext L c i
      have h0 := tabRead i 0 8 hi (by omega) (.inr (by omega))
      simp only [BitVec.add_zero] at h0
      refine ⟨by rw [o1]; exact h0.trans a1, by rw [o2]; exact (tabRead i 8 8 hi (by omega) (.inr (by omega))).trans a2,
        by rw [o3]; exact (tabRead i 16 8 hi (by omega) (.inr (by omega))).trans a3, ?_⟩
      rw [o4]
      by_cases hc : i = c
      · subst hc
        rw [ite_eq_left rfl]
        have hread := cells.get (lo := L.extPtr.toNat + 32 * i + 24) (List.mem_cons_self ..)
        rw [show owned L i = owned L i from rfl]
        have ea : L.extPtr + BitVec.ofNat 64 (32 * i) + 24#64 = BitVec.ofNat 64 (L.extPtr.toNat + 32 * i + 24) := by
          rw [show 24#64 = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
        show read_mem_bytes 4 (L.extPtr + BitVec.ofNat 64 (32 * i) + 24#64) t = _
        rw [ea]; exact hread
      · rw [ite_eq_right hc]
        exact (tabRead i 24 4 hi (by omega) (.inl hc)).trans a4
    · have hs : ∀ o, span (owned L c) m o = span L m o := by
        intro o
        cases o <;> rfl
      intro o o' h1 h2 h3
      rw [hs, hs]; exact hm.apart o o' h1 h2 h3
  refine ⟨⟨(field 8 0x58 (by decide)).trans he.cu, fun x h1 h2 => mem x (by unfold ServedArea; omega), owned L c, rfl, { hmap with ext_ok := check hmap.ext_ok, policy_ok := inferInstance }, fun _ => ⟨.inr ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩,
    (field 4 0x60 (by decide)).trans he.exit0⟩
  · obtain ⟨o1, o2, _, o4⟩ := owned_ext L c c
    exact ⟨c, ⟨hlt, by rw [o1]; exact ht.cand.le, fun x h1 h2 => by rw [(owned_ext L c x).1]; exact ht.cand.last x h1 h2⟩,
      by rw [o4, ite_eq_left rfl]; exact ownedFlags_low _, by rw [o1, o2]; exact ht.hi⟩
  · show read_mem_bytes 8 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0xF8) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x100) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x104) (by simp)

theorem served_result (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : FaultEntry ver env L m v width cu s) (ht : Takes L v width c) :
    FaultResult ver env L m v width cu s (servedState env L.extPtr c (L.ext c).flags s) ∧
      env.exitCode (servedState env L.extPtr c (L.ext c).flags s) = 0 :=
  served_result_with hwf he ht (fun t => t)

#trjitt_verify_axioms served_result_with

/-- The return conditions of the serving call. -/
theorem served_aapcs (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : FaultEntry ver env L m v width cu s) (ht : Takes L v width c) :
    AapcsReturn env s (servedState env L.extPtr c (L.ext c).flags s) := by
  have hm := he.mapped
  have hcc := hwf.ctx_canon
  have hcs := hwf.ctx_stack
  have htc := hm.owned_canon _ .table
  obtain ⟨hts, htk⟩ := hm.owned_sep _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at hcc htc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hts hcs
  unfold HostSpan.disjoint at htk
  unfold HostEnv.ctxSpan at hcc
  dsimp only at hcc htc hts hcs htk
  have hlt := ht.cand.lt
  have hsp := he.abi.sp_in
  obtain ⟨_, mem⟩ := served_mem (s := s) (env := env) (tab := L.extPtr) (c := c) (f := (L.ext c).flags)
    (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, fun i _ _ => ?_, ?_, ?_, fun a h1 h2 => mem a (by unfold ServedArea; omega),
    fun h => h.congr hwf (fun x hx => mem x (by
      have h1 := hwf.ready_apart hx
      have h2 := hm.ready_apart hx .table
      dsimp only at h2
      unfold ServedArea; omega))⟩
  · unfold servedState; rw [r_of_w_same]
  · unfold servedState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]
  · unfold servedState; rw [r_of_w_different (by simp)]; simp only [r_of_write_mem_bytes]
  · unfold servedState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]; exact he.abi.err
  · unfold servedState; simp only [w_program, write_mem_bytes_program]

/-- What one state says about its fault does not depend on the layout it is read with. -/
theorem takes_transfer {v v' : UInt64} {width width' c : Nat} {cu cu' : BitVec 64}
    (h : FaultEntry ver env L m v width cu s) (ht : Takes L v width c)
    (h' : FaultEntry ver env L' m' v' width' cu' s) :
    Takes L' v' width' c ∧ L'.extPtr = L.extPtr ∧ L'.ext c = L.ext c := by
  obtain ⟨e1, e2, e3⟩ := table_unique h.mapped h'.mapped
  have ev : v' = v := UInt64.toBitVec_inj.mp (h'.fvaddr.symm.trans h.fvaddr)
  have ew : width' = width := by
    have := congrArg BitVec.toNat (h'.flen.symm.trans h.flen)
    have h1 := h.width_le
    have h2 := h'.width_le
    simp only [BitVec.toNat_ofNat] at this
    omega
  have ec := e3 c ht.cand.lt
  subst ev ew
  exact ⟨⟨ht.cand.of_eq e2 e3, by rw [ec]; exact ht.write, by rw [ec]; exact ht.hi⟩, e1, ec⟩

/-! ## Opening a flat region -/

/-- The state after opening: the store view of `rid` is `n` bytes long, the fault fields are zero, and the processor is back at the caller. -/
def openedState (env : HostEnv) (rid : MemRegionId) (n : Nat) (s : ArmState) : ArmState :=
  w .PC (r (.GPR 30#5) s)
    (write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + flatWlenOff rid)) (BitVec.ofNat 64 n)
      (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32
        (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32
          (write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s))))

/-- The bytes opening writes. -/
def OpenedArea (C o a : Nat) : Prop := (C + 0xF8 ≤ a ∧ a < C + 0x108) ∨ (C + o ≤ a ∧ a < C + o + 8)

theorem wlenOff_in {rid : MemRegionId} (hr : rid ≠ .rodata) : 0xD0 ≤ flatWlenOff rid ∧ flatWlenOff rid + 8 ≤ 0xF8 := by
  cases rid <;> first | exact absurd rfl hr | decide

theorem opened_mem (hC : env.ctx.toNat + 0x118 ≤ 2 ^ 64) {rid : MemRegionId} (hr : rid ≠ .rodata) (n : Nat) :
    Cells (openedState env rid n s)
        [⟨BitVec.ofNat 64 (env.ctx.toNat + flatWlenOff rid), env.ctx.toNat + flatWlenOff rid, 8, BitVec.ofNat 64 n⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0x104), env.ctx.toNat + 0x104, 4, 0#32⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0x100), env.ctx.toNat + 0x100, 4, 0#32⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0xF8), env.ctx.toNat + 0xF8, 8, 0#64⟩] ∧
      ∀ x : BitVec 64, ¬ OpenedArea env.ctx.toNat (flatWlenOff rid) x.toNat → (openedState env rid n s).mem x = s.mem x := by
  have ho := wlenOff_in hr
  obtain ⟨l1, m1⟩ := Track.store (P := OpenedArea env.ctx.toNat (flatWlenOff rid)) (Cells.nil s) (fun _ _ => rfl)
    (t := write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s) rfl (env.ctx.toNat + 0xF8) rfl
    (by omega) (by simp) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l2, m2⟩ := Track.store l1 m1 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32 _) rfl
    (env.ctx.toNat + 0x100) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l3, m3⟩ := Track.store l2 m2 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32 _) rfl
    (env.ctx.toNat + 0x104) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l4, m4⟩ := Track.store l3 m3
    (t := write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + flatWlenOff rid)) (BitVec.ofNat 64 n) _) rfl
    (env.ctx.toNat + flatWlenOff rid) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (by omega))
  have e : (openedState env rid n s).mem = _ := ArmState.mem_w_eq_mem _ _ _
  exact ⟨l4.keep e, fun x hx => (congrFun e x).trans (m4 x hx)⟩

/-- **Opening is sound**, for a store that the region takes. -/
theorem opened_result_with {P : HostLayout → GuestMem → Prop} [X64HostOracle.TablePolicy P] (hwf : EnvWf env) {v : UInt64} {width : Nat} {cu : BitVec 64} {rid : MemRegionId} {n : Nat}
    (he : FaultEntry ver env L m v width cu s) (hr : rid ≠ .rodata) (hw : (getRegion m rid).writable = true) (hn : n = (getRegion m rid).data.size)
    (h1 : (getRegion m rid).vaddr.toNat ≤ v.toNat) (h2 : v.toNat - (getRegion m rid).vaddr.toNat + width ≤ (getRegion m rid).data.size)
    (check : TableOk (openAll L rid n) m → P (openAll L rid n) m) :
    FaultResult ver env L m v width cu s (openedState env rid n s) P ∧ env.exitCode (openedState env rid n s) = 0 := by
  have hm := he.mapped
  have hcc := hwf.ctx_canon
  have ho := wlenOff_in hr
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  dsimp only at hcc
  obtain ⟨cells, mem⟩ := opened_mem (s := s) (env := env) (by omega) hr n
  generalize openedState env rid n s = t at cells mem ⊢
  have ctxAt : ∀ d, env.ctx + BitVec.ofNat 64 d = BitVec.ofNat 64 (env.ctx.toNat + d) := fun d => by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have field : ∀ (k off : Nat), off + k ≤ flatWlenOff rid ∨ (flatWlenOff rid + 8 ≤ off ∧ off + k ≤ 0xF8) ∨ (0x108 ≤ off ∧ off + k ≤ 0x118) →
      read_mem_bytes k (env.ctx + BitVec.ofNat 64 off) t = read_mem_bytes k (env.ctx + BitVec.ofNat 64 off) s :=
    fun k off h => read_congr (by omega) (fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact mem _ (by unfold OpenedArea; rw [hwf.ctx_add (by omega)]; omega))
  have data : ∀ sp, L.Owns m sp → ∀ k, k < sp.len → t.mem (sp.base + BitVec.ofNat 64 k) = s.mem (sp.base + BitVec.ofNat 64 k) := by
    intro sp hsp k hk
    have hs := (hm.owned_sep sp hsp).1
    have hc := hm.owned_canon sp hsp
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hs
    dsimp only at hs
    exact mem _ (by unfold OpenedArea; rw [add_toNat (by omega)]; omega)
  have tabRead : ∀ i j k, i < L.count → j + k ≤ 32 →
      read_mem_bytes k (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t =
        read_mem_bytes k (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
    intro i j k hi hj
    refine read_congr (by omega) (fun x hx => ?_)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact data _ .table _ (show 32 * i + (j + x) < 32 * L.count by omega)
  have hmap : GuestMapped ver env (openAll L rid n) m t := by
    refine
      { hm with
        rodata_vaddr := ?_
        leave := fun e => hm.leave ((field 8 0xC0 (by omega)).symm.trans e)
        flat_ptr := fun r => (field 8 _ (by have : flatPtrOff r + 8 ≤ 0xD0 := by cases r <;> decide
                                            omega)).trans (hm.flat_ptr r)
        flat_len := fun r => (field 8 _ (by have : flatLenOff r + 8 ≤ 0xD0 := by cases r <;> decide
                                            omega)).trans (hm.flat_len r)
        flat_wptr := fun r hr' => (field 8 _ (by cases r <;> cases rid <;> first | exact absurd rfl hr' | exact absurd rfl hr | decide)).trans (hm.flat_wptr r hr')
        flat_wlen := fun r hr' => ?_
        flat_sync := fun r k hk => (data _ (.flat r) k hk).trans (hm.flat_sync r k hk)
        ext_count := (field 8 0x110 (by omega)).trans hm.ext_count
        ext_ptr := (field 8 0x108 (by omega)).trans hm.ext_ptr
        ext_at := fun i hi => ?_
        ext_ok := openAll_table hm.ext_ok hr hw hn
        ext_sync := fun i k hi hk => (data _ (.ext i hi) k hk).trans (hm.ext_sync i k hi hk)
        owned_canon := fun sp h => hm.owned_canon sp (openAll_owns h)
        owned_sep := fun sp h => hm.owned_sep sp (openAll_owns h)
        owned_code := fun sp h => hm.owned_code sp (openAll_owns h)
        owned_nonnull := fun sp h => hm.owned_nonnull sp (openAll_owns h)
        apart := ?_ }
    · have h0 := hm.rodata_vaddr
      split
      · rename_i hv; simpa [hv] using h0
      · rename_i hv
        rw [show env.field64 t 0xA8 = env.field64 s 0xA8 from field 8 0xA8 (by omega)]
        simpa [hv] using h0
    · show _ = BitVec.ofNat 64 (if r = rid then n else L.opened r)
      split
      · next e =>
        subst e
        show read_mem_bytes 8 (env.ctx + BitVec.ofNat 64 (flatWlenOff r)) t = _
        rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + flatWlenOff r) (List.mem_cons_self ..)
      · next e =>
        refine (field 8 _ ?_).trans (hm.flat_wlen r hr')
        cases r <;> cases rid <;> first | exact absurd rfl hr' | exact absurd rfl hr | exact absurd rfl e | decide
    · obtain ⟨a1, a2, a3, a4⟩ := hm.ext_at i hi
      have h0 := tabRead i 0 8 hi (by omega)
      simp only [BitVec.add_zero] at h0
      exact ⟨h0.trans a1, (tabRead i 8 8 hi (by omega)).trans a2, (tabRead i 16 8 hi (by omega)).trans a3, (tabRead i 24 4 hi (by omega)).trans a4⟩
    · have hs : ∀ o, span (openAll L rid n) m o = span L m o := by
        intro o
        cases o <;> rfl
      intro o o' h1 h2 h3
      rw [hs, hs]; exact hm.apart o o' h1 h2 h3
  have hx : env.exitCode t = 0 := (field 4 0x60 (by omega)).trans he.exit0
  have hv := hm.flat_vaddr rid hr
  refine ⟨⟨(field 8 0x58 (by omega)).trans he.cu, fun x h1 h2 => mem x (by unfold OpenedArea; omega), openAll L rid n, rfl, { hmap with ext_ok := check hmap.ext_ok, policy_ok := inferInstance },
    fun _ => ⟨.inl ⟨rid, hr, by rw [← hv]; exact h1, ?_⟩, ?_, ?_, ?_⟩, fun h => absurd hx h⟩, hx⟩
  · show _ ≤ (if rid = rid then n else _)
    rw [ite_eq_left rfl, ← hv, hn]; exact h2
  · show read_mem_bytes 8 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0xF8) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x100) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x104) (by simp)

theorem opened_result (hwf : EnvWf env) {v : UInt64} {width : Nat} {cu : BitVec 64} {rid : MemRegionId} {n : Nat}
    (he : FaultEntry ver env L m v width cu s) (hr : rid ≠ .rodata) (hw : (getRegion m rid).writable = true) (hn : n = (getRegion m rid).data.size)
    (h1 : (getRegion m rid).vaddr.toNat ≤ v.toNat) (h2 : v.toNat - (getRegion m rid).vaddr.toNat + width ≤ (getRegion m rid).data.size) :
    FaultResult ver env L m v width cu s (openedState env rid n s) ∧ env.exitCode (openedState env rid n s) = 0 :=
  opened_result_with hwf he hr hw hn h1 h2 (fun t => t)

#trjitt_verify_axioms opened_result_with

/-- The return conditions of the opening call. -/
theorem opened_aapcs (hwf : EnvWf env) {v : UInt64} {width : Nat} {cu : BitVec 64} {rid : MemRegionId} (n : Nat)
    (he : FaultEntry ver env L m v width cu s) (hr : rid ≠ .rodata) : AapcsReturn env s (openedState env rid n s) := by
  have hcc := hwf.ctx_canon
  have hcs := hwf.ctx_stack
  have ho := wlenOff_in hr
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hcs
  have hsp := he.abi.sp_in
  obtain ⟨_, mem⟩ := opened_mem (s := s) (env := env) (by omega) hr n
  refine ⟨?_, ?_, fun i _ _ => ?_, ?_, ?_, fun a h1 h2 => mem a (by unfold OpenedArea; omega),
    fun h => h.congr hwf (fun x hx => mem x (by
      have h1 := hwf.ready_apart hx
      unfold OpenedArea
      unfold ReadyByte at hx
      have h3 := hwf.ctx_code
      unfold HostSpan.disjoint HostEnv.ctxSpan at h3
      dsimp only at h3
      omega))⟩
  · unfold openedState; rw [r_of_w_same]
  · unfold openedState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]
  · unfold openedState; rw [r_of_w_different (by simp)]; simp only [r_of_write_mem_bytes]
  · unfold openedState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]; exact he.abi.err
  · unfold openedState; simp only [w_program, write_mem_bytes_program]

/-! ## Serving -/

/-- `t` is what this host makes of a fault at `s` that it can serve. -/
inductive Serves (ver : Version) (env : HostEnv) (s t : ArmState) : Prop
  /-- An entry of the table holds the store: it is private from now on. -/
  | take (L : HostLayout) (m : GuestMem) (v : UInt64) (width : Nat) (cu : BitVec 64) (c : Nat) (entry : FaultEntry ver env L m v width cu s)
      (takes : Takes L v width c) (eq : t = servedState env L.extPtr c (L.ext c).flags s)
  /-- A flat region holds the store: all of it is open from now on. -/
  | opens (L : HostLayout) (m : GuestMem) (v : UInt64) (width : Nat) (cu : BitVec 64) (rid : MemRegionId) (entry : FaultEntry ver env L m v width cu s)
      (flat : rid ≠ .rodata) (write : (getRegion m rid).writable = true) (lo : (getRegion m rid).vaddr.toNat ≤ v.toNat)
      (hi : v.toNat - (getRegion m rid).vaddr.toNat + width ≤ (getRegion m rid).data.size) (eq : t = openedState env rid (getRegion m rid).data.size s)

/-- A fault this host can serve. -/
def CanTake (ver : Version) (env : HostEnv) (s : ArmState) : Prop := ∃ t, Serves ver env s t

theorem Serves.fault {t : ArmState} (h : Serves ver env s t) : ∃ L m v width cu, FaultEntry ver env L m v width cu s := by
  cases h with
  | take L m v width cu c he => exact ⟨L, m, v, width, cu, he⟩
  | opens L m v width cu rid he => exact ⟨L, m, v, width, cu, he⟩

theorem Serves.aapcs {t : ArmState} (h : Serves ver env s t) (hwf : EnvWf env) : AapcsReturn env s t := by
  cases h with
  | take L m v width cu c he ht e => rw [e]; exact served_aapcs hwf he ht
  | opens L m v width cu rid he hr _ _ _ e => rw [e]; exact opened_aapcs hwf _ he hr

/-- **Serving is a right answer to every fault that the state may stand for.** -/
theorem Serves.result_with {P : HostLayout → GuestMem → Prop} [X64HostOracle.TablePolicy P]
    (take : ∀ k, TableOk (owned L k) m → P (owned L k) m)
    (flat : ∀ r n, TableOk (openAll L r n) m → P (openAll L r n) m)
    {t : ArmState} (h : Serves ver env s t) (hwf : EnvWf env) {v : UInt64} {width : Nat} {cu : BitVec 64} (he : FaultEntry ver env L m v width cu s) :
    FaultResult ver env L m v width cu s t P ∧ env.exitCode t = 0 := by
  cases h with
  | take L1 m1 v1 w1 cu1 c he1 ht1 e =>
    obtain ⟨ht, e1, e2⟩ := takes_transfer he1 ht1 he
    rw [e, ← e1, ← e2]
    exact served_result_with hwf he ht (take _)
  | opens L1 m1 v1 w1 cu1 rid he1 hr hw h1 h2 e =>
    obtain ⟨hl, -, -, hrw⟩ := flat_unique he1.mapped he.mapped
    have ev : v = v1 := UInt64.toBitVec_inj.mp (he.fvaddr.symm.trans he1.fvaddr)
    have ew : width = w1 := by
      have := congrArg BitVec.toNat (he.flen.symm.trans he1.flen)
      have h1 := he.width_le
      have h2 := he1.width_le
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hp := he1.width_pos
    have va : (getRegion m rid).vaddr = (getRegion m1 rid).vaddr := (he.mapped.flat_vaddr rid hr).trans (he1.mapped.flat_vaddr rid hr).symm
    subst ev ew
    rw [e]
    exact opened_result_with hwf he hr ((hrw rid hr (by omega)).trans hw) (hl rid).symm (by rw [va]; exact h1) (by rw [va, hl rid]; exact h2) (flat _ _)

theorem Serves.result {t : ArmState} (h : Serves ver env s t) (hwf : EnvWf env) {v : UInt64} {width : Nat} {cu : BitVec 64} (he : FaultEntry ver env L m v width cu s) :
    FaultResult ver env L m v width cu s t ∧ env.exitCode t = 0 :=
  h.result_with (fun _ t => t) (fun _ _ t => t) hwf he

#trjitt_verify_axioms Serves.result_with

/-- **A store the guest accepts can be served.** -/
theorem canTake_of_ok {v : UInt64} {width : Nat} {cu : BitVec 64} (he : FaultEntry ver env L m v width cu s) (hok : GuestStoreOk m v width) : CanTake ver env s := by
  rcases hok with ⟨rid, hr, hw, h1, h2⟩ | hext
  · exact ⟨_, .opens L m v width cu rid he hr hw h1 h2 rfl⟩
  · obtain ⟨c, hc⟩ := takes_of_ok he.mapped he.width_pos he.width_le hext
    exact ⟨_, .take L m v width cu c he hc rfl⟩

/-- **A host that serves every fault it can and refuses the rest**, for the default syscall handler. -/
def servingHost (ver : Version) (env : HostEnv) (hw : EnvWf env) (hmem : env.answers = true → MemSyscalls.BuiltinMem defaultSyscallHandler) :
    HostCallContract ver env defaultSyscallHandler where
  mem := hmem
  call s g t g' := g' = g ∧ (Serves ver env s t ∨ (¬ CanTake ver env s ∧ (refusingHost ver env hw hmem).call s g t g'))
  canServe s := ∀ L m v width cu, FaultEntry ver env L m v width cu s → GuestStoreOk m v width → CanTake ver env s
  aapcs := by
    rintro s g t g' ⟨_, h | ⟨_, h⟩⟩
    · exact h.aapcs hw
    · exact (refusingHost ver env hw hmem).aapcs h
  fault_sound := by
    rintro s g t g' L m v width cu ⟨hg, h | ⟨_, h⟩⟩ he
    · exact ⟨(h.result hw he).1, hg⟩
    · exact (refusingHost ver env hw hmem).fault_sound h he
  load_sound := by
    rintro s g t g' L m v width cu ⟨hg, h | ⟨_, h⟩⟩ he
    · obtain ⟨_, _, _, _, _, he1⟩ := h.fault
      exact absurd (he1.kind.symm.trans he.kind) (by decide)
    · exact (refusingHost ver env hw hmem).load_sound h he
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live := by
    rintro s g t g' L m v width cu ⟨hg, h | ⟨hno, _⟩⟩ he hok hs
    · exact (h.result hw he).2
    · exact absurd (hs _ _ _ _ _ he hok) hno
  sys_sound := by
    rintro s t g' L vm hash ⟨hg, h | ⟨_, h⟩⟩ he
    · obtain ⟨_, _, _, _, _, he1⟩ := h.fault
      exact absurd (he1.kind.symm.trans he.kind) (by decide)
    · exact (refusingHost ver env hw hmem).sys_sound h he
  returns := by
    intro s g h
    by_cases hc : CanTake ver env s
    · obtain ⟨t, ht⟩ := hc
      exact ⟨t, g, rfl, .inl ht⟩
    · obtain ⟨t, g', h⟩ := (refusingHost ver env hw hmem).returns h
      have hg : g' = g := h.2.2
      exact ⟨t, g', hg, .inr ⟨hc, h⟩⟩

/-- **The contract and the promise the store slots ask for are met together.** -/
theorem servingHost_serves (ver : Version) (env : HostEnv) (hw : EnvWf env) (hmem : env.answers = true → MemSyscalls.BuiltinMem defaultSyscallHandler) :
    ServesFaults (servingHost ver env hw hmem) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ he hok => canTake_of_ok he hok

/-- A call at a fault the guest accepts returns with exit code 0. -/
theorem servingHost_live {hw : EnvWf env} {hmem : env.answers = true → MemSyscalls.BuiltinMem defaultSyscallHandler} {v : UInt64} {width : Nat} {cu : BitVec 64}
    (he : FaultEntry ver env L m v width cu s) (hok : GuestStoreOk m v width) (g : HostSide) :
    ∃ t, (servingHost ver env hw hmem).call s g t g ∧ env.exitCode t = 0 := by
  obtain ⟨t, ht⟩ := canTake_of_ok he hok
  exact ⟨t, ⟨rfl, .inl ht⟩, (ht.result hw he).2⟩

#trjitt_verify_axioms served_result
#trjitt_verify_axioms opened_result
#trjitt_verify_axioms servingHost
#trjitt_verify_axioms servingHost_serves
#trjitt_verify_axioms servingHost_live

end Trjitt.Backend.Arm64SlowMem
