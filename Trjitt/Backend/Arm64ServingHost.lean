import Trjitt.Backend.Arm64StoreCall

/-!
# A host that serves ARM64 store faults

`servingHost` privatizes a pending copy-on-write entry in place: it marks the entry writable, clears
the fault fields and returns. It meets `HostCallContract` and `ServesFaults`, so the store helper's
theorems have an instance in which the callback path is taken and succeeds.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide GuestExtStoreOk ExtEntry Owner Apart span)

variable {ver : Version} {env : HostEnv} {L L' : HostLayout} {m m' : GuestMem} {s : ArmState}

/-- The flags of an entry once it is private: writable, no copy pending. -/
def ownedFlags (f : BitVec 32) : BitVec 32 := (f &&& ~~~3#32) ||| 1#32

theorem ownedFlags_low (f : BitVec 32) : ownedFlags f &&& 3 = 1 := by
  unfold ownedFlags
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, show (~~~3#32 &&& 3 : BitVec 32) = 0#32 by decide,
    BitVec.and_zero, BitVec.zero_or]
  decide

theorem ownedFlags_grow (f : BitVec 32) : ownedFlags f &&& 4 = f &&& 4 := by
  unfold ownedFlags
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, show (~~~3#32 &&& 4 : BitVec 32) = 4#32 by decide,
    show (1#32 &&& 4 : BitVec 32) = 0#32 by decide, BitVec.or_zero]
  rfl

/-- Entry `c` of the table takes the store once it is private. -/
structure Takes (L : HostLayout) (m : GuestMem) (v : UInt64) (width c : Nat) : Prop where
  lt    : c < m.extRegions.size
  write : (L.ext c).flags &&& 3 = 1 ∨ (L.ext c).flags &&& 3 = 2
  lo    : (L.ext c).vmAddr.toNat ≤ v.toNat
  hi    : v.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat

/-- A store the guest accepts has such an entry when no entry is growable. -/
theorem takes_of_ok (hm : GuestMapped ver env L m s) (hL : L.Fixed m) {v : UInt64} {width : Nat}
    (h : GuestExtStoreOk m v width) : ∃ c, Takes L m v width c := by
  obtain ⟨i, hi, hw, h1, h2⟩ := h
  have hr := hm.ext_rel i hi
  have e := ext_vm hm hi
  exact ⟨i, hi, hr.writable_iff.mp hw, by omega, by rw [hr.len_eq (hL i hi)]; omega⟩

/-- Two layouts of one state have the same table. -/
theorem table_unique (h : GuestMapped ver env L m s) (h' : GuestMapped ver env L' m' s) :
    L'.extPtr = L.extPtr ∧ m'.extRegions.size = m.extRegions.size ∧
      ∀ i, i < m.extRegions.size → L'.ext i = L.ext i := by
  have e1 : L'.extPtr = L.extPtr := h'.ext_ptr.symm.trans h.ext_ptr
  have c1 := h.owned_canon _ .table
  have c2 := h'.owned_canon _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at c1 c2
  dsimp only at c1 c2
  have e2 : m'.extRegions.size = m.extRegions.size := by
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
  | ext i hi => rw [(owned_ext L c i).2.1, (owned_ext L c i).2.2.1]; exact .ext i hi

/-- **Serving is sound.** The same guest memory is mapped, and entry `c` now takes the store. -/
theorem served_result (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : FaultEntry ver env L m v width cu s) (ht : Takes L m v width c) :
    FaultResult ver env L m v width cu s (servedState env L.extPtr c (L.ext c).flags s) ∧
      env.exitCode (servedState env L.extPtr c (L.ext c).flags s) = 0 := by
  have hm := he.mapped
  have hcc := hwf.ctx_canon
  have htc := hm.owned_canon _ .table
  have hts := (hm.owned_sep _ .table).1
  unfold HostSpan.canonicalLa48 la48UserLimit at hcc htc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hts
  unfold HostEnv.ctxSpan at hcc
  dsimp only at hcc htc hts
  have hlt := ht.lt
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
  have tabMem : ∀ d, d < 32 * m.extRegions.size → ¬ (32 * c + 24 ≤ d ∧ d < 32 * c + 28) →
      t.mem (L.extPtr + BitVec.ofNat 64 d) = s.mem (L.extPtr + BitVec.ofNat 64 d) := fun d h1 h2 =>
    mem _ (by unfold ServedArea; rw [add_toNat (by omega)]; omega)
  have tabRead : ∀ i j n, i < m.extRegions.size → j + n ≤ 32 → (i ≠ c ∨ j + n ≤ 24) →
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
    have hs := (hm.owned_sep _ (X64StoreFaultGuest.owns_span ho)).1
    have hc := hm.owned_canon _ (X64StoreFaultGuest.owns_span ho)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hs
    unfold HostSpan.disjoint at hd
    dsimp only at hs
    have ht1 : (span L m .table).base = L.extPtr := rfl
    have ht2 : (span L m .table).len = 32 * m.extRegions.size := rfl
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
        ext_rel := fun i hi => ?_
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
    · obtain ⟨o1, o2, o3, o4⟩ := owned_ext L c i
      have hr := hm.ext_rel i hi
      refine ⟨by rw [o1]; exact hr.vaddr_eq, ?_, by rw [o2]; exact hr.len_le, ?_, ?_, by rw [o2]; exact hr.tail_zero⟩
      · rw [o4]
        by_cases hc : i = c
        · subst hc
          rw [ite_eq_left rfl]
          exact ⟨fun _ => .inl (ownedFlags_low _), fun _ => hr.writable_iff.mpr ht.write⟩
        · rw [ite_eq_right hc]; exact hr.writable_iff
      · rw [o4, o2]
        by_cases hc : i = c
        · rw [ite_eq_left hc, ownedFlags_grow]; exact hr.len_eq
        · rw [ite_eq_right hc]; exact hr.len_eq
      · rw [o2, o3]
        exact fun k hk => (data (.ext i) hi (by intro h; cases h) k hk).trans (hr.synced k hk)
    · have hs : ∀ o, span (owned L c) m o = span L m o := by
        intro o
        cases o with
        | flat rid => rfl
        | table => rfl
        | ext i => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [(owned_ext L c i).2.1, (owned_ext L c i).2.2.1]
      intro o o' h1 h2 h3
      rw [hs, hs]; exact hm.apart o o' h1 h2 h3
  refine ⟨⟨(field 8 0x58 (by decide)).trans he.cu, fun x h1 h2 => mem x (by unfold ServedArea; omega), owned L c, rfl, hmap, fun hf i hi => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩,
    (field 4 0x60 (by decide)).trans he.exit0⟩
  · rw [(owned_ext L c i).2.2.2]
    split
    · rw [ownedFlags_grow]; exact hf i hi
    · exact hf i hi
  · obtain ⟨o1, o2, _, o4⟩ := owned_ext L c c
    exact ⟨c, ht.lt, by rw [o4, ite_eq_left rfl]; exact ownedFlags_low _, by rw [o1]; exact ht.lo, by rw [o1, o2]; exact ht.hi⟩
  · show read_mem_bytes 8 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0xF8) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x100) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x104) (by simp)

/-- The return conditions of the serving call. -/
theorem served_aapcs (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : FaultEntry ver env L m v width cu s) (ht : Takes L m v width c) :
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
  have hlt := ht.lt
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

/-- A fault this host can serve. -/
def CanTake (ver : Version) (env : HostEnv) (s : ArmState) : Prop :=
  ∃ L m v width cu c, FaultEntry ver env L m v width cu s ∧ Takes L m v width c

/-- What one state says about its fault does not depend on the layout it is read with. -/
theorem takes_transfer {v v' : UInt64} {width width' c : Nat} {cu cu' : BitVec 64}
    (h : FaultEntry ver env L m v width cu s) (ht : Takes L m v width c)
    (h' : FaultEntry ver env L' m' v' width' cu' s) :
    Takes L' m' v' width' c ∧ L'.extPtr = L.extPtr ∧ L'.ext c = L.ext c := by
  obtain ⟨e1, e2, e3⟩ := table_unique h.mapped h'.mapped
  have ev : v' = v := UInt64.toBitVec_inj.mp (h'.fvaddr.symm.trans h.fvaddr)
  have ew : width' = width := by
    have := congrArg BitVec.toNat (h'.flen.symm.trans h.flen)
    have h1 := h.width_lt
    have h2 := h'.width_lt
    simp only [BitVec.toNat_ofNat] at this
    omega
  have ec := e3 c ht.lt
  subst ev ew
  exact ⟨⟨by rw [e2]; exact ht.lt, by rw [ec]; exact ht.write, by rw [ec]; exact ht.lo, by rw [ec]; exact ht.hi⟩, e1, ec⟩

/-- **A host that serves every fault it can and refuses the rest**, for the default syscall handler. -/
def servingHost (ver : Version) (env : HostEnv) (hw : EnvWf env) (hmem : env.answers = true → MemSyscalls.BuiltinMem defaultSyscallHandler) :
    HostCallContract ver env defaultSyscallHandler where
  mem := hmem
  call s g t g' := g' = g ∧
    ((∃ L m v width cu c, FaultEntry ver env L m v width cu s ∧ Takes L m v width c ∧
        t = servedState env L.extPtr c (L.ext c).flags s) ∨
      (¬ CanTake ver env s ∧ (refusingHost ver env hw hmem).call s g t g'))
  canServe s := ∀ L m v width cu, FaultEntry ver env L m v width cu s → GuestExtStoreOk m v width → CanTake ver env s
  aapcs := by
    rintro s g t g' ⟨_, ⟨L, m, v, width, cu, c, he, ht, rfl⟩ | ⟨_, h⟩⟩
    · exact served_aapcs hw he ht
    · exact (refusingHost ver env hw hmem).aapcs h
  fault_sound := by
    rintro s g t g' L m v width cu ⟨hg, ⟨L1, m1, v1, w1, cu1, c, he1, ht1, rfl⟩ | ⟨_, h⟩⟩ he
    · obtain ⟨ht, e1, e2⟩ := takes_transfer he1 ht1 he
      rw [← e1, ← e2]
      exact ⟨(served_result hw he ht).1, hg⟩
    · exact (refusingHost ver env hw hmem).fault_sound h he
  fault_live := by
    rintro s g t g' L m v width cu ⟨hg, ⟨L1, m1, v1, w1, cu1, c, he1, ht1, rfl⟩ | ⟨hno, _⟩⟩ he hok hs
    · obtain ⟨ht, e1, e2⟩ := takes_transfer he1 ht1 he
      rw [← e1, ← e2]
      exact (served_result hw he ht).2
    · exact absurd (hs _ _ _ _ _ he hok) hno
  sys_sound := by
    rintro s t g' L vm hash ⟨hg, ⟨L1, m1, v1, w1, cu1, c, he1, _⟩ | ⟨_, h⟩⟩ he
    · have := he1.kind.symm.trans he.kind
      exact absurd this (by decide)
    · exact (refusingHost ver env hw hmem).sys_sound h he
  returns := by
    intro s g h
    by_cases hc : CanTake ver env s
    · obtain ⟨L, m, v, width, cu, c, he, ht⟩ := hc
      exact ⟨_, g, rfl, .inl ⟨L, m, v, width, cu, c, he, ht, rfl⟩⟩
    · obtain ⟨t, g', h⟩ := (refusingHost ver env hw hmem).returns h
      have hg : g' = g := h.2.2
      exact ⟨t, g', hg, .inr ⟨hc, h⟩⟩

/-- **The contract and the promise the store slots ask for are met together.** -/
theorem servingHost_serves (ver : Version) (env : HostEnv) (hw : EnvWf env) (hmem : env.answers = true → MemSyscalls.BuiltinMem defaultSyscallHandler) :
    ServesFaults (servingHost ver env hw hmem) := by
  intro L m v width cu u hL he L' m' v' width' cu' he' hok
  obtain ⟨_, e2, e3⟩ := table_unique he.mapped he'.mapped
  obtain ⟨c, hc⟩ := takes_of_ok he'.mapped (fun i hi => by rw [e3 i (by omega)]; exact hL i (by omega)) hok
  exact ⟨L', m', v', width', cu', c, he', hc⟩

/-- A call at a fault the guest accepts returns with exit code 0. -/
theorem servingHost_live {hw : EnvWf env} {hmem : env.answers = true → MemSyscalls.BuiltinMem defaultSyscallHandler} {v : UInt64} {width : Nat} {cu : BitVec 64} (hL : L.Fixed m)
    (he : FaultEntry ver env L m v width cu s) (hok : GuestExtStoreOk m v width) (g : HostSide) :
    ∃ t, (servingHost ver env hw hmem).call s g t g ∧ env.exitCode t = 0 := by
  obtain ⟨c, hc⟩ := takes_of_ok he.mapped hL hok
  exact ⟨_, ⟨rfl, .inl ⟨L, m, v, width, cu, c, he, hc, rfl⟩⟩, (served_result hw he hc).2⟩

#trjitt_verify_axioms served_result
#trjitt_verify_axioms servingHost
#trjitt_verify_axioms servingHost_serves
#trjitt_verify_axioms servingHost_live

end Trjitt.Backend.Arm64SlowMem
