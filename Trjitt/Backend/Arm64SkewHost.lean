-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewPatch
import Trjitt.Backend.Arm64ServingHost

/-! A host for the ARM load helper that implements a real length update.
It opens the candidate to its full readable extent. This instance aborts
system calls and refuses stores, so its use is confined to load proofs. -/
namespace Trjitt.Backend.Arm64SlowMem.LazyReader
open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide GuestLoadOk ExtEntry Owner span SkewTableOk Capacity Opens)

variable {ver : Version} {env : HostEnv} {L L' : HostLayout} {m m' : GuestMem} {s : ArmState} {C : Capacity}

theorem table_unique (h : GuestMapped ver env L m s (SkewTableOk C)) (h' : GuestMapped ver env L' m' s (SkewTableOk C)) :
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

def servedState (env : HostEnv) (tab : BitVec 64) (c : Nat) (len : BitVec 64) (s : ArmState) : ArmState :=
  w .PC (r (.GPR 30#5) s)
    (write_mem_bytes 8 (BitVec.ofNat 64 (tab.toNat + 32 * c + 8)) (len)
      (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32
        (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32
          (write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s))))

/-- The bytes serving writes. -/
def ServedArea (C T c a : Nat) : Prop := (C + 0xF8 ≤ a ∧ a < C + 0x108) ∨ (T + 32 * c + 8 ≤ a ∧ a < T + 32 * c + 16)

theorem served_mem (hC : env.ctx.toNat + 0x118 ≤ 2 ^ 64) {tab : BitVec 64} {c : Nat} {len : BitVec 64}
    (hT : tab.toNat + 32 * c + 32 ≤ 2 ^ 64) (hsep : env.ctx.toNat + 0x118 ≤ tab.toNat ∨ tab.toNat + 32 * c + 32 ≤ env.ctx.toNat) :
    Cells (servedState env tab c len s)
        [⟨BitVec.ofNat 64 (tab.toNat + 32 * c + 8), tab.toNat + 32 * c + 8, 8, len⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0x104), env.ctx.toNat + 0x104, 4, 0#32⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0x100), env.ctx.toNat + 0x100, 4, 0#32⟩,
         ⟨BitVec.ofNat 64 (env.ctx.toNat + 0xF8), env.ctx.toNat + 0xF8, 8, 0#64⟩] ∧
      ∀ x : BitVec 64, ¬ ServedArea env.ctx.toNat tab.toNat c x.toNat → (servedState env tab c len s).mem x = s.mem x := by
  obtain ⟨l1, m1⟩ := Track.store (P := ServedArea env.ctx.toNat tab.toNat c) (Cells.nil s) (fun _ _ => rfl)
    (t := write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s) rfl (env.ctx.toNat + 0xF8) rfl
    (by omega) (by simp) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l2, m2⟩ := Track.store l1 m1 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32 _) rfl
    (env.ctx.toNat + 0x100) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l3, m3⟩ := Track.store l2 m2 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32 _) rfl
    (env.ctx.toNat + 0x104) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l4, m4⟩ := Track.store l3 m3
    (t := write_mem_bytes 8 (BitVec.ofNat 64 (tab.toNat + 32 * c + 8)) len _) rfl
    (tab.toNat + 32 * c + 8) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (by omega))
  have e : (servedState env tab c len s).mem = _ := ArmState.mem_w_eq_mem _ _ _
  exact ⟨l4.keep e, fun x hx => (congrFun e x).trans (m4 x hx)⟩

theorem patched {c : Nat} {t : ArmState} (hwf : EnvWf env)
    (hm : GuestMapped ver env L m s (SkewTableOk C)) (hlt : c < L.count)
    (cell : read_mem_bytes 8 (BitVec.ofNat 64 (L.extPtr.toNat + 32*c + 8)) t = ((L.ext c).reveal C).len)
    (mem : ∀ x : BitVec 64, ¬ ServedArea env.ctx.toNat L.extPtr.toNat c x.toNat → t.mem x = s.mem x) :
    GuestMapped ver env (L.openRow C c) m t (SkewTableOk C) := by
  have hcc := hwf.ctx_canon
  have htc := hm.owned_canon _ .table
  have hts := (hm.owned_sep _ .table).1
  unfold HostSpan.canonicalLa48 la48UserLimit at hcc htc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hts
  unfold HostEnv.ctxSpan at hcc
  dsimp only at hcc htc hts
  have ctxMem : ∀ d, d < 0xF8 ∨ (0x108 ≤ d ∧ d < 0x118) → t.mem (env.ctx + BitVec.ofNat 64 d) = s.mem (env.ctx + BitVec.ofNat 64 d) :=
    fun d hd => mem _ (by unfold ServedArea; rw [hwf.ctx_add (by omega)]; omega)
  have field : ∀ (n off : Nat), off + n ≤ 0xF8 ∨ (0x108 ≤ off ∧ off + n ≤ 0x118) →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) t = read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) s :=
    fun n off h => read_congr (by omega) (fun k hk => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctxMem _ (by omega))
  -- the table outside the one length word
  have tabMem : ∀ d, d < 32 * L.count → ¬ (32 * c + 8 ≤ d ∧ d < 32 * c + 16) →
      t.mem (L.extPtr + BitVec.ofNat 64 d) = s.mem (L.extPtr + BitVec.ofNat 64 d) := fun d h1 h2 =>
    mem _ (by unfold ServedArea; rw [add_toNat (by omega)]; omega)
  have tabRead : ∀ i j n, i < L.count → j + n ≤ 32 → (i ≠ c ∨ j + n ≤ 8 ∨ 16 ≤ j) →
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
  have hmap : GuestMapped ver env (L.openRow C c) m t (SkewTableOk C) := by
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
        ext_ok := hm.ext_ok.openRow c
        ext_sync := fun i k hi hk => (data (.ext i) hi (by intro h; cases h) k hk).trans (hm.ext_sync i k hi hk)
        owned_canon := fun sp h => hm.owned_canon sp (HostLayout.openRow_owns h)
        owned_sep := fun sp h => hm.owned_sep sp (HostLayout.openRow_owns h)
        owned_code := fun sp h => hm.owned_code sp (HostLayout.openRow_owns h)
        owned_nonnull := fun sp h => hm.owned_nonnull sp (HostLayout.openRow_owns h)
        apart := ?_ }
    · have h0 := hm.rodata_vaddr
      split
      · rename_i hv; simpa [hv] using h0
      · rename_i hv
        rw [show env.field64 t 0xA8 = env.field64 s 0xA8 from field 8 0xA8 (by decide)]
        simpa [hv] using h0
    · obtain ⟨a1, a2, a3, a4⟩ := hm.ext_at i hi
      have h0 := tabRead i 0 8 hi (by omega) (.inr (.inl (by omega)))
      simp only [BitVec.add_zero] at h0
      refine ⟨h0.trans a1, ?_, (tabRead i 16 8 hi (by omega) (.inr (.inr (by omega)))).trans a3,
        (tabRead i 24 4 hi (by omega) (.inr (.inr (by omega)))).trans a4⟩
      change read_mem_bytes 8 (L.extPtr + BitVec.ofNat 64 (32 * i) + 8#64) t =
        if i = c then ((L.ext i).reveal C).len else (L.ext i).len
      split
      · next eq =>
          subst c
          have ea : L.extPtr + BitVec.ofNat 64 (32 * i) + 8#64 =
              BitVec.ofNat 64 (L.extPtr.toNat + 32 * i + 8) := by
            rw [show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat,
              BitVec.setWidth_eq]
          rw [ea]
          exact cell
      · next ne => exact (tabRead i 8 8 hi (by omega) (.inl ne)).trans a2
    · have hs : ∀ o, span (L.openRow C c) m o = span L m o := by
        intro o
        cases o <;> rfl
      intro o o' h1 h2 h3
      rw [hs, hs]; exact hm.apart o o' h1 h2 h3
  exact hmap

#trjitt_verify_axioms patched

theorem served_result (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : LoadFaultEntry ver env L m v width cu s (SkewTableOk C)) (ht : Opens C L v width c) :
    LoadFaultResult ver env L m v width cu s (servedState env L.extPtr c ((L.ext c).reveal C).len s) (SkewTableOk C) ∧
      env.exitCode (servedState env L.extPtr c ((L.ext c).reveal C).len s) = 0 := by
  have hm := he.mapped
  have hcc := hwf.ctx_canon
  have htc := hm.owned_canon _ .table
  have hts := (hm.owned_sep _ .table).1
  unfold HostSpan.canonicalLa48 la48UserLimit at hcc htc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hts
  unfold HostEnv.ctxSpan at hcc
  dsimp only at hcc htc hts
  have hlt := ht.cand.lt
  obtain ⟨cells, mem⟩ := served_mem (s := s) (env := env) (tab := L.extPtr) (c := c) (len := ((L.ext c).reveal C).len)
    (by omega) (by omega) (by omega)
  generalize servedState env L.extPtr c ((L.ext c).reveal C).len s = t at cells mem ⊢
  have ctxAt : ∀ d, env.ctx + BitVec.ofNat 64 d = BitVec.ofNat 64 (env.ctx.toNat + d) := fun d => by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ctxMem : ∀ d, d < 0xF8 ∨ (0x108 ≤ d ∧ d < 0x118) → t.mem (env.ctx + BitVec.ofNat 64 d) = s.mem (env.ctx + BitVec.ofNat 64 d) :=
    fun d hd => mem _ (by unfold ServedArea; rw [hwf.ctx_add (by omega)]; omega)
  have field : ∀ (n off : Nat), off + n ≤ 0xF8 ∨ (0x108 ≤ off ∧ off + n ≤ 0x118) →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) t = read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) s :=
    fun n off h => read_congr (by omega) (fun k hk => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctxMem _ (by omega))
  have hmap := patched (t := t) hwf hm hlt
    (cells.get (lo := L.extPtr.toNat + 32*c + 8) (List.mem_cons_self ..)) mem
  have exit := (field 4 0x60 (by decide)).trans he.exit0
  refine ⟨⟨(field 8 0x58 (by decide)).trans he.cu, fun x h1 h2 => mem x (by unfold ServedArea; omega),
    L.openRow C c, rfl, hmap, fun _ => ⟨ht.hit m, L.openRow_wider C c, ?_, ?_, ?_⟩, fun ne => (ne exit).elim⟩, exit⟩
  · show read_mem_bytes 8 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0xF8) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x100) (by simp)
  · show read_mem_bytes 4 _ t = _
    rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x104) (by simp)

theorem served_aapcs (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : LoadFaultEntry ver env L m v width cu s (SkewTableOk C)) (ht : Opens C L v width c) :
    AapcsReturn env s (servedState env L.extPtr c ((L.ext c).reveal C).len s) := by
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
  obtain ⟨_, mem⟩ := served_mem (s := s) (env := env) (tab := L.extPtr) (c := c) (len := ((L.ext c).reveal C).len)
    (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, fun i _ _ => ?_, ?_, ?_, fun a h1 h2 => mem a (by unfold ServedArea; omega),
    fun h => h.congr hwf (fun x hx => mem x (by
      have h1 := hwf.ready_apart hx
      have h2 := hm.owned_code _ .table
      unfold HostSpan.disjoint at h2
      unfold ReadyByte at hx
      dsimp only at h2
      unfold ServedArea; omega))⟩
  · unfold servedState; rw [r_of_w_same]
  · unfold servedState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]
  · unfold servedState; rw [r_of_w_different (by simp)]; simp only [r_of_write_mem_bytes]
  · unfold servedState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]; exact he.abi.err
  · unfold servedState; simp only [w_program, write_mem_bytes_program]

theorem refuse_mapped {ver : Version} {env : HostEnv} (hw : EnvWf env) {L : HostLayout}
    {m : GuestMem} {s : ArmState} (hm : GuestMapped ver env L m s (SkewTableOk C)) :
    GuestMapped ver env L m (refuseState env s) (SkewTableOk C) := by
  refine hm.frame (fun sp hsp a h1 h2 => refuse_mem hw s ?_) (fun i hi => refuse_mem hw s ?_)
  · have hd := (hm.owned_sep sp hsp).1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    omega
  · rw [hw.ctx_add (by omega)]
    omega

/-- The relation tests the request against the materializable table. -/
def CanOpen (C : Capacity) (ver : Version) (env : HostEnv) (s : ArmState) : Prop :=
  ∃ L m v n cu k, LoadFaultEntry ver env L m v n cu s (SkewTableOk C) ∧ Opens C L v n k

theorem open_all (hw : EnvWf env) (can : CanOpen C ver env s) :
    ∃ t, AapcsReturn env s t ∧ env.exitCode t = 0 ∧
      ∀ L m v n cu, LoadFaultEntry ver env L m v n cu s (SkewTableOk C) →
        LoadFaultResult ver env L m v n cu s t (SkewTableOk C) := by
  obtain ⟨L, m, v, n, cu, c, h, o⟩ := can
  refine ⟨_, served_aapcs hw h o, (served_result hw h o).2, ?_⟩
  intro L' m' v' n' cu' h'
  obtain ⟨ptr, count, rows⟩ := table_unique h.mapped h'.mapped
  have ev := UInt64.toBitVec_inj.mp (h'.fvaddr.symm.trans h.fvaddr)
  have en : n' = n := by
    have := congrArg BitVec.toNat (h'.flen.symm.trans h.flen)
    have := h.width_lt
    have := h'.width_lt
    simp only [BitVec.toNat_ofNat] at *
    omega
  subst v' n'
  have ret := (served_result hw h' (o.transfer count rows)).1
  rw [ptr, rows c o.cand.lt] at ret
  exact ret

def reader (C : Capacity) (ver : Version) (env : HostEnv) (hw : EnvWf env)
    (hmem : env.answers = true → Trjitt.Backend.MemSyscalls.BuiltinMem defaultSyscallHandler) :
    HostCallContract ver env defaultSyscallHandler (SkewTableOk C) where
  mem := hmem
  canServe _ := False
  call s g t g' := AapcsReturn env s t ∧ g' = g ∧
    ((CanOpen C ver env s ∧ env.exitCode t = 0 ∧
       ∀ L m v n cu, LoadFaultEntry ver env L m v n cu s (SkewTableOk C) →
         LoadFaultResult ver env L m v n cu s t (SkewTableOk C)) ∨
     (¬ CanOpen C ver env s ∧ t = refuseState env s))
  aapcs h := h.1
  load_live := by
    rintro s g t g' L m v n cu ⟨_, _, ⟨_, live, _⟩ | ⟨no, _⟩⟩ he ok
    · exact live
    · obtain ⟨k, o⟩ := he.mapped.ext_ok.opens he.missed ok
      exact (no ⟨_, _, _, _, _, k, he, o⟩).elim
  fault_live := fun _ _ _ h => h.elim
  load_sound := by
    rintro s g t g' L m v n cu ⟨_, hg, ⟨_, _, res⟩ | ⟨_, rfl⟩⟩ he
    · exact ⟨res _ _ _ _ _ he, hg⟩
    · refine ⟨⟨(refuse_field64 hw _ (by decide)).trans he.cu, fun x _ h => refuse_mem hw _ (.inl (by omega)),
        _, rfl, refuse_mapped hw he.mapped, fun h0 => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, hg⟩
      rw [refuse_exit hw] at h0
      exact absurd h0 (by decide)
  fault_sound := by
    rintro s g t g' L m v n cu ⟨_, hg, ⟨⟨_, _, _, _, _, _, e, _⟩, _⟩ | ⟨_, rfl⟩⟩ he
    · exact absurd (e.kind.symm.trans he.kind) (by decide)
    · refine ⟨⟨(refuse_field64 hw _ (by decide)).trans he.cu, fun x _ h => refuse_mem hw _ (.inl (by omega)),
        _, rfl, refuse_mapped hw he.mapped, fun h0 => ?_, fun _ => rfl⟩, hg⟩
      rw [refuse_exit hw] at h0
      exact absurd h0 (by decide)
  sys_sound := by
    rintro s t g' L vm h ⟨_, _, ⟨⟨_, _, _, _, _, _, e, _⟩, _⟩ | ⟨_, rfl⟩⟩ he
    · exact absurd (e.kind.symm.trans he.kind) (by decide)
    · refine ⟨⟨?_, fun h => absurd rfl h, ⟨fun i hi => ?_, ?_⟩, _, refuse_mapped hw he.mapped⟩,
        fun _ h => nomatch h⟩
      · rw [refuse_exit hw]; decide
      · exact (refuse_field64 hw _ (by omega)).trans (he.holds.1 i hi)
      · exact (refuse_field64 hw _ (by decide)).trans he.holds.2
  returns := by
    intro s g h
    by_cases can : CanOpen C ver env s
    · obtain ⟨t, ret, live, res⟩ := open_all hw can
      exact ⟨t, g, ret, rfl, .inl ⟨can, live, res⟩⟩
    · have abi : CallAbi env s := by
        rcases h with (⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩) | ⟨_, _, _, he, _⟩ <;> exact he.abi
      exact ⟨_, g, refuse_aapcs hw abi, rfl, .inr ⟨can, rfl⟩⟩

#trjitt_verify_axioms reader
end Trjitt.Backend.Arm64SlowMem.LazyReader
