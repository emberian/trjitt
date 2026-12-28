-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewPatch
import Trjitt.Backend.X64ServingHost

/-! A load-serving x86 host. Like the ARM reader this implements an actual
eight-byte length update. It does not grant new write permissions. -/
namespace Trjitt.Backend.X64ServingHost.LazyReader
open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault

variable {ver : Version} {env : HostEnv} {feat : Features} {L L' : HostLayout} {m m' : GuestMem} {s : State} {C : Capacity}

/-- A direct writer would also need permission on the new bytes. This
reader materializes read-only or CoW rows, keeping direct writers as is. -/
structure ReadMap (C : Capacity) (L : HostLayout) (m : GuestMem) : Prop where
  skew : SkewTableOk C L m
  direct : ∀ k, k < L.count → (L.ext k).flags &&& 3 = 1 → ((L.ext k).reveal C).len = (L.ext k).len

instance (cap : Capacity) : ReadableTable (ReadMap cap) where
  home h := h.skew.home
  piece h := h.skew.piece
  mono h := h.skew.logical.mono
  covers h := h.skew.covers

instance (cap : Capacity) : TablePolicy (ReadMap cap) where
  opened h := h.skew.logical.opened
  store h R _ _ h1 h8 ok closed := h.skew.store_candidate R h1 h8 ok closed
  congr h s := ⟨h.skew.congr s, h.direct⟩

theorem ReadMap.openRow (h : ReadMap C L m) (c : Nat) : ReadMap C (L.openRow C c) m := by
  refine ⟨h.skew.openRow c, fun k hk f => ?_⟩
  have d := h.direct k hk f
  have e : (L.openRow C c).ext k = L.ext k := by simp [HostLayout.openRow, d]
  rw [e]; exact d

theorem table_unique {ver : Version} {feat : Features} {env : HostEnv} {L L' : HostLayout}
    {m m' : GuestMem} {s : State} (h : GuestMapped ver feat env L m s (ReadMap C))
    (h' : GuestMapped ver feat env L' m' s (ReadMap C)) : L'.extPtr = L.extPtr ∧ L'.count = L.count ∧ ∀ k, k < L.count → L'.ext k = L.ext k := by
  have hp : L'.extPtr = L.extPtr := h'.ext_ptr.symm.trans h.ext_ptr
  have hn : L'.count = L.count := by
    have e := congrArg BitVec.toNat (h'.ext_count.symm.trans h.ext_count)
    have b := h.owned_canon _ .table
    have b' := h'.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at b b'
    dsimp only at b b'
    simp only [BitVec.toNat_ofNat] at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  have he : ∀ k, k < L.count → L'.ext k = L.ext k := by
    intro i hi
    obtain ⟨a1, a2, a3, a4⟩ := h.ext_at i hi
    obtain ⟨b1, b2, b3, b4⟩ := h'.ext_at i (by omega)
    rw [hp] at b1 b2 b3 b4
    have e1 := b1.symm.trans a1
    have e2 := b2.symm.trans a2
    have e3 := b3.symm.trans a3
    have e4 := b4.symm.trans a4
    cases hx : L'.ext i
    cases hy : L.ext i
    simp only [hx, hy] at e1 e2 e3 e4
    subst e1 e2 e3 e4
    rfl
  exact ⟨hp, hn, he⟩

def patch (C : Capacity) (L : HostLayout) (c : Nat) (s : State) :=
  writeBytes s.proc.mm.mem (L.extPtr.add (32*c+8)) (toBytesLE ((L.ext c).reveal C).len 8)

theorem patched (hm : GuestMapped ver feat env L m s (ReadMap C)) (henv : EnvOk feat env s)
    {c : Nat} (hc : c < L.count) :
    Quiet env s (patch C L c s) ∧
    GuestMapped ver feat env (L.openRow C c) m (s.withMem (patch C L c s)) (ReadMap C) := by
  have ht := hm.owned_canon _ .table
  have ⟨htc, hts, hti⟩ := hm.owned_sep _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at ht
  unfold HostSpan.disjoint HostEnv.ctxSpan at htc
  unfold HostSpan.disjoint at hts hti
  dsimp only at ht htc hts hti
  have hat : (L.extPtr.add (32*c+8)).toNat = L.extPtr.toNat + (32*c+8) := add_toNat (by omega)
  have len : (toBytesLE ((L.ext c).reveal C).len 8).length = 8 := zellicX86_toBytesLE_length _ _
  have other : ∀ x : Addr, ¬ (L.extPtr.toNat + 32*c+8 ≤ x.toNat ∧ x.toNat < L.extPtr.toNat + 32*c+16) →
      (patch C L c s).readByte x = s.proc.mm.mem.readByte x :=
    fun x h => write_other henv.noalias (by rw [len]; omega) (by rw [len]; omega)
  have hq : Quiet env s (patch C L c s) :=
    ⟨(SameMap.refl henv.noalias).write _ _, fun x h1 h2 _ => other x (by omega),
      fun x h1 h2 => other x (by omega), fun x h1 h2 => other x (by omega)⟩
  refine ⟨hq, ?_⟩
  have hpk : (s.withMem (patch C L c s)).cpu.pkru = s.cpu.pkru := rfl
  have hchk := hq.same.check
  have top := ctx_top henv
  have fld : ∀ o, o + 8 ≤ 0x918 → env.field64 (patch C L c s) o = env.field64 s.proc.mm.mem o := by
    intro o ho
    refine rd64_congr fun k hk => ?_
    rw [addr_add_add]
    exact other _ (by rw [add_toNat (by omega)]; omega)
  have hown : ∀ o : Owner, o.Valid m → o ≠ .table → ∀ j, j < (span L m o).len →
      (patch C L c s).readByte (Addr.add (span L m o).base j) = s.proc.mm.mem.readByte (Addr.add (span L m o).base j) := by
    intro o ho ne j hj
    have hd := hm.apart o .table ho trivial ne
    have e := span_add_toNat (hm.owned_canon _ (owns_of_valid ho)) (Nat.le_of_lt hj)
    unfold HostSpan.disjoint at hd
    rw [show span L m .table = ⟨L.extPtr, 32*L.count⟩ from rfl] at hd
    dsimp only at hd
    exact other _ (by omega)
  have htab : ∀ i, i < L.count → ∀ j, j < 32 → (i ≠ c ∨ j < 8 ∨ 16 ≤ j) →
      (patch C L c s).readByte (L.extPtr.add (32*i+j)) = s.proc.mm.mem.readByte (L.extPtr.add (32*i+j)) :=
    fun i hi j hj ne => other _ (by rw [add_toNat (by omega)]; omega)
  have new : rd64 (patch C L c s) (L.extPtr.add (32*c+8)) = ((L.ext c).reveal C).len := by
    unfold rd64 patch
    rw [readBytes_writeBytes_self _ _ _ len henv.noalias (by omega) (fun k hk => by
      rw [addr_add_add]
      exact x86_mapped_of_check_none (hm.owned_read _ .table (32*c+8+k) (by show _ < 32*L.count; omega)).2)]
    exact zellicX86_ofBytesLE_toBytesLE_64 _
  have hsp : ∀ o, span (L.openRow C c) m o = span L m o := fun o => by cases o <;> rfl
  exact
    { flat_vaddr := hm.flat_vaddr
      flat_size := hm.flat_size
      rodata_vaddr := by
        have h0 := hm.rodata_vaddr
        by_cases hv : ver.lowerRodataVaddr = true
        · rw [ite_eq_left hv] at h0 ⊢; exact h0
        · rw [ite_eq_right hv] at h0 ⊢; exact (fld 0xA8 (by omega)).trans h0
      rodata_ro := hm.rodata_ro
      rodata_nowrap := hm.rodata_nowrap
      rodata_low := hm.rodata_low
      rodata_size := hm.rodata_size
      leave := fun e => hm.leave ((fld 0xC0 (by omega)).symm.trans e)
      flat_ptr := fun r => (fld _ (by cases r <;> decide)).trans (hm.flat_ptr r)
      flat_len := fun r => (fld _ (by cases r <;> decide)).trans (hm.flat_len r)
      flat_wptr := fun r hr => (fld _ (by cases r <;> decide)).trans (hm.flat_wptr r hr)
      flat_wlen := fun r hr => (fld _ (by cases r <;> decide)).trans (hm.flat_wlen r hr)
      flat_sync := fun r k hk => (hown (.flat r) trivial (by simp) k hk).trans (hm.flat_sync r k hk)
      flat_write := fun r h => spanPerm_frame hpk hchk (hm.flat_write r h)
      ext_count := (fld 0x110 (by omega)).trans hm.ext_count
      ext_ptr := (fld 0x108 (by omega)).trans hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := fun i hi => by
        obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi
        refine ⟨?_, ?_, ?_, ?_⟩
        · refine Eq.trans (rd64_congr fun k hk => ?_) h1
          rw [addr_add_add]; exact htab i hi k (by omega) (by omega)
        · change rd64 (patch C L c s) ((L.extPtr.add (32*i)).add 8) =
            if i = c then ((L.ext i).reveal C).len else (L.ext i).len
          split
          · next e => subst i; rw [addr_add_add]; exact new
          · next ne =>
              refine Eq.trans (rd64_congr fun k hk => ?_) h2
              rw [addr_add_add, addr_add_add]; exact htab i hi (8+k) (by omega) (.inl ne)
        · refine Eq.trans (rd64_congr fun k hk => ?_) h3
          rw [addr_add_add, addr_add_add]; exact htab i hi (16+k) (by omega) (by omega)
        · refine Eq.trans (rd32_congr fun k hk => ?_) h4
          rw [addr_add_add, addr_add_add]; exact htab i hi (24+k) (by omega) (by omega)
      ext_ok := hm.ext_ok.openRow c
      ext_write := fun k hk h => by
        have eq : (L.openRow C c).ext k = L.ext k := by simp [HostLayout.openRow, hm.ext_ok.direct k hk h]
        rw [eq]
        exact spanPerm_frame hpk hchk (hm.ext_write k hk h)
      ext_sync := fun i hi k hk => (hown (.ext i) hi (by simp) k hk).trans (hm.ext_sync i hi k hk)
      ext_sorted := hm.ext_sorted
      ext_nowrap := hm.ext_nowrap
      ext_flat_disj := hm.ext_flat_disj
      owned_canon := fun sp h => hm.owned_canon sp (HostLayout.openRow_owns h)
      owned_read := fun sp h => spanPerm_frame hpk hchk (hm.owned_read sp (HostLayout.openRow_owns h))
      owned_sep := fun sp h => hm.owned_sep sp (HostLayout.openRow_owns h)
      owned_nonnull := fun sp h => hm.owned_nonnull sp (HostLayout.openRow_owns h)
      apart := fun o o' h1 h2 hne => by rw [hsp, hsp]; exact hm.apart o o' h1 h2 hne }

theorem finished {mem : ZellicX86.Memory} {ver : Version} {L : HostLayout} {m : GuestMem} (henv : EnvOk feat env s)
    (h : SameMap s.proc.mm.mem mem) (hm : GuestMapped ver feat env L m (s.withMem mem) (ReadMap C)) :
    GuestMapped ver feat env L m (doneState env s mem) (ReadMap C) := by
  have henv' : EnvOk feat env (s.withMem mem) := SameMap.envOk henv rfl h
  refine hm.frame henv' rfl ?_ ?_
  · intro feat' pkru acc a
    exact ((done_same h).check feat' pkru acc a).trans (h.check feat' pkru acc a).symm
  · intro a ha
    exact done_readByte henv h a (mappedBytes_not_scratch hm henv' ha).2.1


theorem served_result {v : UInt64} {n c : Nat} {cu : BitVec 64}
    (he : LoadFaultEntry ver feat env L m v n cu s (ReadMap C)) (o : Opens C L v n c) :
    LoadFaultResult ver feat env L m v n cu s (doneState env s (patch C L c s)) (ReadMap C) ∧
      SysVReturn feat env s (doneState env s (patch C L c s)) ∧
      env.exitCode (doneState env s (patch C L c s)).proc.mm.mem = 0 := by
  obtain ⟨hq, hm⟩ := patched he.mapped he.env_ok o.cand.lt
  have exit := (done_exitCode he.env_ok hq).trans he.exit0
  refine ⟨⟨(done_field64 he.env_ok hq 0x58 (by decide)).trans he.cu,
    fun i hi => done_field64 he.env_ok hq (8*i) (by omega), L.openRow C c, rfl,
    finished he.env_ok hq.same hm, ?_, fun _ => ⟨o.hit m, L.openRow_wider C c, done_fields he.env_ok hq.same⟩,
    fun ne => (ne exit).elim⟩, done_sysv he.env_ok he.abi hq, exit⟩
  intro sv
  have u : (L.openRow C c).Servable feat env m s := by
    obtain ⟨sp, h1, h2⟩ := sv
    refine ⟨sp, fun i hi hp => ?_, h2⟩
    obtain ⟨e1,e2,e3,e4,e5,e6,e7⟩ := h1 i hi hp
    exact ⟨e1,e2,e3,e4,e5,e6,fun _ h => e7 _ (HostLayout.openRow_owns h)⟩
  exact u.frame rfl (done_same hq.same).check (fun _ => rfl) rfl

/-- The relation tests the request against the materializable table. -/
def CanOpen (C : Capacity) (feat : Features) (ver : Version) (env : HostEnv) (s : State) : Prop :=
  ∃ L m v n cu k, LoadFaultEntry ver feat env L m v n cu s (ReadMap C) ∧ Opens C L v n k

theorem open_all (can : CanOpen C feat ver env s) :
    ∃ t, SysVReturn feat env s t ∧ env.exitCode t.proc.mm.mem = 0 ∧
      ∀ L m v n cu, LoadFaultEntry ver feat env L m v n cu s (ReadMap C) →
        LoadFaultResult ver feat env L m v n cu s t (ReadMap C) := by
  obtain ⟨L, m, v, n, cu, c, h, o⟩ := can
  refine ⟨_, (served_result h o).2.1, (served_result h o).2.2, ?_⟩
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
  have ret := (served_result h' (o.transfer count rows)).1
  unfold patch at ret
  rw [ptr, rows c o.cand.lt] at ret
  exact ret

theorem refuse_map {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} (henv : EnvOk feat env s) (hm : GuestMapped ver feat env L m s (ReadMap C)) :
    GuestMapped ver feat env L m (refuseState env s) (ReadMap C) :=
  hm.frame henv rfl (refuseState_check henv) (fun a ha => by
    have h := (mappedBytes_not_scratch hm henv ha).1
    exact refuseState_readByte henv a (by omega))


def reader (C : Capacity) (ver : Version) (prof : Profile) (env : HostEnv) :
    HostCallContract ver prof env defaultSyscallHandler (ReadMap C) where
  canServe _ := False
  call s g t g' := SysVReturn prof.feat env s t ∧ g' = g ∧
    ((CanOpen C prof.feat ver env s ∧ env.exitCode t.proc.mm.mem = 0 ∧
       ∀ L m v n cu, LoadFaultEntry ver prof.feat env L m v n cu s (ReadMap C) →
         LoadFaultResult ver prof.feat env L m v n cu s t (ReadMap C)) ∨
     (¬ CanOpen C prof.feat ver env s ∧ t = refuseState env s))
  sysv h := h.1
  load_live := by
    rintro s g t g' L m v n cu ⟨_, _, ⟨_, live, _⟩ | ⟨no, _⟩⟩ he ok
    · exact live
    · obtain ⟨k, o⟩ := he.mapped.ext_ok.skew.opens he.missed ok
      exact (no ⟨_, _, _, _, _, k, he, o⟩).elim
  fault_live := fun _ _ _ h => h.elim
  load_sound := by
    rintro s g t g' L m v n cu ⟨_, hg, ⟨_, _, res⟩ | ⟨_, rfl⟩⟩ he
    · exact ⟨res _ _ _ _ _ he, hg⟩
    · have h := he.env_ok
      exact ⟨⟨(refuseState_field64 h 0x58 (by decide)).trans he.cu,
        fun i hi => refuseState_field64 h (8*i) (by omega), L, rfl, refuse_map h he.mapped,
        fun sv => sv.frame rfl (refuseState_check h) (fun _ => rfl) rfl,
        fun h0 => absurd ((refuseState_exitCode h).symm.trans h0) (by decide), fun _ => ⟨rfl,rfl,rfl⟩⟩, hg⟩
  fault_sound := by
    rintro s g t g' L m v n cu ⟨_, hg, ⟨⟨_, _, _, _, _, _, e, _⟩, _⟩ | ⟨_, rfl⟩⟩ he
    · exact absurd (e.kind.symm.trans he.kind) (by decide)
    · have h := he.env_ok
      exact ⟨⟨(refuseState_field64 h 0x58 (by decide)).trans he.cu,
        fun i hi => refuseState_field64 h (8*i) (by omega), L, rfl, refuse_map h he.mapped,
        fun sv => sv.frame rfl (refuseState_check h) (fun _ => rfl) rfl,
        fun h0 => absurd ((refuseState_exitCode h).symm.trans h0) (by decide), fun _ => rfl⟩, hg⟩
  sys_sound := by
    rintro s t g' L vm hash ⟨_, _, ⟨⟨_, _, _, _, _, _, e, _⟩, _⟩ | ⟨_, rfl⟩⟩ he
    · exact absurd (e.kind.symm.trans he.kind) (by decide)
    · have h := he.env_ok
      refine ⟨⟨?_, fun h => absurd rfl h, ⟨fun i hi => ?_, ?_⟩, _, refuse_map h he.mapped⟩, fun _ h => nomatch h⟩
      · rw [refuseState_exitCode h]; decide
      · exact (refuseState_field64 h _ (by omega)).trans (he.holds.1 i hi)
      · exact (refuseState_field64 h _ (by decide)).trans he.holds.2
  returns := by
    intro s g h
    by_cases can : CanOpen C prof.feat ver env s
    · obtain ⟨t, ret, live, res⟩ := open_all can
      exact ⟨t, g, ret, rfl, .inl ⟨can, live, res⟩⟩
    · have abi : EnvOk prof.feat env s ∧ CallAbi env s := by
        rcases h with (⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩) | ⟨_, _, _, he, _⟩ <;> exact ⟨he.env_ok, he.abi⟩
      exact ⟨_, g, refuseState_sysv abi.1 abi.2, rfl, .inr ⟨can, rfl⟩⟩

#trjitt_verify_axioms reader
end Trjitt.Backend.X64ServingHost.LazyReader
