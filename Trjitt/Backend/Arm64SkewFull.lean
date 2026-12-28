-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64SkewPrepare

/-! One ARM callback for lazy reads, CoW stores and memory-writing syscalls. -/
namespace Trjitt.Backend.Arm64SlowMem.LazyReader

open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.LnsymSim
open Trjitt.Emit.MemAndCallSim Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide GuestStoreOk SideResult Capacity Complete
  complete_reveal SkewTableOk Opens)

variable {ver : Version} {env : HostEnv} {L K : HostLayout}
  {m : GuestMem} {s t : ArmState} {C : Capacity} {v : UInt64} {n : Nat} {cu : BitVec 64}
  {sys : SyscallHandler} {hash : UInt32} {vm : VmState}

abbrev prepared (C : Capacity) (L : HostLayout) (s : ArmState) := fill C L s L.count

theorem unique {m' : GuestMem} (h : GuestMapped ver env L m s (SkewTableOk C))
    (k : GuestMapped ver env K m' s (SkewTableOk C)) : prepared C K s = prepared C L s := by
  obtain ⟨hp, hn, he⟩ := table_unique h k
  unfold prepared; rw [hn, fill_eq s C hp he]

theorem store_pre (hw : EnvWf env) (e : FaultEntry ver env L m v n cu s (SkewTableOk C)) :
    FaultEntry ver env (L.reveal C) m v n cu (prepared C L s) := by
  obtain ⟨q, h⟩ := prepare e.mapped hw
  have f := q.fields e.mapped hw
  exact ⟨q.call e.abi, (f 4 0x104 (by decide)).trans e.kind, (f 8 0xF8 (by decide)).trans e.fvaddr,
    (f 4 0x100 (by decide)).trans e.flen, e.width_pos, e.width_le, (f 4 0x60 (by decide)).trans e.exit0,
    (f 8 0x58 (by decide)).trans e.cu, h⟩

theorem sys_pre (hw : EnvWf env) (e : SyscallEntry ver env L vm hash s (SkewTableOk C)) :
    SyscallEntry ver env (L.reveal C) vm hash (prepared C L s) := by
  obtain ⟨q,h⟩ := prepare e.mapped hw
  have f := q.fields e.mapped hw
  exact ⟨q.call e.abi, (f 4 0x104 (by decide)).trans e.kind, (f 4 0x64 (by decide)).trans e.id,
    (f 4 0x60 (by decide)).trans e.exit0, e.regs, ⟨fun i hi => (f 8 (8*i) (by omega)).trans (e.holds.1 i hi),
    (f 8 0x58 (by decide)).trans e.holds.2⟩, h⟩

def Ready (C : Capacity) (ver : Version) (env : HostEnv) (s : ArmState) : Prop :=
  ∃ L m v n cu, FaultEntry ver env L m v n cu s (SkewTableOk C) ∧ GuestStoreOk m v n

def StoreReply (C : Capacity) (ver : Version) (env : HostEnv) (s t : ArmState) : Prop :=
  (Ready C ver env s → env.exitCode t = 0) ∧
  ∀ L m v n cu, FaultEntry ver env L m v n cu s (SkewTableOk C) →
    FaultResult ver env L m v n cu s t (SkewTableOk C)

theorem store_returns (hw : EnvWf env) (e : FaultEntry ver env L m v n cu s (SkewTableOk C)) :
    ∃ t, AapcsReturn env s t ∧ StoreReply C ver env s t := by
  by_cases r : Ready C ver env s
  · obtain ⟨L0,m0,v0,n0,cu0,h,ok⟩ := r
    have q := (prepare h.mapped hw).1
    obtain ⟨u, ret⟩ := canTake_of_ok (store_pre hw h) ok
    refine ⟨u, q.back h.mapped hw h.abi (ret.aapcs hw), fun _ => (ret.result hw (store_pre hw h)).2, ?_⟩
    intro K M a w x he
    have eq := unique h.mapped he.mapped
    have e' := store_pre hw he
    rw [eq] at e'
    have f := (ret.result_with (P := SkewTableOk C) (L := K.reveal C)
      (fun k => (complete_owned (complete_reveal K C) k).skew)
      (fun _ _ => Complete.skew (fun i => complete_reveal K C i)) hw e').1
    exact ⟨f.cu, fun x lo hi => (f.regs x lo hi).trans (q.ctx h.mapped x lo (by omega)), f.remap⟩
  · refine ⟨_, refuse_aapcs hw e.abi, fun hc => (r hc).elim, ?_⟩
    intro K M a w x he
    refine ⟨(refuse_field64 hw _ (by decide)).trans he.cu, fun x _ h => refuse_mem hw _ (.inl (by omega)),
      _, rfl, refuse_mapped hw he.mapped, fun h0 => ?_, fun _ => rfl⟩
    rw [refuse_exit hw] at h0
    exact absurd h0 (by decide)

def SysReply (C : Capacity) (ver : Version) (env : HostEnv) (sys : SyscallHandler)
    (s : ArmState) (g : HostSide) (t : ArmState) (g' : HostSide) : Prop :=
  ∀ L vm hash, SyscallEntry ver env L vm hash s (SkewTableOk C) → g = .of vm →
    SyscallResult ver env sys L vm hash t (SkewTableOk C) ∧ SideResult sys vm hash g'

theorem sys_returns (hw : EnvWf env) (hsys : MemorySyscalls sys)
    (e : SyscallEntry ver env L vm hash s (SkewTableOk C)) :
    ∃ t g', AapcsReturn env s t ∧ SysReply C ver env sys s (.of vm) t g' := by
  have e0 := sys_pre hw e
  have q := (prepare e.mapped hw).1
  have same : ∀ {K u id}, SyscallEntry ver env K u id s (SkewTableOk C) → HostSide.of vm = .of u →
      SameReply (sys hash vm) (sys id u) ∧ K.flatPtr = L.flatPtr ∧ K.opened = L.opened := by
    intro K u id h hg
    have h' := sys_pre hw h
    rw [unique e.mapped h.mapped] at h'
    obtain ⟨hr, hc⟩ := holds_agree e.holds h.holds
    rw [← UInt32.toBitVec_inj.mp (e.id.symm.trans h.id)]
    obtain ⟨hm,hp⟩ := sameMem_of_mapped e0.mapped h'.mapped
    exact ⟨hsys.visible hash vm u e.regs h.regs ⟨hr, hc, hm⟩
      (congrArg HostSide.returnData hg) (congrArg HostSide.returnProgramId hg),
      hp, (flat_unique e0.mapped h'.mapped).2.2.1⟩
  have writes := hsys.writes hash vm e.regs
  have recheck : ∀ {u z}, GuestMapped ver env (L.reveal C) z u →
      GuestMapped ver env (L.reveal C) z u (SkewTableOk C) :=
    fun h => { h with ext_ok := (complete_reveal L C).skew h.ext_ok, policy_ok := inferInstance }
  cases ho : sys hash vm with
  | cont vm' =>
    rw [ho] at writes
    obtain ⟨u, ret, ex, holds, map⟩ := answer_exists_same hw e0 (vm' := vm') writes 0
    refine ⟨u, .of vm', q.back e.mapped hw e.abi ret, ?_⟩
    intro A z id h hg
    obtain ⟨hs, hp, ha⟩ := same h hg
    rw [ho] at hs
    cases hv : sys id z with
    | halt c vm2 => rw [hv] at hs; exact hs.elim
    | cont vm2 =>
      rw [hv] at hs
      obtain ⟨⟨r1, r2, r3⟩, r4, r5⟩ := hs
      refine ⟨?_, fun vm3 h3' => ?_⟩
      · unfold SyscallResult
        rw [hv]
        refine ⟨ex, holds_of_agree holds r1 r2, L.reveal C, recheck (mapped_same map r3),
          congrFun hp.symm _, fun _ => ⟨hp.symm, ha.symm, fun rid => ?_⟩⟩
        have w := hsys.writes id z h.regs
        rw [hv] at w
        have zf := w.flat rid
        exact ⟨zf.vaddr, zf.size, zf.writable⟩
      · rw [hv] at h3'
        cases h3'
        unfold HostSide.of
        rw [r4, r5]
  | halt c vm' =>
    rw [ho] at writes
    obtain ⟨hne, writes⟩ := writes
    obtain ⟨u, ret, ex, holds, map⟩ := answer_exists_same hw e0 (vm' := vm') writes c.toUInt32.toBitVec
    refine ⟨u, .of vm, q.back e.mapped hw e.abi ret, ?_⟩
    intro A z id h hg
    obtain ⟨hs, -⟩ := same h hg
    rw [ho] at hs
    cases hv : sys id z with
    | cont vm2 => rw [hv] at hs; exact hs.elim
    | halt c2 vm2 =>
      rw [hv] at hs
      obtain ⟨rfl, r1, r2, r3⟩ := hs
      refine ⟨?_, fun vm3 h3' => by rw [hv] at h3'; cases h3'⟩
      unfold SyscallResult
      rw [hv]
      exact ⟨by rw [ex]; exact exitCode_ne_zero hne, fun _ => ex,
        holds_of_agree holds r1 r2, L.reveal C, recheck (mapped_same map r3)⟩
/-- The request determines the physical length word and the backing stays put.
An unsupported bulk probe is refused, so the image can fall back. -/
def ReadReply (C : Capacity) (ver : Version) (env : HostEnv) (s t : ArmState) : Prop :=
  ∀ L m v n cu, LoadFaultEntry ver env L m v n cu s (SkewTableOk C) →
    (∃ k, Opens C L v n k ∧ t = servedState env L.extPtr k ((L.ext k).reveal C).len s) ∨
      (¬ CanOpen C ver env s ∧ t = refuseState env s)

theorem read_returns (hw : EnvWf env) (e : LoadFaultEntry ver env L m v n cu s (SkewTableOk C)) :
    ∃ t, AapcsReturn env s t ∧ ReadReply C ver env s t := by
  by_cases yes : CanOpen C ver env s
  · obtain ⟨_, _, _, _, _, c, h, o⟩ := yes
    refine ⟨_, served_aapcs hw h o, ?_⟩
    intro K M a w x he
    obtain ⟨hp, hn, rows⟩ := table_unique h.mapped he.mapped
    have ev := UInt64.toBitVec_inj.mp (he.fvaddr.symm.trans h.fvaddr)
    have en := congrArg BitVec.toNat (he.flen.symm.trans h.flen)
    simp only [BitVec.toNat_ofNat] at en
    rw [Nat.mod_eq_of_lt he.width_lt, Nat.mod_eq_of_lt h.width_lt] at en
    subst a w
    exact .inl ⟨c, o.transfer hn rows, by rw [hp, rows c o.cand.lt]⟩
  · exact ⟨_, refuse_aapcs hw e.abi, fun _ _ _ _ _ _ => .inr ⟨yes, rfl⟩⟩

def full (C : Capacity) (ver : Version) (env : HostEnv) (hw : EnvWf env)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) :
    HostCallContract ver env sys (SkewTableOk C) where
  mem := hmem
  canServe _ := True
  call s g t g' := AapcsReturn env s t ∧
    (env.faultKind s = 1 → ReadReply C ver env s t ∧ g' = g) ∧
    (env.faultKind s = 2 → StoreReply C ver env s t ∧ g' = g) ∧
    (env.faultKind s = 0 → SysReply C ver env sys s g t g')
  aapcs h := h.1
  fault_sound h e := ⟨(h.2.2.1 e.kind).1.2 _ _ _ _ _ e, (h.2.2.1 e.kind).2⟩
  fault_live h e ok _ := (h.2.2.1 e.kind).1.1 ⟨_,_,_,_,_,e,ok⟩
  sys_sound h e := h.2.2.2 e.kind _ _ _ e rfl
  load_live := by
    intro s g t g' L m v n cu h e ok
    rcases (h.2.1 e.kind).1 _ _ _ _ _ e with ⟨_, o, rfl⟩ | ⟨no, _⟩
    · exact (served_result hw e o).2
    · obtain ⟨k, o⟩ := e.mapped.ext_ok.opens e.missed ok
      exact (no ⟨_, _, _, _, _, k, e, o⟩).elim
  load_sound := by
    intro s g t g' L m v n cu h e
    obtain ⟨r, hg⟩ := h.2.1 e.kind
    rcases r _ _ _ _ _ e with ⟨_, o, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨(served_result hw e o).1, hg⟩
    · refine ⟨⟨(refuse_field64 hw _ (by decide)).trans e.cu, fun x _ h => refuse_mem hw _ (.inl (by omega)),
        _, rfl, refuse_mapped hw e.mapped, fun h0 => ?_, fun _ => ⟨rfl,rfl,rfl⟩⟩, hg⟩
      rw [refuse_exit hw] at h0
      exact absurd h0 (by decide)
  returns := by
    rintro s g ((⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩) | ⟨_, _, _, e, rfl⟩)
    · obtain ⟨t, ret, r⟩ := store_returns hw e
      exact ⟨t, g, ret, fun k => absurd (k.symm.trans e.kind) (by decide), fun _ => ⟨r, rfl⟩,
        fun k => absurd (k.symm.trans e.kind) (by decide)⟩
    · obtain ⟨t, ret, r⟩ := read_returns hw e
      exact ⟨t, g, ret, fun _ => ⟨r, rfl⟩, fun k => absurd (k.symm.trans e.kind) (by decide),
        fun k => absurd (k.symm.trans e.kind) (by decide)⟩
    · obtain ⟨t, g', ret, r⟩ := sys_returns hw hsys e
      exact ⟨t, g', ret, fun k => absurd (k.symm.trans e.kind) (by decide),
        fun k => absurd (k.symm.trans e.kind) (by decide), fun _ => r⟩

theorem full_serves (hw : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) :
    (full C ver env hw hsys hmem).canServe s := trivial

#trjitt_verify_axioms full
#trjitt_verify_axioms full_serves
#trjitt_verify_axioms store_returns
#trjitt_verify_axioms sys_returns
#trjitt_verify_axioms read_returns
end Trjitt.Backend.Arm64SlowMem.LazyReader
