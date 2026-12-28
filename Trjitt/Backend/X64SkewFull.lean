-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewPrepare

/-! A single SysV callback for lazy reads, CoW stores and transaction syscalls.
All interpretations of the physical state get the same answer. The load
branch uses the in-place length write even when more than one row is shut. -/
namespace Trjitt.Backend.X64ServingHost.LazyReader

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64HostOracle

variable {ver : Version} {feat : Features} {env : HostEnv} {L K : HostLayout}
  {m : GuestMem} {s t : State} {C : Capacity} {v : UInt64} {n : Nat} {cu : BitVec 64}
  {sys : SyscallHandler} {hash : UInt32} {vm : VmState}

abbrev prepared (C : Capacity) (L : HostLayout) (s : State) := s.withMem (fill C L s L.count)

theorem unique {m' : GuestMem} (h : GuestMapped ver feat env L m s (ReadMap C))
    (k : GuestMapped ver feat env K m' s (ReadMap C)) : prepared C K s = prepared C L s := by
  obtain ⟨hp, hn, he⟩ := table_unique h k
  unfold prepared; rw [hn, fill_eq s C hp he]

theorem store_pre (e : FaultEntry ver feat env L m v n cu s (ReadMap C)) :
    FaultEntry ver feat env (L.reveal C) m v n cu (prepared C L s) := by
  obtain ⟨q, h, -⟩ := prepare e.mapped e.env_ok
  obtain ⟨a,b⟩ := fields q e.env_ok
  exact ⟨⟨e.abi.rdi, e.abi.align, e.abi.ret_slot, e.abi.df⟩, SameMap.envOk e.env_ok rfl q.same,
    (b 0x104 (by decide)).trans e.kind, (a 0xF8 (by decide)).trans e.fvaddr,
    (b 0x100 (by decide)).trans e.flen, e.width_pos, e.width_le, (b 0x60 (by decide)).trans e.exit0,
    (a 0x58 (by decide)).trans e.cu, h⟩

theorem sys_pre (e : SyscallEntry ver feat env L vm hash s (ReadMap C)) :
    SyscallEntry ver feat env (L.reveal C) vm hash (prepared C L s) := by
  obtain ⟨q, h, sv⟩ := prepare e.mapped e.env_ok
  obtain ⟨a,b⟩ := fields q e.env_ok
  exact ⟨⟨e.abi.rdi, e.abi.align, e.abi.ret_slot, e.abi.df⟩, SameMap.envOk e.env_ok rfl q.same,
    (b 0x104 (by decide)).trans e.kind, (b 0x64 (by decide)).trans e.id,
    (b 0x60 (by decide)).trans e.exit0, e.regs, ⟨fun i hi => (a (8*i) (by omega)).trans (e.holds.1 i hi),
    (a 0x58 (by decide)).trans e.holds.2⟩, h, sv e.room⟩

def Ready (C : Capacity) (ver : Version) (feat : Features) (env : HostEnv) (s : State) : Prop :=
  ∃ L m v n cu, FaultEntry ver feat env L m v n cu s (ReadMap C) ∧
    L.Servable feat env m s ∧ GuestStoreOk m v n

def StoreReply (C : Capacity) (ver : Version) (feat : Features) (env : HostEnv) (s t : State) : Prop :=
  (Ready C ver feat env s → env.exitCode t.proc.mm.mem = 0) ∧
  ∀ L m v n cu, FaultEntry ver feat env L m v n cu s (ReadMap C) →
    FaultResult ver feat env L m v n cu s t (ReadMap C)

theorem store_returns (e : FaultEntry ver feat env L m v n cu s (ReadMap C)) :
    ∃ t, SysVReturn feat env s t ∧ StoreReply C ver feat env s t ∧
      t.proc.mm.mem.map = s.proc.mm.mem.map ∧ t.proc.sighand = s.proc.sighand ∧
      t.proc.signal = s.proc.signal ∧ t.thread.pending = s.thread.pending := by
  by_cases r : Ready C ver feat env s
  · obtain ⟨L0,m0,v0,n0,cu0,h,sp,ok⟩ := r
    obtain ⟨q, -, room⟩ := prepare h.mapped h.env_ok
    obtain ⟨u,ret,live,out,hm1,hm2,hm3,hm4⟩ := serve_fault_with (P := ReadMap C) (Q := Complete C)
      (fun f tbl => ⟨f.skew tbl, fun k _ _ => congrArg ExtEntry.len (f k)⟩)
      complete_move (fun f _ _ => f) (store_pre h) (room sp) ok
    refine ⟨u, sysv_of_quiet h.env_ok h.abi q ret, ⟨fun _ => live, ?_⟩, hm1.trans q.same.map, hm2, hm3, hm4⟩
    intro K M a w x he
    have eq := unique h.mapped he.mapped
    have e' := store_pre he
    rw [eq] at e'
    have f := out _ _ _ _ _ e' (complete_reveal K C)
    obtain ⟨K', flat, mp, room', hit, fail⟩ := f.remap
    exact ⟨f.cu, fun i hi => (f.regs i hi).trans ((fields q h.env_ok).1 _ (by omega)),
      K', flat, mp, fun sv => room' (eq ▸ (prepare he.mapped he.env_ok).2.2 sv), hit, fail⟩
  · refine ⟨_, refuseState_sysv e.env_ok e.abi, ⟨fun hc => (r hc).elim, ?_⟩,
      ((SameMap.refl e.env_ok.noalias).write _ _).map, rfl, rfl, rfl⟩
    intro K M a w x he
    have h := he.env_ok
    exact ⟨(refuseState_field64 h 0x58 (by decide)).trans he.cu,
      fun i hi => refuseState_field64 h (8*i) (by omega), K, rfl, refuse_map h he.mapped,
      fun sv => sv.frame rfl (refuseState_check h) (fun _ => rfl) rfl,
      fun h0 => absurd ((refuseState_exitCode h).symm.trans h0) (by decide), fun _ => rfl⟩

def SysReply (C : Capacity) (ver : Version) (feat : Features) (env : HostEnv) (sys : SyscallHandler)
    (s : State) (g : HostSide) (t : State) (g' : HostSide) : Prop :=
  ∀ L vm hash, SyscallEntry ver feat env L vm hash s (ReadMap C) → g = .of vm →
    SyscallResult ver feat env sys L vm hash s t (ReadMap C) ∧ SideResult sys vm hash g'

theorem sys_returns (hsys : MemorySyscalls sys) (e : SyscallEntry ver feat env L vm hash s (ReadMap C)) :
    ∃ t g', SysVReturn feat env s t ∧ SysReply C ver feat env sys s (.of vm) t g' ∧
      t.proc.mm.mem.map = s.proc.mm.mem.map ∧ t.proc.sighand = s.proc.sighand ∧
      t.proc.signal = s.proc.signal ∧ t.thread.pending = s.thread.pending := by
  have e0 := sys_pre e
  have q := (prepare e.mapped e.env_ok).1
  have same : ∀ {K u id}, SyscallEntry ver feat env K u id s (ReadMap C) → HostSide.of vm = .of u →
      SameReply (sys hash vm) (sys id u) ∧ K.flatPtr = L.flatPtr := by
    intro K u id h hg
    have h' := sys_pre h
    rw [unique e.mapped h.mapped] at h'
    obtain ⟨hr, hc⟩ := e.holds.agree h.holds
    rw [← UInt32.toBitVec_inj.mp (e.id.symm.trans h.id)]
    exact ⟨hsys.visible hash vm u e.regs h.regs ⟨hr, hc, sameMem_of_mapped e0.mapped h'.mapped⟩
      (congrArg HostSide.returnData hg) (congrArg HostSide.returnProgramId hg),
      (agree_of_mapped e0.mapped h'.mapped).flatPtr⟩
  have writes := hsys.writes hash vm e.regs
  cases ho : sys hash vm with
  | cont vm' =>
    rw [ho] at writes
    obtain ⟨u, K, ret, ex, holds, kind, flat, map, room, full, hm1, hm2, hm3, hm4⟩ :=
      answer_exists_with (complete_reveal L C) complete_move e0 (vm' := vm') writes 0
    refine ⟨u, .of vm', sysv_of_quiet e.env_ok e.abi q ret, ?_, hm1.trans q.same.map, hm2, hm3, hm4⟩
    intro A z id h hg
    obtain ⟨hs, hp⟩ := same h hg
    rw [ho] at hs
    cases hv : sys id z with
    | halt c vm2 => rw [hv] at hs; exact hs.elim
    | cont vm2 =>
      rw [hv] at hs
      obtain ⟨⟨r1, r2, r3⟩, r4, r5⟩ := hs
      refine ⟨?_, fun vm3 h3' => ?_⟩
      · unfold SyscallResult
        rw [hv]
        refine ⟨ex, holds.of_agree r1 r2, .inl kind, K, recheck full (map.same r3), fun _ => ?_,
          by rw [hp]; exact congrFun flat _, fun hk => ?_⟩
        · exact room.frame rfl (fun _ _ _ _ => rfl) (fun rid => congrArg ByteArray.size (r3.region rid).data.symm)
            (congrArg Array.size r3.ext.symm) (fun i _ => by rw [r3.ext])
        · rw [kind] at hk; exact absurd hk (by decide)
      · rw [hv] at h3'
        cases h3'
        unfold HostSide.of
        rw [r4, r5]
  | halt c vm' =>
    rw [ho] at writes
    obtain ⟨hne, writes⟩ := writes
    obtain ⟨u, K, ret, ex, holds, -, -, map, -, full, hm1, hm2, hm3, hm4⟩ :=
      answer_exists_with (complete_reveal L C) complete_move e0 (vm' := vm') writes c.toUInt32.toBitVec
    refine ⟨u, .of vm, sysv_of_quiet e.env_ok e.abi q ret, ?_, hm1.trans q.same.map, hm2, hm3, hm4⟩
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
      exact ⟨by rw [ex]; exact exitCode_toUInt32_ne_zero hne, fun _ => ex,
        holds.of_agree r1 r2, K, recheck full (map.same r3)⟩

/-- The request determines the physical length word and the backing stays put.
An unsupported bulk probe is refused, so the image can fall back. -/
def ReadReply (C : Capacity) (ver : Version) (feat : Features) (env : HostEnv) (s t : State) : Prop :=
  ∀ L m v n cu, LoadFaultEntry ver feat env L m v n cu s (ReadMap C) →
    (∃ k, Opens C L v n k ∧ t = doneState env s (patch C L k s)) ∨
      (¬ CanOpen C feat ver env s ∧ t = refuseState env s)

theorem read_returns (e : LoadFaultEntry ver feat env L m v n cu s (ReadMap C)) :
    ∃ t, SysVReturn feat env s t ∧ ReadReply C ver feat env s t := by
  by_cases yes : CanOpen C feat ver env s
  · obtain ⟨_, _, _, _, _, c, h, o⟩ := yes
    refine ⟨_, (served_result h o).2.1, ?_⟩
    intro K M a w x he
    obtain ⟨hp, hn, rows⟩ := table_unique h.mapped he.mapped
    have ev := UInt64.toBitVec_inj.mp (he.fvaddr.symm.trans h.fvaddr)
    have en := congrArg BitVec.toNat (he.flen.symm.trans h.flen)
    simp only [BitVec.toNat_ofNat] at en
    rw [Nat.mod_eq_of_lt he.width_lt, Nat.mod_eq_of_lt h.width_lt] at en
    subst a w
    exact .inl ⟨c, o.transfer hn rows, by unfold patch; rw [hp, rows c o.cand.lt]⟩
  · exact ⟨_, refuseState_sysv e.env_ok e.abi, fun _ _ _ _ _ _ => .inr ⟨yes, rfl⟩⟩

def full (C : Capacity) (ver : Version) (prof : Profile) (env : HostEnv)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) :
    HostCallContract ver prof env sys (ReadMap C) where
  canServe := Ready C ver prof.feat env
  call s g t g' := SysVReturn prof.feat env s t ∧
    (env.faultKind s.proc.mm.mem = 1 → ReadReply C ver prof.feat env s t ∧ g' = g) ∧
    (env.faultKind s.proc.mm.mem = 2 → StoreReply C ver prof.feat env s t ∧ g' = g) ∧
    (env.faultKind s.proc.mm.mem = 0 → SysReply C ver prof.feat env sys s g t g')
  sysv h := h.1
  fault_sound h e := ⟨(h.2.2.1 e.kind).1.2 _ _ _ _ _ e, (h.2.2.1 e.kind).2⟩
  fault_live h e _ can := (h.2.2.1 e.kind).1.1 can
  sys_sound h e := h.2.2.2 e.kind _ _ _ e rfl
  load_live := by
    intro s g t g' L m v n cu h e ok
    rcases (h.2.1 e.kind).1 _ _ _ _ _ e with ⟨_, o, rfl⟩ | ⟨no, _⟩
    · exact (served_result e o).2.2
    · obtain ⟨k, o⟩ := e.mapped.ext_ok.skew.opens e.missed ok
      exact (no ⟨_, _, _, _, _, k, e, o⟩).elim
  load_sound := by
    intro s g t g' L m v n cu h e
    obtain ⟨r, hg⟩ := h.2.1 e.kind
    rcases r _ _ _ _ _ e with ⟨_, o, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨(served_result e o).1, hg⟩
    · have a := e.env_ok
      exact ⟨⟨(refuseState_field64 a 0x58 (by decide)).trans e.cu,
        fun i hi => refuseState_field64 a (8*i) (by omega), L, rfl, refuse_map a e.mapped,
        fun sv => sv.frame rfl (refuseState_check a) (fun _ => rfl) rfl,
        fun h0 => absurd ((refuseState_exitCode a).symm.trans h0) (by decide), fun _ => ⟨rfl,rfl,rfl⟩⟩, hg⟩
  returns := by
    rintro s g ((⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩) | ⟨_, _, _, e, rfl⟩)
    · obtain ⟨t, ret, r, -⟩ := store_returns e
      exact ⟨t, g, ret, fun k => absurd (k.symm.trans e.kind) (by decide), fun _ => ⟨r, rfl⟩,
        fun k => absurd (k.symm.trans e.kind) (by decide)⟩
    · obtain ⟨t, ret, r⟩ := read_returns e
      exact ⟨t, g, ret, fun _ => ⟨r, rfl⟩, fun k => absurd (k.symm.trans e.kind) (by decide),
        fun k => absurd (k.symm.trans e.kind) (by decide)⟩
    · obtain ⟨t, g', ret, r, -⟩ := sys_returns hsys e
      exact ⟨t, g', ret, fun k => absurd (k.symm.trans e.kind) (by decide),
        fun k => absurd (k.symm.trans e.kind) (by decide), fun _ => r⟩

theorem full_serves {prof : Profile} (hsys : MemorySyscalls sys)
    (e : FaultEntry ver prof.feat env L m v n cu s (ReadMap C))
    (sp : L.Servable prof.feat env m s) (ok : GuestStoreOk m v n) :
    (full C ver prof env hsys).canServe s := ⟨_,_,_,_,_,e,sp,ok⟩

#trjitt_verify_axioms full
#trjitt_verify_axioms full_serves
#trjitt_verify_axioms store_returns
#trjitt_verify_axioms sys_returns
#trjitt_verify_axioms read_returns
end Trjitt.Backend.X64ServingHost.LazyReader
