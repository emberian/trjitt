-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SkewReadTouched
import Trjitt.ExportsProved
import Trjitt.Backend.X64DetStep
import Trjitt.Backend.X64SkewFull

/-!
# Whole-image x86-64 lazy-read soundness and read-touched row superset

Combines `ExportsProved.image_x64_skew_lazy_ends` (at `X64ServingHost.LazyReader.ReadMap C`)
with a deterministic concrete lazy-read host (`concreteX64LazyHost C`) whose load callback inspects
only the physical region table in `ZellicX86.State` and the capacity map `C : BitVec 64 → BitVec 64`.

Main results:
1. `image_x64_skew_lazy_touched`: for every verified sBPF program compiled by
   `ExportsProved.compileFor 2` (any `OptPreset`, any layout hint) and any external account table
   starting with soft-closed (`ro_len = 0`, `TRJITT_EXT_REGION_LAZY_READ`) rows:
   - whole-image native execution reaches a unique clean return `(k, m_ok)` matching
     `Sbpf.runFuel` over the full underlying account bytes (`Reads`,
     `HostReads ... (ReadMap C)`, `HostSide`), and
   - every row set `Touched : BitVec 64 → Prop` recording the rows opened by the host callback
     along that run (`X64TraceTouched`) is a sound superset of all external accounts read by
     `RunReads.runReads`.
2. `image_x64_skew_lazy_unused_independent`: for any external account `i` that is neither read
   nor written by `Sbpf.runFuel` (derived directly from `¬ runReads` and `¬ runWrites` via
   `runFuel_trunc_of_unused` / `runFuel_replaceExt_of_unused`),
   - running the compiled image under `cutCap C (· = ext[i].vaddr.toBitVec)` completes uniquely
     with the exact same `exitCode`, `remCu`, `haltPc`, `retR0`, and `HostSide` as `vmF`, leaving
     every row of account `i` physically at `len = 0#64` in memory; and
   - under the real lazy host `concreteX64LazyHost C`, replacing account `i`'s payload with any
     equal-size `ByteArray` produces the exact same `exitCode`, `remCu`, `haltPc`, `retR0`,
     `HostSide`, and non-`i` memory bytes.
3. `image_x64_skew_lazy_closed_of_untouched`: whenever an `X64TraceTouched` recording of the real
   lazy host `C`'s run `m_ok` does not touch `ext[i].vaddr.toBitVec`, `m_ok` equals the cut-host
   return state `m_cut` and every row of account `i` stays physically `len = 0#64` in `m_ok`'s
   own memory.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64SkewWholeTouched

open BitVec ZellicX86
open Trjitt.Sbpf Trjitt.Ir Trjitt.RunReads Trjitt.SkewReadTouched Trjitt.ExportsProved
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64ServingHost Trjitt.Backend.X64ServingHost.LazyReader
open Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64ProgramMem Trjitt.Backend.X64DetStep
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64EntryLive

/-! ## 1. Physical-table lazy-read callback and `concreteX64LazyHost` -/

/-- Read row `k` directly from host memory at `tab + 32 * k`. -/
def x64EntryFromMem (tab : Addr) (k : Nat) (mem : ZellicX86.Memory) : ExtEntry :=
  let base := tab.add (32 * k)
  { vmAddr  := rd64 mem base
    len     := rd64 mem (base.add 8)
    hostPtr := rd64 mem (base.add 16)
    flags   := rd32 mem (base.add 24) }

/-- Find the last row `< k` whose `vmAddr ≤ v`. -/
def x64FindCandFromMemGo (tab : Addr) (v : UInt64) (mem : ZellicX86.Memory) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if (x64EntryFromMem tab k mem).vmAddr.toNat ≤ v.toNat then some k
    else x64FindCandFromMemGo tab v mem k

def x64FindCandFromMem (tab : Addr) (cnt : Nat) (v : UInt64) (mem : ZellicX86.Memory) : Option Nat :=
  x64FindCandFromMemGo tab v mem cnt

theorem x64EntryFromMem_eq {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} {P : HostLayout → GuestMem → Prop}
    (hm : GuestMapped ver feat env L m s P) {k : Nat} (hk : k < L.count) :
    x64EntryFromMem L.extPtr k s.proc.mm.mem = L.ext k := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at k hk
  unfold x64EntryFromMem
  cases he : L.ext k
  rw [he] at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

theorem x64FindCandFromMemGo_spec (tab : Addr) (v : UInt64) (mem : ZellicX86.Memory) :
    ∀ n c, x64FindCandFromMemGo tab v mem n = some c ↔
      c < n ∧ (x64EntryFromMem tab c mem).vmAddr.toNat ≤ v.toNat ∧
        ∀ j, c < j → j < n → v.toNat < (x64EntryFromMem tab j mem).vmAddr.toNat
  | 0, c => by simp [x64FindCandFromMemGo]
  | n + 1, c => by
    unfold x64FindCandFromMemGo
    by_cases hle : (x64EntryFromMem tab n mem).vmAddr.toNat ≤ v.toNat
    · simp only [hle, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.lt_succ_self n, hle, fun j h1 h2 => by omega⟩
      · rintro ⟨h1, _, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | rfl
        · have := h3 n hlt (Nat.lt_succ_self n); omega
        · rfl
    · simp only [hle, ↓reduceIte]
      rw [x64FindCandFromMemGo_spec tab v mem n c]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun j hj1 hj2 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hj | rfl
        · exact h3 j hj1 hj
        · omega
      · rintro ⟨h1, h2, h3⟩
        have hne : c ≠ n := by rintro rfl; exact hle h2
        exact ⟨by omega, h2, fun j hj1 hj2 => h3 j hj1 (Nat.lt_succ_of_lt hj2)⟩

theorem x64FindCandFromMem_iff {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} {P : HostLayout → GuestMem → Prop}
    (hm : GuestMapped ver feat env L m s P) (v : UInt64) (c : Nat) :
    x64FindCandFromMem L.extPtr L.count v s.proc.mm.mem = some c ↔ Candidate L v c := by
  unfold x64FindCandFromMem
  rw [x64FindCandFromMemGo_spec]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [x64EntryFromMem_eq hm h1] at h2
    exact ⟨h1, h2, fun j hj1 hj2 => by have := h3 j hj1 hj2; rwa [x64EntryFromMem_eq hm hj2] at this⟩
  · intro hc
    refine ⟨hc.lt, by rw [x64EntryFromMem_eq hm hc.lt]; exact hc.le, fun j hj1 hj2 => ?_⟩
    rw [x64EntryFromMem_eq hm hj2]
    exact hc.last j hj1 hj2

/-- Row `k` (with virtual base `(x64EntryFromMem tab k s.proc.mm.mem).vmAddr`) is opened by a load callback on `s`. -/
def x64PhysReadOpens (C : Capacity) (env : HostEnv) (s : State) (k : Nat) : Prop :=
  let tab := env.field64 s.proc.mm.mem 0x108
  let cnt := (env.field64 s.proc.mm.mem 0x110).toNat
  let v   := UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8)
  let n   := (env.field32 s.proc.mm.mem 0x100).toNat
  x64FindCandFromMem tab cnt v s.proc.mm.mem = some k ∧
    v.toNat - (x64EntryFromMem tab k s.proc.mm.mem).vmAddr.toNat + n ≤
      ((x64EntryFromMem tab k s.proc.mm.mem).reveal C).len.toNat

/-- Deterministic, computable load-callback transition depending solely on `(C, env, s)`. -/
def x64PhysReadStep (C : Capacity) (env : HostEnv) (s : State) : State :=
  let tab := env.field64 s.proc.mm.mem 0x108
  let cnt := (env.field64 s.proc.mm.mem 0x110).toNat
  let v   := UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8)
  let n   := (env.field32 s.proc.mm.mem 0x100).toNat
  match x64FindCandFromMem tab cnt v s.proc.mm.mem with
  | some k =>
    let e := x64EntryFromMem tab k s.proc.mm.mem
    if v.toNat - e.vmAddr.toNat + n ≤ (e.reveal C).len.toNat then
      doneState env s (writeBytes s.proc.mm.mem (Addr.add tab (32 * k + 8)) (toBytesLE (e.reveal C).len 8))
    else refuseState env s
  | none => refuseState env s

theorem x64PhysReadOpens_iff {C : Capacity} {ver : Version} {feat : Features} {env : HostEnv}
    {L : HostLayout} {m : GuestMem} {v : UInt64} {n : Nat} {cu : BitVec 64} {s : State}
    (e : LoadFaultEntry ver feat env L m v n cu s (ReadMap C)) (k : Nat) :
    x64PhysReadOpens C env s k ↔ Opens C L v n k := by
  have htab : env.field64 s.proc.mm.mem 0x108 = L.extPtr := e.mapped.ext_ptr
  have hcnt : (env.field64 s.proc.mm.mem 0x110).toNat = L.count := by
    have hc := e.mapped.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    rw [e.mapped.ext_count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv : UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8) = v := by
    change UInt64.ofBitVec (env.faultVaddr s.proc.mm.mem) = v
    rw [e.fvaddr]
  have hn : (env.field32 s.proc.mm.mem 0x100).toNat = n := by
    have hlt := e.width_lt
    change (env.faultLen s.proc.mm.mem).toNat = n
    rw [e.flen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold x64PhysReadOpens
  dsimp only
  rw [htab, hcnt, hv, hn, x64FindCandFromMem_iff e.mapped v k]
  constructor
  · rintro ⟨hc, hbd⟩
    rw [x64EntryFromMem_eq e.mapped hc.lt] at hbd
    exact ⟨hc, hbd⟩
  · intro ho
    refine ⟨ho.cand, ?_⟩
    rw [x64EntryFromMem_eq e.mapped ho.cand.lt]
    exact ho.fits

theorem x64PhysReadStep_of_opens {C : Capacity} {ver : Version} {feat : Features} {env : HostEnv}
    {L : HostLayout} {m : GuestMem} {v : UInt64} {n c : Nat} {cu : BitVec 64} {s : State}
    (e : LoadFaultEntry ver feat env L m v n cu s (ReadMap C)) (o : Opens C L v n c) :
    x64PhysReadStep C env s = doneState env s (patch C L c s) := by
  have htab : env.field64 s.proc.mm.mem 0x108 = L.extPtr := e.mapped.ext_ptr
  have hcnt : (env.field64 s.proc.mm.mem 0x110).toNat = L.count := by
    have hc := e.mapped.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    rw [e.mapped.ext_count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv : UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8) = v := by
    change UInt64.ofBitVec (env.faultVaddr s.proc.mm.mem) = v
    rw [e.fvaddr]
  have hn : (env.field32 s.proc.mm.mem 0x100).toNat = n := by
    have hlt := e.width_lt
    change (env.faultLen s.proc.mm.mem).toNat = n
    rw [e.flen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hfc : x64FindCandFromMem L.extPtr L.count v s.proc.mm.mem = some c :=
    (x64FindCandFromMem_iff e.mapped v c).mpr o.cand
  unfold x64PhysReadStep
  dsimp only
  rw [htab, hcnt, hv, hn, hfc]
  dsimp only
  rw [x64EntryFromMem_eq e.mapped o.cand.lt, ite_eq_left o.fits]
  rfl

theorem x64PhysReadStep_of_not_canOpen {C : Capacity} {ver : Version} {feat : Features} {env : HostEnv}
    {L : HostLayout} {m : GuestMem} {v : UInt64} {n : Nat} {cu : BitVec 64} {s : State}
    (e : LoadFaultEntry ver feat env L m v n cu s (ReadMap C)) (hno : ¬ CanOpen C feat ver env s) :
    x64PhysReadStep C env s = refuseState env s := by
  have htab : env.field64 s.proc.mm.mem 0x108 = L.extPtr := e.mapped.ext_ptr
  have hcnt : (env.field64 s.proc.mm.mem 0x110).toNat = L.count := by
    have hc := e.mapped.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    rw [e.mapped.ext_count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv : UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8) = v := by
    change UInt64.ofBitVec (env.faultVaddr s.proc.mm.mem) = v
    rw [e.fvaddr]
  have hn : (env.field32 s.proc.mm.mem 0x100).toNat = n := by
    have hlt := e.width_lt
    change (env.faultLen s.proc.mm.mem).toNat = n
    rw [e.flen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold x64PhysReadStep
  dsimp only
  rw [htab, hcnt, hv, hn]
  cases hfc : x64FindCandFromMem L.extPtr L.count v s.proc.mm.mem with
  | none => rfl
  | some c =>
    have hc : Candidate L v c := (x64FindCandFromMem_iff e.mapped v c).mp hfc
    dsimp only
    rw [x64EntryFromMem_eq e.mapped hc.lt]
    have hnf : ¬ (v.toNat - (L.ext c).vmAddr.toNat + n ≤ ((L.ext c).reveal C).len.toNat) :=
      fun hfits => hno ⟨L, m, v, n, cu, c, e, ⟨hc, hfits⟩⟩
    rw [ite_eq_right hnf]

theorem x64PhysReadStep_eq_cut {C : Capacity} {P : BitVec 64 → Prop} {env : HostEnv} {s : State}
    (hno : ∀ k, x64PhysReadOpens C env s k → ¬ P (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).vmAddr) :
    x64PhysReadStep (cutCap C P) env s = x64PhysReadStep C env s := by
  unfold x64PhysReadStep
  dsimp only
  cases hfc : x64FindCandFromMem (env.field64 s.proc.mm.mem 0x108) (env.field64 s.proc.mm.mem 0x110).toNat
      (UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8)) s.proc.mm.mem with
  | none => rfl
  | some k =>
    dsimp only
    by_cases hfit : (UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8)).toNat -
        (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).vmAddr.toNat +
        (env.field32 s.proc.mm.mem 0x100).toNat ≤
        ((x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).reveal C).len.toNat
    · have hnp : ¬ P (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).vmAddr :=
        hno k ⟨hfc, hfit⟩
      have hrev : (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).reveal (cutCap C P) =
          (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).reveal C := by
        unfold ExtEntry.reveal cutCap; simp [hnp]
      rw [hrev, ite_eq_left hfit]
    · have hle := reveal_cutCap_le (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem) C P
      have hnf' : ¬ ((UInt64.ofBitVec (env.field64 s.proc.mm.mem 0xF8)).toNat -
          (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).vmAddr.toNat +
          (env.field32 s.proc.mm.mem 0x100).toNat ≤
          ((x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).reveal (cutCap C P)).len.toNat) := by
        omega
      rw [ite_eq_right hnf', ite_eq_right hfit]

theorem x64PhysReadStep_mapFixed {C : Capacity} {env : HostEnv} {map0 : PageNum → Option Mapping} {s : State}
    (hf : MapFixed map0 s) : MapFixed map0 (x64PhysReadStep C env s) := by
  unfold x64PhysReadStep
  dsimp only
  cases x64FindCandFromMem _ _ _ _ with
  | none => exact (hf.writeBytes _ _).modCpu _
  | some k =>
    dsimp only
    split
    · unfold doneState
      let ⟨hm1, hp1⟩ := writeBytes_fixed hf.map hf.priv
        (Addr.add (env.field64 s.proc.mm.mem 0x108) (32 * k + 8))
        (toBytesLE ((x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).reveal C).len 8)
      let ⟨hm2, hp2⟩ := writeBytes_fixed hm1 hp1 (env.ctx.add 0xF8) (List.replicate 16 0)
      exact (show MapFixed map0 (s.withMem _) from ⟨hm2, hf.noGrow, hp2, hf.noSig, hf.unkill, hf.pend⟩).modCpu _
    · exact (hf.writeBytes _ _).modCpu _

/-- Convenience alias for the `returns` precondition of `HostCallContract` under `ReadMap C`. -/
abbrev X64CanCall (C : Capacity) (ver : Version) (feat : Features) (env : HostEnv) (s : State) (g : HostSide) : Prop :=
  ((∃ L m v n cu, FaultEntry ver feat env L m v n cu s (ReadMap C)) ∨
   (∃ L m v n cu, LoadFaultEntry ver feat env L m v n cu s (ReadMap C))) ∨
  (∃ L vm hash, SyscallEntry ver feat env L vm hash s (ReadMap C) ∧ g = .of vm)

theorem X64CanCall.exit0 {C : Capacity} {ver : Version} {feat : Features} {env : HostEnv}
    {s : State} {g : HostSide} (h : X64CanCall C ver feat env s g) : env.exitCode s.proc.mm.mem = 0 := by
  rcases h with (⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩) | ⟨_, _, _, e, _⟩ <;> exact e.exit0

theorem X64CanCall.envOk {C : Capacity} {ver : Version} {feat : Features} {env : HostEnv}
    {s : State} {g : HostSide} (h : X64CanCall C ver feat env s g) : EnvOk feat env s := by
  rcases h with (⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩) | ⟨_, _, _, e, _⟩ <;> exact e.env_ok

/-- Deterministic concrete x86-64 lazy-read host:
    - on `faultKind = 1` (`FAULT_LOAD_AV`), computes `x64PhysReadStep C env s` directly from the
      physical table in `s` and capacity map `C`, without inspecting any logical table witness;
    - on `faultKind = 2` (CoW store) or `faultKind = 0` (syscall), picks a deterministic reply
      from `X64ServingHost.LazyReader.store_returns` / `sys_returns` that also preserves `MapFixed`. -/
noncomputable def concreteX64LazyHost (C : Capacity) (ver : Version) (prof : Profile) (env : HostEnv)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) :
    HostCallContract ver prof env sys (ReadMap C) where
  canServe := Ready C ver prof.feat env
  call s g t g' :=
    CallAbi env s ∧
    if env.faultKind s.proc.mm.mem = 1 then
      SysVReturn prof.feat env s t ∧ t = x64PhysReadStep C env s ∧ g' = g
    else if env.faultKind s.proc.mm.mem = 2 then
      ∃ h : (∃ L m v n cu, FaultEntry ver prof.feat env L m v n cu s (ReadMap C)),
        t = (store_returns h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec).choose ∧ g' = g
    else
      ∃ h : (∃ L vm hash, SyscallEntry ver prof.feat env L vm hash s (ReadMap C) ∧ g = .of vm),
        t = (sys_returns hsys h.choose_spec.choose_spec.choose_spec.1).choose ∧
        g' = (sys_returns hsys h.choose_spec.choose_spec.choose_spec.1).choose_spec.choose
  sysv := by
    intro s g t g' ⟨_, hc⟩
    by_cases hk1 : env.faultKind s.proc.mm.mem = 1
    · rw [ite_eq_left hk1] at hc; exact hc.1
    · rw [ite_eq_right hk1] at hc
      by_cases hk2 : env.faultKind s.proc.mm.mem = 2
      · rw [ite_eq_left hk2] at hc
        obtain ⟨h, rfl, rfl⟩ := hc
        exact (store_returns h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec).choose_spec.1
      · rw [ite_eq_right hk2] at hc
        obtain ⟨h, rfl, rfl⟩ := hc
        exact (sys_returns hsys h.choose_spec.choose_spec.choose_spec.1).choose_spec.choose_spec.1
  fault_sound := by
    intro s g t g' L m v n cu ⟨_, hc⟩ e
    have hk1 : env.faultKind s.proc.mm.mem ≠ 1 := by rw [e.kind]; decide
    rw [ite_eq_right hk1, ite_eq_left e.kind] at hc
    obtain ⟨h, rfl, rfl⟩ := hc
    exact ⟨(store_returns h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec).choose_spec.2.1.2 _ _ _ _ _ e, rfl⟩
  fault_live := by
    intro s g t g' L m v n cu ⟨_, hc⟩ e _ can
    have hk1 : env.faultKind s.proc.mm.mem ≠ 1 := by rw [e.kind]; decide
    rw [ite_eq_right hk1, ite_eq_left e.kind] at hc
    obtain ⟨h, rfl, rfl⟩ := hc
    exact (store_returns h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec).choose_spec.2.1.1 can
  sys_sound := by
    intro s t g' L vm hash ⟨_, hc⟩ e
    have hk1 : env.faultKind s.proc.mm.mem ≠ 1 := by rw [e.kind]; decide
    have hk2 : env.faultKind s.proc.mm.mem ≠ 2 := by rw [e.kind]; decide
    rw [ite_eq_right hk1, ite_eq_right hk2] at hc
    obtain ⟨h, rfl, rfl⟩ := hc
    have hg := h.choose_spec.choose_spec.choose_spec.2
    have hrep := (sys_returns hsys h.choose_spec.choose_spec.choose_spec.1).choose_spec.choose_spec.2.1
    exact hrep _ _ _ e hg.symm
  load_live := by
    intro s g t g' L m v n cu ⟨_, hc⟩ e ok
    rw [ite_eq_left e.kind] at hc
    obtain ⟨_, rfl, rfl⟩ := hc
    obtain ⟨k, o⟩ := e.mapped.ext_ok.skew.opens e.missed ok
    rw [x64PhysReadStep_of_opens e o]
    exact (served_result e o).2.2
  load_sound := by
    intro s g t g' L m v n cu ⟨_, hc⟩ e
    rw [ite_eq_left e.kind] at hc
    obtain ⟨_, rfl, rfl⟩ := hc
    by_cases hcan : CanOpen C prof.feat ver env s
    · obtain ⟨_, _, _, n', _, c, h', o⟩ := hcan
      obtain ⟨hp, hn, rows⟩ := table_unique h'.mapped e.mapped
      have ev := UInt64.toBitVec_inj.mp (e.fvaddr.symm.trans h'.fvaddr)
      have en : n = n' := by
        have := congrArg BitVec.toNat (e.flen.symm.trans h'.flen)
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt e.width_lt, Nat.mod_eq_of_lt h'.width_lt] at this
        exact this
      subst ev en
      have o' := o.transfer hn rows
      rw [x64PhysReadStep_of_opens e o']
      exact ⟨(served_result e o').1, rfl⟩
    · rw [x64PhysReadStep_of_not_canOpen e hcan]
      have a := e.env_ok
      exact ⟨⟨(refuseState_field64 a 0x58 (by decide)).trans e.cu,
        fun i hi => refuseState_field64 a (8 * i) (by omega), L, rfl, refuse_map a e.mapped,
        fun sv => sv.frame rfl (refuseState_check a) (fun _ => rfl) rfl,
        fun h0 => absurd ((refuseState_exitCode a).symm.trans h0) (by decide), fun _ => ⟨rfl, rfl, rfl⟩⟩, rfl⟩
  returns := by
    intro s g h
    rcases h with (hf | hl) | hs
    · obtain ⟨L, m, v, n, cu, e⟩ := hf
      have hk1 : env.faultKind s.proc.mm.mem ≠ 1 := by rw [e.kind]; decide
      have hf' : ∃ L m v n cu, FaultEntry ver prof.feat env L m v n cu s (ReadMap C) := ⟨L, m, v, n, cu, e⟩
      exact ⟨(store_returns hf'.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec).choose, g,
        e.abi, by rw [ite_eq_right hk1, ite_eq_left e.kind]; exact ⟨hf', rfl, rfl⟩⟩
    · obtain ⟨L, m, v, n, cu, e⟩ := hl
      have hsysv : SysVReturn prof.feat env s (x64PhysReadStep C env s) := by
        by_cases hcan : CanOpen C prof.feat ver env s
        · obtain ⟨_, _, _, n', _, c, h', o⟩ := hcan
          obtain ⟨hp, hn, rows⟩ := table_unique h'.mapped e.mapped
          have ev := UInt64.toBitVec_inj.mp (e.fvaddr.symm.trans h'.fvaddr)
          have en : n = n' := by
            have := congrArg BitVec.toNat (e.flen.symm.trans h'.flen)
            simp only [BitVec.toNat_ofNat] at this
            rw [Nat.mod_eq_of_lt e.width_lt, Nat.mod_eq_of_lt h'.width_lt] at this
            exact this
          subst ev en
          have o' := o.transfer hn rows
          rw [x64PhysReadStep_of_opens e o']
          exact (served_result e o').2.1
        · rw [x64PhysReadStep_of_not_canOpen e hcan]
          exact refuseState_sysv e.env_ok e.abi
      exact ⟨x64PhysReadStep C env s, g, e.abi, by rw [ite_eq_left e.kind]; exact ⟨hsysv, rfl, rfl⟩⟩
    · obtain ⟨L, vm, hash, e, hg⟩ := hs
      have hk1 : env.faultKind s.proc.mm.mem ≠ 1 := by rw [e.kind]; decide
      have hk2 : env.faultKind s.proc.mm.mem ≠ 2 := by rw [e.kind]; decide
      have hs' : ∃ L vm hash, SyscallEntry ver prof.feat env L vm hash s (ReadMap C) ∧ g = .of vm := ⟨L, vm, hash, e, hg⟩
      exact ⟨(sys_returns hsys hs'.choose_spec.choose_spec.choose_spec.1).choose,
        (sys_returns hsys hs'.choose_spec.choose_spec.choose_spec.1).choose_spec.choose,
        e.abi, by rw [ite_eq_right hk1, ite_eq_right hk2]; exact ⟨hs', rfl, rfl⟩⟩

theorem concreteX64LazyHost_det (C : Capacity) (ver : Version) (prof : Profile) (env : HostEnv)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) :
    DetX64Contract (concreteX64LazyHost C ver prof env hsys) where
  det := by
    intro s g t₁ g₁ t₂ g₂ ⟨_, hc₁⟩ ⟨_, hc₂⟩
    by_cases hk1 : env.faultKind s.proc.mm.mem = 1
    · rw [ite_eq_left hk1] at hc₁ hc₂
      exact ⟨hc₁.2.1.trans hc₂.2.1.symm, hc₁.2.2.trans hc₂.2.2.symm⟩
    · rw [ite_eq_right hk1] at hc₁ hc₂
      by_cases hk2 : env.faultKind s.proc.mm.mem = 2
      · rw [ite_eq_left hk2] at hc₁ hc₂
        obtain ⟨_, rfl, rfl⟩ := hc₁
        obtain ⟨_, rfl, rfl⟩ := hc₂
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hk2] at hc₁ hc₂
        obtain ⟨_, rfl, rfl⟩ := hc₁
        obtain ⟨_, rfl, rfl⟩ := hc₂
        exact ⟨rfl, rfl⟩
  retSlot := fun _ _ _ _ ⟨h, _⟩ => h.ret_slot.2
  fixed := by
    intro map0 s g t g' hf ⟨_, hc⟩
    by_cases hk1 : env.faultKind s.proc.mm.mem = 1
    · rw [ite_eq_left hk1] at hc
      obtain ⟨_, rfl, _⟩ := hc
      exact x64PhysReadStep_mapFixed hf
    · rw [ite_eq_right hk1] at hc
      by_cases hk2 : env.faultKind s.proc.mm.mem = 2
      · rw [ite_eq_left hk2] at hc
        obtain ⟨h, rfl, _⟩ := hc
        have he := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        have hspec := (store_returns he).choose_spec
        have hnoa : X86PrivNoAlias _ := (hspec.1.env_ok he.env_ok).noalias
        obtain ⟨hmap, hsig, hsignal, hpend⟩ := hspec.2.2
        exact ⟨hmap.trans hf.map, hf.noGrow, fun p m hm => hnoa.1 p m (hmap.trans hf.map ▸ hm),
          fun sig => by rw [hsig]; exact hf.noSig sig, by rw [hsignal]; exact hf.unkill,
          ⟨by rw [hpend]; exact hf.pend.1, by rw [hsignal]; exact hf.pend.2⟩⟩
      · rw [ite_eq_right hk2] at hc
        obtain ⟨h, rfl, _⟩ := hc
        have he := h.choose_spec.choose_spec.choose_spec.1
        have hspec := (sys_returns hsys he).choose_spec.choose_spec
        have hnoa : X86PrivNoAlias _ := (hspec.1.env_ok he.env_ok).noalias
        obtain ⟨hmap, hsig, hsignal, hpend⟩ := hspec.2.2
        exact ⟨hmap.trans hf.map, hf.noGrow, fun p m hm => hnoa.1 p m (hmap.trans hf.map ▸ hm),
          fun sig => by rw [hsig]; exact hf.noSig sig, by rw [hsignal]; exact hf.unkill,
          ⟨by rw [hpend]; exact hf.pend.1, by rw [hsignal]; exact hf.pend.2⟩⟩

theorem concreteX64LazyHost_serves (C : Capacity) (ver : Version) (prof : Profile) (env : HostEnv)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) :
    X64StoreFault.ServesFaults (concreteX64LazyHost C ver prof env hsys) :=
  fun e sp ok => ⟨_, _, _, _, _, e, sp, ok⟩

/-! ## 2. Truncating a soft-closed account preserves `ReadMap`, `GuestMapped`, and `Entered` -/

theorem readMap_truncExt {C : Capacity} {L : HostLayout} {m : GuestMem} {i : Nat}
    (T : ReadMap C L m) (hR : Regions m) (hi : i < m.extRegions.size)
    (hpos : 0 < (m.extRegions[i]!).data.size) (hclosed : SoftClosedRow L m i) :
    ReadMap (cutCap C (· = (m.extRegions[i]!).vaddr.toBitVec)) L (truncExt m i) := by
  refine ⟨tableOk_truncExt T.skew hR hi hpos hclosed, fun k hk hf => ?_⟩
  have hd := T.direct k hk hf
  by_cases hP : (L.ext k).vmAddr = (m.extRegions[i]!).vaddr.toBitVec
  · unfold ExtEntry.reveal cutCap; simp [hP]
  · unfold ExtEntry.reveal cutCap; simp only [hP, ↓reduceIte]; exact hd

theorem x64GuestMapped_truncExt {C : Capacity} {ver : Version} {feat : Features} {env : HostEnv}
    {L : HostLayout} {m : GuestMem} {s : State} {i : Nat}
    (hm : GuestMapped ver feat env L m s (ReadMap C)) (hi : i < m.extRegions.size)
    (hpos : 0 < (m.extRegions[i]!).data.size) (hclosed : SoftClosedRow L m i) :
    GuestMapped ver feat env L (truncExt m i) s (ReadMap (cutCap C (· = (m.extRegions[i]!).vaddr.toBitVec))) := by
  have hR0 : Regions m := ⟨hm.flat_vaddr, hm.flat_size, hm.ext_sorted, hm.ext_nowrap, hm.ext_flat_disj⟩
  have hR := truncExt_regions hR0 i
  have owns_le : ∀ sp, L.Owns (truncExt m i) sp →
      L.Owns m sp ∨ (sp.base = L.acct i ∧ sp.len = 0) := by
    intro sp ho
    cases ho with
    | flat r => exact .inl (.flat r)
    | table => exact .inl .table
    | ext j hj =>
      rw [truncExt_size] at hj
      by_cases hji : j = i
      · subst hji; right; simp [truncExt_get_eq m hi]
      · left; rw [truncExt_get_ne m hji]; exact .ext j hj
  have span_sub : ∀ o, (span L (truncExt m i) o).base = (span L m o).base ∧
      (span L (truncExt m i) o).len ≤ (span L m o).len := by
    intro o
    cases o with
    | flat r => exact ⟨rfl, Nat.le_refl _⟩
    | table => exact ⟨rfl, Nat.le_refl _⟩
    | ext j =>
      by_cases hji : j = i
      · subst hji; simp [span, truncExt_get_eq m hi]
      · simp [span, truncExt_get_ne m hji]
  have disj_sub : ∀ {a b a' b' : HostSpan},
      a'.base = a.base → a'.len ≤ a.len → b'.base = b.base → b'.len ≤ b.len →
      a.disjoint b → a'.disjoint b' := by
    intro a b a' b' h1 h2 h3 h4 hd
    unfold HostSpan.disjoint at hd ⊢
    rw [h1, h3]; omega
  refine
    { flat_vaddr := hR.flat_vaddr
      flat_size := hR.flat_size
      rodata_vaddr := hm.rodata_vaddr
      rodata_ro := hm.rodata_ro
      rodata_nowrap := hm.rodata_nowrap
      rodata_low := hm.rodata_low
      rodata_size := hm.rodata_size
      leave := hm.leave
      flat_ptr := hm.flat_ptr
      flat_len := hm.flat_len
      flat_wptr := hm.flat_wptr
      flat_wlen := hm.flat_wlen
      flat_sync := hm.flat_sync
      flat_write := hm.flat_write
      ext_count := hm.ext_count
      ext_ptr := hm.ext_ptr
      ext_ptr_ne := hm.ext_ptr_ne
      ext_at := hm.ext_at
      ext_ok := readMap_truncExt hm.ext_ok hR0 hi hpos hclosed
      policy_ok := inferInstance
      ext_write := hm.ext_write
      ext_sync := by
        intro j hj k hk
        rw [truncExt_size] at hj
        by_cases hji : j = i
        · subst hji; rw [truncExt_get_eq m hi] at hk; exact absurd hk (Nat.not_lt_zero _)
        · rw [truncExt_get_ne m hji] at hk ⊢; exact hm.ext_sync j hj k hk
      ext_sorted := hR.ext_sorted
      ext_nowrap := hR.ext_nowrap
      ext_flat_disj := hR.ext_flat_disj
      owned_canon := by
        intro sp ho
        rcases owns_le sp ho with h | ⟨hb, hl⟩
        · exact hm.owned_canon sp h
        · have hc := hm.owned_canon _ (.ext i hi)
          unfold HostSpan.canonicalLa48 la48UserLimit at hc ⊢
          rw [hb, hl]; dsimp only at hc ⊢; omega
      owned_read := by
        intro sp ho
        rcases owns_le sp ho with h | ⟨_, hl⟩
        · exact hm.owned_read sp h
        · intro k hk; omega
      owned_sep := by
        intro sp ho
        rcases owns_le sp ho with h | ⟨hb, hl⟩
        · exact hm.owned_sep sp h
        · obtain ⟨h1, h2, h3⟩ := hm.owned_sep _ (.ext i hi)
          exact ⟨disj_sub hb (by rw [hl]; exact Nat.zero_le _) rfl (Nat.le_refl _) h1,
                 disj_sub hb (by rw [hl]; exact Nat.zero_le _) rfl (Nat.le_refl _) h2,
                 disj_sub hb (by rw [hl]; exact Nat.zero_le _) rfl (Nat.le_refl _) h3⟩
      owned_nonnull := by
        intro sp ho hpos'
        rcases owns_le sp ho with h | ⟨_, hl⟩
        · exact hm.owned_nonnull sp h hpos'
        · omega
      apart := by
        intro o o' hv hv' hne
        have hv1 : o.Valid m := by
          cases o with
          | flat r => trivial
          | table => trivial
          | ext j => simpa [Owner.Valid, truncExt_size] using hv
        have hv2 : o'.Valid m := by
          cases o' with
          | flat r => trivial
          | table => trivial
          | ext j => simpa [Owner.Valid, truncExt_size] using hv'
        exact disj_sub (span_sub o).1 (span_sub o).2 (span_sub o').1 (span_sub o').2 (hm.apart o o' hv1 hv2 hne) }

theorem servable_truncExt {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : State} {i : Nat}
    (hS : L.Servable feat env m s) (hi : i < m.extRegions.size) : L.Servable feat env (truncExt m i) s := by
  obtain ⟨sp, h1, h2⟩ := hS
  let sp' : Nat → HostSpan := fun j => if j = i then ⟨(sp i).base, 0⟩ else sp j
  have disj_sub_len : ∀ {a b : HostSpan} {l : Nat}, l ≤ b.len → a.disjoint b → a.disjoint (HostSpan.mk b.base l) := by
    intro a b l hl hd
    unfold HostSpan.disjoint at hd ⊢; dsimp only at hd ⊢; omega
  have disj_sub_left : ∀ {a b : HostSpan} {l : Nat}, l ≤ a.len → a.disjoint b → (HostSpan.mk a.base l).disjoint b := by
    intro a b l hl hd
    unfold HostSpan.disjoint at hd ⊢; dsimp only at hd ⊢; omega
  have owns_sub : ∀ s0, L.Owns (truncExt m i) s0 →
      L.Owns m s0 ∨ ∃ s1, L.Owns m s1 ∧ s0.base = s1.base ∧ s0.len ≤ s1.len := by
    intro s0 ho
    cases ho with
    | flat r => exact .inl (.flat r)
    | table => exact .inl .table
    | ext j hj =>
      rw [truncExt_size] at hj
      by_cases hji : j = i
      · subst hji; right
        refine ⟨(⟨L.acct j, (m.extRegions[j]!).data.size⟩ : HostSpan), .ext j hj, rfl, ?_⟩
        rw [truncExt_get_eq m hi]; exact Nat.zero_le _
      · left; rw [truncExt_get_ne m hji]; exact .ext j hj
  refine ⟨sp', fun j hj hpen => ?_, fun j k hj hk hjk h1' h2' => ?_⟩
  · rw [truncExt_size] at hj
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 j hj hpen
    have howned : ∀ s0, L.Owns (truncExt m i) s0 → (sp j).disjoint s0 := fun s0 ho => by
      rcases owns_sub s0 ho with h | ⟨s1, hs1, hb, hl⟩
      · exact a7 s0 h
      · have hd := a7 s1 hs1
        cases s0; dsimp only at hb hl; subst hb; exact disj_sub_len hl hd
    by_cases hji : j = i
    · subst hji
      dsimp only [sp']; rw [ite_eq_left rfl]
      refine ⟨?_, ?_, a3, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
        ⟨disj_sub_left (Nat.zero_le _) a6.1, disj_sub_left (Nat.zero_le _) a6.2.1, disj_sub_left (Nat.zero_le _) a6.2.2⟩,
        fun s0 ho => disj_sub_left (Nat.zero_le _) (howned s0 ho)⟩
      · rw [truncExt_get_eq m hi]; rfl
      · unfold HostSpan.canonicalLa48 at a2 ⊢; dsimp only at a2 ⊢; omega
    · dsimp only [sp']; rw [ite_eq_right hji]
      exact ⟨by rw [truncExt_get_ne m hji]; exact a1, a2, a3, a4, a5, a6, howned⟩
  · rw [truncExt_size] at hj hk
    have hd := h2 j k hj hk hjk h1' h2'
    dsimp only [sp']
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hjk)]; exact disj_sub_left (Nat.zero_le _) hd
    · rw [ite_eq_right hji]
      by_cases hki : k = i
      · subst hki; rw [ite_eq_left rfl]; exact disj_sub_len (Nat.zero_le _) hd
      · rw [ite_eq_right hki]; exact hd

/-! ## 3. Callback touch trace and sound transfer under `cutCap` -/

/-- Rows a callback at `s` may open under `concreteX64LazyHost C`:
    - on `faultKind = 1` (`FAULT_LOAD_AV`), ONLY the single opened row's `vmAddr`;
    - on `faultKind ≠ 1` (CoW store or syscall), `LazyReader.store_returns` / `sys_returns` runs
      `fill C`, which opens every soft-closed row up to `C`, so `X64CallbackTouched` conservatively
      marks all `va` (`True`).
    Consequently, `X64TraceTouched` gives a tight per-row bound on load-callback-only runs and the
    universal superset on runs that trigger a `LazyReader` store/syscall callback. -/
def X64CallbackTouched (C : Capacity) (env : HostEnv) (s : State) (va : BitVec 64) : Prop :=
  if env.faultKind s.proc.mm.mem = 1 then
    ∃ k, x64PhysReadOpens C env s k ∧ (x64EntryFromMem (env.field64 s.proc.mm.mem 0x108) k s.proc.mm.mem).vmAddr = va
  else True

/-- A `StepN` run of `a.oracleMachine H` in which every callback-opened row virtual address
    is contained in `Touched`. -/
inductive X64TraceTouched (a : X64Arch) (C : Capacity) {ver : Version} (env : HostEnv) {sys : SyscallHandler}
    {P : HostLayout → GuestMem → Prop} (H : HostCallContract ver a.profile env sys P)
    (Touched : BitVec 64 → Prop) : Nat → HostedState → HostedState → Prop
  | zero (m : HostedState) : X64TraceTouched a C env H Touched 0 m m
  | isa {k : Nat} {x y z : HostedState}
      (h : a.machine.step x.1 y.1 ∧ y.2 = x.2)
      (rest : X64TraceTouched a C env H Touched k y z) : X64TraceTouched a C env H Touched (k + 1) x z
  | cb {k : Nat} {x y z : HostedState}
      (hat : AtCallback env x.1.1) (hc : H.call x.1.1 x.2 y.1.1 y.2) (hpos : y.1.2 = x.1.2)
      (hrec : ∀ va, X64CallbackTouched C env x.1.1 va → Touched va)
      (rest : X64TraceTouched a C env H Touched k y z) : X64TraceTouched a C env H Touched (k + 1) x z

theorem X64TraceTouched.mono {a : X64Arch} {C : Capacity} {ver : Version} {env : HostEnv}
    {sys : SyscallHandler} {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile env sys P}
    {T₁ T₂ : BitVec 64 → Prop} (hsub : ∀ va, T₁ va → T₂ va) {k : Nat} {x y : HostedState}
    (tr : X64TraceTouched a C env H T₁ k x y) : X64TraceTouched a C env H T₂ k x y := by
  induction tr with
  | zero m => exact .zero m
  | isa h _ ih => exact .isa h ih
  | cb hat hc hpos hrec _ ih => exact .cb hat hc hpos (fun va hv => hsub va (hrec va hv)) ih

theorem x64TraceTouched_of_stepN {a : X64Arch} {C : Capacity} {ver : Version} {env : HostEnv}
    {sys : SyscallHandler} {P : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile env sys P}
    {k : Nat} {x y : HostedState} (r : StepN (a.oracleMachine H) k x y) :
    ∃ Touched : BitVec 64 → Prop, X64TraceTouched a C env H Touched k x y := by
  induction r with
  | zero m => exact ⟨fun _ => False, .zero m⟩
  | @succ n u v w hstep _ ih =>
    obtain ⟨T, hT⟩ := ih
    rcases hstep with hisa | ⟨hat, hc, hpos⟩
    · exact ⟨T, .isa hisa hT⟩
    · exact ⟨fun va => X64CallbackTouched C env u.1.1 va ∨ T va,
        .cb hat hc hpos (fun _ hv => .inl hv) (hT.mono (fun _ ht => .inr ht))⟩

/-- If `va₀` is NOT in `Touched` along an `X64TraceTouched` run of `concreteX64LazyHost C`,
    then every step of that run is identically a step of `concreteX64LazyHost (cutCap C (· = va₀))`. -/
theorem x64TraceTouched_stepN_cut {a : X64Arch} {C : Capacity} {ver : Version} {env : HostEnv}
    {sys : SyscallHandler} (hsys : MemorySyscalls sys)
    {va₀ : BitVec 64} {Touched : BitVec 64 → Prop} (hnot : ¬ Touched va₀)
    {k : Nat} {x y : HostedState}
    (tr : X64TraceTouched a C env (concreteX64LazyHost C ver a.profile env hsys) Touched k x y) :
    StepN (a.oracleMachine (concreteX64LazyHost (cutCap C (· = va₀)) ver a.profile env hsys)) k x y := by
  induction tr with
  | zero m => exact .zero m
  | isa h _ ih => exact .succ (.inl h) ih
  | @cb n u v w hat hc hpos hrec _ ih =>
    obtain ⟨hexit, hstep⟩ := hc
    have hk1 : env.faultKind u.1.1.proc.mm.mem = 1 := Classical.byContradiction fun hne => by
      have hcb : X64CallbackTouched C env u.1.1 va₀ := by
        unfold X64CallbackTouched; rw [ite_eq_right hne]; trivial
      exact hnot (hrec va₀ hcb)
    rw [ite_eq_left hk1] at hstep
    obtain ⟨hsysv, hv1, hv2⟩ := hstep
    have hno : ∀ r, x64PhysReadOpens C env u.1.1 r →
        ¬ (x64EntryFromMem (env.field64 u.1.1.proc.mm.mem 0x108) r u.1.1.proc.mm.mem).vmAddr = va₀ := by
      intro r hr heq
      have hcb : X64CallbackTouched C env u.1.1 va₀ := by
        unfold X64CallbackTouched; rw [ite_eq_left hk1]; exact ⟨r, hr, heq⟩
      exact hnot (hrec va₀ hcb)
    have heq : x64PhysReadStep (cutCap C (· = va₀)) env u.1.1 = x64PhysReadStep C env u.1.1 :=
      x64PhysReadStep_eq_cut hno
    exact .succ (.inr ⟨hat, ⟨hexit, by rw [ite_eq_left hk1]; exact ⟨hsysv, hv1.trans heq.symm, hv2⟩⟩, hpos⟩) ih

/-! ## 4. Packaging `concreteX64Host` and headline whole-image theorems -/

/-- Package `concreteX64LazyHost C` into an `X64AdequacyBundle.Host` for `ExportsProved.image_x64_policy_ends`. -/
noncomputable def concreteX64Host (C : Capacity) {s : Site} {art : CompiledArtifact}
    {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}
    (hsys : MemorySyscalls sys) (hwf : AbiWf s.abi) (hroom : StackRoom s.abi cfg)
    (hfits : art.code.size ≤ s.abi.codeLen)
    (hmem : s.abi.answers = true → X64OpSimCall.AnswersMem sys cfg) :
    Host s art ver cfg sys (ReadMap C) where
  call := concreteX64LazyHost C ver s.arch.profile (oracleEnv s.abi) hsys
  serves := concreteX64LazyHost_serves C ver s.arch.profile (oracleEnv s.abi) hsys
  wf := hwf
  room := hroom
  fits := hfits
  mem := hmem

theorem x64Entered_truncExt {C : Capacity} {s : Site} {art : CompiledArtifact}
    {ver : Version} {cfg : AgaveConfig} {sys : SyscallHandler}
    (hsys : MemorySyscalls sys) (hwf : AbiWf s.abi) (hroom : StackRoom s.abi cfg)
    (hfits : art.code.size ≤ s.abi.codeLen)
    (hmem : s.abi.answers = true → X64OpSimCall.AnswersMem sys cfg)
    {vm : VmState} {m₀ : HostedState} {L₀ : HostLayout} {i : Nat}
    (hEnt : Entered (concreteX64Host (ver := ver) C hsys hwf hroom hfits hmem) vm m₀)
    (hL0 : LayoutOf s.abi L₀)
    (hmap : GuestMapped ver s.arch.profile.feat (oracleEnv s.abi) L₀ vm.mem m₀.1.1 (ReadMap C))
    (hserv : L₀.Servable s.arch.profile.feat (oracleEnv s.abi) vm.mem m₀.1.1)
    (hi : i < vm.mem.extRegions.size) (hpos : 0 < (vm.mem.extRegions[i]!).data.size)
    (hclosed : SoftClosedRow L₀ vm.mem i) :
    Entered (concreteX64Host (ver := ver) (cutCap C (· = (vm.mem.extRegions[i]!).vaddr.toBitVec)) hsys hwf hroom hfits hmem)
      (withMem vm (truncExt vm.mem i)) m₀ := by
  have hctx : EntryCtx s.abi (withMem vm (truncExt vm.mem i)) m₀.1.1.proc.mm.mem := by
    refine ⟨fun k hk => (hEnt.call.pre.ctx.word k hk).trans ?_⟩
    unfold ctxWord; rfl
  refine
    { call :=
        { wf := hEnt.call.wf
          room := hEnt.call.room
          pre := { hEnt.call.pre with ctx := hctx }
          df := hEnt.call.df
          codeR := hEnt.call.codeR
          placed := hEnt.call.placed
          memory := ⟨L₀, hL0, x64GuestMapped_truncExt hmap hi hpos hclosed, servable_truncExt hserv hi⟩
          tramp := hEnt.call.tramp }
      side := hEnt.side
      stack := ⟨hEnt.stack.writable, hEnt.stack.small, hEnt.stack.covers⟩
      units := hEnt.units }

private theorem x64_reads_exit_ne_zero {e : UInt32} {c : Int64} {h r : UInt64} {code : ExitCode} {vm : VmState}
    (R : Reads e c h r code vm) (hne : code ≠ .ok) : e ≠ 0 := by
  by_cases ha : code = .syscallAbort
  · exact R.abort ha
  · rw [R.exit ha]
    intro h0
    have hbv : code.toUInt32.toBitVec = 0#32 := congrArg UInt32.toBitVec h0
    cases code <;> simp [ExitCode.toUInt32] at hbv <;> first | exact hne rfl | exact ha rfl

/-- **Whole-image x86-64 lazy-read soundness and exact sound read-touched superset.**

For every verified sBPF program compiled by `ExportsProved.compileFor 2` (any `OptPreset`, any
layout hint), running under the deterministic lazy-read host `concreteX64LazyHost C` (instantiating
`ExportsProved.image_x64_skew_lazy_ends` at `ReadMap C`):
1. Reaches a unique clean return `(k, m_ok)` matching `Sbpf.runFuel` over the full underlying
   account bytes (`Reads`, `HostReads ... (ReadMap C)`, `HostSide`), and admits a callback touch
   trace `X64TraceTouched`.
2. For EVERY `X64TraceTouched` recording of that run and EVERY non-empty external account `i` that
   starts soft-closed (`ro_len = 0`) and is read by `RunReads.runReads`, `Touched ext[i].vaddr.toBitVec`
   must hold. -/
theorem image_x64_skew_lazy_touched (C : Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} {s : Site}
    (hRetOut : ¬ (s.abi.codeBase.toNat ≤ s.abi.retAddr.toNat ∧ s.abi.retAddr.toNat < s.abi.codeBase.toNat + s.abi.codeLen))
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hmemSys : MemorySyscalls sys)
    (hmet : SyscallsMetered sys)
    (hwf : AbiWf s.abi) (hroom : StackRoom s.abi T.cfg)
    (hfits : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size ≤ s.abi.codeLen)
    (hmem : s.abi.answers = true → X64OpSimCall.AnswersMem sys T.cfg)
    {fuel : Nat} {vm vmF : VmState} {m₀ : HostedState} {map0 : PageNum → Option Mapping}
    (hvm : T.Starts vm)
    (hfix₀ : MapFixed map0 m₀.1.1)
    (hnoExec : NoExecOutside s.arch.profile.feat (oracleEnv s.abi) map0)
    (hEnt : Entered (concreteX64Host (ver := T.ver) C hmemSys hwf hroom hfits hmem) vm m₀)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt .ok vmF) :
    let host := concreteX64Host (ver := T.ver) C hmemSys hwf hroom hfits hmem
    ∃ k m_ok, 1 ≤ k ∧ StepN host.machine k m₀ m_ok ∧
      atCleanReturn s.abi m_ok.1.1 ∧
      (∀ k' m', StepN host.machine k' m₀ m' → atCleanReturn s.abi m'.1.1 → m' = m_ok ∧ k' = k) ∧
      Reads (readExitCode s.abi m_ok.1.1) (readRemCu s.abi m_ok.1.1) (readHaltPc s.abi m_ok.1.1)
        (readRetR0 s.abi m_ok.1.1) .ok vmF ∧
      HostReads s.abi vmF.mem m_ok.1.1 (ReadMap C) ∧ m_ok.2 = .of vmF ∧
      (∃ Touched, X64TraceTouched s.arch C (oracleEnv s.abi) host.call Touched k m₀ m_ok) ∧
      (∀ (Touched : BitVec 64 → Prop),
        X64TraceTouched s.arch C (oracleEnv s.abi) host.call Touched k m₀ m_ok →
        ∀ (L₀ : HostLayout) (i : Nat) (V : SysView),
          LayoutOf s.abi L₀ →
          GuestMapped T.ver s.arch.profile.feat (oracleEnv s.abi) L₀ vm.mem m₀.1.1 (ReadMap C) →
          L₀.Servable s.arch.profile.feat (oracleEnv s.abi) vm.mem m₀.1.1 →
          TruncSys i V sys →
          i < vm.mem.extRegions.size →
          0 < (vm.mem.extRegions[i]!).data.size →
          SoftClosedRow L₀ vm.mem i →
          (∃ off, runReads T.prog V sys fuel vm (.ext i off)) →
          Touched (vm.mem.extRegions[i]!).vaddr.toBitVec) := by
  intro host
  rcases image_x64_skew_lazy_ends C T o hcode hsys host hvm hEnt hrun with
    ⟨k, m_ok, hk, hstep, hret, hreads, hfin, _⟩ | ⟨habs, _⟩
  · obtain ⟨hHR, hside⟩ := hfin rfl hmet
    have huniq : ∀ k' m', StepN host.machine k' m₀ m' → atCleanReturn s.abi m'.1.1 → m' = m_ok ∧ k' = k :=
      fun k' m' hstep' hret' =>
        x64_det_unique_return s.arch
          (concreteX64LazyHost_det C T.ver s.arch.profile (oracleEnv s.abi) hmemSys)
          hwf hnoExec hRetOut hfix₀ hstep' hstep hret' hret
    refine ⟨k, m_ok, hk, hstep, hret, huniq, hreads, hHR, hside, x64TraceTouched_of_stepN hstep, ?_⟩
    intro Touched hTr L₀ i V hL0 hmap hserv hts hi hpos hclosed hread
    refine Classical.byContradiction fun hnot => ?_
    have hR : Regions vm.mem := ⟨hmap.flat_vaddr, hmap.flat_size, hmap.ext_sorted, hmap.ext_nowrap, hmap.ext_flat_disj⟩
    obtain ⟨code', vm', hrun', hne_ok, hne_ooc⟩ := runFuel_trunc_not_ok hts fuel hR hread hrun
    let va₀ := (vm.mem.extRegions[i]!).vaddr.toBitVec
    let hostCut := concreteX64Host (ver := T.ver) (cutCap C (· = va₀)) hmemSys hwf hroom hfits hmem
    have hEntCut : Entered hostCut (withMem vm (truncExt vm.mem i)) m₀ :=
      x64Entered_truncExt hmemSys hwf hroom hfits hmem hEnt hL0 hmap hserv hi hpos hclosed
    have hvmCut : T.Starts (withMem vm (truncExt vm.mem i)) := ⟨hvm.regs, hvm.pc, hvm.frames⟩
    rcases image_x64_skew_lazy_ends (cutCap C (· = va₀)) T o hcode hsys hostCut hvmCut hEntCut hrun' with
      ⟨k₂, m_err, _, hstep₂, hret₂, hreads₂, _⟩ | ⟨hc', _⟩
    · have hstep₁ : StepN hostCut.machine k m₀ m_ok :=
        x64TraceTouched_stepN_cut hmemSys hnot hTr
      have hex_err_u32 : readExitCode s.abi m_err.1.1 ≠ 0 := x64_reads_exit_ne_zero hreads₂ hne_ok
      obtain ⟨heq, _⟩ := x64_det_unique_return s.arch
        (concreteX64LazyHost_det (cutCap C (· = va₀)) T.ver s.arch.profile (oracleEnv s.abi) hmemSys)
        hwf hnoExec hRetOut hfix₀ hstep₁ hstep₂ hret hret₂
      have hex_ok : readExitCode s.abi m_ok.1.1 = 0 := hreads.exit (by decide)
      rw [heq] at hex_ok
      exact hex_err_u32 hex_ok
    · exact hne_ooc hc'
  · cases habs

/-- **Unused soft-closed account: cut-host closure and real-host byte-independence (x86-64).**

Derived directly from `¬ runReads` and `¬ runWrites` (no ad-hoc `hrun_cut` or `hsz0` hypotheses):
1. Running the exact same compiled image from the exact same initial machine state `m₀` under
   `hostCut` (capacity zeroed on `ext[i].vaddr.toBitVec`, so account `i` cannot be opened) reaches
   a unique clean return `(k₂, m_cut)` matching `vmF` in `exitCode`, `remCu`, `haltPc`, `retR0`,
   and `HostSide`, and leaving every row of account `i` physically at `len = 0#64` in `m_cut`'s
   memory.
2. Under the REAL lazy host `concreteX64LazyHost C`, replacing account `i`'s payload with ANY
   equal-size `ByteArray` `bs` and entering from any matching `m₀_bs` reaches a clean return
   whose `exitCode`, `remCu`, `haltPc`, `retR0`, and `HostSide` are identical to `vmF` and whose
   final guest memory matches `vmF` on every byte outside account `i` (with account `i` preserving
   `bs`). -/
theorem image_x64_skew_lazy_unused_independent (C : Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} {s : Site}
    (hRetOut : ¬ (s.abi.codeBase.toNat ≤ s.abi.retAddr.toNat ∧ s.abi.retAddr.toNat < s.abi.codeBase.toNat + s.abi.codeLen))
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hmemSys : MemorySyscalls sys)
    (hmet : SyscallsMetered sys)
    (hwf : AbiWf s.abi) (hroom : StackRoom s.abi T.cfg)
    (hfits : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size ≤ s.abi.codeLen)
    (hmem : s.abi.answers = true → X64OpSimCall.AnswersMem sys T.cfg)
    {fuel : Nat} {vm vmF : VmState} {m₀ : HostedState} {map0 : PageNum → Option Mapping}
    {L₀ : HostLayout} {i : Nat} {V : SysView}
    (hvm : T.Starts vm)
    (hfix₀ : MapFixed map0 m₀.1.1)
    (hnoExec : NoExecOutside s.arch.profile.feat (oracleEnv s.abi) map0)
    (hEnt : Entered (concreteX64Host (ver := T.ver) C hmemSys hwf hroom hfits hmem) vm m₀)
    (hL0 : LayoutOf s.abi L₀)
    (hmap : GuestMapped T.ver s.arch.profile.feat (oracleEnv s.abi) L₀ vm.mem m₀.1.1 (ReadMap C))
    (hserv : L₀.Servable s.arch.profile.feat (oracleEnv s.abi) vm.mem m₀.1.1)
    (hun : UnusedSys i V sys) (hlike : SysLike V sys sys)
    (hi : i < vm.mem.extRegions.size) (hpos : 0 < (vm.mem.extRegions[i]!).data.size)
    (hclosed : SoftClosedRow L₀ vm.mem i)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt .ok vmF)
    (hnr : ¬ ∃ off, runReads T.prog V sys fuel vm (.ext i off))
    (hnw : ¬ ∃ off, runWrites T.prog V sys fuel vm (.ext i off)) :
    let host := concreteX64Host (ver := T.ver) C hmemSys hwf hroom hfits hmem
    let va₀ := (vm.mem.extRegions[i]!).vaddr.toBitVec
    let hostCut := concreteX64Host (ver := T.ver) (cutCap C (· = va₀)) hmemSys hwf hroom hfits hmem
    (∃ k m_cut, 1 ≤ k ∧ StepN hostCut.machine k m₀ m_cut ∧
      atCleanReturn s.abi m_cut.1.1 ∧
      (∀ k' m', StepN hostCut.machine k' m₀ m' → atCleanReturn s.abi m'.1.1 → m' = m_cut ∧ k' = k) ∧
      Reads (readExitCode s.abi m_cut.1.1) (readRemCu s.abi m_cut.1.1) (readHaltPc s.abi m_cut.1.1)
        (readRetR0 s.abi m_cut.1.1) .ok vmF ∧
      HostReads s.abi (truncExt vmF.mem i) m_cut.1.1 (ReadMap (cutCap C (· = va₀))) ∧
      m_cut.2 = .of vmF ∧
      ∃ L_cut,
        AccountsAt (fun k e => e.At m_cut.1.1.proc.mm.mem (Addr.add ((oracleEnv s.abi).field64 m_cut.1.1.proc.mm.mem 0x108) (32 * k)))
          m_cut.1.1.proc.mm.mem.readByte ((oracleEnv s.abi).field64 m_cut.1.1.proc.mm.mem 0x110) (truncExt vmF.mem i) L_cut
          (ReadMap (cutCap C (· = va₀))) ∧
        ∀ r, r < L_cut.count → L_cut.home r = .ext i →
          (L_cut.ext r).len = 0#64 ∧
          rd64 m_cut.1.1.proc.mm.mem ((Addr.add ((oracleEnv s.abi).field64 m_cut.1.1.proc.mm.mem 0x108) (32 * r)).add 8) = 0#64) ∧
    (∀ (bs : ByteArray) (m₀_bs : HostedState),
      bs.size = (vm.mem.extRegions[i]!).data.size →
      Entered host (withMem vm (replaceExt vm.mem i bs)) m₀_bs →
      ∃ (k_bs : Nat) (m_bs : HostedState) (vmF_bs : VmState), 1 ≤ k_bs ∧ StepN host.machine k_bs m₀_bs m_bs ∧
        atCleanReturn s.abi m_bs.1.1 ∧
        Reads (readExitCode s.abi m_bs.1.1) (readRemCu s.abi m_bs.1.1) (readHaltPc s.abi m_bs.1.1)
          (readRetR0 s.abi m_bs.1.1) .ok vmF ∧
        HostReads s.abi vmF_bs.mem m_bs.1.1 (ReadMap C) ∧
        m_bs.2 = .of vmF ∧
        (∀ p, (∀ o, p ≠ .ext i o) → byteAt vmF_bs.mem p = byteAt vmF.mem p) ∧
        (∀ o, byteAt vmF_bs.mem (.ext i o) = byteAt (replaceExt vm.mem i bs) (.ext i o))) := by
  intro host va₀ hostCut
  have hR : Regions vm.mem := ⟨hmap.flat_vaddr, hmap.flat_size, hmap.ext_sorted, hmap.ext_nowrap, hmap.ext_flat_disj⟩
  have hrun_cut : Sbpf.runFuel T.prog sys fuel (withMem vm (truncExt vm.mem i)) =
      .halt .ok (withMem vmF (truncExt vmF.mem i)) :=
    runFuel_trunc_of_unused hun fuel hR hnr hnw hrun
  constructor
  · have hEntCut : Entered hostCut (withMem vm (truncExt vm.mem i)) m₀ :=
      x64Entered_truncExt hmemSys hwf hroom hfits hmem hEnt hL0 hmap hserv hi hpos hclosed
    have hvmCut : T.Starts (withMem vm (truncExt vm.mem i)) := ⟨hvm.regs, hvm.pc, hvm.frames⟩
    rcases image_x64_skew_lazy_ends (cutCap C (· = va₀)) T o hcode hsys hostCut hvmCut hEntCut hrun_cut with
      ⟨k, m_cut, hk, hstep, hret, hreads, hfin, _⟩ | ⟨habs, _⟩
    · obtain ⟨hHR, hside⟩ := hfin rfl hmet
      obtain ⟨L_cut, hAcc⟩ := hHR.accounts
      have huniq : ∀ k' m', StepN hostCut.machine k' m₀ m' → atCleanReturn s.abi m'.1.1 → m' = m_cut ∧ k' = k :=
        fun k' m' hstep' hret' =>
          x64_det_unique_return s.arch
            (concreteX64LazyHost_det (cutCap C (· = va₀)) T.ver s.arch.profile (oracleEnv s.abi) hmemSys)
            hwf hnoExec hRetOut hfix₀ hstep' hstep hret' hret
      have hreads_vmF : Reads (readExitCode s.abi m_cut.1.1) (readRemCu s.abi m_cut.1.1) (readHaltPc s.abi m_cut.1.1)
          (readRetR0 s.abi m_cut.1.1) .ok vmF :=
        ⟨hreads.exit, hreads.abort, hreads.cu, hreads.haltPc, hreads.r0⟩
      refine ⟨k, m_cut, hk, hstep, hret, huniq, hreads_vmF, hHR, hside, L_cut, hAcc, ?_⟩
      intro r hr hhome
      have hv := (hAcc.table.skew.logical.home r hr).1
      change Owner.Valid (truncExt vmF.mem i) (L_cut.home r) at hv
      rw [hhome] at hv
      have hiF : i < vmF.mem.extRegions.size := by simpa [Owner.Valid, truncExt_size] using hv
      have hp := hAcc.table.skew.piece r hr
      rw [hhome] at hp
      simp only [regionOf] at hp
      have hzero : ((truncExt vmF.mem i).extRegions[i]!).data.size = 0 := by
        simp [truncExt_get_eq vmF.mem hiF]
      have hlo := hp.lo
      have hhi := hp.hi
      dsimp only [withMem] at hlo hhi
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      have hlen0 : (L_cut.ext r).len = 0#64 := BitVec.eq_of_toNat_eq (by omega)
      exact ⟨hlen0, (hAcc.entries r hr).2.1.trans hlen0⟩
    · cases habs
  · intro bs m₀_bs hbs hEnt_bs
    obtain ⟨vmF_bs, hrun_bs, halike, hfol⟩ := runFuel_replaceExt_of_unused hlike hi hbs hnr hrun
    have hvm_bs : T.Starts (withMem vm (replaceExt vm.mem i bs)) := ⟨hvm.regs, hvm.pc, hvm.frames⟩
    rcases image_x64_skew_lazy_ends C T o hcode hsys host hvm_bs hEnt_bs hrun_bs with
      ⟨k_bs, m_bs, hk_bs, hstep_bs, hret_bs, hreads_bs, hfin_bs, _⟩ | ⟨habs, _⟩
    · obtain ⟨hHR_bs, hside_bs⟩ := hfin_bs rfl hmet
      have hreads_vmF : Reads (readExitCode s.abi m_bs.1.1) (readRemCu s.abi m_bs.1.1) (readHaltPc s.abi m_bs.1.1)
          (readRetR0 s.abi m_bs.1.1) .ok vmF := by
        rw [halike.rest] at hreads_bs
        exact ⟨hreads_bs.exit, hreads_bs.abort, hreads_bs.cu, hreads_bs.haltPc, hreads_bs.r0⟩
      have hside_vmF : m_bs.2 = .of vmF := by
        rw [halike.rest] at hside_bs; exact hside_bs
      refine ⟨k_bs, m_bs, vmF_bs, hk_bs, hstep_bs, hret_bs, hreads_vmF, hHR_bs, hside_vmF, ?_, ?_⟩
      · intro p hne
        by_cases hw_p : runWrites T.prog V sys fuel vm p
        · exact (hfol.stored p hw_p).symm
        · obtain ⟨h1, h2⟩ := hfol.kept p hw_p
          rw [h2, h1]
          exact byteAt_replaceExt_ne vm.mem bs hne
      · intro o
        have hnw_o : ¬ runWrites T.prog V sys fuel vm (.ext i o) := fun hw_o => hnw ⟨o, hw_o⟩
        exact (hfol.kept (.ext i o) hnw_o).2
    · cases habs

/-- **Bridge to the real lazy host `C`'s run `m_ok` (x86-64).**

Whenever an `X64TraceTouched` recording of the REAL lazy host `concreteX64LazyHost C`'s execution
`(k, m_ok)` does not touch unused soft-closed account `i` (`¬ Touched ext[i].vaddr.toBitVec`),
`m_ok` is identically equal to the cut-host return state `m_cut` (`m_ok = m_cut ∧ k = k₂`) and
every row of account `i` remains physically at `len = 0#64` in `m_ok`'s own memory. -/
theorem image_x64_skew_lazy_closed_of_untouched (C : Capacity)
    (T : Text) (o : OptPreset) {order : Array UInt32} {s : Site}
    (hRetOut : ¬ (s.abi.codeBase.toNat ≤ s.abi.retAddr.toNat ∧ s.abi.retAddr.toNat < s.abi.codeBase.toNat + s.abi.codeLen))
    (hcode : 3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31)
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hmemSys : MemorySyscalls sys)
    (hmet : SyscallsMetered sys)
    (hwf : AbiWf s.abi) (hroom : StackRoom s.abi T.cfg)
    (hfits : (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size ≤ s.abi.codeLen)
    (hmem : s.abi.answers = true → X64OpSimCall.AnswersMem sys T.cfg)
    {fuel : Nat} {vm vmF : VmState} {m₀ m_ok : HostedState} {k : Nat}
    {map0 : PageNum → Option Mapping} {Touched : BitVec 64 → Prop} {L₀ : HostLayout} {i : Nat} {V : SysView}
    (hvm : T.Starts vm)
    (hfix₀ : MapFixed map0 m₀.1.1)
    (hnoExec : NoExecOutside s.arch.profile.feat (oracleEnv s.abi) map0)
    (hEnt : Entered (concreteX64Host (ver := T.ver) C hmemSys hwf hroom hfits hmem) vm m₀)
    (hL0 : LayoutOf s.abi L₀)
    (hmap : GuestMapped T.ver s.arch.profile.feat (oracleEnv s.abi) L₀ vm.mem m₀.1.1 (ReadMap C))
    (hserv : L₀.Servable s.arch.profile.feat (oracleEnv s.abi) vm.mem m₀.1.1)
    (hun : UnusedSys i V sys) (hlike : SysLike V sys sys)
    (hi : i < vm.mem.extRegions.size) (hpos : 0 < (vm.mem.extRegions[i]!).data.size)
    (hclosed : SoftClosedRow L₀ vm.mem i)
    (hrun : Sbpf.runFuel T.prog sys fuel vm = .halt .ok vmF)
    (hnr : ¬ ∃ off, runReads T.prog V sys fuel vm (.ext i off))
    (hnw : ¬ ∃ off, runWrites T.prog V sys fuel vm (.ext i off))
    (hTr : X64TraceTouched s.arch C (oracleEnv s.abi)
      (concreteX64Host (ver := T.ver) C hmemSys hwf hroom hfits hmem).call Touched k m₀ m_ok)
    (hret : atCleanReturn s.abi m_ok.1.1)
    (hnot : ¬ Touched (vm.mem.extRegions[i]!).vaddr.toBitVec) :
    let va₀ := (vm.mem.extRegions[i]!).vaddr.toBitVec
    HostReads s.abi (truncExt vmF.mem i) m_ok.1.1 (ReadMap (cutCap C (· = va₀))) ∧
    ∃ L_ok,
      AccountsAt (fun k e => e.At m_ok.1.1.proc.mm.mem (Addr.add ((oracleEnv s.abi).field64 m_ok.1.1.proc.mm.mem 0x108) (32 * k)))
        m_ok.1.1.proc.mm.mem.readByte ((oracleEnv s.abi).field64 m_ok.1.1.proc.mm.mem 0x110) (truncExt vmF.mem i) L_ok
        (ReadMap (cutCap C (· = va₀))) ∧
      ∀ r, r < L_ok.count → L_ok.home r = .ext i →
        (L_ok.ext r).len = 0#64 ∧
        rd64 m_ok.1.1.proc.mm.mem ((Addr.add ((oracleEnv s.abi).field64 m_ok.1.1.proc.mm.mem 0x108) (32 * r)).add 8) = 0#64 := by
  intro va₀
  obtain ⟨⟨k₂, m_cut, _, _, _, huniqCut, _, hHR_cut, _, L_cut, hAcc_cut, hZero_cut⟩, _⟩ :=
    image_x64_skew_lazy_unused_independent C T o hRetOut hcode hsys hmemSys hmet hwf hroom hfits hmem
      hvm hfix₀ hnoExec hEnt hL0 hmap hserv hun hlike hi hpos hclosed hrun hnr hnw
  have hstep_cut : StepN (concreteX64Host (ver := T.ver) (cutCap C (· = va₀)) hmemSys hwf hroom hfits hmem).machine k m₀ m_ok :=
    x64TraceTouched_stepN_cut hmemSys hnot hTr
  obtain ⟨heq, _⟩ := huniqCut k m_ok hstep_cut hret
  rw [heq]
  exact ⟨hHR_cut, L_cut, hAcc_cut, hZero_cut⟩

#trjitt_verify_axioms concreteX64LazyHost
#trjitt_verify_axioms x64GuestMapped_truncExt
#trjitt_verify_axioms x64TraceTouched_stepN_cut
#trjitt_verify_axioms image_x64_skew_lazy_touched
#trjitt_verify_axioms image_x64_skew_lazy_unused_independent
#trjitt_verify_axioms image_x64_skew_lazy_closed_of_untouched

end Trjitt.Backend.X64SkewWholeTouched
