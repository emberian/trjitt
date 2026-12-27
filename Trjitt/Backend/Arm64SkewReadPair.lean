-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64SkewReadSlot
import Trjitt.Backend.Arm64SkewRunWitness

/-! Two loads of the same initially unavailable bytes. The first load
establishes exactly the mapping for the second. The resulting execution
has exactly one host transition and no new invocation between the loads. -/
namespace Trjitt.Backend.Arm64SlowMem.LazyReader
open Sbpf Ir Arm64HostOracle SkewReadTrace
open X64HostOracle (HostLayout HostSide Capacity Opens)

/-- Composing a miss and a repeated access retains the physical call.
The second visit must be pure ISA under the actual first result. -/
theorem repeat_read {C : Capacity} {m : GuestMem} {L K M : HostLayout} {x : Access}
    {g : HostSide} {s t z : ArmState} {j : Nat} {xs ys : List Nat}
    {ver : Version} {env : HostEnv} {sys : SyscallHandler} {hwf : EnvWf env}
    {hsys : MemorySyscalls sys} {hmem : env.answers = true → MemSyscalls.BuiltinMem sys}
    (valid : x.Valid m) (miss : ¬ L.LoadHit m x.addr x.width) (req : Opens C L x.addr x.width j)
    (first : Visit (probes C m ver env hwf hsys hmem) L x g s t K xs)
    (second : Visit (probes C m ver env hwf hsys hmem) K x g t z M ys) :
    K = L.openRow C j ∧ M = L.openRow C j ∧ xs = [j] ∧ ys = [] ∧
    Once (probes C m ver env hwf hsys hmem) L x j g s z ∧
    Run C m L [x,x] M [j] := by
  cases first with
  | hit fit => exact absurd fit miss
  | @ask row one =>
    have ⟨_,_,_,_,_,_,_,call,_⟩ := one
    have equal := ((probes C m ver env hwf hsys hmem).sound call valid).2.2.1.cand.unique req.cand
    subst row
    have hit := req.hit m
    cases second with
    | hit _ last =>
      exact ⟨rfl,rfl,rfl,rfl,one.after last,.openOne miss req hit (.hit hit (.done _))⟩
    | ask two =>
      obtain ⟨_,_,_,_,_,_,_,again,_⟩ := two
      exact absurd hit ((probes C m ver env hwf hsys hmem).sound again valid).2.1

#trjitt_verify_axioms repeat_read
end Trjitt.Backend.Arm64SlowMem.LazyReader

namespace Trjitt.Backend.Arm64SlowMem.LoadRun.Pair
open Sbpf Ir Tactics.FrameSpec Tactics.LnsymSim Emit.MemAndCallSim
open Emit.Arm64BranchFrames Arm64Emit Arm64IsaLemmas Arm64HostOracle
open TargetCfgSim Arm64SliceSim Arm64MemCallProofs Arm64Relocation
open X64HostOracle (HostLayout HostSide SkewTableOk Opens)
open SkewReadTrace.Example (cap shut load opened once)
open SkewImageWitness (initial account)
open LazyReader (Visit Once probes NoBypass)

set_option maxRecDepth 20000

private theorem placement : CodeBufExtends first code ∧ CodeBufExtends both code := by
  have grow : CodeBufExtends first both := by
    refine ⟨?_, both.fixups.toList.drop 2, by decide +kernel, by decide +kernel⟩
    unfold CodeBuf.IsPrefix
    decide +kernel
  have tail : CodeBufExtends both code :=
    (Arm64Call.emitWords_ext both (fastWords false)).trans
      (Arm64Call.emitWords_ext fast (lazyLoadHelperWords .v3))
  exact ⟨grow.trans tail,tail⟩

def reader := probes cap initial.mem .v3 env wf chargeOne_admitted.1.memory (fun e => absurd e (by decide))

/-- A positive execution to word fourteen. Both destination writes read
eleven. The physical length cells, not merely a logical receipt, show zero
for the untouched header and eight for the account. -/
theorem one_callback (g : HostSide) :
    (shut.ext 0).len = 0 ∧ (shut.ext 1).len = 0 ∧ ¬ shut.LoadHit initial.mem account 8 ∧
    stepPackedIr ir chargeOne st = .cont mid ∧ stepPackedIr ir chargeOne mid = .cont last ∧
    ∃ t, Once reader shut load 1 g state t ∧
      (∃ k, 0 < k ∧ StepN (oracleMachine host) k (state,g) (t,g)) ∧
      SkewReadTrace.Run cap initial.mem shut [load,load] opened [1] ∧
      r .PC t = wordAddr base 14 ∧ r (.GPR 1#5) t = 11 ∧ r (.GPR 4#5) t = 11 ∧
      r (.GPR xCu) t = 5 ∧ Frame .v3 env (SkewTableOk cap) opened top initial.mem t ∧
      read_mem_bytes 8 0x500008 t = 0 ∧ read_mem_bytes 8 0x500028 t = 8 := by
  have valid : load.Valid initial.mem := by decide +kernel
  have miss : ¬ shut.LoadHit initial.mem account 8 := once.2.2.1
  have req : Opens cap shut account 8 1 :=
    ⟨⟨by decide, by decide, fun j a b => by change j < 2 at b; omega⟩,by decide +kernel⟩
  have safe : NoBypass shut initial.mem account 8 := by
    intro _ i hi _
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide +kernel
  have mem : env.answers = true → MemSyscalls.BuiltinMem chargeOne := fun e => absurd e (by decide)
  obtain ⟨g1,u,K,xs,run1,rel1,at1,f1⟩ :=
    LazyReader.slot (ir := ir) (st := st) (emv := layout) (b := {}) (w := .b8)
      (dst := 3) (src := 2) (off := 0) (n := 1) (acct := 1) (x := 11) (i := 0)
      (T := top) (C := cap) (L := shut) (base := base) (env := env) (s := state)
      linked chargeOne_admitted.1.memory mem g (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl boundary .empty rfl placement.1 atStart (helper state atStart.1) wf pre
      (by decide +kernel) valid safe
  have which : K = opened := by
    have copy := run1
    cases copy with
    | hit fit => exact absurd fit miss
    | @ask row one =>
      obtain ⟨_,_,_,_,_,_,_,call,_⟩ := one
      have eq := ((probes cap initial.mem ir.version env wf chargeOne_admitted.1.memory mem).sound
        call valid).2.2.1.cand.unique req.cand
      subst row
      rfl
  subst K
  have safe' : NoBypass opened initial.mem account 8 := fun no => (no (req.hit _)).elim
  have wf1 : CodeBufFixupsWf first := relocOk_wf (offs := offsets) (by decide +kernel)
  obtain ⟨g2,t,M,ys,run2,rel2,at2,f2⟩ :=
    LazyReader.slot (ir := ir) (st := mid) (emv := layout) (b := first) (w := .b8)
      (dst := 0) (src := 2) (off := 0) (n := 0) (acct := 1) (x := 11) (i := 7)
      (T := top) (C := cap) (L := opened) (base := base) (env := env) (s := u)
      linked chargeOne_admitted.1.memory mem g (by decide +kernel) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl rel1 wf1 (by decide +kernel) placement.2 at1 (helper u at1.1) wf f1
      (by decide +kernel) valid safe'
  rw [version] at run1 run2 f2
  obtain ⟨_,equal,_,_,single,trace⟩ := LazyReader.repeat_read valid miss req run1 run2
  subst M
  exact ⟨rfl,rfl,miss,g1,g2,t,single,(single.steps valid).1,trace,at2.2,
    rel2.2.2 ⟨0,by decide⟩,rel2.2.2 ⟨3,by decide⟩,rel2.2.1,f2,
    (f2.host.mapped.ext_at 0 (by decide)).2.1,(f2.host.mapped.ext_at 1 (by decide)).2.1⟩

#trjitt_verify_axioms one_callback
end Trjitt.Backend.Arm64SlowMem.LoadRun.Pair
