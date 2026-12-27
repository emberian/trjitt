-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64SkewRunWitness
import Trjitt.Backend.X64SkewReadWitness

/-! A valid scalar miss excludes the memory premise of the ordinary ABI
on the same bytes. In particular there is no escape by choosing a different
hidden layout for GuestMapped at that entry. -/
namespace Trjitt.Backend.SkewReadTrace
open Sbpf Emit.MemAndCallSim X64HostOracle

variable {x : Access} {m : GuestMem} {L K : HostLayout} {ver : Version}
  {P : HostLayout → GuestMem → Prop}

private theorem no_eager (valid : x.Valid m) (miss : ¬ L.LoadHit m x.addr x.width)
    (ok : TableOk K m) (cnt : K.count = L.count)
    (words : ∀ i, i < K.count →
      (K.ext i).vmAddr = (L.ext i).vmAddr ∧ (K.ext i).len = (L.ext i).len) : False := by
  apply miss
  rcases ok.loadHit valid.ok with flat | ⟨i, c, fits⟩
  · exact .inl flat
  · obtain ⟨v, n⟩ := words i c.lt
    rw [v,n] at fits
    refine .inr ⟨i, ⟨by rw [← cnt]; exact c.lt, by rw [← v]; exact c.le, ?_⟩, fits⟩
    intro j lt bound
    rw [← cnt] at bound
    rw [← (words j bound).1]
    exact c.last j lt bound

theorem x64_excludes_eager {feat : ZellicX86.Features} {env : HostEnv} {s : ZellicX86.State}
    (h : GuestMapped ver feat env L m s P) (valid : x.Valid m)
    (miss : ¬ L.LoadHit m x.addr x.width) :
    ¬ ∃ K, GuestMapped ver feat env K m s := by
  rintro ⟨K, eager⟩
  have cnt : K.count = L.count := by
    have e := congrArg BitVec.toNat (eager.ext_count.symm.trans h.ext_count)
    have a := h.owned_canon _ .table
    have b := eager.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at a b
    dsimp only at a b
    simp only [BitVec.toNat_ofNat] at e
    omega
  have ptr := eager.ext_ptr.symm.trans h.ext_ptr
  apply no_eager valid miss eager.ext_ok cnt
  intro i hi
  obtain ⟨v,n,_⟩ := eager.ext_at i hi
  rw [ptr] at v n
  have old := h.ext_at i (by omega)
  exact ⟨v.symm.trans old.1, n.symm.trans old.2.1⟩

theorem arm64_excludes_eager {env : Arm64HostOracle.HostEnv} {s : ArmState}
    (h : Arm64HostOracle.GuestMapped ver env L m s P) (valid : x.Valid m)
    (miss : ¬ L.LoadHit m x.addr x.width) :
    ¬ ∃ K, Arm64HostOracle.GuestMapped ver env K m s := by
  rintro ⟨K, eager⟩
  have cnt : K.count = L.count := by
    have e := congrArg BitVec.toNat (eager.ext_count.symm.trans h.ext_count)
    have a := h.owned_canon _ .table
    have b := eager.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at a b
    dsimp only at a b
    simp only [BitVec.toNat_ofNat] at e
    omega
  have ptr := eager.ext_ptr.symm.trans h.ext_ptr
  apply no_eager valid miss eager.ext_ok cnt
  intro i hi
  obtain ⟨v,n,_⟩ := eager.ext_at i hi
  rw [ptr] at v n
  have old := h.ext_at i (by omega)
  exact ⟨v.symm.trans old.1, n.symm.trans old.2.1⟩

open Example (load once)
open SkewImageWitness (initial)

theorem both_miss :
    (¬ ∃ K, GuestMapped .v3 X64Target.arch.profile.feat X64ServingHost.LazyReader.FirstExample.env K initial.mem X64ServingHost.LazyReader.FirstExample.caller) ∧
    (¬ ∃ K, Arm64HostOracle.GuestMapped .v3 Arm64SlowMem.LoadRun.Pair.env K initial.mem Arm64SlowMem.LoadRun.Pair.state) := by
  have valid : load.Valid initial.mem := by decide +kernel
  refine ⟨x64_excludes_eager X64ServingHost.LazyReader.FirstExample.caller_inv.mapped valid ?_,
    arm64_excludes_eager Arm64SlowMem.LoadRun.Pair.mapped valid once.2.2.1⟩
  have c : Candidate X64ServingHost.LazyReader.FirstExample.rows load.addr 1 :=
    ⟨by decide, by decide, fun j a b => by change j < 2 at b; omega⟩
  exact valid.miss Example.ready.2 c (by unfold Short; decide +kernel)

#trjitt_verify_axioms x64_excludes_eager
#trjitt_verify_axioms arm64_excludes_eager
#trjitt_verify_axioms both_miss
end Trjitt.Backend.SkewReadTrace
