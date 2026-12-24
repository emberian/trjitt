-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiWitnessImages

/-!
# A program that calls a program, compiled and run

Two programs and a small runtime. The callee has the runtime write 35 into an account and returns the same byte. The caller calls it, adds the byte it returned to the one
it now finds in the account, takes 70 away and ends with that as its result, so it succeeds only if both came back. `call_x64` and `call_arm64`: a run of the caller's image, with a run of the
callee's image inside, ends that way. Nothing is assumed. `no_deeper`: where calls may go no level deeper, the caller ends at the call.
-/

namespace Trjitt.CpiWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved Trjitt.Cpi Trjitt.CpiNative

set_option autoImplicit false

theorem setting_x64 (arch : X64Arch) : X64.Setting arch programs runtime fun _ _ _ => X64HostOracle.memoryHost _ _ _ own_memory :=
  ⟨runtime_wf, starts, fun _ _ _ => X64HostOracle.memoryHost_serves _ _ _ own_memory, small_x64⟩

/-- **A run of machine code inside a run of machine code, x86-64.** The runtime calls the caller's image. It comes back with the units, the account and the return data as
    a run of the callee's image left them. -/
theorem call_x64 (arch : X64Arch) : ∃ (a : X64Adequacy.X64Abi) (m m' : X64AdequacyBundle.HostedState) (k : Nat) (l : Left),
    X64.Called arch a (programs false) (start 2000 before) m ∧
    StepN (X64.machine arch programs runtime (fun _ _ _ => X64HostOracle.memoryHost _ _ _ own_memory) 1 false a) k m m' ∧
    X64Adequacy.atCleanReturn a m'.1.1 ∧ X64.Shown a m' (.ok l) ∧ Done 988 l := by
  obtain ⟨vm, hrun, hd⟩ := guest_run
  obtain ⟨a, m, wf, room, fits, quiet, C⟩ := X64.enter arch (programs false) (small_x64 false) (begins false (d := before) (cu := 2000) rfl)
  obtain ⟨k, m', -, h1, h2, h3, h4⟩ := cpi_image_x64 (setting_x64 arch) 1 false wf room fits (fun h => by rw [quiet] at h; cases h) (begins false rfl).start C units hrun
  exact ⟨a, m, m', k, .of vm, C, h1, h2, X64.shown_of h3 h4, hd⟩

theorem setting_arm64 : Arm64.Setting programs runtime fun _ _ _ hw => Arm64SlowMem.memoryHost _ _ hw own_memory :=
  ⟨runtime_wf, starts, fun _ _ _ _ => Arm64SlowMem.memoryHost_serves _ _ _ own_memory, small_arm64⟩

/-- **The same on ARM64.** -/
theorem call_arm64 : ∃ (p : Arm64AdequacyBundle.Arm64Site) (env : Arm64HostOracle.HostEnv) (m m' : Arm64AdequacyBundle.ArmHostedState) (k : Nat) (l : Left),
    Arm64.Called p env (programs false) (start 2000 before) m ∧
    StepN (Arm64.machine programs runtime (fun _ _ _ hw => Arm64SlowMem.memoryHost _ _ hw own_memory) 1 false env) k m m' ∧
    Arm64AdequacyBundle.atCleanReturn p m' ∧ Arm64.Shown p env m' (.ok l) ∧ Done 988 l := by
  obtain ⟨vm, hrun, hd⟩ := guest_run
  obtain ⟨p, env, m, C⟩ := Arm64.enter (programs false) (small_arm64 false p0).1 (begins false (d := before) (cu := 2000) rfl)
  obtain ⟨k, m', -, h1, h2, h3, h4⟩ := cpi_image_arm64 setting_arm64 1 false (begins false rfl).start C units hrun
  exact ⟨p, env, m, m', k, .of vm, C, h1, h2, Arm64.shown_of h3 h4, hd⟩
where p0 : Arm64AdequacyBundle.Arm64Site := ⟨0, 0, 0, 0⟩

#trjitt_verify_axioms guest_run
#trjitt_verify_axioms no_deeper
#trjitt_verify_axioms call_x64
#trjitt_verify_axioms call_arm64

end Trjitt.CpiWitness
