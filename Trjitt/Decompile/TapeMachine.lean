-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeRun
import Trjitt.Decompile.TapeNative
import Trjitt.Backend.Arm64TxRunUniversal

/-!
# Kept paths as machine code

`arm64_paths_run` is `x64_paths_run` (`TapeRun.lean`) for ARM64. `native_x64`, `native_arm64`: what the library compiles for a kept path are the images
these two speak of, and `lowerTapes_compiled`: they are images of checked code.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert Trjitt.Ir Trjitt.Backend
open Trjitt.Backend.X64PlannerCover (planOf)
open Trjitt.Backend.X64ProgramWitness (TxBegins)

section
variable {Ps : Array Prog} {D : Dag} {paths : Array Path} {text : ByteArray} {prog : VerifiedProgram} {C : PathCode} {M : Mem} {sys : SyscallHandler} {fuel : Nat} {vm vmF : VmState} {code : ExitCode}

/-- **Kept paths on ARM64**, for the image of either pipeline, called wherever the placement `P` has it. -/
theorem arm64_paths_run (H : Compiled Ps D paths text prog C) (o : OptPreset) (hcode : (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code.size ≠ 0)
    (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hD : C.acts.derives = true → Derives sys) (ra : BitVec 64) {P : Arm64ProgramSim.TxPlacement}
    (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (hP : P.Wf (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code (.forVersion .v0) vm.mem) (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hG : Given Ps prog C M vm) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    Arm64ProgramWitness.TxRunsMemAt P .v0 (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code hsys hmem ra vm code vmF ∧ Follows Ps paths C M code vmF := by
  refine ⟨?_, compiled_follows H hD S hG hrun⟩
  have T := H.starts S
  generalize e : irOf o prog text = ir at hcode hP ⊢
  exact Arm64ProgramWitness.target_tx_run_mem_at H.verified (targetConfigWf_forVersion .v0) H.small (some o) #[] e.symm hsys hwf ra hmem hcode fuel hP T hrun

/-- **Stamped kept paths on ARM64**, for the image of either pipeline, called wherever the placement `P` has it. -/
theorem arm64_stamped_paths_run {assumed : List Fact} (H : CompiledAssuming Ps D paths text prog C assumed) (o : OptPreset)
    (hcode : (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code.size ≠ 0)
    (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hD : C.acts.derives = true → Derives sys) (ra : BitVec 64) {P : Arm64ProgramSim.TxPlacement}
    (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (hP : P.Wf (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code (.forVersion .v0) vm.mem)
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hG : Given Ps prog C M vm)
    (hAss : ∀ T, Values Ps D M T → ∀ f ∈ assumed, f.Holds Ps D T) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    Arm64ProgramWitness.TxRunsMemAt P .v0 (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code hsys hmem ra vm code vmF ∧ Follows Ps paths C M code vmF := by
  refine ⟨?_, compiled_assuming_follows H hD S hG hAss hrun⟩
  have T := H.starts S
  generalize e : irOf o prog text = ir at hcode hP ⊢
  exact Arm64ProgramWitness.target_tx_run_mem_at H.verified (targetConfigWf_forVersion .v0) H.small (some o) #[] e.symm hsys hwf ra hmem hcode fuel hP T hrun

/-- What `nativeOf` gives for x86-64 is the image of `x64_paths_run`. -/
theorem native_x64 {o : OptPreset} {b : ByteArray} (h : nativeOf o 2 prog text = .ok b) :
    b = (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code ∧ 3 * (X64Emit.compileX64 (irOf o prog text) (planOf (irOf o prog text))).code.size < 2 ^ 31 := by
  unfold nativeOf at h
  rw [OptPreset.runIr_eq] at h
  dsimp only at h
  change (if (2 : UInt32) = 1 then _ else if (2 : UInt32) = 2 then (if 3 * (codeFor 2 #[] (irOf o prog text) (planOf (irOf o prog text))).size < 2 ^ 31 then Except.ok (codeFor 2 #[] (irOf o prog text) (planOf (irOf o prog text))) else _) else _) = _ at h
  generalize irOf o prog text = ir at h ⊢
  have e : codeFor 2 #[] ir (planOf ir) = (X64Emit.compileX64 ir (planOf ir)).code := by
    show (X64Safe.compileIn #[] _ _).code = _
    rw [X64Safe.compileIn_eq]; rfl
  rw [ite_eq_right (by decide), ite_eq_left rfl] at h
  split at h
  · rename_i hc
    cases h
    exact ⟨e, by rw [← e]; exact hc⟩
  · cases h

/-- ... and for ARM64 that of `arm64_paths_run`. -/
theorem native_arm64 {o : OptPreset} {b : ByteArray} (h : nativeOf o 1 prog text = .ok b) :
    b = (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code ∧ (Arm64TargetCompile.compileArm64Target #[] (irOf o prog text) (planOf (irOf o prog text))).code.size ≠ 0 := by
  unfold nativeOf at h
  rw [OptPreset.runIr_eq] at h
  dsimp only at h
  change (if (1 : UInt32) = 1 then (if (codeFor 1 #[] (irOf o prog text) (planOf (irOf o prog text))).size ≠ 0 then Except.ok (codeFor 1 #[] (irOf o prog text) (planOf (irOf o prog text))) else _) else _) = _ at h
  generalize irOf o prog text = ir at h ⊢
  have e : codeFor 1 #[] ir (planOf ir) = (Arm64TargetCompile.compileArm64Target #[] ir (planOf ir)).code := by unfold codeFor compileFor; rw [ite_eq_left (by decide)]
  rw [ite_eq_left rfl] at h
  split at h
  · rename_i hc
    cases h
    exact ⟨e, by rw [← e]; exact hc⟩
  · cases h

/-- What `lowerTapes` gives is checked, and its paths are the tapes. -/
theorem lowerTapes_compiled {ts : Array FissionTape} {r : Ready} (h : lowerTapes Ps ts = .ok r) :
    Compiled Ps r.plan.dag r.plan.paths r.text r.prog r.code ∧ r.plan.paths.size = ts.size ∧ ∀ n, n < ts.size → r.plan.paths[n]!.t = ts[n]! := by
  unfold lowerTapes at h
  cases hp : mergeTapes ts with
  | error e => rw [hp] at h; cases h
  | ok p =>
  rw [hp] at h
  cases hk : exploredOf Ps p.dag with
  | error e => simp only [bind, Except.bind, hk] at h; cases h
  | ok known =>
  cases hl : lowerWith Ps known p with
  | error e => simp only [bind, Except.bind, hk, hl] at h; cases h
  | ok L =>
  simp only [bind, Except.bind, hk, hl] at h
  split at h
  · cases h
  · rename_i prog hv
    split at h
    · rename_i hc
      cases h
      obtain ⟨c1, c2, c3⟩ := hc
      have hs : p.paths.size = ts.size := by rw [← c3]; simp
      refine ⟨⟨hv, c1, c2⟩, hs, fun n hn => ?_⟩
      have h1 : n < p.paths.size := by omega
      rw [getElem!_pos p.paths n h1, getElem!_pos ts n hn]
      simp only [← c3, Array.getElem_map]
    · cases h

/-- When `lowerTapes` emits a stamped entrypoint `st`, it satisfies `CompiledAssuming`, `fullDominates`, and `assumedCovered`. -/
theorem lowerTapes_stamped_compiled {ts : Array FissionTape} {r : Ready} {st : StampedReady}
    (h : lowerTapes Ps ts = .ok r) (hst : r.stamped = some st) :
    CompiledAssuming Ps r.plan.dag r.plan.paths st.text st.prog st.code st.assumed ∧
      fullDominates Ps r.prog r.plan.dag r.code st.assumed = true ∧
      assumedCovered r.plan.dag st.assumed st.accts.toList = true := by
  unfold lowerTapes at h
  cases hp : mergeTapes ts with
  | error e => rw [hp] at h; cases h
  | ok p =>
  rw [hp] at h
  cases hk : exploredOf Ps p.dag with
  | error e => simp only [bind, Except.bind, hk] at h; cases h
  | ok known =>
  cases hl : lowerWith Ps known p with
  | error e => simp only [bind, Except.bind, hk, hl] at h; cases h
  | ok L =>
  simp only [bind, Except.bind, hk, hl] at h
  split at h
  · cases h
  · rename_i prog hv
    split at h
    · cases h
      dsimp only at hst
      unfold buildStampedReady at hst
      dsimp only at hst
      split at hst
      · cases hst
      · split at hst
        · cases hst
        · split at hst
          · cases hst
          · rename_i Lst _ progSt hvSt
            split at hst
            · rename_i hok
              cases hst
              exact ⟨⟨hvSt, hok.1, hok.2.1⟩, hok.2.2.1, hok.2.2.2⟩
            · cases hst
    · cases h

end

#trjitt_verify_axioms arm64_paths_run
#trjitt_verify_axioms arm64_stamped_paths_run
#trjitt_verify_axioms native_x64
#trjitt_verify_axioms native_arm64
#trjitt_verify_axioms lowerTapes_compiled
#trjitt_verify_axioms lowerTapes_stamped_compiled

end Trjitt.Decompile.TapeCode
