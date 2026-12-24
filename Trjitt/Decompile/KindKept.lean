-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep
import Trjitt.Decompile.KindInner
import Trjitt.Decompile.KindObeys
import Trjitt.Decompile.KindUndo

/-!
# What synthesized code is worth to the runtime

`kept_kind_sound`: run the code that `keepKind` gives in place of the program, with the runtime's built-in system calls, and with calls into other programs as the host
makes them. If it ends with `r0 = 1`, the program would have ended well with the same result, units, return data and accounts. If it ends in any other way, `undoProg` puts
every account back. Where the program calls others the code keeps no journal (`Lay.free`): then the host puts the accounts back from a copy that it made before. This holds
for all code of the type `KeptKind`: there is nothing to check when it is made or used.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- **What synthesized code is worth.** `p`: how the runtime starts the program; `q`: how the host starts the code, on the same memory. `inner`: what the host does for
calls into other programs, and what it promises of that. -/
theorem kept_kind_sound {P : Loaded} {L : Lims} (k : KeptKind P L) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false)
    (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) {inner : SyscallHandler} (hi : Obeys inner innerSpec) {p q z : VmState} (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt)
    (hq : CodeStarts k.synth.code k.synth.lay p q) {n : Nat} {e : ExitCode} (hn : (n + 1) * nodeFuel < 2 ^ 62)
    (hrun : runFuel k.synth.code (metered (veiled (withInner (solanaBuiltinSyscallHandler c) inner invokes) runtimeSpec k.synth.lay) k.synth.lay.units) n q = .halt e z) :
    (e = .ok → z.getReg 0 = 1 →
      ∃ f y, (∀ g, runFuel P.prog (withInner (solanaBuiltinSyscallHandler c) inner invokes) (f + g) p = .halt .ok y) ∧ SameEnd k.synth.lay y z) ∧
      (k.synth.lay.free = false → ∀ (sys : SyscallHandler) (u : VmState), UndoStarts k.synth.lay z.mem u →
        ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem) := by
  obtain ⟨g1, g2⟩ := k.synth.sound (with_calls_obeys (builtin_obeys c hg hd) hi invokes) hp hcu hq hn hrun
  exact ⟨g2, fun hf sys u hu => undo_sound k.synth.layOk g1.1 hf g1 hu⟩

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.kept_kind_sound
