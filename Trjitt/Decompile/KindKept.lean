-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep
import Trjitt.Decompile.KindObeys
import Trjitt.Decompile.KindUndo

/-!
# What synthesized code is worth to the runtime

`kept_kind_sound`: run the code that `keepKind` gives in place of the program, with the runtime's built-in system calls. If it ends with `r0 = 1`, the program
would have ended well with the same result, units, return data and accounts. If it ends in any other way, `undoProg` puts every account back. This holds for all code
of the type `KeptKind`: there is nothing to check when it is made or used.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- **What synthesized code is worth.** `p`: how the runtime starts the program; `q`: how the host starts the code, on the same memory. -/
theorem kept_kind_sound {P : Loaded} {L : Lims} (k : KeptKind P L) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false)
    (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) {p q z : VmState} (hp : Starts P.prog L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts k.synth.code p q) {n : Nat} {e : ExitCode}
    (hn : (n + 1) * nodeFuel < 2 ^ 62) (hrun : runFuel k.synth.code (metered (solanaBuiltinSyscallHandler c) k.synth.lay.units) n q = .halt e z) :
    (e = .ok → z.getReg 0 = 1 → ∃ f y, (∀ g, runFuel P.prog (solanaBuiltinSyscallHandler c) (f + g) p = .halt .ok y) ∧ SameEnd k.synth.lay y z) ∧
      ∀ (sys : SyscallHandler) (u : VmState), UndoStarts k.synth.lay z.mem u → ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem := by
  obtain ⟨g1, g2⟩ := k.synth.sound (builtin_obeys c hg hd) hp hcu hq hn hrun
  refine ⟨g2, fun sys u hu => ?_⟩
  have hW : World L z.mem := by
    obtain ⟨es, hJ⟩ := g1
    exact hp.world.same hJ.takes.lay
  exact undo_sound k.synth.layOk hW g1 hu

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.kept_kind_sound
