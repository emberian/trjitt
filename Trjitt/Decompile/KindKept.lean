-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep
import Trjitt.Decompile.KindObeys
import Trjitt.Decompile.KindCodeSound
import Trjitt.Decompile.KindUndo

/-!
# What a kept kind of runs is worth

`keepKind` (`KindKeep.lean`) gives only what both checks accepted. `kept_kind_sound`: run its code in place of the program, with the runtime's
built-in system calls. If it ends with `r0 = 1`, the program would have ended well with the same result, units, return data and accounts. If it ends in
any other way, `undoProg` puts every account back.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

theorem accept_checked {P : VerifiedProgram} {L : Lims} {cert : KCert} {text : ByteArray} {notes : Notes} {Q : VerifiedProgram} (h : acceptKind P L cert text notes = .ok Q) :
    certifyKind P L builtinSpec cert = true ∧ verifyProgramWithConfig P.version text 0 (.forVersion P.version) = .ok Q ∧
      codeOk Q L builtinSpec P.version cert.graph notes = true ∧ text.size / 8 < 2 ^ 23 := by
  unfold acceptKind at h
  split at h
  · cases h
  · rename_i Q' hv
    split at h
    · rename_i hc
      split at h
      · rename_i hk
        cases h
        exact ⟨hc, hv, hk.1, hk.2⟩
      · cases h
    · cases h

theorem try_checked {P : Loaded} {J : KindJob} {seen : Seen} {good : Nat} {apart : Bool} {k : KeptKind} (h : tryKind P J seen good apart = .ok k) :
    acceptKind P.prog J.lims k.cert k.text k.notes = .ok k.code := by
  unfold tryKind at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hq
    cases h
    exact hq

theorem keep_checked {P : Loaded} {J : KindJob} {k : KeptKind} (h : keepKind P J = .ok k) : acceptKind P.prog J.lims k.cert k.text k.notes = .ok k.code := by
  unfold keepKind at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i hk
    cases h; exact try_checked hk
  · split at h
    · rename_i hk
      cases h; exact try_checked hk
    · cases h

/-- **What a kept kind is worth.** `p`: how the runtime starts the program; `q`: how the host starts the code, on the same memory. -/
theorem kept_kind_sound {P : Loaded} {J : KindJob} {k : KeptKind} (h : keepKind P J = .ok k) (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false)
    (hd : ∀ m, (c.crypto.sha256 m).size ≤ 32) {p q z : VmState} (hp : Starts P.prog J.lims p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts k.code p q) {n : Nat} {e : ExitCode}
    (hn : (n + 1) * k.cert.fuel < 2 ^ 62) (hrun : runFuel k.code (metered (solanaBuiltinSyscallHandler c) k.notes.lay.units) n q = .halt e z) :
    (e = .ok → z.getReg 0 = 1 → ∃ f y, (∀ g, runFuel P.prog (solanaBuiltinSyscallHandler c) (f + g) p = .halt .ok y) ∧ SameEnd k.notes.lay y z) ∧
      ∀ (sys : SyscallHandler) (u : VmState), UndoStarts k.notes.lay z.mem u → ∃ f w, (∀ g, runFuel undoProg sys (f + g) u = .halt .ok w) ∧ SameAccounts w.mem p.mem := by
  obtain ⟨h1, -, h3, -⟩ := accept_checked (keep_checked h)
  obtain ⟨g1, g2⟩ := code_sound (builtin_obeys c hg hd) h1 h3 hp hcu hq hn hrun
  refine ⟨g2, fun sys u hu => ?_⟩
  have hY : k.notes.lay.wf J.lims = true := by
    unfold codeOk at h3
    simp only [Bool.and_eq_true] at h3
    exact h3.1.1.1.2
  have hW : World J.lims z.mem := by
    obtain ⟨es, hJ⟩ := g1
    exact hp.world.same hJ.takes.lay
  exact undo_sound hY hW g1 hu

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.kept_kind_sound
