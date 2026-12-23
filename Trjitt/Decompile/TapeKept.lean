-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.TapeMachine
import Trjitt.Decompile.TapeKeep
import Trjitt.Decompile.FissionBudget

/-!
# What a kept path of one program does

`keep` (`TapeKeep.lean`) gives a path only when it is certified and its code is checked. `kept_sound`: a run of that code on
other accounts of the same shape, that ends with `r0 = 1`, gives what the program does on them, whatever budget it has above
the path's own, and at whatever depth of calls.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert Trjitt.Ir

/-- Both checks passed. -/
theorem keep_checked {P : Prog} {job : ByteArray} {k : Kept} (h : keep P job = .ok k) :
    certifyFissionTape #[P] k.cert = true ∧ Compiled k.cert.tape k.text k.prog k.code := by
  unfold keep at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hc
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hv
      split at h
      · rename_i hk
        cases h
        exact ⟨hc, hv, hk.1, hk.2.1⟩
      · cases h
  · cases h

/-- **What a kept path does.** `M`: accounts of the path's shape. `hf`: the code ran on them, as machine code
(`x64_tape_run`, `arm64_tape_run`), and `h0`: it did not give up. Then the program, started with `L` units, runs to the accounts
and the units that the code's results give, or fails with the error the certificate names. -/
theorem kept_sound {P : Prog} {job : ByteArray} {k : Kept} (h : keep P job = .ok k) {M : Mem} {base : Handlers} {vmF : VmState}
    (hS : ∀ Q ∈ #[P], ∀ n, BaseOk k.cert.shape M Q (base Q n)) (hD : Distinct k.cert.shape M) (hf : Follows #[P] k.cert.tape k.code M .ok vmF)
    (h0 : vmF.getReg 0 = 1) {L : Nat} (hL : k.cert.limit ≤ L) (hL' : L < 2 ^ 40) {n : Nat} (hn : L ≤ n) :
    (k.code.units.read vmF.mem.stack.data).toNat ≤ L ∧
      Promise base #[P] n { k.cert with limit := L } M (applyStores M (k.code.writes vmF.mem.stack.data)) (k.code.units.read vmF.mem.stack.data) :=
  certifyFissionTape_sound (c := { k.cert with limit := L }) (certifyFissionTape_limit (keep_checked h).1 hL hL') hS hD (hf rfl h0) hn

#trjitt_verify_axioms kept_sound

end Trjitt.Decompile.TapeCode
