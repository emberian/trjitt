-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeMachine
import Trjitt.Decompile.TapeKeep
import Trjitt.Decompile.FissionBudget
import Trjitt.Decompile.FissionRet

/-!
# What a kept path of one program does

`keep` (`TapeKeep.lean`) gives a path only when it is certified and its code is checked. `kept_sound`: a run of that code on
other accounts of the same shape, that ends with `r0 = 1`, gives what the program does on them, whatever budget it has above
the path's own, and at whatever depth of calls.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert Trjitt.Ir

/-- All checks passed. -/
theorem keep_checked {P : Prog} {job : ByteArray} {k : Kept} (h : keep P job = .ok k) :
    certifyFissionTape #[P] k.cert = true ∧ Compiled #[P] k.dag k.paths k.text k.prog k.code ∧ (k.paths.size = 1 ∧ k.paths[0]!.t = k.cert.tape) ∧
      (k.cert.code = 0 → retOk #[P] k.cert k.ret = true ∧ k.ret.len ≤ 8 * k.ret.words.size) ∧ k.code.leaves[0]!.rets.map (·.1) = k.ret.words.toList := by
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
      dsimp only at h
      split at h
      · rename_i hk
        cases h
        obtain ⟨k1, k2, k3, k4, -, -, -, k8⟩ := hk
        exact ⟨hc.1, ⟨hv, k1, k2⟩, ⟨k3, k4⟩, hc.2, k8⟩
      · cases h
  · cases h

/-- **What a kept path does.** `M`: accounts of the path's shape. `hf`: the code ran on them, as machine code
(`x64_paths_run`, `arm64_paths_run`), and `h0`: it did not give up. Then the program, started with `L` units, runs to the accounts
and the units that the code's results give, or fails with the error the certificate names. -/
theorem kept_sound {P : Prog} {job : ByteArray} {k : Kept} (h : keep P job = .ok k) {M : Mem} {base : Handlers} {vmF : VmState}
    (hS : ∀ Q ∈ #[P], ∀ n, BaseOk k.cert.shape M Q (base Q n)) (hD : Distinct k.cert.shape M) (hf : Follows #[P] k.paths k.code M .ok vmF)
    (h0 : vmF.getReg 0 = 1) {L : Nat} (hL : k.cert.limit ≤ L) (hL' : L < 2 ^ 40) {n : Nat} (hn : L ≤ n) :
    (k.code.leaves[0]!.units.read (stk vmF) k.code.base).toNat ≤ L ∧
      Promise base #[P] n { k.cert with limit := L } M (applyStores M (k.code.leaves[0]!.writes (stk vmF) k.code.base)) (k.code.leaves[0]!.units.read (stk vmF) k.code.base) := by
  obtain ⟨c1, -, ⟨c3, c4⟩, -⟩ := keep_checked h
  exact path_does_what_programs_do (c := { k.cert with limit := L }) (certifyFissionTape_limit c1 hL hL') hS hD hf (n := 0) (by decide) h0 (by omega) c4 hn

/-- What a run that ended as `code`, `vmF` says of the values a path returns. -/
def Returns (Ps : Array Prog) (t : FissionTape) (C : PathCode) (M : Mem) (code : ExitCode) (vmF : VmState) : Prop :=
  code = .ok → vmF.getReg 0 = 1 → ∃ fin, trun Ps t M t.ops.toList { vals := t.consts } = some fin ∧ ∀ p ∈ C.leaves[0]!.rets, p.2.read (stk vmF) C.base = fin.vals.getD p.1 0

theorem compiled_returns {Ps : Array Prog} {D : Dag} {paths : Array Path} {text : ByteArray} {prog : VerifiedProgram} {C : PathCode} {M : Mem} {sys : SyscallHandler} {fuel : Nat}
    {vm vmF : VmState} {code : ExitCode} (H : Compiled Ps D paths text prog C) (hD : C.acts.derives = true → Derives sys) (S : Trjitt.Backend.X64ProgramWitness.TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hG : Given Ps prog C M vm) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) : Returns Ps paths[0]!.t C M code vmF := by
  intro e h0
  subst e
  obtain ⟨n, h1, h2, fin, f1, -, -, f4⟩ := code_run H.checked hD (set_of_begins H S hG) hrun (by rw [h0]; decide)
  have : n = 0 := path_num (by have := few_paths H.checked; omega) (by decide) (h2.symm.trans h0)
  subst this
  exact ⟨fin, f1, f4⟩

/-- **What a kept path returns.** When the certificate names no error, the program ends well, and has set the bytes that the
words `k.code.leaves[0]!.rets` name after the run, `k.ret.len` of them; if there are any, the program is the one that set them. -/
theorem kept_returns {P : Prog} {job : ByteArray} {k : Kept} (h : keep P job = .ok k) (hz : k.cert.code = 0) {M : Mem} {base : Handlers} {vmF : VmState}
    (hS : ∀ Q ∈ #[P], ∀ n, BaseOk k.cert.shape M Q (base Q n)) (hD : Distinct k.cert.shape M) (hf : Returns #[P] k.cert.tape k.code M .ok vmF)
    (h0 : vmF.getReg 0 = 1) {L : Nat} (hL : k.cert.limit ≤ L) (hL' : L < 2 ^ 40) {n : Nat} (hn : L ≤ n) :
    ∃ x, k.cert.shape.ixs.toList = [x] ∧ ∃ M' cu ret,
      runProgram k.cert.shape M #[P] base n 9 (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map k.cert.shape.useOf) (k.cert.shape.top 0) (k.cert.shape.ixByte M 0) x.data.size
        (k.cert.shape.start M) L = some (.ok M' cu ret) ∧
      ret.1.size = k.ret.len ∧ (∀ i, i < k.ret.len → ret.1.get! i = byteOf (((k.code.leaves[0]!.rets.map (·.2)).getD (i / 8) (.lit 0)).read (stk vmF) k.code.base) (i % 8)) ∧
      (0 < k.ret.len → ret.2 = (k.cert.shape.acct x.pid).key.getD .empty) := by
  obtain ⟨-, -, -, hr, hw⟩ := keep_checked h
  obtain ⟨hr, hlen⟩ := hr hz
  obtain ⟨fin, hrun, hv⟩ := hf rfl h0
  obtain ⟨x, hx, M', cu, ret, e1, e2, e3, e4⟩ := retOk_sound hr hS hD hrun hL hL' hn
  refine ⟨x, hx, M', cu, ret, e1, e2, fun i hi => ?_, e4⟩
  have hsz : k.code.leaves[0]!.rets.length = k.ret.words.size := by simpa using congrArg List.length hw
  have hj : i / 8 < k.code.leaves[0]!.rets.length := by omega
  rw [e3 i hi, retByte, ← hw]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  rw [hv _ (List.getElem_mem hj)]

#trjitt_verify_axioms kept_sound
#trjitt_verify_axioms kept_returns

end Trjitt.Decompile.TapeCode
