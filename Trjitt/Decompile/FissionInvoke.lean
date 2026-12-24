-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeSound

/-!
# A synthesized trace for one invocation

A shape with one instruction stands for a program that is called, by a transaction (`depth` 1) or by another program (more),
with everything it calls in turn. `certifySubtrace_sound`: where the guards of an accepted tape hold, that program, entered at
that depth of calls with whatever units its caller has left, ends as the tape says: the accounts, the units, and the return
data that its caller can read afterwards. `sol_get_stack_height` gives each program below its own depth, so what a program does
only when it is called by another (the CPI guard of Token-2022) is on the path.

Outside of this: that the runtime enters a program that is called with the input it gives a transaction's own (`layOut`), and
the rules around the call (privileges, reentrancy, how deep and how many calls may be), which are the host's to check.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-- The shape's one instruction `x`, run from the accounts `M` with `L` units. -/
def invoke (T : Shape) (Ps : Array Prog) (base : Handlers) (fuel : Nat) (M : Mem) (x : Ix) (L : Nat) : Option Ended :=
  runProgram T M Ps base fuel (10 - T.depth) (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map T.useOf) (T.top 0) (T.ixByte M 0) x.data.size (T.start M) L

/-- What the tape promises of the invocation: it ends well, with the accounts of `M'`, and has returned what lies at `retAt` there, as
long as the shape says and from the program it names; or it fails with the error `code`, and nothing is stored. -/
def Invoked (base : Handlers) (Ps : Array Prog) (fuel : Nat) (c : Cert) (x : Ix) (L : Nat) (M M' : Mem) (u : UInt64) : Prop :=
  (c.code = 0 ∧ ∃ Mf ret, invoke c.shape Ps base fuel M x L = some (.ok Mf (L - u.toNat) ret) ∧ SameAccts c.shape M M' Mf ∧
    ∀ n p, c.shape.ret = some (n, p) → ret.1.size = n ∧ ret.2 = p ∧ ∀ i, i < n → ret.1.get! i = M' (retAt + i)) ∨
  (c.code ≠ 0 ∧ invoke c.shape Ps base fuel M x L = some (.err c.code (L - u.toNat)) ∧ M' = M)

theorem putRet_other {M : Mem} {r : ByteArray} (h : r.size ≤ 1024) {a : Nat} (ha : a / 2 ^ 24 ≠ 127) : putRet M r a = M a := by
  unfold putRet
  rw [if_neg]
  unfold retAt
  omega

theorem certifyFissionTape_shape {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) : shapeOk c.shape = true := by
  by_cases h : shapeOk c.shape = true
  · exact h
  · exfalso
    have e : (certifyTM Ps c).run {} = .error "accounts" := by
      unfold certifyTM envTM ensure
      rw [if_pos (certifyFissionTape_form hc), if_neg h]
      rfl
    unfold certifyFissionTape certify? at hc
    rw [e] at hc
    cases hc

theorem SameAccts.of_putRet {T : Shape} {M A B : Mem} {r : ByteArray} (hT : shapeOk T = true) (hr : r.size ≤ 1024) (h : SameAccts T M A (putRet B r)) : SameAccts T M A B := by
  unfold shapeOk at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨hn, hd⟩ := hT
  intro u hu
  have hl : lamOf (putRet B r) u = lamOf B u := readM_ext fun i hi => putRet_other hr (by omega)
  obtain ⟨h1, h2⟩ := h u hu
  rw [hl] at h1 h2
  refine ⟨h1, fun hne => ⟨fun j hj => ?_, fun o ho => ?_⟩⟩
  · rw [← (h2 hne).1 j hj, putRet_other hr (by have := (meta_slot (u := u) (j := j) (by omega) hj).1; omega)]
  · have hdl : (T.acct u).dlen + 8 ≤ 2 ^ 24 := by
      have := Array.all_eq_true.mp hd u hu
      have e : T.acct u = T.accts[u] := by unfold Shape.acct; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu]; rfl
      rw [e]; simpa using this
    rw [(h2 hne).2 o ho, putRet_other hr (by omega)]

/-- **A certified tape of one instruction does what the invocation does**, at the shape's depth of calls and with every budget that is
enough for the units it gives. -/
theorem certifySubtrace_sound {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) {x : Ix} (hx : c.shape.ixs = #[x]) {base : Handlers} {M M' : Mem} {u : UInt64}
    (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M) (ht : evalTape Ps c.tape M = some (M', u)) {L fuel : Nat} (hu : u.toNat ≤ L) (hL : L < 2 ^ 40) (hfuel : L ≤ fuel) :
    Invoked base Ps fuel c x L M M' u := by
  have hP := (certifyFissionTape_both hc hS hD ht hL hfuel).2 hu
  have hT := certifyFissionTape_shape hc
  unfold PromiseRet at hP
  dsimp only at hP
  rw [show c.shape.ixs.toList = [x] by rw [hx]] at hP
  have hrun : runIxs c.shape M Ps base fuel 0 [x] (c.shape.start M) L = match invoke c.shape Ps base fuel M x L with
      | some (.ok M1 cu r) => match c.shape.keep M1 r with | some M2 => some (.done M2 cu) | none => none
      | some (.err r0 cu) => some (.failed 0 r0 cu)
      | none => none := by
    rw [runIxs]
    simp only [runIxs]
    rfl
  rw [hrun] at hP
  generalize hi : invoke c.shape Ps base fuel M x L = o at hP
  unfold Invoked
  rw [hi]
  match o, hP with
  | none, hP => rcases hP with ⟨-, _, h, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h
  | some (.err r0 cu), hP =>
    rcases hP with ⟨-, _, h, -⟩ | ⟨⟨k, h⟩, h1, h2⟩
    · cases h
    · cases h; exact .inr ⟨h2, rfl, h1⟩
  | some (.ok M1 cu r), hP =>
    dsimp only at hP
    unfold Shape.keep at hP
    cases hr : c.shape.ret with
    | none =>
      rw [hr] at hP
      rcases hP with ⟨h0, Mf, h, h1, -⟩ | ⟨⟨_, h⟩, -⟩
      · cases h; exact .inl ⟨h0, _, r, rfl, h1, fun n p h => by cases h⟩
      · cases h
    | some q =>
      obtain ⟨n, p⟩ := q
      rw [hr] at hP
      dsimp only at hP
      split at hP
      · rename_i M2 hk
        split at hk
        case isFalse => cases hk
        rename_i hk1
        obtain ⟨k1, k2, k3⟩ := hk1
        cases hk
        rcases hP with ⟨h0, Mf, h, h1, h2⟩ | ⟨⟨_, h⟩, -⟩
        · cases h
          refine .inl ⟨h0, M1, r, rfl, h1.of_putRet hT (by omega), fun n' p' h => ?_⟩
          cases h
          refine ⟨k2, k3, fun i hi => ?_⟩
          rw [h2 i (by omega)]
          unfold putRet
          rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
        · cases h
      · rcases hP with ⟨-, _, h, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h

/-- **What a 1 of `trjitt_certify_fission_tape` means for an invocation**: the words are a certificate, and when it is of one instruction,
the tape does what that program does when it is entered at the certificate's depth, whatever its caller has left. -/
theorem certifyWords_subtrace {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w = 1) :
    ∃ c, parse w = .ok c ∧
      ∀ (x : Ix), c.shape.ixs = #[x] → ∀ (base : Handlers) (M M' : Mem) (u : UInt64), (∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) → Distinct c.shape M →
        evalTape Ps c.tape M = some (M', u) → ∀ L fuel, (readM M limitAt .b8).toNat = L → L < 2 ^ 40 → L ≤ fuel → u.toNat ≤ L ∧ Invoked base Ps fuel c x L M M' u := by
  unfold certifyWords at h
  split at h
  · rename_i c h2
    split at h
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      refine ⟨c, h2, fun x hx base M M' u hS hD ht L fuel hL hL' hf => ?_⟩
      have hle : u.toNat ≤ L := by rw [← hL]; exact UInt64.le_iff_toNat_le.mp (limitGuarded_sound (certifyFissionTape_form hc.1) hc.2 ht)
      exact ⟨hle, certifySubtrace_sound hc.1 hx hS hD ht hle hL' hf⟩
    · cases h
  · cases h

#trjitt_verify_axioms certifySubtrace_sound
#trjitt_verify_axioms certifyWords_subtrace
#trjitt_verify_axioms withCalls_height_builtin

end Trjitt.Decompile.FissionCert
