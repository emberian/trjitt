-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.ShiftTapeSound
import Trjitt.Decompile.FissionTapeSound

/-!
# What the programs do with a balance that only moves

`shiftTape_sound` is about a tape. With the certificate of the tape it is about the programs: `certified_shift` says that the
transaction, run by the programs on the reference machine with all of their calls to each other, does the same on a balance that is larger by `d`, and
leaves a balance that is larger by `d`.

So of two transactions that only move a balance neither has to see what the other did. This holds for every state on which
the tape's guards hold, and for no other: a transaction that is on no certified path has no role.

The C interface asks `accountRolesWords` (`trjitt_certify_account_roles`).
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-! ## The rest of the memory -/

theorem bump_out {M : Mem} {b j : Nat} {d : UInt64} (h : j < b ∨ b + 8 ≤ j) : bump M b d j = M j := writeM_out h

theorem BaseOk.bump {T : Shape} {M : Mem} {P : Prog} {sys : SyscallHandler} {b : Nat} {d : UInt64} (h : BaseOk T M P sys) (hb : b + 8 ≤ 126 * 2 ^ 24) :
    BaseOk T (FissionCert.bump M b d) P sys := by
  obtain ⟨⟨sv, h1, h2, k, h3, h4, h5⟩, s, g, sh⟩ := h
  exact ⟨⟨sv, h1, h2, k, h3, h4, fun j hj => by rw [bump_out (by unfold clockAt; omega)]; exact h5 j hj⟩, s, g, sh⟩

theorem keyOf_bump {T : Shape} {M : Mem} {b t j : Nat} {d : UInt64} (hb : b + 8 ≤ 126 * 2 ^ 24) : keyOf T (bump M b d) t j = keyOf T M t j := by
  unfold keyOf
  split
  · rfl
  · exact bump_out (by unfold keyAt; omega)

theorem Distinct.bump {T : Shape} {M : Mem} {b : Nat} {d : UInt64} (h : Distinct T M) (hb : b + 8 ≤ 126 * 2 ^ 24) : Distinct T (FissionCert.bump M b d) :=
  fun t u ht hu e => h t u ht hu fun j hj => by have := e j hj; rwa [keyOf_bump hb, keyOf_bump hb] at this

/-- **The programs on a larger balance.** Let the words be accepted by the checker, and let the balance at `b` be one the tape only moves. Then on every
state `M` where the tape holds and the balance is at least `f`, the programs do what the tape says; and on `M` with `d` more in the balance they do the same, in the same compute units, and
leave the same accounts with `d` more in the balance. -/
theorem certified_shift {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w = 1) :
    ∃ c, parse w = .ok c ∧ ∀ (b : Nat) (f : UInt64), Moves c.tape b f → b + 8 ≤ 126 * 2 ^ 24 →
      ∀ (base : Handlers) (M M' : Mem) (u d : UInt64), (∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) → Distinct c.shape M → evalTape Ps c.tape M = some (M', u) →
        f ≤ readM M b .b8 → (readM M b .b8).toNat + d.toNat < 2 ^ 64 → (readM M' b .b8).toNat + d.toNat < 2 ^ 64 →
        ∀ L fuel, (readM M limitAt .b8).toNat = L → L < 2 ^ 40 → L ≤ fuel →
          Promise base Ps fuel { c with limit := L } M M' u ∧ Promise base Ps fuel { c with limit := L } (bump M b d) (bump M' b d) u := by
  obtain ⟨c, hc, H⟩ := certifyWords_sound h
  refine ⟨c, hc, fun b f hs hb base M M' u d hB hD ht hf h1 h2 L fuel hL hL' hfu => ?_⟩
  refine ⟨(H base M M' u hB hD ht L fuel hL hL' hfu).2,
    (H base _ _ u (fun P hP n => (hB P hP n).bump hb) (hD.bump hb) (shiftTape_sound hs ht hf h1 h2) L fuel ?_ hL' hfu).2⟩
  rw [(bump_moved M b d).read (.inr (by unfold limitAt clockAt; omega))]; exact hL

theorem role_words_low {r : RoleAt} {u : Nat} {b : Nat × UInt64} (hu : u < 126) (hb : b ∈ r.words u) : b.1 + 8 ≤ 126 * 2 ^ 24 := by
  obtain ⟨r, l, a⟩ := r
  cases r <;> simp only [RoleAt.words, List.mem_cons, List.not_mem_nil, or_false] at hb
  · subst hb; unfold lamAt; omega
  · subst hb; unfold amtAt; omega
  · rcases hb with rfl | rfl
    · unfold lamAt; omega
    · unfold amtAt; omega

/-- The C interface gives roles for accepted certificates only. -/
theorem accountRolesWords_accepted {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w ≠ 1) : accountRolesWords Ps w = le64 (certifyWords Ps w).toUInt64 := by
  unfold accountRolesWords
  dsimp only
  rw [if_neg h, ByteArray.append_empty]

#trjitt_verify_axioms certified_shift

end Trjitt.Decompile.FissionCert
