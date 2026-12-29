import Trjitt.Ir.QuickFrontTextMark

/-! # The first walk over the whole text -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FastFrontend.StepIs Trjitt.Ir.FastFrontend.Right Trjitt.Ir.FastFrontend.markThen_some Trjitt.Ir.FastFrontend.right_one Trjitt.Ir.FastFrontend.right_two
  Trjitt.Ir.FastFrontend.decode_keeps Trjitt.Ir.FastFrontend.opcAt from Trjitt.Ir.FrontWalk

theorem fine_of {ver : Version} {T : ByteArray} {n q : Nat} (a : Acc ver T n q (opcT T q) (regsT T q &&& 15) (regsT T q ▷ 4) (offT T q) (immT T q)) :
    opcT T q ≠ 0 ∧ Fine ver T n q := by
  obtain ⟨-, k0, -, k6, -, -, k8, -⟩ := cls_ok ver (opcT T q)
  obtain ⟨h1, -, h0⟩ := k0 a.known
  refine ⟨h0, fun _ => h1, .inl a.src, ?_, fun e => ?_, fun e => absurd e h0⟩
  · rcases a.dst with h | ⟨h, h' | h'⟩
    · exact .inl h
    · exact .inr (.inr ⟨h, (k6 h').imp id .inl⟩)
    · exact .inr (.inr ⟨h, .inr (.inr ⟨h'.1, h'.2.1⟩)⟩)
  · refine a.wide (k8.mpr ⟨e, ?_⟩)
    have hk := a.known
    rw [e] at hk
    revert hk
    cases ver <;> decide +kernel

theorem fine_half {ver : Version} {T : ByteArray} {n q : Nat} (h0 : opcT T (q + 1) = 0) (h : opcT T q = 0x18) : Fine ver T n (q + 1) :=
  ⟨fun e => absurd h0 e, .inr h0, .inr (.inl h0), fun e => absurd (h0.symm.trans e) (by decide), fun _ => ⟨Nat.succ_pos _, h⟩⟩

theorem slot0_zero {ver : Version} {T : ByteArray} {n q : Nat} (h : opcT T q = 0) : slot0 ver T n q = (0, 0) := by
  unfold slot0; dsimp only; rw [ite_eq_left h]

/-- Everything that the walk lets pass is decoded into `slot0`, and its marks are the verifier's. -/
theorem mark_right {ver : Version} {reg funcs : ByteArray} {hg} {n : UInt32} {hn : n.toNat < 2 ^ 27} {T : ByteArray} {ht : T.size = 8 * n.toNat} (rem : Nat) :
    ∀ (pc fl : UInt32) (lead barr slots : ByteArray) (r : Marks), n.toNat - pc.toNat = rem → pc.toNat ≤ n.toNat →
      mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n hn pc fl T lead barr ht = r → r.fine = true → slots.size = 16 * n.toNat →
      (∀ q, pc.toNat ≤ q → q < n.toNat → readU64LE slots (16 * q) = 0 ∧ readU64LE slots (16 * q + 8) = 0) →
      r.text = T ∧ r.stop = n ∧ ∃ S, Right ver T ver.staticSyscalls n.toNat pc.toNat slots lead S r.lead ∧ S.size = 16 * n.toNat ∧
        ∀ q, pc.toNat ≤ q → q < n.toNat → (readU64LE S (16 * q), readU64LE S (16 * q + 8)) = slot0 ver T n.toNat q ∧ Fine ver T n.toNat q := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc fl lead barr slots r hrem hle h hr hsz zero
    by_cases hlt : pc < n
    · have hpc := UInt32.lt_iff_toNat_lt.mp hlt
      obtain ⟨a, sok, h⟩ := mark_step hlt h hr
      have is := slot_is hpc hn ht a
      obtain ⟨hop, fine⟩ := fine_of a
      generalize hx : slot0 ver T n.toNat pc.toNat = x at *
      have hw1 : (writeU64LE (writeU64LE slots (16 * pc.toNat) x.1) (16 * pc.toNat + 8) x.2).size = 16 * n.toNat := by rw [writeU64LE_size, writeU64LE_size, hsz]
      have after : ∀ q, pc.toNat + 1 ≤ q → q < n.toNat → readU64LE (writeU64LE (writeU64LE slots (16 * pc.toNat) x.1) (16 * pc.toNat + 8) x.2) (16 * q) = 0 ∧
          readU64LE (writeU64LE (writeU64LE slots (16 * pc.toNat) x.1) (16 * pc.toNat + 8) x.2) (16 * q + 8) = 0 := fun q h1 h2 => by
        rw [readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega),
          readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega)]
        exact zero q (by omega) h2
      -- what the rest of the decoding leaves of the slot at `pc`
      have keep : ∀ {k : Nat} {S B b : ByteArray}, 1 ≤ k → Right ver T ver.staticSyscalls n.toNat (pc.toNat + k)
          (writeU64LE (writeU64LE slots (16 * pc.toNat) x.1) (16 * pc.toNat + 8) x.2) b S B →
          (readU64LE S (16 * pc.toNat), readU64LE S (16 * pc.toNat + 8)) = x ∧
          (k = 2 → pc.toNat + 1 < n.toNat → (readU64LE S (16 * (pc.toNat + 1)), readU64LE S (16 * (pc.toNat + 1) + 8)) = (0, 0)) := fun {k S B b} hk R => by
        obtain ⟨k1, k2⟩ := decode_keeps ver T n.toNat _ _ _ _ _ rfl R.1
        refine ⟨?_, fun e h1 => ?_⟩
        · rw [k2 _ (by omega), k2 _ (by omega), readU64LE_writeU64LE_disjoint _ _ _ _ (by omega), readU64LE_writeU64LE_self _ _ _ (by omega),
            readU64LE_writeU64LE_self _ _ _ (by rw [writeU64LE_size]; omega)]
        · rw [k2 _ (by omega), k2 _ (by omega), (after _ (by omega) h1).1, (after _ (by omega) h1).2]
      by_cases h8 : cls ver (opcT T pc.toNat) = 8
      · rw [ite_eq_left h8] at h is
        obtain ⟨w1, w2⟩ := a.wide h8
        have h18 := ((cls_ok ver (opcT T pc.toNat)).2.2.2.2.2.2.1.mp h8).1
        have p2 : (pc + 2).toNat = pc.toNat + 2 := u32_add_toNat (by show pc.toNat + 2 < 2 ^ 32; omega)
        have tag : IrOpView.byte0 x.1 = 6 := by
          rw [← hx, slot0_eq]; exact (slot_tag a.endi).2.2.2.1 h8
        have lo : IrOpView.byte0 x.1 ≤ 9 := by rw [tag]; decide
        rw [(out_low (perm := false) (T := T) (n := n) (pc := pc) lead barr fl lo).2.1] at h
        obtain ⟨r1, r2, S, R, hS, rest⟩ := ih (n.toNat - (pc + 2).toNat) (by omega) (pc + 2) _ _ _ _ r rfl (by omega) h hr hw1 (fun q h1 h2 => after q (by omega) h2)
        rw [p2] at R rest
        refine ⟨r1, r2, S, right_two w1 hsz (zero _ (by omega) w1).1 is (by rw [tag]; decide) ?_ R, hS, fun q h1 h2 => ?_⟩
        · change (FastFrontend.wordAt T (pc.toNat + 1)).toUInt8 = 0
          unfold FastFrontend.wordAt
          rw [ite_eq_left (by omega), Nat.mul_comm]
          exact ((word_parts (by omega)).1).trans w2
        · obtain ⟨k1, k2⟩ := keep (by omega) R
          by_cases e : q = pc.toNat
          · subst e; exact ⟨k1.trans hx.symm, fine⟩
          · by_cases e1 : q = pc.toNat + 1
            · subst e1; exact ⟨(k2 rfl w1).trans (slot0_zero w2).symm, fine_half w2 h18⟩
            · exact rest q (by omega) h2
      · rw [ite_eq_right h8] at h is
        have p1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
        obtain ⟨b', hb, -, step⟩ := markThen_some (k := some) hn hpc ht (markThen_out sok hn ht lead some)
        obtain rfl := Option.some.inj hb
        obtain ⟨r1, r2, S, R, hS, rest⟩ := ih (n.toNat - (pc + 1).toNat) (by omega) (pc + 1) _ _ _ _ r rfl (by omega) h hr hw1 (fun q h1 h2 => after q (by omega) h2)
        rw [p1] at R rest
        refine ⟨r1, r2, S, right_one hpc hsz is step R, hS, fun q h1 h2 => ?_⟩
        by_cases e : q = pc.toNat
        · subst e; exact ⟨(keep (by omega) R).1.trans hx.symm, fine⟩
        · exact rest q (by omega) h2
    · have hge : n.toNat ≤ pc.toNat := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp hlt)
      rw [mark, dite_eq_right hlt] at h
      subst h
      refine ⟨rfl, rfl, slots, ⟨by rw [verifyRawDecodeLoop, dite_eq_right (by omega)], fun q h1 h2 => by omega, fun nb _ => ?_⟩, hsz, fun q h1 h2 => by omega⟩
      rw [show n.toNat - pc.toNat = 0 by omega]; rfl

#trjitt_verify_axioms mark_right
end Trjitt.Ir.QuickFront.Text
