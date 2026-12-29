import Trjitt.Ir.QuickFrontKinds

/-! # Branches, exits, indirect calls -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan

section
variable {C : Ctx} {p1 : PackedIrProg} {mprot : BitSet} {W : Walk p1 mprot} {R s : Lowered p1 mprot} {pc g b : UInt32} {m m1 lw : UInt64} {t outb : ByteArray}

local notation "opc" => opcT C.T pc.toNat
local notation "dst" => (regsT C.T pc.toNat &&& 15)
local notation "src" => (regsT C.T pc.toNat ▷ 4)

/-- One write, then one of the second word. -/
theorem two_writes (H : Here C W R pc m m1 lw g t outb b s) (lo : UInt64) (hi : UInt32) (q : Nat) :
    (loW (outHi (out outb pc lo) pc hi) q, hiW (outHi (out outb pc lo) pc hi) q) = if q = pc.toNat then (lo, hi.toUInt64) else (loW outb q, hiW outb q) := by
  have hw := out_words H.inv.size H.ok.small H.lt lo q
  rw [outHi_words (by rw [out_size]; exact H.inv.size) H.ok.small H.lt]
  by_cases e : q = pc.toNat
  · rw [ite_eq_left e] at hw ⊢; rw [ite_eq_left e, show loW (out outb pc lo) q = _ from congrArg Prod.fst hw]
  · rw [ite_eq_right e] at hw ⊢; rw [ite_eq_right e]; exact hw

theorem one_write (H : Here C W R pc m m1 lw g t outb b s) (lo : UInt64) (q : Nat) :
    (loW (out outb pc lo) q, hiW (out outb pc lo) q) = if q = pc.toNat then (lo, 0) else (loW outb q, hiW outb q) := by
  rw [out_words H.inv.size H.ok.small H.lt]
  split
  · rename_i e; subst e; rw [H.zero.2]
  · rfl

theorem Here.after (H : Here C W R pc m m1 lw g t outb b s) (h : opc ≠ 0x07 ∧ opc ≠ 0x67 ∧ opc ≠ 0x77 ∧ opc ≠ 0xc7 ∧ opc ≠ 0x57) : reach C.M pc.toNat ≤ pc.toNat :=
  outside H.ok (Nat.le_of_lt H.lt) h

theorem zero_top (x : Nat) : ((0 : UInt64) ▷ 32).toNat ≤ x := by rw [z32]; exact Nat.zero_le _

theorem not_tail (ver : Version) (o : UInt8) (h : kindE ver o = 7 ∨ kindE ver o = 13 ∨ kindE ver o = 14 ∨ kindE ver o = 15 ∨ kindE ver o = 8) :
    o ≠ 0x07 ∧ o ≠ 0x67 ∧ o ≠ 0x77 ∧ o ≠ 0xc7 ∧ o ≠ 0x57 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> cases ver <;> decide

theorem Here.k5 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 5) :
    Inv C W R (pc + 1) m1 lw g t (out outb pc (headE C.ver opc ||| dstIn dst ||| srcIn src ||| offIn (offT C.T pc.toNat))) b s := by
  have K := kindOk C.ver opc
  have st := step_branch (n := C.n) (a := !C.hcr) H.op (.inl k) H.rel
  refine H.plain (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1) ⟨fun e => by have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide), fun e => by have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide),
      fun e => by have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)⟩ (fun e => by have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)) st.2.2 H.low H.inv.tsize (.inl rfl)
    (by rw [out_size]; exact H.inv.size) fun q => ?_
  rw [one_write H]
  split
  · unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (5 : UInt8) < 2 by decide, show ¬ (5 : UInt8) = 2 by decide, show ¬ (5 : UInt8) = 3 by decide, show ¬ (5 : UInt8) = 4 by decide]
  · rfl

theorem Here.k6 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 6) :
    Inv C W R (pc + 1) m1 lw g t (outHi (out outb pc (headE C.ver opc ||| dstIn dst ||| offIn (offT C.T pc.toNat))) pc (immT C.T pc.toNat)) b s := by
  have K := kindOk C.ver opc
  have st := step_branch (n := C.n) (a := !C.hcr) H.op (.inr k) H.rel
  refine H.plain (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1) ⟨fun e => by have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide), fun e => by have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide),
      fun e => by have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)⟩ (fun e => by have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)) st.2.2 H.low H.inv.tsize (.inl rfl)
    (by rw [outHi_size, out_size]; exact H.inv.size) fun q => ?_
  rw [two_writes H]
  split
  · unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (6 : UInt8) < 2 by decide, show ¬ (6 : UInt8) = 2 by decide, show ¬ (6 : UInt8) = 3 by decide, show ¬ (6 : UInt8) = 4 by decide, show ¬ (6 : UInt8) = 5 by decide]
  · rfl

theorem Here.k7 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 7) :
    Inv C W R (pc + 1) 0 lw g t (out outb pc (headE C.ver opc ||| (if opc == 0x05 then offIn (offT C.T pc.toNat) else 0))) b s := by
  have K := kindOk C.ver opc
  have st := step_none (n := C.n) (a := !C.hcr) (t := t) (e := C.cur pc.toNat) H.op (.inl k)
  refine H.plain (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1) ⟨fun e => by have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide), fun e => by have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide),
      fun e => by have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)⟩ (fun e => by have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)) st.2.2 (by decide) H.inv.tsize (.inr ⟨zero_top _, H.after (not_tail _ _ (.inl k))⟩)
    (by rw [out_size]; exact H.inv.size) fun q => ?_
  rw [one_write H]
  split
  · unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (7 : UInt8) < 2 by decide, show ¬ (7 : UInt8) = 2 by decide, show ¬ (7 : UInt8) = 3 by decide, show ¬ (7 : UInt8) = 4 by decide, show ¬ (7 : UInt8) = 5 by decide, show ¬ (7 : UInt8) = 6 by decide]
  · rfl

theorem Here.k15 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 15) :
    Inv C W R (pc + 1) 0 lw g t (out outb pc (17 ||| dstIn (if C.ver == .v3 then dst else if C.ver == .v2 then src else (immT C.T pc.toNat).toUInt8 &&& 15))) b s := by
  have K := kindOk C.ver opc
  have st := step_none (n := C.n) (a := !C.hcr) (t := t) (e := C.cur pc.toNat) H.op (.inr k)
  refine H.plain (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1) ⟨fun e => by have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide), fun e => by have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide),
      fun e => by have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)⟩ (fun e => by have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)) st.2.2 (by decide) H.inv.tsize (.inr ⟨zero_top _, H.after (not_tail _ _ (.inr (.inr (.inr (.inl k)))))⟩)
    (by rw [out_size]; exact H.inv.size) fun q => ?_
  rw [one_write H]
  split
  · unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (15 : UInt8) < 2 by decide, show ¬ (15 : UInt8) = 2 by decide, show ¬ (15 : UInt8) = 3 by decide, show ¬ (15 : UInt8) = 4 by decide, show ¬ (15 : UInt8) = 5 by decide, show ¬ (15 : UInt8) = 6 by decide, show ¬ (15 : UInt8) = 7 by decide, show ¬ (15 : UInt8) = 8 by decide, show ¬ (15 : UInt8) < 13 by decide, show ¬ (15 : UInt8) = 13 by decide, show ¬ (15 : UInt8) = 14 by decide]
  · rfl


end
end Trjitt.Ir.QuickFront.Fuse
