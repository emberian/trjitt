import Trjitt.Ir.QuickFrontKinds2

/-! # Calls, byte swaps, wide constants -/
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

theorem Here.k16 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 16) :
    Inv C W R (pc + 1) (kill m1 (dst).toUInt64) lw g t (out outb pc ((headE C.ver opc ||| dstIn dst) + (((immT C.T pc.toNat ▷ 5) &&& 3).toUInt64 ◁ 8))) b s := by
  have K := kindOk C.ver opc
  have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1)
  have st := step_kill (n := C.n) (a := !C.hcr) H.op (.inr (.inr k)) H.rel hd
  refine H.plain (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1) ⟨fun e => by have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide), fun e => by have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide),
      fun e => by have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)⟩ (fun e => by have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)) st.2.2 (kill_low H.low _) H.inv.tsize (.inl (kill_top _ hd))
    (by rw [out_size]; exact H.inv.size) fun q => ?_
  rw [one_write H]
  split
  · unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (16 : UInt8) < 2 by decide, show ¬ (16 : UInt8) = 2 by decide, show ¬ (16 : UInt8) = 3 by decide, show ¬ (16 : UInt8) = 4 by decide, show ¬ (16 : UInt8) = 5 by decide, show ¬ (16 : UInt8) = 6 by decide, show ¬ (16 : UInt8) = 7 by decide, show ¬ (16 : UInt8) = 8 by decide, show ¬ (16 : UInt8) < 13 by decide, show ¬ (16 : UInt8) = 13 by decide, show ¬ (16 : UInt8) = 14 by decide, show ¬ (16 : UInt8) = 15 by decide]
  · rfl

/-- A call: `far` is where it goes, or behind the end. -/
theorem Here.k13 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 13) :
    Inv C W R (pc + 1) (if (src == 1 || (src != 0 && C.ver == .v3)) = true then (if (!C.hcr) = true then m1 &&& 0x3C0 else 0) else 0) lw g t
      (if (src == 1 || (src != 0 && C.ver == .v3)) = true then
        outHi (out outb pc 15) pc (if src == 1 && pc + 1 + immT C.T pc.toNat < C.n.toUInt32 then pc + 1 + immT C.T pc.toNat else C.n.toUInt32)
       else outHi (out outb pc 16) pc (immT C.T pc.toNat)) b s := by
  have K := kindOk C.ver opc
  have hop := K.k13.mp k
  have st := step_call (ver := C.ver) (n := C.n) (a := !C.hcr) hop H.rel
  have ep : pc.toNat.toUInt32 = pc := UInt32.ofNat_toNat
  refine H.plain (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1) ⟨fun e => by have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide), fun e => by have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide),
      fun e => by have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)⟩ (fun e => by have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)) st.2.2 ?_ H.inv.tsize (.inr ⟨?_, H.after (not_tail _ _ (.inr (.inl k)))⟩) ?_ fun q => ?_
  · split
    · split
      · rw [UInt64.toUInt16_and, UInt16.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left H.low
      · decide
    · decide
  · split
    · split
      · rw [shr_nat, UInt64.toNat_and]
        have : m1.toNat &&& (0x3C0 : UInt64).toNat ≤ 960 := Nat.and_le_right
        omega
      · exact zero_top _
    · exact zero_top _
  · split <;> (rw [outHi_size, out_size]; exact H.inv.size)
  · have hs : slot0 C.ver C.T C.n pc.toNat = if (src == 1 || (src != 0 && C.ver == .v3)) = true then
        (15, (if src == 1 && pc + 1 + immT C.T pc.toNat < C.n.toUInt32 then pc + 1 + immT C.T pc.toNat else C.n.toUInt32).toUInt64) else (16, (immT C.T pc.toNat).toUInt64) := by
      unfold slot0; simp only [k, H.op, ↓reduceIte, ep, show ¬ (13 : UInt8) < 2 by decide, show ¬ (13 : UInt8) = 2 by decide, show ¬ (13 : UInt8) = 3 by decide, show ¬ (13 : UInt8) = 4 by decide, show ¬ (13 : UInt8) = 5 by decide, show ¬ (13 : UInt8) = 6 by decide, show ¬ (13 : UInt8) = 7 by decide, show ¬ (13 : UInt8) = 8 by decide, show ¬ (13 : UInt8) < 13 by decide]
    rw [hs]
    split
    · rw [two_writes H]
    · rw [two_writes H]

/-- `lddw`. -/
theorem Here.k14 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 14) {lw' : UInt64}
    (hw : (pc.toNat + 2) % 64 ≠ 0 → ∀ q < C.n, q / 64 = (pc.toNat + 2) / 64 → bit lw' q.toUInt32.toUInt64 = C.L.test q) :
    Inv C W R (pc + 2) (kill m1 (dst).toUInt64) lw' g t (out2 outb pc (6 ||| dstIn dst) (pair (immT C.T pc.toNat) (immT C.T (pc.toNat + 1)))) b s := by
  have K := kindOk C.ver opc
  have hop := K.k14.mp k
  have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => (fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)) h.1)
  obtain ⟨a1, a2⟩ := (H.ok.fine _ H.lt).wide hop
  have st := step_wide (ver := C.ver) (n := C.n) (a := !C.hcr) hop H.rel hd
  have hS := Ctx.S_plain H.ok H.lt H.op (by rw [k]; decide)
  refine H.inv.next2 H.ok hop H.lt H.goes hw ?_ (kill_low H.low _) (by rw [kill_top _ hd]; exact H.mac) (by rw [out2_size]; exact H.inv.size) fun q _ => ?_
  · have e : C.env (pc.toNat + 2) = _ := env_wide H.ok C.hcr a1 H.op a2 st.2.1
    rw [e]; exact st.2.2
  · rw [out2_words H.inv.size H.ok.small H.lt]
    split
    · rw [hS]; unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (14 : UInt8) < 2 by decide, show ¬ (14 : UInt8) = 2 by decide, show ¬ (14 : UInt8) = 3 by decide, show ¬ (14 : UInt8) = 4 by decide, show ¬ (14 : UInt8) = 5 by decide, show ¬ (14 : UInt8) = 6 by decide, show ¬ (14 : UInt8) = 7 by decide, show ¬ (14 : UInt8) = 8 by decide, show ¬ (14 : UInt8) < 13 by decide, show ¬ (14 : UInt8) = 13 by decide]
    · rfl

end
end Trjitt.Ir.QuickFront.Fuse
