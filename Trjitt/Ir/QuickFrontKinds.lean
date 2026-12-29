import Trjitt.Ir.QuickFrontMove

/-! # One lemma for each kind of instruction -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan

/-! ## Words that `lower` writes -/

theorem pos_nat {n : Nat} {pc : UInt32} (hn : n < 2 ^ 25) (h : pc.toNat < n) : (pc ◁ 4).toNat = 16 * pc.toNat ∧ ((pc ◁ 4) + 8).toNat = 16 * pc.toNat + 8 := by
  have e : (pc ◁ 4).toNat = 16 * pc.toNat := u32_shl4_toNat (by omega)
  exact ⟨e, by rw [u32_add_toNat (by rw [e]; show 16 * pc.toNat + 8 < _; omega), e]; rfl⟩

theorem out_words {s : ByteArray} {n : Nat} {pc : UInt32} (hs : s.size = 16 * n) (hn : n < 2 ^ 25) (h : pc.toNat < n) (lo : UInt64) (q : Nat) :
    (loW (out s pc lo) q, hiW (out s pc lo) q) = if q = pc.toNat then (lo, hiW s q) else (loW s q, hiW s q) := by
  unfold out w64 loW hiW
  rw [(pos_nat hn h).1]
  split
  · rename_i e; subst e
    rw [baReadU64LE_write_self _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]
  · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]

theorem outHi_words {s : ByteArray} {n : Nat} {pc : UInt32} (hs : s.size = 16 * n) (hn : n < 2 ^ 25) (h : pc.toNat < n) (x : UInt32) (q : Nat) :
    (loW (outHi s pc x) q, hiW (outHi s pc x) q) = if q = pc.toNat then (loW s q, x.toUInt64) else (loW s q, hiW s q) := by
  unfold outHi w64 loW hiW
  rw [(pos_nat hn h).2]
  split
  · rename_i e; subst e
    rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by omega)]
  · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]

theorem out_size (s : ByteArray) (pc : UInt32) (lo : UInt64) : (out s pc lo).size = s.size := by unfold out w64; simp
theorem outHi_size (s : ByteArray) (pc x : UInt32) : (outHi s pc x).size = s.size := by unfold outHi w64; simp
theorem out2_size (s : ByteArray) (pc : UInt32) (a b : UInt64) : (out2 s pc a b).size = s.size := by unfold out2 w64; simp

theorem out2_words {s : ByteArray} {n : Nat} {pc : UInt32} (hs : s.size = 16 * n) (hn : n < 2 ^ 25) (h : pc.toNat < n) (lo hi : UInt64) (q : Nat) :
    (loW (out2 s pc lo hi) q, hiW (out2 s pc lo hi) q) = if q = pc.toNat then (lo, hi) else (loW s q, hiW s q) := by
  unfold out2 w64 loW hiW
  rw [(pos_nat hn h).1, (pos_nat hn h).2]
  split
  · rename_i e; subst e
    rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by rw [baWriteU64LE_size]; omega)]
  · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega),
      baReadU64LE_write_disjoint _ _ _ _ (by omega)]

/-! ## The upper half of the mask -/

theorem shr_nat (m : UInt64) : (m ▷ 32).toNat = m.toNat / 4294967296 := by
  show (m >>> 32).toNat = _
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]

theorem kill_top (m : UInt64) {d : UInt8} (h : d < 10) : kill m d.toUInt64 ▷ 32 = m ▷ 32 := by
  have key : ∀ c : UInt64, c ▷ 32 = 0xFFFFFFFF → (m &&& c) ▷ 32 = m ▷ 32 := by
    intro c hc
    have e : (m &&& c) ▷ 32 = (m ▷ 32) &&& (c ▷ 32) := by
      apply UInt64.toNat_inj.mp
      show ((m &&& c) >>> 32).toNat = ((m >>> 32) &&& (c >>> 32)).toNat
      rw [UInt64.toNat_shiftRight, UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, Nat.shiftRight_and_distrib]
    rw [e, hc]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, shr_nat, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := m.toNat_lt; omega
  unfold kill
  apply key
  rcases u8_lt10 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem copies_top (m : UInt64) {d : UInt8} (h : d < 10) : copies m d ▷ 32 = m ▷ 32 := by
  have key : ∀ c : UInt64, c ▷ 32 = 0 → (m ||| c) ▷ 32 = m ▷ 32 := by
    intro c hc
    have e : (m ||| c) ▷ 32 = (m ▷ 32) ||| (c ▷ 32) := by
      apply UInt64.toNat_inj.mp
      show ((m ||| c) >>> 32).toNat = ((m >>> 32) ||| (c >>> 32)).toNat
      rw [UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, Nat.shiftRight_or_distrib]
    rw [e, hc]; simp
  unfold copies
  apply key
  rcases u8_lt10 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The mask of a macro that reaches up to `x`. -/
theorem macro_top (m x : UInt64) (hx : x.toNat < 2 ^ 32) : (((m &&& (0xFFFFFFFF : UInt64)) ||| (x ◁ 32)) ▷ 32).toNat = x.toNat := by
  rw [shr_nat]
  show ((m &&& (0xFFFFFFFF : UInt64)) ||| (x <<< 32)).toNat / _ = _
  rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show x.toNat * 2 ^ 32 < 2 ^ 64 by omega), Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (show m.toNat % 2 ^ 32 < 2 ^ 32 by omega), Nat.shiftLeft_eq]
  omega

theorem kill_low {m : UInt64} (h : m.toUInt16.toNat < 1024) (d : UInt64) : (kill m d).toUInt16.toNat < 1024 := by
  unfold kill; rw [UInt64.toUInt16_and, UInt16.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left h
theorem copies_low {m : UInt64} (h : m.toUInt16.toNat < 1024) {d : UInt8} (hd : d < 10) : (copies m d).toUInt16.toNat < 1024 := by
  unfold copies; rw [UInt64.toUInt16_or, UInt16.toNat_or]
  refine Nat.or_lt_two_pow (n := 10) h ?_
  rcases u8_lt10 hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem bit10_low {m : UInt64} (h : m.toUInt16.toNat < 1024) : bit m 10 = false := by
  have e := bit_test m 10 (by decide)
  have e' : bit m 10 = m.toNat.testBit 10 := e
  rw [e', Nat.testBit_eq_decide_div_mod_eq]
  rw [UInt64.toNat_toUInt16] at h
  apply decide_eq_false
  omega

/-! ## The instruction at `pc` -/

section
variable {C : Ctx} {p1 : PackedIrProg} {mprot : BitSet} {W : Walk p1 mprot} {R s : Lowered p1 mprot} {pc g b : UInt32} {m m1 lw : UInt64} {t outb : ByteArray}

/-- What holds when `lower` has looked at the leader bit of `pc`: `m1` is the mask behind a possible barrier, and main is in the group of `pc`. -/
structure Here (C : Ctx) {p1 : PackedIrProg} {mprot : BitSet} (W : Walk p1 mprot) (R : Lowered p1 mprot) (pc : UInt32) (m m1 lw : UInt64) (g : UInt32) (t outb : ByteArray)
    (b : UInt32) (s : Lowered p1 mprot) : Prop where
  ok   : C.Ok
  inv  : Inv C W R pc m lw g t outb b s
  lt   : pc.toNat < C.n
  goes : C.L.test pc.toNat = true → b.toNat < pc.toNat → quickLoadContinuation C.L s.1 pc = true
  word : ∀ q < C.n, q / 64 = pc.toNat / 64 → bit lw q.toUInt32.toUInt64 = C.L.test q
  rel  : RelA m1 t (C.cur pc.toNat)
  low  : m1.toUInt16.toNat < 1024
  mac  : max pc.toNat (m1 ▷ 32).toNat = max pc.toNat (reach C.M pc.toNat)

local notation "opc" => opcT C.T pc.toNat
local notation "dst" => (regsT C.T pc.toNat &&& 15)
local notation "src" => (regsT C.T pc.toNat ▷ 4)

theorem Here.op (H : Here C W R pc m m1 lw g t outb b s) : opc ≠ 0 := H.inv.op H.lt

theorem Here.dst10 (H : Here C W R pc m m1 lw g t outb b s) (h1 : kindE C.ver opc ≠ 1) (h2 : kindE C.ver opc ≠ 2) (h3 : ¬ (opc = 0x07 ∧ dst = 10)) : dst < 10 := by
  rcases (H.ok.fine _ H.lt).dst with h | h | ⟨h, h' | h' | h'⟩
  · exact h
  · exact absurd h H.op
  · exact absurd h' h1
  · exact absurd h' h2
  · exact absurd ⟨h'.1, h⟩ h3

theorem Here.zero (H : Here C W R pc m m1 lw g t outb b s) : loW outb pc.toNat = 0 ∧ hiW outb pc.toNat = 0 := by
  have := H.inv.zero _ (Nat.le_refl _) H.lt
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The environment behind the instruction, from the lemma about its step. -/
theorem Here.env (H : Here C W R pc m m1 lw g t outb b s) (h18 : opc ≠ 0x18) :
    C.env (pc.toNat + 1) = nxt (stepAliasOp C.ver (!C.hcr) (C.cur pc.toNat) (op0 C.ver C.T C.n pc.toNat)) :=
  env_next H.ok C.hcr H.lt H.op fun h => h18 (kind2 H.ok _ _ H.lt h)

/-- An instruction that is no access, no `add r10`, and begins no macro: the slot stays as it was lifted. -/
theorem Here.plain (H : Here C W R pc m m1 lw g t outb b s) (hk : ¬ kindE C.ver opc < 3) (hb : ¬ (opc = 0x07 ∧ dst = 10)) (hh : opc ≠ 0xbf ∧ opc ≠ 0x67 ∧ opc ≠ 0x77) (h18 : opc ≠ 0x18)
    {m' : UInt64} {t' out' : ByteArray} (hrel : RelA m' t' (nxt (stepAliasOp C.ver (!C.hcr) (C.cur pc.toNat) (op0 C.ver C.T C.n pc.toNat)))) (hlow : m'.toUInt16.toNat < 1024) (ht : 2144 ≤ t'.size)
    (hmac : m' ▷ 32 = m1 ▷ 32 ∨ ((m' ▷ 32).toNat ≤ pc.toNat ∧ reach C.M pc.toNat ≤ pc.toNat)) (hsz : out'.size = 16 * C.n)
    (hout : ∀ q, (loW out' q, hiW out' q) = if q = pc.toNat then slot0 C.ver C.T C.n pc.toNat else (loW outb q, hiW outb q)) : Inv C W R (pc + 1) m' lw g t' out' b s := by
  have hM := M_none H.ok H.lt hh
  have hS := Ctx.S_plain H.ok H.lt H.op hk
  obtain ⟨tag, sub, d, x, off, f⟩ := Ctx.S_form H.ok H.lt H.op
  have hF : C.F pc.toNat = (C.S pc.toNat).1 := by
    apply fr_plain
    · rw [f.word, IrOpView.byte0_packLo]; exact f.other hk
    · rintro ⟨_, h1, h2⟩
      rw [f.word, IrOpView.byte0_packLo] at h1; rw [f.word, IrOpView.byte2_packLo] at h2
      obtain ⟨_, a, b, _⟩ := f.bump h1 h2; exact hb ⟨a, b⟩
  have hc : isCand C.win10 (C.F pc.toNat) = false := by
    rw [hF]; unfold isCand; rw [ev_none (by rw [f.word, IrOpView.byte0_packLo]; exact f.other hk)]; rfl
  refine H.inv.next H.ok H.lt H.goes H.word h18 (by rw [H.env h18]; exact hrel) hlow ht ?_ hsz (fun q _ => ?_) (by rw [hc]; simp)
  · rw [reach_same (.inl hM)]
    have := H.mac
    rcases hmac with h | ⟨h1, h2⟩
    · rw [h]; omega
    · omega
  · rw [hout, wait_none (.inl hM), hF, hS]

theorem Here.tsz (H : Here C W R pc m m1 lw g t outb b s) : 40 ≤ t.size := by have := H.inv.tsize; omega

theorem Here.k3 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 3) :
    Inv C W R (pc + 1) (kill m1 (dst).toUInt64) lw g t (out outb pc (headE C.ver opc ||| dstIn dst ||| srcIn (if opc &&& 0xF7 == 0x84 || opc == 0x87 then 0 else src))) b s := by
  have K := kindOk C.ver opc
  have n7 : opc ≠ 0x07 := fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)
  have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => n7 h.1)
  obtain ⟨_, _, st⟩ := step_kill (n := C.n) (a := !C.hcr) H.op (.inl k) H.rel hd
  refine H.plain (by rw [k]; decide) (fun h => n7 h.1) ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ (fun e => ?_) st (kill_low H.low _) H.inv.tsize (.inl (kill_top _ hd)) (by rw [out_size]; exact H.inv.size) fun q => ?_
  · have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide)
  · have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide)
  · have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)
  · have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)
  · rw [out_words H.inv.size H.ok.small H.lt]
    split
    · rename_i e; subst e
      rw [H.zero.2]; unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (3 : UInt8) < 2 by decide, show ¬ (3 : UInt8) = 2 by decide]
    · rfl

theorem Here.k4 (H : Here C W R pc m m1 lw g t outb b s) (k : kindE C.ver opc = 4) :
    Inv C W R (pc + 1) (kill m1 (dst).toUInt64) lw g t (outHi (out outb pc (headE C.ver opc ||| dstIn dst)) pc (immT C.T pc.toNat)) b s := by
  have K := kindOk C.ver opc
  have n7 : opc ≠ 0x07 := fun e => by have := K.k9.mpr e; rw [k] at this; exact absurd this (by decide)
  have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => n7 h.1)
  obtain ⟨_, _, st⟩ := step_kill (n := C.n) (a := !C.hcr) H.op (.inr (.inl k)) H.rel hd
  refine H.plain (by rw [k]; decide) (fun h => n7 h.1) ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ (fun e => ?_) st (kill_low H.low _) H.inv.tsize (.inl (kill_top _ hd))
    (by rw [outHi_size, out_size]; exact H.inv.size) fun q => ?_
  · have := K.k8.mpr e; rw [k] at this; exact absurd this (by decide)
  · have := K.k11.mpr e; rw [k] at this; exact absurd this (by decide)
  · have := K.k12.mpr e; rw [k] at this; exact absurd this (by decide)
  · have := K.k14.mpr e; rw [k] at this; exact absurd this (by decide)
  · have hw := out_words H.inv.size H.ok.small H.lt (headE C.ver opc ||| dstIn dst) q
    rw [outHi_words (by rw [out_size]; exact H.inv.size) H.ok.small H.lt]
    by_cases e : q = pc.toNat
    · rw [ite_eq_left e] at hw ⊢; rw [ite_eq_left e]
      rw [show loW (out outb pc (headE C.ver opc ||| dstIn dst)) q = _ from congrArg Prod.fst hw]
      unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (4 : UInt8) < 2 by decide, show ¬ (4 : UInt8) = 2 by decide, show ¬ (4 : UInt8) = 3 by decide]
    · rw [ite_eq_right e] at hw ⊢; rw [ite_eq_right e]; exact hw

end
end Trjitt.Ir.QuickFront.Fuse
