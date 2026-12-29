-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroGhost
import Trjitt.Ir.FlatMacroRules1
import Trjitt.Ir.FlatMacroRules2
import Trjitt.Ir.FlatMacroRules3
import Trjitt.Ir.FlatMacroRules4
import Trjitt.Ir.FlatMacroRules6

/-!
# From the words a matcher looks at to a rule of main

`At`: the walk stands at slot `pc`, and from there on the words are those of `p`. `Fires`: a rule of main fires at `pc`, and its operation has the words `w` and `hi`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

structure At (p : PackedIrProg) (L : ByteArray) (E : Env) (s : ByteArray) (pc : UInt32) : Prop where
  ok    : EnvOk p L E
  plain : ∀ q < p.numSlots, PlainAt p q
  lt    : pc.toNat < p.numSlots
  win   : NoWindow p
  /-- The slots ahead of the walk are as they were. -/
  ahead : ∀ q, pc.toNat ≤ q → q < p.numSlots → (baReadU64LE s (16 * q), baReadU64LE s (16 * q + 8)) = p.getSlotRaw q

/-- The slots a rule covers, and whether it clears the block starts among them, as `macros` reads them off the low word. -/
def spanOf (w : UInt64) : UInt32 := if tagOf w == 28 then 2 else dstOf w
def clrOf (E : Env) (w : UInt64) : Bool := tagOf w == 29 && !E.callx && ((opOf w - 2 < 5) || opOf w == 12 || opOf w == 13)

def Fires (p : PackedIrProg) (L : ByteArray) (E : Env) (pc : Nat) (w hi : UInt64) : Prop :=
  ∃ r, Matched p (scanProgFlags p) (exitMask p) L (ghost p E) pc r ∧ r.op2.encodeSlot = (w, hi) ∧ r.span = (spanOf w).toNat ∧ r.clrInteriorLeaders = clrOf E w ∧
    (isDiamond r.op2 = true ∨ diamondInteriorSafe p (ghost p E) pc r.span 0 = true)

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32}

theorem At.add (h : At p L E s pc) {k : UInt32} (hk : k.toNat ≤ 16) : (pc + k).toNat = pc.toNat + k.toNat := by
  have := h.lt; have := h.ok.lt
  exact SlabCursor.u32_add_toNat (by omega)

theorem At.le (h : At p L E s pc) {k : UInt32} (hk : k.toNat ≤ 16) (hl : pc + k ≤ E.n) : pc.toNat + k.toNat ≤ p.numSlots := by
  have := UInt32.le_iff_toNat_le.mp hl
  rwa [h.add hk, h.ok.nn] at this

theorem At.slot (h : At p L E s pc) (k : UInt32) (hk : k.toNat ≤ 16) (hl : pc.toNat + k.toNat < p.numSlots) :
    Slot p (pc.toNat + k.toNat) (FlatOptimizer.slot s (pc + k)) (immOf s (pc + k)) := by
  have hn := h.ok.lt
  have ea := h.add hk
  have e := h.ahead (pc.toNat + k.toNat) (by omega) hl
  have e4 : (ShiftLeft.shiftLeft (pc + k) (4 : UInt32)).toNat = 16 * (pc.toNat + k.toNat) := by
    rw [← ea]; exact SlabCursor.u32_shl4_toNat (by omega)
  have e8 : (ShiftLeft.shiftLeft (pc + k) (4 : UInt32) + 8).toNat = 16 * (pc.toNat + k.toNat) + 8 := by
    rw [SlabCursor.u32_add_toNat (k := 8) (by rw [e4]; show _ + 8 < _; omega), e4]; rfl
  have c := (h.plain _ hl).code
  have e1 : FlatOptimizer.slot s (pc + k) = (p.getSlotRaw (pc.toNat + k.toNat)).1 := by
    unfold FlatOptimizer.slot r64; rw [e4]; exact congrArg Prod.fst e
  refine ⟨(p.getSlotRaw (pc.toNat + k.toNat)).2, ?_, ?_, ?_⟩
  · rw [e1]; rfl
  · unfold immOf r64; rw [e8, ← e]; rfl
  · rw [e1]; exact c

theorem At.slot0 (h : At p L E s pc) : Slot p pc.toNat (FlatOptimizer.slot s pc) (immOf s pc) := by
  have := h.slot 0 (by decide) h.lt
  rw [show pc + 0 = pc by simp] at this
  exact this

/-! ## Results -/

variable {o : Option (CertifiedSpanRule p (scanProgFlags p) (exitMask p) L pc.toNat)}

/-- The rules that `fork` guards. -/
def forked (k : MacroKind) : Bool := (k.toU8.toUInt32 - 2 < 5) || k.toU8.toUInt32 == 12 || k.toU8.toUInt32 == 13

/-- `high`, once the kind and the span are known. -/
def highBy (E : Env) (s : ByteArray) (pc : UInt32) (a : UInt64) (kind span : UInt32) : UInt64 :=
  if kind == 11 then let b := slot s (pc + 1); two (if keyOf b == 0x0001 then immOf s (pc + 1) else 0 - immOf s (pc + 1)) 0
  else if kind == 17 || kind == 18 then two (ShiftRight.shiftRight a (48 : UInt64)).toUInt32 0
  else if kind == 7 || kind == 8 then two (64 - immOf s (pc + span - 1)) 0
  else if kind == 10 then two (immOf s (pc + span - 2)) 0
  else if kind == 9 then two (immOf s (pc + span - 2)) (ones32 (immOf s (pc + span - 1)) 0)
  else if kind == 2 || kind == 3 then
    let q := if tagOf a - 11 < 2 then pc else pc + 1
    let j := slot s q
    let isImm := tagOf j == 11
    let head := opOf j ||| (if isImm then 256 else 0)
    let rest := if kind == 2 then ShiftLeft.shiftLeft (rhsOf j) (16 : UInt32)
      else
        let yes := if q == pc then immOf s (pc + 3) else immOf s pc
        if yes == 1 then 0 else 0x10000
    two (head ||| rest) (if isImm then immOf s q else 0)
  else if kind < 2 then two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + span - 2)) 0
  else if kind == 14 then two ((if opOf a == 9 then 1 else 0) ||| (if E.pqr then 2 else 0)) (immOf s pc)
  else if kind == 15 then two (if opOf a == 9 then 1 else 0) (immOf s pc)
  else 0

theorem one_safe {q : Nat} : diamondInteriorSafe p (ghost p E) q 1 0 = true := by
  unfold diamondInteriorSafe
  show (!_ || noInteriorLeaders p q 0) && true = true
  unfold noInteriorLeaders; simp

/-- The rule guards its slots itself, or they were found entered from the front only. -/
macro "guarded" : tactic => `(tactic| first
  | exact .inl rfl
  | exact .inr one_safe
  | exact .inr (plain_safe (At.ok (by assumption)) (by assumption) rfl (by decide) (by assumption)))

theorem Fires.macro (h : At p L E s pc) {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (H : Hit o (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) sp.toNat (if forked k then !(scanProgFlags p).hasCallReg else false))
    (hm : ∀ r, o = some r → Matched p (scanProgFlags p) (exitMask p) L (ghost p E) pc.toNat r) {a w : UInt64}
    (ew : w = macro_ k.toU8.toUInt32 sp.toUInt32 ((ct &&& (0x0F : UInt8)) ||| ((ca &&& (0x0F : UInt8)) <<< (4 : UInt8))).toUInt32 r0.toUInt32 r1.toUInt32 r2.toUInt32 r3.toUInt32)
    (eh : highBy E s pc a k.toU8.toUInt32 sp.toUInt32 = two a0 a1)
    (hs : isDiamond (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true ∨ diamondInteriorSafe p (ghost p E) pc.toNat sp.toNat 0 = true := by guarded) : Fires p L E pc.toNat w (high E s pc a w) := by
  obtain ⟨r, h1, h2, h3, h4⟩ := H
  have c := macro_code k sp ct ca r0 r1 r2 r3 a0 a1
  have e1 : w = (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).encodeSlot.1 := ew.trans (congrArg Prod.fst c).symm
  have t : tagOf w = 29 := by rw [e1, tagOf_eq, byte0_macro]; rfl
  have k1 : opOf w = k.toU8.toUInt32 := by rw [e1, opOf_eq, byte1_macro]
  have k2 : dstOf w = sp.toUInt32 := by rw [e1, dstOf_eq, byte2_macro]
  refine ⟨r, hm r h1, ?_, ?_, ?_, by rw [h2, h3]; exact hs⟩
  · rw [h2, c, ← ew]
    refine Prod.ext rfl (Eq.trans eh.symm ?_)
    unfold high
    rw [t, k1, k2]; rfl
  · rw [h3]; unfold spanOf; rw [t, k2]; exact (u32_toNat_u8 sp).symm
  · rw [h4]; unfold clrOf; rw [t, k1, h.ok.callx]
    show _ = (true && _ && forked k)
    cases forked k <;> cases (scanProgFlags p).hasCallReg <;> rfl

theorem Fires.fused (_ : At p L E s pc) {w32 isImm : Bool} {al : AluOp} {c : JmpCond} {d r : UInt8} {of : Int16} {i : Int32}
    (H : Hit o (.fusedCmpBranch w32 isImm al c d r of i 0) 2 false) (hm : ∀ r, o = some r → Matched p (scanProgFlags p) (exitMask p) L (ghost p E) pc.toNat r) {a w : UInt64}
    (ew : w = (IrOpView.fusedCmpBranch w32 isImm al c d r of i 0).encodeSlot.1) (eh : (if tagOf a &&& 1 == 1 then immOf s pc else 0) = i.toUInt32)
    (hs : isDiamond (.fusedCmpBranch w32 isImm al c d r of i 0) = true ∨ diamondInteriorSafe p (ghost p E) pc.toNat 2 0 = true := by guarded) :
    Fires p L E pc.toNat w (high E s pc a w) := by
  obtain ⟨r, h1, h2, h3, h4⟩ := H
  have t : tagOf w = 28 := by rw [ew, tagOf_eq, byte0_fused]; rfl
  refine ⟨r, hm r h1, ?_, ?_, ?_, by rw [h2, h3]; exact hs⟩
  · rw [h2, ew]
    refine Prod.ext rfl ?_
    rw [← ew]; unfold high; rw [t]
    show _ = two (if tagOf a &&& 1 == 1 then immOf s pc else 0) 0
    rw [eh]; rfl
  · rw [h3]; unfold spanOf; rw [t]; rfl
  · rw [h4]; unfold clrOf; rw [t]; rfl
end

/-! ## Numbers -/

theorem lt_lit {x : UInt8} {k : UInt32} : x.toUInt32 < k ↔ x.toNat < k.toNat := by rw [UInt32.lt_iff_toNat_lt, u32_toNat_u8]
theorem between_nat {x lo hi : UInt32} (h : between x lo hi = true) (h1 : 0 < lo.toNat) (h2 : lo.toNat ≤ hi.toNat) : lo.toNat ≤ x.toNat ∧ x.toNat ≤ hi.toNat := by
  have h : x - lo ≤ hi - lo := by simpa [between] using h
  have h := UInt32.le_iff_toNat_le.mp h
  have hx := x.toNat_lt; have hh := hi.toNat_lt
  rw [UInt32.toNat_sub, UInt32.toNat_sub] at h
  omega
theorem int32_nat {x : UInt32} (h : x.toNat < 2 ^ 31) : (Int32.ofUInt32 x).toInt = x.toNat := by
  show x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2 * x.toNat < 2 ^ 32 then (x.toNat : Int) else _) = _
  rw [ite_eq_left (by omega)]
theorem between_int {x hi : UInt32} (h : between x 1 hi = true) (h2 : 1 ≤ hi.toNat ∧ hi.toNat < 2 ^ 31) :
    1 ≤ (Int32.ofUInt32 x).toInt ∧ (Int32.ofUInt32 x).toInt ≤ hi.toNat ∧ (Int32.ofUInt32 x).toInt.toNat.toUInt32 = x := by
  have := between_nat h (by decide) (by show 1 ≤ _; omega)
  have e1 : (1 : UInt32).toNat = 1 := rfl
  rw [int32_nat (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rw [Int.toNat_natCast]; simp

theorem mask_shape : ∀ m : Nat, m &&& (m + 1) = 0 → ∃ w, m = 2 ^ w - 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro h
    by_cases h0 : m = 0
    · exact ⟨0, h0⟩
    have e1 : (m &&& (m + 1)) / 2 = (m / 2) &&& ((m + 1) / 2) := Nat.and_div_two
    rw [h] at e1
    by_cases ho : m % 2 = 1
    · obtain ⟨w, hw⟩ := ih (m / 2) (by omega) (by rw [show m / 2 + 1 = (m + 1) / 2 by omega]; exact e1.symm)
      refine ⟨w + 1, ?_⟩
      have := Nat.two_pow_pos w
      rw [Nat.pow_succ]; omega
    · rw [show (m + 1) / 2 = m / 2 by omega, Nat.and_self] at e1
      omega

theorem ones32_pow : ∀ (w : Nat) (m k : UInt32), w ≤ 31 → m.toNat = 2 ^ w - 1 → ones32 m k = k + w.toUInt32
  | 0, m, k, _, h => by
    have : m = 0 := UInt32.toNat_inj.mp h
    subst this; unfold ones32; simp
  | w + 1, m, k, hw, h => by
    have p := Nat.two_pow_pos w
    have hm : m ≠ 0 := fun e => by rw [e, Nat.pow_succ] at h; have : (0 : UInt32).toNat = 0 := rfl; omega
    unfold ones32
    rw [dite_eq_right hm, ones32_pow w _ _ (by omega) (by
      show (m >>> (1 : UInt32)).toNat = _
      rw [shr_nat _ _ (by decide), h, Nat.pow_succ]; show _ / 2 = _; omega)]
    rw [UInt32.add_assoc]; congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add]; simp; omega

theorem width_all : ∀ w : Fin 31, Trjitt.Backend.BitVecBridges.maskWidthOfInt32 (Int32.ofUInt32 (2 ^ (w.val + 1) - 1).toUInt32) = some (w.val + 1) := by decide +kernel

/-- A mask of low ones, its width as main finds it and as `ones32` counts it. -/
theorem mask_width {m i : UInt32} (h : isMask m = true) (hi : i.toNat < 64) (hf : m.toUInt64 ≤ ShiftRight.shiftRight (0xFFFFFFFFFFFFFFFF : UInt64) i.toUInt64) :
    ∃ w, Trjitt.Backend.BitVecBridges.maskWidthOfInt32 (Int32.ofUInt32 m) = some w ∧ ones32 m 0 = w.toUInt32 ∧ i.toNat + w ≤ 64 := by
  simp only [isMask, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have h1 := UInt32.lt_iff_toNat_lt.mp h1
  have h1 : m.toNat < 2 ^ 31 := h1
  have h3 := congrArg UInt32.toNat h2
  rw [UInt32.toNat_and, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)] at h3
  obtain ⟨w, hw⟩ := mask_shape _ h3
  have wl : w ≤ 31 := by
    apply Nat.le_of_lt_succ; apply Nat.lt_of_not_le; intro hc
    have := Nat.pow_le_pow_right (n := 2) (by decide) hc
    omega
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with e | e
    · subst e; exact absurd (UInt32.toNat_inj.mp hw) h0
    · exact e
  have em : m = (2 ^ (w - 1 + 1) - 1).toUInt32 := by
    rw [show w - 1 + 1 = w by omega, ← hw]; simp
  refine ⟨w, ?_, ?_, ?_⟩
  · have := width_all ⟨w - 1, by omega⟩
    dsimp only at this
    rw [← em, show w - 1 + 1 = w by omega] at this
    exact this
  · rw [ones32_pow w m 0 wl hw]; simp
  · have hf := UInt64.le_iff_toNat_le.mp hf
    have hf : m.toUInt64.toNat ≤ ((0xFFFFFFFFFFFFFFFF : UInt64) >>> i.toUInt64).toNat := hf
    rw [shr64_nat _ _ (by simpa using hi), UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, hw, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl] at hf
    apply Nat.le_of_not_lt; intro hc
    have k1 : 2 ^ (65 - i.toNat) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have k2 : 2 ^ 64 = 2 ^ (64 - i.toNat) * 2 ^ i.toNat := by rw [← Nat.pow_add]; congr 1; omega
    have k3 : (2 ^ 64 - 1) / 2 ^ i.toNat < 2 ^ (64 - i.toNat) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← k2]; decide)
    have k4 : 2 ^ (65 - i.toNat) = 2 * 2 ^ (64 - i.toNat) := by rw [show 65 - i.toNat = 64 - i.toNat + 1 by omega, Nat.pow_succ]; omega
    have k5 := Nat.two_pow_pos (64 - i.toNat)
    omega

end Trjitt.Ir.FlatOptimizer
