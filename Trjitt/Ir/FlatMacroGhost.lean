-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroWords
import Trjitt.Ir.SymbolicMacroRule
import Trjitt.Tactics.OpenPrivate

/-!
# The tests of the macro walk on the ways into a slot and on liveness

`ghost`: main's table of edges, read off `D`. Nothing computes it.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

open_private Trjitt.Ir.smr_baReadU64LE_getLsbD from Trjitt.Ir.SymbolicMacroRule

/-- What the walk's environment says of the program. -/
structure EnvOk (p : PackedIrProg) (L : ByteArray) (E : Env) : Prop where
  lt    : p.numSlots < 2 ^ 27
  n     : E.n = p.numSlots.toUInt32
  swap  : E.swap = p.version.swapSubImm
  pqr   : E.pqr = p.version.enablePqr
  callx : E.callx = (scanProgFlags p).hasCallReg
  ways  : WaysIn p E.D
  live  : ∀ q, q < 2 ^ 31 → liveAt E.L q.toUInt32 = (getSlotLive L p.numSlots q).toUInt32

theorem EnvOk.nn {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) : E.n.toNat = p.numSlots := by
  rw [h.n]; exact SlabCursor.toUInt32_toNat h.lt

/-- The degree of a slot as main counts it. -/
def degOf (p : PackedIrProg) (D : ByteArray) (q : Nat) : UInt8 :=
  if q = 0 then 3 else if D.get! q &&& 3 = 0 then 1 else if D.get! q &&& 3 = 3 then 2 else 3

def ghost (p : PackedIrProg) (E : Env) : ExactFlow :=
  { numSlots := p.numSlots, numBlocks := 0, inDeg := ⟨Array.ofFn (n := p.numSlots) fun q => degOf p E.D q.val⟩, blkPredPc0 := .empty, blkPredPc1 := .empty,
    hasCallReg := E.callx }

theorem ghost_deg (p : PackedIrProg) (E : Env) (q : Nat) : (ghost p E).inDegOf q = if q < p.numSlots then degOf p E.D q else 3 := by
  have hs : (ghost p E).inDeg.size = p.numSlots := by show (Array.ofFn _).size = _; simp
  unfold ExactFlow.inDegOf
  rw [hs]
  split
  · rename_i h
    show (Array.ofFn (n := p.numSlots) fun q => degOf p E.D q.val)[q]! = _
    simp [h]
  · rfl

/-! ## The bytes of `inner` -/

theorem mask_bits : ∀ m : Fin 9, 0 < m.val → ∀ i : Fin 64,
    ((0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - 8 * m.val.toUInt32).toUInt64).toBitVec.getLsbD i.val = decide (i.val < 8 * m.val) := by decide +kernel

theorem read64_bits (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) (j t : Nat) (hj : j < 8) (ht : t < 8) :
    (baReadU64LE b off).toBitVec.getLsbD (8 * j + t) = (b.get! (off + j)).toBitVec.getLsbD t := by
  rw [smr_baReadU64LE_getLsbD b off h _ (by omega), show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega]

/-- Bit `t` of the byte of slot `pc + 1 + j`. -/
theorem inner_bit {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc m : UInt32} (hp : pc.toNat < p.numSlots) (h0 : 0 < m.toNat) (hm : m.toNat ≤ 8)
    {j t : Nat} (hj : j < m.toNat) (ht : t < 8) : (inner E pc m).toBitVec.getLsbD (8 * j + t) = (E.D.get! (pc.toNat + 1 + j)).toBitVec.getLsbD t := by
  have hl := h.lt
  have hs := h.ways.size
  have e1 : (pc + 1).toNat = pc.toNat + 1 := SlabCursor.u32_add_toNat (k := 1) (by show _ + 1 < _; omega)
  unfold inner r64
  rw [e1, UInt64.toBitVec_and, BitVec.getLsbD_and, read64_bits _ _ (by omega) j t (by omega) ht]
  have := mask_bits ⟨m.toNat, by omega⟩ h0 ⟨8 * j + t, by omega⟩
  rw [show m.toNat.toUInt32 = m by simp] at this
  have this : (ShiftRight.shiftRight (0xFFFFFFFFFFFFFFFF : UInt64) (64 - 8 * m).toUInt64).toBitVec.getLsbD (8 * j + t) = decide (8 * j + t < 8 * m.toNat) := this
  rw [this, decide_eq_true (by show 8 * j + t < 8 * m.toNat; omega), Bool.and_true]

theorem u8_ext {a b : UInt8} (h : ∀ t < 8, a.toBitVec.getLsbD t = b.toBitVec.getLsbD t) : a = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi; exact h i hi

theorem plain_zero {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc m : UInt32} (hp : pc.toNat < p.numSlots) (h0 : 0 < m.toNat) (hm : m.toNat ≤ 8)
    (he : inner E pc m = 0) {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ m.toNat) : E.D.get! (pc.toNat + k) = 0 := by
  apply u8_ext; intro t ht
  have := inner_bit h hp h0 hm (j := k - 1) (by omega) ht
  rw [show pc.toNat + 1 + (k - 1) = pc.toNat + k by omega] at this
  rw [← this, he]; simp

theorem noInterior_of {p : PackedIrProg} {pc : Nat} : ∀ {k : Nat}, (∀ j, 1 ≤ j → j ≤ k → p.isLeader (pc + j) = false) → noInteriorLeaders p pc k = true
  | 0, _ => rfl
  | k + 1, h => by
    unfold noInteriorLeaders
    rw [noInterior_of fun j h1 h2 => h j h1 (by omega), show pc + k + 1 = pc + (k + 1) by omega, h (k + 1) (by omega) (Nat.le_refl _)]; rfl

/-- `plain` says what main asks of a straight span. -/
theorem plain_ok {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc m : UInt32} (hm : 0 < m.toNat ∧ m.toNat ≤ 8) (hp : pc.toNat + m.toNat < p.numSlots)
    (he : plain E pc m = true) : noInteriorLeaders p pc.toNat m.toNat = true := by
  have he : inner E pc m = 0 := by simpa [plain] using he
  refine noInterior_of fun j h1 h2 => ?_
  cases hl : p.isLeader (pc.toNat + j) with
  | false => rfl
  | true =>
    have := h.ways.lead (pc.toNat + j) (by omega) (by omega) hl
    rw [plain_zero h (by omega) hm.1 hm.2 he h1 h2] at this
    exact absurd rfl this

/-- Fifteen slots at once. -/
theorem plain15 {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc : UInt32} (hp : pc.toNat + 16 ≤ p.numSlots)
    (h1 : inner E pc 8 = 0) (h2 : inner E (pc + 8) 7 = 0) : noInteriorLeaders p pc.toNat 15 = true := by
  have hl := h.lt
  have e8 : (pc + 8).toNat = pc.toNat + 8 := SlabCursor.u32_add_toNat (k := 8) (by show _ + 8 < _; omega)
  refine noInterior_of fun j j1 j2 => ?_
  cases hl : p.isLeader (pc.toNat + j) with
  | false => rfl
  | true =>
    have := h.ways.lead (pc.toNat + j) (by omega) (by omega) hl
    by_cases c : j ≤ 8
    · rw [plain_zero h (by omega) (by decide) (by decide) h1 j1 c] at this
      exact absurd rfl this
    · have e := plain_zero h (pc := pc + 8) (k := j - 8) (by omega) (by decide) (by decide) h2 (by omega) (by show _ ≤ 7; omega)
      rw [e8, show pc.toNat + 8 + (j - 8) = pc.toNat + j by omega] at e
      rw [e] at this
      exact absurd rfl this

theorem fork7 : ∀ i : Fin 8, ∀ t : Fin 8, (0x0707070707070707 : UInt64).toBitVec.getLsbD (8 * i.val + t.val) = (7 : UInt8).toBitVec.getLsbD t.val := by decide +kernel
theorem fork3 : ∀ i : Fin 8, ∀ t : Fin 8, (0x0303030303030303 : UInt64).toBitVec.getLsbD (8 * i.val + t.val) = (3 : UInt8).toBitVec.getLsbD t.val := by decide +kernel
theorem forkAt : ∀ a : Fin 4, ∀ i : Fin 8, ∀ t : Fin 8, (if a.val.toUInt32 == 0 then (0 : UInt64) else (3 : UInt64) <<< ((a.val.toUInt32 - 1) <<< (3 : UInt32)).toUInt64 : UInt64).toBitVec.getLsbD (8 * i.val + t.val) =
    (if i.val + 1 = a.val then (3 : UInt8) else 0).toBitVec.getLsbD t.val := by decide +kernel

theorem fork_byte {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc m a : UInt32} (hp : pc.toNat < p.numSlots) (h0 : 0 < m.toNat) (hm : m.toNat ≤ 8)
    (ha : a.toNat < 4) (he : fork E pc m a = true) {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ m.toNat) :
    E.D.get! (pc.toNat + k) &&& (if E.callx then 7 else 3) = if k = a.toNat then 3 else 0 := by
  have he : (inner E pc m &&& (if E.callx then (0x0707070707070707 : UInt64) else 0x0303030303030303)) =
      (if a == 0 then (0 : UInt64) else (3 : UInt64) <<< ((a - 1) <<< (3 : UInt32)).toUInt64 : UInt64) := beq_iff_eq.mp he
  apply u8_ext; intro t ht
  have e := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (8 * (k - 1) + t)) he
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, inner_bit h hp h0 hm (by omega) ht, show pc.toNat + 1 + (k - 1) = pc.toNat + k by omega] at e
  have e2 := forkAt ⟨a.toNat, ha⟩ ⟨k - 1, by omega⟩ ⟨t, ht⟩
  rw [show a.toNat.toUInt32 = a by simp] at e2
  rw [show k - 1 + 1 = k by omega] at e2
  rw [e2] at e
  rw [← e, UInt8.toBitVec_and, BitVec.getLsbD_and]
  congr 1
  cases E.callx
  · exact (fork3 ⟨k - 1, by omega⟩ ⟨t, ht⟩).symm
  · exact (fork7 ⟨k - 1, by omega⟩ ⟨t, ht⟩).symm

theorem and7 : ∀ x : UInt8, (x &&& 7 = 0 → x &&& 3 = 0 ∧ x &&& 4 = 0) ∧ (x &&& 7 = 3 → x &&& 3 = 3 ∧ x &&& 4 = 0) := SlabCursor.u8_all (by decide +kernel)

theorem safe_go {p : PackedIrProg} {flow : ExactFlow} {pc d : Nat} : ∀ {k : Nat},
    (∀ j, 1 ≤ j → j ≤ k → pc + j ≠ p.entryPc ∧ flow.inDegOf (pc + j) = if j = d then 2 else 1) → diamondInteriorSafe.go p flow pc d k = true
  | 0, _ => rfl
  | k + 1, h => by
    unfold diamondInteriorSafe.go
    obtain ⟨a, b⟩ := h (k + 1) (by omega) (Nat.le_refl _)
    rw [safe_go fun j h1 h2 => h j h1 (by omega)]
    simp only [Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨a, b.trans ?_⟩
    by_cases e : k + 1 = d
    · subst e; simp
    · simp [e]

/-- `fork` says what main asks of a span with branches in it. -/
theorem fork_ok {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc m a : UInt32} (hm : 0 < m.toNat ∧ m.toNat ≤ 8) (hp : pc.toNat + m.toNat < p.numSlots)
    (ha : a.toNat < 4) (he : fork E pc m a = true) : diamondInteriorSafe p (ghost p E) pc.toNat (m.toNat + 1) a.toNat = true := by
  have B := fun (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ m.toNat) => fork_byte h (by omega) hm.1 hm.2 ha he h1 h2
  have C : ∀ k, 1 ≤ k → k ≤ m.toNat → E.D.get! (pc.toNat + k) &&& 3 = (if k = a.toNat then 3 else 0) := fun k h1 h2 => by
    have := B k h1 h2
    cases hc : E.callx with
    | false => simpa [hc] using this
    | true =>
      rw [hc] at this
      have q := and7 (E.D.get! (pc.toNat + k))
      split
      · rename_i e; rw [ite_eq_left e] at this; exact (q.2 this).1
      · rename_i e; rw [ite_eq_right e] at this; exact (q.1 this).1
  unfold diamondInteriorSafe
  simp only [Nat.add_sub_cancel, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · cases hc : E.callx with
    | false => exact .inl hc
    | true =>
      right
      refine noInterior_of fun j h1 h2 => ?_
      cases hl : p.isLeader (pc.toNat + j) with
      | false => rfl
      | true =>
        have := B j h1 h2
        rw [hc] at this
        have q := and7 (E.D.get! (pc.toNat + j))
        refine absurd ?_ (h.ways.lead _ (by omega) (by omega) hl)
        by_cases e : j = a.toNat
        · rw [ite_eq_left e] at this; exact (q.2 this).2
        · rw [ite_eq_right e] at this; exact (q.1 this).2
  · refine safe_go fun j h1 h2 => ?_
    have c := C j h1 h2
    constructor
    · intro e
      split at c
      · exact (h.ways.two _ (by omega) (by omega) c).1.entry e
      · exact (h.ways.one _ (by omega) (by omega) c).1.entry e
    · rw [ghost_deg]
      simp only [show pc.toNat + j < p.numSlots by omega, ↓reduceIte, degOf, show ¬ pc.toNat + j = 0 by omega]
      rw [c]
      split <;> rfl

theorem zero_safe {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc n : Nat} (hn : pc + n ≤ p.numSlots) (hz : ∀ k, 1 ≤ k → k < n → E.D.get! (pc + k) = 0) :
    diamondInteriorSafe p (ghost p E) pc n 0 = true := by
  unfold diamondInteriorSafe
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · right
    refine noInterior_of fun j h1 h2 => ?_
    cases hl : p.isLeader (pc + j) with
    | false => rfl
    | true =>
      have := h.ways.lead _ (by omega) (by omega) hl
      rw [hz j h1 (by omega)] at this
      exact absurd rfl this
  · refine safe_go fun j h1 h2 => ?_
    have c : E.D.get! (pc + j) &&& 3 = 0 := by rw [hz j h1 (by omega)]; rfl
    refine ⟨(h.ways.one _ (by omega) (by omega) c).1.entry, ?_⟩
    rw [ghost_deg]
    simp only [show pc + j < p.numSlots by omega, ↓reduceIte, degOf, show ¬ pc + j = 0 by omega, c, show ¬ j = 0 by omega]

/-- A straight span is entered from the front only. -/
theorem plain_safe {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc m : UInt32} {n : Nat} (he : plain E pc m = true) (hn : n = m.toNat + 1)
    (hm : 0 < m.toNat ∧ m.toNat ≤ 8) (hp : pc.toNat + n ≤ p.numSlots) : diamondInteriorSafe p (ghost p E) pc.toNat n 0 = true :=
  zero_safe h hp fun _ h1 h2 => plain_zero h (by omega) hm.1 hm.2 (by simpa [plain] using he) h1 (by omega)

theorem plain15_safe {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {pc : UInt32} (hp : pc.toNat + 16 ≤ p.numSlots)
    (h1 : inner E pc 8 = 0) (h2 : inner E (pc + 8) 7 = 0) : diamondInteriorSafe p (ghost p E) pc.toNat 16 0 = true := by
  have hl := h.lt
  have e8 : (pc + 8).toNat = pc.toNat + 8 := SlabCursor.u32_add_toNat (k := 8) (by show _ + 8 < _; omega)
  refine zero_safe h hp fun j j1 j2 => ?_
  by_cases c : j ≤ 8
  · exact plain_zero h (by omega) (by decide) (by decide) h1 j1 c
  · have e := plain_zero h (pc := pc + 8) (k := j - 8) (by omega) (by decide) (by decide) h2 (by omega) (by show _ ≤ 7; omega)
    rwa [e8, show pc.toNat + 8 + (j - 8) = pc.toNat + j by omega] at e

/-! ## Dead registers -/

theorem bitR_eq : ∀ r : UInt8, r.toNat < 11 → bitR r.toUInt32 = (regBit r).toUInt32 := SlabCursor.u8_all (by decide +kernel)

theorem dead_nat {p : PackedIrProg} {L : ByteArray} {E : Env} (h : EnvOk p L E) {q : UInt32} {r : UInt8} (hq : q.toNat < 2 ^ 31) (hr : r.toNat < 11)
    (hd : dead E q r.toUInt32 = true) : isRegDeadAt L p.numSlots q.toNat r = true := by
  have hd : liveAt E.L q &&& bitR r.toUInt32 = 0 := by simpa only [dead, beq_iff_eq] using hd
  have e := h.live q.toNat hq
  rw [show q.toNat.toUInt32 = q by simp] at e
  rw [e, bitR_eq r hr, ← UInt16.toUInt32_and] at hd
  unfold isRegDeadAt
  rw [beq_iff_eq]
  apply UInt16.toNat_inj.mp
  have := congrArg UInt32.toNat hd
  rwa [u32_toNat_u16] at this

end Trjitt.Ir.FlatOptimizer
