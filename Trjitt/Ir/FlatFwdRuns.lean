-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdRecord

/-!
# The table of runs

`access` records an access of the open block: which slot, and in which run. Nothing else of the table matters to correctness: whatever window and distance `windows` gives a recorded access,
it stays the same access. So `Runs` says only that the records name slots of the block, each once, and that every run named has a window below 2 after `assign`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-- Record `i` begins at byte `64 + 32 * i`: a run in its first 24 bytes, a recorded access in the last 8. -/
abbrev runs (T : ByteArray) : Nat := (baReadU32LE T 0).toNat
abbrev seen (T : ByteArray) : Nat := (baReadU32LE T 4).toNat
abbrev slotAt (T : ByteArray) (j : Nat) : Nat := (baReadU32LE T (64 + 32 * j + 24)).toNat
abbrev runAt (T : ByteArray) (j : Nat) : Nat := (baReadU32LE T (64 + 32 * j + 28)).toNat

/-- The accesses recorded lie in slots `lo` to `hi`, each once. -/
structure Runs (T : ByteArray) (live : UInt32) (lo hi : Nat) : Prop where
  size  : T.size = 0 ∨ (2112 ≤ T.size ∧ 64 + 32 * seen T ≤ T.size)
  few   : runs T ≤ seen T
  count : seen T + lo ≤ hi
  open_ : ∀ base < 11, live &&& bitR base ≠ 0 → (baReadU32LE T (8 + 4 * base.toNat)).toNat < runs T
  run   : ∀ j < seen T, runAt T j < runs T
  slot  : ∀ j < seen T, lo ≤ slotAt T j ∧ slotAt T j < hi
  once  : ∀ i j, i < j → j < seen T → slotAt T i < slotAt T j

/-! ## Reads after writes of another width -/

theorem rd_w64 (t : ByteArray) (a b : Nat) (v : UInt64) (h : b + 4 ≤ a ∨ a + 8 ≤ b) : baReadU32LE (baWriteU64LE t a v) b = baReadU32LE t b := r32_kept (kept_w64 _ _ _ _ _ h) (by simp)
theorem rd_w32 (t : ByteArray) (a b : Nat) (v : UInt32) (h : b + 4 ≤ a ∨ a + 4 ≤ b) : baReadU32LE (baWriteU32LE t a v) b = baReadU32LE t b := r32_kept (kept_w32 _ _ _ _ _ h) (by simp)
theorem rd_low (t : ByteArray) (a : Nat) (v : UInt64) (h : a + 8 ≤ t.size) : baReadU32LE (baWriteU64LE t a v) a = v.toUInt32 := by
  rw [← r64_low (by simpa using h), baReadU64LE_write_self _ _ _ h]
theorem rd_high (t : ByteArray) (a : Nat) (v : UInt64) (h : a + 8 ≤ t.size) : baReadU32LE (baWriteU64LE t a v) (a + 4) = (HShiftRight.hShiftRight v (32 : UInt64)).toUInt32 := by
  rw [← r64_high (by simpa using h), baReadU64LE_write_self _ _ _ h]
theorem two_low (a b : UInt32) : (a.toUInt64 ||| HShiftLeft.hShiftLeft b.toUInt64 (32 : UInt64)).toUInt32 = a := ext32 fun i hi => by
  rw [to32 _ _ hi, or64, to64, shl64 _ _ (by decide) _ (by omega), show (32 : UInt64).toNat = 32 from rfl]; simp [hi, show ¬ (32 ≤ i) by omega]
theorem two_high (a b : UInt32) : (HShiftRight.hShiftRight (a.toUInt64 ||| HShiftLeft.hShiftLeft b.toUInt64 (32 : UInt64)) (32 : UInt64)).toUInt32 = b := ext32 fun i hi => by
  rw [to32 _ _ hi, shr64 _ _ (by decide), or64, to64, shl64 _ _ (by decide) _ (by show 32 + i < 64; omega), to64, show (32 : UInt64).toNat = 32 from rfl]; simp [hi]

theorem recAt_nat {i : UInt32} (h : i.toNat < 2 ^ 26) : (recAt i).toNat = 64 + 32 * i.toNat := by
  show ((64 : UInt32) + HShiftLeft.hShiftLeft i (5 : UInt32)).toNat = _
  have e : (HShiftLeft.hShiftLeft i (5 : UInt32)).toNat = 32 * i.toNat := by
    rw [UInt32.toNat_shiftLeft, show (5 : UInt32).toNat % 32 = 5 from rfl, Nat.shiftLeft_eq]; omega
  rw [at_add (by rw [e]; show 64 + _ < _; omega), e]; rfl
theorem rec_add {i k : UInt32} (h : i.toNat < 2 ^ 26) (hk : k.toNat < 64) : (recAt i + k).toNat = 64 + 32 * i.toNat + k.toNat := by
  rw [at_add (by rw [recAt_nat h]; omega), recAt_nat h]
theorem base_nat {b : UInt32} (h : b < 11) : ((8 : UInt32) + (b <<< 2)).toNat = 8 + 4 * b.toNat := by
  have := lt11 h
  show ((8 : UInt32) + HShiftLeft.hShiftLeft b (2 : UInt32)).toNat = _
  rw [at_add (by rw [shl2_nat (lt_trans32 h (by decide))]; show 8 + _ < _; omega), shl2_nat (lt_trans32 h (by decide))]; rfl

/-! ## Room -/

theorem zero_read (n a : Nat) : baReadU32LE (zeroByteArray n) a = 0 := by
  unfold baReadU32LE; split
  · simp only [zeroByteArray_get!]; rfl
  · rfl
theorem get_append (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b).get! i = a.get! i := by
  have h' : i < a.data.size := h
  show (a ++ b).data[i]! = a.data[i]!
  rw [ByteArray.data_append, getElem!_pos _ i (by rw [Array.size_append]; omega), Array.getElem_append_left h', getElem!_pos _ i h']

theorem Runs.zero {T : ByteArray} (hs : T.size = 0) (a : Nat) : baReadU32LE T a = 0 := by unfold baReadU32LE; rw [ite_eq_right (by omega)]

theorem Runs.room {T : ByteArray} {live : UInt32} {lo hi : Nat} (h : Runs T live lo hi) (hhi : hi < 2 ^ 25) :
    ∃ T', (if (recAt (r32 T 4) + 32).toNat ≤ T.size then T else grow T) = T' ∧ Runs T' live lo hi ∧ 64 + 32 * seen T + 32 ≤ T'.size ∧ 2112 ≤ T'.size ∧ (∀ a, a + 4 ≤ 64 → baReadU32LE T' a = baReadU32LE T a) ∧
      ∀ j < seen T, slotAt T' j = slotAt T j ∧ runAt T' j = runAt T j := by
  have hc := h.count
  have e : (recAt (r32 T 4) + 32).toNat = 64 + 32 * seen T + 32 := rec_add (i := r32 T 4) (by show seen T < _; omega) (by decide)
  rw [e]
  by_cases hz : T.size = 0
  · have z := fun a => Runs.zero hz a
    have s0 : seen T = 0 := by show (baReadU32LE T 4).toNat = 0; rw [z]; rfl
    refine ⟨grow T, ite_eq_right (by omega), ?_⟩
    have eg : grow T = zeroByteArray 2112 := by unfold grow; rw [ite_eq_left (by simp [hz]), hz]
    rw [eg]
    have r0 : ∀ a, (baReadU32LE (zeroByteArray 2112) a).toNat = 0 := fun a => by rw [zero_read]; rfl
    refine ⟨⟨.inr (by simp [r0]), by simp [r0], by simp only [seen, r0]; omega, fun b hb hl => ?_, fun j hj => ?_, fun j hj => ?_, fun i j _ hj => ?_⟩, by rw [s0]; simp, by simp, fun a _ => by rw [zero_read, z], fun j hj => by omega⟩
    · exact absurd (h.open_ b hb hl) (by show ¬ _ < (baReadU32LE T 0).toNat; rw [z 0]; exact Nat.not_lt_zero _)
    all_goals exact absurd hj (by simp [seen, r0])
  · obtain ⟨s1, s2⟩ := h.size.resolve_left hz
    by_cases hr : 64 + 32 * seen T + 32 ≤ T.size
    · exact ⟨T, ite_eq_left hr, h, hr, s1, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    · refine ⟨grow T, ite_eq_right hr, ?_⟩
      have eg : grow T = T ++ zeroByteArray T.size := by unfold grow; rw [ite_eq_right (by simpa using hz)]
      have sz : (grow T).size = 2 * T.size := by rw [eg, ByteArray.size_append]; simp; omega
      have rd : ∀ a, a + 4 ≤ T.size → baReadU32LE (grow T) a = baReadU32LE T a := fun a ha =>
        Copied.r32 (fun j hj => by rw [eg]; exact get_append _ _ _ (by omega)) (by omega) ha
      have s2' : 64 + 32 * (baReadU32LE T 4).toNat ≤ T.size := s2
      have r0 := rd 0 (by omega)
      have r4 := rd 4 (by omega)
      have rs : ∀ j < seen T, slotAt (grow T) j = slotAt T j ∧ runAt (grow T) j = runAt T j := fun j hj => by
        unfold slotAt runAt; rw [rd _ (by omega), rd _ (by omega)]; exact ⟨rfl, rfl⟩
      refine ⟨⟨.inr (by unfold seen; rw [r4]; omega), by unfold runs seen; rw [r0, r4]; exact h.few, by unfold seen; rw [r4]; exact hc, fun b hb hl => ?_, ?_, ?_, ?_⟩, by omega, by omega, fun a ha => rd a (by omega), rs⟩
      · have := lt11 hb
        unfold runs; rw [r0, rd _ (by omega)]; exact h.open_ b hb hl
      · unfold seen runs; rw [r0, r4]; intro j hj; rw [(rs j hj).2]; exact h.run j hj
      · unfold seen; rw [r4]; intro j hj; rw [(rs j hj).1]; exact h.slot j hj
      · unfold seen; rw [r4]; intro i j hij hj; rw [(rs j hj).1, (rs i (Nat.lt_trans hij hj)).1]; exact h.once i j hij hj

/-! ## One access more -/

/-- What an access changes: a record more, for slot `pc`, in a run that is there. -/
structure OneMore (T T' : ByteArray) (pc base : UInt32) : Prop where
  size : T'.size = T.size
  seen : seen T' = seen T + 1
  runs : runs T ≤ runs T' ∧ runs T' ≤ runs T + 1
  slot : slotAt T' (Fwd.seen T) = pc.toNat
  run  : runAt T' (Fwd.seen T) < Fwd.runs T'
  old  : ∀ j < Fwd.seen T, slotAt T' j = slotAt T j ∧ runAt T' j = runAt T j
  own  : (baReadU32LE T' (8 + 4 * base.toNat)).toNat < Fwd.runs T'
  open_ : ∀ b < 11, b ≠ base → baReadU32LE T' (8 + 4 * b.toNat) = baReadU32LE T (8 + 4 * b.toNat)

theorem candidate_ok (t : ByteArray) (nc pc rid : UInt32) (hn : nc.toNat < 2 ^ 25) (hs : 64 + 32 * nc.toNat + 32 ≤ t.size) :
    let t' := addCandidate t nc pc rid
    t'.size = t.size ∧ seen t' = nc.toNat + 1 ∧ slotAt t' nc.toNat = pc.toNat ∧ runAt t' nc.toNat = rid.toNat ∧ ∀ b, b + 4 ≤ 4 ∨ (8 ≤ b ∧ b + 4 ≤ 64 + 32 * nc.toNat + 24) → baReadU32LE t' b = baReadU32LE t b := by
  have e : addCandidate t nc pc rid = baWriteU32LE (baWriteU64LE t (64 + 32 * nc.toNat + 24) (pc.toUInt64 ||| HShiftLeft.hShiftLeft rid.toUInt64 (32 : UInt64))) 4 (nc + 1) := by
    show baWriteU32LE (baWriteU64LE t (recAt nc + 24).toNat _) 4 _ = _
    rw [rec_add (by omega) (by decide)]; rfl
  dsimp only
  rw [e]
  refine ⟨by simp, ?_, ?_, ?_, fun b hb => ?_⟩
  · unfold seen; rw [baReadU32LE_write_self _ _ _ (by simp; omega)]; exact at_add (by show _ + 1 < _; omega)
  · unfold slotAt; rw [rd_w32 _ _ _ _ (by omega), rd_low _ _ _ (by omega), two_low]
  · unfold runAt; rw [rd_w32 _ _ _ _ (by omega), show 64 + 32 * nc.toNat + 28 = 64 + 32 * nc.toNat + 24 + 4 by omega, rd_high _ _ _ (by omega), two_high]
  · rw [rd_w32 _ _ _ _ (by omega), rd_w64 _ _ _ _ (by omega)]

theorem openRun_ok (t : ByteArray) (pc base lo hi : UInt32) (hn : seen t < 2 ^ 25) (hf : runs t ≤ seen t) (hs : 64 + 32 * seen t + 32 ≤ t.size) (hb : base < 11) :
    OneMore t (openRun t (r32 t 4) pc base lo hi) pc base := by
  have hb' := lt11 hb
  have hr := rec_add (i := r32 t 0) (k := 8) (by show runs t < _; omega) (by decide)
  have hr2 := rec_add (i := r32 t 0) (k := 16) (by show runs t < _; omega) (by decide)
  have hr0 := recAt_nat (i := r32 t 0) (by show runs t < _; omega)
  change _ = 64 + 32 * runs t + 8 at hr
  change _ = 64 + 32 * runs t + 16 at hr2
  change _ = 64 + 32 * runs t at hr0
  let rid := r32 t 0
  have e : openRun t (r32 t 4) pc base lo hi = addCandidate (baWriteU32LE (baWriteU32LE (baWriteU32LE (baWriteU64LE (baWriteU64LE t (64 + 32 * runs t) (pc.toUInt64 ||| (pc.toUInt64 <<< 32))) (64 + 32 * runs t + 8)
      (lo.toUInt64 ||| (hi.toUInt64 <<< 32))) (64 + 32 * runs t + 16) 1) (8 + 4 * base.toNat) rid) 0 (rid + 1)) (r32 t 4) pc rid := by
    show addCandidate (baWriteU32LE (baWriteU32LE (baWriteU32LE (baWriteU64LE (baWriteU64LE t (recAt (r32 t 0)).toNat _) (recAt (r32 t 0) + 8).toNat _) (recAt (r32 t 0) + 16).toNat _) ((8 : UInt32) + (base <<< 2)).toNat _) 0 _) _ _ _ = _
    rw [hr0, hr, hr2, base_nat hb]
  rw [e]
  generalize hG : baWriteU32LE (baWriteU32LE (baWriteU32LE (baWriteU64LE (baWriteU64LE t (64 + 32 * runs t) (pc.toUInt64 ||| (pc.toUInt64 <<< 32))) (64 + 32 * runs t + 8)
      (lo.toUInt64 ||| (hi.toUInt64 <<< 32))) (64 + 32 * runs t + 16) 1) (8 + 4 * base.toNat) rid) 0 (rid + 1) = G
  have gs : G.size = t.size := by rw [← hG]; simp
  have keep : ∀ b, 4 ≤ b → (b + 4 ≤ 8 + 4 * base.toNat ∨ 8 + 4 * base.toNat + 4 ≤ b) → (b + 4 ≤ 64 + 32 * runs t ∨ 64 + 32 * runs t + 20 ≤ b) → baReadU32LE G b = baReadU32LE t b := fun b h1 h2 h3 => by
    rw [← hG, rd_w32 _ _ _ _ (by omega), rd_w32 _ _ _ _ (by omega), rd_w32 _ _ _ _ (by omega), rd_w64 _ _ _ _ (by omega), rd_w64 _ _ _ _ (by omega)]
  have g0 : baReadU32LE G 0 = rid + 1 := by rw [← hG]; exact baReadU32LE_write_self _ _ _ (by simp; omega)
  have gb : baReadU32LE G (8 + 4 * base.toNat) = rid := by rw [← hG, rd_w32 _ _ _ _ (by omega)]; exact baReadU32LE_write_self _ _ _ (by simp; omega)
  have er : (rid + 1).toNat = runs t + 1 := at_add (by show runs t + 1 < _; omega)
  obtain ⟨a1, a2, a3, a4, a5⟩ := candidate_ok G (r32 t 4) pc rid hn (by rw [gs]; exact hs)
  have r' : runs (addCandidate G (r32 t 4) pc rid) = runs t + 1 := by unfold runs; rw [a5 0 (by omega), g0]; exact er
  refine ⟨a1.trans gs, a2, by rw [r']; omega, a3, by rw [r']; exact Nat.lt_of_le_of_lt (Nat.le_of_eq a4) (Nat.lt_succ_self _), fun j hj => ?_, ?_, fun b hb1 hne => ?_⟩
  · change _ < seen t at hj
    have e4 : (r32 t 4).toNat = seen t := rfl
    unfold slotAt runAt
    rw [a5 _ (by omega), a5 _ (by omega), keep _ (by omega) (by omega) (by omega), keep _ (by omega) (by omega) (by omega)]; exact ⟨rfl, rfl⟩
  · rw [a5 _ (by omega), gb, r']; exact Nat.lt_succ_self _
  · have := lt11 hb1; have := u32_ne hne
    rw [a5 _ (by omega), keep _ (by omega) (by omega) (by omega)]

theorem grown_ok (t : ByteArray) (pc base rid n : UInt32) (v : UInt64) (hn : seen t < 2 ^ 25) (hf : runs t ≤ seen t) (hs : 64 + 32 * seen t + 32 ≤ t.size) (hb : base < 11)
    (hr : baReadU32LE t (8 + 4 * base.toNat) = rid) (hrid : rid.toNat < runs t) :
    OneMore t (addCandidate (w32 (w64 (w32 t (recAt rid + 4) pc) (recAt rid + 8) v) (recAt rid + 16) n) (r32 t 4) pc rid) pc base := by
  have hb' := lt11 hb
  have r4 := rec_add (i := rid) (k := 4) (by omega) (by decide)
  have r8 := rec_add (i := rid) (k := 8) (by omega) (by decide)
  have r16 := rec_add (i := rid) (k := 16) (by omega) (by decide)
  change _ = 64 + 32 * rid.toNat + 4 at r4
  change _ = 64 + 32 * rid.toNat + 8 at r8
  change _ = 64 + 32 * rid.toNat + 16 at r16
  unfold w32 w64
  rw [r4, r8, r16]
  generalize hG : baWriteU32LE (baWriteU64LE (baWriteU32LE t (64 + 32 * rid.toNat + 4) pc) (64 + 32 * rid.toNat + 8) v) (64 + 32 * rid.toNat + 16) n = G
  have gs : G.size = t.size := by rw [← hG]; simp
  have keep : ∀ b, (b + 4 ≤ 64 + 32 * rid.toNat ∨ 64 + 32 * rid.toNat + 20 ≤ b) → baReadU32LE G b = baReadU32LE t b := fun b h3 => by
    rw [← hG, rd_w32 _ _ _ _ (by omega), rd_w64 _ _ _ _ (by omega), rd_w32 _ _ _ _ (by omega)]
  obtain ⟨a1, a2, a3, a4, a5⟩ := candidate_ok G (r32 t 4) pc rid hn (by rw [gs]; exact hs)
  have r' : runs (addCandidate G (r32 t 4) pc rid) = runs t := by unfold runs; rw [a5 0 (by omega), keep 0 (by omega)]
  refine ⟨a1.trans gs, a2, by rw [r']; omega, a3, by rw [r']; exact Nat.lt_of_le_of_lt (Nat.le_of_eq a4) hrid, fun j hj => ?_, ?_, fun b hb1 hne => ?_⟩
  · change _ < seen t at hj
    have e4 : (r32 t 4).toNat = seen t := rfl
    unfold slotAt runAt
    rw [a5 _ (by omega), a5 _ (by omega), keep _ (by omega), keep _ (by omega)]; exact ⟨rfl, rfl⟩
  · rw [a5 _ (by omega), keep _ (by omega), hr, r']; exact hrid
  · have := lt11 hb1
    rw [a5 _ (by omega), keep _ (by omega)]

theorem one_if {t A B : ByteArray} {pc base : UInt32} {P : Prop} [Decidable P] (ha : OneMore t A pc base) (hb : OneMore t B pc base) : OneMore t (if P then A else B) pc base := by
  split <;> assumption

theorem access_ok (T : ByteArray) (live pc base lo bytes : UInt32) {isOpen : Bool} {a z : Nat} (h : Runs T live a z) (hz : z < 2 ^ 24) (hb : base < 11) (ho : isOpen = true → live &&& bitR base ≠ 0) (hpc : z ≤ pc.toNat)
    {live' : UInt32} (hl : ∀ b < 11, live' &&& bitR b ≠ 0 → live &&& bitR b ≠ 0 ∨ b = base) :
    let T' := access T isOpen pc base lo bytes
    Runs T' live' a (pc.toNat + 1) ∧ seen T' = seen T + 1 ∧ slotAt T' (seen T) = pc.toNat ∧ ∀ j < seen T, slotAt T' j = slotAt T j := by
  have hc := h.count
  have hb' := lt11 hb
  obtain ⟨T1, e1, h1, room, big, hd, old⟩ := h.room (by omega)
  have s1 : seen T1 = seen T := congrArg UInt32.toNat (hd 4 (by omega))
  have rr : r32 T 4 = r32 T1 4 := (hd 4 (by omega)).symm
  have key : ∃ T', access T isOpen pc base lo bytes = T' ∧ OneMore T1 T' pc base := by
    refine ⟨_, rfl, ?_⟩
    have opened := fun hi => openRun_ok T1 pc base lo hi (by omega) h1.few (by omega) hb
    unfold access; dsimp only
    rw [e1, rr]
    split
    · rename_i hop
      have hrid := h1.open_ base hb (ho hop)
      rw [show r32 T1 (8 + (base <<< 2)) = baReadU32LE T1 (8 + 4 * base.toNat) by unfold r32; rw [base_nat hb]]
      generalize hG : baReadU32LE T1 (8 + 4 * base.toNat) = rid at hrid ⊢
      exact one_if (grown_ok T1 pc base rid (r32 T1 (recAt rid + 16) + 1) _ (by omega) h1.few (by omega) hb hG hrid) (opened _)
    · exact opened _
  obtain ⟨T', e2, o⟩ := key
  dsimp only
  rw [e2]
  have f := h1.few
  refine ⟨⟨.inr ⟨by rw [o.size]; exact big, by rw [o.size, o.seen]; omega⟩, by rw [o.seen]; have := o.runs; omega, by rw [o.seen]; omega, fun b hb1 hl1 => ?_, fun j hj => ?_, fun j hj => ?_, fun i j hij hj => ?_⟩,
    by rw [o.seen, s1], by rw [← s1]; exact o.slot, fun j hj => by rw [(o.old j (by omega)).1, (old j hj).1]⟩
  · by_cases hbe : b = base
    · rw [hbe]; exact o.own
    · rw [o.open_ b hb1 hbe]
      exact Nat.lt_of_lt_of_le (h1.open_ b hb1 ((hl b hb1 hl1).resolve_right hbe)) o.runs.1
  · rw [o.seen] at hj
    by_cases hj1 : j < seen T1
    · rw [(o.old j hj1).2]; exact Nat.lt_of_lt_of_le (h1.run j hj1) o.runs.1
    · rw [show j = seen T1 by omega]; exact o.run
  · rw [o.seen] at hj
    by_cases hj1 : j < seen T1
    · rw [(o.old j hj1).1]; have := h1.slot j hj1; omega
    · rw [show j = seen T1 by omega, o.slot]; omega
  · rw [o.seen] at hj
    by_cases hj1 : j < seen T1
    · rw [(o.old j hj1).1, (o.old i (by omega)).1]; exact h1.once i j hij hj1
    · have hi1 : i < seen T1 := by omega
      rw [show j = seen T1 by omega, o.slot, (o.old i hi1).1]; have := h1.slot i hi1; omega

/-! ## The end of a block -/

/-- `assign` writes 0 or 1 to every run, and nothing to the recorded accesses. -/
theorem assign_ok (nr : UInt32) (hn : nr.toNat < 2 ^ 25) : ∀ (m : Nat) (i r0 r1 : UInt32) (t : ByteArray), nr.toNat - i.toNat = m → (∀ j < i.toNat, baReadU32LE t (64 + 32 * j + 20) < 2) →
    (∀ j < max nr.toNat i.toNat, baReadU32LE (assign nr i r0 r1 t) (64 + 32 * j + 20) < 2) ∧ ∀ b, (b < 64 ∨ 24 ≤ b % 32) → b % 4 = 0 → baReadU32LE (assign nr i r0 r1 t) b = baReadU32LE t b := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i r0 r1 t hm hd
    rw [assign]
    by_cases hi : i < nr
    · rw [ite_eq_left hi]
      have hi' := UInt32.lt_iff_toNat_lt.mp hi
      have hs : (i + 1).toNat = i.toNat + 1 := at_add (by show _ + 1 < _; omega)
      have ha : (recAt i + 20).toNat = 64 + 32 * i.toNat + 20 := rec_add (k := 20) (by omega) (by decide)
      have go : ∀ (r0 r1 v : UInt32), v < 2 → (∀ j < max nr.toNat i.toNat, baReadU32LE (assign nr (i + 1) r0 r1 (w32 t (recAt i + 20) v)) (64 + 32 * j + 20) < 2) ∧
          ∀ b, (b < 64 ∨ 24 ≤ b % 32) → b % 4 = 0 → baReadU32LE (assign nr (i + 1) r0 r1 (w32 t (recAt i + 20) v)) b = baReadU32LE t b := fun r0 r1 v hv => by
        have ew : w32 t (recAt i + 20) v = baWriteU32LE t (64 + 32 * i.toNat + 20) v := by unfold w32; rw [ha]
        rw [ew]
        obtain ⟨g1, g2⟩ := ih (nr.toNat - (i + 1).toNat) (by omega) (i + 1) r0 r1 (baWriteU32LE t (64 + 32 * i.toNat + 20) v) rfl (fun j hj => by
          by_cases hji : j = i.toNat
          · subst hji
            by_cases hb : 64 + 32 * i.toNat + 20 + 4 ≤ t.size
            · rw [baReadU32LE_write_self _ _ _ hb]; exact hv
            · unfold baReadU32LE; rw [ite_eq_right (by simpa using hb)]; decide
          · rw [rd_w32 _ _ _ _ (by omega)]; exact hd j (by omega))
        exact ⟨fun j hj => g1 j (by omega), fun b hb h4 => by rw [g2 b hb h4, rd_w32 _ _ _ _ (by omega)]⟩
      dsimp only
      split
      · exact go _ _ _ (by decide)
      · exact go _ _ _ (by decide)
    · rw [ite_eq_right hi]
      have hi' : ¬ i.toNat < nr.toNat := fun h => hi (UInt32.lt_iff_toNat_lt.mpr h)
      exact ⟨fun j hj => hd j (by omega), fun _ _ _ => rfl⟩

/-- The two words of slot `q`. -/
def rawAt (s : ByteArray) (q : Nat) : UInt64 × UInt64 := (baReadU64LE s (16 * q), baReadU64LE s (16 * q + 8))

theorem w64_slot (s : ByteArray) {pc : UInt32} (h : pc.toNat < 2 ^ 27) (hs : 16 * pc.toNat + 16 ≤ s.size) (v : UInt64) :
    (w64 s (pc <<< 4) v).size = s.size ∧ rawAt (w64 s (pc <<< 4) v) pc.toNat = (v, (rawAt s pc.toNat).2) ∧ ∀ q, q ≠ pc.toNat → rawAt (w64 s (pc <<< 4) v) q = rawAt s q := by
  have e : w64 s (pc <<< 4) v = baWriteU64LE s (16 * pc.toNat) v := by
    show baWriteU64LE s (HShiftLeft.hShiftLeft pc (4 : UInt32)).toNat v = _; rw [SlabCursor.u32_shl4_toNat h]
  rw [e]
  refine ⟨by simp, ?_, fun q hq => ?_⟩
  · unfold rawAt; rw [baReadU64LE_write_self _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]
  · unfold rawAt; rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]

/-- An access through a window made of `lo`, with window `ws` and distance `delta`. -/
def lowered (lo : UInt64) (ws delta : UInt32) : UInt64 :=
  (lo &&& 0x0000FFFFFFFF0000) ||| (tagOf lo + 18).toUInt64 ||| ((ws ||| (opOf lo <<< 1)) <<< 8).toUInt64 ||| (delta.toUInt64 <<< 48)

/-- `windows` lowers the recorded slots and leaves the others. -/
theorem windows_ok (t : ByteArray) (nc : UInt32) (hn : nc.toNat < 2 ^ 25) (ht : 64 + 32 * nc.toNat ≤ t.size) {z : Nat} (hz : z ≤ 2 ^ 24)
    (hslot : ∀ j < nc.toNat, slotAt t j < z) (hrun : ∀ j < nc.toNat, runAt t j < 2 ^ 25 ∧ baReadU32LE t (64 + 32 * runAt t j + 20) < 2)
    (honce : ∀ i j, i < j → j < nc.toNat → slotAt t i < slotAt t j) : ∀ (m : Nat) (i : UInt32) (s : ByteArray), nc.toNat - i.toNat = m → 16 * z ≤ s.size →
    let s' := windows t nc i s
    s'.size = s.size ∧ (∀ q, (∀ j, i.toNat ≤ j → j < nc.toNat → slotAt t j ≠ q) → rawAt s' q = rawAt s q) ∧
    ∀ j, i.toNat ≤ j → j < nc.toNat → ∃ ws delta : UInt32, ws < 2 ∧ delta.toNat < 2 ^ 16 ∧ rawAt s' (slotAt t j) = (lowered (rawAt s (slotAt t j)).1 ws delta, (rawAt s (slotAt t j)).2) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i s hm hs
    rw [windows]
    by_cases hi : i < nc
    · rw [ite_eq_left hi]
      have hi' := UInt32.lt_iff_toNat_lt.mp hi
      have e1 : (i + 1).toNat = i.toNat + 1 := at_add (by show _ + 1 < _; omega)
      have ha : (recAt i + 24).toNat = 64 + 32 * i.toNat + 24 := rec_add (k := 24) (by omega) (by decide)
      have c1 : (r64 t (recAt i + 24)).toUInt32 = baReadU32LE t (64 + 32 * i.toNat + 24) := by unfold r64; rw [ha, r64_low (by omega)]
      have c2 : (r64 t (recAt i + 24) >>> 32).toUInt32 = baReadU32LE t (64 + 32 * i.toNat + 28) := by unfold r64; rw [ha]; exact r64_high (by omega)
      dsimp only
      rw [c1, c2]
      have hp := hslot i.toNat hi'
      obtain ⟨hr1, hr2⟩ := hrun i.toNat hi'
      have hw : r32 t (recAt (baReadU32LE t (64 + 32 * i.toNat + 28)) + 20) < 2 := by
        unfold r32; rw [rec_add (k := 20) (by show runAt t i.toNat < _; omega) (by decide)]; exact hr2
      generalize hP : baReadU32LE t (64 + 32 * i.toNat + 24) = pc at *
      have hpc : slotAt t i.toNat = pc.toNat := congrArg UInt32.toNat hP
      generalize r32 t (recAt (baReadU32LE t (64 + 32 * i.toNat + 28)) + 20) = ws at hw ⊢
      generalize r32 t (recAt (baReadU32LE t (64 + 32 * i.toNat + 28)) + 8) = dl
      have lo : r64 s (pc <<< 4) = (rawAt s pc.toNat).1 := by
        show baReadU64LE s (HShiftLeft.hShiftLeft pc (4 : UInt32)).toNat = _; rw [SlabCursor.u32_shl4_toNat (by omega)]; rfl
      rw [lo]
      obtain ⟨s1, s2, s3⟩ := w64_slot s (pc := pc) (by omega) (by omega) (lowered (rawAt s pc.toNat).1 ws ((offOf (rawAt s pc.toNat).1 - dl) &&& 0xFFFF))
      obtain ⟨g1, g2, g3⟩ := ih (nc.toNat - (i + 1).toNat) (by omega) (i + 1) (w64 s (pc <<< 4) (lowered (rawAt s pc.toNat).1 ws ((offOf (rawAt s pc.toNat).1 - dl) &&& 0xFFFF))) rfl (by rw [s1]; exact hs)
      refine ⟨g1.trans s1, fun q hq => ?_, fun j hj hjn => ?_⟩
      · have hne : q ≠ pc.toNat := fun e => hq i.toNat (Nat.le_refl _) hi' (hpc.trans e.symm)
        exact (g2 q fun j hj => hq j (by omega)).trans (s3 q hne)
      · by_cases hji : j = i.toNat
        · subst hji
          have := g2 pc.toNat (fun j hj hjn e => by have := honce i.toNat j (by omega) hjn; omega)
          rw [hpc]
          refine ⟨ws, _, hw, ?_, this.trans s2⟩
          rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        · obtain ⟨ws', d', h1, h2, h3⟩ := g3 j (by omega) hjn
          have hne : slotAt t j ≠ pc.toNat := by have := honce i.toNat j (by omega) hjn; omega
          rw [s3 _ hne] at h3
          exact ⟨ws', d', h1, h2, h3⟩
    · rw [ite_eq_right hi]
      have hi' : ¬ i.toNat < nc.toNat := fun h => hi (UInt32.lt_iff_toNat_lt.mpr h)
      exact ⟨rfl, fun _ _ => rfl, fun j hj hjn => by omega⟩

/-- The table is taken back. -/
theorem Runs.reset {T : ByteArray} (hs : T.size = 0 ∨ 2112 ≤ T.size) (lo : Nat) : Runs (w64 T 0 0) 0 lo lo := by
  have z : ∀ a, a = 0 ∨ a = 4 → baReadU32LE (w64 T 0 0) a = 0 := fun a ha => by
    rcases hs with h | h
    · exact Runs.zero (by show (baWriteU64LE T 0 0).size = 0; simpa using h) a
    · rcases ha with rfl | rfl
      · exact rd_low T 0 0 (by omega)
      · exact rd_high T 0 0 (by omega)
  have r0 : runs (w64 T 0 0) = 0 := by unfold runs; rw [z 0 (.inl rfl)]; rfl
  have s0 : seen (w64 T 0 0) = 0 := by unfold seen; rw [z 4 (.inr rfl)]; rfl
  have sz : (w64 T 0 0).size = T.size := by show (baWriteU64LE T 0 0).size = _; simp
  refine ⟨by rw [sz, s0]; omega, by rw [r0, s0]; exact Nat.le_refl _, by rw [s0]; omega, fun b _ h => absurd (by simp) h, fun j hj => ?_, fun j hj => ?_, fun i j _ hj => ?_⟩ <;> (rw [s0] at hj; exact absurd hj (Nat.not_lt_zero _))
theorem Runs.empty {T : ByteArray} {live : UInt32} {lo hi : Nat} (h : Runs T live lo hi) (h0 : seen T = 0) (n : Nat) : Runs T 0 n n := by
  have r0 : runs T = 0 := Nat.le_zero.mp (h0 ▸ h.few)
  refine ⟨h.size, h.few, by omega, fun b _ h => absurd (by simp) h, fun j hj => ?_, fun j hj => ?_, fun i j _ hj => ?_⟩ <;> (rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _))
/-- Fewer runs open, and a slot more walked. -/
theorem Runs.on {T : ByteArray} {live live' : UInt32} {lo hi hi' : Nat} (h : Runs T live lo hi) (hl : ∀ b < 11, live' &&& bitR b ≠ 0 → live &&& bitR b ≠ 0) (hh : hi ≤ hi') : Runs T live' lo hi' :=
  ⟨h.size, h.few, Nat.le_trans h.count hh, fun b h1 h2 => h.open_ b h1 (hl b h1 h2), h.run, fun j hj => ⟨(h.slot j hj).1, Nat.lt_of_lt_of_le (h.slot j hj).2 hh⟩, h.once⟩

end Trjitt.Ir.FlatOptimizer.Fwd
