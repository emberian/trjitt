import Trjitt.Ir.QuickFrontRuns
import Trjitt.Ir.QuickFrontCells

/-! # `gather`, `assign` and `rewrite` finish a group -/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-- The notebook `t` holds the runs `g`. -/
structure Tab (t : ByteArray) (g : Runs) : Prop where
  used : cell t 22 = (32 * g.runs.size).toUInt32
  opn  : ∀ r : UInt8, r ≤ 10 → g.isOpen r = true → cell t (10 + r.toNat) = (96 + 32 * g.opn r.toNat).toUInt32
  run  : ∀ i, i < g.runs.size → cell t (24 + 8 * i) = g.runs[i]!.lo ∧ cell t (25 + 8 * i) = g.runs[i]!.hi ∧ cell t (26 + 8 * i) = g.runs[i]!.last.toUInt32 ∧
    cell t (27 + 8 * i) = g.runs[i]!.count.toUInt32 ∧ cell t (28 + 8 * i) = g.runs[i]!.first.toUInt32
  cand : ∀ i, i < g.cands.size → cell t (30 + 8 * i) = g.cands[i]!.1.toUInt32 ∧ cell t (31 + 8 * i) = (96 + 32 * g.cands[i]!.2).toUInt32
  size : 2144 ≤ t.size
  room : 96 + 32 * g.cands.size ≤ t.size

/-- What `gather` does with an access at `pc`: the new notebook, and whether a run was open for it. -/
def note (t : ByteArray) (cp live pc : UInt32) (base : UInt8) (lo hi : UInt32) : ByteArray × Bool :=
  let t := if (cp + 8).toNat ≤ t.size then t else grow t
  let r := r32 t (40 + (base.toUInt32 ◁ 2))
  let e := if (live ▷ base.toUInt32) &&& 1 != 0 then r64 t r else 0xFFFFFFFF
  let lo0 := e.toUInt32
  let hi0 := (e ▷ 32).toUInt32
  let lo1 := if lo < lo0 then lo else lo0
  let hi1 := if hi > hi0 then hi else hi0
  if lo0 != 0xFFFFFFFF && hi1 - lo1 ≤ 256 then
    let seen := r64 t (r + 8)
    let t := if lo1 == lo0 && hi1 == hi0 then t else w64 t r (pair lo1 hi1)
    (w64 (w64 t (r + 8) (((seen ▷ 32) + 1) ◁ 32 ||| pc.toUInt64)) cp (pair pc r), true)
  else
    let used := r32 t 88
    let r := 96 + used
    let t := w64 t r (pair lo hi)
    let t := w64 t (r + 8) (pair pc 1)
    let t := w32 t (r + 16) pc
    let t := w32 t (40 + (base.toUInt32 ◁ 2)) r
    let t := w32 t 88 (used + 32)
    (w64 t cp (pair pc r), false)

theorem slotByte_eq (slots : ByteArray) (pc k : UInt32) {n : UInt32} (h : pc < n) (hn : n.toNat < 2 ^ 27) (hs : 16 * n.toNat ≤ slots.size) (hk : k.toNat < 16) :
    slotByte slots pc k h hn hs hk = slots.get! (16 * pc.toNat + k.toNat) := by
  unfold slotByte
  rw [uget_eq_get!, (slot_at (k := k) h hn hs (by omega)).1]

theorem rd2_toNat (b : ByteArray) (i : USize) (h : i.toNat + 2 ≤ b.size) (small : i.toNat < 2 ^ 31) : (rd2 b i h).toNat = (b.get! i.toNat).toNat + 256 * (b.get! (i.toNat + 1)).toNat := by
  unfold rd2
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  have e1 : (i + 1 : USize).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, show (1 : USize).toNat = 1 from lit 1 (by decide)]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  rw [uget_eq_get!, uget_eq_get!, e1]
  have h0 := (b.get! i.toNat).toNat_lt
  have h1 := (b.get! (i.toNat + 1)).toNat_lt
  show ((b.get! i.toNat).toUInt16 ||| (b.get! (i.toNat + 1)).toUInt16 <<< 8).toNat = _
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, show (8 : UInt16).toNat % 16 = 8 from rfl]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shl _ _ 8 (by omega)]
  omega

theorem and_all (x : UInt32) : x &&& 0xFFFFFFFF = x := by
  apply u32_ext; intro i hi
  have : ∀ i : Fin 32, (0xFFFFFFFF : UInt32).toBitVec.getLsbD i.val = true := by decide
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, this ⟨i, hi⟩, Bool.and_true]

theorem note_body (F : UInt32 → UInt32 → ByteArray → ByteArray) (t : ByteArray) (cp live pc : UInt32) (base : UInt8) (lo hi gone : UInt32) :
    (let t := if (cp + 8).toNat ≤ t.size then t else grow t
     let r := r32 t (40 + (base.toUInt32 ◁ 2))
     let e := if (live ▷ base.toUInt32) &&& 1 != 0 then r64 t r else 0xFFFFFFFF
     let lo0 := e.toUInt32
     let hi0 := (e ▷ 32).toUInt32
     let lo1 := if lo < lo0 then lo else lo0
     let hi1 := if hi > hi0 then hi else hi0
     if lo0 != 0xFFFFFFFF && hi1 - lo1 ≤ 256 then
       let seen := r64 t (r + 8)
       let t := if lo1 == lo0 && hi1 == hi0 then t else w64 t r (pair lo1 hi1)
       F (live &&& ~~~gone) (cp + 32) (w64 (w64 t (r + 8) (((seen ▷ 32) + 1) ◁ 32 ||| pc.toUInt64)) cp (pair pc r))
     else
       let used := r32 t 88
       let r := 96 + used
       let t := w64 t r (pair lo hi)
       let t := w64 t (r + 8) (pair pc 1)
       let t := w32 t (r + 16) pc
       let t := w32 t (40 + (base.toUInt32 ◁ 2)) r
       let t := w32 t 88 (used + 32)
       F ((live ||| ((1 : UInt32) ◁ base.toUInt32)) &&& ~~~gone) (cp + 32) (w64 t cp (pair pc r))) =
    (F ((if (note t cp live pc base lo hi).2 then live else live ||| ((1 : UInt32) ◁ base.toUInt32)) &&& ~~~gone) (cp + 32) (note t cp live pc base lo hi).1) := by
  show _ = (fun r : ByteArray × Bool => F ((if r.2 then live else live ||| ((1 : UInt32) ◁ base.toUInt32)) &&& ~~~gone) (cp + 32) r.1) (note t cp live pc base lo hi)
  unfold note
  extract_lets t1 r e lo0 hi0 lo1 hi1
  by_cases C : (lo0 != 0xFFFFFFFF && decide (hi1 - lo1 ≤ 256)) = true
  · rw [ite_eq_left C, ite_eq_left C]; simp only [↓reduceIte]
  · rw [ite_eq_right C, ite_eq_right C]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- One slot of `gather`. -/
theorem gather_step (slots : ByteArray) (win10 : Bool) (stop : UInt32) (hn : stop.toNat < 2 ^ 27) (hs : 16 * stop.toNat ≤ slots.size) (pc live cp : UInt32)
    (t : ByteArray) (h : pc < stop) :
    gather slots win10 stop hn hs pc live cp t =
      match (evOf win10 (loW slots pc.toNat)).1 with
      | some (b, x, y) =>
        gather slots win10 stop hn hs (pc + 1) ((if (note t cp live pc b x y).2 then live else live ||| ((1 : UInt32) ◁ b.toUInt32)) &&&
          (evOf win10 (loW slots pc.toNat)).2) (cp + 32) (note t cp live pc b x y).1
      | none => gather slots win10 stop hn hs (pc + 1) (live &&& (evOf win10 (loW slots pc.toNat)).2) cp t := by
  have hlt := UInt32.lt_iff_toNat_lt.mp h
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := loW_bytes slots pc.toNat (by omega)
  have eh : ∀ h', rd2 slots ((pc ◁ 4) + 4).toUSize h' = IrOpView.half2 (loW slots pc.toNat) := fun h' => by
    apply UInt16.toNat_inj.mp
    have e4 := (slot_at (k := 4) h hn hs (by decide)).1
    rw [rd2_toNat _ _ _ (by rw [e4]; show _ + 4 < _; omega), e4, ← e5]; rfl
  have b0 : slotByte slots pc 0 h hn hs (by decide) = _ := (slotByte_eq slots pc 0 h hn hs (by decide)).trans e0
  have b1 : slotByte slots pc 1 h hn hs (by decide) = _ := (slotByte_eq slots pc 1 h hn hs (by decide)).trans e1
  have b2 : slotByte slots pc 2 h hn hs (by decide) = _ := (slotByte_eq slots pc 2 h hn hs (by decide)).trans e2
  have b3 : slotByte slots pc 3 h hn hs (by decide) = _ := (slotByte_eq slots pc 3 h hn hs (by decide)).trans e3
  have b4 : slotByte slots pc 4 h hn hs (by decide) = _ := (slotByte_eq slots pc 4 h hn hs (by decide)).trans e4
  rw [gather, dite_eq_left h]
  rw [b0, b1, b2, b3, b4, eh]
  generalize loW slots pc.toNat = lo
  unfold evOf
  have gk : ∀ l : UInt32, l &&& ~~~(if (IrOpView.byte0 lo == 7) = true then (1 : UInt32) ◁ (IrOpView.byte2 lo).toUInt32 else 0) =
      l &&& (if (IrOpView.byte0 lo == 7) = true then ~~~((1 : UInt32) ◁ (IrOpView.byte2 lo).toUInt32) else 0xFFFFFFFF) := by
    intro l; split <;> rfl
  by_cases c : (IrOpView.byte0 lo - 7 < 3)
  · by_cases c1 : (decide ((if (IrOpView.byte0 lo == 7) = true then IrOpView.byte3 lo else IrOpView.byte2 lo) < 10) || win10) = true
    · refine Eq.trans (ite_eq_left c) (Eq.trans (ite_eq_left c1) ?_)
      refine Eq.trans (note_body (fun l cp t => gather slots win10 stop hn hs (pc + 1) l cp t) t cp live pc _ _ _ _) ?_
      dsimp only
      rw [ite_eq_left c]
      dsimp only
      rw [ite_eq_left c1]
      dsimp only
      rw [gk]
    · refine Eq.trans (ite_eq_left c) (Eq.trans (ite_eq_right c1) ?_)
      dsimp only
      rw [ite_eq_left c]
      dsimp only
      rw [ite_eq_right c1]
      dsimp only
      rw [gk]
  · refine Eq.trans (ite_eq_right c) ?_
    dsimp only
    rw [ite_eq_right c]
    dsimp only
    split
    · rfl
    · split
      · rw [UInt32.and_zero]
      · split
        · rfl
        · split
          · rfl
          · rw [and_all]

/-! ### A step of the notebook -/

theorem grow_size (t : ByteArray) (h : 2144 ≤ t.size) : (grow t).size = 2 * t.size := by
  unfold grow
  rw [ite_eq_right (by rw [show (t.size == 0) = false from beq_eq_false_iff_ne.mpr (by omega)]; exact Bool.false_ne_true), ByteArray.size_append, zeroByteArray_size]; omega

theorem cell_grow (t : ByteArray) (h : 2144 ≤ t.size) (k : Nat) (hk : 4 * k + 4 ≤ t.size) : cell (grow t) k = cell t k := by
  unfold grow
  rw [ite_eq_right (by rw [show (t.size == 0) = false from beq_eq_false_iff_ne.mpr (by omega)]; exact Bool.false_ne_true)]; exact cell_append_zero t _ k hk

theorem Tab.grow {t : ByteArray} {g : Runs} (h : Tab t g) (le : g.runs.size ≤ g.cands.size) :
    Tab (QuickFront.grow t) g := by
  have hs := h.size
  have hr := h.room
  have c := cell_grow t hs
  refine ⟨by rw [c _ (by omega)]; exact h.used, fun r h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_, by rw [grow_size t hs]; omega, by rw [grow_size t hs]; omega⟩
  · have : r.toNat ≤ 10 := h1
    rw [c _ (by omega)]; exact h.opn r h1 h2
  · rw [c _ (by omega), c _ (by omega), c _ (by omega), c _ (by omega), c _ (by omega)]; exact h.run i hi
  · rw [c _ (by omega), c _ (by omega)]; exact h.cand i hi

theorem r32_cell {t : ByteArray} {p : UInt32} {k : Nat} (h : p.toNat = 4 * k) : r32 t p = cell t k := by unfold r32 cell; rw [h]
theorem w32_cell {t : ByteArray} {p v : UInt32} {j : Nat} (h : p.toNat = 4 * j) (hs : 4 * j + 4 ≤ t.size) (k : Nat) :
    cell (w32 t p v) k = if k = j then v else cell t k := by unfold w32; rw [h]; exact cell_w32 t j k v hs
theorem w64_cell {t : ByteArray} {p a b : UInt32} {j : Nat} (h : p.toNat = 4 * j) (hs : 4 * j + 8 ≤ t.size) (k : Nat) :
    cell (w64 t p (pair a b)) k = if k = j then a else if k = j + 1 then b else cell t k := by
  unfold w64; rw [h, cell_w64 t j k _ hs, pair_lo, pair_hi]
theorem r64_cell {t : ByteArray} {p : UInt32} {k : Nat} (h : p.toNat = 4 * k) (hs : 4 * k + 8 ≤ t.size) : r64 t p = pair (cell t k) (cell t (k + 1)) := by
  unfold r64; rw [h]; exact read64_cells t k hs
theorem w32_size (t : ByteArray) (p v : UInt32) : (w32 t p v).size = t.size := baWriteU32LE_size _ _ _
theorem w64_size (t : ByteArray) (p : UInt32) (v : UInt64) : (w64 t p v).size = t.size := baWriteU64LE_size _ _ _

theorem seen_pair (l c pc : UInt32) (h : c.toNat + 1 < 2 ^ 32) : ((pair l c ▷ 32) + 1) ◁ 32 ||| pc.toUInt64 = pair pc (c + 1) := by
  have e : (pair l c ▷ 32) = c.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have a := congrArg UInt32.toNat (pair_hi l c)
    rw [UInt64.toNat_toUInt32, shr_toNat _ 32 (by decide)] at a
    rw [shr_toNat _ 32 (by decide), UInt32.toNat_toUInt64, ← a]
    have := (pair l c).toNat_lt
    show _ / 2 ^ 32 = _ / 2 ^ 32 % 2 ^ 32
    omega
  have e1 : c.toUInt64 + 1 = (c + 1).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, u32_add_toNat h]
    exact Nat.mod_eq_of_lt (by show c.toNat + 1 < _; omega)
  rw [e, e1, UInt64.or_comm]; rfl

theorem base_addr {b : UInt8} (h : b ≤ 10) : ((40 : UInt32) + (b.toUInt32 ◁ 2)).toNat = 4 * (10 + b.toNat) := by
  have h : b.toNat ≤ 10 := h
  have e : (b.toUInt32 ◁ 2).toNat = 4 * b.toNat := by
    show (b.toUInt32 <<< 2).toNat = _
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (2 : UInt32).toNat % 32 = 2 from rfl, Nat.shiftLeft_eq]; omega
  rw [u32_add_toNat (by rw [e]; show 40 + _ < _; omega), e]; show 40 + _ = _; omega

theorem note_new {t : ByteArray} {g : Runs} {b0 q : Nat} {pc cp : UInt32} {b : UInt8} {x y : UInt32} (T : Tab t g) (ok : RunsOk b0 q g) (hq : q < 2 ^ 25)
    (p : q.toUInt32 = pc) (cpn : cp.toNat = 4 * (30 + 8 * g.cands.size)) (hb : b ≤ 10) (room : 128 + 32 * g.cands.size ≤ t.size) :
    let r := 96 + r32 t 88
    let t' := w64 (w32 (w32 (w32 (w64 (w64 t r (pair x y)) (r + 8) (pair pc 1)) (r + 16) pc) (40 + (b.toUInt32 ◁ 2)) r) 88 (r32 t 88 + 32)) cp (pair pc r)
    Tab t' { g with runs := g.runs.push ⟨q, q, x, y, 1⟩, cands := g.cands.push (q, g.runs.size), opn := fun k => if k = b.toNat then g.runs.size else g.opn k } ∧
      (∀ k, k < 10 → cell t' k = cell t k) ∧ cell t' (10 + b.toNat) = (96 + 32 * g.runs.size).toUInt32 := by
  have few := ok.few
  have le := ok.le
  have hb' : b.toNat ≤ 10 := hb
  have hs := T.size
  have ba := base_addr hb
  have un : (r32 t 88).toNat = 32 * g.runs.size := by rw [r32_cell (k := 22) rfl, T.used, toU32 (by omega)]
  have rn : (96 + r32 t 88).toNat = 4 * (24 + 8 * g.runs.size) := by rw [u32_add_toNat (by rw [un]; show 96 + _ < _; omega), un]; show 96 + _ = _; omega
  have rv : 96 + r32 t 88 = (96 + 32 * g.runs.size).toUInt32 := u32_of (by rw [rn]; omega)
  have uv : r32 t 88 + 32 = (32 * (g.runs.size + 1)).toUInt32 := u32_of (by rw [u32_add_toNat (by rw [un]; show _ + 32 < _; omega), un]; show _ + 32 = _; omega)
  dsimp only
  generalize 96 + r32 t 88 = r at rn rv ⊢
  have r8 : (r + 8).toNat = 4 * (26 + 8 * g.runs.size) := by rw [u32_add_toNat (by rw [rn]; show _ + 8 < _; omega), rn]; show _ + 8 = _; omega
  have r16 : (r + 16).toNat = 4 * (28 + 8 * g.runs.size) := by rw [u32_add_toNat (by rw [rn]; show _ + 16 < _; omega), rn]; show _ + 16 = _; omega
  have all : ∀ k, cell (w64 (w32 (w32 (w32 (w64 (w64 t r (pair x y)) (r + 8) (pair pc 1)) (r + 16) pc) (40 + (b.toUInt32 ◁ 2)) r) 88 (r32 t 88 + 32)) cp (pair pc r)) k =
      if k = 30 + 8 * g.cands.size then pc else if k = 31 + 8 * g.cands.size then r else if k = 22 then r32 t 88 + 32 else if k = 10 + b.toNat then r else
      if k = 28 + 8 * g.runs.size then pc else if k = 26 + 8 * g.runs.size then pc else if k = 27 + 8 * g.runs.size then 1 else
      if k = 24 + 8 * g.runs.size then x else if k = 25 + 8 * g.runs.size then y else cell t k := by
    intro k
    rw [w64_cell cpn (by simp only [w32_size, w64_size]; omega), w32_cell (j := 22) rfl (by simp only [w32_size, w64_size]; omega),
      w32_cell ba (by simp only [w32_size, w64_size]; omega), w32_cell r16 (by simp only [w64_size]; omega), w64_cell r8 (by simp only [w64_size]; omega),
      w64_cell rn (by omega), show 30 + 8 * g.cands.size + 1 = 31 + 8 * g.cands.size by omega, show 26 + 8 * g.runs.size + 1 = 27 + 8 * g.runs.size by omega,
      show 24 + 8 * g.runs.size + 1 = 25 + 8 * g.runs.size by omega]
  refine ⟨⟨?_, fun r' h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_, by simp only [w32_size, w64_size]; exact hs, by
    simp only [w32_size, w64_size, Array.size_push]; omega⟩, fun k hk => by rw [all]; repeat rw [ite_eq_right (by omega)], by
    rw [all]; repeat rw [ite_eq_right (by omega : ¬ 10 + b.toNat = 30 + 8 * g.cands.size)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; exact rv⟩
  · simp only [Array.size_push]
    rw [all]; repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left rfl]; exact uv
  · have hr : r'.toNat ≤ 10 := h1
    dsimp only
    rw [all]; repeat rw [ite_eq_right (by omega : ¬ 10 + r'.toNat = 30 + 8 * g.cands.size)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases e : r'.toNat = b.toNat
    · rw [ite_eq_left (by omega), ite_eq_left e]; exact rv
    · repeat rw [ite_eq_right (by omega)]
      exact T.opn r' h1 h2
  · simp only [Array.size_push] at hi
    rw [push_get!]
    by_cases e : i = g.runs.size
    · subst e
      rw [ite_eq_left rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> rw [ite_eq_left rfl]
      · exact p.symm
      · rfl
      · exact p.symm
    · rw [ite_eq_right e]
      have := T.run i (by omega)
      obtain ⟨d0, d1, d2, d3, d4⟩ := this
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> assumption
  · simp only [Array.size_push] at hi
    rw [push_get!]
    by_cases e : i = g.cands.size
    · subst e
      rw [ite_eq_left rfl]
      refine ⟨?_, ?_⟩ <;> rw [all]
      · rw [ite_eq_left rfl]; exact p.symm
      · rw [ite_eq_right (by omega), ite_eq_left rfl]; exact rv
    · rw [ite_eq_right e]
      have := T.cand i (by omega)
      refine ⟨?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)])
      · exact this.1
      · exact this.2

theorem note_tab {t : ByteArray} {g : Runs} {b0 q : Nat} {pc cp : UInt32} {b : UInt8} {x y : UInt32} (T : Tab t g) (ok : RunsOk b0 q g) (hq : q < 2 ^ 25)
    (hpc : pc.toNat = q) (hcp : cp = (120 + 32 * g.cands.size).toUInt32) (hb : b ≤ 10) (hx : x < 0x10000) :
    Tab (note t cp g.live pc b x y).1 (g.access q b x y) ∧ (note t cp g.live pc b x y).2 = (g.isOpen b && decide (g.high b y - g.low b x ≤ 256)) ∧
      (∀ k, k < 10 → cell (note t cp g.live pc b x y).1 k = cell t k) ∧ cell (note t cp g.live pc b x y).1 (10 + b.toNat) = (96 + 32 * (g.access q b x y).opn b.toNat).toUInt32 := by
  have few := ok.few
  have le := ok.le
  have cpn : cp.toNat = 4 * (30 + 8 * g.cands.size) := by rw [hcp, toU32 (by omega)]; omega
  have hb' : b.toNat ≤ 10 := hb
  -- the notebook has room
  obtain ⟨t1, ht1, T1, room, low⟩ : ∃ t1, (if (cp + 8).toNat ≤ t.size then t else grow t) = t1 ∧ Tab t1 g ∧ 128 + 32 * g.cands.size ≤ t1.size ∧ ∀ k, k < 10 → cell t1 k = cell t k := by
    have hs := T.size
    have hr := T.room
    have e8 : (cp + 8).toNat = 128 + 32 * g.cands.size := by rw [u32_add_toNat (by rw [cpn]; show _ + 8 < _; omega), cpn]; show _ + 8 = _; omega
    split
    · exact ⟨t, rfl, T, by omega, fun _ _ => rfl⟩
    · exact ⟨_, rfl, T.grow le, by rw [grow_size t hs]; omega, fun k hk => cell_grow t hs k (by omega)⟩
  have hs1 := T1.size
  have ba := base_addr hb
  have p : q.toUInt32 = pc := by rw [← hpc]; exact UInt32.ofNat_toNat
  unfold note
  dsimp only
  rw [ht1, r32_cell ba]
  by_cases ho : g.isOpen b = true
  · -- a run is open
    have hk := ok.opn b hb ho
    have hr := ok.run _ hk
    obtain ⟨c0, c1, c2, c3, c4⟩ := T1.run _ hk
    have ra : (cell t1 (10 + b.toNat)).toNat = 4 * (24 + 8 * g.opn b.toNat) := by rw [T1.opn b hb ho, toU32 (by omega)]; omega
    have ra8 : (cell t1 (10 + b.toNat) + 8).toNat = 4 * (26 + 8 * g.opn b.toNat) := by
      rw [u32_add_toNat (by rw [ra]; show _ + 8 < _; omega), ra]; show _ + 8 = _; omega
    have hol : ((g.live ▷ b.toUInt32) &&& 1 != 0) = true := ho
    rw [ite_eq_left hol, r64_cell ra (by omega), r64_cell ra8 (by omega), pair_lo, pair_hi,
      show 24 + 8 * g.opn b.toNat + 1 = 25 + 8 * g.opn b.toNat by omega, show 26 + 8 * g.opn b.toNat + 1 = 27 + 8 * g.opn b.toNat by omega, c0, c1, c2, c3]
    have hlo : (g.runs[g.opn b.toNat]!.lo != 0xFFFFFFFF) = true := by
      have := UInt32.lt_iff_toNat_lt.mp hr.2.2.2
      rw [bne_iff_ne]; intro e; rw [e] at this; exact absurd this (by decide)
    have el : (if x < g.runs[g.opn b.toNat]!.lo then x else g.runs[g.opn b.toNat]!.lo) = g.low b x := rfl
    have eh : (if y > g.runs[g.opn b.toNat]!.hi then y else g.runs[g.opn b.toNat]!.hi) = g.high b y := rfl
    simp only [el, eh, hlo, ho, Bool.true_and]
    by_cases c : g.high b y - g.low b x ≤ 256
    · rw [ite_eq_left (by simpa using c)]
      dsimp only
      rw [seen_pair _ _ _ (by rw [toU32 (by omega)]; omega), Runs.access_open (by simp [ho, c])]
      have same : ∀ k, cell (if (g.low b x == g.runs[g.opn b.toNat]!.lo && g.high b y == g.runs[g.opn b.toNat]!.hi) = true then t1
          else w64 t1 (cell t1 (10 + b.toNat)) (pair (g.low b x) (g.high b y))) k =
          if k = 24 + 8 * g.opn b.toNat then g.low b x else if k = 25 + 8 * g.opn b.toNat then g.high b y else cell t1 k := by
        intro k
        split
        · rename_i e
          simp only [Bool.and_eq_true, beq_iff_eq] at e
          rw [e.1, e.2]
          split
          · rename_i ek; rw [ek, c0]
          · split
            · rename_i ek; rw [ek, c1]
            · rfl
        · rw [w64_cell ra (by omega), show 24 + 8 * g.opn b.toNat + 1 = 25 + 8 * g.opn b.toNat by omega]
      have size : (if (g.low b x == g.runs[g.opn b.toNat]!.lo && g.high b y == g.runs[g.opn b.toNat]!.hi) = true then t1
          else w64 t1 (cell t1 (10 + b.toNat)) (pair (g.low b x) (g.high b y))).size = t1.size := by split <;> simp [w64_size]
      generalize (if (g.low b x == g.runs[g.opn b.toNat]!.lo && g.high b y == g.runs[g.opn b.toNat]!.hi) = true then t1
          else w64 t1 (cell t1 (10 + b.toNat)) (pair (g.low b x) (g.high b y))) = t2 at same size ⊢
      have all : ∀ k, cell (w64 (w64 t2 (cell t1 (10 + b.toNat) + 8) (pair pc (g.runs[g.opn b.toNat]!.count.toUInt32 + 1))) cp (pair pc (cell t1 (10 + b.toNat)))) k =
          if k = 30 + 8 * g.cands.size then pc else if k = 31 + 8 * g.cands.size then cell t1 (10 + b.toNat) else
          if k = 26 + 8 * g.opn b.toNat then pc else if k = 27 + 8 * g.opn b.toNat then g.runs[g.opn b.toNat]!.count.toUInt32 + 1 else
          if k = 24 + 8 * g.opn b.toNat then g.low b x else if k = 25 + 8 * g.opn b.toNat then g.high b y else cell t1 k := by
        intro k
        rw [w64_cell cpn (by rw [w64_size, size]; omega), w64_cell ra8 (by rw [size]; omega), same k,
          show 30 + 8 * g.cands.size + 1 = 31 + 8 * g.cands.size by omega, show 26 + 8 * g.opn b.toNat + 1 = 27 + 8 * g.opn b.toNat by omega]
      refine ⟨⟨?_, fun r h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_, by rw [w64_size, w64_size, size]; exact hs1, by
        rw [w64_size, w64_size, size]; simp only [Array.size_push]; omega⟩, by simp [c], fun k hk => by
        rw [all]; repeat rw [ite_eq_right (by omega)]
        exact low k hk, by
        rw [all]; repeat rw [ite_eq_right (by omega)]
        exact T1.opn b hb ho⟩
      · simp only [Array.size_set!]
        rw [all]; repeat rw [ite_eq_right (by omega)]
        exact T1.used
      · have : r.toNat ≤ 10 := h1
        rw [all]; repeat rw [ite_eq_right (by omega)]
        exact T1.opn r h1 h2
      · simp only [Array.size_set!] at hi
        rw [set!_get! _ _ _ _ hk]
        obtain ⟨d0, d1, d2, d3, d4⟩ := T1.run i hi
        by_cases e : g.opn b.toNat = i
        · subst e
          rw [ite_eq_left rfl]
          have cnt : (g.runs[g.opn b.toNat]!.count + 1).toUInt32 = g.runs[g.opn b.toNat]!.count.toUInt32 + 1 := by
            apply UInt32.toNat_inj.mp
            rw [toU32 (by omega), u32_add_toNat (by rw [toU32 (by omega)]; show _ + 1 < _; omega), toU32 (by omega)]; rfl
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all]
          · repeat rw [ite_eq_right (by omega)]
            rw [ite_eq_left rfl]
          · repeat rw [ite_eq_right (by omega)]
            rw [ite_eq_left rfl]
          · repeat rw [ite_eq_right (by omega)]
            rw [ite_eq_left rfl]; exact p.symm
          · repeat rw [ite_eq_right (by omega)]
            rw [ite_eq_left rfl]; exact cnt.symm
          · repeat rw [ite_eq_right (by omega)]
            exact d4
        · rw [ite_eq_right e]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> assumption
      · simp only [Array.size_push] at hi
        rw [push_get!]
        by_cases e : i = g.cands.size
        · subst e
          rw [ite_eq_left rfl]
          refine ⟨?_, ?_⟩ <;> rw [all]
          · rw [ite_eq_left rfl]; exact p.symm
          · rw [ite_eq_right (by omega), ite_eq_left rfl]; exact T1.opn b hb ho
        · rw [ite_eq_right e]
          have := T1.cand i (by omega)
          refine ⟨?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)])
          · exact this.1
          · exact this.2
    · rw [ite_eq_right (by simpa using c), Runs.access_new (by simp [ho, c])]
      have := note_new (x := x) (y := y) T1 ok hq p cpn hb room
      dsimp only at this ⊢
      exact ⟨this.1, (decide_eq_false c).symm, fun k hk => (this.2.1 k hk).trans (low k hk), by rw [ite_eq_left rfl]; exact this.2.2⟩
  · have hol : ((g.live ▷ b.toUInt32) &&& 1 != 0) = false := Bool.eq_false_iff.mpr ho
    have ho : g.isOpen b = false := by simpa using ho
    rw [hol, ite_eq_right Bool.false_ne_true, show (0xFFFFFFFF : UInt64).toUInt32 = 0xFFFFFFFF by decide, show ((0xFFFFFFFF : UInt32) != 0xFFFFFFFF) = false by decide,
      Bool.false_and, ite_eq_right Bool.false_ne_true, ho, Bool.false_and, Runs.access_new (by rw [ho, Bool.false_and]; exact Bool.false_ne_true)]
    have := note_new (x := x) (y := y) T1 ok hq p cpn hb room
    dsimp only at this ⊢
    exact ⟨this.1, rfl, fun k hk => (this.2.1 k hk).trans (low k hk), by rw [ite_eq_left rfl]; exact this.2.2⟩

/-! ### The runs, all of them -/

theorem Tab.live {t : ByteArray} {g : Runs} {l : UInt32} (h : Tab t g) (keep : ∀ r : UInt8, r ≤ 10 → ({ g with live := l } : Runs).isOpen r = true → cell t (10 + r.toNat) = (96 + 32 * g.opn r.toNat).toUInt32) :
    Tab t { g with live := l } := ⟨h.used, keep, h.run, h.cand, h.size, h.room⟩

theorem gather_tab {slots : ByteArray} {win10 : Bool} {stop : UInt32} (hn : stop.toNat < 2 ^ 27) (hs : 16 * stop.toNat ≤ slots.size) (h25 : stop.toNat ≤ 2 ^ 25) {b0 : Nat}
    (ev : ∀ k, b0 ≤ k → k < stop.toNat → EvOk win10 (loW slots k)) :
    ∀ len (pc : UInt32) (g : Runs) (t : ByteArray), stop.toNat = pc.toNat + len → b0 ≤ pc.toNat → RunsOk b0 pc.toNat g → Tab t g →
      ∃ t', gather slots win10 stop hn hs pc g.live (120 + 32 * g.cands.size).toUInt32 t = w32 t' 92 (120 + 32 * (runsFrom win10 (loW slots) len pc.toNat g).cands.size).toUInt32 ∧
        Tab t' (runsFrom win10 (loW slots) len pc.toNat g) ∧ ∀ k, k < 10 → cell t' k = cell t k
  | 0, pc, g, t, hl, _, _, T => by
    refine ⟨t, ?_, T, fun _ _ => rfl⟩
    rw [gather, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | len + 1, pc, g, t, hl, hb, ok, T => by
    have h : pc < stop := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have p1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
    have hev := ev pc.toNat hb (by omega)
    have ok' := ok.step hev
    have ih := gather_tab hn hs h25 ev len (pc + 1) (g.step win10 pc.toNat (loW slots pc.toNat))
    rw [p1] at ih
    have hl' := g.step_live win10 pc.toNat (loW slots pc.toNat)
    rw [gather_step slots win10 stop hn hs pc g.live _ t h]
    show ∃ t', _ = w32 t' 92 (120 + 32 * (runsFrom win10 (loW slots) len (pc.toNat + 1) (g.step win10 pc.toNat (loW slots pc.toNat))).cands.size).toUInt32 ∧
      Tab t' (runsFrom win10 (loW slots) len (pc.toNat + 1) (g.step win10 pc.toNat (loW slots pc.toNat))) ∧ _
    cases hc : (evOf win10 (loW slots pc.toNat)).1 with
    | none =>
      dsimp only
      have e : g.step win10 pc.toNat (loW slots pc.toNat) = { g with live := g.live &&& (evOf win10 (loW slots pc.toNat)).2 } := by unfold Runs.step; dsimp only; rw [hc]
      rw [e] at ih ok' ⊢
      refine ih t (by omega) (by omega) ok' (T.live fun r hr ho => T.opn r hr ?_)
      rw [Runs.isOpen_eq _ r hr] at ho ⊢
      dsimp only at ho
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and] at ho
      exact (Bool.and_eq_true_iff.mp ho).1
    | some e =>
      obtain ⟨b, x, y⟩ := e
      dsimp only
      have hb10 := hev _ _ _ hc
      obtain ⟨n1, n2, n3, n4⟩ := note_tab (y := y) T ok (by omega) rfl rfl hb10 (ev_lo hc)
      have e : g.step win10 pc.toNat (loW slots pc.toNat) = { g.access pc.toNat b x y with live := (g.live ||| ((1 : UInt32) ◁ b.toUInt32)) &&& (evOf win10 (loW slots pc.toNat)).2 } := by
        unfold Runs.step; dsimp only; rw [hc]
      have cs : (g.access pc.toNat b x y).cands.size = g.cands.size + 1 := by
        by_cases o : (g.isOpen b && decide (g.high b y - g.low b x ≤ 256)) = true
        · rw [Runs.access_open o]; exact Array.size_push _
        · rw [Runs.access_new o]; exact Array.size_push _
      have few := ok.few
      have cp : (120 + 32 * g.cands.size).toUInt32 + 32 = (120 + 32 * (g.cands.size + 1)).toUInt32 :=
        u32_of (by rw [u32_add_toNat (by rw [toU32 (by omega)]; show _ + 32 < _; omega), toU32 (by omega)]; show _ + 32 = _; omega)
      have lv : (if (note t (120 + 32 * g.cands.size).toUInt32 g.live pc b x y).2 = true then g.live else g.live ||| ((1 : UInt32) ◁ b.toUInt32)) = g.live ||| ((1 : UInt32) ◁ b.toUInt32) := by
        split
        · rename_i o
          rw [n2] at o
          exact (open_or hb10 (Bool.and_eq_true_iff.mp o).1).symm
        · rfl
      rw [e] at ih ok' ⊢
      dsimp only at ih
      rw [lv, cp]
      rw [cs] at ih
      obtain ⟨t', a1, a2, a3⟩ := ih (note t (120 + 32 * g.cands.size).toUInt32 g.live pc b x y).1 (by omega) (by omega) ok' (n1.live fun r hr ho => by
        by_cases er : r = b
        · subst er
          exact n4
        · refine n1.opn r hr ?_
          rw [Runs.isOpen_eq _ r hr] at ho ⊢
          dsimp only at ho
          rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or, BitVec.getLsbD_or, bit_shl b hb10, decide_eq_false (fun e => er (UInt8.toNat_inj.mp e)), Bool.or_false] at ho
          have := (Bool.and_eq_true_iff.mp ho).1
          by_cases o : (g.isOpen b && decide (g.high b y - g.low b x ≤ 256)) = true
          · rw [Runs.access_open o]; exact this
          · rw [Runs.access_new o]; exact this)
      exact ⟨t', a1, a2, fun k hk => (a3 k hk).trans (n3 k hk)⟩

/-! ### The windows of the runs -/

/-- `r` is the address of the run `o`, or of none. -/
def Addr (size : Nat) (r : UInt32) (o : Option Nat) : Prop := match o with | none => r = 0xFFFFFFFF | some i => i < size ∧ r = (96 + 32 * i).toUInt32

theorem least_word (t : ByteArray) (r : UInt32) (k : Nat) (h : r.toNat = 4 * k) (hs : 4 * k + 8 ≤ t.size) : (r64 t r ◁ 48) = ((cell t k).toUInt64 ◁ 48) := by
  rw [r64_cell h hs]
  apply UInt64.toNat_inj.mp
  have a := congrArg UInt32.toNat (pair_lo (cell t k) (cell t (k + 1)))
  rw [UInt64.toNat_toUInt32] at a
  show ((pair (cell t k) (cell t (k + 1))) <<< 48).toNat = ((cell t k).toUInt64 <<< 48).toNat
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, ← a, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

theorem u32_lt_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a.toUInt32 < b.toUInt32 ↔ a < b := by rw [UInt32.lt_iff_toNat_lt, toU32 ha, toU32 hb]
theorem u32_le_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a.toUInt32 ≤ b.toUInt32 ↔ a ≤ b := by rw [UInt32.le_iff_toNat_le, toU32 ha, toU32 hb]
theorem u32_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a.toUInt32 = b.toUInt32 ↔ a = b := by
  constructor
  · intro h; have := congrArg UInt32.toNat h; rwa [toU32 ha, toU32 hb] at this
  · rintro rfl; rfl

/-- What `assign` reads of the runs. -/
structure Uses (t : ByteArray) (runs : Array Run) : Prop where
  room  : 96 + 32 * runs.size ≤ t.size
  small : runs.size ≤ 2 ^ 25
  run   : ∀ i, i < runs.size → cell t (26 + 8 * i) = runs[i]!.last.toUInt32 ∧ cell t (27 + 8 * i) = runs[i]!.count.toUInt32 ∧ cell t (28 + 8 * i) = runs[i]!.first.toUInt32 ∧
    runs[i]!.last < 2 ^ 26 ∧ runs[i]!.count < 2 ^ 26 ∧ runs[i]!.first < 2 ^ 26

theorem Uses.of {t t' : ByteArray} {runs : Array Run} (h : Uses t runs) (hs : t'.size = t.size) (hc : ∀ i, i < runs.size → cell t' (26 + 8 * i) = cell t (26 + 8 * i) ∧
    cell t' (27 + 8 * i) = cell t (27 + 8 * i) ∧ cell t' (28 + 8 * i) = cell t (28 + 8 * i)) : Uses t' runs :=
  ⟨by rw [hs]; exact h.room, h.small, fun i hi => by obtain ⟨a, b, c⟩ := hc i hi; rw [a, b, c]; exact h.run i hi⟩

theorem over_eq {t : ByteArray} {runs : Array Run} (U : Uses t runs) {r : UInt32} {o : Option Nat} (h : Addr runs.size r o) {first : Nat} (hf : first < 2 ^ 26) :
    (r == 0xFFFFFFFF || decide (r32 t (r + 8) < first.toUInt32)) = Runs.over runs o first := by
  have small := U.small
  match o, h with
  | none, h => cases h; rfl
  | some i, ⟨hi, hr⟩ =>
    subst hr
    have ne : ((96 + 32 * i).toUInt32 == 0xFFFFFFFF) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have := congrArg UInt32.toNat e
      rw [toU32 (by omega)] at this
      have h2 : (0xFFFFFFFF : UInt32).toNat = 4294967295 := rfl
      omega
    have a : ((96 + 32 * i).toUInt32 + 8).toNat = 4 * (26 + 8 * i) := by rw [u32_add_toNat (by rw [toU32 (by omega)]; show _ + 8 < _; omega), toU32 (by omega)]; show _ + 8 = _; omega
    obtain ⟨u1, -, -, u4, -, -⟩ := U.run i hi
    rw [ne, Bool.false_or, r32_cell a, u1]
    exact decide_eq_decide.mpr (u32_lt_iff (by omega) (by omega))

theorem count_eq {t : ByteArray} {runs : Array Run} (U : Uses t runs) {r : UInt32} {o : Option Nat} (h : Addr runs.size r o) {first : Nat} (ho : Runs.over runs o first = false) :
    r32 t (r + 12) = runs[o.getD 0]!.count.toUInt32 ∧ runs[o.getD 0]!.count < 2 ^ 26 ∧ r = (96 + 32 * o.getD 0).toUInt32 ∧ o.getD 0 < 2 ^ 25 := by
  have small := U.small
  match o, h with
  | none, h => cases ho
  | some i, ⟨hi, hr⟩ =>
    subst hr
    have a : ((96 + 32 * i).toUInt32 + 12).toNat = 4 * (27 + 8 * i) := by rw [u32_add_toNat (by rw [toU32 (by omega)]; show _ + 12 < _; omega), toU32 (by omega)]; show _ + 12 = _; omega
    obtain ⟨-, u2, -, -, u5, -⟩ := U.run i hi
    exact ⟨by rw [r32_cell a]; exact u2, u5, rfl, by show i < _; omega⟩

theorem assign_eq {runs : Array Run} (stop : UInt32) (hstop : stop.toNat = 96 + 32 * runs.size) (hs : stop.toNat ≤ 2 ^ 31) :
    ∀ k i (r0 r1 : UInt32) o0 o1 t, runs.size = i + k → Addr runs.size r0 o0 → Addr runs.size r1 o1 → Uses t runs →
      (∀ j, i ≤ j → j < runs.size → cell t (24 + 8 * j) = runs[j]!.lo) →
      ∃ t', assign stop hs (96 + 32 * i).toUInt32 r0 r1 t = t' ∧ t'.size = t.size ∧
        (∀ j, i ≤ j → j < runs.size → r64 t' (96 + 32 * j).toUInt32 = addOf (windowsFrom runs k i o0 o1)[j - i]! runs[j]!.lo) ∧
        ∀ c, (∀ j, i ≤ j → j < runs.size → c ≠ 24 + 8 * j ∧ c ≠ 25 + 8 * j) → cell t' c = cell t c
  | 0, i, r0, r1, o0, o1, t, hk, _, _, U, _ => by
    have small := U.small
    refine ⟨t, ?_, rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
    rw [assign, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; rw [toU32 (by omega)] at this; omega)]
  | k + 1, i, r0, r1, o0, o1, t, hk, a0, a1, U, lo => by
    have small := U.small
    have room := U.room
    have hi : i < runs.size := by omega
    have rn : (96 + 32 * i).toUInt32.toNat = 4 * (24 + 8 * i) := by rw [toU32 (by omega)]; omega
    have h : (96 + 32 * i).toUInt32 < stop := UInt32.lt_iff_toNat_lt.mpr (by rw [rn]; omega)
    have r16 : ((96 + 32 * i).toUInt32 + 16).toNat = 4 * (28 + 8 * i) := by rw [u32_add_toNat (by rw [rn]; show _ + 16 < _; omega), rn]; show _ + 16 = _; omega
    have r32' : (96 + 32 * i).toUInt32 + 32 = (96 + 32 * (i + 1)).toUInt32 := u32_of (by rw [u32_add_toNat (by rw [rn]; show _ + 32 < _; omega), rn]; show _ + 32 = _; omega)
    obtain ⟨-, -, u3, -, -, u6⟩ := U.run i hi
    have adr : Addr runs.size (96 + 32 * i).toUInt32 (some i) := ⟨hi, rfl⟩
    -- one more window
    have go : ∀ (w : Bool) (r0' r1' : UInt32) (o0' o1' : Option Nat), Addr runs.size r0' o0' → Addr runs.size r1' o1' →
        ∃ t', assign stop hs ((96 + 32 * i).toUInt32 + 32) r0' r1' (w64 t (96 + 32 * i).toUInt32 (addOf w runs[i]!.lo)) = t' ∧ t'.size = t.size ∧
          (∀ j, i ≤ j → j < runs.size → r64 t' (96 + 32 * j).toUInt32 = addOf (w :: windowsFrom runs k (i + 1) o0' o1')[j - i]! runs[j]!.lo) ∧
          ∀ c, (∀ j, i ≤ j → j < runs.size → c ≠ 24 + 8 * j ∧ c ≠ 25 + 8 * j) → cell t' c = cell t c := by
      intro w r0' r1' o0' o1' b0 b1
      have wc : ∀ c, cell (w64 t (96 + 32 * i).toUInt32 (addOf w runs[i]!.lo)) c = if c = 24 + 8 * i then (addOf w runs[i]!.lo).toUInt32 else if c = 25 + 8 * i then (addOf w runs[i]!.lo ▷ 32).toUInt32 else cell t c := by
        intro c
        rw [← pair_split (addOf w runs[i]!.lo), w64_cell rn (by omega), pair_lo, pair_hi, show 24 + 8 * i + 1 = 25 + 8 * i by omega]
      obtain ⟨t', e, h1, h2, h3⟩ := assign_eq stop hstop hs k (i + 1) r0' r1' o0' o1' (w64 t (96 + 32 * i).toUInt32 (addOf w runs[i]!.lo)) (by omega) b0 b1
        (U.of (w64_size _ _ _) fun j hj => by
          refine ⟨?_, ?_, ?_⟩ <;> rw [wc, ite_eq_right (by omega), ite_eq_right (by omega)])
        (fun j h1 h2 => by rw [wc, ite_eq_right (by omega), ite_eq_right (by omega)]; exact lo j (by omega) h2)
      rw [w64_size] at h1
      refine ⟨t', by rw [r32']; exact e, h1, fun j g1 g2 => ?_, fun c hc => ?_⟩
      · by_cases ej : j = i
        · subst ej
          rw [r64_cell rn (by rw [h1]; omega), h3 _ (fun j' _ _ => by omega), h3 _ (fun j' _ _ => by omega), wc, wc, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega),
            pair_split, Nat.sub_self]; rfl
        · rw [h2 j (by omega) g2, show j - i = (j - (i + 1)) + 1 by omega]; rfl
      · have := hc i (Nat.le_refl _) hi
        rw [h3 c fun j g1 g2 => hc j (by omega) g2, wc, ite_eq_right this.1, ite_eq_right this.2]
    rw [assign, dite_eq_left h]
    dsimp only
    rw [r32_cell r16, u3, over_eq U a0 u6, over_eq U a1 u6, least_word t _ _ rn (by omega), lo i (Nat.le_refl _) hi]
    unfold windowsFrom
    dsimp only
    have cmp : (Runs.over runs o0 runs[i]!.first || (!Runs.over runs o1 runs[i]!.first &&
        (decide (r32 t (r0 + 12) < r32 t (r1 + 12)) || (r32 t (r0 + 12) == r32 t (r1 + 12) && decide (r0 ≤ r1))))) =
        (Runs.over runs o0 runs[i]!.first || (!Runs.over runs o1 runs[i]!.first &&
        (decide (runs[o0.getD 0]!.count < runs[o1.getD 0]!.count) || (runs[o0.getD 0]!.count == runs[o1.getD 0]!.count && decide (o0.getD 0 ≤ o1.getD 0))))) := by
      cases h0 : Runs.over runs o0 runs[i]!.first
      · cases h1 : Runs.over runs o1 runs[i]!.first
        · obtain ⟨c0, d0, e0, f0⟩ := count_eq U a0 h0
          obtain ⟨c1, d1, e1, f1⟩ := count_eq U a1 h1
          rw [c0, c1]
          have x1 := u32_lt_iff (a := runs[o0.getD 0]!.count) (b := runs[o1.getD 0]!.count) (by omega) (by omega)
          have x2 := u32_eq_iff (a := runs[o0.getD 0]!.count) (b := runs[o1.getD 0]!.count) (by omega) (by omega)
          have x3 : r0 ≤ r1 ↔ o0.getD 0 ≤ o1.getD 0 := by rw [e0, e1, u32_le_iff (by omega) (by omega)]; omega
          rw [decide_eq_decide.mpr x1, decide_eq_decide.mpr x3]
          have : (runs[o0.getD 0]!.count.toUInt32 == runs[o1.getD 0]!.count.toUInt32) = (runs[o0.getD 0]!.count == runs[o1.getD 0]!.count) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact x2
          rw [this]
        · rfl
      · rfl
    rw [cmp]
    split
    · exact go false _ _ (some i) o1 adr a1
    · exact go true _ _ o0 (some i) a0 adr

/-! ### The accesses -/

/-- What `flush` reads: the accesses of `G`, and what their runs add. -/
structure Notes (t : ByteArray) (G : Runs) : Prop where
  stop : cell t 23 = (120 + 32 * G.cands.size).toUInt32
  few  : G.cands.size ≤ 2 ^ 25
  room : 96 + 32 * G.cands.size ≤ t.size
  cand : ∀ i, i < G.cands.size → cell t (30 + 8 * i) = G.cands[i]!.1.toUInt32 ∧ cell t (31 + 8 * i) = (96 + 32 * G.cands[i]!.2).toUInt32
  adds : ∀ i, i < G.cands.size → r64 t (96 + 32 * G.cands[i]!.2).toUInt32 = addOf (winsOf G)[G.cands[i]!.2]! G.runs[G.cands[i]!.2]!.lo

theorem rewrite_eq {t : ByteArray} {G : Runs} {b e n : Nat} (N : Notes t G) (ok : RunsOk b e G) (hen : e ≤ n) (hn : n ≤ 2 ^ 25) (stop : UInt32) (hstop : stop.toNat = 120 + 32 * G.cands.size)
    (hs : stop.toNat ≤ 2 ^ 31) : ∀ k i slots, G.cands.size = i + k → 16 * n ≤ slots.size →
      (rewrite t stop hs (120 + 32 * i).toUInt32 slots).size = slots.size ∧ (∀ q, hiW (rewrite t stop hs (120 + 32 * i).toUInt32 slots) q = hiW slots q) ∧
      (∀ j, i ≤ j → j < G.cands.size → loW (rewrite t stop hs (120 + 32 * i).toUInt32 slots) G.cands[j]!.1 =
        winLo (loW slots G.cands[j]!.1) (addOf (winsOf G)[G.cands[j]!.2]! G.runs[G.cands[j]!.2]!.lo)) ∧
      ∀ q, (∀ j, i ≤ j → j < G.cands.size → G.cands[j]!.1 ≠ q) → loW (rewrite t stop hs (120 + 32 * i).toUInt32 slots) q = loW slots q
  | 0, i, slots, hk, _ => by
    have few := N.few
    have : rewrite t stop hs (120 + 32 * i).toUInt32 slots = slots := by
      rw [rewrite, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; rw [toU32 (by omega)] at this; omega)]
    rw [this]
    exact ⟨rfl, fun _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | k + 1, i, slots, hk, hsl => by
    have few := N.few
    have room := N.room
    have hi : i < G.cands.size := by omega
    have an : (120 + 32 * i).toUInt32.toNat = 4 * (30 + 8 * i) := by rw [toU32 (by omega)]; omega
    have h : (120 + 32 * i).toUInt32 < stop := UInt32.lt_iff_toNat_lt.mpr (by rw [an]; omega)
    have a32 : (120 + 32 * i).toUInt32 + 32 = (120 + 32 * (i + 1)).toUInt32 := u32_of (by rw [u32_add_toNat (by rw [an]; show _ + 32 < _; omega), an]; show _ + 32 = _; omega)
    obtain ⟨c1, c2⟩ := N.cand i hi
    have hc := ok.cand i hi
    have pos : (G.cands[i]!.1.toUInt32 ◁ 4).toNat = 16 * G.cands[i]!.1 := by
      have : (G.cands[i]!.1.toUInt32 ◁ 4).toNat = 16 * G.cands[i]!.1.toUInt32.toNat := u32_shl4_toNat (by rw [toU32 (by omega)]; omega)
      rw [this, toU32 (by omega)]
    have word : r64 slots (G.cands[i]!.1.toUInt32 ◁ 4) = loW slots G.cands[i]!.1 := by unfold r64 loW; rw [pos]
    have step : rewrite t stop hs (120 + 32 * i).toUInt32 slots = rewrite t stop hs (120 + 32 * (i + 1)).toUInt32
        (baWriteU64LE slots (16 * G.cands[i]!.1) (winLo (loW slots G.cands[i]!.1) (addOf (winsOf G)[G.cands[i]!.2]! G.runs[G.cands[i]!.2]!.lo))) := by
      rw [rewrite, dite_eq_left h]
      dsimp only
      rw [r64_cell an (by omega), show 30 + 8 * i + 1 = 31 + 8 * i by omega, c1, c2, pair_lo, pair_hi, word, N.adds i hi, a32]
      unfold w64
      rw [pos]; rfl
    rw [step]
    obtain ⟨r1, r2, r3, r4⟩ := rewrite_eq N ok hen hn stop hstop hs k (i + 1)
      (baWriteU64LE slots (16 * G.cands[i]!.1) (winLo (loW slots G.cands[i]!.1) (addOf (winsOf G)[G.cands[i]!.2]! G.runs[G.cands[i]!.2]!.lo))) (by omega) (by rw [baWriteU64LE_size]; exact hsl)
    rw [baWriteU64LE_size] at r1
    have wr := fun q => loW_w64 slots G.cands[i]!.1 q (winLo (loW slots G.cands[i]!.1) (addOf (winsOf G)[G.cands[i]!.2]! G.runs[G.cands[i]!.2]!.lo)) (by omega)
    refine ⟨r1, fun q => (r2 q).trans (wr q).2, fun j h1 h2 => ?_, fun q hq => ?_⟩
    · by_cases ej : j = i
      · subst ej
        rw [r4 _ fun j' g1 g2 => Nat.ne_of_gt (ok.inc _ _ (by omega) g2), (wr _).1, ite_eq_left rfl]
      · rw [r3 j (by omega) h2, (wr _).1, ite_eq_right (Nat.ne_of_gt (ok.inc _ _ (by omega) h2))]
    · rw [r4 q fun j g1 g2 => hq j (by omega) g2, (wr q).1, ite_eq_right fun e => hq i (Nat.le_refl _) hi e.symm]

/-- **The end of a group in the new code.** -/
theorem flush_windows {slots : ByteArray} {win10 : Bool} {g pc : UInt32} {n : Nat} {t : ByteArray} (hn : n ≤ 2 ^ 25) (hs : 16 * n ≤ slots.size) (hg : g.toNat ≤ pc.toNat)
    (hpc : pc.toNat ≤ n) (ht : 2144 ≤ t.size) (ev : ∀ k, g.toNat ≤ k → k < pc.toNat → EvOk win10 (loW slots k)) :
    2144 ≤ (windows slots win10 g pc t).size ∧ (∀ i, i < 10 → baReadU32LE (windows slots win10 g pc t) (4 * i) = baReadU32LE t (4 * i)) ∧
      (flush (windows slots win10 g pc t) slots).size = slots.size ∧ ∀ q, hiW (flush (windows slots win10 g pc t) slots) q = hiW slots q ∧
        loW (flush (windows slots win10 g pc t) slots) q = if g.toNat ≤ q ∧ q < pc.toNat then grouped win10 (loW slots) g.toNat pc.toNat q else loW slots q := by
  have c0 : ∀ k, cell (w32 t 88 0) k = if k = 22 then 0 else cell t k := fun k => w32_cell (j := 22) rfl (by omega) k
  have T0 : Tab (w32 t 88 0) {} := by
    refine ⟨by rw [c0]; rfl, fun r _ h => absurd h ?_, fun i h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _), by rw [w32_size]; exact ht, by
      rw [w32_size]; show 96 + 32 * 0 ≤ _; omega⟩
    show ¬ ((0 : UInt32) >>> r.toUInt32 &&& 1 != 0) = true
    rw [UInt32.zero_shiftRight]; decide
  obtain ⟨t1, g1, T1, g3⟩ := gather_tab (win10 := win10) (slots := slots) (by omega) (by omega) (by omega) ev (pc.toNat - g.toNat) g {} (w32 t 88 0) (by omega) (Nat.le_refl _) (RunsOk.empty _) T0
  have hG : runsFrom win10 (loW slots) (pc.toNat - g.toNat) g.toNat {} = runsOf win10 (loW slots) g.toNat pc.toNat := rfl
  have ok : RunsOk g.toNat pc.toNat (runsOf win10 (loW slots) g.toNat pc.toNat) := by
    have := RunsOk.from (win10 := win10) (f := loW slots) (pc.toNat - g.toNat) g.toNat {} (RunsOk.empty g.toNat) fun k h1 h2 => ev k h1 (by omega)
    rwa [show g.toNat + (pc.toNat - g.toNat) = pc.toNat by omega] at this
  rw [hG] at g1 T1
  have fin := fun out : Nat → UInt64 => grouped_of (win10 := win10) (f := loW slots) (out := out) hg ev (runsOf win10 (loW slots) g.toNat pc.toNat) rfl
  generalize runsOf win10 (loW slots) g.toNat pc.toNat = G at g1 T1 ok fin
  have few := ok.few
  have le := ok.le
  have g1 : gather slots win10 pc (by omega) (by omega) g 0 120 (w32 t 88 0) = w32 t1 92 (120 + 32 * G.cands.size).toUInt32 := g1
  have s1 := T1.size
  have m1 := T1.room
  have c2 : ∀ k, cell (w32 t1 92 (120 + 32 * G.cands.size).toUInt32) k = if k = 23 then (120 + 32 * G.cands.size).toUInt32 else cell t1 k := fun k => w32_cell (j := 23) rfl (by omega) k
  -- the notebook when every run has its window
  obtain ⟨t3, w1, w2, w3, w4⟩ : ∃ t3, windows slots win10 g pc t = t3 ∧ t3.size = t1.size ∧
      (∀ j, j < G.runs.size → r64 t3 (96 + 32 * j).toUInt32 = addOf (winsOf G)[j]! G.runs[j]!.lo) ∧
      ∀ c, (∀ j, j < G.runs.size → c ≠ 24 + 8 * j ∧ c ≠ 25 + 8 * j) → cell t3 c = cell (w32 t1 92 (120 + 32 * G.cands.size).toUInt32) c := by
    unfold windows
    rw [dite_eq_left (⟨by omega, by omega⟩ : pc.toNat < 2 ^ 27 ∧ 16 * pc.toNat ≤ slots.size)]
    dsimp only
    rw [g1, r32_cell (k := 22) (p := 88) rfl, c2 22, ite_eq_right (by decide : ¬ (22 : Nat) = 23), T1.used]
    have run : ∀ i, i < G.runs.size → _ := T1.run
    by_cases one : G.runs.size = 1
    · have : ((32 * G.runs.size).toUInt32 == 32) = true := by rw [one]; rfl
      have r0 := run 0 (by omega)
      rw [ite_eq_left this, least_word _ 96 24 rfl (by rw [w32_size]; omega), c2 24, ite_eq_right (by decide : ¬ (24 : Nat) = 23), r0.1]
      have e : (18 : UInt64) - ((G.runs[0]!.lo.toUInt64 ◁ (48 : UInt64) : UInt64) ^^^ (0x8000000000000000 : UInt64)) = pair (addOf false G.runs[0]!.lo).toUInt32 (addOf false G.runs[0]!.lo ▷ 32).toUInt32 := by
        rw [pair_split]; rfl
      have w := w64_cell (t := w32 t1 92 (120 + 32 * G.cands.size).toUInt32) (p := 96) (j := 24) (a := (addOf false G.runs[0]!.lo).toUInt32) (b := (addOf false G.runs[0]!.lo ▷ 32).toUInt32) rfl
        (by rw [w32_size]; omega)
      refine ⟨_, rfl, by rw [w64_size, w32_size], fun j hj => ?_, fun c hc => ?_⟩
      · obtain rfl : j = 0 := by omega
        rw [e, r64_cell (k := 24) (toU32 (by omega)) (by rw [w64_size, w32_size]; omega), w, w, ite_eq_left rfl, ite_eq_right (by decide : ¬ (24 + 1 : Nat) = 24), ite_eq_left rfl, pair_split]
        unfold winsOf
        rw [one]; rfl
      · have := hc 0 (by omega)
        rw [e, w, ite_eq_right this.1, ite_eq_right this.2]
    · have ne : ((32 * G.runs.size).toUInt32 == 32) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        have := congrArg UInt32.toNat e
        rw [toU32 (by omega)] at this
        have h2 : (32 : UInt32).toNat = 32 := rfl
        omega
      have st : (96 + (32 * G.runs.size).toUInt32).toNat = 96 + 32 * G.runs.size := by rw [u32_add_toNat (by rw [toU32 (by omega)]; show 96 + _ < _; omega), toU32 (by omega)]; rfl
      rw [ne, ite_eq_right Bool.false_ne_true, dite_eq_left (by rw [st]; omega)]
      obtain ⟨t3, a1, a2, a3, a4⟩ := assign_eq (runs := G.runs) (96 + (32 * G.runs.size).toUInt32) st (by rw [st]; omega) G.runs.size 0 0xFFFFFFFF 0xFFFFFFFF none none
        (w32 t1 92 (120 + 32 * G.cands.size).toUInt32) (by omega) rfl rfl
        ⟨by rw [w32_size]; omega, by omega, fun i hi => by
          obtain ⟨-, -, d2, d3, d4⟩ := T1.run i hi
          have := ok.run i hi
          rw [c2, c2, c2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact ⟨d2, d3, d4, by omega, by omega, by omega⟩⟩
        (fun j _ hj => by rw [c2, ite_eq_right (by omega)]; exact (T1.run j hj).1)
      exact ⟨t3, a1, by rw [a2, w32_size], fun j hj => by have := a3 j (Nat.zero_le _) hj; rwa [Nat.sub_zero] at this, fun c hc => a4 c fun j _ hj => hc j hj⟩
  rw [w1]
  have c3 : cell t3 23 = (120 + 32 * G.cands.size).toUInt32 := by rw [w4 23 fun j _ => by omega, c2, ite_eq_left rfl]
  have N : Notes t3 G := ⟨c3, by omega, by rw [w2]; exact m1, fun i hi => by
    rw [w4 _ fun j _ => by omega, w4 _ fun j _ => by omega, c2, c2, ite_eq_right (by omega), ite_eq_right (by omega)]; exact T1.cand i hi,
    fun i hi => w3 _ (ok.cand i hi).2.2⟩
  refine ⟨by omega, fun i hi => ?_, ?_⟩
  · show cell t3 i = cell t i
    rw [w4 i fun j _ => by omega, c2, ite_eq_right (by omega), g3 i hi, c0, ite_eq_right (by omega)]
  have st : (r32 t3 92).toNat = 120 + 32 * G.cands.size := by rw [r32_cell (k := 23) rfl, c3, toU32 (by omega)]
  have fl : flush t3 slots = rewrite t3 (r32 t3 92) (by rw [st]; omega) (120 + 32 * 0).toUInt32 slots := by
    unfold flush; dsimp only; rw [dite_eq_left (by rw [st]; omega)]; rfl
  obtain ⟨r1, r2, r3, r4⟩ := rewrite_eq N ok hpc hn (r32 t3 92) st (by rw [st]; omega) G.cands.size 0 slots (by omega) hs
  rw [← fl] at r1 r2 r3 r4
  exact ⟨r1, fun q => ⟨r2 q, fin _ (fun j hj => r3 j (Nat.zero_le _) hj) (fun q hq => r4 q fun j _ hj => hq j hj) q⟩⟩

#trjitt_verify_axioms flush_windows

end Trjitt.Ir.QuickFront
