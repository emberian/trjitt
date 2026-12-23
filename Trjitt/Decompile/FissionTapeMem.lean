import Trjitt.Decompile.FissionTapeVal

/-!
# Bytes, cells and words

What a `Cell` says of a byte in a world (`Cell.Is`), and that the words the checker builds from
cells, and the cells it takes from a stored word, say the right thing (`word_spec`,
`storeCell_spec`).
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (window selByte u64_ext bit255 bsel_bit toUInt8_bit u8_to64_bit window_bit u8_bit)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Bytes of a word -/

theorem shiftAmt {i : Nat} (h : i < 8) : (8 * i).toUInt64.toNat % 64 = 8 * i := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega

theorem byteOf_bit (v : UInt64) {i : Nat} (hi : i < 8) (k : Nat) :
    (byteOf v i).toBitVec.getLsbD k = (decide (k < 8) && v.toBitVec.getLsbD (8 * i + k)) := by
  unfold byteOf
  rw [toUInt8_bit]
  by_cases hk : k < 8
  · simp only [hk, decide_true, Bool.true_and]
    rw [Sym.u64_shr_bit _ _ (by rw [Sym.shift8 i hi]; omega), Sym.shift8 i hi]
  · simp [hk]

/-- Two words with the same eight bytes are one word. -/
theorem word_ext {x y : UInt64} (h : ∀ i, i < 8 → byteOf x i = byteOf y i) : x = y := by
  apply u64_ext
  intro k hk
  have hb := congrArg (fun b : UInt8 => b.toBitVec.getLsbD (k % 8)) (h (k / 8) (by omega))
  simp only [byteOf_bit _ (show k / 8 < 8 by omega), show k % 8 < 8 from Nat.mod_lt _ (by decide), decide_true,
    Bool.true_and, show 8 * (k / 8) + k % 8 = k by omega] at hb
  exact hb

theorem byte_ext {x y : UInt8} (h : ∀ k, k < 8 → x.toBitVec.getLsbD k = y.toBitVec.getLsbD k) : x = y :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

theorem byteOf_or (x y : UInt64) {i : Nat} (hi : i < 8) : byteOf (x ||| y) i = byteOf x i ||| byteOf y i := by
  apply byte_ext
  intro k hk
  rw [UInt8.toBitVec_or, BitVec.getLsbD_or, byteOf_bit _ hi, byteOf_bit _ hi, byteOf_bit _ hi, UInt64.toBitVec_or,
    BitVec.getLsbD_or]
  simp [hk]

theorem byteOf_and (x y : UInt64) {i : Nat} (hi : i < 8) : byteOf (x &&& y) i = byteOf x i &&& byteOf y i := by
  apply byte_ext
  intro k hk
  rw [UInt8.toBitVec_and, BitVec.getLsbD_and, byteOf_bit _ hi, byteOf_bit _ hi, byteOf_bit _ hi, UInt64.toBitVec_and,
    BitVec.getLsbD_and]
  simp [hk]

theorem byteOf_zero (i : Nat) : byteOf 0 i = 0 := by simp [byteOf]

theorem and63 {i : Nat} (h : i ≤ 7) : (8 * i).toUInt64 &&& 63 = (8 * i).toUInt64 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem byteOf_shl (v : UInt64) {k i : Nat} (hk : k < 8) (hi : i < 8) :
    byteOf (v <<< (8 * k).toUInt64) i = if i < k then 0 else byteOf v (i - k) := by
  apply byte_ext
  intro b hb
  rw [byteOf_bit _ hi, Sym.u64_shl_bit _ _ (by rw [Sym.shift8 k hk]; omega), Sym.shift8 k hk]
  simp only [hb, decide_true, Bool.true_and]
  split
  · simp [show ¬ 8 * k ≤ 8 * i + b by omega]
  · rw [byteOf_bit _ (by omega)]
    simp only [hb, decide_true, Bool.true_and, show 8 * i + b < 64 by omega, show 8 * k ≤ 8 * i + b by omega]
    rw [show 8 * i + b - 8 * k = 8 * (i - k) + b by omega]

theorem byteOf_shr (v : UInt64) {k i : Nat} (hk : k < 8) (hi : i < 8) :
    byteOf (v >>> (8 * k).toUInt64) i = if i + k < 8 then byteOf v (i + k) else 0 := by
  apply byte_ext
  intro b hb
  rw [byteOf_bit _ hi, Sym.u64_shr_bit _ _ (by rw [Sym.shift8 k hk]; omega), Sym.shift8 k hk]
  simp only [hb, decide_true, Bool.true_and]
  split
  · rw [byteOf_bit _ (by omega)]
    simp only [hb, decide_true, Bool.true_and]
    rw [show 8 * k + (8 * i + b) = 8 * (i + k) + b by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp

theorem byteOf_maskOf {m : Nat} : ∀ i, i < 8 → byteOf (maskOf m) i = if i < m then 0xFF else 0 := by
  by_cases h : m ≥ 8
  · intro i hi
    rw [if_pos (by omega), maskOf, if_pos h]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have : ∀ m, m < 8 → ∀ i, i < 8 → byteOf (maskOf m) i = if i < m then 0xFF else 0 := by decide
    exact this m (by omega)

theorem and_ff (b : UInt8) : b &&& 0xFF = b := by
  apply byte_ext
  intro k hk
  rw [UInt8.toBitVec_and, BitVec.getLsbD_and]
  have : ∀ k, k < 8 → (0xFF : UInt8).toBitVec.getLsbD k = true := by decide
  rw [this k hk, Bool.and_true]

theorem byteOf_byte (b : UInt8) {i : Nat} (hi : i < 8) : byteOf b.toUInt64 i = if i = 0 then b else 0 := by
  apply byte_ext
  intro k hk
  rw [byteOf_bit _ hi, u8_to64_bit]
  split
  · subst i
    simp [hk]
  · rw [u8_bit b (8 * i + k) (by omega)]
    simp

/-- Byte `i` of a value of `n` bytes given by `b`. -/
def WordIs (v : UInt64) (b : Nat → UInt8) (n : Nat) : Prop :=
  ∀ i, i < 8 → byteOf v i = if i < n then b i else 0

theorem WordIs.eq {v u : UInt64} {b : Nat → UInt8} {n : Nat} (h : WordIs v b n) (g : WordIs u b n) : v = u :=
  word_ext fun i hi => (h i hi).trans (g i hi).symm

theorem width_cases (w : MemWidth) : w.bytes.toNat = 1 ∨ w.bytes.toNat = 2 ∨ w.bytes.toNat = 4 ∨ w.bytes.toNat = 8 := by
  cases w <;> decide

theorem readInput_is (d : ByteArray) (w : MemWidth) (o : Nat) :
    WordIs (readInput d w o) (fun i => d.get! (o + i)) w.bytes.toNat := by
  intro i hi
  apply byte_ext
  intro k hk
  rw [byteOf_bit _ hi, Sym.readInput_bit]
  unfold Sym.byteBit
  simp only [hk, decide_true, Bool.true_and]
  by_cases h : i < w.bytes.toNat
  · rw [if_pos h]
    simp [show 8 * i + k < 8 * w.bytes.toNat by omega, show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]
  · rw [if_neg h]
    simp [show ¬ 8 * i + k < 8 * w.bytes.toNat by omega]

theorem readM_is (M : Mem) (a : Nat) (w : MemWidth) :
    WordIs (readM M a w) (fun i => M (a + i)) w.bytes.toNat := by
  intro i hi
  unfold readM
  rw [readInput_is _ _ _ i hi]
  split
  · rename_i h
    have h8 : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

/-! ## Windows -/

/-- What a window's value is worth: the bytes it reaches lie `δ` from where they were recorded, and
stay within its reach. -/
structure WinOk (E : World) (W : Win) (δ : Int) : Prop where
  d : W.d.val E = W.root.val E - W.r0
  disp : ((W.d.val E).toNat : Int) = δ ∨ ((W.d.val E).toNat : Int) = δ + 2 ^ 64
  lt : W.lo < W.hi
  low : (W.zlo : Int) ≤ W.lo + δ
  high : (W.hi : Int) + δ ≤ W.zhi
  zlo : W.zlo ≤ W.lo
  zhi : W.hi ≤ W.zhi
  slo : slotOf W.zlo = slotOf W.lo
  shi : slotOf W.zhi = slotOf W.lo

theorem WinOk.at {E : World} {W : Win} {δ : Int} (h : WinOk E W δ) {a : Nat} (h1 : W.lo ≤ a) (h2 : a ≤ W.hi) :
    (atx a (W.d.val E) : Int) = a + δ := by
  have hd := h.disp
  have hl := h.low
  have hh := h.high
  have hs := h.slo
  have hs' := h.shi
  have hz := h.zlo
  have hz' := h.zhi
  unfold slotOf at hs hs'
  unfold atx
  generalize W.d.val E = d at *
  have hdl := d.toNat_lt
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := a % 2 ^ 24) (by omega)]
  have e1 : a / 2 ^ 24 = W.lo / 2 ^ 24 := by
    have := Nat.div_le_div_right (c := 2 ^ 24) h1
    have := Nat.div_le_div_right (c := 2 ^ 24) (show a ≤ W.zhi by omega)
    omega
  have e2 : (0 : Int) ≤ (a % 2 ^ 24 : Nat) + δ := by
    have : W.lo / 2 ^ 24 * 2 ^ 24 ≤ W.zlo := by rw [← hs]; exact Nat.div_mul_le_self _ _
    have := Nat.div_add_mod a (2 ^ 24)
    omega
  have e3 : ((a % 2 ^ 24 : Nat) : Int) + δ < 2 ^ 24 := by
    have := Nat.div_add_mod W.zhi (2 ^ 24)
    have := Nat.mod_lt W.zhi (show 0 < 2 ^ 24 by decide)
    have := Nat.div_add_mod a (2 ^ 24)
    omega
  have := Nat.div_add_mod a (2 ^ 24)
  rcases hd with hd | hd
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have : a % 2 ^ 24 + d.toNat = ((a % 2 ^ 24 : Nat) + δ).toNat + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- What the windows of a check are worth: each its own displacement `δ`, the same for windows
that move together, and windows that do not, one of them written, never meeting. -/
structure WinsOk (E : World) (ws : Array Win) (δ : Nat → Int) : Prop where
  ok : ∀ w, w < ws.size → WinOk E ws[w]! (δ w)
  rep : ∀ w, w < ws.size → ws[w]!.rep < ws.size ∧ δ ws[w]!.rep = δ w ∧ ws[ws[w]!.rep]!.d.val E = ws[w]!.d.val E
  apart : ∀ w v, w < ws.size → v < ws.size → ws[w]!.rep ≠ ws[v]!.rep → (ws[w]!.wrote ∨ ws[v]!.wrote) →
    (ws[w]!.hi : Int) + δ w ≤ ws[v]!.lo + δ v ∨ (ws[v]!.hi : Int) + δ v ≤ ws[w]!.lo + δ w

/-! ## Cells -/

/-- What a cell says of a byte. -/
def Cell.Is (E : World) (ws : Array Win) (b : UInt8) : Cell → Prop
  | .k c => b = c
  | .src a => b = E.M a
  | .srcx a w => b = E.M (atx a (ws[w]!.d.val E))
  | .nd n i => b = byteOf (E.V n) i ∧ i < 8
  | .unk => True

/-- What an access through window `w` at recorded address `a` needs. -/
def InWin (ws : Array Win) (w a : Nat) : Prop := w < ws.size ∧ ws[w]!.lo ≤ a ∧ a < ws[w]!.hi

/-- Cells name windows only at addresses that belong to them. -/
def Cell.Ok (ws : Array Win) : Cell → Prop
  | .srcx a w => ∃ v, InWin ws v a ∧ ws[v]!.rep = w
  | _ => True

/-- Byte `i` of a value, 0 past its end. -/
def byteAt (v : UInt64) (i : Nat) : UInt8 := if i < 8 then byteOf v i else 0

theorem shr_amt {s : UInt64} (h : s &&& 7 = 0 ∧ s ≤ 56) : ∃ k, k < 8 ∧ s = (8 * k).toUInt64 ∧ s.toNat / 8 = k ∧ s &&& 63 = s := by
  obtain ⟨h7, h56⟩ := h
  have hn : s.toNat ≤ 56 := UInt64.le_iff_toNat_le.mp h56
  have hm : s.toNat % 8 = 0 := by
    have := congrArg UInt64.toNat h7
    rw [UInt64.toNat_and] at this
    change s.toNat &&& (2 ^ 3 - 1) = 0 at this
    rwa [Nat.and_two_pow_sub_one_eq_mod] at this
  refine ⟨s.toNat / 8, by omega, ?_, rfl, ?_⟩
  · apply UInt64.toNat.inj
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · apply UInt64.toNat.inj
    rw [UInt64.toNat_and]
    change s.toNat &&& (2 ^ 6 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

theorem byteFrom_sound {E : World} {ws : Array Win} {t : Tab} (ok : Ok E t) : ∀ (d : Nat) (x : Atom) (i : Nat) (c : Cell),
    byteFrom t d x i = some c → c.Is E ws (byteAt (x.val E) i) ∧ ((∃ b, c = .k b) ∨ ∃ a, c = .src a) := by
  intro d
  induction d with
  | zero =>
    intro x i c h
    cases x with
    | k v =>
      simp only [byteFrom] at h
      split at h <;> cases h
      · rename_i hi; exact ⟨by simp [Cell.Is, byteAt, hi, Atom.val], .inl ⟨_, rfl⟩⟩
      · rename_i hi; exact ⟨by simp [Cell.Is, byteAt, hi, Atom.val], .inl ⟨_, rfl⟩⟩
    | v n => simp [byteFrom] at h
  | succ d ih =>
    intro x i c h
    cases x with
    | k v =>
      simp only [byteFrom] at h
      split at h <;> cases h
      · rename_i hi; exact ⟨by simp [Cell.Is, byteAt, hi, Atom.val], .inl ⟨_, rfl⟩⟩
      · rename_i hi; exact ⟨by simp [Cell.Is, byteAt, hi, Atom.val], .inl ⟨_, rfl⟩⟩
    | v n =>
      simp only [byteFrom] at h
      split at h
      · rename_i hi
        cases h
        exact ⟨by simp [Cell.Is, byteAt, show ¬ i < 8 by omega], .inl ⟨_, rfl⟩⟩
      · rename_i hi
        have hi8 : i < 8 := by omega
        have hv : ∀ m, t.nodes[n]? = some m → byteAt ((Atom.v n).val E) i = byteOf (m.val E) i := fun m hm => by
          rw [show (Atom.v n).val E = m.val E from ok n m hm]
          simp [byteAt, hi8]
        split at h
        · rename_i w a hn
          rw [hv _ hn]
          have hr := readM_is E.M a w i hi8
          simp only [Node.val]
          split at h <;> cases h
          · rename_i hw; exact ⟨by simp only [Cell.Is]; rw [hr, if_pos hw], .inr ⟨_, rfl⟩⟩
          · rename_i hw; exact ⟨by simp only [Cell.Is]; rw [hr, if_neg hw], .inl ⟨_, rfl⟩⟩
        · rename_i a s hn
          split at h
          · rename_i hs
            obtain ⟨k, hk, e1, e2, e3⟩ := shr_amt hs
            rw [e2] at h
            obtain ⟨g1, g2⟩ := ih a _ c h
            refine ⟨?_, g2⟩
            rw [hv _ hn]
            simp only [Node.val, BinOp.eval, Atom.val_k]
            rw [e3, e1, byteOf_shr _ hk hi8]
            exact g1
          · cases h
        · rename_i a s hn
          split at h
          · rename_i hs
            obtain ⟨k, hk, e1, e2, e3⟩ := shr_amt hs
            rw [e2] at h
            rw [hv _ hn]
            simp only [Node.val, BinOp.eval, Atom.val_k]
            rw [e3, e1, byteOf_shl _ hk hi8]
            split at h
            · rename_i hik
              cases h
              exact ⟨by simp [Cell.Is, hik], .inl ⟨_, rfl⟩⟩
            · rename_i hik
              obtain ⟨g1, g2⟩ := ih a _ c h
              refine ⟨?_, g2⟩
              rw [if_neg hik]
              simpa [byteAt, show i - k < 8 by omega] using g1
          · cases h
        · rename_i a m hn
          rw [hv _ hn]
          simp only [Node.val, BinOp.eval, Atom.val_k]
          rw [byteOf_and _ _ hi8]
          split at h
          · rename_i hm
            cases h
            exact ⟨by simp [Cell.Is, hm], .inl ⟨_, rfl⟩⟩
          · split at h
            · rename_i hm
              obtain ⟨g1, g2⟩ := ih a _ c h
              refine ⟨?_, g2⟩
              rw [hm, and_ff]
              simpa [byteAt, hi8] using g1
            · cases h
        · rename_i a b hn
          rw [hv _ hn]
          simp only [Node.val, BinOp.eval]
          rw [byteOf_or _ _ hi8]
          split at h
          · rename_i q hp hq
            cases h
            obtain ⟨g1, -⟩ := ih a _ _ hp
            obtain ⟨g3, g4⟩ := ih b _ _ hq
            refine ⟨?_, g4⟩
            simp only [Cell.Is, byteAt, hi8, if_true] at g1
            rw [g1]
            simpa [byteAt, hi8] using g3
          · rename_i p _ hp hq
            cases h
            obtain ⟨g1, g2⟩ := ih a _ _ hp
            obtain ⟨g3, -⟩ := ih b _ _ hq
            refine ⟨?_, g2⟩
            simp only [Cell.Is, byteAt, hi8, if_true] at g3
            rw [g3]
            simpa [byteAt, hi8] using g1
          · cases h
        · rename_i a hn
          rw [hv _ hn]
          simp only [Node.val, UnOp.eval]
          have hz : byteOf (a.val E).toUInt32.toUInt64 i = if i < 4 then byteOf (a.val E) i else 0 := by
            apply byte_ext
            intro k hk
            rw [byteOf_bit _ hi8]
            simp only [hk, decide_true, Bool.true_and, UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32,
              BitVec.getLsbD_setWidth]
            split
            · rw [byteOf_bit _ hi8]
              simp [hk, show 8 * i + k < 64 by omega, show 8 * i + k < 32 by omega]
            · simp [show ¬ 8 * i + k < 32 by omega]
          rw [hz]
          split at h
          · rename_i h4
            obtain ⟨g1, g2⟩ := ih a _ c h
            refine ⟨?_, g2⟩
            rw [if_pos h4]
            simpa [byteAt, hi8] using g1
          · rename_i h4
            cases h
            exact ⟨by simp [Cell.Is, h4], .inl ⟨_, rfl⟩⟩
        · cases h

theorem storeCell_spec {E : World} {F : FEnv} {δ : Nat → Int} (hw : WinsOk E F.X.wins δ) {t : Tab} (ok : Ok E t)
    (x : Atom) {i : Nat} (hi : i < 8) :
    (storeCell F t x i).Is E F.X.wins (byteOf (x.val E) i) ∧ (storeCell F t x i).Ok F.X.wins := by
  unfold storeCell
  split
  · exact ⟨rfl, trivial⟩
  · rename_i n
    have base : (Cell.nd n i).Is E F.X.wins (byteOf ((Atom.v n).val E) i) ∧ (Cell.nd n i).Ok F.X.wins :=
      ⟨⟨rfl, hi⟩, trivial⟩
    split
    · rename_i w a d hn
      split
      · rename_i hiw
        split
        · rename_i w' hf
          have hp := List.find?_some hf
          have hm := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp only [decide_eq_true_eq] at hp
          obtain ⟨hd, hr, hlo, hhi⟩ := hp
          have hW := hw.ok w' hm
          refine ⟨?_, w', ⟨hm, by omega, by omega⟩, hr⟩
          rw [show (Atom.v n).val E = _ from ok n _ hn]
          simp only [Node.val, Cell.Is]
          rw [readM_is _ _ _ i hi, if_pos hiw, hd]
          show E.M (atx a (d.val E) + i) = E.M (atx (a + i) (d.val E))
          have h1 := hW.at (a := a) hlo (by omega)
          have h2 := hW.at (a := a + i) (by omega) (by omega)
          rw [hd] at h1 h2
          exact congrArg E.M (by omega)
        · exact base
      · exact base
    · split
      · rename_i a hb
        obtain ⟨g, -⟩ := byteFrom_sound (ws := F.X.wins) ok _ _ _ _ hb
        refine ⟨?_, trivial⟩
        simpa [byteAt, hi] using g
      · exact base

/-! ## Words of cells -/

theorem wholeByte_is {E : World} {F : FEnv} {δ : Nat → Int} (hw : WinsOk E F.X.wins δ) {t : Tab} (ok : Ok E t) : ∀ (d : Nat) (x : Atom) (i : Nat), i < 8 →
    (wholeByte F t d x i).Is E F.X.wins (byteOf (x.val E) i) := by
  intro d
  induction d with
  | zero => intro x i hi; exact (storeCell_spec hw ok x hi).1
  | succ d ih =>
    intro x i hi
    have plain := (storeCell_spec hw ok x hi).1
    have zero : ∀ a, byteFrom t 10 a i = some (.k 0) → byteOf (a.val E) i = 0 := fun a ha => by
      have := (byteFrom_sound (ws := F.X.wins) ok _ _ _ _ ha).1
      simpa [Cell.Is, byteAt, hi] using this
    unfold wholeByte
    split
    · rename_i c hc
      have := (byteFrom_sound (ws := F.X.wins) ok _ _ _ _ hc).1
      simpa [byteAt, hi] using this
    · split
      · rename_i a s hg
        split
        · rename_i hs
          obtain ⟨k, hk, e1, e2, e3⟩ := shr_amt hs.1
          have hl := hs.2
          rw [ok.get hg]
          rw [e2] at hl ⊢
          simp only [Node.val, BinOp.eval, Atom.val_k]
          rw [e3, e1, byteOf_shr _ hk hi]
          have := ih a (i + k) hl
          simpa [byteAt, hl] using this
        · exact plain
      · rename_i a s hg
        split
        · rename_i hs
          obtain ⟨k, hk, e1, e2, e3⟩ := shr_amt hs.1
          have hl := hs.2
          rw [ok.get hg]
          rw [e2] at hl ⊢
          simp only [Node.val, BinOp.eval, Atom.val_k]
          rw [e3, e1, byteOf_shl _ hk hi, if_neg (by omega)]
          exact ih a (i - k) (by omega)
        · exact plain
      · rename_i a m hg
        split
        · rename_i hm
          rw [ok.get hg]
          simp only [Node.val, BinOp.eval, Atom.val_k]
          rw [byteOf_and _ _ hi, hm, and_ff]
          exact ih a i hi
        · exact plain
      · rename_i a b hg
        split
        · rename_i hz
          rw [ok.get hg]
          simp only [Node.val, BinOp.eval]
          rw [byteOf_or _ _ hi, zero a hz]
          simpa using ih b i hi
        · split
          · rename_i hz
            rw [ok.get hg]
            simp only [Node.val, BinOp.eval]
            rw [byteOf_or _ _ hi, zero b hz]
            simpa using ih a i hi
          · exact plain
      · exact plain

theorem wholeCell_is {E : World} {F : FEnv} {δ : Nat → Int} (hw : WinsOk E F.X.wins δ) {t : Tab} (ok : Ok E t) {c : Cell} {b : UInt8} (h : c.Is E F.X.wins b) :
    (wholeCell F t c).Is E F.X.wins b := by
  unfold wholeCell
  split
  · rename_i n i
    split
    · rename_i hi
      rw [h.1]
      exact wholeByte_is hw ok 12 (.v n) i hi
    · exact h
  · exact h

/-- The cells `cs` say `b k, b (k + 1), …`. -/
def CellsAre (E : World) (ws : Array Win) (b : Nat → UInt8) (k : Nat) (cs : List Cell) : Prop :=
  ∀ i, (h : i < cs.length) → cs[i].Is E ws (b (k + i)) ∧ cs[i].Ok ws

theorem CellsAre.tail {E : World} {ws : Array Win} {b : Nat → UInt8} {k : Nat} {c : Cell} {cs : List Cell}
    (h : CellsAre E ws b k (c :: cs)) : CellsAre E ws b (k + 1) cs := fun i hi => by
  have := h (i + 1) (by simpa using hi)
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem CellsAre.drop {E : World} {ws : Array Win} {b : Nat → UInt8} {k : Nat} {cs : List Cell}
    (h : CellsAre E ws b k cs) (m : Nat) : CellsAre E ws b (k + m) (cs.drop m) := fun i hi => by
  have := h (m + i) (by simp at hi; omega)
  simpa [Nat.add_assoc] using this

/-- The cells a run covers, one after the other. -/
def Cell.shift (c : Cell) (j : Nat) : Cell :=
  match c with
  | .src a => .src (a + j)
  | .srcx a w => .srcx (a + j) w
  | .nd n i => .nd n (i + j)
  | c => c

theorem runLen_cons (c d : Cell) (l : List Cell) :
    runLen c (d :: l) = 0 ∨ (runLen c (d :: l) = runLen d l + 1 ∧ d = c.shift 1 ∧ ∀ j, d.shift j = c.shift (j + 1)) := by
  cases c <;> cases d <;> simp only [runLen, true_or]
  · split
    · rename_i e
      subst e
      exact .inr ⟨rfl, rfl, fun j => by simp only [Cell.shift]; congr 1; omega⟩
    · exact .inl rfl
  · split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      exact .inr ⟨rfl, rfl, fun j => by simp only [Cell.shift]; congr 1; omega⟩
    · exact .inl rfl
  · split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      exact .inr ⟨rfl, rfl, fun j => by simp only [Cell.shift]; congr 1; omega⟩
    · exact .inl rfl

theorem shift_zero (c : Cell) : c.shift 0 = c := by cases c <;> rfl

theorem runLen_spec : ∀ (rest : List Cell) (c : Cell), runLen c rest ≤ rest.length ∧
    ∀ j, j ≤ runLen c rest → (c :: rest)[j]? = some (c.shift j) := by
  intro rest
  induction rest with
  | nil =>
    intro c
    have : runLen c [] = 0 := by cases c <;> rfl
    rw [this]
    refine ⟨Nat.le_refl _, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [shift_zero]; rfl
  | cons d l ih =>
    intro c
    rcases runLen_cons c d l with h | ⟨h, hd, hs⟩
    · rw [h]
      refine ⟨Nat.zero_le _, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      rw [shift_zero]; rfl
    · rw [h]
      refine ⟨by simpa using (ih d).1, fun j hj => ?_⟩
      cases j with
      | zero => rw [shift_zero]; rfl
      | succ j => rw [List.getElem?_cons_succ, (ih d).2 j (by omega), hs]

theorem pow2Below_spec {m : Nat} (h : 1 ≤ m) : 1 ≤ (pow2Below m).bytes.toNat ∧ (pow2Below m).bytes.toNat ≤ m ∧
    (pow2Below m).bytes.toNat ≤ 8 := by
  unfold pow2Below
  split
  · refine ⟨by decide, ?_, by decide⟩; change 8 ≤ m; omega
  · split
    · refine ⟨by decide, ?_, by decide⟩; change 4 ≤ m; omega
    · split
      · refine ⟨by decide, ?_, by decide⟩; change 2 ≤ m; omega
      · refine ⟨by decide, ?_, by decide⟩; change 1 ≤ m; omega

theorem piece_spec {E : World} {F : FEnv} {δ : Nat → Int} (hw : WinsOk E F.X.wins δ) {b : Nat → UInt8} {k : Nat}
    {c : Cell} {rest : List Cell} (h : CellsAre E F.X.wins b k (c :: rest)) :
    Spec E (piece F c rest) fun r => 1 ≤ r.1 ∧ r.1 ≤ rest.length + 1 ∧
      WordIs (r.2.val E) (fun i => b (k + i)) r.1 := by
  obtain ⟨hl, hr⟩ := runLen_spec rest c
  have hcell : ∀ j, j ≤ runLen c rest → (c.shift j).Is E F.X.wins (b (k + j)) ∧ (c.shift j).Ok F.X.wins := fun j hj => by
    have hj' : j < (c :: rest).length := by simp; omega
    have e := hr j hj
    rw [List.getElem?_eq_getElem hj'] at e
    have := h j hj'
    rwa [Option.some.inj e] at this
  unfold piece
  generalize runLen c rest = m at *
  dsimp only
  split
  · rename_i a
    obtain ⟨p1, p2, p3⟩ := pow2Below_spec (m := m + 1) (by omega)
    refine Spec.bind (node_spec _) fun x hx => Spec.pure ⟨p1, by simp only; omega, ?_⟩
    simp only [hx, Node.val]
    intro i hi
    rw [readM_is _ _ _ i hi]
    split
    · exact ((hcell i (by omega)).1).symm
    · rfl
  · rename_i a w'
    obtain ⟨p1, p2, p3⟩ := pow2Below_spec (m := m + 1) (by omega)
    refine Spec.bind (node_spec _) fun x hx => Spec.pure ⟨p1, by simp only; omega, ?_⟩
    simp only [hx, Node.val]
    intro i hi
    rw [readM_is _ _ _ i hi]
    split
    · rename_i hiw
      obtain ⟨g1, v, ⟨v1, v2, v3⟩, v4⟩ := hcell i (by omega)
      obtain ⟨-, u, ⟨u1, u2, u3⟩, u4⟩ := hcell 0 (by omega)
      simp only [Cell.shift, Cell.Is, Nat.add_zero] at g1 u2 u3 v2 v3
      show E.M (atx a _ + i) = b (k + i)
      rw [g1]
      have hW := hw.ok v v1
      have hU := hw.ok u u1
      obtain ⟨-, r2, r3⟩ := hw.rep v v1
      obtain ⟨-, s2, s3⟩ := hw.rep u u1
      have h1 := hW.at v2 (by omega)
      have h2 := hU.at u2 (by omega)
      rw [← r3, v4] at h1
      rw [← s3, u4] at h2
      rw [v4] at r2
      rw [u4] at s2
      exact congrArg E.M (by omega)
    · rfl
  · rename_i n i
    have hi8 : i < 8 := (hcell 0 (by omega)).1.2
    have him : i + m < 8 := (hcell m (Nat.le_refl _)).1.2
    have first : Spec E (pick (i = 0) (pure (Atom.v n)) (bin .shr (.v n) (.k (8 * i).toUInt64))) fun x =>
        ∀ j, j < 8 → byteOf (x.val E) j = if j + i < 8 then byteOf (E.V n) (j + i) else 0 := by
      refine Spec.pick (fun h0 => ?_) (fun _ => ?_)
      · obtain rfl : i = 0 := by simpa using h0
        exact Spec.pure fun j hj => by simp [hj, Atom.val]
      · refine (bin_spec _ _ _).mono fun x hx j hj => ?_
        rw [hx]
        simp only [BinOp.eval, Atom.val]
        rw [and63 (by omega), byteOf_shr _ hi8 hj]
    refine Spec.bind first fun x hx => ?_
    have second : Spec E (pick (i + (m + 1) < 8) (bin .and x (.k (maskOf (m + 1)))) (pure x)) fun y =>
        WordIs (y.val E) (fun j => b (k + j)) (m + 1) := by
      have val : ∀ j, j < 8 → j < m + 1 → byteOf (x.val E) j = b (k + j) := fun j hj hm => by
        rw [hx j hj, if_pos (by omega)]
        have := (hcell j (by omega)).1.1
        rw [this, Nat.add_comm]
      refine Spec.pick (fun h0 => ?_) (fun h0 => ?_)
      · refine (bin_spec _ _ _).mono fun y hy j hj => ?_
        rw [hy]
        simp only [BinOp.eval, Atom.val_k]
        rw [byteOf_and _ _ hj, byteOf_maskOf j hj]
        split
        · rename_i hm
          rw [and_ff]
          exact val j hj hm
        · simp
      · have h0 : ¬ i + (m + 1) < 8 := by simpa using h0
        refine Spec.pure fun j hj => ?_
        split
        · rename_i hm
          exact val j hj hm
        · rw [hx j hj, if_neg (by omega)]
    exact Spec.bind second fun y hy => Spec.pure ⟨by simp only; omega, by simp only; omega, hy⟩
  · rename_i c'
    refine Spec.pure ⟨Nat.le_refl _, by simp only; omega, fun i hi => ?_⟩
    have := (hcell 0 (by omega)).1
    simp only [Cell.shift, Cell.Is, Nat.add_zero] at this
    simp only [Atom.val]
    rw [byteOf_byte _ hi]
    by_cases h0 : i = 0
    · subst h0; simp [this]
    · simp [h0, show ¬ i < 1 by omega]
  · exact Spec.fail

/-- What `acc` and `con` hold together. -/
def accVal (E : World) (acc : Option Atom) (con : UInt64) : UInt64 :=
  match acc with
  | none => con
  | some a => a.val E ||| con

theorem or_zero8 (b : UInt8) : b ||| 0 = b := by simp
theorem zero_or8 (b : UInt8) : 0 ||| b = b := by simp

theorem assemble_spec {E : World} {F : FEnv} {δ : Nat → Int} (hw : WinsOk E F.X.wins δ) {b : Nat → UInt8} {n : Nat}
    (hn : n ≤ 8) : ∀ (fuel : Nat) (cs : List Cell) (k : Nat) (acc : Option Atom) (con : UInt64),
    k + cs.length = n → CellsAre E F.X.wins b k cs → WordIs (accVal E acc con) b k →
    Spec E (assemble F fuel cs k acc con) fun r => WordIs (r.val E) b n := by
  intro fuel
  induction fuel with
  | zero => intro cs k acc con _ _ _; exact Spec.fail
  | succ fuel ih =>
    intro cs k acc con hk hc ha
    cases cs with
    | nil =>
      obtain rfl : k = n := by simpa using hk
      unfold assemble
      cases acc with
      | none => exact Spec.pure ha
      | some a =>
        dsimp only
        split
        · rename_i h0
          subst h0
          refine Spec.pure ?_
          simpa [accVal] using ha
        · refine (bin_spec _ _ _).mono fun r hr => ?_
          rw [hr]
          exact ha
    | cons c cs =>
      have hlen : k + (cs.length + 1) = n := by simpa using hk
      have step : ∀ (x : UInt64) (m : Nat), 1 ≤ m → WordIs x (fun i => b (k + i)) m → k + m ≤ 8 →
          WordIs (accVal E acc con ||| (x <<< (8 * k).toUInt64)) b (k + m) := fun x m hm hx hkm i hi => by
        rw [byteOf_or _ _ hi, ha i hi, byteOf_shl _ (by omega) hi]
        by_cases h1 : i < k
        · simp [h1, show i < k + m by omega]
        · rw [if_neg h1, if_neg h1, zero_or8, hx (i - k) (by omega)]
          simp only [show k + (i - k) = i by omega]
          by_cases h2 : i < k + m
          · rw [if_pos (by omega), if_pos h2]
          · rw [if_neg (by omega), if_neg h2]
      unfold assemble
      split
      · rename_i v
        refine ih cs (k + 1) acc _ (by omega) hc.tail ?_
        have hv := (hc 0 (by simp)).1
        simp only [List.getElem_cons_zero, Cell.Is, Nat.add_zero] at hv
        have := step v.toUInt64 1 (Nat.le_refl _) (fun i hi => by
          rw [byteOf_byte _ hi]
          by_cases h0 : i = 0
          · subst h0; simp [hv]
          · simp [h0, show ¬ i < 1 by omega]) (by omega)
        cases acc with
        | none => exact this
        | some a => simpa only [accVal, UInt64.or_assoc] using this
      · refine Spec.bind (piece_spec hw hc) fun mx hmx => ?_
        obtain ⟨m, x⟩ := mx
        obtain ⟨h1, h2, h3⟩ := hmx
        simp only at h1 h2 h3 ⊢
        have shifted : Spec E (pick (k = 0) (pure x) (bin .shl x (.k (8 * k).toUInt64))) fun y =>
            y.val E = x.val E <<< (8 * k).toUInt64 := by
          refine Spec.pick (fun h0 => ?_) (fun _ => ?_)
          · obtain rfl : k = 0 := by simpa using h0
            exact Spec.pure (by simp)
          · refine (bin_spec _ _ _).mono fun y hy => ?_
            rw [hy]
            simp only [BinOp.eval, Atom.val_k]
            rw [and63 (by omega)]
        refine Spec.bind shifted fun y hy => ?_
        have hs := step _ m h1 h3 (by omega)
        rw [← hy] at hs
        have rest : ∀ a : Atom, WordIs (a.val E ||| con) b (k + m) →
            Spec E (assemble F fuel (cs.drop (m - 1)) (k + m) (some a) con) fun r => WordIs (r.val E) b n := fun a h => by
          refine ih _ _ _ _ (by simp; omega) ?_ h
          have := hc.drop m
          rwa [show (c :: cs).drop m = cs.drop (m - 1) by
            cases m with
            | zero => omega
            | succ m => simp] at this
        cases acc with
        | none =>
          refine Spec.bind (x := orTo none y) (Spec.pure (P := fun a => a = y) rfl) fun a h => rest a ?_
          subst h
          rw [UInt64.or_comm]
          exact hs
        | some a0 =>
          refine Spec.bind (x := orTo (some a0) y) (bin_spec _ _ _) fun a h => rest a ?_
          rw [h]
          simp only [BinOp.eval]
          simp only [accVal] at hs
          rwa [UInt64.or_assoc, UInt64.or_comm (y.val E), ← UInt64.or_assoc]

/-- The word the checker takes for some cells is the word of the bytes they stand for. -/
theorem word_spec {E : World} {F : FEnv} {δ : Nat → Int} (hw : WinsOk E F.X.wins δ) {b : Nat → UInt8}
    {cs : List Cell} (hn : cs.length ≤ 8) (h : CellsAre E F.X.wins b 0 cs) :
    Spec E (word F cs) fun r => WordIs (r.val E) b cs.length := by
  have general : Spec E (assemble F 9 cs 0 none 0) fun r => WordIs (r.val E) b cs.length :=
    assemble_spec hw hn 9 cs 0 none 0 (by simp) h fun i hi => by simp [accVal, byteOf_zero]
  unfold word
  split
  · rename_i n rest
    split
    · rename_i hr
      obtain ⟨-, hs⟩ := runLen_spec rest (.nd n 0)
      have bytes : ∀ i, i < rest.length + 1 → byteOf (E.V n) i = b i := fun i hi => by
        have hi' : i < (Cell.nd n 0 :: rest).length := by simpa using hi
        have e := hs i (by omega)
        rw [List.getElem?_eq_getElem hi'] at e
        have := (h i hi').1
        rw [Option.some.inj e] at this
        simp only [Cell.shift, Cell.Is, Nat.zero_add] at this
        exact this.1.symm
      split
      · rename_i h7
        refine Spec.pure fun i hi => ?_
        rw [if_pos (by simp; omega)]
        exact bytes i (by omega)
      · refine (bin_spec _ _ _).mono fun r e i hi => ?_
        rw [e]
        simp only [BinOp.eval, Atom.val]
        rw [byteOf_and _ _ hi, byteOf_maskOf i hi]
        split
        · rw [and_ff]
          exact bytes i (by simpa using ‹i < _›)
        · simp
    · exact general
  · exact general

end Trjitt.Decompile.FissionCert
