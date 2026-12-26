import Trjitt.AxiomGate
import Trjitt.Ir.JoinExplore
import Trjitt.Ir.SlotSpecPrefix
import Trjitt.Ir.DeadStoreAndCopyDce

/-!
# Upper bound of two templates (`Trjitt.Ir.SlotSpec`)

`joinState` merges two template states with their marks into one: a register, a saved register
or a byte that is marked in either, or that differs between the two templates, is marked in the
result. Every actual state related to one of the inputs is related to the result
(`joinState_sound`). The merge exists only when the two templates have the same pc, the same
return addresses and frame pointers, and regions of the same shape.

Memory is compared in place, a word at a time for full chunks.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf

/-! ## 1. Bytes -/

/-- `[o, o + n)` holds the same bytes in both arrays. -/
def chunkEq (a b : ByteArray) (o n : Nat) : Bool := a.extract o (o + n) == b.extract o (o + n)

theorem extract_get! (a : ByteArray) (o e k : Nat) (hk : o + k < e) (he : o + k < a.size) :
    (a.extract o e).get! k = a.get! (o + k) := by
  have h1 : k < (a.extract o e).size := by rw [ByteArray.size_extract]; omega
  have e1 : (a.extract o e).get! k = (a.extract o e)[k] := getElem!_pos (a.extract o e).data k h1
  have e2 : a.get! (o + k) = a[o + k] := getElem!_pos a.data (o + k) he
  rw [e1, e2]
  exact ByteArray.getElem_extract h1

private def rangeEq (a b : ByteArray) (o : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => a.get! (o + n) == b.get! (o + n) && rangeEq a b o n

private theorem rangeEq_iff (a b : ByteArray) (o n : Nat) :
    rangeEq a b o n = true ↔ ∀ k < n, a.get! (o + k) = b.get! (o + k) := by
  induction n with
  | zero => simp [rangeEq]
  | succ n ih =>
    rw [rangeEq, Bool.and_eq_true, beq_iff_eq, ih]
    exact ⟨fun ⟨e, h⟩ k hk => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | rfl
      · exact h k h'
      · exact e, fun h => ⟨h n (by omega), fun k hk => h k (by omega)⟩⟩

private def wordsEq (a b : ByteArray) (o : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let i := o + 8 * n
    FastByteSlab.baReadU64LE a i == FastByteSlab.baReadU64LE b i && wordsEq a b o n

private theorem word_eq_iff (a b : ByteArray) (hs : a.size = b.size) (i : Nat) (hi : i + 8 ≤ a.size) :
    FastByteSlab.baReadU64LE a i = FastByteSlab.baReadU64LE b i ↔
      ∀ j < 8, a.get! (i + j) = b.get! (i + j) := by
  have hb : i + 8 ≤ b.size := by omega
  have hr (x : ByteArray) (h : i + 8 ≤ x.size) :
      FastByteSlab.baReadU64LE x i = readU64LE x i := by
    rw [sbpf_readU64LE_eq_fast, readU64LEFast, ite_eq_left h]
  rw [hr a hi, hr b hb]
  constructor
  · intro e j hj
    have ha := DeadStoreAndCopyDce.writeBytesLE_b8_readU64LE_self a i hi
    rw [e] at ha
    have he := writeBytesLE_get!_same a b hs i .b8 (readU64LE b i) (i + j)
      (.inr (by simp only [bytes_toNat_b8]; omega))
    rwa [ha, DeadStoreAndCopyDce.writeBytesLE_b8_readU64LE_self b i hb] at he
  · exact fun h => readRegionBytes_congr ⟨0, a, false⟩ ⟨0, b, false⟩ .b8 i h

private theorem wordsEq_iff (a b : ByteArray) (hs : a.size = b.size) (o n : Nat)
    (hn : o + 8 * n ≤ a.size) :
    wordsEq a b o n = true ↔ ∀ j < 8 * n, a.get! (o + j) = b.get! (o + j) := by
  induction n with
  | zero => simp [wordsEq]
  | succ n ih =>
    rw [wordsEq, Bool.and_eq_true, beq_iff_eq, word_eq_iff a b hs _ (by omega), ih (by omega)]
    constructor
    · rintro ⟨last, prev⟩ j hj
      by_cases h : j < 8 * n
      · exact prev j h
      · have h' := last (j - 8 * n) (by omega)
        rwa [show o + 8 * n + (j - 8 * n) = o + j by omega] at h'
    · intro h
      exact ⟨fun j hj => by rw [Nat.add_assoc]; exact h _ (by omega), fun j hj => h j (by omega)⟩

/-- Preserve extract's clipping even for unequal arrays and offsets past either end. -/
@[inline] def chunkEqFast (a b : ByteArray) (o n : Nat) : Bool :=
  let len := min n (a.size - o)
  if a.size = b.size ∧ o + n ≤ a.size ∧ n % 8 = 0 then wordsEq a b o (n / 8)
  else len == min n (b.size - o) && rangeEq a b o len

private theorem chunkEqFast_iff (a b : ByteArray) (o n : Nat) :
    chunkEqFast a b o n = true ↔ min n (a.size - o) = min n (b.size - o) ∧
      ∀ k < min n (a.size - o), a.get! (o + k) = b.get! (o + k) := by
  unfold chunkEqFast
  split
  · rename_i h
    rw [wordsEq_iff a b h.1 _ _ (by omega), show 8 * (n / 8) = n by omega,
      Nat.min_eq_left (show n ≤ a.size - o by omega), Nat.min_eq_left (show n ≤ b.size - o by omega)]
    simp
  · rw [Bool.and_eq_true, beq_iff_eq, rangeEq_iff]

@[csimp] theorem chunkEq_eq_fast : chunkEq = chunkEqFast := by
  funext a b o n
  apply Bool.eq_iff_iff.mpr
  rw [chunkEq, beq_iff_eq, chunkEqFast_iff]
  constructor
  · intro h
    have hs := congrArg ByteArray.size h
    simp only [ByteArray.size_extract] at hs
    refine ⟨by omega, fun k hk => ?_⟩
    rw [← extract_get! a o (o + n) k (by omega) (by omega),
        ← extract_get! b o (o + n) k (by omega) (by omega), h]
  · rintro ⟨hs, h⟩
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract, ByteArray.size_extract]; omega
    · intro k ha hb
      rw [ByteArray.size_extract] at ha hb
      rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
      have e := h k (by omega)
      change a.data[o + k]! = b.data[o + k]! at e
      rw [getElem!_pos _ _ (by change o + k < a.size; omega),
          getElem!_pos _ _ (by change o + k < b.size; omega)] at e
      exact e

theorem chunkEq_spec (a b : ByteArray) (o n : Nat) (hsz : a.size = b.size)
    (h : chunkEq a b o n = true) (i : Nat) (h1 : o ≤ i) (h2 : i < o + n) : a.get! i = b.get! i := by
  by_cases hi : i < a.size
  · have he : a.extract o (o + n) = b.extract o (o + n) := by simpa [chunkEq] using h
    obtain ⟨k, rfl⟩ : ∃ k, i = o + k := ⟨i - o, by omega⟩
    rw [← extract_get! a o (o + n) k h2 hi, ← extract_get! b o (o + n) k h2 (by omega), he]
  · rw [get!_oob a i hi, get!_oob b i (by omega)]

/-- Mark the bytes of `[o, o + n)` that are marked in `mb` or differ between `da` and `db`. -/
def joinBytes (da db mb : ByteArray) (o : Nat) : Nat → ByteArray → ByteArray
  | 0, m => m
  | n + 1, m =>
    joinBytes da db mb o n
      (if mb.get! (o + n) != 0 || da.get! (o + n) != db.get! (o + n) then m.set! (o + n) 1 else m)

theorem joinBytes_size (da db mb : ByteArray) (o : Nat) : ∀ (n : Nat) (m : ByteArray),
    (joinBytes da db mb o n m).size = m.size
  | 0, _ => rfl
  | n + 1, m => by
    rw [joinBytes, joinBytes_size da db mb o n]
    split
    · exact ByteArray.size_set! _ _ _
    · rfl

theorem joinBytes_spec (da db mb : ByteArray) (o : Nat) : ∀ (n : Nat) (m : ByteArray) (i : Nat),
    i < m.size → (joinBytes da db mb o n m).get! i = 0 →
    m.get! i = 0 ∧ (o ≤ i → i < o + n → mb.get! i = 0 ∧ da.get! i = db.get! i)
  | 0, m, i, _, h => ⟨h, fun h1 h2 => by omega⟩
  | n + 1, m, i, hi, h => by
    rw [joinBytes] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := joinBytes_spec da db mb o n _ i (by rw [ByteArray.size_set!]; exact hi) h
      rw [get!_set!] at h1
      split at h1
      · cases h1
      · rename_i hne
        refine ⟨h1, fun ha hb => ?_⟩
        by_cases hin : i = o + n
        · subst hin; exact absurd ⟨rfl, hi⟩ hne
        · exact h2 ha (by omega)
    · rename_i hc
      obtain ⟨h1, h2⟩ := joinBytes_spec da db mb o n _ i hi h
      refine ⟨h1, fun ha hb => ?_⟩
      by_cases hin : i = o + n
      · subst hin
        simpa only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] using hc
      · exact h2 ha (by omega)

/-- Bytes compared at a time. -/
def joinChunk : Nat := 512

def joinGo (da db ma mb : ByteArray) : Nat → ByteArray → ByteArray
  | 0, m => m
  | n + 1, m =>
    joinGo da db ma mb n
      (if chunkEq da db (joinChunk * n) joinChunk && chunkEq ma mb (joinChunk * n) joinChunk then m
       else joinBytes da db mb (joinChunk * n) joinChunk m)

theorem joinGo_size (da db ma mb : ByteArray) : ∀ (n : Nat) (m : ByteArray),
    (joinGo da db ma mb n m).size = m.size
  | 0, _ => rfl
  | n + 1, m => by
    rw [joinGo, joinGo_size da db ma mb n]
    split
    · rfl
    · exact joinBytes_size _ _ _ _ _ _

theorem joinGo_spec (da db ma mb : ByteArray) (hd : da.size = db.size) (hm : ma.size = mb.size) :
    ∀ (n : Nat) (m : ByteArray) (i : Nat), i < m.size →
      (∀ j, j < m.size → m.get! j = 0 → ma.get! j = 0) →
      (joinGo da db ma mb n m).get! i = 0 →
      m.get! i = 0 ∧ (i < joinChunk * n → mb.get! i = 0 ∧ da.get! i = db.get! i)
  | 0, m, i, _, _, h => ⟨h, fun h2 => by omega⟩
  | n + 1, m, i, hi, hsub, h => by
    rw [joinGo] at h
    have hmul : joinChunk * (n + 1) = joinChunk * n + joinChunk := Nat.mul_succ _ _
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨h1, h2⟩ := joinGo_spec da db ma mb hd hm n m i hi hsub h
      refine ⟨h1, fun hb => ?_⟩
      by_cases hin : i < joinChunk * n
      · exact h2 hin
      · refine ⟨?_, chunkEq_spec da db _ _ hd hc.1 i (by omega) (by omega)⟩
        rw [← chunkEq_spec ma mb _ _ hm hc.2 i (by omega) (by omega)]
        exact hsub i hi h1
    · have hsz := joinBytes_size da db mb (joinChunk * n) joinChunk m
      obtain ⟨h1, h2⟩ := joinGo_spec da db ma mb hd hm n _ i (by rw [hsz]; exact hi)
        (fun j hj hz => hsub j (by rw [hsz] at hj; exact hj)
          (joinBytes_spec da db mb _ _ m j (by rw [hsz] at hj; exact hj) hz).1) h
      obtain ⟨h3, h4⟩ := joinBytes_spec da db mb _ _ m i hi h1
      refine ⟨h3, fun hb => ?_⟩
      by_cases hin : i < joinChunk * n
      · exact h2 hin
      · exact h4 (by omega) (by omega)

/-- Marks of the merge of two regions with data `da`, `db` and marks `ma`, `mb`. -/
def joinMarks (da db ma mb : ByteArray) : ByteArray :=
  if da == db && ma == mb then ma else joinGo da db ma mb (da.size / joinChunk + 1) ma

theorem joinMarks_size (da db ma mb : ByteArray) : (joinMarks da db ma mb).size = ma.size := by
  unfold joinMarks
  split
  · rfl
  · exact joinGo_size _ _ _ _ _ _

theorem joinMarks_spec (da db ma mb : ByteArray) (hd : da.size = db.size) (hm : ma.size = mb.size)
    (hdm : ma.size = da.size) (i : Nat) (hi : i < da.size)
    (h : (joinMarks da db ma mb).get! i = 0) :
    ma.get! i = 0 ∧ mb.get! i = 0 ∧ da.get! i = db.get! i := by
  unfold joinMarks at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨h, by rw [← hc.2]; exact h, by rw [hc.1]⟩
  · obtain ⟨h1, h2⟩ := joinGo_spec da db ma mb hd hm _ ma i (by omega) (fun _ _ h => h) h
    have hlt : i < joinChunk * (da.size / joinChunk + 1) := by
      have := Nat.lt_mul_div_succ da.size (show 0 < joinChunk by decide)
      omega
    exact ⟨h1, h2 hlt⟩

/-! ## 2. Regions -/

/-- Same base, length and permission. -/
def sameShape (a b : MemRegion) : Bool :=
  a.vaddr == b.vaddr && a.writable == b.writable && a.data.size == b.data.size

theorem RegionRel.join {ma mb : ByteArray} {ta tb : MemRegion} (hs : sameShape ta tb = true)
    (hma : ma.size = ta.data.size) (hmb : mb.size = tb.data.size) :
    (∀ a, RegionRel ma a ta → RegionRel (joinMarks ta.data tb.data ma mb) a ta) ∧
    (∀ a, RegionRel mb a tb → RegionRel (joinMarks ta.data tb.data ma mb) a ta) := by
  simp only [sameShape, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨hv, hw⟩, hz⟩ := hs
  have key := joinMarks_spec ta.data tb.data ma mb hz (by omega) hma
  refine ⟨fun a h => ⟨h.vaddr, h.writable, h.size, by rw [joinMarks_size]; exact hma,
    fun i hi hm => h.bytes i hi (key i hi hm).1⟩, fun a h => ⟨h.vaddr.trans hv.symm,
    h.writable.trans hw.symm, h.size.trans hz.symm, by rw [joinMarks_size]; exact hma,
    fun i hi hm => ?_⟩⟩
  obtain ⟨_, h2, h3⟩ := key i hi hm
  rw [h.bytes i (by omega) h2, h3]

/-! ## 3. Registers and call stacks -/

/-- Mark register `i < n` when it is marked in `mb` or differs. -/
def joinRegs (ra rb : Array UInt64) (mb : ByteArray) : Nat → ByteArray → ByteArray
  | 0, m => m
  | n + 1, m =>
    joinRegs ra rb mb n (if mb.get! n != 0 || ra[n]! != rb[n]! then m.set! n 1 else m)

theorem joinRegs_size (ra rb : Array UInt64) (mb : ByteArray) : ∀ (n : Nat) (m : ByteArray),
    (joinRegs ra rb mb n m).size = m.size
  | 0, _ => rfl
  | n + 1, m => by
    rw [joinRegs, joinRegs_size ra rb mb n]
    split
    · exact ByteArray.size_set! _ _ _
    · rfl

theorem joinRegs_spec (ra rb : Array UInt64) (mb : ByteArray) : ∀ (n : Nat) (m : ByteArray) (i : Nat),
    i < m.size → (joinRegs ra rb mb n m).get! i = 0 →
    m.get! i = 0 ∧ (i < n → mb.get! i = 0 ∧ ra[i]! = rb[i]!)
  | 0, m, i, _, h => ⟨h, fun h2 => by omega⟩
  | n + 1, m, i, hi, h => by
    rw [joinRegs] at h
    split at h
    · obtain ⟨h1, h2⟩ := joinRegs_spec ra rb mb n _ i (by rw [ByteArray.size_set!]; exact hi) h
      rw [get!_set!] at h1
      split at h1
      · cases h1
      · rename_i hne
        refine ⟨h1, fun hb => ?_⟩
        by_cases hin : i = n
        · subst hin; exact absurd ⟨rfl, hi⟩ hne
        · exact h2 (by omega)
    · rename_i hc
      obtain ⟨h1, h2⟩ := joinRegs_spec ra rb mb n _ i hi h
      refine ⟨h1, fun hb => ?_⟩
      by_cases hin : i = n
      · subst hin
        simpa only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] using hc
      · exact h2 (by omega)

theorem RegsRel.join {Ta Tb : Marks} {ta tb : Array UInt64} (T : Marks) (ha : ta.size = 11)
    (hb : tb.size = 11) (hma : Ta.regs.size = 16)
    (hT : T.regs = joinRegs ta tb Tb.regs 11 Ta.regs) :
    (∀ a, RegsRel Ta a ta → RegsRel T a ta) ∧ (∀ a, RegsRel Tb a tb → RegsRel T a ta) := by
  have hsz : 11 ≤ T.regs.size := by rw [hT, joinRegs_size, hma]; decide
  have hreg : ∀ (U : Marks) (r : Reg), U.reg r = false ↔ U.regs.get! r.toNat = 0 := by
    intro U r; simp [Marks.reg]
  have key : ∀ r : Reg, T.reg r = false → r.toNat < 11 →
      Ta.reg r = false ∧ Tb.reg r = false ∧ ta[r.toNat]! = tb[r.toNat]! := by
    intro r hr hlt
    rw [hreg, hT] at hr
    obtain ⟨h1, h2⟩ := joinRegs_spec ta tb Tb.regs 11 Ta.regs r.toNat (by omega) hr
    exact ⟨(hreg _ _).mpr h1, (hreg _ _).mpr (h2 hlt).1, (h2 hlt).2⟩
  have hout : ∀ (a : Array UInt64) (r : Reg), a.size = 11 → ¬ r.toNat < 11 →
      a[r.toNat]! = ta[r.toNat]! := by
    intro a r h hge
    rw [getElem!_neg a r.toNat (by omega), getElem!_neg ta r.toNat (by omega)]
  refine ⟨fun a h => ⟨h.size, h.wf, hsz, fun r hr => ?_⟩,
    fun a h => ⟨by rw [h.size, ha, hb], by omega, hsz, fun r hr => ?_⟩⟩
  · by_cases hlt : r.toNat < 11
    · exact h.vals r (key r hr hlt).1
    · exact hout a r (by rw [h.size]; exact ha) hlt
  · by_cases hlt : r.toNat < 11
    · obtain ⟨_, h2, h3⟩ := key r hr hlt
      rw [h.vals r h2, h3]
    · exact hout a r (by rw [h.size]; exact hb) hlt

def joinFMark (ma mb : FMark) (a b : CallFrame) : FMark :=
  { m6 := ma.m6 || mb.m6 || a.savedR6 != b.savedR6
    m7 := ma.m7 || mb.m7 || a.savedR7 != b.savedR7
    m8 := ma.m8 || mb.m8 || a.savedR8 != b.savedR8
    m9 := ma.m9 || mb.m9 || a.savedR9 != b.savedR9 }

theorem FrameRel.join {ma mb : FMark} {ta tb : CallFrame} (hr : ta.returnPc = tb.returnPc)
    (h10 : ta.savedR10 = tb.savedR10) :
    (∀ a, FrameRel ma a ta → FrameRel (joinFMark ma mb ta tb) a ta) ∧
    (∀ a, FrameRel mb a tb → FrameRel (joinFMark ma mb ta tb) a ta) := by
  have key : ∀ (x y : Bool) (u v : UInt64), (x || y || u != v) = false →
      x = false ∧ y = false ∧ u = v := by
    intro x y u v h
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  refine ⟨fun a h => ⟨h.ret, h.r10, fun e => h.r6 (key _ _ _ _ e).1, fun e => h.r7 (key _ _ _ _ e).1,
    fun e => h.r8 (key _ _ _ _ e).1, fun e => h.r9 (key _ _ _ _ e).1⟩,
    fun a h => ⟨h.ret.trans hr.symm, h.r10.trans h10.symm, fun e => ?_, fun e => ?_, fun e => ?_,
      fun e => ?_⟩⟩ <;> obtain ⟨_, h2, h3⟩ := key _ _ _ _ e
  · rw [h.r6 h2, h3]
  · rw [h.r7 h2, h3]
  · rw [h.r8 h2, h3]
  · rw [h.r9 h2, h3]

/-- Merge the marks of the first `n` frames; fails when a return address or a saved frame
    pointer differs. -/
def joinFrames (ma mb : Array FMark) (a b : Array CallFrame) : Nat → Option (Array FMark)
  | 0 => some #[]
  | n + 1 =>
    if a[n]!.returnPc == b[n]!.returnPc && a[n]!.savedR10 == b[n]!.savedR10 then
      match joinFrames ma mb a b n with
      | none => none
      | some m => some (m.push (joinFMark ma[n]! mb[n]! a[n]! b[n]!))
    else none

theorem joinFrames_spec (ma mb : Array FMark) (a b : Array CallFrame) :
    ∀ (n : Nat) (m : Array FMark), joinFrames ma mb a b n = some m →
      m.size = n ∧ ∀ i, i < n → a[i]!.returnPc = b[i]!.returnPc ∧ a[i]!.savedR10 = b[i]!.savedR10 ∧
        m[i]! = joinFMark ma[i]! mb[i]! a[i]! b[i]!
  | 0, m, h => by injection h with h; subst h; exact ⟨rfl, fun i hi => by omega⟩
  | n + 1, m, h => by
    simp only [joinFrames] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      split at h
      · cases h
      · rename_i m' hm'
        injection h with h; subst h
        obtain ⟨hs, hi'⟩ := joinFrames_spec ma mb a b n m' hm'
        refine ⟨by rw [Array.size_push, hs], fun i hi => ?_⟩
        by_cases hlt : i < n
        · obtain ⟨h1, h2, h3⟩ := hi' i hlt
          exact ⟨h1, h2, by rw [getElem!_push_lt _ _ _ (by rw [hs]; exact hlt)]; exact h3⟩
        · have : i = n := by omega
          subst this
          refine ⟨hc.1, hc.2, ?_⟩
          have := getElem!_push_eq m' (joinFMark ma[i]! mb[i]! a[i]! b[i]!)
          rw [hs] at this; exact this
    · cases h

theorem FramesRel.join {ma mb m : Array FMark} {ta tb : Array CallFrame} (hs : ta.size = tb.size)
    (h : joinFrames ma mb ta tb ta.size = some m) :
    (∀ a, FramesRel ma a ta → FramesRel m a ta) ∧ (∀ a, FramesRel mb a tb → FramesRel m a ta) := by
  obtain ⟨hsz, hi⟩ := joinFrames_spec ma mb ta tb _ _ h
  refine ⟨fun a h => ⟨h.size, hsz, fun i hlt => ?_⟩,
    fun a h => ⟨h.size.trans hs.symm, hsz, fun i hlt => ?_⟩⟩ <;> obtain ⟨h1, h2, h3⟩ := hi i hlt <;>
    rw [h3]
  · exact (FrameRel.join h1 h2).1 _ (h.rel i hlt)
  · exact (FrameRel.join h1 h2).2 _ (h.rel i (by omega))

/-! ## 4. States -/

/-- `.rodata` is the same region. -/
def sameRegion (a b : MemRegion) : Bool :=
  a.vaddr == b.vaddr && a.writable == b.writable && a.data == b.data

theorem sameRegion_eq {a b : MemRegion} (h : sameRegion a b = true) : a = b := by
  obtain ⟨va, da, wa⟩ := a
  obtain ⟨vb, db, wb⟩ := b
  simp only [sameRegion, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  subst h1; subst h2; subst h3; rfl

/-- All external subregions `[0, n)` match in shape and marker sizes. -/
def extShapesOk (ea eb : Array MemRegion) (ma mb : Array ByteArray) : Nat → Bool
  | 0 => true
  | n + 1 =>
    sameShape ea[n]! eb[n]! && decide ((ma[n]!).size = (ea[n]!).data.size) &&
      decide ((mb[n]!).size = (eb[n]!).data.size) && extShapesOk ea eb ma mb n

theorem extShapesOk_spec (ea eb : Array MemRegion) (ma mb : Array ByteArray) :
    ∀ n, extShapesOk ea eb ma mb n = true → ∀ i, i < n →
      sameShape ea[i]! eb[i]! = true ∧ (ma[i]!).size = (ea[i]!).data.size ∧
        (mb[i]!).size = (eb[i]!).data.size
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [extShapesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    by_cases hin : i = n
    · subst hin; exact ⟨h1, h2, h3⟩
    · exact extShapesOk_spec ea eb ma mb n h4 i (by omega)

/-- Merged marker arrays of the first `n` external subregions. -/
def joinExtMarks (ea eb : Array MemRegion) (ma mb : Array ByteArray) : Nat → Array ByteArray
  | 0 => #[]
  | n + 1 =>
    (joinExtMarks ea eb ma mb n).push
      (joinMarks (ea[n]!).data (eb[n]!).data (ma[n]!) (mb[n]!))

theorem joinExtMarks_size (ea eb : Array MemRegion) (ma mb : Array ByteArray) :
    ∀ n, (joinExtMarks ea eb ma mb n).size = n
  | 0 => rfl
  | n + 1 => by rw [joinExtMarks, Array.size_push, joinExtMarks_size ea eb ma mb n]

theorem joinExtMarks_get! (ea eb : Array MemRegion) (ma mb : Array ByteArray) :
    ∀ n i, i < n →
      (joinExtMarks ea eb ma mb n)[i]! =
        joinMarks (ea[i]!).data (eb[i]!).data (ma[i]!) (mb[i]!)
  | 0, i, hi => by omega
  | n + 1, i, hi => by
    rw [joinExtMarks]
    by_cases hlt : i < n
    · rw [getElem!_push_lt _ _ _ (by rw [joinExtMarks_size]; exact hlt)]
      exact joinExtMarks_get! ea eb ma mb n i hlt
    · have hin : i = n := by omega
      subst hin
      have := getElem!_push_eq (joinExtMarks ea eb ma mb i)
        (joinMarks (ea[i]!).data (eb[i]!).data (ma[i]!) (mb[i]!))
      rwa [joinExtMarks_size] at this

/-- The merge of two template states: the first template, with everything marked that is
    marked in either or differs. -/
def joinState (ta : VmState) (Ta : Marks) (tb : VmState) (Tb : Marks) : Option (VmState × Marks) :=
  if ta.pc = tb.pc ∧ ta.regs.size = 11 ∧ tb.regs.size = 11 ∧ ta.frames.size = tb.frames.size ∧
      Ta.regs.size = 16 ∧
      sameShape ta.mem.stack tb.mem.stack ∧ sameShape ta.mem.input tb.mem.input ∧
      sameShape ta.mem.heap tb.mem.heap ∧ sameRegion ta.mem.rodata tb.mem.rodata ∧
      Ta.stack.size = ta.mem.stack.data.size ∧ Tb.stack.size = tb.mem.stack.data.size ∧
      Ta.input.size = ta.mem.input.data.size ∧ Tb.input.size = tb.mem.input.data.size ∧
      Ta.heap.size = ta.mem.heap.data.size ∧ Tb.heap.size = tb.mem.heap.data.size ∧
      ta.mem.extRegions.size = tb.mem.extRegions.size ∧
      Ta.ext.size = ta.mem.extRegions.size ∧ Tb.ext.size = tb.mem.extRegions.size ∧
      extShapesOk ta.mem.extRegions tb.mem.extRegions Ta.ext Tb.ext ta.mem.extRegions.size = true then
    match joinFrames Ta.fm Tb.fm ta.frames tb.frames ta.frames.size with
    | none => none
    | some fm =>
      some (ta,
        { regs := joinRegs ta.regs tb.regs Tb.regs 11 Ta.regs
          stack := joinMarks ta.mem.stack.data tb.mem.stack.data Ta.stack Tb.stack
          heap := joinMarks ta.mem.heap.data tb.mem.heap.data Ta.heap Tb.heap
          input := joinMarks ta.mem.input.data tb.mem.input.data Ta.input Tb.input
          fm
          ext := joinExtMarks ta.mem.extRegions tb.mem.extRegions Ta.ext Tb.ext ta.mem.extRegions.size })
  else none

/-- **The merge is an upper bound.** -/
theorem joinState_sound {ta tb t : VmState} {Ta Tb T : Marks}
    (h : joinState ta Ta tb Tb = some (t, T)) :
    (∀ s, PrefixRel Ta s ta → PrefixRel T s t) ∧ (∀ s, PrefixRel Tb s tb → PrefixRel T s t) := by
  unfold joinState at h
  split at h
  rotate_left
  · cases h
  rename_i hc
  obtain ⟨hpc, hra, hrb, hfs, hmr, hst, hin, hhp, hro, hs1, hs2, hi1, hi2, hh1, hh2,
    hextSz, -, -, hextOk⟩ := hc
  split at h
  · cases h
  rename_i fm hfm
  injection h with h; injection h with h1 h2; subst h1; subst h2
  obtain ⟨fa, fb⟩ := FramesRel.join hfs hfm
  obtain ⟨ra, rb⟩ := RegsRel.join (Ta := Ta) (Tb := Tb)
    { regs := joinRegs ta.regs tb.regs Tb.regs 11 Ta.regs
      stack := joinMarks ta.mem.stack.data tb.mem.stack.data Ta.stack Tb.stack
      heap := joinMarks ta.mem.heap.data tb.mem.heap.data Ta.heap Tb.heap
      input := joinMarks ta.mem.input.data tb.mem.input.data Ta.input Tb.input
      fm := fm
      ext := joinExtMarks ta.mem.extRegions tb.mem.extRegions Ta.ext Tb.ext ta.mem.extRegions.size }
    hra hrb hmr rfl
  obtain ⟨sa, sb⟩ := RegionRel.join hst hs1 hs2
  obtain ⟨ia, ib⟩ := RegionRel.join hin hi1 hi2
  obtain ⟨ha, hb⟩ := RegionRel.join hhp hh1 hh2
  have hextSpec := extShapesOk_spec ta.mem.extRegions tb.mem.extRegions Ta.ext Tb.ext
    ta.mem.extRegions.size hextOk
  refine ⟨fun s hr => ⟨hr.pc, fa _ hr.frames, ra _ hr.regs, ⟨sa _ hr.mem.stack, ia _ hr.mem.input,
    ha _ hr.mem.heap, hr.mem.rodata, hr.mem.extSize, joinExtMarks_size _ _ _ _ _, fun i hi => ?_⟩⟩,
    fun s hr => ⟨hr.pc.trans hpc.symm, fb _ hr.frames, rb _ hr.regs, ⟨sb _ hr.mem.stack,
      ib _ hr.mem.input, hb _ hr.mem.heap, ?_, hr.mem.extSize.trans hextSz.symm,
      joinExtMarks_size _ _ _ _ _, fun i hi => ?_⟩⟩⟩
  · show RegionRel ((joinExtMarks _ _ _ _ _)[i]!) _ _
    rw [joinExtMarks_get! _ _ _ _ _ i hi]
    obtain ⟨hsh, he1, he2⟩ := hextSpec i hi
    exact (RegionRel.join hsh he1 he2).1 _ (hr.mem.ext i hi)
  · rw [sameRegion_eq hro]; exact hr.mem.rodata
  · show RegionRel ((joinExtMarks _ _ _ _ _)[i]!) _ _
    rw [joinExtMarks_get! _ _ _ _ _ i hi]
    obtain ⟨hsh, he1, he2⟩ := hextSpec i hi
    exact (RegionRel.join hsh he1 he2).2 _ (hr.mem.ext i (by rw [← hextSz]; exact hi))

/-! ## 5. Control flow of one slot (untrusted, for `JoinExplore`) -/

def regBit (r : Reg) : UInt16 := (1 : UInt16) <<< r.toUInt16

/-- Register usage of a slot, for liveness: calls read `r1..r5` and clobber `r0..r5`. -/
def opUses : IrOpView → UInt16
  | .alu64Imm op d _ | .alu32Imm op d _ => if isMovOp op then 0 else regBit d
  | .alu64Reg op d s | .alu32Reg op d s =>
    (if isMovOp op then 0 else regBit d) ||| regBit s
  | .endian _ d | .stImm _ d _ _ | .jcc64Imm _ d _ _ | .jcc32Imm _ d _ _ => regBit d
  | .ldx _ _ s _ => regBit s
  | .stx _ d s _ | .jcc64Reg _ d s _ | .jcc32Reg _ d s _ => regBit d ||| regBit s
  | .callImm _ | .callSyscall _ => 0x3e
  | .callReg r => 0x3e ||| regBit r
  | .exit => 1
  | _ => 0

def opDefs : IrOpView → UInt16
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .alu64Reg _ d _ | .alu32Reg _ d _ | .endian _ d | .lddw d _
  | .ldx _ d _ _ => regBit d
  | .callImm _ | .callSyscall _ | .callReg _ => 0x3f
  | _ => 0

def opSuccs (pc : Nat) : IrOpView → List Nat
  | .ja off => [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    [pc + 1, jumpTargetPc pc off]
  | .exit | .empty => []
  | .lddw _ _ => [pc + 2]
  | _ => [pc + 1]

/-! ## 6. Precision lost by a merge (untrusted) -/

/-- The value lies in the address range of the guest regions. -/
@[inline] def looksLikePtr (v : UInt64) : Bool := v ≥ 0x100000000 && v < 0x500000000

/-- Weight of merging one 8-byte value: losing an address is dear, losing a known scalar is
    cheap, a value unknown on both sides loses nothing. -/
def wordCost (known known' : Bool) (v v' : UInt64) : Nat :=
  if known && known' then
    if v == v' then 0 else if looksLikePtr v || looksLikePtr v' then 100 else 2
  else if known then (if looksLikePtr v then 100 else 1)
  else if known' then (if looksLikePtr v' then 100 else 1)
  else 0

def wordsCost (da db ma mb : ByteArray) (o lim : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
    if s ≥ lim then s
    else
      let k := o + 8 * n
      wordsCost da db ma mb o lim n
        (s + wordCost (readU64LE ma k == 0) (readU64LE mb k == 0) (readU64LE da k) (readU64LE db k))

def bytesCost (da db ma mb : ByteArray) (lim : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
    if s ≥ lim then s
    else
      let o := joinChunk * n
      bytesCost da db ma mb lim n
        (if chunkEq da db o joinChunk && chunkEq ma mb o joinChunk then s
         else wordsCost da db ma mb o lim (joinChunk / 8) s)

/-- Cost of merging the first `len` bytes of a region. -/
def regionCost (da db ma mb : ByteArray) (len lim s : Nat) : Nat :=
  if da == db && ma == mb then s
  else bytesCost da db ma mb lim ((min len da.size + joinChunk - 1) / joinChunk) s

def regsCost (live : UInt16) (ta tb : VmState) (Ta Tb : Marks) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
    let r := n.toUInt8
    regsCost live ta tb Ta Tb n
      (if live &&& ((1 : UInt16) <<< n.toUInt16) == 0 then s
       else s + wordCost (!Ta.reg r) (!Tb.reg r) (ta.getReg r) (tb.getReg r))

def framesCost (ta tb : Array CallFrame) (ma mb : Array FMark) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
    let a := ta[n]!; let b := tb[n]!; let x := ma[n]!; let y := mb[n]!
    framesCost ta tb ma mb n
      (s + wordCost (!x.m6) (!y.m6) a.savedR6 b.savedR6 + wordCost (!x.m7) (!y.m7) a.savedR7 b.savedR7 +
        wordCost (!x.m8) (!y.m8) a.savedR8 b.savedR8 + wordCost (!x.m9) (!y.m9) a.savedR9 b.savedR9)

def extRegionsCost (ea eb : Array MemRegion) (ma mb : Array ByteArray) (lim : Nat) :
    Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
    if s ≥ lim then s
    else
      let da := (ea[n]!).data
      extRegionsCost ea eb ma mb lim n (regionCost da (eb[n]!).data (ma[n]!) (mb[n]!) da.size lim s)

/-- Cost of merging two templates. Dead registers and the stack above the current frame do not
    count. -/
def joinCost (live : UInt16) (ta : VmState) (Ta : Marks) (tb : VmState) (Tb : Marks) (lim : Nat) :
    Nat :=
  let s := regsCost live ta tb Ta Tb 10 0
  let s := framesCost ta.frames tb.frames Ta.fm Tb.fm ta.frames.size s
  if s ≥ lim then s
  else
    let top := (ta.getReg 10 - ta.mem.stack.vaddr).toNat
    let s := regionCost ta.mem.heap.data tb.mem.heap.data Ta.heap Tb.heap ta.mem.heap.data.size lim s
    let s := regionCost ta.mem.stack.data tb.mem.stack.data Ta.stack Tb.stack top lim s
    let s := regionCost ta.mem.input.data tb.mem.input.data Ta.input Tb.input ta.mem.input.data.size lim s
    extRegionsCost ta.mem.extRegions tb.mem.extRegions Ta.ext Tb.ext lim ta.mem.extRegions.size s

#trjitt_verify_axioms joinMarks_spec
#trjitt_verify_axioms joinState_sound

theorem joinState_ext_size {ta tb t : VmState} {Ta Tb T : Marks}
    (h : joinState ta Ta tb Tb = some (t, T)) :
    t = ta ∧ ta.mem.extRegions.size = tb.mem.extRegions.size := by
  unfold joinState at h
  split at h
  rotate_left
  · cases h
  rename_i hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hextSz, _, _, _⟩ := hc
  split at h
  · cases h
  · injection h with h; injection h with h1 _; exact ⟨h1.symm, hextSz⟩

end Trjitt.Ir.SlotSpec
