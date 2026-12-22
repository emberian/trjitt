import Trjitt.AxiomGate
import Trjitt.Ir.SlotSpecMem
import Trjitt.SvmSyscalls

/-!
# Byte layout of the Solana input serializer

`Trjitt.SvmSyscalls.serializeSolanaInputWithSlack` builds the instruction input buffer with two
imperative passes. This file gives the buffer a closed specification (`specSize`, `specByte`,
`acctOff`) and proves the serializer meets it at every byte position (`serialize_size`,
`serialize_get!`, `serialize_ixVaddr`), with field-level corollaries, read-back lemmas through
`Trjitt.Sbpf.readU64LE`, and a congruence theorem relating the buffers of two inputs of the
same shape.
-/

namespace Trjitt.Analysis

open Trjitt
open Trjitt.SvmSyscalls (SolanaAccountInput rentOffset serializeSolanaInputWithSlack
  serializeSolanaInput blitBytesSlice)
open Trjitt.Ir.SlotSpec (get!_set! get!_oob)

/-! ## 1. Byte lemmas for the writers -/

private theorem ite_pos' {c : Prop} [Decidable c] {α : Sort _} (hc : c) (a b : α) :
    (if c then a else b) = a := by
  simp only [hc, ↓reduceIte]

private theorem ite_neg' {c : Prop} [Decidable c] {α : Sort _} (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  simp only [hc, ↓reduceIte]

/-- Byte `k` of the little-endian encoding of `v`. -/
def leByte (v : UInt64) (k : Nat) : UInt8 := (v >>> (8 * k).toUInt64).toUInt8

private theorem and_255 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

private theorem leByte_w0 (v : UInt64) : (v.toUInt32 &&& 0xFF).toUInt8 = leByte v 0 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, and_255]

private theorem leByte_w1 (v : UInt64) : ((v.toUInt32 >>> 8) &&& 0xFF).toUInt8 = leByte v 1 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, Nat.shiftRight_eq_div_pow, and_255]
  omega

private theorem leByte_w2 (v : UInt64) : ((v.toUInt32 >>> 16) &&& 0xFF).toUInt8 = leByte v 2 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, Nat.shiftRight_eq_div_pow, and_255]
  omega

private theorem leByte_w3 (v : UInt64) : ((v.toUInt32 >>> 24) &&& 0xFF).toUInt8 = leByte v 3 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, Nat.shiftRight_eq_div_pow, and_255]
  omega

private theorem leByte_w4 (v : UInt64) : ((v >>> 32).toUInt32 &&& 0xFF).toUInt8 = leByte v 4 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, Nat.shiftRight_eq_div_pow, and_255]

private theorem leByte_w5 (v : UInt64) :
    (((v >>> 32).toUInt32 >>> 8) &&& 0xFF).toUInt8 = leByte v 5 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, Nat.shiftRight_eq_div_pow, and_255]
  omega

private theorem leByte_w6 (v : UInt64) :
    (((v >>> 32).toUInt32 >>> 16) &&& 0xFF).toUInt8 = leByte v 6 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, Nat.shiftRight_eq_div_pow, and_255]
  omega

private theorem leByte_w7 (v : UInt64) :
    (((v >>> 32).toUInt32 >>> 24) &&& 0xFF).toUInt8 = leByte v 7 := by
  apply UInt8.toNat_inj.mp
  simp [leByte, Nat.shiftRight_eq_div_pow, and_255]
  omega

/-- Every byte of the encoding of `u64::MAX` is `0xFF`. -/
theorem leByte_max (k : Nat) (hk : k < 8) : leByte 0xFFFFFFFFFFFFFFFF k = 0xFF := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- `writeU64LE` stores the eight little-endian bytes of `v` at the in-bounds positions of
`[off, off + 8)` and leaves every other byte alone. -/
theorem writeU64LE_get! (b : ByteArray) (off : Nat) (v : UInt64) (j : Nat) :
    (ElfReloc.writeU64LE b off v).get! j =
      if off ≤ j ∧ j < off + 8 ∧ j < b.size then leByte v (j - off) else b.get! j := by
  unfold ElfReloc.writeU64LE ElfReloc.writeU32LE
  simp only [get!_set!, ByteArray.size_set!]
  by_cases h : off ≤ j ∧ j < off + 8 ∧ j < b.size
  · rcases (by omega : j = off ∨ j = off + 1 ∨ j = off + 2 ∨ j = off + 3 ∨ j = off + 4 ∨
        j = off + 5 ∨ j = off + 6 ∨ j = off + 7) with
      e | e | e | e | e | e | e | e <;> subst e
    · simp (disch := omega) only [ite_pos', ite_neg', true_and, leByte_w0, Nat.sub_self]
    · simp (disch := omega) only [ite_pos', ite_neg', true_and, leByte_w1, Nat.add_sub_cancel_left]
    · simp (disch := omega) only [ite_pos', ite_neg', true_and, leByte_w2, Nat.add_sub_cancel_left]
    · simp (disch := omega) only [ite_pos', ite_neg', true_and, leByte_w3, Nat.add_sub_cancel_left]
    · simp (disch := omega) only [ite_pos', ite_neg', true_and, leByte_w4, Nat.add_sub_cancel_left]
    · simp (disch := omega) only [ite_pos', ite_neg', true_and, leByte_w5, Nat.add_sub_cancel_left]
    · simp (disch := omega) only [ite_pos', ite_neg', true_and, leByte_w6, Nat.add_sub_cancel_left]
    · simp (disch := omega) only [ite_pos', true_and, leByte_w7, Nat.add_sub_cancel_left]
  · simp (disch := omega) only [ite_neg']

/-- An in-bounds `blitBytesSlice` from source offset `0` copies `len` bytes; an out-of-bounds
one is the identity. -/
theorem blitBytesSlice_get! (dst : ByteArray) (dOff : Nat) (src : ByteArray) (len j : Nat) :
    (blitBytesSlice dst dOff src 0 len).get! j =
      if dOff ≤ j ∧ j < dOff + len ∧ len ≤ src.size ∧ dOff + len ≤ dst.size then
        src.get! (j - dOff)
      else dst.get! j := by
  unfold SvmSyscalls.blitBytesSlice
  by_cases hc : len ≤ src.size ∧ dOff + len ≤ dst.size
  · have hc' : (0 + len ≤ src.size && dOff + len ≤ dst.size) = true := by
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq]; exact hc
    rw [ite_pos' hc']
    have hsrc : src.data.size = src.size := rfl
    have hdst : dst.data.size = dst.size := rfl
    show (dst.data.extract 0 dOff ++ src.data.extract 0 (0 + len) ++
             dst.data.extract (dOff + min len (src.data.size - 0)))[j]! = _
    have e1 : min dOff dst.size = dOff := by omega
    have e2 : min len src.size = len := by omega
    by_cases h1 : j < dOff
    · rw [ite_neg' (by omega)]
      show _ = dst.data[j]!
      simp only [getElem!_def, Array.getElem?_append, Array.getElem?_extract, Array.size_append,
        Array.size_extract, hsrc, hdst, e1, e2, Nat.sub_zero, Nat.zero_add]
      rw [ite_pos' (by omega), ite_pos' h1, ite_pos' h1]
    · by_cases h2 : j < dOff + len
      · rw [ite_pos' ⟨by omega, h2, hc.1, hc.2⟩]
        show _ = src.data[j - dOff]!
        simp only [getElem!_def, Array.getElem?_append, Array.getElem?_extract, Array.size_append,
          Array.size_extract, hsrc, hdst, e1, e2, Nat.sub_zero, Nat.zero_add]
        rw [ite_pos' (by omega), ite_neg' h1, ite_pos' (by omega)]
      · rw [ite_neg' (by omega)]
        show _ = dst.data[j]!
        simp only [getElem!_def, Array.getElem?_append, Array.getElem?_extract, Array.size_append,
          Array.size_extract, hsrc, hdst, e1, e2, Nat.sub_zero, Nat.zero_add, Nat.min_self]
        rw [ite_neg' (by omega)]
        by_cases h3 : j < dst.size
        · rw [ite_pos' (by omega), show dOff + len + (j - (dOff + len)) = j from by omega]
        · rw [ite_neg' (by omega), Array.getElem?_eq_none (by omega)]
  · have hc' : ¬ (0 + len ≤ src.size && dOff + len ≤ dst.size) = true := by
      simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq]; exact hc
    rw [ite_neg' hc', ite_neg' (by omega)]

/-- The serializer's guarded copy: `blitBytesSlice` when `len > 0`. -/
def blitNZ (dst : ByteArray) (off : Nat) (src : ByteArray) (len : Nat) : ByteArray :=
  if len > 0 then blitBytesSlice dst off src 0 len else dst

theorem blitNZ_size (dst : ByteArray) (off : Nat) (src : ByteArray) (len : Nat) :
    (blitNZ dst off src len).size = dst.size := by
  unfold blitNZ
  split
  · exact SvmSyscalls.blitBytesSlice_size dst off src 0 len
  · rfl

theorem blitNZ_get! (dst : ByteArray) (off : Nat) (src : ByteArray) (len j : Nat) :
    (blitNZ dst off src len).get! j =
      if off ≤ j ∧ j < off + len ∧ len ≤ src.size ∧ off + len ≤ dst.size then src.get! (j - off)
      else dst.get! j := by
  unfold blitNZ
  split
  · exact blitBytesSlice_get! dst off src len j
  · rw [ite_neg' (by omega)]

theorem zeroByteArray_get! (n i : Nat) : (ElfReloc.zeroByteArray n).get! i = 0 := by
  have push : ∀ (k : Nat) (buf : ByteArray), (∀ j, buf.get! j = 0) →
      ∀ j, (ElfReloc.pushZeroBytes k buf).get! j = 0 := by
    intro k
    induction k with
    | zero => intro buf h j; exact h j
    | succ k ih =>
      intro buf h j
      unfold ElfReloc.pushZeroBytes
      apply ih
      intro j
      show (buf.data.push 0)[j]! = 0
      have hb : buf.data[j]! = 0 := h j
      rw [getElem!_def] at hb ⊢
      rw [Array.getElem?_push]
      by_cases hj : j = buf.data.size
      · rw [ite_pos' hj]
      · rw [ite_neg' hj]; exact hb
  unfold ElfReloc.zeroByteArray
  exact push n _ (fun j => get!_oob _ j (by
    have : (ByteArray.emptyWithCapacity n).size = 0 := rfl
    omega)) i

/-- Eight bytes that spell the little-endian encoding of `v` read back as `v`. -/
theorem readU64LE_of_leBytes (b : ByteArray) (i : Nat) (v : UInt64)
    (h : ∀ k, k < 8 → b.get! (i + k) = leByte v k) : Sbpf.readU64LE b i = v := by
  have hb := ElfReloc.readU64LE_writeU64LE_self (ElfReloc.zeroByteArray 8) 0 v
    (by rw [ElfReloc.zeroByteArray_size]; omega)
  have hw : ∀ k, k < 8 →
      (ElfReloc.writeU64LE (ElfReloc.zeroByteArray 8) 0 v).get! k = leByte v k := by
    intro k hk
    rw [writeU64LE_get!, ite_pos' (by rw [ElfReloc.zeroByteArray_size]; omega), Nat.sub_zero]
  have h0 := h 0 (by omega)
  rw [Nat.add_zero] at h0
  calc Sbpf.readU64LE b i
      = ElfReloc.readU64LE (ElfReloc.writeU64LE (ElfReloc.zeroByteArray 8) 0 v) 0 := by
        unfold Sbpf.readU64LE Sbpf.readU32LE ElfReloc.readU64LE ElfReloc.readU32LE
        simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
        rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
          h 6 (by omega), h 7 (by omega), hw 0 (by omega), hw 1 (by omega), hw 2 (by omega),
          hw 3 (by omega), hw 4 (by omega), hw 5 (by omega), hw 6 (by omega), hw 7 (by omega)]
    _ = v := hb

/-! ## 2. The serializer as two iterated pure steps -/

/-- `iterRange g k s` applies `g 0`, ..., `g (k - 1)` in order, starting from `s`. -/
def iterRange {β : Type} (g : Nat → β → β) : Nat → β → β
  | 0, s => s
  | k + 1, s => g k (iterRange g k s)

private theorem forIn_range'_yield {β : Type} (g : Nat → β → β)
    (f : Nat → β → Id (ForInStep β)) :
    ∀ (m a : Nat) (s : β), (∀ i s, a ≤ i → i < a + m → f i s = pure (ForInStep.yield (g i s))) →
      (forIn (List.range' a m 1) s f : Id β) =
        pure ((List.range' a m 1).foldl (fun s i => g i s) s)
  | 0, _, _, _ => rfl
  | m + 1, a, s, h => by
    rw [List.range'_succ, List.forIn_cons, h a s (Nat.le_refl _) (by omega)]
    simp only [pure_bind, List.foldl_cons]
    exact forIn_range'_yield g f m (a + 1) _ (fun i s h1 h2 => h i s (by omega) (by omega))

private theorem foldl_range'_eq_iter {β : Type} (g : Nat → β → β) :
    ∀ (k : Nat) (s : β), (List.range' 0 k 1).foldl (fun s i => g i s) s = iterRange g k s
  | 0, _ => rfl
  | k + 1, s => by
    rw [List.range'_concat, List.foldl_append, foldl_range'_eq_iter g k s]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul, iterRange]

/-- A `for i in [0:n]` loop in `Id` whose body always continues is `iterRange` of its step function. -/
theorem forIn_range_yield {β : Type} (g : Nat → β → β) {n : Nat} {init : β}
    {f : Nat → β → Id (ForInStep β)}
    (h : ∀ i s, i < n → f i s = pure (ForInStep.yield (g i s))) :
    (forIn [:n] init f : Id β) = pure (iterRange g n init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:n] : Std.Legacy.Range).size = n := by
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [hsz]
  show (forIn (List.range' 0 n 1) init f : Id β) = _
  rw [forIn_range'_yield g f n 0 init (fun i s _ h2 => h i s (by omega)), foldl_range'_eq_iter]

private theorem forIn_exit (p : Nat → Bool)
    (f : Nat → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (hf : ∀ i s, f i s =
      if p i = true then pure (ForInStep.done (some false, ())) else pure (ForInStep.yield (none, ()))) :
    ∀ l : List Nat, (forIn l (none, ()) f : Id (Option Bool × Unit)) =
      pure (if l.any p = true then (some false, ()) else (none, ()))
  | [] => rfl
  | a :: l => by
    rw [List.forIn_cons, hf a]
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, pure_bind, List.any_cons, Bool.true_or]
    · simp only [ha, ↓reduceIte, pure_bind, List.any_cons, Bool.false_or, Bool.false_eq_true]
      exact forIn_exit p f hf l

open Lean Elab Term in
/-- The serializer's private key comparison `Trjitt.SvmSyscalls.pubkey32Eq`. -/
elab "pubkey32Eq%" : term =>
  return mkConst (mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pubkey32Eq)

open Lean Elab Tactic in
elab "delta_pubkey32Eq" : tactic =>
  liftMetaTactic fun g => do
    let n := mkPrivateNameCore `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.pubkey32Eq
    return [← g.deltaTarget (· == n)]

/-- Two keys are equal as 32-byte pubkeys: their first 32 bytes agree, a missing byte reading
as zero (`ByteArray.get!` past the end is `0`). -/
def keyEq32 (a b : ByteArray) : Bool := (List.range 32).all fun k => a.get! k == b.get! k

theorem keyEq32_iff (a b : ByteArray) :
    keyEq32 a b = true ↔ ∀ k, k < 32 → a.get! k = b.get! k := by
  unfold keyEq32
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    exact beq_iff_eq.mp (h k (List.mem_range.mpr hk))
  · intro h k hk
    exact beq_iff_eq.mpr (h k (List.mem_range.mp hk))

private theorem ite_get! (a : ByteArray) (i : Nat) :
    (if i < a.size then a.get! i else 0) = a.get! i := by
  split
  · rfl
  · rename_i h; exact (get!_oob a i h).symm

/-- The serializer's private comparison is `keyEq32`. -/
theorem pubkey32Eq_eq (a b : ByteArray) : pubkey32Eq% a b = keyEq32 a b := by
  delta_pubkey32Eq
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range',
    forIn_exit (fun i => a.get! i != b.get! i) _ (fun i s => by simp only [ite_get!])]
  have hsz : ([:32] : Std.Legacy.Range).size = 32 := by
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hk : keyEq32 a b = !(List.range' 0 32 1).any (fun i => a.get! i != b.get! i) := by
    unfold keyEq32
    rw [List.range_eq_range', List.all_eq_not_any_not]
    rfl
  rw [hsz, hk]
  generalize (List.range' 0 32 1).any (fun i => a.get! i != b.get! i) = c
  cases c <;> rfl

/-- The duplicate search of pass 1 for account `i`, as the serializer runs it. -/
def findDup (accts : Array SolanaAccountInput) (i : Nat) : Option UInt8 :=
  iterRange (fun j fd => if (fd.isNone && keyEq32 accts[j]!.key accts[i]!.key) = true then
      some j.toUInt8 else fd) (min i 255) none

/-- Pass 1 step: record the duplicate verdict and advance the byte total. -/
def pass1Step (slack : Nat) (accts : Array SolanaAccountInput) (i : Nat)
    (s : Array (Option UInt8) × Nat) : Array (Option UInt8) × Nat :=
  (s.1.push (findDup accts i),
    match findDup accts i with
    | some _ => s.2 + 8
    | none => rentOffset s.2 accts[i]!.data.size slack + 8)

/-- `1` for `true`, `0` for `false`. -/
def flagByte (b : Bool) : UInt8 := if b = true then 1 else 0

/-- The writes pass 2 performs for a non-duplicate account whose record starts at `cur`. -/
def writeAcct (slack : Nat) (a : SolanaAccountInput) (out : ByteArray) (cur : Nat) : ByteArray :=
  ElfReloc.writeU64LE
    (blitNZ
      (ElfReloc.writeU64LE
        (ElfReloc.writeU64LE
          (blitNZ
            (blitNZ
              ((((out.set! cur 255).set! (cur + 1) (flagByte a.isSigner)).set! (cur + 2)
                (flagByte a.isWritable)).set! (cur + 3) (flagByte a.executable))
              (cur + 8) a.key (min 32 a.key.size))
            (cur + 40) a.owner (min 32 a.owner.size))
          (cur + 72) a.lamports)
        (cur + 80) a.data.size.toUInt64)
      (cur + 88) a.data a.data.size)
    (rentOffset cur a.data.size slack) 0xFFFFFFFFFFFFFFFF

/-- Pass 2 step: write the record of account `i` at the cursor and advance the cursor. -/
def pass2Step (slack : Nat) (accts : Array SolanaAccountInput) (dup : Array (Option UInt8))
    (i : Nat) (s : ByteArray × Nat) : ByteArray × Nat :=
  match dup[i]! with
  | some d => (s.1.set! s.2 d, s.2 + 8)
  | none => (writeAcct slack accts[i]! s.1 s.2, rentOffset s.2 accts[i]!.data.size slack + 8)

/-- The serializer with both loops replaced by `iterRange`. -/
def serPure (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput) (ix : ByteArray) :
    ByteArray × UInt64 :=
  let p1 := iterRange (pass1Step slack accts) accts.size (Array.emptyWithCapacity accts.size, 8)
  let p2 := iterRange (pass2Step slack accts p1.1) accts.size
    (ElfReloc.writeU64LE (Sbpf.zeroByteArray (p1.2 + 8 + ix.size + 32)) 0 accts.size.toUInt64, 8)
  (blitNZ (blitNZ (ElfReloc.writeU64LE p2.1 p2.2 ix.size.toUInt64) (p2.2 + 8) ix ix.size)
      (p2.2 + 8 + ix.size) pid (min 32 pid.size),
    0x400000000 + (p2.2 + 8).toUInt64)

theorem serialize_eq_serPure (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput)
    (ix : ByteArray) :
    serializeSolanaInputWithSlack slack pid accts ix = serPure slack pid accts ix := by
  unfold SvmSyscalls.serializeSolanaInputWithSlack
  dsimp only
  rw [forIn_range_yield (pass1Step slack accts)]
  · simp only [pure_bind]
    rw [forIn_range_yield (pass2Step slack accts _)]
    · simp only [pure_bind]
      unfold serPure blitNZ
      by_cases h1 : ix.size > 0 <;> by_cases h2 : min 32 pid.size > 0 <;>
        simp only [h1, h2, ↓reduceIte] <;> rfl
    · intro i s _
      unfold pass2Step
      generalize (iterRange (pass1Step slack accts) accts.size
        (Array.emptyWithCapacity accts.size, 8)).1[i]! = d
      cases d with
      | some d => rfl
      | none =>
        unfold writeAcct blitNZ
        by_cases h1 : min 32 accts[i]!.key.size > 0 <;>
          by_cases h2 : min 32 accts[i]!.owner.size > 0 <;>
          by_cases h3 : accts[i]!.data.size > 0 <;>
          simp only [h1, h2, h3, ↓reduceIte] <;> rfl
  · intro i s _
    rw [forIn_range_yield (fun j fd =>
      if (fd.isNone && keyEq32 accts[j]!.key accts[i]!.key) = true then some j.toUInt8 else fd)]
    · simp only [pure_bind]
      unfold pass1Step findDup
      generalize iterRange _ (min i 255) none = fd
      cases fd <;> rfl
    · intro j fd _
      rw [pubkey32Eq_eq]
      split <;> rfl

/-! ## 3. Specification of the buffer -/

/-- The duplicate verdict for account `i`: the first earlier index `j < min i 255` whose
32-byte key equals the key of account `i`, if there is one. -/
def dupIdx (accts : Array SolanaAccountInput) (i : Nat) : Option Nat :=
  (List.range (min i 255)).find? fun j => keyEq32 accts[j]!.key accts[i]!.key

private theorem find?_range_none (q : Nat → Bool) (m : Nat) :
    (List.range m).find? q = none ↔ ∀ j, j < m → q j = false := by
  rw [List.find?_eq_none]
  constructor
  · intro h j hj
    exact Bool.eq_false_iff.mpr (h j (List.mem_range.mpr hj))
  · intro h j hj
    exact Bool.eq_false_iff.mp (h j (List.mem_range.mp hj))

private theorem find?_range_some (q : Nat → Bool) :
    ∀ (m j : Nat), (List.range m).find? q = some j →
      j < m ∧ q j = true ∧ ∀ j', j' < j → q j' = false
  | 0, j, h => by simp at h
  | m + 1, j, h => by
    rw [List.range_succ, List.find?_append] at h
    cases hm : (List.range m).find? q with
    | some j' =>
      rw [hm, Option.some_or] at h
      obtain ⟨h1, h2, h3⟩ := find?_range_some q m j' hm
      cases h
      exact ⟨by omega, h2, h3⟩
    | none =>
      rw [hm, Option.none_or] at h
      have hq : q m = true := by
        cases hqm : q m with
        | true => rfl
        | false => simp [hqm] at h
      have hj : m = j := by simpa [hq] using h
      subst hj
      exact ⟨by omega, hq, (find?_range_none q m).mp hm⟩

/-- `dupIdx accts i = some j` exactly when `j` is the first index below `min i 255` whose
32-byte key equals that of account `i`. -/
theorem dupIdx_eq_some (accts : Array SolanaAccountInput) (i j : Nat)
    (h : dupIdx accts i = some j) :
    j < i ∧ j < 255 ∧ keyEq32 accts[j]!.key accts[i]!.key = true ∧
      ∀ j', j' < j → keyEq32 accts[j']!.key accts[i]!.key = false := by
  obtain ⟨h1, h2, h3⟩ := find?_range_some _ _ _ h
  exact ⟨by omega, by omega, h2, h3⟩

theorem dupIdx_eq_none_iff (accts : Array SolanaAccountInput) (i : Nat) :
    dupIdx accts i = none ↔
      ∀ j, j < i → j < 255 → keyEq32 accts[j]!.key accts[i]!.key = false := by
  unfold dupIdx
  rw [find?_range_none]
  constructor
  · intro h j h1 h2; exact h j (by omega)
  · intro h j hj; exact h j (by omega) (by omega)

theorem findDup_eq (accts : Array SolanaAccountInput) (i : Nat) :
    findDup accts i = (dupIdx accts i).map Nat.toUInt8 := by
  unfold findDup dupIdx
  generalize min i 255 = m
  induction m with
  | zero => rfl
  | succ m ih =>
    show (if ((iterRange _ m none).isNone && keyEq32 accts[m]!.key accts[i]!.key) = true then
      some m.toUInt8 else iterRange _ m none) = _
    rw [ih, List.range_succ, List.find?_append]
    cases (List.range m).find? fun j => keyEq32 accts[j]!.key accts[i]!.key with
    | some j => rfl
    | none =>
      cases hq : keyEq32 accts[m]!.key accts[i]!.key <;>
        simp [hq]

/-- Bytes a record occupies: 8 for a duplicate, otherwise header, data, realloc slack,
alignment padding and rent epoch. -/
def recSize (slack : Nat) (accts : Array SolanaAccountInput) (i : Nat) : Nat :=
  match dupIdx accts i with
  | some _ => 8
  | none => rentOffset 0 accts[i]!.data.size slack + 8

/-- Offset of the record of account `i` in the buffer (`acctOff _ _ accts.size` is the offset
of the instruction-data length). -/
def acctOff (slack : Nat) (accts : Array SolanaAccountInput) : Nat → Nat
  | 0 => 8
  | i + 1 => acctOff slack accts i + recSize slack accts i

/-- Byte `k` of the record of a non-duplicate account. -/
def acctByte (slack : Nat) (a : SolanaAccountInput) (k : Nat) : UInt8 :=
  if k = 0 then 0xFF
  else if k = 1 then flagByte a.isSigner
  else if k = 2 then flagByte a.isWritable
  else if k = 3 then flagByte a.executable
  else if k < 8 then 0
  else if k < 40 then a.key.get! (k - 8)
  else if k < 72 then a.owner.get! (k - 40)
  else if k < 80 then leByte a.lamports (k - 72)
  else if k < 88 then leByte a.data.size.toUInt64 (k - 80)
  else if k < 88 + a.data.size then a.data.get! (k - 88)
  else if k < rentOffset 0 a.data.size slack then 0
  else if k < rentOffset 0 a.data.size slack + 8 then 0xFF
  else 0

/-- Byte `k` of the record of account `i`: a duplicate is the index of its original followed
by zeros. -/
def recByte (slack : Nat) (accts : Array SolanaAccountInput) (i k : Nat) : UInt8 :=
  match dupIdx accts i with
  | some j => if k = 0 then j.toUInt8 else 0
  | none => acctByte slack accts[i]! k

/-- Byte at buffer position `p` when `p` lies in the records of accounts `0 .. k - 1`. -/
def recsByte (slack : Nat) (accts : Array SolanaAccountInput) : Nat → Nat → UInt8
  | 0, _ => 0
  | k + 1, p =>
    if acctOff slack accts k ≤ p then recByte slack accts k (p - acctOff slack accts k)
    else recsByte slack accts k p

/-- Byte `q` after the account records: instruction-data length, instruction data, then the
program id as 32 bytes. -/
def tailByte (pid ix : ByteArray) (q : Nat) : UInt8 :=
  if q < 8 then leByte ix.size.toUInt64 q
  else if q < 8 + ix.size then ix.get! (q - 8)
  else if q < 8 + ix.size + 32 then pid.get! (q - 8 - ix.size)
  else 0

/-- Offset of the 8-byte instruction-data length. -/
def ixLenOff (slack : Nat) (accts : Array SolanaAccountInput) : Nat :=
  acctOff slack accts accts.size

/-- Offset of the instruction data. -/
def ixOff (slack : Nat) (accts : Array SolanaAccountInput) : Nat := ixLenOff slack accts + 8

/-- Offset of the program id. -/
def pidOff (slack : Nat) (accts : Array SolanaAccountInput) (ix : ByteArray) : Nat :=
  ixOff slack accts + ix.size

/-- Size of the serialized buffer. -/
def specSize (slack : Nat) (accts : Array SolanaAccountInput) (ix : ByteArray) : Nat :=
  pidOff slack accts ix + 32

/-- The byte the serializer puts at position `p`. -/
def specByte (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput) (ix : ByteArray)
    (p : Nat) : UInt8 :=
  if p < 8 then leByte accts.size.toUInt64 p
  else if p < ixLenOff slack accts then recsByte slack accts accts.size p
  else tailByte pid ix (p - ixLenOff slack accts)

theorem acctOff_succ (slack : Nat) (accts : Array SolanaAccountInput) (i : Nat) :
    acctOff slack accts (i + 1) = acctOff slack accts i + recSize slack accts i := rfl

theorem recSize_of_none {slack : Nat} {accts : Array SolanaAccountInput} {i : Nat}
    (h : dupIdx accts i = none) :
    recSize slack accts i = rentOffset 0 accts[i]!.data.size slack + 8 := by
  unfold recSize; rw [h]

theorem recSize_of_some {slack : Nat} {accts : Array SolanaAccountInput} {i j : Nat}
    (h : dupIdx accts i = some j) : recSize slack accts i = 8 := by
  unfold recSize; rw [h]

theorem recSize_ge (slack : Nat) (accts : Array SolanaAccountInput) (i : Nat) :
    8 ≤ recSize slack accts i := by
  unfold recSize
  split
  · exact Nat.le_refl _
  · omega

theorem acctOff_ge (slack : Nat) (accts : Array SolanaAccountInput) (i : Nat) :
    8 ≤ acctOff slack accts i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [acctOff_succ]; omega

theorem acctOff_succ_le (slack : Nat) (accts : Array SolanaAccountInput) {i j : Nat}
    (h : i < j) : acctOff slack accts i + recSize slack accts i ≤ acctOff slack accts j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [acctOff_succ slack accts j]
    by_cases hij : i = j
    · subst hij; exact Nat.le_refl _
    · have := ih (by omega); omega

theorem acctOff_mono (slack : Nat) (accts : Array SolanaAccountInput) {i j : Nat}
    (h : i ≤ j) : acctOff slack accts i ≤ acctOff slack accts j := by
  by_cases hij : i = j
  · subst hij; exact Nat.le_refl _
  · have := acctOff_succ_le slack accts (show i < j by omega); omega

/-! ## 4. Loop invariants -/

private theorem getElem!_push_lt {α : Type} [Inhabited α] (xs : Array α) (x : α) (i : Nat)
    (h : i < xs.size) : (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_def, getElem!_def, Array.getElem?_push, ite_neg' (by omega)]

private theorem getElem!_push_eq {α : Type} [Inhabited α] (xs : Array α) (x : α) :
    (xs.push x)[xs.size]! = x := by
  rw [getElem!_def, Array.getElem?_push, ite_pos' rfl]

private theorem pass1_iter (slack : Nat) (accts : Array SolanaAccountInput) (c : Nat) :
    ∀ k,
      (iterRange (pass1Step slack accts) k (Array.emptyWithCapacity c, 8)).1.size = k ∧
      (∀ i, i < k → (iterRange (pass1Step slack accts) k (Array.emptyWithCapacity c, 8)).1[i]! =
        (dupIdx accts i).map Nat.toUInt8) ∧
      (iterRange (pass1Step slack accts) k (Array.emptyWithCapacity c, 8)).2 = acctOff slack accts k
  | 0 => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := pass1_iter slack accts c k
    show (pass1Step slack accts k _).1.size = k + 1 ∧
      (∀ i, i < k + 1 → (pass1Step slack accts k _).1[i]! = _) ∧
      (pass1Step slack accts k _).2 = _
    generalize iterRange (pass1Step slack accts) k (Array.emptyWithCapacity c, 8) = s at h1 h2 h3
    unfold pass1Step
    refine ⟨by simp only [Array.size_push, h1], ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik
        have := getElem!_push_eq s.1 (findDup accts i)
        rw [h1] at this
        rw [this, findDup_eq]
      · rw [getElem!_push_lt _ _ _ (by omega)]
        exact h2 i (by omega)
    · rw [acctOff_succ, findDup_eq, ← h3]
      unfold recSize rentOffset
      cases dupIdx accts k with
      | some j => rfl
      | none =>
        show s.2 + 88 + accts[k]!.data.size + slack + (8 - accts[k]!.data.size % 8) % 8 + 8 =
          s.2 + (0 + 88 + accts[k]!.data.size + slack + (8 - accts[k]!.data.size % 8) % 8 + 8)
        omega

private theorem writeAcct_size (slack : Nat) (a : SolanaAccountInput) (out : ByteArray)
    (cur : Nat) : (writeAcct slack a out cur).size = out.size := by
  unfold writeAcct
  simp only [ElfReloc.writeU64LE_size, blitNZ_size, ByteArray.size_set!]

/-- The record writes of a non-duplicate account, on a buffer that is zero from `cur` on:
inside the record every byte is `acctByte`, outside nothing changes. -/
theorem writeAcct_get! (slack : Nat) (a : SolanaAccountInput) (out : ByteArray) (cur : Nat)
    (hsz : rentOffset cur a.data.size slack + 8 ≤ out.size)
    (hz : ∀ p, cur ≤ p → out.get! p = 0) (p : Nat) :
    (writeAcct slack a out cur).get! p =
      if cur ≤ p ∧ p < rentOffset cur a.data.size slack + 8 then acctByte slack a (p - cur)
      else out.get! p := by
  unfold writeAcct acctByte
  simp only [writeU64LE_get!, blitNZ_get!, get!_set!, ElfReloc.writeU64LE_size, blitNZ_size,
    ByteArray.size_set!]
  unfold rentOffset at hsz ⊢
  have hcls : p < cur ∨ p = cur ∨ p = cur + 1 ∨ p = cur + 2 ∨ p = cur + 3 ∨
      (cur + 4 ≤ p ∧ p < cur + 8) ∨
      (cur + 8 ≤ p ∧ p < cur + 8 + min 32 a.key.size) ∨
      (cur + 8 + min 32 a.key.size ≤ p ∧ p < cur + 40) ∨
      (cur + 40 ≤ p ∧ p < cur + 40 + min 32 a.owner.size) ∨
      (cur + 40 + min 32 a.owner.size ≤ p ∧ p < cur + 72) ∨
      (cur + 72 ≤ p ∧ p < cur + 80) ∨
      (cur + 80 ≤ p ∧ p < cur + 88) ∨
      (cur + 88 ≤ p ∧ p < cur + 88 + a.data.size) ∨
      (cur + 88 + a.data.size ≤ p ∧
        p < cur + 88 + a.data.size + slack + (8 - a.data.size % 8) % 8) ∨
      (cur + 88 + a.data.size + slack + (8 - a.data.size % 8) % 8 ≤ p ∧
        p < cur + 88 + a.data.size + slack + (8 - a.data.size % 8) % 8 + 8) ∨
      cur + 88 + a.data.size + slack + (8 - a.data.size % 8) % 8 + 8 ≤ p := by omega
  rcases hcls with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp (disch := omega) only [ite_pos', ite_neg']
  · simp (disch := omega) only [ite_pos', ite_neg']
  · simp (disch := omega) only [ite_pos', ite_neg']
  · simp (disch := omega) only [ite_pos', ite_neg']
  · simp (disch := omega) only [ite_pos', ite_neg']
  · simp (disch := omega) only [ite_pos', ite_neg']
    exact hz p (by omega)
  · simp (disch := omega) only [ite_pos', ite_neg']
    congr 1
  · simp (disch := omega) only [ite_pos', ite_neg']
    rw [hz p (by omega), get!_oob _ _ (by omega)]
  · simp (disch := omega) only [ite_pos', ite_neg']
    congr 1
  · simp (disch := omega) only [ite_pos', ite_neg']
    rw [hz p (by omega), get!_oob _ _ (by omega)]
  · simp (disch := omega) only [ite_pos', ite_neg']
    congr 1
  · simp (disch := omega) only [ite_pos', ite_neg']
    congr 1
  · simp (disch := omega) only [ite_pos', ite_neg']
    congr 1
  · simp (disch := omega) only [ite_pos', ite_neg']
    exact hz p (by omega)
  · simp (disch := omega) only [ite_pos', ite_neg']
    exact leByte_max _ (by omega)
  · simp (disch := omega) only [ite_pos', ite_neg']

private theorem pass2_inv (slack : Nat) (accts : Array SolanaAccountInput)
    (dup : Array (Option UInt8)) (out0 : ByteArray)
    (hdup : ∀ i, i < accts.size → dup[i]! = (dupIdx accts i).map Nat.toUInt8)
    (htot : acctOff slack accts accts.size ≤ out0.size)
    (h0 : ∀ p, out0.get! p = if p < 8 then leByte accts.size.toUInt64 p else 0) :
    ∀ k, k ≤ accts.size →
      (iterRange (pass2Step slack accts dup) k (out0, 8)).2 = acctOff slack accts k ∧
      (iterRange (pass2Step slack accts dup) k (out0, 8)).1.size = out0.size ∧
      ∀ p, (iterRange (pass2Step slack accts dup) k (out0, 8)).1.get! p =
        if p < 8 then leByte accts.size.toUInt64 p
        else if p < acctOff slack accts k then recsByte slack accts k p else 0
  | 0, _ => ⟨rfl, rfl, fun p => by
      show out0.get! p = _
      rw [h0 p]
      by_cases hp : p < 8
      · rw [ite_pos' hp, ite_pos' hp]
      · rw [ite_neg' hp, ite_neg' hp, ite_neg' (show ¬ p < acctOff slack accts 0 from hp)]⟩
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := pass2_inv slack accts dup out0 hdup htot h0 k (by omega)
    show (pass2Step slack accts dup k _).2 = _ ∧ (pass2Step slack accts dup k _).1.size = _ ∧
      ∀ p, (pass2Step slack accts dup k _).1.get! p = _
    generalize iterRange (pass2Step slack accts dup) k (out0, 8) = s at h1 h2 h3
    obtain ⟨out, cur⟩ := s
    dsimp only at h1 h2 h3
    subst h1
    have hge := acctOff_ge slack accts k
    have hle := acctOff_succ_le slack accts (show k < accts.size from hk)
    unfold pass2Step
    rw [hdup k hk]
    cases hd : dupIdx accts k with
    | some j =>
      have hrs : recSize slack accts k = 8 := recSize_of_some hd
      simp only [Option.map_some]
      refine ⟨by rw [acctOff_succ, hrs], by rw [ByteArray.size_set!, h2], ?_⟩
      intro p
      rw [get!_set!, h3 p, acctOff_succ, hrs]
      show _ = if p < 8 then _ else if p < _ then
        (if acctOff slack accts k ≤ p then recByte slack accts k (p - acctOff slack accts k)
          else recsByte slack accts k p) else 0
      unfold recByte
      simp only [hd]
      have hcls : p < acctOff slack accts k ∨ p = acctOff slack accts k ∨
          (acctOff slack accts k < p ∧ p < acctOff slack accts k + 8) ∨
          acctOff slack accts k + 8 ≤ p := by omega
      rcases hcls with h | h | h | h <;> simp (disch := omega) only [ite_pos', ite_neg']
    | none =>
      have hrs : recSize slack accts k = rentOffset 0 accts[k]!.data.size slack + 8 :=
        recSize_of_none hd
      have hR : rentOffset (acctOff slack accts k) accts[k]!.data.size slack + 8 =
          acctOff slack accts k + recSize slack accts k := by
        rw [hrs]; unfold rentOffset; omega
      simp only [Option.map_none]
      refine ⟨by rw [acctOff_succ, hR], by rw [writeAcct_size, h2], ?_⟩
      intro p
      rw [writeAcct_get! slack _ out _ (by omega)
        (fun q hq => by rw [h3 q, ite_neg' (by omega), ite_neg' (by omega)]) p, h3 p,
        acctOff_succ, hR]
      show _ = if p < 8 then _ else if p < _ then
        (if acctOff slack accts k ≤ p then recByte slack accts k (p - acctOff slack accts k)
          else recsByte slack accts k p) else 0
      have hrb : recByte slack accts k (p - acctOff slack accts k) =
          acctByte slack accts[k]! (p - acctOff slack accts k) := by
        unfold recByte; rw [hd]
      rw [hrb]
      have hcls : p < acctOff slack accts k ∨
          (acctOff slack accts k ≤ p ∧ p < acctOff slack accts k + recSize slack accts k) ∨
          acctOff slack accts k + recSize slack accts k ≤ p := by omega
      rcases hcls with h | h | h <;> simp (disch := omega) only [ite_pos', ite_neg']

private theorem serPure_spec (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput)
    (ix : ByteArray) :
    (serPure slack pid accts ix).1.size = specSize slack accts ix ∧
    (serPure slack pid accts ix).2 = 0x400000000 + (ixOff slack accts).toUInt64 ∧
    ∀ p, (serPure slack pid accts ix).1.get! p = specByte slack pid accts ix p := by
  obtain ⟨_, h1b, h1c⟩ := pass1_iter slack accts accts.size accts.size
  unfold serPure
  dsimp only
  generalize iterRange (pass1Step slack accts) accts.size (Array.emptyWithCapacity accts.size, 8) = p1
    at h1b h1c ⊢
  obtain ⟨dup, tot⟩ := p1
  dsimp only at h1b h1c ⊢
  subst h1c
  have hge := acctOff_ge slack accts accts.size
  have hZ : (Sbpf.zeroByteArray (acctOff slack accts accts.size + 8 + ix.size + 32)).size =
      acctOff slack accts accts.size + 8 + ix.size + 32 := Sbpf.zeroByteArray_size _
  have hz : ∀ p, (Sbpf.zeroByteArray (acctOff slack accts accts.size + 8 + ix.size + 32)).get! p
      = 0 := fun p => zeroByteArray_get! _ p
  obtain ⟨h2a, h2b, h2c⟩ := pass2_inv slack accts dup
    (ElfReloc.writeU64LE (Sbpf.zeroByteArray (acctOff slack accts accts.size + 8 + ix.size + 32))
      0 accts.size.toUInt64) h1b
    (by rw [ElfReloc.writeU64LE_size, hZ]; omega)
    (fun p => by
      rw [writeU64LE_get!, hz, hZ]
      by_cases hp : p < 8
      · rw [ite_pos' (by omega), ite_pos' hp, Nat.sub_zero]
      · rw [ite_neg' (by omega), ite_neg' hp])
    accts.size (Nat.le_refl _)
  rw [ElfReloc.writeU64LE_size, hZ] at h2b
  generalize iterRange (pass2Step slack accts dup) accts.size
    (ElfReloc.writeU64LE (Sbpf.zeroByteArray (acctOff slack accts accts.size + 8 + ix.size + 32))
      0 accts.size.toUInt64, 8) = p2 at h2a h2b h2c ⊢
  obtain ⟨out, cur⟩ := p2
  dsimp only at h2a h2b h2c ⊢
  subst h2a
  refine ⟨?_, rfl, ?_⟩
  · rw [blitNZ_size, blitNZ_size, ElfReloc.writeU64LE_size, h2b]; rfl
  · intro p
    simp only [blitNZ_get!, writeU64LE_get!, blitNZ_size, ElfReloc.writeU64LE_size, h2b, h2c]
    unfold specByte tailByte ixLenOff
    have hcls : p < 8 ∨ (8 ≤ p ∧ p < acctOff slack accts accts.size) ∨
        (acctOff slack accts accts.size ≤ p ∧ p < acctOff slack accts accts.size + 8) ∨
        (acctOff slack accts accts.size + 8 ≤ p ∧
          p < acctOff slack accts accts.size + 8 + ix.size) ∨
        (acctOff slack accts accts.size + 8 + ix.size ≤ p ∧
          p < acctOff slack accts accts.size + 8 + ix.size + min 32 pid.size) ∨
        (acctOff slack accts accts.size + 8 + ix.size + min 32 pid.size ≤ p ∧
          p < acctOff slack accts accts.size + 8 + ix.size + 32) ∨
        acctOff slack accts accts.size + 8 + ix.size + 32 ≤ p := by omega
    rcases hcls with h | h | h | h | h | h | h
    · simp (disch := omega) only [ite_pos', ite_neg']
    · simp (disch := omega) only [ite_pos', ite_neg']
    · simp (disch := omega) only [ite_pos', ite_neg']
    · simp (disch := omega) only [ite_pos', ite_neg']
      congr 1 <;> omega
    · simp (disch := omega) only [ite_pos', ite_neg']
      congr 1 <;> omega
    · simp (disch := omega) only [ite_pos', ite_neg']
      rw [get!_oob _ _ (by omega)]
    · simp (disch := omega) only [ite_neg']

/-! ## 5. Main theorems -/

/-- The buffer has exactly `specSize` bytes. -/
theorem serialize_size (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput)
    (ix : ByteArray) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.size = specSize slack accts ix := by
  rw [serialize_eq_serPure]; exact (serPure_spec slack pid accts ix).1

/-- The returned address is the input base `0x4_0000_0000` plus the instruction-data offset. -/
theorem serialize_ixVaddr (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput)
    (ix : ByteArray) :
    (serializeSolanaInputWithSlack slack pid accts ix).2 =
      0x400000000 + (ixOff slack accts).toUInt64 := by
  rw [serialize_eq_serPure]; exact (serPure_spec slack pid accts ix).2.1

/-- Every byte of the buffer is the specified one (`get!` and `specByte` are both `0` past the
end). -/
theorem serialize_get! (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput)
    (ix : ByteArray) (p : Nat) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! p =
      specByte slack pid accts ix p := by
  rw [serialize_eq_serPure]; exact (serPure_spec slack pid accts ix).2.2 p

/-! ## 6. Field-level corollaries -/

theorem rentOffset_def (h sz slack : Nat) :
    rentOffset h sz slack = h + 88 + sz + slack + (8 - sz % 8) % 8 := rfl

private theorem recsByte_at (slack : Nat) (accts : Array SolanaAccountInput) {i : Nat} (j : Nat)
    (hj : j < recSize slack accts i) :
    ∀ k, i < k → recsByte slack accts k (acctOff slack accts i + j) = recByte slack accts i j
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    show (if acctOff slack accts k ≤ acctOff slack accts i + j then
        recByte slack accts k (acctOff slack accts i + j - acctOff slack accts k)
      else recsByte slack accts k (acctOff slack accts i + j)) = _
    by_cases hik : i = k
    · subst hik
      rw [ite_pos' (by omega), Nat.add_sub_cancel_left]
    · have := acctOff_succ_le slack accts (show i < k by omega)
      rw [ite_neg' (by omega)]
      exact recsByte_at slack accts j hj k (by omega)

section Fields

variable (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput) (ix : ByteArray)

/-- Byte `k` of the record of account `i` sits at `acctOff i + k`. -/
theorem serialize_rec_get! {i : Nat} (hi : i < accts.size) {k : Nat}
    (hk : k < recSize slack accts i) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + k) =
      recByte slack accts i k := by
  have h1 := acctOff_ge slack accts i
  have h2 := acctOff_succ_le slack accts hi
  rw [serialize_get!]
  unfold specByte ixLenOff
  rw [ite_neg' (by omega), ite_pos' (by omega)]
  exact recsByte_at slack accts k hk accts.size hi

/-- The buffer starts with the account count as 8 little-endian bytes. -/
theorem serialize_count_get! {k : Nat} (hk : k < 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! k =
      leByte accts.size.toUInt64 k := by
  rw [serialize_get!]
  unfold specByte
  rw [ite_pos' hk]

theorem serialize_count :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1 0 =
      accts.size.toUInt64 :=
  readU64LE_of_leBytes _ 0 _ (fun k hk => by
    rw [Nat.zero_add]; exact serialize_count_get! slack pid accts ix hk)

/-- Inside the record of a non-duplicate account every byte is `acctByte`. -/
theorem serialize_acct_get! {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {p : Nat} (h1 : acctOff slack accts i ≤ p)
    (h2 : p < rentOffset (acctOff slack accts i) accts[i]!.data.size slack + 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! p =
      acctByte slack accts[i]! (p - acctOff slack accts i) := by
  have hrs : recSize slack accts i = rentOffset 0 accts[i]!.data.size slack + 8 :=
    recSize_of_none hd
  have hk : p - acctOff slack accts i < recSize slack accts i := by
    rw [hrs]; rw [rentOffset_def] at h2 ⊢; omega
  have h := serialize_rec_get! slack pid accts ix hi hk
  rw [show acctOff slack accts i + (p - acctOff slack accts i) = p from by omega] at h
  rw [h]
  unfold recByte
  rw [hd]

/-- Non-duplicate marker `0xFF` at the header offset. -/
theorem serialize_marker {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i) = 0xFF := by
  rw [serialize_acct_get! slack pid accts ix hi hd (Nat.le_refl _) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos']

theorem serialize_isSigner {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 1) =
      flagByte accts[i]!.isSigner := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']

theorem serialize_isWritable {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 2) =
      flagByte accts[i]!.isWritable := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']

theorem serialize_executable {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 3) =
      flagByte accts[i]!.executable := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']

/-- Header bytes 4 to 7 are zero. -/
theorem serialize_header_pad {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {k : Nat} (h4 : 4 ≤ k) (h8 : k < 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + k) = 0 := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']

/-- The key as 32 bytes (`get!` past the end of a short key is `0`). -/
theorem serialize_key_get! {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {k : Nat} (hk : k < 32) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 8 + k) =
      accts[i]!.key.get! k := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']
  congr 1 <;> omega

/-- The owner as 32 bytes. -/
theorem serialize_owner_get! {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {k : Nat} (hk : k < 32) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 40 + k) =
      accts[i]!.owner.get! k := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']
  congr 1 <;> omega

theorem serialize_lamports_get! {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {k : Nat} (hk : k < 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 72 + k) =
      leByte accts[i]!.lamports k := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']
  congr 1 <;> omega

/-- Lamports read back at header offset `+ 72`. -/
theorem serialize_lamports {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none) :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (acctOff slack accts i + 72) = accts[i]!.lamports :=
  readU64LE_of_leBytes _ _ _ (fun _ hk => serialize_lamports_get! slack pid accts ix hi hd hk)

theorem serialize_dataLen_get! {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {k : Nat} (hk : k < 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 80 + k) =
      leByte accts[i]!.data.size.toUInt64 k := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']
  congr 1 <;> omega

/-- The data length read back at header offset `+ 80`. -/
theorem serialize_dataLen {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none) :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (acctOff slack accts i + 80) = accts[i]!.data.size.toUInt64 :=
  readU64LE_of_leBytes _ _ _ (fun _ hk => serialize_dataLen_get! slack pid accts ix hi hd hk)

theorem serialize_dataLen_toNat {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    (hlt : accts[i]!.data.size < 2 ^ 64) :
    (Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (acctOff slack accts i + 80)).toNat = accts[i]!.data.size := by
  rw [serialize_dataLen slack pid accts ix hi hd]
  show (UInt64.ofNat accts[i]!.data.size).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

/-- The account data starts at header offset `+ 88`. -/
theorem serialize_data_get! {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {k : Nat} (hk : k < accts[i]!.data.size) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + 88 + k) =
      accts[i]!.data.get! k := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by rw [rentOffset_def]; omega)]
  unfold acctByte
  simp (disch := omega) only [ite_pos', ite_neg']
  congr 1 <;> omega

/-- The realloc slack and alignment padding between the data and the rent epoch are zero. -/
theorem serialize_slack_zero {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {p : Nat} (h1 : acctOff slack accts i + 88 + accts[i]!.data.size ≤ p)
    (h2 : p < rentOffset (acctOff slack accts i) accts[i]!.data.size slack) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! p = 0 := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by omega) (by omega)]
  unfold acctByte
  rw [rentOffset_def] at h2 ⊢
  simp (disch := omega) only [ite_pos', ite_neg']

/-- The rent epoch is eight `0xFF` bytes at `rentOffset`. -/
theorem serialize_rentEpoch_get! {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none)
    {k : Nat} (hk : k < 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get!
      (rentOffset (acctOff slack accts i) accts[i]!.data.size slack + k) = 0xFF := by
  rw [serialize_acct_get! slack pid accts ix hi hd (by rw [rentOffset_def]; omega) (by omega)]
  unfold acctByte
  rw [rentOffset_def, rentOffset_def]
  simp (disch := omega) only [ite_pos', ite_neg']

theorem serialize_rentEpoch {i : Nat} (hi : i < accts.size) (hd : dupIdx accts i = none) :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (rentOffset (acctOff slack accts i) accts[i]!.data.size slack) = 0xFFFFFFFFFFFFFFFF :=
  readU64LE_of_leBytes _ _ _ (fun k hk => by
    rw [serialize_rentEpoch_get! slack pid accts ix hi hd hk, leByte_max k hk])

/-- A duplicate account is the index of its original followed by seven zero bytes. -/
theorem serialize_dup_get! {i j : Nat} (hi : i < accts.size) (hd : dupIdx accts i = some j)
    {k : Nat} (hk : k < 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (acctOff slack accts i + k) =
      if k = 0 then j.toUInt8 else 0 := by
  rw [serialize_rec_get! slack pid accts ix hi (by rw [recSize_of_some hd]; exact hk)]
  unfold recByte
  rw [hd]

/-- The index byte of a duplicate record is the index itself. -/
theorem dupIdx_toUInt8_toNat {i j : Nat} (hd : dupIdx accts i = some j) :
    j.toUInt8.toNat = j := by
  have h := (dupIdx_eq_some accts i j hd).2.1
  show (UInt8.ofNat j).toNat = j
  rw [UInt8.toNat_ofNat']
  omega

/-- Everything after the account records. -/
theorem serialize_tail_get! (q : Nat) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (ixLenOff slack accts + q) =
      tailByte pid ix q := by
  have h1 := acctOff_ge slack accts accts.size
  rw [serialize_get!]
  unfold specByte ixLenOff
  rw [ite_neg' (by omega), ite_neg' (by omega), Nat.add_sub_cancel_left]

theorem serialize_ixLen_get! {k : Nat} (hk : k < 8) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (ixLenOff slack accts + k) =
      leByte ix.size.toUInt64 k := by
  rw [serialize_tail_get!]
  unfold tailByte
  rw [ite_pos' hk]

/-- The instruction-data length read back at `ixLenOff`. -/
theorem serialize_ixLen :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1 (ixLenOff slack accts) =
      ix.size.toUInt64 :=
  readU64LE_of_leBytes _ _ _ (fun _ hk => serialize_ixLen_get! slack pid accts ix hk)

/-- The instruction data sits at `ixOff`, the offset the returned address points at. -/
theorem serialize_ix_get! {k : Nat} (hk : k < ix.size) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (ixOff slack accts + k) =
      ix.get! k := by
  unfold ixOff
  rw [Nat.add_assoc, serialize_tail_get!]
  unfold tailByte
  simp (disch := omega) only [ite_pos', ite_neg']
  congr 1 <;> omega

/-- The program id as 32 bytes after the instruction data. -/
theorem serialize_pid_get! {k : Nat} (hk : k < 32) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get! (pidOff slack accts ix + k) =
      pid.get! k := by
  unfold pidOff ixOff
  rw [Nat.add_assoc, Nat.add_assoc, serialize_tail_get!]
  unfold tailByte
  simp (disch := omega) only [ite_pos', ite_neg']
  congr 1 <;> omega

end Fields

/-! ## 7. Inputs without duplicate accounts -/

/-- No account is serialized as a duplicate. -/
def NoDups (accts : Array SolanaAccountInput) : Prop :=
  ∀ i, i < accts.size → dupIdx accts i = none

instance (accts : Array SolanaAccountInput) : Decidable (NoDups accts) := by
  unfold NoDups; exact inferInstance

/-- `NoDups` says the 32-byte keys are pairwise distinct, as far as the serializer looks
(it compares only against the first 255 accounts). -/
theorem noDups_iff (accts : Array SolanaAccountInput) :
    NoDups accts ↔ ∀ i j, i < accts.size → j < i → j < 255 →
      keyEq32 accts[j]!.key accts[i]!.key = false := by
  constructor
  · intro h i j hi hj hj'
    exact (dupIdx_eq_none_iff accts i).mp (h i hi) j hj hj'
  · intro h i hi
    exact (dupIdx_eq_none_iff accts i).mpr (fun j hj hj' => h i j hi hj hj')

theorem noDups_of_keys_distinct (accts : Array SolanaAccountInput)
    (h : ∀ i j, i < accts.size → j < i → keyEq32 accts[j]!.key accts[i]!.key = false) :
    NoDups accts :=
  (noDups_iff accts).mpr (fun i j hi hj _ => h i j hi hj)

/-- Record offsets when no account is a duplicate, as a recursion over the data sizes alone. -/
def acctOffND (slack : Nat) (sz : Nat → Nat) : Nat → Nat
  | 0 => 8
  | i + 1 => rentOffset (acctOffND slack sz i) (sz i) slack + 8

theorem acctOff_of_noDups (slack : Nat) (accts : Array SolanaAccountInput) (h : NoDups accts) :
    ∀ i, i ≤ accts.size →
      acctOff slack accts i = acctOffND slack (fun j => accts[j]!.data.size) i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [acctOff_succ, recSize_of_none (h i (by omega)), acctOff_of_noDups slack accts h i (by omega)]
    show _ = rentOffset _ accts[i]!.data.size _ + 8
    rw [rentOffset_def, rentOffset_def]
    omega

section NoDupFields

variable (slack : Nat) (pid : ByteArray) (accts : Array SolanaAccountInput) (ix : ByteArray)

theorem noDups_lamports (h : NoDups accts) {i : Nat} (hi : i < accts.size) :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (acctOffND slack (fun j => accts[j]!.data.size) i + 72) = accts[i]!.lamports := by
  rw [← acctOff_of_noDups slack accts h i (by omega)]
  exact serialize_lamports slack pid accts ix hi (h i hi)

theorem noDups_dataLen (h : NoDups accts) {i : Nat} (hi : i < accts.size) :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (acctOffND slack (fun j => accts[j]!.data.size) i + 80) =
        accts[i]!.data.size.toUInt64 := by
  rw [← acctOff_of_noDups slack accts h i (by omega)]
  exact serialize_dataLen slack pid accts ix hi (h i hi)

theorem noDups_dataLen_toNat (h : NoDups accts) {i : Nat} (hi : i < accts.size)
    (hlt : accts[i]!.data.size < 2 ^ 64) :
    (Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (acctOffND slack (fun j => accts[j]!.data.size) i + 80)).toNat = accts[i]!.data.size := by
  rw [← acctOff_of_noDups slack accts h i (by omega)]
  exact serialize_dataLen_toNat slack pid accts ix hi (h i hi) hlt

theorem noDups_data_get! (h : NoDups accts) {i : Nat} (hi : i < accts.size) {k : Nat}
    (hk : k < accts[i]!.data.size) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get!
      (acctOffND slack (fun j => accts[j]!.data.size) i + 88 + k) = accts[i]!.data.get! k := by
  rw [← acctOff_of_noDups slack accts h i (by omega)]
  exact serialize_data_get! slack pid accts ix hi (h i hi) hk

theorem noDups_key_get! (h : NoDups accts) {i : Nat} (hi : i < accts.size) {k : Nat}
    (hk : k < 32) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get!
      (acctOffND slack (fun j => accts[j]!.data.size) i + 8 + k) = accts[i]!.key.get! k := by
  rw [← acctOff_of_noDups slack accts h i (by omega)]
  exact serialize_key_get! slack pid accts ix hi (h i hi) hk

theorem noDups_owner_get! (h : NoDups accts) {i : Nat} (hi : i < accts.size) {k : Nat}
    (hk : k < 32) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get!
      (acctOffND slack (fun j => accts[j]!.data.size) i + 40 + k) = accts[i]!.owner.get! k := by
  rw [← acctOff_of_noDups slack accts h i (by omega)]
  exact serialize_owner_get! slack pid accts ix hi (h i hi) hk

/-- The instruction-data length follows the last account record. -/
theorem noDups_ixLen (h : NoDups accts) :
    Sbpf.readU64LE (serializeSolanaInputWithSlack slack pid accts ix).1
      (acctOffND slack (fun j => accts[j]!.data.size) accts.size) = ix.size.toUInt64 := by
  rw [← acctOff_of_noDups slack accts h accts.size (Nat.le_refl _)]
  exact serialize_ixLen slack pid accts ix

theorem noDups_ix_get! (h : NoDups accts) {k : Nat} (hk : k < ix.size) :
    (serializeSolanaInputWithSlack slack pid accts ix).1.get!
      (acctOffND slack (fun j => accts[j]!.data.size) accts.size + 8 + k) = ix.get! k := by
  rw [← acctOff_of_noDups slack accts h accts.size (Nat.le_refl _)]
  exact serialize_ix_get! slack pid accts ix hk

theorem noDups_ixVaddr (h : NoDups accts) :
    (serializeSolanaInputWithSlack slack pid accts ix).2 =
      0x400000000 +
        (acctOffND slack (fun j => accts[j]!.data.size) accts.size + 8).toUInt64 := by
  rw [← acctOff_of_noDups slack accts h accts.size (Nat.le_refl _)]
  exact serialize_ixVaddr slack pid accts ix

end NoDupFields

/-! ## 8. Congruence: the buffer depends on the payload only at payload positions -/

/-- Two account arrays that serialize to the same layout: same length, the same duplicate
verdict per index and, for each non-duplicate index, the same data size and flags. -/
def SameShape (A B : Array SolanaAccountInput) : Prop :=
  A.size = B.size ∧ ∀ i, i < A.size →
    dupIdx A i = dupIdx B i ∧
    (dupIdx A i = none →
      A[i]!.data.size = B[i]!.data.size ∧ A[i]!.isSigner = B[i]!.isSigner ∧
      A[i]!.isWritable = B[i]!.isWritable ∧ A[i]!.executable = B[i]!.executable)

instance (A B : Array SolanaAccountInput) : Decidable (SameShape A B) := by
  unfold SameShape; exact inferInstance

/-- Equal sizes, flags and duplicate verdicts at every index give the same shape. -/
theorem SameShape.of_fields {A B : Array SolanaAccountInput} (hn : A.size = B.size)
    (h : ∀ i, i < A.size →
      A[i]!.data.size = B[i]!.data.size ∧ A[i]!.isSigner = B[i]!.isSigner ∧
      A[i]!.isWritable = B[i]!.isWritable ∧ A[i]!.executable = B[i]!.executable ∧
      dupIdx A i = dupIdx B i) : SameShape A B :=
  ⟨hn, fun i hi => ⟨(h i hi).2.2.2.2,
    fun _ => ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1⟩⟩⟩

theorem SameShape.recSize_eq {A B : Array SolanaAccountInput} (h : SameShape A B) (slack : Nat)
    {i : Nat} (hi : i < A.size) : recSize slack A i = recSize slack B i := by
  obtain ⟨hd, hf⟩ := h.2 i hi
  unfold recSize
  rw [← hd]
  cases hdi : dupIdx A i with
  | some j => rfl
  | none =>
    show rentOffset 0 A[i]!.data.size slack + 8 = rentOffset 0 B[i]!.data.size slack + 8
    rw [(hf hdi).1]

theorem SameShape.acctOff_eq {A B : Array SolanaAccountInput} (h : SameShape A B) (slack : Nat) :
    ∀ i, i ≤ A.size → acctOff slack A i = acctOff slack B i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [acctOff_succ, acctOff_succ, h.acctOff_eq slack i (by omega), h.recSize_eq slack (by omega)]

/-- Same shape and same instruction-data length give buffers of the same size. -/
theorem serialize_congr_size (slack : Nat) (pid₁ pid₂ : ByteArray)
    {A B : Array SolanaAccountInput} (ix₁ ix₂ : ByteArray) (hs : SameShape A B)
    (hix : ix₁.size = ix₂.size) :
    (serializeSolanaInputWithSlack slack pid₁ A ix₁).1.size =
      (serializeSolanaInputWithSlack slack pid₂ B ix₂).1.size := by
  rw [serialize_size, serialize_size]
  unfold specSize pidOff ixOff ixLenOff
  rw [← hs.1, ← hs.acctOff_eq slack A.size (Nat.le_refl _), hix]

/-- Same shape gives the same instruction-data address. -/
theorem serialize_congr_ixVaddr (slack : Nat) (pid₁ pid₂ : ByteArray)
    {A B : Array SolanaAccountInput} (ix₁ ix₂ : ByteArray) (hs : SameShape A B) :
    (serializeSolanaInputWithSlack slack pid₁ A ix₁).2 =
      (serializeSolanaInputWithSlack slack pid₂ B ix₂).2 := by
  rw [serialize_ixVaddr, serialize_ixVaddr]
  unfold ixOff ixLenOff
  rw [← hs.1, ← hs.acctOff_eq slack A.size (Nat.le_refl _)]

private theorem acctByte_congr (slack : Nat) (a b : SolanaAccountInput)
    (hsz : a.data.size = b.data.size) (hsg : a.isSigner = b.isSigner)
    (hw : a.isWritable = b.isWritable) (he : a.executable = b.executable) (q : Nat)
    (hkey : 8 ≤ q → q < 40 → a.key.get! (q - 8) = b.key.get! (q - 8))
    (howner : 40 ≤ q → q < 72 → a.owner.get! (q - 40) = b.owner.get! (q - 40))
    (hlam : 72 ≤ q → q < 80 → leByte a.lamports (q - 72) = leByte b.lamports (q - 72))
    (hdata : 88 ≤ q → q < 88 + a.data.size → a.data.get! (q - 88) = b.data.get! (q - 88)) :
    acctByte slack a q = acctByte slack b q := by
  unfold acctByte
  rw [← hsz, ← hsg, ← hw, ← he]
  have hcls : q < 8 ∨ (8 ≤ q ∧ q < 40) ∨ (40 ≤ q ∧ q < 72) ∨ (72 ≤ q ∧ q < 80) ∨
      (80 ≤ q ∧ q < 88) ∨ (88 ≤ q ∧ q < 88 + a.data.size) ∨ 88 + a.data.size ≤ q := by omega
  rcases hcls with h | h | h | h | h | h | h
  · simp (disch := omega) only [ite_pos']
  · simp (disch := omega) only [ite_pos', ite_neg']
    exact hkey h.1 h.2
  · simp (disch := omega) only [ite_pos', ite_neg']
    exact howner h.1 h.2
  · simp (disch := omega) only [ite_pos', ite_neg']
    exact hlam h.1 h.2
  · simp (disch := omega) only [ite_pos', ite_neg']
  · simp (disch := omega) only [ite_pos', ite_neg']
    exact hdata h.1 h.2
  · simp (disch := omega) only [ite_neg']

/-- **Congruence.** For two inputs of the same shape, the buffers agree at position `p` as soon
as the inputs agree on the payload byte (key, owner, lamports, account data, instruction data
or program id byte) that `p` holds, if it holds one. -/
theorem serialize_congr_get! (slack : Nat) (pid₁ pid₂ : ByteArray)
    {A B : Array SolanaAccountInput} (ix₁ ix₂ : ByteArray) (hs : SameShape A B)
    (hix : ix₁.size = ix₂.size) (p : Nat)
    (hkey : ∀ i k, i < A.size → dupIdx A i = none → k < 32 →
      p = acctOff slack A i + 8 + k → A[i]!.key.get! k = B[i]!.key.get! k)
    (howner : ∀ i k, i < A.size → dupIdx A i = none → k < 32 →
      p = acctOff slack A i + 40 + k → A[i]!.owner.get! k = B[i]!.owner.get! k)
    (hlam : ∀ i k, i < A.size → dupIdx A i = none → k < 8 →
      p = acctOff slack A i + 72 + k → leByte A[i]!.lamports k = leByte B[i]!.lamports k)
    (hdata : ∀ i k, i < A.size → dupIdx A i = none → k < A[i]!.data.size →
      p = acctOff slack A i + 88 + k → A[i]!.data.get! k = B[i]!.data.get! k)
    (hixd : ∀ k, k < ix₁.size → p = ixOff slack A + k → ix₁.get! k = ix₂.get! k)
    (hpid : ∀ k, k < 32 → p = pidOff slack A ix₁ + k → pid₁.get! k = pid₂.get! k) :
    (serializeSolanaInputWithSlack slack pid₁ A ix₁).1.get! p =
      (serializeSolanaInputWithSlack slack pid₂ B ix₂).1.get! p := by
  have hrecs : ∀ k, k ≤ A.size → recsByte slack A k p = recsByte slack B k p := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      show (if acctOff slack A k ≤ p then recByte slack A k (p - acctOff slack A k)
          else recsByte slack A k p) =
        (if acctOff slack B k ≤ p then recByte slack B k (p - acctOff slack B k)
          else recsByte slack B k p)
      rw [← hs.acctOff_eq slack k (by omega)]
      by_cases hp : acctOff slack A k ≤ p
      · rw [ite_pos' hp, ite_pos' hp]
        obtain ⟨hd, hf⟩ := hs.2 k hk
        unfold recByte
        rw [← hd]
        cases hdk : dupIdx A k with
        | some j => rfl
        | none =>
          obtain ⟨hsz, hsg, hw, he⟩ := hf hdk
          exact acctByte_congr slack _ _ hsz hsg hw he _
            (fun h1 h2 => by
              have := hkey k (p - acctOff slack A k - 8) hk hdk (by omega) (by omega)
              exact this)
            (fun h1 h2 => by
              have := howner k (p - acctOff slack A k - 40) hk hdk (by omega) (by omega)
              exact this)
            (fun h1 h2 => by
              have := hlam k (p - acctOff slack A k - 72) hk hdk (by omega) (by omega)
              exact this)
            (fun h1 h2 => by
              have := hdata k (p - acctOff slack A k - 88) hk hdk (by omega) (by omega)
              exact this)
      · rw [ite_neg' hp, ite_neg' hp]
        exact ih (by omega)
  rw [serialize_get!, serialize_get!]
  unfold specByte ixLenOff
  rw [← hs.1, ← hs.acctOff_eq slack A.size (Nat.le_refl _)]
  by_cases h8 : p < 8
  · rw [ite_pos' h8, ite_pos' h8]
  · rw [ite_neg' h8, ite_neg' h8]
    by_cases hL : p < acctOff slack A A.size
    · rw [ite_pos' hL, ite_pos' hL]
      exact hrecs A.size (Nat.le_refl _)
    · rw [ite_neg' hL, ite_neg' hL]
      unfold tailByte
      rw [← hix]
      unfold ixOff pidOff ixOff ixLenOff at *
      have hcls : p - acctOff slack A A.size < 8 ∨
          (8 ≤ p - acctOff slack A A.size ∧ p - acctOff slack A A.size < 8 + ix₁.size) ∨
          (8 + ix₁.size ≤ p - acctOff slack A A.size ∧
            p - acctOff slack A A.size < 8 + ix₁.size + 32) ∨
          8 + ix₁.size + 32 ≤ p - acctOff slack A A.size := by omega
      rcases hcls with h | h | h | h
      · simp (disch := omega) only [ite_pos']
      · simp (disch := omega) only [ite_pos', ite_neg']
        exact hixd _ (by omega) (by omega)
      · simp (disch := omega) only [ite_pos', ite_neg']
        exact hpid _ (by omega) (by omega)
      · simp (disch := omega) only [ite_neg']

/-- `p` lies in the key, owner, lamports or data bytes of some non-duplicate account. -/
def InAcctPayload (slack : Nat) (accts : Array SolanaAccountInput) (p : Nat) : Prop :=
  ∃ i, i < accts.size ∧ (dupIdx accts i = none ∧
    ((acctOff slack accts i + 8 ≤ p ∧ p < acctOff slack accts i + 80) ∨
      (acctOff slack accts i + 88 ≤ p ∧ p < acctOff slack accts i + 88 + accts[i]!.data.size)))

instance (slack : Nat) (accts : Array SolanaAccountInput) (p : Nat) :
    Decidable (InAcctPayload slack accts p) := by
  unfold InAcctPayload; exact inferInstance

/-- **Congruence outside the payload.** Two inputs of the same shape (and the same program id)
serialize to buffers that agree at every position outside the key, owner, lamports and data
bytes of the non-duplicate accounts and outside the instruction data. -/
theorem serialize_congr_outside (slack : Nat) (pid : ByteArray)
    {A B : Array SolanaAccountInput} (ix₁ ix₂ : ByteArray) (hs : SameShape A B)
    (hix : ix₁.size = ix₂.size) (p : Nat) (hacct : ¬ InAcctPayload slack A p)
    (hixp : ¬ (ixOff slack A ≤ p ∧ p < ixOff slack A + ix₁.size)) :
    (serializeSolanaInputWithSlack slack pid A ix₁).1.get! p =
      (serializeSolanaInputWithSlack slack pid B ix₂).1.get! p := by
  apply serialize_congr_get! slack pid pid ix₁ ix₂ hs hix p
  · intro i k hi hd hk hp
    exact absurd ⟨i, hi, hd, Or.inl ⟨by omega, by omega⟩⟩ hacct
  · intro i k hi hd hk hp
    exact absurd ⟨i, hi, hd, Or.inl ⟨by omega, by omega⟩⟩ hacct
  · intro i k hi hd hk hp
    exact absurd ⟨i, hi, hd, Or.inl ⟨by omega, by omega⟩⟩ hacct
  · intro i k hi hd hk hp
    exact absurd ⟨i, hi, hd, Or.inr ⟨by omega, by omega⟩⟩ hacct
  · intro k hk hp
    exact absurd ⟨by omega, by omega⟩ hixp
  · intro k _ _
    rfl

/-- The default-slack entry point is the `10240` instance of everything above. -/
theorem serializeSolanaInput_eq (pid : ByteArray) (accts : Array SolanaAccountInput)
    (ix : ByteArray) :
    serializeSolanaInput pid accts ix = serializeSolanaInputWithSlack 10240 pid accts ix := rfl

/-! ## 9. A concrete input -/

namespace SerializeExample

def pid : ByteArray := ⟨#[0xAA]⟩
def ixA : ByteArray := ⟨#[0xB1, 0xB2]⟩
def ixB : ByteArray := ⟨#[0xC1, 0xC2]⟩

/-- Two distinct accounts followed by a repeat of the first. -/
def acctsA : Array SolanaAccountInput := #[
  { key := ⟨#[1]⟩, owner := ⟨#[9]⟩, lamports := 5, data := ⟨#[7, 7, 7]⟩, isSigner := true },
  { key := ⟨#[2]⟩, owner := ⟨#[9, 9]⟩, lamports := 0x0102, data := ⟨#[]⟩, isWritable := false },
  { key := ⟨#[1]⟩, owner := ⟨#[3]⟩, lamports := 77, data := ⟨#[1]⟩ }]

/-- The same shape as `acctsA` with different keys, owners, lamports and data bytes. -/
def acctsB : Array SolanaAccountInput := #[
  { key := ⟨#[4, 4]⟩, owner := ⟨#[8]⟩, lamports := 6, data := ⟨#[1, 2, 3]⟩, isSigner := true },
  { key := ⟨#[5]⟩, owner := ⟨#[]⟩, lamports := 0, data := ⟨#[]⟩, isWritable := false },
  { key := ⟨#[4, 4]⟩, owner := ⟨#[3]⟩, lamports := 1, data := ⟨#[]⟩ }]

/-- The first two accounts of `acctsA`. -/
def acctsC : Array SolanaAccountInput := #[
  { key := ⟨#[1]⟩, owner := ⟨#[9]⟩, lamports := 5, data := ⟨#[7, 7, 7]⟩, isSigner := true },
  { key := ⟨#[2]⟩, owner := ⟨#[9, 9]⟩, lamports := 0x0102, data := ⟨#[]⟩, isWritable := false }]

/-- The input buffer for `(pid, acctsA, ixA)` with realloc slack `2`, written out from the
Solana input layout: count; two full records (marker, flags, pad, key, owner, lamports, data
length, data, slack and alignment, rent epoch); one duplicate record; instruction-data length,
instruction data, program id. -/
def bytesA : List UInt8 :=
  [3, 0, 0, 0, 0, 0, 0, 0] ++
  [0xFF, 1, 1, 0, 0, 0, 0, 0] ++ (1 :: List.replicate 31 0) ++ (9 :: List.replicate 31 0) ++
    [5, 0, 0, 0, 0, 0, 0, 0] ++ [3, 0, 0, 0, 0, 0, 0, 0] ++ [7, 7, 7] ++ List.replicate 7 0 ++
    List.replicate 8 0xFF ++
  [0xFF, 0, 0, 0, 0, 0, 0, 0] ++ (2 :: List.replicate 31 0) ++ (9 :: 9 :: List.replicate 30 0) ++
    [2, 1, 0, 0, 0, 0, 0, 0] ++ List.replicate 8 0 ++ List.replicate 2 0 ++
    List.replicate 8 0xFF ++
  [0, 0, 0, 0, 0, 0, 0, 0] ++
  [2, 0, 0, 0, 0, 0, 0, 0] ++ [0xB1, 0xB2] ++ (0xAA :: List.replicate 31 0)

theorem dupIdx_acctsA :
    dupIdx acctsA 0 = none ∧ dupIdx acctsA 1 = none ∧ dupIdx acctsA 2 = some 0 := by
  decide

theorem offsets_acctsA :
    acctOff 2 acctsA 1 = 114 ∧ acctOff 2 acctsA 2 = 212 ∧ ixLenOff 2 acctsA = 220 ∧
      ixOff 2 acctsA = 228 ∧ specSize 2 acctsA ixA = 262 := by
  decide

theorem serialize_acctsA_size :
    (serializeSolanaInputWithSlack 2 pid acctsA ixA).1.size = 262 := by
  rw [serialize_size]; decide

/-- The serializer's buffer for `acctsA` is `bytesA`, byte for byte. -/
theorem serialize_acctsA_get! :
    ∀ p, p < 262 → (serializeSolanaInputWithSlack 2 pid acctsA ixA).1.get! p = bytesA[p]! := by
  intro p hp
  rw [serialize_get!]
  revert p
  decide +kernel

theorem sameShape_acctsA_acctsB : SameShape acctsA acctsB := by decide

theorem not_noDups_acctsA : ¬ NoDups acctsA := by decide

theorem noDups_acctsC : NoDups acctsC := by decide

/-- `serialize_congr_outside` at the header of account 1 (position `114 + 2`, its writable
flag), where `acctsA` and `acctsB` differ in every payload byte. -/
example :
    (serializeSolanaInputWithSlack 2 pid acctsA ixA).1.get! 116 =
      (serializeSolanaInputWithSlack 2 pid acctsB ixB).1.get! 116 :=
  serialize_congr_outside 2 pid ixA ixB sameShape_acctsA_acctsB rfl 116 (by decide) (by decide)

example :
    Sbpf.readU64LE (serializeSolanaInputWithSlack 2 pid acctsA ixA).1 (114 + 72) = 0x0102 := by
  have h := serialize_lamports 2 pid acctsA ixA (i := 1) (by decide) dupIdx_acctsA.2.1
  rw [offsets_acctsA.1] at h
  exact h

example :
    Sbpf.readU64LE (serializeSolanaInputWithSlack 2 pid acctsC ixA).1
      (acctOffND 2 (fun j => acctsC[j]!.data.size) 1 + 72) = acctsC[1]!.lamports :=
  noDups_lamports 2 pid acctsC ixA noDups_acctsC (by decide)

end SerializeExample

#trjitt_verify_axioms pubkey32Eq_eq
#trjitt_verify_axioms serialize_eq_serPure
#trjitt_verify_axioms serialize_size
#trjitt_verify_axioms serialize_ixVaddr
#trjitt_verify_axioms serialize_get!
#trjitt_verify_axioms serialize_rec_get!
#trjitt_verify_axioms serialize_count
#trjitt_verify_axioms serialize_acct_get!
#trjitt_verify_axioms serialize_key_get!
#trjitt_verify_axioms serialize_owner_get!
#trjitt_verify_axioms serialize_lamports
#trjitt_verify_axioms serialize_dataLen
#trjitt_verify_axioms serialize_dataLen_toNat
#trjitt_verify_axioms serialize_data_get!
#trjitt_verify_axioms serialize_slack_zero
#trjitt_verify_axioms serialize_rentEpoch
#trjitt_verify_axioms serialize_dup_get!
#trjitt_verify_axioms serialize_ixLen
#trjitt_verify_axioms serialize_ix_get!
#trjitt_verify_axioms serialize_pid_get!
#trjitt_verify_axioms acctOff_of_noDups
#trjitt_verify_axioms noDups_lamports
#trjitt_verify_axioms noDups_dataLen
#trjitt_verify_axioms noDups_data_get!
#trjitt_verify_axioms noDups_ixLen
#trjitt_verify_axioms noDups_ix_get!
#trjitt_verify_axioms serialize_congr_size
#trjitt_verify_axioms serialize_congr_ixVaddr
#trjitt_verify_axioms serialize_congr_get!
#trjitt_verify_axioms serialize_congr_outside
#trjitt_verify_axioms SerializeExample.serialize_acctsA_get!
#trjitt_verify_axioms SerializeExample.sameShape_acctsA_acctsB

end Trjitt.Analysis
