-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Decompile.FissionTapeMem
import Trjitt.Ir.SlotSpecHost
import Trjitt.Ir.SlotSpecResume

/-!
# Where unknown bytes come from (`Trjitt.Ir.SlotSpec`)

The marks of the prefix evaluator say which bytes of a call's state may differ from the template. Before a program first computes with
its per-call data it only moves them: it loads an amount from the input, passes it on in registers and saves it on the stack.
So most marked bytes are copies of input bytes, and `Prov` says of which.

`Copy S I s`: in the state `s` of a call that began with the input `I`, every byte `S` has a source for is what the source says.
`provStep` follows one operation and `Copy.step` is its soundness. Nothing is said of a byte without a source, so an operation that computes
a marked value is not an obstacle: what it writes has no source.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
open Trjitt.Decompile.FissionCert (byteOf word_ext)
set_option linter.deprecated false

/-! ## 1. Sources -/

/-- `0`: nothing is known; `k + 1` for `k < 256`: the byte is `k`; `257 + i`: it is byte `i` of the input as the call began. -/
def SrcOk (I : ByteArray) (x : Nat) (b : UInt8) : Prop :=
  x = 0 ∨ (0 < x ∧ x ≤ 256 ∧ b = (x - 1).toUInt8) ∨ (256 < x ∧ b = I.get! (x - 257))

theorem SrcOk.none {I : ByteArray} {b : UInt8} : SrcOk I 0 b := .inl rfl

theorem SrcOk.known {I : ByteArray} {b : UInt8} : SrcOk I (b.toNat + 1) b :=
  .inr (.inl ⟨Nat.succ_pos _, by have := b.toNat_lt; omega, by simp⟩)

/-- A byte with a source is determined by it. -/
theorem SrcOk.eq {I : ByteArray} {x : Nat} {a b : UInt8} (hx : x ≠ 0) (ha : SrcOk I x a) (hb : SrcOk I x b) : a = b := by
  rcases ha with h | ⟨_, h2, h3⟩ | ⟨h2, h3⟩
  · exact absurd h hx
  · rcases hb with h | ⟨_, _, h4⟩ | ⟨h4, _⟩
    · exact absurd h hx
    · rw [h3, h4]
    · omega
  · rcases hb with h | ⟨_, h4, _⟩ | ⟨_, h4⟩
    · exact absurd h hx
    · omega
    · rw [h3, h4]

/-- Sources of the eight bytes of a register. -/
abbrev Srcs := Array Nat

def RegOk (I : ByteArray) (a : Srcs) (v : UInt64) : Prop := ∀ i, i < 8 → SrcOk I (a.getD i 0) (byteOf v i)

theorem RegOk.none {I : ByteArray} {v : UInt64} : RegOk I #[] v := fun _ _ => SrcOk.none

def MemOk (I : ByteArray) (a : Array Nat) (d : ByteArray) : Prop := ∀ i, i < d.size → SrcOk I (a.getD i 0) (d.get! i)

theorem getD_set! {α : Type} (a : Array α) (i j : Nat) (x d : α) : (a.set! i x).getD j d = if i = j ∧ i < a.size then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < a.size
    · simp [h2]
    · simp [h2]
  · simp [h]

/-- The sources of `n` bytes at `o` replaced. -/
def putSrc (a : Array Nat) (o n : Nat) (f : Nat → Nat) : Array Nat := n.fold (fun i _ a => a.set! (o + i) (f i)) a

theorem putSrc_size (a : Array Nat) (o n : Nat) (f : Nat → Nat) : (putSrc a o n f).size = a.size := by
  unfold putSrc
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.fold_succ, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact ih

theorem putSrc_getD (a : Array Nat) (o n : Nat) (f : Nat → Nat) (j : Nat) :
    (putSrc a o n f).getD j 0 = if o ≤ j ∧ j < o + n ∧ j < a.size then f (j - o) else a.getD j 0 := by
  induction n with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    have hs := putSrc_size a o n f
    unfold putSrc at ih hs ⊢
    rw [Nat.fold_succ, getD_set!, hs, ih]
    by_cases h : o + n = j ∧ o + n < a.size
    · rw [if_pos h, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h]
      by_cases h2 : o ≤ j ∧ j < o + n ∧ j < a.size
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-- Bytes `[o, o + n)` of `d` become what `f` says and the others stay. -/
theorem MemOk.put {I : ByteArray} {a : Array Nat} {d d' : ByteArray} (h : MemOk I a d) (hs : d'.size = d.size) {o n : Nat} {f : Nat → Nat}
    (hin : ∀ k, k < n → o + k < d.size → SrcOk I (f k) (d'.get! (o + k))) (hout : ∀ i, i < d.size → ¬ (o ≤ i ∧ i < o + n) → d'.get! i = d.get! i) :
    MemOk I (putSrc a o n f) d' := by
  intro i hi
  rw [putSrc_getD]
  rw [hs] at hi
  split
  · rename_i g
    have := hin (i - o) (by omega) (by omega)
    rwa [show o + (i - o) = i by omega] at this
  · rename_i g
    by_cases g2 : o ≤ i ∧ i < o + n
    · have : a.getD i 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
      rw [this]; exact SrcOk.none
    · rw [hout i hi g2]; exact h i hi

/-! ## 2. The bytes of loads and stores -/

theorem read_byte (r : MemRegion) (w : MemWidth) (o : Nat) {i : Nat} (hi : i < 8) :
    byteOf (readRegionBytes r w o) i = if i < w.bytes.toNat then r.data.get! (o + i) else 0 := by
  have h := Trjitt.Decompile.FissionCert.readInput_is r.data w o i hi
  rw [← h]
  cases w <;> rfl

theorem mask_byte (v : UInt64) (k : Nat) : ((v >>> (8 * k).toUInt64) &&& 0xFF).toUInt8 = byteOf v k := by
  have e : ∀ x : UInt64, (x &&& 0xFF).toUInt8 = x.toUInt8 := fun x => by
    apply UInt8.toNat.inj
    have : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
    rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  exact e _

theorem write_byte (b : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64) (hb : o + w.bytes.toNat ≤ b.size) {k : Nat} (hk : k < w.bytes.toNat) :
    (writeBytesLE b o w v).get! (o + k) = byteOf v k := by
  rw [← mask_byte v k]
  have e0 : v >>> (8 * 0).toUInt64 = v := by simp
  cases w <;> simp only [bytes_toNat_b1, bytes_toNat_b2, bytes_toNat_b4, bytes_toNat_b8] at hb hk <;> simp only [writeBytesLE, get!_set!, ByteArray.size_set!]
  · rcases (by omega : k = 0) with rfl
    rw [if_pos ⟨rfl, by omega⟩, e0]
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, e0]
    · rw [if_pos ⟨rfl, by omega⟩]; rfl
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      (repeat rw [if_neg (by omega)]) <;> rw [if_pos ⟨rfl, by omega⟩] <;> first | rw [e0] | rfl
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (repeat rw [if_neg (by omega)]) <;> rw [if_pos ⟨rfl, by omega⟩] <;> first | rw [e0] | rfl

theorem writeBytesLE_size' (b : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64) : (writeBytesLE b o w v).size = b.size := by
  cases w <;> simp [writeBytesLE, ByteArray.size_set!]

/-- A store of a value with sources. -/
theorem MemOk.store {I : ByteArray} {a : Array Nat} {d : ByteArray} (h : MemOk I a d) {o : Nat} {w : MemWidth} {v : UInt64} {x : Srcs}
    (hb : o + w.bytes.toNat ≤ d.size) (hx : RegOk I x v) : MemOk I (putSrc a o w.bytes.toNat fun i => x.getD i 0) (writeBytesLE d o w v) := by
  refine h.put (writeBytesLE_size' _ _ _ _) (fun k hk _ => ?_) fun i _ hi => writeBytesLE_get!_out d o w v i (by omega)
  rw [write_byte d o w v hb hk]
  exact hx k (by cases w <;> simp at hk <;> omega)

/-- The sources of a loaded value, where the template and the marks know the bytes that have none. -/
def loadSrc (a : Array Nat) (mk d : ByteArray) (o : Nat) (w : MemWidth) : Srcs :=
  (Array.range 8).map fun i =>
    if i < w.bytes.toNat then
      let x := a.getD (o + i) 0
      if x ≠ 0 then x else if mk.get! (o + i) = 0 then (d.get! (o + i)).toNat + 1 else 0
    else 1

theorem loadSrc_ok {I : ByteArray} {a : Array Nat} {mk : ByteArray} {r t : MemRegion} (h : MemOk I a r.data) {o : Nat} {w : MemWidth} (hb : o + w.bytes.toNat ≤ r.data.size)
    (hk : ∀ i, i < r.data.size → mk.get! i = 0 → r.data.get! i = t.data.get! i) : RegOk I (loadSrc a mk t.data o w) (readRegionBytes r w o) := by
  intro i hi
  have e : (loadSrc a mk t.data o w).getD i 0 = if i < w.bytes.toNat then
      (if a.getD (o + i) 0 ≠ 0 then a.getD (o + i) 0 else if mk.get! (o + i) = 0 then (t.data.get! (o + i)).toNat + 1 else 0) else 1 := by
    unfold loadSrc
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hi]; rfl
  rw [e, read_byte r w o hi]
  split
  · split
    · exact h _ (by omega)
    · split
      · rename_i hm; rw [hk _ (by omega) hm]; exact SrcOk.known
      · exact SrcOk.none
  · exact SrcOk.known (b := 0)

/-! ## 3. The sources of a state -/

/-- Starting byte offset of `extRegions[idx]` inside `srcBytes m` (`input.data` followed by
    `extRegions[0 .. n)`). -/
def extSrcBase (m : GuestMem) : Nat → Nat
  | 0 => m.input.data.size
  | idx + 1 => extSrcBase m idx + (if idx < m.extRegions.size then (m.extRegions[idx]!).data.size else 0)

theorem extSrcBase_mono (m : GuestMem) : ∀ {j k : Nat}, j ≤ k → extSrcBase m j ≤ extSrcBase m k
  | _, 0, h => by obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero h; exact Nat.le_refl _
  | j, k + 1, h => by
    rcases (by omega : j ≤ k ∨ j = k + 1) with hle | rfl
    · exact Nat.le_trans (extSrcBase_mono m hle) (Nat.le_add_right _ _)
    · exact Nat.le_refl _

def srcByteGo (m : GuestMem) (p : Nat) : Nat → UInt8
  | 0 => m.input.data.get! p
  | k + 1 =>
    let b := extSrcBase m k
    if b ≤ p then (m.extRegions[k]!).data.get! (p - b)
    else srcByteGo m p k

theorem srcByteGo_lt (m : GuestMem) (p : Nat) :
    ∀ {j k : Nat}, j ≤ k → p < extSrcBase m j → srcByteGo m p k = srcByteGo m p j
  | _, 0, h, _ => by obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero h; rfl
  | j, k + 1, h, hp => by
    rcases (by omega : j ≤ k ∨ j = k + 1) with hle | rfl
    · have hlt : p < extSrcBase m k := Nat.lt_of_lt_of_le hp (extSrcBase_mono m hle)
      show (let b := extSrcBase m k; if b ≤ p then (m.extRegions[k]!).data.get! (p - b) else srcByteGo m p k) = srcByteGo m p j
      dsimp only
      rw [if_neg (by omega)]
      exact srcByteGo_lt m p hle hp
    · rfl

/-- Concatenated initial call bytes referenced by provenance tags `257 + k`:
    flat `input.data` at `[0, input.data.size)`, followed by `extRegions[0 .. n)`.
    Equals `m.input.data` when `m.extRegions = #[]`. -/
def srcBytes (m : GuestMem) : ByteArray :=
  ⟨(Array.range (extSrcBase m m.extRegions.size)).map (fun p => srcByteGo m p m.extRegions.size)⟩

theorem srcBytes_size (m : GuestMem) : (srcBytes m).size = extSrcBase m m.extRegions.size := by
  show ((Array.range _).map _).size = _
  rw [Array.size_map, Array.size_range]

theorem srcBytes_get! (m : GuestMem) (p : Nat) (hp : p < extSrcBase m m.extRegions.size) :
    (srcBytes m).get! p = srcByteGo m p m.extRegions.size := by
  show ((Array.range _).map _)[p]! = _
  rw [getElem!_pos _ _ (by rw [Array.size_map, Array.size_range]; exact hp), Array.getElem_map, Array.getElem_range]

theorem srcBytes_input_get! (m : GuestMem) (i : Nat) (hi : i < m.input.data.size) :
    (srcBytes m).get! i = m.input.data.get! i := by
  have h0 : i < extSrcBase m 0 := hi
  have htot : i < extSrcBase m m.extRegions.size := Nat.lt_of_lt_of_le h0 (extSrcBase_mono m (Nat.zero_le _))
  rw [srcBytes_get! m i htot, srcByteGo_lt m i (Nat.zero_le _) h0]
  rfl

theorem srcBytes_ext_get! (m : GuestMem) (idx i : Nat) (hidx : idx < m.extRegions.size)
    (hi : i < (m.extRegions[idx]!).data.size) :
    (srcBytes m).get! (extSrcBase m idx + i) = (m.extRegions[idx]!).data.get! i := by
  have h1 : extSrcBase m idx + i < extSrcBase m (idx + 1) := by
    simp only [extSrcBase, hidx, ↓reduceIte]; omega
  have htot : extSrcBase m idx + i < extSrcBase m m.extRegions.size :=
    Nat.lt_of_lt_of_le h1 (extSrcBase_mono m hidx)
  rw [srcBytes_get! m _ htot, srcByteGo_lt m _ hidx h1]
  unfold srcByteGo
  rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem srcBytes_empty (m : GuestMem) (h : m.extRegions = #[]) : srcBytes m = m.input.data := by
  apply byteArray_ext_get!
  · rw [srcBytes_size, h]; rfl
  · intro i hi
    exact srcBytes_input_get! m i hi

theorem extSrcBase_congr {a b : GuestMem} (hi : a.input = b.input) (he : a.extRegions = b.extRegions) :
    ∀ k, extSrcBase a k = extSrcBase b k
  | 0 => by simp [extSrcBase, hi]
  | k + 1 => by simp [extSrcBase, extSrcBase_congr hi he k, he]

theorem srcByteGo_congr {a b : GuestMem} (hi : a.input = b.input) (he : a.extRegions = b.extRegions)
    (p : Nat) : ∀ k, srcByteGo a p k = srcByteGo b p k
  | 0 => by simp [srcByteGo, hi]
  | k + 1 => by simp [srcByteGo, extSrcBase_congr hi he k, he, srcByteGo_congr hi he p k]

theorem srcBytes_congr {a b : GuestMem} (hi : a.input = b.input) (he : a.extRegions = b.extRegions) :
    srcBytes a = srcBytes b := by
  simp only [srcBytes, he, extSrcBase_congr hi he]
  congr 2
  funext p
  exact srcByteGo_congr hi he p _

theorem MemRel.extSrcBase_eq {T : Marks} {a t : GuestMem} (h : MemRel T a t) :
    ∀ k, extSrcBase a k = extSrcBase t k
  | 0 => h.input.size
  | k + 1 => by
    simp only [extSrcBase, h.extSrcBase_eq k, h.extSize]
    split
    · rename_i hk; rw [(h.ext k hk).size]
    · rfl

/-- Structural layout `(vaddr, writable, size)` of `m.extRegions`, preserved by data writes. -/
def extMeta (m : GuestMem) : Array (UInt64 × Bool × Nat) :=
  m.extRegions.map fun r => (r.vaddr, r.writable, r.data.size)

theorem extMeta_size (m : GuestMem) : (extMeta m).size = m.extRegions.size := Array.size_map

theorem extMeta_set! (m : GuestMem) (idx : Nat) (da : ByteArray)
    (_hidx : idx < m.extRegions.size) (hsz : da.size = (m.extRegions[idx]!).data.size) :
    extMeta { m with extRegions := m.extRegions.set! idx { m.extRegions[idx]! with data := da } } = extMeta m := by
  unfold extMeta
  apply Array.ext
  · simp [array_set_bang_size]
  · intro k hk1 hk2
    rw [Array.size_map] at hk2
    rw [Array.getElem_map, Array.getElem_map]
    by_cases heq : idx = k
    · subst heq
      have hget : (m.extRegions.set! idx { m.extRegions[idx]! with data := da })[idx]'
          (by rw [array_set_bang_size]; exact hk2) = { m.extRegions[idx]! with data := da } := by
        rw [← getElem!_pos _ idx (by rw [array_set_bang_size]; exact hk2),
            getElem_bang_set_bang_self _ idx _ hk2]
      rw [hget, ← getElem!_pos m.extRegions idx hk2]
      simp [hsz]
    · have hget : (m.extRegions.set! idx { m.extRegions[idx]! with data := da })[k]'
          (by rw [array_set_bang_size]; exact hk2) = m.extRegions[k]'hk2 := by
        rw [← getElem!_pos _ k (by rw [array_set_bang_size]; exact hk2),
            getElem_bang_set_bang_ne _ idx k _ heq, getElem!_pos m.extRegions k hk2]
      rw [hget]

def padZeros (a : Array Nat) (sz : Nat) : Array Nat :=
  if a.size < sz then (Array.range sz).map (fun i => a.getD i 0) else a

theorem padZeros_size (a : Array Nat) (sz : Nat) : sz ≤ (padZeros a sz).size := by
  unfold padZeros; split
  · rw [Array.size_map, Array.size_range]; exact Nat.le_refl _
  · omega

theorem padZeros_getD (a : Array Nat) (sz j : Nat) : (padZeros a sz).getD j 0 = a.getD j 0 := by
  unfold padZeros; split
  · rename_i hlt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
    split
    · rfl
    · rename_i hge
      symm; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
  · rfl

/-- `n` zeros behind the array, in place. -/
def pushZeros : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => pushZeros n (a.push 0)

def pushZerosFast (n : Nat) (a : Array Nat) : Array Nat :=
  if n < 8 then pushZeros n a else pushZerosFast (n - 8) ((((((((a.push 0).push 0).push 0).push 0).push 0).push 0).push 0).push 0)
termination_by n

@[csimp] theorem pushZeros_eq_fast : @pushZeros = @pushZerosFast := by
  funext n a
  induction n using Nat.strongRecOn generalizing a with
  | _ n ih =>
    unfold pushZerosFast
    split
    · rfl
    · rename_i h
      rw [← ih (n - 8) (by omega)]
      conv => lhs; rw [show n = n - 8 + 8 by omega]
      rfl

theorem pushZeros_eq : ∀ (n : Nat) (a : Array Nat), pushZeros n a = a ++ Array.replicate n 0
  | 0, a => by simp [pushZeros]
  | n + 1, a => by
    rw [pushZeros, pushZeros_eq n]
    apply Array.ext'
    simp [List.replicate_succ]

/-- Single-allocation fast implementation of `padZeros`: avoids allocating `Array.range sz` + `.map`
    on 256 KiB stack / 64 KiB heap buffers. -/
def padZerosFast (a : Array Nat) (sz : Nat) : Array Nat :=
  if a.size < sz then
    if a.size == 0 then Array.replicate sz 0
    else pushZeros (sz - a.size) a
  else a

@[csimp] theorem padZeros_eq_fast : @padZeros = @padZerosFast := by
  funext a sz
  unfold padZeros padZerosFast
  split
  · rename_i hlt
    split
    · rename_i h0
      have ha0 : a.size = 0 := beq_iff_eq.mp h0
      apply Array.ext
      · simp only [Array.size_map, Array.size_range, Array.size_replicate]
      · intro i h1 h2
        rw [Array.getElem_map, Array.getElem_range, Array.getElem_replicate,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
        rfl
    · rw [pushZeros_eq]
      apply Array.ext
      · simp only [Array.size_map, Array.size_range, Array.size_append, Array.size_replicate]
        omega
      · intro i h1 h2
        rw [Array.getElem_map, Array.getElem_range]
        by_cases hi : i < a.size
        · rw [Array.getElem_append_left hi, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
          rfl
        · rw [Array.getElem_append_right (Nat.le_of_not_lt hi), Array.getElem_replicate,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
          rfl
  · rfl

theorem MemOk.pad {I : ByteArray} {a : Array Nat} {d : ByteArray} (h : MemOk I a d) (sz : Nat) :
    MemOk I (padZeros a sz) d := fun i hi => by rw [padZeros_getD]; exact h i hi

/-- Memory provenance is zero outside the stored prefix. Padding through the last byte
    written gives exactly the same observations as padding to the entire region. -/
theorem putSrc_pad_getD (a : Array Nat) (o n : Nat) (f : Nat → Nat) (i : Nat) :
    (putSrc (padZeros a (o + n)) o n f).getD i 0 =
      if o ≤ i ∧ i < o + n then f (i - o) else a.getD i 0 := by
  have := padZeros_size a (o + n)
  rw [putSrc_getD, padZeros_getD]
  split <;> split <;> first | rfl | omega

def ensureExt (ext : Array (Array Nat)) (cnt : Nat) : Array (Array Nat) :=
  if ext.size < cnt then (Array.range cnt).map (fun k => ext.getD k #[]) else ext

theorem ensureExt_size (ext : Array (Array Nat)) (cnt : Nat) : cnt ≤ (ensureExt ext cnt).size := by
  unfold ensureExt; split
  · rw [Array.size_map, Array.size_range]; exact Nat.le_refl _
  · omega

theorem ensureExt_getD (ext : Array (Array Nat)) (cnt k : Nat) :
    (ensureExt ext cnt).getD k #[] = ext.getD k #[] := by
  unfold ensureExt; split
  · rename_i hlt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
    split
    · rfl
    · rename_i hge
      symm; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
  · rfl

/-- Sources of the registers, of the bytes of the writable regions and of the registers each frame of the call stack saves. -/
structure Prov where
  regs  : Array Srcs
  stack : Array Nat
  heap  : Array Nat
  input : Array Nat
  fr    : Array (Srcs × Srcs × Srcs × Srcs) := #[]
  ext   : Array (Array Nat) := #[]
  deriving Inhabited

namespace Prov

def reg (S : Prov) (r : Reg) : Srcs := if r.toNat < 11 then S.regs.getD r.toNat #[] else #[]
def setReg (S : Prov) (r : Reg) (a : Srcs) : Prov := { S with regs := S.regs.set! r.toNat a }

def region (S : Prov) : MemRegionId → Array Nat
  | .stack => S.stack
  | .input => S.input
  | .heap => S.heap
  | .rodata => #[]

def put (S : Prov) (rid : MemRegionId) (o n : Nat) (f : Nat → Nat) : Prov :=
  match rid with
  | .stack => { S with stack := putSrc (padZeros S.stack (o + n)) o n f }
  | .input => { S with input := putSrc (padZeros S.input (o + n)) o n f }
  | .heap => { S with heap := putSrc (padZeros S.heap (o + n)) o n f }
  | .rodata => S

def loc (S : Prov) : SlotLoc → Array Nat
  | .flat rid => S.region rid
  | .ext idx  => S.ext.getD idx #[]

def putExtAt (S : Prov) (idx sz o n : Nat) (f : Nat → Nat) : Prov :=
  let ext1 := ensureExt S.ext (idx + 1)
  { S with ext := ext1.set! idx (putSrc (padZeros (ext1.getD idx #[]) sz) o n f) }

def putExtAtFast (S : Prov) (idx sz o n : Nat) (f : Nat → Nat) : Prov :=
  let ext := ensureExt S.ext (idx + 1)
  { S with ext := ext.modify idx fun a => putSrc (padZeros a sz) o n f }

@[csimp] theorem putExtAt_eq_fast : @putExtAt = @putExtAtFast := by
  funext S idx sz o n f
  have hi : idx < (ensureExt S.ext (idx + 1)).size := ensureExt_size _ _
  simp only [putExtAt, putExtAtFast, modify_eq_set_bang, getElem!_pos (ensureExt S.ext (idx + 1)) idx hi,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

def putLoc (S : Prov) (m : GuestMem) (l : SlotLoc) (o n : Nat) (f : Nat → Nat) : Prov :=
  match l with
  | .flat rid => S.put rid o n f
  | .ext idx  => S.putExtAt idx (m.extRegions[idx]!).data.size o n f

def dst (S : Prov) : SliceDst → Array Nat
  | .stack => S.stack
  | .input => S.input
  | .heap  => S.heap
  | .ext i => S.ext.getD i #[]

def putDst (S : Prov) (m : GuestMem) (d : SliceDst) (o n : Nat) (f : Nat → Nat) : Prov :=
  match d with
  | .stack => S.put .stack o n f
  | .input => S.put .input o n f
  | .heap  => S.put .heap o n f
  | .ext i => S.putExtAt i (m.extRegions[i]!).data.size o n f

end Prov

/-- **What the sources mean.** -/
structure Copy (S : Prov) (I : ByteArray) (s : VmState) : Prop where
  regs   : ∀ r : Nat, r < 11 → RegOk I (S.regs.getD r #[]) s.regs[r]!
  stack  : MemOk I S.stack s.mem.stack.data
  heap   : MemOk I S.heap s.mem.heap.data
  input  : MemOk I S.input s.mem.input.data
  frSize : S.fr.size = s.frames.size
  fr     : ∀ k, k < s.frames.size → RegOk I S.fr[k]!.1 s.frames[k]!.savedR6 ∧ RegOk I S.fr[k]!.2.1 s.frames[k]!.savedR7 ∧
    RegOk I S.fr[k]!.2.2.1 s.frames[k]!.savedR8 ∧ RegOk I S.fr[k]!.2.2.2 s.frames[k]!.savedR9
  ext    : ∀ idx, idx < s.mem.extRegions.size → MemOk I (S.ext.getD idx #[]) (s.mem.extRegions[idx]!).data

theorem Copy.reg {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) (r : Reg) : RegOk I (S.reg r) (s.getReg r) := by
  unfold Prov.reg
  split
  · rename_i hr; exact h.regs _ hr
  · exact RegOk.none

theorem Copy.congr {S : Prov} {I : ByteArray} {s s' : VmState} (h : Copy S I s) (h1 : s'.regs = s.regs) (h2 : s'.mem = s.mem) (h3 : s'.frames = s.frames) : Copy S I s' :=
  ⟨by rw [h1]; exact h.regs, by rw [h2]; exact h.stack, by rw [h2]; exact h.heap, by rw [h2]; exact h.input, by rw [h3]; exact h.frSize, by rw [h3]; exact h.fr,
   by rw [h2]; exact h.ext⟩

theorem Copy.setReg {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) (hsz : 11 ≤ s.regs.size) {r : Reg} (hr : r.toNat < 11) {a : Srcs} {v : UInt64} (hv : RegOk I a v) :
    Copy (S.setReg r a) I (s.setReg r v) := by
  refine ⟨fun q hq => ?_, h.stack, h.heap, h.input, h.frSize, h.fr, h.ext⟩
  show RegOk I ((S.regs.set! r.toNat a).getD q #[]) (s.regs.set! r.toNat v)[q]!
  rw [getD_set!]
  by_cases e : r.toNat = q
  · subst e
    rw [getElem_bang_set_bang_self s.regs _ v (by omega)]
    split
    · exact hv
    · rename_i g
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; exact RegOk.none
  · rw [if_neg (by omega), getElem_bang_set_bang_ne s.regs _ q v e]; exact h.regs q hq

theorem Copy.region {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) (rid : MemRegionId) : MemOk I (S.region rid) (getRegion s.mem rid).data := by
  cases rid
  · exact h.stack
  · exact h.input
  · exact h.heap
  · exact fun _ _ => SrcOk.none

theorem Copy.loc {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) (l : SlotLoc)
    (hl : ∀ idx, l = .ext idx → idx < s.mem.extRegions.size) :
    MemOk I (S.loc l) (getLoc s.mem l).data := by
  cases l with
  | flat rid => exact h.region rid
  | ext idx => exact h.ext idx (hl idx rfl)

/-- A located flat store. -/
theorem Copy.store {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) {rid : MemRegionId} {o : Nat} {w : MemWidth} {v : UInt64} {x : Srcs} {m' : GuestMem}
    (hs : storeAt s.mem rid o w v = some m') (hb : o + w.bytes.toNat ≤ (getRegion s.mem rid).data.size) (hx : RegOk I x v) :
    Copy (S.put rid o w.bytes.toNat fun i => x.getD i 0) I { s with mem := m' } := by
  cases rid <;> simp only [storeAt] at hs
  · split at hs <;> cases hs; exact ⟨h.regs, (h.stack.pad _).store hb hx, h.heap, h.input, h.frSize, h.fr, h.ext⟩
  · split at hs <;> cases hs; exact ⟨h.regs, h.stack, h.heap, (h.input.pad _).store hb hx, h.frSize, h.fr, h.ext⟩
  · split at hs <;> cases hs; exact ⟨h.regs, h.stack, (h.heap.pad _).store hb hx, h.input, h.frSize, h.fr, h.ext⟩
  · cases hs

theorem Copy.putExt {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s)
    {idx sz o n : Nat} {f : Nat → Nat} {da : ByteArray}
    (_hidx : idx < s.mem.extRegions.size)
    (hm : MemOk I (putSrc (padZeros (S.ext.getD idx #[]) sz) o n f) da) :
    Copy (S.putExtAt idx sz o n f) I
      { s with mem := { s.mem with extRegions := s.mem.extRegions.set! idx { s.mem.extRegions[idx]! with data := da } } } := by
  refine ⟨h.regs, h.stack, h.heap, h.input, h.frSize, h.fr, fun k hk => ?_⟩
  rw [array_set_bang_size] at hk
  simp only [Prov.putExtAt]
  have hszE := ensureExt_size S.ext (idx + 1)
  rw [getD_set!]
  by_cases heq : idx = k
  · subst heq
    rw [if_pos ⟨rfl, by omega⟩, getElem_bang_set_bang_self _ idx _ hk, ensureExt_getD]
    exact hm
  · rw [if_neg (fun hh => heq hh.1), getElem_bang_set_bang_ne _ idx k _ heq, ensureExt_getD]
    exact h.ext k hk

/-- A located store (flat or direct-mapped external account subregion). -/
theorem Copy.storeAll {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s)
    {mt : GuestMem} {l : SlotLoc} {o : Nat} {w : MemWidth} {v : UInt64} {x : Srcs} {m' : GuestMem}
    (hl : ∀ idx, l = .ext idx → idx < s.mem.extRegions.size ∧ (mt.extRegions[idx]!).data.size = (s.mem.extRegions[idx]!).data.size)
    (hs : storeAtAll s.mem l o w v = some m') (hb : o + w.bytes.toNat ≤ (getLoc s.mem l).data.size) (hx : RegOk I x v) :
    Copy (S.putLoc mt l o w.bytes.toNat fun i => x.getD i 0) I { s with mem := m' } := by
  cases l with
  | flat rid => exact h.store hs hb hx
  | ext idx =>
    obtain ⟨hidx, htsz⟩ := hl idx rfl
    simp only [storeAtAll] at hs
    split at hs
    rotate_left
    · cases hs
    cases hs
    simp only [Prov.putLoc, htsz]
    exact h.putExt hidx ((h.ext idx hidx |>.pad _).store hb hx)

/-! ## 4. One operation -/

/-- The sources after an operation that is no system call. -/
def provStep (P : PackedIrProg) (op : IrOpView) (t : VmState) (T : Marks) (S : Prov) : Prov :=
  match op with
  | .alu64Reg .mov dst src => S.setReg dst (S.reg src)
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _ | .endian _ dst | .lddw dst _ => S.setReg dst #[]
  | .ldx w dst src off =>
    match locateAll P.cfg t.mem w.bytes (t.getReg src + sextInt64 off.toInt) with
    | some (loc, o) =>
      if anyMarked (T.loc loc) o w then S.setReg dst (loadSrc (S.loc loc) (T.loc loc) (getLoc t.mem loc).data o w) else S.setReg dst #[]
    | none => S.setReg dst #[]
  | .stx w dst src off =>
    match locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
    | some (loc, o) => let x := S.reg src; S.putLoc t.mem loc o w.bytes.toNat fun i => x.getD i 0
    | none => S
  | .stImm w dst off _ =>
    match locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
    | some (loc, o) => S.putLoc t.mem loc o w.bytes.toNat fun _ => 0
    | none => S
  | .callImm _ | .callReg _ => { S.setReg 10 #[] with fr := S.fr.push (S.reg 6, S.reg 7, S.reg 8, S.reg 9) }
  | .exit =>
    if S.fr.size = 0 then S
    else
      let f := S.fr.back!
      { ((((S.setReg 6 f.1).setReg 7 f.2.1).setReg 8 f.2.2.1).setReg 9 f.2.2.2).setReg 10 #[] with fr := S.fr.pop }
  | _ => S

theorem Copy.call {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) (hsz : 11 ≤ s.regs.size) (v r10 : UInt64) (pc ret : Nat) :
    Copy { S.setReg 10 #[] with fr := S.fr.push (S.reg 6, S.reg 7, S.reg 8, S.reg 9) } I
      { s.setReg 10 v with frames := s.frames.push { savedR6 := s.getReg 6, savedR7 := s.getReg 7, savedR8 := s.getReg 8, savedR9 := s.getReg 9, savedR10 := r10, returnPc := ret }, pc := pc } := by
  have h1 := h.setReg hsz (r := 10) (by decide) (v := v) RegOk.none
  refine ⟨h1.regs, h1.stack, h1.heap, h1.input, by simp [h.frSize], fun k hk => ?_, h1.ext⟩
  simp only [Array.size_push] at hk
  by_cases g : k < s.frames.size
  · rw [getElem!_push_lt _ _ _ g, getElem!_push_lt _ _ _ (by rw [h.frSize]; exact g)]; exact h.fr k g
  · obtain rfl : k = s.frames.size := by omega
    rw [getElem!_push_eq]
    rw [← h.frSize, getElem!_push_eq]
    exact ⟨h.reg 6, h.reg 7, h.reg 8, h.reg 9⟩

theorem Copy.exit {S : Prov} {I : ByteArray} {s : VmState} (h : Copy S I s) (hsz : 11 ≤ s.regs.size) (hp : 0 < s.frames.size) (v : UInt64) (pc : Nat) :
    Copy { ((((S.setReg 6 S.fr.back!.1).setReg 7 S.fr.back!.2.1).setReg 8 S.fr.back!.2.2.1).setReg 9 S.fr.back!.2.2.2).setReg 10 #[] with fr := S.fr.pop } I
      { ((((s.setReg 6 s.frames.back!.savedR6).setReg 7 s.frames.back!.savedR7).setReg 8 s.frames.back!.savedR8).setReg 9 s.frames.back!.savedR9).setReg 10 v with
        frames := s.frames.pop, pc := pc } := by
  have hb := h.fr (s.frames.size - 1) (by omega)
  have e : S.fr[s.frames.size - 1]! = S.fr.back! := by rw [back!_eq, h.frSize]
  rw [e, ← back!_eq] at hb
  have z : ∀ (x : VmState) (r : Reg) (u : UInt64), 11 ≤ x.regs.size → 11 ≤ (x.setReg r u).regs.size := fun x r u hx => by
    show 11 ≤ (x.regs.set! _ _).size; rw [array_set_bang_size]; exact hx
  have z6 := z s 6 s.frames.back!.savedR6 hsz
  have z7 := z _ 7 s.frames.back!.savedR7 z6
  have z8 := z _ 8 s.frames.back!.savedR8 z7
  have z9 := z _ 9 s.frames.back!.savedR9 z8
  have h1 := ((((h.setReg hsz (r := 6) (by decide) hb.1).setReg z6 (r := 7) (by decide) hb.2.1).setReg z7 (r := 8) (by decide) hb.2.2.1).setReg z8 (r := 9) (by decide) hb.2.2.2).setReg z9
    (r := 10) (by decide) (v := v) RegOk.none
  refine ⟨h1.regs, h1.stack, h1.heap, h1.input, by simp [h.frSize], fun k hk => ?_, h1.ext⟩
  simp only [Array.size_pop] at hk
  rw [getElem!_pop _ _ hk, getElem!_pop _ _ (by rw [h.frSize]; exact hk)]
  exact h.fr k (by omega)

/-- **One operation moves the sources along (across flat and direct-mapped `extRegions`).** -/
theorem Copy.step {M : SysModel} {P : PackedIrProg} {sys : SyscallHandler} {op : IrOpView} {s s' : PackedIrState} {t t' : VmState} {T T' : Marks} {S : Prov} {I : ByteArray}
    (hc : Copy S I s.vm) (hrel : PrefixRel T s.vm t) (hns : ∀ h, op ≠ .callSyscall h) (h : cstepOp M P op t T = some (t', T')) (hms : mayStop T op = false)
    (hs : stepOpView P sys op s false = .cont s') : Copy (provStep P op t T S) I s'.vm := by
  have hsz : 11 ≤ s.vm.regs.size := by rw [hrel.regs.size]; exact hrel.regs.wf
  have hc1 : Copy S I { s.vm with cu := s.vm.cu - 1 } := hc.congr rfl rfl rfl
  have put : ∀ {dst : Reg} {a : Srcs} {v : UInt64} (st : PackedIrState) (n : Nat), st.vm = { s.vm with cu := s.vm.cu - 1 } → dst.toNat < 11 → RegOk I a v →
      Copy (S.setReg dst a) I (st.setReg dst v n).vm := fun st n e hd hv => by
    show Copy _ I { st.vm.setReg _ _ with pc := n }
    rw [e]
    exact (hc1.setReg hsz hd hv).congr rfl rfl rfl
  cases op with
  | alu64Imm aop dst imm | alu32Imm aop dst imm =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs
    split at h
    · rename_i hd
      split at hs
      · cases hs
      · cases hs; exact put _ _ rfl hd RegOk.none
    · cases h
  | alu32Reg aop dst src =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs
    split at h
    · rename_i hd
      split at hs
      · cases hs
      · cases hs; exact put _ _ rfl hd RegOk.none
    · cases h
  | alu64Reg aop dst src =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs
    split at h
    · rename_i hd
      split at hs
      · cases hs
      · rename_i v hv
        cases hs
        cases aop
        case mov =>
          simp only [evalAlu64, Option.some.injEq] at hv
          subst hv
          refine put _ _ rfl hd ?_
          exact hc.reg src
        all_goals exact put _ _ rfl hd RegOk.none
    · cases h
  | endian k dst | lddw dst imm =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs
    split at h
    · rename_i hd; cases hs; exact put _ _ rfl hd RegOk.none
    · cases h
  | ldx w dst src off =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs
    split at h
    · rename_i hd
      split at hs
      · cases hs
      rename_i v hv
      cases hs
      rw [show ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src = t.getReg src from hrel.getReg_eq src hd.2 _] at hv
      have hv : s.vm.mem.loadWithCfg P.cfg w (t.getReg src + sextInt64 off.toInt) = some v := hv
      rw [loadWithCfg_eq_locateAll, hrel.mem.locateAll_eq] at hv
      cases hl : locateAll P.cfg t.mem w.bytes (t.getReg src + sextInt64 off.toInt) with
      | none => simp only [hl, Option.map] at h; cases h
      | some p =>
        obtain ⟨loc, o⟩ := p
        obtain ⟨hb, hlB⟩ := locateAll_bound P.cfg t.mem w.bytes _ loc o hl
        rw [hl] at hv
        cases hv
        simp only [provStep, hl]
        obtain ⟨e1, _, e2⟩ := hrel.mem.srcAgree_all loc hlB
        have hlS : ∀ idx, loc = .ext idx → idx < s.vm.mem.extRegions.size := fun idx he => by
          rw [hrel.mem.extSize]; exact hlB idx he
        split
        · exact put _ _ rfl hd.1 (loadSrc_ok (hc.loc loc hlS) (by rw [e1]; exact hb) fun i hi hm => e2 i (by rw [← e1]; exact hi) hm)
        · exact put _ _ rfl hd.1 RegOk.none
    · rw [hms] at h; simp only [Bool.false_eq_true, and_false, ↓reduceIte] at h; cases h
  | stx w dst src off =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs
    split at h
    · rename_i hd
      split at hs
      · cases hs
      rename_i m' hv
      cases hs
      rw [show ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst = t.getReg dst from hrel.getReg_eq dst hd _] at hv
      rw [storeWithCfg_eq_locateAll] at hv
      rw [show locateAll P.cfg ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem w.bytes (t.getReg dst + sextInt64 off.toInt) = _ from hrel.mem.locateAll_eq _ _ _] at hv
      cases hl : locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
      | none => simp only [hl, Option.bind] at h; cases h
      | some p =>
        obtain ⟨loc, o⟩ := p
        obtain ⟨hb, hlB⟩ := locateAll_bound P.cfg t.mem w.bytes _ loc o hl
        rw [hl] at hv
        simp only [provStep, hl]
        obtain ⟨e1, _, _⟩ := hrel.mem.srcAgree_all loc hlB
        have hlS : ∀ idx, loc = .ext idx →
            idx < ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.extRegions.size ∧
            (t.mem.extRegions[idx]!).data.size = (({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.extRegions[idx]!).data.size := fun idx he => by
          have hi := hlB idx he
          exact ⟨by show idx < s.vm.mem.extRegions.size; rw [hrel.mem.extSize]; exact hi, (hrel.mem.ext idx hi).size.symm⟩
        exact (hc1.storeAll (mt := t.mem) (x := S.reg src) hlS hv
          (by show o + w.bytes.toNat ≤ (getLoc s.vm.mem loc).data.size; rw [e1]; exact hb)
          (hc1.reg src)).congr rfl rfl rfl
    · cases h
  | stImm w dst off imm =>
    simp only [cstepOp] at h
    simp only [stepOpView] at hs
    split at h
    · rename_i hd
      split at hs
      · cases hs
      rename_i m' hv
      cases hs
      rw [show ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst = t.getReg dst from hrel.getReg_eq dst hd _] at hv
      rw [storeWithCfg_eq_locateAll] at hv
      rw [show locateAll P.cfg ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem w.bytes (t.getReg dst + sextInt64 off.toInt) = _ from hrel.mem.locateAll_eq _ _ _] at hv
      cases hl : locateAll P.cfg t.mem w.bytes (t.getReg dst + sextInt64 off.toInt) with
      | none => simp only [hl, Option.bind] at h; cases h
      | some p =>
        obtain ⟨loc, o⟩ := p
        obtain ⟨hb, hlB⟩ := locateAll_bound P.cfg t.mem w.bytes _ loc o hl
        rw [hl] at hv
        simp only [provStep, hl]
        obtain ⟨e1, _, _⟩ := hrel.mem.srcAgree_all loc hlB
        have hlS : ∀ idx, loc = .ext idx →
            idx < ({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.extRegions.size ∧
            (t.mem.extRegions[idx]!).data.size = (({ s.vm with cu := s.vm.cu - 1 } : VmState).mem.extRegions[idx]!).data.size := fun idx he => by
          have hi := hlB idx he
          exact ⟨by show idx < s.vm.mem.extRegions.size; rw [hrel.mem.extSize]; exact hi, (hrel.mem.ext idx hi).size.symm⟩
        exact (hc1.storeAll (mt := t.mem) (x := #[]) hlS hv
          (by show o + w.bytes.toNat ≤ (getLoc s.vm.mem loc).data.size; rw [e1]; exact hb)
          RegOk.none).congr rfl rfl rfl
    · cases h
  | ja off | jcc64Imm c dst off imm | jcc64Reg c dst src off | jcc32Imm c dst off imm | jcc32Reg c dst src off =>
    simp only [stepOpView] at hs
    cases hs
    exact hc1.congr rfl rfl rfl
  | callImm tgt =>
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    cases hs
    exact hc1.call hsz _ _ _ _
  | callReg r =>
    simp only [stepOpView] at hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    cases hs
    exact hc1.call hsz _ _ _ _
  | exit =>
    simp only [stepOpView] at hs
    split at hs
    · rename_i hp; cases hs
      have hp : 0 < s.vm.frames.size := hp
      simp only [provStep]
      rw [if_neg (by rw [hc.frSize]; omega)]
      exact hc1.exit hsz hp _ _
    · cases hs
  | callSyscall h => exact absurd rfl (hns _)
  | _ => simp only [cstepOp] at h; cases h

#trjitt_verify_axioms padZeros_eq_fast
#trjitt_verify_axioms putSrc_pad_getD
#trjitt_verify_axioms Prov.putExtAt_eq_fast
#trjitt_verify_axioms Copy.step

end Trjitt.Ir.SlotSpec
#trjitt_verify_axioms Trjitt.Ir.SlotSpec.pushZeros_eq_fast
