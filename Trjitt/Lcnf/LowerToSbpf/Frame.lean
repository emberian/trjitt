import Trjitt.DiscreteExtRegions
import Trjitt.ElfRelocProofs

/-!
# The private words of the stack frame

A compiled function keeps variables that find no register in the top words of its stack frame:
word `i` is the eight bytes at `r10 - 8 * (i + 1)`. The runtime starts a program with
`r10 = 0x200001000`, the end of the first 4096-byte frame, so word `i` is at `slotAddr i`.

The source language has no access to these words: a function that uses `k` of them is evaluated on
`frameMask k mem`, the memory whose stack ends below them. The lemmas say that a load or store that
succeeds on the masked memory does the same on the whole memory and leaves the private words alone
(`load_of_mask`, `store_of_mask`), and that a private word holds what was stored in it, invisibly to
the source (`load_slot`, `store_slot`).
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-! ### Bytes -/

private theorem set!_extract_lt (d : ByteArray) (i n : Nat) (v : UInt8) (h : i < n) :
    (d.set! i v).extract 0 n = (d.extract 0 n).set! i v := by
  apply ByteArray.ext
  show (d.set! i v |>.extract 0 n).data = (d.extract 0 n).data.set! i v
  simp only [ByteArray.data_extract]
  show (d.data.set! i v).extract 0 n = _
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Array.size_extract] at h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_extract, Nat.zero_add]
    rw [Array.getElem_setIfInBounds (by omega), Array.getElem_setIfInBounds (by rw [Array.size_extract]; omega)]
    simp

private theorem set!_extract_ge (d : ByteArray) (i n : Nat) (v : UInt8) (h : n ≤ i) :
    (d.set! i v).extract 0 n = d.extract 0 n := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract]
  show (d.data.set! i v).extract 0 n = _
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Array.size_extract] at h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_extract, Nat.zero_add]
    rw [Array.getElem_setIfInBounds (by omega), ite_eq_right (by omega)]

private theorem extract_get! (d : ByteArray) (j n : Nat) (h : j < n) :
    (d.extract 0 n).get! j = d.get! j := by
  show (d.extract 0 n).data[j]! = d.data[j]!
  simp only [ByteArray.data_extract]
  by_cases hj : j < d.data.size
  · rw [getElem!_pos _ j (by rw [Array.size_extract]; omega), getElem!_pos _ j hj]; simp
  · rw [getElem!_neg _ j (by rw [Array.size_extract]; omega), getElem!_neg _ j hj]

private theorem writeBytesLE_extract_lt (d : ByteArray) (o n : Nat) (w : MemWidth) (v : UInt64)
    (h : o + w.bytes.toNat ≤ n) :
    (writeBytesLE d o w v).extract 0 n = writeBytesLE (d.extract 0 n) o w v := by
  cases w <;> simp only [MemWidth.bytes, UInt64.reduceToNat] at h <;> simp only [writeBytesLE] <;>
    repeat rw [set!_extract_lt _ _ _ _ (by omega)]

private theorem writeBytesLE_extract_ge (d : ByteArray) (o n : Nat) (w : MemWidth) (v : UInt64)
    (h : n ≤ o) : (writeBytesLE d o w v).extract 0 n = d.extract 0 n := by
  cases w <;> simp only [writeBytesLE] <;> repeat rw [set!_extract_ge _ _ _ _ (by omega)]

private theorem writeBytesLE_get!_out (d : ByteArray) (o j : Nat) (w : MemWidth) (v : UInt64)
    (h : j < o ∨ o + w.bytes.toNat ≤ j) : (writeBytesLE d o w v).get! j = d.get! j := by
  cases w <;> simp only [MemWidth.bytes, UInt64.reduceToNat] at h <;> simp only [writeBytesLE] <;>
    repeat rw [ElfReloc.get!_set!_ne _ _ _ _ (by omega)]

private theorem readU64LE_write_out (d : ByteArray) (o i : Nat) (w : MemWidth) (v : UInt64)
    (h : i + 8 ≤ o ∨ o + w.bytes.toNat ≤ i) :
    readU64LE (writeBytesLE d o w v) i = readU64LE d i :=
  ElfReloc.readU64LE_congr fun k hk => writeBytesLE_get!_out d o (i + k) w v (by omega)

private theorem readU64LE_write_self (d : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ d.size) :
    readU64LE (writeBytesLE d o .b8 v) o = v := by
  rw [Trjitt.DiscreteExtRegions.writeBytesLE_b8_eq_writeU64LE]
  exact ElfReloc.readU64LE_writeU64LE_self d o v h

/-- What a load of width `w` reads at offset `off` of a region. -/
private def readAt (d : ByteArray) (w : MemWidth) (off : Nat) : UInt64 :=
  match w with
  | .b1 => (d.get! off).toUInt64
  | .b2 => (readU16LE d off).toUInt64
  | .b4 => (readU32LE d off).toUInt64
  | .b8 => readU64LE d off

private theorem readAt_extract (d : ByteArray) (o n : Nat) (w : MemWidth)
    (h : o + w.bytes.toNat ≤ n) : readAt (d.extract 0 n) w o = readAt d w o := by
  have hb : ∀ k, k < w.bytes.toNat → (d.extract 0 n).get! (o + k) = d.get! (o + k) :=
    fun k hk => extract_get! d (o + k) n (by omega)
  cases w with
  | b1 => simp only [readAt]; exact congrArg _ (hb 0 (by decide))
  | b2 => simp only [readAt]; exact congrArg _ (ElfReloc.readU16LE_congr hb)
  | b4 => simp only [readAt]; exact congrArg _ (ElfReloc.readU32LE_congr hb)
  | b8 => exact ElfReloc.readU64LE_congr hb

/-! ### Regions -/

/-- No access lies in both regions. -/
def _root_.Trjitt.Sbpf.MemRegion.Apart (r s : MemRegion) : Prop :=
  ∀ va len off, 0 < len.toNat → s.offsetOf va len = some off → r.offsetOf va len = none

private theorem offsetOf_congr {r s : MemRegion} (hv : r.vaddr = s.vaddr)
    (hd : r.data.size = s.data.size) (va len : UInt64) : r.offsetOf va len = s.offsetOf va len := by
  unfold MemRegion.offsetOf; rw [hv, hd]

private theorem apart_congr {r r' s s' : MemRegion} (h : r.Apart s) (hv : r'.vaddr = r.vaddr)
    (hd : r'.data.size = r.data.size) (hv' : s'.vaddr = s.vaddr)
    (hd' : s'.data.size = s.data.size) : r'.Apart s' := fun va len off hl hs => by
  rw [offsetOf_congr hv hd]
  exact h va len off hl (by rw [← offsetOf_congr hv' hd']; exact hs)

private theorem offsetOf_some {r : MemRegion} {va len : UInt64} {off : Nat}
    (h : r.offsetOf va len = some off) :
    va ≥ r.vaddr ∧ off = (va - r.vaddr).toNat ∧ off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  dsimp only at h
  split at h
  · split at h
    · rename_i h1 h2; cases h; exact ⟨h1, rfl, h2⟩
    · cases h
  · cases h

/-- A region that starts at or after the end of another is apart from it. -/
theorem _root_.Trjitt.Sbpf.MemRegion.Apart.of_le {r s : MemRegion}
    (h : s.vaddr.toNat + s.data.size ≤ r.vaddr.toNat) : r.Apart s := fun va len off hl hs => by
  obtain ⟨h1, h2, h3⟩ := offsetOf_some hs
  unfold MemRegion.offsetOf
  dsimp only
  have hge := UInt64.le_iff_toNat_le.mp h1
  rw [UInt64.toNat_sub_of_le _ _ h1] at h2
  rw [ite_eq_right_iff.mpr]
  intro h4
  have := UInt64.le_iff_toNat_le.mp h4
  omega

/-- A region that ends at or before the start of another is apart from it. -/
theorem _root_.Trjitt.Sbpf.MemRegion.Apart.of_ge {r s : MemRegion}
    (h : r.vaddr.toNat + r.data.size ≤ s.vaddr.toNat) : r.Apart s := fun va len off hl hs => by
  obtain ⟨h1, h2, h3⟩ := offsetOf_some hs
  have hge := UInt64.le_iff_toNat_le.mp h1
  cases hr : r.offsetOf va len with
  | none => rfl
  | some o =>
    obtain ⟨h4, h5, h6⟩ := offsetOf_some hr
    rw [UInt64.toNat_sub_of_le _ _ h4] at h5
    have := UInt64.le_iff_toNat_le.mp h4
    omega

/-! ### The stack frame the runtime provides -/

/-- The address of private word `i`. -/
def slotAddr (i : Nat) : UInt64 := UInt64.ofNat (0x200001000 - 8 * (i + 1))

/-- The offset of private word `i` from the frame pointer `r10`. -/
def slotOff (i : Nat) : Int16 := Int16.ofInt (-(8 * (i + 1) : Nat))

/-- The frame pointer with which the runtime starts a program. -/
def entryFp : UInt64 := 0x200001000

theorem slotAddr_eq : ∀ i < 512,
    entryFp + Int64.toUInt64 (Int64.ofInt (slotOff i).toInt) = slotAddr i := by decide +kernel

private theorem slotAddr_offset : ∀ i < 512, slotAddr i ≥ 0x200000000 ∧
    (slotAddr i - 0x200000000).toNat = 4096 - 8 * (i + 1) := by decide +kernel

/-- The stack region as the runtime sets it up: at `0x200000000`, writable, holding at least the
    first frame, and apart from every other region. -/
structure StackOk (m : GuestMem) : Prop where
  base : m.stack.vaddr = 0x200000000
  size : 4096 ≤ m.stack.data.size
  writable : m.stack.writable = true
  input : m.input.Apart m.stack
  heap : m.heap.Apart m.stack
  rodata : m.rodata.Apart m.stack
  ext : ∀ i < m.extRegions.size, (m.extRegions[i]!).Apart m.stack

/-- The memory without the top `k` words of the first stack frame and everything above them. -/
def frameMask (k : Nat) (m : GuestMem) : GuestMem :=
  if k = 0 then m
  else { m with stack := { m.stack with data := m.stack.data.extract 0 (4096 - 8 * k) } }

@[simp] theorem frameMask_zero (m : GuestMem) : frameMask 0 m = m := rfl

/-- What a function that uses `k` private words needs of memory: nothing when `k = 0`. -/
def FrameOk (k : Nat) (m : GuestMem) : Prop := k = 0 ∨ (k ≤ 512 ∧ StackOk m)

/-- The content of private word `i`. -/
def slotVal (m : GuestMem) (i : Nat) : UInt64 := readU64LE m.stack.data (4096 - 8 * (i + 1))

/-! ### Accesses of the source program -/

private theorem findExt_some {exts : Array MemRegion} {va len : UInt64} :
    ∀ {n i idx off : Nat}, exts.size - i ≤ n → findExtRegionIdxGo exts va len i = some (idx, off) →
      idx < exts.size ∧ (exts[idx]!).offsetOf va len = some off
  | n, i, idx, off, hn, h => by
    unfold findExtRegionIdxGo at h
    split at h
    · rename_i hi
      split at h
      · rename_i o ho
        cases h
        exact ⟨hi, by rw [getElem!_pos _ i hi]; exact ho⟩
      · match n with
        | 0 => omega
        | n + 1 => exact findExt_some (n := n) (by omega) h
    · cases h

private theorem bytes_pos (w : MemWidth) : 0 < w.bytes.toNat := by cases w <;> decide

private theorem load_eq (m : GuestMem) (w : MemWidth) (va : UInt64) : m.load w va =
    match m.stack.offsetOf va w.bytes with
    | some off => some (readAt m.stack.data w off)
    | none =>
      match m.input.offsetOf va w.bytes with
      | some off => some (readAt m.input.data w off)
      | none =>
        match m.heap.offsetOf va w.bytes with
        | some off => some (readAt m.heap.data w off)
        | none =>
          match m.rodata.offsetOf va w.bytes with
          | some off => some (readAt m.rodata.data w off)
          | none => loadExtRegions m.extRegions w va := by
  unfold GuestMem.load readAt
  dsimp only
  cases m.stack.offsetOf va w.bytes <;> cases m.input.offsetOf va w.bytes <;>
    cases m.heap.offsetOf va w.bytes <;> cases m.rodata.offsetOf va w.bytes <;> cases w <;>
    dsimp only <;> (try rfl) <;>
    (unfold loadExtRegions; split <;> rfl)

/-- The part of the stack the source sees, as offsets. -/
private theorem mask_offset {m : GuestMem} {n : Nat} {va len : UInt64} {off : Nat}
    (h : ({ m.stack with data := m.stack.data.extract 0 n } : MemRegion).offsetOf va len = some off) :
    m.stack.offsetOf va len = some off ∧ off + len.toNat ≤ n := by
  obtain ⟨h1, h2, h3⟩ := offsetOf_some h
  simp only [ByteArray.size_extract] at h1 h2 h3
  unfold MemRegion.offsetOf
  dsimp only
  rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)]
  exact ⟨by rw [h2], by omega⟩

/-- A load that succeeds for the source reads the same value from the whole memory. -/
theorem load_of_mask {k : Nat} {m : GuestMem} (hf : FrameOk k m) {w : MemWidth} {va v : UInt64}
    (h : (frameMask k m).load w va = some v) : m.load w va = some v := by
  rcases hf with rfl | ⟨_, hs⟩
  · exact h
  by_cases hk : k = 0
  · subst hk; exact h
  unfold frameMask at h
  rw [ite_eq_right hk, load_eq] at h
  rw [load_eq]
  dsimp only at h
  have hb := bytes_pos w
  split at h
  · rename_i off ho
    obtain ⟨h1, h2⟩ := mask_offset ho
    rw [h1]; dsimp only
    rwa [readAt_extract _ _ _ _ h2] at h
  · have key : ∀ r : MemRegion, r.Apart m.stack → ∀ o, r.offsetOf va w.bytes = some o →
        m.stack.offsetOf va w.bytes = none := fun r hr o ho => by
      cases hst : m.stack.offsetOf va w.bytes with
      | none => rfl
      | some o' => rw [hr va _ o' hb hst] at ho; cases ho
    cases hi : m.input.offsetOf va w.bytes with
    | some o => rw [key _ hs.input o hi]; simpa only [hi] using h
    | none =>
      simp only [hi] at h ⊢
      cases hh : m.heap.offsetOf va w.bytes with
      | some o => rw [key _ hs.heap o hh]; simpa only [hh] using h
      | none =>
        simp only [hh] at h ⊢
        cases hr : m.rodata.offsetOf va w.bytes with
        | some o => rw [key _ hs.rodata o hr]; simpa only [hr] using h
        | none =>
          simp only [hr] at h ⊢
          have hx := h
          unfold loadExtRegions at hx
          split at hx
          · cases hx
          · split at hx
            · cases hx
            · rename_i idx off hfind
              obtain ⟨hlt, ho⟩ := findExt_some (Nat.le_refl _) hfind
              rw [key _ (hs.ext idx hlt) off ho]
              exact h

/-- A store that succeeds for the source does the same to the whole memory, keeps the layout and
    leaves the private words alone. -/
theorem store_of_mask {k : Nat} {m : GuestMem} (hf : FrameOk k m) {w : MemWidth} {va v : UInt64}
    {s : GuestMem} (h : (frameMask k m).store w va v = some s) :
    ∃ m', m.store w va v = some m' ∧ frameMask k m' = s ∧ FrameOk k m' ∧
      ∀ i < k, slotVal m' i = slotVal m i := by
  rcases hf with rfl | ⟨hk512, hs⟩
  · exact ⟨s, h, rfl, .inl rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  by_cases hk : k = 0
  · subst hk; exact ⟨s, h, rfl, .inl rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  unfold frameMask at h
  rw [ite_eq_right hk] at h
  unfold GuestMem.store at h ⊢
  dsimp only at h ⊢
  have hb := bytes_pos w
  have hmask : ∀ m' : GuestMem, frameMask k m' =
      { m' with stack := { m'.stack with data := m'.stack.data.extract 0 (4096 - 8 * k) } } :=
    fun m' => by unfold frameMask; rw [ite_eq_right hk]
  have key : ∀ r : MemRegion, r.Apart m.stack → ∀ o, r.offsetOf va w.bytes = some o →
      m.stack.offsetOf va w.bytes = none := fun r hr o ho => by
    cases hst : m.stack.offsetOf va w.bytes with
    | none => rfl
    | some o' => rw [hr va _ o' hb hst] at ho; cases ho
  split at h
  · rename_i off ho
    obtain ⟨h1, h2⟩ := mask_offset ho
    simp only [h1, hs.writable, ↓reduceIte, Option.some.injEq] at h ⊢
    have hsz := writeBytesLE_size m.stack.data off w v
    refine ⟨_, rfl, ?_, .inr ⟨hk512, ?_⟩, fun i hi => ?_⟩
    · rw [hmask, ← h]
      simp only [writeBytesLE_extract_lt _ _ _ _ _ h2]
    · exact ⟨hs.base, by simpa only [hsz] using hs.size, rfl,
        apart_congr hs.input rfl rfl rfl hsz, apart_congr hs.heap rfl rfl rfl hsz,
        apart_congr hs.rodata rfl rfl rfl hsz, fun i hi => apart_congr (hs.ext i hi) rfl rfl rfl hsz⟩
    · unfold slotVal
      exact readU64LE_write_out _ _ _ _ _ (.inr (by omega))
  · cases hi : m.input.offsetOf va w.bytes with
    | some o =>
      rw [key _ hs.input o hi]
      simp only [hi] at h ⊢
      split at h
      · rename_i hw
        simp only [Option.some.injEq] at h
        have hsz := writeBytesLE_size m.input.data o w v
        rw [ite_eq_left hw]
        exact ⟨_, rfl, by rw [hmask, ← h], .inr ⟨hk512, hs.base, hs.size, hs.writable,
          apart_congr hs.input rfl hsz rfl rfl, hs.heap, hs.rodata, hs.ext⟩, fun _ _ => rfl⟩
      · cases h
    | none =>
      simp only [hi] at h ⊢
      cases hh : m.heap.offsetOf va w.bytes with
      | some o =>
        rw [key _ hs.heap o hh]
        simp only [hh] at h ⊢
        split at h
        · rename_i hw
          simp only [Option.some.injEq] at h
          have hsz := writeBytesLE_size m.heap.data o w v
          rw [ite_eq_left hw]
          exact ⟨_, rfl, by rw [hmask, ← h], .inr ⟨hk512, hs.base, hs.size, hs.writable,
            hs.input, apart_congr hs.heap rfl hsz rfl rfl, hs.rodata, hs.ext⟩, fun _ _ => rfl⟩
        · cases h
      | none =>
        simp only [hh] at h ⊢
        split at h
        · cases h
        · rename_i hne
          cases hr : m.rodata.offsetOf va w.bytes with
          | some o => simp only [hr] at h; cases h
          | none =>
            simp only [hr] at h ⊢
            cases hx : storeExtRegions m.extRegions w va v with
            | none => simp only [hx] at h; cases h
            | some exts' =>
              simp only [hx, Option.some.injEq] at h
              have hx' := hx
              unfold storeExtRegions at hx'
              split at hx'
              · cases hx'
              · split at hx'
                · cases hx'
                · rename_i idx off hfind
                  obtain ⟨hlt, ho⟩ := findExt_some (Nat.le_refl _) hfind
                  dsimp only at hx'
                  split at hx'
                  · rw [key _ (hs.ext idx hlt) off ho]
                    simp only [hx]
                    rw [ite_eq_right hne]
                    cases hx'
                    refine ⟨_, rfl, by rw [hmask, ← h], .inr ⟨hk512, hs.base, hs.size, hs.writable,
                      hs.input, hs.heap, hs.rodata, fun i hi => ?_⟩, fun _ _ => rfl⟩
                    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hi ⊢
                    by_cases he : idx = i
                    · subst he
                      rw [getElem!_pos _ idx (by simpa using hi), Array.getElem_setIfInBounds_self]
                      exact apart_congr (hs.ext idx hi) rfl (writeBytesLE_size _ _ _ _) rfl rfl
                    · rw [getElem!_pos _ i (by simpa using hi), Array.getElem_setIfInBounds_ne (h := he),
                        ← getElem!_pos m.extRegions i hi]
                      · exact hs.ext i hi
                      · exact hi
                  · cases hx'

/-- A function without private words sees the whole memory, so its faults are the machine's. -/
theorem load_none_of_mask {k : Nat} {m : GuestMem} (hk : k = 0) {w : MemWidth} {va : UInt64}
    (h : (frameMask k m).load w va = none) : m.load w va = none := by subst hk; exact h

theorem store_none_of_mask {k : Nat} {m : GuestMem} (hk : k = 0) {w : MemWidth} {va v : UInt64}
    (h : (frameMask k m).store w va v = none) : m.store w va v = none := by subst hk; exact h

/-! ### Accesses to the private words -/

private theorem slot_offsetOf {m : GuestMem} (hs : StackOk m) {i : Nat} (hi : i < 512) :
    m.stack.offsetOf (slotAddr i) MemWidth.b8.bytes = some (4096 - 8 * (i + 1)) := by
  obtain ⟨h1, h2⟩ := slotAddr_offset i hi
  have hsz := hs.size
  have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
  unfold MemRegion.offsetOf
  dsimp only
  rw [hs.base, ite_eq_left h1, h2, h8, ite_eq_left (by omega)]

theorem load_slot {k : Nat} {m : GuestMem} (hf : FrameOk k m) {i : Nat} (hi : i < k) :
    m.load .b8 (slotAddr i) = some (slotVal m i) := by
  rcases hf with rfl | ⟨hk, hs⟩
  · exact absurd hi (Nat.not_lt_zero i)
  rw [load_eq, slot_offsetOf hs (by omega)]
  rfl

theorem store_slot {k : Nat} {m : GuestMem} (hf : FrameOk k m) {i : Nat} (hi : i < k) (v : UInt64) :
    ∃ m', m.store .b8 (slotAddr i) v = some m' ∧ frameMask k m' = frameMask k m ∧ FrameOk k m' ∧
      slotVal m' i = v ∧ ∀ j < k, j ≠ i → slotVal m' j = slotVal m j := by
  rcases hf with rfl | ⟨hk, hs⟩
  · exact absurd hi (Nat.not_lt_zero i)
  have hsz := writeBytesLE_size m.stack.data (4096 - 8 * (i + 1)) .b8 v
  have hsize := hs.size
  refine ⟨{ m with stack := { m.stack with
    data := writeBytesLE m.stack.data (4096 - 8 * (i + 1)) .b8 v } }, ?_, ?_, .inr ⟨hk, ?_⟩, ?_, ?_⟩
  · unfold GuestMem.store
    dsimp only
    rw [slot_offsetOf hs (by omega)]
    simp only [hs.writable, ↓reduceIte]
  · unfold frameMask
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    rw [writeBytesLE_extract_ge _ _ _ _ _ (by omega)]
  · exact ⟨hs.base, by simpa only [hsz] using hs.size, hs.writable,
      apart_congr hs.input rfl rfl rfl hsz, apart_congr hs.heap rfl rfl rfl hsz,
      apart_congr hs.rodata rfl rfl rfl hsz, fun i hi => apart_congr (hs.ext i hi) rfl rfl rfl hsz⟩
  · unfold slotVal
    exact readU64LE_write_self m.stack.data _ v (by omega)
  · intro j hj hne
    unfold slotVal
    exact readU64LE_write_out m.stack.data (4096 - 8 * (i + 1)) (4096 - 8 * (j + 1)) .b8 v
      (by have : MemWidth.b8.bytes.toNat = 8 := rfl; omega)

#trjitt_verify_axioms Trjitt.Lcnf.load_of_mask
#trjitt_verify_axioms Trjitt.Lcnf.store_of_mask
#trjitt_verify_axioms Trjitt.Lcnf.load_slot
#trjitt_verify_axioms Trjitt.Lcnf.store_slot

end Trjitt.Lcnf
