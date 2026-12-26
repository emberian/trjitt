import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr

/-!
# Byte-level non-interference for guest memory (`Trjitt.Ir.SlotSpec`)

Foundation of the per-slot partial evaluator (`Trjitt.Ir.SlotSpecialize`).

Two runs of the same program are compared: the *template* run over the frozen per-slot image
and the *actual* run of one call. They differ only in bytes the slot environment declares
unknown. A byte-per-byte *marker* array records which bytes may differ (`0` = known equal).

This file provides:
* `locate`: the region and host offset a guest access resolves to, a function of the region
  shapes only, with `loadWithCfg` and `storeWithCfg` factored through it;
* `Agree`/`markBytes` lemmas: how `writeBytesLE` and marker updates act on a single byte;
* `RegionRel`: equality of two regions off the marked bytes, preserved by stores and
  sufficient for equal loads from unmarked bytes.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf

/-- Keep word reads visible to the compiler even though the original wrapper predates
    the slab replacements in PackedIr. -/
@[inline] def readRegionBytesFast (r : MemRegion) (w : MemWidth) (off : Nat) : UInt64 :=
  match w with
  | .b1 => (r.data.get! off).toUInt64
  | .b2 => (readU16LEFast r.data off).toUInt64
  | .b4 => (readU32LEFast r.data off).toUInt64
  | .b8 => readU64LEFast r.data off

@[csimp] theorem readRegionBytes_eq_fast : @readRegionBytes = @readRegionBytesFast := by
  funext r w off
  cases w <;> simp only [readRegionBytes, readRegionBytesFast, sbpf_readU16LE_eq_fast,
    sbpf_readU32LE_eq_fast, sbpf_readU64LE_eq_fast]

/-- Array.modify releases the array's reference to the element during the update. -/
theorem modify_eq_set_bang {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (f : α → α) :
    xs.modify i f = xs.set! i (f xs[i]!) := by
  by_cases h : i < xs.size
  · simp only [Array.modify, Array.modifyM, h, ↓reduceDIte, getElem!_pos,
      Array.set!_eq_setIfInBounds, Array.setIfInBounds]; rfl
  · simp only [Array.modify, Array.modifyM, h, ↓reduceDIte,
      Array.set!_eq_setIfInBounds, Array.setIfInBounds]; rfl

/-! ## 1. Single-byte lemmas -/

theorem get!_set! (b : ByteArray) (i j : Nat) (v : UInt8) :
    (b.set! i v).get! j = if i = j ∧ i < b.size then v else b.get! j := by
  by_cases hij : i = j
  · subst hij
    by_cases h : i < b.size
    · simp only [h, and_self, ↓reduceIte]
      exact getElem_bang_set_bang_self b.data i v h
    · simp only [h, and_false, ↓reduceIte]
      have hnoop : b.data.set! i v = b.data := by
        simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds]
        split
        · rename_i h'; exact absurd h' h
        · rfl
      show (b.data.set! i v)[i]! = b.data[i]!
      rw [hnoop]
  · simp only [hij, false_and, ↓reduceIte]
    exact getElem_bang_set_bang_ne b.data i j v hij

theorem ite_of_not {c : Prop} [Decidable c] {α : Sort _} (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  simp only [hc, ↓reduceIte]

theorem get!_oob (b : ByteArray) (i : Nat) (h : ¬ i < b.size) : b.get! i = 0 := by
  show b.data[i]! = 0
  rw [getElem!_neg b.data i h]; rfl

theorem get!_eq_of_oob (a t : ByteArray) (hsz : a.size = t.size) (i : Nat) (h : ¬ i < t.size) :
    a.get! i = t.get! i := by
  rw [get!_oob a i (by omega), get!_oob t i h]

@[simp] theorem bytes_toNat_b1 : (MemWidth.b1).bytes.toNat = 1 := rfl
@[simp] theorem bytes_toNat_b2 : (MemWidth.b2).bytes.toNat = 2 := rfl
@[simp] theorem bytes_toNat_b4 : (MemWidth.b4).bytes.toNat = 4 := rfl
@[simp] theorem bytes_toNat_b8 : (MemWidth.b8).bytes.toNat = 8 := rfl

theorem bytes_toNat_pos (w : MemWidth) : 0 < w.bytes.toNat := by cases w <;> decide

/-- A write leaves every byte outside `[off, off + w)` unchanged. -/
theorem writeBytesLE_get!_out (b : ByteArray) (off : Nat) (w : MemWidth) (v : UInt64) (i : Nat)
    (h : i < off ∨ off + w.bytes.toNat ≤ i) :
    (writeBytesLE b off w v).get! i = b.get! i := by
  cases w <;> simp only [bytes_toNat_b1, bytes_toNat_b2, bytes_toNat_b4, bytes_toNat_b8] at h <;>
    simp only [writeBytesLE, get!_set!] <;>
    repeat (rw [ite_of_not (fun hc => by omega)])

/-- Writing the same value into two equally sized arrays makes them agree on `[off, off + w)`
    and keeps them agreeing wherever they already did. -/
theorem writeBytesLE_get!_same (a t : ByteArray) (hsz : a.size = t.size) (off : Nat)
    (w : MemWidth) (v : UInt64) (i : Nat)
    (h : a.get! i = t.get! i ∨ (off ≤ i ∧ i < off + w.bytes.toNat)) :
    (writeBytesLE a off w v).get! i = (writeBytesLE t off w v).get! i := by
  have hin : (off ≤ i ∧ i < off + w.bytes.toNat) → ¬ i < t.size → a.get! i = t.get! i :=
    fun _ hlt => get!_eq_of_oob a t hsz i hlt
  cases w <;> simp only [bytes_toNat_b1, bytes_toNat_b2, bytes_toNat_b4, bytes_toNat_b8] at h hin <;>
    simp only [writeBytesLE, get!_set!, ByteArray.size_set!, hsz] <;>
    (repeat' split) <;>
    first
      | rfl
      | (rcases h with h | h
         · exact h
         · exact hin h (by omega))

/-! ## 2. Marker arrays (one byte per guest byte, `0` = known equal) -/

/-- Set the markers of `[off, off + w)` to `x`. -/
def markBytes (b : ByteArray) (off : Nat) (w : MemWidth) (x : UInt8) : ByteArray :=
  match w with
  | .b1 => b.set! off x
  | .b2 => (b.set! off x).set! (off + 1) x
  | .b4 => (((b.set! off x).set! (off + 1) x).set! (off + 2) x).set! (off + 3) x
  | .b8 =>
    (((((((b.set! off x).set! (off + 1) x).set! (off + 2) x).set! (off + 3) x).set! (off + 4) x).set!
      (off + 5) x).set! (off + 6) x).set! (off + 7) x

/-- The evaluator writes Boolean marks. Replicate the byte across a word to take the
    same slab store as the data, retaining bytewise behavior for other marker values. -/
def markBytesFast (b : ByteArray) (off : Nat) (w : MemWidth) (x : UInt8) : ByteArray :=
  if x = 0 then writeBytesLE b off w 0
  else if x = 1 then writeBytesLE b off w 0x0101010101010101
  else markBytes b off w x

@[csimp] theorem markBytes_eq_fast : @markBytes = @markBytesFast := by
  funext b off w x
  unfold markBytesFast
  split
  · subst x; cases w <;> rfl
  split
  · subst x; cases w <;> rfl
  · rfl

@[simp] theorem markBytes_size (b : ByteArray) (off : Nat) (w : MemWidth) (x : UInt8) :
    (markBytes b off w x).size = b.size := by
  cases w <;> simp [markBytes, ByteArray.size_set!]

theorem markBytes_get!_out (b : ByteArray) (off : Nat) (w : MemWidth) (x : UInt8) (i : Nat)
    (h : i < off ∨ off + w.bytes.toNat ≤ i) :
    (markBytes b off w x).get! i = b.get! i := by
  cases w <;> simp only [bytes_toNat_b1, bytes_toNat_b2, bytes_toNat_b4, bytes_toNat_b8] at h <;>
    simp only [markBytes, get!_set!] <;>
    repeat (rw [ite_of_not (fun hc => by omega)])

theorem markBytes_get!_in (b : ByteArray) (off : Nat) (w : MemWidth) (x : UInt8) (i : Nat)
    (hlt : i < b.size) (h : off ≤ i ∧ i < off + w.bytes.toNat) :
    (markBytes b off w x).get! i = x := by
  cases w <;> simp only [bytes_toNat_b1, bytes_toNat_b2, bytes_toNat_b4, bytes_toNat_b8] at h <;>
    simp only [markBytes, get!_set!, ByteArray.size_set!] <;>
    (repeat' split) <;>
    first
      | rfl
      | omega

/-- Whether any marker in `[off, off + w)` is set. -/
def anyMarked (b : ByteArray) (off : Nat) (w : MemWidth) : Bool :=
  match w with
  | .b1 => b.get! off != 0
  | .b2 => b.get! off != 0 || b.get! (off + 1) != 0
  | .b4 => b.get! off != 0 || b.get! (off + 1) != 0 || b.get! (off + 2) != 0 || b.get! (off + 3) != 0
  | .b8 =>
    b.get! off != 0 || b.get! (off + 1) != 0 || b.get! (off + 2) != 0 || b.get! (off + 3) != 0 ||
    b.get! (off + 4) != 0 || b.get! (off + 5) != 0 || b.get! (off + 6) != 0 || b.get! (off + 7) != 0

theorem anyMarked_false (b : ByteArray) (off : Nat) (w : MemWidth) (h : anyMarked b off w = false)
    (k : Nat) (hk : k < w.bytes.toNat) : b.get! (off + k) = 0 := by
  cases w <;> simp only [bytes_toNat_b1, bytes_toNat_b2, bytes_toNat_b4, bytes_toNat_b8] at hk <;>
    simp only [anyMarked, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  · have : k = 0 := by omega
    subst this; exact h
  · obtain ⟨h0, h1⟩ := h
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> assumption
  · obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A read depends only on the bytes of `[off, off + w)`. -/
theorem readRegionBytes_congr (a t : MemRegion) (w : MemWidth) (off : Nat)
    (h : ∀ k, k < w.bytes.toNat → a.data.get! (off + k) = t.data.get! (off + k)) :
    readRegionBytes a w off = readRegionBytes t w off := by
  cases w <;> simp only [bytes_toNat_b1, bytes_toNat_b2, bytes_toNat_b4, bytes_toNat_b8] at h
  · have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readRegionBytes, h0]
  · have h0 := h 0 (by omega); have h1 := h 1 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readRegionBytes, readU16LE, h0, h1]
  · have h0 := h 0 (by omega); have h1 := h 1 (by omega)
    have h2 := h 2 (by omega); have h3 := h 3 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readRegionBytes, readU32LE, h0, h1, h2, h3]
  · have h0 := h 0 (by omega); have h1 := h 1 (by omega)
    have h2 := h 2 (by omega); have h3 := h 3 (by omega)
    have h4 := h 4 (by omega); have h5 := h 5 (by omega)
    have h6 := h 6 (by omega); have h7 := h 7 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [readRegionBytes, readU64LE, readU32LE, Nat.add_assoc, Nat.reduceAdd,
      h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## 3. `locate`: where a guest access lands -/

/-- Region and host offset of `[addr, addr + len)` in Solana priority order
    (`stack → input → heap → rodata`), honouring v0 stack frame gaps. Depends only on the
    region base addresses and lengths. -/
def locate (cfg : AgaveConfig) (m : GuestMem) (len addr : UInt64) : Option (MemRegionId × Nat) :=
  let rest : Option (MemRegionId × Nat) :=
    match m.input.offsetOf addr len with
    | some o => some (.input, o)
    | none =>
      match m.heap.offsetOf addr len with
      | some o => some (.heap, o)
      | none =>
        match m.rodata.offsetOf addr len with
        | some o => some (.rodata, o)
        | none => none
  if !cfg.enableStackFrameGaps then
    match m.stack.offsetOf addr len with
    | some o => some (.stack, o)
    | none => rest
  else
    match m.stack.offsetOfGapped cfg.stackFrameSize addr len with
    | some o => some (.stack, o)
    | none => if m.stack.isStackGapFault cfg addr len then none else rest

/-- Store at an already located host offset (`rodata` and read-only regions reject). -/
def storeAt (m : GuestMem) (rid : MemRegionId) (off : Nat) (w : MemWidth) (val : UInt64) :
    Option GuestMem :=
  match rid with
  | .stack =>
    if m.stack.writable then
      some { m with stack := { m.stack with data := writeBytesLE m.stack.data off w val } }
    else none
  | .input =>
    if m.input.writable then
      some { m with input := { m.input with data := writeBytesLE m.input.data off w val } }
    else none
  | .heap =>
    if m.heap.writable then
      some { m with heap := { m.heap with data := writeBytesLE m.heap.data off w val } }
    else none
  | .rodata => none

/-- In-place twin of `storeAt`: takes the memory apart so a uniquely referenced region is
    written without copying. -/
def storeAtFast (m : GuestMem) (rid : MemRegionId) (off : Nat) (w : MemWidth) (val : UInt64) :
    Option GuestMem :=
  match m with
  | ⟨ro, st, hp, inp, ext⟩ =>
    match rid with
    | .stack =>
      match st with
      | ⟨va, data, wr⟩ =>
        if wr then some ⟨ro, ⟨va, writeBytesLE data off w val, wr⟩, hp, inp, ext⟩ else none
    | .input =>
      match inp with
      | ⟨va, data, wr⟩ =>
        if wr then some ⟨ro, st, hp, ⟨va, writeBytesLE data off w val, wr⟩, ext⟩ else none
    | .heap =>
      match hp with
      | ⟨va, data, wr⟩ =>
        if wr then some ⟨ro, st, ⟨va, writeBytesLE data off w val, wr⟩, inp, ext⟩ else none
    | .rodata => none

@[csimp] theorem storeAt_eq_fast : @storeAt = @storeAtFast := by
  funext m rid off w val
  obtain ⟨ro, ⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h, i⟩, ext⟩ := m
  cases rid <;> rfl

theorem loadWithCfg_eq_locate (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (addr : UInt64)
    (hext : m.extRegions = #[]) :
    m.loadWithCfg cfg w addr =
      (locate cfg m w.bytes addr).map (fun p => readRegionBytes (getRegion m p.1) w p.2) := by
  obtain ⟨ro, st, hp, inp, ext⟩ := m
  simp only at hext; subst hext
  unfold GuestMem.loadWithCfg GuestMem.load locate
  simp only [Array.isEmpty_empty, ↓reduceIte]
  cases hg : cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true]
  · cases h1 : st.offsetOf addr w.bytes with
    | some o => cases w <;> rfl
    | none =>
      cases h2 : inp.offsetOf addr w.bytes with
      | some o => cases w <;> rfl
      | none =>
        cases h3 : hp.offsetOf addr w.bytes with
        | some o => cases w <;> rfl
        | none =>
          cases h4 : ro.offsetOf addr w.bytes with
          | some o => cases w <;> rfl
          | none => rfl
  · cases h1 : st.offsetOfGapped cfg.stackFrameSize addr w.bytes with
    | some o => cases w <;> rfl
    | none =>
      cases hf : st.isStackGapFault cfg addr w.bytes
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : inp.offsetOf addr w.bytes with
        | some o => cases w <;> rfl
        | none =>
          cases h3 : hp.offsetOf addr w.bytes with
          | some o => cases w <;> rfl
          | none =>
            cases h4 : ro.offsetOf addr w.bytes with
            | some o => cases w <;> rfl
            | none => rfl
      · rfl

theorem storeWithCfg_eq_locate (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth)
    (addr val : UInt64) (hext : m.extRegions = #[]) :
    m.storeWithCfg cfg w addr val =
      (locate cfg m w.bytes addr).bind (fun p => storeAt m p.1 p.2 w val) := by
  obtain ⟨ro, st, hp, inp, ext⟩ := m
  simp only at hext; subst hext
  unfold GuestMem.storeWithCfg GuestMem.store locate
  simp only [Array.isEmpty_empty, ↓reduceIte]
  cases hg : cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true]
  · cases h1 : st.offsetOf addr w.bytes with
    | some o => rfl
    | none =>
      cases h2 : inp.offsetOf addr w.bytes with
      | some o => rfl
      | none =>
        cases h3 : hp.offsetOf addr w.bytes with
        | some o => rfl
        | none =>
          cases h4 : ro.offsetOf addr w.bytes with
          | some o => rfl
          | none => rfl
  · cases h1 : st.offsetOfGapped cfg.stackFrameSize addr w.bytes with
    | some o => rfl
    | none =>
      cases hf : st.isStackGapFault cfg addr w.bytes
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : inp.offsetOf addr w.bytes with
        | some o => rfl
        | none =>
          cases h3 : hp.offsetOf addr w.bytes with
          | some o => rfl
          | none =>
            cases h4 : ro.offsetOf addr w.bytes with
            | some o => rfl
            | none => rfl
      · rfl

theorem offsetOf_bound (r : MemRegion) (addr len : UInt64) (o : Nat)
    (h : r.offsetOf addr len = some o) : o + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · injection h with h; subst h; assumption
    · cases h
  · cases h

theorem offsetOfGapped_bound (r : MemRegion) (fs : Nat) (addr len : UInt64) (o : Nat)
    (h : r.offsetOfGapped fs addr len = some o) : o + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOfGapped at h
  split at h
  · exact offsetOf_bound r addr len o h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · injection h with h; subst h; assumption
        · cases h
    · cases h

/-- A located access lies inside its region. -/
theorem locate_bound (cfg : AgaveConfig) (m : GuestMem) (len addr : UInt64)
    (rid : MemRegionId) (o : Nat) (h : locate cfg m len addr = some (rid, o)) :
    o + len.toNat ≤ (getRegion m rid).data.size := by
  have hrest : ∀ r : Option (MemRegionId × Nat),
      r = (match m.input.offsetOf addr len with
        | some o => some (.input, o)
        | none =>
          match m.heap.offsetOf addr len with
          | some o => some (.heap, o)
          | none =>
            match m.rodata.offsetOf addr len with
            | some o => some (.rodata, o)
            | none => none) →
      r = some (rid, o) → o + len.toNat ≤ (getRegion m rid).data.size := by
    intro r hr hs
    subst hr
    cases h2 : m.input.offsetOf addr len with
    | some o2 =>
      simp only [h2] at hs; injection hs with hs; injection hs with ha hb; subst ha; subst hb
      exact offsetOf_bound _ _ _ _ h2
    | none =>
      simp only [h2] at hs
      cases h3 : m.heap.offsetOf addr len with
      | some o3 =>
        simp only [h3] at hs; injection hs with hs; injection hs with ha hb; subst ha; subst hb
        exact offsetOf_bound _ _ _ _ h3
      | none =>
        simp only [h3] at hs
        cases h4 : m.rodata.offsetOf addr len with
        | some o4 =>
          simp only [h4] at hs; injection hs with hs; injection hs with ha hb; subst ha; subst hb
          exact offsetOf_bound _ _ _ _ h4
        | none => simp only [h4] at hs; cases hs
  unfold locate at h
  cases hg : cfg.enableStackFrameGaps <;> simp only [hg, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] at h
  · cases h1 : m.stack.offsetOf addr len with
    | some o1 =>
      simp only [h1] at h; injection h with h; injection h with ha hb; subst ha; subst hb
      exact offsetOf_bound _ _ _ _ h1
    | none => simp only [h1] at h; exact hrest _ rfl h
  · cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize addr len with
    | some o1 =>
      simp only [h1] at h; injection h with h; injection h with ha hb; subst ha; subst hb
      exact offsetOfGapped_bound _ _ _ _ _ h1
    | none =>
      simp only [h1] at h
      split at h
      · cases h
      · exact hrest _ rfl h

/-- Two memories with the same region bases and lengths locate every access identically. -/
theorem locate_congr (cfg : AgaveConfig) (a t : GuestMem) (len addr : UInt64)
    (hs : a.stack.vaddr = t.stack.vaddr ∧ a.stack.data.size = t.stack.data.size)
    (hi : a.input.vaddr = t.input.vaddr ∧ a.input.data.size = t.input.data.size)
    (hh : a.heap.vaddr = t.heap.vaddr ∧ a.heap.data.size = t.heap.data.size)
    (hr : a.rodata.vaddr = t.rodata.vaddr ∧ a.rodata.data.size = t.rodata.data.size) :
    locate cfg a len addr = locate cfg t len addr := by
  simp only [locate, MemRegion.offsetOf, MemRegion.offsetOfGapped, MemRegion.isStackGapFault,
    hs.1, hs.2, hi.1, hi.2, hh.1, hh.2, hr.1, hr.2]

/-! ### `locateAll` and `storeAtAll`: flat regions and direct-mapped `extRegions` -/

/-- A guest memory region: one of the four canonical flat regions or external subregion `idx`. -/
inductive SlotLoc where
  | flat (rid : MemRegionId)
  | ext (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

@[inline] def getLoc (m : GuestMem) : SlotLoc → MemRegion
  | .flat rid => getRegion m rid
  | .ext idx  => m.extRegions[idx]!

/-- Region (flat or external) and host offset of `[addr, addr + len)` in Solana priority order
    (`stack → input → heap → rodata → extRegions`), honouring v0 stack frame gaps. -/
def locateAll (cfg : AgaveConfig) (m : GuestMem) (len addr : UInt64) : Option (SlotLoc × Nat) :=
  let rest : Option (SlotLoc × Nat) :=
    match m.input.offsetOf addr len with
    | some o => some (.flat .input, o)
    | none =>
      match m.heap.offsetOf addr len with
      | some o => some (.flat .heap, o)
      | none =>
        match m.rodata.offsetOf addr len with
        | some o => some (.flat .rodata, o)
        | none => (findExtRegionIdx m.extRegions addr len).map fun p => (.ext p.1, p.2)
  if !cfg.enableStackFrameGaps then
    match m.stack.offsetOf addr len with
    | some o => some (.flat .stack, o)
    | none => rest
  else
    match m.stack.offsetOfGapped cfg.stackFrameSize addr len with
    | some o => some (.flat .stack, o)
    | none => if m.stack.isStackGapFault cfg addr len then none else rest

/-- Store at an already located flat or external host offset (`rodata` and read-only regions reject). -/
def storeAtAll (m : GuestMem) (loc : SlotLoc) (off : Nat) (w : MemWidth) (val : UInt64) :
    Option GuestMem :=
  match loc with
  | .flat rid => storeAt m rid off w val
  | .ext idx =>
    let r := m.extRegions[idx]!
    if r.writable then
      some { m with extRegions := m.extRegions.set! idx { r with data := writeBytesLE r.data off w val } }
    else none

/-- In-place twin of `storeAtAll`. -/
def storeAtAllFast (m : GuestMem) (loc : SlotLoc) (off : Nat) (w : MemWidth) (val : UInt64) :
    Option GuestMem :=
  match loc with
  | .flat rid => storeAtFast m rid off w val
  | .ext idx =>
    match m with
    | ⟨ro, st, hp, inp, ext⟩ =>
      if ext[idx]!.writable then
        some ⟨ro, st, hp, inp, ext.modify idx fun r => { r with data := writeBytesLE r.data off w val }⟩
      else none

@[csimp] theorem storeAtAll_eq_fast : @storeAtAll = @storeAtAllFast := by
  funext m loc off w val
  cases loc with
  | flat rid =>
    exact congrFun (congrFun (congrFun (congrFun (congrFun storeAt_eq_fast m) rid) off) w) val
  | ext idx =>
    obtain ⟨ro, st, hp, inp, ext⟩ := m
    simp only [storeAtAll, storeAtAllFast, modify_eq_set_bang]

theorem findExtRegionIdx_empty (vaddr len : UInt64) :
    findExtRegionIdx #[] vaddr len = none := by
  unfold findExtRegionIdx findExtRegionIdxGo
  rfl

theorem loadExtRegions_eq_find (exts : Array MemRegion) (w : MemWidth) (addr : UInt64) :
    (if exts.isEmpty then none else loadExtRegions exts w addr) =
      (findExtRegionIdx exts addr w.bytes).map (fun p => readRegionBytes exts[p.1]! w p.2) := by
  by_cases he : exts.isEmpty = true
  · have h0 : exts = #[] := by simpa using he
    subst h0
    simp [findExtRegionIdx_empty]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, loadExtRegions]
    cases findExtRegionIdx exts addr w.bytes with
    | none => rfl
    | some p => cases w <;> rfl

theorem storeExtRegions_eq_find (m : GuestMem) (w : MemWidth) (addr val : UInt64) :
    (if m.extRegions.isEmpty then none
     else
       match m.rodata.offsetOf addr w.bytes with
       | some _ => none
       | none =>
         match storeExtRegions m.extRegions w addr val with
         | some exts' => some { m with extRegions := exts' }
         | none => none) =
    ((match m.rodata.offsetOf addr w.bytes with
      | some o => some (SlotLoc.flat .rodata, o)
      | none => (findExtRegionIdx m.extRegions addr w.bytes).map fun (p : Nat × Nat) => (SlotLoc.ext p.1, p.2)).bind
      fun (p : SlotLoc × Nat) => storeAtAll m p.1 p.2 w val) := by
  by_cases he : m.extRegions.isEmpty = true
  · have h0 : m.extRegions = #[] := by simpa using he
    simp only [he, ↓reduceIte]
    cases m.rodata.offsetOf addr w.bytes with
    | some o => rfl
    | none => simp [h0, findExtRegionIdx_empty]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, storeExtRegions]
    cases m.rodata.offsetOf addr w.bytes with
    | some o => rfl
    | none =>
      cases findExtRegionIdx m.extRegions addr w.bytes with
      | none => rfl
      | some p =>
        dsimp only [Option.map, Option.bind, storeAtAll]
        cases (m.extRegions[p.1]!).writable <;> rfl

theorem loadWithCfg_eq_locateAll (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (addr : UInt64) :
    m.loadWithCfg cfg w addr =
      (locateAll cfg m w.bytes addr).map (fun p => readRegionBytes (getLoc m p.1) w p.2) := by
  have hx := loadExtRegions_eq_find m.extRegions w addr
  unfold GuestMem.loadWithCfg GuestMem.load locateAll
  dsimp only
  rw [hx]
  cases hg : cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true]
  · cases h1 : m.stack.offsetOf addr w.bytes with
    | some o => cases w <;> rfl
    | none =>
      cases h2 : m.input.offsetOf addr w.bytes with
      | some o => cases w <;> rfl
      | none =>
        cases h3 : m.heap.offsetOf addr w.bytes with
        | some o => cases w <;> rfl
        | none =>
          cases h4 : m.rodata.offsetOf addr w.bytes with
          | some o => cases w <;> rfl
          | none =>
            cases findExtRegionIdx m.extRegions addr w.bytes <;> rfl
  · cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize addr w.bytes with
    | some o => cases w <;> rfl
    | none =>
      cases hf : m.stack.isStackGapFault cfg addr w.bytes
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : m.input.offsetOf addr w.bytes with
        | some o => cases w <;> rfl
        | none =>
          cases h3 : m.heap.offsetOf addr w.bytes with
          | some o => cases w <;> rfl
          | none =>
            cases h4 : m.rodata.offsetOf addr w.bytes with
            | some o => cases w <;> rfl
            | none =>
              cases findExtRegionIdx m.extRegions addr w.bytes <;> rfl
      · rfl

theorem storeWithCfg_eq_locateAll (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth)
    (addr val : UInt64) :
    m.storeWithCfg cfg w addr val =
      (locateAll cfg m w.bytes addr).bind (fun p => storeAtAll m p.1 p.2 w val) := by
  have hx := storeExtRegions_eq_find m w addr val
  unfold GuestMem.storeWithCfg GuestMem.store locateAll
  dsimp only
  cases hg : cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true]
  · cases h1 : m.stack.offsetOf addr w.bytes with
    | some o => rfl
    | none =>
      cases h2 : m.input.offsetOf addr w.bytes with
      | some o => rfl
      | none =>
        cases h3 : m.heap.offsetOf addr w.bytes with
        | some o => rfl
        | none => exact hx
  · cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize addr w.bytes with
    | some o => rfl
    | none =>
      cases hf : m.stack.isStackGapFault cfg addr w.bytes
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : m.input.offsetOf addr w.bytes with
        | some o => rfl
        | none =>
          cases h3 : m.heap.offsetOf addr w.bytes with
          | some o => rfl
          | none => exact hx
      · rfl

theorem locateAll_bound (cfg : AgaveConfig) (m : GuestMem) (len addr : UInt64)
    (loc : SlotLoc) (o : Nat) (h : locateAll cfg m len addr = some (loc, o)) :
    o + len.toNat ≤ (getLoc m loc).data.size ∧
      (∀ idx, loc = .ext idx → idx < m.extRegions.size) := by
  have hrest : ∀ r : Option (SlotLoc × Nat),
      r = (match m.input.offsetOf addr len with
        | some o => some (.flat .input, o)
        | none =>
          match m.heap.offsetOf addr len with
          | some o => some (.flat .heap, o)
          | none =>
            match m.rodata.offsetOf addr len with
            | some o => some (.flat .rodata, o)
            | none => (findExtRegionIdx m.extRegions addr len).map fun p => (.ext p.1, p.2)) →
      r = some (loc, o) →
        o + len.toNat ≤ (getLoc m loc).data.size ∧
          (∀ idx, loc = .ext idx → idx < m.extRegions.size) := by
    intro r hr hs
    subst hr
    cases h2 : m.input.offsetOf addr len with
    | some o2 =>
      simp only [h2] at hs; injection hs with hs; injection hs with ha hb; subst ha; subst hb
      exact ⟨offsetOf_bound _ _ _ _ h2, fun _ he => by cases he⟩
    | none =>
      simp only [h2] at hs
      cases h3 : m.heap.offsetOf addr len with
      | some o3 =>
        simp only [h3] at hs; injection hs with hs; injection hs with ha hb; subst ha; subst hb
        exact ⟨offsetOf_bound _ _ _ _ h3, fun _ he => by cases he⟩
      | none =>
        simp only [h3] at hs
        cases h4 : m.rodata.offsetOf addr len with
        | some o4 =>
          simp only [h4] at hs; injection hs with hs; injection hs with ha hb; subst ha; subst hb
          exact ⟨offsetOf_bound _ _ _ _ h4, fun _ he => by cases he⟩
        | none =>
          simp only [h4, Option.map_eq_some_iff] at hs
          obtain ⟨⟨idx, o5⟩, h5, heq⟩ := hs
          injection heq with ha hb; subst ha; subst hb
          obtain ⟨hilt, hhit, _⟩ := findExtRegionIdx_bounds h5
          exact ⟨offsetOf_bound _ _ _ _ hhit, fun _ he => by injection he with he; subst he; exact hilt⟩
  unfold locateAll at h
  cases hg : cfg.enableStackFrameGaps <;> simp only [hg, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] at h
  · cases h1 : m.stack.offsetOf addr len with
    | some o1 =>
      simp only [h1] at h; injection h with h; injection h with ha hb; subst ha; subst hb
      exact ⟨offsetOf_bound _ _ _ _ h1, fun _ he => by cases he⟩
    | none => simp only [h1] at h; exact hrest _ rfl h
  · cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize addr len with
    | some o1 =>
      simp only [h1] at h; injection h with h; injection h with ha hb; subst ha; subst hb
      exact ⟨offsetOfGapped_bound _ _ _ _ _ h1, fun _ he => by cases he⟩
    | none =>
      simp only [h1] at h
      split at h
      · cases h
      · exact hrest _ rfl h

theorem locateAll_congr (cfg : AgaveConfig) (a t : GuestMem) (len addr : UInt64)
    (hs : a.stack.vaddr = t.stack.vaddr ∧ a.stack.data.size = t.stack.data.size)
    (hi : a.input.vaddr = t.input.vaddr ∧ a.input.data.size = t.input.data.size)
    (hh : a.heap.vaddr = t.heap.vaddr ∧ a.heap.data.size = t.heap.data.size)
    (hr : a.rodata.vaddr = t.rodata.vaddr ∧ a.rodata.data.size = t.rodata.data.size)
    (he : ExtRegionsLayoutEq a.extRegions t.extRegions) :
    locateAll cfg a len addr = locateAll cfg t len addr := by
  simp only [locateAll, MemRegion.offsetOf, MemRegion.offsetOfGapped, MemRegion.isStackGapFault,
    hs.1, hs.2, hi.1, hi.2, hh.1, hh.2, hr.1, hr.2, findExtRegionIdx_congr_layout he]

theorem locateAll_eq_locate (cfg : AgaveConfig) (m : GuestMem) (len addr : UInt64)
    (hext : m.extRegions = #[]) :
    locateAll cfg m len addr = (locate cfg m len addr).map (fun p => (.flat p.1, p.2)) := by
  unfold locateAll locate
  simp only [hext, findExtRegionIdx_empty, Option.map]
  cases cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true]
  · cases m.stack.offsetOf addr len with
    | some _ => rfl
    | none =>
      cases m.input.offsetOf addr len with
      | some _ => rfl
      | none =>
        cases m.heap.offsetOf addr len with
        | some _ => rfl
        | none => cases m.rodata.offsetOf addr len <;> rfl
  · cases m.stack.offsetOfGapped cfg.stackFrameSize addr len with
    | some _ => rfl
    | none =>
      cases m.stack.isStackGapFault cfg addr len
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases m.input.offsetOf addr len with
        | some _ => rfl
        | none =>
          cases m.heap.offsetOf addr len with
          | some _ => rfl
          | none => cases m.rodata.offsetOf addr len <;> rfl
      · rfl

/-! ## 4. Regions equal off the marked bytes -/

/-- `a` and `t` have the same shape and agree on every byte whose marker is `0`. -/
structure RegionRel (mk : ByteArray) (a t : MemRegion) : Prop where
  vaddr    : a.vaddr = t.vaddr
  writable : a.writable = t.writable
  size     : a.data.size = t.data.size
  mkSize   : mk.size = t.data.size
  bytes    : ∀ i, i < t.data.size → mk.get! i = 0 → a.data.get! i = t.data.get! i

/-- An unmarked located read returns the same value in both regions. -/
theorem RegionRel.read_eq {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (w : MemWidth) (off : Nat) (hb : off + w.bytes.toNat ≤ t.data.size)
    (hm : anyMarked mk off w = false) :
    readRegionBytes a w off = readRegionBytes t w off :=
  readRegionBytes_congr a t w off fun k hk =>
    h.bytes (off + k) (by omega) (anyMarked_false mk off w hm k hk)

/-- Storing the same value in both regions clears the markers of the written bytes. -/
theorem RegionRel.store_same {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (off : Nat) (w : MemWidth) (v : UInt64) :
    RegionRel (markBytes mk off w 0)
      { a with data := writeBytesLE a.data off w v }
      { t with data := writeBytesLE t.data off w v } where
  vaddr := h.vaddr
  writable := h.writable
  size := by simp only [writeBytesLE_size]; exact h.size
  mkSize := by simp only [markBytes_size, writeBytesLE_size]; exact h.mkSize
  bytes := by
    intro i hi hm
    simp only [writeBytesLE_size] at hi
    by_cases hin : off ≤ i ∧ i < off + w.bytes.toNat
    · exact writeBytesLE_get!_same a.data t.data h.size off w v i (Or.inr hin)
    · rw [markBytes_get!_out mk off w 0 i (by omega)] at hm
      exact writeBytesLE_get!_same a.data t.data h.size off w v i (Or.inl (h.bytes i hi hm))

/-- Storing possibly different values marks the written bytes. -/
theorem RegionRel.store_diff {mk : ByteArray} {a t : MemRegion} (h : RegionRel mk a t)
    (off : Nat) (w : MemWidth) (va vt : UInt64) :
    RegionRel (markBytes mk off w 1)
      { a with data := writeBytesLE a.data off w va }
      { t with data := writeBytesLE t.data off w vt } where
  vaddr := h.vaddr
  writable := h.writable
  size := by simp only [writeBytesLE_size]; exact h.size
  mkSize := by simp only [markBytes_size, writeBytesLE_size]; exact h.mkSize
  bytes := by
    intro i hi hm
    simp only [writeBytesLE_size] at hi
    by_cases hin : off ≤ i ∧ i < off + w.bytes.toNat
    · rw [markBytes_get!_in mk off w 1 i (by rw [h.mkSize]; exact hi) hin] at hm
      exact absurd hm (by decide)
    · rw [markBytes_get!_out mk off w 1 i (by omega)] at hm
      rw [writeBytesLE_get!_out a.data off w va i (by omega),
          writeBytesLE_get!_out t.data off w vt i (by omega)]
      exact h.bytes i hi hm

#trjitt_verify_axioms markBytes_eq_fast
#trjitt_verify_axioms readRegionBytes_eq_fast
#trjitt_verify_axioms storeAt_eq_fast
#trjitt_verify_axioms storeAtAll_eq_fast
#trjitt_verify_axioms loadWithCfg_eq_locate
#trjitt_verify_axioms storeWithCfg_eq_locate
#trjitt_verify_axioms loadWithCfg_eq_locateAll
#trjitt_verify_axioms storeWithCfg_eq_locateAll
#trjitt_verify_axioms locate_bound
#trjitt_verify_axioms locate_congr
#trjitt_verify_axioms locateAll_bound
#trjitt_verify_axioms locateAll_congr
#trjitt_verify_axioms RegionRel.read_eq
#trjitt_verify_axioms RegionRel.store_same
#trjitt_verify_axioms RegionRel.store_diff

end Trjitt.Ir.SlotSpec
