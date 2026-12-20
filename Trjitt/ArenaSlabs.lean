import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Ir.PackedIr

/-!
# Unboxed Arena IVars, LVars, Briggs–Torczon Sparse Worklists, & `O(1)`-Clear Slabs (`Trjitt.ArenaSlabs`)

Four concretely fast (`RC=1` FBIP in-place `ByteArray` via 1-instruction `FastByteSlab.baRead*` /
`baWrite*` C primitives, `0` heap `Option` boxes, `0` `List` cons chains, `0` `Array (Array Nat)`
inner arrays) and Kripke-monotonic compiler data structures with pure-kernel proofs (`0 sorry`,
`0` custom `axiom`, `0` `bv_decide`, `0` `native_decide`, strictly `[propext, Classical.choice,
Quot.sound]`):

1. **`IVarSlab` (Write-Once `0xFFFFFFFF = ⊥ → Some v`) & Intrusive In-Buffer Patch Chains:**
   - Flat `4 * cap`-byte `ByteArray` slab with Kripke monotonicity (`IVarSlab.Le`, `le_resolve`,
     `resolved_mono`) eliminating `j ≠ i` frame obligations across code emission.
   - `resolveIntrusiveChain`: walks a singly linked list of pending 4-byte patch offsets stored
     directly inside `CodeBuf.bytes` (`0xFFFFFFFF` = end-of-chain) with `0` auxiliary `Array`
     allocation, plus immediate back-edge `rel8` emission helper (`tryBackEdgeRel8`).
2. **`LVarU16Slab` + Flat CSR Predecessor Graph (`CsrPreds`) + Briggs–Torczon `SparseWorklist`:**
   - Unboxed `2 * cap`-byte 11-bit join-semilattice under `(|||, 0)` with strict `totalPop11`
     growth (`totalPop11_join_strict`).
   - Flat CSR predecessor graph (`head : ByteArray`, `edges : ByteArray`) built in two linear
     passes with mechanized edge-completeness proof (`CsrPreds.build2_sound`).
   - `O(1)` bitset + unboxed `UInt32` stack `SparseWorklist` and well-founded `solveLVarWorklist`
     with mechanized global post-fixpoint, least-fixpoint antisymmetry, and exact bit-for-bit
     `ByteArray` equivalence (`solveLVarWorklist_eq_buf`).
3. **Generation-Stamped `O(1)`-Clear `GenTable`:**
   - Flat `8 * cap`-byte `(entryGen : UInt32, payload : UInt32)` slab + `curGen : UInt32`.
   - `clear` executes in `O(1)` (`1` CPU add `curGen + 1`, `0` heap allocations!) with mechanized
     `lookup_clear`, `lookup_set_self`, and `lookup_set_ne`.
4. **Unboxed 11-Slot Weighted Potential Arena (`PotentialArena11`):**
   - Generation-stamped 11-register `(gen, root, signedDelta)` arena (`176` bytes, `O(1)` clear,
     `O(1)` path-compressed `derive` & `canonicalize`, diamond `meet`) with mechanized `VmState`
     soundness `holds_empty`, `holds_clear`, `holds_canonicalize`, `holds_kill`, `holds_derive`,
     `holds_meet_left`, and `holds_meet_right`.
-/

namespace Trjitt.ArenaSlabs

open Trjitt.FastByteSlab
open Trjitt.Sbpf
open Trjitt.Ir

/-! ## 0. Shared Zero-Slab & Bit-Level Extensionality Helpers -/

private theorem byteArray_ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

private theorem byteArray_get!_push_lt (buf : ByteArray) (v : UInt8) {i : Nat} (hi : i < buf.size) :
    (buf.push v).get! i = buf.get! i := by
  cases buf with
  | mk data =>
    have hi1 : i < data.size := hi
    change (data.push v)[i]! = data[i]!
    have hi2 : i < (data.push v).size := by rw [Array.size_push]; omega
    rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos data i hi1]

private theorem byteArray_get!_push_self (buf : ByteArray) (v : UInt8) :
    (buf.push v).get! buf.size = v := by
  cases buf with
  | mk data =>
    change (data.push v)[data.size]! = v
    rw [getElem!_pos _ data.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem pushZeroBytes_get!_zero :
    ∀ (k : Nat) (buf : ByteArray) (i : Nat),
      (∀ j, buf.get! j = 0) → (Trjitt.ElfReloc.pushZeroBytes k buf).get! i = 0
  | 0, buf, i, h => h i
  | k + 1, buf, i, h => by
    unfold Trjitt.ElfReloc.pushZeroBytes
    apply pushZeroBytes_get!_zero k (buf.push 0) i
    intro j
    by_cases hj : j < buf.size
    · rw [byteArray_get!_push_lt buf 0 hj]; exact h j
    · by_cases heq : j = buf.size
      · subst heq; exact byteArray_get!_push_self buf 0
      · have hge : ¬ j < (buf.push 0).size := by rw [ByteArray.size_push]; omega
        change (buf.push 0).data[j]! = 0
        rw [getElem!_neg _ j hge]; rfl

theorem zeroByteArray_get! (n i : Nat) : (zeroByteArray n).get! i = 0 := by
  unfold zeroByteArray Trjitt.ElfReloc.zeroByteArray
  apply pushZeroBytes_get!_zero
  intro j
  change (ByteArray.emptyWithCapacity n).data[j]! = 0
  have hsz : (ByteArray.emptyWithCapacity n).data.size = 0 := rfl
  rw [getElem!_neg _ j (by omega)]; rfl

theorem baReadU16LE_zeroByteArray (n off : Nat) : baReadU16LE (zeroByteArray n) off = 0 := by
  unfold baReadU16LE
  split
  · simp [zeroByteArray_get!]
  · rfl

theorem baReadU32LE_zeroByteArray (n off : Nat) : baReadU32LE (zeroByteArray n) off = 0 := by
  unfold baReadU32LE
  split
  · simp [zeroByteArray_get!]
  · rfl

theorem baReadU64LE_zeroByteArray (n off : Nat) : baReadU64LE (zeroByteArray n) off = 0 := by
  unfold baReadU64LE
  split
  · simp [baReadU32LE_zeroByteArray]
  · rfl

private theorem u8_toUInt16_lsb (x : UInt8) (k : Nat) :
    x.toUInt16.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  have h : x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt16.toNat = x.toNat % 2 ^ 16
    rw [UInt8.toNat_toUInt16]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hk : k < 8
  · simp [hk, show k < 16 by omega]
  · simp [hk, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

private theorem u16_shl8_lsb (x : UInt16) (k : Nat) (hk : k < 16) :
    (x <<< 8).toBitVec.getLsbD k = (decide (8 ≤ k) && x.toBitVec.getLsbD (k - 8)) := by
  have hm : ((8 : UInt16).toBitVec % 16#16).toNat = 8 := by decide
  rw [UInt16.toBitVec_shiftLeft]
  change (x.toBitVec <<< ((8 : UInt16).toBitVec % 16#16).toNat).getLsbD k = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases h8 : k < 8
  · simp [hk, h8, show ¬ (8 ≤ k) by omega]
  · simp [hk, h8, show 8 ≤ k by omega]

/-- Two `2 * n`-byte `ByteArray`s with identical `baReadU16LE` at every `2 * i` (`i < n`) are
    bit-for-bit equal. -/
theorem byteArray_ext_u16 {b1 b2 : ByteArray} {n : Nat}
    (h1 : b1.size = 2 * n) (h2 : b2.size = 2 * n)
    (hread : ∀ i < n, baReadU16LE b1 (2 * i) = baReadU16LE b2 (2 * i)) :
    b1 = b2 := by
  apply byteArray_ext_data
  apply Array.ext
  · exact h1.trans h2.symm
  · intro j hj1 hj2
    have h1d : b1.data.size = 2 * n := h1
    have hi : j / 2 < n := by omega
    have hr := hread (j / 2) hi
    unfold baReadU16LE at hr
    have hle1 : 2 * (j / 2) + 2 ≤ b1.size := by omega
    have hle2 : 2 * (j / 2) + 2 ≤ b2.size := by omega
    simp only [hle1, hle2, ↓reduceIte] at hr
    have hlo : b1.get! (2 * (j / 2)) = b2.get! (2 * (j / 2)) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hbit := congrArg (fun u : UInt16 => u.toBitVec.getLsbD k) hr
      simp only [UInt16.toBitVec_or, BitVec.getLsbD_or] at hbit
      rw [u16_shl8_lsb _ k (by omega), u16_shl8_lsb _ k (by omega),
          u8_toUInt16_lsb, u8_toUInt16_lsb] at hbit
      simpa [hk, show k < 16 by omega, show ¬ (8 ≤ k) by omega] using hbit
    have hhi : b1.get! (2 * (j / 2) + 1) = b2.get! (2 * (j / 2) + 1) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hbit := congrArg (fun u : UInt16 => u.toBitVec.getLsbD (8 + k)) hr
      simp only [UInt16.toBitVec_or, BitVec.getLsbD_or] at hbit
      rw [u16_shl8_lsb _ (8 + k) (by omega), u16_shl8_lsb _ (8 + k) (by omega),
          u8_toUInt16_lsb, u8_toUInt16_lsb, u8_toUInt16_lsb, u8_toUInt16_lsb] at hbit
      simpa [hk, show ¬ (8 + k < 8) by omega, show 8 ≤ 8 + k by omega, show 8 + k - 8 = k by omega] using hbit
    have hget1 : b1.data[j]'hj1 = b1.get! j := (getElem!_pos b1.data j hj1).symm
    have hget2 : b2.data[j]'hj2 = b2.get! j := (getElem!_pos b2.data j hj2).symm
    rw [hget1, hget2]
    by_cases heven : j % 2 = 0
    · have hjEq : j = 2 * (j / 2) := by omega
      rw [hjEq]; exact hlo
    · have hjEq : j = 2 * (j / 2) + 1 := by omega
      rw [hjEq]; exact hhi

/-! ## 1. Unboxed Write-Once `IVarSlab` & Intrusive In-Buffer Patch Chains -/

/-- Unresolved sentinel (`⊥`) for `IVarSlab` and end-of-chain sentinel for intrusive patch chains. -/
abbrev ivarBottom : UInt32 := 0xFFFFFFFF

/-- Fill `rem` consecutive `UInt32` slots starting at index `idx` with `v` in place (`RC=1`). -/
def fillU32Loop (v : UInt32) : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, idx, buf => fillU32Loop v rem (idx + 1) (baWriteU32LE buf (4 * idx) v)

theorem fillU32Loop_size (v : UInt32) :
    ∀ rem idx buf, (fillU32Loop v rem idx buf).size = buf.size
  | 0, _, _ => rfl
  | rem + 1, idx, buf => by
    unfold fillU32Loop
    rw [fillU32Loop_size, baWriteU32LE_size]

private theorem fillU32Loop_read (v : UInt32) :
    ∀ rem idx buf j,
      4 * (idx + rem) ≤ buf.size →
      baReadU32LE (fillU32Loop v rem idx buf) (4 * j) =
        if idx ≤ j ∧ j < idx + rem then v else baReadU32LE buf (4 * j)
  | 0, idx, buf, j, _ => by
    unfold fillU32Loop
    split
    · omega
    · rfl
  | rem + 1, idx, buf, j, hsz => by
    unfold fillU32Loop
    have hsz1 : 4 * (idx + 1 + rem) ≤ (baWriteU32LE buf (4 * idx) v).size := by
      rw [baWriteU32LE_size]; omega
    rw [fillU32Loop_read v rem (idx + 1) (baWriteU32LE buf (4 * idx) v) j hsz1]
    by_cases hlt : idx + 1 ≤ j ∧ j < idx + 1 + rem
    · have h1 : idx ≤ j ∧ j < idx + (rem + 1) := by omega
      simp [hlt, h1]
    · by_cases heq : j = idx
      · subst j
        have h1 : idx ≤ idx ∧ idx < idx + (rem + 1) := by omega
        simp only [hlt, ↓reduceIte, h1]
        exact baReadU32LE_write_self buf (4 * idx) v (by omega)
      · have h1 : ¬ (idx ≤ j ∧ j < idx + (rem + 1)) := by omega
        simp only [hlt, ↓reduceIte, h1]
        exact baReadU32LE_write_disjoint buf (4 * idx) (4 * j) v (by omega)

/-- Unboxed write-once `IVarSlab` storing `cap` 32-bit slots (`0xFFFFFFFF = ⊥`, else resolved `v`)
    in a single `4 * cap`-byte flat `ByteArray` (`0` heap `Option` boxes). -/
structure IVarSlab where
  cap : Nat
  buf : ByteArray
  hsz : buf.size = 4 * cap

instance : Inhabited IVarSlab where
  default := { cap := 0, buf := ByteArray.empty, hsz := rfl }

namespace IVarSlab

/-- Allocate an empty `IVarSlab` of capacity `cap` (every slot initialized to `⊥ = 0xFFFFFFFF`). -/
def empty (cap : Nat) : IVarSlab where
  cap := cap
  buf := fillU32Loop ivarBottom cap 0 (zeroByteArray (4 * cap))
  hsz := by rw [fillU32Loop_size, zeroByteArray_size]

/-- Zero-allocation raw read (`ivarBottom` if unresolved or out of bounds). -/
@[inline] def getRaw (s : IVarSlab) (i : Nat) : UInt32 :=
  if i < s.cap then baReadU32LE s.buf (4 * i) else ivarBottom

/-- Specification-level optional lookup (`none` iff unresolved `⊥` or out of bounds). -/
@[inline] def get? (s : IVarSlab) (i : Nat) : Option UInt32 :=
  let v := s.getRaw i
  if v == ivarBottom then none else some v

/-- Zero-allocation check for whether slot `i` has been resolved. -/
@[inline] def isResolved (s : IVarSlab) (i : Nat) : Bool :=
  s.getRaw i != ivarBottom

/-- Write-once resolution: sets slot `i` to `v` iff `i < cap`, `v ≠ 0xFFFFFFFF`, and slot `i` is
    currently unresolved (`⊥`). Preserves `RC = 1` in-place mutation via `baWriteU32LE`. -/
@[inline] def resolve (s : IVarSlab) (i : Nat) (v : UInt32) : IVarSlab :=
  if i < s.cap && v != ivarBottom && baReadU32LE s.buf (4 * i) == ivarBottom then
    { cap := s.cap
      buf := baWriteU32LE s.buf (4 * i) v
      hsz := by rw [baWriteU32LE_size, s.hsz] }
  else
    s

/-- **Kripke Information Order:** `s₂` extends `s₁` iff every resolved slot in `s₁` retains the
    exact same resolved value in `s₂`. Eliminates `j ≠ i` frame proofs across emission chains! -/
def Le (s₁ s₂ : IVarSlab) : Prop :=
  ∀ i v, s₁.get? i = some v → s₂.get? i = some v

theorem Le.refl (s : IVarSlab) : Le s s := fun _ _ h => h

theorem Le.trans {s₁ s₂ s₃ : IVarSlab} (h12 : Le s₁ s₂) (h23 : Le s₂ s₃) : Le s₁ s₃ :=
  fun i v h => h23 i v (h12 i v h)

/-- Kripke monotonicity of resolved values: once resolved, a value is immutable forever. -/
theorem resolved_mono {s₁ s₂ : IVarSlab} (hle : Le s₁ s₂) {i : Nat} {v : UInt32}
    (h : s₁.get? i = some v) : s₂.get? i = some v :=
  hle i v h

theorem get?_empty (cap i : Nat) : (empty cap).get? i = none := by
  unfold get? getRaw empty
  dsimp only
  by_cases hi : i < cap
  · simp only [hi, ↓reduceIte]
    rw [fillU32Loop_read ivarBottom cap 0 (zeroByteArray (4 * cap)) i (by rw [zeroByteArray_size]; omega)]
    simp [hi]
  · simp [hi]

theorem isResolved_iff_isSome (s : IVarSlab) (i : Nat) :
    s.isResolved i = true ↔ (s.get? i).isSome = true := by
  unfold isResolved get?
  by_cases h : (s.getRaw i == ivarBottom) = true
  · simp [bne, h]
  · have hbf : (s.getRaw i == ivarBottom) = false := by
      cases hb : (s.getRaw i == ivarBottom)
      · rfl
      · exact absurd hb h
    simp [bne, hbf]

theorem isResolved_mono {s₁ s₂ : IVarSlab} (hle : Le s₁ s₂) {i : Nat}
    (h : s₁.isResolved i = true) : s₂.isResolved i = true := by
  rw [isResolved_iff_isSome] at h ⊢
  cases hg : s₁.get? i with
  | none => rw [hg] at h; cases h
  | some v => rw [hle i v hg]; rfl

theorem get?_resolve_self (s : IVarSlab) (i : Nat) (v : UInt32)
    (hi : i < s.cap) (hv : v ≠ ivarBottom) (hunres : s.get? i = none) :
    (s.resolve i v).get? i = some v := by
  have hcur : baReadU32LE s.buf (4 * i) = ivarBottom := by
    unfold get? getRaw at hunres
    simp only [hi, ↓reduceIte] at hunres
    split at hunres
    · rename_i heq; exact beq_iff_eq.mp heq
    · cases hunres
  have hvBne : (v != ivarBottom) = true := bne_iff_ne.mpr hv
  have hcurBeq : (baReadU32LE s.buf (4 * i) == ivarBottom) = true := beq_iff_eq.mpr hcur
  have hcond : (i < s.cap && v != ivarBottom && baReadU32LE s.buf (4 * i) == ivarBottom) = true := by
    simp [hi, hvBne, hcurBeq]
  unfold resolve
  simp only [hcond, ↓reduceIte]
  unfold get? getRaw
  dsimp only
  simp only [hi, ↓reduceIte]
  rw [baReadU32LE_write_self s.buf (4 * i) v (by rw [s.hsz]; omega)]
  have hvEqF : (v == ivarBottom) = false := beq_false_of_ne hv
  simp [hvEqF]

theorem get?_resolve_ne (s : IVarSlab) (i j : Nat) (v : UInt32) (hne : i ≠ j) :
    (s.resolve i v).get? j = s.get? j := by
  unfold resolve
  split
  · unfold get? getRaw
    dsimp only
    by_cases hj : j < s.cap
    · simp only [hj, ↓reduceIte]
      rw [baReadU32LE_write_disjoint s.buf (4 * i) (4 * j) v (by omega)]
    · simp [hj]
  · rfl

theorem le_resolve (s : IVarSlab) (i : Nat) (v : UInt32) : Le s (s.resolve i v) := by
  intro j w hj
  by_cases hne : i = j
  · subst hne
    have hnotBot : baReadU32LE s.buf (4 * i) ≠ ivarBottom := by
      unfold get? getRaw at hj
      by_cases hi : i < s.cap
      · simp only [hi, ↓reduceIte] at hj
        split at hj
        · cases hj
        · rename_i hnb; exact fun he => hnb (beq_iff_eq.mpr he)
      · simp [hi] at hj
    have hbf : (baReadU32LE s.buf (4 * i) == ivarBottom) = false := beq_false_of_ne hnotBot
    have hcond : (i < s.cap && v != ivarBottom && baReadU32LE s.buf (4 * i) == ivarBottom) = false := by
      simp [hbf]
    unfold resolve
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact hj
  · rw [get?_resolve_ne s i j v hne]
    exact hj

/-- Check whether `targetId` is already resolved AND within signed 8-bit `rel8` reach from a
    2-byte x86-64 branch starting at `branchStartOff` (`delta = targetOff - (branchStartOff + 2)`). -/
@[inline] def tryBackEdgeRel8 (targets : IVarSlab) (targetId : Nat) (branchStartOff : Nat) :
    Option UInt8 :=
  let raw := targets.getRaw targetId
  if raw == ivarBottom then none
  else
    let delta : Int := (raw.toNat : Int) - ((branchStartOff + 2 : Nat) : Int)
    if -128 ≤ delta && delta ≤ 127 then some (Int8.ofInt delta).toUInt8
    else none

theorem tryBackEdgeRel8_mono {s₁ s₂ : IVarSlab} (hle : Le s₁ s₂)
    {targetId branchStartOff : Nat} {b : UInt8}
    (h : tryBackEdgeRel8 s₁ targetId branchStartOff = some b) :
    tryBackEdgeRel8 s₂ targetId branchStartOff = some b := by
  unfold tryBackEdgeRel8 at h ⊢
  cases hbot : (s₁.getRaw targetId == ivarBottom) with
  | true => simp [hbot] at h
  | false =>
    have hget1 : s₁.get? targetId = some (s₁.getRaw targetId) := by
      unfold get?; simp [hbot]
    have hget2 : s₂.get? targetId = some (s₁.getRaw targetId) := hle targetId _ hget1
    unfold get? at hget2
    cases hbot2 : (s₂.getRaw targetId == ivarBottom) with
    | true => simp [hbot2] at hget2
    | false =>
      simp only [hbot2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hget2
      simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
      simp only [hbot2, Bool.false_eq_true, ↓reduceIte]
      rw [hget2]
      exact h

end IVarSlab

/-! ### 1.1 Intrusive In-Buffer Patch Chains (`resolveIntrusiveChain`, `0` Auxiliary `Array`) -/

/-- Walk a singly linked list of pending 4-byte patch offsets stored directly inside `bytes`
    (`ivarBottom = 0xFFFFFFFF` = end-of-chain), patching each site `pos` to `patchVal pos` in place
    with `0` auxiliary `Array` allocation. -/
def resolveIntrusiveChainLoop (patchVal : Nat → UInt32) : Nat → ByteArray → UInt32 → ByteArray
  | 0, bytes, _ => bytes
  | fuel + 1, bytes, head =>
    if head == ivarBottom then bytes
    else
      let pos := head.toNat
      if pos + 4 ≤ bytes.size then
        let next := baReadU32LE bytes pos
        let bytes' := baWriteU32LE bytes pos (patchVal pos)
        resolveIntrusiveChainLoop patchVal fuel bytes' next
      else bytes

/-- Resolve an entire intrusive in-buffer patch chain starting at `head`. -/
@[inline] def resolveIntrusiveChain (bytes : ByteArray) (head : UInt32)
    (patchVal : Nat → UInt32) : ByteArray :=
  resolveIntrusiveChainLoop patchVal (bytes.size / 4 + 1) bytes head

/-- Resolve an intrusive x86-64 `rel32` patch chain targeting `targetOff`. -/
@[inline] def resolveRel32Chain (bytes : ByteArray) (head targetOff : UInt32) : ByteArray :=
  resolveIntrusiveChain bytes head fun pos =>
    (Int32.ofInt ((targetOff.toNat : Int) - ((pos + 4 : Nat) : Int))).toUInt32

/-- Prepend a new pending 4-byte patch site `patchPos` onto `targetId`'s intrusive chain stored in
    `bytes` (`heads` holds one `UInt32` head offset per target ID, initialized to `ivarBottom`). -/
@[inline] def pushIntrusiveWaiter (bytes heads : ByteArray) (targetId : Nat) (patchPos : UInt32) :
    ByteArray × ByteArray :=
  if 4 * targetId + 4 ≤ heads.size && patchPos != ivarBottom && patchPos.toNat + 4 ≤ bytes.size then
    let prevHead := baReadU32LE heads (4 * targetId)
    let bytes' := baWriteU32LE bytes patchPos.toNat prevHead
    let heads' := baWriteU32LE heads (4 * targetId) patchPos
    (bytes', heads')
  else
    (bytes, heads)

theorem resolveIntrusiveChainLoop_size (patchVal : Nat → UInt32) :
    ∀ fuel bytes head, (resolveIntrusiveChainLoop patchVal fuel bytes head).size = bytes.size
  | 0, _, _ => rfl
  | fuel + 1, bytes, head => by
    unfold resolveIntrusiveChainLoop
    split
    · rfl
    · dsimp only; split
      · rw [resolveIntrusiveChainLoop_size, baWriteU32LE_size]
      · rfl

@[simp] theorem resolveIntrusiveChain_size (bytes : ByteArray) (head : UInt32)
    (patchVal : Nat → UInt32) :
    (resolveIntrusiveChain bytes head patchVal).size = bytes.size :=
  resolveIntrusiveChainLoop_size patchVal _ bytes head

/-- Acyclic, pairwise-disjoint 4-byte intrusive waiter chain inside `bytes`. -/
inductive IntrusiveChain : ByteArray → UInt32 → List UInt32 → Prop
  | nil (bytes : ByteArray) : IntrusiveChain bytes ivarBottom []
  | cons {bytes : ByteArray} {head : UInt32} {rest : List UInt32}
      (hne : head ≠ ivarBottom)
      (hbound : head.toNat + 4 ≤ bytes.size)
      (hdisj : ∀ p ∈ rest, head.toNat + 4 ≤ p.toNat ∨ p.toNat + 4 ≤ head.toNat)
      (htail : IntrusiveChain bytes (baReadU32LE bytes head.toNat) rest) :
      IntrusiveChain bytes head (head :: rest)

private theorem intrusiveChain_write_disjoint {bytes : ByteArray} {head : UInt32}
    {positions : List UInt32} (hc : IntrusiveChain bytes head positions)
    (off : Nat) (v : UInt32)
    (hdisj : ∀ p ∈ positions, off + 4 ≤ p.toNat ∨ p.toNat + 4 ≤ off) :
    IntrusiveChain (baWriteU32LE bytes off v) head positions := by
  induction hc with
  | nil => exact IntrusiveChain.nil _
  | @cons h rest hne hbound hrest _ ih =>
    have hh : off + 4 ≤ h.toNat ∨ h.toNat + 4 ≤ off := hdisj h (List.mem_cons_self ..)
    have htailDisj : ∀ p ∈ rest, off + 4 ≤ p.toNat ∨ p.toNat + 4 ≤ off :=
      fun p hp => hdisj p (List.mem_cons_of_mem h hp)
    have hread : baReadU32LE (baWriteU32LE bytes off v) h.toNat = baReadU32LE bytes h.toNat :=
      baReadU32LE_write_disjoint bytes off h.toNat v hh
    exact IntrusiveChain.cons hne (by rw [baWriteU32LE_size]; exact hbound) hrest (hread ▸ ih htailDisj)

theorem resolveIntrusiveChainLoop_spec (patchVal : Nat → UInt32) :
    ∀ {fuel : Nat} {bytes : ByteArray} {head : UInt32} {positions : List UInt32},
      IntrusiveChain bytes head positions →
      positions.length ≤ fuel →
      let out := resolveIntrusiveChainLoop patchVal fuel bytes head
      (∀ p ∈ positions, baReadU32LE out p.toNat = patchVal p.toNat) ∧
      (∀ j, (∀ p ∈ positions, j < p.toNat ∨ p.toNat + 4 ≤ j) → out.get! j = bytes.get! j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro bytes head positions hc hlen
    cases hc with
    | nil => exact ⟨fun _ hp => (by cases hp), fun _ _ => rfl⟩
    | cons _ _ _ _ => simp at hlen
  | succ f ih =>
    intro bytes head positions hc hlen
    cases hc with
    | nil =>
      simp only [resolveIntrusiveChainLoop, beq_self_eq_true, ↓reduceIte]
      exact ⟨fun _ hp => (by cases hp), fun _ _ => trivial⟩
    | @cons _ rest hne hbound hdisj htail =>
      have hlen' : rest.length ≤ f := by simp at hlen; omega
      have hneF : (head == ivarBottom) = false := beq_false_of_ne hne
      simp only [resolveIntrusiveChainLoop, hneF, Bool.false_eq_true, ↓reduceIte, hbound]
      let bytes' := baWriteU32LE bytes head.toNat (patchVal head.toNat)
      have htail' : IntrusiveChain bytes' (baReadU32LE bytes head.toNat) rest :=
        intrusiveChain_write_disjoint htail head.toNat (patchVal head.toNat) hdisj
      obtain ⟨hpatchRest, hpresRest⟩ := ih htail' hlen'
      constructor
      · intro p hp
        rcases List.mem_cons.mp hp with hpEq | hpr
        · subst p
          have hszOut : (resolveIntrusiveChainLoop patchVal f bytes' (baReadU32LE bytes head.toNat)).size =
              bytes'.size := resolveIntrusiveChainLoop_size patchVal f bytes' _
          have hszB' : bytes'.size = bytes.size := baWriteU32LE_size bytes head.toNat _
          have hbyte : ∀ k, k < 4 →
              (resolveIntrusiveChainLoop patchVal f bytes' (baReadU32LE bytes head.toNat)).get! (head.toNat + k) =
                bytes'.get! (head.toNat + k) := by
            intro k hk
            apply hpresRest
            intro q hq
            rcases hdisj q hq with h1 | h2 <;> omega
          have hreadEq : baReadU32LE (resolveIntrusiveChainLoop patchVal f bytes' (baReadU32LE bytes head.toNat)) head.toNat =
              baReadU32LE bytes' head.toNat := by
            have hgen : ∀ (b1 b2 : ByteArray), b1.size = b2.size →
                (∀ k < 4, b1.get! (head.toNat + k) = b2.get! (head.toNat + k)) →
                baReadU32LE b1 head.toNat = baReadU32LE b2 head.toNat := by
              intro b1 b2 hszEq hkb
              unfold baReadU32LE; rw [hszEq]
              split
              · have k0 := hkb 0 (by omega); simp only [Nat.add_zero] at k0
                rw [k0, hkb 1 (by omega), hkb 2 (by omega), hkb 3 (by omega)]
              · rfl
            exact hgen _ _ hszOut hbyte
          rw [hreadEq]
          exact baReadU32LE_write_self bytes head.toNat (patchVal head.toNat) hbound
        · exact hpatchRest p hpr
      · intro j hj
        have hjH : j < head.toNat ∨ head.toNat + 4 ≤ j := hj head (List.mem_cons_self ..)
        have hjRest : ∀ q ∈ rest, j < q.toNat ∨ q.toNat + 4 ≤ j :=
          fun q hq => hj q (List.mem_cons_of_mem head hq)
        rw [hpresRest j hjRest]
        exact baWriteU32LE_get!_out bytes head.toNat j (patchVal head.toNat) hjH

/-! ## 2. Unboxed `LVarU16Slab`, Flat CSR Predecessors (`CsrPreds`), & Briggs–Torczon `SparseWorklist` -/

/-- 11-bit sBPF architectural register mask (`r0..r10`). -/
abbrev lvarMask11 : UInt16 := 0x07FF

/-- Bitwise subset on `UInt16` bitmasks (`a ⊆ b` iff `a &&& b = a`). -/
@[inline] def maskSub16 (a b : UInt16) : Prop :=
  (a &&& b) = a

theorem maskSub16_refl (a : UInt16) : maskSub16 a a := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp

theorem maskSub16_trans {a b c : UInt16} (h1 : maskSub16 a b) (h2 : maskSub16 b c) :
    maskSub16 a c := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have h1i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h1
  have h2i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h2
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at h1i h2i ⊢
  cases ha : a.toBitVec.getLsbD i <;> simp [ha] at h1i ⊢
  rw [h1i] at h2i; simpa using h2i

theorem maskSub16_antisymm {a b : UInt16} (h1 : maskSub16 a b) (h2 : maskSub16 b a) : a = b := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have h1i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h1
  have h2i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h2
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at h1i h2i
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> simp [ha, hb] at h1i h2i ⊢

theorem maskSub16_zero (a : UInt16) : maskSub16 0 a := by
  apply UInt16.eq_of_toBitVec_eq; simp

theorem maskSub16_or_left (a b : UInt16) : maskSub16 a (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> simp

theorem maskSub16_or_right (a b : UInt16) : maskSub16 b (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases b.toBitVec.getLsbD i <;> simp

theorem maskSub16_or_iff {a b c : UInt16} :
    maskSub16 (a ||| b) c ↔ maskSub16 a c ∧ maskSub16 b c := by
  constructor
  · intro h; exact ⟨maskSub16_trans (maskSub16_or_left a b) h, maskSub16_trans (maskSub16_or_right a b) h⟩
  · intro ⟨ha, hb⟩
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hai := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) ha
    have hbi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) hb
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hai hbi ⊢
    cases ha' : a.toBitVec.getLsbD i <;> cases hb' : b.toBitVec.getLsbD i <;>
      cases hc' : c.toBitVec.getLsbD i <;> simp [ha', hb', hc'] at hai hbi ⊢

theorem maskSub16_of_or_eq {a b : UInt16} (h : (b ||| a) = b) : maskSub16 a b := by
  rw [← h]; exact maskSub16_or_right b a

theorem maskSub16_and_lvarMask (a b : UInt16) (h : maskSub16 a b) :
    maskSub16 (a &&& lvarMask11) (b &&& lvarMask11) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have hi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at hi ⊢
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;>
    cases hm : lvarMask11.toBitVec.getLsbD i <;> simp [ha, hb, hm] at hi ⊢

/-- Exact 11-bit popcount (`0..11`) of `m &&& 0x07FF`. -/
def pop11U16 (m : UInt16) : Nat :=
  let b (k : UInt16) : Nat := if ((m >>> k) &&& 1) == 1 then 1 else 0
  b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 + b 9 + b 10

theorem pop11U16_le_11 (m : UInt16) : pop11U16 m ≤ 11 := by
  unfold pop11U16; dsimp only
  have hb : ∀ k : UInt16, (if ((m >>> k) &&& 1) == 1 then 1 else 0) ≤ 1 := fun k => by split <;> omega
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have h6 := hb 6; have h7 := hb 7; have h8 := hb 8; have h9 := hb 9; have h10 := hb 10
  omega

private theorem pop11U16_bit_eq (m k : UInt16) (hk : k.toNat < 11) :
    (((m >>> k) &&& 1) == 1) = m.toBitVec.getLsbD k.toNat := by
  have hsh : ∀ j, (m >>> k).toBitVec.getLsbD j = m.toBitVec.getLsbD (k.toNat + j) := by
    intro j
    change (m.toBitVec >>> (k.toBitVec.toNat % 16)).getLsbD j = _
    rw [BitVec.getLsbD_ushiftRight]
    have hmod : k.toBitVec.toNat % 16 = k.toNat := by
      change k.toNat % 16 = k.toNat; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have h1 : (((m >>> k) &&& 1) == 1) = true ↔ m.toBitVec.getLsbD k.toNat = true := by
    constructor
    · intro h
      have heq : ((m >>> k) &&& 1) = 1 := beq_iff_eq.mp h
      have h0 := congrArg (fun u : UInt16 => u.toBitVec.getLsbD 0) heq
      rw [UInt16.toBitVec_and, BitVec.getLsbD_and, hsh 0, Nat.add_zero] at h0
      have h1b : (1 : UInt16).toBitVec.getLsbD 0 = true := by decide
      rw [h1b, Bool.and_true] at h0; exact h0
    · intro h
      apply beq_iff_eq.mpr
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [UInt16.toBitVec_and, BitVec.getLsbD_and, hsh i]
      by_cases hi0 : i = 0
      · subst hi0
        have h1b : (1 : UInt16).toBitVec.getLsbD 0 = true := by decide
        rw [Nat.add_zero, h, h1b]; rfl
      · have h1b : (1 : UInt16).toBitVec.getLsbD i = false := by
          have : ∀ x : Fin 16, x.val ≠ 0 → (1#16 : BitVec 16).getLsbD x.val = false := by decide
          exact this ⟨i, hi⟩ hi0
        rw [h1b, Bool.and_false]
  cases hb : m.toBitVec.getLsbD k.toNat
  · cases h2 : (((m >>> k) &&& 1) == 1) with
    | false => rfl
    | true => rw [h1] at h2; rw [hb] at h2; cases h2
  · exact h1.mpr hb

theorem pop11U16_and_mask (m : UInt16) : pop11U16 (m &&& lvarMask11) = pop11U16 m := by
  unfold pop11U16; dsimp only
  have hbit : ∀ k : UInt16, k.toNat < 11 →
      ((((m &&& lvarMask11) >>> k) &&& 1) == 1) = (((m >>> k) &&& 1) == 1) := by
    intro k hk
    rw [pop11U16_bit_eq _ k hk, pop11U16_bit_eq _ k hk, UInt16.toBitVec_and, BitVec.getLsbD_and]
    have hm : (2047#16 : BitVec 16).getLsbD k.toNat = true := by
      have : ∀ x : Fin 11, (2047#16 : BitVec 16).getLsbD x.val = true := by decide
      exact this ⟨k.toNat, hk⟩
    change (m.toBitVec.getLsbD k.toNat && (2047#16 : BitVec 16).getLsbD k.toNat) = m.toBitVec.getLsbD k.toNat
    rw [hm, Bool.and_true]
  simp only [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
             hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide), hbit 7 (by decide),
             hbit 8 (by decide), hbit 9 (by decide), hbit 10 (by decide)]

theorem pop11U16_strict_of_or_ne (old req : UInt16)
    (hreq : (req &&& lvarMask11) = req) (hne : (old ||| req) ≠ old) :
    pop11U16 old < pop11U16 (old ||| req) := by
  have hbit_le : ∀ k : UInt16, k.toNat < 11 →
      (if ((old >>> k) &&& 1) == 1 then 1 else 0) ≤
      (if (((old ||| req) >>> k) &&& 1) == 1 then 1 else 0) := by
    intro k hk
    rw [pop11U16_bit_eq old k hk, pop11U16_bit_eq (old ||| req) k hk]
    simp only [UInt16.toBitVec_or, BitVec.getLsbD_or]
    cases old.toBitVec.getLsbD k.toNat <;> simp
  have hex : ∃ k : Nat, k < 11 ∧ old.toBitVec.getLsbD k = false ∧ req.toBitVec.getLsbD k = true := by
    apply Classical.byContradiction; intro hno; apply hne
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt16.toBitVec_or, BitVec.getLsbD_or]
    by_cases hi11 : i < 11
    · cases ho : old.toBitVec.getLsbD i
      · cases hr : req.toBitVec.getLsbD i
        · rfl
        · exact absurd ⟨i, hi11, ho, hr⟩ hno
      · simp
    · have hzero : (lvarMask11 : UInt16).toBitVec.getLsbD i = false := by
        have : ∀ x : Fin 16, ¬ x.val < 11 → (lvarMask11 : UInt16).toBitVec.getLsbD x.val = false := by decide
        exact this ⟨i, hi⟩ hi11
      have hri := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) hreq
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, hzero, Bool.and_false] at hri
      rw [← hri]; simp
  obtain ⟨k, hk11, hko, hkr⟩ := hex
  have hstrict : (if ((old >>> UInt16.ofNat k) &&& 1) == 1 then 1 else 0) <
      (if (((old ||| req) >>> UInt16.ofNat k) &&& 1) == 1 then 1 else 0) := by
    have hkN : (UInt16.ofNat k).toNat = k := by
      simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 16 by omega)]
    rw [pop11U16_bit_eq old (UInt16.ofNat k) (by omega),
        pop11U16_bit_eq (old ||| req) (UInt16.ofNat k) (by omega), hkN]
    simp [UInt16.toBitVec_or, BitVec.getLsbD_or, hko, hkr]
  unfold pop11U16; dsimp only
  have h0 := hbit_le 0 (by decide); have h1 := hbit_le 1 (by decide); have h2 := hbit_le 2 (by decide)
  have h3 := hbit_le 3 (by decide); have h4 := hbit_le 4 (by decide); have h5 := hbit_le 5 (by decide)
  have h6 := hbit_le 6 (by decide); have h7 := hbit_le 7 (by decide); have h8 := hbit_le 8 (by decide)
  have h9 := hbit_le 9 (by decide); have h10 := hbit_le 10 (by decide)
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (if ((old >>> 0) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 0) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 1) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 1) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 2) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 2) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 3) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 3) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 4) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 4) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 5) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 5) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 6) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 6) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 7) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 7) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 8) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 8) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 9) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 9) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 10) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 10) &&& 1) == 1 then 1 else 0) at hstrict; omega

/-- Unboxed `2 * cap`-byte 11-bit `UInt16` join-semilattice slab under `(|||, 0)`. -/
structure LVarU16Slab where
  cap : Nat
  buf : ByteArray
  hsz : buf.size = 2 * cap

instance : Inhabited LVarU16Slab where
  default := { cap := 0, buf := ByteArray.empty, hsz := rfl }

namespace LVarU16Slab

/-- Allocate an all-zero `LVarU16Slab` of capacity `cap` via `zeroByteArray`. -/
@[inline] def empty (cap : Nat) : LVarU16Slab where
  cap := cap
  buf := zeroByteArray (2 * cap)
  hsz := zeroByteArray_size (2 * cap)

/-- Raw 16-bit read at slot `i` (`0` if OOB). -/
@[inline] def getRaw (s : LVarU16Slab) (i : Nat) : UInt16 :=
  if i < s.cap then baReadU16LE s.buf (2 * i) else 0

/-- 11-bit lattice value at slot `i` (`0` if OOB). -/
@[inline] def get (s : LVarU16Slab) (i : Nat) : UInt16 :=
  if i < s.cap then baReadU16LE s.buf (2 * i) &&& lvarMask11 else 0

/-- Monotone join `s[i] := s[i] ||| (mask &&& 0x07FF)`. Returns `(s', true)` iff slot `i` strictly
    grew; on no-op, returns `(s, false)` without mutating `s.buf`. -/
@[inline] def join (s : LVarU16Slab) (i : Nat) (mask : UInt16) : LVarU16Slab × Bool :=
  if i < s.cap then
    let old := baReadU16LE s.buf (2 * i) &&& lvarMask11
    let m := mask &&& lvarMask11
    let nxt := old ||| m
    if nxt != old then
      ({ cap := s.cap, buf := baWriteU16LE s.buf (2 * i) nxt, hsz := by rw [baWriteU16LE_size, s.hsz] }, true)
    else
      (s, false)
  else
    (s, false)

/-- Pointwise lattice preorder on `LVarU16Slab`. -/
def Le (s₁ s₂ : LVarU16Slab) : Prop :=
  s₁.cap = s₂.cap ∧ ∀ i < s₁.cap, maskSub16 (s₁.get i) (s₂.get i)

theorem Le.refl (s : LVarU16Slab) : Le s s :=
  ⟨rfl, fun _ _ => maskSub16_refl _⟩

theorem Le.trans {s₁ s₂ s₃ : LVarU16Slab} (h12 : Le s₁ s₂) (h23 : Le s₂ s₃) : Le s₁ s₃ :=
  ⟨h12.1.trans h23.1, fun i hi => maskSub16_trans (h12.2 i hi) (h23.2 i (h12.1 ▸ hi))⟩

theorem Le.antisymm_get {s₁ s₂ : LVarU16Slab} (h12 : Le s₁ s₂) (h21 : Le s₂ s₁) :
    ∀ i, s₁.get i = s₂.get i := by
  intro i
  by_cases hi : i < s₁.cap
  · exact maskSub16_antisymm (h12.2 i hi) (h21.2 i (h12.1 ▸ hi))
  · unfold get; simp [hi, ← h12.1]

theorem get_empty (cap i : Nat) : (empty cap).get i = 0 := by
  unfold get empty; dsimp only
  split
  · rw [baReadU16LE_zeroByteArray]; rfl
  · rfl

theorem le_empty_left (s : LVarU16Slab) : Le (empty s.cap) s := by
  refine ⟨rfl, fun i _ => ?_⟩
  rw [get_empty]
  exact maskSub16_zero _

theorem join_cap (s : LVarU16Slab) (i : Nat) (mask : UInt16) :
    (s.join i mask).1.cap = s.cap := by
  unfold join; split
  · dsimp only; split <;> rfl
  · rfl

theorem get_join_self (s : LVarU16Slab) (i : Nat) (mask : UInt16) (hi : i < s.cap) :
    (s.join i mask).1.get i = s.get i ||| (mask &&& lvarMask11) := by
  unfold join; simp only [hi, ↓reduceIte]
  by_cases hne : ((baReadU16LE s.buf (2 * i) &&& lvarMask11 ||| mask &&& lvarMask11) !=
      (baReadU16LE s.buf (2 * i) &&& lvarMask11)) = true
  · simp only [hne, ↓reduceIte]
    unfold get; dsimp only; simp only [hi, ↓reduceIte]
    rw [baReadU16LE_write_self s.buf (2 * i) _ (by rw [s.hsz]; omega)]
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases (baReadU16LE s.buf (2 * i)).toBitVec.getLsbD k <;>
      cases mask.toBitVec.getLsbD k <;> cases lvarMask11.toBitVec.getLsbD k <;> rfl
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have heq : (baReadU16LE s.buf (2 * i) &&& lvarMask11 ||| mask &&& lvarMask11) =
        (baReadU16LE s.buf (2 * i) &&& lvarMask11) := by
      cases hbeq : ((baReadU16LE s.buf (2 * i) &&& lvarMask11 ||| mask &&& lvarMask11) ==
          (baReadU16LE s.buf (2 * i) &&& lvarMask11))
      · exfalso; apply hne; simp [bne, hbeq]
      · exact beq_iff_eq.mp hbeq
    unfold get; simp only [hi, ↓reduceIte]; exact heq.symm

theorem get_join_ne (s : LVarU16Slab) (i j : Nat) (mask : UInt16) (hne : i ≠ j) :
    (s.join i mask).1.get j = s.get j := by
  unfold join
  split
  · dsimp only; split
    · unfold get; dsimp only
      by_cases hj : j < s.cap
      · simp only [hj, ↓reduceIte]
        rw [baReadU16LE_write_disjoint s.buf (2 * i) (2 * j) _ (by omega)]
      · simp [hj]
    · rfl
  · rfl

theorem join_unchanged_eq (s : LVarU16Slab) (i : Nat) (mask : UInt16)
    (hf : (s.join i mask).2 = false) :
    (s.join i mask).1 = s := by
  unfold join at hf ⊢
  by_cases hi : i < s.cap
  · simp only [hi, ↓reduceIte] at hf ⊢
    split at hf
    · cases hf
    · rename_i hne; simp [hne]
  · simp only [hi, ↓reduceIte]

theorem le_join (s : LVarU16Slab) (i : Nat) (mask : UInt16) : Le s (s.join i mask).1 := by
  refine ⟨(join_cap s i mask).symm, fun j hj => ?_⟩
  by_cases heq : i = j
  · subst heq; rw [get_join_self s i mask hj]; exact maskSub16_or_left _ _
  · rw [get_join_ne s i j mask heq]; exact maskSub16_refl _

theorem join_le_of_le {s sStar : LVarU16Slab} {i : Nat} {mask : UInt16}
    (hle : Le s sStar) (hm : i < s.cap → maskSub16 (mask &&& lvarMask11) (sStar.get i)) :
    Le (s.join i mask).1 sStar := by
  refine ⟨by rw [join_cap, hle.1], fun j hj => ?_⟩
  rw [join_cap] at hj
  by_cases heq : i = j
  · subst heq
    rw [get_join_self s i mask hj]
    exact maskSub16_or_iff.mpr ⟨hle.2 i hj, hm hj⟩
  · rw [get_join_ne s i j mask heq]
    exact hle.2 j hj

/-- Total 11-bit popcount across slots `0 .. n - 1` of `buf`. -/
def totalPop11Aux (buf : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => totalPop11Aux buf n + pop11U16 (baReadU16LE buf (2 * n))

/-- Total 11-bit popcount across all `s.cap` slots (bounded by `11 * s.cap`). -/
def totalPop11 (s : LVarU16Slab) : Nat :=
  totalPop11Aux s.buf s.cap

theorem totalPop11Aux_le (buf : ByteArray) : ∀ n, totalPop11Aux buf n ≤ 11 * n
  | 0 => by simp [totalPop11Aux]
  | n + 1 => by
    unfold totalPop11Aux
    have ih := totalPop11Aux_le buf n
    have hp := pop11U16_le_11 (baReadU16LE buf (2 * n))
    omega

theorem totalPop11_le (s : LVarU16Slab) : s.totalPop11 ≤ 11 * s.cap :=
  totalPop11Aux_le s.buf s.cap

private theorem totalPop11Aux_write (buf : ByteArray) (idx : Nat) (v : UInt16)
    (hsz : 2 * idx + 2 ≤ buf.size) :
    ∀ n,
      (n ≤ idx → totalPop11Aux (baWriteU16LE buf (2 * idx) v) n = totalPop11Aux buf n) ∧
      (idx < n → totalPop11Aux (baWriteU16LE buf (2 * idx) v) n + pop11U16 (baReadU16LE buf (2 * idx)) =
        totalPop11Aux buf n + pop11U16 v)
  | 0 => ⟨fun _ => rfl, fun h => by omega⟩
  | n + 1 => by
    have ih := totalPop11Aux_write buf idx v hsz n
    constructor
    · intro hle; unfold totalPop11Aux
      rw [ih.1 (by omega), baReadU16LE_write_disjoint buf (2 * idx) (2 * n) v (Or.inr (by omega))]
    · intro hlt; unfold totalPop11Aux
      by_cases heq : idx = n
      · subst heq
        rw [ih.1 (Nat.le_refl _), baReadU16LE_write_self buf (2 * idx) v hsz]; omega
      · rw [baReadU16LE_write_disjoint buf (2 * idx) (2 * n) v (Or.inl (by omega))]
        have := ih.2 (by omega); omega

theorem totalPop11_join_strict (s : LVarU16Slab) (i : Nat) (mask : UInt16)
    (hch : (s.join i mask).2 = true) :
    s.totalPop11 < (s.join i mask).1.totalPop11 := by
  unfold join at hch ⊢
  split at hch
  · rename_i hi
    simp only [hi, ↓reduceIte]
    dsimp only at hch ⊢
    split at hch
    · rename_i hne
      simp only [hne, ↓reduceIte]
      unfold totalPop11; dsimp only
      have hpopEq := (totalPop11Aux_write s.buf i
        ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11))
        (by rw [s.hsz]; omega) s.cap).2 hi
      have hreqM : ((mask &&& lvarMask11) &&& lvarMask11) = (mask &&& lvarMask11) := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]; cases lvarMask11.toBitVec.getLsbD k <;> simp
      have hlt : pop11U16 (baReadU16LE s.buf (2 * i)) <
          pop11U16 ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)) := by
        rw [← pop11U16_and_mask (baReadU16LE s.buf (2 * i))]
        exact pop11U16_strict_of_or_ne _ _ hreqM (bne_iff_ne.mp hne)
      omega
    · cases hch
  · cases hch

theorem totalPop11_join_le (s : LVarU16Slab) (i : Nat) (mask : UInt16) :
    s.totalPop11 ≤ (s.join i mask).1.totalPop11 := by
  cases hch : (s.join i mask).2 with
  | true => exact Nat.le_of_lt (totalPop11_join_strict s i mask hch)
  | false => rw [join_unchanged_eq s i mask hch]; exact Nat.le_refl _

/-- Exact raw-bit preservation predicate relative to an initial `s0`:
    any slot whose low 11 bits have not changed from `s0` still holds its exact raw 16-bit word
    from `s0`, and any slot whose low 11 bits changed holds a clean 11-bit word (top 5 bits = 0). -/
def RawCleanFrom (s0 s : LVarU16Slab) : Prop :=
  s.cap = s0.cap ∧
  ∀ i < s0.cap,
    (s.get i = s0.get i → s.getRaw i = s0.getRaw i) ∧
    (s.get i ≠ s0.get i → s.getRaw i = s.get i)

theorem rawCleanFrom_refl (s0 : LVarU16Slab) : RawCleanFrom s0 s0 :=
  ⟨rfl, fun _ _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩⟩

theorem rawCleanFrom_join {s0 s : LVarU16Slab} (hrc : RawCleanFrom s0 s)
    (hle0 : Le s0 s) (i : Nat) (mask : UInt16) :
    RawCleanFrom s0 (s.join i mask).1 := by
  refine ⟨by rw [join_cap, hrc.1], fun j hj => ?_⟩
  have hjs : j < s.cap := by rw [hrc.1]; exact hj
  by_cases hij : i = j
  · subst hij
    unfold join
    simp only [hjs, ↓reduceIte]
    by_cases hne : ((baReadU16LE s.buf (2 * i) &&& lvarMask11 ||| mask &&& lvarMask11) !=
        (baReadU16LE s.buf (2 * i) &&& lvarMask11)) = true
    · simp only [hne, ↓reduceIte]
      have hnewRaw :
          ({ cap := s.cap, buf := baWriteU16LE s.buf (2 * i)
               ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)),
             hsz := by rw [baWriteU16LE_size, s.hsz] } : LVarU16Slab).getRaw i =
          ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)) := by
        unfold getRaw; dsimp only; simp only [hjs, ↓reduceIte]
        exact baReadU16LE_write_self s.buf (2 * i) _ (by rw [s.hsz]; omega)
      have hnewClean :
          (((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)) &&& lvarMask11) =
          ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)) := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
        simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases (baReadU16LE s.buf (2 * i)).toBitVec.getLsbD k <;>
          cases mask.toBitVec.getLsbD k <;> cases lvarMask11.toBitVec.getLsbD k <;> rfl
      have hnewGet :
          ({ cap := s.cap, buf := baWriteU16LE s.buf (2 * i)
               ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)),
             hsz := by rw [baWriteU16LE_size, s.hsz] } : LVarU16Slab).get i =
          ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)) := by
        unfold get; dsimp only; simp only [hjs, ↓reduceIte]
        rw [baReadU16LE_write_self s.buf (2 * i) _ (by rw [s.hsz]; omega), hnewClean]
      have hneStrict : ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)) ≠ s0.get i := by
        intro heq
        have hsub0 : maskSub16 (s0.get i) (s.get i) := hle0.2 i hj
        have hsub1 : maskSub16 (s.get i) ((baReadU16LE s.buf (2 * i) &&& lvarMask11) ||| (mask &&& lvarMask11)) := by
          unfold get; simp only [hjs, ↓reduceIte]; exact maskSub16_or_left _ _
        rw [heq] at hsub1
        have hEqS : s.get i = s0.get i := maskSub16_antisymm hsub1 hsub0
        have hgetS : s.get i = baReadU16LE s.buf (2 * i) &&& lvarMask11 := by unfold get; simp [hjs]
        rw [hgetS] at hEqS
        rw [← hEqS] at heq
        exact (bne_iff_ne.mp hne) heq
      constructor
      · intro hcontr; rw [hnewGet] at hcontr; exact absurd hcontr hneStrict
      · intro _; rw [hnewRaw, hnewGet]
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hrc.2 i hj
  · have hgetEq : (s.join i mask).1.get j = s.get j := get_join_ne s i j mask hij
    have hrawEq : (s.join i mask).1.getRaw j = s.getRaw j := by
      unfold join; split
      · dsimp only; split
        · unfold getRaw; dsimp only; simp only [hjs, ↓reduceIte]
          exact baReadU16LE_write_disjoint s.buf (2 * i) (2 * j) _ (by omega)
        · rfl
      · rfl
    rw [hgetEq, hrawEq]
    exact hrc.2 j hj

/-- Bit-for-bit `ByteArray` equality of two `RawCleanFrom s0` slabs that agree on all 11-bit values! -/
theorem eq_buf_of_get_eq {s0 s1 s2 : LVarU16Slab}
    (h1 : RawCleanFrom s0 s1) (h2 : RawCleanFrom s0 s2)
    (hget : ∀ i < s0.cap, s1.get i = s2.get i) :
    s1.buf = s2.buf := by
  apply byteArray_ext_u16 (b1 := s1.buf) (b2 := s2.buf) (n := s0.cap)
  · rw [s1.hsz, h1.1]
  · rw [s2.hsz, h2.1]
  · intro i hi
    have hi1 : i < s1.cap := by rw [h1.1]; exact hi
    have hi2 : i < s2.cap := by rw [h2.1]; exact hi
    have hgi := hget i hi
    have hr1 : baReadU16LE s1.buf (2 * i) = s1.getRaw i := by unfold getRaw; simp [hi1]
    have hr2 : baReadU16LE s2.buf (2 * i) = s2.getRaw i := by unfold getRaw; simp [hi2]
    rw [hr1, hr2]
    by_cases h0 : s1.get i = s0.get i
    · rw [(h1.2 i hi).1 h0, (h2.2 i hi).1 (hgi ▸ h0)]
    · rw [(h1.2 i hi).2 h0, (h2.2 i hi).2 (hgi ▸ h0), hgi]

end LVarU16Slab

/-! ### 2.1 Flat CSR Predecessor Graph (`CsrPreds`, Zero `Array (Array Nat)`) -/

/-- Flat Compressed-Sparse-Row predecessor graph backed by two unboxed `UInt32` `ByteArray` slabs
    (`head : 4 * (numNodes + 1)` bytes, `edges : 4 * numEdges` bytes; `0` inner heap arrays). -/
structure CsrPreds where
  numNodes : Nat
  numEdges : Nat
  head     : ByteArray
  edges    : ByteArray
  hHead    : head.size = 4 * (numNodes + 1)
  hEdges   : edges.size = 4 * numEdges

namespace CsrPreds

/-- Start index in `edges` for predecessors of node `u`. -/
@[inline] def edgeStart (g : CsrPreds) (u : Nat) : Nat :=
  if u ≤ g.numNodes then (baReadU32LE g.head (4 * u)).toNat else 0

/-- Exclusive end index in `edges` for predecessors of node `u`. -/
@[inline] def edgeEnd (g : CsrPreds) (u : Nat) : Nat :=
  if u < g.numNodes then (baReadU32LE g.head (4 * (u + 1))).toNat else 0

/-- Predecessor node ID at CSR edge slot `k`. -/
@[inline] def edgeAt (g : CsrPreds) (k : Nat) : Nat :=
  if k < g.numEdges then (baReadU32LE g.edges (4 * k)).toNat else 0

/-- Proposition: predecessor `p` appears in `u`'s CSR predecessor range `[edgeStart u, edgeEnd u)`. -/
def ContainsEdge (g : CsrPreds) (p u : Nat) : Prop :=
  ∃ k, g.edgeStart u ≤ k ∧ k < g.edgeEnd u ∧ g.edgeAt k = p

/-- Increment `UInt32` counter at `4 * t` in `counts` if `t < n`. -/
@[inline] private def bumpCount (n : Nat) (counts : ByteArray) (t : Nat) : ByteArray :=
  if t < n then
    let c := baReadU32LE counts (4 * t)
    baWriteU32LE counts (4 * t) (c + 1)
  else counts

private theorem bumpCount_size (n : Nat) (counts : ByteArray) (t : Nat) :
    (bumpCount n counts t).size = counts.size := by
  unfold bumpCount; split
  · exact baWriteU32LE_size _ _ _
  · rfl

/-- Pass 1 of CSR construction: count exact in-degrees for a `≤ 2`-successor graph `(succ0, succ1)`. -/
def countDeg2Loop (n : Nat) (succ0 succ1 : Nat → Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, counts => counts
  | rem + 1, p, counts =>
    let t0 := succ0 p
    let c1 := bumpCount n counts t0
    let t1 := succ1 p
    let c2 := if t1 != t0 then bumpCount n c1 t1 else c1
    countDeg2Loop n succ0 succ1 rem (p + 1) c2

private theorem countDeg2Loop_size (n : Nat) (succ0 succ1 : Nat → Nat) :
    ∀ rem p counts, (countDeg2Loop n succ0 succ1 rem p counts).size = counts.size
  | 0, _, _ => rfl
  | rem + 1, p, counts => by
    unfold countDeg2Loop; rw [countDeg2Loop_size]
    split <;> simp [bumpCount_size]

/-- Exact count of predecessors `q < limit` having `u` as a successor (`succ0 q = u ∨ succ1 q = u`). -/
def predDegUpTo (succ0 succ1 : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => predDegUpTo succ0 succ1 u p + (if succ0 p = u ∨ succ1 p = u then 1 else 0)

/-- Exclusive prefix sum of `predDegUpTo succ0 succ1 k limit` over `k ∈ [0, m)`. -/
def sumPredDeg (succ0 succ1 : Nat → Nat) (limit : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumPredDeg succ0 succ1 limit m + predDegUpTo succ0 succ1 m limit

private theorem predDegUpTo_succ (succ0 succ1 : Nat → Nat) (u p : Nat) :
    predDegUpTo succ0 succ1 u (p + 1) =
      predDegUpTo succ0 succ1 u p + (if succ0 p = u ∨ succ1 p = u then 1 else 0) := rfl

private theorem sumPredDeg_succ (succ0 succ1 : Nat → Nat) (limit m : Nat) :
    sumPredDeg succ0 succ1 limit (m + 1) =
      sumPredDeg succ0 succ1 limit m + predDegUpTo succ0 succ1 m limit := rfl

private theorem predDegUpTo_le (succ0 succ1 : Nat → Nat) (u : Nat) :
    ∀ p, predDegUpTo succ0 succ1 u p ≤ p
  | 0 => Nat.le_refl 0
  | p + 1 => by
    rw [predDegUpTo_succ]; have := predDegUpTo_le succ0 succ1 u p; split <;> omega

private theorem predDegUpTo_mono (succ0 succ1 : Nat → Nat) (u : Nat) :
    ∀ {a b : Nat}, a ≤ b → predDegUpTo succ0 succ1 u a ≤ predDegUpTo succ0 succ1 u b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [predDegUpTo_succ]; split <;> omega

private theorem sumPredDeg_mono (succ0 succ1 : Nat → Nat) (limit : Nat) :
    ∀ {a b : Nat}, a ≤ b → sumPredDeg succ0 succ1 limit a ≤ sumPredDeg succ0 succ1 limit b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [sumPredDeg_succ]; omega

private theorem sumPredDeg_zero (succ0 succ1 : Nat → Nat) :
    ∀ m, sumPredDeg succ0 succ1 0 m = 0
  | 0 => rfl
  | m + 1 => by rw [sumPredDeg_succ, sumPredDeg_zero succ0 succ1 m]; rfl

private theorem sumPredDeg_step_le (succ0 succ1 : Nat → Nat) (p : Nat) :
    ∀ m, sumPredDeg succ0 succ1 (p + 1) m ≤
      sumPredDeg succ0 succ1 p m + (if succ0 p < m then 1 else 0) + (if succ1 p < m then 1 else 0)
  | 0 => by simp [sumPredDeg]
  | j + 1 => by
    rw [sumPredDeg_succ, sumPredDeg_succ, predDegUpTo_succ]
    have ihj := sumPredDeg_step_le succ0 succ1 p j
    by_cases h0 : succ0 p = j
    · by_cases h1 : succ1 p = j
      · simp [h0, h1] at ihj ⊢; omega
      · by_cases h1lt : succ1 p < j
        · have h1lt' : succ1 p < j + 1 := by omega
          simp [h0, h1, h1lt, h1lt'] at ihj ⊢; omega
        · have h1ge : ¬ succ1 p < j + 1 := by omega
          simp [h0, h1, h1lt, h1ge] at ihj ⊢; omega
    · by_cases h0lt : succ0 p < j
      · have h0lt' : succ0 p < j + 1 := by omega
        by_cases h1 : succ1 p = j
        · simp [h0, h0lt, h0lt', h1] at ihj ⊢; omega
        · by_cases h1lt : succ1 p < j
          · have h1lt' : succ1 p < j + 1 := by omega
            simp [h0, h0lt, h0lt', h1, h1lt, h1lt'] at ihj ⊢; omega
          · have h1ge : ¬ succ1 p < j + 1 := by omega
            simp [h0, h0lt, h0lt', h1, h1lt, h1ge] at ihj ⊢; omega
      · have h0ge : ¬ succ0 p < j + 1 := by omega
        by_cases h1 : succ1 p = j
        · simp [h0, h0lt, h0ge, h1] at ihj ⊢; omega
        · by_cases h1lt : succ1 p < j
          · have h1lt' : succ1 p < j + 1 := by omega
            simp [h0, h0lt, h0ge, h1, h1lt, h1lt'] at ihj ⊢; omega
          · have h1ge : ¬ succ1 p < j + 1 := by omega
            simp [h0, h0lt, h0ge, h1, h1lt, h1ge] at ihj ⊢; omega

private theorem sumPredDeg_le (succ0 succ1 : Nat → Nat) (m : Nat) :
    ∀ limit, sumPredDeg succ0 succ1 limit m ≤ 2 * limit
  | 0 => by rw [sumPredDeg_zero]; omega
  | p + 1 => by
    have ih := sumPredDeg_le succ0 succ1 m p
    have hs := sumPredDeg_step_le succ0 succ1 p m
    have hb0 : (if succ0 p < m then 1 else 0) ≤ 1 := by split <;> omega
    have hb1 : (if succ1 p < m then 1 else 0) ≤ 1 := by split <;> omega
    omega

private theorem countDeg2Loop_spec (n : Nat) (hn : n < 2 ^ 31) (succ0 succ1 : Nat → Nat) :
    ∀ rem p counts,
      p + rem ≤ n →
      counts.size = 4 * (n + 1) →
      (∀ u < n, (baReadU32LE counts (4 * u)).toNat = predDegUpTo succ0 succ1 u p) →
      ∀ u < n, (baReadU32LE (countDeg2Loop n succ0 succ1 rem p counts) (4 * u)).toNat =
        predDegUpTo succ0 succ1 u (p + rem)
  | 0, p, counts, _, _, hinv, u, hu => by simpa [countDeg2Loop] using hinv u hu
  | rem + 1, p, counts, hle, hsz, hinv, u, hu => by
    unfold countDeg2Loop; dsimp only
    let t0 := succ0 p
    let c1 := bumpCount n counts t0
    let t1 := succ1 p
    let c2 := if t1 != t0 then bumpCount n c1 t1 else c1
    have hsz1 : c1.size = 4 * (n + 1) := by rw [bumpCount_size, hsz]
    have hsz2 : c2.size = 4 * (n + 1) := by dsimp only [c2]; split <;> simp [bumpCount_size, hsz1]
    have hbump : ∀ (buf : ByteArray) (t q : Nat), buf.size = 4 * (n + 1) → q < n →
        (baReadU32LE buf (4 * q)).toNat < 2 ^ 32 - 1 →
        (baReadU32LE (bumpCount n buf t) (4 * q)).toNat =
          (baReadU32LE buf (4 * q)).toNat + (if t = q then 1 else 0) := by
      intro buf t q hb hqn hlt
      unfold bumpCount
      by_cases ht : t < n
      · simp only [ht, ↓reduceIte]
        by_cases heq : t = q
        · subst heq
          rw [baReadU32LE_write_self buf (4 * t) _ (by omega)]
          simp only [↓reduceIte, UInt32.toNat_add, UInt32.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        · rw [baReadU32LE_write_disjoint buf (4 * t) (4 * q) _ (by omega)]
          simp [heq]
      · have hne : t ≠ q := by omega
        simp [ht, hne]
    have hinv2 : ∀ q < n, (baReadU32LE c2 (4 * q)).toNat = predDegUpTo succ0 succ1 q (p + 1) := by
      intro q hq
      have hqLt : (baReadU32LE counts (4 * q)).toNat < 2 ^ 32 - 1 := by
        rw [hinv q hq]; have := predDegUpTo_le succ0 succ1 q p; omega
      have hc1 : (baReadU32LE c1 (4 * q)).toNat =
          predDegUpTo succ0 succ1 q p + (if t0 = q then 1 else 0) := by
        rw [hbump counts t0 q hsz hq hqLt, hinv q hq]
      have hqLt1 : (baReadU32LE c1 (4 * q)).toNat < 2 ^ 32 - 1 := by
        rw [hc1]; have := predDegUpTo_le succ0 succ1 q p; split <;> omega
      dsimp only [c2]
      by_cases hne01 : (t1 != t0) = true
      · simp only [hne01, ↓reduceIte]
        rw [hbump c1 t1 q hsz1 hq hqLt1, hc1]
        have htne : succ1 p ≠ succ0 p := bne_iff_ne.mp hne01
        rw [predDegUpTo_succ]
        dsimp only [t0, t1]
        by_cases h0 : succ0 p = q
        · have h1 : succ1 p ≠ q := fun h => htne (h.trans h0.symm)
          simp [h0, h1]
        · by_cases h1 : succ1 p = q
          · simp [h0, h1]
          · simp [h0, h1]
      · simp only [hne01, Bool.false_eq_true, ↓reduceIte, hc1]
        have hteq : succ1 p = succ0 p := by
          cases hbeq : (t1 == t0)
          · exfalso; apply hne01; simp [bne, hbeq]
          · exact beq_iff_eq.mp hbeq
        rw [predDegUpTo_succ]
        dsimp only [t0]
        by_cases h0 : succ0 p = q
        · simp [h0]
        · have h1 : succ1 p ≠ q := by rw [hteq]; exact h0
          simp [h0, h1]
    have ih := countDeg2Loop_spec n hn succ0 succ1 rem (p + 1) c2 (by omega) hsz2 hinv2 u hu
    rw [show p + 1 + rem = p + (rem + 1) by omega] at ih
    exact ih

/-- Prefix-sum loop converting in-degree counts into `(head, cursor, totalEdges)` in one pass. -/
def prefixSumLoop (counts : ByteArray) :
    Nat → Nat → Nat → ByteArray → ByteArray → ByteArray × ByteArray × Nat
  | 0, u, acc, head, cursor =>
    (baWriteU32LE head (4 * u) acc.toUInt32, baWriteU32LE cursor (4 * u) acc.toUInt32, acc)
  | rem + 1, u, acc, head, cursor =>
    let deg := (baReadU32LE counts (4 * u)).toNat
    let head' := baWriteU32LE head (4 * u) acc.toUInt32
    let cursor' := baWriteU32LE cursor (4 * u) acc.toUInt32
    prefixSumLoop counts rem (u + 1) (acc + deg) head' cursor'

private theorem prefixSumLoop_size (counts : ByteArray) :
    ∀ rem u acc head cursor,
      (prefixSumLoop counts rem u acc head cursor).1.size = head.size ∧
      (prefixSumLoop counts rem u acc head cursor).2.1.size = cursor.size
  | 0, _, _, _, _ => ⟨baWriteU32LE_size _ _ _, baWriteU32LE_size _ _ _⟩
  | rem + 1, u, acc, head, cursor => by
    unfold prefixSumLoop
    have ih := prefixSumLoop_size counts rem (u + 1)
      (acc + (baReadU32LE counts (4 * u)).toNat)
      (baWriteU32LE head (4 * u) acc.toUInt32)
      (baWriteU32LE cursor (4 * u) acc.toUInt32)
    rw [baWriteU32LE_size, baWriteU32LE_size] at ih
    exact ih

private theorem prefixSumLoop_spec (n : Nat) (hn : n < 2 ^ 31) (succ0 succ1 : Nat → Nat)
    (counts : ByteArray)
    (hcnt : ∀ u < n, (baReadU32LE counts (4 * u)).toNat = predDegUpTo succ0 succ1 u n) :
    ∀ rem u acc head cursor,
      u + rem = n →
      acc = sumPredDeg succ0 succ1 n u →
      head.size = 4 * (n + 1) →
      cursor = head →
      (∀ k < u, (baReadU32LE head (4 * k)).toNat = sumPredDeg succ0 succ1 n k) →
      let r := prefixSumLoop counts rem u acc head cursor
      r.2.1 = r.1 ∧
      r.2.2 = sumPredDeg succ0 succ1 n n ∧
      ∀ k ≤ n, (baReadU32LE r.1 (4 * k)).toNat = sumPredDeg succ0 succ1 n k
  | 0, u, acc, head, cursor, hsum, hacc, hsz, heqHC, hprev => by
    have hun : u = n := by omega
    subst u; subst cursor; subst acc
    unfold prefixSumLoop
    have hlt32 : sumPredDeg succ0 succ1 n n < 2 ^ 32 := by
      have := sumPredDeg_le succ0 succ1 n n; omega
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    by_cases hkn : k = n
    · subst k
      rw [baReadU32LE_write_self head (4 * n) _ (by omega)]
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
    · rw [baReadU32LE_write_disjoint head (4 * n) (4 * k) _ (by omega)]
      exact hprev k (by omega)
  | rem + 1, u, acc, head, cursor, hsum, hacc, hsz, heqHC, hprev => by
    subst cursor; subst acc
    unfold prefixSumLoop; dsimp only
    have huLt : u < n := by omega
    have hdeg : (baReadU32LE counts (4 * u)).toNat = predDegUpTo succ0 succ1 u n := hcnt u huLt
    have hacc' : sumPredDeg succ0 succ1 n u + (baReadU32LE counts (4 * u)).toNat =
        sumPredDeg succ0 succ1 n (u + 1) := by rw [hdeg]; rfl
    have hlt32 : sumPredDeg succ0 succ1 n u < 2 ^ 32 := by
      have h1 := sumPredDeg_mono succ0 succ1 n (show u ≤ n by omega)
      have h2 := sumPredDeg_le succ0 succ1 n n
      omega
    have hprev' : ∀ k < u + 1,
        (baReadU32LE (baWriteU32LE head (4 * u) (sumPredDeg succ0 succ1 n u).toUInt32) (4 * k)).toNat =
          sumPredDeg succ0 succ1 n k := by
      intro k hk
      by_cases hku : k = u
      · subst k
        rw [baReadU32LE_write_self head (4 * u) _ (by omega)]
        simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
      · rw [baReadU32LE_write_disjoint head (4 * u) (4 * k) _ (by omega)]
        exact hprev k (by omega)
    exact prefixSumLoop_spec n hn succ0 succ1 counts hcnt rem (u + 1) _ _ _
      (by omega) hacc' (by rw [baWriteU32LE_size]; exact hsz) rfl hprev'

/-- Scatter one predecessor edge `p -> t` into `edges[cursor[t]]` and advance `cursor[t]`. -/
@[inline] private def scatterOneEdge (n : Nat) (cursor edges : ByteArray) (p t : Nat) :
    ByteArray × ByteArray :=
  if t < n then
    let pos := baReadU32LE cursor (4 * t)
    let edges' := baWriteU32LE edges (4 * pos.toNat) p.toUInt32
    let cursor' := baWriteU32LE cursor (4 * t) (pos + 1)
    (cursor', edges')
  else (cursor, edges)

private theorem scatterOneEdge_size (n : Nat) (cursor edges : ByteArray) (p t : Nat) :
    (scatterOneEdge n cursor edges p t).1.size = cursor.size ∧
    (scatterOneEdge n cursor edges p t).2.size = edges.size := by
  unfold scatterOneEdge; split
  · exact ⟨baWriteU32LE_size _ _ _, baWriteU32LE_size _ _ _⟩
  · exact ⟨rfl, rfl⟩

/-- Pass 2 of CSR construction: scatter all predecessor IDs into `edges` using `cursor`. -/
def scatter2Loop (n : Nat) (succ0 succ1 : Nat → Nat) :
    Nat → Nat → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, cursor, edges => (cursor, edges)
  | rem + 1, p, cursor, edges =>
    let t0 := succ0 p
    let (c1, e1) := scatterOneEdge n cursor edges p t0
    let t1 := succ1 p
    let (c2, e2) := if t1 != t0 then scatterOneEdge n c1 e1 p t1 else (c1, e1)
    scatter2Loop n succ0 succ1 rem (p + 1) c2 e2

private theorem scatter2Loop_size (n : Nat) (succ0 succ1 : Nat → Nat) :
    ∀ rem p cursor edges,
      (scatter2Loop n succ0 succ1 rem p cursor edges).1.size = cursor.size ∧
      (scatter2Loop n succ0 succ1 rem p cursor edges).2.size = edges.size
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | rem + 1, p, cursor, edges => by
    unfold scatter2Loop; dsimp only
    have ih := scatter2Loop_size n succ0 succ1 rem (p + 1)
    have hs1 := scatterOneEdge_size n cursor edges p (succ0 p)
    split
    · have hs2 := scatterOneEdge_size n (scatterOneEdge n cursor edges p (succ0 p)).1
        (scatterOneEdge n cursor edges p (succ0 p)).2 p (succ1 p)
      exact ⟨(ih _ _).1.trans (hs2.1.trans hs1.1), (ih _ _).2.trans (hs2.2.trans hs1.2)⟩
    · exact ⟨(ih _ _).1.trans hs1.1, (ih _ _).2.trans hs1.2⟩

private theorem scatterOneEdge_spec (n : Nat) (hn : n < 2 ^ 31) (succ0 succ1 : Nat → Nat)
    (totalEdges : Nat) (htot : totalEdges = sumPredDeg succ0 succ1 n n)
    (p : Nat) (hp : p < n) (cur ed : ByteArray) (t : Nat) (extra : Nat → Nat)
    (hcs : cur.size = 4 * (n + 1)) (hes : ed.size = 4 * totalEdges)
    (hcu : ∀ u < n, (baReadU32LE cur (4 * u)).toNat = sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u p + extra u)
    (htRoom : t < n → predDegUpTo succ0 succ1 t p + extra t < predDegUpTo succ0 succ1 t n)
    (hallRoom : ∀ u < n, predDegUpTo succ0 succ1 u p + extra u ≤ predDegUpTo succ0 succ1 u n) :
    let r := scatterOneEdge n cur ed p t
    r.1.size = 4 * (n + 1) ∧ r.2.size = 4 * totalEdges ∧
    (∀ u < n, (baReadU32LE r.1 (4 * u)).toNat =
      sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u p + extra u + (if t = u then 1 else 0)) ∧
    (∀ u < n, ∀ k, sumPredDeg succ0 succ1 n u ≤ k →
      k < sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u p + extra u →
      baReadU32LE r.2 (4 * k) = baReadU32LE ed (4 * k)) ∧
    (t < n → (baReadU32LE r.2 (4 * (sumPredDeg succ0 succ1 n t + predDegUpTo succ0 succ1 t p + extra t))).toNat = p) := by
  have htotLt : totalEdges < 2 ^ 32 := by rw [htot]; have := sumPredDeg_le succ0 succ1 n n; omega
  have hpLt : p < 2 ^ 32 := by omega
  by_cases ht : t < n
  · unfold scatterOneEdge
    simp only [ht, ↓reduceIte]
    have hposEq : (baReadU32LE cur (4 * t)).toNat = sumPredDeg succ0 succ1 n t + predDegUpTo succ0 succ1 t p + extra t :=
      hcu t ht
    have hroom := htRoom ht
    have hposLtTot : (baReadU32LE cur (4 * t)).toNat < totalEdges := by
      rw [hposEq, htot]
      have h1 : sumPredDeg succ0 succ1 n t + predDegUpTo succ0 succ1 t n = sumPredDeg succ0 succ1 n (t + 1) := rfl
      have h2 := sumPredDeg_mono succ0 succ1 n (show t + 1 ≤ n by omega)
      omega
    refine ⟨by rw [baWriteU32LE_size]; exact hcs, by rw [baWriteU32LE_size]; exact hes, ?_, ?_, ?_⟩
    · intro u hu
      by_cases htu : t = u
      · subst u
        rw [baReadU32LE_write_self cur (4 * t) _ (by omega)]
        simp only [↓reduceIte, UInt32.toNat_add]
        have h1 : (1 : UInt32).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega), hposEq]
      · rw [baReadU32LE_write_disjoint cur (4 * t) (4 * u) _ (by omega)]
        simp [htu, hcu u hu]
    · intro u hu k hkLo hkHi
      have hnePos : (baReadU32LE cur (4 * t)).toNat ≠ k := by
        rw [hposEq]
        by_cases hut : u = t
        · subst u; omega
        · by_cases hltU : u < t
          · have h1 := hallRoom u hu
            have h2 : sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u n = sumPredDeg succ0 succ1 n (u + 1) := rfl
            have h3 := sumPredDeg_mono succ0 succ1 n (show u + 1 ≤ t by omega)
            omega
          · have h1 : sumPredDeg succ0 succ1 n t + predDegUpTo succ0 succ1 t n = sumPredDeg succ0 succ1 n (t + 1) := rfl
            have h2 := sumPredDeg_mono succ0 succ1 n (show t + 1 ≤ u by omega)
            omega
      exact baReadU32LE_write_disjoint ed (4 * (baReadU32LE cur (4 * t)).toNat) (4 * k) _ (by omega)
    · intro _
      rw [← hposEq, baReadU32LE_write_self ed (4 * (baReadU32LE cur (4 * t)).toNat) _ (by omega)]
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpLt]
  · have hEq : scatterOneEdge n cur ed p t = (cur, ed) := by
      unfold scatterOneEdge; simp [ht]
    dsimp only
    rw [hEq]
    refine ⟨hcs, hes, fun u hu => ?_, fun _ _ _ _ _ => rfl, fun h => absurd h ht⟩
    have hne : t ≠ u := by omega
    simp [hne, hcu u hu]

private theorem scatter2Loop_spec (n : Nat) (hn : n < 2 ^ 31) (succ0 succ1 : Nat → Nat)
    (totalEdges : Nat) (htot : totalEdges = sumPredDeg succ0 succ1 n n) :
    ∀ rem p cursor edges,
      p + rem ≤ n →
      cursor.size = 4 * (n + 1) →
      edges.size = 4 * totalEdges →
      (∀ u < n, (baReadU32LE cursor (4 * u)).toNat = sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u p) →
      (∀ q < p, ∀ u < n, (succ0 q = u ∨ succ1 q = u) →
        ∃ k, sumPredDeg succ0 succ1 n u ≤ k ∧
          k < sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u p ∧
          (baReadU32LE edges (4 * k)).toNat = q) →
      let r := scatter2Loop n succ0 succ1 rem p cursor edges
      ∀ q < p + rem, ∀ u < n, (succ0 q = u ∨ succ1 q = u) →
        ∃ k, sumPredDeg succ0 succ1 n u ≤ k ∧
          k < sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u (p + rem) ∧
          (baReadU32LE r.2 (4 * k)).toNat = q
  | 0, p, cursor, edges, _, _, _, _, hhas => by simpa [scatter2Loop] using hhas
  | rem + 1, p, cursor, edges, hle, hszC, hszE, hcur, hhas => by
    unfold scatter2Loop; dsimp only
    have hpLtN : p < n := by omega
    have h0Room : succ0 p < n → predDegUpTo succ0 succ1 (succ0 p) p + 0 < predDegUpTo succ0 succ1 (succ0 p) n := by
      intro _
      have h1 := predDegUpTo_mono succ0 succ1 (succ0 p) (show p + 1 ≤ n by omega)
      rw [predDegUpTo_succ] at h1
      simp at h1; omega
    have hall0 : ∀ u < n, predDegUpTo succ0 succ1 u p + 0 ≤ predDegUpTo succ0 succ1 u n := by
      intro u _; have := predDegUpTo_mono succ0 succ1 u (show p ≤ n by omega); omega
    obtain ⟨hszC1, hszE1, hcur1, hpres1, hnew1⟩ :=
      scatterOneEdge_spec n hn succ0 succ1 totalEdges htot p hpLtN cursor edges (succ0 p) (fun _ => 0)
        hszC hszE (fun u hu => by simp [hcur u hu]) h0Room hall0
    let r1 := scatterOneEdge n cursor edges p (succ0 p)
    let r2 := if succ1 p != succ0 p then scatterOneEdge n r1.1 r1.2 p (succ1 p) else r1
    have h2 : r2.1.size = 4 * (n + 1) ∧ r2.2.size = 4 * totalEdges ∧
        (∀ u < n, (baReadU32LE r2.1 (4 * u)).toNat = sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u (p + 1)) ∧
        (∀ q < p + 1, ∀ u < n, (succ0 q = u ∨ succ1 q = u) →
          ∃ k, sumPredDeg succ0 succ1 n u ≤ k ∧
            k < sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u (p + 1) ∧
            (baReadU32LE r2.2 (4 * k)).toNat = q) := by
      by_cases hne01 : (succ1 p != succ0 p) = true
      · have htne : succ1 p ≠ succ0 p := bne_iff_ne.mp hne01
        have h1Room : succ1 p < n → predDegUpTo succ0 succ1 (succ1 p) p + (if succ0 p = succ1 p then 1 else 0) <
            predDegUpTo succ0 succ1 (succ1 p) n := by
          intro _
          have hne' : succ0 p ≠ succ1 p := Ne.symm htne
          simp only [hne', ↓reduceIte, Nat.add_zero]
          have h1 := predDegUpTo_mono succ0 succ1 (succ1 p) (show p + 1 ≤ n by omega)
          rw [predDegUpTo_succ] at h1
          simp at h1; omega
        have hall1 : ∀ u < n, predDegUpTo succ0 succ1 u p + (if succ0 p = u then 1 else 0) ≤
            predDegUpTo succ0 succ1 u n := by
          intro u _
          have h1 := predDegUpTo_mono succ0 succ1 u (show p + 1 ≤ n by omega)
          rw [predDegUpTo_succ] at h1
          by_cases htu : succ0 p = u
          · simp [htu] at h1 ⊢; omega
          · simp [htu] at h1 ⊢; split at h1 <;> omega
        obtain ⟨hszC2, hszE2, hcur2, hpres2, hnew2⟩ :=
          scatterOneEdge_spec n hn succ0 succ1 totalEdges htot p hpLtN r1.1 r1.2 (succ1 p)
            (fun u => if succ0 p = u then 1 else 0) hszC1 hszE1
            (fun u hu => by have := hcur1 u hu; simp at this; omega) h1Room hall1
        have hr2Eq : r2 = scatterOneEdge n r1.1 r1.2 p (succ1 p) := by simp [r2, hne01]
        rw [hr2Eq]
        refine ⟨hszC2, hszE2, fun u hu => ?_, fun q hq u hu hor => ?_⟩
        · have hc := hcur2 u hu
          rw [predDegUpTo_succ]
          by_cases h0u : succ0 p = u
          · have h1u : succ1 p ≠ u := fun h => htne (h.trans h0u.symm)
            simp [h0u, h1u] at hc ⊢; omega
          · by_cases h1u : succ1 p = u
            · simp [h0u, h1u] at hc ⊢; omega
            · simp [h0u, h1u] at hc ⊢; omega
        · by_cases hqp : q < p
          · obtain ⟨k, hkLo, hkHi, hkEq⟩ := hhas q hqp u hu hor
            have h1 := hpres1 u hu k hkLo (by omega)
            have h2 := hpres2 u hu k hkLo (by split <;> omega)
            refine ⟨k, hkLo, ?_, ?_⟩
            · rw [predDegUpTo_succ]; split <;> omega
            · rw [h2, h1, hkEq]
          · have hqEq : q = p := by omega
            subst q
            rcases hor with h0u | h1u
            · subst u
              let k0 := sumPredDeg succ0 succ1 n (succ0 p) + predDegUpTo succ0 succ1 (succ0 p) p
              have hk2 := hpres2 (succ0 p) hu k0 (by omega) (by dsimp only [k0]; simp)
              refine ⟨k0, by omega, ?_, ?_⟩
              · rw [predDegUpTo_succ]; dsimp only [k0]; simp
              · rw [hk2]; have := hnew1 hu; simpa [k0] using this
            · subst u
              have hne' : succ0 p ≠ succ1 p := Ne.symm htne
              have hn2 := hnew2 hu
              simp only [hne', ↓reduceIte, Nat.add_zero] at hn2
              refine ⟨sumPredDeg succ0 succ1 n (succ1 p) + predDegUpTo succ0 succ1 (succ1 p) p, by omega, ?_, hn2⟩
              rw [predDegUpTo_succ]; simp
      · have hteq : succ1 p = succ0 p := by
          cases hbeq : (succ1 p == succ0 p)
          · exfalso; apply hne01; simp [bne, hbeq]
          · exact beq_iff_eq.mp hbeq
        have hr2Eq : r2 = r1 := by simp [r2, hne01]
        rw [hr2Eq]
        dsimp only [r1]
        refine ⟨hszC1, hszE1, fun u hu => ?_, fun q hq u hu hor => ?_⟩
        · have hc := hcur1 u hu
          rw [predDegUpTo_succ]
          by_cases h0u : succ0 p = u
          · simp [h0u] at hc ⊢; omega
          · have h1u : succ1 p ≠ u := by rw [hteq]; exact h0u
            simp [h0u, h1u] at hc ⊢; omega
        · by_cases hqp : q < p
          · obtain ⟨k, hkLo, hkHi, hkEq⟩ := hhas q hqp u hu hor
            have h1 := hpres1 u hu k hkLo (by omega)
            refine ⟨k, hkLo, ?_, ?_⟩
            · rw [predDegUpTo_succ]; split <;> omega
            · rw [h1, hkEq]
          · have hqEq : q = p := by omega
            subst q
            have h0u : u = succ0 p := by rcases hor with h | h; exact h.symm; exact (hteq.symm.trans h).symm
            subst u
            refine ⟨sumPredDeg succ0 succ1 n (succ0 p) + predDegUpTo succ0 succ1 (succ0 p) p, by omega, ?_, ?_⟩
            · rw [predDegUpTo_succ]; simp
            · have := hnew1 hu; simpa using this
    have ih := scatter2Loop_spec n hn succ0 succ1 totalEdges htot rem (p + 1) r2.1 r2.2
      (by omega) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    rw [show p + 1 + rem = p + (rem + 1) by omega] at ih
    exact ih

-- Keep the three mutable buffers distinct across compiler common-subexpression
-- elimination. Each allocation has a different consumer and dies independently.
@[noinline] private def emptyDegrees (n : Nat) := zeroByteArray (4 * (n + 1))
@[noinline] private def emptyCursor (n : Nat) := zeroByteArray (4 * (n + 1))

/-- Build a flat CSR predecessor graph in 2 linear `O(n)` passes over `(succ0, succ1)`
    (`0` `Array (Array Nat)` heap arrays). -/
def build2 (n : Nat) (succ0 succ1 : Nat → Nat) : CsrPreds :=
  let counts0 := emptyDegrees n
  let counts := countDeg2Loop n succ0 succ1 n 0 counts0
  let pr := prefixSumLoop counts n 0 0 (zeroByteArray (4 * (n + 1))) (emptyCursor n)
  let head := pr.1
  let cursor0 := pr.2.1
  let totalEdges := pr.2.2
  let edges0 := zeroByteArray (4 * totalEdges)
  let sc := scatter2Loop n succ0 succ1 n 0 cursor0 edges0
  { numNodes := n
    numEdges := totalEdges
    head     := head
    edges    := sc.2
    hHead    := by
      have h := (prefixSumLoop_size counts n 0 0 (zeroByteArray (4 * (n + 1))) (zeroByteArray (4 * (n + 1)))).1
      rw [zeroByteArray_size] at h
      exact h
    hEdges   := by
      have h := (scatter2Loop_size n succ0 succ1 n 0 cursor0 edges0).2
      rw [zeroByteArray_size] at h
      exact h }

/-- Specialize both passes on a single decoder. In particular, consuming the
    fallthrough does not issue another load of the packed slot. -/
@[specialize] private def countPairs (n : Nat) (succs : Nat → Nat × Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, counts => counts
  | rem + 1, pc, counts =>
    let (x, y) := succs pc
    let counts := bumpCount n counts x
    countPairs n succs rem (pc + 1) (if y != x then bumpCount n counts y else counts)

@[specialize] private def scatterPairs (n : Nat) (succs : Nat → Nat × Nat) :
    Nat → Nat → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, cursor, edges => (cursor, edges)
  | rem + 1, pc, cursor, edges =>
    let (x, y) := succs pc
    let (c, e) := scatterOneEdge n cursor edges pc x
    let (c, e) := if y != x then scatterOneEdge n c e pc y else (c, e)
    scatterPairs n succs rem (pc + 1) c e

private theorem countPairs_eq (n : Nat) (f : Nat → Nat × Nat) :
    countPairs n f = countDeg2Loop n (fun i => (f i).1) (fun i => (f i).2) := by
  funext rem pc counts
  induction rem generalizing pc counts with
  | zero => rfl
  | succ rem ih => rw [countPairs, countDeg2Loop]; exact ih _ _

private theorem scatterPairs_eq (n : Nat) (f : Nat → Nat × Nat) :
    scatterPairs n f = scatter2Loop n (fun i => (f i).1) (fun i => (f i).2) := by
  funext rem pc cursor edges
  induction rem generalizing pc cursor edges with
  | zero => rfl
  | succ rem ih => rw [scatterPairs, scatter2Loop]; exact ih _ _ _

@[inline] def buildPairs (n : Nat) (f : Nat → Nat × Nat) : CsrPreds :=
  let counts := countPairs n f n 0 (emptyDegrees n)
  let pr := prefixSumLoop counts n 0 0 (zeroByteArray (4 * (n + 1))) (emptyCursor n)
  let edges := scatterPairs n f n 0 pr.2.1 (zeroByteArray (4 * pr.2.2))
  { numNodes := n, numEdges := pr.2.2, head := pr.1, edges := edges.2
    hHead := (prefixSumLoop_size counts n 0 0 _ _).1.trans (zeroByteArray_size _)
    hEdges := by
      unfold edges
      rw [scatterPairs_eq]
      exact (scatter2Loop_size _ _ _ _ _ _ _).2.trans (zeroByteArray_size _) }

theorem buildPairs_eq (n : Nat) (f : Nat → Nat × Nat) :
    buildPairs n f = build2 n (fun i => (f i).1) (fun i => (f i).2) := by
  simp only [buildPairs, build2, countPairs_eq, scatterPairs_eq]

#trjitt_verify_axioms countPairs_eq
#trjitt_verify_axioms scatterPairs_eq
#trjitt_verify_axioms buildPairs_eq

/-- **Pure-Kernel Soundness of 2-Pass Flat CSR Builder (`build2_sound`):**
    Every graph edge `p -> u` (`succ0 p = u ∨ succ1 p = u`, `p < n`, `u < n`) is stored inside
    `(build2 n succ0 succ1)`'s predecessor slice `[edgeStart u, edgeEnd u)`. -/
theorem build2_sound (n : Nat) (hn : n < 2 ^ 31) (succ0 succ1 : Nat → Nat) :
    let g := build2 n succ0 succ1
    g.numNodes = n ∧
    ∀ p < n, ∀ u < n, (succ0 p = u ∨ succ1 p = u) → g.ContainsEdge p u := by
  dsimp only [build2, emptyDegrees, emptyCursor]
  have hcnt := countDeg2Loop_spec n hn succ0 succ1 n 0 (zeroByteArray (4 * (n + 1)))
    (by omega) (zeroByteArray_size _) (fun u _ => by rw [baReadU32LE_zeroByteArray]; rfl)
  simp only [Nat.zero_add] at hcnt
  let counts := countDeg2Loop n succ0 succ1 n 0 (zeroByteArray (4 * (n + 1)))
  have hps := prefixSumLoop_spec n hn succ0 succ1 counts hcnt n 0 0
    (zeroByteArray (4 * (n + 1))) (zeroByteArray (4 * (n + 1)))
    (by omega) rfl (zeroByteArray_size _) rfl (fun _ hk => by omega)
  let pr := prefixSumLoop counts n 0 0 (zeroByteArray (4 * (n + 1))) (zeroByteArray (4 * (n + 1)))
  have hszHead : pr.1.size = 4 * (n + 1) := by
    have := (prefixSumLoop_size counts n 0 0 (zeroByteArray (4 * (n + 1))) (zeroByteArray (4 * (n + 1)))).1
    simpa [zeroByteArray_size] using this
  have hszCur : pr.2.1.size = 4 * (n + 1) := by rw [hps.1]; exact hszHead
  have hcur0 : ∀ u < n, (baReadU32LE pr.2.1 (4 * u)).toNat = sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u 0 := by
    intro u hu
    rw [hps.1, hps.2.2 u (by omega)]; rfl
  have hsc := scatter2Loop_spec n hn succ0 succ1 pr.2.2 hps.2.1 n 0 pr.2.1 (zeroByteArray (4 * pr.2.2))
    (by omega) hszCur (zeroByteArray_size _) hcur0 (fun _ hq => by omega)
  simp only [Nat.zero_add] at hsc
  refine ⟨rfl, fun p hp u hu hor => ?_⟩
  obtain ⟨k, hkLo, hkHi, hkEq⟩ := hsc p hp u hu hor
  have hkLtTot : k < pr.2.2 := by
    rw [hps.2.1]
    have h1 : sumPredDeg succ0 succ1 n u + predDegUpTo succ0 succ1 u n = sumPredDeg succ0 succ1 n (u + 1) := rfl
    have h2 := sumPredDeg_mono succ0 succ1 n (show u + 1 ≤ n by omega)
    omega
  refine ⟨k, ?_, ?_, ?_⟩
  · unfold edgeStart; dsimp only
    simp only [show u ≤ n by omega, ↓reduceIte]
    rw [hps.2.2 u (by omega)]; exact hkLo
  · unfold edgeEnd; dsimp only
    simp only [hu, ↓reduceIte]
    rw [hps.2.2 (u + 1) (by omega)]
    exact hkHi
  · unfold edgeAt; dsimp only
    change (if k < pr.2.2 then (baReadU32LE (scatter2Loop n succ0 succ1 n 0 pr.2.1 (zeroByteArray (4 * pr.2.2))).2 (4 * k)).toNat else 0) = p
    simp only [hkLtTot, ↓reduceIte]
    exact hkEq

end CsrPreds

/-! ### 2.2 Briggs–Torczon `SparseWorklist` (`O(1)` Bitset + Unboxed `UInt32` Stack) -/

/-- Test bit `i` in a packed `ByteArray` bitset. -/
@[inline] def rawBitTest (bs : ByteArray) (i : Nat) : Bool :=
  let byteIdx := i / 8
  if byteIdx < bs.size then ((bs.get! byteIdx >>> (i % 8).toUInt8) &&& 1) == 1 else false

/-- Set bit `i` in a packed `ByteArray` bitset in place. -/
@[inline] def rawBitSet (bs : ByteArray) (i : Nat) : ByteArray :=
  let byteIdx := i / 8
  if byteIdx < bs.size then
    bs.set! byteIdx (bs.get! byteIdx ||| ((1 : UInt8) <<< (i % 8).toUInt8))
  else bs

/-- Clear bit `i` in a packed `ByteArray` bitset in place. -/
@[inline] def rawBitClear (bs : ByteArray) (i : Nat) : ByteArray :=
  let byteIdx := i / 8
  if byteIdx < bs.size then
    bs.set! byteIdx (bs.get! byteIdx &&& ~~~((1 : UInt8) <<< (i % 8).toUInt8))
  else bs

private theorem rawBitSet_size (bs : ByteArray) (i : Nat) : (rawBitSet bs i).size = bs.size := by
  unfold rawBitSet; dsimp only; split <;> simp [ByteArray.size_set!]

private theorem rawBitClear_size (bs : ByteArray) (i : Nat) : (rawBitClear bs i).size = bs.size := by
  unfold rawBitClear; dsimp only; split <;> simp [ByteArray.size_set!]

private theorem rawBitTest_zeroByteArray (n i : Nat) : rawBitTest (zeroByteArray n) i = false := by
  unfold rawBitTest; dsimp only
  split
  · rw [zeroByteArray_get!]
    have h0 : ((0 : UInt8) >>> (i % 8).toUInt8) = 0 := by apply UInt8.eq_of_toBitVec_eq; simp
    rw [h0]; decide
  · rfl

private theorem u8_bit_test_eq (b : UInt8) (k : Nat) (hk : k < 8) :
    (((b >>> k.toUInt8) &&& 1) == 1) = b.toBitVec.getLsbD k := by
  have hk8 : k.toUInt8.toNat = k := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega)]
  have hsh : ∀ j, (b >>> k.toUInt8).toBitVec.getLsbD j = b.toBitVec.getLsbD (k + j) := by
    intro j
    change (b.toBitVec >>> (k.toUInt8.toBitVec.toNat % 8)).getLsbD j = _
    rw [BitVec.getLsbD_ushiftRight]
    have hm : k.toUInt8.toBitVec.toNat % 8 = k := by
      change k.toUInt8.toNat % 8 = k; rw [hk8]; exact Nat.mod_eq_of_lt hk
    rw [hm]
  have hiff : (((b >>> k.toUInt8) &&& 1) == 1) = true ↔ b.toBitVec.getLsbD k = true := by
    constructor
    · intro h
      have heq := beq_iff_eq.mp h
      have h0 := congrArg (fun u : UInt8 => u.toBitVec.getLsbD 0) heq
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hsh 0, Nat.add_zero] at h0
      have h1 : (1 : UInt8).toBitVec.getLsbD 0 = true := by decide
      rw [h1, Bool.and_true] at h0; exact h0
    · intro h
      apply beq_iff_eq.mpr
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hsh i]
      by_cases hi0 : i = 0
      · subst hi0; have h1 : (1 : UInt8).toBitVec.getLsbD 0 = true := by decide
        rw [Nat.add_zero, h, h1]; rfl
      · have h1 : (1 : UInt8).toBitVec.getLsbD i = false := by
          have : ∀ x : Fin 8, x.val ≠ 0 → (1#8 : BitVec 8).getLsbD x.val = false := by decide
          exact this ⟨i, hi⟩ hi0
        rw [h1, Bool.and_false]
  cases hb : b.toBitVec.getLsbD k
  · cases h2 : (((b >>> k.toUInt8) &&& 1) == 1) with
    | false => rfl
    | true => rw [hiff] at h2; rw [hb] at h2; cases h2
  · exact hiff.mpr hb

private theorem u8_shl1_lsb (m j : Nat) (hm : m < 8) (hj : j < 8) :
    ((1 : UInt8) <<< m.toUInt8).toBitVec.getLsbD j = decide (m = j) := by
  have hm8 : m.toUInt8.toNat = m := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show m < 256 by omega)]
  change (1#8 <<< (m.toUInt8.toBitVec.toNat % 8)).getLsbD j = _
  have hmod : m.toUInt8.toBitVec.toNat % 8 = m := by
    change m.toUInt8.toNat % 8 = m; rw [hm8]; exact Nat.mod_eq_of_lt hm
  rw [hmod, BitVec.getLsbD_shiftLeft]
  by_cases hge : m ≤ j
  · by_cases heq : m = j
    · subst heq; simp [hj]
    · have hpos : j - m ≠ 0 := by omega
      have h0 : (1#8 : BitVec 8).getLsbD (j - m) = false := by
        have : ∀ x : Fin 8, x.val ≠ 0 → (1#8 : BitVec 8).getLsbD x.val = false := by decide
        exact this ⟨j - m, by omega⟩ hpos
      simp [heq, hge, h0]
  · have hne : m ≠ j := by omega
    simp [hge, hne]

private theorem ba_get!_set!_self_aux (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  change (b.data.setIfInBounds i v)[i]! = v
  simp [Array.setIfInBounds, hi]

private theorem ba_get!_set!_ne_aux (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  change (b.data.setIfInBounds i v)[j]! = b.data[j]!
  by_cases hi : i < b.size
  · by_cases hj : j < b.size
    · simp [Array.setIfInBounds, hi, hj, hne]
    · have hsz : (b.data.setIfInBounds i v).size = b.data.size := Array.size_setIfInBounds
      have hj' : ¬ j < (b.data.setIfInBounds i v).size := by rw [hsz]; exact hj
      rw [getElem!_neg _ j hj', getElem!_neg _ j hj]
  · simp [Array.setIfInBounds, hi]

private theorem rawBitTest_set_self (bs : ByteArray) (i : Nat) (hi : i / 8 < bs.size) :
    rawBitTest (rawBitSet bs i) i = true := by
  unfold rawBitTest rawBitSet
  simp only [hi, ↓reduceIte, ByteArray.size_set!]
  rw [ba_get!_set!_self_aux bs (i / 8) _ hi, u8_bit_test_eq _ (i % 8) (Nat.mod_lt i (by omega)),
      UInt8.toBitVec_or, BitVec.getLsbD_or,
      u8_shl1_lsb (i % 8) (i % 8) (Nat.mod_lt i (by omega)) (Nat.mod_lt i (by omega))]
  simp

private theorem rawBitTest_set_ne (bs : ByteArray) (i j : Nat) (hne : i ≠ j) :
    rawBitTest (rawBitSet bs i) j = rawBitTest bs j := by
  unfold rawBitSet
  by_cases hi : i / 8 < bs.size
  · simp only [hi, ↓reduceIte]
    unfold rawBitTest; rw [ByteArray.size_set!]
    by_cases hj : j / 8 < bs.size
    · simp only [hj, ↓reduceIte]
      by_cases hbyte : i / 8 = j / 8
      · rw [← hbyte, ba_get!_set!_self_aux bs (i / 8) _ hi]
        have hmodNe : i % 8 ≠ j % 8 := by omega
        rw [u8_bit_test_eq _ (j % 8) (Nat.mod_lt j (by omega)),
            u8_bit_test_eq _ (j % 8) (Nat.mod_lt j (by omega)),
            UInt8.toBitVec_or, BitVec.getLsbD_or,
            u8_shl1_lsb (i % 8) (j % 8) (Nat.mod_lt i (by omega)) (Nat.mod_lt j (by omega))]
        simp [hmodNe]
      · rw [ba_get!_set!_ne_aux bs (i / 8) (j / 8) _ hbyte]
    · simp [hj]
  · simp [hi]

private theorem rawBitTest_clear_self (bs : ByteArray) (i : Nat) (hi : i / 8 < bs.size) :
    rawBitTest (rawBitClear bs i) i = false := by
  have hmod : i % 8 < 8 := Nat.mod_lt i (by omega)
  unfold rawBitTest rawBitClear
  simp only [hi, ↓reduceIte, ByteArray.size_set!]
  rw [ba_get!_set!_self_aux bs (i / 8) _ hi, u8_bit_test_eq _ (i % 8) hmod,
      UInt8.toBitVec_and, UInt8.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not,
      u8_shl1_lsb (i % 8) (i % 8) hmod hmod]
  simp [hmod]

private theorem rawBitTest_clear_ne (bs : ByteArray) (i j : Nat) (hne : i ≠ j) :
    rawBitTest (rawBitClear bs i) j = rawBitTest bs j := by
  have hmodI : i % 8 < 8 := Nat.mod_lt i (by omega)
  have hmodJ : j % 8 < 8 := Nat.mod_lt j (by omega)
  unfold rawBitClear
  by_cases hi : i / 8 < bs.size
  · simp only [hi, ↓reduceIte]
    unfold rawBitTest; rw [ByteArray.size_set!]
    by_cases hj : j / 8 < bs.size
    · simp only [hj, ↓reduceIte]
      by_cases hbyte : i / 8 = j / 8
      · rw [← hbyte, ba_get!_set!_self_aux bs (i / 8) _ hi]
        have hmodNe : i % 8 ≠ j % 8 := by omega
        rw [u8_bit_test_eq _ (j % 8) hmodJ,
            u8_bit_test_eq _ (j % 8) hmodJ,
            UInt8.toBitVec_and, UInt8.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not,
            u8_shl1_lsb (i % 8) (j % 8) hmodI hmodJ]
        simp [hmodNe, hmodJ]
      · rw [ba_get!_set!_ne_aux bs (i / 8) (j / 8) _ hbyte]
    · simp [hj]
  · simp [hi]

/-- Number of set bits in `bs` across indices `0 .. n - 1` (specification helper for `sp ≤ cap`). -/
def bitPopCount (bs : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => bitPopCount bs n + (if rawBitTest bs n then 1 else 0)

private theorem bitPopCount_zeroByteArray (sz : Nat) : ∀ n, bitPopCount (zeroByteArray sz) n = 0
  | 0 => rfl
  | n + 1 => by unfold bitPopCount; rw [bitPopCount_zeroByteArray sz n, rawBitTest_zeroByteArray]; rfl

private theorem bitPopCount_le (bs : ByteArray) : ∀ n, bitPopCount bs n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by unfold bitPopCount; have := bitPopCount_le bs n; split <;> omega

private theorem bitPopCount_set_of_false (bs : ByteArray) (i : Nat)
    (hiByte : i / 8 < bs.size) (hfalse : rawBitTest bs i = false) :
    ∀ n,
      (n ≤ i → bitPopCount (rawBitSet bs i) n = bitPopCount bs n) ∧
      (i < n → bitPopCount (rawBitSet bs i) n = bitPopCount bs n + 1)
  | 0 => ⟨fun _ => rfl, fun h => by omega⟩
  | n + 1 => by
    have ih := bitPopCount_set_of_false bs i hiByte hfalse n
    constructor
    · intro hle; unfold bitPopCount
      rw [ih.1 (by omega), rawBitTest_set_ne bs i n (by omega)]
    · intro hlt; unfold bitPopCount
      by_cases heq : i = n
      · subst heq
        rw [ih.1 (Nat.le_refl _), rawBitTest_set_self bs i hiByte, hfalse]; simp
      · rw [ih.2 (by omega), rawBitTest_set_ne bs i n heq]; omega

private theorem bitPopCount_clear_of_true (bs : ByteArray) (i : Nat)
    (hiByte : i / 8 < bs.size) (htrue : rawBitTest bs i = true) :
    ∀ n,
      (n ≤ i → bitPopCount (rawBitClear bs i) n = bitPopCount bs n) ∧
      (i < n → bitPopCount (rawBitClear bs i) n + 1 = bitPopCount bs n)
  | 0 => ⟨fun _ => rfl, fun h => by omega⟩
  | n + 1 => by
    have ih := bitPopCount_clear_of_true bs i hiByte htrue n
    constructor
    · intro hle; unfold bitPopCount
      rw [ih.1 (by omega), rawBitTest_clear_ne bs i n (by omega)]
    · intro hlt; unfold bitPopCount
      by_cases heq : i = n
      · subst heq
        rw [ih.1 (Nat.le_refl _), rawBitTest_clear_self bs i hiByte, htrue]; simp
      · have h := ih.2 (by omega)
        rw [rawBitTest_clear_ne bs i n heq]; omega

/-- Well-formedness invariant of `SparseWorklist` (completely erased at runtime!). -/
def SparseWorklistWf (cap : Nat) (inQueue stack : ByteArray) (sp : Nat) : Prop :=
  sp = bitPopCount inQueue cap ∧
  (∀ k < sp,
    let u := (baReadU32LE stack (4 * k)).toNat
    u < cap ∧ rawBitTest inQueue u = true) ∧
  (∀ k1 k2, k1 < sp → k2 < sp → k1 ≠ k2 →
    baReadU32LE stack (4 * k1) ≠ baReadU32LE stack (4 * k2)) ∧
  (∀ u < cap, rawBitTest inQueue u = true →
    ∃ k < sp, (baReadU32LE stack (4 * k)).toNat = u)

/-- **Briggs–Torczon `SparseWorklist`:** `O(1)` membership bitset (`inQueue`) paired with an unboxed
    `UInt32` stack (`stack : ByteArray`, `sp : Nat`). Zero heap boxes, zero duplicate pushes. -/
structure SparseWorklist where
  cap     : Nat
  inQueue : ByteArray
  stack   : ByteArray
  sp      : Nat
  hCap    : cap < 2 ^ 32
  hInQ    : inQueue.size = (cap + 7) / 8
  hStk    : stack.size = 4 * cap
  hWf     : SparseWorklistWf cap inQueue stack sp

namespace SparseWorklist

/-- Allocate an empty `SparseWorklist` for node IDs `0 .. cap - 1`. -/
def empty (cap : Nat) (hCap : cap < 2 ^ 32) : SparseWorklist where
  cap     := cap
  inQueue := zeroByteArray ((cap + 7) / 8)
  stack   := zeroByteArray (4 * cap)
  sp      := 0
  hCap    := hCap
  hInQ    := zeroByteArray_size _
  hStk    := zeroByteArray_size _
  hWf     := ⟨(bitPopCount_zeroByteArray _ cap).symm,
              fun _ h => by omega, fun _ _ h => by omega,
              fun u _ ht => by rw [rawBitTest_zeroByteArray] at ht; cases ht⟩

theorem sp_le_cap (wl : SparseWorklist) : wl.sp ≤ wl.cap := by
  rw [wl.hWf.1]; exact bitPopCount_le wl.inQueue wl.cap

/-- `O(1)` membership test (`u ∈ wl`). -/
@[inline] def contains (wl : SparseWorklist) (u : Nat) : Bool :=
  u < wl.cap && rawBitTest wl.inQueue u

/-- `O(1)` deduplicated push (`pushIfAbsent`): pushes `u` iff `u < cap` and `u ∉ wl`. -/
@[inline] def pushIfAbsent (wl : SparseWorklist) (u : Nat) : SparseWorklist :=
  if hu : u < wl.cap then
    if hq : rawBitTest wl.inQueue u = false then
      have hiByte : u / 8 < wl.inQueue.size := by rw [wl.hInQ]; omega
      have hpop : bitPopCount (rawBitSet wl.inQueue u) wl.cap = wl.sp + 1 := by
        rw [wl.hWf.1]; exact (bitPopCount_set_of_false wl.inQueue u hiByte hq wl.cap).2 hu
      have hspLt : wl.sp < wl.cap := by
        have := bitPopCount_le (rawBitSet wl.inQueue u) wl.cap; omega
      have huU32 : u.toUInt32.toNat = u := by
        simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hu wl.hCap)]
      { cap     := wl.cap
        inQueue := rawBitSet wl.inQueue u
        stack   := baWriteU32LE wl.stack (4 * wl.sp) u.toUInt32
        sp      := wl.sp + 1
        hCap    := wl.hCap
        hInQ    := by rw [rawBitSet_size, wl.hInQ]
        hStk    := by rw [baWriteU32LE_size, wl.hStk]
        hWf     := by
          refine ⟨hpop.symm, ?_, ?_, ?_⟩
          · intro k hk
            by_cases hkeq : k = wl.sp
            · subst hkeq
              rw [baReadU32LE_write_self wl.stack (4 * wl.sp) _ (by rw [wl.hStk]; omega), huU32]
              exact ⟨hu, rawBitTest_set_self wl.inQueue u hiByte⟩
            · rw [baReadU32LE_write_disjoint wl.stack (4 * wl.sp) (4 * k) _ (by omega)]
              obtain ⟨hlt, htest⟩ := wl.hWf.2.1 k (by omega)
              refine ⟨hlt, ?_⟩
              by_cases heqU : u = (baReadU32LE wl.stack (4 * k)).toNat
              · rw [heqU] at hq; rw [hq] at htest; cases htest
              · rw [rawBitTest_set_ne wl.inQueue u _ heqU]; exact htest
          · intro k1 k2 hk1 hk2 hne
            by_cases h1 : k1 = wl.sp
            · subst h1
              have h2 : k2 < wl.sp := by omega
              rw [baReadU32LE_write_self wl.stack (4 * wl.sp) _ (by rw [wl.hStk]; omega),
                  baReadU32LE_write_disjoint wl.stack (4 * wl.sp) (4 * k2) _ (by omega)]
              intro hEq
              have hN := congrArg UInt32.toNat hEq
              rw [huU32] at hN
              have htest := (wl.hWf.2.1 k2 h2).2
              rw [← hN, hq] at htest; cases htest
            · by_cases h2 : k2 = wl.sp
              · subst h2
                have h1' : k1 < wl.sp := by omega
                rw [baReadU32LE_write_disjoint wl.stack (4 * wl.sp) (4 * k1) _ (by omega),
                    baReadU32LE_write_self wl.stack (4 * wl.sp) _ (by rw [wl.hStk]; omega)]
                intro hEq
                have hN := congrArg UInt32.toNat hEq
                rw [huU32] at hN
                have htest := (wl.hWf.2.1 k1 h1').2
                rw [hN, hq] at htest; cases htest
              · rw [baReadU32LE_write_disjoint wl.stack (4 * wl.sp) (4 * k1) _ (by omega),
                    baReadU32LE_write_disjoint wl.stack (4 * wl.sp) (4 * k2) _ (by omega)]
                exact wl.hWf.2.2.1 k1 k2 (by omega) (by omega) hne
          · intro v hv htest
            by_cases hvu : v = u
            · subst hvu
              refine ⟨wl.sp, by omega, ?_⟩
              rw [baReadU32LE_write_self wl.stack (4 * wl.sp) _ (by rw [wl.hStk]; omega), huU32]
            · rw [rawBitTest_set_ne wl.inQueue u v (Ne.symm hvu)] at htest
              obtain ⟨k, hk, hkeq⟩ := wl.hWf.2.2.2 v hv htest
              refine ⟨k, by omega, ?_⟩
              rw [baReadU32LE_write_disjoint wl.stack (4 * wl.sp) (4 * k) _ (by omega)]
              exact hkeq }
    else wl
  else wl

theorem pushIfAbsent_cap (wl : SparseWorklist) (u : Nat) :
    (wl.pushIfAbsent u).cap = wl.cap := by
  unfold pushIfAbsent; split
  · split <;> rfl
  · rfl

theorem contains_pushIfAbsent_self (wl : SparseWorklist) (u : Nat) (hu : u < wl.cap) :
    (wl.pushIfAbsent u).contains u = true := by
  unfold pushIfAbsent; simp only [hu, ↓reduceDIte]
  by_cases hq : rawBitTest wl.inQueue u = false
  · simp only [hq, ↓reduceDIte]
    unfold contains; dsimp only
    have hiByte : u / 8 < wl.inQueue.size := by rw [wl.hInQ]; omega
    simp [hu, rawBitTest_set_self wl.inQueue u hiByte]
  · simp only [hq, ↓reduceDIte]
    unfold contains
    have ht : rawBitTest wl.inQueue u = true := by
      cases hb : rawBitTest wl.inQueue u
      · exact absurd hb hq
      · rfl
    simp [hu, ht]

theorem contains_pushIfAbsent_mono (wl : SparseWorklist) (u v : Nat)
    (hv : wl.contains v = true) : (wl.pushIfAbsent u).contains v = true := by
  unfold pushIfAbsent
  split
  · split
    · rename_i hu hq
      unfold contains at hv ⊢; dsimp only
      have hvP := (Bool.and_eq_true _ _).mp hv
      have hvLt : v < wl.cap := decide_eq_true_eq.mp hvP.1
      have hvu : u ≠ v := by intro heq; subst heq; rw [hq] at hvP; cases hvP.2
      simp [hvLt, rawBitTest_set_ne wl.inQueue u v hvu, hvP.2]
    · exact hv
  · exact hv

/-- `O(1)` pop from a non-empty `SparseWorklist` (`0 < wl.sp`), returning `(u, wl')` with `u < cap`,
    `wl'.sp = wl.sp - 1`, and `contains` preserved for all `v ≠ u`. -/
@[inline] def pop (wl : SparseWorklist) (hpos : 0 < wl.sp) : Nat × SparseWorklist :=
  let sp' := wl.sp - 1
  let u := (baReadU32LE wl.stack (4 * sp')).toNat
  have huSpec := wl.hWf.2.1 sp' (by omega)
  have huLt : u < wl.cap := huSpec.1
  have huTrue : rawBitTest wl.inQueue u = true := huSpec.2
  have hiByte : u / 8 < wl.inQueue.size := by rw [wl.hInQ]; omega
  have hpop : bitPopCount (rawBitClear wl.inQueue u) wl.cap + 1 = wl.sp := by
    rw [wl.hWf.1]; exact (bitPopCount_clear_of_true wl.inQueue u hiByte huTrue wl.cap).2 huLt
  (u, { cap     := wl.cap
        inQueue := rawBitClear wl.inQueue u
        stack   := wl.stack
        sp      := sp'
        hCap    := wl.hCap
        hInQ    := by rw [rawBitClear_size, wl.hInQ]
        hStk    := wl.hStk
        hWf     := by
          refine ⟨by omega, ?_, ?_, ?_⟩
          · intro k hk
            obtain ⟨hlt, htest⟩ := wl.hWf.2.1 k (by omega)
            have hne : baReadU32LE wl.stack (4 * k) ≠ baReadU32LE wl.stack (4 * sp') :=
              wl.hWf.2.2.1 k sp' (by omega) (by omega) (by omega)
            have hneN : u ≠ (baReadU32LE wl.stack (4 * k)).toNat := by
              intro hEq
              apply hne
              apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              exact hEq.symm
            exact ⟨hlt, by rw [rawBitTest_clear_ne wl.inQueue u _ hneN]; exact htest⟩
          · intro k1 k2 hk1 hk2 hne
            exact wl.hWf.2.2.1 k1 k2 (by omega) (by omega) hne
          · intro v hv htest
            by_cases hvu : u = v
            · subst hvu; rw [rawBitTest_clear_self wl.inQueue u hiByte] at htest; cases htest
            · rw [rawBitTest_clear_ne wl.inQueue u v hvu] at htest
              obtain ⟨k, hk, hkeq⟩ := wl.hWf.2.2.2 v hv htest
              have hneSp : k ≠ sp' := by
                intro hke; subst hke; exact hvu hkeq
              exact ⟨k, by omega, hkeq⟩ })

theorem pop_props (wl : SparseWorklist) (hpos : 0 < wl.sp) :
    let (u, wl') := wl.pop hpos
    u < wl.cap ∧ wl'.cap = wl.cap ∧ wl'.sp = wl.sp - 1 ∧
    ∀ v, v ≠ u → wl.contains v = true → wl'.contains v = true := by
  unfold pop; dsimp only
  have huSpec := wl.hWf.2.1 (wl.sp - 1) (by omega)
  refine ⟨huSpec.1, rfl, rfl, fun v hv hcon => ?_⟩
  unfold contains at hcon ⊢; dsimp only
  have hp := (Bool.and_eq_true _ _).mp hcon
  have hvLt : v < wl.cap := decide_eq_true_eq.mp hp.1
  simp [hvLt, rawBitTest_clear_ne wl.inQueue _ v (Ne.symm hv), hp.2]

/-- Push all CSR predecessors `p ≥ minPred` of node `u` onto `wl` via `pushIfAbsent`. -/
def pushPredsLoop (g : CsrPreds) (minPred : Nat) :
    Nat → Nat → SparseWorklist → SparseWorklist
  | 0, _, wl => wl
  | rem + 1, k, wl =>
    let p := g.edgeAt k
    let wl' := if minPred ≤ p then wl.pushIfAbsent p else wl
    pushPredsLoop g minPred rem (k + 1) wl'

@[inline] def pushPreds (wl : SparseWorklist) (g : CsrPreds) (u : Nat) (minPred : Nat := 0) :
    SparseWorklist :=
  let s := g.edgeStart u
  let e := g.edgeEnd u
  pushPredsLoop g minPred (e - s) s wl

private theorem pushPredsLoop_cap (g : CsrPreds) (minPred : Nat) :
    ∀ rem k wl, (pushPredsLoop g minPred rem k wl).cap = wl.cap
  | 0, _, _ => rfl
  | rem + 1, k, wl => by
    unfold pushPredsLoop; rw [pushPredsLoop_cap]
    split
    · exact pushIfAbsent_cap _ _
    · rfl

theorem pushPreds_cap (wl : SparseWorklist) (g : CsrPreds) (u minPred : Nat) :
    (wl.pushPreds g u minPred).cap = wl.cap :=
  pushPredsLoop_cap g minPred _ _ wl

private theorem pushPredsLoop_mono (g : CsrPreds) (minPred : Nat) :
    ∀ rem k wl v, wl.contains v = true → (pushPredsLoop g minPred rem k wl).contains v = true
  | 0, _, _, _, h => h
  | rem + 1, k, wl, v, h => by
    unfold pushPredsLoop; apply pushPredsLoop_mono
    split
    · exact contains_pushIfAbsent_mono _ _ v h
    · exact h

theorem contains_pushPreds_mono (wl : SparseWorklist) (g : CsrPreds) (u minPred v : Nat)
    (hv : wl.contains v = true) : (wl.pushPreds g u minPred).contains v = true :=
  pushPredsLoop_mono g minPred _ _ wl v hv

private theorem pushPredsLoop_contains (g : CsrPreds) (minPred : Nat) :
    ∀ rem k wl idx,
      k ≤ idx → idx < k + rem →
      minPred ≤ g.edgeAt idx → g.edgeAt idx < wl.cap →
      (pushPredsLoop g minPred rem k wl).contains (g.edgeAt idx) = true
  | 0, _, _, _, hle, hlt, _, _ => by omega
  | rem + 1, k, wl, idx, hle, hlt, hmin, hltCap => by
    unfold pushPredsLoop
    by_cases heq : idx = k
    · subst heq
      apply pushPredsLoop_mono
      simp only [hmin, ↓reduceIte]
      exact contains_pushIfAbsent_self wl (g.edgeAt idx) hltCap
    · apply pushPredsLoop_contains g minPred rem (k + 1) _ idx (by omega) (by omega) hmin
      split
      · rw [pushIfAbsent_cap]; exact hltCap
      · exact hltCap

theorem contains_pushPreds_of_edge (wl : SparseWorklist) (g : CsrPreds) (p u minPred : Nat)
    (hedge : g.ContainsEdge p u) (hmin : minPred ≤ p) (hp : p < wl.cap) :
    (wl.pushPreds g u minPred).contains p = true := by
  obtain ⟨k, hkLo, hkHi, hkEq⟩ := hedge
  unfold pushPreds
  have h1 := pushPredsLoop_contains g minPred (g.edgeEnd u - g.edgeStart u) (g.edgeStart u) wl k
    hkLo (by omega) (hkEq ▸ hmin) (hkEq ▸ hp)
  rwa [hkEq] at h1

end SparseWorklist

/-! ### 2.3 Well-Founded Briggs–Torczon Incremental LVar Solver & Least-Fixpoint Equivalence -/

/-- Locality of a local transfer requirement `req` with respect to CSR predecessor graph `g`:
    `req s p` depends ONLY on `s.get u` at nodes `u` where `g.ContainsEdge p u` (i.e., `p` is in
    `u`'s predecessor list). -/
def ReqLocal (g : CsrPreds) (req : LVarU16Slab → Nat → UInt16) : Prop :=
  ∀ (s₁ s₂ : LVarU16Slab) (p : Nat),
    p < g.numNodes → s₁.cap = g.numNodes → s₂.cap = g.numNodes →
    (∀ u < g.numNodes, g.ContainsEdge p u → s₁.get u = s₂.get u) →
    (req s₁ p &&& lvarMask11) = (req s₂ p &&& lvarMask11)

/-- Monotonicity of `req` on `LVarU16Slab.Le`. -/
def ReqMono (n : Nat) (req : LVarU16Slab → Nat → UInt16) : Prop :=
  ∀ (s₁ s₂ : LVarU16Slab) (u : Nat),
    u < n → s₁.cap = n → s₂.cap = n →
    LVarU16Slab.Le s₁ s₂ →
    maskSub16 (req s₁ u &&& lvarMask11) (req s₂ u &&& lvarMask11)

/-- Global post-fixpoint predicate for `req` on `s`. -/
def IsPostFixpoint (n : Nat) (req : LVarU16Slab → Nat → UInt16) (s : LVarU16Slab) : Prop :=
  s.cap = n ∧ ∀ u < n, maskSub16 (req s u &&& lvarMask11) (s.get u)

/-- Initial backward sweep (`n - 1` down to `0`) seeding `s` and pushing only back-edge
    predecessors `p ≥ u` whose requirement could be invalidated (`0` worklist pushes on DAGs!). -/
def seedBackLoop (g : CsrPreds) (req : LVarU16Slab → Nat → UInt16) :
    Nat → LVarU16Slab → SparseWorklist → LVarU16Slab × SparseWorklist
  | 0, s, wl => (s, wl)
  | u + 1, s, wl =>
    let (s', ch) := s.join u (req s u)
    let wl' := if ch then wl.pushPreds g u u else wl
    seedBackLoop g req u s' wl'

/-- Well-founded Briggs–Torczon worklist drain loop (`termination_by` lexicographic
    `(11 * n - s.totalPop11) * (n + 1) + wl.sp`, terminating with `wl.sp = 0` by construction!). -/
def drainWorklist (g : CsrPreds) (req : LVarU16Slab → Nat → UInt16)
    (s : LVarU16Slab) (wl : SparseWorklist)
    (hEq : s.cap = g.numNodes) (hWl : wl.cap = g.numNodes) : LVarU16Slab :=
  if hpos : 0 < wl.sp then
    let popped := wl.pop hpos
    let u := popped.1
    let wl1 := popped.2
    let joined := s.join u (req s u)
    let s' := joined.1
    have hEq' : s'.cap = g.numNodes := (LVarU16Slab.join_cap s u _).trans hEq
    have hpopProps := SparseWorklist.pop_props wl hpos
    if hch : joined.2 = true then
      let wl2 := wl1.pushPreds g u 0
      have hWl2 : wl2.cap = g.numNodes := (SparseWorklist.pushPreds_cap wl1 g u 0).trans (hpopProps.2.1.trans hWl)
      have hstrict : s.totalPop11 < s'.totalPop11 := LVarU16Slab.totalPop11_join_strict s u _ hch
      have hlePop : s'.totalPop11 ≤ 11 * g.numNodes := hEq' ▸ LVarU16Slab.totalPop11_le s'
      have hsp2 : wl2.sp ≤ g.numNodes := hWl2 ▸ wl2.sp_le_cap
      have hdec : (11 * g.numNodes - s'.totalPop11) * (g.numNodes + 1) + wl2.sp <
          (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) + wl.sp := by
        have hdiff : 11 * g.numNodes - s'.totalPop11 + 1 ≤ 11 * g.numNodes - s.totalPop11 := by omega
        have hmul : (11 * g.numNodes - s'.totalPop11 + 1) * (g.numNodes + 1) ≤
            (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) :=
          Nat.mul_le_mul_right (g.numNodes + 1) hdiff
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      drainWorklist g req s' wl2 hEq' hWl2
    else
      have hfalse : joined.2 = false := by
        cases hb : joined.2
        · rfl
        · exact absurd hb hch
      have hsEq : s' = s := LVarU16Slab.join_unchanged_eq s u _ hfalse
      have hWl1 : wl1.cap = g.numNodes := hpopProps.2.1.trans hWl
      have hsp1 : wl1.sp < wl.sp := by dsimp only [wl1, popped]; have := hpopProps.2.2.1; omega
      have hdec : (11 * g.numNodes - s'.totalPop11) * (g.numNodes + 1) + wl1.sp <
          (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) + wl.sp := by
        rw [hsEq]; omega
      drainWorklist g req s' wl1 hEq' hWl1
  else s
termination_by (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) + wl.sp

/-- **Incremental Briggs–Torczon `LVarU16Slab` Solver (`solveLVarWorklist`):**
    Runs one linear backward seed pass followed by the well-founded CSR sparse worklist drain. -/
def solveLVarWorklist (g : CsrPreds) (hCap : g.numNodes < 2 ^ 32)
    (req : LVarU16Slab → Nat → UInt16)
    (s0 : LVarU16Slab) (hEq : s0.cap = g.numNodes) : LVarU16Slab :=
  let seeded := seedBackLoop g req g.numNodes s0 (SparseWorklist.empty g.numNodes hCap)
  have hCaps : seeded.1.cap = g.numNodes ∧ seeded.2.cap = g.numNodes := by
    have hloop : ∀ k s wl, s.cap = g.numNodes → wl.cap = g.numNodes →
        (seedBackLoop g req k s wl).1.cap = g.numNodes ∧ (seedBackLoop g req k s wl).2.cap = g.numNodes := by
      intro k
      induction k with
      | zero => intro s wl hs hw; exact ⟨hs, hw⟩
      | succ u ih =>
        intro s wl hs hw
        unfold seedBackLoop; dsimp only
        apply ih
        · rw [LVarU16Slab.join_cap, hs]
        · split
          · rw [SparseWorklist.pushPreds_cap, hw]
          · exact hw
    exact hloop g.numNodes s0 (SparseWorklist.empty g.numNodes hCap) hEq rfl
  drainWorklist g req seeded.1 seeded.2 hCaps.1 hCaps.2

private theorem seedBackLoop_props (g : CsrPreds) (req : LVarU16Slab → Nat → UInt16)
    (s0 : LVarU16Slab) (hloc : ReqLocal g req) :
    ∀ k s wl,
      k ≤ g.numNodes →
      s.cap = g.numNodes →
      wl.cap = g.numNodes →
      LVarU16Slab.Le s0 s →
      LVarU16Slab.RawCleanFrom s0 s →
      (∀ q, k ≤ q → q < g.numNodes → wl.contains q = true ∨ maskSub16 (req s q &&& lvarMask11) (s.get q)) →
      let r := seedBackLoop g req k s wl
      r.1.cap = g.numNodes ∧
      r.2.cap = g.numNodes ∧
      LVarU16Slab.Le s0 r.1 ∧
      LVarU16Slab.RawCleanFrom s0 r.1 ∧
      (∀ q < g.numNodes, r.2.contains q = true ∨ maskSub16 (req r.1 q &&& lvarMask11) (r.1.get q))
  | 0, s, wl, _, hEq, hWl, hLe, hRc, hInv =>
    ⟨hEq, hWl, hLe, hRc, fun q hq => hInv q (Nat.zero_le _) hq⟩
  | u + 1, s, wl, hk, hEq, hWl, hLe, hRc, hInv => by
    unfold seedBackLoop; dsimp only
    let j := s.join u (req s u)
    let wl' := if j.2 then wl.pushPreds g u u else wl
    have hEq' : j.1.cap = g.numNodes := (LVarU16Slab.join_cap s u _).trans hEq
    have hWl' : wl'.cap = g.numNodes := by
      dsimp only [wl']; split
      · exact (SparseWorklist.pushPreds_cap wl g u u).trans hWl
      · exact hWl
    have hLe' : LVarU16Slab.Le s0 j.1 := hLe.trans (LVarU16Slab.le_join s u _)
    have hRc' : LVarU16Slab.RawCleanFrom s0 j.1 := LVarU16Slab.rawCleanFrom_join hRc hLe u _
    have hInv' : ∀ q, u ≤ q → q < g.numNodes →
        wl'.contains q = true ∨ maskSub16 (req j.1 q &&& lvarMask11) (j.1.get q) := by
      intro q hqu hqn
      cases hch : j.2 with
      | false =>
        have hsEq : j.1 = s := LVarU16Slab.join_unchanged_eq s u _ hch
        have hwlEq : wl' = wl := by simp [wl', hch]
        rw [hsEq, hwlEq]
        by_cases heq : q = u
        · subst q
          right
          have hgetSelf : j.1.get u = s.get u ||| (req s u &&& lvarMask11) :=
            LVarU16Slab.get_join_self s u (req s u) (by omega)
          rw [hsEq] at hgetSelf
          exact maskSub16_of_or_eq hgetSelf.symm
        · exact hInv q (by omega) hqn
      | true =>
        have hwlEq : wl' = wl.pushPreds g u u := by simp [wl', hch]
        rw [hwlEq]
        by_cases hedge : g.ContainsEdge q u
        · left
          exact SparseWorklist.contains_pushPreds_of_edge wl g q u u hedge hqu (by omega)
        · have hreqEq : (req j.1 q &&& lvarMask11) = (req s q &&& lvarMask11) := by
            apply hloc j.1 s q hqn hEq' hEq
            intro v _ hvEdge
            have hvu : u ≠ v := fun h => hedge (h ▸ hvEdge)
            exact LVarU16Slab.get_join_ne s u v _ hvu
          rw [hreqEq]
          by_cases heq : q = u
          · subst q
            right
            rw [LVarU16Slab.get_join_self s u (req s u) (by omega)]
            exact maskSub16_or_right _ _
          · rcases hInv q (by omega) hqn with hcon | hsub
            · left; exact SparseWorklist.contains_pushPreds_mono wl g u u q hcon
            · right; rw [LVarU16Slab.get_join_ne s u q _ (Ne.symm heq)]; exact hsub
    exact seedBackLoop_props g req s0 hloc u j.1 wl' (by omega) hEq' hWl' hLe' hRc' hInv'

private theorem seedBackLoop_le_post (g : CsrPreds) (req : LVarU16Slab → Nat → UInt16)
    (hmono : ReqMono g.numNodes req) (sStar : LVarU16Slab)
    (hpost : IsPostFixpoint g.numNodes req sStar) :
    ∀ k s wl,
      k ≤ g.numNodes →
      s.cap = g.numNodes →
      LVarU16Slab.Le s sStar →
      LVarU16Slab.Le (seedBackLoop g req k s wl).1 sStar
  | 0, s, _, _, _, hle => hle
  | u + 1, s, wl, hk, hEq, hle => by
    unfold seedBackLoop; dsimp only
    have hle' : LVarU16Slab.Le (s.join u (req s u)).1 sStar := by
      apply LVarU16Slab.join_le_of_le hle
      intro hu
      have hm := hmono s sStar u (by omega) hEq hpost.1 hle
      exact maskSub16_trans hm (hpost.2 u (by omega))
    exact seedBackLoop_le_post g req hmono sStar hpost u (s.join u (req s u)).1 _
      (by omega) ((LVarU16Slab.join_cap s u _).trans hEq) hle'

private theorem drainWorklist_props (g : CsrPreds) (req : LVarU16Slab → Nat → UInt16)
    (s0 : LVarU16Slab) (hloc : ReqLocal g req) :
    ∀ measure s wl (hEq : s.cap = g.numNodes) (hWl : wl.cap = g.numNodes),
      (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) + wl.sp ≤ measure →
      LVarU16Slab.Le s0 s →
      LVarU16Slab.RawCleanFrom s0 s →
      (∀ q < g.numNodes, wl.contains q = true ∨ maskSub16 (req s q &&& lvarMask11) (s.get q)) →
      let out := drainWorklist g req s wl hEq hWl
      out.cap = g.numNodes ∧
      LVarU16Slab.Le s0 out ∧
      LVarU16Slab.RawCleanFrom s0 out ∧
      IsPostFixpoint g.numNodes req out := by
  intro measure
  induction measure using Nat.strongRecOn with
  | ind m ih =>
    intro s wl hEq hWl hmeas hLe hRc hInv
    rw [drainWorklist]
    dsimp only
    by_cases hpos : 0 < wl.sp
    · simp only [hpos, ↓reduceDIte]
      have hpopProps := SparseWorklist.pop_props wl hpos
      let popped := wl.pop hpos
      let u := popped.1
      let wl1 := popped.2
      have huLt : u < g.numNodes := hWl ▸ hpopProps.1
      have hWl1 : wl1.cap = g.numNodes := hpopProps.2.1.trans hWl
      let joined := s.join u (req s u)
      let s' := joined.1
      have hEq' : s'.cap = g.numNodes := (LVarU16Slab.join_cap s u _).trans hEq
      have hLe' : LVarU16Slab.Le s0 s' := hLe.trans (LVarU16Slab.le_join s u _)
      have hRc' : LVarU16Slab.RawCleanFrom s0 s' := LVarU16Slab.rawCleanFrom_join hRc hLe u _
      by_cases hch : (s.join (wl.pop hpos).1 (req s (wl.pop hpos).1)).2 = true
      · simp only [hch, ↓reduceDIte]
        let wl2 := wl1.pushPreds g u 0
        have hWl2 : wl2.cap = g.numNodes := (SparseWorklist.pushPreds_cap wl1 g u 0).trans hWl1
        have hstrict : s.totalPop11 < s'.totalPop11 := LVarU16Slab.totalPop11_join_strict s u _ hch
        have hlePop : s'.totalPop11 ≤ 11 * g.numNodes := hEq' ▸ LVarU16Slab.totalPop11_le s'
        have hsp2 : wl2.sp ≤ g.numNodes := hWl2 ▸ wl2.sp_le_cap
        have hdec : (11 * g.numNodes - s'.totalPop11) * (g.numNodes + 1) + wl2.sp < m := by
          have hdiff : 11 * g.numNodes - s'.totalPop11 + 1 ≤ 11 * g.numNodes - s.totalPop11 := by omega
          have hmul : (11 * g.numNodes - s'.totalPop11 + 1) * (g.numNodes + 1) ≤
              (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) :=
            Nat.mul_le_mul_right (g.numNodes + 1) hdiff
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hInv' : ∀ q < g.numNodes,
            wl2.contains q = true ∨ maskSub16 (req s' q &&& lvarMask11) (s'.get q) := by
          intro q hq
          by_cases hedge : g.ContainsEdge q u
          · left
            exact SparseWorklist.contains_pushPreds_of_edge wl1 g q u 0 hedge (Nat.zero_le _) (by omega)
          · have hreqEq : (req s' q &&& lvarMask11) = (req s q &&& lvarMask11) := by
              apply hloc s' s q hq hEq' hEq
              intro v _ hvEdge
              have hvu : u ≠ v := fun h => hedge (h ▸ hvEdge)
              exact LVarU16Slab.get_join_ne s u v _ hvu
            rw [hreqEq]
            by_cases heq : q = u
            · subst q
              right
              rw [LVarU16Slab.get_join_self s u (req s u) (by omega)]
              exact maskSub16_or_right _ _
            · rcases hInv q hq with hcon | hsub
              · left
                exact SparseWorklist.contains_pushPreds_mono wl1 g u 0 q (hpopProps.2.2.2 q heq hcon)
              · right; rw [LVarU16Slab.get_join_ne s u q _ (Ne.symm heq)]; exact hsub
        exact ih _ hdec s' wl2 hEq' hWl2 (Nat.le_refl _) hLe' hRc' hInv'
      · simp only [hch, ↓reduceDIte]
        have hfalse : joined.2 = false := by
          cases hb : joined.2
          · rfl
          · exact absurd hb hch
        have hsEq : s' = s := LVarU16Slab.join_unchanged_eq s u _ hfalse
        have hsp1 : wl1.sp < wl.sp := by dsimp only [wl1, popped]; have := hpopProps.2.2.1; omega
        have hdec : (11 * g.numNodes - s'.totalPop11) * (g.numNodes + 1) + wl1.sp < m := by
          rw [hsEq]; omega
        have hInv' : ∀ q < g.numNodes,
            wl1.contains q = true ∨ maskSub16 (req s' q &&& lvarMask11) (s'.get q) := by
          intro q hq
          rw [hsEq]
          by_cases heq : q = u
          · subst q
            right
            have hgetSelf : s'.get u = s.get u ||| (req s u &&& lvarMask11) :=
              LVarU16Slab.get_join_self s u (req s u) (by omega)
            rw [hsEq] at hgetSelf
            exact maskSub16_of_or_eq hgetSelf.symm
          · rcases hInv q hq with hcon | hsub
            · left; exact hpopProps.2.2.2 q heq hcon
            · right; exact hsub
        exact ih _ hdec s' wl1 hEq' hWl1 (Nat.le_refl _) hLe' hRc' hInv'
    · simp only [hpos, ↓reduceDIte]
      have hsp0 : wl.sp = 0 := by omega
      refine ⟨hEq, hLe, hRc, hEq, fun q hq => ?_⟩
      rcases hInv q hq with hcon | hsub
      · exfalso
        unfold SparseWorklist.contains at hcon
        have hp := (Bool.and_eq_true _ _).mp hcon
        obtain ⟨k, hk, _⟩ := wl.hWf.2.2.2 q (decide_eq_true_eq.mp hp.1) hp.2
        omega
      · exact hsub

private theorem drainWorklist_le_post (g : CsrPreds) (req : LVarU16Slab → Nat → UInt16)
    (hmono : ReqMono g.numNodes req) (sStar : LVarU16Slab)
    (hpost : IsPostFixpoint g.numNodes req sStar) :
    ∀ measure s wl (hEq : s.cap = g.numNodes) (hWl : wl.cap = g.numNodes),
      (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) + wl.sp ≤ measure →
      LVarU16Slab.Le s sStar →
      LVarU16Slab.Le (drainWorklist g req s wl hEq hWl) sStar := by
  intro measure
  induction measure using Nat.strongRecOn with
  | ind m ih =>
    intro s wl hEq hWl hmeas hle
    rw [drainWorklist]
    dsimp only
    by_cases hpos : 0 < wl.sp
    · simp only [hpos, ↓reduceDIte]
      have hpopProps := SparseWorklist.pop_props wl hpos
      let popped := wl.pop hpos
      let u := popped.1
      let wl1 := popped.2
      have huLt : u < g.numNodes := hWl ▸ hpopProps.1
      have hWl1 : wl1.cap = g.numNodes := hpopProps.2.1.trans hWl
      let joined := s.join u (req s u)
      let s' := joined.1
      have hEq' : s'.cap = g.numNodes := (LVarU16Slab.join_cap s u _).trans hEq
      have hle' : LVarU16Slab.Le s' sStar := by
        apply LVarU16Slab.join_le_of_le hle
        intro _
        exact maskSub16_trans (hmono s sStar u huLt hEq hpost.1 hle) (hpost.2 u huLt)
      by_cases hch : (s.join (wl.pop hpos).1 (req s (wl.pop hpos).1)).2 = true
      · simp only [hch, ↓reduceDIte]
        let wl2 := wl1.pushPreds g u 0
        have hWl2 : wl2.cap = g.numNodes := (SparseWorklist.pushPreds_cap wl1 g u 0).trans hWl1
        have hstrict : s.totalPop11 < s'.totalPop11 := LVarU16Slab.totalPop11_join_strict s u _ hch
        have hlePop : s'.totalPop11 ≤ 11 * g.numNodes := hEq' ▸ LVarU16Slab.totalPop11_le s'
        have hsp2 : wl2.sp ≤ g.numNodes := hWl2 ▸ wl2.sp_le_cap
        have hdec : (11 * g.numNodes - s'.totalPop11) * (g.numNodes + 1) + wl2.sp < m := by
          have hdiff : 11 * g.numNodes - s'.totalPop11 + 1 ≤ 11 * g.numNodes - s.totalPop11 := by omega
          have hmul : (11 * g.numNodes - s'.totalPop11 + 1) * (g.numNodes + 1) ≤
              (11 * g.numNodes - s.totalPop11) * (g.numNodes + 1) :=
            Nat.mul_le_mul_right (g.numNodes + 1) hdiff
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        exact ih _ hdec s' wl2 hEq' hWl2 (Nat.le_refl _) hle'
      · simp only [hch, ↓reduceDIte]
        have hfalse : joined.2 = false := by
          cases hb : joined.2
          · rfl
          · exact absurd hb hch
        have hsEq : s' = s := LVarU16Slab.join_unchanged_eq s u _ hfalse
        have hsp1 : wl1.sp < wl.sp := by dsimp only [wl1, popped]; have := hpopProps.2.2.1; omega
        have hdec : (11 * g.numNodes - s'.totalPop11) * (g.numNodes + 1) + wl1.sp < m := by
          rw [hsEq]; omega
        exact ih _ hdec s' wl1 hEq' hWl1 (Nat.le_refl _) hle'
    · simp only [hpos, ↓reduceDIte]
      exact hle

/-- **Global Post-Fixpoint Theorem for `solveLVarWorklist`:**
    When the Briggs–Torczon CSR worklist empties, the output `LVarU16Slab` is a global
    post-fixpoint (`≥ s0`, `RawCleanFrom s0`). -/
theorem solveLVarWorklist_postFixpoint (g : CsrPreds) (hCap : g.numNodes < 2 ^ 32)
    (req : LVarU16Slab → Nat → UInt16) (hloc : ReqLocal g req)
    (s0 : LVarU16Slab) (hEq : s0.cap = g.numNodes) :
    let out := solveLVarWorklist g hCap req s0 hEq
    out.cap = g.numNodes ∧
    LVarU16Slab.Le s0 out ∧
    LVarU16Slab.RawCleanFrom s0 out ∧
    IsPostFixpoint g.numNodes req out := by
  unfold solveLVarWorklist; dsimp only
  have hseed := seedBackLoop_props g req s0 hloc g.numNodes s0 (SparseWorklist.empty g.numNodes hCap)
    (Nat.le_refl _) hEq rfl (LVarU16Slab.Le.refl s0) (LVarU16Slab.rawCleanFrom_refl s0)
    (fun _ hge hlt => by omega)
  exact drainWorklist_props g req s0 hloc _ _ _ hseed.1 hseed.2.1 (Nat.le_refl _)
    hseed.2.2.1 hseed.2.2.2.1 hseed.2.2.2.2

/-- **Least-Fixpoint Upper Bound Theorem:**
    For ANY post-fixpoint `sStar ≥ s0` of a monotone `req`, `solveLVarWorklist ≤ sStar`. -/
theorem solveLVarWorklist_le_anyPostFixpoint (g : CsrPreds) (hCap : g.numNodes < 2 ^ 32)
    (req : LVarU16Slab → Nat → UInt16) (hmono : ReqMono g.numNodes req)
    (s0 sStar : LVarU16Slab) (hEq : s0.cap = g.numNodes)
    (hle0 : LVarU16Slab.Le s0 sStar) (hpost : IsPostFixpoint g.numNodes req sStar) :
    LVarU16Slab.Le (solveLVarWorklist g hCap req s0 hEq) sStar := by
  unfold solveLVarWorklist; dsimp only
  have hseedLe := seedBackLoop_le_post g req hmono sStar hpost g.numNodes s0
    (SparseWorklist.empty g.numNodes hCap) (Nat.le_refl _) hEq hle0
  exact drainWorklist_le_post g req hmono sStar hpost _ _ _ _ _ (Nat.le_refl _) hseedLe

/-- **Exact Least-Fixpoint Equivalence & Bit-For-Bit `ByteArray` Equality (`solveLVarWorklist_eq_buf`):**
    Any other monotone solver reaching a post-fixpoint `sOther` above `s0` (with `RawCleanFrom s0`
    and `sOther ≤` every post-fixpoint above `s0`) produces the **bit-for-bit identical `ByteArray`**
    as `solveLVarWorklist`! -/
theorem solveLVarWorklist_eq_buf (g : CsrPreds) (hCap : g.numNodes < 2 ^ 32)
    (req : LVarU16Slab → Nat → UInt16) (hloc : ReqLocal g req) (hmono : ReqMono g.numNodes req)
    (s0 sOther : LVarU16Slab) (hEq : s0.cap = g.numNodes)
    (hle0Other : LVarU16Slab.Le s0 sOther)
    (hrcOther : LVarU16Slab.RawCleanFrom s0 sOther)
    (hpostOther : IsPostFixpoint g.numNodes req sOther)
    (hleastOther : ∀ sStar, LVarU16Slab.Le s0 sStar → IsPostFixpoint g.numNodes req sStar →
      LVarU16Slab.Le sOther sStar) :
    (solveLVarWorklist g hCap req s0 hEq).buf = sOther.buf := by
  obtain ⟨_, hle0Wl, hrcWl, hpostWl⟩ := solveLVarWorklist_postFixpoint g hCap req hloc s0 hEq
  have h1 : LVarU16Slab.Le (solveLVarWorklist g hCap req s0 hEq) sOther :=
    solveLVarWorklist_le_anyPostFixpoint g hCap req hmono s0 sOther hEq hle0Other hpostOther
  have h2 : LVarU16Slab.Le sOther (solveLVarWorklist g hCap req s0 hEq) :=
    hleastOther _ hle0Wl hpostWl
  exact LVarU16Slab.eq_buf_of_get_eq hrcWl hrcOther (fun i _ => LVarU16Slab.Le.antisymm_get h1 h2 i)

/-! ## 3. Generation-Stamped `O(1)`-Clear `GenTable` -/

/-- Generation-stamped `O(1)`-clear flat table storing `cap` `(entryGen : UInt32, payload : UInt32)`
    pairs in a single `8 * cap`-byte `ByteArray` alongside `curGen : UInt32` (`≥ 1`).
    Clearing takes **1 CPU add (`curGen + 1`) and `0` heap allocations** until `curGen` approaches
    `0xFFFFFFFE` (2^32 - 2 clears). All invariant fields are erased `Prop`s (`0` runtime cost). -/
structure GenTable where
  cap       : Nat
  buf       : ByteArray
  curGen    : UInt32
  hsz       : buf.size = 8 * cap
  hgenPos   : 1 ≤ curGen.toNat
  hgenBound : ∀ i < cap, (baReadU32LE buf (8 * i)).toNat ≤ curGen.toNat

instance : Inhabited GenTable where
  default :=
    { cap := 0, buf := ByteArray.empty, curGen := 1, hsz := rfl,
      hgenPos := by decide, hgenBound := fun _ h => by omega }

namespace GenTable

/-- Allocate an empty `GenTable` of capacity `cap` (`curGen = 1`, all stored gens = `0`). -/
@[inline] def empty (cap : Nat) : GenTable where
  cap       := cap
  buf       := zeroByteArray (8 * cap)
  curGen    := 1
  hsz       := zeroByteArray_size (8 * cap)
  hgenPos   := by decide
  hgenBound := fun i _ => by rw [baReadU32LE_zeroByteArray]; decide

/-- `O(1)` generation-checked lookup (`payload` iff `entryGen == curGen`, else `0`). -/
@[inline] def lookup (t : GenTable) (idx : Nat) : UInt32 :=
  if idx < t.cap && baReadU32LE t.buf (8 * idx) == t.curGen then
    baReadU32LE t.buf (8 * idx + 4)
  else
    0

/-- `O(1)` in-place entry write (`RC = 1` via `baWriteU32LE`). Setting `val = 0` clears `entryGen`
    in a single 4-byte store. -/
@[inline] def set (t : GenTable) (idx : Nat) (val : UInt32) : GenTable :=
  if hidx : idx < t.cap then
    if val == 0 then
      { cap       := t.cap
        buf       := baWriteU32LE t.buf (8 * idx) 0
        curGen    := t.curGen
        hsz       := by rw [baWriteU32LE_size, t.hsz]
        hgenPos   := t.hgenPos
        hgenBound := fun i hi => by
          by_cases heq : i = idx
          · subst i
            rw [baReadU32LE_write_self t.buf (8 * idx) 0 (by rw [t.hsz]; omega)]
            exact Nat.zero_le _
          · rw [baReadU32LE_write_disjoint t.buf (8 * idx) (8 * i) 0 (by omega)]
            exact t.hgenBound i hi }
    else
      let b1 := baWriteU32LE t.buf (8 * idx) t.curGen
      let b2 := baWriteU32LE b1 (8 * idx + 4) val
      { cap       := t.cap
        buf       := b2
        curGen    := t.curGen
        hsz       := by rw [baWriteU32LE_size, baWriteU32LE_size, t.hsz]
        hgenPos   := t.hgenPos
        hgenBound := fun i hi => by
          dsimp only [b2, b1]
          rw [baReadU32LE_write_disjoint _ (8 * idx + 4) (8 * i) val (by omega)]
          by_cases heq : i = idx
          · subst i
            rw [baReadU32LE_write_self t.buf (8 * idx) t.curGen (by rw [t.hsz]; omega)]
            exact Nat.le_refl _
          · rw [baReadU32LE_write_disjoint t.buf (8 * idx) (8 * i) t.curGen (by omega)]
            exact t.hgenBound i hi }
  else t

/-- **`O(1)` Clear (`1` CPU add, `0` heap allocations!):**
    Increments `curGen` in place while reusing `t.buf` (`RC = 1`); only reallocates `zeroByteArray`
    on wraparound (`curGen ≥ 0xFFFFFFFE`). -/
@[inline] def clear (t : GenTable) : GenTable :=
  if hlt : t.curGen < 0xFFFFFFFE then
    have haddNat : (t.curGen + 1).toNat = t.curGen.toNat + 1 := by
      have hltNat : t.curGen.toNat < (0xFFFFFFFE : UInt32).toNat := hlt
      have hmax : (0xFFFFFFFE : UInt32).toNat = 2 ^ 32 - 2 := by decide
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    { cap       := t.cap
      buf       := t.buf
      curGen    := t.curGen + 1
      hsz       := t.hsz
      hgenPos   := by have := t.hgenPos; omega
      hgenBound := fun i hi => by have := t.hgenBound i hi; omega }
  else
    empty t.cap

@[simp] theorem clear_cap (t : GenTable) : (t.clear).cap = t.cap := by
  unfold clear; split <;> rfl

@[simp] theorem set_cap (t : GenTable) (idx : Nat) (val : UInt32) : (t.set idx val).cap = t.cap := by
  unfold set; split
  · split <;> rfl
  · rfl

theorem lookup_empty (cap idx : Nat) : (empty cap).lookup idx = 0 := by
  unfold lookup empty; dsimp only
  rw [baReadU32LE_zeroByteArray]
  have hne : ((0 : UInt32) == (1 : UInt32)) = false := by decide
  simp [hne]

/-- **Universal `O(1)` Clear Soundness:** every slot looks up `0` immediately after `t.clear`. -/
theorem lookup_clear (t : GenTable) (idx : Nat) : (t.clear).lookup idx = 0 := by
  unfold clear
  split
  · rename_i hlt
    have haddNat : (t.curGen + 1).toNat = t.curGen.toNat + 1 := by
      have hltNat : t.curGen.toNat < (0xFFFFFFFE : UInt32).toNat := hlt
      have hmax : (0xFFFFFFFE : UInt32).toNat = 2 ^ 32 - 2 := by decide
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    unfold lookup; dsimp only
    by_cases hidx : idx < t.cap
    · have hne : baReadU32LE t.buf (8 * idx) ≠ t.curGen + 1 := by
        intro heq
        have hN := congrArg UInt32.toNat heq
        have hb := t.hgenBound idx hidx
        omega
      have hbf : (baReadU32LE t.buf (8 * idx) == t.curGen + 1) = false := beq_false_of_ne hne
      simp [hidx, hbf]
    · simp [hidx]
  · exact lookup_empty t.cap idx

theorem lookup_set_self (t : GenTable) (idx : Nat) (val : UInt32) (hidx : idx < t.cap) :
    (t.set idx val).lookup idx = val := by
  unfold set; simp only [hidx, ↓reduceDIte]
  by_cases hv0 : (val == 0) = true
  · have hvEq : val = 0 := beq_iff_eq.mp hv0
    subst hvEq
    simp only [hv0, ↓reduceIte]
    unfold lookup; dsimp only
    rw [baReadU32LE_write_self t.buf (8 * idx) 0 (by rw [t.hsz]; omega)]
    have hne : (0 : UInt32) ≠ t.curGen := by
      intro heq; have hN := congrArg UInt32.toNat heq; have := t.hgenPos; change 0 = t.curGen.toNat at hN; omega
    simp [hidx, beq_false_of_ne hne]
  · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
    unfold lookup; dsimp only
    rw [baReadU32LE_write_disjoint _ (8 * idx + 4) (8 * idx) val (by omega),
        baReadU32LE_write_self t.buf (8 * idx) t.curGen (by rw [t.hsz]; omega)]
    simp only [hidx, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    exact baReadU32LE_write_self _ (8 * idx + 4) val (by rw [baWriteU32LE_size, t.hsz]; omega)

theorem lookup_set_ne (t : GenTable) (idx1 idx2 : Nat) (val : UInt32) (hne : idx1 ≠ idx2) :
    (t.set idx1 val).lookup idx2 = t.lookup idx2 := by
  unfold set
  split
  · rename_i hi1
    split
    · unfold lookup; dsimp only
      rw [baReadU32LE_write_disjoint t.buf (8 * idx1) (8 * idx2) 0 (by omega),
          baReadU32LE_write_disjoint t.buf (8 * idx1) (8 * idx2 + 4) 0 (by omega)]
    · unfold lookup; dsimp only
      rw [baReadU32LE_write_disjoint _ (8 * idx1 + 4) (8 * idx2) val (by omega),
          baReadU32LE_write_disjoint t.buf (8 * idx1) (8 * idx2) t.curGen (by omega),
          baReadU32LE_write_disjoint _ (8 * idx1 + 4) (8 * idx2 + 4) val (by omega),
          baReadU32LE_write_disjoint t.buf (8 * idx1) (8 * idx2 + 4) t.curGen (by omega)]
  · rfl

end GenTable

/-! ## 4. Unboxed 11-Slot Weighted Potential Arena (`PotentialArena11`) -/

private theorem sext32To64_zero : sext32To64 0 = 0 := by
  decide

private theorem int32_toInt_ofInt_inRange (z : Int) (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (Int32.ofInt z).toInt = z := by
  rw [Int32.toInt_ofInt]
  have hsz : (Int32.size : Int) = 4294967296 := rfl
  exact Int.bmod_eq_of_le (by rw [hsz]; omega) (by rw [hsz]; omega)

private theorem sext32To64_add_of_inRange (a b : Int32)
    (hlo : -2147483648 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ 2147483647) :
    sext32To64 (Int32.ofInt (a.toInt + b.toInt)) = sext32To64 a + sext32To64 b := by
  unfold sext32To64
  rw [int32_toInt_ofInt_inRange (a.toInt + b.toInt) hlo hhi]
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_add]
  change (Int64.ofInt (a.toInt + b.toInt)).toBitVec = (Int64.ofInt a.toInt).toBitVec + (Int64.ofInt b.toInt).toBitVec
  simp only [Int64.toBitVec_ofInt, BitVec.ofInt_add]

/-- Generation-stamped 11-register weighted potential arena (`176 = 11 × 16` bytes: each slot `r`
    stores `[entryGen : u32, rootTag : u32 (root+1), deltaBits : u32, _pad : u32]`).
    Supports `O(1)` clear on unknown barriers (`curGen + 1`, `0` allocs), `O(1)` path-compressed
    `derive r = src + sext(d)` & `canonicalize r`, and 2-predecessor diamond `meet`. -/
structure PotentialArena11 where
  buf       : ByteArray
  curGen    : UInt32
  hsz       : buf.size = 176
  hgenPos   : 1 ≤ curGen.toNat
  hgenBound : ∀ r < 11, (baReadU32LE buf (16 * r)).toNat ≤ curGen.toNat

instance : Inhabited PotentialArena11 where
  default :=
    { buf := zeroByteArray 176, curGen := 1, hsz := zeroByteArray_size 176,
      hgenPos := by decide,
      hgenBound := fun r _ => by rw [baReadU32LE_zeroByteArray]; decide }

namespace PotentialArena11

/-- Allocate an empty `PotentialArena11` (`176` zero bytes, `curGen = 1`). -/
@[inline] def empty : PotentialArena11 where
  buf       := zeroByteArray 176
  curGen    := 1
  hsz       := zeroByteArray_size 176
  hgenPos   := by decide
  hgenBound := fun r _ => by rw [baReadU32LE_zeroByteArray]; decide

/-- `O(1)` clear on barrier/call (`1` CPU add `curGen + 1`, `0` heap allocations!). -/
@[inline] def clear (a : PotentialArena11) : PotentialArena11 :=
  if hlt : a.curGen < 0xFFFFFFFE then
    have haddNat : (a.curGen + 1).toNat = a.curGen.toNat + 1 := by
      have hltNat : a.curGen.toNat < (0xFFFFFFFE : UInt32).toNat := hlt
      have hmax : (0xFFFFFFFE : UInt32).toNat = 2 ^ 32 - 2 := by decide
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    { buf       := a.buf
      curGen    := a.curGen + 1
      hsz       := a.hsz
      hgenPos   := by have := a.hgenPos; omega
      hgenBound := fun r hr => by have := a.hgenBound r hr; omega }
  else
    empty

/-- Specification-level lookup of `(root, signedDelta)` for register `r`. -/
@[inline] def get? (a : PotentialArena11) (r : Reg) : Option (Reg × Int32) :=
  let rn := r.toNat
  if rn < 11 && baReadU32LE a.buf (16 * rn) == a.curGen then
    let tag := baReadU32LE a.buf (16 * rn + 4)
    if 1 ≤ tag && tag ≤ 11 then
      let delta := Int32.ofUInt32 (baReadU32LE a.buf (16 * rn + 8))
      some ((tag - 1).toUInt8, delta)
    else none
  else none

/-- `O(1)` unboxed canonicalizer returning `(root, signedDelta)` (`(r, 0)` if unconstrained). -/
@[inline] def canonicalize (a : PotentialArena11) (r : Reg) : Reg × Int32 :=
  let rn := r.toNat
  if rn < 11 && baReadU32LE a.buf (16 * rn) == a.curGen then
    let tag := baReadU32LE a.buf (16 * rn + 4)
    if 1 ≤ tag && tag ≤ 11 then
      ((tag - 1).toUInt8, Int32.ofUInt32 (baReadU32LE a.buf (16 * rn + 8)))
    else (r, 0)
  else (r, 0)

/-- Invalidate a single slot `rn < 11` by zeroing its `entryGen`. -/
@[inline] def clearSlot (a : PotentialArena11) (rn : Nat) : PotentialArena11 :=
  if hr : rn < 11 then
    { buf       := baWriteU32LE a.buf (16 * rn) 0
      curGen    := a.curGen
      hsz       := by rw [baWriteU32LE_size, a.hsz]
      hgenPos   := a.hgenPos
      hgenBound := fun r hlt => by
        by_cases heq : r = rn
        · subst r; rw [baReadU32LE_write_self a.buf (16 * rn) 0 (by rw [a.hsz]; omega)]; exact Nat.zero_le _
        · rw [baReadU32LE_write_disjoint a.buf (16 * rn) (16 * r) 0 (by omega)]; exact a.hgenBound r hlt }
  else a

/-- Store `(root, delta)` into slot `r` (when `r.toNat < 11 ∧ root.toNat < 11`). -/
@[inline] def setEntry (a : PotentialArena11) (r root : Reg) (delta : Int32) : PotentialArena11 :=
  let rn := r.toNat
  if hr : rn < 11 ∧ root.toNat < 11 then
    let b1 := baWriteU32LE a.buf (16 * rn) a.curGen
    let b2 := baWriteU32LE b1 (16 * rn + 4) (root.toUInt32 + 1)
    let b3 := baWriteU32LE b2 (16 * rn + 8) delta.toUInt32
    { buf       := b3
      curGen    := a.curGen
      hsz       := by rw [baWriteU32LE_size, baWriteU32LE_size, baWriteU32LE_size, a.hsz]
      hgenPos   := a.hgenPos
      hgenBound := fun q hq => by
        dsimp only [b3, b2, b1]
        rw [baReadU32LE_write_disjoint _ (16 * rn + 8) (16 * q) _ (by omega),
            baReadU32LE_write_disjoint _ (16 * rn + 4) (16 * q) _ (by omega)]
        by_cases heq : q = rn
        · subst heq
          rw [baReadU32LE_write_self a.buf (16 * rn) a.curGen (by rw [a.hsz]; omega)]
          exact Nat.le_refl _
        · rw [baReadU32LE_write_disjoint a.buf (16 * rn) (16 * q) a.curGen (by omega)]
          exact a.hgenBound q hq }
  else a

/-- Invalidate `dst` and every active slot whose `root == dst` (`11`-step unrolled/flat loop). -/
def killLoop (dst : Reg) : Nat → PotentialArena11 → PotentialArena11
  | 0, a => a
  | k + 1, a =>
    let a1 :=
      if k == dst.toNat then a.clearSlot k
      else if baReadU32LE a.buf (16 * k) == a.curGen then
        let tag := baReadU32LE a.buf (16 * k + 4)
        if 1 ≤ tag && tag ≤ 11 && (tag - 1).toUInt8 == dst then a.clearSlot k else a
      else a
    killLoop dst k a1

@[inline] def kill (a : PotentialArena11) (dst : Reg) : PotentialArena11 :=
  killLoop dst 11 a

/-- `O(1)` path-compressed derivation for `dst := src + sext32To64 d`:
    canonicalizes `src` to `(root, baseDelta)`, kills entries invalidated by overwriting `dst`,
    and records `dst = root + (baseDelta + d)` when `root ≠ dst` and `baseDelta + d` fits in `Int32`. -/
@[inline] def derive (a : PotentialArena11) (dst src : Reg) (d : Int32) : PotentialArena11 :=
  let (root, baseDelta) := a.canonicalize src
  let a1 := a.kill dst
  let sumInt : Int := baseDelta.toInt + d.toInt
  if dst.toNat < 11 && root.toNat < 11 && root != dst &&
      -2147483648 ≤ sumInt && sumInt ≤ 2147483647 then
    a1.setEntry dst root (Int32.ofInt sumInt)
  else
    a1

/-- 2-predecessor diamond intersection (`meet`): retains entries present identically in both arenas. -/
def meetLoop (a1 a2 : PotentialArena11) : Nat → PotentialArena11 → PotentialArena11
  | 0, acc => acc
  | k + 1, acc =>
    let r : Reg := k.toUInt8
    let acc' :=
      match a1.get? r, a2.get? r with
      | some (rt1, d1), some (rt2, d2) =>
        if rt1 == rt2 && d1 == d2 then acc.setEntry r rt1 d1 else acc
      | _, _ => acc
    meetLoop a1 a2 k acc'

@[inline] def meet (a1 a2 : PotentialArena11) : PotentialArena11 :=
  meetLoop a1 a2 11 empty

/-- **Semantic Soundness Invariant (`PotentialArena11.Holds`):**
    Every active entry `r ↦ (root, delta)` witnesses `vm[r] = vm[root] + sext32To64 delta`. -/
def Holds (a : PotentialArena11) (vm : VmState) : Prop :=
  ∀ (r : Reg), r.toNat < 11 →
    ∀ (root : Reg) (delta : Int32), a.get? r = some (root, delta) →
      root.toNat < 11 ∧ vm.getReg r = vm.getReg root + sext32To64 delta

theorem get?_empty (r : Reg) : empty.get? r = none := by
  unfold get? empty; dsimp only
  rw [baReadU32LE_zeroByteArray]
  have hne : ((0 : UInt32) == (1 : UInt32)) = false := by decide
  simp [hne]

theorem holds_empty (vm : VmState) : empty.Holds vm := by
  intro r _ root delta h; rw [get?_empty] at h; cases h

theorem get?_clear (a : PotentialArena11) (r : Reg) : (a.clear).get? r = none := by
  unfold clear
  split
  · rename_i hlt
    have haddNat : (a.curGen + 1).toNat = a.curGen.toNat + 1 := by
      have hltNat : a.curGen.toNat < (0xFFFFFFFE : UInt32).toNat := hlt
      have hmax : (0xFFFFFFFE : UInt32).toNat = 2 ^ 32 - 2 := by decide
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [UInt32.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    unfold get?; dsimp only
    by_cases hr : r.toNat < 11
    · have hne : baReadU32LE a.buf (16 * r.toNat) ≠ a.curGen + 1 := by
        intro heq; have hN := congrArg UInt32.toNat heq; have := a.hgenBound r.toNat hr; omega
      simp [hr, beq_false_of_ne hne]
    · simp [hr]
  · exact get?_empty r

theorem holds_clear (a : PotentialArena11) (vm : VmState) : (a.clear).Holds vm := by
  intro r _ root delta h; rw [get?_clear] at h; cases h

private theorem get?_clearSlot_self (a : PotentialArena11) (r : Reg) (hr : r.toNat < 11) :
    (a.clearSlot r.toNat).get? r = none := by
  unfold clearSlot; simp only [hr, ↓reduceDIte]
  unfold get?; dsimp only
  rw [baReadU32LE_write_self a.buf (16 * r.toNat) 0 (by rw [a.hsz]; omega)]
  have hne : (0 : UInt32) ≠ a.curGen := by
    intro heq; have hN := congrArg UInt32.toNat heq; have := a.hgenPos; change 0 = a.curGen.toNat at hN; omega
  simp [hr, beq_false_of_ne hne]

private theorem get?_clearSlot_ne (a : PotentialArena11) (k : Nat) (r : Reg) (hne : k ≠ r.toNat) :
    (a.clearSlot k).get? r = a.get? r := by
  unfold clearSlot
  split
  · unfold get?; dsimp only
    rw [baReadU32LE_write_disjoint a.buf (16 * k) (16 * r.toNat) 0 (by omega),
        baReadU32LE_write_disjoint a.buf (16 * k) (16 * r.toNat + 4) 0 (by omega),
        baReadU32LE_write_disjoint a.buf (16 * k) (16 * r.toNat + 8) 0 (by omega)]
  · rfl

private theorem get?_setEntry_self (a : PotentialArena11) (r root : Reg) (delta : Int32)
    (hr : r.toNat < 11) (hroot : root.toNat < 11) :
    (a.setEntry r root delta).get? r = some (root, delta) := by
  unfold setEntry; dsimp only; simp only [hr, hroot, and_self, ↓reduceDIte]
  unfold get?; dsimp only
  have hgen : baReadU32LE
      (baWriteU32LE (baWriteU32LE (baWriteU32LE a.buf (16 * r.toNat) a.curGen)
        (16 * r.toNat + 4) (root.toUInt32 + 1)) (16 * r.toNat + 8) delta.toUInt32) (16 * r.toNat) = a.curGen := by
    rw [baReadU32LE_write_disjoint _ (16 * r.toNat + 8) (16 * r.toNat) _ (by omega),
        baReadU32LE_write_disjoint _ (16 * r.toNat + 4) (16 * r.toNat) _ (by omega),
        baReadU32LE_write_self a.buf (16 * r.toNat) a.curGen (by rw [a.hsz]; omega)]
  have htag : baReadU32LE
      (baWriteU32LE (baWriteU32LE (baWriteU32LE a.buf (16 * r.toNat) a.curGen)
        (16 * r.toNat + 4) (root.toUInt32 + 1)) (16 * r.toNat + 8) delta.toUInt32) (16 * r.toNat + 4) =
      root.toUInt32 + 1 := by
    rw [baReadU32LE_write_disjoint _ (16 * r.toNat + 8) (16 * r.toNat + 4) _ (by omega),
        baReadU32LE_write_self _ (16 * r.toNat + 4) _ (by rw [baWriteU32LE_size, a.hsz]; omega)]
  have hdel : baReadU32LE
      (baWriteU32LE (baWriteU32LE (baWriteU32LE a.buf (16 * r.toNat) a.curGen)
        (16 * r.toNat + 4) (root.toUInt32 + 1)) (16 * r.toNat + 8) delta.toUInt32) (16 * r.toNat + 8) =
      delta.toUInt32 :=
    baReadU32LE_write_self _ (16 * r.toNat + 8) _ (by rw [baWriteU32LE_size, baWriteU32LE_size, a.hsz]; omega)
  rw [hgen, htag, hdel]
  have haddN : (root.toUInt32 + 1).toNat = root.toNat + 1 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32]; change (root.toNat + 1) % 2 ^ 32 = root.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (1 : UInt32) ≤ root.toUInt32 + 1 := by change 1 ≤ (root.toUInt32 + 1).toNat; omega
  have h11 : root.toUInt32 + 1 ≤ (11 : UInt32) := by change (root.toUInt32 + 1).toNat ≤ 11; omega
  have hrtEq : (root.toUInt32 + 1 - 1).toUInt8 = root := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (root.toUInt32 + 1 - 1).toUInt8.toNat = root.toNat
    rw [UInt32.toNat_toUInt8, UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat]; omega
  have hdEq : Int32.ofUInt32 delta.toUInt32 = delta := rfl
  simp [hr, h1, h11, hrtEq, hdEq]

private theorem get?_setEntry_ne (a : PotentialArena11) (r1 r2 root : Reg) (delta : Int32)
    (hne : r1 ≠ r2) :
    (a.setEntry r1 root delta).get? r2 = a.get? r2 := by
  have hneN : r1.toNat ≠ r2.toNat := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  unfold setEntry; dsimp only
  split
  · unfold get?; dsimp only
    rw [baReadU32LE_write_disjoint _ (16 * r1.toNat + 8) (16 * r2.toNat) _ (by omega),
        baReadU32LE_write_disjoint _ (16 * r1.toNat + 4) (16 * r2.toNat) _ (by omega),
        baReadU32LE_write_disjoint a.buf (16 * r1.toNat) (16 * r2.toNat) _ (by omega),
        baReadU32LE_write_disjoint _ (16 * r1.toNat + 8) (16 * r2.toNat + 4) _ (by omega),
        baReadU32LE_write_disjoint _ (16 * r1.toNat + 4) (16 * r2.toNat + 4) _ (by omega),
        baReadU32LE_write_disjoint a.buf (16 * r1.toNat) (16 * r2.toNat + 4) _ (by omega),
        baReadU32LE_write_disjoint _ (16 * r1.toNat + 8) (16 * r2.toNat + 8) _ (by omega),
        baReadU32LE_write_disjoint _ (16 * r1.toNat + 4) (16 * r2.toNat + 8) _ (by omega),
        baReadU32LE_write_disjoint a.buf (16 * r1.toNat) (16 * r2.toNat + 8) _ (by omega)]
  · rfl

theorem holds_canonicalize {a : PotentialArena11} {vm : VmState} (hh : a.Holds vm)
    (r : Reg) (hr : r.toNat < 11) :
    let (root, d) := a.canonicalize r
    root.toNat < 11 ∧ vm.getReg r = vm.getReg root + sext32To64 d := by
  have hlink : ∀ rt d, a.get? r = some (rt, d) → a.canonicalize r = (rt, d) := by
    intro rt d hg
    unfold get? at hg; unfold canonicalize; dsimp only at hg ⊢
    split at hg
    · rename_i h1; simp only [h1, ↓reduceIte]
      split at hg
      · rename_i h2; simp only [h2, ↓reduceIte]; injection hg
      · cases hg
    · cases hg
  cases hg : a.get? r with
  | some p =>
    rw [hlink p.1 p.2 hg]
    exact hh r hr p.1 p.2 hg
  | none =>
    have hcan : a.canonicalize r = (r, 0) := by
      unfold get? at hg; unfold canonicalize; dsimp only at hg ⊢
      split at hg
      · rename_i h1; simp only [h1, ↓reduceIte]
        split at hg
        · cases hg
        · rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      · rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte]
    dsimp only
    rw [hcan]; dsimp only
    rw [sext32To64_zero]
    exact ⟨hr, by simp⟩

private theorem killLoop_get? (dst : Reg) :
    ∀ k (a : PotentialArena11) (r : Reg), r.toNat < 11 →
      (killLoop dst k a).get? r =
        if r.toNat < k then
          match a.get? r with
          | some (root, delta) => if r == dst || root == dst then none else some (root, delta)
          | none => none
        else a.get? r
  | 0, _, _, _ => by simp [killLoop]
  | k + 1, a, r, hr => by
    unfold killLoop; dsimp only
    let a1 :=
      if k == dst.toNat then a.clearSlot k
      else if baReadU32LE a.buf (16 * k) == a.curGen then
        let tag := baReadU32LE a.buf (16 * k + 4)
        if 1 ≤ tag && tag ≤ 11 && (tag - 1).toUInt8 == dst then a.clearSlot k else a
      else a
    rw [killLoop_get? dst k a1 r hr]
    by_cases hlt : r.toNat < k
    · have hne : k ≠ r.toNat := by omega
      have ha1 : a1.get? r = a.get? r := by
        dsimp only [a1]
        split
        · exact get?_clearSlot_ne a k r hne
        · split
          · split
            · exact get?_clearSlot_ne a k r hne
            · rfl
          · rfl
      simp only [hlt, show r.toNat < k + 1 by omega, ↓reduceIte, ha1]
    · by_cases heq : r.toNat = k
      · simp only [hlt, ↓reduceIte, show r.toNat < k + 1 by omega]
        subst heq
        by_cases hrd : r = dst
        · subst hrd
          have ha1 : a1 = a.clearSlot r.toNat := by simp [a1]
          rw [ha1, get?_clearSlot_self a r hr]
          cases a.get? r <;> simp
        · have hrdN : (r.toNat == dst.toNat) = false :=
            beq_false_of_ne (fun h => hrd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
          have hrdB : (r == dst) = false := beq_false_of_ne hrd
          dsimp only [a1]
          simp only [hrdN, Bool.false_eq_true, ↓reduceIte, hrdB, Bool.false_or]
          by_cases hgen : (baReadU32LE a.buf (16 * r.toNat) == a.curGen) = true
          · simp only [hgen, ↓reduceIte]
            split
            · rename_i hcond
              have hc1 := (Bool.and_eq_true _ _).mp hcond
              have htag : (1 ≤ baReadU32LE a.buf (16 * r.toNat + 4) &&
                  baReadU32LE a.buf (16 * r.toNat + 4) ≤ 11) = true := hc1.1
              have hrt : ((baReadU32LE a.buf (16 * r.toNat + 4) - 1).toUInt8 == dst) = true := hc1.2
              rw [get?_clearSlot_self a r hr]
              have hga : a.get? r = some ((baReadU32LE a.buf (16 * r.toNat + 4) - 1).toUInt8,
                  Int32.ofUInt32 (baReadU32LE a.buf (16 * r.toNat + 8))) := by
                unfold get?; dsimp only; simp [hr, hgen, htag]
              rw [hga]; simp only [hrt, ↓reduceIte]
            · rename_i hnc
              by_cases htag : (1 ≤ baReadU32LE a.buf (16 * r.toNat + 4) &&
                  baReadU32LE a.buf (16 * r.toNat + 4) ≤ 11) = true
              · have hrtF : ((baReadU32LE a.buf (16 * r.toNat + 4) - 1).toUInt8 == dst) = false := by
                  cases hb : ((baReadU32LE a.buf (16 * r.toNat + 4) - 1).toUInt8 == dst)
                  · rfl
                  · exfalso; apply hnc; rw [htag, hb]; rfl
                have hga : a.get? r = some ((baReadU32LE a.buf (16 * r.toNat + 4) - 1).toUInt8,
                    Int32.ofUInt32 (baReadU32LE a.buf (16 * r.toNat + 8))) := by
                  unfold get?; dsimp only; simp [hr, hgen, htag]
                rw [hga]; simp only [hrtF, Bool.false_eq_true, ↓reduceIte]
              · have hga : a.get? r = none := by unfold get?; dsimp only; simp [hr, hgen, htag]
                rw [hga]
          · simp only [hgen, Bool.false_eq_true, ↓reduceIte]
            have hga : a.get? r = none := by unfold get?; dsimp only; simp [hr, hgen]
            rw [hga]
      · have hne : k ≠ r.toNat := by omega
        have ha1 : a1.get? r = a.get? r := by
          dsimp only [a1]
          split
          · exact get?_clearSlot_ne a k r hne
          · split
            · split
              · exact get?_clearSlot_ne a k r hne
              · rfl
            · rfl
        simp only [hlt, show ¬ (r.toNat < k + 1) by omega, ↓reduceIte, ha1]

theorem holds_kill {a : PotentialArena11} {vm : VmState}
    (_hwf : RegsWf vm) (hh : a.Holds vm) (dst : Reg) (v : UInt64) :
    (a.kill dst).Holds (vm.setReg dst v) := by
  intro r hr root delta hg
  unfold kill at hg
  rw [killLoop_get? dst 11 a r hr] at hg
  simp only [hr, ↓reduceIte] at hg
  cases hcur : a.get? r with
  | none => rw [hcur] at hg; cases hg
  | some p =>
    rw [hcur] at hg
    by_cases hbad : (r == dst || p.1 == dst) = true
    · simp [hbad] at hg
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have hrne : r ≠ dst := fun h => hbad (by simp [h])
      have hrtne : p.1 ≠ dst := fun h => hbad (by simp [h])
      obtain ⟨hrtLt, hval⟩ := hh r hr p.1 p.2 hcur
      rw [vmState_getReg_setReg_ne vm dst r v hrne,
          vmState_getReg_setReg_ne vm dst p.1 v hrtne]
      exact ⟨hrtLt, hval⟩

/-- **Soundness of `O(1)` Path-Compressed Derivation (`holds_derive`):**
    If `a.Holds vm`, then after `dst := src + sext32To64 d`, `(a.derive dst src d).Holds vm'`. -/
theorem holds_derive {a : PotentialArena11} {vm : VmState}
    (hwf : RegsWf vm) (hh : a.Holds vm) (dst src : Reg) (d : Int32)
    (hsrc : src.toNat < 11) :
    (a.derive dst src d).Holds (vm.setReg dst (vm.getReg src + sext32To64 d)) := by
  unfold derive
  dsimp only
  have hcan := holds_canonicalize hh src hsrc
  dsimp only at hcan
  have hkill := holds_kill hwf hh dst (vm.getReg src + sext32To64 d)
  split
  · rename_i hcond
    have h1 := (Bool.and_eq_true _ _).mp hcond
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have h3 := (Bool.and_eq_true _ _).mp h2.1
    have h4 := (Bool.and_eq_true _ _).mp h3.1
    have hdstLt : dst.toNat < 11 := decide_eq_true_eq.mp h4.1
    have hrtLt : (a.canonicalize src).1.toNat < 11 := decide_eq_true_eq.mp h4.2
    have hrtNe : (a.canonicalize src).1 ≠ dst := bne_iff_ne.mp h3.2
    have hlo : -2147483648 ≤ (a.canonicalize src).2.toInt + d.toInt := decide_eq_true_eq.mp h2.2
    have hhi : (a.canonicalize src).2.toInt + d.toInt ≤ 2147483647 := decide_eq_true_eq.mp h1.2
    intro r hr root delta hg
    by_cases hrd : r = dst
    · subst r
      rw [get?_setEntry_self _ dst _ _ hdstLt hrtLt] at hg
      injection hg with hp; injection hp with hrtEq hdEq
      subst hrtEq; subst hdEq
      refine ⟨hrtLt, ?_⟩
      rw [vmState_getReg_setReg_self vm dst _ (by unfold RegsWf at hwf; omega),
          vmState_getReg_setReg_ne vm dst _ _ hrtNe,
          hcan.2, sext32To64_add_of_inRange _ d hlo hhi, UInt64.add_assoc]
    · rw [get?_setEntry_ne _ dst r _ _ (Ne.symm hrd)] at hg
      exact hkill r hr root delta hg
  · exact hkill

private theorem meetLoop_get? (a1 a2 : PotentialArena11) :
    ∀ k (hk : k ≤ 11) acc (r : Reg), r.toNat < 11 →
      (meetLoop a1 a2 k acc).get? r =
        if r.toNat < k then
          match a1.get? r, a2.get? r with
          | some (rt1, d1), some (rt2, d2) =>
            if rt1 == rt2 && d1 == d2 then
              if rt1.toNat < 11 then some (rt1, d1) else acc.get? r
            else acc.get? r
          | _, _ => acc.get? r
        else acc.get? r
  | 0, _, _, _, _ => by simp [meetLoop]
  | k + 1, hk, acc, r, hr => by
    unfold meetLoop; dsimp only
    let kr : Reg := k.toUInt8
    let acc' :=
      match a1.get? kr, a2.get? kr with
      | some (rt1, d1), some (rt2, d2) =>
        if rt1 == rt2 && d1 == d2 then acc.setEntry kr rt1 d1 else acc
      | _, _ => acc
    rw [meetLoop_get? a1 a2 k (by omega) acc' r hr]
    by_cases hlt : r.toNat < k
    · have hne : kr ≠ r := by
        intro heq
        have hN := congrArg UInt8.toNat heq
        have hk256 : k < 256 := by omega
        have hkrN : kr.toNat = k := by
          simp [kr, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk256]
        omega
      have haccEq : acc'.get? r = acc.get? r := by
        dsimp only [acc']
        cases a1.get? kr with
        | none => rfl
        | some p1 =>
          cases a2.get? kr with
          | none => rfl
          | some p2 =>
            dsimp only
            split
            · exact get?_setEntry_ne acc kr r p1.1 p1.2 hne
            · rfl
      simp only [hlt, show r.toNat < k + 1 by omega, ↓reduceIte, haccEq]
    · by_cases heq : r.toNat = k
      · simp only [hlt, ↓reduceIte, show r.toNat < k + 1 by omega]
        have hkrEq : kr = r := by
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          have hk256 : k < 256 := by omega
          change k.toUInt8.toNat = r.toNat
          simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk256, heq]
        dsimp only [acc']
        rw [hkrEq]
        cases h1 : a1.get? r with
        | none => rfl
        | some p1 =>
          cases h2 : a2.get? r with
          | none => rfl
          | some p2 =>
            by_cases hm : (p1.1 == p2.1 && p1.2 == p2.2) = true
            · simp only [hm, ↓reduceIte]
              by_cases hrt : p1.1.toNat < 11
              · simp only [hrt, ↓reduceIte]; exact get?_setEntry_self acc r p1.1 p1.2 hr hrt
              · simp only [hrt, ↓reduceIte]
                unfold setEntry; simp [hrt]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      · have hne : kr ≠ r := by
          intro hEq
          have hN := congrArg UInt8.toNat hEq
          have hk256 : k < 256 := by omega
          have hkrN : kr.toNat = k := by
            simp [kr, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk256]
          omega
        have haccEq : acc'.get? r = acc.get? r := by
          dsimp only [acc']
          cases a1.get? kr with
          | none => rfl
          | some p1 =>
            cases a2.get? kr with
            | none => rfl
            | some p2 =>
              dsimp only
              split
              · exact get?_setEntry_ne acc kr r p1.1 p1.2 hne
              · rfl
        simp only [hlt, show ¬ (r.toNat < k + 1) by omega, ↓reduceIte, haccEq]

theorem holds_meet_left {a1 a2 : PotentialArena11} {vm : VmState} (h1 : a1.Holds vm) :
    (meet a1 a2).Holds vm := by
  intro r hr root delta hg
  unfold meet at hg
  rw [meetLoop_get? a1 a2 11 (Nat.le_refl _) empty r hr] at hg
  simp only [hr, ↓reduceIte] at hg
  cases hg1 : a1.get? r with
  | none => rw [hg1, get?_empty] at hg; cases hg
  | some p1 =>
    rw [hg1] at hg
    cases hg2 : a2.get? r with
    | none => rw [hg2, get?_empty] at hg; cases hg
    | some p2 =>
      rw [hg2] at hg
      dsimp only at hg
      split at hg
      · split at hg
        · injection hg with hp; injection hp with hrtEq hdEq
          subst hrtEq; subst hdEq
          exact h1 r hr p1.1 p1.2 hg1
        · rw [get?_empty] at hg; cases hg
      · rw [get?_empty] at hg; cases hg

theorem holds_meet_right {a1 a2 : PotentialArena11} {vm : VmState} (h2 : a2.Holds vm) :
    (meet a1 a2).Holds vm := by
  intro r hr root delta hg
  unfold meet at hg
  rw [meetLoop_get? a1 a2 11 (Nat.le_refl _) empty r hr] at hg
  simp only [hr, ↓reduceIte] at hg
  cases hg1 : a1.get? r with
  | none => rw [hg1, get?_empty] at hg; cases hg
  | some p1 =>
    rw [hg1] at hg
    cases hg2 : a2.get? r with
    | none => rw [hg2, get?_empty] at hg; cases hg
    | some p2 =>
      rw [hg2] at hg
      dsimp only at hg
      split at hg
      · rename_i hm
        have hmp := (Bool.and_eq_true _ _).mp hm
        have hrtEq2 : p1.1 = p2.1 := beq_iff_eq.mp hmp.1
        have hdEq2 : p1.2 = p2.2 := beq_iff_eq.mp hmp.2
        split at hg
        · injection hg with hp; injection hp with hrtEq hdEq
          subst hrtEq; subst hdEq
          rw [hrtEq2, hdEq2]
          exact h2 r hr p2.1 p2.2 hg2
        · rw [get?_empty] at hg; cases hg
      · rw [get?_empty] at hg; cases hg

end PotentialArena11

/-! ## 5. Compile-Time 3-Axiom Allowlist Verification (`#trjitt_verify_axioms`) -/

#trjitt_verify_axioms zeroByteArray_get!
#trjitt_verify_axioms baReadU16LE_zeroByteArray
#trjitt_verify_axioms baReadU32LE_zeroByteArray
#trjitt_verify_axioms byteArray_ext_u16
#trjitt_verify_axioms IVarSlab.Le.refl
#trjitt_verify_axioms IVarSlab.Le.trans
#trjitt_verify_axioms IVarSlab.resolved_mono
#trjitt_verify_axioms IVarSlab.get?_empty
#trjitt_verify_axioms IVarSlab.isResolved_iff_isSome
#trjitt_verify_axioms IVarSlab.isResolved_mono
#trjitt_verify_axioms IVarSlab.get?_resolve_self
#trjitt_verify_axioms IVarSlab.get?_resolve_ne
#trjitt_verify_axioms IVarSlab.le_resolve
#trjitt_verify_axioms IVarSlab.tryBackEdgeRel8_mono
#trjitt_verify_axioms resolveIntrusiveChain_size
#trjitt_verify_axioms resolveIntrusiveChainLoop_spec
#trjitt_verify_axioms LVarU16Slab.Le.refl
#trjitt_verify_axioms LVarU16Slab.Le.trans
#trjitt_verify_axioms LVarU16Slab.Le.antisymm_get
#trjitt_verify_axioms LVarU16Slab.le_join
#trjitt_verify_axioms LVarU16Slab.totalPop11_le
#trjitt_verify_axioms LVarU16Slab.totalPop11_join_strict
#trjitt_verify_axioms LVarU16Slab.eq_buf_of_get_eq
#trjitt_verify_axioms CsrPreds.build2_sound
#trjitt_verify_axioms SparseWorklist.contains_pushIfAbsent_self
#trjitt_verify_axioms SparseWorklist.contains_pushIfAbsent_mono
#trjitt_verify_axioms SparseWorklist.pop_props
#trjitt_verify_axioms SparseWorklist.contains_pushPreds_of_edge
#trjitt_verify_axioms solveLVarWorklist_postFixpoint
#trjitt_verify_axioms solveLVarWorklist_le_anyPostFixpoint
#trjitt_verify_axioms solveLVarWorklist_eq_buf
#trjitt_verify_axioms GenTable.lookup_empty
#trjitt_verify_axioms GenTable.lookup_clear
#trjitt_verify_axioms GenTable.lookup_set_self
#trjitt_verify_axioms GenTable.lookup_set_ne
#trjitt_verify_axioms PotentialArena11.holds_empty
#trjitt_verify_axioms PotentialArena11.holds_clear
#trjitt_verify_axioms PotentialArena11.get?_clear
#trjitt_verify_axioms PotentialArena11.holds_canonicalize
#trjitt_verify_axioms PotentialArena11.holds_kill
#trjitt_verify_axioms PotentialArena11.holds_derive
#trjitt_verify_axioms PotentialArena11.holds_meet_left
#trjitt_verify_axioms PotentialArena11.holds_meet_right

end Trjitt.ArenaSlabs
