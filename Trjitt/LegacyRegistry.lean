import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Sbpf
import Std.Data.HashMap

/-!
# Verified `v0..v2` Dual-Registry `CALL_IMM` Resolver (`Trjitt.LegacyRegistry`)

Replaces unverified host-side `.text` bytecode mutation (`translate_text` in `solana-sbpf`)
with a kernel-verified, zero-allocation Lean resolver for sBPF `v0..v2` `CALL_IMM` (`0x85`)
instructions:

1. **Flat Unboxed `UInt32` LE Registry Tables (Zero Heap Allocation):**
   - `syscallKeys : ByteArray` — `4 * numSyscalls` bytes of registered loader syscall `u32` keys.
   - `funcKeysAndPcs : ByteArray` — `8 * numFuncs` bytes of `(key : u32, targetPc : u32)` LE pairs
     from the executable's function registry.
   - Detects sorted tables in one linear pass and switches automatically to `O(log N)` binary
     search via 1-instruction `FastByteSlab.baReadU32LE` (with exact linear fallback if unsorted).
2. **Exact Agave `v0..v2` Precedence & `LDDW` 2nd-Slot Safety:**
   - sBPF `v3` (`ver.staticSyscalls = true`): `O(1)` identity (`resolveLegacyCalls_staticSyscalls_id`).
   - sBPF `v0..v2`: walks `pc = 0 .. text.size / 8`, advancing by `pc + 2` on `0x18` (`LDDW`)
     whenever `!ver.disableLddw` so 64-bit immediate upper words are NEVER inspected or mutated.
   - On `0x85` (`CALL_IMM`):
     1. `syscallKeys` first -> `src := 0` (`regs &&& 0x0F`), preserving `imm = key`.
     2. Else `funcKeysAndPcs` -> `src := 1` (`(regs &&& 0x0F) ||| 0x10`) and LE `imm := targetPc - pc - 1`
        when fitting `Int32`.
     3. Else (unresolved) -> `src := 0`, preserving `imm = key` so runtime syscall dispatch reports
        `UnsupportedInstruction`.
3. **Kernel-Verified Theorems (`#trjitt_verify_axioms`-gated):**
   - `resolveLegacyCalls_staticSyscalls_id` (`ver == .v3 → out = text`)
   - `resolveLegacyCalls_size` (`out.size = text.size`)
   - `resolveLegacyCalls_lddw_slot2_invariant` (all 8 bytes of every `LDDW` 2nd slot are untouched)
   - `resolveLegacyCallsGo_preserves_opcodes` (no opcode byte at `8 * s` is ever modified)
   - `resolveLegacyCallsGo_syscall_precedence` & `resolveLegacyCallsGo_internal_call`
   - `bsearchSyscallKeys_sound` & `bsearchFuncTarget_sound`

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.LegacyRegistry

open Trjitt.Sbpf
open Trjitt.FastByteSlab

/-! ## 1. Unboxed Flat `UInt32` LE Table Lookups (`O(log N)` Sorted / `O(N)` Unsorted) -/

/-- Check in one linear pass whether `syscallKeys` (`4`-byte LE `UInt32` entries) is non-decreasing. -/
def isSortedSyscallKeys (keys : ByteArray) : Bool :=
  let n := keys.size / 4
  if n ≤ 1 then true
  else
    let rec go : Nat → Nat → UInt32 → Bool
      | 0, _, _ => true
      | rem + 1, i, prev =>
        let cur := baReadU32LE keys (4 * i)
        if cur < prev then false
        else go rem (i + 1) cur
    go (n - 1) 1 (baReadU32LE keys 0)

/-- Check in one linear pass whether `funcKeysAndPcs` (`8`-byte `(key, targetPc)` LE pairs)
    is sorted in non-decreasing order of `key`. -/
def isSortedFuncPairs (pairs : ByteArray) : Bool :=
  let n := pairs.size / 8
  if n ≤ 1 then true
  else
    let rec go : Nat → Nat → UInt32 → Bool
      | 0, _, _ => true
      | rem + 1, i, prev =>
        let cur := baReadU32LE pairs (8 * i)
        if cur < prev then false
        else go rem (i + 1) cur
    go (n - 1) 1 (baReadU32LE pairs 0)

/-- Structurally-recursive binary search over sorted flat `UInt32` LE `syscallKeys`. -/
def bsearchSyscallKeysGo (keys : ByteArray) (key : UInt32) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo ≥ hi then false
    else
      let mid := lo + (hi - lo) / 2
      let k := baReadU32LE keys (4 * mid)
      if k == key then true
      else if k < key then bsearchSyscallKeysGo keys key fuel (mid + 1) hi
      else bsearchSyscallKeysGo keys key fuel lo mid

@[inline] def bsearchSyscallKeys (keys : ByteArray) (key : UInt32) : Bool :=
  let n := keys.size / 4
  bsearchSyscallKeysGo keys key n 0 n

/-- Linear scan fallback over unsorted flat `UInt32` LE `syscallKeys`. -/
def linearSyscallKeysGo (keys : ByteArray) (key : UInt32) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if baReadU32LE keys (4 * i) == key then true
    else linearSyscallKeysGo keys key rem (i + 1)

@[inline] def hasSyscallKey (keys : ByteArray) (sorted : Bool) (key : UInt32) : Bool :=
  if sorted then bsearchSyscallKeys keys key
  else linearSyscallKeysGo keys key (keys.size / 4) 0

/-- Structurally-recursive binary search over sorted flat `(key : u32, targetPc : u32)` LE pairs. -/
def bsearchFuncTargetGo (pairs : ByteArray) (key : UInt32) : Nat → Nat → Nat → Option UInt32
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      let k := baReadU32LE pairs (8 * mid)
      if k == key then some (baReadU32LE pairs (8 * mid + 4))
      else if k < key then bsearchFuncTargetGo pairs key fuel (mid + 1) hi
      else bsearchFuncTargetGo pairs key fuel lo mid

@[inline] def bsearchFuncTarget (pairs : ByteArray) (key : UInt32) : Option UInt32 :=
  let n := pairs.size / 8
  bsearchFuncTargetGo pairs key n 0 n

/-- Linear scan fallback over unsorted flat `(key : u32, targetPc : u32)` LE pairs. -/
def linearFuncTargetGo (pairs : ByteArray) (key : UInt32) : Nat → Nat → Option UInt32
  | 0, _ => none
  | rem + 1, i =>
    if baReadU32LE pairs (8 * i) == key then some (baReadU32LE pairs (8 * i + 4))
    else linearFuncTargetGo pairs key rem (i + 1)

@[inline] def lookupFuncTarget (pairs : ByteArray) (sorted : Bool) (key : UInt32) : Option UInt32 :=
  if sorted then bsearchFuncTarget pairs key
  else linearFuncTargetGo pairs key (pairs.size / 8) 0

/-- Soundness of binary search on `syscallKeys`: any `true` result witnesses an exact in-bounds entry. -/
theorem bsearchSyscallKeysGo_sound (keys : ByteArray) (key : UInt32) :
    ∀ fuel lo hi, hi ≤ keys.size / 4 →
      bsearchSyscallKeysGo keys key fuel lo hi = true →
      ∃ i, i < keys.size / 4 ∧ baReadU32LE keys (4 * i) = key
  | 0, _, _, _, h => by cases h
  | fuel + 1, lo, hi, hhi, h => by
    unfold bsearchSyscallKeysGo at h
    by_cases hge : lo ≥ hi
    · simp only [hge, ↓reduceIte] at h; cases h
    · simp only [hge, ↓reduceIte] at h
      let mid := lo + (hi - lo) / 2
      have hmidLt : mid < keys.size / 4 := by omega
      by_cases heq : (baReadU32LE keys (4 * mid) == key) = true
      · exact ⟨mid, hmidLt, beq_iff_eq.mp heq⟩
      · change (if (baReadU32LE keys (4 * mid) == key) = true then true
                else if baReadU32LE keys (4 * mid) < key then
                  bsearchSyscallKeysGo keys key fuel (mid + 1) hi
                else bsearchSyscallKeysGo keys key fuel lo mid) = true at h
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact bsearchSyscallKeysGo_sound keys key fuel (mid + 1) hi hhi h
        · exact bsearchSyscallKeysGo_sound keys key fuel lo mid (by omega) h

theorem bsearchSyscallKeys_sound (keys : ByteArray) (key : UInt32)
    (h : bsearchSyscallKeys keys key = true) :
    ∃ i, i < keys.size / 4 ∧ baReadU32LE keys (4 * i) = key :=
  bsearchSyscallKeysGo_sound keys key (keys.size / 4) 0 (keys.size / 4) (Nat.le_refl _) h

/-- Soundness of binary search on `funcKeysAndPcs`: any `some tgt` witnesses an exact in-bounds pair. -/
theorem bsearchFuncTargetGo_sound (pairs : ByteArray) (key tgt : UInt32) :
    ∀ fuel lo hi, hi ≤ pairs.size / 8 →
      bsearchFuncTargetGo pairs key fuel lo hi = some tgt →
      ∃ i, i < pairs.size / 8 ∧
        baReadU32LE pairs (8 * i) = key ∧ baReadU32LE pairs (8 * i + 4) = tgt
  | 0, _, _, _, h => by cases h
  | fuel + 1, lo, hi, hhi, h => by
    unfold bsearchFuncTargetGo at h
    by_cases hge : lo ≥ hi
    · simp only [hge, ↓reduceIte] at h; cases h
    · simp only [hge, ↓reduceIte] at h
      let mid := lo + (hi - lo) / 2
      have hmidLt : mid < pairs.size / 8 := by omega
      change (if (baReadU32LE pairs (8 * mid) == key) = true then
                some (baReadU32LE pairs (8 * mid + 4))
              else if baReadU32LE pairs (8 * mid) < key then
                bsearchFuncTargetGo pairs key fuel (mid + 1) hi
              else bsearchFuncTargetGo pairs key fuel lo mid) = some tgt at h
      by_cases heq : (baReadU32LE pairs (8 * mid) == key) = true
      · simp only [heq, ↓reduceIte] at h
        injection h with ht
        exact ⟨mid, hmidLt, beq_iff_eq.mp heq, ht⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact bsearchFuncTargetGo_sound pairs key tgt fuel (mid + 1) hi hhi h
        · exact bsearchFuncTargetGo_sound pairs key tgt fuel lo mid (by omega) h

theorem bsearchFuncTarget_sound (pairs : ByteArray) (key tgt : UInt32)
    (h : bsearchFuncTarget pairs key = some tgt) :
    ∃ i, i < pairs.size / 8 ∧
      baReadU32LE pairs (8 * i) = key ∧ baReadU32LE pairs (8 * i + 4) = tgt :=
  bsearchFuncTargetGo_sound pairs key tgt (pairs.size / 8) 0 (pairs.size / 8) (Nat.le_refl _) h

/-! ## 2. Verified `v0..v2` `CALL_IMM` Dual-Registry Resolution Kernel -/

/-- Compute signed 32-bit PC-relative call immediate `targetPc - pc - 1` when it fits `Int32`. -/
@[inline] def computeCallRelImm (pc targetPc : Nat) : Option UInt32 :=
  let rel : Int := (targetPc : Int) - (pc : Int) - 1
  if -2147483648 ≤ rel && rel ≤ 2147483647 then
    some (Int32.ofInt rel).toUInt32
  else
    none

/-- Patch a single `0x85` (`CALL_IMM`) instruction slot at byte offset `off = pc * 8` according to
    Agave's exact `v0..v2` precedence:
    1. `syscallKeys` first -> `src := 0` (`regs &&& 0x0F`), keeping `imm = key`.
    2. Else `funcKeysAndPcs` -> `src := 1` (`(regs &&& 0x0F) ||| 0x10`) and `imm := targetPc - pc - 1`
       when fitting `Int32`.
    3. Else -> `src := 0` (`regs &&& 0x0F`), preserving `imm = key` (runtime `UnsupportedInstruction`). -/
@[inline] def patchLegacyCallSlot (syscallKeys : ByteArray) (sysSorted : Bool)
    (funcKeysAndPcs : ByteArray) (funcSorted : Bool) (pc : Nat) (buf : ByteArray) : ByteArray :=
  let off := pc * 8
  let regs := buf.get! (off + 1)
  let key := baReadU32LE buf (off + 4)
  if hasSyscallKey syscallKeys sysSorted key then
    let cleared := regs &&& 0x0F
    if cleared == regs then buf else buf.set! (off + 1) cleared
  else
    match lookupFuncTarget funcKeysAndPcs funcSorted key with
    | some targetPc =>
      match computeCallRelImm pc targetPc.toNat with
      | some rel =>
        let b1 := buf.set! (off + 1) ((regs &&& 0x0F) ||| 0x10)
        baWriteU32LE b1 (off + 4) rel
      | none =>
        let cleared := regs &&& 0x0F
        if cleared == regs then buf else buf.set! (off + 1) cleared
    | none =>
      let cleared := regs &&& 0x0F
      if cleared == regs then buf else buf.set! (off + 1) cleared

/-- Structurally-recursive `LDDW`-safe loop over `pc = 0 .. slots - 1` resolving `v0..v2` `CALL_IMM`. -/
def resolveLegacyCallsGo (disableLddw : Bool) (syscallKeys : ByteArray) (sysSorted : Bool)
    (funcKeysAndPcs : ByteArray) (funcSorted : Bool) (slots : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, pc, buf =>
    if pc ≥ slots then
      buf
    else
      let off := pc * 8
      if off + 8 ≤ buf.size then
        let opc := buf.get! off
        if opc == 0x18 && !disableLddw then
          -- 16-byte LDDW: advance by `pc + 2` without touching slot `pc + 1`!
          match rem with
          | 0 => buf
          | rem' + 1 =>
            resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
              slots rem' (pc + 2) buf
        else if opc == 0x85 then
          let buf' := patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf
          resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
            slots rem (pc + 1) buf'
        else
          resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
            slots rem (pc + 1) buf
      else
        resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
          slots rem (pc + 1) buf

/-- **Verified `v0..v2` Dual-Registry `CALL_IMM` Resolver (`resolveLegacyCalls`):**
    - On sBPF `v3` (`ver.staticSyscalls = true`): returns `text` identically in `O(1)` (`0` copies).
    - On sBPF `v0..v2`: walks `pc = 0 .. text.size / 8`, skipping `LDDW` (`0x18`) 2nd slots when
      `!ver.disableLddw`, resolving every `0x85` (`CALL_IMM`) with Agave's exact precedence. -/
def resolveLegacyCalls (ver : Version) (syscallKeys : ByteArray) (funcKeysAndPcs : ByteArray)
    (text : ByteArray) : ByteArray :=
  if ver.staticSyscalls then
    text
  else
    let slots := text.size / 8
    let sysSorted := isSortedSyscallKeys syscallKeys
    let funcSorted := isSortedFuncPairs funcKeysAndPcs
    resolveLegacyCallsGo ver.disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
      slots slots 0 text

/-! ## 2b. An unsorted table is read once

A host that lists its functions as it meets them hands over an unsorted table, and a scan of it for every call takes calls times functions. The table goes
into a hash map, from its last entry to its first, so that the first of several entries with one key wins, as in the scan. -/

/-- Store the successful result once per entry so repeated lookups can
    return it directly. Reserve the known row count before inserting. -/
private def funcMap (pairs : ByteArray) : Nat → Std.HashMap UInt32 (Option UInt32) → Std.HashMap UInt32 (Option UInt32)
  | 0, m => m
  | i + 1, m => funcMap pairs i (m.insert (baReadU32LE pairs (8 * i)) (some (baReadU32LE pairs (8 * i + 4))))

private def keyMap (keys : ByteArray) : Nat → Std.HashMap UInt32 Unit → Std.HashMap UInt32 Unit
  | 0, m => m
  | i + 1, m => keyMap keys i (m.insert (baReadU32LE keys (4 * i)) ())

private theorem linearFunc_last (pairs : ByteArray) (key : UInt32) : ∀ rem i,
    linearFuncTargetGo pairs key (rem + 1) i =
      (linearFuncTargetGo pairs key rem i).or
        (if baReadU32LE pairs (8 * (i + rem)) == key then some (baReadU32LE pairs (8 * (i + rem) + 4)) else none)
  | 0, i => by simp [linearFuncTargetGo]
  | rem + 1, i => by
    rw [linearFuncTargetGo, linearFunc_last pairs key rem (i + 1), linearFuncTargetGo, show i + 1 + rem = i + (rem + 1) by omega]
    split <;> rfl

private theorem linearKeys_last (keys : ByteArray) (key : UInt32) : ∀ rem i,
    linearSyscallKeysGo keys key (rem + 1) i = (linearSyscallKeysGo keys key rem i || baReadU32LE keys (4 * (i + rem)) == key)
  | 0, i => by
    simp only [linearSyscallKeysGo, Nat.add_zero, Bool.false_or]
    cases baReadU32LE keys (4 * i) == key <;> rfl
  | rem + 1, i => by
    rw [linearSyscallKeysGo, linearKeys_last keys key rem (i + 1), linearSyscallKeysGo, show i + 1 + rem = i + (rem + 1) by omega]
    split <;> simp

private theorem funcMap_get (pairs : ByteArray) (key : UInt32) : ∀ n (m : Std.HashMap UInt32 (Option UInt32)),
    (funcMap pairs n m).getD key none = (linearFuncTargetGo pairs key n 0).or (m.getD key none)
  | 0, m => rfl
  | n + 1, m => by
    rw [funcMap, funcMap_get pairs key n, linearFunc_last, Std.HashMap.getD_insert, Nat.zero_add, Option.or_assoc]
    congr 1
    split <;> rfl

private theorem keyMap_get (keys : ByteArray) (key : UInt32) : ∀ n (m : Std.HashMap UInt32 Unit),
    (keyMap keys n m).contains key = (linearSyscallKeysGo keys key n 0 || m.contains key)
  | 0, m => by simp [keyMap, linearSyscallKeysGo]
  | n + 1, m => by
    rw [keyMap, keyMap_get keys key n, linearKeys_last, Std.HashMap.contains_insert, Nat.zero_add, Bool.or_assoc]

/-- The function registry contains 32-bit targets. For a PC below 2^31 the
    most negative displacement already fits, and the largest permitted
    target, pc + 2^31, still fits in a word. -/
@[inline] private def relativeTarget (pc : Nat) (target : UInt32) : Option UInt32 :=
  computeCallRelImm pc target.toNat

@[inline] private def relativeTargetFast (pc : Nat) (target : UInt32) : Option UInt32 :=
  if pc < 2147483648 then
    if target ≤ pc.toUInt32 + 0x80000000 then some (target - pc.toUInt32 - 1) else none
  else computeCallRelImm pc target.toNat

@[csimp] private theorem relativeTarget_eq : relativeTarget = relativeTargetFast := by
  funext pc t
  unfold relativeTarget relativeTargetFast
  split
  · rename_i h
    have top : (pc.toUInt32 + 0x80000000).toNat = pc + 2147483648 := by
      have hn : pc.toUInt32.toNat = pc := Nat.mod_eq_of_lt (by show pc < 2 ^ 32; omega)
      rw [UInt32.toNat_add, hn]
      exact Nat.mod_eq_of_lt (by show pc + 2147483648 < _; omega)
    simp only [computeCallRelImm, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le, top]
    split
    · rw [ite_eq_left (by omega), Int32.ofInt_sub, Int32.toUInt32_sub,
          Int32.ofInt_sub, Int32.toUInt32_sub, Int32.ofInt_eq_ofNat, Int32.ofInt_eq_ofNat,
          Int32.toUInt32_ofNat', Int32.toUInt32_ofNat', UInt32.ofNat_toNat]
      rfl
    · rw [ite_eq_right (by omega)]
  · rfl

#trjitt_verify_axioms relativeTarget_eq

/-- `patchLegacyCallSlot` by what the two tables answer. -/
@[inline] private def patchBy (isSyscall : UInt32 → Bool) (target : UInt32 → Option UInt32) (pc : Nat) (buf : ByteArray) : ByteArray :=
  let off := pc * 8
  let regs := buf.get! (off + 1)
  let key := baReadU32LE buf (off + 4)
  if isSyscall key then
    let cleared := regs &&& 0x0F
    if cleared == regs then buf else buf.set! (off + 1) cleared
  else
    match target key with
    | some targetPc =>
      match relativeTarget pc targetPc with
      | some rel =>
        let b1 := buf.set! (off + 1) ((regs &&& 0x0F) ||| 0x10)
        baWriteU32LE b1 (off + 4) rel
      | none =>
        let cleared := regs &&& 0x0F
        if cleared == regs then buf else buf.set! (off + 1) cleared
    | none =>
      let cleared := regs &&& 0x0F
      if cleared == regs then buf else buf.set! (off + 1) cleared

private def resolveBy (disableLddw : Bool) (isSyscall : UInt32 → Bool) (target : UInt32 → Option UInt32) (slots : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, pc, buf =>
    if pc ≥ slots then buf
    else
      let off := pc * 8
      if off + 8 ≤ buf.size then
        let opc := buf.get! off
        if opc == 0x18 && !disableLddw then
          match rem with
          | 0 => buf
          | rem' + 1 => resolveBy disableLddw isSyscall target slots rem' (pc + 2) buf
        else if opc == 0x85 then resolveBy disableLddw isSyscall target slots rem (pc + 1) (patchBy isSyscall target pc buf)
        else resolveBy disableLddw isSyscall target slots rem (pc + 1) buf
      else resolveBy disableLddw isSyscall target slots rem (pc + 1) buf

private theorem resolveBy_eq (disableLddw : Bool) (keys : ByteArray) (ks : Bool) (pairs : ByteArray) (ps : Bool) (slots : Nat) :
    ∀ rem pc buf, resolveLegacyCallsGo disableLddw keys ks pairs ps slots rem pc buf =
      resolveBy disableLddw (hasSyscallKey keys ks) (lookupFuncTarget pairs ps) slots rem pc buf
  | 0, _, _ => rfl
  | 1, pc, buf => by
    unfold resolveLegacyCallsGo resolveBy
    simp only [resolveBy_eq disableLddw keys ks pairs ps slots 0]
    rfl
  | rem + 2, pc, buf => by
    unfold resolveLegacyCallsGo resolveBy
    simp only [resolveBy_eq disableLddw keys ks pairs ps slots (rem + 1), resolveBy_eq disableLddw keys ks pairs ps slots rem]
    rfl

/-- The middle of a range of machine words, as the numbers it stands for. -/
private theorem mid_words {lo hi : UInt32} (h : lo < hi) :
    (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 ∧
    (lo + (hi - lo) / 2 + 1).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 + 1 ∧
    lo.toNat ≤ (lo + (hi - lo) / 2).toNat ∧ (lo + (hi - lo) / 2).toNat < hi.toNat := by
  have hl := UInt32.lt_iff_toNat_lt.mp h
  have hh := hi.toNat_lt
  have d : (hi - lo).toNat = hi.toNat - lo.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
  have m : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
    rw [UInt32.toNat_add, UInt32.toNat_div, d]; exact Nat.mod_eq_of_lt (by show _ + _ / 2 < _; omega)
  refine ⟨m, ?_, by omega, by omega⟩
  rw [UInt32.toNat_add, m]; exact Nat.mod_eq_of_lt (by show _ + 1 < _; omega)

/-- A table ready for lookups. It is a value and no function: a function made behind a `let` is expanded to make its map again at every call. -/
private inductive Keys where
  | sorted (keys : ByteArray)
  | map (m : Std.HashMap UInt32 Unit)

private inductive Funcs where
  | sorted (pairs : ByteArray)
  | map (m : Std.HashMap UInt32 (Option UInt32))

/-- `bsearchSyscallKeysGo` in machine words, for a table under 4 GiB. -/
private def searchKeys (keys : ByteArray) (key lo hi : UInt32) : Bool :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    let k := baReadU32LE keys (4 * mid).toNat
    if k == key then true
    else if k < key then searchKeys keys key (mid + 1) hi
    else searchKeys keys key lo mid
  else false
termination_by hi.toNat - lo.toNat
decreasing_by all_goals (have := mid_words h; omega)

/-- `bsearchFuncTargetGo` in machine words, for a table under 4 GiB. -/
private def searchFuncs (pairs : ByteArray) (key lo hi : UInt32) : Option UInt32 :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    let k := baReadU32LE pairs (8 * mid).toNat
    if k == key then some (baReadU32LE pairs (8 * mid + 4).toNat)
    else if k < key then searchFuncs pairs key (mid + 1) hi
    else searchFuncs pairs key lo mid
  else none
termination_by hi.toNat - lo.toNat
decreasing_by all_goals (have := mid_words h; omega)

private theorem searchKeys_eq (keys : ByteArray) (key : UInt32) (small : keys.size < 2 ^ 32) :
    ∀ fuel (lo hi : UInt32), hi.toNat - lo.toNat ≤ fuel → hi.toNat ≤ keys.size / 4 →
      searchKeys keys key lo hi = bsearchSyscallKeysGo keys key fuel lo.toNat hi.toNat := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hf _
    rw [searchKeys, dite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)]; rfl
  | succ n ih =>
    intro lo hi hf hs
    rw [searchKeys, bsearchSyscallKeysGo]
    by_cases h : lo < hi
    · have ⟨m, m1, l, r⟩ := mid_words h
      have a : (4 * (lo + (hi - lo) / 2)).toNat = 4 * (lo.toNat + (hi.toNat - lo.toNat) / 2) := by
        rw [UInt32.toNat_mul, m]; exact Nat.mod_eq_of_lt (by show 4 * _ < _; omega)
      have some_left : ¬ lo.toNat ≥ hi.toNat := by omega
      rw [dite_eq_left h, ite_eq_right some_left]
      dsimp only
      rw [a, ih _ hi (by rw [m1]; omega) hs, ih lo _ (by omega) (by omega), m1, m]
    · rw [dite_eq_right h, ite_eq_left (by have := mt UInt32.lt_iff_toNat_lt.mpr h; omega)]

private theorem searchFuncs_eq (pairs : ByteArray) (key : UInt32) (small : pairs.size < 2 ^ 32) :
    ∀ fuel (lo hi : UInt32), hi.toNat - lo.toNat ≤ fuel → hi.toNat ≤ pairs.size / 8 →
      searchFuncs pairs key lo hi = bsearchFuncTargetGo pairs key fuel lo.toNat hi.toNat := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hf _
    rw [searchFuncs, dite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)]; rfl
  | succ n ih =>
    intro lo hi hf hs
    rw [searchFuncs, bsearchFuncTargetGo]
    by_cases h : lo < hi
    · have ⟨m, m1, l, r⟩ := mid_words h
      have a : (8 * (lo + (hi - lo) / 2)).toNat = 8 * (lo.toNat + (hi.toNat - lo.toNat) / 2) := by
        rw [UInt32.toNat_mul, m]; exact Nat.mod_eq_of_lt (by show 8 * _ < _; omega)
      have c : (8 * (lo + (hi - lo) / 2) + 4).toNat = 8 * (lo.toNat + (hi.toNat - lo.toNat) / 2) + 4 := by
        rw [UInt32.toNat_add, a]; exact Nat.mod_eq_of_lt (by show _ + 4 < _; omega)
      have some_left : ¬ lo.toNat ≥ hi.toNat := by omega
      rw [dite_eq_left h, ite_eq_right some_left]
      dsimp only
      rw [a, c, ih _ hi (by rw [m1]; omega) hs, ih lo _ (by omega) (by omega), m1, m]
    · rw [dite_eq_right h, ite_eq_left (by have := mt UInt32.lt_iff_toNat_lt.mpr h; omega)]

private def Keys.has : Keys → UInt32 → Bool
  | .sorted keys, key => if keys.size < 4294967296 then searchKeys keys key 0 (keys.size / 4).toUInt32 else bsearchSyscallKeys keys key
  | .map m, key => m.contains key

private def Funcs.target : Funcs → UInt32 → Option UInt32
  | .sorted pairs, key => if pairs.size < 4294967296 then searchFuncs pairs key 0 (pairs.size / 8).toUInt32 else bsearchFuncTarget pairs key
  | .map m, key => m.getD key none

private def Keys.of (keys : ByteArray) : Keys := if isSortedSyscallKeys keys then .sorted keys else .map (keyMap keys (keys.size / 4) {})
private def Funcs.of (pairs : ByteArray) : Funcs := if isSortedFuncPairs pairs then .sorted pairs else .map (funcMap pairs (pairs.size / 8) (.emptyWithCapacity (pairs.size / 8)))

private theorem Keys.has_of (keys : ByteArray) (key : UInt32) : (Keys.of keys).has key = hasSyscallKey keys (isSortedSyscallKeys keys) key := by
  unfold Keys.of hasSyscallKey
  split
  · unfold Keys.has
    dsimp only
    split
    · rename_i small
      have n : (keys.size / 4).toUInt32.toNat = keys.size / 4 := Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
      rw [searchKeys_eq keys key small (keys.size / 4) 0 _ (by rw [n]; exact Nat.sub_le _ _) (Nat.le_of_eq n), n]; rfl
    · rfl
  · exact (keyMap_get keys key _ {}).trans (by simp)

private theorem Funcs.target_of (pairs : ByteArray) (key : UInt32) :
    (Funcs.of pairs).target key = lookupFuncTarget pairs (isSortedFuncPairs pairs) key := by
  unfold Funcs.of lookupFuncTarget
  split
  · unfold Funcs.target
    dsimp only
    split
    · rename_i small
      have n : (pairs.size / 8).toUInt32.toNat = pairs.size / 8 := Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
      rw [searchFuncs_eq pairs key small (pairs.size / 8) 0 _ (by rw [n]; exact Nat.sub_le _ _) (Nat.le_of_eq n), n]; rfl
    · rfl
  · exact (funcMap_get pairs key _ (.emptyWithCapacity (pairs.size / 8))).trans (by simp)

private theorem succ_words {pc slots : UInt32} (h : pc < slots) : (pc + 1).toNat = pc.toNat + 1 := by
  have := UInt32.lt_iff_toNat_lt.mp h
  have := slots.toNat_lt
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 1 < _; omega)

private theorem skip_words {pc slots : UInt32} (h : pc < slots) (one : ¬ (slots - pc == 1) = true) :
    (pc + 2).toNat = pc.toNat + 2 ∧ pc.toNat + 2 ≤ slots.toNat := by
  have lt := UInt32.lt_iff_toNat_lt.mp h
  have := slots.toNat_lt
  have d : (slots - pc).toNat = slots.toNat - pc.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
  have far : slots.toNat - pc.toNat ≠ 1 := fun e => one (beq_iff_eq.mpr (UInt32.toNat_inj.mp (by rw [d, e]; rfl)))
  refine ⟨?_, by omega⟩
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 2 < _; omega)

/-- `resolveBy` over a text under 4 GiB: the position is a machine word, and only a call calls anything. -/
private def resolveWords (disableLddw : Bool) (keys : Keys) (funcs : Funcs) (slots pc : UInt32) (buf : ByteArray) : ByteArray :=
  if h : pc < slots then
    let opc := buf.get! (pc * 8).toNat
    if opc == 0x85 then resolveWords disableLddw keys funcs slots (pc + 1) (patchBy keys.has funcs.target pc.toNat buf)
    else if opc == 0x18 && !disableLddw then
      if slots - pc == 1 then buf else resolveWords disableLddw keys funcs slots (pc + 2) buf
    else resolveWords disableLddw keys funcs slots (pc + 1) buf
  else buf
termination_by slots.toNat - pc.toNat
decreasing_by
  all_goals
    have := UInt32.lt_iff_toNat_lt.mp h
    have := slots.toNat_lt
    first
    | (rw [succ_words h]; omega)
    | (rename_i one _; have := (skip_words h one).1; omega)
    | (rename_i one _ _; have := (skip_words h one).1; omega)
    | (have ⟨a, b⟩ := skip_words h ‹_›; rw [a]; omega)

private theorem patchBy_size (isSyscall : UInt32 → Bool) (target : UInt32 → Option UInt32) (pc : Nat) (buf : ByteArray) :
    (patchBy isSyscall target pc buf).size = buf.size := by
  unfold patchBy
  dsimp only
  repeat' split
  all_goals simp [baWriteU32LE_size, ByteArray.size_set!]

private theorem resolveWords_eq (disableLddw : Bool) (keys : Keys) (funcs : Funcs) (slots : UInt32) (size : Nat)
    (small : size < 2 ^ 32) (hs : slots.toNat = size / 8) :
    ∀ rem (pc : UInt32) (buf : ByteArray), buf.size = size → rem = slots.toNat - pc.toNat →
      resolveWords disableLddw keys funcs slots pc buf = resolveBy disableLddw keys.has funcs.target slots.toNat rem pc.toNat buf := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc buf hb hr
    rw [resolveWords]
    by_cases h : pc < slots
    · have lt := UInt32.lt_iff_toNat_lt.mp h
      obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
      have off : (pc * 8).toNat = pc.toNat * 8 := by
        rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt (by show _ * 8 < _; omega)
      have next := succ_words h
      unfold resolveBy
      have inside : ¬ pc.toNat ≥ slots.toNat := by omega
      have whole : pc.toNat * 8 + 8 ≤ buf.size := by omega
      rw [dite_eq_left h, ite_eq_right inside, off]
      dsimp only
      rw [ite_eq_left whole]
      by_cases call : (buf.get! (pc.toNat * 8) == 0x85) = true
      · have : (buf.get! (pc.toNat * 8) == 0x18) = false := by rw [eq_of_beq call]; rfl
        rw [ite_eq_left call, ite_eq_left call, this, Bool.false_and, ite_eq_right Bool.false_ne_true,
          ih r (by omega) (pc + 1) _ (by rw [patchBy_size, hb]) (by omega), next]
      · rw [ite_eq_right call, ite_eq_right call]
        by_cases wide : (buf.get! (pc.toNat * 8) == 0x18 && !disableLddw) = true
        · rw [ite_eq_left wide, ite_eq_left wide]
          by_cases one : (slots - pc == 1) = true
          · have e := congrArg UInt32.toNat (eq_of_beq one)
            rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))] at e
            obtain rfl : r = 0 := by have : (1 : UInt32).toNat = 1 := rfl; omega
            rw [ite_eq_left one]
          · have ⟨skip, bound⟩ := skip_words h one
            obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
            rw [ite_eq_right one, ih q (by omega) (pc + 2) buf hb (by omega), skip]
        · rw [ite_eq_right wide, ite_eq_right wide, ih r (by omega) (pc + 1) buf hb (by omega), next]
    · have := mt UInt32.lt_iff_toNat_lt.mpr h
      obtain rfl : rem = 0 := by omega
      rw [dite_eq_right h, resolveBy]

@[noinline] private def resolveWith (disableLddw : Bool) (keys : Keys) (funcs : Funcs) (slots : Nat) (text : ByteArray) : ByteArray :=
  if text.size < 4294967296 ∧ slots = text.size / 8 then resolveWords disableLddw keys funcs slots.toUInt32 0 text
  else resolveBy disableLddw keys.has funcs.target slots slots 0 text

private theorem resolveWith_eq (disableLddw : Bool) (keys : Keys) (funcs : Funcs) (slots : Nat) (text : ByteArray) :
    resolveWith disableLddw keys funcs slots text = resolveBy disableLddw keys.has funcs.target slots slots 0 text := by
  unfold resolveWith
  split
  · rename_i h
    have n : slots.toUInt32.toNat = slots := Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    rw [resolveWords_eq disableLddw keys funcs slots.toUInt32 text.size h.1 (by rw [n]; exact h.2) slots 0 text rfl (by rw [n]; rfl), n]; rfl
  · rfl

/-- `resolveLegacyCalls`, which scans no table twice. -/
def resolveLegacyCallsFast (ver : Version) (syscallKeys : ByteArray) (funcKeysAndPcs : ByteArray) (text : ByteArray) : ByteArray :=
  if ver.staticSyscalls then text else
  resolveWith ver.disableLddw (Keys.of syscallKeys) (Funcs.of funcKeysAndPcs) (text.size / 8) text

@[csimp] theorem resolveLegacyCalls_eq_fast : @resolveLegacyCalls = @resolveLegacyCallsFast := by
  funext ver keys pairs text
  unfold resolveLegacyCalls resolveLegacyCallsFast
  split
  · rfl
  · dsimp only
    rw [resolveWith_eq, resolveBy_eq, show (Keys.of keys).has = hasSyscallKey keys (isSortedSyscallKeys keys) from funext (Keys.has_of keys),
      show (Funcs.of pairs).target = lookupFuncTarget pairs (isSortedFuncPairs pairs) from funext (Funcs.target_of pairs)]

#trjitt_verify_axioms resolveLegacyCalls_eq_fast

/-! ## 3. Kernel-Verified Invariance & Precedence Proofs -/

private theorem ba_get!_set!_self_lr (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  change (b.data.setIfInBounds i v)[i]! = v
  simp [Array.setIfInBounds, hi]

private theorem ba_get!_set!_ne_lr (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  change (b.data.setIfInBounds i v)[j]! = b.data[j]!
  by_cases hi : i < b.size
  · by_cases hj : j < b.size
    · simp [Array.setIfInBounds, hi, hj, hne]
    · have hsz : (b.data.setIfInBounds i v).size = b.data.size := Array.size_setIfInBounds
      have hj' : ¬ j < (b.data.setIfInBounds i v).size := by rw [hsz]; exact hj
      rw [getElem!_neg _ j hj', getElem!_neg _ j hj]
  · simp [Array.setIfInBounds, hi]

theorem patchLegacyCallSlot_size (syscallKeys : ByteArray) (sysSorted : Bool)
    (funcKeysAndPcs : ByteArray) (funcSorted : Bool) (pc : Nat) (buf : ByteArray) :
    (patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf).size = buf.size := by
  unfold patchLegacyCallSlot
  dsimp only
  split
  · split <;> simp [ByteArray.size_set!]
  · split
    · split
      · simp [baWriteU32LE_size, ByteArray.size_set!]
      · split <;> simp [ByteArray.size_set!]
    · split <;> simp [ByteArray.size_set!]

theorem patchLegacyCallSlot_get!_out (syscallKeys : ByteArray) (sysSorted : Bool)
    (funcKeysAndPcs : ByteArray) (funcSorted : Bool) (pc j : Nat) (buf : ByteArray)
    (hout : j ≠ pc * 8 + 1 ∧ (j < pc * 8 + 4 ∨ pc * 8 + 8 ≤ j)) :
    (patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf).get! j =
      buf.get! j := by
  unfold patchLegacyCallSlot
  dsimp only
  split
  · split
    · rfl
    · exact ba_get!_set!_ne_lr _ _ _ _ hout.1.symm
  · split
    · split
      · rw [baWriteU32LE_get!_out _ (pc * 8 + 4) j _ hout.2,
            ba_get!_set!_ne_lr _ _ _ _ hout.1.symm]
      · split
        · rfl
        · exact ba_get!_set!_ne_lr _ _ _ _ hout.1.symm
    · split
      · rfl
      · exact ba_get!_set!_ne_lr _ _ _ _ hout.1.symm

/-- Universal buffer-size preservation for `resolveLegacyCallsGo`. -/
theorem resolveLegacyCallsGo_size (disableLddw : Bool) (syscallKeys : ByteArray) (sysSorted : Bool)
    (funcKeysAndPcs : ByteArray) (funcSorted : Bool) (slots : Nat) :
    ∀ rem pc buf,
      (resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots rem pc buf).size = buf.size := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc buf
    cases rem with
    | zero => rfl
    | succ r =>
      unfold resolveLegacyCallsGo
      dsimp only
      split
      · rfl
      · split
        · split
          · cases r with
            | zero => rfl
            | succ r' => exact ih r' (by omega) (pc + 2) buf
          · split
            · rw [ih r (by omega) (pc + 1), patchLegacyCallSlot_size]
            · exact ih r (by omega) (pc + 1) buf
        · exact ih r (by omega) (pc + 1) buf

/-- **Universal `.text` Buffer-Size Preservation (`resolveLegacyCalls_size`):**
    Resolving `v0..v2` calls NEVER changes `.text` byte length or 8-byte alignment. -/
theorem resolveLegacyCalls_size (ver : Version) (syscallKeys funcKeysAndPcs text : ByteArray) :
    (resolveLegacyCalls ver syscallKeys funcKeysAndPcs text).size = text.size := by
  unfold resolveLegacyCalls
  split
  · rfl
  · exact resolveLegacyCallsGo_size _ _ _ _ _ _ _ _ _

/-- **sBPF `v3` Static-Syscalls Identity Theorem (`resolveLegacyCalls_staticSyscalls_id`):**
    Whenever `ver == .v3`, `resolveLegacyCalls` returns `text` identically without touching a byte! -/
theorem resolveLegacyCalls_staticSyscalls_id (ver : Version)
    (syscallKeys funcKeysAndPcs text : ByteArray) (hv3 : ver == .v3) :
    resolveLegacyCalls ver syscallKeys funcKeysAndPcs text = text := by
  cases ver with
  | v3 => rfl
  | v0 | v1 | v2 => exact Bool.noConfusion hv3

/-- `resolveLegacyCallsGo` NEVER mutates any byte strictly before `pc * 8`. -/
theorem resolveLegacyCallsGo_preserves_before (disableLddw : Bool) (syscallKeys : ByteArray)
    (sysSorted : Bool) (funcKeysAndPcs : ByteArray) (funcSorted : Bool) (slots : Nat) :
    ∀ rem pc buf j, j < pc * 8 →
      (resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots rem pc buf).get! j = buf.get! j := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc buf j hj
    cases rem with
    | zero => rfl
    | succ r =>
      unfold resolveLegacyCallsGo
      dsimp only
      split
      · rfl
      · split
        · split
          · cases r with
            | zero => rfl
            | succ r' => exact ih r' (by omega) (pc + 2) buf j (by omega)
          · split
            · rw [ih r (by omega) (pc + 1) _ j (by omega),
                  patchLegacyCallSlot_get!_out _ _ _ _ pc j buf ⟨by omega, Or.inl (by omega)⟩]
            · exact ih r (by omega) (pc + 1) buf j (by omega)
        · exact ih r (by omega) (pc + 1) buf j (by omega)

/-- **`LDDW` 2nd-Slot Byte-Invariance Theorem (`resolveLegacyCalls_lddw_slot2_invariant`):**
    Whenever `!ver.disableLddw` (sBPF `v0`/`v1`), `pc < slots`, `pc * 8 + 8 ≤ buf.size`, and
    slot `pc` is `LDDW` (`buf.get! (pc * 8) == 0x18`), `resolveLegacyCallsGo` skips directly
    to `pc + 2` and leaves EVERY single byte `j` of slot `pc + 1` (`(pc + 1) * 8 ≤ j < (pc + 2) * 8`)
    — even if slot `pc + 1` starts with `0x85` — 100% bit-for-bit unchanged! -/
theorem resolveLegacyCalls_lddw_slot2_invariant (ver : Version)
    (syscallKeys : ByteArray) (sysSorted : Bool)
    (funcKeysAndPcs : ByteArray) (funcSorted : Bool)
    (slots rem' pc : Nat) (buf : ByteArray)
    (hlddwEnabled : ver.disableLddw = false)
    (hpc : pc < slots)
    (hbounds : pc * 8 + 8 ≤ buf.size)
    (hisLddw : buf.get! (pc * 8) == 0x18) :
    resolveLegacyCallsGo ver.disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
      slots (rem' + 2) pc buf =
      resolveLegacyCallsGo ver.disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots rem' (pc + 2) buf ∧
    ∀ j, (pc + 1) * 8 ≤ j → j < (pc + 2) * 8 →
      (resolveLegacyCallsGo ver.disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots (rem' + 2) pc buf).get! j = buf.get! j := by
  have hnge : ¬ (pc ≥ slots) := by omega
  have hcond : (buf.get! (pc * 8) == 0x18 && !ver.disableLddw) = true := by
    simp [hisLddw, hlddwEnabled]
  have hstep :
      resolveLegacyCallsGo ver.disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots (rem' + 2) pc buf =
      resolveLegacyCallsGo ver.disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots rem' (pc + 2) buf := by
    rw [resolveLegacyCallsGo]
    simp only [hnge, hbounds, hcond, ↓reduceIte]
  refine ⟨hstep, fun j _ hjhi => ?_⟩
  rw [hstep]
  exact resolveLegacyCallsGo_preserves_before ver.disableLddw syscallKeys sysSorted
    funcKeysAndPcs funcSorted slots rem' (pc + 2) buf j hjhi

/-- `resolveLegacyCallsGo` NEVER modifies any instruction opcode byte (`j = s * 8`). -/
theorem resolveLegacyCallsGo_preserves_opcodes (disableLddw : Bool) (syscallKeys : ByteArray)
    (sysSorted : Bool) (funcKeysAndPcs : ByteArray) (funcSorted : Bool) (slots : Nat) :
    ∀ rem pc buf s,
      (resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots rem pc buf).get! (s * 8) = buf.get! (s * 8) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc buf s
    cases rem with
    | zero => rfl
    | succ r =>
      unfold resolveLegacyCallsGo
      dsimp only
      split
      · rfl
      · split
        · split
          · cases r with
            | zero => rfl
            | succ r' => exact ih r' (by omega) (pc + 2) buf s
          · split
            · rw [ih r (by omega) (pc + 1) _ s,
                  patchLegacyCallSlot_get!_out _ _ _ _ pc (s * 8) buf
                    ⟨by omega, by by_cases h : s ≤ pc <;> omega⟩]
            · exact ih r (by omega) (pc + 1) buf s
        · exact ih r (by omega) (pc + 1) buf s

/-- **Agave Syscall-First Precedence Theorem (`resolveLegacyCallsGo_syscall_precedence`):**
    If slot `pc` is `CALL_IMM` (`0x85`) and its key is registered in `syscallKeys`, then
    regardless of `funcKeysAndPcs`, `resolveLegacyCallsGo` forces `src := 0` (`regs &&& 0x0F`)
    and preserves its 32-bit LE `imm` syscall hash verbatim. -/
theorem resolveLegacyCallsGo_syscall_precedence (disableLddw : Bool) (syscallKeys : ByteArray)
    (sysSorted : Bool) (funcKeysAndPcs : ByteArray) (funcSorted : Bool)
    (slots rem pc : Nat) (buf : ByteArray)
    (hpc : pc < slots) (hbounds : pc * 8 + 8 ≤ buf.size)
    (hopc : buf.get! (pc * 8) = 0x85)
    (hsys : hasSyscallKey syscallKeys sysSorted (baReadU32LE buf (pc * 8 + 4)) = true) :
    let out := resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
      slots (rem + 1) pc buf
    out.get! (pc * 8 + 1) = (buf.get! (pc * 8 + 1) &&& 0x0F) ∧
    baReadU32LE out (pc * 8 + 4) = baReadU32LE buf (pc * 8 + 4) := by
  intro out
  have hnge : ¬ (pc ≥ slots) := by omega
  have hnotLddw : (buf.get! (pc * 8) == 0x18 && !disableLddw) = false := by
    rw [hopc]; cases disableLddw <;> rfl
  have hisCall : (buf.get! (pc * 8) == 0x85) = true := by rw [hopc]; decide
  have houtEq : out =
      resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots rem (pc + 1)
        (patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf) := by
    dsimp only [out]
    conv => lhs; unfold resolveLegacyCallsGo
    simp only [hnge, hbounds, hnotLddw, hisCall, Bool.false_eq_true, ↓reduceIte]
  have hpatch : patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf =
      if (buf.get! (pc * 8 + 1) &&& 0x0F) == buf.get! (pc * 8 + 1) then buf
      else buf.set! (pc * 8 + 1) (buf.get! (pc * 8 + 1) &&& 0x0F) := by
    unfold patchLegacyCallSlot
    simp only [hsys, ↓reduceIte]
  have hszOut : out.size = buf.size :=
    resolveLegacyCallsGo_size _ _ _ _ _ _ _ _ _
  have hszPatch : (patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf).size = buf.size :=
    patchLegacyCallSlot_size _ _ _ _ _ _
  constructor
  · rw [houtEq, resolveLegacyCallsGo_preserves_before _ _ _ _ _ _ rem (pc + 1) _ (pc * 8 + 1) (by omega),
        hpatch]
    split
    · rename_i heq; exact (beq_iff_eq.mp heq).symm
    · exact ba_get!_set!_self_lr buf (pc * 8 + 1) _ (by omega)
  · unfold baReadU32LE
    have h4 : pc * 8 + 4 + 4 ≤ buf.size := by omega
    rw [hszOut]
    simp only [h4, ↓reduceIte]
    have hgetImm : ∀ k, k < 4 → out.get! (pc * 8 + 4 + k) = buf.get! (pc * 8 + 4 + k) := by
      intro k hk
      rw [houtEq, resolveLegacyCallsGo_preserves_before _ _ _ _ _ _ rem (pc + 1) _ (pc * 8 + 4 + k) (by omega),
          hpatch]
      split
      · rfl
      · exact ba_get!_set!_ne_lr buf (pc * 8 + 1) (pc * 8 + 4 + k) _ (by omega)
    have g0 := hgetImm 0 (by omega); simp only [Nat.add_zero] at g0
    have g1 := hgetImm 1 (by omega)
    have g2 := hgetImm 2 (by omega)
    have g3 := hgetImm 3 (by omega)
    rw [g0, g1, g2, g3]

/-- **Internal Function-Registry Resolution Theorem (`resolveLegacyCallsGo_internal_call`):**
    If slot `pc` is `CALL_IMM` (`0x85`), its key is NOT in `syscallKeys`, and `funcKeysAndPcs`
    maps `key ↦ targetPc` with `computeCallRelImm pc targetPc = some rel`, then
    `resolveLegacyCallsGo` sets `src := 1` (`(regs &&& 0x0F) ||| 0x10`) and writes `imm := rel`. -/
theorem resolveLegacyCallsGo_internal_call (disableLddw : Bool) (syscallKeys : ByteArray)
    (sysSorted : Bool) (funcKeysAndPcs : ByteArray) (funcSorted : Bool)
    (slots rem pc : Nat) (buf : ByteArray) (targetPc rel : UInt32)
    (hpc : pc < slots) (hbounds : pc * 8 + 8 ≤ buf.size)
    (hopc : buf.get! (pc * 8) = 0x85)
    (hnosys : hasSyscallKey syscallKeys sysSorted (baReadU32LE buf (pc * 8 + 4)) = false)
    (hfunc : lookupFuncTarget funcKeysAndPcs funcSorted (baReadU32LE buf (pc * 8 + 4)) = some targetPc)
    (hrel : computeCallRelImm pc targetPc.toNat = some rel) :
    let out := resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
      slots (rem + 1) pc buf
    out.get! (pc * 8 + 1) = ((buf.get! (pc * 8 + 1) &&& 0x0F) ||| 0x10) ∧
    baReadU32LE out (pc * 8 + 4) = rel := by
  intro out
  have hnge : ¬ (pc ≥ slots) := by omega
  have hnotLddw : (buf.get! (pc * 8) == 0x18 && !disableLddw) = false := by
    rw [hopc]; cases disableLddw <;> rfl
  have hisCall : (buf.get! (pc * 8) == 0x85) = true := by rw [hopc]; decide
  have houtEq : out =
      resolveLegacyCallsGo disableLddw syscallKeys sysSorted funcKeysAndPcs funcSorted
        slots rem (pc + 1)
        (patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf) := by
    dsimp only [out]
    conv => lhs; unfold resolveLegacyCallsGo
    simp only [hnge, hbounds, hnotLddw, hisCall, Bool.false_eq_true, ↓reduceIte]
  let b1 := buf.set! (pc * 8 + 1) ((buf.get! (pc * 8 + 1) &&& 0x0F) ||| 0x10)
  have hpatch : patchLegacyCallSlot syscallKeys sysSorted funcKeysAndPcs funcSorted pc buf =
      baWriteU32LE b1 (pc * 8 + 4) rel := by
    unfold patchLegacyCallSlot
    simp only [hnosys, Bool.false_eq_true, ↓reduceIte, hfunc, hrel, b1]
  have hb1Sz : b1.size = buf.size := ByteArray.size_set! _ _ _
  have hszOut : out.size = buf.size := resolveLegacyCallsGo_size _ _ _ _ _ _ _ _ _
  constructor
  · rw [houtEq, resolveLegacyCallsGo_preserves_before _ _ _ _ _ _ rem (pc + 1) _ (pc * 8 + 1) (by omega),
        hpatch, baWriteU32LE_get!_out b1 (pc * 8 + 4) (pc * 8 + 1) rel (Or.inl (by omega))]
    exact ba_get!_set!_self_lr buf (pc * 8 + 1) _ (by omega)
  · have hreadEq : baReadU32LE out (pc * 8 + 4) =
        baReadU32LE (baWriteU32LE b1 (pc * 8 + 4) rel) (pc * 8 + 4) := by
      unfold baReadU32LE
      have h4 : pc * 8 + 4 + 4 ≤ buf.size := by omega
      rw [hszOut, baWriteU32LE_size, hb1Sz]
      simp only [h4, ↓reduceIte]
      have hget : ∀ k, k < 4 →
          out.get! (pc * 8 + 4 + k) = (baWriteU32LE b1 (pc * 8 + 4) rel).get! (pc * 8 + 4 + k) := by
        intro k hk
        rw [houtEq, resolveLegacyCallsGo_preserves_before _ _ _ _ _ _ rem (pc + 1) _ (pc * 8 + 4 + k) (by omega),
            hpatch]
      have g0 := hget 0 (by omega); simp only [Nat.add_zero] at g0
      have g1 := hget 1 (by omega)
      have g2 := hget 2 (by omega)
      have g3 := hget 3 (by omega)
      rw [g0, g1, g2, g3]
    rw [hreadEq]
    exact baReadU32LE_write_self b1 (pc * 8 + 4) rel (by omega)

#trjitt_verify_axioms bsearchSyscallKeys_sound
#trjitt_verify_axioms bsearchFuncTarget_sound
#trjitt_verify_axioms resolveLegacyCalls_size
#trjitt_verify_axioms resolveLegacyCalls_staticSyscalls_id
#trjitt_verify_axioms resolveLegacyCalls_lddw_slot2_invariant
#trjitt_verify_axioms resolveLegacyCallsGo_preserves_before
#trjitt_verify_axioms resolveLegacyCallsGo_preserves_opcodes
#trjitt_verify_axioms resolveLegacyCallsGo_syscall_precedence
#trjitt_verify_axioms resolveLegacyCallsGo_internal_call

end Trjitt.LegacyRegistry
