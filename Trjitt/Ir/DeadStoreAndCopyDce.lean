import Trjitt.AxiomGate
import Trjitt.ArenaSlabs
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.Passes
import Trjitt.Ir.MacroLiveness
import Trjitt.Ir.FastLiveness
import Trjitt.Ir.FastFrontend

/-!
# Verified Copy Propagation, Redundant Stack-Store Elimination, & Dead Pure-Def DCE (`Trjitt.Ir.DeadStoreAndCopyDce`)

Three compositional, zero-validator (`0` `*ValidBool`, `0` `Array (Option ...)`, active even when
`hasCallReg = true`) `VerifiedPackedPass packedSemantics.runFuel` compiler passes targeting the
`29.2%` stack-spill / copy traffic in mainnet Solana bytecode:

1. **Pass A (`copyPropPass`):**
   - RPO forward cross-block + diamond-meet (`mkRpoDataflowPass`) register copy propagation backed
     by a flat 16-byte unboxed `CopyTable` (`bytes 0..10` = source reg, `bytes 12..15` = `UInt32`
     active bitmask, `O(1)` 1-word clear `writeU32LE t 12 0`, transitive root compression).
   - Rewrites read-only source operands across `.alu64Reg`, `.alu32Reg`, `.jcc64*`, `.jcc32*`,
     `.ldx`, `.stx`, `.stImm`, `.fastFrameStoreReg`, and `.fastWinStoreReg` (preserving `base`
     on `.fastWinStoreReg` so window guards stay intact!).
2. **Pass B1 (`redundantFrameStoreElimPass`):**
   - Single-pass linear `O(N)` `ExactFlow` pass over one `RC = 1` 128-byte `ArenaSlabs.GenTable`
     (`cap = 16`, `O(1)` `curGen + 1` clear, `0` per-block copies) tracking writable `[r10 + off]`
     `.b8` stack slots satisfying `vm.mem.storeWithCfg p.cfg .b8 (r10 + off) vm[reg] = some vm.mem`.
   - Rewrites redundant same-value `.fastFrameStoreReg .b8 src off` and `.stx .b8 10 src off`
     directly to `.nop 1` (`0` host machine bytes, `0` cycles, exact 1 CU, **lockstep `s2 = s1`
     equality** including identical `vm.mem` even on immediate `.outOfCompute`!).
3. **Pass B2 (`deadDefElimPass`):**
   - Uses `MacroLiveness.computeVerifiedLiveness` (`@[csimp]`-accelerated by `FastLiveness`
     Briggs–Torczon sparse worklist) + `MacroLiveness.LiveRel` to rewrite any 1-slot non-trapping
     pure register-defining op (`.alu64Imm`/`.alu64Reg` with `aop ∉ {.div, .mod, .sdiv, .smod}`,
     `.alu32Imm`/`.alu32Reg` with `aop ∉ {.div, .mod, .sdiv, .smod, .uhmul, .shmul, .hor64}`,
     `.endian`) whose `dst < 10` is dead at `pc + 1` directly to `.nop 1` (`0` host bytes!).
4. **Composed Verified Pipelines:**
   - `deadDefAndStoreElimPass := redundantFrameStoreElimPass >>> deadDefElimPass`
   - `copyPropAndDcePass := copyPropPass >>> deadDefAndStoreElimPass`

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO runtime validators.
-/

namespace Trjitt.Ir.DeadStoreAndCopyDce

open Trjitt.Sbpf
open Trjitt.ArenaSlabs
open Trjitt.Ir
open Trjitt.Ir.FastFrontend
open Trjitt.Backend

/-! ## 1. Pass A: `copyPropPass` (16-Byte Unboxed `CopyTable` via `mkRpoDataflowPass`) -/

@[inline] private def cpMaskBit32 (i : Nat) : UInt32 :=
  (1 : UInt32) <<< i.toUInt32

private theorem cpMaskBit32_getLsbD (i k : Nat) (hi : i < 32) (hk : k < 32) :
    (cpMaskBit32 i).toBitVec.getLsbD k = decide (k = i) := by
  unfold cpMaskBit32
  rw [UInt32.toBitVec_shiftLeft]
  have hi32 : (i.toUInt32.toBitVec % 32#32).toNat = i := by
    rw [BitVec.toNat_umod]
    change (i % 2 ^ 32) % 32 = i
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt hi]
  change ((1 : UInt32).toBitVec <<< (i.toUInt32.toBitVec % 32#32).toNat).getLsbD k = decide (k = i)
  rw [hi32, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < i
  · simp [hk, hlt, show k ≠ i by omega]
  · by_cases heq : k = i
    · subst heq; simp [hk]
    · simp [hk, hlt, heq]; omega

private theorem cpMaskBit32_and_bne_zero_iff (m : UInt32) (i : Nat) (hi : i < 32) :
    ((m &&& cpMaskBit32 i) != 0) = m.toBitVec.getLsbD i := by
  cases hb : m.toBitVec.getLsbD i with
  | false =>
    have h0 : m &&& cpMaskBit32 i = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, cpMaskBit32_getLsbD i k hi hk]
      by_cases he : k = i
      · subst he; simp [hb]
      · simp [he]
    rw [h0]; rfl
  | true =>
    have hne : m &&& cpMaskBit32 i ≠ 0 := fun h0 => by
      have hg := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) h0
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, cpMaskBit32_getLsbD i i hi hi, hb] at hg
      simp at hg
    simp [bne_iff_ne, hne]

private theorem cpMaskBit32_set_self (m : UInt32) (i : Nat) (hi : i < 32) :
    (((m ||| cpMaskBit32 i) &&& cpMaskBit32 i) != 0) = true := by
  rw [cpMaskBit32_and_bne_zero_iff _ i hi, UInt32.toBitVec_or, BitVec.getLsbD_or,
      cpMaskBit32_getLsbD i i hi hi]
  simp

private theorem cpMaskBit32_clear_self (m : UInt32) (i : Nat) (hi : i < 32) :
    (((m &&& ~~~cpMaskBit32 i) &&& cpMaskBit32 i) != 0) = false := by
  have hnot : (~~~cpMaskBit32 i).toBitVec = ~~~(cpMaskBit32 i).toBitVec := rfl
  rw [cpMaskBit32_and_bne_zero_iff _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and,
      hnot, BitVec.getLsbD_not, cpMaskBit32_getLsbD i i hi hi]
  simp

private theorem cpMaskBit32_set_ne (m : UInt32) (i j : Nat) (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    (((m ||| cpMaskBit32 i) &&& cpMaskBit32 j) != 0) = ((m &&& cpMaskBit32 j) != 0) := by
  rw [cpMaskBit32_and_bne_zero_iff _ j hj, cpMaskBit32_and_bne_zero_iff _ j hj,
      UInt32.toBitVec_or, BitVec.getLsbD_or, cpMaskBit32_getLsbD i j hi hj]
  simp [Ne.symm hne]

private theorem cpMaskBit32_clear_ne (m : UInt32) (i j : Nat) (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    (((m &&& ~~~cpMaskBit32 i) &&& cpMaskBit32 j) != 0) = ((m &&& cpMaskBit32 j) != 0) := by
  have hnot : (~~~cpMaskBit32 i).toBitVec = ~~~(cpMaskBit32 i).toBitVec := rfl
  rw [cpMaskBit32_and_bne_zero_iff _ j hj, cpMaskBit32_and_bne_zero_iff _ j hj,
      UInt32.toBitVec_and, BitVec.getLsbD_and, hnot, BitVec.getLsbD_not,
      cpMaskBit32_getLsbD i j hi hj]
  simp [Ne.symm hne, hj]

private theorem readU32LE_set!_disjoint (b : ByteArray) (i off : Nat) (v : UInt8)
    (hdisj : i < off ∨ off + 4 ≤ i) :
    readU32LE (b.set! i v) off = readU32LE b off := by
  unfold readU32LE
  repeat rw [byteArray_get!_set!_ne_pb b i _ v (by omega)]

/-- Unboxed 16-byte register copy table:
    - Bytes `0..10`: source register `src ∈ 0..10` for `r ∈ 0..10` (active iff bit `r` of mask is 1).
    - Bytes `12..15`: `UInt32` active bitmask (cleared in **1 single `writeU32LE` word write**!). -/
abbrev CopyTable := ByteArray

def emptyCopyTable : CopyTable := zeroByteArray 16

/-- Look up the tracked copy source for register `r` (`0..10` on hit, `0xFF` on miss). -/
@[inline] def copyOf (t : CopyTable) (r : Nat) : UInt8 :=
  if r < 11 && 16 ≤ t.size && ((readU32LE t 12 &&& cpMaskBit32 r) != 0) then
    let s := t.get! r
    if s.toNat < 11 then s else 0xFF
  else 0xFF

/-- Resolve register `r` through `CopyTable` (`copyOf` if valid `< 11`, else `r`). -/
@[inline] def copyResolve (t : CopyTable) (r : Reg) : Reg :=
  let c := copyOf t r.toNat
  if c.toNat < 11 then c else r

/-- `O(1)` 1-word clear of `CopyTable`. -/
@[inline] def copyClear (t : CopyTable) : CopyTable :=
  if 16 ≤ t.size then (if readU32LE t 12 == 0 then t else writeU32LE t 12 0) else emptyCopyTable

/-- Set `copyOf[r] := src` (clearing bit `r` if `src.toNat ≥ 11`). -/
@[inline] def copySet (t : CopyTable) (r : Nat) (src : UInt8) : CopyTable :=
  if r < 11 && 16 ≤ t.size then
    let m := readU32LE t 12
    if src.toNat < 11 then
      writeU32LE (t.set! r src) 12 (m ||| cpMaskBit32 r)
    else if (m &&& cpMaskBit32 r) == 0 then t
    else writeU32LE t 12 (m &&& ~~~cpMaskBit32 r)
  else t

private theorem copySet_size (t : CopyTable) (r : Nat) (src : UInt8) :
    (copySet t r src).size = t.size := by
  unfold copySet; split
  · dsimp only; split
    · rw [writeU32LE_size, ByteArray.size_set!]
    · split
      · rfl
      · exact writeU32LE_size _ _ _
  · rfl

private theorem copyClear_size (t : CopyTable) : 16 ≤ (copyClear t).size := by
  unfold copyClear; split
  · split
    · assumption
    · rw [writeU32LE_size]; assumption
  · unfold emptyCopyTable; rw [zeroByteArray_size]; omega

private theorem copyOf_empty (r : Nat) : copyOf emptyCopyTable r = 0xFF := by
  unfold copyOf emptyCopyTable
  rw [readU32LE_zeroByteArray 16 12]
  have hz : ((0 : UInt32) &&& cpMaskBit32 r) = 0 := by apply UInt32.eq_of_toBitVec_eq; simp
  simp [hz]

private theorem copyOf_mask_zero (t : CopyTable) (hm : readU32LE t 12 = 0) (r : Nat) :
    copyOf t r = 0xFF := by
  unfold copyOf; rw [hm]
  have hz : ((0 : UInt32) &&& cpMaskBit32 r) = 0 := by apply UInt32.eq_of_toBitVec_eq; simp
  simp [hz]

private theorem copyOf_clear (t : CopyTable) (r : Nat) : copyOf (copyClear t) r = 0xFF := by
  unfold copyClear; split
  · rename_i hsz
    split
    · rename_i hz; exact copyOf_mask_zero t (beq_iff_eq.mp hz) r
    · exact copyOf_mask_zero _ (readU32LE_writeU32LE_self t 12 0 (by omega)) r
  · exact copyOf_empty r

private theorem copyOf_set_self (t : CopyTable) (r : Nat) (src : UInt8)
    (hr : r < 11) (hsz : 16 ≤ t.size) :
    copyOf (copySet t r src) r = if src.toNat < 11 then src else 0xFF := by
  have hcond : (r < 11 && 16 ≤ t.size) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hr, hsz⟩
  unfold copySet; simp only [hcond, ↓reduceIte]
  by_cases hs : src.toNat < 11
  · simp only [hs, ↓reduceIte]
    unfold copyOf
    have hsz1 : 16 ≤ (writeU32LE (t.set! r src) 12 (readU32LE t 12 ||| cpMaskBit32 r)).size := by
      rw [writeU32LE_size, ByteArray.size_set!]; exact hsz
    have hm1 : readU32LE (writeU32LE (t.set! r src) 12 (readU32LE t 12 ||| cpMaskBit32 r)) 12 =
        readU32LE t 12 ||| cpMaskBit32 r :=
      readU32LE_writeU32LE_self _ 12 _ (by rw [ByteArray.size_set!]; omega)
    rw [hm1, cpMaskBit32_set_self _ r (by omega)]
    simp only [hr, hsz1, decide_true, Bool.and_self, ↓reduceIte]
    have hg : (writeU32LE (t.set! r src) 12 (readU32LE t 12 ||| cpMaskBit32 r)).get! r = src := by
      unfold writeU32LE
      rw [writeBytesLE_get!_out _ 12 r .b4 _ (Or.inl (by omega)),
          byteArray_get!_set!_self_pb t r src (by omega)]
    rw [hg]; simp [hs]
  · simp only [hs, ↓reduceIte]
    by_cases hm0 : ((readU32LE t 12 &&& cpMaskBit32 r) == 0) = true
    · simp only [hm0, ↓reduceIte]
      unfold copyOf
      have hbf : ((readU32LE t 12 &&& cpMaskBit32 r) != 0) = false := by simp [bne, hm0]
      simp [hbf]
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      unfold copyOf
      rw [readU32LE_writeU32LE_self t 12 _ (by omega), cpMaskBit32_clear_self _ r (by omega)]
      simp

private theorem copyOf_set_ne (t : CopyTable) (r1 r2 : Nat) (src : UInt8) (hne : r1 ≠ r2) :
    copyOf (copySet t r1 src) r2 = copyOf t r2 := by
  unfold copySet
  by_cases hcond : (r1 < 11 && 16 ≤ t.size) = true
  · simp only [hcond, ↓reduceIte]
    have hc := (Bool.and_eq_true _ _).mp hcond
    have hr1 : r1 < 11 := decide_eq_true_eq.mp hc.1
    have hsz : 16 ≤ t.size := decide_eq_true_eq.mp hc.2
    by_cases hs : src.toNat < 11
    · simp only [hs, ↓reduceIte]
      unfold copyOf
      by_cases hr2 : r2 < 11
      · rw [writeU32LE_size, ByteArray.size_set!,
            readU32LE_writeU32LE_self _ 12 _ (by rw [ByteArray.size_set!]; omega),
            cpMaskBit32_set_ne _ r1 r2 (by omega) (by omega) hne]
        simp only [hr2, hsz, decide_true, Bool.true_and]
        split
        · unfold writeU32LE
          rw [writeBytesLE_get!_out _ 12 r2 .b4 _ (Or.inl (by omega)),
              byteArray_get!_set!_ne_pb t r1 r2 src hne]
        · rfl
      · simp [hr2]
    · simp only [hs, ↓reduceIte]
      by_cases hm0 : ((readU32LE t 12 &&& cpMaskBit32 r1) == 0) = true
      · simp only [hm0, ↓reduceIte]
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        unfold copyOf
        by_cases hr2 : r2 < 11
        · rw [writeU32LE_size, readU32LE_writeU32LE_self t 12 _ (by omega),
              cpMaskBit32_clear_ne _ r1 r2 (by omega) (by omega) hne]
          simp only [hr2, hsz, decide_true, Bool.true_and]
          split
          · unfold writeU32LE
            rw [writeBytesLE_get!_out t 12 r2 .b4 _ (Or.inl (by omega))]
          · rfl
        · simp [hr2]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private def copyKillLoop (dst : Reg) : Nat → CopyTable → CopyTable
  | 0, t => t
  | k + 1, t =>
    let c := copyOf t k
    let t' := if k == dst.toNat || (c.toNat < 11 && c == dst) then copySet t k 0xFF else t
    copyKillLoop dst k t'

/-- Kill `dst` and every entry whose tracked source is `dst` (O(1) fast-path when mask is 0). -/
@[inline] def copyKillReg (t : CopyTable) (dst : Reg) : CopyTable :=
  if 16 ≤ t.size && readU32LE t 12 == 0 then t
  else copyKillLoop dst 11 t

private theorem copyKillLoop_size (dst : Reg) :
    ∀ k t, (copyKillLoop dst k t).size = t.size
  | 0, _ => rfl
  | k + 1, t => by
    unfold copyKillLoop; rw [copyKillLoop_size dst k]
    split
    · exact copySet_size _ _ _
    · rfl

private theorem copyKillLoop_copyOf (dst : Reg) :
    ∀ k t r, r < 11 → 16 ≤ t.size →
      let c' := copyOf (copyKillLoop dst k t) r
      if r < k then
        if r = dst.toNat ∨ ((copyOf t r).toNat < 11 ∧ copyOf t r = dst)
        then c' = 0xFF else c' = copyOf t r
      else c' = copyOf t r
  | 0, _, _, _, _ => by simp [copyKillLoop]
  | k + 1, t, r, hr, hsz => by
    unfold copyKillLoop; dsimp only
    let cond := k == dst.toNat || ((copyOf t k).toNat < 11 && copyOf t k == dst)
    let t1 := if cond then copySet t k 0xFF else t
    have hsz1 : 16 ≤ t1.size := by
      dsimp only [t1]; split
      · rw [copySet_size]; exact hsz
      · exact hsz
    have ih := copyKillLoop_copyOf dst k t1 r hr hsz1
    by_cases hlt : r < k
    · have ht1 : copyOf t1 r = copyOf t r := by
        dsimp only [t1]; split
        · exact copyOf_set_ne t k r 0xFF (by omega)
        · rfl
      simp only [show r < k + 1 by omega, ↓reduceIte]
      simp only [hlt, ht1, ↓reduceIte] at ih; exact ih
    · by_cases heq : r = k
      · subst heq
        simp only [show r < r + 1 by omega, ↓reduceIte]
        simp only [show ¬ (r < r) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hc : r = dst.toNat ∨ ((copyOf t r).toNat < 11 ∧ copyOf t r = dst)
        · have hcB : cond = true := by
            simp only [cond, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
            exact hc
          simp only [hc, ↓reduceIte, t1, hcB]
          rw [copyOf_set_self t r 0xFF hr hsz]; decide
        · have hcB : cond = false := by
            cases hcb : cond with
            | false => rfl
            | true =>
              simp only [cond, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hcb
              exact absurd hcb hc
          simp only [hc, ↓reduceIte, t1, hcB, Bool.false_eq_true]
      · have ht1 : copyOf t1 r = copyOf t r := by
          dsimp only [t1]; split
          · exact copyOf_set_ne t k r 0xFF (by omega)
          · rfl
        simp only [show ¬ (r < k + 1) by omega, ↓reduceIte]
        simp only [hlt, ht1, ↓reduceIte] at ih; exact ih

private def copyMeetLoop (t1 t2 : CopyTable) : Nat → CopyTable → CopyTable
  | 0, acc => acc
  | k + 1, acc =>
    let c1 := copyOf t1 k
    let acc' := if c1.toNat < 11 && c1 == copyOf t2 k then copySet acc k c1 else acc
    copyMeetLoop t1 t2 k acc'

/-- Diamond intersection of two `CopyTable`s (`predCount == 2`). -/
def copyMeet (t1 t2 : CopyTable) : CopyTable :=
  if 16 ≤ t1.size && 16 ≤ t2.size && (readU32LE t1 12 &&& readU32LE t2 12) == 0 then
    emptyCopyTable
  else
    copyMeetLoop t1 t2 11 emptyCopyTable

private theorem copyMeetLoop_size (t1 t2 : CopyTable) :
    ∀ k acc, 16 ≤ acc.size → 16 ≤ (copyMeetLoop t1 t2 k acc).size
  | 0, _, h => h
  | k + 1, acc, h => by
    unfold copyMeetLoop; apply copyMeetLoop_size t1 t2 k
    split
    · rw [copySet_size]; exact h
    · exact h

private theorem copyMeetLoop_copyOf (t1 t2 : CopyTable) :
    ∀ k acc r, r < 11 → 16 ≤ acc.size →
      (r < k → copyOf (copyMeetLoop t1 t2 k acc) r =
        if (copyOf t1 r).toNat < 11 ∧ copyOf t1 r = copyOf t2 r then copyOf t1 r else copyOf acc r) ∧
      (k ≤ r → copyOf (copyMeetLoop t1 t2 k acc) r = copyOf acc r)
  | 0, _, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | k + 1, acc, r, hr, hsz => by
    unfold copyMeetLoop; dsimp only
    let cond := (copyOf t1 k).toNat < 11 && copyOf t1 k == copyOf t2 k
    let acc1 := if cond then copySet acc k (copyOf t1 k) else acc
    have hsz1 : 16 ≤ acc1.size := by
      dsimp only [acc1]; split
      · rw [copySet_size]; exact hsz
      · exact hsz
    have ih := copyMeetLoop_copyOf t1 t2 k acc1 r hr hsz1
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · by_cases hrk : r < k
      · rw [ih.1 hrk]
        have ha1 : copyOf acc1 r = copyOf acc r := by
          dsimp only [acc1]; split
          · exact copyOf_set_ne acc k r _ (by omega)
          · rfl
        rw [ha1]
      · have heq : r = k := by omega
        subst heq
        rw [ih.2 (Nat.le_refl r)]
        dsimp only [acc1]
        by_cases hc : (copyOf t1 r).toNat < 11 ∧ copyOf t1 r = copyOf t2 r
        · have hcB : cond = true := by
            simp only [cond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hc
          rw [hcB]
          simp only [↓reduceIte]
          rw [copyOf_set_self acc r (copyOf t1 r) hr hsz]
          split
          · rfl
          · exact absurd hc.1 ‹_›
        · have hcB : cond = false := by
            cases hcb : cond with
            | false => rfl
            | true =>
              simp only [cond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcb
              exact absurd hcb hc
          simp only [hc, ↓reduceIte, hcB, Bool.false_eq_true]
    · rw [ih.2 (by omega)]
      dsimp only [acc1]; split
      · exact copyOf_set_ne acc k r _ (by omega)
      · rfl

/-- Exact semantic invariant of `CopyTable` on `VmState`. -/
def copyHolds (_ : PackedIrProg) (t : CopyTable) (vm : VmState) : Prop :=
  16 ≤ t.size ∧
  ∀ r : Nat, r < 11 →
    let c := copyOf t r
    c.toNat < 11 → vm.getReg r.toUInt8 = vm.getReg c

private theorem copyHolds_empty (p : PackedIrProg) (vm : VmState) :
    copyHolds p emptyCopyTable vm :=
  ⟨by unfold emptyCopyTable; rw [zeroByteArray_size]; omega,
   fun r _ hc => by rw [copyOf_empty r] at hc; exact absurd hc (by decide)⟩

private theorem copyHolds_clear (p : PackedIrProg) (t : CopyTable) (vm : VmState) :
    copyHolds p (copyClear t) vm :=
  ⟨copyClear_size t, fun r _ hc => by rw [copyOf_clear t r] at hc; exact absurd hc (by decide)⟩

private theorem copyHolds_sameRegs (p : PackedIrProg) (t : CopyTable) (vm1 vm2 : VmState)
    (hregs : vm2.regs = vm1.regs) (h : copyHolds p t vm1) :
    copyHolds p t vm2 := by
  refine ⟨h.1, fun r hr hc => ?_⟩
  have hg : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hregs]
  rw [hg, hg]; exact h.2 r hr hc

private theorem copyHolds_resolve {p : PackedIrProg} {t : CopyTable} {vm : VmState}
    (h : copyHolds p t vm) (r : Reg) :
    vm.getReg (copyResolve t r) = vm.getReg r := by
  unfold copyResolve
  by_cases hc : (copyOf t r.toNat).toNat < 11
  · simp only [hc, ↓reduceIte]
    have hrLt : r.toNat < 11 := by
      unfold copyOf at hc
      split at hc
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.1
      · exact absurd hc (by decide)
    have h2 := h.2 r.toNat hrLt hc
    have hrEq : r.toNat.toUInt8 = r := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change r.toNat % 256 = r.toNat; exact Nat.mod_eq_of_lt (by omega)
    rw [hrEq] at h2
    exact h2.symm
  · simp only [hc, ↓reduceIte]

private theorem copyHolds_setReg_kill (p : PackedIrProg) (t : CopyTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (h : copyHolds p t vm) :
    copyHolds p (copyKillReg t dst) (vm.setReg dst v) := by
  unfold copyKillReg
  by_cases hm0 : (16 ≤ t.size && readU32LE t 12 == 0) = true
  · simp only [hm0, ↓reduceIte]
    have hz : readU32LE t 12 = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hm0).2
    exact ⟨h.1, fun r _ hc => by rw [copyOf_mask_zero t hz r] at hc; exact absurd hc (by decide)⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [copyKillLoop_size]; exact h.1, fun r hr hc => ?_⟩
    have hk := copyKillLoop_copyOf dst 11 t r hr h.1
    simp only [hr, ↓reduceIte] at hk
    by_cases hkill : r = dst.toNat ∨ ((copyOf t r).toNat < 11 ∧ copyOf t r = dst)
    · simp only [hkill, ↓reduceIte] at hk
      rw [hk] at hc; exact absurd hc (by decide)
    · simp only [hkill, ↓reduceIte] at hk
      rw [hk] at hc ⊢
      have hneR : r.toUInt8 ≠ dst := fun heq => hkill (Or.inl (by
        have h1 : r.toUInt8.toNat = r := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show r < 256 by omega)]
        rw [← h1, heq]))
      have hneC : copyOf t r ≠ dst := fun heq => hkill (Or.inr ⟨hc, heq⟩)
      rw [vmState_getReg_setReg_ne vm dst r.toUInt8 v hneR,
          vmState_getReg_setReg_ne vm dst (copyOf t r) v hneC]
      exact h.2 r hr hc

/-- Forward abstract transfer for `copyPropPass` (root-compressing `mov64`, `O(1)` clear). -/
def copyTransferOp (_ : PackedIrProg) (t : CopyTable) (op : IrOpView) : CopyTable :=
  match op with
  | .alu64Reg .mov dst src =>
    if dst == src then t
    else if dst.toNat < 11 && src.toNat < 11 then
      let c := copyOf t src.toNat
      let root := if c.toNat < 11 && c != dst then c else src
      copySet (copyKillReg t dst) dst.toNat root
    else copyKillReg t dst
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    copyKillReg t dst
  | .frameBump _ =>
    copyKillReg t 10
  | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => t
  | .callImm _ | .callSyscall _ | .callReg _ | .exit | .empty | .macroOp _ _ _ _ _ _ _ _ _ _ =>
    copyClear t

/-- Single-slot copy-propagating operand rewriter across ALU, branches, loads, and stores. -/
def copyRewriteOp (_ : PackedIrProg) (t : CopyTable) (op : IrOpView) : IrOpView :=
  match op with
  | .alu64Reg aop dst src => .alu64Reg aop dst (copyResolve t src)
  | .alu32Reg aop dst src => .alu32Reg aop dst (copyResolve t src)
  | .jcc64Imm c dst off imm => .jcc64Imm c (copyResolve t dst) off imm
  | .jcc64Reg c dst src off => .jcc64Reg c (copyResolve t dst) (copyResolve t src) off
  | .jcc32Imm c dst off imm => .jcc32Imm c (copyResolve t dst) off imm
  | .jcc32Reg c dst src off => .jcc32Reg c (copyResolve t dst) (copyResolve t src) off
  | .ldx w dst src off => .ldx w dst (copyResolve t src) off
  | .stx w dst src off => .stx w (copyResolve t dst) (copyResolve t src) off
  | .stImm w dst off imm => .stImm w (copyResolve t dst) off imm
  | .fastFrameStoreReg w src off => .fastFrameStoreReg w (copyResolve t src) off
  | .fastWinStoreReg ws w base src origOff delta =>
    if ws.toNat < 2 then .fastWinStoreReg ws w base (copyResolve t src) origOff delta else op
  | _ => op

private theorem copyRewriteOp_wf (p : PackedIrProg) (t : CopyTable) (op : IrOpView)
    (hne : copyRewriteOp p t op ≠ op) : (copyRewriteOp p t op).WellFormed := by
  cases op with
  | fastWinStoreReg ws w base src origOff delta =>
    dsimp only [copyRewriteOp] at hne ⊢
    by_cases hws : ws.toNat < 2
    · simp only [hws, ↓reduceIte]; exact hws
    · simp only [hws, ↓reduceIte] at hne; exact absurd rfl hne
  | alu64Reg _ _ _ | alu32Reg _ _ _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
  | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
  | fastFrameStoreReg _ _ _ =>
    trivial
  | _ => exact absurd rfl hne

private theorem copyRewriteOp_emp (p : PackedIrProg) (t : CopyTable) (op : IrOpView) :
    (copyRewriteOp p t op == .empty) = (op == .empty) := by
  cases op with
  | fastWinStoreReg ws _ _ _ _ _ => dsimp only [copyRewriteOp]; split <;> rfl
  | _ => rfl

private theorem copyRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : CopyTable) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (hholds : copyHolds p t st.vm) :
    stepOpView p' sys (copyRewriteOp p t (p.getSlot st.vm.pc)) st false =
      stepOpView p sys (p.getSlot st.vm.pc) st false := by
  have hres : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg (copyResolve t r) =
      ({ st.vm with cu := st.vm.cu - 1 }).getReg r := fun r => copyHolds_resolve hholds r
  cases hop : p.getSlot st.vm.pc with
  | alu64Reg _ _ _ | alu32Reg _ _ _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
  | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
  | fastFrameStoreReg _ _ _ =>
    simp only [copyRewriteOp, stepOpView, hhdr.version_eq, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and, hres]
  | fastWinStoreReg ws w base src origOff delta =>
    dsimp only [copyRewriteOp]
    split
    · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and, hres]
    · exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | _ =>
    dsimp only [copyRewriteOp]
    exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun hm => hmprot (by rw [hop]; exact hm))

private theorem copyTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : CopyTable) (st st' : PackedIrState) (hwf : RegsWf st.vm) (hholds : copyHolds p t st.vm)
    (hni : ∀ tgt, p.getSlot st.vm.pc ≠ .callImm tgt) (hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r) (hnx : p.getSlot st.vm.pc ≠ .exit) :
    (stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' →
      copyHolds p (copyTransferOp p t (p.getSlot st.vm.pc)) st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st false = .contSpan e st' sv →
      copyHolds p (copyTransferOp p t (p.getSlot st.vm.pc)) st'.vm) := by
  have hregSelf : ∀ (dst : Reg), (st.vm.setReg dst (st.vm.getReg dst)).regs = st.vm.regs := fun dst => by
    unfold VmState.setReg VmState.getReg; dsimp only
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have h1 : (st.vm.regs.set! dst.toNat st.vm.regs[dst.toNat]!)[i]'hi1 =
          (st.vm.regs.set! dst.toNat st.vm.regs[dst.toNat]!)[i]! := (getElem!_pos _ i hi1).symm
      have h2 : st.vm.regs[i]'hi2 = st.vm.regs[i]! := (getElem!_pos _ i hi2).symm
      rw [h1, h2]
      by_cases he : dst.toNat = i
      · subst he; exact getElem_bang_set_bang_self st.vm.regs dst.toNat _ hi2
      · exact getElem_bang_set_bang_ne st.vm.regs dst.toNat i _ he
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => copyHolds_clear p t _, fun _ _ _ => copyHolds_clear p t _⟩
  | alu64Reg aop dst src =>
    cases aop with
    | mov =>
      simp only [stepOpView, evalAlu64, copyTransferOp]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hds : (dst == src) = true
      · simp only [hds, ↓reduceIte]
        have heq : dst = src := beq_iff_eq.mp hds
        subst heq
        exact copyHolds_sameRegs p t st.vm _ (hregSelf dst) hholds
      · simp only [hds, Bool.false_eq_true, ↓reduceIte]
        have hne : dst ≠ src := fun h => hds (beq_iff_eq.mpr h)
        by_cases hlt2 : (dst.toNat < 11 && src.toNat < 11) = true
        · simp only [hlt2, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt2
          have hkill := copyHolds_setReg_kill p t st.vm dst (st.vm.getReg src) hholds
          let root := if (copyOf t src.toNat).toNat < 11 && copyOf t src.toNat != dst
                      then copyOf t src.toNat else src
          have hrootLt : root.toNat < 11 := by
            dsimp only [root]; split
            · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
            · exact hlt2.2
          have hrootNe : root ≠ dst := by
            dsimp only [root]; split
            · rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact hc.2
            · exact hne.symm
          have hrootEq : st.vm.getReg src = st.vm.getReg root := by
            dsimp only [root]; split
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hsrcEq : src.toNat.toUInt8 = src := by
                apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                change src.toNat % 256 = src.toNat; exact Nat.mod_eq_of_lt (by omega)
              have h2 := hholds.2 src.toNat hlt2.2 hc.1
              rwa [hsrcEq] at h2
            · rfl
          have hres : copyHolds p (copySet (copyKillReg t dst) dst.toNat root)
              (st.vm.setReg dst (st.vm.getReg src)) := by
            refine ⟨by rw [copySet_size]; exact hkill.1, fun r hr hc => ?_⟩
            by_cases he : r = dst.toNat
            · subst he
              rw [copyOf_set_self _ dst.toNat root hlt2.1 hkill.1] at hc ⊢
              simp only [hrootLt, ↓reduceIte] at hc ⊢
              have hdstEq : dst.toNat.toUInt8 = dst := by
                apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                change dst.toNat % 256 = dst.toNat; exact Nat.mod_eq_of_lt (by omega)
              rw [hdstEq,
                  vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                  vmState_getReg_setReg_ne st.vm dst root _ hrootNe]
              exact hrootEq
            · rw [copyOf_set_ne _ dst.toNat r root (Ne.symm he)] at hc ⊢
              exact hkill.2 r hr hc
          exact copyHolds_sameRegs p _ _ _ rfl hres
        · simp only [hlt2, Bool.false_eq_true, ↓reduceIte]
          exact copyHolds_sameRegs p _ _ _ rfl (copyHolds_setReg_kill p t st.vm dst _ hholds)
    | _ =>
      simp only [stepOpView, copyTransferOp]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact copyHolds_sameRegs p _ _ _ rfl (copyHolds_setReg_kill p t st.vm dst _ hholds)
  | alu64Imm _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _
  | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, copyTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact copyHolds_sameRegs p _ _ _ rfl (copyHolds_setReg_kill p t st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, copyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact copyHolds_sameRegs p _ _ _ rfl (copyHolds_setReg_kill p t st.vm dst _ hholds)
  | frameBump _ =>
    simp only [stepOpView, copyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact copyHolds_sameRegs p _ _ _ rfl (copyHolds_setReg_kill p t st.vm 10 _ hholds)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, copyTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact copyHolds_sameRegs p t st.vm _ rfl hholds
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, copyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact copyHolds_sameRegs p t st.vm _ rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, copyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact copyHolds_sameRegs p t st.vm _ rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, copyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact copyHolds_sameRegs p t st.vm _ rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact copyHolds_sameRegs p t st.vm _ rfl hholds
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView, copyTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    exact copyHolds_sameRegs p t st.vm _ rfl hholds

/-- `RpoDataflowSpec` instance for `copyPropPass`. -/
def copyPropSpec : RpoDataflowSpec where
  name           := "copyProp"
  State          := CopyTable
  empty          := emptyCopyTable
  holds          := copyHolds
  holds_empty    := copyHolds_empty
  meet           := copyMeet
  meet_left      := fun p t1 t2 vm h1 => by
    unfold copyMeet; split
    · exact copyHolds_empty p vm
    · refine ⟨copyMeetLoop_size t1 t2 11 emptyCopyTable (by unfold emptyCopyTable; rw [zeroByteArray_size]; omega),
              fun r hr hc => ?_⟩
      have hm := (copyMeetLoop_copyOf t1 t2 11 emptyCopyTable r hr
        (by unfold emptyCopyTable; rw [zeroByteArray_size]; omega)).1 hr
      rw [hm] at hc ⊢
      by_cases hweq : (copyOf t1 r).toNat < 11 ∧ copyOf t1 r = copyOf t2 r
      · split
        · exact h1.2 r hr hweq.1
        · exact absurd hweq ‹_›
      · simp only [hweq, ↓reduceIte] at hc
        rw [copyOf_empty r] at hc; exact absurd hc (by decide)
  meet_right     := fun p t1 t2 vm h2 => by
    unfold copyMeet; split
    · exact copyHolds_empty p vm
    · refine ⟨copyMeetLoop_size t1 t2 11 emptyCopyTable (by unfold emptyCopyTable; rw [zeroByteArray_size]; omega),
              fun r hr hc => ?_⟩
      have hm := (copyMeetLoop_copyOf t1 t2 11 emptyCopyTable r hr
        (by unfold emptyCopyTable; rw [zeroByteArray_size]; omega)).1 hr
      rw [hm] at hc ⊢
      by_cases hweq : (copyOf t1 r).toNat < 11 ∧ copyOf t1 r = copyOf t2 r
      · split
        · rw [hweq.2]; exact h2.2 r hr (by rw [← hweq.2]; exact hweq.1)
        · exact absurd hweq ‹_›
      · simp only [hweq, ↓reduceIte] at hc
        rw [copyOf_empty r] at hc; exact absurd hc (by decide)
  rewriteOp      := copyRewriteOp
  rewrite_wf     := copyRewriteOp_wf
  rewrite_emp    := copyRewriteOp_emp
  rewrite_step   := copyRewriteOp_step
  transferOp     := copyTransferOp
  transfer_sound := copyTransferOp_sound

/-- **Pass A (`copyPropPass`):** Universal zero-validator RPO cross-block + diamond-meet
    register copy propagation pass (16-byte unboxed `CopyTable`, active with `hasCallReg`). -/
def copyPropPass : VerifiedPackedPass packedSemantics.runFuel :=
  mkRpoDataflowPass copyPropSpec

theorem copyPropPass_numSlots_eq (p : PackedIrProg) :
    (copyPropPass.run p).numSlots = p.numSlots :=
  mkRpoDataflowPass_numSlots_eq copyPropSpec p

/-! ## 2. Exact `GuestMem` Self-Store Idempotence & Disjoint-`r10` Store Preservation Laws -/

private theorem byteArray_ext_eq {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i < a.size, a.get! i = b.get! i) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · exact hsz
      · intro i hi1 hi2
        have h1 : da[i]'hi1 = da[i]! := (getElem!_pos da i hi1).symm
        have h2 : db[i]'hi2 = db[i]! := (getElem!_pos db i hi2).symm
        rw [h1, h2]; exact hget i hi1

private theorem u8_toUInt32_lsb_dce (x : UInt8) (k : Nat) :
    x.toUInt32.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  have h : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt32.toNat = x.toNat % 2 ^ 32
    rw [UInt8.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hk : k < 8
  · simp [hk, show k < 32 by omega]
  · simp [hk, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

private theorem u32_shl_lsb_dce (x s : UInt32) (hs : s.toNat < 32) (k : Nat) (hk : k < 32) :
    (x <<< s).toBitVec.getLsbD k = (decide (s.toNat ≤ k) && x.toBitVec.getLsbD (k - s.toNat)) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD k = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < s.toNat
  · simp [hk, hlt, show ¬ (s.toNat ≤ k) by omega]
  · simp [hk, hlt, show s.toNat ≤ k by omega]

private theorem u32_toUInt64_lsb_dce (x : UInt32) (k : Nat) :
    x.toUInt64.toBitVec.getLsbD k = (decide (k < 32) && x.toBitVec.getLsbD k) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hk : k < 32
  · simp [hk, show k < 64 by omega]
  · simp [hk, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

private theorem u64_shl32_lsb_dce (x : UInt64) (k : Nat) (hk : k < 64) :
    (x <<< 32).toBitVec.getLsbD k = (decide (32 ≤ k) && x.toBitVec.getLsbD (k - 32)) := by
  have hm : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD k = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < 32
  · simp [hk, hlt, show ¬ (32 ≤ k) by omega]
  · simp [hk, hlt, show 32 ≤ k by omega]

private theorem readU32LE_lsb_dce (b : ByteArray) (off k : Nat) (hk : k < 32) :
    (readU32LE b off).toBitVec.getLsbD k =
      if k < 8 then (b.get! off).toBitVec.getLsbD k
      else if k < 16 then (b.get! (off + 1)).toBitVec.getLsbD (k - 8)
      else if k < 24 then (b.get! (off + 2)).toBitVec.getLsbD (k - 16)
      else (b.get! (off + 3)).toBitVec.getLsbD (k - 24) := by
  unfold readU32LE
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [u32_shl_lsb_dce _ 8 (by decide) k hk,
      u32_shl_lsb_dce _ 16 (by decide) k hk,
      u32_shl_lsb_dce _ 24 (by decide) k hk,
      u8_toUInt32_lsb_dce, u8_toUInt32_lsb_dce, u8_toUInt32_lsb_dce, u8_toUInt32_lsb_dce]
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  simp only [h8, h16, h24]
  by_cases h1 : k < 8
  · simp [h1, show ¬ (8 ≤ k) by omega, show ¬ (16 ≤ k) by omega, show ¬ (24 ≤ k) by omega]
  · by_cases h2 : k < 16
    · simp [h1, h2, show 8 ≤ k by omega, show k - 8 < 8 by omega,
            show ¬ (16 ≤ k) by omega, show ¬ (24 ≤ k) by omega]
    · by_cases h3 : k < 24
      · simp [h1, h2, h3, show ¬ (k - 8 < 8) by omega, show 16 ≤ k by omega,
              show k - 16 < 8 by omega, show ¬ (24 ≤ k) by omega]
      · simp [h1, h2, h3, show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega,
              show 24 ≤ k by omega, show k - 24 < 8 by omega]

private theorem readU64LE_eq_bytes_dce {a b : ByteArray} {off : Nat}
    (h : readU64LE a off = readU64LE b off) :
    ∀ d < 8, a.get! (off + d) = b.get! (off + d) := by
  have h32 : ∀ (x y : ByteArray) (p : Nat), readU32LE x p = readU32LE y p →
      ∀ d < 4, x.get! (p + d) = y.get! (p + d) := fun x y p heq d hd => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (8 * d + bit)) heq
    rw [readU32LE_lsb_dce x p (8 * d + bit) (by omega),
        readU32LE_lsb_dce y p (8 * d + bit) (by omega)] at h1
    have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd4 with rfl | rfl | rfl | rfl
    · simpa [show bit < 8 by omega] using h1
    · simpa [show ¬ (8 + bit < 8) by omega, show 8 + bit < 16 by omega, show 8 + bit - 8 = bit by omega] using h1
    · simpa [show ¬ (16 + bit < 8) by omega, show ¬ (16 + bit < 16) by omega,
             show 16 + bit < 24 by omega, show 16 + bit - 16 = bit by omega] using h1
    · simpa [show ¬ (24 + bit < 8) by omega, show ¬ (24 + bit < 16) by omega,
             show ¬ (24 + bit < 24) by omega, show 24 + bit - 24 = bit by omega] using h1
  have hlo : readU32LE a off = readU32LE b off := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD k) h
    unfold readU64LE at h1
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl32_lsb_dce _ k (by omega),
               u32_toUInt64_lsb_dce] at h1
    simpa [hk, show ¬ (32 ≤ k) by omega] using h1
  have hhi : readU32LE a (off + 4) = readU32LE b (off + 4) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD (32 + k)) h
    unfold readU64LE at h1
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl32_lsb_dce _ (32 + k) (by omega),
               u32_toUInt64_lsb_dce] at h1
    simpa [show ¬ (32 + k < 32) by omega, show 32 ≤ 32 + k by omega,
           show 32 + k - 32 = k by omega, hk] using h1
  intro d hd
  by_cases hlt4 : d < 4
  · exact h32 a b off hlo d hlt4
  · have hadd : off + 4 + (d - 4) = off + d := by omega
    have := h32 a b (off + 4) hhi (d - 4) (by omega)
    rwa [hadd] at this

/-- Writing back the exact `readU64LE b off` already in `b` is a literal identity (`= b`). -/
theorem writeBytesLE_b8_readU64LE_self (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    writeBytesLE b off .b8 (readU64LE b off) = b := by
  apply byteArray_ext_eq (writeBytesLE_size b off .b8 _)
  intro i hi
  rw [writeBytesLE_size] at hi
  by_cases hin : off ≤ i ∧ i < off + 8
  · have hru : readU64LE (writeBytesLE b off .b8 (readU64LE b off)) off = readU64LE b off :=
      readU64LE_writeU64LE_self b off (readU64LE b off) h
    have hb := readU64LE_eq_bytes_dce hru (i - off) (by omega)
    rwa [show off + (i - off) = i by omega] at hb
  · exact writeBytesLE_get!_out b off i .b8 (readU64LE b off) (by
      have h8 : MemWidth.b8.bytes.toNat = 8 := rfl; omega)

private theorem offsetOf_le_size_dce {r : MemRegion} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) : off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h; split at h
    · injection h with h; subst h; assumption
    · cases h
  · cases h

private theorem offsetOfGapped_le_size_dce {r : MemRegion} {frameSz : Nat} {vaddr len : UInt64}
    {off : Nat} (h : r.offsetOfGapped frameSz vaddr len = some off) :
    off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOfGapped at h
  split at h
  · exact offsetOf_le_size_dce h
  · split at h
    · dsimp only at h; split at h
      · cases h
      · split at h
        · injection h with h; subst h; assumption
        · cases h
    · cases h

private theorem array_set!_self_eq {α : Type} [Inhabited α] (a : Array α) (idx : Nat)
    (h : idx < a.size) : a.set! idx a[idx]! = a := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have h1 : (a.set! idx a[idx]!)[i]'hi1 = (a.set! idx a[idx]!)[i]! := (getElem!_pos _ i hi1).symm
    have h2 : a[i]'hi2 = a[i]! := (getElem!_pos _ i hi2).symm
    rw [h1, h2]
    by_cases he : idx = i
    · subst he; exact getElem_bang_set_bang_self a idx a[idx]! h
    · exact getElem_bang_set_bang_ne a idx i a[idx]! he

private theorem storeExtRegions_b8_eq_self (exts : Array MemRegion) (addr val : UInt64)
    (hwr : ∃ e0, storeExtRegions exts .b8 addr 0 = some e0)
    (hld : loadExtRegions exts .b8 addr = some val) :
    storeExtRegions exts .b8 addr val = some exts := by
  obtain ⟨e0, hwr⟩ := hwr
  unfold storeExtRegions at hwr ⊢
  unfold loadExtRegions at hld
  split at hwr; · cases hwr
  rename_i hne
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hld ⊢
  cases hf : findExtRegionIdx exts addr MemWidth.b8.bytes with
  | none => rw [hf] at hwr; cases hwr
  | some p =>
    rcases p with ⟨idx, off⟩
    simp only [hf] at hwr hld ⊢
    split at hwr
    · rename_i hwrit
      simp only [hwrit, ↓reduceIte]
      have hval := Option.some.inj hld
      subst hval
      have hfb := findExtRegionIdx_bounds hf
      have hle := offsetOf_le_size_dce hfb.2.1
      have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
      have hdata : writeBytesLE exts[idx]!.data off .b8 (readU64LE exts[idx]!.data off) =
          exts[idx]!.data := writeBytesLE_b8_readU64LE_self exts[idx]!.data off (by omega)
      rw [hdata]
      have hrEq : ({ vaddr := exts[idx]!.vaddr, data := exts[idx]!.data, writable := true } : MemRegion) = exts[idx]! := by
        rw [← hwrit]
      rw [hrEq, array_set!_self_eq exts idx hfb.1]
    · cases hwr

/-- **Writable + Matching-Value Store Identity (`guestMem_storeWithCfg_b8_eq_self_of_writable_load`):**
    If `addr` is writable at width `.b8` and `loadWithCfg cfg .b8 addr = some val`, then
    `storeWithCfg cfg .b8 addr val = some m` identically for EVERY `AgaveConfig`! -/
theorem guestMem_storeWithCfg_b8_eq_self_of_writable_load (cfg : AgaveConfig) (m : GuestMem)
    (addr val : UInt64)
    (hwr : ∃ m0, m.storeWithCfg cfg .b8 addr 0 = some m0)
    (hld : m.loadWithCfg cfg .b8 addr = some val) :
    m.storeWithCfg cfg .b8 addr val = some m := by
  obtain ⟨m0, hwr⟩ := hwr
  have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
  unfold GuestMem.storeWithCfg at hwr ⊢
  unfold GuestMem.loadWithCfg at hld
  cases hgap : cfg.enableStackFrameGaps with
  | false =>
    simp only [hgap, Bool.not_false, ↓reduceIte] at hwr hld ⊢
    unfold GuestMem.store at hwr ⊢; unfold GuestMem.load at hld
    cases hs : m.stack.offsetOf addr MemWidth.b8.bytes with
    | some off =>
      simp only [hs] at hwr hld ⊢
      split at hwr
      · rename_i hwrit
        simp only [hwrit, ↓reduceIte]
        have hval := Option.some.inj hld; subst hval
        have hle := offsetOf_le_size_dce hs
        rw [writeBytesLE_b8_readU64LE_self m.stack.data off (by omega)]
        congr 1; rw [← hwrit]
      · cases hwr
    | none =>
      simp only [hs] at hwr hld ⊢
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some off =>
        simp only [hi] at hwr hld ⊢
        split at hwr
        · rename_i hwrit
          simp only [hwrit, ↓reduceIte]
          have hval := Option.some.inj hld; subst hval
          have hle := offsetOf_le_size_dce hi
          rw [writeBytesLE_b8_readU64LE_self m.input.data off (by omega)]
          congr 1; rw [← hwrit]
        · cases hwr
      | none =>
        simp only [hi] at hwr hld ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some off =>
          simp only [hh] at hwr hld ⊢
          split at hwr
          · rename_i hwrit
            simp only [hwrit, ↓reduceIte]
            have hval := Option.some.inj hld; subst hval
            have hle := offsetOf_le_size_dce hh
            rw [writeBytesLE_b8_readU64LE_self m.heap.data off (by omega)]
            congr 1; rw [← hwrit]
          · cases hwr
        | none =>
          simp only [hh] at hwr hld ⊢
          split at hwr; · cases hwr
          rename_i hne
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hld ⊢
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr hld ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr 0 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              have hse := storeExtRegions_b8_eq_self m.extRegions addr val ⟨e0, hex⟩ hld
              rw [hse]
  | true =>
    simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwr hld ⊢
    cases hs : m.stack.offsetOfGapped cfg.stackFrameSize addr MemWidth.b8.bytes with
    | some off =>
      simp only [hs] at hwr hld ⊢
      split at hwr
      · rename_i hwrit
        simp only [hwrit, ↓reduceIte]
        have hval := Option.some.inj hld; subst hval
        have hle := offsetOfGapped_le_size_dce hs
        rw [writeBytesLE_b8_readU64LE_self m.stack.data off (by omega)]
        congr 1; rw [← hwrit]
      · cases hwr
    | none =>
      simp only [hs] at hwr hld ⊢
      split at hwr; · cases hwr
      rename_i hnogap
      simp only [hnogap, Bool.false_eq_true, ↓reduceIte] at hld ⊢
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some off =>
        simp only [hi] at hwr hld ⊢
        split at hwr
        · rename_i hwrit
          simp only [hwrit, ↓reduceIte]
          have hval := Option.some.inj hld; subst hval
          have hle := offsetOf_le_size_dce hi
          rw [writeBytesLE_b8_readU64LE_self m.input.data off (by omega)]
          congr 1; rw [← hwrit]
        · cases hwr
      | none =>
        simp only [hi] at hwr hld ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some off =>
          simp only [hh] at hwr hld ⊢
          split at hwr
          · rename_i hwrit
            simp only [hwrit, ↓reduceIte]
            have hval := Option.some.inj hld; subst hval
            have hle := offsetOf_le_size_dce hh
            rw [writeBytesLE_b8_readU64LE_self m.heap.data off (by omega)]
            congr 1; rw [← hwrit]
          · cases hwr
        | none =>
          simp only [hh] at hwr hld ⊢
          split at hwr; · cases hwr
          rename_i hne
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hld ⊢
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr hld ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr 0 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              have hse := storeExtRegions_b8_eq_self m.extRegions addr val ⟨e0, hex⟩ hld
              rw [hse]

private theorem offsetOfGapped_congr_layout {r1 r2 : MemRegion} {frameSz : Nat} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.offsetOfGapped frameSz vaddr len = r2.offsetOfGapped frameSz vaddr len := by
  unfold MemRegion.offsetOfGapped
  rw [memRegion_offsetOf_congr_layout hv hsz, hv, hsz]

private theorem isStackGapFault_congr_layout {r1 r2 : MemRegion} {cfg : AgaveConfig} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.isStackGapFault cfg vaddr len = r2.isStackGapFault cfg vaddr len := by
  unfold MemRegion.isStackGapFault; rw [hv, hsz]

/-- Writability at `addr` depends ONLY on `ExtMemLayoutEq` (and is independent of the stored value),
    so any succeeding store preserves writability! -/
theorem guestMem_storeWithCfg_writable_of_layout (cfg : AgaveConfig) {m m' : GuestMem}
    (hlay : ExtMemLayoutEq m m') (addr v1 v2 : UInt64)
    (hwr : ∃ m0, m.storeWithCfg cfg .b8 addr v1 = some m0) :
    ∃ m0', m'.storeWithCfg cfg .b8 addr v2 = some m0' := by
  obtain ⟨⟨s1, s2, s3, i1, i2, i3, h1, h2, h3, r1, r2, _⟩, hext⟩ := hlay
  obtain ⟨m0, hwr⟩ := hwr
  have hextStore :
      (∃ e0, storeExtRegions m.extRegions .b8 addr v1 = some e0) →
      ∃ e0', storeExtRegions m'.extRegions .b8 addr v2 = some e0' := fun ⟨e0, he⟩ => by
    unfold storeExtRegions at he ⊢
    have hemp : m.extRegions.isEmpty = m'.extRegions.isEmpty := by simp [Array.isEmpty, hext.1]
    rw [← hemp]
    split at he; · cases he
    rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [← findExtRegionIdx_congr_layout hext addr MemWidth.b8.bytes]
    cases hf : findExtRegionIdx m.extRegions addr MemWidth.b8.bytes with
    | none => simp only [hf] at he; cases he
    | some p =>
      rcases p with ⟨idx, off⟩
      simp only [hf] at he ⊢
      have hfb := findExtRegionIdx_bounds hf
      have hi1 : idx < m.extRegions.size := hfb.1
      have hi2 : idx < m'.extRegions.size := hext.1 ▸ hi1
      have hwrEq : m.extRegions[idx]!.writable = m'.extRegions[idx]!.writable := by
        rw [getElem!_pos _ idx hi1, getElem!_pos _ idx hi2]; exact (hext.2 idx hi1 hi2).2.2
      rw [← hwrEq]
      split at he
      · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases he
  unfold GuestMem.storeWithCfg at hwr ⊢
  cases hgap : cfg.enableStackFrameGaps with
  | false =>
    simp only [hgap, Bool.not_false, ↓reduceIte] at hwr ⊢
    unfold GuestMem.store at hwr ⊢; dsimp only at hwr ⊢
    rw [← memRegion_offsetOf_congr_layout s1 s2, ← s3,
        ← memRegion_offsetOf_congr_layout i1 i2, ← i3,
        ← memRegion_offsetOf_congr_layout h1 h2, ← h3,
        ← memRegion_offsetOf_congr_layout r1 r2]
    cases hs : m.stack.offsetOf addr MemWidth.b8.bytes with
    | some _ =>
      simp only [hs] at hwr ⊢
      split at hwr
      · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases hwr
    | none =>
      simp only [hs] at hwr ⊢
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some _ =>
        simp only [hi] at hwr ⊢
        split at hwr
        · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
        · cases hwr
      | none =>
        simp only [hi] at hwr ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some _ =>
          simp only [hh] at hwr ⊢
          split at hwr
          · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
          · cases hwr
        | none =>
          simp only [hh] at hwr ⊢
          have hemp : m.extRegions.isEmpty = m'.extRegions.isEmpty := by simp [Array.isEmpty, hext.1]
          rw [← hemp]
          split at hwr; · cases hwr
          rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr v1 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              obtain ⟨e0', he'⟩ := hextStore ⟨e0, hex⟩
              simp only [he']; exact ⟨_, rfl⟩
  | true =>
    simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwr ⊢
    rw [← offsetOfGapped_congr_layout s1 s2, ← s3,
        ← isStackGapFault_congr_layout s1 s2,
        ← memRegion_offsetOf_congr_layout i1 i2, ← i3,
        ← memRegion_offsetOf_congr_layout h1 h2, ← h3,
        ← memRegion_offsetOf_congr_layout r1 r2]
    cases hs : m.stack.offsetOfGapped cfg.stackFrameSize addr MemWidth.b8.bytes with
    | some _ =>
      simp only [hs] at hwr ⊢
      split at hwr
      · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases hwr
    | none =>
      simp only [hs] at hwr ⊢
      split at hwr; · cases hwr
      rename_i hnogap; simp only [hnogap, Bool.false_eq_true, ↓reduceIte]
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some _ =>
        simp only [hi] at hwr ⊢
        split at hwr
        · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
        · cases hwr
      | none =>
        simp only [hi] at hwr ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some _ =>
          simp only [hh] at hwr ⊢
          split at hwr
          · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
          · cases hwr
        | none =>
          simp only [hh] at hwr ⊢
          have hemp : m.extRegions.isEmpty = m'.extRegions.isEmpty := by simp [Array.isEmpty, hext.1]
          rw [← hemp]
          split at hwr; · cases hwr
          rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr v1 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              obtain ⟨e0', he'⟩ := hextStore ⟨e0, hex⟩
              simp only [he']; exact ⟨_, rfl⟩

/-- **Universal 8-Byte Store Idempotence (`guestMem_storeWithCfg_b8_idempotent`):**
    After any succeeding `.b8` store `m.storeWithCfg cfg .b8 addr val = some m'`,
    re-storing the exact same value at `addr` succeeds with `some m'` identically! -/
theorem guestMem_storeWithCfg_b8_idempotent (cfg : AgaveConfig) {m m' : GuestMem}
    (addr val : UInt64) (h : m.storeWithCfg cfg .b8 addr val = some m') :
    m'.storeWithCfg cfg .b8 addr val = some m' :=
  guestMem_storeWithCfg_b8_eq_self_of_writable_load cfg m' addr val
    (guestMem_storeWithCfg_writable_of_layout cfg (extMemLayoutEq_guestMem_storeWithCfg h) addr val 0 ⟨m', h⟩)
    (guestMem_loadWithCfg_storeWithCfg_b8_self cfg m m' addr val h)

/-- **Universal Disjoint-`r10` Store-Idempotence Preservation (`guestMem_storeWithCfg_b8_disjoint_r10`):**
    Any non-overlapping `r10`-relative store preserves an existing writable same-value `.b8` slot! -/
theorem guestMem_storeWithCfg_b8_disjoint_r10 (cfg : AgaveConfig)
    {m m' : GuestMem} (r10 : UInt64) (off1 off2 : Int16) (w : MemWidth) (val v1 : UInt64)
    (hself : m.storeWithCfg cfg .b8 (r10 + sextInt64 off1.toInt) v1 = some m)
    (hstore : m.storeWithCfg cfg w (r10 + sextInt64 off2.toInt) val = some m')
    (hdisj : off1.toInt + 8 ≤ off2.toInt ∨ off2.toInt + (w.bytes.toNat : Int) ≤ off1.toInt) :
    m'.storeWithCfg cfg .b8 (r10 + sextInt64 off1.toInt) v1 = some m' :=
  guestMem_storeWithCfg_b8_eq_self_of_writable_load cfg m' _ v1
    (guestMem_storeWithCfg_writable_of_layout cfg (extMemLayoutEq_guestMem_storeWithCfg hstore) _ v1 0 ⟨m, hself⟩)
    (guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg m m' r10 off1 off2 w val v1
      (guestMem_loadWithCfg_storeWithCfg_b8_self cfg m m _ v1 hself) hstore hdisj)

/-! ## 3. Pass B1: `redundantFrameStoreElimPass` (Single-Pass `GenTable` + `ExactFlow` → `.nop 1`) -/

@[inline] private def stSlotValid (w : UInt32) : Bool :=
  let tag := w >>> 16
  1 ≤ tag && tag ≤ 11

@[inline] private def stSlotOff (w : UInt32) : Int16 :=
  Int16.ofUInt16 w.toUInt16

@[inline] private def stSlotReg (w : UInt32) : Reg :=
  ((w >>> 16) - 1).toUInt8

@[inline] private def stSlotPack (off : Int16) (reg : Reg) : UInt32 :=
  off.toUInt16.toUInt32 ||| ((reg.toUInt32 + 1) <<< 16)

@[inline] private def stSlotIdx (off : Int16) : Nat :=
  (off.toUInt16.toNat / 8) % 16

@[inline] private def stSlotLookup (t : GenTable) (off : Int16) : UInt8 :=
  let w := t.lookup (stSlotIdx off)
  if stSlotValid w && stSlotOff w == off then stSlotReg w else 0xFF

private theorem stSlotValid_zero : stSlotValid 0 = false := by decide

private theorem stSlotPack_unpack (off : Int16) (reg : Reg) (hreg : reg.toNat < 11) :
    stSlotValid (stSlotPack off reg) = true ∧
    stSlotOff (stSlotPack off reg) = off ∧
    stSlotReg (stSlotPack off reg) = reg := by
  have hhi : (stSlotPack off reg) >>> 16 = reg.toUInt32 + 1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h16m : ((16 : UInt32).toBitVec % 32#32).toNat = 16 := by decide
    rw [UInt32.toBitVec_shiftRight]
    change ((stSlotPack off reg).toBitVec >>> ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i = _
    rw [h16m, BitVec.getLsbD_ushiftRight]
    unfold stSlotPack
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    have hoffU : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change off.toUInt16.toUInt32.toNat = off.toUInt16.toBitVec.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by omega))).symm
    rw [hoffU, BitVec.getLsbD_setWidth]
    change ((decide (16 + i < 32) && off.toUInt16.toBitVec.getLsbD (16 + i)) ||
      ((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD (16 + i)) = _
    rw [h16m, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_of_ge off.toUInt16.toBitVec (16 + i) (by omega)]
    by_cases hi16 : i < 16
    · simp [show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega, show 16 + i - 16 = i by omega]
    · have hge : (reg.toUInt32 + 1).toBitVec.getLsbD i = false := by
        have hlt16 : (reg.toUInt32 + 1).toBitVec.toNat < 2 ^ 16 := by
          change (reg.toUInt32 + 1).toNat < 2 ^ 16
          rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
          change (reg.toNat + 1) % 2 ^ 32 < 2 ^ 16; omega
        rw [BitVec.getLsbD, Nat.testBit]
        have hpow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : (reg.toUInt32 + 1).toBitVec.toNat >>> i = 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt16 hpow)
        rw [hdiv]; rfl
      rw [hge]; simp [show ¬ (16 + i < 32) by omega]
  have hlo : (stSlotPack off reg).toUInt16 = off.toUInt16 := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hto16 : ∀ x : UInt32, x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := fun x => by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt16 x
    have h16m : ((16 : UInt32).toBitVec % 32#32).toNat = 16 := by decide
    rw [hto16, BitVec.getLsbD_setWidth]
    unfold stSlotPack
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    have hoffU : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change off.toUInt16.toUInt32.toNat = off.toUInt16.toBitVec.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by omega))).symm
    rw [hoffU, BitVec.getLsbD_setWidth]
    change (decide (i < 16) && ((decide (i < 32) && off.toUInt16.toBitVec.getLsbD i) ||
      ((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i)) = _
    rw [h16m, BitVec.getLsbD_shiftLeft]
    simp [hi, show i < 32 by omega]
  have haddNat : (reg.toUInt32 + 1).toNat = reg.toNat + 1 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
    change (reg.toNat + 1) % 2 ^ 32 = reg.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold stSlotValid; rw [hhi]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by change 1 ≤ (reg.toUInt32 + 1).toNat; omega,
           by change (reg.toUInt32 + 1).toNat ≤ 11; omega⟩
  · unfold stSlotOff; rw [hlo]
  · unfold stSlotReg; rw [hhi]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (reg.toUInt32 + 1 - 1).toUInt8.toNat = reg.toNat
    rw [UInt32.toNat_toUInt8, UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat]; omega

private def stSlotKillRegLoop (dst : Reg) : Nat → GenTable → GenTable
  | 0, t => t
  | k + 1, t =>
    let w := t.lookup k
    let t' := if stSlotValid w && stSlotReg w == dst then t.set k 0 else t
    stSlotKillRegLoop dst k t'

@[inline] private def stSlotKillReg (t : GenTable) (dst : Reg) : GenTable :=
  if dst == 10 then t.clear else stSlotKillRegLoop dst 16 t

private def stSlotKillOverlapLoop (storeOff : Int16) (storeBytes : Int) : Nat → GenTable → GenTable
  | 0, t => t
  | k + 1, t =>
    let w := t.lookup k
    let t' :=
      if stSlotValid w then
        let off1 := (stSlotOff w).toInt
        if off1 + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ off1 then t
        else t.set k 0
      else t
    stSlotKillOverlapLoop storeOff storeBytes k t'

@[inline] private def stSlotKillOverlap (t : GenTable) (storeOff : Int16) (w : MemWidth) : GenTable :=
  stSlotKillOverlapLoop storeOff (w.bytes.toNat : Int) 16 t

private theorem stSlotKillRegLoop_cap (dst : Reg) :
    ∀ k (t : GenTable), (stSlotKillRegLoop dst k t).cap = t.cap
  | 0, _ => rfl
  | k + 1, t => by
    unfold stSlotKillRegLoop; rw [stSlotKillRegLoop_cap]; split <;> simp

private theorem stSlotKillRegLoop_lookup (dst : Reg) :
    ∀ k (t : GenTable) (i : Nat), i < 16 → t.cap = 16 →
      let w' := (stSlotKillRegLoop dst k t).lookup i
      if i < k then
        if stSlotValid (t.lookup i) = true ∧ stSlotReg (t.lookup i) = dst
        then w' = 0 else w' = t.lookup i
      else w' = t.lookup i
  | 0, _, _, _, _ => by simp [stSlotKillRegLoop]
  | k + 1, t, i, hi, hcap => by
    unfold stSlotKillRegLoop; dsimp only
    let cond := stSlotValid (t.lookup k) && stSlotReg (t.lookup k) == dst
    let t1 := if cond then t.set k 0 else t
    have hcap1 : t1.cap = 16 := by dsimp only [t1]; split <;> simp [hcap]
    have ih := stSlotKillRegLoop_lookup dst k t1 i hi hcap1
    by_cases hlt : i < k
    · have ht1 : t1.lookup i = t.lookup i := by
        dsimp only [t1]; split
        · exact GenTable.lookup_set_ne t k i 0 (by omega)
        · rfl
      simp only [show i < k + 1 by omega, ↓reduceIte]
      simp only [hlt, ht1, ↓reduceIte] at ih; exact ih
    · by_cases heq : i = k
      · subst i
        simp only [show k < k + 1 by omega, ↓reduceIte]
        simp only [show ¬ (k < k) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hc : stSlotValid (t.lookup k) = true ∧ stSlotReg (t.lookup k) = dst
        · have hcB : cond = true := by simp only [cond, Bool.and_eq_true, beq_iff_eq]; exact hc
          simp only [hc, ↓reduceIte, t1, hcB]
          exact GenTable.lookup_set_self t k 0 (by omega)
        · have hcB : cond = false := by
            cases hcb : cond with
            | false => rfl
            | true => simp only [cond, Bool.and_eq_true, beq_iff_eq] at hcb; exact absurd hcb hc
          simp only [hc, ↓reduceIte, t1, hcB, Bool.false_eq_true]
      · have ht1 : t1.lookup i = t.lookup i := by
          dsimp only [t1]; split
          · exact GenTable.lookup_set_ne t k i 0 (by omega)
          · rfl
        simp only [show ¬ (i < k + 1) by omega, ↓reduceIte]
        simp only [hlt, ht1, ↓reduceIte] at ih; exact ih

private theorem stSlotKillOverlapLoop_cap (storeOff : Int16) (storeBytes : Int) :
    ∀ k (t : GenTable), (stSlotKillOverlapLoop storeOff storeBytes k t).cap = t.cap
  | 0, _ => rfl
  | k + 1, t => by
    unfold stSlotKillOverlapLoop; rw [stSlotKillOverlapLoop_cap]; dsimp only
    split
    · split <;> simp
    · rfl

private theorem stSlotKillOverlapLoop_lookup (storeOff : Int16) (storeBytes : Int) :
    ∀ k (t : GenTable) (i : Nat), i < 16 → t.cap = 16 →
      let w' := (stSlotKillOverlapLoop storeOff storeBytes k t).lookup i
      if i < k then
        if stSlotValid (t.lookup i) = true ∧
           ¬ ((stSlotOff (t.lookup i)).toInt + 8 ≤ storeOff.toInt ∨
              storeOff.toInt + storeBytes ≤ (stSlotOff (t.lookup i)).toInt)
        then w' = 0 else w' = t.lookup i
      else w' = t.lookup i
  | 0, _, _, _, _ => by simp [stSlotKillOverlapLoop]
  | k + 1, t, i, hi, hcap => by
    unfold stSlotKillOverlapLoop; dsimp only
    let wk := t.lookup k
    let disjK := ((stSlotOff wk).toInt + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ (stSlotOff wk).toInt)
    let t1 := if stSlotValid wk then (if disjK then t else t.set k 0) else t
    have hcap1 : t1.cap = 16 := by
      dsimp only [t1]
      split
      · split <;> simp [hcap]
      · exact hcap
    have ih := stSlotKillOverlapLoop_lookup storeOff storeBytes k t1 i hi hcap1
    by_cases hlt : i < k
    · have ht1 : t1.lookup i = t.lookup i := by
        dsimp only [t1]; split
        · split
          · rfl
          · exact GenTable.lookup_set_ne t k i 0 (by omega)
        · rfl
      simp only [show i < k + 1 by omega, ↓reduceIte]
      simp only [hlt, ht1, ↓reduceIte] at ih; exact ih
    · by_cases heq : i = k
      · subst i
        simp only [show k < k + 1 by omega, ↓reduceIte]
        simp only [show ¬ (k < k) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hv : stSlotValid (t.lookup k) = true
        · by_cases hd : (stSlotOff (t.lookup k)).toInt + 8 ≤ storeOff.toInt ∨
              storeOff.toInt + storeBytes ≤ (stSlotOff (t.lookup k)).toInt
          · have hdB : disjK = true := by simp only [disjK, wk, Bool.or_eq_true, decide_eq_true_eq]; exact hd
            simp only [hv, hd, not_true_eq_false, and_false, ↓reduceIte, t1, wk, hdB]
          · have hdB : disjK = false := by
              cases hdb : disjK with
              | false => rfl
              | true => simp only [disjK, wk, Bool.or_eq_true, decide_eq_true_eq] at hdb; exact absurd hdb hd
            simp only [hv, hd, not_false_eq_true, and_self, ↓reduceIte, t1, wk, hdB, Bool.false_eq_true]
            exact GenTable.lookup_set_self t k 0 (by omega)
        · simp only [hv, false_and, ↓reduceIte, t1, wk, Bool.false_eq_true]
      · have ht1 : t1.lookup i = t.lookup i := by
          dsimp only [t1]; split
          · split
            · rfl
            · exact GenTable.lookup_set_ne t k i 0 (by omega)
          · rfl
        simp only [show ¬ (i < k + 1) by omega, ↓reduceIte]
        simp only [hlt, ht1, ↓reduceIte] at ih; exact ih

/-- Exact semantic invariant of `GenTable` for redundant writable-frame-store elimination:
    every cached `(off, reg)` satisfies `storeWithCfg .b8 (r10 + off) vm[reg] = some vm.mem`
    (so rewriting a redundant store to `.nop 1` preserves `vm.mem` lockstep at EVERY step!). -/
def storeCacheHolds (p : PackedIrProg) (t : GenTable) (vm : VmState) : Prop :=
  t.cap = 16 ∧
  ∀ i < 16,
    let w := t.lookup i
    stSlotValid w = true →
      vm.mem.storeWithCfg p.cfg .b8 (vm.getReg 10 + sextInt64 (stSlotOff w).toInt)
        (vm.getReg (stSlotReg w)) = some vm.mem

private theorem storeCacheHolds_empty (p : PackedIrProg) (vm : VmState) :
    storeCacheHolds p (GenTable.empty 16) vm :=
  ⟨rfl, fun i _ hv => by rw [GenTable.lookup_empty 16 i, stSlotValid_zero] at hv; cases hv⟩

private theorem storeCacheHolds_clear (p : PackedIrProg) (t : GenTable) (hcap : t.cap = 16)
    (vm : VmState) : storeCacheHolds p t.clear vm :=
  ⟨by rw [GenTable.clear_cap, hcap],
   fun i _ hv => by rw [GenTable.lookup_clear t i, stSlotValid_zero] at hv; cases hv⟩

private theorem storeCacheHolds_sameMemRegs (p : PackedIrProg) (t : GenTable) (vm1 vm2 : VmState)
    (hm : vm2.mem = vm1.mem) (hr : vm2.regs = vm1.regs) (h : storeCacheHolds p t vm1) :
    storeCacheHolds p t vm2 := by
  refine ⟨h.1, fun i hi hv => ?_⟩
  have hg : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hr]
  rw [hm, hg, hg]; exact h.2 i hi hv

private theorem storeCacheHolds_setReg_kill (p : PackedIrProg) (t : GenTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (h : storeCacheHolds p t vm) :
    storeCacheHolds p (stSlotKillReg t dst) (vm.setReg dst v) := by
  unfold stSlotKillReg
  by_cases h10 : (dst == 10) = true
  · simp only [h10, ↓reduceIte]; exact storeCacheHolds_clear p t h.1 _
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    have hne10 : dst ≠ 10 := fun hEq => h10 (beq_iff_eq.mpr hEq)
    refine ⟨by rw [stSlotKillRegLoop_cap]; exact h.1, fun i hi hv => ?_⟩
    have hk := stSlotKillRegLoop_lookup dst 16 t i hi h.1
    simp only [hi, ↓reduceIte] at hk
    by_cases hkill : stSlotValid (t.lookup i) = true ∧ stSlotReg (t.lookup i) = dst
    · simp only [hkill] at hk
      rw [hk, stSlotValid_zero] at hv; cases hv
    · simp only [hkill, ↓reduceIte] at hk
      rw [hk] at hv ⊢
      have hneReg : stSlotReg (t.lookup i) ≠ dst := fun heq => hkill ⟨hv, heq⟩
      rw [vmState_getReg_setReg_ne vm dst 10 v hne10.symm, vmState_getReg_setReg_ne vm dst _ v hneReg]
      exact h.2 i hi hv

private theorem storeCacheHolds_r10_store_disjoint (p : PackedIrProg) (t : GenTable) (vm : VmState)
    (mem' : GuestMem) (w : MemWidth) (off : Int16) (val : UInt64)
    (hstore : vm.mem.storeWithCfg p.cfg w (vm.getReg 10 + sextInt64 off.toInt) val = some mem')
    (h : storeCacheHolds p t vm) :
    storeCacheHolds p (stSlotKillOverlap t off w) { vm with mem := mem' } := by
  unfold stSlotKillOverlap
  refine ⟨by rw [stSlotKillOverlapLoop_cap]; exact h.1, fun i hi hv => ?_⟩
  have hk := stSlotKillOverlapLoop_lookup off (w.bytes.toNat : Int) 16 t i hi h.1
  simp only [hi, ↓reduceIte] at hk
  by_cases hov : stSlotValid (t.lookup i) = true ∧
      ¬ ((stSlotOff (t.lookup i)).toInt + 8 ≤ off.toInt ∨
         off.toInt + (w.bytes.toNat : Int) ≤ (stSlotOff (t.lookup i)).toInt)
  · simp only [hov] at hk
    rw [hk, stSlotValid_zero] at hv; cases hv
  · simp only [hov, ↓reduceIte] at hk
    rw [hk] at hv ⊢
    have hdisj : (stSlotOff (t.lookup i)).toInt + 8 ≤ off.toInt ∨
        off.toInt + (w.bytes.toNat : Int) ≤ (stSlotOff (t.lookup i)).toInt :=
      Classical.byContradiction fun hnd => hov ⟨hv, hnd⟩
    exact guestMem_storeWithCfg_b8_disjoint_r10 p.cfg (vm.getReg 10)
      (stSlotOff (t.lookup i)) off w val _ (h.2 i hi hv) hstore hdisj

/-- Forward abstract transfer for `redundantFrameStoreElimPass` (`O(1)` `t.clear` on barriers!). -/
def storeCacheTransferOp (t : GenTable) (op : IrOpView) : GenTable :=
  match op with
  | .fastFrameStoreReg .b8 src off =>
    let t1 := stSlotKillOverlap t off .b8
    if src.toNat < 11 then t1.set (stSlotIdx off) (stSlotPack off src) else t1
  | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
    stSlotKillOverlap t off w
  | .stx w dst src off =>
    if dst == 10 then
      match w with
      | .b8 =>
        let t1 := stSlotKillOverlap t off .b8
        if src.toNat < 11 then t1.set (stSlotIdx off) (stSlotPack off src) else t1
      | _ => stSlotKillOverlap t off w
    else t.clear
  | .stImm w dst off _ =>
    if dst == 10 then stSlotKillOverlap t off w else t.clear
  | .fastFrameLoad .b8 dst off =>
    let cached := stSlotLookup t off
    let t1 := stSlotKillReg t dst
    if cached.toNat < 11 && dst != 10 && dst.toNat < 11 then
      t1.set (stSlotIdx off) (stSlotPack off dst)
    else t1
  | .ldx w dst src off =>
    if w == .b8 && src == 10 then
      let cached := stSlotLookup t off
      let t1 := stSlotKillReg t dst
      if cached.toNat < 11 && dst != 10 && dst.toNat < 11 then
        t1.set (stSlotIdx off) (stSlotPack off dst)
      else t1
    else stSlotKillReg t dst
  | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ =>
    stSlotKillReg t dst
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => t
  | _ => t.clear

/-- Rewrite a redundant `.b8` `[r10 + off]` store whose value already resides in writable memory
    to `.nop 1` (`0` native machine bytes, `0` cycles, exact `1` CU). -/
@[inline] def storeCacheRewriteOp (t : GenTable) (op : IrOpView) : IrOpView :=
  match op with
  | .fastFrameStoreReg .b8 src off =>
    if src.toNat < 11 && stSlotLookup t off == src then .nop 1 else op
  | .stx .b8 dst src off =>
    if dst == 10 && src.toNat < 11 && stSlotLookup t off == src then .nop 1 else op
  | _ => op

private theorem storeCacheTransferOp_cap (t : GenTable) (op : IrOpView) (hcap : t.cap = 16) :
    (storeCacheTransferOp t op).cap = 16 := by
  have hkr : ∀ d, (stSlotKillReg t d).cap = 16 := fun d => by
    unfold stSlotKillReg; split
    · rw [GenTable.clear_cap, hcap]
    · rw [stSlotKillRegLoop_cap, hcap]
  have hko : ∀ o w, (stSlotKillOverlap t o w).cap = 16 := fun o w => by
    unfold stSlotKillOverlap; rw [stSlotKillOverlapLoop_cap, hcap]
  cases op with
  | fastFrameStoreReg w src off =>
    cases w <;> dsimp only [storeCacheTransferOp]
    · exact hko off .b1
    · exact hko off .b2
    · exact hko off .b4
    · split
      · rw [GenTable.set_cap]; exact hko off .b8
      · exact hko off .b8
  | fastFrameStoreImm w off _ => exact hko off w
  | stx w dst src off =>
    dsimp only [storeCacheTransferOp]; split
    · cases w
      · exact hko off .b1
      · exact hko off .b2
      · exact hko off .b4
      · dsimp only; split
        · rw [GenTable.set_cap]; exact hko off .b8
        · exact hko off .b8
    · rw [GenTable.clear_cap, hcap]
  | stImm w dst off _ =>
    dsimp only [storeCacheTransferOp]; split
    · exact hko off w
    · rw [GenTable.clear_cap, hcap]
  | fastFrameLoad w dst off =>
    cases w <;> dsimp only [storeCacheTransferOp]
    · exact hkr dst
    · exact hkr dst
    · exact hkr dst
    · split
      · rw [GenTable.set_cap]; exact hkr dst
      · exact hkr dst
  | ldx w dst src off =>
    dsimp only [storeCacheTransferOp]; split
    · split
      · rw [GenTable.set_cap]; exact hkr dst
      · exact hkr dst
    · exact hkr dst
  | fastWinLoad _ _ dst _ _ _ | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _
  | alu32Reg _ dst _ | endian _ dst | lddw dst _ =>
    exact hkr dst
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | nop _ | checkedWindow _ _ _ _ _ | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    exact hcap
  | _ =>
    dsimp only [storeCacheTransferOp]; rw [GenTable.clear_cap, hcap]

private theorem storeCacheLookup_sound {p : PackedIrProg} {t : GenTable} {vm : VmState}
    (h : storeCacheHolds p t vm) (off : Int16) (hc : (stSlotLookup t off).toNat < 11) :
    vm.mem.storeWithCfg p.cfg .b8 (vm.getReg 10 + sextInt64 off.toInt)
      (vm.getReg (stSlotLookup t off)) = some vm.mem := by
  unfold stSlotLookup at hc ⊢; dsimp only at hc ⊢
  split at hc
  · rename_i hcond
    simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hidx : stSlotIdx off < 16 := Nat.mod_lt _ (by decide)
    have h2 := h.2 (stSlotIdx off) hidx hcond.1
    rwa [hcond.2] at h2
  · exact absurd hc (by decide)

private theorem storeCacheTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : GenTable) (st st' : PackedIrState) (hwf : RegsWf st.vm) (hholds : storeCacheHolds p t st.vm)
    (hni : ∀ tgt, p.getSlot st.vm.pc ≠ .callImm tgt) (hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r) (hnx : p.getSlot st.vm.pc ≠ .exit) :
    (stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' →
      storeCacheHolds p (storeCacheTransferOp t (p.getSlot st.vm.pc)) st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st false = .contSpan e st' sv →
      storeCacheHolds p (storeCacheTransferOp t (p.getSlot st.vm.pc)) st'.vm) := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hstoreB8 : ∀ (src : Reg) (off : Int16) (mem' : GuestMem),
      st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) = some mem' →
      storeCacheHolds p (let t1 := stSlotKillOverlap t off .b8;
        if src.toNat < 11 then t1.set (stSlotIdx off) (stSlotPack off src) else t1)
        { st.vm with mem := mem' } := by
    intro src off mem' hst
    have hdisj := storeCacheHolds_r10_store_disjoint p t st.vm mem' .b8 off (st.vm.getReg src) hst hholds
    dsimp only; split
    · rename_i hsrcLt
      refine ⟨by rw [GenTable.set_cap]; exact hdisj.1, fun i hi hv => ?_⟩
      by_cases heq : i = stSlotIdx off
      · subst heq
        rw [GenTable.lookup_set_self _ (stSlotIdx off) _ (by rw [hdisj.1]; unfold stSlotIdx; exact Nat.mod_lt _ (by decide))]
        obtain ⟨_, hoff, hreg⟩ := stSlotPack_unpack off src hsrcLt
        rw [hoff, hreg]
        exact guestMem_storeWithCfg_b8_idempotent p.cfg _ (st.vm.getReg src) hst
      · rw [GenTable.lookup_set_ne _ _ i _ (Ne.symm heq)] at hv ⊢
        exact hdisj.2 i hi hv
    · exact hdisj
  have hloadB8 : ∀ (dst : Reg) (off : Int16) (v : UInt64),
      st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) = some v →
      storeCacheHolds p
        (let cached := stSlotLookup t off;
         let t1 := stSlotKillReg t dst;
         if cached.toNat < 11 && dst != 10 && dst.toNat < 11 then
           t1.set (stSlotIdx off) (stSlotPack off dst)
         else t1)
        (st.vm.setReg dst v) := by
    intro dst off v hld
    have hkill := storeCacheHolds_setReg_kill p t st.vm dst v hholds
    dsimp only; split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      obtain ⟨⟨hcached, hne10⟩, hdstLt⟩ := hc
      have hself := storeCacheLookup_sound hholds off hcached
      have hldSelf := guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg st.vm.mem st.vm.mem _ _ hself
      have hvEq : v = st.vm.getReg (stSlotLookup t off) :=
        Option.some.inj (hld.symm.trans hldSelf)
      refine ⟨by rw [GenTable.set_cap]; exact hkill.1, fun i hi hv => ?_⟩
      by_cases heq : i = stSlotIdx off
      · subst heq
        rw [GenTable.lookup_set_self _ (stSlotIdx off) _ (by rw [hkill.1]; unfold stSlotIdx; exact Nat.mod_lt _ (by decide))]
        obtain ⟨_, hoff, hreg⟩ := stSlotPack_unpack off dst hdstLt
        rw [hoff, hreg,
            vmState_getReg_setReg_ne st.vm dst 10 v hne10.symm,
            vmState_getReg_setReg_self st.vm dst v (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
            hvEq]
        exact hself
      · rw [GenTable.lookup_set_ne _ _ i _ (Ne.symm heq)] at hv ⊢
        exact hkill.2 i hi hv
    · exact hkill
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | frameBump _ | macroOp _ _ _ _ _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    exact ⟨fun _ => storeCacheHolds_clear p t hholds.1 _,
           fun _ _ _ => storeCacheHolds_clear p t hholds.1 _⟩
  | fastFrameStoreReg w src off =>
    cases w with
    | b8 =>
      simp only [stepOpView, storeCacheTransferOp, hgr]
      cases hst : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (hstoreB8 src off mem' hst)
    | _ =>
      simp only [stepOpView, storeCacheTransferOp, hgr]
      cases hst : st.vm.mem.storeWithCfg p.cfg _ (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl
          (storeCacheHolds_r10_store_disjoint p t st.vm mem' _ off _ hst hholds)
  | fastFrameStoreImm w off imm =>
    simp only [stepOpView, storeCacheTransferOp, hgr]
    cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some mem' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl
        (storeCacheHolds_r10_store_disjoint p t st.vm mem' w off _ hst hholds)
  | stx w dst src off =>
    dsimp only [storeCacheTransferOp]
    by_cases h10 : (dst == 10) = true
    · simp only [h10, ↓reduceIte]
      have hd10 : dst = 10 := beq_iff_eq.mp h10
      subst hd10
      cases w with
      | b8 =>
        simp only [stepOpView, hgr]
        cases hst : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
        | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | some mem' =>
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (hstoreB8 src off mem' hst)
      | _ =>
        simp only [stepOpView, hgr]
        cases hst : st.vm.mem.storeWithCfg p.cfg _ (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
        | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | some mem' =>
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl
            (storeCacheHolds_r10_store_disjoint p t st.vm mem' _ off _ hst hholds)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => storeCacheHolds_clear p t hholds.1 _,
             fun _ _ _ => storeCacheHolds_clear p t hholds.1 _⟩
  | stImm w dst off imm =>
    dsimp only [storeCacheTransferOp]
    by_cases h10 : (dst == 10) = true
    · simp only [h10, ↓reduceIte]
      have hd10 : dst = 10 := beq_iff_eq.mp h10
      subst hd10
      simp only [stepOpView, hgr]
      cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl
          (storeCacheHolds_r10_store_disjoint p t st.vm mem' w off _ hst hholds)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => storeCacheHolds_clear p t hholds.1 _,
             fun _ _ _ => storeCacheHolds_clear p t hholds.1 _⟩
  | fastFrameLoad w dst off =>
    cases w with
    | b8 =>
      simp only [stepOpView, storeCacheTransferOp, hgr]
      cases hld : st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some v =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (hloadB8 dst off v hld)
    | _ =>
      simp only [stepOpView, storeCacheTransferOp, hgr]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (storeCacheHolds_setReg_kill p t st.vm dst _ hholds)
  | ldx w dst src off =>
    dsimp only [storeCacheTransferOp]
    by_cases hcond : (w == .b8 && src == 10) = true
    · simp only [hcond, ↓reduceIte]
      have hw : w = .b8 := by
        have h1 := (Bool.and_eq_true _ _).mp hcond
        cases w with | b8 => rfl | _ => cases h1.1
      have h10 : src = 10 := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      subst hw; subst h10
      simp only [stepOpView, hgr]
      cases hld : st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some v =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (hloadB8 dst off v hld)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, stepOpView]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (storeCacheHolds_setReg_kill p t st.vm dst _ hholds)
  | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _
  | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, storeCacheTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (storeCacheHolds_setReg_kill p t st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, storeCacheTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact storeCacheHolds_sameMemRegs p _ _ _ rfl rfl (storeCacheHolds_setReg_kill p t st.vm dst _ hholds)
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, storeCacheTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact storeCacheHolds_sameMemRegs p t st.vm _ rfl rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, storeCacheTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact storeCacheHolds_sameMemRegs p t st.vm _ rfl rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, storeCacheTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact storeCacheHolds_sameMemRegs p t st.vm _ rfl rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact storeCacheHolds_sameMemRegs p t st.vm _ rfl rfl hholds
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView, storeCacheTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    exact storeCacheHolds_sameMemRegs p t st.vm _ rfl rfl hholds

/-- Exact single-step congruence for `storeCacheRewriteOp`: under `¬ st.vm.cu ≤ 0` and
    `storeCacheHolds`, replacing a redundant store with `.nop 1` produces the LITERALLY
    IDENTICAL `PackedStepOutcome` (including `mem`, `regs`, `win0`, `win1`, `cu`, `pc`)! -/
private theorem storeCacheRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : GenTable) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (hcu : ¬ st.vm.cu ≤ 0)
    (hholds : storeCacheHolds p t st.vm) :
    stepOpView p' sys (storeCacheRewriteOp t (p.getSlot st.vm.pc)) st false =
      stepOpView p sys (p.getSlot st.vm.pc) st false := by
  have hnop1 : stepOpView p' sys (.nop 1) st false =
      .cont { st with vm := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }, coldMidBlock := false } := by
    have hnotLt : ¬ (st.vm.cu.toInt < ((1 : Nat) : Int)) := by
      have hgt : ¬ st.vm.cu.toInt ≤ 0 := fun h => hcu (Int64.le_iff_toInt_le.mpr h)
      omega
    have h1 : Int64.ofInt (1 : Nat) = (1 : Int64) := rfl
    have hmax1 : Nat.max 1 (1 : UInt8).toNat = 1 := rfl
    have hmax11 : Nat.max 1 1 = 1 := rfl
    unfold stepOpView stepMacroFixed stepMacroCond
    simp only [IrOpView.slotSpan, Bool.false_and, hmax1, hmax11, hnotLt, ↓reduceIte, Nat.le_refl, h1]
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  cases hop : p.getSlot st.vm.pc with
  | fastFrameStoreReg w src off =>
    cases w with
    | b8 =>
      dsimp only [storeCacheRewriteOp]
      by_cases hc : (src.toNat < 11 && stSlotLookup t off == src) = true
      · simp only [hc, ↓reduceIte, hnop1]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hself := storeCacheLookup_sound hholds off (by rw [hc.2]; exact hc.1)
        rw [hc.2] at hself
        unfold stepOpView
        simp only [IrOpView.slotSpan, Bool.false_and, hgr, hself]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      dsimp only [storeCacheRewriteOp]
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | stx w dst src off =>
    cases w with
    | b8 =>
      dsimp only [storeCacheRewriteOp]
      by_cases hc : (dst == 10 && src.toNat < 11 && stSlotLookup t off == src) = true
      · simp only [hc, ↓reduceIte, hnop1]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨h10, hsrcLt⟩, hlEq⟩ := hc
        subst h10
        have hself := storeCacheLookup_sound hholds off (by rw [hlEq]; exact hsrcLt)
        rw [hlEq] at hself
        unfold stepOpView
        simp only [IrOpView.slotSpan, Bool.false_and, hgr, hself]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      dsimp only [storeCacheRewriteOp]
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | _ =>
    dsimp only [storeCacheRewriteOp]
    exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun hm => hmprot (by rw [hop]; exact hm))

/-! ### Single-Pass Linear `ExactFlow` Engine for `redundantFrameStoreElimPass` -/

private def markMacroTailsDce (p : PackedIrProg) : Nat → Nat → BitSet → BitSet
  | 0, _, bs => bs
  | rem + 1, pc, bs =>
    let bs' :=
      match p.getSlot pc with
      | .macroOp _ _ _ _ _ _ _ _ _ _ =>
        let b1 := if pc + 1 < p.numSlots then bs.set (pc + 1) else bs
        if pc + 3 < p.numSlots then b1.set (pc + 3) else b1
      | _ => bs
    markMacroTailsDce p rem (pc + 1) bs'

private def buildMacroProtDce (p : PackedIrProg) : BitSet :=
  markMacroTailsDce p p.numSlots 0 (BitSet.empty p.numSlots)

private theorem markMacroTailsDce_mono (p : PackedIrProg) :
    ∀ rem pc bs idx, bs.test idx = true → (markMacroTailsDce p rem pc bs).test idx = true
  | 0, _, _, _, h => h
  | rem + 1, pc, bs, idx, h => by
    unfold markMacroTailsDce
    apply markMacroTailsDce_mono
    cases p.getSlot pc with
    | macroOp _ _ _ _ _ _ _ _ _ _ =>
      dsimp only
      have h1 : (if pc + 1 < p.numSlots then bs.set (pc + 1) else bs).test idx = true := by
        split; · exact BitSet.test_set_mono _ _ _ h
        · exact h
      split; · exact BitSet.test_set_mono _ _ _ h1
      · exact h1
    | _ => exact h

private theorem markMacroTailsDce_spec (p : PackedIrProg) :
    ∀ rem pc bs q,
      pc ≤ q → q < pc + rem → bs.bytes.size = (p.numSlots + 7) / 8 →
      (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      (q + 1 < p.numSlots → (markMacroTailsDce p rem pc bs).test (q + 1) = true) ∧
      (q + 3 < p.numSlots → (markMacroTailsDce p rem pc bs).test (q + 3) = true)
  | 0, _, _, _, hle, hlt, _, _ => by omega
  | rem + 1, pc, bs, q, hle, hlt, hsz, hm => by
    unfold markMacroTailsDce
    by_cases he : q = pc
    · subst he
      rcases hm with ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩
      rw [hop]; dsimp only
      refine ⟨fun h1 => ?_, fun h3 => ?_⟩
      · apply markMacroTailsDce_mono
        simp only [h1, ↓reduceIte]
        have hs1 : (bs.set (q + 1)).test (q + 1) = true := BitSet.test_set_self bs (q + 1) (by omega)
        split; · exact BitSet.test_set_mono _ _ _ hs1
        · exact hs1
      · apply markMacroTailsDce_mono
        simp only [h3, ↓reduceIte]
        apply BitSet.test_set_self
        split <;> simp [BitSet.size_set, hsz] <;> omega
    · apply markMacroTailsDce_spec p rem (pc + 1) _ q (by omega) (by omega) _ hm
      cases p.getSlot pc with
      | macroOp _ _ _ _ _ _ _ _ _ _ =>
        dsimp only; split <;> split <;> simp [BitSet.size_set, hsz]
      | _ => exact hsz

@[inline] private def isSeqStoreOp : IrOpView → Bool
  | .empty | .exit | .callImm _ | .callSyscall _ | .callReg _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _
  | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ _ => false
  | _ => true

private theorem isSeqStoreOp_spec (p : PackedIrProg) (pc : Nat)
    (hseq : isSeqStoreOp (p.getSlot pc) = true) :
    HasFlowEdge p pc (pc + (p.getSlot pc).slotSpan) ∧
    (∀ tgt, p.getSlot pc ≠ .callImm tgt) ∧
    (∀ h, p.getSlot pc ≠ .callSyscall h) ∧
    (∀ r, p.getSlot pc ≠ .callReg r) ∧
    p.getSlot pc ≠ .exit ∧
    0 < (p.getSlot pc).slotSpan := by
  cases hop : p.getSlot pc with
  | empty | exit | callImm _ | callSyscall _ | callReg _
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    rw [hop] at hseq; simp [isSeqStoreOp] at hseq
  | macroOp kind span _ _ _ _ _ _ _ _ =>
    cases kind with
    | pubkeyEqBranch => rw [hop] at hseq; simp [isSeqStoreOp] at hseq
    | _ =>
      refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan],
              fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
              fun h => (by cases h), ?_⟩
      simp only [IrOpView.slotSpan]
      by_cases h0 : (span == 0) = true
      · simp [h0]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hne : span ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
        have hnt : span.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        omega
  | _ =>
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan],
            fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
            fun h => (by cases h), by simp [IrOpView.slotSpan]⟩

private theorem slotSpan_pos_dce (op : IrOpView) : 0 < op.slotSpan := by
  cases op with
  | macroOp _ sp _ _ _ _ _ _ _ _ =>
    simp only [IrOpView.slotSpan]
    by_cases h0 : (sp == 0) = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hne : sp ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      have hnt : sp.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega
  | _ => simp [IrOpView.slotSpan]

/-- Zero-overhead erased ghost wrapper (`Prop`-erased at runtime, preserves `RC = 1` FBIP!). -/
private def GhostVal (α : Type u) : Type u := { P : α → Prop // ∃ x : α, P = (· = x) }

@[inline] private def GhostVal.mk {α : Type u} (x : α) : GhostVal α := ⟨(· = x), x, rfl⟩

private noncomputable def GhostVal.val {α : Type u} (g : GhostVal α) : α := Classical.choose g.2

private theorem GhostVal.val_mk {α : Type u} (x : α) : (GhostVal.mk x).val = x := by
  have h := Classical.choose_spec (GhostVal.mk x).2
  have hx : (x = x) = (x = Classical.choose (GhostVal.mk x).2) := congrFun h x
  exact (hx.mp rfl).symm

@[inline] private def GhostVal.map {α : Type u} {β : Type v} (f : α → β) (g : GhostVal α) : GhostVal β :=
  ⟨fun y => ∃ x, g.1 x ∧ y = f x, by
    obtain ⟨x, hx⟩ := g.2
    refine ⟨f x, funext fun y => propext ⟨?_, ?_⟩⟩
    · rintro ⟨x', hx', rfl⟩; rw [hx] at hx'; subst hx'; rfl
    · rintro rfl; exact ⟨x, hx.symm ▸ rfl, rfl⟩⟩

private theorem GhostVal.val_map {α : Type u} {β : Type v} (f : α → β) (g : GhostVal α) :
    (g.map f).val = f g.val := by
  have h1 := Classical.choose_spec g.2
  have h2 := Classical.choose_spec (g.map f).2
  have hfg : (g.map f).1 (f g.val) := ⟨g.val, h1.symm ▸ rfl, rfl⟩
  have hfg' : (g.map f).1 (f g.val) = (f g.val = (g.map f).val) := congrFun h2 (f g.val)
  exact (hfg'.mp hfg).symm

/-- Predicate asserting a `GenTable` is semantically trivial (holds on EVERY `VmState`). -/
private def IsTrivialTable (t : GenTable) : Prop :=
  t.cap = 16 ∧ ∀ i < 16, t.lookup i = 0

private theorem isTrivialTable_holds (p : PackedIrProg) {t : GenTable} (ht : IsTrivialTable t)
    (vm : VmState) : storeCacheHolds p t vm :=
  ⟨ht.1, fun i hi hv => by rw [ht.2 i hi, stSlotValid_zero] at hv; cases hv⟩

private theorem isTrivialTable_empty : IsTrivialTable (GenTable.empty 16) :=
  ⟨rfl, fun i _ => GenTable.lookup_empty 16 i⟩

private theorem isTrivialTable_clear {t : GenTable} (hcap : t.cap = 16) : IsTrivialTable t.clear :=
  ⟨by rw [GenTable.clear_cap, hcap], fun i _ => GenTable.lookup_clear t i⟩

/-- Erased-`Prop` accumulator for the 1-pass `redundantFrameStoreElimPass`. -/
private structure RedStoreInv (p : PackedIrProg) (flow : ExactFlow) (mprot : BitSet)
    (cur : Nat) (prog : PackedIrProg) (specState : Nat → GenTable) : Prop where
  hdr          : ProgHeaderEq prog p
  emptyEq      : ∀ q, (prog.getSlot q == .empty) = (p.getSlot q == .empty)
  macroTails   : ∀ q, mprot.test q = true → prog.getSlot q = p.getSlot q
  slotRewritten : ∀ q < p.numSlots,
    prog.getSlot q = p.getSlot q ∨ prog.getSlot q = storeCacheRewriteOp (specState q) (p.getSlot q)
  tailClean    : ∀ x, cur < x → x < p.numSlots → IsTrivialTable (specState x) ∧ prog.getSlot x = p.getSlot x
  barrierEmpty : ∀ q < p.numSlots, flow.inDegOf q ≥ 3 → IsTrivialTable (specState q)
  callRegEmpty : flow.hasCallReg = true → ∀ q < p.numSlots, p.isLeader q = true → IsTrivialTable (specState q)
  edgePres     : ∀ q < p.numSlots, ∀ tgt < p.numSlots, HasFlowEdge p q tgt →
    ∀ sys st st', RegsWf st.vm → storeCacheHolds p (specState q) st.vm → st.vm.pc = q →
      (stepOpView p sys (p.getSlot q) st false = .cont st' → st'.vm.pc = tgt →
        storeCacheHolds p (specState tgt) st'.vm) ∧
      (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → st'.vm.pc = tgt →
        storeCacheHolds p (specState tgt) st'.vm)

private structure RedStoreAcc (p : PackedIrProg) (flow : ExactFlow) (mprot : BitSet) (cur : Nat) where
  prog      : PackedIrProg
  specState : GhostVal (Nat → GenTable)
  inv       : RedStoreInv p flow mprot cur prog specState.val

/-- Single linear `O(N)` pass over `0 .. p.numSlots - 1` reusing ONE `RC = 1` `GenTable`! -/
private theorem irOpView_beq_refl_dce (op : IrOpView) : (op == op) = true := by
  have hAlu : ∀ x : AluOp, (x == x) = true := fun x => by cases x <;> rfl
  have hMem : ∀ x : MemWidth, (x == x) = true := fun x => by cases x <;> rfl
  have hJmp : ∀ x : JmpCond, (x == x) = true := fun x => by cases x <;> rfl
  have hEnd : ∀ x : EndianKind, (x == x) = true := fun x => by cases x <;> rfl
  have hMac : ∀ x : MacroKind, (x == x) = true := fun x => by cases x <;> rfl
  have hI16 : ∀ x : Int16, (x == x) = true := fun x => by cases x; simp [BEq.beq]
  have hI32 : ∀ x : Int32, (x == x) = true := fun x => by cases x; simp [BEq.beq]
  cases op <;> (
    change instBEqIrOpView.beq _ _ = true
    unfold instBEqIrOpView.beq
    split
    · simp only [hAlu, hMem, hJmp, hEnd, hMac, hI16, hI32, beq_self_eq_true, Bool.and_self]
    · rename_i hne _; exact absurd rfl hne)

private theorem storeCacheRewriteOp_wf (t : GenTable) (op : IrOpView)
    (hne : storeCacheRewriteOp t op ≠ op) : (storeCacheRewriteOp t op).WellFormed := by
  unfold storeCacheRewriteOp at hne ⊢
  cases op with
  | fastFrameStoreReg w src off =>
    cases w with
    | b8 => dsimp only at hne ⊢; split at hne <;> first | exact absurd rfl hne | (simp_all; trivial)
    | _ => exact absurd rfl hne
  | stx w dst src off =>
    cases w with
    | b8 => dsimp only at hne ⊢; split at hne <;> first | exact absurd rfl hne | (simp_all; trivial)
    | _ => exact absurd rfl hne
  | _ => exact absurd rfl hne

private theorem storeCacheRewriteOp_emp (t : GenTable) (op : IrOpView) :
    (storeCacheRewriteOp t op == .empty) = (op == .empty) := by
  unfold storeCacheRewriteOp
  cases op with
  | fastFrameStoreReg w _ _ =>
    cases w with
    | b8 => dsimp only; split <;> rfl
    | _ => rfl
  | stx w _ _ _ =>
    cases w with
    | b8 => dsimp only; split <;> rfl
    | _ => rfl
  | _ => rfl

private def redStoreLoop (p : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow)
    (hflow : ExactFlowSound p cfg flow) (mprot : BitSet) (hsz : p.slots.size = 16 * p.numSlots) :
    ∀ (_rem cur : Nat) (curT : GenTable), curT.cap = 16 →
      (acc : RedStoreAcc p flow mprot cur) →
      (cur < p.numSlots → acc.specState.val cur = curT) →
      RedStoreAcc p flow mprot p.numSlots
  | 0, cur, _, _, acc, _ =>
    if hge : p.numSlots ≤ cur then
      { prog := acc.prog
        specState := acc.specState
        inv := {
          hdr := acc.inv.hdr
          emptyEq := acc.inv.emptyEq
          macroTails := acc.inv.macroTails
          slotRewritten := acc.inv.slotRewritten
          tailClean := fun x hx hxlt => absurd hxlt (by omega)
          barrierEmpty := acc.inv.barrierEmpty
          callRegEmpty := acc.inv.callRegEmpty
          edgePres := acc.inv.edgePres } }
    else
      -- Unreachable when called with `rem = p.numSlots - cur`; preserve invariant identically.
      { prog := p
        specState := GhostVal.mk (fun _ => GenTable.empty 16)
        inv := {
          hdr := ProgHeaderEq.refl p
          emptyEq := fun _ => rfl
          macroTails := fun _ _ => rfl
          slotRewritten := fun _ _ => Or.inl rfl
          tailClean := fun _ _ _ => ⟨by rw [GhostVal.val_mk]; exact isTrivialTable_empty, rfl⟩
          barrierEmpty := fun _ _ _ => by rw [GhostVal.val_mk]; exact isTrivialTable_empty
          callRegEmpty := fun _ _ _ _ => by rw [GhostVal.val_mk]; exact isTrivialTable_empty
          edgePres := fun _ _ _ _ _ _ _ _ _ _ _ => by
            rw [GhostVal.val_mk]
            exact ⟨fun _ _ => storeCacheHolds_empty p _, fun _ _ _ _ => storeCacheHolds_empty p _⟩ } }
  | rem + 1, cur, curT, hcap, acc, hcurT =>
    if hlt : cur < p.numSlots then
      let op := p.getSlot cur
      let newOp := storeCacheRewriteOp curT op
      let prog1 :=
        if hunp : mprot.test cur = false then
          if newOp == op then acc.prog else acc.prog.setSlot cur newOp
        else acc.prog
      have hhdr1 : ProgHeaderEq prog1 p := by
        dsimp only [prog1]; split
        · split; · exact acc.inv.hdr
          · exact acc.inv.hdr.setSlot cur newOp
        · exact acc.inv.hdr
      have hnewWf : newOp ≠ op → newOp.WellFormed := storeCacheRewriteOp_wf curT op
      have hnewEmp : (newOp == .empty) = (op == .empty) := storeCacheRewriteOp_emp curT op
      have hprog1_eq : ∀ q, q ≠ cur → prog1.getSlot q = acc.prog.getSlot q := fun q hne => by
        dsimp only [prog1]; split
        · split; · rfl
          · exact PackedIrProg.getSlot_setSlot_ne acc.prog cur q newOp (Ne.symm hne)
        · rfl
      have hprog1_cur : prog1.getSlot cur = p.getSlot cur ∨ prog1.getSlot cur = newOp := by
        dsimp only [prog1]; split
        · by_cases hbe : (newOp == op) = true
          · simp only [hbe, ↓reduceIte]
            rcases acc.inv.slotRewritten cur hlt with h1 | h2
            · exact Or.inl h1
            · rw [hcurT hlt] at h2; exact Or.inr h2
          · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
            have hne : newOp ≠ op := fun heq => hbe (by rw [heq]; exact irOpView_beq_refl_dce op)
            have h16 : 16 * cur + 16 ≤ acc.prog.slots.size := by rw [acc.inv.hdr.slotsSz_eq, hsz]; omega
            exact Or.inr (PackedIrProg.getSlot_setSlot_self acc.prog cur newOp h16 (hnewWf hne))
        · rcases acc.inv.slotRewritten cur hlt with h1 | h2
          · exact Or.inl h1
          · rw [hcurT hlt] at h2; exact Or.inr h2
      have hemp1 : ∀ q, (prog1.getSlot q == .empty) = (p.getSlot q == .empty) := fun q => by
        by_cases he : q = cur
        · subst he
          rcases hprog1_cur with h1 | h2
          · rw [h1]
          · rw [h2]; exact hnewEmp
        · rw [hprog1_eq q he]; exact acc.inv.emptyEq q
      have hmprot1 : ∀ q, mprot.test q = true → prog1.getSlot q = p.getSlot q := fun q hq => by
        by_cases he : q = cur
        · subst he; dsimp only [prog1]; rw [hq]; simp only [Bool.true_eq_false, ↓reduceDIte]
          exact acc.inv.macroTails q hq
        · rw [hprog1_eq q he]; exact acc.inv.macroTails q hq
      let stride := op.slotSpan
      let nextPc := cur + stride
      have hpos : 0 < stride := slotSpan_pos_dce op
      if hprop : nextPc < p.numSlots ∧ isSeqStoreOp op = true ∧ flow.inDegOf nextPc = 1 ∧
          (p.isLeader nextPc = false ∨ flow.hasCallReg = false) then
        let nextT := storeCacheTransferOp curT op
        have hcapNext : nextT.cap = 16 := storeCacheTransferOp_cap curT op hcap
        have hseqSpec := isSeqStoreOp_spec p cur hprop.2.1
        have hnextClean := acc.inv.tailClean nextPc (by omega) hprop.1
        let specG : GhostVal (Nat → GenTable) :=
          acc.specState.map (fun f x => if x == nextPc then nextT else f x)
        have hval : ∀ x, specG.val x = if x == nextPc then nextT else acc.specState.val x := fun x => by
          dsimp only [specG]; rw [GhostVal.val_map]
        have hweaken : ∀ x vm, storeCacheHolds p (specG.val x) vm → storeCacheHolds p (acc.specState.val x) vm := by
          intro x vm hx
          rw [hval x] at hx
          split at hx
          · rename_i he; have := beq_iff_eq.mp he; subst this
            exact isTrivialTable_holds p hnextClean.1 vm
          · exact hx
        let accNext : RedStoreAcc p flow mprot nextPc := {
          prog := prog1
          specState := specG
          inv := {
            hdr := hhdr1
            emptyEq := hemp1
            macroTails := hmprot1
            slotRewritten := fun q hq => by
              by_cases heN : q = nextPc
              · subst heN
                rw [hprog1_eq nextPc (by omega)]
                exact Or.inl hnextClean.2
              · rw [hval q, beq_false_of_ne heN]; simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases heC : q = cur
                · subst heC; rw [hcurT hlt]; exact hprog1_cur
                · rw [hprog1_eq q heC]; exact acc.inv.slotRewritten q hq
            tailClean := fun x hx hxlt => by
              rw [hval x, beq_false_of_ne (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hprog1_eq x (by omega)]
              exact acc.inv.tailClean x (by omega) hxlt
            barrierEmpty := fun q hq hb => by
              rw [hval q]; split
              · rename_i he; have := beq_iff_eq.mp he; subst this
                rw [hprop.2.2.1] at hb; exact absurd hb (by decide)
              · exact acc.inv.barrierEmpty q hq hb
            callRegEmpty := fun hcr q hq hl => by
              rw [hval q]; split
              · rename_i he; have := beq_iff_eq.mp he; subst this
                rcases hprop.2.2.2 with hnl | hncr
                · rw [hnl] at hl; cases hl
                · rw [hncr] at hcr; cases hcr
              · exact acc.inv.callRegEmpty hcr q hq hl
            edgePres := fun q hq tgt ht hedge sys st st' hwf hs hpc => by
              have hs0 := hweaken q st.vm hs
              by_cases het : tgt = nextPc
              · subst het
                have hqeq : q = cur := hflow.edgeUnique q hq cur hlt nextPc hprop.1 hedge hseqSpec.1 hprop.2.2.1
                subst hqeq
                have hqVal : specG.val q = curT := by
                  rw [hval q, beq_false_of_ne (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hcurT hlt
                rw [hqVal] at hs
                have htr := storeCacheTransferOp_sound p sys curT st st' hwf hs
                  (by rw [hpc]; exact hseqSpec.2.1) (by rw [hpc]; exact hseqSpec.2.2.1)
                  (by rw [hpc]; exact hseqSpec.2.2.2.1) (by rw [hpc]; exact hseqSpec.2.2.2.2.1)
                rw [hpc] at htr
                rw [hval nextPc]; simp only [beq_self_eq_true, ↓reduceIte]
                exact ⟨fun h _ => htr.1 h, fun e sv h _ => htr.2 e sv h⟩
              · rw [hval tgt, beq_false_of_ne het]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact acc.inv.edgePres q hq tgt ht hedge sys st st' hwf hs0 hpc
          }
        }
        redStoreLoop p cfg flow hflow mprot hsz rem nextPc nextT hcapNext accNext
          (fun _ => by dsimp only [accNext]; rw [hval nextPc]; simp)
      else
        let clearedT := curT.clear
        have hcapCl : clearedT.cap = 16 := by dsimp only [clearedT]; rw [GenTable.clear_cap, hcap]
        have htrivCl : IsTrivialTable clearedT := isTrivialTable_clear hcap
        let specG : GhostVal (Nat → GenTable) :=
          acc.specState.map (fun f x => if x == nextPc then clearedT else f x)
        have hval : ∀ x, specG.val x = if x == nextPc then clearedT else acc.specState.val x := fun x => by
          dsimp only [specG]; rw [GhostVal.val_map]
        have hweaken : ∀ x, x < p.numSlots → ∀ vm, storeCacheHolds p (specG.val x) vm → storeCacheHolds p (acc.specState.val x) vm := by
          intro x hxlt vm hx
          rw [hval x] at hx
          split at hx
          · rename_i he; have := beq_iff_eq.mp he; subst this
            exact isTrivialTable_holds p (acc.inv.tailClean nextPc (by omega) hxlt).1 vm
          · exact hx
        let accNext : RedStoreAcc p flow mprot nextPc := {
          prog := prog1
          specState := specG
          inv := {
            hdr := hhdr1
            emptyEq := hemp1
            macroTails := hmprot1
            slotRewritten := fun q hq => by
              by_cases heN : q = nextPc
              · subst heN
                rw [hprog1_eq nextPc (by omega)]
                exact Or.inl (acc.inv.tailClean nextPc (by omega) hq).2
              · rw [hval q, beq_false_of_ne heN]; simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases heC : q = cur
                · subst heC; rw [hcurT hlt]; exact hprog1_cur
                · rw [hprog1_eq q heC]; exact acc.inv.slotRewritten q hq
            tailClean := fun x hx hxlt => by
              rw [hval x, beq_false_of_ne (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hprog1_eq x (by omega)]
              exact acc.inv.tailClean x (by omega) hxlt
            barrierEmpty := fun q hq hb => by
              rw [hval q]; split
              · exact htrivCl
              · exact acc.inv.barrierEmpty q hq hb
            callRegEmpty := fun hcr q hq hl => by
              rw [hval q]; split
              · exact htrivCl
              · exact acc.inv.callRegEmpty hcr q hq hl
            edgePres := fun q hq tgt ht hedge sys st st' hwf hs hpc => by
              have hs0 := hweaken q hq st.vm hs
              by_cases het : tgt = nextPc
              · subst het
                rw [hval nextPc]; simp only [beq_self_eq_true, ↓reduceIte]
                exact ⟨fun _ _ => isTrivialTable_holds p htrivCl _,
                       fun _ _ _ _ => isTrivialTable_holds p htrivCl _⟩
              · rw [hval tgt, beq_false_of_ne het]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact acc.inv.edgePres q hq tgt ht hedge sys st st' hwf hs0 hpc
          }
        }
        redStoreLoop p cfg flow hflow mprot hsz rem nextPc clearedT hcapCl accNext
          (fun _ => by dsimp only [accNext]; rw [hval nextPc]; simp)
    else
      { prog := acc.prog
        specState := acc.specState
        inv := {
          hdr := acc.inv.hdr
          emptyEq := acc.inv.emptyEq
          macroTails := acc.inv.macroTails
          slotRewritten := acc.inv.slotRewritten
          tailClean := fun x hx hxlt => absurd hxlt (by omega)
          barrierEmpty := acc.inv.barrierEmpty
          callRegEmpty := acc.inv.callRegEmpty
          edgePres := acc.inv.edgePres } }

private def runRedStoreAcc (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots) :
    let cfg := buildBlockBoundsCfg p
    let flow := buildExactFlow p cfg
    let mprot := buildMacroProtDce p
    RedStoreAcc p flow mprot p.numSlots :=
  let cfg := buildBlockBoundsCfg p
  let flow := buildExactFlow p cfg
  let hflow := buildExactFlow_sound p cfg
  let mprot := buildMacroProtDce p
  let initAcc : RedStoreAcc p flow mprot 0 := {
    prog := p
    specState := GhostVal.mk (fun _ => GenTable.empty 16)
    inv := {
      hdr := ProgHeaderEq.refl p
      emptyEq := fun _ => rfl
      macroTails := fun _ _ => rfl
      slotRewritten := fun _ _ => Or.inl rfl
      tailClean := fun _ _ _ => ⟨by rw [GhostVal.val_mk]; exact isTrivialTable_empty, rfl⟩
      barrierEmpty := fun _ _ _ => by rw [GhostVal.val_mk]; exact isTrivialTable_empty
      callRegEmpty := fun _ _ _ _ => by rw [GhostVal.val_mk]; exact isTrivialTable_empty
      edgePres := fun _ _ _ _ _ _ _ _ _ _ _ => by
        rw [GhostVal.val_mk]
        exact ⟨fun _ _ => storeCacheHolds_empty p _, fun _ _ _ _ => storeCacheHolds_empty p _⟩
    }
  }
  redStoreLoop p cfg flow hflow mprot hsz p.numSlots 0 (GenTable.empty 16) rfl initAcc
    (fun _ => by dsimp only [initAcc]; rw [GhostVal.val_mk])

def runRedundantFrameStoreElim (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots then
    (runRedStoreAcc p h).prog
  else p

private theorem runRedundantFrameStoreElim_hdr (p : PackedIrProg) :
    ProgHeaderEq (runRedundantFrameStoreElim p) p := by
  unfold runRedundantFrameStoreElim
  split
  · exact (runRedStoreAcc p _).inv.hdr
  · exact ProgHeaderEq.refl p

private theorem stepOpView_hasFlowEdge_dce (p : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (q : Nat) (hq : st.vm.pc = q)
    (hni : ∀ tgt, p.getSlot q ≠ .callImm tgt)
    (hns : ∀ h, p.getSlot q ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot q ≠ .callReg r)
    (hne : p.getSlot q ≠ .exit) :
    (stepOpView p sys (p.getSlot q) st false = .cont st' → HasFlowEdge p q st'.vm.pc) ∧
    (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → HasFlowEdge p q st'.vm.pc) := by
  subst hq
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hne
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩; injection h with h; subst h; rfl
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩; injection h with h; subst h; rfl
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩; injection h with h; subst h
    unfold PackedIrState.setWin; split <;> rfl
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ | fastFrameLoad _ _ _
  | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinLoad _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩; injection h with h; subst h; rfl
  | ja off =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩; injection h with h; subst h; rfl
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩; injection h with h; subst h
    dsimp only [PackedIrState.clearWins]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, stepMacroCond, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; rfl
      cases h
    · split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; rfl
  | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    simp only [stepOpView, HasFlowEdge, hop, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h; dsimp only [PackedIrState.clearWins]
    split <;> split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | macroOp kind span _ _ _ _ _ _ arg0 arg1 =>
    have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
        (stepMacroCond st cost oocPc nextSt = .cont st' → st'.vm.pc = nextSt.vm.pc) ∧
        (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → st'.vm.pc = nextSt.vm.pc) := by
      intro cost oocPc nextSt
      refine ⟨fun h => ?_, fun _ _ h => ?_⟩
      · unfold stepMacroCond at h; dsimp only at h; split at h; · split at h <;> cases h
        split at h; · injection h with h; subst h; rfl
        cases h
      · unfold stepMacroCond at h; dsimp only at h; split at h; · split at h <;> cases h
        split at h; · cases h
        injection h with _ h _; subst h; rfl
    have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} {P : Prop},
        (stepMacroFaultAt st slotIdx code fvm memAt = .cont st' → P) ∧
        (∀ e sv, stepMacroFaultAt st slotIdx code fvm memAt = .contSpan e st' sv → P) := by
      intro _ _ _ _ _; refine ⟨fun h => ?_, fun _ _ h => ?_⟩
      · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
      · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    simp only [stepOpView, stepMacroOp, HasFlowEdge, hop, IrOpView.slotSpan]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      dsimp only [stepMacroFixed]; exact hmc
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      dsimp only; exact hmc
    | constUdiv64 =>
      dsimp only [stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc
    | constUdiv32 =>
      dsimp only [stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc
    | pubkeyEqBranch =>
      dsimp only
      let stride : Nat := if span == 0 then 1 else span.toNat
      have hdest : ∀ (taken : Bool),
          (if taken then ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat
           else st.vm.pc + stride) =
            ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat ∨
          (if taken then ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat
           else st.vm.pc + stride) =
            st.vm.pc + stride := fun taken => by cases taken <;> simp
      split
      · split
        · refine ⟨fun h => ?_, fun _ _ h => ?_⟩
          · rw [hmc.1 h]; exact hdest _
          · rw [hmc.2 _ _ h]; exact hdest _
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · refine ⟨fun h => ?_, fun _ _ h => ?_⟩
            · rw [hmc.1 h]; exact hdest _
            · rw [hmc.2 _ _ h]; exact hdest _
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      dsimp only
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩; injection h with _ h _; subst h; rfl
    | winStorePair64 =>
      dsimp only
      have hcold : ∀ {r1 r2 : UInt8} {nextPc : Nat},
          (stepWinStorePairCold p st r1 r2 nextPc = .cont st' → st'.vm.pc = nextPc) ∧
          (∀ e sv, stepWinStorePairCold p st r1 r2 nextPc = .contSpan e st' sv → st'.vm.pc = nextPc) := by
        intro r1 r2 nextPc; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact hmf
            refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩; injection h with _ h _; subst h; rfl
          | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩; injection h with _ h _; subst h; rfl
        · exact hcold
      · exact hcold

private theorem decodeAtWithMode_call_rawOpcode_dce (ver : Version) (raw : ByteArray) (pc : Nat)
    (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver raw pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    let off := 8 * pc
    off < raw.size ∧ (raw.get! off = 0x85 ∨ raw.get! off = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord raw pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < raw.size := by omega
      have hopc : raw.get! (8 * pc) = w.opc := by
        have hcomm : pc * 8 = 8 * pc := Nat.mul_comm pc 8
        rw [← hw]; dsimp only; rw [hcomm]
      refine ⟨hoff, ?_⟩
      rw [hopc]; dsimp only at hdec
      split at hdec
      all_goals first
        | (left; assumption)
        | (right; assumption)
        | (rcases hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (repeat (first | split at hdec | cases hdec)))
    · cases hr

private theorem stepOpView_ofInsn_cold_step_dce (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (insn : Insn) {st st' : PackedIrState} (hwf : RegsWf st.vm) :
    (stepOpView p sys (IrOpView.ofInsn insn) st true = .cont st' →
      st'.coldMidBlock = !p.isLeader st'.vm.pc ∧
      (st'.vm.frames = st.vm.frames ∨
       (0 < st.vm.frames.size ∧ st'.vm.frames = st.vm.frames.pop) ∨
       (((∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) ∧
        ∃ f, f.returnPc = st.vm.pc + 1 ∧ st'.vm.frames = st.vm.frames.push f))) ∧
    (∀ e sv, stepOpView p sys (IrOpView.ofInsn insn) st true = .contSpan e st' sv → False) := by
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | endian _ _ | lddw _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | ldx _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, Or.inl rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], Or.inl rfl⟩
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inl ⟨tgt, rfl⟩, _, rfl, rfl⟩)⟩
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hfr := (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).2.2
      exact ⟨by simp [PackedIrState.clearWins], Or.inl hfr⟩
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inr ⟨r, rfl⟩, _, rfl, rfl⟩)⟩
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · rename_i hpos
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inl ⟨hpos, rfl⟩)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem stepOpView_nonCall_frames_cold_dce (p : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) {st st' : PackedIrState} (hcold : st.coldMidBlock = false)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
      nextSt.coldMidBlock = false → nextSt.vm.frames = st.vm.frames →
      (stepMacroCond st cost oocPc nextSt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro cost oocPc nextSt hnc hnf; refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact ⟨hnc, hnf⟩
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact ⟨hnc, hnf⟩
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {faultVm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro _ _ _ _; refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd rfl (hni tgt)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], rfl⟩
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], rfl⟩
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact ⟨by simp, rfl⟩
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]; exact hmc (by simp) rfl
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h; exact ⟨rfl, rfl⟩
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc hcold rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepMacroOp]; exact hmc hcold rfl
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc hcold rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc hcold rfl
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc hcold rfl
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact hmc rfl rfl
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · exact hmc rfl rfl
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; exact ⟨hcold, rfl⟩
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat) (st' : PackedIrState) (e : Nat) (sv : Nat → VmState),
          (stepWinStorePairCold p st ra rb npc = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
          (stepWinStorePairCold p st ra rb npc = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
        intro ra rb npc _ _ _; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)),
                             fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h))⟩
            exact ⟨fun h => (by cases h), fun h => (by injection h with _ h _; subst h; exact ⟨hcold, rfl⟩)⟩
          | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; exact ⟨hcold, rfl⟩)⟩
        · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩
      · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩

private theorem array_push_get!_lt_dce {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]

private theorem array_push_get!_eq_dce {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem array_pop_get!_dce {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) :
    a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

/-- **Pass B1 (`redundantFrameStoreElimPass`):** Universal zero-validator 1-pass redundant
    writable `[r10 + off]` `.b8` stack-store elimination to `.nop 1` (lockstep `s2 = s1`!). -/
def redundantFrameStoreElimPass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "redundantFrameStoreElim"
  run        := runRedundantFrameStoreElim
  entryPc_eq := fun p => (runRedundantFrameStoreElim_hdr p).entryPc_eq
  wf         := fun p hwf => (runRedundantFrameStoreElim_hdr p).wf hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runRedundantFrameStoreElim
    split
    · rename_i hsz
      let cfg := buildBlockBoundsCfg p
      let flow := buildExactFlow p cfg
      have hflow := buildExactFlow_sound p cfg
      let mprot := buildMacroProtDce p
      let acc := runRedStoreAcc p hsz
      let p' := acc.prog
      have hinv := acc.inv
      let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
        st1 = st2 ∧
        RegsWf st2.vm ∧
        (st2.coldMidBlock = false → st2.vm.pc < p.numSlots →
          storeCacheHolds p (acc.specState.val st2.vm.pc) st2.vm) ∧
        (st2.coldMidBlock = true → flow.hasCallReg = true) ∧
        (∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots →
          IsTrivialTable (acc.specState.val st2.vm.frames[i]!.returnPc))
      apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
      · intro st st2 ⟨hstEq, hregs, hholds, hcrImp, hframes⟩
        subst hstEq
        unfold stepPackedIr
        rw [hinv.hdr.numSlots_eq, hinv.hdr.isLeader_eq, hinv.emptyEq,
            hinv.hdr.version_eq, hinv.hdr.rawText_eq]
        split
        · exact ⟨rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl⟩
          · rename_i hcu hpcGe
            have hpcLt : st.vm.pc < p.numSlots := by omega
            split
            · -- Cold mid-block `rawText` execution
              rename_i hcoldCond
              have hcoldT : st.coldMidBlock = true := by
                simp only [Bool.and_eq_true] at hcoldCond; exact hcoldCond.1
              have hcr : flow.hasCallReg = true := hcrImp hcoldT
              split
              · exact ⟨rfl, rfl⟩
              · cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
                | error _ => exact ⟨rfl, rfl⟩
                | ok insn =>
                  have hcongr : stepOpView p' sys (IrOpView.ofInsn insn) st true =
                      stepOpView p sys (IrOpView.ofInsn insn) st true := by
                    apply stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true
                      hinv.hdr hinv.emptyEq
                    rintro ⟨_, _, _, _, _, _, _, _, _, _, hmac⟩
                    cases insn <;> cases hmac
                  dsimp only; rw [hcongr]
                  cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
                  | halt c v => exact ⟨rfl, rfl⟩
                  | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                  | contSpan e st' sv =>
                    exact False.elim ((stepOpView_ofInsn_cold_step_dce p sys hsys insn (st := st) (st' := st') hregs).2 e sv hres)
                  | cont st' =>
                    have hcoldStep := stepOpView_ofInsn_cold_step_dce p sys hsys insn (st := st) (st' := st') hregs
                    have hregStep := stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) (st := st) (st' := st') true hregs
                    obtain ⟨hcold', hfrCase⟩ := hcoldStep.1 hres
                    refine ⟨rfl, hregStep.1 hres, fun hcF hlt' => ?_, fun _ => hcr, fun i hi hretLt => ?_⟩
                    · have hlead : p.isLeader st'.vm.pc = true := by
                        rw [hcF] at hcold'
                        cases hl : p.isLeader st'.vm.pc
                        · rw [hl] at hcold'; cases hcold'
                        · rfl
                      exact isTrivialTable_holds p (hinv.callRegEmpty hcr st'.vm.pc hlt' hlead) st'.vm
                    · rcases hfrCase with hfeq | ⟨hpos, hfpop⟩ | ⟨hcall, f, hfret, hfpush⟩
                      · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                      · rw [hfpop, Array.size_pop] at hi
                        rw [hfpop, array_pop_get!_dce _ i hi] at hretLt ⊢
                        exact hframes i (by omega) hretLt
                      · rw [hfpush, Array.size_push] at hi
                        by_cases hilt : i < st.vm.frames.size
                        · rw [hfpush, array_push_get!_lt_dce _ _ i hilt] at hretLt ⊢
                          exact hframes i hilt hretLt
                        · have hieq : i = st.vm.frames.size := by omega
                          subst hieq
                          rw [hfpush, array_push_get!_eq_dce, hfret] at hretLt ⊢
                          have hraw := decodeAtWithMode_call_rawOpcode_dce p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                          have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                            unfold rawTextIsCallOpcode
                            simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; exact hraw.2
                          exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hflow.rawCallBarr st.vm.pc hpcLt hrawB hretLt)
            · -- Normal fast-path execution (`coldMidBlock := false`)
              rename_i hnotCold
              let st0 : PackedIrState := { st with coldMidBlock := false }
              have hholds0 : storeCacheHolds p (acc.specState.val st.vm.pc) st.vm := by
                cases hc : st.coldMidBlock with
                | false => exact hholds hc hpcLt
                | true =>
                  have hlead : p.isLeader st.vm.pc = true := by
                    cases hl : p.isLeader st.vm.pc
                    · exfalso; apply hnotCold; simp [hc, hl]
                    · rfl
                  exact isTrivialTable_holds p (hinv.callRegEmpty (hcrImp hc) st.vm.pc hpcLt hlead) st.vm
              have hmacroProt : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
                  p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
                  p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3) := fun hm => by
                have hmp := markMacroTailsDce_spec p p.numSlots 0 (BitSet.empty p.numSlots) st.vm.pc
                  (Nat.zero_le _) (by omega) (BitSet.size_empty p.numSlots) hm
                have hslot : ∀ q, (q < p.numSlots → mprot.test q = true) → p'.getSlot q = p.getSlot q := fun q hq => by
                  by_cases hltq : q < p.numSlots
                  · exact hinv.macroTails q (hq hltq)
                  · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
                    rw [hinv.hdr.slotsSz_eq]
                    have hge : ¬ (16 * q + 16 ≤ p.slots.size) := by rw [hsz]; omega
                    simp [hge]
                exact ⟨hslot _ hmp.1, hslot _ hmp.2⟩
              have hstepEq : stepOpView p' sys (p'.getSlot st.vm.pc) st0 false =
                  stepOpView p sys (p.getSlot st.vm.pc) st0 false := by
                rcases hinv.slotRewritten st.vm.pc hpcLt with heq | hrew
                · rw [heq]
                  exact stepOpView_congr_prog p' p sys (p.getSlot st.vm.pc) st0 false
                    hinv.hdr hinv.emptyEq hmacroProt
                · rw [hrew]
                  exact storeCacheRewriteOp_step p' p sys (acc.specState.val st.vm.pc) st0
                    hinv.hdr hinv.emptyEq hmacroProt hcu hholds0
              rw [hstepEq]
              have hregStep := fun st' => stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) (st := st0) (st' := st') false hregs
              cases hop : p.getSlot st.vm.pc with
              | callImm tgt =>
                cases hres : stepOpView p sys (.callImm tgt) st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv =>
                  simp only [stepOpView] at hres; split at hres; · cases hres
                  split at hres; · cases hres
                  cases hres
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView, IrOpView.slotSpan] at hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  injection hres with hst'; subst hst'
                  have hcb := hflow.callImmBarr st.vm.pc hpcLt tgt hop
                  refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                  · simp only [PackedIrState.clearWins] at hlt' ⊢
                    exact isTrivialTable_holds p (hinv.barrierEmpty tgt.toNat hlt' (hcb.1 hlt')) _
                  · simp only [PackedIrState.clearWins, Array.size_push] at hi; dsimp only [st0] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_lt_dce _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_eq_dce] at hretLt ⊢
                      exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hcb.2 hretLt)
              | callSyscall hash =>
                cases hres : stepOpView p sys (.callSyscall hash) st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv =>
                  simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                  cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } <;> (rw [hs] at hres; cases hres)
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                  cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
                  | halt _ _ => rw [hs] at hres; cases hres
                  | cont vm' =>
                    rw [hs] at hres; injection hres with hst'; subst hst'
                    have hsw := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                    have hsb := hflow.callSysBarr st.vm.pc hpcLt hash hop
                    refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                    · simp only [PackedIrState.clearWins, hsw.2.1] at hlt' ⊢
                      exact isTrivialTable_holds p (hinv.barrierEmpty (st.vm.pc + 1) hlt' (hsb hlt')) _
                    · simp only [PackedIrState.clearWins, hsw.2.2] at hi hretLt ⊢
                      exact hframes i hi hretLt
              | callReg r =>
                have hcr : flow.hasCallReg = true := by
                  cases hf : flow.hasCallReg with
                  | true => rfl
                  | false => exact absurd hop (hflow.noCallReg hf st.vm.pc hpcLt r)
                cases hres : stepOpView p sys (.callReg r) st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv =>
                  simp only [stepOpView] at hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  cases hres
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView, IrOpView.slotSpan] at hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  split at hres; · cases hres
                  injection hres with hst'; subst hst'
                  have hrb := hflow.callRegBarr st.vm.pc hpcLt r hop
                  refine ⟨rfl, hreg', fun hcF hlt' => ?_, fun _ => hcr, fun i hi hretLt => ?_⟩
                  · simp only [PackedIrState.clearWins] at hcF hlt' ⊢; dsimp only [st0] at hcF hlt' ⊢
                    have hlead : p.isLeader ((({ st.vm with cu := st.vm.cu - 1 }.getReg r) - p.cfg.textVaddr).toNat / 8) = true := by
                      cases hl : p.isLeader ((({ st.vm with cu := st.vm.cu - 1 }.getReg r) - p.cfg.textVaddr).toNat / 8)
                      · rw [hl] at hcF; cases hcF
                      · rfl
                    exact isTrivialTable_holds p (hinv.callRegEmpty hcr _ hlt' hlead) _
                  · simp only [PackedIrState.clearWins, Array.size_push] at hi; dsimp only [st0] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_lt_dce _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                      rw [array_push_get!_eq_dce] at hretLt ⊢
                      exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hrb hretLt)
              | exit =>
                cases hres : stepOpView p sys .exit st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | contSpan e st' sv => simp only [stepOpView] at hres; split at hres <;> cases hres
                | cont st' =>
                  have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
                  simp only [stepOpView] at hres; dsimp only [st0] at hres
                  split at hres
                  · rename_i hpos
                    injection hres with hst'; subst hst'
                    refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                    · simp only [PackedIrState.clearWins] at hlt' ⊢
                      change storeCacheHolds p (acc.specState.val st.vm.frames[st.vm.frames.size - 1]!.returnPc) _
                      exact isTrivialTable_holds p (hframes (st.vm.frames.size - 1) (by omega) hlt') _
                    · simp only [PackedIrState.clearWins, Array.size_pop] at hi
                      simp only [PackedIrState.clearWins] at hretLt ⊢
                      rw [array_pop_get!_dce _ i hi] at hretLt ⊢
                      exact hframes i (by omega) hretLt
                  · cases hres
              | _ =>
                have hnoCall : (∀ t, p.getSlot st.vm.pc ≠ .callImm t) ∧
                    (∀ h, p.getSlot st.vm.pc ≠ .callSyscall h) ∧
                    (∀ r, p.getSlot st.vm.pc ≠ .callReg r) ∧ p.getSlot st.vm.pc ≠ .exit := by
                  rw [hop]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
                cases hres : stepOpView p sys _ st0 false with
                | halt c v => exact ⟨rfl, rfl⟩
                | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
                | cont st' =>
                  have hfc := stepOpView_nonCall_frames_cold_dce p sys (p.getSlot st.vm.pc)
                    (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  have hedgeAll := stepOpView_hasFlowEdge_dce p sys st0 st' st.vm.pc rfl
                    hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  obtain ⟨hcF', hfrEq⟩ := hfc.1 (by rw [hop]; exact hres)
                  refine ⟨rfl, (hregStep st').1 (by rw [hop]; exact hres), fun _ hlt' => ?_, fun h => (by rw [hcF'] at h; cases h), fun i hi hretLt => ?_⟩
                  · have hedge : HasFlowEdge p st.vm.pc st'.vm.pc := hedgeAll.1 (by rw [hop]; exact hres)
                    exact (hinv.edgePres st.vm.pc hpcLt st'.vm.pc hlt' hedge sys st0 st' hregs hholds0 rfl).1
                      (by rw [hop]; exact hres) rfl
                  · rw [hfrEq] at hi hretLt ⊢; exact hframes i hi hretLt
                | contSpan e st' sv =>
                  have hfc := stepOpView_nonCall_frames_cold_dce p sys (p.getSlot st.vm.pc)
                    (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  have hedgeAll := stepOpView_hasFlowEdge_dce p sys st0 st' st.vm.pc rfl
                    hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
                  obtain ⟨hcF', hfrEq⟩ := hfc.2 e sv (by rw [hop]; exact hres)
                  refine ⟨rfl, ⟨rfl, (hregStep st').2 e sv (by rw [hop]; exact hres), fun _ hlt' => ?_, fun h => (by rw [hcF'] at h; cases h), fun i hi hretLt => ?_⟩, fun _ => rfl⟩
                  · have hedge : HasFlowEdge p st.vm.pc st'.vm.pc := hedgeAll.2 e sv (by rw [hop]; exact hres)
                    exact (hinv.edgePres st.vm.pc hpcLt st'.vm.pc hlt' hedge sys st0 st' hregs hholds0 rfl).2 e sv
                      (by rw [hop]; exact hres) rfl
                  · rw [hfrEq] at hi hretLt ⊢; exact hframes i hi hretLt
      · refine ⟨rfl, hentry.regsWf, fun _ hlt => ?_, fun h => (by cases h), fun i hi _ => ?_⟩
        · rw [hentry.pc] at hlt ⊢
          exact isTrivialTable_holds p (hinv.barrierEmpty p.entryPc hlt (hflow.entryBarr hlt)) vm
        · rw [hentry.frames] at hi; simp at hi
    · exact OutcomeObsEq.refl _

theorem redundantFrameStoreElimPass_numSlots_eq (p : PackedIrProg) :
    (redundantFrameStoreElimPass.run p).numSlots = p.numSlots :=
  (runRedundantFrameStoreElim_hdr p).numSlots_eq

/-! ## 4. Pass B2: `deadDefElimPass` (`FastLiveness`-Accelerated `LiveRel` Pure-Def DCE → `.nop 1`) -/

/-- Non-trapping 64-bit ALU op check (returns `some _` unconditionally in `evalAlu64`). -/
@[inline] def isPureAlu64Op : AluOp → Bool
  | .div | .mod | .sdiv | .smod => false
  | _ => true

/-- Non-trapping 32-bit ALU op check (returns `some _` unconditionally in `evalAlu32`). -/
@[inline] def isPureAlu32Op : AluOp → Bool
  | .div | .mod | .sdiv | .smod | .uhmul | .shmul | .hor64 => false
  | _ => true

/-- Extract `dst < 10` for any 1-slot pure non-trapping register-defining op (`0xFF` otherwise). -/
@[inline] def pureDefDst (op : IrOpView) : UInt8 :=
  match op with
  | .alu64Imm aop dst _ | .alu64Reg aop dst _ =>
    if isPureAlu64Op aop && dst.toNat < 10 then dst else 0xFF
  | .alu32Imm aop dst _ | .alu32Reg aop dst _ =>
    if isPureAlu32Op aop && dst.toNat < 10 then dst else 0xFF
  | .endian _ dst =>
    if dst.toNat < 10 then dst else 0xFF
  | _ => 0xFF

private theorem evalAlu64_pure_isSome (ver : Version) (aop : AluOp) (isImm : Bool) (a b : UInt64)
    (hp : isPureAlu64Op aop = true) : ∃ v, evalAlu64 ver aop isImm a b = some v := by
  cases aop with
  | div | mod | sdiv | smod => simp [isPureAlu64Op] at hp
  | sub => unfold evalAlu64; dsimp only; split <;> exact ⟨_, rfl⟩
  | _ => unfold evalAlu64; dsimp only; exact ⟨_, rfl⟩

private theorem evalAlu32_pure_isSome (ver : Version) (aop : AluOp) (isImm : Bool) (a b : UInt64)
    (hp : isPureAlu32Op aop = true) : ∃ v, evalAlu32 ver aop isImm a b = some v := by
  cases aop with
  | div | mod | sdiv | smod | uhmul | shmul | hor64 => simp [isPureAlu32Op] at hp
  | mul => unfold evalAlu32; dsimp only; split <;> exact ⟨_, rfl⟩
  | mov => unfold evalAlu32; dsimp only; split <;> exact ⟨_, rfl⟩
  | _ => unfold evalAlu32; dsimp only; exact ⟨_, rfl⟩

/-- Single linear sweep rewriting every dead 1-slot pure register def (`dst < 10` dead at `pc + 1`)
    to `.nop 1` (`0` host machine bytes, `0` cycles, exact `1` CU). -/
private def deadDefSweepLoop (orig : PackedIrProg) (live : ByteArray) :
    Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, prog => prog
  | rem + 1, pc, prog =>
    let op := orig.getSlot pc
    let d := pureDefDst op
    let prog' :=
      if d.toNat < 10 && (getSlotLive live orig.numSlots (pc + 1) &&& regBit d) == 0 then
        prog.setSlot pc (.nop 1)
      else prog
    deadDefSweepLoop orig live rem (pc + 1) prog'

def runDeadDefElim (p : PackedIrProg) : PackedIrProg :=
  if p.slots.size = 16 * p.numSlots then
    let fl := scanProgFlags p
    if fl.hasMacroOp then p
    else
      let (_, live) := computeVerifiedLiveness p fl
      deadDefSweepLoop p live p.numSlots 0 p
  else p

private theorem deadDefSweepLoop_hdr (orig : PackedIrProg) (live : ByteArray) :
    ∀ rem pc prog, ProgHeaderEq prog orig →
      ProgHeaderEq (deadDefSweepLoop orig live rem pc prog) orig
  | 0, _, _, h => h
  | rem + 1, pc, prog, h => by
    unfold deadDefSweepLoop; dsimp only
    apply deadDefSweepLoop_hdr
    split
    · exact h.setSlot pc (.nop 1)
    · exact h

private theorem deadDefSweepLoop_slot (orig : PackedIrProg) (live : ByteArray)
    (hszOrig : orig.slots.size = 16 * orig.numSlots) :
    ∀ rem pc prog q,
      pc + rem ≤ orig.numSlots →
      ProgHeaderEq prog orig →
      (q < pc → (deadDefSweepLoop orig live rem pc prog).getSlot q = prog.getSlot q) ∧
      (pc ≤ q → q < pc + rem →
        (deadDefSweepLoop orig live rem pc prog).getSlot q =
          if (pureDefDst (orig.getSlot q)).toNat < 10 &&
             (getSlotLive live orig.numSlots (q + 1) &&& regBit (pureDefDst (orig.getSlot q))) == 0
          then .nop 1 else prog.getSlot q) ∧
      (pc + rem ≤ q → (deadDefSweepLoop orig live rem pc prog).getSlot q = prog.getSlot q)
  | 0, pc, prog, q, _, _ =>
    ⟨fun _ => rfl, fun h1 h2 => by omega, fun _ => rfl⟩
  | rem + 1, pc, prog, q, hle, hhdr => by
    unfold deadDefSweepLoop; dsimp only
    let cond := (pureDefDst (orig.getSlot pc)).toNat < 10 &&
                (getSlotLive live orig.numSlots (pc + 1) &&& regBit (pureDefDst (orig.getSlot pc))) == 0
    let prog1 := if cond then prog.setSlot pc (.nop 1) else prog
    have hhdr1 : ProgHeaderEq prog1 orig := by
      dsimp only [prog1]; split
      · exact hhdr.setSlot pc (.nop 1)
      · exact hhdr
    have ih := deadDefSweepLoop_slot orig live hszOrig rem (pc + 1) prog1 q (by omega) hhdr1
    have hgetNe : ∀ x, x ≠ pc → prog1.getSlot x = prog.getSlot x := fun x hne => by
      dsimp only [prog1]; split
      · exact PackedIrProg.getSlot_setSlot_ne prog pc x (.nop 1) (Ne.symm hne)
      · rfl
    refine ⟨fun hlt => ?_, fun h1 h2 => ?_, fun hge => ?_⟩
    · rw [ih.1 (by omega), hgetNe q (by omega)]
    · by_cases heq : q = pc
      · subst heq
        rw [ih.1 (by omega)]
        dsimp only [prog1, cond]
        split
        · have h16 : 16 * q + 16 ≤ prog.slots.size := by rw [hhdr.slotsSz_eq, hszOrig]; omega
          exact PackedIrProg.getSlot_setSlot_self prog q (.nop 1) h16 trivial
        · rfl
      · rw [ih.2.1 (by omega) (by omega), hgetNe q heq]
    · rw [ih.2.2 (by omega), hgetNe q (by omega)]

private theorem runDeadDefElim_hdr (p : PackedIrProg) :
    ProgHeaderEq (runDeadDefElim p) p := by
  unfold runDeadDefElim
  split
  · dsimp only; split
    · exact ProgHeaderEq.refl p
    · exact deadDefSweepLoop_hdr p _ p.numSlots 0 p (ProgHeaderEq.refl p)
  · exact ProgHeaderEq.refl p

open FastLiveness

/-- A dead pure definition occupies exactly one slot, just like its replacement.
    The header, both liveness edges (even out of bounds), and call classification
    are unchanged. No such claim is made about the live registers. -/
theorem deadDef_structure (p : PackedIrProg) :
    ProgHeaderEq (runDeadDefElim p) p ∧
    dependencies (runDeadDefElim p) = dependencies p ∧
    scanProgFlags (runDeadDefElim p) = scanProgFlags p := by
  have hdr := runDeadDefElim_hdr p
  refine ⟨hdr, ?_⟩
  let q := runDeadDefElim p
  have slots (i : Nat) : q.getSlot i = p.getSlot i ∨
      (q.getSlot i = .nop 1 ∧ (pureDefDst (p.getSlot i)).toNat < 10) := by
    unfold q runDeadDefElim
    split
    · rename_i h
      dsimp only
      split
      · exact .inl rfl
      · have hs := deadDefSweepLoop_slot p (computeVerifiedLiveness p (scanProgFlags p)).2
          h p.numSlots 0 p i (by omega) (ProgHeaderEq.refl p)
        by_cases hi : i < p.numSlots
        · rw [hs.2.1 (Nat.zero_le i) (by omega)]
          split
          · rename_i ht
            exact .inr ⟨rfl, of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1⟩
          · exact .inl rfl
        · exact .inl (hs.2.2 (by omega))
    · exact .inl rfl
  have hn : q.numSlots = p.numSlots := hdr.numSlots_eq
  have edges (i : Nat) : slotSucc0 q i = slotSucc0 p i ∧ slotSucc1 q i = slotSucc1 p i := by
    unfold slotSucc0 slotSucc1
    rw [hn]
    rcases slots i with h | ⟨h, hd⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h]
      generalize p.getSlot i = op at hd ⊢
      cases op <;> first | exact ⟨rfl, rfl⟩ | simp [pureDefDst] at hd
  have flags (n i : Nat) (fl : ProgFlags) :
      scanProgFlagsLoop q n i fl = scanProgFlagsLoop p n i fl := by
    induction n generalizing i fl with
    | zero => rfl
    | succ n ih =>
      rw [scanProgFlagsLoop, scanProgFlagsLoop, ih]
      congr 1
      rcases slots i with h | ⟨h, hd⟩
      · rw [h]
      · rw [h]
        generalize p.getSlot i = op at hd ⊢
        cases op <;> first | rfl | simp [pureDefDst] at hd
  change dependencies q = _ ∧ scanProgFlags q = _
  constructor
  · unfold dependencies
    rw [hn, funext (fun i => (edges i).1), funext (fun i => (edges i).2)]
  · unfold scanProgFlags
    rw [hn, flags]

/-- Execute one sweep against an existing dependency graph. -/
def sweepWithGraph (p : PackedIrProg) (fl : ProgFlags) (g : CsrPreds)
    (hg : g = dependencies p) : PackedIrProg :=
  if p.slots.size = 16 * p.numSlots then
    if fl.hasMacroOp then p
    else deadDefSweepLoop p (solveWithGraph p fl g hg).2 p.numSlots 0 p
  else p

theorem sweepWithGraph_eq (p : PackedIrProg) (fl : ProgFlags) (g : CsrPreds)
    (hg : g = dependencies p) (hf : fl = scanProgFlags p) :
    sweepWithGraph p fl g hg = runDeadDefElim p := by
  simp only [sweepWithGraph, runDeadDefElim, solveWithGraph_eq, hf]

#trjitt_verify_axioms deadDef_structure
#trjitt_verify_axioms sweepWithGraph_eq

private theorem deadMask_sub_of_slotReq {u outM d liveCur : UInt16}
    (hreq : maskSub ((u ||| (outM &&& ~~~d)) &&& allRegsMask) liveCur)
    (houtAll : (outM &&& allRegsMask) = outM)
    (hdead : (outM &&& d) = 0) :
    maskSub outM liveCur := by
  have h1 : (outM &&& ~~~d) = outM := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hdi := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hdead
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hi, decide_true, Bool.true_and] at hdi ⊢
    cases ho : outM.toBitVec.getLsbD i
    · rfl
    · cases hd : d.toBitVec.getLsbD i
      · rfl
      · rw [ho, hd] at hdi; simp at hdi
  have h2 : maskSub outM ((u ||| (outM &&& ~~~d)) &&& allRegsMask) := by
    rw [h1]
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hai := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) houtAll
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hai ⊢
    cases ho : outM.toBitVec.getLsbD i <;> cases ha : allRegsMask.toBitVec.getLsbD i
    · simp
    · simp
    · simp only [ho, Bool.true_and] at hai
      rw [ha] at hai; cases hai
    · simp
  exact maskSub_trans h2 hreq

private theorem getSlotLive_and_allRegs_dce (live : ByteArray) (n pc : Nat) :
    (getSlotLive live n pc &&& allRegsMask) = getSlotLive live n pc := by
  unfold getSlotLive; split
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
    cases allRegsMask.toBitVec.getLsbD i <;> simp
  · decide

private theorem stepPackedIr_normal_dce (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < prog.numSlots)
    (hcold : ¬ (st.coldMidBlock && !prog.isLeader st.vm.pc) = true) :
    stepPackedIr prog sys st =
      stepOpView prog sys (prog.getSlot st.vm.pc) { st with coldMidBlock := false } false := by
  unfold stepPackedIr
  have hcf : (st.coldMidBlock && !prog.isLeader st.vm.pc) = false := by
    cases hb : (st.coldMidBlock && !prog.isLeader st.vm.pc)
    · rfl
    · exact absurd hb hcold
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hcf, Bool.false_eq_true, ↓reduceIte]

private theorem liveRel_nop_vs_deadDef {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {s2 s1 : PackedIrState} (dst : Reg) (val : UInt64)
    (hR : LiveRel p fl live (fun _ => (.any, .any))
            { s2 with coldMidBlock := false } { s1 with coldMidBlock := false })
    (hdstLt : dst.toNat < 10)
    (hdead : (getSlotLive live p.numSlots (s1.vm.pc + 1) &&& regBit dst) = 0)
    (hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1))
                    (getSlotLive live p.numSlots s1.vm.pc)) :
    LiveRel p fl live (fun _ => (.any, .any))
      { s2 with vm := { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 }, coldMidBlock := false }
      ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 }, coldMidBlock := false }.setReg dst val (s1.vm.pc + 1)) := by
  have hrl : RegAgreeOn (getSlotLive live p.numSlots s1.vm.pc) s2.vm s1.vm := by
    simpa using hR.regsLive
  have hwf1' : RegsWf ({ s1.vm with cu := s1.vm.cu - 1 }.setReg dst val) := by
    unfold RegsWf VmState.setReg; rw [array_set_bang_size]; exact hR.wf1
  refine
    { pcEq := congrArg (· + 1) hR.pcEq
      cuEq := congrArg (· - 1) hR.cuEq
      framesEq := hR.framesEq
      memEq := hR.memEq
      faultVaddrEq := hR.faultVaddrEq
      faultLenEq := hR.faultLenEq
      faultKindEq := hR.faultKindEq
      returnDataEq := hR.returnDataEq
      returnProgramIdEq := hR.returnProgramIdEq
      regsSizeEq := by simp only [PackedIrState.setReg, VmState.setReg, array_set_bang_size]; exact hR.regsSizeEq
      regsHiEq := fun i hi hlt => by
        simp only [PackedIrState.setReg, VmState.setReg] at hlt ⊢
        rw [array_set_bang_size] at hlt
        rw [getElem_bang_set_bang_ne s1.vm.regs dst.toNat i val (by omega)]
        exact hR.regsHiEq i hi hlt
      coldEq := rfl
      coldWinsNone := fun h => by cases h
      wf2 := hR.wf2
      wf1 := hwf1'
      valid2 := PackedIrState.valid_of_vm_update hR.valid2 rfl (memLayoutEq_refl _)
      valid1 := PackedIrState.valid_setReg
        (PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_refl _)) dst val (s1.vm.pc + 1)
      noFrames := hR.noFrames
      noCold := fun _ => rfl
      regsLive := by
        simp only [PackedIrState.setReg, Bool.false_eq_true, ↓reduceIte]
        intro r hr hbit
        have hne : r ≠ dst := fun heq => by subst heq; exact hbit hdead
        change s2.vm.getReg r = ({ s1.vm with cu := s1.vm.cu - 1 }.setReg dst val).getReg r
        rw [vmState_getReg_setReg_ne { s1.vm with cu := s1.vm.cu - 1 } dst r val hne]
        exact regAgreeOn_mono hsub hrl r hr hbit
      winSpec2 := fun _ => ⟨trivial, trivial⟩ }

/-- **Pass B2 (`deadDefElimPass`):** Universal zero-validator backward-liveness pure dead-def
    elimination pass (`FastLiveness`-accelerated, `MacroLiveness.LiveRel`-verified, `0` host bytes!). -/
def deadDefElimPass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "deadDefElim"
  run        := runDeadDefElim
  entryPc_eq := fun p => (runDeadDefElim_hdr p).entryPc_eq
  wf         := fun p hwf => (runDeadDefElim_hdr p).wf hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runDeadDefElim
    by_cases hsz : p.slots.size = 16 * p.numSlots
    · simp only [hsz, ↓reduceIte]
      let fl := scanProgFlags p
      by_cases hmac : fl.hasMacroOp = true
      · simp only [fl, hmac, ↓reduceIte]; exact OutcomeObsEq.refl _
      · have hmacF : fl.hasMacroOp = false := by
          cases hb : fl.hasMacroOp
          · rfl
          · exact absurd hb hmac
        simp only [fl, hmacF, Bool.false_eq_true, ↓reduceIte]
        have hliveSound := computeVerifiedLiveness_sound p fl
        let lv := computeVerifiedLiveness p fl
        let exitMask := lv.1
        let live := lv.2
        let p2 := deadDefSweepLoop p live p.numSlots 0 p
        have hhdrP : ProgHeaderEq p2 p := deadDefSweepLoop_hdr p live p.numSlots 0 p (ProgHeaderEq.refl p)
        have hhdrM : MacroHeaderEq p2 p fl.hasCallReg :=
          { versionEq  := hhdrP.version_eq
            cfgEq      := hhdrP.cfg_eq
            numSlotsEq := hhdrP.numSlots_eq
            entryPcEq  := hhdrP.entryPc_eq
            rawTextEq  := hhdrP.rawText_eq
            leadersEq  := fun _ => hhdrP.leaders_eq }
        have hslot : ∀ q, p2.getSlot q =
            if q < p.numSlots then
              if (pureDefDst (p.getSlot q)).toNat < 10 &&
                 (getSlotLive live p.numSlots (q + 1) &&& regBit (pureDefDst (p.getSlot q))) == 0
              then .nop 1 else p.getSlot q
            else p.getSlot q := fun q => by
          have hs := deadDefSweepLoop_slot p live hsz p.numSlots 0 p q (by omega) (ProgHeaderEq.refl p)
          by_cases hq : q < p.numSlots
          · simp only [hq, ↓reduceIte]; exact hs.2.1 (Nat.zero_le _) (by omega)
          · simp only [hq, ↓reduceIte]; exact hs.2.2 (by omega)
        have hemp : ∀ q, (p2.getSlot q == .empty) = (p.getSlot q == .empty) := fun q => by
          rw [hslot q]; split
          · split
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              cases hop : p.getSlot q with
              | empty => rw [hop] at hcond; exact absurd hcond.1 (by decide)
              | _ => rfl
            · rfl
          · rfl
        let wsSpec : WinSpecFn := fun _ => (.any, .any)
        have hwinOk : ∀ pc op, WinStepOk wsSpec pc op := fun pc op => by
          cases op <;> simp [WinStepOk, wsSpec, WinExpect.le]
        apply packedStepSim_runState (LiveRel p fl live wsSpec)
          (fun _ _ h => liveRel_vmObsEq h) _ fuel { vm := vm } { vm := vm }
          (liveRel_init p fl live wsSpec vm hentry)
        intro s2 s1 hR0
        by_cases hcase : s1.vm.cu ≤ 0 ∨ s1.vm.pc ≥ p.numSlots ∨ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true
        · exact liveStep_boundary_or_cold hhdrM hemp hsys hR0 hcase
        · have hcu : ¬ s1.vm.cu ≤ 0 := fun h => hcase (Or.inl h)
          have hpc : s1.vm.pc < p.numSlots := Nat.lt_of_not_ge fun h => hcase (Or.inr (Or.inl h))
          have hcold : ¬ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true := fun h => hcase (Or.inr (Or.inr h))
          have hlivePc := hliveSound.2.2.2 s1.vm.pc hpc
          by_cases hrew : ((pureDefDst (p.getSlot s1.vm.pc)).toNat < 10 &&
              (getSlotLive live p.numSlots (s1.vm.pc + 1) &&& regBit (pureDefDst (p.getSlot s1.vm.pc))) == 0) = true
          · -- Rewritten dead pure def (`p2` steps `.nop 1`, `p` steps pure ALU/endian!)
            apply packedStepSim_of_lockstep
            have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR0.cuEq ▸ h)
            have hpc2 : s2.vm.pc < p2.numSlots := by rw [hR0.pcEq, hhdrM.numSlotsEq]; exact hpc
            have hcold2 : ¬ (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
              cases hcr : fl.hasCallReg with
              | false => rw [hR0.coldEq, hR0.noCold hcr]; simp
              | true => rw [hR0.coldEq, hR0.pcEq, hhdrM.isLeader_eq hcr]; exact hcold
            rw [stepPackedIr_normal_dce p2 sys s2 hcu2 hpc2 hcold2,
                stepPackedIr_normal_dce p sys s1 hcu hpc hcold]
            have hslot2 : p2.getSlot s2.vm.pc = .nop 1 := by
              rw [hR0.pcEq, hslot s1.vm.pc]; simp [hpc, hrew]
            rw [hslot2]
            have hR := liveRel_clearCold hR0
            have hnotLt2 : ¬ (s2.vm.cu.toInt < ((1 : Nat) : Int)) := by
              have hgt : ¬ s2.vm.cu.toInt ≤ 0 := fun h => hcu2 (Int64.le_iff_toInt_le.mpr h)
              omega
            have hnop2 : stepOpView p2 sys (.nop 1) { s2 with coldMidBlock := false } false =
                .cont { s2 with vm := { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 }, coldMidBlock := false } := by
              have h1 : Int64.ofInt (1 : Nat) = (1 : Int64) := rfl
              have hmax1 : Nat.max 1 (1 : UInt8).toNat = 1 := rfl
              have hmax11 : Nat.max 1 1 = 1 := rfl
              unfold stepOpView stepMacroFixed stepMacroCond
              simp only [IrOpView.slotSpan, Bool.false_and, hmax1, hmax11, hnotLt2, ↓reduceIte, Nat.le_refl, h1]
            rw [hnop2]
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrew
            obtain ⟨hdLt, hdead⟩ := hrew
            cases hop : p.getSlot s1.vm.pc with
            | alu64Imm aop dst imm =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu64Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu64_pure_isSome p.version aop true
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) (sext32To64 imm) hc.1
                unfold slotLiveReq liveSlotUseDef at hlivePc; rw [hop] at hlivePc
                simp only [IrOpView.slotSpan] at hlivePc
                have hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1)) (getSlotLive live p.numSlots s1.vm.pc) := by
                  split at hlivePc <;> exact deadMask_sub_of_slotReq hlivePc (getSlotLive_and_allRegs_dce _ _ _) hdead
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | alu64Reg aop dst src =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu64Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu64_pure_isSome p.version aop false
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) ({ s1.vm with cu := s1.vm.cu - 1 }.getReg src) hc.1
                unfold slotLiveReq liveSlotUseDef at hlivePc; rw [hop] at hlivePc
                simp only [IrOpView.slotSpan] at hlivePc
                have hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1)) (getSlotLive live p.numSlots s1.vm.pc) := by
                  split at hlivePc
                  · exact deadMask_sub_of_slotReq hlivePc (getSlotLive_and_allRegs_dce _ _ _) hdead
                  · split at hlivePc <;> exact deadMask_sub_of_slotReq hlivePc (getSlotLive_and_allRegs_dce _ _ _) hdead
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | alu32Imm aop dst imm =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu32Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu32_pure_isSome p.version aop true
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) (sext32To64 imm) hc.1
                unfold slotLiveReq liveSlotUseDef at hlivePc; rw [hop] at hlivePc
                simp only [IrOpView.slotSpan] at hlivePc
                have hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1)) (getSlotLive live p.numSlots s1.vm.pc) := by
                  split at hlivePc <;> exact deadMask_sub_of_slotReq hlivePc (getSlotLive_and_allRegs_dce _ _ _) hdead
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | alu32Reg aop dst src =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu32Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu32_pure_isSome p.version aop false
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) ({ s1.vm with cu := s1.vm.cu - 1 }.getReg src) hc.1
                unfold slotLiveReq liveSlotUseDef at hlivePc; rw [hop] at hlivePc
                simp only [IrOpView.slotSpan] at hlivePc
                have hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1)) (getSlotLive live p.numSlots s1.vm.pc) := by
                  split at hlivePc
                  · exact deadMask_sub_of_slotReq hlivePc (getSlotLive_and_allRegs_dce _ _ _) hdead
                  · split at hlivePc <;> exact deadMask_sub_of_slotReq hlivePc (getSlotLive_and_allRegs_dce _ _ _) hdead
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | endian k dst =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : dst.toNat < 10
              · simp only [hc, ↓reduceIte] at hdLt hdead
                unfold slotLiveReq liveSlotUseDef at hlivePc; rw [hop] at hlivePc
                simp only [IrOpView.slotSpan] at hlivePc
                have hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1)) (getSlotLive live p.numSlots s1.vm.pc) :=
                  deadMask_sub_of_slotReq hlivePc (getSlotLive_and_allRegs_dce _ _ _) hdead
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
                exact liveRel_nop_vs_deadDef dst _ hR hc hdead hsub
              · simp only [hc, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | _ =>
              rw [hop] at hdLt; dsimp only [pureDefDst] at hdLt; exact absurd hdLt (by decide)
          · -- Untouched slot: handled universally by `MacroLiveness.liveStep_untouched_op`!
            have hsame : p2.getSlot s1.vm.pc = p.getSlot s1.vm.pc := by
              rw [hslot s1.vm.pc]; simp [hpc, hrew]
            exact liveStep_untouched_op hhdrM hemp hsys rfl hmacF ⟨hliveSound.2.1, hliveSound.2.2.1⟩
              hcu hpc hcold hlivePc hR0 hsame (hwinOk s1.vm.pc (p.getSlot s1.vm.pc))
    · simp only [hsz, ↓reduceIte]; exact OutcomeObsEq.refl _

theorem deadDefElimPass_numSlots_eq (p : PackedIrProg) :
    (deadDefElimPass.run p).numSlots = p.numSlots :=
  (runDeadDefElim_hdr p).numSlots_eq

/-! ## 5. Composed Verified Passes (`deadDefAndStoreElimPass`, `copyPropAndDcePass`) -/

/-- **Pass B (`deadDefAndStoreElimPass`):** Redundant writable-frame-store elimination
    followed by `FastLiveness`-accelerated pure dead-def DCE (`0` host bytes for both!). -/
def deadDefAndStoreElimPass : VerifiedPackedPass packedSemantics.runFuel :=
  VerifiedPackedPass.compose redundantFrameStoreElimPass deadDefElimPass

theorem deadDefAndStoreElimPass_numSlots_eq (p : PackedIrProg) :
    (deadDefAndStoreElimPass.run p).numSlots = p.numSlots := by
  dsimp only [deadDefAndStoreElimPass, VerifiedPackedPass.compose]
  rw [deadDefElimPass_numSlots_eq, redundantFrameStoreElimPass_numSlots_eq]

/-- **Full Copy-Prop + Store/Def DCE Pipeline (`copyPropAndDcePass`):**
    `copyPropPass >>> redundantFrameStoreElimPass >>> deadDefElimPass`. -/
def copyPropAndDcePass : VerifiedPackedPass packedSemantics.runFuel :=
  VerifiedPackedPass.compose copyPropPass deadDefAndStoreElimPass

theorem copyPropAndDcePass_numSlots_eq (p : PackedIrProg) :
    (copyPropAndDcePass.run p).numSlots = p.numSlots := by
  dsimp only [copyPropAndDcePass, VerifiedPackedPass.compose]
  rw [deadDefAndStoreElimPass_numSlots_eq, copyPropPass_numSlots_eq]

#trjitt_verify_axioms copyPropPass
#trjitt_verify_axioms copyPropPass_numSlots_eq
#trjitt_verify_axioms writeBytesLE_b8_readU64LE_self
#trjitt_verify_axioms guestMem_storeWithCfg_b8_eq_self_of_writable_load
#trjitt_verify_axioms guestMem_storeWithCfg_writable_of_layout
#trjitt_verify_axioms guestMem_storeWithCfg_b8_idempotent
#trjitt_verify_axioms guestMem_storeWithCfg_b8_disjoint_r10
#trjitt_verify_axioms redundantFrameStoreElimPass
#trjitt_verify_axioms redundantFrameStoreElimPass_numSlots_eq
#trjitt_verify_axioms deadDefElimPass
#trjitt_verify_axioms deadDefElimPass_numSlots_eq
#trjitt_verify_axioms deadDefAndStoreElimPass
#trjitt_verify_axioms deadDefAndStoreElimPass_numSlots_eq
#trjitt_verify_axioms copyPropAndDcePass
#trjitt_verify_axioms copyPropAndDcePass_numSlots_eq

end Trjitt.Ir.DeadStoreAndCopyDce
