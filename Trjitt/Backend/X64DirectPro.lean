/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.MachPlan

/-!
# The prologues of direct callees

A direct call goes to a prologue in front of the first block of its callee, which falls into the block. Each such
prologue has a label id of its own: `buildDirectProMap` numbers them from `base`, one for every block that starts at the
target of a direct call. `buildDirectProMap_ok` says that the ids lie in `[base, base + count)`, that no two callees share
one, and that every valid target that starts a block has one.
-/

namespace Trjitt.Backend.X64DirectPro

open Trjitt.Ir Trjitt.Sbpf

private theorem toUInt32_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n :=
  UInt32.toNat_ofNat_of_lt h

/-- Mark `t.toNat` with 1 for every valid direct call `.callImm t` in `[0, k)`. -/
def collectDirectCallees (ir : PackedIrProg) : Nat → ByteArray → ByteArray
  | 0, flags => flags
  | pc + 1, flags =>
    let flags' :=
      match ir.getSlot pc with
      | .callImm t =>
        let tn := t.toNat
        if tn < flags.size && tn < ir.numSlots && (ir.getSlot tn == .empty) == false then
          flags.set! tn 1
        else flags
      | _ => flags
    collectDirectCallees ir pc flags'

@[inline] private def nonemptyAt (ir : PackedIrProg) (pc : Nat) : Bool :=
  let base := 16 * pc
  if base + 16 ≤ ir.slots.size then (FastByteSlab.baReadU64LE ir.slots base).toUInt8 != 0
  else false

/-- Scan the packed slots backwards, reading just the tag of non-calls.
    The builder still checks the destination, including incomplete slots. -/
private def scanCalls (ir : PackedIrProg) (endOff : Nat) (flags : ByteArray) : ByteArray :=
  if endOff < 16 then flags else
    let pos := endOff - 16
    let flags :=
      if (FastByteSlab.baReadU64LE ir.slots pos).toUInt8 == 15 then
        let t := (FastByteSlab.baReadU64LE ir.slots (pos + 8)).toUInt32.toNat
        if t < flags.size && t < ir.numSlots && nonemptyAt ir t then
          flags.set! t 1
        else flags
      else flags
    scanCalls ir pos flags

private theorem slot_empty (ir : PackedIrProg) (pc : Nat) :
    ((ir.getSlot pc == .empty) == false) = nonemptyAt ir pc := by
  have e : nonemptyAt ir pc = (IrOpView.byte0 (ir.getSlotRaw pc).1 != 0) := by
    rw [PackedIrProg.getSlotRaw_eq_fast]
    unfold nonemptyAt PackedIrProg.getSlotRawFast
    dsimp only
    split <;> rfl
  rw [e]
  unfold PackedIrProg.getSlot IrOpView.decodeSlot
  dsimp only
  generalize IrOpView.byte0 _ = tag
  by_cases h : tag = 0
  · subst tag; rfl
  · rw [bne_iff_ne.mpr h]
    split <;> first | rfl | contradiction

/-- Check the input length once. Even for a truncated slot slab the
    compiled collector has exactly the semantics of the reference loop. -/
private def collectFast (ir : PackedIrProg) (k : Nat) (flags : ByteArray) : ByteArray :=
  if 16 * k ≤ ir.slots.size then scanCalls ir (16 * k) flags
  else collectDirectCallees ir k flags

@[csimp] private theorem collect_eq : collectDirectCallees = collectFast := by
  funext ir k flags
  unfold collectFast
  split
  · rename_i h
    induction k generalizing flags with
    | zero => rw [collectDirectCallees, scanCalls]; rfl
    | succ k ih =>
      rw [collectDirectCallees, scanCalls, ite_eq_right (by omega),
          show 16 * (k + 1) - 16 = 16 * k by omega]
      dsimp only
      rw [ih _ (by omega)]
      congr 1
      simp only [slot_empty]
      unfold PackedIrProg.getSlot IrOpView.decodeSlot
      rw [PackedIrProg.getSlotRaw_eq_fast]
      have hk : 16 * k + 16 ≤ ir.slots.size := by omega
      simp only [PackedIrProg.getSlotRawFast, hk, ↓reduceIte, IrOpView.byte0, IrOpView.word0]
      generalize (FastByteSlab.baReadU64LE ir.slots (16 * k)).toUInt8 = tag
      by_cases ht : tag = 15
      · subst tag; rfl
      · rw [ite_eq_right (fun e => ht (beq_iff_eq.mp e))]
        split
        · rename_i _ _ heq
          split at heq <;> contradiction
        · rfl
  · rfl

#trjitt_verify_axioms collect_eq

theorem collectDirectCallees_size (ir : PackedIrProg) (k : Nat) (flags : ByteArray) :
    (collectDirectCallees ir k flags).size = flags.size := by
  induction k generalizing flags with
  | zero => rfl
  | succ k ih =>
    unfold collectDirectCallees; dsimp only; rw [ih]
    cases ir.getSlot k <;> try rfl
    dsimp only; split <;> simp

theorem collectDirectCallees_mono (ir : PackedIrProg) (k : Nat) (flags : ByteArray) {q : Nat}
    (h : flags[q]! = 1) : (collectDirectCallees ir k flags)[q]! = 1 := by
  induction k generalizing flags with
  | zero => exact h
  | succ k ih =>
    unfold collectDirectCallees; dsimp only; apply ih
    cases ir.getSlot k <;> try exact h
    rename_i t
    dsimp only; split
    · rename_i hcond
      have hlt : t.toNat < flags.size :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).1
      by_cases eq : t.toNat = q
      · subst eq; rw [ByteArray.getElem!_set!_self _ _ _ hlt]
      · rw [ByteArray.getElem!_set!_ne _ _ _ _ eq]; exact h
    · exact h

theorem collectDirectCallees_mem (ir : PackedIrProg) (k : Nat) (flags : ByteArray)
    {pc : Nat} {t : UInt32} (hpc : pc < k) (hop : ir.getSlot pc = .callImm t)
    (hfl : t.toNat < flags.size) (htn : t.toNat < ir.numSlots)
    (hne : (ir.getSlot t.toNat == .empty) = false) :
    (collectDirectCallees ir k flags)[t.toNat]! = 1 := by
  induction k generalizing flags with
  | zero => omega
  | succ k ih =>
    unfold collectDirectCallees; dsimp only
    by_cases eq : pc = k
    · subst eq
      rw [hop]
      have hcond : (decide (t.toNat < flags.size) && decide (t.toNat < ir.numSlots) &&
          ((ir.getSlot t.toNat == .empty) == false)) = true := by
        rw [hne]; simp [hfl, htn]
      dsimp only
      rw [ite_eq_left hcond]
      exact collectDirectCallees_mono ir pc _ (ByteArray.getElem!_set!_self _ _ _ hfl)
    · apply ih _ (by omega)
      cases ir.getSlot k <;> try exact hfl
      dsimp only; split <;> simp [hfl]

/-- Assign dense fixed target IDs `[base, base + cnt)` to every block start `sp`
    with `flags[sp]! = 1`, scanning block indices `k - 1 .. 0`. -/
def assignProIds (headers : Array X64Stream.Header) (flags : ByteArray) (base : Nat) :
    Nat → Array UInt32 → Nat → Array UInt32 × Nat
  | 0, map, cnt => (map, cnt)
  | i + 1, map, cnt =>
    let sp := headers[i]!.startPc.toNat
    if sp < flags.size && flags[sp]! == 1 && sp < map.size && map[sp]! == 0xFFFFFFFF then
      assignProIds headers flags base i (map.set! sp (base + cnt).toUInt32) (cnt + 1)
    else
      assignProIds headers flags base i map cnt

theorem assignProIds_size (headers : Array X64Stream.Header) (flags : ByteArray) (base k : Nat)
    (map : Array UInt32) (cnt : Nat) :
    (assignProIds headers flags base k map cnt).1.size = map.size ∧
    cnt ≤ (assignProIds headers flags base k map cnt).2 ∧
    (assignProIds headers flags base k map cnt).2 ≤ cnt + k := by
  induction k generalizing map cnt with
  | zero => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
    unfold assignProIds; dsimp only
    split
    · have r := ih (map.set! headers[k]!.startPc.toNat (base + cnt).toUInt32) (cnt + 1)
      refine ⟨by rw [r.1]; simp, by omega, by omega⟩
    · have r := ih map cnt
      refine ⟨r.1, r.2.1, by omega⟩

/-- Once `map[q]! ≠ 0xFFFFFFFF`, `assignProIds` never overwrites `map[q]!`. -/
theorem assignProIds_stable (headers : Array X64Stream.Header) (flags : ByteArray) (base k : Nat)
    (map : Array UInt32) (cnt : Nat) {q : Nat} (hne : map[q]! ≠ 0xFFFFFFFF) :
    (assignProIds headers flags base k map cnt).1[q]! = map[q]! := by
  induction k generalizing map cnt with
  | zero => rfl
  | succ k ih =>
    unfold assignProIds; dsimp only
    split
    · rename_i hcond
      have hff : map[headers[k]!.startPc.toNat]! = 0xFFFFFFFF :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).2
      have hneq : headers[k]!.startPc.toNat ≠ q := fun e => hne (e ▸ hff)
      have hne' : (map.set! headers[k]!.startPc.toNat (base + cnt).toUInt32)[q]! ≠ 0xFFFFFFFF := by
        rw [getElem_bang_set_bang_ne _ _ _ _ hneq]; exact hne
      rw [ih _ _ hne', getElem_bang_set_bang_ne _ _ _ _ hneq]
    · exact ih _ _ hne

/-- Every entry newly written by `assignProIds` lies in `[base + cnt, base + endCnt)`
    and is distinct from any entry written at another step (since `cnt` strictly increases!). -/
theorem assignProIds_range (headers : Array X64Stream.Header) (flags : ByteArray) (base k : Nat)
    (map : Array UInt32) (cnt : Nat)
    (hfit : base + (assignProIds headers flags base k map cnt).2 ≤ 0xFFFFFFFF)
    (hinit : ∀ q, q < map.size → map[q]! ≠ 0xFFFFFFFF → base ≤ map[q]!.toNat ∧ map[q]!.toNat < base + cnt) :
    let res := assignProIds headers flags base k map cnt
    ∀ q, q < map.size → res.1[q]! ≠ 0xFFFFFFFF → base ≤ res.1[q]!.toNat ∧ res.1[q]!.toNat < base + res.2 := by
  induction k generalizing map cnt with
  | zero => exact hinit
  | succ k ih =>
    dsimp only
    unfold assignProIds at hfit ⊢; dsimp only at hfit ⊢
    split at hfit
    · rename_i hcond
      rw [ite_eq_left hcond]
      have hsp : headers[k]!.startPc.toNat < map.size :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).2
      have hge := (assignProIds_size headers flags base k (map.set! headers[k]!.startPc.toNat (base + cnt).toUInt32) (cnt + 1)).2.1
      intro q hq
      have hsz : (map.set! headers[k]!.startPc.toNat (base + cnt).toUInt32).size = map.size := by simp
      apply ih _ (cnt + 1) hfit ?_ q (by rw [hsz]; exact hq)
      intro q' hq' hne'
      rw [hsz] at hq'
      by_cases eq : headers[k]!.startPc.toNat = q'
      · subst eq
        rw [getElem_bang_set_bang_self _ _ _ hsp, toUInt32_toNat_of_lt (by omega)]
        omega
      · rw [getElem_bang_set_bang_ne _ _ _ _ eq] at hne' ⊢
        have r := hinit q' hq' hne'
        omega
    · rename_i hcond
      rw [ite_eq_right hcond]
      exact ih map cnt hfit hinit

/-- Distinct slots never receive the same prologue target ID! -/
theorem assignProIds_inj (headers : Array X64Stream.Header) (flags : ByteArray) (base k : Nat)
    (map : Array UInt32) (cnt : Nat)
    (hfit : base + (assignProIds headers flags base k map cnt).2 ≤ 0xFFFFFFFF)
    (hinitR : ∀ q, q < map.size → map[q]! ≠ 0xFFFFFFFF → base ≤ map[q]!.toNat ∧ map[q]!.toNat < base + cnt)
    (hinitI : ∀ a b, a < map.size → b < map.size → map[a]! ≠ 0xFFFFFFFF → map[a]! = map[b]! → a = b) :
    let res := assignProIds headers flags base k map cnt
    ∀ a b, a < map.size → b < map.size → res.1[a]! ≠ 0xFFFFFFFF → res.1[a]! = res.1[b]! → a = b := by
  induction k generalizing map cnt with
  | zero => exact hinitI
  | succ k ih =>
    dsimp only
    unfold assignProIds at hfit ⊢; dsimp only at hfit ⊢
    split at hfit
    · rename_i hcond
      rw [ite_eq_left hcond]
      have hsp : headers[k]!.startPc.toNat < map.size :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).2
      have hge := (assignProIds_size headers flags base k (map.set! headers[k]!.startPc.toNat (base + cnt).toUInt32) (cnt + 1)).2.1
      have hnew : (base + cnt).toUInt32.toNat = base + cnt := toUInt32_toNat_of_lt (by omega)
      have hsz : (map.set! headers[k]!.startPc.toNat (base + cnt).toUInt32).size = map.size := by simp
      intro a b ha hb
      apply ih _ (cnt + 1) hfit ?_ ?_ a b (by rw [hsz]; exact ha) (by rw [hsz]; exact hb)
      · intro q hq hne
        rw [hsz] at hq
        by_cases eq : headers[k]!.startPc.toNat = q
        · subst eq; rw [getElem_bang_set_bang_self _ _ _ hsp, hnew]; omega
        · rw [getElem_bang_set_bang_ne _ _ _ _ eq] at hne ⊢; have := hinitR q hq hne; omega
      · intro a' b' ha' hb' haNe hab
        rw [hsz] at ha' hb'
        by_cases ea : headers[k]!.startPc.toNat = a'
        · by_cases eb : headers[k]!.startPc.toNat = b'
          · omega
          · subst ea
            rw [getElem_bang_set_bang_self _ _ _ hsp, getElem_bang_set_bang_ne _ _ _ _ eb] at hab
            have hneB : map[b']! ≠ 0xFFFFFFFF := by
              intro hff; rw [hff] at hab
              have : (base + cnt).toUInt32.toNat = (0xFFFFFFFF : UInt32).toNat := congrArg UInt32.toNat hab
              have hffv : (0xFFFFFFFF : UInt32).toNat = 0xFFFFFFFF := rfl
              rw [hnew, hffv] at this; omega
            have hrb := hinitR b' hb' hneB
            have : (base + cnt).toUInt32.toNat = map[b']!.toNat := congrArg UInt32.toNat hab
            rw [hnew] at this; omega
        · by_cases eb : headers[k]!.startPc.toNat = b'
          · subst eb
            rw [getElem_bang_set_bang_ne _ _ _ _ ea, getElem_bang_set_bang_self _ _ _ hsp] at hab
            rw [getElem_bang_set_bang_ne _ _ _ _ ea] at haNe
            have hra := hinitR a' ha' haNe
            have : map[a']!.toNat = (base + cnt).toUInt32.toNat := congrArg UInt32.toNat hab
            rw [hnew] at this; omega
          · rw [getElem_bang_set_bang_ne _ _ _ _ ea] at haNe hab
            rw [getElem_bang_set_bang_ne _ _ _ _ eb] at hab
            exact hinitI a' b' ha' hb' haNe hab
    · rename_i hcond
      rw [ite_eq_right hcond]
      exact ih map cnt hfit hinitR hinitI

/-- Every flagged block start `i < k` gets assigned a valid non-sentinel prologue target ID. -/
theorem assignProIds_hit (headers : Array X64Stream.Header) (flags : ByteArray) (base k : Nat)
    (map : Array UInt32) (cnt : Nat)
    (hfit : base + (assignProIds headers flags base k map cnt).2 ≤ 0xFFFFFFFF)
    {i : Nat} (hi : i < k)
    (hfl : headers[i]!.startPc.toNat < flags.size ∧ flags[headers[i]!.startPc.toNat]! = 1)
    (hmp : headers[i]!.startPc.toNat < map.size) :
    (assignProIds headers flags base k map cnt).1[headers[i]!.startPc.toNat]! ≠ 0xFFFFFFFF := by
  induction k generalizing map cnt with
  | zero => omega
  | succ k ih =>
    unfold assignProIds at hfit ⊢; dsimp only at hfit ⊢
    by_cases eq : i = k
    · subst eq
      by_cases hcur : map[headers[i]!.startPc.toNat]! = 0xFFFFFFFF
      · have hcond : (decide (headers[i]!.startPc.toNat < flags.size) &&
            (flags[headers[i]!.startPc.toNat]! == 1) && decide (headers[i]!.startPc.toNat < map.size) &&
            (map[headers[i]!.startPc.toNat]! == 0xFFFFFFFF)) = true := by
          rw [hfl.2, hcur]; simp [hfl.1, hmp]
        rw [ite_eq_left hcond] at hfit ⊢
        have hge := (assignProIds_size headers flags base i (map.set! headers[i]!.startPc.toNat (base + cnt).toUInt32) (cnt + 1)).2.1
        have hne : (map.set! headers[i]!.startPc.toNat (base + cnt).toUInt32)[headers[i]!.startPc.toNat]! ≠ 0xFFFFFFFF := by
          rw [getElem_bang_set_bang_self _ _ _ hmp]
          intro h
          have : (base + cnt).toUInt32.toNat = (0xFFFFFFFF : UInt32).toNat := congrArg UInt32.toNat h
          have hffv : (0xFFFFFFFF : UInt32).toNat = 0xFFFFFFFF := rfl
          rw [toUInt32_toNat_of_lt (by omega), hffv] at this
          omega
        rw [assignProIds_stable headers flags base i _ _ hne]
        exact hne
      · have hcond : (decide (headers[i]!.startPc.toNat < flags.size) &&
            (flags[headers[i]!.startPc.toNat]! == 1) && decide (headers[i]!.startPc.toNat < map.size) &&
            (map[headers[i]!.startPc.toNat]! == 0xFFFFFFFF)) = false := by
          have : (map[headers[i]!.startPc.toNat]! == 0xFFFFFFFF) = false := beq_false_of_ne hcur
          simp [this]
        rw [ite_eq_right (by rw [hcond]; decide)]
        rw [assignProIds_stable headers flags base i _ _ hcur]
        exact hcur
    · split at hfit
      · rename_i hcond; rw [ite_eq_left hcond]
        exact ih _ (cnt + 1) hfit (by omega) (by simp [hmp])
      · rename_i hcond; rw [ite_eq_right hcond]
        exact ih _ cnt hfit (by omega) hmp

/-- Top-level table of the prologues: `(proMap, numPros)` where `proMap[pc]` is
    the unique fixed target ID in `[base, base + numPros)` or `0xFFFFFFFF`. -/
def buildDirectProMap (ir : PackedIrProg) (headers : Array X64Stream.Header) (base : Nat) :
    Array UInt32 × Nat :=
  let flags := collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots)
  assignProIds headers flags base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0

/-- Prologue target ID of layout block `i`, if block `i` is a direct-call target. -/
@[inline] def proIdAt (proMap : Array UInt32) (headers : Array X64Stream.Header) (i : Nat) :
    Option UInt32 :=
  let sp := headers[i]!.startPc.toNat
  if sp < proMap.size && proMap[sp]! != 0xFFFFFFFF then some proMap[sp]! else none

/-- Complete contract for `buildDirectProMap`: size, boundedness, injectivity across
    distinct block starts, and coverage of every valid `.callImm t` to a block start. -/
theorem buildDirectProMap_ok (ir : PackedIrProg) (headers : Array X64Stream.Header) (base : Nat)
    (hfit : base + (buildDirectProMap ir headers base).2 < 2 ^ 32) :
    let res := buildDirectProMap ir headers base
    res.1.size = ir.numSlots ∧
    res.2 ≤ headers.size ∧
    (∀ q, q < ir.numSlots → res.1[q]! ≠ 0xFFFFFFFF → base ≤ res.1[q]!.toNat ∧ res.1[q]!.toNat < base + res.2) ∧
    (∀ a b, a < ir.numSlots → b < ir.numSlots → res.1[a]! ≠ 0xFFFFFFFF → res.1[a]! = res.1[b]! → a = b) ∧
    (∀ pc i (t : UInt32), pc < ir.numSlots → ir.getSlot pc = .callImm t →
      t.toNat < ir.numSlots → (ir.getSlot t.toNat == .empty) = false →
      i < headers.size → headers[i]!.startPc.toNat = t.toNat →
      ∃ proId, proIdAt res.1 headers i = some proId ∧ res.1[t.toNat]! = proId ∧
        base ≤ proId.toNat ∧ proId.toNat < base + res.2) := by
  unfold buildDirectProMap at hfit ⊢
  dsimp only at hfit ⊢
  have hfit' : base + (assignProIds headers (collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots))
      base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0).2 ≤ 0xFFFFFFFF := by omega
  let flags := collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots)
  have hflSz : flags.size = ir.numSlots := by
    rw [collectDirectCallees_size, zeroByteArray_size]
  have hinitR : ∀ q, q < (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32)).size →
      (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32))[q]! ≠ 0xFFFFFFFF →
      base ≤ (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32))[q]!.toNat ∧
      (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32))[q]!.toNat < base + 0 := by
    intro q hq hne
    rw [getElem!_pos _ q hq, Array.getElem_replicate] at hne
    exact absurd rfl hne
  have hinitI : ∀ a b, a < (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32)).size →
      b < (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32)).size →
      (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32))[a]! ≠ 0xFFFFFFFF →
      (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32))[a]! =
      (Array.replicate ir.numSlots (0xFFFFFFFF : UInt32))[b]! → a = b := by
    intro a _ ha _ hne _
    rw [getElem!_pos _ a ha, Array.getElem_replicate] at hne
    exact absurd rfl hne
  have hsz := assignProIds_size headers flags base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0
  have hrg := assignProIds_range headers flags base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0
    hfit' hinitR
  have hinj := assignProIds_inj headers flags base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0
    hfit' hinitR hinitI
  refine ⟨by rw [hsz.1, Array.size_replicate], by have := hsz.2.2; dsimp only [flags] at this ⊢; omega,
    fun q hq hne => hrg q (by rw [Array.size_replicate]; exact hq) hne,
    fun a b ha hb hne hab => hinj a b (by rw [Array.size_replicate]; exact ha) (by rw [Array.size_replicate]; exact hb) hne hab,
    fun pc i t hpc hop htn hne hi hsp => ?_⟩
  have hfl : flags[t.toNat]! = 1 :=
    collectDirectCallees_mem ir ir.numSlots (zeroByteArray ir.numSlots) hpc hop
      (by rw [zeroByteArray_size]; exact htn) htn hne
  have hhit : (assignProIds headers flags base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0).1[t.toNat]! ≠ 0xFFFFFFFF := by
    rw [← hsp]
    exact assignProIds_hit headers flags base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0
      hfit' hi ⟨by omega, by rw [hsp]; exact hfl⟩ (by rw [Array.size_replicate, hsp]; exact htn)
  have hbnd := hrg t.toNat (by rw [Array.size_replicate]; exact htn) hhit
  refine ⟨_, ?_, rfl, hbnd.1, hbnd.2⟩
  unfold proIdAt
  rw [hsp, hsz.1, Array.size_replicate]
  have hcond : (decide (t.toNat < ir.numSlots) &&
      ((assignProIds headers flags base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0).1[t.toNat]! != 0xFFFFFFFF)) = true := by
    simp [htn, bne_iff_ne, hhit]
  rw [ite_eq_left hcond]

/-- Number of layout blocks in `[0, k)` that have an prologue. -/
def countProIds (proMap : Array UInt32) (headers : Array X64Stream.Header) : Nat → Nat
  | 0 => 0
  | i + 1 => countProIds proMap headers i + if (proIdAt proMap headers i).isSome then 1 else 0

theorem assignProIds_count_le (headers : Array X64Stream.Header) (flags : ByteArray) (base : Nat) :
    ∀ k (map : Array UInt32) (cnt : Nat),
      base + cnt + k < 0xFFFFFFFF →
      (assignProIds headers flags base k map cnt).2 ≤
        cnt + countProIds (assignProIds headers flags base k map cnt).1 headers k
  | 0, _, _, _ => by simp [assignProIds, countProIds]
  | i + 1, map, cnt, hfit => by
    unfold assignProIds countProIds
    dsimp only
    split
    · rename_i hcond
      have hsp : headers[i]!.startPc.toNat < map.size :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).2
      let map1 := map.set! headers[i]!.startPc.toNat (base + cnt).toUInt32
      have hne : map1[headers[i]!.startPc.toNat]! ≠ 0xFFFFFFFF := by
        dsimp only [map1]
        rw [getElem_bang_set_bang_self _ _ _ hsp]
        intro h
        have : (base + cnt).toUInt32.toNat = (0xFFFFFFFF : UInt32).toNat := congrArg UInt32.toNat h
        have hffv : (0xFFFFFFFF : UInt32).toNat = 0xFFFFFFFF := rfl
        rw [toUInt32_toNat_of_lt (by omega), hffv] at this
        omega
      have hstab := assignProIds_stable headers flags base i map1 (cnt + 1) hne
      have hsz := (assignProIds_size headers flags base i map1 (cnt + 1)).1
      have hmap1sz : map1.size = map.size := by simp [map1]
      have hpro : (proIdAt (assignProIds headers flags base i map1 (cnt + 1)).1 headers i).isSome = true := by
        unfold proIdAt; dsimp only
        rw [hsz, hmap1sz, hstab]
        have hc : (decide (headers[i]!.startPc.toNat < map.size) &&
            (map1[headers[i]!.startPc.toNat]! != 0xFFFFFFFF)) = true := by
          simp [hsp, bne_iff_ne, hne]
        rw [ite_eq_left hc]; rfl
      have hpro' : (proIdAt (assignProIds headers flags base i (map.set! headers[i]!.startPc.toNat (base + cnt).toUInt32) (cnt + 1)).1 headers i).isSome = true := hpro
      rw [hpro', ite_eq_left rfl]
      have ih := assignProIds_count_le headers flags base i (map.set! headers[i]!.startPc.toNat (base + cnt).toUInt32) (cnt + 1) (by omega)
      omega
    · have ih := assignProIds_count_le headers flags base i map cnt (by omega)
      omega

theorem buildDirectProMap_count_le (ir : PackedIrProg) (headers : Array X64Stream.Header) (base : Nat)
    (hfit : base + headers.size < 0xFFFFFFFF) :
    (buildDirectProMap ir headers base).2 ≤
      countProIds (buildDirectProMap ir headers base).1 headers headers.size := by
  unfold buildDirectProMap
  have h := assignProIds_count_le headers
    (collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots))
    base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0 (by omega)
  simpa using h

theorem assignProIds_mem_gen (headers : Array X64Stream.Header) (flags : ByteArray) (base : Nat) :
    ∀ k (map : Array UInt32) (cnt : Nat) q,
      q < map.size → (assignProIds headers flags base k map cnt).1[q]! ≠ 0xFFFFFFFF →
      map[q]! ≠ 0xFFFFFFFF ∨ ∃ i, i < k ∧ headers[i]!.startPc.toNat = q
  | 0, _, _, _, _, hne => Or.inl hne
  | i + 1, map, cnt, q, hq, hne => by
    unfold assignProIds at hne; dsimp only at hne
    split at hne
    · rename_i hcond
      have hsp : headers[i]!.startPc.toNat < map.size :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).2
      have hsz : (map.set! headers[i]!.startPc.toNat (base + cnt).toUInt32).size = map.size := by simp
      rcases assignProIds_mem_gen headers flags base i _ (cnt + 1) q (by rw [hsz]; exact hq) hne with h1 | ⟨j, hj, he⟩
      · by_cases eq : headers[i]!.startPc.toNat = q
        · exact Or.inr ⟨i, Nat.lt_succ_self i, eq⟩
        · rw [getElem_bang_set_bang_ne _ _ _ _ eq] at h1
          exact Or.inl h1
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, he⟩
    · rcases assignProIds_mem_gen headers flags base i map cnt q hq hne with h1 | ⟨j, hj, he⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, he⟩

theorem buildDirectProMap_mem (ir : PackedIrProg) (headers : Array X64Stream.Header) (base : Nat)
    (q : Nat) (hq : q < ir.numSlots)
    (hne : (buildDirectProMap ir headers base).1[q]! ≠ 0xFFFFFFFF) :
    ∃ i, i < headers.size ∧ headers[i]!.startPc.toNat = q ∧
      proIdAt (buildDirectProMap ir headers base).1 headers i =
        some (buildDirectProMap ir headers base).1[q]! := by
  have hsz := (assignProIds_size headers
    (collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots))
    base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0).1
  have hmem := assignProIds_mem_gen headers
    (collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots))
    base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0 q
    (by rw [Array.size_replicate]; exact hq) hne
  rcases hmem with hinit | ⟨i, hi, hsp⟩
  · rw [getElem!_pos _ q (by rw [Array.size_replicate]; exact hq), Array.getElem_replicate] at hinit
    exact absurd rfl hinit
  · refine ⟨i, hi, hsp, ?_⟩
    unfold buildDirectProMap at hne
    unfold proIdAt buildDirectProMap
    dsimp only at hne ⊢
    rw [hsp, hsz, Array.size_replicate]
    have hcond : (decide (q < ir.numSlots) &&
        ((assignProIds headers (collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots))
          base headers.size (Array.replicate ir.numSlots 0xFFFFFFFF) 0).1[q]! != 0xFFFFFFFF)) = true := by
      simp [hq, bne_iff_ne, hne]
    exact ite_eq_left hcond

#trjitt_verify_axioms buildDirectProMap_ok
#trjitt_verify_axioms buildDirectProMap_count_le
#trjitt_verify_axioms buildDirectProMap_mem

end Trjitt.Backend.X64DirectPro
