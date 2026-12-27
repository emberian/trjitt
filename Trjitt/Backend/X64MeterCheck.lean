-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64Meter

/-!
# Soundness of the x86-64 meter checker (`X64Emit.Meter.check`)

`Meter.make` chooses a spanning-tree placement of compute-unit charges and tests; nothing is proved
about it. `Meter.check` checks the finished plan, and `Meter.checked` falls back to `Meter.plain`
(every block pays its own cost and tests) if `check` returns `false`.

This module proves:
1. `checked_ok_iff` characterizes when `Meter.checked ir hs callee` satisfies
   `MeterOk ir hs callee`. Every header must have positive cost, including on fallback.
   In particular:
   - Every local edge agrees on the potential `phi` (`behind = m.phi - m.charge + cost`).
   - Every syscall (`.host`), internal call (`.call`), indirect call (`.callx`), and `.exit` ends
     with `behind = 0` (exact compute meter), and every callee entry and `ir.entryPc` has `phi = 0`.
   - Every test-free path strictly increases `run` up to `bound = 1024`, and any untested callee is a
     leaf with `out ≤ bound`.
2. `scanOf_sure_pos`: `1 ≤ (scanOf ir h).2` for every block.
3. The `stackRank` lemmas prove strict decrease under the stated test, cost and
   leaf conditions for local edges, leaf calls and exits.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64MeterCheck

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit.Meter

/-! ## 1. Minimum operation cost and `scan` -/

theorem decodeMacroCuX64_pos (raw : UInt8) : 1 ≤ decodeMacroCuX64 raw := by
  unfold decodeMacroCuX64
  split
  · omega
  · rename_i hne
    have h0 : raw.toNat ≠ 0 := fun h => hne (beq_iff_eq.mpr (UInt8.toNat_inj.mp h))
    omega

theorem minCuOf_pos (op : IrOpView) : 1 ≤ minCuOf op := by
  cases op with
  | nop c =>
    simp only [minCuOf, IrOpView.maxCu]
    by_cases hc : c = 0
    · simp [hc]
    · have hne : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : c.toNat ≠ 0 := fun h => hc (UInt8.toNat_inj.mp h)
      omega
  | macroOp _ _ ct ca _ _ _ _ _ _ =>
    simp only [minCuOf]
    exact Nat.le_min.mpr ⟨decodeMacroCuX64_pos ct, decodeMacroCuX64_pos ca⟩
  | _ =>
    simp only [minCuOf, IrOpView.maxCu]
    omega

theorem minCuOf_le_maxCu (op : IrOpView) : minCuOf op ≤ op.maxCu := by
  cases op with
  | macroOp _ _ ct ca _ _ _ _ _ _ =>
    unfold minCuOf IrOpView.maxCu decodeMacroCuX64 IrOpView.decodeMacroCu
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  | _ => exact Nat.le_refl _

theorem scan_sure_pos (ir : PackedIrProg) (endPc : Nat) :
    ∀ (fuel pc cu : Nat) (sure : Option Nat),
      (∀ v, sure = some v → 1 ≤ v) → (fuel = 0 → 1 ≤ cu) →
      1 ≤ (scan ir endPc fuel pc cu sure).2
  | 0, _, cu, none, _, h0 => h0 rfl
  | 0, _, _, some v, hs, _ => hs v rfl
  | fuel + 1, pc, cu, sure, hs, _ => by
    unfold scan
    dsimp only
    have hmin := minCuOf_pos (ir.getSlot pc)
    have hs' : ∀ v, (if sure.isNone && mayFault (ir.getSlot pc) then some (cu + 1) else sure) = some v → 1 ≤ v := by
      intro v hv
      split at hv
      · cases hv; omega
      · exact hs v hv
    split
    · exact scan_sure_pos ir endPc fuel _ _ _ hs' (fun _ => by omega)
    · cases h : (if sure.isNone && mayFault (ir.getSlot pc) then some (cu + 1) else sure) with
      | none => exact Nat.le_trans hmin (Nat.le_add_left _ _)
      | some v => exact hs' v h

theorem scanOf_sure_pos (ir : PackedIrProg) (h : X64Stream.Header) :
    1 ≤ (scanOf ir h).2 :=
  scan_sure_pos ir h.endPc.toNat _ h.startPc.toNat 0 none (fun _ hv => by cases hv) (fun h0 => by omega)

/-! ## 2. Block-index map built by `Meter.check` -/

theorem fold_idx_size (ir : PackedIrProg) (hs : Array X64Stream.Header) :
    ∀ (k : Nat) (hk : k ≤ hs.size),
      (Nat.fold k (fun i _ idx => idx.set! hs[i]!.startPc.toNat i) (Array.replicate (ir.numSlots + 1) hs.size)).size =
        ir.numSlots + 1
  | 0, _ => by simp [Nat.fold]
  | k + 1, hk => by
    rw [Nat.fold_succ]
    simp only [Array.size_set!]
    exact fold_idx_size ir hs k (by omega)

theorem fold_idx_bound (ir : PackedIrProg) (hs : Array X64Stream.Header) :
    ∀ (k : Nat) (hk : k ≤ hs.size) (pc : Nat),
      let idx := Nat.fold k (fun i _ idx => idx.set! hs[i]!.startPc.toNat i) (Array.replicate (ir.numSlots + 1) hs.size)
      (blockAt idx hs.size pc < hs.size →
        let j := blockAt idx hs.size pc
        j < k ∧ hs[j]!.startPc.toNat = pc)
  | 0, _, pc => by
    dsimp only [Nat.fold, blockAt]
    by_cases hpc : pc < ir.numSlots + 1
    · rw [Array.getElem?_eq_getElem (by simp; exact hpc)]
      simp
    · rw [Array.getElem?_eq_none (by simp; omega)]
      simp
  | k + 1, hk, pc => by
    dsimp only [Nat.fold]
    have hsz : (Nat.fold k (fun i _ idx => idx.set! hs[i]!.startPc.toNat i)
        (Array.replicate (ir.numSlots + 1) hs.size)).size = ir.numSlots + 1 :=
      fold_idx_size ir hs k (by omega)
    have ih := fold_idx_bound ir hs k (by omega) pc
    generalize hprev : Nat.fold k (fun i _ idx => idx.set! hs[i]!.startPc.toNat i)
      (Array.replicate (ir.numSlots + 1) hs.size) = prev at hsz ih ⊢
    dsimp only [blockAt] at ih ⊢
    by_cases hlt : hs[k]!.startPc.toNat < prev.size
    · by_cases heq : pc = hs[k]!.startPc.toNat
      · subst heq
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hlt),
            Array.getElem_setIfInBounds_self]
        intro _
        exact ⟨Nat.lt_succ_self k, rfl⟩
      · have hget : (prev.set! hs[k]!.startPc.toNat k)[pc]? = prev[pc]? := by
          rw [Array.set!_eq_setIfInBounds]
          by_cases hp : pc < prev.size
          · rw [Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hp),
                Array.getElem?_eq_getElem hp,
                Array.getElem_setIfInBounds_ne _ (Ne.symm heq)]
          · rw [Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; omega),
                Array.getElem?_eq_none (by omega)]
        rw [hget]
        intro hj
        obtain ⟨h1, h2⟩ := ih hj
        exact ⟨by omega, h2⟩
    · have hget : (prev.set! hs[k]!.startPc.toNat k)[pc]? = prev[pc]? := by
        rw [Array.set!_eq_setIfInBounds]
        by_cases hp : pc < prev.size
        · rw [Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hp),
              Array.getElem?_eq_getElem hp,
              Array.getElem_setIfInBounds_ne _ (by omega)]
        · rw [Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; omega),
              Array.getElem?_eq_none (by omega)]
      rw [hget]
      intro hj
      obtain ⟨h1, h2⟩ := ih hj
      exact ⟨by omega, h2⟩

theorem index_lt_spec (ir : PackedIrProg) (hs : Array X64Stream.Header) {pc : Nat}
    (h : blockAt (index ir hs) hs.size pc < hs.size) :
    hs[blockAt (index ir hs) hs.size pc]!.startPc.toNat = pc :=
  (fold_idx_bound ir hs hs.size (Nat.le_refl _) pc h).2

/-! ## 3. The verified meter specification `MeterOk` -/

/-- Agreement on a local control-flow edge from block `m` (with residual potential `behind` and
    post-block untested cost `after`) to target slot `t`. -/
def EdgeOk (hs : Array X64Stream.Header) (ms : Array At) (m : At) (behind : Int) (after t : Nat) : Prop :=
  (∀ j, j < hs.size → hs[j]!.startPc.toNat = t →
    ms[j]!.phi = behind ∧
    (ms[j]!.test = true ∨ (after ≤ ms[j]!.run ∧ ms[j]!.out = m.out ∧ ms[j]!.leaf = m.leaf))) ∧
  ((∀ j, j < hs.size → hs[j]!.startPc.toNat ≠ t) → behind = 0)

/-- Per-block invariants guaranteed by `Meter.checked ir hs callee` (whether from `Meter.check` or
    from the `Meter.plain` fallback). -/
structure BlockMeterOk (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool)
    (ms : Array At) (i : Nat) : Prop where
  sure_eq      : ms[i]!.sure = (scanOf ir hs[i]!).2
  cost_pos     : 0 < hs[i]!.blockMaxCu.toNat
  phi_bound    : ms[i]!.phi.natAbs ≤ reach
  charge_ge    : -(reach : Int) ≤ ms[i]!.charge
  charge_bound : ms[i]!.charge.natAbs ≤ max reach hs[i]!.blockMaxCu.toNat
  out_bound    : ms[i]!.out ≤ 255 * ir.numSlots
  run_bound    : ms[i]!.test = true ∨ ms[i]!.run + hs[i]!.blockMaxCu.toNat ≤ bound
  entry_phi    : (callee hs[i]!.startPc.toNat = true ∨ hs[i]!.startPc.toNat = ir.entryPc) → ms[i]!.phi = 0
  callee_test  : callee hs[i]!.startPc.toNat = true →
                   ms[i]!.test = true ∨ (ms[i]!.leaf = true ∧ ms[i]!.out ≤ bound)
  end_ok       :
    let h := hs[i]!
    let m := ms[i]!
    let cost := h.blockMaxCu.toNat
    let behind : Int := m.phi - m.charge + cost
    let before := if m.test then 0 else m.run
    match (scanOf ir h).1 with
    | .jump t => EdgeOk hs ms m behind (before + cost) t
    | .cond t e => EdgeOk hs ms m behind (before + cost) t ∧ EdgeOk hs ms m behind (before + cost) e
    | .call t r =>
        m.leaf = false ∧ behind = 0 ∧
        (∀ j, j < hs.size → hs[j]!.startPc.toNat = t →
          EdgeOk hs ms m 0 (before + cost + if !ms[j]!.test then ms[j]!.out else 0) r) ∧
        ((∀ j, j < hs.size → hs[j]!.startPc.toNat ≠ t) → EdgeOk hs ms m 0 (before + cost) r)
    | .callx r => m.leaf = false ∧ m.test = true ∧ behind = 0 ∧ EdgeOk hs ms m 0 (before + cost) r
    | .host r => behind = 0 ∧ EdgeOk hs ms m 0 0 r
    | .exit => behind = 0 ∧ (m.leaf = false ∨ before + cost ≤ m.out)

/-- Whole-program meter soundness. -/
structure MeterOk (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool)
    (ms : Array At) : Prop where
  size  : ms.size = hs.size
  block : ∀ i, i < hs.size → BlockMeterOk ir hs callee ms i

/-! ## 4. Soundness of `Meter.plain`, `Meter.check`, and `Meter.checked` -/

theorem plain_ok (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool)
    (hpos : ∀ i, i < hs.size → 0 < hs[i]!.blockMaxCu.toNat) :
    MeterOk ir hs callee (plain ir hs) := by
  refine ⟨by simp [plain], fun i hi => ?_⟩
  have hget : ∀ k, k < hs.size → (plain ir hs)[k]! =
      { charge := (hs[k]!.blockMaxCu.toNat : Int), test := true, sure := (scanOf ir hs[k]!).2 } := fun k hk => by
    unfold plain
    rw [getElem!_pos _ k (by simp [hk]), Array.getElem_map, getElem!_pos _ k hk]
  have hgi := hget i hi
  have hcost := hpos i hi
  have hbehind : (plain ir hs)[i]!.phi - (plain ir hs)[i]!.charge + (hs[i]!.blockMaxCu.toNat : Int) = 0 := by
    rw [hgi]; dsimp only; omega
  have hedge : ∀ after t, EdgeOk hs (plain ir hs) (plain ir hs)[i]! 0 after t := fun after t =>
    ⟨fun j hj _ => by rw [hget j hj]; exact ⟨rfl, .inl rfl⟩, fun _ => rfl⟩
  refine
    { sure_eq := by rw [hgi]
      cost_pos := hcost
      phi_bound := by rw [hgi]; change (0 : Nat) ≤ reach; exact Nat.zero_le _
      charge_ge := by rw [hgi]; dsimp only; omega
      charge_bound := by rw [hgi]; dsimp only; rw [Int.natAbs_natCast]; exact Nat.le_max_right _ _
      out_bound := by rw [hgi]; exact Nat.zero_le _
      run_bound := .inl (by rw [hgi])
      entry_phi := fun _ => by rw [hgi]
      callee_test := fun _ => .inl (by rw [hgi])
      end_ok := ?_ }
  dsimp only
  rw [hbehind]
  cases (scanOf ir hs[i]!).1 with
  | jump t => exact hedge _ t
  | cond t e => exact ⟨hedge _ t, hedge _ e⟩
  | call t r =>
    refine ⟨by rw [hgi], rfl, fun j _ _ => hedge _ r, fun _ => hedge _ r⟩
  | callx r => exact ⟨by rw [hgi], by rw [hgi], rfl, hedge _ r⟩
  | host r => exact ⟨rfl, hedge _ r⟩
  | exit => exact ⟨rfl, .inl (by rw [hgi])⟩

private theorem nat_all_true : ∀ (n : Nat) (f : (i : Nat) → i < n → Bool),
    Nat.all n f = true → ∀ i (hi : i < n), f i hi = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, f, h, i, hi => by
    unfold Nat.all at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · subst he; exact h.2
    · exact nat_all_true n (fun k hk => f k (Nat.lt_succ_of_lt hk)) h.1 i (by omega)

private theorem blockOk_self {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool}
    {ms : Array At} {idx : Array Nat} {es : End × Nat} {i : Nat}
    (hb : blockOk ir hs callee ms idx es i = true) :
    blockAt idx hs.size hs[i]!.startPc.toNat = i := by
  unfold blockOk at hb
  dsimp only at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.1.1.1.1.1.1.1

private theorem step_of_bool {hs : Array X64Stream.Header} {ms : Array At} {idx : Array Nat}
    (hself : ∀ k, k < hs.size → blockAt idx hs.size hs[k]!.startPc.toNat = k)
    (hbnd : ∀ pc, blockAt idx hs.size pc < hs.size → hs[blockAt idx hs.size pc]!.startPc.toNat = pc)
    {m : At} {behind : Int} {after t : Nat}
    (hs_ok : (let j := blockAt idx hs.size t
      if j < hs.size then
        let k := ms[j]!
        k.phi == behind && k.out == m.out && k.leaf == m.leaf && k.room after
      else behind == 0) = true) :
    EdgeOk hs ms m behind after t := by
  dsimp only at hs_ok
  constructor
  · intro j hj hpc
    have hidx : blockAt idx hs.size t = j := by rw [← hpc]; exact hself j hj
    rw [hidx, if_pos hj] at hs_ok
    simp only [Bool.and_eq_true, beq_iff_eq, At.room, Bool.or_eq_true, decide_eq_true_eq] at hs_ok
    exact ⟨hs_ok.1.1.1, hs_ok.2.imp_right fun hle => ⟨hle, hs_ok.1.1.2, hs_ok.1.2⟩⟩
  · intro hnone
    by_cases hlt : blockAt idx hs.size t < hs.size
    · exact absurd (hbnd t hlt) (hnone _ hlt)
    · rw [if_neg hlt] at hs_ok
      exact beq_iff_eq.mp hs_ok

theorem check_ok (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) (ends : Array (End × Nat)) (ms : Array At)
    (hends : ∀ i, i < hs.size → ends[i]! = scanOf ir hs[i]!) (h : check ir hs callee ends ms = true) :
    MeterOk ir hs callee ms := by
  unfold check at h
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hsz, hall⟩ := h
  have hall' := nat_all_true hs.size _ hall
  have hself : ∀ k, k < hs.size → blockAt (index ir hs) hs.size hs[k]!.startPc.toNat = k :=
    fun k hk => blockOk_self (hall' k hk)
  have hbnd : ∀ pc, blockAt (index ir hs) hs.size pc < hs.size →
      hs[blockAt (index ir hs) hs.size pc]!.startPc.toNat = pc :=
    fun pc hp => index_lt_spec ir hs hp
  refine ⟨hsz, fun i hi => ?_⟩
  have hb := hall' i hi
  rw [hends i hi] at hb
  unfold blockOk at hb
  dsimp only at hb
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsure⟩, hpos⟩, hrun⟩, hphi⟩, hchg⟩, hout⟩, hentry⟩, hcal⟩, hend⟩ := hb
  have hrun' : ms[i]!.test = true ∨ ms[i]!.run + hs[i]!.blockMaxCu.toNat ≤ bound := by
    cases ht : ms[i]!.test
    · rw [ht] at hrun; exact .inr hrun
    · exact .inl rfl
  refine
    { sure_eq := hsure
      cost_pos := hpos
      phi_bound := hphi
      charge_ge := by omega
      charge_bound := Nat.le_trans hchg (Nat.le_max_left _ _)
      out_bound := hout
      run_bound := hrun'
      entry_phi := fun he => by
        rcases hentry with hf | hp
        · rcases he with h1 | h2
          · simp [h1] at hf
          · simp [h2] at hf
        · exact hp
      callee_test := fun hc => by
        rcases hcal with (hf | ht) | hr
        · simp [hc] at hf
        · exact .inl ht
        · exact .inr hr
      end_ok := ?_ }
  dsimp only
  cases hes : (scanOf ir hs[i]!).1 with
  | jump t =>
    rw [hes] at hend
    exact step_of_bool hself hbnd hend
  | cond t e =>
    rw [hes] at hend
    rw [Bool.and_eq_true] at hend
    exact ⟨step_of_bool hself hbnd hend.1, step_of_bool hself hbnd hend.2⟩
  | call t r =>
    rw [hes] at hend
    dsimp only at hend
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hend
    obtain ⟨⟨hlf, hbeh⟩, hst⟩ := hend
    refine ⟨hlf, hbeh, fun j hj hpc => ?_, fun hnone => ?_⟩
    · have hidx : blockAt (index ir hs) hs.size t = j := by rw [← hpc]; exact hself j hj
      rw [hidx] at hst
      have heq : (if (j < hs.size ∧ ms[j]!.test = false) then ms[j]!.out else 0) =
          (if (!ms[j]!.test) = true then ms[j]!.out else 0) := by
        cases ms[j]!.test <;> simp [hj]
      rw [heq] at hst
      have h' := step_of_bool hself hbnd hst
      rwa [hbeh] at h'
    · by_cases hlt : blockAt (index ir hs) hs.size t < hs.size
      · exact absurd (hbnd t hlt) (hnone _ hlt)
      · have heq : (if (blockAt (index ir hs) hs.size t < hs.size ∧
            ms[blockAt (index ir hs) hs.size t]!.test = false) then
            ms[blockAt (index ir hs) hs.size t]!.out else 0) = 0 :=
          if_neg fun h => hlt h.1
        rw [heq, Nat.add_zero] at hst
        have h' := step_of_bool hself hbnd hst
        rwa [hbeh] at h'
  | callx r =>
    rw [hes] at hend
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hend
    obtain ⟨⟨⟨hlf, htest⟩, hbeh⟩, hst⟩ := hend
    have h' := step_of_bool hself hbnd hst
    rw [hbeh] at h'
    exact ⟨hlf, htest, hbeh, h'⟩
  | host r =>
    rw [hes] at hend
    simp only [Bool.and_eq_true, beq_iff_eq] at hend
    have h' := step_of_bool hself hbnd hend.2
    rw [hend.1] at h'
    exact ⟨hend.1, h'⟩
  | exit =>
    rw [hes] at hend
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hend
    exact hend

/-- **Soundness of `Meter.checked`**: for any array of positive-cost block headers, `Meter.checked`
    always returns a plan satisfying `MeterOk`. -/
theorem checked_ok (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool)
    (hpos : ∀ i, i < hs.size → 0 < hs[i]!.blockMaxCu.toNat) :
    MeterOk ir hs callee (checked ir hs callee) := by
  unfold checked
  dsimp only
  split
  · rename_i hc
    exact check_ok ir hs callee _ _ (fun i hi => by
      rw [getElem!_pos _ i (by simp [hi]), Array.getElem_map, getElem!_pos _ i hi]) hc
  · exact plain_ok ir hs callee hpos

/-- Positive header costs are necessary even when the checker falls back
    to the plain plan, and sufficient for the checked plan. -/
theorem checked_ok_iff (ir : PackedIrProg) (hs : Array X64Stream.Header) (callee : Nat → Bool) :
    MeterOk ir hs callee (checked ir hs callee) ↔
      ∀ i, i < hs.size → 0 < hs[i]!.blockMaxCu.toNat :=
  ⟨fun ok i hi => (ok.block i hi).cost_pos, checked_ok ir hs callee⟩

/-! ## 5. Exact pre-syscall and pre-exit meter, and bounded overrun measure -/

/-- A syscall leaves zero residual potential in the plan. The corresponding
    machine result is `BlockMeterOk.host_exact` in `X64MeterSim`. -/
theorem BlockMeterOk.host_residual_zero {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool}
    {ms : Array At} {i r : Nat} (h : BlockMeterOk ir hs callee ms i)
    (he : (scanOf ir hs[i]!).1 = .host r) :
    ms[i]!.phi - ms[i]!.charge + hs[i]!.blockMaxCu.toNat = 0 := by
  have hk := h.end_ok
  dsimp only at hk
  rw [he] at hk
  exact hk.1

/-- At every block ending in `.exit`, the residual potential is 0 (`behind = 0`). -/
theorem BlockMeterOk.exit_exact {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool}
    {ms : Array At} {i : Nat} (h : BlockMeterOk ir hs callee ms i)
    (he : (scanOf ir hs[i]!).1 = .exit) :
    ms[i]!.phi - ms[i]!.charge + hs[i]!.blockMaxCu.toNat = 0 := by
  have hk := h.end_ok
  dsimp only at hk
  rw [he] at hk
  exact hk.1

/-- Below `-2 * reach`, both the header debit and the out-of-line comparison fail. -/
theorem BlockMeterOk.tested_fails_of_cu_low {ir : PackedIrProg} {hs : Array X64Stream.Header}
    {callee : Nat → Bool} {ms : Array At} {i : Nat}
    (h : BlockMeterOk ir hs callee ms i) {cu : Int}
    (hlow : cu < -(2 * (reach : Int))) :
    cu - ms[i]!.paid < 0 ∧ cu < ms[i]!.sure := by
  have hp := h.phi_bound
  have hc := h.charge_ge
  have hsure : 1 ≤ ms[i]!.sure := by rw [h.sure_eq]; exact scanOf_sure_pos ir hs[i]!
  unfold At.paid
  omega

/-- The first integer below the cutoff trips both comparisons of a one-unit header. -/
theorem plain_one_below_cutoff (ir : PackedIrProg) :
    let hs : Array X64Stream.Header := #[⟨0, 0, 1, 1⟩]
    let m := (plain ir hs)[0]!
    let cu := -(2 * (reach : Int)) - 1
    m.test = true ∧ cu - m.paid < 0 ∧ cu < m.sure := by
  intro hs m cu
  have ok := plain_ok ir hs (fun _ => false) (by
    intro i hi
    have : i < 1 := hi
    have : i = 0 := by omega
    subst i
    decide)
  have test : m.test = true := by
    unfold m plain
    rw [getElem!_pos _ 0 (by simp [hs]), Array.getElem_map]
  exact ⟨test, (ok.block 0 (by decide)).tested_fails_of_cu_low (cu := cu) (by omega)⟩

/-- Remaining untested budget in one frame: `0` at a tested block (which halts once `cu < -2 * reach`),
    and `bound - m.run` at any untested block. -/
def frameRem (m : At) : Nat :=
  if m.test then 0 else bound - m.run

/-- Single-`Nat` overrun rank once `cu < -2 * reach`, given the current block `m` and the list
    `retStack` of caller return-site blocks:
    - When `m` is a non-leaf: `(frameRem m + sum retStack) * (bound + 1)`.
    - When `m` is a leaf: `(sum retStack) * (bound + 1) + frameRem m`. -/
def stackRank (m : At) (retStack : List At) : Nat :=
  let callers := (retStack.map frameRem).sum
  if m.leaf then callers * (bound + 1) + frameRem m
  else (frameRem m + callers) * (bound + 1)

theorem frameRem_le_bound (m : At) : frameRem m ≤ bound := by
  unfold frameRem; split <;> omega

/-- For untested blocks of the same leaf class, while the source has
    budget left, strict rank decrease is equivalent to strict run growth. -/
theorem stackRank_local_iff (m m' : At) (src : m.test = false) (dst : m'.test = false)
    (leaf : m'.leaf = m.leaf) (room : m.run < bound) (retStack : List At) :
    stackRank m' retStack < stackRank m retStack ↔ m.run < m'.run := by
  have rem : frameRem m = bound - m.run := by simp [frameRem, src]
  have rem' : frameRem m' = bound - m'.run := by simp [frameRem, dst]
  unfold stackRank
  rw [leaf, rem, rem']
  unfold bound at room ⊢
  cases m.leaf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Between two untested blocks with the same leaf flag, increasing
    the run by at least the positive source cost strictly decreases the rank. -/
theorem stackRank_local_lt {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool}
    {ms : Array At} {i j : Nat} (hi : BlockMeterOk ir hs callee ms i)
    (ht_i : ms[i]!.test = false) (ht_j : ms[j]!.test = false)
    (hstep : ms[i]!.run + hs[i]!.blockMaxCu.toNat ≤ ms[j]!.run ∧ ms[j]!.leaf = ms[i]!.leaf)
    (retStack : List At) :
    stackRank ms[j]! retStack < stackRank ms[i]! retStack := by
  have hpos := hi.cost_pos
  have hrb := hi.run_bound.resolve_left (by rw [ht_i]; decide)
  exact (stackRank_local_iff _ _ ht_i ht_j hstep.2 (by omega) retStack).mpr (by omega)

/-- Calling an untested leaf callee `j` from untested non-leaf `i` (returning to block `r`)
    strictly decreases `stackRank`. -/
theorem stackRank_call_leaf_lt {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool}
    {ms : Array At} {i j r : Nat} (hi : BlockMeterOk ir hs callee ms i)
    (ht_i : ms[i]!.test = false) (hlf_i : ms[i]!.leaf = false)
    (hlf_j : ms[j]!.leaf = true)
    (hr : ms[r]!.test = true ∨ ms[i]!.run + hs[i]!.blockMaxCu.toNat ≤ ms[r]!.run)
    (retStack : List At) :
    stackRank ms[j]! (ms[r]! :: retStack) < stackRank ms[i]! retStack := by
  have hpos := hi.cost_pos
  have hrb := hi.run_bound.resolve_left (by rw [ht_i]; decide)
  have hfr_lt : frameRem ms[r]! < frameRem ms[i]! := by
    rcases hr with htr | hrr
    · unfold frameRem; rw [ht_i, htr]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · unfold frameRem; rw [ht_i]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
  have hj_le : frameRem ms[j]! ≤ bound := frameRem_le_bound ms[j]!
  unfold stackRank
  rw [hlf_i, hlf_j]
  simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
  have hsum : frameRem ms[r]! + (retStack.map frameRem).sum + 1 ≤
      frameRem ms[i]! + (retStack.map frameRem).sum := by omega
  have hmul : (frameRem ms[r]! + (retStack.map frameRem).sum + 1) * (bound + 1) ≤
      (frameRem ms[i]! + (retStack.map frameRem).sum) * (bound + 1) :=
    Nat.mul_le_mul_right (bound + 1) hsum
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Returning via `.exit` from an untested block `i` (leaf or non-leaf) to caller return site `r`
    strictly decreases `stackRank`. -/
theorem stackRank_exit_lt {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool}
    {ms : Array At} {i : Nat} (hi : BlockMeterOk ir hs callee ms i)
    (ht_i : ms[i]!.test = false) (r : At) (hr_noleaf : r.leaf = false) (retStack : List At) :
    stackRank r retStack < stackRank ms[i]! (r :: retStack) := by
  have hpos := hi.cost_pos
  have hrb := hi.run_bound.resolve_left (by rw [ht_i]; decide)
  have hfi_pos : 0 < frameRem ms[i]! := by
    unfold frameRem; rw [ht_i]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  unfold stackRank
  rw [hr_noleaf]
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
  cases ms[i]!.leaf <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hsum : frameRem r + (retStack.map frameRem).sum <
        frameRem ms[i]! + (frameRem r + (retStack.map frameRem).sum) := by omega
    exact Nat.mul_lt_mul_of_pos_right hsum (by decide)
  · omega

/-- A guest state doomed to halt `.outOfCompute` via `stepPackedIr` without invoking any syscall
    (leaving `returnData` and `returnProgramId` unchanged, and ending with `cu = 0` whenever
    entered with `0 ≤ st.vm.cu.toInt`). -/
inductive OocDoomed (ir : PackedIrProg) (sys : SyscallHandler) : PackedIrState → VmState → Prop
  | halt {st : PackedIrState} {vm : VmState}
      (h : stepPackedIr ir sys st = .halt .outOfCompute vm)
      (hrd : vm.returnData = st.vm.returnData) (hrp : vm.returnProgramId = st.vm.returnProgramId)
      (hcu : 0 ≤ st.vm.cu.toInt → vm.cu = 0) : OocDoomed ir sys st vm
  | haltSpan {st : PackedIrState} {extra : Nat} {vm : VmState} {sv : Nat → VmState}
      (h : stepPackedIr ir sys st = .haltSpan extra .outOfCompute vm sv)
      (hrd : vm.returnData = st.vm.returnData) (hrp : vm.returnProgramId = st.vm.returnProgramId)
      (hcu : 0 ≤ st.vm.cu.toInt → vm.cu = 0) : OocDoomed ir sys st vm
  | cont {st st' : PackedIrState} {vm : VmState}
      (h : stepPackedIr ir sys st = .cont st')
      (hrd : st'.vm.returnData = st.vm.returnData) (hrp : st'.vm.returnProgramId = st.vm.returnProgramId)
      (hcu : 0 ≤ st.vm.cu.toInt → 0 ≤ st'.vm.cu.toInt)
      (rest : OocDoomed ir sys st' vm) : OocDoomed ir sys st vm
  | contSpan {st st' : PackedIrState} {extra : Nat} {sv : Nat → VmState} {vm : VmState}
      (h : stepPackedIr ir sys st = .contSpan extra st' sv)
      (hrd : st'.vm.returnData = st.vm.returnData) (hrp : st'.vm.returnProgramId = st.vm.returnProgramId)
      (hcu : 0 ≤ st.vm.cu.toInt → 0 ≤ st'.vm.cu.toInt)
      (rest : OocDoomed ir sys st' vm) : OocDoomed ir sys st vm

theorem OocDoomed.side {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {vm : VmState}
    (h : OocDoomed ir sys st vm) :
    vm.returnData = st.vm.returnData ∧ vm.returnProgramId = st.vm.returnProgramId ∧
    (0 ≤ st.vm.cu.toInt → vm.cu = 0) := by
  induction h with
  | halt _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
  | haltSpan _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
  | cont _ h1 h2 h3 _ ih => exact ⟨ih.1.trans h1, ih.2.1.trans h2, fun h => ih.2.2 (h3 h)⟩
  | contSpan _ h1 h2 h3 _ ih => exact ⟨ih.1.trans h1, ih.2.1.trans h2, fun h => ih.2.2 (h3 h)⟩

/-- Generic soundness of `Meter.scan`'s `sure` bound: if every non-faulting op before the end of
    the block advances without faulting (preserving `P` and charging at least `minCuOf`), and any
    non-faulting last op with `cu < minCuOf` halts `.outOfCompute` without calling a syscall, then
    entering with `cu < (scan ...).2` guarantees `OocDoomed`. -/
theorem scan_sure_doomed {ir : PackedIrProg} {sys : SyscallHandler} {endPc : Nat}
    {P : PackedIrState → Prop}
    (hstep : ∀ st, P st → st.vm.pc < endPc → ¬ st.vm.cu ≤ 0 → mayFault (ir.getSlot st.vm.pc) = false →
      st.vm.pc + (ir.getSlot st.vm.pc).slotSpan < endPc →
      (∃ vm, OocDoomed ir sys st vm) ∨
      ∃ st', ((stepPackedIr ir sys st = .cont st') ∨ (∃ d sv, stepPackedIr ir sys st = .contSpan d st' sv)) ∧
        P st' ∧ st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧
        st'.vm.cu.toInt ≤ st.vm.cu.toInt - (minCuOf (ir.getSlot st.vm.pc) : Int) ∧
        (0 ≤ st.vm.cu.toInt → 0 ≤ st'.vm.cu.toInt) ∧
        st'.vm.returnData = st.vm.returnData ∧ st'.vm.returnProgramId = st.vm.returnProgramId)
    (hlast : ∀ st, P st → st.vm.pc < endPc → ¬ st.vm.cu ≤ 0 → mayFault (ir.getSlot st.vm.pc) = false →
      ¬ st.vm.pc + (ir.getSlot st.vm.pc).slotSpan < endPc →
      st.vm.cu.toInt < (minCuOf (ir.getSlot st.vm.pc) : Int) →
      ∃ vm, OocDoomed ir sys st vm) :
    ∀ (fuel pc cu : Nat) (sure : Option Nat) (st : PackedIrState),
      P st → st.vm.pc = pc → pc < endPc →
      (∀ v, sure = some v → v ≤ cu) →
      st.vm.cu.toInt + (cu : Int) < ((scan ir endPc fuel pc cu sure).2 : Int) →
      ∃ vm, OocDoomed ir sys st vm
  | 0, pc, cu, sure, st, _, _, _, hs, hlt => by
    unfold scan at hlt
    dsimp only at hlt
    have hle : st.vm.cu ≤ 0 := by
      rw [Int64.le_iff_toInt_le]
      cases sure with
      | none => dsimp only [Option.getD] at hlt; show st.vm.cu.toInt ≤ 0; omega
      | some v =>
        dsimp only [Option.getD] at hlt
        have := hs v rfl
        show st.vm.cu.toInt ≤ 0; omega
    exact ⟨st.vm, .halt (stepPackedIr_cu_le_zero ir sys st hle) rfl rfl fun h0 => by
      have : st.vm.cu.toInt = 0 := by have h1 := Int64.le_iff_toInt_le.mp hle; rw [Int64.toInt_zero] at h1; omega
      exact Int64.toBitVec_inj.mp (by rw [← BitVec.ofInt_toInt (x := st.vm.cu.toBitVec)]; change BitVec.ofInt 64 st.vm.cu.toInt = 0#64; rw [this]; rfl)⟩
  | fuel + 1, pc, cu, sure, st, hP, hpc, hltPc, hs, hlt => by
    by_cases hle : st.vm.cu ≤ 0
    · exact ⟨st.vm, .halt (stepPackedIr_cu_le_zero ir sys st hle) rfl rfl fun h0 => by
        have : st.vm.cu.toInt = 0 := by have h1 := Int64.le_iff_toInt_le.mp hle; rw [Int64.toInt_zero] at h1; omega
        exact Int64.toBitVec_inj.mp (by rw [← BitVec.ofInt_toInt (x := st.vm.cu.toBitVec)]; change BitVec.ofInt 64 st.vm.cu.toInt = 0#64; rw [this]; rfl)⟩
    have hpos : 0 < st.vm.cu.toInt := by
      have h0 : ¬ st.vm.cu.toInt ≤ 0 := fun h => hle (Int64.le_iff_toInt_le.mpr h)
      omega
    -- First show `sure = none` and `mayFault = false` (otherwise `scan.2 ≤ cu + 1` contradicts `st.vm.cu.toInt ≥ 1`).
    have hscan_le : ∀ (f' pc' cu' v : Nat), (scan ir endPc f' pc' cu' (some v)).2 = v := by
      intro f'
      induction f' with
      | zero => intros; rfl
      | succ f' ih =>
        intro pc' cu' v
        unfold scan; dsimp only
        split
        · exact ih _ _ v
        · rfl
    have hnone : sure = none := by
      cases hs' : sure with
      | none => rfl
      | some v =>
        have hv := hs v hs'
        rw [hs', hscan_le] at hlt
        omega
    subst hnone
    unfold scan at hlt
    dsimp only at hlt
    cases hmf : mayFault (ir.getSlot pc) with
    | true =>
      rw [hmf] at hlt
      simp only [Option.isNone_none, Bool.and_self, ↓reduceIte] at hlt
      split at hlt
      · rw [hscan_le] at hlt; omega
      · dsimp only [Option.getD] at hlt; omega
    | false =>
      rw [hmf] at hlt
      simp only [Option.isNone_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hlt
      split at hlt
      · rename_i hnext
        rcases hstep st hP (hpc ▸ hltPc) hle (hpc ▸ hmf) (hpc ▸ hnext) with hdone | ⟨st', hst, hP', hpc', hcu', hnn', hrd', hrp'⟩
        · exact hdone
        · have ⟨vm, hdoom⟩ := scan_sure_doomed hstep hlast fuel (pc + (ir.getSlot pc).slotSpan)
            (cu + minCuOf (ir.getSlot pc)) none st' hP' (by rw [hpc', hpc]) hnext
            (fun _ h => by cases h) (by rw [hpc] at hcu'; omega)
          rcases hst with hc | ⟨d, sv, hcs⟩
          · exact ⟨vm, .cont hc hrd' hrp' hnn' hdoom⟩
          · exact ⟨vm, .contSpan hcs hrd' hrp' hnn' hdoom⟩
      · rename_i hnot
        dsimp only [Option.getD] at hlt
        exact hlast st hP (hpc ▸ hltPc) hle (hpc ▸ hmf) (hpc ▸ hnot) (by rw [hpc]; omega)

#trjitt_verify_axioms OocDoomed.side
#trjitt_verify_axioms scan_sure_doomed
#trjitt_verify_axioms minCuOf_pos
#trjitt_verify_axioms minCuOf_le_maxCu
#trjitt_verify_axioms scanOf_sure_pos
#trjitt_verify_axioms plain_ok
#trjitt_verify_axioms check_ok
#trjitt_verify_axioms checked_ok_iff
#trjitt_verify_axioms checked_ok
#trjitt_verify_axioms BlockMeterOk.host_residual_zero
#trjitt_verify_axioms BlockMeterOk.exit_exact
#trjitt_verify_axioms BlockMeterOk.tested_fails_of_cu_low
#trjitt_verify_axioms stackRank_local_iff
#trjitt_verify_axioms stackRank_local_lt
#trjitt_verify_axioms stackRank_call_leaf_lt
#trjitt_verify_axioms stackRank_exit_lt

end Trjitt.Backend.X64MeterCheck
