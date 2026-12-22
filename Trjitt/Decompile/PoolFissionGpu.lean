import Trjitt.Decompile.PoolFission

/-!
# Phase 2 off the serial chain: three arithmetic laws for swaps on one pool

`PoolFission` reduces a batch that contends on one pool to `regRun`, a loop over the pool's
reserve words. This file gives the laws that let a data-parallel device run that loop as
scans, and proves each equal to `regRun`.

* **Reciprocal division.** `barrettQuot` divides by multiplying with a reciprocal `2 ^ k / d`
  computed ahead and applying one remainder fix-up. `barrett_exact`: for a numerator of at
  most `2 ^ k` the result is `n / d`. `barrett_k64_needs_small_numerator` shows the bound on
  the numerator is needed.
* **Constant-price bin.** Inside one bin (the active bin of a DLMM, a rung of a prop-AMM)
  Phase 1 fixes every swap's output. `binParallel` is one prefix sum over the outputs, one
  first-index search for the lane that leaves the bin, and one scatter.
  `constant_price_bin_prefix_sound`: it equals `regRun binReduce`.
* **Constant product.** The `x` reserve of a constant-product pool moves by amounts the
  digests fix, so every lane's divisor comes from a scan over `x` that never reads `y`
  (`xScan`; a prefix sum for additive venues, `xScan_additive`), and the reciprocals of the
  divisors are independent of each other. `waveReduce` then steps `y` through the lanes with
  one multiplication and one fix-up each. A lane that fails leaves `x` unchanged, so the
  divisors after it are scanned again. `cpmm_parallel_barrett_reciprocal_sound`: it equals
  `regRun` over the dividing reducer. `splice_needed_witness` shows the second scan is needed.

`exactInKernel` (Raydium CPMM `swap_base_input`), `outFeeKernel` (PumpSwap `sell`) and
`exactOutKernel` (Pump.fun `buy`) instantiate the third law with 128-bit reciprocals and
`u64` reserves. These kernels and `dlmmDigest` are transcriptions of the venues' swap
arithmetic with the rates as parameters; none is lifted from a deployed image. The exact-in
kernel is tied to bytecode in `PoolFissionWitness` (`swap_digest_is_exactIn`). `phase2_bin_prefix` and `phase2_cpmm_wave` state Phase 2 on the bank as one
load, the parallel reducer, and one flush.
-/

namespace Trjitt.Decompile.PoolFission.Gpu
open Trjitt.Decompile.FastLane

/-! ## A. Reciprocal division with one fix-up -/

/-- Division by a precomputed reciprocal `m` with one remainder fix-up. -/
def barrettQuot (k n d m : Nat) : Nat :=
  if d ≤ n - n * m / 2 ^ k * d then n * m / 2 ^ k + 1 else n * m / 2 ^ k

/-- The reciprocal estimate of a quotient is the quotient or one less. -/
theorem barrett_estimate (k n d : Nat) (hd : 0 < d) (hn : n ≤ 2 ^ k) :
    n * (2 ^ k / d) / 2 ^ k ≤ n / d ∧ n / d ≤ n * (2 ^ k / d) / 2 ^ k + 1 := by
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  generalize 2 ^ k = P at hn hP ⊢
  generalize hm : P / d = m
  generalize hh : n * m / P = h
  have h1 : m * d ≤ P := hm ▸ Nat.div_mul_le_self P d
  have h2 : P < d * (m + 1) := hm ▸ Nat.lt_mul_div_succ P hd
  have h3 : h * P ≤ n * m := hh ▸ Nat.div_mul_le_self _ _
  have h4 : n * m < P * (h + 1) := hh ▸ Nat.lt_mul_div_succ _ hP
  constructor
  · rw [Nat.le_div_iff_mul_le hd]
    refine Nat.le_of_mul_le_mul_right ?_ hP
    calc h * d * P = h * P * d := Nat.mul_right_comm ..
      _ ≤ n * m * d := Nat.mul_le_mul_right _ h3
      _ = n * (m * d) := Nat.mul_assoc ..
      _ ≤ n * P := Nat.mul_le_mul_left _ h1
  · have hlt : n / d < h + 2 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      apply Nat.lt_of_not_le
      intro hc
      have a1 : (h + 2) * d * m ≤ n * m := Nat.mul_le_mul_right _ hc
      have a2 : (h + 2) * (P + 1) ≤ (h + 2) * (d * (m + 1)) := Nat.mul_le_mul_left _ h2
      have e1 : (h + 2) * (d * (m + 1)) = (h + 2) * d * m + (h + 2) * d := by
        rw [Nat.mul_add d, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc]
      have e2 : (h + 2) * (P + 1) = h * P + 2 * P + h + 2 := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      have e3 : P * (h + 1) = h * P + P := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega
    omega

/-- **One fix-up is enough** when the numerator is at most `2 ^ k`. -/
theorem barrett_exact (k n d : Nat) (hd : 0 < d) (hn : n ≤ 2 ^ k) :
    barrettQuot k n d (2 ^ k / d) = n / d := by
  obtain ⟨hlo, hhi⟩ := barrett_estimate k n d hd hn
  unfold barrettQuot
  generalize n * (2 ^ k / d) / 2 ^ k = h at hlo hhi ⊢
  have hle : h * d ≤ n := (Nat.le_div_iff_mul_le hd).mp hlo
  split
  · next hc =>
    have : h + 1 ≤ n / d := by
      rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]; omega
    omega
  · next hc =>
    have : n / d < h + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd, Nat.add_mul]; omega
    omega

/-- With a 64-bit reciprocal a 128-bit numerator needs more than one fix-up. -/
theorem barrett_k64_needs_small_numerator :
    barrettQuot 64 (3 * 2 ^ 66) 3 (2 ^ 64 / 3) ≠ 3 * 2 ^ 66 / 3 := by
  decide

/-! ## B. Constant-price bin -/

/-- The bin a batch trades in: its id and its two reserves. -/
structure BinState where
  active : Nat
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- A swap inside a bin after Phase 1: `dy` was fixed from `dx` and the bin price; `live = false`
means Phase 1 already failed it (slippage, balance). -/
structure BinDigest where
  bin : Nat
  live : Bool
  dx : Nat
  dy : Nat
  deriving DecidableEq, Repr

/-- What a swap inside a bin reports. -/
inductive BinOut where
  | filled (dy : Nat)
  | failed
  deriving DecidableEq, Repr

/-- The serial reducer: a failed swap aborts, a swap for another bin or for more than the
reserve goes to the full machine, any other swap moves the reserves by its fixed amounts. -/
def binReduce (s : BinState) (d : BinDigest) : GuardResult BinState BinOut :=
  if d.live = false then .abort .failed
  else if d.bin ≠ s.active then .fallback_full_vm
  else if d.dy ≤ s.y then .fast { s with x := s.x + d.dx, y := s.y - d.dy } (.filled d.dy)
  else .fallback_full_vm

/-- The amount a lane adds to the `x` reserve. -/
def effDx (d : BinDigest) : Nat := if d.live then d.dx else 0

/-- The amount a lane takes from the `y` reserve. -/
def effDy (d : BinDigest) : Nat := if d.live then d.dy else 0

/-- Sum of the first `i` entries (the exclusive prefix sum at lane `i`). -/
def prefixSum (l : List Nat) (i : Nat) : Nat := (l.take i).sum

/-- Lane `i` leaves the bin: it is live and names another bin, or the inclusive prefix sum of the
outputs exceeds the bin's reserve. Each lane decides this from its own prefix sum. -/
def binStops (s : BinState) (ds : List BinDigest) (i : Nat) : Bool :=
  match ds[i]? with
  | some d =>
    d.live && (decide (d.bin ≠ s.active) || decide (s.y < prefixSum (ds.map effDy) (i + 1)))
  | none => false

/-- The first lane that leaves the bin, or the batch length. -/
def binCross (s : BinState) (ds : List BinDigest) : Nat :=
  ((List.range ds.length).find? (binStops s ds)).getD ds.length

/-- One prefix sum, one first-index, one scatter. -/
def binParallel (s : BinState) (ds : List BinDigest) : BinState × List (Bool × BinOut) :=
  ({ s with x := s.x + prefixSum (ds.map effDx) (binCross s ds),
            y := s.y - prefixSum (ds.map effDy) (binCross s ds) },
    (ds.take (binCross s ds)).map fun d =>
      if d.live then (true, .filled d.dy) else (false, .failed))

/-- The reserves after one lane that stays in the bin. -/
def binAfter (s : BinState) (d : BinDigest) : BinState :=
  { s with x := s.x + effDx d, y := s.y - effDy d }

theorem prefixSum_zero (l : List Nat) : prefixSum l 0 = 0 := by simp [prefixSum]

theorem prefixSum_nil (i : Nat) : prefixSum [] i = 0 := by simp [prefixSum]

theorem prefixSum_cons_succ (a : Nat) (l : List Nat) (i : Nat) :
    prefixSum (a :: l) (i + 1) = a + prefixSum l i := by simp [prefixSum]

/-- Whether the first lane leaves the bin. -/
theorem binStops_zero (s : BinState) (d : BinDigest) (ds : List BinDigest) :
    binStops s (d :: ds) 0 = (d.live && (decide (d.bin ≠ s.active) || decide (s.y < d.dy))) := by
  cases hl : d.live <;> simp [binStops, prefixSum, effDy, hl]

/-- A first lane that stays takes at most the reserve. -/
theorem effDy_le_of_stays (s : BinState) (d : BinDigest) (ds : List BinDigest)
    (h0 : binStops s (d :: ds) 0 = false) : effDy d ≤ s.y := by
  rw [binStops_zero] at h0
  unfold effDy
  cases hl : d.live
  · simp
  · simp [hl] at h0
    simp only [↓reduceIte]
    exact h0.2

/-- After a first lane that stays, the later lanes decide as on the remaining batch at the
reserves that lane leaves. -/
theorem binStops_succ (s : BinState) (d : BinDigest) (ds : List BinDigest) (i : Nat)
    (h0 : binStops s (d :: ds) 0 = false) :
    binStops s (d :: ds) (i + 1) = binStops (binAfter s d) ds i := by
  have hle := effDy_le_of_stays s d ds h0
  unfold binStops
  rw [List.getElem?_cons_succ]
  cases ds[i]? with
  | none => rfl
  | some e =>
    have hiff : decide (s.y < prefixSum ((d :: ds).map effDy) (i + 1 + 1)) =
        decide ((binAfter s d).y < prefixSum (ds.map effDy) (i + 1)) := by
      apply decide_eq_decide.mpr
      rw [List.map_cons, prefixSum_cons_succ]
      show s.y < _ ↔ s.y - effDy d < _
      omega
    show (e.live && (decide (e.bin ≠ s.active) || _)) =
      (e.live && (decide (e.bin ≠ s.active) || _))
    rw [hiff]

/-- The crossing lane of a batch from the crossing lane of its tail. -/
theorem binCross_cons (s : BinState) (d : BinDigest) (ds : List BinDigest) :
    binCross s (d :: ds) =
      if binStops s (d :: ds) 0 = true then 0 else binCross (binAfter s d) ds + 1 := by
  unfold binCross
  rw [List.length_cons, List.range_succ_eq_map, List.find?_cons]
  cases h0 : binStops s (d :: ds) 0
  · have hf : (binStops s (d :: ds) ∘ Nat.succ) = binStops (binAfter s d) ds :=
      funext fun i => binStops_succ s d ds i h0
    simp only [List.find?_map, hf, Bool.false_eq_true, ↓reduceIte]
    cases (List.range ds.length).find? (binStops (binAfter s d) ds) <;> simp
  · simp

/-- The serial reducer on a first lane that stays. -/
theorem regRun_bin_pass (s : BinState) (d : BinDigest) (ds rest : List BinDigest)
    (h0 : binStops s (d :: ds) 0 = false) :
    regRun binReduce s (d :: rest) =
      ((regRun binReduce (binAfter s d) rest).1,
        (if d.live then (true, BinOut.filled d.dy) else (false, BinOut.failed)) ::
          (regRun binReduce (binAfter s d) rest).2) := by
  rw [binStops_zero] at h0
  cases hl : d.live
  · have hr : binReduce s d = .abort .failed := by simp [binReduce, hl]
    have ha : binAfter s d = s := by cases s; simp [binAfter, effDx, effDy, hl]
    simp only [regRun, hr, ha]
    simp
  · simp [hl] at h0
    have hr : binReduce s d = .fast (binAfter s d) (.filled d.dy) := by
      simp [binReduce, binAfter, effDx, effDy, hl, h0.1, h0.2]
    simp only [regRun, hr]
    simp

/-- The serial reducer on a first lane that leaves the bin. -/
theorem binReduce_stop (s : BinState) (d : BinDigest) (ds : List BinDigest)
    (h0 : binStops s (d :: ds) 0 = true) : binReduce s d = .fallback_full_vm := by
  rw [binStops_zero] at h0
  unfold binReduce
  cases hl : d.live
  · simp [hl] at h0
  · simp [hl] at h0
    by_cases hb : d.bin = s.active
    · have hy : ¬ d.dy ≤ s.y := by
        have := h0
        simp [hb] at this
        omega
      simp [hb, hy]
    · simp [hb]

/-- The parallel reducer on a batch whose first lane stays. -/
theorem binParallel_pass (s : BinState) (d : BinDigest) (ds : List BinDigest)
    (h0 : binStops s (d :: ds) 0 = false) :
    binParallel s (d :: ds) =
      ((binParallel (binAfter s d) ds).1,
        (if d.live then (true, BinOut.filled d.dy) else (false, BinOut.failed)) ::
          (binParallel (binAfter s d) ds).2) := by
  simp only [binParallel, binCross_cons, h0, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    prefixSum_cons_succ, List.take_succ_cons, binAfter, Nat.add_assoc, Nat.sub_sub]

/-- **Constant-price bin.** The prefix-sum reducer returns the reserves and the per-lane
results of the serial reducer, for every batch: any mix of failed swaps, swaps for other
bins and swaps that deplete the reserve. -/
theorem constant_price_bin_prefix_sound (s : BinState) (ds : List BinDigest) :
    regRun binReduce s ds = binParallel s ds := by
  induction ds generalizing s with
  | nil => cases s; simp [regRun, binParallel, binCross, prefixSum]
  | cons d ds ih =>
    cases h0 : binStops s (d :: ds) 0
    · rw [regRun_bin_pass s d ds ds h0, binParallel_pass s d ds h0, ih]
    · have hr := binReduce_stop s d ds h0
      cases s
      simp [regRun, hr, binParallel, binCross_cons, h0, prefixSum]

/-- Each lane before the crossing ran against the reserve its prefix sum gives. -/
theorem bin_lane_state (s : BinState) (ds : List BinDigest) (i : Nat) (hi : i ≤ binCross s ds) :
    (regRun binReduce s (ds.take i)).1 =
      { s with x := s.x + prefixSum (ds.map effDx) i, y := s.y - prefixSum (ds.map effDy) i } := by
  induction ds generalizing s i with
  | nil => cases s; simp [regRun, prefixSum]
  | cons d ds ih =>
    cases i with
    | zero => cases s; simp [regRun, prefixSum]
    | succ j =>
      rw [binCross_cons] at hi
      cases h0 : binStops s (d :: ds) 0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_right] at hi
        rw [List.take_succ_cons, regRun_bin_pass s d ds _ h0]
        rw [ih (binAfter s d) j hi]
        simp only [List.map_cons, prefixSum_cons_succ, binAfter, Nat.add_assoc, Nat.sub_sub]
      · simp [h0] at hi

/-- At the crossing lane the reducer hands the transaction to the full machine. -/
theorem bin_cross_is_fallback (s : BinState) (ds : List BinDigest) (d : BinDigest)
    (h : ds[binCross s ds]? = some d) :
    binReduce (regRun binReduce s (ds.take (binCross s ds))).1 d = .fallback_full_vm := by
  induction ds generalizing s with
  | nil => simp at h
  | cons d0 ds ih =>
    rw [binCross_cons] at h ⊢
    cases h0 : binStops s (d0 :: ds) 0
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
      rw [regRun_bin_pass s d0 ds _ h0]
      exact ih (binAfter s d0) h
    · simp only [h0, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [↓reduceIte, List.take_zero, regRun]
      exact binReduce_stop s d0 ds h0

/-- Lane `i` depletes the reserve: it is live and the inclusive prefix sum of the outputs
exceeds the bin's reserve. -/
def binDepletes (s : BinState) (ds : List BinDigest) (i : Nat) : Bool :=
  match ds[i]? with
  | some d => d.live && decide (s.y < prefixSum (ds.map effDy) (i + 1))
  | none => false

/-- When every swap names the bin, a lane leaves it only by depleting the reserve. -/
theorem binStops_same_bin (s : BinState) (ds : List BinDigest)
    (hbin : ∀ d ∈ ds, d.bin = s.active) (i : Nat) : binStops s ds i = binDepletes s ds i := by
  unfold binStops binDepletes
  cases h : ds[i]? with
  | none => rfl
  | some d => simp [hbin d (List.mem_of_getElem? h)]

/-- The Phase 1 digest of a DLMM swap of `dx` of X for Y inside the bin `bin` at `price`
(a 64.64 fixed-point number): the fee on the input is rounded up, the output is
`net * price >> 64`, and the swap is failed when the output is under `minOut`. -/
def dlmmDigest (bin price feeNum feeDen dx minOut : Nat) : BinDigest :=
  { bin := bin,
    live := decide (minOut ≤ (dx - (dx * feeNum + feeDen - 1) / feeDen) * price / 2 ^ 64),
    dx := dx - (dx * feeNum + feeDen - 1) / feeDen,
    dy := (dx - (dx * feeNum + feeDen - 1) / feeDen) * price / 2 ^ 64 }

/-- **DLMM active bin.** Swaps of X for Y against the active bin reduce by one prefix sum. -/
theorem dlmm_active_bin_prefix_sound (s : BinState) (price feeNum feeDen : Nat)
    (swaps : List (Nat × Nat)) :
    regRun binReduce s (swaps.map fun p => dlmmDigest s.active price feeNum feeDen p.1 p.2) =
      binParallel s (swaps.map fun p => dlmmDigest s.active price feeNum feeDen p.1 p.2) :=
  constant_price_bin_prefix_sound s _

/-- Inside the active bin no lane stops for the bin id: a lane stops exactly when it is live
and its inclusive prefix sum of outputs exceeds the reserve. -/
theorem dlmm_cross_is_depletion (s : BinState) (price feeNum feeDen : Nat)
    (swaps : List (Nat × Nat)) (i : Nat) :
    binStops s (swaps.map fun p => dlmmDigest s.active price feeNum feeDen p.1 p.2) i =
      binDepletes s (swaps.map fun p => dlmmDigest s.active price feeNum feeDen p.1 p.2) i :=
  binStops_same_bin s _
    (fun d hd => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd; rfl) i

/-- The crossing lane of a batch on the active bin is the first reserve depletion. -/
theorem dlmm_cross_first_depletion (s : BinState) (price feeNum feeDen : Nat)
    (swaps : List (Nat × Nat)) :
    binCross s (swaps.map fun p => dlmmDigest s.active price feeNum feeDen p.1 p.2) =
      ((List.range swaps.length).find?
        (binDepletes s (swaps.map fun p => dlmmDigest s.active price feeNum feeDen p.1 p.2))).getD
        swaps.length := by
  unfold binCross
  rw [funext (dlmm_cross_is_depletion s price feeNum feeDen swaps), List.length_map]

/-! ## C. Constant product -/

/-- The two reserves of a constant-product pool. -/
structure Reserves where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- A constant-product venue. `xStep x d` gives the divisor of the quote and the new `x` reserve,
from `x` and the digest alone; `fin y q d` settles the quote `q = y * amt d / divisor` against
the `y` reserve, or fails the transaction. -/
structure CpmmKernel (D Out : Type) where
  xStep : Nat → D → Option (Nat × Nat)
  amt : D → Nat
  fin : Nat → Nat → D → Except Out (Nat × Out)

/-- The serial reducer of a venue: one division per swap. -/
def CpmmKernel.reduce {D Out : Type} (K : CpmmKernel D Out) (s : Reserves) (d : D) :
    GuardResult Reserves Out :=
  match K.xStep s.x d with
  | none => .fallback_full_vm
  | some (den, x') =>
    if den = 0 then .fallback_full_vm
    else
      match K.fin s.y (s.y * K.amt d / den) d with
      | .error out => .abort out
      | .ok (y', out) => .fast ⟨x', y'⟩ out

/-- The divisors of a run of lanes that all pass, from `x` and the digests alone (no `y`). -/
def xScan {D Out : Type} (K : CpmmKernel D Out) : Nat → List D → List Nat
  | _, [] => []
  | x, d :: ds =>
    match K.xStep x d with
    | none => []
    | some (den, x') => if den = 0 then [] else den :: xScan K x' ds

/-- The `x` reserve after a lane that passes. -/
def xNext {D Out : Type} (K : CpmmKernel D Out) (x : Nat) (d : D) : Nat :=
  match K.xStep x d with
  | some (_, x') => x'
  | none => x

/-- One wave: the lanes' divisors `dens` and reciprocals `ms` were computed ahead; `y` steps
through the lanes with a multiplication and one fix-up each. A lane that fails is recorded as an
abort and the later lanes' divisors are scanned again from the unchanged `x` (the splice). The
wave ends at the first lane without a divisor. -/
def waveChain {D Out : Type} (K : CpmmKernel D Out) (k : Nat) :
    Nat → Nat → List D → List Nat → List Nat → Reserves × List (Bool × Out)
  | x, y, d :: ds, den :: dens, m :: ms =>
    match K.fin y (barrettQuot k (y * K.amt d) den m) d with
    | .ok (y', out) =>
      ((waveChain K k (xNext K x d) y' ds dens ms).1,
        (true, out) :: (waveChain K k (xNext K x d) y' ds dens ms).2)
    | .error out =>
      ((waveChain K k x y ds (xScan K x ds) ((xScan K x ds).map (2 ^ k / ·))).1,
        (false, out) :: (waveChain K k x y ds (xScan K x ds) ((xScan K x ds).map (2 ^ k / ·))).2)
  | x, y, _, _, _ => (⟨x, y⟩, [])

/-- The wave reducer: scan the divisors from `x`, take their reciprocals, run the chain. -/
def waveReduce {D Out : Type} (K : CpmmKernel D Out) (k : Nat) (s : Reserves) (ds : List D) :
    Reserves × List (Bool × Out) :=
  waveChain K k s.x s.y ds (xScan K s.x ds) ((xScan K s.x ds).map (2 ^ k / ·))

/-- The chain over freshly scanned divisors equals the serial reducer, from any reserves. -/
theorem waveChain_scan_eq_regRun {D Out : Type} (K : CpmmKernel D Out) (k bound : Nat)
    (hfin : ∀ y q d y' out, y ≤ bound → K.fin y q d = .ok (y', out) → y' ≤ bound) :
    ∀ (ds : List D) (x y : Nat), y ≤ bound → (∀ d ∈ ds, bound * K.amt d ≤ 2 ^ k) →
      waveChain K k x y ds (xScan K x ds) ((xScan K x ds).map (2 ^ k / ·)) =
        regRun K.reduce ⟨x, y⟩ ds := by
  intro ds
  induction ds with
  | nil => intro x y _ _; simp [waveChain, regRun]
  | cons d ds ih =>
    intro x y hy hamt
    have hd := hamt d (List.mem_cons_self ..)
    have hrest : ∀ e ∈ ds, bound * K.amt e ≤ 2 ^ k := fun e he =>
      hamt e (List.mem_cons_of_mem _ he)
    cases hx : K.xStep x d with
    | none => simp [xScan, hx, waveChain, regRun, CpmmKernel.reduce]
    | some p =>
      obtain ⟨den, x'⟩ := p
      by_cases hden : den = 0
      · simp [xScan, hx, hden, waveChain, regRun, CpmmKernel.reduce]
      · have hn : y * K.amt d ≤ 2 ^ k := Nat.le_trans (Nat.mul_le_mul_right _ hy) hd
        have hq := barrett_exact k (y * K.amt d) den (Nat.pos_of_ne_zero hden) hn
        have hxn : xNext K x d = x' := by simp [xNext, hx]
        simp only [xScan, hx, hden, ↓reduceIte, List.map_cons, waveChain, hq, hxn, regRun,
          CpmmKernel.reduce]
        cases hf : K.fin y (y * K.amt d / den) d with
        | error out => simp only [ih x y hy hrest]
        | ok r =>
          obtain ⟨y', out⟩ := r
          simp only [ih x' y' (hfin y _ d y' out hy hf) hrest]

/-- **Parallel reciprocals are exact.** If the `y` reserve stays within `bound` and every lane's
numerator `bound * amt d` fits `2 ^ k`, the wave reducer equals the register loop that divides. -/
theorem cpmm_parallel_barrett_reciprocal_sound {D Out : Type} (K : CpmmKernel D Out) (k bound : Nat)
    (s : Reserves) (ds : List D) (hy : s.y ≤ bound)
    (hfin : ∀ y q d y' out, y ≤ bound → K.fin y q d = .ok (y', out) → y' ≤ bound)
    (hamt : ∀ d ∈ ds, bound * K.amt d ≤ 2 ^ k) :
    waveReduce K k s ds = regRun K.reduce s ds :=
  waveChain_scan_eq_regRun K k bound hfin ds s.x s.y hy hamt

/-- The scan of a venue whose `x` moves by `a d` while it stays under `B`. -/
theorem xScan_additive_within {D Out : Type} (K : CpmmKernel D Out) (a : D → Nat) (B : Nat) :
    ∀ (ds : List D) (x : Nat), 0 < x →
      (∀ x', ∀ d ∈ ds, x' + a d < B → K.xStep x' d = some (x' + a d, x' + a d)) →
      x + (ds.map a).sum < B →
      xScan K x ds = (List.range ds.length).map fun i => x + ((ds.take (i + 1)).map a).sum := by
  intro ds
  induction ds with
  | nil => intro x _ _ _; simp [xScan]
  | cons d ds ih =>
    intro x hx hadd hfit
    simp only [List.map_cons, List.sum_cons] at hfit
    have h1 := hadd x d (List.mem_cons_self ..) (by omega)
    have hne : ¬ x + a d = 0 := by omega
    simp only [xScan, h1, hne, ↓reduceIte, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    rw [ih (x + a d) (by omega) (fun x' e he => hadd x' e (List.mem_cons_of_mem _ he)) (by omega)]
    simp [Nat.add_assoc]

/-- **The x scan is a prefix sum.** For a venue whose `x` moves by an amount the digest fixes,
the divisors of an all-pass run are the inclusive prefix sums: `x_i = x_0 + Σ_{j ≤ i} a_j`. -/
theorem xScan_additive {D Out : Type} (K : CpmmKernel D Out) (a : D → Nat)
    (hadd : ∀ x d, K.xStep x d = some (x + a d, x + a d)) (x : Nat) (hx : 0 < x) (ds : List D) :
    xScan K x ds = (List.range ds.length).map fun i => x + ((ds.take (i + 1)).map a).sum :=
  xScan_additive_within K a (x + (ds.map a).sum + 1) ds x hx (fun x' d _ _ => hadd x' d)
    (by omega)

/-- The chain that keeps the first scan's divisors after a failed lane. -/
def waveChainNoSplice {D Out : Type} (K : CpmmKernel D Out) (k : Nat) :
    Nat → Nat → List D → List Nat → List Nat → Reserves × List (Bool × Out)
  | x, y, d :: ds, den :: dens, m :: ms =>
    match K.fin y (barrettQuot k (y * K.amt d) den m) d with
    | .ok (y', out) =>
      ((waveChainNoSplice K k (xNext K x d) y' ds dens ms).1,
        (true, out) :: (waveChainNoSplice K k (xNext K x d) y' ds dens ms).2)
    | .error out =>
      ((waveChainNoSplice K k x y ds dens ms).1,
        (false, out) :: (waveChainNoSplice K k x y ds dens ms).2)
  | x, y, _, _, _ => (⟨x, y⟩, [])

/-- The wave reducer without the splice. -/
def waveReduceNoSplice {D Out : Type} (K : CpmmKernel D Out) (k : Nat) (s : Reserves)
    (ds : List D) : Reserves × List (Bool × Out) :=
  waveChainNoSplice K k s.x s.y ds (xScan K s.x ds) ((xScan K s.x ds).map (2 ^ k / ·))

/-! ### Venue kernels -/

/-- What a constant-product swap reports. -/
inductive SwapOut where
  | paid (amount fee : Nat)
  | slippage
  | overflow
  deriving DecidableEq, Repr

/-- Exact-in digest: the amount entering the curve after input-side fees, the amount the `x`
reserve grows by, and the minimum output. -/
structure ExactIn where
  net : Nat
  grow : Nat
  minOut : Nat
  deriving DecidableEq, Repr

/-- Exact-in, fee on the input (Raydium CPMM `swap_base_input`): quote `y * net / (x + net)`. -/
def exactInKernel : CpmmKernel ExactIn SwapOut where
  xStep x d := if x + d.grow < 2 ^ 64 then some (x + d.net, x + d.grow) else none
  amt d := d.net
  fin y q d := if q < d.minOut then .error .slippage else .ok (y - q, .paid q 0)

/-- Raydium CPMM Phase 1: trade fee `ceil(dx * rate / 10^6)`, of which protocol and fund shares
leave the curve. -/
def raydiumCpmmDigest (tradeRate protoRate fundRate dx minOut : Nat) : ExactIn :=
  let fee := (dx * tradeRate + 999999) / 1000000
  { net := dx - fee,
    grow := dx - fee * protoRate / 1000000 - fee * fundRate / 1000000,
    minOut := minOut }

/-- Exact-in, fees on the output in basis points rounded up (PumpSwap `sell`): the LP fee stays in
the pool, the protocol fee goes to the collector, the user gets the rest. -/
def outFeeKernel (lpBps protoBps : Nat) : CpmmKernel ExactIn SwapOut where
  xStep x d := if x + d.grow < 2 ^ 64 then some (x + d.net, x + d.grow) else none
  amt d := d.net
  fin y q d :=
    let lp := (q * lpBps + 9999) / 10000
    let pr := (q * protoBps + 9999) / 10000
    if q - lp - pr < d.minOut then .error .slippage else .ok (y - (q - lp), .paid (q - lp - pr) pr)

/-- Exact-out digest: the amount leaving the `x` reserve and the most the user pays. -/
structure ExactOut where
  amount : Nat
  maxIn : Nat
  deriving DecidableEq, Repr

/-- Exact-out with the cost rounded up by one and a basis-point fee on the cost (Pump.fun `buy`):
cost `y * amount / (x - amount) + 1`. -/
def exactOutKernel (feeBps : Nat) : CpmmKernel ExactOut SwapOut where
  xStep x d := if d.amount < x then some (x - d.amount, x - d.amount) else none
  amt d := d.amount
  fin y q d :=
    if d.maxIn < q + 1 + (q + 1) * feeBps / 10000 then .error .slippage
    else if 2 ^ 64 ≤ y + (q + 1) then .error .overflow
    else .ok (y + (q + 1), .paid (q + 1) ((q + 1) * feeBps / 10000))

/-- A `u64` reserve times a `u64` amount fits a 128-bit reciprocal. -/
theorem u64_numerator_fits {a : Nat} (h : a < 2 ^ 64) : (2 ^ 64 - 1) * a ≤ 2 ^ 128 := by
  have := Nat.mul_le_mul (show 2 ^ 64 - 1 ≤ 2 ^ 64 by omega) (Nat.le_of_lt h)
  omega

/-- **Raydium CPMM shape.** With `u64` reserves and amounts, 128-bit reciprocals are exact. -/
theorem exactIn_wave_sound (s : Reserves) (ds : List ExactIn) (hy : s.y < 2 ^ 64)
    (hd : ∀ d ∈ ds, d.net < 2 ^ 64) :
    waveReduce exactInKernel 128 s ds = regRun exactInKernel.reduce s ds :=
  cpmm_parallel_barrett_reciprocal_sound exactInKernel 128 (2 ^ 64 - 1) s ds (by omega)
    (fun y q d y' out hy h => by
      simp only [exactInKernel] at h
      split at h
      · cases h
      · cases h; omega)
    (fun d hmem => u64_numerator_fits (hd d hmem))

/-- **PumpSwap `sell` shape.** -/
theorem outFee_wave_sound (lpBps protoBps : Nat) (s : Reserves) (ds : List ExactIn)
    (hy : s.y < 2 ^ 64) (hd : ∀ d ∈ ds, d.net < 2 ^ 64) :
    waveReduce (outFeeKernel lpBps protoBps) 128 s ds =
      regRun (outFeeKernel lpBps protoBps).reduce s ds :=
  cpmm_parallel_barrett_reciprocal_sound (outFeeKernel lpBps protoBps) 128 (2 ^ 64 - 1) s ds
    (by omega)
    (fun y q d y' out hy h => by
      simp only [outFeeKernel] at h
      split at h
      · cases h
      · cases h; omega)
    (fun d hmem => u64_numerator_fits (hd d hmem))

/-- **Pump.fun `buy` shape.** -/
theorem exactOut_wave_sound (feeBps : Nat) (s : Reserves) (ds : List ExactOut)
    (hy : s.y < 2 ^ 64) (hd : ∀ d ∈ ds, d.amount < 2 ^ 64) :
    waveReduce (exactOutKernel feeBps) 128 s ds = regRun (exactOutKernel feeBps).reduce s ds :=
  cpmm_parallel_barrett_reciprocal_sound (exactOutKernel feeBps) 128 (2 ^ 64 - 1) s ds (by omega)
    (fun y q d y' out hy h => by
      simp only [exactOutKernel] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; omega)
    (fun d hmem => u64_numerator_fits (hd d hmem))

/-- Raydium CPMM swaps of `u64` amounts, from their Phase 1 digests. -/
theorem raydiumCpmm_wave_sound (tradeRate protoRate fundRate : Nat) (s : Reserves)
    (swaps : List (Nat × Nat)) (hy : s.y < 2 ^ 64) (hdx : ∀ p ∈ swaps, p.1 < 2 ^ 64) :
    waveReduce exactInKernel 128 s
        (swaps.map fun p => raydiumCpmmDigest tradeRate protoRate fundRate p.1 p.2) =
      regRun exactInKernel.reduce s
        (swaps.map fun p => raydiumCpmmDigest tradeRate protoRate fundRate p.1 p.2) :=
  exactIn_wave_sound s _ hy (fun d hd => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have := hdx p hp
    simp only [raydiumCpmmDigest]
    omega)

/-- With no fee leaving the curve, the exact-in divisors are prefix sums of the net amounts
while the `x` reserve stays in `u64`. -/
theorem exactIn_xScan_prefix (x : Nat) (hx : 0 < x) (ds : List ExactIn)
    (hgrow : ∀ d ∈ ds, d.grow = d.net) (hfit : x + (ds.map (·.net)).sum < 2 ^ 64) :
    xScan exactInKernel x ds =
      (List.range ds.length).map fun i => x + ((ds.take (i + 1)).map (·.net)).sum :=
  xScan_additive_within exactInKernel (·.net) (2 ^ 64) ds x hx
    (fun x' d hd hlt => by simp [exactInKernel, hgrow d hd, hlt]) hfit

/-- The same for the output-fee venue. -/
theorem outFee_xScan_prefix (lpBps protoBps : Nat) (x : Nat) (hx : 0 < x) (ds : List ExactIn)
    (hgrow : ∀ d ∈ ds, d.grow = d.net) (hfit : x + (ds.map (·.net)).sum < 2 ^ 64) :
    xScan (outFeeKernel lpBps protoBps) x ds =
      (List.range ds.length).map fun i => x + ((ds.take (i + 1)).map (·.net)).sum :=
  xScan_additive_within (outFeeKernel lpBps protoBps) (·.net) (2 ^ 64) ds x hx
    (fun x' d hd hlt => by simp [outFeeKernel, hgrow d hd, hlt]) hfit

/-- **Skipping the splice is wrong.** On reserves `(10, 100)`, a swap of `10` that fails its
minimum output followed by a swap of `10`: the first scan gives the second lane the divisor
`30`, as if the first had entered the pool, and it is paid `33`. The serial reducer and the
wave reducer divide by `20` and pay `50`. -/
theorem splice_needed_witness :
    waveReduceNoSplice exactInKernel 128 ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] =
      (⟨20, 67⟩, [(false, .slippage), (true, .paid 33 0)]) ∧
    regRun exactInKernel.reduce ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] =
      (⟨20, 50⟩, [(false, .slippage), (true, .paid 50 0)]) ∧
    waveReduce exactInKernel 128 ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] =
      (⟨20, 50⟩, [(false, .slippage), (true, .paid 50 0)]) ∧
    waveReduceNoSplice exactInKernel 128 ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] ≠
      regRun exactInKernel.reduce ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] := by
  have h1 :
      waveReduceNoSplice exactInKernel 128 ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] =
        (⟨20, 67⟩, [(false, .slippage), (true, .paid 33 0)]) := by
    simp [waveReduceNoSplice, waveChainNoSplice, xScan, xNext, exactInKernel, barrettQuot]
  have h2 : regRun exactInKernel.reduce ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] =
      (⟨20, 50⟩, [(false, .slippage), (true, .paid 50 0)]) := by decide
  have h3 : waveReduce exactInKernel 128 ⟨10, 100⟩ [⟨10, 10, 1000⟩, ⟨10, 10, 0⟩] =
      (⟨20, 50⟩, [(false, .slippage), (true, .paid 50 0)]) := by
    rw [exactIn_wave_sound _ _ (by decide) (by decide)]
    exact h2
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2]
  decide

/-- **A 64-bit reciprocal is too short for `u64` reserves.** On reserves `(5, 2 ^ 40)` a swap
of `2 ^ 40` is paid `2 ^ 40 - 5`; the wave reducer with `k = 64` pays `65530` less. -/
theorem wave_k64_reciprocal_witness :
    waveReduce exactInKernel 64 ⟨5, 1099511627776⟩ [⟨1099511627776, 1099511627776, 0⟩] =
      (⟨1099511627781, 65535⟩, [(true, .paid 1099511562241 0)]) ∧
    regRun exactInKernel.reduce ⟨5, 1099511627776⟩ [⟨1099511627776, 1099511627776, 0⟩] =
      (⟨1099511627781, 5⟩, [(true, .paid 1099511627771 0)]) := by
  constructor
  · simp [waveReduce, waveChain, xScan, xNext, exactInKernel, barrettQuot]
  · simp [regRun, CpmmKernel.reduce, exactInKernel]

/-! ## Phase 2 on the bank -/

section Bank
variable {τ O B D Out Δ : Type} (S : Sem τ O) (C : Acc B) (alg : DeltaAlg B Δ)
  (wfB : BankState → Bool) (okB : B → Δ → Bool) (bank0 : BankState)

/-- **Phase 2 of a constant-product pool is one wave.** Over a stretch the wave reducer
finishes without a fallback, Phase 2 on the hot buffer is one load of the reserves, the wave
reducer, and one write of the final reserves and of the collectors. -/
theorem phase2_cpmm_wave (L : Acc Reserves) (F : Fission τ O Reserves D Out Δ)
    (K : CpmmKernel D Out) (k bound : Nat) (hF : F.reduce = K.reduce)
    (hLC : ∀ a, L.keys a = true → C.keys a = false)
    (hwf : ∀ g, wfB g = true → L.wf g ∧ C.wf g) (hok : ∀ a d, okB a d = true)
    (hkeep : ∀ g s x, wfB g = true → wfB (C.set (L.set g s) x) = true)
    (hfin : ∀ y q d y' out, y ≤ bound → K.fin y q d = .ok (y', out) → y' ≤ bound)
    (tds : List (τ × D)) (g : BankState) (hg : wfB g = true) (hy : (L.get g).y ≤ bound)
    (hamt : ∀ td ∈ tds, bound * K.amt td.2 ≤ 2 ^ k)
    (hlen : (waveReduce K k (L.get g) (tds.map (·.2))).2.length = tds.length) :
    phase2 S L C alg F wfB okB bank0 g tds =
      (C.set (L.set g (waveReduce K k (L.get g) (tds.map (·.2))).1)
          (foldAct alg (C.get g)
            (stretchFees F bank0 (tds.map (·.1)) (waveReduce K k (L.get g) (tds.map (·.2))).2)),
        (waveReduce K k (L.get g) (tds.map (·.2))).2.map slotOf) := by
  have e := cpmm_parallel_barrett_reciprocal_sound K k bound (L.get g) (tds.map (·.2)) hy hfin
    (fun d hd => by obtain ⟨td, htd, rfl⟩ := List.mem_map.mp hd; exact hamt td htd)
  rw [e] at hlen ⊢
  rw [← hF] at hlen ⊢
  exact phase2_register_stretch S L C alg F wfB okB bank0 hLC hwf hok hkeep tds g hg hlen

/-- **Phase 2 of a constant-price bin is one prefix sum.** Over a stretch in which no lane
leaves the bin, Phase 2 on the hot buffer is one load of the bin, the prefix-sum reducer, and
one write of the final bin and of the collectors. -/
theorem phase2_bin_prefix (L : Acc BinState) (F : Fission τ O BinState BinDigest BinOut Δ)
    (hF : F.reduce = binReduce)
    (hLC : ∀ a, L.keys a = true → C.keys a = false)
    (hwf : ∀ g, wfB g = true → L.wf g ∧ C.wf g) (hok : ∀ a d, okB a d = true)
    (hkeep : ∀ g s x, wfB g = true → wfB (C.set (L.set g s) x) = true)
    (tds : List (τ × BinDigest)) (g : BankState) (hg : wfB g = true)
    (hlen : (binParallel (L.get g) (tds.map (·.2))).2.length = tds.length) :
    phase2 S L C alg F wfB okB bank0 g tds =
      (C.set (L.set g (binParallel (L.get g) (tds.map (·.2))).1)
          (foldAct alg (C.get g)
            (stretchFees F bank0 (tds.map (·.1)) (binParallel (L.get g) (tds.map (·.2))).2)),
        (binParallel (L.get g) (tds.map (·.2))).2.map slotOf) := by
  have e := constant_price_bin_prefix_sound (L.get g) (tds.map (·.2))
  rw [← e] at hlen ⊢
  rw [← hF] at hlen ⊢
  exact phase2_register_stretch S L C alg F wfB okB bank0 hLC hwf hok hkeep tds g hg hlen

end Bank

#trjitt_verify_axioms barrett_estimate
#trjitt_verify_axioms barrett_exact
#trjitt_verify_axioms barrett_k64_needs_small_numerator
#trjitt_verify_axioms constant_price_bin_prefix_sound
#trjitt_verify_axioms bin_lane_state
#trjitt_verify_axioms bin_cross_is_fallback
#trjitt_verify_axioms dlmm_active_bin_prefix_sound
#trjitt_verify_axioms dlmm_cross_is_depletion
#trjitt_verify_axioms dlmm_cross_first_depletion
#trjitt_verify_axioms cpmm_parallel_barrett_reciprocal_sound
#trjitt_verify_axioms xScan_additive
#trjitt_verify_axioms splice_needed_witness
#trjitt_verify_axioms wave_k64_reciprocal_witness
#trjitt_verify_axioms exactIn_wave_sound
#trjitt_verify_axioms outFee_wave_sound
#trjitt_verify_axioms exactOut_wave_sound
#trjitt_verify_axioms raydiumCpmm_wave_sound
#trjitt_verify_axioms exactIn_xScan_prefix
#trjitt_verify_axioms outFee_xScan_prefix
#trjitt_verify_axioms phase2_cpmm_wave
#trjitt_verify_axioms phase2_bin_prefix

end Trjitt.Decompile.PoolFission.Gpu
