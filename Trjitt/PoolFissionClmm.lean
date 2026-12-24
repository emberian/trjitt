import Trjitt.Decompile.PoolFission

/-!
# Split execution of swaps on a concentrated-liquidity pool

A constant-product swap divides by a reserve. A swap on a concentrated-liquidity pool (Orca
Whirlpool, Raydium CLMM) moves a Q64.64 square-root price between the initialized ticks around it,
and as long as it stays between two of them the liquidity is one constant. This file gives the
reducer for that case to the split executor of `Trjitt.Decompile.PoolFission`, and proves the split
batch equal to executing the swaps in order, each by the full tick walk.

* `walk` / `swap`: an exact-input swap as the venues compute it. Each step goes to the next
  initialized tick or to the caller's price limit, whichever comes first; the input amount is
  rounded up, the output down, the fee and the fee growth as in `compute_swap`; at a tick the
  liquidity changes and the walk goes on. This is the reference.
* `kernel`: the reducer. It moves the price once and looks where it landed. Strictly inside the
  interval: the swap is done. At the caller's limit, strictly inside: a partial fill. At a tick:
  `fallback_full_vm`. A swap whose limit is already behind the price, or whose output is below its
  minimum, is an `abort`: the pool keeps every bit.
* `kernel_fast`, `kernel_abort`: where the kernel answers, it answers what `swap` does.
  `boundaryA`, `boundaryB` are why one price move suffices: the moved price passes the target
  exactly when the amount covers the distance to it, so the walk's separate division for that
  amount is not needed. `kernel_fallback`: it hands over only at a tick (or without liquidity).
  `kernel_narrow`: a nearer bound than the tick changes nothing but where it hands over.
* `runSwaps_eq`, `split_index`: the loop that runs the kernel, executes the swap at the index
  where it stops with the full walk and goes on, equals the sequential walk.
* `clmm_split_batch_sound`: the same on a bank. Phase 1 reads each user's token accounts and
  signature, Phase 2 is the kernel on the pool and its two vaults, Phase 3 writes the users' token
  accounts. The result is the bank and the outcomes of sequential execution.
* `runSwaps_conserves`, `step_conserves`: tokens are neither made nor lost, over any mix of fills,
  aborts and tick crossings.
* `tick_guard_needed`, `rounding_drift`, `floor_price_drifts`: what goes wrong without the guard,
  with a sum of amounts, and with the other rounding.

`sim/pool_fission_clmm.c` is the kernel in C; `tests/ClmmVectors.lean` makes `kernel` and `swap`
check it.

The arithmetic is transcribed from the venues' source. Nothing here is about a deployed program: that
two of them compute this is tested (`tests/clmm_batch_conformance.c`), and `sim/pool_fission_clmm_batch.c`
uses the kernel for their exact images only. Not modelled: exact-output swaps (Phase 1 has to give them
no digest), the fee growth a tick records when it is crossed, reward growth, and transfer fees of a mint.
-/

namespace Trjitt.PoolFissionClmm
open Trjitt.Decompile.FastLane Trjitt.Decompile.PoolFission

/-! ## 1. Arithmetic -/

/-- Division rounding up. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

theorem ceilDiv_le {n d q : Nat} (hd : 0 < d) : ceilDiv n d ≤ q ↔ n ≤ q * d := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem lt_ceilDiv {n d q : Nat} (hd : 0 < d) : q < ceilDiv n d ↔ q * d < n := by
  rw [← Nat.not_le, ceilDiv_le hd, Nat.not_le]

/-- **A rounded-up quotient can be checked without dividing**: two products decide it. -/
theorem ceilDiv_eq_iff {n d q : Nat} (hd : 0 < d) :
    ceilDiv n d = q + 1 ↔ q * d < n ∧ n ≤ (q + 1) * d := by
  rw [← lt_ceilDiv hd, ← ceilDiv_le hd]; omega

/-- `2 ^ 64`, the unit of a Q64.64 number. -/
def Q : Nat := 18446744073709551616

/-- The amount of token B between two prices `lo ≤ hi`: `L * (hi - lo)`, rounded down or up. -/
def deltaB (up : Bool) (L lo hi : Nat) : Nat :=
  if up then ceilDiv (L * (hi - lo)) Q else L * (hi - lo) / Q

/-- The amount of token A between two prices: `L * (hi - lo) / (hi * lo)`. -/
def deltaA (up : Bool) (L lo hi : Nat) : Nat :=
  if up then ceilDiv (L * Q * (hi - lo)) (hi * lo) else L * Q * (hi - lo) / (hi * lo)

/-- The price after `amt` of token A comes in: down, rounded up. -/
def nextA (L cur amt : Nat) : Nat := ceilDiv (L * Q * cur) (L * Q + amt * cur)

/-- The price after `amt` of token B comes in: up, rounded down. -/
def nextB (L cur amt : Nat) : Nat := cur + amt * Q / L

/-- **The moved price passes the target exactly when the amount does not cover the distance**,
selling A. The left side is one division the kernel needs anyway; the right side is the division
the walk uses to decide. -/
theorem boundaryA {L cur amt t : Nat} (hL : 0 < L) (ht : 0 < t) :
    t < nextA L cur amt ↔ amt < deltaA true L t cur := by
  have hN : 0 < L * Q := Nat.mul_pos hL (by decide)
  unfold nextA deltaA
  simp only [↓reduceIte]
  generalize L * Q = N at hN
  rw [lt_ceilDiv (by omega)]
  rcases Nat.eq_zero_or_pos cur with rfl | hc
  · simp [ceilDiv]
  · rw [lt_ceilDiv (Nat.mul_pos hc ht)]
    have e1 : t * (N + amt * cur) = N * t + amt * (cur * t) := by
      rw [Nat.mul_add, Nat.mul_comm t N, Nat.mul_comm t, Nat.mul_assoc]
    rw [e1, Nat.mul_sub]
    omega

/-- The same, selling B. -/
theorem boundaryB {L cur amt t : Nat} (hL : 0 < L) :
    nextB L cur amt < t ↔ amt < deltaB true L cur t := by
  unfold nextB deltaB
  simp only [↓reduceIte]
  rw [lt_ceilDiv (by decide)]
  have h : amt * Q / L < t - cur ↔ amt * Q < (t - cur) * L := Nat.div_lt_iff_lt_mul hL
  rw [Nat.mul_comm L, ← h]
  generalize amt * Q / L = d
  omega

/-! ## 2. The pool and the full swap -/

/-- The words of the pool a swap reads and writes, with the balances of its two vaults. `tick`
is the number of the initialized tick at or below the price. -/
structure Pool where
  sqrtP   : BitVec 128
  liq     : BitVec 128
  growthA : BitVec 128
  growthB : BitVec 128
  protoA  : BitVec 64
  protoB  : BitVec 64
  fundA   : BitVec 64
  fundB   : BitVec 64
  tick    : BitVec 32
  vaultA  : BitVec 64
  vaultB  : BitVec 64
  deriving DecidableEq, Repr

/-- What no swap changes. `price i` is the square-root price of initialized tick `i`, `net i` the
liquidity added when the price rises through it. Fees are in millionths of the input, the
protocol's and the fund's shares in millionths of the fee. Raydium has both; Whirlpool has no fund
and gives the protocol's share in ten-thousandths (`share_tenThousandths`). `extra + 2` is the number of steps a swap may take. -/
structure Cfg where
  feeRate   : Nat
  protoRate : Nat
  fundRate  : Nat
  minP      : Nat
  maxP      : Nat
  price     : Nat → Nat
  net       : Nat → Int
  extra     : Nat

/-- One million: the unit of the three rates. -/
def M : Nat := 1000000

/-- A swap once Phase 1 has read the user's side of it. -/
structure Args where
  aToB   : Bool
  amount : Nat
  limit  : Nat
  minOut : Nat
  balIn  : Nat
  balOut : Nat
  deriving DecidableEq, Repr

inductive Err where
  | unsigned | badAccount | insufficientFunds | badPool
  | zeroAmount | limitOutOfBounds | limitBehindPrice
  | amountRemaining | priceOverflow | liquidityOverflow | ticksExhausted
  | belowMinimum | overflow | vaultEmpty
  deriving DecidableEq, Repr

/-- What a swap took and gave. -/
structure Fill where
  aToB : Bool
  paid : Nat
  got  : Nat
  deriving DecidableEq, Repr

/-- The tick the price is heading for. -/
def Cfg.boundary (c : Cfg) (p : Pool) (aToB : Bool) : Nat :=
  if aToB then c.price p.tick.toNat else c.price (p.tick.toNat + 1)

/-- The part of `amt` that is swapped once the fee is set aside. -/
def Cfg.net' (c : Cfg) (amt : Nat) : Nat := amt * (M - c.feeRate) / M

/-- The input a price move to `next` takes, rounded up. -/
def stepIn (p : Pool) (aToB : Bool) (next : Nat) : Nat :=
  if aToB then deltaA true p.liq.toNat next p.sqrtP.toNat
  else deltaB true p.liq.toNat p.sqrtP.toNat next

/-- The output a price move to `next` gives, rounded down. -/
def stepOut (p : Pool) (aToB : Bool) (next : Nat) : Nat :=
  if aToB then deltaB false p.liq.toNat next p.sqrtP.toNat
  else deltaA false p.liq.toNat p.sqrtP.toNat next

/-- The fee of a step that uses `dIn` of the `rem` left: all that remains, or, when the step
ended at its target, the rate on the amount used, rounded up. -/
def stepFee (c : Cfg) (rem dIn : Nat) (reached : Bool) : Nat :=
  if reached then ceilDiv (dIn * c.feeRate) (M - c.feeRate) else rem - dIn

/-- What goes to the protocol, or to the fund, of a fee: each share is rounded down by itself. -/
def share (fee rate : Nat) : Nat := fee * rate / M

/-- A share given in ten-thousandths, as Whirlpool does, is one in millionths. -/
theorem share_tenThousandths (fee r : Nat) : share fee (r * 100) = fee * r / 10000 := by
  unfold share M
  rw [← Nat.mul_assoc]
  exact Nat.mul_div_mul_right (fee * r) 10000 (by decide : 0 < 100)

/-- The two shares together are never more than the fee. -/
theorem share_add_le (fee r s : Nat) (h : r + s ≤ M) : share fee r + share fee s ≤ fee := by
  unfold share M at *
  have hr := Nat.div_mul_le_self (fee * r) 1000000
  have hs := Nat.div_mul_le_self (fee * s) 1000000
  have hrs := Nat.mul_le_mul_left fee h
  rw [Nat.mul_add] at hrs
  omega

/-- The pool after a step: the price, and the fee split between the protocol, the fund and the
growth per unit of liquidity. The counters wrap. -/
def book (c : Cfg) (p : Pool) (aToB : Bool) (next fee : Nat) : Pool :=
  let proto := share fee c.protoRate
  let fund := share fee c.fundRate
  let growth := BitVec.ofNat 128 ((fee - proto - fund) * Q / p.liq.toNat)
  { p with
    sqrtP := BitVec.ofNat 128 next
    growthA := if aToB then p.growthA + growth else p.growthA
    growthB := if aToB then p.growthB else p.growthB + growth
    protoA := if aToB then p.protoA + BitVec.ofNat 64 proto else p.protoA
    protoB := if aToB then p.protoB else p.protoB + BitVec.ofNat 64 proto
    fundA := if aToB then p.fundA + BitVec.ofNat 64 fund else p.fundA
    fundB := if aToB then p.fundB else p.fundB + BitVec.ofNat 64 fund }

/-- One step to `next` within an interval, with `rem` of the input left and `out` taken so far. -/
def advance (c : Cfg) (p : Pool) (aToB : Bool) (rem out next : Nat) (reached : Bool) :
    Except Err (Pool × Nat × Nat) :=
  let dIn := stepIn p aToB next
  let fee := stepFee c rem dIn reached
  if rem < dIn + fee then .error .amountRemaining
  else if 2 ^ 128 ≤ next then .error .priceOverflow
  else .ok (book c p aToB next fee, rem - (dIn + fee), out + stepOut p aToB next)

/-- The price passes an initialized tick: the liquidity changes by the tick's net amount. -/
def cross (c : Cfg) (p : Pool) (aToB : Bool) : Except Err Pool :=
  let i := p.tick.toNat
  let L : Int := if aToB then p.liq.toNat - c.net i else p.liq.toNat + c.net (i + 1)
  if L < 0 ∨ 2 ^ 128 ≤ L then .error .liquidityOverflow
  else if aToB ∧ i = 0 then .error .ticksExhausted
  else .ok { p with liq := BitVec.ofNat 128 L.toNat,
                    tick := if aToB then p.tick - 1 else p.tick + 1 }

/-- The price a step heads for: the next tick or the caller's limit. -/
def target (c : Cfg) (p : Pool) (aToB : Bool) (limit : Nat) : Nat :=
  if aToB then max (c.boundary p aToB) limit else min (c.boundary p aToB) limit

/-- Where a step ends: at its target when the amount covers the distance, else at the price the
amount moves it to. -/
def stepPrice (c : Cfg) (p : Pool) (aToB : Bool) (limit rem : Nat) : Nat :=
  let cur := p.sqrtP.toNat
  let L := p.liq.toNat
  let t := target c p aToB limit
  let need := if aToB then deltaA true L t cur else deltaB true L cur t
  if need ≤ c.net' rem then t
  else if aToB then nextA L cur (c.net' rem) else nextB L cur (c.net' rem)

/-- **The tick walk**, `rem` of the input left and `out` taken so far. -/
def walk (c : Cfg) (aToB : Bool) (limit : Nat) :
    Nat → Pool → Nat → Nat → Except Err (Pool × Nat × Nat)
  | 0, p, rem, out =>
    if rem = 0 ∨ p.sqrtP.toNat = limit then .ok (p, rem, out) else .error .ticksExhausted
  | fuel + 1, p, rem, out =>
    if rem = 0 ∨ p.sqrtP.toNat = limit then .ok (p, rem, out)
    else
      match advance c p aToB rem out (stepPrice c p aToB limit rem)
          (decide (stepPrice c p aToB limit rem = target c p aToB limit)) with
      | .error e => .error e
      | .ok (p', rem', out') =>
        if stepPrice c p aToB limit rem = c.boundary p aToB then
          match cross c p' aToB with
          | .error e => .error e
          | .ok p'' => walk c aToB limit fuel p'' rem' out'
        else walk c aToB limit fuel p' rem' out'

/-- The end of a swap: the minimum output, the user's and the vaults' balances. -/
def settle (a : Args) (r : Pool × Nat × Nat) : Except Err (Pool × Fill) :=
  let p := r.1
  let paid := a.amount - r.2.1
  let got := r.2.2
  let vIn := if a.aToB then p.vaultA.toNat else p.vaultB.toNat
  let vOut := if a.aToB then p.vaultB.toNat else p.vaultA.toNat
  if got < a.minOut then .error .belowMinimum
  else if vOut < got then .error .vaultEmpty
  else if 2 ^ 64 ≤ a.balOut + got ∨ 2 ^ 64 ≤ vIn + paid then .error .overflow
  else
    .ok ({ p with
        vaultA := BitVec.ofNat 64 (if a.aToB then vIn + paid else vOut - got)
        vaultB := BitVec.ofNat 64 (if a.aToB then vOut - got else vIn + paid) },
      { aToB := a.aToB, paid, got })

/-- The caller's limit lies behind the price. -/
def behind (p : Pool) (a : Args) : Bool :=
  if a.aToB then decide (p.sqrtP.toNat < a.limit) else decide (a.limit < p.sqrtP.toNat)

/-- **An exact-input swap**, in full. -/
def swap (c : Cfg) (p : Pool) (a : Args) : Except Err (Pool × Fill) :=
  if a.amount = 0 then .error .zeroAmount
  else if a.limit < c.minP ∨ c.maxP < a.limit ∨ a.limit = 0 then .error .limitOutOfBounds
  else if behind p a then .error .limitBehindPrice
  else
    match walk c a.aToB a.limit (c.extra + 2) p a.amount 0 with
    | .error e => .error e
    | .ok r => settle a r

/-! ## 3. The kernel -/

/-- Turn the kernel's result into the executor's three answers. -/
def answer (r : Except Err (Pool × Fill)) : GuardResult Pool (Except Err Fill) :=
  match r with
  | .ok (p, f) => .fast p (.ok f)
  | .error e => .abort (.error e)

/-- The books and the settlement of a swap that takes one step. -/
def finish (c : Cfg) (p : Pool) (a : Args) (next : Nat) (reached : Bool) :
    GuardResult Pool (Except Err Fill) :=
  answer (match advance c p a.aToB a.amount 0 next reached with
    | .error e => .error e
    | .ok r => settle a r)

/-- **The intra-tick kernel.** One price move, then a comparison with the two bounds. -/
def kernel (c : Cfg) (p : Pool) (a : Args) : GuardResult Pool (Except Err Fill) :=
  if a.amount = 0 then .abort (.error .zeroAmount)
  else if a.limit < c.minP ∨ c.maxP < a.limit ∨ a.limit = 0 then .abort (.error .limitOutOfBounds)
  else if behind p a then .abort (.error .limitBehindPrice)
  else if p.sqrtP.toNat = a.limit ∨ p.liq.toNat = 0 then .fallback_full_vm
  else
    let b := c.boundary p a.aToB
    if a.aToB then
      let q := nextA p.liq.toNat p.sqrtP.toNat (c.net' a.amount)
      if b < q ∧ a.limit < q then finish c p a q false
      else if b < a.limit then finish c p a a.limit true
      else .fallback_full_vm
    else
      let q := nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount)
      if q < b ∧ q < a.limit then finish c p a q false
      else if a.limit < b then finish c p a a.limit true
      else .fallback_full_vm

/-- What a step that succeeds does. -/
theorem advance_ok {c : Cfg} {p : Pool} {aToB reached : Bool} {rem out next : Nat}
    {r : Pool × Nat × Nat} (h : advance c p aToB rem out next reached = .ok r) :
    let dIn := stepIn p aToB next
    let fee := stepFee c rem dIn reached
    dIn + fee ≤ rem ∧ next < 2 ^ 128 ∧
      r = (book c p aToB next fee, rem - (dIn + fee), out + stepOut p aToB next) := by
  unfold advance at h
  dsimp only at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨by omega, by omega, rfl⟩

/-- A step that does not end at its target uses up the input. -/
theorem advance_rem {c : Cfg} {p : Pool} {aToB : Bool} {rem out next : Nat} {r : Pool × Nat × Nat}
    (h : advance c p aToB rem out next false = .ok r) : r.2.1 = 0 := by
  obtain ⟨h1, _, rfl⟩ := advance_ok h
  simp only [stepFee, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
  omega

theorem advance_price {c : Cfg} {p : Pool} {aToB reached : Bool} {rem out next : Nat}
    {r : Pool × Nat × Nat} (h : advance c p aToB rem out next reached = .ok r) :
    r.1.sqrtP.toNat = next := by
  obtain ⟨_, h2, rfl⟩ := advance_ok h
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h2)

theorem walk_done (c : Cfg) (aToB : Bool) (limit fuel : Nat) (p : Pool) (rem out : Nat)
    (h : rem = 0 ∨ p.sqrtP.toNat = limit) : walk c aToB limit fuel p rem out = .ok (p, rem, out) := by
  cases fuel <;> simp only [walk, h, ↓reduceIte]

/-- A walk that takes a step not ending at a tick. -/
theorem walk_step (c : Cfg) (aToB : Bool) (limit fuel : Nat) (p : Pool) (rem out next : Nat)
    (h : ¬ (rem = 0 ∨ p.sqrtP.toNat = limit)) (hn : stepPrice c p aToB limit rem = next)
    (hin : next ≠ c.boundary p aToB) :
    walk c aToB limit (fuel + 1) p rem out =
      match advance c p aToB rem out next (decide (next = target c p aToB limit)) with
      | .error e => .error e
      | .ok (p', rem', out') => walk c aToB limit fuel p' rem' out' := by
  rw [walk]
  simp only [h, hn, hin, ↓reduceIte]

/-- A swap that ends strictly inside the interval takes one step, and `finish` is that step. -/
theorem swap_one_step (c : Cfg) (p : Pool) (a : Args) (next : Nat) (reached : Bool)
    (h0 : a.amount ≠ 0) (h1 : ¬ (a.limit < c.minP ∨ c.maxP < a.limit ∨ a.limit = 0))
    (h2 : behind p a = false) (h3 : p.sqrtP.toNat ≠ a.limit)
    (hnext : stepPrice c p a.aToB a.limit a.amount = next)
    (hreach : decide (next = target c p a.aToB a.limit) = reached)
    (hin : next ≠ c.boundary p a.aToB) (hend : reached = true → next = a.limit) :
    finish c p a next reached = answer (swap c p a) := by
  unfold swap finish
  simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
  rw [walk_step c a.aToB a.limit (c.extra + 1) p a.amount 0 next (by simp [h0, h3]) hnext hin,
    hreach]
  cases hadv : advance c p a.aToB a.amount 0 next reached with
  | error e => rfl
  | ok r =>
    obtain ⟨p', rem', out'⟩ := r
    dsimp only
    rw [walk_done]
    cases reached with
    | false => exact .inl (advance_rem hadv)
    | true => exact .inr ((advance_price hadv).trans (hend rfl))

/-- **Where the kernel answers, it answers what the full swap does.** -/
theorem kernel_sound (c : Cfg) (p : Pool) (a : Args) (h : kernel c p a ≠ .fallback_full_vm) :
    kernel c p a = answer (swap c p a) := by
  unfold kernel at h ⊢
  by_cases h0 : a.amount = 0
  · simp only [h0, ↓reduceIte, swap]; rfl
  by_cases h1 : a.limit < c.minP ∨ c.maxP < a.limit ∨ a.limit = 0
  · simp only [h0, h1, ↓reduceIte, swap]; rfl
  cases h2 : behind p a with
  | true => simp only [h0, h1, h2, ↓reduceIte, swap]; rfl
  | false =>
  by_cases h3 : p.sqrtP.toNat = a.limit ∨ p.liq.toNat = 0
  · simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at h
  simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have h3' : p.sqrtP.toNat ≠ a.limit := fun e => h3 (.inl e)
  have hL : 0 < p.liq.toNat := Nat.pos_of_ne_zero fun e => h3 (.inr e)
  have hl0 : 0 < a.limit := by omega
  cases hd : a.aToB with
  | true =>
    simp only [hd, ↓reduceIte] at h ⊢
    have hb := boundaryA (cur := p.sqrtP.toNat) (amt := c.net' a.amount) hL
      (t := max (c.boundary p true) a.limit) (by omega)
    split
    · rename_i hq
      have hlt : max (c.boundary p true) a.limit <
          nextA p.liq.toNat p.sqrtP.toNat (c.net' a.amount) := by omega
      have hneed := hb.mp hlt
      refine swap_one_step c p a _ false h0 h1 h2 h3' ?_ ?_ ?_ ?_
      · simp only [stepPrice, target, hd, ↓reduceIte, Nat.not_le.mpr hneed]
      · simp only [target, hd, ↓reduceIte, decide_eq_false_iff_not]; omega
      · rw [hd]; omega
      · intro h; cases h
    · rename_i hq
      split
      · rename_i hlim
        have hmax : max (c.boundary p true) a.limit = a.limit := by omega
        rw [hmax] at hb
        have hneed : ¬ c.net' a.amount < deltaA true p.liq.toNat a.limit p.sqrtP.toNat :=
          fun e => hq (by have := hb.mpr e; omega)
        refine swap_one_step c p a _ true h0 h1 h2 h3' ?_ ?_ ?_ ?_
        · simp only [stepPrice, target, hd, ↓reduceIte, hmax, Nat.not_lt.mp hneed]
        · simp only [target, hd, ↓reduceIte, hmax, decide_true]
        · rw [hd]; omega
        · intro _; rfl
      · rename_i hlim
        simp only [hq, hlim, ↓reduceIte, ne_eq, not_true_eq_false] at h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hb := boundaryB (cur := p.sqrtP.toNat) (amt := c.net' a.amount) hL
      (t := min (c.boundary p false) a.limit)
    split
    · rename_i hq
      have hlt : nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) <
          min (c.boundary p false) a.limit := by omega
      have hneed := hb.mp hlt
      refine swap_one_step c p a _ false h0 h1 h2 h3' ?_ ?_ ?_ ?_
      · simp only [stepPrice, target, hd, Bool.false_eq_true, ↓reduceIte, Nat.not_le.mpr hneed]
      · simp only [target, hd, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
      · rw [hd]; omega
      · intro h; cases h
    · rename_i hq
      split
      · rename_i hlim
        have hmin : min (c.boundary p false) a.limit = a.limit := by omega
        rw [hmin] at hb
        have hneed : ¬ c.net' a.amount < deltaB true p.liq.toNat p.sqrtP.toNat a.limit :=
          fun e => hq (by have := hb.mpr e; omega)
        refine swap_one_step c p a _ true h0 h1 h2 h3' ?_ ?_ ?_ ?_
        · simp only [stepPrice, target, hd, Bool.false_eq_true, ↓reduceIte, hmin,
            Nat.not_lt.mp hneed]
        · simp only [target, hd, Bool.false_eq_true, ↓reduceIte, hmin, decide_true]
        · rw [hd]; omega
        · intro _; rfl
      · rename_i hlim
        simp only [hq, hlim, ↓reduceIte, ne_eq, not_true_eq_false] at h

/-- `fast` is a swap that succeeds, with its pool and its fill. -/
theorem kernel_fast (c : Cfg) (p : Pool) (a : Args) (p' : Pool) (o : Except Err Fill)
    (h : kernel c p a = .fast p' o) : ∃ f, o = .ok f ∧ swap c p a = .ok (p', f) := by
  have hs := kernel_sound c p a (by rw [h]; exact fun e => by cases e)
  rw [h] at hs
  cases hw : swap c p a with
  | error e => rw [hw] at hs; cases hs
  | ok r => rw [hw] at hs; cases hs; exact ⟨_, rfl, rfl⟩

/-- **Early abort**: a swap that fails; the pool is unchanged because nothing is written. -/
theorem kernel_abort (c : Cfg) (p : Pool) (a : Args) (o : Except Err Fill)
    (h : kernel c p a = .abort o) : ∃ e, o = .error e ∧ swap c p a = .error e := by
  have hs := kernel_sound c p a (by rw [h]; exact fun e => by cases e)
  rw [h] at hs
  cases hw : swap c p a with
  | ok r => rw [hw] at hs; cases hs
  | error e => rw [hw] at hs; cases hs; exact ⟨_, rfl, rfl⟩

theorem finish_ne_fallback (c : Cfg) (p : Pool) (a : Args) (n : Nat) (r : Bool) :
    finish c p a n r ≠ .fallback_full_vm := by
  unfold finish answer
  split <;> exact fun h => by cases h

/-- **The kernel hands over only at a tick**: when it does, the step of the full walk ends at the
initialized tick ahead, unless the pool has no liquidity or the price is the limit already. -/
theorem kernel_fallback (c : Cfg) (p : Pool) (a : Args) (h : kernel c p a = .fallback_full_vm) :
    p.liq.toNat = 0 ∨ p.sqrtP.toNat = a.limit ∨
      stepPrice c p a.aToB a.limit a.amount = c.boundary p a.aToB := by
  unfold kernel at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i h3; exact h3.symm.imp_right .inl
  rename_i h0 h1 h2 h3
  refine .inr (.inr ?_)
  have hL : 0 < p.liq.toNat := Nat.pos_of_ne_zero fun e => h3 (.inr e)
  have hl0 : 0 < a.limit := by omega
  cases hd : a.aToB with
  | true =>
    simp only [hd, ↓reduceIte] at h
    split at h; · exact absurd h (finish_ne_fallback _ _ _ _ _)
    split at h; · exact absurd h (finish_ne_fallback _ _ _ _ _)
    rename_i hq hlim
    have hb := boundaryA (cur := p.sqrtP.toNat) (amt := c.net' a.amount) hL
      (t := max (c.boundary p true) a.limit) (by omega)
    have hneed : ¬ _ := fun e => hq (by have := hb.mpr e; omega)
    simp only [stepPrice, target, ↓reduceIte, Nat.not_lt.mp hneed]
    omega
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    split at h; · exact absurd h (finish_ne_fallback _ _ _ _ _)
    split at h; · exact absurd h (finish_ne_fallback _ _ _ _ _)
    rename_i hq hlim
    have hb := boundaryB (cur := p.sqrtP.toNat) (amt := c.net' a.amount) hL
      (t := min (c.boundary p false) a.limit)
    have hneed : ¬ _ := fun e => hq (by have := hb.mpr e; omega)
    simp only [stepPrice, target, Bool.false_eq_true, ↓reduceIte, Nat.not_lt.mp hneed]
    omega

/-- **A nearer bound is safe.** The kernel may be given any interval inside the one between the two
initialized ticks: where it answers then, it answers what it does with the ticks themselves. So
transactions that name different tick arrays, or a part of an array, can share one interval. -/
theorem kernel_narrow (c : Cfg) (price' : Nat → Nat) (p : Pool) (a : Args)
    (hlo : c.price p.tick.toNat ≤ price' p.tick.toNat)
    (hhi : price' (p.tick.toNat + 1) ≤ c.price (p.tick.toNat + 1))
    (h : kernel { c with price := price' } p a ≠ .fallback_full_vm) :
    kernel { c with price := price' } p a = kernel c p a := by
  have hf : ∀ n r, finish { c with price := price' } p a n r = finish c p a n r := fun _ _ => rfl
  have hn : ∀ x, ({ c with price := price' } : Cfg).net' x = c.net' x := fun _ => rfl
  unfold kernel at h ⊢
  simp only [hf, hn, Cfg.boundary] at h ⊢
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  rename_i h0 h1 h2 h3
  simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h
  cases hd : a.aToB with
  | true =>
    simp only [hd, ↓reduceIte] at h ⊢
    generalize nextA p.liq.toNat p.sqrtP.toNat (c.net' a.amount) = q at h ⊢
    by_cases hq : price' p.tick.toNat < q ∧ a.limit < q
    · rw [ite_eq_left hq, ite_eq_left ⟨Nat.lt_of_le_of_lt hlo hq.1, hq.2⟩]
    · rw [ite_eq_right hq] at h ⊢
      by_cases hl : price' p.tick.toNat < a.limit
      · rw [ite_eq_left hl, ite_eq_right (fun e => hq ⟨Nat.lt_trans hl e.2, e.2⟩),
          ite_eq_left (Nat.lt_of_le_of_lt hlo hl)]
      · rw [ite_eq_right hl] at h; exact absurd rfl h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
    generalize nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) = q at h ⊢
    by_cases hq : q < price' (p.tick.toNat + 1) ∧ q < a.limit
    · rw [ite_eq_left hq, ite_eq_left ⟨Nat.lt_of_lt_of_le hq.1 hhi, hq.2⟩]
    · rw [ite_eq_right hq] at h ⊢
      by_cases hl : a.limit < price' (p.tick.toNat + 1)
      · rw [ite_eq_left hl, ite_eq_right (fun e => hq ⟨Nat.lt_trans e.2 hl, e.2⟩),
          ite_eq_left (Nat.lt_of_lt_of_le hl hhi)]
      · rw [ite_eq_right hl] at h; exact absurd rfl h

/-! ## 4. A run of swaps -/

/-- **The reference**: every swap in order by the full tick walk. A swap that fails changes
nothing. -/
def seqSwaps (c : Cfg) : Pool → List Args → Pool × List (Except Err Fill)
  | p, [] => (p, [])
  | p, a :: as =>
    match swap c p a with
    | .ok (p', f) => ((seqSwaps c p' as).1, .ok f :: (seqSwaps c p' as).2)
    | .error e => ((seqSwaps c p as).1, .error e :: (seqSwaps c p as).2)

/-- The kernel over a run, with the full walk where the kernel hands over. -/
def runSwaps (c : Cfg) : Pool → List Args → Pool × List (Except Err Fill)
  | p, [] => (p, [])
  | p, a :: as =>
    match kernel c p a with
    | .fast p' o => ((runSwaps c p' as).1, o :: (runSwaps c p' as).2)
    | .abort o => ((runSwaps c p as).1, o :: (runSwaps c p as).2)
    | .fallback_full_vm =>
      match swap c p a with
      | .ok (p', f) => ((runSwaps c p' as).1, .ok f :: (runSwaps c p' as).2)
      | .error e => ((runSwaps c p as).1, .error e :: (runSwaps c p as).2)

/-- **Fills, aborts and tick crossings in any order**: the kernel with the full walk at each
crossing returns the pool and the outcomes of the full walk throughout. -/
theorem runSwaps_eq (c : Cfg) (as : List Args) (p : Pool) : runSwaps c p as = seqSwaps c p as := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih =>
    unfold runSwaps seqSwaps
    cases hk : kernel c p a with
    | fast p' o =>
      obtain ⟨f, rfl, hs⟩ := kernel_fast c p a p' o hk
      simp only [hs, ih]
    | abort o =>
      obtain ⟨e, rfl, hs⟩ := kernel_abort c p a o hk
      simp only [hs, ih]
    | fallback_full_vm => cases swap c p a <;> simp only [ih]

/-- **The split index.** The register loop `regRun (kernel c)` stops at the first swap the kernel
hands over. Everything before that index is what sequential execution does, and sequential
execution of the rest starts from the pool the loop leaves. -/
theorem split_index (c : Cfg) (as : List Args) (p : Pool) :
    let r := regRun (kernel c) p as
    seqSwaps c p as =
      ((seqSwaps c r.1 (as.drop r.2.length)).1,
        r.2.map (·.2) ++ (seqSwaps c r.1 (as.drop r.2.length)).2) ∧
    ∀ a, as[r.2.length]? = some a → kernel c r.1 a = .fallback_full_vm := by
  induction as generalizing p with
  | nil => exact ⟨rfl, fun a h => by simp at h⟩
  | cons a as ih =>
    dsimp only
    simp only [regRun]
    rw [seqSwaps]
    cases hk : kernel c p a with
    | fast p' o =>
      obtain ⟨f, rfl, hs⟩ := kernel_fast c p a p' o hk
      obtain ⟨h1, h2⟩ := ih p'
      simp only [hs, List.length_cons, List.drop_succ_cons, List.map_cons, List.cons_append,
        List.getElem?_cons_succ]
      exact ⟨by rw [h1], h2⟩
    | abort o =>
      obtain ⟨e, rfl, hs⟩ := kernel_abort c p a o hk
      obtain ⟨h1, h2⟩ := ih p
      simp only [hs, List.length_cons, List.drop_succ_cons, List.map_cons, List.cons_append,
        List.getElem?_cons_succ]
      exact ⟨by rw [h1], h2⟩
    | fallback_full_vm =>
      simp only [List.length_nil, List.drop_zero, List.map_nil, List.nil_append,
        List.getElem?_cons_zero, Option.some.injEq]
      exact ⟨(seqSwaps.eq_2 c p a as).symm, fun b hb => hb ▸ hk⟩

/-! ## 5. What a step keeps -/

theorem settle_ok {a : Args} {r : Pool × Nat × Nat} {p' : Pool} {f : Fill}
    (h : settle a r = .ok (p', f)) :
    f = { aToB := a.aToB, paid := a.amount - r.2.1, got := r.2.2 } ∧
    p'.sqrtP = r.1.sqrtP ∧ p'.liq = r.1.liq ∧ p'.tick = r.1.tick ∧
    a.minOut ≤ f.got ∧ a.balOut + f.got < 2 ^ 64 ∧
    (if a.aToB then p'.vaultA.toNat = r.1.vaultA.toNat + f.paid ∧
        p'.vaultB.toNat + f.got = r.1.vaultB.toNat
      else p'.vaultB.toNat = r.1.vaultB.toNat + f.paid ∧
        p'.vaultA.toNat + f.got = r.1.vaultA.toNat) := by
  obtain ⟨p, rem, out⟩ := r
  have hA := p.vaultA.isLt
  have hB := p.vaultB.isLt
  unfold settle at h
  cases hd : a.aToB <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [BitVec.toNat_ofNat]
    omega

theorem advance_vaults {c : Cfg} {p : Pool} {aToB reached : Bool} {rem out next : Nat}
    {r : Pool × Nat × Nat} (h : advance c p aToB rem out next reached = .ok r) :
    r.1.vaultA = p.vaultA ∧ r.1.vaultB = p.vaultB ∧ r.1.liq = p.liq ∧ r.1.tick = p.tick := by
  obtain ⟨_, _, rfl⟩ := advance_ok h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem cross_vaults {c : Cfg} {p p' : Pool} {aToB : Bool} (h : cross c p aToB = .ok p') :
    p'.vaultA = p.vaultA ∧ p'.vaultB = p.vaultB := by
  unfold cross at h
  cases aToB <;> simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte] at h
  all_goals
    split at h; · cases h
    first
    | cases h; exact ⟨rfl, rfl⟩
    | split at h; · cases h
      cases h; exact ⟨rfl, rfl⟩

/-- The walk moves the price, not the vaults. -/
theorem walk_vaults (c : Cfg) (aToB : Bool) (limit : Nat) : ∀ (fuel : Nat) (p : Pool)
    (rem out : Nat) (r : Pool × Nat × Nat), walk c aToB limit fuel p rem out = .ok r →
    r.1.vaultA = p.vaultA ∧ r.1.vaultB = p.vaultB := by
  intro fuel
  induction fuel with
  | zero =>
    intro p rem out r h
    unfold walk at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  | succ fuel ih =>
    intro p rem out r h
    unfold walk at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · cases h
      · rename_i p' rem' out' hadv
        obtain ⟨e1, e2, _, _⟩ := advance_vaults hadv
        split at h
        · split at h
          · cases h
          · rename_i p'' hc
            obtain ⟨d1, d2⟩ := cross_vaults hc
            obtain ⟨g1, g2⟩ := ih _ _ _ _ h
            exact ⟨g1.trans (d1.trans e1), g2.trans (d2.trans e2)⟩
        · obtain ⟨g1, g2⟩ := ih _ _ _ _ h
          exact ⟨g1.trans e1, g2.trans e2⟩

/-- **One swap's books balance**, however many ticks it crosses: the vault of the token sold
gains what the user paid, the other loses what the user got, and the user pays at most the amount
named and gets at least the minimum. -/
theorem swap_conserves {c : Cfg} {p p' : Pool} {a : Args} {f : Fill}
    (h : swap c p a = .ok (p', f)) :
    f.aToB = a.aToB ∧ f.paid ≤ a.amount ∧ a.minOut ≤ f.got ∧ a.balOut + f.got < 2 ^ 64 ∧
    (if a.aToB then p'.vaultA.toNat = p.vaultA.toNat + f.paid ∧
        p'.vaultB.toNat + f.got = p.vaultB.toNat
      else p'.vaultB.toNat = p.vaultB.toNat + f.paid ∧
        p'.vaultA.toNat + f.got = p.vaultA.toNat) := by
  unfold swap at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i r hw
    obtain ⟨hf, _, _, _, hmin, hroom, hv⟩ := settle_ok h
    obtain ⟨e1, e2⟩ := walk_vaults _ _ _ _ _ _ _ _ hw
    rw [e1, e2] at hv
    exact ⟨by rw [hf], by rw [hf]; exact Nat.sub_le _ _, hmin, hroom, hv⟩

/-- Token A paid in and out over a list of outcomes, and token B. -/
def paidA : List (Except Err Fill) → Nat
  | [] => 0
  | .ok f :: os => (if f.aToB then f.paid else 0) + paidA os
  | .error _ :: os => paidA os
def gotA : List (Except Err Fill) → Nat
  | [] => 0
  | .ok f :: os => (if f.aToB then 0 else f.got) + gotA os
  | .error _ :: os => gotA os
def paidB : List (Except Err Fill) → Nat
  | [] => 0
  | .ok f :: os => (if f.aToB then 0 else f.paid) + paidB os
  | .error _ :: os => paidB os
def gotB : List (Except Err Fill) → Nat
  | [] => 0
  | .ok f :: os => (if f.aToB then f.got else 0) + gotB os
  | .error _ :: os => gotB os

/-- **Vault conservation over a run** of any mix of fills, failed probes and tick crossings: each
vault holds what it held, plus what was paid in, minus what was paid out. -/
theorem runSwaps_conserves (c : Cfg) (as : List Args) (p : Pool) :
    let r := runSwaps c p as
    r.1.vaultA.toNat + gotA r.2 = p.vaultA.toNat + paidA r.2 ∧
    r.1.vaultB.toNat + gotB r.2 = p.vaultB.toNat + paidB r.2 := by
  dsimp only
  rw [runSwaps_eq]
  induction as generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold seqSwaps
    cases hs : swap c p a with
    | error e => exact ih p
    | ok r =>
      obtain ⟨p', f⟩ := r
      obtain ⟨hd, _, _, _, hv⟩ := swap_conserves hs
      obtain ⟨h1, h2⟩ := ih p'
      simp only [gotA, paidA, gotB, paidB, hd]
      cases ha : a.aToB <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> omega

theorem nextA_le {L cur amt : Nat} (hL : 0 < L) : nextA L cur amt ≤ cur := by
  have hN : 0 < L * Q := Nat.mul_pos hL (by decide)
  unfold nextA
  rw [ceilDiv_le (by omega), Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem finish_fast {c : Cfg} {p p' : Pool} {a : Args} {next : Nat} {reached : Bool}
    {o : Except Err Fill} (h : finish c p a next reached = .fast p' o) :
    p'.sqrtP.toNat = next ∧ p'.liq = p.liq ∧ p'.tick = p.tick := by
  unfold finish at h
  cases hadv : advance c p a.aToB a.amount 0 next reached with
  | error e => rw [hadv] at h; cases h
  | ok r =>
    rw [hadv] at h
    dsimp only at h
    cases hs : settle a r with
    | error e => rw [hs] at h; cases h
    | ok q =>
      rw [hs] at h
      cases h
      obtain ⟨_, e1, e2, e3, _⟩ := settle_ok hs
      obtain ⟨_, _, e4, e5⟩ := advance_vaults hadv
      exact ⟨by rw [e1]; exact advance_price hadv, e2.trans e4, e3.trans e5⟩

/-- **The interval, its liquidity and its tick are loop constants.** A `fast` step from a price in
`[lo, hi)` ends in `[lo, hi)` and changes neither the tick nor the liquidity, so a run needs them
(and any reciprocal of the liquidity) once. -/
theorem kernel_fast_interval {c : Cfg} {p p' : Pool} {a : Args} {o : Except Err Fill}
    (h : kernel c p a = .fast p' o) (hlo : c.price p.tick.toNat ≤ p.sqrtP.toNat)
    (hhi : p.sqrtP.toNat < c.price (p.tick.toNat + 1)) :
    p'.tick = p.tick ∧ p'.liq = p.liq ∧
      c.price p'.tick.toNat ≤ p'.sqrtP.toNat ∧ p'.sqrtP.toNat < c.price (p'.tick.toNat + 1) := by
  unfold kernel at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h0 h1 h2 h3
  have hL : 0 < p.liq.toNat := Nat.pos_of_ne_zero fun e => h3 (.inr e)
  have key : ∀ next r, finish c p a next r = .fast p' o → c.price p.tick.toNat ≤ next →
      next < c.price (p.tick.toNat + 1) → _ := fun next r hf h1 h2 => by
    obtain ⟨e1, e2, e3⟩ := finish_fast hf
    exact (⟨e3, e2, by rw [e3, e1]; exact h1, by rw [e3, e1]; exact h2⟩ :
      p'.tick = p.tick ∧ p'.liq = p.liq ∧
        c.price p'.tick.toNat ≤ p'.sqrtP.toNat ∧ p'.sqrtP.toNat < c.price (p'.tick.toNat + 1))
  unfold behind at h2
  dsimp only at h
  cases hd : a.aToB with
  | true =>
    simp only [hd, Cfg.boundary, ↓reduceIte, decide_eq_true_eq] at h h2
    have hle := nextA_le (cur := p.sqrtP.toNat) (amt := c.net' a.amount) hL
    split at h; · exact key _ _ h (by omega) (by omega)
    split at h; · exact key _ _ h (by omega) (by omega)
    cases h
  | false =>
    simp only [hd, Cfg.boundary, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h h2
    have hge : p.sqrtP.toNat ≤ nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) :=
      Nat.le_add_right _ _
    split at h; · exact key _ _ h (by omega) (by omega)
    split at h; · exact key _ _ h (by omega) (by omega)
    cases h

/-! ## 6. The pool as account bytes -/

/-- `n` little-endian bytes of `x`. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => x.toUInt8 :: le n (x / 256)

/-- The value of little-endian bytes. -/
def unle : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * unle bs

@[simp] theorem le_length (n x : Nat) : (le n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [le, ih]

theorem unle_lt (l : List UInt8) : unle l < 256 ^ l.length := by
  induction l with
  | nil => simp [unle]
  | cons b bs ih =>
    have := b.toNat_lt
    simp only [unle, List.length_cons, Nat.pow_succ]
    omega

theorem unle_le (n x : Nat) (h : x < 256 ^ n) : unle (le n x) = x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at h; simp only [le, unle]; omega
  | succ n ih =>
    simp only [le, unle]
    rw [ih (x / 256) (by rw [Nat.pow_succ] at h; omega)]
    have : x.toUInt8.toNat = x % 256 := by simp [Nat.toUInt8, UInt8.toNat_ofNat']
    omega

theorem le_unle (l : List UInt8) : le l.length (unle l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.toNat_lt
    simp only [List.length_cons, unle, le]
    rw [show (b.toNat + 256 * unle bs) / 256 = unle bs by omega, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega

/-- The bytes of an account's data. -/
abbrev dataOf (a : AccountState) : List UInt8 := a.data.data.toList

/-- Overwrite the start of an account's data. -/
def patch (a : AccountState) (bs : List UInt8) : AccountState :=
  { a with data := ⟨(bs ++ (dataOf a).drop bs.length).toArray⟩ }

theorem dataOf_patch (a : AccountState) (bs : List UInt8) :
    dataOf (patch a bs) = bs ++ (dataOf a).drop bs.length := rfl

theorem patch_take (a : AccountState) (n : Nat) (h : n ≤ (dataOf a).length) :
    patch a ((dataOf a).take n) = a := by
  unfold patch
  have hn : ((dataOf a).take n).length = n := by simp only [List.length_take]; omega
  rw [hn, List.take_append_drop]

theorem patch_patch (a : AccountState) (x y : List UInt8) (h : x.length = y.length) :
    patch (patch a x) y = patch a y := by
  unfold patch
  simp only [dataOf, ← h, List.drop_left]

/-- The field of `n` bytes at offset `off`. -/
def field (l : List UInt8) (off n : Nat) : Nat := unle ((l.drop off).take n)

theorem field_lt (l : List UInt8) (off n : Nat) : field l off n < 256 ^ n :=
  Nat.lt_of_lt_of_le (unle_lt _) (Nat.pow_le_pow_right (by decide) (by
    simp only [List.length_take]; omega))

theorem le_field (l : List UInt8) (off n : Nat) (h : off + n ≤ l.length) :
    le n (field l off n) = (l.drop off).take n := by
  have hn : ((l.drop off).take n).length = n := by
    simp only [List.length_take, List.length_drop]; omega
  have := le_unle ((l.drop off).take n)
  rwa [hn] at this

theorem field_skip (x l : List UInt8) (off n : Nat) (h : x.length ≤ off) :
    field (x ++ l) off n = field l (off - x.length) n := by
  unfold field
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

theorem field_head (n v : Nat) (l : List UInt8) (h : v < 256 ^ n) :
    field (le n v ++ l) 0 n = v := by
  unfold field
  rw [List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    unle_le n v h]

/-- The words of the pool account, at the start of its data. -/
def poolBytes (p : Pool) : List UInt8 :=
  le 16 p.sqrtP.toNat ++ (le 16 p.liq.toNat ++ (le 16 p.growthA.toNat ++ (le 16 p.growthB.toNat ++
    (le 8 p.protoA.toNat ++ (le 8 p.protoB.toNat ++
      (le 8 p.fundA.toNat ++ (le 8 p.fundB.toNat ++ le 4 p.tick.toNat)))))))

theorem poolBytes_length (p : Pool) : (poolBytes p).length = 100 := by
  simp [poolBytes]

/-- The pool from the data of its account and of its two vaults. -/
def poolOf (l va vb : List UInt8) : Pool where
  sqrtP   := BitVec.ofNat _ (field l 0 16)
  liq     := BitVec.ofNat _ (field l 16 16)
  growthA := BitVec.ofNat _ (field l 32 16)
  growthB := BitVec.ofNat _ (field l 48 16)
  protoA  := BitVec.ofNat _ (field l 64 8)
  protoB  := BitVec.ofNat _ (field l 72 8)
  fundA   := BitVec.ofNat _ (field l 80 8)
  fundB   := BitVec.ofNat _ (field l 88 8)
  tick    := BitVec.ofNat _ (field l 96 4)
  vaultA  := BitVec.ofNat _ (field va 0 8)
  vaultB  := BitVec.ofNat _ (field vb 0 8)

theorem poolOf_poolBytes (p : Pool) (r ra rb : List UInt8) :
    poolOf (poolBytes p ++ r) (le 8 p.vaultA.toNat ++ ra) (le 8 p.vaultB.toNat ++ rb) = p := by
  have h16 : ∀ x : BitVec 128, x.toNat < 256 ^ 16 := fun x => x.isLt
  have h8 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x => x.isLt
  have h4 : ∀ x : BitVec 32, x.toNat < 256 ^ 4 := fun x => x.isLt
  unfold poolOf poolBytes
  simp only [List.append_assoc]
  have s16 : ∀ x l off n, 16 ≤ off → field (le 16 x ++ l) off n = field l (off - 16) n :=
    fun x l off n h => by rw [field_skip _ _ _ _ (by rwa [le_length]), le_length]
  have s8 : ∀ x l off n, 8 ≤ off → field (le 8 x ++ l) off n = field l (off - 8) n :=
    fun x l off n h => by rw [field_skip _ _ _ _ (by rwa [le_length]), le_length]
  simp only [s16, s8, Nat.reduceLeDiff, Nat.le_refl, Nat.reduceSub, Nat.sub_self,
    field_head 16 _ _ (h16 _), field_head 8 _ _ (h8 _), field_head 4 _ _ (h4 _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem poolBytes_poolOf (l va vb : List UInt8) (h : 100 ≤ l.length) :
    poolBytes (poolOf l va vb) = l.take 100 := by
  have h16 : ∀ off, (BitVec.ofNat 128 (field l off 16)).toNat = field l off 16 := fun off =>
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (field_lt l off 16))
  have h8 : ∀ off, (BitVec.ofNat 64 (field l off 8)).toNat = field l off 8 := fun off =>
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (field_lt l off 8))
  have h4 : ∀ off, (BitVec.ofNat 32 (field l off 4)).toNat = field l off 4 := fun off =>
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (field_lt l off 4))
  unfold poolBytes poolOf
  simp only [h16, h8, h4]
  rw [le_field l 0 16 (by omega), le_field l 16 16 (by omega), le_field l 32 16 (by omega),
    le_field l 48 16 (by omega), le_field l 64 8 (by omega), le_field l 72 8 (by omega),
    le_field l 80 8 (by omega), le_field l 88 8 (by omega), le_field l 96 4 (by omega),
    List.drop_zero]
  have t : ∀ a b, l.take (a + b) = l.take a ++ (l.drop a).take b := fun a b => List.take_add
  rw [show (100 : Nat) = 96 + 4 by rfl, t, show (96 : Nat) = 88 + 8 by rfl, t,
    show (88 : Nat) = 80 + 8 by rfl, t, show (80 : Nat) = 72 + 8 by rfl, t,
    show (72 : Nat) = 64 + 8 by rfl, t, show (64 : Nat) = 48 + 16 by rfl, t,
    show (48 : Nat) = 32 + 16 by rfl, t, show (32 : Nat) = 16 + 16 by rfl, t]
  simp only [List.append_assoc]

/-- The accounts of a pool: its state and its two vaults. -/
structure Venue where
  pool   : Pubkey
  vaultA : Pubkey
  vaultB : Pubkey
  hAB : vaultA ≠ vaultB
  hpA : vaultA ≠ pool
  hpB : vaultB ≠ pool

/-- The three accounts are long enough. -/
def Venue.wfB (v : Venue) (b : BankState) : Bool :=
  decide (100 ≤ (dataOf (b v.pool)).length) && decide (8 ≤ (dataOf (b v.vaultA)).length) &&
    decide (8 ≤ (dataOf (b v.vaultB)).length)

def Venue.write (v : Venue) (b : BankState) (p : Pool) : BankState := fun k =>
  if k = v.pool then patch (b k) (poolBytes p)
  else if k = v.vaultA then patch (b k) (le 8 p.vaultA.toNat)
  else if k = v.vaultB then patch (b k) (le 8 p.vaultB.toNat)
  else b k

theorem Venue.wfB_iff (v : Venue) (b : BankState) : v.wfB b = true ↔
    100 ≤ (dataOf (b v.pool)).length ∧ 8 ≤ (dataOf (b v.vaultA)).length ∧
      8 ≤ (dataOf (b v.vaultB)).length := by
  simp [Venue.wfB, and_assoc]

theorem patch_length (a : AccountState) (bs : List UInt8) (h : bs.length ≤ (dataOf a).length) :
    (dataOf (patch a bs)).length = (dataOf a).length := by
  rw [dataOf_patch, List.length_append, List.length_drop]; omega

theorem patch_word (a : AccountState) (h : 8 ≤ (dataOf a).length) :
    patch a (le 8 (BitVec.ofNat 64 (field (dataOf a) 0 8)).toNat) = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (field_lt _ 0 8), le_field _ 0 8 (by omega),
    List.drop_zero, patch_take a 8 h]

/-- The lens onto the pool's words and its vaults' balances. -/
def Venue.lens (v : Venue) : Acc Pool where
  keys k := decide (k = v.pool) || decide (k = v.vaultA) || decide (k = v.vaultB)
  wf b := v.wfB b = true
  get b := poolOf (dataOf (b v.pool)) (dataOf (b v.vaultA)) (dataOf (b v.vaultB))
  set b p := v.write b p
  wf_congr b b' h hw := by
    rw [Venue.wfB_iff] at hw ⊢
    rwa [← h v.pool (by simp), ← h v.vaultA (by simp), ← h v.vaultB (by simp)]
  wf_set b p hw := by
    rw [Venue.wfB_iff] at hw ⊢
    simp only [Venue.write, ↓reduceIte, v.hpA, v.hpB, v.hAB.symm]
    rw [patch_length _ _ (by rw [poolBytes_length]; exact hw.1),
      patch_length _ _ (by rw [le_length]; exact hw.2.1),
      patch_length _ _ (by rw [le_length]; exact hw.2.2)]
    exact hw
  set_congr b b' p k h := by simp only [Venue.write, h]
  set_frame b p k h := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [Venue.write, h.1.1, h.1.2, h.2, ↓reduceIte]
  set_get b hw := by
    rw [Venue.wfB_iff] at hw
    funext k
    unfold Venue.write
    split
    · rename_i hk; subst hk; rw [poolBytes_poolOf _ _ _ hw.1, patch_take _ _ hw.1]
    · split
      · rename_i hk; subst hk; exact patch_word _ hw.2.1
      · split
        · rename_i hk; subst hk; exact patch_word _ hw.2.2
        · rfl
  get_set b p _ := by
    simp only [Venue.write, ↓reduceIte, v.hpA, v.hpB, v.hAB.symm, dataOf_patch]
    exact poolOf_poolBytes _ _ _ _
  set_set b p p' _ := by
    funext k
    unfold Venue.write
    split
    · exact patch_patch _ _ _ (by rw [poolBytes_length, poolBytes_length])
    · split
      · exact patch_patch _ _ _ (by simp)
      · split
        · exact patch_patch _ _ _ (by simp)
        · rfl

/-! ## 7. Transactions -/

/-- A swap transaction: the user, whether the user signed, the user's token accounts for the
token paid and the token received, and the instruction's arguments. -/
structure SwapTx where
  user   : Pubkey
  signed : Bool
  ataIn  : Pubkey
  ataOut : Pubkey
  aToB   : Bool
  amount : BitVec 64
  limit  : BitVec 128
  minOut : BitVec 64

/-- The balance of `user`'s token account: eight bytes of amount, then the user's address. -/
def balance (user : Pubkey) (a : AccountState) : Option Nat :=
  if 8 ≤ (dataOf a).length ∧ (dataOf a).drop 8 = user.data.toList then some (field (dataOf a) 0 8)
  else none

/-- **Phase 1.** Everything about a transaction that does not depend on the pool: the signature,
the user's token accounts and the balance. -/
def digest (t : SwapTx) (b : BankState) : Except Err Args :=
  if t.signed = false then .error .unsigned
  else if t.ataIn = t.ataOut then .error .badAccount
  else
    match balance t.user (b t.ataIn), balance t.user (b t.ataOut) with
    | some balIn, some balOut =>
      if balIn < t.amount.toNat then .error .insufficientFunds
      else .ok { aToB := t.aToB, amount := t.amount.toNat, limit := t.limit.toNat,
                 minOut := t.minOut.toNat, balIn, balOut }
    | _, _ => .error .badAccount

/-- **Phase 3.** The user's token accounts after a fill. -/
def credit (t : SwapTx) (b : BankState) (a : Args) (f : Fill) : BankState := fun k =>
  if k = t.ataIn then patch (b k) (le 8 (a.balIn - f.paid))
  else if k = t.ataOut then patch (b k) (le 8 (a.balOut + f.got))
  else b k

/-- **A swap transaction on a bank**: the checks, the full tick walk on the pool, the transfers. A
transaction that fails changes nothing. -/
def exec (v : Venue) (c : Cfg) (b : BankState) (t : SwapTx) : BankState × Except Err Fill :=
  match digest t b with
  | .error e => (b, .error e)
  | .ok a =>
    if v.wfB b then
      match swap c (v.lens.get b) a with
      | .error e => (b, .error e)
      | .ok (p, f) => (credit t (v.lens.set b p) a f, .ok f)
    else (b, .error .badPool)

def SwapTx.names (v : Venue) (t : SwapTx) (k : Pubkey) : Bool :=
  v.lens.keys k || decide (k = t.ataIn) || decide (k = t.ataOut)

theorem digest_congr (t : SwapTx) {b b' : BankState} (h1 : b t.ataIn = b' t.ataIn)
    (h2 : b t.ataOut = b' t.ataOut) : digest t b = digest t b' := by
  unfold digest; rw [h1, h2]

theorem credit_congr (t : SwapTx) (a : Args) (f : Fill) {b b' : BankState} {k : Pubkey}
    (h : b k = b' k) : credit t b a f k = credit t b' a f k := by
  simp only [credit, h]

theorem names_hot {v : Venue} {t : SwapTx} {k : Pubkey} (h : v.lens.keys k = true) :
    t.names v k = true := by simp [SwapTx.names, h]

theorem names_in (v : Venue) (t : SwapTx) : t.names v t.ataIn = true := by simp [SwapTx.names]

theorem names_out (v : Venue) (t : SwapTx) : t.names v t.ataOut = true := by simp [SwapTx.names]

theorem exec_congr (v : Venue) (c : Cfg) {b b' : BankState} (t : SwapTx)
    (h : ∀ k, t.names v k = true → b k = b' k) :
    (exec v c b t).2 = (exec v c b' t).2 ∧
      ∀ k, b k = b' k → (exec v c b t).1 k = (exec v c b' t).1 k := by
  have hk : ∀ k, v.lens.keys k = true → b k = b' k := fun k hk => h k (names_hot hk)
  have hw : v.wfB b = v.wfB b' := Bool.eq_iff_iff.mpr
    ⟨v.lens.wf_congr b b' hk, v.lens.wf_congr b' b fun k h' => (hk k h').symm⟩
  unfold exec
  rw [digest_congr t (h _ (names_in v t)) (h _ (names_out v t)), hw]
  cases digest t b' with
  | error e => exact ⟨rfl, fun k h => h⟩
  | ok a =>
    dsimp only
    cases hb : v.wfB b' with
    | false => exact ⟨rfl, fun k h => h⟩
    | true =>
      simp only [↓reduceIte]
      rw [Acc.get_congr v.lens hk hb]
      cases swap c (v.lens.get b') a with
      | error e => exact ⟨rfl, fun k h => h⟩
      | ok r => exact ⟨rfl, fun k h => credit_congr t a r.2 (v.lens.set_congr b b' r.1 k h)⟩

/-- Swap transactions as a lock-disciplined semantics: each names the pool, the vaults and the
user's two token accounts. -/
def clmmSem (v : Venue) (c : Cfg) : Sem SwapTx (Except Err Fill) where
  step := exec v c
  reads t k := t.names v k
  writes t k := t.names v k
  writes_reads _ _ h := h
  frame b t k h := by
    simp only [SwapTx.names, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    unfold exec
    cases digest t b with
    | error e => rfl
    | ok a =>
      dsimp only
      split
      · cases swap c (v.lens.get b) a with
        | error e => rfl
        | ok r =>
          simp only [credit, h.1.2, h.2, ↓reduceIte]
          exact v.lens.set_frame _ _ _ h.1.1
      · rfl
  outcome_local _ _ t h := (exec_congr v c t h).1
  post_local _ _ t h k hk := (exec_congr v c t h).2 k hk

/-- **The three phases.** -/
def clmmFission (c : Cfg) :
    Fission SwapTx (Except Err Fill) Pool (Except Err Args) (Except Err Fill) Unit where
  pre t b := digest t b
  reduce p d := match d with
    | .error e => .abort (.error e)
    | .ok a => kernel c p a
  post t b o :=
    { bank := match digest t b, o with
        | .ok a, .ok f => credit t b a f
        | _, _ => b
      fee := ()
      outcome := o }

/-- The user's token accounts are not the pool's accounts. -/
def SwapTx.Private (v : Venue) (t : SwapTx) : Prop :=
  v.lens.keys t.ataIn = false ∧ v.lens.keys t.ataOut = false

theorem clmm_spec (v : Venue) (c : Cfg) (bank0 : BankState) (t : SwapTx) (hpr : t.Private v) :
    TxFissionSpec (clmmSem v c) v.lens Acc.none DeltaAlg.none (clmmFission c)
      (fun b => v.wfB b = true) bank0 t := by
  have hhot : ∀ k, hot v.lens Acc.none k = v.lens.keys k := fun k => by simp [hot, Acc.none]
  have hdig : ∀ cb : BankState, (∀ k, hot v.lens Acc.none k = false →
      (clmmSem v c).reads t k = true → cb k = bank0 k) → digest t cb = digest t bank0 :=
    fun cb h => digest_congr t (h _ (by rw [hhot]; exact hpr.1) (names_in v t))
      (h _ (by rw [hhot]; exact hpr.2) (names_out v t))
  constructor
  · intro cb p' o hpriv hw hr _
    simp only [clmmFission] at hr
    have hd := hdig cb hpriv
    cases hdg : digest t bank0 with
    | error e => rw [hdg] at hr; cases hr
    | ok a =>
      rw [hdg] at hr hd
      obtain ⟨f, rfl, hs⟩ := kernel_fast c _ a p' o hr
      have hstep : (clmmSem v c).step cb t = (credit t (v.lens.set cb p') a f, .ok f) := by
        show exec v c cb t = _
        unfold exec
        rw [hd]
        simp only [hw, ↓reduceIte, hs]
      rw [hstep]
      simp only [clmmFission, hdg]
      refine ⟨by trivial, fun k hk hwr => ?_, fun k hk => ?_⟩
      · refine credit_congr t a f ?_
        rw [hhot] at hk
        rw [v.lens.set_frame _ _ _ hk]
        exact hpriv k (by rw [hhot]; exact hk) hwr
      · rw [hhot] at hk
        have h1 : k ≠ t.ataIn := fun e => by rw [e, hpr.1] at hk; cases hk
        have h2 : k ≠ t.ataOut := fun e => by rw [e, hpr.2] at hk; cases hk
        simp only [credit, h1, h2, ↓reduceIte]
        rfl
  · intro cb o hpriv hw hr
    simp only [clmmFission] at hr
    have hd := hdig cb hpriv
    have done : ∀ e, o = .error e → (clmmSem v c).step cb t = (cb, .error e) → _ :=
      fun e ho hstep => (by
        subst ho
        rw [hstep]
        refine ⟨rfl, fun k hk hwr => ?_, fun k _ => rfl⟩
        have : ((clmmFission c).post t bank0 (.error e)).bank = bank0 := by
          simp only [clmmFission]
          split
          · rename_i h; cases h
          · rfl
        rw [this]
        exact hpriv k hk hwr :
        ((clmmSem v c).step cb t).2 = ((clmmFission c).post t bank0 o).outcome ∧
        (∀ k, hot v.lens Acc.none k = false → (clmmSem v c).writes t k = true →
          ((clmmSem v c).step cb t).1 k = ((clmmFission c).post t bank0 o).bank k) ∧
        (∀ k, hot v.lens Acc.none k = true → ((clmmSem v c).step cb t).1 k = cb k))
    cases hdg : digest t bank0 with
    | error e =>
      rw [hdg] at hr hd
      cases hr
      refine done e rfl ?_
      show exec v c cb t = _
      unfold exec
      rw [hd]
    | ok a =>
      rw [hdg] at hr hd
      obtain ⟨e, rfl, hs⟩ := kernel_abort c _ a o hr
      refine done e rfl ?_
      show exec v c cb t = _
      unfold exec
      rw [hd]
      simp only [hw, ↓reduceIte, hs]

/-- No two transactions of a batch share a user token account. -/
def UsersDisjoint (txs : List SwapTx) : Prop :=
  txs.Pairwise fun s t => s.ataIn ≠ t.ataIn ∧ s.ataIn ≠ t.ataOut ∧ s.ataOut ≠ t.ataIn ∧
    s.ataOut ≠ t.ataOut

/-- **Split execution of a batch on one concentrated-liquidity pool equals sequential execution.**
For every batch of swaps by users with token accounts of their own, in any mix of fills inside the
tick interval, failed probes, partial fills at a price limit and swaps that cross ticks, the
three-phase executor (the users' checks from the batch-start bank, the kernel on the pool's words
in order with the full walk at a tick, the users' token accounts at the end) returns every byte of
every account and every outcome of executing the swaps one after the other. -/
theorem clmm_split_batch_sound (v : Venue) (c : Cfg) (bank0 : BankState) (txs : List SwapTx)
    (hpriv : ∀ t ∈ txs, t.Private v) (hdisj : UsersDisjoint txs) :
    seqExec (clmmSem v c) bank0 txs =
      fissionBatchExec (clmmSem v c) v.lens Acc.none DeltaAlg.none (clmmFission c) v.wfB
        (fun _ _ => true) bank0 txs := by
  have hhot : ∀ k, hot v.lens Acc.none k = v.lens.keys k := fun k => by simp [hot, Acc.none]
  refine split_fission_batch_sound (clmmSem v c) v.lens Acc.none DeltaAlg.none _ _ _
    (fun b => v.wfB b = true) bank0 txs (fun _ h => h) (fun _ h => ⟨h, trivial⟩)
    (fun g q hag h => v.lens.wf_congr g q (fun k hk => (hag k (by rw [hhot]; exact hk)).symm) h)
    (fun _ _ _ => trivial) ?_ (fun t ht => clmm_spec v c bank0 t (hpriv t ht))
  refine hdisj.imp fun {s t} h k hs ht => ?_
  rw [hhot]
  simp only [clmmSem, SwapTx.names, Bool.or_eq_true, decide_eq_true_eq] at hs ht
  rcases hs with (hs | rfl) | rfl
  · simpa using hs
  · rcases ht with (ht | ht) | ht
    · simpa using ht
    · exact absurd ht h.1
    · exact absurd ht h.2.1
  · rcases ht with (ht | ht) | ht
    · simpa using ht
    · exact absurd ht h.2.2.1
    · exact absurd ht h.2.2.2

/-- **One load, one flush.** Over a stretch the kernel does not hand over, Phase 2 is the loop on
the pool's words held in registers, between reading them once and writing them once. -/
theorem clmm_register_stretch (v : Venue) (c : Cfg) (bank0 g : BankState)
    (tds : List (SwapTx × Except Err Args)) (hg : v.wfB g = true)
    (hlen : (regRun (clmmFission c).reduce (v.lens.get g) (tds.map (·.2))).2.length = tds.length) :
    (phase2 (clmmSem v c) v.lens Acc.none DeltaAlg.none (clmmFission c) v.wfB (fun _ _ => true)
      bank0 g tds).1 =
      v.lens.set g (regRun (clmmFission c).reduce (v.lens.get g) (tds.map (·.2))).1 := by
  rw [phase2_register_stretch (clmmSem v c) v.lens Acc.none DeltaAlg.none (clmmFission c) v.wfB
    (fun _ _ => true) bank0 (fun _ _ => rfl) (fun _ h => ⟨h, trivial⟩) (fun _ _ => rfl)
    (fun g s _ h => v.lens.wf_set g s h) tds g hg hlen]
  rfl

/-- The token amount in an account. -/
def tokens (b : BankState) (k : Pubkey) : Nat := field (dataOf (b k)) 0 8

theorem tokens_patch (b : BankState) (k : Pubkey) (x : Nat) (h : x < 2 ^ 64) :
    field (dataOf (patch (b k) (le 8 x))) 0 8 = x := by
  rw [dataOf_patch]; exact field_head 8 x _ h

/-- **A transaction makes and loses no tokens**, wherever its price goes: the user's account and
the vault of the token paid hold together what they held before, and so do those of the token
received. -/
theorem step_conserves (v : Venue) (c : Cfg) (b : BankState) (t : SwapTx) (hpr : t.Private v) :
    let vIn := if t.aToB then v.vaultA else v.vaultB
    let vOut := if t.aToB then v.vaultB else v.vaultA
    let b' := (exec v c b t).1
    tokens b' vIn + tokens b' t.ataIn = tokens b vIn + tokens b t.ataIn ∧
    tokens b' vOut + tokens b' t.ataOut = tokens b vOut + tokens b t.ataOut := by
  dsimp only
  unfold exec
  cases hd : digest t b with
  | error e => exact ⟨rfl, rfl⟩
  | ok a =>
    dsimp only
    split
    · cases hs : swap c (v.lens.get b) a with
      | error e => exact ⟨rfl, rfl⟩
      | ok r =>
        obtain ⟨p, f⟩ := r
        obtain ⟨_, hpaid, _, hroom, hv⟩ := swap_conserves hs
        -- what Phase 1 checked
        unfold digest at hd
        split at hd; · cases hd
        split at hd; · cases hd
        rename_i hne
        split at hd
        · rename_i i o hi ho
          split at hd; · cases hd
          rename_i hfund
          have ha := Except.ok.inj hd
          have ea1 : a.balIn = i := by rw [← ha]
          have ea2 : a.balOut = o := by rw [← ha]
          have ea3 : a.aToB = t.aToB := by rw [← ha]
          have ea4 : a.amount = t.amount.toNat := by rw [← ha]
          have hbal : ∀ {k x}, balance t.user (b k) = some x → x = tokens b k := fun h => by
            unfold balance at h
            split at h
            · cases h; rfl
            · cases h
          have ei := hbal hi
          have eo := hbal ho
          have hi64 : i < 2 ^ 64 := by rw [ei]; exact field_lt _ 0 8
          obtain ⟨hp1, hp2⟩ := hpr
          simp only [Venue.lens, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hp1 hp2
          have hva : (v.lens.get b).vaultA.toNat = tokens b v.vaultA :=
            (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (field_lt _ 0 8))
          have hvb : (v.lens.get b).vaultB.toNat = tokens b v.vaultB :=
            (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (field_lt _ 0 8))
          rw [hva, hvb] at hv
          have w1 : tokens (credit t (v.lens.set b p) a f) t.ataIn = i - f.paid := by
            simp only [tokens, credit, ↓reduceIte, ea1]
            exact tokens_patch _ _ _ (by omega)
          have w2 : tokens (credit t (v.lens.set b p) a f) t.ataOut = o + f.got := by
            simp only [tokens, credit, Ne.symm hne, ↓reduceIte, ea2]
            exact tokens_patch _ _ _ (ea2 ▸ hroom)
          have w3 : tokens (credit t (v.lens.set b p) a f) v.vaultA = p.vaultA.toNat := by
            simp only [tokens, credit, Ne.symm hp1.1.2, Ne.symm hp2.1.2, ↓reduceIte, Venue.lens,
              Venue.write, v.hpA]
            exact tokens_patch _ _ _ p.vaultA.isLt
          have w4 : tokens (credit t (v.lens.set b p) a f) v.vaultB = p.vaultB.toNat := by
            simp only [tokens, credit, Ne.symm hp1.2, Ne.symm hp2.2, ↓reduceIte, Venue.lens,
              Venue.write, v.hpB, v.hAB.symm]
            exact tokens_patch _ _ _ p.vaultB.isLt
          rw [ea3] at hv
          rw [ea4] at hpaid
          rw [w1, w2, ← ei, ← eo]
          cases ht : t.aToB <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
            rw [w3, w4] <;> omega
        · cases hd
    · exact ⟨rfl, rfl⟩

/-! ## 8. Runs, and what goes wrong otherwise -/

local instance : DecidableEq (Except Err Fill)
  | .ok a, .ok b => decidable_of_iff (a = b) ⟨congrArg _, Except.ok.inj⟩
  | .error a, .error b => decidable_of_iff (a = b) ⟨congrArg _, Except.error.inj⟩
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-- Initialized ticks at `1 ∓ 1/64` and `1 ± 1/32` of price one; fee 0.3 %, an eighth of it to the
protocol and 4 % to the fund. Rising through tick 2 adds half the liquidity. -/
def demoCfg : Cfg where
  feeRate := 3000
  protoRate := 125000
  fundRate := 40000
  minP := 4295048016
  maxP := 79226673515401279992447579055
  price i := if i = 0 then Q - Q / 32 else if i = 1 then Q - Q / 64 else if i = 2 then Q + Q / 64
    else Q + Q / 32
  net i := if i = 2 then 500000000000 else 0
  extra := 2

/-- Price one, a liquidity of 10^12, 10^12 of each token. -/
def demoPool : Pool where
  sqrtP := BitVec.ofNat _ Q
  liq := 1000000000000
  growthA := 0
  growthB := 0
  protoA := 0
  protoB := 0
  fundA := 0
  fundB := 0
  tick := 1
  vaultA := 1000000000000
  vaultB := 1000000000000

/-- Sell `amount` of token B. -/
def buy (amount : Nat) (minOut : Nat := 0) (limit : Nat := Q + Q / 32) : Args :=
  { aToB := false, amount, limit, minOut, balIn := amount, balOut := 0 }

/-- Sell `amount` of token A. -/
def sell (amount : Nat) (minOut : Nat := 0) (limit : Nat := Q - Q / 32) : Args :=
  { aToB := true, amount, limit, minOut, balIn := amount, balOut := 0 }

/-- A fill, a probe whose minimum the price has passed, a sale, a probe whose limit lies behind
the price, a partial fill at a limit, a swap that crosses tick 2, and a fill beyond it. -/
def demoRun : List Args :=
  [buy 1000000000, buy 1000000000 1000000000, sell 500000000, sell 500000000 0 (Q + Q / 64),
   buy 9000000000 0 (Q + Q / 256), buy 20000000000, sell 100000000]

/-- The kernel takes the first five and stops at the sixth, the one that crosses. -/
theorem demo_split :
    (regRun (kernel demoCfg) demoPool demoRun).2.map (·.2) =
      [.ok ⟨false, 1000000000, 996006981⟩, .error .belowMinimum,
       .ok ⟨true, 500000000, 499245382⟩, .error .limitBehindPrice,
       .ok ⟨false, 3418751638, 3393543602⟩] ∧
    (runSwaps demoCfg demoPool demoRun).2.drop 5 =
      [.ok ⟨false, 20000000000, 19421018512⟩, .ok ⟨true, 100000000, 103945860⟩] ∧
    (runSwaps demoCfg demoPool demoRun).1.tick = 2 := by
  decide +kernel

/-- The kernel with no tick to stop at. -/
def unguarded (c : Cfg) (tick : Nat) : Cfg :=
  { c with price := fun i => if i ≤ tick then 0 else 2 ^ 128 }

/-- What a kernel answer or a swap pays out. -/
def gotOf : GuardResult Pool (Except Err Fill) → Option Nat
  | .fast _ (.ok f) => some f.got
  | _ => none

/-- **The tick guard is needed.** Selling 20 * 10^9 of B crosses tick 2. The kernel hands over;
without the comparison with the tick it goes on at the old liquidity and pays out too little. -/
theorem tick_guard_needed :
    kernel demoCfg demoPool (buy 20000000000) = .fallback_full_vm ∧
    gotOf (kernel (unguarded demoCfg 1) demoPool (buy 20000000000)) = some 19550169617 ∧
    gotOf (answer (swap demoCfg demoPool (buy 20000000000))) = some 19556052233 := by
  decide +kernel

/-- **Swaps do not add up.** Two sales of 1001 and one of 2002 end at different prices, pay
different amounts and leave different fee growth: every swap rounds for itself, so the loop has to
take them one by one. (Amounts in a constant-price bin do add up.) -/
theorem rounding_drift :
    let two := seqSwaps demoCfg demoPool [sell 1001, sell 1001]
    let one := seqSwaps demoCfg demoPool [sell 2002]
    two.1.sqrtP ≠ one.1.sqrtP ∧ gotB two.2 ≠ gotB one.2 ∧ two.1.growthA ≠ one.1.growthA := by
  decide +kernel

/-- **The price of a sale is rounded up, not down.** Rounded down it is another price, and with a
liquidity above `2 ^ 64` the output, too, is larger: the pool would pay for the rounding. -/
theorem floor_price_drifts :
    let L := 2 ^ 80
    let floored := L * Q * Q / (L * Q + 1000000007 * Q)
    floored < nextA L Q 1000000007 ∧
      deltaB false L (nextA L Q 1000000007) Q < deltaB false L floored Q := by
  decide +kernel

/-- Accounts of a pool, and two users' token accounts. -/
def demoVenue : Venue where
  pool := ⟨#[1]⟩
  vaultA := ⟨#[2]⟩
  vaultB := ⟨#[3]⟩
  hAB := by decide
  hpA := by decide
  hpB := by decide

def demoBank : BankState := fun k =>
  let acct (l : List UInt8) : AccountState := ⟨0, ⟨l.toArray⟩, ByteArray.empty, false⟩
  if k = ⟨#[1]⟩ then acct (poolBytes demoPool ++ [7])
  else if k = ⟨#[2]⟩ then acct (le 8 1000000000000)
  else if k = ⟨#[3]⟩ then acct (le 8 1000000000000)
  else if k = ⟨#[10]⟩ then acct (le 8 5000000000 ++ [100])
  else if k = ⟨#[11]⟩ then acct (le 8 0 ++ [100])
  else if k = ⟨#[20]⟩ then acct (le 8 30000000000 ++ [200])
  else if k = ⟨#[21]⟩ then acct (le 8 5 ++ [200])
  else acct []

/-- The first user sells A, the second sells B across a tick, a third has not signed. -/
def demoTxs : List SwapTx :=
  [{ user := ⟨#[100]⟩, signed := true, ataIn := ⟨#[10]⟩, ataOut := ⟨#[11]⟩, aToB := true,
     amount := 1000000000, limit := BitVec.ofNat _ (Q - Q / 32), minOut := 1 },
   { user := ⟨#[200]⟩, signed := true, ataIn := ⟨#[20]⟩, ataOut := ⟨#[21]⟩, aToB := false,
     amount := 20000000000, limit := BitVec.ofNat _ (Q + Q / 32), minOut := 1 },
   { user := ⟨#[210]⟩, signed := false, ataIn := ⟨#[30]⟩, ataOut := ⟨#[31]⟩, aToB := false,
     amount := 1, limit := BitVec.ofNat _ (Q + Q / 32), minOut := 1 }]

/-- **The hypotheses of `clmm_split_batch_sound` are met** by a batch that fills, crosses a tick and
fails a check, and its outcomes and final balances are what they should be. -/
theorem demo_batch :
    (∀ t ∈ demoTxs, t.Private demoVenue) ∧ UsersDisjoint demoTxs ∧
    (seqExec (clmmSem demoVenue demoCfg) demoBank demoTxs).2 =
      [.ok ⟨true, 1000000000, 996006981⟩, .ok ⟨false, 20000000000, 19592276285⟩,
       .error .unsigned] ∧
    tokens (seqExec (clmmSem demoVenue demoCfg) demoBank demoTxs).1 ⟨#[11]⟩ = 996006981 ∧
    tokens (seqExec (clmmSem demoVenue demoCfg) demoBank demoTxs).1 ⟨#[21]⟩ = 19592276290 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold SwapTx.Private; decide +kernel
  · unfold UsersDisjoint; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

#trjitt_verify_axioms ceilDiv_eq_iff
#trjitt_verify_axioms boundaryA
#trjitt_verify_axioms boundaryB
#trjitt_verify_axioms kernel_sound
#trjitt_verify_axioms kernel_fast
#trjitt_verify_axioms kernel_abort
#trjitt_verify_axioms kernel_fallback
#trjitt_verify_axioms kernel_fast_interval
#trjitt_verify_axioms kernel_narrow
#trjitt_verify_axioms share_tenThousandths
#trjitt_verify_axioms share_add_le
#trjitt_verify_axioms runSwaps_eq
#trjitt_verify_axioms split_index
#trjitt_verify_axioms swap_conserves
#trjitt_verify_axioms runSwaps_conserves
#trjitt_verify_axioms poolOf_poolBytes
#trjitt_verify_axioms poolBytes_poolOf
#trjitt_verify_axioms clmm_spec
#trjitt_verify_axioms clmm_split_batch_sound
#trjitt_verify_axioms clmm_register_stretch
#trjitt_verify_axioms step_conserves
#trjitt_verify_axioms demo_split
#trjitt_verify_axioms tick_guard_needed
#trjitt_verify_axioms rounding_drift
#trjitt_verify_axioms floor_price_drifts
#trjitt_verify_axioms demo_batch

end Trjitt.PoolFissionClmm
