import Trjitt.Decompile.AlgebraicFastLane
import Trjitt.Decompile.JupiterSlices
import Trjitt.Decompile.Memory

/-!
# The fast lane for Jupiter v6 shared routes

`shared_accounts_route` moves tokens through two token accounts owned by a program
authority: the user's input is deposited in the program source account, the swap legs
draw from it and pay into the program destination account, and the output, less the
platform fee, is paid out of that account. Every such transaction write-locks both
accounts and the platform fee account.

This file states what the pinned image establishes about those three accounts and
connects it to `FastLane.fast_lane_sound`.

* Arithmetic read from the bytes: the platform fee (pc 399..409), the route-plan split
  (pc 29838..29894) and the measured swap deltas (pc 7191..7201 and 7246..7248, lifted in
  `Jupiter.Swap`; fee subtraction pc 550..552 and 731..734, lifted in `Jupiter.Fee`).
* `route`, a ledger of the two shared balances through one transaction, built from those
  facts. The handler compares no shared balance with its starting value. The destination
  account returns to its starting balance as an identity (`route_dst_zero_net`). The
  source account ends at or above it, and returns to it exactly when every leg consumes
  its whole request (`route_src_delta`, `route_src_zero_net_iff`).
* `jupiter_shared_route_fast_lane`: the bank-level statement for a batch.

The ledger is a transcription of the handler at the cited slots, not a lift of the whole
handler: the division by 10000, the route-plan executor and the token program calls are
taken as described in the comments.
-/

namespace Trjitt.Decompile.Jupiter.Route
open Sbpf Trjitt.Decompile.FastLane

/-! ## Platform fee and route-plan split -/

/-- The platform fee: the floor of `amount * bps / 10000`. The dividend is the exact
128-bit product (`Mul.wide`); `bps` is the instruction's fee rate masked to 16 bits. -/
def platformFee (amount bps : Nat) : Nat := amount * bps / 10000

theorem platformFee_le {amount bps : Nat} (h : bps ≤ 10000) : platformFee amount bps ≤ amount := by
  unfold platformFee
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ h)

/-- What the user receives and what the fee account receives add up to the output. -/
theorem platformFee_conserves {amount bps : Nat} (h : bps ≤ 10000) :
    platformFee amount bps + (amount - platformFee amount bps) = amount := by
  have := platformFee_le (amount := amount) h
  omega

theorem platformFee_mono_amount {a b : Nat} (bps : Nat) (h : a ≤ b) :
    platformFee a bps ≤ platformFee b bps :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem platformFee_mono_bps (amount : Nat) {p q : Nat} (h : p ≤ q) :
    platformFee amount p ≤ platformFee amount q :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

/-- The fee is not additive in the amount: the fees of two outputs sum to the fee of the
combined output or one unit less. The fee account's balance is a sum of per-transaction
deltas, not a function of the total volume. -/
theorem platformFee_split (a b bps : Nat) :
    platformFee a bps + platformFee b bps ≤ platformFee (a + b) bps ∧
    platformFee (a + b) bps ≤ platformFee a bps + platformFee b bps + 1 := by
  unfold platformFee
  rw [Nat.add_mul]
  generalize a * bps = x
  generalize b * bps = y
  omega

/-- The route-plan split of one ledger slot, as the executor computes it: a leg that
keeps the cumulative rate below 10000 takes the floor of its share, the leg that brings
it to 10000 takes whatever is left, and a plan that overshoots is rejected. `used` is
what earlier legs took and `sum` their cumulative rate. -/
def splitLegs (amount : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | _, _, [] => some []
  | used, sum, pct :: rest =>
    if sum + pct * 100 < 10000 then
      (splitLegs amount (used + amount * (pct * 100) / 10000) (sum + pct * 100) rest).map
        (amount * (pct * 100) / 10000 :: ·)
    else if sum + pct * 100 = 10000 then
      if rest = [] then some [amount - used] else none
    else none

/-- **Split conservation.** A plan whose percentages reach exactly 100 distributes the
whole slot: the legs sum to the amount. -/
theorem splitLegs_sum (amount : Nat) : ∀ (pcts : List Nat) (used sum : Nat) (legs : List Nat),
    used * 10000 ≤ amount * sum → sum < 10000 → sum + 100 * pcts.sum = 10000 →
    splitLegs amount used sum pcts = some legs → used + legs.sum = amount := by
  intro pcts
  induction pcts with
  | nil =>
    intro used sum legs _ hlt hsum _
    simp only [List.sum_nil, Nat.mul_zero, Nat.add_zero] at hsum
    omega
  | cons pct rest ih =>
    intro used sum legs hinv _ hsum h
    simp only [splitLegs] at h
    generalize hm : amount * (pct * 100) = m at h
    simp only [List.sum_cons] at hsum
    split at h
    · rename_i hlt
      cases hr : splitLegs amount (used + m / 10000) (sum + pct * 100) rest with
      | none => rw [hr] at h; cases h
      | some ls =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have e2 : amount * (sum + pct * 100) = amount * sum + m := by rw [Nat.mul_add, hm]
        have hstep : (used + m / 10000) * 10000 ≤ amount * (sum + pct * 100) :=
          calc (used + m / 10000) * 10000 = used * 10000 + m / 10000 * 10000 := Nat.add_mul ..
            _ ≤ amount * sum + m := Nat.add_le_add hinv (Nat.div_mul_le_self m 10000)
            _ = amount * (sum + pct * 100) := e2.symm
        have := ih (used + m / 10000) (sum + pct * 100) ls hstep hlt (by omega) hr
        simp only [List.sum_cons]
        omega
    · split at h
      · rename_i heq
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hle : used ≤ amount := by
            have h1 : amount * sum ≤ amount * 10000 := Nat.mul_le_mul_left _ (by omega)
            generalize amount * sum = t at hinv h1
            omega
          simp only [List.sum_cons, List.sum_nil]
          omega
        · cases h
      · cases h

/-! ## The shared balances through one transaction -/

/-- One swap leg as the wrapper measures it: `req` requested from the source account,
`used` taken, `out` received by the destination account. -/
structure Leg where
  req : Nat
  used : Nat
  out : Nat

/-- The wrapper's three guards and two subtractions give a leg its numbers: the venue
took at most the request, and both balances moved by exactly the measured deltas. -/
theorem leg_of_measured {preSrc postSrc preDst postDst inAmt : UInt64}
    (h : Swap.Measured preSrc postSrc preDst postDst inAmt) :
    ∃ l : Leg, l.req = inAmt.toNat ∧ l.used ≤ l.req ∧
      l.used = (preSrc - postSrc).toNat ∧ l.out = (postDst - preDst).toNat ∧
      preSrc.toNat = postSrc.toNat + l.used ∧ postDst.toNat = preDst.toNat + l.out :=
  ⟨⟨inAmt.toNat, (preSrc - postSrc).toNat, (postDst - preDst).toNat⟩, rfl,
    (Swap.measured h).1, rfl, rfl, (Swap.measured h).2.1, (Swap.measured h).2.2⟩

/-- Balances of the program source and program destination token accounts. -/
structure Vaults where
  src : Nat
  dst : Nat
  deriving DecidableEq

/-- The legs in order: each draws `used` from the source and credits `out` to the
destination. A leg that takes more than its request, a debit below zero or a credit past
`u64` fails the transaction. -/
def runLegs : Vaults → List Leg → Option Vaults
  | v, [] => some v
  | v, l :: rest =>
    if l.used ≤ l.req ∧ l.used ≤ v.src ∧ v.dst + l.out < 2 ^ 64 then
      runLegs ⟨v.src - l.used, v.dst + l.out⟩ rest
    else none

/-- The shared balances through a shared route with the fee taken on the output: deposit
`inAmt`, run the legs, require the fee to be covered, pay the fee, pay the user. -/
def route (v : Vaults) (inAmt : Nat) (legs : List Leg) (fee : Nat) : Option Vaults :=
  if v.src + inAmt < 2 ^ 64 then
    match runLegs ⟨v.src + inAmt, v.dst⟩ legs with
    | none => none
    | some w =>
      if fee ≤ (legs.map (·.out)).sum then
        some ⟨w.src, w.dst - fee - ((legs.map (·.out)).sum - fee)⟩
      else none
  else none

theorem runLegs_balances : ∀ (legs : List Leg) (v w : Vaults), runLegs v legs = some w →
    w.src + (legs.map (·.used)).sum = v.src ∧ w.dst = v.dst + (legs.map (·.out)).sum ∧
    (legs.map (·.used)).sum ≤ (legs.map (·.req)).sum := by
  intro legs
  induction legs with
  | nil => intro v w h; simp only [runLegs, Option.some.injEq] at h; subst h; simp
  | cons l rest ih =>
    intro v w h
    simp only [runLegs] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := ih _ _ h
      simp only [List.map_cons, List.sum_cons] at h1 h2 h3 ⊢
      omega
    · cases h

/-- **Destination account, zero net.** A successful shared route leaves the program
destination account at its starting balance: what it pays out is what the legs were
measured to pay in. -/
theorem route_dst_zero_net {v w : Vaults} {inAmt fee : Nat} {legs : List Leg}
    (h : route v inAmt legs fee = some w) : w.dst = v.dst := by
  unfold route at h
  split at h
  · split at h
    · cases h
    · rename_i u hu
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        have := (runLegs_balances _ _ _ hu).2.1
        simp only at this ⊢
        omega
      · cases h
  · cases h

/-- **Source account, non-negative delta.** A successful shared route leaves the program
source account at its starting balance plus whatever the legs did not consume. -/
theorem route_src_delta {v w : Vaults} {inAmt fee : Nat} {legs : List Leg}
    (h : route v inAmt legs fee = some w) :
    w.src + (legs.map (·.used)).sum = v.src + inAmt := by
  unfold route at h
  split at h
  · split at h
    · cases h
    · rename_i u hu
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact (runLegs_balances _ _ _ hu).1
      · cases h
  · cases h

/-- When the requests add up to the deposit, as the split guarantees, the source account
never ends below its start, and ends at its start exactly when every leg is exact-in. -/
theorem route_src_zero_net_iff {v w : Vaults} {inAmt fee : Nat} {legs : List Leg}
    (h : route v inAmt legs fee = some w) (hreq : (legs.map (·.req)).sum = inAmt) :
    v.src ≤ w.src ∧ (w.src = v.src ↔ (legs.map (·.used)).sum = inAmt) := by
  have hd := route_src_delta h
  have hle : (legs.map (·.used)).sum ≤ inAmt := by
    unfold route at h
    split at h
    · split at h
      · cases h
      · rename_i u hu
        exact hreq ▸ (runLegs_balances _ _ _ hu).2.2
    · cases h
  omega

theorem runLegs_shift : ∀ (legs : List Leg) (v w : Vaults) (s d : Nat),
    runLegs v legs = some w → v.dst + d + (legs.map (·.out)).sum < 2 ^ 64 →
    runLegs ⟨v.src + s, v.dst + d⟩ legs = some ⟨w.src + s, w.dst + d⟩ := by
  intro legs
  induction legs with
  | nil => intro v w s d h _; simp only [runLegs, Option.some.injEq] at h ⊢; subst h; rfl
  | cons l rest ih =>
    intro v w s d h hfit
    simp only [runLegs] at h ⊢
    split at h
    · rename_i hc
      simp only [List.map_cons, List.sum_cons] at hfit
      rw [ite_eq_left ⟨hc.1, by omega, by omega⟩]
      have := ih _ _ s d h (by simp only; omega)
      simp only at this
      rw [show v.src + s - l.used = v.src - l.used + s by omega,
        show v.dst + d + l.out = v.dst + l.out + d by omega]
      exact this
    · cases h

/-- **The starting balances cancel.** A route that succeeds from one pair of balances
succeeds from any larger pair that stays in `u64`, with the same legs and fee, and moves
both balances by the same amounts. Only the two overflow checks see the balances. -/
theorem route_shift {v w : Vaults} {inAmt fee : Nat} {legs : List Leg} (s d : Nat)
    (h : route v inAmt legs fee = some w) (hs : v.src + s + inAmt < 2 ^ 64)
    (hd : v.dst + d + (legs.map (·.out)).sum < 2 ^ 64) :
    route ⟨v.src + s, v.dst + d⟩ inAmt legs fee = some ⟨w.src + s, w.dst + d⟩ := by
  unfold route at h ⊢
  split at h
  · split at h
    · cases h
    · rename_i u hu
      split at h
      · rename_i hfee
        simp only [Option.some.injEq] at h
        subst h
        have hsh := runLegs_shift legs _ _ s d hu (by simpa using hd)
        simp only at hsh
        rw [ite_eq_left (by omega), show v.src + s + inAmt = v.src + inAmt + s by omega, hsh]
        simp only [hfee, ↓reduceIte, Option.some.injEq, Vaults.mk.injEq, true_and]
        have := (runLegs_balances _ _ _ hu).2.1
        simp only at this
        omega
      · cases h
  · cases h

/-! ## The token amount as an accumulator field -/

theorem write64_write64 (d : ByteArray) (v w : UInt64) (h : 72 ≤ d.size) :
    write64 (write64 d 64 v) 64 w = write64 d 64 w := by
  refine byteArray_ext_get! (by simp) fun j _ => ?_
  by_cases hj : within64 64 j
  · have h0 : 64 < d.size := by omega
    have h1 : 65 < d.size := by omega
    have h2 : 66 < d.size := by omega
    have h3 : 67 < d.size := by omega
    have h4 : 68 < d.size := by omega
    have h5 : 69 < d.size := by omega
    have h6 : 70 < d.size := by omega
    have h7 : 71 < d.size := by omega
    unfold within64 at hj
    have : j = 64 ∨ j = 65 ∨ j = 66 ∨ j = 67 ∨ j = 68 ∨ j = 69 ∨ j = 70 ∨ j = 71 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [write64, writeBytesLE, Ir.byteArray_get!_set!_ne_pb, Ir.byteArray_get!_set!_self_pb,
        ByteArray.size_set!, h0, h1, h2, h3, h4, h5, h6, h7]
  · rw [write64_outside _ _ hj, write64_outside _ _ hj, write64_outside _ _ hj]

/-- Eight bytes as the little-endian word `readU64LE` assembles. -/
def word (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
  ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64
    <<< 32)

theorem umod_two_pow_32 (x : BitVec 64) : x % 4294967296#64 = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, BitVec.toNat_setWidth]
  omega

/-- Compare the eight bits of a byte one at a time. -/
local macro "word_bits" : tactic => `(tactic|
  (apply UInt8.eq_of_toBitVec_eq
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
   rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
     simp [word, umod_two_pow_32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
       BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]))

set_option maxHeartbeats 1000000 in
theorem word_byte0 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (word b0 b1 b2 b3 b4 b5 b6 b7 &&& 0xFF).toUInt8 = b0 := by word_bits
set_option maxHeartbeats 1000000 in
theorem word_byte1 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((word b0 b1 b2 b3 b4 b5 b6 b7 >>> 8) &&& 0xFF).toUInt8 = b1 := by word_bits
set_option maxHeartbeats 1000000 in
theorem word_byte2 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((word b0 b1 b2 b3 b4 b5 b6 b7 >>> 16) &&& 0xFF).toUInt8 = b2 := by word_bits
set_option maxHeartbeats 1000000 in
theorem word_byte3 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((word b0 b1 b2 b3 b4 b5 b6 b7 >>> 24) &&& 0xFF).toUInt8 = b3 := by word_bits
set_option maxHeartbeats 1000000 in
theorem word_byte4 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((word b0 b1 b2 b3 b4 b5 b6 b7 >>> 32) &&& 0xFF).toUInt8 = b4 := by word_bits
set_option maxHeartbeats 1000000 in
theorem word_byte5 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((word b0 b1 b2 b3 b4 b5 b6 b7 >>> 40) &&& 0xFF).toUInt8 = b5 := by word_bits
set_option maxHeartbeats 1000000 in
theorem word_byte6 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((word b0 b1 b2 b3 b4 b5 b6 b7 >>> 48) &&& 0xFF).toUInt8 = b6 := by word_bits
set_option maxHeartbeats 1000000 in
theorem word_byte7 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((word b0 b1 b2 b3 b4 b5 b6 b7 >>> 56) &&& 0xFF).toUInt8 = b7 := by word_bits

/-- Eight consecutive byte stores, read back. -/
theorem get!_set8 (d : ByteArray) (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) (h : i + 8 ≤ d.size) :
    let r := (((((((d.set! i x0).set! (i + 1) x1).set! (i + 2) x2).set! (i + 3) x3).set! (i + 4) x4).set!
      (i + 5) x5).set! (i + 6) x6).set! (i + 7) x7
    r.get! i = x0 ∧ r.get! (i + 1) = x1 ∧ r.get! (i + 2) = x2 ∧ r.get! (i + 3) = x3 ∧
    r.get! (i + 4) = x4 ∧ r.get! (i + 5) = x5 ∧ r.get! (i + 6) = x6 ∧ r.get! (i + 7) = x7 := by
  have h0 : i < d.size := by omega
  have h1 : i + 1 < d.size := by omega
  have h2 : i + 2 < d.size := by omega
  have h3 : i + 3 < d.size := by omega
  have h4 : i + 4 < d.size := by omega
  have h5 : i + 5 < d.size := by omega
  have h6 : i + 6 < d.size := by omega
  have h7 : i + 7 < d.size := by omega
  simp [Ir.byteArray_get!_set!_ne_pb, Ir.byteArray_get!_set!_self_pb, ByteArray.size_set!,
    h0, h1, h2, h3, h4, h5, h6, h7]

/-- Storing the word a buffer holds changes no byte. -/
theorem write64_read64 (d : ByteArray) (h : 72 ≤ d.size) :
    write64 d 64 (readU64LE d 64) = d := by
  refine byteArray_ext_get! (by simp) fun j _ => ?_
  by_cases hj : within64 64 j
  · obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := get!_set8 d 64
      (readU64LE d 64 &&& 0xFF).toUInt8 ((readU64LE d 64 >>> 8) &&& 0xFF).toUInt8
      ((readU64LE d 64 >>> 16) &&& 0xFF).toUInt8 ((readU64LE d 64 >>> 24) &&& 0xFF).toUInt8
      ((readU64LE d 64 >>> 32) &&& 0xFF).toUInt8 ((readU64LE d 64 >>> 40) &&& 0xFF).toUInt8
      ((readU64LE d 64 >>> 48) &&& 0xFF).toUInt8 ((readU64LE d 64 >>> 56) &&& 0xFF).toUInt8
      (by omega)
    unfold within64 at hj
    have : j = 64 ∨ j = 65 ∨ j = 66 ∨ j = 67 ∨ j = 68 ∨ j = 69 ∨ j = 70 ∨ j = 71 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g0.trans (word_byte0 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
    · exact g1.trans (word_byte1 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
    · exact g2.trans (word_byte2 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
    · exact g3.trans (word_byte3 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
    · exact g4.trans (word_byte4 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
    · exact g5.trans (word_byte5 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
    · exact g6.trans (word_byte6 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
    · exact g7.trans (word_byte7 (d.get! 64) (d.get! 65) (d.get! 66) (d.get! 67) (d.get! 68)
        (d.get! 69) (d.get! 70) (d.get! 71))
  · exact write64_outside _ _ hj

/-- The amount of an SPL token account, the `u64` at data offset 64. An account is valid
for the lens when its data is long enough to hold the field. -/
def tokenAmount : U64Field where
  valid a := 72 ≤ a.data.size
  get a := readU64LE a.data 64
  set a v := { a with data := write64 a.data 64 v }
  valid_set a v h := by simpa using h
  get_set a v h := read64_write64 _ _ _ (by omega)
  set_get a h := by
    show { a with data := write64 a.data 64 (readU64LE a.data 64) } = a
    rw [write64_read64 _ h]
  set_set a v w h := by
    show { a with data := write64 (write64 a.data 64 v) 64 w } = { a with data := write64 a.data 64 w }
    rw [write64_write64 _ _ _ h]

/-! ## A batch of shared routes -/

/-- The two shared token accounts. -/
def vaults (srcVault dstVault : Pubkey) (k : Pubkey) : Bool :=
  decide (k = srcVault) || decide (k = dstVault)

/-- The fast lane for shared routes: every lane transaction sees the two shared token
accounts and the fee account as they were at the start of the batch; the fee account
ends at its starting amount plus every fee. -/
def sharedRouteFastLane (env : Env) (srcVault dstVault feeAcct : Pubkey) (bank0 : BankState)
    (sched : List (Nat × Tx)) : BankState × List TxOutcome :=
  fastLaneExec (svm env) (fieldAcc feeAcct tokenAmount) u64Delta (vaults srcVault dstVault)
    bank0 (tokenAmount.get (bank0 feeAcct)) sched

/-- **Shared routes in lanes.** Transactions in different lanes may all write-lock the
program source account, the program destination account and the platform fee account.
If they conflict nowhere else, every lane execution returns the two program accounts to
their starting bytes and obeys the delta law on the fee amount, and every prefix sum of
the fees keeps the fee amount a `u64`, the lanes give the bank and the outcomes of
sequential execution. -/
theorem jupiter_shared_route_fast_lane (env : Env) (srcVault dstVault feeAcct : Pubkey)
    (bank0 : BankState) (sched : List (Nat × Tx))
    (hvalid : tokenAmount.valid (bank0 feeAcct))
    (hdisj : ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 →
      ∀ k, jt.2.isWritable k = true → jt'.2.reads k = true →
        k = srcVault ∨ k = dstVault ∨ k = feeAcct)
    (hzero : LaneHolds (svm env) (fieldAcc feeAcct tokenAmount) (vaults srcVault dstVault) bank0
      (tokenAmount.get (bank0 feeAcct))
      (fun c tx => ∀ v, vaults srcVault dstVault v = true → v ≠ feeAcct →
        (execTx env c tx).1 v = c v) (fun _ => bank0) sched)
    (hfee : LaneHolds (svm env) (fieldAcc feeAcct tokenAmount) (vaults srcVault dstVault) bank0
      (tokenAmount.get (bank0 feeAcct))
      (CollectorLaw env feeAcct tokenAmount (tokenAmount.get (bank0 feeAcct)))
      (fun _ => bank0) sched)
    (hprefix : PrefixOk u64Delta (tokenAmount.get (bank0 feeAcct))
      ((laneRun (svm env) (fieldAcc feeAcct tokenAmount) u64Delta (vaults srcVault dstVault)
        bank0 (tokenAmount.get (bank0 feeAcct)) (fun _ => bank0) sched).2.map (·.2))) :
    seqBatchExec env bank0 (sched.map (·.2)) =
      sharedRouteFastLane env srcVault dstVault feeAcct bank0 sched := by
  refine fast_lane_sound (svm env) (fieldAcc feeAcct tokenAmount) u64Delta
    (vaults srcVault dstVault) bank0 _ sched hvalid ?_ ?_ hfee hprefix
  · intro jt hj jt' hj' hne k hw hr
    rcases hdisj jt hj jt' hj' hne k hw hr with h | h | h <;> simp [shared, vaults, fieldAcc, h]
  · exact LaneHolds.mono _ _ _ _ _
      (fun c t h z hz hk => h z hz (by simpa [fieldAcc] using hk)) _ _ hzero

/-! ## A fee account of the native mint

When the fee is paid in wrapped SOL the token program moves the fee account's lamports
together with its amount, so the accumulator is the pair. The deployed token program adds
to the amount without an overflow check, and the runtime's balance check guards the
lamports. -/

/-- Two delta algebras side by side. -/
def prodDelta {A₁ Δ₁ A₂ Δ₂ : Type} (x : DeltaAlg A₁ Δ₁) (y : DeltaAlg A₂ Δ₂) :
    DeltaAlg (A₁ × A₂) (Δ₁ × Δ₂) where
  ok a d := x.ok a.1 d.1 ∧ y.ok a.2 d.2
  act a d := (x.act a.1 d.1, y.act a.2 d.2)
  diff p q := (x.diff p.1 q.1, y.diff p.2 q.2)

/-- The token amount and the lamports of the account `F` as one accumulator. -/
def nativeCollector (F : Pubkey) : Acc (UInt64 × UInt64) where
  keys k := decide (k = F)
  wf b := 72 ≤ (b F).data.size
  get b := (readU64LE (b F).data 64, (b F).lamports)
  set b v := b.put F { b F with data := write64 (b F).data 64 v.1, lamports := v.2 }
  wf_congr b b' h hv := by rw [← h F (by simp)]; exact hv
  wf_set b a h := by rw [BankState.put_self]; simpa using h
  set_congr b b' a k h := by
    simp only [BankState.put]
    split
    · rename_i e; subst e; rw [h]
    · exact h
  set_frame b a k h := BankState.put_other b _ (by simpa using h)
  set_get b h := by
    funext k
    simp only [BankState.put]
    split
    · rename_i e; subst e; rw [write64_read64 _ h]
    · rfl
  get_set b a h := by
    rw [BankState.put_self]
    exact Prod.ext (read64_write64 _ _ _ (by omega)) rfl
  set_set b a a' h := by
    funext k
    simp only [BankState.put]
    split
    · simp only [↓reduceIte]; rw [write64_write64 _ _ _ h]
    · rfl

/-- **Shared routes in lanes, fee in the native mint.** As `jupiter_shared_route_fast_lane`,
with the fee account's amount moving modulo `2^64` and its lamports by guarded deltas. -/
theorem jupiter_shared_route_native_fee_fast_lane (env : Env)
    (srcVault dstVault feeAcct : Pubkey) (bank0 : BankState) (base : UInt64 × UInt64)
    (sched : List (Nat × Tx))
    (hvalid : 72 ≤ (bank0 feeAcct).data.size)
    (hdisj : ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 →
      ∀ k, jt.2.isWritable k = true → jt'.2.reads k = true →
        k = srcVault ∨ k = dstVault ∨ k = feeAcct)
    (hzero : LaneHolds (svm env) (nativeCollector feeAcct) (vaults srcVault dstVault) bank0 base
      (fun c tx => ∀ v, vaults srcVault dstVault v = true → v ≠ feeAcct →
        (execTx env c tx).1 v = c v) (fun _ => bank0) sched)
    (hfee : LaneHolds (svm env) (nativeCollector feeAcct) (vaults srcVault dstVault) bank0 base
      (LawAt (svm env) (nativeCollector feeAcct) (prodDelta u64Wrap u64Delta) base)
      (fun _ => bank0) sched)
    (hprefix : PrefixOk (prodDelta u64Wrap u64Delta) ((nativeCollector feeAcct).get bank0)
      ((laneRun (svm env) (nativeCollector feeAcct) (prodDelta u64Wrap u64Delta)
        (vaults srcVault dstVault) bank0 base (fun _ => bank0) sched).2.map (·.2))) :
    seqBatchExec env bank0 (sched.map (·.2)) =
      fastLaneExec (svm env) (nativeCollector feeAcct) (prodDelta u64Wrap u64Delta)
        (vaults srcVault dstVault) bank0 base sched := by
  refine fast_lane_sound (svm env) (nativeCollector feeAcct) (prodDelta u64Wrap u64Delta)
    (vaults srcVault dstVault) bank0 base sched hvalid ?_ ?_ hfee hprefix
  · intro jt hj jt' hj' hne k hw hr
    rcases hdisj jt hj jt' hj' hne k hw hr with h | h | h <;>
      simp [shared, vaults, nativeCollector, h]
  · exact LaneHolds.mono _ _ _ _ _
      (fun c t h z hz hk => h z hz (by simpa [nativeCollector] using hk)) _ _ hzero

#trjitt_verify_axioms platformFee_split
#trjitt_verify_axioms splitLegs_sum
#trjitt_verify_axioms leg_of_measured
#trjitt_verify_axioms route_dst_zero_net
#trjitt_verify_axioms route_src_zero_net_iff
#trjitt_verify_axioms route_shift
#trjitt_verify_axioms write64_read64
#trjitt_verify_axioms jupiter_shared_route_fast_lane
#trjitt_verify_axioms jupiter_shared_route_native_fee_fast_lane

end Trjitt.Decompile.Jupiter.Route
