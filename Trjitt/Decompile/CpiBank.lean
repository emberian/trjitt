-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeSound
import Trjitt.Decompile.ShiftTapeSound
import Trjitt.Decompile.PoolFission

/-!
# Transactions with inner calls, on a bank

The theorems about recordings (`certifyFissionTape_sound`, `certified_shift`) speak of one flat memory. The theorems about batches
(`split_fission_batch_sound`, `fast_lane_sound`) speak of a bank, a map from addresses to accounts, and of any semantics that
reads and writes what a transaction names (`Sem`). This file has the step between them.

* `CpiTx.mem`: the accounts of a transaction, its message and its addresses, as the flat memory.
* `CpiEnv.step`: one transaction on the bank. The fee is taken; the instructions run on the reference machine of `FissionTx.lean`,
  each program on `Sbpf.runFuel`, with all calls that programs make to each other; what they leave is written to the accounts
  that the message locks for writing. An error undoes everything but the fee.
* `CpiEnv.sem`: that this is a `Sem`.
* `Runs`: a runtime does what the reference machine does wherever that has an answer. The theorems hold for every such runtime.
* `step_of_tape`: what a certified tape says of a state is what this step does with it.

As for a single recording, what the runtime checks around programs (rent, who may write to an account) is not in the reference
machine. An account that ends without lamports is `gone`, whatever its bytes were.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls Trjitt.Decompile.FastLane
set_option linter.deprecated false

/-! ## The transaction -/

structure CpiTx where
  /-- The accounts as the message and the bank have them, and the instructions. -/
  shape : Shape
  keys : Array Pubkey
  /-- The clock, the limit of compute units, and the data of the instructions, at the addresses where a tape finds them. -/
  msg : Mem
  fee : UInt64
  limit : Nat
  /-- The system calls. -/
  base : Handlers

/-- What a batch runs with. `fuel`: steps for each program. -/
structure CpiEnv where
  progs : Array Prog
  fuel : Nat

inductive CpiOutcome where
  /-- The fee payer, the first account, cannot pay. -/
  | rejected
  /-- An instruction returned this error. The fee is taken, nothing else happened. -/
  | failed (code : UInt64) (units : Int)
  | ok (units : Int)
  /-- The reference machine does not say. -/
  | unmodelled
  deriving DecidableEq

namespace CpiTx
variable (t : CpiTx)

def n : Nat := t.shape.accts.size
def key (u : Nat) : Pubkey := t.keys.getD u .empty
def locksAt (k : Pubkey) (u : Nat) : Bool := (t.shape.acct u).writable && decide (t.key u = k)
def names (k : Pubkey) : Bool := (List.range t.n).any fun u => decide (t.key u = k)
def locks (k : Pubkey) : Bool := (List.range t.n).any (t.locksAt k)

/-- The message is one: the first account can pay, the addresses are different and are those that the shape has. -/
def formed : Bool :=
  decide (0 < t.n ∧ t.n ≤ 125) && (t.shape.acct 0).writable &&
    (List.range t.n).all fun u => decide ((t.key u).size = 32) && decide ((t.shape.acct u).owner.size = 32) && decide ((t.shape.acct u).dlen + 8 ≤ 2 ^ 24) &&
      (match (t.shape.acct u).key with | some k => decide (k = t.key u) | none => true) && (List.range t.n).all fun v => decide (t.key u = t.key v → u = v)

/-- Account `u` has the owner and the length that the shape says. -/
def fitsAt (b : BankState) (u : Nat) : Bool :=
  decide ((b (t.key u)).owner = (t.shape.acct u).owner) && decide ((b (t.key u)).data.size = (t.shape.acct u).dlen) && ((b (t.key u)).executable == (t.shape.acct u).exec)

end CpiTx

/-- Byte `o` of an account in its slot: the lamports, then the data. -/
def acctByte (a : AccountState) (o : Nat) : UInt8 := if o < 8 then byteOf a.lamports o else a.data.get! (o - 8)

/-- **The memory of a transaction on a bank.** -/
def CpiTx.mem (t : CpiTx) (b : BankState) : Mem := fun a =>
  if a / 2 ^ 24 < t.n then acctByte (b (t.key (a / 2 ^ 24))) (a % 2 ^ 24)
  else if a / 2 ^ 24 = 126 then (t.key (a % 2 ^ 24 / 32)).get! (a % 2 ^ 24 % 32)
  else if a / 2 ^ 24 = 192 then (t.shape.known a).getD 0
  else t.msg a

/-- An account that has no lamports. -/
def gone : AccountState := { lamports := 0, data := .empty, owner := SYSTEM, executable := false }

/-- Account `u` in the memory `A`, with the owner and length of the shape. -/
def after (x : Acct) (A : Mem) (u : Nat) : AccountState :=
  if lamOf A u = 0 then gone
  else { lamports := lamOf A u, data := ⟨Array.ofFn (n := x.dlen) fun o => A (u * 2 ^ 24 + 8 + o.val)⟩, owner := x.owner, executable := x.exec }

/-- The same with owner and length as the memory has them. -/
def left (x : Acct) (A : Mem) (u : Nat) : AccountState :=
  if lamOf A u = 0 then gone
  else { lamports := lamOf A u, data := ⟨Array.ofFn (n := lenOf A u) fun o => A (u * 2 ^ 24 + 8 + o.val)⟩,
         owner := ⟨Array.ofFn (n := 32) fun j => A (metaAt u + j.val)⟩, executable := x.exec }

/-- Write the accounts `f` over the bank, those that are locked for writing. -/
def CpiTx.put (t : CpiTx) (b : BankState) (f : Nat → AccountState) : BankState := fun k =>
  match (List.range t.n).find? (t.locksAt k) with
  | some u => f u
  | none => b k

theorem CpiTx.put_congr {t : CpiTx} {b b' : BankState} {f g : Nat → AccountState} {k : Pubkey} (hb : b k = b' k) (h : ∀ u, u < t.n → t.key u = k → f u = g u) :
    t.put b f k = t.put b' g k := by
  unfold put
  split
  · rename_i u hu
    have h1 := List.mem_range.mp (List.mem_of_find?_eq_some hu)
    have h2 := List.find?_some hu
    unfold locksAt at h2; rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h u h1 h2.2
  · exact hb

/-! ## The step -/

/-- What becomes of the bank: nothing, the fee, or the fee and these accounts. -/
inductive Change where
  | none
  | fee
  | write (f : Nat → AccountState)

def Change.on (t : CpiTx) (b : BankState) : Change → BankState
  | .none => b
  | .fee => debit b (t.key 0) t.fee
  | .write f => t.put (debit b (t.key 0) t.fee) f

/-- The transaction on the reference machine. -/
def CpiEnv.plan (E : CpiEnv) (b : BankState) (t : CpiTx) : Change × CpiOutcome :=
  if t.formed = false then (.none, .unmodelled)
  else if (b (t.key 0)).lamports < t.fee then (.none, .rejected)
  else if (List.range t.n).all (t.fitsAt b) = false then (.none, .unmodelled)
  else
    let M := t.mem (debit b (t.key 0) t.fee)
    match runIxs t.shape M E.progs t.base E.fuel 0 t.shape.ixs.toList (t.shape.start M) t.limit with
    | none => (.none, .unmodelled)
    | some (.failed _ r0 cu) => (.fee, .failed r0 (t.limit - cu))
    | some (.done Mf cu) =>
      -- An account that is not locked for writing has to be as it was.
      if (List.range t.n).all (fun u => (t.shape.acct u).writable || decide (left (t.shape.acct u) Mf u = after (t.shape.acct u) M u)) = true then
        (.write fun u => left (t.shape.acct u) Mf u, .ok (t.limit - cu))
      else (.none, .unmodelled)

def CpiEnv.step (E : CpiEnv) (b : BankState) (t : CpiTx) : BankState × CpiOutcome := ((E.plan b t).1.on t b, (E.plan b t).2)

section
variable {t : CpiTx}

theorem CpiTx.names_key {u : Nat} (h : u < t.n) : t.names (t.key u) = true := by
  unfold names; rw [List.any_eq_true]; exact ⟨u, List.mem_range.mpr h, by simp⟩

theorem CpiTx.locks_names {k : Pubkey} (h : t.locks k = true) : t.names k = true := by
  unfold locks at h; unfold names
  rw [List.any_eq_true] at h ⊢
  obtain ⟨u, h1, h2⟩ := h
  unfold locksAt at h2; rw [Bool.and_eq_true] at h2
  exact ⟨u, h1, h2.2⟩

theorem CpiTx.formed_pos (h : t.formed = true) : 0 < t.n ∧ t.n ≤ 125 ∧ (t.shape.acct 0).writable = true := by
  unfold formed at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem CpiTx.formed_at (h : t.formed = true) {u : Nat} (hu : u < t.n) : (t.key u).size = 32 ∧ (t.shape.acct u).owner.size = 32 ∧ (t.shape.acct u).dlen + 8 ≤ 2 ^ 24 ∧
    (∀ k, (t.shape.acct u).key = some k → k = t.key u) ∧ ∀ v, v < t.n → t.key u = t.key v → u = v := by
  unfold formed at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h.2 u hu
  refine ⟨h1, h2, h3, fun k hk => ?_, h5⟩
  rw [hk] at h4; exact of_decide_eq_true h4

theorem CpiTx.locks_payer (h : t.formed = true) : t.locks (t.key 0) = true := by
  obtain ⟨h1, -, h2⟩ := formed_pos h
  unfold locks; rw [List.any_eq_true]; exact ⟨0, List.mem_range.mpr h1, by simp [locksAt, h2]⟩

theorem CpiTx.mem_congr {b b' : BankState} (h : ∀ u, u < t.n → b (t.key u) = b' (t.key u)) : t.mem b = t.mem b' := by
  funext a
  unfold CpiTx.mem
  split
  · rename_i ha; rw [h _ ha]
  · rfl

theorem all_congr {n : Nat} {f g : Nat → Bool} (h : ∀ u, u < n → f u = g u) : (List.range n).all f = (List.range n).all g := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun H u hu => by rw [← h u (List.mem_range.mp hu)]; exact H u hu, fun H u hu => by rw [h u (List.mem_range.mp hu)]; exact H u hu⟩

theorem CpiEnv.plan_congr (E : CpiEnv) {b b' : BankState} (h : ∀ k, t.names k = true → b k = b' k) : E.plan b t = E.plan b' t := by
  unfold plan
  by_cases hf : t.formed = false
  · rw [if_pos hf, if_pos hf]
  · rw [if_neg hf, if_neg hf]
    have h0 := h _ (CpiTx.names_key (CpiTx.formed_pos (by simpa using hf)).1)
    have hu : ∀ u, u < t.n → b (t.key u) = b' (t.key u) := fun u hu => h _ (CpiTx.names_key hu)
    rw [h0, all_congr (g := t.fitsAt b') fun u hu' => by unfold CpiTx.fitsAt; rw [hu u hu'], CpiTx.mem_congr (b' := debit b' (t.key 0) t.fee) fun u hu' => debit_congr _ _ (hu u hu')]

theorem CpiEnv.plan_formed (E : CpiEnv) {b : BankState} (h : t.formed = false) : (E.plan b t).1 = .none := by
  unfold plan; rw [if_pos h]

/-- **The step reads what the transaction names and writes what it locks.** -/
def CpiEnv.sem (E : CpiEnv) : Sem CpiTx CpiOutcome where
  step := E.step
  reads := CpiTx.names
  writes := CpiTx.locks
  writes_reads _ _ h := CpiTx.locks_names h
  frame b t k h := by
    unfold step
    by_cases hf : t.formed = false
    · rw [E.plan_formed hf]; rfl
    · have hne : k ≠ t.key 0 := fun e => by rw [e, CpiTx.locks_payer (by simpa using hf)] at h; cases h
      have hd : debit b (t.key 0) t.fee k = b k := BankState.put_other b _ hne
      cases (E.plan b t).1 with
      | none => rfl
      | fee => exact hd
      | write f =>
        show t.put _ f k = b k
        unfold CpiTx.put
        have : (List.range t.n).find? (t.locksAt k) = none := List.find?_eq_none.mpr fun u hu => by
          unfold CpiTx.locks at h; rw [List.any_eq_false] at h; exact h u hu
        rw [this]; exact hd
  outcome_local b b' t h := by unfold step; rw [E.plan_congr h]
  post_local b b' t h k hk := by
    unfold step
    rw [E.plan_congr h]
    cases (E.plan b' t).1 with
    | none => exact hk
    | fee => exact debit_congr _ _ hk
    | write f =>
      show t.put _ f k = t.put _ f k
      unfold CpiTx.put
      split
      · rfl
      · exact debit_congr _ _ hk

end

/-- A runtime that does what the reference machine does, where that has an answer. -/
structure Runs (E : CpiEnv) (S : Sem CpiTx CpiOutcome) : Prop where
  reads : ∀ t k, S.reads t k = t.names k
  writes : ∀ t k, S.writes t k = t.locks k
  step : ∀ b t, (E.step b t).2 ≠ .unmodelled → S.step b t = E.step b t

theorem CpiEnv.runs (E : CpiEnv) : Runs E E.sem := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## A certified tape on the bank -/

theorem lamOf_eq {A B : Mem} {u : Nat} (h : ∀ o, o < 8 → A (u * 2 ^ 24 + o) = B (u * 2 ^ 24 + o)) : lamOf A u = lamOf B u := readM_congr h

theorem after_congr {x : Acct} {A B : Mem} {u : Nat} (hx : x.dlen + 8 ≤ 2 ^ 24) (h : ∀ j, slotOf j = u → A j = B j) : after x A u = after x B u := by
  have e : ∀ o, o < 2 ^ 24 → A (u * 2 ^ 24 + o) = B (u * 2 ^ 24 + o) := fun o ho => h _ (by unfold slotOf; omega)
  unfold after
  rw [lamOf_eq fun o ho => e o (by omega)]
  split
  · rfl
  · congr 3; funext o; have := o.isLt; rw [Nat.add_assoc]; exact e _ (by omega)

theorem ofFn_get! {b : ByteArray} {n : Nat} (h : b.size = n) {f : Nat → UInt8} (hf : ∀ j, j < n → f j = b.get! j) : (⟨Array.ofFn (n := n) fun j => f j.val⟩ : ByteArray) = b := by
  have e : (⟨Array.ofFn (n := n) fun j => f j.val⟩ : ByteArray).size = n := Array.size_ofFn
  refine byteArray_ext_get! (e.trans h.symm) fun i hi => ?_
  have hi : i < n := e ▸ hi
  rw [← hf i hi]
  simp [ByteArray.get!, hi]

/-- What the certificate promises of the accounts is that they are what the tape leaves. -/
theorem left_eq {T : Shape} {M A Mf : Mem} (h : SameAccts T M A Mf) {u : Nat} (hu : u < T.accts.size) (hn : T.accts.size ≤ 125) (ho : (T.acct u).owner.size = 32)
    (hd : (T.acct u).dlen + 8 ≤ 2 ^ 24) : left (T.acct u) Mf u = after (T.acct u) A u := by
  obtain ⟨h1, h2⟩ := h u hu
  unfold left after
  rw [h1]
  split
  · rfl
  · rename_i hne
    obtain ⟨h3, h4⟩ := h2 hne
    have hm : ∀ j, j < 40 → Mf (metaAt u + j) = if j < 32 then (T.acct u).owner.get! j else byteOf (T.acct u).dlen.toUInt64 (j - 32) := fun j hj => by
      rw [h3 j hj]
      have e1 : (metaAt u + j) / 2 ^ 24 = 192 := by unfold metaAt; omega
      have e2 : (metaAt u + j) % 2 ^ 24 = 40 * u + j := by unfold metaAt; omega
      unfold Shape.start Shape.known
      dsimp only
      rw [if_pos e1, e2, show (40 * u + j) / 40 = u by omega, show (40 * u + j) % 40 = j by omega]
      rfl
    have hl : lenOf Mf u = (T.acct u).dlen := by
      have : readM Mf (metaAt u + 32) .b8 = (T.acct u).dlen.toUInt64 := word_ext fun i hi => by
        rw [readM_is _ _ .b8 i hi]
        show (if i < 8 then Mf (metaAt u + 32 + i) else 0) = _
        rw [if_pos hi, Nat.add_assoc, hm (32 + i) (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
      unfold lenOf; rw [this]; simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have e1 : (⟨Array.ofFn (n := 32) fun j => Mf (metaAt u + j.val)⟩ : ByteArray) = (T.acct u).owner :=
      ofFn_get! (f := fun j => Mf (metaAt u + j)) ho fun j hj => by rw [hm j (by omega), if_pos hj]
    have e2 : (fun o : Fin (T.acct u).dlen => Mf (u * 2 ^ 24 + 8 + o.val)) = fun o => A (u * 2 ^ 24 + 8 + o.val) := funext fun o => (h4 o.val o.isLt).symm
    rw [hl, e1, e2]

/-- The shape's addresses are the message's. -/
theorem CpiTx.distinct {t : CpiTx} (hf : t.formed = true) (b : BankState) : Distinct t.shape (t.mem b) := by
  obtain ⟨-, hn, -⟩ := formed_pos hf
  have hk : ∀ u, u < t.n → ∀ j, j < 32 → keyOf t.shape (t.mem b) u j = (t.key u).get! j := fun u hu j hj => by
    unfold keyOf
    cases h : (t.shape.acct u).key with
    | some k => dsimp only; rw [(formed_at hf hu).2.2.2.1 k h]
    | none =>
      dsimp only
      have e1 : (keyAt u + j) / 2 ^ 24 = 126 := by unfold keyAt; omega
      have e2 : (keyAt u + j) % 2 ^ 24 = 32 * u + j := by unfold keyAt; omega
      unfold CpiTx.mem
      rw [e1, e2, if_neg (by omega), if_pos rfl, show (32 * u + j) / 32 = u by omega, show (32 * u + j) % 32 = j by omega]
  intro u v hu hv h
  obtain ⟨s1, -, -, -, d⟩ := formed_at hf hu
  obtain ⟨s2, -⟩ := formed_at hf hv
  exact d v hv (byteArray_ext_get! (s1.trans s2.symm) fun j hj => by rw [← hk u hu j (by omega), ← hk v hv j (by omega)]; exact h j (by omega))

/-- What a batch asks of a transaction besides its form: system calls that keep their contracts, and the limit where a tape finds it. -/
structure CpiTx.Ok (E : CpiEnv) (t : CpiTx) : Prop where
  calls : ∀ P ∈ E.progs, ∀ n, BaseOk t.shape t.msg P (t.base P n)
  limit : (readM t.msg limitAt .b8).toNat = t.limit
  small : t.limit < 2 ^ 40
  fuel : t.limit ≤ E.fuel

/-- The tape stores nothing to account `u`, says `accountRoles`. -/
def LeavesAlone (t : CpiTx) (c : Cert) (u : Nat) : Prop := ∃ r, (accountRoles c.tape t.n)[u]? = some r ∧ r.role = .kept

theorem LeavesAlone.sound {t : CpiTx} {c : Cert} {u : Nat} (h : LeavesAlone t c u) {Ps : Array Prog} {M M' : Mem} {n : UInt64} (hrun : evalTape Ps c.tape M = some (M', n)) :
    ∀ j, slotOf j = u → M' j = M j := fun j hj => by
  obtain ⟨r, h1, h2⟩ := h
  unfold slotOf at hj
  exact (accountRole_sound h1 (by rw [h2]; decide)).1 M M' n hrun j (by omega) (by omega) fun b hb => by unfold RoleAt.words at hb; rw [h2] at hb; cases hb

/-- The checker has accepted this certificate (`trjitt_certify_fission_tape` returned 1), it is for the transaction's shape, and its tape stores nothing to
an account that the message does not lock for writing. -/
structure Recorded (E : CpiEnv) (t : CpiTx) (c : Cert) : Prop where
  accepted : ∃ w, certifyWords E.progs w = 1 ∧ parse w = .ok c
  shape : c.shape = t.shape
  readonly : ∀ u, u < t.n → (t.shape.acct u).writable = false → LeavesAlone t c u

theorem CpiTx.mem_clock {t : CpiTx} (hn : t.n ≤ 125) (b : BankState) {j : Nat} (h : j < 48) : t.mem b (clockAt + j) = t.msg (clockAt + j) := by
  have e : (clockAt + j) / 2 ^ 24 = 127 := by unfold clockAt; omega
  unfold CpiTx.mem; rw [e, if_neg (by omega), if_neg (by decide), if_neg (by decide)]

/-- **What a certified tape says is what the transaction does.** The fee can be paid, the accounts have the form of the shape, and the tape holds on the
transaction's memory after the fee. Then the step ends as the certificate says, with the tape's units, and leaves the accounts of the tape. The tape of a failure stores nothing. -/
theorem step_of_tape {E : CpiEnv} {S : Sem CpiTx CpiOutcome} (hS : Runs E S) {t : CpiTx} (ht : t.Ok E) {c : Cert} (hc : Recorded E t c) {b : BankState} (hf : t.formed = true)
    (hpay : ¬ (b (t.key 0)).lamports < t.fee) (hfit : (List.range t.n).all (t.fitsAt b) = true) {M' : Mem} {u : UInt64}
    (hrun : evalTape E.progs c.tape (t.mem (debit b (t.key 0) t.fee)) = some (M', u)) :
    (S.step b t = if c.code = 0 then (t.put (debit b (t.key 0) t.fee) fun v => after (t.shape.acct v) M' v, .ok u.toNat)
      else (debit b (t.key 0) t.fee, .failed c.code u.toNat)) ∧ (c.code ≠ 0 → M' = t.mem (debit b (t.key 0) t.fee)) := by
  obtain ⟨-, hn, -⟩ := CpiTx.formed_pos hf
  obtain ⟨w, h1, h2⟩ := hc.accepted
  obtain ⟨c', h3, H⟩ := certifyWords_sound h1
  rw [h2] at h3; cases h3
  generalize hM : t.mem (debit b (t.key 0) t.fee) = M at hrun
  have clk : ∀ j, j < 48 → M (clockAt + j) = t.msg (clockAt + j) := fun j hj => by rw [← hM]; exact CpiTx.mem_clock hn _ hj
  have hB : ∀ P ∈ E.progs, ∀ m, BaseOk c.shape M P (t.base P m) := fun P hP m => by
    obtain ⟨⟨sv, a1, a2, k, a3, a4, a5⟩, s, g, sh⟩ := ht.calls P hP m
    rw [hc.shape]
    exact ⟨⟨sv, a1, a2, k, a3, a4, fun j hj => by rw [clk j (by omega)]; exact a5 j hj⟩, s, g, sh⟩
  have hD : Distinct c.shape M := by rw [hc.shape, ← hM]; exact CpiTx.distinct hf _
  have hL : (readM M limitAt .b8).toNat = t.limit := by
    rw [← ht.limit]; congr 1
    refine readM_congr fun j hj => ?_
    have hj : j < 8 := hj
    show M (clockAt + 40 + j) = t.msg (clockAt + 40 + j)
    rw [Nat.add_assoc]; exact clk _ (by omega)
  obtain ⟨-, hP⟩ := H t.base M M' u hB hD hrun t.limit E.fuel hL ht.small ht.fuel
  unfold Promise at hP
  dsimp only at hP
  rw [hc.shape] at hP
  refine ⟨?_, fun h => by rcases hP with ⟨h0, -⟩ | ⟨-, g, -⟩; exact absurd h0 h; exact g⟩
  have hu : ((t.limit : Int) - (t.limit - (u.toNat : Int))) = u.toNat := by omega
  have hstep : E.step b t = if c.code = 0 then (t.put (debit b (t.key 0) t.fee) fun v => after (t.shape.acct v) M' v, .ok u.toNat) else (debit b (t.key 0) t.fee, .failed c.code u.toNat) := by
    unfold CpiEnv.step CpiEnv.plan
    rw [if_neg (by simp [hf]), if_neg hpay, if_neg (by simp [hfit])]
    dsimp only
    rw [hM]
    rcases hP with ⟨h0, Mf, r, same⟩ | ⟨⟨k, r⟩, -, h0⟩
    · rw [r, if_pos h0]
      dsimp only
      have e : ∀ v, v < t.n → left (t.shape.acct v) Mf v = after (t.shape.acct v) M' v := fun v hv => by
        obtain ⟨-, o1, o2, -⟩ := CpiTx.formed_at hf hv
        exact left_eq same hv hn o1 o2
      rw [if_pos (List.all_eq_true.mpr fun v hv => ?_), hu]
      · exact Prod.ext (funext fun k => CpiTx.put_congr rfl fun v hv _ => e v hv) rfl
      · have hv := List.mem_range.mp hv
        cases hw : (t.shape.acct v).writable with
        | true => rfl
        | false =>
          rw [Bool.false_or, decide_eq_true_eq, e v hv]
          exact after_congr (CpiTx.formed_at hf hv).2.2.1 fun j hj => (hc.readonly v hv hw).sound hrun j hj
    · rw [r, if_neg h0]
      dsimp only
      rw [hu]; rfl
  rw [hS.step b t (by rw [hstep]; split <;> simp), hstep]

end Trjitt.Decompile.FissionCert
