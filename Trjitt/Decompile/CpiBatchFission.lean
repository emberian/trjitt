-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.CpiBank
import Trjitt.Decompile.FissionCut

/-!
# Split execution of transactions with inner calls

`split_fission_batch_sound` says when a batch may be executed in three phases, for any `Fission` whose parts are right for every transaction.
Here such a fission is made from certified recordings, and shown to be right. So a batch of whole transactions, of several
instructions, whose programs call each other, the System program and the Token programs to any depth, executed in three phases
gives the bank and the outcomes of execution in order: `certified_cpi_batch_fission_sound`.

A transaction comes with recordings that may hold for it, a tape each, cut in three (`Cut`). `cpiFission`:

* Phase 1 (`pre`) checks what the transaction's own accounts decide, runs the first pass of each cut on them, and keeps the cuts that are not ruled out;
* Phase 2 (`reduce`) runs the second passes on the shared accounts, until one holds, and stores what it stores there;
* Phase 3 (`post`) runs the last pass on the transaction's own accounts.

A transaction that none of its recordings holds for is executed itself, in Phase 2. Its recordings may be of success and of failure. The recording of a
failure that nothing shared has a part in has no second pass, and is decided in Phase 1 (`decided`): `certified_cpi_batch_decided_sound`.

Not proved: that `sim/pool_fission.c` computes these three functions.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls Trjitt.Decompile.FastLane Trjitt.Decompile.PoolFission
set_option linter.deprecated false

/-- A recording, and which pass each of its operations is in. -/
structure Cut where
  cert : Cert
  lab : Labels

instance : Inhabited TSt := ⟨{ vals := #[] }⟩

/-- The accounts a batch shares, whole. -/
abbrev Shared (hotK : Pubkey → Bool) : Type := { k : Pubkey // hotK k = true } → AccountState

def sharedLens (hotK : Pubkey → Bool) : Acc (Shared hotK) where
  keys := hotK
  wf _ := True
  get b k := b k.1
  set b a k := if h : hotK k = true then a ⟨k, h⟩ else b k
  wf_congr _ _ _ h := h
  wf_set _ _ h := h
  set_congr b b' a k h := by split <;> simp_all
  set_frame b a k h := by rw [dif_neg (by simp [h])]
  set_get b _ := by funext k; dsimp only; split <;> rfl
  get_set b a _ := by funext k; dsimp only; rw [dif_pos k.2]
  set_set b a a' _ := by funext k; dsimp only; split <;> rfl

/-- The shared accounts as a bank. Nothing is known of the others. -/
def Shared.bank {hotK : Pubkey → Bool} (s : Shared hotK) : BankState := fun k => if h : hotK k = true then s ⟨k, h⟩ else gone

section
variable (E : CpiEnv) (hotK : Pubkey → Bool) (cuts : CpiTx → List Cut)

/-- The bank after the transaction's fee. -/
def CpiTx.paid (t : CpiTx) (b : BankState) : BankState := debit b (t.key 0) t.fee

def CpiTx.canPay (t : CpiTx) (b : BankState) : Bool := decide (¬ (b (t.key 0)).lamports < t.fee)

/-- The slots of the shared accounts in the transaction's memory. -/
def CpiTx.hotSlot (t : CpiTx) (s : Nat) : Bool := decide (s < t.n) && hotK (t.key s)

/-- Pass `k` of a cut. -/
def Cut.pass (c : Cut) (k : Nat) (M : Mem) (prev : Nat → UInt64) : Option TSt :=
  spass E.progs c.cert.tape c.lab k M prev 0 c.cert.tape.ops.toList { vals := c.cert.tape.consts }

/-- The accounts of the transaction after its tape: `ss` is what it stored. -/
def CpiTx.stored (t : CpiTx) (M : Mem) (ss : List (Nat × MemWidth × UInt64)) (u : Nat) : AccountState := after (t.shape.acct u) (applyStores M ss) u

/-- What Phase 1 hands to Phase 2: the message, whether the transaction's own accounts allow any recording, and the cuts whose first pass holds, with its values. -/
structure CpiDigest where
  tx : CpiTx
  own : Bool
  cuts : List (Cut × TSt)

def preOf (t : CpiTx) (b : BankState) : CpiDigest where
  tx := t
  own := t.formed && (hotK (t.key 0) || t.canPay b) && (List.range t.n).all fun u => hotK (t.key u) || t.fitsAt b u
  cuts := (cuts t).filterMap fun c => (c.pass E 0 (t.mem (t.paid b)) fun _ => 0).map fun P => (c, P)

/-- The first cut whose second pass holds. -/
def secondPass (M : Mem) (l : List (Cut × TSt)) : Option (Cut × TSt) := l.findSome? fun q => (q.1.pass E 1 M q.2.v).map fun R => (q.1, R)

def reduceOf (s : Shared hotK) (d : CpiDigest) : GuardResult (Shared hotK) (Cut × TSt) :=
  let t := d.tx
  let g := t.paid s.bank
  if (d.own && (!hotK (t.key 0) || t.canPay s.bank) && (List.range t.n).all fun u => !hotK (t.key u) || t.fitsAt s.bank u) = true then
    match secondPass E (t.mem g) d.cuts with
    | none => .fallback_full_vm
    | some q =>
      if q.1.cert.code = 0 then .fast (fun k => t.put g (t.stored (t.mem g) q.2.stores) k.1) q
      else if hotK (t.key 0) = true then .fast (fun k => g k.1) q
      else .abort q
  else .fallback_full_vm

def postOf (t : CpiTx) (b : BankState) (q : Cut × TSt) : Post CpiOutcome Unit :=
  let g := t.paid b
  let Q := (q.1.pass E 2 (t.mem g) q.2.v).getD default
  if q.1.cert.code = 0 then ⟨t.put g (t.stored (t.mem g) Q.stores), (), .ok Q.units.toNat⟩ else ⟨g, (), .failed q.1.cert.code Q.units.toNat⟩

/-- **The fission that recordings make.** -/
def cpiFission : Fission CpiTx CpiOutcome (Shared hotK) CpiDigest (Cut × TSt) Unit where
  pre := preOf E hotK cuts
  reduce := reduceOf E hotK
  post := postOf E

/-- What is asked of a transaction and its cuts: certificates that were accepted, for its shape, and labels that pass the check. -/
structure CutsOk (t : CpiTx) : Prop where
  ok : t.Ok E
  recorded : ∀ c ∈ cuts t, Recorded E t c.cert
  cut : ∀ c ∈ cuts t, cutOk c.cert.tape c.lab (t.hotSlot hotK) = true

variable {E hotK cuts} {t : CpiTx} {b0 c : BankState}

theorem fitsAt_congr {b b' : BankState} {u : Nat} (h : b (t.key u) = b' (t.key u)) : t.fitsAt b u = t.fitsAt b' u := by unfold CpiTx.fitsAt; rw [h]

/-- A bank that has the transaction's own accounts as `b0` and the shared ones as `s`. -/
structure Between (hotK : Pubkey → Bool) (t : CpiTx) (b0 : BankState) (s : Shared hotK) (c : BankState) : Prop where
  own : ∀ k, hotK k = false → t.names k = true → c k = b0 k
  shared : ∀ k, hotK k = true → c k = s.bank k

theorem Between.of (h : ∀ k, hotK k = false → t.names k = true → c k = b0 k) : Between hotK t b0 ((sharedLens hotK).get c) c :=
  ⟨h, fun k hk => by unfold Shared.bank; rw [dif_pos hk]; rfl⟩

theorem Between.parts {s : Shared hotK} (H : Between hotK t b0 s c) : Parts (t.hotSlot hotK) (t.mem (t.paid c)) (t.mem (t.paid b0)) (t.mem (t.paid s.bank)) where
  own j hj := by
    unfold CpiTx.mem
    by_cases h : j / 2 ^ 24 < t.n
    · unfold CpiTx.hotSlot slotOf at hj
      rw [decide_eq_true h, Bool.true_and] at hj
      rw [if_pos h, if_pos h, show t.paid c (t.key (j / 2 ^ 24)) = t.paid b0 (t.key (j / 2 ^ 24)) from debit_congr _ _ (H.own _ hj (CpiTx.names_key h))]
    · rw [if_neg h, if_neg h]
  shared j hj := by
    unfold CpiTx.hotSlot slotOf at hj
    rw [Bool.and_eq_true, decide_eq_true_eq] at hj
    unfold CpiTx.mem
    rw [if_pos hj.1, if_pos hj.1, show t.paid c (t.key (j / 2 ^ 24)) = t.paid s.bank (t.key (j / 2 ^ 24)) from debit_congr _ _ (H.shared _ hj.2)]

/-- **Where Phase 2 takes a cut, the transaction does what the cut says**: on every bank that has its own accounts as at the start of the batch and the
shared accounts as Phase 2 has them. -/
theorem cut_step {S : Sem CpiTx CpiOutcome} (hS : Runs E S) (ht : CutsOk E hotK cuts t) {s : Shared hotK} (H : Between hotK t b0 s c)
    (hchk : ((preOf E hotK cuts t b0).own && (!hotK (t.key 0) || t.canPay s.bank) && (List.range t.n).all fun u => !hotK (t.key u) || t.fitsAt s.bank u) = true)
    {q : Cut × TSt} (hq : secondPass E (t.mem (t.paid s.bank)) (preOf E hotK cuts t b0).cuts = some q) :
    ∃ M', S.step c t = (if q.1.cert.code = 0 then (t.put (t.paid c) fun v => after (t.shape.acct v) M' v, .ok ((q.1.pass E 2 (t.mem (t.paid b0)) q.2.v).getD default).units.toNat)
        else (t.paid c, .failed q.1.cert.code ((q.1.pass E 2 (t.mem (t.paid b0)) q.2.v).getD default).units.toNat)) ∧ t.formed = true ∧
      (∀ j, t.hotSlot hotK (slotOf j) = true → M' j = applyStores (t.mem (t.paid s.bank)) q.2.stores j) ∧
      ∀ j, t.hotSlot hotK (slotOf j) = false → M' j = applyStores (t.mem (t.paid b0)) ((q.1.pass E 2 (t.mem (t.paid b0)) q.2.v).getD default).stores j := by
  unfold secondPass at hq
  obtain ⟨⟨cu, P⟩, hmem, hR⟩ := List.exists_of_findSome?_eq_some hq
  rw [Option.map_eq_some_iff] at hR
  obtain ⟨R, hR, rfl⟩ := hR
  dsimp only at hR ⊢
  unfold preOf at hmem
  dsimp only at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨cu', hin, hP⟩ := hmem
  rw [Option.map_eq_some_iff] at hP
  obtain ⟨P', hP, e⟩ := hP
  cases e
  obtain ⟨Q, hQ⟩ := post_total (Ps := E.progs) (M0 := t.mem (t.paid b0)) (prev := R.v) _ _ _ _ { vals := cu.cert.tape.consts } (ht.cut cu hin)
  obtain ⟨M', h1, h2, h3⟩ := cut_sound (ht.cut cu hin) H.parts hP hR hQ
  have eQ : (cu.pass E 2 (t.mem (t.paid b0)) R.v).getD default = Q := by unfold Cut.pass; rw [hQ]; rfl
  rw [eQ]
  unfold preOf at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨⟨⟨hf, hp0⟩, hown⟩, hp1⟩, hhot⟩ := hchk
  have n0 := (CpiTx.formed_pos hf).1
  have hpay : ¬ (c (t.key 0)).lamports < t.fee := by
    cases hk : hotK (t.key 0) with
    | true => rw [H.shared _ hk]; rcases hp1 with h | h; exact absurd hk (by simp [h]); exact of_decide_eq_true h
    | false => rw [H.own _ hk (CpiTx.names_key n0)]; rcases hp0 with h | h; exact absurd h (by simp [hk]); exact of_decide_eq_true h
  have hfit : (List.range t.n).all (t.fitsAt c) = true := by
    rw [List.all_eq_true]
    intro u hu
    have hu := List.mem_range.mp hu
    cases hk : hotK (t.key u) with
    | true => rw [fitsAt_congr (H.shared _ hk)]; rcases hhot u hu with h | h; exact absurd hk (by simp [h]); exact h
    | false => rw [fitsAt_congr (H.own _ hk (CpiTx.names_key hu))]; rcases hown u hu with h | h; exact absurd h (by simp [hk]); exact h
  exact ⟨M', (step_of_tape hS ht.ok (ht.recorded cu hin) hf hpay hfit h1).1, hf, h2, h3⟩

theorem hot_shared (k : Pubkey) : hot (sharedLens hotK) Acc.none k = hotK k := by simp [hot, sharedLens, Acc.none]

/-- **Certified recordings, cut, are a fission of the transaction.** -/
theorem cpiFission_spec {S : Sem CpiTx CpiOutcome} (hS : Runs E S) (ht : CutsOk E hotK cuts t) :
    TxFissionSpec S (sharedLens hotK) Acc.none DeltaAlg.none (cpiFission E hotK cuts) (fun _ => True) b0 t := by
  have between : ∀ c : BankState, (∀ k, hot (sharedLens hotK) Acc.none k = false → S.reads t k = true → c k = b0 k) → Between hotK t b0 ((sharedLens hotK).get c) c :=
    fun c h => .of fun k hk hr => h k (by rw [hot_shared, hk]) (by rw [hS.reads]; exact hr)
  -- the accounts of the tape, on either side
  have side : ∀ {f g : Nat → AccountState} {c d : BankState} {k : Pubkey}, c k = d k → (∀ u, u < t.n → t.key u = k → f u = g u) → t.put (t.paid c) f k = t.put (t.paid d) g k :=
    fun hk h => CpiTx.put_congr (debit_congr _ _ hk) h
  constructor
  · intro c s' out hpriv _ hr _
    have H := between c hpriv
    change reduceOf E hotK _ (preOf E hotK cuts t b0) = _ at hr
    unfold reduceOf at hr
    dsimp only at hr
    split at hr
    · rename_i hchk
      split at hr
      · cases hr
      · rename_i q hq
        obtain ⟨M', h1, hf, h2, h3⟩ := cut_step hS ht H hchk hq
        have hslot : ∀ {u : Nat} {k : Pubkey} {b : Bool}, u < t.n → t.key u = k → hotK k = b → ∀ j, slotOf j = u → t.hotSlot hotK (slotOf j) = b := fun hu e hk j hj => by
          unfold CpiTx.hotSlot; rw [hj, decide_eq_true hu, Bool.true_and, e, hk]
        split at hr
        · rename_i h0
          cases hr
          rw [if_pos h0] at h1
          rw [h1]
          show _ = (postOf E t b0 out).outcome ∧ (∀ k, _ → _ → _ = (postOf E t b0 out).bank k) ∧ _
          unfold postOf
          dsimp only
          rw [if_pos h0]
          refine ⟨rfl, fun k hk hw => ?_, fun k hk => ?_⟩
          · rw [hot_shared] at hk
            exact side (H.own k hk (CpiTx.locks_names (by rw [← hS.writes]; exact hw))) fun u hu e =>
              after_congr (CpiTx.formed_at hf hu).2.2.1 fun j hj => h3 j (hslot hu e hk j hj)
          · rw [hot_shared] at hk
            show _ = (if h : hotK k = true then _ else _)
            rw [dif_pos hk]
            exact side (H.shared k hk) fun u hu e => after_congr (CpiTx.formed_at hf hu).2.2.1 fun j hj => h2 j (hslot hu e hk j hj)
        · rename_i h0
          rw [if_neg h0] at h1
          split at hr
          · cases hr
            rw [h1]
            show _ = (postOf E t b0 out).outcome ∧ (∀ k, _ → _ → _ = (postOf E t b0 out).bank k) ∧ _
            unfold postOf
            dsimp only
            rw [if_neg h0]
            refine ⟨rfl, fun k hk hw => ?_, fun k hk => ?_⟩
            · rw [hot_shared] at hk
              exact debit_congr _ _ (H.own k hk (CpiTx.locks_names (by rw [← hS.writes]; exact hw)))
            · rw [hot_shared] at hk
              show _ = (if h : hotK k = true then _ else _)
              rw [dif_pos hk]
              exact debit_congr _ _ (H.shared k hk)
          · cases hr
    · cases hr
  · intro c out hpriv _ hr
    have H := between c hpriv
    change reduceOf E hotK _ (preOf E hotK cuts t b0) = _ at hr
    unfold reduceOf at hr
    dsimp only at hr
    split at hr
    · rename_i hchk
      split at hr
      · cases hr
      · rename_i q hq
        obtain ⟨M', h1, hf, h2, h3⟩ := cut_step hS ht H hchk hq
        split at hr
        · cases hr
        · rename_i h0
          rw [if_neg h0] at h1
          split at hr
          · cases hr
          · rename_i hp
            cases hr
            rw [h1]
            show _ = (postOf E t b0 out).outcome ∧ (∀ k, _ → _ → _ = (postOf E t b0 out).bank k) ∧ _
            unfold postOf
            dsimp only
            rw [if_neg h0]
            refine ⟨rfl, fun k hk hw => ?_, fun k hk => ?_⟩
            · rw [hot_shared] at hk
              exact debit_congr _ _ (H.own k hk (CpiTx.locks_names (by rw [← hS.writes]; exact hw)))
            · rw [hot_shared] at hk
              exact BankState.put_other _ _ fun e => hp (show hotK (t.key 0) = true by rw [← e]; exact hk)
    · cases hr

/-- **Split execution of whole transactions.** No transaction locks for writing, outside the shared accounts, an account that a later one names. For each there are
certified recordings, cut so that the check accepts it; for some there may be none. Then executing the batch in three phases gives the bank and the
outcomes of execution in order, on every runtime that does what the reference machine does. -/
theorem certified_cpi_batch_fission_sound {S : Sem CpiTx CpiOutcome} (hS : Runs E S) (b0 : BankState) (txs : List CpiTx)
    (hdisj : txs.Pairwise fun a b => ∀ k, a.locks k = true → b.names k = true → hotK k = true) (hcuts : ∀ t ∈ txs, CutsOk E hotK cuts t) :
    seqExec S b0 txs =
      fissionBatchExec S (sharedLens hotK) Acc.none DeltaAlg.none (cpiFission E hotK cuts) (fun _ => true) (fun _ _ => true) b0 txs :=
  split_fission_batch_sound S _ _ _ _ _ _ (fun _ => True) b0 txs (fun _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
    (hdisj.imp fun h k hw hr => by rw [hot_shared]; exact h k (by rw [← hS.writes]; exact hw) (by rw [← hS.reads]; exact hr))
    fun t ht => cpiFission_spec hS (hcuts t ht)

/-! ## Failures that Phase 1 decides -/

variable (E hotK)

/-- No operation is in pass 1. -/
def Cut.alone (c : Cut) : Bool := (List.range c.cert.tape.ops.size).all fun i => c.lab.getD i 0 != 1

/-- The shared accounts that the transaction names have the form that its shape says. -/
def formsHold (t : CpiTx) (s : Shared hotK) : Bool := (List.range t.n).all fun u => !hotK (t.key u) || t.fitsAt s.bank u

/-- What Phase 1 answers for a digest: the first cut left is of a failure, has no second pass, and the transaction pays its own fee. -/
def decided (d : CpiDigest) : Option (Cut × TSt) :=
  match d.cuts with
  | (c, P) :: _ => if d.own = true ∧ hotK (d.tx.key 0) = false ∧ c.cert.code ≠ 0 ∧ c.alone = true then (c.pass E 1 (fun _ => 0) P.v).map fun R => (c, R) else none
  | [] => none

variable {E hotK}

theorem spass_alone {Ps : Array Prog} {t : FissionTape} {lab : Labels} {M N : Mem} {prev : Nat → UInt64} : ∀ (l : List FissionOp) (i : Nat) (s : TSt),
    (∀ j, i ≤ j → j < i + l.length → lab.getD j 0 ≠ 1) → spass Ps t lab 1 M prev i l s = spass Ps t lab 1 N prev i l s
  | [], _, _, _ => rfl
  | _ :: l, i, s, h => by
    unfold spass
    rw [if_neg (h i (Nat.le_refl _) (by simp)), if_neg (h i (Nat.le_refl _) (by simp))]
    exact spass_alone l (i + 1) _ fun j h1 h2 => h j (by omega) (by simp only [List.length_cons]; omega)

/-- **Such an answer is the answer of Phase 2**, on every shared state in which the accounts have their forms. -/
theorem decided_reduce {d : CpiDigest} {out : Cut × TSt} (h : decided E hotK d = some out) {s : Shared hotK} (hs : formsHold hotK d.tx s = true) :
    reduceOf E hotK s d = .abort out := by
  unfold decided at h
  split at h
  · rename_i c P rest hc
    split at h
    · rename_i hd
      obtain ⟨h1, h2, h3, h4⟩ := hd
      rw [Option.map_eq_some_iff] at h
      obtain ⟨R, hR, rfl⟩ := h
      have hal : ∀ M, c.pass E 1 M P.v = some R := fun M => by
        rw [← hR]
        unfold Cut.alone at h4
        rw [List.all_eq_true] at h4
        exact spass_alone _ _ _ fun j _ hj => by simpa using h4 j (List.mem_range.mpr (by simpa using hj))
      unfold reduceOf
      dsimp only
      unfold formsHold at hs
      rw [if_pos (by rw [h1, hs, h2]; rfl), hc]
      unfold secondPass
      rw [List.findSome?_cons, hal]
      dsimp only [Option.map_some]
      rw [if_neg h3, if_neg (by simp [h2])]
    · cases h
  · cases h

/-- **The batch, with the failures that Phase 1 decides left out of Phase 2.** `v` is a check on the shared accounts that sees to it that they keep their forms; the
engine keeps it as a flag for each class of transactions. -/
theorem certified_cpi_batch_decided_sound {S : Sem CpiTx CpiOutcome} (hS : Runs E S) (b0 : BankState) (txs : List CpiTx)
    (hdisj : txs.Pairwise fun a b => ∀ k, a.locks k = true → b.names k = true → hotK k = true) (hcuts : ∀ t ∈ txs, CutsOk E hotK cuts t)
    (v : Shared hotK → Bool) (dec : CpiDigest → Option (Cut × TSt)) (hdec : ∀ d out, dec d = some out → decided E hotK d = some out ∧ ∀ s, v s = true → formsHold hotK d.tx s = true) :
    seqExec S b0 txs =
      fissionBatchExecDecided S (sharedLens hotK) Acc.none DeltaAlg.none (cpiFission E hotK cuts) (fun _ => true) (fun _ _ => true) b0 v dec txs := by
  rw [fissionBatchExecDecided_eq (h := fun d out h s hs => decided_reduce (hdec d out h).1 ((hdec d out h).2 s hs))]
  exact certified_cpi_batch_fission_sound hS b0 txs hdisj hcuts

end

#trjitt_verify_axioms certified_cpi_batch_fission_sound
#trjitt_verify_axioms certified_cpi_batch_decided_sound

end Trjitt.Decompile.FissionCert
