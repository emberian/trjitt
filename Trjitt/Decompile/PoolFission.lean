import Trjitt.Decompile.AlgebraicFastLane

/-!
# Relational fission: split execution of a batch that contends on one pool

Sealevel serializes transactions that write-lock the same accounts. When every transaction
of a batch swaps against one pool, the whole batch is one serial chain, although almost all
of each transaction (account checks, derivations, its own token accounts) never looks at the
few reserve words the transactions pass to each other.

This file splits a transaction into three phases relative to a shared component of the bank
and proves the split batch equal to sequential execution.

* The contested state is a lens `L : Acc A` (`FastLane.Acc`) onto the hot accounts: the
  pool and vault words a swap reads and updates. Fee collectors are a second lens
  `C : Acc B` with a delta algebra, as in `AlgebraicFastLane`.
* A `Fission` gives, per transaction, `pre` (a digest computed from the batch-start bank),
  `reduce` (a transformer of the shared value alone, returning `fast`, `abort` or
  `fallback_full_vm`) and `post` (the transaction's own accounts, its collector delta and
  its outcome, from the digest's output).
* `fissionBatchExec` is the executor: Phase 1 maps `pre` over the batch, Phase 2 folds
  `reduce` over the digests on the hot accounts (running the transaction itself through
  `S.step` on a fallback), Phase 3 maps `post` and assembles the bank.
* `TxFissionSpec` is what one transaction's triple must satisfy: whenever `reduce` answers
  `fast` or `abort` at a shared value, the transaction executed at any bank with that
  shared value and its own accounts as at the batch start does what the triple says.
  Nothing is asked where `reduce` answers `fallback_full_vm`.
* `split_fission_batch_sound`: for any lock-disciplined semantics, and so for `svm env`
  (`execTx` over `Sbpf.runFuel` on the serialized input), any batch length and any mix of
  the three answers, `fissionBatchExec` returns the bank and the outcomes of `seqExec`.

The executor carries no side condition on the batch. A collector credit that does not
apply (`okB`), and a hot buffer that a fallback left outside the lens's domain (`wfB`), send
the transaction to the full machine.

`regRun` is the register loop of Phase 2 on the shared value alone, and
`phase2_register_stretch` shows a stretch without fallbacks is that loop between one load
and one flush.
-/

namespace Trjitt.Decompile.PoolFission
open Trjitt.Decompile.FastLane

/-- What `reduce` answers for one digest at one shared value. -/
inductive GuardResult (A Out : Type) where
  /-- The certified path: the shared value becomes `s'`. -/
  | fast (s' : A) (out : Out)
  /-- The transaction fails cleanly: the shared value and the collectors are unchanged. -/
  | abort (out : Out)
  /-- The digest does not cover this shared value: run the transaction itself. -/
  | fallback_full_vm
  deriving Repr, DecidableEq

/-- Phase 3 for one transaction: a bank holding its own accounts as it leaves them, its
collector delta and its outcome. -/
structure Post (O Δ : Type) where
  bank : BankState
  fee : Δ
  outcome : O

/-- A three-phase split of the transactions `τ` relative to a shared value `A`. -/
structure Fission (τ O A D Out Δ : Type) where
  pre : τ → BankState → D
  reduce : A → D → GuardResult A Out
  post : τ → BankState → Out → Post O Δ

/-- Two lenses with disjoint accounts commute. -/
theorem Acc.set_comm {A B : Type} (L : Acc A) (C : Acc B)
    (hLC : ∀ k, L.keys k = true → C.keys k = false) (b : BankState) (a : A) (x : B) :
    L.set (C.set b x) a = C.set (L.set b a) x := by
  funext k
  cases hk : L.keys k
  · rw [L.set_frame _ _ _ hk]
    exact C.set_congr _ _ _ k (L.set_frame _ _ _ hk).symm
  · rw [C.set_frame _ _ _ (hLC k hk)]
    exact L.set_congr _ _ _ k (C.set_frame _ _ _ (hLC k hk))

/-- A lens reads its own accounts only. -/
theorem Acc.get_congr {A : Type} (L : Acc A) {q g : BankState}
    (h : ∀ k, L.keys k = true → q k = g k) (hw : L.wf g) : L.get q = L.get g := by
  have hq : L.wf q := L.wf_congr g q (fun k hk => (h k hk).symm) hw
  have e : L.set q (L.get g) = q := by
    funext k
    cases hk : L.keys k
    · exact L.set_frame _ _ _ hk
    · rw [L.set_congr q g _ k (h k hk), L.set_get g hw]
      exact (h k hk).symm
  calc L.get q = L.get (L.set q (L.get g)) := by rw [e]
    _ = L.get g := L.get_set q _ hq

section Exec
variable {τ O A B D Out Δ : Type} (S : Sem τ O) (L : Acc A) (C : Acc B) (alg : DeltaAlg B Δ)
  (F : Fission τ O A D Out Δ) (wfB : BankState → Bool) (okB : B → Δ → Bool)
  (W : BankState → Prop) (bank0 : BankState)

/-- The contested accounts: those of the shared lens and of the collectors. -/
def hot (k : Pubkey) : Bool := L.keys k || C.keys k

/-- The bank a fallback runs on: the hot accounts from the Phase-2 buffer, every other
account as at the batch start. -/
def hotView (g : BankState) : BankState := fun k => if hot L C k then g k else bank0 k

/-- What Phase 2 records for one transaction. A fallback keeps the bank it produced. -/
inductive Slot (O Out : Type) where
  | fast (out : Out)
  | abort (out : Out)
  | full (bank : BankState) (o : O)

/-- The transaction itself, on the hot buffer and its own accounts. -/
def fullVm (g : BankState) (t : τ) : BankState × Slot O Out :=
  ((S.step (hotView L C bank0 g) t).1,
    .full (S.step (hotView L C bank0 g) t).1 (S.step (hotView L C bank0 g) t).2)

/-- One Phase-2 step on the hot buffer `g`. The digest is reduced at the shared value of
`g`; `fast` moves the shared value and credits the collectors, `abort` leaves `g` as it is. -/
def reduceStep (g : BankState) (t : τ) (d : D) : BankState × Slot O Out :=
  if wfB g = true then
    match F.reduce (L.get g) d with
    | .fast s' out =>
      if okB (C.get g) (F.post t bank0 out).fee = true then
        (C.set (L.set g s') (alg.act (C.get g) (F.post t bank0 out).fee), .fast out)
      else fullVm S L C bank0 g t
    | .abort out => (g, .abort out)
    | .fallback_full_vm => fullVm S L C bank0 g t
  else fullVm S L C bank0 g t

/-- Phase 1: every transaction's digest, from the batch-start bank. -/
def phase1 (txs : List τ) : List (τ × D) := txs.map fun t => (t, F.pre t bank0)

/-- Phase 2: the digests in block order on the hot buffer. -/
def phase2 : BankState → List (τ × D) → BankState × List (Slot O Out)
  | g, [] => (g, [])
  | g, td :: rest =>
    ((phase2 (reduceStep S L C alg F wfB okB bank0 g td.1 td.2).1 rest).1,
      (reduceStep S L C alg F wfB okB bank0 g td.1 td.2).2 ::
        (phase2 (reduceStep S L C alg F wfB okB bank0 g td.1 td.2).1 rest).2)

/-- Phase 3 for one transaction: its own accounts and its outcome. -/
def slotPost (t : τ) : Slot O Out → BankState × O
  | .fast out => ((F.post t bank0 out).bank, (F.post t bank0 out).outcome)
  | .abort out => ((F.post t bank0 out).bank, (F.post t bank0 out).outcome)
  | .full b o => (b, o)

/-- Phase 3: every transaction's own accounts and outcome. -/
def phase3 (txs : List τ) (slots : List (Slot O Out)) : List (BankState × O) :=
  List.zipWith (slotPost F bank0) txs slots

/-- An account outside the hot set: from the transaction that write-locks it, else `dflt`. -/
def privAt (txs : List τ) (posts : List (BankState × O)) (dflt : BankState) (k : Pubkey) :
    AccountState :=
  match (txs.zip posts).find? (fun p => S.writes p.1 k) with
  | some p => p.2.1 k
  | none => dflt k

/-- **The split executor.** -/
def fissionBatchExec (txs : List τ) : BankState × List O :=
  (fun k =>
      if hot L C k then
        (phase2 S L C alg F wfB okB bank0 bank0 (phase1 F bank0 txs)).1 k
      else
        privAt S txs
          (phase3 F bank0 txs (phase2 S L C alg F wfB okB bank0 bank0 (phase1 F bank0 txs)).2)
          bank0 k,
    (phase3 F bank0 txs
      (phase2 S L C alg F wfB okB bank0 bank0 (phase1 F bank0 txs)).2).map (·.2))

/-- **What one transaction's triple must satisfy.** `W` is the condition on the hot
accounts under which the digests are valid (the lenses' domains, and whatever else of the
hot accounts the digests took as fixed). At every bank `c` that meets `W` and holds the
transaction's own accounts as the batch start does:

* if `reduce` answers `fast s' out` at the shared value of `c` and the collector credit
  applies, executing the transaction at `c` gives the outcome and the own accounts of
  `post`, the shared value `s'` and the collectors moved by the credit, and changes the hot
  accounts in no other way;
* if it answers `abort out`, executing the transaction at `c` gives the outcome and the own
  accounts of `post` and leaves every hot account as it was.

Nothing is required where `reduce` answers `fallback_full_vm`. -/
structure TxFissionSpec (t : τ) : Prop where
  fast : ∀ (c : BankState) (s' : A) (out : Out),
    (∀ k, hot L C k = false → S.reads t k = true → c k = bank0 k) → W c →
    F.reduce (L.get c) (F.pre t bank0) = .fast s' out →
    alg.ok (C.get c) (F.post t bank0 out).fee →
    (S.step c t).2 = (F.post t bank0 out).outcome ∧
    (∀ k, hot L C k = false → S.writes t k = true →
      (S.step c t).1 k = (F.post t bank0 out).bank k) ∧
    (∀ k, hot L C k = true →
      (S.step c t).1 k =
        C.set (L.set c s') (alg.act (C.get c) (F.post t bank0 out).fee) k)
  abort : ∀ (c : BankState) (out : Out),
    (∀ k, hot L C k = false → S.reads t k = true → c k = bank0 k) → W c →
    F.reduce (L.get c) (F.pre t bank0) = .abort out →
    (S.step c t).2 = (F.post t bank0 out).outcome ∧
    (∀ k, hot L C k = false → S.writes t k = true →
      (S.step c t).1 k = (F.post t bank0 out).bank k) ∧
    (∀ k, hot L C k = true → (S.step c t).1 k = c k)

theorem hot_of_L {k : Pubkey} (h : L.keys k = true) : hot L C k = true := by simp [hot, h]

theorem hot_of_C {k : Pubkey} (h : C.keys k = true) : hot L C k = true := by simp [hot, h]

/-- The sequential bank and the hot buffer run the transaction itself to the same effect. -/
theorem fullVm_sim {q g : BankState} {t : τ}
    (hhot : ∀ k, hot L C k = true → q k = g k)
    (hpriv : ∀ k, hot L C k = false → S.reads t k = true → q k = bank0 k) :
    (S.step q t).2 = (S.step (hotView L C bank0 g) t).2 ∧
    ∀ k, (hot L C k = true ∨ S.reads t k = true) →
      (S.step q t).1 k = (S.step (hotView L C bank0 g) t).1 k := by
  have hview : ∀ k, (hot L C k = true ∨ S.reads t k = true) → q k = hotView L C bank0 g k := by
    intro k hk
    simp only [hotView]
    cases hh : hot L C k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hk with hk | hk
      · rw [hh] at hk; cases hk
      · exact hpriv k hh hk
    · simp only [↓reduceIte]
      exact hhot k hh
  have hag : ∀ k, S.reads t k = true → q k = hotView L C bank0 g k := fun k hr => hview k (.inr hr)
  exact ⟨S.outcome_local q _ t hag, fun k hk => S.post_local q _ t hag k (hview k hk)⟩

/-- One sequential step against one Phase-2 step. -/
theorem reduceStep_sim (hwf : ∀ g, wfB g = true → W g) (hW : ∀ g, W g → L.wf g ∧ C.wf g)
    (hWc : ∀ g q, (∀ k, hot L C k = true → q k = g k) → W g → W q)
    (hok : ∀ a d, okB a d = true → alg.ok a d) {q g : BankState} {t : τ}
    (hhot : ∀ k, hot L C k = true → q k = g k)
    (hpriv : ∀ k, hot L C k = false → S.reads t k = true → q k = bank0 k)
    (hspec : TxFissionSpec S L C alg F W bank0 t) :
    (S.step q t).2 =
      (slotPost F bank0 t (reduceStep S L C alg F wfB okB bank0 g t (F.pre t bank0)).2).2 ∧
    (∀ k, hot L C k = true →
      (S.step q t).1 k = (reduceStep S L C alg F wfB okB bank0 g t (F.pre t bank0)).1 k) ∧
    (∀ k, hot L C k = false → S.writes t k = true →
      (S.step q t).1 k =
        (slotPost F bank0 t (reduceStep S L C alg F wfB okB bank0 g t (F.pre t bank0)).2).1 k) := by
  have hfull := fullVm_sim S L C bank0 hhot hpriv
  have hfullR : (S.step q t).2 = (slotPost F bank0 t (fullVm S L C bank0 g t).2).2 ∧
      (∀ k, hot L C k = true → (S.step q t).1 k = (fullVm (Out := Out) S L C bank0 g t).1 k) ∧
      (∀ k, hot L C k = false → S.writes t k = true →
        (S.step q t).1 k = (slotPost F bank0 t (fullVm S L C bank0 g t).2).1 k) :=
    ⟨hfull.1, fun k hk => hfull.2 k (.inl hk),
      fun k _ hw => hfull.2 k (.inr (S.writes_reads t k hw))⟩
  unfold reduceStep
  cases hw : wfB g with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hfullR
  | true =>
    obtain ⟨hLg, hCg⟩ := hW g (hwf g hw)
    have hWq : W q := hWc g q hhot (hwf g hw)
    have eL : L.get q = L.get g := Acc.get_congr L (fun k hk => hhot k (hot_of_L L C hk)) hLg
    have eC : C.get q = C.get g := Acc.get_congr C (fun k hk => hhot k (hot_of_C L C hk)) hCg
    simp only [↓reduceIte]
    cases hr : F.reduce (L.get g) (F.pre t bank0) with
    | fast s' out =>
      simp only
      cases hk : okB (C.get g) (F.post t bank0 out).fee with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hfullR
      | true =>
        simp only [↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := hspec.fast q s' out hpriv hWq (by rw [eL]; exact hr)
          (by rw [eC]; exact hok _ _ hk)
        refine ⟨h1, fun k hkh => ?_, h2⟩
        rw [h3 k hkh, eC]
        exact C.set_congr _ _ _ k (L.set_congr q g s' k (hhot k hkh))
    | abort out =>
      obtain ⟨h1, h2, h3⟩ := hspec.abort q out hpriv hWq (by rw [eL]; exact hr)
      exact ⟨h1, fun k hk => (h3 k hk).trans (hhot k hk), h2⟩
    | fallback_full_vm => exact hfullR

theorem privAt_congr (txs : List τ) (posts : List (BankState × O)) {d d' : BankState}
    {k : Pubkey} (h : d k = d' k) : privAt S txs posts d k = privAt S txs posts d' k := by
  simp only [privAt]
  cases (txs.zip posts).find? (fun p => S.writes p.1 k) with
  | none => exact h
  | some p => rfl

theorem privAt_none (txs : List τ) (posts : List (BankState × O)) (d : BankState) {k : Pubkey}
    (h : ∀ t ∈ txs, S.writes t k = false) : privAt S txs posts d k = d k := by
  simp only [privAt]
  have : (txs.zip posts).find? (fun p => S.writes p.1 k) = none :=
    List.find?_eq_none.mpr fun p hp => by
      have := h p.1 (List.of_mem_zip hp).1
      simp [this]
  rw [this]

/-- The simulation from any sequential bank `q` and hot buffer `g` that agree on the hot
accounts, where `q` holds the remaining transactions' own accounts as the batch start does. -/
theorem fission_sim (hwf : ∀ g, wfB g = true → W g) (hW : ∀ g, W g → L.wf g ∧ C.wf g)
    (hWc : ∀ g q, (∀ k, hot L C k = true → q k = g k) → W g → W q)
    (hok : ∀ a d, okB a d = true → alg.ok a d) :
    ∀ (txs : List τ) (q g : BankState),
    (∀ k, hot L C k = true → q k = g k) →
    (∀ t ∈ txs, ∀ k, hot L C k = false → S.reads t k = true → q k = bank0 k) →
    txs.Pairwise (fun a b => ∀ k, S.writes a k = true → S.reads b k = true → hot L C k = true) →
    (∀ t ∈ txs, TxFissionSpec S L C alg F W bank0 t) →
    (seqExec S q txs).2 =
      (phase3 F bank0 txs (phase2 S L C alg F wfB okB bank0 g (phase1 F bank0 txs)).2).map (·.2) ∧
    (∀ k, hot L C k = true →
      (seqExec S q txs).1 k = (phase2 S L C alg F wfB okB bank0 g (phase1 F bank0 txs)).1 k) ∧
    (∀ k, hot L C k = false →
      (seqExec S q txs).1 k =
        privAt S txs
          (phase3 F bank0 txs (phase2 S L C alg F wfB okB bank0 g (phase1 F bank0 txs)).2) q k) := by
  intro txs
  induction txs with
  | nil =>
    intro q g hhot _ _ _
    exact ⟨rfl, fun k hk => hhot k hk, fun k _ => rfl⟩
  | cons t ts ih =>
    intro q g hhot hpriv hpw hspec
    obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.mp hpw
    obtain ⟨ho, hh, hp⟩ := reduceStep_sim S L C alg F wfB okB W bank0 hwf hW hWc hok hhot
      (hpriv t (List.mem_cons_self ..)) (hspec t (List.mem_cons_self ..))
    have hpriv' : ∀ t' ∈ ts, ∀ k, hot L C k = false → S.reads t' k = true →
        (S.step q t).1 k = bank0 k := fun t' ht' k hk hr => by
      have hw : S.writes t k = false := by
        cases hw : S.writes t k
        · rfl
        · rw [hpw1 t' ht' k hw hr] at hk; cases hk
      rw [S.frame q t k hw]
      exact hpriv t' (List.mem_cons_of_mem _ ht') k hk hr
    obtain ⟨iho, ihh, ihp⟩ := ih (S.step q t).1
      (reduceStep S L C alg F wfB okB bank0 g t (F.pre t bank0)).1 hh hpriv' hpw2
      (fun t' ht' => hspec t' (List.mem_cons_of_mem _ ht'))
    refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [seqExec, phase1, List.map_cons, phase2, phase3, List.zipWith_cons_cons]
      rw [ho]
      exact congrArg _ iho
    · simp only [seqExec, phase1, List.map_cons, phase2]
      exact ihh k hk
    · simp only [seqExec, phase1, List.map_cons, phase2, phase3, List.zipWith_cons_cons]
      rw [ihp k hk]
      cases hw : S.writes t k
      · simp only [privAt, List.zip_cons_cons, List.find?_cons, hw]
        exact privAt_congr S _ _ (S.frame q t k hw)
      · have hnone : ∀ t' ∈ ts, S.writes t' k = false := fun t' ht' => by
          cases hw' : S.writes t' k
          · rfl
          · rw [hpw1 t' ht' k hw (S.writes_reads t' k hw')] at hk; cases hk
        rw [privAt_none S _ _ _ hnone, hp k hk hw]
        simp only [privAt, List.zip_cons_cons, List.find?_cons, hw]

/-- **Split-phase batch soundness.** If no transaction writes, outside the hot accounts, an
account a later one reads, and every transaction's triple meets `TxFissionSpec`, then the
three-phase executor returns the bank and the outcomes of sequential execution: every hot
account, every transaction's own accounts, every collector and every outcome.

`W` is the validity condition of the digests on the hot accounts. The executor's check
`wfB` establishes it, it gives the lenses' domains, and it looks at the hot accounts only. -/
theorem split_fission_batch_sound (txs : List τ)
    (hwf : ∀ g, wfB g = true → W g) (hW : ∀ g, W g → L.wf g ∧ C.wf g)
    (hWc : ∀ g q, (∀ k, hot L C k = true → q k = g k) → W g → W q)
    (hok : ∀ a d, okB a d = true → alg.ok a d)
    (hdisj : txs.Pairwise fun a b =>
      ∀ k, S.writes a k = true → S.reads b k = true → hot L C k = true)
    (hspec : ∀ t ∈ txs, TxFissionSpec S L C alg F W bank0 t) :
    seqExec S bank0 txs = fissionBatchExec S L C alg F wfB okB bank0 txs := by
  obtain ⟨ho, hh, hp⟩ := fission_sim S L C alg F wfB okB W bank0 hwf hW hWc hok txs bank0 bank0
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) hdisj hspec
  refine Prod.ext (funext fun k => ?_) ho
  simp only [fissionBatchExec]
  cases hk : hot L C k
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hp k hk
  · simp only [↓reduceIte]; exact hh k hk

/-! ## Phases 1 and 3 do not see the other transactions -/

/-- Before a transaction runs, the sequential bank holds its own accounts as the batch
start does. -/
theorem seq_own_accounts (t : τ) : ∀ (before : List τ) (q : BankState),
    (∀ a ∈ before, ∀ k, S.writes a k = true → S.reads t k = true → hot L C k = true) →
    ∀ k, hot L C k = false → S.reads t k = true → (seqExec S q before).1 k = q k := by
  intro before
  induction before with
  | nil => intro q _ k _ _; rfl
  | cons a rest ih =>
    intro q h k hk hr
    have hw : S.writes a k = false := by
      cases hw : S.writes a k
      · rfl
      · rw [h a (List.mem_cons_self ..) k hw hr] at hk; cases hk
    simp only [seqExec]
    rw [ih _ (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) k hk hr, S.frame q a k hw]

/-- `pre` and `post` of `t` read `t`'s own accounts only. -/
structure PhaseLocal (t : τ) : Prop where
  pre : ∀ b b', (∀ k, hot L C k = false → S.reads t k = true → b k = b' k) →
    F.pre t b = F.pre t b'
  post : ∀ b b' out, (∀ k, hot L C k = false → S.reads t k = true → b k = b' k) →
    (F.post t b out).fee = (F.post t b' out).fee ∧
    (F.post t b out).outcome = (F.post t b' out).outcome ∧
    ∀ k, hot L C k = false → S.writes t k = true →
      (F.post t b out).bank k = (F.post t b' out).bank k

/-- **Phase 1 is independent of the pool and of the other transactions.** The digest a
phase-local `pre` computes at the batch start is the digest it computes at the bank the
sequential run has reached when the transaction's turn comes. -/
theorem pre_at_sequential_state (t : τ) (before : List τ) (hloc : PhaseLocal S L C F t)
    (hdisj : ∀ a ∈ before, ∀ k, S.writes a k = true → S.reads t k = true → hot L C k = true) :
    F.pre t (seqExec S bank0 before).1 = F.pre t bank0 :=
  hloc.pre _ _ (seq_own_accounts S L C t before bank0 hdisj)

/-- **Phase 3 is independent of the pool and of the other transactions.** -/
theorem post_at_sequential_state (t : τ) (before : List τ) (out : Out)
    (hloc : PhaseLocal S L C F t)
    (hdisj : ∀ a ∈ before, ∀ k, S.writes a k = true → S.reads t k = true → hot L C k = true) :
    (F.post t (seqExec S bank0 before).1 out).fee = (F.post t bank0 out).fee ∧
    (F.post t (seqExec S bank0 before).1 out).outcome = (F.post t bank0 out).outcome ∧
    ∀ k, hot L C k = false → S.writes t k = true →
      (F.post t (seqExec S bank0 before).1 out).bank k = (F.post t bank0 out).bank k :=
  hloc.post _ _ out (seq_own_accounts S L C t before bank0 hdisj)

end Exec

/-! ## Failures that Phase 1 decides

A transaction that fails over something of its own fails whatever the shared value is. Then its digest is answered before Phase 2, and
all that Phase 2 has to ask is whether the digests are still valid: it does not reduce the digest, and does not run the transaction. -/

section Decided
variable {τ O A B D Out Δ : Type} (S : Sem τ O) (L : Acc A) (C : Acc B) (alg : DeltaAlg B Δ)
  (F : Fission τ O A D Out Δ) (wfB : BankState → Bool) (okB : B → Δ → Bool) (bank0 : BankState)

/-- `dec d` is an answer that Phase 1 has for the digest `d`. It is right for every shared value that is valid (`v`). -/
def Decides (v : A → Bool) (dec : D → Option Out) : Prop :=
  ∀ d out, dec d = some out → ∀ s, v s = true → F.reduce s d = .abort out

/-- Phase 2 where Phase 1 has decided: a decided transaction leaves the hot buffer alone, as long as the buffer is valid. -/
def phase2Decided (v : A → Bool) (dec : D → Option Out) : BankState → List (τ × D) → BankState × List (Slot O Out)
  | g, [] => (g, [])
  | g, td :: rest =>
    match dec td.2, wfB g && v (L.get g) with
    | some out, true => ((phase2Decided v dec g rest).1, .abort out :: (phase2Decided v dec g rest).2)
    | _, _ =>
      ((phase2Decided v dec (reduceStep S L C alg F wfB okB bank0 g td.1 td.2).1 rest).1,
        (reduceStep S L C alg F wfB okB bank0 g td.1 td.2).2 :: (phase2Decided v dec (reduceStep S L C alg F wfB okB bank0 g td.1 td.2).1 rest).2)

/-- **Skipping what Phase 1 has decided changes nothing.** -/
theorem phase2Decided_eq {v : A → Bool} {dec : D → Option Out} (h : Decides F v dec) : ∀ (tds : List (τ × D)) (g : BankState),
    phase2Decided S L C alg F wfB okB bank0 v dec g tds = phase2 S L C alg F wfB okB bank0 g tds := by
  intro tds
  induction tds with
  | nil => intro g; rfl
  | cons td rest ih =>
    intro g
    unfold phase2Decided phase2
    split
    · rename_i out hd hg
      rw [Bool.and_eq_true] at hg
      have e : reduceStep S L C alg F wfB okB bank0 g td.1 td.2 = (g, .abort out) := by
        unfold reduceStep
        simp only [hg.1, ↓reduceIte, h td.2 out hd _ hg.2]
      rw [ih, e]
    · rw [ih]

/-- The split executor with a Phase 2 that skips. -/
def fissionBatchExecDecided (v : A → Bool) (dec : D → Option Out) (txs : List τ) : BankState × List O :=
  (fun k =>
      if hot L C k then (phase2Decided S L C alg F wfB okB bank0 v dec bank0 (phase1 F bank0 txs)).1 k
      else privAt S txs (phase3 F bank0 txs (phase2Decided S L C alg F wfB okB bank0 v dec bank0 (phase1 F bank0 txs)).2) bank0 k,
    (phase3 F bank0 txs (phase2Decided S L C alg F wfB okB bank0 v dec bank0 (phase1 F bank0 txs)).2).map (·.2))

theorem fissionBatchExecDecided_eq {v : A → Bool} {dec : D → Option Out} (h : Decides F v dec) (txs : List τ) :
    fissionBatchExecDecided S L C alg F wfB okB bank0 v dec txs = fissionBatchExec S L C alg F wfB okB bank0 txs := by
  unfold fissionBatchExecDecided fissionBatchExec
  rw [phase2Decided_eq S L C alg F wfB okB bank0 h]

/-- **A decided failure is the failure at its turn.** Whatever the transactions before `t` did to the shared accounts: if the digest is decided and
the buffer valid, then executing `t` gives the outcome that Phase 1 has, and leaves the hot accounts as they were. -/
theorem decided_abort {W : BankState → Prop} {v : A → Bool} {dec : D → Option Out} (h : Decides F v dec) {t : τ} (ht : TxFissionSpec S L C alg F W bank0 t) {out : Out}
    (hd : dec (F.pre t bank0) = some out) {c : BankState} (hpriv : ∀ k, hot L C k = false → S.reads t k = true → c k = bank0 k) (hW : W c) (hv : v (L.get c) = true) :
    (S.step c t).2 = (F.post t bank0 out).outcome ∧ ∀ k, hot L C k = true → (S.step c t).1 k = c k :=
  have := ht.abort c out hpriv hW (h _ _ hd _ hv)
  ⟨this.1, this.2.2⟩

end Decided

/-! ## The register loop -/

/-- Phase 2 on the shared value alone: reduce digests in order until the first fallback.
Each reduced digest yields `(true, out)` for `fast` and `(false, out)` for `abort`. -/
def regRun {A D Out : Type} (reduce : A → D → GuardResult A Out) : A → List D → A × List (Bool × Out)
  | s, [] => (s, [])
  | s, d :: ds =>
    match reduce s d with
    | .fast s' out => ((regRun reduce s' ds).1, (true, out) :: (regRun reduce s' ds).2)
    | .abort out => ((regRun reduce s ds).1, (false, out) :: (regRun reduce s ds).2)
    | .fallback_full_vm => (s, [])

theorem regRun_length_le {A D Out : Type} (reduce : A → D → GuardResult A Out) :
    ∀ (ds : List D) (s : A), (regRun reduce s ds).2.length ≤ ds.length := by
  intro ds
  induction ds with
  | nil => intro s; simp [regRun]
  | cons d ds ih =>
    intro s
    simp only [regRun]
    cases reduce s d with
    | fast s' out => simpa using ih s'
    | abort out => simpa using ih s
    | fallback_full_vm => simp

section Stretch
variable {τ O A B D Out Δ : Type} (S : Sem τ O) (L : Acc A) (C : Acc B) (alg : DeltaAlg B Δ)
  (F : Fission τ O A D Out Δ) (wfB : BankState → Bool) (okB : B → Δ → Bool)
  (bank0 : BankState)

/-- The slot Phase 2 records for a result of the register loop. -/
def slotOf (r : Bool × Out) : Slot O Out := if r.1 then .fast r.2 else .abort r.2

/-- The collector credits of a reduced stretch: one per `fast` result, none per `abort`. -/
def stretchFees : List τ → List (Bool × Out) → List Δ
  | t :: ts, (true, out) :: rs => (F.post t bank0 out).fee :: stretchFees ts rs
  | _ :: ts, (false, _) :: rs => stretchFees ts rs
  | _, _ => []

/-- **Load once, reduce in registers, flush once.** Over a stretch of digests that the
register loop reduces without a fallback, Phase 2 on the hot buffer is the register loop on
the shared value, followed by one write of the final shared value and of the collectors
moved by the stretch's credits. Here the collector credits always apply (`okB`), as for
wrapping `u64` credits, and `wfB` is kept by writes through the two lenses. -/
theorem phase2_register_stretch (hLC : ∀ k, L.keys k = true → C.keys k = false)
    (hwf : ∀ g, wfB g = true → L.wf g ∧ C.wf g) (hok : ∀ a d, okB a d = true)
    (hkeep : ∀ g s x, wfB g = true → wfB (C.set (L.set g s) x) = true) :
    ∀ (tds : List (τ × D)) (g : BankState), wfB g = true →
    (regRun F.reduce (L.get g) (tds.map (·.2))).2.length = tds.length →
    phase2 S L C alg F wfB okB bank0 g tds =
      (C.set (L.set g (regRun F.reduce (L.get g) (tds.map (·.2))).1)
          (foldAct alg (C.get g)
            (stretchFees F bank0 (tds.map (·.1)) (regRun F.reduce (L.get g) (tds.map (·.2))).2)),
        (regRun F.reduce (L.get g) (tds.map (·.2))).2.map slotOf) := by
  intro tds
  induction tds with
  | nil =>
    intro g hg _
    obtain ⟨hLg, hCg⟩ := hwf g hg
    simp only [phase2, List.map_nil, regRun, stretchFees, foldAct]
    rw [L.set_get g hLg, C.set_get g hCg]
  | cons td rest ih =>
    intro g hg hlen
    obtain ⟨hLg, hCg⟩ := hwf g hg
    simp only [List.map_cons, regRun] at hlen ⊢
    simp only [phase2, reduceStep, hg, ↓reduceIte]
    cases hr : F.reduce (L.get g) td.2 with
    | fallback_full_vm => rw [hr] at hlen; simp at hlen
    | abort out =>
      rw [hr] at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ih g hg hlen, stretchFees, List.map_cons, slotOf, Bool.false_eq_true, ↓reduceIte]
    | fast s' out =>
      rw [hr] at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [hok, ↓reduceIte]
      have hCs : C.wf (L.set g s') :=
        C.wf_congr g _ (fun k hk => (L.set_frame g s' k (by
          cases hl : L.keys k
          · rfl
          · rw [hLC k hl] at hk; cases hk)).symm) hCg
      have hLs : L.wf (L.set g s') := L.wf_set g s' hLg
      have hg1 := hkeep g s' (alg.act (C.get g) (F.post td.1 bank0 out).fee) hg
      have eL : L.get (C.set (L.set g s') (alg.act (C.get g) (F.post td.1 bank0 out).fee)) = s' := by
        rw [Acc.get_congr L (fun k hk => C.set_frame _ _ k (hLC k hk)) hLs, L.get_set g s' hLg]
      have eC : C.get (C.set (L.set g s') (alg.act (C.get g) (F.post td.1 bank0 out).fee)) =
          alg.act (C.get g) (F.post td.1 bank0 out).fee := C.get_set _ _ hCs
      have := ih _ hg1 (by rw [eL]; exact hlen)
      rw [eL, eC] at this
      rw [this]
      simp only [stretchFees, foldAct, List.map_cons, slotOf, ↓reduceIte]
      congr 1
      rw [← Acc.set_comm L C hLC, C.set_set _ _ _ hCs, Acc.set_comm L C hLC, L.set_set g _ _ hLg]

end Stretch

/-! ## The digest as a closure over the shared value

A partial evaluator of transactions (one that, where it answers, answers what the semantics
does) induces a fission with no knowledge of the program: the digest of a transaction is
the evaluator applied at the batch-start bank with the shared value left open. -/

section Closure
variable {τ O A : Type} (S : Sem τ O) (L : Acc A)

private theorem ite_pos' {c : Prop} [Decidable c] {α : Sort _} (hc : c) (a b : α) :
    (if c then a else b) = a := by
  simp only [hc, ↓reduceIte]

private theorem ite_neg' {c : Prop} [Decidable c] {α : Sort _} (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  simp only [hc, ↓reduceIte]

/-- The fission of a partial evaluator `ev`. The digest is a function of the shared value
`s`: evaluate the transaction at the batch-start bank with the shared value `s`; if the
result changes the accounts `hotKeys` in the shared value only, answer `fast` with the new
shared value (`abort` when the outcome is a failure and those accounts are unchanged);
otherwise, or where `ev` does not answer, fall back. -/
def closureFission (ev : τ → BankState → Option (BankState × O)) (failed : O → Bool)
    (hotKeys : List Pubkey) :
    Fission τ O A (A → GuardResult A (BankState × O)) (BankState × O) Unit where
  pre t b := fun s =>
    match ev t (L.set b s) with
    | none => .fallback_full_vm
    | some r =>
      if failed r.2 = true then
        if hotKeys.all (fun k => decide (r.1 k = L.set b s k)) = true then .abort r
        else .fallback_full_vm
      else if hotKeys.all (fun k => decide (r.1 k = L.set (L.set b s) (L.get r.1) k)) = true then
        .fast (L.get r.1) r
      else .fallback_full_vm
  reduce s d := d s
  post _ _ out := ⟨out.1, (), out.2⟩

/-- The hot accounts are the batch start's with the shared value moved: what a closure
digest takes as fixed. -/
def OnLens (bank0 g : BankState) : Prop :=
  L.wf g ∧ ∀ k, L.keys k = true → g k = L.set bank0 (L.get g) k

/-- The executor's check of `OnLens` over the accounts `hotKeys`. -/
def onLensB (wfL : BankState → Bool) (hotKeys : List Pubkey) (bank0 g : BankState) : Bool :=
  wfL g && hotKeys.all fun k => decide (g k = L.set bank0 (L.get g) k)

theorem onLensB_sound (wfL : BankState → Bool) (hotKeys : List Pubkey) (bank0 : BankState)
    (hwfL : ∀ g, wfL g = true → L.wf g) (hkeys : ∀ k, L.keys k = true → k ∈ hotKeys)
    (g : BankState) (h : onLensB L wfL hotKeys bank0 g = true) : OnLens L bank0 g := by
  simp only [onLensB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨hwfL g h.1, fun k hk => h.2 k (hkeys k hk)⟩

theorem OnLens.congr {bank0 g q : BankState} (hag : ∀ k, L.keys k = true → q k = g k)
    (h : OnLens L bank0 g) : OnLens L bank0 q := by
  have e : L.get q = L.get g := Acc.get_congr L hag h.1
  exact ⟨L.wf_congr g q (fun k hk => (hag k hk).symm) h.1,
    fun k hk => by rw [hag k hk, e]; exact h.2 k hk⟩

/-- A `fast` step keeps `OnLens`: the executor's check can only fail after a fallback. -/
theorem OnLens.set {bank0 g : BankState} (hwf0 : L.wf bank0) (h : OnLens L bank0 g) (s' : A) :
    OnLens L bank0 (L.set g s') := by
  refine ⟨L.wf_set g s' h.1, fun k hk => ?_⟩
  rw [L.get_set g s' h.1, L.set_congr g _ s' k (h.2 k hk), L.set_set bank0 _ _ hwf0]

/-- **A sound partial evaluator gives a sound triple.** If `ev` answers correctly at the
batch-start bank with any shared value, the closure fission of `ev` meets `TxFissionSpec`,
with no collectors and with `OnLens` as the condition on the hot accounts. -/
theorem closureFission_spec (ev : τ → BankState → Option (BankState × O)) (failed : O → Bool)
    (hotKeys : List Pubkey) (bank0 : BankState)
    (hkeys : ∀ k, L.keys k = true → k ∈ hotKeys) (t : τ)
    (hev : ∀ s r, ev t (L.set bank0 s) = some r → S.step (L.set bank0 s) t = r) :
    TxFissionSpec S L Acc.none DeltaAlg.none (closureFission L ev failed hotKeys)
      (OnLens L bank0) bank0 t := by
  have hhot : ∀ k, hot L Acc.none k = L.keys k := fun k => by simp [hot, Acc.none]
  -- A bank that meets `OnLens` and holds the own accounts of `t` agrees with the batch-start
  -- bank at its shared value on everything `t` reads and on every hot account.
  have hview : ∀ c : BankState,
      (∀ k, hot L Acc.none k = false → S.reads t k = true → c k = bank0 k) → OnLens L bank0 c →
      (∀ k, S.reads t k = true → c k = L.set bank0 (L.get c) k) ∧
      (∀ k, L.keys k = true → c k = L.set bank0 (L.get c) k) := fun c hpriv hc =>
    ⟨fun k hr => by
      cases hk : L.keys k
      · rw [L.set_frame _ _ _ hk]
        exact hpriv k (by rw [hhot, hk]) hr
      · exact hc.2 k hk, hc.2⟩
  constructor
  · intro c s' out hpriv hc hr _
    obtain ⟨hag, hagHot⟩ := hview c hpriv hc
    simp only [closureFission] at hr
    cases he : ev t (L.set bank0 (L.get c)) with
    | none => rw [he] at hr; cases hr
    | some r =>
      rw [he] at hr
      dsimp only at hr
      have hstep := hev _ _ he
      by_cases hf : failed r.2 = true
      · rw [ite_pos' hf] at hr
        by_cases hchk : hotKeys.all (fun k => decide (r.1 k = L.set bank0 (L.get c) k)) = true
        · rw [ite_pos' hchk] at hr; cases hr
        · rw [ite_neg' hchk] at hr; cases hr
      · rw [ite_neg' hf] at hr
        by_cases hchk : hotKeys.all
            (fun k => decide (r.1 k = L.set (L.set bank0 (L.get c)) (L.get r.1) k)) = true
        · rw [ite_pos' hchk] at hr
          cases hr
          simp only [List.all_eq_true, decide_eq_true_eq] at hchk
          refine ⟨?_, fun k hk hw => ?_, fun k hk => ?_⟩
          · rw [S.outcome_local c _ t hag, hstep]; rfl
          · rw [S.post_local c _ t hag k (hag k (S.writes_reads t k hw)), hstep]; rfl
          · have hkL : L.keys k = true := by rw [← hhot]; exact hk
            show (S.step c t).1 k = L.set c (L.get out.1) k
            rw [S.post_local c _ t hag k (hagHot k hkL), hstep, hchk k (hkeys k hkL)]
            exact L.set_congr _ _ _ k (hagHot k hkL).symm
        · rw [ite_neg' hchk] at hr; cases hr
  · intro c out hpriv hc hr
    obtain ⟨hag, hagHot⟩ := hview c hpriv hc
    simp only [closureFission] at hr
    cases he : ev t (L.set bank0 (L.get c)) with
    | none => rw [he] at hr; cases hr
    | some r =>
      rw [he] at hr
      dsimp only at hr
      have hstep := hev _ _ he
      by_cases hf : failed r.2 = true
      · rw [ite_pos' hf] at hr
        by_cases hchk : hotKeys.all (fun k => decide (r.1 k = L.set bank0 (L.get c) k)) = true
        · rw [ite_pos' hchk] at hr
          cases hr
          simp only [List.all_eq_true, decide_eq_true_eq] at hchk
          refine ⟨?_, fun k hk hw => ?_, fun k hk => ?_⟩
          · rw [S.outcome_local c _ t hag, hstep]; rfl
          · rw [S.post_local c _ t hag k (hag k (S.writes_reads t k hw)), hstep]; rfl
          · have hkL : L.keys k = true := by rw [← hhot]; exact hk
            rw [S.post_local c _ t hag k (hagHot k hkL), hstep, hchk k (hkeys k hkL)]
            exact (hagHot k hkL).symm
        · rw [ite_neg' hchk] at hr; cases hr
      · rw [ite_neg' hf] at hr
        by_cases hchk : hotKeys.all
            (fun k => decide (r.1 k = L.set (L.set bank0 (L.get c)) (L.get r.1) k)) = true
        · rw [ite_pos' hchk] at hr; cases hr
        · rw [ite_neg' hchk] at hr; cases hr

/-- **Contract-agnostic split execution.** For any partial evaluator that answers correctly
at the batch-start bank with any shared value, the three-phase executor over its closure
digests returns the bank and the outcomes of sequential execution. -/
theorem closure_fission_batch_sound (ev : τ → BankState → Option (BankState × O))
    (failed : O → Bool) (hotKeys : List Pubkey) (wfL : BankState → Bool) (bank0 : BankState)
    (txs : List τ) (hwfL : ∀ g, wfL g = true → L.wf g)
    (hkeys : ∀ k, L.keys k = true → k ∈ hotKeys)
    (hdisj : txs.Pairwise fun a b =>
      ∀ k, S.writes a k = true → S.reads b k = true → L.keys k = true)
    (hev : ∀ t ∈ txs, ∀ s r, ev t (L.set bank0 s) = some r → S.step (L.set bank0 s) t = r) :
    seqExec S bank0 txs =
      fissionBatchExec S L Acc.none DeltaAlg.none (closureFission L ev failed hotKeys)
        (onLensB L wfL hotKeys bank0) (fun _ _ => true) bank0 txs := by
  have hhot : ∀ k, hot L Acc.none k = L.keys k := fun k => by simp [hot, Acc.none]
  refine split_fission_batch_sound S L Acc.none DeltaAlg.none _ _ _ (OnLens L bank0) bank0 txs
    (onLensB_sound L wfL hotKeys bank0 hwfL hkeys) (fun g h => ⟨h.1, trivial⟩)
    (fun g q hag h => OnLens.congr L (fun k hk => hag k (by rw [hhot]; exact hk)) h)
    (fun _ _ _ => trivial) ?_ (fun t ht => closureFission_spec S L ev failed hotKeys bank0 hkeys t
      (hev t ht))
  exact hdisj.imp fun h k hw hr => by rw [hhot]; exact h k hw hr

end Closure

/-! ## The transaction semantics over `Sbpf.runFuel` -/

/-- **Split-phase batch soundness for `execTx`.** The three-phase executor over the Solana
transaction semantics (`execTx`: fee debit, `Sbpf.runFuel` on the serialized input of each
instruction, account write-back and its checks, rollback on error) returns the bank and
the per-transaction outcomes (status and remaining compute units) of `seqBatchExec`. -/
theorem split_fission_batch_sound_svm {A B D Out Δ : Type} (env : Env) (L : Acc A) (C : Acc B)
    (alg : DeltaAlg B Δ) (F : Fission Tx TxOutcome A D Out Δ) (wfB : BankState → Bool)
    (okB : B → Δ → Bool) (W : BankState → Prop) (bank0 : BankState) (txs : List Tx)
    (hwf : ∀ g, wfB g = true → W g) (hW : ∀ g, W g → L.wf g ∧ C.wf g)
    (hWc : ∀ g q, (∀ k, hot L C k = true → q k = g k) → W g → W q)
    (hok : ∀ a d, okB a d = true → alg.ok a d)
    (hdisj : txs.Pairwise fun a b =>
      ∀ k, a.isWritable k = true → b.reads k = true → hot L C k = true)
    (hspec : ∀ tx ∈ txs, TxFissionSpec (svm env) L C alg F W bank0 tx) :
    seqBatchExec env bank0 txs = fissionBatchExec (svm env) L C alg F wfB okB bank0 txs :=
  split_fission_batch_sound (svm env) L C alg F wfB okB W bank0 txs hwf hW hWc hok hdisj hspec

/-- **Wrapping collectors are one sum.** With `u64` credits modulo `2 ^ 64` (the deployed
SPL Token credit), the collector a fallback-free stretch flushes is its value before the
stretch plus the sum of the stretch's credits: the credits need not be applied in block
order, and Phase 3 may add them in parallel. -/
theorem phase2_stretch_wrapping_sum {τ O A D Out : Type} (S : Sem τ O) (L : Acc A)
    (C : Acc UInt64) (F : Fission τ O A D Out UInt64) (wfB : BankState → Bool)
    (okB : UInt64 → UInt64 → Bool) (bank0 : BankState)
    (hLC : ∀ k, L.keys k = true → C.keys k = false)
    (hwf : ∀ g, wfB g = true → L.wf g ∧ C.wf g) (hok : ∀ a d, okB a d = true)
    (hkeep : ∀ g s x, wfB g = true → wfB (C.set (L.set g s) x) = true)
    (tds : List (τ × D)) (g : BankState) (hg : wfB g = true)
    (hlen : (regRun F.reduce (L.get g) (tds.map (·.2))).2.length = tds.length) :
    phase2 S L C u64Wrap F wfB okB bank0 g tds =
      (C.set (L.set g (regRun F.reduce (L.get g) (tds.map (·.2))).1)
          (C.get g +
            (stretchFees F bank0 (tds.map (·.1))
              (regRun F.reduce (L.get g) (tds.map (·.2))).2).sum),
        (regRun F.reduce (L.get g) (tds.map (·.2))).2.map slotOf) := by
  rw [phase2_register_stretch S L C u64Wrap F wfB okB bank0 hLC hwf hok hkeep tds g hg hlen,
    foldAct_wrap]

#trjitt_verify_axioms Acc.set_comm
#trjitt_verify_axioms Acc.get_congr
#trjitt_verify_axioms reduceStep_sim
#trjitt_verify_axioms fission_sim
#trjitt_verify_axioms split_fission_batch_sound
#trjitt_verify_axioms fissionBatchExecDecided_eq
#trjitt_verify_axioms decided_abort
#trjitt_verify_axioms pre_at_sequential_state
#trjitt_verify_axioms post_at_sequential_state
#trjitt_verify_axioms phase2_register_stretch
#trjitt_verify_axioms phase2_stretch_wrapping_sum
#trjitt_verify_axioms split_fission_batch_sound_svm
#trjitt_verify_axioms OnLens.set
#trjitt_verify_axioms closureFission_spec
#trjitt_verify_axioms closure_fission_batch_sound

end Trjitt.Decompile.PoolFission
