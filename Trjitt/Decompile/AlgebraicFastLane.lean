import Trjitt.MainnetInputs
import Trjitt.AxiomGate

/-!
# Algebraic fast lane: batch execution past account write locks

Sealevel schedules by declared account locks: two transactions that both mark an account
writable never run concurrently. This file defines a bank-level batch semantics over the
reference sBPF interpreter (`Sbpf.runFuel` on the serialized Agave input buffer) and proves
when a batch whose transactions all write-lock the same accounts may still run as
independent lanes.

* `execTx` runs one transaction: fee debit, each instruction through `runFuel`, account
  write-back with the runtime's post-instruction checks, and rollback to the post-fee
  bank on any error.
* `Sem` is the lock discipline `execTx` satisfies (`svm`): a transaction reads only the
  accounts it names and changes only those it write-locks.
* `fastLaneExec` runs lanes on private banks. Before every transaction the shared
  accounts are reset to one snapshot; afterwards only an accumulator delta is kept.
* `fast_lane_sound` equates it with `seqExec`, given that conflicts between lanes are
  confined to the shared accounts, that each lane execution leaves the zero-net accounts
  as it found them, that each lane execution obeys the delta law on the accumulator, and
  that every prefix of the deltas stays in range.

The zero-net hypothesis is a fact about the lane execution itself: an executor checks it
by comparing bytes after each transaction, with no knowledge of the program.
-/

namespace Trjitt.Decompile.FastLane
open Sbpf SvmSyscalls

/-! ## Bank state -/

abbrev Pubkey := ByteArray

structure AccountState where
  lamports : UInt64
  data : ByteArray
  owner : Pubkey
  executable : Bool
  deriving DecidableEq, Inhabited

abbrev BankState := Pubkey → AccountState

def BankState.put (b : BankState) (k : Pubkey) (a : AccountState) : BankState :=
  fun k' => if k' = k then a else b k'

@[simp] theorem BankState.put_self (b : BankState) (k : Pubkey) (a : AccountState) :
    b.put k a k = a := by simp [BankState.put]

theorem BankState.put_other (b : BankState) {k k' : Pubkey} (a : AccountState) (h : k' ≠ k) :
    b.put k a k' = b k' := by simp [BankState.put, h]

/-! ## Lock-disciplined semantics -/

/-- A transaction semantics with declared read and write sets. Every theorem about lanes
is proved from these four laws. -/
structure Sem (τ O : Type) where
  step : BankState → τ → BankState × O
  reads : τ → Pubkey → Bool
  writes : τ → Pubkey → Bool
  writes_reads : ∀ t k, writes t k = true → reads t k = true
  frame : ∀ b t k, writes t k = false → (step b t).1 k = b k
  outcome_local : ∀ b b' t, (∀ k, reads t k = true → b k = b' k) → (step b t).2 = (step b' t).2
  post_local : ∀ b b' t, (∀ k, reads t k = true → b k = b' k) →
    ∀ k, b k = b' k → (step b t).1 k = (step b' t).1 k

/-- Sequential execution in block order: the final bank and one outcome per transaction. -/
def seqExec {τ O : Type} (S : Sem τ O) : BankState → List τ → BankState × List O
  | b, [] => (b, [])
  | b, t :: ts => ((seqExec S (S.step b t).1 ts).1, (S.step b t).2 :: (seqExec S (S.step b t).1 ts).2)

/-! ## Accumulators -/

/-- A component of the bank, held in the accounts `keys`, that lanes update by deltas.
The lens laws are required on well-formed banks only, so that a field at a fixed data
offset qualifies. -/
structure Acc (A : Type) where
  keys : Pubkey → Bool
  wf : BankState → Prop
  get : BankState → A
  set : BankState → A → BankState
  wf_congr : ∀ b b', (∀ k, keys k = true → b k = b' k) → wf b → wf b'
  wf_set : ∀ b a, wf b → wf (set b a)
  set_congr : ∀ b b' a k, b k = b' k → set b a k = set b' a k
  set_frame : ∀ b a k, keys k = false → set b a k = b k
  set_get : ∀ b, wf b → set b (get b) = b
  get_set : ∀ b a, wf b → get (set b a) = a
  set_set : ∀ b a a', wf b → set (set b a) a' = set b a'

/-- No accumulator. -/
def Acc.none : Acc Unit where
  keys _ := false
  wf _ := True
  get _ := ()
  set b _ := b
  wf_congr _ _ _ h := h
  wf_set _ _ h := h
  set_congr _ _ _ _ h := h
  set_frame _ _ _ _ := rfl
  set_get _ _ := rfl
  get_set _ _ _ := rfl
  set_set _ _ _ _ := rfl

/-- How deltas act on accumulator values. `ok a d` says `d` applies at `a`; `diff p q` is
the delta an execution exhibits when it takes the accumulator from `q` to `p`. No laws
are assumed: all content is in `LawAt`. -/
structure DeltaAlg (A Δ : Type) where
  ok : A → Δ → Prop
  act : A → Δ → A
  diff : A → A → Δ

def DeltaAlg.none : DeltaAlg Unit Unit where
  ok _ _ := True
  act _ _ := ()
  diff _ _ := ()

section Lanes
variable {τ O A Δ : Type} (S : Sem τ O) (acc : Acc A) (alg : DeltaAlg A Δ)
  (Z : Pubkey → Bool) (bank0 : BankState) (base : A)

/-- Accounts every lane may write-lock: the zero-net accounts and the accumulator's. -/
def shared (k : Pubkey) : Bool := Z k || acc.keys k

/-- A lane's view: shared accounts from the snapshot, the rest from its private bank. -/
def virt (snap priv : BankState) : BankState :=
  fun k => if shared acc Z k then snap k else priv k

def setLane (L : Nat → BankState) (j : Nat) (b : BankState) : Nat → BankState :=
  fun i => if i = j then b else L i

/-- The bank a lane presents to its next transaction: its private bank with every shared
account reset to the batch-start bank with the accumulator at `base`. -/
def laneView (priv : BankState) : BankState := virt acc Z (acc.set bank0 base) priv

/-- Run a schedule of `(lane, transaction)` pairs. A step reads and writes the private
bank of its own lane only. Each step yields its outcome and its accumulator delta. -/
def laneRun : (Nat → BankState) → List (Nat × τ) → (Nat → BankState) × List (O × Δ)
  | L, [] => (L, [])
  | L, jt :: rest =>
    ((laneRun (setLane L jt.1 (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).1) rest).1,
      ((S.step (laneView acc Z bank0 base (L jt.1)) jt.2).2,
        alg.diff (acc.get (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).1) base) ::
      (laneRun (setLane L jt.1 (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).1) rest).2)

def foldAct (x : A) : List Δ → A
  | [] => x
  | d :: ds => foldAct (alg.act x d) ds

/-- Every delta applies at the accumulator value the sequential run reaches before it. -/
def PrefixOk (x : A) : List Δ → Prop
  | [] => True
  | d :: ds => alg.ok x d ∧ PrefixOk (alg.act x d) ds

/-- Assemble the bank: shared accounts from `final`, any other account from the lane of a
transaction that write-locks it, and untouched accounts from the batch start. -/
def merge (sched : List (Nat × τ)) (final : BankState) (L : Nat → BankState) : BankState :=
  fun k =>
    if shared acc Z k then final k
    else match sched.find? (fun jt => S.writes jt.2 k) with
      | some jt => L jt.1 k
      | none => bank0 k

/-- The fast-lane executor: lanes, then one fold of the deltas, then the merge. -/
def fastLaneExec (sched : List (Nat × τ)) : BankState × List O :=
  (merge S acc Z bank0 sched
      (acc.set bank0 (foldAct alg (acc.get bank0)
        ((laneRun S acc alg Z bank0 base (fun _ => bank0) sched).2.map (·.2))))
      (laneRun S acc alg Z bank0 base (fun _ => bank0) sched).1,
    (laneRun S acc alg Z bank0 base (fun _ => bank0) sched).2.map (·.1))

/-- `P` holds of every lane execution of the schedule, at the bank that execution sees. -/
def LaneHolds (P : BankState → τ → Prop) : (Nat → BankState) → List (Nat × τ) → Prop
  | _, [] => True
  | L, jt :: rest =>
    P (laneView acc Z bank0 base (L jt.1)) jt.2 ∧
    LaneHolds P (setLane L jt.1 (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).1) rest

/-- The execution of `t` at `c` returns every zero-net account to its value in `c`. -/
def ZeroNetAt (c : BankState) (t : τ) : Prop :=
  ∀ z, Z z = true → acc.keys z = false → (S.step c t).1 z = c z

/-- The delta law at a lane execution. With `d` the delta it exhibits from `base`: the
accumulator accounts change in the accumulator component only, and started from any
accumulator value at which `d` applies, the same execution results with the accumulator
moved by `d`. -/
def LawAt (c : BankState) (t : τ) : Prop :=
  (∀ k, acc.keys k = true →
    (S.step c t).1 k =
      acc.set c (alg.act base (alg.diff (acc.get (S.step c t).1) base)) k) ∧
  (∀ a, alg.ok a (alg.diff (acc.get (S.step c t).1) base) →
    S.step (acc.set c a) t =
      (acc.set (S.step c t).1 (alg.act a (alg.diff (acc.get (S.step c t).1) base)),
        (S.step c t).2))

/-- Transactions in different lanes conflict on shared accounts only. -/
def LaneDisjoint (sched : List (Nat × τ)) : Prop :=
  ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 →
    ∀ k, S.writes jt.2 k = true → S.reads jt'.2 k = true → shared acc Z k = true

/-- The simulation invariant between the sequential bank `g`, the lanes `L` and the
accumulator value `x`, for the whole schedule `full`. -/
structure Inv (full : List (Nat × τ)) (g : BankState) (L : Nat → BankState) (x : A) : Prop where
  onShared : ∀ k, shared acc Z k = true → g k = acc.set bank0 x k
  onLane : ∀ k, shared acc Z k = false → ∀ jt ∈ full, S.reads jt.2 k = true → g k = L jt.1 k
  onIdle : ∀ k, shared acc Z k = false → (∀ jt ∈ full, S.writes jt.2 k = false) → g k = bank0 k

theorem laneView_shared {priv : BankState} {k : Pubkey} (h : shared acc Z k = true) :
    laneView acc Z bank0 base priv k = acc.set bank0 base k := by
  simp [laneView, virt, h]

theorem laneView_private {priv : BankState} {k : Pubkey} (h : shared acc Z k = false) :
    laneView acc Z bank0 base priv k = priv k := by
  simp [laneView, virt, h]

theorem keys_shared {k : Pubkey} (h : acc.keys k = true) : shared acc Z k = true := by
  simp [shared, h]

theorem not_keys_of_not_shared {k : Pubkey} (h : shared acc Z k = false) : acc.keys k = false := by
  cases hk : acc.keys k
  · rfl
  · rw [keys_shared acc Z hk] at h; cases h

/-- On a shared account, a lane view with the accumulator at `x` is the batch-start bank
with the accumulator at `x`. -/
theorem set_laneView_shared (hwf : acc.wf bank0) {priv : BankState} {k : Pubkey} (x : A)
    (h : shared acc Z k = true) :
    acc.set (laneView acc Z bank0 base priv) x k = acc.set bank0 x k := by
  rw [acc.set_congr _ (acc.set bank0 base) x k (laneView_shared acc Z bank0 base h),
    acc.set_set _ _ _ hwf]

theorem laneView_wf (hwf : acc.wf bank0) (priv : BankState) :
    acc.wf (laneView acc Z bank0 base priv) :=
  acc.wf_congr (acc.set bank0 base) _
    (fun _ hk => (laneView_shared acc Z bank0 base (keys_shared acc Z hk)).symm)
    (acc.wf_set _ _ hwf)

/-- One sequential step against one lane step. -/
theorem inv_step {full : List (Nat × τ)} (hwf : acc.wf bank0)
    (hdisj : LaneDisjoint S acc Z full) {g : BankState} {L : Nat → BankState} {x : A}
    {jt : Nat × τ} (hmem : jt ∈ full) (inv : Inv S acc Z bank0 full g L x)
    (hz : ZeroNetAt S acc Z (laneView acc Z bank0 base (L jt.1)) jt.2)
    (hl : LawAt S acc alg base (laneView acc Z bank0 base (L jt.1)) jt.2)
    (hok : alg.ok x (alg.diff
      (acc.get (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).1) base)) :
    (S.step g jt.2).2 = (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).2 ∧
    Inv S acc Z bank0 full (S.step g jt.2).1
      (setLane L jt.1 (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).1)
      (alg.act x (alg.diff
        (acc.get (S.step (laneView acc Z bank0 base (L jt.1)) jt.2).1) base)) := by
  obtain ⟨j, t⟩ := jt
  simp only [LawAt] at hz hl hok ⊢
  generalize hc : laneView acc Z bank0 base (L j) = c at hz hl hok ⊢
  generalize hd : alg.diff (acc.get (S.step c t).1) base = d at hl hok ⊢
  obtain ⟨hkeys, hlaw⟩ := hl
  have hwc : acc.wf c := hc ▸ laneView_wf acc Z bank0 base hwf (L j)
  -- The sequential bank is the lane view with the accumulator at `x`, on every shared
  -- account and on everything this lane reads.
  have hshared : ∀ k, shared acc Z k = true → g k = acc.set c x k := fun k hk => by
    rw [inv.onShared k hk, ← hc, set_laneView_shared acc Z bank0 base hwf x hk]
  have hpriv : ∀ k, shared acc Z k = false → g k = L j k → g k = acc.set c x k := fun k hk e => by
    rw [acc.set_frame _ _ _ (not_keys_of_not_shared acc Z hk), ← hc,
      laneView_private acc Z bank0 base hk, e]
  have hagree : ∀ k, S.reads t k = true → g k = acc.set c x k := fun k hr => by
    cases hk : shared acc Z k
    · exact hpriv k hk (inv.onLane k hk (j, t) hmem hr)
    · exact hshared k hk
  have hstep := hlaw x hok
  have hpost : ∀ k, g k = acc.set c x k →
      (S.step g t).1 k = acc.set (S.step c t).1 (alg.act x d) k := fun k e => by
    rw [S.post_local g (acc.set c x) t hagree k e, hstep]
  refine ⟨by rw [S.outcome_local g (acc.set c x) t hagree, hstep], ⟨fun k hk => ?_, fun k hk jt' hm hr => ?_, fun k hk hw => ?_⟩⟩
  · rw [hpost k (hshared k hk)]
    cases hak : acc.keys k
    · have hzk : Z k = true := by simpa [shared, hak] using hk
      rw [acc.set_frame _ _ _ hak, acc.set_frame _ _ _ hak, hz k hzk hak, ← hc,
        laneView_shared acc Z bank0 base hk, acc.set_frame _ _ _ hak]
    · rw [acc.set_congr _ _ _ k (hkeys k hak), acc.set_set _ _ _ hwc, ← hc,
        set_laneView_shared acc Z bank0 base hwf _ hk]
  · by_cases hj : jt'.1 = j
    · have e : g k = L j k := hj ▸ inv.onLane k hk jt' hm hr
      rw [hpost k (hpriv k hk e), acc.set_frame _ _ _ (not_keys_of_not_shared acc Z hk)]
      simp [setLane, hj]
    · have hw : S.writes t k = false := by
        cases hw : S.writes t k
        · rfl
        · have := hdisj (j, t) hmem jt' hm (fun e => hj e.symm) k hw hr
          rw [hk] at this; cases this
      rw [S.frame g t k hw, inv.onLane k hk jt' hm hr]
      simp [setLane, hj]
  · rw [S.frame g t k (hw (j, t) hmem), inv.onIdle k hk hw]

/-- The simulation over any suffix of the schedule. -/
theorem sim {full : List (Nat × τ)} (hwf : acc.wf bank0) (hdisj : LaneDisjoint S acc Z full) :
    ∀ (rest : List (Nat × τ)), (∀ jt ∈ rest, jt ∈ full) →
    ∀ (g : BankState) (L : Nat → BankState) (x : A), Inv S acc Z bank0 full g L x →
    LaneHolds S acc Z bank0 base (ZeroNetAt S acc Z) L rest →
    LaneHolds S acc Z bank0 base (LawAt S acc alg base) L rest →
    PrefixOk alg x ((laneRun S acc alg Z bank0 base L rest).2.map (·.2)) →
    (seqExec S g (rest.map (·.2))).2 = (laneRun S acc alg Z bank0 base L rest).2.map (·.1) ∧
    Inv S acc Z bank0 full (seqExec S g (rest.map (·.2))).1
      (laneRun S acc alg Z bank0 base L rest).1
      (foldAct alg x ((laneRun S acc alg Z bank0 base L rest).2.map (·.2))) := by
  intro rest
  induction rest with
  | nil => intro _ g L x inv _ _ _; exact ⟨rfl, inv⟩
  | cons jt rest ih =>
    intro hsub g L x inv hz hl hp
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨hl1, hl2⟩ := hl
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨ho, inv'⟩ := inv_step S acc alg Z bank0 base hwf hdisj
      (hsub jt (List.mem_cons_self ..)) inv hz1 hl1 hp1
    obtain ⟨hos, invs⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) _ _ _ inv' hz2 hl2 hp2
    exact ⟨by simp only [List.map_cons, seqExec, laneRun]; rw [ho, hos], invs⟩

/-- **Fast-lane soundness.** If lanes conflict on shared accounts only, every lane
execution leaves the zero-net accounts as it found them and obeys the delta law, and each
delta applies at the accumulator value before it, then the lanes produce the sequential
bank and the sequential outcomes. -/
theorem fast_lane_sound (sched : List (Nat × τ)) (hwf : acc.wf bank0)
    (hdisj : LaneDisjoint S acc Z sched)
    (hzero : LaneHolds S acc Z bank0 base (ZeroNetAt S acc Z) (fun _ => bank0) sched)
    (hlaw : LaneHolds S acc Z bank0 base (LawAt S acc alg base) (fun _ => bank0) sched)
    (hprefix : PrefixOk alg (acc.get bank0)
      ((laneRun S acc alg Z bank0 base (fun _ => bank0) sched).2.map (·.2))) :
    seqExec S bank0 (sched.map (·.2)) = fastLaneExec S acc alg Z bank0 base sched := by
  have inv0 : Inv S acc Z bank0 sched bank0 (fun _ => bank0) (acc.get bank0) :=
    ⟨fun k _ => by rw [acc.set_get _ hwf], fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨ho, inv⟩ := sim S acc alg Z bank0 base hwf hdisj sched (fun _ h => h) _ _ _ inv0
    hzero hlaw hprefix
  refine Prod.ext (funext fun k => ?_) ho
  simp only [fastLaneExec, merge]
  cases hk : shared acc Z k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hf : sched.find? (fun jt => S.writes jt.2 k) with
    | none =>
      exact inv.onIdle k hk fun jt hm => by
        have := List.find?_eq_none.mp hf jt hm
        simpa using this
    | some jt =>
      exact inv.onLane k hk jt (List.mem_of_find?_eq_some hf)
        (S.writes_reads _ _ (by simpa using List.find?_some hf))
  · simpa using inv.onShared k hk

/-- A lane's private bank is determined by its own transactions: the lanes of
`fastLaneExec` are independent computations. -/
theorem laneRun_lane (j : Nat) :
    ∀ (sched : List (Nat × τ)) (L : Nat → BankState),
    (laneRun S acc alg Z bank0 base L sched).1 j =
      (laneRun S acc alg Z bank0 base L (sched.filter (fun jt => jt.1 = j))).1 j := by
  intro sched
  induction sched with
  | nil => intro L; rfl
  | cons jt rest ih =>
    intro L
    by_cases hj : jt.1 = j
    · simp only [List.filter_cons, hj, decide_true, ↓reduceIte, laneRun]
      rw [ih]
    · simp only [List.filter_cons, hj, decide_false, Bool.false_eq_true, ↓reduceIte, laneRun]
      rw [ih]
      -- A step of another lane leaves lane `j` as it was, and the filtered run reads lane `j` only.
      suffices h : ∀ (r : List (Nat × τ)) (L₁ L₂ : Nat → BankState), (∀ q ∈ r, q.1 = j) →
          L₁ j = L₂ j →
          (laneRun S acc alg Z bank0 base L₁ r).1 j = (laneRun S acc alg Z bank0 base L₂ r).1 j by
        exact h _ _ _ (fun q hq => by simpa using (List.mem_filter.mp hq).2)
          (by simp [setLane, Ne.symm hj])
      intro r
      induction r with
      | nil => intro L₁ L₂ _ e; exact e
      | cons q r ihr =>
        intro L₁ L₂ hall e
        have hq : q.1 = j := hall q (List.mem_cons_self ..)
        simp only [laneRun]
        refine ihr _ _ (fun q' hq' => hall q' (List.mem_cons_of_mem _ hq')) ?_
        simp [setLane, hq, e]

end Lanes

/-! ## The transaction semantics over `Sbpf.runFuel` -/

/-- A deployed program: its verified text, the image that supplies read-only data, and
the syscall handler it runs with. Cross-program invocation is a syscall, so a callee's
effects reach the bank only through the caller's serialized accounts. -/
structure Program where
  loaded : LoadedElf
  prog : VerifiedProgram
  sys : SyscallHandler

/-- The program table is fixed for the batch. `fuel` bounds interpreter steps per instruction. -/
structure Env where
  programs : Pubkey → Option Program
  fuel : Nat

structure Instruction where
  programId : Pubkey
  accounts : List Pubkey
  data : ByteArray

structure Tx where
  feePayer : Pubkey
  fee : UInt64
  cuLimit : Int64
  signers : List Pubkey
  writable : List Pubkey
  instrs : List Instruction

/-- The write locks: the fee payer and the accounts the message marks writable. -/
def Tx.isWritable (tx : Tx) (k : Pubkey) : Bool :=
  decide (k = tx.feePayer) || decide (k ∈ tx.writable)

/-- The accounts some instruction names. -/
def Tx.named (tx : Tx) (k : Pubkey) : Bool :=
  tx.instrs.any fun ix => decide (k ∈ ix.accounts)

/-- The read locks, which include the write locks. -/
def Tx.reads (tx : Tx) (k : Pubkey) : Bool := tx.isWritable k || tx.named k

inductive IxError where
  | unknownProgram
  | vm (code : ExitCode)
  | program (r0 : UInt64)
  | badRealloc
  | readonlyModified
  | ownerViolation
  | unbalanced
  deriving DecidableEq

inductive TxOutcome where
  /-- The fee payer cannot pay. The bank is unchanged. -/
  | rejected
  /-- An instruction failed. The fee is charged and every other effect is rolled back. -/
  | failed (ix : Nat) (err : IxError)
  | ok (cuLeft : Int64)
  deriving DecidableEq

def toInput (tx : Tx) (ka : Pubkey × AccountState) : SolanaAccountInput :=
  { key := ka.1, owner := ka.2.owner, lamports := ka.2.lamports, data := ka.2.data,
    isSigner := decide (ka.1 ∈ tx.signers), isWritable := tx.isWritable ka.1,
    executable := ka.2.executable }

/-- The first occurrence of each account with the offset of its record in the serialized
input, following `serializeSolanaInput`: a repeated account takes eight bytes. -/
def firsts : List (Pubkey × AccountState) → List Pubkey → Nat →
    List (Pubkey × AccountState × Nat)
  | [], _, _ => []
  | ka :: rest, seen, cur =>
    if ka.1 ∈ seen then firsts rest seen (cur + 8)
    else (ka.1, ka.2, cur) :: firsts rest (ka.1 :: seen) (rentOffset cur ka.2.data.size 10240 + 8)

/-- Read an account back from its record. The data may have been resized within the
serializer's growth allowance. -/
def readAccount (out : ByteArray) (h : Nat) (pre : AccountState) : Option AccountState :=
  if (readU64LE out (h + 80)).toNat ≤ pre.data.size + 10240 then
    some { lamports := readU64LE out (h + 72)
           data := out.extract (h + 88) (h + 88 + (readU64LE out (h + 80)).toNat)
           owner := out.extract (h + 40) (h + 72)
           executable := pre.executable }
  else none

/-- Post-instruction checks on one account: an account that is not write-locked is
unchanged, and only the owning program changes data or owner, or debits lamports. -/
def checkAccount (pid : Pubkey) (writable : Bool) (pre post : AccountState) : Option IxError :=
  if writable = false ∧ post ≠ pre then some .readonlyModified
  else if pre.owner ≠ pid ∧
      (post.data ≠ pre.data ∨ post.owner ≠ pre.owner ∨ post.lamports < pre.lamports) then
    some .ownerViolation
  else none

def collect (tx : Tx) (pid : Pubkey) (out : ByteArray) :
    List (Pubkey × AccountState × Nat) → Except IxError (List (Pubkey × AccountState))
  | [] => .ok []
  | x :: rest =>
    match readAccount out x.2.2 x.2.1 with
    | none => .error .badRealloc
    | some post =>
      match checkAccount pid (tx.isWritable x.1) x.2.1 post with
      | some e => .error e
      | none =>
        match collect tx pid out rest with
        | .error e => .error e
        | .ok ps => .ok ((x.1, post) :: ps)

def lamportSum (l : List AccountState) : Nat := l.foldl (fun s a => s + a.lamports.toNat) 0

/-- One instruction on the accounts it names: serialize, run the interpreter from the
program entry with `r1` at the input and `r2` at the instruction data, require a clean
exit with `r0 = 0`, then read the accounts back and check that lamports balance. -/
def runInstr (env : Env) (tx : Tx) (cu : Int64) (ix : Instruction)
    (accs : List (Pubkey × AccountState)) :
    Except IxError (List (Pubkey × AccountState) × Int64) :=
  match env.programs ix.programId with
  | none => .error .unknownProgram
  | some P =>
    match runFuel P.prog P.sys env.fuel
        (MainnetBench.scenarioVm P.loaded P.prog
          (serializeSolanaInput ix.programId (accs.toArray.map (toInput tx)) ix.data).1 cu
          (serializeSolanaInput ix.programId (accs.toArray.map (toInput tx)) ix.data).2) with
    | .cont _ => .error (.vm .outOfCompute)
    | .halt code st =>
      if code = .ok then
        if st.getReg 0 = 0 then
          match collect tx ix.programId st.mem.input.data (firsts accs [] 8) with
          | .error e => .error e
          | .ok posts =>
            if lamportSum (posts.map (·.2)) = lamportSum ((firsts accs [] 8).map (·.2.1)) then
              .ok (posts, st.cu)
            else .error .unbalanced
        else .error (.program (st.getReg 0))
      else .error (.vm code)

/-- Store the accounts an instruction returned. Only write-locked accounts are stored. -/
def writeBack (tx : Tx) : BankState → List (Pubkey × AccountState) → BankState
  | b, [] => b
  | b, ka :: rest => writeBack tx (if tx.isWritable ka.1 then b.put ka.1 ka.2 else b) rest

def execInstr (env : Env) (tx : Tx) (b : BankState) (cu : Int64) (ix : Instruction) :
    Except IxError (BankState × Int64) :=
  match runInstr env tx cu ix (ix.accounts.map fun k => (k, b k)) with
  | .error e => .error e
  | .ok r => .ok (writeBack tx b r.1, r.2)

/-- The instructions in order on one compute budget. The index of a failing instruction
is reported. -/
def execInstrs (env : Env) (tx : Tx) :
    BankState → Int64 → Nat → List Instruction → Except (Nat × IxError) (BankState × Int64)
  | b, cu, _, [] => .ok (b, cu)
  | b, cu, i, ix :: rest =>
    match execInstr env tx b cu ix with
    | .error e => .error (i, e)
    | .ok r => execInstrs env tx r.1 r.2 (i + 1) rest

def debit (b : BankState) (k : Pubkey) (fee : UInt64) : BankState :=
  b.put k { b k with lamports := (b k).lamports - fee }

/-- One transaction. -/
def execTx (env : Env) (b : BankState) (tx : Tx) : BankState × TxOutcome :=
  if (b tx.feePayer).lamports < tx.fee then (b, .rejected)
  else
    match execInstrs env tx (debit b tx.feePayer tx.fee) tx.cuLimit 0 tx.instrs with
    | .error e => (debit b tx.feePayer tx.fee, .failed e.1 e.2)
    | .ok r => (r.1, .ok r.2)

/-! ### The lock discipline of `execTx` -/

theorem writeBack_congr (tx : Tx) : ∀ (posts : List (Pubkey × AccountState)) (b b' : BankState)
    (k : Pubkey), b k = b' k → writeBack tx b posts k = writeBack tx b' posts k := by
  intro posts
  induction posts with
  | nil => intro b b' k h; exact h
  | cons ka rest ih =>
    intro b b' k h
    simp only [writeBack]
    apply ih
    split
    · simp only [BankState.put]; split <;> simp [h]
    · exact h

theorem writeBack_readonly (tx : Tx) : ∀ (posts : List (Pubkey × AccountState)) (b : BankState)
    (k : Pubkey), tx.isWritable k = false → writeBack tx b posts k = b k := by
  intro posts
  induction posts with
  | nil => intro b k _; rfl
  | cons ka rest ih =>
    intro b k h
    simp only [writeBack]
    rw [ih _ k h]
    split
    · rename_i hw
      exact BankState.put_other b _ (fun e => by rw [e, hw] at h; cases h)
    · rfl

theorem writeBack_unnamed (tx : Tx) : ∀ (posts : List (Pubkey × AccountState)) (b : BankState)
    (k : Pubkey), (∀ p ∈ posts, p.1 ≠ k) → writeBack tx b posts k = b k := by
  intro posts
  induction posts with
  | nil => intro b k _; rfl
  | cons ka rest ih =>
    intro b k h
    simp only [writeBack]
    rw [ih _ k (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    split
    · exact BankState.put_other b _ (fun e => h ka (List.mem_cons_self ..) e.symm)
    · rfl

theorem firsts_keys : ∀ (accs : List (Pubkey × AccountState)) (seen : List Pubkey) (cur : Nat),
    ∀ x ∈ firsts accs seen cur, ∃ ka ∈ accs, ka.1 = x.1 := by
  intro accs
  induction accs with
  | nil => intro _ _ x hx; cases hx
  | cons ka rest ih =>
    intro seen cur x hx
    simp only [firsts] at hx
    split at hx
    · obtain ⟨q, hq, e⟩ := ih _ _ x hx
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨ka, List.mem_cons_self .., rfl⟩
      · obtain ⟨q, hq, e⟩ := ih _ _ x hx
        exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem collect_keys (tx : Tx) (pid : Pubkey) (out : ByteArray) :
    ∀ (fs : List (Pubkey × AccountState × Nat)) (ps : List (Pubkey × AccountState)),
    collect tx pid out fs = .ok ps → ∀ p ∈ ps, ∃ x ∈ fs, x.1 = p.1 := by
  intro fs
  induction fs with
  | nil => intro ps h p hp; simp only [collect] at h; cases h; cases hp
  | cons x rest ih =>
    intro ps h p hp
    simp only [collect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i ps' hps'
          cases h
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨x, List.mem_cons_self .., rfl⟩
          · obtain ⟨y, hy, e⟩ := ih ps' hps' p hp
            exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- An instruction returns accounts it was given. -/
theorem runInstr_keys {env : Env} {tx : Tx} {cu : Int64} {ix : Instruction}
    {accs : List (Pubkey × AccountState)} {r : List (Pubkey × AccountState) × Int64}
    (h : runInstr env tx cu ix accs = .ok r) : ∀ p ∈ r.1, ∃ ka ∈ accs, ka.1 = p.1 := by
  intro p hp
  unfold runInstr at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · cases h
          · rename_i posts hposts
            split at h
            · cases h
              obtain ⟨x, hx, e⟩ := collect_keys _ _ _ _ _ hposts p hp
              obtain ⟨ka, hka, e'⟩ := firsts_keys _ _ _ x hx
              exact ⟨ka, hka, e'.trans e⟩
            · cases h
        · cases h
      · cases h

/-- An instruction changes only write-locked accounts that it names. -/
theorem execInstr_frame {env : Env} {tx : Tx} {b : BankState} {cu : Int64} {ix : Instruction}
    {r : BankState × Int64} (h : execInstr env tx b cu ix = .ok r) (k : Pubkey)
    (hk : tx.isWritable k = false ∨ k ∉ ix.accounts) : r.1 k = b k := by
  unfold execInstr at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    rcases hk with hk | hk
    · exact writeBack_readonly tx _ b k hk
    · refine writeBack_unnamed tx _ b k fun p hp e => ?_
      obtain ⟨ka, hka, e'⟩ := runInstr_keys hq p hp
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hka
      exact hk (by rw [← e, ← e']; exact hk')

theorem execInstrs_frame {env : Env} {tx : Tx} : ∀ (instrs : List Instruction) (b : BankState)
    (cu : Int64) (i : Nat) (r : BankState × Int64),
    execInstrs env tx b cu i instrs = .ok r →
    ∀ k, (tx.isWritable k = false ∨ ∀ ix ∈ instrs, k ∉ ix.accounts) → r.1 k = b k := by
  intro instrs
  induction instrs with
  | nil => intro b cu i r h k _; simp only [execInstrs] at h; cases h; rfl
  | cons ix rest ih =>
    intro b cu i r h k hk
    simp only [execInstrs] at h
    split at h
    · cases h
    · rename_i q hq
      rw [ih _ _ _ _ h k (hk.imp id fun a ix' hix' => a ix' (List.mem_cons_of_mem _ hix')),
        execInstr_frame hq k (hk.imp id fun a => a ix (List.mem_cons_self ..))]

/-- Two banks that agree on every account the instructions name give the same error, or
the same remaining budget and banks that agree wherever the starting banks did. -/
theorem execInstrs_local {env : Env} {tx : Tx} : ∀ (instrs : List Instruction)
    (b b' : BankState) (cu : Int64) (i : Nat),
    (∀ ix ∈ instrs, ∀ k ∈ ix.accounts, b k = b' k) →
    (∃ e, execInstrs env tx b cu i instrs = .error e ∧
      execInstrs env tx b' cu i instrs = .error e) ∨
    (∃ r r', execInstrs env tx b cu i instrs = .ok r ∧
      execInstrs env tx b' cu i instrs = .ok r' ∧ r.2 = r'.2 ∧
      ∀ k, b k = b' k → r.1 k = r'.1 k) := by
  intro instrs
  induction instrs with
  | nil => intro b b' cu i _; exact .inr ⟨(b, cu), (b', cu), rfl, rfl, rfl, fun _ h => h⟩
  | cons ix rest ih =>
    intro b b' cu i hag
    have haccs : (ix.accounts.map fun k => (k, b k)) = ix.accounts.map fun k => (k, b' k) :=
      List.map_congr_left fun k hk => by rw [hag ix (List.mem_cons_self ..) k hk]
    simp only [execInstrs, execInstr, haccs]
    cases hr : runInstr env tx cu ix (ix.accounts.map fun k => (k, b' k)) with
    | error e => exact .inl ⟨(i, e), rfl, rfl⟩
    | ok q =>
      simp only
      have hstep : ∀ k, b k = b' k → writeBack tx b q.1 k = writeBack tx b' q.1 k :=
        fun k h => writeBack_congr tx q.1 b b' k h
      rcases ih (writeBack tx b q.1) (writeBack tx b' q.1) q.2 (i + 1)
          (fun ix' hix' k hk => hstep k (hag ix' (List.mem_cons_of_mem _ hix') k hk)) with
        ⟨e, h1, h2⟩ | ⟨r, r', h1, h2, hcu, hpt⟩
      · exact .inl ⟨e, h1, h2⟩
      · exact .inr ⟨r, r', h1, h2, hcu, fun k h => hpt k (hstep k h)⟩

theorem debit_congr {b b' : BankState} (p : Pubkey) (fee : UInt64) {k : Pubkey}
    (h : b k = b' k) : debit b p fee k = debit b' p fee k := by
  simp only [debit, BankState.put]
  split
  · rename_i e; subst e; rw [h]
  · exact h

theorem Tx.reads_feePayer (tx : Tx) : tx.reads tx.feePayer = true := by
  simp [Tx.reads, Tx.isWritable]

theorem Tx.reads_named (tx : Tx) {ix : Instruction} (hix : ix ∈ tx.instrs) {k : Pubkey}
    (hk : k ∈ ix.accounts) : tx.reads k = true := by
  simp only [Tx.reads, Tx.named, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact .inr ⟨ix, hix, hk⟩

theorem execTx_frame (env : Env) (b : BankState) (tx : Tx) (k : Pubkey)
    (hk : tx.isWritable k = false) : (execTx env b tx).1 k = b k := by
  have hne : k ≠ tx.feePayer := fun e => by simp [Tx.isWritable, e] at hk
  have hd : debit b tx.feePayer tx.fee k = b k := BankState.put_other b _ hne
  unfold execTx
  split
  · rfl
  · split
    · exact hd
    · rename_i r hr
      exact (execInstrs_frame _ _ _ _ _ hr k (.inl hk)).trans hd

theorem execTx_local (env : Env) (b b' : BankState) (tx : Tx)
    (hag : ∀ k, tx.reads k = true → b k = b' k) :
    (execTx env b tx).2 = (execTx env b' tx).2 ∧
    ∀ k, b k = b' k → (execTx env b tx).1 k = (execTx env b' tx).1 k := by
  have hfp : b tx.feePayer = b' tx.feePayer := hag _ tx.reads_feePayer
  unfold execTx
  rw [hfp]
  split
  · exact ⟨rfl, fun _ h => h⟩
  · rcases execInstrs_local (env := env) (tx := tx) tx.instrs (debit b tx.feePayer tx.fee)
        (debit b' tx.feePayer tx.fee) tx.cuLimit 0
        (fun ix hix k hk => debit_congr _ _ (hag k (tx.reads_named hix hk))) with
      ⟨e, h1, h2⟩ | ⟨r, r', h1, h2, hcu, hpt⟩
    · rw [h1, h2]
      exact ⟨rfl, fun k h => debit_congr _ _ h⟩
    · rw [h1, h2]
      exact ⟨by simp only [hcu], fun k h => hpt k (debit_congr _ _ h)⟩

/-- The Solana transaction semantics as a lock-disciplined semantics. -/
def svm (env : Env) : Sem Tx TxOutcome where
  step := execTx env
  reads := Tx.reads
  writes := Tx.isWritable
  writes_reads tx k h := by simp [Tx.reads, h]
  frame := execTx_frame env
  outcome_local b b' tx h := (execTx_local env b b' tx h).1
  post_local b b' tx h := (execTx_local env b b' tx h).2

/-- Sequential block execution: every transaction in order on one bank. -/
def seqBatchExec (env : Env) (b : BankState) (txs : List Tx) : BankState × List TxOutcome :=
  seqExec (svm env) b txs

/-! ## Regime 1: zero-net shared vaults -/

section LaneLemmas
variable {τ O A Δ : Type} (S : Sem τ O) (acc : Acc A) (alg : DeltaAlg A Δ)
  (Z : Pubkey → Bool) (bank0 : BankState) (base : A)

theorem LaneHolds.mono {P Q : BankState → τ → Prop} (h : ∀ c t, P c t → Q c t) :
    ∀ (sched : List (Nat × τ)) (L : Nat → BankState),
    LaneHolds S acc Z bank0 base P L sched → LaneHolds S acc Z bank0 base Q L sched := by
  intro sched
  induction sched with
  | nil => intro _ _; trivial
  | cons jt rest ih => intro L hp; exact ⟨h _ _ hp.1, ih _ hp.2⟩

/-- A property of every lane view holds along every lane run. -/
theorem LaneHolds.of_views {P : BankState → τ → Prop} :
    ∀ (sched : List (Nat × τ)) (L : Nat → BankState),
    (∀ jt ∈ sched, ∀ priv, P (laneView acc Z bank0 base priv) jt.2) →
    LaneHolds S acc Z bank0 base P L sched := by
  intro sched
  induction sched with
  | nil => intro _ _; trivial
  | cons jt rest ih =>
    intro L h
    exact ⟨h jt (List.mem_cons_self ..) _, ih _ fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

end LaneLemmas

theorem prefixOk_none : ∀ ds : List Unit, PrefixOk DeltaAlg.none () ds
  | [] => trivial
  | _ :: ds => ⟨trivial, prefixOk_none ds⟩

/-- The fast lane with zero-net accounts `V` and no accumulator: every lane transaction
sees `V` as it was at the start of the batch. -/
def vaultFastLane (env : Env) (V : Pubkey → Bool) (bank0 : BankState)
    (sched : List (Nat × Tx)) : BankState × List TxOutcome :=
  fastLaneExec (svm env) Acc.none DeltaAlg.none V bank0 () sched

/-- Every lane execution returns each account of `V` to the bytes it started with. This
is what the executor checks after each transaction. -/
def VaultZeroNet (env : Env) (V : Pubkey → Bool) (bank0 : BankState)
    (sched : List (Nat × Tx)) : Prop :=
  LaneHolds (svm env) Acc.none V bank0 ()
    (fun c tx => ∀ v, V v = true → (execTx env c tx).1 v = c v) (fun _ => bank0) sched

/-- **Zero-net shared-vault elision.** Transactions in different lanes may all write-lock
the accounts `V`. If they conflict nowhere else and every lane execution restores `V`,
the lanes give the bank and the outcomes of sequential execution. -/
theorem shared_vault_zero_net_parallel_sound (env : Env) (V : Pubkey → Bool)
    (bank0 : BankState) (sched : List (Nat × Tx))
    (hdisj : ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 →
      ∀ k, jt.2.isWritable k = true → jt'.2.reads k = true → V k = true)
    (hzero : VaultZeroNet env V bank0 sched) :
    seqBatchExec env bank0 (sched.map (·.2)) = vaultFastLane env V bank0 sched := by
  refine fast_lane_sound (svm env) Acc.none DeltaAlg.none V bank0 () sched trivial ?_ ?_ ?_
    (prefixOk_none _)
  · intro jt hj jt' hj' hne k hw hr
    simpa [shared, Acc.none] using hdisj jt hj jt' hj' hne k hw hr
  · exact LaneHolds.mono _ _ _ _ _ (fun c t h z hz _ => h z hz) _ _ hzero
  · exact LaneHolds.of_views _ _ _ _ _ _ _ fun jt _ priv =>
      ⟨fun k hk => (by cases hk), fun a _ => rfl⟩

/-- Every transaction executed alone from `bank0`, assembled over `g`: an account outside
`V` comes from the first transaction that write-locks it, and every other account from `g`. -/
def soloMerge {τ O : Type} (S : Sem τ O) (V : Pubkey → Bool) (bank0 g : BankState)
    (txs : List τ) : BankState :=
  fun k =>
    if V k then g k
    else match txs.find? (fun t => S.writes t k) with
      | some t => (S.step bank0 t).1 k
      | none => g k

/-- One lane per transaction, for any lock-disciplined semantics: if no transaction
writes, outside `V`, an account a later one reads, and each restores `V` when run alone
from the starting bank, then the sequential run is every transaction run alone from the
starting bank. -/
theorem zero_net_fully_parallel {τ O : Type} (S : Sem τ O) (V : Pubkey → Bool)
    (bank0 : BankState) : ∀ (txs : List τ) (g : BankState),
    txs.Pairwise (fun a b => ∀ k, S.writes a k = true → S.reads b k = true → V k = true) →
    (∀ t ∈ txs, ∀ v, V v = true → (S.step bank0 t).1 v = bank0 v) →
    (∀ t ∈ txs, ∀ k, S.reads t k = true → g k = bank0 k) →
    (seqExec S g txs).2 = txs.map (fun t => (S.step bank0 t).2) ∧
    ∀ k, (seqExec S g txs).1 k = soloMerge S V bank0 g txs k := by
  intro txs
  induction txs with
  | nil => intro g _ _ _; exact ⟨rfl, fun k => by simp [seqExec, soloMerge]⟩
  | cons t ts ih =>
    intro g hpw hz hg
    obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.mp hpw
    have hgt := hg t (List.mem_cons_self ..)
    have hV : ∀ v, V v = true → (S.step g t).1 v = g v := fun v hv => by
      cases hr : S.reads t v
      · exact S.frame g t v (by
          cases hw : S.writes t v
          · rfl
          · rw [S.writes_reads t v hw] at hr; cases hr)
      · rw [S.post_local g bank0 t hgt v (hgt v hr), hz t (List.mem_cons_self ..) v hv, hgt v hr]
    have hg1 : ∀ t' ∈ ts, ∀ k, S.reads t' k = true → (S.step g t).1 k = bank0 k :=
      fun t' ht' k hr => by
        cases hv : V k
        · have hw : S.writes t k = false := by
            cases hw : S.writes t k
            · rfl
            · rw [hpw1 t' ht' k hw hr] at hv; cases hv
          rw [S.frame g t k hw, hg t' (List.mem_cons_of_mem _ ht') k hr]
        · rw [hV k hv, hg t' (List.mem_cons_of_mem _ ht') k hr]
    obtain ⟨ho, hb⟩ := ih (S.step g t).1 hpw2
      (fun t' ht' => hz t' (List.mem_cons_of_mem _ ht')) hg1
    refine ⟨by simp only [seqExec, List.map_cons]; rw [ho, S.outcome_local g bank0 t hgt],
      fun k => ?_⟩
    simp only [seqExec]
    rw [hb k]
    simp only [soloMerge]
    cases hv : V k
    · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases hw : S.writes t k
      · simp only
        cases ts.find? (fun t => S.writes t k) with
        | none => exact S.frame g t k hw
        | some _ => rfl
      · have hnone : ts.find? (fun t => S.writes t k) = none :=
          List.find?_eq_none.mpr fun t' ht' => by
            cases hw' : S.writes t' k
            · simp
            · rw [hpw1 t' ht' k hw (S.writes_reads t' k hw')] at hv; cases hv
        simp only [hnone]
        exact S.post_local g bank0 t hgt k (hgt k (S.writes_reads t k hw))
    · simp only [↓reduceIte]; exact hV k hv

/-- **Zero-net shared-vault elision, one lane per transaction.** Transactions that all
write-lock `V`, of which none writes anything else a later one reads, and each of which
restores `V` when executed alone from the starting bank, may all execute from the
starting bank at once. -/
theorem shared_vault_zero_net_fully_parallel (env : Env) (V : Pubkey → Bool)
    (bank0 : BankState) (txs : List Tx)
    (hdisj : txs.Pairwise fun a b =>
      ∀ k, a.isWritable k = true → b.reads k = true → V k = true)
    (hzero : ∀ tx ∈ txs, ∀ v, V v = true → (execTx env bank0 tx).1 v = bank0 v) :
    seqBatchExec env bank0 txs =
      (soloMerge (svm env) V bank0 bank0 txs, txs.map fun tx => (execTx env bank0 tx).2) := by
  obtain ⟨ho, hb⟩ := zero_net_fully_parallel (svm env) V bank0 txs bank0 hdisj hzero
    (fun _ _ _ _ => rfl)
  exact Prod.ext (funext hb) ho

/-- An account that is write-locked but named by no instruction, and is not the fee
payer, is unchanged: the lock is the only reason such transactions are serialized. -/
theorem execTx_unnamed (env : Env) (b : BankState) (tx : Tx) (k : Pubkey)
    (hk : k ≠ tx.feePayer) (hn : tx.named k = false) : (execTx env b tx).1 k = b k := by
  have hun : ∀ ix ∈ tx.instrs, k ∉ ix.accounts := fun ix hix hmem => by
    have := List.any_eq_false.mp hn ix hix
    simp [hmem] at this
  unfold execTx
  by_cases hlt : (b tx.feePayer).lamports < tx.fee
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    cases hr : execInstrs env tx (debit b tx.feePayer tx.fee) tx.cuLimit 0 tx.instrs with
    | error e => exact BankState.put_other b _ hk
    | ok r => exact (execInstrs_frame _ _ _ _ _ hr k (.inr hun)).trans (BankState.put_other b _ hk)

/-- A failed or rejected transaction changes the fee payer only. -/
theorem execTx_not_ok (env : Env) (b : BankState) (tx : Tx)
    (h : ∀ cu, (execTx env b tx).2 ≠ .ok cu) (k : Pubkey) (hk : k ≠ tx.feePayer) :
    (execTx env b tx).1 k = b k := by
  unfold execTx at h ⊢
  by_cases hlt : (b tx.feePayer).lamports < tx.fee
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte] at h ⊢
    cases hr : execInstrs env tx (debit b tx.feePayer tx.fee) tx.cuLimit 0 tx.instrs with
    | error e => exact BankState.put_other b _ hk
    | ok r => rw [hr] at h; exact absurd rfl (h r.2)

/-- The program-level contract implies the executor's check: if every successful
execution of `tx` restores `V`, and the fee payer is not in `V`, then every execution
does, because a failure rolls back. -/
theorem zero_net_of_success_contract (env : Env) (V : Pubkey → Bool) (tx : Tx)
    (hpayer : V tx.feePayer = false)
    (hcontract : ∀ b cu, (execTx env b tx).2 = .ok cu →
      ∀ v, V v = true → (execTx env b tx).1 v = b v) :
    ∀ b v, V v = true → (execTx env b tx).1 v = b v := by
  intro b v hv
  by_cases h : ∃ cu, (execTx env b tx).2 = .ok cu
  · obtain ⟨cu, hcu⟩ := h
    exact hcontract b cu hcu v hv
  · exact execTx_not_ok env b tx (fun cu hcu => h ⟨cu, hcu⟩) v
      (fun e => by rw [e, hpayer] at hv; cases hv)

/-! ## Regime 2: accumulators updated by deltas -/

/-- A `u64` held in an account, with the lens laws on valid accounts. -/
structure U64Field where
  valid : AccountState → Prop
  get : AccountState → UInt64
  set : AccountState → UInt64 → AccountState
  valid_set : ∀ a v, valid a → valid (set a v)
  get_set : ∀ a v, valid a → get (set a v) = v
  set_get : ∀ a, valid a → set a (get a) = a
  set_set : ∀ a v w, valid a → set (set a v) w = set a w

def lamportsField : U64Field where
  valid _ := True
  get a := a.lamports
  set a v := { a with lamports := v }
  valid_set _ _ _ := trivial
  get_set _ _ _ := rfl
  set_get _ _ := rfl
  set_set _ _ _ _ := rfl

/-- The field `f` of the account `F` as an accumulator. -/
def fieldAcc (F : Pubkey) (f : U64Field) : Acc UInt64 where
  keys k := decide (k = F)
  wf b := f.valid (b F)
  get b := f.get (b F)
  set b v := b.put F (f.set (b F) v)
  wf_congr b b' h hv := by rw [← h F (by simp)]; exact hv
  wf_set b a h := by rw [BankState.put_self]; exact f.valid_set _ _ h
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
    · rename_i e; subst e; exact f.set_get _ h
    · rfl
  get_set b a h := by rw [BankState.put_self]; exact f.get_set _ _ h
  set_set b a a' h := by
    funext k
    simp only [BankState.put]
    split
    · simp only [↓reduceIte]; exact f.set_set _ _ _ h
    · rfl

/-- Signed deltas on a `u64`: a delta applies when the result is a `u64`. -/
def u64Delta : DeltaAlg UInt64 Int where
  ok a d := 0 ≤ (a.toNat : Int) + d ∧ (a.toNat : Int) + d < 2 ^ 64
  act a d := UInt64.ofNat ((a.toNat : Int) + d).toNat
  diff p q := (p.toNat : Int) - (q.toNat : Int)

theorem u64Delta_act_diff (p q : UInt64) : u64Delta.act q (u64Delta.diff p q) = p := by
  simp only [u64Delta]
  rw [show ((q.toNat : Int) + ((p.toNat : Int) - (q.toNat : Int))) = (p.toNat : Int) by omega,
    Int.toNat_natCast, UInt64.ofNat_toNat]

theorem u64Delta_act_toNat {a : UInt64} {d : Int} (h : u64Delta.ok a d) :
    ((u64Delta.act a d).toNat : Int) = (a.toNat : Int) + d := by
  obtain ⟨h0, h1⟩ := h
  have hlt : ((a.toNat : Int) + d).toNat < 2 ^ 64 := by omega
  simp only [u64Delta]
  rw [UInt64.toNat_ofNat_of_lt' hlt]
  omega

/-- Applying the deltas one at a time is defined exactly when every prefix sum is a `u64`. -/
theorem prefixOk_u64_iff : ∀ (ds : List Int) (x : UInt64),
    PrefixOk u64Delta x ds ↔
      ∀ j, j ≤ ds.length →
        0 ≤ (x.toNat : Int) + (ds.take j).sum ∧ (x.toNat : Int) + (ds.take j).sum < 2 ^ 64 := by
  intro ds
  induction ds with
  | nil =>
    intro x
    have := x.toNat_lt
    simp only [PrefixOk, List.take_nil, List.sum_nil, true_iff]
    intro _ _; omega
  | cons d ds ih =>
    intro x
    have hx := x.toNat_lt
    constructor
    · rintro ⟨hok, hrest⟩ j hj
      cases j with
      | zero => simp only [List.take_zero, List.sum_nil]; omega
      | succ j =>
        have := (ih _).mp hrest j (by simpa using hj)
        rw [u64Delta_act_toNat hok] at this
        simp only [List.take_succ_cons, List.sum_cons]
        omega
    · intro h
      have hok : u64Delta.ok x d := by
        have := h 1 (by simp)
        simpa [u64Delta] using this
      refine ⟨hok, (ih _).mpr fun j hj => ?_⟩
      have := h (j + 1) (by simpa using hj)
      rw [u64Delta_act_toNat hok]
      simp only [List.take_succ_cons, List.sum_cons] at this
      omega

/-- With every prefix in range, the accumulator ends at its start plus the sum of the deltas. -/
theorem foldAct_u64 : ∀ (ds : List Int) (x : UInt64), PrefixOk u64Delta x ds →
    ((foldAct u64Delta x ds).toNat : Int) = (x.toNat : Int) + ds.sum := by
  intro ds
  induction ds with
  | nil => intro x _; simp [foldAct]
  | cons d ds ih =>
    intro x h
    simp only [foldAct, List.sum_cons]
    rw [ih _ h.2, u64Delta_act_toNat h.1]
    omega

/-- The delta law for the field `f` of `F` at one lane execution. -/
def CollectorLaw (env : Env) (F : Pubkey) (f : U64Field) (base : UInt64) (c : BankState)
    (tx : Tx) : Prop :=
  LawAt (svm env) (fieldAcc F f) u64Delta base c tx

/-- The delta law in terms of the account: the execution changes `F` in the field only,
and from any field value at which the exhibited delta stays in range, the same execution
results with the field moved by that delta. -/
theorem collectorLaw_intro {env : Env} {F : Pubkey} {f : U64Field} {base : UInt64}
    {c : BankState} {tx : Tx}
    (hF : (execTx env c tx).1 F = f.set (c F) (f.get ((execTx env c tx).1 F)))
    (hhom : ∀ a : UInt64,
      0 ≤ (a.toNat : Int) + ((f.get ((execTx env c tx).1 F)).toNat - base.toNat) →
      (a.toNat : Int) + ((f.get ((execTx env c tx).1 F)).toNat - base.toNat) < 2 ^ 64 →
      execTx env (c.put F (f.set (c F) a)) tx =
        ((execTx env c tx).1.put F (f.set ((execTx env c tx).1 F)
          (UInt64.ofNat ((a.toNat : Int) +
            ((f.get ((execTx env c tx).1 F)).toNat - base.toNat)).toNat)),
          (execTx env c tx).2)) :
    CollectorLaw env F f base c tx := by
  refine ⟨fun k hk => ?_, fun a hok => hhom a hok.1 hok.2⟩
  have e : k = F := by simpa [fieldAcc] using hk
  subst e
  show (execTx env c tx).1 k = (c.put k (f.set (c k) _)) k
  rw [BankState.put_self]
  exact hF.trans (congrArg _ (u64Delta_act_diff _ _).symm)

/-- The deltas the lane executions exhibit on `F`, in block order. -/
def collectorDeltas (env : Env) (F : Pubkey) (f : U64Field) (bank0 : BankState)
    (base : UInt64) (sched : List (Nat × Tx)) : List Int :=
  (laneRun (svm env) (fieldAcc F f) u64Delta (fun _ => false) bank0 base
    (fun _ => bank0) sched).2.map (·.2)

/-- The fast lane with the collector `F`: every lane transaction sees the field at
`base`, and the final field is the start value moved by all deltas. -/
def collectorFastLane (env : Env) (F : Pubkey) (f : U64Field) (bank0 : BankState)
    (base : UInt64) (sched : List (Nat × Tx)) : BankState × List TxOutcome :=
  fastLaneExec (svm env) (fieldAcc F f) u64Delta (fun _ => false) bank0 base sched

/-- **Abelian collector prefix sums.** Transactions in different lanes may all write-lock
the collector `F`. If they conflict nowhere else, every lane execution obeys the delta
law, and every prefix sum of the deltas keeps the field a `u64`, the lanes give the bank
and the outcomes of sequential execution. -/
theorem abelian_delta_collector_parallel_sound (env : Env) (F : Pubkey) (f : U64Field)
    (bank0 : BankState) (base : UInt64) (sched : List (Nat × Tx))
    (hvalid : f.valid (bank0 F))
    (hdisj : ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 →
      ∀ k, jt.2.isWritable k = true → jt'.2.reads k = true → k = F)
    (hlaw : LaneHolds (svm env) (fieldAcc F f) (fun _ => false) bank0 base
      (CollectorLaw env F f base) (fun _ => bank0) sched)
    (hprefix : ∀ j, j ≤ (collectorDeltas env F f bank0 base sched).length →
      0 ≤ ((f.get (bank0 F)).toNat : Int) + ((collectorDeltas env F f bank0 base sched).take j).sum ∧
      ((f.get (bank0 F)).toNat : Int) + ((collectorDeltas env F f bank0 base sched).take j).sum
        < 2 ^ 64) :
    seqBatchExec env bank0 (sched.map (·.2)) = collectorFastLane env F f bank0 base sched := by
  refine fast_lane_sound (svm env) (fieldAcc F f) u64Delta (fun _ => false) bank0 base sched
    hvalid ?_ ?_ hlaw ((prefixOk_u64_iff _ _).mpr hprefix)
  · intro jt hj jt' hj' hne k hw hr
    simpa [shared, fieldAcc] using hdisj jt hj jt' hj' hne k hw hr
  · exact LaneHolds.of_views _ _ _ _ _ _ _ fun _ _ _ z hz => (by cases hz)

/-- Under the same hypotheses the collector ends at its start value plus all deltas. -/
theorem abelian_delta_collector_final (env : Env) (F : Pubkey) (f : U64Field)
    (bank0 : BankState) (base : UInt64) (sched : List (Nat × Tx))
    (hvalid : f.valid (bank0 F))
    (hprefix : ∀ j, j ≤ (collectorDeltas env F f bank0 base sched).length →
      0 ≤ ((f.get (bank0 F)).toNat : Int) + ((collectorDeltas env F f bank0 base sched).take j).sum ∧
      ((f.get (bank0 F)).toNat : Int) + ((collectorDeltas env F f bank0 base sched).take j).sum
        < 2 ^ 64) :
    ((f.get ((collectorFastLane env F f bank0 base sched).1 F)).toNat : Int) =
      ((f.get (bank0 F)).toNat : Int) + (collectorDeltas env F f bank0 base sched).sum := by
  have hs : shared (fieldAcc F f) (fun _ => false) F = true := by simp [shared, fieldAcc]
  simp only [collectorFastLane, fastLaneExec, merge, hs, ↓reduceIte]
  show ((f.get ((bank0.put F (f.set (bank0 F) _)) F)).toNat : Int) = _
  rw [BankState.put_self, f.get_set _ _ hvalid]
  exact foldAct_u64 _ _ ((prefixOk_u64_iff _ _).mpr hprefix)

/-! ### Wrapping credits

A program that adds to a `u64` without an overflow check, as the deployed SPL Token
program does when it credits a transfer destination, acts on the field by addition
modulo `2^64`. Every delta then applies at every value and no scan is needed. -/

/-- Deltas on a `u64` modulo `2^64`. -/
def u64Wrap : DeltaAlg UInt64 UInt64 where
  ok _ _ := True
  act a d := a + d
  diff p q := p - q

theorem prefixOk_wrap : ∀ (ds : List UInt64) (x : UInt64), PrefixOk u64Wrap x ds
  | [], _ => trivial
  | _ :: ds, _ => ⟨trivial, prefixOk_wrap ds _⟩

theorem foldAct_wrap : ∀ (ds : List UInt64) (x : UInt64), foldAct u64Wrap x ds = x + ds.sum
  | [], x => by simp [foldAct]
  | d :: ds, x => by
    simp only [foldAct, List.sum_cons]
    rw [foldAct_wrap ds]
    exact UInt64.add_assoc ..

/-- **Wrapping collector.** Transactions in different lanes may all write-lock the
collector `F`. If they conflict nowhere else and every lane execution obeys the delta law
for addition modulo `2^64`, the lanes give the bank and the outcomes of sequential
execution, with no condition on the sums. -/
theorem wrapping_collector_parallel_sound (env : Env) (F : Pubkey) (f : U64Field)
    (bank0 : BankState) (base : UInt64) (sched : List (Nat × Tx))
    (hvalid : f.valid (bank0 F))
    (hdisj : ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 →
      ∀ k, jt.2.isWritable k = true → jt'.2.reads k = true → k = F)
    (hlaw : LaneHolds (svm env) (fieldAcc F f) (fun _ => false) bank0 base
      (LawAt (svm env) (fieldAcc F f) u64Wrap base) (fun _ => bank0) sched) :
    seqBatchExec env bank0 (sched.map (·.2)) =
      fastLaneExec (svm env) (fieldAcc F f) u64Wrap (fun _ => false) bank0 base sched := by
  refine fast_lane_sound (svm env) (fieldAcc F f) u64Wrap (fun _ => false) bank0 base sched
    hvalid ?_ ?_ hlaw (prefixOk_wrap _ _)
  · intro jt hj jt' hj' hne k hw hr
    simpa [shared, fieldAcc] using hdisj jt hj jt' hj' hne k hw hr
  · exact LaneHolds.of_views _ _ _ _ _ _ _ fun _ _ _ z hz => (by cases hz)

/-! ### A shared fee payer

The fee debit is a delta on the payer's lamports, so transactions that share nothing but
their fee payer need not be serialized. No program contract is involved. -/

theorem debit_put_lamports (c : BankState) (P : Pubkey) (a fee : UInt64) :
    debit (c.put P { c P with lamports := a }) P fee =
      (debit c P fee).put P { c P with lamports := a - fee } := by
  funext k
  simp only [debit, BankState.put]
  split <;> simp

/-- With the payer named by no instruction, changing the payer's lamports from one
sufficient amount to another changes nothing but the payer's final lamports. -/
theorem feePayer_shift (env : Env) (c : BankState) (tx : Tx)
    (hnn : tx.named tx.feePayer = false) (a : UInt64)
    (hc : tx.fee ≤ (c tx.feePayer).lamports) (ha : tx.fee ≤ a) :
    execTx env (c.put tx.feePayer { c tx.feePayer with lamports := a }) tx =
      ((execTx env c tx).1.put tx.feePayer
        { (execTx env c tx).1 tx.feePayer with lamports := a - tx.fee }, (execTx env c tx).2) ∧
    (execTx env c tx).1 tx.feePayer =
      { c tx.feePayer with lamports := (c tx.feePayer).lamports - tx.fee } := by
  have hun : ∀ ix ∈ tx.instrs, tx.feePayer ∉ ix.accounts := fun ix hix hmem => by
    have := List.any_eq_false.mp hnn ix hix
    simp [hmem] at this
  have hb1 : debit c tx.feePayer tx.fee tx.feePayer =
      { c tx.feePayer with lamports := (c tx.feePayer).lamports - tx.fee } := by
    simp [debit]
  unfold execTx
  rw [BankState.put_self, debit_put_lamports]
  simp only [UInt64.not_lt.mpr hc, UInt64.not_lt.mpr ha, ↓reduceIte]
  rcases execInstrs_local (env := env) (tx := tx) tx.instrs (debit c tx.feePayer tx.fee)
      ((debit c tx.feePayer tx.fee).put tx.feePayer { c tx.feePayer with lamports := a - tx.fee })
      tx.cuLimit 0
      (fun ix hix k hk =>
        (BankState.put_other _ _ (fun e => hun ix hix (by rw [← e]; exact hk))).symm) with
    ⟨e, h1, h2⟩ | ⟨r, r', h1, h2, hcu, hpt⟩
  · rw [h1, h2]
    simp only [hb1, and_true]
  · rw [h1, h2]
    have hr : r.1 tx.feePayer = debit c tx.feePayer tx.fee tx.feePayer :=
      execInstrs_frame _ _ _ _ _ h1 _ (.inr hun)
    have hr' : r'.1 tx.feePayer = { c tx.feePayer with lamports := a - tx.fee } := by
      rw [execInstrs_frame _ _ _ _ _ h2 _ (.inr hun), BankState.put_self]
    refine ⟨Prod.ext (funext fun k => ?_) (by simp only [hcu]), hr.trans hb1⟩
    by_cases hk : k = tx.feePayer
    · subst hk; simp only [BankState.put_self, hr', hr, hb1]
    · simp only [BankState.put_other _ _ hk]
      exact (hpt k (BankState.put_other _ _ hk).symm).symm

/-- The fee payer's lamports obey the delta law, with delta `-fee`. -/
theorem feePayer_collectorLaw (env : Env) (c : BankState) (tx : Tx)
    (hnn : tx.named tx.feePayer = false) (hc : tx.fee ≤ (c tx.feePayer).lamports) :
    CollectorLaw env tx.feePayer lamportsField (c tx.feePayer).lamports c tx := by
  have hpost := (feePayer_shift env c tx hnn _ hc hc).2
  have hle := UInt64.le_iff_toNat_le.mp hc
  refine collectorLaw_intro (by rw [hpost]; rfl) fun a h0 _ => ?_
  have hget : (lamportsField.get ((execTx env c tx).1 tx.feePayer)).toNat =
      (c tx.feePayer).lamports.toNat - tx.fee.toNat := by
    rw [hpost]; exact UInt64.toNat_sub_of_le _ _ hc
  rw [hget] at h0 ⊢
  have ha : tx.fee ≤ a := UInt64.le_iff_toNat_le.mpr (by omega)
  have hval : UInt64.ofNat ((a.toNat : Int) +
      (((c tx.feePayer).lamports.toNat - tx.fee.toNat : Nat) - (c tx.feePayer).lamports.toNat)).toNat
      = a - tx.fee := by
    have hat := UInt64.toNat_sub_of_le _ _ ha
    rw [show ((a.toNat : Int) + (((c tx.feePayer).lamports.toNat - tx.fee.toNat : Nat) -
        (c tx.feePayer).lamports.toNat)).toNat = (a - tx.fee).toNat by omega, UInt64.ofNat_toNat]
  rw [hval]
  exact (feePayer_shift env c tx hnn a hc ha).1

theorem nat_le_sum_of_mem : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.sum_cons]; omega
    · have := nat_le_sum_of_mem l x h; simp only [List.sum_cons]; omega

theorem neg_take_sum_bounds : ∀ (ns : List Nat) (j : Nat),
    0 ≤ -((ns.map fun (n : Nat) => -(n : Int)).take j).sum ∧
    -((ns.map fun (n : Nat) => -(n : Int)).take j).sum ≤ (ns.sum : Int)
  | [], j => by simp
  | n :: ns, 0 => by simp only [List.take_zero, List.sum_nil, List.sum_cons]; omega
  | n :: ns, j + 1 => by
    have := neg_take_sum_bounds ns j
    simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
    omega

/-- **Shared fee payer.** Transactions in different lanes that share their fee payer `P`
and nothing else, with no instruction naming `P`, give in lanes the bank and outcomes of
sequential execution whenever `P` holds the sum of the fees. -/
theorem shared_fee_payer_parallel_sound (env : Env) (P : Pubkey) (bank0 : BankState)
    (sched : List (Nat × Tx))
    (hpayer : ∀ jt ∈ sched, jt.2.feePayer = P ∧ jt.2.named P = false)
    (hdisj : ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 →
      ∀ k, jt.2.isWritable k = true → jt'.2.reads k = true → k = P)
    (hfunds : (sched.map fun jt => jt.2.fee.toNat).sum ≤ (bank0 P).lamports.toNat) :
    seqBatchExec env bank0 (sched.map (·.2)) =
      collectorFastLane env P lamportsField bank0 (bank0 P).lamports sched := by
  have hview : ∀ priv : BankState,
      (laneView (fieldAcc P lamportsField) (fun _ => false) bank0 (bank0 P).lamports priv P).lamports
        = (bank0 P).lamports := fun priv => by
    rw [laneView_shared _ _ _ _ (by simp [shared, fieldAcc])]
    simp [fieldAcc, lamportsField]
  have hfee : ∀ jt ∈ sched, jt.2.fee ≤ (bank0 P).lamports := fun jt hjt =>
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans
      (nat_le_sum_of_mem _ _ (List.mem_map.mpr ⟨jt, hjt, rfl⟩)) hfunds)
  have hlawAt : ∀ jt ∈ sched, ∀ priv : BankState,
      CollectorLaw env P lamportsField (bank0 P).lamports
        (laneView (fieldAcc P lamportsField) (fun _ => false) bank0 (bank0 P).lamports priv)
        jt.2 := fun jt hjt priv => by
    obtain ⟨hp, hn⟩ := hpayer jt hjt
    have := feePayer_collectorLaw env
      (laneView (fieldAcc P lamportsField) (fun _ => false) bank0 (bank0 P).lamports priv) jt.2
      (hp ▸ hn) (by rw [hp, hview]; exact hfee jt hjt)
    rwa [hp, hview] at this
  -- Every lane execution exhibits the delta `-fee`.
  have hdeltas : ∀ (s : List (Nat × Tx)) (L : Nat → BankState), (∀ jt ∈ s, jt ∈ sched) →
      (laneRun (svm env) (fieldAcc P lamportsField) u64Delta (fun _ => false) bank0
        (bank0 P).lamports L s).2.map (·.2) = s.map fun jt => -(jt.2.fee.toNat : Int) := by
    intro s
    induction s with
    | nil => intro _ _; rfl
    | cons jt rest ih =>
      intro L hsub
      have hjt := hsub jt (List.mem_cons_self ..)
      obtain ⟨hp, hn⟩ := hpayer jt hjt
      simp only [laneRun, List.map_cons]
      rw [ih _ fun q hq => hsub q (List.mem_cons_of_mem _ hq)]
      congr 1
      have hc : jt.2.fee ≤ (laneView (fieldAcc P lamportsField) (fun _ => false) bank0
          (bank0 P).lamports (L jt.1) jt.2.feePayer).lamports := by
        rw [hp, hview]; exact hfee jt hjt
      have hpost := (feePayer_shift env _ jt.2 (hp ▸ hn) _ hc hc).2
      rw [hp] at hpost
      have hle := UInt64.le_iff_toNat_le.mp (hfee jt hjt)
      show (((execTx env _ jt.2).1 P).lamports.toNat : Int) - ((bank0 P).lamports.toNat : Int) = _
      rw [hpost, hview]
      show (((bank0 P).lamports - jt.2.fee).toNat : Int) - _ = _
      rw [UInt64.toNat_sub_of_le _ _ (hfee jt hjt)]
      omega
  refine abelian_delta_collector_parallel_sound env P lamportsField bank0 (bank0 P).lamports
    sched trivial hdisj (LaneHolds.of_views _ _ _ _ _ _ _ hlawAt) fun j _ => ?_
  have hb := neg_take_sum_bounds (sched.map fun jt => jt.2.fee.toNat) j
  have hlt := (bank0 P).lamports.toNat_lt
  simp only [collectorDeltas]
  rw [hdeltas sched _ fun _ h => h]
  rw [List.map_map] at hb
  show 0 ≤ ((bank0 P).lamports.toNat : Int) + _ ∧ ((bank0 P).lamports.toNat : Int) + _ < 2 ^ 64
  have hf : (((sched.map fun jt => jt.2.fee.toNat).sum : Nat) : Int) ≤
      ((bank0 P).lamports.toNat : Nat) := by
    exact_mod_cast hfunds
  constructor <;> (simp only [Function.comp_def] at hb; omega)

/-! ## Regime 3: disjoint byte lenses of one account -/

theorem byteArray_ext_get! {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  obtain ⟨da⟩ := a
  obtain ⟨db⟩ := b
  congr 1
  refine Array.ext hs fun i h1 h2 => ?_
  have := h i h1
  simpa [ByteArray.get!, h1, h2] using this

/-- `x` on the offsets `m` selects and `y` elsewhere, with the length of `y`. -/
def splice (m : Nat → Bool) (x y : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := y.size) fun i => if m i.val then x.get! i.val else y.get! i.val⟩

@[simp] theorem splice_size (m : Nat → Bool) (x y : ByteArray) : (splice m x y).size = y.size :=
  Array.size_ofFn

theorem splice_get! (m : Nat → Bool) (x y : ByteArray) {i : Nat} (h : i < y.size) :
    (splice m x y).get! i = if m i then x.get! i else y.get! i := by
  simp [splice, ByteArray.get!, h]

/-- Two states of an account that agree except on the data bytes `m` selects. -/
structure SlabEqOff (m : Nat → Bool) (a a' : AccountState) : Prop where
  lamports : a.lamports = a'.lamports
  owner : a.owner = a'.owner
  executable : a.executable = a'.executable
  size : a.data.size = a'.data.size
  bytes : ∀ i, m i = false → a.data.get! i = a'.data.get! i

/-- The lens contract of `t` on the account `A`: it reads `A` through the bytes `ρ` only,
and writes `A` in the bytes `ω` only. -/
structure LensLocal {τ O : Type} (S : Sem τ O) (A : Pubkey) (ρ ω : Nat → Bool) (t : τ) : Prop where
  indep : ∀ b b', (∀ k, k ≠ A → S.reads t k = true → b k = b' k) →
    SlabEqOff (fun i => !ρ i) (b A) (b' A) →
    (S.step b t).2 = (S.step b' t).2 ∧
    (∀ k, k ≠ A → b k = b' k → (S.step b t).1 k = (S.step b' t).1 k) ∧
    (∀ i, ω i = true → ((S.step b t).1 A).data.get! i = ((S.step b' t).1 A).data.get! i)
  frame : ∀ b, SlabEqOff ω ((S.step b t).1 A) (b A)

/-- A transaction that does not read `A` meets the contract with empty lenses. -/
theorem LensLocal.of_unread {τ O : Type} (S : Sem τ O) (A : Pubkey) (t : τ)
    (h : S.reads t A = false) : LensLocal S A (fun _ => false) (fun _ => false) t where
  indep b b' hag _ := by
    have hall : ∀ k, S.reads t k = true → b k = b' k := fun k hr =>
      hag k (fun e => by rw [e, h] at hr; cases hr) hr
    exact ⟨S.outcome_local b b' t hall, fun k _ e => S.post_local b b' t hall k e,
      fun i hi => by cases hi⟩
  frame b := by
    have hw : S.writes t A = false := by
      cases hw : S.writes t A
      · rfl
      · rw [S.writes_reads t A hw] at h; cases h
    rw [S.frame b t A hw]
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Both transactions executed from `b0`, assembled: the bytes `ω₂` of `A` from the
second, the rest of `A` from the first, and any other account from whichever writes it. -/
def lensMerge {τ O : Type} (S : Sem τ O) (A : Pubkey) (ω₂ : Nat → Bool) (b0 : BankState)
    (t₁ t₂ : τ) : BankState :=
  fun k =>
    if k = A then
      { (S.step b0 t₁).1 A with
        data := splice ω₂ ((S.step b0 t₂).1 A).data ((S.step b0 t₁).1 A).data }
    else if S.writes t₂ k then (S.step b0 t₂).1 k
    else (S.step b0 t₁).1 k

/-- Lens composition for any lock-disciplined semantics. -/
theorem lens_parallel {τ O : Type} (S : Sem τ O) (A : Pubkey) (ρ₁ ω₁ ρ₂ ω₂ : Nat → Bool)
    (t₁ t₂ : τ) (b0 : BankState)
    (h₁ : LensLocal S A ρ₁ ω₁ t₁) (h₂ : LensLocal S A ρ₂ ω₂ t₂)
    (hwr : ∀ i, ω₁ i = true → ρ₂ i = false)
    (hdisj : ∀ k, k ≠ A → S.writes t₁ k = true → S.reads t₂ k = false) :
    seqExec S b0 [t₁, t₂] =
      (lensMerge S A ω₂ b0 t₁ t₂, [(S.step b0 t₁).2, (S.step b0 t₂).2]) := by
  have hw1 : ∀ k, k ≠ A → S.reads t₂ k = true → S.writes t₁ k = false := fun k hk hr => by
    cases hw : S.writes t₁ k
    · rfl
    · rw [hdisj k hk hw] at hr; cases hr
  have hag : ∀ k, k ≠ A → S.reads t₂ k = true → (S.step b0 t₁).1 k = b0 k := fun k hk hr =>
    S.frame b0 t₁ k (hw1 k hk hr)
  have hf1 := h₁.frame b0
  have hslab : SlabEqOff (fun i => !ρ₂ i) ((S.step b0 t₁).1 A) (b0 A) :=
    ⟨hf1.lamports, hf1.owner, hf1.executable, hf1.size, fun i hi => hf1.bytes i (by
      cases hw : ω₁ i
      · rfl
      · rw [hwr i hw] at hi; cases hi)⟩
  obtain ⟨hout, hpost, hbytes⟩ := h₂.indep (S.step b0 t₁).1 b0 hag hslab
  have hf2 := h₂.frame (S.step b0 t₁).1
  refine Prod.ext (funext fun k => ?_) (by simp only [seqExec]; rw [hout])
  simp only [seqExec, lensMerge]
  by_cases hk : k = A
  · subst hk
    simp only [↓reduceIte]
    have hdata : ((S.step (S.step b0 t₁).1 t₂).1 k).data =
        splice ω₂ ((S.step b0 t₂).1 k).data ((S.step b0 t₁).1 k).data :=
      byteArray_ext_get! (by rw [splice_size]; exact hf2.size) fun i hi => by
        rw [splice_get! _ _ _ (hf2.size ▸ hi)]
        cases hw : ω₂ i
        · simpa using hf2.bytes i hw
        · simpa using hbytes i hw
    generalize (S.step (S.step b0 t₁).1 t₂).1 k = q at hf2 hdata ⊢
    obtain ⟨l, d, o, e⟩ := q
    obtain ⟨hl, ho, he, _, _⟩ := hf2
    simp only at hl ho he hdata
    subst hl ho he hdata
    rfl
  · simp only [hk, ↓reduceIte]
    cases hw : S.writes t₂ k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact S.frame _ t₂ k hw
    · simp only [↓reduceIte]
      exact hpost k hk (S.frame b0 t₁ k (hw1 k hk (S.writes_reads t₂ k hw)))

/-- **Sub-account lens composition.** Two transactions that write-lock the same account
`A`, where the first writes none of the bytes of `A` the second reads and nothing else
the second reads, give in sequence the merge of their executions from the starting bank. -/
theorem subaccount_lens_parallel_sound (env : Env) (A : Pubkey) (ρ₁ ω₁ ρ₂ ω₂ : Nat → Bool)
    (t₁ t₂ : Tx) (b0 : BankState)
    (h₁ : LensLocal (svm env) A ρ₁ ω₁ t₁) (h₂ : LensLocal (svm env) A ρ₂ ω₂ t₂)
    (hwr : ∀ i, ω₁ i = true → ρ₂ i = false)
    (hdisj : ∀ k, k ≠ A → t₁.isWritable k = true → t₂.reads k = false) :
    seqBatchExec env b0 [t₁, t₂] =
      (lensMerge (svm env) A ω₂ b0 t₁ t₂, [(execTx env b0 t₁).2, (execTx env b0 t₂).2]) :=
  lens_parallel (svm env) A ρ₁ ω₁ ρ₂ ω₂ t₁ t₂ b0 h₁ h₂ hwr hdisj

/-- With the conditions in both directions and disjoint write lenses, the two orders end
in the same bank. -/
theorem subaccount_lens_commute (env : Env) (A : Pubkey) (ρ₁ ω₁ ρ₂ ω₂ : Nat → Bool)
    (t₁ t₂ : Tx) (b0 : BankState)
    (h₁ : LensLocal (svm env) A ρ₁ ω₁ t₁) (h₂ : LensLocal (svm env) A ρ₂ ω₂ t₂)
    (h12 : ∀ i, ω₁ i = true → ρ₂ i = false) (h21 : ∀ i, ω₂ i = true → ρ₁ i = false)
    (hww : ∀ i, ω₁ i = true → ω₂ i = false)
    (hd12 : ∀ k, k ≠ A → t₁.isWritable k = true → t₂.reads k = false)
    (hd21 : ∀ k, k ≠ A → t₂.isWritable k = true → t₁.reads k = false) :
    (seqBatchExec env b0 [t₁, t₂]).1 = (seqBatchExec env b0 [t₂, t₁]).1 := by
  rw [subaccount_lens_parallel_sound env A ρ₁ ω₁ ρ₂ ω₂ t₁ t₂ b0 h₁ h₂ h12 hd12,
    subaccount_lens_parallel_sound env A ρ₂ ω₂ ρ₁ ω₁ t₂ t₁ b0 h₂ h₁ h21 hd21]
  have hf1 := h₁.frame b0
  have hf2 := h₂.frame b0
  funext k
  show lensMerge (svm env) A ω₂ b0 t₁ t₂ k = lensMerge (svm env) A ω₁ b0 t₂ t₁ k
  simp only [lensMerge]
  by_cases hk : k = A
  · subst hk
    simp only [↓reduceIte]
    have hdata : splice ω₂ (((svm env).step b0 t₂).1 k).data (((svm env).step b0 t₁).1 k).data =
        splice ω₁ (((svm env).step b0 t₁).1 k).data (((svm env).step b0 t₂).1 k).data :=
      byteArray_ext_get! (by rw [splice_size, splice_size, hf1.size, hf2.size]) fun i hi => by
        rw [splice_size] at hi
        rw [splice_get! _ _ _ hi, splice_get! _ _ _ (by rw [hf2.size, ← hf1.size]; exact hi)]
        cases hw2 : ω₂ i
        · cases hw1 : ω₁ i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hf1.bytes i hw1, hf2.bytes i hw2]
          · simp
        · have hw1 : ω₁ i = false := by
            cases hw1 : ω₁ i
            · rfl
            · rw [hww i hw1] at hw2; cases hw2
          simp [hw1]
    rw [hdata]
    generalize ((svm env).step b0 t₁).1 k = q₁ at hf1 ⊢
    generalize ((svm env).step b0 t₂).1 k = q₂ at hf2 ⊢
    obtain ⟨l₁, d₁, o₁, e₁⟩ := q₁
    obtain ⟨l₂, d₂, o₂, e₂⟩ := q₂
    obtain ⟨hl₁, ho₁, he₁, _, _⟩ := hf1
    obtain ⟨hl₂, ho₂, he₂, _, _⟩ := hf2
    simp only at hl₁ ho₁ he₁ hl₂ ho₂ he₂
    subst hl₁ ho₁ he₁ hl₂ ho₂ he₂
    rfl
  · simp only [hk, ↓reduceIte]
    show (if t₂.isWritable k = true then _ else _) = (if t₁.isWritable k = true then _ else _)
    cases hw2 : t₂.isWritable k <;> cases hw1 : t₁.isWritable k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(svm env).frame b0 t₁ k hw1, (svm env).frame b0 t₂ k hw2]
    · simp
    · simp
    · have hr : t₂.reads k = true := (svm env).writes_reads t₂ k hw2
      rw [hd12 k hk hw1] at hr
      cases hr

/-! ## Regime 4: where floor rounding ends commutativity -/

/-- Output of a constant-product swap of `dx` into reserves `(X, Y)`, rounded down. -/
def cpmmOut (X Y dx : Nat) : Nat := Y * dx / (X + dx)

/-- Reserves after a swap. -/
def cpmmStep (r : Nat × Nat) (dx : Nat) : Nat × Nat :=
  (r.1 + dx, r.2 - cpmmOut r.1 r.2 dx)

/-- Two swaps on the same reserves do not commute: on reserves `(2, 2)`, swapping `1`
then `2` pays `0` and `0` and leaves `Y = 2`; swapping `2` then `1` pays `1` and `0` and
leaves `Y = 1`. On `(1000, 1000)`, two swaps of `1` pay `0` in total while one swap of `2`
pays `1`. The pool reserve is neither a zero-net account nor a delta accumulator. -/
theorem cpmm_floor_noncommutative_witness :
    cpmmStep (cpmmStep (2, 2) 1) 2 = (5, 2) ∧
    cpmmStep (cpmmStep (2, 2) 2) 1 = (5, 1) ∧
    cpmmOut 2 2 1 + cpmmOut 3 2 2 = 0 ∧
    cpmmOut 2 2 2 + cpmmOut 4 1 1 = 1 ∧
    cpmmOut 1000 1000 1 + cpmmOut 1001 1000 1 = 0 ∧
    cpmmOut 1000 1000 (1 + 1) = 1 := by
  decide

/-- The size of the effect: two swaps in sequence pay the pooled amount or one unit less.
Without rounding the two sides are equal. -/
theorem cpmm_seq_within_one_of_pooled (X Y a b : Nat) (hpos : 0 < X + a) :
    cpmmOut X Y a + cpmmOut (X + a) (Y - cpmmOut X Y a) b ≤ cpmmOut X Y (a + b) ∧
    cpmmOut X Y (a + b) ≤ cpmmOut X Y a + cpmmOut (X + a) (Y - cpmmOut X Y a) b + 1 := by
  simp only [cpmmOut]
  generalize ho1 : Y * a / (X + a) = o1
  generalize ho2 : (Y - o1) * b / (X + a + b) = o2
  have hD2 : 0 < X + a + b := by omega
  have h1 : o1 * (X + a) ≤ Y * a := ho1 ▸ Nat.div_mul_le_self _ _
  have h1' : Y * a < (X + a) * (o1 + 1) := ho1 ▸ Nat.lt_mul_div_succ _ hpos
  have h2 : o2 * (X + a + b) ≤ (Y - o1) * b := ho2 ▸ Nat.div_mul_le_self _ _
  have h2' : (Y - o1) * b < (X + a + b) * (o2 + 1) := ho2 ▸ Nat.lt_mul_div_succ _ hD2
  have hle : o1 ≤ Y := by
    refine Nat.le_of_mul_le_mul_right (Nat.le_trans h1 ?_) hpos
    exact Nat.mul_le_mul_left _ (by omega)
  have hsub : (Y - o1) * b = Y * b - o1 * b := Nat.sub_mul ..
  have hmono : o1 * b ≤ Y * b := Nat.mul_le_mul_right _ hle
  have e1 : o1 * (X + a + b) = o1 * (X + a) + o1 * b := Nat.mul_add ..
  have e2 : Y * (a + b) = Y * a + Y * b := Nat.mul_add ..
  have e3 : (X + a) * (o1 + 1) = o1 * (X + a) + (X + a) := by rw [Nat.mul_add, Nat.mul_comm]; omega
  have e4 : (X + a + b) * (o2 + 1) = o2 * (X + a + b) + (X + a + b) := by
    rw [Nat.mul_add, Nat.mul_comm]; omega
  rw [show X + (a + b) = X + a + b by omega]
  constructor
  · rw [Nat.le_div_iff_mul_le hD2, Nat.add_mul]
    omega
  · have : Y * (a + b) / (X + a + b) < o1 + o2 + 2 := by
      rw [Nat.div_lt_iff_lt_mul hD2, Nat.add_mul, Nat.add_mul]
      omega
    omega

#trjitt_verify_axioms fast_lane_sound
#trjitt_verify_axioms laneRun_lane
#trjitt_verify_axioms svm
#trjitt_verify_axioms shared_vault_zero_net_parallel_sound
#trjitt_verify_axioms shared_vault_zero_net_fully_parallel
#trjitt_verify_axioms zero_net_of_success_contract
#trjitt_verify_axioms execTx_unnamed
#trjitt_verify_axioms abelian_delta_collector_parallel_sound
#trjitt_verify_axioms abelian_delta_collector_final
#trjitt_verify_axioms shared_fee_payer_parallel_sound
#trjitt_verify_axioms wrapping_collector_parallel_sound
#trjitt_verify_axioms foldAct_wrap
#trjitt_verify_axioms subaccount_lens_parallel_sound
#trjitt_verify_axioms subaccount_lens_commute
#trjitt_verify_axioms LensLocal.of_unread
#trjitt_verify_axioms cpmm_floor_noncommutative_witness
#trjitt_verify_axioms cpmm_seq_within_one_of_pooled

end Trjitt.Decompile.FastLane
