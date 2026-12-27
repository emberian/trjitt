-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Decompile.EarlyKernelSound

/-!
# Guards of an account that hold for as long as nobody writes what they read

Most of what a swap asks of an account has the same answer for the whole block: who owns it, how long it is, its discriminator, its mints
and vaults. This file says when a stamp may stand for these questions.

* `AccountGuard`, `partitionGuards`: a guard compares one little-endian number of an account with a constant. The guards of a schema are
  split into those that a stamp can carry and those that read the balance or a chunk that is known to be hot. `partition_eval`: together they
  are all of them.
* `versionStampedGuard_sound`: the same version of a committed account, so the guards hold, with no byte of it read.
* `chunkScopedVersionGuard_sound`: another version, but the same owner, flags and length, and none of the chunks that the guards read was
  written since. So the guards hold although the reserves next to them have changed.
* `Step`, `Run`, `Run.hit_sound`: a record of a table of accounts with its stamp. A commit adds what it wrote to the stamp, or clears it when owner,
  flags or length changed; to fill the record anew clears it. **After any run, a hit means that the guards hold for the account as it is.** The host
  therefore compares nothing but the words of the stamp.
* `hit_commits`: commits that write none of the guards' chunks, however many, leave a hit a hit.

A schema is named by a number, and `Registry` says which guards it names. That is a table in which the host has found the guards themselves: a hash of
the guards is no such number, since two lists may have the same.
-/

namespace Trjitt.Decompile.VersionGuardMemo
open PathWindow EarlyKernel

/-! ## Guards -/

/-- An account with its executable flag. -/
structure GAcct extends AcctSt where
  exec : Bool

/-- What a guard reads. -/
inductive Src where
  | owner (off : Nat)
  | exec
  | len
  | lam
  | data (off : Nat)
  deriving DecidableEq, Repr

inductive Test where
  | eq (v : Nat)
  | ne (v : Nat)
  | le (v : Nat)
  | ge (v : Nat)
  | masked (m v : Nat)
  deriving DecidableEq, Repr

def Test.run : Test → Nat → Bool
  | .eq v, x => x == v
  | .ne v, x => x != v
  | .le v, x => decide (x ≤ v)
  | .ge v, x => decide (v ≤ x)
  | .masked m v, x => (x &&& m) == v

/-- `width` counts for the owner and the data. -/
structure AccountGuard where
  src : Src
  width : Nat
  test : Test
  deriving DecidableEq, Repr

/-- The little-endian number in `n` bytes from `off` on. -/
def leNat (f : Nat → UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (f off).toNat + 256 * leNat f (off + 1) n

def AccountGuard.value (g : AccountGuard) (a : GAcct) : Nat :=
  match g.src with
  | .owner o => leNat a.owner o g.width
  | .exec => a.exec.toNat
  | .len => a.len
  | .lam => a.lam.toNat
  | .data o => leNat a.data o g.width

def AccountGuard.inside (g : AccountGuard) (a : GAcct) : Bool :=
  match g.src with
  | .data o => decide (o + g.width ≤ a.len)
  | _ => true

/-- A guard on data that the account does not have does not hold. -/
def AccountGuard.eval (g : AccountGuard) (a : GAcct) : Bool := g.inside a && g.test.run (g.value a)

def evalGuards (gs : Array AccountGuard) (a : GAcct) : Bool := gs.all (·.eval a)

/-! ## The chunks they read -/

def markRange (shift : UInt64) (mask : UInt64) (off : Nat) : Nat → UInt64
  | 0 => mask
  | n + 1 => markRange shift (chunkMark mask off.toUInt64 shift) (off + 1) n

def AccountGuard.mark (shift mask : UInt64) (g : AccountGuard) : UInt64 :=
  match g.src with
  | .data o => markRange shift mask o g.width
  | _ => mask

def guardChunks (shift : UInt64) (gs : Array AccountGuard) : UInt64 := gs.toList.foldl (AccountGuard.mark shift) 0

theorem markRange_keeps (shift b : UInt64) : ∀ (n : Nat) (mask : UInt64) (off : Nat), (mask &&& b) ≠ 0 → (markRange shift mask off n &&& b) ≠ 0
  | 0, _, _, h => h
  | n + 1, mask, off, h => markRange_keeps shift b n _ _ ((chunkMark_spec mask off.toUInt64 shift).2 b h)

theorem markRange_covers (shift : UInt64) : ∀ (n : Nat) (mask : UInt64) (off i : Nat), off ≤ i → i < off + n →
    (markRange shift mask off n &&& chunkBit i.toUInt64 shift) ≠ 0
  | 0, _, _, _, h1, h2 => absurd h2 (by omega)
  | n + 1, mask, off, i, h1, h2 => by
    by_cases e : i = off
    · subst e; exact markRange_keeps shift _ n _ _ (chunkMark_spec mask i.toUInt64 shift).1
    · exact markRange_covers shift n _ (off + 1) i (by omega) (by omega)

theorem mark_keeps (shift b mask : UInt64) (g : AccountGuard) (h : (mask &&& b) ≠ 0) : (g.mark shift mask &&& b) ≠ 0 := by
  unfold AccountGuard.mark
  split
  · exact markRange_keeps shift b _ _ _ h
  · exact h

theorem foldl_mark_keeps (shift b : UInt64) : ∀ (l : List AccountGuard) (mask : UInt64), (mask &&& b) ≠ 0 → (l.foldl (AccountGuard.mark shift) mask &&& b) ≠ 0
  | [], _, h => h
  | g :: l, mask, h => foldl_mark_keeps shift b l _ (mark_keeps shift b mask g h)

theorem foldl_mark_covers (shift : UInt64) {g : AccountGuard} {o i : Nat} (hs : g.src = .data o) (h1 : o ≤ i) (h2 : i < o + g.width) :
    ∀ (l : List AccountGuard) (mask : UInt64), g ∈ l → (l.foldl (AccountGuard.mark shift) mask &&& chunkBit i.toUInt64 shift) ≠ 0
  | [], _, h => absurd h List.not_mem_nil
  | k :: l, mask, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine foldl_mark_keeps shift _ l _ ?_
      simp only [AccountGuard.mark, hs]
      exact markRange_covers shift _ mask o i h1 h2
    · exact foldl_mark_covers shift hs h1 h2 l _ h

/-- **Every byte of data that a guard reads lies in a chunk of the mask.** -/
theorem guardChunks_covers {shift : UInt64} {gs : Array AccountGuard} {g : AccountGuard} (hg : g ∈ gs) {o i : Nat} (hs : g.src = .data o)
    (h1 : o ≤ i) (h2 : i < o + g.width) : (guardChunks shift gs &&& chunkBit i.toUInt64 shift) ≠ 0 :=
  foldl_mark_covers shift hs h1 h2 gs.toList 0 (Array.mem_toList_iff.mpr hg)

/-! ## Which guards a stamp can carry -/

/-- A stamp says nothing of the balance: a commit that changes nothing else writes no chunk. `hot`: chunks not worth a stamp. -/
def AccountGuard.stampable (hot shift : UInt64) (g : AccountGuard) : Bool :=
  match g.src with
  | .lam => false
  | .data _ => (g.mark shift 0 &&& hot) == 0
  | _ => true

/-- The guards for the stamp, and those to evaluate every time. -/
def partitionGuards (hot shift : UInt64) (gs : Array AccountGuard) : Array AccountGuard × Array AccountGuard :=
  (gs.filter (·.stampable hot shift), gs.filter (! ·.stampable hot shift))

def NoBalance (gs : Array AccountGuard) : Prop := ∀ g ∈ gs, g.src ≠ .lam

theorem partition_noBalance (hot shift : UInt64) (gs : Array AccountGuard) : NoBalance (partitionGuards hot shift gs).1 := by
  intro g hg e
  have := (Array.mem_filter.mp hg).2
  simp [AccountGuard.stampable, e] at this

theorem evalGuards_iff {gs : Array AccountGuard} {a : GAcct} : evalGuards gs a = true ↔ ∀ g ∈ gs, g.eval a = true := by
  unfold evalGuards; rw [Array.all_eq_true']

theorem partition_eval (hot shift : UInt64) (gs : Array AccountGuard) (a : GAcct) :
    evalGuards gs a = (evalGuards (partitionGuards hot shift gs).1 a && evalGuards (partitionGuards hot shift gs).2 a) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, evalGuards_iff, evalGuards_iff, evalGuards_iff]
  simp only [partitionGuards, Array.mem_filter]
  constructor
  · exact fun h => ⟨fun g hg => h g hg.1, fun g hg => h g hg.1⟩
  · intro h g hg
    cases e : g.stampable hot shift with
    | true => exact h.1 g ⟨hg, e⟩
    | false => exact h.2 g ⟨hg, by rw [e]; rfl⟩

/-! ## What does not change what they find -/

/-- The same owner, flags and length. -/
def SameHead (a b : GAcct) : Prop := HdrSame a.toAcctSt b.toAcctSt ∧ a.exec = b.exec

theorem SameHead.refl (a : GAcct) : SameHead a a := ⟨⟨fun _ => rfl, rfl⟩, rfl⟩
theorem SameHead.trans {a b c : GAcct} (h : SameHead a b) (k : SameHead b c) : SameHead a c :=
  ⟨⟨fun j => (h.1.1 j).trans (k.1.1 j), h.1.2.trans k.1.2⟩, h.2.trans k.2⟩

/-- `d` has the chunk of every byte in which the data of `a` and `b` differ. -/
def Dirtied (shift d : UInt64) (a b : GAcct) : Prop := ∀ o, a.data o ≠ b.data o → (d &&& chunkBit o.toUInt64 shift) ≠ 0

theorem leNat_congr {f k : Nat → UInt8} : ∀ (n off : Nat), (∀ i, off ≤ i → i < off + n → f i = k i) → leNat f off n = leNat k off n
  | 0, _, _ => rfl
  | n + 1, off, h => by
    simp only [leNat, h off (Nat.le_refl _) (by omega), leNat_congr n (off + 1) fun i h1 h2 => h i (by omega) (by omega)]

theorem eval_same {g : AccountGuard} {a b : GAcct} (hl : g.src ≠ .lam) (hh : SameHead b a)
    (hd : ∀ o i, g.src = .data o → o ≤ i → i < o + g.width → b.data i = a.data i) : g.eval b = g.eval a := by
  obtain ⟨⟨ho, hn⟩, he⟩ := hh
  unfold AccountGuard.eval AccountGuard.inside AccountGuard.value
  cases e : g.src with
  | owner o => simp only [leNat_congr g.width o fun i _ _ => ho i]
  | exec => simp only [he]
  | len => simp only [hn]
  | lam => exact absurd e hl
  | data o => simp only [hn, leNat_congr g.width o fun i h1 h2 => hd o i e h1 h2]

theorem evalGuards_of_disjoint {gs : Array AccountGuard} {a b : GAcct} {shift d : UInt64} (hp : NoBalance gs) (hh : SameHead b a)
    (hd : Dirtied shift d b a) (h0 : (guardChunks shift gs &&& d) = 0) (h : evalGuards gs a = true) : evalGuards gs b = true := by
  rw [evalGuards_iff] at h ⊢
  intro g hg
  rw [eval_same (hp g hg) hh fun o i hs h1 h2 => Classical.byContradiction fun hne =>
    hd i hne (chunks_disjoint_at _ d i.toUInt64 shift h0 (guardChunks_covers hg hs h1 h2))]
  exact h g hg

/-! ## One stamp -/

/-- The guards that a number names. -/
abbrev Registry := UInt64 → Option (Array AccountGuard)

/-- **The guards held on `A` at version `stampedVer`, and the account `B` has that version now: they hold on `B`.** `hver` is what the table of accounts
promises: a committed version is the name of one state. An account that is not committed (`overlay_`) never hits. -/
theorem versionStampedGuard_sound {R : Registry} {gs ks : Array AccountGuard} {A B : GAcct} {stampedSchema wantSchema stampedVer curVer chunks dirty : UInt64}
    (hs : R stampedSchema = some ks) (held : evalGuards ks A = true) (hw : R wantSchema = some gs)
    (hver : curVer ≠ overlay_ → stampedVer = curVer → B = A)
    (hok : guardMemoOk stampedSchema wantSchema stampedVer curVer chunks dirty false = true) : evalGuards gs B = true := by
  simp only [guardMemoOk, Bool.false_and, Bool.or_false, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, e⟩, ho⟩, hv⟩ := hok
  subst e
  rw [hver ho hv, ← Option.some.inj (hs.symm.trans hw)]; exact held

/-- **The same when the version is another**, as long as owner, flags and length are what they were and no chunk that the guards read is among those written
since. -/
theorem chunkScopedVersionGuard_sound {R : Registry} {gs ks : Array AccountGuard} {A B : GAcct}
    {stampedSchema wantSchema stampedVer curVer shift dirty : UInt64} {same : Bool}
    (hs : R stampedSchema = some ks) (held : evalGuards ks A = true) (hw : R wantSchema = some gs) (hp : NoBalance gs)
    (hver : curVer ≠ overlay_ → stampedVer = curVer → B = A) (hsame : same = true → SameHead B A) (hd : Dirtied shift dirty B A)
    (hok : guardMemoOk stampedSchema wantSchema stampedVer curVer (guardChunks shift gs) dirty same = true) : evalGuards gs B = true := by
  simp only [guardMemoOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, e⟩, ho⟩, hv⟩ := hok
  subst e
  have e := Option.some.inj (hs.symm.trans hw)
  subst e
  rcases hv with hv | ⟨h1, h2⟩
  · rw [hver ho hv]; exact held
  · exact evalGuards_of_disjoint hp (hsame h1) hd h2 held

/-! ## The stamp of a record of the table -/

structure Stamp where
  schema : UInt64 := 0
  ver : UInt64 := 0
  chunks : UInt64 := 0
  dirty : UInt64 := 0

/-- A record: the account, its version and its stamp. A lock is held for each step, so a step is one. -/
structure Rec where
  acct : GAcct
  ver : UInt64
  stamp : Stamp := {}

def Stamp.commit (s : Stamp) (same : Bool) (d : UInt64) : Stamp := if same then { s with dirty := s.dirty ||| d } else {}

/-- What the host asks: owner, flags and length were compared when they were written. -/
def Rec.hit (r : Rec) (want : UInt64) : Bool := guardMemoOk r.stamp.schema want r.stamp.ver r.ver r.stamp.chunks r.stamp.dirty true

/-- What may happen to a record. `shiftOf`: the size of a chunk goes by the length of the data. The version is a counter that does not come to its end. -/
inductive Step (R : Registry) (shiftOf : Nat → UInt64) : Rec → Rec → Prop
  /-- The guards were evaluated on this version, and held. -/
  | stamp {r : Rec} {id : UInt64} {gs : Array AccountGuard} (hid : R id = some gs) (hp : NoBalance gs) (held : evalGuards gs r.acct = true) :
      Step R shiftOf r { r with stamp := ⟨id, r.ver, guardChunks (shiftOf r.acct.len) gs, 0⟩ }
  /-- A transaction left `a`. `d`: the chunks that it wrote. -/
  | commit {r : Rec} {a : GAcct} {same : Bool} {d : UInt64} (hsame : same = true → SameHead a r.acct)
      (hd : same = true → Dirtied (shiftOf r.acct.len) d a r.acct) (hv : r.ver.toNat + 1 < overlay_.toNat) :
      Step R shiftOf r ⟨a, r.ver + 1, r.stamp.commit same d⟩
  /-- The record was filled anew, from another fork or for another account. -/
  | fill {r : Rec} {a : GAcct} (hv : r.ver.toNat + 1 < overlay_.toNat) : Step R shiftOf r ⟨a, r.ver + 1, {}⟩

inductive Run (R : Registry) (shiftOf : Nat → UInt64) : Rec → Rec → Prop
  | refl (r : Rec) : Run R shiftOf r r
  | tail {a b c : Rec} (h : Run R shiftOf a b) (s : Step R shiftOf b c) : Run R shiftOf a c

/-- What a stamp says of the account as it is. -/
def Good (R : Registry) (shiftOf : Nat → UInt64) (r : Rec) : Prop :=
  r.stamp.schema = 0 ∨ ∃ gs A, R r.stamp.schema = some gs ∧ NoBalance gs ∧ evalGuards gs A = true ∧ r.stamp.chunks = guardChunks (shiftOf A.len) gs ∧
    SameHead r.acct A ∧ Dirtied (shiftOf A.len) r.stamp.dirty r.acct A ∧ r.stamp.ver.toNat ≤ r.ver.toNat ∧ (r.stamp.ver = r.ver → r.acct = A)

theorem and_or (b x y : UInt64) : b &&& (x ||| y) = b &&& x ||| b &&& y := by
  refine UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i _ => ?_)
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_or_distrib_left]

theorem or_and_ne {x y b : UInt64} (h : (x &&& b) ≠ 0 ∨ (y &&& b) ≠ 0) : ((x ||| y) &&& b) ≠ 0 := by
  intro e
  rw [UInt64.and_comm, and_or, UInt64.or_eq_zero_iff, UInt64.and_comm b x, UInt64.and_comm b y] at e
  exact h.elim (fun h => h e.1) fun h => h e.2

theorem succ_ver {v : UInt64} (h : v.toNat + 1 < overlay_.toNat) : (v + 1).toNat = v.toNat + 1 := by
  have := overlay_.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)

theorem Good.step {R : Registry} {shiftOf : Nat → UInt64} {r s : Rec} (h : Good R shiftOf r) (st : Step R shiftOf r s) : Good R shiftOf s := by
  cases st with
  | stamp hid hp held =>
    exact .inr ⟨_, _, hid, hp, held, rfl, .refl _, fun _ hne => absurd rfl hne, Nat.le_refl _, fun _ => rfl⟩
  | fill hv => exact .inl rfl
  | @commit a same d hsame hd hv =>
    cases same with
    | false => exact .inl rfl
    | true =>
      rcases h with h | ⟨gs, A, h1, h2, h3, h4, h5, h6, h7, _⟩
      · exact .inl h
      · have len : r.acct.len = A.len := h5.1.2
        refine .inr ⟨gs, A, h1, h2, h3, h4, (hsame rfl).trans h5, fun o hne => or_and_ne ?_, ?_, fun e => ?_⟩
        · by_cases e : a.data o = r.acct.data o
          · exact .inl (h6 o (e ▸ hne))
          · exact .inr (len ▸ hd rfl o e)
        · show r.stamp.ver.toNat ≤ (r.ver + 1).toNat
          rw [succ_ver hv]; omega
        · have e : r.stamp.ver.toNat = (r.ver + 1).toNat := congrArg UInt64.toNat e
          rw [succ_ver hv] at e; omega

theorem Good.run {R : Registry} {shiftOf : Nat → UInt64} {r s : Rec} (h : Good R shiftOf r) (k : Run R shiftOf r s) : Good R shiftOf s := by
  induction k with
  | refl => exact h
  | tail _ st ih => exact ih.step st

theorem Good.hit {R : Registry} {shiftOf : Nat → UInt64} {r : Rec} (h : Good R shiftOf r) {want : UInt64} {gs : Array AccountGuard}
    (hw : R want = some gs) (hit : r.hit want = true) : evalGuards gs r.acct = true := by
  have e : r.stamp.schema = want ∧ want ≠ 0 := by
    simp only [Rec.hit, guardMemoOk, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hit
    exact ⟨hit.1.1.2, hit.1.1.1⟩
  rcases h with h | ⟨ks, A, h1, h2, h3, h4, h5, h6, _, h8⟩
  · exact absurd (e.1.symm.trans h) e.2
  · have k := Option.some.inj ((e.1 ▸ h1).symm.trans hw)
    subst k
    rw [Rec.hit, h4] at hit
    exact chunkScopedVersionGuard_sound h1 h3 hw h2 (fun _ e => h8 e) (fun _ => h5) h6 hit

/-- **Whatever happened to a record since it had no stamp, a hit means that the guards hold for the account as it is.** -/
theorem Run.hit_sound {R : Registry} {shiftOf : Nat → UInt64} {a : GAcct} {v : UInt64} {r : Rec} (k : Run R shiftOf ⟨a, v, {}⟩ r)
    {want : UInt64} {gs : Array AccountGuard} (hw : R want = some gs) (hit : r.hit want = true) : evalGuards gs r.acct = true :=
  (Good.run (.inl rfl) k).hit hw hit

/-- **So only the guards that no stamp carries are left to evaluate.** -/
theorem Run.hit_partition {R : Registry} {shiftOf : Nat → UInt64} {a : GAcct} {v : UInt64} {r : Rec} (k : Run R shiftOf ⟨a, v, {}⟩ r)
    {want hot shift : UInt64} {gs : Array AccountGuard} (hw : R want = some (partitionGuards hot shift gs).1) (hit : r.hit want = true) :
    evalGuards gs r.acct = evalGuards (partitionGuards hot shift gs).2 r.acct := by
  rw [partition_eval hot shift, k.hit_sound hw hit, Bool.true_and]

/-! ## Swaps next to the guards -/

/-- Commits one after the other: what each left, and the chunks that it wrote. -/
def Rec.commits (r : Rec) (l : List (GAcct × UInt64)) : Rec := l.foldl (fun r q => ⟨q.1, r.ver + 1, r.stamp.commit true q.2⟩) r

/-- The fold assumes unchanged headers and takes the dirty masks as supplied.
    A hit survives while the counter stays below `overlay_` and both the prior
    dirt and all supplied writes miss the guarded chunks. For the link to
    actual table steps see `hit_commits_run`. -/
theorem hit_commits (want : UInt64) : ∀ (l : List (GAcct × UInt64)) (r : Rec), (∀ q ∈ l, (r.stamp.chunks &&& q.2) = 0) →
    r.ver.toNat + l.length < overlay_.toNat → (r.stamp.chunks &&& r.stamp.dirty) = 0 → r.hit want = true → (r.commits l).hit want = true
  | [], _, _, _, _, h => h
  | q :: l, r, hl, hv, h0, h => by
    have hv1 : r.ver.toNat + 1 < overlay_.toNat := by simp only [List.length_cons] at hv; omega
    have h1 : (r.stamp.chunks &&& (r.stamp.dirty ||| q.2)) = 0 := by
      rw [and_or, h0, hl q (List.mem_cons_self ..)]; rfl
    refine hit_commits want l ⟨q.1, r.ver + 1, r.stamp.commit true q.2⟩ (fun k hk => hl k (List.mem_cons_of_mem _ hk)) ?_ h1 ?_
    · show (r.ver + 1).toNat + l.length < _
      rw [succ_ver hv1]; simp only [List.length_cons] at hv; omega
    · simp only [Rec.hit, guardMemoOk, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
      have hne : r.ver + 1 ≠ overlay_ := fun e => by
        have := congrArg UInt64.toNat e; rw [succ_ver hv1] at this; omega
      simp only [Rec.hit, guardMemoOk, Stamp.commit, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨⟨h.1.1, hne⟩, .inr ⟨trivial, h1⟩⟩

/-- Evidence for the `true` argument of each `Stamp.commit` in `Rec.commits`,
    and coverage of the bytes changed since the immediately preceding account. -/
def ValidChanges (shiftOf : Nat → UInt64) : GAcct → List (GAcct × UInt64) → Prop
  | _, [] => True
  | a, (b, d) :: l =>
    SameHead b a ∧ Dirtied (shiftOf a.len) d b a ∧ ValidChanges shiftOf b l

theorem hit_commits_run {R : Registry} {shiftOf : Nat → UInt64} {first r : Rec}
    {want : UInt64} {l : List (GAcct × UInt64)}
    (run : Run R shiftOf first r) (valid : ValidChanges shiftOf r.acct l)
    (fresh : ∀ q ∈ l, (r.stamp.chunks &&& q.2) = 0)
    (room : r.ver.toNat + l.length < overlay_.toNat)
    (clean : (r.stamp.chunks &&& r.stamp.dirty) = 0) (hit : r.hit want = true) :
    Run R shiftOf first (r.commits l) ∧ (r.commits l).hit want = true := by
  refine ⟨?_, hit_commits want l r fresh room clean hit⟩
  clear hit clean fresh
  induction l generalizing r with
  | nil => exact run
  | cons q l ih =>
    obtain ⟨a, d⟩ := q
    obtain ⟨hs, hd, tail⟩ := valid
    rw [List.length_cons] at room
    have hv : r.ver.toNat + 1 < overlay_.toNat := by omega
    have step : Step R shiftOf r ⟨a, r.ver + 1, r.stamp.commit true d⟩ :=
      .commit (fun _ => hs) (fun _ => hd) hv
    exact ih (.tail run step) tail (by
      show (r.ver + 1).toNat + l.length < overlay_.toNat
      rw [succ_ver hv]
      omega)

/-! ## A pool -/

namespace Witness

/-- 128 bytes: a discriminator and a mint in chunk 0, the reserve in chunk 1. -/
def pool (reserve : UInt8) : GAcct := { lam := 7, owner := fun _ => 9, len := 128, data := fun o => if o = 64 then reserve else 3, exec := false }

def guards : Array AccountGuard :=
  #[⟨.owner 0, 32, .eq (leNat (fun _ => 9) 0 32)⟩, ⟨.len, 0, .eq 128⟩, ⟨.exec, 0, .eq 0⟩, ⟨.data 0, 8, .eq (leNat (fun _ => 3) 0 8)⟩,
    ⟨.data 8, 32, .eq (leNat (fun _ => 3) 0 32)⟩, ⟨.data 64, 8, .ge 1⟩, ⟨.lam, 0, .ge 1⟩]

def parts := partitionGuards 2 6 guards
def registry : Registry := fun i => if i = 1 then some parts.1 else none

theorem parts_sizes : parts.1.size = 5 ∧ parts.2.size = 2 ∧ guardChunks 6 parts.1 = 1 := by decide +kernel
theorem held : evalGuards guards (pool 1) = true := by decide +kernel

def start : Rec := ⟨pool 1, 5, ⟨1, 5, guardChunks 6 parts.1, 0⟩⟩
def swaps (n : Nat) : List (GAcct × UInt64) := (List.range n).map fun i => (pool (i + 2).toUInt8, 2)

/-- A hundred swaps later the version is another, and the stamp still answers. -/
theorem swaps_hit : (start.commits (swaps 100)).ver = 105 ∧ (start.commits (swaps 100)).hit 1 = true := by decide +kernel

/-- One write to chunk 0, or another owner or length, and it does not. Neither does another schema. -/
theorem header_misses : (start.commits [(pool 1, 1)]).hit 1 = false ∧ (⟨pool 1, 6, start.stamp.commit false 0⟩ : Rec).hit 1 = false ∧ start.hit 2 = false := by
  decide +kernel

/-- The stamp and the swaps are steps of the table, so `Run.hit_sound` speaks of them. -/
theorem stamped : Run registry (fun _ => 6) ⟨pool 1, 5, {}⟩ start :=
  .tail (.refl _) (.stamp (id := 1) (gs := parts.1) rfl (partition_noBalance 2 6 guards) (by decide +kernel))

theorem swap_step (r : Rec) (x y : UInt8) (hr : r.acct = pool x) (hv : r.ver.toNat + 1 < overlay_.toNat) :
    Step registry (fun _ => 6) r ⟨pool y, r.ver + 1, r.stamp.commit true 2⟩ := by
  refine .commit (fun _ => ?_) (fun _ o hne => ?_) hv
  · rw [hr]; exact ⟨⟨fun _ => rfl, rfl⟩, rfl⟩
  · rw [hr] at hne
    by_cases e : o = 64
    · subst e; decide
    · exact absurd (by simp [pool, e]) hne

/-- The reserve changes twice in chunk 1 while the five guards on chunk 0
    keep answering from the stamp at version 5. -/
theorem two_swaps :
    let r := start.commits [(pool 2, 2), (pool 3, 2)]
    Run registry (fun _ => 6) ⟨pool 1, 5, {}⟩ r ∧ r.hit 1 = true ∧
      r.ver = 7 ∧ r.acct.data 64 ≠ start.acct.data 64 ∧ evalGuards parts.1 r.acct = true := by
  have dirty : ∀ x y, Dirtied 6 2 (pool x) (pool y) := by
    intro x y o h
    by_cases e : o = 64
    · subst e; decide
    · exact absurd (by simp [pool, e]) h
  have ok : ValidChanges (fun _ => 6) start.acct [(pool 2, 2), (pool 3, 2)] :=
    ⟨⟨⟨fun _ => rfl, rfl⟩, rfl⟩, dirty 2 1,
     ⟨⟨fun _ => rfl, rfl⟩, rfl⟩, dirty 3 2, trivial⟩
  obtain ⟨run, hit⟩ := hit_commits_run (want := 1) stamped ok
    (by intro q h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨run, hit, by decide +kernel, by decide +kernel, run.hit_sound rfl hit⟩

#trjitt_verify_axioms two_swaps
#trjitt_verify_axioms hit_commits_run

end Witness

#trjitt_verify_axioms guardChunks_covers
#trjitt_verify_axioms partition_eval
#trjitt_verify_axioms versionStampedGuard_sound
#trjitt_verify_axioms chunkScopedVersionGuard_sound
#trjitt_verify_axioms Run.hit_sound
#trjitt_verify_axioms Run.hit_partition
#trjitt_verify_axioms hit_commits
#trjitt_verify_axioms Witness.swaps_hit
#trjitt_verify_axioms Witness.header_misses
#trjitt_verify_axioms Witness.stamped
#trjitt_verify_axioms Witness.swap_step

end Trjitt.Decompile.VersionGuardMemo
