-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeSound
import Trjitt.Decompile.ShiftTapeSound

/-!
# Many transactions, one commit

A host runs a chain of transactions that wait for each other on copies of its own: it copies an account when the first of them
names it, runs one after the other on the copies, on a kept path where one holds and in full where none does, and commits
the copies once, at the end. Nothing reaches the shared accounts in between.

* `Bank`, `AcctSt`: the accounts between transactions. One without lamports is gone, whatever its bytes were.
* `Tx`: a transaction. `run` is what the runtime does with it, and the measure of everything here. `path` is a kept path for it.
* `Member`: that path with what the host puts in the tape's memory: which account each of the transaction's is (`acct`), and the
  message, the clock and the limit (`own`). `view` is the tape's memory on a bank.
* `Member.describes`: where the accounts have the shape the path was certified for, `run` takes the fee and runs the
  instructions on the reference machine. That is what a transaction of this shape is; the host compares the shape.
* `Priv`: the host's copies. `Priv.over` is what a commit of them leaves.
* `window`: the chain on the copies. `window_serial`: **committed once, it leaves the accounts, the units and the errors that running
  every transaction in full and committing each would have left**, and it stops where that would.

So a path needs no trust in who recorded it, and a chain none in who joined it. What a path computes is a tape here. That the
code of the paths does what the tapes do is another matter: `TapeMachine.lean`, and `SkewWindow.lean` for a whole window.
-/

namespace Trjitt.Decompile.PathWindow
open Sbpf FissionCert

theorem certifyFissionTape_shape {Ps : Array Prog} {c : Cert} (hc : certifyFissionTape Ps c = true) : shapeOk c.shape = true := by
  by_cases h : shapeOk c.shape = true
  · exact h
  · exfalso
    have e : (certifyTM Ps c).run {} = .error "accounts" := by
      unfold certifyTM envTM ensure
      rw [ite_eq_left (certifyFissionTape_form hc), ite_eq_right h]
      rfl
    unfold certifyFissionTape certify? at hc
    rw [e] at hc
    cases hc

/-! ## Accounts between transactions -/

/-- An account. What lies past the 32 bytes of the owner and past the data is zero. -/
structure AcctSt where
  lam : UInt64
  owner : Nat → UInt8
  len : Nat
  data : Nat → UInt8

def AcctSt.gone : AcctSt := ⟨0, fun _ => 0, 0, fun _ => 0⟩

abbrev Bank := Nat → AcctSt

/-- Account `t` as a run left the memory `M`; owner and length are read from `I`. -/
def readAcct (M I : Mem) (t : Nat) : AcctSt :=
  if lamOf M t = 0 then .gone
  else ⟨lamOf M t, fun j => if j < 32 then I (metaAt t + j) else 0, lenOf I t, fun o => if o < lenOf I t then M (t * 2 ^ 24 + 8 + o) else 0⟩

/-! ## A path and what it is run on -/

/-- What a transaction came to: its compute units, and the error of the instruction that failed. -/
structure Receipt where
  units : Nat
  err : Option UInt64
  deriving DecidableEq, Repr

/-- A certified path on one transaction. -/
structure Member where
  Ps : Array Prog
  cert : Cert
  acct : Nat → Nat
  own : Mem
  fee : UInt64
  /-- The system calls. -/
  base : Handlers

namespace Member

def size (m : Member) : Nat := m.cert.shape.accts.size
def limit (m : Member) : Nat := (readM m.own limitAt .b8).toNat

/-- The tape's memory: the accounts, and the host's part. -/
def view (m : Member) (B : Bank) : Mem := fun a =>
  let s := a / 2 ^ 24
  let o := a % 2 ^ 24
  if s < m.size then
    if o < 8 then byteOf (B (m.acct s)).lam o else if o - 8 < (B (m.acct s)).len then (B (m.acct s)).data (o - 8) else 0
  else if s = 192 then
    if o / 40 < m.size then if o % 40 < 32 then (B (m.acct (o / 40))).owner (o % 40) else byteOf (B (m.acct (o / 40))).len.toUInt64 (o % 40 - 32)
    else (m.cert.shape.known a).getD 0
  else m.own a

/-- The accounts have the shape's owners and lengths. -/
def fits (m : Member) (B : Bank) : Bool := (List.range m.size).all fun t =>
  (B (m.acct t)).len == (m.cert.shape.acct t).dlen && (List.range 32).all fun j => (B (m.acct t)).owner j == (m.cert.shape.acct t).owner.get! j

/-- The fee, taken from the first account before anything runs, and kept whatever happens. -/
def pay (m : Member) (B : Bank) : Option Bank :=
  let A := B (m.acct 0)
  if m.fee ≤ A.lam then some fun g => if g = m.acct 0 then (if A.lam - m.fee = 0 then .gone else { A with lam := A.lam - m.fee }) else B g else none

/-- `f t` for the bank account that is the transaction's `t`. -/
def writeBack (m : Member) (B : Bank) (f : Nat → AcctSt) : Bank := fun g =>
  match (List.range m.size).find? fun t => m.acct t == g with
  | some t => f t
  | none => B g

/-- **The instructions on the reference machine**, on accounts of the shape's form: every program on `Sbpf.runFuel`, with the calls
between them. A transaction that fails leaves the accounts as they were. `none`: it is one that is not modelled. -/
def reference (m : Member) (B : Bank) : Option (Bank × Receipt) :=
  let V := m.view B
  match runIxs m.cert.shape V m.Ps m.base m.limit 0 m.cert.shape.ixs.toList V m.limit with
  | some (.done M cu) => some (m.writeBack B (readAcct M M), ⟨(m.limit - cu).toNat, none⟩)
  | some (.failed _ r cu) => some (B, ⟨(m.limit - cu).toNat, some r⟩)
  | none => none

/-- **The path**: the fee, the comparison of the shape, the tape. `none`: it does not hold. -/
def onPath (m : Member) (B : Bank) : Option (Bank × Receipt) :=
  (m.pay B).bind fun B => if m.fits B then
      (evalTape m.Ps m.cert.tape (m.view B)).map fun (M, u) =>
        if m.cert.code = 0 then (m.writeBack B (readAcct M (m.view B)), ⟨u.toNat, none⟩) else (B, ⟨u.toNat, some m.cert.code⟩)
    else none

/-- What has to be so for a path to be used. `accepted`, `guarded`: the check, all of which a 1 of `trjitt_certify_fission_tape` says
(`accepted_words`). The rest is of the host: the addresses differ, the limit is one, and the system calls keep their contracts, on the
clock it put in the memory. -/
structure Ok (m : Member) : Prop where
  accepted : certifyFissionTape m.Ps m.cert = true
  guarded : limitGuarded m.cert.tape = true
  keys : Distinct m.cert.shape m.own
  budget : m.limit < 2 ^ 40
  calls : ∀ P ∈ m.Ps, ∀ n, BaseOk m.cert.shape m.own P (m.base P n)

/-- What a 1 of the C interface says of the words it was asked about. -/
theorem accepted_words {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w = 1) :
    ∃ c, parse w = .ok c ∧ certifyFissionTape Ps c = true ∧ limitGuarded c.tape = true := by
  unfold certifyWords at h
  split at h
  · rename_i c hc
    split at h
    · rename_i h1; rw [Bool.and_eq_true] at h1; exact ⟨c, hc, h1⟩
    · cases h
  · cases h

/-! ## The memory of a tape -/

variable {m : Member} {B : Bank}

theorem Ok.shape (h : m.Ok) : m.size ≤ 125 ∧ ∀ t, t < m.size → (m.cert.shape.acct t).dlen + 8 ≤ 2 ^ 24 := by
  have hs := certifyFissionTape_shape h.accepted
  unfold shapeOk at hs
  rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at hs
  refine ⟨hs.1, fun t ht => ?_⟩
  have := of_decide_eq_true (hs.2 t ht)
  unfold Shape.acct
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht]

/-- The host's part does not depend on the bank. -/
theorem view_own (hs : m.size ≤ 125) {a : Nat} (h1 : 125 ≤ a / 2 ^ 24) (h2 : a / 2 ^ 24 ≠ 192) : m.view B a = m.own a := by
  unfold view
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right h2]

theorem fits_at (h : m.fits B = true) {t : Nat} (ht : t < m.size) : (B (m.acct t)).len = (m.cert.shape.acct t).dlen ∧
    ∀ j, j < 32 → (B (m.acct t)).owner j = (m.cert.shape.acct t).owner.get! j := by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
  exact ⟨this.1, fun j hj => beq_iff_eq.mp (this.2 j (List.mem_range.mpr hj))⟩

/-- What the shape says of a byte is what lies there. -/
theorem start_view (hs : m.size ≤ 125) (h : m.fits B = true) : m.cert.shape.start (m.view B) = m.view B := by
  funext a
  unfold Shape.start
  cases hk : m.cert.shape.known a with
  | none => rfl
  | some b =>
    rw [Option.getD_some]
    have hk' := hk
    unfold Shape.known at hk
    dsimp only at hk
    unfold view
    dsimp only
    by_cases h192 : a / 2 ^ 24 = 192
    · rw [ite_eq_left h192] at hk
      by_cases hz : a / 2 ^ 24 < m.size
      · omega
      · rw [ite_eq_right hz, ite_eq_left h192]
        split
        · rename_i ht
          obtain ⟨f1, f2⟩ := fits_at h ht
          injection hk with hk
          rw [← hk]
          split
          · rename_i hj; rw [f2 _ hj]
          · rw [f1]
        · rw [hk', Option.getD_some]
    · rw [ite_eq_right h192] at hk
      split at hk
      · rename_i hc
        injection hk with hk
        have hc1 : a / 2 ^ 24 < m.size := hc.1
        rw [ite_eq_left hc1, ite_eq_right (by omega), ite_eq_right (by rw [(fits_at h hc1).1]; omega), hk]
      · cases hk

theorem view_meta (hs : m.size ≤ 125) {t j : Nat} (ht : t < m.size) (hj : j < 40) :
    m.view B (metaAt t + j) = if j < 32 then (B (m.acct t)).owner j else byteOf (B (m.acct t)).len.toUInt64 (j - 32) := by
  obtain ⟨e1, e2⟩ : (metaAt t + j) / 2 ^ 24 = 192 ∧ (metaAt t + j) % 2 ^ 24 = 40 * t + j := by unfold metaAt; omega
  unfold view
  dsimp only
  rw [e1, e2, ite_eq_right (by omega), ite_eq_left rfl, show (40 * t + j) / 40 = t by omega, show (40 * t + j) % 40 = j by omega, ite_eq_left ht]

theorem lenOf_view (hs : m.size ≤ 125) {t : Nat} (ht : t < m.size) (hl : (B (m.acct t)).len < 2 ^ 64) : lenOf (m.view B) t = (B (m.acct t)).len := by
  have e : readM (m.view B) (metaAt t + 32) .b8 = (B (m.acct t)).len.toUInt64 := by
    refine (readM_ext fun i hi => ?_).trans (readM_put (m.view B) (metaAt t + 32) (B (m.acct t)).len.toUInt64)
    rw [show metaAt t + 32 + i = metaAt t + (32 + i) by omega, view_meta hs ht (by omega), ite_eq_right (by omega), show 32 + i - 32 = i by omega]
    unfold writeM
    rw [ite_eq_left ⟨by omega, by show _ < _ + 8; omega⟩, show metaAt t + (32 + i) - (metaAt t + 32) = i by omega]
  unfold lenOf
  rw [e]
  exact Nat.mod_eq_of_lt hl

theorem writeBack_congr {f f' : Nat → AcctSt} (h : ∀ t, t < m.size → f t = f' t) : m.writeBack B f = m.writeBack B f' := by
  funext g
  unfold writeBack
  split
  · rename_i t ht
    exact h t (List.mem_range.mp (List.mem_of_find?_eq_some ht))
  · rfl

theorem writeBack_other {f : Nat → AcctSt} {g : Nat} (h : ∀ t, t < m.size → m.acct t ≠ g) : m.writeBack B f g = B g := by
  unfold writeBack
  split
  · rename_i t ht
    have e := List.find?_some ht
    exact absurd (beq_iff_eq.mp e) (h t (List.mem_range.mp (List.mem_of_find?_eq_some ht)))
  · rfl

/-- Accounts that are the same to a certificate are the same. -/
theorem readAcct_same (hs : m.size ≤ 125) (hf : m.fits B = true) {M' Mf : Mem} (h : SameAccts m.cert.shape (m.view B) M' Mf) (hd : ∀ t, t < m.size → (m.cert.shape.acct t).dlen + 8 ≤ 2 ^ 24)
    {t : Nat} (ht : t < m.size) : readAcct M' (m.view B) t = readAcct Mf Mf t := by
  obtain ⟨h1, h2⟩ := h t ht
  unfold readAcct
  rw [h1]
  split
  · rfl
  · rename_i hne
    obtain ⟨h3, h4⟩ := h2 hne
    rw [start_view hs hf] at h3
    have el : lenOf Mf t = lenOf (m.view B) t := by
      unfold lenOf
      exact congrArg UInt64.toNat (readM_ext fun i hi => by rw [Nat.add_assoc]; exact h3 (32 + i) (by omega))
    have ed : lenOf (m.view B) t = (m.cert.shape.acct t).dlen := by
      have := hd t ht
      rw [lenOf_view hs ht (by rw [(fits_at hf ht).1]; omega), (fits_at hf ht).1]
    rw [el]
    congr 1
    · funext j; split
      · rw [h3 j (by omega)]
      · rfl
    · funext o; split
      · rw [h4 o (by omega)]
      · rfl

/-! ## One transaction -/

theorem keyOf_view (hs : m.size ≤ 125) {t j : Nat} (ht : t < m.size) (hj : j < 32) : keyOf m.cert.shape (m.view B) t j = keyOf m.cert.shape m.own t j := by
  unfold keyOf
  split
  · rfl
  · have e : (keyAt t + j) / 2 ^ 24 = 126 := by unfold keyAt; omega
    exact view_own hs (by omega) (by omega)

theorem limit_view (hs : m.size ≤ 125) : (readM (m.view B) limitAt .b8).toNat = m.limit := by
  unfold limit
  refine congrArg UInt64.toNat (readM_ext fun i hi => ?_)
  have e : (limitAt + i) / 2 ^ 24 = 127 := by unfold limitAt clockAt; omega
  exact view_own hs (by omega) (by omega)

theorem calls_view (hs : m.size ≤ 125) {P : Prog} {sys : SyscallHandler} (h : BaseOk m.cert.shape m.own P sys) : BaseOk m.cert.shape (m.view B) P sys := by
  obtain ⟨⟨sv, h1, h2, b, h3, h4, h5⟩, h6, h7, h8⟩ := h
  refine ⟨⟨sv, h1, h2, b, h3, h4, fun j hj => ?_⟩, h6, h7, h8⟩
  have e : (clockAt + j) / 2 ^ 24 = 127 := by unfold clockAt; omega
  rw [h5 j hj, view_own hs (by omega) (by omega)]

/-- **Where the path holds, the reference machine comes to the same**: accounts, units and error. -/
theorem onPath_reference (h : m.Ok) {r : Bank × Receipt} (hp : m.onPath B = some r) : ∃ B1, m.pay B = some B1 ∧ m.fits B1 = true ∧ m.reference B1 = some r := by
  unfold onPath at hp
  cases hpay : m.pay B with
  | none => rw [hpay] at hp; cases hp
  | some B1 =>
    rw [hpay, Option.bind_some] at hp
    split at hp
    case isFalse => cases hp
    rename_i hf
    refine ⟨B1, rfl, hf, ?_⟩
    rw [Option.map_eq_some_iff] at hp
    obtain ⟨⟨M', u⟩, ht, hr⟩ := hp
    obtain ⟨hs, hd⟩ := h.shape
    have hu : u.toNat ≤ m.limit := by rw [← limit_view (B := B1) hs]; exact UInt64.le_iff_toNat_le.mp (limitGuarded_sound (certifyFissionTape_form h.accepted) h.guarded ht)
    have hP := certifyFissionTape_budget (base := m.base) (fuel := m.limit) h.accepted (fun P hP n => calls_view (B := B1) hs (h.calls P hP n))
      (fun t v h1 h2 e => h.keys t v h1 h2 fun j hj => by have := e j hj; rwa [keyOf_view hs h1 hj, keyOf_view hs h2 hj] at this) ht hu h.budget (Nat.le_refl _)
    have cu : ((m.limit : Int) - (m.limit - u.toNat)).toNat = u.toNat := by omega
    unfold Promise at hP
    dsimp only at hP
    rw [start_view hs hf] at hP
    unfold reference
    dsimp only at hr ⊢
    rcases hP with ⟨h0, Mf, e, hsame⟩ | ⟨⟨k, e⟩, -, h0⟩
    · rw [e]
      dsimp only
      rw [ite_eq_left h0] at hr
      rw [cu, ← hr, writeBack_congr fun t ht => (readAcct_same hs hf hsame hd ht).symm]
    · rw [e]
      dsimp only
      rw [ite_eq_right h0] at hr
      rw [cu, ← hr]

end Member

/-- A transaction. -/
structure Tx where
  /-- What the runtime does with it. `none`: the block may not hold it. -/
  run : Bank → Option (Bank × Receipt)
  /-- The accounts it names. -/
  names : Nat → Bool
  path : Option Member

/-- **When `path` is one for this transaction.** `describes`: once the fee is taken, on accounts of the path's shape, the transaction is
the shape's instructions. -/
structure Tx.Ok (t : Tx) : Prop where
  keeps : ∀ {B r}, t.run B = some r → ∀ g, t.names g = false → r.1 g = B g
  member : ∀ {m}, t.path = some m → m.Ok
  describes : ∀ {m B B1 r}, t.path = some m → m.pay B = some B1 → m.fits B1 = true → m.reference B1 = some r → t.run B = some r

/-! ## The window -/

/-- The host's copies of accounts. -/
abbrev Priv := Nat → Option AcctSt

/-- The bank `B` with the copies in place: what the next transaction sees, and what a commit leaves. -/
def Priv.over (o : Priv) (B : Bank) : Bank := fun g => (o g).getD (B g)

/-- The copies of the accounts `names` are now as in `B'`. -/
def Priv.take (o : Priv) (names : Nat → Bool) (B' : Bank) : Priv := fun g => if names g then some (B' g) else o g

/-- One transaction on the copies: on its path if that holds, else in full. -/
def Tx.step (t : Tx) (B : Bank) (o : Priv) : Option (Priv × Receipt) :=
  match t.path.bind fun m => m.onPath (o.over B) with
  | some (B', r) => some (o.take t.names B', r)
  | none => (t.run (o.over B)).map fun (B', r) => (o.take t.names B', r)

theorem Priv.take_over {o : Priv} {names : Nat → Bool} {B B' : Bank} (h : ∀ g, names g = false → B' g = o.over B g) : (o.take names B').over B = B' := by
  funext g
  unfold Priv.over Priv.take
  cases hg : names g with
  | true => simp
  | false => simpa [Priv.over] using (h g hg).symm

theorem Tx.path_run {t : Tx} (h : t.Ok) {B : Bank} {r : Bank × Receipt} (hp : (t.path.bind fun m => m.onPath B) = some r) : t.run B = some r := by
  rw [Option.bind_eq_some_iff] at hp
  obtain ⟨m, hm, hp⟩ := hp
  obtain ⟨B1, h1, h2, h3⟩ := Member.onPath_reference (h.member hm) hp
  exact h.describes hm h1 h2 h3

/-- **One transaction on the copies is that transaction.** -/
theorem Tx.step_run {t : Tx} (h : t.Ok) (B : Bank) (o : Priv) : (t.step B o).map (fun (o', r) => (o'.over B, r)) = t.run (o.over B) := by
  unfold Tx.step
  split
  · rename_i B' r hp
    have hr := t.path_run h hp
    rw [hr, Option.map_some]
    exact congrArg (fun x => some (x, r)) (Priv.take_over (h.keeps hr))
  · cases hr : t.run (o.over B) with
    | none => rfl
    | some r => exact congrArg (fun x => some (x, r.2)) (Priv.take_over (h.keeps hr))

/-- Every transaction in full, each committed before the next. -/
def serial : List Tx → Bank → Option (Bank × List Receipt)
  | [], B => some (B, [])
  | t :: ts, B => (t.run B).bind fun (B, r) => (serial ts B).map fun (B, rs) => (B, r :: rs)

/-- The chain on the copies. `B` is only read. -/
def window (B : Bank) : List Tx → Priv → Option (Priv × List Receipt)
  | [], o => some (o, [])
  | t :: ts, o => (t.step B o).bind fun (o, r) => (window B ts o).map fun (o, rs) => (o, r :: rs)

/-- **A window committed once is its transactions one after the other.** -/
theorem window_serial (B : Bank) : ∀ (ts : List Tx), (∀ t ∈ ts, t.Ok) → ∀ o : Priv, (window B ts o).map (fun (o', rs) => (o'.over B, rs)) = serial ts (o.over B)
  | [], _, o => rfl
  | t :: ts, h, o => by
    unfold window serial
    rw [← t.step_run (h t (List.mem_cons_self ..)) B o]
    cases t.step B o with
    | none => rfl
    | some q =>
      obtain ⟨o1, r⟩ := q
      simp only [Option.bind_some, Option.map_some]
      rw [← window_serial B ts (fun u hu => h u (List.mem_cons_of_mem _ hu)) o1]
      cases window B ts o1 <;> rfl

/-- The same from no copies at all: guards that held, transaction by transaction, on accounts nobody else saw, give what the block says. -/
theorem window_commit {B : Bank} {ts : List Tx} (h : ∀ t ∈ ts, t.Ok) {o : Priv} {rs : List Receipt} (hw : window B ts (fun _ => none) = some (o, rs)) :
    serial ts B = some (o.over B, rs) := by
  have := window_serial B ts h fun _ => none
  rw [hw] at this
  exact this.symm

/-- A commit writes accounts only that some transaction of the window names. -/
theorem window_names {B : Bank} : ∀ {ts : List Tx} {o o' : Priv} {rs : List Receipt}, window B ts o = some (o', rs) → ∀ g, (∀ t ∈ ts, t.names g = false) → o' g = o g
  | [], o, o', rs, h, g, _ => by cases h; rfl
  | t :: ts, o, o', rs, h, g, hg => by
    unfold window at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨o1, r⟩, h1, h2⟩ := h
    rw [Option.map_eq_some_iff] at h2
    obtain ⟨⟨o2, rs'⟩, h2, h3⟩ := h2
    cases h3
    rw [window_names h2 g fun u hu => hg u (List.mem_cons_of_mem _ hu)]
    unfold Tx.step at h1
    have ht := hg t (List.mem_cons_self ..)
    split at h1
    · cases h1; simp [Priv.take, ht]
    · rw [Option.map_eq_some_iff] at h1
      obtain ⟨q, -, h1⟩ := h1
      cases h1; simp [Priv.take, ht]

/-! ## A transaction that is all shape -/

/-- The transaction whose run is the reference machine's on accounts of the shape, and nothing else. -/
def Member.tx (m : Member) : Tx where
  run B := (m.pay B).bind fun B1 => if m.fits B1 then m.reference B1 else none
  names g := (g == m.acct 0) || (List.range m.size).any fun t => m.acct t == g
  path := some m

theorem Member.tx_ok {m : Member} (h : m.Ok) : m.tx.Ok where
  member e := by cases e; exact h
  describes e h1 h2 h3 := by cases e; simp [Member.tx, h1, h2, h3]
  keeps {B r} hr g hg := by
    simp only [Member.tx, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false, List.mem_range, beq_iff_eq] at hr hg
    rw [Option.bind_eq_some_iff] at hr
    obtain ⟨B1, hp, hr⟩ := hr
    split at hr
    case isFalse => cases hr
    have e1 : B1 g = B g := by
      unfold Member.pay at hp
      dsimp only at hp
      split at hp
      · cases hp; exact ite_eq_right hg.1
      · cases hp
    rw [← e1]
    unfold Member.reference at hr
    dsimp only at hr
    split at hr
    · cases hr; exact writeBack_other fun t ht => hg.2 t ht
    · cases hr; rfl
    · cases hr

#trjitt_verify_axioms Member.onPath_reference
#trjitt_verify_axioms Tx.step_run
#trjitt_verify_axioms window_serial
#trjitt_verify_axioms window_commit
#trjitt_verify_axioms window_names
#trjitt_verify_axioms Member.tx_ok

end Trjitt.Decompile.PathWindow
