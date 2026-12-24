-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.CpiBank
import Trjitt.Decompile.ShiftCert

/-!
# Transactions that only move a balance need no order

`shiftPass` finds the balances that a certified recording only moves, and `certified_shift` says what that means for one run and one
balance, in the flat memory of the tape. `fast_lane_sound` says when transactions of a batch may run beside each other although they write the
same accounts: when each obeys a law (`LawAt`) on the accounts that they share. This file proves the law from the check.

* `ledger W`: the balances `W`, lamports and token amounts of any accounts, as one accumulator.
* `above base`: how changes act on them, on balances from `base` on. (A program may ask whether an account has the lamports that free it of rent.
  So a recording holds for all balances from some number on, and the lanes run at a `base` that is no smaller.)
* `Held`: a certified recording holds for the transaction at a bank, it only moves the balances `W`, and it keeps the accounts `Z`. An executor sees all of that
  while it runs the transaction.
* `held_law`, `held_kept`: then the transaction obeys the law, and leaves the accounts `Z` alone.
* `certified_shift_abelian_batch_sound`: if that is so for every transaction of a batch, where it runs in its lane, and the balances stay in range, then
  the lanes give the bank and the outcomes of execution in order.

A transaction may name an account whose balance moves for others and only read it. Then its role is `kept`, and that does not suffice: what it reads
could matter to it. What is asked is `Moves` for every balance of `W` that it names.

The fee is inside the theorem: the payer may be one of the accounts, so transactions of one payer need no order either.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls Trjitt.Decompile.FastLane
set_option linter.deprecated false

/-! ## Several balances at once -/

/-- `d` more in each of the words `(b, d)`. -/
def bumps (M : Mem) : List (Nat × UInt64) → Mem
  | [] => M
  | q :: l => bump (bumps M l) q.1 q.2

def ApartWords (l : List (Nat × UInt64)) : Prop := l.Pairwise fun p q => p.1 + 8 ≤ q.1 ∨ q.1 + 8 ≤ p.1

theorem bumps_out {M : Mem} {j : Nat} : ∀ {l : List (Nat × UInt64)}, (∀ q ∈ l, j < q.1 ∨ q.1 + 8 ≤ j) → bumps M l j = M j
  | [], _ => rfl
  | q :: l, h => by
    show bump (bumps M l) q.1 q.2 j = M j
    rw [bump_out (h q (List.mem_cons_self ..)), bumps_out fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem bumps_read {M : Mem} {b : Nat} {l : List (Nat × UInt64)} (h : ∀ q ∈ l, b + 8 ≤ q.1 ∨ q.1 + 8 ≤ b) : readM (bumps M l) b .b8 = readM M b .b8 :=
  readM_congr fun i hi => bumps_out fun q hq => by have hi : i < 8 := hi; rcases h q hq with g | g <;> omega

theorem bumps_at {M : Mem} : ∀ {l : List (Nat × UInt64)}, ApartWords l → ∀ q ∈ l, readM (bumps M l) q.1 .b8 = readM M q.1 .b8 + q.2
  | p :: l, h, q, hq => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    show readM (bump (bumps M l) p.1 p.2) q.1 .b8 = _
    rcases List.mem_cons.mp hq with rfl | hq
    · unfold bump; rw [readM_put, bumps_read h1]
    · rw [(bump_moved _ _ _).read (h1 q hq).symm, bumps_at h2 q hq]

/-- `shiftTape_sound` for all of them. -/
theorem shift_many {Ps : Array Prog} {t : FissionTape} {M M' : Mem} {u : UInt64} (hrun : evalTape Ps t M = some (M', u)) : ∀ {l : List (Nat × UInt64)}, ApartWords l →
    (∀ q ∈ l, (∃ f, Moves t q.1 f ∧ f ≤ readM M q.1 .b8) ∧ (readM M q.1 .b8).toNat + q.2.toNat < 2 ^ 64 ∧ (readM M' q.1 .b8).toNat + q.2.toNat < 2 ^ 64) →
      evalTape Ps t (bumps M l) = some (bumps M' l, u)
  | [], _, _ => hrun
  | q :: l, h, H => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨⟨f, a1, a2⟩, a3, a4⟩ := H q (List.mem_cons_self ..)
    exact shiftTape_sound a1 (shift_many hrun h2 fun x hx => H x (List.mem_cons_of_mem _ hx)) (by rw [bumps_read h1]; exact a2) (by rw [bumps_read h1]; exact a3)
      (by rw [bumps_read h1]; exact a4)

/-! ## The balances of a bank -/

/-- The two balances an account may have: its lamports, and its amount if it is a token account. -/
inductive Bal where
  | lam
  | amt
  deriving DecidableEq

/-- Where the memory has it, for account `u`. -/
def Bal.at' (u : Nat) : Bal → Nat
  | .lam => lamAt u
  | .amt => amtAt u

def balOf (a : AccountState) : Bal → UInt64
  | .lam => a.lamports
  | .amt => readM (fun o => a.data.get! o) 64 .b8

def setAmt (d : ByteArray) (v : UInt64) : ByteArray := ⟨Array.ofFn (n := d.size) fun i => if 64 ≤ i.val ∧ i.val < 72 then byteOf v (i.val - 64) else d.get! i.val⟩

@[simp] theorem setAmt_size (d : ByteArray) (v : UInt64) : (setAmt d v).size = d.size := Array.size_ofFn

/-- Past the end there are zeros. -/
theorem get!_out {d : ByteArray} {i : Nat} (h : ¬ i < d.size) : d.get! i = 0 := by
  obtain ⟨xs⟩ := d
  have h : ¬ i < xs.size := h
  show xs[i]! = 0
  rw [getElem!_neg xs i h]; rfl

theorem setAmt_get! (d : ByteArray) (v : UInt64) (i : Nat) : (setAmt d v).get! i = if 64 ≤ i ∧ i < 72 ∧ i < d.size then byteOf v (i - 64) else d.get! i := by
  by_cases h : i < d.size
  · simp [setAmt, ByteArray.get!, h]
  · rw [get!_out (d := setAmt d v) (by rw [setAmt_size]; exact h), get!_out h, if_neg (fun g => h g.2.2)]

theorem amt_set {d : ByteArray} (h : 72 ≤ d.size) (v : UInt64) : readM (fun o => (setAmt d v).get! o) 64 .b8 = v := word_ext fun i hi => by
  rw [readM_is _ _ .b8 i hi]
  show (if i < 8 then (setAmt d v).get! (64 + i) else 0) = _
  rw [if_pos hi, setAmt_get!, if_pos ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- The balances that move: which of an address. -/
abbrev Moving := Pubkey → Bal → Bool
abbrev Balances (W : Moving) : Type := { q : Pubkey × Bal // W q.1 q.2 = true } → UInt64

section
variable (W : Moving)

def setBal (a : Balances W) (k : Pubkey) (x : AccountState) : AccountState :=
  { x with
    lamports := if h : W k .lam = true then a ⟨(k, .lam), h⟩ else x.lamports
    data := if h : W k .amt = true then setAmt x.data (a ⟨(k, .amt), h⟩) else x.data }

/-- `x'` is `x` but for the balances of `k` that move. -/
structure SameBut (k : Pubkey) (x x' : AccountState) : Prop where
  owner : x'.owner = x.owner
  executable : x'.executable = x.executable
  lamports : W k .lam = false → x'.lamports = x.lamports
  size : x'.data.size = x.data.size
  bytes : ∀ i, i < x.data.size → (W k .amt = true → i < 64 ∨ 72 ≤ i) → x'.data.get! i = x.data.get! i

variable {W}

theorem SameBut.set {k : Pubkey} {x x' : AccountState} (h : SameBut W k x x') (a : Balances W) (ha : ∀ w (hw : W k w = true), a ⟨(k, w), hw⟩ = balOf x' w) :
    x' = setBal W a k x := by
  obtain ⟨l, d, o, e⟩ := x'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  unfold setBal
  congr 1
  · split
    · rename_i hw; rw [ha _ hw]; rfl
    · rename_i hw; exact h3 (by simpa using hw)
  · split
    · rename_i hw
      refine byteArray_ext_get! (by rw [setAmt_size]; exact h4) fun i hi => ?_
      rw [setAmt_get!, ha _ hw]
      split
      · rename_i g
        have := readM_is (fun o => d.get! o) 64 .b8 (i - 64) (by omega)
        show _ = byteOf (readM (fun o => d.get! o) 64 .b8) (i - 64)
        rw [this]
        show _ = if i - 64 < 8 then d.get! (64 + (i - 64)) else 0
        rw [if_pos (by omega), show 64 + (i - 64) = i by omega]
      · exact h5 i (h4 ▸ hi) fun _ => by omega
    · rename_i hw; exact byteArray_ext_get! h4 fun i hi => h5 i (h4 ▸ hi) fun g => absurd g hw

theorem SameBut.refl (k : Pubkey) (x : AccountState) : SameBut W k x x := ⟨rfl, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl⟩

theorem balOf_set {k : Pubkey} {x : AccountState} (hx : W k .amt = true → 72 ≤ x.data.size) (a : Balances W) {w : Bal} (hw : W k w = true) :
    balOf (setBal W a k x) w = a ⟨(k, w), hw⟩ := by
  cases w with
  | lam => show (if h : _ then _ else _) = _; rw [dif_pos hw]
  | amt =>
    show readM (fun o => (setBal W a k x).data.get! o) 64 .b8 = _
    have : (setBal W a k x).data = setAmt x.data (a ⟨(k, .amt), hw⟩) := by unfold setBal; dsimp only; rw [dif_pos hw]
    rw [this]; exact amt_set (hx hw) _

theorem setBal_same (a : Balances W) (k : Pubkey) (x : AccountState) : SameBut W k x (setBal W a k x) := by
  unfold setBal
  refine ⟨rfl, rfl, fun h => by dsimp only; rw [dif_neg (by simp [h])], ?_, fun i hi h => ?_⟩
  · dsimp only; split
    · exact setAmt_size _ _
    · rfl
  · dsimp only; split
    · rename_i hw; rw [setAmt_get!, if_neg (by have := h hw; omega)]
    · rfl

theorem SameBut.trans {k : Pubkey} {x y z : AccountState} (h : SameBut W k x y) (g : SameBut W k y z) : SameBut W k x z :=
  ⟨g.owner.trans h.owner, g.executable.trans h.executable, fun q => (g.lamports q).trans (h.lamports q), g.size.trans h.size,
    fun i hi q => (g.bytes i (by rw [h.size]; exact hi) q).trans (h.bytes i hi q)⟩

variable (W)

/-- **The balances that move, as one accumulator.** -/
def ledger : Acc (Balances W) where
  keys k := W k .lam || W k .amt
  wf b := ∀ k, W k .amt = true → 72 ≤ (b k).data.size
  get b q := balOf (b q.1.1) q.1.2
  set b a k := setBal W a k (b k)
  wf_congr b b' h hw k hk := by rw [← h k (by simp [hk])]; exact hw k hk
  wf_set b a h k hk := by rw [(setBal_same a k (b k)).size]; exact h k hk
  set_congr b b' a k h := by rw [h]
  set_frame b a k h := by
    rw [Bool.or_eq_false_iff] at h
    exact ((SameBut.refl k (b k)).set a fun w hw => by cases w <;> simp_all).symm
  set_get b _ := funext fun k => ((SameBut.refl k (b k)).set _ fun _ _ => rfl).symm
  get_set b a h := funext fun q => balOf_set (h _) a q.2
  set_set b a a' h := funext fun k => ((setBal_same a k (b k)).trans (setBal_same a' k _)).set a' fun w hw =>
    (balOf_set (fun g => by rw [(setBal_same a k (b k)).size]; exact h k g) a' hw).symm

/-- Changes of balances that are at least `base`, and stay `u64`. -/
def above (base : Balances W) : DeltaAlg (Balances W) ({ q : Pubkey × Bal // W q.1 q.2 = true } → Int) where
  ok a d := ∀ q, base q ≤ a q ∧ u64Delta.ok (a q) (d q)
  act a d q := u64Delta.act (a q) (d q)
  diff p q i := u64Delta.diff (p i) (q i)

end

theorem above_act {x p base : UInt64} (h : base ≤ x) (hok : u64Delta.ok x (u64Delta.diff p base)) :
    u64Delta.act x (u64Delta.diff p base) = p + (x - base) ∧ base.toNat + (x - base).toNat = x.toNat ∧ p.toNat + (x - base).toNat < 2 ^ 64 := by
  have e : (x - base).toNat = x.toNat - base.toNat := UInt64.toNat_sub_of_le _ _ h
  have h := UInt64.le_iff_toNat_le.mp h
  have hx := x.toNat_lt
  have a := u64Delta_act_toNat hok
  obtain ⟨h1, h2⟩ := hok
  unfold u64Delta at a h1 h2 ⊢
  dsimp only at a h1 h2 ⊢
  refine ⟨UInt64.toNat.inj ?_, by omega, by omega⟩
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## A recording that moves them -/

section
variable (E : CpiEnv) (W : Moving) (Z : Pubkey → Bool)

/-- What the checks say of a recording: it was accepted; it only moves the balances `W` of the accounts it names, for balances from `least` on, and stores nothing
else to these; and nothing to those of `Z`. -/
structure MovesOnly (t : CpiTx) (c : Cert) (least : Nat → Bal → UInt64) : Prop where
  recorded : Recorded E t c
  moves : ∀ u, u < t.n → ∀ w, W (t.key u) w = true → Moves c.tape (w.at' u) (least u w)
  stores : ∀ u, u < t.n → (ledger W).keys (t.key u) = true →
    ∃ r, (accountRoles c.tape t.n)[u]? = some r ∧ r.role ≠ .exclusive ∧ ∀ b ∈ r.words u, ∃ w, W (t.key u) w = true ∧ b.1 = w.at' u
  /-- The fee is taken from the lamports of the first account. -/
  payer : (ledger W).keys (t.key 0) = true → W (t.key 0) .lam = true
  kept : ∀ u, u < t.n → Z (t.key u) = true → (ledger W).keys (t.key u) = false →
    u ≠ 0 ∧ ((t.shape.acct u).writable = true → LeavesAlone t c u)

/-- The recording `c` holds for `t` at the bank `b`, on balances that are not too small for it, and no account whose balance moves, or that is kept, is without lamports. -/
structure Held (b : BankState) (t : CpiTx) : Prop where
  ok : t.Ok E
  formed : t.formed = true
  pays : ¬ (b (t.key 0)).lamports < t.fee
  fits : (List.range t.n).all (t.fitsAt b) = true
  run : ∃ c least M' u, MovesOnly E W Z t c least ∧ evalTape E.progs c.tape (t.mem (debit b (t.key 0) t.fee)) = some (M', u) ∧
    (∀ v, v < t.n → ∀ w, W (t.key v) w = true → least v w ≤ readM (t.mem (debit b (t.key 0) t.fee)) (w.at' v) .b8) ∧
    (∀ v, v < t.n → (ledger W).keys (t.key v) = true → lamOf M' v ≠ 0) ∧
    (∀ v, v < t.n → Z (t.key v) = true → (ledger W).keys (t.key v) = false → (b (t.key v)).lamports ≠ 0)

end

/-! ## Reading the memory of a bank -/

section
variable {t : CpiTx} {b : BankState} {u : Nat}

theorem mem_at (hu : u < t.n) {o : Nat} (ho : o < 2 ^ 24) : t.mem b (u * 2 ^ 24 + o) = acctByte (b (t.key u)) o := by
  unfold CpiTx.mem
  rw [show (u * 2 ^ 24 + o) / 2 ^ 24 = u by omega, show (u * 2 ^ 24 + o) % 2 ^ 24 = o by omega, if_pos hu]

theorem mem_bal (hu : u < t.n) (w : Bal) : readM (t.mem b) (w.at' u) .b8 = balOf (b (t.key u)) w := by
  cases w with
  | lam =>
    refine word_ext fun i hi => ?_
    rw [readM_is _ _ .b8 i hi]
    show (if i < 8 then t.mem b (u * 2 ^ 24 + i) else 0) = byteOf (b (t.key u)).lamports i
    rw [if_pos hi, mem_at hu (by omega)]; unfold acctByte; rw [if_pos hi]
  | amt =>
    refine word_ext fun i hi => ?_
    rw [readM_is _ _ .b8 i hi]
    show (if i < 8 then t.mem b (u * 2 ^ 24 + 8 + 64 + i) else 0) = byteOf (readM (fun o => (b (t.key u)).data.get! o) 64 .b8) i
    rw [readM_is _ _ .b8 i hi]
    show _ = if i < 8 then (b (t.key u)).data.get! (64 + i) else 0
    rw [if_pos hi, if_pos hi, show u * 2 ^ 24 + 8 + 64 + i = u * 2 ^ 24 + (72 + i) by omega, mem_at hu (by omega)]
    unfold acctByte; rw [if_neg (by omega), show 72 + i - 8 = 64 + i by omega]

theorem byteOf_read {M : Mem} {a i : Nat} (h : i < 8) : byteOf (readM M a .b8) i = M (a + i) := by
  rw [readM_is _ _ .b8 i h]; exact if_pos h

end

/-! ## The law -/

section
variable {W : Moving}

/-- The words of the transaction's balances that move, each with how much more is in it. -/
def raises (t : CpiTx) (d : Balances W) : List (Nat × UInt64) :=
  (List.range t.n).flatMap fun u => (if h : W (t.key u) .lam = true then [(lamAt u, d ⟨(t.key u, .lam), h⟩)] else []) ++
    if h : W (t.key u) .amt = true then [(amtAt u, d ⟨(t.key u, .amt), h⟩)] else []

theorem mem_raises {t : CpiTx} {d : Balances W} {q : Nat × UInt64} : q ∈ raises t d ↔ ∃ u, u < t.n ∧ ∃ w, ∃ h : W (t.key u) w = true, q = (w.at' u, d ⟨(t.key u, w), h⟩) := by
  unfold raises
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hq⟩
    refine ⟨u, List.mem_range.mp hu, ?_⟩
    rw [List.mem_append] at hq
    rcases hq with hq | hq <;> split at hq
    · exact ⟨.lam, by assumption, List.mem_singleton.mp hq⟩
    · cases hq
    · exact ⟨.amt, by assumption, List.mem_singleton.mp hq⟩
    · cases hq
  · rintro ⟨u, hu, w, h, rfl⟩
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    rw [List.mem_append]
    cases w with
    | lam => left; rw [dif_pos h]; exact List.mem_singleton.mpr rfl
    | amt => right; rw [dif_pos h]; exact List.mem_singleton.mpr rfl

theorem raises_apart (t : CpiTx) (d : Balances W) : ApartWords (raises t d) := by
  unfold ApartWords raises
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · split <;> split <;> simp [lamAt, amtAt]
  · refine List.Pairwise.imp ?_ (List.nodup_range (n := t.n))
    intro u v hne p hp q hq
    have side : ∀ {x : Nat} {r : Nat × UInt64}, r ∈ ((if h : W (t.key x) .lam = true then [(lamAt x, d ⟨(t.key x, .lam), h⟩)] else []) ++
        if h : W (t.key x) .amt = true then [(amtAt x, d ⟨(t.key x, .amt), h⟩)] else []) → r.1 = x * 2 ^ 24 ∨ r.1 = x * 2 ^ 24 + 72 := fun {x r} hr => by
      rw [List.mem_append] at hr
      rcases hr with hr | hr <;> split at hr
      · rw [List.mem_singleton.mp hr]; exact .inl rfl
      · cases hr
      · rw [List.mem_singleton.mp hr]; exact .inr rfl
      · cases hr
    have h1 := side hp
    have h2 := side hq
    rcases Nat.lt_or_gt_of_ne hne with g | g <;> omega

/-- In slot `u` the words that are raised are those of account `u`. -/
theorem raises_out {t : CpiTx} {d : Balances W} {M : Mem} {u o : Nat} (ho : o < 2 ^ 24) (h1 : W (t.key u) .lam = true → 8 ≤ o) (h2 : W (t.key u) .amt = true → o < 72 ∨ 80 ≤ o) :
    bumps M (raises t d) (u * 2 ^ 24 + o) = M (u * 2 ^ 24 + o) := by
  refine bumps_out fun q hq => ?_
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_raises.mp hq
  rcases Nat.lt_trichotomy v u with g | rfl | g
  · cases w <;> simp only [Bal.at', lamAt, amtAt] <;> omega
  · cases w
    · have := h1 hw; simp only [Bal.at', lamAt]; omega
    · have := h2 hw; simp only [Bal.at', amtAt]; omega
  · cases w <;> simp only [Bal.at', lamAt, amtAt] <;> omega

theorem get!_ofFn {n i : Nat} (h : i < n) (f : Nat → UInt8) : (⟨Array.ofFn (n := n) fun j => f j.val⟩ : ByteArray).get! i = f i := by
  simp [ByteArray.get!, h]

/-- Account `u` with the words raised is account `u` with the balances set. -/
theorem after_raised {t : CpiTx} {d a : Balances W} {M : Mem} {u : Nat} (hf : t.formed = true) (hu : u < t.n) (hsz : W (t.key u) .amt = true → 72 ≤ (t.shape.acct u).dlen)
    (hl : (ledger W).keys (t.key u) = true → lamOf M u ≠ 0) (hnw : ∀ h : W (t.key u) .lam = true, (lamOf M u).toNat + (d ⟨(t.key u, .lam), h⟩).toNat < 2 ^ 64)
    (ha : ∀ w (h : W (t.key u) w = true), a ⟨(t.key u, w), h⟩ = readM M (w.at' u) .b8 + d ⟨(t.key u, w), h⟩) :
    after (t.shape.acct u) (bumps M (raises t d)) u = setBal W a (t.key u) (after (t.shape.acct u) M u) := by
  have hdl := (CpiTx.formed_at hf hu).2.2.1
  have hat : ∀ w (h : W (t.key u) w = true), readM (bumps M (raises t d)) (w.at' u) .b8 = a ⟨(t.key u, w), h⟩ := fun w h => by
    have := bumps_at (M := M) (raises_apart t d) (w.at' u, d ⟨(t.key u, w), h⟩) (mem_raises.mpr ⟨u, hu, w, h, rfl⟩)
    rw [ha w h, ← this]
  cases hk : (ledger W).keys (t.key u) with
  | false =>
    have hk' := hk
    change (W (t.key u) .lam || W (t.key u) .amt) = false at hk'
    rw [Bool.or_eq_false_iff] at hk'
    have e : setBal W a (t.key u) (after (t.shape.acct u) M u) = after (t.shape.acct u) M u :=
      (ledger W).set_frame (fun _ => after (t.shape.acct u) M u) a (t.key u) hk
    rw [e]
    refine after_congr hdl fun j hj => ?_
    unfold slotOf at hj
    have := raises_out (t := t) (d := d) (M := M) (u := u) (o := j % 2 ^ 24) (by omega) (by simp [hk'.1]) (by simp [hk'.2])
    rwa [show u * 2 ^ 24 + j % 2 ^ 24 = j by omega] at this
  | true =>
    have hl := hl hk
    have hl' : lamOf (bumps M (raises t d)) u = if h : W (t.key u) .lam = true then a ⟨(t.key u, .lam), h⟩ else lamOf M u := by
      split
      · rename_i h; exact hat .lam h
      · rename_i h
        refine lamOf_eq fun o ho => raises_out (by omega) (fun g => absurd g h) fun _ => .inl (by omega)
    have hne : lamOf (bumps M (raises t d)) u ≠ 0 := by
      rw [hl']; split
      · rename_i h
        rw [ha .lam h]
        intro g
        have g := congrArg UInt64.toNat g
        have hw := hnw h
        change (lamOf M u + _).toNat = 0 at g
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hw] at g
        exact hl (UInt64.toNat.inj (by simp; omega))
      · exact hl
    have hsize : ∀ N : Mem, (⟨Array.ofFn (n := (t.shape.acct u).dlen) fun o => N (u * 2 ^ 24 + 8 + o.val)⟩ : ByteArray).size = (t.shape.acct u).dlen := fun N => Array.size_ofFn
    have hget : ∀ (N : Mem) (i : Nat), i < (t.shape.acct u).dlen →
        (⟨Array.ofFn (n := (t.shape.acct u).dlen) fun o => N (u * 2 ^ 24 + 8 + o.val)⟩ : ByteArray).get! i = N (u * 2 ^ 24 + 8 + i) := fun N i hi => get!_ofFn hi fun o => N (u * 2 ^ 24 + 8 + o)
    have e1 : after (t.shape.acct u) (bumps M (raises t d)) u = { lamports := lamOf (bumps M (raises t d)) u, data := ⟨Array.ofFn (n := (t.shape.acct u).dlen) fun o => bumps M (raises t d) (u * 2 ^ 24 + 8 + o.val)⟩, owner := (t.shape.acct u).owner, executable := (t.shape.acct u).exec } := if_neg hne
    have e2 : after (t.shape.acct u) M u = { lamports := lamOf M u, data := ⟨Array.ofFn (n := (t.shape.acct u).dlen) fun o => M (u * 2 ^ 24 + 8 + o.val)⟩, owner := (t.shape.acct u).owner, executable := (t.shape.acct u).exec } := if_neg hl
    rw [e1, e2]
    generalize hN : bumps M (raises t d) = N at *
    refine @SameBut.set W (t.key u) _ _ ?_ a fun w hw => ?_
    refine ⟨rfl, rfl, fun h => ?_, ?_, fun i hi h => ?_⟩
    · show lamOf N u = lamOf M u
      rw [hl', dif_neg (by simp [h])]
    · show ByteArray.size _ = ByteArray.size _
      rw [hsize, hsize]
    · have hi : i < (t.shape.acct u).dlen := by rw [← hsize M]; exact hi
      show ByteArray.get! _ i = ByteArray.get! _ i
      rw [hget N i hi, hget M i hi, ← hN, Nat.add_assoc]
      exact raises_out (by omega) (fun _ => by omega) fun g => by have := h g; omega
    · rw [← hat w hw]
      cases w with
      | lam => rfl
      | amt =>
        have h72 := hsz hw
        refine word_ext fun i hi => ?_
        show _ = byteOf (readM (fun o => ByteArray.get! _ o) 64 .b8) i
        rw [byteOf_read hi, byteOf_read hi, hget N (64 + i) (by omega)]
        show N (u * 2 ^ 24 + 8 + 64 + i) = _
        rw [Nat.add_assoc _ 64 i]

/-- What an account's bytes are in the memory after the fee. -/
theorem paid_bal {t : CpiTx} {b : BankState} {k : Pubkey} {w : Bal} (h : ¬ (w = .lam ∧ k = t.key 0)) : balOf (debit b (t.key 0) t.fee k) w = balOf (b k) w := by
  unfold debit BankState.put
  split
  · rename_i e; subst e
    cases w with
    | lam => exact absurd ⟨rfl, rfl⟩ h
    | amt => rfl
  · rfl

theorem paid_lam {t : CpiTx} {b : BankState} : (debit b (t.key 0) t.fee (t.key 0)).lamports = (b (t.key 0)).lamports - t.fee := by
  unfold debit; rw [BankState.put_self]

theorem paid_data {t : CpiTx} {b : BankState} {k : Pubkey} : (debit b (t.key 0) t.fee k).data = (b k).data := by
  unfold debit BankState.put; split
  · rename_i e; subst e; rfl
  · rfl

variable {E : CpiEnv} {Z : Pubkey → Bool} {base a : Balances W} {t : CpiTx} {b : BankState}

/-- **The memory with the balances at `a`** is the memory with them at `base` and the differences put in. -/
theorem mem_ledger (hwf : (ledger W).wf b) (hbase : (ledger W).get b = base) :
    t.mem (debit ((ledger W).set b a) (t.key 0) t.fee) = bumps (t.mem (debit b (t.key 0) t.fee)) (raises t fun q => a q - base q) := by
  have hb : ∀ k w (h : W k w = true), balOf (b k) w = base ⟨(k, w), h⟩ := fun k w h => by rw [← hbase]; rfl
  have hs : ∀ k w (h : W k w = true), balOf ((ledger W).set b a k) w = a ⟨(k, w), h⟩ := fun k w h => balOf_set (hwf k) a h
  have hsub : ∀ x y f : UInt64, x - f = (y - f) + (x - y) := fun x y f => by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    bv_omega
  funext j
  by_cases hj : j / 2 ^ 24 < t.n
  · generalize hu : j / 2 ^ 24 = u at hj
    have ho : j % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
    generalize hoo : j % 2 ^ 24 = o at ho
    have e : j = u * 2 ^ 24 + o := by omega
    subst e
    have same : ∀ w (h : W (t.key u) w = true), readM (bumps (t.mem (debit b (t.key 0) t.fee)) (raises t fun q => a q - base q)) (w.at' u) .b8 =
        balOf (debit ((ledger W).set b a) (t.key 0) t.fee (t.key u)) w := fun w h => by
      have h1 := bumps_at (M := t.mem (debit b (t.key 0) t.fee)) (raises_apart t fun q => a q - base q) (w.at' u, a ⟨(t.key u, w), h⟩ - base ⟨(t.key u, w), h⟩)
        (mem_raises.mpr ⟨u, hj, w, h, rfl⟩)
      rw [h1, mem_bal hj]
      by_cases hc : w = .lam ∧ t.key u = t.key 0
      · obtain ⟨rfl, hk⟩ := hc
        have l1 := hb _ _ h
        have l2 := hs _ _ h
        have p : ∀ c : BankState, (debit c (t.key 0) t.fee (t.key u)).lamports = (c (t.key u)).lamports - t.fee := fun c => by rw [hk]; exact paid_lam
        change (debit b (t.key 0) t.fee (t.key u)).lamports + _ = (debit ((ledger W).set b a) (t.key 0) t.fee (t.key u)).lamports
        change (b (t.key u)).lamports = _ at l1
        change ((ledger W).set b a (t.key u)).lamports = _ at l2
        rw [p, p, l1, l2]
        exact (hsub _ _ _).symm
      · rw [paid_bal hc, paid_bal hc, hb _ _ h, hs _ _ h, UInt64.add_comm, UInt64.sub_add_cancel]
    rw [mem_at hj ho]
    by_cases c1 : W (t.key u) .lam = true ∧ o < 8
    · have := same .lam c1.1
      refine Eq.trans ?_ (byteOf_read (a := Bal.at' u .lam) c1.2)
      rw [this]
      unfold acctByte; rw [if_pos c1.2]; rfl
    · by_cases c2 : W (t.key u) .amt = true ∧ 72 ≤ o ∧ o < 80
      · have := same .amt c2.1
        have h8 : o - 72 < 8 := by omega
        have ej : u * 2 ^ 24 + o = Bal.at' u .amt + (o - 72) := by simp only [Bal.at', amtAt]; omega
        rw [ej]
        refine Eq.trans ?_ (byteOf_read (a := Bal.at' u .amt) h8)
        rw [this]
        unfold acctByte; rw [if_neg (by omega)]
        show _ = byteOf (readM (fun o => ((debit ((ledger W).set b a) (t.key 0) t.fee) (t.key u)).data.get! o) 64 .b8) (o - 72)
        rw [byteOf_read h8, show 64 + (o - 72) = o - 8 by omega]
      · rw [raises_out ho (fun h => by have : ¬ o < 8 := fun g => c1 ⟨h, g⟩; omega) (fun h => by have : ¬ (72 ≤ o ∧ o < 80) := fun g => c2 ⟨h, g⟩; omega), mem_at hj ho]
        have hsb := setBal_same (W := W) a (t.key u) (b (t.key u))
        unfold acctByte
        split
        · rename_i ho8
          have hw : W (t.key u) .lam = false := by cases h : W (t.key u) .lam with | false => rfl | true => exact absurd ⟨h, ho8⟩ c1
          have hl : ((ledger W).set b a (t.key u)).lamports = (b (t.key u)).lamports := hsb.lamports hw
          by_cases hk : t.key u = t.key 0
          · rw [hk, paid_lam, paid_lam, ← hk, hl]
          · have n1 := paid_bal (t := t) (b := (ledger W).set b a) (k := t.key u) (w := .lam) fun h => hk h.2
            have n2 := paid_bal (t := t) (b := b) (k := t.key u) (w := .lam) fun h => hk h.2
            change (debit _ _ _ _).lamports = _ at n1 n2
            rw [n1, n2]; exact congrArg (byteOf · o) hl
        · rename_i ho8
          rw [paid_data, paid_data]
          by_cases hi : o - 8 < (b (t.key u)).data.size
          · exact (hsb.bytes _ hi fun h => by have : ¬ (72 ≤ o ∧ o < 80) := fun g => c2 ⟨h, g⟩; omega)
          · rw [get!_out hi, get!_out (by rw [show ((ledger W).set b a (t.key u)).data.size = (b (t.key u)).data.size from hsb.size]; exact hi)]
  · rw [bumps_out fun q hq => ?_]
    · unfold CpiTx.mem; rw [if_neg hj, if_neg hj]
    · obtain ⟨v, hv, w, h, rfl⟩ := mem_raises.mp hq
      cases w <;> simp only [Bal.at', lamAt, amtAt] <;> omega

/-- What the ledger does to an account that a transaction locks: its form stays. -/
theorem fitsAt_set {u : Nat} : t.fitsAt ((ledger W).set b a) u = t.fitsAt b u := by
  have h := setBal_same (W := W) a (t.key u) (b (t.key u))
  unfold CpiTx.fitsAt
  rw [show ((ledger W).set b a (t.key u)).owner = (b (t.key u)).owner from h.owner, show ((ledger W).set b a (t.key u)).data.size = (b (t.key u)).data.size from h.size,
    show ((ledger W).set b a (t.key u)).executable = (b (t.key u)).executable from h.executable]

/-- The fee on a ledger. -/
theorem debit_ledger (hbase : (ledger W).get b = base) (hwf : (ledger W).wf b) {k : Pubkey} {r : Balances W}
    (hr : ∀ w (h : W k w = true), r ⟨(k, w), h⟩ = balOf (debit b (t.key 0) t.fee k) w + (a ⟨(k, w), h⟩ - base ⟨(k, w), h⟩)) :
    debit ((ledger W).set b a) (t.key 0) t.fee k = setBal W r k (debit b (t.key 0) t.fee k) := by
  have hb : ∀ w (h : W k w = true), balOf (b k) w = base ⟨(k, w), h⟩ := fun w h => by rw [← hbase]; rfl
  have hs : ∀ w (h : W k w = true), balOf ((ledger W).set b a k) w = a ⟨(k, w), h⟩ := fun w h => balOf_set (hwf k) a h
  have hsub : ∀ x y f : UInt64, x - f = (y - f) + (x - y) := fun x y f => by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    bv_omega
  have hsb := setBal_same (W := W) a k (b k)
  by_cases hk : k = t.key 0
  · subst hk
    refine @SameBut.set W (t.key 0) _ _ ?_ r fun w hw => ?_
    · refine ⟨?_, ?_, fun h => ?_, ?_, fun i hi h => ?_⟩
      · unfold debit; rw [BankState.put_self, BankState.put_self]; exact hsb.owner
      · unfold debit; rw [BankState.put_self, BankState.put_self]; exact hsb.executable
      · rw [paid_lam, paid_lam, show ((ledger W).set b a (t.key 0)).lamports = (b (t.key 0)).lamports from hsb.lamports h]
      · rw [paid_data, paid_data]; exact hsb.size
      · rw [paid_data] at hi ⊢; rw [paid_data]; exact hsb.bytes i hi h
    · rw [hr w hw]
      cases w with
      | lam =>
        have l1 := hb _ hw
        have l2 := hs _ hw
        change (b (t.key 0)).lamports = _ at l1
        change ((ledger W).set b a (t.key 0)).lamports = _ at l2
        show (debit b (t.key 0) t.fee (t.key 0)).lamports + _ = (debit ((ledger W).set b a) (t.key 0) t.fee (t.key 0)).lamports
        rw [paid_lam, paid_lam, l1, l2]; exact (hsub _ _ _).symm
      | amt => rw [paid_bal (by simp), paid_bal (by simp), hb _ hw, hs _ hw, UInt64.add_comm, UInt64.sub_add_cancel]
  · have e1 : debit ((ledger W).set b a) (t.key 0) t.fee k = setBal W a k (b k) := BankState.put_other _ _ hk
    have e2 : debit b (t.key 0) t.fee k = b k := BankState.put_other _ _ hk
    rw [e1, e2]
    refine @SameBut.set W k _ _ hsb r fun w hw => ?_
    rw [hr w hw, e2, hb _ hw, balOf_set (hwf k) a hw, UInt64.add_comm, UInt64.sub_add_cancel]

theorem fitsAt_congr' {b b' : BankState} {u : Nat} (h : b (t.key u) = b' (t.key u)) : t.fitsAt b u = t.fitsAt b' u := by unfold CpiTx.fitsAt; rw [h]

/-- What the tape leaves of an account whose balances move is the account, but for these. -/
theorem after_same {c : Cert} {least : Nat → Bal → UInt64} {M' : Mem} {n : UInt64} (hf : t.formed = true) (hc : MovesOnly E W Z t c least) (hfit : (List.range t.n).all (t.fitsAt b) = true)
    (hrun : evalTape E.progs c.tape (t.mem (debit b (t.key 0) t.fee)) = some (M', n)) {u : Nat} (hu : u < t.n) (hk : (ledger W).keys (t.key u) = true) (hl : lamOf M' u ≠ 0) :
    SameBut W (t.key u) (debit b (t.key 0) t.fee (t.key u)) (after (t.shape.acct u) M' u) := by
  have hdl := (CpiTx.formed_at hf hu).2.2.1
  have hfit := List.all_eq_true.mp hfit u (List.mem_range.mpr hu)
  unfold CpiTx.fitsAt at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfit
  obtain ⟨⟨f1, f2⟩, f3⟩ := hfit
  have hout : ∀ o, o < 2 ^ 24 → (W (t.key u) .lam = true → 8 ≤ o) → (W (t.key u) .amt = true → o < 72 ∨ 80 ≤ o) →
      M' (u * 2 ^ 24 + o) = acctByte (debit b (t.key 0) t.fee (t.key u)) o := fun o ho h1 h2 => by
    rw [← mem_at hu ho]
    obtain ⟨r, r1, r2, r3⟩ := hc.stores u hu hk
    refine (accountRole_sound r1 r2).1 _ _ _ hrun _ (by omega) (by omega) fun x hx => ?_
    obtain ⟨w, hw, e⟩ := r3 x hx
    rw [e]
    cases w
    · have := h1 hw; simp only [Bal.at', lamAt]; omega
    · have := h2 hw; simp only [Bal.at', amtAt]; omega
  have hd : (debit b (t.key 0) t.fee (t.key u)).data.size = (t.shape.acct u).dlen := by rw [paid_data]; exact f2
  unfold after
  rw [if_neg hl]
  refine ⟨?_, ?_, fun h => ?_, ?_, fun i hi h => ?_⟩
  · show (t.shape.acct u).owner = _
    rw [← f1]; unfold debit BankState.put; split
    · rename_i e; rw [e]
    · rfl
  · show (t.shape.acct u).exec = _
    rw [← f3]; unfold debit BankState.put; split
    · rename_i e; rw [e]
    · rfl
  · show lamOf M' u = _
    have : readM (t.mem (debit b (t.key 0) t.fee)) (Bal.at' u .lam) .b8 = (debit b (t.key 0) t.fee (t.key u)).lamports := mem_bal hu .lam
    rw [← this]
    refine readM_congr fun j hj => ?_
    have hj : j < 8 := hj
    rw [hout j (by omega) (by simp [h]) fun _ => .inl (by omega)]
    exact (mem_at hu (by omega)).symm
  · show ByteArray.size _ = _
    rw [hd]; exact Array.size_ofFn
  · rw [hd] at hi
    show ByteArray.get! _ i = _
    rw [get!_ofFn hi fun o => M' (u * 2 ^ 24 + 8 + o), Nat.add_assoc, hout (8 + i) (by omega) (fun _ => by omega) fun g => by have := h g; omega]
    unfold acctByte; rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- An account that the transaction does not lock is left alone; one that it locks is what the tape leaves, or what the fee does. -/
theorem put_cases (k : Pubkey) : (∃ u, u < t.n ∧ t.key u = k ∧ (t.shape.acct u).writable = true ∧ ∀ (c : BankState) (g : Nat → AccountState), t.put c g k = g u) ∨
    (t.locks k = false ∧ ∀ (c : BankState) (g : Nat → AccountState), t.put c g k = c k) := by
  cases h : (List.range t.n).find? (t.locksAt k) with
  | some u =>
    have h2 := List.find?_some h
    unfold CpiTx.locksAt at h2; rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact .inl ⟨u, List.mem_range.mp (List.mem_of_find?_eq_some h), h2.2, h2.1, fun c g => by unfold CpiTx.put; rw [h]⟩
  | none =>
    refine .inr ⟨?_, fun c g => by unfold CpiTx.put; rw [h]⟩
    unfold CpiTx.locks; rw [List.any_eq_false]; exact List.find?_eq_none.mp h

/-- A balance of an account that has lamports is in the memory where it was. -/
theorem after_bal {x : Acct} {A : Mem} {u : Nat} (hl : lamOf A u ≠ 0) {w : Bal} (h : w = .amt → 72 ≤ x.dlen) : balOf (after x A u) w = readM A (w.at' u) .b8 := by
  unfold after
  rw [if_neg hl]
  cases w with
  | lam => rfl
  | amt =>
    have h := h rfl
    refine word_ext fun i hi => ?_
    show byteOf (readM (fun o => ByteArray.get! _ o) 64 .b8) i = _
    rw [byteOf_read hi, byteOf_read hi, get!_ofFn (by omega) fun o => A (u * 2 ^ 24 + 8 + o)]
    exact congrArg A (Nat.add_assoc _ 64 i).symm

/-- An account of the bank, read back. -/
theorem after_mem {u : Nat} (hf : t.formed = true) (hu : u < t.n) (hfit : t.fitsAt b u = true) (hl : (b (t.key u)).lamports ≠ 0) : after (t.shape.acct u) (t.mem b) u = b (t.key u) := by
  have hdl := (CpiTx.formed_at hf hu).2.2.1
  unfold CpiTx.fitsAt at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfit
  obtain ⟨⟨f1, f2⟩, f3⟩ := hfit
  have e : lamOf (t.mem b) u = (b (t.key u)).lamports := mem_bal hu .lam
  have hd : (⟨Array.ofFn (n := (t.shape.acct u).dlen) fun o => t.mem b (u * 2 ^ 24 + 8 + o.val)⟩ : ByteArray) = (b (t.key u)).data :=
    ofFn_get! (f := fun o => t.mem b (u * 2 ^ 24 + 8 + o)) f2 fun j hj => by
      rw [Nat.add_assoc, mem_at hu (by omega)]; unfold acctByte; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  unfold after
  rw [e, if_neg hl, hd, ← f1, ← f3]

/-- **The law.** Where a recording holds that only moves the balances of the ledger, the transaction obeys the law of an accumulator on them. -/
theorem held_law {S : Sem CpiTx CpiOutcome} (hS : Runs E S) (H : Held E W Z b t) (hwf : (ledger W).wf b) (hbase : (ledger W).get b = base) :
    LawAt S (ledger W) (above W base) base b t := by
  obtain ⟨hok, hf, hpay, hfit, c, least, M', n, hc, hrun, hfloor, hlive, -⟩ := H
  obtain ⟨hstep, hfail⟩ := step_of_tape hS hok hc.recorded hf hpay hfit hrun
  generalize hp : (S.step b t).1 = p
  have n0 := (CpiTx.formed_pos hf).1
  -- the account after the step is the account before, but for its balances
  have hsame : ∀ k, (ledger W).keys k = true → SameBut W k (b k) (p k) := fun k hk => by
    have hfee : SameBut W k (b k) (debit b (t.key 0) t.fee k) := by
      by_cases e : k = t.key 0
      · subst e
        exact ⟨by simp [debit], by simp [debit], fun h => absurd (hc.payer hk) (by simp [h]), by rw [paid_data], fun i _ _ => by rw [paid_data]⟩
      · rw [show debit b (t.key 0) t.fee k = b k from BankState.put_other _ _ e]; exact .refl _ _
    rw [← hp, hstep]
    split
    · rcases put_cases (t := t) k with ⟨u, hu, rfl, -, h⟩ | ⟨-, h⟩
      · show SameBut _ _ _ (t.put _ _ _); rw [h]; exact hfee.trans (after_same hf hc hfit hrun hu hk (hlive u hu hk))
      · show SameBut _ _ _ (t.put _ _ _); rw [h]; exact hfee
    · exact hfee
  constructor
  · intro k hk
    rw [hp]
    refine (hsame k hk).set _ fun w hw => ?_
    exact u64Delta_act_diff _ _
  · intro a hok'
    rw [hp] at hok' ⊢
    -- how much more there is, and that nothing wraps
    have hv : ∀ q, u64Delta.act (a q) (u64Delta.diff ((ledger W).get p q) (base q)) = (ledger W).get p q + (a q - base q) ∧ (base q).toNat + (a q - base q).toNat = (a q).toNat ∧
        ((ledger W).get p q).toNat + (a q - base q).toNat < 2 ^ 64 := fun q => above_act (hok' q).1 (hok' q).2
    have hget : ∀ k w (h : W k w = true), (ledger W).get p ⟨(k, w), h⟩ = balOf (p k) w := fun _ _ _ => rfl
    -- the fee can be paid there too
    have hpay' : ¬ ((ledger W).set b a (t.key 0)).lamports < t.fee := by
      cases hk : W (t.key 0) .lam with
      | false => rw [show ((ledger W).set b a (t.key 0)).lamports = (b (t.key 0)).lamports from (setBal_same (W := W) a _ _).lamports hk]; exact hpay
      | true =>
        have l2 := balOf_set (W := W) (hwf (t.key 0)) a hk
        change ((ledger W).set b a (t.key 0)).lamports = _ at l2
        rw [l2]
        have l1 : base ⟨(t.key 0, .lam), hk⟩ = (b (t.key 0)).lamports := by rw [← hbase]; rfl
        have := (hok' ⟨(t.key 0, .lam), hk⟩).1
        rw [l1] at this
        rw [UInt64.not_lt] at hpay ⊢
        exact UInt64.le_trans hpay this
    have hfit' : (List.range t.n).all (t.fitsAt ((ledger W).set b a)) = true := by rw [all_congr fun u _ => fitsAt_set (W := W) (a := a) (b := b) (t := t)]; exact hfit
    -- what the words are at first
    have hword : ∀ u, u < t.n → ∀ w (h : W (t.key u) w = true), (readM (t.mem (debit b (t.key 0) t.fee)) (w.at' u) .b8).toNat ≤ (base ⟨(t.key u, w), h⟩).toNat := fun u hu w h => by
      rw [mem_bal hu, show base ⟨(t.key u, w), h⟩ = balOf (b (t.key u)) w by rw [← hbase]; rfl]
      by_cases e : w = .lam ∧ t.key u = t.key 0
      · obtain ⟨rfl, e⟩ := e
        show (debit b (t.key 0) t.fee (t.key u)).lamports.toNat ≤ (b (t.key u)).lamports.toNat
        rw [e, paid_lam, UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp hpay)]; omega
      · rw [paid_bal e]; exact Nat.le_refl _
    have hroom : ∀ u, u < t.n → ∀ w (h : W (t.key u) w = true), (readM (t.mem (debit b (t.key 0) t.fee)) (w.at' u) .b8).toNat + (a ⟨(t.key u, w), h⟩ - base ⟨(t.key u, w), h⟩).toNat < 2 ^ 64 :=
      fun u hu w h => by have h1 := hword u hu w h; have h2 := (hv ⟨(t.key u, w), h⟩).2.1; have := (a ⟨(t.key u, w), h⟩).toNat_lt; omega
    have h72 : ∀ u, u < t.n → W (t.key u) .amt = true → 72 ≤ (t.shape.acct u).dlen := fun u hu h => by
      have := List.all_eq_true.mp hfit u (List.mem_range.mpr hu)
      unfold CpiTx.fitsAt at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      rw [← this.1.2]; exact hwf _ h
    have hlocked : c.code = 0 → ∀ u, u < t.n → (∀ (x : BankState) (g : Nat → AccountState), t.put x g (t.key u) = g u) → p (t.key u) = after (t.shape.acct u) M' u := fun h0 u _ h => by
      rw [← hp, hstep, if_pos h0]; exact h _ _
    have hroom' : ∀ u, u < t.n → ∀ w (h : W (t.key u) w = true), (readM M' (w.at' u) .b8).toNat + (a ⟨(t.key u, w), h⟩ - base ⟨(t.key u, w), h⟩).toNat < 2 ^ 64 := fun u hu w h => by
      by_cases h0 : c.code = 0
      · rcases put_cases (t := t) (t.key u) with ⟨v, hv', e, -, g⟩ | ⟨hno, -⟩
        · have e := (CpiTx.formed_at hf hv').2.2.2.2 u hu e
          subst e
          have := (hv ⟨(t.key v, w), h⟩).2.2
          rwa [hget, hlocked h0 v hu g, after_bal (hlive v hu (by cases w <;> simp [ledger, h])) fun e => h72 v hu (e ▸ h)] at this
        · have hro : (t.shape.acct u).writable = false := by
            unfold CpiTx.locks at hno; rw [List.any_eq_false] at hno
            have := hno u (List.mem_range.mpr hu); simpa [CpiTx.locksAt] using this
          have : readM M' (w.at' u) .b8 = readM (t.mem (debit b (t.key 0) t.fee)) (w.at' u) .b8 := readM_congr fun i hi => by
            have hi : i < 8 := hi
            refine (hc.recorded.readonly u hu hro).sound hrun _ ?_
            unfold slotOf; cases w <;> simp only [Bal.at', lamAt, amtAt] <;> omega
          rw [this]; exact hroom u hu w h
      · rw [hfail h0]; exact hroom u hu w h
    have hrun' := shift_many hrun (raises_apart t fun q => a q - base q) fun q hq => by
      obtain ⟨u, hu, w, h, rfl⟩ := mem_raises.mp hq
      exact ⟨⟨_, hc.moves u hu w h, hfloor u hu w h⟩, hroom u hu w h, hroom' u hu w h⟩
    rw [← mem_ledger hwf hbase] at hrun'
    obtain ⟨hstep', -⟩ := step_of_tape hS hok hc.recorded hf hpay' hfit' hrun'
    have hfee : ∀ k, p k = debit b (t.key 0) t.fee k → debit ((ledger W).set b a) (t.key 0) t.fee k = setBal W ((above W base).act a ((above W base).diff ((ledger W).get p) base)) k (p k) := fun k hk => by
      rw [hk]
      exact debit_ledger hbase hwf fun w h => by rw [← hk]; exact (hv ⟨(k, w), h⟩).1
    rw [hstep', hstep]
    by_cases h0 : c.code = 0
    · rw [if_pos h0, if_pos h0]
      refine Prod.ext (funext fun k => ?_) rfl
      show t.put _ _ k = setBal W _ k (p k)
      rcases put_cases (t := t) k with ⟨u, hu, rfl, -, g⟩ | ⟨-, g⟩
      · rw [g, hlocked h0 u hu g]
        refine after_raised hf hu (h72 u hu) (hlive u hu) (fun h => hroom' u hu .lam h) fun w h => ?_
        rw [← after_bal (hlive u hu (by cases w <;> simp [ledger, h])) fun e => h72 u hu (e ▸ h), ← hlocked h0 u hu g]
        exact (hv ⟨(t.key u, w), h⟩).1
      · rw [g]; exact hfee k (by rw [← hp, hstep, if_pos h0]; exact g _ _)
    · rw [if_neg h0, if_neg h0]
      refine Prod.ext (funext fun k => ?_) rfl
      exact hfee k (by rw [← hp, hstep, if_neg h0])

/-- **What is kept.** The transaction leaves the accounts of `Z` as they were. -/
theorem held_kept {S : Sem CpiTx CpiOutcome} (hS : Runs E S) (H : Held E W Z b t) : ZeroNetAt S (ledger W) Z b t := by
  obtain ⟨hok, hf, hpay, hfit, c, least, M', n, hc, hrun, -, -, hz⟩ := H
  have hstep := (step_of_tape hS hok hc.recorded hf hpay hfit hrun).1
  intro z hZ hk
  have n0 := (CpiTx.formed_pos hf).1
  have hne : z ≠ t.key 0 := fun e => by subst e; exact (hc.kept 0 n0 hZ hk).1 rfl
  have hfee : debit b (t.key 0) t.fee z = b z := BankState.put_other _ _ hne
  rw [hstep]
  split
  · show t.put _ _ z = b z
    rcases put_cases (t := t) z with ⟨u, hu, rfl, hw, g⟩ | ⟨-, g⟩
    · have hdl := (CpiTx.formed_at hf hu).2.2.1
      rw [g, after_congr hdl (B := t.mem (debit b (t.key 0) t.fee)) fun j hj => ((hc.kept u hu hZ hk).2 hw).sound hrun j hj]
      rw [after_mem hf hu (by rw [fitsAt_congr' hfee]; exact List.all_eq_true.mp hfit u (List.mem_range.mpr hu)) (by rw [hfee]; exact hz u hu hZ hk), hfee]
    · rw [g]; exact hfee
  · exact hfee

/-- Every lane's view has the balances at `base`. -/
theorem lane_views {S : Sem CpiTx CpiOutcome} {alg : DeltaAlg (Balances W) ({ q : Pubkey × Bal // W q.1 q.2 = true } → Int)} {bank0 : BankState} (hwf : (ledger W).wf bank0) {P Q : BankState → CpiTx → Prop}
    (h : ∀ c t, (ledger W).wf c → (ledger W).get c = base → P c t → Q c t) : ∀ (sched : List (Nat × CpiTx)) (L : Nat → BankState),
    LaneHolds S (ledger W) Z bank0 base P L sched → LaneHolds S (ledger W) Z bank0 base Q L sched
  | [], _, _ => trivial
  | jt :: rest, L, hp => by
    refine ⟨h _ _ (laneView_wf _ Z bank0 base hwf _) ?_ hp.1, lane_views (alg := alg) hwf h rest _ hp.2⟩
    have e : ∀ k, (ledger W).keys k = true → laneView (ledger W) Z bank0 base (L jt.1) k = (ledger W).set bank0 base k := fun k hk => laneView_shared _ _ _ _ (keys_shared _ _ hk)
    refine Eq.trans ?_ ((ledger W).get_set bank0 base hwf)
    funext q
    show balOf (laneView (ledger W) Z bank0 base (L jt.1) q.1.1) q.1.2 = balOf ((ledger W).set bank0 base q.1.1) q.1.2
    rw [e q.1.1 (by have := q.2; show (W q.1.1 .lam || W q.1.1 .amt) = true; cases h : q.1.2 <;> rw [h] at this <;> simp [this])]

/-- **Transactions that only move balances run beside each other.** The transactions of `sched` have a lane each. Those of different lanes conflict only on accounts whose
balances move (`W`) and on accounts that are kept (`Z`). Each runs in its lane, on a bank that has the balances at `base`, on a certified recording that only moves
balances. The balances, moved in the order of the batch, stay at least `base` and stay `u64`. Then the lanes, and one sum of what each transaction moved, give the bank and
the outcomes of execution in order: for transactions of several instructions, with all calls between programs, fees included. -/
theorem certified_shift_abelian_batch_sound {S : Sem CpiTx CpiOutcome} (hS : Runs E S) (bank0 : BankState) (sched : List (Nat × CpiTx)) (hwf : (ledger W).wf bank0)
    (hdisj : ∀ jt ∈ sched, ∀ jt' ∈ sched, jt.1 ≠ jt'.1 → ∀ k, jt.2.locks k = true → jt'.2.names k = true → Z k = true ∨ (ledger W).keys k = true)
    (hheld : LaneHolds S (ledger W) Z bank0 base (Held E W Z) (fun _ => bank0) sched)
    (hrange : PrefixOk (above W base) ((ledger W).get bank0) ((laneRun S (ledger W) (above W base) Z bank0 base (fun _ => bank0) sched).2.map (·.2))) :
    seqExec S bank0 (sched.map (·.2)) = fastLaneExec S (ledger W) (above W base) Z bank0 base sched := by
  refine fast_lane_sound S (ledger W) (above W base) Z bank0 base sched hwf (fun jt hj jt' hj' hne k hw hr => ?_) ?_ ?_ hrange
  · rw [hS.writes] at hw; rw [hS.reads] at hr
    unfold shared; rw [Bool.or_eq_true]; exact hdisj jt hj jt' hj' hne k hw hr
  · exact LaneHolds.mono _ _ _ _ _ (fun c t h => held_kept hS h) _ _ hheld
  · exact lane_views (alg := above W base) hwf (fun c t h1 h2 h => held_law hS h h1 h2) _ _ hheld

/-! ## Roles -/

/-- The least balances that come with the roles. -/
def leastOf (t : CpiTx) (c : Cert) (u : Nat) : Bal → UInt64
  | .lam => ((accountRoles c.tape t.n).getD u default).lam
  | .amt => ((accountRoles c.tape t.n).getD u default).amt

/-- The balances that a role moves. -/
def Role.moves : Role → Bal → Bool
  | .lamports, .lam | .amount, .amt | .both, _ => true
  | _, _ => false

theorem role_words {r : RoleAt} {u : Nat} {b : Nat × UInt64} (h : b ∈ r.words u) : ∃ w, r.role.moves w = true ∧ b.1 = w.at' u := by
  obtain ⟨r, l, a⟩ := r
  cases r <;> simp only [RoleAt.words, List.mem_cons, List.not_mem_nil, or_false] at h
  · subst h; exact ⟨.lam, rfl, rfl⟩
  · subst h; exact ⟨.amt, rfl, rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨.lam, rfl, rfl⟩
    · exact ⟨.amt, rfl, rfl⟩

/-- **Roles are enough.** If the role of every account that the transaction names moves just the balances that `W` has of it, and that of every account of `Z` keeps it, then the
recording is one that `certified_shift_abelian_batch_sound` takes. The roles are what `trjitt_certify_account_roles` gives. -/
theorem MovesOnly.of_roles {c : Cert} (h : Recorded E t c) (hpay : (ledger W).keys (t.key 0) = true → W (t.key 0) .lam = true)
    (hmove : ∀ u, u < t.n → (ledger W).keys (t.key u) = true → ∃ r, (accountRoles c.tape t.n)[u]? = some r ∧ r.role ≠ .exclusive ∧ ∀ w, W (t.key u) w = r.role.moves w)
    (hkeep : ∀ u, u < t.n → Z (t.key u) = true → (ledger W).keys (t.key u) = false → u ≠ 0 ∧ LeavesAlone t c u) : MovesOnly E W Z t c (leastOf t c) where
  recorded := h
  payer := hpay
  moves u hu w hw := by
    obtain ⟨r, h1, h2, h3⟩ := hmove u hu (by cases w <;> simp [ledger, hw])
    have e : (accountRoles c.tape t.n).getD u default = r := by rw [Array.getD_eq_getD_getElem?, h1]; rfl
    have hm := (accountRole_sound (Ps := #[]) h1 h2).2
    rw [h3] at hw
    unfold leastOf
    rw [e]
    obtain ⟨r, l, a⟩ := r
    cases w with
    | lam =>
      refine hm (lamAt u, l) ?_
      cases r with
      | lamports | both => simp [RoleAt.words]
      | exclusive | kept | amount => cases hw
    | amt =>
      refine hm (amtAt u, a) ?_
      cases r with
      | amount | both => simp [RoleAt.words]
      | exclusive | kept | lamports => cases hw
  stores u hu hk := by
    obtain ⟨r, h1, h2, h3⟩ := hmove u hu hk
    exact ⟨r, h1, h2, fun b hb => by obtain ⟨w, g1, g2⟩ := role_words hb; exact ⟨w, by rw [h3]; exact g1, g2⟩⟩
  kept u hu hZ hk := by obtain ⟨h1, h2⟩ := hkeep u hu hZ hk; exact ⟨h1, fun _ => h2⟩

end

#trjitt_verify_axioms held_law
#trjitt_verify_axioms held_kept
#trjitt_verify_axioms certified_shift_abelian_batch_sound
#trjitt_verify_axioms MovesOnly.of_roles

end Trjitt.Decompile.FissionCert
