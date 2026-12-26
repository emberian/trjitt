import Trjitt.Decompile.TokenLifecycleCheck1
import Trjitt.Decompile.TokenLifecycleCheck2
import Trjitt.Decompile.TokenLifecycleCheck3
import Trjitt.Decompile.TokenLifecycleCheck4

/-!
# SPL Token's lifecycle instructions and unusual transfers, from accounts to accounts

For the deployed program, run by the reference interpreter on the runtime's serialized input with frames
side by side:

* `transfer_instr`, `transfer_exec`: Transfer and TransferChecked whose authority is the source or the
  destination, or with one account more than the program needs, be it one of the others or not;
* `close_instr`, `close_exec`: CloseAccount by the owner or the close authority, to itself or to another;
* `sync_instr`, `sync_exec`: SyncNative;
* `init_instr`, `init_exec`: InitializeAccount3, for the native mint and for others.

Each says which accounts the runtime reads back and the exact compute units spent. The units are those of
Emberdancer's native token paths. `certify` checks an ELF file for all the paths, `Witness` has accounts that
meet the hypotheses, and `tests/TokenLifecycle.lean` runs the program on them. The transfers with an authority
of its own and no account more are `TokenFastPath.transfer_instr` and `checked_instr`.
-/

namespace Trjitt.Decompile.TokenLifecycle
open Sbpf MainnetBench SvmSyscalls Sym FastLane RoundTrip Analysis
open _root_.Trjitt.Decompile.Layout (aligned aligned_pad mask_align)
open Token2022Static (u64Known hasInternalCall)
open TokenFastPath (Certificate Ran Deployed Movable Minted debited credited moved size_eq inputs_at)

set_option maxRecDepth 8000

theorem layouts_ok {l : Layout} (h : l ∈ layouts) : l.ok = true := by
  have e : layouts = (layouts.drop 0).take 7 ++ (layouts.drop 7).take 7 ++ (layouts.drop 14).take 7 ++
      (layouts.drop 21).take 7 := by decide +kernel
  rw [e] at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact List.all_eq_true.mp layouts_ok1 l h
  · exact List.all_eq_true.mp layouts_ok2 l h
  · exact List.all_eq_true.mp layouts_ok3 l h
  · exact List.all_eq_true.mp layouts_ok4 l h

/-! ## The serialized input of accounts that may repeat -/

/-- The accounts an instruction names, as the runtime passes them: a key named twice has one account, keys
and owners have 32 bytes, no account is longer than 10 MiB, and there are few. -/
structure Named (accs : List (Pubkey × AccountState)) : Prop where
  one : ∀ x ∈ accs, ∀ y ∈ accs, x.1 = y.1 → x = y
  keys : ∀ x ∈ accs, x.1.size = 32
  owners : ∀ x ∈ accs, x.2.owner.size = 32
  sizes : ∀ x ∈ accs, x.2.data.size ≤ 10485760
  few : accs.length ≤ 255

abbrev inputs (tx : Tx) (accs : List (Pubkey × AccountState)) : Array SolanaAccountInput := accs.toArray.map (toInput tx)
abbrev ser (tx : Tx) (accs : List (Pubkey × AccountState)) (ix : ByteArray) : ByteArray × UInt64 :=
  serializeSolanaInput splTokenProgramId (inputs tx accs) ix

/-- Where `k` is first in `ks`. -/
def firstAt (ks : List Pubkey) (k : Pubkey) : Option Nat := ks.findIdx? (· = k)

section Serialized
variable {tx : Tx} {accs : List (Pubkey × AccountState)} {ix : ByteArray}

theorem keyEq_iff {a b : ByteArray} (ha : a.size = 32) (hb : b.size = 32) : keyEq32 a b = true ↔ a = b := by
  rw [keyEq32_iff]
  exact ⟨fun h => byteArray_ext_get! (ha.trans hb.symm) fun n hn => h n (by omega), fun h k _ => by rw [h]⟩

theorem Named.dup (N : Named accs) {i : Nat} (hi : i < accs.length) :
    dupIdx (inputs tx accs) i = firstAt ((accs.take i).map (·.1)) accs[i].1 := by
  have few := N.few
  have key : ∀ j (hj : j < accs.length), (inputs tx accs)[j]!.key = accs[j].1 := fun j hj => by
    rw [inputs_at tx accs hj]; rfl
  have k32 : ∀ j (hj : j < accs.length), accs[j].1.size = 32 := fun j hj => N.keys _ (List.getElem_mem hj)
  have at' : ∀ j (hj : j < i), ((accs.take i).map (·.1))[j]'(by simp; omega) = (accs[j]'(by omega)).1 := fun j hj => by simp
  have len : ((accs.take i).map (·.1)).length = i := by simp; omega
  cases h : firstAt ((accs.take i).map (·.1)) accs[i].1 with
  | none =>
    rw [dupIdx_eq_none_iff]
    intro j hj _
    rw [key j (by omega), key i hi, Bool.eq_false_iff, ne_eq, keyEq_iff (k32 j (by omega)) (k32 i hi)]
    intro e
    have := List.findIdx?_eq_none_iff.mp h (accs[j]'(by omega)).1 (by
      rw [← at' j hj]; exact List.getElem_mem _)
    simp [e] at this
  | some j =>
    obtain ⟨hj, e, before⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    rw [len] at hj
    rw [at' j hj, decide_eq_true_eq] at e
    cases d : dupIdx (inputs tx accs) i with
    | none =>
      have := (dupIdx_eq_none_iff _ _).mp d j hj (by omega)
      rw [key j (by omega), key i hi, (keyEq_iff (k32 j (by omega)) (k32 i hi)).mpr e] at this
      cases this
    | some j' =>
      obtain ⟨h1, _, h3, h4⟩ := dupIdx_eq_some _ _ _ d
      rw [key j' (by omega), key i hi, keyEq_iff (k32 j' (by omega)) (k32 i hi)] at h3
      congr 1
      rcases Nat.lt_trichotomy j j' with h | h | h
      · have := h4 j h
        rw [key j (by omega), key i hi, (keyEq_iff (k32 j (by omega)) (k32 i hi)).mpr e] at this
        cases this
      · exact h.symm
      · have := before j' h
        rw [at' j' (by omega), h3] at this
        simp at this

/-- The serializer writes a record for an account that does not repeat an earlier one. -/
theorem recordAt {i : Nat} (hi : i < accs.length) (nd : dupIdx (inputs tx accs) i = none) :
    Rec (ser tx accs ix).1 (acctOff 10240 (inputs tx accs) i) (toInput tx accs[i]) := by
  have hi' : i < (inputs tx accs).size := by simpa [inputs] using hi
  rw [← inputs_at tx accs hi]
  exact {
    marker := serialize_marker 10240 _ _ ix hi' nd
    signer := serialize_isSigner 10240 _ _ ix hi' nd
    key := fun j hj => read64_congr fun k hk => by
      rw [Nat.add_assoc (acctOff 10240 (inputs tx accs) i + 8)]
      exact serialize_key_get! 10240 _ _ ix hi' nd (by omega)
    owner := fun k hk => serialize_owner_get! 10240 _ _ ix hi' nd hk
    lamports := serialize_lamports 10240 _ _ ix hi' nd
    len := serialize_dataLen 10240 _ _ ix hi' nd
    data := fun k hk => serialize_data_get! 10240 _ _ ix hi' nd hk
    fits := by
      have e : (ser tx accs ix).1.size = specSize 10240 (inputs tx accs) ix := serialize_size 10240 _ _ ix
      have s := acctOff_succ_le 10240 (inputs tx accs) hi'
      rw [recSize_of_none nd, rentOffset_def] at s
      rw [e]
      show _ + 88 + (inputs tx accs)[i]!.data.size + 10240 ≤ _
      unfold specSize pidOff ixOff ixLenOff
      omega }

/-- What follows a record. -/
theorem next_new {i : Nat} (hi : i < accs.length) (nd : dupIdx (inputs tx accs) i = none) :
    acctOff 10240 (inputs tx accs) (i + 1) = acctOff 10240 (inputs tx accs) i + 10336 + aligned accs[i].2.data.size := by
  rw [acctOff_succ, recSize_of_none nd, rentOffset_def, inputs_at tx accs hi, aligned_pad]
  show _ + (0 + 88 + accs[i].2.data.size + 10240 + (8 - accs[i].2.data.size % 8) % 8 + 8) = _
  omega

/-- An account that repeats number `j` takes eight bytes, the first of which is `j`. -/
theorem next_dup {i j : Nat} (d : dupIdx (inputs tx accs) i = some j) :
    acctOff 10240 (inputs tx accs) (i + 1) = acctOff 10240 (inputs tx accs) i + 8 := by
  rw [acctOff_succ, recSize_of_some d]

theorem dup_marker {i j : Nat} (hi : i < accs.length) (d : dupIdx (inputs tx accs) i = some j) :
    (ser tx accs ix).1.get! (acctOff 10240 (inputs tx accs) i) = j.toUInt8 := by
  have := serialize_rec_get! 10240 splTokenProgramId (inputs tx accs) ix (by simpa [inputs] using hi) (k := 0)
    (by rw [recSize_of_some d]; decide)
  rw [Nat.add_zero] at this
  refine this.trans ?_
  unfold recByte
  rw [d]
  rfl

theorem ser_count : readU64LE (ser tx accs ix).1 0 = accs.length.toUInt64 := by
  have := serialize_count 10240 splTokenProgramId (inputs tx accs) ix
  rwa [Array.size_map, List.size_toArray] at this

theorem ser_size : (ser tx accs ix).1.size = acctOff 10240 (inputs tx accs) accs.length + 8 + ix.size + 32 := by
  have := serialize_size 10240 splTokenProgramId (inputs tx accs) ix
  unfold specSize pidOff ixOff ixLenOff at this
  rwa [Array.size_map, List.size_toArray] at this

theorem ser_ixLen : readU64LE (ser tx accs ix).1 (acctOff 10240 (inputs tx accs) accs.length) = ix.size.toUInt64 := by
  have := serialize_ixLen 10240 splTokenProgramId (inputs tx accs) ix
  unfold ixLenOff at this
  rwa [Array.size_map, List.size_toArray] at this

theorem ser_ix {k : Nat} (hk : k < ix.size) :
    (ser tx accs ix).1.get! (acctOff 10240 (inputs tx accs) accs.length + 8 + k) = ix.get! k := by
  have := serialize_ix_get! 10240 splTokenProgramId (inputs tx accs) ix hk
  unfold ixOff ixLenOff at this
  rwa [Array.size_map, List.size_toArray] at this

/-- The accounts the runtime reads back are those that do not repeat an earlier one, each from its record. -/
theorem Named.firsts (N : Named accs) : ∀ (n i : Nat) (seen : List Pubkey), i + n = accs.length →
    (∀ k, k ∈ seen ↔ k ∈ (accs.take i).map (·.1)) →
    ∀ x ∈ FastLane.firsts (accs.drop i) seen (acctOff 10240 (inputs tx accs) i), ∃ j, ∃ hj : j < accs.length, i ≤ j ∧
      dupIdx (inputs tx accs) j = none ∧ x = (accs[j].1, accs[j].2, acctOff 10240 (inputs tx accs) j) := by
  intro n
  induction n with
  | zero =>
    intro i seen hn _ x hx
    rw [List.drop_eq_nil_of_le (by omega)] at hx
    cases hx
  | succ n ih =>
    intro i seen hn hs x hx
    have hi : i < accs.length := by omega
    rw [List.drop_eq_getElem_cons hi] at hx
    have tk : (accs.take (i + 1)).map (·.1) = (accs.take i).map (·.1) ++ [accs[i].1] := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append]; rfl
    unfold FastLane.firsts at hx
    by_cases hm : accs[i].1 ∈ seen
    · rw [ite_eq_left hm] at hx
      obtain ⟨d, hd⟩ : ∃ d, dupIdx (inputs tx accs) i = some d := by
        rw [N.dup hi]
        cases h : firstAt ((accs.take i).map (·.1)) accs[i].1 with
        | some d => exact ⟨d, rfl⟩
        | none =>
          have := List.findIdx?_eq_none_iff.mp h _ ((hs _).mp hm)
          simp at this
      rw [← next_dup hd] at hx
      obtain ⟨j, hj, h1, h2⟩ := ih (i + 1) seen (by omega) (fun k => by
        rw [tk, List.mem_append, ← hs]
        exact ⟨.inl, fun h => h.elim id fun h => by rw [List.mem_singleton.mp h]; exact hm⟩) x hx
      exact ⟨j, hj, by omega, h2⟩
    · rw [ite_eq_right hm] at hx
      have nd : dupIdx (inputs tx accs) i = none := by
        rw [N.dup hi]
        refine List.findIdx?_eq_none_iff.mpr fun k hk => ?_
        rw [decide_eq_false_iff_not]
        exact fun e => hm (e ▸ (hs k).mpr hk)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨i, hi, Nat.le_refl _, nd, rfl⟩
      · have e : rentOffset (acctOff 10240 (inputs tx accs) i) accs[i].2.data.size 10240 + 8 =
            acctOff 10240 (inputs tx accs) (i + 1) := by
          rw [next_new hi nd, rentOffset_def, aligned_pad]; omega
        rw [e] at hx
        obtain ⟨j, hj, h1, h2⟩ := ih (i + 1) (accs[i].1 :: seen) (by omega) (fun k => by
          rw [tk, List.mem_append, ← hs, List.mem_cons, List.mem_singleton]
          exact Or.comm) x hx
        exact ⟨j, hj, by omega, h2⟩

end Serialized

/-! ## Reading back -/

theorem lamportSum_cons (a : AccountState) (l : List AccountState) :
    lamportSum (a :: l) = a.lamports.toNat + lamportSum l := by
  have h : ∀ (l : List AccountState) (n : Nat), l.foldl (fun s a => s + a.lamports.toNat) n = n + lamportSum l := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons b l ih => intro n; unfold lamportSum; simp only [List.foldl_cons]; rw [ih, ih (0 + _)]; omega
  unfold lamportSum
  simp only [List.foldl_cons]
  rw [h]
  unfold lamportSum
  omega

theorem collect_cons {tx : Tx} {pid : Pubkey} {out : ByteArray} {k : Pubkey} {pre post : AccountState} {h : Nat}
    {rest : List (Pubkey × AccountState × Nat)} {ps : List (Pubkey × AccountState)} (hr : readAccount out h pre = some post)
    (hc : checkAccount pid (tx.isWritable k) pre post = none) (ht : collect tx pid out rest = .ok ps) :
    collect tx pid out ((k, pre, h) :: rest) = .ok ((k, post) :: ps) := by
  unfold collect
  simp only [hr, hc, ht]

/-- The accounts of a list of records, without their places. -/
def accounts (l : List (Pubkey × AccountState × Nat)) : List (Pubkey × AccountState) := l.map fun x => (x.1, x.2.1)

theorem collect_same {tx : Tx} {pid : Pubkey} {out : ByteArray} (l : List (Pubkey × AccountState × Nat))
    (h : ∀ x ∈ l, readAccount out x.2.2 x.2.1 = some x.2.1) : collect tx pid out l = .ok (accounts l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨k, pre, i⟩ := x
    have h0 : readAccount out i pre = some pre := h (k, pre, i) (List.mem_cons_self ..)
    have h1 : checkAccount pid (tx.isWritable k) pre pre = none := TokenFastPath.checkAccount_same
    exact collect_cons h0 h1 (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Accounts behind a head without repetitions -/

section Tail
variable {tx : Tx} {hd : List (Pubkey × AccountState)} {A : Pubkey × AccountState} {extra : Option (Pubkey × AccountState)}
  {ix : ByteArray}

theorem firstAt_some {ks : List Pubkey} {k : Pubkey} {j : Nat} (h : firstAt ks k = some j) :
    ∃ hj : j < ks.length, ks[j] = k ∧ firstAt (ks.take j) ks[j] = none := by
  obtain ⟨hj, e, before⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [decide_eq_true_eq] at e
  refine ⟨hj, e, List.findIdx?_eq_none_iff.mpr fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_take] at hi
  rw [List.getElem_take, decide_eq_false_iff_not, e]
  have := before i (by omega)
  simpa using this

/-- The entry of an account behind the head: a record of its own at `p`, or the number of the account it
repeats. `q` is where the next entry begins. -/
structure Entry (b : ByteArray) (tx : Tx) (accs : List (Pubkey × AccountState)) (d : Option Nat) (p q : Nat)
    (X : Pubkey × AccountState) : Prop where
  fresh : d = none → Rec b p (toInput tx X) ∧ q = p + 10336 + aligned X.2.data.size
  again : ∀ j, d = some j → b.get! p = j.toUInt8 ∧ q = p + 8 ∧ j < accs.length ∧
    Rec b (acctOff 10240 (inputs tx accs) j) (toInput tx X)

theorem entry {accs : List (Pubkey × AccountState)} (N : Named accs) {i : Nat} (hi : i < accs.length) :
    Entry (ser tx accs ix).1 tx accs (firstAt ((accs.take i).map (·.1)) accs[i].1) (acctOff 10240 (inputs tx accs) i)
      (acctOff 10240 (inputs tx accs) (i + 1)) accs[i] where
  fresh h := by
    have nd := (N.dup (tx := tx) hi).trans h
    exact ⟨recordAt hi nd, next_new hi nd⟩
  again j h := by
    have d := (N.dup (tx := tx) hi).trans h
    obtain ⟨hj, e, none'⟩ := firstAt_some h
    rw [List.length_map, List.length_take] at hj
    have hj' : j < accs.length := by omega
    have ej : ((accs.take i).map (·.1))[j]'(by rw [List.length_map, List.length_take]; omega) = accs[j].1 := by simp
    rw [ej] at e none'
    have same : accs[j] = accs[i] := N.one _ (List.getElem_mem hj') _ (List.getElem_mem hi) e
    have nd : dupIdx (inputs tx accs) j = none := by
      rw [N.dup hj', ← none']
      congr 1
      rw [List.map_take, List.map_take, List.take_take, Nat.min_eq_left (by omega)]
    refine ⟨dup_marker hi d, next_dup d, hj', ?_⟩
    rw [← same]
    exact recordAt hj' nd

end Tail

/-! ## Transfers -/

section Transfer
variable {tx : Tx} {S D A : Pubkey × AccountState} {mint extra : Option (Pubkey × AccountState)} {ix : ByteArray}

/-- The accounts of a transfer: the source, the mint of a TransferChecked, the destination, the authority
and, possibly, one more. -/
def named (S : Pubkey × AccountState) (mint : Option (Pubkey × AccountState)) (D A : Pubkey × AccountState)
    (extra : Option (Pubkey × AccountState)) : List (Pubkey × AccountState) :=
  S :: (mint.toList ++ D :: A :: extra.toList)

/-- The keys in front of the authority. -/
def headKeys (S : Pubkey × AccountState) (mint : Option (Pubkey × AccountState)) (D : Pubkey × AccountState) :
    List Pubkey := S.1 :: (mint.toList.map (·.1) ++ [D.1])

/-- The layout of these accounts. -/
def layoutOf (S : Pubkey × AccountState) (mint : Option (Pubkey × AccountState)) (D A : Pubkey × AccountState)
    (extra : Option (Pubkey × AccountState)) : Layout :=
  ⟨mint.isSome, firstAt (headKeys S mint D) A.1, extra.map fun X => firstAt (headKeys S mint D ++ [A.1]) X.1⟩

/-- Where everything is. `p` is the end of the authority's entry, `q` that of the last account. -/
structure Placed (b : ByteArray) (tx : Tx) (S : Pubkey × AccountState) (mint : Option (Pubkey × AccountState))
    (D A : Pubkey × AccountState) (extra : Option (Pubkey × AccountState)) (ix : ByteArray) (l : Layout) (p q : Nat) :
    Prop where
  size : b.size = q + 8 + ix.size + 32
  count : readU64LE b 0 = l.count.toUInt64
  src : Rec b 8 (toInput tx S)
  minted : ∀ M, mint = some M → Rec b 10512 (toInput tx M)
  dst : Rec b l.dst (toInput tx D)
  auth : Rec b l.auth' (toInput tx A)
  new1 : l.auth = none → p = l.tail + 10336 + aligned A.2.data.size
  dup1 : ∀ j, l.auth = some j → b.get! l.tail = j.toUInt8 ∧ p = l.tail + 8
  last : l.extra = none → q = p
  new2 : l.extra = some none → ∃ X, extra = some X ∧ Rec b p (toInput tx X) ∧ q = p + 10336 + aligned X.2.data.size
  dup2 : ∀ j, l.extra = some (some j) → b.get! p = j.toUInt8 ∧ q = p + 8 ∧ j < 256
  ixLen : readU64LE b q = ix.size.toUInt64
  ixAt : ∀ k, k < ix.size → b.get! (q + 8 + k) = ix.get! k
  rest : ∀ x ∈ FastLane.firsts (A :: extra.toList) (headKeys S mint D).reverse l.tail,
    Rec b x.2.2 (toInput tx (x.1, x.2.1)) ∧ l.tail ≤ x.2.2 ∧ (x.1, x.2.1) ∈ named S mint D A extra

theorem placed_behind {hd : List (Pubkey × AccountState)} (e : named S mint D A extra = hd ++ A :: extra.toList)
    (hk : hd.map (·.1) = headKeys S mint D) (N : Named (named S mint D A extra))
    (src : Rec (ser tx (named S mint D A extra) ix).1 8 (toInput tx S))
    (minted : ∀ M, mint = some M → Rec (ser tx (named S mint D A extra) ix).1 10512 (toInput tx M))
    (dst : Rec (ser tx (named S mint D A extra) ix).1 (layoutOf S mint D A extra).dst (toInput tx D))
    (hT : acctOff 10240 (inputs tx (named S mint D A extra)) hd.length = (layoutOf S mint D A extra).tail)
    (hrec : ∀ j, j < hd.length →
      acctOff 10240 (inputs tx (named S mint D A extra)) j = (layoutOf S mint D A extra).record j) :
    ∃ p q, Placed (ser tx (named S mint D A extra) ix).1 tx S mint D A extra ix (layoutOf S mint D A extra) p q := by
  have len : (headKeys S mint D).length = hd.length := by rw [← hk, List.length_map]
  have n0 : (named S mint D A extra).length = hd.length + 1 + extra.toList.length := by rw [e]; simp; omega
  have cnt : (named S mint D A extra).length = (layoutOf S mint D A extra).count := by
    cases mint <;> cases extra <;> rfl
  have i0 : hd.length < (named S mint D A extra).length := by omega
  have a0 : (named S mint D A extra)[hd.length] = A := by simp [e]
  have t0 : ((named S mint D A extra).take hd.length).map (·.1) = headKeys S mint D := by rw [← hk, e]; simp
  have E0 := entry (tx := tx) (ix := ix) N i0
  rw [a0, t0, hT] at E0
  have rest := N.firsts (tx := tx) (1 + extra.toList.length) hd.length (headKeys S mint D).reverse (by omega)
    (fun k => by rw [t0, List.mem_reverse])
  rw [show (named S mint D A extra).drop hd.length = A :: extra.toList by rw [e]; simp, hT] at rest
  have rest : ∀ x ∈ FastLane.firsts (A :: extra.toList) (headKeys S mint D).reverse (layoutOf S mint D A extra).tail,
      Rec (ser tx (named S mint D A extra) ix).1 x.2.2 (toInput tx (x.1, x.2.1)) ∧ (layoutOf S mint D A extra).tail ≤ x.2.2 ∧
        (x.1, x.2.1) ∈ named S mint D A extra := by
    intro x hx
    obtain ⟨j, hj, h1, nd, rfl⟩ := rest x hx
    refine ⟨recordAt hj nd, ?_, List.getElem_mem hj⟩
    rw [← hT]
    exact acctOff_mono 10240 _ h1
  have auth : Rec (ser tx (named S mint D A extra) ix).1 (layoutOf S mint D A extra).auth' (toInput tx A) := by
    unfold Layout.auth'
    cases h : (layoutOf S mint D A extra).auth with
    | none => exact (E0.fresh h).1
    | some j =>
      have h1 := E0.again j h
      obtain ⟨hj, -⟩ := firstAt_some h
      rw [len] at hj
      have := h1.2.2.2
      rw [hrec j hj] at this
      exact this
  have size := ser_size (tx := tx) (accs := named S mint D A extra) (ix := ix)
  have ixl := ser_ixLen (tx := tx) (accs := named S mint D A extra) (ix := ix)
  have ixa := fun k hk => ser_ix (tx := tx) (accs := named S mint D A extra) (ix := ix) (k := k) hk
  have count := ser_count (tx := tx) (accs := named S mint D A extra) (ix := ix)
  rw [cnt] at count
  cases hx : extra with
  | none =>
    subst hx
    have n1 : (named S mint D A none).length = hd.length + 1 := n0
    rw [n1] at size ixl ixa
    exact ⟨_, _, {
      size := size, count := count, src := src, minted := minted, dst := dst, auth := auth
      new1 := fun h => (E0.fresh h).2
      dup1 := fun j h => ⟨(E0.again j h).1, (E0.again j h).2.1⟩
      last := fun _ => rfl
      new2 := fun h => (nomatch h)
      dup2 := fun _ h => (nomatch h)
      ixLen := ixl, ixAt := ixa, rest := rest }⟩
  | some X =>
    subst hx
    have n1 : (named S mint D A (some X)).length = hd.length + 1 + 1 := n0
    rw [n1] at size ixl ixa
    have i1 : hd.length + 1 < (named S mint D A (some X)).length := by omega
    have a1 : (named S mint D A (some X))[hd.length + 1] = X := by simp [e]
    have t1 : ((named S mint D A (some X)).take (hd.length + 1)).map (·.1) = headKeys S mint D ++ [A.1] := by
      rw [← hk, e]; simp [List.take_append, List.take_of_length_le]
    have E1 := entry (tx := tx) (ix := ix) N i1
    rw [a1, t1] at E1
    exact ⟨_, _, {
      size := size, count := count, src := src, minted := minted, dst := dst, auth := auth
      new1 := fun h => (E0.fresh h).2
      dup1 := fun j h => ⟨(E0.again j h).1, (E0.again j h).2.1⟩
      last := fun h => (nomatch h)
      new2 := fun h => by
        have h : firstAt (headKeys S mint D ++ [A.1]) X.1 = none := Option.some.inj h
        exact ⟨X, rfl, E1.fresh h⟩
      dup2 := fun j h => by
        have h : firstAt (headKeys S mint D ++ [A.1]) X.1 = some j := Option.some.inj h
        have few := N.few
        have := E1.again j h
        exact ⟨this.1, this.2.1, by omega⟩
      ixLen := ixl, ixAt := ixa, rest := rest }⟩

theorem firstAt_nil (k : Pubkey) : firstAt [] k = none := rfl

theorem firstAt_none {ks : List Pubkey} {k : Pubkey} (h : k ∉ ks) : firstAt ks k = none :=
  List.findIdx?_eq_none_iff.mpr fun x hx => by
    rw [decide_eq_false_iff_not]; exact fun e => h (e ▸ hx)

theorem placed (N : Named (named S mint D A extra)) (hS : S.2.data.size = 165) (hD : D.2.data.size = 165)
    (hM : ∀ M, mint = some M → M.2.data.size = 82 ∧ S.1 ≠ M.1 ∧ M.1 ≠ D.1) (ne : S.1 ≠ D.1) :
    ∃ p q, Placed (ser tx (named S mint D A extra) ix).1 tx S mint D A extra ix (layoutOf S mint D A extra) p q := by
  cases mint with
  | none =>
    have l0 : 0 < (named S none D A extra).length := by simp [named]
    have l1 : 1 < (named S none D A extra).length := by simp [named]
    have d0 : dupIdx (inputs tx (named S none D A extra)) 0 = none := N.dup l0
    have d1 : dupIdx (inputs tx (named S none D A extra)) 1 = none :=
      (N.dup l1).trans (firstAt_none (by simpa [named] using Ne.symm ne))
    have o1 : acctOff 10240 (inputs tx (named S none D A extra)) 1 = 10512 := by
      rw [next_new l0 d0]; show 8 + 10336 + aligned S.2.data.size = _; rw [hS]; rfl
    have o2 : acctOff 10240 (inputs tx (named S none D A extra)) 2 = 21016 := by
      rw [next_new l1 d1, o1]; show 10512 + 10336 + aligned D.2.data.size = _; rw [hD]; rfl
    have r1 := recordAt (ix := ix) l1 d1
    rw [o1] at r1
    exact placed_behind (hd := [S, D]) rfl rfl N (recordAt l0 d0) (fun _ h => (nomatch h)) r1 o2 fun j hj => by
      rcases (by simp at hj; omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · exact o1
  | some M =>
    obtain ⟨m1, m2, m3⟩ := hM M rfl
    have l0 : 0 < (named S (some M) D A extra).length := by simp [named]
    have l1 : 1 < (named S (some M) D A extra).length := by simp [named]
    have l2 : 2 < (named S (some M) D A extra).length := by simp [named]
    have d0 : dupIdx (inputs tx (named S (some M) D A extra)) 0 = none := N.dup l0
    have d1 : dupIdx (inputs tx (named S (some M) D A extra)) 1 = none :=
      (N.dup l1).trans (firstAt_none (by simpa [named] using Ne.symm m2))
    have d2 : dupIdx (inputs tx (named S (some M) D A extra)) 2 = none :=
      (N.dup l2).trans (firstAt_none (by simpa [named] using ⟨Ne.symm ne, Ne.symm m3⟩))
    have o1 : acctOff 10240 (inputs tx (named S (some M) D A extra)) 1 = 10512 := by
      rw [next_new l0 d0]; show 8 + 10336 + aligned S.2.data.size = _; rw [hS]; rfl
    have o2 : acctOff 10240 (inputs tx (named S (some M) D A extra)) 2 = 20936 := by
      rw [next_new l1 d1, o1]; show 10512 + 10336 + aligned M.2.data.size = _; rw [m1]; rfl
    have o3 : acctOff 10240 (inputs tx (named S (some M) D A extra)) 3 = 31440 := by
      rw [next_new l2 d2, o2]; show 20936 + 10336 + aligned D.2.data.size = _; rw [hD]; rfl
    have r1 := recordAt (ix := ix) l1 d1
    have r2 := recordAt (ix := ix) l2 d2
    rw [o1] at r1
    rw [o2] at r2
    exact placed_behind (hd := [S, M, D]) rfl rfl N (recordAt l0 d0) (fun _ h => by cases h; exact r1) r2 o3 fun j hj => by
      rcases (by simp at hj; omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rfl
      · exact o1
      · exact o2

end Transfer

/-! ## What the paths ask, in terms of the input -/

section Asks
variable {b : ByteArray} {r2 : UInt64} {vars : List UInt64}

theorem u64Known_holds {o : Nat} {v : UInt64} (h : readU64LE b o = v) : ∀ x ∈ u64Known o v, b.get! x.1 = x.2 := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hk
  show b.get! (o + k) = ((v >>> (8 * k).toUInt64) &&& 255).toUInt8
  rw [and255, UInt8.toUInt8_toUInt64, ← h]
  exact (leByte_read b o k hk).symm

theorem word_eval (i : Nat) : (E.rd .b8 i).eval (env b r2 vars) = readU64LE b i := rfl
theorem byte_eval (i : Nat) : (E.rd .b1 i).eval (env b r2 vars) = (b.get! i).toUInt64 := rfl

theorem holds_ne {x y : E} {t : Bool} {ρ : Sym.Env} : (Cond.jcc false .ne x y t).holds ρ ↔ (x.eval ρ != y.eval ρ) = t := Iff.rfl
theorem holds_eq {x y : E} {t : Bool} {ρ : Sym.Env} : (Cond.jcc false .eq x y t).holds ρ ↔ (x.eval ρ == y.eval ρ) = t := Iff.rfl
theorem holds_lt {x y : E} {t : Bool} {ρ : Sym.Env} : (Cond.jcc false .lt x y t).holds ρ ↔ decide (x.eval ρ < y.eval ρ) = t := Iff.rfl
theorem holds_gt {x y : E} {t : Bool} {ρ : Sym.Env} : (Cond.jcc false .gt x y t).holds ρ ↔ decide (x.eval ρ > y.eval ρ) = t := Iff.rfl
theorem holds_ge {x y : E} {t : Bool} {ρ : Sym.Env} : (Cond.jcc false .ge x y t).holds ρ ↔ decide (x.eval ρ ≥ y.eval ρ) = t := Iff.rfl

theorem eqWord_holds {x y : E} {t : Bool} {ρ : Sym.Env} (h : x.eval ρ = y.eval ρ ↔ t = true) : ∀ c ∈ eqWord x y t, c.holds ρ := by
  intro c hc
  simp only [eqWord, List.mem_cons, List.not_mem_nil, or_false] at hc
  cases t with
  | false =>
    have n : x.eval ρ ≠ y.eval ρ := fun e => Bool.false_ne_true (h.mp e)
    rcases hc with rfl | rfl
    · exact bne_iff_ne.mpr n
    · exact bne_iff_ne.mpr n.symm
  | true =>
    rcases hc with rfl | rfl <;> rw [holds_ne, h.mpr rfl] <;> exact bne_self_eq_false _

theorem sameKey_holds {x y : Nat} (h : ∀ i ∈ [0, 8, 16, 24], readU64LE b (x + i) = readU64LE b (y + i)) :
    ∀ c ∈ sameKey x y, c.holds (env b r2 vars) := by
  intro c hc
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
  exact eqWord_holds (by rw [word_eval, word_eval, h i hi]; simp) c hc

theorem isByte_holds {i : Nat} {v : UInt8} (h : b.get! i = v) : ∀ c ∈ isByte i v.toUInt64, c.holds (env b r2 vars) := by
  intro c hc
  rw [List.mem_singleton.mp hc, holds_ne, byte_eval, h]
  simp [E.eval]

theorem inUse_holds {i : Nat} (h : b.get! i = 1) : ∀ c ∈ inUse i, c.holds (env b r2 vars) := by
  intro c hc
  simp only [inUse, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · rw [holds_gt, byte_eval, h]; show decide ((1 : UInt8).toUInt64 > 2) = false; decide
  · rw [holds_eq, byte_eval, h]; show ((1 : UInt8).toUInt64 == 0) = false; decide
  · rw [holds_eq, byte_eval, h]; show ((1 : UInt8).toUInt64 == 2) = false; decide

theorem ownedBy_holds {h : Nat} {x : SolanaAccountInput} (R : Rec b h x) (ho : x.owner = splTokenProgramId) :
    ∀ c ∈ ownedBy h, c.holds (env b r2 vars) := by
  obtain ⟨q0, q1, q2, q3⟩ := TokenFastPath.program_words
  have w : ∀ i, i + 8 ≤ 32 → readU64LE b (h + 40 + i) = readU64LE splTokenProgramId i := fun i hi => by
    rw [← ho]; exact R.ownerWord i hi
  intro c hc
  obtain ⟨⟨i, v⟩, hi, hc⟩ := List.mem_flatMap.mp hc
  have : readU64LE b (h + 40 + i) = v := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (w 0 (by omega)).trans q0
    · exact (w 8 (by omega)).trans q1
    · exact (w 16 (by omega)).trans q2
    · exact (w 24 (by omega)).trans q3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rw [holds_ne, word_eval, this]; simp [E.eval]
  · rw [holds_eq, word_eval, this]; simp [E.eval]

/-! ### Addresses -/

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem at_toNat {n : Nat} (h : n < 2 ^ 40) : ((0x400000000 : UInt64) + UInt64.ofNat n).toNat = 0x400000000 + n := by
  rw [UInt64.toNat_add, ofNat_toNat (by omega)]
  exact Nat.mod_eq_of_lt (by change 0x400000000 + n < _; omega)

theorem behind_eval {p n : E} {ρ : Sym.Env} {h m : Nat} (hp : p.eval ρ = 0x400000000 + UInt64.ofNat h)
    (hn : n.eval ρ = UInt64.ofNat m) (h8 : h % 8 = 0) (hh : h < 2 ^ 38) (hm : m < 2 ^ 38) :
    (behind p n).eval ρ = 0x400000000 + UInt64.ofNat (h + 10336 + aligned m) := by
  have e : (behind p n).eval ρ = (((p.eval ρ + n.eval ρ + 10336) + 7) &&& 18446744073709551608) := by
    show ((p.eval ρ + n.eval ρ + 10343) &&& 18446744073709551608 : UInt64) = _
    rw [UInt64.add_assoc _ 10336 7]; rfl
  have al : aligned m ≤ m + 7 := by unfold aligned; omega
  have s : (p.eval ρ + n.eval ρ + 10336).toNat = 0x400000000 + h + m + 10336 := by
    rw [hp, hn, UInt64.toNat_add, UInt64.toNat_add, at_toNat (by omega), ofNat_toNat (by omega)]
    change ((0x400000000 + h + m) % 2 ^ 64 + 10336) % 2 ^ 64 = _
    omega
  apply UInt64.toNat_inj.mp
  rw [e, mask_align _ (by rw [s]; omega), s, at_toNat (by omega)]
  unfold aligned
  omega

theorem plus_eval {p : E} {ρ : Sym.Env} {h : Nat} {k : UInt64} (hp : p.eval ρ = 0x400000000 + UInt64.ofNat h) :
    (plus p k).eval ρ = 0x400000000 + UInt64.ofNat (h + k.toNat) := by
  have e : (plus p k).eval ρ = p.eval ρ + k := by
    unfold plus
    split
    · rfl
    · rfl
  rw [e, hp, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]

/-- A look at `k` bytes behind a known place. -/
theorem look_at {p : E} {off : Int16} {w : MemWidth} {val : E} {h N : Nat} (k : Nat)
    (hp : p.eval (env b r2 vars) = 0x400000000 + UInt64.ofNat h) (ho : offU off = UInt64.ofNat k) (hN : N ≤ h + k)
    (hs : h + k + w.bytes.toNat ≤ b.size) (hv : readInput b w (h + k) = val.eval (env b r2 vars)) :
    (Look.mk p off w val).holds N (env b r2 vars) :=
  ⟨h + k, by dsimp only; rw [hp, ho, UInt64.ofNat_add, UInt64.add_assoc], hN, hs, hv⟩

end Asks

section Transfer
variable {tx : Tx} {S D A : Pubkey × AccountState} {mint extra : Option (Pubkey × AccountState)} {ix : ByteArray}
  {b : ByteArray} {l : Layout} {p q : Nat}

/-- The variables of a transfer's path. -/
def words (extra : Option (Pubkey × AccountState)) (ix : ByteArray) : List UInt64 :=
  [(extra.map fun X => X.2.data.size.toUInt64).getD 0, ix.size.toUInt64, readU64LE ix 1, (ix.get! 9).toUInt64]

theorem Placed.known (P : Placed b tx S mint D A extra ix l p q) (hS : S.2.data.size = 165) (hD : D.2.data.size = 165)
    (hM : ∀ M, mint = some M → M.2.data.size = 82) (hc : l.checked = mint.isSome) : ∀ x ∈ l.known, b.get! x.1 = x.2 := by
  intro x hx
  simp only [Layout.known, List.mem_append] at hx
  rcases hx with (((h | h) | h) | h) | h
  · exact u64Known_holds P.count x h
  · exact u64Known_holds (P.src.len.trans (by show S.2.data.size.toUInt64 = _; rw [hS]; rfl)) x h
  · exact u64Known_holds (P.dst.len.trans (by show D.2.data.size.toUInt64 = _; rw [hD]; rfl)) x h
  · split at h
    · rename_i c
      rw [hc] at c
      obtain ⟨M, rfl⟩ := Option.isSome_iff_exists.mp c
      exact u64Known_holds ((P.minted M rfl).len.trans (by show M.2.data.size.toUInt64 = _; rw [hM M rfl]; rfl)) x h
    · cases h
  · split at h
    · cases h
    · rename_i j e
      rw [List.mem_singleton.mp h]
      exact (P.dup1 j e).1

theorem tail_mod (l : Layout) : l.tail % 8 = 0 ∧ l.tail ≤ 31440 := by
  unfold Layout.tail Layout.dst; split <;> decide

theorem aligned_mod (n : Nat) : aligned n % 8 = 0 ∧ aligned n ≤ n + 7 := by unfold aligned; omega

theorem Placed.after1 (P : Placed b tx S mint D A extra ix l p q) (small : A.2.data.size ≤ 10485760) :
    p % 8 = 0 ∧ l.size ≤ p ∧ p ≤ 10527550 := by
  have t := tail_mod l
  have a := aligned_mod A.2.data.size
  unfold Layout.size
  cases h : l.auth with
  | none => have := P.new1 h; simp only [Option.isNone_none, ite_true]; omega
  | some j => have := (P.dup1 j h).2; simp only [Option.isNone_some, Bool.false_eq_true, ite_false]; omega

theorem Placed.after2 (P : Placed b tx S mint D A extra ix l p q) (small : A.2.data.size ≤ 10485760)
    (small' : ∀ X, extra = some X → X.2.data.size ≤ 10485760) : l.size ≤ q ∧ q ≤ 21023660 := by
  obtain ⟨_, h1, h2⟩ := P.after1 small
  cases h : l.extra with
  | none => have := P.last h; omega
  | some d =>
    cases d with
    | none =>
      obtain ⟨X, e, _, hq⟩ := P.new2 h
      have := aligned_mod X.2.data.size
      have := small' X e
      omega
    | some j => have := (P.dup2 j h).2.1; omega

theorem Placed.ptr1 (P : Placed b tx S mint D A extra ix l p q) (small : A.2.data.size ≤ 10485760) (r2 : UInt64) :
    l.ptr1.eval (env b r2 (words extra ix)) = 0x400000000 + UInt64.ofNat p := by
  have t := tail_mod l
  unfold Layout.ptr1
  cases h : l.auth with
  | none =>
    have e : l.auth' = l.tail := by unfold Layout.auth'; rw [h]
    have R := P.auth
    rw [e] at R
    rw [P.new1 h]
    exact behind_eval rfl R.len t.1 (by omega) (by show A.2.data.size < _; omega)
  | some j =>
    rw [(P.dup1 j h).2, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl

theorem Placed.ptr2 (P : Placed b tx S mint D A extra ix l p q) (small : A.2.data.size ≤ 10485760)
    (small' : ∀ X, extra = some X → X.2.data.size ≤ 10485760) (r2 : UInt64) :
    l.ptr2.eval (env b r2 (words extra ix)) = 0x400000000 + UInt64.ofNat q := by
  have h1 := P.ptr1 small r2
  obtain ⟨m, _, hp⟩ := P.after1 small
  unfold Layout.ptr2
  cases h : l.extra with
  | none => rw [P.last h]; exact h1
  | some d =>
    cases d with
    | none =>
      obtain ⟨X, e, _, hq⟩ := P.new2 h
      subst e
      rw [hq]
      exact behind_eval h1 rfl m (by omega) (by have := small' X rfl; omega)
    | some j => rw [(P.dup2 j h).2.1]; exact plus_eval h1

theorem Placed.looks (P : Placed b tx S mint D A extra ix l p q) (small : A.2.data.size ≤ 10485760)
    (small' : ∀ X, extra = some X → X.2.data.size ≤ 10485760) (r2 : UInt64)
    (hi : (if l.checked then 10 else 9) ≤ ix.size) (ht : ix.get! 0 = if l.checked then 12 else 3) :
    ∀ x ∈ l.looks, x.holds l.size (env b r2 (words extra ix)) := by
  have e1 := P.ptr1 small r2
  have e2 := P.ptr2 small small' r2
  obtain ⟨_, a1, _⟩ := P.after1 small
  obtain ⟨a2, _⟩ := P.after2 small small'
  have sz := P.size
  have ixw : readU64LE b (q + 9) = readU64LE ix 1 := read64_congr fun k hk => by
    have := P.ixAt (1 + k) (by split at hi <;> omega)
    rw [← this]; congr 1; omega
  intro x hx
  simp only [Layout.looks, List.mem_append] at hx
  rcases hx with (h | h) | h
  · split at h
    · cases h
    · rename_i e
      obtain ⟨X, rfl, R, hq⟩ := P.new2 e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact look_at 0 e1 rfl (by omega) (by show p + 0 + 1 ≤ _; omega)
          (by show (b.get! p).toUInt64 = 255; rw [R.marker]; rfl)
      · exact look_at 80 e1 (by decide) (by omega) (by show p + 80 + 8 ≤ _; omega) R.len
    · rename_i j e
      obtain ⟨m, hq, hj⟩ := P.dup2 j e
      rw [List.mem_singleton.mp h]
      exact look_at 0 e1 rfl (by omega) (by show p + 0 + 1 ≤ _; omega)
        (by
          show (b.get! p).toUInt64 = j.toUInt64
          rw [m]
          apply UInt64.toNat_inj.mp
          rw [UInt8.toNat_toUInt64]
          show (UInt8.ofNat j).toNat = (UInt64.ofNat j).toNat
          rw [UInt8.toNat_ofNat', ofNat_toNat (by omega), Nat.mod_eq_of_lt hj])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact look_at 0 e2 rfl (by omega) (by show q + 0 + 8 ≤ _; omega) P.ixLen
    · refine look_at 8 e2 (by decide) (by omega) (by show q + 8 + 1 ≤ _; omega) ?_
      show (b.get! (q + 8)).toUInt64 = _
      have := P.ixAt 0 (by split at hi <;> omega)
      rw [show q + 8 = q + 8 + 0 from rfl, this, ht]
      split <;> rfl
  · split at h
    · rename_i c
      rw [ite_eq_left c] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact look_at 9 e2 (by decide) (by omega) (by show q + 9 + 8 ≤ _; omega) ixw
      · exact look_at 17 e2 (by decide) (by omega) (by show q + 17 + 1 ≤ _; omega)
          (by show (b.get! (q + 17)).toUInt64 = (ix.get! 9).toUInt64; rw [← P.ixAt 9 (by omega)])
    · rw [List.mem_singleton.mp h]
      have := plus_eval (k := 9) e2
      exact look_at 0 this rfl (by show _ ≤ q + 9 + 0; omega) (by show q + 9 + 0 + 8 ≤ _; split at hi <;> omega) ixw

/-- The kind of a transfer. -/
def kindOf (S : Pubkey × AccountState) (a : UInt64) : Kind := ⟨S.2.data.get! 109 == 1, S.2.data.get! 72 == 1, a == 0⟩

theorem byte_is {x n : UInt8} {t : Bool} (h : (x == n) = t) : (x.toUInt64 != n.toUInt64) = !t := by
  subst h
  by_cases e : x = n
  · subst e; simp
  · rw [TokenFastPath.byte_ne e, beq_eq_false_iff_ne.mpr e]; rfl

theorem Placed.kind (P : Placed b tx S mint D A extra ix l p q) (M : Movable tx S D A (readU64LE ix 1)) (r2 : UInt64) :
    ∀ x ∈ l.kind (kindOf S (readU64LE ix 1)), x.holds (env b r2 (words extra ix)) := by
  have zS : (toInput tx S).data.size = 165 := M.srcLen
  have a0 : readU64LE b (l.auth' + 8) = readU64LE A.1 0 := P.auth.key 0 (by omega)
  intro x hx
  simp only [Layout.kind, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl) | h
  · exact holds_eq.mpr rfl
  · refine holds_ne.mpr ?_
    rw [byte_eval, show b.get! 205 = S.2.data.get! 109 from P.src.data 109 (by omega)]
    exact byte_is (n := 1) rfl
  · refine holds_ne.mpr ?_
    rw [byte_eval, show b.get! 168 = S.2.data.get! 72 from P.src.data 72 (by omega)]
    exact byte_is (n := 1) rfl
  · split at h
    · rename_i d
      refine eqWord_holds (iff_of_false ?_ Bool.false_ne_true) x h
      rw [word_eval, word_eval, a0, show readU64LE b 172 = readU64LE S.2.data 76 from P.src.word 76 (by omega)]
      exact M.delegate (beq_iff_eq.mp d)
    · cases h

/-- `Minted`, if there is a mint. -/
def MintOk (S : Pubkey × AccountState) (mint : Option (Pubkey × AccountState)) (ix : ByteArray) : Prop :=
  ∀ M, mint = some M → Minted S M ix

theorem Placed.conds (P : Placed b tx S mint D A extra ix l p q) (M : Movable tx S D A (readU64LE ix 1))
    (T : MintOk S mint ix) (hS : S.2.owner = splTokenProgramId) (hD : D.2.owner = splTokenProgramId)
    (hc : l.checked = mint.isSome) (r2 : UInt64) (hi : (if l.checked then 10 else 9) ≤ ix.size) (hj : ix.size ≤ 10485760) :
    ∀ x ∈ l.conds, x.holds (env b r2 (words extra ix)) := by
  have zS : (toInput tx S).data.size = 165 := M.srcLen
  have zD : (toInput tx D).data.size = 165 := M.dstLen
  have w0 : ∀ i, i + 8 ≤ 165 → readU64LE b (8 + 88 + i) = readU64LE S.2.data i := fun i h => P.src.word i (by omega)
  have w1 : ∀ i, i + 8 ≤ 165 → readU64LE b (l.dst + 88 + i) = readU64LE D.2.data i := fun i h => P.dst.word i (by omega)
  have sm := size_eq (n := ix.size) (by omega)
  have fund := UInt64.le_iff_toNat_le.mp M.funds
  have h160 : readU64LE b 160 = readU64LE S.2.data 64 := w0 64 (by omega)
  intro x hx
  simp only [Layout.conds, List.mem_append] at hx
  rcases hx with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · have ixn : (plus (.var 2) 18446744073709551615).eval (env b r2 (words extra ix)) = UInt64.ofNat (ix.size - 1) := by
      show ix.size.toUInt64 + 18446744073709551615 = _
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, sm, ofNat_toNat (by omega)]
      change (ix.size + 18446744073709551615) % 18446744073709551616 = _
      split at hi <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · refine holds_eq.mpr (beq_eq_false_iff_ne.mpr fun e => ?_)
      have := congrArg UInt64.toNat e
      change ix.size.toUInt64.toNat = 0 at this
      rw [sm] at this
      split at hi <;> omega
    · refine holds_lt.mpr (decide_eq_false fun e => ?_)
      have := UInt64.lt_iff_toNat_lt.mp e
      rw [ixn, ofNat_toNat (by omega)] at this
      split at hi <;> rename_i c
      · rw [ite_eq_left c] at this; change _ < 9 at this; omega
      · rw [ite_eq_right c] at this; change _ < 8 at this; omega
    · refine holds_lt.mpr (decide_eq_false fun e => ?_)
      have := UInt64.lt_iff_toNat_lt.mp e
      rw [word_eval, h160] at this
      change _ < (readU64LE ix 1).toNat at this
      omega
    · refine holds_ge.mpr (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))
      rw [word_eval, h160]
      exact fund
  · exact isByte_holds P.dst.marker x h
  · exact inUse_holds ((P.src.data 108 (by omega)).trans M.srcState) x h
  · exact inUse_holds (i := l.dst + 196) ((P.dst.data 108 (by omega)).trans M.dstState) x h
  · split at h
    · rename_i n
      have e : l.auth' = l.tail := by
        unfold Layout.auth'; rw [Option.isNone_iff_eq_none.mp n]
      have R := P.auth
      rw [e] at R
      rcases List.mem_append.mp h with h | h
      · exact isByte_holds R.marker x h
      · refine eqWord_holds (iff_of_false (fun e => M.authLen ?_) Bool.false_ne_true) x h
        rw [word_eval, R.len] at e
        have small := M.authSmall
        rw [← size_eq (n := A.2.data.size) (by omega)]
        exact congrArg UInt64.toNat e
    · cases h
  · rw [List.mem_singleton.mp h]
    refine holds_eq.mpr ?_
    rw [byte_eval, P.auth.signer]
    show ((flagByte (decide (A.1 ∈ tx.signers))).toUInt64 == 0) = false
    rw [decide_eq_true M.signer]
    decide
  · refine sameKey_holds (fun i hi => ?_) x h
    have eq : ∀ i, i + 8 ≤ 32 → readU64LE S.2.data i = readU64LE D.2.data i →
        readU64LE b (96 + i) = readU64LE b (l.dst + 88 + i) := fun i hi e => by
      rw [w1 i (by omega), ← e]; exact w0 i (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact eq 0 (by omega) M.m0
    · exact eq 8 (by omega) M.m1
    · exact eq 16 (by omega) M.m2
    · exact eq 24 (by omega) M.m3
  · refine sameKey_holds (fun i hi => ?_) x h
    have eq : ∀ i, i + 8 ≤ 32 → readU64LE S.2.data (32 + i) = readU64LE A.1 i →
        readU64LE b (128 + i) = readU64LE b (l.auth' + 8 + i) := fun i hi e => by
      have a := P.auth.key i hi
      rw [a, show 128 + i = 8 + 88 + (32 + i) by omega, w0 (32 + i) (by omega)]; exact e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact eq 0 (by omega) M.o0
    · exact eq 8 (by omega) M.o1
    · exact eq 16 (by omega) M.o2
    · exact eq 24 (by omega) M.o3
  · split at h
    · rename_i c
      rw [hc] at c
      obtain ⟨Q, rfl⟩ := Option.isSome_iff_exists.mp c
      have t := T Q rfl
      have R := P.minted Q rfl
      have zQ : (toInput tx Q).data.size = 82 := t.len
      simp only [List.mem_append] at h
      rcases h with ((h | h) | h) | h
      · exact isByte_holds R.marker x h
      · refine sameKey_holds (fun i hi => ?_) x h
        have eq : ∀ i, i + 8 ≤ 32 → readU64LE Q.1 i = readU64LE S.2.data i →
            readU64LE b (96 + i) = readU64LE b (10520 + i) := fun i hi e => by
          have a := R.key i hi
          exact (w0 i (by omega)).trans (e.symm.trans a.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact eq 0 (by omega) t.k0
        · exact eq 8 (by omega) t.k1
        · exact eq 16 (by omega) t.k2
        · exact eq 24 (by omega) t.k3
      · rw [List.mem_singleton.mp h]
        refine holds_eq.mpr ?_
        rw [byte_eval, show b.get! 10645 = 1 from (R.data 45 (by omega)).trans t.init]
        rfl
      · refine eqWord_holds (iff_of_true ?_ rfl) x h
        rw [byte_eval, show b.get! 10644 = Q.2.data.get! 44 from R.data 44 (by omega), ← t.decimals]
        rfl
    · cases h
  · exact ownedBy_holds P.src hS x h
  · exact ownedBy_holds P.dst hD x h

theorem layoutOf_mem (hM : ∀ M, mint = some M → A.1 ≠ M.1) (plain : A.1 = S.1 ∨ A.1 = D.1 ∨ extra.isSome) :
    layoutOf S mint D A extra ∈ layouts := by
  have cons : ∀ (x : Pubkey) (xs : List Pubkey) (k : Pubkey),
      firstAt (x :: xs) k = if x = k then some 0 else (firstAt xs k).map (· + 1) := fun x xs k => by
    simp [firstAt, List.findIdx?_cons]
  cases mint with
  | none =>
    cases extra with
    | none =>
      simp only [layoutOf, headKeys, Option.toList_none, List.map_nil, List.nil_append, cons, firstAt_nil, Option.map_none,
        Option.isSome_none]
      by_cases h1 : S.1 = A.1
      · rw [ite_eq_left h1]; decide
      · rw [ite_eq_right h1]
        by_cases h2 : D.1 = A.1
        · rw [ite_eq_left h2]; decide
        · rcases plain with h | h | h
          · exact absurd h.symm h1
          · exact absurd h.symm h2
          · cases h
    | some X =>
      simp only [layoutOf, headKeys, Option.toList_none, List.map_nil, List.nil_append, List.cons_append, cons, firstAt_nil,
        Option.map_none, Option.isSome_none, Option.map_some]
      by_cases h1 : S.1 = A.1
      · rw [ite_eq_left h1, ← h1]
        by_cases x1 : S.1 = X.1
        · rw [ite_eq_left x1]; decide
        · rw [ite_eq_right x1, ite_eq_right x1]
          by_cases x2 : D.1 = X.1
          · rw [ite_eq_left x2]; decide
          · rw [ite_eq_right x2]; decide
      · rw [ite_eq_right h1]
        by_cases h2 : D.1 = A.1
        · rw [ite_eq_left h2, ← h2]
          by_cases x1 : S.1 = X.1
          · rw [ite_eq_left x1]; decide
          · rw [ite_eq_right x1]
            by_cases x2 : D.1 = X.1
            · rw [ite_eq_left x2]; decide
            · rw [ite_eq_right x2, ite_eq_right x2]; decide
        · rw [ite_eq_right h2]
          by_cases x1 : S.1 = X.1
          · rw [ite_eq_left x1]; decide
          · rw [ite_eq_right x1]
            by_cases x2 : D.1 = X.1
            · rw [ite_eq_left x2]; decide
            · rw [ite_eq_right x2]
              by_cases x3 : A.1 = X.1
              · rw [ite_eq_left x3]; decide
              · rw [ite_eq_right x3]; decide
  | some M =>
    have hm : ¬M.1 = A.1 := fun e => hM M rfl e.symm
    cases extra with
    | none =>
      simp only [layoutOf, headKeys, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, cons,
        firstAt_nil, Option.map_none, Option.isSome_some, ite_eq_right hm]
      by_cases h1 : S.1 = A.1
      · rw [ite_eq_left h1]; decide
      · rw [ite_eq_right h1]
        by_cases h2 : D.1 = A.1
        · rw [ite_eq_left h2]; decide
        · rcases plain with h | h | h
          · exact absurd h.symm h1
          · exact absurd h.symm h2
          · cases h
    | some X =>
      simp only [layoutOf, headKeys, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, cons,
        firstAt_nil, Option.map_none, Option.isSome_some, Option.map_some, ite_eq_right hm]
      by_cases h1 : S.1 = A.1
      · rw [ite_eq_left h1, ← h1]
        by_cases x1 : S.1 = X.1
        · rw [ite_eq_left x1]; decide
        · rw [ite_eq_right x1, ite_eq_right x1]
          by_cases x0 : M.1 = X.1
          · rw [ite_eq_left x0]; decide
          · rw [ite_eq_right x0]
            by_cases x2 : D.1 = X.1
            · rw [ite_eq_left x2]; decide
            · rw [ite_eq_right x2]; decide
      · rw [ite_eq_right h1]
        by_cases h2 : D.1 = A.1
        · rw [ite_eq_left h2, ← h2]
          by_cases x1 : S.1 = X.1
          · rw [ite_eq_left x1]; decide
          · rw [ite_eq_right x1]
            by_cases x0 : M.1 = X.1
            · rw [ite_eq_left x0]; decide
            · rw [ite_eq_right x0]
              by_cases x2 : D.1 = X.1
              · rw [ite_eq_left x2]; decide
              · rw [ite_eq_right x2, ite_eq_right x2]; decide
        · rw [ite_eq_right h2]
          by_cases x1 : S.1 = X.1
          · rw [ite_eq_left x1]; decide
          · rw [ite_eq_right x1]
            by_cases x0 : M.1 = X.1
            · rw [ite_eq_left x0]; decide
            · rw [ite_eq_right x0]
              by_cases x2 : D.1 = X.1
              · rw [ite_eq_left x2]; decide
              · rw [ite_eq_right x2]
                by_cases x3 : A.1 = X.1
                · rw [ite_eq_left x3]; decide
                · rw [ite_eq_right x3]; decide

/-- The records in front of the authority's entry. -/
theorem firsts_named (hs : S.2.data.size = 165) (hd : D.2.data.size = 165)
    (hM : ∀ M, mint = some M → M.2.data.size = 82 ∧ S.1 ≠ M.1 ∧ M.1 ≠ D.1) (ne : S.1 ≠ D.1) :
    FastLane.firsts (named S mint D A extra) [] 8 = (S.1, S.2, 8) :: ((mint.toList.map fun M => (M.1, M.2, 10512)) ++
      (D.1, D.2, (layoutOf S mint D A extra).dst) ::
        FastLane.firsts (A :: extra.toList) (headKeys S mint D).reverse (layoutOf S mint D A extra).tail) := by
  cases mint with
  | none =>
    unfold named
    simp only [Option.toList_none, List.nil_append, List.map_nil]
    rw [FastLane.firsts, ite_eq_right (by simp), FastLane.firsts, ite_eq_right (by simpa using Ne.symm ne), hs]
    simp only [rentOffset_def, hd]
    rfl
  | some M =>
    obtain ⟨m1, m2, m3⟩ := hM M rfl
    unfold named
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    rw [FastLane.firsts, ite_eq_right (by simp), FastLane.firsts, ite_eq_right (by simpa using Ne.symm m2),
      FastLane.firsts, ite_eq_right (by simpa using ⟨Ne.symm m3, Ne.symm ne⟩), hs]
    simp only [rentOffset_def, hd, m1]
    rfl

theorem apply_stores {b : ByteArray} {r2 : UInt64} (l : Layout) (S : Pubkey × AccountState) :
    apply (env b r2 (words extra ix)) (l.stores (kindOf S (readU64LE ix 1))) b =
      moved b 8 l.dst (S.2.data.get! 109 == 1) (readU64LE ix 1) := by
  unfold Layout.stores kindOf
  dsimp only
  by_cases z : readU64LE ix 1 = 0
  · rw [z, TokenFastPath.moved_zero]; rfl
  · rw [beq_eq_false_iff_ne.mpr z]
    cases S.2.data.get! 109 == 1
    · rfl
    · rfl

/-- **SPL Token Transfer and TransferChecked in every layout.** The authority may be the source or the
destination, and there may be one account more than the program needs, possibly one of the others. The
source and the destination are `debited` and `credited`, every other account is as it was, and the program
has spent `Layout.units`. An authority of its own and no account more is `TokenFastPath.transfer_instr`. -/
theorem transfer_instr {elf : ByteArray} {c : Certificate elf} (V : Covers c) {env : FastLane.Env} {P : FastLane.Program}
    (dep : Deployed c env P) (N : Named (named S mint D A extra)) (hS : S.2.owner = splTokenProgramId)
    (hD : D.2.owner = splTokenProgramId) (ne : S.1 ≠ D.1) (hM : ∀ M, mint = some M → S.1 ≠ M.1 ∧ M.1 ≠ D.1 ∧ A.1 ≠ M.1)
    (plain : A.1 = S.1 ∨ A.1 = D.1 ∨ extra.isSome) (Mv : Movable tx S D A (readU64LE ix 1)) (T : MintOk S mint ix)
    (tag : ix.get! 0 = if mint.isSome then 12 else 3) (len : (if mint.isSome then 10 else 9) ≤ ix.size)
    (len' : ix.size ≤ 10485760) {cu : Int64} {keys : List Pubkey}
    (fuel : (layoutOf S mint D A extra).units (kindOf S (readU64LE ix 1)) ≤ env.fuel)
    (budget : ((layoutOf S mint D A extra).units (kindOf S (readU64LE ix 1)) : Int) ≤ cu.toInt) :
    runInstr env tx cu ⟨splTokenProgramId, keys, ix⟩ (named S mint D A extra) =
      .ok ((S.1, debited S.2 (readU64LE ix 1)) :: (mint.toList ++
            (D.1, credited D.2 (S.2.data.get! 109 == 1) (readU64LE ix 1)) ::
              accounts (FastLane.firsts (A :: extra.toList) (headKeys S mint D).reverse (layoutOf S mint D A extra).tail)),
          cu - Int64.ofInt ((layoutOf S mint D A extra).units (kindOf S (readU64LE ix 1)))) := by
  have hM' : ∀ M, mint = some M → M.2.data.size = 82 ∧ S.1 ≠ M.1 ∧ M.1 ≠ D.1 :=
    fun M e => ⟨(T M e).len, (hM M e).1, (hM M e).2.1⟩
  have mA : A ∈ named S mint D A extra := by simp [named]
  have mX : ∀ X, extra = some X → X ∈ named S mint D A extra := fun X e => by subst e; simp [named]
  have mS : S ∈ named S mint D A extra := by simp [named]
  have mD : D ∈ named S mint D A extra := by simp [named]
  have small := Mv.authSmall
  have small' : ∀ X, extra = some X → X.2.data.size ≤ 10485760 := fun X e => N.sizes X (mX X e)
  obtain ⟨p, q, Q⟩ := placed (tx := tx) (ix := ix) N Mv.srcLen Mv.dstLen hM' ne
  obtain ⟨a1, a2⟩ := Q.after2 small small'
  have sz := Q.size
  have dt : (layoutOf S mint D A extra).tail = (layoutOf S mint D A extra).dst + 10504 := rfl
  have ds : (layoutOf S mint D A extra).dst = 10512 ∨ (layoutOf S mint D A extra).dst = 20936 := by
    unfold Layout.dst; split
    · exact .inr rfl
    · exact .inl rfl
  have lt : (layoutOf S mint D A extra).tail + 8 ≤ (layoutOf S mint D A extra).size := by unfold Layout.size; split <;> omega
  have ran := Layout.ran V (layouts_ok (layoutOf_mem (fun M e => (hM M e).2.2) plain)) (r2 := (ser tx (named S mint D A extra) ix).2)
    (by omega) (by omega) (Q.known Mv.srcLen Mv.dstLen (fun M e => (T M e).len) rfl) (Q.conds Mv T hS hD rfl _ len len')
    (Q.looks small small' _ len tag) (Q.kind Mv _) (by
      intro x hx
      unfold Layout.stores at hx
      split at hx
      · cases hx
      · rcases List.mem_append.mp hx with h | h
        · split at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · show _ + 72 + 8 ≤ _; omega
            · show 80 + 8 ≤ _; omega
          · cases h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · show _ + 152 + 8 ≤ _; omega
          · show 160 + 8 ≤ _; omega)
  rw [apply_stores] at ran
  obtain ⟨st, run, z, out, spent⟩ := ran P.sys env.fuel cu fuel budget
  have b0 := TokenFastPath.moved_src (a := readU64LE ix 1) Q.src Mv.srcLen (N.owners S mS) (d := (layoutOf S mint D A extra).dst)
    (by omega) (by omega)
  have b1 := TokenFastPath.moved_dst (s := 8) (a := readU64LE ix 1) (native := S.2.data.get! 109 == 1) Q.dst Mv.dstLen
    (N.owners D mD) (by omega)
  have bt := collect_same (tx := tx) (pid := splTokenProgramId)
    (out := moved (ser tx (named S mint D A extra) ix).1 8 (layoutOf S mint D A extra).dst (S.2.data.get! 109 == 1) (readU64LE ix 1))
    (FastLane.firsts (A :: extra.toList) (headKeys S mint D).reverse (layoutOf S mint D A extra).tail) fun x hx => by
      obtain ⟨R, h1, h2⟩ := Q.rest x hx
      exact TokenFastPath.moved_other (X := (x.1, x.2.1)) R (Nat.lt_of_le_of_lt (N.sizes _ h2) (by decide)) (N.owners _ h2)
        (by omega) (by omega) (by omega) (by omega)
  have cS := TokenFastPath.checkAccount_owned (pre := S.2) (post := debited S.2 (readU64LE ix 1)) hS
  have cD := TokenFastPath.checkAccount_owned (pre := D.2) (post := credited D.2 (S.2.data.get! 109 == 1) (readU64LE ix 1)) hD
  have bal := Mv.balanced
  unfold runInstr
  dsimp only
  rw [dep.known]
  dsimp only
  rw [dep.image, dep.prog]
  change (match runFuel c.prog P.sys env.fuel (scenarioVm c.image c.prog (ser tx (named S mint D A extra) ix).1 cu
    (ser tx (named S mint D A extra) ix).2) with | .cont _ => _ | .halt code st => _) = _
  rw [run]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_left z, out, firsts_named Mv.srcLen Mv.dstLen hM' ne, spent]
  have tailD := collect_cons (k := D.1) b1 (by rw [Mv.dstWritable]; exact cD) bt
  cases hm : mint with
  | none =>
    subst hm
    have all := collect_cons (k := S.1) b0 (by rw [Mv.srcWritable]; exact cS) tailD
    simp only [Option.toList_none, List.map_nil, List.nil_append] at all ⊢
    rw [all]
    dsimp only
    rw [ite_eq_left]
    simp only [List.map_cons, lamportSum_cons, accounts, List.map_map, Function.comp_def]
    omega
  | some M =>
    subst hm
    have mM : M ∈ named S (some M) D A extra := by simp [named]
    have zM := (T M rfl).len
    have dc : (layoutOf S (some M) D A extra).dst = 20936 := rfl
    have bm := TokenFastPath.moved_other (s := 8) (d := (layoutOf S (some M) D A extra).dst) (a := readU64LE ix 1)
      (native := S.2.data.get! 109 == 1) (Q.minted M rfl) (by omega) (N.owners M mM) (by omega) (by omega) (by omega) (by omega)
    have all := collect_cons (k := S.1) b0 (by rw [Mv.srcWritable]; exact cS)
      (collect_cons (k := M.1) bm TokenFastPath.checkAccount_same tailD)
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at all ⊢
    rw [all]
    dsimp only
    rw [ite_eq_left]
    simp only [List.map_cons, lamportSum_cons, accounts, List.map_map, Function.comp_def]
    omega

#trjitt_verify_axioms transfer_instr

end Transfer

/-! ## Transfers in the bank -/

theorem firsts_spec : ∀ (l : List (Pubkey × AccountState)) (seen : List Pubkey) (o : Nat),
    ∀ x ∈ FastLane.firsts l seen o, (x.1, x.2.1) ∈ l ∧ x.1 ∉ seen := by
  intro l
  induction l with
  | nil => intro _ _ x hx; cases hx
  | cons ka l ih =>
    intro seen o x hx
    unfold FastLane.firsts at hx
    split at hx
    · obtain ⟨h1, h2⟩ := ih _ _ x hx
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rename_i hn
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨List.mem_cons_self .., hn⟩
      · obtain ⟨h1, h2⟩ := ih _ _ x hx
        exact ⟨List.mem_cons_of_mem _ h1, fun h => h2 (List.mem_cons_of_mem _ h)⟩

/-- Accounts that are as the bank has them change nothing. -/
theorem writeBack_same (tx : Tx) (B : BankState) : ∀ (l : List (Pubkey × AccountState)), (∀ x ∈ l, x.2 = B x.1) →
    writeBack tx B l = B := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    obtain ⟨k, a⟩ := x
    have e : a = B k := h _ (List.mem_cons_self ..)
    subst e
    rw [TokenFastPath.writeBack_same]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- As `transfer_instr`, on the accounts of a bank: two of them change. The keys `a` and `x` may be any,
but for the mint. -/
theorem transfer_exec {elf : ByteArray} {c : Certificate elf} (V : Covers c) {env : FastLane.Env} {P : FastLane.Program}
    (dep : Deployed c env P) (bank : BankState) {s d a : Pubkey} {m x : Option Pubkey} {ix : ByteArray} {tx : Tx}
    (keys : ∀ k ∈ s :: (m.toList ++ d :: a :: x.toList), k.size = 32)
    (owners : ∀ k ∈ s :: (m.toList ++ d :: a :: x.toList), (bank k).owner.size = 32)
    (sizes : ∀ k ∈ s :: (m.toList ++ d :: a :: x.toList), (bank k).data.size ≤ 10485760)
    (hS : (bank s).owner = splTokenProgramId) (hD : (bank d).owner = splTokenProgramId) (ne : s ≠ d)
    (hM : ∀ k, m = some k → s ≠ k ∧ k ≠ d ∧ a ≠ k) (plain : a = s ∨ a = d ∨ x.isSome)
    (Mv : Movable tx (s, bank s) (d, bank d) (a, bank a) (readU64LE ix 1))
    (T : ∀ k, m = some k → Minted (s, bank s) (k, bank k) ix)
    (tag : ix.get! 0 = if m.isSome then 12 else 3) (len : (if m.isSome then 10 else 9) ≤ ix.size)
    (len' : ix.size ≤ 10485760) {cu : Int64} {n : Nat}
    (hn : n = (layoutOf (s, bank s) (m.map fun k => (k, bank k)) (d, bank d) (a, bank a) (x.map fun k => (k, bank k))).units
      (kindOf (s, bank s) (readU64LE ix 1))) (fuel : n ≤ env.fuel) (budget : (n : Int) ≤ cu.toInt) :
    execInstr env tx bank cu ⟨splTokenProgramId, s :: (m.toList ++ d :: a :: x.toList), ix⟩ =
      .ok ((bank.put s (debited (bank s) (readU64LE ix 1))).put d
            (credited (bank d) ((bank s).data.get! 109 == 1) (readU64LE ix 1)), cu - Int64.ofInt n) := by
  have e : (s :: (m.toList ++ d :: a :: x.toList)).map (fun k => (k, bank k)) =
      named (s, bank s) (m.map fun k => (k, bank k)) (d, bank d) (a, bank a) (x.map fun k => (k, bank k)) := by
    cases m <;> cases x <;> rfl
  have N : Named (named (s, bank s) (m.map fun k => (k, bank k)) (d, bank d) (a, bank a) (x.map fun k => (k, bank k))) := by
    rw [← e]
    refine ⟨fun x hx y hy h => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      have h : i = j := h
      rw [h]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact keys i hi
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact owners i hi
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact sizes i hi
    · cases m <;> cases x <;> simp
  subst hn
  have run := transfer_instr (keys := s :: (m.toList ++ d :: a :: x.toList)) V dep N hS hD ne
    (fun M h => by obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h; exact hM k hk) (by simpa using plain) Mv
    (fun M h => by obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h; exact T k hk) (by simpa using tag) (by simpa using len)
    len' fuel budget
  unfold execInstr
  dsimp only
  rw [e, run]
  dsimp only
  congr 2
  have wS : tx.isWritable s = true := Mv.srcWritable
  have wD : tx.isWritable d = true := Mv.dstWritable
  have mid : ∀ (B : BankState), (∀ k, m = some k → B k = bank k) → ∀ rest,
      writeBack tx B ((m.map fun k => (k, bank k)).toList ++ rest) = writeBack tx B rest := by
    intro B hB rest
    cases m with
    | none => rfl
    | some k =>
      show writeBack tx B ((k, bank k) :: rest) = _
      rw [← hB k rfl, TokenFastPath.writeBack_same]
  rw [writeBack, ite_eq_left wS, mid _ (fun k h => BankState.put_other _ _ (Ne.symm (hM k h).1)), writeBack, ite_eq_left wD]
  refine writeBack_same tx _ _ fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  obtain ⟨h1, h2⟩ := firsts_spec _ _ _ z hz
  rw [List.mem_reverse] at h2
  have n1 : z.1 ≠ s := fun e => h2 (by rw [e]; exact List.mem_cons_self ..)
  have n2 : z.1 ≠ d := fun e => h2 (by
    rw [e]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  show z.2.1 = _
  rw [BankState.put_other _ _ n2, BankState.put_other _ _ n1]
  rcases List.mem_cons.mp h1 with h | h
  · rw [show z.2.1 = bank a from congrArg Prod.snd h, show z.1 = a from congrArg Prod.fst h]
  · cases x with
    | none => cases h
    | some k =>
      have h := List.mem_singleton.mp h
      rw [show z.2.1 = bank k from congrArg Prod.snd h, show z.1 = k from congrArg Prod.fst h]

#trjitt_verify_axioms transfer_exec

/-! ## CloseAccount -/

section Close
variable {tx : Tx} {S D O : Pubkey × AccountState} {ix : ByteArray}

/-- The system program's id, which a closed account goes to. -/
def systemId : Pubkey := zeroBytes 32

/-- An account the token program closed. -/
def closed (x : AccountState) : AccountState := { x with lamports := 0, data := ByteArray.empty, owner := systemId }

/-- What a close asks for: `O` signs and is the owner, or the close authority if the account has one, and
an account of tokens is empty. An account whose owner starts like the id of the system program or of the
incinerator closes along another path. -/
structure Closable (tx : Tx) (S D O : Pubkey × AccountState) (ix : ByteArray) : Prop where
  signer : O.1 ∈ tx.signers
  srcWritable : tx.isWritable S.1 = true
  dstWritable : tx.isWritable D.1 = true
  srcLen : S.2.data.size = 165
  dstLen : D.2.data.size ≠ 165
  ownerLen : O.2.data.size ≠ 355
  state : S.2.data.get! 108 = 1 ∨ S.2.data.get! 108 = 2
  empty : S.2.data.get! 109 ≠ 1 → readU64LE S.2.data 64 = 0
  authority : ∀ i ∈ [0, 1, 2, 3], readU64LE S.2.data ((if S.2.data.get! 129 = 1 then 133 else 32) + 8 * i) = readU64LE O.1 (8 * i)
  notSystem : readU64LE S.2.data 32 ≠ 0
  notIncinerator : readU64LE S.2.data 32 ≠ 6922371884362248960
  lamports : D.2.lamports.toNat + S.2.lamports.toNat < 2 ^ 64
  tag : ix.get! 0 = 9
  ixLen : 1 ≤ ix.size ∧ ix.size ≤ 10485760

/-- The kind of a close. -/
def closingOf (S : Pubkey × AccountState) : Closing := ⟨S.2.data.get! 109 == 1, S.2.data.get! 129 == 1⟩

/-- The program on the input of a close, and what the runtime reads back. -/
theorem close_ran {elf : ByteArray} {c : Certificate elf} (V : Covers c) {sv : SysvarTable} {sys : SyscallHandler}
    (hsys : Handles sv sys) (N : Named [S, D, O]) (hS : S.2.owner = splTokenProgramId) (n1 : S.1 ≠ D.1) (n2 : S.1 ≠ O.1)
    (C : Closable tx S D O ix) {fuel : Nat} {cu : Int64} (hfuel : Closing.units (D.1 = O.1) (closingOf S) ≤ fuel)
    (budget : (Closing.units (D.1 = O.1) (closingOf S) : Int) ≤ cu.toInt) :
    ∃ st, runFuel c.prog sys fuel (scenarioVm c.image c.prog (ser tx [S, D, O] ix).1 cu (ser tx [S, D, O] ix).2) = .halt .ok st ∧
      st.getReg 0 = 0 ∧ st.cu = cu - Int64.ofInt (Closing.units (D.1 = O.1) (closingOf S)) ∧
      collect tx splTokenProgramId st.mem.input.data (FastLane.firsts [S, D, O] [] 8) = .ok
        ((S.1, closed S.2) :: (D.1, { D.2 with lamports := D.2.lamports + S.2.lamports }) ::
          (if D.1 = O.1 then [] else [O])) ∧
      (FastLane.firsts [S, D, O] [] 8).map (·.2.1) = S.2 :: D.2 :: (if D.1 = O.1 then [] else [O.2]) := by
  have l0 : 0 < [S, D, O].length := by simp
  have l1 : 1 < [S, D, O].length := by simp
  have l2 : 2 < [S, D, O].length := by simp
  have d0 : dupIdx (inputs tx [S, D, O]) 0 = none := N.dup l0
  have d1 : dupIdx (inputs tx [S, D, O]) 1 = none := (N.dup l1).trans (firstAt_none (by simpa using Ne.symm n1))
  have o1 : acctOff 10240 (inputs tx [S, D, O]) 1 = 10512 := by
    rw [next_new l0 d0]; show 8 + 10336 + aligned S.2.data.size = _; rw [C.srcLen]; rfl
  have o2 : acctOff 10240 (inputs tx [S, D, O]) 2 = 20848 + aligned D.2.data.size := by
    rw [next_new l1 d1, o1]; show 10512 + 10336 + aligned D.2.data.size = _; omega
  have R0 : Rec (ser tx [S, D, O] ix).1 8 (toInput tx S) := recordAt l0 d0
  have R1 := recordAt (ix := ix) l1 d1
  rw [o1] at R1
  have R1 : Rec (ser tx [S, D, O] ix).1 10512 (toInput tx D) := R1
  have E := entry (tx := tx) (ix := ix) N l2
  have at2 : ([S, D, O].take 2).map (·.1) = [S.1, D.1] := rfl
  have E : Entry (ser tx [S, D, O] ix).1 tx [S, D, O] (firstAt [S.1, D.1] O.1) (acctOff 10240 (inputs tx [S, D, O]) 2)
    (acctOff 10240 (inputs tx [S, D, O]) 3) O := E
  have sz : (ser tx [S, D, O] ix).1.size = acctOff 10240 (inputs tx [S, D, O]) 3 + 8 + ix.size + 32 := ser_size
  have il : readU64LE (ser tx [S, D, O] ix).1 (acctOff 10240 (inputs tx [S, D, O]) 3) = ix.size.toUInt64 := ser_ixLen
  have ia : (ser tx [S, D, O] ix).1.get! (acctOff 10240 (inputs tx [S, D, O]) 3 + 8 + 0) = ix.get! 0 :=
    ser_ix (by have := C.ixLen; omega)
  have cnt : readU64LE (ser tx [S, D, O] ix).1 0 = 3 := ser_count
  rw [o2] at E
  generalize acctOff 10240 (inputs tx [S, D, O]) 3 = q at E sz il ia
  have sD := N.sizes D (by simp)
  have sO := N.sizes O (by simp)
  have mD := aligned_mod D.2.data.size
  have mO := aligned_mod O.2.data.size
  have fa : firstAt [S.1, D.1] O.1 = if D.1 = O.1 then some 1 else none := by
    have : (S.1 = O.1) = False := eq_false n2
    by_cases h : D.1 = O.1 <;> simp [firstAt, List.findIdx?_cons, this, h]
  rw [fa] at E
  obtain ⟨b, hb⟩ : ∃ b, (ser tx [S, D, O] ix).1 = b := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r, (ser tx [S, D, O] ix).2 = r := ⟨_, rfl⟩
  rw [hb] at R0 R1 E sz il ia cnt
  obtain ⟨xl, xh⟩ := C.ixLen
  have q1 : 20856 + aligned D.2.data.size ≤ q ∧ q ≤ 21010000 := by
    by_cases h : D.1 = O.1
    · rw [ite_eq_left h] at E; have := (E.again 1 rfl).2.1; omega
    · rw [ite_eq_right h] at E; have := (E.fresh rfl).2; omega
  -- The conditions of the path.
  let same : Bool := decide (D.1 = O.1)
  let vars : List UInt64 := [readU64LE O.1 0, readU64LE O.1 8, readU64LE O.1 16, readU64LE O.1 24, O.2.data.size.toUInt64,
    ix.size.toUInt64]
  have zS : (toInput tx S).data.size = 165 := C.srcLen
  have w0 : ∀ i, i + 8 ≤ 165 → readU64LE b (8 + 88 + i) = readU64LE S.2.data i := fun i h => R0.word i (by omega)
  have b0 : ∀ i, i < 165 → b.get! (8 + 88 + i) = S.2.data.get! i := fun i h => R0.data i (by omega)
  have p1 : Closing.ptr1.eval (env b r2 vars) = 0x400000000 + UInt64.ofNat (20848 + aligned D.2.data.size) :=
    behind_eval (h := 10512) rfl R1.len rfl (by decide) (by omega)
  have p2 : (Closing.ptr2 same).eval (env b r2 vars) = 0x400000000 + UInt64.ofNat q := by
    unfold Closing.ptr2
    by_cases h : D.1 = O.1
    · rw [ite_eq_left h] at E
      rw [ite_eq_left (decide_eq_true h), (E.again 1 rfl).2.1]
      exact plus_eval p1
    · rw [ite_eq_right h] at E
      rw [ite_eq_right (by simpa [same] using h), (E.fresh rfl).2]
      exact behind_eval p1 rfl (by omega) (by omega) (by omega)
  have known : ∀ x ∈ Closing.known, b.get! x.1 = x.2 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact u64Known_holds cnt x h
    · exact u64Known_holds (R0.len.trans (by show S.2.data.size.toUInt64 = _; rw [C.srcLen]; rfl)) x h
  have looks : ∀ x ∈ Closing.looks same, x.holds Closing.size (env b r2 vars) := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · split at h
      · rename_i hs
        have hs : D.1 = O.1 := of_decide_eq_true hs
        rw [ite_eq_left hs] at E
        rw [List.mem_singleton.mp h]
        exact look_at 0 p1 rfl (by show 10600 ≤ _; omega) (by show _ + 0 + 1 ≤ _; omega)
          (by show (b.get! _).toUInt64 = 1; rw [Nat.add_zero, (E.again 1 rfl).1]; rfl)
      · rename_i hs
        have hs : ¬D.1 = O.1 := by simpa [same] using hs
        rw [ite_eq_right hs] at E
        obtain ⟨R, hq⟩ := E.fresh rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact look_at 0 p1 rfl (by show 10600 ≤ _; omega) (by show _ + 0 + 1 ≤ _; omega)
            (by show (b.get! _).toUInt64 = 255; rw [Nat.add_zero, R.marker]; rfl)
        · refine look_at 1 p1 (by decide) (by show 10600 ≤ _; omega) (by show _ + 1 + 1 ≤ _; omega) ?_
          show (b.get! _).toUInt64 = 1
          rw [R.signer]
          show (flagByte (decide (O.1 ∈ tx.signers))).toUInt64 = 1
          rw [decide_eq_true C.signer]; rfl
        · exact look_at 8 p1 (by decide) (by show 10600 ≤ _; omega) (by show _ + 8 + 8 ≤ _; omega) (R.key 0 (by omega))
        · exact look_at 16 p1 (by decide) (by show 10600 ≤ _; omega) (by show _ + 16 + 8 ≤ _; omega) (R.key 8 (by omega))
        · exact look_at 24 p1 (by decide) (by show 10600 ≤ _; omega) (by show _ + 24 + 8 ≤ _; omega) (R.key 16 (by omega))
        · exact look_at 32 p1 (by decide) (by show 10600 ≤ _; omega) (by show _ + 32 + 8 ≤ _; omega) (R.key 24 (by omega))
        · exact look_at 80 p1 (by decide) (by show 10600 ≤ _; omega) (by show _ + 80 + 8 ≤ _; omega) R.len
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact look_at 0 p2 rfl (by show 10600 ≤ _; omega) (by show _ + 0 + 8 ≤ _; omega) il
      · exact look_at 8 p2 (by decide) (by show 10600 ≤ _; omega) (by show _ + 8 + 1 ≤ _; omega)
          (by show (b.get! (q + 8)).toUInt64 = 9; rw [show q + 8 = q + 8 + 0 from rfl, ia, C.tag]; rfl)
  have k32 : ∀ i, i + 8 ≤ 32 → D.1 = O.1 → readU64LE b (10512 + 8 + i) = readU64LE O.1 i := fun i hi h => by
    rw [← h]; exact R1.key i hi
  have word32 : readU64LE b 128 = readU64LE S.2.data 32 := w0 32 (by omega)
  have ne355 : ∀ n : Nat, n < 2 ^ 64 → n ≠ 355 → n.toUInt64 ≠ 355 := fun n hn h e => h (by rw [← size_eq hn, e]; rfl)
  have conds : ∀ x ∈ Closing.conds same, x.holds (env b r2 vars) := by
    intro x hx
    simp only [Closing.conds, List.mem_append] at hx
    rcases hx with ((h | h) | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · refine holds_eq.mpr (beq_eq_false_iff_ne.mpr fun e => ?_)
        have := congrArg UInt64.toNat e
        change ix.size.toUInt64.toNat = 0 at this
        rw [size_eq (by omega)] at this
        omega
      · refine holds_gt.mpr ?_
        rw [byte_eval, show b.get! 204 = S.2.data.get! 108 from b0 108 (by omega)]
        rcases C.state with e | e <;> rw [e] <;> rfl
      · refine holds_eq.mpr ?_
        rw [byte_eval, show b.get! 204 = S.2.data.get! 108 from b0 108 (by omega)]
        rcases C.state with e | e <;> rw [e] <;> rfl
      · exact holds_eq.mpr (beq_eq_false_iff_ne.mpr (by rw [word_eval, word32]; exact C.notIncinerator))
      · exact holds_ne.mpr (bne_iff_ne.mpr (by rw [word_eval, word32]; exact C.notSystem))
      · refine holds_ne.mpr (bne_iff_ne.mpr ?_)
        split
        · rename_i hs
          have hs : D.1 = O.1 := of_decide_eq_true hs
          have : D = O := N.one D (by simp) O (by simp) hs
          rw [word_eval, R1.len, this]
          exact ne355 O.2.data.size (by omega) C.ownerLen
        · exact ne355 O.2.data.size (by omega) C.ownerLen
    · exact isByte_holds R1.marker x h
    · rw [List.mem_singleton.mp h]
      refine holds_ne.mpr (bne_iff_ne.mpr ?_)
      rw [word_eval, R1.len]
      exact fun e => C.dstLen (by rw [← size_eq (n := D.2.data.size) (by omega)]; exact congrArg UInt64.toNat e)
    · split at h
      · rename_i hs
        have hs : D.1 = O.1 := of_decide_eq_true hs
        rw [List.mem_singleton.mp h]
        refine holds_eq.mpr ?_
        rw [byte_eval, show b.get! 10513 = _ from R1.signer]
        show ((flagByte (decide (D.1 ∈ tx.signers))).toUInt64 == 0) = false
        rw [hs, decide_eq_true C.signer]; rfl
      · cases h
  have kind : ∀ x ∈ Closing.kind same (closingOf S), x.holds (env b r2 vars) := by
    have beq : ∀ (x : UInt8) (n : UInt8), (x.toUInt64 == n.toUInt64) = (x == n) := fun x n => by
      have := byte_is (x := x) (n := n) rfl
      rw [bne, Bool.not_eq_eq_eq_not, Bool.not_not] at this
      exact this
    intro x hx
    simp only [Closing.kind, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl) | h) | h
    · refine holds_eq.mpr ?_
      rw [byte_eval, show b.get! 205 = S.2.data.get! 109 from b0 109 (by omega)]
      exact beq _ 1
    · refine holds_eq.mpr ?_
      rw [byte_eval, show b.get! 225 = S.2.data.get! 129 from b0 129 (by omega)]
      exact beq _ 1
    · split at h
      · cases h
      · rename_i nn
        rw [List.mem_singleton.mp h]
        refine holds_ne.mpr ?_
        rw [word_eval, show readU64LE b 160 = readU64LE S.2.data 64 from w0 64 (by omega),
          C.empty fun e => nn (by show (S.2.data.get! 109 == 1) = true; rw [e]; rfl)]
        rfl
    · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
      have hi4 : i < 4 := List.mem_range.mp hi
      refine eqWord_holds (iff_of_true ?_ rfl) x h
      have au := C.authority i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      have lhs : (Sym.E.rd .b8 ((if (closingOf S).other then 229 else 128) + 8 * i)).eval (env b r2 vars) = readU64LE O.1 (8 * i) := by
        rw [word_eval, ← au]
        by_cases o : S.2.data.get! 129 = 1
        · have ho : (closingOf S).other = true := by show (S.2.data.get! 129 == 1) = true; rw [o]; rfl
          rw [ite_eq_left ho, ite_eq_left o,
            show 229 + 8 * i = 8 + 88 + (133 + 8 * i) by omega]
          exact w0 _ (by omega)
        · have ho : ¬(closingOf S).other = true := by show ¬(S.2.data.get! 129 == 1) = true; simpa using o
          rw [ite_eq_right ho, ite_eq_right o,
            show 128 + 8 * i = 8 + 88 + (32 + 8 * i) by omega]
          exact w0 _ (by omega)
      rw [lhs]
      unfold Closing.key
      split
      · rename_i hs
        have hs : D.1 = O.1 := of_decide_eq_true hs
        exact (k32 (8 * i) (by omega) hs).symm
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨st, run, z, spent, osz, bytes⟩ := Closing.ran V (closing_ok same) (b := b) (r2 := r2) (vars := vars) (by omega)
    (by show 10600 ≤ _; omega) known conds looks kind hsys hfuel budget
  -- Reading the accounts back.
  have lS : readU64LE b 80 = S.2.lamports := R0.lamports
  have lD : readU64LE b 10584 = D.2.lamports := R1.lamports
  rw [lS, lD] at bytes
  have zero : ∀ j, 48 ≤ j → j < 96 → st.mem.input.data.get! j = 0 := fun j h1 h2 => by rw [bytes, ite_eq_left ⟨h1, h2⟩]
  have keep : ∀ j, 96 ≤ j → ¬(10584 ≤ j ∧ j < 10592) → st.mem.input.data.get! j = b.get! j := fun j h1 h2 => by
    rw [bytes, ite_eq_right (by omega), write64_get!, ite_eq_right (by omega)]
  have zw : ∀ i, 48 ≤ i → i + 8 ≤ 96 → readU64LE st.mem.input.data i = 0 := fun i h1 h2 =>
    readU64LE_of_leBytes _ _ _ fun k hk => by
      have z8 : ∀ k < 8, leByte 0 k = 0 := by decide
      rw [zero _ (by omega) (by omega), z8 k hk]
  have rS : readAccount st.mem.input.data 8 S.2 = some (closed S.2) := by
    have e1 : readU64LE st.mem.input.data (8 + 80) = 0 := zw 88 (by omega) (by omega)
    have e2 : readU64LE st.mem.input.data (8 + 72) = 0 := zw 80 (by omega) (by omega)
    unfold readAccount
    rw [e1, e2, ite_eq_left (by show 0 ≤ _; omega)]
    have o32 : st.mem.input.data.extract (8 + 40) (8 + 72) = systemId := by
      have xs : (st.mem.input.data.extract (8 + 40) (8 + 72)).size = 32 := by rw [ByteArray.size_extract]; omega
      refine svBytes_ext (by rw [xs]; exact (zeroBytes_size 32).symm) fun j hj => ?_
      rw [xs] at hj
      have := svExtract_get! (b := st.mem.input.data) (a := 48) (n := 32) (i := j) (by omega) hj
      rw [show 48 + 32 = 8 + 72 from rfl] at this
      rw [show 8 + 40 = 48 from rfl, this, zero _ (by omega) (by omega)]
      exact (zeroBytes_get! 32 j).symm
    have d0 : st.mem.input.data.extract (8 + 88) (8 + 88 + (0 : UInt64).toNat) = ByteArray.empty := by
      have zs : (st.mem.input.data.extract 96 96).size = 0 := by rw [ByteArray.size_extract]; omega
      refine svBytes_ext zs fun j hj => ?_
      change j < (st.mem.input.data.extract 96 96).size at hj
      rw [zs] at hj
      exact absurd hj (Nat.not_lt_zero j)
    rw [o32, d0]
    rfl
  have rD : readAccount st.mem.input.data 10512 D.2 = some { D.2 with lamports := D.2.lamports + S.2.lamports } := by
    have fits : 10512 + 88 + D.2.data.size + 10240 ≤ b.size := R1.fits
    refine readAccount_eq (by omega) (N.owners D (by simp)) rfl (by rw [osz]; omega) ?_ ?_ ?_ ?_
    · refine readU64LE_of_leBytes _ _ _ fun k hk => ?_
      have e : 10512 + 72 + k = 10584 + k := by omega
      rw [e, bytes, ite_eq_right (by omega), write64_get!, ite_eq_left ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [← show _ = D.2.data.size.toUInt64 from R1.len]
      exact read64_congr fun k hk => keep _ (by omega) (by omega)
    · intro k hk; rw [keep _ (by omega) (by omega)]; exact R1.owner k hk
    · intro k hk; rw [keep _ (by omega) (by omega)]; exact R1.data k hk
  have cS := TokenFastPath.checkAccount_owned (pre := S.2) (post := closed S.2) hS
  have lam : (D.2.lamports + S.2.lamports).toNat = D.2.lamports.toNat + S.2.lamports.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt C.lamports]
  have cD : checkAccount splTokenProgramId (tx.isWritable D.1) D.2 { D.2 with lamports := D.2.lamports + S.2.lamports } = none := by
    unfold checkAccount
    rw [C.dstWritable, ite_eq_right (by simp), ite_eq_right]
    rintro ⟨_, h | h | h⟩
    · exact h rfl
    · exact h rfl
    · have := UInt64.lt_iff_toNat_lt.mp h
      change (D.2.lamports + S.2.lamports).toNat < _ at this
      omega
  have fs : FastLane.firsts [S, D, O] [] 8 = (S.1, S.2, 8) :: (D.1, D.2, 10512) ::
      (if D.1 = O.1 then [] else [(O.1, O.2, 20848 + aligned D.2.data.size)]) := by
    have e1 : rentOffset 8 S.2.data.size 10240 + 8 = 10512 := by rw [rentOffset_def, C.srcLen]
    have e2 : rentOffset 10512 D.2.data.size 10240 + 8 = 20848 + aligned D.2.data.size := by
      rw [rentOffset_def, aligned_pad]; omega
    rw [FastLane.firsts, ite_eq_right (by simp), e1, FastLane.firsts, ite_eq_right (by simpa using Ne.symm n1), e2, FastLane.firsts]
    by_cases h : D.1 = O.1
    · rw [ite_eq_left (by simp [h]), ite_eq_left h]; rfl
    · rw [ite_eq_right (by simp [Ne.symm h, Ne.symm n2]), ite_eq_right h]; rfl
  have rest : collect tx splTokenProgramId st.mem.input.data (if D.1 = O.1 then [] else [(O.1, O.2, 20848 + aligned D.2.data.size)]) =
      .ok (if D.1 = O.1 then [] else [O]) := by
    by_cases h : D.1 = O.1
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rw [ite_eq_right h] at E
      refine collect_same _ fun x hx => ?_
      rw [List.mem_singleton.mp hx]
      exact (E.fresh rfl).1.unchanged (by omega) (N.owners O (by simp)) osz fun k h1 h2 => keep _ (by omega) (by omega)
  have all := collect_cons (k := S.1) rS (by rw [C.srcWritable]; exact cS) (collect_cons (k := D.1) rD cD rest)
  refine ⟨st, by rw [hb, hr2]; exact run, z, spent, by rw [fs]; exact all, ?_⟩
  rw [fs]
  split <;> rfl

/-- **SPL Token CloseAccount.** The account is `closed`, the destination has its lamports, and the program has
spent `Closing.units`. The owner may be the destination. -/
theorem close_instr {elf : ByteArray} {c : Certificate elf} (V : Covers c) {env : FastLane.Env} {P : FastLane.Program}
    (dep : Deployed c env P) {sv : SysvarTable} (hsys : Handles sv P.sys) (N : Named [S, D, O])
    (hS : S.2.owner = splTokenProgramId) (n1 : S.1 ≠ D.1) (n2 : S.1 ≠ O.1) (C : Closable tx S D O ix) {cu : Int64}
    {keys : List Pubkey} (fuel : Closing.units (D.1 = O.1) (closingOf S) ≤ env.fuel)
    (budget : (Closing.units (D.1 = O.1) (closingOf S) : Int) ≤ cu.toInt) :
    runInstr env tx cu ⟨splTokenProgramId, keys, ix⟩ [S, D, O] =
      .ok ((S.1, closed S.2) :: (D.1, { D.2 with lamports := D.2.lamports + S.2.lamports }) ::
            (if D.1 = O.1 then [] else [O]), cu - Int64.ofInt (Closing.units (D.1 = O.1) (closingOf S))) := by
  obtain ⟨st, run, z, spent, all, pre⟩ := close_ran V hsys N hS n1 n2 C fuel budget
  unfold runInstr
  dsimp only
  rw [dep.known]
  dsimp only
  rw [dep.image, dep.prog]
  change (match runFuel c.prog P.sys env.fuel (scenarioVm c.image c.prog (ser tx [S, D, O] ix).1 cu (ser tx [S, D, O] ix).2) with
    | .cont _ => _ | .halt code st => _) = _
  rw [run]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_left z, all, spent, pre]
  dsimp only
  rw [ite_eq_left]
  have lam : (D.2.lamports + S.2.lamports).toNat = D.2.lamports.toNat + S.2.lamports.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt C.lamports]
  have : ((if D.1 = O.1 then [] else [O] : List (Pubkey × AccountState)).map (·.2)) = if D.1 = O.1 then [] else [O.2] := by
    split <;> rfl
  simp only [List.map_cons, lamportSum_cons, lam, this]
  show 0 + _ = _
  omega

#trjitt_verify_axioms close_instr

end Close

/-! ## SyncNative and InitializeAccount3 -/

section Rent
variable {tx : Tx} {S M : Pubkey × AccountState} {ix : ByteArray}

/-- `out` is `b` but for the bytes of `d`, which stand at `o`. -/
structure Over (b out : ByteArray) (o : Nat) (d : ByteArray) : Prop where
  size : out.size = b.size
  fits : o + d.size ≤ b.size
  bytes : ∀ k, k < d.size → out.get! (o + k) = d.get! k
  rest : ∀ j, ¬(o ≤ j ∧ j < o + d.size) → out.get! j = b.get! j

theorem Over.put {b out d : ByteArray} {o : Nat} (V : Over b out o d) (i : Nat) (w : MemWidth) (v : UInt64)
    (h : i + w.bytes.toNat ≤ d.size) : Over b (writeBytesLE out (o + i) w v) o (writeBytesLE d i w v) := by
  have f := V.fits
  have s := V.size
  refine ⟨by rw [writeBytesLE_size]; exact s, by rw [writeBytesLE_size]; exact f, fun k hk => ?_, fun j hj => ?_⟩
  · rw [writeBytesLE_size] at hk
    rw [writeBytesLE_get! _ _ _ _ _ (by omega), writeBytesLE_get! _ _ _ _ _ h, V.bytes k hk]
    by_cases c : i ≤ k ∧ k < i + w.bytes.toNat
    · rw [ite_eq_left c, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  · rw [writeBytesLE_size] at hj
    rw [writeBytesLE_get! _ _ _ _ _ (by omega), ite_eq_right (by omega)]
    exact V.rest j hj

theorem Over.start {b : ByteArray} {h : Nat} {X : Pubkey × AccountState} (R : Rec b h (toInput tx X)) :
    Over b b (h + 88) X.2.data :=
  ⟨rfl, by have : h + 88 + X.2.data.size + 10240 ≤ b.size := R.fits; omega, R.data, fun _ _ => rfl⟩

/-- An account whose data the program wrote. -/
theorem Over.read {b out d : ByteArray} {h : Nat} {X : Pubkey × AccountState} (V : Over b out (h + 88) d)
    (R : Rec b h (toInput tx X)) (hd : d.size = X.2.data.size) (small : X.2.data.size < 2 ^ 64) (own : X.2.owner.size = 32) :
    readAccount out h X.2 = some { X.2 with data := d } := by
  have f : h + 88 + X.2.data.size + 10240 ≤ b.size := R.fits
  have s := V.size
  have w : ∀ i, 40 ≤ i → i + 8 ≤ 88 → readU64LE out (h + i) = readU64LE b (h + i) := fun i h1 h2 =>
    read64_congr fun k hk => V.rest _ (by omega)
  refine readAccount_eq small own hd (by omega) ((w 72 (by omega) (by omega)).trans R.lamports)
    ((w 80 (by omega) (by omega)).trans R.len) (fun k hk => ?_) (fun k hk => V.bytes k (by omega))
  rw [V.rest _ (by omega)]
  exact R.owner k hk

/-- The rent sysvar the runtime serves, exempt with a threshold of 1. -/
structure Rent (sv : SysvarTable) (rent : ByteArray) : Prop where
  found : sv.find SYSVAR_RENT_ID = some rent
  size : rent.size = 17
  once : readU64LE rent 8 = 4607182418800017408

/-- The lamports that make a token account exempt from rent: its 165 bytes and 128 more at the price of a
byte. -/
def reserve (rent : ByteArray) : UInt64 := readU64LE rent 0 * 293

theorem once_holds {b : ByteArray} {r2 : UInt64} {sv : SysvarTable} {rent : ByteArray} (T : Rent sv rent) :
    once.holds (env b r2 (rentWords rent)) := by
  refine holds_eq.mpr ?_
  show (readU64LE rent 8 == 4607182418800017408) = true
  rw [T.once]
  exact beq_self_eq_true _

theorem funded_holds {b : ByteArray} {r2 : UInt64} {rent : ByteArray} (h : reserve rent ≤ readU64LE b 80) :
    ∀ x ∈ funded, x.holds (env b r2 (rentWords rent)) := by
  intro x hx
  simp only [funded, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> refine holds_lt.mpr (decide_eq_false (UInt64.not_lt.mpr ?_))
  · exact h
  · show (293 : UInt64) * readU64LE rent 0 ≤ _
    rw [UInt64.mul_comm]; exact h

/-- A wrapped SOL account after a SyncNative: its amount is what it holds above the reserve. -/
def synced (x : AccountState) (rent : ByteArray) : AccountState :=
  { x with data := write64 (write64 x.data 113 (reserve rent)) 64 (x.lamports - reserve rent) }

/-- What a SyncNative asks for. -/
structure Syncable (tx : Tx) (S : Pubkey × AccountState) (rent ix : ByteArray) : Prop where
  writable : tx.isWritable S.1 = true
  len : S.2.data.size = 165
  state : S.2.data.get! 108 = 1
  native : S.2.data.get! 109 = 1
  funds : reserve rent ≤ S.2.lamports
  ixLen : ix.size = 1
  tag : ix.get! 0 = 17

/-- What follows from a run on the accounts of an instruction. -/
theorem instr_of {elf : ByteArray} {c : Certificate elf} {rt : FastLane.Env} {P : FastLane.Program} (dep : Deployed c rt P)
    {accs : List (Pubkey × AccountState)} {cu : Int64} {keys : List Pubkey} {n : Nat} {st : VmState}
    {posts : List (Pubkey × AccountState)}
    (run : runFuel c.prog P.sys rt.fuel (scenarioVm c.image c.prog (ser tx accs ix).1 cu (ser tx accs ix).2) = .halt .ok st)
    (z : st.getReg 0 = 0) (spent : st.cu = cu - Int64.ofInt n)
    (all : collect tx splTokenProgramId st.mem.input.data (FastLane.firsts accs [] 8) = .ok posts)
    (bal : lamportSum (posts.map (·.2)) = lamportSum ((FastLane.firsts accs [] 8).map (·.2.1))) :
    runInstr rt tx cu ⟨splTokenProgramId, keys, ix⟩ accs = .ok (posts, cu - Int64.ofInt n) := by
  unfold runInstr
  dsimp only
  rw [dep.known]
  dsimp only
  rw [dep.image, dep.prog]
  change (match runFuel c.prog P.sys rt.fuel (scenarioVm c.image c.prog (ser tx accs ix).1 cu (ser tx accs ix).2) with
    | .cont _ => _ | .halt code st => _) = _
  rw [run]
  dsimp only
  rw [ite_eq_left rfl, ite_eq_left z, all, spent]
  dsimp only
  rw [ite_eq_left bal]

/-- **SPL Token SyncNative.** The account is `synced`, and the program has spent 201 units. -/
theorem sync_instr {elf : ByteArray} {c : Certificate elf} (V : Covers c) {rt : FastLane.Env} {P : FastLane.Program}
    (dep : Deployed c rt P) {sv : SysvarTable} (hsys : Handles sv P.sys) {rent : ByteArray} (T : Rent sv rent)
    (N : Named [S]) (hS : S.2.owner = splTokenProgramId) (C : Syncable tx S rent ix) {cu : Int64} {keys : List Pubkey}
    (fuel : 201 ≤ rt.fuel) (budget : 201 ≤ cu.toInt) :
    runInstr rt tx cu ⟨splTokenProgramId, keys, ix⟩ [S] = .ok ([(S.1, synced S.2 rent)], cu - 201) := by
  have l0 : 0 < [S].length := by simp
  have d0 : dupIdx (inputs tx [S]) 0 = none := N.dup l0
  have o1 : acctOff 10240 (inputs tx [S]) 1 = 10512 := by
    rw [next_new l0 d0]; show 8 + 10336 + aligned S.2.data.size = _; rw [C.len]; rfl
  have R : Rec (ser tx [S] ix).1 8 (toInput tx S) := recordAt l0 d0
  have sz : (ser tx [S] ix).1.size = acctOff 10240 (inputs tx [S]) 1 + 8 + ix.size + 32 := ser_size
  have il : readU64LE (ser tx [S] ix).1 (acctOff 10240 (inputs tx [S]) 1) = ix.size.toUInt64 := ser_ixLen
  have ia : (ser tx [S] ix).1.get! (acctOff 10240 (inputs tx [S]) 1 + 8 + 0) = ix.get! 0 := ser_ix (by rw [C.ixLen]; decide)
  have cnt : readU64LE (ser tx [S] ix).1 0 = 1 := ser_count
  rw [o1, C.ixLen] at sz il
  rw [o1, C.tag] at ia
  have zS : (toInput tx S).data.size = 165 := C.len
  have lS : readU64LE (ser tx [S] ix).1 80 = S.2.lamports := R.lamports
  obtain ⟨st, run, z, out, spent⟩ := runs_ran V Sync.ok (b := (ser tx [S] ix).1) (r2 := (ser tx [S] ix).2) sz (by
      intro x hx
      simp only [Sync.known, List.mem_append] at hx
      rcases hx with ((h | h) | h) | h
      · exact u64Known_holds cnt x h
      · exact u64Known_holds (R.len.trans (by rw [zS]; rfl)) x h
      · exact u64Known_holds il x h
      · rw [List.mem_singleton.mp h]; exact ia) hsys T.found T.size (by
      intro x hx
      simp only [Sync.conds, List.mem_append] at hx
      rcases hx with (((h | h) | h) | h) | h
      · exact ownedBy_holds R hS x h
      · exact inUse_holds ((R.data 108 (by omega)).trans C.state) x h
      · exact isByte_holds (v := 1) ((R.data 109 (by omega)).trans C.native) x h
      · rw [List.mem_singleton.mp h]; exact once_holds T
      · exact funded_holds (by rw [lS]; exact C.funds) x h) (by decide) fuel budget
  have e : apply (env (ser tx [S] ix).1 (ser tx [S] ix).2 (rentWords rent)) Sync.stores (ser tx [S] ix).1 =
      writeBytesLE (writeBytesLE (ser tx [S] ix).1 (96 + 113) .b8 (reserve rent)) (96 + 64) .b8 (S.2.lamports - reserve rent) := by
    show writeBytesLE (writeBytesLE (ser tx [S] ix).1 209 .b8 (293 * readU64LE rent 0)) 160 .b8
      (readU64LE (ser tx [S] ix).1 80 - 293 * readU64LE rent 0) = _
    rw [lS, UInt64.mul_comm]; rfl
  rw [e] at out
  have W := ((Over.start R).put 113 .b8 (reserve rent) (by rw [C.len]; decide)).put 64 .b8 (S.2.lamports - reserve rent)
    (by rw [writeBytesLE_size, C.len]; decide)
  have r := W.read R (by rw [writeBytesLE_size, writeBytesLE_size]) (by rw [C.len]; decide) (N.owners S (by simp))
  have fs : FastLane.firsts [S] [] 8 = [(S.1, S.2, 8)] := by
    rw [FastLane.firsts, ite_eq_right (by simp)]; rfl
  have cu' : cu - 201 = cu - Int64.ofInt (201 : Nat) := rfl
  rw [cu']
  refine instr_of (posts := [(S.1, synced S.2 rent)]) dep run z spent ?_
    (by rw [fs]; simp only [List.map_cons, List.map_nil, lamportSum_cons, synced])
  rw [out, fs]
  exact collect_cons r (by rw [C.writable]; exact TokenFastPath.checkAccount_owned hS) rfl

/-! ### InitializeAccount3 -/

/-- The data of an account that was opened for the mint `mint` and the owner the instruction data names. -/
def openedData (d : ByteArray) (mint : Pubkey) (ix : ByteArray) : ByteArray :=
  let d := writeBytesLE d 108 .b1 1
  let d := write64 (write64 (write64 (write64 d 24 (readU64LE mint 24)) 16 (readU64LE mint 16)) 8 (readU64LE mint 8)) 0
    (readU64LE mint 0)
  write64 (write64 (write64 (write64 d 56 (readU64LE ix 25)) 48 (readU64LE ix 17)) 40 (readU64LE ix 9)) 32 (readU64LE ix 1)

theorem write64_read_get! {d x : ByteArray} {o i : Nat} (h : o + 8 ≤ d.size) (j : Nat) :
    (write64 d o (readU64LE x i)).get! j = if o ≤ j ∧ j < o + 8 then x.get! (i + (j - o)) else d.get! j := by
  rw [write64_get!]
  by_cases c : o ≤ j ∧ j < o + 8
  · rw [ite_eq_left ⟨c.1, c.2, by omega⟩, ite_eq_left c, leByte_read _ _ _ (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right c]

/-- The mint, the owner, and the state byte; the rest is as it was. -/
theorem openedData_get! {d mint ix : ByteArray} (h : d.size = 165) (j : Nat) :
    (openedData d mint ix).get! j =
      if j < 32 then mint.get! j else if j < 64 then ix.get! (1 + (j - 32)) else if j = 108 then 1 else d.get! j := by
  have s : (writeBytesLE d 108 .b1 1).size = 165 := by rw [writeBytesLE_size, h]
  have b1 : (writeBytesLE d 108 .b1 1).get! j = if j = 108 then 1 else d.get! j := by
    rw [writeBytesLE_get! _ _ _ _ _ (by rw [h]; decide)]
    by_cases c : j = 108
    · subst c; rfl
    · rw [ite_eq_right (by change ¬(108 ≤ j ∧ j < 108 + 1); omega), ite_eq_right c]
  unfold openedData
  dsimp only
  repeat rw [write64_read_get! (by simp only [write64_size, s]; decide)]
  rw [b1]
  by_cases h1 : j < 32
  · rw [ite_eq_left h1]
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32)) with h | h | h | h <;>
      simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> congr 1 <;> omega
  · rw [ite_eq_right h1]
    by_cases h2 : j < 64
    · rw [ite_eq_left h2]
      rcases (by omega : j < 40 ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56) ∨ (56 ≤ j ∧ j < 64)) with h | h | h | h <;>
        simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> congr 1 <;> omega
    · rw [ite_eq_right h2]
      simp (disch := omega) only [ite_eq_right]

/-- The account after an InitializeAccount3. That of the native mint is marked as such, and has its reserve
and what it holds above it. -/
def opened (x : AccountState) (mint : Pubkey) (ix rent : ByteArray) (native : Bool) : AccountState :=
  { x with data :=
      if native then
        writeBytesLE (write64 (write64 (openedData x.data mint ix) 113 (reserve rent)) 64 (x.lamports - reserve rent)) 109 .b1 1
      else openedData x.data mint ix }

/-- The address of the native mint. -/
def nativeMint : List (Nat × UInt64) :=
  [(0, 9548101793880775430), (8, 3873122370134698235), (16, 6141761017446253786), (24, 72057594053697688)]

/-- What an InitializeAccount3 asks for. Of the native mint the program looks at the address only; another
mint is one of the program, in use, and its address does not start like that of the native mint. -/
structure Openable (tx : Tx) (S M : Pubkey × AccountState) (rent ix : ByteArray) (native : Bool) : Prop where
  writable : tx.isWritable S.1 = true
  len : S.2.data.size = 165
  mintLen : M.2.data.size = 82
  state : S.2.data.get! 108 = 0
  funds : reserve rent ≤ S.2.lamports
  mint : if native then ∀ x ∈ nativeMint, readU64LE M.1 x.1 = x.2
    else M.2.owner = splTokenProgramId ∧ M.2.data.get! 45 = 1 ∧ readU64LE M.1 0 ≠ 9548101793880775430
  ixLen : ix.size = 33
  tag : ix.get! 0 = 18

/-- **SPL Token InitializeAccount3.** The account is `opened`, the mint is as it was, and the program has spent
233 units, or 229 for the native mint. -/
theorem init_instr {elf : ByteArray} {c : Certificate elf} (V : Covers c) {rt : FastLane.Env} {P : FastLane.Program}
    (dep : Deployed c rt P) {sv : SysvarTable} (hsys : Handles sv P.sys) {rent : ByteArray} (T : Rent sv rent)
    (N : Named [S, M]) (hS : S.2.owner = splTokenProgramId) (ne : S.1 ≠ M.1) {native : Bool}
    (C : Openable tx S M rent ix native) {cu : Int64} {keys : List Pubkey}
    (fuel : (if native then 229 else 233) ≤ rt.fuel) (budget : ((if native then 229 else 233 : Nat) : Int) ≤ cu.toInt) :
    runInstr rt tx cu ⟨splTokenProgramId, keys, ix⟩ [S, M] =
      .ok ([(S.1, opened S.2 M.1 ix rent native), M], cu - Int64.ofInt (if native then 229 else 233 : Nat)) := by
  have l0 : 0 < [S, M].length := by simp
  have l1 : 1 < [S, M].length := by simp
  have d0 : dupIdx (inputs tx [S, M]) 0 = none := N.dup l0
  have d1 : dupIdx (inputs tx [S, M]) 1 = none := (N.dup l1).trans (firstAt_none (by simpa using Ne.symm ne))
  have o1 : acctOff 10240 (inputs tx [S, M]) 1 = 10512 := by
    rw [next_new l0 d0]; show 8 + 10336 + aligned S.2.data.size = _; rw [C.len]; rfl
  have o2 : acctOff 10240 (inputs tx [S, M]) 2 = 20936 := by
    rw [next_new l1 d1, o1]; show 10512 + 10336 + aligned M.2.data.size = _; rw [C.mintLen]; rfl
  have R : Rec (ser tx [S, M] ix).1 8 (toInput tx S) := recordAt l0 d0
  have Q := recordAt (ix := ix) l1 d1
  rw [o1] at Q
  have Q : Rec (ser tx [S, M] ix).1 10512 (toInput tx M) := Q
  have sz : (ser tx [S, M] ix).1.size = acctOff 10240 (inputs tx [S, M]) 2 + 8 + ix.size + 32 := ser_size
  have il : readU64LE (ser tx [S, M] ix).1 (acctOff 10240 (inputs tx [S, M]) 2) = ix.size.toUInt64 := ser_ixLen
  have ia : ∀ k, k < ix.size → (ser tx [S, M] ix).1.get! (acctOff 10240 (inputs tx [S, M]) 2 + 8 + k) = ix.get! k :=
    fun k hk => ser_ix hk
  have cnt : readU64LE (ser tx [S, M] ix).1 0 = 2 := ser_count
  rw [o2, C.ixLen] at sz il
  rw [o2, C.ixLen] at ia
  obtain ⟨b, hb⟩ : ∃ b, (ser tx [S, M] ix).1 = b := ⟨_, rfl⟩
  have zS : (toInput tx S).data.size = 165 := C.len
  have zM : (toInput tx M).data.size = 82 := C.mintLen
  have known : ∀ x ∈ Init.known, (ser tx [S, M] ix).1.get! x.1 = x.2 := by
    intro x hx
    simp only [Init.known, List.mem_append] at hx
    rcases hx with (((h | h) | h) | h) | h
    · exact u64Known_holds cnt x h
    · exact u64Known_holds (R.len.trans (by rw [zS]; rfl)) x h
    · exact u64Known_holds (Q.len.trans (by rw [zM]; rfl)) x h
    · exact u64Known_holds il x h
    · rw [List.mem_singleton.mp h]; exact (ia 0 (by omega)).trans C.tag
  have common : ∀ x ∈ Init.conds, x.holds (env (ser tx [S, M] ix).1 (ser tx [S, M] ix).2 (rentWords rent)) := by
    have st : (ser tx [S, M] ix).1.get! 204 = 0 := (R.data 108 (by omega)).trans C.state
    intro x hx
    simp only [Init.conds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | (rfl | rfl | rfl)) | h
    · exact isByte_holds Q.marker x h
    · exact once_holds T
    · refine holds_gt.mpr ?_; rw [byte_eval, st]; rfl
    · refine holds_ne.mpr ?_; rw [byte_eval, st]; rfl
    · exact funded_holds (by rw [show readU64LE _ 80 = _ from R.lamports]; exact C.funds) x h
  have wM : ∀ i, i + 8 ≤ 32 → readU64LE (ser tx [S, M] ix).1 (10512 + 8 + i) = readU64LE M.1 i := fun i hi => Q.key i hi
  have wI : ∀ i, i + 8 ≤ 33 → readU64LE (ser tx [S, M] ix).1 (20936 + 8 + i) = readU64LE ix i := fun i hi =>
    read64_congr fun k hk => by rw [Nat.add_assoc]; exact ia _ (by omega)
  have fs : FastLane.firsts [S, M] [] 8 = [(S.1, S.2, 8), (M.1, M.2, 10512)] := by
    have e1 : rentOffset 8 S.2.data.size 10240 + 8 = 10512 := by rw [rentOffset_def, C.len]
    rw [FastLane.firsts, ite_eq_right (by simp), e1, FastLane.firsts, ite_eq_right (by simpa using Ne.symm ne)]; rfl
  -- The keys and the state, common to both kinds.
  have W := ((((((((((Over.start R).put 108 .b1 1 (by rw [C.len]; decide)).put 24 .b8 (readU64LE M.1 24) (by
      simp only [writeBytesLE_size, C.len]; decide)).put 16 .b8 (readU64LE M.1 16) (by
      simp only [writeBytesLE_size, C.len]; decide)).put 8 .b8 (readU64LE M.1 8) (by
      simp only [writeBytesLE_size, C.len]; decide)).put 0 .b8 (readU64LE M.1 0) (by
      simp only [writeBytesLE_size, C.len]; decide)).put 56 .b8 (readU64LE ix 25) (by
      simp only [writeBytesLE_size, C.len]; decide)).put 48 .b8 (readU64LE ix 17) (by
      simp only [writeBytesLE_size, C.len]; decide)).put 40 .b8 (readU64LE ix 9) (by
      simp only [writeBytesLE_size, C.len]; decide)).put 32 .b8 (readU64LE ix 1) (by
      simp only [writeBytesLE_size, C.len]; decide))
  have base : Over (ser tx [S, M] ix).1 (apply (env (ser tx [S, M] ix).1 (ser tx [S, M] ix).2 (rentWords rent))
      (Init.keys ++ Init.mint ++ Init.used) (ser tx [S, M] ix).1) (8 + 88) (openedData S.2.data M.1 ix) := by
    show Over _ (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE
      (writeBytesLE (ser tx [S, M] ix).1 204 .b1 1) 120 .b8 (readU64LE (ser tx [S, M] ix).1 (10512 + 8 + 24))) 112 .b8
      (readU64LE (ser tx [S, M] ix).1 (10512 + 8 + 16))) 104 .b8 (readU64LE (ser tx [S, M] ix).1 (10512 + 8 + 8))) 96 .b8
      (readU64LE (ser tx [S, M] ix).1 (10512 + 8 + 0))) 152 .b8 (readU64LE (ser tx [S, M] ix).1 (20936 + 8 + 25))) 144 .b8
      (readU64LE (ser tx [S, M] ix).1 (20936 + 8 + 17))) 136 .b8 (readU64LE (ser tx [S, M] ix).1 (20936 + 8 + 9))) 128 .b8
      (readU64LE (ser tx [S, M] ix).1 (20936 + 8 + 1))) _ _
    rw [wM 24 (by omega), wM 16 (by omega), wM 8 (by omega), wM 0 (by omega), wI 25 (by omega), wI 17 (by omega),
      wI 9 (by omega), wI 1 (by omega)]
    exact W
  have od : (openedData S.2.data M.1 ix).size = 165 := by
    unfold openedData; simp only [write64_size, writeBytesLE_size]; exact C.len
  have oS := N.owners S (by simp)
  have oM := N.owners M (by simp)
  have finish : ∀ {out d : ByteArray}, Over (ser tx [S, M] ix).1 out (8 + 88) d → d.size = 165 →
      collect tx splTokenProgramId out (FastLane.firsts [S, M] [] 8) = .ok [(S.1, { S.2 with data := d }), M] := by
    intro out d O hd
    rw [fs]
    refine collect_cons (O.read R (by rw [hd, C.len]) (by rw [C.len]; decide) oS)
      (by rw [C.writable]; exact TokenFastPath.checkAccount_owned hS) (collect_same [(M.1, M.2, 10512)] fun x hx => ?_)
    rw [List.mem_singleton.mp hx]
    exact Q.unchanged (by rw [C.mintLen]; decide) oM O.size fun k h1 h2 => O.rest _ (by rw [hd]; omega)
  cases hn : native with
  | false =>
    subst hn
    obtain ⟨m1, m2, m3⟩ := C.mint
    obtain ⟨st, run, z, out, spent⟩ := runs_ran V Init.ok (r2 := (ser tx [S, M] ix).2) sz known hsys T.found T.size (by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact common x h
      · simp only [Init.other, List.mem_append] at h
        rcases h with (h | h) | h
        · exact ownedBy_holds Q m1 x h
        · exact isByte_holds (v := 1) ((Q.data 45 (by omega)).trans m2) x h
        · rw [List.mem_singleton.mp h]
          refine holds_ne.mpr (bne_iff_ne.mpr ?_)
          rw [word_eval, show readU64LE _ 10520 = _ from wM 0 (by omega)]
          exact m3) (by decide) fuel budget
    have ho : opened S.2 M.1 ix rent false = { S.2 with data := openedData S.2.data M.1 ix } := by
      unfold opened; rw [ite_eq_right Bool.false_ne_true]
    rw [ho]
    refine instr_of (posts := [(S.1, { S.2 with data := openedData S.2.data M.1 ix }), M]) dep run z spent ?_
      (by rw [fs]; simp only [List.map_cons, List.map_nil, lamportSum_cons])
    rw [out]
    exact finish base od
  | true =>
    subst hn
    have mw := C.mint
    obtain ⟨st, run, z, out, spent⟩ := runs_ran V Init.ok_wrapped (r2 := (ser tx [S, M] ix).2) sz known hsys T.found T.size (by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact common x h
      · simp only [Init.wrapped, List.mem_cons, List.not_mem_nil, or_false] at h
        have e : ∀ i v, i + 8 ≤ 32 → (i, v) ∈ nativeMint → readU64LE (ser tx [S, M] ix).1 (10512 + 8 + i) = v :=
          fun i v hi hv => (wM i hi).trans (mw (i, v) hv)
        rcases h with rfl | rfl | rfl | rfl
        · refine holds_ne.mpr ?_
          rw [word_eval, show readU64LE _ 10520 = _ from e 0 9548101793880775430 (by omega) (by decide)]; exact bne_self_eq_false _
        · refine holds_ne.mpr ?_
          rw [word_eval, show readU64LE _ 10528 = _ from e 8 3873122370134698235 (by omega) (by decide)]; exact bne_self_eq_false _
        · refine holds_ne.mpr ?_
          rw [word_eval, show readU64LE _ 10536 = _ from e 16 6141761017446253786 (by omega) (by decide)]; exact bne_self_eq_false _
        · refine holds_eq.mpr ?_
          rw [word_eval, show readU64LE _ 10544 = _ from e 24 72057594053697688 (by omega) (by decide)]; exact beq_self_eq_true _)
      (by decide) fuel budget
    have more : Over (ser tx [S, M] ix).1 (apply (env (ser tx [S, M] ix).1 (ser tx [S, M] ix).2 (rentWords rent))
        (Init.balance ++ Init.keys ++ Init.mint ++ Init.used) (ser tx [S, M] ix).1) (8 + 88) (writeBytesLE (write64 (write64
          (openedData S.2.data M.1 ix) 113 (reserve rent)) 64 (S.2.lamports - reserve rent)) 109 .b1 1) := by
      show Over _ (writeBytesLE (writeBytesLE (writeBytesLE (apply (env (ser tx [S, M] ix).1 (ser tx [S, M] ix).2 (rentWords rent))
        (Init.keys ++ Init.mint ++ Init.used) (ser tx [S, M] ix).1) 209 .b8 (reserve rent))
        160 .b8 (readU64LE (ser tx [S, M] ix).1 80 - reserve rent)) 205 .b1 1) _ _
      rw [show readU64LE (ser tx [S, M] ix).1 80 = S.2.lamports from R.lamports]
      exact ((base.put 113 .b8 (reserve rent) (by rw [od]; decide)).put 64 .b8 (S.2.lamports - reserve rent)
        (by rw [writeBytesLE_size, od]; decide)).put 109 .b1 1 (by rw [writeBytesLE_size, writeBytesLE_size, od]; decide)
    have ho : opened S.2 M.1 ix rent true = { S.2 with data := writeBytesLE (write64 (write64
        (openedData S.2.data M.1 ix) 113 (reserve rent)) 64 (S.2.lamports - reserve rent)) 109 .b1 1 } := by
      unfold opened; rw [ite_eq_left rfl]
    rw [ho]
    refine instr_of (posts := [(S.1, { S.2 with data := writeBytesLE (write64 (write64 (openedData S.2.data M.1 ix) 113
      (reserve rent)) 64 (S.2.lamports - reserve rent)) 109 .b1 1 }), M]) dep run z spent ?_
      (by rw [fs]; simp only [List.map_cons, List.map_nil, lamportSum_cons])
    rw [out]
    exact finish more (by simp only [writeBytesLE_size, write64_size, od])

#trjitt_verify_axioms sync_instr
#trjitt_verify_axioms openedData_get!
#trjitt_verify_axioms init_instr

end Rent

/-! ## In the bank -/

section Bank
variable {tx : Tx} {rt : FastLane.Env} {bank : BankState} {cu : Int64} {ix : ByteArray}

/-- As `close_instr`, on the accounts of a bank. -/
theorem close_exec {elf : ByteArray} {c : Certificate elf} (V : Covers c) {P : FastLane.Program} (dep : Deployed c rt P)
    {sv : SysvarTable} (hsys : Handles sv P.sys) {s d o : Pubkey} (N : Named [(s, bank s), (d, bank d), (o, bank o)])
    (hS : (bank s).owner = splTokenProgramId) (n1 : s ≠ d) (n2 : s ≠ o)
    (C : Closable tx (s, bank s) (d, bank d) (o, bank o) ix) {n : Nat} (hn : n = Closing.units (d = o) (closingOf (s, bank s)))
    (fuel : n ≤ rt.fuel) (budget : (n : Int) ≤ cu.toInt) :
    execInstr rt tx bank cu ⟨splTokenProgramId, [s, d, o], ix⟩ =
      .ok ((bank.put s (closed (bank s))).put d { bank d with lamports := (bank d).lamports + (bank s).lamports },
        cu - Int64.ofInt n) := by
  subst hn
  have run := close_instr (keys := [s, d, o]) V dep hsys N hS n1 n2 C fuel budget
  unfold execInstr
  simp only [List.map_cons, List.map_nil]
  rw [run]
  dsimp only
  rw [writeBack, ite_eq_left C.srcWritable, writeBack, ite_eq_left C.dstWritable]
  congr 2
  refine writeBack_same tx _ _ fun x hx => ?_
  split at hx
  · cases hx
  · rename_i h
    rw [List.mem_singleton.mp hx, BankState.put_other _ _ (Ne.symm h), BankState.put_other _ _ (Ne.symm n2)]

/-- As `sync_instr`, on the account of a bank. -/
theorem sync_exec {elf : ByteArray} {c : Certificate elf} (V : Covers c) {P : FastLane.Program} (dep : Deployed c rt P)
    {sv : SysvarTable} (hsys : Handles sv P.sys) {rent : ByteArray} (T : Rent sv rent) {s : Pubkey} (N : Named [(s, bank s)])
    (hS : (bank s).owner = splTokenProgramId) (C : Syncable tx (s, bank s) rent ix) (fuel : 201 ≤ rt.fuel)
    (budget : 201 ≤ cu.toInt) :
    execInstr rt tx bank cu ⟨splTokenProgramId, [s], ix⟩ = .ok (bank.put s (synced (bank s) rent), cu - 201) := by
  unfold execInstr
  simp only [List.map_cons, List.map_nil]
  rw [sync_instr V dep hsys T N hS C fuel budget]
  dsimp only
  rw [writeBack, ite_eq_left C.writable, writeBack]

/-- As `init_instr`, on the accounts of a bank. -/
theorem init_exec {elf : ByteArray} {c : Certificate elf} (V : Covers c) {P : FastLane.Program} (dep : Deployed c rt P)
    {sv : SysvarTable} (hsys : Handles sv P.sys) {rent : ByteArray} (T : Rent sv rent) {s m : Pubkey}
    (N : Named [(s, bank s), (m, bank m)]) (hS : (bank s).owner = splTokenProgramId) (ne : s ≠ m) {native : Bool}
    (C : Openable tx (s, bank s) (m, bank m) rent ix native) (fuel : (if native then 229 else 233) ≤ rt.fuel)
    (budget : ((if native then 229 else 233 : Nat) : Int) ≤ cu.toInt) :
    execInstr rt tx bank cu ⟨splTokenProgramId, [s, m], ix⟩ =
      .ok (bank.put s (opened (bank s) m ix rent native), cu - Int64.ofInt (if native then 229 else 233 : Nat)) := by
  unfold execInstr
  simp only [List.map_cons, List.map_nil]
  rw [init_instr V dep hsys T N hS ne C fuel budget]
  dsimp only
  rw [writeBack, ite_eq_left C.writable, writeBack_same tx _ _ fun x hx => ?_]
  rw [List.mem_singleton.mp hx, BankState.put_other _ _ (Ne.symm ne)]

end Bank

/-! ## The deployed program -/

/-- The certificate of an ELF file whose code has all these paths. -/
def certify (elf : ByteArray) : Except String { c : Certificate elf // Covers c } :=
  match TokenFastPath.certify elf true with
  | .error e => .error e
  | .ok c => if h : Covers c then .ok ⟨c, h⟩ else .error "the relocated text does not have these paths"

/-- The built-in handler does what the paths ask of it. -/
theorem handles_builtin (sv : SysvarTable) :
    Handles sv (solanaBuiltinSyscallHandler { vm := config, sysvars := sv }) :=
  sys_ok_builtin_on _ { vm := config, sysvars := sv } rfl

#trjitt_verify_axioms close_exec
#trjitt_verify_axioms sync_exec
#trjitt_verify_axioms init_exec
#trjitt_verify_axioms certify
#trjitt_verify_axioms handles_builtin

/-! ## Accounts that meet the hypotheses, with the compute units they cost -/

namespace Witness
open TokenFastPath.Witness (bytes held dst mint auth ix3 ix4)

abbrev le8 := TokenFastPath.Witness.word

/-- A source that is its own authority. -/
def own (delegate native : Bool) := held 0x55 0x55 1000 5000000 delegate native
def src (delegate native : Bool) := held 0x55 0x22 1000 5000000 delegate native
/-- An account the program does not need. -/
def more : Pubkey × AccountState := (bytes 32 0x88, ⟨7, bytes 13 1, bytes 32 0x44, false⟩)
def txOwn : Tx := ⟨bytes 32 0x33, 5000, 200000, [(own false false).1], [(own false false).1, (dst false).1], []⟩
def txAuth : Tx := ⟨auth.1, 5000, 200000, [auth.1], [(src false false).1, (dst false).1], []⟩

theorem own_movable (d n : Bool) {a : UInt64} (h : a = 7 ∨ a = 0) :
    Movable txOwn (own d n) (dst n) (own d n) a := by
  rcases h with rfl | rfl <;> cases d <;> cases n <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

theorem auth_movable (d n : Bool) {a : UInt64} (h : a = 7 ∨ a = 0) : Movable txAuth (src d n) (dst n) auth a := by
  rcases h with rfl | rfl <;> cases d <;> cases n <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

theorem minted (d n : Bool) (a : UInt64) (h : a = 7 ∨ a = 0) :
    Minted (own d n) mint (ix4 a) ∧ Minted (src d n) mint (ix4 a) := by
  rcases h with rfl | rfl <;> cases d <;> cases n <;>
    exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩⟩

/-- Accounts taken from some with different keys. -/
theorem named_of {base accs : List (Pubkey × AccountState)} (nd : (base.map (·.1)).Nodup) (sub : ∀ x ∈ accs, x ∈ base)
    (sizes : ∀ x ∈ base, x.1.size = 32 ∧ x.2.owner.size = 32 ∧ x.2.data.size ≤ 10485760) (few : accs.length ≤ 255) :
    Named accs where
  one x hx y hy e := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (sub x hx)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (sub y hy)
    have := (nd.getElem_inj (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e)
    subst this; rfl
  keys x hx := (sizes x (sub x hx)).1
  owners x hx := (sizes x (sub x hx)).2.1
  sizes x hx := (sizes x (sub x hx)).2.2
  few := few

theorem transfers_named (d n : Bool) : Named (named (own d n) none (dst n) (own d n) none) ∧
    Named (named (own d n) (some mint) (dst n) (own d n) none) ∧ Named (named (src d n) none (dst n) auth (some more)) ∧
    Named (named (src d n) (some mint) (dst n) auth (some more)) := by
  have h1 : ((([own d n, mint, dst n]).map (·.1)).Nodup) ∧ ∀ x ∈ [own d n, mint, dst n],
      x.1.size = 32 ∧ x.2.owner.size = 32 ∧ x.2.data.size ≤ 10485760 := by cases d <;> cases n <;> decide +kernel
  have h2 : ((([src d n, mint, dst n, auth, more]).map (·.1)).Nodup) ∧ ∀ x ∈ [src d n, mint, dst n, auth, more],
      x.1.size = 32 ∧ x.2.owner.size = 32 ∧ x.2.data.size ≤ 10485760 := by cases d <;> cases n <;> decide +kernel
  exact ⟨named_of h1.1 (by simp [named]) h1.2 (by simp [named]), named_of h1.1 (by simp [named]) h1.2 (by simp [named]),
    named_of h2.1 (by simp [named]) h2.2 (by simp [named]), named_of h2.1 (by simp [named]) h2.2 (by simp [named])⟩

/-- Units of Transfer and TransferChecked, for a plain account, one with a delegate, a wrapped SOL account,
one with both, and an amount of zero: with the source as its own authority, and with an account too many. -/
theorem units :
    ([(false, false, 7), (true, false, 7), (false, true, 7), (true, true, 7), (false, false, 0), (true, false, 0)].map
      fun (d, n, a) =>
        ((layoutOf (own d n) none (dst n) (own d n) none).units (kindOf (own d n) a),
          (layoutOf (own d n) (some mint) (dst n) (own d n) none).units (kindOf (own d n) a),
          (layoutOf (src d n) none (dst n) auth (some more)).units (kindOf (src d n) a),
          (layoutOf (src d n) (some mint) (dst n) auth (some more)).units (kindOf (src d n) a))) =
    [(138, 187, 143, 180), (140, 190, 145, 183), (145, 195, 150, 188), (147, 198, 152, 191), (149, 200, 154, 193),
      (151, 203, 156, 196)] := by decide +kernel

/-- The rent sysvar of mainnet. -/
def rent : ByteArray := le8 6960 ++ le8 4607182418800017408 ++ ⟨#[50]⟩
def sysvars : SysvarTable := [(SYSVAR_RENT_ID, rent)]
theorem rent_ok : Rent sysvars rent := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- An account to close: empty, or wrapped SOL. -/
def closing (native : Bool) := held 0x55 0x22 (if native then 1000 else 0) 5000000 false native
def owner : Pubkey × AccountState := (bytes 32 0x22, ⟨1, ByteArray.empty, bytes 32 0, false⟩)
def purse : Pubkey × AccountState := (bytes 32 0x66, ⟨1, ByteArray.empty, bytes 32 0, false⟩)
def txClose : Tx := ⟨owner.1, 5000, 200000, [owner.1], [(closing false).1, purse.1], []⟩
theorem closes_named (native : Bool) : Named [closing native, owner, owner] ∧ Named [closing native, purse, owner] ∧
    Named [closing native] := by
  have h : ((([closing native, purse, owner]).map (·.1)).Nodup) ∧ ∀ x ∈ [closing native, purse, owner],
      x.1.size = 32 ∧ x.2.owner.size = 32 ∧ x.2.data.size ≤ 10485760 := by cases native <;> decide +kernel
  exact ⟨named_of h.1 (by simp) h.2 (by simp), named_of h.1 (by simp) h.2 (by simp), named_of h.1 (by simp) h.2 (by simp)⟩

theorem closes (native : Bool) : Closable txClose (closing native) owner owner ⟨#[9]⟩ ∧
    Closable txClose (closing native) purse owner ⟨#[9]⟩ := by
  cases native <;>
    exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Units of a close, to the owner and to another account. -/
theorem close_units : [false, true].map (fun n => (Closing.units true (closingOf (closing n)),
    Closing.units false (closingOf (closing n)))) = [(120, 118), (118, 116)] := by decide +kernel

theorem syncs : Syncable txClose (closing true) rent ⟨#[17]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

def fresh : Pubkey × AccountState := (bytes 32 0x55, ⟨2039280, bytes 165 0, splTokenProgramId, false⟩)
def wsol : Pubkey × AccountState :=
  (le8 9548101793880775430 ++ le8 3873122370134698235 ++ le8 6141761017446253786 ++ le8 72057594053697688,
    ⟨1, bytes 82 0, splTokenProgramId, false⟩)
def ixInit : ByteArray := ⟨#[18]⟩ ++ bytes 32 0x22
theorem inits_named : Named [fresh, mint] ∧ Named [fresh, wsol] := by
  have h : ((([fresh, mint, wsol]).map (·.1)).Nodup) ∧ ∀ x ∈ [fresh, mint, wsol],
      x.1.size = 32 ∧ x.2.owner.size = 32 ∧ x.2.data.size ≤ 10485760 := by decide +kernel
  exact ⟨named_of h.1 (by simp) h.2 (by simp), named_of h.1 (by simp) h.2 (by simp)⟩

theorem inits : Openable txClose fresh mint rent ixInit false ∧ Openable txClose fresh wsol rent ixInit true :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩⟩

end Witness

#trjitt_verify_axioms Witness.own_movable
#trjitt_verify_axioms Witness.auth_movable
#trjitt_verify_axioms Witness.minted
#trjitt_verify_axioms Witness.transfers_named
#trjitt_verify_axioms Witness.units
#trjitt_verify_axioms Witness.closes
#trjitt_verify_axioms Witness.closes_named
#trjitt_verify_axioms Witness.close_units
#trjitt_verify_axioms Witness.syncs
#trjitt_verify_axioms Witness.inits
#trjitt_verify_axioms Witness.inits_named

end Trjitt.Decompile.TokenLifecycle
