-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeStampSpec
import Trjitt.Decompile.TapeCompiled
import Trjitt.ArenaSlabs

/-!
# Soundness of dual-entry version-stamped guard elision for kept paths

When a path tree compiles both a full entrypoint (`C_full`, verified by `codeOk`) and a stamped
entrypoint (`C_st`, verified by `codeOkAssuming ... assumed`), this module proves:

1. `pureReads_eq_of_stamps` / `pureFact_transfer`: if two account memories `M₁, M₂` agree on the
   pubkey and every un-dirtied data chunk of the accounts in `accts` (`StampsAgree accts M₁ M₂`),
   and `assumedCovered D assumed accts = true`, then every `f ∈ assumed` has the exact same truth
   value on `M₁` and `M₂`.
2. `stampsAgree_of_versionGuardMemo`: bridges `VersionGuardMemo.guardMemoOk` (exact version match or
   `SameHead`, all changes in the words `dirty`, and `(mask &&& dirty) = 0`) directly to `StampsAgree`.
3. `fullDominates_sound`: any successful full-entry run (`r0 ≠ 0`) on `M₁` witnesses `∀ f ∈ assumed, f.Holds Ps D T₁`.
4. `code_run_assuming` / `code_sound_assuming`: when `∀ f ∈ assumed, f.Holds Ps D T`, executing
   the stamped sBPF program `Q_st` produces the exact same certified `evalTape` result as `code_sound`.
5. `stampedEntry_equiv` uses `pairedSelection` to link the independent certificates. On a
   stamped success, a normally terminating full entry selects that same nonzero leaf,
   with identical ordered stores, post-memory and units. Each checker in isolation permits
   any subset of the paths, even disjoint subsets.

Machine-code wrappers (`x64_stamped_paths_run`, `arm64_stamped_paths_run`) live in `TapeRun.lean`
and `TapeMachine.lean` right alongside `x64_paths_run` and `arm64_paths_run`.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert VersionGuardMemo EarlyKernel

/-! ## The words of an account -/

theorem or_and_ne {a b c : UInt64} : ((a ||| b) &&& c) ≠ 0 ↔ (a &&& c) ≠ 0 ∨ (b &&& c) ≠ 0 := by
  have e : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
    apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]
    exact BitVec.eq_of_getLsbD_eq fun i _ => by simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_or_distrib_right]
  rw [e, Ne, UInt64.or_eq_zero_iff, Classical.not_and_iff_not_or_not]

theorem wordBit_eq (off : Nat) : wordBit off = chunkBit (off % 512).toUInt64 3 := by
  have h : ∀ r, r < 512 → (1 : UInt64) <<< (r / 8).toUInt64 = chunkBit r.toUInt64 3 := by decide +kernel
  rw [wordBit, ← h (off % 512) (by omega), show off / 8 % 64 = off % 512 / 8 by omega]

theorem words_disjoint_at {r d : UInt64} {off : Nat} (hd : (r &&& d) = 0) (hr : (r &&& wordBit off) ≠ 0) : (d &&& wordBit off) = 0 := by
  rw [wordBit_eq] at hr ⊢
  exact chunks_disjoint_at r d _ 3 hd hr

theorem wordBit_ne (off : Nat) : wordBit off ≠ 0 := by
  have h : ∀ r, r < 64 → (1 : UInt64) <<< r.toUInt64 ≠ 0 := by decide +kernel
  exact h _ (by omega)

/-- **Every byte of the range lies in a word of the mask.** -/
theorem wordMask_covers {off : Nat} : ∀ {n i : Nat}, i < n → (wordMask off n &&& wordBit (off + i)) ≠ 0
  | n + 1, i, h => by
    unfold wordMask
    refine or_and_ne.mpr ?_
    by_cases e : i = n
    · subst e; exact .inr (by rw [UInt64.and_self]; exact wordBit_ne _)
    · exact .inl (wordMask_covers (by omega))

/-! ## Stamp agreement and bridge to `VersionGuardMemo` -/

/-- Two memories `M₁, M₂` agree on the pubkeys and stamped data chunks of every `(acct, mask) ∈ accts`.
    Account data bytes sit at `acct * 2^24 + off` (`8 ≤ off < 2^24`), and pubkey bytes sit in
    `FX_SLOT_KEYS = 126` at `126 * 2^24 + 32 * acct + o` (`o < 32`). -/
def StampsAgree (accts : List (Nat × UInt64)) (M₁ M₂ : Mem) : Prop :=
  ∀ acct mask, (acct, mask) ∈ accts →
    (∀ o, o < 32 → M₁ (126 * 2 ^ 24 + 32 * acct + o) = M₂ (126 * 2 ^ 24 + 32 * acct + o)) ∧
    (∀ off, 8 ≤ off → off < 2 ^ 24 → (mask &&& wordBit off) ≠ 0 →
      M₁ (acct * 2 ^ 24 + off) = M₂ (acct * 2 ^ 24 + off))

/-- View of a `GAcct` (and its 32-byte key) in the flat tape `Mem` layout at slot `acct`:
    data byte `d` sits at `acct * 2^24 + (8 + d)`, pubkey byte `o` at `126 * 2^24 + 32 * acct + o`. -/
def AcctInMem (acct : Nat) (key : Nat → UInt8) (a : GAcct) (M : Mem) : Prop :=
  (∀ o, o < 32 → M (126 * 2 ^ 24 + 32 * acct + o) = key o) ∧
  (∀ off, 8 ≤ off → off < 2 ^ 24 → M (acct * 2 ^ 24 + off) = if off - 8 < a.len then a.data (off - 8) else 0)

/-- Bridge from `VersionGuardMemo.guardMemoOk` (version match or disjointness of the words read and the
    words written in `lamports || data`, where data byte `d` sits at offset `8 + d`) directly to
    `StampsAgree`. `hd` is what a host promises of `TrjittPathStamp.dirty`. -/
theorem stampsAgree_of_versionGuardMemo {accts : List (Nat × UInt64)} {M₁ M₂ : Mem}
    {key₁ key₂ : Nat → Nat → UInt8} {A B : Nat → GAcct}
    {schema stampedVer curVer dirty : Nat → UInt64} {same : Nat → Bool}
    (hM₁ : ∀ acct mask, (acct, mask) ∈ accts → AcctInMem acct (key₁ acct) (A acct) M₁)
    (hM₂ : ∀ acct mask, (acct, mask) ∈ accts → AcctInMem acct (key₂ acct) (B acct) M₂)
    (hver : ∀ acct mask, (acct, mask) ∈ accts → curVer acct ≠ overlay_ → stampedVer acct = curVer acct →
      B acct = A acct ∧ ∀ o, o < 32 → key₂ acct o = key₁ acct o)
    (hsame : ∀ acct mask, (acct, mask) ∈ accts → same acct = true →
      SameHead (B acct) (A acct) ∧ ∀ o, o < 32 → key₂ acct o = key₁ acct o)
    (hd : ∀ acct mask, (acct, mask) ∈ accts → ∀ off, 8 ≤ off → off < 2 ^ 24 →
      (B acct).data (off - 8) ≠ (A acct).data (off - 8) → (dirty acct &&& wordBit off) ≠ 0)
    (hok : ∀ acct mask, (acct, mask) ∈ accts →
      guardMemoOk (schema acct) (schema acct) (stampedVer acct) (curVer acct) mask (dirty acct) (same acct) = true) :
    StampsAgree accts M₁ M₂ := by
  intro acct mask hmem
  have hg := hok acct mask hmem
  simp only [guardMemoOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hg
  obtain ⟨⟨⟨_, _⟩, ho⟩, hv⟩ := hg
  obtain ⟨hk1, hd1⟩ := hM₁ acct mask hmem
  obtain ⟨hk2, hd2⟩ := hM₂ acct mask hmem
  rcases hv with heq | ⟨hs, hdisj⟩
  · obtain ⟨hBA, hkey⟩ := hver acct mask hmem ho heq
    refine ⟨fun o ho' => ?_, fun off h8 hlt _ => ?_⟩
    · rw [hk1 o ho', hk2 o ho', hkey o ho']
    · rw [hd1 off h8 hlt, hd2 off h8 hlt, hBA]
  · obtain ⟨hsh, hkey⟩ := hsame acct mask hmem hs
    refine ⟨fun o ho' => ?_, fun off h8 hlt hbit => ?_⟩
    · rw [hk1 o ho', hk2 o ho', hkey o ho']
    · rw [hd1 off h8 hlt, hd2 off h8 hlt, hsh.1.2]
      by_cases hlt' : off - 8 < (A acct).len
      · simp only [hlt', ↓reduceIte]
        exact (Classical.byContradiction fun hne =>
          hd acct mask hmem off h8 hlt hne (words_disjoint_at hdisj hbit)).symm
      · simp only [hlt', ↓reduceIte]

/-! ## Bit-mask covering and value congruence -/

theorem mask_subset_bit {m q b : UInt64} (hsub : (m &&& ~~~q) = 0) (hb : (m &&& b) ≠ 0) : (q &&& b) ≠ 0 := by
  intro hqb
  apply hb
  refine UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  have h1 := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) hsub
  have h2 := congrArg (fun x : UInt64 => x.toBitVec.getLsbD i) hqb
  have hnot : (~~~q).toBitVec = ~~~q.toBitVec := rfl
  simp only [UInt64.toBitVec_and, hnot, UInt64.toBitVec_zero,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h1 h2 ⊢
  cases hm : m.toBitVec.getLsbD i <;> cases hq : q.toBitVec.getLsbD i <;> cases hbi : b.toBitVec.getLsbD i <;> simp_all

theorem readM_congr {M₁ M₂ : Mem} {a : Nat} {w : MemWidth}
    (h : ∀ i, i < w.bytes.toNat → M₁ (a + i) = M₂ (a + i)) :
    readM M₁ a w = readM M₂ a w :=
  WordIs.eq (WordIs.trans_bytes (readM_is M₁ a w) fun i hi => h i hi) (readM_is M₂ a w)

/-! ### Read sets -/

/-- The set reads a chunk of the data of `acct` that `b` names. -/
def ReadsChunk (R : ReadSet) (acct : Nat) (b : UInt64) : Prop := ∃ r ∈ R, r.1 = acct ∧ (r.2 &&& b) ≠ 0
/-- The set reads the pubkey of `acct`. -/
def ReadsKey (R : ReadSet) (acct : Nat) : Prop := ∃ r ∈ R, r.1 = acct

theorem maskCovered_iff {accts : List (Nat × UInt64)} {a : Nat} {m : UInt64} :
    maskCovered accts a m = true ↔ ∃ q ∈ accts, q.1 = a ∧ (m &&& ~~~q.2) = 0 := by
  simp only [maskCovered, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem addRead_chunk (r : Nat × UInt64) (acct : Nat) (b : UInt64) :
    ∀ A : ReadSet, ReadsChunk (addRead r A) acct b ↔ ReadsChunk A acct b ∨ (r.1 = acct ∧ (r.2 &&& b) ≠ 0)
  | [] => by simp [addRead, ReadsChunk]
  | q :: l => by
    have ih := addRead_chunk r acct b l
    unfold addRead
    split
    · rename_i e
      simp only [ReadsChunk, List.mem_cons, exists_eq_or_imp, or_and_ne, e]
      grind
    · simp only [ReadsChunk, List.mem_cons, exists_eq_or_imp] at ih ⊢
      rw [ih, or_assoc]

theorem addRead_key (r : Nat × UInt64) (acct : Nat) :
    ∀ A : ReadSet, ReadsKey (addRead r A) acct ↔ ReadsKey A acct ∨ r.1 = acct
  | [] => by simp [addRead, ReadsKey]
  | q :: l => by
    have ih := addRead_key r acct l
    unfold addRead
    split
    · rename_i e
      simp only [ReadsKey, List.mem_cons, exists_eq_or_imp, e]
      grind
    · simp only [ReadsKey, List.mem_cons, exists_eq_or_imp] at ih ⊢
      rw [ih, or_assoc]

/-- **The union reads the chunks that one of the two sets reads**, and no others ... -/
theorem unionReads_chunk (acct : Nat) (b : UInt64) :
    ∀ B A : ReadSet, ReadsChunk (unionReads A B) acct b ↔ ReadsChunk A acct b ∨ ReadsChunk B acct b
  | [], A => by simp [unionReads, ReadsChunk]
  | r :: B, A => by
    have hB : ReadsChunk (r :: B) acct b ↔ (r.1 = acct ∧ (r.2 &&& b) ≠ 0) ∨ ReadsChunk B acct b := by
      simp only [ReadsChunk, List.mem_cons, exists_eq_or_imp]
    unfold unionReads
    rw [unionReads_chunk acct b B, hB, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    split
    · rename_i h
      obtain ⟨q, hq, e, hs⟩ := maskCovered_iff.mp h
      exact ⟨.inl, fun h => h.elim id fun ⟨h1, h2⟩ => ⟨q, hq, e.trans h1, mask_subset_bit hs h2⟩⟩
    · exact addRead_chunk r acct b A

/-- ... and the pubkeys that one of them reads. -/
theorem unionReads_key (acct : Nat) :
    ∀ B A : ReadSet, ReadsKey (unionReads A B) acct ↔ ReadsKey A acct ∨ ReadsKey B acct
  | [], A => by simp [unionReads, ReadsKey]
  | r :: B, A => by
    have hB : ReadsKey (r :: B) acct ↔ r.1 = acct ∨ ReadsKey B acct := by
      simp only [ReadsKey, List.mem_cons, exists_eq_or_imp]
    unfold unionReads
    rw [unionReads_key acct B, hB, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    split
    · rename_i h
      obtain ⟨q, hq, e, _⟩ := maskCovered_iff.mp h
      exact ⟨.inl, fun h => h.elim id fun h1 => ⟨q, hq, e.trans h1⟩⟩
    · exact addRead_key r acct A

/-- The memories agree on all that the set reads. -/
def AgreeOn (R : ReadSet) (M₁ M₂ : Mem) : Prop :=
  (∀ acct, ReadsKey R acct → ∀ o, o < 32 → M₁ (126 * 2 ^ 24 + 32 * acct + o) = M₂ (126 * 2 ^ 24 + 32 * acct + o)) ∧
  (∀ acct off, 8 ≤ off → off < 2 ^ 24 → ReadsChunk R acct (wordBit off) → M₁ (acct * 2 ^ 24 + off) = M₂ (acct * 2 ^ 24 + off))

theorem agreeOn_union {A B : ReadSet} {M₁ M₂ : Mem} : AgreeOn (unionReads A B) M₁ M₂ ↔ AgreeOn A M₁ M₂ ∧ AgreeOn B M₁ M₂ := by
  simp only [AgreeOn, unionReads_chunk, unionReads_key]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun a h => h1 a (.inl h), fun a o h h' hr => h2 a o h h' (.inl hr)⟩,
      ⟨fun a h => h1 a (.inr h), fun a o h h' hr => h2 a o h h' (.inr hr)⟩⟩
  · rintro ⟨⟨a1, a2⟩, b1, b2⟩
    exact ⟨fun a h => h.elim (a1 a) (b1 a), fun a o h h' hr => hr.elim (a2 a o h h') (b2 a o h h')⟩

/-- Stamps that agree on `accts` agree on every set that `accts` covers. -/
theorem StampsAgree.on {accts : List (Nat × UInt64)} {M₁ M₂ : Mem} (hSt : StampsAgree accts M₁ M₂) {R : ReadSet}
    (hcov : ∀ r ∈ R, maskCovered accts r.1 r.2 = true) : AgreeOn R M₁ M₂ := by
  constructor
  · rintro acct ⟨r, hr, rfl⟩
    obtain ⟨⟨_, m⟩, hq, rfl, _⟩ := maskCovered_iff.mp (hcov r hr)
    exact (hSt _ m hq).1
  · rintro acct off h8 hlt ⟨r, hr, rfl, hb⟩
    obtain ⟨⟨_, m⟩, hq, rfl, hs⟩ := maskCovered_iff.mp (hcov r hr)
    exact (hSt _ m hq).2 off h8 hlt (mask_subset_bit hs hb)

/-! ### Values of the graph -/

section
variable {Ps : Array Prog} {D : Dag} {M₁ M₂ : Mem} {T₁ T₂ : Nat → UInt64}

/-- The entries of the table are right about the first `R.size` nodes: a value is the same on memories that agree on its reads. -/
def TableOk (D : Dag) (M₁ M₂ : Mem) (T₁ T₂ : Nat → UInt64) (R : ReadTable) : Prop :=
  ∀ i rs, R.getD i none = some rs → AgreeOn rs M₁ M₂ → T₁ (D.nc + i) = T₂ (D.nc + i)

theorem valReads_eq {R : ReadTable} (hV₁ : Values Ps D M₁ T₁) (hV₂ : Values Ps D M₂ T₂) (hR : TableOk D M₁ M₂ T₁ T₂ R)
    {v : Nat} {rs : ReadSet} (h : valReads D.nc R v = some rs) (hA : AgreeOn rs M₁ M₂) : T₁ v = T₂ v := by
  unfold valReads at h
  split at h
  · rename_i hv
    rw [hV₁.const v hv, hV₂.const v hv]
  · have e := hR (v - D.nc) rs h hA
    rwa [show D.nc + (v - D.nc) = v by omega] at e

theorem valsReads_eq {R : ReadTable} (hV₁ : Values Ps D M₁ T₁) (hV₂ : Values Ps D M₂ T₂) (hR : TableOk D M₁ M₂ T₁ T₂ R) :
    ∀ (l : List Nat) (acc rs : ReadSet), valsReads D.nc R l acc = some rs → AgreeOn rs M₁ M₂ →
      AgreeOn acc M₁ M₂ ∧ ∀ x ∈ l, T₁ x = T₂ x
  | [], acc, rs, h, hA => by cases h; exact ⟨hA, fun _ hx => absurd hx List.not_mem_nil⟩
  | x :: l, acc, rs, h, hA => by
    unfold valsReads at h
    split at h
    · rename_i r hr
      obtain ⟨h1, h2⟩ := valsReads_eq hV₁ hV₂ hR l _ rs h hA
      obtain ⟨h3, h4⟩ := agreeOn_union.mp h1
      refine ⟨h3, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact valReads_eq hV₁ hV₂ hR hr h4
      · exact h2 y hy
    · cases h

theorem ndPureReads_eq {R : ReadTable} (hV₁ : Values Ps D M₁ T₁) (hV₂ : Values Ps D M₂ T₂) (hR : TableOk D M₁ M₂ T₁ T₂ R)
    {i : Nat} (hi : i < D.nds.size) {rs : ReadSet} (h : ndPureReads D.nc R D.nds[i] = some rs) (hA : AgreeOn rs M₁ M₂) :
    T₁ (D.nc + i) = T₂ (D.nc + i) := by
  rw [hV₁.node i hi, hV₂.node i hi, getElem!_pos D.nds i hi]
  cases hn : D.nds[i] with
  | op o =>
    rw [hn] at h
    cases o with
    | load w a =>
      dsimp only [ndPureReads] at h
      simp only [ndVal, opVal]
      refine readM_congr fun i hi => ?_
      split at h
      · cases h
        have haddr : a + i = a / 2 ^ 24 * 2 ^ 24 + (a % 2 ^ 24 + i) := by omega
        rw [haddr]
        exact hA.2 _ _ (by omega) (by omega) ⟨_, List.mem_singleton.mpr rfl, rfl,
          wordMask_covers hi⟩
      · split at h
        · rename_i hkey
          cases h
          obtain ⟨hslot, _, _, h32⟩ := hkey
          have haddr : a + i = 126 * 2 ^ 24 + 32 * (a % 2 ^ 24 / 32) + (a % 2 ^ 24 % 32 + i) := by omega
          rw [haddr]
          exact hA.1 _ ⟨_, List.mem_singleton.mpr rfl, rfl⟩ _ (by omega)
        · cases h
    | bin op a b =>
      dsimp only [ndPureReads] at h
      split at h
      · rename_i ra rb ha hb
        cases h
        obtain ⟨h1, h2⟩ := agreeOn_union.mp hA
        simp only [ndVal, opVal, valReads_eq hV₁ hV₂ hR ha h1, valReads_eq hV₁ hV₂ hR hb h2]
      · cases h
    | un op a => simp only [ndVal, opVal, valReads_eq hV₁ hV₂ hR h hA]
    | _ => cases h
  | sumeq A B =>
    rw [hn] at h
    dsimp only [ndPureReads] at h
    split at h
    · rename_i ra ha
      obtain ⟨h1, h2⟩ := valsReads_eq hV₁ hV₂ hR B ra rs h hA
      have h3 := (valsReads_eq hV₁ hV₂ hR A [] ra ha h1).2
      simp only [ndVal, total_congr h3, total_congr h2]
    · cases h
  | call _ | res _ _ | ro _ _ _ => rw [hn] at h; cases h

/-- **Every pure value of the graph is the same on memories that agree on what the table says it reads.** -/
theorem pureReads_ok (hV₁ : Values Ps D M₁ T₁) (hV₂ : Values Ps D M₂ T₂) : TableOk D M₁ M₂ T₁ T₂ (pureReads D) := by
  unfold pureReads
  refine (Array.foldl_induction (motive := fun i (R : ReadTable) => R.size = i ∧ TableOk D M₁ M₂ T₁ T₂ R)
    ⟨by simp, fun i rs h => by simp at h⟩ ?_).2
  rintro ⟨i, hi⟩ R ⟨hs, hR⟩
  refine ⟨by simp [hs], fun j rs h hA => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at h
  split at h
  · rename_i e
    have e : j = i := e.trans hs
    subst e
    exact ndPureReads_eq hV₁ hV₂ hR hi h hA
  · exact hR j rs (by simpa only [Array.getD_eq_getD_getElem?] using h) hA

/-- Every pure value evaluates identically on memories that agree on its covered stamped chunks. -/
theorem pureReads_eq_of_stamps {accts : List (Nat × UInt64)}
    (hV₁ : Values Ps D M₁ T₁) (hV₂ : Values Ps D M₂ T₂) (hSt : StampsAgree accts M₁ M₂)
    {v : Nat} {rs : ReadSet} (h : valReads D.nc (pureReads D) v = some rs)
    (hcov : ∀ r ∈ rs, maskCovered accts r.1 r.2 = true) : T₁ v = T₂ v :=
  valReads_eq hV₁ hV₂ (pureReads_ok hV₁ hV₂) h (hSt.on hcov)

end

/-- Every covered pure fact transfers verbatim between stamp-agreeing memories `M₁, M₂`. -/
theorem pureFact_transfer {Ps : Array Prog} {D : Dag} {M₁ M₂ : Mem} {T₁ T₂ : Nat → UInt64}
    {assumed : List Fact} {accts : List (Nat × UInt64)}
    (hV₁ : Values Ps D M₁ T₁) (hV₂ : Values Ps D M₂ T₂)
    (hCov : assumedCovered D assumed accts = true) (hSt : StampsAgree accts M₁ M₂)
    {f : Fact} (hf : f ∈ assumed) : f.Holds Ps D T₁ ↔ f.Holds Ps D T₂ := by
  unfold assumedCovered at hCov
  dsimp only at hCov
  rw [List.all_eq_true] at hCov
  have hfc := hCov f hf
  split at hfc
  · rename_i rs hrs
    rw [List.all_eq_true] at hfc
    cases f with
    | cond a pol => simp only [Fact.Holds, pureReads_eq_of_stamps hV₁ hV₂ hSt hrs hfc]
    | within a b c =>
      have h := (valsReads_eq hV₁ hV₂ (pureReads_ok hV₁ hV₂) [a, b, c] [] rs hrs (hSt.on hfc)).2
      simp only [Fact.Holds, h a (by simp), h b (by simp), h c (by simp)]
    | called _ | inData _ => cases hrs
  · cases hfc

/-! ## Checked code assuming pre-verified pure facts -/

section
variable {Ps : Array Prog} {D : Dag} {paths : Array Path} {Q : VerifiedProgram} {C : PathCode}
  {assumed : List Fact} {M : Mem} {sys : SyscallHandler}

/-- Both entries use the very same table of DAG values on the current memory.
    A successful stamped walk will tell us which tests in the full walk pass. -/
private theorem start_walk (T : Nat → UInt64)
    (hc : codeOkAssuming Ps Q D paths C assumed = true)
    {m : Nat} {s sF : VmState} (h : Set Ps Q C M s) (hrun : runFuel Q sys m s = .halt .ok sF) :
    ∃ l m' t, walk Ps Q D C C.acts (Q.entryPc + 2 * C.nest) C.start assumed = some l ∧
      l.all (endOk D paths C) = true ∧ Sound Ps Q C ⟨C.base, s.mem, t.frames⟩ ∧
      t.pc = Q.entryPc + 2 * C.nest ∧ Holds ⟨C.base, s.mem, t.frames⟩ M T C.start t ∧
      Ends Q sys m' t sF := by
  simp only [codeOkAssuming, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.all_eq_true_iff_forall_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2, c3, c4, c5, -⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩ := hc
  split at c11
  · cases c11
  rename_i l hw
  have hb : C.base = 4096 * C.nest := rfl
  obtain ⟨m', t, e1, g2, g3, g4, g5, g6⟩ :=
    nest_goes c2 c6 c7 C.nest Q.entryPc s m sF 0 c8 h.pc h.sane (by rw [h.r10]; rfl) (by omega)
      (by rw [h.frames]; intro f hf; simp at hf) hrun
  have hl : stackLen = 262144 := by unfold stackLen; rfl
  have hS : Sound Ps Q C ⟨C.base, s.mem, t.frames⟩ :=
    { ver := c2, gap := c6, fsz := c7, fail := c9, base := ⟨rfl, by show C.base ≤ _; omega⟩,
      cw := ⟨c4, c5⟩, copy := c10, rets := g5, data := h.data, m0 := ⟨h.sane.base, h.sane.size⟩ }
  have hH : Holds ⟨C.base, s.mem, t.frames⟩ M T C.start t :=
    { sane := g3, room := by show C.base + 8192 ≤ stackLen; omega, sregs := by simp [PathCode.start]
      regs := fun r x hx => by
        simp only [SSt.reg, PathCode.start, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hx
        split at hx <;> simp_all
      r10 := by rw [g4]; unfold Ground.fp; rw [Nat.zero_add, hb]
      frames := rfl
      frame := fun j x hx => by have := start_word (T := T) h.loaded hx; unfold stk; rw [g6]; exact this
      cells := fun e he => absurd he List.not_mem_nil
      rest := by rw [g6] }
  exact ⟨l, m', t, hw, c11, hS, g2, hH, e1⟩

private theorem checked_end {T : Nat → UInt64} (hV : Values Ps D M T)
    (hc : codeOkAssuming Ps Q D paths C assumed = true)
    (hD : C.acts.derives = true → Derives sys) {m : Nat} {s sF : VmState} (h : Set Ps Q C M s)
    (hAss : ∀ f ∈ assumed, f.Holds Ps D T)
    (hrun : runFuel Q sys m s = .halt .ok sF) (h0 : sF.getReg 0 ≠ 0) :
    ∃ l e fr, walk Ps Q D C C.acts (Q.entryPc + 2 * C.nest) C.start assumed = some l ∧
      e ∈ l ∧ endOk D paths C e = true ∧ sF.getReg 0 = (e.1 + 1).toUInt64 ∧
      Left ⟨C.base, s.mem, fr⟩ M T e.2.1 (stk sF) ∧ ∀ f ∈ e.2.2, f.Holds Ps D T := by
  obtain ⟨l, m', t, hw, hall, hS, g2, hH, e1⟩ := start_walk T hc h hrun
  rcases walk_sound hS hV h.mapped _ hD _ _ _ _ hw m' t sF g2 hH hAss e1 with r | ⟨e, q1, q2, q3, q4⟩
  · exact absurd r h0
  exact ⟨l, e, t.frames, hw, q1, List.all_eq_true.mp hall e q1, q2, q3, q4⟩

private theorem table_of_check (hc : codeOkAssuming Ps Q D paths C assumed = true) (M : Mem) :
    ∃ T, Values Ps D M T := by
  simp only [codeOkAssuming, Bool.and_eq_true] at hc
  exact exists_values hc.1.1.1.1.1.1.1 Ps M

/-- **A run of stamped code** whose assumed facts hold on `M` behaves identically to `code_run`:
    when it ends well with `r0 = 1 + n`, tape `n` evaluates to the stores and units in the frame. -/
theorem code_run_assuming (hc : codeOkAssuming Ps Q D paths C assumed = true)
    (hD : C.acts.derives = true → Derives sys) {m : Nat} {s sF : VmState} (h : Set Ps Q C M s)
    (hAss : ∀ T, Values Ps D M T → ∀ f ∈ assumed, f.Holds Ps D T)
    (hrun : runFuel Q sys m s = .halt .ok sF) (h0 : sF.getReg 0 ≠ 0) :
    ∃ n, n < paths.size ∧ sF.getReg 0 = (n + 1).toUInt64 ∧
      ∃ fin, trun Ps paths[n]!.t M paths[n]!.t.ops.toList { vals := paths[n]!.t.consts } = some fin ∧
        fin.stores = C.leaves[n]!.writes (stk sF) C.base ∧
        fin.units = C.leaves[n]!.units.read (stk sF) C.base ∧
        ∀ q ∈ C.leaves[n]!.rets, q.2.read (stk sF) C.base = fin.vals.getD q.1 0 := by
  obtain ⟨T, hV⟩ := table_of_check hc M
  obtain ⟨_, e, fr, _, _, he, q2, q3, q4⟩ := checked_end hV hc hD h (hAss T hV) hrun h0
  unfold endOk at he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := he
  obtain ⟨fin, f1, f2, f3, f4⟩ := leaf_run hV q4 p3
  refine ⟨e.1, p1, q2, fin, f1, ?_, ?_, fun q hq => ?_⟩
  · rw [f3]; exact (putsOk_sound (G := ⟨C.base, s.mem, fr⟩) hV q3 _ _ p4).symm
  · split at p5
    · rename_i u hu
      rw [f4, unitsOn_at _ _ u 0 hu (fun a ha => by cases ha)]
      exact (srcOk_sound (G := ⟨C.base, s.mem, fr⟩) hV q3 p5).symm
    · cases p5
  · obtain ⟨r1, r2⟩ := p6 q hq
    rw [f2 _ r1]; exact srcOk_sound (G := ⟨C.base, s.mem, fr⟩) hV q3 r2

theorem code_sound_assuming (hc : codeOkAssuming Ps Q D paths C assumed = true)
    (hD : C.acts.derives = true → Derives sys) {m : Nat} {s sF : VmState} (h : Set Ps Q C M s)
    (hAss : ∀ T, Values Ps D M T → ∀ f ∈ assumed, f.Holds Ps D T)
    (hrun : runFuel Q sys m s = .halt .ok sF) (h0 : sF.getReg 0 ≠ 0) :
    ∃ n, n < paths.size ∧ sF.getReg 0 = (n + 1).toUInt64 ∧
      evalTape Ps paths[n]!.t M = some (applyStores M (C.leaves[n]!.writes (stk sF) C.base), C.leaves[n]!.units.read (stk sF) C.base) := by
  obtain ⟨n, h1, h2, fin, f1, f2, f3, -⟩ := code_run_assuming hc hD h hAss hrun h0
  exact ⟨n, h1, h2, by unfold evalTape; rw [f1, Option.map_some, f2, f3]⟩

/-- Any successful full-entry run (`r0 ≠ 0`) on `M` witnesses every dominating fact in `assumed`. -/
theorem fullDominates_sound (hc : codeOk Ps Q D paths C = true)
    (hdom : fullDominates Ps Q D C assumed = true)
    (hD : C.acts.derives = true → Derives sys) {m : Nat} {s sF : VmState} (h : Set Ps Q C M s)
    (hrun : runFuel Q sys m s = .halt .ok sF) (h0 : sF.getReg 0 ≠ 0) :
    ∃ T, Values Ps D M T ∧ ∀ f ∈ assumed, f.Holds Ps D T := by
  have hc' : codeOkAssuming Ps Q D paths C [] = true := hc
  obtain ⟨T, hV⟩ := table_of_check hc' M
  obtain ⟨l, e, _, hw, hm, _, _, _, hfs⟩ :=
    checked_end hV hc' hD h (fun _ hf => nomatch hf) hrun h0
  simp only [fullDominates, hw, List.all_eq_true] at hdom
  exact ⟨T, hV, fun f hf => hfs f (by simpa using hdom e hm f hf)⟩

/-- **End-to-end dual-entry stamp soundness**:
    If the full entrypoint `Q_full` previously succeeded (`r0 ≠ 0`) on `M_seen`, the current memory
    `M_cur` agrees with `M_seen` on the stamped accounts (`StampsAgree`, established from
    `VersionGuardMemo.guardMemoOk` via `stampsAgree_of_versionGuardMemo`), and the stamped entrypoint
    `Q_st` ends well on `M_cur` with `r0 = 1 + n`, then applying the stores in `C_st`'s frame
    yields exactly the post-memory and unit count of tape `n` on `M_cur`. -/
theorem stampedEntry_sound
    {Q_full Q_st : VerifiedProgram} {C_full C_st : PathCode}
    {accts : List (Nat × UInt64)} {M_seen M_cur : Mem} {sys₁ sys₂ : SyscallHandler}
    {m₁ m₂ : Nat} {s₁ sF₁ s₂ sF₂ : VmState}
    (hc_full : codeOk Ps Q_full D paths C_full = true)
    (hc_st : codeOkAssuming Ps Q_st D paths C_st assumed = true)
    (hdom : fullDominates Ps Q_full D C_full assumed = true)
    (hcov : assumedCovered D assumed accts = true)
    (hSt : StampsAgree accts M_seen M_cur)
    (hD₁ : C_full.acts.derives = true → Derives sys₁)
    (hSet₁ : Set Ps Q_full C_full M_seen s₁)
    (hrun₁ : runFuel Q_full sys₁ m₁ s₁ = .halt .ok sF₁) (h0₁ : sF₁.getReg 0 ≠ 0)
    (hD₂ : C_st.acts.derives = true → Derives sys₂)
    (hSet₂ : Set Ps Q_st C_st M_cur s₂)
    (hrun₂ : runFuel Q_st sys₂ m₂ s₂ = .halt .ok sF₂) (h0₂ : sF₂.getReg 0 ≠ 0) :
    ∃ n, n < paths.size ∧ sF₂.getReg 0 = (n + 1).toUInt64 ∧
      evalTape Ps paths[n]!.t M_cur = some (applyStores M_cur (C_st.leaves[n]!.writes (stk sF₂) C_st.base), C_st.leaves[n]!.units.read (stk sF₂) C_st.base) := by
  obtain ⟨T_seen, hV_seen, hAss_seen⟩ :=
    fullDominates_sound hc_full hdom hD₁ hSet₁ hrun₁ h0₁
  exact code_sound_assuming hc_st hD₂ hSet₂ (fun T_cur hV_cur f hf =>
    (pureFact_transfer hV_seen hV_cur hcov hSt hf).mp (hAss_seen f hf)) hrun₂ h0₂

/-! ## Linking two selections

A stamped end carries a list of proved facts, including its fork decisions.
Replay just the *control* of the full certificate against each such list. A
test needs a proof, a fork needs its polarity, and the stop must name the
stamped leaf. A copied call or derivation may itself return a miss, so only
the variant for two known hits permits them on the route being replayed. -/

def Act.covered (facts : List Fact) (allowCalls : Bool) : Act → Bool
  | .test f => facts.contains f
  | .call .. | .derive .. => allowCalls
  | _ => true

def Acts.selects (facts : List Fact) (allowCalls : Bool) (leaf : Nat) : Acts → Bool
  | .stop n => n == leaf
  | .seq a k => a.covered facts allowCalls && k.selects facts allowCalls leaf
  | .fork a pol go jump =>
    if facts.contains (.cond a pol) then go.selects facts allowCalls leaf
    else facts.contains (.cond a (!pol)) && jump.selects facts allowCalls leaf

/-- A static check of two certificates. It reads neither run nor register file. -/
def pairedSelection (Ps : Array Prog) (Q_st : VerifiedProgram) (D : Dag)
    (C_full C_st : PathCode) (assumed : List Fact) (allowCalls : Bool := false) : Bool :=
  match walk Ps Q_st D C_st C_st.acts (Q_st.entryPc + 2 * C_st.nest) C_st.start assumed with
  | none => false
  | some l => l.all fun e => C_full.acts.selects e.2.2 allowCalls e.1

section
variable {G : Ground} {T : Nat → UInt64} {σ σ' : SSt} {s : VmState}
  {facts : List Fact} {allowCalls : Bool}

/-- Converse of `tests_sound`. A known fact rules out the branch to the miss exit. -/
private theorem test_passes (hV : Values Ps D M T) {f : Fact} {c : JmpCond} {x y : Sx}
    (h : tests Ps D f c x y = true) (hf : f.Holds Ps D T) :
    evalJcc64 c (x.eval M T) (y.eval M T) = false := by
  unfold tests at h
  split at h
  · rename_i a pol
    have := testsCond_sound hV h rfl
    change (T a != 0) = pol at hf
    rw [hf] at this
    cases pol <;> simpa using this.symm
  · rename_i a b z
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hz⟩, h⟩ := h
    change T a - T b ≤ T z at hf
    have hx : x.eval M T = T a - T b := by
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · rename_i imm p q
          rw [Bool.and_eq_true] at h
          simp only [Sx.eval, isRef_sound hV h.1, isRef_sound hV h.2]; cases imm <;> rfl
        · cases h
      · rw [Bool.and_eq_true] at h
        rw [isRef_sound hV h.1, ← isRef_sound hV h.2]; simp [Sx.eval]
    rw [hx, isRef_sound hV hz]
    simp [evalJcc64, UInt64.not_lt.mpr hf]
  · rename_i i
    obtain ⟨w, a, p, P, v, hi, hP, hd⟩ := hf
    rw [hi] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, hP] at h
    obtain ⟨hok, ⟨rfl, hx⟩, _, rfl⟩ := h
    change (if dataBase P ≤ T a ∧ (T a - dataBase P).toNat + w.bytes.toNat ≤ P.ro.size then
      some (readInput P.ro w (T a - dataBase P).toNat) else none) = some v at hd
    split at hd
    · rename_i hbound
      have hsz := (dataOk_get hok hP).2.1
      rw [isLess_sound hV hx]
      change decide (T a - dataBase P > (P.ro.size - w.bytes.toNat).toUInt64) = false
      rw [decide_eq_false_iff_not, gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le, small_word (by omega)]
      omega
    · cases hd
  · cases h

/-- A covered action can continue on the route. In particular its test does
    not give up, even when we do not yet know the full run's return value. -/
private theorem covered_step (hS : Sound Ps Q C G) {a : Act} (hD : a.derives = true → Derives sys)
    (hV : Values Ps D M T) (hW : Mapped Q.cfg (world Ps M) G.m0)
    (h : Holds G M T σ s) {fs fs' : List Fact} (hf : ∀ f ∈ fs, f.Holds Ps D T) {pc' : Nat}
    (hc : actStep Ps Q D C s.pc σ fs a = some (pc', σ', fs')) {m : Nat} {sF : VmState}
    (he : Ends Q sys m s sF) (known : ∀ f ∈ facts, f.Holds Ps D T)
    (cov : a.covered facts allowCalls = true) (hit : allowCalls = true → sF.getReg 0 ≠ 0) :
    ∃ m' t, m' ≤ m ∧ Ends Q sys m' t sF ∧ t.pc = pc' ∧ Holds G M T σ' t ∧ ∀ f ∈ fs', f.Holds Ps D T := by
  by_cases ha : allowCalls = true
  · exact (actStep_sound hS hD hV hW h hf hc he).resolve_left (hit ha)
  obtain ⟨hb, hb2⟩ := hS.base
  cases a with
  | step =>
    simp only [actStep] at hc
    split at hc
    · rename_i i hi
      rw [Option.map_eq_some_iff] at hc
      obtain ⟨τ, hτ, e⟩ := hc
      cases e
      rw [hb] at hτ
      obtain ⟨m', t, rfl, ⟨g1, g2⟩, e1⟩ := he.goes (sstep_sound hS.ver hS.gap h hi hτ)
      exact ⟨m', t, by omega, e1, g2, g1, hf⟩
    · cases hc
  | bind r i =>
    simp only [actStep] at hc
    split at hc
    · rename_i x hx
      split at hc
      · rename_i hh
        obtain ⟨h1, h2, h3, h4⟩ := hh
        cases hc
        refine ⟨m, s, Nat.le_refl _, he, rfl, h.rename h2 fun y hy => ?_, hf⟩
        cases hy
        rw [h.regs r x hx]
        show _ = T (D.nc + i)
        rw [hV.node i h1]
        exact isNd_sound hV (fun k j hj => by rw [hj] at h4; exact hf _ (by simpa [wasCalled] using h4)) h3
      · cases hc
    · cases hc
  | test f =>
    simp only [actStep] at hc
    split at hc
    · rename_i q hq
      split at hc
      · rename_i c x y to hj
        split at hc
        · rename_i hh
          obtain ⟨rfl, ht⟩ := hh
          cases hc
          obtain ⟨m', t, rfl, ⟨g1, g2⟩, e1⟩ := he.goes (jump_goes h hq hj)
          have holds := known f (by simpa [Act.covered] using cov)
          rw [test_passes hV ht holds, ite_eq_right (by decide)] at g2
          exact ⟨m', t, by omega, e1, g2, g1, fun g hg =>
            (List.mem_cons.mp hg).elim (fun e => e.symm ▸ holds) (hf g)⟩
        · cases hc
      · cases hc
    · cases hc
  | far i =>
    simp only [actStep] at hc
    split at hc
    · rename_i w d r off hi
      split at hc
      · rename_i x hx
        split at hc
        · rename_i hh
          obtain ⟨h1, h2, h3, h4⟩ := hh
          cases hc
          obtain ⟨g1, g2⟩ := farOk_sound hV hf hW h1 h3
          obtain ⟨m', t, rfl, ⟨v, hv, rfl⟩, e1⟩ := he.goes (goes_ldx (P := fun t => ∃ v, s.mem.loadWithCfg Q.cfg w (s.getReg r + offU off) = some v ∧ t = wrote s d v (s.pc + 1)) hi fun v hv => ⟨v, hv, rfl⟩)
          refine ⟨m', _, by omega, e1, rfl, h.put h2 ?_, hf⟩
          show v = T (D.nc + i)
          rw [h.regs r x hx, far_offset h4] at hv
          exact g2 v (by rw [load_far h hS.gap g1 hS.m0]; exact hv)
        · cases hc
      · cases hc
    · cases hc
  | call | derive => exact absurd cov ha

private theorem select_sound (hS : Sound Ps Q C G) (hV : Values Ps D M T)
    (hW : Mapped Q.cfg (world Ps M) G.m0) (known : ∀ f ∈ facts, f.Holds Ps D T)
    {leaf : Nat} {sF : VmState} (hit : allowCalls = true → sF.getReg 0 ≠ 0)
    (as : Acts) (hD : as.derives = true → Derives sys) (sel : as.selects facts allowCalls leaf = true)
    {pc : Nat} {σ : SSt} {fs : List Fact} {l : List End}
    (hw : walk Ps Q D C as pc σ fs = some l) {m : Nat} {s : VmState}
    (hpc : s.pc = pc) (h : Holds G M T σ s) (hf : ∀ f ∈ fs, f.Holds Ps D T)
    (he : Ends Q sys m s sF) : sF.getReg 0 = (leaf + 1).toUInt64 := by
  induction as generalizing pc σ fs l m s with
  | stop n =>
    simp only [Acts.selects, beq_iff_eq] at sel
    subst n
    simp only [walk] at hw
    split at hw
    · rename_i hh
      exact (ends_with hS hh.2 h.sane hpc h.frames he).1.trans (small_imm hh.1)
    · cases hw
  | seq a k ih =>
    subst pc
    simp only [Acts.selects, Bool.and_eq_true] at sel
    simp only [walk] at hw
    split at hw
    · rename_i pc' σ' fs' hstep
      obtain ⟨_, _, _, er, ep, eh, ef⟩ := covered_step hS
        (fun e => hD (by simp [Acts.derives, e])) hV hW h hf hstep he known sel.1 hit
      exact ih (fun e => hD (by simp [Acts.derives, e])) sel.2 hw ep eh ef er
    · cases hw
  | fork a pol go jump ih₁ ih₂ =>
    subst pc
    simp only [walk] at hw
    split at hw
    · rename_i q hq
      split at hw
      · rename_i c x y to hj
        split at hw
        · rename_i ht
          split at hw
          · rename_i l₁ l₂ w₁ w₂
            obtain ⟨m', t, _, ⟨g1, g2⟩, e1⟩ := he.goes (jump_goes h hq hj)
            have hc := testsCond_sound hV ht rfl
            simp only [Acts.selects] at sel
            split at sel
            · rename_i ha
              have hv := known (.cond a pol) (by simpa using ha)
              rw [test_passes (f := .cond a pol) hV ht hv, ite_eq_right (by decide)] at g2
              exact ih₁ (fun e => hD (by simp [Acts.derives, e])) sel w₁ g2 g1
                (fun f hmem => (List.mem_cons.mp hmem).elim (fun e => e.symm ▸ hv) (hf f)) e1
            · rw [Bool.and_eq_true] at sel
              have hv := known (.cond a (!pol)) (by simpa using sel.1)
              change (T a != 0) = !pol at hv
              rw [hv] at hc
              have e : evalJcc64 c (x.eval M T) (y.eval M T) = true := by
                cases pol <;> simpa using hc.symm
              rw [e, ite_eq_left rfl] at g2
              exact ih₂ (fun e => hD (by simp [Acts.derives, e])) sel.2 w₂ g2 g1
                (fun f hmem => (List.mem_cons.mp hmem).elim (fun e => e.symm ▸ hv) (hf f)) e1
          · cases hw
        · cases hw
      · cases hw
    · cases hw

end

/-- With `allowCalls = true` a full hit is needed, but the leaf is still derived. -/
theorem stampedEntry_equiv_checked {allowCalls : Bool}
    {Q_full Q_st : VerifiedProgram} {C_full C_st : PathCode}
    {accts : List (Nat × UInt64)} {M_seen M_cur : Mem} {sys₁ sys₂ sys₃ : SyscallHandler}
    {m₁ m₂ m₃ : Nat} {s₁ sF₁ s₂ sF₂ s₃ sF₃ : VmState}
    (hc_full : codeOk Ps Q_full D paths C_full = true)
    (hc_st : codeOkAssuming Ps Q_st D paths C_st assumed = true)
    (hpair : pairedSelection Ps Q_st D C_full C_st assumed allowCalls = true)
    (hdom : fullDominates Ps Q_full D C_full assumed = true)
    (hcov : assumedCovered D assumed accts = true)
    (hSt : StampsAgree accts M_seen M_cur)
    (hD₁ : C_full.acts.derives = true → Derives sys₁)
    (hSet₁ : Set Ps Q_full C_full M_seen s₁)
    (hrun₁ : runFuel Q_full sys₁ m₁ s₁ = .halt .ok sF₁) (h0₁ : sF₁.getReg 0 ≠ 0)
    (hD₂ : C_st.acts.derives = true → Derives sys₂)
    (hSet₂ : Set Ps Q_st C_st M_cur s₂)
    (hrun₂ : runFuel Q_st sys₂ m₂ s₂ = .halt .ok sF₂) (h0₂ : sF₂.getReg 0 ≠ 0)
    (hD₃ : C_full.acts.derives = true → Derives sys₃)
    (hSet₃ : Set Ps Q_full C_full M_cur s₃)
    (hrun₃ : runFuel Q_full sys₃ m₃ s₃ = .halt .ok sF₃)
    (hit : allowCalls = true → sF₃.getReg 0 ≠ 0) :
    sF₃.getReg 0 = sF₂.getReg 0 ∧
    ∃ n, n < paths.size ∧ sF₂.getReg 0 = (n + 1).toUInt64 ∧
      C_st.leaves[n]!.writes (stk sF₂) C_st.base = C_full.leaves[n]!.writes (stk sF₃) C_full.base ∧
      applyStores M_cur (C_st.leaves[n]!.writes (stk sF₂) C_st.base) =
        applyStores M_cur (C_full.leaves[n]!.writes (stk sF₃) C_full.base) ∧
      C_st.leaves[n]!.units.read (stk sF₂) C_st.base =
        C_full.leaves[n]!.units.read (stk sF₃) C_full.base := by
  obtain ⟨U, hu, hf⟩ := fullDominates_sound hc_full hdom hD₁ hSet₁ hrun₁ h0₁
  have hAss := fun T (ht : Values Ps D M_cur T) f (hm : f ∈ assumed) =>
    (pureFact_transfer hu ht hcov hSt hm).mp (hf f hm)
  obtain ⟨T, ht⟩ := table_of_check hc_st M_cur
  obtain ⟨l, e, _, hw, hm, _, he, _, known⟩ :=
    checked_end ht hc_st hD₂ hSet₂ (hAss T ht) hrun₂ h0₂
  simp only [pairedSelection, hw, List.all_eq_true] at hpair
  have hc : codeOkAssuming Ps Q_full D paths C_full [] = true := hc_full
  obtain ⟨_, _, _, hw', _, hS, hp, hH, hend⟩ := start_walk T hc hSet₃ hrun₃
  have pick := select_sound hS ht hSet₃.mapped known hit _ hD₃ (hpair e hm) hw' hp hH
    (fun _ h => nomatch h) hend
  have same := pick.trans he.symm
  obtain ⟨n, hn, en, u, hu, wu, cu, _⟩ := code_run_assuming hc_st hD₂ hSet₂ hAss hrun₂ h0₂
  obtain ⟨j, hj, ej, v, hv, wv, cv, _⟩ :=
    code_run hc_full hD₃ hSet₃ hrun₃ (by rw [same]; exact h0₂)
  have hsz := few_paths hc_full
  have eq : j = n := path_num (by omega) (by omega) (ej.symm.trans (same.trans en))
  subst j
  cases Option.some.inj (hu.symm.trans hv)
  have stores := wu.symm.trans wv
  exact ⟨same, n, hn, en, stores, congrArg (applyStores M_cur) stores, cu.symm.trans cv⟩

/-- A stamped hit forces a full hit at the same leaf on every normal full return.
    Only the static route check links the programs. No full result test is needed. -/
theorem stampedEntry_equiv
    {Q_full Q_st : VerifiedProgram} {C_full C_st : PathCode}
    {accts : List (Nat × UInt64)} {M_seen M_cur : Mem} {sys₁ sys₂ sys₃ : SyscallHandler}
    {m₁ m₂ m₃ : Nat} {s₁ sF₁ s₂ sF₂ s₃ sF₃ : VmState}
    (hc_full : codeOk Ps Q_full D paths C_full = true)
    (hc_st : codeOkAssuming Ps Q_st D paths C_st assumed = true)
    (hpair : pairedSelection Ps Q_st D C_full C_st assumed = true)
    (hdom : fullDominates Ps Q_full D C_full assumed = true)
    (hcov : assumedCovered D assumed accts = true)
    (hSt : StampsAgree accts M_seen M_cur)
    (hD₁ : C_full.acts.derives = true → Derives sys₁)
    (hSet₁ : Set Ps Q_full C_full M_seen s₁)
    (hrun₁ : runFuel Q_full sys₁ m₁ s₁ = .halt .ok sF₁) (h0₁ : sF₁.getReg 0 ≠ 0)
    (hD₂ : C_st.acts.derives = true → Derives sys₂)
    (hSet₂ : Set Ps Q_st C_st M_cur s₂)
    (hrun₂ : runFuel Q_st sys₂ m₂ s₂ = .halt .ok sF₂) (h0₂ : sF₂.getReg 0 ≠ 0)
    (hD₃ : C_full.acts.derives = true → Derives sys₃)
    (hSet₃ : Set Ps Q_full C_full M_cur s₃)
    (hrun₃ : runFuel Q_full sys₃ m₃ s₃ = .halt .ok sF₃) :
    sF₃.getReg 0 = sF₂.getReg 0 ∧
    ∃ n, n < paths.size ∧ sF₂.getReg 0 = (n + 1).toUInt64 ∧
      C_st.leaves[n]!.writes (stk sF₂) C_st.base = C_full.leaves[n]!.writes (stk sF₃) C_full.base ∧
      applyStores M_cur (C_st.leaves[n]!.writes (stk sF₂) C_st.base) =
        applyStores M_cur (C_full.leaves[n]!.writes (stk sF₃) C_full.base) ∧
      C_st.leaves[n]!.units.read (stk sF₂) C_st.base =
        C_full.leaves[n]!.units.read (stk sF₃) C_full.base := by
  exact stampedEntry_equiv_checked hc_full hc_st hpair hdom hcov hSt hD₁ hSet₁ hrun₁ h0₁
    hD₂ hSet₂ hrun₂ h0₂ hD₃ hSet₃ hrun₃ (fun h => by cases h)

end

#trjitt_verify_axioms stampsAgree_of_versionGuardMemo
#trjitt_verify_axioms wordMask_covers
#trjitt_verify_axioms agreeOn_union
#trjitt_verify_axioms pureReads_eq_of_stamps
#trjitt_verify_axioms pureFact_transfer
#trjitt_verify_axioms start_walk
#trjitt_verify_axioms checked_end
#trjitt_verify_axioms table_of_check
#trjitt_verify_axioms test_passes
#trjitt_verify_axioms covered_step
#trjitt_verify_axioms select_sound
#trjitt_verify_axioms stampedEntry_equiv_checked
#trjitt_verify_axioms code_run_assuming
#trjitt_verify_axioms code_sound_assuming
#trjitt_verify_axioms fullDominates_sound
#trjitt_verify_axioms stampedEntry_sound
#trjitt_verify_axioms stampedEntry_equiv

/-! ## Why the pair check is necessary

The full program tests the first data word (offset 8 in account 0) and
returns 1. A stamped program returning 2 instead passes the separate checks
even though the two paths charge different units. The linked check accepts
the guard-free program returning 1 and rejects the one returning 2. -/

namespace SelectionWitness

def dag : Dag := ⟨#[0, 1, 2], #[.op (.load .b8 8)]⟩
def fact : Fact := .cond 3 false
def paths : Array Path :=
  #[⟨⟨#[1], #[.out 0 0], #[], #[]⟩, #[1, 0]⟩, ⟨⟨#[2], #[.out 0 0], #[], #[]⟩, #[2, 0]⟩]

def full : VerifiedProgram :=
  { version := .v0, entryPc := 0, numSlots := 6
    insns := #[some (.ldx .b8 3 10 (-4096)), some (.jcc64Imm .ne 3 2 0),
      some (.alu64Imm .mov 0 1), some .exit, some (.alu64Imm .mov 0 0), some .exit]
    isLeader := #[true, false, true, false, true, false], blocks := #[], pcToBlock := #[] }

def fast (n : Nat) : VerifiedProgram :=
  { full with
    insns := full.insns.set! 2 (some (.alu64Imm .mov 0 (Int32.ofNat (n + 1))))
    entryPc := 2 }

def cert (a : Acts) : PathCode :=
  { inputs := #[(0, 8)], fail := 4, acts := a, leaves := #[⟨[], .lit 1, []⟩, ⟨[], .lit 2, []⟩] }

def original := cert (.seq .step (.seq (.bind 3 0) (.seq (.test fact) (.stop 0))))
def stripped (n : Nat) := cert (.stop n)
def emptyMem : Mem := fun _ => 0
def machine (mem : GuestMem) (pc : Nat) : VmState :=
  { regs := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc, cu := 10, frames := #[], mem }

def init := machine { (default : GuestMem) with stack := ⟨0x200000000, zeroByteArray stackLen, true⟩ }

private theorem ready (a : Acts) (Q : VerifiedProgram) (hg : Q.cfg.enableStackFrameGaps = false) :
    Set #[] Q (cert a) emptyMem (init Q.entryPc) := by
  refine ⟨rfl, ⟨by exact Nat.le_refl 11, rfl, zeroByteArray_size _, rfl⟩, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [cert, Array.mem_def, List.mem_singleton] at hp
    subst p
    have he : stk (init Q.entryPc) = emptyMem := funext fun j => ArenaSlabs.zeroByteArray_get! stackLen j
    rw [he]
    rfl
  · intro w a v ha hl
    have hlen : 0 < w.bytes.toNat := by cases w <;> decide
    have e : (accountsAt + a.toUInt64).toNat = 0x400000000 + a := by
      rw [UInt64.toNat_add, small_word (by omega)]
      change (0x400000000 + a) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have away : ∀ r : MemRegion, r.data.size = 0 ∨
        (r.vaddr = 0x200000000 ∧ r.data.size = stackLen) →
        r.offsetOf (accountsAt + a.toUInt64) w.bytes = none := by
      intro r hr
      unfold MemRegion.offsetOf
      split
      · rename_i h
        simp only [UInt64.toNat_sub_of_le _ _ h, e]
        have : stackLen = 262144 := by unfold stackLen; rfl
        have : (0x200000000 : UInt64).toNat = 0x200000000 := rfl
        rw [ite_eq_right (by
          rcases hr with h | ⟨hv, _⟩
          · omega
          · rw [hv]; omega)]
      · rfl
    let m := (init Q.entryPc).mem
    have h₁ := away m.stack (.inr ⟨rfl, zeroByteArray_size _⟩)
    have h₂ := away m.input (.inl rfl)
    have h₃ := away m.heap (.inl rfl)
    have h₄ := away m.rodata (.inl rfl)
    change m.loadWithCfg _ _ _ = some v at hl
    simp only [GuestMem.loadWithCfg, hg, Bool.not_false, ite_true, GuestMem.load, h₁, h₂, h₃, h₄] at hl
    cases hl
  · intro _ _ he; cases he

private theorem runs_from_stack (mem : GuestMem)
    (hload : mem.loadWithCfg full.cfg .b8 0x200000000 = some 0) :
    runFuel full defaultSyscallHandler 4 (machine mem 0) =
      .halt .ok { (machine mem 0).setReg 0 1 with pc := 3, cu := 6 } := by
  have hs : stepInsn full defaultSyscallHandler (machine mem 0) = .cont { machine mem 1 with cu := 9 } := by
    unfold stepInsn
    rw [ite_eq_right (show ¬ (machine mem 0).cu ≤ 0 from by change ¬ (10 : Int64) ≤ 0; decide),
      ite_eq_right (show ¬ (machine mem 0).pc ≥ full.numSlots from by change ¬ (0 : Nat) ≥ 6; decide),
      show full.insns[(machine mem 0).pc]! = some (.ldx .b8 3 10 (-4096)) from rfl]
    dsimp only
    rw [getReg_cu, show (machine mem 0).getReg 10 = 0x200001000 from rfl,
      show (0x200001000 : UInt64) + Int64.toUInt64 (Int64.ofInt ((-4096 : Int16).toInt)) =
        0x200000000 from by decide +kernel,
      show (machine mem 0).mem = mem from rfl, hload]
    cbv
  rw [runFuel, hs]
  cbv

private theorem full_run :
    runFuel full defaultSyscallHandler 4 (init 0) =
      .halt .ok { (init 0).setReg 0 1 with pc := 3, cu := 6 } := by
  apply runs_from_stack (init 0).mem
  have hoff : (init 0).mem.stack.offsetOf 0x200000000 MemWidth.b8.bytes = some 0 := by
    unfold MemRegion.offsetOf
    rw [show (init 0).mem.stack.data.size = stackLen from zeroByteArray_size _]
    change (if (0x200000000 : UInt64) ≥ 0x200000000 then
      (if 0 + 8 ≤ stackLen then some 0 else none) else none) = some 0
    unfold stackLen
    decide
  rw [Trjitt.Backend.FrameGuest.load_stack rfl hoff]
  change some (readU64LE (zeroByteArray stackLen) 0) = some 0
  simp only [readU64LE, readU32LE, ArenaSlabs.zeroByteArray_get!]
  rfl

/-- The unlinked premises hold for two different nonzero results, even
    with an actual nonempty stamped read and identical memories on all runs. -/
theorem independent_entries :
    codeOk #[] full dag paths original = true ∧
    codeOkAssuming #[] (fast 1) dag paths (stripped 1) [fact] = true ∧
    fullDominates #[] full dag original [fact] = true ∧ assumedCovered dag [fact] [(0, 2)] = true ∧
    StampsAgree [(0, 2)] emptyMem emptyMem ∧
    original.acts.derives = false ∧ (stripped 1).acts.derives = false ∧
    Set #[] full original emptyMem (init 0) ∧ Set #[] (fast 1) (stripped 1) emptyMem (init 2) ∧
    (∃ u v, runFuel full defaultSyscallHandler 4 (init 0) = .halt .ok u ∧
      runFuel (fast 1) defaultSyscallHandler 2 (init 2) = .halt .ok v ∧
      u.getReg 0 = 1 ∧ v.getReg 0 = 2 ∧
      original.leaves[0]!.units.read (stk u) original.base = 1 ∧
      (stripped 1).leaves[1]!.units.read (stk v) (stripped 1).base = 2) ∧
    pairedSelection #[] (fast 1) dag original (stripped 1) [fact] = false ∧
    codeOkAssuming #[] (fast 0) dag paths (stripped 0) [fact] = true ∧
    pairedSelection #[] (fast 0) dag original (stripped 0) [fact] = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, rfl,
    ready original.acts full rfl, ready (.stop 1) (fast 1) rfl,
    ⟨_, { (init 2).setReg 0 2 with pc := 3, cu := 8 }, full_run, rfl, rfl, rfl, rfl, rfl⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

#trjitt_verify_axioms ready
#trjitt_verify_axioms runs_from_stack
#trjitt_verify_axioms full_run
#trjitt_verify_axioms independent_entries

end SelectionWitness

end Trjitt.Decompile.TapeCode
