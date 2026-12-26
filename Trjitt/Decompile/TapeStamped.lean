-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeStampSpec
import Trjitt.Decompile.TapeCompiled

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
5. `stampedEntry_sound` & `stampedEntry_equiv`: end-to-end dual-entry soundness and bit-exact
   post-memory/unit equivalence on stamp hits.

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
  simp only [codeOkAssuming, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.all_eq_true_iff_forall_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2, c3, c4, c5, -⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩ := hc
  obtain ⟨T, hV⟩ := exists_values c1 Ps M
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
  rcases walk_sound hS hV h.mapped _ hD _ _ _ _ hw m' t sF g2 hH (hAss T hV) e1 with r | ⟨e, q1, q2, q3, q4⟩
  · exact absurd r h0
  · rw [List.all_eq_true] at c11
    have := c11 e q1
    unfold endOk at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := this
    obtain ⟨fin, f1, f2, f3, f4⟩ := leaf_run hV q4 p3
    refine ⟨e.1, p1, q2, fin, f1, ?_, ?_, fun q hq => ?_⟩
    · rw [f3]; exact (putsOk_sound (G := ⟨C.base, s.mem, t.frames⟩) hV q3 _ _ p4).symm
    · split at p5
      · rename_i u hu
        rw [f4, unitsOn_at _ _ u 0 hu (fun a ha => by cases ha)]
        exact (srcOk_sound (G := ⟨C.base, s.mem, t.frames⟩) hV q3 p5).symm
      · cases p5
    · obtain ⟨r1, r2⟩ := p6 q hq
      rw [f2 _ r1]; exact srcOk_sound (G := ⟨C.base, s.mem, t.frames⟩) hV q3 r2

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
  simp only [codeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.all_eq_true_iff_forall_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2, c3, c4, c5, -⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩ := hc
  obtain ⟨T, hV⟩ := exists_values c1 Ps M
  unfold fullDominates at hdom
  split at hdom
  · cases hdom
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
  rcases walk_sound hS hV h.mapped _ hD _ _ _ _ hw m' t sF g2 hH (fun _ hf => absurd hf List.not_mem_nil) e1 with r | ⟨e, q1, _, _, q4⟩
  · exact absurd r h0
  · rw [List.all_eq_true] at hdom
    have he := hdom e q1
    rw [List.all_eq_true] at he
    exact ⟨T, hV, fun f hf => q4 f (by simpa using he f hf)⟩

/-- **End-to-end dual-entry stamp soundness**:
    If the full entrypoint `Q_full` previously succeeded (`r0 ≠ 0`) on `M_seen`, the current memory
    `M_cur` agrees with `M_seen` on the stamped accounts (`StampsAgree`, established from
    `VersionGuardMemo.guardMemoOk` via `stampsAgree_of_versionGuardMemo`), and the stamped entrypoint
    `Q_st` ends well on `M_cur` with `r0 = 1 + n`, then tape `n` evaluates on `M_cur` to the exact
    stores and units in `C_st`'s frame. -/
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

/-- **Dual-entry equivalence**: when both `Q_full` and `Q_st` end well on `M_cur` with the same
    leaf `r0 = 1 + n`, both yield the **exact same post-memory `applyStores` and exact same `units`**. -/
theorem stampedEntry_equiv
    {Q_full Q_st : VerifiedProgram} {C_full C_st : PathCode}
    {accts : List (Nat × UInt64)} {M_seen M_cur : Mem} {sys₁ sys₂ sys₃ : SyscallHandler}
    {m₁ m₂ m₃ : Nat} {s₁ sF₁ s₂ sF₂ s₃ sF₃ : VmState}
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
    (hrun₂ : runFuel Q_st sys₂ m₂ s₂ = .halt .ok sF₂) (h0₂ : sF₂.getReg 0 ≠ 0)
    (hD₃ : C_full.acts.derives = true → Derives sys₃)
    (hSet₃ : Set Ps Q_full C_full M_cur s₃)
    (hrun₃ : runFuel Q_full sys₃ m₃ s₃ = .halt .ok sF₃) (hr0 : sF₃.getReg 0 = sF₂.getReg 0) :
    ∃ n, n < paths.size ∧ sF₂.getReg 0 = (n + 1).toUInt64 ∧
      applyStores M_cur (C_st.leaves[n]!.writes (stk sF₂) C_st.base) =
        applyStores M_cur (C_full.leaves[n]!.writes (stk sF₃) C_full.base) ∧
      C_st.leaves[n]!.units.read (stk sF₂) C_st.base =
        C_full.leaves[n]!.units.read (stk sF₃) C_full.base := by
  obtain ⟨n₂, hn₂, he₂, ev₂⟩ :=
    stampedEntry_sound hc_full hc_st hdom hcov hSt hD₁ hSet₁ hrun₁ h0₁ hD₂ hSet₂ hrun₂ h0₂
  obtain ⟨n₃, hn₃, he₃, ev₃⟩ :=
    code_sound hc_full hD₃ hSet₃ hrun₃ (by rw [hr0]; exact h0₂)
  have hsz := few_paths hc_full
  have hn : n₃ = n₂ := path_num (by omega) (by omega) (he₃.symm.trans (hr0.trans he₂))
  subst hn
  have hpair := Option.some.inj (ev₂.symm.trans ev₃)
  exact ⟨n₃, hn₃, he₂, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩

end

#trjitt_verify_axioms stampsAgree_of_versionGuardMemo
#trjitt_verify_axioms wordMask_covers
#trjitt_verify_axioms agreeOn_union
#trjitt_verify_axioms pureReads_eq_of_stamps
#trjitt_verify_axioms pureFact_transfer
#trjitt_verify_axioms code_run_assuming
#trjitt_verify_axioms code_sound_assuming
#trjitt_verify_axioms fullDominates_sound
#trjitt_verify_axioms stampedEntry_sound
#trjitt_verify_axioms stampedEntry_equiv

end Trjitt.Decompile.TapeCode
