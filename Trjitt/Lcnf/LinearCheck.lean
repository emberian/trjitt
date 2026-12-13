/-
  Trjitt.Lcnf.LinearCheck
  QTT `.zero` Erasure & `.one` Single-Threaded Linear State-Token Conservation.

  Provides:
  1. Total QTT + Linear State-Token checker (`checkLinearToken`, `checkQttLinearCode`,
     `checkQttLinearFun`) enforcing:
     - `.zero` proof/type/ghost binders are never inspected in `.many` or `.one` positions
       and never shadow live computational or token variables.
     - `.one` `GuestMem` world tokens are threaded strictly single-threadedly across
       `letMemLoad`, `letMemStore`, `assertGuard`, both arms of `ifCond`, all arms of
       `casesTag`, `jpDecl`, `jpLoop`, `jmp`, `abortWith`, and `ret` — rejecting stale
       or duplicated token use.
  2. Universal QTT erasure theorems (`lcnf_zero_erasure_sound`, `lcnf_zero_erasure_fun_sound`):
     for ALL QTT-valid programs and ALL arbitrary ghost values in `.zero` slots, erasing
     all `.zero` binders, parameters, and arguments via `eraseZeroQtyCode` / `eraseZeroQtyFun`
     preserves exact `evalLcnf` semantics.
  3. Imperative single-threaded reference semantics (`evalLcnfImp`) with NO memory tokens
     in the variable environment and NO `.zero` values, plus universal linear-conservation
     theorems (`checkLinearToken_sound`, `checkLinearToken_fun_sound`):
     functional `LcnfVal.memTok` threading in `evalLcnf` produces the EXACT same outcome
     as single-threaded in-place `GuestMem` mutation in `evalLcnfImp`.
  4. Non-vacuity and mutation-sensitivity witnesses (`staleToken_rejected`, showing a stale-token
     program is rejected by `checkQttLinearFun` and genuinely diverges between functional `evalLcnf`
     and in-place `evalLcnfImp`).
-/

import Trjitt.Lcnf.Sem

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-! ### 1. Total QTT & Linear State-Token Checker -/

/-- Checked join-point signature in scope during QTT + linear verification. -/
structure JpSig where
  jpId     : Nat
  params   : List LcnfParam
  manyVars : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Check a `.many`-quantity computational operand against live `.many` variables `manyVars`. -/
def checkManyArg (manyVars : List Nat) : LcnfArg → Bool
  | .var id   => manyVars.contains id
  | .litU64 _ => true
  | .erased   => false

/-- Check a `.one`-quantity linear token operand against the unique live token `liveTok`. -/
def checkOneArg (liveTok : Nat) : LcnfArg → Bool
  | .var id => id == liveTok
  | _       => false

/-- Check a `.many`-quantity `LcnfLetRhs`. -/
def checkManyRhs (manyVars : List Nat) : LcnfLetRhs → Bool
  | .arg a          => checkManyArg manyVars a
  | .primOp _ l r   => checkManyArg manyVars l && checkManyArg manyVars r
  | .endian _ a     => checkManyArg manyVars a
  | .erasedProof    => false

/-- Check a `.zero`-quantity `LcnfLetRhs` (cannot trap or touch memory). -/
def checkZeroRhs : LcnfLetRhs → Bool
  | .erasedProof => true
  | .arg _       => true
  | _            => false

/-- Check a jump / loop argument list against parameter quantities:
    - `.zero` params accept any argument (erased at runtime),
    - `.one` params MUST receive the exact current `liveTok`,
    - `.many` params MUST receive a valid `.many` argument. -/
def checkJpArgs (manyVars : List Nat) (liveTok : Nat) : List LcnfParam → List LcnfArg → Bool
  | [], [] => true
  | p :: ps, a :: as =>
    let ok := match p.qty with
      | .zero => true
      | .one  => checkOneArg liveTok a
      | .many => checkManyArg manyVars a
    ok && checkJpArgs manyVars liveTok ps as
  | _, _ => false

/-- Check that a join-point / loop parameter list has:
    - pairwise distinct IDs (`noDupNat`),
    - exactly one `.one` linear token parameter (`uniqueOneParamId?`), and
    - no `.zero` or `.one` parameter shadowing any outer `.many` variable in `manyVars`. -/
def checkJpParams (manyVars : List Nat) (params : List LcnfParam) : Option Nat :=
  if noDupNat (params.map (·.id)) &&
     params.all (fun p => match p.qty with
       | .zero => !(manyVars.contains p.id)
       | .one  => !(manyVars.contains p.id)
       | .many => true) then
    uniqueOneParamId? params
  else
    none

mutual
/-- Total QTT + single-threaded linear state-token checker over `LcnfCode`. -/
def checkQttLinearCode (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig) :
    LcnfCode → Bool
  | .letVal param rhs body =>
    match param.qty with
    | .zero =>
      checkZeroRhs rhs &&
      !(manyVars.contains param.id) &&
      param.id != liveTok &&
      checkQttLinearCode manyVars liveTok jpSigs body
    | .one =>
      match rhs with
      | .arg a =>
        checkOneArg liveTok a &&
        !(manyVars.contains param.id) &&
        checkQttLinearCode manyVars param.id jpSigs body
      | _ => false
    | .many =>
      checkManyRhs manyVars rhs &&
      param.id != liveTok &&
      checkQttLinearCode (param.id :: manyVars) liveTok jpSigs body
  | .letMemLoad valParam tokOut _ addr _ tokIn body =>
    valParam.qty == .many &&
    tokOut.qty == .one &&
    valParam.id != tokOut.id &&
    checkManyArg manyVars addr &&
    checkOneArg liveTok tokIn &&
    !(manyVars.contains tokOut.id) &&
    checkQttLinearCode (valParam.id :: manyVars) tokOut.id jpSigs body
  | .letMemStore tokOut _ addr _ val tokIn body =>
    tokOut.qty == .one &&
    checkManyArg manyVars addr &&
    checkManyArg manyVars val &&
    checkOneArg liveTok tokIn &&
    !(manyVars.contains tokOut.id) &&
    checkQttLinearCode manyVars tokOut.id jpSigs body
  | .assertGuard _ lhs rhs _ tok body =>
    checkManyArg manyVars lhs &&
    checkManyArg manyVars rhs &&
    checkOneArg liveTok tok &&
    checkQttLinearCode manyVars liveTok jpSigs body
  | .jpDecl jpId params jpBody body =>
    match checkJpParams manyVars params with
    | none => false
    | some tokP =>
      let jpManyVars := manyParamIds params ++ manyVars
      let sig : JpSig := { jpId, params, manyVars }
      checkQttLinearCode jpManyVars tokP jpSigs jpBody &&
      checkQttLinearCode manyVars liveTok (sig :: jpSigs) body
  | .jpLoop jpId params initArgs loopBody =>
    match checkJpParams manyVars params with
    | none => false
    | some tokP =>
      let loopManyVars := manyParamIds params ++ manyVars
      let sig : JpSig := { jpId, params, manyVars }
      checkJpArgs manyVars liveTok params initArgs &&
      checkQttLinearCode loopManyVars tokP (sig :: jpSigs) loopBody
  | .jmp jpId args =>
    match jpSigs.find? (fun s => s.jpId == jpId) with
    | none     => false
    | some sig => checkJpArgs manyVars liveTok sig.params args
  | .ifCond _ lhs rhs thenB elseB =>
    checkManyArg manyVars lhs &&
    checkManyArg manyVars rhs &&
    checkQttLinearCode manyVars liveTok jpSigs thenB &&
    checkQttLinearCode manyVars liveTok jpSigs elseB
  | .casesTag scrut arms defArm =>
    checkManyArg manyVars scrut &&
    checkQttLinearArms manyVars liveTok jpSigs arms &&
    checkQttLinearCode manyVars liveTok jpSigs defArm
  | .abortWith _ tok =>
    checkOneArg liveTok tok
  | .ret rv tok =>
    checkManyArg manyVars rv &&
    checkOneArg liveTok tok
termination_by structural c => c

def checkQttLinearArms (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig) :
    List (UInt64 × LcnfCode) → Bool
  | [] => true
  | (_, arm) :: rest =>
    checkQttLinearCode manyVars liveTok jpSigs arm &&
    checkQttLinearArms manyVars liveTok jpSigs rest
termination_by structural arms => arms
end

/-- Standalone single-threaded linear-token entry check (`checkLinearToken tokId code`)
    for closed-parameter blocks starting with live linear token `tokId`. -/
def checkLinearToken (tokId : Nat) (code : LcnfCode) (manyVars : List Nat := []) : Bool :=
  !(manyVars.contains tokId) && checkQttLinearCode manyVars tokId [] code

/-- Top-level QTT + linear token checker for an `LcnfFun`:
    - parameter IDs are pairwise distinct,
    - exactly one `.one` linear state token parameter exists, and
    - `f.body` passes `checkQttLinearCode (manyParamIds f.params) tokId []`. -/
def checkQttLinearFun (f : LcnfFun) : Bool :=
  if noDupNat (f.params.map (·.id)) then
    match uniqueOneParamId? f.params with
    | none       => false
    | some tokId => checkQttLinearCode (manyParamIds f.params) tokId [] f.body
  else
    false

/-! ### 2. Pure Combinatorial Helpers on `noDupNat`, `uniqueOneParamId?`, and `checkJpParams` -/

@[simp] theorem list_contains_true_iff {xs : List Nat} {x : Nat} :
    xs.contains x = true ↔ x ∈ xs := List.elem_iff

@[simp] theorem list_contains_false_iff {xs : List Nat} {x : Nat} :
    xs.contains x = false ↔ x ∉ xs := by
  rw [Bool.eq_false_iff, ne_eq, list_contains_true_iff]

theorem not_mem_of_noDupNat_cons {x : Nat} {xs : List Nat}
    (h : noDupNat (x :: xs) = true) : x ∉ xs ∧ noDupNat xs = true := by
  simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff] at h
  exact h

theorem mem_manyParamIds_iff {ps : List LcnfParam} {id : Nat} :
    id ∈ manyParamIds ps ↔ ∃ p ∈ ps, p.qty = .many ∧ p.id = id := by
  simp [manyParamIds, manyParams, and_assoc]

theorem uniqueOneParamId_mem {ps : List LcnfParam} {tokId : Nat}
    (h : uniqueOneParamId? ps = some tokId) :
    ∃ p ∈ ps, p.qty = .one ∧ p.id = tokId := by
  unfold uniqueOneParamId? at h
  cases hfilt : ps.filter (fun p => p.qty == .one) with
  | nil => simp [hfilt] at h
  | cons p rest =>
    cases rest with
    | cons _ _ => simp [hfilt] at h
    | nil =>
      simp only [hfilt, Option.some.injEq] at h
      have hmem : p ∈ ps.filter (fun p => p.qty == .one) := by rw [hfilt]; exact List.mem_cons_self ..
      rw [List.mem_filter] at hmem
      exact ⟨p, hmem.1, beq_iff_eq.mp hmem.2, h⟩

theorem uniqueOneParamId_eq_of_mem {ps : List LcnfParam} {tokId : Nat}
    (h : uniqueOneParamId? ps = some tokId) {p : LcnfParam} (hm : p ∈ ps) (hq : p.qty = .one) :
    p.id = tokId := by
  unfold uniqueOneParamId? at h
  cases hfilt : ps.filter (fun p => p.qty == .one) with
  | nil => simp [hfilt] at h
  | cons q rest =>
    cases rest with
    | cons _ _ => simp [hfilt] at h
    | nil =>
      simp only [hfilt, Option.some.injEq] at h
      have hpm : p ∈ ps.filter (fun p => p.qty == .one) :=
        List.mem_filter.mpr ⟨hm, beq_iff_eq.mpr hq⟩
      rw [hfilt, List.mem_singleton] at hpm
      subst hpm; exact h

theorem noDupNat_param_inj {ps : List LcnfParam}
    (hnd : noDupNat (ps.map (·.id)) = true) {p1 p2 : LcnfParam}
    (h1 : p1 ∈ ps) (h2 : p2 ∈ ps) (hid : p1.id = p2.id) : p1 = p2 := by
  induction ps with
  | nil => cases h1
  | cons a rest ih =>
    simp only [List.map_cons] at hnd
    obtain ⟨hnotmem, hnd'⟩ := not_mem_of_noDupNat_cons hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exfalso; apply hnotmem
      exact List.mem_map.mpr ⟨p2, h2', hid.symm⟩
    · exfalso; apply hnotmem
      exact List.mem_map.mpr ⟨p1, h1', hid⟩
    · exact ih hnd' h1' h2'

theorem tokId_not_mem_manyParamIds {ps : List LcnfParam} {tokId : Nat}
    (hnd : noDupNat (ps.map (·.id)) = true) (hu : uniqueOneParamId? ps = some tokId) :
    tokId ∉ manyParamIds ps := by
  intro hmem
  obtain ⟨p1, hp1, hq1, hid1⟩ := uniqueOneParamId_mem hu
  obtain ⟨p2, hp2, hq2, hid2⟩ := mem_manyParamIds_iff.mp hmem
  have heq := noDupNat_param_inj hnd hp1 hp2 (hid1.trans hid2.symm)
  subst heq
  rw [hq1] at hq2
  cases hq2

theorem checkJpParams_spec {manyVars : List Nat} {params : List LcnfParam} {tokP : Nat}
    (h : checkJpParams manyVars params = some tokP) :
    noDupNat (params.map (·.id)) = true ∧
    uniqueOneParamId? params = some tokP ∧
    (∀ p ∈ params, p.qty = .zero → p.id ∉ manyVars) ∧
    (∀ p ∈ params, p.qty = .one → p.id ∉ manyVars) ∧
    tokP ∉ manyParamIds params ++ manyVars := by
  unfold checkJpParams at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, List.all_eq_true] at hcond
    obtain ⟨hnd, hall⟩ := hcond
    have hzero : ∀ p ∈ params, p.qty = .zero → p.id ∉ manyVars := by
      intro p hp hq
      have := hall p hp
      simp [hq] at this
      exact this
    have hone : ∀ p ∈ params, p.qty = .one → p.id ∉ manyVars := by
      intro p hp hq
      have := hall p hp
      simp [hq] at this
      exact this
    have hnot : tokP ∉ manyParamIds params ++ manyVars := by
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact tokId_not_mem_manyParamIds hnd h h1
      · obtain ⟨p, hp, hq, hid⟩ := uniqueOneParamId_mem h
        exact hone p hp hq (hid ▸ h2)
    exact ⟨hnd, h, hzero, hone, hnot⟩
  · cases h

private theorem checkQttLinearArms_find {manyVars : List Nat} {liveTok : Nat} {jpSigs : List JpSig}
    {arms : List (UInt64 × LcnfCode)} {tag : UInt64} {arm : UInt64 × LcnfCode}
    (hck : checkQttLinearArms manyVars liveTok jpSigs arms = true)
    (hf : arms.find? (fun p => p.1 == tag) = some arm) :
    checkQttLinearCode manyVars liveTok jpSigs arm.2 = true := by
  induction arms with
  | nil => simp at hf
  | cons a rest ih =>
    simp only [checkQttLinearArms, Bool.and_eq_true] at hck
    simp only [List.find?] at hf
    cases heq : (a.1 == tag) with
    | true =>
      simp only [heq, Option.some.injEq] at hf
      subst hf
      exact hck.1
    | false =>
      simp only [heq] at hf
      exact ih hck.2 hf

private theorem eraseZeroQtyArms_find (jpQtys : List (Nat × List LcnfQty))
    (arms : List (UInt64 × LcnfCode)) (tag : UInt64) :
    (eraseZeroQtyArms jpQtys arms).find? (fun p => p.1 == tag) =
      (arms.find? (fun p => p.1 == tag)).map (fun p => (p.1, eraseZeroQtyCode jpQtys p.2)) := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    simp only [eraseZeroQtyArms, List.find?]
    cases heq : (a.1 == tag) with
    | true  => simp
    | false => exact ih

/-! ### 3. Universal QTT `.zero`-Erasure Soundness (`lcnf_zero_erasure_sound`) -/

/-- Two environments agree on all live `.many` variables and the unique `.one` live token
    (while `.zero` ghost slots and stale tokens may hold COMPLETELY ARBITRARY values). -/
def EnvAgreeQtt (manyVars : List Nat) (liveTok : Nat) (env₁ env₂ : LcnfEnv) : Prop :=
  (∀ id ∈ manyVars, env₁ id = env₂ id) ∧
  env₁ liveTok = env₂ liveTok

/-- Extract `(jpId, paramQtys)` table for `eraseZeroQtyCode` from `jpSigs`. -/
def jpSigsToQtys (jpSigs : List JpSig) : List (Nat × List LcnfQty) :=
  jpSigs.map fun s => (s.jpId, s.params.map (·.qty))

private theorem find_jpSigsToQtys {jpSigs : List JpSig} {jpId : Nat} {sig : JpSig}
    (hf : jpSigs.find? (fun s => s.jpId == jpId) = some sig) :
    (jpSigsToQtys jpSigs).find? (fun p => p.1 == jpId) = some (sig.jpId, sig.params.map (·.qty)) := by
  induction jpSigs with
  | nil => simp at hf
  | cons s rest ih =>
    simp only [List.find?] at hf
    simp only [jpSigsToQtys, List.map_cons, List.find?]
    cases heq : (s.jpId == jpId) with
    | true =>
      simp only [heq, Option.some.injEq] at hf
      subst hf; simp
    | false =>
      simp only [heq] at hf ⊢
      exact ih hf

/-- Pairwise correspondence between original `jps₁` and `.zero`-erased `jps₂` indexed by `jpSigs`. -/
inductive JpRelZero : List JpSig → LcnfJpEnv → LcnfJpEnv → Prop where
  | nil : JpRelZero [] [] []
  | cons {sig : JpSig} {sigs : List JpSig}
      {e₁ e₂ : LcnfJpEntry} {jps₁ jps₂ : LcnfJpEnv} :
      e₁.jpId = sig.jpId →
      e₂.jpId = sig.jpId →
      e₁.params = sig.params →
      e₂.params = nonZeroParams sig.params →
      e₁.isLoop = e₂.isLoop →
      noDupNat (sig.params.map (·.id)) = true →
      (∀ p ∈ sig.params, p.qty = .zero → p.id ∉ sig.manyVars) →
      (∀ p ∈ sig.params, p.qty = .one → p.id ∉ sig.manyVars) →
      (∀ id ∈ sig.manyVars, e₁.declEnv id = e₂.declEnv id) →
      (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
        checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
          (if e₁.isLoop then sig :: sigs else sigs) e₁.jpBody = true) →
      e₂.jpBody = eraseZeroQtyCode (jpSigsToQtys (if e₁.isLoop then sig :: sigs else sigs)) e₁.jpBody →
      JpRelZero sigs jps₁ jps₂ →
      JpRelZero (sig :: sigs) (e₁ :: jps₁) (e₂ :: jps₂)

private theorem evalArgU64_agree {manyVars : List Nat} {liveTok : Nat} {env₁ env₂ : LcnfEnv}
    (hagree : EnvAgreeQtt manyVars liveTok env₁ env₂) {a : LcnfArg}
    (ha : checkManyArg manyVars a = true) :
    evalArgU64 env₁ a = evalArgU64 env₂ a := by
  cases a with
  | var id =>
    simp only [checkManyArg, list_contains_true_iff] at ha
    simp [evalArgU64, evalArg, hagree.1 id ha]
  | litU64 v => rfl
  | erased => simp [checkManyArg] at ha

private theorem evalArgMem_agree {manyVars : List Nat} {liveTok : Nat} {env₁ env₂ : LcnfEnv}
    (hagree : EnvAgreeQtt manyVars liveTok env₁ env₂) {a : LcnfArg}
    (ha : checkOneArg liveTok a = true) :
    evalArgMem env₁ a = evalArgMem env₂ a := by
  cases a with
  | var id =>
    simp only [checkOneArg, beq_iff_eq] at ha
    subst ha
    simp [evalArgMem, evalArg, hagree.2]
  | litU64 _ | erased => simp [checkOneArg] at ha

/-- General parameter-binding preservation under `.zero`-quantity erasure. -/
private theorem bindJpParams_zero_erasure_gen
    {manyVars : List Nat} {liveTok : Nat} {cur₁ cur₂ : LcnfEnv}
    (hcur : EnvAgreeQtt manyVars liveTok cur₁ cur₂) :
    ∀ (ps : List LcnfParam) (as : List LcnfArg) (b₁ b₂ : LcnfEnv) (keep : List Nat),
      (∀ id ∈ keep, b₁ id = b₂ id) →
      noDupNat (ps.map (·.id)) = true →
      (∀ p ∈ ps, p.qty = .zero → p.id ∉ keep) →
      checkJpArgs manyVars liveTok ps as = true →
      ∀ env₁', bindJpParams cur₁ b₁ ps as = some env₁' →
        ∃ env₂',
          bindJpParams cur₂ b₂ (nonZeroParams ps) (dropZeroQtyArgs (ps.map (·.qty)) as) = some env₂' ∧
          (∀ id ∈ (nonZeroParams ps).map (·.id) ++ keep, env₁' id = env₂' id) := by
  intro ps
  induction ps with
  | nil =>
    intro as b₁ b₂ keep hkeep _ _ hck env₁' hb
    cases as with
    | nil =>
      simp only [bindJpParams, Option.some.injEq] at hb
      subst hb
      exact ⟨b₂, rfl, hkeep⟩
    | cons _ _ => simp [checkJpArgs] at hck
  | cons p rest ih =>
    intro as b₁ b₂ keep hkeep hnd hzero hck env₁' hb
    cases as with
    | nil => simp [checkJpArgs] at hck
    | cons a as' =>
      simp only [List.map_cons] at hnd
      obtain ⟨hpNotInRest, hndRest⟩ := not_mem_of_noDupNat_cons hnd
      have hzeroRest : ∀ q ∈ rest, q.qty = .zero → q.id ∉ keep :=
        fun q hq => hzero q (List.mem_cons_of_mem p hq)
      simp only [checkJpArgs, Bool.and_eq_true] at hck
      obtain ⟨hokA, hckRest⟩ := hck
      cases hq : p.qty with
      | zero =>
        simp only [bindJpParams, hq] at hb
        simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs, hq,
          bne_self_eq_false, ↓reduceIte, beq_self_eq_true]
        have hpNotKeep : p.id ∉ keep := hzero p (List.mem_cons_self ..) hq
        have hkeep' : ∀ id ∈ keep,
            (b₁.set p.id ((evalArg cur₁ a).getD .erased)) id = b₂ id := by
          intro id hid
          have hne : id ≠ p.id := fun heq => by subst heq; exact hpNotKeep hid
          rw [LcnfEnv.set_ne _ _ _ _ hne]
          exact hkeep id hid
        exact ih as' (b₁.set p.id ((evalArg cur₁ a).getD .erased)) b₂ keep hkeep'
          hndRest hzeroRest hckRest env₁' hb
      | one =>
        simp only [hq] at hokA
        simp only [bindJpParams, hq] at hb
        cases hm1 : evalArgMem cur₁ a with
        | none => simp [hm1] at hb
        | some mem =>
          simp only [hm1] at hb
          have hm2 : evalArgMem cur₂ a = some mem := by
            rw [← evalArgMem_agree hcur hokA, hm1]
          simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs, hq,
            bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, beq_iff_eq,
            bindJpParams, hm2]
          have hkeep' : ∀ id ∈ p.id :: keep,
              (b₁.set p.id (.memTok mem)) id = (b₂.set p.id (.memTok mem)) id := by
            intro id hid
            rcases List.mem_cons.mp hid with rfl | hid'
            · simp
            · by_cases heq : id = p.id
              · subst heq; simp
              · rw [LcnfEnv.set_ne _ _ _ _ heq, LcnfEnv.set_ne _ _ _ _ heq]
                exact hkeep id hid'
          have hzero' : ∀ q ∈ rest, q.qty = .zero → q.id ∉ p.id :: keep := by
            intro q hqM hqz hm
            rcases List.mem_cons.mp hm with heq | hm'
            · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
            · exact hzeroRest q hqM hqz hm'
          obtain ⟨env₂', hbind2, hag⟩ :=
            ih as' (b₁.set p.id (.memTok mem)) (b₂.set p.id (.memTok mem)) (p.id :: keep)
              hkeep' hndRest hzero' hckRest env₁' hb
          refine ⟨env₂', hbind2, fun id hid => hag id ?_⟩
          simp only [List.map_cons, List.mem_cons, List.mem_append] at hid ⊢
          rcases hid with (rfl | h1) | h2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
      | many =>
        simp only [hq] at hokA
        simp only [bindJpParams, hq] at hb
        cases hu1 : evalArgU64 cur₁ a with
        | none => simp [hu1] at hb
        | some u =>
          simp only [hu1] at hb
          have hu2 : evalArgU64 cur₂ a = some u := by
            rw [← evalArgU64_agree hcur hokA, hu1]
          simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs, hq,
            bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, beq_iff_eq,
            bindJpParams, hu2]
          have hkeep' : ∀ id ∈ p.id :: keep,
              (b₁.set p.id (.u64 u)) id = (b₂.set p.id (.u64 u)) id := by
            intro id hid
            rcases List.mem_cons.mp hid with rfl | hid'
            · simp
            · by_cases heq : id = p.id
              · subst heq; simp
              · rw [LcnfEnv.set_ne _ _ _ _ heq, LcnfEnv.set_ne _ _ _ _ heq]
                exact hkeep id hid'
          have hzero' : ∀ q ∈ rest, q.qty = .zero → q.id ∉ p.id :: keep := by
            intro q hqM hqz hm
            rcases List.mem_cons.mp hm with heq | hm'
            · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
            · exact hzeroRest q hqM hqz hm'
          obtain ⟨env₂', hbind2, hag⟩ :=
            ih as' (b₁.set p.id (.u64 u)) (b₂.set p.id (.u64 u)) (p.id :: keep)
              hkeep' hndRest hzero' hckRest env₁' hb
          refine ⟨env₂', hbind2, fun id hid => hag id ?_⟩
          simp only [List.map_cons, List.mem_cons, List.mem_append] at hid ⊢
          rcases hid with (rfl | h1) | h2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)

private theorem bindJpParams_zero_erasure
    {manyVars : List Nat} {liveTok : Nat} {cur₁ cur₂ base₁ base₂ : LcnfEnv}
    (hcur : EnvAgreeQtt manyVars liveTok cur₁ cur₂)
    {params : List LcnfParam} {args : List LcnfArg}
    {outerMany : List Nat} {tokP : Nat}
    (hbase : ∀ id ∈ outerMany, base₁ id = base₂ id)
    (hnd : noDupNat (params.map (·.id)) = true)
    (hzero : ∀ p ∈ params, p.qty = .zero → p.id ∉ outerMany)
    (hargs : checkJpArgs manyVars liveTok params args = true)
    (huniq : uniqueOneParamId? params = some tokP)
    {env₁' : LcnfEnv} (hb : bindJpParams cur₁ base₁ params args = some env₁') :
    ∃ env₂',
      bindJpParams cur₂ base₂ (nonZeroParams params)
        (dropZeroQtyArgs (params.map (·.qty)) args) = some env₂' ∧
      EnvAgreeQtt (manyParamIds params ++ outerMany) tokP env₁' env₂' := by
  obtain ⟨env₂', hbind2, hag⟩ :=
    bindJpParams_zero_erasure_gen hcur params args base₁ base₂ outerMany hbase hnd hzero hargs env₁' hb
  refine ⟨env₂', hbind2, ?_, ?_⟩
  · intro id hid
    apply hag id
    simp only [List.mem_append] at hid ⊢
    rcases hid with h1 | h2
    · obtain ⟨p, hp, hqm, hidp⟩ := mem_manyParamIds_iff.mp h1
      left
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hqm]⟩, hidp⟩
    · exact Or.inr h2
  · apply hag tokP
    obtain ⟨p, hp, hqo, hidp⟩ := uniqueOneParamId_mem huniq
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hqo]⟩, hidp⟩)

private theorem findJpWithTail_relZero {jpSigs : List JpSig} {jps₁ jps₂ : LcnfJpEnv}
    (hrel : JpRelZero jpSigs jps₁ jps₂) {jpId : Nat} {sig : JpSig}
    (hsig : jpSigs.find? (fun s => s.jpId == jpId) = some sig) :
    ∃ e₁ tail₁ e₂ tail₂ sigsTail,
      findJpWithTail jpId jps₁ = some (e₁, tail₁) ∧
      findJpWithTail jpId jps₂ = some (e₂, tail₂) ∧
      e₁.jpId = sig.jpId ∧ e₂.jpId = sig.jpId ∧
      e₁.params = sig.params ∧ e₂.params = nonZeroParams sig.params ∧
      e₁.isLoop = e₂.isLoop ∧
      noDupNat (sig.params.map (·.id)) = true ∧
      (∀ p ∈ sig.params, p.qty = .zero → p.id ∉ sig.manyVars) ∧
      (∀ p ∈ sig.params, p.qty = .one → p.id ∉ sig.manyVars) ∧
      (∀ id ∈ sig.manyVars, e₁.declEnv id = e₂.declEnv id) ∧
      (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
        checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
          (if e₁.isLoop then sig :: sigsTail else sigsTail) e₁.jpBody = true) ∧
      e₂.jpBody = eraseZeroQtyCode (jpSigsToQtys (if e₁.isLoop then sig :: sigsTail else sigsTail)) e₁.jpBody ∧
      JpRelZero (if e₁.isLoop then sig :: sigsTail else sigsTail)
        (if e₁.isLoop then e₁ :: tail₁ else tail₁)
        (if e₂.isLoop then e₂ :: tail₂ else tail₂) := by
  induction hrel with
  | nil => simp at hsig
  | @cons s sigs e₁ e₂ jt₁ jt₂ he1 he2 hp1 hp2 hlp hnd hz ho hdecl hbody he2b hrest ih =>
    simp only [List.find?] at hsig
    cases hmatch : (s.jpId == jpId) with
    | true =>
      simp only [hmatch, Option.some.injEq] at hsig
      subst hsig
      have hm1 : (e₁.jpId == jpId) = true := by rw [he1]; exact hmatch
      have hm2 : (e₂.jpId == jpId) = true := by rw [he2]; exact hmatch
      refine ⟨e₁, jt₁, e₂, jt₂, sigs, ?_, ?_, he1, he2, hp1, hp2, hlp, hnd, hz, ho, hdecl, hbody, he2b, ?_⟩
      · simp [findJpWithTail, hm1]
      · simp [findJpWithTail, hm2]
      · rw [← hlp]
        cases hlp' : e₁.isLoop with
        | false => simpa [hlp'] using hrest
        | true =>
          simp only [hlp', ↓reduceIte]
          exact .cons he1 he2 hp1 hp2 hlp hnd hz ho hdecl
            (by simpa [hlp'] using hbody) (by simpa [hlp'] using he2b) hrest
    | false =>
      simp only [hmatch] at hsig
      have hm1 : (e₁.jpId == jpId) = false := by rw [he1]; exact hmatch
      have hm2 : (e₂.jpId == jpId) = false := by rw [he2]; exact hmatch
      obtain ⟨r1, t1, r2, t2, st, hf1, hf2, rest⟩ := ih hsig
      exact ⟨r1, t1, r2, t2, st, by simp [findJpWithTail, hm1, hf1],
        by simp [findJpWithTail, hm2, hf2], rest⟩

/-- **Universal QTT `.zero`-Erasure Soundness (`lcnf_zero_erasure_sound`):**
    For EVERY QTT-checked `LcnfCode` block `code`, EVERY `fuel`, and ANY two environments
    `env₁, env₂` agreeing on live `.many` variables and the live `.one` token (while `.zero`
    ghost slots may hold COMPLETELY ARBITRARY values in `env₁`!), deleting all `.zero`
    let-bindings, join-point/loop parameters, and jump arguments via `eraseZeroQtyCode`
    produces the exact same non-`outOfFuel` outcome in `evalLcnf`. -/
theorem lcnf_zero_erasure_sound :
    ∀ (fuel : Nat) (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig)
      (env₁ env₂ : LcnfEnv) (jps₁ jps₂ : LcnfJpEnv) (code : LcnfCode) (res : LcnfOutcome),
      checkQttLinearCode manyVars liveTok jpSigs code = true →
      EnvAgreeQtt manyVars liveTok env₁ env₂ →
      JpRelZero jpSigs jps₁ jps₂ →
      evalLcnf fuel env₁ jps₁ code = res →
      res ≠ .outOfFuel →
      evalLcnf fuel env₂ jps₂ (eraseZeroQtyCode (jpSigsToQtys jpSigs) code) = res := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ res _ _ _ heval hne
    simp [evalLcnf] at heval
    exact absurd heval.symm hne
  | succ f ih =>
    intro manyVars liveTok jpSigs env₁ env₂ jps₁ jps₂ code res hck hagree hjps heval hne
    cases code with
    | letVal param rhs body =>
      simp only [checkQttLinearCode] at hck
      cases hq : param.qty with
      | zero =>
        simp only [hq, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
          list_contains_false_iff] at hck
        obtain ⟨⟨⟨_, hnotMany⟩, hneTok⟩, hckBody⟩ := hck
        simp only [evalLcnf, hq] at heval
        simp only [eraseZeroQtyCode, hq, beq_self_eq_true, ↓reduceIte]
        have hagree' : ∀ v, EnvAgreeQtt manyVars liveTok (env₁.set param.id v) env₂ := fun v => by
          refine ⟨fun id hid => ?_, ?_⟩
          · rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hnotMany hid)]
            exact hagree.1 id hid
          · rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hneTok)]
            exact hagree.2
        have hsub := ih manyVars liveTok jpSigs _ env₂ jps₁ jps₂ body res
          hckBody (hagree' _) hjps heval hne
        exact evalLcnf_fuel_mono hsub hne (Nat.le_succ f)
      | one =>
        cases rhs with
        | arg a =>
          simp only [hq, Bool.and_eq_true, Bool.not_eq_true',
            list_contains_false_iff] at hck
          obtain ⟨⟨hckA, hnotMany⟩, hckBody⟩ := hck
          simp only [evalLcnf, hq] at heval
          simp only [eraseZeroQtyCode, hq, beq_iff_eq, reduceCtorEq, ↓reduceIte, evalLcnf]
          rw [← evalArgMem_agree hagree hckA]
          cases hm : evalArgMem env₁ a with
          | none => simp [hm] at heval ⊢; exact heval
          | some mem =>
            simp only [hm] at heval ⊢
            have hagree' : EnvAgreeQtt manyVars param.id
                (env₁.set param.id (.memTok mem)) (env₂.set param.id (.memTok mem)) := by
              refine ⟨fun id hid => ?_, by simp⟩
              rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hnotMany hid),
                  LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hnotMany hid)]
              exact hagree.1 id hid
            exact ih manyVars param.id jpSigs _ _ jps₁ jps₂ body res hckBody hagree' hjps heval hne
        | primOp _ _ _ | endian _ _ | erasedProof => simp [hq] at hck
      | many =>
        simp only [hq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hck
        obtain ⟨⟨hckRhs, hneTok⟩, hckBody⟩ := hck
        simp only [evalLcnf, hq] at heval
        simp only [eraseZeroQtyCode, hq, beq_iff_eq, reduceCtorEq, ↓reduceIte, evalLcnf]
        have mkAgree : ∀ u, EnvAgreeQtt (param.id :: manyVars) liveTok
            (env₁.set param.id (.u64 u)) (env₂.set param.id (.u64 u)) := fun u =>
          ⟨fun id hid => by
            rcases List.mem_cons.mp hid with rfl | hid'
            · simp
            · by_cases heq : id = param.id
              · subst heq; simp
              · rw [LcnfEnv.set_ne _ _ _ _ heq, LcnfEnv.set_ne _ _ _ _ heq]
                exact hagree.1 id hid',
           by rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hneTok), LcnfEnv.set_ne _ _ _ _ (Ne.symm hneTok)]; exact hagree.2⟩
        cases rhs with
        | arg a =>
          simp only [checkManyRhs] at hckRhs
          dsimp only at heval ⊢
          rw [← evalArgU64_agree hagree hckRhs]
          cases hu : evalArgU64 env₁ a with
          | none => simp [hu] at heval ⊢; exact heval
          | some u =>
            simp only [hu] at heval ⊢
            exact ih (param.id :: manyVars) liveTok jpSigs _ _ jps₁ jps₂ body res
              hckBody (mkAgree u) hjps heval hne
        | primOp op l r =>
          simp only [checkManyRhs, Bool.and_eq_true] at hckRhs
          dsimp only at heval ⊢
          rw [← evalArgU64_agree hagree hckRhs.1, ← evalArgU64_agree hagree hckRhs.2]
          cases hl : evalArgU64 env₁ l <;> cases hr : evalArgU64 env₁ r <;>
            simp only [hl, hr] at heval ⊢
          all_goals try exact heval
          cases hp : evalPrimOp op _ _ <;> simp only [hp] at heval ⊢
          · exact heval
          · exact ih (param.id :: manyVars) liveTok jpSigs _ _ jps₁ jps₂ body res
              hckBody (mkAgree _) hjps heval hne
        | endian k a =>
          simp only [checkManyRhs] at hckRhs
          dsimp only at heval ⊢
          rw [← evalArgU64_agree hagree hckRhs]
          cases hu : evalArgU64 env₁ a with
          | none => simp [hu] at heval ⊢; exact heval
          | some u =>
            simp only [hu] at heval ⊢
            exact ih (param.id :: manyVars) liveTok jpSigs _ _ jps₁ jps₂ body res
              hckBody (mkAgree (evalEndian k u)) hjps heval hne
        | erasedProof => simp [checkManyRhs] at hckRhs
    | letMemLoad valParam tokOut w addr off tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        Bool.not_eq_true', list_contains_false_iff] at hck
      obtain ⟨⟨⟨⟨⟨⟨hvq, htq⟩, hneVT⟩, hckAddr⟩, hckTok⟩, htokNotMany⟩, hckBody⟩ := hck
      simp only [evalLcnf, hvq, htq, bne_self_eq_false, Bool.or_self, ↓reduceIte] at heval
      simp only [eraseZeroQtyCode, evalLcnf, hvq, htq, bne_self_eq_false, Bool.or_self, ↓reduceIte]
      rw [← evalArgU64_agree hagree hckAddr, ← evalArgMem_agree hagree hckTok]
      cases ha : evalArgU64 env₁ addr <;> cases ht : evalArgMem env₁ tokIn <;>
        simp only [ha, ht] at heval ⊢
      all_goals try exact heval
      rename_i baseAddr mem
      cases hld : GuestMem.load mem w (effMemAddr baseAddr off) with
      | none => simp only [hld] at heval ⊢; exact heval
      | some v =>
        simp only [hld] at heval ⊢
        have hagree' : EnvAgreeQtt (valParam.id :: manyVars) tokOut.id
            ((env₁.set valParam.id (.u64 v)).set tokOut.id (.memTok mem))
            ((env₂.set valParam.id (.u64 v)).set tokOut.id (.memTok mem)) := by
          refine ⟨fun id hid => ?_, by simp⟩
          rcases List.mem_cons.mp hid with rfl | hid'
          · rw [LcnfEnv.set_ne _ _ _ _ hneVT, LcnfEnv.set_ne _ _ _ _ hneVT]; simp
          · have hneT : id ≠ tokOut.id := fun h => by subst h; exact htokNotMany hid'
            rw [LcnfEnv.set_ne _ _ _ _ hneT, LcnfEnv.set_ne _ _ _ _ hneT]
            by_cases heq : id = valParam.id
            · subst heq; simp
            · rw [LcnfEnv.set_ne _ _ _ _ heq, LcnfEnv.set_ne _ _ _ _ heq]
              exact hagree.1 id hid'
        exact ih (valParam.id :: manyVars) tokOut.id jpSigs _ _ jps₁ jps₂ body res
          hckBody hagree' hjps heval hne
    | letMemStore tokOut w addr off val tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        list_contains_false_iff] at hck
      obtain ⟨⟨⟨⟨⟨htq, hckAddr⟩, hckVal⟩, hckTok⟩, htokNotMany⟩, hckBody⟩ := hck
      simp only [evalLcnf, htq, bne_self_eq_false, ↓reduceIte] at heval
      simp only [eraseZeroQtyCode, evalLcnf, htq, bne_self_eq_false, ↓reduceIte]
      rw [← evalArgU64_agree hagree hckAddr, ← evalArgU64_agree hagree hckVal,
          ← evalArgMem_agree hagree hckTok]
      cases ha : evalArgU64 env₁ addr <;> cases hv : evalArgU64 env₁ val <;>
        cases ht : evalArgMem env₁ tokIn <;> simp only [ha, hv, ht] at heval ⊢
      all_goals try exact heval
      cases hst : GuestMem.store _ w (effMemAddr _ off) _ with
      | none => simp only [hst] at heval ⊢; exact heval
      | some mem' =>
        simp only [hst] at heval ⊢
        have hagree' : EnvAgreeQtt manyVars tokOut.id
            (env₁.set tokOut.id (.memTok mem')) (env₂.set tokOut.id (.memTok mem')) := by
          refine ⟨fun id hid => ?_, by simp⟩
          have hneT : id ≠ tokOut.id := fun h => by subst h; exact htokNotMany hid
          rw [LcnfEnv.set_ne _ _ _ _ hneT, LcnfEnv.set_ne _ _ _ _ hneT]
          exact hagree.1 id hid
        exact ih manyVars tokOut.id jpSigs _ _ jps₁ jps₂ body res hckBody hagree' hjps heval hne
    | assertGuard cond lhs rhs errCode tok body =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨hckL, hckR⟩, hckT⟩, hckBody⟩ := hck
      simp only [evalLcnf] at heval
      simp only [eraseZeroQtyCode, evalLcnf]
      rw [← evalArgU64_agree hagree hckL, ← evalArgU64_agree hagree hckR,
          ← evalArgMem_agree hagree hckT]
      cases hl : evalArgU64 env₁ lhs <;> cases hr : evalArgU64 env₁ rhs <;>
        cases ht : evalArgMem env₁ tok <;> simp only [hl, hr, ht] at heval ⊢
      all_goals try exact heval
      cases hc : evalJcc64 cond _ _ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      · exact heval
      · exact ih manyVars liveTok jpSigs env₁ env₂ jps₁ jps₂ body res hckBody hagree hjps heval hne
    | jpDecl jpId params jpBody body =>
      simp only [checkQttLinearCode] at hck
      cases hjp : checkJpParams manyVars params with
      | none => simp [hjp] at hck
      | some tokP =>
        simp only [hjp, Bool.and_eq_true] at hck
        obtain ⟨hckJp, hckBody⟩ := hck
        obtain ⟨hnd, huniq, hz, ho, _⟩ := checkJpParams_spec hjp
        simp only [evalLcnf] at heval
        simp only [eraseZeroQtyCode, evalLcnf]
        let sig : JpSig := { jpId, params, manyVars }
        have hjps' : JpRelZero (sig :: jpSigs)
            ({ jpId, params, declEnv := env₁, jpBody, isLoop := false } :: jps₁)
            ({ jpId, params := nonZeroParams params, declEnv := env₂,
               jpBody := eraseZeroQtyCode (jpSigsToQtys jpSigs) jpBody, isLoop := false } :: jps₂) :=
          .cons rfl rfl rfl rfl rfl hnd hz ho hagree.1 ⟨tokP, huniq, hckJp⟩ rfl hjps
        exact ih manyVars liveTok (sig :: jpSigs) env₁ env₂ _ _ body res hckBody hagree hjps' heval hne
    | jpLoop jpId params initArgs loopBody =>
      simp only [checkQttLinearCode] at hck
      cases hjp : checkJpParams manyVars params with
      | none => simp [hjp] at hck
      | some tokP =>
        simp only [hjp, Bool.and_eq_true] at hck
        obtain ⟨hckArgs, hckLoop⟩ := hck
        obtain ⟨hnd, huniq, hz, ho, _⟩ := checkJpParams_spec hjp
        simp only [evalLcnf] at heval
        simp only [eraseZeroQtyCode, evalLcnf]
        cases hb1 : bindJpParams env₁ env₁ params initArgs with
        | none =>
          -- impossible? wait: if `hb1 = none`, `res = .typeError`, let's check both sides!
          -- Actually `evalArgU64` and `evalArgMem` agree, so `hb2` is ALSO `none` if `hb1 = none`!
          -- Wait: let's prove `bindJpParams_zero_erasure_none` or handle it directly!
          have hhb2 : bindJpParams env₂ env₂ (nonZeroParams params)
              (dropZeroQtyArgs (params.map (·.qty)) initArgs) = none := by
            -- If `hb2 = some e2'`, symmetrically `hb1` must be `some`!
            cases hb2 : bindJpParams env₂ env₂ (nonZeroParams params)
                (dropZeroQtyArgs (params.map (·.qty)) initArgs) with
            | none => rfl
            | some _ =>
              -- Proof by induction on params: since env1 & env2 agree on all `.many`/`.one` args,
              -- `bindJpParams` succeeds on cur1 iff it succeeds on cur2!
              exfalso
              have hsucc : ∀ (ps : List LcnfParam) (as : List LcnfArg) (b₁ b₂ : LcnfEnv),
                  checkJpArgs manyVars liveTok ps as = true →
                  (bindJpParams env₂ b₂ (nonZeroParams ps) (dropZeroQtyArgs (ps.map (·.qty)) as)).isSome = true →
                  (bindJpParams env₁ b₁ ps as).isSome = true := by
                intro ps
                induction ps with
                | nil =>
                  intro as b₁ b₂ hckA _; cases as with
                  | nil => rfl
                  | cons _ _ => simp [checkJpArgs] at hckA
                | cons p rest ihp =>
                  intro as b₁ b₂ hckA hs2
                  cases as with
                  | nil => simp [checkJpArgs] at hckA
                  | cons a as' =>
                    simp only [checkJpArgs, Bool.and_eq_true] at hckA
                    cases hqp : p.qty with
                    | zero =>
                      simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs,
                        hqp, bne_self_eq_false, ↓reduceIte, beq_self_eq_true] at hs2
                      simp only [bindJpParams, hqp]
                      exact ihp as' _ b₂ hckA.2 hs2
                    | one =>
                      simp only [hqp] at hckA
                      simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs,
                        hqp, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                        beq_iff_eq, bindJpParams] at hs2 ⊢
                      rw [evalArgMem_agree hagree hckA.1]
                      cases hm2 : evalArgMem env₂ a with
                      | none => simp [hm2] at hs2
                      | some m => simp only [hm2] at hs2 ⊢; exact ihp as' _ _ hckA.2 hs2
                    | many =>
                      simp only [hqp] at hckA
                      simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs,
                        hqp, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                        beq_iff_eq, bindJpParams] at hs2 ⊢
                      rw [evalArgU64_agree hagree hckA.1]
                      cases hu2 : evalArgU64 env₂ a with
                      | none => simp [hu2] at hs2
                      | some u => simp only [hu2] at hs2 ⊢; exact ihp as' _ _ hckA.2 hs2
              have h1 := hsucc params initArgs env₁ env₂ hckArgs (by simp [hb2])
              simp [hb1] at h1
          simp only [hb1] at heval
          simp only [hhb2]
          exact heval
        | some env1' =>
          simp only [hb1] at heval
          obtain ⟨env2', hb2, hagree'⟩ :=
            bindJpParams_zero_erasure hagree hagree.1 hnd hz hckArgs huniq hb1
          simp only [hb2]
          let sig : JpSig := { jpId, params, manyVars }
          have hjps' : JpRelZero (sig :: jpSigs)
              ({ jpId, params, declEnv := env₁, jpBody := loopBody, isLoop := true } :: jps₁)
              ({ jpId, params := nonZeroParams params, declEnv := env₂,
                 jpBody := eraseZeroQtyCode (jpSigsToQtys (sig :: jpSigs)) loopBody, isLoop := true } :: jps₂) :=
            .cons rfl rfl rfl rfl rfl hnd hz ho hagree.1 ⟨tokP, huniq, hckLoop⟩ rfl hjps
          exact ih (manyParamIds params ++ manyVars) tokP (sig :: jpSigs) env1' env2' _ _ loopBody res
            hckLoop hagree' hjps' heval hne
    | jmp jpId args =>
      simp only [checkQttLinearCode] at hck
      cases hsig : jpSigs.find? (fun s => s.jpId == jpId) with
      | none => simp [hsig] at hck
      | some sig =>
        simp only [hsig] at hck
        have hqtys := find_jpSigsToQtys hsig
        obtain ⟨e₁, tail₁, e₂, tail₂, sigsTail, hf1, hf2, he1, he2, hp1, hp2, hlp,
                hnd, hz, ho, hdecl, ⟨tokP, huniq, hckJpBody⟩, he2b, hjpsNext⟩ :=
          findJpWithTail_relZero hjps hsig
        simp only [evalLcnf, hf1] at heval
        simp only [eraseZeroQtyCode, hqtys, evalLcnf, hf2]
        rw [hp1] at heval
        rw [hp2]
        cases hb1 : bindJpParams env₁ e₁.declEnv sig.params args with
        | none =>
          have hhb2 : bindJpParams env₂ e₂.declEnv (nonZeroParams sig.params)
              (dropZeroQtyArgs (sig.params.map (·.qty)) args) = none := by
            cases hb2 : bindJpParams env₂ e₂.declEnv (nonZeroParams sig.params)
                (dropZeroQtyArgs (sig.params.map (·.qty)) args) with
            | none => rfl
            | some _ =>
              exfalso
              have hsucc : ∀ (ps : List LcnfParam) (as : List LcnfArg) (b₁ b₂ : LcnfEnv),
                  checkJpArgs manyVars liveTok ps as = true →
                  (bindJpParams env₂ b₂ (nonZeroParams ps) (dropZeroQtyArgs (ps.map (·.qty)) as)).isSome = true →
                  (bindJpParams env₁ b₁ ps as).isSome = true := by
                intro ps
                induction ps with
                | nil =>
                  intro as b₁ b₂ hckA _; cases as with
                  | nil => rfl
                  | cons _ _ => simp [checkJpArgs] at hckA
                | cons p rest ihp =>
                  intro as b₁ b₂ hckA hs2
                  cases as with
                  | nil => simp [checkJpArgs] at hckA
                  | cons a as' =>
                    simp only [checkJpArgs, Bool.and_eq_true] at hckA
                    cases hqp : p.qty with
                    | zero =>
                      simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs,
                        hqp, bne_self_eq_false, ↓reduceIte, beq_self_eq_true] at hs2
                      simp only [bindJpParams, hqp]
                      exact ihp as' _ b₂ hckA.2 hs2
                    | one =>
                      simp only [hqp] at hckA
                      simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs,
                        hqp, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                        beq_iff_eq, bindJpParams] at hs2 ⊢
                      rw [evalArgMem_agree hagree hckA.1]
                      cases hm2 : evalArgMem env₂ a with
                      | none => simp [hm2] at hs2
                      | some m => simp only [hm2] at hs2 ⊢; exact ihp as' _ _ hckA.2 hs2
                    | many =>
                      simp only [hqp] at hckA
                      simp only [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs,
                        hqp, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
                        beq_iff_eq, bindJpParams] at hs2 ⊢
                      rw [evalArgU64_agree hagree hckA.1]
                      cases hu2 : evalArgU64 env₂ a with
                      | none => simp [hu2] at hs2
                      | some u => simp only [hu2] at hs2 ⊢; exact ihp as' _ _ hckA.2 hs2
              have h1 := hsucc sig.params args e₁.declEnv e₂.declEnv hck (by simp [hb2])
              simp [hb1] at h1
          simp only [hb1] at heval
          simp only [hhb2]
          exact heval
        | some env1' =>
          simp only [hb1] at heval
          obtain ⟨env2', hb2, hagree'⟩ :=
            bindJpParams_zero_erasure hagree hdecl hnd hz hck huniq hb1
          simp only [hb2, he2b]
          exact ih (manyParamIds sig.params ++ sig.manyVars) tokP
            (if e₁.isLoop then sig :: sigsTail else sigsTail)
            env1' env2'
            (if e₁.isLoop then e₁ :: tail₁ else tail₁)
            (if e₂.isLoop then e₂ :: tail₂ else tail₂)
            e₁.jpBody res hckJpBody hagree' hjpsNext heval hne
    | ifCond cond lhs rhs thenB elseB =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨hckL, hckR⟩, hckT⟩, hckF⟩ := hck
      simp only [evalLcnf] at heval
      simp only [eraseZeroQtyCode, evalLcnf]
      rw [← evalArgU64_agree hagree hckL, ← evalArgU64_agree hagree hckR]
      cases hl : evalArgU64 env₁ lhs <;> cases hr : evalArgU64 env₁ rhs <;>
        simp only [hl, hr] at heval ⊢
      all_goals try exact heval
      cases hc : evalJcc64 cond _ _ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      · exact ih manyVars liveTok jpSigs env₁ env₂ jps₁ jps₂ elseB res hckF hagree hjps heval hne
      · exact ih manyVars liveTok jpSigs env₁ env₂ jps₁ jps₂ thenB res hckT hagree hjps heval hne
    | casesTag scrut arms defArm =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨hckS, hckArms⟩, hckDef⟩ := hck
      simp only [evalLcnf] at heval
      simp only [eraseZeroQtyCode, evalLcnf]
      rw [← evalArgU64_agree hagree hckS]
      cases hs : evalArgU64 env₁ scrut with
      | none => simp [hs] at heval ⊢; exact heval
      | some tagVal =>
        simp only [hs, eraseZeroQtyArms_find] at heval ⊢
        cases hf : arms.find? (fun p => p.1 == tagVal) with
        | none =>
          simp only [hf, Option.map_none] at heval ⊢
          exact ih manyVars liveTok jpSigs env₁ env₂ jps₁ jps₂ defArm res hckDef hagree hjps heval hne
        | some arm =>
          simp only [hf, Option.map_some] at heval ⊢
          have hckArm := checkQttLinearArms_find hckArms hf
          exact ih manyVars liveTok jpSigs env₁ env₂ jps₁ jps₂ arm.2 res hckArm hagree hjps heval hne
    | abortWith errCode tok =>
      simp only [checkQttLinearCode] at hck
      simp only [eraseZeroQtyCode, evalLcnf] at heval ⊢
      rw [← evalArgMem_agree hagree hck]
      exact heval
    | ret rv tok =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      simp only [eraseZeroQtyCode, evalLcnf] at heval ⊢
      rw [← evalArgU64_agree hagree hck.1, ← evalArgMem_agree hagree hck.2]
      exact heval

#trjitt_verify_axioms Trjitt.Lcnf.lcnf_zero_erasure_sound

/-- Top-level `initFunEnvAux` agrees on all `.many` and `.one` parameters under `.zero` erasure
    and arbitrary `.zero` ghost values `zeroEnv`. -/
private theorem initFunEnvAux_zero_erasure
    (mem0 : GuestMem) (zeroEnv₁ zeroEnv₂ : Nat → Option LcnfVal) :
    ∀ (ps : List LcnfParam) (args : List UInt64) (b₁ b₂ : LcnfEnv) (keep : List Nat),
      (∀ id ∈ keep, b₁ id = b₂ id) →
      noDupNat (ps.map (·.id)) = true →
      (∀ p ∈ ps, p.qty = .zero → p.id ∉ keep) →
      match initFunEnvAux b₁ mem0 zeroEnv₁ ps args,
            initFunEnvAux b₂ mem0 zeroEnv₂ (nonZeroParams ps) args with
      | none, none => True
      | some e₁, some e₂ => ∀ id ∈ (nonZeroParams ps).map (·.id) ++ keep, e₁ id = e₂ id
      | _, _ => False := by
  intro ps
  induction ps with
  | nil =>
    intro args b₁ b₂ keep hkeep _ _
    cases args with
    | nil => exact hkeep
    | cons _ _ => trivial
  | cons p rest ih =>
    intro args b₁ b₂ keep hkeep hnd hzero
    simp only [List.map_cons] at hnd
    obtain ⟨hpNotInRest, hndRest⟩ := not_mem_of_noDupNat_cons hnd
    have hzeroRest : ∀ q ∈ rest, q.qty = .zero → q.id ∉ keep :=
      fun q hq => hzero q (List.mem_cons_of_mem p hq)
    cases hq : p.qty with
    | zero =>
      simp only [initFunEnvAux, hq, nonZeroParams, List.filter_cons, bne_self_eq_false, ↓reduceIte]
      have hpNotKeep : p.id ∉ keep := hzero p (List.mem_cons_self ..) hq
      have hkeep' : ∀ id ∈ keep,
          (b₁.set p.id ((zeroEnv₁ p.id).getD .erased)) id = b₂ id := by
        intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hpNotKeep hid)]
        exact hkeep id hid
      exact ih args _ b₂ keep hkeep' hndRest hzeroRest
    | one =>
      simp only [initFunEnvAux, hq, nonZeroParams, List.filter_cons, bne_iff_ne, ne_eq,
        reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have hkeep' : ∀ id ∈ p.id :: keep,
          (b₁.set p.id (.memTok mem0)) id = (b₂.set p.id (.memTok mem0)) id := by
        intro id hid
        rcases List.mem_cons.mp hid with rfl | hid'
        · simp
        · by_cases heq : id = p.id
          · subst heq; simp
          · rw [LcnfEnv.set_ne _ _ _ _ heq, LcnfEnv.set_ne _ _ _ _ heq]; exact hkeep id hid'
      have hzero' : ∀ q ∈ rest, q.qty = .zero → q.id ∉ p.id :: keep := by
        intro q hqM hqz hm
        rcases List.mem_cons.mp hm with heq | hm'
        · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
        · exact hzeroRest q hqM hqz hm'
      have hsub := ih args (b₁.set p.id (.memTok mem0)) (b₂.set p.id (.memTok mem0))
        (p.id :: keep) hkeep' hndRest hzero'
      unfold nonZeroParams at hsub
      cases h1 : initFunEnvAux (b₁.set p.id (.memTok mem0)) mem0 zeroEnv₁ rest args <;>
        cases h2 : initFunEnvAux (b₂.set p.id (.memTok mem0)) mem0 zeroEnv₂ (rest.filter fun p => p.qty != .zero) args
      all_goals simp only [h1, h2] at hsub ⊢
      intro id hid
      apply hsub id
      simp only [List.map_cons, List.mem_cons, List.mem_append] at hid ⊢
      rcases hid with (rfl | h1') | h2'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h1'
      · exact Or.inr (Or.inr h2')
    | many =>
      cases args with
      | nil =>
        simp [initFunEnvAux, hq, nonZeroParams, List.filter_cons]
      | cons v vs =>
        simp only [initFunEnvAux, hq, nonZeroParams, List.filter_cons, bne_iff_ne, ne_eq,
          reduceCtorEq, not_false_eq_true, ↓reduceIte]
        have hkeep' : ∀ id ∈ p.id :: keep,
            (b₁.set p.id (.u64 v)) id = (b₂.set p.id (.u64 v)) id := by
          intro id hid
          rcases List.mem_cons.mp hid with rfl | hid'
          · simp
          · by_cases heq : id = p.id
            · subst heq; simp
            · rw [LcnfEnv.set_ne _ _ _ _ heq, LcnfEnv.set_ne _ _ _ _ heq]; exact hkeep id hid'
        have hzero' : ∀ q ∈ rest, q.qty = .zero → q.id ∉ p.id :: keep := by
          intro q hqM hqz hm
          rcases List.mem_cons.mp hm with heq | hm'
          · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
          · exact hzeroRest q hqM hqz hm'
        have hsub := ih vs (b₁.set p.id (.u64 v)) (b₂.set p.id (.u64 v))
          (p.id :: keep) hkeep' hndRest hzero'
        unfold nonZeroParams at hsub
        cases h1 : initFunEnvAux (b₁.set p.id (.u64 v)) mem0 zeroEnv₁ rest vs <;>
          cases h2 : initFunEnvAux (b₂.set p.id (.u64 v)) mem0 zeroEnv₂ (rest.filter fun p => p.qty != .zero) vs
        all_goals simp only [h1, h2] at hsub ⊢
        intro id hid
        apply hsub id
        simp only [List.map_cons, List.mem_cons, List.mem_append] at hid ⊢
        rcases hid with (rfl | h1') | h2'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1'
        · exact Or.inr (Or.inr h2')

/-- **Top-Level Universal QTT `.zero`-Erasure Function Theorem (`lcnf_zero_erasure_fun_sound`):**
    For ALL QTT-valid functions `f : LcnfFun`, ALL arbitrary ghost proof payloads `zeroEnv`,
    ALL `argVals`, ALL `mem0`, and ALL `fuel`:
    if `evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv = res` with `res ≠ .outOfFuel`, then
    evaluating the completely `.zero`-erased function `eraseZeroQtyFun f` yields the EXACT same `res`! -/
theorem lcnf_zero_erasure_fun_sound
    (f : LcnfFun) (hck : checkQttLinearFun f = true)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv = res)
    (hne : res ≠ .outOfFuel) :
    evalLcnfFun fuel (eraseZeroQtyFun f) argVals mem0 = res := by
  unfold checkQttLinearFun at hck
  cases hnd : noDupNat (f.params.map (·.id)) with
  | false => simp [hnd] at hck
  | true =>
    simp only [hnd, ↓reduceIte] at hck
    cases huniq : uniqueOneParamId? f.params with
    | none => simp [huniq] at hck
    | some tokId =>
      simp only [huniq] at hck
      unfold evalLcnfFunWithGhost initFunEnvWithGhost at heval
      unfold evalLcnfFun evalLcnfFunWithGhost eraseZeroQtyFun initFunEnvWithGhost
      have hinit := initFunEnvAux_zero_erasure mem0 zeroEnv (fun _ => some .erased)
        f.params argVals LcnfEnv.empty LcnfEnv.empty [] (fun _ h => by cases h) hnd (fun _ _ _ h => by cases h)
      cases h1 : initFunEnvAux LcnfEnv.empty mem0 zeroEnv f.params argVals <;>
        cases h2 : initFunEnvAux LcnfEnv.empty mem0 (fun _ => some .erased) (nonZeroParams f.params) argVals
      all_goals simp only [h1, h2] at hinit heval ⊢
      · exact heval
      · rename_i e₁ e₂
        have hagree : EnvAgreeQtt (manyParamIds f.params) tokId e₁ e₂ := by
          refine ⟨fun id hid => hinit id ?_, hinit tokId ?_⟩
          · obtain ⟨p, hp, hqm, hidp⟩ := mem_manyParamIds_iff.mp hid
            exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hqm]⟩, hidp⟩)
          · obtain ⟨p, hp, hqo, hidp⟩ := uniqueOneParamId_mem huniq
            exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hqo]⟩, hidp⟩)
        exact lcnf_zero_erasure_sound fuel (manyParamIds f.params) tokId []
          e₁ e₂ [] [] f.body res hck hagree .nil heval hne

#trjitt_verify_axioms Trjitt.Lcnf.lcnf_zero_erasure_fun_sound

/-! ### 4. Imperative Single-Threaded Semantics (`evalLcnfImp`) & Universal `checkLinearToken_sound` -/

/-- Imperative scalar-only finite-map variable environment (`O(log D)` balanced `Std.TreeMap`,
    zero heap closure chains; ONLY `.many` `UInt64` scalars — 0 tokens, 0 ghost vars!). -/
structure ImpEnv where
  map : Std.TreeMap Nat UInt64 compare

instance : Inhabited ImpEnv := ⟨⟨∅⟩⟩

def ImpEnv.empty : ImpEnv := ⟨∅⟩

@[inline] def ImpEnv.get (env : ImpEnv) (k : Nat) : Option UInt64 :=
  env.map[k]?

instance : CoeFun ImpEnv (fun _ => Nat → Option UInt64) := ⟨ImpEnv.get⟩

@[inline] def ImpEnv.set (env : ImpEnv) (id : Nat) (v : UInt64) : ImpEnv :=
  ⟨env.map.insert id v⟩

@[simp] theorem ImpEnv.empty_apply (k : Nat) : ImpEnv.empty k = none :=
  Std.TreeMap.getElem?_emptyc

@[simp] theorem ImpEnv.set_apply (env : ImpEnv) (id k : Nat) (v : UInt64) :
    (env.set id v) k = if k == id then some v else env k := by
  change (env.map.insert id v)[k]? = if k == id then some v else env.map[k]?
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = id
  · subst h
    have hc : compare k k = Ordering.eq := (nat_compare_eq_iff k k).mpr rfl
    simp only [hc, ↓reduceIte, beq_self_eq_true]
  · have hc : compare id k ≠ Ordering.eq := fun heq => h ((nat_compare_eq_iff id k).mp heq).symm
    simp only [hc, ↓reduceIte, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true]

@[simp] theorem ImpEnv.set_self (env : ImpEnv) (id : Nat) (v : UInt64) :
    (env.set id v) id = some v := by
  simp [ImpEnv.set_apply]

@[simp] theorem ImpEnv.set_ne (env : ImpEnv) (id k : Nat) (v : UInt64) (h : k ≠ id) :
    (env.set id v) k = env k := by
  simp [ImpEnv.set_apply, beq_eq_false_iff_ne.mpr h]

/-- Evaluate a computational `.many` argument in `ImpEnv`. -/
def evalImpArg (env : ImpEnv) : LcnfArg → Option UInt64
  | .var id   => env id
  | .litU64 v => some v
  | .erased   => none

/-- Imperative join-point closure (captures ONLY `.many` scalars; receives current in-place `GuestMem`). -/
structure ImpJpEntry where
  jpId    : Nat
  params  : List LcnfParam
  declEnv : ImpEnv
  jpBody  : LcnfCode
  isLoop  : Bool
  deriving Inhabited

abbrev ImpJpEnv := List ImpJpEntry

def findImpJpWithTail (jpId : Nat) : ImpJpEnv → Option (ImpJpEntry × ImpJpEnv)
  | [] => none
  | entry :: rest =>
    if entry.jpId == jpId then some (entry, rest)
    else findImpJpWithTail jpId rest

/-- Bind ONLY `.many` parameters into `ImpEnv` (ignoring `.zero` and `.one` completely!). -/
def bindImpJpParams (curEnv baseEnv : ImpEnv) : List LcnfParam → List LcnfArg → Option ImpEnv
  | [], [] => some baseEnv
  | p :: ps, a :: as =>
    match p.qty with
    | .zero | .one => bindImpJpParams curEnv baseEnv ps as
    | .many =>
      match evalImpArg curEnv a with
      | some u => bindImpJpParams curEnv (baseEnv.set p.id u) ps as
      | none   => none
  | _, _ => none

/-- Single-threaded imperative operational semantics (`evalLcnfImp`):
    - Zero `.zero` ghost values in `ImpEnv`.
    - Zero `.one` `GuestMem` tokens in `ImpEnv` — mutates a single in-place `mem : GuestMem` directly! -/
def evalLcnfImp : Nat → ImpEnv → ImpJpEnv → GuestMem → LcnfCode → LcnfOutcome
  | 0, _, _, _, _ => .outOfFuel
  | fuel + 1, env, jps, mem, code =>
    match code with
    | .letVal param rhs body =>
      match param.qty with
      | .zero | .one =>
        evalLcnfImp fuel env jps mem body
      | .many =>
        match rhs with
        | .arg a =>
          match evalImpArg env a with
          | some u => evalLcnfImp fuel (env.set param.id u) jps mem body
          | none   => .typeError
        | .primOp op lhs rhsArg =>
          match evalImpArg env lhs, evalImpArg env rhsArg with
          | some lv, some rv =>
            match evalPrimOp op lv rv with
            | some res => evalLcnfImp fuel (env.set param.id res) jps mem body
            | none     => .trap .divByZeroOrOverflow
          | _, _ => .typeError
        | .endian k a =>
          match evalImpArg env a with
          | some v => evalLcnfImp fuel (env.set param.id (evalEndian k v)) jps mem body
          | none   => .typeError
        | .erasedProof => .typeError
    | .letMemLoad valParam tokOut w addr off _ body =>
      if valParam.qty != .many || tokOut.qty != .one then
        .typeError
      else
        match evalImpArg env addr with
        | some baseAddr =>
          match mem.load w (effMemAddr baseAddr off) with
          | none   => .trap .accessViolation
          | some v => evalLcnfImp fuel (env.set valParam.id v) jps mem body
        | none => .typeError
    | .letMemStore tokOut w addr off val _ body =>
      if tokOut.qty != .one then
        .typeError
      else
        match evalImpArg env addr, evalImpArg env val with
        | some baseAddr, some v =>
          match mem.store w (effMemAddr baseAddr off) v with
          | none      => .trap .accessViolation
          | some mem' => evalLcnfImp fuel env jps mem' body
        | _, _ => .typeError
    | .assertGuard cond lhs rhs errCode _ body =>
      match evalImpArg env lhs, evalImpArg env rhs with
      | some lv, some rv =>
        if evalJcc64 cond lv rv then
          evalLcnfImp fuel env jps mem body
        else
          .abort errCode mem
      | _, _ => .typeError
    | .jpDecl jpId params jpBody body =>
      let entry : ImpJpEntry := { jpId, params, declEnv := env, jpBody, isLoop := false }
      evalLcnfImp fuel env (entry :: jps) mem body
    | .jpLoop jpId params initArgs loopBody =>
      match bindImpJpParams env env params initArgs with
      | none      => .typeError
      | some env1 =>
        let entry : ImpJpEntry := { jpId, params, declEnv := env, jpBody := loopBody, isLoop := true }
        evalLcnfImp fuel env1 (entry :: jps) mem loopBody
    | .jmp jpId args =>
      match findImpJpWithTail jpId jps with
      | none => .typeError
      | some (entry, tailJps) =>
        match bindImpJpParams env entry.declEnv entry.params args with
        | none      => .typeError
        | some env' =>
          let nextJps := if entry.isLoop then entry :: tailJps else tailJps
          evalLcnfImp fuel env' nextJps mem entry.jpBody
    | .ifCond cond lhs rhs thenBranch elseBranch =>
      match evalImpArg env lhs, evalImpArg env rhs with
      | some lv, some rv =>
        if evalJcc64 cond lv rv then
          evalLcnfImp fuel env jps mem thenBranch
        else
          evalLcnfImp fuel env jps mem elseBranch
      | _, _ => .typeError
    | .casesTag scrut arms defaultArm =>
      match evalImpArg env scrut with
      | none => .typeError
      | some tagVal =>
        match arms.find? (fun p => p.1 == tagVal) with
        | some (_, armCode) => evalLcnfImp fuel env jps mem armCode
        | none              => evalLcnfImp fuel env jps mem defaultArm
    | .abortWith errCode _ =>
      .abort errCode mem
    | .ret retVal _ =>
      match evalImpArg env retVal with
      | some v => .ok v mem
      | none   => .typeError

/-- Populate scalar-only `ImpEnv` for top-level `LcnfFun.params`. -/
def initImpFunEnvAux (env : ImpEnv) : List LcnfParam → List UInt64 → Option ImpEnv
  | [], [] => some env
  | p :: ps, args =>
    match p.qty with
    | .zero | .one => initImpFunEnvAux env ps args
    | .many =>
      match args with
      | v :: vs => initImpFunEnvAux (env.set p.id v) ps vs
      | []      => none
  | [], _ :: _ => none

def initImpFunEnv (params : List LcnfParam) (argVals : List UInt64) : Option ImpEnv :=
  initImpFunEnvAux ImpEnv.empty params argVals

/-- Top-level imperative single-threaded evaluation of an `LcnfFun`. -/
def evalLcnfImpFun (fuel : Nat) (f : LcnfFun) (argVals : List UInt64) (mem0 : GuestMem) : LcnfOutcome :=
  match initImpFunEnv f.params argVals with
  | none     => .typeError
  | some env => evalLcnfImp fuel env [] mem0 f.body

/-- Relation tying functional `LcnfEnv` to imperative `(ImpEnv, GuestMem)`:
    - Every live `.many` variable matches `LcnfVal.u64`, and
    - The unique live `.one` token `liveTok` holds the EXACT current in-place `GuestMem`! -/
def EnvRelImp (manyVars : List Nat) (liveTok : Nat)
    (env : LcnfEnv) (impEnv : ImpEnv) (mem : GuestMem) : Prop :=
  (∀ id ∈ manyVars, env id = (impEnv id).map LcnfVal.u64) ∧
  env liveTok = some (.memTok mem)

/-- Pairwise join-point correspondence between functional `LcnfJpEnv` and imperative `ImpJpEnv`. -/
inductive JpRelImp : List JpSig → LcnfJpEnv → ImpJpEnv → Prop where
  | nil : JpRelImp [] [] []
  | cons {sig : JpSig} {sigs : List JpSig}
      {e₁ : LcnfJpEntry} {e₂ : ImpJpEntry} {jps₁ : LcnfJpEnv} {jps₂ : ImpJpEnv} :
      e₁.jpId = sig.jpId →
      e₂.jpId = sig.jpId →
      e₁.params = sig.params →
      e₂.params = sig.params →
      e₁.jpBody = e₂.jpBody →
      e₁.isLoop = e₂.isLoop →
      noDupNat (sig.params.map (·.id)) = true →
      (∀ p ∈ sig.params, p.qty = .zero → p.id ∉ sig.manyVars) →
      (∀ p ∈ sig.params, p.qty = .one → p.id ∉ sig.manyVars) →
      (∀ id ∈ sig.manyVars, e₁.declEnv id = (e₂.declEnv id).map LcnfVal.u64) →
      (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
        checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
          (if e₁.isLoop then sig :: sigs else sigs) e₁.jpBody = true) →
      JpRelImp sigs jps₁ jps₂ →
      JpRelImp (sig :: sigs) (e₁ :: jps₁) (e₂ :: jps₂)

private theorem evalArgU64_eq_imp {manyVars : List Nat} {liveTok : Nat}
    {env : LcnfEnv} {impEnv : ImpEnv} {mem : GuestMem}
    (hrel : EnvRelImp manyVars liveTok env impEnv mem) {a : LcnfArg}
    (ha : checkManyArg manyVars a = true) :
    evalArgU64 env a = evalImpArg impEnv a := by
  cases a with
  | var id =>
    simp only [checkManyArg, list_contains_true_iff] at ha
    have heq := hrel.1 id ha
    simp only [evalArgU64, evalArg, evalImpArg, heq]
    cases impEnv id <;> rfl
  | litU64 v => rfl
  | erased => simp [checkManyArg] at ha

private theorem evalArgMem_eq_imp {manyVars : List Nat} {liveTok : Nat}
    {env : LcnfEnv} {impEnv : ImpEnv} {mem : GuestMem}
    (hrel : EnvRelImp manyVars liveTok env impEnv mem) {a : LcnfArg}
    (ha : checkOneArg liveTok a = true) :
    evalArgMem env a = some mem := by
  cases a with
  | var id =>
    simp only [checkOneArg, beq_iff_eq] at ha
    subst ha
    simp [evalArgMem, evalArg, hrel.2]
  | litU64 _ | erased => simp [checkOneArg] at ha

private theorem bindJpParams_relImp_gen
    {manyVars : List Nat} {liveTok tokP : Nat}
    {cur : LcnfEnv} {curImp : ImpEnv} {mem : GuestMem}
    (hcur : EnvRelImp manyVars liveTok cur curImp mem) :
    ∀ (ps : List LcnfParam) (as : List LcnfArg)
      (b : LcnfEnv) (bImp : ImpEnv) (keepMany : List Nat),
      (∀ id ∈ keepMany, b id = (bImp id).map LcnfVal.u64) →
      (b tokP = some (.memTok mem) ∨ ∃ p ∈ ps, p.qty = .one ∧ p.id = tokP) →
      noDupNat (ps.map (·.id)) = true →
      (∀ p ∈ ps, p.qty = .zero → p.id ∉ keepMany) →
      (∀ p ∈ ps, p.qty = .one → p.id ∉ keepMany ∧ p.id = tokP) →
      (∀ p ∈ ps, p.qty ≠ .one → p.id ≠ tokP) →
      checkJpArgs manyVars liveTok ps as = true →
      match bindJpParams cur b ps as, bindImpJpParams curImp bImp ps as with
      | none, none => True
      | some e', some i' =>
        EnvRelImp (manyParamIds ps ++ keepMany) tokP e' i' mem
      | _, _ => False := by
  intro ps
  induction ps with
  | nil =>
    intro as b bImp keepMany hbMany htok _ _ _ _ hck
    cases as with
    | nil =>
      rcases htok with hmem | ⟨p, hp, _⟩
      · exact ⟨hbMany, hmem⟩
      · cases hp
    | cons _ _ => simp [checkJpArgs] at hck
  | cons p rest ih =>
    intro as b bImp keepMany hbMany htok hnd hz ho hneTok hck
    cases as with
    | nil => simp [checkJpArgs] at hck
    | cons a as' =>
      simp only [List.map_cons] at hnd
      obtain ⟨hpNotInRest, hndRest⟩ := not_mem_of_noDupNat_cons hnd
      simp only [checkJpArgs, Bool.and_eq_true] at hck
      obtain ⟨hokA, hckRest⟩ := hck
      cases hq : p.qty with
      | zero =>
        simp only [bindJpParams, bindImpJpParams, hq]
        have hzSelf : p.id ∉ keepMany := hz p (List.mem_cons_self ..) hq
        have hpNeTok : p.id ≠ tokP := hneTok p (List.mem_cons_self ..) (by rw [hq]; decide)
        have hbMany' : ∀ id ∈ keepMany,
            (b.set p.id ((evalArg cur a).getD .erased)) id = (bImp id).map LcnfVal.u64 := by
          intro id hid
          rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hzSelf hid)]
          exact hbMany id hid
        have htok' : (b.set p.id ((evalArg cur a).getD .erased)) tokP = some (.memTok mem) ∨
            ∃ q ∈ rest, q.qty = .one ∧ q.id = tokP := by
          rcases htok with hmem | ⟨q, hqM, hqo, hqid⟩
          · left; rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hpNeTok)]; exact hmem
          · rcases List.mem_cons.mp hqM with rfl | hqR
            · rw [hq] at hqo; cases hqo
            · exact Or.inr ⟨q, hqR, hqo, hqid⟩
        have hsub := ih as' _ bImp keepMany hbMany' htok' hndRest
          (fun q hqM => hz q (List.mem_cons_of_mem p hqM))
          (fun q hqM => ho q (List.mem_cons_of_mem p hqM))
          (fun q hqM => hneTok q (List.mem_cons_of_mem p hqM))
          hckRest
        cases h1 : bindJpParams cur (b.set p.id ((evalArg cur a).getD .erased)) rest as' <;>
          cases h2 : bindImpJpParams curImp bImp rest as'
        all_goals simp only [h1, h2] at hsub ⊢
        refine ⟨fun id hid => hsub.1 id ?_, hsub.2⟩
        simpa [manyParamIds, manyParams, List.filter_cons, hq] using hid
      | one =>
        simp only [hq] at hokA
        have hmA : evalArgMem cur a = some mem := evalArgMem_eq_imp hcur hokA
        simp only [bindJpParams, bindImpJpParams, hq, hmA]
        obtain ⟨hoSelf, hpEqTok⟩ := ho p (List.mem_cons_self ..) hq
        have hbMany' : ∀ id ∈ keepMany,
            (b.set p.id (.memTok mem)) id = (bImp id).map LcnfVal.u64 := by
          intro id hid
          rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hoSelf hid)]
          exact hbMany id hid
        have htok' : (b.set p.id (.memTok mem)) tokP = some (.memTok mem) ∨
            ∃ q ∈ rest, q.qty = .one ∧ q.id = tokP := by
          left; rw [← hpEqTok]; simp
        have hsub := ih as' (b.set p.id (.memTok mem)) bImp keepMany hbMany' htok' hndRest
          (fun q hqM => hz q (List.mem_cons_of_mem p hqM))
          (fun q hqM => ho q (List.mem_cons_of_mem p hqM))
          (fun q hqM => hneTok q (List.mem_cons_of_mem p hqM))
          hckRest
        cases h1 : bindJpParams cur (b.set p.id (.memTok mem)) rest as' <;>
          cases h2 : bindImpJpParams curImp bImp rest as'
        all_goals simp only [h1, h2] at hsub ⊢
        refine ⟨fun id hid => hsub.1 id ?_, hsub.2⟩
        simpa [manyParamIds, manyParams, List.filter_cons, hq] using hid
      | many =>
        simp only [hq] at hokA
        have huA : evalArgU64 cur a = evalImpArg curImp a := evalArgU64_eq_imp hcur hokA
        simp only [bindJpParams, bindImpJpParams, hq, huA]
        cases hu : evalImpArg curImp a with
        | none => trivial
        | some u =>
          have hpNeTok : p.id ≠ tokP := hneTok p (List.mem_cons_self ..) (by rw [hq]; decide)
          have hbMany' : ∀ id ∈ p.id :: keepMany,
              (b.set p.id (.u64 u)) id = ((bImp.set p.id u) id).map LcnfVal.u64 := by
            intro id hid
            rcases List.mem_cons.mp hid with rfl | hid'
            · simp
            · by_cases heq : id = p.id
              · subst heq; simp
              · rw [LcnfEnv.set_ne _ _ _ _ heq, ImpEnv.set_ne _ _ _ _ heq]
                exact hbMany id hid'
          have htok' : (b.set p.id (.u64 u)) tokP = some (.memTok mem) ∨
              ∃ q ∈ rest, q.qty = .one ∧ q.id = tokP := by
            rcases htok with hmem | ⟨q, hqM, hqo, hqid⟩
            · left; rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hpNeTok)]; exact hmem
            · rcases List.mem_cons.mp hqM with rfl | hqR
              · rw [hq] at hqo; cases hqo
              · exact Or.inr ⟨q, hqR, hqo, hqid⟩
          have hz' : ∀ q ∈ rest, q.qty = .zero → q.id ∉ p.id :: keepMany := by
            intro q hqM hqz hm
            rcases List.mem_cons.mp hm with heq | hm'
            · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
            · exact hz q (List.mem_cons_of_mem p hqM) hqz hm'
          have ho' : ∀ q ∈ rest, q.qty = .one → q.id ∉ p.id :: keepMany ∧ q.id = tokP := by
            intro q hqM hqo
            obtain ⟨hnm, heqt⟩ := ho q (List.mem_cons_of_mem p hqM) hqo
            refine ⟨fun hm => ?_, heqt⟩
            rcases List.mem_cons.mp hm with heq | hm'
            · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
            · exact hnm hm'
          have hsub := ih as' (b.set p.id (.u64 u)) (bImp.set p.id u) (p.id :: keepMany)
            hbMany' htok' hndRest hz' ho'
            (fun q hqM => hneTok q (List.mem_cons_of_mem p hqM)) hckRest
          cases h1 : bindJpParams cur (b.set p.id (.u64 u)) rest as' <;>
            cases h2 : bindImpJpParams curImp (bImp.set p.id u) rest as'
          all_goals simp only [h1, h2] at hsub ⊢
          refine ⟨fun id hid => hsub.1 id ?_, hsub.2⟩
          simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true,
            ↓reduceIte, List.map_cons, List.mem_cons, List.mem_append] at hid ⊢
          rcases hid with (rfl | h1') | h2'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1'
          · exact Or.inr (Or.inr h2')

private theorem bindJpParams_relImp
    {manyVars : List Nat} {liveTok tokP : Nat}
    {cur base : LcnfEnv} {curImp baseImp : ImpEnv} {mem : GuestMem}
    (hcur : EnvRelImp manyVars liveTok cur curImp mem)
    {params : List LcnfParam} {args : List LcnfArg} {outerMany : List Nat}
    (hbase : ∀ id ∈ outerMany, base id = (baseImp id).map LcnfVal.u64)
    (hnd : noDupNat (params.map (·.id)) = true)
    (huniq : uniqueOneParamId? params = some tokP)
    (hz : ∀ p ∈ params, p.qty = .zero → p.id ∉ outerMany)
    (ho : ∀ p ∈ params, p.qty = .one → p.id ∉ outerMany)
    (hck : checkJpArgs manyVars liveTok params args = true) :
    match bindJpParams cur base params args, bindImpJpParams curImp baseImp params args with
    | none, none => True
    | some e', some i' => EnvRelImp (manyParamIds params ++ outerMany) tokP e' i' mem
    | _, _ => False := by
  obtain ⟨pTok, hpTokMem, hpTokQty, hpTokId⟩ := uniqueOneParamId_mem huniq
  apply bindJpParams_relImp_gen hcur params args base baseImp outerMany hbase
    (Or.inr ⟨pTok, hpTokMem, hpTokQty, hpTokId⟩) hnd hz
    (fun p hp hqo => ⟨ho p hp hqo, uniqueOneParamId_eq_of_mem huniq hp hqo⟩)
    (fun p hp hne heq => by
      have hpEq := noDupNat_param_inj hnd hp hpTokMem (heq.trans hpTokId.symm)
      subst hpEq
      exact hne hpTokQty)
    hck

private theorem findJpWithTail_relImp {jpSigs : List JpSig} {jps₁ : LcnfJpEnv} {jps₂ : ImpJpEnv}
    (hrel : JpRelImp jpSigs jps₁ jps₂) {jpId : Nat} {sig : JpSig}
    (hsig : jpSigs.find? (fun s => s.jpId == jpId) = some sig) :
    ∃ e₁ tail₁ e₂ tail₂ sigsTail,
      findJpWithTail jpId jps₁ = some (e₁, tail₁) ∧
      findImpJpWithTail jpId jps₂ = some (e₂, tail₂) ∧
      e₁.jpId = sig.jpId ∧ e₂.jpId = sig.jpId ∧
      e₁.params = sig.params ∧ e₂.params = sig.params ∧
      e₁.jpBody = e₂.jpBody ∧ e₁.isLoop = e₂.isLoop ∧
      noDupNat (sig.params.map (·.id)) = true ∧
      (∀ p ∈ sig.params, p.qty = .zero → p.id ∉ sig.manyVars) ∧
      (∀ p ∈ sig.params, p.qty = .one → p.id ∉ sig.manyVars) ∧
      (∀ id ∈ sig.manyVars, e₁.declEnv id = (e₂.declEnv id).map LcnfVal.u64) ∧
      (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
        checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
          (if e₁.isLoop then sig :: sigsTail else sigsTail) e₁.jpBody = true) ∧
      JpRelImp (if e₁.isLoop then sig :: sigsTail else sigsTail)
        (if e₁.isLoop then e₁ :: tail₁ else tail₁)
        (if e₂.isLoop then e₂ :: tail₂ else tail₂) := by
  induction hrel with
  | nil => simp at hsig
  | @cons s sigs e₁ e₂ jt₁ jt₂ he1 he2 hp1 hp2 hbd hlp hnd hz ho hdecl hbody hrest ih =>
    simp only [List.find?] at hsig
    cases hmatch : (s.jpId == jpId) with
    | true =>
      simp only [hmatch, Option.some.injEq] at hsig
      subst hsig
      have hm1 : (e₁.jpId == jpId) = true := by rw [he1]; exact hmatch
      have hm2 : (e₂.jpId == jpId) = true := by rw [he2]; exact hmatch
      refine ⟨e₁, jt₁, e₂, jt₂, sigs, by simp [findJpWithTail, hm1],
        by simp [findImpJpWithTail, hm2], he1, he2, hp1, hp2, hbd, hlp, hnd, hz, ho, hdecl, hbody, ?_⟩
      rw [← hlp]
      cases hlp' : e₁.isLoop with
      | false => simpa [hlp'] using hrest
      | true =>
        simp only [hlp', ↓reduceIte]
        exact .cons he1 he2 hp1 hp2 hbd hlp hnd hz ho hdecl (by simpa [hlp'] using hbody) hrest
    | false =>
      simp only [hmatch] at hsig
      have hm1 : (e₁.jpId == jpId) = false := by rw [he1]; exact hmatch
      have hm2 : (e₂.jpId == jpId) = false := by rw [he2]; exact hmatch
      obtain ⟨r1, t1, r2, t2, st, hf1, hf2, rest⟩ := ih hsig
      exact ⟨r1, t1, r2, t2, st, by simp [findJpWithTail, hm1, hf1],
        by simp [findImpJpWithTail, hm2, hf2], rest⟩

/-- **Universal Linear State-Token Conservation Theorem (`checkLinearToken_sound`):**
    For EVERY `fuel`, EVERY `LcnfCode` passing `checkQttLinearCode`, and EVERY functional/imperative
    environment pair satisfying `EnvRelImp`, pure functional `GuestMem` token threading (`evalLcnf`)
    produces the EXACT SAME outcome (bit-for-bit identical `.ok`, `.abort`, `.trap`, `.outOfFuel`)
    as single-threaded in-place `GuestMem` mutation (`evalLcnfImp`) with zero tokens in `ImpEnv`! -/
theorem checkLinearToken_sound :
    ∀ (fuel : Nat) (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig)
      (env : LcnfEnv) (impEnv : ImpEnv) (jps : LcnfJpEnv) (impJps : ImpJpEnv)
      (mem : GuestMem) (code : LcnfCode),
      checkQttLinearCode manyVars liveTok jpSigs code = true →
      EnvRelImp manyVars liveTok env impEnv mem →
      JpRelImp jpSigs jps impJps →
      evalLcnf fuel env jps code = evalLcnfImp fuel impEnv impJps mem code := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro manyVars liveTok jpSigs env impEnv jps impJps mem code hck hrel hjps
    cases code with
    | letVal param rhs body =>
      simp only [checkQttLinearCode] at hck
      cases hq : param.qty with
      | zero =>
        simp only [hq, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
          list_contains_false_iff] at hck
        obtain ⟨⟨⟨_, hnotMany⟩, hneTok⟩, hckBody⟩ := hck
        simp only [evalLcnf, evalLcnfImp, hq]
        have hrel' : ∀ v, EnvRelImp manyVars liveTok (env.set param.id v) impEnv mem := fun v => by
          refine ⟨fun id hid => ?_, ?_⟩
          · rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hnotMany hid)]; exact hrel.1 id hid
          · rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hneTok)]; exact hrel.2
        exact ih manyVars liveTok jpSigs _ impEnv jps impJps mem body hckBody (hrel' _) hjps
      | one =>
        cases rhs with
        | arg a =>
          simp only [hq, Bool.and_eq_true, Bool.not_eq_true',
            list_contains_false_iff] at hck
          obtain ⟨⟨hckA, hnotMany⟩, hckBody⟩ := hck
          have hmA := evalArgMem_eq_imp hrel hckA
          simp only [evalLcnf, evalLcnfImp, hq, hmA]
          have hrel' : EnvRelImp manyVars param.id (env.set param.id (.memTok mem)) impEnv mem := by
            refine ⟨fun id hid => ?_, by simp⟩
            rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hnotMany hid)]
            exact hrel.1 id hid
          exact ih manyVars param.id jpSigs _ impEnv jps impJps mem body hckBody hrel' hjps
        | primOp _ _ _ | endian _ _ | erasedProof => simp [hq] at hck
      | many =>
        simp only [hq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hck
        obtain ⟨⟨hckRhs, hneTok⟩, hckBody⟩ := hck
        simp only [evalLcnf, evalLcnfImp, hq]
        have mkRel : ∀ u, EnvRelImp (param.id :: manyVars) liveTok
            (env.set param.id (.u64 u)) (impEnv.set param.id u) mem := fun u =>
          ⟨fun id hid => by
            rcases List.mem_cons.mp hid with rfl | hid'
            · simp
            · by_cases heq : id = param.id
              · subst heq; simp
              · rw [LcnfEnv.set_ne _ _ _ _ heq, ImpEnv.set_ne _ _ _ _ heq]
                exact hrel.1 id hid',
           by rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hneTok)]; exact hrel.2⟩
        cases rhs with
        | arg a =>
          simp only [checkManyRhs] at hckRhs
          dsimp only
          rw [evalArgU64_eq_imp hrel hckRhs]
          cases evalImpArg impEnv a with
          | none => rfl
          | some u =>
            exact ih (param.id :: manyVars) liveTok jpSigs _ _ jps impJps mem body
              hckBody (mkRel u) hjps
        | primOp op l r =>
          simp only [checkManyRhs, Bool.and_eq_true] at hckRhs
          dsimp only
          rw [evalArgU64_eq_imp hrel hckRhs.1, evalArgU64_eq_imp hrel hckRhs.2]
          cases evalImpArg impEnv l <;> cases evalImpArg impEnv r
          all_goals dsimp only
          all_goals try rfl
          cases evalPrimOp op _ _ with
          | none => rfl
          | some res =>
            exact ih (param.id :: manyVars) liveTok jpSigs _ _ jps impJps mem body
              hckBody (mkRel res) hjps
        | endian k a =>
          simp only [checkManyRhs] at hckRhs
          dsimp only
          rw [evalArgU64_eq_imp hrel hckRhs]
          cases evalImpArg impEnv a with
          | none => rfl
          | some u =>
            exact ih (param.id :: manyVars) liveTok jpSigs _ _ jps impJps mem body
              hckBody (mkRel (evalEndian k u)) hjps
        | erasedProof => simp [checkManyRhs] at hckRhs
    | letMemLoad valParam tokOut w addr off tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        Bool.not_eq_true', list_contains_false_iff] at hck
      obtain ⟨⟨⟨⟨⟨⟨hvq, htq⟩, hneVT⟩, hckAddr⟩, hckTok⟩, htokNotMany⟩, hckBody⟩ := hck
      simp only [evalLcnf, evalLcnfImp, hvq, htq, bne_self_eq_false, Bool.or_self, ↓reduceIte]
      rw [evalArgU64_eq_imp hrel hckAddr, evalArgMem_eq_imp hrel hckTok]
      cases evalImpArg impEnv addr with
      | none => rfl
      | some baseAddr =>
        dsimp only
        cases mem.load w (effMemAddr baseAddr off) with
        | none => rfl
        | some v =>
          dsimp only
          have hrel' : EnvRelImp (valParam.id :: manyVars) tokOut.id
              ((env.set valParam.id (.u64 v)).set tokOut.id (.memTok mem))
              (impEnv.set valParam.id v) mem := by
            refine ⟨fun id hid => ?_, by simp⟩
            rcases List.mem_cons.mp hid with rfl | hid'
            · rw [LcnfEnv.set_ne _ _ _ _ hneVT]; simp
            · have hneT : id ≠ tokOut.id := fun h => by subst h; exact htokNotMany hid'
              rw [LcnfEnv.set_ne _ _ _ _ hneT]
              by_cases heq : id = valParam.id
              · subst heq; simp
              · rw [LcnfEnv.set_ne _ _ _ _ heq, ImpEnv.set_ne _ _ _ _ heq]
                exact hrel.1 id hid'
          exact ih (valParam.id :: manyVars) tokOut.id jpSigs _ _ jps impJps mem body
            hckBody hrel' hjps
    | letMemStore tokOut w addr off val tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        list_contains_false_iff] at hck
      obtain ⟨⟨⟨⟨⟨htq, hckAddr⟩, hckVal⟩, hckTok⟩, htokNotMany⟩, hckBody⟩ := hck
      simp only [evalLcnf, evalLcnfImp, htq, bne_self_eq_false, ↓reduceIte]
      rw [evalArgU64_eq_imp hrel hckAddr, evalArgU64_eq_imp hrel hckVal,
          evalArgMem_eq_imp hrel hckTok]
      cases evalImpArg impEnv addr <;> cases evalImpArg impEnv val
      all_goals dsimp only
      all_goals try rfl
      cases mem.store w (effMemAddr _ off) _ with
      | none => rfl
      | some mem' =>
        dsimp only
        have hrel' : EnvRelImp manyVars tokOut.id (env.set tokOut.id (.memTok mem')) impEnv mem' := by
          refine ⟨fun id hid => ?_, by simp⟩
          rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact htokNotMany hid)]
          exact hrel.1 id hid
        exact ih manyVars tokOut.id jpSigs _ impEnv jps impJps mem' body hckBody hrel' hjps
    | assertGuard cond lhs rhs errCode tok body =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨hckL, hckR⟩, hckT⟩, hckBody⟩ := hck
      simp only [evalLcnf, evalLcnfImp]
      rw [evalArgU64_eq_imp hrel hckL, evalArgU64_eq_imp hrel hckR,
          evalArgMem_eq_imp hrel hckT]
      cases evalImpArg impEnv lhs <;> cases evalImpArg impEnv rhs
      all_goals dsimp only
      all_goals try rfl
      cases evalJcc64 cond _ _
      · rfl
      · exact ih manyVars liveTok jpSigs env impEnv jps impJps mem body hckBody hrel hjps
    | jpDecl jpId params jpBody body =>
      simp only [checkQttLinearCode] at hck
      cases hjp : checkJpParams manyVars params with
      | none => simp [hjp] at hck
      | some tokP =>
        simp only [hjp, Bool.and_eq_true] at hck
        obtain ⟨hckJp, hckBody⟩ := hck
        obtain ⟨hnd, huniq, hz, ho, _⟩ := checkJpParams_spec hjp
        simp only [evalLcnf, evalLcnfImp]
        let sig : JpSig := { jpId, params, manyVars }
        have hjps' : JpRelImp (sig :: jpSigs)
            ({ jpId, params, declEnv := env, jpBody, isLoop := false } :: jps)
            ({ jpId, params, declEnv := impEnv, jpBody, isLoop := false } :: impJps) :=
          .cons rfl rfl rfl rfl rfl rfl hnd hz ho hrel.1 ⟨tokP, huniq, hckJp⟩ hjps
        exact ih manyVars liveTok (sig :: jpSigs) env impEnv _ _ mem body hckBody hrel hjps'
    | jpLoop jpId params initArgs loopBody =>
      simp only [checkQttLinearCode] at hck
      cases hjp : checkJpParams manyVars params with
      | none => simp [hjp] at hck
      | some tokP =>
        simp only [hjp, Bool.and_eq_true] at hck
        obtain ⟨hckArgs, hckLoop⟩ := hck
        obtain ⟨hnd, huniq, hz, ho, _⟩ := checkJpParams_spec hjp
        simp only [evalLcnf, evalLcnfImp]
        have hbind := bindJpParams_relImp hrel hrel.1 hnd huniq hz ho hckArgs
        cases h1 : bindJpParams env env params initArgs <;>
          cases h2 : bindImpJpParams impEnv impEnv params initArgs
        all_goals simp only [h1, h2] at hbind ⊢
        let sig : JpSig := { jpId, params, manyVars }
        have hjps' : JpRelImp (sig :: jpSigs)
            ({ jpId, params, declEnv := env, jpBody := loopBody, isLoop := true } :: jps)
            ({ jpId, params, declEnv := impEnv, jpBody := loopBody, isLoop := true } :: impJps) :=
          .cons rfl rfl rfl rfl rfl rfl hnd hz ho hrel.1 ⟨tokP, huniq, hckLoop⟩ hjps
        exact ih (manyParamIds params ++ manyVars) tokP (sig :: jpSigs) _ _ _ _ mem loopBody
          hckLoop hbind hjps'
    | jmp jpId args =>
      simp only [checkQttLinearCode] at hck
      cases hsig : jpSigs.find? (fun s => s.jpId == jpId) with
      | none => simp [hsig] at hck
      | some sig =>
        simp only [hsig] at hck
        obtain ⟨e₁, tail₁, e₂, tail₂, sigsTail, hf1, hf2, he1, he2, hp1, hp2, hbd, hlp,
                hnd, hz, ho, hdecl, ⟨tokP, huniq, hckJpBody⟩, hjpsNext⟩ :=
          findJpWithTail_relImp hjps hsig
        simp only [evalLcnf, evalLcnfImp, hf1, hf2]
        rw [hp1, hp2]
        have hbind := bindJpParams_relImp hrel hdecl hnd huniq hz ho hck
        cases h1 : bindJpParams env e₁.declEnv sig.params args <;>
          cases h2 : bindImpJpParams impEnv e₂.declEnv sig.params args
        all_goals simp only [h1, h2] at hbind ⊢
        rw [← hbd]
        exact ih (manyParamIds sig.params ++ sig.manyVars) tokP
          (if e₁.isLoop then sig :: sigsTail else sigsTail)
          _ _
          (if e₁.isLoop then e₁ :: tail₁ else tail₁)
          (if e₂.isLoop then e₂ :: tail₂ else tail₂)
          mem e₁.jpBody hckJpBody hbind hjpsNext
    | ifCond cond lhs rhs t fl =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨hckL, hckR⟩, hckT⟩, hckF⟩ := hck
      simp only [evalLcnf, evalLcnfImp]
      rw [evalArgU64_eq_imp hrel hckL, evalArgU64_eq_imp hrel hckR]
      cases evalImpArg impEnv lhs <;> cases evalImpArg impEnv rhs
      all_goals dsimp only
      all_goals try rfl
      cases evalJcc64 cond _ _
      · exact ih manyVars liveTok jpSigs env impEnv jps impJps mem fl hckF hrel hjps
      · exact ih manyVars liveTok jpSigs env impEnv jps impJps mem t hckT hrel hjps
    | casesTag scrut arms defArm =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨hckS, hckArms⟩, hckDef⟩ := hck
      simp only [evalLcnf, evalLcnfImp]
      rw [evalArgU64_eq_imp hrel hckS]
      cases evalImpArg impEnv scrut with
      | none => rfl
      | some tagVal =>
        dsimp only
        cases hf : arms.find? (fun p => p.1 == tagVal) with
        | none =>
          dsimp only
          exact ih manyVars liveTok jpSigs env impEnv jps impJps mem defArm hckDef hrel hjps
        | some arm =>
          dsimp only
          have hckArm := checkQttLinearArms_find hckArms hf
          exact ih manyVars liveTok jpSigs env impEnv jps impJps mem arm.2 hckArm hrel hjps
    | abortWith errCode tok =>
      simp only [checkQttLinearCode] at hck
      simp only [evalLcnf, evalLcnfImp, evalArgMem_eq_imp hrel hck]
    | ret rv tok =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      simp only [evalLcnf, evalLcnfImp, evalArgU64_eq_imp hrel hck.1, evalArgMem_eq_imp hrel hck.2]
      cases evalImpArg impEnv rv <;> rfl

#trjitt_verify_axioms Trjitt.Lcnf.checkLinearToken_sound

private theorem initFunEnvAux_relImp (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal) (tokId : Nat) :
    ∀ (ps : List LcnfParam) (args : List UInt64) (b : LcnfEnv) (bImp : ImpEnv) (keepMany : List Nat),
      (∀ id ∈ keepMany, b id = (bImp id).map LcnfVal.u64) →
      (b tokId = some (.memTok mem0) ∨ ∃ p ∈ ps, p.qty = .one ∧ p.id = tokId) →
      noDupNat (ps.map (·.id)) = true →
      (∀ p ∈ ps, p.qty = .zero → p.id ∉ keepMany) →
      (∀ p ∈ ps, p.qty = .one → p.id ∉ keepMany ∧ p.id = tokId) →
      (∀ p ∈ ps, p.qty ≠ .one → p.id ≠ tokId) →
      match initFunEnvAux b mem0 zeroEnv ps args, initImpFunEnvAux bImp ps args with
      | none, none => True
      | some e', some i' => EnvRelImp (manyParamIds ps ++ keepMany) tokId e' i' mem0
      | _, _ => False := by
  intro ps
  induction ps with
  | nil =>
    intro args b bImp keepMany hbMany htok _ _ _ _
    cases args with
    | nil =>
      rcases htok with hmem | ⟨p, hp, _⟩
      · exact ⟨hbMany, hmem⟩
      · cases hp
    | cons _ _ => trivial
  | cons p rest ih =>
    intro args b bImp keepMany hbMany htok hnd hz ho hneTok
    simp only [List.map_cons] at hnd
    obtain ⟨hpNotInRest, hndRest⟩ := not_mem_of_noDupNat_cons hnd
    cases hq : p.qty with
    | zero =>
      simp only [initFunEnvAux, initImpFunEnvAux, hq]
      have hzSelf : p.id ∉ keepMany := hz p (List.mem_cons_self ..) hq
      have hpNeTok : p.id ≠ tokId := hneTok p (List.mem_cons_self ..) (by rw [hq]; decide)
      have hbMany' : ∀ id ∈ keepMany,
          (b.set p.id ((zeroEnv p.id).getD .erased)) id = (bImp id).map LcnfVal.u64 := by
        intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hzSelf hid)]
        exact hbMany id hid
      have htok' : (b.set p.id ((zeroEnv p.id).getD .erased)) tokId = some (.memTok mem0) ∨
          ∃ q ∈ rest, q.qty = .one ∧ q.id = tokId := by
        rcases htok with hmem | ⟨q, hqM, hqo, hqid⟩
        · left; rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hpNeTok)]; exact hmem
        · rcases List.mem_cons.mp hqM with rfl | hqR
          · rw [hq] at hqo; cases hqo
          · exact Or.inr ⟨q, hqR, hqo, hqid⟩
      have hsub := ih args _ bImp keepMany hbMany' htok' hndRest
        (fun q hqM => hz q (List.mem_cons_of_mem p hqM))
        (fun q hqM => ho q (List.mem_cons_of_mem p hqM))
        (fun q hqM => hneTok q (List.mem_cons_of_mem p hqM))
      cases h1 : initFunEnvAux (b.set p.id ((zeroEnv p.id).getD .erased)) mem0 zeroEnv rest args <;>
        cases h2 : initImpFunEnvAux bImp rest args
      all_goals simp only [h1, h2] at hsub ⊢
      refine ⟨fun id hid => hsub.1 id ?_, hsub.2⟩
      simpa [manyParamIds, manyParams, List.filter_cons, hq] using hid
    | one =>
      simp only [initFunEnvAux, initImpFunEnvAux, hq]
      obtain ⟨hoSelf, hpEqTok⟩ := ho p (List.mem_cons_self ..) hq
      have hbMany' : ∀ id ∈ keepMany,
          (b.set p.id (.memTok mem0)) id = (bImp id).map LcnfVal.u64 := by
        intro id hid
        rw [LcnfEnv.set_ne _ _ _ _ (fun h => by subst h; exact hoSelf hid)]
        exact hbMany id hid
      have htok' : (b.set p.id (.memTok mem0)) tokId = some (.memTok mem0) ∨
          ∃ q ∈ rest, q.qty = .one ∧ q.id = tokId := by
        left; rw [← hpEqTok]; simp
      have hsub := ih args (b.set p.id (.memTok mem0)) bImp keepMany hbMany' htok' hndRest
        (fun q hqM => hz q (List.mem_cons_of_mem p hqM))
        (fun q hqM => ho q (List.mem_cons_of_mem p hqM))
        (fun q hqM => hneTok q (List.mem_cons_of_mem p hqM))
      cases h1 : initFunEnvAux (b.set p.id (.memTok mem0)) mem0 zeroEnv rest args <;>
        cases h2 : initImpFunEnvAux bImp rest args
      all_goals simp only [h1, h2] at hsub ⊢
      refine ⟨fun id hid => hsub.1 id ?_, hsub.2⟩
      simpa [manyParamIds, manyParams, List.filter_cons, hq] using hid
    | many =>
      cases args with
      | nil => simp [initFunEnvAux, initImpFunEnvAux, hq]
      | cons v vs =>
        simp only [initFunEnvAux, initImpFunEnvAux, hq]
        have hpNeTok : p.id ≠ tokId := hneTok p (List.mem_cons_self ..) (by rw [hq]; decide)
        have hbMany' : ∀ id ∈ p.id :: keepMany,
            (b.set p.id (.u64 v)) id = ((bImp.set p.id v) id).map LcnfVal.u64 := by
          intro id hid
          rcases List.mem_cons.mp hid with rfl | hid'
          · simp
          · by_cases heq : id = p.id
            · subst heq; simp
            · rw [LcnfEnv.set_ne _ _ _ _ heq, ImpEnv.set_ne _ _ _ _ heq]
              exact hbMany id hid'
        have htok' : (b.set p.id (.u64 v)) tokId = some (.memTok mem0) ∨
            ∃ q ∈ rest, q.qty = .one ∧ q.id = tokId := by
          rcases htok with hmem | ⟨q, hqM, hqo, hqid⟩
          · left; rw [LcnfEnv.set_ne _ _ _ _ (Ne.symm hpNeTok)]; exact hmem
          · rcases List.mem_cons.mp hqM with rfl | hqR
            · rw [hq] at hqo; cases hqo
            · exact Or.inr ⟨q, hqR, hqo, hqid⟩
        have hz' : ∀ q ∈ rest, q.qty = .zero → q.id ∉ p.id :: keepMany := by
          intro q hqM hqz hm
          rcases List.mem_cons.mp hm with heq | hm'
          · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
          · exact hz q (List.mem_cons_of_mem p hqM) hqz hm'
        have ho' : ∀ q ∈ rest, q.qty = .one → q.id ∉ p.id :: keepMany ∧ q.id = tokId := by
          intro q hqM hqo
          obtain ⟨hnm, heqt⟩ := ho q (List.mem_cons_of_mem p hqM) hqo
          refine ⟨fun hm => ?_, heqt⟩
          rcases List.mem_cons.mp hm with heq | hm'
          · exact hpNotInRest (List.mem_map.mpr ⟨q, hqM, heq⟩)
          · exact hnm hm'
        have hsub := ih vs (b.set p.id (.u64 v)) (bImp.set p.id v) (p.id :: keepMany)
          hbMany' htok' hndRest hz' ho'
          (fun q hqM => hneTok q (List.mem_cons_of_mem p hqM))
        cases h1 : initFunEnvAux (b.set p.id (.u64 v)) mem0 zeroEnv rest vs <;>
          cases h2 : initImpFunEnvAux (bImp.set p.id v) rest vs
        all_goals simp only [h1, h2] at hsub ⊢
        refine ⟨fun id hid => hsub.1 id ?_, hsub.2⟩
        simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true,
          ↓reduceIte, List.map_cons, List.mem_cons, List.mem_append] at hid ⊢
        rcases hid with (rfl | h1') | h2'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1'
        · exact Or.inr (Or.inr h2')

/-- **Top-Level Universal Linear-State Conservation Function Theorem (`checkLinearToken_fun_sound`):**
    For ALL `LcnfFun` passing `checkQttLinearFun`, pure functional `GuestMem` token threading
    (`evalLcnfFunWithGhost`, for ANY arbitrary ghost payload `zeroEnv`) equals single-threaded
    in-place imperative execution (`evalLcnfImpFun`)! -/
theorem checkLinearToken_fun_sound
    (f : LcnfFun) (hck : checkQttLinearFun f = true)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (zeroEnv : Nat → Option LcnfVal) :
    evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv =
      evalLcnfImpFun fuel f argVals mem0 := by
  unfold checkQttLinearFun at hck
  cases hnd : noDupNat (f.params.map (·.id)) with
  | false => simp [hnd] at hck
  | true =>
    simp only [hnd, ↓reduceIte] at hck
    cases huniq : uniqueOneParamId? f.params with
    | none => simp [huniq] at hck
    | some tokId =>
      simp only [huniq] at hck
      obtain ⟨pTok, hpTokMem, hpTokQty, hpTokId⟩ := uniqueOneParamId_mem huniq
      have hinit := initFunEnvAux_relImp mem0 zeroEnv tokId f.params argVals
        LcnfEnv.empty ImpEnv.empty [] (fun _ h => by cases h)
        (Or.inr ⟨pTok, hpTokMem, hpTokQty, hpTokId⟩) hnd
        (fun _ _ _ h => by cases h)
        (fun p hp hqo => ⟨(fun h => by cases h), uniqueOneParamId_eq_of_mem huniq hp hqo⟩)
        (fun p hp hne heq => by
          have hpEq := noDupNat_param_inj hnd hp hpTokMem (heq.trans hpTokId.symm)
          subst hpEq; exact hne hpTokQty)
      unfold evalLcnfFunWithGhost evalLcnfImpFun initFunEnvWithGhost initImpFunEnv
      cases h1 : initFunEnvAux LcnfEnv.empty mem0 zeroEnv f.params argVals <;>
        cases h2 : initImpFunEnvAux ImpEnv.empty f.params argVals
      all_goals simp only [h1, h2] at hinit ⊢
      rw [List.append_nil] at hinit
      exact checkLinearToken_sound fuel (manyParamIds f.params) tokId []
        _ _ [] [] mem0 f.body hck hinit .nil

#trjitt_verify_axioms Trjitt.Lcnf.checkLinearToken_fun_sound

/-- Corollary for canonical `evalLcnfFun`: functional token threading = in-place `GuestMem` execution. -/
theorem checkLinearToken_fun_sound_default
    (f : LcnfFun) (hck : checkQttLinearFun f = true)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem) :
    evalLcnfFun fuel f argVals mem0 = evalLcnfImpFun fuel f argVals mem0 :=
  checkLinearToken_fun_sound f hck fuel argVals mem0 (fun _ => some .erased)

#trjitt_verify_axioms Trjitt.Lcnf.checkLinearToken_fun_sound_default

/-! ### 5. Non-Vacuity & Stale-Token Mutation-Sensitivity Witnesses -/

/-- A buggy non-linear program that stores `99` via `tok0` (producing `tok1`), then reads
    using the STALE consumed token `tok0` instead of `tok1`. -/
def staleTokenBugFun : LcnfFun where
  name := "stale_token_bug"
  params := [⟨0, .one⟩, ⟨1, .many⟩]
  body :=
    .letMemStore ⟨2, .one⟩ .b8 (.var 1) 0 (.litU64 99) (.var 0)
      (.letMemLoad ⟨3, .many⟩ ⟨4, .one⟩ .b8 (.var 1) 0 (.var 0)
        (.ret (.var 3) (.var 4)))

/-- A valid linear program that stores `99` via `tok0` (producing `tok1`), then reads
    using the fresh linear token `tok1`. -/
def linearWriteReadFun : LcnfFun where
  name := "linear_write_read"
  params := [⟨0, .zero⟩, ⟨1, .one⟩, ⟨2, .many⟩]
  body :=
    .letVal ⟨10, .zero⟩ .erasedProof
      (.letMemStore ⟨3, .one⟩ .b8 (.var 2) 0 (.litU64 99) (.var 1)
        (.letMemLoad ⟨4, .many⟩ ⟨5, .one⟩ .b8 (.var 2) 0 (.var 3)
          (.ret (.var 4) (.var 5))))

/-- Mutation-sensitivity witness: `checkQttLinearFun` accepts `linearWriteReadFun` and
    strictly REJECTS `staleTokenBugFun` (which attempts to reuse consumed `tok0`). -/
theorem staleToken_rejected :
    checkQttLinearFun linearWriteReadFun = true ∧
    checkQttLinearFun staleTokenBugFun = false ∧
    checkLinearToken 1 linearWriteReadFun.body [2] = true ∧
    checkLinearToken 0 staleTokenBugFun.body [1] = false := by
  decide

#trjitt_verify_axioms Trjitt.Lcnf.staleToken_rejected

end Trjitt.Lcnf

