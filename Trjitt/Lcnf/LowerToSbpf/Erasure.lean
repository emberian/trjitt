import Trjitt.Lcnf.LowerToSbpf.Function

/-!
# Erasing `.zero` binders does not change the bytecode

`compileLcnfToSbpf_zero_erasure`: for a checked function, the program compiled from the function
with its `.zero` binders, parameters and arguments removed is the program compiled from the
function itself.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-! ### 10. Zero-Cost QTT Erasure Bytecode Identity (`compileLcnfToSbpf_zero_erasure`) -/

private theorem manyParamIds_nonZeroParams (ps : List LcnfParam) :
    manyParamIds (nonZeroParams ps) = manyParamIds ps := by
  simp [manyParamIds, manyParams_nonZeroParams]

private theorem checkJpArgs_length {manyVars : List Nat} {liveTok : Nat} :
    ∀ {ps : List LcnfParam} {as : List LcnfArg},
      checkJpArgs manyVars liveTok ps as = true → as.length = ps.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [checkJpArgs] at h
  | [], _ :: _, h => by simp [checkJpArgs] at h
  | _ :: ps, _ :: as, h => by
    simp only [checkJpArgs, Bool.and_eq_true] at h
    simp [checkJpArgs_length h.2]

private theorem checkJpArgs_dropZero {manyVars : List Nat} {liveTok : Nat} :
    ∀ {ps : List LcnfParam} {as : List LcnfArg},
      checkJpArgs manyVars liveTok ps as = true →
      checkJpArgs manyVars liveTok (nonZeroParams ps) (dropZeroQtyArgs (ps.map (·.qty)) as) = true
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [checkJpArgs] at h
  | [], _ :: _, h => by simp [checkJpArgs] at h
  | p :: ps, a :: as, h => by
    simp only [checkJpArgs, Bool.and_eq_true] at h
    cases hq : p.qty <;>
      simp [nonZeroParams, List.filter_cons, List.map_cons, dropZeroQtyArgs, checkJpArgs, hq] at h ⊢
    · exact checkJpArgs_dropZero h
    · exact ⟨h.1, checkJpArgs_dropZero h.2⟩
    · exact ⟨h.1, checkJpArgs_dropZero h.2⟩

private theorem noDupNat_nonZeroParams {ps : List LcnfParam}
    (h : noDupNat (ps.map (·.id)) = true) :
    noDupNat ((nonZeroParams ps).map (·.id)) = true := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons] at h
    obtain ⟨hnot, hrest⟩ := not_mem_of_noDupNat_cons h
    unfold nonZeroParams at ih ⊢
    simp only [List.filter_cons]
    cases hq : p.qty with
    | zero => simpa [hq] using ih hrest
    | one | many =>
      simp only [hq, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
        List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true', list_contains_false_iff]
      refine ⟨fun hm => ?_, ih hrest⟩
      rcases List.mem_map.mp hm with ⟨q, hqM, hqid⟩
      exact hnot (List.mem_map.mpr ⟨q, (List.mem_filter.mp hqM).1, hqid⟩)

private theorem checkJpParams_nonZero {manyVars : List Nat} {ps : List LcnfParam} {tokP : Nat}
    (h : checkJpParams manyVars ps = some tokP) :
    checkJpParams manyVars (nonZeroParams ps) = some tokP := by
  obtain ⟨hnd, huniq, _, ho, _⟩ := checkJpParams_spec h
  unfold checkJpParams
  rw [noDupNat_nonZeroParams hnd, Bool.true_and]
  split
  · rw [uniqueOneParamId_nonZeroParams, huniq]
  · rename_i hneg
    exfalso; apply hneg
    rw [List.all_eq_true]
    intro p hp
    have hpf := List.mem_filter.mp hp
    cases hq : p.qty with
    | zero => simp [hq] at hpf
    | one =>
      simp only [hq, Bool.not_eq_true', list_contains_false_iff]
      exact ho p hpf.1 hq
    | many => simp [hq]

private def eraseZeroJpSigs (sigs : List JpSig) : List JpSig :=
  sigs.map fun s => { s with params := nonZeroParams s.params }

private theorem find_eraseZeroJpSigs (sigs : List JpSig) (jpId : Nat) :
    (eraseZeroJpSigs sigs).find? (fun s => s.jpId == jpId) =
      (sigs.find? (fun s => s.jpId == jpId)).map (fun s => { s with params := nonZeroParams s.params }) := by
  induction sigs with
  | nil => rfl
  | cons s rest ih =>
    simp only [eraseZeroJpSigs, List.map_cons, List.find?]
    cases (s.jpId == jpId)
    · simpa [eraseZeroJpSigs] using ih
    · rfl

private theorem find_jpSigsToQtys_eq (sigs : List JpSig) (jpId : Nat) :
    (jpSigsToQtys sigs).find? (fun p => p.1 == jpId) =
      (sigs.find? (fun s => s.jpId == jpId)).map (fun s => (s.jpId, s.params.map (·.qty))) := by
  induction sigs with
  | nil => rfl
  | cons s rest ih =>
    simp only [jpSigsToQtys, List.map_cons, List.find?]
    cases (s.jpId == jpId)
    · simpa [jpSigsToQtys] using ih
    · rfl

mutual
private theorem checkQttLinearCode_eraseZero :
    ∀ (c : LcnfCode) (manyVars : List Nat) (liveTok : Nat) (sigs : List JpSig),
      checkQttLinearCode manyVars liveTok sigs c = true →
      checkQttLinearCode manyVars liveTok (eraseZeroJpSigs sigs)
        (eraseZeroQtyCode (jpSigsToQtys sigs) c) = true
  | .letVal p rhs body, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode] at h
    cases hq : p.qty with
    | zero =>
      simp only [hq, Bool.and_eq_true] at h
      simp only [eraseZeroQtyCode, hq, beq_self_eq_true, ↓reduceIte]
      exact checkQttLinearCode_eraseZero body manyVars liveTok sigs h.2
    | one =>
      cases rhs with
      | arg a =>
        simp only [hq, Bool.and_eq_true] at h
        simp only [eraseZeroQtyCode, hq, beq_iff_eq, reduceCtorEq, ↓reduceIte, checkQttLinearCode,
          Bool.and_eq_true]
        exact ⟨h.1, checkQttLinearCode_eraseZero body manyVars p.id sigs h.2⟩
      | _ => simp [hq] at h
    | many =>
      simp only [hq, Bool.and_eq_true] at h
      simp only [eraseZeroQtyCode, hq, beq_iff_eq, reduceCtorEq, ↓reduceIte, checkQttLinearCode,
        Bool.and_eq_true]
      exact ⟨h.1, checkQttLinearCode_eraseZero body (p.id :: manyVars) liveTok sigs h.2⟩
  | .letMemLoad vp tp w addr off tokIn body, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at h
    simp only [eraseZeroQtyCode, checkQttLinearCode, Bool.and_eq_true]
    exact ⟨h.1, checkQttLinearCode_eraseZero body (vp.id :: manyVars) tp.id sigs h.2⟩
  | .letMemStore tp w addr off val tokIn body, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at h
    simp only [eraseZeroQtyCode, checkQttLinearCode, Bool.and_eq_true]
    exact ⟨h.1, checkQttLinearCode_eraseZero body manyVars tp.id sigs h.2⟩
  | .assertGuard cond l r errCode tok body, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at h
    simp only [eraseZeroQtyCode, checkQttLinearCode, Bool.and_eq_true]
    exact ⟨h.1, checkQttLinearCode_eraseZero body manyVars liveTok sigs h.2⟩
  | .jpDecl jpId params jpBody body, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode] at h
    cases hjp : checkJpParams manyVars params with
    | none => simp [hjp] at h
    | some tokP =>
      simp only [hjp, Bool.and_eq_true] at h
      simp only [eraseZeroQtyCode, checkQttLinearCode, checkJpParams_nonZero hjp,
        manyParamIds_nonZeroParams, Bool.and_eq_true]
      exact ⟨checkQttLinearCode_eraseZero jpBody (manyParamIds params ++ manyVars) tokP sigs h.1,
        checkQttLinearCode_eraseZero body manyVars liveTok ({ jpId, params, manyVars } :: sigs) h.2⟩
  | .jpLoop jpId params initArgs loopBody, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode] at h
    cases hjp : checkJpParams manyVars params with
    | none => simp [hjp] at h
    | some tokP =>
      simp only [hjp, Bool.and_eq_true] at h
      simp only [eraseZeroQtyCode, checkQttLinearCode, checkJpParams_nonZero hjp,
        manyParamIds_nonZeroParams, Bool.and_eq_true]
      exact ⟨checkJpArgs_dropZero h.1,
        checkQttLinearCode_eraseZero loopBody (manyParamIds params ++ manyVars) tokP
          ({ jpId, params, manyVars } :: sigs) h.2⟩
  | .jmp jpId args, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode] at h
    cases hf : sigs.find? (fun s => s.jpId == jpId) with
    | none => simp [hf] at h
    | some sig =>
      simp only [hf] at h
      simp only [eraseZeroQtyCode, find_jpSigsToQtys_eq, hf, Option.map_some,
        checkQttLinearCode, find_eraseZeroJpSigs]
      exact checkJpArgs_dropZero h
  | .ifCond cond l r t f, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at h
    simp only [eraseZeroQtyCode, checkQttLinearCode, Bool.and_eq_true]
    exact ⟨⟨h.1.1, checkQttLinearCode_eraseZero t manyVars liveTok sigs h.1.2⟩,
      checkQttLinearCode_eraseZero f manyVars liveTok sigs h.2⟩
  | .casesTag scrut arms defArm, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at h
    simp only [eraseZeroQtyCode, checkQttLinearCode, Bool.and_eq_true]
    exact ⟨⟨h.1.1, checkQttLinearArms_eraseZero arms manyVars liveTok sigs h.1.2⟩,
      checkQttLinearCode_eraseZero defArm manyVars liveTok sigs h.2⟩
  | .abortWith _ _, _, _, _, h => h
  | .ret _ _, _, _, _, h => h
termination_by structural c => c

private theorem checkQttLinearArms_eraseZero :
    ∀ (arms : List (UInt64 × LcnfCode)) (manyVars : List Nat) (liveTok : Nat) (sigs : List JpSig),
      checkQttLinearArms manyVars liveTok sigs arms = true →
      checkQttLinearArms manyVars liveTok (eraseZeroJpSigs sigs)
        (eraseZeroQtyArms (jpSigsToQtys sigs) arms) = true
  | [], _, _, _, _ => rfl
  | (_, arm) :: rest, manyVars, liveTok, sigs, h => by
    simp only [checkQttLinearArms, Bool.and_eq_true] at h
    simp only [eraseZeroQtyArms, checkQttLinearArms, Bool.and_eq_true]
    exact ⟨checkQttLinearCode_eraseZero arm manyVars liveTok sigs h.1,
      checkQttLinearArms_eraseZero rest manyVars liveTok sigs h.2⟩
termination_by structural arms => arms
end

theorem checkQttLinearFun_eraseZero (f : LcnfFun) (h : checkQttLinearFun f = true) :
    checkQttLinearFun (eraseZeroQtyFun f) = true := by
  unfold checkQttLinearFun at h ⊢
  cases hnd : noDupNat (f.params.map (·.id)) with
  | false => simp [hnd] at h
  | true =>
    simp only [hnd, ↓reduceIte] at h
    cases hu : uniqueOneParamId? f.params with
    | none => simp [hu] at h
    | some tokId =>
      simp only [hu] at h
      simp only [eraseZeroQtyFun, noDupNat_nonZeroParams hnd, ↓reduceIte,
        uniqueOneParamId_nonZeroParams, hu, manyParamIds_nonZeroParams]
      exact checkQttLinearCode_eraseZero f.body (manyParamIds f.params) tokId [] h

private def jpParamsMatch (jpP₁ jpP₂ : List (Nat × List LcnfParam))
    (jpQtys : List (Nat × List LcnfQty)) : Prop :=
  jpP₂ = jpP₁.map (fun p => (p.1, nonZeroParams p.2)) ∧
  jpQtys = jpP₁.map (fun p => (p.1, p.2.map (·.qty)))

private theorem find_jpParamsMatch {jpP₁ jpP₂ : List (Nat × List LcnfParam)}
    {jpQtys : List (Nat × List LcnfQty)} (hm : jpParamsMatch jpP₁ jpP₂ jpQtys) (jpId : Nat) :
    match jpP₁.find? (fun p => p.1 == jpId) with
    | none =>
      jpP₂.find? (fun p => p.1 == jpId) = none ∧ jpQtys.find? (fun p => p.1 == jpId) = none
    | some (_, ps) =>
      jpP₂.find? (fun p => p.1 == jpId) = some (jpId, nonZeroParams ps) ∧
      jpQtys.find? (fun p => p.1 == jpId) = some (jpId, ps.map (·.qty)) := by
  obtain ⟨rfl, rfl⟩ := hm
  induction jpP₁ with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?]
    cases heq : (hd.1 == jpId) with
    | true =>
      have hhd : hd.1 = jpId := beq_iff_eq.mp heq
      subst hhd; simp [heq]
    | false => simp only [heq]; exact ih

mutual
private theorem liveManyVars_eraseZero (jpP₁ jpP₂ : List (Nat × List LcnfParam))
    (jpQtys : List (Nat × List LcnfQty)) (hm : jpParamsMatch jpP₁ jpP₂ jpQtys) :
    ∀ c : LcnfCode,
      liveManyVars jpP₂ (eraseZeroQtyCode jpQtys c) = liveManyVars jpP₁ c
  | .letVal p rhs body => by
    cases hq : p.qty <;>
      simp [eraseZeroQtyCode, liveManyVars, hq, liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm body]
  | .letMemLoad vp tp w addr off tokIn body => by
    simp [eraseZeroQtyCode, liveManyVars, liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm body]
  | .letMemStore tp w addr off val tokIn body => by
    simp [eraseZeroQtyCode, liveManyVars, liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm body]
  | .assertGuard cond l r errCode tok body => by
    simp [eraseZeroQtyCode, liveManyVars, liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm body]
  | .jpDecl jpId params jpBody body => by
    have hm' : jpParamsMatch ((jpId, params) :: jpP₁) ((jpId, nonZeroParams params) :: jpP₂)
        ((jpId, params.map (·.qty)) :: jpQtys) := by
      obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, rfl⟩
    simp [eraseZeroQtyCode, liveManyVars, manyParamIds_nonZeroParams,
      liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm jpBody,
      liveManyVars_eraseZero _ _ _ hm' body]
  | .jpLoop jpId params initArgs loopBody => by
    have hm' : jpParamsMatch ((jpId, params) :: jpP₁) ((jpId, nonZeroParams params) :: jpP₂)
        ((jpId, params.map (·.qty)) :: jpQtys) := by
      obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, rfl⟩
    simp [eraseZeroQtyCode, liveManyVars, manyParamIds_nonZeroParams,
      selectManyArgs_dropZeroQtyArgs, liveManyVars_eraseZero _ _ _ hm' loopBody]
  | .jmp jpId args => by
    simp only [eraseZeroQtyCode]
    have hfind := find_jpParamsMatch hm jpId
    cases hf1 : jpP₁.find? (fun p => p.1 == jpId) with
    | none => simp only [hf1] at hfind; simp [liveManyVars, hf1, hfind.1, hfind.2]
    | some pair => simp only [hf1] at hfind; simp [liveManyVars, hf1, hfind.1, hfind.2, selectManyArgs_dropZeroQtyArgs]
  | .ifCond cond l r t f => by
    simp [eraseZeroQtyCode, liveManyVars,
      liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm t,
      liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm f]
  | .casesTag scrut arms defArm => by
    simp [eraseZeroQtyCode, liveManyVars,
      liveManyVarsArms_eraseZero jpP₁ jpP₂ jpQtys hm arms,
      liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm defArm]
  | .abortWith _ _ => rfl
  | .ret _ _ => rfl
termination_by structural c => c

private theorem liveManyVarsArms_eraseZero (jpP₁ jpP₂ : List (Nat × List LcnfParam))
    (jpQtys : List (Nat × List LcnfQty)) (hm : jpParamsMatch jpP₁ jpP₂ jpQtys) :
    ∀ arms : List (UInt64 × LcnfCode),
      liveManyVarsArms jpP₂ (eraseZeroQtyArms jpQtys arms) = liveManyVarsArms jpP₁ arms
  | [] => rfl
  | (_, arm) :: rest => by
    simp [eraseZeroQtyArms, liveManyVarsArms,
      liveManyVars_eraseZero jpP₁ jpP₂ jpQtys hm arm,
      liveManyVarsArms_eraseZero jpP₁ jpP₂ jpQtys hm rest]
termination_by structural arms => arms
end

private def jpMapZeroMatch (jpM₁ jpM₂ : JpMap) (sigs : List JpSig) : Prop :=
  jpM₂ = jpM₁.map (fun j => { j with params := nonZeroParams j.params }) ∧
  sigs.map (fun s => (s.jpId, s.params)) = jpM₁.map (fun j => (j.jpId, j.params))

private theorem jpMapProtectedRegs_zeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) :
    jpMapProtectedRegs jpM₂ = jpMapProtectedRegs jpM₁ := by
  obtain ⟨rfl, _⟩ := hm
  simp [jpMapProtectedRegs, List.map_map, Function.comp_def]

private theorem jpMapToParams_zeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) :
    jpParamsMatch (jpMapToParams jpM₁) (jpMapToParams jpM₂) (jpSigsToQtys sigs) := by
  obtain ⟨rfl, hs⟩ := hm
  refine ⟨by simp [jpMapToParams, List.map_map, Function.comp_def], ?_⟩
  have hmap : sigs.map (fun s => (s.jpId, s.params.map (·.qty))) =
      (sigs.map (fun s => (s.jpId, s.params))).map (fun p => (p.1, p.2.map (·.qty))) := by
    simp [List.map_map, Function.comp_def]
  unfold jpSigsToQtys jpMapToParams
  rw [hmap, hs]

private theorem find_jpMapZeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) (jpId : Nat) :
    match jpM₁.find? (fun j => j.jpId == jpId) with
    | none =>
      jpM₂.find? (fun j => j.jpId == jpId) = none ∧
      sigs.find? (fun s => s.jpId == jpId) = none
    | some cjp =>
      jpM₂.find? (fun j => j.jpId == jpId) = some { cjp with params := nonZeroParams cjp.params } ∧
      ∃ sig, sigs.find? (fun s => s.jpId == jpId) = some sig ∧ sig.jpId = cjp.jpId ∧ sig.params = cjp.params := by
  obtain ⟨rfl, hs⟩ := hm
  induction jpM₁ generalizing sigs with
  | nil =>
    cases sigs with
    | nil => simp
    | cons _ _ => simp at hs
  | cons hd tl ih =>
    cases sigs with
    | nil => simp at hs
    | cons s srest =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨hidEq, hpEq⟩, hsRest⟩ := hs
      simp only [List.map_cons, List.find?]
      cases heq : (hd.jpId == jpId) with
      | true =>
        have hsEq : (s.jpId == jpId) = true := by rw [hidEq]; exact heq
        simp [heq, hsEq, hidEq, hpEq]
      | false =>
        have hsEq : (s.jpId == jpId) = false := by rw [hidEq]; exact heq
        simp only [heq, hsEq]
        exact ih hsRest

private theorem casesHeaderSlots_eraseZero (qtys : List (Nat × List LcnfQty)) :
    ∀ arms : List (UInt64 × LcnfCode),
      casesHeaderSlots (eraseZeroQtyArms qtys arms) = casesHeaderSlots arms
  | [] => rfl
  | (_, _) :: rest => by
    simp [eraseZeroQtyArms, casesHeaderSlots, casesHeaderSlots_eraseZero qtys rest]

mutual
theorem hasJoin_eraseZero :
    ∀ (q : List (Nat × List LcnfQty)) (c : LcnfCode), hasJoin (eraseZeroQtyCode q c) = hasJoin c
  | q, .letVal p _ body => by
    unfold eraseZeroQtyCode
    split
    · simp only [hasJoin_eraseZero q body, hasJoin]
    · simp only [hasJoin, hasJoin_eraseZero q body]
  | q, .letMemLoad _ _ _ _ _ _ body => by simp only [eraseZeroQtyCode, hasJoin, hasJoin_eraseZero q body]
  | q, .letMemStore _ _ _ _ _ _ body => by simp only [eraseZeroQtyCode, hasJoin, hasJoin_eraseZero q body]
  | q, .assertGuard _ _ _ _ _ body => by simp only [eraseZeroQtyCode, hasJoin, hasJoin_eraseZero q body]
  | _, .jpDecl .. => rfl
  | _, .jpLoop .. => rfl
  | q, .jmp _ _ => by unfold eraseZeroQtyCode; split <;> rfl
  | q, .ifCond _ _ _ t e => by
    simp only [eraseZeroQtyCode, hasJoin, hasJoin_eraseZero q t, hasJoin_eraseZero q e]
  | q, .casesTag _ arms d => by
    simp only [eraseZeroQtyCode, hasJoin, hasJoinArms_eraseZero q arms, hasJoin_eraseZero q d]
  | _, .abortWith .. => rfl
  | _, .ret .. => rfl
termination_by structural _ c => c

theorem hasJoinArms_eraseZero :
    ∀ (q : List (Nat × List LcnfQty)) (arms : List (UInt64 × LcnfCode)),
      hasJoinArms (eraseZeroQtyArms q arms) = hasJoinArms arms
  | _, [] => rfl
  | q, (_, a) :: rest => by
    simp only [eraseZeroQtyArms, hasJoinArms, hasJoin_eraseZero q a, hasJoinArms_eraseZero q rest]
termination_by structural _ arms => arms
end

private theorem paramHome_zeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) (p : Nat) : paramHome jpM₂ p = paramHome jpM₁ p := by
  obtain ⟨rfl, _⟩ := hm
  unfold paramHome
  induction jpM₁ generalizing sigs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.findSome?_cons, manyParamIds_nonZeroParams] at ih ⊢
                    simp only [List.findSome?_map, Function.comp_def, manyParamIds_nonZeroParams]

private theorem allocLoc_zeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) (pl : AllocPlan) :
    allocLoc pl jpM₂ = allocLoc pl jpM₁ := by
  have hh : paramHome jpM₂ = paramHome jpM₁ := funext (paramHome_zeroMatch hm)
  have hr : jpM₂.flatMap (·.paramRegs) = jpM₁.flatMap (·.paramRegs) := by
    obtain ⟨rfl, _⟩ := hm
    simp [List.flatMap_map]
  funext used x near avoid
  unfold allocLoc candidates wanted
  rw [hh, hr]

private theorem allocLocs_zeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) (pl : AllocPlan) :
    ∀ xs used, allocLocs pl jpM₂ xs used = allocLocs pl jpM₁ xs used
  | [], _ => rfl
  | (x, near) :: rest, used => by
    simp only [allocLocs, allocLoc_zeroMatch hm, allocLocs_zeroMatch hm pl rest]

private theorem placeLet_zeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) (pl : AllocPlan) :
    placeLet pl jpM₂ = placeLet pl jpM₁ := by
  funext regMap used x rhs
  unfold placeLet
  rw [allocLoc_zeroMatch hm]

private theorem placeLoad_zeroMatch {jpM₁ jpM₂ : JpMap} {sigs : List JpSig}
    (hm : jpMapZeroMatch jpM₁ jpM₂ sigs) (pl : AllocPlan) :
    placeLoad pl jpM₂ = placeLoad pl jpM₁ := by
  funext regMap used x w addr off
  unfold placeLoad
  rw [allocLoc_zeroMatch hm]

mutual
/-- Every `.zero` binder, parameter, and argument emits literally 0 sBPF instructions! -/
theorem compileCode_zero_erasure :
    ∀ (c : LcnfCode) (pl : AllocPlan) (manyVars : List Nat) (liveTok : Nat) (sigs : List JpSig)
      (regMap : RegMap) (jpM₁ jpM₂ : JpMap) (pc : Nat) (fall : Option Nat),
      checkQttLinearCode manyVars liveTok sigs c = true →
      jpMapZeroMatch jpM₁ jpM₂ sigs →
      compileCode pl regMap jpM₂ fall pc (eraseZeroQtyCode (jpSigsToQtys sigs) c) =
        compileCode pl regMap jpM₁ fall pc c
  | .letVal p rhs body, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode] at hck
    cases hq : p.qty with
    | zero =>
      simp only [hq, Bool.and_eq_true] at hck
      simp [eraseZeroQtyCode, compileCode, hq,
        compileCode_zero_erasure body pl manyVars liveTok sigs regMap jpM₁ jpM₂ pc fall hck.2 hm]
    | one =>
      cases rhs with
      | arg a =>
        simp only [hq, Bool.and_eq_true] at hck
        simp [eraseZeroQtyCode, compileCode, hq,
          compileCode_zero_erasure body pl manyVars p.id sigs regMap jpM₁ jpM₂ pc fall hck.2 hm]
      | _ => simp [hq] at hck
    | many =>
      simp only [hq, Bool.and_eq_true] at hck
      simp only [eraseZeroQtyCode, compileCode, hq, beq_iff_eq, reduceCtorEq, ↓reduceIte, bind, Except.bind]
      rw [liveManyVars_eraseZero _ _ _ (jpMapToParams_zeroMatch hm) body,
          jpMapProtectedRegs_zeroMatch hm, placeLet_zeroMatch hm]
      cases placeLet pl jpM₁ _ _ _ _ with
      | error _ => rfl
      | ok q =>
        dsimp only
        rw [compileCode_zero_erasure body pl (p.id :: manyVars) liveTok sigs _ jpM₁ jpM₂ _ fall hck.2 hm]
  | .letMemLoad vp tp w addr off tokIn body, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at hck
    simp only [eraseZeroQtyCode, compileCode, bind, Except.bind, pure, Except.pure]
    cases (vp.qty != .many || tp.qty != .one)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [liveManyVars_eraseZero _ _ _ (jpMapToParams_zeroMatch hm) body,
          jpMapProtectedRegs_zeroMatch hm, placeLoad_zeroMatch hm]
      cases placeLoad pl jpM₁ _ _ _ _ _ _ with
      | error _ => rfl
      | ok q =>
        dsimp only
        rw [compileCode_zero_erasure body pl (vp.id :: manyVars) tp.id sigs _ jpM₁ jpM₂ _ fall hck.2 hm]
    · rfl
  | .letMemStore tp w addr off val tokIn body, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at hck
    simp only [eraseZeroQtyCode, compileCode, bind, Except.bind, pure, Except.pure]
    cases (tp.qty != .one)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases emitStore regMap w addr off val with
      | error _ => rfl
      | ok _ =>
        dsimp only
        rw [compileCode_zero_erasure body pl manyVars tp.id sigs _ jpM₁ jpM₂ _ fall hck.2 hm]
    · rfl
  | .assertGuard cond l r errCode tok body, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at hck
    simp only [eraseZeroQtyCode, compileCode, bind, Except.bind]
    cases emitCond regMap cond l r with
    | error _ => rfl
    | ok _ =>
      dsimp only
      cases checkedInt16Off _ with
      | error _ => rfl
      | ok _ =>
        dsimp only
        rw [compileCode_zero_erasure body pl manyVars liveTok sigs regMap jpM₁ jpM₂ _ fall hck.2 hm]
  | .jpDecl jpId params jpBody body, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode] at hck
    cases hjp : checkJpParams manyVars params with
    | none => simp [hjp] at hck
    | some tokP =>
      simp only [hjp, Bool.and_eq_true] at hck
      simp only [eraseZeroQtyCode, compileCode, bind, Except.bind]
      rw [manyParamIds_nonZeroParams,
          liveManyVars_eraseZero _ _ _ (jpMapToParams_zeroMatch hm) jpBody,
          jpMapProtectedRegs_zeroMatch hm, allocLocs_zeroMatch hm]
      cases allocLocs pl jpM₁ _ _ with
      | none => rfl
      | some paramRegs =>
        dsimp only
        let capMap := regMap.filter (fun p => (removeVars (manyParamIds params) (liveManyVars (jpMapToParams jpM₁) jpBody)).contains p.1)
        have hqEq : jpSigsToQtys ({ jpId, params, manyVars } :: sigs) =
            (jpId, params.map (·.qty)) :: jpSigsToQtys sigs := rfl
        have hrec : ∀ t fl p, compileCode pl regMap
            ({ jpId, targetPc := t, params := nonZeroParams params, paramRegs, capturedMap := capMap } :: jpM₂)
            fl p (eraseZeroQtyCode ((jpId, params.map (·.qty)) :: jpSigsToQtys sigs) body) =
            compileCode pl regMap ({ jpId, targetPc := t, params, paramRegs, capturedMap := capMap } :: jpM₁)
            fl p body := fun t fl p => by
          have hm' : jpMapZeroMatch
              ({ jpId, targetPc := t, params, paramRegs, capturedMap := capMap } :: jpM₁)
              ({ jpId, targetPc := t, params := nonZeroParams params, paramRegs, capturedMap := capMap } :: jpM₂)
              ({ jpId, params, manyVars } :: sigs) := by
            obtain ⟨rfl, hs⟩ := hm; exact ⟨rfl, by simp [hs]⟩
          have h := compileCode_zero_erasure body pl manyVars liveTok ({ jpId, params, manyVars } :: sigs)
            regMap _ _ p fl hck.2 hm'
          rw [hqEq] at h; exact h
        have hjpRec : ∀ fl p, compileCode pl ((manyParamIds params).zip paramRegs ++ capMap) jpM₂ fl p
            (eraseZeroQtyCode (jpSigsToQtys sigs) jpBody) =
            compileCode pl ((manyParamIds params).zip paramRegs ++ capMap) jpM₁ fl p jpBody :=
          fun fl p => compileCode_zero_erasure jpBody pl (manyParamIds params ++ manyVars) tokP sigs _
            jpM₁ jpM₂ p fl hck.1 hm
        dsimp only [capMap] at hrec hjpRec
        simp only [hrec, hjpRec, hasJoin_eraseZero]
  | .jpLoop jpId params initArgs loopBody, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode] at hck
    cases hjp : checkJpParams manyVars params with
    | none => simp [hjp] at hck
    | some tokP =>
      simp only [hjp, Bool.and_eq_true] at hck
      simp only [eraseZeroQtyCode, compileCode, bind, Except.bind]
      have hmP : jpParamsMatch ((jpId, params) :: jpMapToParams jpM₁)
          ((jpId, nonZeroParams params) :: jpMapToParams jpM₂)
          ((jpId, params.map (·.qty)) :: jpSigsToQtys sigs) := by
        have ⟨h1, h2⟩ := jpMapToParams_zeroMatch hm
        exact ⟨by simp [h1], by simp [h2]⟩
      rw [manyParamIds_nonZeroParams,
          liveManyVars_eraseZero _ _ _ hmP loopBody,
          jpMapProtectedRegs_zeroMatch hm,
          selectManyArgs_dropZeroQtyArgs, allocLocs_zeroMatch hm]
      cases allocLocs pl jpM₁ _ _ with
      | none => rfl
      | some paramRegs =>
        dsimp only
        cases (paramRegs.length != (manyParamIds params).length) with
        | true => rfl
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases emitArgMoves regMap paramRegs (selectManyArgs params initArgs) with
        | error _ => rfl
        | ok initInsns =>
          dsimp only
          let capMap := regMap.filter (fun p => (removeVars (manyParamIds params) (liveManyVars ((jpId, params) :: jpMapToParams jpM₁) loopBody)).contains p.1)
          have hm' : jpMapZeroMatch
              ({ jpId, targetPc := pc + slotsLen initInsns, params, paramRegs, capturedMap := capMap } :: jpM₁)
              ({ jpId, targetPc := pc + slotsLen initInsns, params := nonZeroParams params, paramRegs, capturedMap := capMap } :: jpM₂)
              ({ jpId, params, manyVars } :: sigs) := by
            obtain ⟨rfl, hs⟩ := hm; exact ⟨rfl, by simp [hs]⟩
          have hrec := compileCode_zero_erasure loopBody pl (manyParamIds params ++ manyVars) tokP
                ({ jpId, params, manyVars } :: sigs) ((manyParamIds params).zip paramRegs ++ capMap)
                _ _ (pc + slotsLen initInsns) (fallUnder jpId fall) hck.2 hm'
          have hqEq : jpSigsToQtys ({ jpId, params, manyVars } :: sigs) =
              (jpId, params.map (·.qty)) :: jpSigsToQtys sigs := rfl
          rw [hqEq] at hrec; dsimp only [capMap] at hrec
          rw [hrec]
  | .jmp jpId args, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode] at hck
    have hfind := find_jpMapZeroMatch hm jpId
    cases hf1 : jpM₁.find? (fun j => j.jpId == jpId) with
    | none =>
      simp only [hf1] at hfind
      simp [hfind.2] at hck
    | some cjp =>
      simp only [hf1] at hfind
      obtain ⟨hf2, sig, hfsig, hsigId, hsigP⟩ := hfind
      simp only [hfsig] at hck
      have hlen : args.length = cjp.params.length := by
        rw [← hsigP]; exact checkJpArgs_length hck
      have hlen2 : (dropZeroQtyArgs (cjp.params.map (·.qty)) args).length =
          (nonZeroParams cjp.params).length := dropZeroQtyArgs_length_eq cjp.params args hlen
      simp only [eraseZeroQtyCode, find_jpSigsToQtys_eq, hfsig, Option.map_some, hsigP,
        compileCode, hf1, hf2, hlen, hlen2, bne_self_eq_false, ↓reduceIte,
        selectManyArgs_dropZeroQtyArgs]
  | .ifCond cond l r t f, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at hck
    simp only [eraseZeroQtyCode, compileCode, bind, Except.bind]
    cases emitCond regMap cond l r with
    | error _ => rfl
    | ok _ =>
      dsimp only
      rw [compileCode_zero_erasure f pl manyVars liveTok sigs regMap jpM₁ jpM₂ _ none hck.2 hm]
      cases compileCode pl regMap jpM₁ none _ f with
      | error _ => rfl
      | ok _ =>
        dsimp only
        cases checkedInt16Off _ with
        | error _ => rfl
        | ok _ =>
          dsimp only
          rw [compileCode_zero_erasure t pl manyVars liveTok sigs regMap jpM₁ jpM₂ _ fall hck.1.2 hm]
  | .casesTag scrut arms defArm, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, pc, fall, hck, hm => by
    simp only [checkQttLinearCode, Bool.and_eq_true] at hck
    simp only [eraseZeroQtyCode, compileCode, bind, Except.bind]
    cases argReg 8 regMap scrut with
    | error _ => rfl
    | ok _ =>
      dsimp only
      rw [casesHeaderSlots_eraseZero,
          compileCode_zero_erasure defArm pl manyVars liveTok sigs regMap jpM₁ jpM₂ _ none hck.2 hm]
      cases compileCode pl regMap jpM₁ none _ defArm with
      | error _ => rfl
      | ok defInsns =>
        dsimp only
        rw [compileCasesArms_zero_erasure arms pl manyVars liveTok sigs regMap jpM₁ jpM₂ _ _ defInsns hck.1.2 hm]
  | .abortWith _ _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .ret _ _, _, _, _, _, _, _, _, _, _, _, _ => rfl
termination_by structural c => c

theorem compileCasesArms_zero_erasure :
    ∀ (arms : List (UInt64 × LcnfCode)) (pl : AllocPlan) (manyVars : List Nat) (liveTok : Nat) (sigs : List JpSig)
      (regMap : RegMap) (jpM₁ jpM₂ : JpMap) (rS : Reg) (pc : Nat) (defInsns : List Insn),
      checkQttLinearArms manyVars liveTok sigs arms = true →
      jpMapZeroMatch jpM₁ jpM₂ sigs →
      compileCasesArms pl regMap jpM₂ rS pc defInsns (eraseZeroQtyArms (jpSigsToQtys sigs) arms) =
        compileCasesArms pl regMap jpM₁ rS pc defInsns arms
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (tagVal, armCode) :: rest, pl, manyVars, liveTok, sigs, regMap, jpM₁, jpM₂, rS, pc, defInsns, hckArms, hm => by
    simp only [checkQttLinearArms, Bool.and_eq_true] at hckArms
    simp only [eraseZeroQtyArms, compileCasesArms, bind, Except.bind]
    rw [compileCasesArms_zero_erasure rest pl manyVars liveTok sigs regMap jpM₁ jpM₂ rS _ defInsns hckArms.2 hm]
    cases compileCasesArms pl regMap jpM₁ rS _ defInsns rest with
    | error _ => rfl
    | ok _ =>
      dsimp only
      cases checkedInt16Off _ with
      | error _ => rfl
      | ok _ =>
        dsimp only
        rw [compileCode_zero_erasure armCode pl manyVars liveTok sigs regMap jpM₁ jpM₂ _ none hckArms.1 hm]
termination_by structural arms => arms
end

/-! ### The plan does not see `.zero` parts either -/

/-- For every plan, the code of a checked function is that of the function without `.zero` parts. -/
theorem compileWith_zero_erasure (pl : AllocPlan) (f : LcnfFun) (hck : checkQttLinearFun f = true) :
    compileWith pl (eraseZeroQtyFun f) = compileWith pl f := by
  have hckE := checkQttLinearFun_eraseZero f hck
  have hckOrig : checkQttLinearFun f = true := hck
  unfold checkQttLinearFun at hck
  cases hnd : noDupNat (f.params.map (·.id)) with
  | false => simp [hnd] at hck
  | true =>
    simp only [hnd, ↓reduceIte] at hck
    cases hu : uniqueOneParamId? f.params with
    | none => simp [hu] at hck
    | some tokId =>
      simp only [hu] at hck
      unfold compileWith
      rw [hckE, hckOrig]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eraseZeroQtyFun,
        manyParamIds_nonZeroParams]
      have hcodeEq := fun m pc => compileCode_zero_erasure f.body pl (manyParamIds f.params) tokId []
        m [] [] pc none hck ⟨rfl, rfl⟩
      simp only [jpSigsToQtys, List.map_nil] at hcodeEq
      simp only [hcodeEq]

theorem nonZeroParams_idem (ps : List LcnfParam) :
    nonZeroParams (nonZeroParams ps) = nonZeroParams ps := by
  simp [nonZeroParams, List.filter_filter]

private theorem dropZeroQtyArgs_twice : ∀ (qs : List LcnfQty) (as : List LcnfArg),
    dropZeroQtyArgs (qs.filter (· != .zero)) (dropZeroQtyArgs qs as) = dropZeroQtyArgs qs as
  | [], _ => rfl
  | q :: qs, [] => by
    simp only [dropZeroQtyArgs]
    cases (q :: qs).filter (· != .zero) <;> rfl
  | q :: qs, a :: as => by
    cases hq : (q == LcnfQty.zero) with
    | true =>
      have hn : (q != LcnfQty.zero) = false := by simp [bne, hq]
      simp only [dropZeroQtyArgs, hq, ↓reduceIte, List.filter_cons, hn, Bool.false_eq_true]
      exact dropZeroQtyArgs_twice qs as
    | false =>
      have hn : (q != LcnfQty.zero) = true := by simp [bne, hq]
      simp only [dropZeroQtyArgs, hq, ↓reduceIte, List.filter_cons, hn, Bool.false_eq_true]
      rw [dropZeroQtyArgs_twice qs as]

/-- The quantities left in scope after erasing under `q`. -/
private def leftQtys (q : List (Nat × List LcnfQty)) : List (Nat × List LcnfQty) :=
  q.map fun p => (p.1, p.2.filter (· != .zero))

private theorem leftQtys_cons (q : List (Nat × List LcnfQty)) (j : Nat) (ps : List LcnfParam) :
    leftQtys ((j, ps.map (·.qty)) :: q) = (j, (nonZeroParams ps).map (·.qty)) :: leftQtys q := by
  simp only [leftQtys, List.map_cons, nonZeroParams, List.filter_map, Function.comp_def]

private theorem leftQtys_find (q : List (Nat × List LcnfQty)) (j : Nat) :
    (leftQtys q).find? (fun p => p.1 == j) =
      (q.find? fun p => p.1 == j).map fun p => (p.1, p.2.filter (· != .zero)) := by
  simp only [leftQtys, List.find?_map, Function.comp_def]

mutual
private theorem eraseZeroQtyCode_twice : ∀ (q : List (Nat × List LcnfQty)) (c : LcnfCode),
    eraseZeroQtyCode (leftQtys q) (eraseZeroQtyCode q c) = eraseZeroQtyCode q c
  | q, .letVal p rhs body => by
    cases hq : (p.qty == LcnfQty.zero) with
    | true => simp only [eraseZeroQtyCode, hq, ↓reduceIte, eraseZeroQtyCode_twice q body]
    | false =>
      simp only [eraseZeroQtyCode, hq, ↓reduceIte, Bool.false_eq_true, eraseZeroQtyCode_twice q body]
  | q, .letMemLoad _ _ _ _ _ _ body => by simp only [eraseZeroQtyCode, eraseZeroQtyCode_twice q body]
  | q, .letMemStore _ _ _ _ _ _ body => by simp only [eraseZeroQtyCode, eraseZeroQtyCode_twice q body]
  | q, .assertGuard _ _ _ _ _ body => by simp only [eraseZeroQtyCode, eraseZeroQtyCode_twice q body]
  | q, .jpDecl j ps jpBody body => by
    simp only [eraseZeroQtyCode, nonZeroParams_idem, eraseZeroQtyCode_twice q jpBody,
      ← leftQtys_cons, eraseZeroQtyCode_twice _ body]
  | q, .jpLoop j ps args body => by
    have h : (nonZeroParams ps).map (·.qty) = (ps.map (·.qty)).filter (· != .zero) := by
      simp only [nonZeroParams, List.filter_map, Function.comp_def]
    simp only [eraseZeroQtyCode, nonZeroParams_idem, ← leftQtys_cons, eraseZeroQtyCode_twice _ body]
    rw [h, dropZeroQtyArgs_twice]
  | q, .jmp j args => by
    cases hf : q.find? (fun p => p.1 == j) with
    | none => simp only [eraseZeroQtyCode, hf, leftQtys_find, Option.map_none]
    | some p =>
      simp only [eraseZeroQtyCode, hf, leftQtys_find, Option.map_some, dropZeroQtyArgs_twice]
  | q, .ifCond _ _ _ t e => by
    simp only [eraseZeroQtyCode, eraseZeroQtyCode_twice q t, eraseZeroQtyCode_twice q e]
  | q, .casesTag _ arms d => by
    simp only [eraseZeroQtyCode, eraseZeroQtyArms_twice q arms, eraseZeroQtyCode_twice q d]
  | _, .abortWith .. => rfl
  | _, .ret .. => rfl
termination_by structural _ c => c

private theorem eraseZeroQtyArms_twice : ∀ (q : List (Nat × List LcnfQty))
    (arms : List (UInt64 × LcnfCode)),
    eraseZeroQtyArms (leftQtys q) (eraseZeroQtyArms q arms) = eraseZeroQtyArms q arms
  | _, [] => rfl
  | q, (_, a) :: rest => by
    simp only [eraseZeroQtyArms, eraseZeroQtyCode_twice q a, eraseZeroQtyArms_twice q rest]
termination_by structural _ arms => arms
end

theorem eraseZeroQtyFun_idem (f : LcnfFun) : eraseZeroQtyFun (eraseZeroQtyFun f) = eraseZeroQtyFun f := by
  simp only [eraseZeroQtyFun, nonZeroParams_idem]
  exact congrArg _ (eraseZeroQtyCode_twice [] f.body)

/-- **Universal Zero-Cost QTT Erasure Bytecode Theorem (`compileLcnfToSbpf_zero_erasure`):**
    For ALL QTT-valid `f : LcnfFun`, erasing all `.zero`-quantity proof/type/ghost parameters,
    let-bindings, and join-point arguments produces the **EXACT SAME** compiled sBPF program
    (0 instructions, 0 registers and 0 frame words spent on `.zero` terms)! -/
theorem compileLcnfToSbpf_zero_erasure (f : LcnfFun) (hck : checkQttLinearFun f = true) :
    compileLcnfToSbpf (eraseZeroQtyFun f) = compileLcnfToSbpf f := by
  unfold compileLcnfToSbpf compileAlloc
  simp only [compileWith_zero_erasure _ f hck, eraseZeroQtyFun_idem]

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_zero_erasure


end Trjitt.Lcnf
