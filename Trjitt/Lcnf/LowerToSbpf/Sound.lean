import Trjitt.Lcnf.LowerToSbpf.Operands

/-!
# Soundness of the compiler

`compileCode_sound`: compiled code placed at its pc runs, from any state agreeing with the source
environment, to the halt the source evaluation `evalLcnfImp` reaches (return value, abort code or
trap) in at most `fuel * prog.numSlots` steps. It holds for every allocation plan. The function-level
theorems `compileLcnfToSbpf_sound_outcome`, `_sound`, `_abort_sound` and `_trap_sound` follow from it.

A function that keeps `frameWords f = k` words in the stack frame is evaluated on `frameMask k mem`, the
memory without them, and leaves the memory the evaluation says, again without them. For `k = 0`, a
function whose variables fit in registers, `frameMask k mem` is `mem` and nothing is asked of the stack.
For `k ≠ 0` a source program that reaches for the private words faults in the evaluation and has no
guarantee in the machine: that is the hypothesis `AccessOk`.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf

attribute [local simp] reg0_toNat reg8_toNat reg9_toNat reg10_toNat

/-! ### Outcomes and join points -/

/-- Expected sBPF halt outcome matching a terminating `LcnfOutcome`, for a program that keeps `k`
    words of the stack frame. -/
def OutcomeMatch (k : Nat) (res : LcnfOutcome) (code : ExitCode) (st' : VmState) : Prop :=
  match res with
  | .ok rv mem'      => code = .ok ∧ st'.getReg 0 = rv ∧ frameMask k st'.mem = mem'
  | .abort ec mem'   => code = .ok ∧ st'.getReg 0 = ec ∧ frameMask k st'.mem = mem'
  | .trap tc         => code = tc
  | .outOfFuel | .typeError => False

/-- An access fault of the source is one of the machine only when the whole stack is the
    source's. -/
def AccessOk (k : Nat) (res : LcnfOutcome) : Prop := res = .trap .accessViolation → k = 0

/-- Target `ExitCode` corresponding to a terminating `LcnfOutcome`. -/
def outcomeExitCode : LcnfOutcome → ExitCode
  | .ok _ _    => .ok
  | .abort _ _ => .ok
  | .trap tc   => tc
  | _          => .ok

/-- `fall = some j` says that the join point `j` of `jpMap` starts at `endPc`, the slot after the
    code compiled under `fall` (`compileCode`). -/
def FallOk (jpMap : JpMap) (fall : Option Nat) (endPc : Nat) : Prop :=
  ∀ j, fall = some j →
    ∃ cjp, jpMap.find? (fun c => c.jpId == j) = some cjp ∧ cjp.targetPc = endPc

theorem FallOk.none_ (jpMap : JpMap) (endPc : Nat) : FallOk jpMap none endPc :=
  fun _ h => by cases h

theorem FallOk.of_eq {jpMap : JpMap} {fall : Option Nat} {p q : Nat}
    (h : FallOk jpMap fall p) (hpq : p = q) : FallOk jpMap fall q := hpq ▸ h

theorem FallOk.under {jpMap : JpMap} {fall : Option Nat} {p : Nat}
    (h : FallOk jpMap fall p) (cjp : CompiledJp) :
    FallOk (cjp :: jpMap) (fallUnder cjp.jpId fall) p := by
  intro j hj
  unfold fallUnder at hj
  by_cases hf : (fall == some cjp.jpId) = true
  · simp only [hf, ↓reduceIte] at hj; cases hj
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hj
    obtain ⟨c, hc, ht⟩ := h j hj
    refine ⟨c, ?_, ht⟩
    have hne : (cjp.jpId == j) = false := by
      rw [beq_eq_false_iff_ne]
      intro hcj
      subst hj
      exact hf (by simp [hcj])
    simp only [List.find?, hne, hc]

/-- Join-point environment correspondence between compiled `jpMap` and imperative `impJps`. -/
inductive JpCompileRel (prog : VerifiedProgram) (pl : AllocPlan) :
    JpMap → ImpJpEnv → List JpSig → Prop where
  | nil : JpCompileRel prog pl [] [] []
  | cons {cjp : CompiledJp} {ijp : ImpJpEntry} {sig : JpSig}
      {jpRest : JpMap} {ijpRest : ImpJpEnv} {sigRest : List JpSig}
      {jpInsns : List Insn} :
      cjp.jpId = ijp.jpId →
      sig.jpId = ijp.jpId →
      cjp.params = ijp.params →
      sig.params = ijp.params →
      noDupNat (cjp.params.map (·.id)) = true →
      RegMapWf pl.frame cjp.capturedMap →
      (∀ p ∈ cjp.capturedMap, p.1 ∉ manyParamIds cjp.params) →
      cjp.paramRegs.length = (manyParamIds cjp.params).length →
      cjp.paramRegs.Nodup →
      (∀ r ∈ cjp.paramRegs, locOk pl.frame r = true ∧ r ∉ cjp.capturedMap.map Prod.snd ∧
        r ∉ jpMapProtectedRegs jpRest) →
      (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
        checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
          (if ijp.isLoop then sig :: sigRest else sigRest) ijp.jpBody = true) →
      (∃ fall, compileCode pl ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap)
        (if ijp.isLoop then cjp :: jpRest else jpRest) fall cjp.targetPc ijp.jpBody = .ok jpInsns ∧
        FallOk (if ijp.isLoop then cjp :: jpRest else jpRest) fall (cjp.targetPc + slotsLen jpInsns)) →
      CodeAt prog cjp.targetPc jpInsns →
      JpCompileRel prog pl jpRest ijpRest sigRest →
      JpCompileRel prog pl (cjp :: jpRest) (ijp :: ijpRest) (sig :: sigRest)

/-- Every captured variable of every active join point currently lives intact in `vm`. -/
def JpCapturedAgree : JpMap → ImpJpEnv → VmState → Prop
  | [], [], _ => True
  | cjp :: jpRest, ijp :: ijpRest, vm =>
    RegsAgree ijp.declEnv cjp.capturedMap vm ∧ JpCapturedAgree jpRest ijpRest vm
  | _, _, _ => False

private theorem regsAgree_frame {impEnv : ImpEnv} {regMap : RegMap} {vm vm' : VmState}
    (hagree : RegsAgree impEnv regMap vm)
    (hpres : ∀ r ∈ regMap.map Prod.snd, locVal vm' r = locVal vm r) :
    RegsAgree impEnv regMap vm' := by
  intro id r hlu
  obtain ⟨v, hv, hreg⟩ := hagree id r hlu
  exact ⟨v, hv, (hpres r (List.mem_map.mpr ⟨(id, r), regMapLookup_mem hlu, rfl⟩)).trans hreg⟩

private theorem jpCapturedAgree_frame : ∀ {jpMap : JpMap} {impJps : ImpJpEnv} {vm vm' : VmState},
    JpCapturedAgree jpMap impJps vm →
    (∀ r ∈ jpMapProtectedRegs jpMap, locVal vm' r = locVal vm r) →
    JpCapturedAgree jpMap impJps vm'
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | cjp :: jpRest, _ :: _, _, _, h, hp => by
    have hsplit : ∀ r, r ∈ jpMapProtectedRegs (cjp :: jpRest) ↔
        r ∈ cjp.capturedMap.map Prod.snd ∨ r ∈ jpMapProtectedRegs jpRest := fun r => by
      simp only [jpMapProtectedRegs, List.foldr_cons, List.mem_append]
    exact ⟨regsAgree_frame h.1 fun r hr => hp r ((hsplit r).mpr (.inl hr)),
      jpCapturedAgree_frame h.2 fun r hr => hp r ((hsplit r).mpr (.inr hr))⟩

private theorem jpMapProtectedRegs_ok {prog : VerifiedProgram} {pl : AllocPlan} {jpMap : JpMap}
    {impJps : ImpJpEnv} {jpSigs : List JpSig} (hrel : JpCompileRel prog pl jpMap impJps jpSigs) :
    ∀ r ∈ jpMapProtectedRegs jpMap, locOk pl.frame r = true := by
  induction hrel with
  | nil => intro _ h; cases h
  | @cons cjp _ _ _ _ _ _ _ _ _ _ _ hwf _ _ _ _ _ _ _ _ ih =>
    intro r hr
    simp only [jpMapProtectedRegs, List.foldr_cons, List.mem_append] at hr
    rcases hr with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
      exact hwf p hp
    · exact ih r h2

private theorem regsAgree_filter_key {impEnv : ImpEnv} {regMap : RegMap} {vm : VmState}
    (pred : Nat → Bool) (hagree : RegsAgree impEnv regMap vm) :
    RegsAgree impEnv (regMap.filter fun p => pred p.1) vm := by
  intro id r hlu
  exact hagree id r (regMapLookup_filter_key regMap pred id r hlu).2

private theorem regMapWf_filter {k : Nat} {regMap : RegMap} (hwf : RegMapWf k regMap)
    (pred : Nat × Nat → Bool) : RegMapWf k (regMap.filter pred) :=
  fun p hp => hwf p (List.mem_filter.mp hp).1

private theorem regMapWf_zip_append {k : Nat} {ids rs : List Nat} {cap : RegMap}
    (hrs : ∀ r ∈ rs, locOk k r = true) (hcap : RegMapWf k cap) :
    RegMapWf k (ids.zip rs ++ cap) := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact hrs p.2 (List.of_mem_zip h1).2
  · exact hcap p h2

private theorem regMapWf_cons {k : Nat} {m : RegMap} {id l : Nat} (hl : locOk k l = true)
    (h : RegMapWf k m) : RegMapWf k ((id, l) :: m) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hl
  · exact h p hp

theorem regMapLookup_append {m1 m2 : RegMap} {id : Nat} {r : Nat}
    (h : regMapLookup (m1 ++ m2) id = some r) :
    regMapLookup m1 id = some r ∨
      (id ∉ m1.map Prod.fst ∧ regMapLookup m2 id = some r) := by
  induction m1 with
  | nil => exact Or.inr ⟨(fun hm => by cases hm), h⟩
  | cons hd tl ih =>
    unfold regMapLookup at h ⊢
    simp only [List.cons_append, List.find?] at h ⊢
    cases heq : (hd.1 == id) with
    | true =>
      simp only [heq] at h ⊢
      exact Or.inl h
    | false =>
      simp only [heq] at h ⊢
      rcases ih h with hL | ⟨hnot, hR⟩
      · exact Or.inl hL
      · refine Or.inr ⟨fun hm => ?_, hR⟩
        rcases List.mem_cons.mp hm with hEq | hm'
        · exact absurd (beq_iff_eq.mpr hEq.symm) (by rw [heq]; decide)
        · exact hnot hm'

private theorem regsAgree_bind_many_and_cap
    {curImp declImp env' : ImpEnv} {params : List LcnfParam} {args : List LcnfArg}
    {paramRegs : List Nat} {capMap : RegMap} {vm : VmState}
    (hnd : noDupNat (params.map (·.id)) = true)
    (hbind : bindImpJpParams curImp declImp params args = some env')
    (hlen : paramRegs.length = (manyParamIds params).length)
    (hcap : RegsAgree declImp capMap vm)
    (hcapDisj : ∀ p ∈ capMap, p.1 ∉ manyParamIds params)
    (hvals : ∀ d a, (d, a) ∈ paramRegs.zip (selectManyArgs params args) →
      ∀ v, evalImpArg curImp a = some v → locVal vm d = v) :
    RegsAgree env' ((manyParamIds params).zip paramRegs ++ capMap) vm := by
  have hbind_spec :
      ∀ (ps : List LcnfParam) (as : List LcnfArg) (b e' : ImpEnv),
        noDupNat (ps.map (·.id)) = true →
        bindImpJpParams curImp b ps as = some e' →
        (∀ id, id ∉ manyParamIds ps → e' id = b id) ∧
        (∀ (rs : List Nat), rs.length = (manyParamIds ps).length →
          (∀ d a, (d, a) ∈ rs.zip (selectManyArgs ps as) →
            ∀ v, evalImpArg curImp a = some v → locVal vm d = v) →
          ∀ id r, regMapLookup ((manyParamIds ps).zip rs) id = some r →
            ∃ v, e' id = some v ∧ locVal vm r = v) := by
    intro ps
    induction ps with
    | nil =>
      intro as b e' _ hb
      cases as with
      | nil =>
        simp only [bindImpJpParams, Option.some.injEq] at hb; subst hb
        exact ⟨fun _ _ => rfl, fun _ _ _ _ _ h => by simp [manyParamIds, manyParams, regMapLookup] at h⟩
      | cons _ _ => simp [bindImpJpParams] at hb
    | cons p rest ih =>
      intro as b e' hndP hb
      simp only [List.map_cons] at hndP
      obtain ⟨hpNotRest, hndRest⟩ := not_mem_of_noDupNat_cons hndP
      cases as with
      | nil => simp [bindImpJpParams] at hb
      | cons a as' =>
        cases hq : p.qty with
        | zero | one =>
          simp only [bindImpJpParams, hq] at hb
          obtain ⟨hpres, hlu⟩ := ih as' b e' hndRest hb
          refine ⟨fun id hid => hpres id (by simpa [manyParamIds, manyParams, List.filter_cons, hq] using hid),
            fun rs hrs hvs => ?_⟩
          simpa [manyParamIds, manyParams, List.filter_cons, hq, selectManyArgs] using
            hlu rs (by simpa [manyParamIds, manyParams, List.filter_cons, hq] using hrs)
              (by simpa [selectManyArgs, hq] using hvs)
        | many =>
          simp only [bindImpJpParams, hq] at hb
          cases hu : evalImpArg curImp a with
          | none => simp [hu] at hb
          | some u =>
            simp only [hu] at hb
            obtain ⟨hpres, hlu⟩ := ih as' (b.set p.id u) e' hndRest hb
            refine ⟨?_, ?_⟩
            · intro id hid
              simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true,
                ↓reduceIte, List.map_cons, List.mem_cons, not_or] at hid
              rw [hpres id hid.2, ImpEnv.set_ne _ _ _ _ hid.1]
            · intro rs hrs hvs id r hlookup
              simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true,
                ↓reduceIte, List.map_cons] at hrs hlookup
              cases rs with
              | nil => simp at hrs
              | cons r0 rs' =>
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hrs
                simp only [selectManyArgs, hq, beq_self_eq_true, ↓reduceIte, List.zip_cons_cons] at hvs
                simp only [List.zip_cons_cons, regMapLookup, List.find?] at hlookup
                cases hidEq : (p.id == id) with
                | true =>
                  have hidP : p.id = id := beq_iff_eq.mp hidEq
                  subst hidP
                  simp only [hidEq, Option.map_some, Option.some.injEq] at hlookup
                  subst hlookup
                  have hmRest : p.id ∉ manyParamIds rest := fun hm => by
                    obtain ⟨q, hqM, _, hqid⟩ := mem_manyParamIds_iff.mp hm
                    exact hpNotRest (List.mem_map.mpr ⟨q, hqM, hqid⟩)
                  refine ⟨u, ?_, hvs r0 a (List.mem_cons_self ..) u hu⟩
                  rw [hpres p.id hmRest]; simp
                | false =>
                  simp only [hidEq] at hlookup
                  exact hlu rs' hrs (fun d a' hm => hvs d a' (List.mem_cons_of_mem _ hm)) id r hlookup
  obtain ⟨hpres, hlu⟩ := hbind_spec params args declImp env' hnd hbind
  intro id r hlookup
  rcases regMapLookup_append hlookup with hInZip | ⟨_, hInCap⟩
  · exact hlu paramRegs hlen hvals id r hInZip
  · obtain ⟨v, hv, hreg⟩ := hcap id r hInCap
    have hnot : id ∉ manyParamIds params := hcapDisj (id, r) (regMapLookup_mem hInCap)
    exact ⟨v, (hpres id hnot).trans hv, hreg⟩

/-- Helper executing `emitLoadU64 0 code ++ [.exit]` to `.halt .ok` with `r0 = code`. -/
private theorem exec_abortSeq {prog : VerifiedProgram} {errCode : UInt64} {pc : Nat}
    (hcode : CodeAt prog pc (emitLoadU64 0 errCode ++ [.exit])) :
    ∀ st, st.pc = pc → st.frames = #[] → 11 ≤ st.regs.size →
      ReachesHalt prog (1 + 1) st .ok (fun st' => st'.getReg 0 = errCode ∧ st'.mem = st.mem) := by
  intro st hpc hfr hsz
  rw [← hpc] at hcode
  obtain ⟨hcld, hcexit⟩ := CodeAt.split_append hcode
  have h1 := exec_emitLoadU64 hcld (by simp; omega)
  refine ExecSteps.then_halt h1 fun st1 hP1 hsz1 hfr1 => ?_
  obtain ⟨hpc1, hmem1, hr0_1, _⟩ := hP1
  have hce1 : CodeAt prog st1.pc [.exit] := by rw [hpc1]; exact hcexit
  obtain ⟨_, hpcE, hinsnE⟩ := CodeAt.singleton hce1
  refine ReachesHalt.step1 fun hcu => ?_
  have hs := stepInsn_at hcu hpcE hinsnE
  have hfr0 : st1.frames.size = 0 := by rw [hfr1, hfr]; rfl
  simp only [hfr0, Nat.lt_irrefl, ↓reduceIte] at hs
  exact ⟨{ st1 with cu := st1.cu - 1 }, hs, hr0_1, hmem1⟩

/-- The arm headers of a compiled `casesTag` occupy `casesHeaderSlots` of its slots. -/
private theorem casesHeaderSlots_le_compileCasesArms {pl : AllocPlan} {regMap : RegMap}
    {jpMap : JpMap} {rS : Reg}
    {defInsns : List Insn} :
    ∀ (as : List (UInt64 × LcnfCode)) (pc : Nat) (aInsns : List Insn),
      compileCasesArms pl regMap jpMap rS pc defInsns as = .ok aInsns →
      casesHeaderSlots as ≤ slotsLen aInsns
  | [], _, _, _ => by simp [casesHeaderSlots]
  | (tagVal, armCode) :: rest, pc, aInsns, h => by
    simp only [compileCasesArms, bind, Except.bind] at h
    cases hr : compileCasesArms pl regMap jpMap rS (pc + casesArmHeaderSlots tagVal) defInsns rest with
    | error _ => simp [hr] at h
    | ok restInsns =>
      simp only [hr] at h
      cases ho : checkedInt16Off (slotsLen restInsns : Int) with
      | error _ => simp [ho] at h
      | ok off =>
        simp only [ho] at h
        cases ha : compileCode pl regMap jpMap none (pc + casesArmHeaderSlots tagVal + slotsLen restInsns)
            armCode with
        | error _ => simp [ha] at h
        | ok armInsns =>
          simp only [ha, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have ih := casesHeaderSlots_le_compileCasesArms rest _ restInsns hr
          simp only [casesHeaderSlots, slotsLen_append, slotsLen_emitCasesArmBranch]
          omega

private theorem exists_steps_weaken {f n : Nat} {P : Nat → Prop}
    (h : ∃ s, s ≤ f * n ∧ P s) : ∃ s, s ≤ (f + 1) * n ∧ P s :=
  let ⟨s, hs, hp⟩ := h
  ⟨s, by rw [Nat.succ_mul]; omega, hp⟩

set_option hygiene false in
/-- Close `local + kRest ≤ (f + 1) * prog.numSlots` from the node's placement `hcode` and the
    bounds on the step counts in scope. -/
local macro "steps_bound" : tactic =>
  `(tactic| (have hlenB := CodeAt.length_le hcode
             simp only [List.length_append, List.length_cons, List.length_nil,
               length_emitLoadU64] at hlenB
             rw [Nat.succ_mul]; omega))
/-- The machine at a point of the simulation: top level, memory `mem` as the source sees it. -/
structure At (k : Nat) (mem : GuestMem) (st : VmState) : Prop where
  frames : st.frames = #[]
  ready : Ready k st
  mask : frameMask k st.mem = mem

private theorem At.kept {k : Nat} {mem : GuestMem} {D : List Nat} {st st1 : VmState}
    (h : At k mem st) (hk : Kept k D st st1) (hs : st1.regs.size = st.regs.size)
    (hf : st1.frames = st.frames) : At k mem st1 :=
  ⟨hf.trans h.frames, hk.ready hs h.ready, hk.mask.trans h.mask⟩

/-- Binding `x` to the value `v` in location `l`: what is live afterwards agrees again. -/
private theorem agree_bind {k : Nat} {D : List Nat} {impEnv : ImpEnv} {regMap : RegMap}
    {live : List Nat} {x l : Nat} {v : UInt64} {st st1 : VmState} {used : List Nat}
    (hwf : RegMapWf k regMap) (hagree : RegsAgree impEnv regMap st) (hk : Kept k D st st1)
    (hD : ∀ d ∈ D, d ∉ (pruneMap regMap live x).map Prod.snd ++ used) (hv : locVal st1 l = v) :
    RegsAgree (impEnv.set x v) ((x, l) :: pruneMap regMap live x) st1 := by
  intro id r hlu
  by_cases hid : id = x
  · subst hid
    simp only [regMapLookup, List.find?, beq_self_eq_true, Option.map_some, Option.some.injEq] at hlu
    subst hlu
    exact ⟨v, by simp, hv⟩
  · rw [regMapLookup_cons_ne hid] at hlu
    have hlu' := (regMapLookup_filter_key regMap (fun k => k != x && live.contains k) id r hlu).2
    obtain ⟨v', hv', hreg⟩ := hagree id r hlu'
    have hm : r ∈ (pruneMap regMap live x).map Prod.snd :=
      List.mem_map.mpr ⟨(id, r), regMapLookup_mem hlu, rfl⟩
    exact ⟨v', by rw [ImpEnv.set_ne _ _ _ _ hid]; exact hv',
      (hk.locs r (regMapLookup_ok hwf hlu') fun hd => hD r hd (List.mem_append_left _ hm)).trans hreg⟩

private theorem captured_kept {k : Nat} {D : List Nat} {jpMap : JpMap} {impJps : ImpJpEnv}
    {st st1 : VmState} {used : List Nat} (hcap : JpCapturedAgree jpMap impJps st)
    (hok : ∀ r ∈ jpMapProtectedRegs jpMap, locOk k r = true) (hk : Kept k D st st1)
    (hD : ∀ d ∈ D, d ∉ used ++ jpMapProtectedRegs jpMap) : JpCapturedAgree jpMap impJps st1 :=
  jpCapturedAgree_frame hcap fun r hr =>
    hk.locs r (hok r hr) fun hd => hD r hd (List.mem_append_right _ hr)

private theorem agree_kept0 {k : Nat} {impEnv : ImpEnv} {regMap : RegMap} {jpMap : JpMap}
    {impJps : ImpJpEnv} {st st1 : VmState} (hwf : RegMapWf k regMap)
    (hok : ∀ r ∈ jpMapProtectedRegs jpMap, locOk k r = true)
    (hagree : RegsAgree impEnv regMap st) (hcap : JpCapturedAgree jpMap impJps st)
    (hk : Kept k [] st st1) : RegsAgree impEnv regMap st1 ∧ JpCapturedAgree jpMap impJps st1 :=
  ⟨hagree.kept hwf hk fun _ _ => List.not_mem_nil,
   captured_kept (used := []) hcap hok hk nofun⟩

private theorem argReg_ne9 {k : Nat} {regMap : RegMap} {a : LcnfArg} {pre : List Insn} {r : Reg}
    (hwf : RegMapWf k regMap) (h : argReg 8 regMap a = .ok (pre, r)) : r ≠ 9 := by
  rcases argReg_reg hwf h with h | ⟨h, _⟩
  · subst h; decide
  · intro h9; subst h9; simp at h

/-- Soundness of `compileCode`, by induction on `fuel`: for checked code compiled with any plan,
    `regMap`, `jpMap`, `fall` and `pc` and placed at `pc` (`CodeAt`), with `fall` naming a join
    point that starts where the code ends (`FallOk`), when the source evaluation from `impEnv`,
    `impJps` and `mem` ends in `res`, there is a step count, at most `fuel * prog.numSlots`,
    within which every state at `pc` that agrees with the source (`At`, `RegsAgree`,
    `JpCapturedAgree`) halts as `res` says. `JpCompileRel` relates the compiled join points to the
    source ones; `compileCode_sound`'s callers establish it for the empty join-point map. -/
theorem compileCode_sound (prog : VerifiedProgram) (pl : AllocPlan) :
    ∀ (fuel : Nat) (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig)
      (impEnv : ImpEnv) (impJps : ImpJpEnv) (mem : GuestMem)
      (regMap : RegMap) (jpMap : JpMap) (pc : Nat)
      (code : LcnfCode) (insns : List Insn) (res : LcnfOutcome) (fall : Option Nat),
      checkQttLinearCode manyVars liveTok jpSigs code = true →
      RegMapWf pl.frame regMap →
      JpCompileRel prog pl jpMap impJps jpSigs →
      compileCode pl regMap jpMap fall pc code = .ok insns →
      CodeAt prog pc insns →
      evalLcnfImp fuel impEnv impJps mem code = res →
      res ≠ .outOfFuel →
      res ≠ .typeError →
      AccessOk pl.frame res →
      FallOk jpMap fall (pc + slotsLen insns) →
      ∃ steps : Nat, steps ≤ fuel * prog.numSlots ∧ ∀ (st : VmState),
        st.pc = pc →
        At pl.frame mem st →
        RegsAgree impEnv regMap st →
        JpCapturedAgree jpMap impJps st →
        ReachesHalt prog steps st (outcomeExitCode res)
          (OutcomeMatch pl.frame res (outcomeExitCode res)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ res _ _ _ _ _ _ hev hno _ _ _
    simp [evalLcnfImp] at hev
    exact absurd hev.symm hno
  | succ f ih =>
    intro manyVars liveTok jpSigs impEnv impJps mem regMap jpMap pc code insns res fall
      hck hwf hjpRel hcomp hcode hev hno hnt hav hfall
    have hprot := jpMapProtectedRegs_ok hjpRel
    cases code with
    | letVal param rhs body =>
      simp only [checkQttLinearCode] at hck
      cases hq : param.qty with
      | zero =>
        simp only [hq, Bool.and_eq_true] at hck
        simp only [compileCode, hq] at hcomp
        simp only [evalLcnfImp, hq] at hev
        exact exists_steps_weaken <| ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap pc body insns res fall
          hck.2 hwf hjpRel hcomp hcode hev hno hnt hav hfall
      | one =>
        cases rhs with
        | arg a =>
          simp only [hq, Bool.and_eq_true] at hck
          simp only [compileCode, hq] at hcomp
          simp only [evalLcnfImp, hq] at hev
          exact exists_steps_weaken <| ih manyVars param.id jpSigs impEnv impJps mem regMap jpMap pc body insns res fall
            hck.2 hwf hjpRel hcomp hcode hev hno hnt hav hfall
        | primOp _ _ _ | endian _ _ | erasedProof => simp [hq] at hck
      | many =>
        simp only [hq, Bool.and_eq_true] at hck
        obtain ⟨_, hckBody⟩ := hck
        rw [evalLcnfImp_letMany _ _ _ _ _ _ _ hq] at hev
        simp only [compileCode, hq, bind, Except.bind] at hcomp
        split at hcomp
        · cases hcomp
        rename_i q hpl
        obtain ⟨l, rhsInsns⟩ := q
        dsimp only at hcomp
        split at hcomp
        · cases hcomp
        rename_i bodyInsns hbodyC
        simp only [pure, Except.pure, Except.ok.injEq] at hcomp
        subst hcomp
        obtain ⟨hcodeRhs, hcodeBody⟩ := CodeAt.split_append hcode
        cases hrv : evalImpRhs impEnv rhs with
        | none => rw [hrv] at hev; exact absurd hev.symm hnt
        | some r =>
          rw [hrv] at hev
          obtain ⟨hl, hrun⟩ := exec_placeLet (prog := prog) hwf hpl hrv
          cases r with
          | none =>
            dsimp only at hev hrun
            subst hev
            obtain ⟨n, hn, hT⟩ := hrun
            refine ⟨n, by steps_bound, fun st hpc hat hagree _ => ?_⟩
            intro sf hf hcu
            obtain ⟨st', hr, _⟩ := hT st hat.ready hagree (hpc ▸ hcodeRhs) sf hf hcu
            exact ⟨st', hr, rfl⟩
          | some v =>
            dsimp only at hev hrun
            obtain ⟨n, D, hn, hD, hE⟩ := hrun
            have hwfBody := regMapWf_cons (id := param.id) hl (regMapWf_filter hwf (fun p => p.1 != param.id &&
              (liveManyVars (jpMapToParams jpMap) body).contains p.1))
            obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (param.id :: manyVars) liveTok jpSigs
              (impEnv.set param.id v) impJps mem _ jpMap (pc + slotsLen rhsInsns) body bodyInsns
              res fall hckBody hwfBody hjpRel hbodyC hcodeBody hev hno hnt hav
              (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
            refine ⟨n + kBody, by steps_bound, fun st hpc hat hagree hcap => ?_⟩
            refine ExecSteps.then_halt (hE st hat.ready hagree (hpc ▸ hcodeRhs))
              fun st1 hP1 hsz1 hfr1 => ?_
            obtain ⟨hpc1, hk1, hv1⟩ := hP1
            exact hBody st1 (by rw [hpc1, hpc]) (hat.kept hk1 hsz1 hfr1)
              (agree_bind hwf hagree hk1 hD hv1) (captured_kept hcap hprot hk1 hD)
    | letMemLoad valParam tokOut w addr off tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hck
      obtain ⟨⟨⟨⟨⟨⟨hvq, htq⟩, _⟩, _⟩, _⟩, _⟩, hckBody⟩ := hck
      simp only [compileCode, hvq, htq, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hcomp
      simp only [evalLcnfImp, hvq, htq, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hev
      split at hcomp
      · cases hcomp
      rename_i q hpl
      obtain ⟨l, ldInsns⟩ := q
      dsimp only at hcomp
      split at hcomp
      · cases hcomp
      rename_i bodyInsns hbodyC
      simp only [pure, Except.pure, Except.ok.injEq] at hcomp
      subst hcomp
      obtain ⟨hcodeLd, hcodeBody⟩ := CodeAt.split_append hcode
      cases ha : evalImpArg impEnv addr with
      | none => simp only [ha] at hev; exact absurd hev.symm hnt
      | some base =>
        simp only [ha] at hev
        obtain ⟨hl, hlu, n, hn, hrun⟩ := exec_placeLoad (prog := prog) hwf hpl ha
        cases hld : mem.load w (effMemAddr base off) with
        | none =>
          simp only [hld] at hev; subst hev
          have hk0 := hav rfl
          refine ⟨n, by steps_bound, fun st hpc hat hagree _ => ?_⟩
          intro sf hf hcu
          obtain ⟨st', hr, _⟩ := (hrun st hat.ready hagree (hpc ▸ hcodeLd)).2
            (load_none_of_mask hk0 (by rw [hat.mask]; exact hld)) sf hf hcu
          exact ⟨st', hr, rfl⟩
        | some v =>
          simp only [hld] at hev
          have hwfBody := regMapWf_cons (id := valParam.id) hl (regMapWf_filter hwf (fun p => p.1 != valParam.id &&
            (liveManyVars (jpMapToParams jpMap) body).contains p.1))
          obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (valParam.id :: manyVars) tokOut.id jpSigs
            (impEnv.set valParam.id v) impJps mem _ jpMap (pc + slotsLen ldInsns) body bodyInsns
            res fall hckBody hwfBody hjpRel hbodyC hcodeBody hev hno hnt hav
            (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
          refine ⟨ldInsns.length + kBody, by steps_bound, fun st hpc hat hagree hcap => ?_⟩
          have hv : st.mem.load w (effMemAddr base off) = some v :=
            load_of_mask hat.ready.mem (by rw [hat.mask]; exact hld)
          refine ExecSteps.then_halt ((hrun st hat.ready hagree (hpc ▸ hcodeLd)).1 v hv)
            fun st1 hP1 hsz1 hfr1 => ?_
          obtain ⟨hpc1, hk1, hv1⟩ := hP1
          have hD : ∀ d ∈ [l], d ∉ _ := fun d hd => by
            simp only [List.mem_singleton] at hd; subst hd; exact hlu
          exact hBody st1 (by rw [hpc1, hpc]) (hat.kept hk1 hsz1 hfr1)
            (agree_bind hwf hagree hk1 hD hv1) (captured_kept hcap hprot hk1 hD)
    | letMemStore tokOut w addr off val tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq] at hck
      obtain ⟨⟨⟨⟨⟨htq, _⟩, _⟩, _⟩, _⟩, hckBody⟩ := hck
      simp only [compileCode, htq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hcomp
      simp only [evalLcnfImp, htq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hev
      split at hcomp
      · cases hcomp
      rename_i stInsns hst
      split at hcomp
      · cases hcomp
      rename_i bodyInsns hbodyC
      simp only [pure, Except.pure, Except.ok.injEq] at hcomp
      subst hcomp
      obtain ⟨hcodeSt, hcodeBody⟩ := CodeAt.split_append hcode
      cases ha : evalImpArg impEnv addr <;> cases hv : evalImpArg impEnv val <;>
        simp only [ha, hv] at hev
      · exact absurd hev.symm hnt
      · exact absurd hev.symm hnt
      · exact absurd hev.symm hnt
      rename_i base v
      cases hms : mem.store w (effMemAddr base off) v with
      | none =>
        simp only [hms] at hev; subst hev
        have hk0 := hav rfl
        refine ⟨stInsns.length, by steps_bound, fun st hpc hat hagree _ => ?_⟩
        intro sf hf hcu
        obtain ⟨st', hr, _⟩ := (exec_emitStore hwf hst ha hv st hat.ready hagree (hpc ▸ hcodeSt)).2
          (store_none_of_mask hk0 (by rw [hat.mask]; exact hms)) sf hf hcu
        exact ⟨st', hr, rfl⟩
      | some mem' =>
        simp only [hms] at hev
        obtain ⟨kBody, hkBodyLe, hBody⟩ := ih manyVars tokOut.id jpSigs impEnv impJps mem' regMap jpMap
          (pc + slotsLen stInsns) body bodyInsns res fall
          hckBody hwf hjpRel hbodyC hcodeBody hev hno hnt hav (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
        refine ⟨stInsns.length + kBody, by steps_bound, fun st hpc hat hagree hcap => ?_⟩
        obtain ⟨m', hm1, hm2, hm3, hm4⟩ := store_of_mask hat.ready.mem (by rw [hat.mask]; exact hms)
        refine ExecSteps.then_halt ((exec_emitStore hwf hst ha hv st hat.ready hagree
          (hpc ▸ hcodeSt)).1 m' hm1) fun st1 hP1 hsz1 hfr1 => ?_
        obtain ⟨hpc1, hmem1, ho1⟩ := hP1
        have hloc : ∀ l, locOk pl.frame l = true → locVal st1 l = locVal st l := fun l hl => by
          by_cases h10 : l < 10
          · rw [locVal_reg h10, locVal_reg h10]
            have h8 : l < 8 := by rcases locOk_iff.mp hl with h | h <;> omega
            exact ho1 _ (locReg_ne h10 (by simp; omega)) (locReg_ne h10 (by simp; omega))
          · rw [locVal_word h10, locVal_word h10, hmem1]
            exact hm4 _ (by rcases locOk_iff.mp hl with h | h <;> omega)
        refine hBody st1 (by rw [hpc1, hpc]) ⟨hfr1.trans hat.frames, ⟨by rw [hsz1]; exact hat.ready.size,
          by rw [hmem1]; exact hm3, by rw [ho1 10 (by decide) (by decide)]; exact hat.ready.fp⟩,
          by rw [hmem1]; exact hm2⟩ ?_ ?_
        · exact regsAgree_frame hagree fun r hr => by
            rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
            exact hloc _ (hwf p hp)
        · exact jpCapturedAgree_frame hcap fun r hr => hloc r (hprot r hr)
    | assertGuard cond lhs rhs errCode tok body =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨_, _⟩, _⟩, hckBody⟩ := hck
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hops : emitCond regMap cond lhs rhs with
      | error _ => simp [hops] at hcomp
      | ok t =>
        obtain ⟨pre, cond', rL, src⟩ := t
        simp only [hops] at hcomp
        let abortSeq := emitLoadU64 0 errCode ++ [.exit]
        cases hoff : checkedInt16Off (slotsLen abortSeq : Int) with
        | error _ => simp [abortSeq, hoff] at hcomp
        | ok off =>
          simp only [abortSeq, hoff] at hcomp
          let prefixInsns := pre ++ [jccInsn cond' rL off src] ++ abortSeq
          cases hbc : compileCode pl regMap jpMap fall (pc + slotsLen prefixInsns) body with
          | error _ => simp only [prefixInsns, abortSeq, hbc] at hcomp; cases hcomp
          | ok bodyInsns =>
            simp only [prefixInsns, abortSeq, hbc, pure, Except.pure, Except.ok.injEq] at hcomp
            subst hcomp
            obtain ⟨hcodePre, hcodeBody⟩ := CodeAt.split_append hcode
            obtain ⟨hcodePJ, hcodeAbort⟩ := CodeAt.split_append hcodePre
            simp only [evalLcnfImp] at hev
            cases hlv : evalImpArg impEnv lhs <;> cases hrv : evalImpArg impEnv rhs <;>
              simp only [hlv, hrv] at hev
            · exact absurd hev.symm hnt
            · exact absurd hev.symm hnt
            · exact absurd hev.symm hnt
            · rename_i lv rv
              have hjcc := exec_condJcc (prog := prog) hwf hops hlv hrv hoff
              have hslPJ : slotsLen (pre ++ [jccInsn cond' rL off src]) = slotsLen pre + 1 := by
                rw [slotsLen_append, slotsLen_jccInsn]
              cases hc : evalJcc64 cond lv rv with
              | false =>
                simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
                subst hev
                refine ⟨pre.length + 1 + (1 + 1), by steps_bound, fun st hpc hat hagree _ => ?_⟩
                refine ExecSteps.then_halt (hjcc st hat.ready hagree (hpc ▸ hcodePJ))
                  fun st3 hP3 hsz3 hfr3 => ?_
                obtain ⟨hpc3, hk3⟩ := hP3
                simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc3
                have hat3 := hat.kept hk3 hsz3 hfr3
                have hab := exec_abortSeq hcodeAbort st3
                  (by rw [hpc3, hslPJ, hpc]; omega) hat3.frames hat3.ready.size
                exact fun fuel hf hcu => by
                  obtain ⟨st', hrun, hr0, hm'⟩ := hab fuel hf hcu
                  exact ⟨st', hrun, rfl, hr0, by rw [hm']; exact hat3.mask⟩
              | true =>
                simp only [hc, ↓reduceIte] at hev
                obtain ⟨kBody, hkBodyLe, hBody⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                  (pc + slotsLen prefixInsns) body bodyInsns res fall
                  hckBody hwf hjpRel hbc hcodeBody hev hno hnt hav (FallOk.of_eq hfall (by simp only [prefixInsns, abortSeq, slotsLen_append]; omega))
                refine ⟨pre.length + 1 + kBody, by steps_bound, fun st hpc hat hagree hcap => ?_⟩
                refine ExecSteps.then_halt (hjcc st hat.ready hagree (hpc ▸ hcodePJ))
                  fun st3 hP3 hsz3 hfr3 => ?_
                obtain ⟨hpc3, hk3⟩ := hP3
                simp only [hc, ↓reduceIte] at hpc3
                obtain ⟨hagree3, hcap3⟩ := agree_kept0 hwf hprot hagree hcap hk3
                exact hBody st3 (by rw [hpc3, hpc]; simp only [prefixInsns, slotsLen_append,
                    slotsLen_jccInsn]; omega) (hat.kept hk3 hsz3 hfr3) hagree3 hcap3
    | jpDecl jpId params jpBody body =>
      simp only [checkQttLinearCode] at hck
      cases hjp : checkJpParams manyVars params with
      | none => simp [hjp] at hck
      | some tokP =>
        simp only [hjp, Bool.and_eq_true] at hck
        obtain ⟨hckJp, hckBody⟩ := hck
        obtain ⟨hndP, huniqP, _, _, _⟩ := checkJpParams_spec hjp
        simp only [compileCode, bind, Except.bind] at hcomp
        let jpLive := removeVars (manyParamIds params) (liveManyVars (jpMapToParams jpMap) jpBody)
        let capturedMap := regMap.filter (fun p => jpLive.contains p.1)
        let used := capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap
        cases hprs : allocLocs pl jpMap ((manyParamIds params).map (·, [])) used with
        | none => simp only [jpLive, capturedMap, used, hprs, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
        | some paramRegs =>
          simp only [jpLive, capturedMap, used, hprs] at hcomp
          obtain ⟨hprLen, hprSpec, hprNd⟩ := allocLocs_spec hprs
          rw [List.length_map] at hprLen
          simp only [evalLcnfImp] at hev
          let sig : JpSig := { jpId, params, manyVars }
          let ijp : ImpJpEntry := { jpId, params, declEnv := impEnv, jpBody, isLoop := false }
          have hcapDisj : ∀ p ∈ capturedMap, p.1 ∉ manyParamIds params := by
            intro p hp
            have hf := (List.mem_filter.mp hp).2
            simp only [list_contains_true_iff] at hf
            have hrm := (List.mem_filter.mp hf).2
            simp only [Bool.not_eq_true', list_contains_false_iff] at hrm
            exact hrm
          have hprSpec' : ∀ r ∈ paramRegs, locOk pl.frame r = true ∧ r ∉ capturedMap.map Prod.snd ∧
              r ∉ jpMapProtectedRegs jpMap := fun r hr => let ⟨h1, h2⟩ := hprSpec r hr;
            ⟨h1, fun hm => h2 (List.mem_append_left _ hm), fun hm => h2 (List.mem_append_right _ hm)⟩
          by_cases hj : hasJoin body = true
          · simp only [hj, ↓reduceIte] at hcomp
            cases hjpC : compileCode pl ((manyParamIds params).zip paramRegs ++ capturedMap) jpMap none
                (pc + 1) jpBody with
            | error _ => simp only [jpLive, capturedMap, hjpC] at hcomp; cases hcomp
            | ok jpInsns =>
              simp only [jpLive, capturedMap, hjpC] at hcomp
              cases hoff : checkedInt16Off (slotsLen jpInsns : Int) with
              | error _ => simp only [hoff] at hcomp; cases hcomp
              | ok offOver =>
                simp only [hoff] at hcomp
                let cjp : CompiledJp := { jpId, targetPc := pc + 1, params, paramRegs, capturedMap }
                let pcBody := pc + 1 + slotsLen jpInsns
                cases hbodyC : compileCode pl regMap (cjp :: jpMap) (fallUnder jpId fall) pcBody body with
                | error _ => simp only [jpLive, capturedMap, cjp, pcBody, hbodyC] at hcomp; cases hcomp
                | ok bodyInsns =>
                  simp only [jpLive, capturedMap, cjp, pcBody, hbodyC, pure, Except.pure,
                    Except.ok.injEq] at hcomp
                  subst hcomp
                  rw [List.append_assoc] at hcode hfall
                  obtain ⟨hcodeJa, hcodeRest⟩ := CodeAt.split_append hcode
                  obtain ⟨hcodeJp, hcodeBody⟩ := CodeAt.split_append hcodeRest
                  simp only [slotsLen_cons, slotsLen_nil, Insn.slots, Nat.add_zero] at hcodeJp hcodeBody
                  have hjpRel' : JpCompileRel prog pl (cjp :: jpMap) (ijp :: impJps) (sig :: jpSigs) :=
                    .cons rfl rfl rfl rfl hndP (regMapWf_filter hwf _) hcapDisj hprLen hprNd hprSpec'
                      ⟨tokP, huniqP, hckJp⟩ ⟨none, hjpC, FallOk.none_ _ _⟩ hcodeJp hjpRel
                  have hend : pc + slotsLen ([Insn.ja offOver] ++ (jpInsns ++ bodyInsns)) =
                      pcBody + slotsLen bodyInsns := by
                    simp only [pcBody, slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]; omega
                  have hfallB : FallOk (cjp :: jpMap) (fallUnder jpId fall) (pcBody + slotsLen bodyInsns) :=
                    FallOk.under (FallOk.of_eq hfall hend) cjp
                  obtain ⟨kBody, hkBodyLe, hBody⟩ := ih manyVars liveTok (sig :: jpSigs) impEnv (ijp :: impJps) mem
                    regMap (cjp :: jpMap) pcBody body bodyInsns res (fallUnder jpId fall)
                    hckBody hwf hjpRel' hbodyC hcodeBody hev hno hnt hav hfallB
                  refine ⟨1 + kBody, by steps_bound, fun st hpc hat hagree hcap => ?_⟩
                  refine ExecSteps.then_halt (exec_ja (hpc ▸ hcodeJa) hoff) fun st1 hP1 hsz1 hfr1 => ?_
                  obtain ⟨hpc1, hmem1, hregs1⟩ := hP1
                  have hk1 : Kept pl.frame [] st st1 := Kept.of_scratch hmem1 fun r _ _ => hregs1 r
                  obtain ⟨hagree1, hcapT⟩ := agree_kept0 hwf hprot hagree hcap hk1
                  exact hBody st1 (by rw [hpc1, hpc]) (hat.kept hk1 hsz1 hfr1) hagree1
                    ⟨regsAgree_filter_key _ hagree1, hcapT⟩
          · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hcomp
            let cjp0 : CompiledJp := { jpId, targetPc := pc, params, paramRegs, capturedMap }
            cases hprobe : compileCode pl regMap (cjp0 :: jpMap) (some jpId) pc body with
            | error _ => simp only [jpLive, capturedMap, cjp0, hprobe] at hcomp; cases hcomp
            | ok probe =>
              simp only [jpLive, capturedMap, cjp0, hprobe] at hcomp
              let cjp : CompiledJp :=
                { jpId, targetPc := pc + slotsLen probe, params, paramRegs, capturedMap }
              cases hbodyC : compileCode pl regMap (cjp :: jpMap) (some jpId) pc body with
              | error _ => simp only [jpLive, capturedMap, cjp, hbodyC] at hcomp; cases hcomp
              | ok bodyInsns =>
                simp only [jpLive, capturedMap, cjp, hbodyC] at hcomp
                by_cases hlenEq : slotsLen bodyInsns = slotsLen probe
                · simp only [hlenEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcomp
                  cases hjpC : compileCode pl ((manyParamIds params).zip paramRegs ++ capturedMap) jpMap fall
                      (pc + slotsLen probe) jpBody with
                  | error _ => simp only [jpLive, capturedMap, hjpC] at hcomp; cases hcomp
                  | ok jpInsns =>
                    simp only [jpLive, capturedMap, hjpC, pure, Except.pure, Except.ok.injEq] at hcomp
                    subst hcomp
                    obtain ⟨hcodeBody, hcodeJp⟩ := CodeAt.split_append hcode
                    rw [hlenEq] at hcodeJp
                    have hjpRel' : JpCompileRel prog pl (cjp :: jpMap) (ijp :: impJps) (sig :: jpSigs) :=
                      .cons rfl rfl rfl rfl hndP (regMapWf_filter hwf _) hcapDisj hprLen hprNd hprSpec'
                        ⟨tokP, huniqP, hckJp⟩
                        ⟨fall, hjpC, FallOk.of_eq hfall (by simp only [cjp]; rw [slotsLen_append, hlenEq]; omega)⟩
                        hcodeJp hjpRel
                    have hfallB : FallOk (cjp :: jpMap) (some jpId) (pc + slotsLen bodyInsns) := by
                      intro j hjj
                      simp only [Option.some.injEq] at hjj
                      subst hjj
                      exact ⟨cjp, by simp [List.find?, cjp], by simp [cjp, hlenEq]⟩
                    obtain ⟨kBody, hkBodyLe, hBody⟩ := ih manyVars liveTok (sig :: jpSigs) impEnv
                      (ijp :: impJps) mem regMap (cjp :: jpMap) pc body bodyInsns res (some jpId)
                      hckBody hwf hjpRel' hbodyC hcodeBody hev hno hnt hav hfallB
                    refine ⟨kBody, by rw [Nat.succ_mul]; omega,
                      fun st hpc hat hagree hcap => ?_⟩
                    exact hBody st hpc hat hagree ⟨regsAgree_filter_key _ hagree, hcap⟩
                · simp only [hlenEq, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true, throw, throwThe,
                    MonadExceptOf.throw] at hcomp
                  cases hcomp
    | jpLoop jpId params initArgs loopBody =>
      simp only [checkQttLinearCode] at hck
      cases hjp : checkJpParams manyVars params with
      | none => simp [hjp] at hck
      | some tokP =>
        simp only [hjp, Bool.and_eq_true] at hck
        obtain ⟨_, hckLoop⟩ := hck
        obtain ⟨hndP, huniqP, _, _, _⟩ := checkJpParams_spec hjp
        simp only [compileCode, bind, Except.bind] at hcomp
        let loopLive := removeVars (manyParamIds params)
          (liveManyVars ((jpId, params) :: jpMapToParams jpMap) loopBody)
        let capturedMap := regMap.filter (fun p => loopLive.contains p.1)
        let used := capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap
        cases hprs : allocLocs pl jpMap ((manyParamIds params).zip ((selectManyArgs params initArgs).map (argLoc regMap))) used with
        | none => simp only [loopLive, capturedMap, used, hprs, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
        | some paramRegs =>
          simp only [loopLive, capturedMap, used, hprs] at hcomp
          obtain ⟨hprLen, hprSpec, hprNd⟩ := allocLocs_spec hprs
          clear hprLen
          by_cases hprLen : paramRegs.length = (manyParamIds params).length
          rotate_left
          · simp only [bne_iff_ne.mpr hprLen, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hcomp
            cases hcomp
          simp only [hprLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcomp
          cases hinitC : emitArgMoves regMap paramRegs (selectManyArgs params initArgs) with
          | error _ => simp only [hinitC] at hcomp; cases hcomp
          | ok initInsns =>
            simp only [hinitC] at hcomp
            let pcHeader := pc + slotsLen initInsns
            let cjp : CompiledJp := { jpId, targetPc := pcHeader, params, paramRegs, capturedMap }
            let loopRegMap := (manyParamIds params).zip paramRegs ++ capturedMap
            cases hbodyC : compileCode pl loopRegMap (cjp :: jpMap) (fallUnder jpId fall) pcHeader loopBody with
            | error _ => simp only [loopLive, capturedMap, pcHeader, cjp, loopRegMap, hbodyC] at hcomp; cases hcomp
            | ok bodyInsns =>
              simp only [loopLive, capturedMap, pcHeader, cjp, loopRegMap, hbodyC, pure, Except.pure, Except.ok.injEq] at hcomp
              subst hcomp
              obtain ⟨hcodeInit, hcodeBody⟩ := CodeAt.split_append hcode
              simp only [evalLcnfImp] at hev
              cases hbind : bindImpJpParams impEnv impEnv params initArgs with
              | none => simp [hbind] at hev; exact absurd hev.symm hnt
              | some env1 =>
                simp only [hbind] at hev
                let sig : JpSig := { jpId, params, manyVars }
                let ijp : ImpJpEntry := { jpId, params, declEnv := impEnv, jpBody := loopBody, isLoop := true }
                have hcapDisj : ∀ p ∈ capturedMap, p.1 ∉ manyParamIds params := by
                  intro p hp
                  have hf := (List.mem_filter.mp hp).2
                  simp only [list_contains_true_iff] at hf
                  have hrm := (List.mem_filter.mp hf).2
                  simp only [Bool.not_eq_true', list_contains_false_iff] at hrm
                  exact hrm
                have hjpRel' : JpCompileRel prog pl (cjp :: jpMap) (ijp :: impJps) (sig :: jpSigs) :=
                  .cons rfl rfl rfl rfl hndP (regMapWf_filter hwf _) hcapDisj hprLen hprNd
                    (fun r hr => let ⟨h1, h2⟩ := hprSpec r hr;
                      ⟨h1, fun hm => h2 (List.mem_append_left _ hm),
                           fun hm => h2 (List.mem_append_right _ hm)⟩)
                    ⟨tokP, huniqP, hckLoop⟩
                    ⟨fallUnder jpId fall, hbodyC,
                      FallOk.under (FallOk.of_eq hfall (by simp only [cjp, pcHeader, slotsLen_append]; omega)) cjp⟩
                    hcodeBody hjpRel
                have hwfLoop : RegMapWf pl.frame loopRegMap :=
                  regMapWf_zip_append (fun r hr => (hprSpec r hr).1) (regMapWf_filter hwf _)
                have hInit := exec_emitArgMoves (prog := prog) (impEnv := impEnv) hwf hprNd
                  (fun r hr => (hprSpec r hr).1) hinitC
                obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (manyParamIds params ++ manyVars) tokP (sig :: jpSigs)
                  env1 (ijp :: impJps) mem loopRegMap (cjp :: jpMap) pcHeader loopBody bodyInsns res (fallUnder jpId fall)
                  hckLoop hwfLoop hjpRel' hbodyC hcodeBody hev hno hnt hav (FallOk.under (FallOk.of_eq hfall (by simp only [cjp, pcHeader, slotsLen_append]; omega)) cjp)
                refine ⟨initInsns.length + kBody, by steps_bound, fun st hpc hat hagree hcap => ?_⟩
                refine ExecSteps.then_halt (hInit st hat.ready hagree (hpc ▸ hcodeInit))
                  fun st1 hP1 hsz1 hfr1 => ?_
                obtain ⟨hpc1, hk1, hvals1⟩ := hP1
                have hcapSelf : RegsAgree impEnv capturedMap st1 :=
                  (regsAgree_filter_key _ hagree).kept (regMapWf_filter hwf _) hk1 fun p hp hm =>
                    (hprSpec p.2 hm).2 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
                have hcapTail : JpCapturedAgree jpMap impJps st1 :=
                  captured_kept hcap hprot hk1 fun d hd => (hprSpec d hd).2
                have hagree1 : RegsAgree env1 loopRegMap st1 :=
                  regsAgree_bind_many_and_cap hndP hbind hprLen hcapSelf hcapDisj hvals1
                exact hBody st1 (by rw [hpc1, hpc]) (hat.kept hk1 hsz1 hfr1) hagree1 ⟨hcapSelf, hcapTail⟩
    | jmp jpId args =>
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hfind : jpMap.find? (fun j => j.jpId == jpId) with
      | none => simp only [hfind, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
      | some cjp =>
        simp only [hfind] at hcomp
        cases hlenB : (args.length != cjp.params.length) with
        | true => simp only [hlenB, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
        | false =>
          simp only [hlenB, Bool.false_eq_true, ↓reduceIte] at hcomp
          cases hmv : emitArgMoves regMap cjp.paramRegs (selectManyArgs cjp.params args) with
          | error _ => simp only [hmv] at hcomp; cases hcomp
          | ok moveInsns =>
            simp only [hmv] at hcomp
            have hshape : (insns = moveInsns ∧ cjp.targetPc = pc + slotsLen moveInsns) ∨
                (∃ off, insns = moveInsns ++ [.ja off] ∧
                  checkedInt16Off ((cjp.targetPc : Int) - (((pc + slotsLen moveInsns : Nat) : Int) + 1))
                    = .ok off) := by
              by_cases hf : (fall == some jpId) = true
              · simp only [hf, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcomp
                subst hcomp
                refine Or.inl ⟨rfl, ?_⟩
                obtain ⟨c', hc', ht'⟩ := hfall jpId (by simpa using hf)
                rw [hfind] at hc'
                cases hc'
                exact ht'
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcomp
                cases hoff : checkedInt16Off ((cjp.targetPc : Int) -
                    (((pc + slotsLen moveInsns : Nat) : Int) + 1)) with
                | error _ => simp only [hoff] at hcomp; cases hcomp
                | ok off =>
                  simp only [hoff, pure, Except.pure, Except.ok.injEq] at hcomp
                  exact Or.inr ⟨off, hcomp.symm, rfl⟩
            have hlay : ∃ kJ, insns.length = moveInsns.length + kJ ∧ CodeAt prog pc moveInsns ∧
                ∀ st1 : VmState, st1.pc = pc + slotsLen moveInsns →
                  ExecSteps prog kJ st1 (fun st2 => st2.pc = cjp.targetPc ∧ st2.mem = st1.mem ∧
                    ∀ r, st2.getReg r = st1.getReg r) := by
              rcases hshape with ⟨rfl, htgt⟩ | ⟨off, rfl, hoff⟩
              · exact ⟨0, rfl, hcode, fun st1 hpc1 =>
                  ExecSteps.refl prog st1 ⟨hpc1.trans htgt.symm, rfl, fun _ => rfl⟩⟩
              · obtain ⟨hcodeMv, hcodeJa⟩ := CodeAt.split_append hcode
                refine ⟨1, by simp, hcodeMv, fun st1 hpc1 => ?_⟩
                obtain ⟨_, hpcJ, hinsnJ⟩ := CodeAt.singleton (hpc1 ▸ hcodeJa)
                refine ExecSteps.step_jump hpcJ hinsnJ fun hcu => ?_
                rw [stepInsn_at hcu hpcJ hinsnJ]
                show StepOutcome.cont { st1 with cu := st1.cu - 1, pc := jumpTargetPc st1.pc off } = _
                rw [hpc1, jumpTargetPc_of_checked hoff]
            obtain ⟨kJ, hlenJ, hcodeMv, hJmp⟩ := hlay
            have hfindRel : ∃ ijp tailImp sig tailSig jpTail jpInsns,
                findImpJpWithTail jpId impJps = some (ijp, tailImp) ∧
                cjp.params = ijp.params ∧ sig.params = ijp.params ∧
                noDupNat (cjp.params.map (·.id)) = true ∧
                RegMapWf pl.frame cjp.capturedMap ∧
                (∀ p ∈ cjp.capturedMap, p.1 ∉ manyParamIds cjp.params) ∧
                cjp.paramRegs.length = (manyParamIds cjp.params).length ∧
                cjp.paramRegs.Nodup ∧
                (∀ r ∈ cjp.paramRegs, locOk pl.frame r = true ∧ r ∉ cjp.capturedMap.map Prod.snd ∧
                  r ∉ jpMapProtectedRegs jpTail) ∧
                (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
                  checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
                    (if ijp.isLoop then sig :: tailSig else tailSig) ijp.jpBody = true) ∧
                (∃ fallJ, compileCode pl ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap)
                  (if ijp.isLoop then cjp :: jpTail else jpTail) fallJ cjp.targetPc ijp.jpBody = .ok jpInsns ∧
                  FallOk (if ijp.isLoop then cjp :: jpTail else jpTail) fallJ
                    (cjp.targetPc + slotsLen jpInsns)) ∧
                CodeAt prog cjp.targetPc jpInsns ∧
                JpCompileRel prog pl (if ijp.isLoop then cjp :: jpTail else jpTail)
                  (if ijp.isLoop then ijp :: tailImp else tailImp)
                  (if ijp.isLoop then sig :: tailSig else tailSig) ∧
                (∀ vm, JpCapturedAgree jpMap impJps vm →
                  RegsAgree ijp.declEnv cjp.capturedMap vm ∧ JpCapturedAgree jpTail tailImp vm) := by
              clear hck hwf hcodeMv hcode hav hev hno hnt hprot hlenB hmv hJmp hcomp hfall hlenJ
              induction hjpRel with
              | nil => simp at hfind
              | @cons cj ij sg jR iR sR jIns h1 h2 h3 h4 hnd hwfC hdisj hlen hndR hrSpec hckB hcompB hcodeB hrest ihR =>
                simp only [List.find?] at hfind
                cases hm : (cj.jpId == jpId) with
                | true =>
                  simp only [hm, Option.some.injEq] at hfind; subst hfind
                  have hmIj : (ij.jpId == jpId) = true := by rw [← h1]; exact hm
                  refine ⟨ij, iR, sg, sR, jR, jIns, by simp [findImpJpWithTail, hmIj],
                    h3, h4, hnd, hwfC, hdisj, hlen, hndR, hrSpec, hckB, hcompB, hcodeB, ?_,
                    fun _ hcap => hcap⟩
                  cases hlp : ij.isLoop with
                  | false => simpa [hlp] using hrest
                  | true =>
                    simp only [hlp, ↓reduceIte]
                    exact .cons h1 h2 h3 h4 hnd hwfC hdisj hlen hndR hrSpec
                      (by simpa [hlp] using hckB) (by simpa [hlp] using hcompB) hcodeB hrest
                | false =>
                  simp only [hm] at hfind
                  have hmIj : (ij.jpId == jpId) = false := by rw [← h1]; exact hm
                  obtain ⟨ij', ti, sg', ts, jt, ji, hfi, rest⟩ := ihR hfind
                  refine ⟨ij', ti, sg', ts, jt, ji, by simp [findImpJpWithTail, hmIj, hfi],
                    rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
                    rest.2.2.2.2.2.1, rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1,
                    rest.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.1,
                    rest.2.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.2.1,
                    fun vm hcap => rest.2.2.2.2.2.2.2.2.2.2.2.2 vm hcap.2⟩
            obtain ⟨ijp, tailImp, sig, tailSig, jpTail, jpInsns, hfi, hcpEq, hspEq, hndP,
                    hwfCap, hcapDisj, hprLen, hprNd, hprSpec, ⟨tokP, _, hckJpBody⟩,
                    ⟨fallJ, hcompJp, hfallJ⟩, hcodeJp, hjpRelNext, hcapExtract⟩ := hfindRel
            simp only [evalLcnfImp, hfi] at hev
            rw [← hcpEq] at hev
            cases hbind : bindImpJpParams impEnv ijp.declEnv cjp.params args with
            | none => simp [hbind] at hev; exact absurd hev.symm hnt
            | some env' =>
              simp only [hbind] at hev
              have hwfNext : RegMapWf pl.frame ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap) :=
                regMapWf_zip_append (fun r hr => (hprSpec r hr).1) hwfCap
              have hMv := exec_emitArgMoves (prog := prog) (impEnv := impEnv) hwf hprNd
                (fun r hr => (hprSpec r hr).1) hmv
              obtain ⟨kJp, hkJpLe, hJp⟩ := ih (manyParamIds sig.params ++ sig.manyVars) tokP
                (if ijp.isLoop then sig :: tailSig else tailSig)
                env' (if ijp.isLoop then ijp :: tailImp else tailImp) mem
                ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap)
                (if ijp.isLoop then cjp :: jpTail else jpTail)
                cjp.targetPc ijp.jpBody jpInsns res fallJ
                hckJpBody hwfNext hjpRelNext hcompJp hcodeJp hev hno hnt hav hfallJ
              refine ⟨moveInsns.length + kJ + kJp, by have := CodeAt.length_le hcode; rw [Nat.succ_mul]; omega,
                fun st hpc hat hagree hcap => ?_⟩
              have hstepAll : ExecSteps prog (moveInsns.length + kJ) st (fun st2 =>
                  st2.pc = cjp.targetPc ∧ Kept pl.frame cjp.paramRegs st st2 ∧
                  ∀ d a, (d, a) ∈ cjp.paramRegs.zip (selectManyArgs cjp.params args) →
                    ∀ v, evalImpArg impEnv a = some v → locVal st2 d = v) :=
                ExecSteps.trans (hMv st hat.ready hagree (hpc ▸ hcodeMv)) fun st1 hP1 _ _ => by
                obtain ⟨hpc1, hk1, hvals1⟩ := hP1
                refine ExecSteps.weaken (hJmp st1 (by rw [hpc1, hpc])) fun st2 hP2 => ?_
                obtain ⟨hpc2, hmem2, hregs2⟩ := hP2
                have hk2 : Kept pl.frame [] st1 st2 := Kept.of_scratch hmem2 fun r _ _ => hregs2 r
                exact ⟨hpc2, hk1.trans hk2 nofun, fun d a hm v hv =>
                  (hk2.locs d (hprSpec d (List.of_mem_zip hm).1).1 List.not_mem_nil).trans
                    (hvals1 d a hm v hv)⟩
              refine ExecSteps.then_halt hstepAll fun st2 hP2 hsz2 hfr2 => ?_
              obtain ⟨hpc2, hk2, hvals2⟩ := hP2
              obtain ⟨hcapSelf0, hcapTail0⟩ := hcapExtract st hcap
              have hcapSelf2 : RegsAgree ijp.declEnv cjp.capturedMap st2 :=
                hcapSelf0.kept hwfCap hk2 fun p hp hm =>
                  (hprSpec p.2 hm).2.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
              have hcapTail2 : JpCapturedAgree jpTail tailImp st2 := by
                have hrelTail : JpCompileRel prog pl jpTail tailImp tailSig := by
                  cases hlp : ijp.isLoop <;> simp only [hlp] at hjpRelNext
                  · exact hjpRelNext
                  · cases hjpRelNext with | cons _ _ _ _ _ _ _ _ _ _ _ _ _ hr => exact hr
                exact captured_kept (used := []) hcapTail0 (jpMapProtectedRegs_ok hrelTail) hk2
                  fun d hd => (hprSpec d hd).2.2
              have hagree2 : RegsAgree env' ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap) st2 :=
                regsAgree_bind_many_and_cap hndP hbind hprLen hcapSelf2 hcapDisj hvals2
              have hcapNext : JpCapturedAgree (if ijp.isLoop then cjp :: jpTail else jpTail)
                  (if ijp.isLoop then ijp :: tailImp else tailImp) st2 := by
                cases ijp.isLoop
                · exact hcapTail2
                · exact ⟨hcapSelf2, hcapTail2⟩
              exact hJp st2 hpc2 (hat.kept hk2 hsz2 hfr2) hagree2 hcapNext
    | ifCond cond lhs rhs thenB elseB =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨_, _⟩, hckT⟩, hckF⟩ := hck
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hops : emitCond regMap cond lhs rhs with
      | error _ => simp [hops] at hcomp
      | ok t =>
        obtain ⟨pre, cond', rL, src⟩ := t
        simp only [hops] at hcomp
        let pcElse := pc + slotsLen pre + 1
        cases heC : compileCode pl regMap jpMap none pcElse elseB with
        | error _ => simp [pcElse, heC] at hcomp
        | ok elseInsns =>
          simp only [pcElse, heC] at hcomp
          cases hoff : checkedInt16Off (slotsLen elseInsns : Int) with
          | error _ => simp [hoff] at hcomp
          | ok off =>
            simp only [hoff] at hcomp
            let pcThen := pcElse + slotsLen elseInsns
            cases htC : compileCode pl regMap jpMap fall pcThen thenB with
            | error _ => simp only [pcElse, pcThen, htC] at hcomp; cases hcomp
            | ok thenInsns =>
              simp only [pcElse, pcThen, htC, pure, Except.pure, Except.ok.injEq] at hcomp
              subst hcomp
              obtain ⟨hcodeRest1, hcodeThen⟩ := CodeAt.split_append hcode
              obtain ⟨hcodePJ, hcodeElse⟩ := CodeAt.split_append hcodeRest1
              have hslPJ : slotsLen (pre ++ [jccInsn cond' rL off src]) = slotsLen pre + 1 := by
                rw [slotsLen_append, slotsLen_jccInsn]
              simp only [evalLcnfImp] at hev
              cases hlv : evalImpArg impEnv lhs <;> cases hrv : evalImpArg impEnv rhs <;>
                simp only [hlv, hrv] at hev
              · exact absurd hev.symm hnt
              · exact absurd hev.symm hnt
              · exact absurd hev.symm hnt
              · rename_i lv rv
                have hjcc := exec_condJcc (prog := prog) hwf hops hlv hrv hoff
                cases hc : evalJcc64 cond lv rv with
                | false =>
                  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
                  have hce' : CodeAt prog pcElse elseInsns := by
                    simpa [pcElse, hslPJ, Nat.add_assoc] using hcodeElse
                  obtain ⟨kE, hkELe, hE⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                    pcElse elseB elseInsns res none hckF hwf hjpRel heC hce' hev hno hnt hav (FallOk.none_ _ _)
                  refine ⟨pre.length + 1 + kE, by steps_bound,
                    fun st hpc hat hagree hcap => ?_⟩
                  refine ExecSteps.then_halt (hjcc st hat.ready hagree (hpc ▸ hcodePJ))
                    fun st3 hP3 hsz3 hfr3 => ?_
                  obtain ⟨hpc3, hk3⟩ := hP3
                  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc3
                  obtain ⟨hag3, hcap3⟩ := agree_kept0 hwf hprot hagree hcap hk3
                  exact hE st3 (by rw [hpc3, hpc]) (hat.kept hk3 hsz3 hfr3) hag3 hcap3
                | true =>
                  simp only [hc, ↓reduceIte] at hev
                  have hct' : CodeAt prog pcThen thenInsns := by
                    rw [show pcThen = pc + slotsLen (pre ++ [jccInsn cond' rL off src] ++ elseInsns) by
                      simp only [pcThen, pcElse, slotsLen_append, slotsLen_jccInsn]; omega]
                    exact hcodeThen
                  obtain ⟨kT, hkTLe, hT⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                    pcThen thenB thenInsns res fall hckT hwf hjpRel htC hct' hev hno hnt hav
                      (FallOk.of_eq hfall (by simp only [pcThen, pcElse, slotsLen_append, slotsLen_jccInsn]; omega))
                  refine ⟨pre.length + 1 + kT, by steps_bound,
                    fun st hpc hat hagree hcap => ?_⟩
                  refine ExecSteps.then_halt (hjcc st hat.ready hagree (hpc ▸ hcodePJ))
                    fun st3 hP3 hsz3 hfr3 => ?_
                  obtain ⟨hpc3, hk3⟩ := hP3
                  simp only [hc, ↓reduceIte] at hpc3
                  obtain ⟨hag3, hcap3⟩ := agree_kept0 hwf hprot hagree hcap hk3
                  exact hT st3 (by rw [hpc3, hpc]) (hat.kept hk3 hsz3 hfr3) hag3 hcap3
    | casesTag scrut arms defArm =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨_, hckArms⟩, hckDef⟩ := hck
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hs : argReg 8 regMap scrut with
      | error _ => simp only [hs] at hcomp; cases hcomp
      | ok sq =>
        obtain ⟨sInsns, rS⟩ := sq
        have hrS9 := argReg_ne9 hwf hs
        simp only [hs] at hcomp
        let pc0 := pc + slotsLen sInsns
        cases hdefC : compileCode pl regMap jpMap none (pc0 + casesHeaderSlots arms) defArm with
        | error _ => simp only [pc0, hdefC] at hcomp; cases hcomp
        | ok defInsns =>
          simp only [pc0, hdefC] at hcomp
          cases haC : compileCasesArms pl regMap jpMap rS pc0 defInsns arms with
          | error _ => simp only [pc0, haC] at hcomp; cases hcomp
          | ok armsInsns =>
            simp only [pc0, haC, pure, Except.pure, Except.ok.injEq] at hcomp
            subst hcomp
            obtain ⟨hcodeS, hcodeArms⟩ := CodeAt.split_append hcode
            simp only [evalLcnfImp] at hev
            cases htag : evalImpArg impEnv scrut with
            | none => simp [htag] at hev; exact absurd hev.symm hnt
            | some tagVal =>
              simp only [htag] at hev
              have harmsExec : ∀ (as : List (UInt64 × LcnfCode)) (pcA : Nat) (aInsns : List Insn),
                  pcA + casesHeaderSlots as = pc0 + casesHeaderSlots arms →
                  checkQttLinearArms manyVars liveTok jpSigs as = true →
                  compileCasesArms pl regMap jpMap rS pcA defInsns as = .ok aInsns →
                  CodeAt prog pcA aInsns →
                  (match as.find? (fun p => p.1 == tagVal) with
                   | some (_, armCode) => evalLcnfImp f impEnv impJps mem armCode
                   | none => evalLcnfImp f impEnv impJps mem defArm) = res →
                  ∃ stepsA : Nat, stepsA ≤ casesHeaderSlots as + f * prog.numSlots ∧ ∀ st1,
                    st1.pc = pcA → At pl.frame mem st1 → st1.getReg rS = tagVal →
                    RegsAgree impEnv regMap st1 → JpCapturedAgree jpMap impJps st1 →
                    ReachesHalt prog stepsA st1 (outcomeExitCode res)
                      (OutcomeMatch pl.frame res (outcomeExitCode res)) := by
                intro as
                induction as with
                | nil =>
                  intro pcA aInsns hpcDef _ hac hca heva
                  simp only [compileCasesArms, pure, Except.pure, Except.ok.injEq] at hac
                  subst hac
                  simp only [casesHeaderSlots, Nat.add_zero] at hpcDef
                  simp only [List.find?_nil] at heva
                  obtain ⟨kD, hkDLe, hD⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                    pcA defArm defInsns res none hckDef hwf hjpRel (hpcDef ▸ hdefC) hca heva hno hnt hav (FallOk.none_ _ _)
                  exact ⟨kD, by simp only [casesHeaderSlots]; omega, fun st1 hpc1 hat1 _ hagree1 hcap1 =>
                    hD st1 hpc1 hat1 hagree1 hcap1⟩
                | cons arm rest ihr =>
                  intro pcA aInsns hpcDef hcka hac hca heva
                  obtain ⟨armTag, armCode⟩ := arm
                  simp only [checkQttLinearArms, Bool.and_eq_true] at hcka
                  simp only [compileCasesArms, bind, Except.bind] at hac
                  let pcAfterJcc := pcA + casesArmHeaderSlots armTag
                  cases hrestC : compileCasesArms pl regMap jpMap rS pcAfterJcc defInsns rest with
                  | error _ => simp only [pcAfterJcc, hrestC] at hac; cases hac
                  | ok restInsns =>
                    simp only [pcAfterJcc, hrestC] at hac
                    cases hoff : checkedInt16Off (slotsLen restInsns : Int) with
                    | error _ => simp only [hoff] at hac; cases hac
                    | ok off =>
                      simp only [hoff] at hac
                      let pcArm := pcAfterJcc + slotsLen restInsns
                      cases harmC : compileCode pl regMap jpMap none pcArm armCode with
                      | error _ => simp only [pcAfterJcc, pcArm, harmC] at hac; cases hac
                      | ok armInsns =>
                        simp only [pcAfterJcc, pcArm, harmC, pure, Except.pure, Except.ok.injEq] at hac
                        subst hac
                        obtain ⟨hca1, hcodeArm⟩ := CodeAt.split_append hca
                        obtain ⟨hcodeBranch, hcodeRest⟩ := CodeAt.split_append hca1
                        obtain ⟨kBr, hkBrLe, hBr⟩ := exec_casesBranch (k := pl.frame)
                          (tagVal := tagVal) hrS9 hoff hcodeBranch
                        simp only [List.find?] at heva
                        cases hmatch : (armTag == tagVal) with
                        | true =>
                          simp only [hmatch] at heva
                          have htagEq : (tagVal == armTag) = true :=
                            beq_iff_eq.mpr (beq_iff_eq.mp hmatch).symm
                          have hcaArm' : CodeAt prog pcArm armInsns := by
                            simpa [pcArm, pcAfterJcc, slotsLen_append, slotsLen_emitCasesArmBranch,
                              Nat.add_assoc] using hcodeArm
                          obtain ⟨kArm, hkArmLe, hArm⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                            pcArm armCode armInsns res none hcka.1 hwf hjpRel harmC hcaArm' heva hno hnt hav (FallOk.none_ _ _)
                          refine ⟨kBr + kArm, by simp only [casesHeaderSlots]; omega, fun st1 hpc1 hat1 hrS hagree1 hcap1 => ?_⟩
                          refine ExecSteps.then_halt (hBr st1 hpc1 hat1.ready.size hrS) fun st3 hP3 hsz3 hfr3 => ?_
                          obtain ⟨hpc3, hk3, _⟩ := hP3
                          obtain ⟨hag3, hcap3⟩ := agree_kept0 hwf hprot hagree1 hcap1 hk3
                          simp only [htagEq, ↓reduceIte] at hpc3
                          exact hArm st3 hpc3 (hat1.kept hk3 hsz3 hfr3) hag3 hcap3
                        | false =>
                          simp only [hmatch] at heva
                          have htagNe : (tagVal == armTag) = false := by
                            rw [Bool.eq_false_iff]; intro heq
                            have h1 : armTag = tagVal := (beq_iff_eq.mp heq).symm
                            simp [h1] at hmatch
                          have hcaRest' : CodeAt prog pcAfterJcc restInsns := by
                            simpa [pcAfterJcc, slotsLen_emitCasesArmBranch] using hcodeRest
                          have hpcDefRest : pcAfterJcc + casesHeaderSlots rest = pc0 + casesHeaderSlots arms := by
                            simp only [casesHeaderSlots] at hpcDef
                            dsimp only [pcAfterJcc]; omega
                          obtain ⟨kRest, hkRestLe, hRest⟩ := ihr pcAfterJcc restInsns hpcDefRest hcka.2 hrestC hcaRest' heva
                          refine ⟨kBr + kRest, by simp only [casesHeaderSlots]; omega, fun st1 hpc1 hat1 hrS hagree1 hcap1 => ?_⟩
                          refine ExecSteps.then_halt (hBr st1 hpc1 hat1.ready.size hrS) fun st3 hP3 hsz3 hfr3 => ?_
                          obtain ⟨hpc3, hk3, hrS3⟩ := hP3
                          obtain ⟨hag3, hcap3⟩ := agree_kept0 hwf hprot hagree1 hcap1 hk3
                          simp only [htagNe, Bool.false_eq_true, ↓reduceIte] at hpc3
                          exact hRest st3 hpc3 (hat1.kept hk3 hsz3 hfr3) hrS3 hag3 hcap3
              obtain ⟨kArms, hkArmsLe, hArms⟩ := harmsExec arms pc0 armsInsns rfl hckArms haC hcodeArms hev
              have hhead := casesHeaderSlots_le_compileCasesArms arms pc0 armsInsns haC
              have hplace := hcode.2.2.2.1
              rw [slotsLen_append] at hplace
              have hsLen := length_le_slotsLen sInsns
              refine ⟨sInsns.length + kArms, by rw [Nat.succ_mul]; omega, fun st hpc hat hagree hcap => ?_⟩
              have hstepS := exec_argReg hat.ready hwf hagree htag hs (hpc ▸ hcodeS) (by decide)
              refine ExecSteps.then_halt hstepS fun st1 hP1 hsz1 hfr1 => ?_
              obtain ⟨hpc1, hmem1, hrS, hoth1⟩ := hP1
              have hk1 : Kept pl.frame [] st st1 := Kept.of_scratch hmem1 fun r h8 _ => hoth1 r h8
              obtain ⟨hag1, hcap1⟩ := agree_kept0 hwf hprot hagree hcap hk1
              exact hArms st1 (by rw [hpc1, hpc]) (hat.kept hk1 hsz1 hfr1) hrS hag1 hcap1
    | abortWith errCode tok =>
      simp only [compileCode, pure, Except.pure, Except.ok.injEq] at hcomp
      subst hcomp
      simp only [evalLcnfImp] at hev; subst hev
      refine ⟨1 + 1, by steps_bound, fun st hpc hat _ _ => ?_⟩
      have hab := exec_abortSeq hcode st hpc hat.frames hat.ready.size
      exact fun fuel hf hcu => by
        obtain ⟨st', hrun, hr0, hm'⟩ := hab fuel hf hcu
        exact ⟨st', hrun, rfl, hr0, by rw [hm']; exact hat.mask⟩
    | ret retVal tok =>
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hr : emitLoadArg 0 regMap retVal with
      | error _ => simp [hr] at hcomp
      | ok rInsns =>
        simp only [hr, pure, Except.pure, Except.ok.injEq] at hcomp
        subst hcomp
        obtain ⟨hcodeR, hcodeExit⟩ := CodeAt.split_append hcode
        simp only [evalLcnfImp] at hev
        cases hv : evalImpArg impEnv retVal with
        | none => simp [hv] at hev; exact absurd hev.symm hnt
        | some rv =>
          simp only [hv] at hev; subst hev
          refine ⟨rInsns.length + 1, by steps_bound, fun st hpc hat hagree _ => ?_⟩
          have hstepR := exec_emitLoadArg hat.ready hwf hagree hv hr (hpc ▸ hcodeR) (by decide)
          refine ExecSteps.then_halt hstepR fun st1 hP1 _ hfr1 => ?_
          obtain ⟨hpc1, hmem1, hr0_1, _⟩ := hP1
          have hce1 : CodeAt prog st1.pc [.exit] := by rw [hpc1, hpc]; exact hcodeExit
          obtain ⟨_, hpcE, hinsnE⟩ := CodeAt.singleton hce1
          refine ReachesHalt.step1 fun hcu => ?_
          have hs := stepInsn_at hcu hpcE hinsnE
          have hfr0 : st1.frames.size = 0 := by rw [hfr1, hat.frames]; rfl
          simp only [hfr0, Nat.lt_irrefl, ↓reduceIte] at hs
          exact ⟨{ st1 with cu := st1.cu - 1 }, hs, rfl, hr0_1,
            (congrArg (frameMask pl.frame) hmem1).trans hat.mask⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileCode_sound

end Trjitt.Lcnf
