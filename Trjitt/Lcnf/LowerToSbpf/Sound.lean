import Trjitt.Lcnf.LowerToSbpf.Exec

/-!
# Soundness of the compiler

`compileCode_sound`: compiled code placed at its pc runs, from any state agreeing with the source
environment, to the halt the source evaluation `evalLcnfImp` reaches (return value, abort code or
trap) in at most `fuel * prog.numSlots` steps. The function-level theorems
`compileLcnfToSbpf_sound_outcome`, `_sound`, `_abort_sound` and `_trap_sound` follow from it.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf
open Trjitt.Lcnf.ParallelMoves

attribute [local simp] reg0_toNat reg8_toNat reg9_toNat reg10_toNat

/-! ### 8. Universal Simulation Proof (`compileCode_sound` & Top-Level Theorems) -/

/-- Expected sBPF halt outcome matching a terminating `LcnfOutcome`. -/
def OutcomeMatch (res : LcnfOutcome) (code : ExitCode) (st' : VmState) : Prop :=
  match res with
  | .ok rv mem'      => code = .ok ∧ st'.getReg 0 = rv ∧ st'.mem = mem'
  | .abort ec mem'   => code = .ok ∧ st'.getReg 0 = ec ∧ st'.mem = mem'
  | .trap tc         => code = tc
  | .outOfFuel | .typeError => False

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
inductive JpCompileRel (prog : VerifiedProgram) : JpMap → ImpJpEnv → List JpSig → Prop where
  | nil : JpCompileRel prog [] [] []
  | cons {cjp : CompiledJp} {ijp : ImpJpEntry} {sig : JpSig}
      {jpRest : JpMap} {ijpRest : ImpJpEnv} {sigRest : List JpSig}
      {jpInsns : List Insn} :
      cjp.jpId = ijp.jpId →
      sig.jpId = ijp.jpId →
      cjp.params = ijp.params →
      sig.params = ijp.params →
      noDupNat (cjp.params.map (·.id)) = true →
      RegMapWf cjp.capturedMap →
      (∀ p ∈ cjp.capturedMap, p.1 ∉ manyParamIds cjp.params) →
      cjp.paramRegs.length = (manyParamIds cjp.params).length →
      noDupNat (cjp.paramRegs.map (·.toNat)) = true →
      (∀ r ∈ cjp.paramRegs, r.toNat < 7 ∧ r ∉ cjp.capturedMap.map Prod.snd ∧
        r ∉ jpMapProtectedRegs jpRest) →
      (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
        checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
          (if ijp.isLoop then sig :: sigRest else sigRest) ijp.jpBody = true) →
      (∃ fall, compileCode ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap)
        (if ijp.isLoop then cjp :: jpRest else jpRest) fall cjp.targetPc ijp.jpBody = .ok jpInsns ∧
        FallOk (if ijp.isLoop then cjp :: jpRest else jpRest) fall (cjp.targetPc + slotsLen jpInsns)) →
      CodeAt prog cjp.targetPc jpInsns →
      JpCompileRel prog jpRest ijpRest sigRest →
      JpCompileRel prog (cjp :: jpRest) (ijp :: ijpRest) (sig :: sigRest)

/-- Every captured variable of every active join point currently lives intact in `vm`. -/
def JpCapturedAgree : JpMap → ImpJpEnv → VmState → Prop
  | [], [], _ => True
  | cjp :: jpRest, ijp :: ijpRest, vm =>
    RegsAgree ijp.declEnv cjp.capturedMap vm ∧ JpCapturedAgree jpRest ijpRest vm
  | _, _, _ => False

private theorem jpCapturedAgree_frame {jpMap : JpMap} {impJps : ImpJpEnv} {vm vm' : VmState}
    (hcap : JpCapturedAgree jpMap impJps vm)
    (hpres : ∀ r ∈ jpMapProtectedRegs jpMap, vm'.getReg r = vm.getReg r) :
    JpCapturedAgree jpMap impJps vm' := by
  induction jpMap generalizing impJps with
  | nil =>
    cases impJps with
    | nil => trivial
    | cons _ _ => exact False.elim hcap
  | cons cjp jpRest ih =>
    cases impJps with
    | nil => exact False.elim hcap
    | cons ijp ijpRest =>
      obtain ⟨hhead, htail⟩ := hcap
      refine ⟨?_, ih htail (fun r hr => hpres r (by simp only [jpMapProtectedRegs, List.foldr_cons, List.mem_append]; exact Or.inr hr))⟩
      intro id r hlu
      obtain ⟨v, hv, hreg⟩ := hhead id r hlu
      have hrMem : r ∈ cjp.capturedMap.map Prod.snd :=
        List.mem_map.mpr ⟨(id, r), regMapLookup_mem hlu, rfl⟩
      have hrProt : r ∈ jpMapProtectedRegs (cjp :: jpRest) := by
        simp [jpMapProtectedRegs, hrMem]
      exact ⟨v, hv, (hpres r hrProt).trans hreg⟩

private theorem jpMapProtectedRegs_lt7 {prog : VerifiedProgram} {jpMap : JpMap}
    {impJps : ImpJpEnv} {jpSigs : List JpSig}
    (hrel : JpCompileRel prog jpMap impJps jpSigs) :
    ∀ r ∈ jpMapProtectedRegs jpMap, r.toNat < 7 := by
  induction hrel with
  | nil => intro _ h; cases h
  | @cons cjp _ _ _ _ _ _ _ _ _ _ _ hwf _ _ _ _ _ _ _ _ ih =>
    intro r hr
    simp only [jpMapProtectedRegs, List.foldr_cons, List.mem_append] at hr
    rcases hr with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
      exact hwf p hp
    · exact ih r h2

private theorem regsAgree_frame {impEnv : ImpEnv} {regMap : RegMap} {vm vm' : VmState}
    (hagree : RegsAgree impEnv regMap vm)
    (hpres : ∀ r ∈ regMap.map Prod.snd, vm'.getReg r = vm.getReg r) :
    RegsAgree impEnv regMap vm' := by
  intro id r hlu
  obtain ⟨v, hv, hreg⟩ := hagree id r hlu
  have hrMem : r ∈ regMap.map Prod.snd := List.mem_map.mpr ⟨(id, r), regMapLookup_mem hlu, rfl⟩
  exact ⟨v, hv, (hpres r hrMem).trans hreg⟩

private theorem regsAgree_filter_key {impEnv : ImpEnv} {regMap : RegMap} {vm : VmState}
    (pred : Nat → Bool) (hagree : RegsAgree impEnv regMap vm) :
    RegsAgree impEnv (regMap.filter fun p => pred p.1) vm := by
  intro id r hlu
  exact hagree id r (regMapLookup_filter_key regMap pred id r hlu).2

private theorem regMapWf_filter {regMap : RegMap} (hwf : RegMapWf regMap) (pred : Nat × Reg → Bool) :
    RegMapWf (regMap.filter pred) :=
  fun p hp => hwf p (List.mem_filter.mp hp).1

private theorem regMapWf_zip_append {ids : List Nat} {rs : List Reg} {cap : RegMap}
    (hrs : ∀ r ∈ rs, r.toNat < 7) (hcap : RegMapWf cap) :
    RegMapWf (ids.zip rs ++ cap) := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact hrs p.2 (List.of_mem_zip h1).2
  · exact hcap p h2

private theorem regMapLookup_append {m1 m2 : RegMap} {id : Nat} {r : Reg}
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
    {paramRegs : List Reg} {capMap : RegMap} {vm : VmState}
    (hnd : noDupNat (params.map (·.id)) = true)
    (hbind : bindImpJpParams curImp declImp params args = some env')
    (hlen : paramRegs.length = (manyParamIds params).length)
    (hcap : RegsAgree declImp capMap vm)
    (hcapDisj : ∀ p ∈ capMap, p.1 ∉ manyParamIds params)
    (hvals : ∀ d a, (d, a) ∈ paramRegs.zip (selectManyArgs params args) →
      ∀ v, evalImpArg curImp a = some v → vm.getReg d = v) :
    RegsAgree env' ((manyParamIds params).zip paramRegs ++ capMap) vm := by
  have hbind_spec :
      ∀ (ps : List LcnfParam) (as : List LcnfArg) (b e' : ImpEnv),
        noDupNat (ps.map (·.id)) = true →
        bindImpJpParams curImp b ps as = some e' →
        (∀ id, id ∉ manyParamIds ps → e' id = b id) ∧
        (∀ (rs : List Reg), rs.length = (manyParamIds ps).length →
          (∀ d a, (d, a) ∈ rs.zip (selectManyArgs ps as) →
            ∀ v, evalImpArg curImp a = some v → vm.getReg d = v) →
          ∀ id r, regMapLookup ((manyParamIds ps).zip rs) id = some r →
            ∃ v, e' id = some v ∧ vm.getReg r = v) := by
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

private theorem find_jpCompileRel {prog : VerifiedProgram}
    {jpMap : JpMap} {impJps : ImpJpEnv} {jpSigs : List JpSig}
    (hrel : JpCompileRel prog jpMap impJps jpSigs)
    {vm : VmState} (hcap : JpCapturedAgree jpMap impJps vm)
    {jpId : Nat} {cjp : CompiledJp}
    (hf : jpMap.find? (fun j => j.jpId == jpId) = some cjp) :
    ∃ ijp tailImp sig tailSig jpTail jpInsns,
      findImpJpWithTail jpId impJps = some (ijp, tailImp) ∧
      jpSigs.find? (fun s => s.jpId == jpId) = some sig ∧
      cjp.jpId = ijp.jpId ∧ sig.jpId = ijp.jpId ∧
      cjp.params = ijp.params ∧ sig.params = ijp.params ∧
      noDupNat (cjp.params.map (·.id)) = true ∧
      RegMapWf cjp.capturedMap ∧
      (∀ p ∈ cjp.capturedMap, p.1 ∉ manyParamIds cjp.params) ∧
      cjp.paramRegs.length = (manyParamIds cjp.params).length ∧
      noDupNat (cjp.paramRegs.map (·.toNat)) = true ∧
      (∀ r ∈ cjp.paramRegs, r.toNat < 7 ∧ r ∉ cjp.capturedMap.map Prod.snd ∧
        r ∉ jpMapProtectedRegs jpTail) ∧
      (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
        checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
          (if ijp.isLoop then sig :: tailSig else tailSig) ijp.jpBody = true) ∧
      (∃ fall, compileCode ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap)
        (if ijp.isLoop then cjp :: jpTail else jpTail) fall cjp.targetPc ijp.jpBody = .ok jpInsns ∧
        FallOk (if ijp.isLoop then cjp :: jpTail else jpTail) fall (cjp.targetPc + slotsLen jpInsns)) ∧
      CodeAt prog cjp.targetPc jpInsns ∧
      JpCompileRel prog (if ijp.isLoop then cjp :: jpTail else jpTail)
        (if ijp.isLoop then ijp :: tailImp else tailImp)
        (if ijp.isLoop then sig :: tailSig else tailSig) ∧
      RegsAgree ijp.declEnv cjp.capturedMap vm ∧
      JpCapturedAgree jpTail tailImp vm := by
  induction hrel with
  | nil => simp at hf
  | @cons cj ij sg jR iR sR jIns h1 h2 h3 h4 hnd hwf hdisj hlen hndR hrSpec hckBody hcomp hcode hrest ih =>
    simp only [List.find?] at hf
    obtain ⟨hcapHead, hcapTail⟩ := hcap
    cases hmatch : (cj.jpId == jpId) with
    | true =>
      simp only [hmatch, Option.some.injEq] at hf
      subst hf
      have hmIj : (ij.jpId == jpId) = true := by rw [← h1]; exact hmatch
      have hmSg : (sg.jpId == jpId) = true := by rw [h2]; exact hmIj
      refine ⟨ij, iR, sg, sR, jR, jIns, by simp [findImpJpWithTail, hmIj],
        by simp [List.find?, hmSg], h1, h2, h3, h4, hnd, hwf, hdisj, hlen, hndR, hrSpec,
        hckBody, hcomp, hcode, ?_, hcapHead, hcapTail⟩
      cases hlp : ij.isLoop with
      | false => simpa [hlp] using hrest
      | true =>
        simp only [hlp, ↓reduceIte]
        exact .cons h1 h2 h3 h4 hnd hwf hdisj hlen hndR hrSpec
          (by simpa [hlp] using hckBody) (by simpa [hlp] using hcomp) hcode hrest
    | false =>
      simp only [hmatch] at hf
      have hmIj : (ij.jpId == jpId) = false := by rw [← h1]; exact hmatch
      have hmSg : (sg.jpId == jpId) = false := by rw [h2]; exact hmIj
      obtain ⟨ij', ti, sg', ts, jt, ji, hfi, hfs, rest⟩ := ih hcapTail hf
      exact ⟨ij', ti, sg', ts, jt, ji, by simp [findImpJpWithTail, hmIj, hfi],
        by simp [List.find?, hmSg, hfs], rest⟩

private theorem alu64Imm_sound {op : LcnfPrimOp} {rv : UInt64} {aop : AluOp} {imm32 : Int32}
    (h : alu64Imm? op rv = some (aop, imm32)) (lv : UInt64) :
    evalAlu64 .v3 aop true lv (sext32To64 imm32) = evalPrimOp op lv rv ∧
    (evalPrimOp op lv rv).isSome = true := by
  unfold alu64Imm? at h
  dsimp only at h
  split at h
  · rename_i hsext
    have hsext' : sext32To64 (Int32.ofUInt32 rv.toUInt32) = rv := beq_iff_eq.mp hsext
    cases op <;> simp only [] at h <;> try cases h
    all_goals (try split at h <;> try cases h)
    all_goals simp [evalAlu64, evalPrimOp, hsext', Version.swapSubImm]
  · cases h

/-- A variable argument is read in its register: `argReg` returns no instruction for it, and the
    register holds its value. -/
private theorem argReg_val {scratch : Reg} {regMap : RegMap} {a : LcnfArg} {pre : List Insn}
    {r : Reg} {impEnv : ImpEnv} {st : VmState} {v : UInt64}
    (hemit : argReg scratch regMap a = .ok (pre, r)) (hne : r ≠ scratch)
    (hagree : RegsAgree impEnv regMap st) (heval : evalImpArg impEnv a = some v) :
    pre = [] ∧ st.getReg r = v := by
  cases a with
  | var id =>
    simp only [argReg] at hemit
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at hemit
    | some r' =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl⟩ := hemit
      obtain ⟨v', hv', hreg⟩ := hagree id r' hlu
      simp only [evalImpArg] at heval
      rw [hv', Option.some.injEq] at heval
      exact ⟨rfl, hreg.trans heval⟩
  | litU64 u =>
    simp only [argReg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
    exact absurd hemit.2.symm hne
  | erased => simp [argReg, throw, throwThe, MonadExceptOf.throw] at hemit

private theorem cmpImm?_val {a : LcnfArg} {i : Int32} {impEnv : ImpEnv} {v : UInt64}
    (h : cmpImm? a = some i) (hv : evalImpArg impEnv a = some v) : sext32To64 i = v := by
  cases a with
  | litU64 u =>
    simp only [cmpImm?] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq] at h
      subst h
      simp only [evalImpArg, Option.some.injEq] at hv
      subst hv
      exact beq_iff_eq.mp hs
    · cases h
  | var _ => simp [cmpImm?] at h
  | erased => simp [cmpImm?] at h

/-- Running the operand code of a compare leaves the left operand in `rL`, makes the right
    operand read as `rv`, and changes no register of `r0..r6`. -/
private theorem exec_emitCmpOperands {prog : VerifiedProgram} {impEnv : ImpEnv}
    {regMap : RegMap} {lhs rhs : LcnfArg} {pre : List Insn} {rL : Reg} {src : CmpSrc}
    {lv rv : UInt64}
    (hwf : RegMapWf regMap) (hemit : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src))
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhs = some rv) :
    ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc pre →
      ExecSteps prog pre.length st (fun st' =>
        st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧
        st'.getReg rL = lv ∧ src.val st' = rv ∧
        ∀ r, r.toNat < 7 → st'.getReg r = st.getReg r) := by
  intro st hsz hagree hcode
  simp only [emitCmpOperands, bind, Except.bind] at hemit
  cases hL : argReg 8 regMap lhs with
  | error _ => simp [hL] at hemit
  | ok p =>
    obtain ⟨lPre, rL'⟩ := p
    simp only [hL] at hemit
    cases hI : cmpImm? rhs with
    | some i =>
      simp only [hI, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl, rfl⟩ := hemit
      refine ExecSteps.weaken (exec_argReg hagree hlv hL hcode (by simp; omega)) fun st1 hP1 => ?_
      exact ⟨hP1.1, hP1.2.1, hP1.2.2.1, cmpImm?_val hI hrv,
        fun r hr7 => hP1.2.2.2 r (fun h => by subst h; simp at hr7)⟩
    | none =>
      simp only [hI] at hemit
      cases hR : argReg 9 regMap rhs with
      | error _ => simp [hR] at hemit
      | ok q =>
        obtain ⟨rPre, rR⟩ := q
        simp only [hR, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
        obtain ⟨rfl, rfl, rfl⟩ := hemit
        obtain ⟨hcL, hcR⟩ := CodeAt.split_append hcode
        rw [List.length_append]
        refine ExecSteps.trans (exec_argReg hagree hlv hL hcL (by simp; omega))
          fun st1 hP1 hsz1 _ => ?_
        obtain ⟨hpc1, hmem1, hrL1, hoth1⟩ := hP1
        have hagree1 : RegsAgree impEnv regMap st1 := regsAgree_frame hagree fun r hr => by
          rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
          have := hwf p hp
          exact hoth1 p.2 (fun h => by rw [h] at this; simp at this)
        refine ExecSteps.weaken (exec_argReg hagree1 hrv hR (by rw [hpc1]; exact hcR)
          (by simp; omega)) fun st2 hP2 => ?_
        obtain ⟨hpc2, hmem2, hrR2, hoth2⟩ := hP2
        have hrL9 : rL' ≠ 9 := by
          rcases argReg_reg hwf hL with h | ⟨h, _⟩
          · subst h; decide
          · intro h9; subst h9; simp at h
        refine ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc], hmem2.trans hmem1,
          (hoth2 rL' hrL9).trans hrL1, hrR2, fun r hr7 => ?_⟩
        rw [hoth2 r (fun h => by subst h; simp at hr7), hoth1 r (fun h => by subst h; simp at hr7)]

/-- The operand code of a compare followed by its conditional jump (`off` the checked encoding
    of `skip`) goes `skip` slots past the jump when `lv cond rv` holds and to the slot after
    the jump otherwise, changing no register of `r0..r6`. -/
private theorem exec_cmpJcc {prog : VerifiedProgram} {impEnv : ImpEnv}
    {regMap : RegMap} {cond : JmpCond} {lhs rhs : LcnfArg} {pre : List Insn} {rL : Reg}
    {src : CmpSrc} {lv rv : UInt64} {off : Int16} {skip : Nat}
    (hwf : RegMapWf regMap) (hemit : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src))
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhs = some rv)
    (hoff : checkedInt16Off (skip : Int) = .ok off) :
    ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st →
      CodeAt prog st.pc (pre ++ [jccInsn cond rL off src]) →
      ExecSteps prog (pre.length + 1) st (fun st' =>
        st'.pc = (if evalJcc64 cond lv rv then st.pc + slotsLen pre + 1 + skip
                  else st.pc + slotsLen pre + 1) ∧
        st'.mem = st.mem ∧ ∀ r, r.toNat < 7 → st'.getReg r = st.getReg r) := by
  intro st hsz hagree hcode
  obtain ⟨hcP, hcJ⟩ := CodeAt.split_append hcode
  refine ExecSteps.trans (exec_emitCmpOperands hwf hemit hlv hrv st hsz hagree hcP)
    fun st1 hP1 _ _ => ?_
  obtain ⟨hpc1, hmem1, hrL1, hsrc1, hoth1⟩ := hP1
  refine ExecSteps.weaken (exec_jccInsn (by rw [hpc1]; exact hcJ) hoff) fun st2 hP2 => ?_
  obtain ⟨hpc2, hmem2, hoth2⟩ := hP2
  refine ⟨?_, hmem2.trans hmem1, fun r hr7 => (hoth2 r).trans (hoth1 r hr7)⟩
  rw [hpc2, hrL1, hsrc1, hpc1]

/-- The code of `emitAluOp` is a prefix that puts operands with the result `lv op rv` in two
    registers `d` and `s`, the instruction `d := d op s`, and either nothing (`d = dst`) or
    `mov dst, r8` (`d = r8`). The prefix changes no register of `r0..r6` but `dst`. -/
private theorem emitAluOp_shape {prog : VerifiedProgram}
    {impEnv : ImpEnv} {regMap : RegMap} {dst : Reg} {w : AluWidth} {aop : AluOp}
    {lhs rhsArg : LcnfArg} {insns : List Insn} {lv rv : UInt64}
    (hwf : RegMapWf regMap) (hdst : dst.toNat < 7)
    (hemit : emitAluOp regMap dst w aop lhs rhsArg = .ok insns)
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhsArg = some rv) :
    ∃ (pre : List Insn) (d s : Reg) (post : List Insn),
      insns = pre ++ [w.insn aop d s] ++ post ∧ d.toNat < 9 ∧
      ((post = [] ∧ d = dst) ∨ (post = [.alu64Reg .mov dst 8] ∧ d = 8)) ∧
      ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc pre →
        ExecSteps prog pre.length st (fun st' =>
          st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧
          w.eval aop (st'.getReg d) (st'.getReg s) = w.eval aop lv rv ∧
          ∀ r, r.toNat < 7 → r ≠ dst → st'.getReg r = st.getReg r) := by
  have hregs : ∀ (st st' : VmState) (x : Reg), x.toNat ≥ 7 →
      (∀ r, r ≠ x → st'.getReg r = st.getReg r) → RegsAgree impEnv regMap st →
      RegsAgree impEnv regMap st' := fun st st' x hx hoth hagree =>
    regsAgree_frame hagree fun r hr => by
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      have := hwf p hp
      exact hoth p.2 (fun h => by rw [h] at this; omega)
  simp only [emitAluOp, bind, Except.bind] at hemit
  cases hR : argReg 9 regMap rhsArg with
  | error _ => simp [hR] at hemit
  | ok p =>
    obtain ⟨rPre, rS⟩ := p
    simp only [hR] at hemit
    by_cases hne : (rS != dst) = true
    · simp only [hne, ↓reduceIte] at hemit
      have hne' : rS ≠ dst := by simpa using hne
      cases hL : emitLoadArg dst regMap lhs with
      | error _ => simp [hL] at hemit
      | ok lInsns =>
        simp only [hL, pure, Except.pure, Except.ok.injEq] at hemit
        subst hemit
        refine ⟨rPre ++ lInsns, dst, rS, [], by simp, by omega, Or.inl ⟨rfl, rfl⟩,
          fun st hsz hagree hcode => ?_⟩
        obtain ⟨hcR, hcL⟩ := CodeAt.split_append hcode
        rw [List.length_append]
        refine ExecSteps.trans (exec_argReg hagree hrv hR hcR (by simp; omega))
          fun st1 hP1 hsz1 _ => ?_
        obtain ⟨hpc1, hmem1, hrS1, hoth1⟩ := hP1
        have hagree1 := hregs st st1 9 (by simp) hoth1 hagree
        refine ExecSteps.weaken (exec_emitLoadArg hagree1 hlv hL (by rw [hpc1]; exact hcL)
          (by omega)) fun st2 hP2 => ?_
        obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
        refine ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc], hmem2.trans hmem1, ?_,
          fun r hr7 hrd => (hoth2 r hrd).trans (hoth1 r (fun h => by subst h; simp at hr7))⟩
        rw [hdst2, hoth2 rS hne', hrS1]
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hemit
      have hSd : rS = dst := by simpa using hne
      subst hSd
      have hS9 : rS ≠ 9 := fun h => by subst h; simp at hdst
      by_cases hc : aluCommutes aop = true
      · simp only [hc, ↓reduceIte] at hemit
        cases hL : argReg 8 regMap lhs with
        | error _ => simp [hL] at hemit
        | ok q =>
          obtain ⟨lPre, rL⟩ := q
          simp only [hL, pure, Except.pure, Except.ok.injEq] at hemit
          subst hemit
          refine ⟨lPre, rS, rL, [], by simp, by omega, Or.inl ⟨rfl, rfl⟩,
            fun st hsz hagree hcode => ?_⟩
          refine ExecSteps.weaken (exec_argReg hagree hlv hL hcode (by simp; omega)) fun st1 hP1 => ?_
          obtain ⟨hpc1, hmem1, hrL1, hoth1⟩ := hP1
          refine ⟨hpc1, hmem1, ?_,
            fun r hr7 _ => hoth1 r (fun h => by subst h; simp at hr7)⟩
          rw [hoth1 rS (fun h => by subst h; simp at hdst), (argReg_val hR hS9 hagree hrv).2, hrL1,
            AluWidth.eval_comm hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hemit
        cases hL : emitLoadArg 8 regMap lhs with
        | error _ => simp [hL] at hemit
        | ok lInsns =>
          simp only [hL, pure, Except.pure, Except.ok.injEq] at hemit
          subst hemit
          refine ⟨lInsns, 8, rS, [.alu64Reg .mov rS 8], by simp, by decide, Or.inr ⟨rfl, rfl⟩,
            fun st hsz hagree hcode => ?_⟩
          refine ExecSteps.weaken (exec_emitLoadArg hagree hlv hL hcode (by simp; omega))
            fun st1 hP1 => ?_
          obtain ⟨hpc1, hmem1, h81, hoth1⟩ := hP1
          refine ⟨hpc1, hmem1, ?_, fun r hr7 _ => hoth1 r (fun h => by subst h; simp at hr7)⟩
          rw [h81, hoth1 rS (fun h => by subst h; simp at hdst), (argReg_val hR hS9 hagree hrv).2]

/-- Soundness of `emitAluOp`: the code computes `lv op rv` into `dst` or faults where the
    instruction faults, and changes no other register of `r0..r6`. -/
private theorem exec_emitAluOp {prog : VerifiedProgram}
    {impEnv : ImpEnv} {regMap : RegMap} {dst : Reg} {w : AluWidth} {aop : AluOp}
    {lhs rhsArg : LcnfArg} {insns : List Insn}
    (hwf : RegMapWf regMap) (hdst : dst.toNat < 7)
    (hemit : emitAluOp regMap dst w aop lhs rhsArg = .ok insns) :
    ∀ lv rv, evalImpArg impEnv lhs = some lv → evalImpArg impEnv rhsArg = some rv →
      match w.eval aop lv rv with
      | none =>
        ∃ k, k ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
          ReachesHalt prog k st .divByZeroOrOverflow (fun _ => True)
      | some res =>
        ∃ k, k ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
          ExecSteps prog k st (fun st' =>
            st'.pc = st.pc + slotsLen insns ∧ st'.mem = st.mem ∧
            st'.getReg dst = res ∧ ∀ r, r.toNat < 7 → r ≠ dst → st'.getReg r = st.getReg r) := by
  intro lv rv hlv hrv
  obtain ⟨pre, d, s, post, rfl, hd9, hpost, hpre⟩ :=
    emitAluOp_shape (prog := prog) hwf hdst hemit hlv hrv
  cases hev : w.eval aop lv rv with
  | none =>
    refine ⟨pre.length + 1, by simp, fun st hsz hagree hcode => ?_⟩
    obtain ⟨hcPA, _⟩ := CodeAt.split_append hcode
    obtain ⟨hcP, hcA⟩ := CodeAt.split_append hcPA
    refine ExecSteps.then_halt (hpre st hsz hagree hcP) fun st1 hP1 _ _ => ?_
    obtain ⟨hpc1, _, hev1, _⟩ := hP1
    exact exec_aluInsn_none (by rw [hpc1]; exact hcA) (hev1.trans hev)
  | some res =>
    rcases hpost with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨pre.length + 1, by simp, fun st hsz hagree hcode => ?_⟩
      obtain ⟨hcPA, _⟩ := CodeAt.split_append hcode
      obtain ⟨hcP, hcA⟩ := CodeAt.split_append hcPA
      refine ExecSteps.trans (hpre st hsz hagree hcP) fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hev1, hoth1⟩ := hP1
      refine ExecSteps.weaken (exec_aluInsn_some (by rw [hpc1]; exact hcA) (by omega)
        (hev1.trans hev)) fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hd2, hoth2⟩ := hP2
      exact ⟨by rw [hpc2, hpc1]; simp [slotsLen_append, Insn.slots, AluWidth.insn]
                  <;> cases w <;> simp [AluWidth.insn, Insn.slots] <;> omega,
        hmem2.trans hmem1, hd2, fun r hr7 hrd => (hoth2 r hrd).trans (hoth1 r hr7 hrd)⟩
    · refine ⟨pre.length + 1 + 1, by simp, fun st hsz hagree hcode => ?_⟩
      obtain ⟨hcPA, hcM⟩ := CodeAt.split_append hcode
      obtain ⟨hcP, hcA⟩ := CodeAt.split_append hcPA
      have hslA : slotsLen [w.insn aop 8 s] = 1 := by cases w <;> rfl
      have h2 : ExecSteps prog (pre.length + 1) st (fun st2 =>
          st2.pc = st.pc + slotsLen pre + 1 ∧ st2.mem = st.mem ∧ st2.getReg 8 = res ∧
          ∀ r, r.toNat < 7 → r ≠ dst → st2.getReg r = st.getReg r) := by
        refine ExecSteps.trans (hpre st hsz hagree hcP) fun st1 hP1 hsz1 _ => ?_
        obtain ⟨hpc1, hmem1, hev1, hoth1⟩ := hP1
        refine ExecSteps.weaken (exec_aluInsn_some (by rw [hpc1]; exact hcA) (by simp; omega)
          (hev1.trans hev)) fun st2 hP2 => ?_
        obtain ⟨hpc2, hmem2, h82, hoth2⟩ := hP2
        exact ⟨by rw [hpc2, hpc1], hmem2.trans hmem1, h82,
          fun r hr7 hrd => (hoth2 r (fun h => by subst h; simp at hr7)).trans (hoth1 r hr7 hrd)⟩
      refine ExecSteps.trans h2 fun st2 hP2 hsz2 _ => ?_
      obtain ⟨hpc2, hmem2, h82, hoth2⟩ := hP2
      refine ExecSteps.weaken (exec_mov (by rw [hpc2, ← hslA, Nat.add_assoc, ← slotsLen_append]; exact hcM)
        (by omega)) fun st3 hP3 => ?_
      obtain ⟨hpc3, hmem3, hdst3, hoth3⟩ := hP3
      refine ⟨by rw [hpc3, hpc2, slotsLen_append, slotsLen_append, hslA]; simp [slotsLen, Insn.slots]; omega,
        hmem3.trans hmem2, hdst3.trans h82, fun r hr7 hrd => ?_⟩
      rw [hoth3 r hrd, hoth2 r hr7 hrd]

/-- Soundness of the register-operand `emitPrimOpReg` fallback path. -/
private theorem exec_emitPrimOpReg {prog : VerifiedProgram}
    {impEnv : ImpEnv} {regMap : RegMap} {dst : Reg} {op : LcnfPrimOp} {lhs rhsArg : LcnfArg}
    {insns : List Insn}
    (hwf : RegMapWf regMap)
    (hdst : dst.toNat < 7)
    (hemit : emitPrimOpReg regMap dst op lhs rhsArg = .ok insns) :
    ∀ lv rv, evalImpArg impEnv lhs = some lv → evalImpArg impEnv rhsArg = some rv →
      match evalPrimOp op lv rv with
      | none =>
        ∃ k, k ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
          ReachesHalt prog k st .divByZeroOrOverflow (fun _ => True)
      | some res =>
        ∃ k, k ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
          ExecSteps prog k st (fun st' =>
            st'.pc = st.pc + slotsLen insns ∧ st'.mem = st.mem ∧
            st'.getReg dst = res ∧ ∀ r, r.toNat < 7 → r ≠ dst → st'.getReg r = st.getReg r) := by
  intro lv rv hlv hrv
  simp only [emitPrimOpReg] at hemit
  cases halu : primOpAlu? op with
  | some p =>
    obtain ⟨w, aop⟩ := p
    simp only [halu] at hemit
    rw [evalPrimOp_eq_aluWidth halu]
    exact exec_emitAluOp hwf hdst hemit lv rv hlv hrv
  | none =>
    simp only [halu] at hemit
    cases hcmp : primOpToCmp? op with
    | none => simp [hcmp, throw, throwThe, MonadExceptOf.throw] at hemit
    | some cond =>
      simp only [hcmp, bind, Except.bind] at hemit
      cases hc : emitCmpOperands regMap lhs rhsArg with
      | error _ => simp [hc] at hemit
      | ok t =>
        obtain ⟨pre, rL, src⟩ := t
        simp only [hc, pure, Except.pure, Except.ok.injEq] at hemit
        subst hemit
        rw [evalPrimOp_eq_cmp hcmp lv rv]
        have hjcc := exec_cmpJcc (prog := prog) (cond := cond) hwf hc hlv hrv
          (off := 2) (skip := 2) rfl
        have hsplit : pre ++ [jccInsn cond rL 2 src, .alu64Imm .mov dst 0, .ja 1,
            .alu64Imm .mov dst 1] = pre ++ [jccInsn cond rL 2 src] ++ [.alu64Imm .mov dst 0] ++
            [.ja 1] ++ [.alu64Imm .mov dst 1] := by simp
        have hsl1 : ∀ (d : Reg) (i : Int32), slotsLen [.alu64Imm .mov d i] = 1 := fun _ _ => rfl
        have hslJa : slotsLen [.ja 1] = 1 := rfl
        cases hcond : evalJcc64 cond lv rv with
        | true =>
          refine ⟨pre.length + 1 + 1, by simp, fun st hsz hagree hcode => ?_⟩
          rw [hsplit] at hcode
          obtain ⟨hc123, hc4⟩ := CodeAt.split_append hcode
          obtain ⟨hc12, _⟩ := CodeAt.split_append hc123
          obtain ⟨hc1, _⟩ := CodeAt.split_append hc12
          refine ExecSteps.trans (hjcc st hsz hagree hc1) fun st1 hP1 hsz1 _ => ?_
          obtain ⟨hpc1, hmem1, hoth1⟩ := hP1
          simp only [hcond, ↓reduceIte] at hpc1
          have hp4 : st1.pc = st.pc + slotsLen (pre ++ [jccInsn cond rL 2 src] ++
              [.alu64Imm .mov dst 0] ++ [.ja 1]) := by
            rw [hpc1]; simp only [slotsLen_append, slotsLen_jccInsn, hsl1, hslJa]; omega
          refine ExecSteps.weaken (exec_movImm (by rw [hp4]; exact hc4) (by omega))
            fun st2 hP2 => ?_
          obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
          refine ⟨by rw [hpc2, hp4, hsplit]; simp only [slotsLen_append, hsl1]; omega,
            hmem2.trans hmem1, by rw [hdst2]; rfl,
            fun r hr7 hrd => (hoth2 r hrd).trans (hoth1 r hr7)⟩
        | false =>
          refine ⟨pre.length + 1 + 1 + 1, by simp, fun st hsz hagree hcode => ?_⟩
          rw [hsplit] at hcode
          obtain ⟨hc123, _⟩ := CodeAt.split_append hcode
          obtain ⟨hc12, hc3⟩ := CodeAt.split_append hc123
          obtain ⟨hc1, hc2⟩ := CodeAt.split_append hc12
          have hj : ExecSteps prog (pre.length + 1 + 1) st (fun st2 =>
              st2.pc = st.pc + slotsLen (pre ++ [jccInsn cond rL 2 src] ++
                [.alu64Imm .mov dst 0]) ∧ st2.mem = st.mem ∧ st2.getReg dst = 0 ∧
              ∀ r, r.toNat < 7 → r ≠ dst → st2.getReg r = st.getReg r) := by
            refine ExecSteps.trans (hjcc st hsz hagree hc1) fun st1 hP1 hsz1 _ => ?_
            obtain ⟨hpc1, hmem1, hoth1⟩ := hP1
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hpc1
            have hp2 : st1.pc = st.pc + slotsLen (pre ++ [jccInsn cond rL 2 src]) := by
              rw [hpc1, slotsLen_append, slotsLen_jccInsn]; omega
            refine ExecSteps.weaken (exec_movImm (by rw [hp2]; exact hc2) (by omega))
              fun st2 hP2 => ?_
            obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
            exact ⟨by rw [hpc2, hp2, slotsLen_append (pre ++ _), hsl1]; omega, hmem2.trans hmem1,
              by rw [hdst2]; rfl, fun r hr7 hrd => (hoth2 r hrd).trans (hoth1 r hr7)⟩
          refine ExecSteps.trans hj fun st2 hP2 hsz2 _ => ?_
          obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
          refine ExecSteps.weaken (exec_ja (skip := 1) (by rw [hpc2]; exact hc3) rfl)
            fun st3 hP3 => ?_
          obtain ⟨hpc3, hmem3, hoth3⟩ := hP3
          refine ⟨by rw [hpc3, hpc2, hsplit]; simp only [slotsLen_append, hsl1, hslJa]; omega,
            hmem3.trans hmem2, (hoth3 dst).trans hdst2,
            fun r hr7 hrd => (hoth3 r).trans (hoth2 r hr7 hrd)⟩

/-- Soundness of `emitManyRhs` for both normal values (including direct `alu64Imm` and
    direct-`dst` `.endian`) and `.divByZeroOrOverflow` traps! -/
private theorem exec_emitManyRhs {prog : VerifiedProgram}
    {impEnv : ImpEnv} {regMap : RegMap} {dst : Reg} {rhs : LcnfLetRhs} {insns : List Insn}
    (hwf : RegMapWf regMap)
    (hdst : dst.toNat < 7)
    (hemit : emitManyRhs regMap dst rhs = .ok insns) :
    match rhs with
    | .arg a =>
      ∀ v, evalImpArg impEnv a = some v →
        ∃ k, k ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
          ExecSteps prog k st (fun st' =>
            st'.pc = st.pc + slotsLen insns ∧ st'.mem = st.mem ∧
            st'.getReg dst = v ∧ ∀ r, r.toNat < 7 → r ≠ dst → st'.getReg r = st.getReg r)
    | .primOp op lhs rhsArg =>
      ∀ lv rv, evalImpArg impEnv lhs = some lv → evalImpArg impEnv rhsArg = some rv →
        match evalPrimOp op lv rv with
        | none =>
          ∃ k, k ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
            ReachesHalt prog k st .divByZeroOrOverflow (fun _ => True)
        | some res =>
          ∃ k, k ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
            ExecSteps prog k st (fun st' =>
              st'.pc = st.pc + slotsLen insns ∧ st'.mem = st.mem ∧
              st'.getReg dst = res ∧ ∀ r, r.toNat < 7 → r ≠ dst → st'.getReg r = st.getReg r)
    | .endian k a =>
      ∀ v, evalImpArg impEnv a = some v →
        ∃ steps, steps ≤ insns.length ∧ ∀ st, 11 ≤ st.regs.size → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
          ExecSteps prog steps st (fun st' =>
            st'.pc = st.pc + slotsLen insns ∧ st'.mem = st.mem ∧
            st'.getReg dst = evalEndian k v ∧ ∀ r, r.toNat < 7 → r ≠ dst → st'.getReg r = st.getReg r)
    | .erasedProof => False := by
  cases rhs with
  | erasedProof => simp [emitManyRhs] at hemit
  | arg a =>
    intro v hv
    refine ⟨insns.length, by simp, fun st hsz hagree hcode => ?_⟩
    exact ExecSteps.weaken (exec_emitLoadArg hagree hv hemit hcode (by omega)) fun st' hP =>
      ⟨hP.1, hP.2.1, hP.2.2.1, fun r _ hr => hP.2.2.2 r hr⟩
  | endian k a =>
    intro v hv
    simp only [emitManyRhs, bind, Except.bind] at hemit
    cases ha : emitLoadArg dst regMap a with
    | error _ => simp [ha] at hemit
    | ok aInsns =>
      simp only [ha, pure, Except.pure, Except.ok.injEq] at hemit
      subst hemit
      refine ⟨aInsns.length + 1, by simp, fun st hsz hagree hcode => ?_⟩
      obtain ⟨hca, hctail⟩ := CodeAt.split_append hcode
      have h1 := exec_emitLoadArg hagree hv ha hca (by omega)
      refine ExecSteps.trans h1 fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
      have hct1 : CodeAt prog st1.pc [.endian k dst] := by
        rw [hpc1]; exact hctail
      obtain ⟨_, hpcE, hinsnE⟩ := CodeAt.singleton hct1
      refine ExecSteps.step1 hpcE hinsnE
        (st' := { (({ st1 with cu := st1.cu - 1 } : VmState).setReg dst (evalEndian k v)) with pc := st1.pc + 1 }) ?_
      intro hcu
      have hs := stepInsn_at hcu hpcE hinsnE
      change stepInsn prog defaultSyscallHandler st1 =
        .cont { (({ st1 with cu := st1.cu - 1 } : VmState).setReg dst (evalEndian k (st1.getReg dst))) with pc := st1.pc + 1 } at hs
      rw [hdst1] at hs
      refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, ?_⟩
      refine ⟨by simp [slotsLen_append, Insn.slots]; omega, hmem1,
        vmState_getReg_setReg_self _ dst _ (by simp; omega), fun r _ hrNe => ?_⟩
      exact (vmState_getReg_setReg_ne _ dst r _ hrNe).trans (hoth1 r hrNe)
  | primOp op lhs rhsArg =>
    intro lv rv hlv hrv
    cases rhsArg with
    | var rid =>
      exact exec_emitPrimOpReg hwf hdst hemit lv rv hlv hrv
    | erased =>
      exact exec_emitPrimOpReg hwf hdst hemit lv rv hlv hrv
    | litU64 litRv =>
      have hrvEq : litRv = rv := by
        simp [evalImpArg] at hrv; exact hrv
      subst hrvEq
      simp only [emitManyRhs] at hemit
      cases himm : alu64Imm? op litRv with
      | none =>
        simp only [himm] at hemit
        exact exec_emitPrimOpReg hwf hdst hemit lv litRv hlv hrv
      | some pair =>
        rcases pair with ⟨aop, imm32⟩
        simp only [himm, bind, Except.bind] at hemit
        cases hl : emitLoadArg dst regMap lhs with
        | error _ => simp [hl] at hemit
        | ok lInsns =>
          simp only [hl, pure, Except.pure, Except.ok.injEq] at hemit
          subst hemit
          obtain ⟨hAluEq, hIsSome⟩ := alu64Imm_sound himm lv
          cases hev : evalPrimOp op lv litRv with
          | none => simp [hev] at hIsSome
          | some res =>
            refine ⟨lInsns.length + 1, by simp, fun st hsz hagree hcode => ?_⟩
            obtain ⟨hcl, hctail⟩ := CodeAt.split_append hcode
            have h1 := exec_emitLoadArg hagree hlv hl hcl (by omega)
            refine ExecSteps.trans h1 fun st1 hP1 hsz1 _ => ?_
            obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
            have hct1 : CodeAt prog st1.pc [.alu64Imm aop dst imm32] := by
              rw [hpc1]; exact hctail
            obtain ⟨hver, hpcA, hinsnA⟩ := CodeAt.singleton hct1
            refine ExecSteps.step1 hpcA hinsnA
              (st' := { (({ st1 with cu := st1.cu - 1 } : VmState).setReg dst res) with pc := st1.pc + 1 }) ?_
            intro hcu
            have hs := stepInsn_at hcu hpcA hinsnA
            change stepInsn prog defaultSyscallHandler st1 =
              match evalAlu64 prog.version aop true (st1.getReg dst) (sext32To64 imm32) with
              | none => .halt .divByZeroOrOverflow { st1 with cu := st1.cu - 1, faultKind := divFaultKind64 aop (st1.getReg dst) (sext32To64 imm32) }
              | some v => .cont { ({ st1 with cu := st1.cu - 1 }).setReg dst v with pc := st1.pc + 1 } at hs
            rw [hver, hdst1, hAluEq, hev] at hs; dsimp only at hs
            refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, ?_⟩
            refine ⟨by simp [slotsLen_append, Insn.slots]; omega, hmem1,
              vmState_getReg_setReg_self _ dst _ (by simp; omega), fun r _ hrNe => ?_⟩
            exact (vmState_getReg_setReg_ne _ dst r _ hrNe).trans (hoth1 r hrNe)

/-- Soundness of `emitCasesArmBranch` for both 1-slot `jcc64Imm` (`Int32`-fitting tags)
    and 3-slot `lddw r9, tag; jcc64Reg` (64-bit tags). -/
private theorem exec_emitCasesArmBranch {prog : VerifiedProgram}
    {pcA skip : Nat} {armTag tagVal : UInt64} {off : Int16}
    (hoff : checkedInt16Off (skip : Int) = .ok off)
    (hcode : CodeAt prog pcA (emitCasesArmBranch armTag off)) :
    ∃ k : Nat, k ≤ casesArmHeaderSlots armTag ∧ ∀ st1,
      st1.pc = pcA → 11 ≤ st1.regs.size → st1.getReg 8 = tagVal →
      ExecSteps prog k st1 (fun st3 =>
        st3.pc = (if tagVal == armTag then pcA + casesArmHeaderSlots armTag + skip
                  else pcA + casesArmHeaderSlots armTag) ∧
        st3.mem = st1.mem ∧
        st3.getReg 8 = tagVal ∧
        ∀ r, r.toNat < 7 → st3.getReg r = st1.getReg r) := by
  unfold emitCasesArmBranch at hcode
  unfold casesArmHeaderSlots
  let imm32 := Int32.ofUInt32 armTag.toUInt32
  by_cases hfit : (sext32To64 imm32 == armTag) = true
  · have hsext : sext32To64 imm32 = armTag := beq_iff_eq.mp hfit
    simp only [imm32, hfit, ↓reduceIte] at hcode ⊢
    refine ⟨1, by simp, fun st1 hpc1 hsz1 hr8 => ?_⟩
    obtain ⟨_, hpcJ, hinsnJ⟩ := CodeAt.singleton (hpc1 ▸ hcode)
    have hTarget :
        (if evalJcc64 .eq (st1.getReg 8) (sext32To64 imm32) then jumpTargetPc st1.pc off else st1.pc + 1) =
        (if tagVal == armTag then pcA + 1 + skip else pcA + 1) := by
      rw [hr8, hsext, jumpTargetPc_fwd_of_checked hoff, hpc1]
      simp [evalJcc64]
    refine ExecSteps.step1 hpcJ hinsnJ
      (st' := { st1 with cu := st1.cu - 1, pc := if tagVal == armTag then pcA + 1 + skip else pcA + 1 }) ?_
    intro hcu
    have hs := stepInsn_at hcu hpcJ hinsnJ
    change stepInsn prog defaultSyscallHandler st1 =
      .cont { st1 with
        cu := st1.cu - 1,
        pc := if evalJcc64 .eq (st1.getReg 8) (sext32To64 imm32) then jumpTargetPc st1.pc off else st1.pc + 1 } at hs
    rw [hTarget] at hs
    exact ⟨hs, rfl, rfl, rfl, rfl, rfl, hr8, fun _ _ => rfl⟩
  · have hfitF : (sext32To64 imm32 == armTag) = false := Bool.eq_false_iff.mpr hfit
    simp only [imm32, hfitF, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    refine ⟨1 + 1, by simp, fun st1 hpc1 hsz1 hr8 => ?_⟩
    obtain ⟨_, hpcL, hinsnL, htail⟩ := CodeAt.head (hpc1 ▸ hcode)
    have hstep1 : ExecSteps prog 1 st1 (fun st2 =>
        st2.pc = pcA + 2 ∧ st2.mem = st1.mem ∧ st2.getReg 9 = armTag ∧
        st2.getReg 8 = tagVal ∧ ∀ r, r.toNat < 7 → st2.getReg r = st1.getReg r) := by
      refine ExecSteps.step1 hpcL hinsnL
        (st' := { (({ st1 with cu := st1.cu - 1 } : VmState).setReg 9 armTag) with pc := st1.pc + 2 }) ?_
      intro hcu
      have hs := stepInsn_at hcu hpcL hinsnL
      refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, by dsimp only; omega, rfl,
        vmState_getReg_setReg_self _ 9 _ (by simp; omega),
        (vmState_getReg_setReg_ne _ 9 8 _ (by decide)).trans hr8,
        fun r hr7 => vmState_getReg_setReg_ne _ 9 r _ (fun h => by subst h; simp at hr7)⟩
    refine ExecSteps.trans hstep1 fun st2 hP2 hsz2 _ => ?_
    obtain ⟨hpc2, hmem2, hr9, hr8_2, hoth2⟩ := hP2
    have hcj2 : CodeAt prog st2.pc [.jcc64Reg .eq 8 9 off] := by
      simpa [hpc2, hpc1, Insn.slots] using htail
    obtain ⟨_, hpcJ, hinsnJ⟩ := CodeAt.singleton hcj2
    have hTarget :
        (if evalJcc64 .eq (st2.getReg 8) (st2.getReg 9) then jumpTargetPc st2.pc off else st2.pc + 1) =
        (if tagVal == armTag then pcA + 3 + skip else pcA + 3) := by
      rw [hr8_2, hr9, jumpTargetPc_fwd_of_checked hoff, hpc2]
      simp only [evalJcc64]
      by_cases hcmp : (tagVal == armTag) = true
      · simp only [hcmp, ↓reduceIte]
      · simp only [hcmp, ↓reduceIte]
    refine ExecSteps.step1 hpcJ hinsnJ
      (st' := { st2 with cu := st2.cu - 1, pc := if tagVal == armTag then pcA + 3 + skip else pcA + 3 }) ?_
    intro hcu
    have hs := stepInsn_at hcu hpcJ hinsnJ
    change stepInsn prog defaultSyscallHandler st2 =
      .cont { st2 with
        cu := st2.cu - 1,
        pc := if evalJcc64 .eq (st2.getReg 8) (st2.getReg 9) then jumpTargetPc st2.pc off else st2.pc + 1 } at hs
    rw [hTarget] at hs
    exact ⟨hs, rfl, rfl, rfl, rfl, hmem2, hr8_2, hoth2⟩

/-- Helper executing `emitLoadU64 0 code ++ [.exit]` to `.halt .ok` with `r0 = code`. -/
private theorem exec_abortSeq {prog : VerifiedProgram} {errCode : UInt64} {mem : GuestMem} {pc : Nat}
    (hcode : CodeAt prog pc (emitLoadU64 0 errCode ++ [.exit])) :
    ∀ st, st.pc = pc → st.frames = #[] → 11 ≤ st.regs.size → st.mem = mem →
      ReachesHalt prog (1 + 1) st .ok (fun st' => st'.getReg 0 = errCode ∧ st'.mem = mem) := by
  intro st hpc hfr hsz hmem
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
  exact ⟨{ st1 with cu := st1.cu - 1 }, hs, hr0_1, hmem1.trans hmem⟩

/-- The arm headers of a compiled `casesTag` occupy `casesHeaderSlots` of its slots. -/
private theorem casesHeaderSlots_le_compileCasesArms {regMap : RegMap} {jpMap : JpMap}
    {defInsns : List Insn} :
    ∀ (as : List (UInt64 × LcnfCode)) (pc : Nat) (aInsns : List Insn),
      compileCasesArms regMap jpMap pc defInsns as = .ok aInsns →
      casesHeaderSlots as ≤ slotsLen aInsns
  | [], _, _, _ => by simp [casesHeaderSlots]
  | (tagVal, armCode) :: rest, pc, aInsns, h => by
    simp only [compileCasesArms, bind, Except.bind] at h
    cases hr : compileCasesArms regMap jpMap (pc + casesArmHeaderSlots tagVal) defInsns rest with
    | error _ => simp [hr] at h
    | ok restInsns =>
      simp only [hr] at h
      cases ho : checkedInt16Off (slotsLen restInsns : Int) with
      | error _ => simp [ho] at h
      | ok off =>
        simp only [ho] at h
        cases ha : compileCode regMap jpMap none (pc + casesArmHeaderSlots tagVal + slotsLen restInsns)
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
/-- Soundness of `compileCode`, by induction on `fuel`: for checked code compiled with any
    `regMap`, `jpMap`, `fall` and `pc` and placed at `pc` (`CodeAt`), with `fall` naming a join
    point that starts where the code ends (`FallOk`), if `evalLcnfImp` ends in `.ok`, `.abort`
    or `.trap`, then from every state at `pc` that agrees with the source environment
    (`RegsAgree`, `JpCapturedAgree`) the program halts as `OutcomeMatch` states within
    `steps ≤ fuel * prog.numSlots` steps. `JpCompileRel` relates the compiled join points to the
    source ones; `compileCode_sound`'s callers establish it for the empty join-point map. -/
theorem compileCode_sound (prog : VerifiedProgram) :
    ∀ (fuel : Nat) (manyVars : List Nat) (liveTok : Nat) (jpSigs : List JpSig)
      (impEnv : ImpEnv) (impJps : ImpJpEnv) (mem : GuestMem)
      (regMap : RegMap) (jpMap : JpMap) (pc : Nat)
      (code : LcnfCode) (insns : List Insn) (res : LcnfOutcome) (fall : Option Nat),
      checkQttLinearCode manyVars liveTok jpSigs code = true →
      RegMapWf regMap →
      JpCompileRel prog jpMap impJps jpSigs →
      compileCode regMap jpMap fall pc code = .ok insns →
      CodeAt prog pc insns →
      evalLcnfImp fuel impEnv impJps mem code = res →
      res ≠ .outOfFuel →
      res ≠ .typeError →
      FallOk jpMap fall (pc + slotsLen insns) →
      ∃ steps : Nat, steps ≤ fuel * prog.numSlots ∧ ∀ (st : VmState),
        st.pc = pc →
        st.frames = #[] →
        11 ≤ st.regs.size →
        st.mem = mem →
        RegsAgree impEnv regMap st →
        JpCapturedAgree jpMap impJps st →
        ReachesHalt prog steps st (outcomeExitCode res) (OutcomeMatch res (outcomeExitCode res)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ res _ _ _ _ _ _ hev hno _ _
    simp [evalLcnfImp] at hev
    exact absurd hev.symm hno
  | succ f ih =>
    intro manyVars liveTok jpSigs impEnv impJps mem regMap jpMap pc code insns res fall
      hck hwf hjpRel hcomp hcode hev hno hnt hfall
    cases code with
    | letVal param rhs body =>
      simp only [checkQttLinearCode] at hck
      cases hq : param.qty with
      | zero =>
        simp only [hq, Bool.and_eq_true] at hck
        simp only [compileCode, hq] at hcomp
        simp only [evalLcnfImp, hq] at hev
        exact exists_steps_weaken <| ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap pc body insns res fall
          hck.2 hwf hjpRel hcomp hcode hev hno hnt hfall
      | one =>
        cases rhs with
        | arg a =>
          simp only [hq, Bool.and_eq_true] at hck
          simp only [compileCode, hq] at hcomp
          simp only [evalLcnfImp, hq] at hev
          exact exists_steps_weaken <| ih manyVars param.id jpSigs impEnv impJps mem regMap jpMap pc body insns res fall
            hck.2 hwf hjpRel hcomp hcode hev hno hnt hfall
        | primOp _ _ _ | endian _ _ | erasedProof => simp [hq] at hck
      | many =>
        simp only [hq, Bool.and_eq_true] at hck
        obtain ⟨⟨hckRhs, _⟩, hckBody⟩ := hck
        simp only [compileCode, hq, bind, Except.bind] at hcomp
        let live := liveManyVars (jpMapToParams jpMap) body
        let pruned := regMap.filter (fun p => p.1 != param.id && live.contains p.1)
        let used := pruned.map Prod.snd ++ jpMapProtectedRegs jpMap
        cases hdst : allocFreeReg used with
        | none => simp only [live, pruned, used, hdst, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
        | some dst =>
          simp only [live, pruned, used, hdst] at hcomp
          obtain ⟨hdstLt, hdstNotUsed⟩ := allocFreeReg_spec hdst
          have hdstNotPruned : dst ∉ pruned.map Prod.snd := fun hm =>
            hdstNotUsed (List.mem_append_left _ hm)
          have hdstNotProt : dst ∉ jpMapProtectedRegs jpMap := fun hm =>
            hdstNotUsed (List.mem_append_right _ hm)
          cases hrhs : emitManyRhs regMap dst rhs with
          | error _ => simp only [hrhs] at hcomp; cases hcomp
          | ok rhsInsns =>
            simp only [hrhs] at hcomp
            cases hbodyC : compileCode ((param.id, dst) :: pruned) jpMap fall (pc + slotsLen rhsInsns) body with
            | error _ => simp only [live, pruned, hbodyC] at hcomp; cases hcomp
            | ok bodyInsns =>
              simp only [live, pruned, hbodyC, pure, Except.pure, Except.ok.injEq] at hcomp
              subst hcomp
              obtain ⟨hcodeRhs, hcodeBody⟩ := CodeAt.split_append hcode
              have hwfBody : RegMapWf ((param.id, dst) :: pruned) := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hdstLt
                · exact regMapWf_filter hwf _ p hp'
              have hmkAgree : ∀ (st st1 : VmState) (val : UInt64),
                  RegsAgree impEnv regMap st →
                  st1.getReg dst = val →
                  (∀ r, r.toNat < 7 → r ≠ dst → st1.getReg r = st.getReg r) →
                  RegsAgree (impEnv.set param.id val) ((param.id, dst) :: pruned) st1 := by
                intro st st1 val hagree hdstEq hoth id r hlu
                by_cases hid : id = param.id
                · subst hid
                  simp only [regMapLookup, List.find?, beq_self_eq_true, Option.map_some,
                    Option.some.injEq] at hlu
                  subst hlu
                  exact ⟨val, by simp, hdstEq⟩
                · rw [regMapLookup_cons_ne hid] at hlu
                  have hluOrig := (regMapLookup_filter_key regMap (fun k => k != param.id && live.contains k) id r hlu).2
                  obtain ⟨v', hv', hreg⟩ := hagree id r hluOrig
                  have hrPruned : r ∈ pruned.map Prod.snd :=
                    List.mem_map.mpr ⟨(id, r), regMapLookup_mem hlu, rfl⟩
                  have hrNe : r ≠ dst := fun heq => hdstNotPruned (heq ▸ hrPruned)
                  have hrLt : r.toNat < 7 := regMapLookup_lt7 hwf hluOrig
                  exact ⟨v', by rw [ImpEnv.set_ne _ _ _ _ hid]; exact hv', (hoth r hrLt hrNe).trans hreg⟩
              have hmkCap : ∀ (st st1 : VmState),
                  JpCapturedAgree jpMap impJps st →
                  (∀ r, r.toNat < 7 → r ≠ dst → st1.getReg r = st.getReg r) →
                  JpCapturedAgree jpMap impJps st1 := by
                intro st st1 hcap hoth
                refine jpCapturedAgree_frame hcap fun r hr => ?_
                exact hoth r (jpMapProtectedRegs_lt7 hjpRel r hr) (fun heq => hdstNotProt (heq ▸ hr))
              have hExecRhs := exec_emitManyRhs (prog := prog) (impEnv := impEnv) hwf hdstLt hrhs
              simp only [evalLcnfImp, hq] at hev
              cases rhs with
              | erasedProof => simp [checkManyRhs] at hckRhs
              | arg a =>
                cases ha : evalImpArg impEnv a with
                | none => simp [ha] at hev; exact absurd hev.symm hnt
                | some u =>
                  simp only [ha] at hev
                  obtain ⟨kRhs, hkRhsLe, hRhs⟩ := hExecRhs u ha
                  obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (param.id :: manyVars) liveTok jpSigs
                    (impEnv.set param.id u) impJps mem ((param.id, dst) :: pruned) jpMap
                    (pc + slotsLen rhsInsns) body bodyInsns res fall
                    hckBody hwfBody hjpRel hbodyC hcodeBody hev hno hnt (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
                  refine ⟨kRhs + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                  have hstep := hRhs st hsz hagree (hpc ▸ hcodeRhs)
                  refine ExecSteps.then_halt hstep fun st1 hP1 hsz1 hfr1 => ?_
                  obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
                  exact hBody st1 (by omega) (hfr1.trans hfr) (by omega) (hmem1.trans hmem)
                    (hmkAgree st st1 u hagree hdst1 hoth1) (hmkCap st st1 hcap hoth1)
              | endian k a =>
                cases ha : evalImpArg impEnv a with
                | none => simp [ha] at hev; exact absurd hev.symm hnt
                | some u =>
                  simp only [ha] at hev
                  obtain ⟨kRhs, hkRhsLe, hRhs⟩ := hExecRhs u ha
                  obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (param.id :: manyVars) liveTok jpSigs
                    (impEnv.set param.id (evalEndian k u)) impJps mem ((param.id, dst) :: pruned) jpMap
                    (pc + slotsLen rhsInsns) body bodyInsns res fall
                    hckBody hwfBody hjpRel hbodyC hcodeBody hev hno hnt (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
                  refine ⟨kRhs + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                  have hstep := hRhs st hsz hagree (hpc ▸ hcodeRhs)
                  refine ExecSteps.then_halt hstep fun st1 hP1 hsz1 hfr1 => ?_
                  obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
                  exact hBody st1 (by omega) (hfr1.trans hfr) (by omega) (hmem1.trans hmem)
                    (hmkAgree st st1 (evalEndian k u) hagree hdst1 hoth1) (hmkCap st st1 hcap hoth1)
              | primOp op l r =>
                cases hl : evalImpArg impEnv l <;> cases hr : evalImpArg impEnv r <;>
                  simp only [hl, hr] at hev
                · exact absurd hev.symm hnt
                · exact absurd hev.symm hnt
                · exact absurd hev.symm hnt
                · rename_i lv rv
                  have hOp := hExecRhs lv rv hl hr
                  cases hop : evalPrimOp op lv rv with
                  | none =>
                    simp only [hop] at hev hOp
                    subst hev
                    obtain ⟨kTrap, hkTrapLe, hTrap⟩ := hOp
                    refine ⟨kTrap, by steps_bound, fun st hpc _ hsz _ hagree _ => ?_⟩
                    intro sf hf hcu
                    obtain ⟨st', hr, _⟩ := hTrap st hsz hagree (hpc ▸ hcodeRhs) sf hf hcu
                    exact ⟨st', hr, rfl⟩
                  | some val =>
                    simp only [hop] at hev hOp
                    obtain ⟨kRhs, hkRhsLe, hRhs⟩ := hOp
                    obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (param.id :: manyVars) liveTok jpSigs
                      (impEnv.set param.id val) impJps mem ((param.id, dst) :: pruned) jpMap
                      (pc + slotsLen rhsInsns) body bodyInsns res fall
                      hckBody hwfBody hjpRel hbodyC hcodeBody hev hno hnt (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
                    refine ⟨kRhs + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                    have hstep := hRhs st hsz hagree (hpc ▸ hcodeRhs)
                    refine ExecSteps.then_halt hstep fun st1 hP1 hsz1 hfr1 => ?_
                    obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
                    exact hBody st1 (by omega) (hfr1.trans hfr) (by omega) (hmem1.trans hmem)
                      (hmkAgree st st1 val hagree hdst1 hoth1) (hmkCap st st1 hcap hoth1)
    | letMemLoad valParam tokOut w addr off tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hck
      obtain ⟨⟨⟨⟨⟨⟨hvq, htq⟩, _⟩, _⟩, _⟩, _⟩, hckBody⟩ := hck
      simp only [compileCode, hvq, htq, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hcomp
      simp only [evalLcnfImp, hvq, htq, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hev
      let live := liveManyVars (jpMapToParams jpMap) body
      let pruned := regMap.filter (fun p => p.1 != valParam.id && live.contains p.1)
      let used := pruned.map Prod.snd ++ jpMapProtectedRegs jpMap
      cases hdst : allocFreeReg used with
      | none => simp only [live, pruned, used, hdst, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
      | some dst =>
        simp only [live, pruned, used, hdst] at hcomp
        obtain ⟨hdstLt, hdstNotUsed⟩ := allocFreeReg_spec hdst
        have hdstNotPruned : dst ∉ pruned.map Prod.snd := fun hm =>
          hdstNotUsed (List.mem_append_left _ hm)
        have hdstNotProt : dst ∉ jpMapProtectedRegs jpMap := fun hm =>
          hdstNotUsed (List.mem_append_right _ hm)
        have hwfBody : RegMapWf ((valParam.id, dst) :: pruned) := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hdstLt
          · exact regMapWf_filter hwf _ p hp'
        have hmkAgree : ∀ (st st1 : VmState) (val : UInt64),
            RegsAgree impEnv regMap st →
            st1.getReg dst = val →
            (∀ r, r.toNat < 7 → r ≠ dst → st1.getReg r = st.getReg r) →
            RegsAgree (impEnv.set valParam.id val) ((valParam.id, dst) :: pruned) st1 := by
          intro st st1 val hagree hdstEq hoth id r hlu
          by_cases hid : id = valParam.id
          · subst hid
            simp only [regMapLookup, List.find?, beq_self_eq_true, Option.map_some, Option.some.injEq] at hlu
            subst hlu; exact ⟨val, by simp, hdstEq⟩
          · rw [regMapLookup_cons_ne hid] at hlu
            have hluOrig := (regMapLookup_filter_key regMap (fun k => k != valParam.id && live.contains k) id r hlu).2
            obtain ⟨v', hv', hreg⟩ := hagree id r hluOrig
            have hrPruned : r ∈ pruned.map Prod.snd :=
              List.mem_map.mpr ⟨(id, r), regMapLookup_mem hlu, rfl⟩
            have hrNe : r ≠ dst := fun heq => hdstNotPruned (heq ▸ hrPruned)
            exact ⟨v', by rw [ImpEnv.set_ne _ _ _ _ hid]; exact hv',
              (hoth r (regMapLookup_lt7 hwf hluOrig) hrNe).trans hreg⟩
        have hmkCap : ∀ (st st1 : VmState),
            JpCapturedAgree jpMap impJps st →
            (∀ r, r.toNat < 7 → r ≠ dst → st1.getReg r = st.getReg r) →
            JpCapturedAgree jpMap impJps st1 := fun st st1 hcap hoth =>
          jpCapturedAgree_frame hcap fun r hr =>
            hoth r (jpMapProtectedRegs_lt7 hjpRel r hr) (fun heq => hdstNotProt (heq ▸ hr))
        cases addr with
        | erased => simp only [throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
        | var aId =>
          cases hlu : regMapLookup regMap aId with
          | none => simp only [hlu, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
          | some rAddr =>
            simp only [hlu, pure, Except.pure] at hcomp
            cases hbodyC : compileCode ((valParam.id, dst) :: pruned) jpMap fall (pc + slotsLen [.ldx w dst rAddr off]) body with
            | error _ => simp only [live, pruned, hbodyC] at hcomp; cases hcomp
            | ok bodyInsns =>
              simp only [live, pruned, hbodyC, pure, Except.pure, Except.ok.injEq] at hcomp
              subst hcomp
              obtain ⟨hcodeLd, hcodeBody⟩ := CodeAt.split_append hcode
              cases ha : evalImpArg impEnv (.var aId) with
              | none => simp [ha] at hev; exact absurd hev.symm hnt
              | some baseAddr =>
                simp only [ha] at hev
                cases hld : mem.load w (effMemAddr baseAddr off) with
                | none =>
                  simp only [hld] at hev; subst hev
                  refine ⟨1, by steps_bound, fun st hpc _ _ hmem hagree _ => ?_⟩
                  obtain ⟨_, hpcL, hinsnL⟩ := CodeAt.singleton (hpc ▸ hcodeLd)
                  obtain ⟨v', hv', hregA⟩ := hagree aId rAddr hlu
                  simp only [evalImpArg] at ha; rw [hv', Option.some.injEq] at ha; subst ha
                  refine ReachesHalt.step1 fun hcu => ?_
                  have hs := stepInsn_at hcu hpcL hinsnL
                  have hgap := CodeAt.noGaps hcodeLd
                  simp only [GuestMem.loadWithCfg, hgap, Bool.not_false, ↓reduceIte] at hs
                  change stepInsn prog defaultSyscallHandler st =
                    match st.mem.load w (effMemAddr (st.getReg rAddr) off) with
                    | none => .halt .accessViolation { st with cu := st.cu - 1, faultVaddr := effMemAddr (st.getReg rAddr) off, faultLen := w.bytes.toUInt32, faultKind := if st.mem.stack.isStackGapFault prog.cfg (effMemAddr (st.getReg rAddr) off) w.bytes then FAULT_STACK_GAP_AV else FAULT_LOAD_AV }
                    | some v => .cont { ({ st with cu := st.cu - 1 }).setReg dst v with pc := st.pc + 1 } at hs
                  rw [hmem, hregA, hld] at hs
                  exact ⟨_, hs, rfl⟩
                | some val =>
                  simp only [hld] at hev
                  obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (valParam.id :: manyVars) tokOut.id jpSigs
                    (impEnv.set valParam.id val) impJps mem ((valParam.id, dst) :: pruned) jpMap
                    (pc + slotsLen [.ldx w dst rAddr off]) body bodyInsns res fall
                    hckBody hwfBody hjpRel hbodyC hcodeBody hev hno hnt (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
                  refine ⟨1 + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                  obtain ⟨_, hpcL, hinsnL⟩ := CodeAt.singleton (hpc ▸ hcodeLd)
                  obtain ⟨v', hv', hregA⟩ := hagree aId rAddr hlu
                  simp only [evalImpArg] at ha; rw [hv', Option.some.injEq] at ha; subst ha
                  have hstep : ExecSteps prog 1 st (fun st1 =>
                      st1.pc = st.pc + 1 ∧ st1.mem = st.mem ∧
                      st1.getReg dst = val ∧ ∀ r, r.toNat < 7 → r ≠ dst → st1.getReg r = st.getReg r) := by
                    refine ExecSteps.step1 hpcL hinsnL
                      (st' := { (({ st with cu := st.cu - 1 } : VmState).setReg dst val) with pc := st.pc + 1 }) ?_
                    intro hcu
                    have hs := stepInsn_at hcu hpcL hinsnL
                    have hgap := CodeAt.noGaps hcodeLd
                    simp only [GuestMem.loadWithCfg, hgap, Bool.not_false, ↓reduceIte] at hs
                    change stepInsn prog defaultSyscallHandler st =
                      match st.mem.load w (effMemAddr (st.getReg rAddr) off) with
                      | none => .halt .accessViolation { st with cu := st.cu - 1, faultVaddr := effMemAddr (st.getReg rAddr) off, faultLen := w.bytes.toUInt32, faultKind := if st.mem.stack.isStackGapFault prog.cfg (effMemAddr (st.getReg rAddr) off) w.bytes then FAULT_STACK_GAP_AV else FAULT_LOAD_AV }
                      | some v => .cont { ({ st with cu := st.cu - 1 }).setReg dst v with pc := st.pc + 1 } at hs
                    have hld' : st.mem.load w (effMemAddr (st.getReg rAddr) off) = some val := by
                      rw [hmem, hregA]; exact hld
                    rw [hld'] at hs; dsimp only at hs
                    exact ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, rfl, rfl,
                      vmState_getReg_setReg_self _ dst _ (by simp; omega),
                      fun r _ hrNe => vmState_getReg_setReg_ne _ dst r _ hrNe⟩
                  refine ExecSteps.then_halt hstep fun st1 hP1 hsz1 hfr1 => ?_
                  obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
                  exact hBody st1 (by simp [Insn.slots]; omega) (hfr1.trans hfr) (by omega)
                    (hmem1.trans hmem) (hmkAgree st st1 val hagree hdst1 hoth1) (hmkCap st st1 hcap hoth1)
        | litU64 baseAddr =>
          simp only [pure, Except.pure] at hcomp
          cases hbodyC : compileCode ((valParam.id, dst) :: pruned) jpMap fall
              (pc + slotsLen (emitLoadU64 8 baseAddr ++ [.ldx w dst 8 off])) body with
          | error _ => simp only [live, pruned, hbodyC] at hcomp; cases hcomp
          | ok bodyInsns =>
            simp only [live, pruned, hbodyC, pure, Except.pure, Except.ok.injEq] at hcomp
            subst hcomp
            obtain ⟨hcodeLdAll, hcodeBody⟩ := CodeAt.split_append hcode
            obtain ⟨hcodeImm, hcodeLdx⟩ := CodeAt.split_append hcodeLdAll
            simp only [evalImpArg] at hev
            cases hld : mem.load w (effMemAddr baseAddr off) with
            | none =>
              simp only [hld] at hev; subst hev
              refine ⟨1 + 1, by steps_bound, fun st hpc _ hsz hmem _ _ => ?_⟩
              have hstepImm := exec_emitLoadU64 (hpc ▸ hcodeImm) (by simp; omega)
              refine ExecSteps.then_halt hstepImm fun st1 hP1 _ _ => ?_
              obtain ⟨hpc1, hmem1, hr8, _⟩ := hP1
              have hcl1 : CodeAt prog st1.pc [.ldx w dst 8 off] := by rw [hpc1, hpc]; exact hcodeLdx
              obtain ⟨_, hpcL, hinsnL⟩ := CodeAt.singleton hcl1
              refine ReachesHalt.step1 fun hcu => ?_
              have hs := stepInsn_at hcu hpcL hinsnL
              have hgap := CodeAt.noGaps hcl1
              simp only [GuestMem.loadWithCfg, hgap, Bool.not_false, ↓reduceIte] at hs
              change stepInsn prog defaultSyscallHandler st1 =
                match st1.mem.load w (effMemAddr (st1.getReg 8) off) with
                | none => .halt .accessViolation { st1 with cu := st1.cu - 1, faultVaddr := effMemAddr (st1.getReg 8) off, faultLen := w.bytes.toUInt32, faultKind := if st1.mem.stack.isStackGapFault prog.cfg (effMemAddr (st1.getReg 8) off) w.bytes then FAULT_STACK_GAP_AV else FAULT_LOAD_AV }
                | some v => .cont { ({ st1 with cu := st1.cu - 1 }).setReg dst v with pc := st1.pc + 1 } at hs
              rw [hmem1, hmem, hr8, hld] at hs
              exact ⟨_, hs, rfl⟩
            | some val =>
              simp only [hld] at hev
              obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (valParam.id :: manyVars) tokOut.id jpSigs
                (impEnv.set valParam.id val) impJps mem ((valParam.id, dst) :: pruned) jpMap
                (pc + slotsLen (emitLoadU64 8 baseAddr ++ [.ldx w dst 8 off])) body bodyInsns res fall
                hckBody hwfBody hjpRel hbodyC hcodeBody hev hno hnt (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
              refine ⟨1 + 1 + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
              have hstepImm := exec_emitLoadU64 (hpc ▸ hcodeImm) (by simp; omega)
              have hstepBoth : ExecSteps prog (1 + 1) st (fun st2 =>
                  st2.pc = pc + slotsLen (emitLoadU64 8 baseAddr ++ [.ldx w dst 8 off]) ∧
                  st2.mem = mem ∧ st2.getReg dst = val ∧
                  ∀ r, r.toNat < 7 → r ≠ dst → st2.getReg r = st.getReg r) :=
                ExecSteps.trans hstepImm fun st1 hP1 hsz1 _ => by
                  obtain ⟨hpc1, hmem1, hr8, hoth1⟩ := hP1
                  have hcl1 : CodeAt prog st1.pc [.ldx w dst 8 off] := by rw [hpc1, hpc]; exact hcodeLdx
                  obtain ⟨_, hpcL, hinsnL⟩ := CodeAt.singleton hcl1
                  refine ExecSteps.step1 hpcL hinsnL
                    (st' := { (({ st1 with cu := st1.cu - 1 } : VmState).setReg dst val) with pc := st1.pc + 1 }) ?_
                  intro hcu
                  have hs := stepInsn_at hcu hpcL hinsnL
                  have hgap := CodeAt.noGaps hcl1
                  simp only [GuestMem.loadWithCfg, hgap, Bool.not_false, ↓reduceIte] at hs
                  change stepInsn prog defaultSyscallHandler st1 =
                    match st1.mem.load w (effMemAddr (st1.getReg 8) off) with
                    | none => .halt .accessViolation { st1 with cu := st1.cu - 1, faultVaddr := effMemAddr (st1.getReg 8) off, faultLen := w.bytes.toUInt32, faultKind := if st1.mem.stack.isStackGapFault prog.cfg (effMemAddr (st1.getReg 8) off) w.bytes then FAULT_STACK_GAP_AV else FAULT_LOAD_AV }
                    | some v => .cont { ({ st1 with cu := st1.cu - 1 }).setReg dst v with pc := st1.pc + 1 } at hs
                  have hld' : st1.mem.load w (effMemAddr (st1.getReg 8) off) = some val := by
                    rw [hmem1, hmem, hr8]; exact hld
                  rw [hld'] at hs; dsimp only at hs
                  exact ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl,
                    by rw [slotsLen_append]; simp [Insn.slots]; omega,
                    hmem1.trans hmem, vmState_getReg_setReg_self _ dst _ (by simp; omega),
                    fun r hr7 hrNe => (vmState_getReg_setReg_ne _ dst r _ hrNe).trans
                      (hoth1 r (fun h => by subst h; simp at * <;> omega))⟩
              refine ExecSteps.then_halt hstepBoth fun st2 hP2 hsz2 hfr2 => ?_
              obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
              exact hBody st2 (by omega) (hfr2.trans hfr) (by omega) hmem2
                (hmkAgree st st2 val hagree hdst2 hoth2) (hmkCap st st2 hcap hoth2)
    | letMemStore tokOut w addr off val tokIn body =>
      simp only [checkQttLinearCode, Bool.and_eq_true, beq_iff_eq] at hck
      obtain ⟨⟨⟨⟨⟨htq, _⟩, _⟩, _⟩, _⟩, hckBody⟩ := hck
      simp only [compileCode, htq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hcomp
      simp only [evalLcnfImp, htq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hev
      -- Factor addr & val preparation uniformly into helper assertion
      have hprep : ∃ (addrPre valPre : List Insn) (rAddr rVal : Reg) (bodyInsns : List Insn),
          insns = (addrPre ++ valPre ++ [.stx w rAddr rVal off]) ++ bodyInsns ∧
          compileCode regMap jpMap fall (pc + slotsLen (addrPre ++ valPre ++ [.stx w rAddr rVal off])) body = .ok bodyInsns ∧
          (∀ baseAddr vVal, evalImpArg impEnv addr = some baseAddr → evalImpArg impEnv val = some vVal →
            ∀ (st : VmState), st.pc = pc → 11 ≤ st.regs.size → RegsAgree impEnv regMap st →
              CodeAt prog pc (addrPre ++ valPre ++ [.stx w rAddr rVal off]) →
              ExecSteps prog (addrPre.length + valPre.length) st (fun st2 =>
                st2.pc = pc + slotsLen addrPre + slotsLen valPre ∧
                st2.mem = st.mem ∧
                st2.getReg rAddr = baseAddr ∧ st2.getReg rVal = vVal ∧
                ∀ r, r.toNat < 7 → st2.getReg r = st.getReg r)) := by
        cases addr with
        | erased => simp at hcomp
        | var aId =>
          cases hluA : regMapLookup regMap aId with
          | none => simp [hluA] at hcomp
          | some rA =>
            simp only [hluA, pure, Except.pure] at hcomp
            have hrALt : rA.toNat < 7 := regMapLookup_lt7 hwf hluA
            cases val with
            | erased => simp at hcomp
            | var vId =>
              cases hluV : regMapLookup regMap vId with
              | none => simp only [hluV, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
              | some rV =>
                simp only [hluV, pure, Except.pure] at hcomp
                cases hbc : compileCode regMap jpMap fall (pc + slotsLen ([] ++ [] ++ [.stx w rA rV off])) body with
                | error _ => simp only [hbc] at hcomp; cases hcomp
                | ok bi =>
                  simp only [hbc, pure, Except.pure, Except.ok.injEq] at hcomp
                  refine ⟨[], [], rA, rV, bi, hcomp.symm, hbc, fun baseA vV hA hV st hpc _ hagree _ => ?_⟩
                  obtain ⟨va, hva, hregA⟩ := hagree aId rA hluA
                  obtain ⟨vv, hvv, hregV⟩ := hagree vId rV hluV
                  simp only [evalImpArg] at hA hV
                  rw [hva, Option.some.injEq] at hA; rw [hvv, Option.some.injEq] at hV
                  subst hA; subst hV
                  exact ExecSteps.refl prog st ⟨by simp [hpc], rfl, hregA, hregV, fun _ _ => rfl⟩
            | litU64 vLit =>
              simp only [pure, Except.pure] at hcomp
              cases hbc : compileCode regMap jpMap fall (pc + slotsLen ([] ++ emitLoadU64 9 vLit ++ [.stx w rA 9 off])) body with
              | error _ => simp only [hbc] at hcomp; cases hcomp
              | ok bi =>
                simp only [hbc, pure, Except.pure, Except.ok.injEq] at hcomp
                refine ⟨[], emitLoadU64 9 vLit, rA, 9, bi, hcomp.symm, hbc, fun baseA vV hA hV st hpc hsz hagree hc => ?_⟩
                obtain ⟨va, hva, hregA⟩ := hagree aId rA hluA
                simp only [evalImpArg] at hA hV
                rw [hva, Option.some.injEq] at hA; injection hV with hV; subst hA; subst hV
                obtain ⟨hcV, _⟩ := CodeAt.split_append hc
                have hlen1 : (emitLoadU64 9 vLit).length = 1 := by exact emitLoadU64_length _ _
                rw [List.length_nil, Nat.zero_add, hlen1]
                refine ExecSteps.weaken (exec_emitLoadU64 (by simpa [hpc] using hcV) (by simp; omega)) fun st1 hP => ?_
                exact ⟨by rw [hP.1, hpc]; simp, hP.2.1,
                  (hP.2.2.2 rA (fun h => by subst h; simp at * <;> omega)).trans hregA, hP.2.2.1,
                  fun r hr7 => hP.2.2.2 r (fun h => by subst h; simp at * <;> omega)⟩
        | litU64 aLit =>
          simp only [pure, Except.pure] at hcomp
          cases val with
          | erased => simp only [throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
          | var vId =>
            cases hluV : regMapLookup regMap vId with
            | none => simp only [hluV, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
            | some rV =>
              simp only [hluV, pure, Except.pure] at hcomp
              have hrVLt : rV.toNat < 7 := regMapLookup_lt7 hwf hluV
              cases hbc : compileCode regMap jpMap fall (pc + slotsLen (emitLoadU64 8 aLit ++ [] ++ [.stx w 8 rV off])) body with
              | error _ => simp only [hbc] at hcomp; cases hcomp
              | ok bi =>
                simp only [hbc, pure, Except.pure, Except.ok.injEq] at hcomp
                refine ⟨emitLoadU64 8 aLit, [], 8, rV, bi, hcomp.symm, hbc, fun baseA vV hA hV st hpc hsz hagree hc => ?_⟩
                obtain ⟨vv, hvv, hregV⟩ := hagree vId rV hluV
                simp only [evalImpArg] at hA hV
                injection hA with hA; rw [hvv, Option.some.injEq] at hV; subst hA; subst hV
                obtain ⟨hcA, _⟩ := CodeAt.split_append hc
                have hlen1 : (emitLoadU64 8 aLit).length = 1 := by exact emitLoadU64_length _ _
                rw [List.length_nil, Nat.add_zero, hlen1]
                refine ExecSteps.weaken (exec_emitLoadU64 (by simpa [hpc] using hcA) (by simp; omega)) fun st1 hP => ?_
                exact ⟨by rw [hP.1, hpc]; simp, hP.2.1, hP.2.2.1,
                  (hP.2.2.2 rV (fun h => by subst h; simp at * <;> omega)).trans hregV,
                  fun r hr7 => hP.2.2.2 r (fun h => by subst h; simp at * <;> omega)⟩
          | litU64 vLit =>
            simp only [pure, Except.pure] at hcomp
            cases hbc : compileCode regMap jpMap fall (pc + slotsLen (emitLoadU64 8 aLit ++ emitLoadU64 9 vLit ++ [.stx w 8 9 off])) body with
            | error _ => simp only [hbc] at hcomp; cases hcomp
            | ok bi =>
              simp only [hbc, pure, Except.pure, Except.ok.injEq] at hcomp
              refine ⟨emitLoadU64 8 aLit, emitLoadU64 9 vLit, 8, 9, bi, hcomp.symm, hbc, fun baseA vV hA hV st hpc hsz hagree hc => ?_⟩
              simp only [evalImpArg, Option.some.injEq] at hA hV; subst hA; subst hV
              rw [List.append_assoc] at hc
              obtain ⟨hcA, hcRest⟩ := CodeAt.split_append hc
              obtain ⟨hcV, _⟩ := CodeAt.split_append hcRest
              have hlenA : (emitLoadU64 8 aLit).length = 1 := by exact emitLoadU64_length _ _
              have hlenV : (emitLoadU64 9 vLit).length = 1 := by exact emitLoadU64_length _ _
              rw [hlenA, hlenV]
              refine ExecSteps.trans (exec_emitLoadU64 (hpc ▸ hcA) (by simp; omega)) fun st1 hP1 hsz1 _ => ?_
              obtain ⟨hpc1, hmem1, hr8, hoth1⟩ := hP1
              have hcV1 : CodeAt prog st1.pc (emitLoadU64 9 vLit) := by rw [hpc1, hpc]; exact hcV
              refine ExecSteps.weaken (exec_emitLoadU64 hcV1 (by simp; omega)) fun st2 hP2 => ?_
              exact ⟨by omega, hP2.2.1.trans hmem1, (hP2.2.2.2 8 (by decide)).trans hr8, hP2.2.2.1,
                fun r hr7 => (hP2.2.2.2 r (fun h => by subst h; simp at * <;> omega)).trans (hoth1 r (fun h => by subst h; simp at * <;> omega))⟩
      obtain ⟨addrPre, valPre, rAddr, rVal, bodyInsns, rfl, hbodyC, hpreExec⟩ := hprep
      obtain ⟨hcodeStAll, hcodeBody⟩ := CodeAt.split_append hcode
      obtain ⟨_, hcodeStx⟩ := CodeAt.split_append hcodeStAll
      cases ha : evalImpArg impEnv addr <;> cases hv : evalImpArg impEnv val <;>
        simp only [ha, hv] at hev
      · exact absurd hev.symm hnt
      · exact absurd hev.symm hnt
      · exact absurd hev.symm hnt
      · rename_i baseAddr vVal
        cases hst : mem.store w (effMemAddr baseAddr off) vVal with
        | none =>
          simp only [hst] at hev; subst hev
          refine ⟨addrPre.length + valPre.length + 1, by steps_bound, fun st hpc _ hsz hmem hagree _ => ?_⟩
          have hpre := hpreExec baseAddr vVal ha hv st hpc hsz hagree hcodeStAll
          refine ExecSteps.then_halt hpre fun st2 hP2 _ _ => ?_
          obtain ⟨hpc2, hmem2, hrA, hrV, _⟩ := hP2
          have hcs2 : CodeAt prog st2.pc [.stx w rAddr rVal off] := by
            rw [hpc2, Nat.add_assoc, ← slotsLen_append]; exact hcodeStx
          obtain ⟨_, hpcS, hinsnS⟩ := CodeAt.singleton hcs2
          refine ReachesHalt.step1 fun hcu => ?_
          have hs := stepInsn_at hcu hpcS hinsnS
          have hgap := CodeAt.noGaps hcs2
          simp only [GuestMem.storeWithCfg, hgap, Bool.not_false, ↓reduceIte] at hs
          change stepInsn prog defaultSyscallHandler st2 =
            match st2.mem.store w (effMemAddr (st2.getReg rAddr) off) (st2.getReg rVal) with
            | none => .halt .accessViolation { st2 with cu := st2.cu - 1, faultVaddr := effMemAddr (st2.getReg rAddr) off, faultLen := w.bytes.toUInt32, faultKind := if st2.mem.stack.isStackGapFault prog.cfg (effMemAddr (st2.getReg rAddr) off) w.bytes then FAULT_STACK_GAP_AV else FAULT_STORE_AV }
            | some mem' => .cont { st2 with cu := st2.cu - 1, mem := mem', pc := st2.pc + 1 } at hs
          rw [hmem2, hmem, hrA, hrV, hst] at hs
          exact ⟨_, hs, rfl⟩
        | some mem' =>
          simp only [hst] at hev
          obtain ⟨kBody, hkBodyLe, hBody⟩ := ih manyVars tokOut.id jpSigs impEnv impJps mem' regMap jpMap
            (pc + slotsLen (addrPre ++ valPre ++ [.stx w rAddr rVal off])) body bodyInsns res fall
            hckBody hwf hjpRel hbodyC hcodeBody hev hno hnt (FallOk.of_eq hfall (by rw [slotsLen_append]; omega))
          refine ⟨addrPre.length + valPre.length + 1 + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
          have hpre := hpreExec baseAddr vVal ha hv st hpc hsz hagree hcodeStAll
          have hboth : ExecSteps prog (addrPre.length + valPre.length + 1) st (fun st3 =>
              st3.pc = pc + slotsLen (addrPre ++ valPre ++ [.stx w rAddr rVal off]) ∧
              st3.mem = mem' ∧ ∀ r, r.toNat < 7 → st3.getReg r = st.getReg r) :=
            ExecSteps.trans hpre fun st2 hP2 _ _ => by
              obtain ⟨hpc2, hmem2, hrA, hrV, hoth2⟩ := hP2
              have hcs2 : CodeAt prog st2.pc [.stx w rAddr rVal off] := by
                rw [hpc2, Nat.add_assoc, ← slotsLen_append]; exact hcodeStx
              obtain ⟨_, hpcS, hinsnS⟩ := CodeAt.singleton hcs2
              refine ExecSteps.step1 hpcS hinsnS
                (st' := { st2 with cu := st2.cu - 1, mem := mem', pc := st2.pc + 1 }) ?_
              intro hcu
              have hs := stepInsn_at hcu hpcS hinsnS
              have hgap := CodeAt.noGaps hcs2
              simp only [GuestMem.storeWithCfg, hgap, Bool.not_false, ↓reduceIte] at hs
              change stepInsn prog defaultSyscallHandler st2 =
                match st2.mem.store w (effMemAddr (st2.getReg rAddr) off) (st2.getReg rVal) with
                | none => .halt .accessViolation { st2 with cu := st2.cu - 1, faultVaddr := effMemAddr (st2.getReg rAddr) off, faultLen := w.bytes.toUInt32, faultKind := if st2.mem.stack.isStackGapFault prog.cfg (effMemAddr (st2.getReg rAddr) off) w.bytes then FAULT_STACK_GAP_AV else FAULT_STORE_AV }
                | some m' => .cont { st2 with cu := st2.cu - 1, mem := m', pc := st2.pc + 1 } at hs
              have hst' : st2.mem.store w (effMemAddr (st2.getReg rAddr) off) (st2.getReg rVal) = some mem' := by
                rw [hmem2, hmem, hrA, hrV]; exact hst
              rw [hst'] at hs; dsimp only at hs
              exact ⟨hs, rfl, rfl, rfl,
                by simp [slotsLen_append, Insn.slots]; omega, rfl, hoth2⟩
          refine ExecSteps.then_halt hboth fun st3 hP3 hsz3 hfr3 => ?_
          obtain ⟨hpc3, hmem3, hoth3⟩ := hP3
          have hagree3 : RegsAgree impEnv regMap st3 :=
            regsAgree_frame hagree fun r hr => by
              rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
              exact hoth3 p.2 (hwf p hp)
          have hcap3 : JpCapturedAgree jpMap impJps st3 :=
            jpCapturedAgree_frame hcap fun r hr => hoth3 r (jpMapProtectedRegs_lt7 hjpRel r hr)
          exact hBody st3 hpc3 (hfr3.trans hfr) (by omega) hmem3 hagree3 hcap3
    | assertGuard cond lhs rhs errCode tok body =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨_, _⟩, _⟩, hckBody⟩ := hck
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hops : emitCmpOperands regMap lhs rhs with
      | error _ => simp [hops] at hcomp
      | ok t =>
        obtain ⟨pre, rL, src⟩ := t
        simp only [hops] at hcomp
        let abortSeq := emitLoadU64 0 errCode ++ [.exit]
        cases hoff : checkedInt16Off (slotsLen abortSeq : Int) with
        | error _ => simp [abortSeq, hoff] at hcomp
        | ok off =>
          simp only [abortSeq, hoff] at hcomp
          let prefixInsns := pre ++ [jccInsn cond rL off src] ++ abortSeq
          cases hbc : compileCode regMap jpMap fall (pc + slotsLen prefixInsns) body with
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
              have hjcc := exec_cmpJcc (prog := prog) (cond := cond) hwf hops hlv hrv hoff
              have hslPJ : slotsLen (pre ++ [jccInsn cond rL off src]) = slotsLen pre + 1 := by
                rw [slotsLen_append, slotsLen_jccInsn]
              cases hc : evalJcc64 cond lv rv with
              | false =>
                simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
                subst hev
                refine ⟨pre.length + 1 + (1 + 1), by steps_bound,
                  fun st hpc hfr hsz hmem hagree _ => ?_⟩
                refine ExecSteps.then_halt (hjcc st hsz hagree (hpc ▸ hcodePJ))
                  fun st3 hP3 hsz3 hfr3 => ?_
                obtain ⟨hpc3, hmem3, _⟩ := hP3
                simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc3
                have hab := exec_abortSeq hcodeAbort st3
                  (by rw [hpc3, hslPJ, hpc]; omega) (hfr3.trans hfr) (by omega) (hmem3.trans hmem)
                exact fun fuel hf hcu => by
                  obtain ⟨st', hrun, hr0, hm'⟩ := hab fuel hf hcu
                  exact ⟨st', hrun, rfl, hr0, hm'⟩
              | true =>
                simp only [hc, ↓reduceIte] at hev
                obtain ⟨kBody, hkBodyLe, hBody⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                  (pc + slotsLen prefixInsns) body bodyInsns res fall
                  hckBody hwf hjpRel hbc hcodeBody hev hno hnt (FallOk.of_eq hfall (by simp only [prefixInsns, abortSeq, slotsLen_append]; omega))
                refine ⟨pre.length + 1 + kBody, by steps_bound,
                  fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                refine ExecSteps.then_halt (hjcc st hsz hagree (hpc ▸ hcodePJ))
                  fun st3 hP3 hsz3 hfr3 => ?_
                obtain ⟨hpc3, hmem3, hoth3⟩ := hP3
                simp only [hc, ↓reduceIte] at hpc3
                have hagree3 : RegsAgree impEnv regMap st3 :=
                  regsAgree_frame hagree fun r hr => by
                    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩; exact hoth3 p.2 (hwf p hp)
                have hcap3 : JpCapturedAgree jpMap impJps st3 :=
                  jpCapturedAgree_frame hcap fun r hr => hoth3 r (jpMapProtectedRegs_lt7 hjpRel r hr)
                exact hBody st3 (by rw [hpc3, hpc]; simp only [prefixInsns, slotsLen_append,
                    slotsLen_jccInsn]; omega)
                  (hfr3.trans hfr) (by omega) (hmem3.trans hmem) hagree3 hcap3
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
        cases hprs : allocFreeRegs (manyParamIds params).length used with
        | none => simp only [jpLive, capturedMap, used, hprs, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
        | some paramRegs =>
          simp only [jpLive, capturedMap, used, hprs] at hcomp
          obtain ⟨hprLen, hprSpec, hprNd⟩ := allocFreeRegs_spec hprs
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
          have hprSpec' : ∀ r ∈ paramRegs, r.toNat < 7 ∧ r ∉ capturedMap.map Prod.snd ∧
              r ∉ jpMapProtectedRegs jpMap := fun r hr => let ⟨h1, h2⟩ := hprSpec r hr;
            ⟨h1, fun hm => h2 (List.mem_append_left _ hm), fun hm => h2 (List.mem_append_right _ hm)⟩
          by_cases hj : hasJoin body = true
          · simp only [hj, ↓reduceIte] at hcomp
            cases hjpC : compileCode ((manyParamIds params).zip paramRegs ++ capturedMap) jpMap none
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
                cases hbodyC : compileCode regMap (cjp :: jpMap) (fallUnder jpId fall) pcBody body with
                | error _ => simp only [jpLive, capturedMap, cjp, pcBody, hbodyC] at hcomp; cases hcomp
                | ok bodyInsns =>
                  simp only [jpLive, capturedMap, cjp, pcBody, hbodyC, pure, Except.pure,
                    Except.ok.injEq] at hcomp
                  subst hcomp
                  rw [List.append_assoc] at hcode hfall
                  obtain ⟨hcodeJa, hcodeRest⟩ := CodeAt.split_append hcode
                  obtain ⟨hcodeJp, hcodeBody⟩ := CodeAt.split_append hcodeRest
                  simp only [slotsLen_cons, slotsLen_nil, Insn.slots, Nat.add_zero] at hcodeJp hcodeBody
                  have hjpRel' : JpCompileRel prog (cjp :: jpMap) (ijp :: impJps) (sig :: jpSigs) :=
                    .cons rfl rfl rfl rfl hndP (regMapWf_filter hwf _) hcapDisj hprLen hprNd hprSpec'
                      ⟨tokP, huniqP, hckJp⟩ ⟨none, hjpC, FallOk.none_ _ _⟩ hcodeJp hjpRel
                  have hend : pc + slotsLen ([Insn.ja offOver] ++ (jpInsns ++ bodyInsns)) =
                      pcBody + slotsLen bodyInsns := by
                    simp only [pcBody, slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]; omega
                  have hfallB : FallOk (cjp :: jpMap) (fallUnder jpId fall) (pcBody + slotsLen bodyInsns) :=
                    FallOk.under (FallOk.of_eq hfall hend) cjp
                  obtain ⟨kBody, hkBodyLe, hBody⟩ := ih manyVars liveTok (sig :: jpSigs) impEnv (ijp :: impJps) mem
                    regMap (cjp :: jpMap) pcBody body bodyInsns res (fallUnder jpId fall)
                    hckBody hwf hjpRel' hbodyC hcodeBody hev hno hnt hfallB
                  refine ⟨1 + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                  refine ExecSteps.then_halt (exec_ja (hpc ▸ hcodeJa) hoff) fun st1 hP1 hsz1 hfr1 => ?_
                  obtain ⟨hpc1, hmem1, hregs1⟩ := hP1
                  have hagree1 : RegsAgree impEnv regMap st1 := regsAgree_frame hagree fun r _ => hregs1 r
                  have hcap1 : JpCapturedAgree (cjp :: jpMap) (ijp :: impJps) st1 :=
                    ⟨regsAgree_filter_key _ hagree1, jpCapturedAgree_frame hcap fun r _ => hregs1 r⟩
                  exact hBody st1 (by rw [hpc1, hpc]) (hfr1.trans hfr) (by omega) (hmem1.trans hmem)
                    hagree1 hcap1
          · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hcomp
            let cjp0 : CompiledJp := { jpId, targetPc := pc, params, paramRegs, capturedMap }
            cases hprobe : compileCode regMap (cjp0 :: jpMap) (some jpId) pc body with
            | error _ => simp only [jpLive, capturedMap, cjp0, hprobe] at hcomp; cases hcomp
            | ok probe =>
              simp only [jpLive, capturedMap, cjp0, hprobe] at hcomp
              let cjp : CompiledJp :=
                { jpId, targetPc := pc + slotsLen probe, params, paramRegs, capturedMap }
              cases hbodyC : compileCode regMap (cjp :: jpMap) (some jpId) pc body with
              | error _ => simp only [jpLive, capturedMap, cjp, hbodyC] at hcomp; cases hcomp
              | ok bodyInsns =>
                simp only [jpLive, capturedMap, cjp, hbodyC] at hcomp
                by_cases hlenEq : slotsLen bodyInsns = slotsLen probe
                · simp only [hlenEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcomp
                  cases hjpC : compileCode ((manyParamIds params).zip paramRegs ++ capturedMap) jpMap fall
                      (pc + slotsLen probe) jpBody with
                  | error _ => simp only [jpLive, capturedMap, hjpC] at hcomp; cases hcomp
                  | ok jpInsns =>
                    simp only [jpLive, capturedMap, hjpC, pure, Except.pure, Except.ok.injEq] at hcomp
                    subst hcomp
                    obtain ⟨hcodeBody, hcodeJp⟩ := CodeAt.split_append hcode
                    rw [hlenEq] at hcodeJp
                    have hjpRel' : JpCompileRel prog (cjp :: jpMap) (ijp :: impJps) (sig :: jpSigs) :=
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
                      hckBody hwf hjpRel' hbodyC hcodeBody hev hno hnt hfallB
                    refine ⟨kBody, by rw [Nat.succ_mul]; omega,
                      fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                    exact hBody st hpc hfr hsz hmem hagree ⟨regsAgree_filter_key _ hagree, hcap⟩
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
        cases hprs : allocFreeRegs (manyParamIds params).length used with
        | none => simp only [loopLive, capturedMap, used, hprs, throw, throwThe, MonadExceptOf.throw] at hcomp; cases hcomp
        | some paramRegs =>
          simp only [loopLive, capturedMap, used, hprs] at hcomp
          obtain ⟨hprLen, hprSpec, hprNd⟩ := allocFreeRegs_spec hprs
          cases hinitC : emitArgParallelMoves regMap paramRegs (selectManyArgs params initArgs) with
          | error _ => simp only [hinitC] at hcomp; cases hcomp
          | ok initInsns =>
            simp only [hinitC] at hcomp
            let pcHeader := pc + slotsLen initInsns
            let cjp : CompiledJp := { jpId, targetPc := pcHeader, params, paramRegs, capturedMap }
            let loopRegMap := (manyParamIds params).zip paramRegs ++ capturedMap
            cases hbodyC : compileCode loopRegMap (cjp :: jpMap) (fallUnder jpId fall) pcHeader loopBody with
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
                have hjpRel' : JpCompileRel prog (cjp :: jpMap) (ijp :: impJps) (sig :: jpSigs) :=
                  .cons rfl rfl rfl rfl hndP (regMapWf_filter hwf _) hcapDisj hprLen hprNd
                    (fun r hr => let ⟨h1, h2⟩ := hprSpec r hr;
                      ⟨h1, fun hm => h2 (List.mem_append_left _ hm),
                           fun hm => h2 (List.mem_append_right _ hm)⟩)
                    ⟨tokP, huniqP, hckLoop⟩
                    ⟨fallUnder jpId fall, hbodyC,
                      FallOk.under (FallOk.of_eq hfall (by simp only [cjp, pcHeader, slotsLen_append]; omega)) cjp⟩
                    hcodeBody hjpRel
                have hwfLoop : RegMapWf loopRegMap :=
                  regMapWf_zip_append (fun r hr => (hprSpec r hr).1) (regMapWf_filter hwf _)
                obtain ⟨kInit, hkInitLe, hInit⟩ := exec_emitArgParallelMoves (prog := prog) (impEnv := impEnv)
                  hwf hprNd (fun r hr => (hprSpec r hr).1) hinitC
                obtain ⟨kBody, hkBodyLe, hBody⟩ := ih (manyParamIds params ++ manyVars) tokP (sig :: jpSigs)
                  env1 (ijp :: impJps) mem loopRegMap (cjp :: jpMap) pcHeader loopBody bodyInsns res (fallUnder jpId fall)
                  hckLoop hwfLoop hjpRel' hbodyC hcodeBody hev hno hnt (FallOk.under (FallOk.of_eq hfall (by simp only [cjp, pcHeader, slotsLen_append]; omega)) cjp)
                refine ⟨kInit + kBody, by steps_bound, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                have hstep := hInit st hsz hagree (hpc ▸ hcodeInit)
                refine ExecSteps.then_halt hstep fun st1 hP1 hsz1 hfr1 => ?_
                obtain ⟨hpc1, hmem1, _, hpres1, hvals1⟩ := hP1
                have hcapSelf : RegsAgree impEnv capturedMap st1 :=
                  regsAgree_frame (regsAgree_filter_key _ hagree) fun r hr => by
                    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
                    have hpLt := regMapWf_filter hwf _ p hp
                    have hpNotPr : p.2 ∉ paramRegs := fun hm => (hprSpec p.2 hm).2 (List.mem_append_left _ hr)
                    exact hpres1 p.2 hpLt hpNotPr
                have hcapTail : JpCapturedAgree jpMap impJps st1 :=
                  jpCapturedAgree_frame hcap fun r hr =>
                    hpres1 r (jpMapProtectedRegs_lt7 hjpRel r hr)
                      (fun hm => (hprSpec r hm).2 (List.mem_append_right _ hr))
                have hagree1 : RegsAgree env1 loopRegMap st1 :=
                  regsAgree_bind_many_and_cap hndP hbind hprLen hcapSelf hcapDisj hvals1
                exact hBody st1 (by omega) (hfr1.trans hfr) (by omega) (hmem1.trans hmem)
                  hagree1 ⟨hcapSelf, hcapTail⟩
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
          cases hmv : emitArgParallelMoves regMap cjp.paramRegs (selectManyArgs cjp.params args) with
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
                RegMapWf cjp.capturedMap ∧
                (∀ p ∈ cjp.capturedMap, p.1 ∉ manyParamIds cjp.params) ∧
                cjp.paramRegs.length = (manyParamIds cjp.params).length ∧
                noDupNat (cjp.paramRegs.map (·.toNat)) = true ∧
                (∀ r ∈ cjp.paramRegs, r.toNat < 7 ∧ r ∉ cjp.capturedMap.map Prod.snd ∧
                  r ∉ jpMapProtectedRegs jpTail) ∧
                (∃ tokP, uniqueOneParamId? sig.params = some tokP ∧
                  checkQttLinearCode (manyParamIds sig.params ++ sig.manyVars) tokP
                    (if ijp.isLoop then sig :: tailSig else tailSig) ijp.jpBody = true) ∧
                (∃ fallJ, compileCode ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap)
                  (if ijp.isLoop then cjp :: jpTail else jpTail) fallJ cjp.targetPc ijp.jpBody = .ok jpInsns ∧
                  FallOk (if ijp.isLoop then cjp :: jpTail else jpTail) fallJ
                    (cjp.targetPc + slotsLen jpInsns)) ∧
                CodeAt prog cjp.targetPc jpInsns ∧
                JpCompileRel prog (if ijp.isLoop then cjp :: jpTail else jpTail)
                  (if ijp.isLoop then ijp :: tailImp else tailImp)
                  (if ijp.isLoop then sig :: tailSig else tailSig) ∧
                (∀ vm, JpCapturedAgree jpMap impJps vm →
                  RegsAgree ijp.declEnv cjp.capturedMap vm ∧ JpCapturedAgree jpTail tailImp vm) := by
              clear hck hwf hcodeMv hcode hev hno hnt hlenB hmv hJmp hcomp hfall hlenJ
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
              have hwfNext : RegMapWf ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap) :=
                regMapWf_zip_append (fun r hr => (hprSpec r hr).1) hwfCap
              obtain ⟨kMv, hkMvLe, hMv⟩ := exec_emitArgParallelMoves (prog := prog) (impEnv := impEnv)
                hwf hprNd (fun r hr => (hprSpec r hr).1) hmv
              obtain ⟨kJp, hkJpLe, hJp⟩ := ih (manyParamIds sig.params ++ sig.manyVars) tokP
                (if ijp.isLoop then sig :: tailSig else tailSig)
                env' (if ijp.isLoop then ijp :: tailImp else tailImp) mem
                ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap)
                (if ijp.isLoop then cjp :: jpTail else jpTail)
                cjp.targetPc ijp.jpBody jpInsns res fallJ
                hckJpBody hwfNext hjpRelNext hcompJp hcodeJp hev hno hnt hfallJ
              refine ⟨kMv + kJ + kJp, by have := CodeAt.length_le hcode; rw [Nat.succ_mul]; omega,
                fun st hpc hfr hsz hmem hagree hcap => ?_⟩
              have hstepMv := hMv st hsz hagree (hpc ▸ hcodeMv)
              have hstepAll : ExecSteps prog (kMv + kJ) st (fun st2 =>
                  st2.pc = cjp.targetPc ∧ st2.mem = st.mem ∧
                  (∀ r, r.toNat < 7 → r ∉ cjp.paramRegs → st2.getReg r = st.getReg r) ∧
                  (∀ d a, (d, a) ∈ cjp.paramRegs.zip (selectManyArgs cjp.params args) →
                    ∀ v, evalImpArg impEnv a = some v → st2.getReg d = v)) :=
                ExecSteps.trans hstepMv fun st1 hP1 _ _ => by
                obtain ⟨hpc1, hmem1, _, hpres1, hvals1⟩ := hP1
                refine ExecSteps.weaken (hJmp st1 (by rw [hpc1, hpc])) fun st2 hP2 => ?_
                obtain ⟨hpc2, hmem2, hregs2⟩ := hP2
                exact ⟨hpc2, hmem2.trans hmem1, fun r h7 hn => (hregs2 r).trans (hpres1 r h7 hn),
                  fun d a hm v hv => (hregs2 d).trans (hvals1 d a hm v hv)⟩
              refine ExecSteps.then_halt hstepAll fun st2 hP2 hsz2 hfr2 => ?_
              obtain ⟨hpc2, hmem2, hpres2, hvals2⟩ := hP2
              obtain ⟨hcapSelf0, hcapTail0⟩ := hcapExtract st hcap
              have hcapSelf2 : RegsAgree ijp.declEnv cjp.capturedMap st2 :=
                regsAgree_frame hcapSelf0 fun r hr => by
                  rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
                  exact hpres2 p.2 (hwfCap p hp) (fun hm => (hprSpec p.2 hm).2.1 hr)
              have hcapTail2 : JpCapturedAgree jpTail tailImp st2 := by
                have hrelTail : JpCompileRel prog jpTail tailImp tailSig := by
                  cases hlp : ijp.isLoop <;> simp only [hlp] at hjpRelNext
                  · exact hjpRelNext
                  · cases hjpRelNext with | cons _ _ _ _ _ _ _ _ _ _ _ _ _ hr => exact hr
                exact jpCapturedAgree_frame hcapTail0 fun r hr =>
                  hpres2 r (jpMapProtectedRegs_lt7 hrelTail r hr) (fun hm => (hprSpec r hm).2.2 hr)
              have hagree2 : RegsAgree env' ((manyParamIds cjp.params).zip cjp.paramRegs ++ cjp.capturedMap) st2 :=
                regsAgree_bind_many_and_cap hndP hbind hprLen hcapSelf2 hcapDisj hvals2
              have hcapNext : JpCapturedAgree (if ijp.isLoop then cjp :: jpTail else jpTail)
                  (if ijp.isLoop then ijp :: tailImp else tailImp) st2 := by
                cases ijp.isLoop
                · exact hcapTail2
                · exact ⟨hcapSelf2, hcapTail2⟩
              exact hJp st2 hpc2 (hfr2.trans hfr) (by omega) (hmem2.trans hmem) hagree2 hcapNext
    | ifCond cond lhs rhs thenB elseB =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨⟨_, _⟩, hckT⟩, hckF⟩ := hck
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hops : emitCmpOperands regMap lhs rhs with
      | error _ => simp [hops] at hcomp
      | ok t =>
        obtain ⟨pre, rL, src⟩ := t
        simp only [hops] at hcomp
        let pcElse := pc + slotsLen pre + 1
        cases heC : compileCode regMap jpMap none pcElse elseB with
        | error _ => simp [pcElse, heC] at hcomp
        | ok elseInsns =>
          simp only [pcElse, heC] at hcomp
          cases hoff : checkedInt16Off (slotsLen elseInsns : Int) with
          | error _ => simp [hoff] at hcomp
          | ok off =>
            simp only [hoff] at hcomp
            let pcThen := pcElse + slotsLen elseInsns
            cases htC : compileCode regMap jpMap fall pcThen thenB with
            | error _ => simp only [pcElse, pcThen, htC] at hcomp; cases hcomp
            | ok thenInsns =>
              simp only [pcElse, pcThen, htC, pure, Except.pure, Except.ok.injEq] at hcomp
              subst hcomp
              obtain ⟨hcodeRest1, hcodeThen⟩ := CodeAt.split_append hcode
              obtain ⟨hcodePJ, hcodeElse⟩ := CodeAt.split_append hcodeRest1
              have hslPJ : slotsLen (pre ++ [jccInsn cond rL off src]) = slotsLen pre + 1 := by
                rw [slotsLen_append, slotsLen_jccInsn]
              simp only [evalLcnfImp] at hev
              cases hlv : evalImpArg impEnv lhs <;> cases hrv : evalImpArg impEnv rhs <;>
                simp only [hlv, hrv] at hev
              · exact absurd hev.symm hnt
              · exact absurd hev.symm hnt
              · exact absurd hev.symm hnt
              · rename_i lv rv
                have hjcc := exec_cmpJcc (prog := prog) (cond := cond) hwf hops hlv hrv hoff
                have hframe : ∀ st st3 : VmState, RegsAgree impEnv regMap st →
                    JpCapturedAgree jpMap impJps st →
                    (∀ r, r.toNat < 7 → st3.getReg r = st.getReg r) →
                    RegsAgree impEnv regMap st3 ∧ JpCapturedAgree jpMap impJps st3 :=
                  fun st st3 hagree hcap hoth3 =>
                    ⟨regsAgree_frame hagree fun r hr => by
                      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩; exact hoth3 p.2 (hwf p hp),
                     jpCapturedAgree_frame hcap fun r hr =>
                      hoth3 r (jpMapProtectedRegs_lt7 hjpRel r hr)⟩
                cases hc : evalJcc64 cond lv rv with
                | false =>
                  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
                  have hce' : CodeAt prog pcElse elseInsns := by
                    simpa [pcElse, hslPJ, Nat.add_assoc] using hcodeElse
                  obtain ⟨kE, hkELe, hE⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                    pcElse elseB elseInsns res none hckF hwf hjpRel heC hce' hev hno hnt (FallOk.none_ _ _)
                  refine ⟨pre.length + 1 + kE, by steps_bound,
                    fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                  refine ExecSteps.then_halt (hjcc st hsz hagree (hpc ▸ hcodePJ))
                    fun st3 hP3 hsz3 hfr3 => ?_
                  obtain ⟨hpc3, hmem3, hoth3⟩ := hP3
                  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc3
                  obtain ⟨hag3, hcap3⟩ := hframe st st3 hagree hcap hoth3
                  exact hE st3 (by rw [hpc3, hpc]) (hfr3.trans hfr) (by omega) (hmem3.trans hmem)
                    hag3 hcap3
                | true =>
                  simp only [hc, ↓reduceIte] at hev
                  have hct' : CodeAt prog pcThen thenInsns := by
                    rw [show pcThen = pc + slotsLen (pre ++ [jccInsn cond rL off src] ++ elseInsns) by
                      simp only [pcThen, pcElse, slotsLen_append, slotsLen_jccInsn]; omega]
                    exact hcodeThen
                  obtain ⟨kT, hkTLe, hT⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                    pcThen thenB thenInsns res fall hckT hwf hjpRel htC hct' hev hno hnt
                      (FallOk.of_eq hfall (by simp only [pcThen, pcElse, slotsLen_append, slotsLen_jccInsn]; omega))
                  refine ⟨pre.length + 1 + kT, by steps_bound,
                    fun st hpc hfr hsz hmem hagree hcap => ?_⟩
                  refine ExecSteps.then_halt (hjcc st hsz hagree (hpc ▸ hcodePJ))
                    fun st3 hP3 hsz3 hfr3 => ?_
                  obtain ⟨hpc3, hmem3, hoth3⟩ := hP3
                  simp only [hc, ↓reduceIte] at hpc3
                  obtain ⟨hag3, hcap3⟩ := hframe st st3 hagree hcap hoth3
                  exact hT st3 (by rw [hpc3, hpc]) (hfr3.trans hfr) (by omega) (hmem3.trans hmem)
                    hag3 hcap3
    | casesTag scrut arms defArm =>
      simp only [checkQttLinearCode, Bool.and_eq_true] at hck
      obtain ⟨⟨_, hckArms⟩, hckDef⟩ := hck
      simp only [compileCode, bind, Except.bind] at hcomp
      cases hs : emitLoadArg 8 regMap scrut with
      | error _ => simp only [hs] at hcomp; cases hcomp
      | ok sInsns =>
        simp only [hs] at hcomp
        let pc0 := pc + slotsLen sInsns
        cases hdefC : compileCode regMap jpMap none (pc0 + casesHeaderSlots arms) defArm with
        | error _ => simp only [pc0, hdefC] at hcomp; cases hcomp
        | ok defInsns =>
          simp only [pc0, hdefC] at hcomp
          cases haC : compileCasesArms regMap jpMap pc0 defInsns arms with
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
                  compileCasesArms regMap jpMap pcA defInsns as = .ok aInsns →
                  CodeAt prog pcA aInsns →
                  (match as.find? (fun p => p.1 == tagVal) with
                   | some (_, armCode) => evalLcnfImp f impEnv impJps mem armCode
                   | none => evalLcnfImp f impEnv impJps mem defArm) = res →
                  ∃ stepsA : Nat, stepsA ≤ casesHeaderSlots as + f * prog.numSlots ∧ ∀ st1,
                    st1.pc = pcA → st1.frames = #[] → 11 ≤ st1.regs.size → st1.mem = mem →
                    st1.getReg 8 = tagVal →
                    RegsAgree impEnv regMap st1 → JpCapturedAgree jpMap impJps st1 →
                    ReachesHalt prog stepsA st1 (outcomeExitCode res) (OutcomeMatch res (outcomeExitCode res)) := by
                intro as
                induction as with
                | nil =>
                  intro pcA aInsns hpcDef _ hac hca heva
                  simp only [compileCasesArms, pure, Except.pure, Except.ok.injEq] at hac
                  subst hac
                  simp only [casesHeaderSlots, Nat.add_zero] at hpcDef
                  simp only [List.find?_nil] at heva
                  obtain ⟨kD, hkDLe, hD⟩ := ih manyVars liveTok jpSigs impEnv impJps mem regMap jpMap
                    pcA defArm defInsns res none hckDef hwf hjpRel (hpcDef ▸ hdefC) hca heva hno hnt (FallOk.none_ _ _)
                  exact ⟨kD, by simp only [casesHeaderSlots]; omega, fun st1 hpc1 hfr1 hsz1 hmem1 _ hagree1 hcap1 =>
                    hD st1 hpc1 hfr1 hsz1 hmem1 hagree1 hcap1⟩
                | cons arm rest ihr =>
                  intro pcA aInsns hpcDef hcka hac hca heva
                  obtain ⟨armTag, armCode⟩ := arm
                  simp only [checkQttLinearArms, Bool.and_eq_true] at hcka
                  simp only [compileCasesArms, bind, Except.bind] at hac
                  let pcAfterJcc := pcA + casesArmHeaderSlots armTag
                  cases hrestC : compileCasesArms regMap jpMap pcAfterJcc defInsns rest with
                  | error _ => simp only [pcAfterJcc, hrestC] at hac; cases hac
                  | ok restInsns =>
                    simp only [pcAfterJcc, hrestC] at hac
                    cases hoff : checkedInt16Off (slotsLen restInsns : Int) with
                    | error _ => simp only [hoff] at hac; cases hac
                    | ok off =>
                      simp only [hoff] at hac
                      let pcArm := pcAfterJcc + slotsLen restInsns
                      cases harmC : compileCode regMap jpMap none pcArm armCode with
                      | error _ => simp only [pcAfterJcc, pcArm, harmC] at hac; cases hac
                      | ok armInsns =>
                        simp only [pcAfterJcc, pcArm, harmC, pure, Except.pure, Except.ok.injEq] at hac
                        subst hac
                        obtain ⟨hca1, hcodeArm⟩ := CodeAt.split_append hca
                        obtain ⟨hcodeBranch, hcodeRest⟩ := CodeAt.split_append hca1
                        obtain ⟨kBr, hkBrLe, hBr⟩ := exec_emitCasesArmBranch (tagVal := tagVal) hoff hcodeBranch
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
                            pcArm armCode armInsns res none hcka.1 hwf hjpRel harmC hcaArm' heva hno hnt (FallOk.none_ _ _)
                          refine ⟨kBr + kArm, by simp only [casesHeaderSlots]; omega, fun st1 hpc1 hfr1 hsz1 hmem1 hr8 hagree1 hcap1 => ?_⟩
                          refine ExecSteps.then_halt (hBr st1 hpc1 hsz1 hr8) fun st3 hP3 hsz3 hfr3 => ?_
                          obtain ⟨hpc3, hmem3, _, hoth3⟩ := hP3
                          simp only [htagEq, ↓reduceIte] at hpc3
                          exact hArm st3 hpc3 (hfr3.trans hfr1) (by omega) (hmem3.trans hmem1)
                            (regsAgree_frame hagree1 fun r hr => by
                              rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
                              exact hoth3 p.2 (hwf p hp))
                            (jpCapturedAgree_frame hcap1 fun r hr =>
                              hoth3 r (jpMapProtectedRegs_lt7 hjpRel r hr))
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
                          refine ⟨kBr + kRest, by simp only [casesHeaderSlots]; omega, fun st1 hpc1 hfr1 hsz1 hmem1 hr8 hagree1 hcap1 => ?_⟩
                          refine ExecSteps.then_halt (hBr st1 hpc1 hsz1 hr8) fun st3 hP3 hsz3 hfr3 => ?_
                          obtain ⟨hpc3, hmem3, hr8_3, hoth3⟩ := hP3
                          simp only [htagNe, Bool.false_eq_true, ↓reduceIte] at hpc3
                          exact hRest st3 hpc3 (hfr3.trans hfr1) (by omega) (hmem3.trans hmem1) hr8_3
                            (regsAgree_frame hagree1 fun r hr => by
                              rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
                              exact hoth3 p.2 (hwf p hp))
                            (jpCapturedAgree_frame hcap1 fun r hr =>
                              hoth3 r (jpMapProtectedRegs_lt7 hjpRel r hr))
              obtain ⟨kArms, hkArmsLe, hArms⟩ := harmsExec arms pc0 armsInsns rfl hckArms haC hcodeArms hev
              have hhead := casesHeaderSlots_le_compileCasesArms arms pc0 armsInsns haC
              have hplace := hcode.2.2.2.1
              rw [slotsLen_append] at hplace
              have hsLen := length_le_slotsLen sInsns
              refine ⟨sInsns.length + kArms, by rw [Nat.succ_mul]; omega, fun st hpc hfr hsz hmem hagree hcap => ?_⟩
              have hstepS := exec_emitLoadArg hagree htag hs (hpc ▸ hcodeS) (by simp; omega)
              refine ExecSteps.then_halt hstepS fun st1 hP1 hsz1 hfr1 => ?_
              obtain ⟨hpc1, hmem1, hr8, hoth1⟩ := hP1
              exact hArms st1 (by omega) (hfr1.trans hfr) (by omega) (hmem1.trans hmem) hr8
                (regsAgree_frame hagree fun r hr => by
                  rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
                  have := hwf p hp; exact hoth1 p.2 (fun h => by rw [h] at this; simp at this))
                (jpCapturedAgree_frame hcap fun r hr =>
                  hoth1 r (fun h => by have := jpMapProtectedRegs_lt7 hjpRel r hr; rw [h] at this; simp at this))
    | abortWith errCode tok =>
      simp only [compileCode, pure, Except.pure, Except.ok.injEq] at hcomp
      subst hcomp
      simp only [evalLcnfImp] at hev; subst hev
      refine ⟨1 + 1, by steps_bound, fun st hpc hfr hsz hmem _ _ => ?_⟩
      have hab := exec_abortSeq hcode st hpc hfr hsz hmem
      exact fun fuel hf hcu => by
        obtain ⟨st', hrun, hr0, hm'⟩ := hab fuel hf hcu
        exact ⟨st', hrun, rfl, hr0, hm'⟩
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
          refine ⟨rInsns.length + 1, by steps_bound, fun st hpc hfr hsz hmem hagree _ => ?_⟩
          have hstepR := exec_emitLoadArg hagree hv hr (hpc ▸ hcodeR) (by simp; omega)
          refine ExecSteps.then_halt hstepR fun st1 hP1 _ hfr1 => ?_
          obtain ⟨hpc1, hmem1, hr0_1, _⟩ := hP1
          have hce1 : CodeAt prog st1.pc [.exit] := by rw [hpc1, hpc]; exact hcodeExit
          obtain ⟨_, hpcE, hinsnE⟩ := CodeAt.singleton hce1
          refine ReachesHalt.step1 fun hcu => ?_
          have hs := stepInsn_at hcu hpcE hinsnE
          have hfr0 : st1.frames.size = 0 := by rw [hfr1, hfr]; rfl
          simp only [hfr0, Nat.lt_irrefl, ↓reduceIte] at hs
          exact ⟨{ st1 with cu := st1.cu - 1 }, hs, rfl, hr0_1, hmem1.trans hmem⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileCode_sound

/-! ### 9. Top-Level Universal Compiler & Pipeline Theorems -/

private theorem initParamRegMapAux_wf :
    ∀ (base : Nat) (ids : List Nat),
      base + ids.length ≤ 7 → RegMapWf (initParamRegMapAux base ids)
  | _, [], _ => fun _ h => by cases h
  | base, id :: rest, hle => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only
      rw [uint8_ofNat_toNat_lt (by simp at hle; omega)]
      simp at hle; omega
    · exact initParamRegMapAux_wf (base + 1) rest (by simp at hle; omega) p hp'

private theorem initImpFunEnvAux_agree_params :
    ∀ (ps : List LcnfParam) (argVals : List UInt64) (b : ImpEnv) (base : Nat)
      (st0 : VmState) (impEnv : ImpEnv),
      noDupNat (ps.map (·.id)) = true →
      base + (manyParamIds ps).length ≤ 7 →
      initImpFunEnvAux b ps argVals = some impEnv →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (base + i)) = argVals[i]) →
      RegsAgree impEnv (initParamRegMapAux base (manyParamIds ps)) st0 := by
  intro ps
  induction ps with
  | nil =>
    intro argVals _ _ _ _ _ _ _ _ id r hlu
    simp [manyParamIds, manyParams, initParamRegMapAux, regMapLookup] at hlu
  | cons p rest ih =>
    intro argVals b base st0 impEnv hnd hle hinit hregs
    simp only [List.map_cons] at hnd
    obtain ⟨hpNotRest, hndRest⟩ := not_mem_of_noDupNat_cons hnd
    cases hq : p.qty with
    | zero | one =>
      simp only [initImpFunEnvAux, hq] at hinit
      simpa [manyParamIds, manyParams, List.filter_cons, hq] using
        ih argVals b base st0 impEnv hndRest (by simpa [manyParamIds, manyParams, List.filter_cons, hq] using hle)
          hinit hregs
    | many =>
      cases argVals with
      | nil => simp [initImpFunEnvAux, hq] at hinit
      | cons v vs =>
        simp only [initImpFunEnvAux, hq] at hinit
        have hpres : ∀ (env0 : ImpEnv) (us : List UInt64),
            initImpFunEnvAux env0 rest us = some impEnv →
            ∀ id, id ∉ manyParamIds rest → impEnv id = env0 id := by
          clear ih hregs hle hpNotRest hndRest hnd hinit
          induction rest with
          | nil =>
            intro env0 us hinit0 id _
            cases us with
            | nil => simp [initImpFunEnvAux] at hinit0; subst hinit0; rfl
            | cons _ _ => simp [initImpFunEnvAux] at hinit0
          | cons q qs ihq =>
            intro env0 us hinit0 id hid
            cases hqq : q.qty with
            | zero | one =>
              simp only [initImpFunEnvAux, hqq] at hinit0
              exact ihq env0 us hinit0 id (by simpa [manyParamIds, manyParams, List.filter_cons, hqq] using hid)
            | many =>
              cases us with
              | nil => simp [initImpFunEnvAux, hqq] at hinit0
              | cons u us' =>
                simp only [initImpFunEnvAux, hqq] at hinit0
                simp only [manyParamIds, manyParams, List.filter_cons, hqq, beq_self_eq_true,
                  ↓reduceIte, List.map_cons, List.mem_cons, not_or] at hid
                rw [ihq (env0.set q.id u) us' hinit0 id hid.2, ImpEnv.set_ne _ _ _ _ hid.1]
        have hregs' : ∀ i (hi : i < vs.length), st0.getReg (UInt8.ofNat (base + 1 + i)) = vs[i] := by
          intro i hi
          have h := hregs (i + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
        have hsub := ih vs (b.set p.id v) (base + 1) st0 impEnv hndRest
          (by simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true, ↓reduceIte,
                List.map_cons, List.length_cons, List.length_map] at hle ⊢; omega) hinit hregs'
        intro id r hlu
        simp only [manyParamIds, manyParams, List.filter_cons, hq, beq_self_eq_true, ↓reduceIte,
          List.map_cons, initParamRegMapAux, regMapLookup, List.find?] at hlu
        cases hidEq : (p.id == id) with
        | true =>
          have hidP : p.id = id := beq_iff_eq.mp hidEq
          subst hidP
          simp only [hidEq, Option.map_some, Option.some.injEq] at hlu
          subst hlu
          have hpNotManyRest : p.id ∉ manyParamIds rest := fun hm => by
            obtain ⟨q, hqM, _, hqid⟩ := mem_manyParamIds_iff.mp hm
            exact hpNotRest (List.mem_map.mpr ⟨q, hqM, hqid⟩)
          have hr0 := hregs 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at hr0
          exact ⟨v, by rw [hpres (b.set p.id v) vs hinit p.id hpNotManyRest]; simp, hr0⟩
        | false =>
          simp only [hidEq] at hlu
          exact hsub id r hlu

/-- The compiler theorem. If `compileLcnfToSbpf prog = .ok sbpfProg` and
    `evalLcnfFunWithGhost fuel prog argVals mem0 zeroEnv` ends in `res` (`.ok`, `.abort` or
    `.trap`), there is a step count `steps ≤ fuel * sbpfProg.numSlots` such that from every
    state at the entry with no call frames, at least 11 registers, memory `mem0`, the arguments
    in `r1, r2, ...` and at least `steps` compute units, `runFuel` with at least `steps` fuel
    halts with `outcomeExitCode res` in a state `OutcomeMatch` relates to `res`. Each
    evaluation step of the source runs at most `sbpfProg.numSlots` instructions, which is
    where the bound comes from. -/
theorem compileLcnfToSbpf_sound_outcome
    (prog : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf prog = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome)
    (heval : evalLcnfFunWithGhost fuel prog argVals mem0 zeroEnv = res)
    (hno : res ≠ .outOfFuel) (hnt : res ≠ .typeError) :
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt (outcomeExitCode res) st' ∧
        OutcomeMatch res (outcomeExitCode res) st' := by
  unfold compileLcnfToSbpf at hcomp
  cases hck : checkQttLinearFun prog with
  | false => simp [hck, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hcomp
  | true =>
    simp only [hck, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hcomp
    by_cases hlen : (manyParamIds prog.params).length > 6
    · simp [hlen, throw, throwThe, MonadExceptOf.throw] at hcomp
    · simp only [hlen, ↓reduceIte] at hcomp
      have hmLe6 : (manyParamIds prog.params).length ≤ 6 := by omega
      cases hcBody : compileCode (initParamRegMapAux 1 (manyParamIds prog.params)) [] none 0 prog.body with
      | error _ => simp [hcBody] at hcomp
      | ok insns =>
        simp only [hcBody] at hcomp
        by_cases hszP : slotsLen insns > 32767
        · simp [hszP, throw, throwThe, MonadExceptOf.throw] at hcomp
        · simp only [hszP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcomp
          subst hcomp
          -- Step 1: Collapse functional `evalLcnfFunWithGhost` to in-place `evalLcnfImpFun` via `checkLinearToken_fun_sound`!
          rw [checkLinearToken_fun_sound prog hck fuel argVals mem0 zeroEnv] at heval
          unfold evalLcnfImpFun initImpFunEnv at heval
          cases hinit : initImpFunEnvAux ImpEnv.empty prog.params argVals with
          | none => simp [hinit] at heval; exact absurd heval.symm hnt
          | some impEnv =>
            simp only [hinit] at heval
            -- Extract `noDupNat` & `checkQttLinearCode` from `hck`
            unfold checkQttLinearFun at hck
            cases hnd : noDupNat (prog.params.map (·.id)) with
            | false => simp [hnd] at hck
            | true =>
              simp only [hnd, ↓reduceIte] at hck
              cases huniq : uniqueOneParamId? prog.params with
              | none => simp [huniq] at hck
              | some tokId =>
                simp only [huniq] at hck
                -- Step 2: Apply universal `compileCode_sound`!
                have hwf0 : RegMapWf (initParamRegMapAux 1 (manyParamIds prog.params)) :=
                  initParamRegMapAux_wf 1 (manyParamIds prog.params) (by omega)
                obtain ⟨steps, hstepsLe, hRun⟩ := compileCode_sound (buildVerifiedProgram insns)
                  fuel (manyParamIds prog.params) tokId [] impEnv [] mem0
                  (initParamRegMapAux 1 (manyParamIds prog.params)) [] 0 prog.body insns res none
                  hck hwf0 .nil hcBody (CodeAt.of_build insns) heval hno hnt (FallOk.none_ _ _)
                refine ⟨steps, hstepsLe, fun sbpfFuel st0 hfuel hcu hpc hfr hsz hmem hargs => ?_⟩
                have hagree0 : RegsAgree impEnv (initParamRegMapAux 1 (manyParamIds prog.params)) st0 :=
                  initImpFunEnvAux_agree_params prog.params argVals ImpEnv.empty 1 st0 impEnv
                    hnd (by omega) hinit hargs
                exact hRun st0 hpc hfr hsz hmem hagree0 trivial sbpfFuel hfuel hcu

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_sound_outcome

/-- `compileLcnfToSbpf_sound_outcome` for a source run that returns `retVal` with memory
    `mem'`: the compiled run exits `.ok` with `r0 = retVal` and memory `mem'`. -/
theorem compileLcnfToSbpf_sound
    (prog : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf prog = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (retVal : UInt64) (mem' : GuestMem)
    (heval : evalLcnfFun fuel prog argVals mem0 = .ok retVal mem') :
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt .ok st' ∧
        st'.getReg 0 = retVal ∧
        st'.mem = mem' := by
  obtain ⟨steps, hstepsLe, hRun⟩ := compileLcnfToSbpf_sound_outcome prog sbpfProg hcomp fuel argVals mem0
    (fun _ => some .erased) (.ok retVal mem') heval (by intro h; cases h) (by intro h; cases h)
  refine ⟨steps, hstepsLe, fun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs => ?_⟩
  obtain ⟨st', hhalt, _, hr0, hm'⟩ := hRun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs
  exact ⟨st', hhalt, hr0, hm'⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_sound

/-- `compileLcnfToSbpf_sound_outcome` for a source run that aborts with `errCode` and memory
    `mem'`: the compiled run exits `.ok` with `r0 = errCode` and memory `mem'`. -/
theorem compileLcnfToSbpf_abort_sound
    (prog : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf prog = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (errCode : UInt64) (mem' : GuestMem)
    (heval : evalLcnfFun fuel prog argVals mem0 = .abort errCode mem') :
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt .ok st' ∧
        st'.getReg 0 = errCode ∧
        st'.mem = mem' := by
  obtain ⟨steps, hstepsLe, hRun⟩ := compileLcnfToSbpf_sound_outcome prog sbpfProg hcomp fuel argVals mem0
    (fun _ => some .erased) (.abort errCode mem') heval (by intro h; cases h) (by intro h; cases h)
  refine ⟨steps, hstepsLe, fun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs => ?_⟩
  obtain ⟨st', hhalt, _, hr0, hm'⟩ := hRun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs
  exact ⟨st', hhalt, hr0, hm'⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_abort_sound

/-- `compileLcnfToSbpf_sound_outcome` for a source run that traps with `tc`: the compiled run
    halts with `tc`. -/
theorem compileLcnfToSbpf_trap_sound
    (prog : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf prog = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (tc : ExitCode)
    (heval : evalLcnfFun fuel prog argVals mem0 = .trap tc) :
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ st0.cu.toInt →
      st0.pc = sbpfProg.entryPc →
      st0.frames = #[] →
      11 ≤ st0.regs.size →
      st0.mem = mem0 →
      (∀ i (hi : i < argVals.length), st0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      ∃ st' : VmState,
        Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt tc st' := by
  obtain ⟨steps, hstepsLe, hRun⟩ := compileLcnfToSbpf_sound_outcome prog sbpfProg hcomp fuel argVals mem0
    (fun _ => some .erased) (.trap tc) heval (by intro h; cases h) (by intro h; cases h)
  refine ⟨steps, hstepsLe, fun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs => ?_⟩
  obtain ⟨st', hhalt, _⟩ := hRun sbpfFuel st0 hf hcu hpc hfr hsz hmem hargs
  exact ⟨st', hhalt⟩

#trjitt_verify_axioms Trjitt.Lcnf.compileLcnfToSbpf_trap_sound


end Trjitt.Lcnf
