import Trjitt.Lcnf.LowerToSbpf.Exec

/-!
# The code of one binding, load, store or branch

For each emitter of `LowerToSbpf.Compile` that computes something, what running its code does:
`exec_condJcc` for branches, `exec_placeLet` for bindings, `exec_placeLoad` and `exec_emitStore` for
memory, `exec_casesBranch` for the arms of a tag dispatch.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf

attribute [local simp] reg0_toNat reg8_toNat reg9_toNat reg10_toNat

/-! ### Branches -/

private theorem beq_flip (a b : UInt64) : (b == a) = (a == b) := by
  by_cases h : a = b
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem evalJcc64_flip (c : JmpCond) (a b : UInt64) :
    evalJcc64 (flipCond c) b a = evalJcc64 c a b := by
  cases c with
  | eq => exact beq_flip a b
  | ne => exact congrArg not (beq_flip a b)
  | set => simp only [flipCond, evalJcc64]; rw [UInt64.and_comm]
  | _ => rfl

theorem evalPrimOp_flip {op op' : LcnfPrimOp} (h : flipOp? op = some op') (a b : UInt64) :
    evalPrimOp op' b a = evalPrimOp op a b := by
  have hcmp : ∀ {o o' : LcnfPrimOp} {c : JmpCond}, primOpToCmp? o = some c →
      primOpToCmp? o' = some (flipCond c) → evalPrimOp o' b a = evalPrimOp o a b := fun h1 h2 => by
    rw [evalPrimOp_eq_cmp h1, evalPrimOp_eq_cmp h2, evalJcc64_flip]
  have halu : ∀ {o : LcnfPrimOp} {w : AluWidth} {aop : AluOp}, primOpAlu? o = some (w, aop) →
      aluCommutes aop = true → evalPrimOp o b a = evalPrimOp o a b := fun h1 h2 => by
    rw [evalPrimOp_eq_aluWidth h1, evalPrimOp_eq_aluWidth h1, AluWidth.eval_comm h2]
  cases op <;> simp only [flipOp?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first
    | exact halu rfl rfl
    | exact hcmp rfl rfl

theorem argImm?_val {a : LcnfArg} {i : Int32} {impEnv : ImpEnv} {v : UInt64}
    (h : argImm? a = some i) (hv : evalImpArg impEnv a = some v) : sext32To64 i = v := by
  cases a with
  | litU64 u =>
    simp only [evalImpArg, Option.some.injEq] at hv
    subst hv
    exact imm32?_val h
  | var _ => cases h
  | erased => cases h

section
variable {prog : VerifiedProgram} {k : Nat} {impEnv : ImpEnv} {regMap : RegMap}

/-- The operand code of a compare leaves the left operand in `rL`, makes the right operand read as
    `rv`, and changes only scratch registers. -/
theorem exec_emitCmpOperands {lhs rhs : LcnfArg} {pre : List Insn} {rL : Reg} {src : CmpSrc}
    {lv rv : UInt64} (hwf : RegMapWf k regMap)
    (hemit : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src))
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhs = some rv)
    (st : VmState) (hr : Ready k st) (hagree : RegsAgree impEnv regMap st)
    (hcode : CodeAt prog st.pc pre) :
    ExecSteps prog pre.length st (fun st' =>
      st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧
      st'.getReg rL = lv ∧ src.val st' = rv ∧
      ∀ r : Reg, r ≠ 8 → r ≠ 9 → st'.getReg r = st.getReg r) := by
  simp only [emitCmpOperands, bind, Except.bind] at hemit
  cases hL : argReg 8 regMap lhs with
  | error _ => simp [hL] at hemit
  | ok p =>
    obtain ⟨lPre, rL'⟩ := p
    simp only [hL] at hemit
    cases hI : argImm? rhs with
    | some i =>
      simp only [hI, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl, rfl⟩ := hemit
      refine ExecSteps.weaken (exec_argReg hr hwf hagree hlv hL hcode (by decide)) fun st1 hP1 => ?_
      exact ⟨hP1.1, hP1.2.1, hP1.2.2.1, argImm?_val hI hrv, fun r h8 _ => hP1.2.2.2 r h8⟩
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
        refine ExecSteps.trans (exec_argReg hr hwf hagree hlv hL hcL (by decide))
          fun st1 hP1 hsz1 _ => ?_
        obtain ⟨hpc1, hmem1, hrL1, hoth1⟩ := hP1
        have hk1 : Kept k [] st st1 := Kept.of_scratch hmem1 fun r h8 _ => hoth1 r h8
        refine ExecSteps.weaken (exec_argReg (hk1.ready hsz1 hr) hwf
          (hagree.kept hwf hk1 fun _ _ => List.not_mem_nil) hrv hR (by rw [hpc1]; exact hcR)
          (by decide)) fun st2 hP2 => ?_
        obtain ⟨hpc2, hmem2, hrR2, hoth2⟩ := hP2
        have hrL9 : rL' ≠ 9 := by
          rcases argReg_reg hwf hL with h | ⟨h, _⟩
          · subst h; decide
          · intro h9; subst h9; simp at h
        exact ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc], hmem2.trans hmem1,
          (hoth2 rL' hrL9).trans hrL1, hrR2, fun r h8 h9 => (hoth2 r h9).trans (hoth1 r h8)⟩

/-- The operand code of a compare and its conditional jump (`off` the checked encoding of `skip`)
    go `skip` slots past the jump when `lv cond rv` holds and to the slot after it otherwise. -/
theorem exec_cmpJcc {cond : JmpCond} {lhs rhs : LcnfArg} {pre : List Insn} {rL : Reg}
    {src : CmpSrc} {lv rv : UInt64} {off : Int16} {skip : Nat}
    (hwf : RegMapWf k regMap) (hemit : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src))
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhs = some rv)
    (hoff : checkedInt16Off (skip : Int) = .ok off)
    (st : VmState) (hr : Ready k st) (hagree : RegsAgree impEnv regMap st)
    (hcode : CodeAt prog st.pc (pre ++ [jccInsn cond rL off src])) :
    ExecSteps prog (pre.length + 1) st (fun st' =>
      st'.pc = (if evalJcc64 cond lv rv then st.pc + slotsLen pre + 1 + skip
                else st.pc + slotsLen pre + 1) ∧
      st'.mem = st.mem ∧ ∀ r : Reg, r ≠ 8 → r ≠ 9 → st'.getReg r = st.getReg r) := by
  obtain ⟨hcP, hcJ⟩ := CodeAt.split_append hcode
  refine ExecSteps.trans (exec_emitCmpOperands hwf hemit hlv hrv st hr hagree hcP)
    fun st1 hP1 _ _ => ?_
  obtain ⟨hpc1, hmem1, hrL1, hsrc1, hoth1⟩ := hP1
  refine ExecSteps.weaken (exec_jccInsn (by rw [hpc1]; exact hcJ) hoff) fun st2 hP2 => ?_
  obtain ⟨hpc2, hmem2, hoth2⟩ := hP2
  refine ⟨?_, hmem2.trans hmem1, fun r h8 h9 => (hoth2 r).trans (hoth1 r h8 h9)⟩
  rw [hpc2, hrL1, hsrc1, hpc1]

/-- The branch of a guard or a conditional: `emitCond` and its jump. -/
theorem exec_condJcc {cond cond' : JmpCond} {lhs rhs : LcnfArg} {pre : List Insn} {rL : Reg}
    {src : CmpSrc} {lv rv : UInt64} {off : Int16} {skip : Nat}
    (hwf : RegMapWf k regMap) (hemit : emitCond regMap cond lhs rhs = .ok (pre, cond', rL, src))
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhs = some rv)
    (hoff : checkedInt16Off (skip : Int) = .ok off)
    (st : VmState) (hr : Ready k st) (hagree : RegsAgree impEnv regMap st)
    (hcode : CodeAt prog st.pc (pre ++ [jccInsn cond' rL off src])) :
    ExecSteps prog (pre.length + 1) st (fun st' =>
      st'.pc = (if evalJcc64 cond lv rv then st.pc + slotsLen pre + 1 + skip
                else st.pc + slotsLen pre + 1) ∧ Kept k [] st st') := by
  simp only [emitCond, bind, Except.bind] at hemit
  split at hemit
  · cases hc : emitCmpOperands regMap rhs lhs with
    | error _ => simp [hc] at hemit
    | ok t =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hemit
      refine ExecSteps.weaken (exec_cmpJcc hwf hc hrv hlv hoff st hr hagree hcode) fun st' hP => ?_
      rw [evalJcc64_flip] at hP
      exact ⟨hP.1, Kept.of_scratch hP.2.1 hP.2.2⟩
  · cases hc : emitCmpOperands regMap lhs rhs with
    | error _ => simp [hc] at hemit
    | ok t =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hemit
      exact ExecSteps.weaken (exec_cmpJcc hwf hc hlv hrv hoff st hr hagree hcode) fun st' hP =>
        ⟨hP.1, Kept.of_scratch hP.2.1 hP.2.2⟩

/-- The branch of one `casesTag` arm on the tag in `rS`. -/
theorem exec_casesBranch {rS : Reg} {pcA skip : Nat} {armTag tagVal : UInt64} {off : Int16}
    (h9 : rS ≠ 9) (hoff : checkedInt16Off (skip : Int) = .ok off)
    (hcode : CodeAt prog pcA (emitCasesArmBranch rS armTag off)) :
    ∃ n : Nat, n ≤ casesArmHeaderSlots armTag ∧ ∀ st1,
      st1.pc = pcA → 11 ≤ st1.regs.size → st1.getReg rS = tagVal →
      ExecSteps prog n st1 (fun st3 =>
        st3.pc = (if tagVal == armTag then pcA + casesArmHeaderSlots armTag + skip
                  else pcA + casesArmHeaderSlots armTag) ∧
        Kept k [] st1 st3 ∧ st3.getReg rS = tagVal) := by
  unfold emitCasesArmBranch at hcode
  unfold casesArmHeaderSlots
  dsimp only at hcode ⊢
  by_cases hfit : (sext32To64 (Int32.ofUInt32 armTag.toUInt32) == armTag) = true
  · have hsext := beq_iff_eq.mp hfit
    simp only [hfit, ↓reduceIte] at hcode ⊢
    refine ⟨1, Nat.le_refl _, fun st1 hpc1 _ hrS => ?_⟩
    refine ExecSteps.weaken (exec_jccInsn (src := .imm _) (hpc1 ▸ hcode) hoff) fun st3 hP => ?_
    obtain ⟨h1, h2, h3⟩ := hP
    refine ⟨?_, Kept.of_scratch h2 fun r _ _ => h3 r, (h3 rS).trans hrS⟩
    rw [h1, hrS, hpc1]
    simp only [CmpSrc.val, hsext, evalJcc64]
  · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    refine ⟨1 + 1, by decide, fun st1 hpc1 hsz1 hrS => ?_⟩
    obtain ⟨hc1, hc2⟩ := CodeAt.split_append (a := [.lddw 9 armTag])
      (b := [.jcc64Reg .eq rS 9 off]) hcode
    obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton (hpc1 ▸ hc1)
    have hstep : ExecSteps prog 1 st1 (fun st2 => st2.pc = st1.pc + 2 ∧ st2.mem = st1.mem ∧
        st2.getReg 9 = armTag ∧ ∀ r, r ≠ 9 → st2.getReg r = st1.getReg r) :=
      ExecSteps.step_setReg hpc hinsn (by simp; omega) fun hcu => by
        rw [stepInsn_at hcu hpc hinsn]; rfl
    refine ExecSteps.trans hstep fun st2 hP2 _ _ => ?_
    obtain ⟨hpc2, hm2, h92, ho2⟩ := hP2
    refine ExecSteps.weaken (exec_jccInsn (src := .reg 9) (by rw [hpc2, hpc1]; exact hc2) hoff)
      fun st3 hP => ?_
    obtain ⟨h1, h2, h3⟩ := hP
    refine ⟨?_, Kept.of_scratch (h2.trans hm2) fun r _ h => (h3 r).trans (ho2 r h),
      (h3 rS).trans ((ho2 rS h9).trans hrS)⟩
    rw [h1, ho2 rS h9, hrS, hpc2, hpc1]
    simp only [CmpSrc.val, h92, evalJcc64]

/-! ### Arithmetic -/

private theorem ofUInt32_sext (u : UInt32) : (sext32To64 (Int32.ofUInt32 u)).toUInt32 = u := by
  apply UInt32.toBitVec_inj.mp
  have h : (sext32To64 (Int32.ofUInt32 u)).toBitVec = u.toBitVec.signExtend 64 := by
    unfold sext32To64
    apply BitVec.eq_of_toInt_eq
    show (Int64.ofInt (Int32.ofUInt32 u).toInt).toInt = _
    rw [Int64.toInt_ofInt]
    have h1 : (Int32.ofUInt32 u).toInt = u.toBitVec.toInt := rfl
    have h2 := u.toBitVec.toInt_lt
    have h3 := u.toBitVec.le_toInt
    rw [h1, BitVec.toInt_signExtend_of_le (by decide)]
    exact Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)
  rw [UInt64.toBitVec_toUInt32, h]
  ext i hi
  simp [BitVec.getElem_signExtend, BitVec.getLsbD_signExtend, hi]
  exact fun _ => by omega

private theorem arsh32_congr (a : UInt64) {x y : UInt64} (h : x.toUInt32 = y.toUInt32) :
    arsh32 a x = arsh32 a y := by
  have h1 : x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32 := by simpa using congrArg UInt32.toNat h
  have h2 : x &&& 31 = y &&& 31 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_and]
    show x.toNat &&& (2 ^ 5 - 1) = y.toNat &&& (2 ^ 5 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold arsh32
  rw [h2]

theorem aluImm?_sound {op : LcnfPrimOp} {v : UInt64} {w : AluWidth} {aop : AluOp} {i : Int32}
    (h : aluImm? op v = some (w, aop, i)) (a : UInt64) :
    ∃ r, w.evalImm aop a i = some r ∧ evalPrimOp op a v = some r := by
  unfold aluImm? at h
  dsimp only at h
  have h32 := ofUInt32_sext v.toUInt32
  cases op <;> simp only [reduceCtorEq] at h <;> split at h <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (rename_i hc; obtain ⟨rfl, rfl, rfl⟩ := h) <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc) <;>
    simp [AluWidth.evalImm, evalAlu64, evalAlu32, evalPrimOp, arsh32_congr a h32, h32, hc,
      Version.swapSubImm, Version.enablePqr]

/-- The code of `emitAluOp` is a prefix that puts operands with the result `lv op rv` in two
    registers `x` and `s`, the instruction `x := x op s`, and either nothing (`x = d`) or
    `mov d, r8` (`x = r8`). -/
private theorem emitAluOp_shape {d : Reg} {w : AluWidth} {aop : AluOp}
    {lhs rhsArg : LcnfArg} {insns : List Insn} {lv rv : UInt64}
    (hwf : RegMapWf k regMap) (hd : d.toNat < 9)
    (hemit : emitAluOp regMap d w aop lhs rhsArg = .ok insns)
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhsArg = some rv) :
    ∃ (pre : List Insn) (x s : Reg) (post : List Insn),
      insns = pre ++ [w.insn aop x s] ++ post ∧
      ((post = [] ∧ x = d) ∨ (post = [.alu64Reg .mov d 8] ∧ x = 8)) ∧
      ∀ st, Ready k st → RegsAgree impEnv regMap st → CodeAt prog st.pc pre →
        ExecSteps prog pre.length st (fun st' =>
          st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧
          w.eval aop (st'.getReg x) (st'.getReg s) = w.eval aop lv rv ∧
          ∀ r : Reg, r ≠ 8 → r ≠ 9 → r ≠ d → st'.getReg r = st.getReg r) := by
  have hd9 : d ≠ 9 := fun h => by subst h; simp at hd
  simp only [emitAluOp, bind, Except.bind] at hemit
  cases hR : argReg 9 regMap rhsArg with
  | error _ => simp [hR] at hemit
  | ok p =>
    obtain ⟨rPre, rS⟩ := p
    simp only [hR] at hemit
    by_cases hne : (rS != d) = true
    · simp only [hne, ↓reduceIte] at hemit
      have hne' : rS ≠ d := by simpa using hne
      cases hL : emitLoadArg d regMap lhs with
      | error _ => simp [hL] at hemit
      | ok lInsns =>
        simp only [hL, pure, Except.pure, Except.ok.injEq] at hemit
        subst hemit
        refine ⟨rPre ++ lInsns, d, rS, [], by simp, Or.inl ⟨rfl, rfl⟩,
          fun st hr hagree hcode => ?_⟩
        obtain ⟨hcR, hcL⟩ := CodeAt.split_append hcode
        rw [List.length_append]
        refine ExecSteps.trans (exec_argReg hr hwf hagree hrv hR hcR (by decide))
          fun st1 hP1 hsz1 _ => ?_
        obtain ⟨hpc1, hmem1, hrS1, hoth1⟩ := hP1
        have hk1 : Kept k [] st st1 := Kept.of_scratch hmem1 fun r _ h9 => hoth1 r h9
        refine ExecSteps.weaken (exec_emitLoadArg (hk1.ready hsz1 hr) hwf
          (hagree.kept hwf hk1 fun _ _ => List.not_mem_nil) hlv hL (by rw [hpc1]; exact hcL)
          (by omega)) fun st2 hP2 => ?_
        obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
        refine ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc], hmem2.trans hmem1, ?_,
          fun r _ h9 hrd => (hoth2 r hrd).trans (hoth1 r h9)⟩
        rw [hdst2, hoth2 rS hne', hrS1]
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hemit
      have hSd : rS = d := by simpa using hne
      subst hSd
      obtain ⟨hS8, _, hSv⟩ := (argReg_reg hwf hR).resolve_left hd9
      have hS8' : rS ≠ 8 := fun h => by subst h; simp at hS8
      by_cases hc : aluCommutes aop = true
      · simp only [hc, ↓reduceIte] at hemit
        cases hL : argReg 8 regMap lhs with
        | error _ => simp [hL] at hemit
        | ok q =>
          obtain ⟨lPre, rL⟩ := q
          simp only [hL, pure, Except.pure, Except.ok.injEq] at hemit
          subst hemit
          refine ⟨lPre, rS, rL, [], by simp, Or.inl ⟨rfl, rfl⟩, fun st hr hagree hcode => ?_⟩
          refine ExecSteps.weaken (exec_argReg hr hwf hagree hlv hL hcode (by decide)) fun st1 hP1 => ?_
          obtain ⟨hpc1, hmem1, hrL1, hoth1⟩ := hP1
          refine ⟨hpc1, hmem1, ?_, fun r h8 _ _ => hoth1 r h8⟩
          rw [hoth1 rS hS8', hSv impEnv st rv hagree hrv, hrL1, AluWidth.eval_comm hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hemit
        cases hL : emitLoadArg 8 regMap lhs with
        | error _ => simp [hL] at hemit
        | ok lInsns =>
          simp only [hL, pure, Except.pure, Except.ok.injEq] at hemit
          subst hemit
          refine ⟨lInsns, 8, rS, [.alu64Reg .mov rS 8], by simp, Or.inr ⟨rfl, rfl⟩,
            fun st hr hagree hcode => ?_⟩
          refine ExecSteps.weaken (exec_emitLoadArg hr hwf hagree hlv hL hcode (by decide))
            fun st1 hP1 => ?_
          obtain ⟨hpc1, hmem1, h81, hoth1⟩ := hP1
          refine ⟨hpc1, hmem1, ?_, fun r h8 _ _ => hoth1 r h8⟩
          rw [h81, hoth1 rS hS8', hSv impEnv st rv hagree hrv]

/-- What code that computes a value in the register `d` does: it ends with the value in `d`, or
    faults where the source does; it changes no memory and no register but `d` and scratch. -/
def Computes (prog : VerifiedProgram) (k : Nat) (impEnv : ImpEnv) (regMap : RegMap) (d : Reg)
    (insns : List Insn) : Option UInt64 → Prop
  | none =>
    ∃ n, n ≤ insns.length ∧ ∀ st, Ready k st → RegsAgree impEnv regMap st →
      CodeAt prog st.pc insns → ReachesHalt prog n st .divByZeroOrOverflow (fun _ => True)
  | some res =>
    ∃ n, n ≤ insns.length ∧ ∀ st, Ready k st → RegsAgree impEnv regMap st →
      CodeAt prog st.pc insns → ExecSteps prog n st (fun st' =>
        st'.pc = st.pc + slotsLen insns ∧ st'.mem = st.mem ∧ st'.getReg d = res ∧
        ∀ r : Reg, r ≠ 8 → r ≠ 9 → r ≠ d → st'.getReg r = st.getReg r)

private theorem exec_emitAluOp {d : Reg} {w : AluWidth} {aop : AluOp}
    {lhs rhsArg : LcnfArg} {insns : List Insn} {lv rv : UInt64}
    (hwf : RegMapWf k regMap) (hd : d.toNat < 9)
    (hemit : emitAluOp regMap d w aop lhs rhsArg = .ok insns)
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhsArg = some rv) :
    Computes prog k impEnv regMap d insns (w.eval aop lv rv) := by
  obtain ⟨pre, x, s, post, rfl, hpost, hpre⟩ :=
    emitAluOp_shape (prog := prog) hwf hd hemit hlv hrv
  have hslA : slotsLen [w.insn aop x s] = 1 := by cases w <;> rfl
  have hx : x.toNat < 9 := by rcases hpost with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [hd]
  cases hev : w.eval aop lv rv with
  | none =>
    refine ⟨pre.length + 1, by simp, fun st hr hagree hcode => ?_⟩
    obtain ⟨hcPA, _⟩ := CodeAt.split_append hcode
    obtain ⟨hcP, hcA⟩ := CodeAt.split_append hcPA
    refine ExecSteps.then_halt (hpre st hr hagree hcP) fun st1 hP1 _ _ => ?_
    obtain ⟨hpc1, _, hev1, _⟩ := hP1
    exact exec_aluInsn_none (by rw [hpc1]; exact hcA) (hev1.trans hev)
  | some res =>
    refine ⟨pre.length + 1 + post.length, by simp; omega, fun st hr hagree hcode => ?_⟩
    have hsz := hr.size
    obtain ⟨hcPA, hcM⟩ := CodeAt.split_append hcode
    obtain ⟨hcP, hcA⟩ := CodeAt.split_append hcPA
    have h2 : ExecSteps prog (pre.length + 1) st (fun st2 =>
        st2.pc = st.pc + slotsLen (pre ++ [w.insn aop x s]) ∧ st2.mem = st.mem ∧
        st2.getReg x = res ∧ ∀ r : Reg, r ≠ 8 → r ≠ 9 → r ≠ d → st2.getReg r = st.getReg r) := by
      refine ExecSteps.trans (hpre st hr hagree hcP) fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hev1, hoth1⟩ := hP1
      refine ExecSteps.weaken (exec_aluInsn_some (by rw [hpc1]; exact hcA) (by omega)
        (hev1.trans hev)) fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hx2, hoth2⟩ := hP2
      refine ⟨by rw [hpc2, hpc1, slotsLen_append, hslA, Nat.add_assoc], hmem2.trans hmem1, hx2,
        fun r h8 h9 hrd => (hoth2 r ?_).trans (hoth1 r h8 h9 hrd)⟩
      rcases hpost with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    refine ExecSteps.trans h2 fun st2 hP2 hsz2 _ => ?_
    obtain ⟨hpc2, hmem2, hx2, hoth2⟩ := hP2
    rcases hpost with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ExecSteps.refl prog st2 ⟨by rw [hpc2]; simp, hmem2, hx2, hoth2⟩
    · refine ExecSteps.weaken (exec_mov (by rw [hpc2]; exact hcM) (by omega)) fun st3 hP3 => ?_
      obtain ⟨hpc3, hmem3, hdst3, hoth3⟩ := hP3
      exact ⟨by rw [hpc3, hpc2, slotsLen_append (pre ++ _)]; rfl, hmem3.trans hmem2,
        hdst3.trans hx2, fun r h8 h9 hrd => (hoth3 r hrd).trans (hoth2 r h8 h9 hrd)⟩

private theorem exec_emitCmp {d : Reg} {cond : JmpCond} {lhs rhs : LcnfArg} {pre : List Insn}
    {rL : Reg} {src : CmpSrc} {lv rv : UInt64} (hwf : RegMapWf k regMap) (hd : d.toNat < 9)
    (hc : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src))
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhs = some rv) :
    Computes prog k impEnv regMap d
      (pre ++ [jccInsn cond rL 2 src, .alu64Imm .mov d 0, .ja 1, .alu64Imm .mov d 1])
      (some (if evalJcc64 cond lv rv then 1 else 0)) := by
  have hsplit : pre ++ [jccInsn cond rL 2 src, .alu64Imm .mov d 0, .ja 1,
      .alu64Imm .mov d 1] = pre ++ [jccInsn cond rL 2 src] ++ [.alu64Imm .mov d 0] ++
      [.ja 1] ++ [.alu64Imm .mov d 1] := by simp
  have hsl1 : ∀ (d : Reg) (i : Int32), slotsLen [.alu64Imm .mov d i] = 1 := fun _ _ => rfl
  have hslJa : slotsLen [.ja 1] = 1 := rfl
  cases hcond : evalJcc64 cond lv rv with
  | true =>
    refine ⟨pre.length + 1 + 1, by simp, fun st hr hagree hcode => ?_⟩
    have hsz := hr.size
    rw [hsplit] at hcode
    obtain ⟨hc123, hc4⟩ := CodeAt.split_append hcode
    obtain ⟨hc12, _⟩ := CodeAt.split_append hc123
    obtain ⟨hc1, _⟩ := CodeAt.split_append hc12
    refine ExecSteps.trans (exec_cmpJcc (skip := 2) hwf hc hlv hrv rfl st hr hagree hc1)
      fun st1 hP1 hsz1 _ => ?_
    obtain ⟨hpc1, hmem1, hoth1⟩ := hP1
    simp only [hcond, ↓reduceIte] at hpc1
    have hp4 : st1.pc = st.pc + slotsLen (pre ++ [jccInsn cond rL 2 src] ++
        [.alu64Imm .mov d 0] ++ [.ja 1]) := by
      rw [hpc1]; simp only [slotsLen_append, slotsLen_jccInsn, hsl1, hslJa]; omega
    refine ExecSteps.weaken (exec_movImm (by rw [hp4]; exact hc4) (by omega)) fun st2 hP2 => ?_
    obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
    exact ⟨by rw [hpc2, hp4, hsplit]; simp only [slotsLen_append, hsl1]; omega,
      hmem2.trans hmem1, by rw [hdst2]; rfl,
      fun r h8 h9 hrd => (hoth2 r hrd).trans (hoth1 r h8 h9)⟩
  | false =>
    refine ⟨pre.length + 1 + 1 + 1, by simp, fun st hr hagree hcode => ?_⟩
    have hsz := hr.size
    rw [hsplit] at hcode
    obtain ⟨hc123, _⟩ := CodeAt.split_append hcode
    obtain ⟨hc12, hc3⟩ := CodeAt.split_append hc123
    obtain ⟨hc1, hc2⟩ := CodeAt.split_append hc12
    have hj : ExecSteps prog (pre.length + 1 + 1) st (fun st2 =>
        st2.pc = st.pc + slotsLen (pre ++ [jccInsn cond rL 2 src] ++
          [.alu64Imm .mov d 0]) ∧ st2.mem = st.mem ∧ st2.getReg d = 0 ∧
        ∀ r : Reg, r ≠ 8 → r ≠ 9 → r ≠ d → st2.getReg r = st.getReg r) := by
      refine ExecSteps.trans (exec_cmpJcc (skip := 2) hwf hc hlv hrv rfl st hr hagree hc1)
        fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hoth1⟩ := hP1
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hpc1
      have hp2 : st1.pc = st.pc + slotsLen (pre ++ [jccInsn cond rL 2 src]) := by
        rw [hpc1, slotsLen_append, slotsLen_jccInsn]; omega
      refine ExecSteps.weaken (exec_movImm (by rw [hp2]; exact hc2) (by omega)) fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
      exact ⟨by rw [hpc2, hp2, slotsLen_append (pre ++ _), hsl1]; omega, hmem2.trans hmem1,
        by rw [hdst2]; rfl, fun r h8 h9 hrd => (hoth2 r hrd).trans (hoth1 r h8 h9)⟩
    refine ExecSteps.trans hj fun st2 hP2 hsz2 _ => ?_
    obtain ⟨hpc2, hmem2, hdst2, hoth2⟩ := hP2
    refine ExecSteps.weaken (exec_ja (skip := 1) (by rw [hpc2]; exact hc3) rfl) fun st3 hP3 => ?_
    obtain ⟨hpc3, hmem3, hoth3⟩ := hP3
    exact ⟨by rw [hpc3, hpc2, hsplit]; simp only [slotsLen_append, hsl1, hslJa]; omega,
      hmem3.trans hmem2, (hoth3 d).trans hdst2,
      fun r h8 h9 hrd => (hoth3 r).trans (hoth2 r h8 h9 hrd)⟩

private theorem exec_emitPrimOp {d : Reg} {op : LcnfPrimOp} {lhs rhs : LcnfArg}
    {insns : List Insn} {lv rv : UInt64} (hwf : RegMapWf k regMap) (hd : d.toNat < 9)
    (hemit : emitPrimOp regMap d op lhs rhs = .ok insns)
    (hlv : evalImpArg impEnv lhs = some lv) (hrv : evalImpArg impEnv rhs = some rv) :
    Computes prog k impEnv regMap d insns (evalPrimOp op lv rv) := by
  unfold emitPrimOp at hemit
  split at hemit
  · rename_i w aop i himm
    have himm' : aluImm? op rv = some (w, aop, i) := by
      cases rhs with
      | litU64 v => simp only [evalImpArg, Option.some.injEq] at hrv; subst hrv; exact himm
      | var _ => cases himm
      | erased => cases himm
    obtain ⟨res, hev, hev'⟩ := aluImm?_sound himm' lv
    rw [hev']
    simp only [bind, Except.bind] at hemit
    cases hl : emitLoadArg d regMap lhs with
    | error _ => simp [hl] at hemit
    | ok lInsns =>
      simp only [hl, pure, Except.pure, Except.ok.injEq] at hemit
      subst hemit
      refine ⟨lInsns.length + 1, by simp, fun st hr hagree hcode => ?_⟩
      have hsz := hr.size
      obtain ⟨hcl, hct⟩ := CodeAt.split_append hcode
      refine ExecSteps.trans (exec_emitLoadArg hr hwf hagree hlv hl hcl (by omega))
        fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hd1, hoth1⟩ := hP1
      refine ExecSteps.weaken (exec_immInsn (by rw [hpc1]; exact hct) (by omega)
        (by rw [hd1]; exact hev)) fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hd2, hoth2⟩ := hP2
      have hsl : slotsLen [w.immInsn aop d i] = 1 := by cases w <;> rfl
      exact ⟨by rw [hpc2, hpc1, slotsLen_append, hsl, Nat.add_assoc], hmem2.trans hmem1, hd2,
        fun r _ _ hrd => (hoth2 r hrd).trans (hoth1 r hrd)⟩
  · cases halu : primOpAlu? op with
    | some p =>
      obtain ⟨w, aop⟩ := p
      simp only [halu] at hemit
      rw [evalPrimOp_eq_aluWidth halu]
      exact exec_emitAluOp hwf hd hemit hlv hrv
    | none =>
      simp only [halu] at hemit
      cases hcmp : primOpToCmp? op with
      | none => simp [hcmp, throw, throwThe, MonadExceptOf.throw] at hemit
      | some cond =>
        simp only [hcmp, bind, Except.bind] at hemit
        cases hc : emitCmpOperands regMap lhs rhs with
        | error _ => simp [hc] at hemit
        | ok t =>
          obtain ⟨pre, rL, src⟩ := t
          simp only [hc, pure, Except.pure, Except.ok.injEq] at hemit
          subst hemit
          rw [evalPrimOp_eq_cmp hcmp lv rv]
          exact exec_emitCmp hwf hd hc hlv hrv

/-! ### Bindings -/

/-- The value of the right-hand side of a `.many` binding. `none`: the program is ill-typed;
    `some none`: the operation faults. -/
def evalImpRhs (env : ImpEnv) : LcnfLetRhs → Option (Option UInt64)
  | .arg a => (evalImpArg env a).map some
  | .primOp op lhs rhs =>
    match evalImpArg env lhs, evalImpArg env rhs with
    | some lv, some rv => some (evalPrimOp op lv rv)
    | _, _ => none
  | .endian e a => (evalImpArg env a).map fun v => some (evalEndian e v)
  | .erasedProof => none

theorem evalLcnfImp_letMany (f : Nat) (env : ImpEnv) (jps : ImpJpEnv) (mem : GuestMem)
    (p : LcnfParam) (rhs : LcnfLetRhs) (body : LcnfCode) (hq : p.qty = .many) :
    evalLcnfImp (f + 1) env jps mem (.letVal p rhs body) =
      match evalImpRhs env rhs with
      | none => .typeError
      | some none => .trap .divByZeroOrOverflow
      | some (some v) => evalLcnfImp f (env.set p.id v) jps mem body := by
  simp only [evalLcnfImp, hq]
  cases rhs with
  | arg a => simp only [evalImpRhs]; cases evalImpArg env a <;> rfl
  | endian _ a => simp only [evalImpRhs]; cases evalImpArg env a <;> rfl
  | erasedProof => rfl
  | primOp op l r =>
    simp only [evalImpRhs]
    cases evalImpArg env l <;> cases evalImpArg env r <;> try rfl
    dsimp only
    cases evalPrimOp op _ _ <;> rfl

private theorem exec_emitManyRhs {d : Reg} {rhs : LcnfLetRhs} {insns : List Insn}
    {res : Option UInt64} (hwf : RegMapWf k regMap) (hd : d.toNat < 9)
    (hemit : emitManyRhs regMap d rhs = .ok insns) (hev : evalImpRhs impEnv rhs = some res) :
    Computes prog k impEnv regMap d insns res := by
  cases rhs with
  | erasedProof => cases hev
  | arg a =>
    simp only [evalImpRhs, Option.map_eq_some_iff] at hev
    obtain ⟨v, hv, rfl⟩ := hev
    exact ⟨insns.length, Nat.le_refl _, fun st hr hagree hcode =>
      ExecSteps.weaken (exec_emitLoadArg hr hwf hagree hv hemit hcode (by omega)) fun st' hP =>
        ⟨hP.1, hP.2.1, hP.2.2.1, fun r _ _ h => hP.2.2.2 r h⟩⟩
  | endian e a =>
    simp only [evalImpRhs, Option.map_eq_some_iff] at hev
    obtain ⟨v, hv, rfl⟩ := hev
    simp only [emitManyRhs, bind, Except.bind] at hemit
    cases ha : emitLoadArg d regMap a with
    | error _ => simp [ha] at hemit
    | ok aInsns =>
      simp only [ha, pure, Except.pure, Except.ok.injEq] at hemit
      subst hemit
      refine ⟨aInsns.length + 1, by simp, fun st hr hagree hcode => ?_⟩
      have hsz := hr.size
      obtain ⟨hca, hct⟩ := CodeAt.split_append hcode
      refine ExecSteps.trans (exec_emitLoadArg hr hwf hagree hv ha hca (by omega))
        fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hd1, hoth1⟩ := hP1
      obtain ⟨_, hpcE, hinsnE⟩ := CodeAt.singleton (hpc1 ▸ hct)
      refine ExecSteps.weaken (ExecSteps.step_setReg (d := d) (v := evalEndian e v) (p := st1.pc + 1)
        hpcE hinsnE (by omega) fun hcu => ?_) fun st2 hP2 => ?_
      · rw [stepInsn_at hcu hpcE hinsnE, ← hd1]; rfl
      · obtain ⟨hpc2, hmem2, hd2, hoth2⟩ := hP2
        exact ⟨by rw [hpc2, hpc1, slotsLen_append]; rfl, hmem2.trans hmem1, hd2,
          fun r _ _ hrd => (hoth2 r hrd).trans (hoth1 r hrd)⟩
  | primOp op lhs rhs =>
    simp only [evalImpRhs] at hev
    cases hl : evalImpArg impEnv lhs with
    | none => simp [hl] at hev
    | some lv =>
      cases hr : evalImpArg impEnv rhs with
      | none => simp [hl, hr] at hev
      | some rv =>
        simp only [hl, hr, Option.some.injEq] at hev
        subst hev
        simp only [emitManyRhs, normOp] at hemit
        split at hemit
        · cases hf : flipOp? op with
          | none => rw [hf] at hemit; exact exec_emitPrimOp hwf hd hemit hl hr
          | some op' =>
            rw [hf] at hemit
            rw [← evalPrimOp_flip hf]
            exact exec_emitPrimOp hwf hd hemit hr hl
        · exact exec_emitPrimOp hwf hd hemit hl hr

theorem dstReg_ok {l : Nat} (hl : locOk k l = true) : (dstReg l).toNat < 9 := by
  unfold dstReg
  split
  · rename_i h; rw [locReg_toNat h]; rcases locOk_iff.mp hl with h | h <;> omega
  · decide

/-- **The code of a binding.** `placeLet` returns a valid location `l` and code that ends with the
    value there, or faults where the source does. It changes the locations `D` only, none of which is in
    `used`. -/
theorem exec_placeLet {pl : AllocPlan} {jpMap : JpMap} {used : List Nat} {x l : Nat}
    {rhs : LcnfLetRhs} {insns : List Insn} {res : Option UInt64}
    (hwf : RegMapWf pl.frame regMap)
    (hemit : placeLet pl jpMap regMap used x rhs = .ok (l, insns))
    (hev : evalImpRhs impEnv rhs = some res) :
    locOk pl.frame l = true ∧
    match res with
    | none =>
      ∃ n, n ≤ insns.length ∧ ∀ st, Ready pl.frame st → RegsAgree impEnv regMap st →
        CodeAt prog st.pc insns → ReachesHalt prog n st .divByZeroOrOverflow (fun _ => True)
    | some v =>
      ∃ n D, n ≤ insns.length ∧ (∀ d ∈ D, d ∉ used) ∧ ∀ st, Ready pl.frame st →
        RegsAgree impEnv regMap st → CodeAt prog st.pc insns → ExecSteps prog n st (fun st' =>
          st'.pc = st.pc + slotsLen insns ∧ Kept pl.frame D st st' ∧ locVal st' l = v) := by
  -- a new location with code that computes in a register
  have hnew : ∀ {l : Nat} {ri : List Insn}, locOk pl.frame l = true → l ∉ used →
      emitManyRhs regMap (dstReg l) rhs = .ok ri →
      match res with
      | none =>
        ∃ n, n ≤ (ri ++ writeBack l).length ∧ ∀ st, Ready pl.frame st → RegsAgree impEnv regMap st →
          CodeAt prog st.pc (ri ++ writeBack l) →
          ReachesHalt prog n st .divByZeroOrOverflow (fun _ => True)
      | some v =>
        ∃ n D, n ≤ (ri ++ writeBack l).length ∧ (∀ d ∈ D, d ∉ used) ∧ ∀ st, Ready pl.frame st →
          RegsAgree impEnv regMap st → CodeAt prog st.pc (ri ++ writeBack l) →
          ExecSteps prog n st (fun st' =>
            st'.pc = st.pc + slotsLen (ri ++ writeBack l) ∧ Kept pl.frame D st st' ∧
            locVal st' l = v) := by
    intro l ri hl hu hri
    have hC := exec_emitManyRhs (prog := prog) hwf (dstReg_ok hl) hri hev
    cases res with
    | none =>
      obtain ⟨n, hn, hC⟩ := hC
      exact ⟨n, by rw [List.length_append]; omega, fun st hr ha hc =>
        hC st hr ha (CodeAt.split_append hc).1⟩
    | some v =>
      obtain ⟨n, hn, hC⟩ := hC
      refine ⟨n + (writeBack l).length, [l], by rw [List.length_append]; omega,
        fun d hd => by simp only [List.mem_singleton] at hd; subst hd; exact hu,
        fun st hr ha hc => ?_⟩
      obtain ⟨hc1, hc2⟩ := CodeAt.split_append hc
      refine ExecSteps.trans (hC st hr ha hc1) fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hm1, hv1, ho1⟩ := hP1
      have hk1 : Kept pl.frame [l] st st1 := Kept.of_dst hl hm1 ho1
      refine ExecSteps.weaken (exec_writeBack (hk1.ready hsz1 hr) hl (by rw [hpc1]; exact hc2))
        fun st2 hP2 => ?_
      obtain ⟨hpc2, hk2, hv2⟩ := hP2
      exact ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc], hk1.trans hk2 fun _ h => h,
        hv2.trans hv1⟩
  unfold placeLet at hemit
  split at hemit
  · rename_i y
    cases hlu : regMapLookup regMap y with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at hemit
    | some l' =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl⟩ := hemit
      simp only [evalImpRhs, Option.map_eq_some_iff] at hev
      obtain ⟨v, hv, rfl⟩ := hev
      exact ⟨regMapLookup_ok hwf hlu, 0, [], Nat.le_refl _, nofun, fun st _ ha _ =>
        ExecSteps.refl prog st ⟨rfl, ⟨rfl, id, rfl, fun _ _ _ => rfl⟩, ha.var hlu hv⟩⟩
  · split at hemit
    · simp [throw, throwThe, MonadExceptOf.throw] at hemit
    · rename_i l' hal
      obtain ⟨hl, hu⟩ := allocLoc_spec hal
      split at hemit
      · rename_i v
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
        obtain ⟨rfl, rfl⟩ := hemit
        simp only [evalImpRhs, evalImpArg, Option.map_some, Option.some.injEq] at hev
        subst hev
        exact ⟨hl, _, [l'], Nat.le_refl _,
          fun d hd => by simp only [List.mem_singleton] at hd; subst hd; exact hu,
          fun st hr _ hc => exec_emitConst hr hl hc⟩
      · simp only [bind, Except.bind] at hemit
        split at hemit
        · cases hemit
        · rename_i ri hri
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
          obtain ⟨rfl, rfl⟩ := hemit
          exact ⟨hl, hnew hl hu hri⟩

/-! ### Memory -/

/-- **The code of a load.** It ends with the loaded value in a valid location outside `used`, or
    faults with the access. -/
theorem exec_placeLoad {pl : AllocPlan} {jpMap : JpMap} {used : List Nat} {x l : Nat}
    {w : MemWidth} {addr : LcnfArg} {off : Int16} {insns : List Insn} {base : UInt64}
    (hwf : RegMapWf pl.frame regMap)
    (hemit : placeLoad pl jpMap regMap used x w addr off = .ok (l, insns))
    (hev : evalImpArg impEnv addr = some base) :
    locOk pl.frame l = true ∧ l ∉ used ∧ ∃ n, n ≤ insns.length ∧
      ∀ st, Ready pl.frame st → RegsAgree impEnv regMap st → CodeAt prog st.pc insns →
        (∀ v, st.mem.load w (effMemAddr base off) = some v →
          ExecSteps prog insns.length st (fun st' =>
            st'.pc = st.pc + slotsLen insns ∧ Kept pl.frame [l] st st' ∧ locVal st' l = v)) ∧
        (st.mem.load w (effMemAddr base off) = none →
          ReachesHalt prog n st .accessViolation (fun _ => True)) := by
  simp only [placeLoad, bind, Except.bind] at hemit
  split at hemit
  · rename_i l' hal
    obtain ⟨hl, hu⟩ := allocLoc_spec hal
    cases ha : argReg 8 regMap addr with
    | error _ => simp [ha] at hemit
    | ok p =>
      obtain ⟨pre, rA⟩ := p
      simp only [ha, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl⟩ := hemit
      refine ⟨hl, hu, pre.length + 1, by simp, fun st hr hagree hcode => ?_⟩
      have hsz := hr.size
      have hdl := dstReg_lt l'
      obtain ⟨hc12, hc3⟩ := CodeAt.split_append hcode
      obtain ⟨hc1, hc2⟩ := CodeAt.split_append hc12
      have h1 := exec_argReg hr hwf hagree hev ha hc1 (by decide)
      refine ⟨fun v hv => ?_, fun hn => ?_⟩
      · have h2 : ExecSteps prog (pre.length + 1) st (fun st2 =>
            st2.pc = st.pc + slotsLen (pre ++ [.ldx w (dstReg l') rA off]) ∧
            Kept pl.frame [l'] st st2 ∧ st2.getReg (dstReg l') = v) := by
          refine ExecSteps.trans h1 fun st1 hP1 hsz1 _ => ?_
          obtain ⟨hpc1, hm1, hr1, ho1⟩ := hP1
          refine ExecSteps.weaken (exec_ldx (v := v) (by rw [hpc1]; exact hc2) (by omega)
            (by rw [hm1, hr1]; exact hv)) fun st2 hP2 => ?_
          obtain ⟨hpc2, hm2, hv2, ho2⟩ := hP2
          exact ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc]; rfl,
            Kept.of_dst hl (hm2.trans hm1) fun r h8 _ hd => (ho2 r hd).trans (ho1 r h8), hv2⟩
        rw [List.length_append, List.length_append]
        refine ExecSteps.trans h2 fun st2 hP2 hsz2 _ => ?_
        obtain ⟨hpc2, hk2, hv2⟩ := hP2
        refine ExecSteps.weaken (exec_writeBack (hk2.ready hsz2 hr) hl (by rw [hpc2]; exact hc3))
          fun st3 hP3 => ?_
        obtain ⟨hpc3, hk3, hv3⟩ := hP3
        exact ⟨by rw [hpc3, hpc2, slotsLen_append (pre ++ _), Nat.add_assoc],
          hk2.trans hk3 fun _ h => h, hv3.trans hv2⟩
      · refine ExecSteps.then_halt h1 fun st1 hP1 _ _ => ?_
        obtain ⟨hpc1, hm1, hr1, _⟩ := hP1
        exact exec_ldx_none (by rw [hpc1]; exact hc2) (by rw [hm1, hr1]; exact hn)
  · simp [throw, throwThe, MonadExceptOf.throw] at hemit

/-- **The code of a store.** It performs the store and changes only scratch registers, or faults
    with the access. -/
theorem exec_emitStore {w : MemWidth} {addr val : LcnfArg} {off : Int16} {insns : List Insn}
    {base v : UInt64} (hwf : RegMapWf k regMap)
    (hemit : emitStore regMap w addr off val = .ok insns)
    (hb : evalImpArg impEnv addr = some base) (hv : evalImpArg impEnv val = some v)
    (st : VmState) (hr : Ready k st) (hagree : RegsAgree impEnv regMap st)
    (hcode : CodeAt prog st.pc insns) :
    (∀ m', st.mem.store w (effMemAddr base off) v = some m' →
      ExecSteps prog insns.length st (fun st' =>
        st'.pc = st.pc + slotsLen insns ∧ st'.mem = m' ∧
        ∀ r : Reg, r ≠ 8 → r ≠ 9 → st'.getReg r = st.getReg r)) ∧
    (st.mem.store w (effMemAddr base off) v = none →
      ReachesHalt prog insns.length st .accessViolation (fun _ => True)) := by
  -- the operands are ready after a prefix that changes only scratch registers
  have hshape : ∃ (pre : List Insn) (rA : Reg) (src : CmpSrc),
      insns = pre ++ [storeInsn w rA off src] ∧ (CodeAt prog st.pc pre →
      ExecSteps prog pre.length st (fun st' =>
        st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧ st'.getReg rA = base ∧
        src.val st' = v ∧ ∀ r : Reg, r ≠ 8 → r ≠ 9 → st'.getReg r = st.getReg r)) := by
    have hcmp : ∀ {pre : List Insn} {rA : Reg} {src : CmpSrc},
        emitCmpOperands regMap addr val = .ok (pre, rA, src) →
        insns = pre ++ [storeInsn w rA off src] →
        ∃ (pre : List Insn) (rA : Reg) (src : CmpSrc),
          insns = pre ++ [storeInsn w rA off src] ∧ (CodeAt prog st.pc pre →
          ExecSteps prog pre.length st (fun st' =>
            st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧ st'.getReg rA = base ∧
            src.val st' = v ∧ ∀ r : Reg, r ≠ 8 → r ≠ 9 → st'.getReg r = st.getReg r)) :=
      fun hc he => ⟨_, _, _, he, exec_emitCmpOperands (prog := prog) hwf hc hb hv st hr hagree⟩
    simp only [emitStore, bind, Except.bind] at hemit
    cases ha : argReg 8 regMap addr with
    | error _ => simp [ha] at hemit
    | ok p =>
      obtain ⟨aPre, rA⟩ := p
      simp only [ha] at hemit
      cases hi : argImm? val with
      | some i =>
        simp only [hi, pure, Except.pure, Except.ok.injEq] at hemit
        exact hcmp (pre := aPre) (rA := rA) (src := .imm i)
          (by simp only [emitCmpOperands, bind, Except.bind, ha, hi]; rfl) hemit.symm
      | none =>
        simp only [hi] at hemit
        cases hvr : argReg 9 regMap val with
        | error _ => simp [hvr] at hemit
        | ok q =>
          obtain ⟨vPre, rV⟩ := q
          simp only [hvr, pure, Except.pure, Except.ok.injEq] at hemit
          exact hcmp (pre := aPre ++ vPre) (rA := rA) (src := .reg rV)
            (by simp only [emitCmpOperands, bind, Except.bind, ha, hi, hvr]; rfl) hemit.symm
  obtain ⟨pre, rA, src, rfl, hpre⟩ := hshape
  obtain ⟨hc1, hc2⟩ := CodeAt.split_append hcode
  have hsl : slotsLen [storeInsn w rA off src] = 1 := by cases src <;> rfl
  rw [List.length_append]
  refine ⟨fun m' hm => ?_, fun hn => ?_⟩
  · refine ExecSteps.trans (hpre hc1) fun st1 hP1 _ _ => ?_
    obtain ⟨hpc1, hm1, hA1, hv1, ho1⟩ := hP1
    refine ExecSteps.weaken (exec_store (by rw [hpc1]; exact hc2)
      (by rw [hm1, hA1, hv1]; exact hm)) fun st2 hP2 => ?_
    exact ⟨by rw [hP2.1, hpc1, slotsLen_append, hsl, Nat.add_assoc], hP2.2.1,
      fun r h8 h9 => (hP2.2.2 r).trans (ho1 r h8 h9)⟩
  · refine ExecSteps.then_halt (hpre hc1) fun st1 hP1 _ _ => ?_
    obtain ⟨hpc1, hm1, hA1, hv1, _⟩ := hP1
    exact exec_store_none (by rw [hpc1]; exact hc2) (by rw [hm1, hA1, hv1]; exact hn)

end

end Trjitt.Lcnf
