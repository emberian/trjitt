import Trjitt.Lcnf.LowerToSbpf
import Trjitt.Ir.FrameBoundsPasses
import Trjitt.Ir.TargetIrWf

/-!
# Compiled LCNF programs are what the backends assume (`Trjitt.Lcnf.LowerOperandWf`)

`compileLcnfToSbpf` builds a `VerifiedProgram` directly, without the bytecode verifier. Its
output still has the shape the verifier would accept: registers in range, decodable operations,
every jump inside the program, and no internal call. `compileLcnfToSbpf_targetIrWf` concludes
`TargetIrWf` for the lifted program.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. Code whose instructions are admissible where they stand -/

/-- `i` is admissible at slot `pc` of an `n`-slot v3 program, and is not an internal call. -/
structure InsnOk (n pc : Nat) (i : Insn) : Prop where
  operands : (IrOpView.ofInsn i).operandOk .v3 n pc = true
  noCall   : (∀ tgt, i ≠ .callImm tgt) ∧ ∀ r, i ≠ .callReg r

/-- Every instruction of `code`, laid out from slot `pc`, is admissible. -/
def CodeOk (n : Nat) : Nat → List Insn → Prop
  | _, [] => True
  | pc, i :: is => InsnOk n pc i ∧ CodeOk n (pc + i.slots) is

theorem CodeOk.append {n : Nat} : ∀ {a b : List Insn} {pc : Nat},
    CodeOk n pc a → CodeOk n (pc + slotsLen a) b → CodeOk n pc (a ++ b)
  | [], _, _, _, hb => by simpa using hb
  | i :: is, b, pc, ha, hb =>
    ⟨ha.1, CodeOk.append ha.2 (by rw [slotsLen_cons, ← Nat.add_assoc] at hb; exact hb)⟩

/-- An instruction admissible wherever it fits. -/
def Plain (i : Insn) : Prop := ∀ n pc, pc + i.slots ≤ n → InsnOk n pc i

theorem CodeOk.of_plain {n : Nat} : ∀ {l : List Insn} {pc : Nat},
    (∀ i ∈ l, Plain i) → pc + slotsLen l ≤ n → CodeOk n pc l
  | [], _, _, _ => trivial
  | i :: is, pc, h, hle => by
    rw [slotsLen_cons] at hle
    exact ⟨h i (List.mem_cons_self ..) n pc (by omega),
      CodeOk.of_plain (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by omega)⟩

theorem plain_append {a b : List Insn} (ha : ∀ i ∈ a, Plain i) (hb : ∀ i ∈ b, Plain i) :
    ∀ i ∈ a ++ b, Plain i := fun i hi =>
  (List.mem_append.mp hi).elim (ha i) (hb i)

theorem plain_singleton {x : Insn} (hx : Plain x) : ∀ i ∈ [x], Plain i := fun i hi => by
  rw [List.mem_singleton.mp hi]; exact hx

/-- The slot array of admissible code holds admissible instructions. -/
theorem CodeOk.at {n : Nat} : ∀ {code : List Insn} {pc0 : Nat}, CodeOk n pc0 code →
    ∀ (k : Nat) (i : Insn), (flattenInsns code)[k]! = some i → InsnOk n (pc0 + k) i
  | [], _, _, k, i, h => by simp [flattenInsns] at h
  | x :: xs, pc0, hc, k, i, h => by
    have hsz : (insnSlotsArr x).size = x.slots := insnSlotsArr_size x
    simp only [flattenInsns] at h
    by_cases hlt : k < (insnSlotsArr x).size
    · rw [getElem!_pos _ k (by rw [Array.size_append]; omega), Array.getElem_append_left hlt] at h
      have hk : k = 0 ∧ i = x := by
        cases x <;> simp only [insnSlotsArr] at h hlt <;>
          (simp only [List.size_toArray, List.length_cons, List.length_nil] at hlt
           rcases k with _ | _ | k <;> first | omega | simp_all)
      obtain ⟨rfl, rfl⟩ := hk
      exact hc.1
    · by_cases htot : k < (insnSlotsArr x ++ flattenInsns xs).size
      · have hrest : (flattenInsns xs)[k - (insnSlotsArr x).size]! = some i := by
          rw [getElem!_pos _ k htot, Array.getElem_append_right (by omega)] at h
          rw [getElem!_pos _ _ (by rw [Array.size_append] at htot; omega)]
          exact h
        have hr := CodeOk.at hc.2 _ i hrest
        have e : pc0 + x.slots + (k - (insnSlotsArr x).size) = pc0 + k := by omega
        rwa [e] at hr
      · rw [getElem!_neg _ k htot] at h
        cases h

/-! ## 2. Straight-line emitters -/

theorem MoveInsn.plain {i : Insn} (h : MoveInsn i) : Plain i := by
  intro n pc hle
  cases h with
  | mov hd hs =>
    refine ⟨?_, nofun, nofun⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, rregOk, alu64RegOpOk, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨hd, by omega⟩, trivial⟩
  | imm v hd =>
    refine ⟨?_, nofun, nofun⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, Bool.or_eq_true, decide_eq_true_eq]
    exact .inl hd
  | lddw v hd =>
    refine ⟨?_, nofun, nofun⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hd, hle⟩

theorem emitLoadU64_plain {dst : Reg} (v : UInt64) (hd : dst.toNat < 10) :
    ∀ i ∈ emitLoadU64 dst v, Plain i :=
  fun i hi => (emitLoadU64_moveInsn v hd i hi).plain

theorem plain_exit : Plain .exit := fun _ _ _ => ⟨rfl, nofun, nofun⟩

theorem emitLoadArg_plain {dst : Reg} {regMap : RegMap} {a : LcnfArg} {insns : List Insn}
    (hd : dst.toNat < 10) (hwf : RegMapWf regMap) (h : emitLoadArg dst regMap a = .ok insns) :
    ∀ i ∈ insns, Plain i := by
  cases a with
  | erased => simp [emitLoadArg, throw, throwThe, MonadExceptOf.throw] at h
  | litU64 v =>
    simp only [emitLoadArg, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact emitLoadU64_plain v hd
  | var id =>
    unfold emitLoadArg at h
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
    | some r =>
      simp only [hlu, pure, Except.pure] at h
      have hr := regMapLookup_lt7 hwf hlu
      split at h <;> (injection h with h; subst h)
      · exact fun _ hi => by cases hi
      · exact plain_singleton (MoveInsn.mov hd (by omega)).plain

theorem argReg_plain {scratch : Reg} {regMap : RegMap} {a : LcnfArg} {pre : List Insn} {r : Reg}
    (hs : scratch.toNat < 10) (hwf : RegMapWf regMap) (h : argReg scratch regMap a = .ok (pre, r)) :
    (∀ i ∈ pre, Plain i) ∧ r.toNat < 10 := by
  cases a with
  | erased => simp [argReg, throw, throwThe, MonadExceptOf.throw] at h
  | litU64 v =>
    simp only [argReg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨emitLoadU64_plain v hs, hs⟩
  | var id =>
    simp only [argReg] at h
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
    | some r' =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      have hr := regMapLookup_lt7 hwf hlu
      rw [← h.1, ← h.2]
      exact ⟨(fun _ hi => by cases hi), by omega⟩

theorem aluInsn_plain {op : LcnfPrimOp} {w : AluWidth} {aop : AluOp} {d s : Reg}
    (hop : primOpAlu? op = some (w, aop)) (hd : d.toNat < 10) (hs : s.toNat < 10) :
    Plain (w.insn aop d s) := by
  intro n pc _
  have hd' : wregOk d = true := by simp only [wregOk, decide_eq_true_eq]; exact hd
  have hs' : rregOk s = true := by simp only [rregOk, decide_eq_true_eq]; omega
  cases op <;> simp only [primOpAlu?, primOpToAlu64?, primOpToAlu32?, Option.map_some,
    Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hop <;>
    (obtain ⟨rfl, rfl⟩ := hop
     refine ⟨?_, nofun, nofun⟩
     simp only [AluWidth.insn, IrOpView.ofInsn, IrOpView.operandOk, hd', hs', alu64RegOpOk,
       alu32OpOk, Bool.and_self])

theorem emitAluOp_plain {regMap : RegMap} {dst : Reg} {op : LcnfPrimOp} {w : AluWidth}
    {aop : AluOp} {lhs rhs : LcnfArg} {insns : List Insn}
    (hop : primOpAlu? op = some (w, aop)) (hd : dst.toNat < 10) (hwf : RegMapWf regMap)
    (h : emitAluOp regMap dst w aop lhs rhs = .ok insns) : ∀ i ∈ insns, Plain i := by
  simp only [emitAluOp, bind, Except.bind] at h
  cases hR : argReg 9 regMap rhs with
  | error _ => simp [hR] at h
  | ok p =>
    obtain ⟨rPre, rS⟩ := p
    obtain ⟨hpre, hrS⟩ := argReg_plain (by decide) hwf hR
    simp only [hR] at h
    split at h
    · cases hL : emitLoadArg dst regMap lhs with
      | error _ => simp [hL] at h
      | ok li =>
        simp only [hL, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact plain_append (plain_append hpre (emitLoadArg_plain hd hwf hL))
          (plain_singleton (aluInsn_plain hop hd hrS))
    · split at h
      · cases hL : argReg 8 regMap lhs with
        | error _ => simp [hL] at h
        | ok q =>
          obtain ⟨hl, hrL⟩ := argReg_plain (by decide) hwf hL
          simp only [hL, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact plain_append hl (plain_singleton (aluInsn_plain hop hd hrL))
      · cases hL : emitLoadArg 8 regMap lhs with
        | error _ => simp [hL] at h
        | ok li =>
          simp only [hL, pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine plain_append (emitLoadArg_plain (by decide) hwf hL) ?_
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact aluInsn_plain hop (by decide) hd
          · exact (MoveInsn.mov hd (by decide)).plain

/-! ## 3. Compares and jumps -/

/-- The right operand of a compare is an immediate or one of `r0..r9`. -/
def SrcOk : CmpSrc → Prop
  | .reg r => r.toNat < 10
  | .imm _ => True

theorem emitCmpOperands_plain {regMap : RegMap} {lhs rhs : LcnfArg} {pre : List Insn} {rL : Reg}
    {src : CmpSrc} (hwf : RegMapWf regMap) (h : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src)) :
    (∀ i ∈ pre, Plain i) ∧ rL.toNat < 10 ∧ SrcOk src := by
  simp only [emitCmpOperands, bind, Except.bind] at h
  cases hL : argReg 8 regMap lhs with
  | error _ => simp [hL] at h
  | ok p =>
    obtain ⟨hl, hrL⟩ := argReg_plain (by decide) hwf hL
    simp only [hL] at h
    cases hI : cmpImm? rhs with
    | some i =>
      simp only [hI, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hl, hrL, trivial⟩
    | none =>
      simp only [hI] at h
      cases hR : argReg 9 regMap rhs with
      | error _ => simp [hR] at h
      | ok q =>
        obtain ⟨hr, hrR⟩ := argReg_plain (by decide) hwf hR
        simp only [hR, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨plain_append hl hr, hrL, hrR⟩

theorem jccInsn_ok {n pc : Nat} {cond : JmpCond} {rL : Reg} {off : Int16} {src : CmpSrc}
    (hL : rL.toNat < 10) (hs : SrcOk src) (ht : jumpTargetPc pc off < n) :
    InsnOk n pc (jccInsn cond rL off src) := by
  cases src with
  | reg r =>
    refine ⟨?_, nofun, nofun⟩
    simp only [jccInsn, IrOpView.ofInsn, IrOpView.operandOk, rregOk, jumpOk, Bool.and_eq_true,
      decide_eq_true_eq]
    have hs' : r.toNat < 10 := hs
    exact ⟨⟨by omega, by omega⟩, ht⟩
  | imm i =>
    refine ⟨?_, nofun, nofun⟩
    simp only [jccInsn, IrOpView.ofInsn, IrOpView.operandOk, rregOk, jumpOk, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨by omega, ht⟩

theorem ja_ok {n pc : Nat} {off : Int16} (ht : jumpTargetPc pc off < n) : InsnOk n pc (.ja off) := by
  refine ⟨?_, nofun, nofun⟩
  simp only [IrOpView.ofInsn, IrOpView.operandOk, jumpOk, decide_eq_true_eq]
  exact ht

theorem jccInsn_slots (cond : JmpCond) (rL : Reg) (off : Int16) (src : CmpSrc) :
    (jccInsn cond rL off src).slots = 1 := by cases src <;> rfl

theorem jumpTargetPc_two (pc : Nat) : jumpTargetPc pc (2 : Int16) = pc + 3 :=
  jumpTargetPc_fwd_of_checked (skip := 2) (by rfl)

/-- A compare used as a value jumps to the slot after itself, so it needs one. -/
theorem emitPrimOpReg_ok {regMap : RegMap} {dst : Reg} {op : LcnfPrimOp} {lhs rhs : LcnfArg}
    {insns : List Insn} {n pc : Nat} (hd : dst.toNat < 10) (hwf : RegMapWf regMap)
    (h : emitPrimOpReg regMap dst op lhs rhs = .ok insns) (hlt : pc + slotsLen insns < n) :
    CodeOk n pc insns := by
  simp only [emitPrimOpReg] at h
  cases halu : primOpAlu? op with
  | some p =>
    simp only [halu] at h
    exact .of_plain (emitAluOp_plain (w := p.1) (aop := p.2) halu hd hwf h) (by omega)
  | none =>
    simp only [halu] at h
    cases hcmp : primOpToCmp? op with
    | none => simp [hcmp, throw, throwThe, MonadExceptOf.throw] at h
    | some cond =>
      simp only [hcmp, bind, Except.bind] at h
      cases hc : emitCmpOperands regMap lhs rhs with
      | error _ => simp [hc] at h
      | ok t =>
        obtain ⟨pre, rL, src⟩ := t
        obtain ⟨hpre, hrL, hsrc⟩ := emitCmpOperands_plain hwf hc
        simp only [hc, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, jccInsn_slots] at hlt
        simp only [Insn.slots] at hlt
        refine .append (.of_plain hpre (by omega)) ⟨jccInsn_ok hrL hsrc ?_, ?_, ?_, ?_, trivial⟩
        · rw [jumpTargetPc_two]; omega
        · rw [jccInsn_slots]
          exact (MoveInsn.imm 0 hd).plain _ _ (by simp only [Insn.slots]; omega)
        · refine ja_ok ?_
          rw [jumpTargetPc_one, jccInsn_slots]
          simp only [Insn.slots]; omega
        · rw [jccInsn_slots]
          exact (MoveInsn.imm 1 hd).plain _ _ (by simp only [Insn.slots]; omega)

theorem emitManyRhs_ok {regMap : RegMap} {dst : Reg} {rhs : LcnfLetRhs} {insns : List Insn}
    {n pc : Nat} (hd : dst.toNat < 10) (hwf : RegMapWf regMap)
    (h : emitManyRhs regMap dst rhs = .ok insns) (hlt : pc + slotsLen insns < n) :
    CodeOk n pc insns := by
  cases rhs with
  | erasedProof => cases h
  | arg a => exact .of_plain (emitLoadArg_plain hd hwf h) (by omega)
  | endian k a =>
    unfold emitManyRhs at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : emitLoadArg dst regMap a with
    | error _ => rw [ha] at h; cases h
    | ok ai =>
      rw [ha] at h; dsimp only at h
      injection h with h; subst h
      refine .of_plain (plain_append (emitLoadArg_plain hd hwf ha) (plain_singleton ?_)) (by omega)
      intro n pc _
      refine ⟨?_, nofun, nofun⟩
      simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, decide_eq_true_eq]
      exact hd
  | primOp op lhs rhs =>
    unfold emitManyRhs at h
    cases rhs with
    | litU64 rv =>
      dsimp only at h
      cases halu : alu64Imm? op rv with
      | none => rw [halu] at h; exact emitPrimOpReg_ok hd hwf h hlt
      | some pr =>
        rw [halu] at h
        dsimp only [bind, Except.bind, pure, Except.pure] at h
        cases hl : emitLoadArg dst regMap lhs with
        | error _ => rw [hl] at h; cases h
        | ok li =>
          rw [hl] at h; dsimp only at h
          injection h with h; subst h
          refine .of_plain (plain_append (emitLoadArg_plain hd hwf hl) (plain_singleton ?_)) (by omega)
          intro n pc _
          refine ⟨?_, nofun, nofun⟩
          simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, Bool.or_eq_true, decide_eq_true_eq]
          exact .inl hd
    | var id => exact emitPrimOpReg_ok hd hwf h hlt
    | erased => exact emitPrimOpReg_ok hd hwf h hlt

theorem emitCasesArmBranch_ok {n pc : Nat} {tagVal : UInt64} {off : Int16} {skip : Nat}
    (hoff : checkedInt16Off (skip : Int) = .ok off)
    (ht : pc + casesArmHeaderSlots tagVal + skip < n) :
    CodeOk n pc (emitCasesArmBranch tagVal off) := by
  unfold emitCasesArmBranch
  unfold casesArmHeaderSlots at ht
  dsimp only at ht ⊢
  split at ht <;> rename_i hc
  · rw [ite_eq_left hc]
    refine ⟨jccInsn_ok (src := .imm _) (by decide) trivial ?_, trivial⟩
    rw [jumpTargetPc_fwd_of_checked hoff]; omega
  · rw [ite_eq_right hc]
    refine ⟨(MoveInsn.lddw tagVal (by decide)).plain _ _ (by simp only [Insn.slots]; omega),
      jccInsn_ok (src := .reg 9) (by decide) (show (9 : Reg).toNat < 10 by decide) ?_, trivial⟩
    rw [jumpTargetPc_fwd_of_checked hoff]
    simp only [Insn.slots]; omega

/-! ## 4. The compiler -/

theorem emitArgParallelMoves_plain {regMap : RegMap} {dstRegs : List Reg}
    {manyArgs : List LcnfArg} {insns : List Insn} (hwf : RegMapWf regMap)
    (hnd : noDupNat (dstRegs.map (·.toNat)) = true) (hlt : ∀ r ∈ dstRegs, r.toNat < 7)
    (h : emitArgParallelMoves regMap dstRegs manyArgs = .ok insns) : ∀ i ∈ insns, Plain i :=
  fun i hi => (emitArgParallelMoves_moveInsn hwf hnd hlt h i hi).plain

/-- A join point in scope: its code starts inside the program and its registers are allocatable. -/
structure JpOk (n : Nat) (c : CompiledJp) : Prop where
  target : c.targetPc < n
  nodup  : noDupNat (c.paramRegs.map (·.toNat)) = true
  regs   : ∀ r ∈ c.paramRegs, r.toNat < 7

private theorem regMapWf_filter {m : RegMap} (h : RegMapWf m) (f : Nat × Reg → Bool) :
    RegMapWf (m.filter f) := fun p hp => h p (List.mem_filter.mp hp).1

private theorem regMapWf_cons {m : RegMap} (h : RegMapWf m) {id : Nat} {r : Reg}
    (hr : r.toNat < 7) : RegMapWf ((id, r) :: m) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hr
  · exact h p hp

private theorem regMapWf_zip {m : RegMap} (h : RegMapWf m) {ids : List Nat} {rs : List Reg}
    (hr : ∀ r ∈ rs, r.toNat < 7) : RegMapWf (ids.zip rs ++ m) := fun p hp => by
  rcases List.mem_append.mp hp with hp | hp
  · exact hr p.2 (List.of_mem_zip hp).2
  · exact h p hp

private theorem jps_cons {n : Nat} {c : CompiledJp} {jpMap : JpMap} (hc : JpOk n c)
    (h : ∀ c ∈ jpMap, JpOk n c) : ∀ c' ∈ c :: jpMap, JpOk n c' := fun c' hc' => by
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact hc
  · exact h c' hc'

/-- Where compiled code may end. Code that nothing follows may end the program. Code that falls
    into a join point has a slot after it. -/
def EndOk (n : Nat) (fall : Option Nat) (stop : Nat) : Prop :=
  stop ≤ n ∧ (fall ≠ none → stop < n)

private theorem EndOk.fallUnder {n stop jpId : Nat} {fall : Option Nat} (h : EndOk n fall stop) :
    EndOk n (fallUnder jpId fall) stop :=
  ⟨h.1, fun hf => h.2 (fun hn => hf (by rw [hn]; rfl))⟩

/-- Code compiled at `start` with a nonempty or followed body starts inside the program. -/
private theorem EndOk.start_lt {n start len : Nat} {fall : Option Nat}
    (h : EndOk n fall (start + len)) (hne : fall = none → 0 < len) : start < n := by
  cases fall with
  | none => have := hne rfl; have := h.1; omega
  | some j => have := h.2 (by simp); omega

mutual
theorem compileCode_ok {n : Nat} :
    ∀ (c : LcnfCode) (regMap : RegMap) (jpMap : JpMap) (fall : Option Nat) (pc : Nat)
      (insns : List Insn),
      RegMapWf regMap →
      compileCode regMap jpMap fall pc c = .ok insns →
      (fall = none → 0 < slotsLen insns) ∧
      ((∀ c ∈ jpMap, JpOk n c) → EndOk n fall (pc + slotsLen insns) → CodeOk n pc insns)
  | .letVal param rhs body, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    cases hq : param.qty with
    | zero => rw [hq] at h; exact compileCode_ok body regMap jpMap fall pc insns hwf h
    | one  => rw [hq] at h; exact compileCode_ok body regMap jpMap fall pc insns hwf h
    | many =>
      rw [hq] at h
      dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split at h; rotate_left; · cases h
      rename_i dst hdst
      have hd := (allocFreeReg_spec hdst).1
      have hwf' := regMapWf_filter hwf (fun p => p.1 != param.id &&
        (liveManyVars (jpMapToParams jpMap) body).contains p.1)
      cases hr : emitManyRhs regMap dst rhs with
      | error _ => rw [hr] at h; cases h
      | ok ri =>
        rw [hr] at h; dsimp only at h
        cases hb : compileCode _ jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          injection h with h; subst h
          have hbp := compileCode_ok (n := n) body _ jpMap _ _ bi (regMapWf_cons hwf' hd) hb
          rw [slotsLen_append]
          refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he => ?_⟩
          rw [← Nat.add_assoc] at he
          exact .append (emitManyRhs_ok (by omega) hwf hr (he.start_lt hbp.1)) (hbp.2 hj he)
  | .letMemLoad vp tok w addr off _ body, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; · cases h
    split at h; rotate_left; · cases h
    rename_i dst hdst
    have hd := (allocFreeReg_spec hdst).1
    have hwf' := regMapWf_filter hwf (fun p => p.1 != vp.id &&
      (liveManyVars (jpMapToParams jpMap) body).contains p.1)
    have hld : ∀ r : Reg, r.toNat < 10 → Plain (.ldx w dst r off) := fun r hr n pc _ => by
      refine ⟨?_, nofun, nofun⟩
      simp only [IrOpView.ofInsn, IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true,
        decide_eq_true_eq]
      omega
    have finish : ∀ (li bi : List Insn), (∀ i ∈ li, Plain i) →
        compileCode ((vp.id, dst) :: regMap.filter (fun p => p.1 != vp.id &&
          (liveManyVars (jpMapToParams jpMap) body).contains p.1)) jpMap fall
          (pc + slotsLen li) body = .ok bi →
        (fall = none → 0 < slotsLen (li ++ bi)) ∧
        ((∀ c ∈ jpMap, JpOk n c) → EndOk n fall (pc + slotsLen (li ++ bi)) →
          CodeOk n pc (li ++ bi)) := by
      intro li bi hli hb
      have hbp := compileCode_ok (n := n) body _ jpMap _ _ bi (regMapWf_cons hwf' hd) hb
      rw [slotsLen_append]
      refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he => ?_⟩
      rw [← Nat.add_assoc] at he
      exact .append (.of_plain hli (Nat.le_of_lt (he.start_lt hbp.1))) (hbp.2 hj he)
    cases addr with
    | erased => cases h
    | litU64 v =>
      dsimp only at h
      cases hb : compileCode _ jpMap _ _ body with
      | error _ => rw [hb] at h; cases h
      | ok bi =>
        rw [hb] at h; dsimp only at h
        injection h with h; subst h
        exact finish _ bi (plain_append (emitLoadU64_plain v (by decide))
          (plain_singleton (hld 8 (by decide)))) hb
    | var aId =>
      dsimp only at h
      cases hlu : regMapLookup regMap aId with
      | none => rw [hlu] at h; cases h
      | some rAdd =>
        rw [hlu] at h; dsimp only at h
        cases hb : compileCode _ jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          injection h with h; subst h
          exact finish _ bi (plain_singleton
            (hld rAdd (Nat.lt_trans (regMapLookup_lt7 hwf hlu) (by decide)))) hb
  | .letMemStore tok w addr off val _ body, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; · cases h
    have finish : ∀ (ap vp : List Insn) (rA rV : Reg) (bi : List Insn),
        (∀ i ∈ ap, Plain i) → (∀ i ∈ vp, Plain i) → rA.toNat < 10 → rV.toNat < 10 →
        compileCode regMap jpMap fall (pc + slotsLen (ap ++ vp ++ [Insn.stx w rA rV off])) body = .ok bi →
        insns = (ap ++ vp ++ [Insn.stx w rA rV off]) ++ bi →
        (fall = none → 0 < slotsLen insns) ∧
        ((∀ c ∈ jpMap, JpOk n c) → EndOk n fall (pc + slotsLen insns) → CodeOk n pc insns) := by
      intro ap vp rA rV bi hap hvp hA hV hb heq
      subst heq
      have hbp := compileCode_ok (n := n) body regMap jpMap _ _ bi hwf hb
      have hst : Plain (Insn.stx w rA rV off) := fun n pc _ => by
        refine ⟨?_, nofun, nofun⟩
        simp only [IrOpView.ofInsn, IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [slotsLen_append]
      refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he => ?_⟩
      rw [← Nat.add_assoc] at he
      exact .append (.of_plain (plain_append (plain_append hap hvp) (plain_singleton hst))
        (Nat.le_of_lt (he.start_lt hbp.1))) (hbp.2 hj he)
    have hnil : ∀ i ∈ ([] : List Insn), Plain i := fun _ hi => by cases hi
    cases addr with
    | erased => cases h
    | litU64 av =>
      dsimp only at h
      cases val with
      | erased => cases h
      | litU64 vv =>
        dsimp only at h
        cases hb : compileCode regMap jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; injection h with heq
          exact finish (emitLoadU64 8 av) (emitLoadU64 9 vv) 8 9 bi
            (emitLoadU64_plain av (by decide)) (emitLoadU64_plain vv (by decide)) (by decide)
            (by decide) hb heq.symm
      | var vId =>
        dsimp only at h
        cases hlv : regMapLookup regMap vId with
        | none => rw [hlv] at h; cases h
        | some rV =>
          rw [hlv] at h; dsimp only at h
          cases hb : compileCode regMap jpMap _ _ body with
          | error _ => rw [hb] at h; cases h
          | ok bi =>
            rw [hb] at h; injection h with heq
            exact finish (emitLoadU64 8 av) [] 8 rV bi (emitLoadU64_plain av (by decide)) hnil
              (by decide) (Nat.lt_trans (regMapLookup_lt7 hwf hlv) (by decide)) hb heq.symm
    | var aId =>
      dsimp only at h
      cases hla : regMapLookup regMap aId with
      | none => rw [hla] at h; cases h
      | some rA =>
        have hA : rA.toNat < 10 := Nat.lt_trans (regMapLookup_lt7 hwf hla) (by decide)
        rw [hla] at h; dsimp only at h
        cases val with
        | erased => cases h
        | litU64 vv =>
          dsimp only at h
          cases hb : compileCode regMap jpMap _ _ body with
          | error _ => rw [hb] at h; cases h
          | ok bi =>
            rw [hb] at h; injection h with heq
            exact finish [] (emitLoadU64 9 vv) rA 9 bi hnil (emitLoadU64_plain vv (by decide)) hA
              (by decide) hb heq.symm
        | var vId =>
          dsimp only at h
          cases hlv : regMapLookup regMap vId with
          | none => rw [hlv] at h; cases h
          | some rV =>
            rw [hlv] at h; dsimp only at h
            cases hb : compileCode regMap jpMap _ _ body with
            | error _ => rw [hb] at h; cases h
            | ok bi =>
              rw [hb] at h; injection h with heq
              exact finish [] [] rA rV bi hnil hnil hA
                (Nat.lt_trans (regMapLookup_lt7 hwf hlv) (by decide)) hb heq.symm
  | .assertGuard cond lhs rhs errCode _ body, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hc : emitCmpOperands regMap lhs rhs with
    | error _ => rw [hc] at h; cases h
    | ok t =>
      obtain ⟨pre, rL, src⟩ := t
      obtain ⟨hpre, hrL, hsrc⟩ := emitCmpOperands_plain hwf hc
      rw [hc] at h; dsimp only at h
      cases hoff : checkedInt16Off _ with
      | error _ => rw [hoff] at h; cases h
      | ok off =>
        rw [hoff] at h; dsimp only at h
        cases hb : compileCode regMap jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          injection h with h; subst h
          have hbp := compileCode_ok (n := n) body regMap jpMap _ _ bi hwf hb
          have habort : ∀ i ∈ emitLoadU64 0 errCode ++ [.exit], Plain i :=
            plain_append (emitLoadU64_plain errCode (by decide)) (plain_singleton plain_exit)
          rw [slotsLen_append]
          refine ⟨fun hf => by have := hbp.1 hf; omega, fun hj he => ?_⟩
          rw [← Nat.add_assoc] at he
          have hs := he.start_lt hbp.1
          refine .append ?_ (hbp.2 hj he)
          generalize emitLoadU64 0 errCode ++ [Insn.exit] = ab at *
          simp only [slotsLen_append, slotsLen_jccInsn] at hs
          refine .append (.append (.of_plain hpre (by omega)) ⟨jccInsn_ok hrL hsrc ?_, trivial⟩)
            (.of_plain habort ?_)
          · rw [jumpTargetPc_fwd_of_checked hoff]; omega
          · simp only [slotsLen_append, slotsLen_jccInsn]; omega
  | .jpDecl jpId params jpBody body, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    rename_i prs hprs
    obtain ⟨_, hreg, hnd⟩ := allocFreeRegs_spec hprs
    have hreg' : ∀ r ∈ prs, r.toNat < 7 := fun r hr => (hreg r hr).1
    have hwfJ := regMapWf_zip (ids := manyParamIds params) (regMapWf_filter hwf fun p =>
      (removeVars (manyParamIds params) (liveManyVars (jpMapToParams jpMap) jpBody)).contains p.1) hreg'
    split at h
    · cases hjp : compileCode _ jpMap _ _ jpBody with
      | error _ => rw [hjp] at h; cases h
      | ok ji =>
        rw [hjp] at h; dsimp only at h
        cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          cases hb : compileCode regMap _ _ _ body with
          | error _ => rw [hb] at h; cases h
          | ok bi =>
            rw [hb] at h; dsimp only at h
            injection h with h; subst h
            have hjpp := compileCode_ok (n := n) jpBody _ jpMap _ _ ji hwfJ hjp
            have hbp := compileCode_ok (n := n) body regMap _ _ _ bi hwf hb
            have hlen : slotsLen ([Insn.ja off] ++ ji ++ bi) = 1 + slotsLen ji + slotsLen bi := by
              simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]
            rw [hlen]
            refine ⟨fun _ => by omega, fun hj he => ?_⟩
            have hjpos := hjpp.1 rfl
            have he' : EndOk n (fallUnder jpId fall) (pc + 1 + slotsLen ji + slotsLen bi) := by
              have e : pc + (1 + slotsLen ji + slotsLen bi) = pc + 1 + slotsLen ji + slotsLen bi := by
                omega
              rw [e] at he
              exact he.fallUnder
            have hs := he'.start_lt hbp.1
            refine .append (.append ⟨ja_ok ?_, trivial⟩ (hjpp.2 hj ⟨?_, fun hf => absurd rfl hf⟩)) ?_
            · rw [jumpTargetPc_fwd_of_checked hoff]; exact hs
            · exact Nat.le_of_lt hs
            · have hcode := hbp.2 (jps_cons ⟨by show pc + 1 < n; omega, hnd, hreg'⟩ hj) he'
              simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]
              have e : pc + (1 + 0 + slotsLen ji) = pc + 1 + slotsLen ji := by omega
              rw [e]
              exact hcode
    · cases hpr : compileCode regMap _ _ _ body with
      | error _ => rw [hpr] at h; cases h
      | ok pi =>
        rw [hpr] at h; dsimp only at h
        cases hb : compileCode regMap _ _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          split at h; · cases h
          rename_i hlay
          have hlay' : slotsLen bi = slotsLen pi := by
            simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using hlay
          cases hjp : compileCode _ jpMap _ _ jpBody with
          | error _ => rw [hjp] at h; cases h
          | ok ji =>
            rw [hjp] at h; dsimp only at h
            injection h with h; subst h
            have hjpp := compileCode_ok (n := n) jpBody _ jpMap _ _ ji hwfJ hjp
            have hbp := compileCode_ok (n := n) body regMap _ _ _ bi hwf hb
            rw [slotsLen_append]
            refine ⟨fun hf => by have := hjpp.1 hf; omega, fun hj he => ?_⟩
            rw [← Nat.add_assoc, hlay'] at he
            have hs := he.start_lt hjpp.1
            refine .append (hbp.2 (jps_cons ⟨hs, hnd, hreg'⟩ hj) ?_) ?_
            · rw [hlay']; exact ⟨Nat.le_of_lt hs, fun _ => hs⟩
            · rw [hlay']; exact hjpp.2 hj he
  | .jpLoop jpId params initArgs loopBody, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    rename_i prs hprs
    obtain ⟨_, hreg, hnd⟩ := allocFreeRegs_spec hprs
    have hreg' : ∀ r ∈ prs, r.toNat < 7 := fun r hr => (hreg r hr).1
    cases hi : emitArgParallelMoves regMap _ _ with
    | error _ => rw [hi] at h; cases h
    | ok ii =>
      rw [hi] at h; dsimp only at h
      cases hb : compileCode _ _ _ _ loopBody with
      | error _ => rw [hb] at h; cases h
      | ok bi =>
        rw [hb] at h; dsimp only at h
        injection h with h; subst h
        have hbp := compileCode_ok (n := n) loopBody _ _ _ _ bi
          (regMapWf_zip (regMapWf_filter hwf _) hreg') hb
        rw [slotsLen_append]
        refine ⟨fun hf => by have := hbp.1 (by rw [hf]; rfl); omega, fun hj he => ?_⟩
        rw [← Nat.add_assoc] at he
        have he' := he.fallUnder (jpId := jpId)
        have hs := he'.start_lt hbp.1
        exact .append (.of_plain (emitArgParallelMoves_plain hwf hnd hreg' hi) (Nat.le_of_lt hs))
          (hbp.2 (jps_cons ⟨hs, hnd, hreg'⟩ hj) he')
  | .jmp jpId args, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    rename_i cjp hfind
    have hmem := List.mem_of_find?_eq_some hfind
    split at h; · cases h
    cases hm : emitArgParallelMoves regMap _ _ with
    | error _ => rw [hm] at h; cases h
    | ok mi =>
      rw [hm] at h; dsimp only at h
      split at h
      · rename_i hf
        injection h with h; subst h
        refine ⟨fun hn => by subst hn; simp at hf, fun hj he => ?_⟩
        have hc := hj cjp hmem
        exact .of_plain (emitArgParallelMoves_plain hwf hc.nodup hc.regs hm) he.1
      · cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          injection h with h; subst h
          simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]
          refine ⟨fun _ => by omega, fun hj he => ?_⟩
          have hc := hj cjp hmem
          have hle := he.1
          refine .append (.of_plain (emitArgParallelMoves_plain hwf hc.nodup hc.regs hm) (by omega))
            ⟨ja_ok ?_, trivial⟩
          rw [jumpTargetPc_of_checked hoff]
          exact hc.target
  | .ifCond cond lhs rhs thenBranch elseBranch, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hc : emitCmpOperands regMap lhs rhs with
    | error _ => rw [hc] at h; cases h
    | ok t =>
      obtain ⟨pre, rL, src⟩ := t
      obtain ⟨hpre, hrL, hsrc⟩ := emitCmpOperands_plain hwf hc
      rw [hc] at h; dsimp only at h
      cases he : compileCode regMap jpMap _ _ elseBranch with
      | error _ => rw [he] at h; cases h
      | ok ei =>
        rw [he] at h; dsimp only at h
        cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          cases ht : compileCode regMap jpMap _ _ thenBranch with
          | error _ => rw [ht] at h; cases h
          | ok ti =>
            rw [ht] at h; dsimp only at h
            injection h with h; subst h
            have hep := compileCode_ok (n := n) elseBranch regMap jpMap _ _ ei hwf he
            have htp := compileCode_ok (n := n) thenBranch regMap jpMap _ _ ti hwf ht
            simp only [slotsLen_append, slotsLen_jccInsn]
            refine ⟨fun hf => by have := htp.1 hf; omega, fun hj hend => ?_⟩
            have e : pc + (slotsLen pre + 1 + slotsLen ei + slotsLen ti) =
                pc + slotsLen pre + 1 + slotsLen ei + slotsLen ti := by omega
            rw [e] at hend
            have hs := hend.start_lt htp.1
            refine .append (.append (.append (.of_plain hpre (by omega))
              ⟨jccInsn_ok hrL hsrc ?_, trivial⟩) ?_) ?_
            · rw [jumpTargetPc_fwd_of_checked hoff]; exact hs
            · simp only [slotsLen_append, slotsLen_jccInsn, ← Nat.add_assoc]
              exact hep.2 hj ⟨Nat.le_of_lt hs, fun hf => absurd rfl hf⟩
            · simp only [slotsLen_append, slotsLen_jccInsn, ← Nat.add_assoc]
              exact htp.2 hj hend
  | .casesTag scrut arms defaultArm, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hs : emitLoadArg 8 regMap scrut with
    | error _ => rw [hs] at h; cases h
    | ok si =>
      rw [hs] at h; dsimp only at h
      cases hd : compileCode regMap jpMap _ _ defaultArm with
      | error _ => rw [hd] at h; cases h
      | ok di =>
        rw [hd] at h; dsimp only at h
        cases ha : compileCasesArms regMap jpMap _ di arms with
        | error _ => rw [ha] at h; cases h
        | ok ai =>
          rw [ha] at h; dsimp only at h
          injection h with h; subst h
          have hdp := compileCode_ok (n := n) defaultArm regMap jpMap _ _ di hwf hd
          have hap := compileCasesArms_ok (n := n) arms regMap jpMap _ di ai hwf (hdp.1 rfl) ha
          rw [slotsLen_append]
          refine ⟨fun _ => by have := hap.1; omega, fun hj he => ?_⟩
          have hle := he.1
          refine .append (.of_plain (emitLoadArg_plain (by decide) hwf hs) (by omega)) ?_
          exact hap.2.2 hj (by omega) (fun hle' => hdp.2 hj ⟨hle', fun hf => absurd rfl hf⟩)
  | .abortWith errCode _, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [pure, Except.pure] at h
    injection h with h; subst h
    refine ⟨fun _ => by rw [slotsLen_append]; simp [Insn.slots], fun _ he => ?_⟩
    exact .of_plain (plain_append (emitLoadU64_plain errCode (by decide))
      (plain_singleton plain_exit)) he.1
  | .ret retVal _, regMap, jpMap, fall, pc, insns, hwf, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : emitLoadArg 0 regMap retVal with
    | error _ => rw [hr] at h; cases h
    | ok ri =>
      rw [hr] at h; dsimp only at h
      injection h with h; subst h
      refine ⟨fun _ => by rw [slotsLen_append]; simp [Insn.slots], fun _ he => ?_⟩
      exact .of_plain (plain_append (emitLoadArg_plain (by decide) hwf hr)
        (plain_singleton plain_exit)) he.1

theorem compileCasesArms_ok {n : Nat} :
    ∀ (arms : List (UInt64 × LcnfCode)) (regMap : RegMap) (jpMap : JpMap) (pc : Nat)
      (defInsns insns : List Insn),
      RegMapWf regMap → 0 < slotsLen defInsns →
      compileCasesArms regMap jpMap pc defInsns arms = .ok insns →
      0 < slotsLen insns ∧ casesHeaderSlots arms + slotsLen defInsns ≤ slotsLen insns ∧
      ((∀ c ∈ jpMap, JpOk n c) → pc + slotsLen insns ≤ n →
        (pc + casesHeaderSlots arms + slotsLen defInsns ≤ n →
          CodeOk n (pc + casesHeaderSlots arms) defInsns) →
        CodeOk n pc insns)
  | [], _, _, pc, defInsns, _, _, hpos, h => by
    unfold compileCasesArms at h
    dsimp only [pure, Except.pure] at h
    injection h with h; subst h
    refine ⟨hpos, by simp [casesHeaderSlots], fun _ hle hdef => ?_⟩
    exact hdef hle
  | (tagVal, armCode) :: rest, regMap, jpMap, pc, defInsns, insns, hwf, hpos, h => by
    unfold compileCasesArms at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : compileCasesArms regMap jpMap _ defInsns rest with
    | error _ => rw [hr] at h; cases h
    | ok ri =>
      rw [hr] at h; dsimp only at h
      cases hoff : checkedInt16Off _ with
      | error _ => rw [hoff] at h; cases h
      | ok off =>
        rw [hoff] at h; dsimp only at h
        cases ha : compileCode regMap jpMap _ _ armCode with
        | error _ => rw [ha] at h; cases h
        | ok ai =>
          rw [ha] at h; dsimp only at h
          injection h with h; subst h
          have hrp := compileCasesArms_ok (n := n) rest regMap jpMap _ defInsns ri hwf hpos hr
          have hap := compileCode_ok (n := n) armCode regMap jpMap _ _ ai hwf ha
          have hapos := hap.1 rfl
          simp only [slotsLen_append, slotsLen_emitCasesArmBranch, casesHeaderSlots]
          refine ⟨by omega, by have := hrp.2.1; omega, fun hj hle hdef => ?_⟩
          refine .append (.append (emitCasesArmBranch_ok hoff (by omega)) ?_) ?_
          · rw [slotsLen_emitCasesArmBranch]
            refine hrp.2.2 hj (by omega) (fun hle' => ?_)
            have := hdef (by omega)
            rw [← Nat.add_assoc] at this
            exact this
          · simp only [slotsLen_append, slotsLen_emitCasesArmBranch, ← Nat.add_assoc]
            exact hap.2 hj ⟨by omega, fun hf => absurd rfl hf⟩
end

/-! ## 5. The lifted program -/

private theorem array_set_bang_true_preserves_true (a : Array Bool) (p : Nat)
    (h0 : a[0]! = true) : (a.set! p true)[0]! = true := by
  by_cases hp : p = 0
  · subst hp
    by_cases hsz : 0 < a.size
    · exact getElem_bang_set_bang_self a 0 true hsz
    · have hnoop : a.set! 0 true = a := by
        rw [Array.set!_eq_setIfInBounds]
        unfold Array.setIfInBounds
        simp [hsz]
      rw [hnoop]; exact h0
  · rw [getElem_bang_set_bang_ne a p 0 true hp]; exact h0

private theorem mark_preserves_zero (numSlots : Nat) (a : Array Bool) (p : Nat)
    (h0 : a[0]! = true) : (if p < numSlots then a.set! p true else a)[0]! = true := by
  split
  · exact array_set_bang_true_preserves_true a p h0
  · exact h0

private theorem computeLeaders_go_preserves_zero (insns : Array (Option Insn)) (i : Nat)
    (init : Array Bool) (h0 : init[0]! = true) :
    (computeLeaders.go insns i init)[0]! = true := by
  induction i with
  | zero => exact h0
  | succ k ih =>
    change (
      let acc := computeLeaders.go insns k init
      if hk : k < insns.size then
        match insns[k] with
        | none => acc
        | some insn =>
          let mark (a : Array Bool) (p : Nat) : Array Bool :=
            if p < insns.size then a.set! p true else a
          match insn with
          | .ja off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
          | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .callImm tgt =>
            mark (mark acc tgt) (k + 1)
          | .callSyscall _ | .callReg _ | .exit =>
            mark acc (k + 1)
          | _ => acc
      else acc)[0]! = true
    dsimp only
    split
    · cases insns[k] with
      | none => exact ih
      | some insn =>
        cases insn <;> dsimp only
        all_goals first
          | exact ih
          | exact mark_preserves_zero _ _ _ ih
          | exact mark_preserves_zero _ _ _ (mark_preserves_zero _ _ _ ih)
    · exact ih

private theorem computeLeaders_zero_true (insns : Array (Option Insn)) (hpos : 0 < insns.size) :
    (computeLeaders insns)[0]! = true := by
  unfold computeLeaders
  dsimp only
  have hinit : (if insns.size > 0 then (Array.replicate insns.size false).set! 0 true else #[])[0]! = true := by
    simp only [hpos, ↓reduceIte]
    exact getElem_bang_set_bang_self (Array.replicate insns.size false) 0 true (by simp [hpos])
  exact computeLeaders_go_preserves_zero insns insns.size _ hinit

private theorem initParamRegMapAux_wf :
    ∀ (base : Nat) (ids : List Nat), base + ids.length ≤ 7 → RegMapWf (initParamRegMapAux base ids)
  | _, [], _ => fun _ h => by cases h
  | base, id :: rest, hle => fun p hp => by
    simp only [List.length_cons] at hle
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only
      rw [uint8_ofNat_toNat_lt (by omega)]
      omega
    · exact initParamRegMapAux_wf (base + 1) rest (by omega) p hp'

/-- **Compiled LCNF programs satisfy the backend contract.** The lifted program is `TargetIrWf`,
    and the program has no internal call. -/
theorem compileLcnfToSbpf_ir_props (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg) :
    TargetIrWf (liftVerifiedProgram sbpfProg) ∧
    (∀ pc tgt, pc < sbpfProg.numSlots → sbpfProg.insns[pc]! = some (.callImm tgt) → tgt < 2 ^ 32) ∧
    (∀ pc r, pc < sbpfProg.numSlots → sbpfProg.insns[pc]! ≠ some (.callReg r)) := by
  unfold compileLcnfToSbpf at hcomp
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hcomp
  split at hcomp; · cases hcomp
  split at hcomp; · cases hcomp
  rename_i hlen
  cases hc : compileCode (initParamRegMapAux 1 (manyParamIds f.params)) [] none 0 f.body with
  | error _ => rw [hc] at hcomp; cases hcomp
  | ok insns =>
    rw [hc] at hcomp; dsimp only at hcomp
    split at hcomp; · cases hcomp
    rename_i hsz
    injection hcomp with hcomp; subst hcomp
    have hsize : (flattenInsns insns).size = slotsLen insns := flattenInsns_size insns
    have hok := compileCode_ok (n := slotsLen insns) f.body _ [] none 0 insns
      (initParamRegMapAux_wf 1 _ (by omega)) hc
    have hcode : CodeOk (slotsLen insns) 0 insns :=
      hok.2 (fun _ h => by cases h) ⟨by omega, fun h => absurd rfl h⟩
    have hpos : 0 < (flattenInsns insns).size := by have := hok.1 rfl; omega
    have hat : ∀ pc i, (buildVerifiedProgram insns).insns[pc]! = some i →
        InsnOk (slotsLen insns) pc i := fun pc i h => by
      have := hcode.at pc i h
      rwa [Nat.zero_add] at this
    refine ⟨{
      toPackedIrWf := liftVerifiedProgram_wf_of_bounds (buildVerifiedProgram insns) hpos
        (computeLeaders_zero_true (flattenInsns insns) hpos)
      operands := fun pc hpc => ?_
      frames := fun q hq => liftVerifiedProgramWithRaw_frameOps _ _ q hq
      rawOps := fun ⟨pc, r, hpc, h⟩ => by
        rw [liftVerifiedProgram_getSlot _ pc hpc] at h
        cases hi : (buildVerifiedProgram insns).insns[pc]! with
        | none => rw [hi] at h; cases h
        | some i =>
          have hn := (hat pc i hi).noCall.2
          rw [hi] at h
          cases i <;> first | exact absurd rfl (hn _) | cases h
      slots_lt := by show (flattenInsns insns).size < 2 ^ 23; omega
      noGaps := rfl
      callDepth_lt := by show (64 : Nat) < 2 ^ 31; decide
      frameSize_lt := by show (4096 : Nat) < 2 ^ 31; decide }, ?_, ?_⟩
    · rw [liftVerifiedProgram_getSlot _ pc hpc]
      show (match (buildVerifiedProgram insns).insns[pc]! with
        | none => IrOpView.empty
        | some insn => IrOpView.ofInsn insn).operandOk .v3 (flattenInsns insns).size pc = true
      rw [hsize]
      cases hi : (buildVerifiedProgram insns).insns[pc]! with
      | none => rfl
      | some i => exact (hat pc i hi).operands
    · intro pc tgt _ h
      exact absurd rfl ((hat pc _ h).noCall.1 tgt)
    · intro pc r _ h
      exact (hat pc _ h).noCall.2 r rfl

#trjitt_verify_axioms compileCode_ok
#trjitt_verify_axioms compileLcnfToSbpf_ir_props

end Trjitt.Lcnf
