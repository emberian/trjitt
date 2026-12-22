import Trjitt.Lcnf.LowerToSbpf.Compile

/-!
# Execution combinators and the emitter lemmas

`CodeAt prog pc code` says `code` sits in `prog` at `pc`. `ExecSteps` runs straight-line code for
a fixed number of steps to a state satisfying a predicate; `ReachesHalt` runs to a halt.
`stepInsn_at` unfolds one step. The lemmas here run `emitLoadU64`, `emitLoadArg` and the
parallel moves `emitArgParallelMoves` (the bridge from `Trjitt.Lcnf.ParallelMoves` to
`Sbpf.runFuel`).
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf
open Trjitt.Lcnf.ParallelMoves

/-! ### 5. Low-Level Arithmetic, `CodeAt`, `ExecSteps`, and `ReachesHalt` Combinators -/

private theorem int64_not_le_zero_of_pos {c : Int64} (h : (1 : Int) ≤ c.toInt) : ¬ (c ≤ 0) := by
  intro hle
  have hleInt : c.toInt ≤ (0 : Int64).toInt := Int64.le_iff_toInt_le.mp hle
  have h0 : (0 : Int64).toInt = 0 := rfl
  omega

private theorem int64_sub_one_toInt {c : Int64} (h : (1 : Int) ≤ c.toInt) :
    (c - 1).toInt = c.toInt - 1 := by
  have hlt := c.toInt_lt
  have hle := c.le_toInt
  have h1 : (1 : Int64).toInt = 1 := rfl
  rw [Int64.toInt_sub, h1]
  have hge : (- (2 ^ 63 : Int)) ≤ c.toInt - 1 := by omega
  have hhi : c.toInt - 1 < (2 ^ 63 : Int) := by omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int16_toInt_ofInt_in_range {d : Int} (hlo : -32768 ≤ d) (hhi : d ≤ 32767) :
    (Int16.ofInt d).toInt = d := by
  rw [Int16.toInt_ofInt]
  have hsz : (Int16.size : Int) = 65536 := rfl
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem checkedInt16Off_toInt {d : Int} {off : Int16}
    (h : checkedInt16Off d = .ok off) : off.toInt = d := by
  unfold checkedInt16Off at h
  split at h
  · rename_i hr
    injection h with h; subst h
    exact int16_toInt_ofInt_in_range hr.1 hr.2
  · cases h

theorem jumpTargetPc_of_checked {pc tgt : Nat} {off : Int16}
    (h : checkedInt16Off ((tgt : Int) - ((pc : Int) + 1)) = .ok off) :
    jumpTargetPc pc off = tgt := by
  have hoff := checkedInt16Off_toInt h
  unfold jumpTargetPc
  rw [hoff]
  have : (pc : Int) + 1 + ((tgt : Int) - ((pc : Int) + 1)) = (tgt : Int) := by omega
  rw [this]
  rfl

theorem jumpTargetPc_fwd_of_checked {pc skip : Nat} {off : Int16}
    (h : checkedInt16Off (skip : Int) = .ok off) :
    jumpTargetPc pc off = pc + 1 + skip := by
  have hoff := checkedInt16Off_toInt h
  unfold jumpTargetPc
  rw [hoff]
  have : (pc : Int) + 1 + (skip : Int) = ((pc + 1 + skip : Nat) : Int) := by omega
  rw [this]
  rfl

theorem jumpTargetPc_one (pc : Nat) : jumpTargetPc pc (1 : Int16) = pc + 2 := by
  unfold jumpTargetPc
  have h1 : (1 : Int16).toInt = 1 := rfl
  rw [h1]
  have : (pc : Int) + 1 + 1 = ((pc + 2 : Nat) : Int) := by omega
  rw [this]
  rfl

theorem uint8_ofNat_toNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem reg0_toNat : (0 : Reg).toNat = 0 := rfl
theorem reg8_toNat : (8 : Reg).toNat = 8 := rfl
theorem reg9_toNat : (9 : Reg).toNat = 9 := rfl
theorem reg10_toNat : (10 : Reg).toNat = 10 := rfl

attribute [local simp] reg0_toNat reg8_toNat reg9_toNat reg10_toNat

theorem emitLoadU64_length (dst : Reg) (v : UInt64) :
    (emitLoadU64 dst v).length = 1 := by
  unfold emitLoadU64; dsimp only; split <;> rfl

/-- `code` is laid out in `prog.insns` slot by slot starting at `pc0`. -/
def CodeAt (prog : VerifiedProgram) (pc0 : Nat) (code : List Insn) : Prop :=
  prog.version = .v3 ∧
  prog.cfg.enableStackFrameGaps = false ∧
  prog.numSlots = prog.insns.size ∧
  pc0 + slotsLen code ≤ prog.numSlots ∧
  ∀ i (hi : i < slotsLen code),
    prog.insns[pc0 + i]! = (flattenInsns code)[i]!

theorem CodeAt.noGaps {prog : VerifiedProgram} {pc0 : Nat} {code : List Insn}
    (h : CodeAt prog pc0 code) : prog.cfg.enableStackFrameGaps = false := h.2.1

theorem CodeAt.of_build (code : List Insn) :
    CodeAt (buildVerifiedProgram code) 0 code := by
  refine ⟨rfl, rfl, rfl, by simp [buildVerifiedProgram, flattenInsns_size], ?_⟩
  intro i _
  simp [buildVerifiedProgram]

private theorem array_getElem_bang_append_left {α : Type} [Inhabited α]
    (a b : Array α) {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have hi' : i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [getElem!_pos (a ++ b) i hi', getElem!_pos a i hi, Array.getElem_append_left hi]

private theorem array_getElem_bang_append_right {α : Type} [Inhabited α]
    (a b : Array α) {i : Nat} (hi : i < b.size) :
    (a ++ b)[a.size + i]! = b[i]! := by
  have h1 : a.size + i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [getElem!_pos (a ++ b) (a.size + i) h1, getElem!_pos b i hi]
  rw [Array.getElem_append_right (by omega)]
  simp

theorem CodeAt.split_append {prog : VerifiedProgram} {pc0 : Nat} {a b : List Insn}
    (h : CodeAt prog pc0 (a ++ b)) :
    CodeAt prog pc0 a ∧ CodeAt prog (pc0 + slotsLen a) b := by
  obtain ⟨hv, hgap, hnum, hle, hget⟩ := h
  rw [slotsLen_append] at hle
  refine ⟨⟨hv, hgap, hnum, by omega, ?_⟩, ⟨hv, hgap, hnum, by omega, ?_⟩⟩
  · intro i hi
    have h1 := hget i (by rw [slotsLen_append]; omega)
    rw [flattenInsns_append, array_getElem_bang_append_left _ _ (by rw [flattenInsns_size]; exact hi)] at h1
    exact h1
  · intro i hi
    have h1 := hget (slotsLen a + i) (by rw [slotsLen_append]; omega)
    rw [← Nat.add_assoc] at h1
    rw [flattenInsns_append] at h1
    have hsz : (flattenInsns a).size = slotsLen a := flattenInsns_size a
    rw [← hsz] at h1
    rw [array_getElem_bang_append_right (flattenInsns a) (flattenInsns b) (by rw [flattenInsns_size]; exact hi)] at h1
    rw [hsz] at h1
    exact h1

theorem CodeAt.head {prog : VerifiedProgram} {pc0 : Nat} {i : Insn} {rest : List Insn}
    (h : CodeAt prog pc0 (i :: rest)) :
    prog.version = .v3 ∧
    pc0 < prog.numSlots ∧
    prog.insns[pc0]! = some i ∧
    CodeAt prog (pc0 + i.slots) rest := by
  have hsp := CodeAt.split_append (a := [i]) (b := rest) (by simpa using h)
  obtain ⟨hv, _, hnum, hle, hget⟩ := hsp.1
  have hpos : 0 < i.slots := by cases i <;> simp [Insn.slots]
  have h0 := hget 0 (by simp [hpos])
  have hflat : (flattenInsns [i])[0]! = some i := by
    cases i <;> rfl
  rw [Nat.add_zero, hflat] at h0
  refine ⟨hv, by simp at hle; omega, h0, by simpa using hsp.2⟩

theorem CodeAt.singleton {prog : VerifiedProgram} {pc0 : Nat} {i : Insn}
    (h : CodeAt prog pc0 [i]) :
    prog.version = .v3 ∧ pc0 < prog.numSlots ∧ prog.insns[pc0]! = some i := by
  have hd := CodeAt.head h
  exact ⟨hd.1, hd.2.1, hd.2.2.1⟩

@[simp] theorem length_emitLoadU64 (dst : Reg) (v : UInt64) : (emitLoadU64 dst v).length = 1 := by
  unfold emitLoadU64
  by_cases h : sext32To64 (Int32.ofUInt32 v.toUInt32) == v <;> simp [h]

@[simp] theorem length_emitPostFix : ∀ pf : List (Reg × PostFixOp), (emitPostFix pf).length = pf.length
  | [] => rfl
  | (_, .copyFrom _) :: rest => by simp [emitPostFix, length_emitPostFix rest]
  | (_, .loadImm _) :: rest => by simp [emitPostFix, length_emitPostFix rest]; omega

theorem length_le_slotsLen : ∀ l : List Insn, l.length ≤ slotsLen l
  | [] => Nat.le_refl 0
  | i :: is => by
    have := length_le_slotsLen is
    have := Insn.slots_pos i
    simp only [List.length_cons, slotsLen_cons]; omega

theorem CodeAt.length_le {prog : VerifiedProgram} {pc0 : Nat} {code : List Insn}
    (h : CodeAt prog pc0 code) : code.length ≤ prog.numSlots := by
  have := length_le_slotsLen code
  have := h.2.2.2.1
  omega

/-- The step bound of one evaluation step: the instructions of one node, then the rest. -/
private theorem steps_le_succ_mul {a b n f : Nat} (ha : a ≤ n) (hb : b ≤ f * n) :
    a + b ≤ (f + 1) * n := by
  rw [Nat.succ_mul]; omega

/-- Straight-line deterministic multi-step execution combinator (`ExecSteps`). -/
def ExecSteps (prog : VerifiedProgram) (k : Nat) (st : VmState) (P : VmState → Prop) : Prop :=
  (k : Int) ≤ st.cu.toInt →
  ∃ st', P st' ∧
    st'.cu.toInt = st.cu.toInt - (k : Int) ∧
    st'.regs.size = st.regs.size ∧
    st'.frames = st.frames ∧
    ∀ n, Sbpf.runFuel prog defaultSyscallHandler (k + n) st =
         Sbpf.runFuel prog defaultSyscallHandler n st'

/-- Terminating execution combinator (`ReachesHalt`). -/
def ReachesHalt (prog : VerifiedProgram) (steps : Nat) (st : VmState)
    (code : ExitCode) (pred : VmState → Prop) : Prop :=
  ∀ fuel, steps ≤ fuel → (steps : Int) ≤ st.cu.toInt →
    ∃ st', Sbpf.runFuel prog defaultSyscallHandler fuel st = .halt code st' ∧ pred st'

theorem ExecSteps.refl (prog : VerifiedProgram) (st : VmState)
    {P : VmState → Prop} (hP : P st) :
    ExecSteps prog 0 st P := fun _ =>
  ⟨st, hP, by omega, rfl, rfl, fun n => by simp⟩

theorem ExecSteps.weaken {prog : VerifiedProgram} {k : Nat} {st : VmState}
    {P Q : VmState → Prop} (h : ExecSteps prog k st P) (himp : ∀ s, P s → Q s) :
    ExecSteps prog k st Q := fun hcu => by
  obtain ⟨st', hP, h1, h2, h3, h4⟩ := h hcu
  exact ⟨st', himp st' hP, h1, h2, h3, h4⟩

theorem ExecSteps.trans {prog : VerifiedProgram} {k1 k2 : Nat} {st : VmState}
    {P1 P2 : VmState → Prop}
    (h1 : ExecSteps prog k1 st P1)
    (h2 : ∀ st1, P1 st1 → st1.regs.size = st.regs.size → st1.frames = st.frames →
      ExecSteps prog k2 st1 P2) :
    ExecSteps prog (k1 + k2) st P2 := fun hcu => by
  obtain ⟨st1, hP1, hcu1, hsz1, hfr1, hrun1⟩ := h1 (by omega)
  obtain ⟨st2, hP2, hcu2, hsz2, hfr2, hrun2⟩ := h2 st1 hP1 hsz1 hfr1 (by omega)
  refine ⟨st2, hP2, by omega, hsz2.trans hsz1, hfr2.trans hfr1, fun n => ?_⟩
  rw [Nat.add_assoc, hrun1 (k2 + n), hrun2 n]

theorem ExecSteps.then_halt {prog : VerifiedProgram} {k1 k2 : Nat} {st : VmState}
    {P1 : VmState → Prop} {code : ExitCode} {pred : VmState → Prop}
    (h1 : ExecSteps prog k1 st P1)
    (h2 : ∀ st1, P1 st1 → st1.regs.size = st.regs.size → st1.frames = st.frames →
      ReachesHalt prog k2 st1 code pred) :
    ReachesHalt prog (k1 + k2) st code pred := fun fuel hfuel hcu => by
  obtain ⟨st1, hP1, hcu1, hsz1, hfr1, hrun1⟩ := h1 (by omega)
  have hrem : k1 + (fuel - k1) = fuel := by omega
  rw [← hrem, hrun1 (fuel - k1)]
  exact h2 st1 hP1 hsz1 hfr1 (fuel - k1) (by omega) (by omega)

theorem ExecSteps.step1 {prog : VerifiedProgram} {st : VmState} {insn : Insn}
    (hpc : st.pc < prog.numSlots) (hinsn : prog.insns[st.pc]! = some insn)
    {st' : VmState} {P : VmState → Prop}
    (hstep : ∀ hcu : (1 : Int) ≤ st.cu.toInt,
      stepInsn prog defaultSyscallHandler st = .cont st' ∧
      st'.cu = st.cu - 1 ∧ st'.regs.size = st.regs.size ∧ st'.frames = st.frames ∧ P st') :
    ExecSteps prog 1 st P := fun hcu => by
  obtain ⟨hs, hcu', hsz, hfr, hP⟩ := hstep hcu
  refine ⟨st', hP, by rw [hcu']; exact int64_sub_one_toInt hcu, hsz, hfr, fun n => ?_⟩
  have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
  rw [h1n]
  simp [Sbpf.runFuel, hs]

theorem ReachesHalt.step1 {prog : VerifiedProgram} {st : VmState} {code : ExitCode}
    {pred : VmState → Prop}
    (hstep : ∀ hcu : (1 : Int) ≤ st.cu.toInt,
      ∃ st', stepInsn prog defaultSyscallHandler st = .halt code st' ∧ pred st') :
    ReachesHalt prog 1 st code pred := fun fuel hfuel hcu => by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨st', hs, hpred⟩ := hstep hcu
  exact ⟨st', by simp [Sbpf.runFuel, hs], hpred⟩

/-- Unfold `stepInsn` when `1 ≤ st.cu.toInt`, `st.pc < prog.numSlots`, and `prog.insns[st.pc]! = some insn`. -/
theorem stepInsn_at {prog : VerifiedProgram} {st : VmState} {insn : Insn}
    (hcu : (1 : Int) ≤ st.cu.toInt) (hpc : st.pc < prog.numSlots)
    (hinsn : prog.insns[st.pc]! = some insn) :
    stepInsn prog defaultSyscallHandler st =
      let st1 := { st with cu := st.cu - 1 }
      let nextPc := st.pc + insn.slots
      match insn with
      | .alu64Imm op dst imm =>
        let b := sext32To64 imm
        match evalAlu64 prog.version op true (st1.getReg dst) b with
        | none => .halt .divByZeroOrOverflow { st1 with faultKind := divFaultKind64 op (st1.getReg dst) b }
        | some v => .cont { st1.setReg dst v with pc := nextPc }
      | .alu64Reg op dst src =>
        match evalAlu64 prog.version op false (st1.getReg dst) (st1.getReg src) with
        | none => .halt .divByZeroOrOverflow { st1 with faultKind := divFaultKind64 op (st1.getReg dst) (st1.getReg src) }
        | some v => .cont { st1.setReg dst v with pc := nextPc }
      | .alu32Imm op dst imm =>
        let b := sext32To64 imm
        match evalAlu32 prog.version op true (st1.getReg dst) b with
        | none => .halt .divByZeroOrOverflow { st1 with faultKind := divFaultKind32 op (st1.getReg dst) b }
        | some v => .cont { st1.setReg dst v with pc := nextPc }
      | .alu32Reg op dst src =>
        match evalAlu32 prog.version op false (st1.getReg dst) (st1.getReg src) with
        | none => .halt .divByZeroOrOverflow { st1 with faultKind := divFaultKind32 op (st1.getReg dst) (st1.getReg src) }
        | some v => .cont { st1.setReg dst v with pc := nextPc }
      | .endian k dst =>
        .cont { st1.setReg dst (evalEndian k (st1.getReg dst)) with pc := nextPc }
      | .lddw dst imm =>
        .cont { st1.setReg dst imm with pc := nextPc }
      | .ldx w dst src off =>
        let addr := st1.getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)
        match st1.mem.loadWithCfg prog.cfg w addr with
        | none =>
          let fk := if st1.mem.stack.isStackGapFault prog.cfg addr w.bytes
                    then FAULT_STACK_GAP_AV else FAULT_LOAD_AV
          .halt .accessViolation { st1 with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }
        | some v => .cont { st1.setReg dst v with pc := nextPc }
      | .stx w dst src off =>
        let addr := st1.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)
        match st1.mem.storeWithCfg prog.cfg w addr (st1.getReg src) with
        | none =>
          let fk := if st1.mem.stack.isStackGapFault prog.cfg addr w.bytes
                    then FAULT_STACK_GAP_AV else FAULT_STORE_AV
          .halt .accessViolation { st1 with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }
        | some mem' => .cont { st1 with mem := mem', pc := nextPc }
      | .stImm w dst off imm =>
        let addr := st1.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)
        match st1.mem.storeWithCfg prog.cfg w addr (sext32To64 imm) with
        | none =>
          let fk := if st1.mem.stack.isStackGapFault prog.cfg addr w.bytes
                    then FAULT_STACK_GAP_AV else FAULT_STORE_AV
          .halt .accessViolation { st1 with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }
        | some mem' => .cont { st1 with mem := mem', pc := nextPc }
      | .ja off =>
        .cont { st1 with pc := jumpTargetPc st1.pc off }
      | .jcc64Imm cond dst off imm =>
        let taken := evalJcc64 cond (st1.getReg dst) (sext32To64 imm)
        .cont { st1 with pc := if taken then jumpTargetPc st1.pc off else nextPc }
      | .jcc64Reg cond dst src off =>
        let taken := evalJcc64 cond (st1.getReg dst) (st1.getReg src)
        .cont { st1 with pc := if taken then jumpTargetPc st1.pc off else nextPc }
      | .jcc32Imm cond dst off imm =>
        let taken := evalJcc32 cond (st1.getReg dst) (sext32To64 imm)
        .cont { st1 with pc := if taken then jumpTargetPc st1.pc off else nextPc }
      | .jcc32Reg cond dst src off =>
        let taken := evalJcc32 cond (st1.getReg dst) (st1.getReg src)
        .cont { st1 with pc := if taken then jumpTargetPc st1.pc off else nextPc }
      | .callImm tgt =>
        if tgt ≥ prog.numSlots || prog.insns[tgt]!.isNone then
          .halt .invalidCallTarget { st1 with faultKind := FAULT_UNSUPPORTED_INSN }
        else if st1.frames.size + 1 ≥ prog.cfg.maxCallDepth then .halt .callDepthExceeded st1
        else
          let frame : CallFrame := {
            savedR6 := st1.getReg 6, savedR7 := st1.getReg 7, savedR8 := st1.getReg 8,
            savedR9 := st1.getReg 9, savedR10 := st1.getReg 10, returnPc := nextPc }
          let bump := callFrameBump prog.version prog.cfg
          .cont { st1.setReg 10 (st1.getReg 10 + bump) with frames := st1.frames.push frame, pc := tgt }
      | .callSyscall hash =>
        match defaultSyscallHandler hash { st1 with pc := nextPc } with
        | .cont st' => .cont st'
        | .halt c st' => .halt c { st' with pc := st1.pc }
      | .callReg r =>
        if st1.frames.size + 1 ≥ prog.cfg.maxCallDepth then .halt .callDepthExceeded st1
        else
          let vaddr := st1.getReg r
          if vaddr < prog.cfg.textVaddr then .halt .invalidCallTarget st1
          else
            let tgt := (vaddr - prog.cfg.textVaddr).toNat / 8
            if tgt ≥ prog.numSlots then .halt .invalidCallTarget st1
            else
              let frame : CallFrame := {
                savedR6 := st1.getReg 6, savedR7 := st1.getReg 7, savedR8 := st1.getReg 8,
                savedR9 := st1.getReg 9, savedR10 := st1.getReg 10, returnPc := nextPc }
              let bump := callFrameBump prog.version prog.cfg
              .cont { st1.setReg 10 (st1.getReg 10 + bump) with frames := st1.frames.push frame, pc := tgt }
      | .exit =>
        if st1.frames.size > 0 then
          let frame := st1.frames.back!
          let st' := st1.setReg 6 frame.savedR6 |>.setReg 7 frame.savedR7 |>.setReg 8 frame.savedR8
            |>.setReg 9 frame.savedR9 |>.setReg 10 frame.savedR10
          .cont { st' with frames := st1.frames.pop, pc := frame.returnPc }
        else
          .halt .ok st1 := by
  have hncu : ¬ (st.cu ≤ 0) := int64_not_le_zero_of_pos hcu
  have hnpc : ¬ (st.pc ≥ prog.numSlots) := Nat.not_le.mpr hpc
  unfold stepInsn
  simp only [hncu, hnpc, ↓reduceIte, hinsn]
  cases insn <;> rfl

/-! ### 6. Correctness of Basic Emitters (`emitLoadU64`, `emitLoadArg`, `emitManyRhs`) -/

theorem exec_emitLoadU64 {prog : VerifiedProgram} {st : VmState}
    {dst : Reg} {v : UInt64}
    (hcode : CodeAt prog st.pc (emitLoadU64 dst v))
    (hdst : dst.toNat < st.regs.size) :
    ExecSteps prog 1 st (fun st' =>
      st'.pc = st.pc + slotsLen (emitLoadU64 dst v) ∧
      st'.mem = st.mem ∧
      st'.getReg dst = v ∧
      ∀ r, r ≠ dst → st'.getReg r = st.getReg r) := by
  unfold emitLoadU64 at hcode ⊢
  dsimp only at hcode ⊢
  cases hsext : (sext32To64 (Int32.ofUInt32 v.toUInt32) == v) with
  | true =>
    simp only [hsext, ↓reduceIte] at hcode ⊢
    obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
    have hv : sext32To64 (Int32.ofUInt32 v.toUInt32) = v := beq_iff_eq.mp hsext
    refine ExecSteps.step1 hpc hinsn (st' := { (({ st with cu := st.cu - 1 } : VmState).setReg dst v) with pc := st.pc + 1 }) ?_
    intro hcu
    have hs := stepInsn_at hcu hpc hinsn
    simp only [evalAlu64, hv] at hs
    refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, rfl, rfl, ?_, ?_⟩
    · exact vmState_getReg_setReg_self _ dst v hdst
    · intro r hr; exact vmState_getReg_setReg_ne _ dst r v hr
  | false =>
    simp only [hsext, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
    refine ExecSteps.step1 hpc hinsn (st' := { (({ st with cu := st.cu - 1 } : VmState).setReg dst v) with pc := st.pc + 2 }) ?_
    intro hcu
    have hs := stepInsn_at hcu hpc hinsn
    refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, rfl, rfl, ?_, ?_⟩
    · exact vmState_getReg_setReg_self _ dst v hdst
    · intro r hr; exact vmState_getReg_setReg_ne _ dst r v hr

/-- Register-file agreement between imperative scalar environment `impEnv`, `regMap`, and `VmState`. -/
def RegsAgree (impEnv : ImpEnv) (regMap : RegMap) (vm : VmState) : Prop :=
  ∀ id r, regMapLookup regMap id = some r →
    ∃ v, impEnv id = some v ∧ vm.getReg r = v

/-- Every register bound in `regMap` lies in `r0..r6`. -/
def RegMapWf (regMap : RegMap) : Prop :=
  ∀ p ∈ regMap, p.2.toNat < 7

theorem regMapLookup_mem {m : RegMap} {id : Nat} {r : Reg}
    (h : regMapLookup m id = some r) : (id, r) ∈ m := by
  unfold regMapLookup at h
  cases hf : m.find? (fun p => p.1 == id) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp1 : p.1 = id := by simpa using List.find?_some hf
    cases p; simp only at hp1 h; subst hp1; subst h; exact hmem

theorem regMapLookup_lt7 {m : RegMap} (hwf : RegMapWf m) {id : Nat} {r : Reg}
    (h : regMapLookup m id = some r) : r.toNat < 7 :=
  hwf (id, r) (regMapLookup_mem h)

theorem regMapLookup_filter_key (m : RegMap) (pred : Nat → Bool) (id : Nat) (r : Reg)
    (h : regMapLookup (m.filter (fun p => pred p.1)) id = some r) :
    pred id = true ∧ regMapLookup m id = some r := by
  induction m with
  | nil => simp [regMapLookup] at h
  | cons hd tl ih =>
    unfold regMapLookup at h ih ⊢
    simp only [List.filter_cons, List.find?] at h ⊢
    cases hpred : pred hd.1 with
    | true =>
      simp only [hpred, ↓reduceIte, List.find?] at h
      cases hmatch : (hd.1 == id) with
      | true =>
        have hid : hd.1 = id := beq_iff_eq.mp hmatch
        subst hid
        simp only [hmatch] at h ⊢
        exact ⟨hpred, h⟩
      | false =>
        simp only [hmatch] at h ⊢
        exact ih h
    | false =>
      simp only [hpred, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hpId, htl⟩ := ih h
      cases hmatch : (hd.1 == id) with
      | true =>
        have hid : hd.1 = id := beq_iff_eq.mp hmatch
        rw [hid, hpId] at hpred
        cases hpred
      | false =>
        simp only [hmatch]
        exact ⟨hpId, htl⟩

theorem regMapLookup_cons_ne {id k : Nat} {r : Reg} {m : RegMap} (hne : id ≠ k) :
    regMapLookup ((k, r) :: m) id = regMapLookup m id := by
  have hbeq : (k == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  simp [regMapLookup, hbeq]

theorem exec_emitLoadArg {prog : VerifiedProgram} {st : VmState}
    {impEnv : ImpEnv} {regMap : RegMap} {dst : Reg} {a : LcnfArg} {insns : List Insn} {v : UInt64}
    (hagree : RegsAgree impEnv regMap st)
    (heval : evalImpArg impEnv a = some v)
    (hemit : emitLoadArg dst regMap a = .ok insns)
    (hcode : CodeAt prog st.pc insns)
    (hdst : dst.toNat < st.regs.size) :
    ExecSteps prog insns.length st (fun st' =>
      st'.pc = st.pc + slotsLen insns ∧
      st'.mem = st.mem ∧
      st'.getReg dst = v ∧
      ∀ r, r ≠ dst → st'.getReg r = st.getReg r) := by
  cases a with
  | var id =>
    simp only [emitLoadArg] at hemit
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu] at hemit
    | some r =>
      simp only [hlu] at hemit
      obtain ⟨v', hv', hreg⟩ := hagree id r hlu
      simp only [evalImpArg] at heval
      rw [hv', Option.some.injEq] at heval
      subst heval
      by_cases hrd : r = dst
      · subst hrd
        simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hemit
        subst hemit
        exact ExecSteps.refl prog st ⟨by simp, rfl, hreg, fun _ _ => rfl⟩
      · have hbeq : (r == dst) = false := beq_eq_false_iff_ne.mpr hrd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hemit
        subst hemit
        obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
        refine ExecSteps.step1 hpc hinsn (st' := { (({ st with cu := st.cu - 1 } : VmState).setReg dst (st.getReg r)) with pc := st.pc + 1 }) ?_
        intro hcu
        have hs := stepInsn_at hcu hpc hinsn
        simp only [evalAlu64] at hs
        refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, rfl, rfl, ?_, ?_⟩
        · rw [← hreg]; exact vmState_getReg_setReg_self _ dst _ hdst
        · intro r' hr'; exact vmState_getReg_setReg_ne _ dst r' _ hr'
  | litU64 u =>
    simp only [emitLoadArg, pure, Except.pure, Except.ok.injEq] at hemit
    simp only [evalImpArg, Option.some.injEq] at heval
    subst hemit; subst heval
    have hlen1 : (emitLoadU64 dst u).length = 1 := by
      exact emitLoadU64_length _ _
    rw [hlen1]
    exact exec_emitLoadU64 hcode hdst
  | erased => simp [emitLoadArg] at hemit

/-- One step of an instruction that writes `v` into `d` and moves to `p`. -/
theorem ExecSteps.step_setReg {prog : VerifiedProgram} {st : VmState} {insn : Insn}
    {d : Reg} {v : UInt64} {p : Nat}
    (hpc : st.pc < prog.numSlots) (hinsn : prog.insns[st.pc]! = some insn)
    (hd : d.toNat < st.regs.size)
    (hs : (1 : Int) ≤ st.cu.toInt → stepInsn prog defaultSyscallHandler st =
      .cont { (({ st with cu := st.cu - 1 } : VmState).setReg d v) with pc := p }) :
    ExecSteps prog 1 st (fun st' => st'.pc = p ∧ st'.mem = st.mem ∧ st'.getReg d = v ∧
      ∀ r, r ≠ d → st'.getReg r = st.getReg r) :=
  ExecSteps.step1 hpc hinsn
    (st' := { (({ st with cu := st.cu - 1 } : VmState).setReg d v) with pc := p }) fun hcu =>
    ⟨hs hcu, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, rfl, rfl,
      vmState_getReg_setReg_self _ d v hd, fun r hr => vmState_getReg_setReg_ne _ d r v hr⟩

/-- One step of an instruction that writes no register and moves to `p`. -/
theorem ExecSteps.step_jump {prog : VerifiedProgram} {st : VmState} {insn : Insn} {p : Nat}
    (hpc : st.pc < prog.numSlots) (hinsn : prog.insns[st.pc]! = some insn)
    (hs : (1 : Int) ≤ st.cu.toInt → stepInsn prog defaultSyscallHandler st =
      .cont { st with cu := st.cu - 1, pc := p }) :
    ExecSteps prog 1 st (fun st' => st'.pc = p ∧ st'.mem = st.mem ∧
      ∀ r, st'.getReg r = st.getReg r) :=
  ExecSteps.step1 hpc hinsn (st' := { st with cu := st.cu - 1, pc := p }) fun hcu =>
    ⟨hs hcu, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- `mov d, s` copies `s` into `d`. -/
theorem exec_mov {prog : VerifiedProgram} {st : VmState} {d s : Reg}
    (hcode : CodeAt prog st.pc [.alu64Reg .mov d s]) (hd : d.toNat < st.regs.size) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ st'.mem = st.mem ∧
      st'.getReg d = st.getReg s ∧ ∀ r, r ≠ d → st'.getReg r = st.getReg r) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  exact ExecSteps.step_setReg hpc hinsn hd fun hcu => by
    rw [stepInsn_at hcu hpc hinsn]; rfl

/-- `mov d, imm` writes the sign-extended immediate into `d`. -/
theorem exec_movImm {prog : VerifiedProgram} {st : VmState} {d : Reg} {imm : Int32}
    (hcode : CodeAt prog st.pc [.alu64Imm .mov d imm]) (hd : d.toNat < st.regs.size) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ st'.mem = st.mem ∧
      st'.getReg d = sext32To64 imm ∧ ∀ r, r ≠ d → st'.getReg r = st.getReg r) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  exact ExecSteps.step_setReg hpc hinsn hd fun hcu => by
    rw [stepInsn_at hcu hpc hinsn]; rfl

/-- `ja off` with `off` the checked encoding of `skip` jumps `skip` slots past the next one. -/
theorem exec_ja {prog : VerifiedProgram} {st : VmState} {off : Int16} {skip : Nat}
    (hcode : CodeAt prog st.pc [.ja off]) (hoff : checkedInt16Off (skip : Int) = .ok off) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 + skip ∧ st'.mem = st.mem ∧
      ∀ r, st'.getReg r = st.getReg r) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  exact ExecSteps.step_jump hpc hinsn fun hcu => by
    rw [stepInsn_at hcu hpc hinsn]
    show StepOutcome.cont { st with cu := st.cu - 1, pc := jumpTargetPc st.pc off } = _
    rw [jumpTargetPc_fwd_of_checked hoff]

theorem AluWidth.eval_comm {w : AluWidth} {aop : AluOp} (h : aluCommutes aop = true)
    (a b : UInt64) : w.eval aop a b = w.eval aop b a := by
  cases w <;> cases aop <;> simp [aluCommutes] at h <;>
    simp [AluWidth.eval, evalAlu64, evalAlu32, UInt64.add_comm, UInt64.mul_comm,
      UInt64.and_comm, UInt64.or_comm, UInt64.xor_comm, UInt32.add_comm, UInt32.mul_comm,
      UInt32.and_comm, UInt32.or_comm, UInt32.xor_comm]

theorem evalPrimOp_eq_aluWidth {op : LcnfPrimOp} {w : AluWidth} {aop : AluOp}
    (h : primOpAlu? op = some (w, aop)) (a b : UInt64) :
    evalPrimOp op a b = w.eval aop a b := by
  unfold primOpAlu? at h
  cases h64 : primOpToAlu64? op with
  | some aop' =>
    simp only [h64, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact evalPrimOp_eq_alu64 .v3 h64 a b
  | none =>
    simp only [h64] at h
    cases h32 : primOpToAlu32? op with
    | none => simp [h32] at h
    | some aop' =>
      simp only [h32, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact evalPrimOp_eq_alu32 h32 a b

/-- The ALU instruction `d := d op s` when it computes `v`. -/
theorem exec_aluInsn_some {prog : VerifiedProgram} {st : VmState} {w : AluWidth} {aop : AluOp}
    {d s : Reg} {v : UInt64}
    (hcode : CodeAt prog st.pc [w.insn aop d s]) (hd : d.toNat < st.regs.size)
    (hev : w.eval aop (st.getReg d) (st.getReg s) = some v) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ st'.mem = st.mem ∧
      st'.getReg d = v ∧ ∀ r, r ≠ d → st'.getReg r = st.getReg r) := by
  obtain ⟨hver, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ExecSteps.step_setReg hpc hinsn hd fun hcu => ?_
  rw [stepInsn_at hcu hpc hinsn]
  cases w with
  | w64 =>
    have hev' : evalAlu64 prog.version aop false (({ st with cu := st.cu - 1 } : VmState).getReg d)
        (({ st with cu := st.cu - 1 } : VmState).getReg s) = some v := by rw [hver]; exact hev
    simp only [AluWidth.insn, hev', Insn.slots]
  | w32 =>
    have hev' : evalAlu32 prog.version aop false (({ st with cu := st.cu - 1 } : VmState).getReg d)
        (({ st with cu := st.cu - 1 } : VmState).getReg s) = some v := by rw [hver]; exact hev
    simp only [AluWidth.insn, hev', Insn.slots]

/-- The ALU instruction `d := d op s` when it faults. -/
theorem exec_aluInsn_none {prog : VerifiedProgram} {st : VmState} {w : AluWidth} {aop : AluOp}
    {d s : Reg}
    (hcode : CodeAt prog st.pc [w.insn aop d s])
    (hev : w.eval aop (st.getReg d) (st.getReg s) = none) :
    ReachesHalt prog 1 st .divByZeroOrOverflow (fun _ => True) := by
  obtain ⟨hver, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ReachesHalt.step1 fun hcu => ?_
  rw [stepInsn_at hcu hpc hinsn]
  cases w with
  | w64 =>
    have hev' : evalAlu64 prog.version aop false (({ st with cu := st.cu - 1 } : VmState).getReg d)
        (({ st with cu := st.cu - 1 } : VmState).getReg s) = none := by rw [hver]; exact hev
    simp only [AluWidth.insn, hev']
    exact ⟨_, rfl, trivial⟩
  | w32 =>
    have hev' : evalAlu32 prog.version aop false (({ st with cu := st.cu - 1 } : VmState).getReg d)
        (({ st with cu := st.cu - 1 } : VmState).getReg s) = none := by rw [hver]; exact hev
    simp only [AluWidth.insn, hev']
    exact ⟨_, rfl, trivial⟩

/-- Running the instructions of `argReg scratch regMap a` leaves the value of `a` in the
    returned register and changes no register but `scratch`. -/
theorem exec_argReg {prog : VerifiedProgram} {st : VmState}
    {impEnv : ImpEnv} {regMap : RegMap} {scratch : Reg} {a : LcnfArg}
    {pre : List Insn} {r : Reg} {v : UInt64}
    (hagree : RegsAgree impEnv regMap st)
    (heval : evalImpArg impEnv a = some v)
    (hemit : argReg scratch regMap a = .ok (pre, r))
    (hcode : CodeAt prog st.pc pre)
    (hsc : scratch.toNat < st.regs.size) :
    ExecSteps prog pre.length st (fun st' =>
      st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧ st'.getReg r = v ∧
      ∀ x, x ≠ scratch → st'.getReg x = st.getReg x) := by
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
      subst heval
      exact ExecSteps.refl prog st ⟨by simp, rfl, hreg, fun _ _ => rfl⟩
  | litU64 u =>
    simp only [argReg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
    obtain ⟨rfl, rfl⟩ := hemit
    simp only [evalImpArg, Option.some.injEq] at heval
    subst heval
    rw [emitLoadU64_length]
    exact exec_emitLoadU64 hcode hsc
  | erased => simp [argReg, throw, throwThe, MonadExceptOf.throw] at hemit

/-- The register `argReg scratch regMap a` returns is `scratch` or a register of `regMap`. -/
theorem argReg_reg {scratch : Reg} {regMap : RegMap} {a : LcnfArg} {pre : List Insn} {r : Reg}
    (hwf : RegMapWf regMap) (hemit : argReg scratch regMap a = .ok (pre, r)) :
    r = scratch ∨ (r.toNat < 7 ∧ pre = []) := by
  cases a with
  | var id =>
    simp only [argReg] at hemit
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at hemit
    | some r' =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
      obtain ⟨rfl, rfl⟩ := hemit
      exact Or.inr ⟨regMapLookup_lt7 hwf hlu, rfl⟩
  | litU64 u =>
    simp only [argReg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
    exact Or.inl hemit.2.symm
  | erased => simp [argReg, throw, throwThe, MonadExceptOf.throw] at hemit

/-- The value a compare reads for its right operand. -/
def CmpSrc.val (st : VmState) : CmpSrc → UInt64
  | .reg r => st.getReg r
  | .imm i => sext32To64 i


/-- `jccInsn cond rL off src` with `off` the checked encoding of `skip` jumps `skip` slots past
    the next one when `rL cond src` holds, and goes to the next slot otherwise. -/
theorem exec_jccInsn {prog : VerifiedProgram} {st : VmState} {cond : JmpCond} {rL : Reg}
    {off : Int16} {src : CmpSrc} {skip : Nat}
    (hcode : CodeAt prog st.pc [jccInsn cond rL off src])
    (hoff : checkedInt16Off (skip : Int) = .ok off) :
    ExecSteps prog 1 st (fun st' =>
      st'.pc = (if evalJcc64 cond (st.getReg rL) (src.val st) then st.pc + 1 + skip
                else st.pc + 1) ∧
      st'.mem = st.mem ∧ ∀ r, st'.getReg r = st.getReg r) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ExecSteps.step_jump hpc hinsn fun hcu => ?_
  rw [stepInsn_at hcu hpc hinsn, ← jumpTargetPc_fwd_of_checked (pc := st.pc) hoff]
  cases src <;> rfl

theorem allocFreeReg_spec {used : List Reg} {r : Reg} (h : allocFreeReg used = some r) :
    r.toNat < 7 ∧ r ∉ used := by
  unfold allocFreeReg at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.not_eq_true'] at hpred
  have hnot : r ∉ used := by
    intro hm
    have hc : used.contains r = true := List.elem_iff.mpr hm
    rw [hc] at hpred; cases hpred
  have hlt : r.toNat < 7 := by
    simp only [userRegs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hlt, hnot⟩

theorem allocFreeRegs_spec :
    ∀ {k : Nat} {used : List Reg} {rs : List Reg},
      allocFreeRegs k used = some rs →
      rs.length = k ∧
      (∀ r ∈ rs, r.toNat < 7 ∧ r ∉ used) ∧
      noDupNat (rs.map (·.toNat)) = true
  | 0, _, _, h => by
    simp only [allocFreeRegs, Option.some.injEq] at h
    subst h
    exact ⟨rfl, (fun _ hm => by cases hm), rfl⟩
  | k + 1, used, rs, h => by
    simp only [allocFreeRegs, bind, Option.bind] at h
    cases hr : allocFreeReg used with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      cases hrs : allocFreeRegs k (r :: used) with
      | none => simp [hrs] at h
      | some rest =>
        simp only [hrs, pure, Option.some.injEq] at h
        subst h
        obtain ⟨hrLt, hrNotUsed⟩ := allocFreeReg_spec hr
        obtain ⟨hlen, hall, hnd⟩ := allocFreeRegs_spec hrs
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hrLt, hrNotUsed⟩
          · obtain ⟨hxLt, hxNot⟩ := hall x hx'
            exact ⟨hxLt, fun hm => hxNot (List.mem_cons_of_mem r hm)⟩
        · simp only [List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true',
            list_contains_false_iff]
          refine ⟨?_, hnd⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
          have hxEqR : x = r := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxeq)
          subst hxEqR
          exact (hall x hx).2 (List.mem_cons_self ..)

/-! ### 7. Bridge from `Trjitt.Lcnf.ParallelMoves` to `Sbpf.runFuel` -/

/-- Projection of registers `r0..r9` of `VmState` into `ParallelMoves.SlotEnv`. -/
def vmToSlotEnv (vm : VmState) : SlotEnv :=
  fun k => if k < 10 then some (vm.getReg (UInt8.ofNat k)) else none

private def PMOpsBounded (st : PMState) : Prop :=
  (∀ j (hj : j < st.curSrc.size), st.curSrc[j] < st.curTop) ∧
  (∀ i (hi : i < st.ops.size),
    match st.ops[i] with | .mov d s => d < st.curTop ∧ s < st.curTop)

private theorem drainChain_opsBounded (fromSlot n : Nat) :
    ∀ (fuel j : Nat) (st : PMState),
      fromSlot + st.curSrc.size ≤ st.curTop →
      PMOpsBounded st →
      let st' := drainChain fromSlot n fuel j st
      st'.curTop = st.curTop ∧ st'.curSrc.size = st.curSrc.size ∧ PMOpsBounded st' := by
  intro fuel
  induction fuel with
  | zero => intro _ st _ hb; exact ⟨rfl, rfl, hb⟩
  | succ f ih =>
    intro j st htop hb
    unfold drainChain
    dsimp only
    split
    · rename_i hj
      split
      · exact ⟨rfl, rfl, hb⟩
      · have hdLt : fromSlot + j < st.curTop := by omega
        have hsLt : st.curSrc[j]'hj < st.curTop := hb.1 j hj
        have hcur1 : ∀ m (hm : m < (st.curSrc.set j (fromSlot + j) hj).size),
            (st.curSrc.set j (fromSlot + j) hj)[m]'hm < st.curTop := by
          intro m hm
          by_cases hmj : m = j
          · subst hmj; rw [Array.getElem_set_self]; exact hdLt
          · rw [Array.getElem_set_ne hj (by rw [Array.size_set] at hm; exact hm) (Ne.symm hmj)]
            exact hb.1 m (by rw [Array.size_set] at hm; exact hm)
        have hops1 : ∀ i (hi : i < (st.ops.push (.mov (fromSlot + j) (st.curSrc[j]'hj))).size),
            match (st.ops.push (.mov (fromSlot + j) (st.curSrc[j]'hj)))[i]'hi with
            | .mov d s => d < st.curTop ∧ s < st.curTop := by
          intro i hi
          rw [Array.size_push] at hi
          by_cases hlt : i < st.ops.size
          · rw [Array.getElem_push_lt hlt]; exact hb.2 i hlt
          · have heq : i = st.ops.size := by omega
            subst heq; rw [Array.getElem_push_eq]; exact ⟨hdLt, hsLt⟩
        split
        · have hsub := ih (st.curSrc[j]'hj - fromSlot)
            { st with curSrc := st.curSrc.set j (fromSlot + j) hj,
                      byArr := st.byArr.setIfInBounds (st.curSrc[j]'hj - fromSlot) n,
                      ops := st.ops.push (.mov (fromSlot + j) (st.curSrc[j]'hj)) }
            (by simpa [Array.size_set] using htop) ⟨hcur1, hops1⟩
          simpa [Array.size_set] using hsub
        · exact ⟨rfl, by simp, hcur1, hops1⟩
    · exact ⟨rfl, rfl, hb⟩

private theorem phase1Aux_opsBounded (fromSlot n : Nat) :
    ∀ (k : Nat) (st : PMState),
      fromSlot + st.curSrc.size ≤ st.curTop →
      PMOpsBounded st →
      let st' := phase1Aux fromSlot n k st
      st'.curTop = st.curTop ∧ st'.curSrc.size = st.curSrc.size ∧ PMOpsBounded st' := by
  intro k
  induction k with
  | zero => intro st _ hb; exact ⟨rfl, rfl, hb⟩
  | succ k ih =>
    intro st htop hb
    obtain ⟨ht1, hs1, hb1⟩ := ih st htop hb
    unfold phase1Aux
    generalize hst1 : phase1Aux fromSlot n k st = st1 at ht1 hs1 hb1 ⊢
    dsimp only
    split
    · split
      · obtain ⟨ht2, hs2, hb2⟩ := drainChain_opsBounded fromSlot n n k st1 (by omega) hb1
        exact ⟨ht2.trans ht1, hs2.trans hs1, hb2⟩
      · exact ⟨ht1, hs1, hb1⟩
    · exact ⟨ht1, hs1, hb1⟩

private theorem drainChain_byArr_size (fromSlot n : Nat) :
    ∀ (fuel' j' : Nat) (s0 : PMState),
      (drainChain fromSlot n fuel' j' s0).byArr.size = s0.byArr.size
  | 0, _, _ => rfl
  | ff + 1, j', s0 => by
    unfold drainChain; dsimp only
    split
    · split
      · rfl
      · split
        · rw [drainChain_byArr_size fromSlot n ff]; simp [Array.size_setIfInBounds]
        · rfl
    · rfl

private theorem phase2Aux_opsBounded (fromSlot n : Nat) :
    ∀ (k : Nat) (st : PMState),
      st.byArr.size = st.curSrc.size →
      fromSlot + st.curSrc.size ≤ st.curTop →
      PMOpsBounded st →
      let st' := phase2Aux fromSlot n k st
      st.curTop ≤ st'.curTop ∧ st'.curSrc.size = st.curSrc.size ∧
        st'.byArr.size = st.byArr.size ∧ PMOpsBounded st' := by
  intro k
  induction k with
  | zero => intro st _ _ hb; exact ⟨Nat.le_refl _, rfl, rfl, hb⟩
  | succ k ih =>
    intro st hby htop hb
    obtain ⟨ht1, hs1, hby1, hb1⟩ := ih st hby htop hb
    unfold phase2Aux
    generalize hst1 : phase2Aux fromSlot n k st = st1 at ht1 hs1 hby1 hb1 ⊢
    by_cases hk : k < st1.byArr.size
    · simp only [hk, ↓reduceDIte]
      by_cases hr : st1.byArr[k]'hk < n
      · simp only [hr, ↓reduceIte]
        let tmp := st1.curTop
        have hcurMid : ∀ m (hm : m < (st1.curSrc.setIfInBounds (st1.byArr[k]'hk) tmp).size),
            (st1.curSrc.setIfInBounds (st1.byArr[k]'hk) tmp)[m]'hm < tmp + 1 := by
          intro m hm
          have hm0 : m < st1.curSrc.size := by simpa [Array.size_setIfInBounds] using hm
          by_cases hrin : st1.byArr[k]'hk < st1.curSrc.size
          · simp only [Array.setIfInBounds, hrin, ↓reduceDIte]
            by_cases hmr : m = st1.byArr[k]'hk
            · subst hmr; rw [Array.getElem_set_self]; omega
            · rw [Array.getElem_set_ne hrin hm0 (Ne.symm hmr)]
              have := hb1.1 m hm0; omega
          · simp only [Array.setIfInBounds, hrin, ↓reduceDIte]
            have := hb1.1 m hm0; omega
        have hopsMid : ∀ i (hi : i < (st1.ops.push (.mov tmp (fromSlot + k))).size),
            match (st1.ops.push (.mov tmp (fromSlot + k)))[i]'hi with
            | .mov d s => d < tmp + 1 ∧ s < tmp + 1 := by
          intro i hi
          rw [Array.size_push] at hi
          by_cases hlt : i < st1.ops.size
          · rw [Array.getElem_push_lt hlt]
            cases hop : st1.ops[i]'hlt with
            | mov d s =>
              have hds := hb1.2 i hlt
              rw [hop] at hds
              exact ⟨Nat.lt_succ_of_lt hds.1, Nat.lt_succ_of_lt hds.2⟩
          · have heq : i = st1.ops.size := by omega
            subst heq; rw [Array.getElem_push_eq]
            exact ⟨Nat.lt_succ_self _, by show fromSlot + k < st1.curTop + 1; omega⟩
        let stMid : PMState :=
          { curSrc := st1.curSrc.setIfInBounds (st1.byArr[k]'hk) tmp
            byArr := st1.byArr.set k n hk
            curTop := tmp + 1
            ops := st1.ops.push (.mov tmp (fromSlot + k)) }
        obtain ⟨ht2, hs2, hb2⟩ := drainChain_opsBounded fromSlot n n k stMid
          (by simp only [stMid, Array.size_setIfInBounds]; omega) ⟨hcurMid, hopsMid⟩
        have hby2 : (drainChain fromSlot n n k stMid).byArr.size = st.byArr.size := by
          rw [drainChain_byArr_size]; simp [stMid, hby1]
        exact ⟨by dsimp only [stMid, tmp] at ht2; omega,
               by simp only [stMid, Array.size_setIfInBounds] at hs2; exact hs2.trans hs1,
               hby2, hb2⟩
      · simp only [hr, ↓reduceIte]
        obtain ⟨ht2, hs2, hb2⟩ := drainChain_opsBounded fromSlot n n k st1 (by omega) hb1
        exact ⟨by omega, hs2.trans hs1, by rw [drainChain_byArr_size]; exact hby1, hb2⟩
    · simp only [hk, ↓reduceDIte]
      exact ⟨ht1, hs1, hby1, hb1⟩

private theorem initByAux_size (fromSlot : Nat) (src : Array Nat) :
    ∀ k arr, (initByAux fromSlot src k arr).size = arr.size
  | 0, _ => rfl
  | k + 1, arr => by
    unfold initByAux; dsimp only
    split
    · split
      · simp [Array.size_setIfInBounds, initByAux_size fromSlot src k arr]
      · exact initByAux_size fromSlot src k arr
    · exact initByAux_size fromSlot src k arr

private theorem emitParallelMoves_ops_lt {fromSlot top : Nat} {src : Array Nat}
    (htop : fromSlot + src.size ≤ top)
    (hsrc : ∀ j (hj : j < src.size), src[j] < top) :
    let (ops, newTop) := emitParallelMoves fromSlot top src
    ∀ op ∈ ops.toList, match op with | .mov d s => d < newTop ∧ s < newTop := by
  dsimp only [emitParallelMoves]
  let st0 : PMState := { curSrc := src, byArr := initBy fromSlot src, curTop := top, ops := #[] }
  have hb0 : PMOpsBounded st0 := ⟨hsrc, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hby0 : st0.byArr.size = st0.curSrc.size := by
    simp [st0, initBy, initByAux_size]
  have hby1_size : ∀ (k : Nat) (s0 : PMState),
      (phase1Aux fromSlot src.size k s0).byArr.size = s0.byArr.size := by
    intro k; induction k with
    | zero => intros; rfl
    | succ kk ihk =>
      intro s0; unfold phase1Aux
      by_cases hk : kk < (phase1Aux fromSlot src.size kk s0).byArr.size
      · simp only [hk, ↓reduceDIte]
        by_cases hbe : ((phase1Aux fromSlot src.size kk s0).byArr[kk]'hk == src.size) = true
        · simp only [hbe, ↓reduceIte]; rw [drainChain_byArr_size]; exact ihk s0
        · simp only [hbe, ↓reduceIte]; exact ihk s0
      · simp only [hk, ↓reduceDIte]; exact ihk s0
  obtain ⟨ht1, hs1, hb1⟩ := phase1Aux_opsBounded fromSlot src.size src.size st0 htop hb0
  obtain ⟨_, _, _, hb2⟩ := phase2Aux_opsBounded fromSlot src.size src.size
    (phase1Aux fromSlot src.size src.size st0)
    (by rw [hby1_size, hs1, hby0]) (by rw [ht1, hs1]; exact htop) hb1
  intro op hop
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hop)
  exact hb2.2 i hi

/-- Execute a list of `ParallelMoves.MoveOp` (with all slots `< 10`) as sBPF `alu64Reg .mov`
    instructions, proving exact agreement with `ParallelMoves.execMoves`! -/
private theorem exec_moveOps_list {prog : VerifiedProgram} :
    ∀ (ops : List MoveOp) (st : VmState),
      11 ≤ st.regs.size →
      (∀ op ∈ ops, match op with | .mov d s => d < 10 ∧ s < 10) →
      CodeAt prog st.pc (ops.map moveOpToSbpf) →
      ExecSteps prog ops.length st (fun st' =>
        st'.pc = st.pc + ops.length ∧
        st'.mem = st.mem ∧
        st'.getReg 10 = st.getReg 10 ∧
        vmToSlotEnv st' = ops.foldl (fun acc op => execMovOp op acc) (vmToSlotEnv st))
  | [], st, _, _, _ => by
    exact ExecSteps.refl prog st ⟨by simp, rfl, rfl, rfl⟩
  | op :: rest, st, hsz, hlt, hcode => by
    cases op with
    | mov d s =>
      have hds := hlt (.mov d s) (List.mem_cons_self ..)
      have hd10 : d < 10 := hds.1
      have hs10 : s < 10 := hds.2
      simp only [List.map_cons, moveOpToSbpf] at hcode
      obtain ⟨_, hpc, hinsn, hrestCode⟩ := CodeAt.head hcode
      let dstR : Reg := UInt8.ofNat d
      let srcR : Reg := UInt8.ofNat s
      have hdNat : dstR.toNat = d := by
        dsimp only [dstR]; exact uint8_ofNat_toNat_lt (Nat.lt_trans hd10 (by decide))
      have hsNat : srcR.toNat = s := by
        dsimp only [srcR]; exact uint8_ofNat_toNat_lt (Nat.lt_trans hs10 (by decide))
      have hstep1 : ExecSteps prog 1 st (fun st1 =>
          st1.pc = st.pc + 1 ∧
          st1.mem = st.mem ∧
          st1.getReg 10 = st.getReg 10 ∧
          vmToSlotEnv st1 = execMovOp (.mov d s) (vmToSlotEnv st)) := by
        refine ExecSteps.step1 hpc hinsn
          (st' := { (({ st with cu := st.cu - 1 } : VmState).setReg dstR (st.getReg srcR)) with pc := st.pc + 1 }) ?_
        intro hcu
        have hs := stepInsn_at hcu hpc hinsn
        simp only [evalAlu64] at hs
        refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, rfl, rfl, ?_, ?_⟩
        · have hne10 : (10 : Reg) ≠ dstR := fun h => by
            have := congrArg UInt8.toNat h
            rw [reg10_toNat, hdNat] at this; exact absurd this.symm (Nat.ne_of_lt hd10)
          exact vmState_getReg_setReg_ne _ dstR 10 _ hne10
        · funext k
          unfold vmToSlotEnv execMovOp
          by_cases hkd : k = d
          · subst hkd
            have hk10 : k < 10 := hd10
            simp only [hk10, hs10, ↓reduceIte, beq_self_eq_true, Option.some.injEq]
            exact vmState_getReg_setReg_self ({ st with cu := st.cu - 1 }) dstR _ (by simp [hdNat]; omega)
          · have hbeq : (k == d) = false := beq_eq_false_iff_ne.mpr hkd
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            by_cases hk10 : k < 10
            · simp only [hk10, ↓reduceIte, Option.some.injEq]
              have hne : UInt8.ofNat k ≠ dstR := fun h => by
                have := congrArg UInt8.toNat h
                rw [uint8_ofNat_toNat_lt (by omega), hdNat] at this
                exact hkd this
              exact vmState_getReg_setReg_ne ({ st with cu := st.cu - 1 }) dstR (UInt8.ofNat k) _ hne
            · simp [hk10]
      rw [List.length_cons, Nat.add_comm]
      refine ExecSteps.trans hstep1 fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hr10_1, hslot1⟩ := hP1
      have hcodeRest : CodeAt prog st1.pc (rest.map moveOpToSbpf) := by
        rw [hpc1]; exact hrestCode
      have hsub := exec_moveOps_list rest st1 (by omega)
        (fun o ho => hlt o (List.mem_cons_of_mem _ ho)) hcodeRest
      refine ExecSteps.weaken hsub fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hr10_2, hslot2⟩ := hP2
      exact ⟨by omega, hmem2.trans hmem1, hr10_2.trans hr10_1,
        by simp only [List.foldl_cons]; rw [hslot2, hslot1]⟩

private theorem slotsLen_map_moveOpToSbpf (ops : List MoveOp) :
    slotsLen (ops.map moveOpToSbpf) = ops.length := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    cases o; simp [moveOpToSbpf, Insn.slots, ih, Nat.add_comm]

/-- Invariant satisfied by `planArgMoves` output `(prim, pf)`. -/
private theorem planArgMoves_spec {regMap : RegMap} (hwf : RegMapWf regMap) :
    ∀ (pairs : List (Reg × LcnfArg)) (seen : List (Nat × Reg))
      (prim : List (Reg × Nat)) (pf : List (Reg × PostFixOp)),
      noDupNat (pairs.map (fun p => p.1.toNat)) = true →
      (∀ p ∈ pairs, p.1.toNat < 7) →
      (∀ s ∈ seen, s.1 < 7 ∧ s.2.toNat < 7 ∧ s.2.toNat ∉ pairs.map (fun p => p.1.toNat)) →
      noDupNat (seen.map Prod.fst) = true →
      planArgMoves regMap pairs seen = .ok (prim, pf) →
      -- (1) All dsts in prim & pf belong to pairs.map Prod.fst, are disjoint, and nodup
      (∀ x ∈ prim, x.1 ∈ pairs.map Prod.fst ∧ x.1.toNat < 7 ∧ x.2 < 7 ∧ x.2 ∉ seen.map Prod.fst) ∧
      (∀ x ∈ pf, x.1 ∈ pairs.map Prod.fst ∧ x.1.toNat < 7) ∧
      noDupNat (prim.map (fun x => x.1.toNat)) = true ∧
      noDupNat (prim.map Prod.snd) = true ∧
      noDupNat (pf.map (fun x => x.1.toNat)) = true ∧
      (∀ d1 d2, d1 ∈ prim.map Prod.fst → d2 ∈ pf.map Prod.fst → d1 ≠ d2) ∧
      -- (2) Every `(d, a) ∈ pairs` is accounted for in either `prim` or `pf`!
      (∀ p ∈ pairs,
        match p.2 with
        | .var id =>
          ∃ r, regMapLookup regMap id = some r ∧
            (((p.1, r.toNat) ∈ prim) ∨
             (∃ d0, (p.1, .copyFrom d0) ∈ pf ∧
               ((r.toNat, d0) ∈ seen ∨ (d0, r.toNat) ∈ prim)))
        | .litU64 v => (p.1, .loadImm v) ∈ pf
        | .erased => False) ∧
      -- (3) Every `(d, .copyFrom d0) ∈ pf` has `d0` either in `seen` or in `prim` (hence `d0 ∉ pf.map Prod.fst`)!
      (∀ d d0, (d, .copyFrom d0) ∈ pf →
        ∃ s < 7, ((s, d0) ∈ seen ∨ (d0, s) ∈ prim) ∧ d0.toNat < 7 ∧ d0 ∉ pf.map Prod.fst) := by
  intro pairs
  induction pairs with
  | nil =>
    intro seen prim pf _ _ _ _ hplan
    simp only [planArgMoves, Except.ok.injEq, Prod.mk.injEq] at hplan
    obtain ⟨rfl, rfl⟩ := hplan
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), rfl, rfl, rfl,
      (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons hd rest ih =>
    intro seen prim pf hndDst hdstLt hseen hndSeen hplan
    obtain ⟨dst, arg⟩ := hd
    simp only [List.map_cons] at hndDst
    obtain ⟨hdstNotInRest, hndRest⟩ := not_mem_of_noDupNat_cons hndDst
    have hdstLt7 : dst.toNat < 7 := hdstLt (dst, arg) (List.mem_cons_self ..)
    have hrestLt7 : ∀ p ∈ rest, p.1.toNat < 7 := fun p hp => hdstLt p (List.mem_cons_of_mem _ hp)
    have hseenRest : ∀ s ∈ seen, s.1 < 7 ∧ s.2.toNat < 7 ∧ s.2.toNat ∉ rest.map (fun p => p.1.toNat) :=
      fun s hs => let ⟨h1, h2, h3⟩ := hseen s hs; ⟨h1, h2, fun hm => h3 (List.mem_cons_of_mem _ hm)⟩
    have hdstNotInRestFst : dst ∉ rest.map Prod.fst := fun hm => by
      rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
      exact hdstNotInRest (List.mem_map.mpr ⟨p, hp, congrArg UInt8.toNat hpeq⟩)
    cases arg with
    | erased => simp [planArgMoves] at hplan
    | litU64 v =>
      simp only [planArgMoves, bind, Except.bind] at hplan
      cases hrec : planArgMoves regMap rest seen with
      | error _ => simp [hrec] at hplan
      | ok res =>
        obtain ⟨prim', pf'⟩ := res
        simp only [hrec, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hplan
        obtain ⟨rfl, rfl⟩ := hplan
        obtain ⟨hp1, hpf1, hndP1, hndP2, hndPf, hdisj, hcov, hcopy⟩ :=
          ih seen prim' pf' hndRest hrestLt7 hseenRest hndSeen hrec
        refine ⟨?_, ?_, hndP1, hndP2, ?_, ?_, ?_, ?_⟩
        · intro x hx; obtain ⟨hm, h1, h2, h3⟩ := hp1 x hx
          exact ⟨List.mem_cons_of_mem _ hm, h1, h2, h3⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨List.mem_cons_self .., hdstLt7⟩
          · obtain ⟨hm, h1⟩ := hpf1 x hx'; exact ⟨List.mem_cons_of_mem _ hm, h1⟩
        · simp only [List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true',
            list_contains_false_iff]
          refine ⟨fun hm => ?_, hndPf⟩
          rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
          have hxEq : x.1 = dst := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxeq)
          exact hdstNotInRestFst (hxEq ▸ (hpf1 x hx).1)
        · intro d1 d2 hd1 hd2 heq
          subst heq
          rcases List.mem_cons.mp hd2 with rfl | hd2'
          · rcases List.mem_map.mp hd1 with ⟨x, hx, rfl⟩
            exact hdstNotInRestFst (hp1 x hx).1
          · exact hdisj d1 d1 hd1 hd2' rfl
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact List.mem_cons_self ..
          · have hc := hcov p hp'
            cases hp2 : p.2 with
            | erased => simp [hp2] at hc
            | litU64 u => simp only [hp2] at hc; exact List.mem_cons_of_mem _ hc
            | var id =>
              simp only [hp2] at hc
              obtain ⟨r, hr, hor⟩ := hc
              refine ⟨r, hr, ?_⟩
              rcases hor with hL | ⟨d0, hM, hS⟩
              · exact Or.inl hL
              · exact Or.inr ⟨d0, List.mem_cons_of_mem _ hM, hS⟩
        · intro d d0 hmem
          rcases List.mem_cons.mp hmem with hEq | hmem'
          · cases hEq
          · obtain ⟨s, hsLt, hS, hd0Lt, hd0NotPf⟩ := hcopy d d0 hmem'
            refine ⟨s, hsLt, hS, hd0Lt, fun hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · rcases hS with hInSeen | hInPrim
              · exact (hseen (s, d0) hInSeen).2.2 (List.mem_cons_self ..)
              · exact hdstNotInRestFst (hp1 (d0, s) hInPrim).1
            · exact hd0NotPf hm'
    | var id =>
      simp only [planArgMoves] at hplan
      cases hlu : regMapLookup regMap id with
      | none => simp [hlu] at hplan
      | some srcReg =>
        simp only [hlu] at hplan
        have hsrcLt7 : srcReg.toNat < 7 := regMapLookup_lt7 hwf hlu
        cases hfind : seen.find? (fun p => p.1 == srcReg.toNat) with
        | some pair =>
          obtain ⟨s0, primDst⟩ := pair
          simp only [hfind, bind, Except.bind] at hplan
          cases hrec : planArgMoves regMap rest seen with
          | error _ => simp [hrec] at hplan
          | ok res =>
            obtain ⟨prim', pf'⟩ := res
            simp only [hrec, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hplan
            obtain ⟨rfl, rfl⟩ := hplan
            have hmemSeen : (s0, primDst) ∈ seen := List.mem_of_find?_eq_some hfind
            have hs0Eq : s0 = srcReg.toNat := by simpa using List.find?_some hfind
            subst hs0Eq
            obtain ⟨hp1, hpf1, hndP1, hndP2, hndPf, hdisj, hcov, hcopy⟩ :=
              ih seen prim' pf' hndRest hrestLt7 hseenRest hndSeen hrec
            have hpdNotPf' : primDst ∉ pf'.map Prod.fst := fun hm => by
              rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
              have hmRest := (hpf1 x hx).1
              rw [hxeq] at hmRest
              rcases List.mem_map.mp hmRest with ⟨q, hq, hqeq⟩
              exact (hseenRest (srcReg.toNat, primDst) hmemSeen).2.2
                (List.mem_map.mpr ⟨q, hq, congrArg UInt8.toNat hqeq⟩)
            have hpdNeDst : primDst ≠ dst := fun heq => by
              subst heq
              exact (hseen (srcReg.toNat, primDst) hmemSeen).2.2 (List.mem_cons_self ..)
            refine ⟨?_, ?_, hndP1, hndP2, ?_, ?_, ?_, ?_⟩
            · intro x hx; obtain ⟨hm, h1, h2, h3⟩ := hp1 x hx
              exact ⟨List.mem_cons_of_mem _ hm, h1, h2, h3⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨List.mem_cons_self .., hdstLt7⟩
              · obtain ⟨hm, h1⟩ := hpf1 x hx'; exact ⟨List.mem_cons_of_mem _ hm, h1⟩
            · simp only [List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true',
                list_contains_false_iff]
              refine ⟨fun hm => ?_, hndPf⟩
              rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
              have hxEq : x.1 = dst := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxeq)
              exact hdstNotInRestFst (hxEq ▸ (hpf1 x hx).1)
            · intro d1 d2 hd1 hd2 heq
              subst heq
              rcases List.mem_cons.mp hd2 with rfl | hd2'
              · rcases List.mem_map.mp hd1 with ⟨x, hx, rfl⟩
                exact hdstNotInRestFst (hp1 x hx).1
              · exact hdisj d1 d1 hd1 hd2' rfl
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨srcReg, hlu, Or.inr ⟨primDst, List.mem_cons_self .., Or.inl hmemSeen⟩⟩
              · have hc := hcov p hp'
                cases hp2 : p.2 with
                | erased => simp [hp2] at hc
                | litU64 u => simp only [hp2] at hc; exact List.mem_cons_of_mem _ hc
                | var id' =>
                  simp only [hp2] at hc
                  obtain ⟨r, hr, hor⟩ := hc
                  refine ⟨r, hr, ?_⟩
                  rcases hor with hL | ⟨d0, hM, hS⟩
                  · exact Or.inl hL
                  · exact Or.inr ⟨d0, List.mem_cons_of_mem _ hM, hS⟩
            · intro d d0 hmem
              rcases List.mem_cons.mp hmem with hEq | hmem'
              · injection hEq with h1 h2; injection h2 with h2; subst h1; subst h2
                exact ⟨srcReg.toNat, hsrcLt7, Or.inl hmemSeen, (hseen _ hmemSeen).2.1,
                  fun hm => by rcases List.mem_cons.mp hm with hEq' | hm'; exact hpdNeDst hEq'; exact hpdNotPf' hm'⟩
              · obtain ⟨s, hsLt, hS, hd0Lt, hd0NotPf⟩ := hcopy d d0 hmem'
                refine ⟨s, hsLt, hS, hd0Lt, fun hm => ?_⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · rcases hS with hInSeen | hInPrim
                  · exact (hseen (s, d0) hInSeen).2.2 (List.mem_cons_self ..)
                  · exact hdstNotInRestFst (hp1 (d0, s) hInPrim).1
                · exact hd0NotPf hm'
        | none =>
          simp only [hfind, bind, Except.bind] at hplan
          have hsrcNotSeen : srcReg.toNat ∉ seen.map Prod.fst := by
            intro hm
            rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
            have hfalse := List.find?_eq_none.mp hfind p hp
            simp [hpeq] at hfalse
          have hseen' : ∀ s ∈ (srcReg.toNat, dst) :: seen,
              s.1 < 7 ∧ s.2.toNat < 7 ∧ s.2.toNat ∉ rest.map (fun p => p.1.toNat) := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨hsrcLt7, hdstLt7, hdstNotInRest⟩
            · exact hseenRest s hs'
          have hndSeen' : noDupNat (((srcReg.toNat, dst) :: seen).map Prod.fst) = true := by
            simp only [List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true',
              list_contains_false_iff]
            exact ⟨hsrcNotSeen, hndSeen⟩
          cases hrec : planArgMoves regMap rest ((srcReg.toNat, dst) :: seen) with
          | error _ => simp [hrec] at hplan
          | ok res =>
            obtain ⟨prim', pf'⟩ := res
            simp only [hrec, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hplan
            obtain ⟨rfl, rfl⟩ := hplan
            obtain ⟨hp1, hpf1, hndP1, hndP2, hndPf, hdisj, hcov, hcopy⟩ :=
              ih ((srcReg.toNat, dst) :: seen) prim' pf' hndRest hrestLt7 hseen' hndSeen' hrec
            refine ⟨?_, ?_, ?_, ?_, hndPf, ?_, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨List.mem_cons_self .., hdstLt7, hsrcLt7, hsrcNotSeen⟩
              · obtain ⟨hm, h1, h2, h3⟩ := hp1 x hx'
                exact ⟨List.mem_cons_of_mem _ hm, h1, h2, fun hs => h3 (List.mem_cons_of_mem _ hs)⟩
            · intro x hx
              obtain ⟨hm, h1⟩ := hpf1 x hx
              exact ⟨List.mem_cons_of_mem _ hm, h1⟩
            · simp only [List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true',
                list_contains_false_iff]
              refine ⟨fun hm => ?_, hndP1⟩
              rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
              have hxEq : x.1 = dst := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxeq)
              exact hdstNotInRestFst (hxEq ▸ (hp1 x hx).1)
            · simp only [List.map_cons, noDupNat, Bool.and_eq_true, Bool.not_eq_true',
                list_contains_false_iff]
              refine ⟨fun hm => ?_, hndP2⟩
              rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
              exact (hp1 x hx).2.2.2 (hxeq ▸ List.mem_cons_self ..)
            · intro d1 d2 hd1 hd2 heq
              subst heq
              rcases List.mem_cons.mp hd1 with rfl | hd1'
              · rcases List.mem_map.mp hd2 with ⟨x, hx, rfl⟩
                exact hdstNotInRestFst (hpf1 x hx).1
              · exact hdisj d1 d1 hd1' hd2 rfl
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨srcReg, hlu, Or.inl (List.mem_cons_self ..)⟩
              · have hc := hcov p hp'
                cases hp2 : p.2 with
                | erased => simp [hp2] at hc
                | litU64 u => simp only [hp2] at hc; exact hc
                | var id' =>
                  simp only [hp2] at hc
                  obtain ⟨r, hr, hor⟩ := hc
                  refine ⟨r, hr, ?_⟩
                  rcases hor with hL | ⟨d0, hM, hS⟩
                  · exact Or.inl (List.mem_cons_of_mem _ hL)
                  · rcases hS with hInSeen' | hInPrim'
                    · rcases List.mem_cons.mp hInSeen' with hEq' | hInSeen0
                      · injection hEq' with hsEq hdEq; subst hdEq; rw [hsEq]
                        exact Or.inr ⟨d0, hM, Or.inr (List.mem_cons_self ..)⟩
                      · exact Or.inr ⟨d0, hM, Or.inl hInSeen0⟩
                    · exact Or.inr ⟨d0, hM, Or.inr (List.mem_cons_of_mem _ hInPrim')⟩
            · intro d d0 hmem
              obtain ⟨s, hsLt, hS, hd0Lt, hd0NotPf⟩ := hcopy d d0 hmem
              rcases hS with hInSeen' | hInPrim'
              · rcases List.mem_cons.mp hInSeen' with hEq' | hInSeen0
                · injection hEq' with hsEq hdEq; subst hsEq; subst hdEq
                  exact ⟨srcReg.toNat, hsLt, Or.inr (List.mem_cons_self ..), hd0Lt, hd0NotPf⟩
                · exact ⟨s, hsLt, Or.inl hInSeen0, hd0Lt, hd0NotPf⟩
              · exact ⟨s, hsLt, Or.inr (List.mem_cons_of_mem _ hInPrim'), hd0Lt, hd0NotPf⟩

private theorem buildFullSrc_size (prim : List (Reg × Nat)) :
    (buildFullSrc prim).size = 7 := rfl

private theorem buildFullSrc_getElem (prim : List (Reg × Nat)) (j : Nat)
    (hj : j < (buildFullSrc prim).size) :
    (buildFullSrc prim)[j]'hj =
      match prim.find? (fun p => p.1.toNat == j) with
      | some (_, s) => s
      | none        => j := by
  unfold buildFullSrc
  rcases j with _ | _ | _ | _ | _ | _ | _ | j'
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [buildFullSrc_size] at hj; omega

private theorem buildFullSrc_lt (prim : List (Reg × Nat))
    (hsrc : ∀ x ∈ prim, x.2 < 7) (j : Nat) (hj : j < (buildFullSrc prim).size) :
    (buildFullSrc prim)[j]'hj < 7 := by
  rw [buildFullSrc_getElem]
  cases hf : prim.find? (fun p => p.1.toNat == j) with
  | none =>
    rw [buildFullSrc_size] at hj; exact hj
  | some p =>
    exact hsrc p (List.mem_of_find?_eq_some hf)

private theorem buildFullSrc_at_mem {prim : List (Reg × Nat)}
    (hndDst : noDupNat (prim.map (fun x => x.1.toNat)) = true)
    {d : Reg} {s : Nat} (hmem : (d, s) ∈ prim) (hd : d.toNat < 7) :
    (buildFullSrc prim)[d.toNat]'(by rw [buildFullSrc_size]; exact hd) = s := by
  rw [buildFullSrc_getElem]
  have hfind : prim.find? (fun p => p.1.toNat == d.toNat) = some (d, s) := by
    induction prim with
    | nil => cases hmem
    | cons a rest ih =>
      simp only [List.map_cons] at hndDst
      obtain ⟨hnot, hnd'⟩ := not_mem_of_noDupNat_cons hndDst
      simp only [List.find?]
      rcases List.mem_cons.mp hmem with rfl | hm'
      · simp
      · have hne : a.1.toNat ≠ d.toNat := fun heq =>
          hnot (List.mem_map.mpr ⟨(d, s), hm', heq.symm⟩)
        simp [beq_eq_false_iff_ne.mpr hne, ih hnd' hm']
  rw [hfind]

private theorem buildFullSrc_at_not_mem {prim : List (Reg × Nat)}
    {j : Nat} (hj : j < 7) (hnot : ∀ x ∈ prim, x.1.toNat ≠ j) :
    (buildFullSrc prim)[j]'(by rw [buildFullSrc_size]; exact hj) = j := by
  rw [buildFullSrc_getElem]
  have hnone : prim.find? (fun p => p.1.toNat == j) = none :=
    List.find?_eq_none.mpr fun x hx => by simp [hnot x hx]
  rw [hnone]

private theorem buildFullSrc_nonFixedDistinct {prim : List (Reg × Nat)}
    (hndSrc : noDupNat (prim.map Prod.snd) = true) :
    NonFixedDistinctInDest 0 (buildFullSrc prim) := by
  intro i j hi hj hij hni hnj _ _
  simp only [buildFullSrc_getElem, Nat.zero_add] at hni hnj ⊢
  cases hfi : prim.find? (fun p => p.1.toNat == i) with
  | none => simp [hfi] at hni
  | some pi =>
    cases hfj : prim.find? (fun p => p.1.toNat == j) with
    | none => simp [hfj] at hnj
    | some pj =>
      simp only [hfi, hfj]
      have hmi := List.mem_of_find?_eq_some hfi
      have hmj := List.mem_of_find?_eq_some hfj
      have hpi : pi.1.toNat = i := by simpa using List.find?_some hfi
      have hpj : pj.1.toNat = j := by simpa using List.find?_some hfj
      have hnePair : pi ≠ pj := fun heq => hij (by rw [← hpi, ← hpj, heq])
      -- Since `prim.map Prod.snd` is nodup and `pi ≠ pj`, wait: could `pi.2 = pj.2`?
      -- Prove by induction on `prim`: nodup on `Prod.snd` implies `pi ∈ prim → pj ∈ prim → pi.2 = pj.2 → pi = pj`!
      have hinj : ∀ (xs : List (Reg × Nat)), noDupNat (xs.map Prod.snd) = true →
          ∀ a ∈ xs, ∀ b ∈ xs, a.2 = b.2 → a = b := by
        intro xs; induction xs with
        | nil => intro _ _ ha; cases ha
        | cons x rest ihr =>
          intro hnd a ha b hb heq
          simp only [List.map_cons] at hnd
          obtain ⟨hnot, hnd'⟩ := not_mem_of_noDupNat_cons hnd
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; exact hnot (List.mem_map.mpr ⟨b, hb', heq.symm⟩)
          · exfalso; exact hnot (List.mem_map.mpr ⟨a, ha', heq⟩)
          · exact ihr hnd' a ha' b hb' heq
      intro hEqSnd
      exact hnePair (hinj prim hndSrc pi hmi pj hmj hEqSnd)

/-- Execute `emitPostFix pf` in exact `pf.length` steps, proving each `(d, op) ∈ pf` gets its
    exact value while all registers outside `pf.map Prod.fst` are preserved! -/
private theorem exec_emitPostFix {prog : VerifiedProgram} :
    ∀ (pf : List (Reg × PostFixOp)) (st : VmState),
      11 ≤ st.regs.size →
      (∀ x ∈ pf, x.1.toNat < 7) →
      noDupNat (pf.map (fun x => x.1.toNat)) = true →
      (∀ d d0, (d, .copyFrom d0) ∈ pf → d0 ∉ pf.map Prod.fst) →
      CodeAt prog st.pc (emitPostFix pf) →
      ExecSteps prog pf.length st (fun st' =>
        st'.pc = st.pc + slotsLen (emitPostFix pf) ∧
        st'.mem = st.mem ∧
        (∀ r, r ∉ pf.map Prod.fst → st'.getReg r = st.getReg r) ∧
        (∀ d d0, (d, .copyFrom d0) ∈ pf → st'.getReg d = st.getReg d0) ∧
        (∀ d v, (d, .loadImm v) ∈ pf → st'.getReg d = v))
  | [], st, _, _, _, _, _ =>
    ExecSteps.refl prog st ⟨by simp [emitPostFix], rfl, (fun _ _ => rfl), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | (dst, op) :: rest, st, hsz, hlt, hnd, hdisj, hcode => by
    simp only [List.map_cons] at hnd
    obtain ⟨hdstNotInRest, hndRest⟩ := not_mem_of_noDupNat_cons hnd
    have hdstLt : dst.toNat < 7 := hlt (dst, op) (List.mem_cons_self ..)
    have hdstNotRestFst : dst ∉ rest.map Prod.fst := fun hm => by
      rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
      exact hdstNotInRest (List.mem_map.mpr ⟨x, hx, congrArg UInt8.toNat hxeq⟩)
    have hrestLt : ∀ x ∈ rest, x.1.toNat < 7 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hdisjRest : ∀ d d0, (d, .copyFrom d0) ∈ rest → d0 ∉ rest.map Prod.fst :=
      fun d d0 hm hm2 => hdisj d d0 (List.mem_cons_of_mem _ hm) (List.mem_cons_of_mem _ hm2)
    have hdisjDstRest : ∀ d d0, (d, .copyFrom d0) ∈ rest → d0 ≠ dst :=
      fun d d0 hm heq => hdisj d d0 (List.mem_cons_of_mem _ hm) (heq ▸ List.mem_cons_self ..)
    cases op with
    | copyFrom src =>
      simp only [emitPostFix] at hcode ⊢
      obtain ⟨_, hpc, hinsn, hrestCode⟩ := CodeAt.head hcode
      have hstep1 : ExecSteps prog 1 st (fun st1 =>
          st1.pc = st.pc + 1 ∧ st1.mem = st.mem ∧
          st1.getReg dst = st.getReg src ∧
          ∀ r, r ≠ dst → st1.getReg r = st.getReg r) := by
        refine ExecSteps.step1 hpc hinsn
          (st' := { (({ st with cu := st.cu - 1 } : VmState).setReg dst (st.getReg src)) with pc := st.pc + 1 }) ?_
        intro hcu
        have hs := stepInsn_at hcu hpc hinsn
        simp only [evalAlu64] at hs
        refine ⟨hs, rfl, by simp [VmState.setReg, array_set_bang_size], rfl, rfl, rfl,
          vmState_getReg_setReg_self _ dst _ (by simp; omega), fun r hr => vmState_getReg_setReg_ne _ dst r _ hr⟩
      rw [List.length_cons, Nat.add_comm]
      refine ExecSteps.trans hstep1 fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
      have hcodeRest : CodeAt prog st1.pc (emitPostFix rest) := by
        rw [hpc1]; exact hrestCode
      have hsub := exec_emitPostFix rest st1 (by omega) hrestLt hndRest hdisjRest hcodeRest
      refine ExecSteps.weaken hsub fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hpres2, hcp2, hld2⟩ := hP2
      refine ⟨by simp [Insn.slots]; omega, hmem2.trans hmem1, ?_, ?_, ?_⟩
      · intro r hr
        have hrNe : r ≠ dst := fun heq => hr (heq ▸ List.mem_cons_self ..)
        have hrNotRest : r ∉ rest.map Prod.fst := fun hm => hr (List.mem_cons_of_mem _ hm)
        exact (hpres2 r hrNotRest).trans (hoth1 r hrNe)
      · intro d d0 hmem
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · injection hEq with h1 h2; injection h2 with h2; subst h1; subst h2
          exact (hpres2 d hdstNotRestFst).trans hdst1
        · exact (hcp2 d d0 hmem').trans (hoth1 d0 (hdisjDstRest d d0 hmem'))
      · intro d v hmem
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · cases hEq
        · exact hld2 d v hmem'
    | loadImm v =>
      simp only [emitPostFix] at hcode ⊢
      obtain ⟨hheadCode, hrestCode⟩ := CodeAt.split_append hcode
      have hstep1 := exec_emitLoadU64 hheadCode (by omega)
      rw [List.length_cons, Nat.add_comm]
      refine ExecSteps.trans hstep1 fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hdst1, hoth1⟩ := hP1
      have hcodeRest : CodeAt prog st1.pc (emitPostFix rest) := by
        rw [hpc1]; exact hrestCode
      have hsub := exec_emitPostFix rest st1 (by omega) hrestLt hndRest hdisjRest hcodeRest
      refine ExecSteps.weaken hsub fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hpres2, hcp2, hld2⟩ := hP2
      refine ⟨by rw [slotsLen_append]; omega, hmem2.trans hmem1, ?_, ?_, ?_⟩
      · intro r hr
        have hrNe : r ≠ dst := fun heq => hr (heq ▸ List.mem_cons_self ..)
        have hrNotRest : r ∉ rest.map Prod.fst := fun hm => hr (List.mem_cons_of_mem _ hm)
        exact (hpres2 r hrNotRest).trans (hoth1 r hrNe)
      · intro d d0 hmem
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · cases hEq
        · exact (hcp2 d d0 hmem').trans (hoth1 d0 (hdisjDstRest d d0 hmem'))
      · intro d u hmem
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · injection hEq with h1 h2; injection h2 with h2; subst h1; subst h2
          exact (hpres2 d hdstNotRestFst).trans hdst1
        · exact hld2 d u hmem'

/-- The instructions of a parallel move: moves and constant loads between `r0..r9`. -/
inductive MoveInsn : Insn → Prop
  | mov {d s : Reg} (hd : d.toNat < 10) (hs : s.toNat < 10) : MoveInsn (.alu64Reg .mov d s)
  | imm {d : Reg} (v : Int32) (hd : d.toNat < 10) : MoveInsn (.alu64Imm .mov d v)
  | lddw {d : Reg} (v : UInt64) (hd : d.toNat < 10) : MoveInsn (.lddw d v)

theorem emitLoadU64_moveInsn {dst : Reg} (v : UInt64) (hd : dst.toNat < 10) :
    ∀ i ∈ emitLoadU64 dst v, MoveInsn i := by
  intro i hi
  unfold emitLoadU64 at hi
  dsimp only at hi
  split at hi <;> (simp only [List.mem_singleton] at hi; subst hi)
  · exact .imm _ hd
  · exact .lddw _ hd

private theorem emitPostFix_moveInsn :
    ∀ pf : List (Reg × PostFixOp),
      (∀ x ∈ pf, x.1.toNat < 7 ∧ ∀ s, x.2 = .copyFrom s → s.toNat < 7) →
      ∀ i ∈ emitPostFix pf, MoveInsn i
  | [], _, _, hi => by cases hi
  | (dst, .copyFrom src) :: rest, h, i, hi => by
    have h0 := h _ (List.mem_cons_self ..)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .mov (Nat.lt_trans h0.1 (by decide)) (Nat.lt_trans (h0.2 src rfl) (by decide))
    · exact emitPostFix_moveInsn rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) i hi
  | (dst, .loadImm v) :: rest, h, i, hi => by
    have h0 := h _ (List.mem_cons_self ..)
    rcases List.mem_append.mp hi with hi | hi
    · exact emitLoadU64_moveInsn v (Nat.lt_trans h0.1 (by decide)) i hi
    · exact emitPostFix_moveInsn rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) i hi

theorem emitArgParallelMoves_moveInsn {regMap : RegMap} {dstRegs : List Reg}
    {manyArgs : List LcnfArg} {insns : List Insn}
    (hwf : RegMapWf regMap)
    (hndDst : noDupNat (dstRegs.map (·.toNat)) = true)
    (hdstLt : ∀ r ∈ dstRegs, r.toNat < 7)
    (hemit : emitArgParallelMoves regMap dstRegs manyArgs = .ok insns) :
    ∀ i ∈ insns, MoveInsn i := by
  unfold emitArgParallelMoves at hemit
  cases hlen : (dstRegs.length != manyArgs.length) with
  | true =>
    simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hemit
  | false =>
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hemit
    have hlenEq : dstRegs.length = manyArgs.length := by
      simp only [bne_eq_false_iff_eq] at hlen; exact hlen
    cases hplan : planArgMoves regMap (dstRegs.zip manyArgs) [] with
    | error _ => simp [hplan] at hemit
    | ok pair =>
      obtain ⟨prim, pf⟩ := pair
      simp only [hplan, pure, Except.pure, Except.ok.injEq] at hemit
      let fullSrc := buildFullSrc prim
      have hzipFst : (dstRegs.zip manyArgs).map Prod.fst = dstRegs :=
        List.map_fst_zip (Nat.le_of_eq hlenEq)
      have hndZip : noDupNat ((dstRegs.zip manyArgs).map (fun p => p.1.toNat)) = true := by
        have hmap : (dstRegs.zip manyArgs).map (fun p => p.1.toNat) =
            ((dstRegs.zip manyArgs).map Prod.fst).map (·.toNat) := by
          simp [List.map_map, Function.comp_def]
        rw [hmap, hzipFst]; exact hndDst
      have hzipLt : ∀ p ∈ dstRegs.zip manyArgs, p.1.toNat < 7 := fun p hp =>
        hdstLt p.1 (hzipFst ▸ List.mem_map_of_mem hp)
      obtain ⟨hp1, hpf1, _, hndP2, _, _, _, hcopy⟩ :=
        planArgMoves_spec hwf (dstRegs.zip manyArgs) [] prim pf hndZip hzipLt
          (fun _ h => by cases h) rfl hplan
      have hfullSz : fullSrc.size = 7 := buildFullSrc_size prim
      have hfullLt : ∀ j (hj : j < fullSrc.size), fullSrc[j]'hj < 7 :=
        buildFullSrc_lt prim (fun x hx => (hp1 x hx).2.2.1)
      have hfullDist : NonFixedDistinctInDest 0 fullSrc :=
        buildFullSrc_nonFixedDistinct hndP2
      have hpmOpsLt := emitParallelMoves_ops_lt (fromSlot := 0) (top := 7) (src := fullSrc)
        (by rw [hfullSz]; omega) hfullLt
      generalize hpmEq : emitParallelMoves 0 7 fullSrc = pmRes at hpmOpsLt hemit
      obtain ⟨pmOps, pmTop⟩ := pmRes
      dsimp only at hpmOpsLt hemit
      have hpmSpec' : ∀ σ,
          (∀ j (hj : j < fullSrc.size), execMoves pmOps σ (0 + j) = σ fullSrc[j]) ∧
          pmTop ≤ 7 + fullSrc.size / 2 := by
        intro σ
        have hsp := execMoves_spec_nonFixed 0 7 fullSrc σ (by rw [hfullSz]; omega) hfullLt hfullDist
        rw [hpmEq] at hsp
        have hsp' :
            (∀ i (hi : i < fullSrc.size), execMoves pmOps σ (0 + i) = σ fullSrc[i]) ∧
            (∀ s, (s < 0 ∨ (0 + fullSrc.size ≤ s ∧ s < 7) ∨ pmTop ≤ s) → execMoves pmOps σ s = σ s) ∧
            7 ≤ pmTop ∧
            pmTop ≤ 7 + fullSrc.size / 2 ∧
            pmOps.size ≤ 3 * fullSrc.size / 2 ∧
            pmOps.size ≤ 2 * fullSrc.size ∧
            ((∀ j (hj : j < fullSrc.size), fullSrc[j] ≠ 0 + j → (σ fullSrc[j]).isSome = true) →
              MovesDefined pmOps σ) := hsp
        exact ⟨hsp'.1, hsp'.2.2.2.1⟩
      have hnewTopLe : pmTop ≤ 10 := by
        have h1 := (hpmSpec' (fun _ => none)).2
        rw [hfullSz] at h1; omega
      have hopsLt10 : ∀ op ∈ pmOps.toList, match op with | .mov d s => d < 10 ∧ s < 10 := by
        intro op hop
        have hlt := hpmOpsLt op hop
        cases op with
        | mov d s =>
          dsimp only at hlt
          exact ⟨Nat.lt_of_lt_of_le hlt.1 hnewTopLe, Nat.lt_of_lt_of_le hlt.2 hnewTopLe⟩
      subst hemit
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hi
        have h := hopsLt10 op hop
        cases op with
        | mov d s =>
          exact .mov (by rw [uint8_ofNat_toNat_lt (Nat.lt_trans h.1 (by decide))]; exact h.1)
            (by rw [uint8_ofNat_toNat_lt (Nat.lt_trans h.2 (by decide))]; exact h.2)
      · refine emitPostFix_moveInsn pf (fun x hx => ⟨(hpf1 x hx).2, fun s hs => ?_⟩) i hi
        obtain ⟨d, o⟩ := x
        dsimp only at hs
        subst hs
        obtain ⟨_, _, _, h7, _⟩ := hcopy _ _ hx
        exact h7

/-- **Master Parallel Argument Assignment Soundness (`exec_emitArgParallelMoves`):**
    Powered directly by `Trjitt.Lcnf.ParallelMoves.execMoves_spec_nonFixed`!
    For ANY `regMap`, ANY pairwise-distinct destination registers `dstRegs ⊆ {0..6}`,
    and ANY `manyArgs` (arbitrary cycles, duplicates, 64-bit literals):
    1. Every `(dst_i, arg_i)` pair ends with `st'.getReg dst_i = evalImpArg impEnv arg_i`,
    2. Every register `r < 7` NOT in `dstRegs` (e.g. lexically captured outer vars!) AND `r10`
       are 100% preserved (`st'.getReg r = st.getReg r`), and
    3. `st'.mem = st.mem` and `st'.pc = st.pc + slotsLen insns`! -/
theorem exec_emitArgParallelMoves {prog : VerifiedProgram}
    {impEnv : ImpEnv} {regMap : RegMap} {dstRegs : List Reg} {manyArgs : List LcnfArg}
    {insns : List Insn}
    (hwf : RegMapWf regMap)
    (hndDst : noDupNat (dstRegs.map (·.toNat)) = true)
    (hdstLt : ∀ r ∈ dstRegs, r.toNat < 7)
    (hemit : emitArgParallelMoves regMap dstRegs manyArgs = .ok insns) :
    ∃ k, k ≤ insns.length ∧ ∀ (st : VmState),
      11 ≤ st.regs.size →
      RegsAgree impEnv regMap st →
      CodeAt prog st.pc insns →
      ExecSteps prog k st (fun st' =>
        st'.pc = st.pc + slotsLen insns ∧
        st'.mem = st.mem ∧
        st'.getReg 10 = st.getReg 10 ∧
        (∀ r, r.toNat < 7 → r ∉ dstRegs → st'.getReg r = st.getReg r) ∧
        (∀ d a, (d, a) ∈ dstRegs.zip manyArgs →
          ∀ v, evalImpArg impEnv a = some v → st'.getReg d = v)) := by
  unfold emitArgParallelMoves at hemit
  cases hlen : (dstRegs.length != manyArgs.length) with
  | true =>
    simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hemit
  | false =>
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hemit
    have hlenEq : dstRegs.length = manyArgs.length := by
      simp only [bne_eq_false_iff_eq] at hlen; exact hlen
    cases hplan : planArgMoves regMap (dstRegs.zip manyArgs) [] with
    | error _ => simp [hplan] at hemit
    | ok pair =>
      obtain ⟨prim, pf⟩ := pair
      simp only [hplan, pure, Except.pure, Except.ok.injEq] at hemit
      let fullSrc := buildFullSrc prim
      have hzipFst : (dstRegs.zip manyArgs).map Prod.fst = dstRegs :=
        List.map_fst_zip (Nat.le_of_eq hlenEq)
      have hndZip : noDupNat ((dstRegs.zip manyArgs).map (fun p => p.1.toNat)) = true := by
        have hmap : (dstRegs.zip manyArgs).map (fun p => p.1.toNat) =
            ((dstRegs.zip manyArgs).map Prod.fst).map (·.toNat) := by
          simp [List.map_map, Function.comp_def]
        rw [hmap, hzipFst]; exact hndDst
      have hzipLt : ∀ p ∈ dstRegs.zip manyArgs, p.1.toNat < 7 := fun p hp =>
        hdstLt p.1 (hzipFst ▸ List.mem_map_of_mem hp)
      obtain ⟨hp1, hpf1, hndP1, hndP2, hndPf, hdisj, hcov, hcopy⟩ :=
        planArgMoves_spec hwf (dstRegs.zip manyArgs) [] prim pf hndZip hzipLt
          (fun _ h => by cases h) rfl hplan
      have hfullSz : fullSrc.size = 7 := buildFullSrc_size prim
      have hfullLt : ∀ j (hj : j < fullSrc.size), fullSrc[j]'hj < 7 :=
        buildFullSrc_lt prim (fun x hx => (hp1 x hx).2.2.1)
      have hfullDist : NonFixedDistinctInDest 0 fullSrc :=
        buildFullSrc_nonFixedDistinct hndP2
      have hpmOpsLt := emitParallelMoves_ops_lt (fromSlot := 0) (top := 7) (src := fullSrc)
        (by rw [hfullSz]; omega) hfullLt
      generalize hpmEq : emitParallelMoves 0 7 fullSrc = pmRes at hpmOpsLt hemit
      obtain ⟨pmOps, pmTop⟩ := pmRes
      dsimp only at hpmOpsLt hemit
      have hpmSpec' : ∀ σ,
          (∀ j (hj : j < fullSrc.size), execMoves pmOps σ (0 + j) = σ fullSrc[j]) ∧
          pmTop ≤ 7 + fullSrc.size / 2 := by
        intro σ
        have hsp := execMoves_spec_nonFixed 0 7 fullSrc σ (by rw [hfullSz]; omega) hfullLt hfullDist
        rw [hpmEq] at hsp
        have hsp' :
            (∀ i (hi : i < fullSrc.size), execMoves pmOps σ (0 + i) = σ fullSrc[i]) ∧
            (∀ s, (s < 0 ∨ (0 + fullSrc.size ≤ s ∧ s < 7) ∨ pmTop ≤ s) → execMoves pmOps σ s = σ s) ∧
            7 ≤ pmTop ∧
            pmTop ≤ 7 + fullSrc.size / 2 ∧
            pmOps.size ≤ 3 * fullSrc.size / 2 ∧
            pmOps.size ≤ 2 * fullSrc.size ∧
            ((∀ j (hj : j < fullSrc.size), fullSrc[j] ≠ 0 + j → (σ fullSrc[j]).isSome = true) →
              MovesDefined pmOps σ) := hsp
        exact ⟨hsp'.1, hsp'.2.2.2.1⟩
      have hnewTopLe : pmTop ≤ 10 := by
        have h1 := (hpmSpec' (fun _ => none)).2
        rw [hfullSz] at h1; omega
      have hopsLt10 : ∀ op ∈ pmOps.toList, match op with | .mov d s => d < 10 ∧ s < 10 := by
        intro op hop
        have hlt := hpmOpsLt op hop
        cases op with
        | mov d s =>
          dsimp only at hlt
          exact ⟨Nat.lt_of_lt_of_le hlt.1 hnewTopLe, Nat.lt_of_lt_of_le hlt.2 hnewTopLe⟩
      refine ⟨pmOps.toList.length + pf.length, by rw [← hemit]; simp, fun st hsz hagree hcode => ?_⟩
      rw [← hemit] at hcode ⊢
      obtain ⟨hpmCode, hpfCode⟩ := CodeAt.split_append hcode
      have hpmSpec := hpmSpec' (vmToSlotEnv st)
      have hstepPm := exec_moveOps_list pmOps.toList st hsz hopsLt10 hpmCode
      have hfoldEq : ∀ (ops : Array MoveOp) (σ : SlotEnv),
          ops.toList.foldl (fun acc op => execMovOp op acc) σ = execMoves ops σ := by
        intro ops σ; simp [execMoves, Array.foldl_toList]
      have hpfDisj : ∀ d d0, (d, .copyFrom d0) ∈ pf → d0 ∉ pf.map Prod.fst :=
        fun d d0 hm => let ⟨_, _, _, _, hnot⟩ := hcopy d d0 hm; hnot
      refine ExecSteps.trans hstepPm fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hmem1, hr10_1, hslot1⟩ := hP1
      rw [hfoldEq] at hslot1
      have hpmSlots : slotsLen (pmOps.toList.map moveOpToSbpf) = pmOps.toList.length :=
        slotsLen_map_moveOpToSbpf pmOps.toList
      have hcodePf : CodeAt prog st1.pc (emitPostFix pf) := by
        rw [hpc1, ← hpmSlots]; exact hpfCode
      have hstepPf := exec_emitPostFix pf st1 (by omega)
        (fun x hx => (hpf1 x hx).2) hndPf hpfDisj hcodePf
      -- Extract st1 register values from `execMoves_spec_nonFixed`!
      have hst1_reg : ∀ (r : Reg) (hr : r.toNat < 7),
          st1.getReg r = st.getReg (UInt8.ofNat (fullSrc[r.toNat]'(by rw [hfullSz]; exact hr))) := by
        intro r hr
        have hslotAt : vmToSlotEnv st1 r.toNat = execMoves pmOps (vmToSlotEnv st) r.toNat :=
          congrFun hslot1 r.toNat
        have hass := hpmSpec.1 r.toNat (by rw [hfullSz]; exact hr)
        simp only [Nat.zero_add] at hass
        rw [hass] at hslotAt
        have hsrcLt10 : fullSrc[r.toNat]'(by rw [hfullSz]; exact hr) < 10 := by
          have := hfullLt r.toNat (by rw [hfullSz]; exact hr); omega
        unfold vmToSlotEnv at hslotAt
        simp only [show r.toNat < 10 by omega, hsrcLt10, ↓reduceIte, Option.some.injEq] at hslotAt
        have hofR : UInt8.ofNat r.toNat = r := UInt8.eq_of_toBitVec_eq (by simp)
        rw [hofR] at hslotAt
        exact hslotAt
      refine ExecSteps.weaken hstepPf fun st2 hP2 => ?_
      obtain ⟨hpc2, hmem2, hpres2, hcp2, hld2⟩ := hP2
      refine ⟨by rw [slotsLen_append, hpmSlots]; omega, hmem2.trans hmem1, ?_, ?_, ?_⟩
      · have h10NotPf : (10 : Reg) ∉ pf.map Prod.fst := fun hm => by
          rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
          have := (hpf1 x hx).2
          rw [hxeq] at this; exact absurd this (by decide)
        exact (hpres2 10 h10NotPf).trans hr10_1
      · intro r hrLt hrNotDst
        have hrNotPf : r ∉ pf.map Prod.fst := fun hm => by
          rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
          have hxIn := (hpf1 x hx).1
          rw [hzipFst, hxeq] at hxIn
          exact hrNotDst hxIn
        have hrNotPrim : ∀ x ∈ prim, x.1.toNat ≠ r.toNat := fun x hx heq => by
          have hxEq : x.1 = r := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
          have hxIn := (hp1 x hx).1
          rw [hzipFst, hxEq] at hxIn
          exact hrNotDst hxIn
        have h1 := hpres2 r hrNotPf
        have h2 := hst1_reg r hrLt
        have h3 := buildFullSrc_at_not_mem hrLt hrNotPrim
        rw [h3] at h2
        have hofR : UInt8.ofNat r.toNat = r := UInt8.eq_of_toBitVec_eq (by simp)
        rw [hofR] at h2
        exact h1.trans h2
      · intro d a hmemZip v hevalA
        have hc := hcov (d, a) hmemZip
        have hdLt : d.toNat < 7 := hzipLt (d, a) hmemZip
        cases a with
        | erased => simp at hc
        | litU64 u =>
          simp only [evalImpArg, Option.some.injEq] at hevalA
          subst hevalA
          exact hld2 d u hc
        | var id =>
          simp only [evalImpArg] at hevalA
          obtain ⟨srcReg, hlu, hor⟩ := hc
          obtain ⟨v', hv', hregS⟩ := hagree id srcReg hlu
          rw [hv', Option.some.injEq] at hevalA
          subst hevalA
          rcases hor with hInPrim | ⟨d0, hInPf, hS⟩
          · have hdNotPf : d ∉ pf.map Prod.fst := fun hm =>
              hdisj d d (List.mem_map.mpr ⟨(d, srcReg.toNat), hInPrim, rfl⟩) hm rfl
            have h1 := hpres2 d hdNotPf
            have h2 := hst1_reg d hdLt
            have h3 := buildFullSrc_at_mem hndP1 hInPrim hdLt
            rw [h3] at h2
            have hofS : UInt8.ofNat srcReg.toNat = srcReg := UInt8.eq_of_toBitVec_eq (by simp)
            rw [hofS] at h2
            exact (h1.trans h2).trans hregS
          · rcases hS with hEmpty | hInPrim0
            · cases hEmpty
            · have hd0Lt : d0.toNat < 7 := (hp1 (d0, srcReg.toNat) hInPrim0).2.1
              have h1 := hcp2 d d0 hInPf
              have h2 := hst1_reg d0 hd0Lt
              have h3 := buildFullSrc_at_mem hndP1 hInPrim0 hd0Lt
              rw [h3] at h2
              have hofS : UInt8.ofNat srcReg.toNat = srcReg := UInt8.eq_of_toBitVec_eq (by simp)
              rw [hofS] at h2
              exact (h1.trans h2).trans hregS


end Trjitt.Lcnf
