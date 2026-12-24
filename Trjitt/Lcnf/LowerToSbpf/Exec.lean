import Trjitt.Lcnf.LowerToSbpf.Compile

/-!
# Execution combinators and the emitter lemmas

`CodeAt prog pc code` says `code` sits in `prog` at `pc`. `ExecSteps` runs straight-line code for
a fixed number of steps to a state satisfying a predicate; `ReachesHalt` runs to a halt.
`stepInsn_at` unfolds one step. `locVal st l` is the content of location `l`, a register or a word of
the stack frame, and `Kept k D st st'` says that a run changed no location but those of `D` and
nothing the source program can see. The lemmas here run the emitters, down to the parallel moves of
jumps (`emitArgMoves`, over `Trjitt.Lcnf.ParallelMoves`).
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

/-! ### 7. Locations -/

/-- The content of a location. -/
def locVal (st : VmState) (l : Nat) : UInt64 :=
  if l < 10 then st.getReg (locReg l) else slotVal st.mem (l - 10)

theorem locVal_reg {st : VmState} {l : Nat} (h : l < 10) : locVal st l = st.getReg (locReg l) := by
  simp [locVal, h]

theorem locVal_word {st : VmState} {l : Nat} (h : ¬ l < 10) :
    locVal st l = slotVal st.mem (l - 10) := by
  simp [locVal, h]

theorem locReg_toNat {l : Nat} (h : l < 10) : (locReg l).toNat = l :=
  uint8_ofNat_toNat_lt (by omega)

theorem locReg_ne {l : Nat} {r : Reg} (h : l < 10) (hr : r.toNat ≠ l) : locReg l ≠ r :=
  fun he => hr (by rw [← he, locReg_toNat h])

theorem locOk_iff {k : Nat} {l : Nat} : locOk k l = true ↔ l < 8 ∨ (10 ≤ l ∧ l < 10 + k) := by
  simp [locOk]

/-- What a compiled function needs of the machine: eleven registers and, when it keeps `k ≠ 0` words
    in the frame, the frame of the runtime with `r10` at its end. -/
structure Ready (k : Nat) (st : VmState) : Prop where
  size : 11 ≤ st.regs.size
  mem : FrameOk k st.mem
  fp : k = 0 ∨ st.getReg 10 = entryFp

/-- From `st` to `st'` nothing changed that the source program can see, and no location but those
    of `D`. -/
structure Kept (k : Nat) (D : List Nat) (st st' : VmState) : Prop where
  mask : frameMask k st'.mem = frameMask k st.mem
  mem : FrameOk k st.mem → FrameOk k st'.mem
  fp : st'.getReg 10 = st.getReg 10
  locs : ∀ l, locOk k l = true → l ∉ D → locVal st' l = locVal st l

theorem Kept.ready {k : Nat} {D : List Nat} {st st' : VmState} (h : Kept k D st st')
    (hs : st'.regs.size = st.regs.size) (hr : Ready k st) : Ready k st' :=
  ⟨by rw [hs]; exact hr.size, h.mem hr.mem, by rw [h.fp]; exact hr.fp⟩

theorem Kept.trans {k : Nat} {D D' : List Nat} {a b c : VmState} (h1 : Kept k D a b)
    (h2 : Kept k D' b c) (hs : ∀ l ∈ D', l ∈ D) : Kept k D a c :=
  ⟨h2.mask.trans h1.mask, fun h => h2.mem (h1.mem h), h2.fp.trans h1.fp, fun l hl hn =>
    (h2.locs l hl fun hm => hn (hs l hm)).trans (h1.locs l hl hn)⟩

theorem Kept.mono {k : Nat} {D D' : List Nat} {a b : VmState} (h : Kept k D a b)
    (hs : ∀ l ∈ D, l ∈ D') : Kept k D' a b :=
  ⟨h.mask, h.mem, h.fp, fun l hl hn => h.locs l hl fun hm => hn (hs l hm)⟩

/-- A run that changed only the scratch registers. -/
theorem Kept.of_scratch {k : Nat} {st st' : VmState} (hm : st'.mem = st.mem)
    (hr : ∀ r : Reg, r ≠ 8 → r ≠ 9 → st'.getReg r = st.getReg r) : Kept k [] st st' := by
  refine ⟨by rw [hm], fun h => by rw [hm]; exact h, hr 10 (by decide) (by decide), fun l hl _ => ?_⟩
  by_cases h10 : l < 10
  · rw [locVal_reg h10, locVal_reg h10]
    have h8 : l < 8 := by rcases locOk_iff.mp hl with h | h <;> omega
    exact hr _ (locReg_ne h10 (by simp; omega)) (locReg_ne h10 (by simp; omega))
  · rw [locVal_word h10, locVal_word h10, hm]

/-- A run that changed the scratch registers and `dstReg l`. -/
theorem Kept.of_dst {k : Nat} {l : Nat} {st st' : VmState} (hl : locOk k l = true)
    (hm : st'.mem = st.mem)
    (hr : ∀ r : Reg, r ≠ 8 → r ≠ 9 → r ≠ dstReg l → st'.getReg r = st.getReg r) :
    Kept k [l] st st' := by
  have hd10 : (10 : Reg) ≠ dstReg l := by
    unfold dstReg
    split
    · rename_i h; exact (locReg_ne h (by simp; omega)).symm
    · decide
  refine ⟨by rw [hm], fun h => by rw [hm]; exact h, hr 10 (by decide) (by decide) hd10,
    fun x hx hn => ?_⟩
  by_cases h10 : x < 10
  · rw [locVal_reg h10, locVal_reg h10]
    have h8 : x < 8 := by rcases locOk_iff.mp hx with h | h <;> omega
    refine hr _ (locReg_ne h10 (by simp; omega)) (locReg_ne h10 (by simp; omega)) ?_
    unfold dstReg
    split
    · rename_i h
      refine locReg_ne h10 ?_
      rw [locReg_toNat h]
      exact fun he => hn (by simp [he])
    · exact locReg_ne h10 (by simp; omega)
  · rw [locVal_word h10, locVal_word h10, hm]

/-- Agreement between the imperative scalar environment, the location map and the machine. -/
def RegsAgree (impEnv : ImpEnv) (regMap : RegMap) (vm : VmState) : Prop :=
  ∀ id l, regMapLookup regMap id = some l →
    ∃ v, impEnv id = some v ∧ locVal vm l = v

/-- Every location bound in `regMap` is valid. -/
def RegMapWf (k : Nat) (regMap : RegMap) : Prop :=
  ∀ p ∈ regMap, locOk k p.2 = true

theorem regMapLookup_mem {m : RegMap} {id : Nat} {r : Nat}
    (h : regMapLookup m id = some r) : (id, r) ∈ m := by
  unfold regMapLookup at h
  cases hf : m.find? (fun p => p.1 == id) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp1 : p.1 = id := by simpa using List.find?_some hf
    cases p; simp only at hp1 h; subst hp1; subst h; exact hmem

theorem regMapLookup_filter_key (m : RegMap) (pred : Nat → Bool) (id : Nat) (r : Nat)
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

theorem regMapLookup_cons_ne {id k : Nat} {r : Nat} {m : RegMap} (hne : id ≠ k) :
    regMapLookup ((k, r) :: m) id = regMapLookup m id := by
  have hbeq : (k == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  simp [regMapLookup, hbeq]


theorem regMapLookup_ok {k : Nat} {m : RegMap} (hwf : RegMapWf k m) {id : Nat} {l : Nat}
    (h : regMapLookup m id = some l) : locOk k l = true :=
  hwf (id, l) (regMapLookup_mem h)

/-- A variable argument has its value in its location. -/
theorem RegsAgree.var {impEnv : ImpEnv} {regMap : RegMap} {st : VmState} {id : Nat} {l : Nat}
    {v : UInt64} (h : RegsAgree impEnv regMap st) (hl : regMapLookup regMap id = some l)
    (hv : evalImpArg impEnv (.var id) = some v) : locVal st l = v := by
  obtain ⟨v', h1, h2⟩ := h id l hl
  simp only [evalImpArg] at hv
  rw [h1, Option.some.injEq] at hv
  exact h2.trans hv

theorem RegsAgree.kept {k : Nat} {D : List Nat} {impEnv : ImpEnv} {regMap : RegMap}
    {st st' : VmState} (h : RegsAgree impEnv regMap st) (hwf : RegMapWf k regMap)
    (hk : Kept k D st st') (hd : ∀ p ∈ regMap, p.2 ∉ D) : RegsAgree impEnv regMap st' :=
  fun id l hl => by
    obtain ⟨v, h1, h2⟩ := h id l hl
    have hm := regMapLookup_mem hl
    exact ⟨v, h1, (hk.locs l (hwf _ hm) (hd _ hm)).trans h2⟩

/-! ### 8. Instructions -/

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


/-- The ALU instruction `d := d op imm` when it computes `v`. -/
theorem exec_immInsn {prog : VerifiedProgram} {st : VmState} {w : AluWidth} {aop : AluOp}
    {d : Reg} {i : Int32} {v : UInt64}
    (hcode : CodeAt prog st.pc [w.immInsn aop d i]) (hd : d.toNat < st.regs.size)
    (hev : w.evalImm aop (st.getReg d) i = some v) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ st'.mem = st.mem ∧
      st'.getReg d = v ∧ ∀ r, r ≠ d → st'.getReg r = st.getReg r) := by
  obtain ⟨hver, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ExecSteps.step_setReg hpc hinsn hd fun hcu => ?_
  rw [stepInsn_at hcu hpc hinsn]
  cases w with
  | w64 =>
    have hev' : evalAlu64 prog.version aop true (({ st with cu := st.cu - 1 } : VmState).getReg d)
        (sext32To64 i) = some v := by rw [hver]; exact hev
    simp only [AluWidth.immInsn, hev', Insn.slots]
  | w32 =>
    have hev' : evalAlu32 prog.version aop true (({ st with cu := st.cu - 1 } : VmState).getReg d)
        (sext32To64 i) = some v := by rw [hver]; exact hev
    simp only [AluWidth.immInsn, hev', Insn.slots]

/-- A load that succeeds. -/
theorem exec_ldx {prog : VerifiedProgram} {st : VmState} {w : MemWidth} {d s : Reg} {off : Int16}
    {v : UInt64} (hcode : CodeAt prog st.pc [.ldx w d s off]) (hd : d.toNat < st.regs.size)
    (hld : st.mem.load w (effMemAddr (st.getReg s) off) = some v) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ st'.mem = st.mem ∧
      st'.getReg d = v ∧ ∀ r, r ≠ d → st'.getReg r = st.getReg r) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ExecSteps.step_setReg hpc hinsn hd fun hcu => ?_
  have hs := stepInsn_at hcu hpc hinsn
  simp only [GuestMem.loadWithCfg, CodeAt.noGaps hcode, Bool.not_false, ↓reduceIte] at hs
  rw [hs]
  have hld' : ({ st with cu := st.cu - 1 } : VmState).mem.load w
      (({ st with cu := st.cu - 1 } : VmState).getReg s + Int64.toUInt64 (Int64.ofInt off.toInt)) =
      some v := hld
  simp only [hld', Insn.slots]

/-- A load that faults. -/
theorem exec_ldx_none {prog : VerifiedProgram} {st : VmState} {w : MemWidth} {d s : Reg}
    {off : Int16} (hcode : CodeAt prog st.pc [.ldx w d s off])
    (hld : st.mem.load w (effMemAddr (st.getReg s) off) = none) :
    ReachesHalt prog 1 st .accessViolation (fun _ => True) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ReachesHalt.step1 fun hcu => ?_
  have hs := stepInsn_at hcu hpc hinsn
  simp only [GuestMem.loadWithCfg, CodeAt.noGaps hcode, Bool.not_false, ↓reduceIte] at hs
  rw [hs]
  have hld' : ({ st with cu := st.cu - 1 } : VmState).mem.load w
      (({ st with cu := st.cu - 1 } : VmState).getReg s + Int64.toUInt64 (Int64.ofInt off.toInt)) =
      none := hld
  simp only [hld']
  exact ⟨_, rfl, trivial⟩

/-- What a store instruction writes: a register or an immediate. -/
def storeInsn (w : MemWidth) (a : Reg) (off : Int16) : CmpSrc → Insn
  | .reg r => .stx w a r off
  | .imm i => .stImm w a off i

/-- A store that succeeds. -/
theorem exec_store {prog : VerifiedProgram} {st : VmState} {w : MemWidth} {a : Reg} {off : Int16}
    {src : CmpSrc} {m' : GuestMem} (hcode : CodeAt prog st.pc [storeInsn w a off src])
    (hst : st.mem.store w (effMemAddr (st.getReg a) off) (src.val st) = some m') :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ st'.mem = m' ∧
      ∀ r, st'.getReg r = st.getReg r) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ExecSteps.step1 hpc hinsn
    (st' := { st with cu := st.cu - 1, mem := m', pc := st.pc + 1 }) fun hcu => ?_
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have hs := stepInsn_at hcu hpc hinsn
  cases src with
  | reg r =>
    simp only [storeInsn, GuestMem.storeWithCfg, CodeAt.noGaps hcode, Bool.not_false, ↓reduceIte] at hs
    rw [hs]
    have hst' : ({ st with cu := st.cu - 1 } : VmState).mem.store w
        (({ st with cu := st.cu - 1 } : VmState).getReg a + Int64.toUInt64 (Int64.ofInt off.toInt))
        (({ st with cu := st.cu - 1 } : VmState).getReg r) = some m' := hst
    simp only [hst', Insn.slots]
  | imm i =>
    simp only [storeInsn, GuestMem.storeWithCfg, CodeAt.noGaps hcode, Bool.not_false, ↓reduceIte] at hs
    rw [hs]
    have hst' : ({ st with cu := st.cu - 1 } : VmState).mem.store w
        (({ st with cu := st.cu - 1 } : VmState).getReg a + Int64.toUInt64 (Int64.ofInt off.toInt))
        (sext32To64 i) = some m' := hst
    simp only [hst', Insn.slots]

/-- A store that faults. -/
theorem exec_store_none {prog : VerifiedProgram} {st : VmState} {w : MemWidth} {a : Reg}
    {off : Int16} {src : CmpSrc} (hcode : CodeAt prog st.pc [storeInsn w a off src])
    (hst : st.mem.store w (effMemAddr (st.getReg a) off) (src.val st) = none) :
    ReachesHalt prog 1 st .accessViolation (fun _ => True) := by
  obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hcode
  refine ReachesHalt.step1 fun hcu => ?_
  have hs := stepInsn_at hcu hpc hinsn
  cases src with
  | reg r =>
    simp only [storeInsn, GuestMem.storeWithCfg, CodeAt.noGaps hcode, Bool.not_false, ↓reduceIte] at hs
    rw [hs]
    have hst' : ({ st with cu := st.cu - 1 } : VmState).mem.store w
        (({ st with cu := st.cu - 1 } : VmState).getReg a + Int64.toUInt64 (Int64.ofInt off.toInt))
        (({ st with cu := st.cu - 1 } : VmState).getReg r) = none := hst
    simp only [hst']
    exact ⟨_, rfl, trivial⟩
  | imm i =>
    simp only [storeInsn, GuestMem.storeWithCfg, CodeAt.noGaps hcode, Bool.not_false, ↓reduceIte] at hs
    rw [hs]
    have hst' : ({ st with cu := st.cu - 1 } : VmState).mem.store w
        (({ st with cu := st.cu - 1 } : VmState).getReg a + Int64.toUInt64 (Int64.ofInt off.toInt))
        (sext32To64 i) = none := hst
    simp only [hst']
    exact ⟨_, rfl, trivial⟩

/-! ### 9. Frame words, operands and constants -/

private theorem word_addr {k : Nat} {st : VmState} {l : Nat} (hr : Ready k st)
    (hl : locOk k l = true) (h10 : ¬ l < 10) :
    l - 10 < k ∧ effMemAddr (st.getReg 10) (slotOff (l - 10)) = slotAddr (l - 10) := by
  have hlt : l - 10 < k := by rcases locOk_iff.mp hl with h | h <;> omega
  refine ⟨hlt, ?_⟩
  rcases hr.fp with h0 | hfp
  · omega
  · unfold effMemAddr
    rw [hfp]
    refine slotAddr_eq _ ?_
    rcases hr.mem with h0 | ⟨h, _⟩ <;> omega

theorem exec_frameLoad {prog : VerifiedProgram} {k : Nat} {st : VmState} {d : Reg} {l : Nat}
    (hr : Ready k st) (hl : locOk k l = true) (h10 : ¬ l < 10) (hd : d.toNat < 10)
    (hcode : CodeAt prog st.pc [frameLoad d l]) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ st'.mem = st.mem ∧
      st'.getReg d = locVal st l ∧ ∀ r, r ≠ d → st'.getReg r = st.getReg r) := by
  obtain ⟨hlt, ha⟩ := word_addr hr hl h10
  refine exec_ldx hcode (by have := hr.size; omega) ?_
  rw [ha, locVal_word h10]
  exact load_slot hr.mem hlt

/-- Storing into a frame word changes that word and nothing else. -/
theorem exec_wordStore {prog : VerifiedProgram} {k : Nat} {st : VmState} {l : Nat} {src : CmpSrc}
    (hr : Ready k st) (hl : locOk k l = true) (h10 : ¬ l < 10)
    (hcode : CodeAt prog st.pc [storeInsn .b8 10 (slotOff (l - 10)) src]) :
    ExecSteps prog 1 st (fun st' => st'.pc = st.pc + 1 ∧ Kept k [l] st st' ∧
      locVal st' l = src.val st ∧ ∀ r, st'.getReg r = st.getReg r) := by
  obtain ⟨hlt, ha⟩ := word_addr hr hl h10
  obtain ⟨m', h1, h2, h3, h4, h5⟩ := store_slot hr.mem hlt (src.val st)
  refine ExecSteps.weaken (exec_store hcode (by rw [ha]; exact h1)) fun st' hP => ?_
  obtain ⟨hpc, hm, hreg⟩ := hP
  refine ⟨hpc, ⟨by rw [hm]; exact h2, fun _ => by rw [hm]; exact h3, hreg 10, fun x hx hn => ?_⟩,
    by rw [locVal_word h10, hm]; exact h4, hreg⟩
  by_cases hx10 : x < 10
  · rw [locVal_reg hx10, locVal_reg hx10]; exact hreg _
  · rw [locVal_word hx10, locVal_word hx10, hm]
    have hxl : x ≠ l := fun he => hn (by simp [he])
    exact h5 (x - 10) (by rcases locOk_iff.mp hx with h | h <;> omega) (by omega)

theorem slotsLen_loadLoc (d : Reg) (l : Nat) : slotsLen (loadLoc d l) = (loadLoc d l).length := by
  unfold loadLoc frameLoad; split <;> (try split) <;> rfl

theorem exec_loadLoc {prog : VerifiedProgram} {k : Nat} {st : VmState} {d : Reg} {l : Nat}
    (hr : Ready k st) (hl : locOk k l = true ∨ l < 10) (hd : d.toNat < 10)
    (hcode : CodeAt prog st.pc (loadLoc d l)) :
    ExecSteps prog (loadLoc d l).length st (fun st' =>
      st'.pc = st.pc + slotsLen (loadLoc d l) ∧ st'.mem = st.mem ∧
      st'.getReg d = locVal st l ∧ ∀ r, r ≠ d → st'.getReg r = st.getReg r) := by
  have hsz := hr.size
  unfold loadLoc at hcode ⊢
  by_cases h10 : l < 10
  · simp only [h10, ↓reduceIte] at hcode ⊢
    by_cases he : (locReg l == d) = true
    · have he' : locReg l = d := beq_iff_eq.mp he
      simp only [he, ↓reduceIte]
      exact ExecSteps.refl prog st ⟨rfl, rfl, by rw [locVal_reg h10, he'], fun _ _ => rfl⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      rw [locVal_reg h10]
      exact exec_mov hcode (by omega)
  · simp only [h10, ↓reduceIte] at hcode ⊢
    exact exec_frameLoad hr (hl.resolve_right h10) h10 hd hcode

theorem exec_emitLoadArg {prog : VerifiedProgram} {k : Nat} {st : VmState}
    {impEnv : ImpEnv} {regMap : RegMap} {dst : Reg} {a : LcnfArg} {insns : List Insn} {v : UInt64}
    (hr : Ready k st) (hwf : RegMapWf k regMap)
    (hagree : RegsAgree impEnv regMap st)
    (heval : evalImpArg impEnv a = some v)
    (hemit : emitLoadArg dst regMap a = .ok insns)
    (hcode : CodeAt prog st.pc insns)
    (hdst : dst.toNat < 10) :
    ExecSteps prog insns.length st (fun st' =>
      st'.pc = st.pc + slotsLen insns ∧
      st'.mem = st.mem ∧
      st'.getReg dst = v ∧
      ∀ r, r ≠ dst → st'.getReg r = st.getReg r) := by
  have hsz := hr.size
  cases a with
  | var id =>
    simp only [emitLoadArg] at hemit
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at hemit
    | some l =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq] at hemit
      subst hemit
      rw [← hagree.var hlu heval]
      exact exec_loadLoc hr (.inl (regMapLookup_ok hwf hlu)) hdst hcode
  | litU64 u =>
    simp only [emitLoadArg, pure, Except.pure, Except.ok.injEq] at hemit
    simp only [evalImpArg, Option.some.injEq] at heval
    subst hemit; subst heval
    rw [emitLoadU64_length]
    exact exec_emitLoadU64 hcode (by omega)
  | erased => simp [emitLoadArg, throw, throwThe, MonadExceptOf.throw] at hemit

/-- Running the instructions of `argReg scratch regMap a` leaves the value of `a` in the
    returned register and changes no register but `scratch`. -/
theorem exec_argReg {prog : VerifiedProgram} {k : Nat} {st : VmState}
    {impEnv : ImpEnv} {regMap : RegMap} {scratch : Reg} {a : LcnfArg}
    {pre : List Insn} {r : Reg} {v : UInt64}
    (hr : Ready k st) (hwf : RegMapWf k regMap)
    (hagree : RegsAgree impEnv regMap st)
    (heval : evalImpArg impEnv a = some v)
    (hemit : argReg scratch regMap a = .ok (pre, r))
    (hcode : CodeAt prog st.pc pre)
    (hsc : scratch.toNat < 10) :
    ExecSteps prog pre.length st (fun st' =>
      st'.pc = st.pc + slotsLen pre ∧ st'.mem = st.mem ∧ st'.getReg r = v ∧
      ∀ x, x ≠ scratch → st'.getReg x = st.getReg x) := by
  have hsz := hr.size
  cases a with
  | var id =>
    simp only [argReg] at hemit
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at hemit
    | some l =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq] at hemit
      have hv := hagree.var hlu heval
      by_cases h10 : l < 10
      · simp only [h10, ↓reduceIte, Prod.mk.injEq] at hemit
        obtain ⟨rfl, rfl⟩ := hemit
        exact ExecSteps.refl prog st ⟨by simp, rfl, by rw [← locVal_reg h10]; exact hv, fun _ _ => rfl⟩
      · simp only [h10, ↓reduceIte, Prod.mk.injEq] at hemit
        obtain ⟨rfl, rfl⟩ := hemit
        rw [← hv]
        exact exec_frameLoad hr (regMapLookup_ok hwf hlu) h10 hsc hcode
  | litU64 u =>
    simp only [argReg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
    obtain ⟨rfl, rfl⟩ := hemit
    simp only [evalImpArg, Option.some.injEq] at heval
    subst heval
    rw [emitLoadU64_length]
    exact exec_emitLoadU64 hcode (by omega)
  | erased => simp [argReg, throw, throwThe, MonadExceptOf.throw] at hemit

/-- The register `argReg scratch regMap a` returns is `scratch`, or one of `r0..r7` that holds the
    value of `a` without an instruction. -/
theorem argReg_reg {k : Nat} {scratch : Reg} {regMap : RegMap} {a : LcnfArg} {pre : List Insn}
    {r : Reg} (hwf : RegMapWf k regMap) (hemit : argReg scratch regMap a = .ok (pre, r)) :
    r = scratch ∨ (r.toNat < 8 ∧ pre = [] ∧ ∀ (impEnv : ImpEnv) (st : VmState) (v : UInt64),
      RegsAgree impEnv regMap st → evalImpArg impEnv a = some v → st.getReg r = v) := by
  cases a with
  | var id =>
    simp only [argReg] at hemit
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at hemit
    | some l =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq] at hemit
      by_cases h10 : l < 10
      · simp only [h10, ↓reduceIte, Prod.mk.injEq] at hemit
        obtain ⟨rfl, rfl⟩ := hemit
        refine .inr ⟨?_, rfl, fun impEnv st v ha hv => ?_⟩
        · rw [locReg_toNat h10]
          rcases locOk_iff.mp (regMapLookup_ok hwf hlu) with h | h <;> omega
        · rw [← locVal_reg h10]; exact ha.var hlu hv
      · simp only [h10, ↓reduceIte, Prod.mk.injEq] at hemit
        exact .inl hemit.2.symm
  | litU64 u =>
    simp only [argReg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hemit
    exact Or.inl hemit.2.symm
  | erased => simp [argReg, throw, throwThe, MonadExceptOf.throw] at hemit

theorem imm32?_val {v : UInt64} {i : Int32} (h : imm32? v = some i) : sext32To64 i = v := by
  unfold imm32? at h
  dsimp only at h
  split at h
  · rename_i hs; cases h; exact beq_iff_eq.mp hs
  · cases h

theorem dstReg_lt (l : Nat) : (dstReg l).toNat < 10 := by
  unfold dstReg
  split
  · rename_i h; rw [locReg_toNat h]; exact h
  · decide

/-- `writeBack l` moves the value from `dstReg l` to `l`. -/
theorem exec_writeBack {prog : VerifiedProgram} {k : Nat} {st : VmState} {l : Nat}
    (hr : Ready k st) (hl : locOk k l = true) (hcode : CodeAt prog st.pc (writeBack l)) :
    ExecSteps prog (writeBack l).length st (fun st' =>
      st'.pc = st.pc + slotsLen (writeBack l) ∧ Kept k [l] st st' ∧
      locVal st' l = st.getReg (dstReg l)) := by
  unfold writeBack dstReg at *
  by_cases h10 : l < 10
  · simp only [h10, ↓reduceIte] at hcode ⊢
    exact ExecSteps.refl prog st ⟨rfl, ⟨rfl, id, rfl, fun _ _ _ => rfl⟩, locVal_reg h10⟩
  · simp only [h10, ↓reduceIte] at hcode ⊢
    exact ExecSteps.weaken (exec_wordStore (src := .reg 8) hr hl h10 hcode) fun st' hP =>
      ⟨hP.1, hP.2.1, hP.2.2.1⟩

/-- `emitConst l v` puts `v` into `l`. -/
theorem exec_emitConst {prog : VerifiedProgram} {k : Nat} {st : VmState} {l : Nat} {v : UInt64}
    (hr : Ready k st) (hl : locOk k l = true) (hcode : CodeAt prog st.pc (emitConst l v)) :
    ExecSteps prog (emitConst l v).length st (fun st' =>
      st'.pc = st.pc + slotsLen (emitConst l v) ∧ Kept k [l] st st' ∧ locVal st' l = v) := by
  have hsz := hr.size
  unfold emitConst at *
  by_cases h10 : l < 10
  · simp only [h10, ↓reduceIte] at hcode ⊢
    rw [emitLoadU64_length]
    refine ExecSteps.weaken (exec_emitLoadU64 hcode (by rw [locReg_toNat h10]; omega)) fun st' hP => ?_
    refine ⟨hP.1, Kept.of_dst hl hP.2.1 fun r _ _ hr => hP.2.2.2 r ?_, by rw [locVal_reg h10]; exact hP.2.2.1⟩
    simpa [dstReg, h10] using hr
  · simp only [h10, ↓reduceIte] at hcode ⊢
    cases hi : imm32? v with
    | some i =>
      simp only [hi] at hcode ⊢
      refine ExecSteps.weaken (exec_wordStore (src := .imm i) hr hl h10 hcode) fun st' hP =>
        ⟨hP.1, hP.2.1, hP.2.2.1.trans (imm32?_val hi)⟩
    | none =>
      simp only [hi] at hcode ⊢
      obtain ⟨hc1, hc2⟩ := CodeAt.split_append (a := [.lddw 9 v]) (b := [frameStore l 9]) hcode
      obtain ⟨_, hpc, hinsn⟩ := CodeAt.singleton hc1
      have h1 : ExecSteps prog 1 st (fun st1 => st1.pc = st.pc + 2 ∧ st1.mem = st.mem ∧
          st1.getReg 9 = v ∧ ∀ r, r ≠ 9 → st1.getReg r = st.getReg r) :=
        ExecSteps.step_setReg hpc hinsn (by simp; omega) fun hcu => by
          rw [stepInsn_at hcu hpc hinsn]; rfl
      refine ExecSteps.trans (k2 := 1) h1 fun st1 hP1 hsz1 _ => ?_
      obtain ⟨hpc1, hm1, h91, ho1⟩ := hP1
      have hk1 : Kept k [] st st1 := Kept.of_scratch hm1 fun r _ h9 => ho1 r h9
      refine ExecSteps.weaken (exec_wordStore (src := .reg 9) (hk1.ready hsz1 hr) hl h10
        (by rw [hpc1]; exact hc2)) fun st2 hP2 => ?_
      exact ⟨by rw [hP2.1, hpc1]; rfl, (hk1.mono nofun).trans hP2.2.1 fun _ h => h,
        hP2.2.2.1.trans h91⟩

/-! ### 10. Allocation -/

theorem allocLoc_spec {pl : AllocPlan} {jpMap : JpMap} {used : List Nat} {x : Nat}
    {near avoid : List Nat} {l : Nat} (h : allocLoc pl jpMap used x near avoid = some l) :
    locOk pl.frame l = true ∧ l ∉ used := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1, list_contains_false_iff.mp this.2⟩

theorem allocLocs_spec {pl : AllocPlan} {jpMap : JpMap} :
    ∀ {xs : List (Nat × List Nat)} {used ls : List Nat}, allocLocs pl jpMap xs used = some ls →
      ls.length = xs.length ∧ (∀ l ∈ ls, locOk pl.frame l = true ∧ l ∉ used) ∧ ls.Nodup
  | [], _, _, h => by
    simp only [allocLocs, Option.some.injEq] at h; subst h
    exact ⟨rfl, nofun, List.nodup_nil⟩
  | (x, near) :: rest, used, ls, h => by
    simp only [allocLocs, bind, Option.bind] at h
    cases hl : allocLoc pl jpMap used x near [] with
    | none => simp [hl] at h
    | some l =>
      simp only [hl] at h
      cases hr : allocLocs pl jpMap rest (l :: used) with
      | none => simp [hr] at h
      | some rs =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := allocLoc_spec hl
        obtain ⟨h3, h4, h5⟩ := allocLocs_spec hr
        refine ⟨by simp [h3], fun y hy => ?_, List.nodup_cons.mpr
          ⟨fun hm => (h4 l hm).2 (List.mem_cons_self ..), h5⟩⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨h1, h2⟩
        · exact ⟨(h4 y hy).1, fun hm => (h4 y hy).2 (List.mem_cons_of_mem _ hm)⟩

/-! ### 11. Parallel moves -/

/-- The effect of one move on every location and on the temporary `r8`. -/
private theorem exec_moveInsns {prog : VerifiedProgram} {k : Nat} {st : VmState} {d s : Nat}
    (hr : Ready k st) (hd : locOk k d = true ∨ d = 8) (hs : locOk k s = true ∨ s = 8)
    (hcode : CodeAt prog st.pc (moveInsns (.mov d s))) :
    ExecSteps prog (moveInsns (.mov d s)).length st (fun st' =>
      st'.pc = st.pc + slotsLen (moveInsns (.mov d s)) ∧ Kept k [d] st st' ∧
      ∀ l, (locOk k l = true ∨ l = 8) → locVal st' l = execMove (locVal st) (.mov d s) l) := by
  have hs' : locOk k s = true ∨ s < 10 := hs.imp id fun h => by omega
  have hmain : ExecSteps prog (moveInsns (.mov d s)).length st (fun st' =>
      st'.pc = st.pc + slotsLen (moveInsns (.mov d s)) ∧ Kept k [d] st st' ∧
      locVal st' d = locVal st s ∧ (d ≠ 8 → st'.getReg 8 = st.getReg 8)) := by
    unfold moveInsns at hcode ⊢
    dsimp only at hcode ⊢
    by_cases hd10 : d < 10
    · simp only [hd10, ↓reduceIte] at hcode ⊢
      refine ExecSteps.weaken (exec_loadLoc hr hs' (by rw [locReg_toNat hd10]; exact hd10) hcode)
        fun st' hP => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hP
      refine ⟨h1, ?_, by rw [locVal_reg hd10]; exact h3,
        fun h8 => h4 8 (locReg_ne hd10 (by simp; omega)).symm⟩
      rcases hd with hd | rfl
      · exact Kept.of_dst hd h2 fun r _ _ hne => h4 r (by simpa [dstReg, hd10] using hne)
      · exact (Kept.of_scratch h2 fun r h8 _ => h4 r h8).mono nofun
    · have hdk : locOk k d = true := hd.resolve_right (by omega)
      simp only [hd10, ↓reduceIte] at hcode ⊢
      by_cases hs10 : s < 10
      · simp only [hs10, ↓reduceIte] at hcode ⊢
        refine ExecSteps.weaken (exec_wordStore (src := .reg (locReg s)) hr hdk hd10 hcode)
          fun st' hP => ⟨hP.1, hP.2.1, ?_, fun _ => hP.2.2.2 8⟩
        rw [locVal_reg hs10]; exact hP.2.2.1
      · simp only [hs10, ↓reduceIte] at hcode ⊢
        obtain ⟨hc1, hc2⟩ := CodeAt.split_append (a := [frameLoad 9 s]) (b := [frameStore d 9]) hcode
        refine ExecSteps.trans (k1 := 1) (k2 := 1)
          (exec_frameLoad hr (hs'.resolve_right hs10) hs10 (by decide) hc1) fun st1 hP1 hsz1 _ => ?_
        obtain ⟨hpc1, hm1, h91, ho1⟩ := hP1
        have hk1 : Kept k [] st st1 := Kept.of_scratch hm1 fun r _ h9 => ho1 r h9
        refine ExecSteps.weaken (exec_wordStore (src := .reg 9) (hk1.ready hsz1 hr) hdk hd10
          (by rw [hpc1]; exact hc2)) fun st2 hP2 => ?_
        exact ⟨by rw [hP2.1, hpc1]; rfl, (hk1.mono nofun).trans hP2.2.1 fun _ h => h,
          hP2.2.2.1.trans h91, fun _ => (hP2.2.2.2 8).trans (ho1 8 (by decide))⟩
  refine ExecSteps.weaken hmain fun st' hP => ⟨hP.1, hP.2.1, fun l hl => ?_⟩
  obtain ⟨_, hk, hv, h8⟩ := hP
  unfold execMove
  by_cases he : l = d
  · rw [he]; simpa using hv
  · simp only [he, ↓reduceIte]
    rcases hl with hl | rfl
    · exact hk.locs l hl (by simpa using he)
    · rw [locVal_reg (by omega), locVal_reg (by omega)]
      exact h8 (fun h => he h.symm)

private theorem exec_moves {prog : VerifiedProgram} {k : Nat} {D : List Nat} :
    ∀ (ops : List MoveOp) (st : VmState), Ready k st →
      (∀ d s, MoveOp.mov d s ∈ ops →
        ((locOk k d = true ∧ d ∈ D) ∨ d = 8) ∧ (locOk k s = true ∨ s = 8)) →
      CodeAt prog st.pc (ops.flatMap moveInsns) →
      ExecSteps prog (ops.flatMap moveInsns).length st (fun st' =>
        st'.pc = st.pc + slotsLen (ops.flatMap moveInsns) ∧ Kept k (8 :: D) st st' ∧
        ∀ l, (locOk k l = true ∨ l = 8) → locVal st' l = execMoves ops (locVal st) l)
  | [], st, _, _, _ => ExecSteps.refl prog st ⟨rfl, ⟨rfl, id, rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  | .mov d s :: ops, st, hr, hops, hcode => by
    simp only [List.flatMap_cons] at hcode ⊢
    obtain ⟨hc1, hc2⟩ := CodeAt.split_append hcode
    obtain ⟨hd, hs⟩ := hops d s (List.mem_cons_self ..)
    rw [List.length_append]
    refine ExecSteps.trans (exec_moveInsns hr (hd.imp And.left id) hs hc1) fun st1 hP1 hsz1 _ => ?_
    obtain ⟨hpc1, hk1, hv1⟩ := hP1
    refine ExecSteps.weaken (exec_moves ops st1 (hk1.ready hsz1 hr)
      (fun d s hm => hops d s (List.mem_cons_of_mem _ hm)) (by rw [hpc1]; exact hc2)) fun st2 hP2 => ?_
    obtain ⟨hpc2, hk2, hv2⟩ := hP2
    refine ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc], (hk1.mono fun l hl => ?_).trans hk2
      fun _ h => h, fun l hl => ?_⟩
    · simp only [List.mem_singleton] at hl; subst hl
      rcases hd with h | rfl
      · exact List.mem_cons_of_mem _ h.2
      · exact List.mem_cons_self ..
    · rw [hv2 l hl]
      -- the remaining moves read only valid locations, where the two environments agree
      have key : ∀ (ops : List MoveOp) (σ τ : Nat → UInt64),
          (∀ d s, MoveOp.mov d s ∈ ops → (locOk k s = true ∨ s = 8)) →
          (∀ l, (locOk k l = true ∨ l = 8) → σ l = τ l) →
          ∀ l, (locOk k l = true ∨ l = 8) → execMoves ops σ l = execMoves ops τ l := by
        intro ops
        induction ops with
        | nil => intro σ τ _ h l hl; exact h l hl
        | cons op ops ih =>
          intro σ τ hsrc h l hl
          obtain ⟨d, s⟩ := op
          refine ih _ _ (fun d s hm => hsrc d s (List.mem_cons_of_mem _ hm)) (fun x hx => ?_) l hl
          unfold execMove
          dsimp only
          split
          · exact h s (hsrc d s (List.mem_cons_self ..))
          · exact h x hx
      exact key ops _ _ (fun d s hm => (hops d s (List.mem_cons_of_mem _ hm)).2) hv1 l hl

private theorem exec_consts {prog : VerifiedProgram} {k : Nat} {D : List Nat} :
    ∀ (cs : List (Nat × UInt64)) (st : VmState), Ready k st →
      (∀ c ∈ cs, locOk k c.1 = true ∧ c.1 ∈ D) → (cs.map Prod.fst).Nodup →
      CodeAt prog st.pc (cs.flatMap fun c => emitConst c.1 c.2) →
      ExecSteps prog (cs.flatMap fun c => emitConst c.1 c.2).length st (fun st' =>
        st'.pc = st.pc + slotsLen (cs.flatMap fun c => emitConst c.1 c.2) ∧ Kept k D st st' ∧
        (∀ l, locOk k l = true → l ∉ cs.map Prod.fst → locVal st' l = locVal st l) ∧
        ∀ c ∈ cs, locVal st' c.1 = c.2)
  | [], st, _, _, _, _ =>
    ExecSteps.refl prog st ⟨rfl, ⟨rfl, id, rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, nofun⟩
  | (d, v) :: cs, st, hr, hcs, hnd, hcode => by
    simp only [List.flatMap_cons] at hcode ⊢
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hc1, hc2⟩ := CodeAt.split_append hcode
    obtain ⟨hd, hdD⟩ := hcs (d, v) (List.mem_cons_self ..)
    rw [List.length_append]
    refine ExecSteps.trans (exec_emitConst hr hd hc1) fun st1 hP1 hsz1 _ => ?_
    obtain ⟨hpc1, hk1, hv1⟩ := hP1
    refine ExecSteps.weaken (exec_consts cs st1 (hk1.ready hsz1 hr)
      (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) hnd.2 (by rw [hpc1]; exact hc2)) fun st2 hP2 => ?_
    obtain ⟨hpc2, hk2, ho2, hv2⟩ := hP2
    refine ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc],
      (hk1.mono fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact hdD).trans hk2
        fun _ h => h, fun l hl hn => ?_, fun c hc => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hn
      exact (ho2 l hl hn.2).trans (hk1.locs l hl (by simpa using hn.1))
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact (ho2 _ hd hnd.1).trans hv1
      · exact hv2 c hc

/-- What `splitArgs` returns: every pair is a move from the location of its variable or a
    constant, and the destinations of moves and constants are those of the pairs, each once. -/
private theorem splitArgs_spec {k : Nat} {regMap : RegMap} (hwf : RegMapWf k regMap) :
    ∀ {xs : List (Nat × LcnfArg)} {ps : List (Nat × Nat)} {cs : List (Nat × UInt64)},
      splitArgs regMap xs = .ok (ps, cs) → (xs.map Prod.fst).Nodup →
      (∀ p ∈ ps, p.1 ∈ xs.map Prod.fst ∧ locOk k p.2 = true) ∧
      (∀ c ∈ cs, c.1 ∈ xs.map Prod.fst) ∧
      (ps.map Prod.fst).Nodup ∧ (cs.map Prod.fst).Nodup ∧
      (∀ p ∈ ps, p.1 ∉ cs.map Prod.fst) ∧
      ∀ d a, (d, a) ∈ xs →
        (∃ id s, a = .var id ∧ regMapLookup regMap id = some s ∧ (d, s) ∈ ps) ∨
        (∃ v, a = .litU64 v ∧ (d, v) ∈ cs)
  | [], ps, cs, h, _ => by
    simp only [splitArgs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | (d, a) :: rest, ps, cs, h, hnd => by
    simp only [splitArgs, bind, Except.bind] at h
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hr : splitArgs regMap rest with
    | error _ => simp [hr] at h
    | ok q =>
      obtain ⟨ps', cs'⟩ := q
      simp only [hr] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := splitArgs_spec hwf hr hnd.2
      have hdp : d ∉ ps'.map Prod.fst := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hnd.1 (h1 p hp).1
      have hdc : d ∉ cs'.map Prod.fst := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hnd.1 (h2 p hp)
      cases a with
      | erased => simp [throw, throwThe, MonadExceptOf.throw] at h
      | var id =>
        simp only at h
        cases hlu : regMapLookup regMap id with
        | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
        | some s =>
          simp only [hlu, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun p hp => ?_, fun c hc => List.mem_cons_of_mem _ (h2 c hc),
            List.nodup_cons.mpr ⟨hdp, h3⟩, h4, fun p hp => ?_, fun d' a' hm => ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨List.mem_cons_self .., regMapLookup_ok hwf hlu⟩
            · exact ⟨List.mem_cons_of_mem _ (h1 p hp).1, (h1 p hp).2⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact hdc
            · exact h5 p hp
          · rcases List.mem_cons.mp hm with he | hm
            · cases he; exact .inl ⟨id, s, rfl, hlu, List.mem_cons_self ..⟩
            · rcases h6 d' a' hm with ⟨i, s', e, hl, hp⟩ | hc
              · exact .inl ⟨i, s', e, hl, List.mem_cons_of_mem _ hp⟩
              · exact .inr hc
      | litU64 v =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun p hp => ⟨List.mem_cons_of_mem _ (h1 p hp).1, (h1 p hp).2⟩, fun c hc => ?_, h3,
          List.nodup_cons.mpr ⟨hdc, h4⟩, fun p hp hm => ?_, fun d' a' hm => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (h2 c hc)
        · rcases List.mem_cons.mp hm with he | hm
          · exact hdp (List.mem_map.mpr ⟨p, hp, he⟩)
          · exact h5 p hp hm
        · rcases List.mem_cons.mp hm with he | hm
          · cases he; exact .inr ⟨v, rfl, List.mem_cons_self ..⟩
          · rcases h6 d' a' hm with hp | ⟨w, e, hc⟩
            · exact .inl hp
            · exact .inr ⟨w, e, List.mem_cons_of_mem _ hc⟩

/-- **The simultaneous assignment of arguments to locations.** For distinct valid destinations and
    any arguments (cycles, one source for several destinations, constants), every destination ends with
    the value of its argument and no other location changes. -/
theorem exec_emitArgMoves {prog : VerifiedProgram} {k : Nat}
    {impEnv : ImpEnv} {regMap : RegMap} {dsts : List Nat} {args : List LcnfArg}
    {insns : List Insn} (hwf : RegMapWf k regMap) (hnd : dsts.Nodup)
    (hok : ∀ l ∈ dsts, locOk k l = true)
    (hemit : emitArgMoves regMap dsts args = .ok insns) (st : VmState) (hr : Ready k st)
    (hagree : RegsAgree impEnv regMap st) (hcode : CodeAt prog st.pc insns) :
    ExecSteps prog insns.length st (fun st' =>
      st'.pc = st.pc + slotsLen insns ∧ Kept k dsts st st' ∧
      ∀ d a, (d, a) ∈ dsts.zip args → ∀ v, evalImpArg impEnv a = some v → locVal st' d = v) := by
  simp only [emitArgMoves, bind, Except.bind] at hemit
  cases hlen : (dsts.length != args.length) with
  | true => simp [hlen, throw, throwThe, MonadExceptOf.throw] at hemit
  | false =>
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hemit
    cases hsp : splitArgs regMap (dsts.zip args) with
    | error _ => simp [hsp] at hemit
    | ok q =>
      obtain ⟨ps, cs⟩ := q
      simp only [hsp] at hemit
      have hfst : (dsts.zip args).map Prod.fst = dsts :=
        List.map_fst_zip (by simp only [bne_eq_false_iff_eq] at hlen; omega)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := splitArgs_spec hwf hsp (by rw [hfst]; exact hnd)
      rw [hfst] at h1 h2
      have h8 : (8 : Nat) ∉ ps.map Prod.fst := fun hm => by
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        have := locOk_iff.mp (hok _ (h1 p hp).1)
        omega
      cases hsch : schedule 8 ps with
      | none => simp [hsch, throw, throwThe, MonadExceptOf.throw] at hemit
      | some ops =>
        simp only [hsch, pure, Except.pure, Except.ok.injEq] at hemit
        subst hemit
        obtain ⟨hc1, hc2⟩ := CodeAt.split_append hcode
        rw [List.length_append]
        refine ExecSteps.trans (exec_moves (D := dsts) ops st hr (fun d s hm => ?_) hc1)
          fun st1 hP1 hsz1 _ => ?_
        · exact schedule_mem (fun d => (locOk k d = true ∧ d ∈ dsts) ∨ d = 8)
            (fun s => locOk k s = true ∨ s = 8) (fun _ h => h.imp And.left id) (.inr rfl)
            (fun p hp => ⟨.inl ⟨hok _ (h1 p hp).1, (h1 p hp).1⟩, .inl (h1 p hp).2⟩) hsch hm
        obtain ⟨hpc1, hk1, hv1⟩ := hP1
        have hk1' : Kept k dsts st st1 := ⟨hk1.mask, hk1.mem, hk1.fp, fun l hl hn =>
          hk1.locs l hl fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm
            · have := locOk_iff.mp hl; omega
            · exact hn hm⟩
        obtain ⟨hsd, hso⟩ := schedule_spec h3 h8 hsch (locVal st)
        refine ExecSteps.weaken (exec_consts (D := dsts) cs st1 (hk1.ready hsz1 hr)
          (fun c hc => ⟨hok _ (h2 c hc), h2 c hc⟩) h4 (by rw [hpc1]; exact hc2)) fun st2 hP2 => ?_
        obtain ⟨hpc2, hk2, ho2, hv2⟩ := hP2
        refine ⟨by rw [hpc2, hpc1, slotsLen_append, Nat.add_assoc], hk1'.trans hk2 fun _ h => h,
          fun d a hm v hv => ?_⟩
        have hd : locOk k d = true := hok d (List.of_mem_zip hm).1
        rcases h6 d a hm with ⟨id, s, rfl, hlu, hp⟩ | ⟨w, rfl, hc⟩
        · rw [ho2 d hd (h5 _ hp), hv1 d (.inl hd), hsd _ hp]
          exact hagree.var hlu hv
        · simp only [evalImpArg, Option.some.injEq] at hv
          exact (hv2 _ hc).trans hv

end Trjitt.Lcnf
