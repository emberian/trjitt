import Trjitt.Analysis.Soundness

/-!
# Unread input bytes do not influence a certified run

`Trace.ni`: take a certified trace of `s` and replace the input bytes of `s` by any `d` of the
same length that agrees with them on every byte the summary marks as read. The modified state
runs in lockstep: same instructions, same registers, same compute units, same exit, and the two
input regions keep agreeing on the read bytes.

The proof is about `Sbpf.stepInsn` only. Instructions that touch no memory commute with
replacing the input bytes (`stepInsn_withInput_memFree`); a load reads the same value because
the bytes it reads agree; a store writes the same value at the same place in both runs; a
logging call, `abort` or `sol_panic_` behaves the same by the `oblivious` clause of
`SysContract`, because the input bytes it reads are in the read footprint; a memory call is the
reference handler's (`memOps`), which copies, fills or compares the same bytes in both runs
(`memCall_withInput`) because the input ranges it reads are in the read footprint.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

/-- Instructions that neither access guest memory nor call the host. -/
def memFree : Insn → Bool
  | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ | .callSyscall _ => false
  | _ => true

set_option maxHeartbeats 1600000 in
theorem stepInsn_withInput_memFree (prog : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (d : ByteArray) (insn : Insn) (hcu : ¬ s.cu ≤ 0) (hpc : ¬ s.pc ≥ prog.numSlots)
    (hi : prog.insns[s.pc]! = some insn) (hmf : memFree insn = true) :
    stepInsn prog sys (withInput s d) = mapVm (fun x => withInput x d) (stepInsn prog sys s) := by
  have hcu' : ¬ (withInput s d).cu ≤ 0 := hcu
  have hpc' : ¬ (withInput s d).pc ≥ prog.numSlots := hpc
  have hi' : prog.insns[(withInput s d).pc]! = some insn := hi
  cases insn <;> first | (cases hmf; done) | skip
  case callReg r =>
    simp only [stepInsn, hcu, hpc, hi, hcu', hpc', hi', ↓reduceIte, Insn.slots]
    simp only [withInput, VmState.getReg, VmState.setReg]
    by_cases h1 : s.frames.size + 1 ≥ prog.cfg.maxCallDepth
    · simp only [h1, ↓reduceIte, mapVm]
    · by_cases h2 : s.regs[r.toNat]! < prog.cfg.textVaddr
      · simp only [h1, h2, ↓reduceIte, mapVm]
      · by_cases h3 : (s.regs[r.toNat]! - prog.cfg.textVaddr).toNat / 8 ≥ prog.numSlots
        · simp only [h1, h2, h3, ↓reduceIte, mapVm]
        · simp only [h1, h2, h3, ↓reduceIte, mapVm]
  all_goals
    simp only [stepInsn, hcu, hpc, hi, hcu', hpc', hi', ↓reduceIte, Insn.slots]
    simp only [withInput, VmState.getReg, VmState.setReg]
    repeat' split
    all_goals first | rfl | simp_all [mapVm]

/-! ## Loads and stores under replaced input bytes -/

/-- `d` and `d'` agree on every byte `marks` flags. -/
def AgreeOn (marks d d' : ByteArray) : Prop := ∀ i, marks.get! i ≠ 0 → d.get! i = d'.get! i

/-- Byte by byte, the two current input images agree, or both still hold their initial byte. -/
def Kept (d0 in0 d inp : ByteArray) : Prop :=
  ∀ i, d.get! i = inp.get! i ∨ (d.get! i = d0.get! i ∧ inp.get! i = in0.get! i)

theorem locate_withInput (cfg : AgaveConfig) (m : GuestMem) (d : ByteArray)
    (hsz : d.size = m.input.data.size) (len addr : UInt64) :
    locate cfg { m with input := { m.input with data := d } } len addr = locate cfg m len addr :=
  locate_congr cfg _ m len addr ⟨rfl, rfl⟩ ⟨rfl, hsz⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

theorem load_withInput (cfg : AgaveConfig) (m : GuestMem) (d : ByteArray) (w : MemWidth)
    (addr : UInt64) (hext : m.extRegions = #[]) (hsz : d.size = m.input.data.size)
    (hag : ∀ o, locate cfg m w.bytes addr = some (.input, o) →
      ∀ k, k < w.bytes.toNat → d.get! (o + k) = m.input.data.get! (o + k)) :
    GuestMem.loadWithCfg cfg { m with input := { m.input with data := d } } w addr =
      m.loadWithCfg cfg w addr := by
  have h1 := loadWithCfg_eq_locate cfg { m with input := { m.input with data := d } } w addr hext
  have h2 := loadWithCfg_eq_locate cfg m w addr hext
  rw [h1, h2, locate_withInput cfg m d hsz]
  cases hl : locate cfg m w.bytes addr with
  | none => rfl
  | some p =>
    obtain ⟨rid, o⟩ := p
    cases rid with
    | input =>
      show some (readRegionBytes { m.input with data := d } w o) = some (readRegionBytes m.input w o)
      rw [readRegionBytes_congr { m.input with data := d } m.input w o (hag o hl)]
    | stack => rfl
    | heap => rfl
    | rodata => rfl

/-- The input image after a store located at `(rid, o)`. -/
def storedInput (d : ByteArray) (rid : MemRegionId) (o : Nat) (w : MemWidth) (v : UInt64) :
    ByteArray :=
  match rid with
  | .input => writeBytesLE d o w v
  | _ => d

theorem storeAt_withInput (m : GuestMem) (d : ByteArray) (rid : MemRegionId) (o : Nat)
    (w : MemWidth) (v : UInt64) :
    storeAt { m with input := { m.input with data := d } } rid o w v =
      (storeAt m rid o w v).map fun m' =>
        { m' with input := { m'.input with data := storedInput d rid o w v } } := by
  cases rid <;> simp only [storeAt, storedInput] <;> first | rfl | (split <;> rfl)

/-- The input image after a store whose address resolves to `loc`. -/
def storedInputAt (d : ByteArray) (loc : Option (MemRegionId × Nat)) (w : MemWidth)
    (v : UInt64) : ByteArray :=
  match loc with
  | some (rid, o) => storedInput d rid o w v
  | none => d

theorem stepInsn_ldx (prog : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (w : MemWidth) (dst src : Reg) (off : Int16) (hcu : ¬ s.cu ≤ 0)
    (hpc : ¬ s.pc ≥ prog.numSlots) (hi : prog.insns[s.pc]! = some (.ldx w dst src off)) :
    stepInsn prog sys s =
      match s.mem.loadWithCfg prog.cfg w (s.getReg src + sextOff off) with
      | none =>
        .halt .accessViolation
          { ({ s with cu := s.cu - 1 } : VmState) with
              faultVaddr := s.getReg src + sextOff off, faultLen := w.bytes.toUInt32,
              faultKind := if s.mem.stack.isStackGapFault prog.cfg (s.getReg src + sextOff off)
                w.bytes then FAULT_STACK_GAP_AV else FAULT_LOAD_AV }
      | some v => .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst v with pc := s.pc + 1 } := by
  simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl

/-- Common shape of `stx` and `stImm` once the stored value `v` is fixed. -/
def storeOutcome (prog : VerifiedProgram) (s : VmState) (w : MemWidth) (addr v : UInt64) :
    StepOutcome :=
  match s.mem.storeWithCfg prog.cfg w addr v with
  | none =>
    .halt .accessViolation
      { ({ s with cu := s.cu - 1 } : VmState) with
          faultVaddr := addr, faultLen := w.bytes.toUInt32,
          faultKind := if s.mem.stack.isStackGapFault prog.cfg addr w.bytes
            then FAULT_STACK_GAP_AV else FAULT_STORE_AV }
  | some mem' => .cont { ({ s with cu := s.cu - 1 } : VmState) with mem := mem', pc := s.pc + 1 }

theorem stepInsn_stx (prog : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (w : MemWidth) (dst src : Reg) (off : Int16) (hcu : ¬ s.cu ≤ 0)
    (hpc : ¬ s.pc ≥ prog.numSlots) (hi : prog.insns[s.pc]! = some (.stx w dst src off)) :
    stepInsn prog sys s = storeOutcome prog s w (s.getReg dst + sextOff off) (s.getReg src) := by
  simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots, storeOutcome] <;> rfl

theorem stepInsn_stImm (prog : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32) (hcu : ¬ s.cu ≤ 0)
    (hpc : ¬ s.pc ≥ prog.numSlots) (hi : prog.insns[s.pc]! = some (.stImm w dst off imm)) :
    stepInsn prog sys s = storeOutcome prog s w (s.getReg dst + sextOff off) (sext32To64 imm) := by
  simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots, storeOutcome] <;> rfl

/-! ## One lockstep step -/

/-- The state with replaced input bytes `d` does what `s` does, ending with input bytes `d'`. -/
structure LockStep (prog : VerifiedProgram) (sys : SyscallHandler) (marks : ByteArray)
    (s : VmState) (d d' : ByteArray) : Prop where
  step : stepInsn prog sys (withInput s d) =
    mapVm (fun x => withInput x d') (stepInsn prog sys s)
  halt : ∀ c s', stepInsn prog sys s = .halt c s' → d' = d
  cont : ∀ s', stepInsn prog sys s = .cont s' →
    d'.size = s'.mem.input.data.size ∧ AgreeOn marks d' s'.mem.input.data ∧
    ∀ d0 in0, Kept d0 in0 d s.mem.input.data → Kept d0 in0 d' s'.mem.input.data

theorem inputFrame_all {wr : Option (Nat × Nat)} {m m' : GuestMem} (h : InputFrame wr m m')
    (hns : wr = none) :
    m'.input.data.size = m.input.data.size ∧ ∀ i, m'.input.data.get! i = m.input.data.get! i :=
  ⟨h.size, fun i => h.bytes i (fun o n hw => by rw [hns] at hw; cases hw)⟩

/-- An instruction that is neither a store into the input region nor a memory call writes no
    input byte. -/
theorem writeOf_none (prog : VerifiedProgram) (s : VmState) (insn : Insn)
    (hpc : ¬ s.pc ≥ prog.numSlots) (hi : prog.insns[s.pc]! = some insn)
    (hacc : ∀ o w, accessOf prog s ≠ some ⟨true, .input, o, w⟩)
    (hsys : ∀ h k, insn = .callSyscall h → sysKind h = some k → k.isMem = false) :
    writeOf prog s = none := by
  unfold writeOf
  split
  · rename_i o w he; exact absurd he (hacc o w)
  · unfold sysWriteOf
    simp only [hpc, ↓reduceIte, hi]
    cases insn with
    | callSyscall h =>
      dsimp only
      cases hk : sysKind h with
      | none => rfl
      | some k => simp only [hsys h k rfl hk, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl

/-- Lockstep when the input bytes are untouched by the step and `d` is kept. -/
theorem LockStep.of_same {prog : VerifiedProgram} {sys : SyscallHandler} {marks : ByteArray}
    {s : VmState} {d : ByteArray}
    (hstep : stepInsn prog sys (withInput s d) =
      mapVm (fun x => withInput x d) (stepInsn prog sys s))
    (hsz : d.size = s.mem.input.data.size) (hag : AgreeOn marks d s.mem.input.data)
    (hsame : ∀ s', stepInsn prog sys s = .cont s' →
      s'.mem.input.data.size = s.mem.input.data.size ∧
      ∀ i, s'.mem.input.data.get! i = s.mem.input.data.get! i) :
    LockStep prog sys marks s d d where
  step := hstep
  halt := fun _ _ _ => rfl
  cont := by
    intro s' hs'
    obtain ⟨hs1, hs2⟩ := hsame s' hs'
    refine ⟨by rw [hs1]; exact hsz, fun i hi => by rw [hs2 i]; exact hag i hi, ?_⟩
    intro d0 in0 hk i
    rw [hs2 i]; exact hk i

theorem accessOf_memFree (prog : VerifiedProgram) (s : VmState) (insn : Insn)
    (hpc : ¬ s.pc ≥ prog.numSlots) (hi : prog.insns[s.pc]! = some insn)
    (hmf : memFree insn = true) : accessOf prog s = none := by
  simp only [accessOf, hpc, hi, ↓reduceIte]
  cases insn <;> first | rfl | cases hmf

/-- Lockstep for a store of `v` at `addr`: both runs write the same bytes at the same place. -/
theorem lockStep_store (prog : VerifiedProgram) (sys : SyscallHandler) (marks : ByteArray)
    (s : VmState) (d : ByteArray) (w : MemWidth) (addr v : UInt64)
    (hext : s.mem.extRegions = #[]) (hsz : d.size = s.mem.input.data.size)
    (hag : AgreeOn marks d s.mem.input.data)
    (e1 : stepInsn prog sys s = storeOutcome prog s w addr v)
    (e2 : stepInsn prog sys (withInput s d) = storeOutcome prog (withInput s d) w addr v) :
    ∃ d', LockStep prog sys marks s d d' := by
  have hst2 : GuestMem.storeWithCfg prog.cfg (withInput s d).mem w addr v =
      (s.mem.storeWithCfg prog.cfg w addr v).map fun m' =>
        { m' with input :=
            { m'.input with
                data := (storedInputAt d (locate prog.cfg s.mem w.bytes addr) w v) } } := by
    show GuestMem.storeWithCfg prog.cfg { s.mem with input := { s.mem.input with data := d } }
      w addr v = _
    have h1 := storeWithCfg_eq_locate prog.cfg
      { s.mem with input := { s.mem.input with data := d } } w addr v hext
    have h2 := storeWithCfg_eq_locate prog.cfg s.mem w addr v hext
    rw [h1, h2, locate_withInput prog.cfg s.mem d hsz]
    cases hl : locate prog.cfg s.mem w.bytes addr with
    | none => rfl
    | some p =>
      obtain ⟨rid, o⟩ := p
      show storeAt { s.mem with input := { s.mem.input with data := d } } rid o w v = _
      rw [storeAt_withInput]; rfl
  cases hst : s.mem.storeWithCfg prog.cfg w addr v with
  | none =>
    have e1' : stepInsn prog sys s = .halt .accessViolation
        { ({ s with cu := s.cu - 1 } : VmState) with
            faultVaddr := addr, faultLen := w.bytes.toUInt32,
            faultKind := if s.mem.stack.isStackGapFault prog.cfg addr w.bytes
              then FAULT_STACK_GAP_AV else FAULT_STORE_AV } := by
      rw [e1]; simp only [storeOutcome, hst]
    refine ⟨d, LockStep.of_same ?_ hsz hag ?_⟩
    · rw [e2, e1']
      rw [hst] at hst2
      simp only [storeOutcome, hst2, Option.map]
      rfl
    · intro s' hs'; rw [e1'] at hs'; cases hs'
  | some m' =>
    have e1' : stepInsn prog sys s =
        .cont { ({ s with cu := s.cu - 1 } : VmState) with mem := m', pc := s.pc + 1 } := by
      rw [e1]; simp only [storeOutcome, hst]
    rw [hst] at hst2
    have hloc : ∃ rid o, locate prog.cfg s.mem w.bytes addr = some (rid, o) ∧
        storeAt s.mem rid o w v = some m' := by
      have h := hst
      rw [storeWithCfg_eq_locate prog.cfg s.mem w addr v hext] at h
      cases hl : locate prog.cfg s.mem w.bytes addr with
      | none => rw [hl] at h; cases h
      | some p => obtain ⟨rid, o⟩ := p; rw [hl] at h; exact ⟨rid, o, rfl, h⟩
    obtain ⟨rid, o, hl, hsa⟩ := hloc
    rw [hl] at hst2
    simp only [storedInputAt] at hst2
    refine ⟨storedInput d rid o w v, ?_, ?_, ?_⟩
    · rw [e2, e1']
      simp only [storeOutcome, hst2, Option.map]
      rfl
    · intro c s' hs'; rw [e1'] at hs'; cases hs'
    · intro s' hs'
      rw [e1'] at hs'
      injection hs' with hs'
      subst hs'
      show (storedInput d rid o w v).size = m'.input.data.size ∧
        AgreeOn marks (storedInput d rid o w v) m'.input.data ∧
        ∀ d0 in0, Kept d0 in0 d s.mem.input.data → Kept d0 in0 (storedInput d rid o w v) m'.input.data
      cases rid with
      | input =>
        simp only [storeAt] at hsa
        split at hsa
        · injection hsa with hsa; subst hsa
          refine ⟨by simp only [storedInput, writeBytesLE_size]; exact hsz, ?_, ?_⟩
          · intro i hi
            exact writeBytesLE_get!_same d s.mem.input.data hsz o w v i (Or.inl (hag i hi))
          · intro d0 in0 hk i
            by_cases hin : o ≤ i ∧ i < o + w.bytes.toNat
            · left
              exact writeBytesLE_get!_same d s.mem.input.data hsz o w v i (Or.inr hin)
            · show (writeBytesLE d o w v).get! i = (writeBytesLE s.mem.input.data o w v).get! i ∨
                ((writeBytesLE d o w v).get! i = d0.get! i ∧
                 (writeBytesLE s.mem.input.data o w v).get! i = in0.get! i)
              rw [writeBytesLE_get!_out d o w v i (by omega),
                writeBytesLE_get!_out s.mem.input.data o w v i (by omega)]
              exact hk i
        · cases hsa
      | stack =>
        simp only [storeAt] at hsa
        split at hsa
        · injection hsa with hsa; subst hsa
          exact ⟨hsz, hag, fun _ _ hk => hk⟩
        · cases hsa
      | heap =>
        simp only [storeAt] at hsa
        split at hsa
        · injection hsa with hsa; subst hsa
          exact ⟨hsz, hag, fun _ _ hk => hk⟩
        · cases hsa
      | rodata => simp only [storeAt] at hsa; cases hsa

set_option maxHeartbeats 800000 in
/-- **One step of non-interference.** -/
theorem lockStep (prog : VerifiedProgram) (sys : SyscallHandler) (marks : ByteArray)
    (s : VmState) (d : ByteArray) (hcu : ¬ s.cu ≤ 0) (hext : s.mem.extRegions = #[])
    (hsz : d.size = s.mem.input.data.size) (hag : AgreeOn marks d s.mem.input.data)
    (hsys : SysContract prog sys) (hmod : SysModeled prog s.pc)
    (hsc : ∀ o n, (o, n) ∈ sysReadOf prog s → ∀ j, j < n → marks.get! (o + j) ≠ 0)
    (hcov : ∀ o w, accessOf prog s = some ⟨false, .input, o, w⟩ →
      ∀ k, k < w.bytes.toNat → marks.get! (o + k) ≠ 0)
    (hframe : ∀ s', stepInsn prog sys s = .cont s' → InputFrame (writeOf prog s) s.mem s'.mem) :
    ∃ d', LockStep prog sys marks s d d' := by
  have hcu' : ¬ (withInput s d).cu ≤ 0 := hcu
  by_cases hpc : s.pc ≥ prog.numSlots
  · have hpc' : (withInput s d).pc ≥ prog.numSlots := hpc
    have e1 : stepInsn prog sys s = .halt .executionOverrun { s with cu := s.cu - 1 } := by
      simp only [stepInsn, hcu, hpc, ↓reduceIte]
    have e2 : stepInsn prog sys (withInput s d) =
        .halt .executionOverrun { withInput s d with cu := (withInput s d).cu - 1 } := by
      simp only [stepInsn, hcu', hpc', ↓reduceIte]
    refine ⟨d, LockStep.of_same ?_ hsz hag ?_⟩
    · rw [e1, e2]; rfl
    · intro s' hs'; rw [e1] at hs'; cases hs'
  · have hpc' : ¬ (withInput s d).pc ≥ prog.numSlots := hpc
    cases hi : prog.insns[s.pc]! with
    | none =>
      have hi' : prog.insns[(withInput s d).pc]! = none := hi
      have e1 : stepInsn prog sys s = .halt .invalidCallTarget
          { s with cu := s.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } := by
        simp only [stepInsn, hcu, hpc, hi, ↓reduceIte]
      have e2 : stepInsn prog sys (withInput s d) = .halt .invalidCallTarget
          { withInput s d with cu := (withInput s d).cu - 1,
                               faultKind := FAULT_UNSUPPORTED_INSN } := by
        simp only [stepInsn, hcu', hpc', hi', ↓reduceIte]
      refine ⟨d, LockStep.of_same ?_ hsz hag ?_⟩
      · rw [e1, e2]; rfl
      · intro s' hs'; rw [e1] at hs'; cases hs'
    | some insn =>
      have hi' : prog.insns[(withInput s d).pc]! = some insn := hi
      cases hmf : memFree insn with
      | true =>
        have hacc := accessOf_memFree prog s insn hpc hi hmf
        refine ⟨d, LockStep.of_same
          (stepInsn_withInput_memFree prog sys s d insn hcu hpc hi hmf) hsz hag ?_⟩
        intro s' hs'
        refine inputFrame_all (hframe s' hs') (writeOf_none prog s insn hpc hi
          (fun o w h => by rw [hacc] at h; cases h) (fun h' k he => ?_))
        subst he; cases hmf
      | false =>
        cases insn with
        | ldx w dst src off =>
          have hacc : accessOf prog s =
              (locate prog.cfg s.mem w.bytes (s.getReg src + sextOff off)).map
                fun p => ⟨false, p.1, p.2, w⟩ := by
            simp only [accessOf, hpc, hi, ↓reduceIte, accessInsn]
          have hload : GuestMem.loadWithCfg prog.cfg (withInput s d).mem w
              ((withInput s d).getReg src + sextOff off) =
              s.mem.loadWithCfg prog.cfg w (s.getReg src + sextOff off) := by
            show GuestMem.loadWithCfg prog.cfg
              { s.mem with input := { s.mem.input with data := d } } w
              (s.getReg src + sextOff off) = _
            refine load_withInput prog.cfg s.mem d w (s.getReg src + sextOff off) hext hsz ?_
            intro o hl k hk
            exact hag _ (hcov o w (by rw [hacc, hl]; rfl) k hk)
          refine ⟨d, LockStep.of_same ?_ hsz hag ?_⟩
          · rw [stepInsn_ldx prog sys s w dst src off hcu hpc hi,
              stepInsn_ldx prog sys (withInput s d) w dst src off hcu' hpc' hi', hload]
            cases s.mem.loadWithCfg prog.cfg w (s.getReg src + sextOff off) <;> rfl
          · intro s' hs'
            refine inputFrame_all (hframe s' hs') (writeOf_none prog s _ hpc hi
              (fun o w' h => ?_) (fun h' k he => by cases he))
            rw [hacc] at h
            cases hl : locate prog.cfg s.mem w.bytes (s.getReg src + sextOff off) with
            | none => rw [hl] at h; cases h
            | some p => rw [hl] at h; cases h
        | stx w dst src off =>
          exact lockStep_store prog sys marks s d w _ _ hext hsz hag
            (stepInsn_stx prog sys s w dst src off hcu hpc hi)
            (stepInsn_stx prog sys (withInput s d) w dst src off hcu' hpc' hi')
        | stImm w dst off imm =>
          exact lockStep_store prog sys marks s d w _ _ hext hsz hag
            (stepInsn_stImm prog sys s w dst off imm hcu hpc hi)
            (stepInsn_stImm prog sys (withInput s d) w dst off imm hcu' hpc' hi')
        | callSyscall h =>
          obtain ⟨k, hk⟩ := hmod h hi
          have e1 : stepInsn prog sys s =
              (match sys h { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } with
               | .cont st' => .cont st'
               | .halt c st' => .halt c { st' with pc := s.pc }) := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
          have e2 : stepInsn prog sys (withInput s d) =
              (match sys h (withInput
                  { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } d) with
               | .cont st' => .cont st'
               | .halt c st' => .halt c { st' with pc := s.pc }) := by
            simp only [stepInsn, hcu', hpc', hi', ↓reduceIte, Insn.slots] <;> rfl
          have hnone : accessOf prog s = none := by
            simp only [accessOf, hpc, hi, ↓reduceIte, accessInsn]
          cases hmem : k.isMem with
          | false =>
            have hob := hsys.oblivious h k
              { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } d hk hmem hsz (by
                intro hr o n hl j hj
                have hl' : inputReadAt prog.cfg s.mem (s.getReg 1) (sysReadLen k s) =
                    some (o, n) := hl
                have hread : (o, n) ∈ sysReadOf prog s := by
                  simp only [sysReadOf, hpc, hi, hk, hmem, hr, ↓reduceIte, Bool.false_eq_true, hl']
                  simp
                exact hag _ (hsc o n hread j hj))
            refine ⟨d, LockStep.of_same ?_ hsz hag ?_⟩
            · rw [e1, e2, hob]
              cases (sys h { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 }) <;> rfl
            · intro s' hs'
              exact inputFrame_all (hframe s' hs') (writeOf_none prog s _ hpc hi
                (fun o w hacc => by rw [hnone] at hacc; cases hacc)
                (fun h' k' he hk' => by
                  injection he with he; subst he
                  rw [hk] at hk'; injection hk' with hk'; subst hk'; exact hmem))
          | true =>
            have hmh : isMemHash h = true := sysKind_isMem hk hmem
            have m1 := hsys.memOps h k
              { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } hk hmem
            have m2 := hsys.memOps h k
              (withInput { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } d) hk hmem
            rw [builtin_mem_eq _ h hmh] at m1 m2
            rw [m1] at e1
            rw [m2] at e2
            have hread : sysReadOf prog s =
                memReadsOf prog.cfg h (s.getReg 1) (s.getReg 2) (s.getReg 3) s.mem := by
              simp only [sysReadOf, hpc, hi, hk, hmem, ↓reduceIte]
            obtain ⟨d', hd1, hd2, hd3, hd4⟩ := memCall_withInput
              (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) h
              { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } d hext hsz
              (fun o n hm j hj => hag _ (hsc o n (by rw [hread]; exact hm) j hj))
            refine ⟨d', ?_, ?_, ?_⟩
            · rw [e1, e2, hd2]
              cases (memCall (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) h
                { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 }) <;> rfl
            · intro c s' hs'
              rw [e1] at hs'
              cases hmc : memCall (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) h
                  { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } with
              | cont s0 => rw [hmc] at hs'; cases hs'
              | halt c0 s0 => exact hd3 c0 s0 hmc
            · intro s' hs'
              have hfr := hframe s' hs'
              rw [e1] at hs'
              cases hmc : memCall (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) h
                  { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } with
              | halt c0 s0 => rw [hmc] at hs'; cases hs'
              | cont s0 =>
                rw [hmc] at hs'
                injection hs' with hs'
                subst hs'
                have hpt := hd4 s0 hmc
                refine ⟨by rw [hd1, hsz, hfr.size], ?_, ?_⟩
                · intro i hi'
                  rcases hpt i with e | ⟨ea, eb⟩
                  · exact e
                  · rw [ea, hag i hi']; exact eb.symm
                · intro d0 in0 hkept i
                  rcases hpt i with e | ⟨ea, eb⟩
                  · exact Or.inl e
                  · rcases hkept i with e' | ⟨e1', e2'⟩
                    · left; rw [ea, e']; exact eb.symm
                    · right; exact ⟨ea.trans e1', eb.trans e2'⟩
        | _ => cases hmf

/-! ## Whole runs -/

/-- **Non-interference along a certified trace.** -/
theorem Trace.ni (prog : VerifiedProgram) (sys : SyscallHandler) (hsys : SysContract prog sys)
    (res : Summary) (d0 in0 : ByteArray) :
    ∀ (k : Nat) (s : VmState), Trace prog sys (StepOk prog res) k s →
      s.mem.extRegions = #[] →
      ∀ d, d.size = s.mem.input.data.size → AgreeOn res.reads d s.mem.input.data →
        Kept d0 in0 d s.mem.input.data →
        ∀ n, k ≤ n →
          ∃ c s' d', runFuel prog sys n s = .halt c s' ∧
            runFuel prog sys n (withInput s d) = .halt c (withInput s' d') ∧
            (c = .ok →
              d'.size = s'.mem.input.data.size ∧ AgreeOn res.reads d' s'.mem.input.data ∧
              Kept d0 in0 d' s'.mem.input.data) := by
  intro k
  induction k with
  | zero => intro s h; exact h.elim
  | succ k ih =>
    intro s h hext d hsz hag hkept n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Trace] at h
    obtain ⟨hok, hpos, h3⟩ := h
    have hframe : ∀ s', stepInsn prog sys s = .cont s' →
        InputFrame (writeOf prog s) s.mem s'.mem := by
      intro s' hs'
      simp only [hs'] at h3
      exact h3.2.1
    have hcov : ∀ o w, accessOf prog s = some ⟨false, .input, o, w⟩ →
        ∀ j, j < w.bytes.toNat → res.reads.get! (o + j) ≠ 0 := by
      intro o w hacc j hj
      have hc : Covers res (accessOf prog s) := hok.1
      rw [hacc] at hc
      have := hc j hj
      simpa using this
    have hsc : ∀ o m, (o, m) ∈ sysReadOf prog s → ∀ j, j < m → res.reads.get! (o + j) ≠ 0 :=
      hok.2.1
    obtain ⟨d1, hlock⟩ :=
      lockStep prog sys res.reads s d hpos hext hsz hag hsys hok.2.2.1 hsc hcov hframe
    have hstep := hlock.step
    cases hst : stepInsn prog sys s with
    | halt c s' =>
      simp only [hst] at h3
      have hd1 : d1 = d := hlock.halt _ _ hst
      subst hd1
      rw [hst] at hstep
      refine ⟨c, s', d1, by simp only [runFuel, hst], by simp only [runFuel, hstep, mapVm], ?_⟩
      intro hc
      rcases h3 with ⟨_, hs'⟩ | hat
      · subst hs'; exact ⟨hsz, hag, hkept⟩
      · exact absurd hc (syscall_halt_not_ok prog sys hsys s s' c hpos hat hok.2.2.1 hst)
    | cont s1 =>
      simp only [hst] at h3
      obtain ⟨_, hfr, htr⟩ := h3
      obtain ⟨hsz1, hag1, hk1⟩ := hlock.cont s1 hst
      have hext1 : s1.mem.extRegions = #[] := by rw [hfr.ext]; exact hext
      obtain ⟨c, s', d', hr1, hr2, hfin⟩ :=
        ih s1 htr hext1 d1 hsz1 hag1 (hk1 d0 in0 hkept) n' (by omega)
      rw [hst] at hstep
      exact ⟨c, s', d', by simp only [runFuel, hst]; exact hr1,
        by simp only [runFuel, hstep, mapVm]; exact hr2, hfin⟩

/-- **Unread input bytes do not influence a certified run.**

If the analysis answers `res` for the entry shape `sh` and `s` satisfies the shape, then for
any replacement `d` of the input bytes of `s` that has the same length and agrees with them on
every byte `res.reads` marks, the run of `s` and the run of `s` with `d` substituted halt with
the same exit code in final states that are equal except for their input bytes (same registers
and return value, compute units, pc, call stack, stack and heap). On `ExitCode.ok` the final
input images agree on every read byte, and at every other byte they agree or both still hold
their entry value. -/
theorem unread_input_invariant (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (sh : EntryShape)
    (budget fuel : Nat) (res : Summary) (h : analyze prog sh budget fuel = .ok res)
    (s : VmState) (hs : sh.Holds s) (hcu : (res.maxCu : Int) ≤ s.cu.toInt)
    (d : ByteArray) (hsz : d.size = s.mem.input.data.size)
    (hag : ∀ i, res.reads.get! i ≠ 0 → d.get! i = s.mem.input.data.get! i)
    (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s' d', runFuel prog sys n s = .halt c s' ∧
      runFuel prog sys n (withInput s d) = .halt c (withInput s' d') ∧
      (c = .ok →
        d'.size = s'.mem.input.data.size ∧
        (∀ i, res.reads.get! i ≠ 0 → d'.get! i = s'.mem.input.data.get! i) ∧
        (∀ i, d'.get! i = s'.mem.input.data.get! i ∨
          (d'.get! i = d.get! i ∧ s'.mem.input.data.get! i = s.mem.input.data.get! i))) := by
  have htr := explore_trace prog sys hsys budget fuel sh.init 0 _ res s h hs (by simpa using hcu)
  have hext : s.mem.extRegions = #[] := hs.mem.extA
  exact Trace.ni prog sys hsys res d s.mem.input.data _ s htr hext d hsz hag
    (fun _ => Or.inr ⟨rfl, rfl⟩) n (by simpa using hn)

#trjitt_verify_axioms stepInsn_withInput_memFree
#trjitt_verify_axioms lockStep
#trjitt_verify_axioms Trace.ni
#trjitt_verify_axioms unread_input_invariant

end Trjitt.Analysis
