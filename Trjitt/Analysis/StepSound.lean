import Trjitt.Analysis.Analyze

/-!
# Soundness of one abstract step (`Trjitt.Analysis.astep_sound`)

Every concrete state denoted by an abstract state `A` takes, in `Sbpf.stepInsn`, the step
`astep prog A` predicts: it continues into a state denoted by the successor (one of the two
successors at a fork), or halts with `ExitCode.ok` at a top-level `exit`. One compute unit is
charged, and input bytes outside the instruction's located store are unchanged. At a modeled
host call the handler's contract (`SysContract`) gives the successor: the call halts, or returns
with `r0 = 0` and a bounded charge; a memory call that returns has applied the reference
handler's effect, and has written input bytes only inside `sysWriteOf`. The contract is needed
only when the abstract outcome is a host-call node (`AOut.isSys`).
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

/-- A located store writes input bytes only when it lands in the input region, and then only
    the bytes of its range. -/
theorem storeAt_inputFrame {m m' : GuestMem} {rid : MemRegionId} {o : Nat} {w : MemWidth}
    {v : UInt64} (wr : Option (Nat × Nat)) (h : storeAt m rid o w v = some m')
    (hwr : rid = .input → wr = some (o, w.bytes.toNat)) : InputFrame wr m m' := by
  cases rid <;> simp only [storeAt] at h
  · split at h
    · injection h with h; subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · cases h
  · split at h
    · injection h with h; subst h
      refine ⟨writeBytesLE_size _ _ _ _, rfl, fun i hi => ?_⟩
      exact writeBytesLE_get!_out _ _ _ _ _ (hi o w.bytes.toNat (hwr rfl))
    · cases h
  · split at h
    · injection h with h; subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · cases h
  · cases h

/-- What `stepInsn` does on a state denoted by the stepped abstract state, given the abstract
    outcome. -/
def StepSpec (prog : VerifiedProgram) (sys : SyscallHandler) (s : VmState) :
    AOut → Prop
  | .stuck _ => True
  | .exit => stepInsn prog sys s = .halt .ok { s with cu := s.cu - 1 }
  | .next A' =>
    ∃ s', stepInsn prog sys s = .cont s' ∧ ARel A' s' ∧ s'.cu = s.cu - 1 ∧
      InputFrame (writeOf prog s) s.mem s'.mem
  | .fork A1 A2 =>
    ∃ s', stepInsn prog sys s = .cont s' ∧ (ARel A1 s' ∨ ARel A2 s') ∧ s'.cu = s.cu - 1 ∧
      InputFrame (writeOf prog s) s.mem s'.mem
  | .sys A' cost =>
    isSyscallAt prog s.pc = true ∧
    match stepInsn prog sys s with
    | .halt _ _ => True
    | .cont s' =>
      ARel A' s' ∧ s.cu.toInt - 1 - cost ≤ s'.cu.toInt ∧ s'.cu.toInt ≤ s.cu.toInt - 1 ∧
        InputFrame (writeOf prog s) s.mem s'.mem
  | .sysHalt => isSyscallAt prog s.pc = true ∧ ∃ c s', stepInsn prog sys s = .halt c s'

theorem StepSpec.next_intro {prog : VerifiedProgram} {sys : SyscallHandler}
    {A' : AState} {s : VmState} (s' : VmState) (h1 : stepInsn prog sys s = .cont s') (h2 : ARel A' s')
    (h3 : s'.cu = s.cu - 1) (h4 : InputFrame (writeOf prog s) s.mem s'.mem) :
    StepSpec prog sys s (.next A') := ⟨s', h1, h2, h3, h4⟩

theorem StepSpec.fork_intro {prog : VerifiedProgram} {sys : SyscallHandler}
    {A1 A2 : AState} {s : VmState} (s' : VmState) (h1 : stepInsn prog sys s = .cont s')
    (h2 : ARel A1 s' ∨ ARel A2 s') (h3 : s'.cu = s.cu - 1)
    (h4 : InputFrame (writeOf prog s) s.mem s'.mem) :
    StepSpec prog sys s (.fork A1 A2) := ⟨s', h1, h2, h3, h4⟩

/-- State after an internal call, as `stepInsn` builds it. -/
def callState (prog : VerifiedProgram) (st : VmState) (tgt nextPc : Nat) : VmState :=
  { st.setReg 10 (st.getReg 10 + callFrameBump prog.version prog.cfg) with
      frames := st.frames.push {
        savedR6 := st.getReg 6, savedR7 := st.getReg 7, savedR8 := st.getReg 8,
        savedR9 := st.getReg 9, savedR10 := st.getReg 10, returnPc := nextPc },
      pc := tgt }

theorem acall_rel (prog : VerifiedProgram) {A : AState} {s : VmState} (hrel : ARel A s)
    (h10 : A.T.reg 10 = false) (tgt nS nT : Nat) (hn : nS = nT) (c : Int64) :
    ARel (acall prog A tgt nT) (callState prog { s with cu := c } tgt nS) := by
  exact ⟨PrefixRel.call_next (hrel.toPrefixRel.jump c s.pc A.t.pc hrel.pc) h10 _ tgt tgt nS nT rfl hn, hrel.extT⟩

theorem ajcc_spec (prog : VerifiedProgram) (sys : SyscallHandler) {A : AState} {s : VmState}
    (hrel : ARel A s) (marked takenS takenT : Bool) (ht : marked = false → takenS = takenT)
    (tgtS tgtT nS nT : Nat) (h1 : tgtS = tgtT) (h2 : nS = nT)
    (hstep : stepInsn prog sys s =
      .cont { ({ s with cu := s.cu - 1 } : VmState) with pc := if takenS then tgtS else nS }) :
    StepSpec prog sys s (ajcc A marked takenT tgtT nT) := by
  unfold ajcc
  split
  · refine StepSpec.fork_intro _ hstep ?_ rfl (InputFrame.refl _ _)
    cases takenS
    · right; exact hrel.jump _ _ _ h2
    · left; exact hrel.jump _ _ _ h1
  · rename_i hm
    have hts := ht (by simpa using hm)
    subst hts
    refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
    cases takenS
    · exact hrel.jump _ _ _ h2
    · exact hrel.jump _ _ _ h1

theorem sysCost_rel (k : SysKind) (s t : VmState)
    (h : k.lenInR2 = true → s.getReg 2 = t.getReg 2) (hm : k.isMem = false) :
    sysCost k s = sysCost k t := by
  cases k <;> first | rfl | (simp only [sysCost]; rw [h rfl]) | cases hm

theorem sysKind_isMem {h : UInt32} {k : SysKind} (hk : sysKind h = some k)
    (hm : k.isMem = true) : isMemHash h = true := by
  unfold sysKind at hk
  unfold isMemHash
  repeat' (split at hk)
  all_goals first
    | (cases hk; done)
    | (injection hk with hk; subst hk; first | (cases hm; done) | simp_all)

theorem sysReadLen_rel (k : SysKind) (s t : VmState)
    (h : k.lenInR2 = true → s.getReg 2 = t.getReg 2) : sysReadLen k s = sysReadLen k t := by
  cases k <;> first | rfl | (simp only [sysReadLen]; rw [h rfl])

set_option maxHeartbeats 1600000 in
theorem astepInsn_sound (prog : VerifiedProgram) (sys : SyscallHandler) (A : AState)
    (s : VmState) (insn : Insn) (hrel : ARel A s) (hcu : ¬ s.cu ≤ 0)
    (hpc : ¬ s.pc ≥ prog.numSlots) (hi : prog.insns[s.pc]! = some insn)
    (hsys : (astepInsn prog A insn).isSys = true → SysContract prog sys) :
    StepSpec prog sys s (astepInsn prog A insn) := by
  have hpcT := hrel.pc
  cases insn with
  | alu64Imm op dst imm =>
    simp only [astepInsn, Insn.slots]
    split
    · rename_i hd
      split
      · trivial
      · rename_i v hT
        split
        · trivial
        · rename_i hok
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu64 prog.version op true) (isMovOp op)
            (aluTotal64 op) (isDivOp op)
            (fun hm a a' b => by
              have : op = .mov := isMovOp_eq hm
              subst this; exact evalAlu64_mov _ _ a a' b)
            (fun ht a b => evalAlu64_total _ _ _ a b ht) (evalAlu64_div prog.version op _)
            (s.getReg dst) (A.t.getReg dst) (sext32To64 imm) (sext32To64 imm)
            (A.T.reg dst) false (fun hr => hrel.getReg_eq dst hr) (fun _ => rfl) v hT
            (by simpa using hok)
          have hva' : evalAlu64 prog.version op true
              (({ s with cu := s.cu - 1 } : VmState).getReg dst) (sext32To64 imm) = some va := hva
          have hstep : stepInsn prog sys s =
              .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst va with pc := s.pc + 1 } := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hva', Insn.slots]
          refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
          exact hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpcT)
    · trivial
  | alu64Reg op dst src =>
    simp only [astepInsn, Insn.slots]
    split
    · rename_i hd
      split
      · trivial
      · rename_i v hT
        split
        · trivial
        · rename_i hok
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu64 prog.version op false) (isMovOp op)
            (aluTotal64 op) (isDivOp op)
            (fun hm a a' b => by
              have : op = .mov := isMovOp_eq hm
              subst this; exact evalAlu64_mov _ _ a a' b)
            (fun ht a b => evalAlu64_total _ _ _ a b ht) (evalAlu64_div prog.version op _)
            (s.getReg dst) (A.t.getReg dst) (s.getReg src) (A.t.getReg src)
            (A.T.reg dst) (A.T.reg src) (fun hr => hrel.getReg_eq dst hr)
            (fun hr => hrel.getReg_eq src hr) v hT (by simpa using hok)
          have hva' : evalAlu64 prog.version op false
              (({ s with cu := s.cu - 1 } : VmState).getReg dst)
              (({ s with cu := s.cu - 1 } : VmState).getReg src) = some va := hva
          have hstep : stepInsn prog sys s =
              .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst va with pc := s.pc + 1 } := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hva', Insn.slots]
          refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
          exact hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpcT)
    · trivial
  | alu32Imm op dst imm =>
    simp only [astepInsn, Insn.slots]
    split
    · rename_i hd
      split
      · trivial
      · rename_i v hT
        split
        · trivial
        · rename_i hok
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu32 prog.version op true) (isMovOp op)
            (aluTotal32 op) (isDivOp op)
            (fun hm a a' b => by
              have : op = .mov := isMovOp_eq hm
              subst this; exact evalAlu32_mov _ _ a a' b)
            (fun ht a b => evalAlu32_total _ _ _ a b ht) (evalAlu32_div prog.version op _)
            (s.getReg dst) (A.t.getReg dst) (sext32To64 imm) (sext32To64 imm)
            (A.T.reg dst) false (fun hr => hrel.getReg_eq dst hr) (fun _ => rfl) v hT
            (by simpa using hok)
          have hva' : evalAlu32 prog.version op true
              (({ s with cu := s.cu - 1 } : VmState).getReg dst) (sext32To64 imm) = some va := hva
          have hstep : stepInsn prog sys s =
              .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst va with pc := s.pc + 1 } := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hva', Insn.slots]
          refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
          exact hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpcT)
    · trivial
  | alu32Reg op dst src =>
    simp only [astepInsn, Insn.slots]
    split
    · rename_i hd
      split
      · trivial
      · rename_i v hT
        split
        · trivial
        · rename_i hok
          obtain ⟨va, hva, hveq⟩ := alu_ni (evalAlu32 prog.version op false) (isMovOp op)
            (aluTotal32 op) (isDivOp op)
            (fun hm a a' b => by
              have : op = .mov := isMovOp_eq hm
              subst this; exact evalAlu32_mov _ _ a a' b)
            (fun ht a b => evalAlu32_total _ _ _ a b ht) (evalAlu32_div prog.version op _)
            (s.getReg dst) (A.t.getReg dst) (s.getReg src) (A.t.getReg src)
            (A.T.reg dst) (A.T.reg src) (fun hr => hrel.getReg_eq dst hr)
            (fun hr => hrel.getReg_eq src hr) v hT (by simpa using hok)
          have hva' : evalAlu32 prog.version op false
              (({ s with cu := s.cu - 1 } : VmState).getReg dst)
              (({ s with cu := s.cu - 1 } : VmState).getReg src) = some va := hva
          have hstep : stepInsn prog sys s =
              .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst va with pc := s.pc + 1 } := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hva', Insn.slots]
          refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
          exact hrel.setReg_next dst hd va v _ hveq _ _ _ (congrArg (· + 1) hpcT)
    · trivial
  | endian k dst =>
    simp only [astepInsn, Insn.slots]
    split
    · rename_i hd
      have hstep : stepInsn prog sys s =
          .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst (evalEndian k (s.getReg dst))
                    with pc := s.pc + 1 } := by
        simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
      refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
      exact hrel.setReg_next dst hd _ _ _ (fun hr => by rw [hrel.getReg_eq dst hr]) _ _ _
        (congrArg (· + 1) hpcT)
    · trivial
  | lddw dst imm =>
    simp only [astepInsn, Insn.slots]
    split
    · rename_i hd
      have hstep : stepInsn prog sys s =
          .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst imm with pc := s.pc + 2 } := by
        simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots]
      refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
      exact hrel.setReg_next dst hd _ _ false (fun _ => rfl) _ _ _ (congrArg (· + 2) hpcT)
    · trivial
  | ldx w dst src off =>
    simp only [astepInsn, Insn.slots]
    split
    · rename_i hd
      split
      · trivial
      · rename_i hsrc
        have hsrc' : A.T.reg src = false := by simpa using hsrc
        split
        · trivial
        · rename_i rid o hl
          have haddr : s.getReg src = A.t.getReg src := hrel.getReg_eq src hsrc'
          obtain ⟨va, hload, hval⟩ :=
            hrel.mem.load prog.cfg w (A.t.getReg src + sextOff off) rid o hrel.extT hl
          have hload' : ({ s with cu := s.cu - 1 } : VmState).mem.loadWithCfg prog.cfg w
              (({ s with cu := s.cu - 1 } : VmState).getReg src +
                Int64.toUInt64 (Int64.ofInt off.toInt)) = some va := by
            show s.mem.loadWithCfg prog.cfg w (s.getReg src + sextOff off) = some va
            rw [haddr]; exact hload
          have hstep : stepInsn prog sys s =
              .cont { ({ s with cu := s.cu - 1 } : VmState).setReg dst va with pc := s.pc + 1 } := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hload', Insn.slots]
          refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
          exact hrel.setReg_next dst hd va _ _ hval _ _ _ (congrArg (· + 1) hpcT)
    · trivial
  | stx w dst src off =>
    simp only [astepInsn, Insn.slots]
    split
    · trivial
    · rename_i hdst
      have hdst' : A.T.reg dst = false := by simpa using hdst
      split
      · trivial
      · rename_i rid o hl
        split
        · trivial
        · rename_i m' hs
          have haddr : s.getReg dst = A.t.getReg dst := hrel.getReg_eq dst hdst'
          obtain ⟨ma', hst, hmrel⟩ :=
            hrel.mem.store prog.cfg w (A.t.getReg dst + sextOff off) (s.getReg src)
              (A.t.getReg src) (A.T.reg src) (fun hr => hrel.getReg_eq src hr) rid o m' hrel.extT hl hs
          have hlS : locate prog.cfg s.mem w.bytes (s.getReg dst + sextOff off) = some (rid, o) := by
            rw [haddr, hrel.mem.locate_eq]; exact hl
          have hstS : storeAt s.mem rid o w (s.getReg src) = some ma' := by
            have h := hst
            rw [storeWithCfg_eq_locate prog.cfg s.mem w _ _ hrel.extA, hrel.mem.locate_eq,
              hl] at h
            exact h
          have hst' : ({ s with cu := s.cu - 1 } : VmState).mem.storeWithCfg prog.cfg w
              (({ s with cu := s.cu - 1 } : VmState).getReg dst +
                Int64.toUInt64 (Int64.ofInt off.toInt))
              (({ s with cu := s.cu - 1 } : VmState).getReg src) = some ma' := by
            show s.mem.storeWithCfg prog.cfg w (s.getReg dst + sextOff off) (s.getReg src) = some ma'
            rw [haddr]; exact hst
          have hstep : stepInsn prog sys s =
              .cont { ({ s with cu := s.cu - 1 } : VmState) with mem := ma', pc := s.pc + 1 } := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hst', Insn.slots]
          have hacc : accessOf prog s = some ⟨true, rid, o, w⟩ := by
            simp only [accessOf, hpc, hi, ↓reduceIte, accessInsn, hlS, Option.map]
          have hm'_ext : m'.extRegions = #[] := by
            cases rid <;> simp only [storeAt] at hs
            · split at hs <;> cases hs; exact hrel.extT
            · split at hs <;> cases hs; exact hrel.extT
            · split at hs <;> cases hs; exact hrel.extT
            · cases hs
          refine StepSpec.next_intro _ hstep ?_ rfl ?_
          · exact hrel.store_next _ (Marks.markRegion_regs _ _ _ _ _) (Marks.markRegion_fm _ _ _ _ _) ma' m' hmrel hm'_ext _ _ _
              (congrArg (· + 1) hpcT)
          · exact storeAt_inputFrame _ hstS (fun hr => by
              subst hr; simp only [writeOf, hacc])
  | stImm w dst off imm =>
    simp only [astepInsn, Insn.slots]
    split
    · trivial
    · rename_i hdst
      have hdst' : A.T.reg dst = false := by simpa using hdst
      split
      · trivial
      · rename_i rid o hl
        split
        · trivial
        · rename_i m' hs
          have haddr : s.getReg dst = A.t.getReg dst := hrel.getReg_eq dst hdst'
          obtain ⟨ma', hst, hmrel⟩ :=
            hrel.mem.store prog.cfg w (A.t.getReg dst + sextOff off) (sext32To64 imm)
              (sext32To64 imm) false (fun _ => rfl) rid o m' hrel.extT hl hs
          have hlS : locate prog.cfg s.mem w.bytes (s.getReg dst + sextOff off) = some (rid, o) := by
            rw [haddr, hrel.mem.locate_eq]; exact hl
          have hstS : storeAt s.mem rid o w (sext32To64 imm) = some ma' := by
            have h := hst
            rw [storeWithCfg_eq_locate prog.cfg s.mem w _ _ hrel.extA, hrel.mem.locate_eq,
              hl] at h
            exact h
          have hst' : ({ s with cu := s.cu - 1 } : VmState).mem.storeWithCfg prog.cfg w
              (({ s with cu := s.cu - 1 } : VmState).getReg dst +
                Int64.toUInt64 (Int64.ofInt off.toInt)) (sext32To64 imm) = some ma' := by
            show s.mem.storeWithCfg prog.cfg w (s.getReg dst + sextOff off) (sext32To64 imm) = some ma'
            rw [haddr]; exact hst
          have hstep : stepInsn prog sys s =
              .cont { ({ s with cu := s.cu - 1 } : VmState) with mem := ma', pc := s.pc + 1 } := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hst', Insn.slots]
          have hacc : accessOf prog s = some ⟨true, rid, o, w⟩ := by
            simp only [accessOf, hpc, hi, ↓reduceIte, accessInsn, hlS, Option.map]
          have hm'_ext : m'.extRegions = #[] := by
            cases rid <;> simp only [storeAt] at hs
            · split at hs <;> cases hs; exact hrel.extT
            · split at hs <;> cases hs; exact hrel.extT
            · split at hs <;> cases hs; exact hrel.extT
            · cases hs
          refine StepSpec.next_intro _ hstep ?_ rfl ?_
          · exact hrel.store_next _ (Marks.markRegion_regs _ _ _ _ _) (Marks.markRegion_fm _ _ _ _ _) ma' m' hmrel hm'_ext _ _ _
              (congrArg (· + 1) hpcT)
          · exact storeAt_inputFrame _ hstS (fun hr => by
              subst hr; simp only [writeOf, hacc])
  | ja off =>
    simp only [astepInsn]
    have hstep : stepInsn prog sys s =
        .cont { ({ s with cu := s.cu - 1 } : VmState) with pc := jumpTargetPc s.pc off } := by
      simp only [stepInsn, hcu, hpc, hi, ↓reduceIte]
    refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
    exact hrel.jump _ _ _ (by rw [hpcT])
  | jcc64Imm c dst off imm =>
    simp only [astepInsn, Insn.slots]
    refine ajcc_spec prog sys hrel _ (evalJcc64 c (s.getReg dst) (sext32To64 imm)) _
      (fun hm => by rw [hrel.getReg_eq dst hm]) (jumpTargetPc s.pc off) _ (s.pc + 1) _
      (by rw [hpcT]) (by rw [hpcT]) ?_
    simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
  | jcc64Reg c dst src off =>
    simp only [astepInsn, Insn.slots]
    refine ajcc_spec prog sys hrel _ (evalJcc64 c (s.getReg dst) (s.getReg src)) _
      (fun hm => by
        have hm' : A.T.reg dst = false ∧ A.T.reg src = false := by simpa using hm
        rw [hrel.getReg_eq dst hm'.1, hrel.getReg_eq src hm'.2])
      (jumpTargetPc s.pc off) _ (s.pc + 1) _ (by rw [hpcT]) (by rw [hpcT]) ?_
    simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
  | jcc32Imm c dst off imm =>
    simp only [astepInsn, Insn.slots]
    refine ajcc_spec prog sys hrel _ (evalJcc32 c (s.getReg dst) (sext32To64 imm)) _
      (fun hm => by rw [hrel.getReg_eq dst hm]) (jumpTargetPc s.pc off) _ (s.pc + 1) _
      (by rw [hpcT]) (by rw [hpcT]) ?_
    simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
  | jcc32Reg c dst src off =>
    simp only [astepInsn, Insn.slots]
    refine ajcc_spec prog sys hrel _ (evalJcc32 c (s.getReg dst) (s.getReg src)) _
      (fun hm => by
        have hm' : A.T.reg dst = false ∧ A.T.reg src = false := by simpa using hm
        rw [hrel.getReg_eq dst hm'.1, hrel.getReg_eq src hm'.2])
      (jumpTargetPc s.pc off) _ (s.pc + 1) _ (by rw [hpcT]) (by rw [hpcT]) ?_
    simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
  | callImm tgt =>
    simp only [astepInsn, Insn.slots]
    split
    · trivial
    · rename_i htgt
      split
      · trivial
      · rename_i hdepth
        split
        · trivial
        · rename_i h10
          have h10' : A.T.reg 10 = false := by simpa using h10
          have hdepthS : ¬ s.frames.size + 1 ≥ prog.cfg.maxCallDepth := by
            rw [hrel.frames.size]; exact hdepth
          have hstep : stepInsn prog sys s =
              .cont (callState prog { s with cu := s.cu - 1 } tgt (s.pc + 1)) := by
            simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, htgt, hdepthS, Insn.slots] <;> rfl
          refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
          exact acall_rel prog hrel h10' tgt _ _ (congrArg (· + 1) hpcT) _
  | callSyscall h =>
    have hsysAt : isSyscallAt prog s.pc = true := by simp only [isSyscallAt, hi]
    have hstep : stepInsn prog sys s =
        (match sys h { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } with
         | .cont st' => .cont st'
         | .halt c st' => .halt c { st' with pc := s.pc }) := by
      simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
    have hcu1 := cu_ge_one hcu
    have hpred : (s.cu - 1).toInt = s.cu.toInt - 1 := cu_pred_toInt _ hcu1
    generalize hout : astepInsn prog A (.callSyscall h) = out at hsys ⊢
    simp only [astepInsn, Insn.slots] at hout
    split at hout
    · subst hout; trivial
    · rename_i k hk
      split at hout
      · -- memory call
        rename_i hmem
        split at hout
        · subst hout; trivial
        · rename_i hmarks
          split at hout
          · subst hout; trivial
          · split at hout
            · subst hout; trivial
            · rename_i t' T' hmodel
              subst hout
              have hc : SysContract prog sys := hsys rfl
              have hmh : isMemHash h = true := sysKind_isMem hk hmem
              have hm3 : A.T.reg 3 = false := by
                cases h3 : A.T.reg 3 with
                | false => rfl
                | true => simp [h3] at hmarks
              have e3 : s.getReg 3 = A.t.getReg 3 := hrel.getReg_eq 3 hm3
              have hsb := hc.memOps h k
                { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } hk hmem
              refine ⟨hsysAt, ?_⟩
              rw [hstep, hsb]
              cases hb : Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler
                  (Trjitt.SvmSyscalls.SyscallCfg.ofProgram prog) h
                  { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } with
              | halt c st' => trivial
              | cont st' =>
                have hb' := hb
                rw [builtin_mem_eq _ h hmh] at hb'
                have hcuE := memCall_cu hb'
                have hcost : sysCost k A.t =
                    (Trjitt.SvmSyscalls.memOpCuCost (s.getReg 3)).toNat := by
                  rw [e3]; cases k <;> first | rfl | cases hmem
                have hcuS : st'.cu.toInt = s.cu.toInt - 1 - (sysCost k A.t : Int) := by
                  rw [hcost]
                  have : ({ ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } :
                      VmState).cu.toInt = s.cu.toInt - 1 := hpred
                  rw [← this]; exact hcuE
                refine ⟨?_, by omega, by omega, ?_⟩
                · exact ⟨(memModel_sound _).step h _ { A.t with pc := A.t.pc + 1 } A.T t' T'
                    (hrel.toPrefixRel.jump (s.cu - 1) (s.pc + 1) (A.t.pc + 1) (congrArg (· + 1) hpcT))
                    hmodel st' hb,
                    Array.eq_empty_of_size_eq_zero (by
                      have hmodel' := hmodel
                      simp only [memModel, hmh, ↓reduceIte] at hmodel'
                      have hmsz := Ir.SlotSpec.memModel_ext_size _ _ _ _ _ _ hmodel'
                      show t'.mem.extRegions.size = 0
                      rw [hmsz]
                      show A.t.mem.extRegions.size = 0
                      rw [hrel.extT]; rfl)⟩
                · obtain ⟨st1, m', _, he, rfl⟩ := memCall_cont hb'
                  have hw : writeOf prog s = memWriteOf prog.cfg h (s.getReg 1) (s.getReg 3)
                      (s.getReg 4) s.mem := by
                    simp only [writeOf, accessOf, accessInsn, sysWriteOf, hpc, hi, ↓reduceIte, hk, hmem]
                  rw [hw]
                  exact memEffect_frame hrel.extA he
      · rename_i hmem
        split at hout
        · subst hout; trivial
        · rename_i h1
          split at hout
          · subst hout; trivial
          · rename_i h2
            have hmem' : k.isMem = false := by simpa using hmem
            split at hout
            · rename_i hh
              subst hout
              have hc : SysContract prog sys := hsys rfl
              obtain ⟨c, st', hs'⟩ := hc.halts h k _ hk hh
              exact ⟨hsysAt, c, _, by rw [hstep, hs']⟩
            · subst hout
              have hc : SysContract prog sys := hsys rfl
              refine ⟨hsysAt, ?_⟩
              rw [hstep]
              cases hs' : sys h { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } with
              | halt c st' => trivial
              | cont st' =>
                obtain ⟨heq, hlo, hhi⟩ := hc.returns h k _ st' hk hmem' hs'
                have hr2 : k.lenInR2 = true → s.getReg 2 = A.t.getReg 2 := by
                  intro hl
                  have : A.T.reg 2 = false := by simpa [hl] using h2
                  exact hrel.getReg_eq 2 this
                have hcost : sysCost k { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } =
                    sysCost k A.t := sysCost_rel k _ _ hr2 hmem'
                have hlo' : s.cu.toInt - 1 - (sysCost k A.t : Int) ≤ st'.cu.toInt := by
                  rw [hcost] at hlo
                  have : ({ ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } : VmState).cu.toInt
                      = s.cu.toInt - 1 := hpred
                  omega
                have hhi' : st'.cu.toInt ≤ s.cu.toInt - 1 := by
                  have : ({ ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 } : VmState).cu.toInt
                      = s.cu.toInt - 1 := hpred
                  omega
                refine ⟨?_, hlo', hhi', ?_⟩
                · rw [heq]
                  exact ⟨⟨congrArg (· + 1) hpcT, hrel.frames,
                    hrel.regs.set 0 (by decide) 0 0 false (fun _ => rfl), hrel.mem.setReg 0 false⟩, hrel.extT⟩
                · rw [heq]; exact InputFrame.refl _ _
  | callReg r =>
    simp only [astepInsn, Insn.slots]
    split
    · trivial
    · rename_i hdepth
      split
      · trivial
      · rename_i hr
        have hr' : A.T.reg r = false := by simpa using hr
        split
        · trivial
        · rename_i h10
          have h10' : A.T.reg 10 = false := by simpa using h10
          split
          · trivial
          · rename_i hlt
            split
            · trivial
            · rename_i htgt
              have hdepthS : ¬ s.frames.size + 1 ≥ prog.cfg.maxCallDepth := by
                rw [hrel.frames.size]; exact hdepth
              have er : ({ s with cu := s.cu - 1 } : VmState).getReg r = A.t.getReg r :=
                hrel.getReg_eq r hr'
              have hstep : stepInsn prog sys s =
                  .cont (callState prog { s with cu := s.cu - 1 }
                    ((A.t.getReg r - prog.cfg.textVaddr).toNat / 8) (s.pc + 1)) := by
                simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hdepthS, er, hlt, htgt,
                  Insn.slots] <;> rfl
              refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
              exact acall_rel prog hrel h10' _ _ _ (congrArg (· + 1) hpcT) _
  | exit =>
    simp only [astepInsn]
    split
    · rename_i hfr
      have hfrS : s.frames.size > 0 := by rw [hrel.frames.size]; exact hfr
      have hstep : stepInsn prog sys s =
          .cont { (((((({ s with cu := s.cu - 1 } : VmState).setReg 6 s.frames.back!.savedR6).setReg 7
                    s.frames.back!.savedR7).setReg 8 s.frames.back!.savedR8).setReg 9
                    s.frames.back!.savedR9).setReg 10 s.frames.back!.savedR10) with
                  frames := s.frames.pop, pc := s.frames.back!.returnPc } := by
        simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hfrS] <;> rfl
      refine StepSpec.next_intro _ hstep ?_ rfl (InputFrame.refl _ _)
      exact ⟨PrefixRel.exit_next (hrel.toPrefixRel.jump (s.cu - 1) s.pc A.t.pc hrel.pc) hfr, hrel.extT⟩
    · rename_i hfr
      have hfrS : ¬ s.frames.size > 0 := by rw [hrel.frames.size]; exact hfr
      show stepInsn prog sys s = .halt .ok { s with cu := s.cu - 1 }
      simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, hfrS]

/-- **Soundness of the abstract step.** The handler's contract is used only when the abstract
    outcome is a host-call node. -/
theorem astep_sound (prog : VerifiedProgram) (sys : SyscallHandler) (A : AState) (s : VmState)
    (hrel : ARel A s) (hcu : ¬ s.cu ≤ 0)
    (hsys : (astep prog A).isSys = true → SysContract prog sys) :
    StepSpec prog sys s (astep prog A) := by
  unfold astep at hsys ⊢
  split
  · trivial
  · rename_i hpc
    simp only [hpc, ↓reduceIte] at hsys
    split
    · trivial
    · rename_i insn hi
      simp only [hi] at hsys
      exact astepInsn_sound prog sys A s insn hrel hcu (by rw [hrel.pc]; exact hpc)
        (by rw [hrel.pc]; exact hi) hsys

/-- A state denoted by `A` performs the access recorded for the template, whenever the step is
    not refused. -/
theorem accessOf_rel (prog : VerifiedProgram) (A : AState) (s : VmState) (hrel : ARel A s)
    (hns : (astep prog A).isStuck = false) : accessOf prog s = accessOf prog A.t := by
  unfold astep at hns
  unfold accessOf
  rw [hrel.pc]
  split
  · rfl
  · rename_i hpc
    simp only [hpc, ↓reduceIte] at hns
    split
    · rfl
    · rename_i insn hi
      simp only [hi] at hns
      cases insn with
      | ldx w dst src off =>
        simp only [astepInsn] at hns
        split at hns
        · split at hns
          · cases hns
          · rename_i hsrc
            have hsrc' : A.T.reg src = false := by simpa using hsrc
            simp only [accessInsn]
            rw [hrel.getReg_eq src hsrc', hrel.mem.locate_eq]
        · cases hns
      | stx w dst src off =>
        simp only [astepInsn] at hns
        split at hns
        · cases hns
        · rename_i hdst
          have hdst' : A.T.reg dst = false := by simpa using hdst
          simp only [accessInsn]
          rw [hrel.getReg_eq dst hdst', hrel.mem.locate_eq]
      | stImm w dst off imm =>
        simp only [astepInsn] at hns
        split at hns
        · cases hns
        · rename_i hdst
          have hdst' : A.T.reg dst = false := by simpa using hdst
          simp only [accessInsn]
          rw [hrel.getReg_eq dst hdst', hrel.mem.locate_eq]
      | _ => rfl

/-- The host call at `pc`, if any, is one the analysis models. -/
def SysModeled (prog : VerifiedProgram) (pc : Nat) : Prop :=
  ∀ h, prog.insns[pc]! = some (.callSyscall h) → ∃ k, sysKind h = some k

theorem sysModeled_of_not_stuck (prog : VerifiedProgram) (A : AState)
    (hns : (astep prog A).isStuck = false) : SysModeled prog A.t.pc := by
  intro h hi
  unfold astep at hns
  split at hns
  · cases hns
  · simp only [hi, astepInsn] at hns
    cases hk : sysKind h with
    | none => simp only [hk] at hns; cases hns
    | some k => exact ⟨k, rfl⟩

theorem inputReadAt_rel {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (v n : UInt64) : inputReadAt cfg a v n = inputReadAt cfg t v n := by
  unfold inputReadAt; simp only [h.locR_eq]

theorem memReadsOf_rel {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (hh : UInt32) (r1 r2 r3 : UInt64) :
    memReadsOf cfg hh r1 r2 r3 a = memReadsOf cfg hh r1 r2 r3 t := by
  unfold memReadsOf; simp only [inputReadAt_rel h]

theorem memWriteOf_rel {T : Marks} {a t : GuestMem} (h : MemRel T a t) (cfg : AgaveConfig)
    (hh : UInt32) (r1 r3 r4 : UInt64) :
    memWriteOf cfg hh r1 r3 r4 a = memWriteOf cfg hh r1 r3 r4 t := by
  unfold memWriteOf inputWriteAt; simp only [h.locateWrite_eq]

/-- At a host call that is not refused, the argument registers its footprint depends on are
    unmarked. -/
theorem astep_sys_args (prog : VerifiedProgram) (A : AState) (h : UInt32) (k : SysKind)
    (hpc : ¬ A.t.pc ≥ prog.numSlots) (hi : prog.insns[A.t.pc]! = some (.callSyscall h))
    (hk : sysKind h = some k) (hns : (astep prog A).isStuck = false) :
    (k.isMem = true → A.T.reg 1 = false ∧ A.T.reg 2 = false ∧ A.T.reg 3 = false ∧
      (k.resultInR4 = true → A.T.reg 4 = false)) ∧
    (k.isMem = false →
      (k.reads = true → A.T.reg 1 = false) ∧ (k.lenInR2 = true → A.T.reg 2 = false)) := by
  unfold astep at hns
  simp only [hpc, ↓reduceIte, hi, astepInsn, hk] at hns
  cases hm : k.isMem with
  | true =>
    simp only [hm, ↓reduceIte] at hns
    refine ⟨fun _ => ?_, fun h' => by cases h'⟩
    split at hns
    · cases hns
    · rename_i hmarks
      simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, Bool.not_eq_true] at hmarks
      exact ⟨hmarks.1.1.1, hmarks.1.1.2, hmarks.1.2, hmarks.2⟩
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hns
    refine ⟨(fun h' => by cases h'), fun _ => ?_⟩
    split at hns
    · cases hns
    · rename_i h1
      split at hns
      · cases hns
      · rename_i h2
        exact ⟨fun hr => by simpa [hr] using h1, fun hl => by simpa [hl] using h2⟩

/-- A state denoted by `A` passes the host call the same input ranges the template does. -/
theorem sysReadOf_rel (prog : VerifiedProgram) (A : AState) (s : VmState) (hrel : ARel A s)
    (hns : (astep prog A).isStuck = false) : sysReadOf prog s = sysReadOf prog A.t := by
  unfold sysReadOf
  rw [hrel.pc]
  split
  · rfl
  · rename_i hpc
    cases hi : prog.insns[A.t.pc]! with
    | none => rfl
    | some insn =>
      cases insn with
      | callSyscall h =>
        dsimp only
        cases hk : sysKind h with
        | none => rfl
        | some k =>
          obtain ⟨ha, hb⟩ := astep_sys_args prog A h k hpc hi hk hns
          dsimp only
          cases hm : k.isMem with
          | true =>
            obtain ⟨m1, m2, m3, _⟩ := ha hm
            simp only [↓reduceIte]
            rw [hrel.getReg_eq 1 m1, hrel.getReg_eq 2 m2, hrel.getReg_eq 3 m3,
              memReadsOf_rel hrel.mem]
          | false =>
            obtain ⟨hb1, hb2⟩ := hb hm
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hr : k.reads with
            | false => rfl
            | true =>
              simp only [↓reduceIte]
              rw [hrel.getReg_eq 1 (hb1 hr),
                sysReadLen_rel k s A.t (fun hl => hrel.getReg_eq 2 (hb2 hl)),
                inputReadAt_rel hrel.mem]
      | _ => rfl

theorem sysKind_memcmp {h : UInt32} {k : SysKind} (hk : sysKind h = some k)
    (hh : (h == Trjitt.SvmSyscalls.SYS_SOL_MEMCMP) = true) : k.resultInR4 = true := by
  have e : h = Trjitt.SvmSyscalls.SYS_SOL_MEMCMP := beq_iff_eq.mp hh
  subst e
  have d1 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_ABORT) = false := by
    decide
  have d2 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_PANIC) = false := by
    decide
  have d3 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_LOG) = false := by
    decide
  have d4 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_LOG_64 ||
      Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_LOG_COMPUTE_UNITS) =
      false := by decide
  have d5 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_LOG_PUBKEY) =
      false := by decide
  have d6 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_MEMCPY) = false := by
    decide
  have d7 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_MEMMOVE) = false := by
    decide
  have d8 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_MEMSET) = false := by
    decide
  have d9 : (Trjitt.SvmSyscalls.SYS_SOL_MEMCMP == Trjitt.SvmSyscalls.SYS_SOL_MEMCMP) = true := by
    decide
  unfold sysKind at hk
  simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq] at hk
  subst hk
  rfl

/-- A state denoted by `A` passes the memory call the same destination the template does. -/
theorem sysWriteOf_rel (prog : VerifiedProgram) (A : AState) (s : VmState) (hrel : ARel A s)
    (hns : (astep prog A).isStuck = false) : sysWriteOf prog s = sysWriteOf prog A.t := by
  unfold sysWriteOf
  rw [hrel.pc]
  split
  · rfl
  · rename_i hpc
    cases hi : prog.insns[A.t.pc]! with
    | none => rfl
    | some insn =>
      cases insn with
      | callSyscall h =>
        dsimp only
        cases hk : sysKind h with
        | none => rfl
        | some k =>
          obtain ⟨ha, _⟩ := astep_sys_args prog A h k hpc hi hk hns
          dsimp only
          cases hm : k.isMem with
          | false => rfl
          | true =>
            obtain ⟨m1, _, m3, m4⟩ := ha hm
            simp only [↓reduceIte]
            rw [hrel.getReg_eq 1 m1, hrel.getReg_eq 3 m3, memWriteOf_rel hrel.mem]
            by_cases hc : (h == Trjitt.SvmSyscalls.SYS_SOL_MEMCMP) = true
            · rw [hrel.getReg_eq 4 (m4 (sysKind_memcmp hk hc))]
            · unfold memWriteOf
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl

/-- A state denoted by `A` may write the input range recorded for the template. -/
theorem writeOf_rel (prog : VerifiedProgram) (A : AState) (s : VmState) (hrel : ARel A s)
    (hns : (astep prog A).isStuck = false) : writeOf prog s = writeOf prog A.t := by
  unfold writeOf
  rw [accessOf_rel prog A s hrel hns, sysWriteOf_rel prog A s hrel hns]

/-- At a host-call instruction the abstract step is a host-call node or a refusal. -/
theorem astepInsn_syscall_shape (prog : VerifiedProgram) (A : AState) (h : UInt32) :
    (astepInsn prog A (.callSyscall h)).isSys = true ∨
      (astepInsn prog A (.callSyscall h)).isStuck = true := by
  simp only [astepInsn]
  cases hk : sysKind h with
  | none => exact Or.inr rfl
  | some k =>
    dsimp only
    split
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inr rfl
        · split
          · exact Or.inl rfl
          · exact Or.inl rfl

/-- A step that is neither refused nor a host-call node is not at a host-call instruction. -/
theorem not_syscall_of_not_sys (prog : VerifiedProgram) (A : AState)
    (hns : (astep prog A).isStuck = false) (hs : (astep prog A).isSys = false) :
    isSyscallAt prog A.t.pc = false := by
  unfold astep at hns hs
  split at hns
  · cases hns
  · rename_i hpc
    simp only [hpc, ↓reduceIte] at hs
    unfold isSyscallAt
    cases hi : prog.insns[A.t.pc]! with
    | none => rfl
    | some insn =>
      cases insn with
      | callSyscall h =>
        simp only [hi] at hns hs
        rcases astepInsn_syscall_shape prog A h with h1 | h1
        · rw [h1] at hs; cases hs
        · rw [h1] at hns; cases hns
      | _ => rfl

#trjitt_verify_axioms astep_sound
#trjitt_verify_axioms accessOf_rel
#trjitt_verify_axioms sysReadOf_rel
#trjitt_verify_axioms sysWriteOf_rel
#trjitt_verify_axioms not_syscall_of_not_sys

end Trjitt.Analysis
