import Trjitt.Backend.Arm64ColdMid

/-!
# One guest step in the program's text on ARM64

`text_moves`: in front of any word of the text the host follows the guest's next step. `cold_of` puts the stepper's promises together for a
program whose underfunded blocks are served and whose text and call targets `TextOk` describes.
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSim (fetch_emitted_word)
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64FaultPath (Caller entry_halt common_halt)
open Trjitt.Backend.Arm64Walk
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (Easy TokAt WordAt ColdTok regOf regOf_num regOf_get jccParts jcc_parts Interior RegsIn RegsIn.fits zero16 straight_kept)
open Trjitt.Backend.X64ReturnSites (after_le Stays TextStep stays_step text_step easy_of)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option autoImplicit false

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}
  {O : ExitCode → VmState → ArmState → Prop}

/-- An instruction of the program's text the stepper runs, at slot `pc`. A callee has to return to a block or the end of the program. -/
def textB (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) (i : Insn) : Bool :=
  (IrOpView.ofInsn i).operandOk ir.version ir.numSlots pc &&
  match i with
  | .ja d | .jcc64Imm _ _ d _ | .jcc64Reg _ _ _ d | .jcc32Imm _ _ d _ | .jcc32Reg _ _ _ d => decide (0 ≤ (pc : Int) + 1 + d.toInt)
  | .exit => true
  | .callImm t => decide (t < 2 ^ 32) && afterB ir (pc + 1)
  | .callReg _ => afterB ir (pc + 1)
  | .callSyscall _ => plan.hasSyscalls && afterB ir (pc + 1)
  | i => (encodeColdInsn ir.version i).isSome

theorem easy_text {i : Insn} {pc : Nat} (hw : textB ir plan pc i = true) (hs : Stays ir i) : Easy ir pc i := by
  cases i with
  | callSyscall _ | callReg _ | exit => exact hs.elim
  | callImm t =>
    simp only [textB, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [Stays] at hs
    rw [show t.toUInt32.toNat = t from X64SliceSim.toUInt32_toNat_of_lt hw.2.1] at hs
    exact .inr (.inr (.inr ⟨t, rfl, hw.2.1, hs⟩))
  | _ => exact easy_of (plan := plan) hw hs

/-- **What indirect calls ask of a program and its plan**: the planner's table, and an instruction the stepper knows at every slot in the
    middle of a block, with a block or the end of the program behind each call. -/
structure TextOk (ir : PackedIrProg) (plan : MachPlan) : Prop where
  table : TableText ir plan
  calls : ∀ pc, pc < ir.numSlots → ((∃ t, ir.getSlot pc = .callImm t) ∨ ∃ r, ir.getSlot pc = .callReg r) → afterB ir (pc + 1) = true
  words : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false → ∀ i,
    decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok i → textB ir plan pc i = true

/-! ## The end of the program -/

theorem step_end {st : PackedIrState} (h : st.vm.pc = ir.numSlots) (b : Bool) : stepPackedIr ir sys { st with coldMidBlock := b } = stepPackedIr ir sys st := by
  unfold stepPackedIr
  dsimp only
  simp only [h, ge_iff_le, Nat.le_refl, ↓reduceIte]

/-- Behind the last slot the mode does not matter. -/
theorem stands_end (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) {st : PackedIrState} (h : st.vm.pc = ir.numSlots) (b : Bool) {m : ArmState × HostSide}
    (S : Stands O ir plan H base sp ra fb (InText ir plan env base sp ra fb) st m) : Stands O ir plan H base sp ra fb (InText ir plan env base sp ra fb) { st with coldMidBlock := b } m := by
  rcases S with S | ⟨i, S⟩ | ⟨code, vm, hf, r⟩
  · have := S.inside; omega
  · have h1 := X.cov.bounds S.lt
    have := S.pc; omega
  · refine .inr (.inr ⟨code, vm, .now ?_, r⟩)
    have hh : ∀ st', stepPackedIr ir sys st = .cont st' → False := fun st' hs => by
      unfold stepPackedIr at hs
      simp only [h, ge_iff_le, Nat.le_refl, ↓reduceIte] at hs
      split at hs <;> cases hs
    cases hf with
    | now h' =>
      rcases h' with h' | ⟨d, sh, h'⟩
      · exact .now ((step_end h b).trans h')
      · exact .span d sh ((step_end h b).trans h')
    | later h1 _ =>
      rcases h1 with ⟨h1, -⟩ | ⟨short, h1, -⟩
      · exact (hh _ h1).elim
      · unfold stepPackedIr at h1
        simp only [h, ge_iff_le, Nat.le_refl, ↓reduceIte] at h1
        split at h1 <;> cases h1

/-! ## The step -/

/-- **One guest step matched by the host**: on to where it stands for the next state, or back in the C caller with the guest's halt. -/
def Moved (O : ExitCode → VmState → ArmState → Prop) (ir : PackedIrProg) (plan : MachPlan) (H : HostCallContract ir.version env sys) (base sp ra fb : BitVec 64) (st : PackedIrState) (s : ArmState) : Prop :=
  (∃ (st' : PackedIrState) (k : Nat) (t : ArmState), stepPackedIr ir sys st = .cont st' ∧ StepN (oracleMachine H) k (s, .of st.vm) (t, .of st'.vm) ∧
    (st'.vm.mem.stack.data.size = st.vm.mem.stack.data.size ∧ st'.vm.mem.stack.writable = st.vm.mem.stack.writable) ∧
    Stands O ir plan H base sp ra fb (InText ir plan env base sp ra fb) st' (t, .of st'.vm)) ∨
  ∃ (code : ExitCode) (vm : VmState) (k : Nat) (m' : ArmState × HostSide), stepPackedIr ir sys st = .halt code vm ∧ 1 ≤ k ∧ StepN (oracleMachine H) k (s, .of st.vm) m' ∧
    O code vm m'.1

/-- **One guest step in the program's text.** -/
theorem text_moves (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (TO : TextOk ir plan) {st : PackedIrState} {s : ArmState} (reach : Reach.Runs ir sys st) (h : InText ir plan env base sp ra fb st s) :
    Moved O ir plan H base sp ra fb st s := by
  have hcr := h.callx
  have hz := h.size
  have hlt := h.inside
  obtain ⟨hl, hcold⟩ := h.middle
  obtain ⟨HL, sps, lr, dep, E, rf, rd, q, Rt, hw, tok⟩ := h.at'
  have TT := TO.table
  have hN := TT.small
  have g0 := Rt.ground X
  obtain ⟨-, -, C, halts⟩ := Setting.parts X hcr
  have M := Setting.mid X hcr
  have hic := calls_of X.cov hcr
  have hdep := Rt.depth hic
  have hv := vers X
  have hwf := X.cov.wf
  have Fx := Fits.exits X.cov.fits
  have hmax : ir.cfg.maxCallDepth < 2 ^ 63 := Nat.lt_trans hwf.callDepth_lt (by decide)
  have hmax' : (theMc ir plan).cfg.maxCallDepth < 2 ^ 63 := by show plan.cfg.maxCallDepth < _; rw [hv.2]; exact hmax
  obtain ⟨arena0, o0, st0, v0, I0, F0, ef0, em0, e31, e30, e19, es0⟩ := Rt.inv
  have hsize : st.vm.frames.size < 2 ^ 63 := by
    have h1 := I0.room
    have h2 := ((stk ir plan base o0).off_bound st0.vm.frames.size).1
    rw [ef0] at h1 h2
    have := fb.isLt
    omega
  have hspl : (r (.GPR 31#5) s).toNat ≤ fb.toNat := by
    obtain ⟨G, on, L, -⟩ := hw
    have := g0.le
    rw [on.gpr, show Sy.G _ 31#5 = _ from L.sp, g0.lines.sp16]; omega
  -- a halt
  have fin : ∀ {code : ExitCode} {vm : VmState}, stepPackedIr ir sys st = .halt code vm → (code = .ok → AtExit ir st → 0 < st.vm.frames.size) →
      (∃ k m', StepN (oracleMachine H) k (s, .of st.vm) m' ∧ Observed env.ctx sp ra code vm m'.1) → Moved O ir plan H base sp ra fb st s :=
    fun hs hx ⟨k, m', run, ho⟩ => .inr ⟨_, _, k, m', hs, steps_pos X Rt.caller run hspl ho, run, hO.halted hs hz hx ho⟩
  have fin1 : ∀ {code : ExitCode} {vm : VmState}, stepPackedIr ir sys st = .halt code vm → code ≠ .ok → Go s (Observed env.ctx sp ra code vm) → Moved O ir plan H base sp ra fb st s :=
    fun hs hc ⟨k, t, run, ho⟩ => fin hs (fun e => absurd e hc) ⟨k, (t, .of st.vm), stepN_oracle H _ run, ho⟩
  by_cases hcu : st.vm.cu ≤ 0
  · refine fin1 (stepPackedIr_cu_le_zero ir sys st hcu) (by decide) ?_
    refine Go.trans (leave_loop C X.img g0 tok.word.opc (by decide) (.inl hcu) hw) fun u hu => Go.trans (halt_run halts g0 (code := .outOfCompute) (vm := st.vm) (.inl ⟨rfl, rfl⟩) (fun _ => by decide) (paid_other (by decide)).symm hu) fun u2 h2 =>
      Setting.leave X X.cov.fits.epilogue.2.1 Rt.caller g0 (k := 1) h2
  -- the decoded word
  have decode : ∀ {f : Fields}, WordAt (image ir plan) q f → f.opc ≠ 0 → f.dst.toNat < 11 → (((f.opc &&& coldFlagReg) == 0) = false → f.src.toNat < 11) →
      Go s (fun t => ∃ G', AtOp ir.version env sps fb lr dep E base (image ir plan) HL st.vm.mem (regOf st.vm) st.vm.pc 2#64 rf (st.vm.cu - 1).toBitVec rd q f (Tf ir plan (lid (coreN ir plan) 5) + 1) G' t) := by
    intro f hW h0 hd hs
    obtain ⟨G, on, L, h1, h15, Hd⟩ := hw
    exact to_decode C X.img g0 on L h1 Hd (by decide) hcu h15 hW h0 hd hs
  have hi : Interior ir st := ⟨hlt, hl⟩
  -- a word without an instruction
  have blank : textTok ir st.vm.pc = emptyWord → ∀ {vm : VmState}, stepPackedIr ir sys st = .halt .invalidCallTarget vm → vm.regs = st.vm.regs → vm.pc = st.vm.pc → vm.cu = st.vm.cu - 1 → Moved O ir plan H base sp ra fb st s := by
    intro ht vm hs h1 h2 h3
    refine fin1 hs (by decide) ?_
    have hW := tok.word
    rw [ht, show unpackColdWord emptyWord.1 = ⟨coldOpcEmpty, 0, 0, 0, 0⟩ from unpack_packColdWord _ _ _ _ _ zero16 zero16] at hW
    refine Go.trans (decode hW (by decide) (show (0 : UInt8).toNat < 11 by decide) (fun _ => show (0 : UInt8).toNat < 11 by decide)) fun u ⟨G, A⟩ => ?_
    refine Go.trans (empty_word C M g0 rfl A) fun u2 h2' => ?_
    refine Go.trans (midhalt_run M g0 (vm := vm) (.inr (.inl ⟨.inl rfl, rfl⟩)) (by rw [show regOf vm = regOf st.vm from by unfold regOf; rw [h1], h2, h3]; exact h2')) fun u3 h3' => ?_
    exact Setting.leave X Fx.2.2.2.1 Rt.caller g0 (k := 5) h3'
  -- on at another slot, with the memory and the frames as they are
  have onward : ∀ {st' : PackedIrState} {HL' : HostLayout}, stepPackedIr ir sys st = .cont st' → HL'.flatPtr = HL.flatPtr → st'.vm.frames = st.vm.frames → 11 ≤ st'.vm.regs.size →
      st'.coldMidBlock = (!ir.isLeader st'.vm.pc) → st'.vm.pc ≤ ir.numSlots → HostSide.of st'.vm = .of st.vm →
      (st'.vm.mem.stack.data.size = st.vm.mem.stack.data.size ∧ st'.vm.mem.stack.writable = st.vm.mem.stack.writable) →
      OGo H (.of st.vm) s (Cold ir.version env sps fb lr dep E base (image ir plan) HL' st'.vm.mem (regOf st'.vm) st'.vm.pc 2#64 rf st'.vm.cu.toBitVec rd (Tf ir plan (lid (coreN ir plan) 15))) → Moved O ir plan H base sp ra fb st s := by
    intro st' HL' hs e1 e2 e3 e4 e5 e6 e7 ⟨k, t, run, hc⟩
    obtain ⟨k2, t2, run2, S⟩ := go_on (H := H) X hO hcr TT (st := st') (by rw [e2]; exact Rt.layout e1) e3 e4 e5 (.of st.vm) hc
    exact .inl ⟨st', _, t2, hs, by rw [e6]; exact run.trans run2, e7, by rw [e6]; exact S⟩
  cases he : ir.getSlot st.vm.pc == .empty with
  | true =>
    refine blank (by unfold textTok; rw [he]; rfl) (vm := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) ?_ rfl rfl rfl
    unfold stepPackedIr
    simp only [hcu, Nat.not_le.mpr hlt, hcold, hl, he, Bool.not_false, Bool.and_self, ↓reduceIte]
  | false =>
  cases hd : decodeAtWithMode ir.version ir.rawText st.vm.pc ir.version.staticSyscalls with
  | error e =>
    refine blank (by unfold textTok; rw [he, hd]; rfl) (vm := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) ?_ rfl rfl rfl
    unfold stepPackedIr
    simp only [hcu, Nat.not_le.mpr hlt, hcold, hl, he, hd, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  | ok i =>
  have hword := TO.words _ hlt hl he i hd
  have hops : (IrOpView.ofInsn i).operandOk ir.version ir.numSlots st.vm.pc = true := (Bool.and_eq_true_iff.mp hword).1
  have hafter := (Bool.and_eq_true_iff.mp hword).2
  have hstep := text_step (sys := sys) hcu hi hcold he hd
  have htok : textTok ir st.vm.pc = midWord ir i := by unfold textTok; rw [he, hd]; rfl
  rw [htok] at tok
  -- the caller's own traps
  have trap : ∀ {code : ExitCode} {j : Nat} {k : UInt32} {vm : VmState} {ep : UInt32}, stepPackedIr ir sys st = .halt code vm → code ≠ .ok → vm.regs = st.vm.regs → vm.pc = st.vm.pc → vm.cu = st.vm.cu - 1 →
      ((j = 20 ∧ ep = (theMc ir plan).epOk) ∨ ((j = 22 ∨ j = 24) ∧ ep = (theMc ir plan).epInvalidCall) ∨ (j = 23 ∧ ep = (theMc ir plan).epCallDepth)) → ep = fid plan k → Placed ir plan k (fun b => emitEpEntry (fid plan 14) b code) →
      Go s (Cold ir.version env sps fb lr dep E base (image ir plan) HL st.vm.mem (regOf st.vm) st.vm.pc 2#64 rf (st.vm.cu - 1).toBitVec rd (Tf ir plan (lid (coreN ir plan) j))) → Moved O ir plan H base sp ra fb st s := by
    intro code j k vm ep hs hc h1 h2 h3 hj hk hp go
    refine fin1 hs hc (Go.trans go fun u hu => ?_)
    refine Go.trans (midhalt_run M g0 (vm := vm) hj (by rw [show regOf vm = regOf st.vm from by unfold regOf; rw [h1], h2, h3]; exact hu)) fun u3 h3' => ?_
    rw [hk] at h3'
    exact Setting.leave X hp Rt.caller g0 h3'
  by_cases hst : Stays ir i
  · have keep : ∀ {st' : PackedIrState}, stepPackedIr ir sys st = .cont st' → TextStep ir plan st st' ∧ HostSide.of st'.vm = .of st.vm := fun hs => stays_step (sys := sys) hst hops hlt (hstep ▸ hs)
    rcases easy_text hword hst with ⟨hr, hs⟩ | ⟨d, rfl, h0⟩ | ⟨-, hj⟩ | ⟨t, rfl, ht, hv'⟩
    · -- a straight-line instruction
      obtain ⟨tok0, he0⟩ := Option.isSome_iff_exists.mp hs
      have etok : midWord ir i = tok0 := by unfold midWord encodeColdMidInsn; rw [he0]
      rw [etok] at tok
      have ht : ColdTok ir.version tok0 := .insn hr he0
      have run := word_run (g := .of st.vm) X.serves C X.img g0 (Setting.helps X) rfl hwf.noGaps ht (by omega) (by decide) tok hcu true hw
      have est : stepToken ir sys tok0 st true = stepPackedIr ir sys st := by
        have e1 : ({ st with coldMidBlock := true } : PackedIrState) = st := by cases st; simp only at hcold; subst hcold; rfl
        rw [hstep]
        simp only [stepToken, hcu, ↓reduceIte, e1]
        rw [decode_encodeColdInsn _ _ (hr.fits he0) he0]
      rw [est] at run
      cases ho : stepPackedIr ir sys st with
      | cont st' =>
        rw [ho] at run
        obtain ⟨T1, side⟩ := keep ho
        obtain ⟨K, -, -⟩ := straight_kept (sys := sys) he0 (hstep ▸ ho)
        obtain ⟨k, t, r1, HL', e1, hc⟩ := run
        have lay := Trjitt.Backend.Arm64SlowMem.layout_flat K.layout .stack
        exact onward (HL' := HL') ho e1 K.frames (Nat.le_trans hz (Nat.le_of_eq K.size.symm)) T1.cold T1.le side ⟨lay.2.1, lay.2.2⟩ (OGo.trans ⟨k, t, r1, hc⟩ fun u hu => (again_run C.next g0 hu).lift.mono fun u2 h2 => by
          rwa [ite_eq_left ⟨by rw [mid_some hcr.1]; rfl, rfl⟩] at h2)
      | halt code vm =>
        rw [ho] at run
        obtain ⟨k, t, r1, h1, h2, h3, HL', j, hj, hc⟩ := run
        exact fin ho (fun e => by subst e; rcases hj with ⟨a, -⟩ | ⟨a, -⟩ <;> cases a) (show ∃ k m', StepN (oracleMachine H) k (s, .of st.vm) m' ∧ Observed env.ctx sp ra code vm m'.1 from by
          have hcode : code = .outOfCompute ∨ code = .divByZeroOrOverflow ∨ code = .accessViolation := by
            rcases hj with ⟨a, -⟩ | ⟨a, -⟩
            · exact .inr (.inr a)
            · exact .inr (.inl a)
          obtain ⟨k2, t2, r2, ho2⟩ := Go.trans (halt_run (md := 2#64) halts g0 (code := code) (vm := vm) (j := j) (by
              rcases hj with ⟨a, b⟩ | ⟨a, b⟩
              · exact .inr (.inl ⟨a, b⟩)
              · exact .inr (.inr ⟨a, b⟩)) (fun _ => by decide) (paid_other (by decide)).symm (by rw [show regOf vm = regOf st.vm from by unfold regOf; rw [h1], h2]; exact hc)) fun u hu => Leaving.halts X hcode Rt.caller g0 hu
          exact ⟨_, (t2, .of st.vm), r1.trans (stepN_oracle H _ r2), ho2⟩)
      | contSpan => rw [ho] at run; obtain ⟨_, _, _, hc⟩ := run; exact hc.elim
      | haltSpan => rw [ho] at run; obtain ⟨_, _, _, hc⟩ := run; exact hc.elim
    · -- `ja`
      have hs : stepPackedIr ir sys st = .cont (PackedIrState.clearWins { st.vm with cu := st.vm.cu - 1, pc := jumpTargetPc st.vm.pc d } (!ir.isLeader (jumpTargetPc st.vm.pc d))) := hstep.trans rfl
      obtain ⟨T1, side⟩ := keep hs
      have hW := tok.word
      rw [show (midWord ir (.ja d)).1 = packColdWord coldOpcJa 0 0 d 0 from rfl, unpack_packColdWord _ _ _ _ _ zero16 zero16] at hW
      refine onward hs rfl rfl hz T1.cold T1.le side ⟨rfl, rfl⟩ (Go.trans (decode hW (show coldOpcJa ≠ 0 by decide) (show (0 : UInt8).toNat < 11 by decide) (fun _ => show (0 : UInt8).toNat < 11 by decide)) fun u ⟨G, A⟩ => ?_).lift
      exact ja_word C M g0 rfl h0 (by omega) A
    · -- a conditional branch
      obtain ⟨w32, c, d, x, y, hp, h0⟩ := hj st.vm
      obtain ⟨W, hv''⟩ := jcc_parts (p := ir) sys hp hops (isE := fun q => q < ir.numSlots && ir.getSlot q == .empty)
      have hs := hstep.trans hv''
      obtain ⟨T1, side⟩ := keep hs
      refine onward hs rfl rfl hz T1.cold T1.le side ⟨rfl, rfl⟩ (Go.trans (decode tok.word (fun h => ?_) W.dst (fun h => W.src (by simpa using h))) fun u ⟨G, A⟩ => ?_).lift
      · have := W.opc; rw [h] at this; cases w32 <;> exact absurd this (by decide)
      · exact jcc_word C M g0 W (fun _ => h0) (by omega) A
    · -- a call of a slot without an instruction
      have e32 : t.toUInt32.toNat = t := X64SliceSim.toUInt32_toNat_of_lt ht
      refine blank (htok.trans ?_) (vm := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) (hstep.trans ?_) rfl rfl rfl
      · show (if (decide (t ≥ ir.numSlots) || (decide (t < ir.numSlots) && ir.getSlot t == .empty)) = true then _ else _) = _
        refine ite_eq_left ?_
        rcases Bool.or_eq_true _ _ ▸ hv' with h | h
        · rw [h]; rfl
        · rw [h, Bool.and_true]; by_cases hx : t < ir.numSlots
          · rw [decide_eq_true hx, Bool.or_true]
          · rw [decide_eq_true (Nat.le_of_not_lt hx)]; rfl
      · simp only [IrOpView.ofInsn, stepOpView, e32, hv', ↓reduceIte]
  -- calls, returns and syscalls
  have hd63 : st.vm.frames.size < 2 ^ 63 := hsize
  have called_step : ∀ {tgt : Nat}, stepPackedIr ir sys st = .cont (called ir st tgt (!ir.isLeader tgt)) → tgt < ir.numSlots → ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth → afterB ir (st.vm.pc + 1) = true →
      Go s (CallAt ir.version env sps fb lr dep E base (image ir plan) HL st.vm.mem (regOf st.vm) (st.vm.cu - 1).toBitVec (fixedFrame4K plan.version plan.cfg) (st.vm.pc + 1) tgt (Tf ir plan (lid (coreN ir plan) 18))) → Moved O ir plan H base sp ra fb st s := by
    intro tgt hs htgt hx ha ⟨k, t, run, hc⟩
    obtain ⟨k2, t2, run2, S⟩ := call_out (H := H) X hcr TT Rt hz htgt hx (after_le ha hlt) hc (.of st.vm)
    exact .inl ⟨_, _, t2, hs, (stepN_oracle H _ run).trans run2, ⟨rfl, rfl⟩, S⟩
  cases i with
  | exit =>
    have hW := tok.word
    rw [show (midWord ir .exit).1 = packColdWord coldOpcExit 0 0 0 0 from rfl, unpack_packColdWord _ _ _ _ _ zero16 zero16] at hW
    obtain ⟨k, u, run, q⟩ := Go.trans (decode hW (by decide) (show (0 : UInt8).toNat < 11 by decide) (fun _ => show (0 : UInt8).toNat < 11 by decide)) fun u ⟨G, A⟩ => exit_word C M g0 rfl hd63 hdep A
    rcases q with ⟨h0, q⟩ | ⟨h0, G, on, o⟩
    · have hs : stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } := hstep.trans (by
        simp only [IrOpView.ofInsn, stepOpView, h0, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte])
      obtain ⟨_, -, -, -, Hd⟩ := id q
      obtain ⟨k2, t, run2, ho, kept⟩ := Setting.text_exit X hcr (vm := { st.vm with cu := st.vm.cu - 1 }) Rt.caller g0 q
      have r3 := stepN_oracle H (.of st.vm) (run.trans run2)
      exact .inr ⟨_, _, _, _, hs, steps_pos X Rt.caller r3 hspl ho, r3, hO.exit X.wf Hd.host kept ho⟩
    · have hs : stepPackedIr ir sys st = .cont { returned st st.vm.frames.back! with coldMidBlock := !ir.isLeader st.vm.frames.back!.returnPc } := by
        rw [hstep]
        simp only [IrOpView.ofInsn, stepOpView, gt_iff_lt, h0, ↓reduceIte, Bool.true_and]; rfl
      obtain ⟨bh, wh, ph, xh⟩ := (X.cov.fits.ret hic).word X.cov.fits
      have al : Aligned (Sy.G ⟨G, noF, u.mem⟩ 31#5) 4 := by rw [show Sy.G _ 31#5 = _ from o.sp]; exact g0.align
      obtain ⟨k2, t, run2, U⟩ := calleeRet_host (⟨on.err, wh, ph, on.at'⟩ : Arm64OpSimAlu.Here base (image ir plan) bh (fidWord ir plan 11) u) xh (align_of on al)
      -- the frame pointer is stale here, and the helper loads the caller's
      let tp := topOf HL (fixedFrame4K plan.version plan.cfg) (regOf st.vm 10)
      let v := w (.GPR 20#5) tp u
      have rv : ∀ rn : BitVec 5, rn ≠ 20#5 → r (.GPR rn) v = r (.GPR rn) u := fun rn h => r_of_w_different (by simp [h])
      have mv : v.mem = u.mem := by simp only [v, ArmState.mem_w_eq_mem]
      have pv : v.program = u.program := by simp only [v, w_program]
      have onv : On base (image ir plan) (fidWord ir plan 11) ⟨up G 20#5 tp, noF, v.mem⟩ v := by
        refine ⟨(r_of_w_different (by decide)).trans on.err, ⟨loadedArm64_of_program_eq on.at'.1 pv, (r_of_w_different (by decide)).trans on.at'.2⟩, fun rn => ?_, fun _ _ h => (by cases h), rfl⟩
        by_cases e : rn = 20#5
        · subst e; exact r_of_w_same.trans (show up G 20#5 tp 20#5 = tp from ite_eq_left rfl).symm
        · exact (rv rn e).trans ((on.gpr rn).trans (up_ne _ _ e).symm)
      have ov := o.congr g0 (G1 := up G 20#5 tp) ((Same.refl _ _).up (by decide) _) mv
      obtain ⟨arena, o', I, F, -⟩ := Rt.back onv ov (show up G 20#5 tp 20#5 = tp from ite_eq_left rfl)
      have Uv : Unwound v t := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := U
        have rd : ∀ (n : Nat) (a : BitVec 64), read_mem_bytes n a v = read_mem_bytes n a u := read_mem_bytes_of_mem_eq mv
        have r31 := rv 31#5 (by decide)
        exact ⟨a1.trans (rv _ (by decide)).symm, a2, a3.trans pv.symm, a4.trans mv.symm, by rw [r31]; exact a5, by rw [rv _ (by decide)]; exact a6, by rw [r31, rd]; exact a7, by rw [r31, rd]; exact a8,
          by rw [r31, rd]; exact a9, by rw [r31, rd]; exact a10, by rw [r31, rd]; exact a11, by rw [r31, rd]; exact a12, fun rn h => (a13 rn h).trans (rv rn (fun e => h (by rw [e]; decide))).symm⟩
      have rel : Boundary v st (0 + 1) := ov.boundary onv rfl
      have cal : Caller env.ctx sp ra fb v.mem := Rt.callerAt X ov.held
      have run' := (stepN_oracle H (.of st.vm) run).trans (stepN_oracle H (.of st.vm) run2)
      have size' : 11 ≤ (returned st st.vm.frames.back!).vm.regs.size := by
        show 11 ≤ (VmState.setReg _ _ _).regs.size
        simp only [VmState.setReg, Array.size_set!]
        exact hz
      have B := F.last h0
      rw [hic] at I
      -- the slot returned to
      have place : (returned st st.vm.frames.back!).vm.pc ≤ ir.numSlots ∧ ((returned st st.vm.frames.back!).vm.pc < ir.numSlots → ir.isLeader st.vm.frames.back!.returnPc = true) := by
        cases ho : o' (st.vm.frames.size - 1) with
        | true => rw [ho] at B; exact (show _ ∧ _ from B).2
        | false =>
          rw [ho] at B
          obtain ⟨i, S⟩ : ∃ i, RetSite ir plan _ i := B
          have hb := X.cov.leads S.lt
          have e : (returned st st.vm.frames.back!).vm.pc = plan.blocks[i]!.endPc.toNat := S.stop.symm
          obtain ⟨q, hq, hc⟩ := S.call
          have hqn : q < ir.numSlots := by have := hb.le; have := S.stop; omega
          have := after_le (TO.calls q hqn hc) hqn
          rw [hq] at this
          exact this
      have conclude : (∃ k2 t2, StepN (oracleMachine H) k2 (t, .of st.vm) (t2, .of st.vm) ∧ Stands O ir plan H base sp ra fb (InText ir plan env base sp ra fb) (returned st st.vm.frames.back!) (t2, .of st.vm)) → Moved O ir plan H base sp ra fb st s := by
        rintro ⟨k3, t2, run3, S⟩
        refine .inl ⟨_, _, t2, hs, run'.trans run3, ⟨rfl, rfl⟩, ?_⟩
        rcases Nat.lt_or_ge (returned st st.vm.frames.back!).vm.pc ir.numSlots with hp | hp
        · rw [place.2 hp]; exact S
        · exact stands_end X hO (Nat.le_antisymm place.1 hp) _ S
      cases ho : o' (st.vm.frames.size - 1) with
      | true =>
        rw [ho] at B
        exact conclude (resumed_stands (H := H) X hO TT (resumed_of I F hic hcr h0 ho (show _ ∧ _ from B).2 cal size' rel (loadedArm64_of_program_eq onv.at'.1 Uv.program) Uv hz) _)
      | false =>
        rw [ho] at B
        obtain ⟨i, S⟩ : ∃ i, RetSite ir plan _ i := B
        obtain ⟨b', w', z', x'⟩ := S.pop
        obtain ⟨cfgS, -, hp⟩ := X.cov.plan_eq
        obtain ⟨k3, t3, r3, hb3, ha3, I3, hm3⟩ := return_tail (n := 0) hz rel onv.at'.1 I h0 Uv ho (S.addr hp hwf.numSlots_lt base) (fetch_emitted_word w' (by omega) x' onv.at'.1)
        have L : Live ir plan env base sp ra fb (returned st st.vm.frames.back!) 0 (behind ir plan i) t3 :=
          ⟨hb3, by rw [show behind ir plan i - 1 + 1 = behind ir plan i by omega] at ha3; exact ha3, ⟨arena, o', by rw [hic]; exact I3, F.pop⟩, by rw [hm3]; exact cal, size', rfl⟩
        obtain ⟨k4, t4, r4, S4⟩ := last_moves (W := InText ir plan env base sp ra fb) X hO (m := (t3, .of st.vm)) S.lt (fun hp => .next reach (by
          have := hs; rw [place.2 hp] at this; exact this)) S.stop.symm L
        exact conclude ⟨_, t4, (stepN_oracle H _ r3).trans r4, S4⟩
  | callImm t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hafter
    have e32 : t.toUInt32.toNat = t := X64SliceSim.toUInt32_toNat_of_lt hafter.1
    have hv' : (decide (t ≥ ir.numSlots) || ir.getSlot t == .empty) = false := by
      simp only [Stays, e32, Bool.not_eq_true] at hst; exact hst
    have htn : t < ir.numSlots := by simpa using (Bool.or_eq_false_iff.mp hv').1
    have hW := tok.word
    have en : (midWord ir (.callImm t)).1 = packColdWord coldOpcCallImm 0 0 0 t.toUInt32 := by
      show (if (decide (t ≥ ir.numSlots) || (decide (t < ir.numSlots) && ir.getSlot t == .empty)) = true then _ else _ : UInt64 × Option UInt64).1 = _
      rw [decide_eq_true htn, Bool.true_and, hv']; rfl
    rw [en, unpack_packColdWord _ _ _ _ _ zero16 zero16] at hW
    obtain ⟨k, u, run, q⟩ := Go.trans (decode hW (show coldOpcCallImm ≠ 0 by decide) (show (0 : UInt8).toNat < 11 by decide) (fun _ => show (0 : UInt8).toNat < 11 by decide)) fun u ⟨G, A⟩ =>
      callImm_word C M g0 rfl (by show ir.numSlots < _; omega) (by show t.toUInt32.toNat < ir.numSlots; rw [e32]; exact htn) hmax' hd63 hdep A
    rw [show (theMc ir plan).cfg.maxCallDepth = ir.cfg.maxCallDepth from by show plan.cfg.maxCallDepth = _; rw [hv.2]] at q
    rcases q with ⟨hx, q⟩ | ⟨hx, q⟩
    · refine trap (code := .callDepthExceeded) (vm := { st.vm with cu := st.vm.cu - 1 }) (hstep.trans ?_) (by decide) rfl rfl rfl (.inr (.inr ⟨rfl, rfl⟩)) (k := 4) rfl Fx.2.2.1 ⟨k, u, run, q⟩
      simp only [IrOpView.ofInsn, stepOpView, e32, hv', hx, Bool.false_eq_true, ↓reduceIte]
    · refine called_step (tgt := t) (hstep.trans ?_) htn hx hafter.2 ⟨k, u, run, ?_⟩
      · simp only [IrOpView.ofInsn, stepOpView, e32, hv', hx, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; rfl
      · rw [show (t.toUInt32).toNat = t from e32] at q; exact q
  | callReg rg =>
    have hr : rg.toNat < 11 := by simpa [IrOpView.ofInsn, IrOpView.operandOk, rregOk] using hops
    have hW := tok.word
    rw [show (midWord ir (.callReg rg)).1 = packColdWord coldOpcCallReg rg 0 0 0 from rfl, unpack_packColdWord _ _ _ _ _ (by omega) zero16] at hW
    obtain ⟨k, u, run, q⟩ := Go.trans (decode hW (show coldOpcCallReg ≠ 0 by decide) hr (fun _ => show (0 : UInt8).toNat < 11 by decide)) fun u ⟨G, A⟩ =>
      callReg_word C M g0 rfl (by show ir.numSlots < _; omega) hmax' hd63 hdep A
    rw [show (theMc ir plan).cfg = ir.cfg from hv.2, show regOf st.vm (⟨coldOpcCallReg, rg, 0, 0, 0⟩ : Fields).dst.toNat = st.vm.getReg rg from regOf_get _ _] at q
    have hg0 : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg rg = st.vm.getReg rg := rfl
    rcases q with ⟨hx, q⟩ | ⟨hx, h1, q⟩ | ⟨hx, h1, h2, q⟩
    · refine trap (code := .callDepthExceeded) (vm := { st.vm with cu := st.vm.cu - 1 }) (hstep.trans ?_) (by decide) rfl rfl rfl (.inr (.inr ⟨rfl, rfl⟩)) (k := 4) rfl Fx.2.2.1 ⟨k, u, run, q⟩
      simp only [IrOpView.ofInsn, stepOpView, hx, ↓reduceIte]
    · refine trap (code := .invalidCallTarget) (vm := { st.vm with cu := st.vm.cu - 1 }) (hstep.trans ?_) (by decide) rfl rfl rfl (.inr (.inl ⟨.inr rfl, rfl⟩)) (k := 5) rfl Fx.2.2.2.1 ⟨k, u, run, q⟩
      simp only [IrOpView.ofInsn, stepOpView, hx, ↓reduceIte, hg0]
      by_cases hlo : st.vm.getReg rg < ir.cfg.textVaddr
      · simp only [hlo, ↓reduceIte]
      · have hh : ir.numSlots ≤ _ := h1.resolve_left hlo
        simp only [hlo, ↓reduceIte, ge_iff_le, hh]
    · have h2 : (st.vm.getReg rg - ir.cfg.textVaddr).toNat / 8 < ir.numSlots := h2
      have h2' : ¬ ir.numSlots ≤ (st.vm.getReg rg - ir.cfg.textVaddr).toNat / 8 := Nat.not_le.mpr h2
      refine called_step (hstep.trans ?_) h2 hx hafter ⟨k, u, run, by rw [hv.2]; exact q⟩
      simp only [IrOpView.ofInsn, stepOpView, hx, ↓reduceIte, hg0, h1, ge_iff_le, h2']; rfl
  | callSyscall hash =>
    simp only [Bool.and_eq_true] at hafter
    obtain ⟨hsc, haf⟩ := hafter
    have haf := after_le haf hlt
    have hW := tok.word
    rw [show (midWord ir (.callSyscall hash)).1 = packColdWord coldOpcCallSys 0 0 0 hash from rfl, unpack_packColdWord _ _ _ _ _ zero16 zero16] at hW
    obtain ⟨k, u, run, G, ks, A⟩ := Go.trans (decode hW (show coldOpcCallSys ≠ 0 by decide) (show (0 : UInt8).toNat < 11 by decide) (fun _ => show (0 : UInt8).toNat < 11 by decide)) fun u ⟨G, A⟩ => sys_word C M g0 hsc rfl A
    have lines := g0.lines
    have g1 := g0.lo
    have g2 := g0.le
    have g3 := g0.hi
    have u31 : r (.GPR 31#5) u = sps - 16#64 := (A.on.gpr _).trans A.sp
    have help := X.cov.fits.syscallHelper (base := base) (by rw [hv.2]; exact hwf.noGaps) hsc A.on.at'.1
    rw [hv.1] at help
    obtain ⟨k4, t4, g', r4, B⟩ := syscallHelper (vm := syscallVm st) (hash := hash) H base (fidWord ir plan 10) fb.toNat (fixedFrame4K ir.version plan.cfg) u A.on.at'.2 A.on.err
      (align_of A.on (by rw [show Sy.G _ 31#5 = _ from A.sp]; exact g0.align16)) help X.wf A.held.host.mapped A.held.host.fixed hz A.held.host.ready
      ((A.on.gpr _).trans A.ctx) (congrArg BitVec.toNat ((A.on.gpr _).trans A.fb)) (by rw [u31, lines.sp16]; omega) (by rw [u31, lines.sp16]; omega) (by omega)
      (fun k => (A.on.gpr _).trans ((A.regs k.val k.isLt).trans (by
        unfold regOf; rfl))) ((A.on.gpr _).trans A.cu) (by
        rw [show r (.GPR xTmp1) u = _ from (A.on.gpr _).trans A.hash]
        apply BitVec.eq_of_toNat_eq
        have := hash.toBitVec.isLt
        simp only [BitVec.toNat_setWidth]; omega)
    have e16 := lines.sp16
    have t31 : r (.GPR 31#5) t4 = sps - 16#64 := B.sp.trans u31
    have pair : Memory.read_bytes 16 (sps - 16#64) t4.mem = two lr (BitVec.ofNat 64 st.vm.pc) := by
      refine (read_keep (by decide) (by omega) fun x a b => ?_).trans A.pair
      exact B.above x (by rw [u31]; exact a) (by omega) (.inl (by omega))
    have on4 := On.start B.err (⟨loadedArm64_of_program_eq A.on.at'.1 B.prog, by rw [B.pc, A.on.gpr]; exact A.ret⟩ : AtWord base (image ir plan) ks t4)
    obtain ⟨k5, t5, r5, G5, s5, l5, e5, q5⟩ := sys_back g0 A.code on4 t31 pair
    have code4 : r (.GPR 13#5) t4 = BitVec.setWidth 64 (env.exitCode t4) := B.code
    have res := B.result
    have side := B.side
    unfold SyscallResult at res
    have es : stepOpView ir sys (IrOpView.ofInsn (.callSyscall hash)) st true = (match sys hash (syscallVm st) with
        | .cont vm' => .cont (PackedIrState.clearWins vm' (!ir.isLeader vm'.pc))
        | .halt c vm' => .halt c { vm' with pc := st.vm.pc }) := by
      simp only [IrOpView.ofInsn, stepOpView, Bool.true_and]; rfl
    have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([13#5, 14#5, 30#5, 31#5] : List (BitVec 5)) ∧ k.val.toUInt8.toNat = k.val := by decide
    -- the registers and the meter behind the helper
    have rel5 : ∀ {G' : Regs} {j : Nat} {u5 : ArmState} {vm' : VmState} {pc' : Nat}, On base (image ir plan) j ⟨G', noF, t4.mem⟩ u5 → Same [13#5, 14#5, 30#5, 31#5] (here t4).G G' → CtxHolds env vm' t4 →
        Boundary u5 { vm := { vm' with pc := pc' } } 0 := by
      intro G' j u5 vm' pc' on5 s5 hc
      refine ⟨on5.err, (on5.gpr _).trans ((s5 _ (by decide)).trans (B.cu.trans (hc.2.trans (BitVec.sub_zero _).symm))), fun k => (on5.gpr _).trans ((s5 _ (key k).1).trans ((B.regs k).trans ((hc.1 k.val k.isLt).trans ?_)))⟩
      show _ = (VmState.getReg { vm' with pc := pc' } k.val.toUInt8).toBitVec
      unfold VmState.getReg
      rw [(key k).2]
    have above5 : ∀ x : BitVec 64, sps.toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < fb.toNat ∨ fb.toNat + 160 ≤ x.toNat) → t4.mem x = E x := fun x h1 h2 h3 =>
      (B.above x (by rw [u31, lines.sp16]; omega) h2 h3).trans (A.held.above x h1 h2 h3)
    have cal5 : Caller env.ctx sp ra fb t4.mem := Caller.congr Rt.caller fun x a b => above5 x (by omega) (by omega) (.inr (by omega))
    cases hans : sys hash (syscallVm st) with
    | cont vm' =>
      rw [hans] at res es
      obtain ⟨hec, hholds, L', hmap, hfix, hstk⟩ := res
      obtain ⟨hwf', hpc', hfr⟩ := X.sysWf.pcWf hash (syscallVm st) vm' hz hans
      have hpc' : vm'.pc = st.vm.pc + 1 := hpc'
      have hg' : g' = .of vm' := side vm' hans
      subst hg'
      obtain ⟨hz13, h13, on5⟩ := (q5.resolve_right fun h => h.1 (code4.trans (by rw [hec]; rfl)))
      have m5 : t5.mem = t4.mem := on5.mem
      have old5 : ∀ rn, rn ∉ ([13#5, 14#5, 30#5, 31#5] : List (BitVec 5)) → r (.GPR rn) t5 = r (.GPR rn) t4 := fun rn h => (on5.gpr rn).trans (s5 rn h)
      let st' : PackedIrState := PackedIrState.clearWins vm' (!ir.isLeader vm'.pc)
      have I' : MemInv ir.version (arenaOf arena0 L' st'.vm.mem) env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o0) st' t5 := by
        refine memInv_rehost (st' := st') I0 ⟨hfix A.held.host.fixed, hmap.frame (fun _ _ a _ _ => congrFun m5 a) (fun _ _ => congrFun m5 _), (B.tables hmap).congr (fun x _ _ => congrFun m5 x), B.ready.congr X.wf (fun x _ => congrFun m5 x)⟩
          (hstk.trans es0.symm) (hfr.trans ef0.symm) (fun x h1 h2 h3 => (congrFun m5 x).trans ((above5 x (by rw [← e31]; exact h1) h2 h3).trans (congrFun em0 x).symm)) ?_ ?_
        · intro rn hrn
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
          rcases hrn with rfl | rfl | rfl | rfl | rfl
          · exact (old5 _ (by decide)).trans ((B.gpr _ (by simp)).trans ((A.on.gpr _).trans (A.ctx.trans (I0.inv.ctx.1.trans I0.site.ctx).symm)))
          · exact (old5 _ (by decide)).trans ((B.gpr _ (by simp)).trans ((A.on.gpr _).trans (A.dep.trans e19.symm)))
          · exact (old5 _ (by decide)).trans ((B.gpr _ (by simp)).trans ((A.on.gpr _).trans (A.fb.trans I0.inv.fp.symm)))
          · exact (on5.gpr _).trans (l5.trans e30.symm)
          · exact (on5.gpr _).trans (e5.trans e31.symm)
        · rw [old5 _ (by decide), B.top, show env.field64 t4 0x78 = L'.flatPtr .stack from hmap.flat_ptr .stack, show env.field64 t4 80 = (vm'.regs[10]!).toBitVec from hholds.1 10 (by decide), hv.1]
          rfl
      have place : st'.vm.pc ≤ ir.numSlots ∧ (st'.vm.pc < ir.numSlots → ir.isLeader st'.vm.pc = true) := by
        show vm'.pc ≤ _ ∧ (vm'.pc < _ → ir.isLeader vm'.pc = true)
        rw [hpc']; exact haf
      obtain ⟨k6, t6, r6, S⟩ := disp_stands (H := H) X hO hcr TT (st := st') on5.at' (rel5 on5 s5 hholds) I' (by show FramesOk ir plan o0 vm'.frames; rw [show vm'.frames = st.vm.frames from hfr]; exact F0) (by rw [m5]; exact cal5)
        (X.sysWf.pcWf _ (syscallVm st) _ hz hans).1 (fun hp => by show (!ir.isLeader vm'.pc) = false; rw [show ir.isLeader vm'.pc = true from place.2 hp]; rfl) (by show r (.GPR 13#5) t5 = BitVec.ofNat 64 vm'.pc; rw [on5.gpr, hpc']; exact h13) place (.of vm')
      exact .inl ⟨st', _, t6, hstep.trans es, (((stepN_oracle H _ run).trans r4).trans (stepN_oracle H _ r5)).trans r6, (X.sysWf.stack hans).2, S⟩
    | halt code vm' =>
      rw [hans] at res es
      obtain ⟨hec, hcode, hholds, _⟩ := res
      obtain ⟨hz13, h14, on5⟩ := (q5.resolve_left fun h => hec (zext32_eq_zero.mp ((show r (.GPR 13#5) t4 = _ from code4).symm.trans h.1)))
      refine fin (hstep.trans es) (fun _ ha => by
        simp only [AtExit, hcold, hl, hd, Bool.not_false, Bool.and_self, ↓reduceIte] at ha
        cases ha) ?_
      obtain ⟨kh, Ch⟩ := M.halts
      obtain ⟨-, ⟨ka, a0, a1⟩, -⟩ := halts_at Ch
      obtain ⟨c1, c2⟩ := lat_append.mp a1
      have hc := cal5.ctxHi
      have m5 : t5.mem = t4.mem := on5.mem
      have old5 : ∀ rn, rn ∉ ([13#5, 14#5, 30#5, 31#5] : List (BitVec 5)) → r (.GPR rn) t5 = r (.GPR rn) t4 := fun rn h => (on5.gpr rn).trans (s5 rn h)
      have c5 : G5 0#5 = env.ctx := (s5 _ (by decide)).trans ((B.gpr _ (by simp)).trans ((A.on.gpr _).trans A.ctx))
      have go : Go t5 (fun t => ∃ u, AtWord base (image ir plan) (fidWord ir plan 14) t ∧ r .ERR t = .None ∧ (∀ rn, r (.GPR rn) t = G5 rn) ∧ t.mem = u ∧ Side env.ctx st.vm.pc t4.mem u ∧
          Memory.read_bytes 4 (env.ctx + 96#64) u = env.exitCode t4) := by
        refine Go.trans ((on5.cast (j := ka) a0).run _ c1 ⟨trivial, trivial⟩) fun u6 h6 => Go.trans (h6.b c2.1) fun u7 h7 => ?_
        obtain ⟨b7, w7, z7, x7⟩ := Fx.2.2.2.2.word X.cov.fits
        have L7 : Arm64BranchHost.Link (Arm64Driver.fin ir plan).1 (Arm64Driver.fin ir plan).2 (fid plan 14) (fidWord ir plan 7) 1 (fidWord ir plan 14) 25 :=
          relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := fidWord ir plan 7) X.cov.reloc x7 rfl z7 (Nat.le_refl _) (by omega) (by decide)
        obtain ⟨k8, u8, r8, f8, a8⟩ := Arm64Walk.run_b (base := base) (⟨h7.err, w7, z7, h7.at'⟩ : Arm64OpSimAlu.Here base (image ir plan) b7 (fidWord ir plan 7) u7) x7 L7
        have Sd := Side.first (pc := st.vm.pc) (M := t4.mem) hc
        have em : u8.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 st.vm.pc) t4.mem := by
          refine f8.mem_eq_of_pure.trans (h7.mem.trans ?_)
          show Memory.write_bytes 8 (G5 0#5 + zeroExtend 64 24#12 <<< 3) (G5 14#5) t4.mem = _
          rw [c5, h14]; rfl
        refine ⟨k8, u8, r8, _, a8, f8.err, fun rn => (f8.gpr rn (by simp)).trans (h7.gpr rn), em, Sd, ?_⟩
        have ha : (env.ctx + 96#64).toNat = env.ctx.toNat + 96 := add_toNat (i := 96) (by omega)
        rw [read_keep (M := t4.mem) (by decide) (by omega) (fun x a b => Sd.out x (.inl (by omega))), ← read_state]; rfl
      obtain ⟨k6, t6, r6, mem6, ha6, he6, hg6, rfl, Sd, hx6⟩ := go
      obtain ⟨bC, E'⟩ := X.epilogue
      have hs := X.wf.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hs
      dsimp only at hs
      have rel6 : Boundary t6 { vm := { vm' with pc := st.vm.pc } } 0 := by
        have R := rel5 (pc' := st.vm.pc) on5 s5 hholds
        exact ⟨he6, (hg6 _).trans ((on5.gpr _).symm.trans R.2.1), fun k => (hg6 _).trans ((on5.gpr _).symm.trans (R.2.2 k))⟩
      obtain ⟨k7, t7, r7, hh, -⟩ := common_halt E' ha6 rel6 ((hg6 _).trans c5) ((hg6 _).trans ((s5 _ (by decide)).trans ((B.gpr _ (by simp)).trans ((A.on.gpr _).trans A.fb))))
        (Caller.congr cal5 fun x a b => Sd.out x (by omega)) hx6 Sd.halt
      exact ⟨_, (t7, g'), (((stepN_oracle H _ run).trans r4).trans (stepN_oracle H _ r5)).trans ((stepN_oracle H _ r6).trans (stepN_oracle H _ r7)),
        .of_haltWord hh hec fun hc' => by have h := hh; rw [hcode hc'] at h; exact h⟩
  | _ => exact absurd trivial hst

/-- **The stepper keeps what a program asks of it.** -/
theorem cold_of (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hB : ∀ i, i < plan.blocks.size → BrokeTo O ir plan H base sp ra fb i)
    (hH : ∀ {isl : Arm64Island} {i : Nat} {t : HotSt} {k : Nat} {st : PackedIrState} {m : ArmState × HostSide}, Guest ir sys st m.2 → AtSlice ir plan env base sp ra fb isl i t k st m.1 →
      checks ir plan i k ≠ [] → Headed O ir plan H base sp ra fb isl i t k st m)
    (hT : CallxLive ir plan → TextOk ir plan) :
    ColdTo O ir plan H base sp ra fb (InText ir plan env base sp ra fb) where
  broke := hB
  head := hH
  land hcr L g := landed_text X hcr (hT hcr).table L g
  back R g := resumed_stands X hO (hT R.callx).table R g
  text G h := text_moves X hO (hT h.callx) G.reach h

#trjitt_verify_axioms text_moves
#trjitt_verify_axioms cold_of

end Trjitt.Backend.Arm64Cold
