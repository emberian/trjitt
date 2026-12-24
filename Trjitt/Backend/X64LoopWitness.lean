import Trjitt.Backend.X64LiftedRun
import Trjitt.Backend.X64ColdFits

/-!
# A compiled loop

`Spin.spin_loop_run`: `add64 r1, -1; jne r1, 0, 0; exit`, a verified program whose first block
branches back to itself. For every nonzero counter and every meter from 0 up the image returns what the guest computes:
success with `2 n + 1` units used, or out of compute with an empty meter. Nothing is assumed about the size of the image.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64PlannerCover Trjitt.Backend.X64ColdFits
open Trjitt.Backend.X64MemBetween Trjitt.Backend.X64EntryLive

namespace Spin

/-- `0: add64 r1, -1; 1: jne r1, 0, 0; 2: exit`. -/
def text : ByteArray := ⟨#[0x07, 0x01, 0, 0, 0xff, 0xff, 0xff, 0xff, 0x55, 0x01, 0xfe, 0xff, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
abbrev plan : MachPlan := planOf ir

theorem shape : ir.getSlot 0 = .alu64Imm .add 1 (-1) ∧ ir.getSlot 1 = .jcc64Imm .ne 1 (-2) 0 ∧ ir.getSlot 2 = .exit ∧ ir.numSlots = 3 ∧
    ir.entryPc = 0 ∧ plan.hasCallReg = false ∧ plan.hasSyscalls = false := by decide +kernel

/-! The driver's state behind the hot code, evaluated. -/

theorem hot_code : (sHot ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 19 := by decide +kernel
theorem hot_shared : (sHot ir (drvInp plan)).sharedStubs.size ≤ 2 ^ 8 := by decide +kernel
theorem hot_stubs : (sHot ir (drvInp plan)).exitStubs.size ≤ 2 ^ 16 ∧ (sHot ir (drvInp plan)).faultStubs.size ≤ 2 ^ 16 ∧
    (sHot ir (drvInp plan)).faultDescs.size ≤ 2 ^ 16 := by decide +kernel
theorem hot_pool : (sHot ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 19 ∧ (sHot ir (drvInp plan)).coldRawPool.refs.size ≤ 2 ^ 19 := by decide +kernel
theorem hot_tasks : (sHot ir (drvInp plan)).coldDeopts.toList = [] := by decide +kernel
theorem descs : plan.coldOocDescs.size = 2 ∧ descOk ir plan.coldOocDescs[0]! = true ∧ descOk ir plan.coldOocDescs[1]! = true ∧
    descSpan plan.coldOocDescs plan.coldOocDescs.size ≤ 2 ^ 20 ∧ ir.numSlots + plan.blocks.size + plan.coldOocDescs.size < 2 ^ 30 := by decide +kernel

/-- `front_of_hot` for a hot code that queues no replay, with nothing left to evaluate. -/
theorem front_of_plain {ir : PackedIrProg} {plan : MachPlan} (h1 : plan.hasCallReg = false)
    (h3 : (sHot ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 19) (h4 : (sHot ir (drvInp plan)).sharedStubs.size ≤ 2 ^ 8)
    (h5 : (sHot ir (drvInp plan)).exitStubs.size ≤ 2 ^ 16 ∧ (sHot ir (drvInp plan)).faultStubs.size ≤ 2 ^ 16 ∧
      (sHot ir (drvInp plan)).faultDescs.size ≤ 2 ^ 16)
    (h6 : (sHot ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 19 ∧ (sHot ir (drvInp plan)).coldRawPool.refs.size ≤ 2 ^ 19)
    (h7 : (sHot ir (drvInp plan)).coldDeopts.toList = []) (h8 : ∀ j, j < plan.coldOocDescs.size → descOk ir plan.coldOocDescs[j]! = true)
    (h9 : descSpan plan.coldOocDescs plan.coldOocDescs.size ≤ 2 ^ 20) (h10 : plan.coldOocDescs.size ≤ 2 ^ 16)
    (h11 : ir.numSlots + plan.blocks.size + plan.coldOocDescs.size < 2 ^ 30) : ColdFront ir plan :=
  front_of_hot h1 h3 h4 h5 h6 (by rw [h7]; rfl) (by rw [h7]; decide) h8 h9 h10 h11

theorem front : ColdFront ir plan := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := descs
  refine front_of_plain shape.2.2.2.2.2.1 hot_code hot_shared hot_stubs hot_pool hot_tasks (fun j hj => ?_) d4 (by rw [d1]; decide) d5
  rw [d1] at hj
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact d2
  · exact d3

/-- A bound on the image, stated for any program so that the kernel compares no sizes of images. -/
theorem small_of {ir : PackedIrProg} {plan : MachPlan} (F : ColdFront ir plan) : 3 * (compileX64 ir plan).code.size < 2 ^ 31 := by
  have h := size_of_cold F
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have h' := finalize_size_le (wf_compiled (fits_of_cold F)) (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
  omega

theorem image_small : 3 * (compileX64 ir (planOf ir)).code.size < 2 ^ 31 := small_of (plan := planOf ir) front

theorem entered : (ir.getSlot ir.entryPc == .empty) = false := by decide +kernel

/-- The same bound as `checked_run` asks for it. -/
theorem under_of {n : Nat} (h : 3 * n < 2 ^ 31) : n < 2 ^ 31 - 4096 := by omega

/-- `lifted_covered` for a program under another name, so that the kernel compares no sizes of images. -/
theorem covered_of {q : PackedIrProg} (e : q = liftVerifiedProgramWithRaw prog text) (h : (q.getSlot q.entryPc == .empty) = false)
    (hs : 3 * (compileX64 q (planOf q)).code.size < 2 ^ 31) :
    X64ProgramSim.Covered q (planOf q) true ∧ ∀ i, i < (planOf q).blocks.size → X64ColdBroke.ColdOk q (planOf q) i := by
  subst e; exact lifted_covered verified (by decide +kernel) h hs

theorem covered : X64ProgramSim.Covered ir (planOf ir) true ∧ ∀ i, i < (planOf ir).blocks.size → X64ColdBroke.ColdOk ir (planOf ir) i :=
  covered_of rfl entered image_small

/-! ## The guest -/

theorem cu_sub_toInt (cu : Int64) (k : Nat) (fund : (k : Int) ≤ cu.toInt) :
    (cu - Int64.ofInt k).toInt = cu.toInt - k := by
  have hi := cu.toInt_lt
  have lo := cu.le_toInt
  rw [Int64.toInt_sub, Int64.toInt_ofInt_of_le (by omega) (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem cu_pos {cu : Int64} (fund : 1 ≤ cu.toInt) : ¬ cu ≤ 0 := by
  intro le
  have := Int64.le_iff_toInt_le.mp le
  rw [Int64.toInt_zero] at this
  omega

theorem step_hot {ir : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    (fund : 1 ≤ s.vm.cu.toInt) (inb : s.vm.pc < ir.numSlots) (hot : s.coldMidBlock = false) :
    stepPackedIr ir sys s =
      stepOpView ir sys (ir.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
  unfold stepPackedIr
  rw [ite_eq_right (cu_pos fund), ite_eq_right (Nat.not_le.mpr inb), hot]
  rfl

/-- `add64 r1, -1`. -/
theorem step_add (sys : SyscallHandler) {vm : VmState} (hw : RegsWf vm) (hpc : vm.pc = 0) (hcu : 1 ≤ vm.cu.toInt) :
    ∃ vm' : VmState, stepPackedIr ir sys { vm := vm } = .cont { vm := vm' } ∧ RegsWf vm' ∧ vm'.pc = 1 ∧ vm'.frames = vm.frames ∧
      vm'.cu = vm.cu - 1 ∧ vm'.getReg 1 = vm.getReg 1 - 1 := by
  obtain ⟨s0, -, -, hN, -⟩ := shape
  have e := step_hot (ir := ir) (sys := sys) (s := { vm := vm }) hcu (by show vm.pc < _; omega) rfl
  rw [show ir.getSlot ({ vm := vm } : PackedIrState).vm.pc = .alu64Imm .add 1 (-1) from by show ir.getSlot vm.pc = _; rw [hpc]; exact s0] at e
  simp only [stepOpView, evalAlu64] at e
  refine ⟨_, e, ?_, by show vm.pc + 1 = 1; rw [hpc], rfl, rfl, ?_⟩
  · show 11 ≤ (Array.set! _ _ _).size
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hw
  · refine (vmState_getReg_setReg_self { vm with cu := vm.cu - 1 } 1 _ (by show 1 < vm.regs.size; have := hw; unfold RegsWf at this; omega)).trans ?_
    show vm.getReg 1 + sext32To64 (-1) = _
    rw [show sext32To64 (-1) = (-1 : UInt64) by decide]
    exact (UInt64.sub_eq_add_neg _ _).symm

/-- `jne r1, 0, 0`. -/
theorem step_jne (sys : SyscallHandler) {vm : VmState} (hpc : vm.pc = 1) (hcu : 1 ≤ vm.cu.toInt) :
    stepPackedIr ir sys { vm := vm } = .cont { vm := { vm with cu := vm.cu - 1, pc := if vm.getReg 1 ≠ 0 then 0 else 2 } } := by
  obtain ⟨-, s1, -, hN, -⟩ := shape
  have e := step_hot (ir := ir) (sys := sys) (s := { vm := vm }) hcu (by show vm.pc < _; omega) rfl
  rw [show ir.getSlot ({ vm := vm } : PackedIrState).vm.pc = .jcc64Imm .ne 1 (-2) 0 from by show ir.getSlot vm.pc = _; rw [hpc]; exact s1] at e
  have hj : evalJcc64 .ne (vm.getReg 1) (sext32To64 0) = decide (vm.getReg 1 ≠ 0) := by
    rw [show sext32To64 0 = (0 : UInt64) by decide]
    show (vm.getReg 1 != 0) = _
    by_cases h : vm.getReg 1 = 0 <;> simp [h]
  refine e.trans ?_
  simp only [stepOpView, Bool.false_and]
  show PackedStepOutcome.cont { vm := { vm with cu := vm.cu - 1, pc := if evalJcc64 .ne (vm.getReg 1) (sext32To64 0) = true then jumpTargetPc vm.pc (-2) else vm.pc + 1 } } = _
  rw [hj, hpc, show jumpTargetPc 1 (-2) = 0 by decide]
  by_cases h : vm.getReg 1 = 0 <;> simp [h]

/-- `exit`, with no caller to return to. -/
theorem step_exit (sys : SyscallHandler) {vm : VmState} (hpc : vm.pc = 2) (hcu : 1 ≤ vm.cu.toInt) (hf : vm.frames = #[]) :
    stepPackedIr ir sys { vm := vm } = .halt .ok { vm with cu := vm.cu - 1 } := by
  obtain ⟨-, -, s2, hN, -⟩ := shape
  have e := step_hot (ir := ir) (sys := sys) (s := { vm := vm }) hcu (by show vm.pc < _; omega) rfl
  rw [show ir.getSlot ({ vm := vm } : PackedIrState).vm.pc = .exit from by show ir.getSlot vm.pc = _; rw [hpc]; exact s2] at e
  refine e.trans ?_
  simp only [stepOpView, hf]
  rfl

/-- **What the guest computes**: `n` rounds and `exit`, or as much of it as the meter pays for. -/
theorem guest_run (sys : SyscallHandler) : ∀ (n : Nat), 1 ≤ n → ∀ (cu : Nat) (vm : VmState), RegsWf vm → vm.pc = 0 → vm.frames = #[] →
    vm.cu.toInt = cu → (vm.getReg 1).toNat = n →
    ∃ (fuel : Nat) (code : ExitCode) (vmF : VmState), packedSemantics.runState ir sys fuel { vm := vm } = .halt code vmF ∧
      ((2 * n + 1 ≤ cu ∧ code = .ok ∧ vmF.cu.toInt = cu - (2 * n + 1 : Nat)) ∨ (cu < 2 * n + 1 ∧ code = .outOfCompute ∧ vmF.cu.toInt = 0)) := by
  have run : ∀ {f : Nat} {st st' : PackedIrState}, stepPackedIr ir sys st = .cont st' →
      packedSemantics.runState ir sys (f + 1) st = packedSemantics.runState ir sys f st' := fun h => by
    rw [PackedSemantics.runState]; simp only [packedSemantics, h]
  have dry : ∀ {st : PackedIrState}, st.vm.cu.toInt = 0 → packedSemantics.runState ir sys 1 st = .halt .outOfCompute st.vm := fun h =>
    runState_cu_le_zero ir sys _ (by rw [Int64.le_iff_toInt_le, h]; exact Int.le_refl _) 0
  have done : ∀ {st : PackedIrState} {code : ExitCode} {v : VmState}, stepPackedIr ir sys st = .halt code v → packedSemantics.runState ir sys 1 st = .halt code v :=
    fun h => by rw [PackedSemantics.runState]; simp only [packedSemantics, h]
  have less : ∀ {c : Int64}, 1 ≤ c.toInt → (c - 1).toInt = c.toInt - 1 := fun {c} h => cu_sub_toInt c 1 h
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ cu vm hw hpc hfr hcu hn
    by_cases c0 : cu = 0
    · exact ⟨1, _, _, dry (st := { vm := vm }) (by show vm.cu.toInt = 0; omega), .inr ⟨by omega, rfl, by show vm.cu.toInt = 0; omega⟩⟩
    obtain ⟨vm1, e1, w1, p1, f1, u1, r1⟩ := step_add sys hw hpc (by omega)
    have d1 : vm1.cu.toInt = cu - 1 := by rw [u1, less (by omega), hcu]
    by_cases c1 : cu = 1
    · exact ⟨2, _, _, (run e1).trans (dry (st := { vm := vm1 }) (by show vm1.cu.toInt = 0; omega)), .inr ⟨by omega, rfl, by show vm1.cu.toInt = 0; omega⟩⟩
    have e2 := step_jne sys p1 (by omega)
    have rn : (vm1.getReg 1).toNat = n := by
      rw [r1, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; show 1 ≤ _; omega), hn]; rfl
    have d2 : (vm1.cu - 1).toInt = cu - 2 := by rw [less (by omega), d1]; omega
    by_cases hz : n = 0
    · -- out of the loop
      have r0 : vm1.getReg 1 = 0 := UInt64.toNat_inj.mp (by rw [rn, hz]; rfl)
      rw [r0] at e2
      by_cases c2 : cu = 2
      · exact ⟨3, _, _, (run e1).trans ((run e2).trans (dry (by show (vm1.cu - 1).toInt = 0; omega))), .inr ⟨by omega, rfl, by show (vm1.cu - 1).toInt = 0; omega⟩⟩
      · have e3 := step_exit sys (vm := { vm1 with cu := vm1.cu - 1, pc := if (0 : UInt64) ≠ 0 then 0 else 2 }) rfl (by show 1 ≤ (vm1.cu - 1).toInt; omega) (f1.trans hfr)
        refine ⟨3, .ok, _, (run e1).trans ((run e2).trans (done e3)), .inl ⟨by omega, rfl, ?_⟩⟩
        show (vm1.cu - 1 - 1).toInt = _
        rw [less (by omega), d2]; omega
    · -- one more round
      have r0 : vm1.getReg 1 ≠ 0 := fun h => by rw [h] at rn; exact hz rn.symm
      rw [ite_eq_left r0] at e2
      obtain ⟨fuel, code, vmF, h1, h2⟩ := ih (by omega) (cu - 2) { vm1 with cu := vm1.cu - 1, pc := 0 } w1 rfl (f1.trans hfr)
        (by show (vm1.cu - 1).toInt = _; omega) rn
      refine ⟨fuel + 1 + 1, code, vmF, (run e1).trans ((run e2).trans h1), ?_⟩
      rcases h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact .inl ⟨by omega, b, by omega⟩
      · exact .inr ⟨by omega, b, c⟩

/-! ## The image -/

/-- The start state: `r1 = n`, a zeroed stack, a meter of `cu`. -/
def start (n : UInt64) (cu : Int64) : VmState :=
  { regs := #[0, n, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := cu, frames := #[], mem := canonicalStackGuestMem .v0 262144 }

theorem begins (n : UInt64) (cu : Int64) : Begins ir (start n cu) := by
  refine ⟨⟨by show 11 ≤ 11; omega, by show 0 = ir.entryPc; exact shape.2.2.2.2.1.symm, rfl⟩, ?_, ?_⟩
  · show canonicalStackGuestMem .v0 262144 = _
    rw [show ir.version = .v0 by decide +kernel, show ir.cfg.maxCallDepth * ir.cfg.stackFrameSize = 262144 by decide +kernel]
  · show (0x200001000 : UInt64) = _; decide +kernel

/-- **The loop runs as the guest does, for every nonzero counter `n` and every meter `cu` from 0 up.** With `2 n + 1` units or more the image
    returns success and that many units less, whether the guest came through the four copies or the single one. With fewer it returns
    out of compute with an empty meter, wherever in a round the meter ran out. The host always gets back to the C caller. -/
theorem spin_loop_run (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys) (n : UInt64) (hn : n ≠ 0)
    (cu : Int64) (h0 : 0 ≤ cu.toInt) (pos : Nat) :
    ∃ (code : ExitCode) (vmF : VmState) (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
      StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys)) k
        ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 (start n cu), pos), .of (start n cu)) m' ∧
      Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1 ∧
      ((2 * n.toNat + 1 ≤ cu.toInt ∧ code = .ok ∧ vmF.cu.toInt = cu.toInt - (2 * n.toNat + 1 : Nat)) ∨
        (cu.toInt < 2 * n.toNat + 1 ∧ code = .outOfCompute ∧ vmF.cu.toInt = 0)) := by
  have hn1 : 1 ≤ n.toNat := Nat.pos_of_ne_zero fun h => hn (UInt64.toNat_inj.mp h)
  obtain ⟨fuel, code, vmF, h1, h2⟩ := guest_run sys n.toNat hn1 cu.toInt.toNat (start n cu) (Nat.le_refl 11) rfl rfl
    (by show cu.toInt = _; omega) rfl
  have R : Runs arch ir plan hsys (start n cu) code vmF pos := checked_run covered (under_of image_small) (lifted_stack verified) arch hsys hwf
    fuel (begins n cu) pos h1
  rcases R with ⟨k, m', r1, r2, r3⟩ | ⟨hc, hp⟩
  · refine ⟨code, vmF, k, m', r1, r2, r3, ?_⟩
    rcases h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact .inl ⟨by omega, b, by omega⟩
    · exact .inr ⟨by omega, b, c⟩
  · exfalso
    rcases h2 with ⟨-, b, -⟩ | ⟨-, -, c⟩
    · rw [hc] at b; cases b
    · exact hp (by rw [Int64.le_iff_toInt_le, c]; exact Int.le_refl _)

#trjitt_verify_axioms guest_run
#trjitt_verify_axioms spin_loop_run

end Spin

end Trjitt.Backend.X64ProgramWitness
