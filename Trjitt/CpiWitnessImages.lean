-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiWitnessRun
import Trjitt.Backend.X64ColdFits
import Trjitt.Backend.X64LoopSuperblockWitness

/-!
# The images of the two programs

`small_x64`, `made_arm64`: the x86-64 images are small enough, and on ARM64 there are images. The kernel evaluates what the full pipeline makes of the programs and what the
emitters keep of it.
-/

namespace Trjitt.CpiWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved Trjitt.Cpi Trjitt.CpiNative
open Trjitt.Backend.X64Emit Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64SliceSim Trjitt.Backend.X64ColdFits Trjitt.Backend.X64ProgramWitness

set_option autoImplicit false

/-! ## The images -/

/-- The programs agree in every field. -/
def sameB (p q : PackedIrProg) : Bool :=
  decide (p.version = q.version) && decide (p.cfg = q.cfg) && decide (p.entryPc = q.entryPc) && decide (p.numSlots = q.numSlots) &&
    decide (p.slots = q.slots) && decide (p.leaders.numBits = q.leaders.numBits) && decide (p.leaders.bytes = q.leaders.bytes) && decide (p.rawText = q.rawText)

theorem same_of {p q : PackedIrProg} (h : sameB p q = true) : p = q := by
  simp only [sameB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨v, c, e, n, s, ⟨b, l⟩, r⟩ := p
  obtain ⟨v', c', e', n', s', ⟨b', l'⟩, r'⟩ := q
  dsimp only at *
  subst h1 h2 h3 h4 h5 h6 h7 h8; rfl

/-- What the full pipeline makes of the caller, evaluated. -/
def callerIr : PackedIrProg :=
  { version := .v0, cfg := config, entryPc := 0, numSlots := 7, rawText := callerText, leaders := { numBits := 7, bytes := ⟨#[23]⟩ }
    slots := ⟨#[
      16, 0, 0, 0, 0, 0, 0, 0, 133, 156, 43, 162, 0, 0, 0, 0,
      16, 0, 0, 0, 0, 0, 0, 0, 51, 51, 0, 0, 0, 0, 0, 0,
      2, 11, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 0, 0, 0, 0, 68, 68, 0, 0, 0, 0, 0, 0,
      2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, 0, 0, 186, 255, 255, 255, 0, 0, 0, 0,
      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ }

/-- What it makes of the callee. -/
def calleeIr : PackedIrProg :=
  { version := .v0, cfg := config, entryPc := 0, numSlots := 5, rawText := calleeText, leaders := { numBits := 5, bytes := ⟨#[13]⟩ }
    slots := ⟨#[
      1, 11, 1, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 0, 0, 0, 0, 17, 17, 0, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 0, 0, 0, 0, 34, 34, 0, 0, 0, 0, 0, 0,
      1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ }

/-! ### Their sizes on x86-64 -/

theorem descs_ok {ir : PackedIrProg} {ds : Array ColdOocBlockDesc} (h : (ds.toList.all fun d => descOk ir d) = true) : ∀ j, j < ds.size → descOk ir ds[j]! = true := fun j hj => by
  rw [getElem!_pos ds j hj]
  exact List.all_eq_true.mp h _ (Array.getElem_mem_toList hj)

theorem caller_same : sameB (caller.ir .full) callerIr = true := by decide +kernel
theorem caller_ir : caller.ir .full = callerIr := same_of caller_same

theorem caller_code : (sHot callerIr (drvInp (planFor callerIr))).cb.bytes.size ≤ 2 ^ 19 := by decide +kernel
theorem caller_shared : (sHot callerIr (drvInp (planFor callerIr))).sharedStubs.size ≤ 2 ^ 8 := by decide +kernel
theorem caller_stubs : (sHot callerIr (drvInp (planFor callerIr))).exitStubs.size ≤ 2 ^ 16 ∧ (sHot callerIr (drvInp (planFor callerIr))).faultStubs.size ≤ 2 ^ 16 ∧
    (sHot callerIr (drvInp (planFor callerIr))).faultDescs.size ≤ 2 ^ 16 := by decide +kernel
theorem caller_pool : (sHot callerIr (drvInp (planFor callerIr))).coldRawPool.words.size ≤ 2 ^ 19 ∧ (sHot callerIr (drvInp (planFor callerIr))).coldRawPool.refs.size ≤ 2 ^ 19 := by
  decide +kernel
theorem caller_tasks : (sHot callerIr (drvInp (planFor callerIr))).coldDeopts.toList = [] := by decide +kernel
theorem caller_plan : (planFor callerIr).hasCallReg = false ∧ ((planFor callerIr).coldOocDescs.toList.all fun d => descOk callerIr d) = true ∧
    descSpan (planFor callerIr).coldOocDescs (planFor callerIr).coldOocDescs.size ≤ 2 ^ 20 ∧ (planFor callerIr).coldOocDescs.size ≤ 2 ^ 16 ∧
    callerIr.numSlots + (planFor callerIr).blocks.size + (planFor callerIr).coldOocDescs.size < 2 ^ 30 := by decide +kernel

theorem caller_x64 : 3 * (compileX64 callerIr (planFor callerIr)).code.size < 2 ^ 31 :=
  Spin.small_of (Spin.front_of_plain caller_plan.1 caller_code caller_shared caller_stubs caller_pool caller_tasks (descs_ok caller_plan.2.1) caller_plan.2.2.1 caller_plan.2.2.2.1 caller_plan.2.2.2.2)

theorem callee_same : sameB (callee.ir .full) calleeIr = true := by decide +kernel
theorem callee_ir : callee.ir .full = calleeIr := same_of callee_same

theorem callee_code : (sHot calleeIr (drvInp (planFor calleeIr))).cb.bytes.size ≤ 2 ^ 19 := by decide +kernel
theorem callee_shared : (sHot calleeIr (drvInp (planFor calleeIr))).sharedStubs.size ≤ 2 ^ 8 := by decide +kernel
theorem callee_stubs : (sHot calleeIr (drvInp (planFor calleeIr))).exitStubs.size ≤ 2 ^ 16 ∧ (sHot calleeIr (drvInp (planFor calleeIr))).faultStubs.size ≤ 2 ^ 16 ∧
    (sHot calleeIr (drvInp (planFor calleeIr))).faultDescs.size ≤ 2 ^ 16 := by decide +kernel
theorem callee_pool : (sHot calleeIr (drvInp (planFor calleeIr))).coldRawPool.words.size ≤ 2 ^ 19 ∧ (sHot calleeIr (drvInp (planFor calleeIr))).coldRawPool.refs.size ≤ 2 ^ 19 := by
  decide +kernel
theorem callee_tasks : (sHot calleeIr (drvInp (planFor calleeIr))).coldDeopts.toList = [] := by decide +kernel
theorem callee_plan : (planFor calleeIr).hasCallReg = false ∧ ((planFor calleeIr).coldOocDescs.toList.all fun d => descOk calleeIr d) = true ∧
    descSpan (planFor calleeIr).coldOocDescs (planFor calleeIr).coldOocDescs.size ≤ 2 ^ 20 ∧ (planFor calleeIr).coldOocDescs.size ≤ 2 ^ 16 ∧
    calleeIr.numSlots + (planFor calleeIr).blocks.size + (planFor calleeIr).coldOocDescs.size < 2 ^ 30 := by decide +kernel

theorem callee_x64 : 3 * (compileX64 calleeIr (planFor calleeIr)).code.size < 2 ^ 31 :=
  Spin.small_of (Spin.front_of_plain callee_plan.1 callee_code callee_shared callee_stubs callee_pool callee_tasks (descs_ok callee_plan.2.1) callee_plan.2.2.1 callee_plan.2.2.2.1 callee_plan.2.2.2.2)

theorem image_x64 (ir : PackedIrProg) : compileFor 2 #[] ir (planFor ir) = compileX64 ir (planFor ir) := (congrFun (congrFun (compileFor_x64 #[]) ir) _).trans (X64Safe.compileIn_eq #[] ir)

theorem programs_caller : programs false = ⟨caller, .full, #[]⟩ := rfl
theorem programs_callee : programs true = ⟨callee, .full, #[]⟩ := rfl

/-- Stated for any program, so that nobody compares two images by running the compiler. -/
theorem small_of_ir {T : Text} {ir : PackedIrProg} (e : T.ir .full = ir) (h : 3 * (compileX64 ir (planFor ir)).code.size < 2 ^ 31) :
    3 * ((⟨T, .full, #[]⟩ : CpiNative.Program).image 2).code.size < 2 ^ 31 := by
  subst e
  show 3 * (compileFor 2 #[] (T.ir .full) (planFor (T.ir .full))).code.size < _
  rw [image_x64]; exact h

theorem small_x64 (c : Bool) : 3 * ((programs c).image 2).code.size < 2 ^ 31 := by
  cases c
  · rw [programs_caller]; exact small_of_ir caller_ir caller_x64
  · rw [programs_callee]; exact small_of_ir callee_ir callee_x64

/-! ### Their sizes on ARM64 -/

theorem caller_bytes : 0 < (Arm64Driver.fin callerIr (planFor callerIr)).1.bytes.size ∧ (Arm64Driver.fin callerIr (planFor callerIr)).1.bytes.size < 2 ^ 20 := by decide +kernel

theorem callee_bytes : 0 < (Arm64Driver.fin calleeIr (planFor calleeIr)).1.bytes.size ∧ (Arm64Driver.fin calleeIr (planFor calleeIr)).1.bytes.size < 2 ^ 20 := by decide +kernel

/-- A small program is compiled as the optimizer left it. Stated for any program, so that nobody compares two images by running the compiler. -/
theorem made_of_ir {T : Text} {ir : PackedIrProg} (e : T.ir .full = ir)
    (h1 : 0 < (Arm64Driver.fin ir (planFor ir)).1.bytes.size ∧ (Arm64Driver.fin ir (planFor ir)).1.bytes.size < 2 ^ 20) :
    ((⟨T, .full, #[]⟩ : CpiNative.Program).image 1).code.size ≠ 0 := by
  subst e
  have hz : (Arm64Emit.compileArm64 (T.ir .full) (planFor (T.ir .full))).code.size = (Arm64Driver.fin (T.ir .full) (planFor (T.ir .full))).1.bytes.size := by
    rw [Arm64ProgramWitness.compiled_image]
    unfold Arm64Driver.image
    rw [Arm64Emit.applyArm64Fixups_size]
  have hf := Arm64CoverCheck.outputB_of_small (T.wf .full) (T.canon .full).laid (by rw [hz]; exact h1.2)
  show (compileFor 1 #[] (T.ir .full) (planFor (T.ir .full))).code.size ≠ 0
  rw [compileFor_arm64]
  show (Arm64TargetCompile.compileLaid (T.ir .full) (planFor (T.ir .full))).code.size ≠ 0
  rw [Arm64TargetCompile.compile_fast hf, hz]; exact Nat.ne_of_gt h1.1

theorem made_arm64 (c : Bool) : ((programs c).image 1).code.size ≠ 0 := by
  cases c
  · rw [programs_caller]; exact made_of_ir caller_ir caller_bytes
  · rw [programs_callee]; exact made_of_ir callee_ir callee_bytes

#trjitt_verify_axioms small_x64
#trjitt_verify_axioms made_arm64

end Trjitt.CpiWitness
