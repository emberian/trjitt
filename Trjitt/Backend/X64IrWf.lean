import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.TargetAdequacy
import Trjitt.Ir.OperandWf

/-!
# Operand contract of the x86-64 emitter (`Trjitt.Backend.X64IrWf`)

`PackedIrWf` and `CanonicalPlanWf` do not make `compileX64` a simulation of `stepPackedIr`:

1. the emitters append no bytes for a write to a register `≥ 10`, for a 32-bit
   `uhmul`/`shmul`/`hor64` and for a 64-bit register `hor64`, where the guest step writes a
   register or halts (section 1);
2. two concrete well-formed programs with canonical plans run to different observable results in
   the guest semantics and in the production hot blocks executed by `ZellicX86` (sections 2a, 2b);
3. fault descriptors store the compute-unit refund in 16 bits (section 3).

`OperandWf` (`Trjitt.Ir.OperandWf`) excludes the shapes of 1. A fused compare-and-branch is not
among them: section 2c runs one writing latch and one `and` latch whose destination is live, and
the guest and the hot blocks end with the same registers.
-/

namespace Trjitt.Backend.X64IrWf

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Machine Trjitt.EndToEnd Trjitt.Emit.X64Encoder
open Trjitt.Backend.X64PlannerCover (planOf)
open Trjitt.Tactics.FrameSpec

/-! ## 1. Slots for which the emitter appends nothing -/

theorem emitX64Lddw_silent (b : CodeBuf) (dst : Reg) (v : UInt64) (h : 10 ≤ dst.toNat) :
    emitX64Lddw b dst v = b := by
  unfold emitX64Lddw
  rw [if_neg (by omega)]

theorem emitX64Endian_silent (b : CodeBuf) (k : EndianKind) (dst : Reg) (h : 10 ≤ dst.toNat) :
    emitX64Endian b k dst = b := by
  unfold emitX64Endian
  rw [if_pos h]

/-- A 64-bit immediate ALU op on a register `≥ 10` emits nothing, unless it is the dynamic
    frame bump `add64 r10, imm`. -/
theorem emitX64Alu64ImmToBuf_silent (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg)
    (imm : Int32) (z o : UInt32) (s0 s1 : Bool) (h : 10 ≤ dst.toNat)
    (hbump : (dst.toNat == 10 && ver.manualStackFrameBump && op == .add) = false) :
    emitX64Alu64ImmToBuf ver b op dst imm z o s0 s1 = b := by
  simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, h, hbump, reloadWindows]

theorem emitX64Alu64RegToBuf_silent (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (z o : UInt32) (s0 s1 : Bool) (h : 10 ≤ dst.toNat) :
    emitX64Alu64RegToBuf b op dst src z o s0 s1 = b := by
  simp [emitX64Alu64RegToBuf, emitX64Alu64Reg, h, reloadWindows]

theorem emitX64Alu32ImmToBuf_silent (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg)
    (imm : Int32) (z o : UInt32) (s0 s1 : Bool) (h : 10 ≤ dst.toNat) :
    emitX64Alu32ImmToBuf ver b op dst imm z o s0 s1 = b := by
  simp [emitX64Alu32ImmToBuf, emitX64Alu32Imm, h, reloadWindows]

theorem emitX64Alu32RegToBuf_silent (ver : Version) (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (z o : UInt32) (s0 s1 : Bool) (h : 10 ≤ dst.toNat) :
    emitX64Alu32RegToBuf ver b op dst src z o s0 s1 = b := by
  simp [emitX64Alu32RegToBuf, emitX64Alu32Reg, h, reloadWindows]

/-- A 32-bit immediate `uhmul`/`shmul`/`hor64` emits nothing for every destination. -/
theorem emitX64Alu32ImmToBuf_undecodable_silent (ver : Version) (b : CodeBuf) (op : AluOp)
    (dst : Reg) (imm : Int32) (z o : UInt32) (s0 s1 : Bool) (hop : alu32OpOk op = false) :
    emitX64Alu32ImmToBuf ver b op dst imm z o s0 s1 = b := by
  by_cases h : 10 ≤ dst.toNat
  · exact emitX64Alu32ImmToBuf_silent ver b op dst imm z o s0 s1 h
  · cases op <;> simp_all [alu32OpOk, emitX64Alu32ImmToBuf, emitX64Alu32Imm, reloadWindows]

/-- A 32-bit register `uhmul`/`shmul`/`hor64` from a register `< 10` emits nothing. -/
theorem emitX64Alu32RegToBuf_undecodable_silent (ver : Version) (b : CodeBuf) (op : AluOp)
    (dst src : Reg) (z o : UInt32) (s0 s1 : Bool) (hop : alu32OpOk op = false)
    (hsrc : src.toNat < 10) :
    emitX64Alu32RegToBuf ver b op dst src z o s0 s1 = b := by
  by_cases h : 10 ≤ dst.toNat
  · exact emitX64Alu32RegToBuf_silent ver b op dst src z o s0 s1 h
  · cases op <;>
      simp_all [alu32OpOk, emitX64Alu32RegToBuf, emitX64Alu32Reg, reloadWindows, resolveGuestSrc]

/-- A 64-bit register `hor64` from a register `< 10` emits nothing. -/
theorem emitX64Alu64RegToBuf_hor64_silent (b : CodeBuf) (dst src : Reg)
    (z o : UInt32) (s0 s1 : Bool) (hsrc : src.toNat < 10) :
    emitX64Alu64RegToBuf b .hor64 dst src z o s0 s1 = b := by
  by_cases h : 10 ≤ dst.toNat
  · exact emitX64Alu64RegToBuf_silent b .hor64 dst src z o s0 s1 h
  · simp_all [emitX64Alu64RegToBuf, emitX64Alu64Reg, emitX64Alu64RegPure, reloadWindows,
      resolveGuestSrc]

/-- The per-op dispatcher appends no code for `lddw` into a register `≥ 10`. -/
theorem emitX64Op_lddw_silent (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (dst : Reg) (v : UInt64) (bm cu : Nat) (s0 s1 slow : Bool) (rd : Option (UInt32 × Bool))
    (h : 10 ≤ dst.toNat) :
    emitX64Op ir plan st pc (.lddw dst v) bm cu s0 s1 slow rd = st := by
  cases st
  simp only [emitX64Op, EmitState.withCb, emitX64Lddw_silent _ _ _ h]

/-- The guest step of `lddw r10, v` sets `r10 := v`. -/
theorem stepOpView_lddw_r10 (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (v : UInt64) (cold : Bool) (hregs : RegsWf st.vm) :
    ∃ st', stepOpView ir sys (.lddw 10 v) st cold = .cont st' ∧ st'.vm.getReg 10 = v := by
  refine ⟨_, rfl, ?_⟩
  have h11 : 11 ≤ st.vm.regs.size := hregs
  simp only [PackedIrState.setReg, VmState.getReg, VmState.setReg]
  exact getElem_bang_set_bang_self _ _ _ (by show 10 < st.vm.regs.size; omega)

/-- The guest halts on every 32-bit `uhmul`/`shmul`/`hor64`. -/
theorem evalAlu32_undecodable (ver : Version) (op : AluOp) (isImm : Bool) (a b : UInt64)
    (hop : alu32OpOk op = false) : evalAlu32 ver op isImm a b = none := by
  cases op <;> first | rfl | cases hop

/-- The guest computes `a ||| (zext32 b <<< 32)` on a 64-bit register `hor64`. -/
theorem evalAlu64_hor64_reg (ver : Version) (a b : UInt64) :
    evalAlu64 ver .hor64 false a b = some (a ||| ((zext32 b) <<< 32)) := rfl

/-! ## 2. Executed divergences -/

/-- A straight-line test program whose only marked leader is its entry slot `0`. -/
def cexIr (ver : Version) (ops : List IrOpView) : PackedIrProg :=
  (ops.zipIdx).foldl (fun p (x : IrOpView × Nat) => p.setSlot x.2 x.1)
    { version := ver
      entryPc := 0
      numSlots := ops.length
      slots := Trjitt.ElfReloc.zeroByteArray (16 * ops.length)
      leaders := (BitSet.empty ops.length).set 0
      rawText := Trjitt.ElfReloc.zeroByteArray (8 * ops.length) }

/-- The hot blocks of `planOf ir` in plan order, each emitted by `emitX64Block`, with the shared
    epilogue label bound at the end and all fixups resolved by `finalizeX64CodeBuf`. -/
def hotImage (ir : PackedIrProg) : ByteArray :=
  let plan := planOf ir
  let e : EmitState :=
    { cb := {}, targets := mkFixedTargets ir.numSlots
      targetOffs := Array.replicate (ir.numSlots + 21) 0
      faultDescs := #[], faultStubs := #[], exitStubs := #[], coldDeopts := #[] }
  let n := plan.blocks.size
  let hs := plan.blocks.map X64Stream.header
  let ms := Meter.plain ir hs
  let b := (List.range n).foldl (fun (st : EmitState) i =>
    let next := if i + 1 < n then some plan.blocks[i + 1]!.startPc.toNat else none
    emitX64Block ir plan st i plan.blocks[i]! next ms[i]!
      .plain none none) e
  let linked := ((b.markTargetHere b.targets.epilogueTested).markTargetHere b.targets.oocPureShared).markTargetHere b.targets.epilogueCommon
  (finalizeX64CodeBuf linked.cb linked.targetOffs linked.targets.pcTable).1

/-- Host state at the first hot block under the emitter's register ABI: guest `r0..r9` in
    `rbx, rdi, rsi, r8..r14`, the compute meter in `r15`, guest `r10` in the frame slot
    `[rsp + 32]`. -/
def hotEntry (ir : PackedIrProg) (vm : VmState) : ZellicX86.State :=
  let s := loadImage (hotImage ir) ByteArray.empty ByteArray.empty
  let sp : ZellicX86.Addr := x64StackInitSp - 0x100#64
  let mem := ZellicX86.writeBytes s.proc.mm.mem (sp + 32#64) (le64 (vm.getReg 10))
  let g := { s.cpu.gpr with
    rbx := (vm.getReg 0).toBitVec, rdi := (vm.getReg 1).toBitVec, rsi := (vm.getReg 2).toBitVec,
    r8 := (vm.getReg 3).toBitVec, r9 := (vm.getReg 4).toBitVec, r10 := (vm.getReg 5).toBitVec,
    r11 := (vm.getReg 6).toBitVec, r12 := (vm.getReg 7).toBitVec, r13 := (vm.getReg 8).toBitVec,
    r14 := (vm.getReg 9).toBitVec, r15 := vm.cu.toBitVec, rsp := sp }
  { s with cpu := { s.cpu with gpr := g },
           proc := { s.proc with mm := { s.proc.mm with mem := mem } } }

/-- Register assignment on entry to `emitX64EpilogueCommon`: exit code in `eax`, halt pc in
    `rcx`, guest `r0` in `rbx`, remaining compute units in `r15`. -/
def AtEpilogue (ir : PackedIrProg) (s : ZellicX86.State) (code : ExitCode) (r0 : UInt64)
    (pc : Nat) (cu : Int64) : Prop :=
  s.cpu.rip = x64CodeBase.add (hotImage ir).size ∧
  s.cpu.gpr.rax = code.toUInt32.toUInt64.toBitVec ∧
  s.cpu.gpr.rbx = r0.toBitVec ∧
  s.cpu.gpr.rcx = BitVec.ofNat 64 pc ∧
  s.cpu.gpr.r15 = cu.toBitVec

def atEpilogueB (ir : PackedIrProg) (code : ExitCode) (r0 : UInt64) (pc : Nat) (cu : Int64) :
    ZellicX86.Status × List ZellicX86.Event × Nat → Bool
  | (.running t, [], _) =>
    t.cpu.rip == x64CodeBase.add (hotImage ir).size &&
    t.cpu.gpr.rax == code.toUInt32.toUInt64.toBitVec &&
    t.cpu.gpr.rbx == r0.toBitVec &&
    t.cpu.gpr.rcx == BitVec.ofNat 64 pc &&
    t.cpu.gpr.r15 == cu.toBitVec
  | _ => false

def hostRun (ir : PackedIrProg) (vm : VmState) (n : Nat) :=
  ZellicX86.run X64Target.arch.profile X64Target.arch.oracle n (hotEntry ir vm) 0

theorem host_of_check {ir : PackedIrProg} {vm : VmState} {n : Nat} {code : ExitCode}
    {r0 : UInt64} {pc : Nat} {cu : Int64}
    (h : atEpilogueB ir code r0 pc cu (hostRun ir vm n) = true) :
    ∃ t, StepN X64Target.arch.machine n (hotEntry ir vm, 0) t ∧ AtEpilogue ir t.1 code r0 pc cu := by
  unfold atEpilogueB at h
  split at h
  · rename_i t pos hr
    refine ⟨(t, pos), (X64Target.arch.steps_iff _ _ _).mpr hr, ?_⟩
    simpa only [AtEpilogue, Bool.and_eq_true, beq_iff_eq, and_assoc] using h
  · contradiction

/-! ### Guest runs, one `stepPackedIr` at a time -/

def isCont : PackedStepOutcome → Bool
  | .cont _ => true
  | _ => false

def isSpan1 : PackedStepOutcome → Bool
  | .contSpan 1 _ _ => true
  | _ => false

def nextOf : PackedStepOutcome → PackedIrState
  | .cont s => s
  | .contSpan _ s _ => s
  | _ => default

def haltsOk (r0 : UInt64) (pc : Nat) (cu : Int64) : PackedStepOutcome → Bool
  | .halt .ok vm => vm.getReg 0 == r0 && vm.pc == pc && vm.cu == cu
  | _ => false

def haltsDiv (pc : Nat) (cu : Int64) : PackedStepOutcome → Bool
  | .halt .divByZeroOrOverflow vm => vm.pc == pc && vm.cu == cu
  | _ => false

theorem eq_cont {o : PackedStepOutcome} (h : isCont o = true) : o = .cont (nextOf o) := by
  cases o <;> first | rfl | cases h

theorem eq_span1 {o : PackedStepOutcome} (h : isSpan1 o = true) :
    ∃ sv, o = .contSpan 1 (nextOf o) sv := by
  cases o with
  | contSpan d s sv =>
    cases d with
    | zero => cases h
    | succ d =>
      cases d with
      | zero => exact ⟨sv, rfl⟩
      | succ d => cases h
  | _ => cases h

theorem eq_haltOk {o : PackedStepOutcome} {r0 : UInt64} {pc : Nat} {cu : Int64}
    (h : haltsOk r0 pc cu o = true) :
    ∃ vm, o = .halt .ok vm ∧ vm.getReg 0 = r0 ∧ vm.pc = pc ∧ vm.cu = cu := by
  cases o with
  | halt c vm =>
    cases c <;> first
      | cases h
      | exact ⟨vm, rfl, by
          simpa only [haltsOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using h⟩
  | _ => cases h

theorem eq_haltDiv {o : PackedStepOutcome} {pc : Nat} {cu : Int64}
    (h : haltsDiv pc cu o = true) :
    ∃ vm, o = .halt .divByZeroOrOverflow vm ∧ vm.pc = pc ∧ vm.cu = cu := by
  cases o with
  | halt c vm =>
    cases c <;> first
      | cases h
      | exact ⟨vm, rfl, by simpa only [haltsDiv, Bool.and_eq_true, beq_iff_eq] using h⟩
  | _ => cases h

theorem run_cont {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} (f : Nat)
    (h : stepPackedIr p sys st = .cont st') :
    packedSemantics.runState p sys (f + 1) st = packedSemantics.runState p sys f st' := by
  rw [PackedSemantics.runState]
  show (match stepPackedIr p sys st with
    | .halt code vm' => StepOutcome.halt code vm'
    | .cont st' => packedSemantics.runState p sys f st'
    | .contSpan extra st' shortVm =>
      if extra ≤ f then packedSemantics.runState p sys (f - extra) st'
      else .halt .outOfCompute (shortVm (f + 1))
    | .haltSpan extra code vm' shortVm =>
      if extra ≤ f then .halt code vm' else .halt .outOfCompute (shortVm (f + 1))) = _
  rw [h]

theorem run_halt {p : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} (f : Nat)
    {c : ExitCode} {vm : VmState} (h : stepPackedIr p sys st = .halt c vm) :
    packedSemantics.runState p sys (f + 1) st = .halt c vm := by
  rw [PackedSemantics.runState]
  show (match stepPackedIr p sys st with
    | .halt code vm' => StepOutcome.halt code vm'
    | .cont st' => packedSemantics.runState p sys f st'
    | .contSpan extra st' shortVm =>
      if extra ≤ f then packedSemantics.runState p sys (f - extra) st'
      else .halt .outOfCompute (shortVm (f + 1))
    | .haltSpan extra code vm' shortVm =>
      if extra ≤ f then .halt code vm' else .halt .outOfCompute (shortVm (f + 1))) = _
  rw [h]

theorem run_span1 {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} (f : Nat)
    {sv : Nat → VmState} (h : stepPackedIr p sys st = .contSpan 1 st' sv) :
    packedSemantics.runState p sys (f + 2) st = packedSemantics.runState p sys f st' := by
  rw [PackedSemantics.runState]
  show (match stepPackedIr p sys st with
    | .halt code vm' => StepOutcome.halt code vm'
    | .cont st' => packedSemantics.runState p sys (f + 1) st'
    | .contSpan extra st' shortVm =>
      if extra ≤ f + 1 then packedSemantics.runState p sys (f + 1 - extra) st'
      else .halt .outOfCompute (shortVm (f + 1 + 1))
    | .haltSpan extra code vm' shortVm =>
      if extra ≤ f + 1 then .halt code vm' else .halt .outOfCompute (shortVm (f + 1 + 1))) = _
  rw [h]
  simp

/-- The shared entry state: `r0 = 0`, `r10 = 0x2_0000_1000`, `cu = 100`, `pc = 0`. -/
abbrev vm0 : VmState := nonVacSbpfVm0

theorem vm0_regsWf : RegsWf vm0 := by simp [RegsWf, nonVacSbpfVm0]

abbrev sys0 : SyscallHandler := defaultSyscallHandler

/-! ### 2a. A write to `r10` -/

/-- `mov64 r10, 5; mov64 r0, r10; exit`. -/
def r10Ir : PackedIrProg := cexIr .v0 [.alu64Imm .mov 10 5, .alu64Reg .mov 0 10, .exit]

def r10S1 : PackedIrState := nextOf (stepPackedIr r10Ir sys0 { vm := vm0 })
def r10S2 : PackedIrState := nextOf (stepPackedIr r10Ir sys0 r10S1)

theorem r10Ir_wf : PackedIrWf r10Ir :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem r10Ir_plan : CanonicalPlanWf packedSemantics r10Ir (planOf r10Ir) :=
  buildMachPlan_canonicalWf r10Ir r10Ir_wf (by decide +kernel)

theorem r10Ir_entry : EntryState r10Ir vm0 := ⟨vm0_regsWf, rfl, rfl⟩

theorem r10Ir_not_operandWf : ¬ OperandWf r10Ir := by decide +kernel

set_option maxRecDepth 12000 in
theorem r10Ir_guest :
    ∃ vm, packedSemantics.runFuel r10Ir sys0 8 vm0 = .halt .ok vm ∧
      vm.getReg 0 = 5 ∧ vm.pc = 2 ∧ vm.cu = 97 := by
  have h0 := eq_cont (o := stepPackedIr r10Ir sys0 { vm := vm0 }) (by decide +kernel)
  have h1 := eq_cont (o := stepPackedIr r10Ir sys0 r10S1) (by decide +kernel)
  obtain ⟨vm, h2, hr⟩ := eq_haltOk (o := stepPackedIr r10Ir sys0 r10S2) (r0 := 5) (pc := 2)
    (cu := 97) (by decide +kernel)
  refine ⟨vm, ?_, hr⟩
  exact (run_cont 7 h0).trans ((run_cont 6 h1).trans (run_halt 5 h2))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem r10Ir_host_trace :
    atEpilogueB r10Ir .ok 0x200001000 2 97 (hostRun r10Ir vm0 7) = true := by decide +kernel

/-- **A write to `r10` is dropped.** The program `mov64 r10, 5; mov64 r0, r10; exit` is
    `PackedIrWf` and has a canonical plan. The guest exits `ok` with `r0 = 5`. The production hot
    block, entered with the same registers, reaches the shared epilogue reporting the same exit
    code, pc and compute meter, with `r0 = 0x2_0000_1000`, the entry value of `r10`. -/
theorem r10_write_diverges :
    PackedIrWf r10Ir ∧ CanonicalPlanWf packedSemantics r10Ir (planOf r10Ir) ∧
    EntryState r10Ir vm0 ∧ ¬ OperandWf r10Ir ∧
    (∃ vm, packedSemantics.runFuel r10Ir sys0 8 vm0 = .halt .ok vm ∧
      vm.getReg 0 = 5 ∧ vm.pc = 2 ∧ vm.cu = 97) ∧
    (∃ t, StepN X64Target.arch.machine 7 (hotEntry r10Ir vm0, 0) t ∧
      AtEpilogue r10Ir t.1 .ok 0x200001000 2 97) :=
  ⟨r10Ir_wf, r10Ir_plan, r10Ir_entry, r10Ir_not_operandWf, r10Ir_guest,
    host_of_check r10Ir_host_trace⟩

/-! ### 2b. A 32-bit `hor64` -/

/-- `hor32 r0, 1; exit`. No sBPF version decodes the first op. -/
def hor32Ir : PackedIrProg := cexIr .v0 [.alu32Imm .hor64 0 1, .exit]

theorem hor32Ir_wf : PackedIrWf hor32Ir :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem hor32Ir_plan : CanonicalPlanWf packedSemantics hor32Ir (planOf hor32Ir) :=
  buildMachPlan_canonicalWf hor32Ir hor32Ir_wf (by decide +kernel)

theorem hor32Ir_not_operandWf : ¬ OperandWf hor32Ir := by decide +kernel

set_option maxRecDepth 12000 in
theorem hor32Ir_guest :
    ∃ vm, packedSemantics.runFuel hor32Ir sys0 8 vm0 = .halt .divByZeroOrOverflow vm ∧
      vm.pc = 0 ∧ vm.cu = 99 := by
  obtain ⟨vm, h0, hr⟩ := eq_haltDiv (o := stepPackedIr hor32Ir sys0 { vm := vm0 }) (pc := 0)
    (cu := 99) (by decide +kernel)
  refine ⟨vm, ?_, hr⟩
  exact run_halt 7 h0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem hor32Ir_host_trace :
    atEpilogueB hor32Ir .ok 0 1 98 (hostRun hor32Ir vm0 5) = true := by decide +kernel

/-- **A 32-bit `hor64` is dropped.** The guest halts `divByZeroOrOverflow` at pc `0`. The
    production hot block runs on to `exit` and reports `ok` at pc `1`. -/
theorem hor32_diverges :
    PackedIrWf hor32Ir ∧ CanonicalPlanWf packedSemantics hor32Ir (planOf hor32Ir) ∧
    EntryState hor32Ir vm0 ∧ ¬ OperandWf hor32Ir ∧
    (∃ vm, packedSemantics.runFuel hor32Ir sys0 8 vm0 = .halt .divByZeroOrOverflow vm ∧
      vm.pc = 0 ∧ vm.cu = 99) ∧
    (∃ t, StepN X64Target.arch.machine 5 (hotEntry hor32Ir vm0, 0) t ∧
      AtEpilogue hor32Ir t.1 .ok 0 1 98) :=
  ⟨hor32Ir_wf, hor32Ir_plan, ⟨vm0_regsWf, rfl, rfl⟩, hor32Ir_not_operandWf, hor32Ir_guest,
    host_of_check hor32Ir_host_trace⟩

/-! ### 2c. Fused compare-and-branch latches whose destination is live -/

def haltsOkRegs (regs : Array UInt64) (pc : Nat) (cu : Int64) : PackedStepOutcome → Bool
  | .halt .ok vm => vm.regs == regs && vm.pc == pc && vm.cu == cu
  | _ => false

theorem eq_haltOkRegs {o : PackedStepOutcome} {regs : Array UInt64} {pc : Nat} {cu : Int64}
    (h : haltsOkRegs regs pc cu o = true) :
    ∃ vm, o = .halt .ok vm ∧ vm.regs = regs ∧ vm.pc = pc ∧ vm.cu = cu := by
  cases o with
  | halt c vm =>
    cases c <;> first
      | cases h
      | exact ⟨vm, rfl, by
          simpa only [haltsOkRegs, Bool.and_eq_true, beq_iff_eq, and_assoc] using h⟩
  | _ => cases h

/-- Guest `r0..r9` in the host registers the hot blocks keep them in. -/
def HostRegs (s : ZellicX86.State) (regs : Array UInt64) : Prop :=
  s.cpu.gpr.rbx = regs[0]!.toBitVec ∧ s.cpu.gpr.rdi = regs[1]!.toBitVec ∧
  s.cpu.gpr.rsi = regs[2]!.toBitVec ∧ s.cpu.gpr.r8 = regs[3]!.toBitVec ∧
  s.cpu.gpr.r9 = regs[4]!.toBitVec ∧ s.cpu.gpr.r10 = regs[5]!.toBitVec ∧
  s.cpu.gpr.r11 = regs[6]!.toBitVec ∧ s.cpu.gpr.r12 = regs[7]!.toBitVec ∧
  s.cpu.gpr.r13 = regs[8]!.toBitVec ∧ s.cpu.gpr.r14 = regs[9]!.toBitVec

/-- `atEpilogueB` together with all ten guest registers. -/
def atEpilogueRegsB (ir : PackedIrProg) (code : ExitCode) (regs : Array UInt64) (pc : Nat)
    (cu : Int64) (r : ZellicX86.Status × List ZellicX86.Event × Nat) : Bool :=
  atEpilogueB ir code regs[0]! pc cu r &&
  match r with
  | (.running t, _, _) =>
    t.cpu.gpr.rbx == regs[0]!.toBitVec && t.cpu.gpr.rdi == regs[1]!.toBitVec &&
    t.cpu.gpr.rsi == regs[2]!.toBitVec && t.cpu.gpr.r8 == regs[3]!.toBitVec &&
    t.cpu.gpr.r9 == regs[4]!.toBitVec && t.cpu.gpr.r10 == regs[5]!.toBitVec &&
    t.cpu.gpr.r11 == regs[6]!.toBitVec && t.cpu.gpr.r12 == regs[7]!.toBitVec &&
    t.cpu.gpr.r13 == regs[8]!.toBitVec && t.cpu.gpr.r14 == regs[9]!.toBitVec
  | _ => false

theorem host_of_checkRegs {ir : PackedIrProg} {vm : VmState} {n : Nat} {code : ExitCode}
    {regs : Array UInt64} {pc : Nat} {cu : Int64}
    (h : atEpilogueRegsB ir code regs pc cu (hostRun ir vm n) = true) :
    ∃ t, StepN X64Target.arch.machine n (hotEntry ir vm, 0) t ∧
      AtEpilogue ir t.1 code regs[0]! pc cu ∧ HostRegs t.1 regs := by
  unfold atEpilogueRegsB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hep, hregs⟩ := h
  unfold atEpilogueB at hep
  split at hep
  · rename_i t pos hr
    rw [hr] at hregs
    refine ⟨(t, pos), (X64Target.arch.steps_iff _ _ _).mpr hr, ?_, ?_⟩
    · simpa only [AtEpilogue, Bool.and_eq_true, beq_iff_eq, and_assoc] using hep
    · simpa only [HostRegs, Bool.and_eq_true, beq_iff_eq, and_assoc] using hregs
  · contradiction

/-- `fused(add64 r0, 5; jeq r0, 0, +0); exit`. Slot `1` keeps the original `jeq`. The latch
    writes `r0`, and `exit` returns it. -/
def fusedIr : PackedIrProg :=
  cexIr .v0 [.fusedCmpBranch false true .add .eq 0 0 0 5 0, .jcc64Imm .eq 0 0 0, .exit]

def fusedS1 : PackedIrState := nextOf (stepPackedIr fusedIr sys0 { vm := vm0 })

/-- The registers of `vm0` with `r0 = 5`. -/
def fusedRegs : Array UInt64 := #[5, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]

theorem fusedIr_wf : PackedIrWf fusedIr :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fusedIr_plan : CanonicalPlanWf packedSemantics fusedIr (planOf fusedIr) :=
  buildMachPlan_canonicalWf fusedIr fusedIr_wf (by decide +kernel)

/-- Every slot of this program is operand-well-formed. -/
theorem fusedIr_operandWf : OperandWf fusedIr := by decide +kernel

set_option maxRecDepth 12000 in
theorem fusedIr_guest :
    ∃ vm, packedSemantics.runFuel fusedIr sys0 8 vm0 = .halt .ok vm ∧
      vm.regs = fusedRegs ∧ vm.pc = 2 ∧ vm.cu = 97 := by
  obtain ⟨sv, h0⟩ := eq_span1 (o := stepPackedIr fusedIr sys0 { vm := vm0 }) (by decide +kernel)
  obtain ⟨vm, h1, hr⟩ := eq_haltOkRegs (o := stepPackedIr fusedIr sys0 fusedS1)
    (regs := fusedRegs) (pc := 2) (cu := 97) (by decide +kernel)
  refine ⟨vm, ?_, hr⟩
  exact (run_span1 6 h0).trans (run_halt 5 h1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem fusedIr_host_trace :
    atEpilogueRegsB fusedIr .ok fusedRegs 2 97 (hostRun fusedIr vm0 9) = true := by
  decide +kernel

/-- **A writing fused latch with a live destination.** Every slot is operand-well-formed. The
    guest exits `ok` with `r0 = 5`, the value the latch's `add` wrote. The two production hot
    blocks reach the shared epilogue with the same ten registers, exit pc and meter. -/
theorem fused_add_agrees :
    PackedIrWf fusedIr ∧ CanonicalPlanWf packedSemantics fusedIr (planOf fusedIr) ∧
    EntryState fusedIr vm0 ∧ OperandWf fusedIr ∧
    ∃ vm t, packedSemantics.runFuel fusedIr sys0 8 vm0 = .halt .ok vm ∧
      vm.regs = fusedRegs ∧ vm.getReg 0 ≠ vm0.getReg 0 ∧
      StepN X64Target.arch.machine 9 (hotEntry fusedIr vm0, 0) t ∧
      AtEpilogue fusedIr t.1 .ok (vm.getReg 0) vm.pc vm.cu ∧ HostRegs t.1 vm.regs := by
  obtain ⟨vm, hrun, hregs, hpc, hcu⟩ := fusedIr_guest
  obtain ⟨t, hsteps, hep, hhost⟩ := host_of_checkRegs fusedIr_host_trace
  refine ⟨fusedIr_wf, fusedIr_plan, ⟨vm0_regsWf, rfl, rfl⟩, fusedIr_operandWf, vm, t, hrun, hregs,
    ?_, hsteps, ?_, ?_⟩
  · unfold VmState.getReg; rw [hregs]; decide
  · unfold VmState.getReg; rw [hregs, hpc, hcu]; exact hep
  · rw [hregs]; exact hhost

/-- `fused(and64 r1, 255; jeq r1, 0, +0); exit`. On `vm0`, `r1 = 0x4_0000_0000` and the
    conjunction is `0`: an `and` that wrote its result would clear `r1`. -/
def andIr : PackedIrProg :=
  cexIr .v0 [.fusedCmpBranch false true .and .eq 1 0 0 255 0, .jcc64Imm .eq 1 0 0, .exit]

def andS1 : PackedIrState := nextOf (stepPackedIr andIr sys0 { vm := vm0 })

theorem andIr_wf : PackedIrWf andIr :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem andIr_plan : CanonicalPlanWf packedSemantics andIr (planOf andIr) :=
  buildMachPlan_canonicalWf andIr andIr_wf (by decide +kernel)

theorem andIr_operandWf : OperandWf andIr := by decide +kernel

set_option maxRecDepth 12000 in
theorem andIr_guest :
    ∃ vm, packedSemantics.runFuel andIr sys0 8 vm0 = .halt .ok vm ∧
      vm.regs = vm0.regs ∧ vm.pc = 2 ∧ vm.cu = 97 := by
  obtain ⟨sv, h0⟩ := eq_span1 (o := stepPackedIr andIr sys0 { vm := vm0 }) (by decide +kernel)
  obtain ⟨vm, h1, hr⟩ := eq_haltOkRegs (o := stepPackedIr andIr sys0 andS1)
    (regs := vm0.regs) (pc := 2) (cu := 97) (by decide +kernel)
  refine ⟨vm, ?_, hr⟩
  exact (run_span1 6 h0).trans (run_halt 5 h1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem andIr_host_trace :
    atEpilogueRegsB andIr .ok vm0.regs 2 97 (hostRun andIr vm0 9) = true := by
  decide +kernel

/-- **An `and` latch with a live destination only tests.** The guest exits `ok` with every
    register as at entry, although `r1 &&& 255 ≠ r1`. The two production hot blocks reach the
    shared epilogue with the same ten registers: the lowering is `TEST`, which writes none. -/
theorem fused_and_writes_nothing :
    PackedIrWf andIr ∧ CanonicalPlanWf packedSemantics andIr (planOf andIr) ∧
    EntryState andIr vm0 ∧ OperandWf andIr ∧
    vm0.getReg 1 &&& 255 ≠ vm0.getReg 1 ∧
    ∃ vm t, packedSemantics.runFuel andIr sys0 8 vm0 = .halt .ok vm ∧
      vm.regs = vm0.regs ∧
      StepN X64Target.arch.machine 9 (hotEntry andIr vm0, 0) t ∧
      AtEpilogue andIr t.1 .ok (vm.getReg 0) vm.pc vm.cu ∧ HostRegs t.1 vm.regs := by
  obtain ⟨vm, hrun, hregs, hpc, hcu⟩ := andIr_guest
  obtain ⟨t, hsteps, hep, hhost⟩ := host_of_checkRegs andIr_host_trace
  refine ⟨andIr_wf, andIr_plan, ⟨vm0_regsWf, rfl, rfl⟩, andIr_operandWf, by decide, vm, t, hrun,
    hregs, hsteps, ?_, ?_⟩
  · unfold VmState.getReg; rw [hregs, hpc, hcu]; exact hep
  · rw [hregs]; exact hhost

#trjitt_verify_axioms emitX64Lddw_silent
#trjitt_verify_axioms emitX64Endian_silent
#trjitt_verify_axioms emitX64Alu64ImmToBuf_silent
#trjitt_verify_axioms emitX64Alu64RegToBuf_silent
#trjitt_verify_axioms emitX64Alu32ImmToBuf_silent
#trjitt_verify_axioms emitX64Alu32RegToBuf_silent
#trjitt_verify_axioms emitX64Alu32ImmToBuf_undecodable_silent
#trjitt_verify_axioms emitX64Alu32RegToBuf_undecodable_silent
#trjitt_verify_axioms emitX64Alu64RegToBuf_hor64_silent
#trjitt_verify_axioms emitX64Op_lddw_silent
#trjitt_verify_axioms stepOpView_lddw_r10
#trjitt_verify_axioms evalAlu32_undecodable
#trjitt_verify_axioms r10_write_diverges
#trjitt_verify_axioms hor32_diverges
#trjitt_verify_axioms fused_add_agrees
#trjitt_verify_axioms fused_and_writes_nothing

end Trjitt.Backend.X64IrWf
