import Trjitt.AxiomGate
import Trjitt.Ir.PackedIr

/-!
# Canonical Single-Source `IrOpView` Descriptor Table (`Trjitt.Ir.OpMeta`)

Provides the ONE authoritative metadata table for all 30 `IrOpView` tags and all 19 `MacroKind`
hardware idioms, eliminating shotgun-surgery table duplication across `CfgSummary`, `MachPlan`,
`PackedSem`, and target backends:

- `IrOpView.slotStride` (`+ slotStride_pos`): number of 16-byte `PackedIrProg` slots consumed (`≥ 1`).
- `IrOpView.decodeMacroCu` / `IrOpView.maxCu`: worst-case CU cost charged by an op (`0` for `.empty`,
  `1..16` for `.nop`/`.fusedCmpBranch`/`.macroOp`).
- `IrOpView.isBlockTerminator`: whether the op ends a basic block (including `.macroOp .pubkeyEqBranch`).
- `IrOpView.closesWindowSlice`: whether the op closes an active guarded dual-window slice BEFORE
  executing (all terminators EXCEPT `.macroOp .pubkeyEqBranch`, which consumes `win0`/`win1` inside
  the guarded slice before branching).
- `IrOpView.defRegMask`: exact `UInt16` bitmask (`bits 0..10`) of architectural guest registers written.
- `IrOpView.clobbersX64Rdx` / `IrOpView.clobbersX64Rcx`: exact x86-64 `win0` (`rdx`) and `win1` (`rcx`)
  host register clobber predicates.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

namespace IrOpView

/-- Bit mask for architectural sBPF register `r ∈ 0..10` (`0` if out of range). -/
@[inline] def regBit (r : Reg) : UInt16 :=
  if r.toNat < 11 then (1 : UInt16) <<< r.toUInt16 else 0

/-- Decode 4-bit macro CU cost (`0` encodes `16` for 16-slot branchless 32B `pubkeyEqBranch`). -/
@[inline] def decodeMacroCu (raw : UInt8) : Nat :=
  if raw == 0 then 16 else raw.toNat

/-- Canonical number of 16-byte `PackedIrProg` slots spanned by an `IrOpView` (`≥ 1`). -/
@[inline] def slotStride : IrOpView → Nat
  | .lddw _ _                        => 2
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => 2
  | .macroOp _ span _ _ _ _ _ _ _ _  => if span.toNat == 0 then 1 else span.toNat
  | _                                => 1

/-- Every `IrOpView` consumes at least one 16-byte slot (`0 < op.slotStride`). -/
theorem slotStride_pos (op : IrOpView) : 0 < op.slotStride := by
  cases op <;> simp [slotStride]
  split <;> omega

/-- Maximum compute-unit cost charged by a single executed `IrOpView` (`1` for `.empty`
    matching `PackedSem.stepOpView`, `1..16` for `.nop`/`.fusedCmpBranch`/`.macroOp`). -/
@[inline] def maxCu : IrOpView → Nat
  | .nop c                            => if c == 0 then 1 else c.toNat
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => 2
  | .macroOp _ _ cuT cuA _ _ _ _ _ _  => max (decodeMacroCu cuT) (decodeMacroCu cuA)
  | _                                 => 1

/-- Whether an `IrOpView` terminates a basic block. -/
@[inline] def isBlockTerminator : IrOpView → Bool
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .callSyscall _ | .callReg _ | .exit
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => true
  | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- Whether an `IrOpView` is a non-window terminator that closes any active guarded slice BEFORE it.
    (Excludes `.macroOp .pubkeyEqBranch`, which consumes `win0`/`win1` inside the guarded slice.) -/
@[inline] def closesWindowSlice : IrOpView → Bool
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .callSyscall _ | .callReg _ | .exit
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- Exact `UInt16` bitmask of architectural sBPF guest registers `r0..r10` written by `op`. -/
@[inline] def defRegMask : IrOpView → UInt16
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _
  | .fastWinLoad _ _ dst _ _ _ =>
    regBit dst
  | .frameBump _ => (1 : UInt16) <<< 10
  | .fusedCmpBranch _ _ aop _ dst _ _ _ _ => if fusedWritesDst aop then regBit dst else 0
  | .callImm _ | .callSyscall _ | .callReg _ => 0x003F
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .u128Add | .u128Sub => regBit r0 ||| regBit r1
    | .winLoadPair64 => regBit r1 ||| regBit r2
    | .pubkeyEqBranch | .winStorePair64 => 0
    | _ => regBit r0
  | _ => 0

/-- Whether an `IrOpView` clobbers x86-64 `rdx` (`winSlot = 0`: `div`/`mod`/`sdiv`/`smod`/
    `uhmul`/`shmul`, or Granlund-Montgomery `constUdiv64`/`constUdiv32`; 2-operand `IMUL`
    preserves `rdx` per `x64EmitAlu_mul_preserves_rdx`). -/
@[inline] def clobbersX64Rdx : IrOpView → Bool
  | .alu64Imm aop _ _ | .alu64Reg aop _ _ | .alu32Imm aop _ _ | .alu32Reg aop _ _
  | .fusedCmpBranch _ _ aop _ _ _ _ _ _ =>
    match aop with
    | .div | .mod | .sdiv | .smod | .uhmul | .shmul => true
    | _ => false
  | .macroOp kind _ _ _ _ _ _ _ _ _ =>
    match kind with
    | .constUdiv64 | .constUdiv32 => true
    | _ => false
  | _ => false

/-- Whether an `IrOpView` clobbers x86-64 `rcx` (`winSlot = 1`: variable `CL`-shifts,
    immediate `div`/`sdiv`/`mod`/`smod`, or `r10` divisor/wide-mul/u128 carry materialization). -/
@[inline] def clobbersX64Rcx : IrOpView → Bool
  | .alu64Reg aop _ src | .alu32Reg aop _ src =>
    match aop with
    | .lsh | .rsh | .arsh => true
    | .div | .mod | .sdiv | .smod | .uhmul | .shmul => src.toNat ≥ 10
    | _ => false
  | .alu64Imm aop _ _ | .alu32Imm aop _ _ =>
    match aop with
    | .div | .mod | .sdiv | .smod => true
    | _ => false
  | .fusedCmpBranch _ isImm aop _ _ src _ _ _ =>
    if isImm then
      match aop with
      | .div | .mod | .sdiv | .smod => true
      | _ => false
    else
      match aop with
      | .lsh | .rsh | .arsh => true
      | .div | .mod | .sdiv | .smod | .uhmul | .shmul => src.toNat ≥ 10
      | _ => false
  | .macroOp kind _ _ _ _ _ r2 _ _ _ =>
    match kind with
    | .u128Add | .u128Sub => r2.toNat ≥ 10
    | _ => false
  | _ => false

/-! ## Structural Coherence Theorems Over `IrOpView` Metadata -/

/-- Every op that closes a guarded window slice before executing is a basic-block terminator. -/
theorem closesWindowSlice_implies_isBlockTerminator (op : IrOpView)
    (h : op.closesWindowSlice = true) : op.isBlockTerminator = true := by
  cases op <;> first | exact rfl | exact Bool.noConfusion h

/-- Lifting any raw sBPF `Insn` preserves slot stride (`(ofInsn i).slotStride = i.slots`). -/
theorem slotStride_ofInsn (i : Insn) : (ofInsn i).slotStride = i.slots := by
  cases i <;> rfl

/-- Lifting any raw sBPF `Insn` preserves block-terminator status. -/
theorem isBlockTerminator_ofInsn (i : Insn) :
    (ofInsn i).isBlockTerminator = i.isBlockTerminator := by
  cases i <;> rfl

/-- Every raw sBPF `Insn` has `maxCu = 1` (including 2-slot `lddw`). -/
theorem maxCu_ofInsn (i : Insn) : (ofInsn i).maxCu = 1 := by
  cases i <;> rfl

#trjitt_verify_axioms slotStride_pos
#trjitt_verify_axioms closesWindowSlice_implies_isBlockTerminator
#trjitt_verify_axioms slotStride_ofInsn
#trjitt_verify_axioms isBlockTerminator_ofInsn
#trjitt_verify_axioms maxCu_ofInsn

end IrOpView

end Trjitt.Ir
