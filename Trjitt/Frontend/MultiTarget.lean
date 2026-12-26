-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.StructuredImp
import Trjitt.Ir.GeneralMiddleend
import Trjitt.SbpfEncode

/-!
# One kernel through two frontends and three backends

Both sources compute the same two-by-two reduction. They have separate
interpreters, clocks and lowering proofs. The sBPF program enters through
the byte verifier. Neither frontend needs a target-specific optimizer.
-/
set_option autoImplicit false
namespace Trjitt
open Sbpf Ir Backend

namespace VerifiedFrontend.Pipeline
open GeneralMiddleend

/-- Composition is right to left in function notation. The full preset
runs first. GVN conservatively keeps a result containing macro tags. -/
def general : Pipeline :=
  ((full.append knownBitsElidePass bits_wf).append LoopLicm.loopLicmPass licm_wf).append
    cfgGvnConstPropPass cfgGvnConstPropPass_targetIrWf

set_option maxHeartbeats 1200000 in
theorem general_run (i : PackedIrProg) :
    general.pass.run i = (cfgGvnConstPropPass.run ∘ LoopLicm.loopLicmPass.run ∘
      knownBitsElidePass.run ∘ OptPreset.full.pass.run) i := by
  simp only [Function.comp_apply, general, append, full, preset, VerifiedPackedPass.compose]

#trjitt_verify_axioms general
#trjitt_verify_axioms general_run
end VerifiedFrontend.Pipeline

namespace StructuredImp.Nested
open VerifiedFrontend (Pipeline Cpu nativeImage)

def layout : AgaveConfig := { config with maxCallDepth := 1, stackFrameSize := 64 }
theorem layoutWf : TargetConfigWf layout := ⟨rfl, by decide, by decide, by decide⟩
def compiler := frontendWith layout layoutWf

def input : State :=
  { regs := #[0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000040], cu := 100,
    mem := canonicalStackGuestMem .v0 (layout.maxCallDepth * layout.stackFrameSize) }

private def block (body : List Stmt) : Stmt := body.foldr .seq .skip

/-- Each row writes 2*r1+3 to the first stack cell twice. The first visit
copies it to the second cell, the other adds 3 to the summand. Sum both
rows, then add the second cell and the invariant. The inner guard is
repeated to exercise dominating-comparison elimination. -/
def source : Stmt := block [
  .act (.update .mov 4 (.lit 3)),
  .whileDo (.nonzero 1) (block [
    .act (.update .mov 2 (.lit 2)),
    .whileDo (.nonzero 2) (block [
      .ifThenElse (.nonzero 2) (.act (.update .mov 4 (.lit 3))) .skip,
      .assign 3 (.bin .mul (.var 1) (.lit 2)),
      .act (.update .add 3 (.reg 4)),
      .act (.store .b8 10 3 (-16)),
      .act (.load .b8 7 10 (-16)),
      .ifThenElse ⟨.ne, 2, .lit 2⟩
        (.act (.store .b8 10 7 (-8)))
        (.act (.update .add 7 (.reg 4))),
      .act (.update .add 0 (.reg 7)),
      .act (.update .sub 2 (.lit 1))]),
    .act (.update .sub 1 (.lit 1))]),
  .act (.load .b8 7 10 (-8)),
  .act (.update .add 0 (.reg 7)), .act (.update .add 0 (.reg 4))]

def text : ByteArray :=
  let ops : List Insn := [
    .alu64Imm .mov 4 3, .jcc64Imm .eq 1 21 0, .alu64Imm .mov 2 2,
    .jcc64Imm .eq 2 17 0, .jcc64Imm .eq 2 2 0, .alu64Imm .mov 4 3, .ja 0,
    .alu64Reg .mov 5 1, .alu64Imm .mov 6 2, .alu64Reg .mul 5 6, .alu64Reg .mov 3 5,
    .alu64Reg .add 3 4, .stx .b8 10 3 (-16), .ldx .b8 7 10 (-16),
    .jcc64Imm .ne 2 2 2, .stx .b8 10 7 (-8), .ja 1, .alu64Reg .add 7 4,
    .alu64Reg .add 0 7, .alu64Imm .sub 2 1, .ja (-18),
    .alu64Imm .sub 1 1, .ja (-22), .ldx .b8 7 10 (-8), .alu64Reg .add 0 7,
    .alu64Reg .add 0 4, .exit]
  ops.foldl (Encode.pushInsn .v0) .empty

private theorem accepted {α β : Type} (r : Except α β) (h : r.toOption.isSome = true) :
    r = .ok (r.toOption.get h) := by cases r <;> first | rfl | cases h

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def packed : PackedIrProg := (lowerWith layout source).toOption.get (by decide +kernel)
theorem lowered : lowerWith layout source = .ok packed := accepted _ _

def sbpf : ExportsProved.Text where
  ver := .v0
  cfg := layout
  text := text
  entry := 0
  prog := (verifyProgramWithConfig .v0 text 0 layout).toOption.get (by decide +kernel)
  ok := accepted _ _
  hcfg := layoutWf
  small := by decide +kernel

def optimized := Pipeline.general.pass.run packed
def image (cpu : Cpu) := nativeImage cpu .general 1 #[] packed

theorem compiled (cpu : Cpu) :
    compiler.compileTo cpu .general 1 #[] source = .ok (image cpu) :=
  compiler.compileTo_ok _ _ _ _ (p := source) lowered

def answer : Flow → Option (ExitCode × UInt64 × Int64)
  | .stop c s => some (c, s.read 0, s.cu)
  | _ => none

theorem source_run : ∃ t, eval source (handler defaultSyscallHandler) 64 input = .stop .ok t ∧
    t.read 0 = 38 ∧ t.cu = 18 := by
  have e : answer (eval source (handler defaultSyscallHandler) 64 input) = some (.ok, 38, 18) :=
    by decide +kernel
  cases h : eval source (handler defaultSyscallHandler) 64 input <;> rw [h] at e
  · cases e
  · simp only [answer, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨_, by rw [e.1], e.2⟩
  · cases e

#trjitt_verify_axioms sbpf
#trjitt_verify_axioms compiled
#trjitt_verify_axioms source_run

end StructuredImp.Nested
end Trjitt
