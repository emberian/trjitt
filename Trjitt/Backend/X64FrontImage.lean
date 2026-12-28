import Trjitt.Backend.X64WinStubs
import Trjitt.Backend.X64MemServe
import Trjitt.Backend.X64CompiledHelpers

/-!
# The memory routine of a compiled program

`compiled_frontAt`: what a syscall site of a compiled program calls is the gate, the memory routine
and the trampoline, with both resolvers and the `translateLoad` helper in the image.
-/

namespace Trjitt.Backend.X64OpSimCall
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64WinProbeSite Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64WinProbeLayout Trjitt.Backend.X64HostOracle

variable {ir : PackedIrProg} {plan : MachPlan}

/-- A program that answers memory calls itself has both resolvers. -/
theorem front_flags (hsys : plan.hasSyscalls = true) (hgap : plan.cfg.enableStackFrameGaps = false) (wr : Bool) :
    flagOf (sSyscall ir (drvInp plan)) wr = true := by
  refine (flags_tail ir (drvInp plan) (i := 0) (Nat.zero_le _)).up wr ?_
  have e : answersMem (drvInp plan).info.cfg (drvInp plan).info.hasSyscalls = true := by
    show answersMem plan.cfg plan.hasSyscalls = true
    unfold answersMem; rw [hsys, hgap]; rfl
  cases wr <;> exact e

theorem compiled_frontAt (h : DriverFits ir plan) (hsys : plan.hasSyscalls = true)
    {cfg : AgaveConfig} (hcfg : plan.cfg = cfg) (hgap : cfg.enableStackFrameGaps = false)
    (arch : X64Arch) {a : X64Abi} {sys : SyscallHandler}
    {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) :
    FrontAt arch H cfg (compileX64 ir plan).code (land ir plan)
      (land ir plan (ir.numSlots + 8).toUInt32 + 5)
      (x64FrameBias ir plan.cfg) (ir.numSlots + 18).toUInt32 (ir.numSlots + 0).toUInt32
      (ir.numSlots + 10).toUInt32 (ir.numSlots + 11).toUInt32 (ir.numSlots + 1).toUInt32 := by
  have hgapP : plan.cfg.enableStackFrameGaps = false := hcfg ▸ hgap
  obtain ⟨h1, h2⟩ := compiled_front h hsys hgapP
  have R := fun wr => resolver_ok (policy := policy) h arch.profile (env := oracleEnv a) himg (front_flags hsys hgapP wr)
  have e : ∀ wr : Bool, (if wr = true then (ir.numSlots + 11).toUInt32 else (ir.numSlots + 10).toUInt32) =
      resolverId (drvTargets ir (drvInp plan)) wr := fun wr => by cases wr <;> rfl
  have hsz : (compileX64 ir plan).code.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (finalize_size_le (wf_compiled h) _ _) h.bytes
  have htl := X64CompiledHelpers.compiled_loadsAt (env := oracleEnv a) (H := H) h hgapP himg hsz
  have etl : land ir plan (ir.numSlots + 1).toUInt32 = finalAt ir plan (ir.numSlots + 1) :=
    land_fixed h (k := 1) (by decide)
  exact ⟨h1, h2, fun wr => by rw [e]; exact (R wr).ins, fun wr => by rw [e]; exact (R wr).code,
    by rw [etl]; exact (compiled_translateLoad h).inside,
    by rw [etl, ← hcfg]; exact htl⟩

#trjitt_verify_axioms compiled_frontAt

end Trjitt.Backend.X64OpSimCall
