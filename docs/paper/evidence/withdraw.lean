-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep
import Trjitt.Backend.TargetBytes
import Trjitt.Backend.Arm64Meter

/-! The running example of the paper, on the definitions that the theorems are about:
    tests/run_lean.sh docs/paper/evidence/withdraw.lean > docs/paper/evidence/withdraw.txt -/
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Decompile.Kind Trjitt.Sbpf.Encode Trjitt.Ir Trjitt.Backend
def prog : List Insn := [
  .ldx .b8 3 1 96, .ldx .b8 4 1 10360, .jcc64Reg .lt 3 4 3, .alu64Reg .sub 3 4, .stx .b8 1 3 96, .exit, .alu64Imm .mov 0 1, .exit]
def main : IO UInt32 := do
  let text := prog.foldl (pushInsn .v0) .empty
  match verifyProgramWithConfig .v0 text 0 (.forVersion .v0) with
  | .error e => IO.println s!"verifier: {repr e}"; return 1
  | .ok P =>
    let L : Lims := { stack := 262144, heap := 32768 }
    let word (v : UInt64) : ByteArray := pushW .empty v
    let zeros (n : Nat) : ByteArray := (List.replicate n (0:UInt8)).toByteArray
    let input (a b : UInt64) : ByteArray := zeros 96 ++ word a ++ zeros (10360-104) ++ word b
    let state (a b : UInt64) (u : Nat) : VmState := ({ input := input a b, r2 := 0x400000000, units := u.toUInt64 } : Launch).state P L .empty 0
    let sys : SyscallHandler := fun _ s => .halt .syscallAbort s
    for (a,b,u) in [((1000:UInt64),(300:UInt64),100),(1000,300,6),(1000,300,5),(1000,300,4),(1000,300,3),(200,300,100),(200,300,5)] do
      match runFuel P sys 1000 (state a b u) with
      | .halt c z => IO.println s!"bal={a} amt={b} units={u}: {repr c} pc={z.pc} cu={z.cu} r0={z.getReg 0} bal'={(z.mem.load .b8 (0x400000000+96))}"
      | _ => IO.println "no halt"
    for (nm,ir) in [("quick",FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw P text)),("full",FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw P text))] do
      let plan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
      IO.println nm
      for b in plan.blocks do IO.println s!"  block {b.blockId}: {b.startPc}..{b.endPc} charge {b.blockMaxCu} slices {b.slices.size}"
      for m in Arm64Meter.plan ir plan do IO.println s!"  meter: phi {m.phi} charge {m.charge} test {m.test}"
      for i in List.range ir.numSlots do IO.println s!"   {i}: {repr (ir.getSlot i)}"
      IO.println s!"  x64 bytes {(compileFor 2 #[] ir plan).code.size}  arm64 bytes {(compileFor 1 #[] ir plan).code.size}"
    let mut s := Seen.new P
    for (a,b) in [((1000:UInt64),(300:UInt64)),(200,300),(5,5)] do s := (trace P sys 100000 (state a b 1000) s).1
    match synthesize P L builtinSpec s with
    | .error e => IO.println s!"no code: {e}"
    | .ok c => IO.println s!"graph nodes {c.nodes} ops {c.ops} code slots {c.code.numSlots}"
    return 0
