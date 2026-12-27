-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCalledCut

open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Decompile.Kind

namespace CalledTest

def verify (xs : List Insn) : IO VerifiedProgram := do
  let text := xs.foldl (fun b i => pushRawWord b (encodeInsnRaw .v0 (b.size / 8) i).1) ByteArray.empty
  match verifyProgramWithConfig .v0 text 0 { enableStackFrameGaps := false } with
  | .ok p => return p
  | .error e => throw (IO.userError s!"verification failed {repr e}")

def cut : HandoverCut := ⟨12, 0x200003000, [(8,0x200002000),(3,0x200001000)]⟩
def lim : Lims := { stack := 65536, heap := 32768, cut := some cut }
def entry : Midway := { pc := 15, frames :=
  [{ret := 8, r10 := 0x200002000, pins := #[some 27]}, {ret := 3, r10 := 0x200001000}] }

def input (P : VerifiedProgram) (ticks seed units : UInt64) (len : Nat := 16) : VmState :=
  let l : Launch :=
    { input := pushW .empty seed ++ zeroByteArray (len-8)
      r2 := ticks
      units := units
      exts := #[⟨0x400001000, pushW .empty 42, true⟩] }
  { l.state P lim (pushW .empty 33) 0x100000000 with
    faultVaddr := 17, faultKind := 1, faultLen := 8, returnData := pushW .empty 45,
    returnProgramId := zeroByteArray 32 }

def region (a b : MemRegion) : Bool :=
  a.vaddr == b.vaddr && a.writable == b.writable && a.data == b.data

def same (a b : VmState) : Bool :=
  a.regs == b.regs && a.frames == b.frames && a.cu == b.cu && a.pc == b.pc &&
  a.faultVaddr == b.faultVaddr && a.faultLen == b.faultLen && a.faultKind == b.faultKind &&
  a.returnData == b.returnData && a.returnProgramId == b.returnProgramId &&
  region a.mem.rodata b.mem.rodata && region a.mem.stack b.mem.stack &&
  region a.mem.heap b.mem.heap && region a.mem.input b.mem.input &&
  a.mem.extRegions.size == b.mem.extRegions.size &&
  (a.mem.extRegions.zip b.mem.extRegions).all (fun pair => region pair.1 pair.2)

def sameEnd : StepOutcome → StepOutcome → Bool
  | .halt c a, .halt d b => c == d && same a b
  | _, _ => false

def afterSteps (P : VerifiedProgram) (sys : SyscallHandler) (p : VmState) (n : Nat) : IO VmState := do
  let .halt .outOfCompute s := runFuel P sys n p | throw (IO.userError "early halt")
  return s

/-- The two callers both use their saved r6 after returning. The post
    also sees the callee's r7 and may fault at a later store. -/
def compiled : IO Unit := do
  let P ← verify [
    .ldx .b8 6 1 0, .alu64Imm .mov 7 77, .callImm 6,
    .alu64Reg .add 0 6, .stx .b8 1 0 8, .exit,
    .alu64Imm .mov 6 27, .callImm 10, .alu64Reg .add 0 6, .exit,
    .alu64Reg .mov 3 2, .alu64Imm .mov 0 1,
    .alu64Imm .add 0 2, .alu64Imm .sub 3 1, .jcc64Imm .ne 3 (-3) 0,
    .alu64Reg .add 0 7, .exit]
  let sys := keepFaults (solanaBuiltinSyscallHandler { vm := P.cfg })
  let train := input P 3 41 500
  -- The first input word is a layout word. Vary it in training so the
  -- prefix has to load the caller's r6 for seeds it has never seen.
  let first := (trace P sys 500 train (Seen.new P) []).1
  let seen := (trace P sys 500 (input P 3 42 500) first []).1
  let K ← match synthesizeCut P lim cut (runtimeSpec everywhere) seen with
    | .ok k => pure k
    | .error msg => throw (IO.userError msg)
  for (n,seed,len) in ([(1,9,16),(3,41,16),(7,0x102030405,16),(2,55,8)] : List (UInt64 × UInt64 × Nat)) do
    let p := input P n seed 500 len
    if (outer P).getD entry.pc false || (comeTo P sys entry.pc 500 p [] 0 0).isSome then
      throw (IO.userError "unexpected root post")
    let some y := CalledCut.enter K sys 4000 p | throw (IO.userError s!"no spill for seed {seed}, ticks {n}, reasons {repr K.why}")
    unless y.frames.size == 2 && same y (← afterSteps P sys p 7) do throw (IO.userError "spill differs")
    let out := CalledCut.run K sys entry 4000 100 p
    let .post q := out | throw (IO.userError "missed post")
    let k := 7 + 3*n.toNat
    unless same q (← afterSteps P sys p k) && q.frames == y.frames && q.pc == 15 do
      throw (IO.userError "checkpoint differs")
    let ref := runFuel P sys 500 p
    unless sameEnd ref (out.resume P sys (500-k)) do throw (IO.userError "result differs")
    let .halt code z := ref | throw (IO.userError "unfinished")
    if len == 8 then
      unless code == .accessViolation && z.faultVaddr == 0x400000008 && z.faultLen == 8 do
        throw (IO.userError "fault not reproduced")
    else
      unless code == .ok && z.frames.isEmpty && z.mem.load .b8 0x400000008 == some (seed+105+2*n) do
        throw (IO.userError "did not consume the saved values")
    IO.println s!"ticks={n} seed={seed} post={q.pc} depth={q.frames.size} cu={q.cu} end={repr code}"
  let wrong := {entry with frames := [{ret := 8, r10 := 0x200002000, pins := #[some 28]},
                                         {ret := 3, r10 := 0x200001000}]}
  for (e,budget,limit,k) in [(wrong,4000,100,16),(entry,0,100,0),(entry,4000,1,8)] do
    let out := CalledCut.run K sys e budget limit train
    let .base q := out | throw (IO.userError "missing fallback")
    unless same q (← afterSteps P sys train k) && sameEnd (out.resume P sys (500-k)) (runFuel P sys 500 train) do
      throw (IO.userError "fallback differs")
  let low := input P 3 41 9
  let out := CalledCut.run K sys entry 4000 100 low
  let .halt .outOfCompute z := out | throw (IO.userError "no in-loop halt")
  unless z.frames.size == 2 && sameEnd (out.resume P sys 0) (runFuel P sys 500 low) do
    throw (IO.userError "out of units differs")
  IO.println "pin miss, prefix miss, limit, and out of units agree"

/-- The nested invocation reaches PC 4 first. A second case returns
    and reenters from exactly the same call site with the same saves. -/
def identity : IO Unit := do
  let sys : SyscallHandler := fun _ s => .halt .syscallAbort s
  let e : Midway := {pc := 4, frames := [{ret := 1, r10 := 0x200001000}]}
  let P ← verify [.callImm 2, .exit, .callImm 4, .ja 0, .exit]
  let p := input P 0 1 50
  let y ← afterSteps P sys p 1
  let child ← afterSteps P sys p 2
  let .post q := CalledCut.walk P sys y.frames e 4 y | throw (IO.userError "nested miss")
  unless child.pc == 4 && child.frames.size == 2 && same q (← afterSteps P sys p 4) do
    throw (IO.userError "took the nested PC")
  let Q ← verify [.callImm 2, .ja (-2), .alu64Imm .add 0 1, .exit]
  let a := input Q 0 1 50
  let b ← afterSteps Q sys a 2
  let c ← afterSteps Q sys a 5
  let e' := { e with pc := 2 }
  unless c.frames == b.frames && e'.holds c do throw (IO.userError "missing identical sibling")
  let .base d := CalledCut.walk Q sys b.frames e' 6 b | throw (IO.userError "sibling captured")
  unless same d (← afterSteps Q sys a 3) do throw (IO.userError "missed first return")
  IO.println "nested PC skipped and identical sibling refused"
end CalledTest

def main : IO Unit := do
  CalledTest.identity
  CalledTest.compiled
