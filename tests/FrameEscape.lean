-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64WholeSim

/-!
# v1 and v2 frame accesses on ARM64, executed in LNSym

A v1 or v2 program moves `r10` itself. Each program below walks `r10` past one end of a one-page
stack in a loop and accesses `[r10]`. The guest semantics halts at the access, pc 2. The ARM64 code
of both pipelines runs in the LNSym model and must halt there too, with the same fault, and leave
the host memory on both sides of the stack alone.

    tests/run_lean.sh tests/FrameEscape.lean

or, compiled, `lake exe trjitt-frame-escape`.
-/

open Trjitt.Emit.Arm64Stepper Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit
open Trjitt.EndToEnd
open Trjitt.Backend.Arm64ExtStepper Trjitt.Tactics Trjitt.Tactics.LnsymSim

def slot (opc dst src : UInt8) (off : Int16) (imm : Int32) : List UInt8 :=
  let o := off.toUInt16
  let i := imm.toUInt32
  [opc, dst ||| (src <<< 4), o.toUInt8, (o >>> 8).toUInt8,
    i.toUInt8, (i >>> 8).toUInt8, (i >>> 16).toUInt8, (i >>> 24).toUInt8]

/-- `mov r1, 3; L: add r10, -4096; access [r10]; add r10, back; add r1, -1; jne r1, 0, L; exit` -/
def text (access : List UInt8) (back : Int32) : ByteArray :=
  ⟨(slot 0xb7 1 0 0 3 ++ slot 0x07 10 0 0 (-4096) ++ access ++ slot 0x07 10 0 0 back ++
    slot 0x07 1 0 0 (-1) ++ slot 0x55 1 0 (-5) 0 ++ slot 0x95 0 0 0 0).toArray⟩

/-- The guest: 100 units, and one page of stack. -/
def startVm : VmState where
  regs   := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
  pc     := 0
  cu     := 100
  frames := #[]
  mem    := {
    rodata := { vaddr := 0, data := ByteArray.empty, writable := false }
    stack  := { vaddr := 0x200000000, data := zeroByteArray 4096, writable := true }
    heap   := { vaddr := 0x300000000, data := ByteArray.empty, writable := true }
    input  := { vaddr := 0x400000000, data := ByteArray.empty, writable := true } }

/-- The host's state at the call of the image: it is loaded at `0x10000`, the context is at `0x20000`, and the stack at `0x60000`. -/
def entryWithStack (buf : ByteArray) : ArmState :=
  let s := Trjitt.Backend.Arm64MemCallProofs.entry buf
  let s := write_mem_bytes 8 (0x20000#64 + 0x78#64) 0x60000#64 s
  let s := write_mem_bytes 8 (0x20000#64 + 0x80#64) 4096#64 s
  let s := write_mem_bytes 8 (0x20000#64 + 0xC8#64) 0x60000#64 s
  write_mem_bytes 8 (0x20000#64 + 0xD0#64) 4096#64 s

def ctxWord (n : Nat) (off : Nat) (s : ArmState) : Nat :=
  (read_mem_bytes n (0x20000#64 + BitVec.ofNat 64 off) s).toNat

/-- LNSym fetches instructions from the program map only. The fault stubs also read their
    descriptors (pc, exit code, fault kind) from the image as data, so it goes into memory too. -/
def imageAsData (bytes : ByteArray) (s : ArmState) : ArmState := Id.run do
  let mut s := s
  for i in [0:bytes.size] do
    s := write_mem_bytes 1 (0x10000#64 + BitVec.ofNat 64 i) (BitVec.ofNat 8 (bytes.get! i).toNat) s
  return s

/-- Marks one access away from the stack on each side: `[stack - 4096]` and `[stack + 4096]`. -/
def lowMark : BitVec 64 := 0x5f000#64
def highMark : BitVec 64 := 0x61000#64
def mark : BitVec 64 := 0x1122334455667788#64

def check (ver : Version) (name : String) (access : List UInt8) (back : Int32) : IO Bool := do
  let t := text access back
  match verifyProgramWithConfig ver t 0 (.forVersion ver) with
  | .error e => IO.println s!"{name}: rejected {repr e}"; return false
  | .ok prog =>
    let .halt code vm := runFuel prog defaultSyscallHandler 100 startVm
      | IO.println s!"{name}: guest still running"; return false
    let mut ok := code == .accessViolation && vm.pc == 2
    for (pass, pname) in [(OptPreset.full.pass, "full"), (OptPreset.quick.pass, "quick")] do
      let ir := pass.run (liftVerifiedProgramWithRaw prog t)
      let bytes := (compileArm64 ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))).code
      let mut s := write_mem_bytes 8 highMark mark (write_mem_bytes 8 lowMark mark
        (imageAsData bytes (entryWithStack bytes)))
      let mut steps := 0
      while (r .PC s).toNat != 0x80000 && steps < 2000 do
        s := stepi_arm64_ext s
        steps := steps + 1
      let same := (r .PC s).toNat == 0x80000 && ctxWord 4 0x60 s == 3 && ctxWord 8 0xC0 s == vm.pc &&
        ctxWord 8 0xF8 s == vm.faultVaddr.toNat && ctxWord 4 0x104 s == vm.faultKind.toNat
      let clean := read_mem_bytes 8 lowMark s == mark && read_mem_bytes 8 highMark s == mark
      IO.println s!"{name} {pname}: {if same && clean then "ok" else "FAIL"} after {steps} steps, exit {
        ctxWord 4 0x60 s} pc {ctxWord 8 0xC0 s} fault {ctxWord 8 0xF8 s}{
        if clean then "" else ", host memory outside the stack written"}"
      ok := ok && same && clean
    return ok

def main : IO UInt32 := do
  let mut ok := true
  for (ver, v, st, ld, sti) in [(Version.v1, "v1", (0x7b : UInt8), (0x79 : UInt8), (0x7a : UInt8)),
      (Version.v2, "v2", 0x9f, 0x9c, 0x97)] do
    for (back, dir) in [((0 : Int32), "down"), (8192, "up")] do
      for (acc, a) in [(slot st 10 1 0 0, "store"), (slot ld 0 10 0 0, "load"), (slot sti 10 0 0 0x5a, "store imm")] do
        ok := (← check ver s!"{v} {a} {dir}" acc back) && ok
  return if ok then 0 else 1
