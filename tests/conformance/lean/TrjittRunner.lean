open Trjitt.Sbpf

def blankStack : ByteArray := ⟨Array.replicate stackSize 0⟩
def blankHeap : ByteArray := ⟨Array.replicate 32768 0⟩

def simulate (x : Sample) : Json := Id.run do
  let ver := (Version.ofFlags x.version.toUInt32).get!
  -- Executable::from_text_bytes always locates text at MM_BYTECODE_START.
  let cfg : AgaveConfig := { textVaddr := 0x100000000, enableStackFrameGaps := false }
  match verifyProgramWithConfig ver x.bytes 0 cfg with
  | .error e => return reply x [("verified", toJson false), ("error", toJson (reprStr e))]
  | .ok prog =>
    let mut stack := blankStack
    let mut heap := blankHeap
    let mut rodata := if x.words.any (fun w => w.1 < 16) then
      ByteArray.mk (Array.replicate 16 0) else ByteArray.empty
    for (a,v) in x.words do
      if a ≥ heapBase then heap := writeBytesLE heap (a-heapBase) .b8 v.toUInt64
      else if a < 16 then rodata := writeBytesLE rodata a .b8 v.toUInt64
      else stack := writeBytesLE stack (a-stackBase) .b8 v.toUInt64
    let mem : GuestMem := {
      rodata := ⟨0, rodata, false⟩, input := ⟨0x400000000, .empty, true⟩,
      stack := ⟨stackBase.toUInt64, stack, true⟩, heap := ⟨heapBase.toUInt64, heap, true⟩ }
    let st : VmState := { regs := x.initial, pc := 0, cu := Int64.ofInt x.budget, frames := #[], mem }
    match runFuel prog (Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler (.ofProgram prog)) (x.budget + 1) st with
    | .cont _ => return reply x [("driver_error", toJson "unexpected continuation")]
    | .halt c s =>
      let status := match c with
        | .ok => "ok"
        | .outOfCompute => "budget"
        | .divByZeroOrOverflow => if s.faultKind == FAULT_DIV_OVERFLOW then "overflow" else "zero"
        | .accessViolation => "access"
        | .callDepthExceeded => "depth"
        | .invalidCallTarget => "target"
        | .executionOverrun => "overrun"
        | .syscallAbort => "syscall"
      let access := if c == .accessViolation then
          Json.arr #[toJson (if s.faultKind == FAULT_LOAD_AV then "Load" else "Store"),
            toJson s.faultVaddr.toNat, toJson s.faultLen.toNat]
        else Json.null
      let words := x.words.map fun (a,_) => (s.mem.load .b8 a.toUInt64).get!.toNat
      return reply x [("verified",toJson true), ("status",toJson status), ("pc",toJson s.pc),
        ("cu",toJson (x.budget - s.cu.toInt.toNat)), ("regs",toJson (s.regs.map UInt64.toNat)),
        ("access",access), ("faultKind",toJson s.faultKind.toNat), ("mem",toJson words)]
def main : IO Unit := batch simulate
