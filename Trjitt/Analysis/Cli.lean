import Trjitt.Analysis.Driver

/-!
# `trjitt-analyze`: run the static contract analysis on an ELF and entry shapes

    trjitt-analyze <program.so> [--budget N] [--fuel N] [--footprints DIR] <shape file>...

`--footprints DIR` writes, per certified shape, `<shape file name>.foot`: the write markers
followed by the read markers, one byte per input byte.

A shape file is one recorded entry state with a per-byte marker of what varies per call:

    "TSHAPE01" | regs[11] | stack_size | heap_size | input_len
    | input[input_len] | mask[input_len] | mapped[input_len] | writable[input_len]
    | n_accounts | ix_off | ix_len | n_accounts x (hdr_off, dup_marker, data_len, flags)

All integers are little-endian `u64`. `mask` is non-zero where the byte is per-call data.
`mapped`/`writable` describe the host's multi-region mapping of the same addresses and are used
only to report whether a certified footprint stays inside mapped (writable) bytes.

One tab-separated line per shape is printed.
-/

namespace Trjitt.Analysis.Cli

open Trjitt.Sbpf Trjitt.Ir.SlotSpec Trjitt.Analysis

structure AcctRow where
  hdr     : Nat
  dup     : Nat
  dataLen : Nat
  flags   : Nat
  deriving Inhabited

structure ShapeFile where
  regs      : Array UInt64
  stackSize : Nat
  heapSize  : Nat
  input     : ByteArray
  mask      : ByteArray
  mapped    : ByteArray
  writable  : ByteArray
  accts     : Array AcctRow
  ixOff     : Nat
  ixLen     : Nat

def parseShape (b : ByteArray) : Except String ShapeFile := do
  if b.size < 8 + 14 * 8 then throw "truncated shape file"
  if b.extract 0 8 != "TSHAPE01".toUTF8 then throw "bad shape magic"
  let w (i : Nat) : Nat := (readU64LE b (8 + 8 * i)).toNat
  let regs := (Array.range 11).map fun i => readU64LE b (8 + 8 * i)
  let stackSize := w 11
  let heapSize := w 12
  let n := w 13
  let base := 8 + 14 * 8
  if b.size < base + 4 * n + 24 then throw "truncated shape arrays"
  let tail := base + 4 * n
  let nAcc := (readU64LE b tail).toNat
  if b.size < tail + 24 + 32 * nAcc then throw "truncated account table"
  let accts := (Array.range nAcc).map fun i =>
    let o := tail + 24 + 32 * i
    { hdr := (readU64LE b o).toNat, dup := (readU64LE b (o + 8)).toNat,
      dataLen := (readU64LE b (o + 16)).toNat, flags := (readU64LE b (o + 24)).toNat : AcctRow }
  return {
    regs, stackSize, heapSize
    input := b.extract base (base + n)
    mask := b.extract (base + n) (base + 2 * n)
    mapped := b.extract (base + 2 * n) (base + 3 * n)
    writable := b.extract (base + 3 * n) (base + 4 * n)
    accts
    ixOff := (readU64LE b (tail + 8)).toNat
    ixLen := (readU64LE b (tail + 16)).toNat }

/-- Number of marked footprint bytes whose companion flag (`mapped`/`writable`) is clear. -/
def countOutside (foot flag : ByteArray) : Nat := Id.run do
  let mut n := 0
  for i in [0:foot.size] do
    if foot.get! i != 0 && flag.get! i == 0 then n := n + 1
  return n

def describeInsn (prog : VerifiedProgram) (pc : Nat) : String :=
  if pc < prog.numSlots then
    match prog.insns[pc]! with
    | some i => s!"{repr i}".replace "\n" " "
    | none => "lddw-slot-2"
  else "out-of-range"

def refusalLine (prog : VerifiedProgram) : Refusal → String
  | .fuel pc d => s!"fuel\t{pc}\t{d}\t-"
  | .budget pc d => s!"budget\t{pc}\t{d}\t-"
  | .footprint pc d => s!"footprint\t{pc}\t{d}\t{describeInsn prog pc}"
  | .stuck pc d why => s!"{repr why}\t{pc}\t{d}\t{describeInsn prog pc}"

def hex64 (v : UInt64) : String :=
  let digits := (Nat.toDigits 16 v.toNat)
  "0x" ++ String.ofList digits

def main (args : List String) : IO UInt32 := do
  let rec opts (as : List String) (budget fuel : Nat) (foot : Option String)
      (files : List String) : Nat × Nat × Option String × List String :=
    match as with
    | "--budget" :: n :: rest => opts rest n.toNat! fuel foot files
    | "--fuel" :: n :: rest => opts rest budget n.toNat! foot files
    | "--footprints" :: d :: rest => opts rest budget fuel (some d) files
    | f :: rest => opts rest budget fuel foot (files ++ [f])
    | [] => (budget, fuel, foot, files)
  let (budget, fuel, footDir, files) := opts args defaultBudget 0 none []
  match files with
  | [] =>
    IO.eprintln "usage: trjitt-analyze <program.so> [--budget N] [--fuel N] [--footprints DIR] <shape>..."
    return 2
  | elfPath :: shapes =>
    let elf ← IO.FS.readBinFile elfPath
    let t0 ← IO.monoNanosNow
    match loadProgram elf with
    | .error e => IO.eprintln s!"{elfPath}: {e}"; return 1
    | .ok l =>
      let t1 ← IO.monoNanosNow
      IO.println s!"#program\t{elfPath}\tslots={l.prog.numSlots}\tentry={l.prog.entryPc}\tload_us={(t1 - t0) / 1000}"
      IO.println "#shape\tstatus\tmax_cu\tsteps\tforks\texits\tread_bytes\twritten_bytes\tread_unmapped\twritten_unmapped\twritten_readonly\tnever_written_mask\tunread_lamports_mask\tunread_amount_mask\tanalysis_us\thost_calls\tjoins\tdetail_pc\tdetail_depth\tdetail_insn"
      for path in shapes do
        let bytes ← IO.FS.readBinFile path
        match parseShape bytes with
        | .error e => IO.println s!"{path}\tbad-shape\t{e}"
        | .ok sf =>
          let sh := mkEntryShape l sf.regs sf.stackSize sf.heapSize sf.input sf.mask
          let a0 ← IO.monoNanosNow
          let r := analyze l.prog sh budget (if fuel == 0 then exploreFuel budget else fuel)
          -- force the result before stopping the clock
          let tag := match r with | .ok s => s.maxCu | .error _ => 0
          let a1 ← IO.monoNanosNow
          let us := (a1 - a0 + tag - tag) / 1000
          match r with
          | .error e =>
            IO.println s!"{path}\trefused\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t{us}\t-\t-\t{refusalLine l.prog e}"
          | .ok s =>
            let slots : Array (Option AcctSlot) := sf.accts.map fun a =>
              if a.dup == 0xFF then some { hdr := a.hdr, dataLen := a.dataLen } else none
            let c := summarize r slots
            if let some d := footDir then
              let name := (System.FilePath.mk path).fileName.getD "shape"
              IO.FS.writeBinFile (System.FilePath.mk d / (name ++ ".foot")) (s.writes ++ s.reads)
            IO.println s!"{path}\tcertified\t{s.maxCu}\t{s.steps}\t{s.forks}\t{s.exits}\t{c.readBytes}\t{c.writtenBytes}\t{countOutside s.reads sf.mapped}\t{countOutside s.writes sf.mapped}\t{countOutside s.writes sf.writable}\t{hex64 c.neverWritesMask}\t{hex64 c.unobservedLamportsMask}\t{hex64 c.unobservedSplAmountMask}\t{us}\t{s.hostCalls}\t{s.joins}\t-\t-\t-"
      return 0

end Trjitt.Analysis.Cli

def main (args : List String) : IO UInt32 := Trjitt.Analysis.Cli.main args
