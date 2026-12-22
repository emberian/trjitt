import Trjitt.Analysis.Contract

/-!
# Host-facing driver of the static contract analysis

`loadProgram` verifies an ELF exactly as the native compile path does, `mkEntryShape` builds an
entry shape from the buffers a host passes, and `summarize` condenses an analysis result into
the fixed-layout `ContractSummary` that `trjitt_host_analyze_elf` returns.

Every per-account bit of the summary is the value of one of the checkers the theorems in
`Trjitt.Analysis.Contract` take as a hypothesis (`neverWrites`, `unobservedLamports`,
`unobservedSplAmount`, `writeSpanOk`), evaluated on the analysis result. Nothing here is
trusted beyond that: a write span is reported only after `writeSpanOk` accepted it.
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec

structure Loaded where
  prog    : VerifiedProgram
  rodata  : ByteArray
  roVaddr : UInt64

/-- Parse, relocate and verify an ELF exactly as the native compile path does. -/
def loadProgram (elf : ByteArray) : Except String Loaded :=
  match Trjitt.ElfReloc.loadRelocatedElf elf with
  | .error msg => .error s!"elf: {msg}"
  | .ok rel =>
    match Version.ofFlags rel.eFlags with
    | none => .error s!"unsupported e_flags {rel.eFlags}"
    | some ver =>
      let cfg : AgaveConfig := { textVaddr := rel.textVaddr }
      match verifyProgramWithConfig ver rel.text rel.entryPc cfg with
      | .error e => .error s!"verify: {repr e}"
      | .ok prog =>
        .ok { prog, rodata := rel.rodata
              roVaddr := if ver.lowerRodataVaddr then 0 else rel.rodataVaddr }

/-- Entry shape for a flat context: zeroed stack and heap of the given sizes, `input` as the
    template and `mask` (non-zero = varies per call) as its markers. -/
def mkEntryShape (l : Loaded) (regs : Array UInt64) (stackSize heapSize : Nat)
    (input mask : ByteArray) : EntryShape :=
  { tmpl := {
      regs := regs
      pc := l.prog.entryPc
      cu := 0
      frames := #[]
      mem := {
        rodata := { vaddr := l.roVaddr, data := l.rodata, writable := false }
        stack  := { vaddr := 0x200000000, data := zeroByteArray stackSize, writable := true }
        heap   := { vaddr := 0x300000000, data := zeroByteArray heapSize, writable := true }
        input  := { vaddr := 0x400000000, data := input, writable := true } } }
    marks := {
      regs := zeroByteArray 16
      stack := zeroByteArray stackSize
      heap := zeroByteArray heapSize
      input := mask } }

/-- Default limit on abstract steps. -/
def defaultBudget : Nat := 100000

/-- Explorer fuel for `steps` abstract steps: each may be followed by merges and switches. -/
def exploreFuel (steps : Nat) : Nat := 64 * steps + 64

/-- Accounts the per-account masks cover. -/
def maxSummaryAccounts : Nat := 64

def countSet (b : ByteArray) : Nat := Id.run do
  let mut n := 0
  for i in [0:b.size] do
    if b.get! i != 0 then n := n + 1
  return n

/-- Bit `i` set iff account `i` is a non-duplicate slot satisfying `f` (`i < 64`). -/
def acctMask (accts : Array (Option AcctSlot)) (f : AcctSlot → Bool) : UInt64 := Id.run do
  let mut m : UInt64 := 0
  for i in [0:min accts.size maxSummaryAccounts] do
    match accts[i]! with
    | some a => if f a then m := m ||| ((1 : UInt64) <<< i.toUInt64)
    | none => pure ()
  return m

/-- Smallest interval `[lo, hi)` of data offsets containing every written data byte of the
    account (`(0, 0)` when none is written). -/
def writeSpan (res : Summary) (a : AcctSlot) : Nat × Nat := Id.run do
  let mut lo := a.dataLen
  let mut hi := 0
  for k in [0:a.dataLen] do
    if res.writes.get! (a.hdr + 88 + k) != 0 then
      if k < lo then lo := k
      hi := k + 1
  if hi == 0 then return (0, 0) else return (lo, hi)

/-- The write span, kept only if the proved checker accepts it; the whole data otherwise. -/
def checkedWriteSpan (res : Summary) (a : AcctSlot) : Nat × Nat :=
  let (lo, hi) := writeSpan res a
  if writeSpanOk res a lo hi then (lo, hi) else (0, a.dataLen)

def whyCode : Why → UInt32
  | .pcOutOfRange => 1 | .lddwSecondSlot => 2 | .badRegister => 3 | .aluFault => 4
  | .aluUnknownFault => 5 | .unknownAddress => 6 | .unmappedAccess => 7 | .storeRejected => 8
  | .callTarget => 9 | .callDepth => 10 | .unknownFramePointer => 11
  | .unknownCallTarget => 12 | .syscall => 13

/-- Fixed-layout summary of one entry shape (`trjitt_contract_summary_t`). -/
structure ContractSummary where
  certified                : Bool
  /-- 0 certified, 1 path too long, 2 step budget, 3 footprint, 4 refused step, 5 bad program. -/
  refusalKind              : UInt32 := 0
  refusalWhy               : UInt32 := 0
  nAccounts                : UInt32 := 0
  refusalPc                : UInt64 := 0
  maxCu                    : UInt64 := 0
  neverWritesMask          : UInt64 := 0
  unobservedLamportsMask   : UInt64 := 0
  unobservedSplAmountMask  : UInt64 := 0
  readBytes                : UInt64 := 0
  writtenBytes             : UInt64 := 0
  steps                    : UInt64 := 0
  forks                    : UInt64 := 0
  exits                    : UInt64 := 0
  /-- Host-call instructions on explored paths; `0` means no path makes a syscall
      (`pure_no_syscall_run` then needs no assumption on the handler). -/
  hostCalls                : UInt64 := 0
  writeLo                  : Array UInt32 := #[]
  writeHi                  : Array UInt32 := #[]
  deriving Inhabited

def summarize (r : Except Refusal Summary) (accts : Array (Option AcctSlot)) : ContractSummary :=
  match r with
  | .error (.fuel pc _) => { certified := false, refusalKind := 1, refusalPc := pc.toUInt64 }
  | .error (.budget pc _) => { certified := false, refusalKind := 2, refusalPc := pc.toUInt64 }
  | .error (.footprint pc _) => { certified := false, refusalKind := 3, refusalPc := pc.toUInt64 }
  | .error (.stuck pc _ why) =>
    { certified := false, refusalKind := 4, refusalWhy := whyCode why, refusalPc := pc.toUInt64 }
  | .ok res =>
    let spans := (accts.extract 0 maxSummaryAccounts).map fun
      | some a => checkedWriteSpan res a
      | none => (0, 0)
    { certified := true
      nAccounts := accts.size.toUInt32
      maxCu := res.maxCu.toUInt64
      neverWritesMask := acctMask accts (neverWrites res)
      unobservedLamportsMask := acctMask accts (unobservedLamports res)
      unobservedSplAmountMask := acctMask accts (unobservedSplAmount res)
      readBytes := (countSet res.reads).toUInt64
      writtenBytes := (countSet res.writes).toUInt64
      steps := res.steps.toUInt64
      forks := res.forks.toUInt64
      exits := res.exits.toUInt64
      hostCalls := res.hostCalls.toUInt64
      writeLo := spans.map fun p => p.1.toUInt32
      writeHi := spans.map fun p => p.2.toUInt32 }

def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32 (pushU32 b v.toUInt32) (v >>> 32).toUInt32

/-- Size of `trjitt_contract_summary_t`. -/
def summaryBytes : Nat := 0x270

/-- Little-endian image of `trjitt_contract_summary_t` (`include/trjitt_host.h`). The
    `analysis_ns` word is filled by the caller. -/
def ContractSummary.toBytes (c : ContractSummary) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity summaryBytes
  b := pushU32 b (if c.certified then 1 else 0)
  b := pushU32 b c.refusalKind
  b := pushU32 b c.refusalWhy
  b := pushU32 b c.nAccounts
  for v in [c.refusalPc, c.maxCu, c.neverWritesMask, c.unobservedLamportsMask,
            c.unobservedSplAmountMask, c.readBytes, c.writtenBytes, c.steps, c.forks, c.exits,
            c.hostCalls, 0] do
    b := pushU64 b v
  for i in [0:maxSummaryAccounts] do
    b := pushU32 b (c.writeLo.getD i 0)
  for i in [0:maxSummaryAccounts] do
    b := pushU32 b (c.writeHi.getD i 0)
  return b

end Trjitt.Analysis
