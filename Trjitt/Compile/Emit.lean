import Trjitt.Lcnf.Elf
import Trjitt.Compile.WethLcnf

/-!
# `trjitt-compile`: write the ELF of a registered LCNF function

`trjitt-compile <program> <out.elf>` runs `compileToElf` on the registered
`LcnfFun` named `<program>` and writes `out.elf`, and writes `stepBound` of the
loaded program in decimal (or `none` when its control-flow graph has a cycle)
on one line to `out.elf.stepbound`. `compileToElf_sound` is the statement about
those bytes and `compileToElf_start_stepBound` the one about the bound; this
executable computes the `out` they quantify over. The registered programs are
`solanaVault`, `countdownLoop` and `wethTransfer`.

Two more commands run what was written, for observation:

* `trjitt-compile run <program> <elf> <input> [cu]` loads `<elf>` with
  `parseElf` and `verifyProgramWithConfig` under `AgaveConfig.forElf`, starts
  it in `MainnetBench.scenarioVm` with the serialized input read from
  `<input>` (default 200000 compute units), runs
  `runFuel _ defaultSyscallHandler`, and prints the exit code, `r0`, the
  compute units used and the instruction count. It also evaluates the
  registered function on `[0x400000000]` and the same memory
  (`evalLcnfFun`) and prints whether the two agree as `OutcomeMatch`
  requires.
* `trjitt-compile weth-input <out> <signer 0|1> <holder balance>
  <recipient balance> <wad>` writes the serialized input of
  `Trjitt.Compile.Weth.wethTransfer` for three accounts laid out as that
  module describes, balances in decimal. `run` on the `wethTransfer` program
  also prints the two balances after the run.
-/

namespace Trjitt.Compile.Emit

open Trjitt.Sbpf Trjitt.Lcnf Trjitt.SvmSyscalls

/-- The programs `trjitt-compile` knows by name. -/
def programs : List (String × LcnfFun) :=
  [ ("solanaVault", solanaVaultFun),
    ("countdownLoop", countdownLoopFun),
    ("wethTransfer", Trjitt.Compile.Weth.wethTransferLcnf) ]

def findProgram (name : String) : IO LcnfFun :=
  match programs.lookup name with
  | some f => pure f
  | none => throw <| IO.userError
      s!"unknown program {name}; known: {String.intercalate ", " (programs.map Prod.fst)}"

/-- Four little-endian 64-bit limbs of `n mod 2^256`. -/
def u256Bytes (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    out := out.push (n / 256 ^ i % 256).toUInt8
  return out

def readU256 (b : ByteArray) (off : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:32] do
    n := n + (b.get! (off + i)).toNat * 256 ^ i
  return n

def keyOf (b : UInt8) : ByteArray := ⟨(List.range 32).toArray.map fun _ => b⟩

/-- The serialized input of `wethTransfer`: account 0 the holder (key `0x11..`), account 1 the
    holder's balance account (key `0x22..`, data the holder's key and `holder`), account 2 the
    recipient's (key `0x33..`, data the recipient key `0x44..` and `recipient`), instruction
    data `wad`. -/
def wethInput (signer : Bool) (holder recipient wad : Nat) : ByteArray :=
  let owner := keyOf 0x55
  let acc0 : SolanaAccountInput :=
    { key := keyOf 0x11, owner := zeroByteArray 32, lamports := 1000000,
      data := ByteArray.empty, isSigner := signer, isWritable := false }
  let acc1 : SolanaAccountInput :=
    { key := keyOf 0x22, owner, lamports := 1000000, data := keyOf 0x11 ++ u256Bytes holder }
  let acc2 : SolanaAccountInput :=
    { key := keyOf 0x33, owner, lamports := 1000000, data := keyOf 0x44 ++ u256Bytes recipient }
  (serializeSolanaInput owner #[acc0, acc1, acc2] (u256Bytes wad)).1

def exitName : ExitCode → String
  | .ok => "ok" | .outOfCompute => "outOfCompute" | .divByZeroOrOverflow => "divByZeroOrOverflow"
  | .accessViolation => "accessViolation" | .callDepthExceeded => "callDepthExceeded"
  | .invalidCallTarget => "invalidCallTarget" | .executionOverrun => "executionOverrun"
  | .syscallAbort => "syscallAbort"

def outcomeName : LcnfOutcome → String
  | .ok v _ => s!"ok {v}"
  | .abort c _ => s!"abort {c}"
  | .trap c => s!"trap {exitName c}"
  | .outOfFuel => "outOfFuel"
  | .typeError => "typeError"

/-- Whether a halted run matches an outcome as `OutcomeMatch` states it, comparing the
    writable regions' bytes for memory. -/
def outcomeMatchB (k : Nat) (res : LcnfOutcome) (code : ExitCode) (st : VmState) : Bool :=
  let mem := frameMask k st.mem
  let memEq (m : GuestMem) : Bool :=
    mem.input.data == m.input.data && mem.stack.data == m.stack.data &&
      mem.heap.data == m.heap.data
  match res with
  | .ok v m => code == .ok && st.getReg 0 == v && memEq m
  | .abort c m => code == .ok && st.getReg 0 == c && memEq m
  | .trap c => code == c
  | _ => false

def compileCmd (name path : String) : IO UInt32 := do
  let f ← findProgram name
  match compileToElf f with
  | .error e => throw <| IO.userError s!"compileToElf {name}: {repr e}"
  | .ok out =>
    IO.FS.writeBinFile path out.elf
    let bound := match stepBound out.prog with
      | some b => s!"{b}"
      | none => "none"
    IO.FS.writeFile (path ++ ".stepbound") (bound ++ "\n")
    IO.println s!"{name}: {out.elf.size} bytes, {out.prog.numSlots} slots, {out.frameWords} frame words, entry {out.prog.entryPc}, stepBound {bound} -> {path}, {path}.stepbound"
    pure 0

/-- Load `elf`, run it from `MainnetBench.scenarioVm` on `input` with `cuLimit` compute units, and
    print what happened; with `f? = some f`, also evaluate `f` on `[0x400000000]` and the same
    memory and print whether the run matches the evaluation as `OutcomeMatch` states. With
    `weth`, print the two balances of `wethTransfer`'s accounts after the run. -/
def runElf (label : String) (f? : Option LcnfFun) (weth : Bool) (elf input : ByteArray)
    (cuLimit : Nat) : IO Unit := do
  let image ← match parseElf elf with
    | .ok i => pure i
    | .error e => throw <| IO.userError s!"parseElf: {repr e}"
  let prog ← match verifyProgramWithConfig image.version image.text image.entryPc
      (AgaveConfig.forElf image) with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"verifyProgramWithConfig: {repr e}"
  let cu : Int64 := Int64.ofNat cuLimit
  let st0 := MainnetBench.scenarioVm image prog input cu
  let (code, st') := match runFuel prog defaultSyscallHandler (cuLimit + 16) st0 with
    | .halt c s => (c, s)
    | .cont s => (.outOfCompute, s)
  let used := (cu - st'.cu).toInt.toNat
  IO.println s!"{label}: exit {exitName code}, r0 {st'.getReg 0}, compute units {used}"
  if weth then
    IO.println s!"  holder balance {readU256 st'.mem.input.data 10464}, recipient balance {readU256 st'.mem.input.data 20864}"
  if let some f := f? then
    let k := frameWords f
    let res := evalLcnfFun 100000 f [0x400000000] (frameMask k st0.mem)
    IO.println s!"  evalLcnfFun: {outcomeName res}; run matches it: {outcomeMatchB k res code st'}"

def runCmd (name elfPath inputPath : String) (cuLimit : Nat) : IO UInt32 := do
  let f? := programs.lookup name
  runElf s!"{name} on {inputPath}" f? (name == "wethTransfer") (← IO.FS.readBinFile elfPath)
    (← IO.FS.readBinFile inputPath) cuLimit
  pure 0

def wethInputCmd (path signer holder recipient wad : String) : IO UInt32 := do
  let nat (s : String) : IO Nat := match s.toNat? with
    | some n => pure n
    | none => throw <| IO.userError s!"not a natural number: {s}"
  let bytes := wethInput (signer != "0") (← nat holder) (← nat recipient) (← nat wad)
  IO.FS.writeBinFile path bytes
  IO.println s!"{path}: {bytes.size} bytes"
  pure 0

def usage : String :=
  "usage: trjitt-compile <program> <out.elf>\n" ++
  "       trjitt-compile run <program> <elf> <input> [compute units]\n" ++
  "       trjitt-compile weth-input <out> <signer 0|1> <holder balance> <recipient balance> <wad>"

end Trjitt.Compile.Emit

open Trjitt.Compile.Emit in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["run", name, elf, input] => runCmd name elf input 200000
  | ["run", name, elf, input, cu] => runCmd name elf input (cu.toNat?.getD 200000)
  | ["weth-input", path, signer, holder, recipient, wad] =>
    wethInputCmd path signer holder recipient wad
  | [name, path] => compileCmd name path
  | _ => IO.eprintln usage; pure 2
