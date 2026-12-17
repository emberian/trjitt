import Trjitt.Decompile.Replay
import Trjitt.Decompile.Multi3
import Trjitt.Decompile.Witness
import Trjitt.Decompile.SymProbe
import Trjitt.MainnetInputs

/-!
# Trace extraction and the SPL Token certificate regression

The trace is an untrusted proposal. The generated command rechecks every
fetch and transition in Lean, independently of the concrete input used here.
-/

open Trjitt.Sbpf Trjitt.MainnetBench Trjitt.SvmSyscalls
open Trjitt.Decompile Trjitt.Decompile.SplToken

private def hexByte (x : UInt8) : String :=
  let ds := String.ofList (Nat.toDigits 16 x.toNat)
  if x < 16 then "0" ++ ds else ds

private def pinned (file : String) : IO ByteArray := do
  let b ← IO.FS.readBinFile ("corpus/mainnet/" ++ file)
  let hash := String.join ((sha256 b).data.toList.map hexByte)
  let manifest ← IO.FS.readFile "corpus/mainnet.sha256"
  unless (manifest.splitOn "\n").any (·.startsWith (hash ++ "  " ++ file ++ "  ")) do
    throw (IO.userError s!"manifest mismatch for {file}, got {hash}")
  return b

private def traceWords (image : LoadedElf) (prog : VerifiedProgram)
    (initial : VmState) : IO String := do
  let mut vm := initial
  let mut rows := #[]
  let mut row := ""
  let mut next := none
  let mut count := 0
  for _ in [:initial.cu.toInt.toNat] do
    let pc := vm.pc
    if pc ≥ prog.numSlots then throw (IO.userError "execution overrun")
    if next != some pc then
      if !row.isEmpty then rows := rows.push (row ++ "\"")
      row := s!"  {pc} \""
      count := 0
    else
      row := row ++ (if count % 5 == 0 then "\n        " else " ")
    for j in [:8] do row := row ++ hexByte (image.text.get! (pc * 8 + j))
    count := count + 1
    next := some (pc + 1)
    match stepInsn prog solanaBuiltinSyscallHandler vm with
    | .cont st => vm := st
    | .halt .ok _ => return ",\n".intercalate (rows.push (row ++ "\"")).toList
    | .halt code _ => throw (IO.userError s!"reference halt at {pc}: {repr code}")
  throw (IO.userError "trace exceeds CU budget")

private def emitPath (elf b : ByteArray)
    (ns fn : String) : IO String := do
  let .ok image := parseElf elf | throw (IO.userError "ELF relocation failed")
  unless image.version == .v0 do throw (IO.userError "expected v0")
  let .ok p := verifyProgram image.version image.text image.entryPc
    | throw (IO.userError "verification failed")
  let rows ← traceWords image p (scenarioVm image p b 200000)
  return s!"import Trjitt.Decompile.Generate\n\nnamespace Trjitt.Decompile.{ns}\n\n" ++
    "set_option maxHeartbeats 3000000\nset_option maxRecDepth 32768\n" ++
    "set_option synthInstance.maxSize 2048\n\n" ++
    s!"#decompile {fn} from [\n{rows}\n]\n\n" ++
    s!"#trjitt_verify_axioms {fn}_returns\nend Trjitt.Decompile.{ns}\n"

private def regression (elf b : ByteArray) : IO Unit := do
  let c ← match certify elf with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  unless transferGuard b do throw (IO.userError "input leaves the certified Transfer path")
  let vm := scenarioVm c.image c.prog b 200000
  let decompiled := transfer b (vm.getReg 10)
  let .halt .ok out := runFuel c.prog solanaBuiltinSyscallHandler 76 vm
    | throw (IO.userError "expected success with 76 steps")
  unless out.pc == decompiled.pc && out.regs == decompiled.regs &&
      out.mem.input.data == decompiled.data && out.cu == vm.cu - 76 &&
      out.mem.heap.data == vm.mem.heap.data && out.mem.stack.data == vm.mem.stack.data &&
      balance decompiled.data src == 750000 && balance decompiled.data dst == 250005 do
    throw (IO.userError "reference and decompiled results differ")
  let .halt .outOfCompute _ := runFuel c.prog solanaBuiltinSyscallHandler 75 vm
    | throw (IO.userError "expected a short-fuel halt")
  let .halt .outOfCompute _ := runFuel c.prog solanaBuiltinSyscallHandler 76 { vm with cu := 75 }
    | throw (IO.userError "expected a short-CU halt")
  -- Change a store offset in a copy. The new slot still decodes.
  let changed := elf.set! (c.image.textFileOff + 8 * 5184 + 2) 161
  let .error "relocated text does not match the certified path" := certify changed
    | throw (IO.userError "expected a code mismatch")
  for n in [1, 7, 8, 9, 354, 355, 356, 4096] do
    let some sc := (splTokenScenariosWithAuthority (zeroByteArray n)).find? (·.label == "Transfer")
      | throw (IO.userError "missing layout scenario")
    if n == 355 then
      if transferGuard sc.input then throw (IO.userError "unexpected multisig match")
      continue
    let init := scenarioVm c.image c.prog sc.input 76
    unless transferGuard sc.input && instruction sc.input == Layout.after authority n + 8 do
      throw (IO.userError s!"unexpected layout at authority length {n}")
    let .halt .ok st := runFuel c.prog solanaBuiltinSyscallHandler 76 init
      | throw (IO.userError "variable layout did not return")
    let result := transfer sc.input (init.getReg 10)
    unless st.regs == result.regs && st.mem.input.data == result.data && st.cu == 0 do
      throw (IO.userError s!"reference mismatch at authority length {n}")
  let ix := instruction b
  for other in #[b.set! ix 7, b.set! 205 1, b.set! (authority + 1) 0, write64 b src 1,
                 write64 b (ix + 1) 0, b.extract 0 (ix + 8)] do
    if transferGuard other then throw (IO.userError "unexpected guard acceptance")
  IO.println s!"SPL Token v0, {c.prog.numSlots} slots, {c.image.relocCount} relocations"
  IO.println <| s!"Transfer passed, 76 CU, source {balance b src} → {balance decompiled.data src}, " ++
    s!"destination {balance b dst} → {balance decompiled.data dst}"
  IO.println "Variable authority layouts, short budgets, code and input exclusions passed"

def main (args : List String) : IO Unit := do
  match args with
  | ["--emit", elfPath, inputPath] =>
    IO.print (← emitPath (← IO.FS.readBinFile elfPath) (← IO.FS.readBinFile inputPath) "Example" "examplePath")
  | [] | ["--check"] | ["--emit"] =>
    let elf ← pinned "spl_token.so"
    let some sc := splTokenScenarios.find? (·.label == "Transfer")
      | throw (IO.userError "missing Transfer scenario")
    let proposal ← emitPath elf sc.input "SplToken" "transfer"
    if args != ["--emit"] then
      unless proposal == (← IO.FS.readFile "Trjitt/Decompile/Transfer.lean") do
        throw (IO.userError "Transfer.lean differs from the emitted module")
      regression elf sc.input
      let elf22 ← pinned "spl_token_2022.so"
      Token2022.replayLoops (← IO.ofExcept (Trjitt.Decompile.decompile elf22))
      let .ok _ := Multi3.certify elf22 | throw (IO.userError "__multi3 certificate rejected")
      IO.println s!"__multi3 summary covers {Multi3.callers.length} call sites"
    else IO.print proposal
  | ["--sym"] =>
    Sym.probeTransferChecked (← IO.ofExcept (Trjitt.Decompile.decompile (← pinned "spl_token_2022.so")))
  | _ => throw (IO.userError "usage: trjitt-decompile [--check | --emit [ELF INPUT] | --sym]")
