import Trjitt.Decompile.AutoLift
import Trjitt.Decompile.TransferPaths
import Trjitt.Decompile.V3
import Trjitt.Decompile.Replay
import Trjitt.Decompile.Multi3
import Trjitt.Decompile.Witness
import Trjitt.Decompile.CheckedInput
import Trjitt.Decompile.SymProbe
import Trjitt.Decompile.Token2022Replay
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
    match stepInsn prog (solanaBuiltinSyscallHandler (.ofProgram prog)) vm with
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
  let .halt .ok out := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 76 vm
    | throw (IO.userError "expected success with 76 steps")
  unless out.pc == decompiled.pc && out.regs == decompiled.regs &&
      out.mem.input.data == decompiled.data && out.cu == vm.cu - 76 &&
      out.mem.heap.data == vm.mem.heap.data && out.mem.stack.data == vm.mem.stack.data &&
      balance decompiled.data src == 750000 && balance decompiled.data dst == 250005 do
    throw (IO.userError "reference and decompiled results differ")
  let .halt .outOfCompute _ := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 75 vm
    | throw (IO.userError "expected a short-fuel halt")
  let .halt .outOfCompute _ := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 76 { vm with cu := 75 }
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
    let .halt .ok st := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 76 init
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

private def checkedRegression (elf : ByteArray) : IO Unit := do
  let c ← match certifyChecked elf with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  for n in [0, 1, 7, 8, 9, 354, 355, 356, 4096] do
    let b := transferCheckedInput (zeroByteArray n)
    if n == 355 then
      if transferCheckedGuard b then throw (IO.userError "unexpected multisig match")
      continue
    unless transferCheckedGuard b do
      throw (IO.userError s!"input leaves the certified TransferChecked path at authority length {n}")
    let vm := scenarioVm c.image c.prog b 200000
    let sp := vm.getReg 10
    let result := transferChecked b sp
    let .halt .ok out := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 105 vm
      | throw (IO.userError s!"expected success with 105 steps at authority length {n}")
    let framed := pokes vm sp (transferCheckedSpills b sp)
    unless out.pc == result.pc && out.regs == result.regs && out.mem.input.data == result.data &&
        out.cu == vm.cu - 105 && out.mem.stack.data == framed.mem.stack.data &&
        out.mem.heap.data == vm.mem.heap.data &&
        readU64LE result.data checkedSrc == 750000 && readU64LE result.data checkedDst == 250005 do
      throw (IO.userError s!"reference and decompiled TransferChecked differ at authority length {n}")
  let b := transferCheckedInput ByteArray.empty
  let vm := scenarioVm c.image c.prog b 200000
  let .halt .outOfCompute _ := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 104 vm
    | throw (IO.userError "expected a short-fuel halt")
  let .halt .outOfCompute _ := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 105 { vm with cu := 104 }
    | throw (IO.userError "expected a short-CU halt")
  -- Change the offset of the debit store in a copy. The new slot still decodes.
  let changed := elf.set! (c.image.textFileOff + 8 * 5448 + 2) 161
  let .error "relocated text does not match the certified TransferChecked path" := certifyChecked changed
    | throw (IO.userError "expected a TransferChecked code mismatch")
  let ix := Layout.after checkedAuthority 0 + 8
  for other in #[b.set! ix 3, b.set! (ix + 9) 7, b.set! (Layout.data mintAccount + 45) 0,
                 b.set! (mintAccount + 8) 0x12, b.set! (checkedAuthority + 1) 0, b.set! 205 1,
                 b.set! 168 1, b.set! 0 3, write64 b checkedSrc 1, write64 b (ix + 1) 0,
                 b.extract 0 (ix + 9)] do
    if transferCheckedGuard other then throw (IO.userError "unexpected TransferChecked guard acceptance")
  IO.println <| s!"TransferChecked passed, 105 CU, source {readU64LE b checkedSrc} → 750000, " ++
    s!"destination {readU64LE b checkedDst} → 250005, one stack spill"

private def token2022StaticRegression (elf22 : ByteArray) : IO Unit := do
  let c ← match Token2022Static.certify elf22 with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  -- Perturb the store offset at PC 31779 (`stx .b8 [r2+64], r3` -> `stx .b8 [r2+65], r3`)
  -- and confirm `certify` rejects the modified ELF even though the slot still decodes.
  let tampered := elf22.set! (c.image.textFileOff + 8 * 31779 + 2) 65
  let .error "Token-2022 relocated text does not match certified paths" :=
      Token2022Static.certify tampered
    | throw (IO.userError "expected Token-2022 static code mismatch")
  let sys := solanaBuiltinSyscallHandler (.ofProgram c.prog)
  for (srcImm, dstImm) in [(false, false), (true, false), (false, true), (true, true)] do
    let b := Token2022Static.Witnesses.buildAtaWitness srcImm dstImm
    let steps := Token2022Static.ataSteps srcImm dstImm
    let cu := Token2022Static.ataCu srcImm dstImm
    let vm := scenarioVm c.image c.prog b 200000
    let .halt .ok out := runFuel c.prog sys steps vm
      | throw (IO.userError s!"Token-2022 ATA ({srcImm}, {dstImm}) did not halt ok")
    unless out.getReg 0 == 0 && out.cu.toInt == vm.cu.toInt - (cu : Int) &&
        out.mem.input.data == Token2022.credited b 0 do
      throw (IO.userError s!"Token-2022 ATA ({srcImm}, {dstImm}) mismatch")
  for byPerm in [true, false] do
    let b := Token2022Static.Witnesses.buildKycWitness byPerm
    let steps := Token2022Static.kycSteps byPerm
    let cu := Token2022Static.kycCu byPerm
    let vm := scenarioVm c.image c.prog b 200000
    let .halt .ok out := runFuel c.prog sys steps vm
      | throw (IO.userError s!"Token-2022 KYC ({byPerm}) did not halt ok")
    unless out.getReg 0 == 0 && out.cu.toInt == vm.cu.toInt - (cu : Int) &&
        out.mem.input.data == Token2022.credited b 0 do
      throw (IO.userError s!"Token-2022 KYC ({byPerm}) mismatch")
  IO.println <| "Token-2022 static TransferChecked certified (165B plain 1791 CU, " ++
    "170B ImmutableOwner ATAs 2031 CU, 207B KYC PermanentDelegate + 170B ATAs 3011 CU)"

/-- Run the public CLI and ask Lean to elaborate its actual output.
Keep the generated modules for inspection. -/
private def checkLift (file ns : String) (limit : Nat) (guards : List Nat)
    (extra : Array String := #[]) (claims : List String := []) : IO Unit := do
  let dest := s!"/tmp/trjitt_autolift_test_{ns}_{← IO.Process.getPID}.lean"
  let cmd := (← IO.appPath).toString
  let lifted ← IO.Process.output { cmd, args := #["--lift", file, "--max-blocks", toString limit,
    "--ns", ns, "--out", dest] ++ extra }
  unless lifted.exitCode == 0 do throw (IO.userError (lifted.stdout ++ lifted.stderr))
  -- Make an empty or branch-free proposal fail elaboration as well.
  IO.FS.withFile dest .append fun h => do
    h.putStrLn s!"#trjitt_verify_axioms {ns}.entry_wp"
    for name in claims do h.putStrLn s!"#trjitt_verify_axioms {ns}.{name}"
    for pc in guards do h.putStrLn s!"#trjitt_verify_axioms {ns}.arms_{pc}"
  let checked ← IO.Process.output { cmd := "lake", args := #["env", "lean", "-DwarningAsError=true", dest] }
  unless checked.exitCode == 0 do throw (IO.userError (checked.stdout ++ checked.stderr))
  IO.println s!"Kernel checked {dest} {lifted.stderr.trimAscii}"

/-- Exercise each program error with the budgets of TransferCertificate.scenario.
The zero-amount delegate path clears its tag before rejecting the owner. -/
private def checkTransferResults {elf : ByteArray} (c : Token.TransferCertificate elf)
    (b : ByteArray) : IO Unit := do
  let data := Layout.data Token.srcHeader
  let flag := data + Token.Account.delegateTagAt
  let state := data + Token.Account.stateAt
  let zero := (write64 b (Token.ixData b + 1) 0).set! (Token.srcHeader + 40) 0
  let delegate := blitBytesSlice (zero.set! flag 1) (data + 76) b (Token.authHeader + 8) 32
  let cases : List (ByteArray × UInt64) :=
    [(b, 0), (b.set! state 3, 0x400000000), (delegate, 0x700000000),
     (b.set! (Token.authHeader + 1) 0, 0x800000000), (b.set! state 0, 0xa00000000),
     (write64 b (data + Token.Account.amountAt) 1, 1), (b.set! data 0, 3),
     (b.set! (data + 32) 0, 4), (b.set! state 2, 17)]
  for (input, expected) in cases do
    let (code, bytes) := match Token.processTransfer input with
      | .ok out => (0, out)
      | .err e out => (e.toCode, out)
    let vm := scenarioVm c.image c.prog input 268
    let .halt .ok t := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 168 vm
      | throw (IO.userError s!"Transfer did not exit normally for code {expected}")
    unless expected == code && code == t.getReg 0 && bytes == t.mem.input.data do
      throw (IO.userError s!"Transfer output mismatch for code {expected}")
    if code == 0x700000000 && bytes.get! flag != 0 then
      throw (IO.userError "expected the delegate tag to clear before rejection")
  IO.println "Transfer exact post-state passed for success and all eight errors"

private def checkStatic (elf b : ByteArray) : IO Unit := do
  let c ← IO.ofExcept (Token.certifyTransfer elf)
  checkTransferResults c b
  let corrupt := elf.set! (c.image.textFileOff + 8 * 5184 + 2) 161
  if (Token.certifyTransfer corrupt).isOk then throw (IO.userError "unexpected Transfer certificate")
  let market ← pinned "lean_proof_market.so"
  let _ ← IO.ofExcept (V3.certifyMarket market)
  let vault := s!"/tmp/trjitt_autolift_test_vault_{← IO.Process.getPID}.so"
  IO.FS.writeBinFile vault V3.v3VaultElf
  checkLift vault "VaultLift" 64 [2, 5, 39, 40]
  -- Split the first block at PC 1, the conditional jump. Both successors
  -- reach the exit. This also exercises sectionless legacy input.
  let text : ByteArray := ⟨#[0xb7,0,0,0,0,0,0,0, 0x15,1,1,0,0,0,0,0,
    0xb7,0,0,0,1,0,0,0, 0x95,0,0,0,0,0,0,0]⟩
  for (ver, ns) in [(Version.v1, "V1Lift"), (Version.v2, "V2Lift")] do
    let file := s!"/tmp/trjitt_autolift_test_{ns}_{← IO.Process.getPID}.so"
    IO.FS.writeBinFile file (writeElf ver text)
    checkLift file ns 3 [1] #["--entry", "1"]
  checkLift "corpus/mainnet/spl_token_2022.so" "TokenScan" 155 [] #["--whole", "--entry", "3681"]
    ["whole_wp", "loop_3681_wp", "proc_46586_summary"]
  checkLift "corpus/mainnet/lean_proof_market.so" "MarketLift" 16 [7, 16]
  checkLift "corpus/mainnet/spl_token.so" "TransferLift" 16 [226, 337]

def main (args : List String) : IO Unit := do
  match args with
  | "--lift" :: file :: opts => AutoLift.runCli file opts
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
      if args == ["--check"] then checkStatic elf sc.input
      regression elf sc.input
      unless (← emitPath elf (transferCheckedInput .empty) "SplToken" "transferChecked") ==
          (← IO.FS.readFile "Trjitt/Decompile/Checked.lean") do
        throw (IO.userError "Checked.lean differs from the emitted module")
      checkedRegression elf
      let elf22 ← pinned "spl_token_2022.so"
      Token2022.replayLoops (← IO.ofExcept (Trjitt.Decompile.decompile elf22))
      token2022StaticRegression elf22
      Token2022FullSpec.replay elf22
      let .ok _ := Multi3.certify elf22 | throw (IO.userError "__multi3 certificate rejected")
      IO.println s!"__multi3 summary covers {Multi3.callers.length} call sites"
    else IO.print proposal
  | ["--emit-checked"] =>
    IO.print (← emitPath (← pinned "spl_token.so") (transferCheckedInput .empty) "SplToken" "transferChecked")
  | ["--sym"] =>
    Sym.probeTransferChecked (← IO.ofExcept (Trjitt.Decompile.decompile (← pinned "spl_token_2022.so")))
  | _ => throw (IO.userError "usage: trjitt-decompile [--lift ELF [--whole|--loops] [--entry PC] [--max-blocks N] [--ns NAME] [--out FILE] | --check | --emit [ELF INPUT] | --emit-checked | --sym]")
