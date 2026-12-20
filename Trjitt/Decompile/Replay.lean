import Trjitt.Decompile.Fee
import Trjitt.Decompile.Hook
import Trjitt.Decompile.Checkpoints
import Trjitt.MainnetInputs

/-! Serialized TransferChecked test cases and independent reference replay. -/
namespace Trjitt.Decompile.Token2022
open Sbpf MainnetBench SvmSyscalls

def programId : ByteArray := ByteArray.mk #[
  6,221,246,225,238,117,143,222,24,66,93,188,228,108,205,218,
  182,26,252,77,131,185,13,39,254,189,249,40,216,161,139,252]

private def le (x : UInt64) :=
  ByteArray.mk ((List.range 8).toArray.map fun i => (x >>> (8*i).toUInt64).toUInt8)

def exampleInput (fee skip : Bool) (amount : UInt64 := 250000)
    (hook : Bool := false) : ByteArray :=
  let z := Sbpf.zeroByteArray
  let mint := keyOf 17
  let auth := keyOf 34
  let feeCfg := le 0 ++ le 9000 ++ ByteArray.mk #[100,0]
  let mintData := z 36 ++ le 1000000 ++ ByteArray.mk #[6,1] ++ z 36
  let mintData := if hook then
    mintData ++ z 83 ++ ByteArray.mk #[1,14,0,64,0] ++ z 32 ++ keyOf 0xab
    else if fee then
    mintData ++ z 83 ++ ByteArray.mk #[1,1,0,108,0] ++ z 72 ++ feeCfg ++ feeCfg else mintData
  let token (owner : ByteArray) (value : UInt64) (extra : Bool) :=
    let plain := mint ++ owner ++ le value ++ z 36 ++ ByteArray.mk #[1] ++ z 56
    -- ImmutableOwner is an empty TLV before the destination fee record.
    let header := if extra then ByteArray.mk #[2,7,0,0,0] else ByteArray.mk #[2]
    if hook then plain ++ ByteArray.mk #[2,15,0,1,0,0]
    else if fee then plain ++ header ++ ByteArray.mk #[2,0,8,0] ++ le 0 else plain
  let acct (key data : ByteArray) : SolanaAccountInput :=
    {key, owner := programId, data, lamports := 10000000}
  (serializeSolanaInput programId #[
    acct (keyOf 85) (token auth 1000000 false), acct mint mintData, acct (keyOf 102) (token (keyOf 119) 5 skip),
    {key := auth, owner := z 32, data := ByteArray.empty, isSigner := true, lamports := 10000000}]
    (ByteArray.mk #[12] ++ le amount ++ ByteArray.mk #[6])).1

/-- Test double only. An optional stubbed address lookup (`0x48504a38`) with
no extra accounts, and a hook CPI (`Contract.invokeRust`) that either
acknowledges the call or aborts without writes. -/
private def fixture (sc : SyscallCfg) (abort : Bool) (stubPda : Bool := true) :
    SyscallHandler := fun hash s =>
  if hash == Contract.invokeRust then
    if abort then .halt .syscallAbort (s.setReg 0 1) else .cont (s.setReg 0 0)
  else if stubPda && hash == 0x48504a38 then .cont (s.setReg 0 0)
  else solanaBuiltinSyscallHandler sc hash s

/-- The double is one of the callees `Hook.Pending.protected` covers: it
meets the CPI contract with an empty footprint. -/
private theorem fixture_contract (sc : SyscallCfg) (abort : Bool) (stubPda : Bool := true) :
    Contract.CpiContract (fixture sc abort stubPda) Contract.invokeRust (fun _ => {}) := by
  refine ⟨fun s _ => ?_, fun _ _ _ _ => trivial⟩
  have hr (v : UInt64) : Contract.Within (Contract.cpi {}) s (s.setReg 0 v) :=
    Contract.within_mk (cu := s.cu) (mem := s.mem) (Contract.set0_size _ _)
      (Contract.set0_other _ _) (fun n => absurd trivial n) (Int64.le_refl _)
      (Contract.Rewrites.refl _ _)
  cases abort
  · exact hr 0
  · exact hr 1

#trjitt_verify_axioms fixture_contract

private def replaySys (p : VerifiedProgram) : SyscallHandler :=
  solanaBuiltinSyscallHandler
    { SyscallCfg.ofProgram p with
      sysvars := [(SYSVAR_CLOCK_ID, le 1 ++ Sbpf.zeroByteArray 32)] }

def replayLoops {elf : ByteArray} (c : Image elf) : IO Unit := do
  IO.println s!"Token-2022 {c.graph.parts.size} components, {(c.graph.parts.filter (·.cyclic)).size} loops"
  let sys := replaySys c.prog
  for (fees, skip) in [(false,false), (true,false), (true,true)] do
    let b := exampleInput fees skip
    let vm := scenarioVm c.loaded c.prog b 200000
    if !fees then
      let checked ← IO.ofExcept (plain c b sys 200000 10000)
      unless readU64LE checked.out.mem.input.data (dst (fields b)) == 250005 do
        throw (IO.userError "incorrect base credit")
    else
      let checked ← IO.ofExcept (withFee c b sys 200000 10000 0)
      unless checked.fee == 2500 && readU64LE checked.out.mem.input.data (dst (fields b)) == 247505 do
        throw (IO.userError "incorrect fee credit")
    let pc := if fees then 3681 else 39444
    let some part := c.graph.componentAt pc | throw (IO.userError "missing component")
    let fn ← if fees then IO.ofExcept (scan c) else pure part.fn
    let x ← IO.ofExcept ((Cursor.start c.prog sys 10000 vm).seek c.graph pc)
    let y ← IO.ofExcept (x.through fn (fun _ => false))
    unless part.cyclic && y.vm.pc == (if fees then 3722 else 39766) do
      throw (IO.userError s!"unexpected component exit at {y.vm.pc}")
    if fees then
      let off := y.vm.getReg 4 - y.vm.getReg 9
      unless off == (if skip then 4 else 0) && y.vm.getReg 1 == 2 do
        throw (IO.userError s!"TLV result {repr y.vm.regs}")
    let out := (← IO.ofExcept (y.finish c.graph)).val
    let .halt .ok ref := runFuel c.prog sys 10000 vm | throw (IO.userError "reference failed")
    unless ref.getReg 0 == 0 && ref.pc == out.pc && ref.cu == out.cu && ref.regs == out.regs &&
      ref.mem.stack.data == out.mem.stack.data && ref.mem.heap.data == out.mem.heap.data &&
      ref.mem.input.data == out.mem.input.data do throw (IO.userError "component replay failed")
    IO.println s!"Loop {pc} → {y.vm.pc} used {x.left - y.left} steps, {200000 - out.cu} total CU"

  for (amount, expected) in [(1, 1), (100, 1), (101, 2), (900001, 9000)] do
    let b := exampleInput true true amount
    let .ok proof := withFee c b sys 200000 10000 0
      | throw (IO.userError s!"fee path rejected amount {amount}")
    let out := proof.out
    unless proof.fee == expected && readU64LE out.mem.input.data proof.pos == expected &&
        readU64LE out.mem.input.data (dst (fields b)) == 5 + amount - expected do
      throw (IO.userError s!"incorrect rounded fee at {amount}")
  let b := exampleInput true false
  if (withFee c b sys 200000 10000 1).toOption.isSome ||
      (withFee c b sys 200000 100 0).toOption.isSome ||
      (plain c b sys 200000 10000).toOption.isSome then
    throw (IO.userError "expected epoch, short fuel and base layout rejection")
  IO.println "Fee rounding, cap, withholding, epoch and layout checks passed"

  let hookInput := exampleInput false false 250000 true
  let vm := scenarioVm c.loaded c.prog hookInput 200000
  let .halt .syscallAbort abortSite := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 10000 vm
    | throw (IO.userError "unexpected built-in result on hook input")
  unless abortSite.pc == 44340 do throw (IO.userError s!"unexpected abort PC {abortSite.pc}")
  for abort in [false, true] do
    for stubPda in [true, false] do
      let hsys := fixture (.ofProgram c.prog) abort stubPda
      let pending ← IO.ofExcept (Hook.pending c hookInput hsys 200000 10000)
      let s := pending.call
      unless s.vm.pc == 44340 do throw (IO.userError "wrong CPI site")
      match s.resume (hsys Contract.invokeRust s.args) with
      | .halt .syscallAbort t => unless abort && t.pc == 44340 do throw (IO.userError "bad abort")
      | .halt .ok t => unless !abort && t.getReg 0 == 0 do throw (IO.userError "bad hook return")
      | _ => throw (IO.userError "unexpected hook result")
  IO.println "Hook fixture passed at PC 44340 on continuation and abort"

end Trjitt.Decompile.Token2022
