import Trjitt.SvmSyscalls

/-! Shared serialized mainnet scenarios and initial reference machine state. -/

namespace Trjitt.MainnetBench

open Trjitt.Sbpf Trjitt.SvmSyscalls

def keyOf (b : UInt8) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity 32
    for _ in [0:32] do
      out := out.push b
    return out

/-- Base58-decoded `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` (SPL Token program id). -/
def splTokenProgramId : ByteArray := ByteArray.mk #[
  0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
  0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9]

structure ExecScenario where
  label  : String
  input  : ByteArray
  check? : Option (ByteArray → Except String String) := none

def splTokenScenariosWithAuthority (authorityData : ByteArray) : Array ExecScenario :=
  let mint : SolanaAccountInput := {
    key := keyOf 0x11, owner := splTokenProgramId, lamports := 1000000000,
    data := Trjitt.Sbpf.zeroByteArray 82, isSigner := false, isWritable := true }
  let ixInit : ByteArray :=
    (ByteArray.mk #[20, 6]) ++ keyOf 0x22 ++ ByteArray.mk #[0]
  let (inInit, _) := serializeSolanaInput splTokenProgramId #[mint] ixInit
  let (inEmpty, _) := serializeSolanaInput splTokenProgramId #[mint] ByteArray.empty
  let checkMint (buf : ByteArray) : Except String String := do
    let d := buf.extract 96 (96 + 82)
    if d.size != 82 then throw "mint data truncated"
    let tag := d.get! 0
    let authOk := (List.range 32).all fun i => d.get! (4 + i) == 0x22
    let supply := readU64LE d 36
    let decimals := d.get! 44
    let init := d.get! 45
    let freezeTag := d.get! 46
    if tag == 1 && authOk && supply == 0 && decimals == 6 && init == 1 && freezeTag == 0 then
      pure "mint state decoded: authority=Some(0x22..22), supply=0, decimals=6, is_initialized=1, freeze=None"
    else
      throw s!"unexpected mint state tag={tag} authOk={authOk} supply={supply} decimals={decimals} init={init} freeze={freezeTag}"
  let u64le (v : UInt64) : ByteArray := ByteArray.mk ((List.range 8).toArray.map fun i => (v >>> (8 * i).toUInt64).toUInt8)
  let tokenAcct (mint owner : ByteArray) (amount : UInt64) : ByteArray :=
    mint ++ owner ++ u64le amount ++ Trjitt.Sbpf.zeroByteArray 36 ++ ByteArray.mk #[1] ++
      Trjitt.Sbpf.zeroByteArray (12 + 8 + 36)
  let mintData (auth : ByteArray) (supply : UInt64) : ByteArray :=
    ByteArray.mk #[1, 0, 0, 0] ++ auth ++ u64le supply ++ ByteArray.mk #[6, 1] ++ Trjitt.Sbpf.zeroByteArray 36
  let mintKey := keyOf 0x11
  let authKey := keyOf 0x22
  let systemId := Trjitt.Sbpf.zeroByteArray 32
  let mintAcct : SolanaAccountInput := {
    key := mintKey, owner := splTokenProgramId, lamports := 1461600, data := mintData authKey 1000000 }
  let src : SolanaAccountInput := {
    key := keyOf 0x55, owner := splTokenProgramId, lamports := 2039280, data := tokenAcct mintKey authKey 1000000 }
  let dst : SolanaAccountInput := {
    key := keyOf 0x66, owner := splTokenProgramId, lamports := 2039280, data := tokenAcct mintKey (keyOf 0x77) 5 }
  let auth : SolanaAccountInput := {
    key := authKey, owner := systemId, lamports := 1000000000, data := authorityData,
    isSigner := true, isWritable := false }
  let (inXfer, _) := serializeSolanaInput splTokenProgramId #[src, dst, auth]
    (ByteArray.mk #[3] ++ u64le 250000)
  let (inMintTo, _) := serializeSolanaInput splTokenProgramId #[mintAcct, dst, auth]
    (ByteArray.mk #[7] ++ u64le 4242)
  #[{ label := "InitializeMint2", input := inInit, check? := some checkMint },
    { label := "empty-ix", input := inEmpty },
    { label := "Transfer", input := inXfer },
    { label := "MintTo", input := inMintTo }]

def splTokenScenarios := splTokenScenariosWithAuthority ByteArray.empty

def genericScenarios (programId : ByteArray) : Array ExecScenario :=
  let acc : SolanaAccountInput := {
    key := keyOf 0x33, owner := programId, lamports := 5000000,
    data := Trjitt.Sbpf.zeroByteArray 64, isSigner := true, isWritable := true }
  let (in0, _) := serializeSolanaInput programId #[] ByteArray.empty
  let (in1, _) := serializeSolanaInput programId #[acc] (ByteArray.mk #[0, 1, 2, 3, 4, 5, 6, 7])
  #[{ label := "no-accounts", input := in0 },
    { label := "1-account+8B-ix", input := in1 }]

def scenarioVm (loaded : LoadedElf) (prog : VerifiedProgram) (input : ByteArray)
    (cuLimit : Int64) (r2 : UInt64 := 0) : VmState :=
  let hasInternalCalls := prog.insns.any fun o => match o with
    | some (.callImm _) | some (.callReg _) => true
    | _ => false
  let stackSize : Nat :=
    if !hasInternalCalls then 4096
    else if loaded.version.stackFrameGaps then 131072
    else 65536
  let initR10 : UInt64 :=
    if loaded.version.manualStackFrameBump then 0x200000000 + stackSize.toUInt64
    else 0x200000000 + 4096
  let roVaddr := if loaded.version.lowerRodataVaddr then 0 else loaded.rodataVaddr
  let heapSize := 32768
  {
    regs   := #[0, 0x400000000, r2, 0, 0, 0, 0, 0, 0, 0, initR10]
    pc     := prog.entryPc
    cu     := cuLimit
    frames := #[]
    mem    := {
      rodata := { vaddr := roVaddr, data := loaded.rodata, writable := false }
      stack  := { vaddr := 0x200000000, data := Trjitt.Sbpf.zeroByteArray stackSize, writable := true }
      heap   := { vaddr := 0x300000000, data := Trjitt.Sbpf.zeroByteArray heapSize, writable := true }
      input  := { vaddr := 0x400000000, data := input, writable := true }
    }
  }

end Trjitt.MainnetBench
