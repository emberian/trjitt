-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.VerifiedTokenFastPath
import Trjitt.Decompile.Token2022FullSpec

/-!
The theorems about deployed token programs take a certificate of the program's file: `transfer_instr` says nothing about SPL
Token until `certify` has accepted it. This runs `certify` on the files, and checks that the file and the relocated image are
the ones a host is told to look for: both hashes of SPL Token stand in `include/trjitt_token.h`.

    scripts/fetch_mainnet_corpus.py && tests/run_lean.sh tests/TokenCertificate.lean [corpus/mainnet]
-/

open Trjitt Trjitt.Sbpf

def hex (b : ByteArray) : String := b.toList.foldl (fun s x => s ++ (String.ofList (Nat.toDigits 16 (x.toNat + 256))).drop 1) ""
def sha (b : ByteArray) : String := hex (SvmSyscalls.sha256 b)

/-- Region 1 from its start, with zeros in front of the first section, as Firedancer keeps it. -/
def image (e : LoadedElf) : ByteArray :=
  let front := e.rodataVaddr.toNat - 0x100000000
  (List.replicate front (0 : UInt8)).toByteArray ++ e.rodata

open Decompile.Token2022FullSpec Decompile.Token2022Static Decompile.Token2022 in
/-- Replay an ATA payment and fee payments at the exact budget. -/
def transfers {elf : ByteArray} {gaps : Bool} (c : Cert elf gaps) : Bool := Id.run do
  let b := Witnesses.buildAtaWitness true true
  let .halt .ok out := run c b ((Branch.owner true true).sys c.prog) 2031 1891
    | return false
  unless out.getReg 0 == 0 && out.cu == 0 && out.mem.input.data == credited b 0 do
    return false
  let top : UInt64 := 18446744073709551615
  let cases : List (UInt64 × UInt16 × UInt64) :=
    [(0,100,top),(1,0,top),(1,1,top),(101,100,9000),(101,100,0),
     (top,1,top),(top,10000,top),(top,9999,42),(4294967297,9999,top)]
  for (a,r,m) in cases do
    let f := FeeWitness.build a r m
    let q := (Fees.price a r m).toUInt64
    let cost := Branch.withFee.used f
    let .halt .ok t := run c f (handler c.prog .fee) (Int64.ofNat cost) 3220
      | return false
    let data := credited f q
    unless t.getReg 0 == 0 && t.cu == 0 &&
        t.mem.input.data == (if q == 0 then data else withhold 21406 data q) do
      return false
  return true

open Decompile.FastLane Decompile.TokenFastPath.Witness Decompile.Token2022Bank
  Decompile.Token2022Static SvmSyscalls in
/-- Exercise the actual bank serializer with an instruction pointer in r2,
a read-only mint and a signer with no data. -/
def bankTransfers {elf : ByteArray} (c : Token2022Cert elf false) : Bool := Id.run do
  let account := fun (p : Pair) (imm : Bool) =>
    let suffix := if imm then ByteArray.mk #[2,7,0,0,0] else ByteArray.empty
    (p.1, { p.2 with owner := programId, data := p.2.data ++ suffix })
  let M := account mint false
  let A := (auth.1,{ auth.2 with data := ByteArray.empty })
  let ix := ix4 7
  let sys := solanaBuiltinSyscallHandler (.ofProgram c.prog)
  for s in [false,true] do
    for d in [false,true] do
      let S := account (src false false) s
      let D := account (dst false) d
      let tx : Tx := ⟨bytes 32 0x33,5000,200000,[A.1],[S.1,D.1],[]⟩
      let args := input tx S M D A ix
      unless !tx.isWritable M.1 && args.2 != 0 && accepts s d args.1 do return false
      let env : Env := ⟨fun id => if id == programId then some ⟨c.image,c.prog,sys⟩ else none,
        ataSteps s d⟩
      let limit := Int64.ofNat (ataCu s d)
      let .ok (post,left) := runInstr env tx limit ⟨programId,[S.1,M.1,D.1,A.1],ix⟩ [S,M,D,A]
        | return false
      unless left == 0 && post == [(S.1,debitTokens S.2 7),M,(D.1,creditTokens D.2 7),A] do
        return false
      let .halt .ok out := runFuel c.prog sys env.fuel (initial false c args.1 limit args.2)
        | return false
      unless out.cu == 0 && out.getReg 0 == 0 &&
          out.mem.input.data == Decompile.Token2022.credited args.1 0 do return false
  return true

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "corpus/mainnet"
  let header ← IO.FS.readFile "include/trjitt_token.h"
  let manifest ← IO.FS.readFile "corpus/mainnet.sha256"
  let bad ← IO.mkRef 0
  let check (what : String) (ok : Bool) : IO Unit := do
    IO.println s!"{if ok then "ok  " else "FAIL"} {what}"
    unless ok do bad.modify (· + 1)
  let spl ← IO.FS.readBinFile s!"{dir}/spl_token.so"
  let file := sha spl
  check s!"spl_token.so is {file}, as in the manifest and the header" (manifest.contains file && header.contains file)
  -- Older clusters run the program with a gap behind every stack frame (`virtual_address_space_adjustments` off).
  match Decompile.TokenFastPath.certify spl false with
  | .error e => check s!"certificate of SPL Token's transfers, with stack gaps: {e}" false
  | .ok c => check "SPL Token's certificate with stack gaps" c.prog.cfg.enableStackFrameGaps
  match Decompile.TokenFastPath.certify spl with
  | .error e => check s!"certificate of SPL Token's transfers: {e}" false
  | .ok c =>
    check "SPL Token has the twelve transfer paths of transfer_instr and checked_instr, with the frames side by side as hosts run it" (!c.prog.cfg.enableStackFrameGaps)
    let relocated := sha (image c.image)
    check s!"its relocated image is {relocated}, as in the header" (header.contains relocated)
    -- A file whose first instruction differs in one bit has no certificate.
    let at_ := c.image.textFileOff + 8 * c.image.entryPc
    let refused := match Decompile.TokenFastPath.certify (spl.set! at_ (spl.get! at_ ^^^ 1)) with | .ok _ => false | .error _ => true
    check "with one bit of its first instruction changed it has no certificate" refused
  let t22 ← IO.FS.readBinFile s!"{dir}/spl_token_2022.so"
  let hash := sha t22
  check s!"spl_token_2022.so is {hash}, as pinned in the manifest"
    (manifest.contains s!"{hash}  spl_token_2022.so  TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb")
  match Decompile.Token2022FullSpec.certify t22 true with
  | .error e => check s!"Token-2022 certificate with stack gaps: {e}" false
  | .ok c =>
    check "Token-2022 with gaps matches balances and exact CU"
      (c.prog.cfg.enableStackFrameGaps && transfers c)
  match Decompile.Token2022FullSpec.certify t22 with
  | .error e => check s!"certificate of Token-2022's transfers: {e}" false
  | .ok c =>
    let vm := Decompile.Token2022Static.t22Vm false c.image c.prog ByteArray.empty 0
    check "Token-2022 has 64 contiguous frames of 4096 bytes"
      (!c.prog.cfg.enableStackFrameGaps && c.prog.cfg.maxCallDepth == 64 &&
       callFrameBump c.prog.version c.prog.cfg == 4096 && vm.getReg 10 == 0x200001000 &&
       vm.mem.stack.data.size == 262144)
    check "Token-2022 region 1 includes the 288-byte zero prefix"
      (vm.mem.rodata.vaddr == 0x100000000 && vm.mem.rodata.data.size == 576816 &&
       vm.mem.rodata.data == image c.image)
    check "Token-2022 with contiguous frames matches balances and exact CU" (transfers c)
    check "Token-2022 read-only mint transfers agree in runInstr and the production VM"
      (bankTransfers c.toToken2022Cert)
    let off := c.image.textFileOff + 8 * 31779 + 2
    let changed := t22.set! off (t22.get! off ^^^ 1)
    check "Token-2022 rejects an altered balance store"
      (match Decompile.Token2022FullSpec.certify changed with
       | .error _ => true
       | .ok _ => false)
  return if (← bad.get) == 0 then 0 else 1
