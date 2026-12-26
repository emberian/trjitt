-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.VerifiedTokenFastPath
import Trjitt.Decompile.Token2022Routes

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
  check s!"spl_token_2022.so is {sha t22}, as in the manifest" (manifest.contains (sha t22))
  match Decompile.Token2022FullSpec.certify t22 with
  | .error e => check s!"certificate of Token-2022's transfers: {e}" false
  | .ok _ => check "Token-2022 has the transfer paths of its theorems" true
  return if (← bad.get) == 0 then 0 else 1
