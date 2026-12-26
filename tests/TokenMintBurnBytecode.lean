-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TokenMintBurnBytecode

/-! Run with tests/run_lean.sh tests/TokenMintBurnBytecode.lean [corpus/mainnet].
Check the mainnet certificate, every answer on the exact budget, and the incinerator comparison. -/

open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.MainnetBench
open Trjitt.Decompile.FastLane Trjitt.Decompile.TokenFastPath
open Supply Witness

private def inc : ByteArray := ⟨#[
  0x00, 0x33, 0x90, 0x72, 0x8d, 0x34, 0x11, 0x60, 0x79, 0xbd, 0xc9, 0x11, 0xbf, 0xff, 0x00, 0xdb,
  0xd4, 0x4d, 0x2e, 0xcd, 0xcc, 0xf7, 0x9c, 0xa6, 0xe1, 0x00, 0x38, 0xe1, 0x00, 0x00, 0x00, 0x00]⟩

private def check (program : Program) (tag : UInt8) (n : UInt64) (delegate : Bool)
    (words : Nat) (cu : UInt64) : IO Unit := do
  let burning := tag == 8 || tag == 15
  let k := inc.extract 0 (words * 8) ++ bytes (32 - words * 8) 2
  let a : Pair := (k, ⟨1, bytes 3 7, bytes 32 0, false⟩)
  let m : Pair := (keyOf 0x11, ⟨1, bytes 1 1 ++ bytes 3 0 ++ k ++ word 100 ++ ⟨#[6, 1]⟩ ++ bytes 36 0,
    splTokenProgramId, false⟩)
  let d := token 2 15 delegate false
  let t : Pair := (keyOf 0x55, ⟨1, m.1 ++ k ++ d.extract 64 165, splTokenProgramId, false⟩)
  let accounts := if burning then [t,m,a] else [m,t,a]
  let txn : Tx := ⟨k, 0, Int64.ofUInt64 cu, [k], [t.1, m.1], []⟩
  let data := bytes 1 tag ++ word n ++ (if tag ≥ 14 then bytes 1 6 else ByteArray.empty)
  let answer := match tag with
    | 7 => mintToAnswer txn m t a data
    | 8 => burnAnswer txn t m a data
    | 14 => mintToCheckedAnswer txn m t a data
    | _ => burnCheckedAnswer txn t m a data
  let env : Env := ⟨fun _ => some program, cu.toNat⟩
  let instruction : Instruction := ⟨splTokenProgramId, accounts.map (·.1), data⟩
  let msg := s!"tag {tag}, {words} words, amount {n}, delegate {delegate}, expected {cu} CU"
  let .ok (posts, left) := runInstr env txn txn.cuLimit instruction accounts
    | throw (IO.userError s!"runInstr failed on {msg}")
  let f := if burning then (· - n) else (· + n)
  let m' := (m.1, change m.2 36 f)
  let t' := (t.1, change t.2 64 f)
  unless posts == (if burning then [t',m',a] else [m',t',a]) && left == 0 &&
      answer == (if words == 0 then cu else 0) do
    throw (IO.userError s!"mismatch on {msg}, answer {answer}, remaining {left}")

def main (args : List String) : IO Unit := do
  let elf ← IO.FS.readBinFile ((args.headD "corpus/mainnet") ++ "/spl_token.so")
  let .ok cert := certifySupply elf | throw (IO.userError "certificate rejected")
  let c := cert.baseCert
  if c.prog.cfg.enableStackFrameGaps then throw (IO.userError "unexpected stack gaps")
  let program : Program := ⟨c.image, c.prog, solanaBuiltinSyscallHandler (.ofProgram c.prog)⟩
  -- Changing the Burn comparison's LDDW low half must invalidate this certificate.
  let i := c.image.textFileOff + 4096 * 8 + 4
  let .error _ := certifySupply (elf.set! i (elf.get! i ^^^ 1))
    | throw (IO.userError "accepted changed incinerator word")
  for (tag, pos, zero) in [(7,120,132), (8,131,149), (14,153,163), (15,138,160)] do
    check program tag 1 false 0 pos
    check program tag 0 false 0 zero
    if tag == 8 || tag == 15 then
      check program tag 1 true 0 (pos + 2)
      check program tag 0 true 0 (zero + 2)
  -- The previous guard accepted every prefix at 149 (160 checked).
  for (words, plain, checked) in [(1,151,163), (2,154,167), (3,157,171), (4,131,146)] do
    check program 8 0 false words plain
    check program 15 0 false words checked
  IO.println "SPL Token certificate, 12 exact-budget paths and 8 incinerator fallbacks OK"
