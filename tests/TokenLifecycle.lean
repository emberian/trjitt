-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TokenLifecycleBytecode

/-!
`TokenLifecycle` says nothing about SPL Token until `certify` has accepted its file. This runs `certify` on
the file, and runs the deployed program on the accounts of `TokenLifecycle.Witness` with the reference
interpreter and exactly the compute units of the theorems. Each run has to leave the accounts the theorems
name and no units, and has to fail with one unit less.

    scripts/fetch_mainnet_corpus.py && tests/run_lean.sh tests/TokenLifecycle.lean [corpus/mainnet]
-/

open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.MainnetBench Trjitt.Decompile
open Trjitt.Decompile.FastLane Trjitt.Decompile.TokenLifecycle Trjitt.Decompile.TokenLifecycle.Witness
open Trjitt.Decompile.TokenFastPath.Witness (dst mint auth ix3 ix4)
open Trjitt.Decompile.TokenFastPath (debited credited)

/-- One instruction with exactly `n` units, and with one less. -/
def meets (rt : FastLane.Env) (tx : Tx) (ix : ByteArray) (accs : List (Pubkey × AccountState)) (n : Nat)
    (want : List (Pubkey × AccountState)) : Bool :=
  let i : Instruction := ⟨splTokenProgramId, accs.map (·.1), ix⟩
  (match runInstr rt tx (Int64.ofNat n) i accs with
    | .ok (posts, left) => decide (posts = want) && left == 0
    | .error _ => false) &&
  (match runInstr rt tx (Int64.ofNat (n - 1)) i accs with
    | .error (.vm .outOfCompute) => true
    | _ => false)

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "corpus/mainnet"
  let elf ← IO.FS.readBinFile s!"{dir}/spl_token.so"
  let .ok ⟨c, _⟩ := certify elf | IO.eprintln "spl_token.so does not have the paths of TokenLifecycle"; return 1
  let sys := solanaBuiltinSyscallHandler { vm := config, sysvars }
  let rt : FastLane.Env := ⟨fun k => if k = splTokenProgramId then some ⟨c.image, c.prog, sys⟩ else none, 1000⟩
  let mut bad := 0
  let mut runs := 0
  let mut todo : List (String × Bool) := []
  for d in [false, true] do
    for n in [false, true] do
      for a in [(7 : UInt64), 0] do
        for m in [none, some mint] do
          let ix := if m.isSome then ix4 a else ix3 a
          let D := dst n
          -- The source or the destination as authority, then an account of its own, each with every account more.
          for (S, A, tx) in [(own d n, own d n, txOwn), (src d n, auth, txAuth)] do
            for x in [none, some more, some S, some D, some A] ++ (if m.isSome then [m] else []) do
              if A.1 = auth.1 && x.isNone then continue
              let l := layoutOf S m D A x
              let rest := accounts (firsts (A :: x.toList) (headKeys S m D).reverse l.tail)
              let want := (S.1, debited S.2 a) :: (m.toList ++ (D.1, credited D.2 n a) :: rest)
              todo := (s!"{repr l} delegate {d} native {n} amount {a}",
                meets rt tx ix (named S m D A x) (l.units (kindOf S a)) want) :: todo
  for n in [false, true] do
    let S := closing n
    for D in [owner, purse] do
      todo := (s!"close native {n} to {D.1.get! 0}", meets rt txClose ⟨#[9]⟩ [S, D, owner] (Closing.units (D.1 = owner.1) (closingOf S))
        ((S.1, closed S.2) :: (D.1, { D.2 with lamports := D.2.lamports + S.2.lamports }) ::
          (if D.1 = owner.1 then [] else [owner]))) :: todo
  let W := closing true
  todo := ("sync", meets rt txClose ⟨#[17]⟩ [W] 201 [(W.1, synced W.2 rent)]) :: todo
  todo := ("init", meets rt txClose ixInit [fresh, mint] 233 [(fresh.1, opened fresh.2 mint.1 ixInit rent false), mint]) :: todo
  todo := ("wrap", meets rt txClose ixInit [fresh, wsol] 229 [(fresh.1, opened fresh.2 wsol.1 ixInit rent true), wsol]) :: todo
  for (name, ok) in todo.reverse do
    runs := runs + 1
    unless ok do
      bad := bad + 1
      IO.eprintln s!"differs: {name}"
  IO.println s!"TokenLifecycle: {runs} instructions of the deployed program, {bad} differ from the theorems"
  return if bad = 0 then 0 else 1
