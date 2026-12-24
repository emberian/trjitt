-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.CpiBatchFission
import Trjitt.Decompile.FissionTapeWitness

/-! The definitions that `certified_cpi_batch_fission_sound` speaks of, run: batches of transactions that share an account, in three phases and in order. The program is
    the one of `FissionTapeWitness.lean`: it adds one to a word of the shared account if the word is at least 5, and returns the error 1 if not. Run with
    tests/run_lean.sh tests/CpiBatchFission.lean -/

open Trjitt.Decompile.FastLane Trjitt.Decompile.PoolFission Trjitt.Decompile.FissionCert Trjitt.Decompile.FissionCert.Witness
open Trjitt.Sbpf Trjitt.SvmSyscalls

def addr (b : UInt8) (k : Nat) : ByteArray := ⟨(Array.replicate 28 b) ++ #[(k / 2 ^ 24).toUInt8, (k / 2 ^ 16).toUInt8, (k / 2 ^ 8).toUInt8, k.toUInt8]⟩

/-- A payer of its own, the word that all share, the program. -/
def batchShape (k word : Nat) : Shape :=
  { accts := #[{ key := some (addr 7 k), owner := zeroBytes 32, dlen := 0, exec := false, signer := true, writable := true, rent := 0, prog := none },
      { key := some (addr 1 word), owner := zeroBytes 32, dlen := 8, exec := false, signer := false, writable := true, rent := 0, prog := none },
      { key := some (addr 9 0), owner := zeroBytes 32, dlen := 0, exec := true, signer := false, writable := false, rent := 0, prog := some 0 }]
    ixs := #[{ pid := 2, accts := #[2, 1], data := .empty, vary := #[] }], heap := 0, rentVar := zeroBytes 17 }

def txOf (fee : UInt64) (word k : Nat) : CpiTx :=
  { shape := batchShape k word, keys := #[addr 7 k, addr 1 word, addr 9 0], msg := fun a => if a = limitAt + 1 then 4 else 0, fee, limit := 1024, base := builtins }

def certAt (T : Shape) (ops : Array FissionOp) (units code : UInt64) : Cert :=
  { tape := { consts := #[5, 1, units], ops := ops, calls := #[], ros := #[] }, shape := T, wins := #[], limit := 1024, code }

/-- The two recordings, with the guard that a limit in the memory asks for. The word is value 3, and so on. -/
def adds : Array FissionOp := #[.load .b8 at', .bin .ltu 3 0, .guard 4 false, .bin .add 3 1, .store .b8 6 at', .load .b8 limitAt, .bin .leu 2 8, .guard 9 true, .out 2 0]
def fails : Array FissionOp := #[.load .b8 at', .bin .ltu 3 0, .guard 4 true, .load .b8 limitAt, .bin .leu 2 6, .guard 7 true, .out 2 0]

def hot (k : Pubkey) : Bool := k.get! 0 == 1

def cutOf (t : CpiTx) (ops : Array FissionOp) (units code : UInt64) : Cut :=
  let c := certAt t.shape ops units code
  { cert := c, lab := labels c.tape (t.hotSlot hot) }

/-- Every seventh transaction has no recording, every fifth only the one of success. -/
def cutsOf (t : CpiTx) : List Cut :=
  let k := ((t.key 0).get! 31).toNat
  if k % 7 = 6 then [] else if k % 5 = 4 then [cutOf t adds 6 0] else [cutOf t adds 6 0, cutOf t fails 4 1]

def bankAt (words : Nat → UInt8) (poor : Nat → Bool) : BankState := fun k =>
  let n := ((k.get! 30).toNat * 256 + (k.get! 31).toNat)
  if k.get! 0 = 1 then { lamports := 1, data := ⟨#[words n, 0, 0, 0, 0, 0, 0, 0]⟩, owner := zeroBytes 32, executable := false }
  else if k.get! 0 = 7 then { lamports := if poor n then 3 else 1000, data := .empty, owner := zeroBytes 32, executable := false }
  else { lamports := 1, data := .empty, owner := zeroBytes 32, executable := k.get! 0 == 9 }

/-- A bank is a function, and one that a step returns runs the step again whenever it is asked. So the accounts go into a table after every step. -/
abbrev Table := Array (Pubkey × AccountState)
def table (keys : List Pubkey) (b : BankState) : Table := (keys.map fun k => (k, b k)).toArray
def look (l : Table) (k : Pubkey) : AccountState := match l.find? (·.1 == k) with | some q => q.2 | none => gone

def env : CpiEnv := { progs := #[prog], fuel := 1024 }

def main : IO UInt32 := do
  let mut bad : UInt32 := 0
  let say (name : String) (ok : Bool) : IO UInt32 := do IO.println s!"{if ok then "ok  " else "FAIL"} {name}"; return if ok then 0 else 1
  -- what the theorem asks of a transaction and its cuts
  let t := txOf 5 1 0
  let slots := t.hotSlot hot
  for (name, ops, units, code) in [("success", adds, (6 : UInt64), (0 : UInt64)), ("failure", fails, 4, 1)] do
    let c := certAt t.shape ops units code
    bad := bad ||| (← say s!"recording of {name}: certified, its limit guarded, nothing stored to what is read only, and cut"
      (certifyFissionTape env.progs c && limitGuarded c.tape && (List.range t.n).all (fun u => (t.shape.acct u).writable || ((accountRoles c.tape t.n)[u]?.any (·.role = .kept))) && cutOk c.tape (labels c.tape slots) slots))
    bad := bad ||| (← say s!"... and not certified with the other result" (!certifyFissionTape env.progs { c with code := 1 - code }))
    -- a cut that has one label wrong
    let lab := labels c.tape slots
    let wrong := (List.range lab.size).filter fun i => cutOk c.tape (lab.set! i 0) slots && lab.getD i 0 ≠ 0
    bad := bad ||| (← say s!"... of its {(lab.filter (· ≠ 0)).size} operations that are not for phase 1 none may move there" wrong.isEmpty)
  bad := bad ||| (← say "a message that names an account twice is none" (!({ t with keys := #[addr 7 0, addr 1 1, addr 1 1] } : CpiTx).formed))
  -- batches: the words start at, below and over the bound, two shared accounts, some payers too poor
  let mut seen := (0, 0, 0)
  for (w1, w2, fee) in [((5 : UInt8), (4 : UInt8), (5 : UInt64)), (250, 0, 5), (3, 200, 0), (4, 5, 1000)] do
    let b0 := bankAt (fun n => if n = 1 then w1 else w2) fun n => n % 11 = 10
    let txs := (List.range 60).map fun k => txOf fee (1 + k % 3 / 2) k
    let keys := addr 1 1 :: addr 1 2 :: addr 9 0 :: (List.range 60).map (addr 7)
    -- `seqExec`
    let (b, os) := txs.foldl (fun (q : Table × List CpiOutcome) t => let r := env.sem.step (look q.1) t; (table keys r.1, q.2 ++ [r.2])) (table keys b0, [])
    let F := cpiFission env hot cutsOf
    -- `fissionBatchExec`: its phases, one after the other
    let digests := phase1 F b0 txs
    let (g, slots) := digests.foldl (fun (q : Table × List (Slot CpiOutcome (Cut × TSt))) td =>
      let r := reduceStep env.sem (sharedLens hot) Acc.none DeltaAlg.none F (fun _ => true) (fun _ _ => true) b0 (look q.1) td.1 td.2
      (table keys r.1, q.2 ++ [r.2])) (table keys b0, [])
    let posts := phase3 F b0 txs slots
    let os' := posts.map (·.2)
    let same := keys.all fun k => look b k == if hot k then look g k else privAt env.sem txs posts b0 k
    let n := slots.foldl (fun (a : Nat × Nat × Nat) s => match s with | .fast _ => (a.1 + 1, a.2) | .abort _ => (a.1, a.2.1 + 1, a.2.2) | .full .. => (a.1, a.2.1, a.2.2 + 1)) (0, 0, 0)
    seen := (seen.1 + n.1, seen.2.1 + n.2.1, seen.2.2 + n.2.2)
    bad := bad ||| (← say s!"60 transactions from {w1} and {w2}, fee {fee}: {n.1} on a recording of success, {n.2.1} of failure, {n.2.2} in full; the words end at {(look b (addr 1 1)).data.get! 0} and {(look b (addr 1 2)).data.get! 0}"
      (same && os == os' && os.all (· ≠ .unmodelled)))
  bad := bad ||| (← say "all three ways were taken" (seen.1 > 0 && seen.2.1 > 0 && seen.2.2 > 0))
  return bad
