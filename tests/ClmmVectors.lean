import Trjitt.PoolFissionClmm

/-!
Compares `sim/pool_fission_clmm.c` with the definitions `Trjitt/PoolFissionClmm.lean` proves
things about.

    cc -std=gnu17 -O3 tests/pool_fission_clmm.c -lm -o pool_fission_clmm
    ./pool_fission_clmm --emit runs.txt 1000 24 5
    lake env lean --run tests/ClmmVectors.lean runs.txt

Each line of `runs.txt` is a pool, its ticks, a run of swaps, what the C reducer left (how many it
reduced, the pool, the fills) and what the C test's own walk made of the whole run. Here the first is
recomputed with `regRun (kernel c)` and the second with `seqSwaps c`.
-/

open Trjitt.PoolFissionClmm Trjitt.Decompile.PoolFission

namespace ClmmVectors

abbrev P := StateT (List Nat) (Except String)

def num : P Nat := do
  match ← get with
  | n :: ns => set ns; return n
  | [] => throw "line too short"

def many {α : Type} (n : Nat) (p : P α) : P (List α) := (List.range n).mapM fun _ => p

def pool : P Pool := do
  let sqrtP ← num; let liq ← num; let gA ← num; let gB ← num
  let pA ← num; let pB ← num; let fA ← num; let fB ← num; let tick ← num; let vA ← num; let vB ← num
  return { sqrtP := .ofNat _ sqrtP, liq := .ofNat _ liq, growthA := .ofNat _ gA,
           growthB := .ofNat _ gB, protoA := .ofNat _ pA, protoB := .ofNat _ pB, fundA := .ofNat _ fA, fundB := .ofNat _ fB,
           tick := .ofNat _ tick, vaultA := .ofNat _ vA, vaultB := .ofNat _ vB }

/-- The outcome numbers of `sim/pool_fission_clmm.h`. -/
def code : Err → Nat
  | .zeroAmount => 1 | .limitOutOfBounds => 2 | .limitBehindPrice => 3 | .amountRemaining => 4
  | .belowMinimum => 5 | .vaultEmpty => 6 | .overflow => 7
  | .unsigned => 64 | .badAccount => 65 | .insufficientFunds => 66
  | .badPool => 100 | .priceOverflow => 101 | .liquidityOverflow => 102 | .ticksExhausted => 103

def phase1 : P (Except Err Args) := do
  let d ← num; let amount ← num; let limit ← num; let minOut ← num; let balOut ← num; let e ← num
  match e with
  | 0 => return .ok { aToB := d != 0, amount, limit, minOut, balIn := amount, balOut }
  | 64 => return .error .unsigned
  | 65 => return .error .badAccount
  | _ => return .error .insufficientFunds

def fill (o : Except Err Fill) : Nat × Nat × Nat :=
  match o with | .ok f => (0, f.paid, f.got) | .error e => (code e, 0, 0)

def triple : P (Nat × Nat × Nat) := do return (← num, ← num, ← num)

/-- `seqSwaps` over digests: a swap Phase 1 failed changes nothing. -/
def seqDigests (c : Cfg) (p : Pool) : List (Except Err Args) → Pool × List (Except Err Fill)
  | [] => (p, [])
  | .error e :: ds => let r := seqDigests c p ds; (r.1, .error e :: r.2)
  | .ok a :: ds =>
    let s := seqSwaps c p [a]
    let r := seqDigests c s.1 ds
    (r.1, s.2 ++ r.2)

def check : P (Nat × Nat) := do
  let n ← num
  let prices := (← many n num).toArray
  let nets := (← many n (do let s ← num; let v ← num; return if s = 0 then (v : Int) else -v)).toArray
  let feeRate ← num; let protoRate ← num; let fundRate ← num; let minP ← num; let maxP ← num
  let c : Cfg := { feeRate, protoRate, fundRate, minP, maxP, price := fun i => prices.getD i 0,
                   net := fun i => nets.getD i 0, extra := 64 }
  let p ← pool
  let m ← num
  let ds ← many m phase1
  let k ← num; let p1 ← pool; let f1 ← many k triple
  let p2 ← pool; let f2 ← many m triple
  let r := regRun (clmmFission c).reduce p ds
  if r.2.length ≠ k then throw s!"the kernel reduces {r.2.length}, the C reducer {k}"
  if r.1 ≠ p1 then throw s!"kernel pool {repr r.1}, C {repr p1}"
  if r.2.map (fill ·.2) ≠ f1 then throw s!"kernel fills {r.2.map (fill ·.2)}, C {f1}"
  let q := seqDigests c p ds
  if q.1 ≠ p2 then throw s!"walk pool {repr q.1}, C {repr p2}"
  if q.2.map fill ≠ f2 then throw s!"walk fills {q.2.map fill}, C {f2}"
  unless (← get).isEmpty do throw "line too long"
  return (k, m)

end ClmmVectors

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: ClmmVectors FILE"; return 2
  let mut runs := 0
  let mut reduced := 0
  let mut swaps := 0
  let mut bad := 0
  for line in ← IO.FS.lines path do
    let ns := (line.splitOn " ").filterMap String.toNat?
    match ClmmVectors.check.run' ns with
    | .ok (k, m) => reduced := reduced + k; swaps := swaps + m
    | .error e => bad := bad + 1; if bad ≤ 3 then IO.println s!"run {runs}: {e}"
    runs := runs + 1
  IO.println s!"{runs} runs: {reduced} swaps by the kernel, {swaps} by the walk, {bad} runs differ"
  return if bad = 0 && runs > 0 then 0 else 1
