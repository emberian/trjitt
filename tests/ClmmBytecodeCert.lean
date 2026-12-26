-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.ClmmBytecodeCert
import Trjitt.MainnetInputs

/-!
The theorems of `ClmmBytecodeCert` take a certificate of the program's file and a machine at the entry of the step:
`deployed_price_join` says nothing about Whirlpool until `certify` has accepted the file, and nothing about a run until
some machine meets `Entry`. This compares the file with the manifest, runs `certify` on it, and then runs the step itself:
from PC 41292 of the certified program, in the interpreter, on machines built as `Entry` asks, to the price join at 41681.
What the program leaves there is compared with `stepPrice`, `kernel` and `swap` of the model.

    scripts/fetch_mainnet_corpus.py && tests/run_lean.sh tests/ClmmBytecodeCert.lean [corpus/mainnet]
-/

open Trjitt Trjitt.Sbpf
open Trjitt.Decompile.ClmmBytecodeCert (Cert certify)

def hex (b : ByteArray) : String := b.toList.foldl (fun s x => s ++ (String.ofList (Nat.toDigits 16 (x.toNat + 256))).drop 1) ""

/-- A number of two words, written down here and not taken from the proof. -/
def pair (lo hi : UInt64) : Nat := lo.toNat + 2 ^ 64 * hi.toNat
def lowWord (n : Nat) : UInt64 := UInt64.ofNat n
def highWord (n : Nat) : UInt64 := UInt64.ofNat (n / 2 ^ 64)

/-- One step, selling an exact amount of token B: what the pool and the caller hand the program. `tick` is the price of the
next initialized tick, `junk` the high half of r3, which the program must not read. -/
structure Case where
  name : String
  liq : Nat
  cur : Nat
  tick : Nat
  limit : Nat
  amount : UInt64
  rate : UInt64
  junk : UInt64 := 0

def Case.cfg (k : Case) : PoolFissionClmm.Cfg :=
  { feeRate := k.rate.toNat, protoRate := 0, fundRate := 0, minP := 1, maxP := 2 ^ 128 - 1, price := fun _ => k.tick, net := fun _ => 0, extra := 0 }

def Case.pool (k : Case) : PoolFissionClmm.Pool :=
  { sqrtP := BitVec.ofNat 128 k.cur, liq := BitVec.ofNat 128 k.liq, growthA := 0, growthB := 0, protoA := 0, protoB := 0, fundA := 0, fundB := 0,
    tick := 0, vaultA := BitVec.ofNat 64 (2 ^ 62), vaultB := 0 }

def Case.args (k : Case) : PoolFissionClmm.Args :=
  { aToB := false, amount := k.amount.toNat, limit := k.limit, minOut := 0, balIn := k.amount.toNat, balOut := 0 }

/-- The price the step heads for, which the caller passes: the nearer of the tick and the limit. -/
def Case.goal (k : Case) : Nat := PoolFissionClmm.target k.cfg k.pool false k.limit

/-- The caller's frame is the first of the stack, the step's the next: one frame and one gap above. -/
def callerFp : UInt64 := 0x200001000
def stepFp : UInt64 := 0x200003000

/-- The machine at the first instruction of the step, as `ClmmBytecodeCert.Entry` describes it: the seven words the caller
left at the bottom of its own frame, with r5 at its frame pointer, and r1 to r4 the return buffer, the amount, the rate and
the low word of the liquidity. One call is open, the caller's at 39748. -/
def entry {elf : ByteArray} (c : Cert elf) (k : Case) : Option VmState := do
  let base := MainnetBench.scenarioVm c.image c.prog ByteArray.empty 100000
  let words : List (UInt64 × UInt64) :=
    [(callerFp - 4096, highWord k.liq), (callerFp - 4088, lowWord k.cur), (callerFp - 4080, highWord k.cur),
     (callerFp - 4072, lowWord k.goal), (callerFp - 4064, highWord k.goal), (callerFp - 4056, 1), (callerFp - 4048, 0)]
  let mem ← words.foldlM (fun m w => m.storeWithCfg c.prog.cfg .b8 w.1 w.2) base.mem
  return { base with
    pc := 41292, mem := mem,
    regs := #[0, callerFp - 2048, k.amount, k.rate ||| (k.junk <<< 32), lowWord k.liq, callerFp, 0, 0, 0, 0, stepFp],
    frames := #[⟨0, 0, 0, 0, callerFp, 39749⟩] }

/-- The number of instructions to the price join in the step's own frame, and the machine there. -/
def toJoin (p : VerifiedProgram) (depth : Nat) : Nat → Nat → VmState → Option (Nat × VmState)
  | 0, _, _ => none
  | fuel + 1, n, st =>
    if st.pc == 41681 && st.frames.size == depth then some (n, st)
    else match stepInsn p defaultSyscallHandler st with
      | .cont st' => toJoin p depth fuel (n + 1) st'
      | .halt _ _ => none

/-- Run the step and compare what it leaves with the model. `cfg` is the model's side: `k.cfg` where they should agree. -/
def runCase {elf : ByteArray} (c : Cert elf) (k : Case) (cfg : PoolFissionClmm.Cfg) : Except String String := do
  let pool := k.pool
  let a := k.args
  unless k.cur < k.goal && 0 < k.liq && k.rate.toNat ≤ PoolFissionClmm.M && k.liq < 2 ^ 128 && k.goal < 2 ^ 128 do
    throw "not a case of deployed_price_join"
  let some st := entry c k | throw "the entry machine cannot be built"
  let some (n, t) := toJoin c.prog st.frames.size 4000 0 st | throw "no price join within 4000 instructions"
  let want := PoolFissionClmm.stepPrice cfg pool false k.limit k.amount.toNat
  unless n ≤ 2860 do throw s!"{n} instructions, over the 2860 of the theorem"
  unless t.cu == st.cu - Int64.ofInt (n : Int) do throw "the units are not one an instruction"
  unless t.frames == st.frames && t.getReg 10 == st.getReg 10 do throw "the frames or the frame pointer changed"
  let word (addr : UInt64) : Option UInt64 := t.mem.loadWithCfg c.prog.cfg .b8 addr
  let some lo := word (stepFp - 400) | throw "no word at fp-400"
  let got := pair lo (t.getReg 7)
  unless got == want do throw s!"the program leaves the price {got}, the model has {want}"
  let inside := decide (PoolFissionClmm.nextB k.liq k.cur (cfg.net' k.amount.toNat) < k.goal)
  if inside then
    unless pair (t.getReg 1) (t.getReg 7) == want && word (stepFp - 16) == some (t.getReg 1) &&
        word (stepFp - 8) == some (t.getReg 7) && lo == t.getReg 1 do
      throw "r1, r7 and the words at fp-16, fp-8 and fp-400 are not the moved price"
  else
    let need := PoolFissionClmm.deltaB true k.liq k.cur k.goal
    unless (t.getReg 1).toNat == need do throw s!"r1 is {(t.getReg 1).toNat}, the input to the target is {need}"
  -- The whole swap of the model, from the price the program left.
  let fromProgram := reprStr (PoolFissionClmm.finish cfg pool a got (!inside))
  let model ← match PoolFissionClmm.kernel cfg pool a with
    | .fallback_full_vm => pure "the kernel declines"
    | kern =>
      if reprStr kern == fromProgram && reprStr (PoolFissionClmm.answer (PoolFissionClmm.swap cfg pool a)) == fromProgram then
        pure "finish of it is the kernel's answer and the swap's"
      else throw s!"finish of the program's price is {fromProgram}, the kernel has {reprStr kern}"
  return s!"{n} instructions, {if inside then "the price moved" else "the price at its target"}, {model}"

def Q : Nat := 2 ^ 64

def cases : List Case := [
  { name := "full input inside the tick", liq := 5000000000000, cur := Q, tick := Q + 2 ^ 58, limit := Q + 2 ^ 60,
    amount := 1000000, rate := 3000 },
  { name := "input beyond the tick", liq := 5000000000000, cur := Q, tick := Q + 2 ^ 58, limit := Q + 2 ^ 60,
    amount := 1000000000000000000, rate := 3000 },
  { name := "stopped by the price limit", liq := 5000000000000, cur := Q, tick := Q + 2 ^ 58, limit := Q + 2 ^ 50,
    amount := 1000000000000000000, rate := 3000 },
  { name := "liquidity and prices of two words, r3 with a high half", liq := 2 ^ 70 + 12345, cur := 3 * Q + 0x1234567890abcdef,
    tick := 3 * Q + 0x1234567890abcdef + 2 ^ 66, limit := 3 * Q + 0x1234567890abcdef + 2 ^ 66 + 5,
    amount := 0x8000000000000000, rate := 10000, junk := 0xdeadbeef },
  { name := "one unit and no fee", liq := 5000000000000, cur := Q, tick := Q + 2 ^ 58, limit := Q + 2 ^ 60, amount := 1, rate := 0 },
  { name := "input equal to the distance", liq := Q, cur := 5 * Q, tick := 5 * Q + 1000, limit := 5 * Q + 4000, amount := 1000, rate := 0 },
  { name := "input one short of the distance", liq := Q, cur := 5 * Q, tick := 5 * Q + 1000, limit := 5 * Q + 4000, amount := 999, rate := 0 },
  { name := "the fee takes all", liq := 5000000000000, cur := Q, tick := Q + 2 ^ 58, limit := Q + 2 ^ 60, amount := 123456, rate := 1000000 }]

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "corpus/mainnet"
  let bad ← IO.mkRef 0
  let check (what : String) (ok : Bool) : IO Unit := do
    IO.println s!"{if ok then "ok  " else "FAIL"} {what}"
    unless ok do bad.modify (· + 1)
  let elf ← IO.FS.readBinFile s!"{dir}/orca_whirlpool.so"
  let manifest ← IO.FS.readFile "corpus/mainnet.sha256"
  let h := hex (SvmSyscalls.sha256 elf)
  check s!"orca_whirlpool.so is {h}, as pinned in the manifest"
    (manifest.contains s!"{h}  orca_whirlpool.so  whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc")
  match certify elf with
  | .error e => check s!"certificate of the Whirlpool step: {e}" false
  | .ok c =>
    check "Whirlpool has the step of ClmmBytecodeCert, its call and both helpers, in the configuration with a gap behind every frame"
      c.prog.cfg.enableStackFrameGaps
    -- The step's first instruction is `stxdw [r10-392], r3`: one bit of its offset.
    let i := c.image.textFileOff + 8 * 41292 + 2
    check "with one bit of the step's first instruction changed it has no certificate"
      (match certify (elf.set! i (elf.get! i ^^^ 1)) with | .ok _ => false | .error _ => true)
    for k in cases do
      match runCase c k k.cfg with
      | .ok s => check s!"{k.name}: {s}" true
      | .error e => check s!"{k.name}: {e}" false
    -- The comparison can fail: a model with another fee does not have the program's price.
    match cases.head? with
    | none => check "there is a case" false
    | some k =>
      check "against a model with a fee one millionth higher the first case is refused"
        (match runCase c k { k.cfg with feeRate := k.cfg.feeRate + 1 } with | .ok _ => false | .error _ => true)
  return if (← bad.get) == 0 then 0 else 1
