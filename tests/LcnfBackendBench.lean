import Trjitt.Lcnf.Elf

/-!
# What the LCNF backend emits, counted

    tests/run_lean.sh tests/LcnfBackendBench.lean

Slots of the compiled program and compute units of a run, for a set of functions. A run is
compared with the source evaluator, and the test fails unless the return value is the same. `table` reads a table of constants from the
read-only data of the ELF that `compileToElf` writes, and is run as loaded.
-/

open Trjitt.Sbpf Trjitt.Lcnf

namespace LcnfBackendBench

def tok : LcnfParam := ⟨0, .one⟩
def m (i : Nat) : LcnfParam := ⟨i, .many⟩

/-- `v_{k} := v_{k-1} op v_{k-2}` style chain: many variables, few of them alive. -/
def chain : Nat → Nat → LcnfCode
  | 0, k => .ret (.var (k - 1)) (.var 0)
  | n + 1, k => .letVal (m k) (.primOp (if k % 3 == 0 then .xor64 else .add64) (.var (k - 1)) (.var (k - 2)))
      (chain n (k + 1))

def chain100 : LcnfFun := ⟨"chain100", [tok, m 1, m 2], chain 100 3⟩

/-- Load `w` words of the input, then fold them from the last to the first: `w` values alive.
    Token ids must be fresh, so loads thread `300 + i`. -/
def wideGo (w : Nat) : Nat → Nat → LcnfCode
  | 0, t => foldTok w w (10 + w - 1) t
  | n + 1, t =>
    let i := w - (n + 1)
    .letMemLoad (m (10 + i)) ⟨300 + i, .one⟩ .b8 (.var 1) (Int16.ofNat (8 * i)) (.var t)
      (wideGo w n (300 + i))
where
  foldTok (w : Nat) : Nat → Nat → Nat → LcnfCode
    | 0, acc, t => .ret (.var acc) (.var t)
    | n + 1, acc, t => .letVal (m (100 + n)) (.primOp .mul64 (.var acc) (.litU64 31))
        (.letVal (m (200 + n)) (.primOp .add64 (.var (100 + n)) (.var (10 + n)))
          (foldTok w n (200 + n) t))

def wide (w : Nat) : LcnfFun := ⟨s!"wide{w}", [tok, m 1], wideGo w w 0⟩

/-- A loop over the input with `w` coefficients loaded before it, all used in every round. -/
def loopWide (w : Nat) : LcnfFun :=
  ⟨s!"loopWide{w}", [tok, m 1, m 2], go w 0⟩
where
  go : Nat → Nat → LcnfCode
    | 0, t => .jpLoop 1 [m 50, m 51, ⟨52, .one⟩] [.var 2, .litU64 0, .var t]
        (.ifCond .eq (.var 50) (.litU64 0) (.ret (.var 51) (.var 52))
          (.letVal (m 53) (.primOp .sub64 (.var 50) (.litU64 1)) (body w 51)))
    | n + 1, t => .letMemLoad (m (10 + n)) ⟨300 + n, .one⟩ .b8 (.var 1) (Int16.ofNat (8 * n)) (.var t)
        (go n (300 + n))
  body : Nat → Nat → LcnfCode
    | 0, acc => .jmp 1 [.var 53, .var acc, .var 52]
    | n + 1, acc => .letVal (m (400 + n)) (.primOp .add64 (.var acc) (.var (10 + n)))
        (.letVal (m (500 + n)) (.primOp .xor64 (.var (400 + n)) (.var 53)) (body n (500 + n)))

/-- `n / 1000 * 7 + n % 1000`, over and over: constant divisors. -/
def divs : LcnfFun := ⟨"divs", [tok, m 1, m 2],
  .jpLoop 1 [m 10, m 11, ⟨12, .one⟩] [.var 2, .litU64 0, .var 0]
    (.ifCond .eq (.var 10) (.litU64 0) (.ret (.var 11) (.var 12))
      (.letVal (m 20) (.primOp .udiv64Checked (.var 10) (.litU64 1000))
        (.letVal (m 21) (.primOp .umod64Checked (.var 10) (.litU64 1000))
          (.letVal (m 22) (.primOp .mul32 (.var 21) (.litU64 7))
            (.letVal (m 23) (.primOp .add64 (.litU64 9) (.var 22))
              (.letVal (m 24) (.primOp .add64 (.var 11) (.var 23))
                (.jmp 1 [.var 20, .var 24, .var 12])))))))⟩

/-- Store constants and copies: `memset`-like loop. -/
def stores : LcnfFun := ⟨"stores", [tok, m 1, m 2],
  .jpLoop 1 [m 10, m 11, ⟨12, .one⟩] [.var 1, .var 2, .var 0]
    (.ifCond .eq (.var 11) (.litU64 0) (.ret (.litU64 0) (.var 12))
      (.letMemStore ⟨13, .one⟩ .b8 (.var 10) 0 (.litU64 7) (.var 12)
        (.letVal (m 14) (.arg (.var 10))
          (.letVal (m 15) (.primOp .add64 (.var 14) (.litU64 8))
            (.letVal (m 16) (.primOp .sub64 (.var 11) (.litU64 1))
              (.jmp 1 [.var 15, .var 16, .var 13]))))))⟩

def mem0 : GuestMem :=
  let bytes := (List.range 4096).foldl (fun (b : ByteArray) i => b.push (UInt8.ofNat (i * 37 + 11))) ByteArray.empty
  let z (n : Nat) := (List.range n).foldl (fun (b : ByteArray) _ => b.push 0) ByteArray.empty
  { rodata := ⟨0, ByteArray.empty, false⟩, stack := ⟨0x200000000, z 4096, true⟩,
    heap := ⟨0x300000000, z 64, true⟩, input := ⟨0x400000000, bytes, true⟩ }

def report (f : LcnfFun) (args : List UInt64) : IO Unit := do
  match compileLcnfToSbpf f with
  | .error e => throw <| IO.userError s!"{f.name}: {repr e}"
  | .ok p =>
    let regs := (#[(0 : UInt64)] ++ args.toArray ++ Array.replicate (9 - args.length) 0).push 0x200001000
    let st : VmState := { regs, pc := p.entryPc, cu := 1000000, frames := #[], mem := mem0 }
    let mems := p.insns.foldl (fun n i => match i with
      | some (.ldx _ _ 10 _) | some (.stx _ 10 _ _) | some (.stImm _ 10 _ _) => n + 1 | _ => n) 0
    match runFuel p defaultSyscallHandler 1000000 st, evalLcnfFun 100000 f args mem0 with
    | .halt .ok s, .ok v _ =>
      unless s.getReg 0 == v do throw <| IO.userError s!"{f.name}: the program returns {s.getReg 0}, the source {v}"
      IO.println s!"{f.name}: {p.numSlots} slots, {mems} frame accesses, {1000000 - s.cu.toInt} CU"
    | _, _ => throw <| IO.userError s!"{f.name}: did not return"

/-- `sum of table[i & 7] for i < n`, with the table at address `0`. -/
def table : LcnfFun := ⟨"table", [tok, m 1],
  .jpLoop 1 [m 10, m 11, ⟨12, .one⟩] [.litU64 0, .litU64 0, .var 0]
    (.ifCond .ge (.var 10) (.litU64 20) (.ret (.var 11) (.var 12))
      (.letVal (m 20) (.primOp .and64 (.var 10) (.litU64 7))
        (.letVal (m 21) (.primOp .shl64 (.var 20) (.litU64 3))
          (.letMemLoad (m 22) ⟨23, .one⟩ .b8 (.var 21) 0 (.var 12)
            (.letVal (m 24) (.primOp .add64 (.var 11) (.var 22))
              (.letVal (m 25) (.primOp .add64 (.var 10) (.litU64 1))
                (.jmp 1 [.var 25, .var 24, .var 23])))))))⟩

def tableBytes : ByteArray :=
  (List.range 8).foldl (fun b i => (List.range 8).foldl
    (fun (b : ByteArray) j => b.push (UInt8.ofNat ((i + 1) * 1000 / 256 ^ j))) b) ByteArray.empty

/-- Compile to an ELF, load it as the runtime does, and run the loaded program. -/
def reportElf (f : LcnfFun) (rodata : ByteArray) : IO Unit := do
  match compileToElf f rodata with
  | .error e => throw <| IO.userError s!"{f.name}: {repr e}"
  | .ok out =>
    let mem := { mem0 with rodata := ⟨0, out.image.rodata, false⟩ }
    let st : VmState := { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, entryFp],
                          pc := out.prog.entryPc, cu := 100000, frames := #[], mem }
    match runFuel out.prog defaultSyscallHandler 100000 st,
        evalLcnfFun 100000 f [0x400000000] (frameMask (frameWords f) mem) with
    | .halt .ok s, .ok v _ =>
      unless s.getReg 0 == v do throw <| IO.userError s!"{f.name}: the program returns {s.getReg 0}, the source {v}"
      IO.println s!"{f.name}: ELF of {out.elf.size} bytes, {out.image.rodata.size} read-only, {frameWords f} frame words, r0 = {s.getReg 0}"
    | _, _ => throw <| IO.userError s!"{f.name}: did not return"

def all : IO Unit := do
  let a : UInt64 := 0x400000000
  report chain100 [3, 5]
  report solanaVaultFun [a, 0, 250]
  report countdownLoopFun [30]
  report (wide 5) [a]
  report (wide 8) [a]
  report (wide 14) [a]
  report (wide 40) [a]
  report (loopWide 3) [a, 20]
  report (loopWide 12) [a, 20]
  report divs [a, 123456789]
  report stores [a, 50]
  reportElf table tableBytes
  reportElf (wide 14) ByteArray.empty
  IO.println "every program returns what its source does"

end LcnfBackendBench

def main : IO Unit := LcnfBackendBench.all
