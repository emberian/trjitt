import Lean.Data.Json
open Lean

structure Sample where
  id : String
  version : Nat
  code : Array Nat
  regs : Array Nat
  budget : Nat
  words : Array (Nat × Nat)
  deriving FromJson

def stackBase : Nat := 0x200000000
def heapBase : Nat := 0x300000000
def stackSize : Nat := 64 * 4096

def Sample.bytes (x : Sample) : ByteArray := ⟨x.code.map Nat.toUInt8⟩
def Sample.initial (x : Sample) : Array UInt64 :=
  let fp := stackBase + (if x.version == 1 || x.version == 2 then stackSize else 4096)
  ((Array.range 10).map fun i => (x.regs[i]?.getD 0).toUInt64).push fp.toUInt64

def reply (x : Sample) (fields : List (String × Json)) : Json :=
  Json.mkObj (("id", toJson x.id) :: fields)

def batch (run : Sample → Json) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      let x : Sample ← fromJson? (← Json.parse line)
      if x.budget > 100000 || x.regs.size > 10 || x.version > 3 ||
          x.code.any (· > 255) || x.regs.any (· ≥ 2^64) then throw "bad input"
      for (a,v) in x.words do
        unless ((x.version == 3 && a+8 ≤ 16) ||
                (a ≥ stackBase && a+8 ≤ stackBase+stackSize) ||
                (a ≥ heapBase && a+8 ≤ heapBase+32768)) && v < 2^64 do throw "bad word"
      pure (run x)
    match result with
    | .ok j => IO.println j.compress
    | .error e => IO.println (Json.mkObj [("driver_error", toJson e)]).compress
