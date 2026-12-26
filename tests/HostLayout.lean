-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.RegionTableCheck
import Trjitt.Backend.RegionTableLinear

/-! Checks memory layouts that a validator recorded (`EMBERDANCER_LAYOUT_LOG`) against what the theorems on compiled programs ask of a host.

    HostLayout.lean FILE [MOST]

Each line is what native code was told about memory, at the start of a run and after its callbacks. `tableB` is the proved check (`tableB_sound`:
a table that passes serves the guest, `TableOk`); `apartB` looks at the rest: everything is in user space, apart from everything else, and not at address 0.
A line that starts with G is a store or a
system call that made an account longer. They are counted: no theorem covers it at a store, and `Text.checked_runs` none of them. As a control one thing in each
table is made wrong, and the check has to see it. Without FILE it runs on the lines below, from a mainnet block. -/

open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.X64HostOracle

structure Line where
  shape  : Shape
  layout : HostLayout
  spans  : List HostSpan
  leave  : Bool

def hex (s : String) : Except String Nat :=
  if s.isEmpty then .error "empty number" else s.foldl (init := .ok 0) fun r c => do
    let n ← r
    if c.isDigit then return n * 16 + (c.toNat - '0'.toNat)
    if 'a' ≤ c && c ≤ 'f' then return n * 16 + (c.toNat - 'a'.toNat + 10)
    throw s!"not a number: {s}"

def numAt (t : Array String) (i : Nat) : Except String Nat := match t[i]? with | some s => hex s | none => .error "short line"

def rowAt (t : Array String) (a : Nat) : Except String ExtEntry := do
  return ⟨BitVec.ofNat 64 (← numAt t a), BitVec.ofNat 64 (← numAt t (a + 1)), BitVec.ofNat 64 (← numAt t (a + 2)), BitVec.ofNat 32 (← numAt t (a + 3))⟩

def ownerOf : String → Except String Owner
  | "s" => .ok (.flat .stack) | "h" => .ok (.flat .heap) | "i" => .ok (.flat .input) | s => (hex s).map .ext

def parse (l : String) : Except String Line := do
  let t := ((l.splitOn " ").filter (· ≠ "")).toArray
  let num := numAt t
  let tag (i : Nat) (s : String) : Except String Unit := unless t[i]? = some s do throw s!"no {s}"
  tag 0 "T"; tag 19 "A"
  let v ← (Array.range 18).mapM fun i => num (i + 1)
  let n ← num 20
  let accts ← (Array.range n).mapM fun i => do return (← num (21 + 4 * i), ← num (22 + 4 * i), ← num (23 + 4 * i), ← num (24 + 4 * i))
  let e := 21 + 4 * n
  tag e "E"
  let table ← num (e + 1)
  let count ← num (e + 2)
  let rows ← (Array.range count).mapM fun k => do
    let a := e + 3 + 5 * k
    return (← ownerOf (t[a + 4]?.getD ""), ← rowAt t a)
  unless t.size = e + 3 + 5 * count do throw "long line"
  -- a store view starts where its region does
  unless v[5]! = v[6]! && v[9]! = v[10]! && v[13]! = v[14]! do throw "a store view is somewhere else"
  let w (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
  let opened : MemRegionId → Nat | .stack => v[8]! | .heap => v[12]! | .input => v[16]! | .rodata => 0
  let layout : HostLayout := {
    flatPtr := fun | .rodata => w v[3]! | .stack => w v[5]! | .heap => w v[9]! | .input => w v[13]!
    opened, acct := fun i => w (accts[i]?.getD default).2.2.2, extPtr := w table, count
    ext := fun k => (rows[k]?.getD (.table, ⟨0, 0, 0, 0⟩)).2, home := fun k => (rows[k]?.getD (.table, ⟨0, 0, 0, 0⟩)).1 }
  let shape : Shape := {
    flat := fun | .rodata => ⟨v[2]!, v[4]!, false⟩ | .stack => ⟨0x200000000, v[7]!, true⟩ | .heap => ⟨0x300000000, v[11]!, true⟩ | .input => ⟨0x400000000, v[15]!, v[17]! == 1⟩
    ext := accts.map fun a => ⟨a.1, a.2.1, a.2.2.1 == 1⟩ }
  let spans := [⟨w v[0]!, 0x918⟩, ⟨w v[3]!, v[4]!⟩, ⟨w v[5]!, v[7]!⟩, ⟨w v[9]!, v[11]!⟩, ⟨w v[13]!, v[15]!⟩, ⟨w table, 32 * count⟩] ++ accts.toList.map fun a => (⟨w a.2.2.2, a.2.1⟩ : HostSpan)
  return { shape, layout, spans, leave := v[1]! == 0xfffffffffffffffe }

instance (a b : HostSpan) : Decidable (a.disjoint b) := inferInstanceAs (Decidable (_ ∨ _))
instance (a : HostSpan) : Decidable a.canonicalLa48 := inferInstanceAs (Decidable (_ < _))

/-- In user space, apart, and what has bytes is not at address 0. -/
def apartB (l : List HostSpan) : Bool := l.all (fun s => decide s.canonicalLa48 && (s.len == 0 || s.base != 0)) && decide (l.Pairwise HostSpan.disjoint)

/-- The same table with one thing wrong: entry `k` a byte shorter, moved by a byte, with other rights, or gone. -/
def wrong (L : HostLayout) (k : Nat) : List HostLayout :=
  let e := L.ext k
  let put (e' : ExtEntry) : HostLayout := { L with ext := fun j => if j = k then e' else L.ext j }
  (if e.len = 0 then [] else [put { e with len := e.len - 1 }]) ++
  [put { e with hostPtr := e.hostPtr + 1 }, put { e with flags := if e.flags &&& 3 = 0 then e.flags ||| 1 else e.flags &&& ~~~3 },
   { L with count := L.count - 1, ext := fun j => L.ext (if j < k then j else j + 1), home := fun j => L.home (if j < k then j else j + 1) }]

/-- The table does not serve without entry `k`: a piece that is covered by the ones beside it may go, and so may a flat region that is open to its end. -/
def needed (S : Shape) (L : HostLayout) (k : Nat) : Bool :=
  ((List.range L.count).all fun j => j = k || decide (L.home j ≠ L.home k)) &&
  (match L.home k with | .flat rid => decide (L.opened rid < (S.flat rid).size) | _ => (S.region (L.home k)).size != 0)

def samples : List String := [
  "T 7ffea72cd390 fffffffffffffffe 100000000 7b5ebf361598 121378 7181946bb000 7181946bb000 40000 10000 71819467b000 71819467b000 8000 8000 7b5f6abb0000 7b5f6abb0000 60 60 1 A a 400000060 7028 1 7b5c8ce0f420 400009888 60 1 7b5f6abb0068 4000098e8 7408 0 7b5c24b71020 4000134f0 60 1 7b5f6abb00d0 400013550 54048 1 7b5c8600f160 400069d98 60 1 7b5f6abb0138 400069df8 176b 0 71813df14478 40006dd63 65 1 7b5f6abb019b 40006ddc8 24 0 7b5c1d438b20 4000705ec a4 1 7b5f6abb0204 E 7ffea72d5d40 e 200000000 40000 7181946bb000 2 s 300000000 8000 71819467b000 2 h 400000000 60 7b5f6abb0000 1 i 400000060 7028 7b5c8ce0f420 5 0 400009888 60 7b5f6abb0068 1 1 4000098e8 7408 7b5c24b71020 0 2 4000134f0 60 7b5f6abb00d0 1 3 400013550 1000 7b5c8600f160 1 4 400014549 5304f 7b5c86010159 2 4 400069d98 60 7b5f6abb0138 1 5 400069df8 176b 71813df14478 0 6 40006dd63 65 7b5f6abb019b 1 7 40006ddc8 24 7b5c1d438b20 0 8 4000705ec a4 7b5f6abb0204 1 9",
  "T 7ffea7229d90 fffffffffffffffe 100000000 7b5ea895f290 8cd30 71819462b000 71819462b000 40000 8000 7181945eb000 7181945eb000 8000 8000 7b5f6abb6000 7b5f6abb6000 60 60 1 A 2 400000060 aa 1 7b5c7e80ee60 40000290a 46 1 7b5f6abb6062 E 7ffea722a700 5 200000000 40000 71819462b000 2 s 300000000 8000 7181945eb000 2 h 400000000 60 7b5f6abb6000 1 i 400000060 aa 7b5c7e80ee60 5 0 40000290a 46 7b5f6abb6062 1 1",
  "T 7ffea7229d90 fffffffffffffffe 0 7b5eced5d200 2fff8 71819462b000 71819462b000 40000 8000 7181945eb000 7181945eb000 8000 8000 7b5f6abb6000 7b5f6abb6000 60 60 1 A a 400000060 24 0 7b5c1d449ce0 400002884 64 1 7b5f6abb6064 4000028e8 0 0 0 4000050e8 60 1 7b5f6abb60d0 400005148 a00 0 7b5c22f7f5e0 400008348 60 1 7b5f6abb6138 4000083a8 0 0 0 40000aba8 60 1 7b5f6abb61a0 40000ac08 18c030 1 7b5c9dc0fae0 400199438 80 1 7b5f6abb6208 E 7ffea7232740 f 200000000 40000 71819462b000 2 s 300000000 8000 7181945eb000 2 h 400000000 60 7b5f6abb6000 1 i 400000060 24 7b5c1d449ce0 0 0 400002884 64 7b5f6abb6064 1 1 4000028e8 0 0 0 2 4000050e8 60 7b5f6abb60d0 1 3 400005148 a00 7b5c22f7f5e0 0 4 400008348 60 7b5f6abb6138 1 5 4000083a8 0 0 0 6 40000aba8 60 7b5f6abb61a0 1 7 40000ac08 18c030 7b5c9dc0fae0 2 8 40000cc08 2000 7b5c9dc11ae0 1 8 40000ec01 188037 7b5c9dc13ad9 2 8 400199438 80 7b5f6abb6208 1 9"]

def main (args : List String) : IO UInt32 := do
  let lines ← match args with
    | f :: _ => pure ((← IO.FS.readFile f).splitOn "\n" |>.filter (· ≠ ""))
    | [] => pure samples
  let most := (args[1]?.bind String.toNat?).getD lines.length
  let mut tables := 0; let mut bad := 0; let mut split := 0; let mut short := 0; let mut grow := 0; let mut leave := 0; let mut controls := 0; let mut missed := 0; let mut entries := 0
  let mut grew := 0
  for l in lines.take most do
    if l.startsWith "G" then grew := grew + 1; continue
    match parse l with
    | .error e => IO.eprintln s!"line {tables + 1}: {e}"; bad := bad + 1
    | .ok r =>
      tables := tables + 1
      let L := r.layout
      entries := entries + L.count
      if L.opened .stack < (r.shape.flat .stack).size || L.opened .heap < (r.shape.flat .heap).size then short := short + 1
      if (List.range L.count).any fun k => k > 0 && L.home k = L.home (k - 1) then split := split + 1
      if (List.range L.count).any fun k => (L.ext k).flags &&& 4 ≠ 0 then grow := grow + 1
      if r.leave then leave := leave + 1
      let t := tableB r.shape L
      let a := apartB r.spans
      unless t && a do
        bad := bad + 1
        if bad ≤ 10 then
          let ks := (List.range L.count).filter fun k => !entryB r.shape L k
          IO.eprintln s!"line {tables}: table {t} (regions {r.shape.regionsB}, wrong entries {ks}), apart {a}\n  {l.take 600}"
      if t && L.count > 0 then
        let k := tables * 7919 % L.count
        if needed r.shape L k then
          for x in wrong L k do
            controls := controls + 1
            if tableB r.shape x then missed := missed + 1; if missed ≤ 5 then IO.eprintln s!"line {tables}: the check does not see that entry {k} is wrong"
  IO.println s!"{tables} tables, {entries} entries: {bad} do not pass. {short} open stack or heap in part, {split} show an account in pieces, {grow} have an account that may grow, {leave} let the image answer memory calls. {grew} times a store or a system call made an account longer. {controls} controls, {missed} missed"
  return if bad = 0 && missed = 0 && tables > 0 then 0 else 1
