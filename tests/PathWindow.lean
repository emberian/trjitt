-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeWitness
import Trjitt.Decompile.TapeHost
import Trjitt.Decompile.SkewWindow

/-! Windows of transactions on private copies against the same transactions one after the other, in full, on the reference machine
    (`Trjitt/Decompile/PathWindow.lean`); and the middle machine of `SkewWindow.lean`, which runs the paths' sBPF code, against both.
    The program is `FissionTapeWitness.lean`'s: it adds 1 to a word that is 5 or more, and returns 1 for a smaller one. Run with
    tests/run_lean.sh tests/PathWindow.lean -/

open Trjitt.Sbpf Trjitt.Decompile.FissionCert Trjitt.Decompile.FissionCert.Witness Trjitt.Decompile.PathWindow Trjitt.Decompile.SkewWindow Trjitt.Decompile.TapeCode
abbrev word := Trjitt.Decompile.FissionCert.Witness.at'

/-- The two ways through the program, each with the guard on the limit that the C interface asks for. -/
def high : Cert := certOf #[.load .b8 word, .bin .ltu 3 0, .guard 4 false, .bin .add 3 1, .load .b8 limitAt, .bin .leu 2 7, .guard 8 true, .store .b8 6 word, .out 2 0] 6 #[] 0
def few : Cert := certOf #[.load .b8 word, .bin .ltu 3 0, .guard 4 true, .load .b8 limitAt, .bin .leu 2 6, .guard 7 true, .out 2 0] 4 #[] 1

/-- A transaction on account `a` with a limit. Account 0 is the program and, here, pays. -/
def member (c : Cert) (a limit : Nat) : Member where
  Ps := #[prog]
  cert := c
  acct t := if t = 0 then 0 else a
  own x := if limitAt ≤ x ∧ x < limitAt + 8 then byteOf limit.toUInt64 (x - limitAt) else 0
  fee := 3
  base := builtins

/-- The accounts: the program, and words. -/
def bank (ws : Array UInt64) : Bank := fun g =>
  let x := shape.acct (if g = 0 then 0 else 1)
  { lam := 100000, owner := fun j => if j < 32 then x.owner.get! j else 0, len := x.dlen
    data := fun o => if o < x.dlen then (if g = 0 then 0 else byteOf (ws.getD (g - 1) 0) o) else 0 }

def same (a b : AcctSt) : Bool := a.lam == b.lam && a.len == b.len && (List.range 33).all (fun j => a.owner j == b.owner j) && (List.range (a.len + 9)).all fun o => a.data o == b.data o

/-- The code of a certified tape, as `keep` makes it. -/
def codeOf (m : Member) : Except String (Code (fun _ => True) m) :=
  match (mergeTapes #[m.cert.tape]).bind fun p => (lowerDeep m.Ps p).map fun L => (p, L) with
  | .error e => .error e
  | .ok (p, L) =>
    match h : verifyProgramWithConfig .v0 L.text 0 (.forVersion .v0) with
    | .error _ => .error "verifier"
    | .ok q =>
      if h2 : L.text.size / 8 < 2 ^ 23 ∧ codeOk m.Ps q p.dag p.paths L.code = true ∧ (p.paths.size = 1 ∧ p.paths[0]!.t = m.cert.tape) ∧ L.code.acts.derives = false ∧ Placed L.code then
        .ok (.make ⟨h, h2.1, h2.2.1⟩ h2.2.2.1 h2.2.2.2.1 trivial h2.2.2.2.2 100000 (by decide)) else .error "code"

def job (m : Member) (path code : Bool) : Except String (Job fun _ => True) :=
  if path then
    if code then (codeOf m).map fun c => ⟨m.tx, some ⟨m, c⟩, fun h => by cases h; rfl⟩ else .ok ⟨m.tx, none, fun h => by cases h⟩
  else .ok ⟨{ m.tx with path := none }, none, fun h => by cases h⟩

/-- An account is a function of what it was computed from. This is the same account, written down. -/
def freeze (a : AcctSt) : AcctSt :=
  let ow : ByteArray := ⟨(Array.range 32).map a.owner⟩
  let da : ByteArray := ⟨(Array.range a.len).map a.data⟩
  { lam := a.lam, len := a.len, owner := fun j => if j < 32 then ow.get! j else 0, data := fun o => if o < da.size then da.get! o else 0 }

/-- The accounts 0 to 3, which is all there are here: as data, so that they are worked out once. -/
def written (B : Bank) : Array AcctSt := (Array.range 4).map fun g => freeze (B g)
def writtenPriv (o : Priv) : Array (Option AcctSt) := (Array.range 4).map fun g => (o g).map freeze
def bankOf (l : Array AcctSt) (g : Nat) : AcctSt := l.getD g .gone
def privOf (l : Array (Option AcctSt)) (g : Nat) : Option AcctSt := l.getD g none

/-- `serial`, written down between the transactions. -/
def serialF : List Tx → Bank → Option (Bank × List Receipt)
  | [], B => some (B, [])
  | t :: ts, B => (t.run B).bind fun (B, r) => (let l := written B; serialF ts (bankOf l)).map fun (B, rs) => (B, r :: rs)

/-- `window` likewise. `keep` false: one that forgets its copies. -/
def windowF (keep : Bool) (B : Bank) : List Tx → Priv → Option (Priv × List Receipt)
  | [], o => some (o, [])
  | t :: ts, o => (t.step B (if keep then o else fun _ => none)).bind fun (o', r) =>
    (let l := writtenPriv fun g => (o' g).or (o g); windowF keep B ts (privOf l)).map fun (o, rs) => (o, r :: rs)

/-- The middle machine to its end. -/
partial def drive (js : List (Job fun _ => True)) (B : Bank) (x : Mid fun _ => True) (n : Nat) : Mid (fun _ => True) × Nat :=
  match midStep js B x with
  | none => (x, n)
  | some (.at_ p) => let l := writtenPriv p.o; drive js B (.at_ { p with o := privOf l }) (n + 1)
  | some y => drive js B y (n + 1)

def main : IO UInt32 := do
  let mut bad : UInt32 := 0
  let say (name : String) (ok : Bool) : IO UInt32 := do IO.println s!"{if ok then "ok  " else "FAIL"} {name}"; (← IO.getStdout).flush; return if ok then 0 else 1
  for (n, c) in [("high", high), ("few", few)] do
    bad := bad ||| (← say s!"{n}: certified, with its limit" (certifyFissionTape #[prog] c && limitGuarded c.tape))
  -- accounts 1 and 2 hold 3 and 10
  let l := written (bank #[3, 10])
  let B := bankOf l
  let jobs := do
    return [← job (member high 1 1000) true true,    -- does not hold for 3: in full, and fails
            ← job (member few 1 1000) true true,     -- holds, and fails
            ← job (member high 2 1000) true true,    -- holds
            ← job (member high 2 1000) true true,    -- holds on what the one before left in the host's copy
            ← job (member high 2 1000) false false,  -- has no path
            ← job (member high 2 6) true false]      -- holds on what the runtime left, with just enough units
  let js ← match jobs with
    | .error e => do IO.println s!"FAIL no code: {e}"; return 1
    | .ok js => pure js
  let ts := js.map (·.tx)
  let like (B1 B2 : Bank) := (List.range 4).all fun g => same (B1 g) (B2 g)
  match serialF ts B, windowF true B ts fun _ => none with
  | some (B1, r1), some (o, r2) =>
    let word (g : Nat) := (B1 g).data 0
    bad := bad ||| (← say "in order: 3 stays, 10 becomes 14, each fee is taken" (word 1 == 3 && word 2 == 14 && (B1 0).lam == 100000 - 18 &&
      r1.map (·.err) == [some 1, some 1, none, none, none, none] && r1.map (·.units) == [4, 4, 6, 6, 6, 6]))
    bad := bad ||| (← say "the window leaves the same accounts, units and errors" (r1 == r2 && like B1 (o.over B)))
    let (e, n) := drive js B (.at_ .first) 0
    bad := bad ||| (← say s!"so does the middle machine, on the paths' code ({n} steps)" (match e with
      | .at_ p => p.i == js.length && p.rs == r1 && like B1 (p.o.over B)
      | _ => false))
    bad := bad ||| (← say "a window that forgets its copies does not" (match windowF false B ts fun _ => none with
      | some (f, r3) => !(r3 == r1 && like B1 (f.over B))
      | none => true))
  | _, _ => bad := bad ||| (← say "a window" false)
  let holds (m : Member) (v : UInt64) := (m.onPath (bank #[v])).isSome
  bad := bad ||| (← say "paths hold where their guards do" (holds (member high 1 1000) 10 && !holds (member high 1 1000) 3 && holds (member few 1 1000) 3 && !holds (member few 1 1000) 5))
  bad := bad ||| (← say "and not below their units" (!holds (member high 1 5) 10 && holds (member high 1 6) 10))
  return bad
