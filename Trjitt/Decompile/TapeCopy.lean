-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCode

/-!
# Writing the copy of a callee

`copyOf` runs a function of a program on abstract values, over every way it can take on them, and writes the instructions it met once
for every depth of frames, with counting before each jump, call and return. It gives the code and the list of states that
`calleeOk` checks. Nothing here is trusted.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

def AV.join : AV → AV → AV
  | .unset, _ | _, .unset => .unset
  | .k x, .k y => if x = y then .k x else .any
  | _, _ => .any

def ownStrict : List (Nat × MemWidth × AV) → Bool
  | [] | [_] => true
  | e :: g :: l => decide (e.1 + e.2.1.bytes.toNat ≤ g.1) && ownStrict (g :: l)

def ownJoinGo : List (Nat × MemWidth × AV) → List (Nat × MemWidth × AV) → List (Nat × MemWidth × AV)
  | [], _ | _, [] => []
  | e :: as, g :: bs =>
    if g.1 + g.2.1.bytes.toNat ≤ e.1 then ownJoinGo (e :: as) bs
    else if e.1 + e.2.1.bytes.toNat ≤ g.1 then ownJoinGo as (g :: bs)
    else if e.1 = g.1 && e.2.1 = g.2.1 then (e.1, e.2.1, e.2.2.join g.2.2) :: ownJoinGo as bs
    else match (ownGet (g :: bs) e.1 e.2.1).map fun v => (e.1, e.2.1, e.2.2.join v) with
      | some x => x :: ownJoinGo as (g :: bs)
      | none => ownJoinGo as (g :: bs)

def ASt.join (a b : ASt) : ASt :=
  { a with
    regs := (Array.range 10).map fun i => (a.regs.getD i .unset).join (b.regs.getD i .unset)
    frames := (a.frames.zip b.frames).map fun (f, g) => { f with r6 := f.r6.join g.r6, r7 := f.r7.join g.r7, r8 := f.r8.join g.r8, r9 := f.r9.join g.r9 }
    own := if ownStrict a.own && ownStrict b.own then ownJoinGo a.own b.own
      else a.own.filterMap fun e => (ownGet b.own e.1 e.2.1).map fun v => (e.1, e.2.1, e.2.2.join v)
    outs := a.outs.filter b.outs.contains }

/-- An address in the stack. -/
def AV.pointer : AV → Bool
  | .k c => 0x200000000 ≤ c && c < 0x200040000
  | _ => false

/-- Which cells two states that are made one have both set. -/
inductive Same where
  | all
  /-- Those of the frames further out. -/
  | outer
  | none
  deriving DecidableEq

/-- Two states of one place that differ in no pointer into the stack, a pointer that is not known being of no use, and whose frames return to the same places.
And they have set the `cells`, too: a function leaves a result only if it says so in another cell, and what is known of the two belongs together. -/
def ASt.alike (cells : Same) (a b : ASt) : Bool :=
  let same (x y : AV) : Bool := !(x.pointer || y.pointer) || x == y || x == .unset || y == .unset
  let must (fp : Nat) (e : Nat × MemWidth × AV) : Bool := cells = .all || (cells = .outer && e.1 + 4096 < fp) || e.2.2.pointer
  let pairOk (e g : Nat × MemWidth × AV) : Bool := g.1 == e.1 && g.2.1 == e.2.1 && (!(e.2.2.pointer || g.2.2.pointer) || g.2.2 == e.2.2)
  let rec scan : List (Nat × MemWidth × AV) → List (Nat × MemWidth × AV) → Bool
    | [], bs => bs.all fun g => !must b.fp.toNat g
    | as, [] => as.all fun e => !must a.fp.toNat e
    | e :: as, g :: bs =>
      if e.1 < g.1 then !must a.fp.toNat e && scan as (g :: bs)
      else if g.1 < e.1 then !must b.fp.toNat g && scan (e :: as) bs
      else (!(must a.fp.toNat e || must b.fp.toNat g) || pairOk e g) && scan as bs
  let has (fp : Nat) (l m : List (Nat × MemWidth × AV)) : Bool := l.all fun e => !must fp e || m.any (pairOk e)
  (List.range 10).all (fun i => same (a.regs.getD i .unset) (b.regs.getD i .unset)) && a.frames.length == b.frames.length &&
    (a.frames.zip b.frames).all (fun (f, g) => f.ret == g.ret && same f.r6 g.r6 && same f.r7 g.r7 && same f.r8 g.r8 && same f.r9 g.r9) &&
    (cells ≠ .all || a.own.length == b.own.length) &&
    (if ownStrict a.own && ownStrict b.own then scan a.own b.own else has a.fp.toNat a.own b.own && has b.fp.toNat b.own a.own)

/-- When states of one place are made one. -/
inductive Merge where
  /-- When so many are alike to the cells they set: loops that count to a known number are followed to their end. -/
  | after (n : Nat)
  /-- Those at once that have set the same cells further out, and just behind a call, before what it says is looked at, all the same; and others when there are so many. -/
  | apart (n : Nat)

/-- A place in the copy: the depth of its frame, the program's frame pointer there, and the instruction. -/
abbrev Key := Nat × UInt64 × Nat

def ASt.key (a : ASt) : Key := (a.frames.length, a.fp, a.pc)

/-- An abstract state met, and the ones that follow it (by number). `none`: no way on. -/
structure Met where
  st : ASt
  next : List Nat := []
  trap : Bool := false
  deriving Inhabited

structure Explorer where
  mets : Array Met := #[]
  at' : Std.HashMap Key (List Nat) := {}
  /-- The same, by where the frames return to: only such states can be alike. -/
  from' : Std.HashMap (Key × List Nat) (List Nat) := {}

/-- How many frames below the first a copy may have: the counter and the word beside it lie in the caller's frame, and code reaches 32 KiB down from its own.
What would call more deeply stops there. -/
def deepest : Nat := 6

/-- What comes after state `a` in the program, as if the copy were the program; `none`: a place where the re-run stops, or that is not followed. -/
def onward (P : Prog) (c : CallSpec) (looked : Std.HashMap Key Unit) (a : ASt) : Option (List ASt) :=
  let X : Site := { P, Q := P.p, c, fp0 := 0, low := 0, cnt := 0, tmp := 0 }
  match P.p.insns[a.pc]! with
  | none => none
  | some i => if a.pc ≥ P.p.numSlots then none else
    -- the copy's side is made the same as the program's, but for addresses, where only the program's counts
    match i with
    | .ldx w d r off => match if looked.contains a.key then none else a.addr r off with
      | some va => match aload X a va w with
        | some v => a.put d (some v) 1 1
        | none => if ownPlace P c va w = some false then (roWord P va w).bind fun v => a.put d (some (.k v)) 1 1 else none
      -- an address that is not known: the copy will look whether it is one of the program's data
      | none => if r ≠ 10 && a.av r ≠ .unset then a.put d (some .any) 1 1 else none
    | .stx w d r off => if r = 10 then none else (a.addr d off).bind fun va => (astore X a va w (a.av r)).map fun b => [b.to (a.pc + 1) 0]
    | .stImm w d off m => (a.addr d off).bind fun va => (astore X a va w (.k (sext32To64 m))).map fun b => [b.to (a.pc + 1) 0]
    | .alu64Reg .mov d 10 => a.put d (some (.k a.fp)) 1 1
    | .jcc64Imm k d off m => (known2 (evalJcc64 k) (a.av d) (.k (sext32To64 m))).map fun b =>
      let fall := if b = some true then [] else [a.to (a.pc + 1) 0]
      if skipsDivision P.p a.pc k d off m then fall else if b = some false then fall else a.to (jumpTargetPc a.pc off) 0 :: fall
    | .exit => match a.frames with
      | [] => if (List.range c.outs.size).all (a.outs.contains ·) then some [] else none
      | _ => astep X a i i
    | .callImm t => if a.frames.length ≥ deepest then none else astep X a (.callImm t) (.callImm t)
    | i => astep X a i i

/-- The registers an instruction reads and the ones it sets, below `r10`. -/
def readsOf : Insn → List Nat
  | .alu64Imm .mov _ _ | .alu32Imm .mov _ _ | .lddw .. | .ja _ => []
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .endian _ d | .jcc64Imm _ d _ _ | .jcc32Imm _ d _ _ | .stImm _ d _ _ => [d.toNat]
  | .alu64Reg .mov _ r | .alu32Reg .mov _ r | .ldx _ _ r _ => [r.toNat]
  | .alu64Reg _ d r | .alu32Reg _ d r | .jcc64Reg _ d r _ | .jcc32Reg _ d r _ | .stx _ d r _ => [d.toNat, r.toNat]
  | .callImm _ => []
  | .exit => []
  | _ => List.range 10
def setsOf : Insn → List Nat
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .alu64Reg _ d _ | .alu32Reg _ d _ | .lddw d _ | .endian _ d | .ldx _ d _ _ => [d.toNat]
  | _ => []

/-- Registers as bits. -/
def bits (l : List Nat) : Nat := l.foldl (fun m r => m ||| (1 <<< r)) 0

/-- What may still be read of the registers in front of every instruction that function `entry` and those it calls have: by address in the program. -/
partial def liveIn (P : Prog) (entry : Nat) (rets : List Reg := []) : Std.HashMap Nat Nat :=
  let insn (pc : Nat) : Insn := (P.p.insns[pc]!).getD .exit
  let next (pc : Nat) : List Nat := match insn pc with
    | .exit => []
    | .ja off => [jumpTargetPc pc off]
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => [pc + 1, jumpTargetPc pc off]
    | i => [pc + i.slots]
  -- the instructions of a function, without those it calls, and the functions it calls
  let rec body (seen : Std.HashMap Nat Unit) (l : Array Nat) : List Nat → Array Nat
    | [] => l
    | pc :: todo => if seen.contains pc || pc ≥ P.p.numSlots then body seen l todo else body (seen.insert pc ()) (l.push pc) (next pc ++ todo)
  let rec functions (seen : Std.HashMap Nat Unit) (l : Array (Nat × Array Nat)) : List Nat → Array (Nat × Array Nat)
    | [] => l
    | f :: todo => if seen.contains f || l.size > 400 then functions seen l todo else
      let b := (body {} #[] [f]).qsort (· > ·)
      functions (seen.insert f ()) (l.push (f, b)) (b.foldl (fun t pc => match insn pc with | .callImm t' => t' :: t | _ => t) todo)
  let fs := functions {} #[] [entry]
  -- `back`: what is read behind the calls of a function of the registers it need not give back: some calls have fewer arguments than the function copies
  let rec settle (live back : Std.HashMap Nat Nat) : Std.HashMap Nat Nat :=
    let (live, back, changed) := fs.foldl (init := (live, back, false)) fun st f => f.2.foldl (init := st) fun (live, back, ch) pc =>
      let i := insn pc
      let at' (q : Nat) : Nat := live.getD q 0
      let (new, back, ch) := match i with
        | .exit => (1 ||| (if f.1 = entry then bits (rets.map (·.toNat)) else 0) ||| back.getD f.1 0, back, ch)
        | .callImm t =>
          let b := back.getD t 0 ||| (at' (pc + 1) &&& bits [1, 2, 3, 4, 5])
          (at' t ||| (at' (pc + 1) &&& bits [6, 7, 8, 9]), back.insert t b, ch || b != back.getD t 0)
        | i => (((next pc).foldl (fun m q => m ||| at' q) 0 &&& (1023 ^^^ bits (setsOf i))) ||| (bits (readsOf i) &&& 1023), back, ch)
      -- an instruction that two functions have
      let new := new ||| at' pc
      if new = at' pc then (live, back, ch) else (live.insert pc new, back, true)
    if changed then settle live back else live
  settle {} {}

/-- The instructions behind a call, up to the next jump. -/
def behindCalls (P : Prog) (live : Std.HashMap Nat Nat) : Std.HashMap Nat Unit :=
  let rec run (m : Std.HashMap Nat Unit) (pc : Nat) : Nat → Std.HashMap Nat Unit
    | 0 => m
    | n + 1 =>
      let m := m.insert pc ()
      match (P.p.insns[pc]!).getD .exit with
      | .ldx .. | .alu64Imm .. | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .stx .. | .stImm .. => run m (pc + 1) n
      | _ => m
  live.fold (init := {}) fun m pc _ => match P.p.insns[pc]! with
    | some (.callImm _) => run m (pc + 1) 16
    | _ => m

/-- Without what nobody reads any more: registers, here and where the frames return to, and the cells of frames that are gone. Else two states that go on alike are told apart by it. -/
def ASt.tidy (live : Std.HashMap Nat Nat) (a : ASt) : ASt :=
  let keep (pc r : Nat) (v : AV) : AV := if (live.getD pc 1023).testBit r then v else .unset
  { a with
    regs := (Array.range a.regs.size).map fun r => keep a.pc r (a.regs.getD r .unset)
    frames := a.frames.map fun f => { f with r6 := keep f.ret 6 f.r6, r7 := keep f.ret 7 f.r7, r8 := keep f.ret 8 f.r8, r9 := keep f.ret 9 f.r9 }
    own := a.own.filter fun e => e.1 < a.fp.toNat }

/-- Follow every way. States of one place that say the same or more are one; a place met very often is made to say less. -/
partial def explore (P : Prog) (c : CallSpec) (start : ASt) (limit : Nat) (merge : Merge) (live : Std.HashMap Nat Nat) (behind : Std.HashMap Nat Unit) (looked : Std.HashMap Key Unit) : Except String Explorer := do
  let plain (a : ASt) : ASt := { a.tidy live with cpc := 0, due := 0, frames := a.frames.map fun f => { f with cret := 0 } }
  let enter (E : Explorer) (a : ASt) : Explorer × Nat × Bool :=
    let a := plain a
    let k := (a.key, a.frames.map (·.ret))
    let seen := E.from'.getD k []
    match seen.find? fun j => a.le E.mets[j]!.st with
    | some j => (E, j, false)
    | none =>
      let like (cells : Same) := seen.filter fun j => a.alike cells E.mets[j]!.st
      let one := match merge with
        | .after n => if seen.length < n then [] else let l := like .all; if l.length < n then [] else l
        | .apart n => match like (if behind.contains a.pc then .all else .outer) with
          | [] => let l := like .none; if l.length < n then [] else l
          | l => l
      let a := one.foldl (fun a j => a.join E.mets[j]!.st) a
      ({ mets := E.mets.push { st := a }, at' := E.at'.insert a.key (E.mets.size :: E.at'.getD a.key []), from' := E.from'.insert k (E.mets.size :: seen) }, E.mets.size, true)
  let start := start.tidy live
  let rec go (E : Explorer) : List Nat → Except String Explorer
    | [] => pure E
    | j :: todo => do
      if E.mets.size > limit then
        throw s!"a callee with too many ways: {E.at'.size} places, {E.from'.size} with the calls they are reached by"
      match onward P c looked E.mets[j]!.st with
      | none => go { E with mets := E.mets.modify j fun m => { m with trap := true } } todo
      | some l =>
        let mut E := E
        let mut next := []
        let mut todo := todo
        for b in l do
          let (E', i, new) := enter E b
          E := E'
          next := next ++ [i]
          if new then todo := i :: todo
        go { E with mets := E.mets.modify j fun m => { m with next } } todo
  let (E, _, _) := enter {} start
  go E [0]

/-! ## Code -/

def isLeave : Insn → Bool
  | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .callImm _ | .exit => true
  | _ => false

/-- One place's code: counting before it, the instruction, counting behind it. -/
structure Piece where
  key : Key
  insn : Insn
  /-- How much is due when it is reached, and whether that is counted first. -/
  due : Nat
  before : Bool
  after : Bool
  /-- A register that holds nothing there, before and after. -/
  freeBefore : Option Nat
  freeAfter : Option Nat
  trap : Bool
  /-- The place of a constant that a load of read-only data becomes. -/
  data : Option UInt64
  /-- A load at an address that is not known, and the register to look with. -/
  table : Option (Nat × Bool) := none
  cpc : Nat := 0
  deriving Inhabited

def Piece.body (p : Piece) : Nat := p.cpc + if p.before then (if p.freeBefore.isSome then 3 else 5) else 0
/-- Slots of the instruction in the copy. -/
def Piece.len (p : Piece) : Nat := if p.trap then 2 else if let some (_, aside) := p.table then (if aside then 9 else 7) else if p.data.isSome then 2 else match p.insn with | .alu64Reg .mov _ 10 => 2 | i => i.slots
def Piece.end' (p : Piece) : Nat := p.body + p.len
def Piece.size (p : Piece) : Nat := p.end' - p.cpc + if p.after then (if p.freeAfter.isSome then 3 else 5) else 0
/-- What is due behind the instruction. -/
def Piece.behind (p : Piece) : Nat := (if p.before then 0 else p.due) + 1

/-- `cnt += n` in register `r`, put aside if it has to be. -/
def countCode (cntOff tmpOff : Int16) (n : Nat) : Option Nat → Array Insn
  | some r => #[.ldx .b8 r.toUInt8 10 cntOff, .alu64Imm .add r.toUInt8 (Int32.ofNat n), .stx .b8 10 r.toUInt8 cntOff]
  | none => #[.stx .b8 10 1 tmpOff, .ldx .b8 1 10 cntOff, .alu64Imm .add 1 (Int32.ofNat n), .stx .b8 10 1 cntOff, .ldx .b8 1 10 tmpOff]

def off16 (a b : Int) : Except String Int16 :=
  if -32768 ≤ a - b ∧ a - b ≤ 32767 then .ok (Int16.ofInt (a - b)) else .error "out of reach"

def bits16 (l : List Nat) : UInt16 := l.foldl (fun (m : UInt16) r => if r < 10 then m ||| ((1 : UInt16) <<< r.toUInt16) else m) 0

def free16 (m : UInt16) : Option Nat := (List.range 10).find? fun r => (m &&& ((1 : UInt16) <<< r.toUInt16)) == 0

/-- Registers that may still be read, as a 10-bit mask per place, going around until nothing changes. -/
def liveness (P : Prog) (rets : List Reg) (keys : Array Key) (keyId : Std.HashMap Key Nat) (edges : Std.HashMap Key (List Key)) : Array UInt16 := Id.run do
  let n := keys.size
  let insns : Array Insn := keys.map fun k => (P.p.insns[k.2.2]!).getD .exit
  let succs : Array (List Nat) := keys.map fun k => (edges.getD k []).filterMap (keyId[·]?)
  let retAfter : Array (Option Nat) := keys.map fun k => keyId[(k.1, k.2.1, k.2.2 + 1)]?
  let rdMask : Array UInt16 := insns.map fun i => bits16 (readsOf i)
  let clrMask : Array UInt16 := insns.map fun i => (0x03ff : UInt16) ^^^ bits16 (setsOf i)
  let exit0 : UInt16 := (1 : UInt16) ||| bits16 (rets.map (·.toNat))
  let mut live : Array UInt16 := Array.replicate n (0x03ff : UInt16)
  for _ in [:400] do
    let mut changed := false
    let mut idx := n
    while idx > 0 do
      idx := idx - 1
      let i := insns[idx]!
      let after : UInt16 := succs[idx]!.foldl (fun (s : UInt16) j => s ||| live[j]!) 0
      let out : UInt16 := match i with
        | .exit => if keys[idx]!.1 = 0 then exit0 else after &&& 0x003f
        | .callImm _ => match retAfter[idx]! with
          | some j => after ||| (live[j]! &&& 0x03c0)
          | none => after
        | _ => after
      let new : UInt16 := (out &&& clrMask[idx]!) ||| rdMask[idx]!
      if new != live[idx]! then
        live := live.set! idx new
        changed := true
    if !changed then break
  return live

structure Lay where
  P : Prog
  fp0 : Nat
  cnt : Nat
  tmp : Nat
  pieces : Array Piece
  /-- The number of a place's piece. -/
  num : Std.HashMap Key Nat
  trapPc : Nat

def Lay.at' (L : Lay) (k : Key) : Option Piece := (L.num[k]?).map fun i => L.pieces[i]!

/-- A piece's code. -/
def Lay.code (L : Lay) (p : Piece) : Except String (Array Insn) := do
  if p.trap then return #[.alu64Imm .mov 0 0, .alu64Reg .div 0 0]
  let r10 : Int := L.fp0 + 4096 * p.key.1
  let cntOff ← off16 L.cnt r10
  let tmpOff ← off16 L.tmp r10
  let next := p.body + 1
  -- where a jump goes; one that nothing takes, or that the re-run stops at, goes to the trap
  let jump (off : Int16) (cut : Bool) : Except String Int16 :=
    match if cut then none else L.at' (p.key.1, p.key.2.1, jumpTargetPc p.key.2.2 off) with
    | some t => off16 t.cpc next
    | none => off16 L.trapPc next
  let own (r : Reg) (off : Int16) : Except String Int16 := if r = 10 then off16 (p.key.2.1 + offU off).toNat r10 else .ok off
  if let (some (t, aside), .ldx w d r off) := (p.table, p.insn) then
    let lo := dataBase L.P |>.toNat
    let hi := lo + L.P.ro.size
    let seg := lo / 2 ^ 32
    let a : Int := (lo : Int) - (seg * 2 ^ 32 : Nat) - off.toInt
    let b : Int := (hi : Int) - (seg * 2 ^ 32 : Nat) - w.bytes.toNat - off.toInt
    if a < 0 || b < a || b ≥ 2 ^ 31 || hi > 0x200000000 then throw "data in an odd place"
    let t := t.toUInt8
    let out (k : Nat) : Except String Int16 := off16 L.trapPc (p.body + (if aside then 1 else 0) + k + 1)
    let look : Array Insn := #[.alu64Reg .mov t r, .alu64Imm .rsh t 32, .jcc64Imm .ne t (← out 2) (Int32.ofNat seg), .alu32Reg .mov t r, .jcc64Imm .lt t (← out 4) (Int32.ofInt a), .jcc64Imm .gt t (← out 5) (Int32.ofInt b)]
    return (if p.before then countCode cntOff tmpOff p.due p.freeBefore else #[]) ++ (if aside then #[Insn.stx .b8 10 t tmpOff] else #[]) ++ look ++ (if aside then #[Insn.ldx .b8 t 10 tmpOff] else #[]) ++ (← finish' cntOff tmpOff (.ldx w d r off))
  let i ← match p.data, p.insn with
    | some v, .ldx _ d _ _ => pure (Insn.lddw d v)
    | _, .alu64Reg .mov d 10 => pure (Insn.lddw d p.key.2.1)
    | _, .ldx w d r off => return ← finish cntOff tmpOff (.ldx w d r (← own r off))
    | _, .stx w d r off => return ← finish cntOff tmpOff (.stx w d r (← own d off))
    | _, .stImm w d off m => return ← finish cntOff tmpOff (.stImm w d (← own d off) m)
    | _, .ja off => return ← finish cntOff tmpOff (.ja (← jump off false))
    | _, .jcc64Imm c d off m => return ← finish cntOff tmpOff (.jcc64Imm c d (← jump off (skipsDivision L.P.p p.key.2.2 c d off m)) m)
    | _, .jcc64Reg c d r off => return ← finish cntOff tmpOff (.jcc64Reg c d r (← jump off false))
    | _, .jcc32Imm c d off m => return ← finish cntOff tmpOff (.jcc32Imm c d (← jump off false) m)
    | _, .jcc32Reg c d r off => return ← finish cntOff tmpOff (.jcc32Reg c d r (← jump off false))
    | _, .callImm t => match L.at' (p.key.1 + 1, p.key.2.1 + callFrameBump L.P.p.version L.P.p.cfg, t) with
      | some t => pure (Insn.callImm t.cpc)
      | none => throw "a call to nowhere"
    | _, i => pure i
  finish cntOff tmpOff i
where
  finish' (cntOff tmpOff : Int16) (i : Insn) : Except String (Array Insn) :=
    pure (#[i] ++ if p.after then countCode cntOff tmpOff (p.behind - 1) p.freeAfter else #[])
  finish (cntOff tmpOff : Int16) (i : Insn) : Except String (Array Insn) :=
    let a := if p.before then countCode cntOff tmpOff p.due p.freeBefore else #[]
    let b := if p.after then countCode cntOff tmpOff (p.behind - 1) p.freeAfter else #[]
    pure (a.push i ++ b)

structure CopyOut where
  code : Array Insn
  copy : Copy
  /-- It reads the program's data where the program has them. -/
  reads : Bool

/-- A callee on `args`, explored: the states, and the places that load from an address that is not known, at least once; they are taken to know it never. -/
structure Explored where
  c : CallSpec
  args : List AV
  E : Explorer
  tables : Std.HashMap Key Unit

def exploreCallee (P : Prog) (c : CallSpec) (args : List AV) : Except String Explored := do
  let start := startOf c args 0
  let live := liveIn P c.entry c.rets
  let behind := behindCalls P live
  -- loops that count to a known number are followed to their end, unless that makes too many ways. What it calls is followed anew for every place it is called from,
  -- so a callee with many calls inside of calls is given up
  let ways : List (Nat × Merge) := [(3000, .after 150), (20000, .apart 6)]
  let rec explored (looked : Std.HashMap Key Unit) : List (Nat × Merge) → Except String (Explorer × List (Nat × Merge))
    | [] => throw "a callee that cannot be followed"
    | w :: ws => match explore P c start w.1 w.2 live behind looked with
      | .ok E => .ok (E, w :: ws)
      | .error e => if ws.isEmpty then .error e else explored looked ws
  let unknown (E : Explorer) (m : Std.HashMap Key Unit) : Std.HashMap Key Unit := E.mets.foldl (init := m) fun m x => match (P.p.insns[x.st.pc]!).getD .exit with
    | .ldx _ _ r off => if !x.trap && (x.st.addr r off).isNone then m.insert x.st.key () else m
    | _ => m
  let rec settle (n : Nat) (ways : List (Nat × Merge)) (looked : Std.HashMap Key Unit) : Except String (Explorer × Std.HashMap Key Unit) := do
    let (E, ways) ← explored looked ways
    let now := unknown E looked
    match n with
    | 0 => return (E, now)
    | n + 1 => if now.size = looked.size then return (E, now) else settle n ways now
  let (E, tables) ← settle 6 ways {}
  return { c, args, E, tables }

/-- Shift a copy written at slot 0 to slot `delta`. -/
def relocateCopy (code : Array Insn) (K : Copy) (delta : Nat) : Array Insn × Copy :=
  let code' := code.map fun
    | .callImm t => .callImm (t + delta)
    | i => i
  let nodes' := K.nodes.map fun nd =>
    { nd with st := { nd.st with cpc := nd.st.cpc + delta, frames := nd.st.frames.map fun f => { f with cret := f.cret + delta } } }
  (code', { K with pc := K.pc + delta, nodes := nodes' })

/-- The copy of an explored callee at slot 0, aligning its frame to `c.r10` and placing its counter in `[-4096, 0)` where free. -/
def copyOf (P : Prog) (x : Explored) (cNest low : Nat) : Except String CopyOut := do
  let { c, args, E, tables } := x
  let some k0 := E.mets[0]?.map (·.st.key) | throw "nothing"
  let baseFp := low + 4096
  let knest :=
    if baseFp ≤ c.r10.toNat && (c.r10.toNat - baseFp) % 4096 == 0 then
      let d := (c.r10.toNat - baseFp) / 4096
      if cNest + d ≤ 36 && baseFp + 4096 * d ≤ stackAt + 172032 then d else 0
    else 0
  let fp0 := baseFp + 4096 * knest
  -- the places, one behind the other as in the program
  let keys := (E.at'.toList.map (·.1)).toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let insnAt (k : Key) : Insn := (P.p.insns[k.2.2]!).getD .exit
  let mut busy : Array (Nat × Nat) := (cellsOf c).foldl (fun a p => a.push (p.1.toNat, p.2.bytes.toNat)) #[]
  for m in E.mets do
    if !m.trap then
      match insnAt m.st.key with
      | .stx w d _ off | .stImm w d off _ =>
        if let some va := m.st.addr d off then busy := busy.push (va.toNat, w.bytes.toNat)
      | _ => pure ()
  let freeAt (a : Nat) : Bool :=
    low ≤ a && a + 16 ≤ stackAt + 262144 && busy.all fun (b, n) => a + 16 ≤ b || b + n ≤ a
  let cands := (List.range 256).map (fun j => fp0 - 4096 + 16 * j) ++
    (List.range 1024).map (fun j => fp0 + 16 * j) ++
    (List.range (knest * 256)).map (fun j => low + 16 * j)
  let some cnt := cands.find? freeAt | throw "no room for the counter"
  let tmp := cnt + 8
  let initOff ← off16 cnt fp0
  let trapAt : Std.HashMap Key Unit := E.mets.foldl (fun m x => if x.trap then m.insert x.st.key () else m) {}
  let edges : Std.HashMap Key (List Key) := E.mets.foldl (init := {}) fun m x =>
    x.next.foldl (fun m j => let k := E.mets[j]!.st.key; let l := m.getD x.st.key []; if l.contains k then m else m.insert x.st.key (k :: l)) m
  -- places reached by a jump, a call or a return
  let leaders : Std.HashMap Key Unit := edges.fold (init := {}) fun m k l => if isLeave (insnAt k) then l.foldl (fun m j => m.insert j ()) m else m
  if leaders.contains k0 then throw "a callee that comes back to its first instruction"
  -- loads that find the stack, at least once
  let stack : Std.HashMap Key Unit := E.mets.foldl (init := {}) fun m x => match insnAt x.st.key with
    | .ldx _ _ r off => if !x.trap && (x.st.addr r off).any (· ≥ 0x200000000) then m.insert x.st.key () else m
    | _ => m
  -- the constant a load of read-only data gives, when it is always the same
  let data : Std.HashMap Key (Option UInt64) ← E.mets.foldlM (init := {}) fun m x => match insnAt x.st.key with
    | .ldx w _ r off => match x.st.addr r off with
      | some va => if x.trap || va ≥ 0x200000000 || tables.contains x.st.key then pure m else match m[x.st.key]? with
        | none => pure (m.insert x.st.key (if stack.contains x.st.key then none else roWord P va w))
        -- data at an address that changes is loaded where it is
        | some v => if v = roWord P va w then pure m else pure (m.insert x.st.key none)
      | none => pure m
    | _ => pure m
  let reads := data.fold (fun b _ v => b || v.isNone) (!tables.isEmpty)
  let keyId : Std.HashMap Key Nat := (Array.range keys.size).foldl (fun m i => m.insert keys[i]! i) {}
  let live := liveness P c.rets keys keyId edges
  let liveAt (k : Key) : UInt16 := match keyId[k]? with | some i => live[i]! | none => 0
  let mut pieces : Array Piece := #[]
  let mut num : Std.HashMap Key Nat := {}
  let mut dues : Std.HashMap Key Nat := ({} : Std.HashMap Key Nat).insert k0 0
  let head : Array Insn := ((Array.range knest).flatMap fun j => #[Insn.callImm (2 * j + 2), .exit]).push (.stImm .b8 10 initOff 1)
  let mut pc := 2 * knest + 1
  for idx in [:keys.size] do
    let k := keys[idx]!
    let trap := trapAt.contains k
    let i := insnAt k
    let due := if k == k0 then 0 else if leaders.contains k then 1 else dues.getD k 1
    let next := edges.getD k []
    let afterMask : UInt16 := next.foldl (fun (s : UInt16) j => s ||| liveAt j) 0
    let table : Option (Nat × Bool) ← match tables.contains k, i with
      | true, .ldx _ d r _ => pure (some (if d ≠ r then (d.toNat, false) else match free16 (afterMask ||| ((1 : UInt16) <<< r.toNat.toUInt16)) with
        | some t => (t, false)
        | none => (if r = 0 then 1 else 0, true)))
      | _, _ => pure none
    let p : Piece := { key := k, insn := i, table, due, before := !trap && isLeave i && due > 0, after := false, freeBefore := free16 live[idx]!, trap, data := if table.isSome then none else data.getD k none
                       freeAfter := free16 afterMask, cpc := pc }
    -- a place that jumps lead to has one instruction due
    let p := { p with after := !isLeave i && !trap && p.behind > 1 && next.any leaders.contains }
    for n in next do if !leaders.contains n then dues := dues.insert n p.behind
    num := num.insert k pieces.size
    pieces := pieces.push p
    pc := pc + p.size
  let L : Lay := { P, fp0, cnt, tmp, pieces, num, trapPc := pc }
  let mut code : Array Insn := head
  for p in pieces do code := code ++ (← L.code p)
  code := code ++ #[.alu64Imm .mov 0 0, .alu64Reg .div 0 0]
  -- the states: one where a place is reached, one behind the counting before, one per way behind the counting after
  let pieceOf (m : Met) : Piece := (L.at' m.st.key).getD default
  let width (m : Met) : Nat := let p := pieceOf m; if p.trap then 1 else 1 + (if p.before then 1 else 0) + (if p.after then m.next.length else 0)
  let first : Array Nat := (E.mets.foldl (fun (a, n) m => (a.push n, n + width m)) ((#[] : Array Nat), 0)).1
  let hasBit (m : UInt16) (r : Nat) : Bool := (m &&& ((1 : UInt16) <<< r.toUInt16)) != 0
  let mask (k : Key) (a : ASt) : ASt := let l := liveAt k; { a with regs := (Array.range 10).map fun i => if hasBit l i then a.regs.getD i .unset else .unset }
  let framed (a : ASt) : ASt := { a with frames := (List.range a.frames.length).map fun i =>
    let f := a.frames[i]!
    let l := liveAt (a.frames.length - 1 - i, f.fp, f.ret)
    let keep (r : Nat) (v : AV) : AV := if hasBit l r then v else .unset
    { f with r6 := keep 6 f.r6, r7 := keep 7 f.r7, r8 := keep 8 f.r8, r9 := keep 9 f.r9, cret := ((L.at' (a.frames.length - 1 - i, f.fp, f.ret - 1)).map Piece.end').getD 0 } }
  let mut nodes : Array Node := #[]
  for m in E.mets do
    let p := pieceOf m
    let st := framed (mask p.key m.st)
    if p.trap then nodes := nodes.push { st := { st with cpc := p.cpc, due := p.due }, kind := .trap, next := [] }
    else
      let how := match p.table with | some (t, aside) => Kind.table t.toUInt8 aside | none => .run
      let mut run := { st with cpc := p.body, due := p.due }
      if p.before then
        nodes := nodes.push { st := { st with cpc := p.cpc, due := p.due }, kind := .count (p.freeBefore.getD 1).toUInt8 p.freeBefore.isNone 0, next := [nodes.size + 1] }
        run := { run with due := 0 }
        if let some r := p.freeBefore then run := run.set r.toUInt8 .unset
      if p.after then
        nodes := nodes.push { st := run, kind := how, next := (List.range m.next.length).map (nodes.size + 1 + ·) }
        for j in m.next do
          let b := E.mets[j]!.st
          nodes := nodes.push { st := { framed (mask b.key b) with cpc := p.end', due := p.behind }, kind := .count (p.freeAfter.getD 1).toUInt8 p.freeAfter.isNone 1, next := [first[j]!] }
      else nodes := nodes.push { st := run, kind := how, next := m.next.map (first[·]!) }
  return { code, copy := { c, args, pc := 0, nest := knest, cnt, tmp, nodes }, reads }

end Trjitt.Decompile.TapeCode
