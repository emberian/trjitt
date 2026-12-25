-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeDag

/-!
# A callee's copy in the code of a path

A path re-runs some functions of a program on its own values (`FissionCert.replay`). The code of a path has a copy of such a function:
the same instructions on the same registers and the same stack addresses, but for how its own frame is reached, with instructions
between them that count (`Kind.count`). `calleeOk` follows both together from abstract state to abstract state (`ASt`): a register is a
known word, the same word in both, or one that nobody may read. Where the re-run would stop, the copy has to have a `trap`. Every
state that can follow has to be one of the list, so the list is an invariant; who made it is not trusted.
`TapeCalleeSound.lean`: when the copy returns, the re-run ends with the same results after as many instructions as were counted.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- What is known of a register, or of a word in the callee's own frames. -/
inductive AV where
  | unset
  | any
  | k (c : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- `b` says no more than `a`. -/
def AV.le : AV → AV → Bool
  | _, .unset => true
  | .unset, _ => false
  | _, .any => true
  | .any, .k _ => false
  | .k x, .k y => x == y

def AV.op (f : UInt64 → UInt64 → Option UInt64) : AV → AV → Option AV
  | .k x, .k y => (f x y).map .k
  | .unset, _ | _, .unset => none
  | _, _ => some .any

structure AFrame where
  r6 : AV
  r7 : AV
  r8 : AV
  r9 : AV
  fp : UInt64
  ret : Nat
  cret : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Both runs: `pc` in the program, `cpc` in the copy; the innermost frame first. `own`: words stored in the callee's own frames.
`outs`: results stored for certain. `due`: instructions not counted yet. -/
structure ASt where
  pc : Nat
  cpc : Nat
  regs : Array AV
  fp : UInt64
  frames : List AFrame := []
  own : List (Nat × MemWidth × AV) := []
  outs : List Nat := []
  due : Nat := 0
  deriving Repr, Inhabited

/-- Where things are: the program, the code with the copy in it, the callee, the copy's `r10` in the outermost frame, and the
addresses of the counter and of a spare word, which lie below `low`: nothing there but these two is the copy's to write. -/
structure Site where
  P : Prog
  Q : VerifiedProgram
  c : CallSpec
  fp0 : Nat
  low : Nat
  cnt : Nat
  tmp : Nat
  /-- The program's read-only data is mapped where the program has it. -/
  mapped : Bool := false

def Site.cfp (X : Site) (n : Nat) : UInt64 := (X.fp0 + 4096 * n).toUInt64

/-- `[a, a + n)` touches neither `cnt` nor `tmp`. -/
def Site.scratchApart (X : Site) (a n : Nat) : Bool :=
  decide ((a + n ≤ X.cnt ∨ X.cnt + 8 ≤ a) ∧ (a + n ≤ X.tmp ∨ X.tmp + 8 ≤ a))

def trunc (w : MemWidth) (v : UInt64) : UInt64 := readM (fun j => byteOf v j) 0 w
def AV.trunc (w : MemWidth) : AV → AV
  | .k x => .k (TapeCode.trunc w x)
  | v => v

/-! ## Memory -/

def ownGet (own : List (Nat × MemWidth × AV)) (a : Nat) (w : MemWidth) : Option AV :=
  match own.find? fun e => decide (e.1 = a) && decide (e.2.1 = w) with
  | some e => some e.2.2
  | none => if (List.range w.bytes.toNat).all fun j => own.any fun e => decide (e.1 ≤ a + j) && decide (a + j < e.1 + e.2.1.bytes.toNat) then some .any else none

def ownIns (p : Nat × MemWidth × AV) : List (Nat × MemWidth × AV) → List (Nat × MemWidth × AV)
  | [] => [p]
  | e :: l => if p.1 ≤ e.1 then p :: e :: l else e :: ownIns p l

def ownCut (a n : Nat) (own : List (Nat × MemWidth × AV)) : List (Nat × MemWidth × AV) :=
  own.flatMap fun e =>
    if e.1 + e.2.1.bytes.toNat ≤ a ∨ a + n ≤ e.1 then [e]
    else ((List.range e.2.1.bytes.toNat).filter fun j => decide (e.1 + j < a) || decide (a + n ≤ e.1 + j)).map fun j => (e.1 + j, .b1, .any)

/-- A store: what it overwrites in part is known by bytes from then on, kept in address order. -/
def ownSet (own : List (Nat × MemWidth × AV)) (a : Nat) (w : MemWidth) (v : AV) : List (Nat × MemWidth × AV) :=
  ownIns (a, w, v.trunc w) (ownCut a w.bytes.toNat own)

def inCells (c : CallSpec) : Array (UInt64 × MemWidth) := c.ins.map fun q => (q.1, q.2.1)

/-- A cell of the caller's that has a value: it went in, or was stored for certain. -/
def cellKnown (X : Site) (outs : List Nat) (va : UInt64) (w : MemWidth) : Bool :=
  (cellIdx (inCells X.c) va w).isSome || match cellIdx X.c.outs va w with | some i => outs.contains i | none => false

def aload (X : Site) (a : ASt) (va : UInt64) (w : MemWidth) : Option AV :=
  match ownPlace X.P X.c va w with
  | none => none
  | some true => ownGet a.own va.toNat w
  | some false =>
    if 0x200000000 ≤ va ∧ cellKnown X a.outs va w = true then some .any else none

/-- A word of the program's read-only data. -/
def roWord (P : Prog) (va : UInt64) (w : MemWidth) : Option UInt64 :=
  let base := if P.p.version = .v3 then 0 else P.roVaddr
  if va < 0x200000000 ∧ base ≤ va ∧ (va - base).toNat + w.bytes.toNat ≤ P.ro.size then some (readInput P.ro w (va - base).toNat) else none

/-- A load from the stack or, where that is mapped, from the program's data. -/
def aloadAny (X : Site) (a : ASt) (va : UInt64) (w : MemWidth) : Option AV :=
  match aload X a va w with
  | some v => some v
  | none => if X.mapped = true ∧ ownPlace X.P X.c va w = some false then (roWord X.P va w).map .k else none

def astore (X : Site) (a : ASt) (va : UInt64) (w : MemWidth) (v : AV) : Option ASt :=
  if v = .unset then none else
  match ownPlace X.P X.c va w with
  | none => none
  | some true => if X.scratchApart va.toNat w.bytes.toNat then some { a with own := ownSet a.own va.toNat w v } else none
  | some false => (cellIdx X.c.outs va w).map fun i => { a with outs := i :: a.outs }

/-! ## One instruction -/

def ASt.av (a : ASt) (r : Reg) : AV := a.regs.getD r.toNat .unset
def ASt.set (a : ASt) (r : Reg) (v : AV) : ASt := { a with regs := a.regs.setIfInBounds r.toNat v }
def ASt.to (a : ASt) (pc cpc : Nat) : ASt := { a with pc := pc, cpc := cpc, due := a.due + 1 }

/-- The address `[r + off]` in the program. -/
def ASt.addr (a : ASt) (r : Reg) (off : Int16) : Option UInt64 :=
  if r = 10 then some (a.fp + offU off) else if r.toNat < 10 then match a.av r with | .k x => some (x + offU off) | _ => none else none
/-- ... and in the copy. -/
def Site.addr (X : Site) (a : ASt) (r : Reg) (off : Int16) : Option UInt64 :=
  if r = 10 then some (X.cfp a.frames.length + offU off) else if r.toNat < 10 then match a.av r with | .k x => some (x + offU off) | _ => none else none

/-- `mov64 r0, 0; div64 r0, r0`: a run that comes here does not end well. -/
def isTrap (Q : VerifiedProgram) (pc : Nat) : Bool :=
  decide (Q.insns[pc]! = some (.alu64Imm .mov 0 0)) && decide (Q.insns[pc + 1]! = some (.alu64Reg .div 0 0))

/-- A register set to `v`, if that is anything. -/
def ASt.put (a : ASt) (d : Reg) (v : Option AV) (n m : Nat) : Option (List ASt) :=
  if d.toNat < 10 then v.map fun v => [(a.set d v).to (a.pc + n) (a.cpc + m)] else none

/-- A branch: `b` when it is known which way it goes. `cut`: the re-run stops when it is taken. -/
def branch (Q : VerifiedProgram) (a : ASt) (b : Option Bool) (cut : Bool) (off off' : Int16) : Option (List ASt) :=
  let t := jumpTargetPc a.cpc off'
  let fall := if b = some true then [] else [a.to (a.pc + 1) (a.cpc + 1)]
  if cut then if isTrap Q t then some fall else none
  else some (if b = some false then fall else a.to (jumpTargetPc a.pc off) t :: fall)

def known2 (f : UInt64 → UInt64 → Bool) : AV → AV → Option (Option Bool)
  | .unset, _ | _, .unset => none
  | .k x, .k y => some (some (f x y))
  | _, _ => some none

/-- One instruction of the program `i` and of the copy `q`. `none`: they do not do the same, or something is not known that has to be. -/
def astep (X : Site) (a : ASt) (i q : Insn) : Option (List ASt) :=
  match i, q with
  | .alu64Imm op d m, .alu64Imm op' d' m' =>
    if op = op' ∧ d = d' ∧ m = m' then
      a.put d (if op = .mov then some (.k (sext32To64 m)) else AV.op (evalAlu64 .v0 op true) (a.av d) (.k (sext32To64 m))) 1 1 else none
  | .alu32Imm op d m, .alu32Imm op' d' m' =>
    if op = op' ∧ d = d' ∧ m = m' then
      a.put d (if op = .mov then (evalAlu32 .v0 .mov true 0 (sext32To64 m)).map .k else AV.op (evalAlu32 .v0 op true) (a.av d) (.k (sext32To64 m))) 1 1 else none
  | .alu64Reg op d r, .alu64Reg op' d' r' =>
    if op = op' ∧ d = d' ∧ r = r' ∧ r.toNat < 10 then
      a.put d (if op = .mov then (if a.av r = .unset then none else some (a.av r)) else AV.op (evalAlu64 .v0 op false) (a.av d) (a.av r)) 1 1 else none
  | .alu32Reg op d r, .alu32Reg op' d' r' =>
    if op = op' ∧ d = d' ∧ r = r' ∧ r.toNat < 10 then
      a.put d (if op = .mov then AV.op (evalAlu32 .v0 .mov false) (.k 0) (a.av r) else AV.op (evalAlu32 .v0 op false) (a.av d) (a.av r)) 1 1 else none
  | .alu64Reg op d r, .lddw d' v => if op = .mov ∧ r = 10 ∧ d = d' ∧ v = a.fp then a.put d (some (.k v)) 1 2 else none
  | .endian k d, .endian k' d' => if k = k' ∧ d = d' then a.put d (AV.op (fun x _ => some (evalEndian k x)) (a.av d) (.k 0)) 1 1 else none
  | .lddw d v, .lddw d' v' => if d = d' ∧ v = v' then a.put d (some (.k v)) 2 2 else none
  | .ldx w d r off, .ldx w' d' r' off' =>
    match a.addr r off with
    | some va => if w = w' ∧ d = d' ∧ X.addr a r' off' = some va then a.put d (aloadAny X a va w) 1 1 else none
    | none => none
  | .ldx w d r off, .lddw d' v =>
    match a.addr r off with
    | some va => if d = d' ∧ ownPlace X.P X.c va w = some false ∧ roWord X.P va w = some v then a.put d (some (.k v)) 1 2 else none
    | none => none
  | .stx w d r off, .stx w' d' r' off' =>
    match a.addr d off with
    | some va => if w = w' ∧ r = r' ∧ r.toNat < 10 ∧ X.addr a d' off' = some va then (astore X a va w (a.av r)).map fun b => [b.to (a.pc + 1) (a.cpc + 1)] else none
    | none => none
  | .stImm w d off m, .stImm w' d' off' m' =>
    match a.addr d off with
    | some va => if w = w' ∧ m = m' ∧ X.addr a d' off' = some va then (astore X a va w (.k (sext32To64 m))).map fun b => [b.to (a.pc + 1) (a.cpc + 1)] else none
    | none => none
  | .ja off, .ja off' => some [a.to (jumpTargetPc a.pc off) (jumpTargetPc a.cpc off')]
  | .jcc64Imm c d off m, .jcc64Imm c' d' off' m' =>
    if c = c' ∧ d = d' ∧ m = m' ∧ d.toNat < 10 then
      (known2 (evalJcc64 c) (a.av d) (.k (sext32To64 m))).bind fun b => branch X.Q a b (skipsDivision X.P.p a.pc c d off m) off off' else none
  | .jcc64Reg c d r off, .jcc64Reg c' d' r' off' =>
    if c = c' ∧ d = d' ∧ r = r' ∧ d.toNat < 10 ∧ r.toNat < 10 then (known2 (evalJcc64 c) (a.av d) (a.av r)).bind fun b => branch X.Q a b false off off' else none
  | .jcc32Imm c d off m, .jcc32Imm c' d' off' m' =>
    if c = c' ∧ d = d' ∧ m = m' ∧ d.toNat < 10 then (known2 (evalJcc32 c) (a.av d) (.k (sext32To64 m))).bind fun b => branch X.Q a b false off off' else none
  | .jcc32Reg c d r off, .jcc32Reg c' d' r' off' =>
    if c = c' ∧ d = d' ∧ r = r' ∧ d.toNat < 10 ∧ r.toNat < 10 then (known2 (evalJcc32 c) (a.av d) (a.av r)).bind fun b => branch X.Q a b false off off' else none
  | .callImm t, .callImm t' =>
    if t < X.P.p.numSlots ∧ X.P.p.insns[t]!.isSome = true ∧ a.frames.length < 23 then
      some [{ a.to t t' with
        fp := a.fp + callFrameBump X.P.p.version X.P.p.cfg
        frames := { r6 := a.av 6, r7 := a.av 7, r8 := a.av 8, r9 := a.av 9, fp := a.fp, ret := a.pc + 1, cret := a.cpc + 1 } :: a.frames }]
    else none
  | .exit, .exit =>
    match a.frames with
    | f :: fs => some [{ (((a.set 6 f.r6).set 7 f.r7).set 8 f.r8).set 9 f.r9 with pc := f.ret, cpc := f.cret, fp := f.fp, frames := fs, due := a.due + 1 }]
    | [] => if a.due = 0 ∧ (List.range X.c.outs.size).all (a.outs.contains ·) = true then some [] else none
  | _, _ => none

/-! ## The list of states -/

inductive Kind where
  | run
  | trap
  /-- `cnt += due - left`, in register `r`: one that holds nothing (`false`), or one that is put aside for it (`true`). -/
  | count (r : Reg) (aside : Bool) (left : Nat)
  /-- A load of the program's data at an address that is not known: register `t`, which holds nothing (`false`) or is put aside (`true`), is used to see that it is one of the data. -/
  | table (t : Reg) (aside : Bool)
  deriving DecidableEq, Repr, Inhabited

structure Node where
  st : ASt
  kind : Kind
  next : List Nat
  deriving Repr, Inhabited

/-- `[r10 + off]` is the address `va`, in the copy at depth `n`. -/
def Site.at' (X : Site) (n : Nat) (off : Int16) (va : Nat) : Bool := decide (X.cfp n + offU off = va.toUInt64)

/-- `cnt += n` lies at `pc`. -/
def countsAt (X : Site) (n pc : Nat) (r : Reg) (due : Nat) : Bool :=
  match X.Q.insns[pc]!, X.Q.insns[pc + 1]!, X.Q.insns[pc + 2]! with
  | some (.ldx .b8 a 10 o1), some (.alu64Imm .add b m), some (.stx .b8 10 c o2) =>
    decide (a = r ∧ b = r ∧ c = r) && X.at' n o1 X.cnt && X.at' n o2 X.cnt && decide (sext32To64 m = due.toUInt64)
  | _, _, _ => false

/-- The first address of the program's data, and the first behind it. -/
def Site.dataLo (X : Site) : Nat := (if X.P.p.version = .v3 then (0 : UInt64) else X.P.roVaddr).toNat
def Site.dataHi (X : Site) : Nat := X.dataLo + X.P.ro.size

/-- `if r / 2^32 ≠ h or r % 2^32 is not in [lo, hi] goto a trap` lies at `pc`, and `w` bytes at any `[r + off]` that comes through are of the data. -/
def looksAt (X : Site) (pc : Nat) (t : Reg) (w : MemWidth) (r : Reg) (off : Int16) : Bool :=
  match X.Q.insns[pc]!, X.Q.insns[pc + 1]!, X.Q.insns[pc + 2]!, X.Q.insns[pc + 3]!, X.Q.insns[pc + 4]!, X.Q.insns[pc + 5]! with
  | some (.alu64Reg .mov t1 r1), some (.alu64Imm .rsh t2 32), some (.jcc64Imm .ne t3 o1 h), some (.alu32Reg .mov t4 r2), some (.jcc64Imm .lt t5 o2 lo), some (.jcc64Imm .gt t6 o3 hi) =>
    let H : Nat := (sext32To64 h).toNat * 2 ^ 32
    decide (t1 = t ∧ t2 = t ∧ t3 = t ∧ t4 = t ∧ t5 = t ∧ t6 = t ∧ r1 = r ∧ r2 = r) &&
      isTrap X.Q (jumpTargetPc (pc + 2) o1) && isTrap X.Q (jumpTargetPc (pc + 4) o2) && isTrap X.Q (jumpTargetPc (pc + 5) o3) &&
      decide ((X.dataLo : Int) ≤ ((H + (sext32To64 lo).toNat : Nat) : Int) + off.toInt ∧ ((H + (sext32To64 hi).toNat : Nat) : Int) + off.toInt + w.bytes.toNat ≤ X.dataHi ∧ X.dataHi ≤ 0x200000000)
  | _, _, _, _, _, _ => false

def Node.succ (X : Site) (nd : Node) : Option (List ASt) :=
  let a := nd.st
  match nd.kind with
  | .trap => if isTrap X.Q a.cpc then some [] else none
  | .run => match X.P.p.insns[a.pc]!, X.Q.insns[a.cpc]! with
    | some i, some q => if a.pc < X.P.p.numSlots then astep X a i q else none
    | _, _ => none
  | .table t false => match X.P.p.insns[a.pc]! with
    | some (.ldx w d r off) =>
      if X.mapped = true ∧ a.pc < X.P.p.numSlots ∧ t ≠ r ∧ t.toNat < 10 ∧ r.toNat < 10 ∧ a.av r ≠ .unset ∧ looksAt X a.cpc t w r off = true ∧ X.Q.insns[a.cpc + 6]! = some (.ldx w d r off) then
        (a.set t .unset).put d (some .any) 1 7 else none
    | _ => none
  | .table t true => match X.P.p.insns[a.pc]!, X.Q.insns[a.cpc]!, X.Q.insns[a.cpc + 7]! with
    | some (.ldx w d r off), some (.stx .b8 10 b o1), some (.ldx .b8 c 10 o2) =>
      if X.mapped = true ∧ a.pc < X.P.p.numSlots ∧ t ≠ r ∧ t.toNat < 10 ∧ r.toNat < 10 ∧ a.av r ≠ .unset ∧ b = t ∧ c = t ∧ X.at' a.frames.length o1 X.tmp ∧ X.at' a.frames.length o2 X.tmp ∧
          looksAt X (a.cpc + 1) t w r off = true ∧ X.Q.insns[a.cpc + 8]! = some (.ldx w d r off) then a.put d (some .any) 1 9 else none
    | _, _, _ => none
  | .count r false left =>
    if r.toNat < 10 ∧ left ≤ a.due ∧ countsAt X a.frames.length a.cpc r (a.due - left) then some [{ a.set r .unset with cpc := a.cpc + 3, due := left }] else none
  | .count r true left =>
    match X.Q.insns[a.cpc]!, X.Q.insns[a.cpc + 4]! with
    | some (.stx .b8 10 b o1), some (.ldx .b8 c 10 o2) =>
      if r.toNat < 10 ∧ b = r ∧ c = r ∧ X.at' a.frames.length o1 X.tmp ∧ X.at' a.frames.length o2 X.tmp ∧ left ≤ a.due ∧ countsAt X a.frames.length (a.cpc + 1) r (a.due - left) then
        some [{ a with cpc := a.cpc + 5, due := left }] else none
    | _, _ => none

def AFrame.le (f g : AFrame) : Bool :=
  f.r6.le g.r6 && f.r7.le g.r7 && f.r8.le g.r8 && f.r9.le g.r9 && decide (f.fp = g.fp ∧ f.ret = g.ret ∧ f.cret = g.cret)

def framesLe : List AFrame → List AFrame → Bool
  | [], [] => true
  | f :: fs, g :: gs => f.le g && framesLe fs gs
  | _, _ => false

def ownSorted : List (Nat × MemWidth × AV) → Bool
  | [] | [_] => true
  | e :: g :: l => decide (e.1 ≤ g.1) && ownSorted (g :: l)

def ownCellLe (a : List (Nat × MemWidth × AV)) (q : Nat × MemWidth × AV) : Bool :=
  match ownGet a q.1 q.2.1 with | some v => v.le q.2.2 | none => false

def ownLeGo : List (Nat × MemWidth × AV) → List (Nat × MemWidth × AV) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | e :: as, g :: bs =>
    if e.1 + e.2.1.bytes.toNat ≤ g.1 then ownLeGo as (g :: bs)
    else (if e.1 = g.1 && e.2.1 = g.2.1 then e.2.2.le g.2.2 else ownCellLe (e :: as) g) && ownLeGo (e :: as) bs

def ownLe (a b : List (Nat × MemWidth × AV)) : Bool :=
  if ownSorted b then ownLeGo a b else b.all (ownCellLe a)

/-- `b` says no more than `a`. -/
def ASt.le (a b : ASt) : Bool :=
  decide (a.pc = b.pc ∧ a.cpc = b.cpc ∧ a.fp = b.fp ∧ a.due = b.due) && (List.range 10).all (fun i => (a.regs.getD i .unset).le (b.regs.getD i .unset)) && decide (b.regs.size = 10) &&
    framesLe a.frames b.frames && ownLe a.own b.own && b.outs.all (a.outs.contains ·)

def follow (nodes : Array Node) : List ASt → List Nat → Bool
  | [], [] => true
  | a :: l, j :: js => decide (j < nodes.size) && a.le nodes[j]!.st && follow nodes l js
  | _, _ => false

def nodeOk (X : Site) (nodes : Array Node) (nd : Node) : Bool :=
  decide (nd.st.regs.size = 10) && match nd.succ X with
    | some l => follow nodes l nd.next
    | none => false

def cellsOf (c : CallSpec) : List (UInt64 × MemWidth) := (inCells c).toList ++ c.outs.toList

/-- The callee's cells lie between the frame of the path's code and the callee's own frames, and two of them are one or apart. -/
def Site.ok (X : Site) : Bool :=
  decide (X.P.p.version ≠ .v2 ∧ X.Q.version = .v0 ∧ X.Q.cfg.enableStackFrameGaps = false ∧ X.Q.cfg.stackFrameSize = 4096 ∧ X.c.derive = none) &&
  decide (stackAt' + 4096 ≤ X.low ∧ X.low ≤ X.fp0 ∧ X.fp0 ≤ stackAt' + 172032 ∧ X.low ≤ X.cnt ∧ X.cnt + 8 ≤ stackAt' + 262144 ∧ X.low ≤ X.tmp ∧ X.tmp + 8 ≤ stackAt' + 262144 ∧ (X.cnt + 8 ≤ X.tmp ∨ X.tmp + 8 ≤ X.cnt)) &&
  decide (X.low ≤ X.c.ownLo.toNat ∧ X.c.ownLo.toNat + 65536 ≤ stackAt' + 262144) &&
  (cellsOf X.c).all (fun p => decide (X.low ≤ p.1.toNat ∧ p.1.toNat + p.2.bytes.toNat ≤ X.c.ownLo.toNat) &&
    X.scratchApart p.1.toNat p.2.bytes.toNat &&
    (cellsOf X.c).all fun q => decide (p = q ∨ p.1.toNat + p.2.bytes.toNat ≤ q.1.toNat ∨ q.1.toNat + q.2.bytes.toNat ≤ p.1.toNat)) &&
  (List.range X.c.outs.size).all fun i => decide (cellIdx X.c.outs X.c.outs[i]!.1 X.c.outs[i]!.2 = some i)
where stackAt' : Nat := 0x200000000

/-- What the path's code says of the registers it calls with. -/
def startOf (c : CallSpec) (args : List AV) (cpc : Nat) : ASt :=
  { pc := c.entry, cpc := cpc, fp := c.r10
    regs := #[.unset, args.getD 0 .unset, args.getD 1 .unset, args.getD 2 .unset, args.getD 3 .unset, args.getD 4 .unset, .unset, .unset, .unset, .unset] }

/-- **The check of a copy** that is entered at `cpc` with the registers `args`: the first node is the start. -/
def calleeOk (X : Site) (args : List AV) (cpc : Nat) (nodes : Array Node) : Bool :=
  X.ok && decide (args.length = 5 ∧ 0 < nodes.size) && (startOf X.c args cpc).le nodes[0]!.st && nodes.all (nodeOk X nodes)

/-- The copy leaves in register `r` what the re-run does. A function that gives nothing there may leave anything. -/
def gives (X : Site) (nodes : Array Node) (r : Reg) : Bool :=
  nodes.all fun nd => !(nd.st.frames.isEmpty && decide (X.P.p.insns[nd.st.pc]! = some .exit) && decide (nd.st.av r = .unset))

end Trjitt.Decompile.TapeCode
