-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDiv64Core
import Trjitt.Backend.X64FundedWideMath

/-!
# Host code for a double word divided by a word

This code lies in front of the stub of `X64FundedDiv64Core` and takes the calls whose dividend has an upper word.
It computes the guest's own estimate `q` with one DIV and the product `q d` with one MUL, and it tells by two
comparisons which of four leaves the guest takes. What the leaf leaves behind comes from the walk; the code for it is proposed by `propose` and
checked against the walk, as for the other two cases. Any other call goes on to the old stub with only RAX and RDX changed.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64.Wide
open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile.Udiv128
open Trjitt.Emit.X64Encoder Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64FundedDiv64 hiding half
open Trjitt.Backend.X64FundedMulti3.Native (guardJcc)

/-- The state at entry when the divisor has one word. -/
def start (byReg : Bool) (f : Nat) : Cur where
  pc := f
  regs :=
    { r0 := .var 10
      r1 := if byReg then n0 else OUT
      r2 := if byReg then n1 else n0
      r3 := if byReg then d0 else n1
      r4 := if byReg then .k 0 else d0
      r5 := if byReg then .var 11 else .k 0
      r6 := .var 6, r7 := .var 7, r8 := .var 8, r9 := .var 9, r10 := FP }
  cells := []
  inner := []
  names := names

/-- What the registers hold once the leaf is known. -/
def host (byReg c : Bool) : Host where
  a := P
  c := q
  d := PH c
  b := .add 1 FP (.k 0xFFFFFFFFFFFFF000)
  di := if byReg then n0 else OUT
  si := if byReg then n1 else n0
  r8 := if byReg then d0 else n1
  r9 := if byReg then low else d0
  r10 := if byReg then .var 11 else low

/-- What the host computes for a value of the walk. -/
def plain (equal c : Bool) (t : T) : T :=
  match t with
  | .k _ => t
  | .var 20 => X
  | .var 21 => mkShr [] d0 s
  | t => if t = top equal c then .k 0 else t

/-- The code leaves what the walk says: registers and words, in their order, up to `plain`. -/
def check (F : Facts) (h0 : Host) (l : T → T) (ops : List Op) (e : Cur) : Bool :=
  match symAll F h0 [] ops with
  | none => false
  | some (h, w) => decide (w = e.cells.map fun x => (x.1, l x.2)) &&
    decide (h rbx = l (e.regs 0)) && decide (h rdi = l (e.regs 1)) && decide (h rsi = l (e.regs 2)) &&
    decide (h r8 = l (e.regs 3)) && decide (h r9 = l (e.regs 4)) && decide (h r10 = l (e.regs 5))

/-! ## A proposal

Nothing is proved of it. It works on names of values, not on terms. -/
namespace Plan

inductive V where
  | k (c : UInt64)
  /-- The callee's `r10`, plus a constant. -/
  | fp (c : UInt64)
  | n0 | n1 | d | q | P | PH | X | Y | rem | zd | s | ns | t1 | t2 | junk
  deriving BEq, Repr

def nameOf (l : T → T) (c : Bool) (t : T) : Option V :=
  match t with
  | .k v => some (.k v)
  | .var 0 => some (.fp 0)
  | .add 1 (.var 0) (.k v) => some (.fp v)
  | .var 2 => some .n0
  | .var 3 => some .n1
  | .var 4 => some .d
  | .var 20 => some .X
  | .var 21 => some .Y
  | .var 22 => some .q
  | t => match l t with
    | .k v => some (.k v)
    | t => if t = Wide.P then some .P else if t = Wide.PH c then some .PH
      else if t = mkSub Wide.n0 Wide.P then some .rem else if t = .add 1 Wide.zd (.k 64) then some .zd else none

def all : List X64Reg := [rax, rdx, rbx, rdi, rsi, r8, r9, r10, rcx]

/-- The registers, by number. -/
abbrev File := Array V

def File.at (f : File) (r : X64Reg) : V := f.getD r.val .junk

structure St where
  file : File
  ops : List Op := []

abbrev M := StateT St Option

def V.isFp : V → Bool | .fp _ => true | _ => false
def V.isK : V → Bool | .k _ => true | _ => false

def holder (f : File) (v : V) : Option X64Reg := all.find? fun r => f.at r == v

/-- What the registers must keep so that `v` can still be had. -/
def needs (f : File) (v : V) : List V :=
  if v.isK then [] else if (holder f v).isSome then [v] else
  let count := if (holder f .s).isSome then [V.s] else if (holder f .ns).isSome then [V.ns] else [V.n1]
  match v with
  | .fp _ => ((all.find? fun r => (f.at r).isFp).map f.at).toList
  | .X => .n0 :: .n1 :: count
  | .Y => .d :: count
  | .zd => [.d]
  | .rem => [.n0, .P]
  | _ => []

def live (f : File) (rest : List V) (r : X64Reg) : Bool :=
  holder f (f.at r) == some r && (rest.flatMap (needs f)).contains (f.at r)

def emit (o : Op) (r : X64Reg) (v : V) : M Unit := modify fun s => ⟨s.file.setIfInBounds r.val v, o :: s.ops⟩

def free (rest : List V) (want : Option X64Reg) : M X64Reg := do
  let f := (← get).file
  let kept := rest.flatMap (needs f)
  let c := (want.toList ++ all).filter fun r => !(kept.contains (f.at r) && holder f (f.at r) == some r)
  match c.find? (fun r => !((f.at r).isK && rest.contains (f.at r))) with
  | some r => return r
  | none => match c with
    | r :: _ => return r
    | [] => failure

def find (v : V) : M X64Reg := do
  match holder (← get).file v with
  | some r => return r
  | none => failure

/-- A register with `v` that may be written on. -/
def take (rest : List V) (want : Option X64Reg) (v : V) : M X64Reg := do
  let r ← find v
  if !live (← get).file rest r then return r
  let d ← free rest want
  emit (.mov d r) d v
  return d

/-- The shift count `64 - clz n1`, or its negative, in RCX. -/
def count (rest : List V) (home : V → Option X64Reg) (v : V) : M Unit := do
  let f := (← get).file
  let now := f.at rcx
  if now == v then return
  if now == .s || now == .ns then emit (.neg rcx) rcx v; return
  if live f rest rcx then
    let d ← free rest (home now)
    if d = rcx then failure
    emit (.mov d rcx) d now
  let n ← find .n1
  emit (.clz rcx n) rcx .junk
  emit (.add rcx (-64)) rcx .ns
  if v == .s then emit (.neg rcx) rcx .s

def make (rest : List V) (home : V → Option X64Reg) (v : V) : M X64Reg := do
  let f := (← get).file
  if let some r := holder f v then return r
  let want := home v
  match v with
  | .k c => let r ← free rest want; emit (.imm r c) r v; return r
  | .fp c =>
    let some b := all.find? fun r => (f.at r).isFp | failure
    let .fp c0 := f.at b | failure
    let r ← if rest.contains (.fp c0) then do
        let r ← free (.fp c0 :: rest) want
        emit (.mov r b) r (.fp c0); pure r
      else pure b
    emit (.add r (Int32.ofInt (Int64.ofUInt64 (c - c0)).toInt)) r v; return r
  | .rem => let r ← take (.P :: rest) want .n0; let p ← find .P; emit (.alu .sub r p) r v; return r
  | .zd =>
    let r ← free (.d :: rest) want; let d ← find .d
    emit (.clz r d) r .junk; emit (.add r 64) r v; return r
  | .Y =>
    count (.d :: rest) home .s
    let r ← take (.s :: rest) want .d
    emit (.shift false r) r v; return r
  | .X =>
    count (.n0 :: .n1 :: rest) home .ns
    let a ← take (.n0 :: .ns :: rest) want .n1
    emit (.shift true a) a .t1
    count (.n0 :: .t1 :: rest) home .s
    let b ← take (.t1 :: .s :: rest) none .n0
    emit (.shift false b) b .t2
    emit (.alu .or a b) a v
    return a
  | _ => failure

def finish : Nat → List (X64Reg × V) → M Unit
  | 0, _ => failure
  | fuel + 1, goal => do
    let f := (← get).file
    let todo := goal.filter fun x => f.at x.1 != x.2
    if todo.isEmpty then return
    let vs := goal.map (·.2)
    match todo.find? fun x => !live f ((todo.filter (·.1 != x.1)).map (·.2)) x.1 with
    | some (r, v) =>
      match holder f v with
      | some x => emit (.mov r x) r v
      | none => match v with
        | .k c => emit (.imm r c) r v
        | _ => let x ← make vs (fun _ => some r) v; if x != r then emit (.mov r x) r v
      finish fuel goal
    | none =>
      let (r, _) :: _ := todo | failure
      let t ← free vs none
      emit (.mov t r) t (f.at r)
      modify fun s => { s with file := s.file.setIfInBounds r.val .junk }
      finish fuel goal

/-- `last`: the values of the registers at the end, each once. -/
def cells (goal : List (X64Reg × V)) (last : List V) : List (Cell × V) → M Unit
  | [] => return
  | (c, v) :: l => do
    let home (v : V) := (goal.find? (·.2 == v)).map (·.1)
    let f := (← get).file
    let r ← match holder f v with
      | some r => pure r
      | none => make (l.foldl (fun a x => if a.contains x.2 then a else x.2 :: a) last) home v
    modify fun s => { s with ops := .put c r :: s.ops }
    cells goal last l

def file (byReg : Bool) : File :=
  if byReg then #[.P, .q, .PH, .fp 0xFFFFFFFFFFFFF000, .junk, .junk, .n1, .n0, .d, .junk, .junk]
  else #[.P, .q, .PH, .fp 0xFFFFFFFFFFFFF000, .junk, .junk, .n0, .junk, .n1, .d, .junk]

end Plan

def propose (byReg c : Bool) (l : T → T) (e : Cur) : Option (List Op) := do
  let name := Plan.nameOf l c
  let w ← e.cells.mapM fun x => (name x.2).map (x.1, ·)
  let goal ← [(rbx, 0), (rdi, 1), (rsi, 2), (r8, 3), (r9, 4), (r10, 5)].mapM fun (x : X64Reg × Nat) => (name (e.regs x.2)).map (x.1, ·)
  let s ← ((do Plan.cells goal (goal.map (·.2)).eraseDups w; Plan.finish 40 goal : Plan.M Unit).run ⟨Plan.file byReg, []⟩)
  return s.2.ops.reverse

/-! ## Certified leaves -/

/-- The walk to where the facts of the domain end, and from there on with those of the leaf. -/
def Certified (ir : PackedIrProg) (f : Nat) (byReg equal c : Bool) (x : Case) : Prop :=
  ∃ k u n e, pre ir domain 500 0 (start byReg f) = (k, u) ∧ run ir (leaf equal c) 500 u = some (n, e) ∧ x.cost = k + n ∧ x.cost ≤ 1000 ∧
    check (leaf equal c) (host byReg c) (plain equal c) x.ops e = true

/-- `old`: code that did for another leaf. -/
def case? (ir : PackedIrProg) (byReg equal c : Bool) (k : Nat) (u : Cur) (old : List Op) : Option Case :=
  match run ir (leaf equal c) 500 u with
  | none => none
  | some (n, e) =>
    if k + n ≤ 1000 then
      let ok ops := check (leaf equal c) (host byReg c) (plain equal c) ops e
      if ok old then some ⟨k + n, old⟩ else
      match propose byReg c (plain equal c) e with
      | none => none
      | some ops => if ok ops then some ⟨k + n, ops⟩ else none
    else none

theorem case_sound {ir : PackedIrProg} {f : Nat} {byReg equal c : Bool} {x : Case} {k : Nat} {u : Cur} {old : List Op}
    (hp : pre ir domain 500 0 (start byReg f) = (k, u)) (h : case? ir byReg equal c k u old = some x) : Certified ir f byReg equal c x := by
  unfold case? at h
  split at h
  · cases h
  · rename_i n e hr
    split at h
    · rename_i hn
      dsimp only at h
      split at h
      · rename_i hc
        cases h
        exact ⟨k, u, n, e, hp, hr, rfl, hn, hc⟩
      · split at h
        · cases h
        · split at h
          · rename_i hc
            cases h
            exact ⟨k, u, n, e, hp, hr, rfl, hn, hc⟩
          · cases h
    · cases h

/-- The four leaves, by `equal` and carry. -/
structure Cases where
  tt : Case
  tf : Case
  ft : Case
  ff : Case

def Cases.of (w : Cases) : Bool → Bool → Case
  | true, true => w.tt | true, false => w.tf | false, true => w.ft | false, false => w.ff

def Cases.Valid (ir : PackedIrProg) (f : Nat) (byReg : Bool) (w : Cases) : Prop := ∀ e c, Certified ir f byReg e c (w.of e c)

def select (ir : PackedIrProg) (f : Nat) (byReg : Bool) : Option Cases :=
  match pre ir domain 500 0 (start byReg f) with
  | (k, u) =>
    if k < 40 then none else
    match case? ir byReg true false k u [] with
    | none => none
    | some tf => match case? ir byReg false false k u tf.ops with
      | none => none
      | some ff => match case? ir byReg true true k u tf.ops with
        | none => none
        | some tt => match case? ir byReg false true k u tt.ops with
          | none => none
          | some ft => some ⟨tt, tf, ft, ff⟩

private def prepDomain : PrepFacts := prepFacts domain
private def prepLeafTT : PrepFacts := prepFacts (leaf true true)
private def prepLeafTF : PrepFacts := prepFacts (leaf true false)
private def prepLeafFT : PrepFacts := prepFacts (leaf false true)
private def prepLeafFF : PrepFacts := prepFacts (leaf false false)

@[inline] private def prepLeaf (equal c : Bool) : PrepFacts :=
  match equal, c with
  | true, true => prepLeafTT
  | true, false => prepLeafTF
  | false, true => prepLeafFT
  | false, false => prepLeafFF

private theorem prepLeaf_eq (equal c : Bool) : prepLeaf equal c = prepFacts (leaf equal c) := by
  cases equal <;> cases c <;> rfl

private def caseFast? (ir : PackedIrProg) (byReg equal c : Bool) (k : Nat) (u : Cur) (old : List Op) : Option Case :=
  match runPrep ir (prepLeaf equal c) 500 u with
  | none => none
  | some (n, e) =>
    if k + n ≤ 1000 then
      let ok ops := check (leaf equal c) (host byReg c) (plain equal c) ops e
      if ok old then some ⟨k + n, old⟩ else
      match propose byReg c (plain equal c) e with
      | none => none
      | some ops => if ok ops then some ⟨k + n, ops⟩ else none
    else none

private def selectFast (ir : PackedIrProg) (f : Nat) (byReg : Bool) : Option Cases :=
  match prePrep ir prepDomain 500 0 (start byReg f) with
  | (k, u) =>
    if k < 40 then none else
    match caseFast? ir byReg true false k u [] with
    | none => none
    | some tf => match caseFast? ir byReg false false k u tf.ops with
      | none => none
      | some ff => match caseFast? ir byReg true true k u tf.ops with
        | none => none
        | some tt => match caseFast? ir byReg false true k u tt.ops with
          | none => none
          | some ft => some ⟨tt, tf, ft, ff⟩

@[csimp] theorem select_eq_fast : @select = @selectFast := by
  funext ir f byReg
  have hc : ∀ eq c k u old, case? ir byReg eq c k u old = caseFast? ir byReg eq c k u old := fun eq c k u old => by
    unfold case? caseFast?; rw [run_eq_runPrep, prepLeaf_eq]
  unfold select selectFast prepDomain
  rw [pre_eq_prePrep]
  simp only [hc]

#trjitt_verify_axioms select_eq_fast

theorem select_sound {ir : PackedIrProg} {f : Nat} {byReg : Bool} {w : Cases} (h : select ir f byReg = some w) : w.Valid ir f byReg := by
  unfold select at h
  split at h
  rename_i k u hp
  split at h
  · cases h
  split at h
  · cases h
  · rename_i tf h1
    split at h
    · cases h
    · rename_i ff h2
      split at h
      · cases h
      · rename_i tt h3
        split at h
        · cases h
        · rename_i ft h4
          cases h
          intro e c
          match e, c with
          | true, true => exact case_sound hp h3
          | true, false => exact case_sound hp h1
          | false, true => exact case_sound hp h4
          | false, false => exact case_sound hp h2

#trjitt_verify_axioms select_sound

/-! ## Bytes

A miss before the domain is tested changes RAX alone. Behind it RCX waits in the register of the divisor's upper word, which was zero,
and `restore` puts both back. Every miss ends at the end of these bytes, where the old stub begins. -/

def Cases.bound (w : Cases) : Nat := max (max w.tt.cost w.tf.cost) (max w.ft.cost w.ff.cost)

/-- From the inputs to `X` in RAX, `Y` in RCX and `Y >> 32` in RDX. -/
def frontOps (b : Bool) : List Op :=
  [.mov (dHigh b) rcx, .clz rcx (nHigh b), .add rcx (-64), .mov rax (nHigh b), .shift true rax, .neg rcx,
   .mov rdx (nReg b), .shift false rdx, .alu .or rax rdx, .mov rdx (dReg b), .shift false rdx, .mov rcx rdx, .shr rdx 32]

/-- The product of the lower halves, for the carry. -/
def carryOps (b : Bool) : List Op :=
  [.imm (dHigh b) 0xFFFFFFFF, .alu .and (dHigh b) (dReg b), .alu .mul (dHigh b) rcx]

/-- `q` in RCX and `q d` in RDX:RAX. -/
def middle (b : Bool) : List Byte := mov32ri rdx 0 ++ (div64 rcx ++ (mov64rr rcx rax ++ mul64 (dReg b)))

def restore (b : Bool) : List Byte := mov64rr rcx (dHigh b) ++ mov32ri (dHigh b) 0

variable (b : Bool) (w : Cases) (bias d : Int32)

/-- One leaf, with its return. -/
def part (equal c : Bool) : List Byte := partBytes b false (w.of equal c) bias d ++ Trjitt.Emit.X64Encoder.ret

def pick (equal : Bool) : List Byte :=
  opsBytes 0 0 (carryOps b) ++ (alu64rr .cmp rax (dHigh b) ++ (guardJcc .b (part b w bias d equal false).length ++
    (part b w bias d equal false ++ part b w bias d equal true)))

def onBorrow : List Byte :=
  alu64rr .cmp (nHigh b) rdx ++ (guardJcc .be (pick b w bias d false).length ++ pick b w bias d false)

def onEqual : List Byte :=
  alu64rr .cmp (nHigh b) rdx ++ (guardJcc .ne (pick b w bias d true ++ onBorrow b w bias d).length ++ pick b w bias d true)

def judge : List Byte :=
  alu64rr .cmp (nReg b) rax ++ (guardJcc .b (onEqual b w bias d).length ++ (onEqual b w bias d ++ onBorrow b w bias d))

def core : List Byte :=
  opsBytes 0 0 (frontOps b) ++ (alu64ri32 .cmp rdx 0 ++ (guardJcc .e (middle b ++ judge b w bias d).length ++
    ((middle b ++ judge b w bias d) ++ restore b)))

def bytes : List Byte :=
  let args := guarded (alu64ri32 .cmp (dHigh b) 0) .ne (core b w bias d)
  let ptr := if b then args else mov64rm rax rsp 40 ++ (alu64ri32 .add rax d ++ guarded (alu64rr .cmp rax rdi) .ne args)
  guarded (alu64ri32 .cmp (nHigh b) 0) .le (guarded (alu64ri32 .cmp r15 (Int32.ofInt w.bound)) .l
    (mov64rm rax rsp 48 ++ guarded (alu64ri32 .cmp rax 61) .ae ptr))

/-! ### The same bytes, written once into the buffer (`0` closures, `0` `List Byte`) -/

@[inline] def carrySize (b : Bool) : Nat := StubCode.movI32Size (dHigh b) + 7

@[inline] def carryWrite (b : Bool) (buf : ByteArray) : ByteArray :=
  StubCode.mulRR (StubCode.aluRR (StubCode.movI32 buf (dHigh b) 0xFFFFFFFF) .and (dHigh b) (dReg b)) (dHigh b) rcx

theorem carry_writes (b : Bool) : StubCode.Writes (carrySize b) (carryWrite b) (opsBytes 0 0 (carryOps b)) := by
  have h := (StubCode.Writes.movI32 (dHigh b) 0xFFFFFFFF).seq
    ((StubCode.Writes.aluRR .and (dHigh b) (dReg b)).seq (StubCode.Writes.mulRR (dHigh b) rcx))
  refine ⟨by cases b <;> decide,
    fun buf => by simpa [carryWrite, carryOps, opsBytes, Op.bytes, immBytes, hostOp, List.append_assoc] using h.write buf⟩

@[inline] def pickSize (equal : Bool) : Nat :=
  let firstSz := partSize b false (w.of equal false) bias d
  let secSz := partSize b false (w.of equal true) bias d
  carrySize b + 3 + StubCode.guardJccSize firstSz + firstSz + secSz

def pickWrite (equal : Bool) (buf : ByteArray) : ByteArray :=
  let firstSz := partSize b false (w.of equal false) bias d
  let buf := carryWrite b buf
  let buf := StubCode.aluRR buf .cmp rax (dHigh b)
  let buf := StubCode.guardJccW buf .b firstSz
  let buf := partWrite b false (w.of equal false) bias d buf
  partWrite b false (w.of equal true) bias d buf

theorem pick_writes (equal : Bool) :
    StubCode.Writes (pickSize b w bias d equal) (pickWrite b w bias d equal) (pick b w bias d equal) := by
  have h1 := part_writes b false (w.of equal false) bias d
  have h2 := part_writes b false (w.of equal true) bias d
  have hj : StubCode.Writes (StubCode.guardJccSize (partSize b false (w.of equal false) bias d))
      (fun buf => StubCode.guardJccW buf .b (partSize b false (w.of equal false) bias d))
      (guardJcc .b (part b w bias d equal false).length) := by
    unfold part; rw [← h1.size]; exact StubCode.Writes.guardJcc .b _
  have hall := (carry_writes b).seq ((StubCode.Writes.aluRR .cmp rax (dHigh b)).seq (hj.seq (h1.seq h2)))
  refine ⟨?_, ?_⟩
  · simpa [pickSize, pick, part, List.length_append, Nat.add_assoc] using hall.size
  · intro buf
    simpa [pickWrite, pick, part, List.append_assoc] using hall.write buf

@[inline] def judgeSize : Nat :=
  let sameSz := pickSize b w bias d true
  let borrowSz := guardSize 3 (pickSize b w bias d false)
  let equalSz := 3 + StubCode.guardJccSize (sameSz + borrowSz) + sameSz
  3 + StubCode.guardJccSize equalSz + equalSz + borrowSz

def judgeWrite (buf : ByteArray) : ByteArray :=
  let sTF := partSize b false (w.of true false) bias d
  let sTT := partSize b false (w.of true true) bias d
  let sFF := partSize b false (w.of false false) bias d
  let sFT := partSize b false (w.of false true) bias d
  let cSz := carrySize b + 3
  let sameSz := cSz + StubCode.guardJccSize sTF + sTF + sTT
  let pickFalseSz := cSz + StubCode.guardJccSize sFF + sFF + sFT
  let borrowSz := guardSize 3 pickFalseSz
  let equalSz := 3 + StubCode.guardJccSize (sameSz + borrowSz) + sameSz
  let buf := StubCode.aluRR buf .cmp (nReg b) rax
  let buf := StubCode.guardJccW buf .b equalSz
  let buf := StubCode.aluRR buf .cmp (nHigh b) rdx
  let buf := StubCode.guardJccW buf .ne (sameSz + borrowSz)
  let buf := carryWrite b buf
  let buf := StubCode.aluRR buf .cmp rax (dHigh b)
  let buf := StubCode.guardJccW buf .b sTF
  let buf := partWrite b false (w.of true false) bias d buf
  let buf := partWrite b false (w.of true true) bias d buf
  let buf := StubCode.aluRR buf .cmp (nHigh b) rdx
  let buf := StubCode.guardJccW buf .be pickFalseSz
  let buf := carryWrite b buf
  let buf := StubCode.aluRR buf .cmp rax (dHigh b)
  let buf := StubCode.guardJccW buf .b sFF
  let buf := partWrite b false (w.of false false) bias d buf
  partWrite b false (w.of false true) bias d buf

theorem judge_writes :
    StubCode.Writes (judgeSize b w bias d) (judgeWrite b w bias d) (judge b w bias d) := by
  have hb : StubCode.Writes (guardSize 3 (pickSize b w bias d false))
      (fun buf => pickWrite b w bias d false (StubCode.guardJccW (StubCode.aluRR buf .cmp (nHigh b) rdx) .be (pickSize b w bias d false)))
      (onBorrow b w bias d) :=
    guard_writes (cc := .be) (StubCode.Writes.aluRR .cmp (nHigh b) rdx) (pick_writes b w bias d false)
  have hs := pick_writes b w bias d true
  have hjEq : StubCode.Writes (StubCode.guardJccSize (pickSize b w bias d true + guardSize 3 (pickSize b w bias d false)))
      (fun buf => StubCode.guardJccW buf .ne (pickSize b w bias d true + guardSize 3 (pickSize b w bias d false)))
      (guardJcc .ne (pick b w bias d true ++ onBorrow b w bias d).length) := by
    rw [List.length_append, ← hs.size, ← hb.size]
    exact StubCode.Writes.guardJcc .ne _
  have he : StubCode.Writes
      (3 + StubCode.guardJccSize (pickSize b w bias d true + guardSize 3 (pickSize b w bias d false)) + pickSize b w bias d true)
      (fun buf => pickWrite b w bias d true
        (StubCode.guardJccW (StubCode.aluRR buf .cmp (nHigh b) rdx) .ne
          (pickSize b w bias d true + guardSize 3 (pickSize b w bias d false))))
      (onEqual b w bias d) := by
    have h := (StubCode.Writes.aluRR .cmp (nHigh b) rdx).seq (hjEq.seq hs)
    exact ⟨by simpa [onEqual, Nat.add_assoc] using h.size, fun buf => by simpa [onEqual, List.append_assoc] using h.write buf⟩
  have hjTop : StubCode.Writes
      (StubCode.guardJccSize (3 + StubCode.guardJccSize (pickSize b w bias d true + guardSize 3 (pickSize b w bias d false)) + pickSize b w bias d true))
      (fun buf => StubCode.guardJccW buf .b (3 + StubCode.guardJccSize (pickSize b w bias d true + guardSize 3 (pickSize b w bias d false)) + pickSize b w bias d true))
      (guardJcc .b (onEqual b w bias d).length) := by
    rw [← he.size]; exact StubCode.Writes.guardJcc .b _
  have hall := (StubCode.Writes.aluRR .cmp (nReg b) rax).seq (hjTop.seq (he.seq hb))
  refine ⟨?_, ?_⟩
  · simpa [judgeSize, judge, List.length_append, Nat.add_assoc] using hall.size
  · intro buf
    simpa [judgeWrite, pickWrite, pickSize, judge, Nat.add_assoc, List.append_assoc] using hall.write buf

@[inline] def middleWrite (b : Bool) (buf : ByteArray) : ByteArray :=
  StubCode.mulOne (StubCode.movRR (StubCode.divOne (StubCode.movI32 buf rdx 0) rcx) rcx rax) (dReg b)

theorem middle_writes (b : Bool) : StubCode.Writes 14 (middleWrite b) (middle b) := by
  have h := (StubCode.Writes.movI32 rdx 0).seq
    ((StubCode.Writes.divOne rcx).seq ((StubCode.Writes.movRR rcx rax).seq (StubCode.Writes.mulOne (dReg b))))
  refine ⟨by cases b <;> decide,
    fun buf => by simpa [middleWrite, middle, List.append_assoc] using h.write buf⟩

@[inline] def restoreSize (b : Bool) : Nat := 3 + StubCode.movI32Size (dHigh b)

@[inline] def restoreWrite (b : Bool) (buf : ByteArray) : ByteArray :=
  StubCode.movI32 (StubCode.movRR buf rcx (dHigh b)) (dHigh b) 0

theorem restore_writes (b : Bool) : StubCode.Writes (restoreSize b) (restoreWrite b) (restore b) := by
  have h := (StubCode.Writes.movRR rcx (dHigh b)).seq (StubCode.Writes.movI32 (dHigh b) 0)
  exact ⟨by simpa [restoreSize, restore] using h.size,
    fun buf => by simpa [restoreWrite, restore] using h.write buf⟩

def coreSize : Nat :=
  let restSz := 14 + judgeSize b w bias d
  opsSize 0 0 (frontOps b) 0 + StubCode.aluRISize 0 + StubCode.guardJccSize restSz + restSz + restoreSize b

def coreWrite (buf : ByteArray) : ByteArray :=
  let restSz := 14 + judgeSize b w bias d
  let buf := opsWrite 0 0 (frontOps b) buf
  let buf := StubCode.aluRI buf .cmp rdx 0
  let buf := StubCode.guardJccW buf .e restSz
  let buf := middleWrite b buf
  let buf := judgeWrite b w bias d buf
  restoreWrite b buf

theorem core_writes : StubCode.Writes (coreSize b w bias d) (coreWrite b w bias d) (core b w bias d) := by
  have hfr := ops_writes 0 0 (frontOps b)
  have hrest := (middle_writes b).seq (judge_writes b w bias d)
  have hj : StubCode.Writes (StubCode.guardJccSize (14 + judgeSize b w bias d))
      (fun buf => StubCode.guardJccW buf .e (14 + judgeSize b w bias d))
      (guardJcc .e (middle b ++ judge b w bias d).length) := by
    rw [← hrest.size]; exact StubCode.Writes.guardJcc .e _
  have hall := hfr.seq ((StubCode.Writes.aluRI .cmp rdx 0).seq (hj.seq (hrest.seq (restore_writes b))))
  refine ⟨?_, ?_⟩
  · simpa [coreSize, core, List.length_append, Nat.add_assoc] using hall.size
  · intro buf
    simpa [coreWrite, core, List.append_assoc] using hall.write buf

@[inline] def bytesSizeFrom (b : Bool) (bound : Nat) (d : Int32) (cSz : Nat) : Nat :=
  let argsSz := guardSize (StubCode.aluRISize 0) cSz
  let ptrSz := if b then argsSz else 5 + (StubCode.aluRISize d + guardSize 3 argsSz)
  let depSz := 5 + guardSize (StubCode.aluRISize 61) ptrSz
  let cuSz := guardSize (StubCode.aluRISize (Int32.ofInt bound)) depSz
  guardSize (StubCode.aluRISize 0) cuSz

@[inline] def bytesWriteFrom (b : Bool) (bound : Nat) (d : Int32)
    (cSz : Nat) (cW : ByteArray → ByteArray) (buf : ByteArray) : ByteArray :=
  let argsSz := guardSize (StubCode.aluRISize 0) cSz
  let ptrSz := if b then argsSz else 5 + (StubCode.aluRISize d + guardSize 3 argsSz)
  let depSz := 5 + guardSize (StubCode.aluRISize 61) ptrSz
  let cuSz := guardSize (StubCode.aluRISize (Int32.ofInt bound)) depSz
  let buf := StubCode.guardJccW (StubCode.aluRI buf .cmp (nHigh b) 0) .le cuSz
  let buf := StubCode.guardJccW (StubCode.aluRI buf .cmp r15 (Int32.ofInt bound)) .l depSz
  let buf := StubCode.load buf rax rsp 48
  let buf := StubCode.guardJccW (StubCode.aluRI buf .cmp rax 61) .ae ptrSz
  let buf := if b then buf else
    let buf := StubCode.load buf rax rsp 40
    let buf := StubCode.aluRI buf .add rax d
    StubCode.guardJccW (StubCode.aluRR buf .cmp rax rdi) .ne argsSz
  let buf := StubCode.guardJccW (StubCode.aluRI buf .cmp (dHigh b) 0) .ne cSz
  cW buf

def bytesFrom (b : Bool) (bound : Nat) (d : Int32) (cL : List Byte) : List Byte :=
  let args := guarded (alu64ri32 .cmp (dHigh b) 0) .ne cL
  let ptr := if b then args else mov64rm rax rsp 40 ++ (alu64ri32 .add rax d ++ guarded (alu64rr .cmp rax rdi) .ne args)
  guarded (alu64ri32 .cmp (nHigh b) 0) .le (guarded (alu64ri32 .cmp r15 (Int32.ofInt bound)) .l
    (mov64rm rax rsp 48 ++ guarded (alu64ri32 .cmp rax 61) .ae ptr))

theorem bytes_writes_from (b : Bool) (bound : Nat) (d : Int32)
    {cSz : Nat} {cW : ByteArray → ByteArray} {cL : List Byte}
    (hc : StubCode.Writes cSz cW cL) :
    StubCode.Writes (bytesSizeFrom b bound d cSz) (bytesWriteFrom b bound d cSz cW) (bytesFrom b bound d cL) := by
  cases b
  · have hargs := guard_writes (cc := .ne) (StubCode.Writes.aluRI .cmp (dHigh false) 0) hc
    have hptr := (StubCode.Writes.loadRsp8 rax 40 (by decide)).seq
      ((StubCode.Writes.aluRI .add rax d).seq
        (guard_writes (cc := .ne) (StubCode.Writes.aluRR .cmp rax rdi) hargs))
    have hdep := (StubCode.Writes.loadRsp8 rax 48 (by decide)).seq
      (guard_writes (cc := .ae) (StubCode.Writes.aluRI .cmp rax 61) hptr)
    have hcu := guard_writes (cc := .l) (StubCode.Writes.aluRI .cmp r15 (Int32.ofInt bound)) hdep
    exact guard_writes (cc := .le) (StubCode.Writes.aluRI .cmp (nHigh false) 0) hcu
  · have hargs := guard_writes (cc := .ne) (StubCode.Writes.aluRI .cmp (dHigh true) 0) hc
    have hdep := (StubCode.Writes.loadRsp8 rax 48 (by decide)).seq
      (guard_writes (cc := .ae) (StubCode.Writes.aluRI .cmp rax 61) hargs)
    have hcu := guard_writes (cc := .l) (StubCode.Writes.aluRI .cmp r15 (Int32.ofInt bound)) hdep
    exact guard_writes (cc := .le) (StubCode.Writes.aluRI .cmp (nHigh true) 0) hcu

def bytesSize : Nat := bytesSizeFrom b w.bound d (coreSize b w bias d)

def bytesWrite (buf : ByteArray) : ByteArray :=
  bytesWriteFrom b w.bound d (coreSize b w bias d) (coreWrite b w bias d) buf

theorem bytes_writes : StubCode.Writes (bytesSize b w bias d) (bytesWrite b w bias d) (bytes b w bias d) :=
  bytes_writes_from b w.bound d (core_writes b w bias d)

#trjitt_verify_axioms bytes_writes

end Trjitt.Backend.X64FundedDiv64.Wide

/-! # Both cases in one stub -/

namespace Trjitt.Backend.X64FundedWide
open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Emit.X64Encoder Trjitt.Tactics.FrameSpec Trjitt.Backend.X64FundedDiv64 Trjitt.Backend.X64CodeBuf

structure Plan where
  base : X64FundedDiv64.Plan
  wide : Option Wide.Cases

def Plan.Valid (ir : PackedIrProg) (f : Nat) (q : Plan) : Prop :=
  q.base.Valid ir f ∧ ∀ w, q.wide = some w → w.Valid ir f q.base.byReg

def select (ir : PackedIrProg) (f : Nat) (byReg : Bool) : Option Plan :=
  match X64FundedDiv64.select ir f byReg with
  | none => none
  | some q => some ⟨q, Wide.select ir f q.byReg⟩

theorem select_sound {ir : PackedIrProg} {f : Nat} {byReg : Bool} {q : Plan} (h : select ir f byReg = some q) : q.Valid ir f := by
  unfold select at h
  split at h
  · cases h
  · rename_i z hz
    cases h
    exact ⟨X64FundedDiv64.select_sound hz, fun w hw => Wide.select_sound hw⟩

/-- Whether calls take the stub. With `false` every site is an ordinary call. The proofs do not look at it.
    Each committed leaf marks its guest frame depth (`1..3` frames) on the native stack at
    `[rsp - (112 * k - 16)]`; a rejected guard falls through to the original call. -/
def live : Bool := true

def targets (ir : PackedIrProg) : List (Nat × Plan) :=
  if live then (candidates ir).filterMap fun x => (select ir x.1 x.2).map (x.1, ·) else []

/-- The wide case goes first. It is left out where the two together would be too long. -/
def stubBytes (q : Plan) (bias disp : Int32) : List Byte :=
  let old := X64FundedDiv64.stubBytes q.base bias disp
  match q.wide with
  | none => old
  | some w =>
    let front := Wide.bytes q.base.byReg w bias disp
    if front.length + old.length ≤ 1800 then front ++ old else old

def stubWrite (q : Plan) (bias disp : Int32) (b : ByteArray) : ByteArray :=
  let splitSz := X64FundedDiv64.splitSize q.base bias disp
  let oldSz := X64FundedDiv64.stubSizeFrom q.base.byReg q.base.bound disp splitSz
  match q.wide with
  | none => X64FundedDiv64.stubWriteFrom q.base.byReg q.base.bound disp splitSz (X64FundedDiv64.splitWrite q.base bias disp) b
  | some w =>
    let cSz := Wide.coreSize q.base.byReg w bias disp
    let frontSz := Wide.bytesSizeFrom q.base.byReg w.bound disp cSz
    let b := if frontSz + oldSz ≤ 1800 then Wide.bytesWriteFrom q.base.byReg w.bound disp cSz (Wide.coreWrite q.base.byReg w bias disp) b else b
    X64FundedDiv64.stubWriteFrom q.base.byReg q.base.bound disp splitSz (X64FundedDiv64.splitWrite q.base bias disp) b

theorem stubWrite_eq (q : Plan) (bias disp : Int32) (b : ByteArray) :
    stubWrite q bias disp b = pushByteList b (stubBytes q bias disp) := by
  have ho := X64FundedDiv64.stub_writes q.base bias disp
  unfold stubWrite stubBytes
  dsimp only
  cases q.wide with
  | none => exact ho.write b
  | some w =>
    have hf := Wide.bytes_writes q.base.byReg w bias disp
    try dsimp only
    rw [← hf.size, ← ho.size]
    unfold Wide.bytesSize at hf ⊢
    unfold Wide.bytesWrite at hf
    unfold X64FundedDiv64.stubSize at ho ⊢
    unfold X64FundedDiv64.stubWrite at ho
    by_cases hle : Wide.bytesSizeFrom q.base.byReg w.bound disp (Wide.coreSize q.base.byReg w bias disp) +
        X64FundedDiv64.stubSizeFrom q.base.byReg q.base.bound disp (X64FundedDiv64.splitSize q.base bias disp) ≤ 1800
    · simp only [hle, ↓reduceIte]
      exact (hf.seq ho).write b
    · simp only [hle, ↓reduceIte]
      exact ho.write b

def shared (ts : List (Nat × Plan)) (bias f : Nat) (d : Int32) : List Byte :=
  match ts.lookup f with
  | none => []
  | some q => if q.base.opCount ≤ 160 then stubBytes q (Int32.ofInt bias) d else []

/-- The shared stub in the buffer. -/
def emitShared (b : CodeBuf) (ts : List (Nat × Plan)) (bias f : Nat) (d : Int32) : CodeBuf := emitX64List b (shared ts bias f d)

def emitSharedFast (b : CodeBuf) (ts : List (Nat × Plan)) (bias f : Nat) (d : Int32) : CodeBuf :=
  match ts.lookup f with
  | none => b
  | some q => if q.base.opCount ≤ 160 then b.withBytes (stubWrite q (Int32.ofInt bias) d) else b

@[csimp] theorem emitShared_eq_fast : @emitShared = @emitSharedFast := by
  funext b ts bias f d
  have nil : emitX64List b [] = b := rfl
  unfold emitShared emitSharedFast shared
  split
  · exact nil
  · split
    · exact congrArg b.withBytes (funext fun bytes => (stubWrite_eq _ _ _ bytes).symm)
    · exact nil

#trjitt_verify_axioms emitShared_eq_fast

theorem shared_size (ts : List (Nat × Plan)) (bias f : Nat) (d : Int32) : (shared ts bias f d).length ≤ 1800 := by
  unfold shared
  split
  · exact Nat.zero_le _
  · split
    · rename_i q _ h
      have old : (X64FundedDiv64.stubBytes q.base (Int32.ofInt bias) d).length ≤ 1800 :=
        Nat.le_trans (stub_size q.base _ d) (by omega)
      unfold stubBytes
      dsimp only
      split
      · exact old
      · split
        · rename_i h; rw [List.length_append]; exact h
        · exact old
    · exact Nat.zero_le _

/-- A call that may take the shared stub, with the displacement of its output from the caller's `r10`. -/
def site (ir : PackedIrProg) (ts : List (Nat × Plan)) (bias : Nat) (start : Option Nat) (pc f : Nat) : Option (Plan × Int32) :=
  match start with
  | none => none
  | some first => match ts.lookup f with
    | none => none
    | some q =>
      let d := if q.base.byReg then (-16 : Int32) else match (X64MemCall.valuesAt ir first pc)[1]! with
        | .frame o => Int32.ofInt o
        | _ => 0
      if eligible ir q.base bias d then some (q, d) else none

#trjitt_verify_axioms shared_size
#trjitt_verify_axioms select_sound
end Trjitt.Backend.X64FundedWide
