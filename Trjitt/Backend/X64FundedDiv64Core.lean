-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDiv64Walk
import Trjitt.Backend.SlotWord
import Trjitt.Backend.X64FundedMulti3Core
import Trjitt.Backend.StubCode

/-!
# Host code for a certified division

The walk gives the charge and the six volatile registers and stack words of a call. `emitTerms`
proposes host code for them from what the guards and one DIV leave in the registers, and `check`
runs that code on terms and compares. Only `check` counts: a proposal that is wrong or missing leaves
the ordinary call.

One stub serves a callee and an output displacement. It tells two cases apart: `n < d`, where the
quotient is zero, and `2 d ≤ n`, with one DIV. All else goes on to the callee's prologue.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64
open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile.Udiv128
open Trjitt.Emit.X64Encoder Trjitt.Tactics.FrameSpec Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps

/-- `0 < n < d`. -/
def less : Facts :=
  [(.app1 .eqz N, false), (.app1 .eqz D, false), (.app2 .ltu N D, true), (.app2 .ltu (zeros N) (zeros D), false)]

/-! ## Code on terms -/

inductive Op where
  | mov (d s : X64Reg)
  | imm (d : X64Reg) (v : UInt64)
  | alu (op : AluOp) (d s : X64Reg)
  | add (d : X64Reg) (v : Int32)
  | shr (d : X64Reg) (n : UInt8)
  /-- The leading zeros of a word that is not zero. -/
  | clz (d s : X64Reg)
  | neg (d : X64Reg)
  /-- Shift by RCX. -/
  | shift (left : Bool) (d : X64Reg)
  | put (c : Cell) (s : X64Reg)
  deriving Repr

/-- The registers a stub may use: scratch, and those of the guest that the call does not keep. -/
def work (r : X64Reg) : Bool :=
  r == rax || r == rcx || r == rdx || r == rbx || r == rdi || r == rsi || r == r8 || r == r9 || r == r10

/-- What the working registers hold. -/
structure Host where
  a : T
  c : T
  d : T
  b : T
  si : T
  di : T
  r8 : T
  r9 : T
  r10 : T
  deriving DecidableEq

def Host.get (h : Host) (r : X64Reg) : T := match r.val with
  | 0 => h.a | 1 => h.c | 2 => h.d | 3 => h.b | 6 => h.si | 7 => h.di | 8 => h.r8 | 9 => h.r9 | 10 => h.r10 | _ => .k 0

instance : CoeFun Host (fun _ => X64Reg → T) := ⟨Host.get⟩

def Host.set (h : Host) (r : X64Reg) (t : T) : Host := match r.val with
  | 0 => { h with a := t } | 1 => { h with c := t } | 2 => { h with d := t } | 3 => { h with b := t }
  | 6 => { h with si := t } | 7 => { h with di := t } | 8 => { h with r8 := t } | 9 => { h with r9 := t }
  | 10 => { h with r10 := t } | _ => h

theorem work_cases : ∀ x : X64Reg, work x = true →
    x = rax ∨ x = rcx ∨ x = rdx ∨ x = rbx ∨ x = rdi ∨ x = rsi ∨ x = Trjitt.Emit.X64Encoder.r8 ∨ x = Trjitt.Emit.X64Encoder.r9 ∨
      x = Trjitt.Emit.X64Encoder.r10 := by
  decide

theorem Host.get_set (h : Host) {d r : X64Reg} (hd : work d = true) (hr : work r = true) (t : T) :
    (h.set d t) r = if r = d then t else h r := by
  rcases work_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases work_cases r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def hostOp : AluOp → Option X64AluOp
  | .add => some .add | .sub => some .sub | .and => some .and | .or => some .or | .xor => some .xor
  | _ => none

def sym (F : Facts) (h : Host) (l : Cells) : Op → Option (Host × Cells)
  | .mov d s => if work d && work s then some (h.set d (h s), l) else none
  | .imm d v => if work d then some (h.set d (.k v), l) else none
  | .alu op d s =>
    if work d && work s && (op = .mul || (hostOp op).isSome) then
      (aluT false F op (h d) (h s)).map fun t => (h.set d t, l)
    else none
  | .add d v => if work d then some (h.set d (mkAdd (h d) (.k (sext32To64 v))), l) else none
  | .shr d n => if work d && decide (n < 64) then (aluT false F .rsh (h d) (.k n.toUInt64)).map fun t => (h.set d t, l) else none
  | .clz d s => if work d && work s && decide (look F (.app1 .eqz (h s)) = some false) then some (h.set d (.app1 .clz (h s)), l) else none
  | .neg d => if work d then some (h.set d (mkNeg (h d)), l) else none
  | .shift left d => if work d then (aluT false F (if left then .lsh else .rsh) (h d) (h rcx)).map fun t => (h.set d t, l) else none
  | .put c s => if work s then some (h, l ++ [(c, h s)]) else none

def symAll (F : Facts) : Host → Cells → List Op → Option (Host × Cells)
  | h, l, [] => some (h, l)
  | h, l, o :: os => match sym F h l o with
    | some (h', l') => symAll F h' l' os
    | none => none

def nReg (byReg : Bool) : X64Reg := if byReg then rdi else rsi
def dReg (byReg : Bool) : X64Reg := if byReg then r8 else r9
/-- The upper words of the two operands. -/
def nHigh (byReg : Bool) : X64Reg := if byReg then rsi else r8
def dHigh (byReg : Bool) : X64Reg := if byReg then r9 else r10

/-- What the registers hold behind the guards: RBX the caller's `r10`, and with `div` the two results. -/
def host0 (byReg div : Bool) : Host where
  a := if div then mkDiv N D else .var 13
  c := .var 12
  d := if div then mkMod N D else .var 14
  b := .add 1 FP (.k 0xFFFFFFFFFFFFF000)
  di := if byReg then N else OUT
  si := if byReg then .k 0 else N
  r8 := if byReg then D else .k 0
  r9 := if byReg then .k 0 else D
  r10 := if byReg then .var 11 else .k 0

/-- **The code leaves what the walk says**: both the six registers and the words, in their order. -/
def check (F : Facts) (byReg div : Bool) (ops : List Op) (e : Cur) : Bool :=
  match symAll F (host0 byReg div) [] ops with
  | none => false
  | some (h, l) => decide (l = e.cells) && decide (h rbx = e.regs 0) && decide (h rdi = e.regs 1) &&
    decide (h rsi = e.regs 2) && decide (h r8 = e.regs 3) && decide (h r9 = e.regs 4) && decide (h r10 = e.regs 5)

/-! ## A proposal

A small code generator. Nothing is proved of it. -/
namespace Plan

def all : List X64Reg := [rax, rcx, rdx, rbx, rdi, rsi, r8, r9, r10]

structure St where
  F : Facts
  host : Host
  ops : List Op := []
  /-- Terms that later code still reads. -/
  need : List T := []
  /-- Registers in use by the term under construction. -/
  held : List X64Reg := []

abbrev M := StateT St Option

def emit (o : Op) : M Unit := do
  let s ← get
  match sym s.F s.host [] o with
  | some (h, _) => set { s with host := h, ops := o :: s.ops }
  | none => failure

def holder (t : T) : M (Option X64Reg) := do
  let s ← get
  return all.find? fun r => decide (s.host r = t)

def hold (r : X64Reg) : M Unit := modify fun s => { s with held := r :: s.held }

/-- A register that nothing reads any more, `want` first. -/
def fresh (want : Option X64Reg) : M X64Reg := do
  let s ← get
  let free (r : X64Reg) : Bool := !s.held.contains r &&
    (!s.need.contains (s.host r) || all.find? (fun x => decide (s.host x = s.host r)) != some r)
  match (want.toList ++ all).find? free with
  | some r => return r
  | none => failure

def copy (want : Option X64Reg) (r : X64Reg) : M X64Reg := do
  let d ← fresh want
  emit (.mov d r)
  hold d
  return d

def const (v : UInt64) : M X64Reg := do
  match ← holder (.k v) with
  | some r => hold r; return r
  | none => let d ← fresh none; emit (.imm d v); hold d; return d

/-- Run `m` and give back what it held but for its result. -/
def release (m : M X64Reg) : M X64Reg := do
  let old := (← get).held
  let r ← m
  modify fun s => { s with held := r :: old }
  return r

/-- The population count behind a count of leading zeros. -/
def zerosFrom (a : T) : T := .app1 .pop1 (.app1 .bnot (.app1 (.smear 6) a))

/-- What a term is made of, as far as registers have it. -/
def leaves : Nat → Host → T → List T
  | 0, _, _ => []
  | fuel + 1, h, t =>
  if t matches .k _ then [] else
  if all.any fun r => decide (h r = t) then [t] else
  match t with
  | .app .clz a _ _ _ => leaves fuel h (.app1 .pop3 (.app1 .pop2 (zerosFrom a)))
  | .app _ a b _ _ => leaves fuel h a ++ leaves fuel h b
  | .add _ (.var 0) _ => [.add 1 FP (.k 0xFFFFFFFFFFFFF000)]
  | .add _ a t => leaves fuel h a ++ leaves fuel h t
  | _ => []

/-- Run `m` while what `t` reads stays in place. -/
def keeping (t : T) (m : M X64Reg) : M X64Reg := do
  let old := (← get).need
  modify fun s => { s with need := leaves 40 s.host t ++ old }
  let r ← m
  modify fun s => { s with need := old }
  return r

def smearIn (d : X64Reg) : M Unit := do
  let t ← fresh none
  hold t
  for n in [1, 2, 4, 8, 16, 32] do
    emit (.mov t d)
    emit (.shr t n)
    emit (.alu .or d t)

/-- `t` in a register that may be written on. -/
def own : Nat → Option X64Reg → T → M X64Reg
  | 0, _, _ => failure
  | fuel + 1, want, t => release do
  let read (t : T) : M X64Reg := do
    match ← holder t with
    | some r => hold r; return r
    | none => own fuel none t
  let start (t : T) : M X64Reg := do
    match ← holder t with
    | some r => hold r; copy want r
    | none => own fuel want t
  match ← holder t with
  | some r => hold r; copy want r
  | none =>
  match t with
  | .k v => let d ← fresh want; emit (.imm d v); hold d; return d
  | .var 0 => own fuel want (.add 1 FP (.k 0))
  | .var _ => failure
  | .app f a b _ _ => match f with
    | .mul => let x ← keeping b (start a); let y ← read b; emit (.alu .mul x y); return x
    | .and => let x ← keeping b (start a); let y ← read b; emit (.alu .and x y); return x
    | .or => let x ← keeping b (start a); let y ← read b; emit (.alu .or x y); return x
    | .xor => let x ← keeping b (start a); let y ← read b; emit (.alu .xor x y); return x
    | .shr => match b with
      | .k n => let x ← start a; emit (.shr x n.toUInt8); return x
      | _ => failure
    | .smear 6 => let x ← start a; smearIn x; return x
    | .bnot => let x ← start a; let y ← const 0xFFFFFFFFFFFFFFFF; emit (.alu .xor x y); return x
    | .pop1 =>
      let x ← start a
      let y ← copy none x
      let c ← const m1
      emit (.shr y 1); emit (.alu .and y c); emit (.alu .sub x y); return x
    | .pop2 =>
      let x ← start a
      let y ← copy none x
      let c ← const m2
      emit (.shr y 2); emit (.alu .and y c); emit (.alu .and x c); emit (.alu .add x y); return x
    | .pop3 =>
      let x ← start a
      let y ← copy none x
      let c ← const m3
      emit (.shr y 4); emit (.alu .add x y); emit (.alu .and x c); return x
    | .clz =>
      let x ← start (.app1 .pop3 (.app1 .pop2 (zerosFrom a)))
      let c ← const m4
      emit (.alu .mul x c); emit (.shr x 56); return x
    | _ => failure
  | .add 1 (.var 0) (.k c) =>
    let x ← start (.add 1 FP (.k 0xFFFFFFFFFFFFF000))
    emit (.add x (Int32.ofInt (Int64.ofUInt64 (c + 4096)).toInt)); return x
  | .add 1 a (.k c) =>
    let x ← start a
    emit (.add x (Int32.ofInt (Int64.ofUInt64 c).toInt)); return x
  | _ => failure

def finish : Nat → List (X64Reg × T) → M Unit
  | 0, _ => failure
  | fuel + 1, todo => do
  let s ← get
  let todo := todo.filter fun x => !decide (s.host x.1 = x.2)
  if todo.isEmpty then return
  -- what sits in its place already must stay
  let others (r : X64Reg) := (todo.filter (·.1 != r)).flatMap fun (x : X64Reg × T) => leaves 40 s.host x.2
  let blocked (r : X64Reg) : Bool := (others r).contains (s.host r) &&
    all.find? (fun x => decide (s.host x = s.host r) && !todo.any (·.1 == x)) == none
  match todo.find? fun x => !blocked x.1 with
  | some (r, t) =>
    let rest := todo.filter (·.1 != r)
    let done := all.filter fun x => (x == rbx || x == rdi || x == rsi || x == r8 || x == r9 || x == r10) && !todo.any (·.1 == x)
    set { s with need := rest.flatMap (fun (x : X64Reg × T) => leaves 40 s.host x.2), held := done }
    match ← holder t with
    | some x => emit (.mov r x)
    | none =>
      if let .k v := t then emit (.imm r v) else
      let x ← own 40 (some r) t
      if x != r then emit (.mov r x)
    finish fuel rest
  | none =>
    -- a cycle: free one register
    let (r, _) :: _ := todo | failure
    set { s with need := todo.flatMap (fun (x : X64Reg × T) => leaves 40 s.host x.2), held := [] }
    let t ← fresh (some rcx)
    if work t then emit (.mov t r) else failure
    -- what moved is found at its new place
    modify fun s => { s with host := s.host.set r (.var 98) }
    finish fuel todo

/-- How many of the terms count bits of the divisor. -/
def counts : T → Bool
  | .app .clz _ _ _ _ | .app .pop1 _ _ _ _ => true
  | .app _ a b _ _ => counts a || counts b
  | .add _ a t => counts a || counts t
  | _ => false

def regsOf (e : Cur) : List (X64Reg × T) :=
  [(rbx, e.regs 0), (rdi, e.regs 1), (rsi, e.regs 2), (r8, e.regs 3), (r9, e.regs 4), (r10, e.regs 5)]

def body (e : Cur) : M Unit := do
  for (c, t) in e.cells do
    modify fun s => { s with held := [], need := (e.cells.flatMap fun x => leaves 40 s.host x.2) ++ (regsOf e).flatMap fun x => leaves 40 s.host x.2 }
    match ← holder t with
    | some r => emit (.put c r)
    | none => let r ← own 40 (some rcx) t; emit (.put c r)
  if ((regsOf e).filter fun x => counts x.2).length ≥ 2 then
    modify fun s => { s with held := [], need := (regsOf e).flatMap fun x => leaves 40 s.host x.2 }
    let _ ← own 40 none (zerosFrom D)
  finish 12 (regsOf e)

end Plan

def emitTerms (F : Facts) (byReg div : Bool) (e : Cur) : Option (List Op) :=
  ((Plan.body e).run { F, host := host0 byReg div }).map fun x => x.2.ops.reverse

structure Case where
  cost : Nat
  ops : List Op

structure Plan where
  byReg : Bool
  div : Case
  small : Case

/-- What a case must be: the walk ends, the charge is that of the walk, and the code passes the check. -/
def Certified (ir : PackedIrProg) (f : Nat) (F : Facts) (byReg div : Bool) (c : Case) : Prop :=
  ∃ e, run ir F 400 (start byReg f) = some (c.cost, e) ∧ c.cost ≤ 1000 ∧ check F byReg div c.ops e = true

/-- Walk once, propose code and check it. -/
def case? (ir : PackedIrProg) (f : Nat) (F : Facts) (byReg div : Bool) : Option Case :=
  match run ir F 400 (start byReg f) with
  | none => none
  | some (n, e) =>
    if 40 ≤ n ∧ n ≤ 1000 then
      match emitTerms F byReg div e with
      | none => none
      | some ops => if check F byReg div ops e then some ⟨n, ops⟩ else none
    else none

theorem case_sound {ir : PackedIrProg} {f : Nat} {F : Facts} {byReg div : Bool} {c : Case} (h : case? ir f F byReg div = some c) :
    Certified ir f F byReg div c := by
  unfold case? at h
  split at h
  · cases h
  · rename_i n e hr
    split at h
    · rename_i hn
      split at h
      · cases h
      · rename_i ops _
        split at h
        · rename_i hc
          cases h
          exact ⟨e, hr, hn.2, hc⟩
        · cases h
    · cases h

structure Plan.Valid (ir : PackedIrProg) (f : Nat) (q : Plan) : Prop where
  swap : ir.version.swapSubImm = false
  pqr : ir.version.enablePqr = false
  div : Certified ir f half q.byReg true q.div
  small : Certified ir f less q.byReg false q.small

def select (ir : PackedIrProg) (f : Nat) (byReg : Bool) : Option Plan :=
  if ir.version.swapSubImm = false ∧ ir.version.enablePqr = false then
    match case? ir f less byReg false with
    | none => none
    | some b => match case? ir f half byReg true with
      | none => none
      | some a => some ⟨byReg, a, b⟩
  else none

private def prepLess : PrepFacts := prepFacts less
private def prepHalf : PrepFacts := prepFacts half

private def casePrep? (ir : PackedIrProg) (f : Nat) (F : Facts) (P : PrepFacts) (byReg div : Bool) : Option Case :=
  match runPrep ir P 400 (start byReg f) with
  | none => none
  | some (n, e) =>
    if 40 ≤ n ∧ n ≤ 1000 then
      match emitTerms F byReg div e with
      | none => none
      | some ops => if check F byReg div ops e then some ⟨n, ops⟩ else none
    else none

private def selectFast (ir : PackedIrProg) (f : Nat) (byReg : Bool) : Option Plan :=
  if ir.version.swapSubImm = false ∧ ir.version.enablePqr = false then
    match casePrep? ir f less prepLess byReg false with
    | none => none
    | some b => match casePrep? ir f half prepHalf byReg true with
      | none => none
      | some a => some ⟨byReg, a, b⟩
  else none

@[csimp] theorem select_eq_fast : @select = @selectFast := by
  funext ir f byReg
  have hcL : case? ir f less byReg false = casePrep? ir f less prepLess byReg false := by
    unfold case? casePrep? prepLess; rw [run_eq_runPrep]
  have hcH : case? ir f half byReg true = casePrep? ir f half prepHalf byReg true := by
    unfold case? casePrep? prepHalf; rw [run_eq_runPrep]
  unfold select selectFast
  rw [hcL, hcH]

#trjitt_verify_axioms select_eq_fast

theorem select_sound {ir : PackedIrProg} {f : Nat} {byReg : Bool} {q : Plan} (h : select ir f byReg = some q) : q.Valid ir f := by
  unfold select at h
  split at h
  · rename_i hv
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i a ha
        cases h
        exact ⟨hv.1, hv.2, case_sound ha, case_sound hb⟩
  · cases h

#trjitt_verify_axioms select_sound

/-- The callee starts by saving its output pointer or by moving its four operands on. A hint. -/
def hint (b : ByteArray) (f : Nat) : Option Bool :=
  if 8 * f + 16 ≤ b.size then
    if b[8*f]! = 0xbf ∧ b[8*f+8]! = 0xbf then
      if b[8*f+1]! = 0x16 ∧ b[8*f+9]! = 0xa1 then some false
      else if b[8*f+1]! = 0x45 ∧ b[8*f+9]! = 0x34 then some true else none
    else none
  else none

/-- The callees of direct calls that `hint` picks, from slot `pc` of the text on. -/
def scan (ir : PackedIrProg) (n : UInt32) : Nat → UInt32 → List (Nat × Bool) → List (Nat × Bool)
  | 0, _, found => found
  | k + 1, pc, found =>
    let q := SlotWord.nextCall ir.rawText n n.toNat pc
    if q < n then
      if IrOpView.byte0 (SlotWord.lo ir q) != 15 then scan ir n k (q + 1) found else
      let f := (IrOpView.word0 (FastByteSlab.baReadU64LE ir.slots (16 * q.toNat + 8))).toNat
      match hint ir.rawText f with
      | some r => scan ir n k (q + 1) (if found.any (·.1 == f) then found else (f, r) :: found)
      | none => scan ir n k (q + 1) found
    else found

def candidates (ir : PackedIrProg) : List (Nat × Bool) := scan ir (ir.rawText.size / 8).toUInt32 (ir.rawText.size / 8) 0 []

def targets (ir : PackedIrProg) : List (Nat × Plan) :=
  (candidates ir).filterMap fun x => (select ir x.1 x.2).map (x.1, ·)

/-! ## Bytes -/

def cellDisp (bias d : Int32) : Cell → Int32
  | .out i => bias + (d + Int32.ofInt i)
  | .frame i => bias + Int32.ofInt i

def immBytes (d : X64Reg) (v : UInt64) : List Byte :=
  if v < 0x100000000 then mov32ri d v.toUInt32 else mov64ri d v

/-- `BSR r64, r64`. -/
def bsr64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0xBD#8, modrmByte 3 dst.val src.val]

def Op.bytes (bias disp : Int32) : Op → List Byte
  | .mov d s => mov64rr d s
  | .imm d v => immBytes d v
  | .alu .mul d s => imul64rr d s
  | .alu op d s => alu64rr ((hostOp op).getD .add) d s
  | .add d v => alu64ri32 .add d v
  | .shr d n => shift64imm .shr d n
  | .clz d s => bsr64rr d s ++ alu64ri32 .xor d 63
  | .neg d => neg64 d
  | .shift left d => shift64cl (if left then .shl else .shr) d
  | .put c s => mov64mr rbp (cellDisp bias disp c) s

def opsBytes (bias disp : Int32) (l : List Op) : List Byte := l.flatMap (Op.bytes bias disp)

/-- The caller's `r10` into RBX. Its guest register is written by the call anyway. -/
def fpBytes : List Byte := mov64rm rbx rsp 40

def divBytes (byReg : Bool) : List Byte :=
  mov64rr rax (nReg byReg) ++ mov32ri rdx 0 ++ div64 (dReg byReg)

def Case.bytes (c : Case) (bias disp : Int32) : List Byte :=
  alu64ri32 .sub r15 (Int32.ofInt c.cost) ++ opsBytes bias disp c.ops

/-- How many guest frames below the caller's `r10` the stores in `ops` reach (0 to 3). -/
def watermarkDepth : List Op → Nat
  | [] => 0
  | .put (.frame i) _ :: os => min 3 (max (i / 4096 + 1) (watermarkDepth os))
  | _ :: os => watermarkDepth os

@[inline] private def frameDepth (i : Nat) : Nat :=
  if i < 4096 then 1 else if i < 8192 then 2 else 3

private theorem frameDepth_eq (i : Nat) : frameDepth i = min 3 (i / 4096 + 1) := by
  unfold frameDepth
  split
  · omega
  · split <;> omega

private theorem watermarkDepth_le3 : ∀ (ops : List Op), watermarkDepth ops ≤ 3
  | [] => Nat.zero_le 3
  | .put (.frame _) _ :: _ => Nat.min_le_left 3 _
  | .put (.out _) _ :: os => watermarkDepth_le3 os
  | .mov _ _ :: os | .imm _ _ :: os | .alu _ _ _ :: os | .add _ _ :: os
  | .shr _ _ :: os | .clz _ _ :: os | .neg _ :: os | .shift _ _ :: os => watermarkDepth_le3 os

private def watermarkDepthGo : List Op → Nat → Nat
  | [], acc => acc
  | .put (.frame i) _ :: os, acc =>
    let acc' := max acc (frameDepth i)
    if acc' == 3 then 3 else watermarkDepthGo os acc'
  | _ :: os, acc => watermarkDepthGo os acc

private def watermarkDepthFast (ops : List Op) : Nat :=
  watermarkDepthGo ops 0

@[csimp] theorem watermarkDepth_eq_fast : @watermarkDepth = @watermarkDepthFast := by
  funext ops
  unfold watermarkDepthFast
  suffices ∀ (l : List Op) (acc : Nat), acc ≤ 3 → watermarkDepthGo l acc = max acc (watermarkDepth l) by
    simpa using (this ops 0 (Nat.zero_le 3)).symm
  intro l
  induction l with
  | nil => intro acc _; unfold watermarkDepthGo watermarkDepth; omega
  | cons o os ih =>
    intro acc hacc
    cases o with
    | put c s =>
      cases c with
      | out _ => exact ih acc hacc
      | frame i =>
        unfold watermarkDepthGo watermarkDepth
        dsimp only
        have hfd : frameDepth i ≤ 3 := by rw [frameDepth_eq]; exact Nat.min_le_left 3 _
        have hle : watermarkDepth os ≤ 3 := watermarkDepth_le3 os
        by_cases h3 : (max acc (frameDepth i) == 3) = true
        · simp only [h3, ↓reduceIte]
          have hm3 : max acc (frameDepth i) = 3 := beq_iff_eq.mp h3
          rw [frameDepth_eq] at hm3
          omega
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          rw [ih _ (Nat.max_le.mpr ⟨hacc, hfd⟩), frameDepth_eq]
          omega
    | _ => exact ih acc hacc

#trjitt_verify_axioms watermarkDepth_eq_fast

/-- Native-stack offset below the caller's `rsp` where `watermark k` writes (`k ∈ 1..3`):
    `frameOffCtx` of callee frame `d + k` (`104`, `216`, `328`). -/
def watermarkOff (k : Nat) : Nat := 112 * k - 8

/-- Mark the context slot of frame `d + k` on the native stack so host stack-depth scanners
    (`own_stack.h`, `trjitt_jstack_used`) clear every guest frame written below caller `r10`.
    Shared stubs enter via `CALL` (`rsp = rsp_d - 8`), so `rsp - (112 * k - 16)` equals
    `rsp_d - (112 * k - 8)`: `-96` (1 frame), `-208` (2 frames), `-320` (3 frames). -/
def watermark (k : Nat) : List Byte :=
  match k with
  | 0 => []
  | 1 => mov64mr rsp (-96) rsp
  | 2 => mov64mr rsp (-208) rsp
  | _ => mov64mr rsp (-320) rsp

/-- One of the two cases, without the return. -/
def partBytes (byReg div : Bool) (c : Case) (bias disp : Int32) : List Byte :=
  (fpBytes ++ ((if div then divBytes byReg else []) ++ c.bytes bias disp)) ++ watermark (watermarkDepth c.ops)

def divPart (q : Plan) (bias disp : Int32) : List Byte :=
  partBytes q.byReg true q.div bias disp ++ Trjitt.Emit.X64Encoder.ret

def smallPart (q : Plan) (bias disp : Int32) : List Byte :=
  partBytes q.byReg false q.small bias disp ++ Trjitt.Emit.X64Encoder.ret

def Plan.bound (q : Plan) : Nat := max q.div.cost q.small.cost

open Trjitt.Backend.X64FundedMulti3.Native (guardJcc)

/-- Each guard goes to the end of the stub, `rest` being all that comes behind it. -/
def guarded (test : List Byte) (cc : X64Cond) (rest : List Byte) : List Byte :=
  test ++ (guardJcc cc rest.length ++ rest)

def splitPart (q : Plan) (bias disp : Int32) : List Byte :=
  let small := smallPart q bias disp
  let big := mov64rr rax (nReg q.byReg) ++ (shift64imm .shr rax 1 ++
    (alu64rr .cmp rax (dReg q.byReg) ++ (guardJcc .b (divPart q bias disp ++ small).length ++ (divPart q bias disp ++ small))))
  alu64rr .cmp (nReg q.byReg) (dReg q.byReg) ++ (guardJcc .b (big.length - small.length) ++ big)

def stubBytes (q : Plan) (bias disp : Int32) : List Byte :=
  let zero (r : X64Reg) (cc : X64Cond) := guarded (alu64ri32 .cmp r 0) cc
  let args := zero (nHigh q.byReg) .ne (zero (dHigh q.byReg) .ne (zero (nReg q.byReg) .e (zero (dReg q.byReg) .e (splitPart q bias disp))))
  let ptr := if q.byReg then args else mov64rm rax rsp 40 ++ (alu64ri32 .add rax disp ++ guarded (alu64rr .cmp rax rdi) .ne args)
  guarded (alu64ri32 .cmp r15 (Int32.ofInt q.bound)) .l (mov64rm rax rsp 48 ++ guarded (alu64ri32 .cmp rax 61) .ae ptr)

/-! ### The same bytes, written once into the buffer (`0` closures, `0` `List Byte`) -/

@[inline] def guardSize (testSz restSz : Nat) : Nat := testSz + StubCode.guardJccSize restSz + restSz

theorem guard_writes {tSz rSz : Nat} {tW rW : ByteArray → ByteArray} {test rest : List Byte} {cc : X64Cond}
    (ht : StubCode.Writes tSz tW test) (hr : StubCode.Writes rSz rW rest) :
    StubCode.Writes (guardSize tSz rSz) (fun b => rW (StubCode.guardJccW (tW b) cc rSz)) (guarded test cc rest) := by
  have hj : StubCode.Writes (StubCode.guardJccSize rSz) (fun b => StubCode.guardJccW b cc rSz) (guardJcc cc rest.length) := by
    rw [← hr.size]; exact StubCode.Writes.guardJcc cc rSz
  unfold guardSize guarded
  have h := ht.seq (hj.seq hr)
  exact ⟨by simpa [Nat.add_assoc] using h.size, h.write⟩

def Op.size (bias disp : Int32) : Op → Nat
  | .imm d v => if v < 0x100000000 then (if d.val ≥ 8 then 6 else 5) else 10
  | .alu .mul _ _ => 4
  | .add _ v => if fitsInt8 v then 4 else 7
  | .shr _ _ => 4
  | .clz _ _ => 8
  | .put c _ => if fitsInt8 (cellDisp bias disp c) then 4 else 7
  | _ => 3

theorem Op.size_eq (bias disp : Int32) (o : Op) : o.size bias disp = (o.bytes bias disp).length := by
  cases o with
  | imm d v =>
    simp only [Op.size, Op.bytes, immBytes]
    split
    · unfold mov32ri rexOpt
      simp only [Bool.false_or, decide_eq_true_eq]
      split <;> rfl
    · rfl
  | alu op d s => cases op <;> rfl
  | add d v => exact (StubCode.aluRI_size ..).symm
  | put c s => exact (StubCode.store_size ..).symm
  | _ => rfl

@[inline] def Op.write (bias disp : Int32) (b : ByteArray) : Op → ByteArray
  | .mov d s => StubCode.movRR b d s
  | .imm d v => if v < 0x100000000 then StubCode.movI32 b d v.toUInt32 else StubCode.movI64 b d v
  | .alu .mul d s => StubCode.mulRR b d s
  | .alu op d s => StubCode.aluRR b ((hostOp op).getD .add) d s
  | .add d v => StubCode.aluRI b .add d v
  | .shr d n => StubCode.shiftI b .shr d n
  | .clz d s => StubCode.aluRI (StubCode.bsrRR b d s) .xor d 63
  | .neg d => StubCode.negR b d
  | .shift left d => StubCode.shiftCL b (if left then .shl else .shr) d
  | .put c s => StubCode.store b rbp (cellDisp bias disp c) s

theorem Op.write_eq (bias disp : Int32) (b : ByteArray) (o : Op) : o.write bias disp b = pushByteList b (o.bytes bias disp) := by
  cases o with
  | imm d v => simp only [Op.write, Op.bytes, immBytes]; split <;> simp only [StubCode.movI32_eq, StubCode.movI64_eq]
  | alu op d s => cases op <;> rfl
  | add d v => exact StubCode.aluRI_eq ..
  | clz d s => simp only [Op.write, Op.bytes, StubCode.aluRI_eq, ← pushByteList_append]; rfl
  | neg d => exact StubCode.negR_eq b d
  | shift left d => exact StubCode.shiftCL_eq b (if left then .shl else .shr) d
  | put c s => exact StubCode.store_eq ..
  | _ => rfl

def opsSize (bias disp : Int32) : List Op → Nat → Nat
  | [], n => n
  | o :: os, n => opsSize bias disp os (n + o.size bias disp)

def opsWrite (bias disp : Int32) : List Op → ByteArray → ByteArray
  | [], b => b
  | o :: os, b => opsWrite bias disp os (o.write bias disp b)

theorem ops_writes (bias disp : Int32) (l : List Op) :
    StubCode.Writes (opsSize bias disp l 0) (opsWrite bias disp l) (opsBytes bias disp l) := by
  have h : ∀ (l : List Op) (n : Nat), opsSize bias disp l n = n + (opsBytes bias disp l).length := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons o l ih => intro n; rw [opsSize, ih, Op.size_eq, Nat.add_assoc, ← List.length_append]; rfl
  refine ⟨(h l 0).trans (Nat.zero_add _), ?_⟩
  intro b
  induction l generalizing b with
  | nil => rfl
  | cons o l ih => rw [opsWrite, ih, Op.write_eq, ← pushByteList_append]; rfl

@[inline] def wmSize : Nat → Nat
  | 0 => 0
  | 1 => 5
  | _ => 8

@[inline] def wmWrite (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | 1 => StubCode.store b rsp (-96) rsp
  | 2 => StubCode.store b rsp (-208) rsp
  | _ => StubCode.store b rsp (-320) rsp

theorem wm_writes (k : Nat) : StubCode.Writes (wmSize k) (fun b => wmWrite b k) (watermark k) := by
  match k with
  | 0 => exact ⟨rfl, fun _ => rfl⟩
  | 1 => exact ⟨by decide, fun b => StubCode.store_eq b rsp (-96) rsp⟩
  | 2 => exact ⟨by decide, fun b => StubCode.store_eq b rsp (-208) rsp⟩
  | _ + 3 => exact ⟨by change 8 = (mov64mr rsp (-320) rsp).length; decide, fun b => StubCode.store_eq b rsp (-320) rsp⟩

/-- Direct scalar size and writer of one leaf case (including its `ret`). -/
@[inline] def partSize (byReg div : Bool) (c : Case) (bias disp : Int32) : Nat :=
  let _ := byReg
  5 + (if div then 11 else 0) + StubCode.aluRISize (Int32.ofInt c.cost) +
    opsSize bias disp c.ops 0 + wmSize (watermarkDepth c.ops) + 1

def partWrite (byReg div : Bool) (c : Case) (bias disp : Int32) (b : ByteArray) : ByteArray :=
  let b := StubCode.load b rbx rsp 40
  let b := if div then StubCode.divOne (StubCode.movI32 (StubCode.movRR b rax (nReg byReg)) rdx 0) (dReg byReg) else b
  let b := StubCode.aluRI b .sub r15 (Int32.ofInt c.cost)
  let b := opsWrite bias disp c.ops b
  let b := wmWrite b (watermarkDepth c.ops)
  StubCode.retW b

theorem part_writes (byReg div : Bool) (c : Case) (bias disp : Int32) :
    StubCode.Writes (partSize byReg div c bias disp) (partWrite byReg div c bias disp)
      (partBytes byReg div c bias disp ++ Trjitt.Emit.X64Encoder.ret) := by
  have hfp : StubCode.Writes 5 (fun b => StubCode.load b rbx rsp 40) fpBytes :=
    StubCode.Writes.loadRsp8 rbx 40 (by decide)
  have hdiv : StubCode.Writes (if div then 11 else 0)
      (fun b => if div then StubCode.divOne (StubCode.movI32 (StubCode.movRR b rax (nReg byReg)) rdx 0) (dReg byReg) else b)
      (if div then divBytes byReg else []) := by
    cases div
    · exact ⟨rfl, fun _ => rfl⟩
    · have h1 := (StubCode.Writes.movRR rax (nReg byReg)).seq ((StubCode.Writes.movI32 rdx 0).seq (StubCode.Writes.divOne (dReg byReg)))
      refine ⟨by cases byReg <;> decide, fun b => by simpa [divBytes, List.append_assoc] using h1.write b⟩
  have hcu := StubCode.Writes.aluRI .sub r15 (Int32.ofInt c.cost)
  have hops := ops_writes bias disp c.ops
  have hwm := wm_writes (watermarkDepth c.ops)
  have hret := StubCode.Writes.ret
  have hall := (((hfp.seq hdiv).seq hcu).seq hops).seq (hwm.seq hret)
  refine ⟨?_, ?_⟩
  · simpa [partSize, partBytes, Case.bytes, List.length_append, Nat.add_assoc] using hall.size
  · intro b
    simpa [partWrite, partBytes, Case.bytes, List.append_assoc] using hall.write b

@[inline] def splitSize (q : Plan) (bias disp : Int32) : Nat :=
  let smallSz := partSize q.byReg false q.small bias disp
  let divSz := partSize q.byReg true q.div bias disp
  let bothSz := divSz + smallSz
  let bigSz := 7 + guardSize 3 bothSz
  3 + StubCode.guardJccSize (bigSz - smallSz) + bigSz

def splitWrite (q : Plan) (bias disp : Int32) (b : ByteArray) : ByteArray :=
  let smallSz := partSize q.byReg false q.small bias disp
  let divSz := partSize q.byReg true q.div bias disp
  let bothSz := divSz + smallSz
  let bigSz := 7 + guardSize 3 bothSz
  let b := StubCode.aluRR b .cmp (nReg q.byReg) (dReg q.byReg)
  let b := StubCode.guardJccW b .b (bigSz - smallSz)
  let b := StubCode.shiftI (StubCode.movRR b rax (nReg q.byReg)) .shr rax 1
  let b := StubCode.aluRR b .cmp rax (dReg q.byReg)
  let b := StubCode.guardJccW b .b bothSz
  let b := partWrite q.byReg true q.div bias disp b
  partWrite q.byReg false q.small bias disp b

theorem split_writes (q : Plan) (bias disp : Int32) :
    StubCode.Writes (splitSize q bias disp) (splitWrite q bias disp) (splitPart q bias disp) := by
  have hs := part_writes q.byReg false q.small bias disp
  have hd := part_writes q.byReg true q.div bias disp
  have hboth := hd.seq hs
  have hbig0 := (StubCode.Writes.movRR rax (nReg q.byReg)).seq (StubCode.Writes.shiftI .shr rax 1)
  have hg := guard_writes (cc := .b) (StubCode.Writes.aluRR .cmp rax (dReg q.byReg)) hboth
  have hbig := hbig0.seq hg
  have hbigEq : (mov64rr rax (nReg q.byReg) ++ (shift64imm .shr rax 1 ++
      (alu64rr .cmp rax (dReg q.byReg) ++ (guardJcc .b (divPart q bias disp ++ smallPart q bias disp).length ++
        (divPart q bias disp ++ smallPart q bias disp))))).length =
      7 + guardSize 3 (partSize q.byReg true q.div bias disp + partSize q.byReg false q.small bias disp) := by
    have := hbig.size
    simpa [divPart, smallPart, guarded, List.length_append, Nat.add_assoc] using this.symm
  have hjTop : StubCode.Writes
      (StubCode.guardJccSize ((7 + guardSize 3 (partSize q.byReg true q.div bias disp + partSize q.byReg false q.small bias disp)) - partSize q.byReg false q.small bias disp))
      (fun b => StubCode.guardJccW b .b ((7 + guardSize 3 (partSize q.byReg true q.div bias disp + partSize q.byReg false q.small bias disp)) - partSize q.byReg false q.small bias disp))
      (guardJcc .b ((mov64rr rax (nReg q.byReg) ++ (shift64imm .shr rax 1 ++
        (alu64rr .cmp rax (dReg q.byReg) ++ (guardJcc .b (divPart q bias disp ++ smallPart q bias disp).length ++
          (divPart q bias disp ++ smallPart q bias disp))))).length - (smallPart q bias disp).length)) := by
    rw [hbigEq]; unfold smallPart; rw [← hs.size]
    exact StubCode.Writes.guardJcc .b _
  have hall := (StubCode.Writes.aluRR .cmp (nReg q.byReg) (dReg q.byReg)).seq (hjTop.seq hbig)
  refine ⟨?_, ?_⟩
  · simpa [splitSize, splitPart, divPart, smallPart, guarded, List.length_append, Nat.add_assoc] using hall.size
  · intro b
    simpa [splitWrite, splitPart, divPart, smallPart, guarded, List.append_assoc] using hall.write b

@[inline] def stubSizeFrom (byReg : Bool) (bound : Nat) (disp : Int32) (s0 : Nat) : Nat :=
  let s1 := guardSize (StubCode.aluRISize 0) s0
  let s2 := guardSize (StubCode.aluRISize 0) s1
  let s3 := guardSize (StubCode.aluRISize 0) s2
  let argsSz := guardSize (StubCode.aluRISize 0) s3
  let ptrSz := if byReg then argsSz else 5 + (StubCode.aluRISize disp + guardSize 3 argsSz)
  let depSz := 5 + guardSize (StubCode.aluRISize 61) ptrSz
  guardSize (StubCode.aluRISize (Int32.ofInt bound)) depSz

@[inline] def stubWriteFrom (byReg : Bool) (bound : Nat) (disp : Int32)
    (s0 : Nat) (w0 : ByteArray → ByteArray) (b : ByteArray) : ByteArray :=
  let s1 := guardSize (StubCode.aluRISize 0) s0
  let s2 := guardSize (StubCode.aluRISize 0) s1
  let s3 := guardSize (StubCode.aluRISize 0) s2
  let argsSz := guardSize (StubCode.aluRISize 0) s3
  let ptrSz := if byReg then argsSz else 5 + (StubCode.aluRISize disp + guardSize 3 argsSz)
  let depSz := 5 + guardSize (StubCode.aluRISize 61) ptrSz
  let b := StubCode.guardJccW (StubCode.aluRI b .cmp r15 (Int32.ofInt bound)) .l depSz
  let b := StubCode.load b rax rsp 48
  let b := StubCode.guardJccW (StubCode.aluRI b .cmp rax 61) .ae ptrSz
  let b := if byReg then b else
    let b := StubCode.load b rax rsp 40
    let b := StubCode.aluRI b .add rax disp
    StubCode.guardJccW (StubCode.aluRR b .cmp rax rdi) .ne argsSz
  let b := StubCode.guardJccW (StubCode.aluRI b .cmp (nHigh byReg) 0) .ne s3
  let b := StubCode.guardJccW (StubCode.aluRI b .cmp (dHigh byReg) 0) .ne s2
  let b := StubCode.guardJccW (StubCode.aluRI b .cmp (nReg byReg) 0) .e s1
  let b := StubCode.guardJccW (StubCode.aluRI b .cmp (dReg byReg) 0) .e s0
  w0 b

def stubBytesFrom (byReg : Bool) (bound : Nat) (disp : Int32) (l0 : List Byte) : List Byte :=
  let zero (r : X64Reg) (cc : X64Cond) := guarded (alu64ri32 .cmp r 0) cc
  let args := zero (nHigh byReg) .ne (zero (dHigh byReg) .ne (zero (nReg byReg) .e (zero (dReg byReg) .e l0)))
  let ptr := if byReg then args else mov64rm rax rsp 40 ++ (alu64ri32 .add rax disp ++ guarded (alu64rr .cmp rax rdi) .ne args)
  guarded (alu64ri32 .cmp r15 (Int32.ofInt bound)) .l (mov64rm rax rsp 48 ++ guarded (alu64ri32 .cmp rax 61) .ae ptr)

theorem stub_writes_from (byReg : Bool) (bound : Nat) (disp : Int32)
    {s0 : Nat} {w0 : ByteArray → ByteArray} {l0 : List Byte}
    (h0 : StubCode.Writes s0 w0 l0) :
    StubCode.Writes (stubSizeFrom byReg bound disp s0) (stubWriteFrom byReg bound disp s0 w0)
      (stubBytesFrom byReg bound disp l0) := by
  cases byReg
  · have h1 := guard_writes (cc := .e) (StubCode.Writes.aluRI .cmp (dReg false) 0) h0
    have h2 := guard_writes (cc := .e) (StubCode.Writes.aluRI .cmp (nReg false) 0) h1
    have h3 := guard_writes (cc := .ne) (StubCode.Writes.aluRI .cmp (dHigh false) 0) h2
    have hargs := guard_writes (cc := .ne) (StubCode.Writes.aluRI .cmp (nHigh false) 0) h3
    have hptr := (StubCode.Writes.loadRsp8 rax 40 (by decide)).seq
      ((StubCode.Writes.aluRI .add rax disp).seq
        (guard_writes (cc := .ne) (StubCode.Writes.aluRR .cmp rax rdi) hargs))
    have hdep := (StubCode.Writes.loadRsp8 rax 48 (by decide)).seq
      (guard_writes (cc := .ae) (StubCode.Writes.aluRI .cmp rax 61) hptr)
    exact guard_writes (cc := .l) (StubCode.Writes.aluRI .cmp r15 (Int32.ofInt bound)) hdep
  · have h1 := guard_writes (cc := .e) (StubCode.Writes.aluRI .cmp (dReg true) 0) h0
    have h2 := guard_writes (cc := .e) (StubCode.Writes.aluRI .cmp (nReg true) 0) h1
    have h3 := guard_writes (cc := .ne) (StubCode.Writes.aluRI .cmp (dHigh true) 0) h2
    have hargs := guard_writes (cc := .ne) (StubCode.Writes.aluRI .cmp (nHigh true) 0) h3
    have hdep := (StubCode.Writes.loadRsp8 rax 48 (by decide)).seq
      (guard_writes (cc := .ae) (StubCode.Writes.aluRI .cmp rax 61) hargs)
    exact guard_writes (cc := .l) (StubCode.Writes.aluRI .cmp r15 (Int32.ofInt bound)) hdep

def stubSize (q : Plan) (bias disp : Int32) : Nat :=
  stubSizeFrom q.byReg q.bound disp (splitSize q bias disp)

def stubWrite (q : Plan) (bias disp : Int32) (b : ByteArray) : ByteArray :=
  stubWriteFrom q.byReg q.bound disp (splitSize q bias disp) (splitWrite q bias disp) b

theorem stub_writes (q : Plan) (bias disp : Int32) :
    StubCode.Writes (stubSize q bias disp) (stubWrite q bias disp) (stubBytes q bias disp) :=
  stub_writes_from q.byReg q.bound disp (split_writes q bias disp)

#trjitt_verify_axioms stub_writes

def Plan.opCount (q : Plan) : Nat := q.div.ops.length + q.small.ops.length

/-! ### Sizes -/

theorem memRM_size (r : Nat) (b : X64Reg) (v : Int32) : (encodeMemRM r b v).length ≤ 6 := by
  unfold encodeMemRM
  have hle4 : (le32i v).length = 4 := by simp [le32i, le32]
  dsimp only
  split
  · split <;> simp
  · split
    · split <;> simp
    · split <;> simp [hle4]

theorem alu64ri_size (op : X64AluOp) (r : X64Reg) (v : Int32) : (alu64ri32 op r v).length ≤ 7 := by
  unfold alu64ri32
  split
  · exact (by decide : 4 ≤ 7)
  · exact Nat.le_refl 7

theorem jcc_size (cc : X64Cond) (n : Nat) : (guardJcc cc n).length ≤ 6 := by
  unfold guardJcc
  split
  · exact (by decide : 2 ≤ 6)
  · exact Nat.le_refl 6

theorem op_size (bias d : Int32) (o : Op) : (o.bytes bias d).length ≤ 10 := by
  cases o with
  | mov a b => exact (by decide : 3 ≤ 10)
  | imm r v =>
    change (immBytes r v).length ≤ 10
    unfold immBytes
    split
    · unfold mov32ri rexOpt
      simp only [List.length_append]
      have : (le32 v.toUInt32).length = 4 := rfl
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
    · exact Nat.le_refl 10
  | alu op a b => cases op <;> first | exact (by decide : 4 ≤ 10) | exact (by decide : 3 ≤ 10)
  | add r v => exact Nat.le_trans (alu64ri_size ..) (by decide)
  | shr r n => exact (by decide : 4 ≤ 10)
  | clz r x => exact (by decide : 8 ≤ 10)
  | neg r => exact (by decide : 3 ≤ 10)
  | shift l r => exact (by decide : 3 ≤ 10)
  | put c r =>
    change (mov64mr rbp _ r).length ≤ 10
    simp only [mov64mr, List.length_append, List.length_cons, List.length_nil]
    have := memRM_size r.val rbp (cellDisp bias d c)
    omega

theorem ops_size (bias d : Int32) (l : List Op) : (opsBytes bias d l).length ≤ 10 * l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons o l ih =>
    unfold opsBytes at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := op_size bias d o
    omega

theorem watermarkDepth_le (ops : List Op) : watermarkDepth ops ≤ 3 := by
  induction ops with
  | nil => exact Nat.zero_le _
  | cons o os ih =>
    cases o with
    | put c s =>
      cases c with
      | out _ => exact ih
      | frame _ => exact Nat.min_le_left ..
    | _ => exact ih

theorem watermark_size (k : Nat) : (watermark k).length ≤ 8 := by
  match k with
  | 0 => exact Nat.zero_le _
  | 1 => exact (by decide : (mov64mr rsp (-96) rsp).length ≤ 8)
  | 2 => exact (by decide : (mov64mr rsp (-208) rsp).length ≤ 8)
  | _ + 3 => exact (by decide : (mov64mr rsp (-320) rsp).length ≤ 8)

private theorem sym_cells {F : Facts} {h h' : Host} {l l' : Cells} {o : Op}
    (hs : sym F h l o = some (h', l')) :
    l' = l ∨ ∃ c s, o = .put c s ∧ l' = l ++ [(c, h s)] := by
  cases o <;> simp only [sym] at hs <;> split at hs <;> try (cases hs; done)
  · cases hs; exact .inl rfl
  · cases hs; exact .inl rfl
  · obtain ⟨_, _, h2⟩ := Option.map_eq_some_iff.mp hs; cases h2; exact .inl rfl
  · cases hs; exact .inl rfl
  · obtain ⟨_, _, h2⟩ := Option.map_eq_some_iff.mp hs; cases h2; exact .inl rfl
  · cases hs; exact .inl rfl
  · cases hs; exact .inl rfl
  · obtain ⟨_, _, h2⟩ := Option.map_eq_some_iff.mp hs; cases h2; exact .inl rfl
  · cases hs; exact .inr ⟨_, _, rfl, rfl⟩

/-- Every frame cell emitted by `symAll` (within the 3-frame window `i < 12288`) is covered by
    `watermarkDepth ops`. -/
theorem watermarkDepth_covers_aux {F : Facts} {h h' : Host} {l l' : Cells} {ops : List Op}
    (hs : symAll F h l ops = some (h', l')) {i : Nat} {v : T}
    (hi : i < 12288) (hm : (.frame i, v) ∈ l') (h0 : (.frame i, v) ∉ l) :
    i / 4096 + 1 ≤ watermarkDepth ops := by
  induction ops generalizing h l with
  | nil =>
    simp only [symAll, Option.some.injEq, Prod.mk.injEq] at hs
    cases hs.2
    exact absurd hm h0
  | cons o os ih =>
    simp only [symAll] at hs
    cases h1 : sym F h l o with
    | none => rw [h1] at hs; cases hs
    | some p =>
      rcases p with ⟨h1', l1'⟩
      rw [h1] at hs
      rcases sym_cells h1 with hl | ⟨c, s, rfl, hl⟩
      · have hrec := ih hs (hl ▸ h0)
        cases o with
        | put c s =>
          cases c with
          | out _ => exact hrec
          | frame j =>
            unfold watermarkDepth
            omega
        | _ => exact hrec
      · rw [hl] at hs
        cases c with
        | out j =>
          have hnot : (.frame i, v) ∉ l ++ [(Cell.out j, h s)] := by
            simp [List.mem_append, h0]
          exact ih hs hnot
        | frame j =>
          by_cases hmem : (.frame i, v) ∈ l ++ [(Cell.frame j, h s)]
          · simp only [List.mem_append, List.mem_singleton, h0, false_or, Prod.mk.injEq, Cell.frame.injEq] at hmem
            obtain ⟨rfl, _⟩ := hmem
            unfold watermarkDepth
            omega
          · have hrec := ih hs hmem
            unfold watermarkDepth
            omega

theorem watermarkDepth_covers {F : Facts} {h h' : Host} {l' : Cells} {ops : List Op}
    (hs : symAll F h [] ops = some (h', l')) {i : Nat} {v : T}
    (hi : i < 12288) (hm : (.frame i, v) ∈ l') :
    i / 4096 + 1 ≤ watermarkDepth ops :=
  watermarkDepth_covers_aux hs hi hm (by simp)

#trjitt_verify_axioms watermarkDepth_le
#trjitt_verify_axioms watermark_size
#trjitt_verify_axioms watermarkDepth_covers

theorem part_size (byReg dv : Bool) (c : Case) (bias d : Int32) : (partBytes byReg dv c bias d).length ≤ 31 + 10 * c.ops.length := by
  unfold partBytes Case.bytes
  simp only [List.length_append]
  have h1 : fpBytes.length = 5 := by decide
  have h2 : (if dv then divBytes byReg else []).length ≤ 11 := by cases dv <;> cases byReg <;> decide
  have h3 := alu64ri_size .sub r15 (Int32.ofInt c.cost)
  have h4 := ops_size bias d c.ops
  have h5 := watermark_size (watermarkDepth c.ops)
  omega

theorem guarded_size (test rest : List Byte) (cc : X64Cond) : (guarded test cc rest).length ≤ test.length + 6 + rest.length := by
  unfold guarded
  rw [List.length_append, List.length_append]
  have := jcc_size cc rest.length
  omega

theorem stub_size (q : Plan) (bias d : Int32) : (stubBytes q bias d).length ≤ 200 + 10 * q.opCount := by
  have a1 := part_size q.byReg true q.div bias d
  have a2 := part_size q.byReg false q.small bias d
  have hs : (splitPart q bias d).length ≤ 90 + 10 * q.opCount := by
    unfold splitPart divPart smallPart Plan.opCount
    dsimp only
    simp only [List.length_append]
    have j1 := jcc_size .b (partBytes q.byReg true q.div bias d ++ Trjitt.Emit.X64Encoder.ret ++ (partBytes q.byReg false q.small bias d ++ Trjitt.Emit.X64Encoder.ret)).length
    have m (x y) : (mov64rr x y).length = 3 := rfl
    have c (x y) : (alu64rr .cmp x y).length = 3 := rfl
    have s : (shift64imm .shr rax 1).length = 4 := rfl
    have r : Trjitt.Emit.X64Encoder.ret.length = 1 := rfl
    simp only [List.length_append, m, c, s, r] at j1 ⊢
    have j2 := fun n => jcc_size .b n
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (j2 _) _) _) ?_
    omega
  have z (r : X64Reg) (cc : X64Cond) (rest : List Byte) : (guarded (alu64ri32 .cmp r 0) cc rest).length ≤ 13 + rest.length := by
    have := guarded_size (alu64ri32 .cmp r 0) rest cc
    have := alu64ri_size .cmp r 0
    omega
  unfold stubBytes
  dsimp only
  have b1 := z (dReg q.byReg) .e (splitPart q bias d)
  have b2 := z (nReg q.byReg) .e (guarded (alu64ri32 .cmp (dReg q.byReg) 0) .e (splitPart q bias d))
  have b3 := z (dHigh q.byReg) .ne (guarded (alu64ri32 .cmp (nReg q.byReg) 0) .e (guarded (alu64ri32 .cmp (dReg q.byReg) 0) .e (splitPart q bias d)))
  have b4 := z (nHigh q.byReg) .ne (guarded (alu64ri32 .cmp (dHigh q.byReg) 0) .ne (guarded (alu64ri32 .cmp (nReg q.byReg) 0) .e (guarded (alu64ri32 .cmp (dReg q.byReg) 0) .e (splitPart q bias d))))
  generalize guarded (alu64ri32 .cmp (nHigh q.byReg) 0) .ne _ = args at b4 ⊢
  have hp : (if q.byReg then args else mov64rm rax rsp 40 ++ (alu64ri32 .add rax d ++ guarded (alu64rr .cmp rax rdi) .ne args)).length ≤ 21 + args.length := by
    split
    · omega
    · rw [List.length_append, List.length_append]
      have h1 : (mov64rm rax rsp 40).length = 5 := by decide
      have h2 := alu64ri_size .add rax d
      have h3 := guarded_size (alu64rr .cmp rax rdi) args .ne
      have h4 : (alu64rr .cmp rax rdi).length = 3 := rfl
      omega
  generalize (if q.byReg then args else _) = ptr at hp ⊢
  have c1 := guarded_size (alu64ri32 .cmp rax 61) ptr .ae
  have c2 := alu64ri_size .cmp rax 61
  have c3 := guarded_size (alu64ri32 .cmp r15 (Int32.ofInt q.bound)) (mov64rm rax rsp 48 ++ guarded (alu64ri32 .cmp rax 61) .ae ptr) .l
  have c4 := alu64ri_size .cmp r15 (Int32.ofInt q.bound)
  rw [List.length_append] at c3
  have h1 : (mov64rm rax rsp 48).length = 5 := by decide
  omega

def eligible (ir : PackedIrProg) (q : Plan) (bias : Nat) (d : Int32) : Bool :=
  bias ≤ 3968 && !ir.version.manualStackFrameBump && !ir.cfg.enableStackFrameGaps && ir.cfg.stackFrameSize == 4096 &&
  ir.cfg.maxCallDepth == 64 && decide (-4096 ≤ d.toInt ∧ d.toInt ≤ -16) &&
  decide (q.opCount ≤ 160)

/-- The code of the stub for callee `f`, empty where there is no plan. The bound is that of `eligible`. -/
def shared (ts : List (Nat × Plan)) (bias f : Nat) (d : Int32) : List Byte :=
  match ts.lookup f with
  | none => []
  | some q => if q.opCount ≤ 160 then stubBytes q (Int32.ofInt bias) d else []

theorem shared_size (ts : List (Nat × Plan)) (bias f : Nat) (d : Int32) : (shared ts bias f d).length ≤ 1800 := by
  unfold shared
  split
  · exact Nat.zero_le _
  · split
    · rename_i q _ h
      exact Nat.le_trans (stub_size q _ d) (by omega)
    · exact Nat.zero_le _

/-- A call that may take the shared stub, with the displacement of its output from the caller's `r10`.
    Where results come back in registers any displacement will do. -/
def site (ir : PackedIrProg) (ts : List (Nat × Plan)) (bias : Nat) (start : Option Nat) (pc f : Nat) : Option (Plan × Int32) :=
  match start with
  | none => none
  | some first => match ts.lookup f with
    | none => none
    | some q =>
      let d := if q.byReg then (-16 : Int32) else match (X64MemCall.valuesAt ir first pc)[1]! with
        | .frame o => Int32.ofInt o
        | _ => 0
      if eligible ir q bias d then some (q, d) else none

end Trjitt.Backend.X64FundedDiv64
