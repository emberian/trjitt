-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Ir.SlotSpecBehind
import Trjitt.Decompile.Multi3Packed

/-!
# Exact call summaries for prepared prefixes

Compile the opened packed slots directly. Substitute the arithmetic of a straight-line
segment into the expressions for its final register writes. Resolve control flow and
share joins ahead of execution, retaining ordered memory effects and actual tests.
There is one lookup per direct call. A hit costs the selected expression and effect
path, bounded by fixed compiler limits. Memory operations retain their usual costs.
A success witnesses a stretch of the *template* interpreter, including the raw
marker bytes, all provenance (even on unmarked bytes) and the skipped-call log.
-/

set_option autoImplicit false

namespace Trjitt.Ir.SlotSpecFast.Intrinsics
open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
open Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize
set_option linter.deprecated false

variable {P : PackedIrProg} {a b d : Trail} {n m : Nat}

/-- A syscall-free fragment, composable even when a later step fails. -/
private def Runs (P : PackedIrProg) (a : Trail) (n : Nat) (b : Trail) : Prop :=
  ∀ c allow M tail out,
    skipRun c allow M P (n + tail) a = skipRun c allow M P tail b ∧
    skippedCalls c allow M P (n + tail) a out = skippedCalls c allow M P tail b out

private theorem Runs.refl : Runs P a 0 a := fun _ _ _ _ _ => by simp

private theorem Runs.trans (h : Runs P a n b) (g : Runs P b m d) : Runs P a (n + m) d := by
  intro c allow M tail out
  rw [Nat.add_assoc]
  exact ⟨(h c allow M _ out).1.trans (g c allow M _ out).1,
    (h c allow M _ out).2.trans (g c allow M _ out).2⟩

private theorem one {op : IrOpView} (hp : a.t.pc < P.numSlots) (ho : P.getSlot a.t.pc = op)
    (ns : ∀ h, op ≠ .callSyscall h) (ok : mayStop a.T op = false)
    {t : VmState} {T : Marks} (step : ∀ M, cstepOp M P op a.t a.T = some (t, T)) :
    Runs P a 1 ⟨t, T, provStep P op a.t a.T a.S, a.k + 1⟩ := by
  intro c allow M tail out
  have r : recordSkippedCall c P a out = out := by
    rw [recordSkippedCall, ho]
    cases op <;> first | rfl | exact absurd rfl (ns _)
  have s : skipStep c allow M P a = some ⟨t, T, provStep P op a.t a.T a.S, a.k + 1⟩ := by
    cases a
    simp only [skipStep, hp, ↓reduceIte, ho]
    cases op <;> first | exact absurd rfl (ns _) | simp only [ok, Bool.false_eq_true, ↓reduceIte, step, Option.map_some]
  rw [Nat.add_comm 1, skipRun, skippedCalls, s, r]
  exact ⟨rfl, rfl⟩

/-! ## Substitution into the eleven outputs of an arithmetic segment -/

private structure Cell where
  v : UInt64
  tag : UInt8
  src : Srcs

private def read (a : Trail) (i : Nat) : Cell :=
  ⟨a.t.regs[i]!, a.T.regs.get! i, a.S.regs.getD i #[]⟩

private def put (a : Trail) (i : Nat) (x : Cell) : Trail :=
  ⟨{ a.t with regs := a.t.regs.set! i x.v, pc := a.t.pc + 1 },
   { a.T with regs := a.T.regs.set! i x.tag }, { a.S with regs := a.S.regs.set! i x.src }, a.k + 1⟩

private def normal (a : Trail) : Prop :=
  a.t.regs.size = 11 ∧ a.T.regs.size = 16 ∧ a.S.regs.size = 11

private instance (a : Trail) : Decidable (normal a) := by unfold normal; infer_instance

/-- Keep the padding too. Mark bytes are not assumed to be normalized booleans. -/
@[inline] private def emit (a : Trail) (n : Nat) (f : Nat → Cell) : Trail :=
  let r0 := f 0; let r1 := f 1; let r2 := f 2; let r3 := f 3; let r4 := f 4
  let r5 := f 5; let r6 := f 6; let r7 := f 7; let r8 := f 8; let r9 := f 9; let r10 := f 10
  let t := a.T.regs
  ⟨{ a.t with regs := #[r0.v, r1.v, r2.v, r3.v, r4.v, r5.v, r6.v, r7.v, r8.v, r9.v, r10.v],
              pc := a.t.pc + n },
   { a.T with regs := ⟨#[r0.tag, r1.tag, r2.tag, r3.tag, r4.tag, r5.tag, r6.tag, r7.tag, r8.tag, r9.tag,
                       r10.tag, t.get! 11, t.get! 12, t.get! 13, t.get! 14, t.get! 15]⟩ },
   { a.S with regs := #[r0.src, r1.src, r2.src, r3.src, r4.src, r5.src, r6.src, r7.src, r8.src,
                         r9.src, r10.src] }, a.k + n⟩

private theorem emit_read (h : normal a) : emit a 0 (read a) = a := by
  rcases a with ⟨⟨⟨v⟩, _, _, _, _, _, _, _, _, _⟩, ⟨⟨⟨t⟩⟩, _, _, _, _, _⟩, ⟨⟨s⟩, _, _, _, _, _⟩, k⟩
  obtain ⟨hv, ht, hs⟩ := h
  match v, t, s, hv, ht, hs with
  | [_,_,_,_,_,_,_,_,_,_,_], [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_],
    [_,_,_,_,_,_,_,_,_,_,_], _, _, _ => rfl

private theorem read_emit (a : Trail) (n : Nat) (f : Nat → Cell) (i : Nat) (hi : i < 11) :
    read (emit a n f) i = f i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | i + 11 => omega

private theorem put_emit (a : Trail) (n : Nat) (f : Nat → Cell) (i : Nat) (hi : i < 11) (x : Cell) :
    put (emit a n f) i x = emit a (n+1) (fun j => if i = j then x else f j) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | i + 11 => omega

private def alu (v : Version) (op : AluOp) (imm : Bool) (x y : Cell) : Cell :=
  ⟨(evalAlu64 v op imm x.v y.v).getD 0,
   if ((!isMovOp op && x.tag != 0) || y.tag != 0) then 1 else 0,
   if isMovOp op then y.src else #[]⟩

private theorem imm_run {op : AluOp} {r : Reg} {i : Int32} (hp : a.t.pc < P.numSlots)
    (ho : P.getSlot a.t.pc = .alu64Imm op r i) (hd : r.toNat < 11) (ht : aluTotal64 op) :
    Runs P a 1 (put a r.toNat (alu P.version op true (read a r.toNat) ⟨sext32To64 i, 0, #[]⟩)) := by
  obtain ⟨x, hx⟩ := evalAlu64_total P.version op true (a.t.getReg r) (sext32To64 i) ht
  have hs := one (a := a) hp ho (by intro; simp) (by simp [mayStop, ht])
    (t := { a.t.setReg r x with pc := a.t.pc + 1 })
    (T := a.T.setReg r ((!isMovOp op && a.T.reg r) || false))
    (fun _ => by simp only [cstepOp, hd, ↓reduceIte, hx])
  unfold VmState.getReg at hx
  simp only [put, alu, read, hx, Option.getD_some, provStep, Prov.setReg, Marks.setReg, Marks.reg,
    VmState.setReg, bne_self_eq_false, ite_self] at hs ⊢; exact hs

private theorem reg_prov (P : PackedIrProg) (op : AluOp) (r s : Reg) (a : Trail) (hs : s.toNat < 11) :
    provStep P (.alu64Reg op r s) a.t a.T a.S =
      a.S.setReg r (if isMovOp op then (read a s.toNat).src else #[]) := by
  cases op <;> simp [provStep, isMovOp, read, Prov.reg, hs]

private theorem reg_run {op : AluOp} {r s : Reg} (hp : a.t.pc < P.numSlots)
    (ho : P.getSlot a.t.pc = .alu64Reg op r s) (hd : r.toNat < 11) (hs : s.toNat < 11)
    (ht : aluTotal64 op) :
    Runs P a 1 (put a r.toNat (alu P.version op false (read a r.toNat) (read a s.toNat))) := by
  obtain ⟨x, hx⟩ := evalAlu64_total P.version op false (a.t.getReg r) (a.t.getReg s) ht
  have h := one (a := a) hp ho (by intro; simp) (by simp [mayStop, ht])
    (t := { a.t.setReg r x with pc := a.t.pc + 1 })
    (T := a.T.setReg r ((!isMovOp op && a.T.reg r) || a.T.reg s))
    (fun _ => by simp only [cstepOp, hd, ↓reduceIte, hx])
  unfold VmState.getReg at hx
  simp only [put, alu, read, hx, Option.getD_some, reg_prov _ _ _ _ _ hs, Prov.setReg,
    Marks.setReg, Marks.reg, VmState.setReg] at h ⊢; exact h

/-- Bound substitution cost as well as source length. Fan-out can otherwise make
    even a short series of doublings exponential. -/
private inductive Term where
  | arg (i : Nat)
  | lit (v : UInt64)
  | copy (x : Term)
  | bin (ver : Version) (fn : AluOp) (imm : Bool) (x y : Term)

private def scalar (v : Version) (op : AluOp) (imm : Bool) (x y : UInt64) : UInt64 :=
  (evalAlu64 v op imm x y).getD 0

/-- The total operations in the helpers do not need to allocate Option boxes. -/
@[inline] private def unboxed (v : Version) (op : AluOp) (imm : Bool) (x y : UInt64) : UInt64 :=
  match op with
  | .add => x + y
  | .sub => if imm && v.swapSubImm then y - x else x - y
  | .mul => x * y
  | .or => x ||| y
  | .and => x &&& y
  | .lsh => x <<< (y &&& 63)
  | .rsh => x >>> (y &&& 63)
  | .xor => x ^^^ y
  | .neg => 0 - x
  | .mov => y
  | _ => (evalAlu64 v op imm x y).getD 0

@[csimp] private theorem scalar_eq : scalar = unboxed := by
  funext v op imm x y
  cases op <;> first | rfl | (simp only [scalar, unboxed, evalAlu64]; split <;> rfl)

private def Term.val (a : @& Trail) : @& Term → UInt64
  | .arg i => a.t.regs[i]!
  | .lit v => v
  | .copy x => x.val a
  | .bin v op imm x y => scalar v op imm (x.val a) (y.val a)

private def Term.tag (a : @& Trail) : @& Term → UInt8
  | .arg i => a.T.regs.get! i
  | .lit _ => 0
  | .copy x => if x.tag a != 0 then 1 else 0
  | .bin _ op _ x y => if ((!isMovOp op && x.tag a != 0) || y.tag a != 0) then 1 else 0

private def Term.src (a : @& Trail) : @& Term → Srcs
  | .arg i => a.S.regs.getD i #[]
  | .lit _ => #[]
  | .copy x => x.src a
  | .bin _ op _ _ y => if isMovOp op then y.src a else #[]

@[inline] private def Term.cell (a : @& Trail) (x : @& Term) : Cell :=
  ⟨x.val a, x.tag a, x.src a⟩

private structure Expr where
  work : Nat
  term : Term

private def Expr.eval (x : Expr) (a : Trail) : Cell := x.term.cell a

private def binary (v : Version) (op : AluOp) (imm : Bool) (x y : Expr) : Expr :=
  if op = .mov then ⟨y.work, .copy y.term⟩
  else ⟨x.work + y.work + 1, .bin v op imm x.term y.term⟩

private theorem binary_eq (v : Version) (op : AluOp) (imm : Bool) (x y : Expr) (a : Trail) :
    (binary v op imm x y).eval a = alu v op imm (x.eval a) (y.eval a) := by
  unfold binary
  split
  · subst op; rfl
  · rfl

private structure Segment (P : PackedIrProg) (pc : Nat) where
  len : Nat
  file : Nat → Expr
  good : ∀ a, normal a → a.t.pc = pc → Runs P a len (emit a len (fun i => (file i).eval a))

variable {pc : Nat}

private def start (P : PackedIrProg) (pc : Nat) : Segment P pc :=
  ⟨0, fun i => ⟨1, .arg i⟩, fun a h _ => by
    change Runs P a 0 (emit a 0 (read a))
    rw [emit_read h]; exact .refl⟩

private def append (s : Segment P pc) (i : Nat) (hi : i < 11) (e : Expr)
    (h : ∀ a, normal a → a.t.pc = pc →
      let b := emit a s.len (fun j => (s.file j).eval a)
      Runs P b 1 (put b i (e.eval a))) : Segment P pc :=
  ⟨s.len + 1, fun j => if i = j then e else s.file j, fun a ha hp => by
    have g := (s.good a ha hp).trans (h a ha hp)
    rw [put_emit _ _ _ _ hi] at g
    simpa only [apply_ite (fun e : Expr => e.eval a)] using g⟩

private def extendSeg (s : Segment P pc) : Option (Segment P pc) :=
  if hp : pc + s.len < P.numSlots then
    match ho : P.getSlot (pc + s.len) with
    | .alu64Imm op r i =>
      if h : r.toNat < 11 ∧ aluTotal64 op = true then
        let e := binary P.version op true (s.file r.toNat) ⟨1, .lit (sext32To64 i)⟩
        if e.work > 20 then none else some (append s r.toNat h.1 e (by
          intro a _ ha b
          have hb : b.t.pc = pc + s.len := congrArg (· + s.len) ha
          have g := imm_run (a := b) (by rw [hb]; exact hp) (by rw [hb]; exact ho) h.1 h.2
          unfold b at g ⊢
          rw [read_emit _ _ _ _ h.1] at g
          simp only [e, binary_eq]; exact g))
      else none
    | .alu64Reg op r u =>
      if h : r.toNat < 11 ∧ u.toNat < 11 ∧ aluTotal64 op = true then
        let e := binary P.version op false (s.file r.toNat) (s.file u.toNat)
        if e.work > 20 then none else some (append s r.toNat h.1 e (by
          intro a _ ha b
          have hb : b.t.pc = pc + s.len := congrArg (· + s.len) ha
          have g := reg_run (a := b) (by rw [hb]; exact hp) (by rw [hb]; exact ho) h.1 h.2.1 h.2.2
          unfold b at g ⊢
          rw [read_emit _ _ _ _ h.1, read_emit _ _ _ _ h.2.1] at g
          simp only [e, binary_eq]; exact g))
      else none
    | _ => none
  else none

private def gather : Nat → Segment P pc → Segment P pc
  | 0, s => s
  | k + 1, s => match extendSeg s with
    | some s' => gather k s'
    | none => s

/-! ## Acyclic effect programs -/

/-- Discovery subtracts missing bytes before each store and counts replacements
    afterwards. Replay needs no accounting. Neither can modify the trail. -/
structure Count where
  remaining : Nat
  add : Trail → Nat

abbrev Watch := IrOpView → Trail → Nat → Count

def ignoreWrites : Watch := fun _ _ n => ⟨n, fun _ => 0⟩

structure Hit where
  steps : Nat
  trail : Trail
  missing : Nat

/-- Stop on a genuine interpreter failure. An unsupported edge, shape or budget
    instead hands the last successful state back to the scalar loop. In particular,
    no caller has to keep the original stack alive across a successful store. -/
private def Valid (P : PackedIrProg) (a : Trail) (fuel : Nat) : Option Hit → Prop
  | none => ∀ c allow M, skipRun c allow M P fuel a = none
  | some h => h.steps ≤ fuel ∧ Runs P a h.steps h.trail

private def joinHit (n : Nat) (r : Option Hit) : Option Hit :=
  r.map fun h => { h with steps := n + h.steps }

private theorem Valid.join {x : Hit} {r : Option Hit} (hx : Valid P a n (some x))
    (hr : Valid P x.trail (n-x.steps) r) : Valid P a n (joinHit x.steps r) := by
  obtain ⟨hl, hs⟩ := hx
  cases r with
  | none =>
    intro c allow M
    have e := (hs c allow M (n-x.steps) (ByteArray.empty, 0)).1
    rw [Nat.add_sub_of_le hl] at e
    exact e.trans (hr c allow M)
  | some h =>
    obtain ⟨hb, hh⟩ := hr
    exact ⟨show x.steps + h.steps ≤ n by omega, hs.trans hh⟩

private def ordinary : IrOpView → Bool
  | .stx .. | .ldx .. | .lddw .. | .alu64Reg .. | .alu64Imm ..
  | .ja .. | .jcc64Reg .. | .jcc64Imm .. | .callImm .. | .exit => true
  | _ => false

private theorem independent (op : IrOpView) (h : ordinary op) (a : Trail) (P : PackedIrProg) (M : SysModel) :
    cstepOp M P op a.t a.T = cstepOp .stop P op a.t a.T := by
  cases op <;> first | rfl | cases h

private theorem scalar_effect (P : PackedIrProg) (op : IrOpView) (h : ordinary op)
    (hp : a.t.pc < P.numSlots) (ho : P.getSlot a.t.pc = op) (c : SyscallCfg)
    (allow : UInt32 → Bool) (M : SysModel) :
    skipStep c allow M P a =
      if mayStop a.T op then none else
      (cstepOp .stop P op a.t a.T).map fun p =>
        ⟨p.1, p.2, provStep P op a.t a.T a.S, a.k + 1⟩ := by
  cases a
  simp only [skipStep, hp, ↓reduceIte, ho]
  cases op <;> first | rfl | cases h

private structure Outputs where
  r0 : Term
  r1 : Term
  r2 : Term
  r3 : Term
  r4 : Term
  r5 : Term
  r6 : Term
  r7 : Term
  r8 : Term
  r9 : Term
  r10 : Term

/-- Only materialize changed outputs. Evaluate all of them against the old
    file before consuming it, so all three register arrays can update in place. -/
@[inline] private def delta (a : @& Trail) (i : Nat) (e : @& Term) : Option Cell :=
  match e with
  | .arg j => if i = j then none else some (read a j)
  | _ => some (e.cell a)

private theorem delta_get (a : Trail) (i : Nat) (e : Term) :
    (delta a i e).getD (read a i) = e.cell a := by
  cases e <;> try rfl
  simp only [delta]
  split <;> subst_vars <;> rfl

@[inline] private def commit (a : Trail) (i : Nat) (x : Option Cell) : Trail :=
  match x with
  | none => a
  | some y =>
    ⟨{ a.t with regs := a.t.regs.set! i y.v },
     { a.T with regs := a.T.regs.set! i y.tag }, { a.S with regs := a.S.regs.set! i y.src }, a.k⟩

private theorem commit_emit (a : Trail) (n : Nat) (f : Nat → Cell) (i : Nat) (hi : i < 11)
    (x : Option Cell) :
    commit (emit a n f) i x = emit a n (fun j => if i = j then x.getD (f i) else f j) := by
  cases x with
  | none =>
    have e : (fun j => if i = j then f i else f j) = f := by
      funext j; split <;> subst_vars <;> rfl
    simp only [commit, Option.getD_none, e]
  | some y =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    | i + 11 => omega

@[inline] private def tick (a : Trail) (n : Nat) : Trail :=
  { a with t := { a.t with pc := a.t.pc + n }, k := a.k + n }

private theorem tick_eq (h : normal a) (n : Nat) : tick a n = emit a n (read a) := by
  calc
    _ = tick (emit a 0 (read a)) n := by rw [emit_read h]
    _ = _ := rfl

private def Outputs.eval (r : @& Outputs) (n : Nat) (a : Trail) : Trail :=
  let x0 := delta a 0 r.r0
  let x1 := delta a 1 r.r1
  let x2 := delta a 2 r.r2
  let x3 := delta a 3 r.r3
  let x4 := delta a 4 r.r4
  let x5 := delta a 5 r.r5
  let x6 := delta a 6 r.r6
  let x7 := delta a 7 r.r7
  let x8 := delta a 8 r.r8
  let x9 := delta a 9 r.r9
  let x10 := delta a 10 r.r10
  let b := tick a n
  let b := commit b 0 x0
  let b := commit b 1 x1
  let b := commit b 2 x2
  let b := commit b 3 x3
  let b := commit b 4 x4
  let b := commit b 5 x5
  let b := commit b 6 x6
  let b := commit b 7 x7
  let b := commit b 8 x8
  let b := commit b 9 x9
  let b := commit b 10 x10
  b

private theorem outputs_eq (s : Segment P pc) (h : normal a) :
    let f := fun i => (s.file i).term
    let r := Outputs.mk (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10)
    r.eval s.len a = emit a s.len (fun i => (s.file i).eval a) := by
  dsimp only [Outputs.eval]
  rw [tick_eq h]
  simp only [commit_emit _ _ _ _ (by decide : 0 < 11), commit_emit _ _ _ _ (by decide : 1 < 11),
    commit_emit _ _ _ _ (by decide : 2 < 11), commit_emit _ _ _ _ (by decide : 3 < 11),
    commit_emit _ _ _ _ (by decide : 4 < 11), commit_emit _ _ _ _ (by decide : 5 < 11),
    commit_emit _ _ _ _ (by decide : 6 < 11), commit_emit _ _ _ _ (by decide : 7 < 11),
    commit_emit _ _ _ _ (by decide : 8 < 11), commit_emit _ _ _ _ (by decide : 9 < 11),
    commit_emit _ _ _ _ (by decide : 10 < 11), Nat.reduceEqDiff, ↓reduceIte, delta_get]
  rfl

/-- Store a first-order DAG. Published C ABI handles are shared across threads,
    so walking closure environments here would entail atomic reference counts. -/
private inductive Body where
  | stop
  | calc (pc len : Nat) (r : Outputs)
  | effect (pc : Nat) (op : IrOpView)
  | seq (x y : Body)
  | branch (x : Body) (target : Nat) (yes no : Body)

@[inline] private def watchStore (w : Watch) (op : IrOpView) (a : Trail) (k : Nat) : Count :=
  match op with
  | .stx .. => w op a k
  | _ => ⟨k, fun _ => 0⟩

private def Body.run (P : @& PackedIrProg) (w : @& Watch) (k n : Nat) (a : Trail) : @& Body → Option Hit
  | .stop => some ⟨0, a, k⟩
  | .calc pc len r =>
    if normal a ∧ a.t.pc = pc ∧ len ≤ n then some ⟨len, r.eval len a, k⟩ else some ⟨0, a, k⟩
  | .effect pc op =>
    if a.t.pc = pc ∧ 0 < n then
      if mayStop a.T op then none else
      let count := watchStore w op a k
      let S := provStep P op a.t a.T a.S
      (cstepOp .stop P op a.t a.T).map fun p =>
        let b : Trail := ⟨p.1, p.2, S, a.k + 1⟩
        ⟨1, b, count.remaining + count.add b⟩
    else some ⟨0, a, k⟩
  | .seq x y =>
    match x.run P w k n a with
    | none => none
    | some u =>
      if u.steps = 0 then some u else
      joinHit u.steps (y.run P w u.missing (n-u.steps) u.trail)
  | .branch x target yes no =>
    match x.run P w k n a with
    | none => none
    | some u =>
      if u.steps = 0 then some u else
      if u.trail.t.pc = target then joinHit u.steps (yes.run P w u.missing (n-u.steps) u.trail)
      else joinHit u.steps (no.run P w u.missing (n-u.steps) u.trail)

private structure Code (P : PackedIrProg) where
  bound : Nat
  body : Body
  sound : ∀ w k n a, Valid P a n (body.run P w k n a)

private def reject (P : PackedIrProg) : Code P :=
  ⟨0, .stop, fun _ _ _ _ => by rw [Body.run]; exact ⟨Nat.zero_le _, .refl⟩⟩

private def seq (x y : Code P) : Code P where
  bound := x.bound + y.bound
  body := .seq x.body y.body
  sound w k n a := by
    rw [Body.run]
    have h := x.sound w k n a
    cases e : x.body.run P w k n a <;> rw [e] at h
    case none => exact h
    case some u =>
      dsimp only
      split
      · exact h
      · exact h.join (y.sound _ _ _ _)

private def choose (x : Code P) (target : Nat) (yes no : Code P) : Code P where
  bound := x.bound + max yes.bound no.bound
  body := .branch x.body target yes.body no.body
  sound w k n a := by
    rw [Body.run]
    have h := x.sound w k n a
    cases e : x.body.run P w k n a <;> rw [e] at h
    case none => exact h
    case some u =>
      dsimp only
      split
      · exact h
      split
      · exact h.join (yes.sound _ _ _ _)
      · exact h.join (no.sound _ _ _ _)

/-- Resolve substitutions at preparation. -/
private def arithmetic (s : Segment P pc) : Code P :=
  let f := fun i => (s.file i).term
  ⟨s.len, .calc pc s.len ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10⟩, by
    intro w k n a
    rw [Body.run]
    split
    · rename_i g
      refine ⟨g.2.2, ?_⟩
      have v := s.good a g.1 g.2.1
      rw [← outputs_eq s g.1] at v
      exact v
    · exact ⟨Nat.zero_le _, .refl⟩⟩

/-- Calls, exits, tests, potentially trapping divisions and memory effects.
    Share the checked operation semantics, excluding all syscalls. -/
private def effect (P : PackedIrProg) (pc : Nat) (op : IrOpView) (hp : pc < P.numSlots)
    (ho : P.getSlot pc = op) (h : ordinary op) : Code P where
  bound := 1
  body := .effect pc op
  sound w k n a := by
    rw [Body.run]
    split
    · rename_i g
      have hs := scalar_effect (a := a) P op h (by rw [g.1]; exact hp) (by rw [g.1]; exact ho)
      cases n with
      | zero => have := g.2; omega
      | succ n =>
        cases hm : mayStop a.T op
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases he : cstepOp .stop P op a.t a.T with
          | none =>
            intro c allow M
            rw [skipRun, hs, hm, he]; rfl
          | some p =>
            exact ⟨Nat.succ_pos _, one (by rw [g.1]; exact hp) (by rw [g.1]; exact ho)
              (by intro hash he; rw [he] at h; cases h) hm (fun M => (independent _ h _ _ M).trans he)⟩
        · intro c allow M
          rw [skipRun, hs, hm]; rfl
    · exact ⟨Nat.zero_le _, .refl⟩

private structure Memo (P : PackedIrProg) where
  done : Std.HashMap (Nat × Nat) (Code P) := {}
  left : Nat := 4096

/-- Share joins within one unrolling. Caching by PC alone would reuse a
    final-pass continuation at an earlier join, truncating wide division.
    The three passes of compiler-rt division fit here. All caps are resource
    limits only. An unresolved edge falls back at the current trail. -/
private def compile (P : PackedIrProg) :
    Nat → Nat → Std.HashSet Nat → Nat → StateM (Memo P) (Code P)
  | 0, _, _, _ => pure (reject P)
  | depth+1, pass, path, pc => do
    if path.contains pc then
      if pass ≥ 2 then return reject P
      return ← compile P depth (pass+1) {} pc
    if let some c := (← get).done[(pass, pc)]? then return c
    if (← get).left == 0 then return reject P
    modify fun m => { m with left := m.left-1 }
    let full := gather 32 (start P pc)
    let s := if full.len < 3 then start P pc else full
    let i := pc + s.len
    if hp : i < P.numSlots then
      let op := P.getSlot i
      if h : ordinary op then
        let e := effect P i op hp rfl h
        let go := compile P depth pass (path.insert pc)
        let tail ← match op with
          | .exit => pure e
          | .callImm f => do
            let sub ← go f.toNat
            let rest ← go (i+1)
            pure (seq e (seq sub rest))
          | .ja o => do pure (seq e (← go (jumpTargetPc i o)))
          | .jcc64Imm _ _ o _ | .jcc64Reg _ _ _ o => do
            let target := jumpTargetPc i o
            let yes ← go target
            let no ← go (i+1)
            pure (choose e target yes no)
          | .lddw .. => do pure (seq e (← go (i+2)))
          | _ => do pure (seq e (← go (i+1)))
        let c := if s.len = 0 then tail else seq (arithmetic s) tail
        let c := if c.bound ≤ 2048 then c else reject P
        modify fun m => { m with done := m.done.insert (pass, pc) c }
        return c
    return reject P

/-! ## Preparation and execution -/

/-- A cheap filter for the compiler-rt families. Includes register results,
    frame-bottom spills and the pointer ABI. A false positive cannot authorize
    a transition. Every effect above is checked against its own packed slot. -/
private def candidate (P : PackedIrProg) (f : Nat) : Bool :=
  if f + 4 > P.numSlots then false else
  match P.getSlot f with
  | .stx .b8 10 r o =>
    if r == 2 || r == 3 then
      (o == -16 || o == -4088 || o == -24) &&
        (Multi3Packed.matchMulti3At P f || (P.getSlot (f+2) == .alu64Imm .lsh 2 32) ||
          (P.getSlot (f+3) == .alu64Imm .lsh 1 32) || o == -24)
    else (r == 4 && o == -192) || (r == 5 && o == -184)
  | .alu64Reg .mov 5 4 =>
    P.getSlot (f+1) == .alu64Imm .and 5 64 ||
      (P.getSlot (f+1) == .alu64Reg .mov 4 3 && P.getSlot (f+2) == .alu64Reg .mov 3 2 &&
        P.getSlot (f+3) == .alu64Reg .mov 2 1)
  | .alu64Reg .mov 0 1 => P.getSlot (f+2) == .alu64Imm .and 1 64
  | .alu64Reg .mov 6 1 =>
    P.getSlot (f+1) == .alu64Reg .mov 1 10 && P.getSlot (f+2) == .alu64Imm .add 1 (-32)
  | .alu64Reg .mov 9 3 => P.getSlot (f+1) == .lddw 3 0x5555555555555555
  | _ => false

/-- Only a handful of callees survive preparation. As in SlotSpec.Finder,
    each delayed certificate belongs to this program and is shared across calls. -/
structure Table (P : PackedIrProg) where
  private entries : Std.HashMap Nat (Thunk (Code P)) := {}

def Table.has (table : Table P) (target : Nat) : Bool := table.entries.contains target

/-- Packed tag 15 and the low word of the high half are callImm and its
    absolute target. These are only hints. Compilation checks the slots and
    replay selects the callee using the actual decoded call. -/
private def targets (slots : @& ByteArray) (endOff : USize) (bound : endOff.toNat ≤ slots.size)
    (seen : BitSet) (fs : List Nat) : List Nat :=
  if h : (16 : USize) ≤ endOff then
    let base := endOff - 16
    have dec : base.toNat < endOff.toNat := by
      have h16 : (16 : USize).toNat = 16 := by
        rw [USize.toNat_ofNat]
        rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
      have := USize.le_iff_toNat_le.mp h
      rw [USize.toNat_sub_of_le _ _ h]
      omega
    have ok := Nat.lt_of_lt_of_le dec bound
    if slots.uget base ok != 15 then targets slots base (Nat.le_of_lt ok) seen fs else
    let f := (FastByteSlab.baReadU32LE slots (base.toNat+8)).toNat
    if f ≥ seen.numBits || seen.test f then targets slots base (Nat.le_of_lt ok) seen fs
    else targets slots base (Nat.le_of_lt ok) (seen.set f) (f :: fs)
  else fs
termination_by endOff.toNat
decreasing_by all_goals exact dec

/-- Build the small multiply and shift bodies eagerly. The division wrappers
    and their loop graphs are expensive and rarely on a prefix. Cache them on
    first entry, without walking any program text on subsequent lookups. -/
private def cache (P : PackedIrProg) (f : Nat) : Thunk (Code P) :=
  let small : Bool := match P.getSlot f with
    | .stx .b8 10 r _ => r == 2 || r == 3
    | .alu64Reg .mov 5 4 => P.getSlot (f+1) == .alu64Imm .and 5 64
    | .alu64Reg .mov 0 1 => true
    | _ => false
  if small then Thunk.pure (compile P 64 0 {} f { left := 128 }).1
  else Thunk.mk fun _ => (compile P 512 0 {} f {}).1

def prepare (P : PackedIrProg) : Table P := Id.run do
  let n := min P.numSlots (P.slots.size / 16)
  let mut entries : Std.HashMap Nat (Thunk (Code P)) := {}
  have bound : (USize.ofNat (16*n)).toNat ≤ P.slots.size :=
    Nat.le_trans USize.toNat_ofNat_le (by unfold n; omega)
  for f in targets P.slots (USize.ofNat (16*n)) bound (.empty n) [] do
    if candidate P f then entries := entries.insert f (cache P f)
  return ⟨entries⟩

private def callCode (table : Table P) (pc : Nat) : Option (Code P) :=
  if hp : pc < P.numSlots then
    match ho : P.getSlot pc with
    | .callImm g =>
      match table.entries[g.toNat]? with
      | some body => some (seq (effect P pc (.callImm g) hp ho rfl) body.get)
      | none => none
    | _ => none
  else none

/-- Exact host jump, with an optional observer for discovery. No rounding to a
    helper's upper bound. A partial budget takes the ordinary interpreter path. -/
def jump (table : Table P) (watch : Watch) (missing fuel : Nat) (a : Trail) : Option Hit := do
  let code ← callCode table a.t.pc
  let h ← code.body.run P watch missing fuel a
  if 0 < h.steps ∧ h.steps ≤ fuel ∧ h.trail.t.pc = a.t.pc + 1 ∧
      h.trail.t.frames.size = a.t.frames.size then some h else none

private theorem jump_ok {table : Table P} {watch : Watch} {missing fuel : Nat} {h : Hit}
    (hj : jump table watch missing fuel a = some h) :
    0 < h.steps ∧ h.steps ≤ fuel ∧ Runs P a h.steps h.trail := by
  simp only [jump, bind, Option.bind_eq_some_iff] at hj
  obtain ⟨code, _, r, hr, e⟩ := hj
  split at e
  · rename_i g
    cases e
    have v := code.sound watch missing fuel a
    rw [hr] at v
    exact ⟨g.1, g.2.1, v.2⟩
  · cases e

def fastIntrinsicStep (table : Table P) (fuel : Nat) (a : Trail) : Option (Nat × Trail) :=
  (jump table ignoreWrites 0 fuel a).map fun h => (h.steps, h.trail)

theorem fastIntrinsicStep_sound {table : Table P} {fuel : Nat}
    (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel)
    (h : fastIntrinsicStep table fuel a = some (n, b)) (out : ByteArray × Nat) :
    0 < n ∧ n ≤ fuel ∧ skipRun c allow M P n a = some b ∧ skippedCalls c allow M P n a out = out := by
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  obtain ⟨hp, hle, hs⟩ := jump_ok hr
  exact ⟨hp, hle, hs c allow M 0 out⟩

/-- Consume a slot already decoded for discovery or log replay. Only a syscall
    needs the syscall-specific part of the reference interpreter. -/
def decodedStep (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (P : PackedIrProg)
    (op : IrOpView) (a : Trail) : Option Trail :=
  if a.t.pc < P.numSlots then
    match op with
    | .callSyscall _ => skipStep c allow M P a
    | _ =>
      if mayStop a.T op then none else
      let S := provStep P op a.t a.T a.S
      (cstepOp M P op a.t a.T).map fun p => ⟨p.1, p.2, S, a.k + 1⟩
  else none

private theorem decodedStep_eq (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel)
    (P : PackedIrProg) (a : Trail) :
    decodedStep c allow M P (P.getSlot a.t.pc) a = skipStep c allow M P a := by
  cases a
  simp only [decodedStep, skipStep]
  split
  · generalize P.getSlot _ = op; cases op <;> rfl
  · rfl

@[inline] private def observeLog (c : SyscallCfg) (P : PackedIrProg) (op : IrOpView)
    (a : Trail) (out : ByteArray × Nat) : ByteArray × Nat :=
  match op with
  | .callSyscall _ => recordSkippedCall c P a out
  | _ => out

private theorem observeLog_eq (c : SyscallCfg) (P : PackedIrProg) (a : Trail) (out : ByteArray × Nat) :
    observeLog c P (P.getSlot a.t.pc) a out = recordSkippedCall c P a out := by
  unfold observeLog recordSkippedCall
  generalize P.getSlot _ = op
  cases op <;> rfl

/-- Apply a cached body immediately after consuming the call. The proof
    holds for any lookup key, including a stale or incorrect hint. -/
def follow (table : Table P) (target : Nat) (w : Watch) (missing fuel : Nat) (a : Trail) : Option Hit :=
  match table.entries[target]? with
  | some code => code.get.body.run P w missing fuel a
  | none => some ⟨0, a, missing⟩

private theorem follow_valid (table : Table P) (target : Nat) (w : Watch) (k n : Nat) (a : Trail) :
    Valid P a n (follow table target w k n a) := by
  unfold follow
  split
  · rename_i code _
    exact code.get.sound _ _ _ _
  · exact ⟨Nat.zero_le _, .refl⟩

def replay (table : Table P) (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) :
    Nat → Trail → ByteArray × Nat → Option (Trail × ByteArray × Nat)
  | 0, a, out => some (a, out)
  | n + 1, a, out =>
    let op := P.getSlot a.t.pc
    let out := observeLog c P op a out
    match decodedStep c allow M P op a with
    | none => none
    | some b =>
      match op with
      | .callImm g =>
        match follow table g.toNat ignoreWrites 0 n b with
        | none => none
        | some r => replay table c allow M (n-r.steps) r.trail out
      | _ => replay table c allow M n b out
termination_by n _ _ => n
decreasing_by all_goals omega

theorem replay_eq (table : Table P) (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel)
    (n : Nat) (a : Trail) (out : ByteArray × Nat) :
    replay table c allow M n a out =
      (skipRun c allow M P n a).map (fun b => (b, skippedCalls c allow M P n a out)) := by
  induction n using Nat.strongRecOn generalizing a out with
  | ind n ih =>
    cases n with
    | zero => rw [replay]; rfl
    | succ n =>
      rw [replay, skipRun, skippedCalls]
      simp only [decodedStep_eq, observeLog_eq]
      cases skipStep c allow M P a with
      | none => rfl
      | some b =>
        dsimp only [Option.bind_some]
        split
        · rename_i g _
          have v := follow_valid table g.toNat ignoreWrites 0 n b
          cases h : follow table g.toNat ignoreWrites 0 n b with
          | none => rw [h] at v; rw [v c allow M]; rfl
          | some r =>
            rw [h] at v
            obtain ⟨hl, hs⟩ := v
            have e := hs c allow M (n-r.steps) (recordSkippedCall c P a out)
            rw [Nat.add_sub_of_le hl] at e
            rw [e.1, e.2]
            exact ih (n-r.steps) (by omega) _ _
        · exact ih n (by omega) _ _

#trjitt_verify_axioms prepare
#trjitt_verify_axioms fastIntrinsicStep_sound
#trjitt_verify_axioms replay_eq

end Trjitt.Ir.SlotSpecFast.Intrinsics
