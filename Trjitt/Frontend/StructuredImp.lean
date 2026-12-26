-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.VerifiedFrontend

/-!
# StructuredImp

A register language with structured control flow, metered expression trees,
typed memory and host calls. The source interpreter recurses over syntax.
Its fuel bounds derivation depth, independently of the compute meter.

Compilation builds sized fragments and writes the packed slab once, in order.
A conditional jumps over its first arm, a loop has a forward exit and a
back edge. There are no indirect calls, so raw text is unused.
-/

set_option autoImplicit false

namespace Trjitt.StructuredImp
open Sbpf Ir Backend

/-- The ABI has ten writable registers and a read-only frame pointer. -/
abbrev Var := Fin 10
abbrev Ref := Fin 11

structure State where
  regs : Array UInt64
  cu : Int64
  mem : GuestMem
  data : ByteArray := .empty
  programId : ByteArray := .empty
  faultAddr : UInt64 := 0
  faultLen : UInt32 := 0
  faultKind : UInt8 := 0

def State.read (s : State) (r : UInt8) : UInt64 := s.regs[r.toNat]!
def State.put (s : State) (r : Var) (v : UInt64) : State :=
  { s with regs := s.regs.set! r.val.toUInt8.toNat v }
def State.tick (s : State) : State := { s with cu := s.cu - 1 }

inductive Flow where
  | next (s : State)
  | stop (code : ExitCode) (s : State)
  | timeout

def Flow.thenDo (r : Flow) (f : State → Flow) : Flow :=
  match r with
  | .next s => f s
  | other => other

def charge (s : State) (f : State → Flow) : Flow :=
  if s.cu ≤ 0 then .stop .outOfCompute s else f s.tick

abbrev Handler := UInt32 → State → Flow

inductive Bin where
  | add | sub | mul | div | mod | band | bor | xor | shl | shr | mov
  deriving Repr

def Bin.apply (op : Bin) (a b : UInt64) : Option UInt64 :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .div => if b == 0 then none else some (a / b)
  | .mod => if b == 0 then none else some (a % b)
  | .band => some (a &&& b)
  | .bor => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shl => some (a <<< (b &&& 63))
  | .shr => some (a >>> (b &&& 63))
  | .mov => some b

inductive Arg where
  | lit (n : Int32)
  | reg (r : Ref)

def Arg.value (s : State) : Arg → UInt64
  | .lit n => sext32To64 n
  | .reg r => s.read r.val.toUInt8

/-- Tests name the condition for leaving a loop or taking the alternative.
For example, `nonzero r` fails when r equals zero. -/
structure Guard where
  fails : JmpCond
  lhs : Ref
  rhs : Arg

def Guard.nonzero (r : Ref) : Guard := ⟨.eq, r, .lit 0⟩
def Guard.holds (g : Guard) (s : State) : Bool :=
  !evalJcc64 g.fails (s.read g.lhs.val.toUInt8) (g.rhs.value s)

inductive Action where
  | update (op : Bin) (dst : Var) (arg : Arg)
  | load (width : MemWidth) (dst : Var) (base : Ref) (off : Int16)
  | store (width : MemWidth) (base src : Ref) (off : Int16)
  | callSyscall (key : UInt32)
  | ret

/-- Fixed, contiguous stack layout and ordinary unsigned immediate arithmetic. -/
def config : AgaveConfig := .forVersion .v0

def Action.exec (call : Handler) (s : State) : Action → Flow
  | .update op d arg =>
    match op.apply (s.read d.val.toUInt8) (arg.value s) with
    | some v => .next (s.put d v)
    | none => .stop .divByZeroOrOverflow { s with faultKind := FAULT_DIV_BY_ZERO }
  | .load w d b off =>
    let a := s.read b.val.toUInt8 + sextInt64 off.toInt
    match s.mem.loadWithCfg config w a with
    | some v => .next (s.put d v)
    | none => .stop .accessViolation
        { s with faultAddr := a, faultLen := w.bytes.toUInt32, faultKind := FAULT_LOAD_AV }
  | .store w b r off =>
    let a := s.read b.val.toUInt8 + sextInt64 off.toInt
    match s.mem.storeWithCfg config w a (s.read r.val.toUInt8) with
    | some m => .next { s with mem := m }
    | none => .stop .accessViolation
        { s with faultAddr := a, faultLen := w.bytes.toUInt32, faultKind := FAULT_STORE_AV }
  | .callSyscall k => call k s
  | .ret => .stop .ok s

def Action.eval (call : Handler) (s : State) (a : Action) : Flow :=
  charge s fun t => a.exec call t

/-- Expression locals occupy registers 0 through 4. Evaluation uses the other
five as a stack. The compiler rejects expressions needing more space. -/
inductive Expr where
  | lit (n : Int32)
  | var (r : Fin 5)
  | load (w : MemWidth) (base : Fin 5) (off : Int16)
  | bin (op : Bin) (left right : Expr)

def Expr.need : Expr → Nat
  | .bin _ a b => max a.need (b.need + 1)
  | _ => 1

private def temp (k : Nat) : Var := ⟨5 + k % 5, by omega⟩
private def refOf (r : Var) : Ref := ⟨r.val, by omega⟩
private def localRef (r : Fin 5) : Ref := ⟨r.val, by omega⟩

/-- Evaluate left to right, keeping the left operand live across the right. -/
def Expr.eval (call : Handler) : Expr → Nat → State → Flow
  | .lit n, k, s => Action.eval call s (.update .mov (temp k) (.lit n))
  | .var r, k, s => Action.eval call s (.update .mov (temp k) (.reg (localRef r)))
  | .load w b off, k, s => Action.eval call s (.load w (temp k) (localRef b) off)
  | .bin op a b, k, s =>
    (a.eval call k s).thenDo fun t =>
    (b.eval call (k + 1) t).thenDo fun u =>
    Action.eval call u (.update op (temp k) (.reg (refOf (temp (k + 1)))))

inductive Stmt where
  | skip
  | act (a : Action)
  | assign (dst : Fin 5) (e : Expr)
  | seq (a b : Stmt)
  | ifThenElse (g : Guard) (yes no : Stmt)
  | whileDo (g : Guard) (body : Stmt)
  | repeatUntil (body : Stmt) (g : Guard)

private def commit (r : Fin 5) : Action :=
  .update .mov ⟨r.val, by omega⟩ (.reg (refOf (temp 0)))

/-- Tests, primitive effects and transfers back to the loop or past the
alternative cost one unit each. Exhausting recursion fuel produces no result. -/
def exec (call : Handler) : Nat → Stmt → State → Flow
  | 0, _, _ => .timeout
  | _ + 1, .skip, s => .next s
  | _ + 1, .act a, s => a.eval call s
  | _ + 1, .assign d e, s =>
    (e.eval call 0 s).thenDo fun t => (commit d).eval call t
  | n + 1, .seq a b, s => (exec call n a s).thenDo (exec call n b)
  | n + 1, .ifThenElse g a b, s => charge s fun t =>
    if g.holds t then (exec call n a t).thenDo fun u => charge u .next
    else exec call n b t
  | n + 1, .whileDo g body, s => charge s fun t =>
    if g.holds t then (exec call n body t).thenDo fun u =>
      charge u (exec call n (.whileDo g body))
    else .next t
  | n + 1, .repeatUntil body g, s => (exec call n body s).thenDo fun u =>
    charge u fun t => if g.holds t then .next t else exec call n (.repeatUntil body g) t

/-- Falling off the end returns register zero, just like an explicit return. -/
def eval (p : Stmt) (call : Handler) (fuel : Nat) (s : State) : Flow :=
  (exec call fuel p s).thenDo fun t => Action.eval call t .ret

/-! ## ABI -/

def State.vm (s : State) (loc : Nat) : VmState :=
  { regs := s.regs, pc := loc, cu := s.cu, frames := #[], mem := s.mem,
    returnData := s.data, returnProgramId := s.programId, faultVaddr := s.faultAddr,
    faultLen := s.faultLen, faultKind := s.faultKind }

def State.ofVm (v : VmState) : State :=
  ⟨v.regs, v.cu, v.mem, v.returnData, v.returnProgramId, v.faultVaddr, v.faultLen, v.faultKind⟩

def handler (sys : SyscallHandler) : Handler := fun k s =>
  match sys k (s.vm 0) with
  | .cont v => .next (.ofVm v)
  | .halt c v => .stop c (.ofVm v)

/-- A host call cannot inspect the compiler's choice of instruction locations. -/
def Independent (sys : SyscallHandler) : Prop :=
  ∀ k s i, sys k (State.vm s i) = match handler sys k s with
    | .next t => .cont (t.vm i)
    | .stop c t => .halt c (t.vm i)
    | .timeout => .halt .syscallAbort (s.vm i)

theorem default_independent : Independent defaultSyscallHandler := fun _ _ _ => rfl

/-! ## Code fragments and relative displacements -/

private def Bin.alu : Bin → AluOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .band => .and | .bor => .or | .xor => .xor | .shl => .lsh | .shr => .rsh | .mov => .mov

private def Action.op : Action → IrOpView
  | .update b d (.lit n) => .alu64Imm b.alu d.val.toUInt8 n
  | .update b d (.reg r) => .alu64Reg b.alu d.val.toUInt8 r.val.toUInt8
  | .load w d b off => .ldx w d.val.toUInt8 b.val.toUInt8 off
  | .store w b r off => .stx w b.val.toUInt8 r.val.toUInt8 off
  | .callSyscall k => .callSyscall k
  | .ret => .exit

private inductive Instr where
  | act (a : Action)
  | test (g : Guard) (delta : Int)
  | jump (delta : Int)

private def Instr.op : Instr → IrOpView
  | .act a => a.op
  | .test ⟨c, r, .lit n⟩ d => .jcc64Imm c r.val.toUInt8 (Int16.ofInt d) n
  | .test ⟨c, r, .reg b⟩ d => .jcc64Reg c r.val.toUInt8 b.val.toUInt8 (Int16.ofInt d)
  | .jump d => .ja (Int16.ofInt d)

/-- Constant-time concatenation with a cached length for backpatching. -/
private structure Block where
  size : Nat
  push : List Instr → List Instr
  len : (push []).length = size
  append : ∀ xs, push xs = push [] ++ xs

private def one (i : Instr) : Block := ⟨1, (i :: ·), rfl, fun _ => rfl⟩
private def emptyBlock : Block := ⟨0, id, rfl, fun _ => rfl⟩

private def join (a b : Block) : Block where
  size := a.size + b.size
  push xs := a.push (b.push xs)
  len := by rw [a.append, List.length_append, a.len, b.len]
  append xs := by rw [a.append, a.append (b.push []), b.append xs, List.append_assoc]

private def Expr.emit : Expr → Nat → Block
  | .lit n, k => one (.act (.update .mov (temp k) (.lit n)))
  | .var r, k => one (.act (.update .mov (temp k) (.reg (localRef r))))
  | .load w b off, k => one (.act (.load w (temp k) (localRef b) off))
  | .bin op a b, k =>
    join (a.emit k) (join (b.emit (k + 1))
      (one (.act (.update op (temp k) (.reg (refOf (temp (k + 1))))))))

private def diamond (g : Guard) (a b : Block) : Block :=
  join (one (.test g (a.size + 1 : Nat)))
    (join a (join (one (.jump b.size)) b))

private def loop (g : Guard) (a : Block) : Block :=
  join (one (.test g (a.size + 1 : Nat)))
    (join a (one (.jump (-((a.size : Int) + 2)))))

private def repeatBlock (a : Block) (g : Guard) : Block :=
  join a (one (.test g (-((a.size : Int) + 1))))

private def emit : Stmt → Block
  | .skip => emptyBlock
  | .act a => one (.act a)
  | .assign d e => join (e.emit 0) (one (.act (commit d)))
  | .seq a b => join (emit a) (emit b)
  | .ifThenElse g a b => diamond g (emit a) (emit b)
  | .whileDo g a => loop g (emit a)
  | .repeatUntil a g => repeatBlock (emit a) g

private def program (p : Stmt) : Block := join (emit p) (one (.act .ret))

private def pressure : Stmt → Nat
  | .assign _ e => e.need
  | .seq a b | .ifThenElse _ a b => max (pressure a) (pressure b)
  | .whileDo _ a | .repeatUntil a _ => pressure a
  | _ => 0

inductive CompileErr where
  | tooManyTemporaries | tooManySlots | branchRange
  deriving Repr, DecidableEq

private def Instr.reaches (pc n : Nat) : Instr → Bool
  | .act _ => true
  | .test _ d | .jump d =>
    decide (-32768 ≤ d ∧ d < 32768 ∧ 0 ≤ (pc : Int) + 1 + d ∧ (pc : Int) + 1 + d < n)

private def write : List Instr → Nat → PackedIrProg → Except CompileErr PackedIrProg
  | [], _, ir => .ok ir
  | i :: rest, pc, ir =>
    if i.reaches pc ir.numSlots then write rest (pc + 1) (ir.setSlot pc i.op)
    else .error .branchRange

/-- Seed the targets of backward transfers for forward scans, which
cannot discover a loop entry in time by reading the latch. Isolating a
memory effect gives it a one-unit budget test. A short budget then
requires no dictionary of operations for partial replay of that block. -/
private def markStarts : List Instr → Nat → BitSet → BitSet
  | [], _, bs => bs
  | i :: xs, pc, bs =>
    let bs' := match i with
      | .test _ d | .jump d => if d < 0 then bs.set ((pc : Int) + 1 + d).toNat else bs
      | .act (.load ..) | .act (.store ..) => (bs.set pc).set (pc+1)
      | _ => bs
    markStarts xs (pc+1) bs'

@[simp] private theorem markStarts_size (xs : List Instr) (pc : Nat) (bs : BitSet) :
    (markStarts xs pc bs).bytes.size = bs.bytes.size := by
  induction xs generalizing pc bs with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | act a => cases a <;> simp [markStarts, ih]
    | test _ d | jump d =>
      by_cases hd : d < 0 <;> simp [markStarts, hd, ih]

private def blank (cfg : AgaveConfig) (n : Nat) (xs : List Instr) : PackedIrProg :=
  { version := .v0, cfg, entryPc := 0, numSlots := n,
    slots := zeroByteArray (16 * n), rawText := zeroByteArray (8 * n),
    leaders := (markStarts xs 0 (BitSet.empty n)).set 0 }

/-- Build the slab directly. The planner discovers the remaining leaders from
direct transfers. A displacement must fit before it is narrowed to 16 bits. -/
def lowerWith (cfg : AgaveConfig) (p : Stmt) : Except CompileErr PackedIrProg :=
  if pressure p > 5 then .error .tooManyTemporaries
  else
    let b := program p
    if b.size < 2 ^ 23 then
      let xs := b.push []
      write xs 0 (blank cfg b.size xs)
    else .error .tooManySlots


def lower := lowerWith config

/-! ## Placement and well-formedness -/

private structure Slot (ir : PackedIrProg) (pc : Nat) (i : Instr) : Prop where
  lt : pc < ir.numSlots
  get : ir.getSlot pc = i.op
  ok : i.reaches pc ir.numSlots = true

private def Placed (ir : PackedIrProg) : Nat → List Instr → Prop
  | _, [] => True
  | pc, i :: xs => Slot ir pc i ∧ Placed ir (pc + 1) xs

private def Has (ir : PackedIrProg) (pc : Nat) (b : Block) : Prop :=
  Placed ir pc (b.push [])

variable {ir : PackedIrProg} {pc : Nat} {p : Stmt}

private theorem Placed.split {xs ys : List Instr} (h : Placed ir pc (xs ++ ys)) :
    Placed ir pc xs ∧ Placed ir (pc + xs.length) ys := by
  induction xs generalizing pc with
  | nil => exact ⟨trivial, h⟩
  | cons i xs ih =>
    obtain ⟨head, tail⟩ := h
    obtain ⟨a, b⟩ := ih tail
    exact ⟨⟨head, a⟩, by rw [List.length_cons, show pc + (xs.length + 1) = pc + 1 + xs.length by omega]; exact b⟩

private theorem Has.parts {a b : Block} (h : Has ir pc (join a b)) :
    Has ir pc a ∧ Has ir (pc + a.size) b := by
  change Placed ir pc (a.push (b.push [])) at h
  rw [a.append] at h
  have s := h.split
  rw [a.len] at s
  exact s

private theorem Has.slot {i : Instr} (h : Has ir pc (one i)) : Slot ir pc i := h.1

private theorem Placed.atIndex {xs : List Instr} (h : Placed ir pc xs)
    (q : Nat) (lo : pc ≤ q) (hi : q < pc + xs.length) : ∃ i, Slot ir q i := by
  induction xs generalizing pc with
  | nil => simp at hi; omega
  | cons i xs ih =>
    rw [List.length_cons] at hi
    by_cases e : pc = q
    · subst q; exact ⟨i, h.1⟩
    · exact ih h.2 (by omega) (by omega)

private theorem Instr.codec (i : Instr) : i.op.WellFormed := by
  rcases i with (⟨_, _, _ | _⟩ | _ | _ | _ | _) | ⟨⟨_, _, _ | _⟩, _⟩ | _ <;> trivial

private structure Header (ir : PackedIrProg) (n : Nat) : Prop where
  wf : PackedIrWf ir
  slots : ir.numSlots = n
  ver : ir.version = .v0
  cfg : TargetConfigWf ir.cfg
  entry : ir.entryPc = 0
  bits : (n + 7) / 8 ≤ ir.leaders.bytes.size

private theorem blank_header {cfg : AgaveConfig} (hc : TargetConfigWf cfg) {n : Nat}
    {xs : List Instr} (hn : 0 < n) : Header (blank cfg n xs) n := by
  refine ⟨⟨by simp [blank], by simp [blank], hn, ?_⟩, rfl, rfl, hc, rfl, by simp [blank]⟩
  exact BitSet.test_set_self (markStarts xs 0 (BitSet.empty n)) 0 (by simp; omega)

private theorem Header.set {n : Nat} (h : Header ir n) (i : Instr) :
    Header (ir.setSlot pc i.op) n :=
  ⟨ir.setSlot_wf pc i.op h.wf, by simpa using h.slots, by simpa using h.ver,
    by simpa using h.cfg, by simpa using h.entry, by simpa using h.bits⟩

private theorem write_spec {n : Nat} {xs : List Instr} {out : PackedIrProg}
    (h : Header ir n) (room : pc + xs.length ≤ n) (w : write xs pc ir = .ok out) :
    Header out n ∧ Placed out pc xs ∧ ∀ q, q < pc → out.getSlot q = ir.getSlot q := by
  induction xs generalizing ir pc with
  | nil =>
    cases w
    exact ⟨h, trivial, fun _ _ => rfl⟩
  | cons i xs ih =>
    rw [List.length_cons] at room
    rw [write] at w
    split at w
    · rename_i ok
      obtain ⟨ho, tail, keep⟩ := ih (h.set i) (by omega) w
      refine ⟨ho, ⟨⟨by rw [ho.slots]; omega, ?_, by rw [ho.slots, ← h.slots]; exact ok⟩, tail⟩, ?_⟩
      · rw [keep pc (by omega)]
        exact ir.getSlot_setSlot_self pc i.op (by rw [h.wf.slotsSize, h.slots]; omega) i.codec
      · intro q hq
        rw [keep q (by omega), PackedIrProg.getSlot_setSlot_ne _ _ _ _ (by omega)]
    · cases w

private theorem lowered {cfg : AgaveConfig} (hw : TargetConfigWf cfg) (h : lowerWith cfg p = .ok ir) :
    Header ir (program p).size ∧ Has ir 0 (program p) ∧ (program p).size < 2 ^ 23 := by
  unfold lowerWith at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · rename_i small
    obtain ⟨hdr, place, -⟩ := write_spec (blank_header hw (by show 0 < (emit p).size + 1; omega))
      (by rw [(program p).len, Nat.zero_add]; exact Nat.le_refl _) h
    exact ⟨hdr, place, small⟩
  · cases h

private theorem writeOk (d : Var) : wregOk d.val.toUInt8 = true := by
  simp [wregOk, Nat.toUInt8, Nat.mod_eq_of_lt (show d.val < 256 by omega)]

private theorem readOk (r : Ref) : rregOk r.val.toUInt8 = true := by
  simp [rregOk, Nat.toUInt8, Nat.mod_eq_of_lt (show r.val < 256 by omega)]

private theorem binOk (b : Bin) : alu64RegOpOk b.alu = true := by cases b <;> rfl

private theorem offset_ok {d : Int} {n : Nat}
    (h : decide (-32768 ≤ d ∧ d < 32768 ∧ 0 ≤ (pc : Int) + 1 + d ∧ (pc : Int) + 1 + d < n) = true) :
    (Int16.ofInt d).toInt = d ∧ jumpOk n pc (Int16.ofInt d) = true := by
  have hd := of_decide_eq_true h
  have e : (Int16.ofInt d).toInt = d := Int16.toInt_ofInt_of_le (by omega) (by omega)
  exact ⟨e, by simp only [jumpOk, jumpTargetPc, e, decide_eq_true_eq]; omega⟩

private theorem Slot.operands {i : Instr} (h : Slot ir pc i) :
    i.op.operandOk ir.version ir.numSlots pc = true := by
  rcases i with (⟨_, _, _ | _⟩ | _ | _ | _ | _) | ⟨⟨_, _, _ | _⟩, _⟩ | _
  all_goals simp only [Instr.op, Action.op, IrOpView.operandOk, writeOk, readOk,
    binOk, Bool.true_and, Bool.true_or]
  all_goals exact (offset_ok h.ok).2

private theorem Instr.shape (i : Instr) :
    i.op.readsTail = false ∧ i.op.fits = true ∧ i.op.isFrameOp = false ∧
    i.op.slotStride = 1 ∧ ∀ r, i.op ≠ .callReg r := by
  rcases i with (⟨_, _, _ | _⟩ | _ | _ | _ | _) | ⟨⟨_, _, _ | _⟩, _⟩ | _ <;>
    exact ⟨rfl, rfl, rfl, rfl, fun _ e => nomatch e⟩

/-- All operations have unit stride. In particular every possible leader is
an operation head, and cold indirect-call decoding is unreachable. -/
theorem lowerWith_wf {cfg : AgaveConfig} (hw : TargetConfigWf cfg) (h : lowerWith cfg p = .ok ir) : TargetIrWf ir ∧ Fresh ir := by
  obtain ⟨H, P, small⟩ := lowered hw h
  have atSlot : ∀ q, q < ir.numSlots → ∃ i, Slot ir q i := by
    intro q hq
    exact Placed.atIndex P q (Nat.zero_le _) (by rw [Nat.zero_add, Block.len, ← H.slots]; exact hq)
  have fresh : Fresh ir := by
    intro q hq
    obtain ⟨i, hi⟩ := atSlot q hq
    rw [hi.get]
    exact ⟨i.shape.1, i.shape.2.1⟩
  have noIndirect : ¬ ∃ q r, q < ir.numSlots ∧ ir.getSlot q = .callReg r := by
    rintro ⟨q, r, hq, e⟩
    obtain ⟨i, hi⟩ := atSlot q hq
    exact i.shape.2.2.2.2 r (hi.get.symm.trans e)
  have cfg := H.cfg
  refine ⟨⟨H.wf, ?_, fresh.tails, fun q hq => (fresh q hq).2, ?_,
    fun e => (noIndirect e).elim, fun e => (noIndirect e).elim, ?_,
    by rw [H.slots]; exact small, cfg.noGaps, cfg.callDepth_pos, cfg.callDepth_lt, cfg.frameSize_lt⟩, fresh⟩
  · intro q hq
    obtain ⟨i, hi⟩ := atSlot q hq
    rw [hi.get]; exact hi.operands
  · intro q hq
    obtain ⟨i, hi⟩ := atSlot q hq
    rw [hi.get]; exact .of_not_frameOp i.shape.2.2.1
  · intro _
    refine ⟨by rw [H.slots]; exact H.bits, ?_⟩
    suffices walk : ∀ q, q < ir.numSlots → Reach.Strides ir 0 q from fun q hq _ => walk q hq
    intro q hq
    induction q with
    | zero => exact .refl _
    | succ q ih =>
      obtain ⟨i, hi⟩ := atSlot q (by omega)
      have a := (ih (by omega)).snoc
      rw [hi.get, i.shape.2.2.2.1] at a
      exact a

theorem lower_wf (h : lower p = .ok ir) : TargetIrWf ir ∧ Fresh ir :=
  lowerWith_wf (targetConfigWf_forVersion .v0) h

#trjitt_verify_axioms lowerWith_wf
#trjitt_verify_axioms lower_wf

/-! ## Simulation

A fragment can stop early or fall through. In the latter case any run of
the continuation may be prefixed by the fragment. This lets source fuel
measure syntax depth while packed fuel counts actual instructions. -/

private def Runs (ir : PackedIrProg) (sys : SyscallHandler) (pc : Nat) (s : State)
    (c : ExitCode) (t : State) : Prop :=
  ∃ n loc, packedSemantics.runFuel ir sys n (s.vm pc) = .halt c (t.vm loc)

private def Post (ir : PackedIrProg) (sys : SyscallHandler) (next : Nat)
    (r : Flow) (c : ExitCode) (t : State) : Prop :=
  match r with
  | .next u => Runs ir sys next u c t
  | .stop d u => d = c ∧ u = t
  | .timeout => False

private def Sim (ir : PackedIrProg) (sys : SyscallHandler) (pc next : Nat)
    (s : State) (r : Flow) : Prop :=
  ∀ c t, Post ir sys next r c t → Runs ir sys pc s c t

variable {sys : SyscallHandler} {s t : State} {c : ExitCode} {next : Nat}

private theorem Sim.bind {mid : Nat} {r : Flow} {f : State → Flow}
    (a : Sim ir sys pc mid s r) (b : ∀ u, Sim ir sys mid next u (f u)) :
    Sim ir sys pc next s (r.thenDo f) := by
  intro d v h
  apply a d v
  cases r with
  | next u => exact b u d v h
  | stop | timeout => exact h

private theorem Runs.step {q : Nat} {u : State}
    (e : stepPackedIr ir sys {vm := s.vm pc} = .cont {vm := u.vm q})
    (h : Runs ir sys q u c t) : Runs ir sys pc s c t := by
  obtain ⟨n, loc, run⟩ := h
  refine ⟨n + 1, loc, ?_⟩
  rw [PackedSemantics.runFuel, PackedSemantics.runState, show packedSemantics.step = stepPackedIr from rfl, e]
  exact run

private theorem Runs.halt (e : stepPackedIr ir sys {vm := s.vm pc} = .halt c (t.vm pc)) :
    Runs ir sys pc s c t := by
  refine ⟨1, pc, ?_⟩
  rw [PackedSemantics.runFuel, PackedSemantics.runState, show packedSemantics.step = stepPackedIr from rfl, e]

private theorem Slot.step {i : Instr} (h : Slot ir pc i) (pos : ¬ s.cu ≤ 0) :
    stepPackedIr ir sys {vm := s.vm pc} = stepOpView ir sys i.op {vm := s.vm pc} := by
  simp only [stepPackedIr, State.vm, pos, ↓reduceIte, Nat.not_le.mpr h.lt,
    Bool.false_and, Bool.false_eq_true, h.get]

private def Flow.out (pc : Nat) : Flow → PackedStepOutcome
  | .next u => .cont {vm := u.vm (pc + 1)}
  | .stop d u => .halt d (u.vm pc)
  | .timeout => .halt .invalidCallTarget (default : VmState)

private theorem alu_eq (op : Bin) (imm : Bool) (a b : UInt64) :
    evalAlu64 .v0 op.alu imm a b = op.apply a b := by cases op <;> cases imm <;> rfl

private theorem div_eq (op : Bin) (a b : UInt64) :
    divFaultKind64 op.alu a b = FAULT_DIV_BY_ZERO := by cases op <;> rfl

private theorem action_step (hv : ir.version = .v0) (hc : TargetConfigWf ir.cfg)
    (hs : Independent sys) (a : Action) (s : State) (pc : Nat) :
    stepOpView ir sys a.op {vm := s.vm pc} =
      (a.exec (handler sys) s.tick).out pc := by
  cases a with
  | update op d arg =>
    cases arg <;> simp only [Action.op, stepOpView, hv, alu_eq, div_eq]
    all_goals
      simp only [Action.exec, Arg.value, State.vm, VmState.getReg, State.read, State.tick]
      split <;> rename_i h <;> rw [h] <;> rfl
  | load w d b off =>
    have same : GuestMem.loadWithCfg ir.cfg = GuestMem.loadWithCfg config := by
      funext m w addr
      simp [GuestMem.loadWithCfg, hc.noGaps, show config.enableStackFrameGaps = false from rfl]
    simp only [Action.op, stepOpView, same, loadFaultVm, MemRegion.isStackGapFault, hc.noGaps,
      Action.exec, State.vm, VmState.getReg, State.read, State.tick]
    split <;> rename_i h <;> rw [h] <;> rfl
  | store w b r off =>
    have same : GuestMem.storeWithCfg ir.cfg = GuestMem.storeWithCfg config := by
      funext m w addr val
      simp [GuestMem.storeWithCfg, hc.noGaps, show config.enableStackFrameGaps = false from rfl]
    simp only [Action.op, stepOpView, same, storeFaultVm, MemRegion.isStackGapFault, hc.noGaps,
      Action.exec, State.vm, VmState.getReg, State.read, State.tick]
    split <;> rename_i h <;> rw [h] <;> rfl
  | callSyscall k =>
    simp only [Action.op, stepOpView, Action.exec]
    rw [show ({s.vm pc with cu := (s.vm pc).cu - 1, pc := (s.vm pc).pc + (IrOpView.callSyscall k).slotSpan} : VmState) =
      s.tick.vm (pc + 1) from rfl, hs]
    unfold handler
    cases sys k (s.tick.vm 0) <;> rfl
  | ret => rfl

private theorem sim_action (hv : ir.version = .v0) (hc : TargetConfigWf ir.cfg) (hs : Independent sys)
    {a : Action} (h : Has ir pc (one (.act a))) (s : State) :
    Sim ir sys pc (pc + 1) s (a.eval (handler sys) s) := by
  intro d v post
  unfold Action.eval charge at post
  split at post
  · rename_i hcu
    obtain ⟨rfl, rfl⟩ := post
    exact .halt (stepPackedIr_cu_le_zero _ _ _ hcu)
  · rename_i pos
    have e := (h.slot.step pos).trans (action_step hv hc hs a s pc)
    dsimp only at post
    cases eq : a.exec (handler sys) s.tick with
    | next u =>
      rw [eq] at e post
      exact .step (q := pc + 1) (u := u) e post
    | stop c t =>
      rw [eq] at e post
      obtain ⟨rfl, rfl⟩ := post
      exact .halt e
    | timeout => rw [eq] at post; exact post.elim


private theorem sim_jump {d : Int} {q : Nat} (h : Has ir pc (one (.jump d)))
    (target : (pc : Int) + 1 + d = q) {f : State → Flow}
    (cont : ∀ u, Sim ir sys q next u (f u)) (s : State) :
    Sim ir sys pc next s (charge s f) := by
  intro c t post
  unfold charge at post
  split at post
  · rename_i hcu
    obtain ⟨rfl, rfl⟩ := post
    exact .halt (stepPackedIr_cu_le_zero _ _ _ hcu)
  · rename_i pos
    have jump : jumpTargetPc pc (Int16.ofInt d) = q := by
      rw [jumpTargetPc, (offset_ok h.slot.ok).1, target, Int.toNat_natCast]
    refine Runs.step ?_ (cont s.tick c t post)
    rw [h.slot.step pos, ← jump]
    rfl

private theorem test_step (g : Guard) (d : Int) (s : State) :
    stepOpView ir sys (Instr.test g d).op {vm := s.vm pc} =
      .cont {vm := s.tick.vm (if g.holds s.tick then pc + 1 else jumpTargetPc pc (Int16.ofInt d))} := by
  rcases g with ⟨cmp, a, b⟩
  have flip (v : Bool) (x y : Nat) : (if !v then x else y) = (if v then y else x) := by
    cases v <;> rfl
  unfold Guard.holds
  rw [flip]
  cases b <;> rfl

private theorem sim_test {g : Guard} {d : Int} {q : Nat}
    (h : Has ir pc (one (.test g d))) (target : (pc : Int) + 1 + d = q)
    {yes no : State → Flow}
    (a : ∀ u, Sim ir sys (pc + 1) next u (yes u))
    (b : ∀ u, Sim ir sys q next u (no u)) (s : State) :
    Sim ir sys pc next s (charge s fun t => if g.holds t then yes t else no t) := by
  intro c t post
  unfold charge at post
  split at post
  · rename_i hcu
    obtain ⟨rfl, rfl⟩ := post
    exact .halt (stepPackedIr_cu_le_zero _ _ _ hcu)
  · rename_i pos
    have e := (h.slot.step (sys := sys) pos).trans (test_step g d s)
    have jump : jumpTargetPc pc (Int16.ofInt d) = q := by
      rw [jumpTargetPc, (offset_ok h.slot.ok).1, target, Int.toNat_natCast]
    by_cases hg : g.holds s.tick
    · simp only [hg, ↓reduceIte] at e post
      exact Runs.step e (a s.tick c t post)
    · simp only [hg, jump] at e post
      exact Runs.step e (b s.tick c t post)

private theorem sim_expr (hv : ir.version = .v0) (hc : TargetConfigWf ir.cfg) (hs : Independent sys)
    (e : Expr) (k : Nat) (h : Has ir pc (e.emit k)) (s : State) :
    Sim ir sys pc (pc + (e.emit k).size) s (e.eval (handler sys) k s) := by
  induction e generalizing pc k s with
  | lit | var | load =>
    simp only [Expr.emit, Expr.eval] at h ⊢
    exact sim_action hv hc hs h s
  | bin op a b ia ib =>
    rw [Expr.emit] at h
    rw [Expr.emit, Expr.eval]
    obtain ⟨ha, rest⟩ := h.parts
    obtain ⟨hb, last⟩ := rest.parts
    simp only [join, ← Nat.add_assoc]
    exact (ia k ha s).bind fun u => (ib _ hb u).bind fun v => sim_action hv hc hs last v

private theorem sim_diamond {g : Guard} {a b : Block} {yes no : State → Flow}
    (h : Has ir pc (diamond g a b))
    (ia : ∀ {q}, Has ir q a → ∀ u, Sim ir sys q (q + a.size) u (yes u))
    (ib : ∀ {q}, Has ir q b → ∀ u, Sim ir sys q (q + b.size) u (no u))
    (s : State) :
    Sim ir sys pc (pc + (diamond g a b).size) s (charge s fun t =>
      if g.holds t then (yes t).thenDo fun u => charge u .next else no t) := by
  obtain ⟨test, rest⟩ := h.parts
  obtain ⟨ha, rest⟩ := rest.parts
  obtain ⟨jump, hb⟩ := rest.parts
  simp only [one] at ha jump hb
  simp only [diamond, join, one, ← Nat.add_assoc]
  refine sim_test (q := pc + 1 + a.size + 1) test (by omega) ?_ (ib hb) s
  intro u
  exact (ia ha u).bind fun v =>
    sim_jump (f := Flow.next) (q := pc + 1 + a.size + 1 + b.size) jump (by omega) (fun _ _ _ post => post) v

private theorem sim_loop {g : Guard} {a : Block} {body again : State → Flow}
    (h : Has ir pc (loop g a))
    (ia : ∀ {q}, Has ir q a → ∀ u, Sim ir sys q (q + a.size) u (body u))
    (back : ∀ u, Sim ir sys pc (pc + (loop g a).size) u (again u))
    (s : State) :
    Sim ir sys pc (pc + (loop g a).size) s (charge s fun t =>
      if g.holds t then (body t).thenDo fun u => charge u again else .next t) := by
  obtain ⟨test, rest⟩ := h.parts
  obtain ⟨ha, jump⟩ := rest.parts
  simp only [one] at ha jump
  simp only [loop, join, one, ← Nat.add_assoc] at back ⊢
  refine sim_test (no := Flow.next) (q := pc + 1 + a.size + 1) test (by omega) ?_ (fun _ _ _ post => post) s
  intro u
  exact (ia ha u).bind fun v => sim_jump jump (by omega) back v

private theorem sim_exec (hv : ir.version = .v0) (hc : TargetConfigWf ir.cfg) (hs : Independent sys)
    (fuel : Nat) (p : Stmt) (h : Has ir pc (emit p)) (s : State) :
    Sim ir sys pc (pc + (emit p).size) s (exec (handler sys) fuel p s) := by
  induction fuel generalizing p pc s with
  | zero => exact fun _ _ post => False.elim post
  | succ n ih =>
    cases p <;> simp only [emit, exec] at h ⊢
    case skip => exact fun _ _ post => post
    case act a => exact sim_action hv hc hs h s
    case assign d e =>
      simp only [join, ← Nat.add_assoc]
      exact (sim_expr hv hc hs e 0 h.parts.1 s).bind fun u => sim_action hv hc hs h.parts.2 u
    case seq a b =>
      simp only [join, ← Nat.add_assoc]
      exact (ih a h.parts.1 s).bind (ih b h.parts.2)
    case ifThenElse g a b => exact sim_diamond h (ih a) (ih b) s
    case whileDo g a => exact sim_loop h (ih a) (ih (.whileDo g a) h) s
    case repeatUntil a g =>
      have back := ih (.repeatUntil a g) h
      simp only [emit, repeatBlock, join, one, ← Nat.add_assoc] at back ⊢
      exact (ih a h.parts.1 s).bind fun u =>
        sim_test (yes := Flow.next) (q := pc) h.parts.2 (by omega)
          (fun _ _ _ post => post) back u

/-- A terminating source run has an exact packed execution. Only its clock
and halt location are existential. In particular faults and host data agree. -/
theorem lowerWith_simulates {cfg : AgaveConfig} (hw : TargetConfigWf cfg)
    (h : lowerWith cfg p = .ok ir) (hs : Independent sys) {fuel : Nat}
    (run : eval p (handler sys) fuel s = .stop c t) :
    ∃ n loc, packedSemantics.runFuel ir sys n (s.vm 0) = .halt c (t.vm loc) := by
  obtain ⟨H, P, -⟩ := lowered hw h
  obtain ⟨body, last⟩ := P.parts
  have sim : Sim ir sys 0 (0 + (emit p).size + 1) s (eval p (handler sys) fuel s) :=
    (sim_exec H.ver H.cfg hs fuel p body s).bind fun u => sim_action H.ver H.cfg hs last u
  rw [run] at sim
  exact sim c t ⟨rfl, rfl⟩

theorem lower_simulates (h : lower p = .ok ir) (hs : Independent sys) {fuel : Nat}
    (run : eval p (handler sys) fuel s = .stop c t) :
    ∃ n loc, packedSemantics.runFuel ir sys n (s.vm 0) = .halt c (t.vm loc) :=
  lowerWith_simulates (targetConfigWf_forVersion .v0) h hs run

#trjitt_verify_axioms lowerWith_simulates
#trjitt_verify_axioms lower_simulates

/-! ## From AST evaluation to a native return -/

/-- StructuredImp has no guest function calls. A client can choose a
compact stack layout. The source and target use contiguous addressing. -/
def frontendWith (cfg : AgaveConfig) (hw : TargetConfigWf cfg) : VerifiedFrontend Stmt State Nat CompileErr where
  lower := lowerWith cfg
  initial s := s.vm 0
  result := State.vm
  Starts _ s := 11 ≤ s.regs.size
  Allows := Independent
  Halts p sys n s c t := eval p (handler sys) n s = .stop c t
  wf := lowerWith_wf hw
  entry h hx := ⟨hx, (lowered hw h).1.entry.symm, rfl⟩
  simulate h _ hs _ run := by
    obtain ⟨n, loc, e⟩ := lowerWith_simulates hw h hs run
    exact VerifiedFrontend.Realizes.exactRun (loc := loc) (fuel := n) e

def frontend := frontendWith config (targetConfigWf_forVersion .v0)

#trjitt_verify_axioms frontendWith

open VerifiedFrontend (image X64Ends Arm64Ends)

theorem structuredImp_x64_machine_sound (o : VerifiedFrontend.Pipeline) (workers : Nat) (order : Array UInt32)
    (h : lower p = .ok ir) (fit : 3 * (image 2 o workers order ir).code.size < 2 ^ 31)
    {site : X64AdequacyBundle.Site} (hsys : TargetSyscallWf sys) (ha : Independent sys)
    (host : X64AdequacyBundle.Host site (image 2 o workers order ir)
      (o.pass.run ir).version (o.pass.run ir).cfg sys)
    {m : X64AdequacyBundle.HostedState} (hx : 11 ≤ s.regs.size)
    (hm : X64AdequacyBundle.Entered host (s.vm 0) m) {fuel : Nat}
    (run : eval p (handler sys) fuel s = .stop c t) :
    ∃ loc, X64Ends (o.pass.run ir) (s.vm 0) host m c (t.vm loc) :=
  frontend.compile_to_x64_ends (p := p) (x := s) (y := t) (fuel := fuel)
    o workers order h fit hsys ha host hx hm run

theorem structuredImp_arm64_machine_sound (o : VerifiedFrontend.Pipeline) (workers : Nat) (order : Array UInt32)
    (h : lower p = .ok ir) (fit : (image 1 o workers order ir).code.size ≠ 0)
    {site : Arm64AdequacyBundle.Arm64Site} (hsys : TargetSyscallWf sys) (ha : Independent sys)
    (host : Arm64AdequacyBundle.Arm64Host site (image 1 o workers order ir)
      (o.pass.run ir).version (o.pass.run ir).cfg sys)
    {m : Arm64AdequacyBundle.ArmHostedState} (hx : 11 ≤ s.regs.size)
    (hm : Arm64AdequacyBundle.Entered host (s.vm 0) m) {fuel : Nat}
    (run : eval p (handler sys) fuel s = .stop c t) :
    ∃ loc, Arm64Ends host m c (t.vm loc) :=
  frontend.compile_to_arm64_ends (p := p) (x := s) (y := t) (fuel := fuel)
    o workers order h fit hsys ha host hx hm run

theorem structuredImp_rv64_machine_sound (o : VerifiedFrontend.Pipeline)
    (h : lower p = .ok ir) (fit : (Rv64.emit (o.pass.run ir)).size ≠ 0)
    (hsys : TargetSyscallWf sys) (ha : Independent sys) (hx : 11 ≤ s.regs.size)
    {fuel : Nat} (run : eval p (handler sys) fuel s = .stop c t) :
    ∃ loc, VerifiedFrontend.Rv64Ends (o.pass.run ir) sys (s.vm 0) c (t.vm loc) :=
  frontend.compileToRv64_ends (p := p) (x := s) (y := t) (fuel := fuel)
    o h fit hsys ha hx run

#trjitt_verify_axioms structuredImp_rv64_machine_sound
#trjitt_verify_axioms frontend
#trjitt_verify_axioms structuredImp_x64_machine_sound
#trjitt_verify_axioms structuredImp_arm64_machine_sound


/-! ## A closed example

Starting at one, double until the result reaches sixteen. The four iterations
charge eight units and the final return charges one. The native entry and
execution witnesses are in `tests/StructuredImp.lean`. -/

namespace Doubling

def source : Stmt := .repeatUntil (.act (.update .add 0 (.reg 0))) ⟨.lt, 0, .lit 16⟩

def input : State :=
  { regs := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], cu := 100,
    mem := canonicalStackGuestMem .v0 (config.maxCallDepth * config.stackFrameSize) }

theorem accepted : (lower source).toOption.isSome = true := by decide +kernel

def packed : PackedIrProg := (lower source).toOption.get accepted

theorem lowered_ok : lower source = .ok packed := by
  have get (r : Except CompileErr PackedIrProg) (h : r.toOption.isSome = true) :
      r = .ok (r.toOption.get h) := by cases r <;> first | rfl | cases h
  exact get _ accepted

def optimized := OptPreset.quick.pass.run packed

def x64 := image 2 .quick 1 #[] packed
def arm64 := image 1 .quick 1 #[] packed

theorem images :
    frontend.compile 2 .quick 1 #[] source = .ok x64 ∧
    frontend.compile 1 .quick 1 #[] source = .ok arm64 :=
  ⟨frontend.compile_ok _ _ _ _ (p := source) lowered_ok,
   frontend.compile_ok _ _ _ _ (p := source) lowered_ok⟩

private def answer : Flow → Option (ExitCode × UInt64 × Int64)
  | .stop code t => some (code, t.read 0, t.cu)
  | _ => none

theorem source_run : ∃ t, eval source (handler defaultSyscallHandler) 5 input = .stop .ok t ∧
    t.read 0 = 16 ∧ t.cu = 91 := by
  have e : answer (eval source (handler defaultSyscallHandler) 5 input) = some (.ok, 16, 91) :=
    by decide +kernel
  cases h : eval source (handler defaultSyscallHandler) 5 input <;> rw [h] at e
  · cases e
  · simp only [answer, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨_, by rw [e.1], e.2⟩
  · cases e

theorem packed_run : ∃ n v, packedSemantics.runFuel optimized defaultSyscallHandler n (input.vm 0) =
    .halt .ok v ∧ v.getReg 0 = 16 ∧ v.cu = 91 := by
  obtain ⟨t, run, ret, cu⟩ := source_run
  obtain ⟨n, _, v, hv, obs, _⟩ := frontend.runs (p := source) (x := input) (y := t)
    (fuel := 5) (code := .ok) .quick lowered_ok defaultSyscallHandler_targetWf
    default_independent (by show 11 ≤ input.regs.size; decide +kernel) run
  exact ⟨n, v, hv, (obs.2.2.2.2 rfl).trans ret, obs.2.1.trans cu⟩

#trjitt_verify_axioms images
#trjitt_verify_axioms source_run
#trjitt_verify_axioms packed_run

end Doubling
end Trjitt.StructuredImp
