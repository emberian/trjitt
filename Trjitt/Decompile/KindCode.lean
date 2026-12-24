-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCheck

/-!
# The code of a merged graph, and its check

A graph is run as an sBPF program of its own (`Q`), written by an allocator nobody trusts and compiled by the proved compiler. It works on the
memory the program would have: the same accounts, and a zeroed stack and heap, of which it uses some words for itself. `codeOk` follows `Q`
along the graph with the check's own `kstep`: a register or a word of `Q` holds a value of the graph (`KSt`), and a word that `Q` keeps for itself is
a store the graph does not have.

`Q` may always give up (`r0 = 0`). So it has to be able to take back what it did to the accounts, wherever it stops. Before it changes eight bytes
of an account for the first time it writes them, and then their address, into the next free pair of words of its journal (`QSt.top`), which
starts out zero. `KindUndo.lean` puts them back, the last pair first.

A system call finds the program's units in the word `Lay.units`, and leaves them there (`metered`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- Where the code keeps what others look for: addresses on the stack. -/
structure Lay where
  /-- What the program returns. -/
  ret : UInt64
  /-- The units: for a system call, and at the end. -/
  units : UInt64
  /-- The journal: pairs of words from here, `pairs` of them. -/
  jnl : UInt64
  pairs : Nat
  /-- The host has a copy of the accounts and puts them back itself: the code keeps no journal. A graph with calls into other programs needs that. -/
  free : Bool := false
  /-- Ranges of the stack that are the code's own. A call that may look at anything finds zeros there (`veiled`). -/
  own : List (Nat × Nat) := []
  deriving Repr, Inhabited

def Lay.jEnd (Y : Lay) : Nat := Y.jnl.toNat + 16 * Y.pairs

/-- What is known of the code's state. -/
structure QSt where
  st : KSt
  /-- The next free pair of the journal; all from here on are zero. -/
  top : Vl
  /-- Addresses of eight bytes that are in the journal. -/
  logged : List Vl
  deriving Repr, Inhabited

/-- All the bytes that a call or a store changes here are the stack's or the heap's. -/
def QSt.mine (L : Lims) (s : QSt) (a : Vl) (n : Nat) : Bool :=
  match s.st.span a with
  | some (l, h) => decide (0x200000000 ≤ l ∧ h + n ≤ 0x200000000 + L.stack) || decide (0x300000000 ≤ l ∧ h + n ≤ 0x300000000 + L.heap)
  | none => false

/-- The `n` bytes at `a` are in the journal. -/
def QSt.saved (s : QSt) (a : Vl) (n : Nat) : Bool :=
  (List.range n).all fun i => s.logged.any fun b => match (a.plus i.toUInt64).behind b with
    | some d => decide (d.toNat < 8)
    | none => false

/-- The journal is not touched. -/
def QSt.clear (Y : Lay) (s : QSt) (a : Vl) (n : Nat) : Bool :=
  match s.st.span a with
  | some (l, h) => decide (h + n ≤ 2 ^ 64 ∧ (h + n ≤ Y.jnl.toNat ∨ Y.jEnd ≤ l))
  | none => false

/-- These bytes are not the code's own. -/
def KSt.off (σ : KSt) (Y : Lay) (a : Vl) (n : Nat) : Bool :=
  match σ.span a with
  | some (l, h) => Y.own.all fun r => decide (h + n ≤ r.1 ∨ r.2 ≤ l)
  | none => false

/-- Where a journal is not kept, the graph's next store must not be to the code's own words: they stay zero in the graph's memory. -/
def KSt.apartFrom (σ : KSt) (Y : Lay) (t : GTree) : Bool := !Y.free || match t with
  | .op (.store w a _) _ => σ.off Y a w.bytes.toNat
  | _ => true

/-- The code may change these bytes. -/
def QSt.may (L : Lims) (Y : Lay) (s : QSt) (a : Vl) (n : Nat) : Bool := s.clear Y a n && (s.mine L a n || s.saved a n)

/-- `mov64 r0, 0; exit` lies at `pc`. -/
def missAt (Q : VerifiedProgram) (pc : Nat) : Bool :=
  decide (pc + 1 < Q.numSlots) && decide (Q.insns[pc]! = some (.alu64Imm .mov 0 0)) && decide (Q.insns[pc + 1]! = some .exit)

/-- An operation whose value nobody needs need not be done, if it cannot fail. -/
def idle (L : Lims) : GOp → Bool
  | .alu _ _ op _ _ => calm op
  | .endian .. => true
  | .load w (.k c) => L.own c.toNat w.bytes.toNat
  | _ => false

/-! ## One instruction -/

/-- The pair at `top` is complete: it has the address `a`, and what is at `a` now. -/
def QSt.pair (Y : Lay) (s : QSt) (a : Vl) : Option QSt :=
  match s.st.span s.top, s.st.span a with
  | some (l, h), some (la, _) =>
    if Y.jnl.toNat ≤ l ∧ h + 16 ≤ Y.jEnd ∧ 0 < la ∧ s.clear Y a 8 = true then some { s with top := s.top.plus 16, logged := a :: s.logged } else none
  | _, _ => none

/-- There is a free pair. -/
def QSt.room (Y : Lay) (s : QSt) : Bool := match s.st.span s.top with | some (_, h) => decide (h + 16 ≤ Y.jEnd) | none => false

/-- What a store may do: complete a pair with an address whose word is in the pair already, write the first half of a pair, or change bytes that are the code's
own or in the journal. `σ'`: the state behind it. -/
def QSt.store (L : Lims) (Y : Lay) (s : QSt) (σ' : KSt) (w : MemWidth) (a x : Vl) : Option QSt :=
  if Y.free = true then some { s with st := σ' } else
  if a = s.top then
    if w = .b8 ∧ (s.st.find x .b8).isSome ∧ s.st.find x .b8 = s.st.find (s.top.plus 8) .b8 then (s.pair Y x).map ({ · with st := σ' }) else none
  else if s.may L Y a w.bytes.toNat || (decide (w = .b8 ∧ a = s.top.plus 8) && s.room Y) then some { s with st := σ' } else none

/-- The address and the value of a store. -/
def storeOf (σ : KSt) : Insn → Option (MemWidth × Option Vl × Option Vl)
  | .stx w d s off => some (w, (σ.reg d).map (·.plus (offV off)), σ.reg s)
  | .stImm w d off imm => some (w, (σ.reg d).map (·.plus (offV off)), some (.k (sext32To64 imm)))
  | _ => none

inductive QNext where
  | one (s : QSt) (t : GTree)
  | two (s : QSt) (t : GTree) (r : QSt) (u : GTree)

def negate : JmpCond → Option JmpCond
  | .eq => some .ne | .ne => some .eq | .gt => some .le | .le => some .gt | .ge => some .lt | .lt => some .ge
  | .sgt => some .sle | .sle => some .sgt | .sge => some .slt | .slt => some .sge | .set => none

def swapped : JmpCond → JmpCond
  | .gt => .lt | .lt => .gt | .ge => .le | .le => .ge | .sgt => .slt | .slt => .sgt | .sge => .sle | .sle => .sge | c => c

/-- A conditional jump: its condition, what it compares and where it goes. -/
def jumpOf (σ : KSt) : Insn → Option (JmpCond × Option Vl × Option Vl × Nat)
  | .jcc64Imm c d off imm => some (c, σ.reg d, some (.k (sext32To64 imm)), jumpTargetPc σ.pc off)
  | .jcc64Reg c d s off => some (c, σ.reg d, σ.reg s, jumpTargetPc σ.pc off)
  | _ => none

/-- `if c a b` in the code asks what `if c' a' b'` asks in the graph; `false`: the other way round. -/
def asks (c : JmpCond) (a b : Vl) (c' : JmpCond) (a' b' : Vl) : Option Bool :=
  if (c = c' ∧ a = a' ∧ b = b') ∨ (swapped c = c' ∧ a = b' ∧ b = a') then some true
  else match negate c with
    | some d => if (d = c' ∧ a = a' ∧ b = b') ∨ (swapped d = c' ∧ a = b' ∧ b = a') then some false else none
    | none => none

/-- A jump that `kstep` does not know: the graph's branch in other words, or one that gives up on one side. -/
def qjump (Q : VerifiedProgram) (s : QSt) (t : GTree) : Option QNext :=
  if s.st.pc ≥ Q.numSlots then none else
  match (Q.insns[s.st.pc]!).bind (jumpOf s.st) with
  | some (c, some a, some b, taken) =>
    let nx := s.st.pc + 1
    let yes := (s.st.side false c a b true).next taken
    let no := (s.st.side false c a b false).next nx
    match t with
    | .br false c' a' b' y n =>
      match asks c a b c' a' b' with
      | some true => some (.two { s with st := yes } y { s with st := no } n)
      | some false => some (.two { s with st := yes } n { s with st := no } y)
      | none => one s t taken nx yes no
    | _ => one s t taken nx yes no
  | _ => none
where
  one (s : QSt) (t : GTree) (taken nx : Nat) (yes no : KSt) : Option QNext :=
    if !s.st.frames.isEmpty then none else if missAt Q taken then some (.one { s with st := no } t) else if missAt Q nx then some (.one { s with st := yes } t) else none

/-- One instruction of the code. `none`: refused. -/
def qstep (Q : VerifiedProgram) (L : Lims) (Y : Lay) (s : QSt) (t : GTree) : Option QNext :=
  if s.st.apartFrom Y t = false then none else
  match kstep Q L s.st t with
  | some (.one σ' t') =>
    match (Q.insns[s.st.pc]!).bind (storeOf s.st) with
    | none => some (.one { s with st := σ' } t')
    | some (w, some a, some x) => (s.store L Y σ' w a x).map (.one · t')
    | some _ => none
  | some (.two σ₁ t₁ σ₂ t₂) => some (.two { s with st := σ₁ } t₁ { s with st := σ₂ } t₂)
  | some .halt => none
  | none => qjump Q s t

/-- Three instructions that fill a pair: `ldxdw d, [a]; stxdw [top + 8], d; stxdw [top], b`, where `b` holds `a`. What `d` holds then nobody knows. -/
def qpair (L : Lims) (Y : Lay) (s : QSt) (i₀ i₁ i₂ : Insn) : Option QSt :=
    if Y.free = true then none else
    match i₀, i₁, i₂ with
    | .ldx .b8 d r off, .stx .b8 r₁ d' off₁, .stx .b8 r₂ b off₂ =>
      match s.st.reg b, s.st.span s.top with
      | some a, some (l, h) =>
        if d.toNat < 10 ∧ d' = d ∧ r₁ ≠ d ∧ r₂ ≠ d ∧ b ≠ d ∧ (s.st.reg r).map (·.plus (offV off)) = some a ∧ (s.st.reg r₁).map (·.plus (offV off₁)) = some (s.top.plus 8) ∧
            (s.st.reg r₂).map (·.plus (offV off₂)) = some s.top ∧ L.own l (h + 16 - l) = true then
          (s.pair Y a).map fun s' =>
            let gone := s.st.spoil0 s.st (s.top, 16)
            { s' with st := ({ gone.set d none with pc := s.st.pc + 3, units := none }).spill l (h + 16) }
        else none
      | _, _ => none
    | _, _, _ => none

def qlog (Q : VerifiedProgram) (L : Lims) (Y : Lay) (s : QSt) : Option QSt :=
  if s.st.pc + 2 < Q.numSlots then
    match Q.insns[s.st.pc]!, Q.insns[s.st.pc + 1]!, Q.insns[s.st.pc + 2]! with
    | some i₀, some i₁, some i₂ => qpair L Y s i₀ i₁ i₂
    | _, _, _ => none
  else none

/-! ## Arriving, calling and ending -/

/-- What the notes say of a node (`r`) holds in the state `s`, when the parameters are `args`. -/
def qentails (Y : Lay) (s r : QSt) (args : Array Vl) : Bool :=
  entails s.st r.st args && r.logged.all (fun b => s.logged.any (· == b.sub args)) &&
    match s.top, r.top with
    | .k a, .k b => decide (a ≤ b ∧ (b - a) % 16 = 0 ∧ b.toNat ≤ Y.jEnd)
    | a, b => a == b.sub args

/-- The state behind a system call: its answer in `r0`, the units in their word. -/
def QSt.after (Y : Lay) (s : QSt) (C : CallSpec) (h : UInt32) : QSt :=
  let τ := s.st.spoil (C.writes h)
  let τ := s.st.spoil0 τ (.k Y.units, 8)
  { s with st := { τ.set 0 (some (.v s.st.n 0)) with pc := s.st.pc + 1, units := none, n := s.st.n + 2, cells := ⟨.k Y.units, .b8, .v (s.st.n + 1) 0⟩ :: τ.cells } }

/-- The part is given by the first `n` arguments of the call. -/
def Part.args (n : Nat) : Part → Bool
  | .fixed r _ => 1 ≤ r.toNat && r.toNat ≤ 5 && r.toNat ≤ n
  | .beyond _ => true
  | .upTo r l | .table r l | .slices r l => 1 ≤ r.toNat && r.toNat ≤ 5 && r.toNat ≤ n && 1 ≤ l.toNat && l.toNat ≤ 5 && l.toNat ≤ n

/-- Which bytes these are does not depend on the memory. -/
def Part.plain : Part → Bool
  | .slices .. => false
  | _ => true

/-- A table does not go past the last address. -/
def KSt.short (σ : KSt) : Part → Bool
  | .slices r l => match σ.part (.table r l) with
    | some ps => ps.all fun s => match σ.span s.1 with
      | some (_, h) => decide (h + s.2 ≤ 2 ^ 64)
      | none => false
    | none => false
  | _ => true

/-- All is ready for a call that the graph has: the units are in their word, the code may change what the call writes, and nothing that is read differs. -/
def qfits (L : Lims) (C : CallSpec) (Y : Lay) (s : QSt) (h : UInt32) (regs : Array Vl) (u : Vl) : Bool :=
    let σ := s.st
    regs.size == 5 &&
      (List.range 5).all (fun i => decide (C.args h ≤ i) || σ.regs.getD (i + 1) none == some (regs.getD i (.k 0))) && σ.find (.k Y.units) .b8 == some u &&
      σ.stale.any (fun r => decide (r.1 ≤ Y.units.toNat ∧ Y.units.toNat + 8 ≤ r.2)) && s.clear Y (.k Y.units) 8 &&
      (match C.reads h with
        | some ps => σ.readable (some ps) && ps.all fun q => q.args (C.args h) && σ.short q
        -- it may look at anything: then only the code's own words may differ
        | none => Y.free && σ.stale.all fun r => Y.own.any fun o => decide (o.1 ≤ r.1 ∧ r.2 ≤ o.2)) &&
      (match C.writes h with
        | some ps => ps.all fun q => (!Y.free || (q.plain && q.args (C.args h))) && match σ.part q with
          | some l => l.all fun r => if Y.free then σ.off Y r.1 r.2 else s.may L Y r.1 r.2
          | none => false
        | none => false)

/-- The code is at such a call. -/
def qready (Q : VerifiedProgram) (L : Lims) (C : CallSpec) (Y : Lay) (s : QSt) (h : UInt32) (regs : Array Vl) (u : Vl) : Bool :=
  (decide (s.st.pc < Q.numSlots) && decide (Q.insns[s.st.pc]! = some (.callSyscall h))) && qfits L C Y s h regs u

/-- The code is at the call that ends the tree. Behind it the way to the next node is still to go. -/
def qcall (Q : VerifiedProgram) (L : Lims) (C : CallSpec) (Y : Lay) (s : QSt) (t : GTree) : Option (QSt × GTree) :=
  match t with
  | .call h regs u j args => if qready Q L C Y s h regs u then some (s.after Y C h, .jump j args) else none
  | _ => none

/-- All is ready for the end: `r0 = 1`, the program's value and units in their words, and the units not below zero. -/
def qends (Y : Lay) (s : QSt) (t : GTree) : Bool :=
  match t with
  | .done r u =>
    let σ := s.st
    σ.frames.isEmpty && σ.reg 0 == some (.k 1) && σ.find (.k Y.ret) .b8 == some r &&
      σ.find (.k Y.units) .b8 == some u && match σ.span u with | some (_, h) => decide (h < 2 ^ 63) | none => false
  | _ => false

/-- The code ends here. -/
def qdone (Q : VerifiedProgram) (Y : Lay) (s : QSt) (t : GTree) : Bool :=
  (decide (s.st.pc < Q.numSlots) && decide (Q.insns[s.st.pc]! = some .exit)) && qends Y s t

/-- Follow the code from `s` along the tree. `moved`: at least one instruction since the node. -/
def qchk (Q : VerifiedProgram) (L : Lims) (C : CallSpec) (Y : Lay) (A : Array QSt) : Nat → Bool → QSt → GTree → Bool
  | 0, _, _, _ => false
  | n + 1, moved, s, t =>
    let arrived := moved && match t with
      | .jump j args => match A[j]? with
        | some r => qentails Y s r args
        | none => false
      | _ => false
    (missAt Q s.st.pc && s.st.frames.isEmpty) || arrived || qdone Q Y s t || match qcall Q L C Y s t with
      | some (s, t) => qchk Q L C Y A n true s t
      | none => match qstep Q L Y s t with
        | some (.one s t) => qchk Q L C Y A n true s t
        | some (.two s t r u) => qchk Q L C Y A n true s t && qchk Q L C Y A n true r u
        | none => match qlog Q L Y s with
          | some s => qchk Q L C Y A n true s t
          | none => match t with
            | .op o t => idle L o && qchk Q L C Y A n moved { s with st := { s.st with n := s.st.n + 1 } } t
            | _ => false

/-- The notes that come with the code: its state at every node, where it keeps things, and enough instructions for every node. -/
structure Notes where
  states : Array QSt
  lay : Lay
  fuel : Nat
  deriving Inhabited

def QSt.wf (L : Lims) (s : QSt) : Bool := s.st.wf L && s.top.ok s.st.n && s.logged.all (·.ok s.st.n)

/-- The words of its own that the code may keep: on the stack, the word of the units among them. -/
def Lay.wf (L : Lims) (Y : Lay) : Bool :=
  (Y.own.all fun r => decide (0x200000000 ≤ r.1 ∧ r.2 ≤ 0x200000000 + L.stack)) && L.own Y.units.toNat 8 && L.own Y.jnl.toNat (16 * Y.pairs) && decide (0 < Y.pairs ∧ Y.jEnd < 2 ^ 64)

/-- How the code starts: `r1` and `r2` as the program, the units in `r3`. -/
def codeStart (Q : VerifiedProgram) (L : Lims) (Y : Lay) : QSt :=
  { st := { pc := Q.entryPc, regs := #[none, some (.k 0x400000000), some (.v 0 0), some (.v 1 0), none, none, none, none, none, none, some (.k 0x200001000)],
            frames := [], units := none, cells := [], stale := [], bnds := [], n := 2, zero := [(0x200000000, 0x200000000 + L.stack), (0x300000000, 0x300000000 + L.heap)] },
    top := .k Y.jnl, logged := [] }

/-- **The check of the code.** -/
def codeOk (Q : VerifiedProgram) (L : Lims) (C : CallSpec) (ver : Version) (G : Graph) (N : Notes) : Bool :=
  Q.version == ver && !Q.cfg.enableStackFrameGaps && N.lay.wf L && N.states.all (QSt.wf L) &&
    (match N.states[0]? with | some s => qentails N.lay (codeStart Q L N.lay) s #[.v 0 0, .v 1 0] | none => false) &&
    (List.range N.states.size).all fun j => match N.states[j]? with | some s => qchk Q L C N.lay N.states N.fuel false s (G.nodes.getD j .miss) | none => true

/-! ## System calls -/

/-- `new`, but the code's own words of the stack as in `old`. -/
def coverMem (own : List (Nat × Nat)) (old new : GuestMem) : GuestMem :=
  { new with stack := { new.stack with data := ⟨Array.ofFn (n := new.stack.data.size) fun i =>
      if own.any fun r => decide (r.1 ≤ 0x200000000 + i.1 ∧ 0x200000000 + i.1 < r.2) then old.stack.data.get! i.1 else new.stack.data.get! i.1⟩ } }

/-- The memory without the code's own words: zeros there. -/
def blankMem (own : List (Nat × Nat)) (m : GuestMem) : GuestMem :=
  { m with stack := { m.stack with data := ⟨Array.ofFn (n := m.stack.data.size) fun i =>
      if own.any fun r => decide (r.1 ≤ 0x200000000 + i.1 ∧ 0x200000000 + i.1 < r.2) then 0 else m.stack.data.get! i.1⟩ } }

/-- A call that may look at anything does not see the code's own words, and they stay. -/
def veiled (sys : SyscallHandler) (C : CallSpec) (Y : Lay) : SyscallHandler := fun h st =>
  if (C.reads h).isNone then
    match sys h { st with mem := blankMem Y.own st.mem } with
    | .cont q => .cont { q with mem := coverMem Y.own st.mem q.mem }
    | .halt c q => .halt c { q with mem := coverMem Y.own st.mem q.mem }
  else sys h st

/-- A system call of the code: the handler sees the program's units, not the code's, and they are in the word `at_` before and after. -/
def metered (sys : SyscallHandler) (at_ : UInt64) : SyscallHandler := fun h st =>
  match st.mem.load .b8 at_ with
  | none => .halt .syscallAbort st
  | some u =>
    if 2 ^ 63 ≤ u.toNat then .halt .syscallAbort st else
    match sys h { st with cu := u.toInt64 } with
    | .halt _ q => .halt .syscallAbort { q with cu := st.cu }
    | .cont q => match q.mem.store .b8 at_ q.cu.toUInt64 with
      | none => .halt .syscallAbort { q with cu := st.cu }
      | some m => .cont { q with mem := m, cu := st.cu }

end Trjitt.Decompile.Kind
