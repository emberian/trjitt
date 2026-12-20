import Trjitt.Decompile.HigherOrderCF
import Trjitt.Decompile.Generate
import Trjitt.Decompile.SymPlan

/-!
# Static block certificates and two-continuation lifting

Each row pins the relocated word(s) and the verified instruction. No CFG fact
is trusted. Joins use the resulting PC, including after indirect calls, returns
and syscalls. A cut transfers the whole VM to the caller's continuation.
-/
namespace Trjitt.Decompile.AutoLift
open Sbpf HigherOrderCF

structure Row where
  pc : Nat
  word : UInt64
  high : Option UInt64
  op : Option Insn
  deriving Inhabited

abbrev Block := List Row

def Row.check (text : ByteArray) (p : VerifiedProgram) (r : Row) : Bool :=
  let wide := r.op.any (·.slots == 2)
  decide (r.pc < p.numSlots) && decide (p.insns[r.pc]? = some r.op) &&
  decide (8 * (r.pc + (if wide then 2 else 1)) ≤ text.size) &&
  decide (readU64LE text (8 * r.pc) = r.word) &&
  decide (r.high = if wide then some (readU64LE text (8 * (r.pc + 1))) else none)

theorem Row.fetch {text : ByteArray} {p : VerifiedProgram} {r : Row}
    (h : r.check text p) : r.pc < p.numSlots ∧ p.insns[r.pc]! = r.op := by
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨lt, e⟩, _⟩, _⟩, _⟩ := h
  obtain ⟨hs, he⟩ := getElem?_eq_some_iff.mp e
  exact ⟨lt, (getElem!_pos p.insns r.pc hs).trans he⟩

theorem Row.instruction {text : ByteArray} {p : VerifiedProgram} {r : Row} {i : Insn}
    (h : r.check text p) (hi : r.op = some i) : Fetch p r.pc i :=
  ⟨(fetch h).1, (fetch h).2.trans hi⟩

/-- Branch on the pre-instruction register file, after checking the meter.
Even a zero-offset jump has two distinct proof obligations. -/
def branch (s : VmState) (test : Bool) (off : Int16) (K : VmState → Prop) (Φ : Post) : Prop :=
  if s.cu ≤ 0 then Φ .outOfCompute s else
    (test = true → K { s with pc := jumpTargetPc s.pc off, cu := s.cu - 1 }) ∧
    (test = false → K { s with pc := s.pc + 1, cu := s.cu - 1 })

def transition (p : VerifiedProgram) (sys : SyscallHandler) (op : Option Insn)
    (K : VmState → Prop) (Φ : Post) (s : VmState) : Prop :=
  match op with
  | some (.jcc64Imm c d o v) => branch s (evalJcc64 c (s.getReg d) (sext32To64 v)) o K Φ
  | some (.jcc64Reg c d a o) => branch s (evalJcc64 c (s.getReg d) (s.getReg a)) o K Φ
  | some (.jcc32Imm c d o v) => branch s (evalJcc32 c (s.getReg d) (sext32To64 v)) o K Φ
  | some (.jcc32Reg c d a o) => branch s (evalJcc32 c (s.getReg d) (s.getReg a)) o K Φ
  | _ =>
    match lower p op sys s with
    | .cont t => K t
    | .halt c t => Φ c t

def pre (p : VerifiedProgram) (sys : SyscallHandler) (K : VmState → Prop) (Φ : Post) :
    Block → VmState → Prop
  | [], s => K s
  | r :: rs, s => s.pc = r.pc ∧ transition p sys r.op (pre p sys K Φ rs) Φ s

private theorem branch_result {s : VmState} {test : Bool} {off : Int16}
    {K : VmState → Prop} {Φ : Post} (h : branch s test off K Φ) (hc : ¬s.cu ≤ 0) :
    K { s with pc := if test then jumpTargetPc s.pc off else s.pc + 1, cu := s.cu - 1 } := by
  rw [branch, ite_eq_right hc] at h
  cases test with
  | true => exact h.1 rfl
  | false => exact h.2 rfl

theorem transition_sound {p : VerifiedProgram} {sys : SyscallHandler}
    {s : VmState} {op : Option Insn} {K : VmState → Prop} {Φ : Post}
    (lt : s.pc < p.numSlots) (he : p.insns[s.pc]! = op) (h : transition p sys op K Φ s) :
    match stepInsn p sys s with
    | .cont t => K t
    | .halt c t => Φ c t := by
  rw [← fetch_eq, he, ← lower_eq]
  cases op with
  | none => exact h
  | some i =>
    cases i <;> try exact h
    all_goals
      rw [lower_eq, fetched]
      by_cases hc : s.cu ≤ 0
      · rw [ite_eq_left hc]
        simpa only [transition, branch, ite_eq_left hc] using h
      · rw [ite_eq_right hc, ite_eq_right (Nat.not_le.mpr lt)]
        simp only [transition] at h
        exact branch_result h hc

theorem block_sound {text : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler}
    {K : VmState → Prop} {Φ : Post} {rs : Block} {s : VmState}
    (hc : rs.all (Row.check text p)) (h : pre p sys K Φ rs s) :
    WPK p sys K Φ rs.length s := by
  induction rs generalizing s with
  | nil => exact .pure h
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨lt, he⟩ := Row.fetch hc.1
    obtain ⟨hp, ht⟩ := h
    rw [← hp] at lt he
    have hu := transition_sound lt he ht
    cases hs : stepInsn p sys s with
    | halt c t => rw [hs] at hu; exact .halt hs hu
    | cont t => rw [hs] at hu; exact .step hs (ih hc.2 hu)

/-- A balanced PC index. A bad pivot can cause a miss, never a false proof. -/
inductive Chart where
  | leaf (pc : Nat) (rows : Block)
  | fork (pivot : Nat) (left right : Chart)

def Chart.valid (text : ByteArray) (p : VerifiedProgram) : Chart → Prop
  | .leaf _ rs => rs.all (Row.check text p)
  | .fork _ l r => l.valid text p ∧ r.valid text p

def Chart.check (text : ByteArray) (p : VerifiedProgram) : Chart → Bool
  | .leaf _ rs => rs.all (Row.check text p)
  | .fork _ l r => l.check text p && r.check text p

theorem Chart.checked {text : ByteArray} {p : VerifiedProgram} {g : Chart}
    (h : g.check text p) : g.valid text p := by
  induction g with
  | leaf => exact h
  | fork _ _ _ a b =>
    rw [Chart.check, Bool.and_eq_true] at h
    exact ⟨a h.1, b h.2⟩

structure Cert (elf : ByteArray) (ver : Version) (entry : Nat) (g : Chart) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = ver
  start : image.entryPc = entry
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image) = .ok prog
  blocks : g.valid image.text prog

def certify (elf : ByteArray) (ver : Version) (entry : Nat) (g : Chart) :
    Except String (Cert elf ver entry g) := do
  match hl : parseElf elf with
  | .error e => throw s!"ELF relocation failed {repr e}"
  | .ok image =>
    if hv : image.version = ver then
      if he : image.entryPc = entry then
        match hp : verifyProgramWithConfig image.version image.text image.entryPc
            (AgaveConfig.forElf image) with
        | .error e => throw s!"verification failed {repr e}"
        | .ok p =>
          if hc : g.check image.text p then return ⟨image, p, hl, hv, he, hp, Chart.checked hc⟩
          else throw "relocated instruction mismatch"
      else throw "ELF entry mismatch"
    else throw "sBPF version mismatch"

def Chart.find (pc : Nat) : Chart → Option Block
  | .leaf k rs => if pc == k then some rs else none
  | .fork mid l r => if pc < mid then l.find pc else r.find pc

theorem Chart.found {text : ByteArray} {p : VerifiedProgram} {g : Chart} {rs : Block} {pc : Nat}
    (h : g.valid text p) (he : g.find pc = some rs) : rs.all (Row.check text p) := by
  induction g with
  | leaf =>
    rw [Chart.find] at he
    split at he <;> cases he
    exact h
  | fork _ _ _ a b =>
    rw [Chart.find] at he
    split at he
    · exact a h.1 he
    · exact b h.2 he

/-- Inline at most this many blocks. Remaining visits, unlifted destinations
and unknown targets use the supplied boundary predicate. -/
def walk (p : VerifiedProgram) (sys : SyscallHandler) (g : Chart) (K : VmState → Prop)
    (Φ : Post) (inside : Nat → Bool) : Nat → VmState → Prop
  | 0, s => K s
  | n+1, s =>
    if !inside s.pc then K s else
    match g.find s.pc with
    | none => K s
    | some rs => pre p sys (walk p sys g K Φ inside n) Φ rs s

theorem walk_wp {inside : Nat → Bool} {text : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler} {g : Chart}
    {K : VmState → Prop} {Φ : Post} {n : Nat} {s : VmState}
    (hc : g.valid text p) (h : walk p sys g K Φ inside n s)
    (k : ∀ t, K t → WP p sys Φ t) : WP p sys Φ s := by
  induction n generalizing s with
  | zero => exact k _ h
  | succ n ih =>
    rw [walk] at h
    split at h
    · exact k _ h
    cases he : g.find s.pc with
    | none => rw [he] at h; exact k _ h
    | some rs =>
      rw [he] at h
      exact (block_sound (Chart.found hc he) h).toWP (fun _ ht => ih ht)

#trjitt_verify_axioms certify
#trjitt_verify_axioms Row.fetch
#trjitt_verify_axioms branch_result
#trjitt_verify_axioms transition_sound
#trjitt_verify_axioms Chart.checked
#trjitt_verify_axioms Chart.found
#trjitt_verify_axioms Row.instruction
#trjitt_verify_axioms block_sound
#trjitt_verify_axioms walk_wp

open Summary

/-- A single bank shared by all call sites, indexed by the decoded target.
A missing entry is an unsolved obligation, including in truncated charts. -/
abbrev Bank (p : VerifiedProgram) (sys : SyscallHandler) :=
  (pc : Nat) → Option { S : Summary p sys // S.entry = pc }

variable {p : VerifiedProgram} {sys : SyscallHandler} {text : ByteArray}

abbrev Cont := Nat → VmState → Prop

def invoke (S : Summary p sys) (K : Cont) (n : Nat) (s : VmState) : Prop :=
  CallOk p s S.entry ∧ S.pre (enterCall p s S.entry) ∧ Budget s (S.bound + 1) ∧
  ∀ m t, m ≤ S.bound + 1 → CallerFramePreserved s t →
    t.cu = s.cu - Int64.ofInt m → S.post (enterCall p s S.entry) t → K (n+m) t

def Bank.install (B : Bank p sys) {pc : Nat} (proc : { S : Summary p sys // S.entry = pc }) :
    Bank p sys :=
  fun target => if h : pc = target then some ⟨proc.val,proc.property.trans h⟩ else B target

def Bank.call (B : Bank p sys) (pc : Nat) (K : Cont) (n : Nat) (s : VmState) : Prop :=
  match B pc with
  | some S => invoke S.val K n s
  | none => False

theorem Bank.reaches {B : Bank p sys} {pc n : Nat} {s : VmState} {K : Cont}
    (fetch : Fetch p s.pc (.callImm pc)) (h : B.call pc K n s) :
    ∃ m t, Reaches p sys s m t ∧ K (n+m) t := by
  unfold Bank.call at h
  cases hb : B pc with
  | none => rw [hb] at h; exact False.elim h
  | some S =>
    rw [hb] at h
    obtain ⟨ok, hpre, hbud, post⟩ := h
    have hf : Fetch p s.pc (.callImm S.val.entry) := by rw [S.property]; exact fetch
    obtain ⟨m,t,le,hr,fr,ret,r6,r7,r8,r9,r10,cu,hp⟩ := S.val.call hf ok hpre hbud
    exact ⟨m,t,hr,post m t le ⟨fr,ret,r6,r7,r8,r9,r10⟩ cu hp⟩

#trjitt_verify_axioms Bank.reaches

def direct : Option Insn → Option Nat
  | some (.callImm pc) => some pc
  | _ => none

def chunk (B : Bank p sys) (K : Cont) (Φ : Post) : Block → Cont
  | [], n, s => K n s
  | r :: rs, n, s =>
    s.pc = r.pc ∧
    match direct r.op with
    | some f => B.call f (chunk B K Φ rs) n s
    | none => transition p sys r.op (chunk B K Φ rs (n+1)) Φ s

/-- An interpreter for the continuation. Both total WP and the returning
procedure judgment are closed under prepending a certified run. -/
structure Closed (p : VerifiedProgram) (sys : SyscallHandler) (Φ : Post) (D : Cont) : Prop where
  cont : ∀ {s t n m}, Reaches p sys s m t → D (n+m) t → D n s
  halt : ∀ {s t c n}, stepInsn p sys s = .halt c t → Φ c t → D n s

theorem chunk_sound {rs : Block} {K D : Cont} {Φ : Post} {B : Bank p sys}
    (good : rs.all (Row.check text p)) (cl : Closed p sys Φ D)
    (k : ∀ n t, K n t → D n t) {n s} (h : chunk B K Φ rs n s) : D n s := by
  induction rs generalizing n s with
  | nil => exact k n s h
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at good
    obtain ⟨hp, h⟩ := h
    obtain ⟨hlt, he⟩ := Row.fetch good.1
    rw [← hp] at hlt he
    cases hd : direct r.op with
    | none =>
      rw [hd] at h
      have hi := transition_sound hlt he h
      cases hs : stepInsn p sys s with
      | halt c t => rw [hs] at hi; exact cl.halt hs hi
      | cont t =>
        rw [hs] at hi
        exact cl.cont (Reaches.cons hs (.refl t)) (ih good.2 hi)
    | some f =>
      rw [hd] at h
      have hf : r.op = some (.callImm f) := by
        unfold direct at hd
        split at hd <;> simp_all only [Option.some.injEq, reduceCtorEq]
      have fetch : Fetch p s.pc (.callImm f) := ⟨hlt, he.trans hf⟩
      obtain ⟨m,t,hr,hk⟩ := Bank.reaches (B := B) (K := chunk B K Φ rs) (n := n) fetch h
      exact cl.cont hr (ih good.2 hk)

structure Region where
  members : List Nat
  headers : List Nat

/-- Cross at most the acyclic interior between cut points. An attempted
overrun fails. No bound on the number of returns to the cut points. -/
def visit (g : Chart) (B : Bank p sys) (reg : Region) (K : Cont) (Φ : Post) :
    Nat → Cont
  | 0, _, _ => False
  | depth+1, n, s => match g.find s.pc with
    | none => False
    | some rs => chunk B (fun m t =>
        if reg.headers.contains t.pc || !reg.members.contains t.pc ||
            rs.getLast?.any (fun r => r.op == some .exit) then K m t
        else visit g B reg K Φ depth m t) Φ rs n s

theorem visit_sound {g : Chart} {reg : Region} {D K : Cont} {Φ : Post} {B : Bank p sys}
    (good : g.valid text p) (cl : Closed p sys Φ D) (k : ∀ n t, K n t → D n t)
    {d n s} (h : visit g B reg K Φ d n s) : D n s := by
  induction d generalizing n s with
  | zero => exact False.elim h
  | succ d ih =>
    rw [visit] at h
    cases he : g.find s.pc with
    | none => rw [he] at h; exact False.elim h
    | some rs =>
      rw [he] at h
      refine chunk_sound (Chart.found good he) cl ?_ h
      intro m t ht
      split at ht
      · exact k m t ht
      · exact ih ht

def cycle (g : Chart) (B : Bank p sys) (reg : Region) (Φ : Post)
    (Inv : VmState → Prop) (rank : VmState → Nat := fun s => s.cu.toInt.toNat) :=
  ∀ s, s.pc ∈ reg.headers → Inv s →
    visit g B reg (fun _ t => if t.pc ∈ reg.headers then rank t < rank s ∧ Inv t
      else WP p sys Φ t) Φ reg.members.length 0 s

theorem cycle_wp {g : Chart} {reg : Region} {B : Bank p sys} {Φ : Post}
    {Inv : VmState → Prop} {rank : VmState → Nat}
    (good : g.valid text p) (body : cycle g B reg Φ Inv rank) :
    ∀ s, s.pc ∈ reg.headers → Inv s → WP p sys Φ s := by
  have cl : Closed p sys Φ (fun _ t => WP p sys Φ t) :=
    ⟨fun h k => WP.bind_reaches h k, fun h k => WP.step_halt h k⟩
  intro s
  induction s using (measure rank).wf.induction with
  | h s ih =>
    intro hs hi
    refine visit_sound good cl ?_ (body s hs hi)
    intro _ t ht
    split at ht
    · rename_i hmem
      exact ih t ht.1 hmem ht.2
    · exact ht

/-- Executable counterpart. Resume after any number of block visits.
A nested frame stays inside until the helper has returned. -/
def Region.segment (reg : Region) (g : Chart) (p : VerifiedProgram) : Segment p :=
  Segment.loop (fun s t => (g.find t.pc).isSome &&
      ((t.frames.size == s.frames.size && reg.members.contains t.pc) ||
        t.frames.size > s.frames.size))
    (Segment.join fun pc =>
      ((g.find pc).getD []).foldr (fun r seg => Segment.prepend r.pc seg) (.done p))

/-- The executable component may be interrupted at any checkpoint.
After resumption, its result satisfies the same unbounded proof, by
the iteration equation used by Segment.loop. -/
theorem Region.resume {reg : Region} {g : Chart} {s : VmState} {Φ : Post}
    (h : WP p sys Φ s) :
    ∃ k code out, Φ code out ∧ ∀ fuel, k ≤ fuel → ∀ stop,
      ((reg.segment g p).run sys stop fuel s).resume p sys = .halt code out := by
  obtain ⟨k,c,t,run,post⟩ := h.to_runFuel
  exact ⟨k,c,t,post,fun fuel le stop => ((reg.segment g p).sound sys stop fuel s).trans (run fuel le)⟩

#trjitt_verify_axioms Region.resume

def Returns (s : VmState) (bound : Nat) (post : VmState → VmState → Prop) : Cont :=
  fun n t => n ≤ bound ∧ Returned s t ∧ t.cu = s.cu - Int64.ofInt n ∧ post s t

/-- Procedure invariants count instructions since entry. On a back edge
the remaining allowance strictly decreases. Returning discharges the
actual frame-pop and CU equations, even for indirect control flow. -/
def Procedure (g : Chart) (B : Bank p sys) (reg : Region) (pc bound : Nat)
    (P : VmState → Prop) (Q : VmState → VmState → Prop) (I : VmState → Cont) :=
  ∀ s, s.pc = pc → 0 < s.frames.size → P s → Budget s bound →
    I s 0 s ∧ ∀ n u, I s n u →
    visit g B reg (fun m t => Returns s bound Q m t ∨
      n < m ∧ m ≤ bound ∧ I s m t) (fun _ _ => False) reg.members.length n u

def summarize {g : Chart} {B : Bank p sys} {reg : Region} {pc bound : Nat}
    {P : VmState → Prop} {Q : VmState → VmState → Prop} {I : VmState → Cont}
    (good : g.valid text p) (body : Procedure g B reg pc bound P Q I) : Summary p sys where
  entry := pc
  pre := P
  post := Q
  bound := bound
  sound := by
    intro s hpc hf hpre hb
    obtain ⟨initial, step⟩ := body s hpc hf hpre hb
    let D : Cont := fun n u => Runs p sys u (fun m t => Returns s bound Q (n+m) t)
    have cl : Closed p sys (fun _ _ => False) D := by
      constructor
      · intro u t n m hr hd
        obtain ⟨k, v, hk, hv⟩ := hd
        exact ⟨m+k, v, hr.trans hk, by simpa only [Nat.add_assoc] using hv⟩
      · intro _ _ _ _ _ h; contradiction
    have go : ∀ n u, I s n u → D n u := by
      intro n
      induction n using (measure (fun n => bound - n)).wf.induction with
      | h n ih =>
        intro u hi
        refine visit_sound good cl ?_ (step n u hi)
        intro m t ht
        rcases ht with ret | ⟨lt, le, inv⟩
        · exact Runs.done (by simpa using ret)
        · exact ih m (show bound - m < bound - n by omega) t inv
    obtain ⟨m,t,hr,hret⟩ := go 0 s initial
    rw [Nat.zero_add] at hret
    exact ⟨m,t,hret.1,hr,hret.2⟩

#trjitt_verify_axioms chunk_sound
#trjitt_verify_axioms visit_sound
#trjitt_verify_axioms cycle_wp
#trjitt_verify_axioms Region.segment
#trjitt_verify_axioms summarize

structure Options where
  whole : Bool := false
  start : Option Nat := none
  limit : Option Nat := none
  ns : String := "Lifted"
  out : Option String := none

structure Node where
  pc : Nat
  rows : Block
  edges : List Nat
  cyclic : Bool
  join : Bool
  barrier : Bool
  deriving Inhabited

/-- Split an interior start without changing the verified program used by proofs. -/
private def splitAtPc (p : VerifiedProgram) (pc : Nat) : VerifiedProgram :=
  if p.isLeader[pc]! then p else
  let leaders := p.isLeader.set! pc true
  let (bs, ids) := verifyBuildBlocksLoop p.numSlots p.insns leaders 0 #[] (Array.replicate p.numSlots none)
  { p with isLeader := leaders, blocks := bs, pcToBlock := ids }

private def edges (p : VerifiedProgram) (pc : Nat) : List Nat := Id.run do
  let some id := p.pcToBlock[pc]?.join | return []
  let b := p.blocks[id]!
  let next := successors p pc
  match p.insns[b.endPc - 1]! with
  | some (.callImm target) =>
    if (p.pcToBlock[target]?.join).isSome then return target :: next
    return []
  | _ => return next.eraseDups

private def barrier (p : VerifiedProgram) (pc : Nat) : Bool := Id.run do
  let some id := p.pcToBlock[pc]?.join | return true
  match p.insns[p.blocks[id]!.endPc - 1]! with
  | some (.callImm _) | some (.callReg _) | some (.callSyscall _) | some .exit => return true
  | _ => return false

private def rowsAt (p : VerifiedProgram) (text : ByteArray) (pc : Nat) : Block := Id.run do
  let some i := p.pcToBlock[pc]?.join
    | return [⟨pc, readU64LE text (pc * 8), none, none⟩]
  let b := p.blocks[i]!
  let mut rows := #[]
  for j in [pc:b.endPc] do
    if let some op := p.insns[j]! then
      let high := if op.slots == 2 then some (readU64LE text ((j+1)*8)) else none
      rows := rows.push (Row.mk j (readU64LE text (j*8)) high (some op))
  return rows.toList

/-- Direct-call closure in breadth-first order. Count the full static
denominator even when the output is capped. An LDDW continuation at the
selected entry is a single faulting fetch, never a second decoded opcode. -/
def discover (prog : VerifiedProgram) (text : ByteArray) (start : Nat) (limit : Option Nat) :
    Except String (Array Node × Nat × Nat) := do
  if start ≥ prog.numSlots then throw s!"entry {start} outside {prog.numSlots} slots"
  if limit == some 0 then throw "--max-blocks must be positive"
  let p := splitAtPc prog start
  let mut queue := #[start]
  let mut seen := (Array.replicate p.numSlots false).set! start true
  let mut incoming := Array.replicate p.numSlots 0
  let mut calls := Array.replicate p.numSlots false
  let mut total := 0
  for i in [:p.numSlots] do
    if i ≥ queue.size then break
    let pc := queue[i]!
    if let some j := p.pcToBlock[pc]?.join then total := total + p.blocks[j]!.insnCount
    for dst in edges p pc do
      incoming := incoming.set! dst (incoming[dst]! + 1)
      if barrier p pc then calls := calls.set! dst true
      unless seen[dst]! do
        queue := queue.push dst
        seen := seen.set! dst true
  let mut cyclic := Array.replicate p.numSlots false
  for part in components p do
    for pc in part do
      if !part.tail!.isEmpty || (successors p pc).contains pc then cyclic := cyclic.set! pc true
  let mut nodes := #[]
  for i in [:min queue.size (limit.getD queue.size)] do
    let pc := queue[i]!
    nodes := nodes.push (Node.mk pc (rowsAt p text pc) (edges p pc) cyclic[pc]!
      (pc == start || incoming[pc]! > 1 || calls[pc]!) (barrier p pc))
  return (nodes, queue.size, total)

/-- Give each acyclic segment one owner. Stop at joins, SCCs and control
transfers. Every successor still has a callable block interface. -/
private def segments (nodes : Array Node) : Array (Nat × Array Nat) := Id.run do
  let mut owners : Std.HashMap Nat Nat := {}
  let mut parts : Array (Nat × Array Nat) := #[]
  for n in nodes do
    let root := n.join || n.cyclic || n.barrier || !owners.contains n.pc
    let i := if root then parts.size else owners[n.pc]!
    if root then parts := parts.push (n.pc, #[])
    parts := parts.modify i fun x => (x.1, x.2.push n.pc)
    unless n.barrier || n.cyclic do
      for dst in n.edges do owners := owners.insert dst i
  return parts

private def literal [Repr α] (x : α) : String :=
  (((repr x).pretty 1000).replace "Trjitt.Sbpf." "").replace "\n" " "

private def rowTerm (r : Row) : String :=
  s!"⟨{r.pc}, {r.word}, {literal r.high}, {literal r.op}⟩"

/-- Store checked declarations together so that the axiom gate visits the
shared graph only once. Each field is an actual proof term, including its
entire statement. This table is never used to justify a transition. -/
structure Claim where
  statement : Prop
  proof : statement

private def emitChecks (nodes : Array Node) (parts : Array (Nat × Array Nat)) : String := Id.run do
  let mut claims := #[]
  for n in nodes do
    claims := (claims.push s!"block_{n.pc}_wp").push s!"block_{n.pc}_wpn"
    if let some r := n.rows.getLast? then
      match r.op with
      | some (.jcc64Reg ..) | some (.jcc64Imm ..)
      | some (.jcc32Reg ..) | some (.jcc32Imm ..) => claims := claims.push s!"arms_{r.pc}"
      | _ => pure ()
  for (pc, _) in parts do claims := claims.push s!"segment_{pc}_wp"
  let mut chunks := #[]
  let mut src := ""
  for i in [:claims.size:64] do
    let name := s!"proofs_{i}"
    let batch := (claims.extract i (i + 64)).toList.map fun n => s!"⟨_, @{n}⟩"
    src := src ++ s!"def {name} : Array Claim := #[\n  " ++ ",\n  ".intercalate batch ++ "]\n"
    chunks := chunks.push name
  return src ++ "def proofs := #[" ++ ", ".intercalate chunks.toList ++
    "]\n#trjitt_verify_axioms proofs\n"

private def emitGuard (r : Row) : String := Id.run do
  let some insn := r.op | return ""
  let (expr, off) ← match insn with
    | .jcc64Imm c d o v => pure (s!"evalJcc64 {literal c} (s.getReg {d}) (sext32To64 ({v}))", o)
    | .jcc64Reg c d a o => pure (s!"evalJcc64 {literal c} (s.getReg {d}) (s.getReg {a})", o)
    | .jcc32Imm c d o v => pure (s!"evalJcc32 {literal c} (s.getReg {d}) (sext32To64 ({v}))", o)
    | .jcc32Reg c d a o => pure (s!"evalJcc32 {literal c} (s.getReg {d}) (s.getReg {a})", o)
    | _ => return ""
  return s!"theorem arms_{r.pc} (p : VerifiedProgram) (sys : SyscallHandler)\n" ++
    "    (K : VmState → Prop) (Φ : Post) (s : VmState) :\n" ++
    s!"    transition p sys ({literal r.op}) K Φ s ↔\n" ++
    "    if s.cu ≤ 0 then Φ .outOfCompute s else\n" ++
    s!"      ({expr} = true → K " ++ "{ s with pc := jumpTargetPc s.pc " ++ s!"({off})" ++
    ", cu := s.cu - 1 }) ∧\n" ++ s!"      ({expr} = false → K " ++
    "{ s with pc := s.pc + 1, cu := s.cu - 1 }) := Iff.rfl\n" ++
    "\n"

private def emitBlock (n : Node) (path : String) : String :=
  let name := s!"block_{n.pc}"
  let rs := s!"rows_{n.pc}"
  s!"def {name} (p : VerifiedProgram) (sys : SyscallHandler) (K : VmState → Prop) (Φ : Post) :=\n" ++
  s!"  pre p sys K Φ {rs}\n\n" ++
  s!"theorem {name}_wp " ++ "{elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)\n" ++
  "    (K : VmState → Prop) (Φ : Post) (s : VmState)\n" ++
  s!"    (h : {name} c.prog sys K Φ s) : WPK c.prog sys K Φ {rs}.length s :=\n" ++
  s!"  block_sound (text := c.image.text) (rs := {rs}) c.blocks{path} h\n" ++
  "\n" ++
  s!"theorem {name}_wpn " ++ "{elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)\n" ++
  "    (K : VmState → Prop) (Φ : Post) (s : VmState) (fuel : Nat)\n" ++
  s!"    (h : {name} c.prog sys K Φ s) (k : ∀ t, K t → WPn c.prog sys fuel Φ t) :\n" ++
  s!"    WPn c.prog sys ({rs}.length + fuel) Φ s := ({name}_wp c sys K Φ s h).toWPn k\n" ++
  "\n" ++
  (n.rows.getLast?.map emitGuard).getD ""

private structure TreeSource where
  chart : Chart
  term : String
  thms : String

private def treeSource (a : Array Node) (lo hi : Nat) (path : String) : TreeSource :=
  if _h : hi ≤ lo + 1 then
    let n := a[lo]!
    ⟨.leaf n.pc n.rows, s!"(.leaf {n.pc} rows_{n.pc})", emitBlock n path⟩
  else
    let mid := (lo + hi) / 2
    let l := treeSource a lo mid (path ++ ".1")
    let r := treeSource a mid hi (path ++ ".2")
    ⟨.fork a[mid]!.pc l.chart r.chart, s!"(.fork {a[mid]!.pc}\n    {l.term}\n    {r.term})", l.thms ++ r.thms⟩
termination_by hi - lo
decreasing_by all_goals omega

private def namespaceName (ns : String) : Except String String := do
  let parts := ns.splitOn "."
  for x in parts do
    unless (x.toList.head?.any fun c => c.isAlpha || c == '_') &&
        x.toList.all (fun c => c.isAlphanum || c == '_') && x != "_root_" && x != "_" do
      throw "invalid namespace (expected a dotted Lean identifier)"
  return ".".intercalate (parts.map fun x => "«" ++ x ++ "»")

private def closures (nodes : Array Node) (start : Nat) : Array Region × Array (Nat × Region) := Id.run do
  let vertices := nodes.map (·.pc)
  let domain := Std.HashSet.ofList vertices.toList
  let mut edgesAt : Std.HashMap Nat (List Nat) := {}
  let mut entries := #[start]
  let mut roots : Std.HashSet Nat := {start}
  for node in nodes do
    let call := node.rows.getLast?.bind fun r => direct r.op
    let next := if call.isSome then node.edges.drop 1 else node.edges
    edgesAt := edgesAt.insert node.pc (next.filter domain.contains)
    if let some pc := call then
      if domain.contains pc && !roots.contains pc then
        roots := roots.insert pc
        entries := entries.push pc
  let adj := fun pc => edgesAt[pc]?.getD []
  let mut incoming : Std.HashMap Nat (List Nat) := {}
  for pc in vertices do
    for t in adj pc do incoming := incoming.insert t (pc :: incoming[t]?.getD [])
  let mut loops := #[]
  let mut cuts : Std.HashSet Nat := {}
  for part in Lean.SCC.scc vertices.toList adj do
    let h :: rest := part | continue
    if rest.isEmpty && !(adj h).contains h then continue
    let dom := Std.HashSet.ofList part
    let mut heads := part.filter fun pc =>
      roots.contains pc || (incoming[pc]?.getD []).any fun pred => !dom.contains pred
    if heads.isEmpty then heads := [h]
    -- Remove the entries and repeat on the residual graph for nested cycles.
    let mut remaining := part
    let mut frontier := heads
    for _ in [:part.length] do
      for pc in frontier do cuts := cuts.insert pc
      remaining := remaining.filter fun pc => !cuts.contains pc
      let left := Std.HashSet.ofList remaining
      let adj' := fun pc => (adj pc).filter left.contains
      frontier := []
      for sub in Lean.SCC.scc remaining adj' do
        let x :: xs := sub | continue
        if !xs.isEmpty || (adj' x).contains x then frontier := x :: frontier
      if frontier.isEmpty then break
      heads := heads ++ frontier
    loops := loops.push (Region.mk part heads)
  let mut procs := #[]
  for pc in entries do
    let mut seen : Std.HashSet Nat := {pc}
    let mut q := #[pc]
    for i in [:vertices.size] do
      if i ≥ q.size then break
      for dst in adj q[i]! do
        unless seen.contains dst do
          q := q.push dst
          seen := seen.insert dst
    procs := procs.push (pc, Region.mk q.toList (pc :: (q.toList.drop 1).filter cuts.contains))
  return (loops, procs)

private def emitWhole (nodes : Array Node) (start : Nat) : String × String := Id.run do
  let (loops, procs) := closures nodes start
  let mut str := "\nopen Trjitt.Decompile\n"
  let args := " {elf : ByteArray} (c : ImageCert elf) {sys : SyscallHandler} (B : Bank c.prog sys)\n"
  for reg in loops do
    let name := s!"loop_{reg.headers.head!}"
    str := str ++ s!"def {name} : Region := ⟨{reg.members}, {reg.headers}⟩\n" ++
      s!"def {name}_run (p : VerifiedProgram) := {name}.segment graph p\n" ++
      s!"#trjitt_verify_axioms {name}_run\n"
    for pc in reg.headers do
      str := str ++ s!"theorem loop_{pc}_wp" ++ args ++
        "    (Φ : Post) (Inv : VmState → Prop) (s : VmState)\n" ++
        "    (rank : VmState → Nat := fun u => u.cu.toInt.toNat)\n" ++
        s!"    (body : cycle graph B {name} Φ Inv rank) (hp : s.pc = {pc}) (hi : Inv s) :\n" ++
        "    WP c.prog sys Φ s := cycle_wp c.blocks body s (by rw [hp]; decide) hi\n" ++
        s!"#trjitt_verify_axioms loop_{pc}_wp\n"
  for (pc, reg) in procs do
    let name := s!"proc_{pc}"
    str := str ++ s!"def {name} : Region := ⟨{reg.members}, {reg.headers}⟩\n" ++
      s!"def {name}_summary" ++ args ++
      "    {bound : Nat} {P : VmState → Prop} {Q : VmState → VmState → Prop} {I : VmState → Cont}\n" ++
      s!"    (body : Procedure graph B {name} {pc} bound P Q I) :\n" ++
      "    { S : Summary c.prog sys // S.entry = " ++ s!"{pc}" ++ " } := ⟨summarize c.blocks body, rfl⟩\n" ++
      s!"#trjitt_verify_axioms {name}_summary\n"
  str := str ++ "theorem whole_wp" ++ args ++
    "    (Φ : Post) (Inv : VmState → Prop) (s : VmState)\n" ++
    "    (rank : VmState → Nat := fun u => u.cu.toInt.toNat)\n" ++
    s!"    (body : cycle graph B proc_{start} Φ Inv rank) (hp : s.pc = {start}) (hi : Inv s) :\n" ++
    "    WP c.prog sys Φ s := cycle_wp c.blocks body s (by rw [hp]; decide) hi\n" ++
    "#trjitt_verify_axioms whole_wp\n"
  return (str, s!", {loops.size} cyclic components, {procs.size} procedures")

def emit (elf : ByteArray) (opts : Options) : Except String (String × String) := do
  let ns ← namespaceName opts.ns
  let image ← (parseElf elf).mapError fun e => s!"ELF relocation failed {repr e}"
  let p ← (verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image)).mapError fun e => s!"verification failed {repr e}"
  let start := opts.start.getD image.entryPc
  let (nodes, count, total) ← discover p image.text start opts.limit
  let a := nodes.qsort fun x y => x.pc < y.pc
  let tree := treeSource a 0 a.size ""
  unless tree.chart.check image.text p do throw "internal certificate mismatch"
  let mut nins := 0
  let mut slots := 0
  let mut rows := ""
  for n in nodes do
    for r in n.rows do
      if r.op.isSome then nins := nins + 1
      slots := slots + (if r.high.isSome then 2 else 1)
    rows := rows ++ s!"-- PC {n.pc}, static successors {n.edges}, cyclic {n.cyclic}, join {n.join}, call or exit {n.barrier}\n" ++
      s!"def rows_{n.pc} : Block := [\n  " ++ ",\n  ".intercalate (n.rows.map rowTerm) ++ "]\n\n"
  let parts := segments nodes
  let (whole, stats) := if opts.whole then emitWhole nodes start else ("", "")
  let info := s!"{literal image.version} entry {start}, {a.size}/{count} static blocks, " ++
    s!"{nins}/{total} instructions, {slots}/{p.numSlots} image slots, {parts.size} segments{stats}"
  let mut groups := ""
  for (pc, members) in parts do
    groups := groups ++ s!"def segment_{pc} (p : VerifiedProgram) (sys : SyscallHandler) (K : VmState → Prop) (Φ : Post) :=\n" ++
      s!"  walk p sys graph K Φ (fun pc => ({members.toList} : List Nat).contains pc) {members.size}\n\n" ++
      s!"theorem segment_{pc}_wp " ++ "{elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)\n" ++
      "    (K : VmState → Prop) (Φ : Post) (s : VmState)\n" ++
      s!"    (h : segment_{pc} c.prog sys K Φ s) (k : ∀ t, K t → WP c.prog sys Φ t) :\n" ++
      "    WP c.prog sys Φ s := walk_wp c.blocks h k\n" ++
      "\n"
  let mod := "import Trjitt.Decompile.HigherOrderCF\nimport Trjitt.Decompile.Generate\n" ++
    "import Trjitt.Decompile.SymPlan\nimport Trjitt.Decompile.AutoLift\n\n" ++
    s!"-- {info}\nnamespace {ns}\n" ++
    "open Trjitt.Sbpf Trjitt.Decompile.AutoLift Trjitt.Decompile.HigherOrderCF\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 3000000\n\n" ++
    rows ++ s!"\ndef graph : Chart := {tree.term}\n\n" ++
    s!"abbrev ImageCert (elf : ByteArray) := Cert elf {literal image.version} {image.entryPc} graph\n" ++
    s!"def checkElf (elf : ByteArray) := certify elf {literal image.version} {image.entryPc} graph\n" ++
    "#trjitt_verify_axioms checkElf\n\n" ++ tree.thms ++ groups ++ whole ++
    "def entry (p : VerifiedProgram) (sys : SyscallHandler) (K : VmState → Prop) (Φ : Post)\n" ++
    s!"    (visits : Nat) := block_{start} p sys (walk p sys graph K Φ (fun _ => true) visits) Φ\n\n" ++
    "theorem entry_wp {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)\n" ++
    "    (K : VmState → Prop) (Φ : Post) (visits : Nat) (s : VmState)\n" ++
    "    (h : entry c.prog sys K Φ visits s) (k : ∀ t, K t → WP c.prog sys Φ t) :\n" ++
    "    WP c.prog sys Φ s :=\n" ++
    s!"  (block_{start}_wp c sys (walk c.prog sys graph K Φ (fun _ => true) visits) Φ s h).toWP (fun _ ht => walk_wp c.blocks ht k)\n" ++
    "#trjitt_verify_axioms entry_wp\n\n" ++ emitChecks nodes parts ++ s!"end {ns}\n"
  return (mod, info)

def parseOptions : List String → Options → Except String Options
  | [], o => .ok o
  | "--whole" :: xs, o | "--loops" :: xs, o => parseOptions xs { o with whole := true }
  | "--entry" :: s :: xs, o => do
    let some pc := s.toNat? | throw "invalid --entry"
    parseOptions xs { o with start := some pc }
  | "--max-blocks" :: s :: xs, o => do
    let some n := s.toNat? | throw "invalid --max-blocks"
    parseOptions xs { o with limit := some n }
  | "--ns" :: s :: xs, o => parseOptions xs { o with ns := s }
  | "--out" :: s :: xs, o => parseOptions xs { o with out := some s }
  | flag :: _, _ => .error s!"unknown or incomplete lift option {flag}"

def runCli (path : String) (args : List String) : IO Unit := do
  let opts ← IO.ofExcept (parseOptions args {})
  let (source, info) ← IO.ofExcept (emit (← IO.FS.readBinFile path) opts)
  IO.eprintln info
  match opts.out with
  | none => IO.print source
  | some file =>
    if ← System.FilePath.pathExists file then
      if (← IO.FS.realPath file) == (← IO.FS.realPath path) then
        throw (IO.userError "output path names the input ELF")
    IO.FS.writeFile file source

end Trjitt.Decompile.AutoLift
