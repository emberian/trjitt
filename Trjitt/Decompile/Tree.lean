import Trjitt.Decompile.Generate
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# All-path decompilation with join functions

`#decompile_tree` explores every branch of an acyclic region from a start
PC. A PC with two or more predecessors becomes a separate function of the
input bytes and all eleven registers, so shared suffixes are proved once.
The generated `Outcome` says how the region ends: an exit with the final
snapshot, arrival at a requested stop PC, or `unchecked` when a memory bound
fails. Each function comes with a soundness theorem for every argument.
The exploration order and join choice have no privileged status in the
proof; every edge is rechecked against the reference step function.
-/

namespace Trjitt.Decompile
open Sbpf

inductive Outcome where
  /-- The program halts with `.ok` in the final snapshot after the steps. -/
  | exit (steps : Nat) (final : Snap)
  /-- Execution reaches the snapshot, whose PC was requested as a stop. -/
  | stop (steps : Nat) (final : Snap)
  /-- A memory access left the input region. No claim is made. -/
  | unchecked

namespace Outcome

def after (k : Nat) : Outcome → Outcome
  | exit n t => exit (k + n) t
  | stop n t => stop (k + n) t
  | unchecked => unchecked

@[simp] theorem after_exit (k n : Nat) (t : Snap) : (exit n t).after k = exit (k + n) t := rfl
@[simp] theorem after_stop (k n : Nat) (t : Snap) : (stop n t).after k = stop (k + n) t := rfl
@[simp] theorem after_unchecked (k : Nat) : unchecked.after k = unchecked := rfl

@[simp] theorem after_ite {c : Prop} [Decidable c] (k : Nat) (a b : Outcome) :
    (if c then a else b).after k = if c then a.after k else b.after k := by
  split <;> rfl

def Sound (p : VerifiedProgram) (s : Snap) : Outcome → Prop
  | exit n t => Returns p s n t
  | stop n t => Path p s n t
  | unchecked => True

end Outcome

variable {p : VerifiedProgram} {s t u : Snap} {k n : Nat}

private theorem budget {cu : Int64} {k : Nat} (h : (k : Int) ≤ cu.toInt) :
    (cu - Int64.ofInt k).toInt = cu.toInt - k := by
  have hl := cu.toInt_lt
  have hcast : (Int64.ofInt k).toInt = k := by
    rw [Int64.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> unfold Int64.size <;> omega
  rw [Int64.toInt_sub, hcast, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem merge (cu : Int64) (k n : Nat) :
    cu - Int64.ofInt k - Int64.ofInt n = cu - Int64.ofInt (k + n : Nat) := by
  rw [Int64.sub_sub, Int.natCast_add, Int64.ofInt_add]

theorem Path.trans (h₁ : Path p s k t) (h₂ : Path p t n u) : Path p s (k + n) u := by
  intro sys f cu fuel hf hc
  have hk : (k : Int) ≤ cu.toInt := by omega
  have hn : (n : Int) ≤ (cu - Int64.ofInt k).toInt := by rw [budget hk]; omega
  rw [show fuel + (k + n) = fuel + n + k by omega, h₁ sys f cu (fuel + n) hf hk,
    h₂ sys f _ fuel hf hn, merge]

theorem Path.returns (h₁ : Path p s k t) (h₂ : Returns p t n u) : Returns p s (k + n) u := by
  intro sys f cu fuel hf hc
  have hk : (k : Int) ≤ cu.toInt := by omega
  have hn : (n : Int) ≤ (cu - Int64.ofInt k).toInt := by rw [budget hk]; omega
  rw [show fuel + (k + n) = fuel + n + k by omega, h₁ sys f cu (fuel + n) hf hk,
    h₂ sys f _ fuel hf hn, merge]

namespace Outcome

theorem Sound.path {o : Outcome} (seg : Path p s k t) (h : Sound p t o) :
    Sound p s (o.after k) := by
  cases o with
  | exit n u => exact Path.returns seg h
  | stop n u => exact Path.trans seg h
  | unchecked => trivial

theorem Sound.exit (h : Fetch p s.pc .exit) : Sound p s (.exit 1 s) :=
  Path.exit (Path.done p s) h

theorem Sound.stop : Sound p s (.stop 0 s) := Path.done p s

theorem Sound.guard {c : Prop} [Decidable c] {o : Outcome} (h : c → Sound p s o) :
    Sound p s (if c then o else .unchecked) := by
  split
  · exact h ‹c›
  · trivial

variable {c : JmpCond} {d r : Reg} {off : Int16} {imm : Int32} {oT oF : Outcome}

theorem Sound.ifI (h : Fetch p s.pc (.jcc64Imm c d off imm))
    (ht : Sound p (s.jump off true) oT) (hf : Sound p (s.jump off false) oF) :
    Sound p s ((if evalJcc64 c (s.get d) (sext32To64 imm) then oT else oF).after 1) := by
  cases hb : evalJcc64 c (s.get d) (sext32To64 imm)
  · exact Sound.path (Edge.cons (Trjitt.Decompile.branchI h hb) (Path.done p _)) hf
  · exact Sound.path (Edge.cons (Trjitt.Decompile.branchI h hb) (Path.done p _)) ht

theorem Sound.ifR (h : Fetch p s.pc (.jcc64Reg c d r off))
    (ht : Sound p (s.jump off true) oT) (hf : Sound p (s.jump off false) oF) :
    Sound p s ((if evalJcc64 c (s.get d) (s.get r) then oT else oF).after 1) := by
  cases hb : evalJcc64 c (s.get d) (s.get r)
  · exact Sound.path (Edge.cons (Trjitt.Decompile.branchR h hb) (Path.done p _)) hf
  · exact Sound.path (Edge.cons (Trjitt.Decompile.branchR h hb) (Path.done p _)) ht

end Outcome

theorem offset_sep (r : UInt64) {i j a c : Nat} (h : i + a ≤ j ∨ j + c ≤ i) :
    offset r i + a ≤ offset r j ∨ offset r j + c ≤ offset r i := by
  unfold offset
  omega

theorem offset_out (r : UInt64) {i j a : Nat} (h : j < i ∨ i + a ≤ j) :
    offset r j < offset r i ∨ offset r i + a ≤ offset r j := by
  unfold offset
  omega

@[simp] theorem offset_base (i : Nat) : offset base i = i := by
  simp [offset]

#trjitt_verify_axioms Path.trans
#trjitt_verify_axioms Path.returns
#trjitt_verify_axioms Outcome.Sound.ifI
#trjitt_verify_axioms Outcome.Sound.ifR

open Lean Elab Command

namespace Tree

/-- A store recorded for cancelling later disjoint loads. -/
structure Write where
  ptr : Term
  off : Nat
  bytes : Nat
  width : Term
  before : Term
  value : Term

structure Ctx where
  name : Name
  slots : Std.HashMap Nat ByteArray
  joins : Array Nat
  stops : Array Nat

structure State where
  guards : Array Term := #[]
  keys : Array (Syntax × Nat × Nat) := #[]
  facts : Array Nat := #[]
  callees : Array Nat := #[]

abbrev M := StateRefT State CommandElabM

def blockName (n : Name) (pc : Nat) : Ident := mkIdent (n.appendAfter s!"_{pc}")
def soundName (n : Name) (pc : Nat) : Ident := mkIdent (n.appendAfter s!"_{pc}_sound")
def regIdent (k : Nat) : Ident := mkIdent (.mkSimple s!"r{k}")
def dataIdent : Ident := mkIdent `d

def rawWord (cx : Ctx) (pc : Nat) : CommandElabM ByteArray := do
  let some b := cx.slots[pc]? | throwError "no relocated word supplied for PC {pc}"
  return b

def decodeSlot (cx : Ctx) (pc : Nat) : CommandElabM (Insn × ByteArray) := do
  let b ← rawWord cx pc
  let raw ← if b.get! 0 == 0x18 then pure (b ++ (← rawWord cx (pc + 1))) else pure b
  let .ok insn := decodeAt .v0 raw 0 | throwError "invalid slot at {pc}"
  return (insn, raw)

def successors (cx : Ctx) (pc : Nat) : CommandElabM (Array Nat) := do
  if cx.stops.contains pc then return #[]
  let (insn, _) ← decodeSlot cx pc
  match insn with
  | .exit => return #[]
  | .ja off => return #[jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off =>
    let t := jumpTargetPc pc off
    return if t == pc + 1 then #[t] else #[t, pc + 1]
  | .lddw .. => return #[pc + 2]
  | .callImm _ | .callSyscall _ | .callReg _ => throwError "call at {pc} needs a stop"
  | _ => return #[pc + 1]

def rawTerm (b : ByteArray) : CommandElabM Term := do
  let bs := b.data.map (fun x => lit x.toNat)
  `(ByteArray.mk #[$bs,*])

def factIndex (pc : Nat) : M Nat := do
  let st ← get
  match st.facts.findIdx? (· == pc) with
  | some i => return i
  | none =>
    set { st with facts := st.facts.push pc }
    return st.facts.size

def factProof (pc : Nat) : M Term := do
  project (← `(hJ)) (← factIndex pc)

def fetchProof (pc : Nat) (insn : Insn) (raw : ByteArray) : M Term := do
  let hw ← factProof pc
  let r ← rawTerm raw
  match insn with
  | .lddw .. =>
    let hw2 ← factProof (pc + 1)
    `(show Fetch p $(lit pc) (single $r) from
      hd.fetch $hw (by decide) (by unfold decodeAtWithMode; rw [($hw), ($hw2)]; rfl))
  | _ =>
    `(show Fetch p $(lit pc) (single $r) from
      hd.fetch $hw (by decide) (by unfold decodeAtWithMode; rw [($hw)]; rfl))

/-- Register a bound for an access and return the projection of its proof. -/
def guard (ptr : Term) (off bytes : Nat) : M Term := do
  let st ← get
  let key := (ptr.raw, off, bytes)
  let idx ← match st.keys.findIdx? (· == key) with
    | some i => pure i
    | none =>
      let pos ← `(offset $ptr $(lit off))
      let dI : Term := dataIdent
      let g ← `(base.toNat + $pos < UInt64.size ∧ $pos + $(lit bytes) ≤ ByteArray.size $dI)
      set { st with guards := st.guards.push g, keys := st.keys.push key }
      pure st.guards.size
  project (← `(hg)) idx

def widthTerm (w : MemWidth) : CommandElabM Term := do
  match w with
  | .b1 => `(MemWidth.b1)
  | .b2 => `(MemWidth.b2)
  | .b4 => `(MemWidth.b4)
  | .b8 => `(MemWidth.b8)

/-- The value of a load and its equation with `readInput`. Stores at the same
base register with disjoint constant offsets are skipped. -/
def loadValue (w : MemWidth) (ptr : Term) (off : Nat) (buf : Term) (writes : Array Write) :
    CommandElabM (Term × Term) := do
  let pos ← `(offset $ptr $(lit off))
  let n := w.bytes.toNat
  let canSkip := (w == .b8 || w == .b1) && !writes.isEmpty && writes.all fun x =>
    x.ptr.raw == ptr.raw && (x.off + x.bytes ≤ off || off + n ≤ x.off)
  let mut src := buf
  if canSkip then src := (writes[0]?.map (·.before)).getD buf
  let val ← match w with
    | .b1 => `((ByteArray.get! $src $pos).toUInt64)
    | .b2 => `((readU16LE $src $pos).toUInt64)
    | .b4 => `((readU32LE $src $pos).toUInt64)
    | .b8 => `(readU64LE $src $pos)
  if !canSkip then return (val, ← `(rfl))
  let mut proof ← `(rfl)
  for x in writes do
    let step ← if w == .b8 then
        `(Ir.readU64LE_writeBytesLE_disjoint $(x.before) (offset $(x.ptr) $(lit x.off)) $pos
            $(x.width) $(x.value) (offset_sep $ptr (by decide)))
      else
        `(congrArg UInt8.toUInt64 (Ir.writeBytesLE_get!_out $(x.before)
            (offset $(x.ptr) $(lit x.off)) $pos $(x.width) $(x.value) (offset_out $ptr (by decide))))
    proof ← `(Eq.trans $step $proof)
  return (val, proof)

def wrap (edges : Array Term) (last : Term) (o pf : Term) : M (Term × Term) := do
  if edges.isEmpty then return (o, pf)
  let mut path ← `(Path.done p $last)
  for e in edges.reverse do path ← `(Edge.cons $e $path)
  return (← `(Outcome.after $(lit edges.size) $o), ← `(Outcome.Sound.path $path $pf))

partial def explore (cx : Ctx) (pc : Nat) (regs : Array Term) (buf : Term)
    (writes : Array Write) (edges : Array Term) (first : Bool) : M (Term × Term) := do
  let s ← snapshot pc regs buf
  if !first && cx.joins.contains pc then
    modify fun st => { st with callees := st.callees.push pc }
    let o ← `($(blockName cx.name pc) $buf $regs*)
    let pf ← `($(soundName cx.name pc) hd hc $buf $regs*)
    return ← wrap edges s o pf
  if cx.stops.contains pc then
    return ← wrap edges s (← `(Outcome.stop 0 $s)) (← `(Outcome.Sound.stop))
  let (insn, raw) ← decodeSlot cx pc
  let fetch ← fetchProof pc insn raw
  let continue_ (next : Nat) (regs' : Array Term) (buf' : Term) (writes' : Array Write)
      (edge : Term) : M (Term × Term) := do
    let t ← snapshot next regs' buf'
    let e ← `(let e := $edge; show Edge p $s $t from e)
    explore cx next regs' buf' writes' (edges.push e) false
  match insn with
  | .exit =>
    wrap edges s (← `(Outcome.exit 1 $s)) (← `(Outcome.Sound.exit $fetch))
  | .alu64Imm op d imm =>
    let y ← alu op regs[d.toNat]! (lit (sext32To64 imm).toNat)
    continue_ (pc + 1) (regs.set! d.toNat y) buf writes (← `(aluI (s := $s) (v := $y) $fetch rfl))
  | .alu64Reg op d r =>
    let y ← alu op regs[d.toNat]! regs[r.toNat]!
    continue_ (pc + 1) (regs.set! d.toNat y) buf writes (← `(aluR (s := $s) (v := $y) $fetch rfl))
  | .lddw d v =>
    let y := lit v.toNat
    continue_ (pc + 2) (regs.set! d.toNat y) buf writes (← `(wide (s := $s) $fetch))
  | .ja off =>
    continue_ (jumpTargetPc pc off) regs buf writes (← `(jump (s := $s) $fetch))
  | .ldx w d r off =>
    if off < 0 then throwError "negative load offset at {pc}"
    let i := off.toInt.toNat
    let ptr := regs[r.toNat]!
    let n := w.bytes.toNat
    let h ← guard ptr i n
    let pos ← `(offset $ptr $(lit i))
    let (val, eq) ← loadValue w ptr i buf writes
    let edge ← `(loadAs (s := $s) (v := $val) (i := $pos) $fetch (offset_addr $ptr $(lit i))
      ($h).1 (by (try dsimp only); (try simp only [writeBytesLE_size]); exact ($h).2) $eq)
    continue_ (pc + 1) (regs.set! d.toNat val) buf writes edge
  | .stx w d r off =>
    if off < 0 then throwError "negative store offset at {pc}"
    let i := off.toInt.toNat
    let ptr := regs[d.toNat]!
    let n := w.bytes.toNat
    let h ← guard ptr i n
    let pos ← `(offset $ptr $(lit i))
    let wt ← widthTerm w
    let v := regs[r.toNat]!
    let buf' ← `(writeBytesLE $buf $pos $wt $v)
    let edge ← `(store (s := $s) (i := $pos) $fetch (offset_addr $ptr $(lit i))
      ($h).1 (by (try dsimp only); (try simp only [writeBytesLE_size]); exact ($h).2))
    continue_ (pc + 1) regs buf' (writes.push ⟨ptr, i, n, wt, buf, v⟩) edge
  | .stImm w d off imm =>
    if off < 0 then throwError "negative store offset at {pc}"
    let i := off.toInt.toNat
    let ptr := regs[d.toNat]!
    let n := w.bytes.toNat
    let h ← guard ptr i n
    let pos ← `(offset $ptr $(lit i))
    let wt ← widthTerm w
    let v := lit (sext32To64 imm).toNat
    let buf' ← `(writeBytesLE $buf $pos $wt $v)
    let edge ← `(storeImm (s := $s) (i := $pos) $fetch (offset_addr $ptr $(lit i))
      ($h).1 (by (try dsimp only); (try simp only [writeBytesLE_size]); exact ($h).2))
    continue_ (pc + 1) regs buf' (writes.push ⟨ptr, i, n, wt, buf, v⟩) edge
  | .jcc64Imm c d off _ | .jcc64Reg c d _ off =>
    let target := jumpTargetPc pc off
    let isImm := match insn with | .jcc64Imm .. => true | _ => false
    if target == pc + 1 then
      let edge ← if isImm then `(neutralI (s := $s) $fetch rfl) else `(neutralR (s := $s) $fetch rfl)
      return ← continue_ (pc + 1) regs buf writes edge
    let y ← match insn with
      | .jcc64Imm _ _ _ x => pure (lit (sext32To64 x).toNat)
      | .jcc64Reg _ _ r _ => pure regs[r.toNat]!
      | _ => throwError "unreachable"
    let cond ← test c regs[d.toNat]! y
    let (oT, pT) ← explore cx target regs buf writes #[] false
    let (oF, pF) ← explore cx (pc + 1) regs buf writes #[] false
    let o ← `(Outcome.after 1 (if $cond then $oT else $oF))
    let pf ← if isImm then `(Outcome.Sound.ifI (s := $s) $fetch $pT $pF)
      else `(Outcome.Sound.ifR (s := $s) $fetch $pT $pF)
    wrap edges s o pf
  | _ => throwError "unsupported instruction at {pc}: {repr insn}"

end Tree

open Tree in
elab "#decompile_tree " name:ident " from " start:num " stop " "[" stops:num,* "]"
    "[" spans:(num str),* "]" : command => do
  let mut slots : Std.HashMap Nat ByteArray := {}
  for span in spans.getElems do
    let pc := span.raw[0].isNatLit?.get!
    let b ← fromHex span.raw[1].isStrLit?.get!
    for k in [:b.size / 8] do slots := slots.insert (pc + k) (b.extract (8*k) (8*k+8))
  let startPc := start.getNat
  let stopPcs := stops.getElems.map (·.getNat)
  let n := name.getId
  let base : Ctx := { name := n, slots, joins := #[], stops := stopPcs }
  -- Reachable PCs and predecessor counts.
  let mut preds : Std.HashMap Nat Nat := {}
  let mut seen : Std.HashSet Nat := {}
  let mut work := #[startPc]
  while !work.isEmpty do
    let pc := work.back!
    work := work.pop
    if seen.contains pc then continue
    seen := seen.insert pc
    for t in ← successors base pc do
      preds := preds.insert t (preds.getD t 0 + 1)
      work := work.push t
  let mut joins := #[startPc]
  for pc in (seen.toArray.qsort (· < ·)) do
    if pc != startPc && preds.getD pc 0 ≥ 2 && !stopPcs.contains pc then joins := joins.push pc
  let cx := { base with joins }
  -- Explore each block once. Record callees for the emission order.
  let regs := (List.range 11).toArray.map fun k => (regIdent k : Term)
  let dI : Term := dataIdent
  let mut blocks : Array (Nat × Term × Term × Array Term × Array Nat) := #[]
  let mut calls : Array (Array Nat) := #[]
  for pc in joins do
    let ((o, pf), st) ← (explore cx pc regs dI #[] #[] true).run {}
    blocks := blocks.push (pc, o, pf, st.guards, st.facts)
    calls := calls.push st.callees
  -- Code facts, one conjunction per block.
  let codeName := mkIdent (n.appendAfter "Code")
  let mut parts : Array Term := #[]
  for (pc, _, _, _, facts) in blocks do
    let partName := mkIdent (n.appendAfter s!"Code_{pc}")
    let mut fs : Array Term := #[]
    for q in facts do
      fs := fs.push (← `(readRawWord text $(lit q) = some (word $(← rawTerm (← rawWord cx q)))))
    elabCommand (← `(def $partName (text : ByteArray) : Prop := $(← conjunction fs)))
    elabCommand (← `(instance (t : ByteArray) : Decidable ($partName t) := by
      unfold $partName:ident
      infer_instance))
    parts := parts.push (← `($partName text))
  elabCommand (← `(def $codeName (text : ByteArray) : Prop := $(← conjunction parts)))
  elabCommand (← `(instance (t : ByteArray) : Decidable ($codeName t) := by
    unfold $codeName:ident
    infer_instance))
  -- Emit callees first. The join graph must be acyclic.
  let mut done : Array Nat := #[]
  let mut active : Array Nat := #[]
  let mut stack : Array (Nat × Bool) := #[(startPc, false)]
  let mut order : Array Nat := #[]
  while !stack.isEmpty do
    let (pc, expanded) := stack.back!
    stack := stack.pop
    if expanded then
      active := active.erase pc
      done := done.push pc
      order := order.push pc
      continue
    if done.contains pc then continue
    if active.contains pc then throwError "join cycle through PC {pc}; loops need an invariant"
    active := active.push pc
    stack := stack.push (pc, true)
    let some idx := joins.findIdx? (· == pc) | throwError "unknown join {pc}"
    for j in calls[idx]! do
      if j != pc then
        if active.contains j then throwError "join cycle through PC {j}; loops need an invariant"
        unless done.contains j do stack := stack.push (j, false)
  for pc in order do
    let some idx := joins.findIdx? (· == pc) | throwError "unknown join {pc}"
    let (_, o, pf, guards, _) := blocks[idx]!
    let fn := blockName n pc
    let thm := soundName n pc
    let g ← conjunction guards
    let rs : Array Ident := (List.range 11).toArray.map regIdent
    let rts : Array Term := rs.map (·)
    let dIdent := dataIdent
    elabCommand (← `(def $fn ($dIdent : ByteArray) ($rs* : UInt64) : Outcome :=
      if $g then $o else Outcome.unchecked))
    let hJ ← project (← `(hc)) idx
    elabCommand (← `(theorem $thm {p : VerifiedProgram} {text : ByteArray}
        (hd : Decoded p .v0 text false) (hc : $codeName text)
        ($dIdent : ByteArray) ($rs* : UInt64) :
        Outcome.Sound p (Snap.mk $(lit pc) #[$rts,*] $dIdent) ($fn $dIdent $rts*) :=
      have hJ := $hJ
      Outcome.Sound.guard (fun hg => $pf)))
  let rootSound := mkIdent (n.appendAfter "_sound")
  let first := blockName n startPc
  let firstSound := soundName n startPc
  elabCommand (← `(def $name (b : ByteArray) (sp : UInt64) (r2 : UInt64 := 0) : Outcome :=
    $first b 0 base r2 0 0 0 0 0 0 0 sp))
  elabCommand (← `(theorem $rootSound {p : VerifiedProgram} {text : ByteArray}
      (hd : Decoded p .v0 text false) (hc : $codeName text) (b : ByteArray) (sp : UInt64)
      (r2 : UInt64 := 0) :
      Outcome.Sound p (entry $(lit startPc) b sp r2) ($name b sp r2) :=
    $firstSound hd hc b 0 base r2 0 0 0 0 0 0 0 sp))

end Trjitt.Decompile
