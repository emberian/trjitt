import Trjitt.Decompile.Residual
import Lean.Util.SCC

/-!
# Basic block composition, joins and tail-recursive component functions

The control-flow graph is a scheduling hint. A bad edge or SCC assignment
can end a segment early, but cannot authorize a transition. Every return
to the caller carries the exact unused instruction fuel. Visits bound
recursion independently of the VM's signed CU meter and instruction fuel.
-/

namespace Trjitt.Decompile
open Sbpf

inductive Result where
  | leave (fuel : Nat) (vm : VmState)
  | halt (code : ExitCode) (vm : VmState)

def Result.resume (p : VerifiedProgram) (sys : SyscallHandler) : Result → StepOutcome
  | .leave fuel vm => runFuel p sys fuel vm
  | .halt c vm => .halt c vm

abbrev Stop := VmState → Bool
abbrev Body := SyscallHandler → Stop → Nat → VmState → Result

structure Segment (p : VerifiedProgram) where
  run : Body
  sound : ∀ sys stop fuel vm,
    (run sys stop fuel vm).resume p sys = runFuel p sys fuel vm

variable {p : VerifiedProgram}

namespace Segment

def done (p : VerifiedProgram) : Segment p where
  run _ _ := Result.leave
  sound _ _ _ _ := rfl

/-- Compose straight-line operations at compile time. The continuation
is reached only at its own PC, including after a call or an indirect jump. -/
def prepend (pc : Nat) (tail : Segment p) : Segment p :=
  let action := lower p p.insns[pc]!
  { run := fun sys stop fuel s =>
      if s.pc != pc || stop s then .leave fuel s else
      match fuel with
      | 0 => .halt .outOfCompute s
      | n + 1 =>
        match action sys s with
        | .cont t => tail.run sys stop n t
        | .halt c t => .halt c t
    sound := by
      intro sys stop fuel s
      split
      · rfl
      rename_i h
      have he : s.pc = pc := by
        by_cases h' : s.pc = pc
        · exact h'
        · simp [h'] at h
      subst pc
      cases fuel with
      | zero => rfl
      | succ n =>
        dsimp only [action]
        rw [lower_eq, fetch_eq, runFuel]
        cases stepInsn p sys s with
        | halt => rfl
        | cont t => exact tail.sound sys stop n t }

/-- A single continuation for each join. An indirect landing or a
loop exit transfers the entire state, without a register liveness premise. -/
def join (select : Nat → Segment p) : Segment p where
  run sys stop fuel s := (select s.pc).run sys stop fuel s
  sound sys stop fuel s := (select s.pc).sound sys stop fuel s

def iterate (inside : VmState → Bool) (body : Body) (sys : SyscallHandler) (stop : Stop) :
    Nat → Nat → VmState → Result
  | 0, fuel, s => .leave fuel s
  | n+1, fuel, s =>
    if inside s && !stop s then
      match body sys stop fuel s with
      | .leave rest t => iterate inside body sys stop n rest t
      | .halt c t => .halt c t
    else .leave fuel s

/-- Loop rule. Both exits and back edges preserve the same continuation
equation. The successor case uses exactly one certified body application. -/
theorem iterate_sound (inside : VmState → Bool) (body : Segment p) (sys : SyscallHandler)
    (stop : Stop) (n fuel : Nat) (s : VmState) :
    (iterate inside body.run sys stop n fuel s).resume p sys = runFuel p sys fuel s := by
  induction n generalizing fuel s with
  | zero => rfl
  | succ n ih =>
    rw [iterate]
    split
    · rw [← body.sound sys stop fuel s]
      cases body.run sys stop fuel s with
      | halt => rfl
      | leave rest t => exact ih rest t
    · rfl

def loop (inside : VmState → VmState → Bool) (body : Segment p) : Segment p where
  run sys stop fuel s := iterate (inside s) body.run sys stop (fuel + 1) fuel s
  sound sys stop fuel s := iterate_sound (inside s) body sys stop _ fuel s

end Segment

/-- Intraprocedural successors. Calls have a return continuation in this
graph. Runtime transfers to callees and returns go through the outer join. -/
def successors (p : VerifiedProgram) (start : Nat) : List Nat := Id.run do
  let some idx := p.pcToBlock[start]?.join | return []
  let some b := p.blocks[idx]? | return []
  let pc := b.endPc - 1
  let next := [b.endPc].filter (· < p.numSlots)
  match p.insns[pc]?.join with
  | some (.ja off) => return [jumpTargetPc pc off]
  | some (.jcc64Imm _ _ off _) | some (.jcc64Reg _ _ _ off)
  | some (.jcc32Imm _ _ off _) | some (.jcc32Reg _ _ _ off) =>
    return jumpTargetPc pc off :: next
  | some .exit => return []
  | _ => return next

def components (p : VerifiedProgram) : List (List Nat) :=
  Lean.SCC.scc (p.blocks.toList.map (·.startPc)) (successors p)

structure Component (p : VerifiedProgram) where
  heads : List Nat
  cyclic : Bool
  fn : Segment p

structure Graph (p : VerifiedProgram) where
  parts : Array (Component p)
  partAt : Array Nat
  program : Segment p

/-- Compile shared block suffixes so even an interior call target has a
continuation. The flag on LDDW high slots is checked by the residual action. -/
private def blocks (p : VerifiedProgram) : Array (Segment p) := Id.run do
  let mut table := Array.replicate p.numSlots (Segment.done p)
  for b in p.blocks do
    let mut tail := Segment.done p
    for k in [:b.endPc - b.startPc] do
      let pc := b.endPc - 1 - k
      let next := Segment.prepend pc tail
      table := table.set! pc next
      if p.insns[pc]!.isSome then tail := next
  return table

private def indexParts (p : VerifiedProgram) (parts : Array (List Nat)) : Array Nat := Id.run do
  let mut atPc := Array.replicate p.numSlots parts.size
  for i in [:parts.size] do
    for head in parts[i]! do
      if let some idx := p.pcToBlock[head]?.join then
        let b := p.blocks[idx]!
        for pc in [b.startPc:b.endPc] do atPc := atPc.set! pc i
  return atPc

def compile (p : VerifiedProgram) : Graph p :=
  let partition := (components p).toArray
  let ids := indexParts p partition
  let table := blocks p
  let block := Segment.join fun pc => table[pc]?.getD (Segment.done p)
  let parts := partition.mapIdx fun i heads =>
    let cyclic := match heads with
      | [pc] => (successors p pc).contains pc
      | _ => true
    -- A call within an SCC can traverse helper blocks and return before
    -- the next back edge. Stay in this function while the frame is deeper.
    let inside := fun (entry s : VmState) =>
      ids[s.pc]? == some i || s.frames.size > entry.frames.size
    let fn := if cyclic then Segment.loop inside block else block
    Component.mk heads cyclic fn
  let dispatch := Segment.join fun pc =>
    ((ids[pc]?.bind (fun i => parts[i]?)).map (·.fn)).getD (Segment.done p)
  ⟨parts, ids, Segment.loop (fun _ s => s.pc < p.numSlots) dispatch⟩

theorem Graph.sound (g : Graph p) (sys : SyscallHandler) (stop : Stop) (fuel : Nat) (vm : VmState) :
    (g.program.run sys stop fuel vm).resume p sys = runFuel p sys fuel vm :=
  g.program.sound ..

theorem Segment.leave {sys : SyscallHandler} {stop : Stop} {n m : Nat} {s t : VmState}
    {fn : Segment p} (h : fn.run sys stop n s = .leave m t) :
    runFuel p sys n s = runFuel p sys m t := by
  rw [← fn.sound sys stop, h]
  rfl

theorem Segment.halt {sys : SyscallHandler} {stop : Stop} {n : Nat} {s t : VmState}
    {fn : Segment p} {c : ExitCode} (h : fn.run sys stop n s = .halt c t) :
    runFuel p sys n s = .halt c t := by
  rw [← fn.sound sys stop, h]
  rfl

def Graph.componentAt (g : Graph p) (pc : Nat) :=
  g.partAt[pc]?.bind (fun i => g.parts[i]?)

structure Image (elf : ByteArray) where
  loaded : LoadedElf
  prog : VerifiedProgram
  parse : parseElf elf = .ok loaded
  verify : verifyProgram loaded.version loaded.text loaded.entryPc = .ok prog
  graph : Graph prog

def decompile (elf : ByteArray) : Except String (Image elf) :=
  match he : parseElf elf with
  | .error e => .error s!"relocation failed {repr e}"
  | .ok l =>
    match hp : verifyProgram l.version l.text l.entryPc with
    | .error e => .error s!"verification failed {repr e}"
    | .ok p => .ok ⟨l, p, he, hp, compile p⟩

#trjitt_verify_axioms decompile
#trjitt_verify_axioms Segment.iterate_sound
#trjitt_verify_axioms compile
#trjitt_verify_axioms Graph.sound
end Trjitt.Decompile
