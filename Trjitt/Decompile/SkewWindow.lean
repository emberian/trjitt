-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SkewSpan
import Trjitt.Decompile.PathWindow
import Trjitt.Decompile.TapeRun

/-!
# A window of kept paths, down to the machine

`PathWindow.lean` says that a chain of transactions on private copies, committed once, is the chain in order. There a path is a
tape. Here it is the image that the proved compiler writes for the tape's code, and three machines are laid over each other:

    serial    one transaction a step, each committed                        `serialStep`
    middle    the host's driver, and one step of a path's sBPF code a step  `midStep`
    host      the driver, and one step of the processor a step              `HostStep`

Their places to stop have nothing to do with each other. A window can say what it did only between two transactions, and then the
accounts it changed are in the host's copies and nowhere else. The compiled code can only where the simulation has it: at a block's
door and in front of the slots of a block, there with the units of the rest of the block taken already, and behind a cold replay.

* `upper : Meets serialStep midStep`: from any place in a window, the middle machine comes between two transactions within the budget
  of one path's code. This is where the certificates are used, and the full runs of what has no path.
* `weave`: for a processor that runs the images, an execution of the whole window in which host and middle machine meet again and
  again, and `lower` for it.
* `stack`: the two composed by `SkewSpan.Skew.compose`. **`stack_observes`: stop that execution at any instruction of the
  processor, and at most `K` instructions later it can be said which transactions are done and what they left.** The way from there to
  the end of the transaction stays in the middle, as slack. Neither the window is committed for it nor the processor run on.
* `stopped_anywhere`: the same without the words of `SkewSpan`. `window_native`: the whole window.

What is assumed of the processor is what `TxRunsMem` assumes. The driver itself, which is C, is `glue`.
-/

namespace Trjitt.Decompile.SkewWindow
open Sbpf FissionCert SkewSpan PathWindow TapeCode Trjitt.Ir Trjitt.Backend
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64ProgramWitness (TxBegins)
set_option linter.unusedSimpArgs false

/-! ## The code of a path halts -/

section
variable {prog : VerifiedProgram}

/-- A step that goes on costs a unit, one that is out of units has none, and the stack keeps its size. -/
def Costs (s : VmState) : StepOutcome → Prop
  | .cont t => 0 < s.cu.toInt ∧ t.cu.toInt = s.cu.toInt - 1 ∧ t.mem.stack.data.size = s.mem.stack.data.size
  | .halt c t => (c = .outOfCompute → t.cu ≤ 0) ∧ t.mem.stack.data.size = s.mem.stack.data.size

/-- One instruction, without system calls. -/
theorem step_costs (s : VmState) : Costs s (stepInsn prog defaultSyscallHandler s) := by
  unfold stepInsn
  split
  · rename_i h; exact ⟨fun _ => h, rfl⟩
  · rename_i h
    have h1 : 0 < s.cu.toInt := by
      have := mt Int64.le_iff_toInt_le.mpr h
      have e : (0 : Int64).toInt = 0 := rfl
      omega
    have h2 : (s.cu - 1).toInt = s.cu.toInt - 1 := by
      have := s.cu.toInt_lt; have := s.cu.le_toInt
      rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
    have hs : ∀ {w : MemWidth} {a v : UInt64} {m : GuestMem}, s.mem.storeWithCfg prog.cfg w a v = some m → m.stack.data.size = s.mem.stack.data.size :=
      fun e => (memLayoutEq_guestMem_storeWithCfg e).2.1.symm
    split
    · exact ⟨nofun, rfl⟩
    · split
      · exact ⟨nofun, rfl⟩
      · rename_i insn _
        cases insn <;> dsimp only [defaultSyscallHandler] <;> (repeat' split) <;>
          first
          | exact ⟨nofun, rfl⟩
          | exact ⟨h1, h2, rfl⟩
          | (rename_i e; exact ⟨h1, h2, hs e⟩)

/-- A run with as many steps as units is a run to its end. -/
theorem run_ends : ∀ (n : Nat) (s : VmState), s.cu.toInt ≤ n → ∃ code t, runFuel prog defaultSyscallHandler n s = .halt code t ∧
    (code = .outOfCompute → t.cu ≤ 0) ∧ t.mem.stack.data.size = s.mem.stack.data.size
  | 0, s, h => ⟨_, _, rfl, fun _ => Int64.le_iff_toInt_le.mpr h, rfl⟩
  | n + 1, s, h => by
    have hc := step_costs (prog := prog) s
    unfold runFuel
    cases e : stepInsn prog defaultSyscallHandler s with
    | halt c t => rw [e] at hc; exact ⟨c, t, rfl, hc⟩
    | cont t =>
      rw [e] at hc
      obtain ⟨c1, c2, c3⟩ := hc
      obtain ⟨code, u, h1, h2, h3⟩ := run_ends n t (by omega)
      exact ⟨code, u, h1, h2, h3.trans c3⟩

end

/-! ## A frame to call the code with -/

/-- The inputs lie in different words of the code's frame, which is one of the stack's. -/
def Placed (C : PathCode) : Prop := C.inputs.toList.Pairwise (fun p q => p.1 ≠ q.1) ∧ (∀ p ∈ C.inputs, p.1 < 512) ∧ C.nest < 64

instance (C : PathCode) : Decidable (Placed C) := by unfold Placed; infer_instance

/-- The stack a host makes for the call: the inputs in their words, zeros elsewhere. -/
def frameByte (C : PathCode) (V : Mem) (j : Fin 262144) : UInt8 := match C.inputs.toList.find? fun p => 512 * C.nest + p.1 == j.val / 8 with
  | some p => V (p.2 + j.val % 8)
  | none => 0

def frameBytes (C : PathCode) (V : Mem) : ByteArray := ⟨Array.ofFn (frameByte C V)⟩

/-- The call: `q` units and nothing mapped, so the code has what it finds in its frame. -/
def frameCall (entry : Nat) (C : PathCode) (q : Int64) (V : Mem) : VmState :=
  { regs := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := entry, cu := q, frames := #[]
    mem := { rodata := ⟨0, .empty, false⟩, stack := ⟨0x200000000, frameBytes C V, true⟩, heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, .empty, true⟩ } }

theorem find_placed (k : Nat) : ∀ {l : List (Nat × Nat)} {p : Nat × Nat}, l.Pairwise (fun p q => p.1 ≠ q.1) → p ∈ l → l.find? (fun x => k + x.1 == k + p.1) = some p
  | x :: l, p, h, hp => by
    rw [List.pairwise_cons] at h
    rw [List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · rw [show (k + x.1 == k + p.1) = false by have := h.1 p hp; simp only [beq_eq_false_iff_ne, ne_eq]; omega]
      exact find_placed k h.2 hp

theorem ofFn_get {n : Nat} (f : Fin n → UInt8) {i : Nat} (h : i < n) : (ByteArray.mk (Array.ofFn f)).get! i = f ⟨i, h⟩ :=
  (getElem!_pos (Array.ofFn f) i (by rw [Array.size_ofFn]; exact h)).trans (Array.getElem_ofFn _)

theorem frame_loaded {C : PathCode} (h : Placed C) (V : Mem) : C.Loaded V fun j => (frameBytes C V).get! j := by
  intro p hp
  have hw := h.2.1 p hp
  have hn := h.2.2
  have hb : C.base = 4096 * C.nest := rfl
  have e : ∀ k, k < 8 → (frameBytes C V).get! (C.base + 8 * p.1 + k) = V (p.2 + k) := fun k hk => by
    have hb : C.base + 8 * p.1 + k < 262144 := by omega
    refine (ofFn_get _ hb).trans ?_
    unfold frameByte
    rw [show (C.base + 8 * p.1 + k) / 8 = 512 * C.nest + p.1 by omega, show (C.base + 8 * p.1 + k) % 8 = k by omega, find_placed _ h.1 (Array.mem_toList_iff.mpr hp)]
  unfold readM
  dsimp only
  rw [e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide), show (frameBytes C V).get! (C.base + 8 * p.1) = V p.2 from e 0 (by decide)]

/-- Nothing is mapped but the stack. -/
theorem frame_bare {C : PathCode} {V : Mem} {entry : Nat} {q : Int64} {cfg : AgaveConfig} {w : MemWidth} {a : UInt64} (hg : cfg.enableStackFrameGaps = false) (ha : ¬(0x200000000 ≤ a ∧ a < 0x300000000)) :
    (frameCall entry C q V).mem.loadWithCfg cfg w a = none := by
  have hs : (frameBytes C V).size = 262144 := Array.size_ofFn
  have hw : 0 < w.bytes.toNat := by cases w <;> decide
  have none_ : ∀ v wr, (⟨v, .empty, wr⟩ : MemRegion).offsetOf a w.bytes = none := fun v wr => by
    unfold MemRegion.offsetOf
    split
    · dsimp only
      rw [ite_eq_right (by show ¬(_ + _ ≤ 0); omega)]
    · rfl
  have off : (⟨0x200000000, frameBytes C V, true⟩ : MemRegion).offsetOf a w.bytes = none := by
    unfold MemRegion.offsetOf
    split
    · rename_i h
      have h : (0x200000000 : UInt64) ≤ a := h
      show (if (a - 0x200000000).toNat + w.bytes.toNat ≤ (frameBytes C V).size then _ else _) = _
      refine ite_eq_right ?_
      rw [hs, UInt64.toNat_sub_of_le _ _ h]
      have h1 : ¬ a < 0x300000000 := fun x => ha ⟨h, x⟩
      have h2 := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.lt_iff_toNat_lt] at h1
      have e1 : (0x300000000 : UInt64).toNat = 0x300000000 := rfl
      have e2 : (0x200000000 : UInt64).toNat = 0x200000000 := rfl
      omega
    · rfl
  simp [frameCall, GuestMem.loadWithCfg, GuestMem.load, none_, off, hg]

/-- What the code asks of its caller. -/
theorem frame_given {Ps : Array Prog} {prog : VerifiedProgram} {C : PathCode} (hg : prog.cfg.enableStackFrameGaps = false) (h : Placed C) (q : Int64) (V : Mem) : Given Ps prog C V (frameCall prog.entryPc C q V) where
  loaded := frame_loaded h V
  mapped := fun w a v ha hv => by
    rw [frame_bare hg (fun x => ?_)] at hv
    · cases hv
    · have h1 := UInt64.lt_iff_toNat_lt.mp x.2
      have e : accountsAt.toNat = 0x400000000 := rfl
      have hw : 0 < w.bytes.toNat := by cases w <;> decide
      rw [UInt64.toNat_add, e, nat_word (by omega)] at h1
      have e1 : (0x300000000 : UInt64).toNat = 0x300000000 := rfl
      omega
  data := fun p P _ _ w va v v' h1 h2 => by
    rw [frame_bare hg (fun x => absurd (UInt64.lt_of_lt_of_le (roWord_low h1) x.1) (UInt64.lt_irrefl _))] at h2
    cases h2

theorem frame_begins {Ps : Array Prog} {D : Dag} {paths : Array TapeCode.Path} {text : ByteArray} {prog : VerifiedProgram} {C : PathCode} (H : Compiled Ps D paths text prog C) (q : Int64) (hq : 0 ≤ q.toInt ∧ q.toInt < 2 ^ 62) (V : Mem) :
    TxBegins (liftVerifiedProgramWithRaw prog text) (frameCall prog.entryPc C q V) := by
  have F : X64ProgramWitness.StackFacts (liftVerifiedProgramWithRaw prog text) := X64PlannerCover.lifted_stack H.verified
  have hsz : (frameBytes C V).size = 262144 := Array.size_ofFn
  refine ⟨⟨by show 11 ≤ 11; omega, rfl, rfl⟩, ?_, hq, ?_, rfl, ?_⟩
  · refine ⟨fun _ => rfl, by show 0 + 0 ≤ _; omega, rfl, rfl, rfl, rfl, ?_, by show 0 ≤ 2048; omega, fun i h => absurd h (Nat.not_lt_zero i), fun i j _ h => absurd h (Nat.not_lt_zero j),
      fun i h => absurd h (Nat.not_lt_zero i), fun i h => absurd h (Nat.not_lt_zero i)⟩
    intro rid
    cases rid
    · show (frameBytes C V).size ≤ _; rw [hsz]; decide
    all_goals (show 0 ≤ _; omega)
  · show (frameBytes C V).size = _
    rw [hsz, F.1, F.2.1]
  · rw [F.2.1]; rfl

/-! ## Jobs and the driver -/

/-- The code of a path, and how the host calls it: a frame with the inputs in it. `Fits`: what the backend asks of the program. -/
structure Code (Fits : PackedIrProg → Prop) (m : Member) where
  text : ByteArray
  prog : VerifiedProgram
  dag : Dag
  paths : Array TapeCode.Path
  notes : PathCode
  compiled : Compiled m.Ps dag paths text prog notes
  one : paths.size = 1 ∧ paths[0]!.t = m.cert.tape
  /-- It makes no system calls: the machines here know none. -/
  quiet : notes.acts.derives = false
  fits : Fits (liftVerifiedProgramWithRaw prog text)
  enter : Mem → VmState
  begins : ∀ V, TxBegins (liftVerifiedProgramWithRaw prog text) (enter V)
  given : ∀ V, Given m.Ps prog notes V (enter V)

variable {Fits : PackedIrProg → Prop}

abbrev Code.ir {m : Member} (c : Code Fits m) : PackedIrProg := liftVerifiedProgramWithRaw c.prog c.text

/-- **Every checked tape that derives no addresses and whose inputs are placed apart has such a call.** -/
def Code.make {m : Member} {dag : Dag} {paths : Array TapeCode.Path} {text : ByteArray} {prog : VerifiedProgram} {notes : PathCode} (H : Compiled m.Ps dag paths text prog notes)
    (one : paths.size = 1 ∧ paths[0]!.t = m.cert.tape) (quiet : notes.acts.derives = false) (fits : Fits (liftVerifiedProgramWithRaw prog text)) (hp : Placed notes) (q : Int64) (hq : 0 ≤ q.toInt ∧ q.toInt < 2 ^ 62) : Code Fits m :=
  ⟨text, prog, dag, paths, notes, H, one, quiet, fits, frameCall prog.entryPc notes q, frame_begins H q hq, frame_given H.no_gaps hp q⟩

/-- The stores and the units that the frame `d` has. -/
def Code.stores {m : Member} (c : Code Fits m) (d : ByteArray) : List (Nat × MemWidth × UInt64) := c.notes.leaves[0]!.writes (fun j => d.get! j) c.notes.base
def Code.units {m : Member} (c : Code Fits m) (d : ByteArray) : UInt64 := c.notes.leaves[0]!.units.read (fun j => d.get! j) c.notes.base

/-- A transaction, and the code of its path if it has any. -/
structure Job (Fits : PackedIrProg → Prop) where
  tx : Tx
  code : Option (Σ m : Member, Code Fits m)
  of_path : ∀ {m c}, code = some ⟨m, c⟩ → tx.path = some m

/-- Between two transactions, or before one in full (`full`): how many are done, the host's copies, and what they came to. -/
@[ext] structure Spot where
  i : Nat
  o : Priv
  rs : List Receipt
  full : Bool

/-- What a call of a path's code gives the host: the frame it left, if it ended well and did not give up. -/
def answer (code : ExitCode) (vm : VmState) : Option ByteArray := if code = .ok ∧ vm.getReg 0 = 1 then some vm.mem.stack.data else none

/-- The accounts and the receipt that the frame `d` stands for. -/
def Code.result {m : Member} (c : Code Fits m) (B1 : Bank) (d : ByteArray) : Bank × Receipt :=
  if m.cert.code = 0 then (m.writeBack B1 (readAcct (applyStores (m.view B1) (c.stores d)) (m.view B1)), ⟨(c.units d).toNat, none⟩)
  else (B1, ⟨(c.units d).toNat, some m.cert.code⟩)

section
variable (js : List (Job Fits)) (B : Bank)

/-- One more is done. -/
def Spot.done (p : Spot) (names : Nat → Bool) (r : Bank × Receipt) : Spot := ⟨p.i + 1, p.o.take names r.1, p.rs ++ [r.2], false⟩

/-- **The host's driver**, where it runs no code: take the fee, compare the shape and call the path's code; or run the transaction
in full. `none`: nothing is left, or the next may not be in the block. -/
def glue (p : Spot) : Option (Spot ⊕ (Σ m : Member, Code Fits m × Bank)) :=
  match js[p.i]? with
  | none => none
  | some j =>
    if p.full then (j.tx.run (p.o.over B)).map fun r => .inl (p.done j.tx.names r)
    else some <| match j.code with
      | none => .inl { p with full := true }
      | some ⟨m, c⟩ => match m.pay (p.o.over B) with
        | none => .inl { p with full := true }
        | some B1 => if m.fits B1 then .inr ⟨m, c, B1⟩ else .inl { p with full := true }

/-- The driver after the call. -/
def back {m : Member} (p : Spot) (c : Code Fits m) (B1 : Bank) (a : Option ByteArray) : Spot :=
  match js[p.i]?, a with
  | some j, some d => p.done j.tx.names (c.result B1 d)
  | _, _ => { p with full := true }

/-! ## Three machines -/

abbrev Serial := Nat × Bank × List Receipt

def serialStep : Serial → Option Serial := fun (i, B, rs) => js[i]?.bind fun j => (j.tx.run B).map fun (B, r) => (i + 1, B, rs ++ [r])

inductive Mid (Fits : PackedIrProg → Prop) where
  | at_ (p : Spot)
  | inside (p : Spot) (m : Member) (c : Code Fits m) (B1 : Bank) (st : PackedIrState)

def midStep : Mid Fits → Option (Mid Fits)
  | .at_ p => (glue js B p).map fun
    | .inl q => .at_ q
    | .inr ⟨m, c, B1⟩ => .inside p m c B1 { vm := c.enter (m.view B1) }
  | .inside p m c B1 st => some <| match packedSemantics.step c.ir defaultSyscallHandler st with
    | .cont st' => .inside p m c B1 st'
    | .contSpan _ st' _ => .inside p m c B1 st'
    | .halt code vm => .at_ (back js p c B1 (answer code vm))
    | .haltSpan _ code vm _ => .at_ (back js p c B1 (answer code vm))

/-- A processor that runs `ir` from the guest state `vm`, and what the host reads when it is back. -/
structure Native (ir : PackedIrProg) (vm : VmState) where
  St : Type
  machine : HostMachine St
  start : St
  sim : PackedSegmentSimSpec machine packedSemantics ir defaultSyscallHandler
  every : ∀ pc, sim.endsUnit pc = true
  started : sim.entryRel { vm := vm } start
  back : St → Prop
  fetch : St → Option ByteArray
  read : ∀ {code v s}, v.mem.stack.data.size = vm.mem.stack.data.size → sim.haltRel code v s → back s ∧ fetch s = answer code v

variable (N : ∀ {m : Member} (c : Code Fits m) (V : Mem), Native c.ir (c.enter V))

inductive Host where
  | at_ (p : Spot)
  | inside (p : Spot) (m : Member) (c : Code Fits m) (B1 : Bank) (s : (N c (m.view B1)).St)

inductive HostStep : Host N → Host N → Prop where
  | glue {p q : Spot} : glue js B p = some (.inl q) → HostStep (.at_ p) (.at_ q)
  | call {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} : SkewWindow.glue js B p = some (.inr ⟨m, c, B1⟩) → HostStep (.at_ p) (.inside p m c B1 (N c (m.view B1)).start)
  | run {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} {s t : (N c (m.view B1)).St} : (N c (m.view B1)).machine.step s t → HostStep (.inside p m c B1 s) (.inside p m c B1 t)
  | ret {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} {s : (N c (m.view B1)).St} : (N c (m.view B1)).back s → HostStep (.inside p m c B1 s) (.at_ (back js p c B1 ((N c (m.view B1)).fetch s)))

end

/-! ## One call of a path's code -/

/-- What a run of the code from `enter` comes to. -/
theorem code_ends {m : Member} (c : Code Fits m) (V : Mem) {n : Nat} (hn : (c.enter V).cu.toInt ≤ n) :
    ∃ code vm, packedSemantics.runState c.ir defaultSyscallHandler n { vm := c.enter V } = .halt code vm ∧ (code = .outOfCompute → vm.cu ≤ 0) ∧
      vm.mem.stack.data.size = (c.enter V).mem.stack.data.size ∧ Follows m.Ps c.paths c.notes V code vm := by
  obtain ⟨code, vm, h1, h2, h3⟩ := run_ends (prog := c.prog) n (c.enter V) hn
  exact ⟨code, vm, (verifyProgramWithConfig_liftWithRaw_eq_sbpf .v0 c.text 0 (.forVersion .v0) c.prog c.compiled.verified (by have := c.compiled.small; omega) _ n _).trans h1,
    h2, h3, compiled_follows c.compiled (fun e => by rw [c.quiet] at e; cases e) (c.begins V) (c.given V) h1⟩

section
variable {js : List (Job Fits)} {B : Bank}

theorem runState_zero {ir : PackedIrProg} {st : PackedIrState} {code : ExitCode} {vm : VmState} (h : packedSemantics.runState ir defaultSyscallHandler 0 st = .halt code vm)
    (hc : code = .outOfCompute → vm.cu ≤ 0) : packedSemantics.step ir defaultSyscallHandler st = .halt code vm := by
  unfold PackedSemantics.runState at h
  cases h
  exact stepPackedIr_cu_le_zero ir _ st (hc rfl)

/-- A run to a real end, one step on: the step halts there, or goes on to a state from where less is left. -/
theorem runState_step {ir : PackedIrProg} : ∀ {n : Nat} {st : PackedIrState} {code : ExitCode} {vm : VmState}, PackedIrStateValid st →
    packedSemantics.runState ir defaultSyscallHandler n st = .halt code vm → (code = .outOfCompute → vm.cu ≤ 0) →
    (packedSemantics.step ir defaultSyscallHandler st = .halt code vm ∨ ∃ d f, packedSemantics.step ir defaultSyscallHandler st = .haltSpan d code vm f) ∨
    ∃ st' k, k < n ∧ PackedIrStateValid st' ∧ packedSemantics.runState ir defaultSyscallHandler k st' = .halt code vm ∧
      (packedSemantics.step ir defaultSyscallHandler st = .cont st' ∨ ∃ d f, packedSemantics.step ir defaultSyscallHandler st = .contSpan d st' f)
  | 0, st, code, vm, _, h, hc => .inl (.inl (runState_zero h hc))
  | n + 1, st, code, vm, hv, h, hc => by
    have hp := fun st' => stepPackedIr_preserves_valid ir defaultSyscallHandler (st' := st') hv
    rw [PackedSemantics.runState] at h
    cases e : packedSemantics.step ir defaultSyscallHandler st with
    | halt c v => rw [e] at h; cases h; exact .inl (.inl rfl)
    | cont st' => rw [e] at h; exact .inr ⟨st', n, by omega, (hp st').1 e, h, .inl rfl⟩
    | contSpan d st' f =>
      rw [e] at h
      obtain ⟨h1, h2⟩ := (hp st').2.1 d f e
      by_cases hd : d ≤ n
      · simp only [hd, ↓reduceIte] at h
        exact .inr ⟨st', n - d, by omega, h1, h, .inr ⟨d, f, rfl⟩⟩
      · simp only [hd, ↓reduceIte] at h
        cases h
        exact absurd (hc rfl) (h2 (n + 1) (by omega) (by omega))
    | haltSpan d c v f =>
      rw [e] at h
      by_cases hd : d ≤ n
      · simp only [hd, ↓reduceIte] at h
        cases h
        exact .inl (.inr ⟨d, f, rfl⟩)
      · simp only [hd, ↓reduceIte] at h
        cases h
        exact absurd (hc rfl) ((hp st).2.2 d c v f e (n + 1) (by omega) (by omega))

/-- The middle machine runs the code to its end. -/
theorem inside_ends {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} : ∀ (n : Nat) {st : PackedIrState} {code : ExitCode} {vm : VmState}, PackedIrStateValid st →
    packedSemantics.runState c.ir defaultSyscallHandler n st = .halt code vm → (code = .outOfCompute → vm.cu ≤ 0) →
    ∃ k, k ≤ n ∧ iter (midStep js B) (k + 1) (.inside p m c B1 st) = some (.at_ (back js p c B1 (answer code vm))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro st code vm hv h hc
    rcases runState_step hv h hc with (e | ⟨d, f, e⟩) | ⟨st', k, hk, hv', h', e⟩
    · exact ⟨0, Nat.zero_le _, by simp [iter, midStep, e]⟩
    · exact ⟨0, Nat.zero_le _, by simp [iter, midStep, e]⟩
    · obtain ⟨q, hq, hi⟩ := ih k hk hv' h' hc
      have hs : midStep js B (.inside p m c B1 st) = some (.inside p m c B1 st') := by
        rcases e with e | ⟨d, f, e⟩ <;> simp [midStep, e]
      exact ⟨q + 1, by omega, by rw [iter, hs]; exact hi⟩

/-! ## The window over the middle machine -/

/-- Everything a job says is so. -/
def Ready (js : List (Job Fits)) : Prop := ∀ j ∈ js, j.tx.Ok

/-- The code of every path is entered with at most `Q` units. -/
def Within (js : List (Job Fits)) (Q : Nat) : Prop := ∀ j ∈ js, ∀ m c, j.code = some ⟨m, c⟩ → ∀ V, (c.enter V).cu.toInt ≤ Q

/-- The serial machine stands where the driver does. -/
def Stands (B : Bank) (s : Serial) (x : Mid Fits) : Prop := ∃ p : Spot, x = .at_ p ∧ s = (p.i, p.o.over B, p.rs)

/-- **What a path's code gave is what the transaction does.** -/
theorem result_run {j : Job Fits} (hj : j.tx.Ok) {m : Member} {c : Code Fits m} (hc : j.code = some ⟨m, c⟩) {o : Priv} {B1 : Bank} (hp : m.pay (o.over B) = some B1) (hf : m.fits B1 = true)
    {code : ExitCode} {vm : VmState} (H : Follows m.Ps c.paths c.notes (m.view B1) code vm) {d : ByteArray} (ha : answer code vm = some d) :
    j.tx.run (o.over B) = some (c.result B1 d) := by
  unfold answer at ha
  split at ha
  case isFalse => cases ha
  rename_i h
  cases ha
  obtain ⟨n, h1, -, e⟩ := H h.1 (by rw [h.2]; decide)
  have h0 : n = 0 := by have := c.one.1; omega
  subst h0
  rw [c.one.2] at e
  change _ = some (applyStores (m.view B1) (c.stores vm.mem.stack.data), c.units vm.mem.stack.data) at e
  refine j.tx.path_run hj ?_
  rw [j.of_path hc, Option.bind_some]
  unfold Member.onPath
  rw [hp, Option.bind_some, hf, ite_eq_left rfl, e, Option.map_some]
  rfl

/-- **From any place in the window, on to a place between two transactions**, in at most the units of one path's code and two steps
more, and there the driver has what the block says. -/
def upper (hj : Ready js) {Q : Nat} (hQ : Within js Q) : Meets (serialStep js) (midStep js B) (Q + 2) where
  met := Stands B
  look := Stands B
  look_met h := h
  next := by
    rintro s x ⟨p, rfl, rfl⟩
    unfold midStep
    cases hg : js[p.i]? with
    | none => left; simp [glue, hg]
    | some j =>
      have hok := hj j (List.mem_of_getElem? hg)
      -- the transaction in full, or a step of the driver that does nothing yet
      have asks : ∀ {q : Spot}, glue js B p = some (.inl q) → q = { p with full := true } → ∃ a b s' x', 1 ≤ b ∧ b ≤ Q + 2 ∧
          iter (serialStep js) a (p.i, p.o.over B, p.rs) = some s' ∧ iter (midStep js B) b (.at_ p) = some x' ∧ Stands B s' x' := fun {q} e1 e2 =>
        ⟨0, 1, _, .at_ q, by omega, by omega, rfl, by simp [iter, midStep, e1], q, rfl, by rw [e2]⟩
      by_cases hfull : p.full = true
      · cases hr : j.tx.run (p.o.over B) with
        | none => left; simp [glue, hg, hfull, hr]
        | some r =>
          right
          refine ⟨1, 1, _, .at_ (p.done j.tx.names r), by omega, by omega, by simp [iter, serialStep, hg, hr]; rfl, by simp [iter, midStep, glue, hg, hfull, hr], _, rfl, ?_⟩
          simp only [Spot.done]
          rw [Priv.take_over (hok.keeps hr)]
      · right
        cases hc : j.code with
        | none => exact asks (by simp [glue, hg, hfull, hc]) rfl
        | some mc =>
          obtain ⟨m, c⟩ := mc
          cases hp : m.pay (p.o.over B) with
          | none => exact asks (by simp [glue, hg, hfull, hc, hp]) rfl
          | some B1 =>
            by_cases hf : m.fits B1 = true
            case neg => exact asks (by simp [glue, hg, hfull, hc, hp, hf]) rfl
            have hgl : glue js B p = some (.inr ⟨m, c, B1⟩) := by simp [glue, hg, hfull, hc, hp, hf]
            obtain ⟨code, vm, h1, h2, -, h4⟩ := code_ends c (m.view B1) (hQ j (List.mem_of_getElem? hg) m c hc (m.view B1))
            obtain ⟨k, hk, hi⟩ := inside_ends (js := js) (B := B) (p := p) (B1 := B1) Q (packedIrStateValid_init _) h1 h2
            have hx : iter (midStep js B) (k + 2) (.at_ p) = some (.at_ (back js p c B1 (answer code vm))) := by
              rw [iter]; simp only [midStep, hgl, Option.map_some, Option.bind_some]; exact hi
            cases ha : answer code vm with
            | none => exact ⟨0, k + 2, _, _, by omega, by omega, rfl, hx, _, rfl, by simp [back, ha]⟩
            | some d =>
              have hr := result_run hok hc hp hf h4 ha
              refine ⟨1, k + 2, _, _, by omega, by omega, by simp [iter, serialStep, hg, hr]; rfl, hx, _, rfl, ?_⟩
              simp only [back, hg, ha, Spot.done]
              rw [Priv.take_over (hok.keeps hr)]

end

/-! ## An execution of the host -/

section Weaving
variable {S X : Type} (g : S → Option S) (meet : S → X → Prop)

/-- What is left of an execution, one step on. An execution is deterministic, whatever it was chosen from. -/
def rest : List X → Option (List X)
  | _ :: y :: l => some (y :: l)
  | _ => none

/-- `l` is the rest of an execution of the host, and `g` from `s` meets it again and again, never more than `K` steps apart. -/
inductive Along (K : Nat) : S → List X → Prop
  | stop {s : S} {x : X} : meet s x → Along K s [x]
  | next {s s' : S} {x y : X} {seg l : List X} {a : Nat} : meet s x → iter g a s = some s' → seg.length + 1 ≤ K → Along K s' (y :: l) → Along K s (x :: (seg ++ y :: l))

/-- One step after the other. -/
inductive Execution (R : X → X → Prop) : List X → Prop
  | singleton (x : X) : Execution R [x]
  | cons_cons {x y : X} {l : List X} : R x y → Execution R (y :: l) → Execution R (x :: y :: l)

variable {g meet}

theorem last_over : ∀ (seg : List X) (x y : X) (l : List X), (x :: (seg ++ y :: l)).getLast? = (y :: l).getLast?
  | [], _, _, _ => List.getLast?_cons_cons
  | z :: seg, _, y, l => (List.getLast?_cons_cons (l := seg ++ y :: l)).trans (last_over seg z y l)

theorem rest_over : ∀ (seg : List X) (x y : X) (l : List X), iter rest (seg.length + 1) (x :: (seg ++ y :: l)) = some (y :: l)
  | [], _, _, _ => rfl
  | z :: seg, _, y, l => rest_over seg z y l

theorem Along.mono {K K' : Nat} {s : S} {l : List X} (h : Along g meet K s l) (hK : K ≤ K') : Along g meet K' s l := by
  induction h with
  | stop h => exact .stop h
  | next h1 h2 h3 _ ih => exact .next h1 h2 (by omega) ih

/-- `g` goes ahead where the host stands still. -/
theorem Along.pre {K a : Nat} {s s' : S} {x : X} {l : List X} (hm : meet s x) (ha : iter g a s = some s') (h : Along g meet K s' (x :: l)) (hl : l ≠ []) : Along g meet K s (x :: l) := by
  cases h with
  | stop _ => exact absurd rfl hl
  | next h1 h2 h3 h4 => exact .next hm (by rw [iter_add, ha]; exact h2) h3 h4

/-- Such an execution as a pair of machines that meet. -/
def lower (K : Nat) : Meets g (rest (X := X)) K where
  met := Along g meet K
  look := Along g meet K
  look_met h := h
  next := by
    intro s l h
    cases h with
    | stop _ => exact .inl rfl
    | next h1 h2 h3 h4 => exact .inr ⟨_, _, _, _, by omega, h3, h2, rest_over _ _ _ _, h4⟩

end Weaving

section
variable {js : List (Job Fits)} {B : Bank} {N : ∀ {m : Member} (c : Code Fits m) (V : Mem), Native c.ir (c.enter V)}

/-- Where the two machines are the same place: the driver's own, or the simulation's. -/
inductive Meet : Mid Fits → Host N → Prop
  | at_ (p : Spot) : Meet (.at_ p) (.at_ p)
  | inside {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} {st : PackedIrState} {s : (N c (m.view B1)).St} :
      (N c (m.view B1)).sim.entryRel st s → Meet (.inside p m c B1 st) (.inside p m c B1 s)

theorem chain_of_steps {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} {k : Nat} {s t : (N c (m.view B1)).St} (h : StepN (N c (m.view B1)).machine k s t) {l : List (Host N)}
    (hl : Execution (HostStep js B N) (.inside p m c B1 t :: l)) :
    (k = 0 ∧ s = t) ∨ ∃ seg : List (Host N), seg.length + 1 = k ∧ Execution (HostStep js B N) (.inside p m c B1 s :: (seg ++ .inside p m c B1 t :: l)) := by
  induction h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | @succ k s s1 t hs _ ih =>
    right
    rcases ih hl with ⟨rfl, rfl⟩ | ⟨seg, h1, h2⟩
    · exact ⟨[], rfl, .cons_cons (.run hs) hl⟩
    · exact ⟨.inside p m c B1 s1 :: seg, by simp [h1], .cons_cons (.run hs) h2⟩

/-- One call: from a place where the simulation has the host, to its return, and on along `l`. -/
theorem weave_call {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} {code : ExitCode} {vm : VmState} (hsz : vm.mem.stack.data.size = (c.enter (m.view B1)).mem.stack.data.size)
    (hc : code = .outOfCompute → vm.cu ≤ 0) {K : Nat} {l : List (Host N)}
    (hA : Along (midStep js B) (Meet (N := N)) K (.at_ (back js p c B1 (answer code vm))) (.at_ (back js p c B1 (answer code vm)) :: l))
    (hl : Execution (HostStep js B N) (.at_ (back js p c B1 (answer code vm)) :: l)) :
    ∀ (n : Nat) {st : PackedIrState} {s : (N c (m.view B1)).St}, PackedIrStateValid st → (N c (m.view B1)).sim.entryRel st s →
      packedSemantics.runState c.ir defaultSyscallHandler n st = .halt code vm →
      ∃ K' l', l' ≠ [] ∧ Execution (HostStep js B N) (.inside p m c B1 s :: l') ∧ Along (midStep js B) (Meet (N := N)) K' (.inside p m c B1 st) (.inside p m c B1 s :: l') ∧
        (Host.inside p m c B1 s :: l').getLast? = (Host.at_ (back js p c B1 (answer code vm)) :: l).getLast? := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro st s hv hr h
    have hend := (N c (m.view B1)).every
    -- the return
    have halts : (∃ k t, 1 ≤ k ∧ StepN (N c (m.view B1)).machine k s t ∧ (N c (m.view B1)).sim.haltRel code vm t) →
        midStep js B (.inside p m c B1 st) = some (.at_ (back js p c B1 (answer code vm))) →
        ∃ K' l', l' ≠ [] ∧ Execution (HostStep js B N) (.inside p m c B1 s :: l') ∧ Along (midStep js B) (Meet (N := N)) K' (.inside p m c B1 st) (.inside p m c B1 s :: l') ∧
          (Host.inside p m c B1 s :: l').getLast? = (Host.at_ (back js p c B1 (answer code vm)) :: l).getLast? := by
      rintro ⟨k, t, hk, hs, hh⟩ hm
      obtain ⟨r1, r2⟩ := (N c (m.view B1)).read hsz hh
      have hret : Execution (HostStep js B N) (.inside p m c B1 t :: .at_ (back js p c B1 (answer code vm)) :: l) := .cons_cons (by have := HostStep.ret (js := js) (B := B) (N := N) (p := p) r1; rwa [r2] at this) hl
      rcases chain_of_steps hs hret with ⟨rfl, -⟩ | ⟨seg, h1, h2⟩
      · omega
      · refine ⟨max K (k + 1), (seg ++ [.inside p m c B1 t]) ++ .at_ (back js p c B1 (answer code vm)) :: l, by simp, by simpa using h2,
          .next (a := 1) (.inside hr) (by simp [iter, hm]) (by simp; omega) (hA.mono (by omega)), ?_⟩
        rw [List.append_assoc]
        exact (last_over seg _ _ _).trans (last_over [] _ _ _)
    rcases runState_step hv h hc with (e | ⟨d, f, e⟩) | ⟨st', k, hk, hv', h', e⟩
    · exact halts ((N c (m.view B1)).sim.unit_halt st s st code vm hr hv (.refl st) e) (by simp [midStep, e])
    · exact halts ((N c (m.view B1)).sim.unit_haltSpan st s st d code vm f hr hv (.refl st) e) (by simp [midStep, e])
    · have hs : midStep js B (.inside p m c B1 st) = some (.inside p m c B1 st') := by
        rcases e with e | ⟨d, f, e⟩ <;> simp [midStep, e]
      obtain ⟨i, t, ht, hr'⟩ : ∃ i t, StepN (N c (m.view B1)).machine i s t ∧ (N c (m.view B1)).sim.entryRel st' t := by
        rcases e with e | ⟨d, f, e⟩
        · exact (N c (m.view B1)).sim.unit_cont st s st st' hr hv (.refl st) (hend _) e
        · exact (N c (m.view B1)).sim.unit_span st s st st' d f hr hv (.refl st) e
      obtain ⟨K1, l1, h1, h2, h3, h4⟩ := ih k hk hv' hr' h'
      rcases chain_of_steps ht h2 with ⟨-, rfl⟩ | ⟨seg, g1, g2⟩
      · exact ⟨K1, l1, h1, h2, .pre (a := 1) (.inside hr) (by simp [iter, hs]) h3 h1, h4⟩
      · refine ⟨max K1 i, seg ++ .inside p m c B1 t :: l1, by simp, g2, .next (a := 1) (.inside hr) (by simp [iter, hs]) (by omega) (h3.mono (by omega)), ?_⟩
        rw [last_over]; exact h4

/-- How much of the window is left at `p`. -/
def left (js : List (Job Fits)) (p : Spot) : Nat := 2 * (js.length - p.i) + if p.full then 0 else 1

theorem back_left {p : Spot} {m : Member} {c : Code Fits m} {B1 : Bank} {a : Option ByteArray} (hi : p.i < js.length) (hf : p.full = false) : left js (back js p c B1 a) < left js p := by
  unfold back
  split
  · simp only [left, Spot.done, hf]; simp; omega
  · simp [left, hf]

/-- **An execution of the whole window** that the middle machine keeps meeting, from any place of the driver to where the block ends. -/
theorem weave (B : Bank) (N : ∀ {m : Member} (c : Code Fits m) (V : Mem), Native c.ir (c.enter V)) : ∀ (n : Nat) (p : Spot), left js p ≤ n →
    ∃ K l q, Execution (HostStep js B N) (.at_ p :: l) ∧ Along (midStep js B) (Meet (N := N)) K (.at_ p) (.at_ p :: l) ∧
      (Host.at_ (N := N) p :: l).getLast? = some (.at_ q) ∧ glue js B q = none := by
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨0, [], p, .singleton _, .stop (.at_ p), rfl, ?_⟩
    have : js.length ≤ p.i := by unfold left at hp; omega
    simp [glue, List.getElem?_eq_none this]
  | succ n ih =>
    intro p hp
    cases hg : glue js B p with
    | none => exact ⟨0, [], p, .singleton _, .stop (.at_ p), rfl, hg⟩
    | some e =>
      obtain ⟨j, hj⟩ : ∃ j, js[p.i]? = some j := by
        cases h : js[p.i]? with
        | none => simp [glue, h] at hg
        | some j => exact ⟨j, rfl⟩
      have hi : p.i < js.length := (List.getElem?_eq_some_iff.mp hj).1
      cases e with
      | inl q =>
        have hq : left js q < left js p := by
          simp only [glue, hj] at hg
          split at hg
          · rename_i hf
            rw [Option.map_eq_some_iff] at hg
            obtain ⟨r, -, hr⟩ := hg
            cases hr
            simp [left, Spot.done, hf]; omega
          · rename_i hf
            have hf : p.full = false := by simpa using hf
            repeat' split at hg
            all_goals first | (cases hg; simp [left, hf]) | cases hg
        obtain ⟨K, l, r, h1, h2, h3, h4⟩ := ih q (by omega)
        exact ⟨max K 1, .at_ q :: l, r, .cons_cons (.glue hg) h1, .next (seg := []) (a := 1) (.at_ p) (by simp [iter, midStep, hg]) (by simp; omega) (h2.mono (by omega)),
          by rw [List.getLast?_cons_cons]; exact h3, h4⟩
      | inr e =>
        obtain ⟨m, c, B1⟩ := e
        have hf : p.full = false := by
          cases h : p.full with
          | false => rfl
          | true => simp [glue, hj, h] at hg
        obtain ⟨code, vm, h1, h2, h3, -⟩ := code_ends c (m.view B1) (n := (c.enter (m.view B1)).cu.toInt.toNat) (by omega)
        have hlt := back_left (c := c) (B1 := B1) (a := answer code vm) hi hf
        obtain ⟨K, l, r, g1, g2, g3, g4⟩ := ih (back js p c B1 (answer code vm)) (by omega)
        obtain ⟨K', l', -, k2, k3, k4⟩ := weave_call h3 h2 g2 g1 _ (packedIrStateValid_init _) (N c (m.view B1)).started h1
        exact ⟨max K' 1, _ :: l', r, .cons_cons (.call hg) k2, .next (seg := []) (a := 1) (.at_ p) (by simp [iter, midStep, hg]) (by simp; omega) (k3.mono (by omega)),
          by rw [List.getLast?_cons_cons, k4]; exact g3, g4⟩

/-! ## The stack -/

/-- Before the first transaction. -/
def Spot.first : Spot := ⟨0, fun _ => none, [], false⟩

/-- **The window on the processor**: serial transactions in the middle machine, and that in the execution `l`. Where the processor is stopped and
where a transaction ends are bridged in the middle, by any run. -/
def stack (hj : Ready js) {Q : Nat} (hQ : Within js Q) (K : Nat) (l0 : List (Host N)) : Skew (runs (serialStep js)) (runs (rest (X := Host N))) :=
  Skew.compose
    ((upper (B := B) hj hQ).skew (fun s x => s = (0, B, []) ∧ x = .at_ .first) fun h => ⟨.first, h.2, h.1⟩)
    ((lower (g := midStep js B) (meet := Meet (N := N)) K).skew (fun s l => l = l0 ∧ s = .at_ .first ∧ Along (midStep js B) Meet K s l) fun h => h.2.2)
    (fun _ => True) (fun k => (steps _).of k ≤ Q + 2)

/-- **Stopped anywhere, it can be asked** at most `K` steps later. The middle machine is at most `Q + 2` steps before the end of a transaction then,
and takes them without the processor. -/
theorem stack_observes (hj : Ready js) {Q : Nat} (hQ : Within js Q) (K : Nat) (l0 : List (Host N)) :
    (stack (B := B) hj hQ K l0).Observes fun k => (steps _).of k ≤ K :=
  Skew.compose_observes ((upper hj hQ).observes fun h => ⟨.first, h.2, h.1⟩) ((lower K).observes fun h => h.2.2)

/-- What is known where the processor has been let run on: which transactions are done, and what the host's copies are worth. `d`: the middle machine's
way to the end of a transaction, which no processor takes. -/
theorem stopped_anywhere (hj : Ready js) {Q : Nat} (hQ : Within js Q) {K : Nat} {l : List (Host N)} (hl : Along (midStep js B) Meet K (.at_ .first) l)
    {n : Nat} {z : List (Host N)} (hz : iter rest n l = some z) :
    ∃ k z', k ≤ K ∧ iter rest k z = some z' ∧ ∃ (x : Mid Fits) (h : Host N) (t : List (Host N)), z' = h :: t ∧ Meet x h ∧
      ∃ d p, d ≤ Q + 2 ∧ iter (midStep js B) d x = some (.at_ p) ∧ ∃ a, iter (serialStep js) a (0, B, []) = some (p.i, p.o.over B, p.rs) := by
  obtain ⟨⟨⟨⟨x, z'⟩, hx⟩, ⟨⟨s, y⟩, p, hy, hs⟩, ⟨d, hd⟩, hdQ⟩, ⟨gu, gl, cell⟩, ⟨k, hk⟩, hkK, -⟩ :=
    stack_observes (N := N) (B := B) hj hQ K l ⟨⟨(.at_ .first, l), rfl, rfl, hl⟩, ⟨((0, B, []), .at_ .first), rfl, rfl⟩, ⟨0, rfl⟩, trivial⟩ (z := z) ⟨n, hz⟩
  have e1 : iter (midStep js B) d x = some (.at_ p) := (show iter (midStep js B) d x = some y from hd).trans (congrArg some hy)
  have e2 : iter (serialStep js) gu.1.1 (0, B, []) = some (p.i, p.o.over B, p.rs) := (show iter (serialStep js) gu.1.1 (0, B, []) = some s from gu.1.2).trans (congrArg some hs)
  have hx : Along (midStep js B) (Meet (N := N)) K x z' := hx
  refine ⟨k, z', hkK, hk, x, ?_⟩
  cases hx with
  | stop h => exact ⟨_, _, rfl, h, d, p, hdQ, e1, _, e2⟩
  | next h _ _ _ => exact ⟨_, _, rfl, h, d, p, hdQ, e1, _, e2⟩

theorem Along.last {S X : Type} {g : S → Option S} {meet : S → X → Prop} {K : Nat} {s : S} {l : List X} (h : Along g meet K s l) {z : X} (hz : l.getLast? = some z) :
    ∃ a s', iter g a s = some s' ∧ meet s' z := by
  induction h with
  | stop h => cases hz; exact ⟨0, _, rfl, h⟩
  | next h1 h2 h3 _ ih =>
    rw [last_over] at hz
    obtain ⟨a, s', e, hm⟩ := ih hz
    exact ⟨_, s', by rw [iter_add, h2]; exact e, hm⟩

/-- The place where a deterministic machine stops is one. -/
theorem stop_unique {S : Type} {g : S → Option S} {a b : Nat} {s x y : S} (ha : iter g a s = some x) (hx : g x = none) (hb : iter g b s = some y) (hy : g y = none) : x = y := by
  have stay : ∀ {n : Nat} {z w : S}, g z = none → iter g n z = some w → w = z := fun {n z w} hz h => by
    cases n with
    | zero => cases h; rfl
    | succ n => rw [iter, hz] at h; cases h
  rcases Nat.le_total a b with h | h
  · exact (stay hx (iter_rest ha hb h)).symm
  · exact stay hy (iter_rest hb ha h)

/-- The block as steps of the serial machine. -/
theorem serial_iter : ∀ (suf pre : List (Job Fits)) (B B' : Bank) (rs0 rs : List Receipt), serial (suf.map (·.tx)) B = some (B', rs) →
    iter (serialStep (pre ++ suf)) suf.length (pre.length, B, rs0) = some ((pre ++ suf).length, B', rs0 ++ rs)
  | [], pre, B, B', rs0, rs, h => by cases h; simp [iter]
  | j :: suf, pre, B, B', rs0, rs, h => by
    simp only [List.map_cons, serial, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨B1, r⟩, h1, ⟨B2, rs2⟩, h2, h3⟩ := h
    cases h3
    have := serial_iter suf (pre ++ [j]) B1 B2 (rs0 ++ [r]) rs2 h2
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at this
    rw [List.length_cons, iter]
    simp only [serialStep, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, h1, Option.map_some]
    simpa using this

/-- **The whole window.** There is an execution of the host from the first call to where nothing is left, and it can be stopped anywhere
(`stopped_anywhere`). When the transactions, each in full and committed before the next, leave `B'` and come to `rs`, then the driver ends with all of
them done, with these receipts, and with copies whose commit leaves `B'`. -/
theorem window_native (N : ∀ {m : Member} (c : Code Fits m) (V : Mem), Native c.ir (c.enter V)) (hj : Ready js) {Q : Nat} (hQ : Within js Q)
    {B' : Bank} {rs : List Receipt} (hs : serial (js.map (·.tx)) B = some (B', rs)) :
    ∃ K l q, Execution (HostStep js B N) (.at_ .first :: l) ∧ Along (midStep js B) Meet K (.at_ .first) (.at_ .first :: l) ∧
      (Host.at_ (N := N) .first :: l).getLast? = some (.at_ q) ∧ q.i = js.length ∧ q.rs = rs ∧ q.o.over B = B' := by
  obtain ⟨K, l, q, h1, h2, h3, h4⟩ := weave B N _ Spot.first (Nat.le_refl (left js .first))
  refine ⟨K, l, q, h1, h2, h3, ?_⟩
  obtain ⟨a, x, ha, hm⟩ := h2.last h3
  cases hm
  have hstop : midStep js B (.at_ q) = none := by simp [midStep, h4]
  obtain ⟨a', b, s', x', k1, -, -, k4, k5, p, rfl, k6⟩ := (upper (B := B) hj hQ).reach a (s := (0, B, [])) (t := .at_ .first) ⟨.first, rfl, rfl⟩ ha fun _ => ⟨.first, rfl, rfl⟩
  have hb : b = a := by
    have := iter_rest ha k5 k1
    cases hd : b - a with
    | zero => omega
    | succ n => rw [hd, iter, hstop] at this; cases this
  subst hb
  cases ha.symm.trans k5
  have e := serial_iter js [] B B' [] rs hs
  have hq : serialStep js s' = none := by
    subst k6
    unfold glue at h4
    simp only [serialStep]
    split at h4
    · rename_i hn; simp [hn]
    · rename_i j hj'
      split at h4
      · rw [hj']; simpa using h4
      · cases h4
  have := stop_unique k4 hq e (by simp [serialStep])
  rw [k6] at this
  injection this with t1 t2
  injection t2 with t2 t3
  exact ⟨t1, by simpa using t3, t2⟩

end

/-! ## x86-64 -/

section X64
open Trjitt.Backend.X64PlannerCover (planOf lifted_covered lifted_empty lifted_stack)
open Trjitt.Backend.X64Emit Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64ProgramMem
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramWitness
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64WholeSim Trjitt.Backend.X64EmptyEntry Trjitt.Backend.X64SliceSim

/-- What the backend asks of a program: that its image is not larger than the placement allows. -/
def X64Fits (ir : PackedIrProg) : Prop := 3 * (compileX64 ir (planOf ir)).code.size < 2 ^ 31

/-- The host's reading of the call's frame: the exit code and `r0`, then the guest's stack through the pointer in the context. -/
def x64Fetch (a : X64Abi) (s : ZellicX86.State) : Option ByteArray :=
  if readExitCode a s = 0 ∧ readRetR0 a s = 1 then
    some ⟨Array.ofFn (n := ((oracleEnv a).field64 s.proc.mm.mem (flatLenOff .stack)).toNat) fun i =>
      UInt8.ofBitVec (s.proc.mm.mem.readByte (ZellicX86.Addr.add ((oracleEnv a).field64 s.proc.mm.mem (flatPtrOff .stack)) i.val))⟩
  else none

theorem x64Fetch_read {a : X64Abi} {code : ExitCode} {v : VmState} {s : X64Arch.MachineState × HostSide} (hsz : v.mem.stack.data.size < 2 ^ 64) {sys : SyscallHandler} (h : ObservedMem a sys code v s) :
    x64Fetch a s.1.1 = answer code v := by
  obtain ⟨ho, hm, -⟩ := h
  unfold x64Fetch answer
  by_cases hc : code = .ok
  · subst hc
    have e1 : readExitCode a s.1.1 = 0 := ho.exit (by decide)
    rw [e1, ho.r0 rfl]
    simp only [true_and]
    split
    · have hr := (hm rfl).1
      have hs := hr.size .stack
      have hn : ((oracleEnv a).field64 s.1.1.proc.mm.mem (flatLenOff .stack)).toNat = v.mem.stack.data.size := by
        rw [hs]; exact Nat.mod_eq_of_lt hsz
      congr 1
      refine ByteArray.ext (Array.ext (by simp only [Array.size_ofFn]; exact hn) fun i h1 h2 => ?_)
      simp only [Array.getElem_ofFn]
      have := hr.bytes .stack i h2
      rw [this]
      show UInt8.ofBitVec (v.mem.stack.data.get! i).toBitVec = _
      rw [UInt8.ofBitVec_toBitVec]
      exact getElem!_pos v.mem.stack.data.data i h2
    · rfl
  · have : readExitCode a s.1.1 ≠ 0 := by
      by_cases h7 : code = .syscallAbort
      · exact ho.abort h7
      · rw [ho.exit h7]; cases code <;> first | exact absurd rfl hc | exact absurd rfl h7 | decide
    simp [this, hc]

section
variable {m : Member} (c : Code X64Fits m) (V : Mem) (arch : X64Arch) (cow : Nat → Bool) (pos : Nat)

/-- The placement of the call, and the host behind the image: `TxRunsMem`'s. -/
abbrev x64Place : TxPlacement := txPlacement c.ir.cfg.maxCallDepth (c.enter V).mem cow

abbrev x64Abi : X64Abi := (x64Place c V cow).toX64Abi

abbrev x64Host := memoryHost c.ir.version arch.profile (oracleEnv (x64Abi c V cow)) defaultSyscallHandler_registerSyscalls.memory

theorem x64_wf : TargetIrWf c.ir := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ c.compiled.verified c.compiled.small

theorem x64_place : (x64Place c V cow).Wf c.ir.cfg (c.enter V).mem := txPlacement_wf (x64_wf c).callDepth_lt (c.begins V).mem cow

theorem x64_call : AbiCall arch.profile (x64Abi c V cow) (compileX64 c.ir (planOf c.ir)).code c.ir.version c.ir.cfg (c.enter V)
    (txEntry (x64Place c V cow) (compileX64 c.ir (planOf c.ir)).code (c.enter V)) :=
  txEntry_call (c.begins V).mem (x64_place c V cow) (X64PlannerCover.room_of c.fits)

theorem x64_read {code : ExitCode} {v : VmState} {t : X64Arch.MachineState × HostSide} (hz : v.mem.stack.data.size = (c.enter V).mem.stack.data.size) {sys : SyscallHandler} (h : ObservedMem (x64Abi c V cow) sys code v t) :
    atCleanReturn (x64Abi c V cow) t.1.1 ∧ x64Fetch (x64Abi c V cow) t.1.1 = answer code v := by
  refine ⟨h.1.clean, x64Fetch_read ?_ h⟩
  obtain ⟨f2, f3, -, -⟩ := lifted_stack c.compiled.verified
  rw [hz, (c.begins V).size, f2, f3]
  decide

theorem x64_setting (he : (c.ir.getSlot c.ir.entryPc == .empty) = false) :
    Setting arch (x64Abi c V cow) c.ir (planOf c.ir) (!Version.v0.manualStackFrameBump) (x64Host c V arch cow) :=
  have hA := x64_call c V arch cow
  ⟨(lifted_covered c.compiled.verified c.compiled.small he c.fits), memoryHost_serves _ _ _ _, defaultSyscallHandler_targetWf, hA.wf, hA.room, hA.pre.env.imgFits, (by simp [x64Abi, x64Place, txPlacement_answers_eq_false]), defaultSyscallHandler_targetWf.units⟩

theorem x64_stack : StackOk c.ir.version c.ir.cfg (c.enter V) := by
  have h1 : c.ir.version = .v0 := (verifyProgramWithConfig_raw_operandOk c.compiled.verified).1
  have h2 : c.ir.cfg = .forVersion .v0 := (verifyProgramWithConfig_raw_operandOk c.compiled.verified).2.1
  obtain ⟨f2, f3, -, -⟩ := lifted_stack c.compiled.verified
  exact ((c.begins V).starts (by rw [h2]; exact targetConfigWf_forVersion .v0) (by rw [f2, f3]; decide)).stack (by rw [h1]; rfl)

/-- **The x86-64 image of a path's code on a processor of the model**, called as `TxRunsMem` has it: `cow` says which accounts are copied on a store. -/
noncomputable def x64 : Native c.ir (c.enter V) :=
  if he : (c.ir.getSlot c.ir.entryPc == .empty) = true then
    let host : X64AdequacyBundle.Host ⟨arch, x64Abi c V cow⟩ (compileX64 c.ir (planOf c.ir)) c.ir.version c.ir.cfg defaultSyscallHandler :=
      have hA := x64_call c V arch cow
      ⟨x64Host c V arch cow, memoryHost_serves _ _ _ _, hA.wf, hA.room, hA.pre.env.imgFits, (by simp [x64Abi, x64Place, txPlacement_answers_eq_false])⟩
    { St := X64Arch.MachineState × HostSide
      machine := arch.oracleMachine (x64Host c V arch cow)
      start := ((txEntry (x64Place c V cow) (compileX64 c.ir (planOf c.ir)).code (c.enter V), pos), .of (c.enter V))
      sim := emptySim (lifted_empty c.compiled.verified c.compiled.small he c.fits) host
      every := fun _ => rfl
      started := ⟨(c.begins V).entry.pc, (c.begins V).entry.regsWf, (c.begins V).entry.frames, rfl, x64_call c V arch cow, rfl, (c.begins V).units⟩
      back := fun t => atCleanReturn (x64Abi c V cow) t.1.1
      fetch := fun t => x64Fetch (x64Abi c V cow) t.1.1
      read := fun hz h => x64_read c V cow hz h }
  else
    have X := x64_setting c V arch cow (Bool.eq_false_iff.mpr he)
    { St := X64Arch.MachineState × HostSide
      machine := arch.oracleMachine (x64Host c V arch cow)
      start := ((txEntry (x64Place c V cow) (compileX64 c.ir (planOf c.ir)).code (c.enter V), pos), .of (c.enter V))
      sim := programSim X (ways X)
      every := fun _ => rfl
      started := .start (c.enter V) rfl (c.begins V).entry (c.begins V).units (fun _ => x64_stack c V) rfl (x64_call c V arch cow)
      back := fun t => atCleanReturn (x64Abi c V cow) t.1.1
      fetch := fun t => x64Fetch (x64Abi c V cow) t.1.1
      read := fun hz h => x64_read c V cow hz h }

end

/-- **A window of kept paths on an x86-64 processor.** For transactions of which every one is what its path was certified for (`Ready`), there is an
execution of the host from the first call to the last return, in which every path runs as the image of its code, so that:

* wherever the processor is stopped in it, after `n` steps, at most `K` more bring it to where the simulation has it, at a block's door, in front of a
  slot of a block with the rest of the block's units taken, or behind a call; and from there it is known which transactions are done, what they came
  to and what the host's copies are worth. No copy is written back for that;
* at the end the copies are worth what the transactions leave when each is run in full and committed before the next. -/
theorem window_x64 (arch : X64Arch) (cow : Nat → Bool) (pos : Nat) {js : List (Job X64Fits)} (hj : Ready js) {Q : Nat} (hQ : Within js Q) {B B' : Bank} {rs : List Receipt}
    (hs : serial (js.map (·.tx)) B = some (B', rs)) :
    ∃ (K : Nat) (l : List (Host fun {_} c V => x64 c V arch cow pos)) (q : Spot),
      Execution (HostStep js B fun c V => x64 c V arch cow pos) (.at_ .first :: l) ∧
      ((.at_ .first :: l : List (Host fun {_} c V => x64 c V arch cow pos)).getLast? = some (.at_ q) ∧ q.i = js.length ∧ q.rs = rs ∧ q.o.over B = B') ∧
      ∀ {n z}, iter rest n (.at_ .first :: l) = some z → ∃ k z', k ≤ K ∧ iter rest k z = some z' ∧ ∃ x h t, z' = h :: t ∧ Meet x h ∧
        ∃ d p, d ≤ Q + 2 ∧ iter (midStep js B) d x = some (.at_ p) ∧ ∃ a, iter (serialStep js) a (0, B, []) = some (p.i, p.o.over B, p.rs) := by
  obtain ⟨K, l, q, h1, h2, h3, h4⟩ := window_native (fun c V => x64 c V arch cow pos) hj hQ hs
  exact ⟨K, l, q, h1, ⟨h3, h4⟩, fun hz => stopped_anywhere hj hQ h2 hz⟩

end X64

#trjitt_verify_axioms run_ends
#trjitt_verify_axioms code_ends
#trjitt_verify_axioms result_run
#trjitt_verify_axioms upper
#trjitt_verify_axioms weave
#trjitt_verify_axioms stack_observes
#trjitt_verify_axioms stopped_anywhere
#trjitt_verify_axioms window_native
#trjitt_verify_axioms window_x64

end Trjitt.Decompile.SkewWindow
