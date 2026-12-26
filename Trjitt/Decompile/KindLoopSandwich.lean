-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.SkewSpan
import Trjitt.Decompile.KindDirty
import Trjitt.Decompile.KindBehind

/-!
# A graph before a loop, the loop itself, and a graph behind it

A swap validates its accounts, walks ticks or bins, and settles. Only the walk depends on the data in a way that no graph can write out. A graph that hands over at the loop
(`KindHandover.lean`) leaves the settlement to the program as well, and that is most of the work. Here the program itself runs only from the head of the loop to the place behind it,
and there a second graph goes on:

* `Lims.entry` (`KindCheck.lean`): the second graph begins in the middle of a run, with what it counts on there: values of some registers and of some words of memory. `Midway.holds` is the test that the
  host makes; all else is a variable of the graph (`Midway.rel`).
* `KeptSandwich.run_sound` connects two synthesized sBPF pieces directly via the restored VM state at the cut.
* `runSeg`: the program from one place to another. It may also end on the way: out of units, a fault, or an early return.
* `sandwichSkew`: `pre ▷ (loop ▷ (post ▷ base))`, three uses of `Skew.stitchSkew` with three interfaces. A graph that misses crosses to the program at the place where the graph began, so that no way
  is lost, and one that hands over crosses at its own place.
* `loopSandwich_runFuel_sound`, `loopSandwich_exact`: **whatever comes out is what the program does, and whenever the program ends, something comes out.**
-/

namespace Trjitt.Decompile.Kind
open Sbpf
open Trjitt.SkewSpan
open Trjitt.SkewSpan.KindHandoverStitch (sbpfPhaseStep steps_to_iter steps_halt_to_iter)

/-! ## What every step of the program keeps -/

/-- Eleven registers, units that are not negative, and every region where it was. -/
structure StepKeeps (m₀ : GuestMem) (s : VmState) : Prop where
  size : s.regs.size = 11
  paid : 0 ≤ s.cu.toInt
  lay  : SameLay s.mem m₀

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {C : CallSpec} {m₀ : GuestMem}

theorem step_keeps (hg : P.cfg.enableStackFrameGaps = false) (hS : Obeys sys C) (hA : Apart m₀) (hF : Fits m₀) {s t : VmState} (hs : StepKeeps m₀ s) (h : stepInsn P sys s = .cont t) :
    StepKeeps m₀ t := by
  unfold stepInsn at h
  split at h
  · cases h
  rename_i hc
  have hpos : 0 < s.cu := by
    rw [Int64.lt_iff_toInt_lt]; rw [Int64.le_iff_toInt_le] at hc; omega
  have hcu : 0 ≤ (s.cu - 1).toInt := by
    rw [Kind.cu_pred hpos]; rw [Int64.lt_iff_toInt_lt] at hpos; have : (0 : Int64).toInt = 0 := rfl; omega
  have reg : ∀ (d : Reg) (v : UInt64) (g : VmState), g.regs = s.regs.set! d.toNat v → g.cu = s.cu - 1 → g.mem = s.mem → StepKeeps m₀ g := fun d v g e1 e2 e3 =>
    ⟨by rw [e1, set_size]; exact hs.size, by rw [e2]; exact hcu, by rw [e3]; exact hs.lay⟩
  have still : ∀ g : VmState, g.regs = s.regs → g.cu = s.cu - 1 → g.mem = s.mem → StepKeeps m₀ g := fun g e1 e2 e3 =>
    ⟨by rw [e1]; exact hs.size, by rw [e2]; exact hcu, by rw [e3]; exact hs.lay⟩
  have st : ∀ {w : MemWidth} {a v : UInt64} {m : GuestMem} (g : VmState), s.mem.storeWithCfg P.cfg w a v = some m → g.regs = s.regs → g.cu = s.cu - 1 → g.mem = m → StepKeeps m₀ g := by
    intro w a v m g e e1 e2 e3
    have e : s.mem.store w a v = some m := by unfold GuestMem.storeWithCfg at e; rw [hg] at e; exact e
    exact ⟨by rw [e1]; exact hs.size, by rw [e2]; exact hcu, by rw [e3]; exact (store_lay e).trans hs.lay⟩
  split at h
  · cases h
  split at h
  · cases h
  rename_i i _
  dsimp only at h
  cases i with
  | alu64Imm | alu64Reg | alu32Imm | alu32Reg | ldx =>
    dsimp only at h; split at h
    · cases h
    · cases h; exact reg _ _ _ rfl rfl rfl
  | endian | lddw => cases h; exact reg _ _ _ rfl rfl rfl
  | stx | stImm =>
    dsimp only at h; split at h
    · cases h
    · rename_i e; cases h; exact st _ e rfl rfl rfl
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => cases h; exact still _ rfl rfl rfl
  | callImm =>
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · cases h; exact reg _ _ _ rfl rfl rfl
  | callReg =>
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · cases h; exact reg _ _ _ rfl rfl rfl
  | exit =>
    dsimp only at h; split at h
    · cases h
      exact ⟨by simp only [VmState.setReg, set_size]; exact hs.size, hcu, hs.lay⟩
    · cases h
  | callSyscall x =>
    dsimp only at h
    generalize hs' : ({ s with cu := s.cu - 1, pc := s.pc + (Insn.callSyscall x).slots } : VmState) = s' at h
    have e1 : s'.regs.size = 11 := by subst hs'; exact hs.size
    have e2 : s'.mem = s.mem := by subst hs'; rfl
    have e3 : 0 ≤ s'.cu.toInt := by subst hs'; exact hcu
    have k := (call_alone hS (h := x) e1 e3 (by rw [e2]; exact hA.same hs.lay.symm) (by rw [e2]; exact hF.same hs.lay.symm)).1
    cases e : sys x s' with
    | cont g =>
      rw [e] at h
      simp only [StepOutcome.cont.injEq] at h
      subst h
      obtain ⟨a1, -, -, a4⟩ := k g e
      exact ⟨a1, hS.units _ _ _ e3 e, by rw [e2] at a4; exact a4.lay.trans hs.lay⟩
    | halt c g => rw [e] at h; cases h

theorem steps_keep (hg : P.cfg.enableStackFrameGaps = false) (hS : Obeys sys C) (hA : Apart m₀) (hF : Fits m₀) {k : Nat} {s t : VmState} (h : Steps P sys k s t) (hs : StepKeeps m₀ s) : StepKeeps m₀ t := by
  induction h with
  | nil => exact hs
  | cons h _ ih => exact ih (step_keeps hg hS hA hF hs h)

/-! ## A piece of the program's own run -/

/-- The program from `s` until `stop`, or to its end. `none`: neither came within `n` steps. -/
def runSeg (P : VerifiedProgram) (sys : SyscallHandler) (stop : VmState → Bool) : Nat → VmState → Option (VmState ⊕ (ExitCode × VmState))
  | n, s => if stop s then some (.inl s) else match n with
    | 0 => none
    | n + 1 => match stepInsn P sys s with
      | .cont t => runSeg P sys stop n t
      | .halt c z => some (.inr (c, z))

/-- Where a piece ends. -/
theorem runSeg_at {stop : VmState → Bool} : ∀ {n : Nat} {s q : VmState}, runSeg P sys stop n s = some (.inl q) → stop q = true ∧ ∃ k, k ≤ n ∧ Steps P sys k s q
  | n, s, q, h => by
    unfold runSeg at h
    split at h
    · rename_i hs; cases h; exact ⟨hs, 0, by omega, .nil _⟩
    · split at h
      · cases h
      · split at h
        · rename_i t e
          obtain ⟨h1, k, h2, h3⟩ := runSeg_at h
          exact ⟨h1, k + 1, by omega, .cons e h3⟩
        · cases h

theorem runSeg_halt {stop : VmState → Bool} : ∀ {n : Nat} {s : VmState} {x : ExitCode × VmState}, runSeg P sys stop n s = some (.inr x) →
    ∃ k q, k < n ∧ Steps P sys k s q ∧ stepInsn P sys q = .halt x.1 x.2
  | n, s, x, h => by
    unfold runSeg at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i t e
          obtain ⟨k, q, h1, h2, h3⟩ := runSeg_halt h
          exact ⟨k + 1, q, by omega, .cons e h2, h3⟩
        · rename_i e; cases h; exact ⟨0, s, by omega, .nil _, e⟩

/-- The program ends after `k` steps and one more. -/
def EndsAt (P : VerifiedProgram) (sys : SyscallHandler) (p : VmState) (k : Nat) (c : ExitCode) (z : VmState) : Prop := ∃ q, Steps P sys k p q ∧ stepInsn P sys q = .halt c z

/-- With enough steps a piece of a run that ends does so too. -/
theorem EndsAt.seg {stop : VmState → Bool} : ∀ {k n : Nat} {p : VmState} {c : ExitCode} {z : VmState}, EndsAt P sys p k c z → k < n → (runSeg P sys stop n p).isSome = true
  | k, 0, _, _, _, _, hn => by omega
  | 0, n + 1, p, c, z, ⟨q, h1, h2⟩, _ => by
    cases h1
    unfold runSeg
    split
    · rfl
    · simp only [h2]; rfl
  | k + 1, n + 1, p, c, z, ⟨q, .cons e h1, h2⟩, hn => by
    unfold runSeg
    split
    · rfl
    · simp only [e]; exact EndsAt.seg ⟨q, h1, h2⟩ (by omega)

/-- What is left of a run that ends, behind some steps of it. -/
theorem EndsAt.rest {j : Nat} {p q : VmState} (h : Steps P sys j p q) : ∀ {k : Nat} {c : ExitCode} {z : VmState}, EndsAt P sys p k c z → j ≤ k ∧ EndsAt P sys q (k - j) c z := by
  induction h with
  | nil => exact fun h => ⟨by omega, h⟩
  | @cons i p t q e _ ih =>
    rintro k c z ⟨w, g1, g2⟩
    cases g1 with
    | nil => rw [e] at g2; cases g2
    | @cons i' _ t' _ e' g1 =>
      rw [e] at e'; cases e'
      obtain ⟨a, b⟩ := ih ⟨w, g1, g2⟩
      exact ⟨by omega, by rw [show i' + 1 - (i + 1) = i' - i by omega]; exact b⟩

theorem EndsAt.run {p : VmState} {k : Nat} {c : ExitCode} {z : VmState} : EndsAt P sys p k c z → ∀ e, runFuel P sys (k + 1 + e) p = .halt c z := by
  rintro ⟨q, h1, h2⟩ e
  rw [Nat.add_assoc, h1.run, Nat.add_comm 1 e, runFuel, h2]

/-- Both machines are deterministic. -/
theorem EndsAt.same {p : VmState} {k j : Nat} {c d : ExitCode} {y z : VmState} (h : EndsAt P sys p k c y) (g : EndsAt P sys p j d z) : c = d ∧ y = z := by
  have e1 := h.run j
  have e2 := g.run k
  rw [show j + 1 + k = k + 1 + j by omega, e1] at e2
  cases e2; exact ⟨rfl, rfl⟩

/-- A run of the machine with its end as a state. -/
theorem ends_of_iter : ∀ {n : Nat} {p : VmState} {c : ExitCode} {z : VmState}, iter (sbpfPhaseStep P sys) n (.inl p) = some (.inr (c, z)) → ∃ k, EndsAt P sys p k c z
  | 0, _, _, _, h => by cases h
  | n + 1, p, c, z, h => by
    simp only [iter, sbpfPhaseStep, Option.bind_some] at h
    cases e : stepInsn P sys p with
    | cont t =>
      rw [e] at h
      obtain ⟨k, q, h1, h2⟩ := ends_of_iter h
      exact ⟨k + 1, q, .cons e h1, h2⟩
    | halt d y =>
      rw [e] at h
      cases n with
      | zero => cases h; exact ⟨0, p, .nil _, e⟩
      | succ n => cases h

end

/-! ## What a graph says -/

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {C : CallSpec}

/-- What a graph's result says of the program that is at `p`. -/
def HOutcome.Meets (P : VerifiedProgram) (sys : SyscallHandler) (p : VmState) : HOutcome → Prop
  | .done o => ∃ k z, EndsAt P sys p k .ok z ∧ z.getReg 0 = o.r0 ∧ z.cu.toUInt64 = o.units ∧ z.returnData = o.returnData ∧ z.returnProgramId = o.returnProgramId ∧ SameAccounts z.mem o.mem
  | .handover hs => ∃ k q, Steps P sys k p q ∧ hs.pc < P.numSlots ∧ MatchesHandover q hs

/-- **What a graph with handover is worth**, whether it begins where the program does or in the middle of a run (`BeginsAt`). -/
theorem FollowsH.meets (hS : Obeys sys C) {G : HGraph} {A : Array KSt} {F : Nat} (hG : FollowsH P L C G A F) {p : VmState} (hp : BeginsAt P L p) (hcu : 0 ≤ p.cu.toInt) {f n : Nat} (hf : f * F < 2 ^ 62)
    {out : HOutcome} (h : hrun P.version sys G f n 0 (startVals L p) p.mem p.returnData p.returnProgramId = some out) (ho : out.unitsOk) : out.Meets P sys p := by
  obtain ⟨σ, hσ, h0⟩ := hG.start
  have e := entails_sound (hG.wf 0 σ hσ).1 h0 (begins_rel hp)
  rw [startArgs_ev hp] at e
  have r := hrun_sound hG.gaps hS hf hG.wf hG.nodes ho n 0 _ _ p σ h hσ e hcu
  cases out with
  | done o =>
    obtain ⟨q', z, ⟨k, s1⟩, s2, s3, s4, s5, s6, s7, s8⟩ := r
    exact ⟨k, z, ⟨q', s1, s2⟩, s3, s4, s5, s6, accounts_same s7 s8⟩
  | handover hs =>
    obtain ⟨q', ⟨k, s1⟩, s2, s3⟩ := r
    exact ⟨k, q', s1, s2, s3⟩

end

/-! ## The image that stops -/

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {b : Nat}

theorem stopAt_insn {i : Nat} (h : i ≠ b) : (stopAt P b).insns[i]! = P.insns[i]! := getElem_bang_set_bang_ne _ _ _ _ (fun e => h e.symm)

theorem stopAt_none (hb : (P.insns[b]!).isSome = true) (i : Nat) : ((stopAt P b).insns[i]!).isNone = (P.insns[i]!).isNone := by
  by_cases h : i = b
  · subst h
    have hlt : i < P.insns.size := by
      by_cases hlt : i < P.insns.size
      · exact hlt
      · rw [getElem!_neg P.insns i hlt] at hb; cases hb
    have e : (stopAt P i).insns[i]! = some (.callSyscall STOP) := by simp [stopAt, hlt]
    rw [e]
    cases hi : P.insns[i]! with
    | none => rw [hi] at hb; cases hb
    | some _ => rfl
  · rw [stopAt_insn h]

/-- Everywhere else a step is the program's. -/
theorem stopAt_step (hb : (P.insns[b]!).isSome = true) {s : VmState} (h : s.pc ≠ b) : stepInsn (stopAt P b) sys s = stepInsn P sys s := by
  unfold stepInsn
  rw [stopAt_insn h]
  simp only [stopAt_none hb]
  rfl

/-- **Until it comes to `b` it does what the program does**: it gets there in the same state, or ends in the same way. -/
theorem stopAt_seg (hb : (P.insns[b]!).isSome = true) : ∀ (n : Nat) (s : VmState),
    runSeg (stopAt P b) sys (fun q => decide (q.pc = b)) n s = runSeg P sys (fun q => decide (q.pc = b)) n s
  | n, s => by
    unfold runSeg
    by_cases h : s.pc = b
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
      cases n with
      | zero => rfl
      | succ n =>
        dsimp only
        rw [stopAt_step hb h]
        split
        · exact stopAt_seg hb n _
        · rfl

end

/-! ## The state that a graph hands over -/

/-- A system call that goes on leaves the report of the last fault as it was. A graph does not say what is in it. -/
def FaultsKept (sys : SyscallHandler) : Prop := ∀ h s t, sys h s = .cont t → t.faultVaddr = s.faultVaddr ∧ t.faultLen = s.faultLen ∧ t.faultKind = s.faultKind

/-- What a graph hands over, as a state of the program: the run was at `p`. -/
def HandoverState.vm (hs : HandoverState) (p : VmState) : VmState :=
  { p with regs := hs.regs, pc := hs.pc, cu := hs.units.toInt64, frames := #[], mem := hs.mem, returnData := hs.returnData, returnProgramId := hs.returnProgramId }

section
variable {P : VerifiedProgram} {sys : SyscallHandler}

theorem step_faults (hK : FaultsKept sys) {s t : VmState} (h : stepInsn P sys s = .cont t) : t.faultVaddr = s.faultVaddr ∧ t.faultLen = s.faultLen ∧ t.faultKind = s.faultKind := by
  unfold stepInsn at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i i _
  dsimp only at h
  cases i with
  | callSyscall x =>
    dsimp only at h
    split at h
    · rename_i g e
      simp only [StepOutcome.cont.injEq] at h
      subst h
      exact hK x { s with cu := s.cu - 1, pc := s.pc + (Insn.callSyscall x).slots } _ e
    · cases h
  | _ =>
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp only [StepOutcome.cont.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩)

theorem steps_faults (hK : FaultsKept sys) {k : Nat} {s t : VmState} (h : Steps P sys k s t) : t.faultVaddr = s.faultVaddr ∧ t.faultLen = s.faultLen ∧ t.faultKind = s.faultKind := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨a, b, c⟩ := step_faults hK h
    exact ⟨ih.1.trans a, ih.2.1.trans b, ih.2.2.trans c⟩

/-- **It is the state that the program would be in.** -/
theorem handover_vm (hK : FaultsKept sys) {k : Nat} {p q : VmState} {hs : HandoverState} (h : Steps P sys k p q) (hm : MatchesHandover q hs) : q = hs.vm p := by
  obtain ⟨a, b, c⟩ := steps_faults hK h
  cases q
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm
  dsimp only at *
  subst h1 h2 h3 h4 h5 h6 h7 a b c
  rfl

end

/-! ## Running it -/

/-- Two graphs with a loop between them. `f`, `n`: how long a graph may run between two system calls, and how many it may make. -/
structure Sandwich where
  pre : HGraph
  entry : Midway
  post : HGraph
  f : Nat
  n : Nat

/-- How a run ended: in a graph, or as a run of the program itself. -/
inductive SandwichOut where
  | graph (o : Outcome)
  | vm (c : ExitCode) (z : VmState)

/-- What it says of the program: it ends like this. A graph does not say what is left on the stack and the heap; nobody reads that. -/
def SandwichOut.Is : SandwichOut → ExitCode → VmState → Prop
  | .graph o, c, z => c = .ok ∧ z.getReg 0 = o.r0 ∧ z.cu.toUInt64 = o.units ∧ z.returnData = o.returnData ∧ z.returnProgramId = o.returnProgramId ∧ SameAccounts z.mem o.mem
  | .vm c' z', c, z => c = c' ∧ z = z'

/-- A graph that ran out of units has not answered: where the program stops then is for the program to say. -/
def HOutcome.paid : HOutcome → Bool
  | .done o => decide (o.units.toNat < 2 ^ 63)
  | .handover _ => true

theorem HOutcome.paid_ok {o : HOutcome} (h : o.paid = true) : o.unitsOk := by
  cases o with
  | done o => exact (of_decide_eq_true h : o.units.toNat < 2 ^ 63)
  | handover => trivial

namespace Sandwich
section
variable (S : Sandwich) (P : VerifiedProgram) (sys : SyscallHandler)

def preRun (p : VmState) : Option HOutcome := (hrun P.version sys S.pre S.f S.n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem p.returnData p.returnProgramId).filter HOutcome.paid
def postRun (q : VmState) : Option HOutcome := (hrun P.version sys S.post S.f S.n 0 (Midway.vals q) q.mem q.returnData q.returnProgramId).filter HOutcome.paid

/-- Behind the loop, with no caller waiting. -/
def stop (q : VmState) : Bool := decide (q.pc = S.entry.pc) && q.frames.isEmpty

/-- The program from here to its end. -/
def rest (fuel : Nat) (q : VmState) : Option SandwichOut := match runSeg P sys (fun _ => false) fuel q with
  | some (.inr (c, z)) => some (.vm c z)
  | _ => none

/-- Behind the loop: the second graph, and the program where the graph has nothing to say or hands over. -/
def behind (fuel : Nat) (q : VmState) : Option SandwichOut :=
  if S.entry.holds q then match S.postRun P sys q with
    | some (.done o) => some (.graph o)
    | some (.handover hs) => rest P sys fuel (hs.vm q)
    | none => rest P sys fuel q
  else rest P sys fuel q

/-- The loop, which may also end the run. -/
def loop (fuel : Nat) (q : VmState) : Option SandwichOut := match runSeg P sys S.stop fuel q with
  | some (.inl q') => S.behind P sys fuel q'
  | some (.inr (c, z)) => some (.vm c z)
  | none => none

/-- **All of it.** `none`: `fuel` steps were not enough for one of the pieces that the program runs itself. -/
def run (fuel : Nat) (p : VmState) : Option SandwichOut := match S.preRun P sys p with
  | some (.done o) => some (.graph o)
  | some (.handover hs) => S.loop P sys fuel (hs.vm p)
  | none => rest P sys fuel p

end

/-- What the parts have to be: graphs that follow the program, one from its entry and one from behind the loop. Weaving gives nothing else (`knitH_follows`): the second one is woven with `Lims.entry`. -/
structure Parts (S : Sandwich) (P : VerifiedProgram) (L : Lims) (C : CallSpec) : Prop where
  pre : ∃ A F, FollowsH P L C S.pre A F ∧ S.f * F < 2 ^ 62
  post : ∃ A F, FollowsH P { L with entry := some S.entry, facts := [] } C S.post A F ∧ S.f * F < 2 ^ 62

end Sandwich

/-! ## Four implementations and the seams between them -/

/-- A graph as a machine that takes one step: from where it starts to what it says. -/
inductive GraphAt where
  | start (p : VmState)
  | said (p : VmState) (o : HOutcome)

inductive GraphRun (M : VmState → Option HOutcome) : GraphAt → GraphAt → Type
  | stay (x : GraphAt) : GraphRun M x x
  | say (p : VmState) (o : HOutcome) : M p = some o → GraphRun M (.start p) (.said p o)

namespace GraphRun
variable {M : VmState → Option HOutcome}

def seq : ∀ {x y z : GraphAt}, GraphRun M x y → GraphRun M y z → GraphRun M x z
  | _, _, _, .stay _, g => g
  | _, _, _, .say p o h, .stay _ => .say p o h

theorem seq_stay {x y : GraphAt} (g : GraphRun M x y) : g.seq (.stay y) = g := by cases g <;> rfl
theorem assoc {w x y z : GraphAt} (a : GraphRun M w x) (b : GraphRun M x y) (c : GraphRun M y z) : (a.seq b).seq c = a.seq (b.seq c) := by cases a <;> cases b <;> cases c <;> rfl
end GraphRun

abbrev graphComp (M : VmState → Option HOutcome) : Comp where
  State := GraphAt
  Run := GraphRun M
  stay := .stay
  seq := GraphRun.seq
  stay_seq _ := rfl
  seq_stay := GraphRun.seq_stay
  assoc := GraphRun.assoc

/-- A place of a graph with the program's state that belongs to it. -/
inductive GraphPt (P : VerifiedProgram) (E : VmState → Prop) where
  | start (p : VmState) (h : E p)
  | done (p z : VmState) (o : Outcome) (h : (SandwichOut.graph o).Is .ok z)
  | over (p q : VmState) (hs : HandoverState) (h : hs.pc < P.numSlots ∧ MatchesHandover q hs)

section
variable (P : VerifiedProgram) (sys : SyscallHandler)

def GraphPt.up {P : VerifiedProgram} {E : VmState → Prop} : GraphPt P E → VmState ⊕ (ExitCode × VmState)
  | .start p _ => .inl p
  | .done _ z _ _ => .inr (.ok, z)
  | .over _ q _ _ => .inl q

def GraphPt.down {P : VerifiedProgram} {E : VmState → Prop} : GraphPt P E → GraphAt
  | .start p _ => .start p
  | .done p _ o _ => .said p (.done o)
  | .over p _ hs _ => .said p (.handover hs)

/-- The program's own steps. -/
abbrev progComp : Comp := runs (sbpfPhaseStep P sys)

/-- **A graph implements the program**, from the places `E`. It can be asked when it has said something, and only then. -/
abbrev graphSkew (M : VmState → Option HOutcome) (E : VmState → Prop) : Skew (progComp P sys) (graphComp M) where
  B :=
    { State := GraphPt P E
      Run := fun x y => (progComp P sys).Run x.up y.up × GraphRun M x.down y.down
      stay := fun _ => ((progComp P sys).stay _, .stay _)
      seq := fun a b => ((progComp P sys).seq a.1 b.1, a.2.seq b.2)
      stay_seq := fun a => Prod.ext ((progComp P sys).stay_seq a.1) rfl
      seq_stay := fun a => Prod.ext ((progComp P sys).seq_stay a.1) (GraphRun.seq_stay a.2)
      assoc := fun a b c => Prod.ext ((progComp P sys).assoc a.1 b.1 c.1) (GraphRun.assoc a.2 b.2 c.2) }
  up := ⟨GraphPt.up, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨GraphPt.down, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := { p : VmState // E p }
  ObservePt := { x : GraphPt P E // match x with | .start .. => False | .done .. | .over .. => True }
  realizeAt r := .start r.1 r.2
  observeAt o := o.1

/-- The program implements itself, from everywhere, and can be asked everywhere. -/
abbrev progSkew : Skew (progComp P sys) (progComp P sys) where
  B := progComp P sys
  up := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := VmState
  ObservePt := VmState ⊕ (ExitCode × VmState)
  realizeAt := .inl
  observeAt := id

/-- Places where a graph hands over. -/
abbrev OverPt := { x : VmState × VmState × HandoverState // x.2.2.pc < P.numSlots ∧ MatchesHandover x.2.1 x.2.2 }

/-- Behind the second graph: the program goes on where the graph handed over. -/
abbrev postSeam (M : VmState → Option HOutcome) (E : VmState → Prop) : Handover (graphSkew P sys M E) (progSkew P sys) where
  Cross := OverPt P
  src c := ⟨.over c.1.1 c.1.2.1 c.1.2.2 c.2, trivial⟩
  dst c := c.1.2.1
  bridge c := (progComp P sys).stay (.inl c.1.2.1)

/-- `post ▷ base` -/
abbrev postSkew (M : VmState → Option HOutcome) (E : VmState → Prop) : Skew (progComp P sys) (postSeam P sys M E).concrete :=
  Skew.stitchSkew (graphSkew P sys M E) (progSkew P sys) (postSeam P sys M E)

/-- Behind the loop: into the second graph where its test holds and it answers, and else into the program. -/
abbrev loopSeam (M : VmState → Option HOutcome) (E : VmState → Prop) : Handover (progSkew P sys) (postSkew P sys M E) where
  Cross := { q : VmState // E q } ⊕ VmState
  src | .inl q => .inl q.1 | .inr q => .inl q
  dst | .inl q => .inl q | .inr q => .inr q
  bridge | .inl q => (progComp P sys).stay (.inl q.1) | .inr q => (progComp P sys).stay (.inl q)

/-- `loop ▷ (post ▷ base)` -/
abbrev loopSkew (M : VmState → Option HOutcome) (E : VmState → Prop) : Skew (progComp P sys) (loopSeam P sys M E).concrete :=
  Skew.stitchSkew (progSkew P sys) (postSkew P sys M E) (loopSeam P sys M E)

/-- Before the loop: the program goes on where the first graph handed over. -/
abbrev preSeam (M₁ : VmState → Option HOutcome) (E₁ : VmState → Prop) (M : VmState → Option HOutcome) (E : VmState → Prop) :
    Handover (graphSkew P sys M₁ E₁) (loopSkew P sys M E) where
  Cross := OverPt P
  src c := ⟨.over c.1.1 c.1.2.1 c.1.2.2 c.2, trivial⟩
  dst c := .inl c.1.2.1
  bridge c := (progComp P sys).stay (.inl c.1.2.1)

/-- **`pre ▷ (loop ▷ (post ▷ base))`.** -/
abbrev sandwichSkew (M₁ : VmState → Option HOutcome) (E₁ : VmState → Prop) (M : VmState → Option HOutcome) (E : VmState → Prop) :
    Skew (progComp P sys) (preSeam P sys M₁ E₁ M E).concrete :=
  Skew.stitchSkew (graphSkew P sys M₁ E₁) (loopSkew P sys M E) (preSeam P sys M₁ E₁ M E)

end

/-! ## A run as a run of the bridge -/

section
variable {P : VerifiedProgram} {sys : SyscallHandler}

/-- From `x` the bridge goes to a place where it can be asked: the implementation shows `out` there (`Q`), and the program has ended as `out` says. -/
def Tells {D : Comp} (I : Skew (progComp P sys) D) (Q : D.State → SandwichOut → Prop) (x : I.B.State) (out : SandwichOut) : Prop :=
  ∃ (o : I.ObservePt) (_ : I.B.Run x (I.observeAt o)) (c : ExitCode) (z : VmState), I.up.at_ (I.observeAt o) = .inr (c, z) ∧ out.Is c z ∧ Q (I.down.at_ (I.observeAt o)) out

section
variable {D₁ D₂ : Comp} {F : Skew (progComp P sys) D₁} {G : Skew (progComp P sys) D₂} {H : Handover F G} {Q₁ : D₁.State → SandwichOut → Prop} {Q₂ : D₂.State → SandwichOut → Prop}

theorem Tells.left {x : F.B.State} {out : SandwichOut} : Tells F Q₁ x out → Tells (Skew.stitchSkew F G H) (Sum.elim Q₁ Q₂) (.inl x) out :=
  fun ⟨o, g, c, z, h1, h2, h3⟩ => ⟨.inl o, g, c, z, h1, h2, h3⟩

theorem Tells.right {y : G.B.State} {out : SandwichOut} : Tells G Q₂ y out → Tells (Skew.stitchSkew F G H) (Sum.elim Q₁ Q₂) (.inr y) out :=
  fun ⟨o, g, c, z, h1, h2, h3⟩ => ⟨.inr o, g, c, z, h1, h2, h3⟩

/-- Over the seam. -/
theorem Tells.cross {x : F.B.State} {out : SandwichOut} (c : H.Cross) (f : F.B.Run x (F.observeAt (H.src c))) :
    Tells G Q₂ (G.realizeAt (H.dst c)) out → Tells (Skew.stitchSkew F G H) (Sum.elim Q₁ Q₂) (.inl x) out :=
  fun ⟨o, g, d, z, h1, h2, h3⟩ => ⟨.inr o, CrossRun.mk c f g, d, z, h1, h2, h3⟩

end

/-- **What the bridge says is so**: its upper leg is a run of the program. -/
theorem Tells.ends {D : Comp} {I : Skew (progComp P sys) D} {Q : D.State → SandwichOut → Prop} {x : I.B.State} {out : SandwichOut} (h : Tells I Q x out) {p : VmState} (hp : I.up.at_ x = .inl p) :
    ∃ k c z, EndsAt P sys p k c z ∧ out.Is c z := by
  obtain ⟨o, g, c, z, h1, h2, -⟩ := h
  obtain ⟨n, r⟩ := I.up.run g
  rw [hp, h1] at r
  obtain ⟨k, hk⟩ := ends_of_iter r
  exact ⟨k, c, z, hk, h2⟩

/-- What each implementation shows. -/
def graphShows : GraphAt → SandwichOut → Prop
  | .said _ (.done o), out => out = .graph o
  | _, _ => False
def progShows : VmState ⊕ (ExitCode × VmState) → SandwichOut → Prop
  | .inr x, out => out = .vm x.1 x.2
  | _, _ => False

theorem prog_tells {q : VmState} {fuel : Nat} {out : SandwichOut} (h : Sandwich.rest P sys fuel q = some out) : Tells (progSkew P sys) progShows (.inl q) out := by
  unfold Sandwich.rest at h
  split at h
  · rename_i c z e
    cases h
    obtain ⟨k, w, -, h1, h2⟩ := runSeg_halt e
    exact ⟨.inr (c, z), ⟨k + 1, steps_halt_to_iter h1 h2⟩, c, z, rfl, ⟨rfl, rfl⟩, rfl⟩
  · cases h

theorem graph_tells {M : VmState → Option HOutcome} {E : VmState → Prop} {p : VmState} {o : Outcome} (hp : E p) (hM : M p = some (.done o)) (hr : (HOutcome.done o).Meets P sys p) :
    Tells (graphSkew P sys M E) graphShows (.start p hp) (.graph o) := by
  obtain ⟨k, z, ⟨q, h1, h2⟩, h⟩ := hr
  have hz : (SandwichOut.graph o).Is .ok z := ⟨rfl, h⟩
  exact ⟨⟨.done p z o hz, trivial⟩, (⟨k + 1, steps_halt_to_iter h1 h2⟩, .say p _ hM), .ok, z, rfl, hz, rfl⟩

/-- A run of a graph to the place where it hands over. -/
def overRun {M : VmState → Option HOutcome} {E : VmState → Prop} {p q : VmState} {hs : HandoverState} (hp : E p) (hM : M p = some (.handover hs)) (hq : hs.pc < P.numSlots ∧ MatchesHandover q hs) {k : Nat}
    (h : Steps P sys k p q) : (graphSkew P sys M E).B.Run (.start p hp) (.over p q hs hq) := (⟨k, steps_to_iter h⟩, .say p _ hM)

end

/-! ## The theorem -/

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {C : CallSpec} {S : Sandwich}

/-- Where the first graph may begin, and where the second one. -/
def Sandwich.AtStart (P : VerifiedProgram) (L : Lims) (p : VmState) : Prop := Starts P L p ∧ 0 ≤ p.cu.toInt
def Sandwich.AtEntry (L : Lims) (S : Sandwich) (q : VmState) : Prop := S.entry.holds q = true ∧ q.regs.size = 11 ∧ World L q.mem ∧ 0 ≤ q.cu.toInt

/-- The whole implementation, for this sandwich. -/
abbrev Sandwich.skew (S : Sandwich) (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) :=
  sandwichSkew P sys (S.preRun P sys) (Sandwich.AtStart P L) (S.postRun P sys) (S.AtEntry L)

/-- What it shows, piece by piece. -/
abbrev sandwichShows : GraphAt ⊕ ((VmState ⊕ (ExitCode × VmState)) ⊕ (GraphAt ⊕ (VmState ⊕ (ExitCode × VmState)))) → SandwichOut → Prop :=
  Sum.elim graphShows (Sum.elim progShows (Sum.elim graphShows progShows))

/-- Where a graph begins says nothing of the memory. Facts are left out: the loop may have changed them. -/
theorem World.entry {m : GuestMem} {e : Option Midway} (h : World L m) : World { L with entry := e, facts := [] } m :=
  ⟨h.apart, h.fits, h.stack, h.heap, h.image, fun _ _ h => (nomatch h), h.solid⟩

theorem Sandwich.pre_meets (hS : Obeys sys C) (hF : S.Parts P L C) {p : VmState} (hp : AtStart P L p) {o : HOutcome} (h : S.preRun P sys p = some o) : o.Meets P sys p := by
  obtain ⟨A, F, h1, h2⟩ := hF.pre
  unfold preRun at h
  rw [Option.filter_eq_some_iff] at h
  exact h1.meets hS hp.1.begins hp.2 h2 (by rw [hp.1.vals]; exact h.1) (HOutcome.paid_ok h.2)

theorem Sandwich.post_meets (hS : Obeys sys C) (hF : S.Parts P L C) {q : VmState} (hq : S.AtEntry L q) {o : HOutcome} (h : S.postRun P sys q = some o) : o.Meets P sys q := by
  obtain ⟨A, F, h1, h2⟩ := hF.post
  unfold postRun at h
  rw [Option.filter_eq_some_iff] at h
  exact h1.meets hS (show BeginsAt P { L with entry := some S.entry, facts := [] } q from ⟨hq.1, hq.2.1, World.entry hq.2.2.1, fun _ h => (nomatch h)⟩) hq.2.2.2 h2 h.1 (HOutcome.paid_ok h.2)

/-- What the program keeps on its way from the start. -/
theorem Sandwich.kept (hS : Obeys sys C) (hF : S.Parts P L C) {p q : VmState} (hp : AtStart P L p) {k : Nat} (h : Steps P sys k p q) : q.regs.size = 11 ∧ World L q.mem ∧ 0 ≤ q.cu.toInt := by
  obtain ⟨A, F, h1, -⟩ := hF.pre
  have := steps_keep h1.gaps hS hp.1.world.apart hp.1.world.fits h ⟨hp.1.size, hp.2, .refl _⟩
  exact ⟨this.size, hp.1.world.same this.lay, this.paid⟩

/-- Behind the loop. -/
theorem Sandwich.behind_tells (hS : Obeys sys C) (hK : FaultsKept sys) (hF : S.Parts P L C) {q : VmState} (hz : q.regs.size = 11 ∧ World L q.mem ∧ 0 ≤ q.cu.toInt) {x : VmState} {k : Nat} (hx : Steps P sys k x q)
    {fuel : Nat} {out : SandwichOut} (h : S.behind P sys fuel q = some out) :
    Tells (loopSkew P sys (S.postRun P sys) (S.AtEntry L)) (Sum.elim progShows (Sum.elim graphShows progShows)) (.inl (.inl x)) out := by
  have over : Tells (postSkew P sys (S.postRun P sys) (S.AtEntry L)) (Sum.elim graphShows progShows) (.inr (.inl q)) out →
      Tells (loopSkew P sys (S.postRun P sys) (S.AtEntry L)) (Sum.elim progShows (Sum.elim graphShows progShows)) (.inl (.inl x)) out :=
    Tells.cross (H := loopSeam P sys (S.postRun P sys) (S.AtEntry L)) (.inr q) ⟨k, steps_to_iter hx⟩
  unfold behind at h
  split at h
  · rename_i hh
    have hq : S.AtEntry L q := ⟨hh, hz⟩
    have into : Tells (postSkew P sys (S.postRun P sys) (S.AtEntry L)) (Sum.elim graphShows progShows) (.inl (.start q hq)) out →
        Tells (loopSkew P sys (S.postRun P sys) (S.AtEntry L)) (Sum.elim progShows (Sum.elim graphShows progShows)) (.inl (.inl x)) out :=
      Tells.cross (H := loopSeam P sys (S.postRun P sys) (S.AtEntry L)) (.inl ⟨q, hq⟩) ⟨k, steps_to_iter hx⟩
    split at h
    · rename_i o e
      cases h
      exact into (Tells.left (graph_tells hq e (post_meets hS hF hq e)))
    · rename_i hs e
      obtain ⟨j, w, h1, h2⟩ := post_meets hS hF hq e
      refine into (Tells.cross (H := postSeam P sys (S.postRun P sys) (S.AtEntry L)) ⟨(q, w, hs), h2⟩ (overRun hq e h2 h1) ?_)
      rw [← handover_vm hK h1 h2.2] at h
      exact prog_tells h
    · exact over (Tells.right (prog_tells h))
  · exact over (Tells.right (prog_tells h))

/-- **Every run is a run of the bridge**: what comes out is shown by one of the four implementations, at a place that belongs to the end of the program's own run. -/
theorem loopSandwich_tells (hS : Obeys sys C) (hK : FaultsKept sys) (hF : S.Parts P L C) {p : VmState} (hp : Sandwich.AtStart P L p) {fuel : Nat} {out : SandwichOut} (h : S.run P sys fuel p = some out) :
    ∃ r : (S.skew P sys L).RealizePt, (S.skew P sys L).up.at_ ((S.skew P sys L).realizeAt r) = .inl p ∧ Tells (S.skew P sys L) sandwichShows ((S.skew P sys L).realizeAt r) out := by
  unfold Sandwich.run at h
  split at h
  · rename_i o e
    cases h
    exact ⟨.inl ⟨p, hp⟩, rfl, Tells.left (graph_tells hp e (Sandwich.pre_meets hS hF hp e))⟩
  · rename_i hs e
    obtain ⟨j, w, h1, h2⟩ := Sandwich.pre_meets hS hF hp e
    refine ⟨.inl ⟨p, hp⟩, rfl, Tells.cross (H := preSeam P sys (S.preRun P sys) (Sandwich.AtStart P L) (S.postRun P sys) (S.AtEntry L)) ⟨(p, w, hs), h2⟩ (overRun hp e h2 h1) ?_⟩
    rw [← handover_vm hK h1 h2.2] at h
    unfold Sandwich.loop at h
    split at h
    · rename_i q e
      obtain ⟨-, k, -, h3⟩ := runSeg_at e
      exact Sandwich.behind_tells hS hK hF (Sandwich.kept hS hF hp (h1.trans h3)) h3 h
    · rename_i c z e
      cases h
      obtain ⟨k, q, -, h3, h4⟩ := runSeg_halt e
      exact Tells.left ⟨.inr (c, z), ⟨k + 1, steps_halt_to_iter h3 h4⟩, c, z, rfl, ⟨rfl, rfl⟩, rfl⟩
    · cases h
  · exact ⟨.inr (.inr (.inr p)), rfl, Tells.right (Tells.right (Tells.right (prog_tells h)))⟩

/-- **What comes out is what the program does.** From any start, with any handler that keeps the promises: the program ends, with the same exit code, value, units, return data and accounts; and where a
piece of the program itself was the last to run, in the very same state. -/
theorem loopSandwich_runFuel_sound (hS : Obeys sys C) (hK : FaultsKept sys) (hF : S.Parts P L C) {p : VmState} (hp : Starts P L p) (hcu : 0 ≤ p.cu.toInt) {fuel : Nat} {out : SandwichOut}
    (h : S.run P sys fuel p = some out) : ∃ k c z, (∀ e, runFuel P sys (k + e) p = .halt c z) ∧ out.Is c z := by
  obtain ⟨r, h1, h2⟩ := loopSandwich_tells hS hK hF ⟨hp, hcu⟩ h
  obtain ⟨k, c, z, h3, h4⟩ := h2.ends h1
  exact ⟨k + 1, c, z, h3.run, h4⟩

theorem Sandwich.rest_some {q : VmState} {k fuel : Nat} {c : ExitCode} {z : VmState} (h : EndsAt P sys q k c z) (hf : k < fuel) : (rest P sys fuel q).isSome = true := by
  unfold rest
  have := h.seg (stop := fun _ => false) hf
  cases e : runSeg P sys (fun _ => false) fuel q with
  | none => rw [e] at this; cases this
  | some x =>
    cases x with
    | inl w => exact absurd (runSeg_at e).1 (by decide)
    | inr x => rfl

/-- **Whenever the program ends, something comes out**, with no more fuel than the program needs. -/
theorem loopSandwich_total (hS : Obeys sys C) (hK : FaultsKept sys) (hF : S.Parts P L C) {p : VmState} (hp : Starts P L p) (hcu : 0 ≤ p.cu.toInt) {k fuel : Nat} {c : ExitCode} {z : VmState}
    (h : EndsAt P sys p k c z) (hf : k < fuel) : (S.run P sys fuel p).isSome = true := by
  have hp : Sandwich.AtStart P L p := ⟨hp, hcu⟩
  unfold Sandwich.run
  split
  · rfl
  · rename_i hs e
    obtain ⟨j, w, h1, h2⟩ := Sandwich.pre_meets hS hF hp e
    rw [← handover_vm hK h1 h2.2]
    obtain ⟨a, b⟩ := EndsAt.rest h1 h
    unfold Sandwich.loop
    have := b.seg (stop := S.stop) (n := fuel) (by omega)
    split
    · rename_i q e'
      obtain ⟨-, i, -, h3⟩ := runSeg_at e'
      obtain ⟨a', b'⟩ := EndsAt.rest h3 b
      have hq := Sandwich.kept hS hF hp (h1.trans h3)
      unfold Sandwich.behind
      split
      · rename_i hh
        split
        · rfl
        · rename_i hs' e2
          obtain ⟨j', w', g1, g2⟩ := Sandwich.post_meets hS hF ⟨hh, hq⟩ e2
          rw [← handover_vm hK g1 g2.2]
          exact Sandwich.rest_some (EndsAt.rest g1 b').2 (by omega)
        · exact Sandwich.rest_some b' (by omega)
      · exact Sandwich.rest_some b' (by omega)
    · rfl
    · rename_i e'; rw [e'] at this; cases this
  · exact Sandwich.rest_some h hf

/-- **The two agree on every run that ends.** -/
theorem loopSandwich_exact (hS : Obeys sys C) (hK : FaultsKept sys) (hF : S.Parts P L C) {p : VmState} (hp : Starts P L p) (hcu : 0 ≤ p.cu.toInt) {k fuel : Nat} {c : ExitCode} {z : VmState}
    (h : EndsAt P sys p k c z) (hf : k < fuel) : ∃ out, S.run P sys fuel p = some out ∧ out.Is c z := by
  obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp (loopSandwich_total hS hK hF hp hcu h hf)
  obtain ⟨r, h1, h2⟩ := loopSandwich_tells hS hK hF ⟨hp, hcu⟩ ho
  obtain ⟨j, d, y, h3, h4⟩ := h2.ends h1
  obtain ⟨rfl, rfl⟩ := h.same h3
  exact ⟨out, ho, h4⟩

end

/-! ## A direct handover from synthesized sBPF

The graph path hands us an `HandoverState`. A lowered prefix instead leaves
a sentinel, a register spill and the units word. Recover the VM from those
words before clearing the scratch area. The host keeps the old fault report. -/

def HandoverCut.scratch (cut : HandoverCut) (Y : Lay) : List (Nat × Nat) :=
  (Y.jnl.toNat, Y.jEnd) :: (cut.hoBase.toNat, cut.hoBase.toNat + cut.bytes) :: Y.own

private def HandoverCut.slot (cut : HandoverCut) (z : VmState) (i : Nat) : UInt64 :=
  (z.mem.load .b8 (cut.hoBase + (8 * i).toUInt64)).getD 0

/-- The spill lists callers innermost first. The VM keeps the innermost last. -/
def HandoverCut.resume (cut : HandoverCut) (Y : Lay) (p z : VmState) : VmState :=
  let word := cut.slot z
  let frames := cut.frames.mapIdx fun k (ret, fp) =>
    let i := 11 + 4 * k
    CallFrame.mk (word i) (word (i + 1)) (word (i + 2)) (word (i + 3)) fp ret
  { p with
    regs := Array.ofFn (n := 11) (fun i => word i.val), pc := cut.pc,
    cu := ((z.mem.load .b8 Y.units).getD 0).toInt64, frames := frames.reverse.toArray,
    mem := blankMem (cut.scratch Y) z.mem, returnData := z.returnData, returnProgramId := z.returnProgramId }

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {cut : HandoverCut}
  {Y : Lay} {p y z : VmState}

theorem HandoverCodeEnd.resume_eq (h : HandoverCodeEnd L Y cut y z)
    (hY : Y.wf L = true) (ha : Y.aboveCut L cut = true) (hc : cut.stackOk L = true)
    (hw : World L z.mem) (hf : FaultsKept sys) {k : Nat} (steps : Steps P sys k p y)
    (pc : y.pc = cut.pc) : cut.resume Y p z = y := by
  have hs : (cut.scratch Y).all (fun r => decide (0x200000000 ≤ r.1 ∧ r.2 ≤ 0x200000000 + L.stack)) = true := by
    simp only [Lay.wf, Bool.and_eq_true] at hY
    simp only [Lay.aboveCut, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [HandoverCut.stackOk, decide_eq_true_eq] at hc
    simp only [HandoverCut.scratch, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, ha.1.2⟩, ⟨hc.1, hc.2.1⟩, hY.1.1.1.1⟩
  have hm : y.mem = blankMem (cut.scratch Y) z.mem :=
    memRel_empty_eq ((veil_rel hw hs h.mem (fun _ hx => hx) h.zeroScratch).mono fun _ hf => hf.elim)
  have hr : (Array.ofFn (n := 11) fun i => cut.slot z i.val) = y.regs := by
    apply Array.ext
    · simp [h.psz]
    · intro i hi hi'
      simp only [Array.getElem_ofFn, HandoverCut.slot, h.regs i (by simpa using hi),
        Option.getD_some, getElem!_pos y.regs i hi']
  have hfr : (cut.frames.mapIdx fun k (ret, fp) =>
      let i := 11 + 4 * k
      CallFrame.mk (cut.slot z i) (cut.slot z (i + 1)) (cut.slot z (i + 2)) (cut.slot z (i + 3)) fp ret) =
      y.frames.toList.reverse := by
    refine List.ext_getElem (by simp [h.flen]) ?_
    intro k hk hk'
    obtain ⟨ret, fp, r6, r7, r8, r9⟩ := h.frames k (by simpa using hk)
    rw [List.getElem_mapIdx, ← getElem!_pos y.frames.toList.reverse k hk']
    simp only [HandoverCut.slot, r6, r7, r8, r9, Option.getD_some, ← ret, ← fp]
  obtain ⟨f1, f2, f3⟩ := steps_faults hf steps
  unfold HandoverCut.resume
  simp only [hr, hfr, List.reverse_reverse, ← hm, ← pc,
    h.units, Option.getD_some, int64_toUInt64_toInt64, h.data.1, h.data.2, ← f1, ← f2, ← f3]

end

namespace KeptSandwich
section
variable {P : Loaded} {W : Changes} (K : KeptSandwich P W) (sys : SyscallHandler)

/-- Start the compiled prefix with the program's budget in r3. The VM
    executing the compiled code has its own instruction budget. -/
def launch (fuel : Nat) (p : VmState) : VmState :=
  { p with
    regs := #[0, 0x400000000, p.regs[2]!, p.cu.toUInt64, 0, 0, 0, 0, 0, 0, K.pre.lay.fp]
    pc := K.pre.code.entryPc
    frames := #[]
    cu := fuel.toUInt64.toInt64 }

private def hit (W : Changes) (Q : VerifiedProgram) (Y : Lay) (fuel : Nat) (q : VmState) : Option VmState :=
  match runFuel Q (metered (veiled sys (runtimeSpec W).wide Y) Y.units) fuel q with
  | .halt .ok z => if z.getReg 0 = 1 then some z else none
  | _ => none

private def result (Y : Lay) (z : VmState) : SandwichOut :=
  .graph ⟨(z.mem.load .b8 Y.ret).getD 0, (z.mem.load .b8 Y.units).getD 0,
    z.mem, z.returnData, z.returnProgramId⟩

/-- The host may decline the post at its entry test, e.g. if the code's
    stack area is occupied. On a miss resume from the unmodified checkpoint. -/
def finish (postStart : VmState → Option VmState) (fuel : Nat) (q : VmState) : Option SandwichOut :=
  let post := K.post.kind.synth
  match (postStart q).bind (hit sys W post.code post.lay fuel) with
  | some z => some (result post.lay z)
  | none => Sandwich.rest P.prog sys fuel q

/-- Execute the compiled prefix, the original loop, then the compiled
    post. A successful early exit skips the loop. On either code miss
    use that piece's original input, as a host would after rollback. -/
def run (postStart : VmState → Option VmState) (fuel : Nat) (p : VmState) : Option SandwichOut :=
  match hit sys W K.pre.code K.pre.lay fuel (K.launch fuel p) with
  | none => Sandwich.rest P.prog sys fuel p
  | some z =>
    if z.mem.load .b8 K.cut.sentinelAddr = some handoverMagic then
      match runSeg P.prog sys (fun q => decide (q.pc = K.post.entry.pc) && q.frames.isEmpty)
          fuel (K.cut.resume K.pre.lay p z) with
      | none => none
      | some (.inr (c, y)) => some (.vm c y)
      | some (.inl q) => K.finish sys postStart fuel q
    else some (result K.pre.lay z)

end

private theorem hit_some {sys : SyscallHandler} {W : Changes} {Q : VerifiedProgram} {Y : Lay}
    {fuel : Nat} {q z : VmState} (h : hit sys W Q Y fuel q = some z) :
    runFuel Q (metered (veiled sys (runtimeSpec W).wide Y) Y.units) fuel q = .halt .ok z ∧ z.getReg 0 = 1 := by
  unfold hit at h
  split at h
  · rename_i y he
    split at h
    · cases h; exact ⟨he, by assumption⟩
    · cases h
  · cases h

private def AgreesWith (P : VerifiedProgram) (sys : SyscallHandler) (p : VmState) (o : SandwichOut) : Prop :=
  ∃ k c y, (∀ e, runFuel P sys (k + e) p = .halt c y) ∧ o.Is c y

private theorem result_ok {P : VerifiedProgram} {sys : SyscallHandler} {p z : VmState} {Y : Lay}
    (h : ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd Y y z) :
    AgreesWith P sys p (result Y z) := by
  obtain ⟨k, y, he, hs⟩ := h
  exact ⟨k, .ok, y, he, rfl, by simp [hs.ret], by simp [hs.units], hs.data.1.symm, hs.data.2.symm, hs.accounts⟩

private theorem rest_ok {P : VerifiedProgram} {sys : SyscallHandler} {q : VmState}
    {fuel : Nat} {out : SandwichOut} (h : Sandwich.rest P sys fuel q = some out) :
    AgreesWith P sys q out := by
  obtain ⟨k, c, z, he, ho⟩ := (prog_tells h).ends rfl
  exact ⟨k + 1, c, z, he.run, ho⟩

/-- Direct sBPF sandwich. The only post launch obligation is the existing
    midway contract at reachable checkpoints where the host chooses to run
    code. In particular no abstract pre-graph or replay to the cut is needed. -/
theorem run_sound {P : Loaded} {W : Changes} (K : KeptSandwich P W)
    {sys : SyscallHandler} (hS : Obeys sys (runtimeSpec W)) (hf : FaultsKept sys)
    (hg : P.prog.cfg.enableStackFrameGaps = false)
    {p : VmState} (hp : Starts P.prog K.lims p) (hcu : 0 ≤ p.cu.toInt)
    {postStart : VmState → Option VmState}
    (host : ∀ q r, Reach P.prog sys p q → q.pc = K.post.entry.pc → q.frames.isEmpty = true → postStart q = some r →
      BeginsAt P.prog K.post.lims q ∧ CodeBegins K.post.kind.synth.code K.post.lims K.post.kind.synth.lay q r)
    {fuel : Nat} (hn : (fuel + 1) * nodeFuel < 2 ^ 62) {out : SandwichOut}
    (h : K.run sys postStart fuel p = some out) :
    ∃ k c y, (∀ e, runFuel P.prog sys (k + e) p = .halt c y) ∧ out.Is c y := by
  unfold run at h
  split at h
  · exact rest_ok h
  rename_i z hitPre
  have hq : CodeStarts K.pre.code K.pre.lay p (K.launch fuel p) :=
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨he, hr⟩ := hit_some hitPre
  obtain ⟨undo, passed⟩ := K.pre.sound hS hp.begins hcu (hq.begins K.pre.layOk hp) hn he
  rcases passed rfl hr with ⟨zero, done⟩ | ⟨j, y, steps, pc, endAt⟩
  · rw [zero, ite_eq_right (by decide)] at h
    cases h
    exact result_ok done
  rw [endAt.sentinel, ite_eq_left rfl, endAt.resume_eq K.pre.layOk K.pre.aboveOk K.stack undo.1 hf steps pc] at h
  split at h
  · cases h
  · rename_i c t seg
    cases h
    obtain ⟨k, q, _, next, halt⟩ := runSeg_halt seg
    have ends : EndsAt P.prog sys p (j + k) c t := ⟨q, steps.trans next, halt⟩
    exact ⟨_, c, t, ends.run, rfl, rfl⟩
  · rename_i q seg
    obtain ⟨stop, k, _, next⟩ := runSeg_at seg
    rw [Bool.and_eq_true, decide_eq_true_eq] at stop
    have reached := steps.trans next
    have finishOk : AgreesWith P.prog sys q out := by
      simp only [finish] at h
      split at h
      · rename_i t hitPost
        cases h
        obtain ⟨r, start, hitCode⟩ := Option.bind_eq_some_iff.mp hitPost
        obtain ⟨hb, hq'⟩ := host q r ⟨_, reached⟩ stop.1 stop.2 start
        obtain ⟨he', hr'⟩ := hit_some hitCode
        have paid := (steps_keep hg hS hp.world.apart hp.world.fits reached ⟨hp.size, hcu, .refl _⟩).paid
        exact result_ok ((K.post.kind.synth.sound hS hb paid hq' hn he').2 rfl hr')
      · exact rest_ok h
    obtain ⟨l, c, t, eh, ho⟩ := finishOk
    exact ⟨j + k + l, c, t, fun e => by rw [Nat.add_assoc, reached.run, eh], ho⟩

end KeptSandwich

/-! ## Handlers whose fault report nobody reads -/

/-- The same handler, with the report of the last fault put back when it goes on. -/
def keepFaults (sys : SyscallHandler) : SyscallHandler := fun h s => match sys h s with
  | .cont t => .cont { t with faultVaddr := s.faultVaddr, faultLen := s.faultLen, faultKind := s.faultKind }
  | o => o

theorem keepFaults_kept (sys : SyscallHandler) : FaultsKept (keepFaults sys) := by
  intro h s t e
  unfold keepFaults at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl⟩
  · rename_i hn; exact absurd e (hn t)

/-- It keeps every promise that the handler keeps: no promise is about that report. -/
theorem Obeys.keepFaults {sys : SyscallHandler} {C : CallSpec} (hS : Obeys sys C) : Obeys (keepFaults sys) C := by
  have back : ∀ {h s t}, Kind.keepFaults sys h s = .cont t → ∃ u, sys h s = .cont u ∧ t = { u with faultVaddr := s.faultVaddr, faultLen := s.faultLen, faultKind := s.faultKind } := by
    intro h s t e
    unfold Kind.keepFaults at e
    split at e
    · rename_i u eu; cases e; exact ⟨u, eu, rfl⟩
    · rename_i hn; exact absurd e (hn t)
  have halt : ∀ {h s c t}, Kind.keepFaults sys h s = .halt c t → sys h s = .halt c t := by
    intro h s c t e
    unfold Kind.keepFaults at e
    split at e
    · cases e
    · exact e
  refine ⟨fun h p q q' T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 e => ?_, fun h q q' hc e => ?_, fun h p q c hz e => hS.halts h p q c hz (halt e), fun h h1 h2 p q hz e => ?_, fun h f hf p m h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨u, eu, rfl⟩ := back e
    obtain ⟨p', e', k⟩ := hS.same h p q u T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 eu
    exact ⟨{ p' with faultVaddr := p.faultVaddr, faultLen := p.faultLen, faultKind := p.faultKind }, by unfold Kind.keepFaults; rw [e'], k⟩
  · obtain ⟨u, eu, rfl⟩ := back e
    exact hS.units h q u hc eu
  · rcases e with e | ⟨c, e⟩
    · obtain ⟨u, eu, rfl⟩ := back e
      exact hS.fixed h h1 h2 p u hz (.inl eu)
    · exact hS.fixed h h1 h2 p q hz (.inr ⟨c, halt e⟩)
  · unfold Kind.keepFaults
    rw [hS.direct h f hf p m h1 h2 h3 h4 h5]
    rfl

/-! ## A swap that walks ticks -/

namespace TickWitness

/-- A swap over `r2` ticks: it checks and books the pool's balance, adds up the liquidity of the ticks, and settles.
    * 0 to 3: the balance, one more, and whether there are ticks at all;
    * 4 to 6: one tick;
    * 7 to 19: what the ticks gave is booked, and a fee that does not depend on them is worked out step by step and booked. -/
def tickInsns : Array (Option Insn) := #[
  some (.ldx .b8 3 1 0), some (.alu64Imm .add 3 1), some (.stx .b8 1 3 0), some (.jcc64Imm .le 2 3 0),
  some (.alu64Reg .add 3 2), some (.alu64Imm .add 2 (-1)), some (.jcc64Imm .ne 2 (-3) 0),
  some (.stx .b8 1 3 8), some (.alu64Imm .mov 4 1000),
  some (.alu64Imm .add 4 7), some (.alu64Imm .add 4 7), some (.alu64Imm .add 4 7), some (.alu64Imm .add 4 7),
  some (.alu64Imm .add 4 7), some (.alu64Imm .add 4 7), some (.alu64Imm .add 4 7), some (.alu64Imm .add 4 7),
  some (.stx .b8 1 4 16), some (.alu64Imm .mov 0 0), some .exit]

def tickProg : VerifiedProgram :=
  { version := .v3, insns := tickInsns, numSlots := 20, entryPc := 0, isLeader := Array.replicate 20 true, blocks := #[], pcToBlock := Array.replicate 20 (some 0), cfg := AgaveConfig.forVersion .v3 }

def tickLims : Lims := { stack := 4096, heap := 4096 }
def tickCalls : CallSpec := { reads := fun _ => none, writes := fun _ => none, args := fun _ => 5 }

/-- The cut is found from how often the instructions ran, here in two runs with five ticks and with two. -/
theorem tick_cut : findLoopSandwichCut tickProg
    [#[1, 1, 1, 1, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], #[1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]] = some (4, 7) := by decide +kernel

/-- Up to the loop. Without ticks it is all there is. -/
def tickPre : HGraph := ⟨#[.op (.load .b8 (.k 0x400000000)) (.op (.store .b8 (.k 0x400000000) (.v 2 1)) (.br false .le (.v 0 0) (.k 0)
  (.op (.store .b8 (.k 0x400000008) (.v 2 1)) (.op (.store .b8 (.k 0x400000010) (.k 1056)) (.done (.k 0) (.v 1 (0 - 17)))))
  (.handover 4 #[.k 0, .k 0x400000000, .v 0 0, .v 2 1, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0x200001000] (.v 1 (0 - 4)))))]⟩

/-- Behind the loop it counts on `r1`, which the loop leaves alone, and on nothing else. -/
def tickEntry : Midway := { pc := 7, pins := #[none, some 0x400000000] }

/-- Thirteen instructions are two stores. -/
def tickPost : HGraph := ⟨#[.op (.store .b8 (.k 0x400000008) (.v 3 0)) (.op (.store .b8 (.k 0x400000010) (.k 1056)) (.done (.k 0) (.v 11 (0 - 13))))]⟩

def tickSandwich : Sandwich := { pre := tickPre, entry := tickEntry, post := tickPost, f := 1, n := 1 }

private theorem one {α : Type} {a τ : α} {j : Nat} (h : #[a][j]? = some τ) : j = 0 ∧ τ = a := by
  cases j with
  | zero => simp at h; exact ⟨rfl, h.symm⟩
  | succ j => simp at h

theorem tick_fits : tickSandwich.Parts tickProg tickLims tickCalls := by
  constructor
  · refine ⟨#[startSt tickProg tickLims], 40, ⟨rfl, fun j τ hj => ?_, ⟨_, rfl, start_entails _ _⟩, fun j τ hj => ?_⟩, by decide⟩
    · obtain ⟨-, rfl⟩ := one hj
      simpa [KSt.fit] using start_fit tickProg tickLims
    · obtain ⟨rfl, rfl⟩ := one hj
      refine TracksH.ops (n := 39) (os := [.load .b8 (.k 0x400000000)]) (by rfl) (.ops (os := []) (by rfl) (.ops (os := [.store .b8 (.k 0x400000000) (.v 2 1)]) (by rfl) (.branch (by rfl) ?_ ?_)))
      · refine .ops (os := [.store .b8 (.k 0x400000008) (.v 2 1)]) (by rfl) ?_
        iterate 9 refine .ops (os := []) (by rfl) ?_
        exact .ops (os := [.store .b8 (.k 0x400000010) (.k 1056)]) (by rfl) (.ops (os := []) (by rfl) (.halt (by rfl)))
      · exact .handover (by rfl)
  · refine ⟨#[startSt tickProg { tickLims with entry := some tickEntry, facts := [] }], 40, ⟨rfl, fun j τ hj => ?_, ⟨_, rfl, start_entails tickProg { tickLims with entry := some tickEntry, facts := [] }⟩, fun j τ hj => ?_⟩, by decide⟩
    · obtain ⟨-, rfl⟩ := one hj
      have h := start_fit tickProg { tickLims with entry := some tickEntry, facts := [] }
      unfold KSt.fit at h
      rw [Bool.and_eq_true] at h
      exact h
    · obtain ⟨rfl, rfl⟩ := one hj
      refine TracksH.ops (n := 39) (os := [.store .b8 (.k 0x400000008) (.v 3 0)]) (by rfl) ?_
      iterate 9 refine .ops (os := []) (by rfl) ?_
      exact .ops (os := [.store .b8 (.k 0x400000010) (.k 1056)]) (by rfl) (.ops (os := []) (by rfl) (.halt (by rfl)))

/-- The program in or behind the loop: `r2` ticks are left, and `x` was added up. -/
def at_ (p : VmState) (pc : Nat) (r2 x : UInt64) (cu : Int64) (m : GuestMem) : VmState :=
  { p with regs := #[0, 0x400000000, r2, x, 0, 0, 0, 0, 0, 0, 0x200001000], pc := pc, cu := cu, frames := #[], mem := m }

/-- What `n` ticks add up to. -/
def ticks : Nat → UInt64 → UInt64
  | 0, x => x
  | n + 1, x => ticks n (x + UInt64.ofNat (n + 1))

theorem not_done {c : Int64} (h : 0 < c.toInt) : ¬ c ≤ 0 := by
  rw [Int64.le_iff_toInt_le]; have : (0 : Int64).toInt = 0 := rfl; omega

/-- One tick, whatever comes behind it. -/
theorem one_tick {sys : SyscallHandler} (p : VmState) (m : GuestMem) (r2 x : UInt64) (cu : Int64) (n : Nat) (hc : 3 ≤ cu.toInt) :
    runSeg tickProg sys tickSandwich.stop (n + 3) (at_ p 4 r2 x cu m) =
      runSeg tickProg sys tickSandwich.stop n (at_ p (if r2 + (0 - 1) = 0 then 7 else 4) (r2 + (0 - 1)) (x + r2) (cu - 1 - 1 - 1) m) := by
  have c1 : (cu - 1).toInt = cu.toInt - 1 := Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega))
  have c2 : (cu - 1 - 1).toInt = cu.toInt - 1 - 1 := by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c1]
  have s1 : stepInsn tickProg sys (at_ p 4 r2 x cu m) = .cont (at_ p 5 r2 (x + r2) (cu - 1) m) := by
    unfold stepInsn; rw [ite_eq_right (not_done (by show 0 < cu.toInt; omega))]; rfl
  have s2 : stepInsn tickProg sys (at_ p 5 r2 (x + r2) (cu - 1) m) = .cont (at_ p 6 (r2 + (0 - 1)) (x + r2) (cu - 1 - 1) m) := by
    unfold stepInsn; rw [ite_eq_right (not_done (by show 0 < (cu - 1).toInt; omega))]; rfl
  have s3 : stepInsn tickProg sys (at_ p 6 (r2 + (0 - 1)) (x + r2) (cu - 1 - 1) m) =
      .cont (at_ p (if r2 + (0 - 1) = 0 then 7 else 4) (r2 + (0 - 1)) (x + r2) (cu - 1 - 1 - 1) m) := by
    unfold stepInsn; rw [ite_eq_right (not_done (by show 0 < (cu - 1 - 1).toInt; omega))]
    by_cases h : r2 + (0 - 1) = 0
    · rw [h]; rfl
    · have e : evalJcc64 .ne (r2 + (0 - 1)) (sext32To64 0) = true := by
        show ((r2 + (0 - 1)) != 0) = true
        simpa using h
      show StepOutcome.cont { at_ p 6 (r2 + (0 - 1)) (x + r2) (cu - 1 - 1 - 1) m with pc := if evalJcc64 .ne (r2 + (0 - 1)) (sext32To64 0) then jumpTargetPc 6 (-3) else 7 } = _
      rw [e, ite_eq_right h]; rfl
  rw [runSeg, ite_eq_right (by show ¬ (decide (4 = 7) && _) = true; simp)]
  simp only [s1]
  rw [runSeg, ite_eq_right (by show ¬ (decide (5 = 7) && _) = true; simp)]
  simp only [s2]
  rw [runSeg, ite_eq_right (by show ¬ (decide (6 = 7) && _) = true; simp)]
  simp only [s3]

/-- **The loop, with any number of ticks.** -/
theorem all_ticks {sys : SyscallHandler} (p : VmState) (m : GuestMem) : ∀ (n : Nat) (x : UInt64) (cu : Int64), n + 1 < 2 ^ 63 → 3 * ((n : Int) + 1) ≤ cu.toInt →
    ∃ c : Int64, c.toInt = cu.toInt - 3 * ((n : Int) + 1) ∧
      runSeg tickProg sys tickSandwich.stop (3 * (n + 1)) (at_ p 4 (UInt64.ofNat (n + 1)) x cu m) = some (.inl (at_ p 7 0 (ticks (n + 1) x) c m)) := by
  intro n
  induction n with
  | zero =>
    intro x cu _ hc
    have c1 : (cu - 1).toInt = cu.toInt - 1 := Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega))
    have c2 : (cu - 1 - 1).toInt = cu.toInt - 1 - 1 := by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c1]
    refine ⟨cu - 1 - 1 - 1, by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c2]; omega, ?_⟩
    rw [show 3 * (0 + 1) = 0 + 3 from rfl, one_tick p m _ x cu 0 (by omega)]
    rw [show UInt64.ofNat (0 + 1) + (0 - 1) = 0 from rfl, ite_eq_left rfl, runSeg]
    rfl
  | succ n ih =>
    intro x cu hn hc
    have c1 : (cu - 1).toInt = cu.toInt - 1 := Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega))
    have c2 : (cu - 1 - 1).toInt = cu.toInt - 1 - 1 := by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c1]
    have c3 : (cu - 1 - 1 - 1).toInt = cu.toInt - 1 - 1 - 1 := by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c2]
    have e : UInt64.ofNat (n + 1 + 1) + (0 - 1) = UInt64.ofNat (n + 1) := by
      rw [UInt64.ofNat_add (n + 1) 1, UInt64.add_assoc]
      rw [show UInt64.ofNat 1 + (0 - 1) = 0 from rfl, UInt64.add_zero]
    have hne : ¬ UInt64.ofNat (n + 1) = 0 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' (by show n + 1 < 2 ^ 64; omega)] at this
      simp at this
    obtain ⟨c, h1, h2⟩ := ih (x + UInt64.ofNat (n + 1 + 1)) (cu - 1 - 1 - 1) (by omega) (by omega)
    refine ⟨c, by omega, ?_⟩
    rw [show 3 * (n + 1 + 1) = 3 * (n + 1) + 3 by omega, one_tick p m _ x cu _ (by omega), e, ite_eq_right hne, h2]
    rfl

theorem units_less {c d : Int64} {k : Nat} (hk : k < 2 ^ 62) (h : d.toInt = c.toInt - k) : d.toUInt64 = c.toUInt64 + (0 - UInt64.ofNat k) := by
  apply UInt64.toBitVec_inj.mp
  show d.toBitVec = c.toBitVec + (0#64 - BitVec.ofNat 64 k)
  have h1 : d.toInt = d.toBitVec.toInt := rfl
  have h2 : c.toInt = c.toBitVec.toInt := rfl
  have a := BitVec.toInt_eq_toNat_cond d.toBitVec
  have b := BitVec.toInt_eq_toNat_cond c.toBitVec
  have r1 := d.toBitVec.isLt
  have r2 := c.toBitVec.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  split at a <;> split at b <;> omega

theorem back (c : Int64) : c.toUInt64.toInt64 = c := int64_toUInt64_toInt64 c

/-- **A swap over any number of ticks, in three pieces.** The first graph books the balance and hands over at the head of the loop. The program walks the ticks: `3 * (n + 1)` steps, and that much fuel is
enough for the whole run. Then the second graph takes over and settles, 13 instructions in two stores. The program itself takes `3 * (n + 1) + 17` steps, and ends with what the graph says. -/
theorem witness_clmm_tick_loop_sandwich_sound {sys : SyscallHandler} (hS : Obeys sys tickCalls) (hK : FaultsKept sys) {p : VmState} (hp : Starts tickProg tickLims p) {n : Nat}
    (hr : p.regs[2]! = UInt64.ofNat (n + 1)) (hn : n < 2 ^ 32) (hcu : 3 * ((n : Int) + 1) + 17 ≤ p.cu.toInt) {bal : UInt64} {m₁ m₂ m₃ : GuestMem} (hl : p.mem.load .b8 0x400000000 = some bal)
    (h₁ : p.mem.store .b8 0x400000000 (bal + 1) = some m₁) (h₂ : m₁.store .b8 0x400000008 (ticks (n + 1) (bal + 1)) = some m₂) (h₃ : m₂.store .b8 0x400000010 1056 = some m₃) :
    ∃ o : Outcome, tickSandwich.run tickProg sys (3 * (n + 1)) p = some (.graph o) ∧ o.r0 = 0 ∧ o.mem = m₃ ∧ (o.units.toNat : Int) = p.cu.toInt - (3 * ((n : Int) + 1) + 17) ∧
      ∃ k z, (∀ e, runFuel tickProg sys (k + e) p = .halt .ok z) ∧ z.getReg 0 = 0 ∧ z.cu.toUInt64 = o.units ∧ z.returnData = p.returnData ∧ z.returnProgramId = p.returnProgramId ∧ SameAccounts z.mem m₃ := by
  have hne : UInt64.ofNat (n + 1) ≠ 0 := by
    intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat_of_lt' (by show n + 1 < 2 ^ 64; omega)] at this
    simp at this
  -- the units at the head of the loop
  obtain ⟨c4, hc4⟩ : ∃ c4 : Int64, c4.toInt = p.cu.toInt - (4 : Nat) := by
    have c1 : (p.cu - 1).toInt = p.cu.toInt - 1 := Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega))
    have c2 : (p.cu - 1 - 1).toInt = p.cu.toInt - 1 - 1 := by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c1]
    have c3 : (p.cu - 1 - 1 - 1).toInt = p.cu.toInt - 1 - 1 - 1 := by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c2]
    exact ⟨p.cu - 1 - 1 - 1 - 1, by rw [Kind.cu_pred (cu_steps (k := 1) (by omega) (by omega)), c3]; omega⟩
  have u4 : p.cu.toUInt64 + (0 - 4) = c4.toUInt64 := (units_less (by decide) hc4).symm
  have p4 := toUInt64_nonneg (c := c4) (by omega)
  have pre : tickSandwich.preRun tickProg sys p = some (.handover ⟨4, #[0, 0x400000000, UInt64.ofNat (n + 1), bal + 1, 0, 0, 0, 0, 0, 0, 0x200001000], c4.toUInt64, m₁, p.returnData, p.returnProgramId⟩) := by
    have hj : jccV false .le (UInt64.ofNat (n + 1)) 0 = false := by
      show decide (UInt64.ofNat (n + 1) ≤ 0) = false
      rw [decide_eq_false_iff_not, UInt64.le_iff_toNat_le]
      exact fun h => hne (UInt64.toNat_inj.mp (Nat.le_zero.mp h))
    unfold Sandwich.preRun
    rw [hr]
    show (hrun .v3 sys tickPre 1 1 0 #[UInt64.ofNat (n + 1), p.cu.toUInt64] p.mem p.returnData p.returnProgramId).filter _ = _
    unfold hrun hseg
    simp only [tickPre, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero, Option.getD_some, htree, gop, Vl.ev, hl, Option.map_some, Option.bind_some,
      List.push_toArray, List.cons_append, List.nil_append, List.getElem?_cons_succ, h₁, UInt64.add_zero, hj, Bool.false_eq_true, ↓reduceIte, List.map_toArray, List.map_cons, List.map_nil, u4]
    rw [ite_eq_left (by have := c4.toInt_lt; omega)]
    rfl
  obtain ⟨c7, hc7, loop⟩ := all_ticks (sys := sys) p m₁ n (bal + 1) c4 (by omega) (by omega)
  obtain ⟨c0, hc0⟩ : ∃ c0 : Int64, c0.toInt = c7.toInt - (13 : Nat) := by
    have go : ∀ (k : Nat) (c : Int64), (k : Int) ≤ c.toInt → ∃ d : Int64, d.toInt = c.toInt - k := by
      intro k
      induction k with
      | zero => exact fun c _ => ⟨c, by omega⟩
      | succ k ih =>
        intro c hc
        have e := Kind.cu_pred (c := c) (cu_steps hc (by omega))
        obtain ⟨d, hd⟩ := ih (c - 1) (by omega)
        exact ⟨d, by omega⟩
    exact go 13 c7 (by omega)
  have u0 : c7.toUInt64 + (0 - 13) = c0.toUInt64 := (units_less (by decide) hc0).symm
  have p0 := toUInt64_nonneg (c := c0) (by omega)
  have post : tickSandwich.postRun tickProg sys (at_ p 7 0 (ticks (n + 1) (bal + 1)) c7 m₁) = some (.done ⟨0, c0.toUInt64, m₃, p.returnData, p.returnProgramId⟩) := by
    unfold Sandwich.postRun
    show (hrun .v3 sys tickPost 1 1 0 #[0, 0x400000000, 0, ticks (n + 1) (bal + 1), 0, 0, 0, 0, 0, 0, 0x200001000, c7.toUInt64] m₁ p.returnData p.returnProgramId).filter _ = _
    unfold hrun hseg
    simp only [tickPost, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero, Option.getD_some, htree, gop, Vl.ev, Option.map_some, Option.bind_some,
      List.getElem?_cons_succ, h₂, h₃, UInt64.add_zero, u0]
    rw [Option.filter_eq_some_iff]
    exact ⟨rfl, decide_eq_true (show c0.toUInt64.toNat < 2 ^ 63 by have := c0.toInt_lt; omega)⟩
  have all : tickSandwich.run tickProg sys (3 * (n + 1)) p = some (.graph ⟨0, c0.toUInt64, m₃, p.returnData, p.returnProgramId⟩) := by
    unfold Sandwich.run
    rw [pre]
    dsimp only
    unfold Sandwich.loop
    have e : HandoverState.vm ⟨4, #[0, 0x400000000, UInt64.ofNat (n + 1), bal + 1, 0, 0, 0, 0, 0, 0, 0x200001000], c4.toUInt64, m₁, p.returnData, p.returnProgramId⟩ p = at_ p 4 (UInt64.ofNat (n + 1)) (bal + 1) c4 m₁ := by
      simp only [HandoverState.vm, at_, back]
    rw [e, loop]
    dsimp only
    unfold Sandwich.behind
    rw [ite_eq_left (by rfl), post]
  refine ⟨_, all, rfl, rfl, by show (c0.toUInt64.toNat : Int) = _; omega, ?_⟩
  obtain ⟨k, c, z, h1, rfl, h3, h4, h5, h6, h7⟩ := loopSandwich_runFuel_sound hS hK tick_fits hp (by omega) all
  exact ⟨k, z, h1, h3, h4, h5, h6, h7⟩

/-- And a run that has too few units ends where the program ends. -/
theorem tick_short {sys : SyscallHandler} (hS : Obeys sys tickCalls) (hK : FaultsKept sys) {p : VmState} (hp : Starts tickProg tickLims p) (hcu : 0 ≤ p.cu.toInt) {k : Nat} {c : ExitCode} {z : VmState}
    (h : EndsAt tickProg sys p k c z) : ∃ out, tickSandwich.run tickProg sys (k + 1) p = some out ∧ out.Is c z :=
  loopSandwich_exact hS hK tick_fits hp hcu h (Nat.lt_succ_self k)

end TickWitness

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.step_keeps
#trjitt_verify_axioms Trjitt.Decompile.Kind.steps_keep
#trjitt_verify_axioms Trjitt.Decompile.Kind.runSeg_at
#trjitt_verify_axioms Trjitt.Decompile.Kind.runSeg_halt
#trjitt_verify_axioms Trjitt.Decompile.Kind.EndsAt.seg
#trjitt_verify_axioms Trjitt.Decompile.Kind.EndsAt.same
#trjitt_verify_axioms Trjitt.Decompile.Kind.FollowsH.meets
#trjitt_verify_axioms Trjitt.Decompile.Kind.handover_vm
#trjitt_verify_axioms Trjitt.Decompile.Kind.HandoverCodeEnd.resume_eq
#trjitt_verify_axioms Trjitt.Decompile.Kind.KeptSandwich.run_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.Obeys.keepFaults
#trjitt_verify_axioms Trjitt.Decompile.Kind.Tells.cross
#trjitt_verify_axioms Trjitt.Decompile.Kind.Tells.ends
#trjitt_verify_axioms Trjitt.Decompile.Kind.loopSandwich_tells
#trjitt_verify_axioms Trjitt.Decompile.Kind.loopSandwich_runFuel_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.loopSandwich_total
#trjitt_verify_axioms Trjitt.Decompile.Kind.loopSandwich_exact
#trjitt_verify_axioms Trjitt.Decompile.Kind.stopAt_step
#trjitt_verify_axioms Trjitt.Decompile.Kind.stopAt_seg
#trjitt_verify_axioms Trjitt.Decompile.Kind.TickWitness.tick_cut
#trjitt_verify_axioms Trjitt.Decompile.Kind.TickWitness.tick_fits
#trjitt_verify_axioms Trjitt.Decompile.Kind.TickWitness.all_ticks
#trjitt_verify_axioms Trjitt.Decompile.Kind.TickWitness.witness_clmm_tick_loop_sandwich_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.TickWitness.tick_short
