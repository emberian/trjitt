import Trjitt.AxiomGate
import Trjitt.Ir.DirectEntries
import Trjitt.Ir.SlotSpecCert
import Trjitt.Ir.SlotSpecFacts
import Trjitt.Ir.SlotSpecResume
import Trjitt.Ir.SlotSpecSys

/-!
# Assured per-slot partial evaluation (`Trjitt.Ir.SlotSpecialize`)

During one slot most of a program's initial state is frozen: registers at entry, the stack and
heap image, `.rodata`, and every input byte that is not per-call data (account count, keys,
owners, flags, mint and pool headers, the instruction discriminator). A `SlotEnv` holds that
frozen image as a concrete *template* state plus *marks* on the registers and bytes that vary
per call.

`specialize env P` partially evaluates `P` on the template:

1. it executes the template with marker tracking for as long as access addresses and faults
   depend on frozen values only (`SlotSpec.cstepOp`), forking at branches on per-call data and
   merging the paths where they meet again (`JoinExplore`);
2. it computes the set of slots reachable from the end of that prefix;
3. it writes a residual program of identical layout in which every slot reachable neither by
   the prefix nor after it is an `exit` (and, on request, every conditional branch the prefix
   always resolved the same way is an unconditional jump);
4. it certifies the residual (`SlotSpec.Certified`, `SlotSpec.certPrefix`) and returns the
   original program if certification fails.

Compute-unit accounting is preserved step for step: every rewritten slot is a single slot that
debits exactly one unit and moves to the same pc as the instruction it replaces, so the two
runs have identical states at every fuel, including every out-of-compute boundary.

`specializeProg_sound` is the guarantee; when no indirect call is reachable after the prefix,
`specializeProg_sound_callxFree` needs no premise beyond matching the environment. `recertify` re-validates an existing residual for a
new template in time proportional to the prefix length, so one compiled residual serves every
slot whose frozen image takes the same control path.
-/

namespace Trjitt.Ir.SlotSpecialize

open Trjitt.Sbpf Trjitt.Backend Trjitt.Ir.SlotSpec Trjitt.SvmSyscalls

/-! ## 1. Slot environments -/

/-- Frozen per-slot image: a concrete template state and the marks of what varies per call. -/
structure SlotEnv where
  template : VmState
  marks    : Marks
  maxSteps : Nat := 4096
  /-- Limit on forks at branches on per-call data (`0`: the prefix is one path). -/
  maxForks : Nat := 0
  /-- Rewrite branches the prefix always resolved one way into jumps. Off by default: the
      residual then differs from the input only in pruned slots, which keeps
      compare-and-branch fusion and block layout intact for the native backends. -/
  rewriteBranches : Bool := false

/-- `st` is an instance of the environment: same pc and call stack, registers and memory equal
    to the template wherever unmarked. Compute units are free. -/
def SlotEnv.Matches (env : SlotEnv) (st : VmState) : Prop :=
  PrefixRel env.marks st env.template

/-- The original run never stops at pc `e` after its first step: no fuel bound and no
    out-of-compute halt finds it there. For the entry pc this says the entrypoint is entered
    once, by the host. -/
def EntryOnce (P : PackedIrProg) (sys : SyscallHandler) (st : VmState) (e : Nat) : Prop :=
  ∀ n vm, packedSemantics.runFuel P sys (n + 1) st = .halt .outOfCompute vm → vm.pc ≠ e

/-! ## 2. Base program: indirect calls land only at `e` -/

/-- `P` with `e` as its only landing point for indirect calls. Every other indirect target is
    executed from the raw text. -/
def baseOf (P : PackedIrProg) (e : Nat) : PackedIrProg :=
  { P with leaders := (BitSet.empty P.numSlots).set e }

theorem baseOf_landing (P : PackedIrProg) (e x : Nat) (h : (baseOf P e).isLeader x = true) :
    x = e := by
  by_cases hx : x = e
  · exact hx
  · have h' : ((BitSet.empty P.numSlots).set e).test x = true := h
    rw [BitSet.test_set_ne _ e x (fun hh => hx hh.symm), FastFrontend.bitSet_test_empty] at h'
    cases h'

/-! ## 3. Analysis (untrusted): prefix trace, kept set, residual slots -/

/-- `1` taken, `2` not taken, `0` not a conditional branch. -/
def branchOutcome (op : IrOpView) (t : VmState) : UInt8 :=
  match op with
  | .jcc64Imm c dst _ imm => if evalJcc64 c (t.getReg dst) (sext32To64 imm) then 1 else 2
  | .jcc64Reg c dst src _ => if evalJcc64 c (t.getReg dst) (t.getReg src) then 1 else 2
  | .jcc32Imm c dst _ imm => if evalJcc32 c (t.getReg dst) (sext32To64 imm) then 1 else 2
  | .jcc32Reg c dst src _ => if evalJcc32 c (t.getReg dst) (t.getReg src) then 1 else 2
  | _ => 0

/-- Per-pc decision table: `0` unvisited, `1` always taken, `2` never taken, `3` both. -/
@[inline] def mergeDec (dec : ByteArray) (pc : Nat) (o : UInt8) : ByteArray :=
  if o == 0 then dec
  else
    let cur := dec.get! pc
    if cur == 0 then dec.set! pc o
    else if cur == o then dec
    else dec.set! pc 3

/-- Accumulator of the prefix exploration. -/
structure Acc where
  path   : BitSet
  dec    : ByteArray
  /-- Leaf pcs and the return addresses of their call stacks. -/
  seeds  : Array Nat
  /-- Leaf pcs (for reporting). -/
  leaves : Array Nat
  budget : Nat
  forksLeft : Nat
  steps  : Nat
  forks  : Nat
  joins  : Nat
  deriving Inhabited

@[inline] def Acc.leaf (acc : Acc) (pc : Nat) (frames : Array CallFrame) : Acc :=
  { acc with
    seeds := frames.foldl (fun s f => s.push f.returnPc) (acc.seeds.push pc)
    leaves := acc.leaves.push pc }

/-- One template step of the exploration. A path ends where the evaluator refuses to step, when
    the step budget is used up, and at a branch on per-call data once the fork limit is reached.
    `SlotSpec.certStep` takes the same decisions while checking. -/
def exploreStep (M : SysModel) (B : PackedIrProg) (x : PrefixState) (acc : Acc) :
    Except Unit (JoinExplore.Out PrefixState × Acc) :=
  match x with
  | ⟨t, T⟩ =>
    let pc := t.pc
    let fr := t.frames
    if ¬ pc < B.numSlots ∨ acc.budget = 0 then .ok (.done, acc.leaf pc fr)
    else
      let op := B.getSlot pc
      match forkOff T op with
      | some off =>
        if acc.forksLeft = 0 then .ok (.done, acc.leaf pc fr)
        else
          .ok (.two ⟨{ t with pc := jumpTargetPc pc off }, T⟩ ⟨{ t with pc := pc + 1 }, T⟩,
            { acc with path := acc.path.set pc, dec := acc.dec.set! pc 3, budget := acc.budget - 1,
                       forksLeft := acc.forksLeft - 1, steps := acc.steps + 1,
                       forks := acc.forks + 1 })
      | none =>
        let o := branchOutcome op t
        match cstepOp M B op t T with
        | some (t', T') =>
          .ok (.one ⟨t', T'⟩,
            { acc with path := acc.path.set pc, dec := mergeDec acc.dec pc o,
                       budget := acc.budget - 1, steps := acc.steps + 1 })
        | none => .ok (.done, acc.leaf pc fr)

def exploreMachine (M : SysModel) (B : PackedIrProg) : JoinExplore.Machine PrefixState Acc Unit :=
  { prefixMachine B (exploreStep M B) (fun _ => ()) with
    joined := fun acc => { acc with joins := acc.joins + 1 } }

/-- Worklist closure of the kept set under the static successors of `B`. -/
def closureLoop (B : PackedIrProg) : Nat → Array Nat → BitSet → BitSet
  | 0, _, seen => seen
  | fuel + 1, todo, seen =>
    if todo.isEmpty then seen
    else
      let pc := todo.back!
      let todo := todo.pop
      if pc < B.numSlots && !seen.test pc then
        let seen := seen.set pc
        let todo :=
          match B.getSlot pc with
          | .ja off => todo.push (jumpTargetPc pc off)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            (todo.push (jumpTargetPc pc off)).push (pc + 1)
          | .callImm tgt => (todo.push tgt.toNat).push (pc + 1)
          | .callReg _ | .exit | .empty => todo
          | .lddw _ _ => todo.push (pc + 2)
          | _ => todo.push (pc + 1)
        closureLoop B fuel todo seen
      else closureLoop B fuel todo seen

/-- Residual slot for `pc`: kept slots and prefix slots unchanged (with `rewrite`, prefix-only
    branches with one outcome become jumps); every other slot becomes `exit`. A matching call
    never reaches such a slot, so its content is free; `exit` has no successor, which lets the
    backends drop everything behind an untaken branch arm. -/
def buildLoop (B : PackedIrProg) (S path : BitSet) (dec : ByteArray) (rewrite : Bool) :
    Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, R => R
  | n + 1, pc, R =>
    let R :=
      if S.test pc then R
      else if path.test pc then
        let d := dec.get! pc
        if rewrite && (d == 1 || d == 2) then
          match B.getSlot pc with
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            R.setSlot pc (.ja (if d == 1 then off else 0))
          | _ => R
        else R
      else
        match B.getSlot pc with
        | .empty | .lddw _ _ => R
        | _ => R.setSlot pc .exit
    buildLoop B S path dec rewrite n (pc + 1) R

/-! ## 4. Certification (trusted, proved) -/

/-- Environment-independent checks on a candidate residual slot array `ns` and kept set `S`. -/
def certifyStatic (B : PackedIrProg) (ns : ByteArray) (S : BitSet) : Bool :=
  let R : PackedIrProg := { B with slots := ns }
  decide (ns.size = B.slots.size) &&
  (DirectEntries.scan B B.numSlots 0 (BitSet.empty B.numSlots)).isSome &&
  allBelow (fun q => (R.getSlot q == .empty) == (B.getSlot q == .empty)) (B.slots.size / 16) &&
  allBelow (fun pc => !S.test pc ||
    (R.getSlotRaw pc == B.getSlotRaw pc && succsOk S B.numSlots pc (B.getSlot pc))) B.numSlots

/-- No kept slot is an indirect call. -/
def noKeptCallx (B : PackedIrProg) (S : BitSet) : Bool :=
  allBelow (fun pc => !S.test pc ||
    (match B.getSlot pc with | .callReg _ => false | _ => true)) B.numSlots

theorem noKeptCallx_spec (B : PackedIrProg) (S : BitSet) (h : noKeptCallx B S = true) :
    ∀ pc, pc < B.numSlots → S.test pc = true → ∀ r, B.getSlot pc ≠ .callReg r := by
  intro pc hpc hS r hr
  have := allBelow_spec _ _ h pc hpc
  simp only [hS, Bool.not_true, Bool.false_or, hr] at this
  cases this

theorem getSlot_oob (p : PackedIrProg) (q : Nat) (h : ¬ 16 * q + 16 ≤ p.slots.size) :
    p.getSlot q = .empty := by
  unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
  simp only [h, ↓reduceIte]
  rfl

theorem getSlot_eq_of_raw (p q : PackedIrProg) (pc : Nat) (h : p.getSlotRaw pc = q.getSlotRaw pc) :
    p.getSlot pc = q.getSlot pc := by
  unfold PackedIrProg.getSlot
  rw [h]

theorem scan_agrees (B : PackedIrProg)
    (h : (DirectEntries.scan B B.numSlots 0 (BitSet.empty B.numSlots)).isSome = true) :
    ∀ i, i < B.numSlots → DirectEntries.agrees B i = true := by
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h
  intro i hi
  exact DirectEntries.scan_ok B out _ _ _ hout i (by omega) (by omega)

theorem certifyStatic_sound (B : PackedIrProg) (ns : ByteArray) (S : BitSet)
    (h : certifyStatic B ns S = true) : Certified B { B with slots := ns } S := by
  simp only [certifyStatic, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsz, hscan⟩, hemp⟩, hkept⟩ := h
  have hempS := allBelow_spec _ _ hemp
  have hkeptS := allBelow_spec _ _ hkept
  refine
    { hdr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsz⟩
      canon := ?_
      emp := ?_
      same := ?_
      closed := ?_ }
  · intro pc hpc
    have hag := scan_agrees B hscan pc hpc
    unfold DirectEntries.agrees at hag
    cases hem : (B.getSlot pc == .empty) with
    | true =>
      left
      cases hh : B.getSlot pc <;> rw [hh] at hem <;> first | rfl | cases hem
    | false =>
      right
      simp only [hem, Bool.false_eq_true, ↓reduceIte] at hag
      unfold DirectEntries.decoded at hag
      cases hd : decodeAtWithMode B.version B.rawText pc B.version.staticSyscalls with
      | error err => simp [hd] at hag
      | ok i =>
        simp only [hd, decide_eq_true_eq] at hag
        exact ⟨i, rfl, hag⟩
  · intro q
    by_cases hq : q < B.slots.size / 16
    · have := hempS q hq
      simpa using this
    · have h1 : ¬ 16 * q + 16 ≤ B.slots.size := by omega
      have h2 : ¬ 16 * q + 16 ≤ ({ B with slots := ns } : PackedIrProg).slots.size := by
        show ¬ 16 * q + 16 ≤ ns.size
        omega
      rw [getSlot_oob _ q h1, getSlot_oob _ q h2]
  · intro pc hpc hS
    have := hkeptS pc hpc
    simp only [hS, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact getSlot_eq_of_raw _ _ pc this.1
  · intro pc hpc hS
    have := hkeptS pc hpc
    simp only [hS, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2

/-! ## 5. The specializer -/

/-- Result of specialization. `certified = false` means `prog` is the unmodified input. -/
structure SpecResult where
  prog      : PackedIrProg
  certified : Bool
  /-- No indirect call is reachable after the prefix. The residual then keeps the landing set
      of the input and its guarantee has no premise on the run. Otherwise the residual lands
      indirect calls only at the template pc and executes every other target from raw text. -/
  callxFree : Bool
  /-- Template steps evaluated, over all paths of the prefix. -/
  steps     : Nat
  /-- Kept set: slots reachable after the prefix. -/
  keep      : BitSet
  /-- Slots executed by the prefix. -/
  path      : BitSet
  /-- Forks at branches on per-call data. -/
  forks     : Nat
  /-- Merges of paths that met again. -/
  joins     : Nat
  /-- Pcs at which the paths of the prefix end. -/
  leaves    : Array Nat
  deriving Inhabited

def specialize (M : SysModel) (env : SlotEnv) (P : PackedIrProg) : SpecResult :=
  let unspec : SpecResult := ⟨P, false, false, 0, BitSet.empty 0, BitSet.empty 0, 0, 0, #[]⟩
  let lim : PrefixBudget := ⟨env.maxSteps, env.maxForks⟩
  let start : Acc :=
    { path := BitSet.empty P.numSlots, dec := zeroByteArray P.numSlots, seeds := #[], leaves := #[],
      budget := env.maxSteps, forksLeft := env.maxForks, steps := 0, forks := 0, joins := 0 }
  match JoinExplore.explore (exploreMachine M P) prefixPolicy (prefixFuel env.maxSteps)
      ⟨env.template, env.marks⟩ start with
  | .error _ => unspec
  | .ok acc =>
  let S := closureLoop P (2 * P.numSlots + acc.seeds.size + 1) acc.seeds (BitSet.empty P.numSlots)
  let ns := (buildLoop P S acc.path acc.dec env.rewriteBranches P.numSlots 0 P).slots
  if noKeptCallx P S then
    if certifyStatic P ns S && certPrefix M P { P with slots := ns } S lim env.template env.marks
    then ⟨{ P with slots := ns }, true, true, acc.steps, S, acc.path, acc.forks, acc.joins, acc.leaves⟩
    else unspec
  else
    let B := baseOf P env.template.pc
    if certifyStatic B ns S && certPrefix M B { B with slots := ns } S lim env.template env.marks
    then ⟨{ B with slots := ns }, true, false, acc.steps, S, acc.path, acc.forks, acc.joins, acc.leaves⟩
    else unspec

/-- The residual program of `P` for the slot environment `env`. -/
def specializeProg (M : SysModel) (env : SlotEnv) (P : PackedIrProg) : PackedIrProg :=
  (specialize M env P).prog

/-- Re-validate an existing residual `R` with kept set `S` for a new environment of the same
    program: only the prefix is replayed. `callxFree` is the mode `R` was produced in. -/
def recertify (M : SysModel) (env : SlotEnv) (P R : PackedIrProg) (S : BitSet) (callxFree : Bool) :
    Bool :=
  certPrefix M (if callxFree then P else baseOf P env.template.pc) R S ⟨env.maxSteps, env.maxForks⟩
    env.template env.marks

/-! ## 6. Soundness -/

/-- Residual with no kept indirect call: exchangeable for `P` on every matching state. -/
theorem residual_sound_callxFree (M : SysModel) (P : PackedIrProg) (ns : ByteArray) (S : BitSet)
    (hstatic : certifyStatic P ns S = true) (hfree : noKeptCallx P S = true)
    (lim : PrefixBudget) (t : VmState) (T : Marks)
    (hprefix : certPrefix M P { P with slots := ns } S lim t T = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : PrefixRel T st t) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel { P with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  certified_sim_warm M P _ S (certifyStatic_sound P ns S hstatic) (noKeptCallx_spec P S hfree)
    sys hM hsys t T (certPrefix_pre M P _ S lim t T hprefix) st hm fuel

/-- Residual that lands indirect calls only at `e`: exchangeable for `P` on every matching
    state whose run enters `e` once. -/
theorem residual_sound (M : SysModel) (P : PackedIrProg) (e : Nat) (ns : ByteArray) (S : BitSet)
    (hstatic : certifyStatic (baseOf P e) ns S = true)
    (lim : PrefixBudget) (t : VmState) (T : Marks)
    (hprefix : certPrefix M (baseOf P e) { baseOf P e with slots := ns } S lim t T = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : PrefixRel T st t) (honce : EntryOnce P sys st e) (fuel : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel { baseOf P e with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st) := by
  have hc := certifyStatic_sound (baseOf P e) ns S hstatic
  have hagree : ∀ i < P.numSlots, DirectEntries.agrees P i = true := by
    simp only [certifyStatic, Bool.and_eq_true, decide_eq_true_eq] at hstatic
    exact scan_agrees (baseOf P e) hstatic.1.1.2
  have hbase : ∀ f, OutcomeObsEq (packedSemantics.runFuel (baseOf P e) sys f st)
      (packedSemantics.runFuel P sys f st) :=
    fun f => DirectEntries.run_eq P sys _ hagree f st
  have hnb : NeverBack (baseOf P e) sys { vm := st } e := by
    intro n vm hrun
    have hb := hbase (n + 1)
    have hrun' : packedSemantics.runFuel (baseOf P e) sys (n + 1) st = .halt .outOfCompute vm := hrun
    rw [hrun'] at hb
    cases hp : packedSemantics.runFuel P sys (n + 1) st with
    | cont s2 => rw [hp] at hb; exact False.elim hb
    | halt c2 vm2 =>
      rw [hp] at hb
      obtain ⟨hcode, hpc, _⟩ := hb
      subst hcode
      rw [hpc]
      exact honce n vm2 hp
  exact OutcomeObsEq.trans
    (certified_sim M (baseOf P e) _ S e hc (baseOf_landing P e) sys hM hsys t T
      (certPrefix_pre M (baseOf P e) _ S lim t T hprefix) st hm hnb fuel)
    (hbase fuel)

/-- **Soundness of per-slot partial evaluation.** For every state `st` matching the slot
    environment whose run enters the template pc once, and every handler the syscall model is
    sound for, the specialized program and the original program produce the same outcome at
    every fuel: same halt code, pc, remaining compute units, call stack and memory, and the
    same `r0` on success. -/
theorem specializeProg_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (honce : EntryOnce P sys st env.template.pc) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) := by
  unfold specializeProg specialize
  dsimp only
  split
  · exact OutcomeObsEq.refl _
  split
  · rename_i hfree
    split
    · rename_i hcert
      simp only [Bool.and_eq_true] at hcert
      exact residual_sound_callxFree M P _ _ hcert.1 hfree _ env.template env.marks hcert.2 sys
        hM hsys st hm fuel
    · exact OutcomeObsEq.refl _
  · split
    · rename_i hcert
      simp only [Bool.and_eq_true] at hcert
      exact residual_sound M P env.template.pc _ _ hcert.1 _ env.template env.marks hcert.2 sys
        hM hsys st hm honce fuel
    · exact OutcomeObsEq.refl _

/-- What `callxFree = true` records about a specialization. -/
theorem specialize_callxFree (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hfree : (specialize M env P).callxFree = true) :
    (∀ i, i < P.numSlots → DirectEntries.agrees P i = true) ∧
    ∀ (sys : SyscallHandler), M.Sound sys → SyscallPcWf sys → ∀ (st : VmState), env.Matches st →
      ∀ fuel, OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
        (packedSemantics.runFuel P sys fuel st) := by
  unfold specializeProg
  revert hfree
  unfold specialize
  dsimp only
  split
  · intro hf; exact absurd hf (by simp)
  split
  · rename_i hno
    split
    · rename_i hcert
      intro _
      simp only [Bool.and_eq_true] at hcert
      refine ⟨?_, fun sys hM hsys st hm fuel =>
        residual_sound_callxFree M P _ _ hcert.1 hno _ env.template env.marks hcert.2 sys hM
          hsys st hm fuel⟩
      have hst := hcert.1
      simp only [certifyStatic, Bool.and_eq_true, decide_eq_true_eq] at hst
      exact scan_agrees P hst.1.1.2
    · intro hf; exact absurd hf (by simp)
  · split
    · intro hf; exact absurd hf (by simp)
    · intro hf; exact absurd hf (by simp)

/-- When no indirect call is reachable after the prefix, the guarantee needs no premise on the
    run: matching the environment is enough. -/
theorem specializeProg_sound_callxFree (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (hfree : (specialize M env P).callxFree = true) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  (specialize_callxFree M env P hfree).2 sys hM hsys st hm fuel

/-- Re-certification transfers the guarantee of a certified call-free residual to a new
    environment. -/
theorem recertify_sound_callxFree (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (ns : ByteArray) (S : BitSet) (hstatic : certifyStatic P ns S = true)
    (hfree : noKeptCallx P S = true)
    (hre : recertify M env P { P with slots := ns } S true = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel { P with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  residual_sound_callxFree M P ns S hstatic hfree _ env.template env.marks hre sys hM hsys st
    hm fuel

/-- Re-certification for a residual that lands indirect calls only at the template pc. -/
theorem recertify_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (ns : ByteArray)
    (S : BitSet)
    (hstatic : certifyStatic (baseOf P env.template.pc) ns S = true)
    (hre : recertify M env P { baseOf P env.template.pc with slots := ns } S false = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (honce : EntryOnce P sys st env.template.pc) (fuel : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel { baseOf P env.template.pc with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  residual_sound M P env.template.pc ns S hstatic _ env.template env.marks hre sys hM hsys st
    hm honce fuel

/-- The specialized program keeps the layout of the original. -/
theorem specializeProg_numSlots (M : SysModel) (env : SlotEnv) (P : PackedIrProg) :
    (specializeProg M env P).numSlots = P.numSlots := by
  unfold specializeProg specialize
  dsimp only
  split
  · rfl
  split
  · split <;> rfl
  · split <;> rfl

/-! ## 7. Snapshot resume -/

/-- `P` entered at `pc`: same slots, `pc` added to the landing set and made the entry. -/
def resumeBase (P : PackedIrProg) (pc : Nat) : PackedIrProg :=
  { P with entryPc := pc, leaders := P.leaders.set pc }

theorem stepOutcomeRel_eq_refl (o : PackedStepOutcome) :
    StepOutcomeRel (fun a b => a = b) o o := by
  cases o with
  | halt _ _ => exact ⟨rfl, rfl⟩
  | cont _ => exact rfl
  | contSpan _ _ _ => exact ⟨rfl, rfl, fun _ => rfl⟩
  | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Entering elsewhere does not change what the program computes from a given state. -/
theorem resumeBase_run (P : PackedIrProg) (pc : Nat)
    (hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    OutcomeObsEq (packedSemantics.runFuel (resumeBase P pc) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) := by
  have h1 : OutcomeObsEq (packedSemantics.runFuel (resumeBase P pc) sys fuel st)
      (packedSemantics.runFuel { P with leaders := P.leaders.set pc } sys fuel st) :=
    runFuel_obsEq_of_stepRel (fun a b => a = b) (fun _ _ h => by rw [h])
      (fun a b h => by subst h; exact stepOutcomeRel_eq_refl _) fuel st rfl
  exact OutcomeObsEq.trans h1 (DirectEntries.run_eq P sys _ hag fuel st)

/-- Length, end state and end marks of the longest clean template run of at most `fuel` steps
    that ends with an empty call stack. -/
def cleanTrace (M : SysModel) (P : PackedIrProg) :
    Nat → VmState → Marks → Nat → (Nat × VmState × Marks) → (Nat × VmState × Marks)
  | 0, _, _, _, best => best
  | fuel + 1, t, T, k, best =>
    if t.pc < P.numSlots ∧ cleanStep P (P.getSlot t.pc) t T = true then
      match cstepOp M P (P.getSlot t.pc) t T with
      | none => best
      | some (t', T') =>
        cleanTrace M P fuel t' T' (k + 1) (if t'.frames.isEmpty then (k + 1, t', T') else best)
    else best

/-- A snapshot-resume specialization: skip `steps` clean prefix steps, enter the residual
    `spec.prog` in `state` (with the call's own input and compute budget, see `resumeState`). -/
structure ResumeSpec where
  ok    : Bool
  steps : Nat
  state : VmState
  marks : Marks
  spec  : SpecResult
  deriving Inhabited

/-- Environment at the resume point. -/
def resumeEnv (env : SlotEnv) (tj : VmState) (Tj : Marks) : SlotEnv :=
  { env with template := tj, marks := Tj }

def specializeResume (M : SysModel) (env : SlotEnv) (P : PackedIrProg) : ResumeSpec :=
  let (j, _, _) := cleanTrace M P env.maxSteps env.template env.marks 0 (0, env.template, env.marks)
  match cleanRun M P j env.template env.marks with
  | none => ⟨false, 0, env.template, env.marks, default⟩
  | some (tj, Tj) =>
    let spec := specialize M (resumeEnv env tj Tj) (resumeBase P tj.pc)
    ⟨spec.callxFree && decide (tj.regs.size ≤ 256) && (resumeBase P tj.pc).isLeader tj.pc,
      j, tj, Tj, spec⟩

/-- Re-validate a resume specialization for a new frozen image: recompute the snapshot (`j`
    clean steps) and replay the residual's prefix from it. Returns the new snapshot. -/
def recertifyResume (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (old : ResumeSpec) :
    Option VmState :=
  match cleanRun M P old.steps env.template env.marks with
  | none => none
  | some (tj, Tj) =>
    if tj.pc = old.state.pc ∧ tj.regs.size ≤ 256 ∧
        recertify M (resumeEnv env tj Tj) (resumeBase P tj.pc) old.spec.prog old.spec.keep
          true = true
    then some tj else none

theorem subOnes_pos (c : Int64) : ∀ (j k : Nat), (j : Int) ≤ c.toInt → k < j →
    (subOnes k c).toInt = c.toInt - k
  | _, 0, _, _ => by simp [subOnes]
  | j, k + 1, hj, hk => by
    have ih := subOnes_pos c j k hj (by omega)
    have hlo : (-2 ^ 63 : Int) ≤ c.toInt := Int64.le_toInt c
    have hhi : c.toInt < 2 ^ 63 := Int64.toInt_lt c
    show (subOnes k c - 1).toInt = c.toInt - ((k + 1 : Nat) : Int)
    rw [Int64.toInt_sub, ih]
    have h1 : (1 : Int64).toInt = 1 := rfl
    rw [h1]
    have : Int.bmod (c.toInt - (k : Int) - 1) (2 ^ 64) = c.toInt - (k : Int) - 1 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [this]
    omega

/-- The budget condition a host checks before resuming: the call can pay for the skipped
    steps. -/
theorem budget_covers (c : Int64) (j : Nat) (h : (j : Int) ≤ c.toInt) :
    ∀ k, k < j → ¬ subOnes k c ≤ 0 := by
  intro k hk hle
  have hv := subOnes_pos c j k h hk
  have : (subOnes k c).toInt ≤ (0 : Int64).toInt := Int64.le_iff_toInt_le.mp hle
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [hv, h0] at this
  omega

/-- **Snapshot resume, end to end.** Let `rs = specializeResume M env P` with `rs.ok`. For
    every call `st` matching the environment whose compute budget is at least `rs.steps`,
    entering the residual `rs.spec.prog` in `resumeState st rs.state rs.steps` gives, at every
    fuel `n`, the outcome of the original program on `st` at fuel `rs.steps + n`. -/
theorem specializeResume_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hclean : env.marks.Clean) (hok : (specializeResume M env P).ok = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st)
    (hcu : ((specializeResume M env P).steps : Int) ≤ st.cu.toInt) (n : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (specializeResume M env P).spec.prog sys n
        (resumeState st (specializeResume M env P).state (specializeResume M env P).steps))
      (packedSemantics.runFuel P sys ((specializeResume M env P).steps + n) st) := by
  revert hok hcu
  unfold specializeResume
  generalize cleanTrace M P env.maxSteps env.template env.marks 0 (0, env.template, env.marks) = tr
  obtain ⟨j, tb, Tb⟩ := tr
  dsimp only
  cases hrun : cleanRun M P j env.template env.marks with
  | none => intro hok; exact absurd hok (by simp)
  | some r =>
    obtain ⟨tj, Tj⟩ := r
    dsimp only
    intro hok hcu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hfree, hsz⟩, _⟩ := hok
    obtain ⟨hmatch, hruns⟩ := snapshotResume_sound M P sys env.marks hclean j env.template tj Tj
      hrun hsz st hm (budget_covers st.cu j hcu)
    obtain ⟨hag, hsound⟩ := specialize_callxFree M (resumeEnv env tj Tj) (resumeBase P tj.pc) hfree
    have h1 := hsound sys hM hsys (resumeState st tj j) hmatch n
    have h2 := resumeBase_run P tj.pc hag sys n (resumeState st tj j)
    have h3 : packedSemantics.runFuel P sys n (resumeState st tj j) =
        packedSemantics.runFuel P sys (j + n) st := (hruns n).symm
    rw [← h3]
    exact OutcomeObsEq.trans h1 h2

/-! ## 8. Envelope facts: which syscalls a call can still make -/

/-- The cross-program invocation syscalls (`sol_invoke_signed_rust`, `sol_invoke_signed_c`). -/
def isCpiHash (h : UInt32) : Bool := h == 0xd7449092 || h == 0xa22b9c85

/-- **Handler independence of the original program on an envelope.** If the residual contains
    no syscall from `D` and no indirect call (`factScan D`), then on every matching call the
    *original* program's outcome does not depend on what the handlers for `D` do. `sys` and
    `sys'` are any two handlers that agree outside `D`; the model must not answer hashes in
    `D`. With `D = isCpiHash` this says: under this envelope the program is a leaf, it never
    invokes another program. -/
theorem envelope_independent (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (D : UInt32 → Bool)
    (hfree : (specialize M env P).callxFree = true)
    (hscan : factScan D (specializeProg M env P) = true)
    (hMD : ∀ hash t T, D hash = true → M hash t T = none)
    (sys sys' : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys)
    (hsys' : SyscallPcWf sys') (hsame : ∀ h, D h = false → sys' h = sys h)
    (st : VmState) (hm : env.Matches st) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st) := by
  have hM' : M.Sound sys' := hM.agree D hMD hsame
  have h1 := specializeProg_sound_callxFree M env P sys' hM' hsys' st hm hfree fuel
  have h2 := syscall_independent D (specializeProg M env P) hscan sys sys' hsame fuel st
  have h3 := specializeProg_sound_callxFree M env P sys hM hsys st hm hfree fuel
  exact OutcomeObsEq.trans (OutcomeObsEq.symm h1) (OutcomeObsEq.trans h2 h3)

theorem builtinModel_cpi_none (c : SyscallCfg) (hash : UInt32) (t : VmState) (T : Marks)
    (hD : isCpiHash hash = true) : builtinModel c hash t T = none := by
  have hh : hash = 0xd7449092 ∨ hash = 0xa22b9c85 := by
    simpa [isCpiHash] using hD
  rcases hh with rfl | rfl <;> rfl

/-- Facts about one envelope computed from its residual. `cpiFree` and `syscallFree` are the
    verified checks `factScan`; the rest is descriptive. -/
structure ResidualFacts where
  /-- No cross-program invocation and no indirect call remains: `envelope_independent`
      applies with `D = isCpiHash`. -/
  cpiFree      : Bool
  /-- No syscall and no indirect call remains. -/
  syscallFree  : Bool
  /-- Template steps evaluated ahead of time (snapshot steps plus residual prefix). -/
  prefixSteps  : Nat
  /-- Distinct syscall hashes of live residual slots. -/
  liveSyscalls : Array UInt32
  deriving Inhabited

def liveSyscallsLoop (R : PackedIrProg) (live : BitSet) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | n + 1, acc =>
    let acc :=
      if live.test n then
        match R.getSlot n with
        | .callSyscall h => if acc.contains h then acc else acc.push h
        | _ => acc
      else acc
    liveSyscallsLoop R live n acc

def residualFacts (res : SpecResult) (skipped : Nat) : ResidualFacts :=
  { cpiFree := res.callxFree && factScan isCpiHash res.prog
    syscallFree := res.callxFree && factScan (fun _ => true) res.prog
    prefixSteps := skipped + res.steps
    liveSyscalls := liveSyscallsLoop res.prog res.keep res.prog.numSlots #[] }

#trjitt_verify_axioms certifyStatic_sound
#trjitt_verify_axioms residual_sound_callxFree
#trjitt_verify_axioms residual_sound
#trjitt_verify_axioms specializeProg_sound
#trjitt_verify_axioms specializeProg_sound_callxFree
#trjitt_verify_axioms recertify_sound_callxFree
#trjitt_verify_axioms recertify_sound
#trjitt_verify_axioms resumeBase_run
#trjitt_verify_axioms budget_covers
#trjitt_verify_axioms specializeResume_sound
#trjitt_verify_axioms envelope_independent
#trjitt_verify_axioms builtinModel_cpi_none

end Trjitt.Ir.SlotSpecialize
