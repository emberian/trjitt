import Trjitt.AxiomGate
import Trjitt.Ir.DirectEntries
import Trjitt.Ir.SlotSpecCert

/-!
# Assured per-slot partial evaluation (`Trjitt.Ir.SlotSpecialize`)

During one slot most of a program's initial state is frozen: registers at entry, the stack and
heap image, `.rodata`, and every input byte that is not per-call data (account count, keys,
owners, flags, mint and pool headers, the instruction discriminator). A `SlotEnv` holds that
frozen image as a concrete *template* state plus *marks* on the registers and bytes that vary
per call.

`specialize env P` partially evaluates `P` on the template:

1. it executes the template with marker tracking for as long as control flow, access
   addresses and faults depend on frozen values only (`SlotSpec.cstepOp`);
2. it computes the set of slots reachable from the end of that prefix;
3. it writes a residual program of identical layout in which every conditional branch the
   prefix always resolved the same way is an unconditional jump, and every slot reachable
   neither by the prefix nor after it is a one-unit no-op;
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

open Trjitt.Sbpf Trjitt.Backend Trjitt.Ir.SlotSpec

/-! ## 1. Slot environments -/

/-- Frozen per-slot image: a concrete template state and the marks of what varies per call. -/
structure SlotEnv where
  template : VmState
  marks    : Marks
  maxSteps : Nat := 4096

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

/-- Visited pcs and branch decisions of the template prefix. -/
structure Trace where
  steps : Nat
  path  : BitSet
  dec   : ByteArray
  deriving Inhabited

def traceLoop (B : PackedIrProg) : Nat → VmState → Marks → BitSet → ByteArray → Nat → Trace
  | 0, _, _, path, dec, k => ⟨k, path, dec⟩
  | fuel + 1, t, T, path, dec, k =>
    let pc := t.pc
    if pc < B.numSlots then
      let op := B.getSlot pc
      let o := branchOutcome op t
      match cstepOp B op t T with
      | none => ⟨k, path, dec⟩
      | some (t', T') => traceLoop B fuel t' T' (path.set pc) (mergeDec dec pc o) (k + 1)
    else ⟨k, path, dec⟩

/-- The template state and marks after `n` prefix steps. -/
def replay (B : PackedIrProg) : Nat → VmState → Marks → Option (VmState × Marks)
  | 0, t, T => some (t, T)
  | n + 1, t, T =>
    if t.pc < B.numSlots then
      match cstepOp B (B.getSlot t.pc) t T with
      | none => none
      | some (t', T') => replay B n t' T'
    else none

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

/-- Residual slot for `pc`: kept slots unchanged; prefix-only branches with one outcome become
    jumps; slots outside both the prefix and the kept set become one-unit no-ops. -/
def buildLoop (B : PackedIrProg) (S path : BitSet) (dec : ByteArray) :
    Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, R => R
  | n + 1, pc, R =>
    let R :=
      if S.test pc then R
      else if path.test pc then
        let d := dec.get! pc
        if d == 1 || d == 2 then
          match B.getSlot pc with
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            R.setSlot pc (.ja (if d == 1 then off else 0))
          | _ => R
        else R
      else
        match B.getSlot pc with
        | .empty | .lddw _ _ => R
        | _ => R.setSlot pc (.nop 1)
    buildLoop B S path dec n (pc + 1) R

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
  /-- Certified template prefix length (steps, one compute unit each). -/
  steps     : Nat
  /-- Kept set: slots reachable after the prefix. -/
  keep      : BitSet
  /-- Slots executed by the prefix. -/
  path      : BitSet
  deriving Inhabited

def specialize (env : SlotEnv) (P : PackedIrProg) : SpecResult :=
  let tr := traceLoop P env.maxSteps env.template env.marks (BitSet.empty P.numSlots)
    (zeroByteArray P.numSlots) 0
  match replay P tr.steps env.template env.marks with
  | none => ⟨P, false, false, 0, BitSet.empty 0, BitSet.empty 0⟩
  | some (tk, _) =>
    let seeds := tk.frames.foldl (fun acc f => acc.push f.returnPc) (#[].push tk.pc)
    let S := closureLoop P (2 * P.numSlots + seeds.size + 1) seeds (BitSet.empty P.numSlots)
    let ns := (buildLoop P S tr.path tr.dec P.numSlots 0 P).slots
    if noKeptCallx P S then
      if certifyStatic P ns S && certPrefix P { P with slots := ns } S tr.steps env.template env.marks
      then ⟨{ P with slots := ns }, true, true, tr.steps, S, tr.path⟩
      else ⟨P, false, false, 0, BitSet.empty 0, BitSet.empty 0⟩
    else
      let B := baseOf P env.template.pc
      if certifyStatic B ns S && certPrefix B { B with slots := ns } S tr.steps env.template env.marks
      then ⟨{ B with slots := ns }, true, false, tr.steps, S, tr.path⟩
      else ⟨P, false, false, 0, BitSet.empty 0, BitSet.empty 0⟩

/-- The residual program of `P` for the slot environment `env`. -/
def specializeProg (env : SlotEnv) (P : PackedIrProg) : PackedIrProg :=
  (specialize env P).prog

/-- Re-validate an existing residual `R` with kept set `S` for a new environment of the same
    program: only the prefix is replayed. `callxFree` is the mode `R` was produced in. -/
def recertify (env : SlotEnv) (P R : PackedIrProg) (S : BitSet) (steps : Nat)
    (callxFree : Bool) : Bool :=
  certPrefix (if callxFree then P else baseOf P env.template.pc) R S steps env.template env.marks

/-! ## 6. Soundness -/

/-- Residual with no kept indirect call: exchangeable for `P` on every matching state. -/
theorem residual_sound_callxFree (P : PackedIrProg) (ns : ByteArray) (S : BitSet)
    (hstatic : certifyStatic P ns S = true) (hfree : noKeptCallx P S = true)
    (k : Nat) (t : VmState) (T : Marks)
    (hprefix : certPrefix P { P with slots := ns } S k t T = true)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (st : VmState) (hm : PrefixRel T st t)
    (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel { P with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  certified_sim_warm P _ S (certifyStatic_sound P ns S hstatic) (noKeptCallx_spec P S hfree)
    sys hsys k t T hprefix st hm fuel

/-- Residual that lands indirect calls only at `e`: exchangeable for `P` on every matching
    state whose run enters `e` once. -/
theorem residual_sound (P : PackedIrProg) (e : Nat) (ns : ByteArray) (S : BitSet)
    (hstatic : certifyStatic (baseOf P e) ns S = true)
    (k : Nat) (t : VmState) (T : Marks)
    (hprefix : certPrefix (baseOf P e) { baseOf P e with slots := ns } S k t T = true)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (st : VmState) (hm : PrefixRel T st t)
    (honce : EntryOnce P sys st e) (fuel : Nat) :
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
    (certified_sim (baseOf P e) _ S e hc (baseOf_landing P e) sys hsys k t T hprefix st hm hnb fuel)
    (hbase fuel)

/-- **Soundness of per-slot partial evaluation.** For every state `st` matching the slot
    environment whose run enters the template pc once, the specialized program and the original
    program produce the same outcome at every fuel: same halt code, pc, remaining compute
    units, call stack and memory, and the same `r0` on success. -/
theorem specializeProg_sound (env : SlotEnv) (P : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (honce : EntryOnce P sys st env.template.pc) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) := by
  unfold specializeProg specialize
  dsimp only
  split
  · exact OutcomeObsEq.refl _
  · split
    · rename_i hfree
      split
      · rename_i hcert
        simp only [Bool.and_eq_true] at hcert
        exact residual_sound_callxFree P _ _ hcert.1 hfree _ env.template env.marks hcert.2 sys
          hsys st hm fuel
      · exact OutcomeObsEq.refl _
    · split
      · rename_i hcert
        simp only [Bool.and_eq_true] at hcert
        exact residual_sound P env.template.pc _ _ hcert.1 _ env.template env.marks hcert.2 sys
          hsys st hm honce fuel
      · exact OutcomeObsEq.refl _

/-- When no indirect call is reachable after the prefix, the guarantee needs no premise on the
    run: matching the environment is enough. -/
theorem specializeProg_sound_callxFree (env : SlotEnv) (P : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (hfree : (specialize env P).callxFree = true) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st) := by
  unfold specializeProg
  revert hfree
  unfold specialize
  dsimp only
  split
  · intro _; exact OutcomeObsEq.refl _
  · split
    · rename_i hno
      split
      · rename_i hcert
        intro _
        simp only [Bool.and_eq_true] at hcert
        exact residual_sound_callxFree P _ _ hcert.1 hno _ env.template env.marks hcert.2 sys
          hsys st hm fuel
      · intro _; exact OutcomeObsEq.refl _
    · split
      · intro hf; exact absurd hf (by simp)
      · intro _; exact OutcomeObsEq.refl _

/-- Re-certification transfers the guarantee of a certified call-free residual to a new
    environment. -/
theorem recertify_sound_callxFree (env : SlotEnv) (P : PackedIrProg) (ns : ByteArray) (S : BitSet)
    (steps : Nat) (hstatic : certifyStatic P ns S = true) (hfree : noKeptCallx P S = true)
    (hre : recertify env P { P with slots := ns } S steps true = true)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel { P with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  residual_sound_callxFree P ns S hstatic hfree steps env.template env.marks hre sys hsys st hm fuel

/-- Re-certification for a residual that lands indirect calls only at the template pc. -/
theorem recertify_sound (env : SlotEnv) (P : PackedIrProg) (ns : ByteArray) (S : BitSet)
    (steps : Nat)
    (hstatic : certifyStatic (baseOf P env.template.pc) ns S = true)
    (hre : recertify env P { baseOf P env.template.pc with slots := ns } S steps false = true)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (honce : EntryOnce P sys st env.template.pc) (fuel : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel { baseOf P env.template.pc with slots := ns } sys fuel st)
      (packedSemantics.runFuel P sys fuel st) :=
  residual_sound P env.template.pc ns S hstatic steps env.template env.marks hre sys hsys st hm
    honce fuel

/-- The specialized program keeps the layout of the original. -/
theorem specializeProg_numSlots (env : SlotEnv) (P : PackedIrProg) :
    (specializeProg env P).numSlots = P.numSlots := by
  unfold specializeProg specialize
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · split <;> rfl

#trjitt_verify_axioms certifyStatic_sound
#trjitt_verify_axioms residual_sound_callxFree
#trjitt_verify_axioms residual_sound
#trjitt_verify_axioms specializeProg_sound
#trjitt_verify_axioms specializeProg_sound_callxFree
#trjitt_verify_axioms recertify_sound_callxFree
#trjitt_verify_axioms recertify_sound

end Trjitt.Ir.SlotSpecialize
