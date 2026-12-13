/-
  Trjitt.Pass.Contract
  The single syscall contract and the uniform verified interface of every IR → IR pass.

  * `SyscallPcWf` is the one syscall contract every pass states its soundness against: a
    continuing syscall preserves the 11-register file, `pc`, and the call stack. It is proved
    here for `defaultSyscallHandler` and `solanaBuiltinSyscallHandler`.
  * `EntryState prog st` is the class of initial states the passes are sound from: a full register
    file, `pc` at `prog.entryPc`, and an empty call stack.
  * `VerifiedIrPass` packages a pass with the one invariant composition needs (it fixes
    `entryPc`) and its soundness from entry states under `SyscallPcWf`. `compose` and the list
    fold `seq` are proved once; a pipeline is a list of instances and costs no composition proof.

  ## Why run-level soundness from entry states, not a step-level forward simulation

  A step-level interface (a relation `R` on `IrState`s preserved by `stepIr` with exact CU
  accounting) composes by relation composition, but only once every pass is phrased with the same
  stuttering discipline, and the passes do not share one:
  - `windowedRce` / `dynamicFrame` / `elimIdentities` are lockstep (`SameVmStep`, equal steps);
  - `fuseCmpBranch` replaces two source steps by one `contFused2` step of fuel weight 2, and its
    relation is equality up to a dead register (`EqExcept`) that depends on the `pc`;
  - `normalizeAffineMemOrigins` carries an origin table valid only on leader-reachable `pc`s;
  - `corpusSuperoptPass` collapses shift pairs into a 2-CU `nop` slot (target stutters);
  - `spillForward` carries a register cache over single-predecessor extended blocks.
  A common step interface would therefore be a weighted-stutter simulation whose run-level
  consequence must still be derived for every fuel boundary, and its composition lemma is exactly
  the transitivity of `OutcomeObsEq` used below. Every pass already proves the run-level statement,
  `OutcomeObsEq` is a preorder (`refl`, `trans`), and the only thing a composition has to
  transport is the precondition on the initial state. Stated over `EntryState`, that precondition
  is transported by a pass exactly when the pass fixes `entryPc`, so the interface asks each pass
  for one local fact (`entryPc_eq`, `rfl` or a case split for every pass in the tree) plus its own
  theorem, and composition is generic.

  Context-free passes (sound from every state with a full register file, under any
  register-preserving handler) also satisfy `LocallySound`, which composes the same way; the
  untrusted pass-schedule algebra in `SpeculativeTrace` uses it to keep its all-states theorems.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.Peephole
import Trjitt.Pass.Pipeline
import Trjitt.SvmSyscalls

namespace Trjitt.Pass.Contract

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.WindowedRce
open Trjitt.Pass.DynamicFrame
open Trjitt.Pass.Pipeline
open Trjitt.SvmSyscalls

/-! ## 1. The syscall contract -/

/-- The syscall contract of every verified IR pass: any continuing syscall preserves the
    11-register file, `pc`, and the call stack `frames`. -/
def SyscallPcWf (sys : SyscallHandler) : Prop :=
  ∀ hash st st', RegsWf st → sys hash st = .cont st' →
    RegsWf st' ∧ st'.pc = st.pc ∧ st'.frames = st.frames

theorem SyscallPcWf.toSyscallWf {sys : SyscallHandler} (h : SyscallPcWf sys) : SyscallWf sys :=
  fun hash st st' hwf hs => (h hash st st' hwf hs).1

theorem SyscallPcWf.pc_frames {sys : SyscallHandler} (h : SyscallPcWf sys) :
    ∀ (hash : UInt32) (st st' : VmState), RegsWf st → sys hash st = .cont st' →
      st'.pc = st.pc ∧ st'.frames = st.frames :=
  fun hash st st' hwf hs => (h hash st st' hwf hs).2

theorem SyscallPcWf.mk {sys : SyscallHandler} (hregs : SyscallWf sys)
    (hpc : ∀ (hash : UInt32) (st st' : VmState), RegsWf st → sys hash st = .cont st' →
      st'.pc = st.pc ∧ st'.frames = st.frames) : SyscallPcWf sys :=
  fun hash st st' hwf hs => ⟨hregs hash st st' hwf hs, hpc hash st st' hwf hs⟩

/-- `defaultSyscallHandler` never continues, so it satisfies the contract vacuously. -/
theorem defaultSyscallHandler_pcWf : SyscallPcWf defaultSyscallHandler :=
  fun _ _ _ _ h => nomatch h

private theorem consumeCu_pc_frames {st st1 : VmState} {cost : UInt64}
    (h : consumeCu st cost = some st1) : st1.pc = st.pc ∧ st1.frames = st.frames := by
  unfold consumeCu at h
  split at h
  · cases h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩

private theorem handleSysvarSyscall_pc_frames (hash : UInt32) (st st' : VmState)
    (hsys : handleSysvarSyscall hash st = .cont st') :
    st'.pc = st.pc ∧ st'.frames = st.frames := by
  unfold handleSysvarSyscall at hsys
  dsimp only at hsys
  split at hsys
  · cases hc : consumeCu st 124 with
    | none => simp only [hc] at hsys; cases hsys
    | some st1 =>
      simp only [hc] at hsys
      split at hsys
      · cases hsys
      · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultRentInMem with
        | none => simp only [hw] at hsys; cases hsys
        | some mem' =>
          simp only [hw] at hsys; injection hsys with hsys; subst hsys
          exact consumeCu_pc_frames (st1 := st1) hc
  · split at hsys
    · cases hc : consumeCu st 140 with
      | none => simp only [hc] at hsys; cases hsys
      | some st1 =>
        simp only [hc] at hsys
        split at hsys
        · cases hsys
        · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultClockBytes with
          | none => simp only [hw] at hsys; cases hsys
          | some mem' =>
            simp only [hw] at hsys; injection hsys with hsys; subst hsys
            exact consumeCu_pc_frames (st1 := st1) hc
    · split at hsys
      · cases hc : consumeCu st (100 + memOpCuCost (st.getReg 4)) with
        | none => simp only [hc] at hsys; cases hsys
        | some st1 =>
          simp only [hc] at hsys
          split at hsys
          · cases hsys
          · cases hr : readGuestSlice st1.mem (st.getReg 1) 32 with
            | none => simp only [hr] at hsys; cases hsys
            | some idBytes =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              · split at hsys
                · injection hsys with hsys; subst hsys
                  exact consumeCu_pc_frames (st1 := st1) hc
                · split at hsys
                  · injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
                  · cases hw : writeGuestSlice st1.mem (st.getReg 2)
                      ((lookupSysvarBytes idBytes).extract (st.getReg 3).toNat (st.getReg 3 + st.getReg 4).toNat) with
                    | none => simp only [hw] at hsys; cases hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      exact consumeCu_pc_frames (st1 := st1) hc
      · cases hsys

private theorem solanaBuiltinSyscallHandler_pc_frames (hash : UInt32) (st st' : VmState)
    (hsys : solanaBuiltinSyscallHandler hash st = .cont st') :
    st'.pc = st.pc ∧ st'.frames = st.frames := by
  unfold solanaBuiltinSyscallHandler at hsys
  dsimp only at hsys
  split at hsys
  · cases hsys
  · split at hsys
    · cases hc : consumeCu st (st.getReg 2) <;> simp [hc] at hsys
    · split at hsys
      · cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
        | none => simp [hc] at hsys
        | some st1 =>
          simp only [hc] at hsys
          cases hr : readGuestSlice st1.mem (st.getReg 1) (st.getReg 2) with
          | none => simp [hr] at hsys
          | some _ =>
            simp only [hr] at hsys; injection hsys with hsys; subst hsys
            exact consumeCu_pc_frames (st1 := st1) hc
      · split at hsys
        · cases hc : consumeCu st 100 with
          | none => simp [hc] at hsys
          | some st1 =>
            simp only [hc] at hsys; injection hsys with hsys; subst hsys
            exact consumeCu_pc_frames (st1 := st1) hc
        · split at hsys
          · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
            | none => simp [hc] at hsys
            | some st1 =>
              simp only [hc] at hsys
              split at hsys
              · cases hsys
              · cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
          · split at hsys
            · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
              | none => simp [hc] at hsys
              | some st1 =>
                simp only [hc] at hsys
                cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
            · split at hsys
              · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                | none => simp [hc] at hsys
                | some st1 =>
                  simp only [hc] at hsys
                  cases hf : fillGuestSlice st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 with
                  | none => simp [hf] at hsys
                  | some mem' =>
                    simp only [hf] at hsys; injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
              · split at hsys
                · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                  | none => simp [hc] at hsys
                  | some st1 =>
                    simp only [hc] at hsys
                    cases hr1 : readGuestSlice st1.mem (st.getReg 1) (st.getReg 3) with
                    | none => simp [hr1] at hsys
                    | some s1 =>
                      simp only [hr1] at hsys
                      cases hr2 : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                      | none => simp [hr2] at hsys
                      | some s2 =>
                        simp only [hr2] at hsys
                        cases hs : st1.mem.store .b4 (st.getReg 4) (compareBytesDiff s1 s2 (st.getReg 3).toNat).toUInt32.toUInt64 with
                        | none => simp [hs] at hsys
                        | some mem' =>
                          simp only [hs] at hsys; injection hsys with hsys; subst hsys
                          exact consumeCu_pc_frames (st1 := st1) hc
                · exact handleSysvarSyscall_pc_frames hash st st' hsys

/-- Every continuing invocation of `solanaBuiltinSyscallHandler` preserves the register file,
    `pc`, and `frames`. -/
theorem solanaBuiltinSyscallHandler_pcWf : SyscallPcWf solanaBuiltinSyscallHandler :=
  SyscallPcWf.mk solanaBuiltinSyscallHandler_wf
    (fun hash st st' _ hs => solanaBuiltinSyscallHandler_pc_frames hash st st' hs)

/-! ## 2. Entry states -/

/-- The initial states a pass is sound from: full register file, `pc` at the program entry, and an
    empty call stack. -/
structure EntryState (prog : IrProg) (st : VmState) : Prop where
  regsWf : RegsWf st
  pc     : st.pc = prog.entryPc
  frames : st.frames = #[]

/-- Entry states transport along any program map that fixes `entryPc`. -/
theorem EntryState.transport {prog prog' : IrProg} {st : VmState}
    (h : prog'.entryPc = prog.entryPc) (hst : EntryState prog st) : EntryState prog' st :=
  ⟨hst.regsWf, hst.pc.trans h.symm, hst.frames⟩

/-! ## 3. The verified pass interface -/

/-- A verified IR → IR pass: it fixes `entryPc` (the invariant that lets passes compose) and
    preserves the observable outcome (`OutcomeObsEq`: exit code, `pc`, exact remaining CU,
    `frames`, `mem`, and `r0` on `.ok`) of every run from an entry state, under the syscall
    contract `SyscallPcWf`. -/
structure VerifiedIrPass where
  name       : String
  run        : IrProg → IrProg
  entryPc_eq : ∀ prog, (run prog).entryPc = prog.entryPc
  sound      : ∀ (prog : IrProg) (sys : SyscallHandler), SyscallPcWf sys →
    ∀ (fuel : Nat) (st : VmState), EntryState prog st →
      OutcomeObsEq (runIrFuel (run prog) sys fuel st) (runIrFuel prog sys fuel st)

namespace VerifiedIrPass

/-- The identity pass. -/
def id : VerifiedIrPass where
  name       := "id"
  run        := fun p => p
  entryPc_eq := fun _ => rfl
  sound      := fun _ _ _ _ _ _ => OutcomeObsEq.refl _

/-- Sequential composition: run `p`, then `q`. -/
def compose (p q : VerifiedIrPass) : VerifiedIrPass where
  name       := s!"{p.name} >>> {q.name}"
  run        := fun prog => q.run (p.run prog)
  entryPc_eq := fun prog => (q.entryPc_eq (p.run prog)).trans (p.entryPc_eq prog)
  sound      := fun prog sys hsys fuel st hst =>
    (q.sound (p.run prog) sys hsys fuel st (hst.transport (p.entryPc_eq prog))).trans
      (p.sound prog sys hsys fuel st hst)

/-- A pipeline: the passes of `ps`, left to right. -/
def seq (ps : List VerifiedIrPass) : VerifiedIrPass :=
  ps.foldr compose id

@[simp] theorem seq_nil : seq [] = id := rfl

@[simp] theorem seq_cons (p : VerifiedIrPass) (ps : List VerifiedIrPass) :
    seq (p :: ps) = compose p (seq ps) := rfl

theorem seq_run_append (ps qs : List VerifiedIrPass) (prog : IrProg) :
    (seq (ps ++ qs)).run prog = (seq qs).run ((seq ps).run prog) := by
  induction ps generalizing prog with
  | nil => rfl
  | cons p ps ih => exact ih (p.run prog)

/-- Feature-gated pass: run `p` only when `pred` holds of the input program. -/
def cond (pred : IrProg → Bool) (p : VerifiedIrPass) : VerifiedIrPass where
  name       := s!"cond({p.name})"
  run        := fun prog => if pred prog then p.run prog else prog
  entryPc_eq := fun prog => by
    by_cases hp : pred prog = true
    · simp only [hp, ↓reduceIte]; exact p.entryPc_eq prog
    · simp only [hp]; rfl
  sound      := fun prog sys hsys fuel st hst => by
    by_cases hp : pred prog = true
    · simp only [hp, ↓reduceIte]; exact p.sound prog sys hsys fuel st hst
    · simp only [hp]; exact OutcomeObsEq.refl _

/-- `p` applied `k` times. -/
def repeatN (k : Nat) (p : VerifiedIrPass) : VerifiedIrPass :=
  seq (List.replicate k p)

/-- Soundness from an initial `VmState` given by its components. -/
theorem sound_at (p : VerifiedIrPass) (prog : IrProg) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (p.run prog) sys fuel st) (runIrFuel prog sys fuel st) :=
  p.sound prog sys hsys fuel st ⟨hwf, hentry, hframes⟩

/-- End-to-end against the sBPF reference semantics: lift, then run `p`. -/
theorem sound_liftSbpf (p : VerifiedIrPass) (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runIrFuel (p.run (liftSbpf prog)) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  rw [← liftSbpf_exact prog sys fuel st]
  exact p.sound_at (liftSbpf prog) hsys fuel st hwf hentry hframes

end VerifiedIrPass

/-! ## 4. Context-free passes -/

/-- Soundness from every state with a full register file, under any register-preserving syscall
    handler. Stronger than `VerifiedIrPass.sound`; holds for passes that do not depend on the
    control-flow context of the entry point. -/
def LocallySound (run : IrProg → IrProg) : Prop :=
  ∀ (prog : IrProg) (sys : SyscallHandler), SyscallWf sys →
    ∀ (fuel : Nat) (st : VmState), RegsWf st →
      OutcomeObsEq (runIrFuel (run prog) sys fuel st) (runIrFuel prog sys fuel st)

theorem LocallySound.of_eq {run : IrProg → IrProg}
    (h : ∀ prog sys fuel st, runIrFuel (run prog) sys fuel st = runIrFuel prog sys fuel st) :
    LocallySound run :=
  fun prog sys _ fuel st _ => OutcomeObsEq.of_eq (h prog sys fuel st)

/-- A context-free pass as a `VerifiedIrPass`. -/
def VerifiedIrPass.ofLocal (name : String) (run : IrProg → IrProg)
    (entryPc_eq : ∀ prog, (run prog).entryPc = prog.entryPc) (h : LocallySound run) :
    VerifiedIrPass where
  name       := name
  run        := run
  entryPc_eq := entryPc_eq
  sound      := fun prog sys hsys fuel st hst => h prog sys hsys.toSyscallWf fuel st hst.regsWf

theorem LocallySound.id : LocallySound VerifiedIrPass.id.run :=
  fun _ _ _ _ _ _ => OutcomeObsEq.refl _

theorem LocallySound.compose {p q : VerifiedIrPass} (hp : LocallySound p.run)
    (hq : LocallySound q.run) : LocallySound (VerifiedIrPass.compose p q).run :=
  fun prog sys hsys fuel st hwf =>
    (hq (p.run prog) sys hsys fuel st hwf).trans (hp prog sys hsys fuel st hwf)

theorem LocallySound.seq {ps : List VerifiedIrPass} (h : ∀ p ∈ ps, LocallySound p.run) :
    LocallySound (VerifiedIrPass.seq ps).run := by
  induction ps with
  | nil => exact LocallySound.id
  | cons p ps ih =>
    exact LocallySound.compose (h p (List.mem_cons_self ..))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem LocallySound.cond (pred : IrProg → Bool) {p : VerifiedIrPass} (hp : LocallySound p.run) :
    LocallySound (VerifiedIrPass.cond pred p).run := by
  intro prog sys hsys fuel st hwf
  by_cases hc : pred prog = true
  · simp only [VerifiedIrPass.cond, hc, ↓reduceIte]; exact hp prog sys hsys fuel st hwf
  · simp only [VerifiedIrPass.cond, hc]; exact OutcomeObsEq.refl _

theorem LocallySound.repeatN (k : Nat) {p : VerifiedIrPass} (hp : LocallySound p.run) :
    LocallySound (VerifiedIrPass.repeatN k p).run :=
  LocallySound.seq fun _ hq => (List.eq_of_mem_replicate hq) ▸ hp

/-! ## 5. Entry-PC preservation of the base passes -/

theorem elimIdentities_entryPc (prog : IrProg) :
    (elimIdentities prog).entryPc = prog.entryPc := rfl

private theorem tryFuseAt_entryPc (prog : IrProg) (idx : Nat) {p' : IrProg}
    (h : tryFuseAt prog idx = some p') : p'.entryPc = prog.entryPc := by
  unfold tryFuseAt at h
  split at h
  · cases h0 : prog.ops[idx]! with
    | none => simp [h0] at h
    | some o0 =>
      cases h1 : prog.ops[idx + 1]! with
      | none => simp [h0, h1] at h
      | some o1 =>
        simp only [h0, h1] at h
        cases hf : tryFusePair prog.ops idx o0 o1 with
        | none => simp [hf] at h
        | some pr =>
          simp only [hf, Option.some.injEq] at h
          subst h; rfl
  · cases h

private theorem fuseCmpBranchAux_entryPc : ∀ (k : Nat) (prog : IrProg),
    (fuseCmpBranchAux k prog).entryPc = prog.entryPc
  | 0, _ => rfl
  | k + 1, prog => by
    simp only [fuseCmpBranchAux]
    rw [fuseCmpBranchAux_entryPc k]
    cases h : tryFuseAt prog k with
    | none => rfl
    | some p' => exact tryFuseAt_entryPc prog k h

theorem fuseCmpBranch_entryPc (prog : IrProg) :
    (fuseCmpBranch prog).entryPc = prog.entryPc :=
  fuseCmpBranchAux_entryPc prog.ops.size prog

theorem peephole_entryPc (prog : IrProg) :
    (peephole prog).entryPc = prog.entryPc := by
  unfold peephole
  rw [fuseCmpBranch_entryPc, elimIdentities_entryPc]

theorem windowedRce_entryPc (prog : IrProg) :
    (windowedRce prog).entryPc = prog.entryPc := rfl

theorem dynamicFrame_entryPc (prog : IrProg) :
    (dynamicFrame prog).entryPc = prog.entryPc := by
  unfold dynamicFrame
  split <;> rfl

theorem optimizeIr_entryPc (prog : IrProg) :
    (optimizeIr prog).entryPc = prog.entryPc := by
  unfold optimizeIr
  rw [dynamicFrame_entryPc, windowedRce_entryPc, peephole_entryPc]

/-! ## 6. Base pass instances -/

namespace VerifiedIrPass

/-- Identity ALU64 / endian elimination (`IrOp.nop 1`). -/
def elimIdentities : VerifiedIrPass :=
  ofLocal "elimIdentities" Trjitt.Pass.Peephole.elimIdentities elimIdentities_entryPc
    (LocallySound.of_eq elimIdentities_exact)

/-- Dead-temp compare-and-branch fusion (`IrOp.fusedCmpBranch`). -/
def fuseCmpBranch : VerifiedIrPass :=
  ofLocal "fuseCmpBranch" Trjitt.Pass.Peephole.fuseCmpBranch fuseCmpBranch_entryPc
    (fun prog _ hsys fuel st hwf => fuseCmpBranch_sound prog hsys fuel st hwf)

/-- `elimIdentities` then `fuseCmpBranch`. -/
def peephole : VerifiedIrPass :=
  ofLocal "peephole" Trjitt.Pass.Peephole.peephole peephole_entryPc
    (fun prog _ hsys fuel st hwf => peephole_sound prog hsys fuel st hwf)

/-- Coalesced windowed range-check elimination. -/
def windowedRce : VerifiedIrPass :=
  ofLocal "windowedRce" Trjitt.Pass.WindowedRce.windowedRce windowedRce_entryPc
    (LocallySound.of_eq windowedRce_sound)

/-- sBPF v1/v2 dynamic `r10` stack-frame hoisting. -/
def dynamicFrame : VerifiedIrPass :=
  ofLocal "dynamicFrame" Trjitt.Pass.DynamicFrame.dynamicFrame dynamicFrame_entryPc
    (LocallySound.of_eq dynamicFrame_sound)

/-- The canonical pipeline `optimizeIr` (`peephole >>> windowedRce >>> dynamicFrame`). -/
def optimizeIr : VerifiedIrPass :=
  ofLocal "canonicalPipeline" Trjitt.Pass.Pipeline.optimizeIr optimizeIr_entryPc
    (fun prog _ hsys fuel st hwf => optimizeIr_sound prog hsys fuel st hwf)

theorem elimIdentities_local : LocallySound elimIdentities.run := LocallySound.of_eq elimIdentities_exact
theorem fuseCmpBranch_local : LocallySound fuseCmpBranch.run :=
  fun prog _ hsys fuel st hwf => fuseCmpBranch_sound prog hsys fuel st hwf
theorem peephole_local : LocallySound peephole.run :=
  fun prog _ hsys fuel st hwf => peephole_sound prog hsys fuel st hwf
theorem windowedRce_local : LocallySound windowedRce.run := LocallySound.of_eq windowedRce_sound
theorem dynamicFrame_local : LocallySound dynamicFrame.run := LocallySound.of_eq dynamicFrame_sound
theorem optimizeIr_local : LocallySound optimizeIr.run :=
  fun prog _ hsys fuel st hwf => optimizeIr_sound prog hsys fuel st hwf

end VerifiedIrPass

#trjitt_verify_axioms SyscallPcWf.toSyscallWf
#trjitt_verify_axioms SyscallPcWf.pc_frames
#trjitt_verify_axioms SyscallPcWf.mk
#trjitt_verify_axioms defaultSyscallHandler_pcWf
#trjitt_verify_axioms consumeCu_pc_frames
#trjitt_verify_axioms handleSysvarSyscall_pc_frames
#trjitt_verify_axioms solanaBuiltinSyscallHandler_pc_frames
#trjitt_verify_axioms solanaBuiltinSyscallHandler_pcWf
#trjitt_verify_axioms EntryState.transport
#trjitt_verify_axioms VerifiedIrPass.seq_nil
#trjitt_verify_axioms VerifiedIrPass.seq_cons
#trjitt_verify_axioms VerifiedIrPass.seq_run_append
#trjitt_verify_axioms VerifiedIrPass.sound_at
#trjitt_verify_axioms VerifiedIrPass.sound_liftSbpf
#trjitt_verify_axioms LocallySound.of_eq
#trjitt_verify_axioms LocallySound.id
#trjitt_verify_axioms LocallySound.compose
#trjitt_verify_axioms LocallySound.seq
#trjitt_verify_axioms LocallySound.cond
#trjitt_verify_axioms LocallySound.repeatN
#trjitt_verify_axioms elimIdentities_entryPc
#trjitt_verify_axioms tryFuseAt_entryPc
#trjitt_verify_axioms fuseCmpBranchAux_entryPc
#trjitt_verify_axioms fuseCmpBranch_entryPc
#trjitt_verify_axioms peephole_entryPc
#trjitt_verify_axioms windowedRce_entryPc
#trjitt_verify_axioms dynamicFrame_entryPc
#trjitt_verify_axioms optimizeIr_entryPc
#trjitt_verify_axioms VerifiedIrPass.elimIdentities_local
#trjitt_verify_axioms VerifiedIrPass.fuseCmpBranch_local
#trjitt_verify_axioms VerifiedIrPass.peephole_local
#trjitt_verify_axioms VerifiedIrPass.windowedRce_local
#trjitt_verify_axioms VerifiedIrPass.dynamicFrame_local
#trjitt_verify_axioms VerifiedIrPass.optimizeIr_local

end Trjitt.Pass.Contract
