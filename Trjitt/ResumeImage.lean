-- SPDX-License-Identifier: Apache-2.0
import Trjitt.ExportsProved
import Trjitt.Ir.ResumeWf
import Trjitt.Decompile.SlotSpecFissionBridge

/-!
# The images that run behind a skipped prefix

`trjitt_cabi_fast_prefix_resume_code` compiles `resumeIr`: the program behind the prefix, through either pipeline. `resume_on`: a host that patches the state
as the plan says and calls that image reads what the bytecode interpreter computes for the whole program from the state before the prefix. It is
`ExportsProved.image_on` for these images, for any verified backend.
-/

set_option autoImplicit false

namespace Trjitt.ResumeImage

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved
open Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize Trjitt.Ir.SlotSpecFast
open Trjitt.SvmSyscalls (SyscallCfg)

/-- The program that the prefix is planned on (`PreppedSlotProg.ir1`). -/
abbrev ir1 (T : Text) : PackedIrProg := DirectEntries.specialize.run (liftVerifiedProgramWithRaw T.prog T.text)

/-- What is compiled for a resume at `pc`. -/
abbrev resumeIr (T : Text) (o : OptPreset) (pc : Nat) : PackedIrProg := o.pass.run (pruneResumeBase (ir1 T) pc)

theorem ir1_wf (T : Text) (he : ((ir1 T).getSlot (ir1 T).entryPc == .empty) = false) :
    TargetIrWf (ir1 T) ∧ Fresh (ir1 T) ∧ Backend.Reach.HeadsWf (ir1 T) := by
  have h0 := verifyProgramWithConfig_targetIrWf _ _ _ _ T.hcfg _ T.ok T.small
  have f0 := fresh_lifted T.prog T.text
  have F := directEntries_heads _ h0.toPackedIrWf (h0.heads he)
  exact ⟨h0.of_pass ⟨rfl, rfl, rfl, rfl⟩ (DirectEntries.specialize.wf _ h0.toPackedIrWf) (fun q hq => h0.operands q hq)
    (fun q hq => f0 q hq |>.imp_left .of_not) h0.frames (directEntries_calls _) rfl fun _ => F, f0, F⟩

/-- **The program behind a prefix is one the backends must compile correctly.** A program entered at an empty slot has no prefix: it traps there. -/
theorem resumeIr_wf (T : Text) (o : OptPreset) (he : ((ir1 T).getSlot (ir1 T).entryPc == .empty) = false)
    (hag : ∀ i, i < (ir1 T).numSlots → DirectEntries.agrees (ir1 T) i = true) {pc : Nat} (hpc : pc < (ir1 T).numSlots) : TargetIrWf (resumeIr T o pc) := by
  obtain ⟨h, f, F⟩ := ir1_wf T he
  obtain ⟨h', f'⟩ := pruneResumeBase_targetIrWf h f F hag hpc
  exact optPreset_targetIrWf o _ h' f'

theorem patched_regs (m : GuestMem) : ∀ (ps : List RegBytePatch) (regs : Array UInt64), (ps.foldl (applyRegPatch m) regs).size = regs.size
  | [], _ => rfl
  | p :: ps, regs => by simp only [List.foldl_cons, patched_regs m ps, applyRegPatch, array_set_bang_size]

/-- The patched state is one the program behind the prefix may start in. -/
theorem handover_entry {env : SlotEnv} {plan : FastPrefixPlan} {sp : SparseFastPlan} (hsp : checkSparseFastPlan env plan sp = true)
    (P : PackedIrProg) (st : VmState) (cu : Int64) : EntryState (pruneResumeBase P sp.resumePc) (sp.apply st cu) := by
  unfold checkSparseFastPlan at hsp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hsp
  refine ⟨?_, (pruneResumeBase_entryPc _ _).symm, rfl⟩
  show 11 ≤ (sp.regPatches.foldl (applyRegPatch st.mem) sp.baseRegs).size
  rw [← Array.foldl_toList, patched_regs, h]
  exact Nat.le_refl 11

/-- **Native code behind a skipped prefix.** The two checks of the plan passed (`planPrepared_checked`), the call matches the plan's environment, and the
units suffice for the prefix. The host patches the state (`sp.apply`), takes the prefix's units off, and calls the image of `resumeIr`. It reads what
the interpreter computes from the state before the prefix. -/
theorem resume_on {Arch MState : Type} (vt : VerifiedTarget Arch MState packedSemantics) (T : Text) (o : OptPreset)
    {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {plan : FastPrefixPlan} {sp : SparseFastPlan}
    (he : ((ir1 T).getSlot (ir1 T).entryPc == .empty) = false) (hpc : sp.resumePc < (ir1 T).numSlots)
    (heval : evalFastPrefix c allow M env (ir1 T) true sp.steps = some plan) (hsp : checkSparseFastPlan env plan sp = true)
    {s : Arch} (hcode : vt.codeFits s (vt.compile s (resumeIr T o sp.resumePc) (planFor (resumeIr T o sp.resumePc))))
    {sys : SyscallHandler} (hsys : TargetSyscallWf sys) (hM : M.Sound sys) (hX : Exact c allow sys)
    (host : vt.Host s (vt.compile s (resumeIr T o sp.resumePc) (planFor (resumeIr T o sp.resumePc))) (resumeIr T o sp.resumePc).version (resumeIr T o sp.resumePc).cfg sys)
    {st vmF : VmState} {cu : Int64} {f : Nat} {code : ExitCode} {m : MState} (hst : T.Starts st) (hm : env.Matches st)
    (hcu : (sp.cuCost : Int) ≤ st.cu.toInt) (hd : cu.toInt = st.cu.toInt - sp.cuCost) (hent : vt.adequacy.abiEntryRel host (sp.apply st cu) m)
    (hrun : Sbpf.runFuel T.prog sys (sp.steps + f) st = .halt code vmF) :
    (∃ k m', 1 ≤ k ∧ StepN (vt.hostMachine host) k m m' ∧ vt.adequacy.atCleanReturn s m' ∧
      Reads (vt.adequacy.readExitCode s m') (vt.adequacy.readRemCu s m') (vt.adequacy.readHaltPc s m') (vt.adequacy.readRetR0 s m') code vmF) ∨
    (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  have hag : ∀ i, i < (ir1 T).numSlots → DirectEntries.agrees (ir1 T) i = true := by
    unfold evalFastPrefix at heval
    split at heval
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact scan_agrees _ h.1.1
    · cases heval
  have wf := resumeIr_wf T o he hag hpc
  have canon := buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  have hE := handover_entry hsp (ir1 T) st cu
  have h1 := o.pass.sound _ sys hsys.pcWf f _ hE
  have h2 := Decompile.SlotSpecFission.handover_sound heval hsp hM hX hsys.pcWf hm hcu hd f
  have h3 := DirectEntries.specialize.sound (liftVerifiedProgramWithRaw T.prog T.text) sys hsys.pcWf (sp.steps + f) st ⟨hst.regs, hst.pc, hst.frames⟩
  have h := h1.trans (h2.trans h3)
  rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ T.ok (by have := T.small; omega) sys _ st, hrun] at h
  revert h
  cases hv : packedSemantics.runFuel (resumeIr T o sp.resumePc) sys f (sp.apply st cu) with
  | cont _ => exact fun h => h.elim
  | halt c' v =>
  rintro ⟨rfl, obs⟩
  have e := vt.adequacy.sim_accepts_abi_entry s _ _ sys host wf canon hsys hcode _ m (hE.transport (o.pass.entryPc_eq _)) hent
  rcases verifiedTarget_whole_run s _ _ sys host wf canon hsys hcode f _ m e hv with ⟨k, m', hk, hs, hh⟩ | ⟨hc, hn⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := vt.adequacy.sim_observes_halt s _ _ sys host wf canon hsys hcode _ _ _ hh
    exact .inl ⟨k, m', hk, hs, r1, Reads.of_obs ⟨r2, r3, r4, r5, r6⟩ obs⟩
  · exact .inr ⟨hc, by rw [← obs.2.1]; exact hn⟩

/-- What the export returns with status 0 is the image of `resumeIr`, and on x86-64 an image with room for every displacement
    (`X64AdequacyBundle.codeFits`, what `resume_on` asks for there): the export tested it. -/
theorem resume_export {T : Text} {prog : PreppedSlotProg} (hp : prog.ir1 = ir1 T) {pc : UInt64} {arch : UInt32} {quick : UInt8}
    (h : (fastPrefixResumeCodeCAbi prog pc arch quick).1 = 0) :
    let o : OptPreset := if quick != 0 then .quick else .full
    pc.toNat < (ir1 T).numSlots ∧ (compileFor arch #[] (resumeIr T o pc.toNat) (planFor (resumeIr T o pc.toNat))).code.size ≠ 0 ∧
      (fastPrefixResumeCodeCAbi prog pc arch quick).2 = (compileFor arch #[] (resumeIr T o pc.toNat) (planFor (resumeIr T o pc.toNat))).code ∧
      (arch = 2 → 3 * (compileFor arch #[] (resumeIr T o pc.toNat) (planFor (resumeIr T o pc.toNat))).code.size < 2 ^ 31) := by
  intro o
  by_cases hlt : pc.toNat ≥ (ir1 T).numSlots
  · unfold fastPrefixResumeCodeCAbi at h
    rw [hp, ite_eq_left hlt] at h
    exact absurd h (by decide)
  have e : fastPrefixResumeCodeCAbi prog pc arch quick =
      if rejectImage arch (compileFor arch #[] (resumeIr T o pc.toNat) (planFor (resumeIr T o pc.toNat))).code then (((-7 : Int64)).toUInt64, ByteArray.empty)
      else (0, (compileFor arch #[] (resumeIr T o pc.toNat) (planFor (resumeIr T o pc.toNat))).code) := by
    unfold fastPrefixResumeCodeCAbi
    rw [hp, ite_eq_right hlt]
    rfl
  rw [e] at h ⊢
  clear e
  generalize (compileFor arch #[] (resumeIr T o pc.toNat) (planFor (resumeIr T o pc.toNat))).code = b at h ⊢
  by_cases hb : rejectImage arch b = true
  · rw [ite_eq_left hb] at h
    exact absurd h (by decide)
  · rw [ite_eq_right hb]
    have ht := rejectImage_false (Bool.eq_false_iff.mpr hb)
    exact ⟨Nat.lt_of_not_ge hlt, ht.1, rfl, ht.2⟩

#trjitt_verify_axioms resumeIr_wf
#trjitt_verify_axioms resume_on
#trjitt_verify_axioms resume_export

end Trjitt.ResumeImage
