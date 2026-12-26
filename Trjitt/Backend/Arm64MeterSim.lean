import Trjitt.Backend.Arm64Meter
import Trjitt.Backend.Arm64SliceSim
import Trjitt.Tactics.OpenPrivate

/-!
# Execution of the ARM64 spanning-tree meter

The signed debit d is subtracted from the guest meter modulo 2^64. We only
need a range condition when observing a signed comparison. In particular a
branch-free block can run with either sign of the outstanding debit.
-/

set_option autoImplicit false

namespace Trjitt.Backend.Arm64MeterSim

open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics Trjitt.Tactics.LnsymSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Arm64IsaLemmas Arm64Emit Arm64ExtStepper Arm64ProofBase Arm64MemCallProofs
open Arm64CoreSpecs Arm64OpSim Arm64SliceSim TargetCfgSim Arm64Meter X64Emit.Meter

open_private Trjitt.Backend.Arm64MemCallProofs.movFixups Trjitt.Backend.Arm64MemCallProofs.extends_mov
  Trjitt.Backend.Arm64MemCallProofs.subs_reg_lt Trjitt.Backend.Arm64MemCallProofs.sub_lt
  from Trjitt.Backend.Arm64MemCallProofs

/-- The only possible writes are to x12, x13, NZCV and the program counter. -/
abbrev mask : UInt32 := regBit xTmp1.toNat ||| (regBit xCu.toNat ||| flagsBit)
abbrev Frame := Arm64Frame defaultZoneMap mask 0

def Skew (s : ArmState) (st : PackedIrState) (d : Int) : Prop :=
  r .ERR s = .None ∧ r (.GPR xCu) s = st.vm.cu.toBitVec - BitVec.ofInt 64 d ∧
  ∀ i : Fin 11, r (.GPR (sbpfGpr i.val)) s = (st.vm.getReg i.val.toUInt8).toBitVec

section
variable {b cb : CodeBuf} {base : BitVec 64} {offs : Array UInt32} {i j : Nat}
  {s t : ArmState} {st : PackedIrState} {d : Int}

theorem Skew.debit (h : Skew s st d) (hf : Frame s t) {c : Int}
    (hc : r (.GPR xCu) t = r (.GPR xCu) s - BitVec.ofInt 64 c) : Skew t st (d + c) := by
  refine ⟨hf.err, by rw [hc, h.2.1, BitVec.sub_sub, BitVec.ofInt_add], fun k => ?_⟩
  rw [hf.gpr _ (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 k.isLt)))
    (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xCu k.isLt))) (spares_flags (sbpfGpr_ne_31 k.isLt)))), h.2.2 k]

theorem Skew.exact (h : Skew s st d)
    (lo : -(2^63 : Int) ≤ st.vm.cu.toInt - d) (hi : st.vm.cu.toInt - d < 2^63) :
    (r (.GPR xCu) s).toInt = st.vm.cu.toInt - d := by
  have e : st.vm.cu.toBitVec = BitVec.ofInt 64 st.vm.cu.toInt := (BitVec.ofInt_toInt (x := st.vm.cu.toBitVec)).symm
  rw [h.2.1, e, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
    BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem subs_wf (hw : CodeBufFixupsWf b) (c : Int) : CodeBufFixupsWf (subs b c) := by
  apply CodeBufFixupsWf.emitArm64Word
  unfold prepare
  split
  · exact hw
  · exact hw.of_appendBytes (movFixups ..) (extends_mov ..).bytesPrefix.1

theorem debit_extends (b : CodeBuf) (c : Int) : CodeBufExtends b (debit b c) := by
  unfold debit
  split
  · exact .refl _
  split
  · exact .emitArm64Word ..
  · unfold subs prepare
    split
    · exact .emitArm64Word ..
    · exact (extends_mov ..).trans (.emitArm64Word ..)

private theorem immediate (n : Nat) (hn : n < 4096) :
    zeroExtend 64 (BitVec.ofNat 12 n) = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofInt_natCast]
  simp only [zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]
  omega

/-- One SUBS, including zero. The signed predicate comes from NZCV, so it
    also holds when the mathematical result of subtraction overflows. -/
theorem subs_imm (addr : BitVec 64) (a : BitVec 12) :
    Arm64StepSpec stepi_arm64_ext defaultZoneMap 1 (regBit xCu.toNat ||| flagsBit) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubsImm64 xCu xCu a))
      (fun s t => r .PC t = addr + 4#64 ∧
        ConditionHolds Cond.lt t = decide ((r (.GPR xCu) s).toInt < (zeroExtend 64 a).toInt) ∧
        r (.GPR xCu) t = r (.GPR xCu) s - zeroExtend 64 a) := by
  refine Arm64StepSpec.of_single ?_
  intro s err h
  have e := stepi_ext_eq_stepi_of_decode err h.1 h.2 (decode_encodeSubsImm64 xCu xCu a 0#1)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [e, stepi_encodeSubsImm64 s addr xCu xCu a (by decide) err h.1 h.2]
  exact ⟨arm64Frame_w_gpr_pstate_pc _ xCu (by decide) _ _ _ err,
    by rw [r_of_w_different (by decide), r_pc_write_pstate, r_of_w_same], sub_lt _ _ _, r_of_w_same⟩

/-- SUBS against the actual relocated instruction stream. The register form
    includes materialization of any signed operand in x13. -/
theorem sim_subs (c : Int) (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (subs b c) cb) (err : r .ERR s = .None)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ t, StepN arm64HostMachine (loadWords c + 1) s t ∧ Frame s t ∧
      AtWord base (applyArm64Fixups cb offs) (i + (loadWords c + 1)) t ∧
      ConditionHolds Cond.lt t = decide ((r (.GPR xCu) s).toInt < (BitVec.ofInt 64 c).toInt) ∧
      r (.GPR xCu) t = r (.GPR xCu) s - BitVec.ofInt 64 c := by
  unfold subs prepare at ext
  unfold loadWords
  cases h : imm c <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at ext ⊢
  · let u := UInt64.ofInt c
    have e := (CodeBufExtends.emitArm64Word _ _).trans ext
    have f := movFixups b xTmp1 u
    have l := (extends_mov b xTmp1 u).bytesPrefix.1
    have z : (emitMovImm64ToBuf b xTmp1 u).bytes.size = 4 * (i + measureMovImm64Words u) := by
      rw [emitMovImm64ToBuf_size, hz]; omega
    obtain ⟨fr, ld, pc, reg⟩ := (IndexedWinGuard.emitMovImm64ToBuf_spec_at defaultZoneMap base
      (applyArm64Fixups cb offs) b i xTmp1 u (by decide) (emittedAt_final hw hz f l e)).sound s err hat
    obtain ⟨fr', pc', lt, cu⟩ := (subs_reg_lt defaultZoneMap (wordAddr base (i + measureMovImm64Words u))).sound
      _ fr.err ⟨pc, fetch_emitted_word (hw.of_appendBytes f l) z ext ld⟩
    have hu : u.toBitVec = BitVec.ofInt 64 c := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 (c % 2 ^ 64).toNat).toNat = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    rw [reg, fr.gpr xCu (by decide), hu] at lt cu
    exact ⟨_, (stepN_arm64HostMachine_of_runSteps (measureMovImm64Words u) s).trans
      (stepN_arm64HostMachine_of_runSteps 1 _), fr.trans fr', ⟨loadedArm64_of_program_eq ld fr'.prog,
      by rw [pc', wordAddr_succ, Nat.add_assoc]⟩, lt, cu⟩
  · have hn : 0 ≤ c ∧ c < 4096 := of_decide_eq_true h
    obtain ⟨fr, pc, lt, cu⟩ := (subs_imm (wordAddr base i) (BitVec.ofNat 12 c.toNat)).sound
      s err ⟨hat.2, fetch_emitted_word hw hz ext hat.1⟩
    rw [immediate _ (by omega), Int.toNat_of_nonneg hn.1] at lt cu
    exact ⟨_, stepN_arm64HostMachine_of_runSteps 1 s, fr.weaken (by decide) (by decide),
      ⟨loadedArm64_of_program_eq hat.1 fr.prog, pc.trans (wordAddr_succ _ _)⟩, lt, cu⟩

/-- Every branch-free header, including a negative charge and the empty header. -/
theorem sim_debit (c : Int) (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (debit b c) cb) (hs : Skew s st d)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ t, StepN arm64HostMachine (debitWords c) s t ∧ Frame s t ∧
      AtWord base (applyArm64Fixups cb offs) (i + debitWords c) t ∧ Skew t st (d + c) := by
  unfold debit at ext
  unfold debitWords
  split
  · rename_i h; subst c
    exact ⟨s, .zero s, (Arm64Frame.refl _ s hs.1).weaken (by decide) (by decide), hat, by simpa⟩
  · rename_i ne
    rw [ite_eq_right ne] at ext
    split
    · rename_i ha
      rw [ite_eq_left ha] at ext
      obtain ⟨fr, pc, cu⟩ := (stepSpec_addImm64 defaultZoneMap (wordAddr base i) xCu xCu
        (BitVec.ofNat 12 c.natAbs) (by decide)).sound s hs.1 ⟨hat.2, fetch_emitted_word hw hz ext hat.1⟩
      have f : Frame s _ := fr.weaken (by decide) (by decide)
      refine ⟨_, stepN_arm64HostMachine_of_runSteps 1 s, f, ⟨loadedArm64_of_program_eq hat.1 fr.prog,
        pc.trans (wordAddr_succ _ _)⟩, hs.debit f ?_⟩
      rw [cu, immediate _ (by omega), show (c.natAbs : Int) = -c by omega, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
    · rename_i ha
      rw [ite_eq_right ha] at ext
      obtain ⟨t, run, fr, at', _, cu⟩ := sim_subs c hw hz ext hs.1 hat
      exact ⟨t, run, fr, at', hs.debit fr cu⟩

/-- All non-testing blocks, including free tree edges. β permits the
    simulation to use a better-funded guest during a delayed OOC. -/
theorem sim_untested (m : At) (ht : m.test = false) (ooc : UInt32) (β : Int)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emit b m ooc) cb) (hs : Skew s st (β - m.phi))
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ t, StepN arm64HostMachine (words m) s t ∧ Frame s t ∧
      AtWord base (applyArm64Fixups cb offs) (i + words m) t ∧ Skew t st (β + m.paid) := by
  simp only [emit, words, ht, Bool.false_eq_true, ↓reduceIte] at ext ⊢
  rw [show β + m.paid = β - m.phi + m.charge by unfold At.paid; omega]
  exact sim_debit m.charge hw hz ext hs hat

/-- Execution of a testing block. A taken branch goes to the OOC veneer
    with the safe part deducted. Fallthrough pays the complete charge. -/
theorem sim_tested (m : At) (ht : m.test = true) (ooc : UInt32) (β : Int)
    (fit : -(2^63 : Int) ≤ cut m ∧ cut m < 2^63)
    (lo : -(2^63 : Int) ≤ st.vm.cu.toInt - β + m.phi)
    (hi : st.vm.cu.toInt - β + m.phi < 2^63)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (site : BranchSite (subs b (cut m)) cb offs ooc (i + (loadWords (cut m) + 1)) j 18)
    (ext : CodeBufExtends (emit b m ooc) cb) (hs : Skew s st (β - m.phi))
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    let short := st.vm.cu.toInt - β < m.paid ∧ st.vm.cu.toInt - β < m.sure
    ∃ t, Frame s t ∧
      if short then
        StepN arm64HostMachine (loadWords (cut m) + 2) s t ∧
        AtWord base (applyArm64Fixups cb offs) j t ∧ Skew t st (β - m.phi + cut m)
      else
        StepN arm64HostMachine (words m) s t ∧
        AtWord base (applyArm64Fixups cb offs) (i + words m) t ∧ Skew t st (β + m.paid) := by
  simp only [emit, words, ht, ↓reduceIte] at ext ⊢
  have e := (debit_extends _ _).trans ext
  have ef := (CodeBufExtends.emitFixupWord _ (encodeBcond Cond.lt 0#19) ooc fixupBcond19 site.fits).trans e
  obtain ⟨u, run, fr, at', lt, cu⟩ := sim_subs (cut m) hw hz ef hs.1 hat
  obtain ⟨fb, ab⟩ := (emitBcondToTarget_spec defaultZoneMap base Cond.lt site e).sound u fr.err at'
  have r2 := run.trans (stepN_arm64HostMachine_of_runSteps 1 u)
  have f2 : Frame s _ := fr.trans fb
  have h2 := hs.debit f2 ((fb.gpr xCu (by decide)).trans cu)
  have cutInt : (BitVec.ofInt 64 (cut m)).toInt = cut m := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [lt, cutInt, hs.exact (by omega) (by omega),
    show st.vm.cu.toInt - (β - m.phi) = st.vm.cu.toInt - β + m.phi by omega] at ab
  simp only [decide_eq_true_eq, cut_lt] at ab
  split at ab
  · rename_i short
    exact ⟨_, f2, by rw [ite_eq_left short]; exact ⟨r2, ab, h2⟩⟩
  · rename_i enough
    have w := (subs_wf hw (cut m)).emitFixupWord (encodeBcond Cond.lt 0#19) ooc fixupBcond19 site.fits
    have z : (emitBcondToTarget (subs b (cut m)) Cond.lt ooc true).bytes.size =
        4 * (i + (loadWords (cut m) + 1) + 1) := by
      simp only [emitBcondToTarget, ↓reduceIte, emitFixupWord_size, site.pos]; omega
    obtain ⟨t, r3, f3, a3, h3⟩ := sim_debit _ w z ext h2 ab
    refine ⟨t, f2.trans f3, ?_⟩
    rw [ite_eq_right enough]
    refine ⟨r2.trans r3, ?_, ?_⟩
    · simpa only [← Nat.add_assoc] using a3
    · rw [show β + m.paid = β - m.phi + cut m + (m.charge - cut m) by unfold At.paid; omega]
      exact h3

/-- An indirect entry from a call or the cold mid-block interpreter. -/
theorem sim_door (m : At) (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (debit b (-m.phi)) cb) (hs : Boundary s st 0)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ t, StepN arm64HostMachine (debitWords (-m.phi)) s t ∧ Frame s t ∧
      AtWord base (applyArm64Fixups cb offs) (i + debitWords (-m.phi)) t ∧ Skew t st (-m.phi) := by
  have h : Skew s st 0 := hs
  simpa only [Int.zero_add] using sim_debit (-m.phi) hw hz ext h hat

/-- The whole checked header at a planned block, on the signed range used
    during delayed exhaustion. Only tested headers need a relocation site.
    A taken branch certifies a shortfall against the IR scan, not merely
    against the amount the planner chose to debit. -/
theorem sim_checked {ir : PackedIrProg} {p : MachPlan} (hp : Positive p)
    {a : Nat} (ha : a < p.blocks.size) (ooc : UInt32) (β : Int)
    (lo : -(2^28 : Int) ≤ st.vm.cu.toInt - β) (hi : st.vm.cu.toInt - β < 2^62)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (site : let m := (plan ir p)[a]!
            m.test = true → BranchSite (subs b (cut m)) cb offs ooc (i + (loadWords (cut m) + 1)) j 18)
    (ext : CodeBufExtends (emit b (plan ir p)[a]! ooc) cb)
    (hs : Skew s st (β - (plan ir p)[a]!.phi))
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    let m := (plan ir p)[a]!
    let cu := st.vm.cu.toInt - β
    ∃ t, Frame s t ∧
      if m.test = true ∧ cu < m.paid ∧ cu < (scanOf ir (headers p)[a]!).2 then
        StepN arm64HostMachine (loadWords (cut m) + 2) s t ∧
        AtWord base (applyArm64Fixups cb offs) j t ∧ Skew t st (β - m.phi + cut m)
      else
        StepN arm64HostMachine (words m) s t ∧
        AtWord base (applyArm64Fixups cb offs) (i + words m) t ∧ Skew t st (β + m.paid) := by
  have ok := block_ok ir hp ha
  have bd := ok.phi_bound
  unfold reach at bd
  dsimp only at site ⊢
  cases ht : (plan ir p)[a]!.test
  · obtain ⟨t, run, fr, post⟩ := sim_untested _ ht ooc β hw hz ext hs hat
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨t, fr, run, post⟩
  · simp only [true_and, ← ok.sure_eq]
    exact sim_tested _ ht ooc β (cut_fits hp ha) (by omega) (by omega) hw hz (site ht) ext hs hat

/-- Removing an overflowing positive potential is a modular subtraction.
    The comparison sees a nonpositive potential and is valid all the way
    through INT64_MAX. Neither a funded guest nor an ABI range premise
    is needed at the upper endpoint. -/
theorem sim_live {ir : PackedIrProg} {p : MachPlan} (hp : Positive p)
    {a : Nat} (ha : a < p.blocks.size) (ooc : UInt32) (β : Int)
    (lo : -(2^62 : Int) ≤ st.vm.cu.toInt - β) (hi : st.vm.cu.toInt - β < 2^63)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (site : let m := (plan ir p)[a]!
            m.test = true → BranchSite (subs (debit b (trim m)) (cut (trimmed m))) cb offs ooc
              (i + debitWords (trim m) + (loadWords (cut (trimmed m)) + 1)) j 18)
    (ext : CodeBufExtends (emitLive b (plan ir p)[a]! ooc) cb)
    (hs : Skew s st (β - (plan ir p)[a]!.phi))
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    let m := (plan ir p)[a]!
    let cu := st.vm.cu.toInt - β
    ∃ t, Frame s t ∧
      if m.test = true ∧ cu < m.paid ∧ cu < (scanOf ir (headers p)[a]!).2 then
        StepN arm64HostMachine (debitWords (trim m) + (loadWords (cut (trimmed m)) + 2)) s t ∧
        AtWord base (applyArm64Fixups cb offs) j t ∧ Skew t st (β + min m.paid (m.sure : Int))
      else
        StepN arm64HostMachine (liveWords m) s t ∧
        AtWord base (applyArm64Fixups cb offs) (i + liveWords m) t ∧ Skew t st (β + m.paid) := by
  let m := (plan ir p)[a]!
  have ok := block_ok ir hp ha
  have hp' : m.phi.natAbs ≤ 2^20 := ok.phi_bound
  dsimp only at site ⊢
  unfold emitLive at ext
  have ext0 : CodeBufExtends (debit b (trim m)) cb := by
    unfold emit at ext
    split at ext
    · have he := (debit_extends _ _).trans ext
      rename_i ht
      have fl := (site ht).fits
      have he' := (CodeBufExtends.emitFixupWord _ (encodeBcond Cond.lt 0#19) ooc fixupBcond19 fl).trans he
      unfold subs prepare at he'
      split at he'
      · exact (CodeBufExtends.emitArm64Word _ _).trans he'
      · exact (extends_mov ..).trans ((CodeBufExtends.emitArm64Word _ _).trans he')
    · exact (debit_extends _ _).trans ext
  obtain ⟨u, ru, fu, au, su⟩ := sim_debit (trim m) hw hz ext0 hs hat
  have wu : CodeBufFixupsWf (debit b (trim m)) := by
    unfold debit
    split
    · exact hw
    split
    · exact hw.emitArm64Word _
    · exact subs_wf hw _
  have zu : (debit b (trim m)).bytes.size = 4 * (i + debitWords (trim m)) := by rw [debit_size, hz]; omega
  rw [show β - (plan ir p)[a]!.phi + trim m = β - (trimmed m).phi by simp only [trimmed, m]; omega] at su
  have same : m.sure = (scanOf ir (headers p)[a]!).2 := ok.sure_eq
  cases ht : (plan ir p)[a]!.test
  · obtain ⟨t, r, f, at', post⟩ := sim_untested (trimmed m) ht ooc β wu zu ext su au
    rw [trimmed_paid] at post
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, liveWords]
    exact ⟨t, fu.trans f, ru.trans r, by rw [← Nat.add_assoc]; exact at', post⟩
  · have pos : -(2^20 : Int) ≤ (trimmed m).phi ∧ (trimmed m).phi ≤ 0 := by
      have h : m.test = true := ht
      simp only [trimmed, trim, h, ↓reduceIte]; omega
    have fit : -(2^63 : Int) ≤ cut (trimmed m) ∧ cut (trimmed m) < 2^63 := by
      have bd := ok.charge_bound
      rw [header_eq ha] at bd
      have sz := p.blocks[a]!.blockMaxCu.toNat_lt
      dsimp only [X64Stream.header, reach] at bd
      simp only [cut, trimmed, trim, m, ht, ↓reduceIte]
      unfold m at hp'
      omega
    obtain ⟨t, f, post⟩ := sim_tested (trimmed m) ht ooc β fit (by omega) (by omega) wu zu (site ht) ext su au
    rw [trimmed_paid] at post
    have eq : (trimmed m).sure = (scanOf ir (headers p)[a]!).2 := same
    rw [eq] at post
    refine ⟨t, fu.trans f, ?_⟩
    simp only [true_and]
    split at post
    · rename_i h
      rw [ite_eq_left h]
      refine ⟨ru.trans post.1, post.2.1, ?_⟩
      rw [show β + min m.paid (m.sure : Int) = β - (trimmed m).phi + cut (trimmed m) by
        simp only [At.paid, cut, trimmed]; omega]
      exact post.2.2
    · rename_i h
      rw [ite_eq_right h]
      exact ⟨ru.trans post.1, by rw [liveWords, ← Nat.add_assoc]; exact post.2.1, post.2.2⟩

#trjitt_verify_axioms sim_live

/-- The fault stub debits the magnitude of a negative refund. The
    unsigned dispatch table then holds exactly the unspent positive
    part. A fused divide uses the first slot's cost here. -/
theorem sim_fault_adjust (m : At) (used : Nat) (β : Int)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    let refund := m.paid - used
    let c := if refund < 0 then -refund else 0
    CodeBufExtends (if refund < 0 then debit b (-refund) else b) cb →
    Skew s st (β + m.paid - used) →
    ∃ t, StepN arm64HostMachine (debitWords c) s t ∧ Frame s t ∧
      AtWord base (applyArm64Fixups cb offs) (i + debitWords c) t ∧
      Skew t st (β + refund.toNat) := by
  intro refund c ext hs
  have e : CodeBufExtends (debit b c) cb := by
    unfold c
    split <;> rename_i h
    · rwa [ite_eq_left h] at ext
    · simpa only [ite_eq_right h, debit, ↓reduceIte] using ext
  obtain ⟨t, r, f, a, post⟩ := sim_debit c hw hz e hs hat
  refine ⟨t, r, f, a, ?_⟩
  rw [show β + (refund.toNat : Int) = β + m.paid - used + c by
    unfold c refund; split <;> omega]
  exact post

/-- A wide signed refund's table add restores the exact effective meter
    modulo 2^64, independently of whether the trap or OOC wins. -/
theorem exact_after_refund {v : BitVec 64} {refund : Int} {β : Int}
    (h : Skew s st (β + refund.toNat))
    (add : v = r (.GPR xCu) s + BitVec.ofNat 64 refund.toNat) :
    v = st.vm.cu.toBitVec - BitVec.ofInt 64 β := by
  rw [add, h.2.1, BitVec.ofInt_add, BitVec.ofInt_natCast, ← BitVec.sub_sub, BitVec.sub_add_cancel]

#trjitt_verify_axioms sim_fault_adjust
#trjitt_verify_axioms exact_after_refund

/-- Normalize a guard miss to the old whole-block debit. The signed
    difference stays constant through the slice, so its inverse handles
    the successful rejoin, even after a partial macro refund. -/
theorem sim_replay_adjust (m : At) (cost used : Nat) (β : Int) (entering : Bool)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    let behind := (cost : Int) - m.paid
    let c := if entering then behind else -behind
    let exactDebt := β + (cost : Int) - used
    let skewDebt := β + m.paid - used
    CodeBufExtends (debit b c) cb →
    Skew s st (if entering then skewDebt else exactDebt) →
    ∃ t, StepN arm64HostMachine (debitWords c) s t ∧ Frame s t ∧
      AtWord base (applyArm64Fixups cb offs) (i + debitWords c) t ∧
      Skew t st (if entering then exactDebt else skewDebt) := by
  dsimp only
  intro ext hs
  obtain ⟨t, run, fr, at', post⟩ := sim_debit _ hw hz ext hs hat
  refine ⟨t, run, fr, at', ?_⟩
  have changeDebit : ∀ {a b : Int}, Skew t st a → a = b → Skew t st b := fun h e => e ▸ h
  refine changeDebit post ?_
  split <;> omega

end

/-! ## Reuse of the existing slot simulations

Only the bit pattern of the refund occurs in Boundary. Pass a representative
to each one-step theorem. Funding is required for the actual guest steps,
independently of that representative's magnitude.
-/

def residue (d : Int) : Nat := (BitVec.ofInt 64 d).toNat

theorem residue_eq (d : Int) (c : Nat) :
    BitVec.ofNat 64 (residue d + c) = BitVec.ofInt 64 (d + c) := by
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_add, residue, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem at_residue {s : ArmState} {st : PackedIrState} (d : Int) (c : Nat) :
    Boundary s st (residue d + c) ↔ Skew s st (d + c) := by
  unfold Boundary Skew
  rw [residue_eq]

theorem from_residue {s : ArmState} {st : PackedIrState} {d : Int} (h : Boundary s st (residue d)) :
    Skew s st d := by simpa using (at_residue (s := s) (st := st) d 0).mp h

/-- A straight-line path of arbitrary signed skew, using the unchanged
    per-slot simulations and their original frame and memory invariants. -/
theorem sim_slice {I : PackedIrState → ArmState → Prop}
    {base : BitVec 64} {frag : Frag} (hsim : InvSim I base frag)
    {ir : PackedIrProg} {env : EmitEnv} {cb : CodeBuf} (offs : Array UInt32)
    (sys : SyscallHandler) {pc i pcEnd iEnd len : Nat}
    (lay : Laid frag ir env cb pc i pcEnd iEnd len) (d : Int) :
    ∀ (st : PackedIrState) (s : ArmState),
      st.vm.pc = pc → 11 ≤ st.vm.regs.size → st.coldMidBlock = false →
      (len : Int) ≤ st.vm.cu.toInt →
      Skew s st (d + len) → AtWord base (applyArm64Fixups cb offs) i s → I st s →
      ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
        ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
        st'.vm.pc = pcEnd ∧ 11 ≤ st'.vm.regs.size ∧ st'.coldMidBlock = false ∧
        st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
        StepN arm64HostMachine k s t ∧ Skew t st' d ∧
        AtWord base (applyArm64Fixups cb offs) iEnd t ∧ I st' t := by
  induction lay with
  | nil pc i =>
    intro st s hpc hsize hcold _ hrel hat hI
    exact ⟨st, s, 0, .refl st, hpc, hsize, hcold, by simp, .zero s, by simpa using hrel, hat, hI⟩
  | @cons b pc i pcEnd iEnd len hfrag hlt hw hsz ext _ ih =>
    intro st s hpc hsize hcold hfund hrel hat hI
    subst hpc
    let a := d + (len : Int)
    have h0 : Skew s st (a + (1 : Nat)) := by
      rw [show a + (1 : Nat) = d + ((len + 1 : Nat) : Int) by unfold a; omega]; exact hrel
    obtain ⟨st1, t1, k1, hstep, hpc1, hcu1, hsize1, hcold1, hrun1, hrel1, hat1, heff⟩ :=
      hsim b cb offs env i (residue a) ir sys st s hfrag hsize (cu_pos_of_funded hfund) hlt hcold
        ((at_residue a 1).mpr h0) hw hsz ext hat hI
    have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      rw [hcu1]; exact cu_pred_toInt (by omega)
    obtain ⟨st', t, k, path, pc', size', cold', cu', run, rel, at', hI'⟩ :=
      ih st1 t1 hpc1 (Nat.le_trans hsize (Nat.le_of_eq hsize1.symm)) hcold1 (by omega)
        (from_residue hrel1) hat1 heff
    exact ⟨st', t, k1 + k, .step hfrag hstep path, pc', size', cold', by omega,
      hrun1.trans run, rel, at', hI'⟩

/-- An untested, one-CU-per-slot block, from its own label to its local
    successor. Header and body both execute in the same relocated image.
    Free edges take zero header steps. β is unchanged at the next label. -/
theorem sim_tree_block {I : PackedIrState → ArmState → Prop}
    (stable : ∀ st s t, Frame s t → I st s → I st t)
    {base : BitVec 64} {frag : Frag} (hsim : InvSim I base frag)
    {ir : PackedIrProg} {p : MachPlan} (hp : Positive p)
    {a z : Nat} (ha : a < p.blocks.size) (hz : z < p.blocks.size)
    (ht : (plan ir p)[a]!.test = false)
    (he : Local (scanOf ir (headers p)[a]!).1 p.blocks[z]!.startPc.toNat)
    {env : EmitEnv} {b cb : CodeBuf} (ooc : UInt32) (offs : Array UInt32)
    (sys : SyscallHandler) {i j : Nat} (hw : CodeBufFixupsWf b) (pos : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emit b (plan ir p)[a]! ooc) cb)
    (lay : Laid frag ir env cb p.blocks[a]!.startPc.toNat (i + words (plan ir p)[a]!)
      p.blocks[z]!.startPc.toNat j p.blocks[a]!.blockMaxCu.toNat)
    {st : PackedIrState} {s : ArmState} (β : Int)
    (pc : st.vm.pc = p.blocks[a]!.startPc.toNat) (size : 11 ≤ st.vm.regs.size)
    (cold : st.coldMidBlock = false) (fund : (p.blocks[a]!.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt)
    (rel : Skew s st (β - (plan ir p)[a]!.phi))
    (hat : AtWord base (applyArm64Fixups cb offs) i s) (hI : I st s) :
    ∃ st' t k, ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) p.blocks[a]!.blockMaxCu.toNat st st' ∧
      st'.vm.pc = p.blocks[z]!.startPc.toNat ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - p.blocks[a]!.blockMaxCu.toNat ∧
      StepN arm64HostMachine (words (plan ir p)[a]! + k) s t ∧
      Skew t st' (β - (plan ir p)[z]!.phi) ∧ AtWord base (applyArm64Fixups cb offs) j t ∧ I st' t := by
  obtain ⟨u, run, fr, at', rel'⟩ := sim_untested _ ht ooc β hw pos ext rel hat
  have e := (local_edge hp ha hz he).1
  rw [show β + (plan ir p)[a]!.paid = β - (plan ir p)[z]!.phi + p.blocks[a]!.blockMaxCu.toNat by omega] at rel'
  obtain ⟨st', t, k, path, pc', _, _, cu', steps, post⟩ := sim_slice hsim offs sys lay
    (β - (plan ir p)[z]!.phi) st u pc size cold fund rel' at' (stable _ _ _ fr hI)
  exact ⟨st', t, k, path, pc', cu', run.trans steps, post⟩

#trjitt_verify_axioms Skew.exact
#trjitt_verify_axioms subs_imm
#trjitt_verify_axioms sim_subs
#trjitt_verify_axioms sim_debit
#trjitt_verify_axioms sim_untested
#trjitt_verify_axioms sim_tested
#trjitt_verify_axioms sim_door
#trjitt_verify_axioms sim_checked
#trjitt_verify_axioms sim_replay_adjust
#trjitt_verify_axioms sim_slice
#trjitt_verify_axioms sim_tree_block

end Trjitt.Backend.Arm64MeterSim
