import Trjitt.Backend.Arm64BranchHost

/-!
# ARM64 simulation of the branch family

Every direct branch slot of an operand-well-formed program: `ja`, `jcc64Reg`, `jcc64Imm`,
`jcc32Reg`, `jcc32Imm` under all eleven conditions, and `fusedCmpBranch`, each with near and far
targets.

A `fusedCmpBranch` whose ALU op is `and` tests and writes no guest register (`TBZ`/`TBNZ`, `TST`,
or `AND` into a scratch register and a compare). Any other op writes `dst` and then branches; its
first half is the `AluHost` of the standalone op.
-/

namespace Trjitt.Backend.Arm64OpSimBranch

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 xTmp2 xTmp3 xFrameTop sbpfGpr_ne_31 sbpfGpr_ne_xTmp1
  sbpfGpr_ne_xTmp2 sbpfGpr_ne_xCu sbpfGpr_inj jmpCondToArmCond)

/-! ## Host halves -/

section Host
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32}
  {i j : Nat} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

/-- A guest comparison at either width. -/
def evalJcc (is32 : Bool) (c : JmpCond) (a x : UInt64) : Bool :=
  if is32 then evalJcc32 c a x else evalJcc64 c a x

theorem zeroTest_cases {cond : JmpCond} {imm : Int32} (h : zeroTest cond imm = true) :
    imm = 0 ∧ cond = (if (cond == .ne) = true then .ne else .eq) := by
  simp only [zeroTest, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  revert h2; cases cond <;> decide

theorem zeroHolds_eq (is32 ne : Bool) (a : UInt64) :
    zeroHolds is32 ne a.toBitVec = evalJcc is32 (if ne then .ne else .eq) a (sext32To64 0) := by
  cases is32
  · exact (evalJcc64_zero ne a).symm
  · exact (evalJcc32_zero ne a).symm

/-- **Compare `dst` with an immediate and branch**: the tail of `jcc64Imm`, `jcc32Imm` and every
    writing `fusedCmpBranch`. -/
theorem immJcc_host {is32 near : Bool} {cond : JmpCond} {dst : Reg} {imm : Int32} {a : UInt64}
    (hd : dst.toNat < 11) (hla : r (.GPR (gprOf dst)) s = a.toBitVec) (h : Here base img b i s)
    (ext : CodeBufExtends (emitImmJcc b is32 cond dst imm tgt near) cb)
    (L : Link cb offs tgt i (measureImmJcc is32 cond imm near) j (condBits near)) :
    ∃ m, Keeps m (fun _ => True) ∧ Jumps base img m s
      (if evalJcc is32 cond a (sext32To64 imm) then j else i + measureImmJcc is32 cond imm near) := by
  have h31 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  have ht : gprOf dst ≠ xTmp1 := sbpfGpr_ne_xTmp1 hd
  cases hz : zeroTest cond imm
  · unfold emitImmJcc at ext; unfold measureImmJcc at L ⊢
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at ext L ⊢
    cases is32 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ext L ⊢
    · have hj := FlagHost.branch near (cmp64_host (rhs := 31#5) (isImm := true) (cond := cond)
        h31 ht hla (fun e => by cases e) (fun _ => rfl) h) ext (L.sub (by omega) (by omega))
      rw [Nat.add_assoc] at hj
      exact hj
    · have hj := FlagHost.branch near (cmp32_host (rhs := 31#5) (isImm := true) (cond := cond)
        h31 ht hla (fun e => by cases e) (fun _ => rfl) h) ext (L.sub (by omega) (by omega))
      rw [Nat.add_assoc] at hj
      exact hj
  · obtain ⟨rfl, hc⟩ := zeroTest_cases hz
    unfold emitImmJcc at ext; unfold measureImmJcc at L ⊢
    simp only [hz, ↓reduceIte, Nat.zero_add] at ext L ⊢
    have hj := run_zero h31 is32 (cond == .ne) near h ext L
    rw [hla, zeroHolds_eq, ← hc] at hj
    exact ⟨0, keeps_zero _, hj⟩

/-- The value a fused `and` tests. -/
def andVal (is32 : Bool) (a c : UInt64) : UInt64 :=
  if is32 then (a.toUInt32 &&& c.toUInt32).toUInt64 else a &&& c

theorem evalJcc_andSet (is32 ne : Bool) (a c : UInt64) :
    (if ne then evalJcc is32 .set a c else !(evalJcc is32 .set a c)) =
      evalJcc is32 (if ne then .ne else .eq) (andVal is32 a c) (sext32To64 0) := by
  have h0 : sext32To64 0 = 0 := by decide
  rw [h0]
  cases is32 <;> cases ne <;>
    simp only [evalJcc, evalJcc64, evalJcc32, andVal, ↓reduceIte, Bool.false_eq_true,
      toUInt32_toUInt64, show (0 : UInt64).toUInt32 = 0 from rfl, bne, Bool.not_not]

/-- **`and` with the branch on it**, no guest register written. `c'` is what the operand
    register holds: the source register, or the immediate in the scratch register. -/
theorem fusedAnd_host {is32 isImm near : Bool} {cond : JmpCond} {dst src : Reg}
    {aluImm cmpImm : Int32} {a c : UInt64} (hd : dst.toNat < 11)
    (hla : r (.GPR (gprOf dst)) s = a.toBitVec)
    (hr : isImm = false → src.toNat < 11 ∧ r (.GPR (gprOf src)) s = c.toBitVec)
    (hi : isImm = true → c = sext32To64 aluImm) (h : Here base img b i s)
    (ext : CodeBufExtends (emitFusedAndTest b is32 isImm cond dst src aluImm cmpImm tgt near) cb)
    (L : Link cb offs tgt i (measureFusedAndTest is32 isImm cond aluImm cmpImm near) j
      (condBits near)) :
    ∃ m, Keeps m (fun _ => True) ∧ Jumps base img m s
      (if evalJcc is32 cond (andVal is32 a c) (sext32To64 cmpImm) then j
       else i + measureFusedAndTest is32 isImm cond aluImm cmpImm near) := by
  have h31 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  have ht2 : xTmp2 ≠ 31#5 := by decide
  -- the operand register
  let u := if is32 then aluImm.toUInt32.toUInt64 else sext32To64 aluImm
  let b1 := if isImm then emitMovImm64ToBuf b xTmp1 u else b
  let rm := if isImm then xTmp1 else gprOf src
  let w1 := if isImm then measureMovImm64Words u else 0
  have load : CodeBufExtends b1 cb → ∃ (m : UInt32) (t : ArmState) (c' : UInt64),
      HostRun base img m s b1 (i + w1) t ∧ Keeps m (fun _ => True) ∧
      r (.GPR (gprOf dst)) t = a.toBitVec ∧ rm ≠ 31#5 ∧ r (.GPR rm) t = c'.toBitVec ∧
      andVal is32 a c' = andVal is32 a c ∧ evalJcc is32 .set a c' = evalJcc is32 .set a c := by
    intro e
    cases isImm
    · obtain ⟨h1, h2⟩ := hr rfl
      exact ⟨0, s, c, .refl h, keeps_zero _, hla, sbpfGpr_ne_31 h1, h2, rfl, rfl⟩
    · obtain ⟨t, hrun, hv⟩ := run_mov (rd := xTmp1) (by decide) u h e
      have hu : is32 = true → u.toUInt32 = (sext32To64 aluImm).toUInt32 := by
        rintro rfl
        show (aluImm.toUInt32.toUInt64).toUInt32 = _
        rw [toUInt32_toUInt64, low32_sext]
      refine ⟨_, t, u, hrun, keeps_tmp1 _, (hrun.frame.gpr _
        (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 hd)))).trans hla, by show xTmp1 ≠ 31#5; decide,
        hv, ?_, ?_⟩
      · rw [hi rfl]
        cases is32
        · rfl
        · show (a.toUInt32 &&& u.toUInt32).toUInt64 = _
          rw [hu rfl]; rfl
      · rw [hi rfl]
        cases is32
        · rfl
        · show evalJcc32 .set a u = evalJcc32 .set a (sext32To64 aluImm)
          exact evalJcc32_congr _ rfl (hu rfl)
  cases hz : zeroTest cond cmpImm
  · -- `AND` into the scratch register, then a compare
    unfold emitFusedAndTest at ext; unfold measureFusedAndTest at L ⊢
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at ext L ⊢
    change CodeBufExtends (emitBcondToTarget (if is32 = true then
        emitCmp32FlagsToBuf (b1.emitArm64Word (if is32 then encodeAndReg32 xTmp2 (gprOf dst) rm
          else encodeAndReg64 xTmp2 (gprOf dst) rm)) cond xTmp2 true 31#5 cmpImm
      else emitCmp64FlagsToBuf (b1.emitArm64Word (if is32 then encodeAndReg32 xTmp2 (gprOf dst) rm
          else encodeAndReg64 xTmp2 (gprOf dst) rm)) cond xTmp2 true 31#5 cmpImm).1 _ tgt near) cb at ext
    have key : ∀ (w : BitVec 32), (w = if is32 then encodeAndReg32 xTmp2 (gprOf dst) rm
          else encodeAndReg64 xTmp2 (gprOf dst) rm) →
        CodeBufExtends (b1.emitArm64Word w) cb →
        ∃ (m : UInt32) (t : ArmState), HostRun base img m s (b1.emitArm64Word w) (i + w1 + 1) t ∧
          Keeps m (fun _ => True) ∧ r (.GPR xTmp2) t = (andVal is32 a c).toBitVec := by
      intro w hw e
      obtain ⟨m, t, c', hrun, hk, e1, h2, e2, hv, _⟩ := load ((CodeBufExtends.emitArm64Word _ w).trans e)
      cases is32 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw <;> subst hw
      · obtain ⟨t', hr', ht'⟩ := run_word (word_and64 ht2 h31 h2) hrun.here e
        exact ⟨_, t', hrun.trans hr', hk.or (keeps_tmp2 _), by rw [ht', ← hv, e1, e2]; rfl⟩
      · obtain ⟨t', hr', ht'⟩ := run_word (word_and32 ht2 h31 h2) hrun.here e
        refine ⟨_, t', hrun.trans hr', hk.or (keeps_tmp2 _), ?_⟩
        rw [ht', ← hv, e1, e2]
        simp only [andVal, ↓reduceIte]
        rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_and, uint64_toUInt32_toBitVec,
          uint64_toUInt32_toBitVec]
    cases is32 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ext L key ⊢
    · have hj := FlagHost.branch (res := evalJcc64 cond (andVal false a c) (sext32To64 cmpImm))
        (p := i + w1 + 1 + measureCmp64FlagsWords cond true cmpImm) near
        (fun e => by
          have hp : CodeBufExtends (b1.emitArm64Word (encodeAndReg64 xTmp2 (gprOf dst) rm)) cb :=
            (ext_cmp64 _ _ _ _ _ _).trans e
          obtain ⟨m, t, hrun, hk, hv⟩ := key _ rfl hp
          exact FlagHost.prepend hrun hk (cmp64_host (rhs := 31#5) (isImm := true) ht2 (by decide) hv
            (fun e => by cases e) (fun _ => rfl) hrun.here e)) ext (L.sub (by omega) (by simp only [w1, u, Bool.false_eq_true, ↓reduceIte]; omega))
      simp only [Nat.add_assoc] at hj ⊢
      exact hj
    · have hj := FlagHost.branch (res := evalJcc32 cond (andVal true a c) (sext32To64 cmpImm))
        (p := i + w1 + 1 + measureCmp32FlagsWords cond true cmpImm) near
        (fun e => by
          have hp : CodeBufExtends (b1.emitArm64Word (encodeAndReg32 xTmp2 (gprOf dst) rm)) cb :=
            (ext_cmp32 _ _ _ _ _ _).trans e
          obtain ⟨m, t, hrun, hk, hv⟩ := key _ rfl hp
          exact FlagHost.prepend hrun hk (cmp32_host (rhs := 31#5) (isImm := true) ht2 (by decide) hv
            (fun e => by cases e) (fun _ => rfl) hrun.here e)) ext (L.sub (by omega) (by simp only [w1, u, ↓reduceIte]; omega))
      simp only [Nat.add_assoc] at hj ⊢
      exact hj
  · -- `TST` and `B.EQ` / `B.NE`
    obtain ⟨rfl, hc⟩ := zeroTest_cases hz
    unfold emitFusedAndTest at ext; unfold measureFusedAndTest at L ⊢
    simp only [hz, ↓reduceIte] at ext L ⊢
    have hj := FlagHost.branch (b₁ := b1.emitArm64Word (if is32 then encodeTstReg32 (gprOf dst) rm
        else encodeTstReg64 (gprOf dst) rm)) (p := i + w1 + 1)
      (res := evalJcc is32 cond (andVal is32 a c) (sext32To64 0)) near
      (fun e => by
        obtain ⟨m, t, c', hrun, hk, e1, h2, e2, _, hv⟩ := load ((CodeBufExtends.emitArm64Word _ _).trans e)
        rw [hc, ← evalJcc_andSet, ← hv]
        have hs : FlagSpec (if is32 then encodeTstReg32 (gprOf dst) rm
            else encodeTstReg64 (gprOf dst) rm) Cond.ne
            (fun s => evalJcc is32 .set (.ofBitVec (r (.GPR (gprOf dst)) s))
              (.ofBitVec (r (.GPR rm) s))) := by
          cases is32
          · exact flag_tst64 h31 h2
          · exact flag_tst32 h31 h2
        cases hne : cond == .ne
        · exact FlagHost.prepend hrun hk (flags_word real_eq hs.invert hrun.here e (by rw [e1, e2]; rfl))
        · exact FlagHost.prepend hrun hk (flags_word real_ne hs hrun.here e (by rw [e1, e2]; rfl)))
      ext (L.sub (by omega) (by simp only [w1, u]; omega))
    simp only [Nat.add_assoc, Nat.add_zero] at hj ⊢
    exact hj

end Host

/-! ## Slots -/

section Slots
variable {base : BitVec 64} {im : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler}
  {st : PackedIrState} {s : ArmState} {n : Nat}

/-- A branch that writes no register, as a slot. -/
theorem slot_of_jump {next q : Nat} (hrel : Boundary s st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (charged st next))
    (host : ∃ m, Keeps m (fun _ => True) ∧ Jumps base im m s q) :
    SlotStep Quiet base im ir sys st s n next q := by
  obtain ⟨m, hk, k, t, hrun, hf, hat⟩ := host
  exact slotStep_charged hrel guest hk hrun hf hat rfl

theorem cu_two (cu : Int64) : cu - 1 - 1 = cu - Int64.ofInt ((2 : Nat) : Int) := by
  apply Int64.toBitVec_inj.mp
  change cu.toBitVec - 1#64 - 1#64 = cu.toBitVec - 2#64
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The ALU half's guest result. -/
def evalAlu (is32 : Bool) (ver : Version) (op : AluOp) (isImm : Bool) (a c : UInt64) :
    Option UInt64 :=
  if is32 then evalAlu32 ver op isImm a c else evalAlu64 ver op isImm a c

/-- The guest state between the two halves of a `fusedCmpBranch`. -/
def fusedMid (st : PackedIrState) (aop : AluOp) (dst : Reg) (v : UInt64) : PackedIrState :=
  if fusedWritesDst aop then wrote st dst v (st.vm.pc + 1) else charged st (st.vm.pc + 1)

theorem guest_fused {is32 isImm : Bool} {aop : AluOp} {cond : JmpCond} {dst src : Reg}
    {off : Int16} {aluImm cmpImm : Int32} {v : UInt64}
    (hcu : (2 : Int) ≤ st.vm.cu.toInt) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fusedCmpBranch is32 isImm aop cond dst src off aluImm cmpImm)
    (hv : evalAlu is32 ir.version aop isImm (st.vm.getReg dst)
      (if isImm then sext32To64 aluImm else st.vm.getReg src) = some v) :
    ∃ short, stepPackedIr ir sys st = .contSpan 1 (charged (fusedMid st aop dst v)
      (if evalJcc is32 cond v (sext32To64 cmpImm) then jumpPcOf (st.vm.pc + 1) off
       else st.vm.pc + 2)) short := by
  have hcu0 : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 1) hcu
  have hcu1 : ¬ st.vm.cu - 1 ≤ 0 := by
    apply cu_pos_of_funded (m := 0)
    rw [cu_pred_toInt (by omega)]
    omega
  have hv' : (if is32 = true then evalAlu32 ir.version aop isImm
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
        (if isImm = true then sext32To64 aluImm else VmState.getReg { st.vm with cu := st.vm.cu - 1 } src)
      else evalAlu64 ir.version aop isImm (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
        (if isImm = true then sext32To64 aluImm else VmState.getReg { st.vm with cu := st.vm.cu - 1 } src))
      = some v := hv
  rw [stepPackedIr_hot hcu0 hpc hcold hop]
  simp only [stepOpView, hv', hcu1, ↓reduceIte, IrOpView.slotSpan]
  cases hw : fusedWritesDst aop
  · rw [show fusedMid st aop dst v = charged st (st.vm.pc + 1) by simp [fusedMid, hw]]
    exact ⟨_, rfl⟩
  · rw [show fusedMid st aop dst v = wrote st dst v (st.vm.pc + 1) by simp [fusedMid, hw]]
    exact ⟨_, rfl⟩

theorem quiet_trans {st' st'' : PackedIrState} {t u : ArmState} (h₁ : Quiet st s st' t)
    (h₂ : Quiet st' t st'' u) : Quiet st s st'' u :=
  ⟨(h₁.1.trans h₂.1).weaken (by decide) (by decide), h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

/-- The second half of a `fusedCmpBranch`: a boundary at the state between the halves, and a
    jump that writes no guest register. -/
theorem span_of_halves {aop : AluOp} {dst : Reg} {v : UInt64} {next q : Nat} {t : ArmState}
    {k : Nat} (hrun : StepN arm64HostMachine k s t)
    (hmid : Boundary t (fusedMid st aop dst v) (n + 1)) (hq : Quiet st s (fusedMid st aop dst v) t)
    (guest : ∃ short, stepPackedIr ir sys st = .contSpan 1 (charged (fusedMid st aop dst v) next) short)
    (host : ∃ m, Keeps m (fun _ => True) ∧ Jumps base im m t q) :
    SpanStep Quiet base im ir sys st s 2 n next q := by
  obtain ⟨m, hk, k₂, u, r₂, f₂, a₂⟩ := host
  obtain ⟨short, hg⟩ := guest
  refine ⟨_, u, k + k₂, .inr ⟨short, hg, by omega⟩, rfl, ?_, ?_, rfl, hrun.trans r₂,
    boundary_charged hmid f₂ hk, a₂, quiet_trans hq ⟨quietFrame f₂ hk.2.2 rfl, rfl, rfl, rfl⟩⟩
  · rw [← cu_two]
    unfold fusedMid charged; split <;> rfl
  · unfold fusedMid; split <;> simp [charged, wrote, PackedIrState.setReg, VmState.setReg,
      PackedIrState.clearWins]

end Slots

/-! ## The branch fragment -/

/-- Direct branch slots. The ALU half of a fused branch must be trap free, which every op the
    fusion pass emits is. -/
def branchSlot : IrOpView → Bool
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => true
  | .fusedCmpBranch _ _ aop _ _ _ _ _ _ => trapFree aop
  | _ => false

/-- Guest pc of the taken edge. -/
def takenPc (pc : Nat) : IrOpView → Nat
  | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    jumpPcOf pc off
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => jumpPcOf (pc + 1) off
  | _ => 0

/-- The bit-test form of a fused `and`. -/
def bitForm (isImm : Bool) (aop : AluOp) (cond : JmpCond) (aluImm cmpImm : Int32) : Bool :=
  isImm && aop == .and && aluImm == 1 && zeroTest cond cmpImm

/-- Signed word reach of the slot's branch to block `tgt`, as the emitter selects it. -/
def reachBits (env : EmitEnv) (tgt : UInt32) : IrOpView → Nat
  | .ja _ => 25
  | .fusedCmpBranch _ isImm aop cond _ _ _ aluImm cmpImm =>
    if bitForm isImm aop cond aluImm cmpImm then (if env.bitNear tgt then 13 else 25)
    else condBits (env.isNearBlock tgt)
  | _ => condBits (env.isNearBlock tgt)

/-- **Every direct branch slot** of an operand-well-formed program. One guest step, consuming
    the slot's whole cost, is matched by the slot's words. It goes to the target's word with the
    guest at the target pc, or past the slot with the guest at the next pc. -/
theorem sim_branch (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv}
    {i j n : Nat} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {s : ArmState}
    (hwf : OperandWf ir) (hver : env.ver = ir.version)
    (hb : branchSlot (ir.getSlot st.vm.pc) = true) (hsize : 11 ≤ st.vm.regs.size)
    (hcu : ((ir.getSlot st.vm.pc).maxCu : Int) ≤ st.vm.cu.toInt) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st (n + (ir.getSlot st.vm.pc).maxCu)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (L : Link cb offs (env.pcToBlockId (takenPc st.vm.pc (ir.getSlot st.vm.pc))) i
      (measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) j
      (reachBits env (env.pcToBlockId (takenPc st.vm.pc (ir.getSlot st.vm.pc))) (ir.getSlot st.vm.pc)))
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (ir.getSlot st.vm.pc)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ taken : Bool, SpanStep Quiet base (applyArm64Fixups cb offs) ir sys st s
      (ir.getSlot st.vm.pc).maxCu n
      (if taken then takenPc st.vm.pc (ir.getSlot st.vm.pc)
       else st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (if taken then j else i + measureOpWords env st.vm.pc (ir.getSlot st.vm.pc)) := by
  have hok := hwf _ hpc
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  generalize hop : ir.getSlot st.vm.pc = op at hb hcu hrel L ext hok ⊢
  cases op <;> simp only [branchSlot, Bool.false_eq_true] at hb
  case ja off =>
    have hc : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 0) hcu
    have hle := ext.bytesPrefix.1
    rw [emitOpToBuf_size] at hle
    exact ⟨true, (sim_ja base hc hpc hcold hop hrel
      (L.site here (by omega) (Nat.le_refl _) (by simp [measureOpWords])) ext hat).span⟩
  case jcc64Reg cond dst src off =>
    have hc : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 0) hcu
    simp only [IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨_, (slot_of_jump hrel (guest_jcc64Reg hc hpc hcold hop) ?_).span⟩
    have hj := FlagHost.branch (env.isNearBlock (env.pcToBlockId (jumpPcOf st.vm.pc off)))
      (cmp64_host (isImm := false) (imm := 0) (cond := cond) (sbpfGpr_ne_31 hok.1.1)
        (sbpfGpr_ne_xTmp1 hok.1.1) (boundaryReg hrel hok.1.1)
        (fun _ => ⟨sbpfGpr_ne_31 hok.1.2, boundaryReg hrel hok.1.2⟩) (fun e => by cases e) here)
      ext (L.sub (by omega) (by simp only [measureOpWords]; omega))
    rw [Nat.add_assoc] at hj
    exact hj
  case jcc32Reg cond dst src off =>
    have hc : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 0) hcu
    simp only [IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨_, (slot_of_jump hrel (guest_jcc32Reg hc hpc hcold hop) ?_).span⟩
    have hj := FlagHost.branch (env.isNearBlock (env.pcToBlockId (jumpPcOf st.vm.pc off)))
      (cmp32_host (isImm := false) (imm := 0) (cond := cond) (sbpfGpr_ne_31 hok.1.1)
        (sbpfGpr_ne_xTmp1 hok.1.1) (boundaryReg hrel hok.1.1)
        (fun _ => ⟨sbpfGpr_ne_31 hok.1.2, boundaryReg hrel hok.1.2⟩) (fun e => by cases e) here)
      ext (L.sub (by omega) (by simp only [measureOpWords]; omega))
    rw [Nat.add_assoc] at hj
    exact hj
  case jcc64Imm cond dst off imm =>
    have hc : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 0) hcu
    simp only [IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨_, (slot_of_jump hrel (guest_jcc64Imm hc hpc hcold hop)
      (immJcc_host (is32 := false) hok.1 (boundaryReg hrel hok.1) here ext L)).span⟩
  case jcc32Imm cond dst off imm =>
    have hc : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 0) hcu
    simp only [IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨_, (slot_of_jump hrel (guest_jcc32Imm hc hpc hcold hop)
      (immJcc_host (is32 := true) hok.1 (boundaryReg hrel hok.1) here ext L)).span⟩
  case fusedCmpBranch is32 isImm aop cond dst src off aluImm cmpImm =>
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨-, hd⟩, hsrc⟩, hclass⟩, _⟩, _⟩ := hok
    have hd11 : dst.toNat < 11 := by omega
    have hsrc' : isImm = false → src.toNat < 11 := fun e => hsrc.resolve_left (by rw [e]; decide)
    have hda := boundaryReg hrel hd11
    cases hw' : fusedWritesDst aop
    · -- `and`: a test
      obtain rfl : aop = .and := by cases aop <;> first | rfl | cases hw'
      have hv : evalAlu is32 ir.version .and isImm (st.vm.getReg dst)
          (if isImm then sext32To64 aluImm else st.vm.getReg src) =
          some (andVal is32 (st.vm.getReg dst) (if isImm then sext32To64 aluImm else st.vm.getReg src)) := by
        cases is32 <;> rfl
      have hmid : Boundary s (fusedMid st .and dst (andVal is32 (st.vm.getReg dst)
          (if isImm then sext32To64 aluImm else st.vm.getReg src))) (n + 1) :=
        boundary_charged (n := n + 1) hrel (.refl defaultZoneMap s hrel.1) (keeps_zero _)
      refine ⟨_, span_of_halves (.zero s) hmid
        ⟨quietFrame (.refl defaultZoneMap s hrel.1) scratch_zero rfl, rfl, rfl, rfl⟩
        (guest_fused hcu hpc hcold hop hv) ?_⟩
      unfold emitOpToBuf at ext; unfold measureOpWords at L ⊢
      dsimp only at ext L ⊢
      unfold reachBits at L
      cases hbit : bitForm isImm .and cond aluImm cmpImm <;> unfold bitForm at hbit <;>
        simp only [hbit, bitForm, fusedWritesDst, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte] at ext L ⊢
      · exact fusedAnd_host hd11 hda (fun e => ⟨hsrc' e, by
          rw [e]; exact boundaryReg hrel (hsrc' e)⟩) (fun e => by rw [e]; rfl) here ext L
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbit
        obtain ⟨⟨⟨hi, _⟩, ha1⟩, hz⟩ := hbit
        subst hi ha1
        obtain ⟨rfl, hcc⟩ := zeroTest_cases hz
        have hj := run_bit (sbpfGpr_ne_31 hd11) (cond == .ne)
          (env.bitNear (env.pcToBlockId (jumpPcOf (st.vm.pc + 1) off))) here ext L
        have hbitv : evalJcc is32 cond (andVal is32 (st.vm.getReg dst) (sext32To64 1)) (sext32To64 0) =
            ((r (.GPR (gprOf dst)) s).getLsbD 0 == (cond == .ne)) := by
          rw [hda, ← lowBitTest _ is32, hcc]
          have e1 : sext32To64 1 = 1 := by decide
          have e2 : ((if (cond == .ne) = true then JmpCond.ne else JmpCond.eq) == .ne) = (cond == .ne) := by
            cases (cond == JmpCond.ne) <;> rfl
          rw [e1, e2, ← zeroHolds_eq]
          have e3 : setWidth 32 (andVal true (st.vm.getReg dst) 1).toBitVec =
              setWidth 32 (st.vm.getReg dst).toBitVec &&& 1#32 := by
            rw [← uint64_toUInt32_toBitVec]
            show (((st.vm.getReg dst).toUInt32 &&& (1 : UInt64).toUInt32).toUInt64).toUInt32.toBitVec = _
            rw [toUInt32_toUInt64, UInt32.toBitVec_and, uint64_toUInt32_toBitVec]; rfl
          have e4 : (andVal false (st.vm.getReg dst) 1).toBitVec =
              (st.vm.getReg dst).toBitVec &&& 1#64 := rfl
          cases is32 <;> cases (cond == JmpCond.ne) <;>
            simp only [zeroHolds, e3, e4, Bool.false_eq_true, ↓reduceIte, ne_eq, decide_not]
        simp only [↓reduceIte]
        rw [hbitv]
        exact ⟨0, keeps_zero _, hj⟩
    · -- a writing op: its ALU slot, then the branch on `dst`
      have hbf : (isImm && aop == .and && aluImm == 1 && zeroTest cond cmpImm) = false := by
        have h : (aop == .and) = false := by
          cases aop <;> first | rfl | exact absurd hw' (by decide)
        simp [h]
      have hcl : is32 = true → alu32OpOk aop = true := fun e => by rw [e] at hclass; exact hclass
      obtain ⟨v, hv⟩ : ∃ v, evalAlu is32 ir.version aop isImm (st.vm.getReg dst)
          (if isImm then sext32To64 aluImm else st.vm.getReg src) = some v := by
        unfold evalAlu
        cases is32
        · exact evalAlu64_trapFree _ hb _ _ _
        · exact evalAlu32_trapFree _ hb (hcl rfl) _ _ _
      unfold emitOpToBuf at ext; unfold measureOpWords at L ⊢
      dsimp only at ext L ⊢
      unfold reachBits bitForm at L
      simp only [hbf, hw', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ext L ⊢
      have ext1 := (ext_immJcc _ _ _ _ _ _ _ (Nat.lt_of_le_of_lt ext.bytesPrefix.1 L.small)).trans ext
      have halu : AluHost base (applyArm64Fixups cb offs) dst s
          (if is32 = true then
            if isImm = true then emitAlu32ImmToBuf b env.ver aop dst aluImm
              (env.divZeroStubOf st.vm.pc) (env.divOvfStubOf st.vm.pc)
            else emitAlu32RegToBuf b env.ver aop dst src (env.divZeroStubOf st.vm.pc)
              (env.divOvfStubOf st.vm.pc)
          else
            if isImm = true then emitAlu64ImmToBuf b env.ver aop dst aluImm
              (env.divZeroStubOf st.vm.pc) (env.divOvfStubOf st.vm.pc)
            else emitAlu64RegToBuf b aop dst src (env.divZeroStubOf st.vm.pc)
              (env.divOvfStubOf st.vm.pc))
          (i + if is32 = true then
              if isImm = true then measureAlu32ImmWords env.ver aop aluImm
              else measureAlu32RegWords env.ver aop
            else
              if isImm = true then measureAlu64ImmWords env.ver aop aluImm
              else measureAlu64RegWords aop dst src) v := by
        cases is32 <;> cases isImm <;>
          simp only [Bool.false_eq_true, ↓reduceIte, evalAlu] at ext1 hv hclass ⊢
        · exact alu64Reg_host _ _ hd (hsrc' rfl) (by simpa using hclass) hb hda
            (boundaryReg hrel (hsrc' rfl)) hv here ext1
        · exact alu64Imm_host _ _ hd hb hda (by rw [hver]; exact hv) here ext1
        · exact alu32Reg_host _ _ hd (hsrc' rfl) hb hda (boundaryReg hrel (hsrc' rfl))
            (by rw [hver]; exact hv) here ext1
        · exact alu32Imm_host _ _ hd hb hda (by rw [hver]; exact hv) here ext1
      obtain ⟨m, t, ⟨⟨k, hrun⟩, hf, hhere⟩, hk, hvt⟩ := halu
      have emid : fusedMid st aop dst v = wrote st dst v (st.vm.pc + 1) := by simp [fusedMid, hw']
      have hq : Quiet st s (fusedMid st aop dst v) t := by
        rw [emid]
        exact ⟨quietFrame hf hk.2.2 rfl, rfl, rfl, vmState_getReg_setReg_ne _ dst 10 v
          (fun h => by rw [← h] at hd; exact absurd hd (by decide))⟩
      refine ⟨_, span_of_halves hrun (by
        rw [emid]; exact boundary_wrote (n := n + 1) hd11 hsize hrel hf hk hvt) hq
        (guest_fused hcu hpc hcold hop hv) ?_⟩
      have hj := immJcc_host hd11 hvt hhere ext (L.sub (by omega) (by omega))
      rw [Nat.add_assoc] at hj
      exact hj

#trjitt_verify_axioms immJcc_host
#trjitt_verify_axioms fusedAnd_host
#trjitt_verify_axioms guest_fused
#trjitt_verify_axioms sim_branch

end Trjitt.Backend.Arm64OpSimBranch
