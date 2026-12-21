import Trjitt.Backend.Arm64OpSim

/-!
# Straight-line slices and block entry against emitted ARM64 words

`SlotStep E` is one guest step matched by host steps between two block-interior boundaries,
with effect `E` on the state the boundary does not describe. `SlotSim E base frag` says every
slot in the fragment `frag` has one, wherever its words sit in the relocated image. `Quiet` is
the effect of slots that only compute in registers. `sim_run` chains slots along any contiguous layout (`Laid`) for any
fragment, and `sim_block_small` / `sim_block_large` put the block header in front.
A new op family costs a guest case lemma and the host spec of its words.
-/

namespace Trjitt.Backend.Arm64SliceSim

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim

/-! ## Register footprints that leave the boundary intact -/

/-- The footprint `m` does not contain the host register `reg`. -/
def Spares (m : UInt32) (reg : BitVec 5) : Prop := ((m &&& regBit reg.toNat) == 0) = true

theorem spares_regBit {a reg : BitVec 5} (h : a ≠ reg) : Spares (regBit a.toNat) reg :=
  regBit_disj_of_ne h

theorem spares_flags {reg : BitVec 5} (h : reg ≠ 31#5) : Spares flagsBit reg := by
  change Spares (regBit (31#5).toNat) reg
  exact spares_regBit (Ne.symm h)

theorem spares_or {m₁ m₂ : UInt32} {reg : BitVec 5} (h₁ : Spares m₁ reg) (h₂ : Spares m₂ reg) :
    Spares (m₁ ||| m₂) reg := by
  unfold Spares at h₁ h₂ ⊢
  rw [u32_and_eq_zero_iff] at h₁ h₂ ⊢
  rw [UInt32.toBitVec_or]
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  have a := congrArg (fun x => x.getLsbD k) h₁
  have c := congrArg (fun x => x.getLsbD k) h₂
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at a c ⊢
  cases ha : m₁.toBitVec.getLsbD k <;> cases hb : m₂.toBitVec.getLsbD k <;>
    cases hm : (regBit reg.toNat).toBitVec.getLsbD k <;> simp [ha, hb, hm] at a c ⊢

/-- Host registers a fast-path slot may clobber: the registers of guest `r0..r9`, the meter,
    the three scratch registers and the flags. The context pointer, the register of guest
    `r10`, both window registers, the call depth, the pinned frame pointer, `x29` and `x30`
    lie outside it. -/
def scratchMask : UInt32 := 0x8000F7FE

/-- The footprint `m` lies inside the scratch footprint. -/
def Scratch (m : UInt32) : Prop := ((m &&& scratchMask) == m) = true

theorem scratch_or {m₁ m₂ : UInt32} (h₁ : Scratch m₁) (h₂ : Scratch m₂) : Scratch (m₁ ||| m₂) := by
  unfold Scratch at h₁ h₂ ⊢
  simp only [beq_iff_eq] at h₁ h₂ ⊢
  have a := congrArg UInt32.toBitVec h₁
  have c := congrArg UInt32.toBitVec h₂
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at a c ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  have a' := congrArg (fun x => x.getLsbD k) a
  have c' := congrArg (fun x => x.getLsbD k) c
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at a' c' ⊢
  cases h1 : m₁.toBitVec.getLsbD k <;> cases h2 : m₂.toBitVec.getLsbD k <;>
    cases h3 : scratchMask.toBitVec.getLsbD k <;> simp [h1, h2, h3] at a' c' ⊢

theorem scratch_dst {dst : Reg} (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) :
    Scratch (regBit (gprOf dst).toNat) := by
  have h : ∀ k : Fin 10, ((regBit (sbpfGpr k.val).toNat &&& scratchMask) ==
      regBit (sbpfGpr k.val).toNat) = true := by decide
  exact h ⟨dst.toNat, by omega⟩

theorem scratch_tmp1 : Scratch (regBit xTmp1.toNat) := by unfold Scratch; decide
theorem scratch_cu : Scratch (regBit xCu.toNat) := by unfold Scratch; decide
theorem scratch_flags : Scratch flagsBit := by unfold Scratch; decide
theorem scratch_zero : Scratch 0 := by unfold Scratch; decide

/-- A register outside the scratch footprint is spared by every footprint inside it. -/
theorem Scratch.spares {m : UInt32} (h : Scratch m) {reg : BitVec 5}
    (hr : Spares scratchMask reg) : Spares m reg :=
  u32_and_subset_zero h hr

/-- The footprint stays inside the scratch footprint and spares the meter and every guest
    register whose index satisfies `P`. -/
def Keeps (m : UInt32) (P : Nat → Prop) : Prop :=
  Spares m xCu ∧ (∀ j, j < 11 → P j → Spares m (sbpfGpr j)) ∧ Scratch m

theorem Keeps.or {m₁ m₂ : UInt32} {P : Nat → Prop} (h₁ : Keeps m₁ P) (h₂ : Keeps m₂ P) :
    Keeps (m₁ ||| m₂) P :=
  ⟨spares_or h₁.1 h₂.1, fun j hj hp => spares_or (h₁.2.1 j hj hp) (h₂.2.1 j hj hp),
    scratch_or h₁.2.2 h₂.2.2⟩

theorem Keeps.mono {m : UInt32} {P Q : Nat → Prop} (h : Keeps m P) (hq : ∀ j, Q j → P j) :
    Keeps m Q :=
  ⟨h.1, fun j hj hp => h.2.1 j hj (hq j hp), h.2.2⟩

theorem keeps_dst {dst : Reg} (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) :
    Keeps (regBit (gprOf dst).toNat) (· ≠ dst.toNat) :=
  ⟨spares_regBit (sbpfGpr_ne_xCu hd), fun _ hj hne =>
    spares_regBit (fun h => hne (sbpfGpr_inj hj hd h.symm)), scratch_dst hd h10⟩

theorem keeps_tmp1 (P : Nat → Prop) : Keeps (regBit xTmp1.toNat) P :=
  ⟨spares_regBit (by decide), fun _ hj _ => spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 hj)),
    scratch_tmp1⟩

theorem keeps_flags (P : Nat → Prop) : Keeps flagsBit P :=
  ⟨spares_flags (by decide), fun _ hj _ => spares_flags (sbpfGpr_ne_31 hj), scratch_flags⟩

theorem keeps_zero (P : Nat → Prop) : Keeps 0 P :=
  ⟨by simp [Spares], fun _ _ _ => by simp [Spares], scratch_zero⟩

/-! ## Guest states after a fast-path slot -/

/-- One CU charged, `dst` written, control at `next`. -/
def wrote (st : PackedIrState) (dst : Reg) (v : UInt64) (next : Nat) : PackedIrState :=
  PackedIrState.setReg
    { st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false } dst v next

/-- One CU charged, no register written, control at `next`. -/
def charged (st : PackedIrState) (next : Nat) : PackedIrState :=
  PackedIrState.clearWins { st.vm with cu := st.vm.cu - 1, pc := next } false

theorem boundaryReg {s : ArmState} {st : PackedIrState} {n : Nat} (h : Boundary s st n)
    {dst : Reg} (hd : dst.toNat < 11) :
    r (.GPR (gprOf dst)) s = (st.vm.getReg dst).toBitVec := by
  have h' := h.2.2 ⟨dst.toNat, hd⟩
  simpa [gprOf] using h'

theorem boundary_of_frame {zones : ZoneMap} {m : UInt32} {z : UInt8} {s t : ArmState}
    {st st' : PackedIrState} {n : Nat}
    (hrel : Boundary s st (n + 1)) (hf : Arm64Frame zones m z s t)
    (hcu : st'.vm.cu = st.vm.cu - 1) (hm : Spares m xCu)
    (hregs : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = (st'.vm.getReg k.val.toUInt8).toBitVec) :
    Boundary t st' n := by
  refine ⟨hf.err, ?_, hregs⟩
  rw [hf.gpr xCu hm, hrel.2.1, hcu]
  exact cu_refund_step st.vm.cu n

theorem boundary_wrote {zones : ZoneMap} {m : UInt32} {z : UInt8} {s t : ArmState}
    {st : PackedIrState} {n next : Nat} {dst : Reg} {v : UInt64}
    (hd : dst.toNat < 11) (hsize : st.vm.regs.size = 11)
    (hrel : Boundary s st (n + 1)) (hf : Arm64Frame zones m z s t)
    (hm : Keeps m (· ≠ dst.toNat))
    (hval : r (.GPR (gprOf dst)) t = v.toBitVec) :
    Boundary t (wrote st dst v next) n := by
  refine boundary_of_frame hrel hf rfl hm.1 (fun k => ?_)
  by_cases hk : k.val = dst.toNat
  · have hreg : k.val.toUInt8 = dst := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      show (UInt8.ofNat k.val).toNat = dst.toNat
      rw [UInt8.toNat_ofNat', hk]
      exact Nat.mod_eq_of_lt (by omega)
    have hgpr : sbpfGpr k.val = gprOf dst := by rw [hk]; rfl
    rw [hgpr, hval, hreg]
    change v.toBitVec = (VmState.getReg (VmState.setReg _ dst v) dst).toBitVec
    rw [vmState_getReg_setReg_self _ dst v (by change dst.toNat < st.vm.regs.size; omega)]
  · have hregNe : k.val.toUInt8 ≠ dst := by
      intro h
      apply hk
      have := congrArg UInt8.toNat h
      have hlt : k.val < 256 := by omega
      simpa [Nat.toUInt8, Nat.mod_eq_of_lt hlt] using this
    rw [hf.gpr (sbpfGpr k.val) (hm.2.1 k.val k.isLt hk), hrel.2.2 k]
    change _ = (VmState.getReg (VmState.setReg _ dst v) k.val.toUInt8).toBitVec
    rw [vmState_getReg_setReg_ne _ dst k.val.toUInt8 v hregNe]
    rfl

theorem boundary_charged {zones : ZoneMap} {m : UInt32} {z : UInt8} {s t : ArmState}
    {st : PackedIrState} {n next : Nat}
    (hrel : Boundary s st (n + 1)) (hf : Arm64Frame zones m z s t)
    (hm : Keeps m (fun _ => True)) :
    Boundary t (charged st next) n := by
  refine boundary_of_frame hrel hf rfl hm.1 (fun k => ?_)
  rw [hf.gpr (sbpfGpr k.val) (hm.2.1 k.val k.isLt trivial), hrel.2.2 k]
  rfl

/-! ## One slot -/

/-- What a slot did to the state outside the boundary relation: guest state before, host
    state before, guest state after, host state after. -/
abbrev Effect := PackedIrState → ArmState → PackedIrState → ArmState → Prop

/-- The effect of a slot that only computes in registers. On the host, every register outside
    the scratch footprint and all of memory are unchanged; on the guest, memory, the call
    stack and `r10` are unchanged. -/
def Quiet : Effect := fun st s st' t =>
  Arm64Frame defaultZoneMap scratchMask 0 s t ∧ st'.vm.mem = st.vm.mem ∧
  st'.vm.frames = st.vm.frames ∧ st'.vm.getReg 10 = st.vm.getReg 10

/-- A frame that writes no memory and stays inside the scratch footprint, for any zone map. -/
theorem quietFrame {zones : ZoneMap} {m : UInt32} {z : UInt8} {s t : ArmState}
    (hf : Arm64Frame zones m z s t) (hm : Scratch m) (hz : z = 0) :
    Arm64Frame defaultZoneMap scratchMask 0 s t := by
  subst hz
  exact ⟨hf.err, hf.prog, hf.sp, fun reg h => hf.gpr reg (hm.spares h),
    fun h => hf.flags (u32_and_subset_zero hm h), fun addr _ => congrFun hf.mem_eq_of_pure addr⟩

/-- One guest step from `st`, matched by host steps from `s`, lands on a boundary with `n`
    units of the block debit still to consume, guest control at `next`, host at word `i'`,
    with effect `E` on everything the boundary does not describe. -/
def SlotStep (E : Effect) (base : BitVec 64) (img : ByteArray) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (s : ArmState) (n next i' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
    stepPackedIr ir sys st = .cont st' ∧ st'.vm.pc = next ∧ st'.vm.cu = st.vm.cu - 1 ∧
    st'.vm.regs.size = st.vm.regs.size ∧ st'.coldMidBlock = false ∧
    StepN arm64HostMachine k s t ∧ Boundary t st' n ∧ AtWord base img i' t ∧ E st s st' t

theorem slotStep_wrote {zones : ZoneMap} {m : UInt32} {z : UInt8} {base : BitVec 64}
    {img : ByteArray} {i k n next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s t : ArmState} {dst : Reg} {v : UInt64}
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11)
    (hrel : Boundary s st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st dst v next))
    (hm : Keeps m (· ≠ dst.toNat))
    (hstep : StepN arm64HostMachine k s t) (hf : Arm64Frame zones m z s t)
    (hat : AtWord base img (i + k) t) (hval : r (.GPR (gprOf dst)) t = v.toBitVec)
    (hz : z = 0 := by decide) :
    SlotStep Quiet base img ir sys st s n next (i + k) :=
  ⟨_, t, k, guest, rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, hstep,
    boundary_wrote hd hsize hrel hf hm hval, hat, quietFrame hf hm.2.2 hz, rfl, rfl,
    vmState_getReg_setReg_ne _ dst 10 v (fun h => h10 (by rw [← h]; rfl))⟩

theorem slotStep_charged {zones : ZoneMap} {m : UInt32} {z : UInt8} {base : BitVec 64}
    {img : ByteArray} {i' k n next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s t : ArmState}
    (hrel : Boundary s st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (charged st next))
    (hm : Keeps m (fun _ => True))
    (hstep : StepN arm64HostMachine k s t) (hf : Arm64Frame zones m z s t)
    (hat : AtWord base img i' t) (hz : z = 0 := by decide) :
    SlotStep Quiet base img ir sys st s n next i' :=
  ⟨_, t, k, guest, rfl, rfl, rfl, rfl, hstep, boundary_charged hrel hf hm, hat,
    quietFrame hf hm.2.2 hz, rfl, rfl, rfl⟩

/-- The host ends exactly where the slot's words end. -/
theorem SlotStep.at_measure {E : Effect} {base : BitVec 64} {img : ByteArray} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {s : ArmState} {n next i k pc : Nat}
    {b : CodeBuf} {env : EmitEnv} {op : IrOpView}
    (h : SlotStep E base img ir sys st s n next (i + k)) (hsz : b.bytes.size = 4 * i)
    (hk : (emitOpToBuf b env pc op).bytes.size = 4 * (i + k)) :
    SlotStep E base img ir sys st s n next (i + measureOpWords env pc op) := by
  have h1 := emitOpToBuf_size b env pc op
  have hkm : k = measureOpWords env pc op := by omega
  rw [← hkm]
  exact h

/-! ## Guest case lemmas -/

theorem stepPackedIr_hot {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {op : IrOpView}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) :
    stepPackedIr ir sys st = stepOpView ir sys op { st with coldMidBlock := false } false := by
  unfold stepPackedIr
  rw [ite_eq_right hcu, ite_eq_right (Nat.not_le.mpr hpc), hcold, Bool.false_and,
    ite_eq_right (by decide), hop]

theorem guest_alu64Imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst : Reg} {imm : Int32} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop dst imm)
    (hv : evalAlu64 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have hv' : evalAlu64 ir.version aop true
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst) (sext32To64 imm) = some v := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_lddw {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {dst : Reg} {imm : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .lddw dst imm) :
    stepPackedIr ir sys st = .cont (wrote st dst imm (st.vm.pc + 2)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_ja {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .ja off) :
    stepPackedIr ir sys st = .cont (charged st (jumpPcOf st.vm.pc off)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, Bool.false_and]
  rfl

theorem guest_jcc64Reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst src : Reg} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc64Reg cond dst src off) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc64 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_jcc32Reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst src : Reg} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc32Reg cond dst src off) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc32 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

/-! ## Layout helpers for words without relocations -/

theorem mov_fixups (b : CodeBuf) (rd : BitVec 5) (u : UInt64) :
    (emitMovImm64ToBuf b rd u).fixups = b.fixups := by
  unfold emitMovImm64ToBuf
  dsimp only
  repeat first | split | rfl

theorem addDelta_fixups (b : CodeBuf) (rd rn : BitVec 5) (d : Int32) :
    (emitAddImm64DeltaToBuf b rd rn d).fixups = b.fixups := by
  unfold emitAddImm64DeltaToBuf
  dsimp only
  repeat' split
  all_goals first | rfl | exact mov_fixups _ _ _

/-- The constant materialised into the scratch register, then positioned at the next word. -/
theorem host_movTmp {zones : ZoneMap} {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32}
    {i : Nat} {u : UInt64} {w : BitVec 32} {s : ArmState}
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends ((emitMovImm64ToBuf b xTmp1 u).emitArm64Word w) cb)
    (herr : r .ERR s = .None) (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ s1, StepN arm64HostMachine (measureMovImm64Words u) s s1 ∧
      Arm64Frame zones (regBit xTmp1.toNat) 0 s s1 ∧
      CodeBuf.LoadedArm64 s1 base (applyArm64Fixups cb offs) ∧
      r (.GPR xTmp1) s1 = u.toBitVec ∧
      r .PC s1 = wordAddr base (i + measureMovImm64Words u) ∧
      fetch_inst (wordAddr base (i + measureMovImm64Words u)) s1 = some w := by
  have hfix := mov_fixups b xTmp1 u
  have hle : b.bytes.size ≤ (emitMovImm64ToBuf b xTmp1 u).bytes.size := by
    rw [emitMovImm64ToBuf_size]; omega
  have ext1 : CodeBufExtends (emitMovImm64ToBuf b xTmp1 u) cb :=
    (CodeBufExtends.emitArm64Word _ w).trans ext
  obtain ⟨hf, hl, hpc, hv⟩ := (IndexedWinGuard.emitMovImm64ToBuf_spec_at zones base _ b i xTmp1 u
    (by decide) (emittedAt_final (offs := offs) hw hsz hfix hle ext1)).sound s herr hat
  exact ⟨_, stepN_arm64HostMachine_of_runSteps _ s, hf, hl, hv, hpc,
    fetch_emitted_word (hw.of_appendBytes hfix hle)
      (by rw [emitMovImm64ToBuf_size, hsz]; omega) ext hl⟩

/-! ## Slots that write one register -/

/-- A slot emitted as a single word writing `dst`. -/
theorem sim_word1 (zones : ZoneMap) (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32}
    {env : EmitEnv} {i n next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {op : IrOpView} {dst : Reg} {v : UInt64} {w : BitVec 32}
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11) (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (hemit : emitOpToBuf b env st.vm.pc op = b.emitArm64Word w)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc op) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (guest : stepPackedIr ir sys st = .cont (wrote st dst v next))
    (host : fetch_inst (wordAddr base i) s = some w →
      Arm64Frame zones (regBit (gprOf dst).toNat) 0 s (runSteps stepi_arm64_ext 1 s) ∧
      r .PC (runSteps stepi_arm64_ext 1 s) = wordAddr base i + 4#64 ∧
      r (.GPR (gprOf dst)) (runSteps stepi_arm64_ext 1 s) = v.toBitVec) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n next
      (i + measureOpWords env st.vm.pc op) := by
  rw [hemit] at ext
  obtain ⟨hf, hpc', hval⟩ := host (fetch_emitted_word hw hsz ext hat.1)
  refine (slotStep_wrote (i := i) (k := 1) hd h10 hsize hrel guest (keeps_dst hd h10)
    (stepN_arm64HostMachine_of_runSteps 1 s) hf
    ⟨loadedArm64_of_program_eq hat.1 hf.prog, by rw [hpc', wordAddr_succ]⟩ hval).at_measure hsz
    (by rw [hemit, emitArm64Word_size, hsz]; omega)

/-- A slot emitted as a constant into the scratch register followed by one word writing `dst`
    from `dst` and the scratch register. -/
theorem sim_tmpBinop (zones : ZoneMap) (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32}
    {env : EmitEnv} {i n next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {op : IrOpView} {dst : Reg} {u v : UInt64}
    {w : BitVec 32}
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11) (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (hemit : emitOpToBuf b env st.vm.pc op = (emitMovImm64ToBuf b xTmp1 u).emitArm64Word w)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc op) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (guest : stepPackedIr ir sys st = .cont (wrote st dst v next))
    (host : ∀ s1 : ArmState, r .ERR s1 = .None →
      r .PC s1 = wordAddr base (i + measureMovImm64Words u) →
      fetch_inst (wordAddr base (i + measureMovImm64Words u)) s1 = some w →
      r (.GPR (gprOf dst)) s1 = (st.vm.getReg dst).toBitVec → r (.GPR xTmp1) s1 = u.toBitVec →
      Arm64Frame zones (regBit (gprOf dst).toNat) 0 s1 (runSteps stepi_arm64_ext 1 s1) ∧
      r .PC (runSteps stepi_arm64_ext 1 s1) = wordAddr base (i + measureMovImm64Words u) + 4#64 ∧
      r (.GPR (gprOf dst)) (runSteps stepi_arm64_ext 1 s1) = v.toBitVec) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n next
      (i + measureOpWords env st.vm.pc op) := by
  rw [hemit] at ext
  obtain ⟨s1, hstep1, hf1, hl1, hv1, hpc1, hfetch⟩ :=
    host_movTmp (zones := zones) hw hsz ext hrel.1 hat
  have hdst1 : r (.GPR (gprOf dst)) s1 = (st.vm.getReg dst).toBitVec := by
    rw [hf1.gpr (gprOf dst) (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 hd))), boundaryReg hrel hd]
  obtain ⟨hf2, hpc2, hval⟩ := host s1 hf1.err hpc1 hfetch hdst1 hv1
  refine (slotStep_wrote (i := i) (k := measureMovImm64Words u + 1) hd h10 hsize hrel guest
    ((keeps_tmp1 _).or (keeps_dst hd h10))
    (hstep1.trans (stepN_arm64HostMachine_of_runSteps 1 s1)) (hf1.trans hf2)
    ⟨loadedArm64_of_program_eq hl1 hf2.prog, by rw [hpc2, wordAddr_succ]; rfl⟩ hval).at_measure hsz
    (by rw [hemit, emitArm64Word_size, emitMovImm64ToBuf_size, hsz]; omega)

/-- **Register-register `add`, `sub`, `or`, `xor`, `mov`.** -/
theorem sim_alu64Reg (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32}
    {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {aop : AluOp} {dst src : Reg}
    (hbasic : aop = .add ∨ aop = .sub ∨ aop = .or ∨ aop = .xor ∨ aop = .mov)
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hs : src.toNat < 11)
    (hsize : st.vm.regs.size = 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop dst src)
    (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.alu64Reg aop dst src)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
      (i + measureOpWords env st.vm.pc (.alu64Reg aop dst src)) := by
  have zones : ZoneMap := fun _ => 0
  have hrd : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  have hrs : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  rcases hbasic with rfl | rfl | rfl | rfl | rfl
  · refine sim_word1 zones base (v := st.vm.getReg dst + st.vm.getReg src) hd h10 hsize hrel hw hsz
      rfl ext hat (stepPackedIr_alu64Reg hcu hpc hcold hop rfl) (fun hfetch => ?_)
    obtain ⟨hf, hp, hv⟩ := (stepSpec_addReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s hrel.1 ⟨hat.2, hfetch⟩
    exact ⟨hf, hp, by rw [hv, boundaryReg hrel hd, boundaryReg hrel hs]; rfl⟩
  · refine sim_word1 zones base (v := st.vm.getReg dst - st.vm.getReg src) hd h10 hsize hrel hw hsz
      rfl ext hat (stepPackedIr_alu64Reg hcu hpc hcold hop rfl) (fun hfetch => ?_)
    obtain ⟨hf, hp, hv⟩ := (stepSpec_subReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s hrel.1 ⟨hat.2, hfetch⟩
    exact ⟨hf, hp, by rw [hv, boundaryReg hrel hd, boundaryReg hrel hs]; rfl⟩
  · refine sim_word1 zones base (v := st.vm.getReg dst ||| st.vm.getReg src) hd h10 hsize hrel hw hsz
      rfl ext hat (stepPackedIr_alu64Reg hcu hpc hcold hop rfl) (fun hfetch => ?_)
    obtain ⟨hf, hp, hv⟩ := (stepSpec_orrReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s hrel.1 ⟨hat.2, hfetch⟩
    exact ⟨hf, hp, by rw [hv, boundaryReg hrel hd, boundaryReg hrel hs]; rfl⟩
  · refine sim_word1 zones base (v := st.vm.getReg dst ^^^ st.vm.getReg src) hd h10 hsize hrel hw hsz
      rfl ext hat (stepPackedIr_alu64Reg hcu hpc hcold hop rfl) (fun hfetch => ?_)
    obtain ⟨hf, hp, hv⟩ := (stepSpec_eorReg64 zones (wordAddr base i) (gprOf dst) (gprOf dst)
      (gprOf src) hrd hrd hrs).sound s hrel.1 ⟨hat.2, hfetch⟩
    exact ⟨hf, hp, by rw [hv, boundaryReg hrel hd, boundaryReg hrel hs]; rfl⟩
  · by_cases hsame : dst = src
    · subst hsame
      have hemit : emitOpToBuf b env st.vm.pc (.alu64Reg .mov dst dst) = b := by
        simp [emitOpToBuf, emitAlu64RegToBuf]
      exact (slotStep_wrote (i := i) (k := 0) hd h10 hsize hrel
        (stepPackedIr_alu64Reg (v := st.vm.getReg dst) hcu hpc hcold hop rfl) (keeps_zero _)
        (.zero s) (Arm64Frame.refl zones s hrel.1) hat (boundaryReg hrel hd)).at_measure hsz
        (by rw [hemit, hsz]; rfl)
    · have hemit : emitOpToBuf b env st.vm.pc (.alu64Reg .mov dst src) =
          b.emitArm64Word (encodeMovReg64 (gprOf dst) (gprOf src)) := by
        simp [emitOpToBuf, emitAlu64RegToBuf, hsame]
      refine sim_word1 zones base (v := st.vm.getReg src) hd h10 hsize hrel hw hsz hemit ext hat
        (stepPackedIr_alu64Reg hcu hpc hcold hop rfl) (fun hfetch => ?_)
      obtain ⟨hf, hp, hv⟩ := (stepSpec_movReg64 zones (wordAddr base i) (gprOf dst)
        (gprOf src) hrd hrs).sound s hrel.1 ⟨hat.2, hfetch⟩
      exact ⟨hf, hp, by rw [hv, boundaryReg hrel hs]⟩

/-- **`add` with any immediate**: no word, one `ADD`/`SUB #imm12`, or constant plus `ADD`. -/
theorem sim_alu64Imm_add (base : BitVec 64) {b cb : CodeBuf}
    {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {dst : Reg} {imm : Int32}
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .add dst imm)
    (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.alu64Imm .add dst imm)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
      (i + measureOpWords env st.vm.pc (.alu64Imm .add dst imm)) := by
  have zones : ZoneMap := fun _ => 0
  have hrd : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  have hemit : emitOpToBuf b env st.vm.pc (.alu64Imm .add dst imm) =
      emitAddImm64DeltaToBuf b (gprOf dst) (gprOf dst) imm := by
    simp [emitOpToBuf, emitAlu64ImmToBuf, emitAddImm64DeltaToBuf]
  rw [hemit] at ext
  have hle : b.bytes.size ≤ (emitAddImm64DeltaToBuf b (gprOf dst) (gprOf dst) imm).bytes.size := by
    rw [emitAddImm64DeltaToBuf_size]; omega
  obtain ⟨hf, hl, hpc', hval⟩ := (IndexedWinGuard.emitAddImm64DeltaToBuf_spec_at zones base _ b i
    (gprOf dst) (gprOf dst) imm hrd hrd (sbpfGpr_ne_xTmp1 hd)
    (emittedAt_final (offs := offs) hw hsz (addDelta_fixups _ _ _ _) hle ext)).sound s hrel.1 hat
  refine (slotStep_wrote (i := i) (v := st.vm.getReg dst + sext32To64 imm) hd h10 hsize hrel
    (guest_alu64Imm hcu hpc hcold hop rfl) ((keeps_dst hd h10).or (keeps_tmp1 _))
    (stepN_arm64HostMachine_of_runSteps _ s) hf ⟨hl, hpc'⟩ ?_).at_measure hsz
    (by rw [hemit, emitAddImm64DeltaToBuf_size, hsz]; omega)
  rw [hval, boundaryReg hrel hd]
  rfl

/-- **`mov` with any immediate.** -/
theorem sim_alu64Imm_mov (base : BitVec 64) {b cb : CodeBuf}
    {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {dst : Reg} {imm : Int32}
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .mov dst imm)
    (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.alu64Imm .mov dst imm)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
      (i + measureOpWords env st.vm.pc (.alu64Imm .mov dst imm)) := by
  have zones : ZoneMap := fun _ => 0
  have hemit : emitOpToBuf b env st.vm.pc (.alu64Imm .mov dst imm) =
      emitMovImm64ToBuf b (gprOf dst) (sext32To64 imm) := rfl
  rw [hemit] at ext
  have hle : b.bytes.size ≤ (emitMovImm64ToBuf b (gprOf dst) (sext32To64 imm)).bytes.size := by
    rw [emitMovImm64ToBuf_size]; omega
  obtain ⟨hf, hl, hpc', hval⟩ := (IndexedWinGuard.emitMovImm64ToBuf_spec_at zones base _ b i
    (gprOf dst) (sext32To64 imm) (sbpfGpr_ne_31 hd)
    (emittedAt_final (offs := offs) hw hsz (mov_fixups _ _ _) hle ext)).sound s hrel.1 hat
  exact (slotStep_wrote (i := i) hd h10 hsize hrel (guest_alu64Imm hcu hpc hcold hop rfl)
    (keeps_dst hd h10) (stepN_arm64HostMachine_of_runSteps _ s) hf ⟨hl, hpc'⟩ hval).at_measure hsz
    (by rw [hemit, emitMovImm64ToBuf_size, hsz]; omega)

/-- **`lddw`**: the 64-bit constant, two guest slots. -/
theorem sim_lddw (base : BitVec 64) {b cb : CodeBuf}
    {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {dst : Reg} {imm : UInt64}
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .lddw dst imm)
    (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.lddw dst imm)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 2)
      (i + measureOpWords env st.vm.pc (.lddw dst imm)) := by
  have zones : ZoneMap := fun _ => 0
  have hemit : emitOpToBuf b env st.vm.pc (.lddw dst imm) =
      emitMovImm64ToBuf b (gprOf dst) imm := rfl
  rw [hemit] at ext
  have hle : b.bytes.size ≤ (emitMovImm64ToBuf b (gprOf dst) imm).bytes.size := by
    rw [emitMovImm64ToBuf_size]; omega
  obtain ⟨hf, hl, hpc', hval⟩ := (IndexedWinGuard.emitMovImm64ToBuf_spec_at zones base _ b i
    (gprOf dst) imm (sbpfGpr_ne_31 hd)
    (emittedAt_final (offs := offs) hw hsz (mov_fixups _ _ _) hle ext)).sound s hrel.1 hat
  exact (slotStep_wrote (i := i) hd h10 hsize hrel (guest_lddw hcu hpc hcold hop)
    (keeps_dst hd h10) (stepN_arm64HostMachine_of_runSteps _ s) hf ⟨hl, hpc'⟩ hval).at_measure hsz
    (by rw [hemit, emitMovImm64ToBuf_size, hsz]; omega)

/-- **`or` / `xor` with any immediate.** -/
theorem sim_alu64Imm_logic (base : BitVec 64) {b cb : CodeBuf}
    {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {aop : AluOp} {dst : Reg} {imm : Int32}
    (hlogic : aop = .or ∨ aop = .xor)
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop dst imm)
    (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.alu64Imm aop dst imm)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
      (i + measureOpWords env st.vm.pc (.alu64Imm aop dst imm)) := by
  have zones : ZoneMap := fun _ => 0
  have hrd : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  rcases hlogic with rfl | rfl
  · refine sim_tmpBinop zones base (u := sext32To64 imm)
      (v := st.vm.getReg dst ||| sext32To64 imm) hd h10 hsize hrel hw hsz rfl ext hat
      (guest_alu64Imm hcu hpc hcold hop rfl) (fun s1 herr hp hfetch hdv htv => ?_)
    obtain ⟨hf, hp', hv⟩ := (stepSpec_orrReg64 zones _ (gprOf dst) (gprOf dst) xTmp1 hrd hrd
      (by decide)).sound s1 herr ⟨hp, hfetch⟩
    exact ⟨hf, hp', by rw [hv, hdv, htv]; rfl⟩
  · refine sim_tmpBinop zones base (u := sext32To64 imm)
      (v := st.vm.getReg dst ^^^ sext32To64 imm) hd h10 hsize hrel hw hsz rfl ext hat
      (guest_alu64Imm hcu hpc hcold hop rfl) (fun s1 herr hp hfetch hdv htv => ?_)
    obtain ⟨hf, hp', hv⟩ := (stepSpec_eorReg64 zones _ (gprOf dst) (gprOf dst) xTmp1 hrd hrd
      (by decide)).sound s1 herr ⟨hp, hfetch⟩
    exact ⟨hf, hp', by rw [hv, hdv, htv]; rfl⟩

/-- **`sub` with an immediate under swapped operands** (`dst := imm - dst`, sBPF v2 and later). -/
theorem sim_alu64Imm_subSwap (base : BitVec 64) {b cb : CodeBuf}
    {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {dst : Reg} {imm : Int32}
    (hver : env.ver = ir.version) (hswap : ir.version.swapSubImm = true)
    (hd : dst.toNat < 11) (h10 : dst.toNat ≠ 10) (hsize : st.vm.regs.size = 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .sub dst imm)
    (hrel : Boundary s st (n + 1))
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.alu64Imm .sub dst imm)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
      (i + measureOpWords env st.vm.pc (.alu64Imm .sub dst imm)) := by
  have zones : ZoneMap := fun _ => 0
  have hrd : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  have hswap' : env.ver.swapSubImm = true := by rw [hver]; exact hswap
  have hemit : emitOpToBuf b env st.vm.pc (.alu64Imm .sub dst imm) =
      (emitMovImm64ToBuf b xTmp1 (sext32To64 imm)).emitArm64Word
        (encodeSubReg64 (gprOf dst) xTmp1 (gprOf dst)) := by
    simp [emitOpToBuf, emitAlu64ImmToBuf, hswap']
  have hv : evalAlu64 ir.version .sub true (st.vm.getReg dst) (sext32To64 imm) =
      some (sext32To64 imm - st.vm.getReg dst) := by
    simp [evalAlu64, hswap]
  refine sim_tmpBinop zones base hd h10 hsize hrel hw hsz hemit ext hat
    (guest_alu64Imm hcu hpc hcold hop hv) (fun s1 herr hp hfetch hdv htv => ?_)
  obtain ⟨hf, hp', hval⟩ := (stepSpec_subReg64 zones _ (gprOf dst) xTmp1 (gprOf dst) hrd
    (by decide) hrd).sound s1 herr ⟨hp, hfetch⟩
  exact ⟨hf, hp', by rw [hval, hdv, htv]; rfl⟩

/-! ## Block terminators -/

/-- **`ja`.** The host lands on the word the target block id resolves to. -/
theorem sim_ja (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32}
    {env : EmitEnv} {i j n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .ja off)
    (hrel : Boundary s st (n + 1))
    (site : BranchSite b cb offs (env.pcToBlockId (jumpPcOf st.vm.pc off)) i j 25)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.ja off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (jumpPcOf st.vm.pc off) j := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨hf, hat'⟩ := (emitBToTarget_spec zones base site ext).sound s hrel.1 hat
  exact slotStep_charged hrel (guest_ja hcu hpc hcold hop) (keeps_zero _)
    (stepN_arm64HostMachine_of_runSteps 1 s) hf hat'

/-- **`jcc64Reg`**, every condition but `set`, near target. Taken and fall-through are decided
    by the guest comparison of the two guest registers. -/
theorem sim_jcc64Reg (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32}
    {env : EmitEnv} {i j n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {cond : JmpCond} {dst src : Reg} {off : Int16}
    (hn : cond ≠ .set) (hd : dst.toNat < 11) (hs : src.toNat < 11)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf st.vm.pc off)) = true)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc64Reg cond dst src off)
    (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeCmpReg64 (gprOf dst) (gprOf src))) cb offs
      (env.pcToBlockId (jumpPcOf st.vm.pc off)) (i + 1) j 18)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.jcc64Reg cond dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n
      (if evalJcc64 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)
      (if evalJcc64 cond (st.vm.getReg dst) (st.vm.getReg src) then j else i + 2) := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨hf, hat'⟩ := (jcc64Reg_spec zones base env st.vm.pc cond dst src off hn hd hs near hw
    site ext).sound s hrel.1 hat
  simp only [boundaryReg hrel hd, boundaryReg hrel hs] at hat'
  exact slotStep_charged hrel (guest_jcc64Reg hcu hpc hcold hop) (keeps_flags _)
    (stepN_arm64HostMachine_of_runSteps 2 s) hf hat'

/-- **`jcc32Reg`**, every condition but `set`, near target. -/
theorem sim_jcc32Reg (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32}
    {env : EmitEnv} {i j n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {cond : JmpCond} {dst src : Reg} {off : Int16}
    (hn : cond ≠ .set) (hd : dst.toNat < 11) (hs : src.toNat < 11)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf st.vm.pc off)) = true)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc32Reg cond dst src off)
    (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeCmpReg32 (gprOf dst) (gprOf src))) cb offs
      (env.pcToBlockId (jumpPcOf st.vm.pc off)) (i + 1) j 18)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.jcc32Reg cond dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n
      (if evalJcc32 cond (st.vm.getReg dst) (st.vm.getReg src) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)
      (if evalJcc32 cond (st.vm.getReg dst) (st.vm.getReg src) then j else i + 2) := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨hf, hat'⟩ := (jcc32Reg_spec zones base env st.vm.pc cond dst src off hn hd hs near hw
    site ext).sound s hrel.1 hat
  simp only [conditionHolds_cmp32_eq_evalJcc32 cond hn, boundaryReg hrel hd, boundaryReg hrel hs] at hat'
  exact slotStep_charged hrel (guest_jcc32Reg hcu hpc hcold hop) (keeps_flags _)
    (stepN_arm64HostMachine_of_runSteps 2 s) hf hat'

theorem guest_jcc64Imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst : Reg} {off : Int16} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc64Imm cond dst off imm) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc64 cond (st.vm.getReg dst) (sext32To64 imm) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_jcc32Imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {cond : JmpCond} {dst : Reg} {off : Int16} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .jcc32Imm cond dst off imm) :
    stepPackedIr ir sys st = .cont (charged st
      (if evalJcc32 cond (st.vm.getReg dst) (sext32To64 imm) then jumpPcOf st.vm.pc off
       else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem beq_zero64 (a : UInt64) : (a == 0) = decide (a.toBitVec = 0#64) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toBitVec_inj.mp h⟩

theorem beq_zero32 (a : UInt32) : (a == 0) = decide (a.toBitVec = 0#32) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt32.toBitVec_inj.mp h⟩

theorem evalJcc64_zero (ne : Bool) (a : UInt64) :
    evalJcc64 (if ne then .ne else .eq) a (sext32To64 0) =
      (if ne then decide (a.toBitVec ≠ 0#64) else decide (a.toBitVec = 0#64)) := by
  have h0 : sext32To64 0 = 0 := by decide
  rw [h0]
  cases ne
  · exact beq_zero64 a
  · change (a != 0) = decide (a.toBitVec ≠ 0#64)
    rw [bne, beq_zero64, decide_not]

theorem evalJcc32_zero (ne : Bool) (a : UInt64) :
    evalJcc32 (if ne then .ne else .eq) a (sext32To64 0) =
      (if ne then decide (BitVec.setWidth 32 a.toBitVec ≠ 0#32)
       else decide (BitVec.setWidth 32 a.toBitVec = 0#32)) := by
  have h0 : (sext32To64 0).toUInt32 = 0 := by decide
  have hw : a.toUInt32.toBitVec = BitVec.setWidth 32 a.toBitVec := uint64_toUInt32_toBitVec a
  cases ne
  · change (a.toUInt32 == (sext32To64 0).toUInt32) = _
    rw [h0, beq_zero32, hw]
    rfl
  · change (a.toUInt32 != (sext32To64 0).toUInt32) = _
    rw [h0, bne, beq_zero32, hw, decide_not]
    rfl

/-- **Compare-with-zero branches** (`jcc64Imm`/`jcc32Imm`, `eq`/`ne`, immediate 0, near target):
    one `CBZ`/`CBNZ`. -/
theorem sim_jccZero (base : BitVec 64) {b cb : CodeBuf} {offs : Array UInt32}
    {env : EmitEnv} {i j n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {is32 ne : Bool} {dst : Reg} {off : Int16}
    (hd : dst.toNat < 11)
    (near : env.isNearBlock (env.pcToBlockId (jumpPcOf st.vm.pc off)) = true)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      (if is32 then .jcc32Imm (if ne then .ne else .eq) dst off 0
       else .jcc64Imm (if ne then .ne else .eq) dst off 0))
    (hrel : Boundary s st (n + 1))
    (site : BranchSite b cb offs (env.pcToBlockId (jumpPcOf st.vm.pc off)) i j 18)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc
      (if is32 then .jcc32Imm (if ne then .ne else .eq) dst off 0
       else .jcc64Imm (if ne then .ne else .eq) dst off 0)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    let taken := if is32 then evalJcc32 (if ne then .ne else .eq) (st.vm.getReg dst) (sext32To64 0)
                 else evalJcc64 (if ne then .ne else .eq) (st.vm.getReg dst) (sext32To64 0)
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n
      (if taken then jumpPcOf st.vm.pc off else st.vm.pc + 1) (if taken then j else i + 1) := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨hf, hat'⟩ :=
    (jccZero zones base env st.vm.pc is32 ne dst off hd near site ext).sound s hrel.1 hat
  cases is32
  · simp only [Bool.false_eq_true, ↓reduceIte, boundaryReg hrel hd] at hat' hop ⊢
    rw [evalJcc64_zero]
    exact slotStep_charged hrel (guest_jcc64Imm hcu hpc hcold hop |>.trans (by rw [evalJcc64_zero]))
      (keeps_zero _) (stepN_arm64HostMachine_of_runSteps 1 s) hf hat'
  · simp only [↓reduceIte, boundaryReg hrel hd] at hat' hop ⊢
    rw [evalJcc32_zero]
    exact slotStep_charged hrel (guest_jcc32Imm hcu hpc hcold hop |>.trans (by rw [evalJcc32_zero]))
      (keeps_zero _) (stepN_arm64HostMachine_of_runSteps 1 s) hf hat'

/-! ## A fragment and its slot simulation -/

/-- A fragment of the IR: which slots, under which emission environment. -/
abbrev Frag := PackedIrProg → EmitEnv → Nat → IrOpView → Prop

/-- Every slot in the fragment is simulated wherever its words sit in the relocated image. -/
def SlotSim (E : Effect) (base : BitVec 64) (frag : Frag) : Prop :=
  ∀ (b cb : CodeBuf) (offs : Array UInt32) (env : EmitEnv) (i n : Nat) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (s : ArmState),
    frag ir env st.vm.pc (ir.getSlot st.vm.pc) →
    st.vm.regs.size = 11 → ¬ st.vm.cu ≤ 0 → st.vm.pc < ir.numSlots → st.coldMidBlock = false →
    Boundary s st (n + 1) → CodeBufFixupsWf b → b.bytes.size = 4 * i →
    CodeBufExtends (emitOpToBuf b env st.vm.pc (ir.getSlot st.vm.pc)) cb →
    AtWord base (applyArm64Fixups cb offs) i s →
    SlotStep E base (applyArm64Fixups cb offs) ir sys st s n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (i + measureOpWords env st.vm.pc (ir.getSlot st.vm.pc))

theorem SlotStep.weaken {E E' : Effect} (hE : ∀ st s st' t, E st s st' t → E' st s st' t)
    {base : BitVec 64} {img : ByteArray} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {s : ArmState} {n next i' : Nat}
    (h : SlotStep E base img ir sys st s n next i') :
    SlotStep E' base img ir sys st s n next i' := by
  obtain ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, hE _ _ _ _ h9⟩

theorem SlotSim.mono {E : Effect} {base : BitVec 64} {f g : Frag} (h : SlotSim E base f)
    (hfg : ∀ ir env pc op, g ir env pc op → f ir env pc op) : SlotSim E base g :=
  fun b cb offs env i n ir sys st s hg => h b cb offs env i n ir sys st s (hfg _ _ _ _ hg)

/-- A slot simulation with a stronger effect is one with a weaker effect. -/
theorem SlotSim.weaken {E E' : Effect} (hE : ∀ st s st' t, E st s st' t → E' st s st' t)
    {base : BitVec 64} {f : Frag} (h : SlotSim E base f) : SlotSim E' base f :=
  fun b cb offs env i n ir sys st s hf hsize hcu hpc hcold hrel hw hsz ext hat =>
    (h b cb offs env i n ir sys st s hf hsize hcu hpc hcold hrel hw hsz ext hat).weaken hE

theorem SlotSim.union {E : Effect} {base : BitVec 64} {f g : Frag}
    (hf : SlotSim E base f) (hg : SlotSim E base g) :
    SlotSim E base (fun ir env pc op => f ir env pc op ∨ g ir env pc op) :=
  fun b cb offs env i n ir sys st s h =>
    h.elim (hf b cb offs env i n ir sys st s) (hg b cb offs env i n ir sys st s)

/-- The straight-line slots covered so far. -/
inductive Covered (ir : PackedIrProg) (env : EmitEnv) : IrOpView → Prop where
  | alu64Reg (aop : AluOp) (dst src : Reg) : dst.toNat < 10 → src.toNat < 11 →
      (aop = .add ∨ aop = .sub ∨ aop = .or ∨ aop = .xor ∨ aop = .mov) →
      Covered ir env (.alu64Reg aop dst src)
  | add64Imm (dst : Reg) (imm : Int32) : dst.toNat < 10 → Covered ir env (.alu64Imm .add dst imm)
  | mov64Imm (dst : Reg) (imm : Int32) : dst.toNat < 10 → Covered ir env (.alu64Imm .mov dst imm)
  | logic64Imm (aop : AluOp) (dst : Reg) (imm : Int32) : dst.toNat < 10 →
      (aop = .or ∨ aop = .xor) → Covered ir env (.alu64Imm aop dst imm)
  | subSwap64Imm (dst : Reg) (imm : Int32) : dst.toNat < 10 → env.ver = ir.version →
      ir.version.swapSubImm = true → Covered ir env (.alu64Imm .sub dst imm)
  | lddw (dst : Reg) (imm : UInt64) : dst.toNat < 10 → Covered ir env (.lddw dst imm)

def covered : Frag := fun ir env _ op => Covered ir env op

theorem slotSim_covered (base : BitVec 64) : SlotSim Quiet base covered := by
  have zones : ZoneMap := fun _ => 0
  intro b cb offs env i n ir sys st s hfrag hsize hcu hpc hcold hrel hw hsz ext hat
  generalize hop : ir.getSlot st.vm.pc = op at hfrag ext ⊢
  cases hfrag with
  | alu64Reg aop dst src hd hs hb =>
    exact sim_alu64Reg base hb (by omega) (by omega) hs hsize hcu hpc hcold hop hrel hw hsz ext hat
  | add64Imm dst imm hd =>
    exact sim_alu64Imm_add base (by omega) (by omega) hsize hcu hpc hcold hop hrel hw hsz ext hat
  | mov64Imm dst imm hd =>
    exact sim_alu64Imm_mov base (by omega) (by omega) hsize hcu hpc hcold hop hrel hw hsz ext hat
  | logic64Imm aop dst imm hd hl =>
    exact sim_alu64Imm_logic base hl (by omega) (by omega) hsize hcu hpc hcold hop hrel hw hsz ext hat
  | subSwap64Imm dst imm hd hver hswap =>
    exact sim_alu64Imm_subSwap base hver hswap (by omega) (by omega) hsize hcu hpc hcold hop hrel hw hsz ext hat
  | lddw dst imm hd =>
    exact sim_lddw base (by omega) (by omega) hsize hcu hpc hcold hop hrel hw hsz ext hat

/-! ## A slice -/

/-- Slots from `pc` (words from `i`) up to `pcEnd` (word `iEnd`), `len` of them, each in the
    fragment, each emitted by `emitOpToBuf` into a buffer the final buffer extends, each
    starting where the previous one ended. -/
inductive Laid (frag : Frag) (ir : PackedIrProg) (env : EmitEnv) (cb : CodeBuf) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (pc i : Nat) : Laid frag ir env cb pc i pc i 0
  | cons {b : CodeBuf} {pc i pcEnd iEnd len : Nat} :
      frag ir env pc (ir.getSlot pc) → pc < ir.numSlots →
      CodeBufFixupsWf b → b.bytes.size = 4 * i →
      CodeBufExtends (emitOpToBuf b env pc (ir.getSlot pc)) cb →
      Laid frag ir env cb (pc + (ir.getSlot pc).slotSpan)
        (i + measureOpWords env pc (ir.getSlot pc)) pcEnd iEnd len →
      Laid frag ir env cb pc i pcEnd iEnd (len + 1)

/-- One slot emitted into any well-formed buffer is a layout of length one in any buffer
    extending the result. -/
theorem Laid.single {frag : Frag} {ir : PackedIrProg} {env : EmitEnv} {b cb : CodeBuf}
    {pc i : Nat} (hfrag : frag ir env pc (ir.getSlot pc)) (hlt : pc < ir.numSlots)
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env pc (ir.getSlot pc)) cb) :
    Laid frag ir env cb pc i (pc + (ir.getSlot pc).slotSpan)
      (i + measureOpWords env pc (ir.getSlot pc)) 1 :=
  .cons hfrag hlt hw hsz ext (.nil _ _)

/-- Layouts concatenate. -/
theorem Laid.append {frag : Frag} {ir : PackedIrProg} {env : EmitEnv} {cb : CodeBuf}
    {pc i pcMid iMid len₁ : Nat} (h₁ : Laid frag ir env cb pc i pcMid iMid len₁) :
    ∀ {pcEnd iEnd len₂ : Nat}, Laid frag ir env cb pcMid iMid pcEnd iEnd len₂ →
      Laid frag ir env cb pc i pcEnd iEnd (len₂ + len₁) := by
  induction h₁ with
  | nil _ _ => exact fun h₂ => h₂
  | cons hfrag hlt hw hsz ext _ ih => exact fun h₂ => .cons hfrag hlt hw hsz ext (ih h₂)

/-- A layout survives every later append to the buffer. -/
theorem Laid.extend {frag : Frag} {ir : PackedIrProg} {env : EmitEnv} {cb cb' : CodeBuf}
    (hcb : CodeBufExtends cb cb') {pc i pcEnd iEnd len : Nat}
    (h : Laid frag ir env cb pc i pcEnd iEnd len) : Laid frag ir env cb' pc i pcEnd iEnd len := by
  induction h with
  | nil _ _ => exact .nil _ _
  | cons hfrag hlt hw hsz ext _ ih => exact .cons hfrag hlt hw hsz (ext.trans hcb) ih

/-- A layout in a larger fragment. -/
theorem Laid.mono {f g : Frag} (hfg : ∀ ir env pc op, f ir env pc op → g ir env pc op)
    {ir : PackedIrProg} {env : EmitEnv} {cb : CodeBuf} {pc i pcEnd iEnd len : Nat}
    (h : Laid f ir env cb pc i pcEnd iEnd len) : Laid g ir env cb pc i pcEnd iEnd len := by
  induction h with
  | nil _ _ => exact .nil _ _
  | cons hfrag hlt hw hsz ext _ ih => exact .cons (hfg _ _ _ _ hfrag) hlt hw hsz ext ih

/-- `n` consecutive continuing guest steps, each at a pc satisfying `Q`. -/
inductive ContPath (ir : PackedIrProg) (sys : SyscallHandler) (Q : Nat → Prop) :
    Nat → PackedIrState → PackedIrState → Prop where
  | refl (st : PackedIrState) : ContPath ir sys Q 0 st st
  | step {n : Nat} {st st' st'' : PackedIrState} :
      Q st.vm.pc → stepPackedIr ir sys st = .cont st' → ContPath ir sys Q n st' st'' →
      ContPath ir sys Q (n + 1) st st''

/-- A path through pcs that do not end an emission unit extends a unit path. -/
theorem ContPath.unitPath {ir : PackedIrProg} {sys : SyscallHandler} {Q : Nat → Prop}
    {endsUnit : Nat → Bool} (hQ : ∀ pc, Q pc → endsUnit pc = false)
    {n : Nat} {st st' : PackedIrState} (h : ContPath ir sys Q n st st') :
    ∀ {st0 : PackedIrState}, PackedUnitPath packedSemantics ir sys endsUnit st0 st →
      PackedUnitPath packedSemantics ir sys endsUnit st0 st' := by
  induction h with
  | refl _ => exact fun h0 => h0
  | step hq hstep _ ih => exact fun h0 => ih (h0.snoc (hQ _ hq) hstep)

theorem cu_pos_of_funded {cu : Int64} {m : Nat} (h : ((m + 1 : Nat) : Int) ≤ cu.toInt) :
    ¬ cu ≤ 0 := by
  intro hle
  have h0 := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := by decide
  omega

theorem cu_pred_toInt {cu : Int64} (h : 1 ≤ cu.toInt) : (cu - 1).toInt = cu.toInt - 1 := by
  have h1 := int64_sub_nat_toInt_exact cu 1 (by omega)
  have h2 : cu - 1 = cu - Int64.ofInt ((1 : Nat) : Int) := rfl
  rw [h2, h1]
  rfl

/-- **Slice induction.** For any fragment with a slot simulation and any contiguous layout
    of `len` slots, a funded boundary with `n + len` units of debit left runs to the
    boundary after the slice with `n` left; the guest takes exactly `len` continuing steps. -/
theorem sim_run {E : Effect} {I : PackedIrState → ArmState → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : BitVec 64} {frag : Frag} (hsim : SlotSim E base frag)
    {ir : PackedIrProg} {env : EmitEnv} {cb : CodeBuf} (offs : Array UInt32)
    (sys : SyscallHandler) {pc i pcEnd iEnd len : Nat}
    (lay : Laid frag ir env cb pc i pcEnd iEnd len) :
    ∀ (n : Nat) (st : PackedIrState) (s : ArmState),
      st.vm.pc = pc → st.vm.regs.size = 11 → st.coldMidBlock = false →
      ((n + len : Nat) : Int) ≤ st.vm.cu.toInt →
      Boundary s st (n + len) → AtWord base (applyArm64Fixups cb offs) i s → I st s →
      ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
        ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
        st'.vm.pc = pcEnd ∧ st'.vm.regs.size = 11 ∧ st'.coldMidBlock = false ∧
        st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
        StepN arm64HostMachine k s t ∧ Boundary t st' n ∧
        AtWord base (applyArm64Fixups cb offs) iEnd t ∧ I st' t := by
  induction lay with
  | nil pc i =>
    intro n st s hpc hsize hcold _ hrel hat hI
    exact ⟨st, s, 0, .refl st, hpc, hsize, hcold, by simp, .zero s, hrel, hat, hI⟩
  | @cons b pc i pcEnd iEnd len hfrag hlt hw hsz ext _ ih =>
    intro n st s hpc hsize hcold hfund hrel hat hI
    subst hpc
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := n + len) hfund
    obtain ⟨st1, t1, k1, hstep, hpc1, hcu1, hsize1, hcold1, hrun1, hrel1, hat1, heff⟩ :=
      hsim b cb offs env i (n + len) ir sys st s hfrag hsize hcu hlt hcold hrel hw hsz ext hat
    have hcuInt : st1.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      rw [hcu1]; exact cu_pred_toInt (by omega)
    obtain ⟨st', t, k, hpath, hpcE, hsizeE, hcoldE, hcuE, hrun, hrelE, hatE, hIE⟩ :=
      ih n st1 t1 hpc1 (hsize1.trans hsize) hcold1 (by omega) hrel1 hat1 (hE _ _ _ _ heff hI)
    exact ⟨st', t, k1 + k, .step hfrag hstep hpath, hpcE, hsizeE, hcoldE, by omega,
      hrun1.trans hrun, hrelE, hatE, hIE⟩

/-! ## Block entry -/

/-- **Header, debit below 4096.** From the block-entry boundary the two header words debit
    the whole block; the host continues at the first slot iff the guest can pay, and otherwise
    stands at the out-of-compute stub with the debit applied. -/
theorem sim_header_small (base : BitVec 64) {b cb : CodeBuf}
    {offs : Array UInt32} {i j : Nat} {tgt : UInt32} {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (pos : 0 < cost.toNat) (small : cost.toNat < 4096) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (hrel : Boundary s st 0) (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ t, StepN arm64HostMachine 2 s t ∧ Boundary t st cost.toNat ∧
      AtWord base (applyArm64Fixups cb offs)
        (if st.vm.cu.toInt < cost.toNat then j else i + 2) t ∧
      Arm64Frame defaultZoneMap scratchMask 0 s t := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨hf, hat', hcu'⟩ :=
    (emitBlockHeaderToBuf_spec zones base cost pos small hw site ext).sound s hrel.1 hat
  have hx : r (.GPR xCu) s = st.vm.cu.toBitVec := by rw [hrel.2.1]; simp
  have hx' : (r (.GPR xCu) s).toInt = st.vm.cu.toInt := by rw [hx]; rfl
  refine ⟨_, stepN_arm64HostMachine_of_runSteps 2 s, ⟨hf.err, by rw [hcu', hx], fun k => ?_⟩, ?_,
    quietFrame hf (scratch_or scratch_cu scratch_flags) (by decide)⟩
  · rw [hf.gpr (sbpfGpr k.val) (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xCu k.isLt)))
      (spares_flags (sbpfGpr_ne_31 k.isLt))), hrel.2.2 k]
  · simp only [hx', decide_eq_true_eq] at hat'
    exact hat'

/-- **Header, debit of 4096 or more** (materialised in the scratch register). -/
theorem sim_header_large (base : BitVec 64) {b cb : CodeBuf}
    {offs : Array UInt32} {i j : Nat} {tgt : UInt32} {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (large : 4096 ≤ cost.toNat) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (site : BranchSite ((emitMovImm64ToBuf b xTmp1 cost.toUInt64).emitArm64Word
      (encodeSubsReg64 xCu xCu xTmp1)) cb offs tgt (i + measureMovImm64Words cost.toUInt64 + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (hrel : Boundary s st 0) (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    ∃ t, StepN arm64HostMachine (measureMovImm64Words cost.toUInt64 + 2) s t ∧
      Boundary t st cost.toNat ∧
      AtWord base (applyArm64Fixups cb offs)
        (if st.vm.cu.toInt < cost.toNat then j
         else i + measureMovImm64Words cost.toUInt64 + 2) t ∧
      Arm64Frame defaultZoneMap scratchMask 0 s t := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨hf, hat', hcu'⟩ :=
    (emitBlockHeaderToBuf_large zones base cost large hw hsz site ext).sound s hrel.1 hat
  have hx : r (.GPR xCu) s = st.vm.cu.toBitVec := by rw [hrel.2.1]; simp
  have hx' : (r (.GPR xCu) s).toInt = st.vm.cu.toInt := by rw [hx]; rfl
  have hc : cost.toUInt64.toBitVec = BitVec.ofNat 64 cost.toNat := by
    apply BitVec.eq_of_toNat_eq
    have := cost.toBitVec.isLt
    simp only [UInt32.toBitVec_toUInt64, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change cost.toNat % 2 ^ 64 = cost.toNat % 2 ^ 64
    rfl
  refine ⟨_, stepN_arm64HostMachine_of_runSteps _ s,
    ⟨hf.err, by rw [hcu', hx, hc], fun k => ?_⟩, ?_,
    quietFrame hf (scratch_or scratch_tmp1 (scratch_or scratch_cu scratch_flags)) (by decide)⟩
  · rw [hf.gpr (sbpfGpr k.val) (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xTmp1 k.isLt)))
      (spares_or (spares_regBit (Ne.symm (sbpfGpr_ne_xCu k.isLt)))
        (spares_flags (sbpfGpr_ne_31 k.isLt)))), hrel.2.2 k]
  · simp only [hx', decide_eq_true_eq] at hat'
    exact hat'

/-- **A funded block prefix, debit below 4096.** Header plus any laid-out slice of a fragment
    with a slot simulation: from the block-entry boundary of a guest that can pay the block's
    debit `n + len`, the host reaches the boundary after `len` slots with `n` left. -/
theorem sim_block_small {E : Effect} {I : PackedIrState → ArmState → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    (hQ : ∀ st s t, Arm64Frame defaultZoneMap scratchMask 0 s t → I st s → I st t)
    {base : BitVec 64} {frag : Frag}
    (hsim : SlotSim E base frag) {ir : PackedIrProg} {env : EmitEnv} {b cb : CodeBuf}
    {offs : Array UInt32} (sys : SyscallHandler) {i j pcEnd iEnd len n : Nat} {tgt : UInt32}
    {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (hcost : cost.toNat = n + len) (pos : 0 < cost.toNat)
    (small : cost.toNat < 4096) (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (lay : Laid frag ir env cb st.vm.pc (i + 2) pcEnd iEnd len)
    (hsize : st.vm.regs.size = 11) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : Boundary s st 0) (hat : AtWord base (applyArm64Fixups cb offs) i s) (hI : I st s) :
    ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ st'.vm.regs.size = 11 ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN arm64HostMachine k s t ∧ Boundary t st' n ∧
      AtWord base (applyArm64Fixups cb offs) iEnd t ∧ I st' t := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨t0, hrun0, hrel0, hat0, hq0⟩ :=
    sim_header_small base cost pos small hw site ext hrel hat
  rw [ite_eq_right (by omega)] at hat0
  rw [hcost] at hrel0 hfund
  obtain ⟨st', t, k, hpath, hpcE, hsizeE, hcoldE, hcuE, hrun, hrelE, hatE, hIE⟩ :=
    sim_run hE hsim offs sys lay n st t0 rfl hsize hcold hfund hrel0 hat0 (hQ _ _ _ hq0 hI)
  exact ⟨st', t, 2 + k, hpath, hpcE, hsizeE, hcoldE, hcuE, hrun0.trans hrun, hrelE, hatE, hIE⟩

/-- **A funded block prefix, debit of 4096 or more.** -/
theorem sim_block_large {E : Effect} {I : PackedIrState → ArmState → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    (hQ : ∀ st s t, Arm64Frame defaultZoneMap scratchMask 0 s t → I st s → I st t)
    {base : BitVec 64} {frag : Frag}
    (hsim : SlotSim E base frag) {ir : PackedIrProg} {env : EmitEnv} {b cb : CodeBuf}
    {offs : Array UInt32} (sys : SyscallHandler) {i j pcEnd iEnd len n : Nat} {tgt : UInt32}
    {st : PackedIrState} {s : ArmState}
    (cost : UInt32) (hcost : cost.toNat = n + len) (large : 4096 ≤ cost.toNat)
    (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (site : BranchSite ((emitMovImm64ToBuf b xTmp1 cost.toUInt64).emitArm64Word
      (encodeSubsReg64 xCu xCu xTmp1)) cb offs tgt (i + measureMovImm64Words cost.toUInt64 + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (lay : Laid frag ir env cb st.vm.pc (i + measureMovImm64Words cost.toUInt64 + 2)
      pcEnd iEnd len)
    (hsize : st.vm.regs.size = 11) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : Boundary s st 0) (hat : AtWord base (applyArm64Fixups cb offs) i s) (hI : I st s) :
    ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ st'.vm.regs.size = 11 ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN arm64HostMachine k s t ∧ Boundary t st' n ∧
      AtWord base (applyArm64Fixups cb offs) iEnd t ∧ I st' t := by
  have zones : ZoneMap := fun _ => 0
  obtain ⟨t0, hrun0, hrel0, hat0, hq0⟩ :=
    sim_header_large base cost large hw hsz site ext hrel hat
  rw [ite_eq_right (by omega)] at hat0
  rw [hcost] at hrel0 hfund
  obtain ⟨st', t, k, hpath, hpcE, hsizeE, hcoldE, hcuE, hrun, hrelE, hatE, hIE⟩ :=
    sim_run hE hsim offs sys lay n st t0 rfl hsize hcold hfund hrel0 hat0 (hQ _ _ _ hq0 hI)
  exact ⟨st', t, _, hpath, hpcE, hsizeE, hcoldE, hcuE, hrun0.trans hrun, hrelE, hatE, hIE⟩

#trjitt_verify_axioms spares_or
#trjitt_verify_axioms scratch_or
#trjitt_verify_axioms scratch_dst
#trjitt_verify_axioms Scratch.spares
#trjitt_verify_axioms quietFrame
#trjitt_verify_axioms SlotStep.weaken
#trjitt_verify_axioms SlotSim.weaken
#trjitt_verify_axioms Keeps.or
#trjitt_verify_axioms keeps_dst
#trjitt_verify_axioms keeps_tmp1
#trjitt_verify_axioms keeps_flags
#trjitt_verify_axioms keeps_zero
#trjitt_verify_axioms boundaryReg
#trjitt_verify_axioms boundary_of_frame
#trjitt_verify_axioms boundary_wrote
#trjitt_verify_axioms boundary_charged
#trjitt_verify_axioms slotStep_wrote
#trjitt_verify_axioms slotStep_charged
#trjitt_verify_axioms SlotStep.at_measure
#trjitt_verify_axioms stepPackedIr_hot
#trjitt_verify_axioms guest_alu64Imm
#trjitt_verify_axioms guest_lddw
#trjitt_verify_axioms guest_ja
#trjitt_verify_axioms guest_jcc64Reg
#trjitt_verify_axioms guest_jcc32Reg
#trjitt_verify_axioms mov_fixups
#trjitt_verify_axioms addDelta_fixups
#trjitt_verify_axioms host_movTmp
#trjitt_verify_axioms sim_word1
#trjitt_verify_axioms sim_tmpBinop
#trjitt_verify_axioms sim_alu64Reg
#trjitt_verify_axioms sim_alu64Imm_add
#trjitt_verify_axioms sim_alu64Imm_mov
#trjitt_verify_axioms sim_lddw
#trjitt_verify_axioms sim_alu64Imm_logic
#trjitt_verify_axioms sim_alu64Imm_subSwap
#trjitt_verify_axioms sim_ja
#trjitt_verify_axioms sim_jcc64Reg
#trjitt_verify_axioms sim_jcc32Reg
#trjitt_verify_axioms guest_jcc64Imm
#trjitt_verify_axioms guest_jcc32Imm
#trjitt_verify_axioms evalJcc64_zero
#trjitt_verify_axioms evalJcc32_zero
#trjitt_verify_axioms sim_jccZero
#trjitt_verify_axioms SlotSim.mono
#trjitt_verify_axioms SlotSim.union
#trjitt_verify_axioms slotSim_covered
#trjitt_verify_axioms Laid.single
#trjitt_verify_axioms Laid.append
#trjitt_verify_axioms Laid.extend
#trjitt_verify_axioms Laid.mono
#trjitt_verify_axioms ContPath.unitPath
#trjitt_verify_axioms cu_pos_of_funded
#trjitt_verify_axioms cu_pred_toInt
#trjitt_verify_axioms sim_run
#trjitt_verify_axioms sim_header_small
#trjitt_verify_axioms sim_header_large
#trjitt_verify_axioms sim_block_small
#trjitt_verify_axioms sim_block_large

end Trjitt.Backend.Arm64SliceSim
