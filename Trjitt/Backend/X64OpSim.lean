import Trjitt.Backend.X64SliceSim

/-!
# Register-only slots of the x86-64 backend beyond the first fragment

Slot simulations for register-only operations outside `X64SliceSim.Covered`: `neg` and the
immediate shifts of the 64-bit ALU, the four conditional branches with the compare's flags as
state inside the slot, `nop`, and the fixed-cost macros that write one register. The lemmas
are stated over the bytes `emitX64Op` appends for the slot, for any block debit,
consumed-debit count, slow-window mode and redirect; the `sliceOp` forms are corollaries.

`SpanStep` is the sibling of `SlotStep` for a guest step that consumes `c` compute units at
once (`.contSpan (c - 1)` when `c > 1`). `guest_fused` is the guest step of
`fusedCmpBranch`.
-/

namespace Trjitt.Backend.X64OpSim

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm ContPath
  cu_pos_of_funded cu_pred_toInt)

/-! ## One instruction that writes one guest register -/

/-- Host spec of a single instruction whose only register effect is `hostReg d := valFn s`,
    where `valFn` evaluates to the guest result `res` on every state related to `vm`. -/
theorem x64Spec_write1 (prof : Profile) (zones : ZoneMap) (b b' : CodeBuf) (buf : ByteArray)
    (base : Addr) (off : Nat) (vm : VmState) (d : Fin 10) (bs : List Byte) (res : UInt64)
    (valFn : State → BitVec 64)
    (hbytes : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8))
    (hstep : ∀ s, s.cpu.rflags.tf = false → BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof 1 s (fun s' =>
        StateAt s s' (s.cpu.rip.add bs.length) (s.cpu.gpr.set (hostReg d) (valFn s))))
    (hval : ∀ s, X64SimRel vm s → valFn s = res.toBitVec)
    (hem : EmittedAt b b' buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg d).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + (b'.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg d.val.toUInt8 res) s') := by
  obtain ⟨hsl, hsz⟩ := hem.to_sliceAt hbytes
  have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg d)
    (base := base) (buf := buf) (off := off) (bs := bs) (valFn := valFn) hstep hsl
  refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
  intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
  rw [hsz]
  exact ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
    (hostReg_mask_disj_other d flagsBit (by decide)) (by rw [hdst, hval s hrel])⟩

/-! ## `neg` and the immediate shifts -/

theorem pure_neg64 (b : CodeBuf) (dst : X64Reg) :
    (emitNeg64 b dst).fixups = b.fixups ∧ b.bytes.size ≤ (emitNeg64 b dst).bytes.size :=
  ⟨rfl, by rw [emitNeg64_bytes, CodeBuf.pushBytes_size]; omega⟩

theorem pure_shift64imm (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    (emitShift64imm b op dst imm).fixups = b.fixups ∧
      b.bytes.size ≤ (emitShift64imm b op dst imm).bytes.size :=
  ⟨rfl, by rw [emitShift64imm_bytes, CodeBuf.pushBytes_size]; omega⟩

theorem alu64ImmToBuf_neg (ver : Version) (b : CodeBuf) (d : Fin 10) (imm : Int32)
    (w0 w1 : Bool) :
    emitX64Alu64ImmToBuf ver b .neg d.val.toUInt8 imm 0 0 w0 w1 = emitNeg64 b (hostReg d) := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
    hostRegOf_fin10, hdm]

/-- **`neg` in the immediate encoding**: one `NEG r64`. -/
theorem sim_alu64Imm_neg (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {d : Fin 10} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .neg d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitNeg64 b (hostReg d)) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1) (x64RemapOff cb offs (emitNeg64 b (hostReg d)).bytes.size) :=
  sim_pureWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
    (guest_alu64Imm (v := 0 - st.vm.getReg d.val.toUInt8) hcu hpc hcold hop rfl)
    (mask_dstf_hot d) (mask_dstf_cu d) hw wf (pure_neg64 _ _) ext hat
    (fun hem => x64Spec_write1 a.profile defaultZoneMap b _ _ base _ st.vm d (neg64 (hostReg d))
      (0 - st.vm.getReg d.val.toUInt8) (fun s => 0 - s.cpu.gpr.get (hostReg d))
      (emitNeg64_bytes b (hostReg d))
      (fun s htf hb => step_neg64 a.profile s (hostReg d) htf hb)
      (fun s hrel' => by rw [hrel'.2.2 d]; rfl) hem)

/-- The x86 shift, the masked count and the guest result of an immediate shift. -/
def immShiftForm (aop : AluOp) (sop : X64ShiftOp) (f : UInt64 → UInt64 → UInt64) : Prop :=
  (aop = .lsh ∧ sop = .shl ∧ f = fun (x c : UInt64) => x <<< (c &&& 63)) ∨
  (aop = .rsh ∧ sop = .shr ∧ f = fun (x c : UInt64) => x >>> (c &&& 63)) ∨
  (aop = .arsh ∧ sop = .sar ∧ f = arsh64)

/-- The count the emitter puts in the instruction is the count the guest masks out of the
    sign-extended immediate. -/
theorem immShift_count (imm : Int32) :
    (imm.toUInt32.toUInt8 &&& 63).toNat % 64 =
      ((sext32To64 imm).toBitVec.setWidth 8).toNat % 64 := by
  rw [sext32To64_toBitVec]
  have h1 : (imm.toUInt32.toUInt8 &&& 63).toNat = imm.toUInt32.toUInt8.toNat % 64 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have h2 : imm.toUInt32.toUInt8.toNat = imm.toBitVec.toNat % 256 := by
    rw [UInt32.toNat_toUInt8]
    rfl
  have h3 : ((imm.toBitVec.signExtend 64).setWidth 8).toNat = imm.toBitVec.toNat % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend]
    have hlt := imm.toBitVec.isLt
    by_cases hm : imm.toBitVec.msb = true
    · simp only [hm, ↓reduceIte, BitVec.toNat_setWidth]
      omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
      omega
  rw [h1, h2, h3]
  omega

theorem immShift_eval (ver : Version) {aop : AluOp} {sop : X64ShiftOp}
    {f : UInt64 → UInt64 → UInt64} (hform : immShiftForm aop sop f) (x : UInt64) (imm : Int32) :
    evalAlu64 ver aop true x (sext32To64 imm) = some (f x (sext32To64 imm)) ∧
    (f x (sext32To64 imm)).toBitVec =
      evalX64Shift sop x.toBitVec ((imm.toUInt32.toUInt8 &&& 63).toNat % 64) := by
  rw [immShift_count]
  rcases hform with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, uint64_shl_and63_toBitVec _ _⟩
  · exact ⟨rfl, uint64_shr_and63_toBitVec _ _⟩
  · exact ⟨rfl, arsh64_toBitVec _ _⟩

theorem alu64ImmToBuf_shift (ver : Version) (b : CodeBuf) {aop : AluOp} {sop : X64ShiftOp}
    {f : UInt64 → UInt64 → UInt64} (hform : immShiftForm aop sop f) (d : Fin 10) (imm : Int32)
    (w0 w1 : Bool) :
    emitX64Alu64ImmToBuf ver b aop d.val.toUInt8 imm 0 0 w0 w1 =
      (if (imm.toUInt32.toUInt8 &&& 63) == 0 then b
       else emitShift64imm b sop (hostReg d) (imm.toUInt32.toUInt8 &&& 63)) := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  rcases hform with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
    by_cases h : (imm.toUInt32.toUInt8 &&& 63) == 0 <;>
    simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu64ImmPure, reloadWindows,
      hostRegOf_fin10, hdm, h]

/-- **`lsh`/`rsh`/`arsh` with an immediate** whose masked count is not zero: one
    `SHL`/`SHR`/`SAR r64, imm8`. -/
theorem sim_alu64Imm_shift (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {aop : AluOp} {sop : X64ShiftOp}
    {f : UInt64 → UInt64 → UInt64} {d : Fin 10} {imm : Int32}
    (hform : immShiftForm aop sop f)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitShift64imm b sop (hostReg d) (imm.toUInt32.toUInt8 &&& 63)) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1)
      (x64RemapOff cb offs
        (emitShift64imm b sop (hostReg d) (imm.toUInt32.toUInt8 &&& 63)).bytes.size) := by
  obtain ⟨hv, hbv⟩ := immShift_eval ir.version hform (st.vm.getReg d.val.toUInt8) imm
  exact sim_pureWrite a base (zones := defaultZoneMap) (fin10_ne10 d) hrel
    (guest_alu64Imm hcu hpc hcold hop hv) (mask_dstf_hot d) (mask_dstf_cu d) hw wf
    (pure_shift64imm _ _ _ _) ext hat
    (fun hem => x64Spec_write1 a.profile defaultZoneMap b _ _ base _ st.vm d
      (shift64imm sop (hostReg d) (imm.toUInt32.toUInt8 &&& 63)) _
      (fun s => evalX64Shift sop (s.cpu.gpr.get (hostReg d))
        ((imm.toUInt32.toUInt8 &&& 63).toNat % 64))
      (emitShift64imm_bytes b sop (hostReg d) _)
      (fun s htf hb => step_shift64imm a.profile s sop (hostReg d) _ htf hb)
      (fun s hrel' => by rw [hrel'.2.2 d, hbv]) hem)

/-- A masked count of zero gives a `SlotStep` at the original host offset. The
    proof uses the unchanged machine and zero native steps. The interface hides the
    count and makes no assertion about emitted bytes. -/
theorem sim_alu64Imm_shift_zero (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp} {sop : X64ShiftOp}
    {f : UInt64 → UInt64 → UInt64} {d : Fin 10} {imm : Int32}
    (hform : immShiftForm aop sop f) (hz : (imm.toUInt32.toUInt8 &&& 63) = 0)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1) (x64RemapOff cb offs b.bytes.size) := by
  obtain ⟨hv, hbv⟩ := immShift_eval ir.version hform (st.vm.getReg d.val.toUInt8) imm
  have hself : f (st.vm.getReg d.val.toUInt8) (sext32To64 imm) = st.vm.getReg d.val.toUInt8 := by
    apply UInt64.toBitVec_inj.mp
    rw [hbv, hz]
    exact evalX64Shift_zero sop _
  rw [hself] at hv
  refine ⟨_, ms, 0, guest_alu64Imm hcu hpc hcold hop hv, rfl, rfl,
    by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, .zero ms,
    boundary_wrote hrel (x64SimRel_setReg_self hrel.1 d) rfl, hat,
    quietFrame (X64Frame.refl a.profile.feat defaultZoneMap ms.1 hrel.1.1) (by decide), rfl, rfl,
    ?_⟩
  exact vmState_getReg_setReg_ne _ d.val.toUInt8 10 _
    (fun h => fin10_ne10 d (by rw [← h]; rfl))

/-! ## Compare emitters: one flag-setting instruction -/

/-- Host spec of a single instruction that writes no register and leaves flags on which the
    condition `cc` evaluates to `taken`. -/
theorem x64Spec_flags1 (prof : Profile) (zones : ZoneMap) (b b' : CodeBuf) (buf : ByteArray)
    (base : Addr) (off : Nat) (vm : VmState) (bs : List Byte) (cc : X64Cond) (taken : Bool)
    (fPred : State → Rflags → Prop)
    (hbytes : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8))
    (hstep : ∀ s, s.cpu.rflags.tf = false → BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof 1 s (fun s' =>
        StateAtFlags s s' (s.cpu.rip.add bs.length) s.cpu.gpr (fPred s)))
    (hflag : ∀ s f, X64SimRel vm s → fPred s f → f.cond cc.code = taken)
    (hem : EmittedAt b b' buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + (b'.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond cc.code = taken) := by
  obtain ⟨hsl, hsz⟩ := hem.to_sliceAt hbytes
  refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
    (hstep s htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
      fun s' ⟨hst, hfl⟩ => ?_⟩
  have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
    x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
  refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload,
    ⟨hst.tf_false, hrel.2.1, fun i => by rw [hst.gprs_eq]; exact hrel.2.2 i⟩,
    hflag s _ hrel hfl⟩
  rw [hst.rip_eq, hrip, addr_add_add, hsz]

theorem emitTest32rr_bytes (b : CodeBuf) (x y : X64Reg) :
    (emitTest32rr b x y).bytes = CodeBuf.pushBytes b.bytes ((test32rr x y).map byteToU8) := by
  simp only [emitTest32rr, test32rr, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitTest32ri32_bytes (b : CodeBuf) (x : X64Reg) (imm : UInt32) :
    (emitTest32ri32 b x imm).bytes =
      CodeBuf.pushBytes b.bytes ((test32ri32 x imm).map byteToU8) := by
  simp only [emitTest32ri32, test32ri32, pushRexOpt_eq, pushLe32_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

/-- The low half of a sign-extended 32-bit immediate is the immediate. -/
theorem sext32_low (imm : Int32) : (sext32To64 imm).toUInt32.toBitVec = imm.toBitVec := by
  rw [UInt64.toBitVec_toUInt32, sext32To64_toBitVec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend]
  have hlt := imm.toBitVec.isLt
  by_cases hm : imm.toBitVec.msb = true
  · simp only [hm, ↓reduceIte, BitVec.toNat_setWidth]
    omega
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
    omega

/-- The flags of a 32-bit `CMP` decide every compare-based guest condition. -/
theorem cmp32_cond (c : JmpCond) (hns : c ≠ .set) (a b : UInt64) (f : Rflags) (x y : BitVec 32)
    (hx : x = a.toUInt32.toBitVec) (hy : y = b.toUInt32.toBitVec) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond
      (jmpCondToX64 c).code = evalJcc32 c a b := by
  subst hx
  subst hy
  exact rflags_cond_eq_evalJcc32 c hns a b f

/-- The flags of a 32-bit `TEST` decide the guest condition `set`. -/
theorem test32_set_cond (a b : UInt64) (f : Rflags) (af : Bool) (x y : BitVec 32)
    (hx : x = a.toUInt32.toBitVec) (hy : y = b.toUInt32.toBitVec) :
    (f.arith (x &&& y) false false af).cond (jmpCondToX64 .set).code = evalJcc32 .set a b := by
  subst hx
  subst hy
  simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc32]
  have hne : ((a.toUInt32.toBitVec &&& b.toUInt32.toBitVec) == 0) =
      (a.toUInt32 &&& b.toUInt32 == 0) := by
    rw [← UInt32.toBitVec_and]
    by_cases h : a.toUInt32 &&& b.toUInt32 = 0
    · rw [h]; rfl
    · have hbv : (a.toUInt32 &&& b.toUInt32).toBitVec ≠ (0 : BitVec 32) :=
        fun hb => h (UInt32.eq_of_toBitVec_eq hb)
      rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hbv]
  exact congrArg (!·) hne

/-- The flags of a 32-bit `TEST r, r` decide every compare-based guest condition against
    zero. -/
theorem test32_self_cond (c : JmpCond) (hns : c ≠ .set) (a : UInt64) (f : Rflags) (af : Bool)
    (x : BitVec 32) (hx : x = a.toUInt32.toBitVec) :
    (f.arith (x &&& x) false false af).cond (jmpCondToX64 c).code = evalJcc32 c a 0 := by
  subst hx
  have h0 : (0 : UInt64).toUInt32.toBitVec = 0#32 := rfl
  have hsub : a.toUInt32.toBitVec - (0 : UInt64).toUInt32.toBitVec = a.toUInt32.toBitVec := by
    rw [h0, BitVec.sub_zero]
  have hbor : borrowSub a.toUInt32.toBitVec (0 : UInt64).toUInt32.toBitVec false = false := by
    rw [h0]; simp [borrowSub]
  have hovf : overflowSub a.toUInt32.toBitVec (0 : UInt64).toUInt32.toBitVec
      a.toUInt32.toBitVec = false := by
    rw [h0]; simp [overflowSub]
  have hcmp := rflags_cond_eq_evalJcc32 c hns a 0 f
  rw [hsub, hbor, hovf] at hcmp
  rw [BitVec.and_self, ← hcmp]
  cases c with
  | set => exact absurd rfl hns
  | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle =>
    simp [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith]

theorem cmp32Imm_set (b : CodeBuf) (d : Fin 10) (imm : Int32) :
    emitX64Cmp32Imm b .set d.val.toUInt8 imm = emitTest32ri32 b (hostReg d) imm.toUInt32 := by
  have hdm : d.val % 256 < 10 := by omega
  simp [emitX64Cmp32Imm, resolveGuestSrc, hostRegOf_fin10, hdm]

theorem cmp32Imm_cmp (b : CodeBuf) (cond : JmpCond) (hns : cond ≠ .set) (d : Fin 10)
    (imm : Int32) :
    emitX64Cmp32Imm b cond d.val.toUInt8 imm =
      (if imm == 0 then emitTest32rr b (hostReg d) (hostReg d)
       else emitAlu32ri32 b .cmp (hostReg d) imm) := by
  have hdm : d.val % 256 < 10 := by omega
  cases cond <;> first
    | exact absurd rfl hns
    | simp [emitX64Cmp32Imm, resolveGuestSrc, hostRegOf_fin10, hdm]

theorem cmp32Reg_set (b : CodeBuf) (d s : Fin 10) :
    emitX64Cmp32Reg b .set d.val.toUInt8 s.val.toUInt8 =
      emitTest32rr b (hostReg d) (hostReg s) := by
  have hdm : d.val % 256 < 10 := by omega
  have hsm : s.val % 256 < 10 := by omega
  simp [emitX64Cmp32Reg, hostRegOf_fin10, hdm, hsm]

theorem cmp32Reg_cmp (b : CodeBuf) (cond : JmpCond) (hns : cond ≠ .set) (d s : Fin 10) :
    emitX64Cmp32Reg b cond d.val.toUInt8 s.val.toUInt8 =
      emitAlu32rr b .cmp (hostReg d) (hostReg s) := by
  have hdm : d.val % 256 < 10 := by omega
  have hsm : s.val % 256 < 10 := by omega
  cases cond <;> first
    | exact absurd rfl hns
    | simp [emitX64Cmp32Reg, hostRegOf_fin10, hdm, hsm]

/-- **`emitX64Cmp32Imm`**: one instruction after which the x86 condition of `cond` is the
    guest's 32-bit comparison against the immediate. -/
theorem x64Spec_emitX64Cmp32Imm_fin10 (prof : Profile) (zones : ZoneMap) (b : CodeBuf)
    (buf : ByteArray) (base : Addr) (off : Nat) (vm : VmState) (cond : JmpCond) (lhs : Fin 10)
    (imm : Int32) (hem : EmittedAt b (emitX64Cmp32Imm b cond lhs.val.toUInt8 imm) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off +
          ((emitX64Cmp32Imm b cond lhs.val.toUInt8 imm).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc32 cond (vm.getReg lhs.val.toUInt8) (sext32To64 imm)) := by
  by_cases hset : cond = .set
  · subst hset
    rw [cmp32Imm_set] at hem ⊢
    exact x64Spec_flags1 prof zones b _ buf base off vm (test32ri32 (hostReg lhs) imm.toUInt32)
      _ _
      (fun s f => ∃ af, f = { s.cpu.rflags with rf := false }.arith
        ((s.cpu.gpr.get (hostReg lhs)).setWidth 32 &&& imm.toUInt32.toBitVec) false false af)
      (emitTest32ri32_bytes b _ _)
      (fun s htf hb => step_test32ri32 prof s (hostReg lhs) imm.toUInt32 htf hb)
      (fun s f hrel ⟨af, hf⟩ => by
        rw [hf]
        exact test32_set_cond _ _ _ af _ _
          (by rw [hrel.2.2 lhs, UInt64.toBitVec_toUInt32]) (sext32_low imm).symm) hem
  · rw [cmp32Imm_cmp b cond hset] at hem ⊢
    by_cases hi0 : imm = 0
    · subst hi0
      simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
      exact x64Spec_flags1 prof zones b _ buf base off vm (test32rr (hostReg lhs) (hostReg lhs))
        _ _
        (fun s f => ∃ af, f = { s.cpu.rflags with rf := false }.arith
          ((s.cpu.gpr.get (hostReg lhs)).setWidth 32 &&& (s.cpu.gpr.get (hostReg lhs)).setWidth 32)
          false false af)
        (emitTest32rr_bytes b _ _)
        (fun s htf hb => step_test32rr prof s (hostReg lhs) (hostReg lhs) htf hb)
        (fun s f hrel ⟨af, hf⟩ => by
          rw [hf]
          have h0 : sext32To64 0 = 0 := by decide
          rw [h0]
          exact test32_self_cond cond hset _ _ af _
            (by rw [hrel.2.2 lhs, UInt64.toBitVec_toUInt32])) hem
    · have hne : (imm == 0) = false := beq_eq_false_iff_ne.mpr hi0
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      exact x64Spec_flags1 prof zones b _ buf base off vm (alu32ri32 .cmp (hostReg lhs) imm) _ _
        (fun s f => f = { s.cpu.rflags with rf := false }.arith
          ((s.cpu.gpr.get (hostReg lhs)).setWidth 32 - imm.toBitVec)
          (borrowSub ((s.cpu.gpr.get (hostReg lhs)).setWidth 32) imm.toBitVec false)
          (overflowSub ((s.cpu.gpr.get (hostReg lhs)).setWidth 32) imm.toBitVec
            ((s.cpu.gpr.get (hostReg lhs)).setWidth 32 - imm.toBitVec))
          (auxSub ((s.cpu.gpr.get (hostReg lhs)).setWidth 32) imm.toBitVec false))
        (emitAlu32ri32_bytes b .cmp _ _)
        (fun s htf hb => step_cmp32ri32 prof s (hostReg lhs) imm htf hb)
        (fun s f hrel hf => by
          rw [hf]
          exact cmp32_cond cond hset _ _ _ _ _
            (by rw [hrel.2.2 lhs, UInt64.toBitVec_toUInt32]) (sext32_low imm).symm) hem

/-- **`emitX64Cmp32Reg`**: one instruction after which the x86 condition of `cond` is the
    guest's 32-bit comparison of two registers. -/
theorem x64Spec_emitX64Cmp32Reg_fin10 (prof : Profile) (zones : ZoneMap) (b : CodeBuf)
    (buf : ByteArray) (base : Addr) (off : Nat) (vm : VmState) (cond : JmpCond)
    (lhs rhs : Fin 10)
    (hem : EmittedAt b (emitX64Cmp32Reg b cond lhs.val.toUInt8 rhs.val.toUInt8) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off +
          ((emitX64Cmp32Reg b cond lhs.val.toUInt8 rhs.val.toUInt8).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc32 cond (vm.getReg lhs.val.toUInt8) (vm.getReg rhs.val.toUInt8)) := by
  by_cases hset : cond = .set
  · subst hset
    rw [cmp32Reg_set] at hem ⊢
    exact x64Spec_flags1 prof zones b _ buf base off vm (test32rr (hostReg lhs) (hostReg rhs))
      _ _
      (fun s f => ∃ af, f = { s.cpu.rflags with rf := false }.arith
        ((s.cpu.gpr.get (hostReg lhs)).setWidth 32 &&& (s.cpu.gpr.get (hostReg rhs)).setWidth 32)
        false false af)
      (emitTest32rr_bytes b _ _)
      (fun s htf hb => step_test32rr prof s (hostReg lhs) (hostReg rhs) htf hb)
      (fun s f hrel ⟨af, hf⟩ => by
        rw [hf]
        exact test32_set_cond _ _ _ af _ _
          (by rw [hrel.2.2 lhs, UInt64.toBitVec_toUInt32])
          (by rw [hrel.2.2 rhs, UInt64.toBitVec_toUInt32])) hem
  · rw [cmp32Reg_cmp b cond hset] at hem ⊢
    exact x64Spec_flags1 prof zones b _ buf base off vm (alu32rr .cmp (hostReg lhs) (hostReg rhs))
      _ _
      (fun s f => f = { s.cpu.rflags with rf := false }.arith
        ((s.cpu.gpr.get (hostReg lhs)).setWidth 32 - (s.cpu.gpr.get (hostReg rhs)).setWidth 32)
        (borrowSub ((s.cpu.gpr.get (hostReg lhs)).setWidth 32)
          ((s.cpu.gpr.get (hostReg rhs)).setWidth 32) false)
        (overflowSub ((s.cpu.gpr.get (hostReg lhs)).setWidth 32)
          ((s.cpu.gpr.get (hostReg rhs)).setWidth 32)
          ((s.cpu.gpr.get (hostReg lhs)).setWidth 32 - (s.cpu.gpr.get (hostReg rhs)).setWidth 32))
        (auxSub ((s.cpu.gpr.get (hostReg lhs)).setWidth 32)
          ((s.cpu.gpr.get (hostReg rhs)).setWidth 32) false))
      (emitAlu32rr_bytes b .cmp _ _)
      (fun s htf hb => step_cmp32rr prof s (hostReg lhs) (hostReg rhs) htf hb)
      (fun s f hrel hf => by
        rw [hf]
        exact cmp32_cond cond hset _ _ _ _ _
          (by rw [hrel.2.2 lhs, UInt64.toBitVec_toUInt32])
          (by rw [hrel.2.2 rhs, UInt64.toBitVec_toUInt32])) hem

/-! ## Conditional branches -/

/-- A conditional-branch slot over guest `r0..r9`: its condition, branch offset, compare
    emitter and the guest's verdict. -/
inductive JccOp : IrOpView → JmpCond → Int16 → (CodeBuf → CodeBuf) → (VmState → Bool) → Prop
  | imm64 (cond : JmpCond) (d : Fin 10) (off : Int16) (imm : Int32) :
      JccOp (.jcc64Imm cond d.val.toUInt8 off imm) cond off
        (fun b => emitX64Cmp64Imm b cond d.val.toUInt8 imm)
        (fun vm => evalJcc64 cond (vm.getReg d.val.toUInt8) (sext32To64 imm))
  | reg64 (cond : JmpCond) (d s : Fin 10) (off : Int16) :
      JccOp (.jcc64Reg cond d.val.toUInt8 s.val.toUInt8 off) cond off
        (fun b => emitX64Cmp64Reg b cond d.val.toUInt8 s.val.toUInt8)
        (fun vm => evalJcc64 cond (vm.getReg d.val.toUInt8) (vm.getReg s.val.toUInt8))
  | imm32 (cond : JmpCond) (d : Fin 10) (off : Int16) (imm : Int32) :
      JccOp (.jcc32Imm cond d.val.toUInt8 off imm) cond off
        (fun b => emitX64Cmp32Imm b cond d.val.toUInt8 imm)
        (fun vm => evalJcc32 cond (vm.getReg d.val.toUInt8) (sext32To64 imm))
  | reg32 (cond : JmpCond) (d s : Fin 10) (off : Int16) :
      JccOp (.jcc32Reg cond d.val.toUInt8 s.val.toUInt8 off) cond off
        (fun b => emitX64Cmp32Reg b cond d.val.toUInt8 s.val.toUInt8)
        (fun vm => evalJcc32 cond (vm.getReg d.val.toUInt8) (vm.getReg s.val.toUInt8))

/-- The guest step of a conditional branch: one unit charged, control at the target when the
    condition holds and at the next slot otherwise. -/
theorem guest_jcc {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {op : IrOpView} {cond : JmpCond} {off : Int16} {cmp : CodeBuf → CodeBuf}
    {tkn : VmState → Bool} (hjcc : JccOp op cond off cmp tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) :
    stepPackedIr ir sys st = .cont (charged st
      (if tkn st.vm then jumpTargetPc st.vm.pc off else st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  cases hjcc <;>
    (simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
     rfl)

theorem jccRelax_size (b : CodeBuf) (cc : X64Cond) (t : UInt32) :
    b.bytes.size + 2 ≤ (emitJccRelaxFixup b cc t).bytes.size := by
  have h1 : ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size =
      b.bytes.size + 2 := by
    change ((b.bytes.push 0x0F).push _).size = _
    rw [ByteArray.size_push, ByteArray.size_push]
  have h2 := (CodeBuf.isPrefix_emitRel32Fixup
    ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)) t fixupKindJccRelax).1
  change _ ≤ (((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).emitRel32Fixup t
    fixupKindJccRelax).bytes.size
  omega

theorem jccOp_pure {op : IrOpView} {cond : JmpCond} {off : Int16} {cmp : CodeBuf → CodeBuf}
    {tkn : VmState → Bool} (hjcc : JccOp op cond off cmp tkn) (b : CodeBuf) :
    (cmp b).fixups = b.fixups ∧ b.bytes.size ≤ (cmp b).bytes.size := by
  cases hjcc with
  | imm64 cond d off imm =>
    refine ⟨?_, (isPrefix_emitX64Cmp64Imm_fin10 b cond d imm).1⟩
    unfold emitX64Cmp64Imm resolveGuestSrc
    simp only [fin10_lt10 d, ↓reduceIte]
    cases cond <;> x64_fix
  | reg64 cond d s off =>
    refine ⟨?_, (isPrefix_emitX64Cmp64Reg_fin10 b cond d s).1⟩
    unfold emitX64Cmp64Reg
    simp only [fin10_lt10 d, fin10_lt10 s, decide_true, Bool.and_true, ↓reduceIte]
    cases cond <;> rfl
  | imm32 cond d off imm =>
    by_cases hset : cond = .set
    · subst hset
      dsimp only
      rw [cmp32Imm_set]
      exact ⟨rfl, by rw [emitTest32ri32_bytes, CodeBuf.pushBytes_size]; omega⟩
    · dsimp only
      rw [cmp32Imm_cmp b cond hset]
      split
      · exact ⟨rfl, by rw [emitTest32rr_bytes, CodeBuf.pushBytes_size]; omega⟩
      · exact ⟨rfl, by rw [emitAlu32ri32_bytes, CodeBuf.pushBytes_size]; omega⟩
  | reg32 cond d s off =>
    by_cases hset : cond = .set
    · subst hset
      dsimp only
      rw [cmp32Reg_set]
      exact ⟨rfl, by rw [emitTest32rr_bytes, CodeBuf.pushBytes_size]; omega⟩
    · dsimp only
      rw [cmp32Reg_cmp b cond hset]
      exact ⟨rfl, by rw [emitAlu32rr_bytes, CodeBuf.pushBytes_size]; omega⟩

/-- The compare of a conditional-branch slot: one instruction, no register written, and the
    x86 condition of `cond` equal to the guest's verdict. -/
theorem jccOp_spec (prof : Profile) (zones : ZoneMap) (b : CodeBuf) (buf : ByteArray)
    (base : Addr) (off : Nat) (vm : VmState) {op : IrOpView} {cond : JmpCond} {joff : Int16}
    {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool} (hjcc : JccOp op cond joff cmp tkn)
    (hem : EmittedAt b (cmp b) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((cmp b).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧ X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code = tkn vm) := by
  cases hjcc with
  | imm64 cond d joff imm =>
    exact x64Spec_emitX64Cmp64Imm_fin10 prof zones b buf base off vm cond d imm hem
  | reg64 cond d s joff =>
    exact x64Spec_emitX64Cmp64Reg_fin10 prof zones b buf base off vm cond d s hem
  | imm32 cond d joff imm =>
    exact x64Spec_emitX64Cmp32Imm_fin10 prof zones b buf base off vm cond d imm hem
  | reg32 cond d s joff =>
    exact x64Spec_emitX64Cmp32Reg_fin10 prof zones b buf base off vm cond d s hem

/-- **A flag-setting prefix followed by a conditional branch.** The prefix `b → b1` is
    fixup-free, writes no register and leaves the x86 condition `cc` equal to the guest's
    verdict `taken`. The branch stands at the end of the prefix, tests `cc` (or its inverse
    when `inv`), and reaches image offset `j` when its condition holds and `fall` otherwise,
    in either relaxed width. The compare's flags are state inside the slot only. -/
theorem sim_cmpJcc (a : X64Arch) (base : Addr) {b b1 cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Int} {j fall next0 next1 : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {cc : X64Cond} {inv taken : Bool}
    (guest : stepPackedIr ir sys st = .cont (charged st (if taken then next1 else next0)))
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size) (ext : X64Ext b1 cb)
    (site : X64RelaxedJccAt (finalizeX64CodeBuf cb offs tid).1 (if inv then invertCond cc else cc)
      (x64RemapOff cb offs b1.bytes.size) fall j)
    (hj : j < (finalizeX64CodeBuf cb offs tid).1.size)
    (himg : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31) (hfall : fall < 2 ^ 31)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (spec : EmittedAt b b1 (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) →
      X64StepSpec a.profile defaultZoneMap 1 flagsBit 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun _ s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            (b1.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s' ∧ s'.cpu.rflags.cond cc.code = taken)) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (if taken then next1 else next0) (if (taken != inv) then j else fall) := by
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
  have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
      ∃ s1, (X64Frame a.profile.feat defaultZoneMap flagsBit 0 ms.1 s1 ∧
          CodeBuf.LoadedX64 a.profile.feat s1 base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s1 ∧ s1.cpu.rflags.cond cc.code = taken) ∧
        StateAt s1 s'
          (if ({ s1.cpu.rflags with rf := false } : Rflags).cond
              (if inv then invertCond cc else cc).code
           then base.add j else base.add fall) s1.cpu.gpr) := by
    refine ExecSteps.trans ((spec hem).sound ms.1 hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩)
      (fun s1 h1 => ?_)
    obtain ⟨hf1, hrip1, hload1, hsim1, hc1⟩ := h1
    have hrip1' : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
      rw [hrip1, hoff]
    exact (jcc_either_rel8_or_rel32_spec a.profile s1 base _ _ _ _ j hload1 hrip1' hf1.tf
      (fun _ => (hload1 j hj).1) hfall (by omega) site).mono
      (fun s' h2 => ⟨s1, ⟨hf1, hload1, hsim1, hc1⟩, h2⟩)
  obtain ⟨mt, hstep, s1, ⟨hf1, hload1, hsim1, hc1⟩, h2⟩ := a.of_execSteps exec ms.2
  have htaken : ({ s1.cpu.rflags with rf := false } : Rflags).cond
      (if inv then invertCond cc else cc).code = (taken != inv) := by
    rw [rflags_cond_rf_false]
    cases inv
    · simp [hc1]
    · simp [rflags_cond_invertCond, hc1]
  have hsim : X64SimRel st.vm mt.1 :=
    ⟨h2.tf_false, hsim1.2.1, fun i => by rw [h2.gprs_eq]; exact hsim1.2.2 i⟩
  have hcuEq : mt.1.cpu.gpr.get x64Cu = ms.1.cpu.gpr.get x64Cu := by
    rw [h2.gprs_eq]
    exact hf1.gpr x64Cu (by decide)
  have hf2 : X64Frame a.profile.feat defaultZoneMap flagsBit 0 s1 mt.1 :=
    x64Frame_of_stateAt_mask h2 (fun _ _ => rfl) (by decide)
  refine ⟨_, mt, 1 + 1, guest, rfl, rfl, rfl, rfl, hstep, boundary_charged hrel hsim hcuEq,
    ⟨?_, loadedX64_of_same_mem_pkru hload1 (by rw [h2.proc_eq]) h2.pkru_eq⟩,
    (hf1.trans hf2).weaken (by decide) (by decide), rfl, rfl, rfl⟩
  rw [h2.rip_eq, htaken]
  split <;> rfl

/-- **A conditional branch at its jump site.** The compare the slot's emitter appends, then a
    branch on the slot's condition (inverted when `inv`) that reaches image offset `j` when it
    is taken and `fall` when it is not. With `inv = false` the host is at `j` exactly when
    the guest is at the branch target. The slot's own unit of the block debit is consumed on
    both edges. -/
theorem sim_jcc_site (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n : Int} {j fall : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {op : IrOpView} {cond : JmpCond}
    {off : Int16} {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool} (inv : Bool)
    (hjcc : JccOp op cond off cmp tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (cmp b) cb)
    (site : X64RelaxedJccAt (finalizeX64CodeBuf cb offs tid).1
      (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond)
      (x64RemapOff cb offs (cmp b).bytes.size) fall j)
    (hj : j < (finalizeX64CodeBuf cb offs tid).1.size)
    (himg : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31) (hfall : fall < 2 ^ 31)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (if tkn st.vm then jumpTargetPc st.vm.pc off else st.vm.pc + 1)
      (if (tkn st.vm != inv) then j else fall) :=
  sim_cmpJcc a base (guest_jcc hjcc hcu hpc hcold hop) hrel hw wf (jccOp_pure hjcc b) ext site
    hj himg hfall hat
    (fun hem => jccOp_spec a.profile defaultZoneMap b _ base _ st.vm hjcc hem)

/-- With a redirect, `emitX64Op` emits the compare and one relaxable branch to the redirect's
    label, on the slot's condition or its inverse. The refund is not emitted. -/
theorem emitX64Op_jcc_redirect {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool} (hjcc : JccOp op cond off cmp tkn)
    {paid : Int} {cuB : Nat} {w0 w1 slow : Bool} {dest : UInt32} {inv : Bool} :
    emitX64Op ir plan ⟨tk, b⟩ pc op paid cuB w0 w1 slow (some (dest, inv)) =
      ⟨tk, emitJccRelaxFixup (cmp b)
        (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest⟩ := by
  cases hjcc <;> rfl

/-- Without a redirect, `emitX64Op` emits the compare and hands the branch and the bound offset of
    the target to `emitLocalBranch`. -/
theorem emitX64Op_jcc_none {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {op : IrOpView} {cond : JmpCond} {off : Int16}
    {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool} (hjcc : JccOp op cond off cmp tkn)
    {paid : Int} {cuB : Nat} {w0 w1 slow : Bool} :
    ∃ target : UInt32, emitX64Op ir plan ⟨tk, b⟩ pc op paid cuB w0 w1 slow none =
      ⟨tk, emitLocalBranch (cmp b) (some (jmpCondToX64 cond))
        (resolveJumpTarget tk.targets (jumpTargetPc pc off)) target⟩ := by
  cases hjcc <;> exact ⟨_, rfl⟩

/-- For a conditional branch `emitX64SliceBody` emits what `emitX64Op` emits without a
    redirect. -/
theorem sliceOp_jcc {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {op : IrOpView} {cond : JmpCond} {off : Int16} {cmp : CodeBuf → CodeBuf}
    {tkn : VmState → Bool} (hjcc : JccOp op cond off cmp tkn) (hlt : pc < env.endPc)
    (hop : ir.getSlot pc = op) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc op env.paid cuCur env.win0Spilled
        env.win1Spilled env.forceSlowWin none := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  cases hjcc <;>
    (simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
     rfl)

/-- **A redirected conditional branch at the bytes `emitX64Op` emits for it**, for any block
    debit, consumed-debit count, spill flags and slow-window mode. The host stands at the
    redirect's image offset `j` when the guest's verdict differs from `inv`, and at the end of
    the slot's bytes otherwise. -/
theorem sim_emitX64Op_jcc_redirect (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {dest : UInt32} {inv : Bool} {n : Int} {j : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {op : IrOpView}
    {cond : JmpCond} {off : Int16} {cmp : CodeBuf → CodeBuf} {tkn : VmState → Bool}
    (hjcc : JccOp op cond off cmp tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow
      (some (dest, inv))).cb cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (site : X64RelaxedJccAt (finalizeX64CodeBuf cb offs tid).1
      (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond)
      (x64RemapOff cb offs (cmp b).bytes.size)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow
        (some (dest, inv))).cb.bytes.size) j)
    (hj : j < (finalizeX64CodeBuf cb offs tid).1.size)
    (himg : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (if tkn st.vm then jumpTargetPc st.vm.pc off else st.vm.pc + 1)
      (if (tkn st.vm != inv) then j
       else x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow
        (some (dest, inv))).cb.bytes.size) := by
  rw [emitX64Op_jcc_redirect hjcc] at ext site ⊢
  dsimp only at ext site ⊢
  have hle := jccRelax_size (cmp b)
    (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest
  have hb2 := ext.bytes.1
  have hfall := Nat.lt_of_le_of_lt (x64RemapOff_le_self cb offs
    (emitJccRelaxFixup (cmp b)
      (if inv then invertCond (jmpCondToX64 cond) else jmpCondToX64 cond) dest).bytes.size)
    (Nat.lt_of_le_of_lt hb2 hsize)
  exact sim_jcc_site a base inv hjcc hcu hpc hcold hop hrel hw wf
    ((X64Ext.emitJccRelaxFixup (cmp b) _ dest (by omega)).trans ext) site hj himg hfall hat

/-! ## Steps that consume several compute units -/

/-- One guest step from `st` that consumes `c ≥ 1` compute units, matched by host steps from
    `ms`. The guest step is `.cont` when `c = 1` and `.contSpan (c - 1)` when `c > 1`. It
    lands on a boundary with `n` units of the block debit still to consume, guest control at
    `next`, host at byte `off'`, with effect `E`. -/
def SpanStep (a : X64Arch) (E : Effect) (base : Addr) (img : ByteArray) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (ms : X64Arch.MachineState)
    (c : Nat) (n : Int) (next off' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
    ((stepPackedIr ir sys st = .cont st' ∧ c = 1) ∨
      ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c) ∧
    st'.vm.pc = next ∧ st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧
    st'.vm.regs.size = st.vm.regs.size ∧ st'.coldMidBlock = false ∧
    StepN a.machine k ms mt ∧ X64Boundary mt.1 st' n ∧
    X64At a.profile.feat base img off' mt.1 ∧ E st ms.1 st' mt.1

/-- A one-unit slot step is a span step. -/
theorem SlotStep.toSpan {a : X64Arch} {E : Effect} {base : Addr} {img : ByteArray}
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {n : Int} {next off' : Nat}
    (h : SlotStep a E base img ir sys st ms n next off') :
    SpanStep a E base img ir sys st ms 1 n next off' := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨st', mt, k, Or.inl ⟨h1, rfl⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **A span step as the end of a trace.** A step of any cost that ends its emission unit
    with no debit outstanding hands over to the entry relation: by `exit_cont` when it costs
    one unit and by `exit_span` otherwise. -/
theorem trace_span_exit (a : X64Arch) {E : Effect} {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    {base : Addr} {img : ByteArray} {ir : PackedIrProg} {plan : MachPlan}
    {sys : SyscallHandler} {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    {st : PackedIrState} {ms : X64Arch.MachineState} {c m next j : Nat}
    (hrel : X64Boundary ms.1 st m) (hend : machPlanEndsUnit ir plan st.vm.pc = true)
    (hI : I st ms.1) (hstep : SpanStep a E base img ir sys st ms c 0 next j)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState), st'.vm.pc = next →
      st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int) → st'.vm.regs.size = st.vm.regs.size →
      st'.coldMidBlock = false → X64Boundary mt.1 st' 0 →
      X64At a.profile.feat base img j mt.1 → I st' mt.1 → entry st' mt) :
    CfgTrace a.machine Bnd ir plan sys entry halt m st ms := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hstep
  have hent := hentry st' mt h2 h3 h4 h5 h7 h8 (hE _ _ _ _ h9 hI)
  rcases h1 with ⟨h1, _⟩ | ⟨short, h1, _⟩
  · exact .exit_cont (B := Bnd) hrel hend h1 h6 hent
  · exact .exit_span (B := Bnd) hrel h1 h6 hent

/-- A funded multi-unit macro step continues: the out-of-compute edge inside
    `stepMacroCond` is ruled out by the guest holding at least the step's cost. -/
theorem stepMacroCond_funded (st : PackedIrState) (cost : Nat) (oocPc : Nat → Nat)
    (nextSt : PackedIrState) (hfund : ((Nat.max 1 cost : Nat) : Int) ≤ st.vm.cu.toInt) :
    (stepMacroCond st cost oocPc nextSt = .cont nextSt ∧ Nat.max 1 cost = 1) ∨
    (∃ short, stepMacroCond st cost oocPc nextSt =
      .contSpan (Nat.max 1 cost - 1) nextSt short ∧ 1 < Nat.max 1 cost) := by
  unfold stepMacroCond
  have h1 : ¬ st.vm.cu.toInt < ((Nat.max 1 cost : Nat) : Int) := by omega
  have hge : 1 ≤ Nat.max 1 cost := Nat.le_max_left 1 cost
  by_cases h2 : Nat.max 1 cost ≤ 1
  · left
    simp only [h1, h2, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  · right
    simp only [h1, h2, ↓reduceIte]
    exact ⟨_, rfl, by omega⟩

/-- The meter after a step of `c` units. -/
theorem cu_span_step (cu : Int64) (n c : Nat) :
    cu.toBitVec - BitVec.ofNat 64 (n + c) =
      (cu - Int64.ofInt (c : Int)).toBitVec - BitVec.ofNat 64 n := by
  have h1 : (cu - Int64.ofInt (c : Int)).toBitVec = cu.toBitVec - BitVec.ofInt 64 (c : Int) := rfl
  rw [h1, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem natMax1_idem (x : Nat) : Nat.max 1 (Nat.max 1 x) = Nat.max 1 x :=
  Nat.max_eq_right (Nat.le_max_left 1 x)

/-! ## `nop` -/

theorem emitX64Op_nop {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {c : UInt8} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.nop c) paid cuB w0 w1 slow redirect = ⟨tk, b⟩ := rfl

theorem sliceOp_nop {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {c : UInt8} (hlt : pc < env.endPc) (hop : ir.getSlot pc = .nop c) :
    sliceOp ir env pc cuCur tk b = ⟨tk, b⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  rfl

/-- A funded `nop c` consumes `max 1 c` guest units and gives a `SpanStep` at the
    same host offset. Its proof chooses zero host steps. For the buffer equality see
    `emitX64Op_nop`. -/
theorem sim_nop (a : X64Arch) (base : Addr) {img : ByteArray} {off : Nat} {n : Int}
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {c : UInt8}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .nop c)
    (hfund : ((Nat.max 1 c.toNat : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + Nat.max 1 c.toNat))
    (hat : X64At a.profile.feat base img off ms.1) :
    SpanStep a (Quiet a.profile.feat) base img ir sys st ms (Nat.max 1 c.toNat) n
      (st.vm.pc + 1) off := by
  have hstep := stepMacroCond_funded { st with coldMidBlock := false } (Nat.max 1 c.toNat)
    (fun k => st.vm.pc + k)
    { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (Nat.max 1 c.toNat : Nat),
                                 pc := st.vm.pc + 1 },
              coldMidBlock := false }
    (by rw [natMax1_idem]; exact hfund)
  rw [natMax1_idem] at hstep
  have hguest : stepPackedIr ir sys st =
      stepMacroCond { st with coldMidBlock := false } (Nat.max 1 c.toNat)
        (fun k => st.vm.pc + k)
        { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (Nat.max 1 c.toNat : Nat),
                                     pc := st.vm.pc + 1 },
                  coldMidBlock := false } := by
    rw [stepPackedIr_hot hcu hpc hcold hop]
    simp only [stepOpView, stepMacroFixed, IrOpView.slotSpan, Bool.false_and]
  rw [← hguest] at hstep
  refine ⟨_, ms, 0, hstep, rfl, rfl, rfl, rfl, .zero ms,
    ⟨x64SimRel_of_regs hrel.1 rfl, ?_⟩, hat,
    quietFrame (X64Frame.refl a.profile.feat defaultZoneMap ms.1 hrel.1.1) (by decide), rfl, rfl,
    rfl⟩
  rw [hrel.2]
  exact cu_debit_steps st.vm.cu n (Nat.max 1 c.toNat)

/-! ## Fixed-cost macros that write one register -/

/-- `c` units charged at once, `dst` written, control at `next`. -/
def wroteSpan (st : PackedIrState) (dst : Sbpf.Reg) (v : UInt64) (next c : Nat) : PackedIrState :=
  PackedIrState.setReg
    { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (c : Int) }, coldMidBlock := false }
    dst v next

theorem boundary_wroteSpan {s t : ZellicX86.State} {st : PackedIrState} {n : Int} {next c : Nat}
    {dst : Sbpf.Reg} {v : UInt64}
    (hrel : X64Boundary s st (n + c)) (hsim : X64SimRel (st.vm.setReg dst v) t)
    (hcu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu) :
    X64Boundary t (wroteSpan st dst v next c) n := by
  refine ⟨x64SimRel_of_regs hsim rfl, ?_⟩
  rw [hcu, hrel.2]
  exact cu_debit_steps st.vm.cu n c

/-- `Quiet`, and the window registers stay. -/
def QuietW (feat : Features) : Effect := fun st s st' t =>
  Quiet feat st s st' t ∧ t.cpu.gpr.get rdx = s.cpu.gpr.get rdx ∧ t.cpu.gpr.get rcx = s.cpu.gpr.get rcx

theorem mask_part {m : UInt32} (h : ((m &&& (regBit rdx.val ||| regBit rcx.val)) == 0) = true) :
    ((m &&& regBit rdx.val) == 0) = true ∧ ((m &&& regBit rcx.val) == 0) = true := by
  simp only [beq_iff_eq] at h ⊢
  have key : ∀ x y z : BitVec 32, x &&& (y ||| z) = 0#32 → x &&& y = 0#32 ∧ x &&& z = 0#32 := fun x y z h => by
    have e : ∀ i, (x &&& y).getLsbD i = false ∧ (x &&& z).getLsbD i = false := fun i => by
      have := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
      revert this
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide
    exact ⟨BitVec.eq_of_getLsbD_eq fun i _ => by rw [(e i).1, BitVec.getLsbD_zero], BitVec.eq_of_getLsbD_eq fun i _ => by rw [(e i).2, BitVec.getLsbD_zero]⟩
  obtain ⟨h1, h2⟩ := key m.toBitVec (regBit rdx.val).toBitVec (regBit rcx.val).toBitVec (congrArg UInt32.toBitVec h)
  exact ⟨UInt32.eq_of_toBitVec_eq h1, UInt32.eq_of_toBitVec_eq h2⟩

/-- **A step of `c` units that writes one guest register.** `sim_pureWrite` for a guest step
    of any cost: the block holds `n + c` units of debit before and `n` after. -/
theorem sim_spanWrite (a : X64Arch) (base : Addr) {zones : ZoneMap} {m : UInt32}
    {b b' cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {n : Int} {next c : Nat}
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {dst : Sbpf.Reg} {v : UInt64}
    (h10 : dst.toNat ≠ 10) (hrel : X64Boundary ms.1 st (n + c))
    (guest : (stepPackedIr ir sys st = .cont (wroteSpan st dst v next c) ∧ c = 1) ∨
      ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) (wroteSpan st dst v next c) short ∧
        1 < c)
    (hm : ((m &&& hotMask) == m) = true) (hmcu : ((m &&& regBit x64Cu.val) == 0) = true)
    (hmw : ((m &&& (regBit rdx.val ||| regBit rcx.val)) == 0) = true) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hpure : b'.fixups = b.fixups ∧ b.bytes.size ≤ b'.bytes.size) (ext : X64Ext b' cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (spec : EmittedAt b b' (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) →
      ∃ k, X64StepSpec a.profile zones k m 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun _ s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            (b'.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel (st.vm.setReg dst v) s')) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms c n
      next (x64RemapOff cb offs b'.bytes.size) := by
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
  obtain ⟨k, hspec⟩ := spec hem
  obtain ⟨mt, hstep, hf, hrip, hload, hsim⟩ :=
    a.of_execSteps (hspec.sound ms.1 hrel.1.1 ⟨hat.1, hat.2, hrel.1⟩) ms.2
  refine ⟨_, mt, k, guest, rfl, rfl,
    by simp [wroteSpan, PackedIrState.setReg, VmState.setReg], rfl,
    hstep, boundary_wroteSpan hrel hsim (hf.gpr x64Cu hmcu), ⟨by rw [hoff]; exact hrip, hload⟩,
    ⟨quietFrame hf hm, rfl, rfl, ?_⟩, hf.gpr rdx (mask_part hmw).1, hf.gpr rcx (mask_part hmw).2⟩
  exact vmState_getReg_setReg_ne _ dst 10 v (fun h => h10 (by rw [← h]; rfl))

theorem decodeMacroCu_pos (raw : UInt8) : 1 ≤ decodeMacroCu raw := by
  unfold decodeMacroCu
  split
  · omega
  · rename_i h
    have h0 : raw ≠ 0 := fun h' => h (by rw [h']; rfl)
    have : raw.toNat ≠ 0 := fun h' => h0 (UInt8.toNat_inj.mp h')
    omega

theorem stepMacroFixed_funded (st0 : PackedIrState) (ct : Nat) (hct : 1 ≤ ct)
    (nextSt : PackedIrState) (hfund : (ct : Int) ≤ st0.vm.cu.toInt) :
    (stepMacroFixed st0 ct nextSt = .cont nextSt ∧ ct = 1) ∨
    ∃ short, stepMacroFixed st0 ct nextSt = .contSpan (ct - 1) nextSt short ∧ 1 < ct := by
  have hmax : Nat.max 1 ct = ct := Nat.max_eq_right hct
  have h := stepMacroCond_funded st0 ct (fun k => st0.vm.pc + k) nextSt
    (by rw [hmax]; exact hfund)
  rw [hmax] at h
  exact h

/-- Macros of fixed cost that write one register from registers, with the value the guest
    writes. -/
inductive MacroFixed (vm : VmState) : MacroKind → UInt8 → UInt8 → UInt32 → UInt32 → UInt64 → Prop
  | rot64Imm (r1 r2 : UInt8) (a0 a1 : UInt32) :
      MacroFixed vm .rot64Imm r1 r2 a0 a1 (evalRotl64 (vm.getReg r1) a0.toNat)
  | rot32Imm (r1 r2 : UInt8) (a0 a1 : UInt32) :
      MacroFixed vm .rot32Imm r1 r2 a0 a1 (evalRotl32 (vm.getReg r1) a0.toNat)
  | leaImm64 (r1 r2 : UInt8) (a0 a1 : UInt32) :
      MacroFixed vm .leaImm64 r1 r2 a0 a1 (vm.getReg r1 + sext32To64 (Int32.ofUInt32 a0))
  | ubfx64 (r1 r2 : UInt8) (a0 a1 : UInt32) :
      MacroFixed vm .ubfx64 r1 r2 a0 a1 (evalUbfx64 (vm.getReg r1) a0.toNat a1.toNat)
  | shiftAdd64 (r1 r2 : UInt8) (a0 a1 : UInt32) :
      MacroFixed vm .shiftAdd64 r1 r2 a0 a1
        (evalShiftAdd64 (vm.getReg r1) (vm.getReg r2) a0.toNat)
  | sextShift64 (r1 r2 : UInt8) (a0 a1 : UInt32) :
      MacroFixed vm .sextShift64 r1 r2 a0 a1
        (arsh64 (vm.getReg r1 <<< UInt64.ofNat (64 - a0.toNat)) (UInt64.ofNat (64 - a0.toNat)))

/-- The guest step of a fixed-cost macro whose cost the guest holds: the internal
    out-of-compute edge is not taken, the register is written and all `decodeMacroCu cuT`
    units are charged in one step. -/
theorem guest_macroFixed {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {kind : MacroKind} {span cuT cuA r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} {v : UInt64}
    (hmf : MacroFixed st.vm kind r1 r2 a0 a1 v)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp kind span cuT cuA r0 r1 r2 r3 a0 a1)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt) :
    (stepPackedIr ir sys st = .cont (wroteSpan st r0 v
        (st.vm.pc + (if span == 0 then 1 else span.toNat)) (decodeMacroCu cuT)) ∧
      decodeMacroCu cuT = 1) ∨
    ∃ short, stepPackedIr ir sys st = .contSpan (decodeMacroCu cuT - 1) (wroteSpan st r0 v
        (st.vm.pc + (if span == 0 then 1 else span.toNat)) (decodeMacroCu cuT)) short ∧
      1 < decodeMacroCu cuT := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  cases hmf <;>
    exact stepMacroFixed_funded { st with coldMidBlock := false } _ (decodeMacroCu_pos cuT) _ hfund

/-- For these macros `emitX64Op` appends the straight-line macro emitter's bytes, for any
    block debit, consumed-debit count, slow-window mode and redirect. -/
theorem emitX64Op_macroFixed {vm : VmState} {kind : MacroKind} {r1 r2 : UInt8} {a0 a1 : UInt32}
    {v : UInt64} (hmf : MacroFixed vm kind r1 r2 a0 a1 v) {ir : PackedIrProg} {plan : MachPlan}
    {tk : EmitTasks} {b : CodeBuf} {pc : Nat} {span cuT cuA r0 r3 : UInt8} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp kind span cuT cuA r0 r1 r2 r3 a0 a1) paid cuB w0 w1
        slow redirect =
      ⟨tk, emitX64MacroStraightLineToBuf b kind cuT cuA r0 r1 r2 r3 a0 a1 w0 w1⟩ := by
  cases hmf <;> cases slow <;> rfl

/-- **A fixed-cost one-register macro at the bytes `emitX64Op` emits for it.** The guest
    value comes from `MacroFixed`; the host spec of the macro's bytes and their being
    fixup-free are supplied per macro (the step count may depend on the operands). The block holds `n + decodeMacroCu cuT` units of debit
    before the slot and `n` after. -/
theorem sim_emitX64Op_macroFixed (a : X64Arch) (base : Addr) {zones : ZoneMap} {m : UInt32}
    {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks}
    {plan : MachPlan} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)}
    {n : Int} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {kind : MacroKind} {span cuT cuA r1 r2 r3 : UInt8}
    {a0 a1 : UInt32} {v : UInt64} {d : Fin 10}
    (hmf : MacroFixed st.vm kind r1 r2 a0 a1 v)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp kind span cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hm : ((m &&& hotMask) == m) = true) (hmcu : ((m &&& regBit x64Cu.val) == 0) = true)
    (hmw : ((m &&& (regBit rdx.val ||| regBit rcx.val)) == 0) = true) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hbuf : emitX64MacroStraightLineToBuf b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1 w0 w1 =
      (emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1)
    (hpure : (emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1.fixups =
        b.fixups ∧
      b.bytes.size ≤
        (emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1.bytes.size)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (spec : EmittedAt b (emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1
        (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) →
      ∃ k, X64StepSpec a.profile zones k m 0
        (fun s => s.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size) ∧
          CodeBuf.LoadedX64 a.profile.feat s base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel st.vm s)
        (fun _ s' =>
          s'.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size +
            ((emitX64MacroStraightLine b kind cuT cuA d.val.toUInt8 r1 r2 r3 a0 a1).1.bytes.size -
              b.bytes.size)) ∧
          CodeBuf.LoadedX64 a.profile.feat s' base (finalizeX64CodeBuf cb offs tid).1 ∧
          X64SimRel (st.vm.setReg d.val.toUInt8 v) s')) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  rw [hop, emitX64Op_macroFixed hmf] at ext ⊢
  dsimp only at ext ⊢
  rw [hbuf] at ext ⊢
  exact sim_spanWrite a base (fin10_ne10 d) hrel (guest_macroFixed hmf hcu hpc hcold hop hfund)
    hm hmcu hmw hw wf hpure ext hat spec

theorem mask_dstf_w (d : Fin 10) : (((regBit (hostReg d).val ||| flagsBit) &&& (regBit rdx.val ||| regBit rcx.val)) == 0) = true := by
  revert d; decide

theorem macro_leaImm64_form (b : CodeBuf) (cuT cuA : UInt8) (d s : Fin 10) (r2 r3 : UInt8)
    (a0 a1 : UInt32) :
    emitX64MacroStraightLine b .leaImm64 cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1 =
      (emitLea64Disp b (hostReg d) (hostReg s) (Int32.ofUInt32 a0), false, false) := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte, hostRegOf_fin10]

/-- **`leaImm64`** (`dst := src + sext32 disp`): one `LEA`, at the bytes `emitX64Op` emits. -/
theorem sim_emitX64Op_leaImm64 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA r2 r3 : UInt8} {a0 a1 : UInt32} {d s : Fin 10}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      .macroOp .leaImm64 span cuT cuA d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hform := macro_leaImm64_form b cuT cuA d s r2 r3 a0 a1
  refine sim_emitX64Op_macroFixed a base (zones := defaultZoneMap)
    (MacroFixed.leaImm64 s.val.toUInt8 r2 a0 a1) hcu hpc hcold hop hfund hrel
    (mask_dstf_hot d) (mask_dstf_cu d) (mask_dstf_w d) hw wf ?_ ?_ ext hat
    (fun hem => ⟨1, x64Spec_macro_leaImm64 a.profile defaultZoneMap b _ base _ st.vm cuT cuA d s
      r2 r3 a0 a1 hem⟩)
  · unfold emitX64MacroStraightLineToBuf
    rw [hform]
    rfl
  · rw [hform]
    exact ⟨rfl, (isPrefix_emitLea64Disp b _ _ _).1⟩

/-! ## `fusedCmpBranch`: the guest step -/

/-- The guest step of a fused ALU-and-branch whose two units the guest holds. The internal
    out-of-compute edge is not taken. The ALU result `v` decides the branch. A writing op
    leaves `v` in `dst`; the test `and` leaves the registers of `st`. -/
theorem guest_fused {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {is32 isImm : Bool} {aluOp : AluOp} {cond : JmpCond} {dst src : Sbpf.Reg} {brOff : Int16}
    {aluImm cmpImm : Int32} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      .fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm)
    (hv : (if is32 then evalAlu32 ir.version aluOp isImm (st.vm.getReg dst)
            (if isImm then sext32To64 aluImm else st.vm.getReg src)
           else evalAlu64 ir.version aluOp isImm (st.vm.getReg dst)
            (if isImm then sext32To64 aluImm else st.vm.getReg src)) = some v)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt) :
    ∃ short, stepPackedIr ir sys st = .contSpan 1
      (PackedIrState.clearWins
        { st.vm with
            regs := if fusedWritesDst aluOp then (st.vm.setReg dst v).regs else st.vm.regs,
            cu := st.vm.cu - 1 - 1,
            pc := if (if is32 then evalJcc32 cond v (sext32To64 cmpImm)
                      else evalJcc64 cond v (sext32To64 cmpImm))
                  then jumpTargetPc (st.vm.pc + 1) brOff else st.vm.pc + 2 } false) short := by
  have hpos : ¬ (st.vm.cu - 1 ≤ 0) := by
    intro hle
    have h0 := Int64.le_iff_toInt_le.mp hle
    have hz : (0 : Int64).toInt = 0 := by decide
    rw [cu_pred_toInt (by omega)] at h0
    omega
  have hv' : (if is32 then evalAlu32 ir.version aluOp isImm
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
        (if isImm then sext32To64 aluImm
         else VmState.getReg { st.vm with cu := st.vm.cu - 1 } src)
      else evalAlu64 ir.version aluOp isImm
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
        (if isImm then sext32To64 aluImm
         else VmState.getReg { st.vm with cu := st.vm.cu - 1 } src)) = some v := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, hpos, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## The straight-line fragment with the immediate forms added here -/

theorem immShift_noTrap {aop : AluOp} {sop : X64ShiftOp} {f : UInt64 → UInt64 → UInt64}
    (h : immShiftForm aop sop f) : NoTrap aop := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial

/-- The straight-line immediate forms this file adds to `X64SliceSim.Covered`: `neg` and the
    three shifts, on guest `r0..r9`. -/
inductive CoveredImm (ir : PackedIrProg) (env : SliceEnv) : IrOpView → Prop where
  | neg64 (d : Fin 10) (imm : Int32) : CoveredImm ir env (.alu64Imm .neg d.val.toUInt8 imm)
  | shift64 (aop : AluOp) (sop : X64ShiftOp) (f : UInt64 → UInt64 → UInt64) (d : Fin 10)
      (imm : Int32) : immShiftForm aop sop f → CoveredImm ir env (.alu64Imm aop d.val.toUInt8 imm)

def coveredImm : Frag := fun ir env _ op => CoveredImm ir env op

/-- **The added immediate forms at the bytes `emitX64Op` emits for them**, for any block
    debit, consumed-debit count, slow-window mode and redirect. -/
theorem sim_emitX64Op_coveredImm (a : X64Arch) (base : Addr) (b cb : CodeBuf)
    (offs : Array UInt32) (tid : UInt32) (env : SliceEnv) (tk : EmitTasks) (paid : Int) (cuB : Nat)
    (slow : Bool) (redirect : Option (UInt32 × Bool)) (n : Int) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (ms : X64Arch.MachineState)
    (hfrag : CoveredImm ir env (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
      env.win0Spilled env.win1Spilled slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB
        env.win0Spilled env.win1Spilled slow redirect).cb.bytes.size) := by
  generalize hop : ir.getSlot st.vm.pc = op at hfrag ext ⊢
  cases hfrag with
  | neg64 d imm =>
    rw [emitX64Op_alu64Imm (aop := .neg) trivial] at ext ⊢
    dsimp only at ext ⊢
    rw [alu64ImmToBuf_neg] at ext ⊢
    exact sim_alu64Imm_neg a base hcu hpc hcold hop hrel hw wf ext hat
  | shift64 aop sop f d imm hform =>
    rw [emitX64Op_alu64Imm (immShift_noTrap hform)] at ext ⊢
    dsimp only at ext ⊢
    rw [alu64ImmToBuf_shift ir.version b hform d imm] at ext ⊢
    by_cases hz : (imm.toUInt32.toUInt8 &&& 63) == 0
    · rw [ite_eq_left hz] at ext ⊢
      exact sim_alu64Imm_shift_zero a base hform (beq_iff_eq.mp hz) hcu hpc hcold hop hrel hat
    · rw [ite_eq_right hz] at ext ⊢
      exact sim_alu64Imm_shift a base hform hcu hpc hcold hop hrel hw wf ext hat

theorem sliceOp_coveredImm {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat}
    {tk : EmitTasks} {b : CodeBuf} (hend : pc < env.endPc)
    (hc : CoveredImm ir env (ir.getSlot pc)) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (ir.getSlot pc) env.paid cuCur env.win0Spilled
        env.win1Spilled env.forceSlowWin none := by
  generalize hop : ir.getSlot pc = op at hc ⊢
  cases hc with
  | neg64 d imm =>
    rw [sliceOp_alu64Imm (aop := .neg) hend trivial hop, emitX64Op_alu64Imm (aop := .neg) trivial]
  | shift64 aop sop f d imm hform =>
    rw [sliceOp_alu64Imm hend (immShift_noTrap hform) hop,
      emitX64Op_alu64Imm (immShift_noTrap hform)]

theorem slotSim_coveredImm (a : X64Arch) (base : Addr) :
    SlotSim a (Quiet a.profile.feat) base coveredImm := by
  intro b cb offs tid env tk cuCur n ir sys st ms hfrag hcu hpc hend hcold hrel hw wf ext hat
  rw [sliceOp_coveredImm hend hfrag] at ext ⊢
  exact sim_emitX64Op_coveredImm a base b cb offs tid env tk env.paid cuCur
    env.forceSlowWin none n ir sys st ms hfrag hcu hpc hcold hrel hw wf ext hat

/-- The one-unit straight-line fragment: `X64SliceSim.Covered` and `CoveredImm`. -/
def straightLine : Frag := fun ir env pc op => covered ir env pc op ∨ coveredImm ir env pc op

/-- **Every slot of the straight-line fragment is simulated** at the bytes
    `emitX64SliceBody` emits for it. -/
theorem slotSim_straightLine (a : X64Arch) (base : Addr) :
    SlotSim a (Quiet a.profile.feat) base straightLine :=
  (slotSim_covered a base).union (slotSim_coveredImm a base)

#trjitt_verify_axioms x64Spec_write1
#trjitt_verify_axioms sim_alu64Imm_neg
#trjitt_verify_axioms immShift_count
#trjitt_verify_axioms sim_alu64Imm_shift
#trjitt_verify_axioms sim_alu64Imm_shift_zero
#trjitt_verify_axioms x64Spec_flags1
#trjitt_verify_axioms sext32_low
#trjitt_verify_axioms cmp32_cond
#trjitt_verify_axioms test32_set_cond
#trjitt_verify_axioms test32_self_cond
#trjitt_verify_axioms x64Spec_emitX64Cmp32Imm_fin10
#trjitt_verify_axioms x64Spec_emitX64Cmp32Reg_fin10
#trjitt_verify_axioms guest_jcc
#trjitt_verify_axioms jccOp_pure
#trjitt_verify_axioms jccOp_spec
#trjitt_verify_axioms sim_cmpJcc
#trjitt_verify_axioms sim_jcc_site
#trjitt_verify_axioms emitX64Op_jcc_redirect
#trjitt_verify_axioms emitX64Op_jcc_none
#trjitt_verify_axioms sliceOp_jcc
#trjitt_verify_axioms sim_emitX64Op_jcc_redirect
#trjitt_verify_axioms SlotStep.toSpan
#trjitt_verify_axioms trace_span_exit
#trjitt_verify_axioms stepMacroCond_funded
#trjitt_verify_axioms sliceOp_nop
#trjitt_verify_axioms sim_nop
#trjitt_verify_axioms sim_spanWrite
#trjitt_verify_axioms stepMacroFixed_funded
#trjitt_verify_axioms guest_macroFixed
#trjitt_verify_axioms emitX64Op_macroFixed
#trjitt_verify_axioms sim_emitX64Op_macroFixed
#trjitt_verify_axioms sim_emitX64Op_leaImm64
#trjitt_verify_axioms guest_fused
#trjitt_verify_axioms sim_emitX64Op_coveredImm
#trjitt_verify_axioms sliceOp_coveredImm
#trjitt_verify_axioms slotSim_coveredImm
#trjitt_verify_axioms slotSim_straightLine

end Trjitt.Backend.X64OpSim
