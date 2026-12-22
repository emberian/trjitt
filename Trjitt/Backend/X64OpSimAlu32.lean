import Trjitt.Backend.X64OpSimMacro
import Trjitt.Backend.X64OpSimTrap

/-!
# 32-bit ALU slots and the remaining 64-bit immediate forms of the x86-64 backend

`RegInsn` is one instruction of a straight-line register computation: its bytes, its effect on
the general registers, the registers it may write and the step theorem that says so.
`RegInsn.exec` runs a list of them, `x64Spec_regSeq` turns the run into a host spec that writes
one guest register, and `sim_regSeq` into a slot step, with the window reload the emitter
appends when the sequence clobbers a spilled window register.

`alu32ImmSeq` and `alu32RegSeq` are the instructions `emitX64Alu32Imm` and `emitX64Alu32Reg`
append for the operations `evalAlu32` accepts without a trap edge (`emits_alu32Imm`,
`emits_alu32Reg`), and `alu32ImmSeq_val`, `alu32RegSeq_val` say they compute `evalAlu32`,
including the zero- or sign-extension each sBPF version asks for.
-/

namespace Trjitt.Backend.X64OpSimAlu32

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
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap (emitX64Op_alu64Imm_trap TrapStep jmpFixed_final
  faultStubEntry_of_stateAt guest_alu64Imm_trap)
open Trjitt.Emit.ConstDiv
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm ContPath
  cu_pos_of_funded cu_pred_toInt)

/-! ## Straight-line register sequences -/

theorem regBit_self_ne_zero :
    ∀ a : ZellicX86.Reg, ((FrameSpec.regBit a.val &&& FrameSpec.regBit a.val) == 0) = false := by
  decide

theorem regBit_disj_ne {a r : ZellicX86.Reg}
    (h : ((FrameSpec.regBit a.val &&& FrameSpec.regBit r.val) == 0) = true) : a ≠ r := by
  intro hne
  rw [hne, regBit_self_ne_zero] at h
  cases h

/-- The state a host that has not moved stands in. -/
theorem stateAt_refl (s : State) (htf : s.cpu.rflags.tf = false) :
    StateAt s s (s.cpu.rip.add 0) s.cpu.gpr := by
  constructor <;> first | rfl | exact htf | exact (addr_add_zero _).symm

/-- One instruction of a straight-line register computation: its bytes, what it does to the
    general registers, the registers it may write, what it needs of them, and its step. -/
structure RegInsn (prof : Profile) where
  bs : List Byte
  upd : Gprs → Gprs
  mask : UInt32
  pre : Gprs → Prop
  frame : ∀ (g : Gprs) (r : ZellicX86.Reg),
    ((mask &&& FrameSpec.regBit r.val) == 0) = true → (upd g).get r = g.get r
  step : ∀ s : State, s.cpu.rflags.tf = false → pre s.cpu.gpr →
    BytesAt prof.feat s s.cpu.rip bs →
    ExecSteps prof 1 s (fun s' => StateAt s s' (s.cpu.rip.add bs.length) (upd s.cpu.gpr))

namespace RegInsn

variable {prof : Profile}

/-- The bytes of a sequence. -/
def bytes : List (RegInsn prof) → List Byte
  | [] => []
  | i :: is => i.bs ++ bytes is

/-- The general registers after a sequence. -/
def run : List (RegInsn prof) → Gprs → Gprs
  | [], g => g
  | i :: is, g => run is (i.upd g)

/-- Every instruction of the sequence finds what it needs. -/
def Pre : List (RegInsn prof) → Gprs → Prop
  | [], _ => True
  | i :: is, g => i.pre g ∧ Pre is (i.upd g)

/-- Every instruction of the sequence writes inside the register mask `m`. -/
def Within (m : UInt32) : List (RegInsn prof) → Prop
  | [] => True
  | i :: is => ((i.mask &&& m) == i.mask) = true ∧ Within m is

theorem bytes_append : ∀ (is js : List (RegInsn prof)), bytes (is ++ js) = bytes is ++ bytes js
  | [], _ => rfl
  | i :: is, js => by
    show i.bs ++ bytes (is ++ js) = (i.bs ++ bytes is) ++ bytes js
    rw [bytes_append is js, List.append_assoc]

theorem run_append : ∀ (is js : List (RegInsn prof)) (g : Gprs),
    run (is ++ js) g = run js (run is g)
  | [], _, _ => rfl
  | i :: is, js, g => run_append is js (i.upd g)

theorem within_append {m : UInt32} : ∀ (is js : List (RegInsn prof)),
    Within m is → Within m js → Within m (is ++ js)
  | [], _, _, h => h
  | _ :: is, js, h1, h2 => ⟨h1.1, within_append is js h1.2 h2⟩

theorem pre_append : ∀ (is js : List (RegInsn prof)) (g : Gprs),
    Pre is g → Pre js (run is g) → Pre (is ++ js) g
  | [], _, _, _, h => h
  | i :: is, js, g, h1, h2 => ⟨h1.1, pre_append is js (i.upd g) h1.2 h2⟩

theorem run_frame {m : UInt32} : ∀ (is : List (RegInsn prof)), Within m is →
    ∀ (g : Gprs) (r : ZellicX86.Reg), ((m &&& FrameSpec.regBit r.val) == 0) = true →
      (run is g).get r = g.get r
  | [], _, _, _, _ => rfl
  | i :: is, hw, g, r, h => by
    show (run is (i.upd g)).get r = g.get r
    rw [run_frame is hw.2 (i.upd g) r h]
    exact i.frame g r (u32_and_subset_zero hw.1 h)

/-- **A sequence runs.** One host step per instruction, landing past its bytes with the
    registers `run` computes; memory, protection keys and `TF` are as before. -/
theorem exec : ∀ (is : List (RegInsn prof)) (s : State), s.cpu.rflags.tf = false →
    Pre is s.cpu.gpr → BytesAt prof.feat s s.cpu.rip (bytes is) →
    ExecSteps prof is.length s (fun s' =>
      StateAt s s' (s.cpu.rip.add (bytes is).length) (run is s.cpu.gpr))
  | [], s, htf, _, _ => ExecSteps.zero (stateAt_refl s htf)
  | i :: is, s, htf, hpre, hb => by
    have hb' : BytesAt prof.feat s s.cpu.rip (i.bs ++ bytes is) := hb
    have h := ExecSteps.trans (n1 := 1) (n2 := is.length) (i.step s htf hpre.1 hb'.append_left)
      (Q := fun s' => StateAt s s' (s.cpu.rip.add (bytes (i :: is)).length)
        (run (i :: is) s.cpu.gpr))
      (fun s1 hst1 => by
        have hb2 : BytesAt prof.feat s1 s1.cpu.rip (bytes is) := by
          rw [hst1.rip_eq]
          exact hst1.bytesAt hb'.append_right
        have hpre' : Pre is s1.cpu.gpr := by
          rw [hst1.gprs_eq]
          exact hpre.2
        refine (exec is s1 hst1.tf_false hpre' hb2).mono (fun s2 hst2 => ?_)
        have ht := hst1.trans hst2
        have e1 : s1.cpu.rip.add (bytes is).length =
            s.cpu.rip.add (bytes (i :: is)).length := by
          rw [hst1.rip_eq, addr_add_add]
          show _ = s.cpu.rip.add (i.bs ++ bytes is).length
          rw [List.length_append]
        have e2 : run is s1.cpu.gpr = run (i :: is) s.cpu.gpr := by
          rw [hst1.gprs_eq]
          rfl
        rw [← e1, ← e2]
        exact ht)
    show ExecSteps prof (is.length + 1) s _
    rw [Nat.add_comm is.length 1]
    exact h

/-- An instruction that writes one register with a value computed from the registers. -/
def set1 (bs : List Byte) (dst : X64Reg) (val : Gprs → BitVec 64)
    (step : ∀ s : State, s.cpu.rflags.tf = false → BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof 1 s (fun s' =>
        StateAt s s' (s.cpu.rip.add bs.length) (s.cpu.gpr.set dst (val s.cpu.gpr)))) :
    RegInsn prof where
  bs := bs
  upd := fun g => g.set dst (val g)
  mask := FrameSpec.regBit dst.val
  pre := fun _ => True
  frame := fun g _ h => gprs_get_set_ne g (regBit_disj_ne h) (val g)
  step := fun s htf _ hb => step s htf hb

/-- An instruction that writes two registers, under a condition on the registers. -/
def set2 (bs : List Byte) (r1 r2 : X64Reg) (v1 v2 : Gprs → BitVec 64) (pre : Gprs → Prop)
    (step : ∀ s : State, s.cpu.rflags.tf = false → pre s.cpu.gpr →
      BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof 1 s (fun s' =>
        StateAt s s' (s.cpu.rip.add bs.length)
          ((s.cpu.gpr.set r1 (v1 s.cpu.gpr)).set r2 (v2 s.cpu.gpr)))) :
    RegInsn prof where
  bs := bs
  upd := fun g => (g.set r1 (v1 g)).set r2 (v2 g)
  mask := FrameSpec.regBit r1.val ||| FrameSpec.regBit r2.val
  pre := pre
  frame := fun g r h => by
    rw [gprs_get_set_ne _ (regBit_disj_ne (u32_and_or_eq_zero_right h)),
      gprs_get_set_ne _ (regBit_disj_ne (u32_and_or_eq_zero_left h))]
  step := step

end RegInsn

/-- The cursor `b'` is `b` followed by the bytes of the instructions `is`, with no fixup
    recorded. -/
def Emits {prof : Profile} (b b' : CodeBuf) (is : List (RegInsn prof)) : Prop :=
  b'.bytes = CodeBuf.pushBytes b.bytes ((RegInsn.bytes is).map byteToU8) ∧ b'.fixups = b.fixups

theorem Emits.nil {prof : Profile} (b : CodeBuf) : Emits (prof := prof) b b [] := ⟨rfl, rfl⟩

theorem Emits.one {prof : Profile} {b b' : CodeBuf} (i : RegInsn prof)
    (hb : b'.bytes = CodeBuf.pushBytes b.bytes (i.bs.map byteToU8))
    (hf : b'.fixups = b.fixups) : Emits b b' [i] := by
  refine ⟨?_, hf⟩
  rw [hb]
  show _ = CodeBuf.pushBytes b.bytes ((i.bs ++ []).map byteToU8)
  rw [List.append_nil]

theorem Emits.append {prof : Profile} {b b1 b' : CodeBuf} {is js : List (RegInsn prof)}
    (h1 : Emits b b1 is) (h2 : Emits b1 b' js) : Emits b b' (is ++ js) := by
  refine ⟨?_, h2.2.trans h1.2⟩
  rw [h2.1, h1.1, RegInsn.bytes_append, List.map_append, CodeBuf.pushBytes_append]

theorem Emits.cons {prof : Profile} {b b1 b' : CodeBuf} {i : RegInsn prof}
    {is : List (RegInsn prof)} (h1 : Emits b b1 [i]) (h2 : Emits b1 b' is) :
    Emits b b' (i :: is) :=
  h1.append h2

theorem Emits.size {prof : Profile} {b b' : CodeBuf} {is : List (RegInsn prof)}
    (h : Emits b b' is) : b.bytes.size ≤ b'.bytes.size := by
  rw [h.1, CodeBuf.pushBytes_size]
  omega

/-- The register footprint of every sequence here: the destination, `rax`, `rcx`, `rdx` and
    the flags. -/
def stdMask (d : Fin 10) : UInt32 :=
  FrameSpec.regBit (hostReg d).val |||
    (FrameSpec.regBit 0 ||| FrameSpec.regBit 1 ||| FrameSpec.regBit 2 ||| flagsBit)

theorem std_dst (d : Fin 10) :
    ((FrameSpec.regBit (hostReg d).val &&& stdMask d) == FrameSpec.regBit (hostReg d).val) =
      true := by
  revert d; decide

theorem std_rax (d : Fin 10) :
    ((FrameSpec.regBit rax.val &&& stdMask d) == FrameSpec.regBit rax.val) = true := by
  revert d; decide

theorem std_rcx (d : Fin 10) :
    ((FrameSpec.regBit rcx.val &&& stdMask d) == FrameSpec.regBit rcx.val) = true := by
  revert d; decide

theorem std_rdx (d : Fin 10) :
    ((FrameSpec.regBit rdx.val &&& stdMask d) == FrameSpec.regBit rdx.val) = true := by
  revert d; decide

theorem std_rax_rdx (d : Fin 10) :
    (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& stdMask d) ==
      (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true := by
  revert d; decide

theorem std_hot (d : Fin 10) : ((stdMask d &&& hotMask) == stdMask d) = true := by
  revert d; decide

theorem std_cu (d : Fin 10) : ((stdMask d &&& FrameSpec.regBit x64Cu.val) == 0) = true := by
  revert d; decide

theorem std_fl (d : Fin 10) : ((stdMask d &&& flagsBit) == 0) = false := by
  revert d; decide

theorem std_other (d : Fin 10) :
    ∀ j : Fin 10, j ≠ d → ((stdMask d &&& FrameSpec.regBit (hostReg j).val) == 0) = true :=
  hostReg_mask_disj_other d _ (by decide)

/-- **Host spec of a register sequence that computes one guest register.** The sequence
    `is` sits at `off`; it writes inside `stdMask d`, and on every state related to `vm` its
    instructions find what they need and leave `res` in `hostReg d`. -/
theorem x64Spec_regSeq (prof : Profile) (zones : ZoneMap) (b b' : CodeBuf) (buf : ByteArray)
    (base : Addr) (off : Nat) (vm : VmState) (d : Fin 10) (is : List (RegInsn prof))
    (res : UInt64) (hemit : Emits b b' is) (hwithin : RegInsn.Within (stdMask d) is)
    (hpre : ∀ s, X64SimRel vm s → RegInsn.Pre is s.cpu.gpr)
    (hval : ∀ s, X64SimRel vm s → (RegInsn.run is s.cpu.gpr).get (hostReg d) = res.toBitVec)
    (hem : EmittedAt b b' buf off) :
    X64StepSpec prof zones is.length (stdMask d) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧
        X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + (b'.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg d.val.toUInt8 res) s' ∧
        s'.cpu.gpr = RegInsn.run is s.cpu.gpr) := by
  obtain ⟨hsl, hsz⟩ := hem.to_sliceAt hemit.1
  refine ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩
  have hb : BytesAt prof.feat s s.cpu.rip (RegInsn.bytes is) := by
    rw [hrip]
    exact bytesAt_of_sliceAt_x64 hload hsl
  refine (RegInsn.exec is s htf (hpre s hrel) hb).mono (fun s' hst => ?_)
  have hfr : X64Frame prof.feat zones (stdMask d) 0 s s' :=
    x64Frame_of_stateAt_mask hst (fun r h => RegInsn.run_frame is hwithin s.cpu.gpr r h)
      (std_fl d)
  refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload,
    x64SimRel_update_of_frame hrel hfr (std_other d) (by rw [hst.gprs_eq]; exact hval s hrel),
    hst.gprs_eq⟩
  rw [hst.rip_eq, hrip, addr_add_add, hsz]

theorem succ_wrote (st : PackedIrState) (d : Fin 10) (v : UInt64) (next : Nat) :
    SpanSucc st (wrote st d.val.toUInt8 v next) 1 (st.vm.setReg d.val.toUInt8 v) :=
  ⟨rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, rfl, rfl,
    vmState_getReg_setReg_ne _ d.val.toUInt8 10 v (fun h => fin10_ne10 d (by rw [← h]; rfl))⟩

/-- **A slot whose bytes are a register sequence.** The guest step writes `d`; the host runs
    the sequence and then, when `reload`, the window reload `movq win, xmm` the emitter
    appends. -/
theorem sim_regSeq (a : X64Arch) (base : Addr) {b b1 cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {v : UInt64} {reload : Bool}
    {win : X64Reg} {xu : UInt8} (is : List (RegInsn a.profile))
    (hx : xu.toNat < 16) (hwin : win = x64Win0 ∨ win = x64Win1)
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hemit : Emits b b1 is) (hwithin : RegInsn.Within (stdMask d) is)
    (hpre : ∀ s, X64SimRel st.vm s → RegInsn.Pre is s.cpu.gpr)
    (hval : ∀ s, X64SimRel st.vm s →
      (RegInsn.run is s.cpu.gpr).get (hostReg d) = v.toBitVec)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (if reload then emitMovqGprFromXmm b1 win xu else b1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietReload a.profile.feat win ⟨xu.toNat, hx⟩ reload) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n next
      (x64RemapOff cb offs (if reload then emitMovqGprFromXmm b1 win xu else b1).bytes.size) :=
  SpanStep.toSlot
    (sim_spanFixed a base (zones := defaultZoneMap) hx hwin hrel (Or.inl ⟨guest, rfl⟩)
      (succ_wrote st d v next) (std_hot d) (std_cu d) hw wf ⟨hemit.2, hemit.size⟩ ext hat
      (fun hem => ⟨is.length,
        (x64Spec_regSeq a.profile defaultZoneMap b b1 _ base _ st.vm d is v hemit hwithin hpre
          hval hem).conseq (fun _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)⟩))

/-- `sim_regSeq` for a sequence the emitter follows with no reload. -/
theorem sim_regSeq_quiet (a : X64Arch) (base : Addr) {b b1 cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {n next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {v : UInt64}
    (is : List (RegInsn a.profile))
    (hrel : X64Boundary ms.1 st (n + 1))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hemit : Emits b b1 is) (hwithin : RegInsn.Within (stdMask d) is)
    (hpre : ∀ s, X64SimRel st.vm s → RegInsn.Pre is s.cpu.gpr)
    (hval : ∀ s, X64SimRel st.vm s →
      (RegInsn.run is s.cpu.gpr).get (hostReg d) = v.toBitVec)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext b1 cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      next (x64RemapOff cb offs b1.bytes.size) :=
  SlotStep.weaken (fun _ _ _ _ h => h.1)
    (sim_regSeq a base (reload := false) (win := x64Win0) (xu := 5) is (by decide)
      (Or.inl rfl) hrel guest hemit hwithin hpre hval hw wf ext hat)

/-! ## The instructions -/

section Insns

variable (prof : Profile)

def iMov64rr (dst src : X64Reg) : RegInsn prof :=
  .set1 (mov64rr dst src) dst (fun g => g.get src)
    (fun s htf hb => step_mov64rr prof s dst src htf hb)

def iMov32rr (dst src : X64Reg) : RegInsn prof :=
  .set1 (mov32rr dst src) dst (fun g => ((g.get src).setWidth 32).setWidth 64)
    (fun s htf hb => step_mov32rr prof s dst src htf hb)

def iMov32ri (dst : X64Reg) (imm : UInt32) : RegInsn prof :=
  .set1 (mov32ri dst imm) dst (fun _ => imm.toBitVec.setWidth 64)
    (fun s htf hb => step_mov32ri prof s dst imm htf hb)

def iMovsxd (dst src : X64Reg) : RegInsn prof :=
  .set1 (movsxd dst src) dst (fun g => ((g.get src).setWidth 32).signExtend 64)
    (fun s htf hb => step_movsxd prof s dst src htf hb)

def iAlu32rr (op : X64AluOp) (hop : op ≠ .cmp) (dst src : X64Reg) : RegInsn prof :=
  .set1 (alu32rr op dst src) dst
    (fun g => (evalX64Alu op ((g.get dst).setWidth 32) ((g.get src).setWidth 32)).setWidth 64)
    (fun s htf hb => step_alu32rr prof s op hop dst src htf hb)

def iAlu32ri (op : X64AluOp) (hop : op ≠ .cmp) (dst : X64Reg) (imm : Int32) : RegInsn prof :=
  .set1 (alu32ri32 op dst imm) dst
    (fun g => (evalX64Alu op ((g.get dst).setWidth 32) imm.toBitVec).setWidth 64)
    (fun s htf hb => step_alu32ri32 prof s op hop dst imm htf hb)

def iNeg32 (dst : X64Reg) : RegInsn prof :=
  .set1 (neg32 dst) dst (fun g => (0 - (g.get dst).setWidth 32).setWidth 64)
    (fun s htf hb => step_neg32 prof s dst htf hb)

def iImul32rr (dst src : X64Reg) : RegInsn prof :=
  .set1 (imul32rr dst src) dst
    (fun g => ((g.get dst).setWidth 32 * (g.get src).setWidth 32).setWidth 64)
    (fun s htf hb => step_imul32rr prof s dst src htf hb)

def iImul32rri (dst src : X64Reg) (imm : Int32) : RegInsn prof :=
  .set1 (imul32rri32 dst src imm) dst
    (fun g => ((g.get src).setWidth 32 * imm.toBitVec).setWidth 64)
    (fun s htf hb => step_imul32rri32 prof s dst src imm htf hb)

def iShift32imm (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : RegInsn prof :=
  .set1 (shift32imm op dst imm) dst
    (fun g => (evalX64Shift op ((g.get dst).setWidth 32) (imm.toNat % 32)).setWidth 64)
    (fun s htf hb => step_shift32imm prof s op dst imm htf hb)

def iShift32cl (op : X64ShiftOp) (dst : X64Reg) : RegInsn prof :=
  .set1 (shift32cl op dst) dst
    (fun g => (evalX64Shift op ((g.get dst).setWidth 32)
      (((g.get rcx).setWidth 8).toNat % 32)).setWidth 64)
    (fun s htf hb => step_shift32cl prof s op dst htf hb)

end Insns

theorem bytes_neg32 (b : CodeBuf) (dst : X64Reg) :
    (emitNeg32 b dst).bytes = CodeBuf.pushBytes b.bytes ((neg32 dst).map byteToU8) := by
  simp only [emitNeg32, neg32, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

theorem bytes_shift32cl (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) :
    (emitShift32cl b op dst).bytes =
      CodeBuf.pushBytes b.bytes ((shift32cl op dst).map byteToU8) := by
  simp only [emitShift32cl, shift32cl, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

theorem bytes_imul32rr (b : CodeBuf) (dst src : X64Reg) :
    (emitImul32rr b dst src).bytes =
      CodeBuf.pushBytes b.bytes ((imul32rr dst src).map byteToU8) := by
  simp only [emitImul32rr, imul32rr, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

section EmitsInsns

variable (prof : Profile) (b : CodeBuf)

theorem emits_mov64rr (dst src : X64Reg) :
    Emits b (emitMov64rr b dst src) [iMov64rr prof dst src] :=
  .one _ (emitMov64rr_bytes b dst src) rfl

theorem emits_mov32rr (dst src : X64Reg) :
    Emits b (emitMov32rr b dst src) [iMov32rr prof dst src] :=
  .one _ (emitMov32rr_bytes b dst src) rfl

theorem emits_mov32ri (dst : X64Reg) (imm : UInt32) :
    Emits b (emitMov32ri b dst imm) [iMov32ri prof dst imm] :=
  .one _ (emitMov32ri_bytes b dst imm) rfl

theorem emits_movsxd (dst src : X64Reg) :
    Emits b (emitMovsxd b dst src) [iMovsxd prof dst src] :=
  .one _ (emitMovsxd_bytes b dst src) rfl

theorem emits_alu32rr (op : X64AluOp) (hop : op ≠ .cmp) (dst src : X64Reg) :
    Emits b (emitAlu32rr b op dst src) [iAlu32rr prof op hop dst src] :=
  .one _ (emitAlu32rr_bytes b op dst src) rfl

theorem emits_alu32ri (op : X64AluOp) (hop : op ≠ .cmp) (dst : X64Reg) (imm : Int32) :
    Emits b (emitAlu32ri32 b op dst imm) [iAlu32ri prof op hop dst imm] :=
  .one _ (emitAlu32ri32_bytes b op dst imm) (by unfold emitAlu32ri32; x64_fix)

theorem emits_neg32 (dst : X64Reg) : Emits b (emitNeg32 b dst) [iNeg32 prof dst] :=
  .one _ (bytes_neg32 b dst) rfl

theorem emits_imul32rr (dst src : X64Reg) :
    Emits b (emitImul32rr b dst src) [iImul32rr prof dst src] :=
  .one _ (bytes_imul32rr b dst src) rfl

theorem emits_imul32rri (dst src : X64Reg) (imm : Int32) :
    Emits b (emitImul32rri32 b dst src imm) [iImul32rri prof dst src imm] :=
  .one _ (emitImul32rri32_bytes b dst src imm) (by unfold emitImul32rri32; x64_fix)

theorem emits_shift32imm (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    Emits b (emitShift32imm b op dst imm) [iShift32imm prof op dst imm] :=
  .one _ (emitShift32imm_bytes b op dst imm) rfl

theorem emits_shift32cl (op : X64ShiftOp) (dst : X64Reg) :
    Emits b (emitShift32cl b op dst) [iShift32cl prof op dst] :=
  .one _ (bytes_shift32cl b op dst) rfl

end EmitsInsns

/-! ## `evalAlu32`, constructor by constructor -/

/-- The extension `evalAlu32` applies to the 32-bit result of `add`, `sub` and (before PQR)
    `mul`: zero-extension when the version has explicit sign extension, sign-extension
    otherwise. -/
def extRes32 (ver : Version) (r : UInt32) : UInt64 :=
  if ver.explicitSignExt then r.toUInt64 else sext32To64 (Int32.ofUInt32 r)

theorem eval32_add (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .add isImm x y = some (extRes32 ver (x.toUInt32 + y.toUInt32)) := rfl

theorem eval32_sub (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .sub isImm x y =
      some (extRes32 ver (if isImm && ver.swapSubImm then y.toUInt32 - x.toUInt32
        else x.toUInt32 - y.toUInt32)) := rfl

theorem eval32_mul (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .mul isImm x y =
      (if ver.enablePqr then some ((x.toUInt32 * y.toUInt32).toUInt64)
       else some (extRes32 ver (x.toUInt32 * y.toUInt32))) := rfl

theorem eval32_or (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .or isImm x y = some ((x.toUInt32 ||| y.toUInt32).toUInt64) := rfl

theorem eval32_and (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .and isImm x y = some ((x.toUInt32 &&& y.toUInt32).toUInt64) := rfl

theorem eval32_xor (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .xor isImm x y = some ((x.toUInt32 ^^^ y.toUInt32).toUInt64) := rfl

theorem eval32_lsh (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .lsh isImm x y = some ((x.toUInt32 <<< (y.toUInt32 &&& 31)).toUInt64) := rfl

theorem eval32_rsh (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .rsh isImm x y = some ((x.toUInt32 >>> (y.toUInt32 &&& 31)).toUInt64) := rfl

theorem eval32_arsh (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .arsh isImm x y = some (arsh32 x y) := rfl

theorem eval32_neg (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .neg isImm x y = some ((0 - x.toUInt32).toUInt64) := rfl

theorem eval32_mov (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .mov isImm x y =
      (if !isImm && ver.explicitSignExt then some (sext32To64 (Int32.ofUInt32 y.toUInt32))
       else some y.toUInt32.toUInt64) := rfl

theorem eval32_div (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .div isImm x y =
      (if y.toUInt32 == 0 then none else some ((x.toUInt32 / y.toUInt32).toUInt64)) := rfl

theorem eval32_mod (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .mod isImm x y =
      (if y.toUInt32 == 0 then none else some ((x.toUInt32 % y.toUInt32).toUInt64)) := rfl

theorem eval32_sdiv (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .sdiv isImm x y =
      (sdiv32Checked x.toUInt32 y.toUInt32).map UInt32.toUInt64 := rfl

theorem eval32_smod (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .smod isImm x y =
      (smod32Checked x.toUInt32 y.toUInt32).map UInt32.toUInt64 := rfl

/-- The 32-bit forms `evalAlu32` rejects for every operand. -/
theorem eval32_rejected (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu32 ver .uhmul isImm x y = none ∧ evalAlu32 ver .shmul isImm x y = none ∧
      evalAlu32 ver .hor64 isImm x y = none :=
  ⟨rfl, rfl, rfl⟩

/-- The 32-bit operations `evalAlu32` accepts for every operand. -/
def Alu32Pure : AluOp → Prop
  | .add | .sub | .mul | .or | .and | .xor | .lsh | .rsh | .arsh | .neg | .mov => True
  | _ => False

theorem alu32Pure_noTrap {op : AluOp} (h : Alu32Pure op) : NoTrap op := by
  cases op <;> first | exact h.elim | trivial

theorem alu32Pure_some (ver : Version) {op : AluOp} (h : Alu32Pure op) (isImm : Bool)
    (x y : UInt64) : ∃ v, evalAlu32 ver op isImm x y = some v := by
  cases op <;> first
    | exact h.elim
    | exact ⟨_, rfl⟩
    | (rw [eval32_mul]; split <;> exact ⟨_, rfl⟩)
    | (rw [eval32_mov]; split <;> exact ⟨_, rfl⟩)

/-! ## Bit-vector facts -/

theorem bv32_rt (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := v.isLt
  omega

theorem u32_zero_bv : (0 : UInt32).toBitVec = 0#32 := rfl

/-- The count of an immediate 32-bit shift: the emitter's `imm8 &&& 31` is the guest's count. -/
theorem immShift32_count (imm : Int32) :
    (imm.toUInt32.toUInt8 &&& 31).toNat % 32 =
      ((sext32To64 imm).toBitVec.setWidth 8).toNat % 32 := by
  rw [← uint32_and31_eq_cl_mod32, sext32_and31_eq_u8_mod32]
  have h1 : (imm.toUInt32.toUInt8 &&& 31).toNat = imm.toUInt32.toUInt8.toNat % 32 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  rw [h1, Nat.mod_mod]

/-- After the extension tail, the destination holds `extRes32` of the 32-bit result. -/
theorem ext32_bv (ver : Version) (r : UInt32) :
    (extRes32 ver r).toBitVec =
      (if ver.explicitSignExt then r.toBitVec.setWidth 64 else r.toBitVec.signExtend 64) := by
  unfold extRes32
  split
  · exact uint32_toUInt64_toBitVec r
  · exact sext32_ofUInt32_toBitVec r

/-! ## The instructions of the 32-bit emitters -/

section Seqs

variable (prof : Profile)

/-- The extension tail: nothing when the version has explicit sign extension, `MOVSXD`
    otherwise. -/
def ext32Seq (ver : Version) (D : X64Reg) : List (RegInsn prof) :=
  if ver.explicitSignExt then [] else [iMovsxd prof D D]

/-- An immediate 32-bit shift: `MOV r32, r32` for a zero count, the shift otherwise. -/
def shift32ImmSeq (sop : X64ShiftOp) (D : X64Reg) (imm : Int32) : List (RegInsn prof) :=
  if (imm.toUInt32.toUInt8 &&& 31) == 0 then [iMov32rr prof D D]
  else [iShift32imm prof sop D (imm.toUInt32.toUInt8 &&& 31)]

/-- The instructions `emitX64Alu32Imm` appends for an operation of `Alu32Pure`. -/
def alu32ImmSeq (ver : Version) (op : AluOp) (D : X64Reg) (imm : Int32) : List (RegInsn prof) :=
  match op with
  | .add => iAlu32ri prof .add (by decide) D imm :: ext32Seq prof ver D
  | .sub =>
    (if ver.swapSubImm then
      (if imm == 0 then [iNeg32 prof D]
       else [iMov32ri prof rax imm.toUInt32, iAlu32rr prof .sub (by decide) rax D,
         iMov32rr prof D rax])
     else [iAlu32ri prof .sub (by decide) D imm]) ++ ext32Seq prof ver D
  | .mul => iImul32rri prof D D imm :: (if ver.enablePqr then [] else ext32Seq prof ver D)
  | .or => [iAlu32ri prof .or (by decide) D imm]
  | .and => [iAlu32ri prof .and (by decide) D imm]
  | .xor => [iAlu32ri prof .xor (by decide) D imm]
  | .mov => if imm == 0 then [iAlu32rr prof .xor (by decide) D D]
            else [iMov32ri prof D imm.toUInt32]
  | .neg => [iNeg32 prof D]
  | .lsh => shift32ImmSeq prof .shl D imm
  | .rsh => shift32ImmSeq prof .shr D imm
  | .arsh => shift32ImmSeq prof .sar D imm
  | _ => []

/-- The instructions `emitX64Alu32Reg` appends for an operation of `Alu32Pure`, before any
    window reload. -/
def alu32RegSeq (ver : Version) (op : AluOp) (D S : X64Reg) : List (RegInsn prof) :=
  match op with
  | .add => iAlu32rr prof .add (by decide) D S :: ext32Seq prof ver D
  | .sub => iAlu32rr prof .sub (by decide) D S :: ext32Seq prof ver D
  | .mul => iImul32rr prof D S :: (if ver.enablePqr then [] else ext32Seq prof ver D)
  | .or => [iAlu32rr prof .or (by decide) D S]
  | .and => [iAlu32rr prof .and (by decide) D S]
  | .xor => [iAlu32rr prof .xor (by decide) D S]
  | .mov => if ver.explicitSignExt then [iMovsxd prof D S] else [iMov32rr prof D S]
  | .neg => [iNeg32 prof D]
  | .lsh => [iMov64rr prof rcx S, iShift32cl prof .shl D]
  | .rsh => [iMov64rr prof rcx S, iShift32cl prof .shr D]
  | .arsh => [iMov64rr prof rcx S, iShift32cl prof .sar D]
  | _ => []

end Seqs

/-- Whether a register-register operation leaves `rcx` clobbered. -/
def isVarShift : AluOp → Bool
  | .lsh | .rsh | .arsh => true
  | _ => false

section SeqFacts

variable (prof : Profile)

theorem emits_ext32 (ver : Version) (b : CodeBuf) (D : X64Reg) :
    Emits b (if ver.explicitSignExt then b else emitMovsxd b D D) (ext32Seq prof ver D) := by
  unfold ext32Seq
  split
  · exact Emits.nil b
  · exact emits_movsxd prof b D D

theorem within_ext32 (ver : Version) (d : Fin 10) :
    RegInsn.Within (stdMask d) (ext32Seq prof ver (hostReg d)) := by
  unfold ext32Seq
  split
  · trivial
  · exact ⟨std_dst d, trivial⟩

theorem pre_ext32 (ver : Version) (D : X64Reg) (g : Gprs) :
    RegInsn.Pre (ext32Seq prof ver D) g := by
  unfold ext32Seq
  split
  · trivial
  · exact ⟨trivial, trivial⟩

/-- The extension tail turns a zero-extended 32-bit result into `extRes32` of it. -/
theorem ext32_run (ver : Version) (D : X64Reg) (g : Gprs) (r : UInt32)
    (hg : g.get D = r.toBitVec.setWidth 64) :
    (RegInsn.run (ext32Seq prof ver D) g).get D = (extRes32 ver r).toBitVec := by
  rw [ext32_bv]
  unfold ext32Seq
  split
  · exact hg
  · show ((g.set D (((g.get D).setWidth 32).signExtend 64)).get D) = _
    rw [gprs_get_set_self, hg, bv32_rt]

theorem emits_shift32Imm (b : CodeBuf) (sop : X64ShiftOp) (D : X64Reg) (imm : Int32) :
    Emits b (if (imm.toUInt32.toUInt8 &&& 31) == 0 then emitMov32rr b D D
      else emitShift32imm b sop D (imm.toUInt32.toUInt8 &&& 31))
      (shift32ImmSeq prof sop D imm) := by
  unfold shift32ImmSeq
  split
  · exact emits_mov32rr prof b D D
  · exact emits_shift32imm prof b sop D _

/-- An immediate 32-bit shift leaves the zero-extended shifted low half. -/
theorem shift32Imm_run (sop : X64ShiftOp) (D : X64Reg) (imm : Int32) (g : Gprs) :
    (RegInsn.run (shift32ImmSeq prof sop D imm) g).get D =
      (evalX64Shift sop ((g.get D).setWidth 32)
        (((sext32To64 imm).toBitVec.setWidth 8).toNat % 32)).setWidth 64 := by
  rw [← immShift32_count]
  unfold shift32ImmSeq
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    show ((g.set D (((g.get D).setWidth 32).setWidth 64)).get D) = _
    rw [gprs_get_set_self]
    exact congrArg (BitVec.setWidth 64) (evalX64Shift_zero sop _).symm
  · show ((g.set D ((evalX64Shift sop ((g.get D).setWidth 32)
      ((imm.toUInt32.toUInt8 &&& 31).toNat % 32)).setWidth 64)).get D) = _
    rw [gprs_get_set_self]

/-- **What `emitX64Alu32Imm` appends** for an operation of `Alu32Pure` on a guest register
    `r0..r9`: the instructions of `alu32ImmSeq`, no fixup, and no window register clobbered. -/
theorem emits_alu32Imm (ver : Version) (b : CodeBuf) {op : AluOp} (hok : Alu32Pure op)
    (d : Fin 10) (imm : Int32) :
    Emits b (emitX64Alu32Imm ver b op d.val.toUInt8 imm 0 0).1
      (alu32ImmSeq prof ver op (hostReg d) imm) ∧
    (emitX64Alu32Imm ver b op d.val.toUInt8 imm 0 0).2 = (false, false) := by
  cases op <;> first
    | exact hok.elim
    | skip
  case add =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨(emits_alu32ri prof b .add (by decide) (hostReg d) imm).cons
      (emits_ext32 prof ver _ (hostReg d)), trivial⟩
  case sub =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    refine ⟨Emits.append ?_ (emits_ext32 prof ver _ (hostReg d)), trivial⟩
    split
    · split
      · exact emits_neg32 prof b (hostReg d)
      · exact (emits_mov32ri prof b rax imm.toUInt32).cons
          ((emits_alu32rr prof _ .sub (by decide) rax (hostReg d)).cons
            (emits_mov32rr prof _ (hostReg d) rax))
    · exact emits_alu32ri prof b .sub (by decide) (hostReg d) imm
  case mul =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    refine ⟨(emits_imul32rri prof b (hostReg d) (hostReg d) imm).cons ?_, trivial⟩
    split
    · exact Emits.nil _
    · exact emits_ext32 prof ver _ (hostReg d)
  case or =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨emits_alu32ri prof b .or (by decide) (hostReg d) imm, trivial⟩
  case and =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨emits_alu32ri prof b .and (by decide) (hostReg d) imm, trivial⟩
  case xor =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨emits_alu32ri prof b .xor (by decide) (hostReg d) imm, trivial⟩
  case mov =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    split
    · exact ⟨emits_alu32rr prof b .xor (by decide) (hostReg d) (hostReg d), rfl⟩
    · exact ⟨emits_mov32ri prof b (hostReg d) imm.toUInt32, rfl⟩
  case neg =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨emits_neg32 prof b (hostReg d), trivial⟩
  case lsh =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨emits_shift32Imm prof b .shl (hostReg d) imm, trivial⟩
  case rsh =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨emits_shift32Imm prof b .shr (hostReg d) imm, trivial⟩
  case arsh =>
    simp only [emitX64Alu32Imm, fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, alu32ImmSeq]
    exact ⟨emits_shift32Imm prof b .sar (hostReg d) imm, trivial⟩

theorem within_alu32Imm (ver : Version) (op : AluOp) (d : Fin 10) (imm : Int32) :
    RegInsn.Within (stdMask d) (alu32ImmSeq prof ver op (hostReg d) imm) := by
  cases op <;> simp only [alu32ImmSeq, shift32ImmSeq] <;>
    first
      | trivial
      | exact ⟨std_dst d, trivial⟩
      | exact ⟨std_dst d, within_ext32 prof ver d⟩
      | (split <;> exact ⟨std_dst d, trivial⟩)
      | (refine ⟨std_dst d, ?_⟩; split <;> first | trivial | exact within_ext32 prof ver d)
      | (refine RegInsn.within_append _ _ ?_ (within_ext32 prof ver d)
         split
         · split
           · exact ⟨std_dst d, trivial⟩
           · exact ⟨std_rax d, std_rax d, std_dst d, trivial⟩
         · exact ⟨std_dst d, trivial⟩)

theorem pre_set1 {bs : List Byte} {dst : X64Reg} {val : Gprs → BitVec 64}
    {step : ∀ s : State, s.cpu.rflags.tf = false → BytesAt prof.feat s s.cpu.rip bs →
      ExecSteps prof 1 s (fun s' =>
        StateAt s s' (s.cpu.rip.add bs.length) (s.cpu.gpr.set dst (val s.cpu.gpr)))}
    (g : Gprs) : (RegInsn.set1 bs dst val step).pre g :=
  trivial

theorem pre_alu32Imm (ver : Version) (op : AluOp) (D : X64Reg) (imm : Int32) (g : Gprs) :
    RegInsn.Pre (alu32ImmSeq prof ver op D imm) g := by
  cases op <;> simp only [alu32ImmSeq, shift32ImmSeq] <;>
    first
      | trivial
      | exact ⟨trivial, trivial⟩
      | exact ⟨trivial, pre_ext32 prof ver _ _⟩
      | (split <;> exact ⟨trivial, trivial⟩)
      | (refine ⟨trivial, ?_⟩; split <;> first | trivial | exact pre_ext32 prof ver _ _)
      | (refine RegInsn.pre_append _ _ _ ?_ (pre_ext32 prof ver _ _)
         split
         · split
           · exact ⟨trivial, trivial⟩
           · exact ⟨trivial, trivial, trivial, trivial⟩
         · exact ⟨trivial, trivial⟩)

/-- **The instructions of `alu32ImmSeq` compute `evalAlu32`** on the destination register,
    with the extension the version asks for. -/
theorem alu32ImmSeq_val (ver : Version) {op : AluOp} (hok : Alu32Pure op) (d : Fin 10)
    (imm : Int32) (x v : UInt64)
    (hv : evalAlu32 ver op true x (sext32To64 imm) = some v) (g : Gprs)
    (hg : g.get (hostReg d) = x.toBitVec) :
    (RegInsn.run (alu32ImmSeq prof ver op (hostReg d) imm) g).get (hostReg d) = v.toBitVec := by
  have hx32 : (g.get (hostReg d)).setWidth 32 = x.toUInt32.toBitVec := by
    rw [hg, UInt64.toBitVec_toUInt32]
  have hi32 : imm.toBitVec = (sext32To64 imm).toUInt32.toBitVec := (sext32_low imm).symm
  cases op <;> first
    | exact hok.elim
    | skip
  case add =>
    rw [eval32_add] at hv
    cases hv
    refine ext32_run prof ver _ _ _ ?_
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 + imm.toBitVec).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hi32, ← UInt32.toBitVec_add]
  case sub =>
    rw [eval32_sub] at hv
    cases hv
    simp only [alu32ImmSeq]
    rw [RegInsn.run_append]
    refine ext32_run prof ver _ _ _ ?_
    simp only [Bool.true_and]
    split
    · split
      · rename_i h0
        have hz : (sext32To64 imm).toUInt32 = 0 := by
          apply UInt32.eq_of_toBitVec_eq
          rw [← hi32, beq_iff_eq.mp h0]
          rfl
        show ((g.set (hostReg d) ((0 - (g.get (hostReg d)).setWidth 32).setWidth 64)).get
          (hostReg d)) = _
        rw [gprs_get_set_self, hx32, hz, UInt32.toBitVec_sub, u32_zero_bv]
        rfl
      · show ((((g.set rax (imm.toUInt32.toBitVec.setWidth 64)).set rax
            ((((g.set rax (imm.toUInt32.toBitVec.setWidth 64)).get rax).setWidth 32 -
              ((g.set rax (imm.toUInt32.toBitVec.setWidth 64)).get (hostReg d)).setWidth
                32).setWidth 64)).set (hostReg d)
            (((((g.set rax (imm.toUInt32.toBitVec.setWidth 64)).set rax
              ((((g.set rax (imm.toUInt32.toBitVec.setWidth 64)).get rax).setWidth 32 -
                ((g.set rax (imm.toUInt32.toBitVec.setWidth 64)).get (hostReg d)).setWidth
                  32).setWidth 64)).get rax).setWidth 32).setWidth 64)).get (hostReg d)) = _
        rw [gprs_get_set_self, gprs_get_set_self, gprs_get_set_self,
          gprs_get_set_ne _ (hostReg_ne_rax d).symm, bv32_rt, bv32_rt, hx32,
          UInt32.toBitVec_sub, ← hi32]
        rfl
    · show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 - imm.toBitVec).setWidth 64)).get
        (hostReg d)) = _
      rw [gprs_get_set_self, hx32, hi32, ← UInt32.toBitVec_sub]
  case mul =>
    rw [eval32_mul] at hv
    have h1 : ((iImul32rri prof (hostReg d) (hostReg d) imm).upd g).get (hostReg d) =
        (x.toUInt32 * (sext32To64 imm).toUInt32).toBitVec.setWidth 64 := by
      show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 * imm.toBitVec).setWidth 64)).get
        (hostReg d)) = _
      rw [gprs_get_set_self, hx32, hi32, ← UInt32.toBitVec_mul]
    simp only [alu32ImmSeq, RegInsn.run]
    split at hv
    · cases hv
      rename_i hp
      simp only [hp, ↓reduceIte, RegInsn.run]
      rw [h1, uint32_toUInt64_toBitVec]
    · cases hv
      rename_i hp
      simp only [hp]
      exact ext32_run prof ver _ _ _ h1
  case or =>
    rw [eval32_or] at hv
    cases hv
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 ||| imm.toBitVec).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hi32, ← UInt32.toBitVec_or, uint32_toUInt64_toBitVec]
  case and =>
    rw [eval32_and] at hv
    cases hv
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 &&& imm.toBitVec).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hi32, ← UInt32.toBitVec_and, uint32_toUInt64_toBitVec]
  case xor =>
    rw [eval32_xor] at hv
    cases hv
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 ^^^ imm.toBitVec).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hi32, ← UInt32.toBitVec_xor, uint32_toUInt64_toBitVec]
  case mov =>
    rw [eval32_mov] at hv
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hv
    subst hv
    simp only [alu32ImmSeq]
    rw [uint32_toUInt64_toBitVec, ← hi32]
    split
    · rename_i h0
      rw [beq_iff_eq.mp h0]
      show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 ^^^
        (g.get (hostReg d)).setWidth 32).setWidth 64)).get (hostReg d)) = _
      rw [gprs_get_set_self, BitVec.xor_self]
      rfl
    · show ((g.set (hostReg d) (imm.toUInt32.toBitVec.setWidth 64)).get (hostReg d)) = _
      rw [gprs_get_set_self]
      rfl
  case neg =>
    rw [eval32_neg] at hv
    cases hv
    show ((g.set (hostReg d) ((0 - (g.get (hostReg d)).setWidth 32).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, hx32, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, u32_zero_bv]
    rfl
  case lsh =>
    rw [eval32_lsh] at hv
    cases hv
    simp only [alu32ImmSeq]
    rw [shift32Imm_run, hg, uint32_shl_and31_toBitVec]
    rfl
  case rsh =>
    rw [eval32_rsh] at hv
    cases hv
    simp only [alu32ImmSeq]
    rw [shift32Imm_run, hg, uint32_shr_and31_toBitVec]
    rfl
  case arsh =>
    rw [eval32_arsh] at hv
    cases hv
    simp only [alu32ImmSeq]
    rw [shift32Imm_run, hg, arsh32_toBitVec]
    rfl

/-- **What `emitX64Alu32Reg` appends** for an operation of `Alu32Pure` on guest registers
    `r0..r9`: the instructions of `alu32RegSeq`, no fixup, and `rcx` clobbered exactly by the
    variable shifts. -/
theorem emits_alu32Reg (ver : Version) (b : CodeBuf) {op : AluOp} (hok : Alu32Pure op)
    (d s : Fin 10) :
    Emits b (emitX64Alu32Reg ver b op d.val.toUInt8 s.val.toUInt8 0 0).1
      (alu32RegSeq prof ver op (hostReg d) (hostReg s)) ∧
    (emitX64Alu32Reg ver b op d.val.toUInt8 s.val.toUInt8 0 0).2 = (false, isVarShift op) := by
  cases op <;> first
    | exact hok.elim
    | skip
  case add =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨(emits_alu32rr prof b .add (by decide) (hostReg d) (hostReg s)).cons
      (emits_ext32 prof ver _ (hostReg d)), trivial⟩
  case sub =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨(emits_alu32rr prof b .sub (by decide) (hostReg d) (hostReg s)).cons
      (emits_ext32 prof ver _ (hostReg d)), trivial⟩
  case mul =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    refine ⟨(emits_imul32rr prof b (hostReg d) (hostReg s)).cons ?_, trivial⟩
    split
    · exact Emits.nil _
    · exact emits_ext32 prof ver _ (hostReg d)
  case or =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨emits_alu32rr prof b .or (by decide) (hostReg d) (hostReg s), trivial⟩
  case and =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨emits_alu32rr prof b .and (by decide) (hostReg d) (hostReg s), trivial⟩
  case xor =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨emits_alu32rr prof b .xor (by decide) (hostReg d) (hostReg s), trivial⟩
  case mov =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    split
    · exact ⟨emits_movsxd prof b (hostReg d) (hostReg s), rfl⟩
    · exact ⟨emits_mov32rr prof b (hostReg d) (hostReg s), rfl⟩
  case neg =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨emits_neg32 prof b (hostReg d), trivial⟩
  case lsh =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨(emits_mov64rr prof b rcx (hostReg s)).cons (emits_shift32cl prof _ .shl (hostReg d)),
      trivial⟩
  case rsh =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨(emits_mov64rr prof b rcx (hostReg s)).cons (emits_shift32cl prof _ .shr (hostReg d)),
      trivial⟩
  case arsh =>
    simp only [emitX64Alu32Reg, resolveGuestSrc, fin10_not_ge10 d, fin10_lt10 s, ↓reduceIte,
      hostRegOf_fin10, alu32RegSeq, isVarShift]
    exact ⟨(emits_mov64rr prof b rcx (hostReg s)).cons (emits_shift32cl prof _ .sar (hostReg d)),
      trivial⟩

theorem within_alu32Reg (ver : Version) (op : AluOp) (d : Fin 10) (S : X64Reg) :
    RegInsn.Within (stdMask d) (alu32RegSeq prof ver op (hostReg d) S) := by
  cases op <;> simp only [alu32RegSeq] <;>
    first
      | trivial
      | exact ⟨std_dst d, trivial⟩
      | exact ⟨std_dst d, within_ext32 prof ver d⟩
      | exact ⟨std_rcx d, std_dst d, trivial⟩
      | (split <;> exact ⟨std_dst d, trivial⟩)
      | (refine ⟨std_dst d, ?_⟩; split <;> first | trivial | exact within_ext32 prof ver d)

theorem pre_alu32Reg (ver : Version) (op : AluOp) (D S : X64Reg) (g : Gprs) :
    RegInsn.Pre (alu32RegSeq prof ver op D S) g := by
  cases op <;> simp only [alu32RegSeq] <;>
    first
      | trivial
      | exact ⟨trivial, trivial⟩
      | exact ⟨trivial, pre_ext32 prof ver _ _⟩
      | exact ⟨trivial, trivial, trivial⟩
      | (split <;> exact ⟨trivial, trivial⟩)
      | (refine ⟨trivial, ?_⟩; split <;> first | trivial | exact pre_ext32 prof ver _ _)

/-- **The instructions of `alu32RegSeq` compute `evalAlu32`** on the destination register,
    with the extension the version asks for. The count of a variable shift is the source's
    low five bits, as in the guest. -/
theorem alu32RegSeq_val (ver : Version) {op : AluOp} (hok : Alu32Pure op) (d s : Fin 10)
    (x y v : UInt64) (hv : evalAlu32 ver op false x y = some v) (g : Gprs)
    (hgd : g.get (hostReg d) = x.toBitVec) (hgs : g.get (hostReg s) = y.toBitVec) :
    (RegInsn.run (alu32RegSeq prof ver op (hostReg d) (hostReg s)) g).get (hostReg d) =
      v.toBitVec := by
  have hx32 : (g.get (hostReg d)).setWidth 32 = x.toUInt32.toBitVec := by
    rw [hgd, UInt64.toBitVec_toUInt32]
  have hy32 : (g.get (hostReg s)).setWidth 32 = y.toUInt32.toBitVec := by
    rw [hgs, UInt64.toBitVec_toUInt32]
  have hrcx : ∀ w : BitVec 64, (g.set rcx w).get (hostReg d) = g.get (hostReg d) :=
    fun w => gprs_get_set_ne g (hostReg_ne_rcx d).symm w
  cases op <;> first
    | exact hok.elim
    | skip
  case add =>
    rw [eval32_add] at hv
    cases hv
    refine ext32_run prof ver _ _ _ ?_
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 +
      (g.get (hostReg s)).setWidth 32).setWidth 64)).get (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hy32, ← UInt32.toBitVec_add]
  case sub =>
    rw [eval32_sub] at hv
    cases hv
    refine ext32_run prof ver _ _ _ ?_
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 -
      (g.get (hostReg s)).setWidth 32).setWidth 64)).get (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hy32, ← UInt32.toBitVec_sub]
    rfl
  case mul =>
    rw [eval32_mul] at hv
    have h1 : ((iImul32rr prof (hostReg d) (hostReg s)).upd g).get (hostReg d) =
        (x.toUInt32 * y.toUInt32).toBitVec.setWidth 64 := by
      show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 *
        (g.get (hostReg s)).setWidth 32).setWidth 64)).get (hostReg d)) = _
      rw [gprs_get_set_self, hx32, hy32, ← UInt32.toBitVec_mul]
    simp only [alu32RegSeq, RegInsn.run]
    split at hv
    · cases hv
      rename_i hp
      simp only [hp, ↓reduceIte, RegInsn.run]
      rw [h1, uint32_toUInt64_toBitVec]
    · cases hv
      rename_i hp
      simp only [hp]
      exact ext32_run prof ver _ _ _ h1
  case or =>
    rw [eval32_or] at hv
    cases hv
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 |||
      (g.get (hostReg s)).setWidth 32).setWidth 64)).get (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hy32, ← UInt32.toBitVec_or, uint32_toUInt64_toBitVec]
  case and =>
    rw [eval32_and] at hv
    cases hv
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 &&&
      (g.get (hostReg s)).setWidth 32).setWidth 64)).get (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hy32, ← UInt32.toBitVec_and, uint32_toUInt64_toBitVec]
  case xor =>
    rw [eval32_xor] at hv
    cases hv
    show ((g.set (hostReg d) (((g.get (hostReg d)).setWidth 32 ^^^
      (g.get (hostReg s)).setWidth 32).setWidth 64)).get (hostReg d)) = _
    rw [gprs_get_set_self, hx32, hy32, ← UInt32.toBitVec_xor, uint32_toUInt64_toBitVec]
  case mov =>
    rw [eval32_mov] at hv
    simp only [Bool.not_false, Bool.true_and] at hv
    simp only [alu32RegSeq]
    split at hv
    · cases hv
      rename_i he
      simp only [he, ↓reduceIte]
      show ((g.set (hostReg d) (((g.get (hostReg s)).setWidth 32).signExtend 64)).get
        (hostReg d)) = _
      rw [gprs_get_set_self, hy32, sext32_ofUInt32_toBitVec]
    · cases hv
      rename_i he
      simp only [he]
      show ((g.set (hostReg d) (((g.get (hostReg s)).setWidth 32).setWidth 64)).get
        (hostReg d)) = _
      rw [gprs_get_set_self, hy32, uint32_toUInt64_toBitVec]
  case neg =>
    rw [eval32_neg] at hv
    cases hv
    show ((g.set (hostReg d) ((0 - (g.get (hostReg d)).setWidth 32).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, hx32, uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, u32_zero_bv]
    rfl
  case lsh =>
    rw [eval32_lsh] at hv
    cases hv
    show (((g.set rcx (g.get (hostReg s))).set (hostReg d)
      ((evalX64Shift .shl (((g.set rcx (g.get (hostReg s))).get (hostReg d)).setWidth 32)
        ((((g.set rcx (g.get (hostReg s))).get rcx).setWidth 8).toNat % 32)).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, gprs_get_set_self, hrcx, hgd, hgs, uint32_shl_and31_toBitVec]
    rfl
  case rsh =>
    rw [eval32_rsh] at hv
    cases hv
    show (((g.set rcx (g.get (hostReg s))).set (hostReg d)
      ((evalX64Shift .shr (((g.set rcx (g.get (hostReg s))).get (hostReg d)).setWidth 32)
        ((((g.set rcx (g.get (hostReg s))).get rcx).setWidth 8).toNat % 32)).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, gprs_get_set_self, hrcx, hgd, hgs, uint32_shr_and31_toBitVec]
    rfl
  case arsh =>
    rw [eval32_arsh] at hv
    cases hv
    show (((g.set rcx (g.get (hostReg s))).set (hostReg d)
      ((evalX64Shift .sar (((g.set rcx (g.get (hostReg s))).get (hostReg d)).setWidth 32)
        ((((g.set rcx (g.get (hostReg s))).get rcx).setWidth 8).toNat % 32)).setWidth 64)).get
      (hostReg d)) = _
    rw [gprs_get_set_self, gprs_get_set_self, hrcx, hgd, hgs, arsh32_toBitVec]
    rfl

end SeqFacts

/-! ## 32-bit ALU slots -/

theorem guest_alu32Imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Imm aop dst imm)
    (hv : evalAlu32 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have hv' : evalAlu32 ir.version aop true
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst) (sext32To64 imm) = some v := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_alu32Reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst src : Sbpf.Reg} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Reg aop dst src)
    (hv : evalAlu32 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have hv' : evalAlu32 ir.version aop false
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = some v := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem emitX64Op_alu32Imm {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} (hnt : NoTrap aop) :
    emitX64Op ir plan ⟨tk, b⟩ pc (.alu32Imm aop dst imm) bmax cuB w0 w1 slow redirect =
      ⟨tk, emitX64Alu32ImmToBuf ir.version b aop dst imm 0 0 w0 w1⟩ := by
  cases aop <;> first | exact hnt.elim | rfl

theorem emitX64Op_alu32Reg {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf}
    {pc : Nat} {aop : AluOp} {dst src : Sbpf.Reg} {bmax cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} (hnt : NoTrap aop) :
    emitX64Op ir plan ⟨tk, b⟩ pc (.alu32Reg aop dst src) bmax cuB w0 w1 slow redirect =
      ⟨tk, emitX64Alu32RegToBuf ir.version b aop dst src 0 0 w0 w1⟩ := by
  cases aop <;> first | exact hnt.elim | rfl

theorem sliceOp_alu32Imm {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32} (hlt : pc < env.endPc)
    (hnt : NoTrap aop) (hop : ir.getSlot pc = .alu32Imm aop dst imm) :
    sliceOp ir env pc cuCur tk b =
      ⟨tk, emitX64Alu32ImmToBuf ir.version b aop dst imm 0 0 env.win0Spilled env.win1Spilled⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  cases aop <;> first | exact hnt.elim | rfl

theorem sliceOp_alu32Reg {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {aop : AluOp} {dst src : Sbpf.Reg} (hlt : pc < env.endPc) (hnt : NoTrap aop)
    (hop : ir.getSlot pc = .alu32Reg aop dst src) :
    sliceOp ir env pc cuCur tk b =
      ⟨tk, emitX64Alu32RegToBuf ir.version b aop dst src 0 0 env.win0Spilled
        env.win1Spilled⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  cases aop <;> first | exact hnt.elim | rfl

/-- No window reload follows a 32-bit immediate operation of `Alu32Pure`. -/
theorem alu32ImmToBuf_pure (ver : Version) (b : CodeBuf) {op : AluOp} (dst : Sbpf.Reg)
    (imm : Int32) (w0 w1 : Bool)
    (h : (emitX64Alu32Imm ver b op dst imm 0 0).2 = (false, false)) :
    emitX64Alu32ImmToBuf ver b op dst imm 0 0 w0 w1 = (emitX64Alu32Imm ver b op dst imm 0 0).1 := by
  unfold emitX64Alu32ImmToBuf
  generalize emitX64Alu32Imm ver b op dst imm 0 0 = p at h ⊢
  obtain ⟨cb, c0, c1⟩ := p
  cases h
  cases w0 <;> cases w1 <;> rfl

/-- After a 32-bit register operation that clobbers `rcx` the emitter reloads window 1 when
    it is spilled. -/
theorem alu32RegToBuf_reload (ver : Version) (b : CodeBuf) {op : AluOp} (dst src : Sbpf.Reg)
    (w0 w1 : Bool) {c1 : Bool} (h : (emitX64Alu32Reg ver b op dst src 0 0).2 = (false, c1)) :
    emitX64Alu32RegToBuf ver b op dst src 0 0 w0 w1 =
      (if c1 && w1 then emitMovqGprFromXmm (emitX64Alu32Reg ver b op dst src 0 0).1 x64Win1 6
       else (emitX64Alu32Reg ver b op dst src 0 0).1) := by
  unfold emitX64Alu32RegToBuf
  generalize emitX64Alu32Reg ver b op dst src 0 0 = p at h ⊢
  obtain ⟨cb, c0, c1'⟩ := p
  cases h
  cases c1 <;> cases w1 <;> rfl

/-- **`alu32Imm`, every operation `evalAlu32` accepts without a trap edge**
    (`add sub mul or and xor lsh rsh arsh neg mov`), at the bytes `emitX64Op` appends for any
    block debit, consumed-debit count, spill flags, slow-window mode and redirect. The result
    is zero-extended, or sign-extended for `add`/`sub`/`mul` when the version has no explicit
    sign extension, exactly as `evalAlu32` extends it. -/
theorem sim_emitX64Op_alu32Imm (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d : Fin 10} {imm : Int32} (hok : Alu32Pure aop)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Imm aop d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  obtain ⟨v, hv⟩ := alu32Pure_some ir.version hok true (st.vm.getReg d.val.toUInt8)
    (sext32To64 imm)
  obtain ⟨hemit, hclob⟩ := emits_alu32Imm a.profile ir.version b hok d imm
  rw [hop, emitX64Op_alu32Imm (alu32Pure_noTrap hok)] at ext ⊢
  dsimp only at ext ⊢
  rw [alu32ImmToBuf_pure ir.version b _ imm w0 w1 hclob] at ext ⊢
  exact sim_regSeq_quiet a base (alu32ImmSeq a.profile ir.version aop (hostReg d) imm) hrel
    (guest_alu32Imm hcu hpc hcold hop hv) hemit (within_alu32Imm a.profile ir.version aop d imm)
    (fun s _ => pre_alu32Imm a.profile ir.version aop _ imm s.cpu.gpr)
    (fun s hrel' => alu32ImmSeq_val a.profile ir.version hok d imm _ v hv s.cpu.gpr
      (hrel'.2.2 d)) hw wf ext hat

/-- **`alu32Reg`, every operation `evalAlu32` accepts without a trap edge**, on guest
    registers `r0..r9`, at the bytes `emitX64Op` appends. A variable shift moves the count
    through `rcx`; when window 1 is spilled the emitter reloads `rcx` from `xmm6`, and the
    effect records that `rcx` then holds the low quadword of `xmm6`. -/
theorem sim_emitX64Op_alu32Reg (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d s : Fin 10} (hok : Alu32Pure aop)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Reg aop d.val.toUInt8 s.val.toUInt8)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietReload a.profile.feat x64Win1 6 (isVarShift aop && w1)) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  obtain ⟨v, hv⟩ := alu32Pure_some ir.version hok false (st.vm.getReg d.val.toUInt8)
    (st.vm.getReg s.val.toUInt8)
  obtain ⟨hemit, hclob⟩ := emits_alu32Reg a.profile ir.version b hok d s
  rw [hop, emitX64Op_alu32Reg (alu32Pure_noTrap hok)] at ext ⊢
  dsimp only at ext ⊢
  rw [alu32RegToBuf_reload ir.version b _ _ w0 w1 hclob] at ext ⊢
  exact sim_regSeq a base (xu := 6)
    (alu32RegSeq a.profile ir.version aop (hostReg d) (hostReg s)) (by decide) (Or.inr rfl) hrel
    (guest_alu32Reg hcu hpc hcold hop hv) hemit
    (within_alu32Reg a.profile ir.version aop d _)
    (fun s' _ => pre_alu32Reg a.profile ir.version aop _ _ s'.cpu.gpr)
    (fun s' hrel' => alu32RegSeq_val a.profile ir.version hok d s _ _ v hv s'.cpu.gpr
      (hrel'.2.2 d) (hrel'.2.2 s)) hw wf ext hat

/-- The 32-bit slots simulated at `Quiet`: every `Alu32Pure` operation on guest `r0..r9`, in
    the immediate and the register form. -/
inductive CoveredAlu32 (ir : PackedIrProg) (env : SliceEnv) : IrOpView → Prop where
  | imm (aop : AluOp) (d : Fin 10) (imm : Int32) : Alu32Pure aop →
      CoveredAlu32 ir env (.alu32Imm aop d.val.toUInt8 imm)
  | reg (aop : AluOp) (d s : Fin 10) : Alu32Pure aop →
      CoveredAlu32 ir env (.alu32Reg aop d.val.toUInt8 s.val.toUInt8)

def coveredAlu32 : Frag := fun ir env _ op => CoveredAlu32 ir env op

theorem quietReload_false {feat : Features} {win : X64Reg} {x : Fin 16} {st : PackedIrState}
    {s : ZellicX86.State} {st' : PackedIrState} {t : ZellicX86.State} {r : Bool}
    (h : QuietReload feat win x r st s st' t) : Quiet feat st s st' t :=
  h.1

/-- **The 32-bit fragment at the bytes `emitX64Op` emits**, for any block debit,
    consumed-debit count, slow-window mode and redirect. -/
theorem sim_emitX64Op_coveredAlu32 (a : X64Arch) (base : Addr) (b cb : CodeBuf)
    (offs : Array UInt32) (tid : UInt32) (env : SliceEnv) (tk : EmitTasks) (bmax cuB : Nat)
    (slow : Bool) (redirect : Option (UInt32 × Bool)) (n : Nat) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (ms : X64Arch.MachineState)
    (hfrag : CoveredAlu32 ir env (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
      env.win0Spilled env.win1Spilled slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        env.win0Spilled env.win1Spilled slow redirect).cb.bytes.size) := by
  generalize hop : ir.getSlot st.vm.pc = op at hfrag
  cases hfrag with
  | imm aop d imm hok =>
    have h := sim_emitX64Op_alu32Imm a base (sys := sys) hok hcu hpc hcold hop hrel hw wf ext hat
    rw [hop] at h
    exact h
  | reg aop d s hok =>
    have h := sim_emitX64Op_alu32Reg a base (sys := sys) hok hcu hpc hcold hop hrel hw wf ext hat
    rw [hop] at h
    exact SlotStep.weaken (fun _ _ _ _ hq => quietReload_false hq) h

theorem sliceOp_coveredAlu32 {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat}
    {tk : EmitTasks} {b : CodeBuf} (hend : pc < env.endPc)
    (hc : CoveredAlu32 ir env (ir.getSlot pc)) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (ir.getSlot pc) env.blockMaxCu cuCur env.win0Spilled
        env.win1Spilled env.forceSlowWin none := by
  generalize hop : ir.getSlot pc = op at hc ⊢
  cases hc with
  | imm aop d imm hok =>
    rw [sliceOp_alu32Imm hend (alu32Pure_noTrap hok) hop,
      emitX64Op_alu32Imm (alu32Pure_noTrap hok)]
  | reg aop d s hok =>
    rw [sliceOp_alu32Reg hend (alu32Pure_noTrap hok) hop,
      emitX64Op_alu32Reg (alu32Pure_noTrap hok)]

/-- **Every slot of the 32-bit fragment is simulated** at the bytes `emitX64SliceBody` emits
    for it. -/
theorem slotSim_coveredAlu32 (a : X64Arch) (base : Addr) :
    SlotSim a (Quiet a.profile.feat) base coveredAlu32 := by
  intro b cb offs tid env tk cuCur n ir sys st ms hfrag hcu hpc hend hcold hrel hw wf ext hat
  rw [sliceOp_coveredAlu32 hend hfrag] at ext ⊢
  exact sim_emitX64Op_coveredAlu32 a base b cb offs tid env tk env.blockMaxCu cuCur
    env.forceSlowWin none n ir sys st ms hfrag hcu hpc hcold hrel hw wf ext hat

/-! ## 64-bit register forms followed by a window reload -/

/-- Whether the emitter reloads a window register after a 64-bit register operation: `rcx`
    after a variable shift when window 1 is spilled, `rdx` after a high multiply when window 0
    is spilled. -/
def alu64Reload (op : AluOp) (w0 w1 : Bool) : Bool :=
  match op with
  | .lsh | .rsh | .arsh => w1
  | .uhmul | .shmul => w0
  | _ => false

/-- The window register a 64-bit register operation clobbers. -/
def alu64ReloadWin : AluOp → X64Reg
  | .uhmul | .shmul => x64Win0
  | _ => x64Win1

/-- The XMM register that mirrors the clobbered window register. -/
def alu64ReloadXmm : AluOp → UInt8
  | .uhmul | .shmul => 5
  | _ => 6

theorem alu64ReloadXmm_lt (op : AluOp) : (alu64ReloadXmm op).toNat < 16 := by
  cases op <;> decide

theorem alu64ReloadWin_win (op : AluOp) :
    alu64ReloadWin op = x64Win0 ∨ alu64ReloadWin op = x64Win1 := by
  cases op <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- What `emitX64Alu64RegToBuf` appends for a non-trapping operation on guest `r0..r9`: the
    pure emitter's bytes, then the window reload when one is due. -/
theorem alu64RegToBuf_reload (b : CodeBuf) (op : AluOp) (hpure : IsPureAlu64Reg op)
    (d s : Fin 10) (w0 w1 : Bool) :
    emitX64Alu64RegToBuf b op d.val.toUInt8 s.val.toUInt8 0 0 w0 w1 =
      (if alu64Reload op w0 w1 then
        emitMovqGprFromXmm (emitX64Alu64RegPure b op (hostReg d) (hostReg s)).1
          (alu64ReloadWin op) (alu64ReloadXmm op)
       else (emitX64Alu64RegPure b op (hostReg d) (hostReg s)).1) := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  have hsm : s.val % 256 < 10 := by omega
  have hsm' : ¬ 10 ≤ s.val % 256 := by omega
  cases op <;> first
    | exact hpure.elim
    | (cases w0 <;> cases w1 <;>
       simp [emitX64Alu64RegToBuf, emitX64Alu64Reg, resolveGuestSrc, reloadWindows,
         emitX64Alu64RegPure, hostRegOf_fin10, hdm, hsm, hsm', alu64Reload, alu64ReloadWin,
         alu64ReloadXmm])

/-- **`alu64Reg`, every non-trapping operation, for any spill flags**, at the bytes
    `emitX64Op` appends. A variable shift clobbers `rcx` and a high multiply clobbers `rdx`;
    when the corresponding window is spilled the emitter reloads the register from its XMM
    mirror, and the effect records that it then holds the mirror's low quadword. -/
theorem sim_emitX64Op_alu64Reg_reload (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d s : Fin 10} (hpure : IsPureAlu64Reg aop)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Reg aop d.val.toUInt8 s.val.toUInt8)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietReload a.profile.feat (alu64ReloadWin aop)
        ⟨(alu64ReloadXmm aop).toNat, alu64ReloadXmm_lt aop⟩ (alu64Reload aop w0 w1)) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  obtain ⟨res, hres⟩ := pureAlu64Reg_some ir.version aop hpure
    (st.vm.getReg d.val.toUInt8) (st.vm.getReg s.val.toUInt8)
  rw [hop, emitX64Op_alu64Reg (pure_noTrap hpure)] at ext ⊢
  dsimp only at ext ⊢
  rw [alu64RegToBuf_reload b aop hpure d s w0 w1] at ext ⊢
  refine SpanStep.toSlot (sim_spanFixed a base (zones := defaultZoneMap)
    (alu64ReloadXmm_lt aop) (alu64ReloadWin_win aop) hrel
    (Or.inl ⟨stepPackedIr_alu64Reg hcu hpc hcold hop hres, rfl⟩)
    (succ_wrote st d res (st.vm.pc + 1)) (mask_aluReg_hot aop d) (mask_aluReg_cu aop d) hw wf
    (pure_alu64RegPure _ _ _ _) ext hat (fun hem => ?_))
  obtain ⟨res', hres', hspec⟩ := x64Spec_emitX64Alu64RegPure a.profile defaultZoneMap ir.version
    b _ base _ st.vm aop hpure d s hem
  have hr : res' = res := Option.some.inj (hres'.symm.trans hres)
  subst hr
  exact ⟨_, hspec⟩

/-! ## The remaining 64-bit immediate forms -/

namespace RegInsn

variable {prof : Profile}

theorem run_nil (g : Gprs) : run ([] : List (RegInsn prof)) g = g := rfl

theorem run_cons (i : RegInsn prof) (is : List (RegInsn prof)) (g : Gprs) :
    run (i :: is) g = run is (i.upd g) := rfl

end RegInsn

theorem get_d_set_rax (g : Gprs) (d : Fin 10) (v : BitVec 64) :
    (g.set rax v).get (hostReg d) = g.get (hostReg d) :=
  gprs_get_set_ne g (hostReg_ne_rax d).symm v

section Insns64

variable (prof : Profile)

def iAlu64rr (op : X64AluOp) (hop : op ≠ .cmp) (dst src : X64Reg) : RegInsn prof :=
  .set1 (alu64rr op dst src) dst (fun g => evalX64Alu op (g.get dst) (g.get src))
    (fun s htf hb => step_alu64rr prof s op hop dst src htf hb)

def iNeg64 (dst : X64Reg) : RegInsn prof :=
  .set1 (neg64 dst) dst (fun g => 0 - g.get dst)
    (fun s htf hb => step_neg64 prof s dst htf hb)

def iShift64imm (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : RegInsn prof :=
  .set1 (shift64imm op dst imm) dst (fun g => evalX64Shift op (g.get dst) (imm.toNat % 64))
    (fun s htf hb => step_shift64imm prof s op dst imm htf hb)

def iMov64ri32 (dst : X64Reg) (imm : Int32) : RegInsn prof :=
  .set1 (mov64ri32 dst imm) dst (fun _ => imm.toBitVec.signExtend 64)
    (fun s htf hb => (step_mov64ri32 prof s dst imm htf hb).mono (fun s' h => by
      rw [show (mov64ri32 dst imm).length = 7 from rfl]
      exact h))

def iMul64 (src : X64Reg) : RegInsn prof :=
  .set2 (mul64 src) rax rdx
    (fun g => ((g.get rax).setWidth 128 * (g.get src).setWidth 128).setWidth 64)
    (fun g => ((g.get rax).setWidth 128 * (g.get src).setWidth 128).extractLsb' 64 64)
    (fun _ => True) (fun s htf _ hb => step_mul64 prof s src htf hb)

def iImul64Wide (src : X64Reg) : RegInsn prof :=
  .set2 (imul64Wide src) rax rdx
    (fun g => ((g.get rax).signExtend 128 * (g.get src).signExtend 128).setWidth 64)
    (fun g => ((g.get rax).signExtend 128 * (g.get src).signExtend 128).extractLsb' 64 64)
    (fun _ => True) (fun s htf _ hb => step_imul64Wide prof s src htf hb)

/-- The one instruction `emitSext32Compact` picks for an immediate. -/
def sext32Seq (D : X64Reg) (imm : Int32) : List (RegInsn prof) :=
  if imm == 0 then [iAlu32rr prof .xor (by decide) D D]
  else if imm.toInt ≥ 0 then [iMov32ri prof D imm.toUInt32]
  else [iMov64ri32 prof D imm]

theorem emits_sext32 (b : CodeBuf) (D : X64Reg) (imm : Int32) :
    Emits b (emitSext32Compact b D imm) (sext32Seq prof D imm) := by
  unfold emitSext32Compact sext32Seq
  split
  · exact emits_alu32rr prof b .xor (by decide) D D
  · split
    · exact emits_mov32ri prof b D imm.toUInt32
    · exact .one _ (emitMov64ri32_bytes b D imm) rfl

theorem sext32_nonneg_bv (imm : Int32) (hnn : imm.toInt ≥ 0) :
    imm.toUInt32.toBitVec.setWidth 64 = (sext32To64 imm).toBitVec := by
  rw [sext32To64_toBitVec]
  have hmsb : imm.toBitVec.msb = false := by
    rw [BitVec.msb_eq_toInt]
    have hnn' : ¬ (imm.toBitVec.toInt < 0) := by change ¬ (imm.toInt < 0); omega
    exact decide_eq_false hnn'
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rfl

/-- `emitSext32Compact` leaves the sign-extended immediate in its register and nothing else
    changed. -/
theorem sext32Seq_run (D : X64Reg) (imm : Int32) (g : Gprs) :
    RegInsn.run (sext32Seq prof D imm) g = g.set D (sext32To64 imm).toBitVec := by
  unfold sext32Seq
  split
  · rename_i h0
    rw [beq_iff_eq.mp h0]
    show g.set D (((g.get D).setWidth 32 ^^^ (g.get D).setWidth 32).setWidth 64) = _
    rw [BitVec.xor_self]
    rfl
  · split
    · rename_i hnn
      show g.set D (imm.toUInt32.toBitVec.setWidth 64) = _
      rw [sext32_nonneg_bv imm hnn]
    · show g.set D (imm.toBitVec.signExtend 64) = _
      rw [sext32To64_toBitVec]

theorem within_sext32 {m : UInt32} (D : X64Reg) (imm : Int32)
    (h : ((FrameSpec.regBit D.val &&& m) == FrameSpec.regBit D.val) = true) :
    RegInsn.Within m (sext32Seq prof D imm) := by
  unfold sext32Seq
  split
  · exact ⟨h, trivial⟩
  · split <;> exact ⟨h, trivial⟩

theorem pre_sext32 (D : X64Reg) (imm : Int32) (g : Gprs) :
    RegInsn.Pre (sext32Seq prof D imm) g := by
  unfold sext32Seq
  split
  · exact ⟨trivial, trivial⟩
  · split <;> exact ⟨trivial, trivial⟩

/-- The 64-bit immediate forms simulated here: `sub` when the version swaps its operands,
    `hor64`, and the two high multiplies. -/
def Alu64ImmRest (ver : Version) : AluOp → Prop
  | .sub => ver.swapSubImm = true
  | .hor64 | .uhmul | .shmul => True
  | _ => False

/-- Whether an operation leaves `rdx` clobbered. -/
def isHiMul : AluOp → Bool
  | .uhmul | .shmul => true
  | _ => false

/-- The instructions `emitX64Alu64Imm` appends for a form of `Alu64ImmRest`. -/
def alu64ImmSeq (op : AluOp) (D : X64Reg) (imm : Int32) : List (RegInsn prof) :=
  match op with
  | .sub =>
    if imm == 0 then [iNeg64 prof D]
    else sext32Seq prof rax imm ++
      [iAlu64rr prof .sub (by decide) rax D, iMov64rr prof D rax]
  | .hor64 =>
    if imm == 0 then []
    else [iMov32ri prof rax imm.toUInt32, iShift64imm prof .shl rax 32,
      iAlu64rr prof .or (by decide) D rax]
  | .uhmul => [iMov32ri prof rax imm.toUInt32, iMul64 prof D, iMov64rr prof D rdx]
  | .shmul => sext32Seq prof rax imm ++ [iImul64Wide prof D, iMov64rr prof D rdx]
  | _ => []

theorem emits_alu64rr (b : CodeBuf) (op : X64AluOp) (hop : op ≠ .cmp) (dst src : X64Reg) :
    Emits b (emitAlu64rr b op dst src) [iAlu64rr prof op hop dst src] :=
  .one _ (emitAlu64rr_bytes b op dst src) rfl

theorem emits_neg64 (b : CodeBuf) (dst : X64Reg) : Emits b (emitNeg64 b dst) [iNeg64 prof dst] :=
  .one _ (emitNeg64_bytes b dst) rfl

theorem emits_shift64imm (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    Emits b (emitShift64imm b op dst imm) [iShift64imm prof op dst imm] :=
  .one _ (emitShift64imm_bytes b op dst imm) rfl

theorem emits_mul64 (b : CodeBuf) (src : X64Reg) : Emits b (emitMul64 b src) [iMul64 prof src] :=
  .one _ (emitMul64_bytes b src) rfl

theorem emits_imul64Wide (b : CodeBuf) (src : X64Reg) :
    Emits b (emitImul64Wide b src) [iImul64Wide prof src] :=
  .one _ (emitImul64Wide_bytes b src) rfl

/-- **What `emitX64Alu64Imm` appends** for a form of `Alu64ImmRest` on a guest register
    `r0..r9`: the instructions of `alu64ImmSeq`, no fixup, and `rdx` clobbered exactly by the
    high multiplies. -/
theorem emits_alu64ImmRest (ver : Version) (b : CodeBuf) {op : AluOp}
    (hok : Alu64ImmRest ver op) (d : Fin 10) (imm : Int32) :
    Emits b (emitX64Alu64Imm ver b op d.val.toUInt8 imm 0 0).1
      (alu64ImmSeq prof op (hostReg d) imm) ∧
    (emitX64Alu64Imm ver b op d.val.toUInt8 imm 0 0).2 = (isHiMul op, false) := by
  cases op <;> first
    | exact hok.elim
    | skip
  case sub =>
    have hsw : ver.swapSubImm = true := hok
    simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
      hostRegOf_fin10, alu64ImmSeq, isHiMul, hsw]
    split
    · exact ⟨emits_neg64 prof b (hostReg d), rfl⟩
    · exact ⟨(emits_sext32 prof b rax imm).append
        ((emits_alu64rr prof _ .sub (by decide) rax (hostReg d)).cons
          (emits_mov64rr prof _ (hostReg d) rax)), rfl⟩
  case hor64 =>
    simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
      hostRegOf_fin10, alu64ImmSeq, isHiMul]
    split
    · exact ⟨Emits.nil b, rfl⟩
    · exact ⟨(emits_mov32ri prof b rax imm.toUInt32).cons
        ((emits_shift64imm prof _ .shl rax 32).cons
          (emits_alu64rr prof _ .or (by decide) (hostReg d) rax)), rfl⟩
  case uhmul =>
    simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
      hostRegOf_fin10, alu64ImmSeq, isHiMul]
    exact ⟨(emits_mov32ri prof b rax imm.toUInt32).cons
      ((emits_mul64 prof _ (hostReg d)).cons (emits_mov64rr prof _ (hostReg d) rdx)), trivial⟩
  case shmul =>
    simp only [emitX64Alu64Imm, emitX64Alu64ImmPure, fin10_not_ge10 d, ↓reduceIte,
      hostRegOf_fin10, alu64ImmSeq, isHiMul]
    exact ⟨(emits_sext32 prof b rax imm).append
      ((emits_imul64Wide prof _ (hostReg d)).cons (emits_mov64rr prof _ (hostReg d) rdx)),
      trivial⟩

theorem within_alu64ImmRest (op : AluOp) (d : Fin 10) (imm : Int32) :
    RegInsn.Within (stdMask d) (alu64ImmSeq prof op (hostReg d) imm) := by
  cases op <;> simp only [alu64ImmSeq] <;>
    first
      | trivial
      | exact ⟨std_rax d, std_rax_rdx d, std_dst d, trivial⟩
      | exact RegInsn.within_append _ _ (within_sext32 prof rax imm (std_rax d))
          ⟨std_rax_rdx d, std_dst d, trivial⟩
      | (split
         · exact ⟨std_dst d, trivial⟩
         · exact RegInsn.within_append _ _ (within_sext32 prof rax imm (std_rax d))
            ⟨std_rax d, std_dst d, trivial⟩)
      | (split
         · trivial
         · exact ⟨std_rax d, std_rax d, std_dst d, trivial⟩)

theorem pre_alu64ImmRest (op : AluOp) (D : X64Reg) (imm : Int32) (g : Gprs) :
    RegInsn.Pre (alu64ImmSeq prof op D imm) g := by
  cases op <;> simp only [alu64ImmSeq] <;>
    first
      | trivial
      | exact ⟨trivial, trivial, trivial, trivial⟩
      | exact RegInsn.pre_append _ _ _ (pre_sext32 prof rax imm g) ⟨trivial, trivial, trivial⟩
      | (split
         · exact ⟨trivial, trivial⟩
         · exact RegInsn.pre_append _ _ _ (pre_sext32 prof rax imm g)
            ⟨trivial, trivial, trivial⟩)
      | (split
         · trivial
         · exact ⟨trivial, trivial, trivial, trivial⟩)

theorem eval64_subSwap (ver : Version) (x y : UInt64) :
    evalAlu64 ver .sub true x y = (if ver.swapSubImm then some (y - x) else some (x - y)) := rfl

theorem eval64_hor64 (ver : Version) (x y : UInt64) :
    evalAlu64 ver .hor64 true x y = some (x ||| ((zext32 y) <<< 32)) := rfl

theorem eval64_uhmulImm (ver : Version) (x y : UInt64) :
    evalAlu64 ver .uhmul true x y =
      some (UInt64.ofNat (x.toNat * (zext32 y).toNat / 2 ^ 64)) := rfl

theorem eval64_shmul (ver : Version) (isImm : Bool) (x y : UInt64) :
    evalAlu64 ver .shmul isImm x y =
      some (Int64.toUInt64 (Int64.ofInt
        ((Int64.ofUInt64 x).toInt * (Int64.ofUInt64 y).toInt / (2 ^ 64 : Int)))) := rfl

theorem eval64_divImm (ver : Version) (x y : UInt64) :
    evalAlu64 ver .div true x y =
      (if (if ver.enablePqr then zext32 y else y) == 0 then none
       else some (x / (if ver.enablePqr then zext32 y else y))) := rfl

/-- The low half of a sign-extended immediate, as the bit-vector the host loads. -/
theorem sext32_low_bv (imm : Int32) :
    (sext32To64 imm).toBitVec.setWidth 32 = imm.toUInt32.toBitVec := by
  rw [← UInt64.toBitVec_toUInt32, sext32_low]
  rfl

/-- **The instructions of `alu64ImmSeq` compute `evalAlu64`** on the destination register:
    the swapped subtraction `imm - dst`, `dst ||| (zext32 imm <<< 32)`, and the high halves
    of the unsigned product with the zero-extended immediate and of the signed product with
    the sign-extended one. -/
theorem alu64ImmSeq_val (ver : Version) {op : AluOp} (hok : Alu64ImmRest ver op) (d : Fin 10)
    (imm : Int32) (x v : UInt64)
    (hv : evalAlu64 ver op true x (sext32To64 imm) = some v) (g : Gprs)
    (hg : g.get (hostReg d) = x.toBitVec) :
    (RegInsn.run (alu64ImmSeq prof op (hostReg d) imm) g).get (hostReg d) = v.toBitVec := by
  cases op <;> first
    | exact hok.elim
    | skip
  case sub =>
    have hsw : ver.swapSubImm = true := hok
    rw [eval64_subSwap, ite_eq_left hsw] at hv
    cases hv
    simp only [alu64ImmSeq]
    split
    · rename_i h0
      rw [beq_iff_eq.mp h0, show sext32To64 0 = 0 by decide]
      simp only [RegInsn.run_cons, RegInsn.run_nil, iNeg64, RegInsn.set1, gprs_get_set_self,
        hg]
      rfl
    · simp only [RegInsn.run_append, sext32Seq_run, RegInsn.run_cons, RegInsn.run_nil, iAlu64rr,
        iMov64rr, RegInsn.set1, gprs_get_set_self, get_d_set_rax, evalX64Alu, hg]
      rfl
  case hor64 =>
    rw [eval64_hor64] at hv
    cases hv
    rw [hor64_toBitVec, sext32_low_bv]
    simp only [alu64ImmSeq]
    split
    · rename_i h0
      rw [beq_iff_eq.mp h0]
      show g.get (hostReg d) = _
      rw [hg]
      have hz : ((0 : Int32).toUInt32.toBitVec.setWidth 64) <<< 32 = 0#64 := by decide
      rw [hz, BitVec.or_zero]
    · simp only [RegInsn.run_cons, RegInsn.run_nil, iMov32ri, iShift64imm, iAlu64rr,
        RegInsn.set1, gprs_get_set_self, get_d_set_rax, evalX64Alu, evalX64Shift, hg]
      rfl
  case uhmul =>
    rw [eval64_uhmulImm] at hv
    cases hv
    rw [uhmul_toBitVec, zext32_toBitVec, sext32_low_bv, BitVec.mul_comm]
    simp only [alu64ImmSeq, RegInsn.run_cons, RegInsn.run_nil, iMov32ri, iMul64, iMov64rr,
      RegInsn.set1, RegInsn.set2, gprs_get_set_self, get_d_set_rax, hg]
  case shmul =>
    rw [eval64_shmul] at hv
    cases hv
    rw [shmul_toBitVec, BitVec.mul_comm]
    simp only [alu64ImmSeq, RegInsn.run_append, sext32Seq_run, RegInsn.run_cons, RegInsn.run_nil,
      iImul64Wide, iMov64rr, RegInsn.set1, RegInsn.set2, gprs_get_set_self,
      get_d_set_rax, hg]

end Insns64

/-- After a 64-bit immediate operation that clobbers `rdx` the emitter reloads window 0 when
    it is spilled. -/
theorem alu64ImmToBuf_clob0 (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Sbpf.Reg)
    (imm : Int32) (z o : UInt32) (w0 w1 : Bool) {c0 : Bool}
    (h : (emitX64Alu64Imm ver b op dst imm z o).2 = (c0, false)) :
    emitX64Alu64ImmToBuf ver b op dst imm z o w0 w1 =
      (if c0 && w0 then emitMovqGprFromXmm (emitX64Alu64Imm ver b op dst imm z o).1 x64Win0 5
       else (emitX64Alu64Imm ver b op dst imm z o).1) := by
  unfold emitX64Alu64ImmToBuf
  generalize emitX64Alu64Imm ver b op dst imm z o = p at h ⊢
  obtain ⟨cb, c0', c1⟩ := p
  cases h
  cases c0 <;> cases w0 <;> rfl

theorem alu64ImmRest_noTrap {ver : Version} {op : AluOp} (h : Alu64ImmRest ver op) :
    NoTrap op := by
  cases op <;> first | exact h.elim | trivial

theorem alu64ImmRest_some (ver : Version) {op : AluOp} (h : Alu64ImmRest ver op)
    (x y : UInt64) : ∃ v, evalAlu64 ver op true x y = some v := by
  cases op <;> first
    | exact h.elim
    | exact ⟨_, rfl⟩
    | (rw [eval64_subSwap]; split <;> exact ⟨_, rfl⟩)

/-- **`alu64Imm`: `sub` under `swapSubImm`, `hor64`, `uhmul`, `shmul`**, at the bytes
    `emitX64Op` appends. The high multiplies clobber `rdx`; when window 0 is spilled the
    emitter reloads it from `xmm5`. -/
theorem sim_emitX64Op_alu64Imm_rest (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d : Fin 10} {imm : Int32} (hok : Alu64ImmRest ir.version aop)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietReload a.profile.feat x64Win0 5 (isHiMul aop && w0)) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  obtain ⟨v, hv⟩ := alu64ImmRest_some ir.version hok (st.vm.getReg d.val.toUInt8)
    (sext32To64 imm)
  obtain ⟨hemit, hclob⟩ := emits_alu64ImmRest a.profile ir.version b hok d imm
  rw [hop, emitX64Op_alu64Imm (alu64ImmRest_noTrap hok)] at ext ⊢
  dsimp only at ext ⊢
  rw [alu64ImmToBuf_clob0 ir.version b _ _ imm 0 0 w0 w1 hclob] at ext ⊢
  exact sim_regSeq a base (xu := 5) (alu64ImmSeq a.profile aop (hostReg d) imm) (by decide)
    (Or.inl rfl) hrel (guest_alu64Imm hcu hpc hcold hop hv) hemit
    (within_alu64ImmRest a.profile aop d imm)
    (fun s _ => pre_alu64ImmRest a.profile aop _ imm s.cpu.gpr)
    (fun s hrel' => alu64ImmSeq_val a.profile ir.version hok d imm _ v hv s.cpu.gpr
      (hrel'.2.2 d)) hw wf ext hat

/-! ## Unsigned division by a non-zero constant with a multiply plan -/

/-- What `emitX64Alu64Imm` appends for `div` by a constant `chooseUdiv64Magic` has a plan
    for: the plan's instructions, with no trap edge and no `DIV`. -/
theorem alu64Imm_udivConst_form (ver : Version) (b : CodeBuf) (d : Fin 10) (imm : Int32)
    (z o : UInt32) (pl : Udiv64Magic)
    (hplan : chooseUdiv64Magic
      (if ver.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) = some pl) :
    emitX64Alu64Imm ver b .div d.val.toUInt8 imm z o =
      (emitX64ConstUdiv64Plan b (hostReg d) pl, udiv64Clob pl, false) := by
  have hd0 : ((if ver.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) == 0) =
      false := by
    apply beq_eq_false_iff_ne.mpr
    intro h0
    rw [h0, show chooseUdiv64Magic 0 = none from rfl] at hplan
    cases hplan
  dsimp only [emitX64Alu64Imm]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hd0, hplan, Bool.false_eq_true]
  cases pl <;> rfl

/-- **`alu64Imm .div` by a non-zero constant with a multiply plan**, at the bytes `emitX64Op`
    appends. The divisor is the sign-extended immediate, or its low 32 bits zero-extended
    under PQR, as in the guest. A multiply plan uses `rdx`; when window 0 is spilled the
    emitter reloads it from `xmm5`. -/
theorem sim_emitX64Op_alu64Imm_udivConst (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {d : Fin 10} {imm : Int32} {pl : Udiv64Magic}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm .div d.val.toUInt8 imm)
    (hplan : chooseUdiv64Magic
      (if ir.version.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) = some pl)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietReload a.profile.feat x64Win0 5 (udiv64Clob pl && w0)) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hd0 : ((if ir.version.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) == 0) =
      false := by
    apply beq_eq_false_iff_ne.mpr
    intro h0
    rw [h0, show chooseUdiv64Magic 0 = none from rfl] at hplan
    cases hplan
  have hv : evalAlu64 ir.version .div true (st.vm.getReg d.val.toUInt8) (sext32To64 imm) =
      some (UInt64.ofNat ((st.vm.getReg d.val.toUInt8).toNat /
        (if ir.version.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm).toNat)) := by
    rw [eval64_divImm, hd0, u64_div_ofNat]
    rfl
  have hform := alu64Imm_udivConst_form ir.version b d imm
    (tk.targetOffs.size + tk.targets.skip).toUInt32
    ((tk.targetOffs.push 0).size + tk.targets.skip).toUInt32 pl hplan
  rw [hop, emitX64Op_alu64Imm_trap (aop := .div) (fun h => h),
    alu64ImmToBuf_clob0 ir.version b _ _ imm _ _ w0 w1 (congrArg Prod.snd hform), hform] at ext ⊢
  exact SpanStep.toSlot (sim_spanFixed a base (zones := defaultZoneMap) (xu := 5) (by decide)
    (Or.inl rfl) hrel (Or.inl ⟨guest_alu64Imm hcu hpc hcold hop hv, rfl⟩)
    (succ_wrote st d _ (st.vm.pc + 1)) (mask_dst02f_hot d) (mask_dst02f_cu d) hw wf
    (pure_constUdiv64Plan b (hostReg d) pl) ext hat
    (fun hem => ⟨_, x64Spec_emitX64ConstUdiv64Plan a.profile defaultZoneMap b _ base _ st.vm d _
      pl (chooseUdiv64Magic_valid _ pl hplan) hem⟩))

theorem sliceOp_alu64Imm_trap {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat}
    {tk : EmitTasks} {b : CodeBuf} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32}
    (hlt : pc < env.endPc) (ht : ¬ NoTrap aop) (hop : ir.getSlot pc = .alu64Imm aop dst imm) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (.alu64Imm aop dst imm) env.blockMaxCu cuCur
        env.win0Spilled env.win1Spilled env.forceSlowWin none := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  cases aop <;> first | exact absurd trivial ht | rfl

/-- For a 32-bit division with an immediate, `emitX64Op` appends what `emitX64Alu32ImmToBuf`
    appends with the ids of the two fault stubs it allocates. -/
theorem emitX64Op_alu32Imm_trap {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} (ht : ¬ NoTrap aop) :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.alu32Imm aop dst imm) bmax cuB w0 w1 slow redirect).cb =
      emitX64Alu32ImmToBuf ir.version b aop dst imm
        (tk.targetOffs.size + tk.targets.skip).toUInt32
        ((tk.targetOffs.push 0).size + tk.targets.skip).toUInt32 w0 w1 := by
  cases aop <;> first | exact absurd trivial ht | rfl

theorem sliceOp_alu32Imm_trap {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat}
    {tk : EmitTasks} {b : CodeBuf} {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32}
    (hlt : pc < env.endPc) (ht : ¬ NoTrap aop) (hop : ir.getSlot pc = .alu32Imm aop dst imm) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (.alu32Imm aop dst imm) env.blockMaxCu cuCur
        env.win0Spilled env.win1Spilled env.forceSlowWin none := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  cases aop <;> first | exact absurd trivial ht | rfl

theorem alu32ImmToBuf_clob0 (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Sbpf.Reg)
    (imm : Int32) (z o : UInt32) (w0 w1 : Bool) {c0 : Bool}
    (h : (emitX64Alu32Imm ver b op dst imm z o).2 = (c0, false)) :
    emitX64Alu32ImmToBuf ver b op dst imm z o w0 w1 =
      (if c0 && w0 then emitMovqGprFromXmm (emitX64Alu32Imm ver b op dst imm z o).1 x64Win0 5
       else (emitX64Alu32Imm ver b op dst imm z o).1) := by
  unfold emitX64Alu32ImmToBuf
  generalize emitX64Alu32Imm ver b op dst imm z o = p at h ⊢
  obtain ⟨cb, c0', c1⟩ := p
  cases h
  cases c0 <;> cases w0 <;> rfl

/-- What `emitX64Alu32Imm` appends for `div` by a constant `chooseUdiv32Magic` has a plan
    for: the plan's instructions, with no trap edge and no `DIV`. -/
theorem alu32Imm_udivConst_form (ver : Version) (b : CodeBuf) (d : Fin 10) (imm : Int32)
    (z o : UInt32) (pl : Udiv32Magic) (hplan : chooseUdiv32Magic imm.toUInt32 = some pl) :
    emitX64Alu32Imm ver b .div d.val.toUInt8 imm z o =
      (emitX64ConstUdiv32Plan b (hostReg d) pl, udiv32Clob pl, false) := by
  have hd0 : (imm.toUInt32 == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h0
    rw [h0, show chooseUdiv32Magic 0 = none from rfl] at hplan
    cases hplan
  dsimp only [emitX64Alu32Imm]
  simp only [fin10_not_ge10 d, ↓reduceIte, hostRegOf_fin10, hd0, hplan, Bool.false_eq_true]
  cases pl <;> rfl

theorem sext32_toUInt32 (imm : Int32) : (sext32To64 imm).toUInt32 = imm.toUInt32 :=
  UInt32.eq_of_toBitVec_eq (sext32_low imm)

/-- **`alu32Imm .div` by a non-zero constant with a multiply plan**, at the bytes `emitX64Op`
    appends: `dst := zext32 (dst32 / imm32)`. A multiply plan uses `rdx`; when window 0 is
    spilled the emitter reloads it from `xmm5`. -/
theorem sim_emitX64Op_alu32Imm_udivConst (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {d : Fin 10} {imm : Int32} {pl : Udiv32Magic}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Imm .div d.val.toUInt8 imm)
    (hplan : chooseUdiv32Magic imm.toUInt32 = some pl)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 slow
      redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietReload a.profile.feat x64Win0 5 (udiv32Clob pl && w0)) base
      (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        w0 w1 slow redirect).cb.bytes.size) := by
  have hd0 : (imm.toUInt32 == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h0
    rw [h0, show chooseUdiv32Magic 0 = none from rfl] at hplan
    cases hplan
  have hv : evalAlu32 ir.version .div true (st.vm.getReg d.val.toUInt8) (sext32To64 imm) =
      some (((st.vm.getReg d.val.toUInt8).toUInt32 / imm.toUInt32).toUInt64) := by
    rw [eval32_div, sext32_toUInt32, hd0]
    rfl
  have hform := alu32Imm_udivConst_form ir.version b d imm
    (tk.targetOffs.size + tk.targets.skip).toUInt32
    ((tk.targetOffs.push 0).size + tk.targets.skip).toUInt32 pl hplan
  rw [hop, emitX64Op_alu32Imm_trap (aop := .div) (fun h => h),
    alu32ImmToBuf_clob0 ir.version b _ _ imm _ _ w0 w1 (congrArg Prod.snd hform), hform] at ext ⊢
  exact SpanStep.toSlot (sim_spanFixed a base (zones := defaultZoneMap) (xu := 5) (by decide)
    (Or.inl rfl) hrel (Or.inl ⟨guest_alu32Imm hcu hpc hcold hop hv, rfl⟩)
    (succ_wrote st d _ (st.vm.pc + 1)) (mask_dst02f_hot d) (mask_dst02f_cu d) hw wf
    (pure_constUdiv32Plan b (hostReg d) pl) ext hat
    (fun hem => ⟨_, x64Spec_emitX64ConstUdiv32Plan a.profile defaultZoneMap b _ base _ st.vm d _
      pl (chooseUdiv32Magic_valid _ pl hplan) hem⟩))

/-! ## The one-unit ALU fragment -/

/-- The 64-bit slots this file adds, at `Quiet`: every non-trapping register operation for
    any spill flags, and the immediate forms of `Alu64ImmRest`. -/
inductive CoveredAlu64 (ir : PackedIrProg) (env : SliceEnv) : IrOpView → Prop where
  | reg (aop : AluOp) (d s : Fin 10) : IsPureAlu64Reg aop →
      CoveredAlu64 ir env (.alu64Reg aop d.val.toUInt8 s.val.toUInt8)
  | imm (aop : AluOp) (d : Fin 10) (imm : Int32) : Alu64ImmRest ir.version aop →
      CoveredAlu64 ir env (.alu64Imm aop d.val.toUInt8 imm)

def coveredAlu64 : Frag := fun ir env _ op => CoveredAlu64 ir env op

theorem sim_emitX64Op_coveredAlu64 (a : X64Arch) (base : Addr) (b cb : CodeBuf)
    (offs : Array UInt32) (tid : UInt32) (env : SliceEnv) (tk : EmitTasks) (bmax cuB : Nat)
    (slow : Bool) (redirect : Option (UInt32 × Bool)) (n : Nat) (ir : PackedIrProg)
    (sys : SyscallHandler) (st : PackedIrState) (ms : X64Arch.MachineState)
    (hfrag : CoveredAlu64 ir env (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
      env.win0Spilled env.win1Spilled slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir env.plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB
        env.win0Spilled env.win1Spilled slow redirect).cb.bytes.size) := by
  generalize hop : ir.getSlot st.vm.pc = op at hfrag
  cases hfrag with
  | reg aop d s hpure =>
    have h := sim_emitX64Op_alu64Reg_reload a base (sys := sys) hpure hcu hpc hcold hop hrel hw wf
      ext hat
    rw [hop] at h
    exact SlotStep.weaken (fun _ _ _ _ hq => quietReload_false hq) h
  | imm aop d imm hok =>
    have h := sim_emitX64Op_alu64Imm_rest a base (sys := sys) hok hcu hpc hcold hop hrel hw wf
      ext hat
    rw [hop] at h
    exact SlotStep.weaken (fun _ _ _ _ hq => quietReload_false hq) h

theorem sliceOp_coveredAlu64 {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat}
    {tk : EmitTasks} {b : CodeBuf} (hend : pc < env.endPc)
    (hc : CoveredAlu64 ir env (ir.getSlot pc)) :
    sliceOp ir env pc cuCur tk b =
      emitX64Op ir env.plan ⟨tk, b⟩ pc (ir.getSlot pc) env.blockMaxCu cuCur env.win0Spilled
        env.win1Spilled env.forceSlowWin none := by
  generalize hop : ir.getSlot pc = op at hc ⊢
  cases hc with
  | reg aop d s hpure =>
    rw [sliceOp_alu64Reg hend (pure_noTrap hpure) hop, emitX64Op_alu64Reg (pure_noTrap hpure)]
  | imm aop d imm hok =>
    rw [sliceOp_alu64Imm hend (alu64ImmRest_noTrap hok) hop,
      emitX64Op_alu64Imm (alu64ImmRest_noTrap hok)]

theorem slotSim_coveredAlu64 (a : X64Arch) (base : Addr) :
    SlotSim a (Quiet a.profile.feat) base coveredAlu64 := by
  intro b cb offs tid env tk cuCur n ir sys st ms hfrag hcu hpc hend hcold hrel hw wf ext hat
  rw [sliceOp_coveredAlu64 hend hfrag] at ext ⊢
  exact sim_emitX64Op_coveredAlu64 a base b cb offs tid env tk env.blockMaxCu cuCur
    env.forceSlowWin none n ir sys st ms hfrag hcu hpc hcold hrel hw wf ext hat

/-- The one-unit register-only fragment: `X64OpSim.straightLine`, the 32-bit ALU slots and
    the 64-bit forms added here. -/
def aluLine : Frag := fun ir env pc op =>
  straightLine ir env pc op ∨ coveredAlu32 ir env pc op ∨ coveredAlu64 ir env pc op

/-- **Every slot of the one-unit register-only fragment is simulated** at the bytes
    `emitX64SliceBody` emits for it. -/
theorem slotSim_aluLine (a : X64Arch) (base : Addr) :
    SlotSim a (Quiet a.profile.feat) base aluLine :=
  (slotSim_straightLine a base).union
    ((slotSim_coveredAlu32 a base).union (slotSim_coveredAlu64 a base))

/-! ## Forms the emitter does not lower -/

/-- For the 32-bit forms `evalAlu32` rejects (`uhmul`, `shmul`, `hor64`) the emitter appends
    nothing: no instruction and no jump to a fault stub. -/
theorem alu32_rejected_emits (ver : Version) (b : CodeBuf) {op : AluOp}
    (h : op = .uhmul ∨ op = .shmul ∨ op = .hor64) (d s : Fin 10) (imm : Int32) (z o : UInt32)
    (w0 w1 : Bool) :
    emitX64Alu32ImmToBuf ver b op d.val.toUInt8 imm z o w0 w1 = b ∧
    emitX64Alu32RegToBuf ver b op d.val.toUInt8 s.val.toUInt8 z o w0 w1 = b := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  have hsm : s.val % 256 < 10 := by omega
  rcases h with rfl | rfl | rfl <;>
    exact ⟨by simp [emitX64Alu32ImmToBuf, emitX64Alu32Imm, reloadWindows, hdm],
      by simp [emitX64Alu32RegToBuf, emitX64Alu32Reg, resolveGuestSrc, reloadWindows, hdm, hsm]⟩

/-- The guest gives the register form of `hor64` a value. -/
theorem eval64_hor64Reg (ver : Version) (x y : UInt64) :
    evalAlu64 ver .hor64 false x y = some (x ||| ((zext32 y) <<< 32)) := rfl

/-- For the register form of `hor64` the emitter appends nothing. -/
theorem alu64RegToBuf_hor64 (b : CodeBuf) (d s : Fin 10) (z o : UInt32) (w0 w1 : Bool) :
    emitX64Alu64RegToBuf b .hor64 d.val.toUInt8 s.val.toUInt8 z o w0 w1 = b := by
  have hdm : ¬ 10 ≤ d.val % 256 := by omega
  have hsm : s.val % 256 < 10 := by omega
  simp [emitX64Alu64RegToBuf, emitX64Alu64Reg, emitX64Alu64RegPure, resolveGuestSrc,
    reloadWindows, hdm, hsm]

/-! ## Division by an immediate zero -/

theorem guest_alu32Imm_trap {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst : Sbpf.Reg} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Imm aop dst imm)
    (hv : evalAlu32 ir.version aop true (st.vm.getReg dst) (sext32To64 imm) = none) :
    stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1,
                   faultKind := divFaultKind32 aop (st.vm.getReg dst) (sext32To64 imm) } := by
  have hv' : evalAlu32 ir.version aop true
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst) (sext32To64 imm) = none := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv']
  rfl

theorem sext32_zero : sext32To64 0 = 0 := by decide

theorem divFaultKind64_zero (aop : AluOp) (x : UInt64) :
    divFaultKind64 aop x 0 = FAULT_DIV_BY_ZERO := by
  have h : ((0 : UInt64) == 0xFFFFFFFFFFFFFFFF) = false := by decide
  cases aop <;> simp [divFaultKind64, h]

theorem divFaultKind32_zero (aop : AluOp) (x : UInt64) :
    divFaultKind32 aop x 0 = FAULT_DIV_BY_ZERO := by
  cases aop <;> simp [divFaultKind32]

theorem eval64_sdivZero (ver : Version) {aop : AluOp} (hs : aop = .sdiv ∨ aop = .smod)
    (x : UInt64) : evalAlu64 ver aop true x 0 = none := by
  rcases hs with rfl | rfl <;> rfl

theorem eval32_divZero (ver : Version) {aop : AluOp} (ht : ¬ NoTrap aop) (x : UInt64) :
    evalAlu32 ver aop true x 0 = none := by
  cases aop <;> first | exact absurd trivial ht | rfl

/-- **A slot that is one jump to a fault stub.** The guest step halts with
    `divByZeroOrOverflow`; the host takes the jump and stands at the stub's first byte with
    every register as before. -/
theorem trap_jmpStub (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid stub : UInt32} {n : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {fk : UInt8}
    (hguest : stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := fk })
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJmpFixup b stub) cb)
    (htid : stub.toNat < offs.size) (hbound : offs[stub.toNat]!.toNat ≤ cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs offs[stub.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := fk } n
      (x64RemapOff cb offs offs[stub.toNat]!.toNat) := by
  obtain ⟨hsite, hEnd⟩ := jmpFixed_final offs ptid hw wf ext htid hbound
  have hfit : x64RemapOff cb offs b.bytes.size + 5 ≤ cb.bytes.size := by
    rw [← hEnd]
    exact Nat.le_trans (x64RemapOff_le_self _ _ _) ext.bytes.1
  have hJlt : x64RemapOff cb offs offs[stub.toNat]!.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self _ _ _) hbound) hsize
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps
    (jmp_either_rel8_or_rel32_spec a.profile ms.1 base _ _ _ _ hat.2 hat.1 hrel.1.1
      (hat.2 _ hj).1 (by omega) hJlt hsite) ms.2
  obtain ⟨hentry, hfr⟩ := faultStubEntry_of_stateAt (fk := fk) hrel hat.2 hst
  exact ⟨mt, 0, hguest, hstep, hentry, hfr⟩

theorem alu64ImmToBuf_szero (ver : Version) (b : CodeBuf) {aop : AluOp}
    (hs : aop = .sdiv ∨ aop = .smod) (d : Fin 10) (zero ovf : UInt32) (w0 w1 : Bool) :
    emitX64Alu64ImmToBuf ver b aop d.val.toUInt8 0 zero ovf w0 w1 = emitJmpFixup b zero := by
  have hdm' : ¬ 10 ≤ d.val % 256 := by omega
  rcases hs with rfl | rfl <;>
    simp [emitX64Alu64ImmToBuf, emitX64Alu64Imm, reloadWindows, hdm', sext32_zero]

theorem alu32ImmToBuf_zero (ver : Version) (b : CodeBuf) {aop : AluOp} (ht : ¬ NoTrap aop)
    (d : Fin 10) (zero ovf : UInt32) (w0 w1 : Bool) :
    emitX64Alu32ImmToBuf ver b aop d.val.toUInt8 0 zero ovf w0 w1 = emitJmpFixup b zero := by
  have hdm' : ¬ 10 ≤ d.val % 256 := by omega
  have h0 : ((0 : Int32).toUInt32 == 0) = true := by decide
  cases aop <;> first
    | exact absurd trivial ht
    | simp [emitX64Alu32ImmToBuf, emitX64Alu32Imm, reloadWindows, hdm', h0]

/-- **64-bit `sdiv`/`smod` by the immediate zero, at the bytes `emitX64Op` emits**: one jump
    to the divide-by-zero stub, and the guest halts with `FAULT_DIV_BY_ZERO`. -/
theorem trap_emitX64Op_alu64Imm_szero (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d : Fin 10} (hs : aop = .sdiv ∨ aop = .smod)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu64Imm aop d.val.toUInt8 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1
      slow redirect).cb cb)
    (htid : (tk.targetOffs.size + tk.targets.skip).toUInt32.toNat < offs.size)
    (hbound : offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat ≤
      cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n
      (x64RemapOff cb offs
        offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat) := by
  have ht : ¬ NoTrap aop := by rcases hs with rfl | rfl <;> exact fun h => h
  rw [hop, emitX64Op_alu64Imm_trap ht, alu64ImmToBuf_szero ir.version b hs d _ _ w0 w1] at ext
  have hguest := guest_alu64Imm_trap (sys := sys) hcu hpc hcold hop
    (by rw [sext32_zero]; exact eval64_sdivZero ir.version hs _)
  rw [sext32_zero, divFaultKind64_zero] at hguest
  exact trap_jmpStub a base hguest hrel hw wf ext htid hbound hsize hj hat

/-- **32-bit `div`/`mod`/`sdiv`/`smod` by the immediate zero, at the bytes `emitX64Op`
    emits**: one jump to the divide-by-zero stub, and the guest halts with
    `FAULT_DIV_BY_ZERO`. -/
theorem trap_emitX64Op_alu32Imm_zero (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {bmax cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Nat} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState} {aop : AluOp}
    {d : Fin 10} (ht : ¬ NoTrap aop)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Imm aop d.val.toUInt8 0)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1
      slow redirect).cb cb)
    (htid : (tk.targetOffs.size + tk.targets.skip).toUInt32.toNat < offs.size)
    (hbound : offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat ≤
      cb.bytes.size)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hj : x64RemapOff cb offs offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n
      (x64RemapOff cb offs
        offs[(tk.targetOffs.size + tk.targets.skip).toUInt32.toNat]!.toNat) := by
  rw [hop, emitX64Op_alu32Imm_trap ht, alu32ImmToBuf_zero ir.version b ht d _ _ w0 w1] at ext
  have hguest := guest_alu32Imm_trap (sys := sys) hcu hpc hcold hop
    (by rw [sext32_zero]; exact eval32_divZero ir.version ht _)
  rw [sext32_zero, divFaultKind32_zero] at hguest
  exact trap_jmpStub a base hguest hrel hw wf ext htid hbound hsize hj hat

#trjitt_verify_axioms RegInsn.exec
#trjitt_verify_axioms x64Spec_regSeq
#trjitt_verify_axioms sim_regSeq
#trjitt_verify_axioms sim_regSeq_quiet
#trjitt_verify_axioms eval32_rejected
#trjitt_verify_axioms alu32Pure_some
#trjitt_verify_axioms immShift32_count
#trjitt_verify_axioms emits_alu32Imm
#trjitt_verify_axioms alu32ImmSeq_val
#trjitt_verify_axioms emits_alu32Reg
#trjitt_verify_axioms alu32RegSeq_val
#trjitt_verify_axioms guest_alu32Imm
#trjitt_verify_axioms guest_alu32Reg
#trjitt_verify_axioms emitX64Op_alu32Imm
#trjitt_verify_axioms emitX64Op_alu32Reg
#trjitt_verify_axioms sliceOp_alu32Imm
#trjitt_verify_axioms sliceOp_alu32Reg
#trjitt_verify_axioms sim_emitX64Op_alu32Imm
#trjitt_verify_axioms sim_emitX64Op_alu32Reg
#trjitt_verify_axioms sim_emitX64Op_coveredAlu32
#trjitt_verify_axioms sliceOp_coveredAlu32
#trjitt_verify_axioms slotSim_coveredAlu32
#trjitt_verify_axioms alu64RegToBuf_reload
#trjitt_verify_axioms sim_emitX64Op_alu64Reg_reload
#trjitt_verify_axioms sext32Seq_run
#trjitt_verify_axioms emits_alu64ImmRest
#trjitt_verify_axioms alu64ImmSeq_val
#trjitt_verify_axioms sim_emitX64Op_alu64Imm_rest
#trjitt_verify_axioms alu64Imm_udivConst_form
#trjitt_verify_axioms sim_emitX64Op_alu64Imm_udivConst
#trjitt_verify_axioms sliceOp_alu64Imm_trap
#trjitt_verify_axioms emitX64Op_alu32Imm_trap
#trjitt_verify_axioms sliceOp_alu32Imm_trap
#trjitt_verify_axioms alu32Imm_udivConst_form
#trjitt_verify_axioms sim_emitX64Op_alu32Imm_udivConst
#trjitt_verify_axioms sim_emitX64Op_coveredAlu64
#trjitt_verify_axioms sliceOp_coveredAlu64
#trjitt_verify_axioms slotSim_coveredAlu64
#trjitt_verify_axioms slotSim_aluLine
#trjitt_verify_axioms alu32_rejected_emits
#trjitt_verify_axioms alu64RegToBuf_hor64
#trjitt_verify_axioms guest_alu32Imm_trap
#trjitt_verify_axioms trap_jmpStub
#trjitt_verify_axioms trap_emitX64Op_alu64Imm_szero
#trjitt_verify_axioms trap_emitX64Op_alu32Imm_zero

end Trjitt.Backend.X64OpSimAlu32
