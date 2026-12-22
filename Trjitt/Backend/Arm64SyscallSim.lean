import Trjitt.Backend.Arm64SyscallHelper
import Trjitt.Backend.Arm64CallSlot
import Trjitt.Ir.TargetIrWf

/-!
# The ARM64 `callSyscall` slot

`syscall_slot` is the slot over the oracle machine: the call site, the shared helper and the host's
answer. When the handler continues, the host is at the next slot with the new guest state and `MemInv`
holds again, over the regions as the host left them (`arenaOf`): a syscall may move and resize every flat
region but the stack. When the handler halts, the host is at the slot's abort stub, and `syscall_halt`
takes it to the C caller with the exit code the host left in the context.
-/

namespace Trjitt.Backend.Arm64Call

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.X64HostOracle (HostLayout HostSide SideResult flatPtrOff flatLenOff)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xCallDepth xFrameTop sbpfGpr)

variable {ver : Version} {arena : NativeArena} {env : HostEnv} {fixed calls : Bool}
  {fb : BitVec 64} {ret : Nat → BitVec 64} {st st' : PackedIrState} {s t : ArmState}

/-! ## The invariant over moved regions -/

/-- The activation's placement with the flat regions where `L` has them, holding `m`. -/
def arenaOf (arena : NativeArena) (L : HostLayout) (m : GuestMem) : NativeArena :=
  { arena with
    rodataPtr := L.flatPtr .rodata, rodataLen := m.rodata.data.size
    stackPtr := L.flatPtr .stack, stackLen := m.stack.data.size, stackWritable := m.stack.writable
    heapPtr := L.flatPtr .heap, heapLen := m.heap.data.size, heapWritable := m.heap.writable
    inputPtr := L.flatPtr .input, inputLen := m.input.data.size, inputWritable := m.input.writable }

theorem arenaOf_ptr (arena : NativeArena) (L : HostLayout) (m : GuestMem) (rid : MemRegionId) :
    (arenaOf arena L m).regionPtr rid = L.flatPtr rid := by cases rid <;> rfl

/-- **The host answered**: the invariant holds over the regions as they are now, if the native stack from
    the stack pointer up, the frame registers and the guest stack's address are as they were. -/
theorem memInv_rehost (h : MemInv ver arena env fixed calls fb ret st s) {L : HostLayout}
    (hM : HostMem ver env L st'.vm.mem fb.toNat t) (hstk : L.flatPtr .stack = arena.stackPtr)
    (hfr : st'.vm.frames = st.vm.frames)
    (above : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len →
      (x.toNat < fb.toNat ∨ fb.toNat + 160 ≤ x.toNat) → t.mem x = s.mem x)
    (reg : ∀ rn ∈ ([xCtx, xCallDepth, 29#5, 30#5, 31#5] : List (BitVec 5)), r (.GPR rn) t = r (.GPR rn) s)
    (htop : r (.GPR xFrameTop) t = hostFrameTop (arenaOf arena L st'.vm.mem) fixed (st'.vm.getReg 10)) :
    MemInv ver (arenaOf arena L st'.vm.mem) env fixed calls fb ret st' t := by
  have hsr := h.stackRoom
  have htp := h.site.top
  have hsp := h.sp_toNat
  have hroom := h.room
  have hfb := fb.isLt
  have hg := hM.mapped
  have at_frame : ∀ j, j < st.vm.frames.size → (frameAt fb j).toNat = fb.toNat - 64 * (j + 1) :=
    fun j hj => frameAt_nat (by omega)
  have slot : ∀ j, j < st.vm.frames.size → ∀ d, d + 8 ≤ 64 →
      read_mem_bytes 8 (frameAt fb j + BitVec.ofNat 64 d) t =
        read_mem_bytes 8 (frameAt fb j + BitVec.ofNat 64 d) s := by
    intro j hj d hd8
    have ha := at_frame j hj
    refine read_congr (by decide) (fun k hk => above _ ?_ ?_ ?_) <;>
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_nat (by omega)] <;> omega
  obtain ⟨hc, _, hdepth, _, hfp, hsp', hsaved, hlink⟩ := h.inv
  have hx := h.site.ctx
  have ptr : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatPtrOff rid)) t = L.flatPtr rid :=
    fun rid => by rw [hx]; exact hg.flat_ptr rid
  have len : ∀ rid, read_mem_bytes 8 (arena.ctxBase + BitVec.ofNat 64 (flatLenOff rid)) t =
      BitVec.ofNat 64 (getRegion st'.vm.mem rid).data.size := fun rid => by rw [hx]; exact hg.flat_len rid
  have top' : ∀ x, hostFrameTop (arenaOf arena L st'.vm.mem) fixed x = hostFrameTop arena fixed x := by
    intro x
    show L.flatPtr .stack + _ - _ = _
    rw [hstk]; rfl
  refine ⟨?_, ⟨h.site.ctx, h.site.wf, h.site.aligned, h.site.top⟩, by rw [hfr]; exact h.room, L,
    fun rid => (arenaOf_ptr arena L _ rid).symm, hM⟩
  unfold Arm64Rel.Inv
  rw [hfr]
  refine ⟨⟨(reg _ (by simp)).trans hc.1, ptr .rodata, len .rodata, ptr .stack, len .stack, ptr .heap, len .heap,
      ptr .input, len .input⟩,
    ⟨rfl, hg.rodata_ro, hg.flat_sync .rodata, rfl, rfl, hg.flat_sync .stack, rfl, rfl, hg.flat_sync .heap, rfl, rfl,
      hg.flat_sync .input⟩,
    fun hcl => (reg _ (by simp)).trans (hdepth hcl), htop, (reg _ (by simp)).trans hfp, (reg _ (by simp)).trans hsp',
    fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨a6, a7, a8, a9, a10, atop⟩ := hsaved j hj
    have s0 := slot j hj 0 (by omega)
    simp only [BitVec.add_zero] at s0
    exact ⟨s0.trans a6, (slot j hj 8 (by omega)).trans a7, (slot j hj 16 (by omega)).trans a8,
      (slot j hj 24 (by omega)).trans a9, (slot j hj 32 (by omega)).trans a10,
      ((slot j hj 40 (by omega)).trans atop).trans (top' _).symm⟩
  · have hl := hlink j hj
    by_cases hlast : j + 1 = st.vm.frames.size
    · rw [ite_eq_left hlast] at hl ⊢
      exact (reg _ (by simp)).trans hl
    · rw [ite_eq_right hlast] at hl ⊢
      exact (slot (j + 1) (by omega) 48 (by omega)).trans hl

/-! ## The guest -/

/-- The guest state the handler is given. -/
def syscallVm (st : PackedIrState) : VmState := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }

theorem guest_syscall {ir : PackedIrProg} {sys : SyscallHandler} {hash : UInt32}
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) :
    stepPackedIr ir sys st = match sys hash (syscallVm st) with
      | .cont vm' => .cont (PackedIrState.clearWins vm' false)
      | .halt code vm' => .halt code { vm' with pc := st.vm.pc } := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

/-! ## The slot -/

/-- `STP Xa, XZR, [SP, #-16]!`. -/
theorem pushzr {base : BitVec 64} {a : BitVec 5} {i : Nat} (ha : a ≠ 31#5) (hsp : CheckSPAlignment s)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hf : fetch_inst (wordAddr base i) s = some (encodeStp64Pre a 31#5 31#5 (BitVec.ofInt 7 (-2)))) :
    ∃ u, arm64HostMachine.step s u ∧ r .PC u = wordAddr base (i + 1) ∧ r .ERR u = .None ∧ u.program = s.program ∧
      r (.GPR 31#5) u = r (.GPR 31#5) s - 16#64 ∧ (∀ rn, rn ≠ 31#5 → r (.GPR rn) u = r (.GPR rn) s) ∧
      u.mem = (write_mem_bytes 16 (r (.GPR 31#5) s - 16#64) ((0#64 ++ r (.GPR a) s).cast (by decide)) s).mem := by
  have himm : r (.GPR 31#5) s + (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3) = r (.GPR 31#5) s - 16#64 := by
    rw [show (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide, ← BitVec.sub_eq_add_neg]
  have h : stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (w (.GPR 31#5) (r (.GPR 31#5) s - 16#64)
      (write_mem_bytes 16 (r (.GPR 31#5) s - 16#64) ((0#64 ++ r (.GPR a) s).cast (by decide)) s)) := by
    rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr hpc hf (decode_encodeStp64Pre a 31#5 31#5 (BitVec.ofInt 7 (-2)))]
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
      LDST.exec_reg_pair_pre_indexed, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable,
      LDST.reg_pair_operation, ldst_read, read_gpr_zr, read_gpr, write_gpr, ha, hsp, read_pc, hpc, write_pc,
      show ¬lsb 2#2 0 = 1#1 by decide]
    rw [← himm]
    rfl'
  refine ⟨_, h.symm, r_of_w_same.trans (wordAddr_succ _ _), ?_, ?_, ?_, fun rn hn => ?_, ?_⟩
  · simp [r_of_w_different, r_of_write_mem_bytes, herr]
  · simp only [w_program, write_mem_bytes_program]
  · rw [r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by simp), r_of_w_different (by simp [hn]), r_of_write_mem_bytes]
  · rw [ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem]

section Slot
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat}
  {ir : PackedIrProg} {sys : SyscallHandler} {emv : EmitEnv}

local notation "img" => applyArm64Fixups cb offs

/-- **What a syscall slot does.** The handler continues: the guest and the host are at the next slot, the
    host's private guest state is the new one, and the invariant holds over the regions as they are now.
    The handler halts: the host is at the abort stub, with the handler's registers and meter and its exit
    code in the context. -/
def SyscallOutcome (H : HostCallContract ver env sys) (base : BitVec 64) (im : ByteArray) (ir : PackedIrProg)
    (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64) (ret : Nat → BitVec 64)
    (st : PackedIrState) (s : ArmState) (hash : UInt32) (next stub : Nat) : Prop :=
  match sys hash (syscallVm st) with
  | .cont vm' =>
    stepPackedIr ir sys st = .cont (PackedIrState.clearWins vm' false) ∧ vm'.pc = st.vm.pc + 1 ∧ RegsWf vm' ∧
    ∃ k t L, StepN (oracleMachine H) k (s, .of st.vm) (t, .of vm') ∧
      Boundary t (PackedIrState.clearWins vm' false) 0 ∧ AtWord base im next t ∧ L.flatPtr .stack = arena.stackPtr ∧
      MemInv ver (arenaOf arena L vm'.mem) env fixed calls fb ret (PackedIrState.clearWins vm' false) t
  | .halt code vm' =>
    stepPackedIr ir sys st = .halt code { vm' with pc := st.vm.pc } ∧
    ∃ k t g', StepN (oracleMachine H) k (s, .of st.vm) (t, g') ∧
      Boundary t { vm := { vm' with pc := st.vm.pc } } 0 ∧ AtWord base im stub t ∧
      r (.GPR xCtx) t = env.ctx ∧ r (.GPR 29#5) t = fb ∧ env.exitCode t ≠ 0 ∧
      (code ≠ .syscallAbort → env.exitCode t = code.toUInt32.toBitVec) ∧
      ∀ x : BitVec 64, fb.toNat + 160 ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x

/-- **The `callSyscall` slot.** The syscall is the last slot its block pays for, as the verifier's leaders
    make it, so the meter the host sees is exact. -/
theorem syscall_slot (H : HostCallContract ir.version env sys) {hash : UInt32}
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hsys : TargetSyscallWf sys)
    (hsize : st.vm.regs.size = 11) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st 1) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.callSyscall hash)) cb) (hat : AtWord base img i s) {jh jt : Nat}
    (Lh : Link cb offs emv.helperSyscall i (measureOpWords emv st.vm.pc (.callSyscall hash)) jh 25)
    (Lt : Link cb offs (emv.syscallAbortOf st.vm.pc) i (measureOpWords emv st.vm.pc (.callSyscall hash)) jt 18)
    -- the shared helper is where its target resolves to
    (hh : HasWords base jh s (syscallWords ir.version fixed)) (I : MemInv ir.version arena env fixed calls fb ret st s) :
    SyscallOutcome H base img ir arena fixed calls fb ret st s hash
      (i + measureOpWords emv st.vm.pc (.callSyscall hash)) jt := by
  have small := Lh.small
  simp only [emitOpToBuf, measureOpWords] at ext Lh Lt ⊢
  generalize hM : measureMovImm64Words hash.toUInt64 = M at Lh Lt ⊢
  -- the buffers, word by word
  have z1 : (b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))).bytes.size = 4 * (i + 1) := by
    rw [emitArm64Word_size, hsz]; omega
  generalize hb1 : b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))) = b1 at ext z1
  have z2 : (emitMovImm64ToBuf b1 xTmp1 hash.toUInt64).bytes.size = 4 * (i + 1 + M) := by
    rw [emitMovImm64ToBuf_size, z1, hM]; omega
  generalize hb2 : emitMovImm64ToBuf b1 xTmp1 hash.toUInt64 = b2 at ext z2
  unfold emitBlToTarget at ext
  have z3 : (emitFixupWord b2 (encodeBl 0#26) emv.helperSyscall fixupBl26).bytes.size = 4 * (i + 1 + M + 1) := by
    rw [emitFixupWord_size, z2]; omega
  generalize hb3 : emitFixupWord b2 (encodeBl 0#26) emv.helperSyscall fixupBl26 = b3 at ext z3
  have z4 : (b3.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)).bytes.size = 4 * (i + 1 + M + 2) := by
    rw [emitArm64Word_size, z3]; omega
  generalize hb4 : b3.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7) = b4 at ext z4
  simp only [emitCbnzToTarget, ↓reduceIte] at ext
  have hle := ext.bytesPrefix.1
  rw [emitFixupWord_size, z4] at hle
  have x4 : CodeBufExtends b4 cb :=
    (CodeBufExtends.emitFixupWord b4 (encodeCbnz64 xTmp1 0#19) (emv.syscallAbortOf st.vm.pc) fixupCbnz64 (by omega)).trans ext
  have x3 : CodeBufExtends b3 cb := (hb4 ▸ CodeBufExtends.emitArm64Word b3 _).trans x4
  have x2 : CodeBufExtends b2 cb := (hb3 ▸ CodeBufExtends.emitFixupWord b2 _ _ _ (by omega)).trans x3
  have x1 : CodeBufExtends b1 cb := (hb2 ▸ ext_mov b1 _ _).trans x2
  have here : Here base img b i s := ⟨hrel.1, hw, hsz, hat⟩
  have hlt := (r (.GPR 31#5) s).isLt
  have hsr := I.stackRoom
  have htp := I.site.top
  have n16 := sp_sub (s := s) 16 (by omega)
  have hcs := I.site.wf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  -- the link register, the request, the call
  obtain ⟨t1, r1, p1, e1, g1, sp1, o1, m1⟩ := pushzr (a := 30#5) (by decide) I.spAligned hat.2 hrel.1
    (fetch_emitted_word hw hsz (hb1 ▸ x1) hat.1)
  have h1 : Here base img b1 (i + 1) t1 :=
    ⟨e1, hb1 ▸ hw.emitArm64Word _, z1, loadedArm64_of_program_eq hat.1 g1, p1⟩
  obtain ⟨t2, h2, v2⟩ := run_mov (rd := xTmp1) (by decide) hash.toUInt64 h1 (hb2 ▸ x2)
  rw [hM, hb2] at h2
  have s3 := Lh.site h2.here (by omega) (by omega) (by omega)
  obtain ⟨f3, p3, l3⟩ := (Arm64CoreSpecs.stepSpec_bl_patched defaultZoneMap base _ (i + 1 + M) jh s3.lo s3.hi).sound t2 h2.here.err
    ⟨h2.here.at'.2, fetch_fixup s3 (hb3 ▸ x3) h2.here.at'.1⟩
  have r3 := stepN_arm64HostMachine_of_runSteps 1 t2
  generalize runSteps stepi_arm64_ext 1 t2 = t3 at f3 p3 l3 r3
  have pr3 : t3.program = s.program := f3.prog.trans (h2.frame.prog.trans g1)
  have mm3 : t3.mem = t1.mem := f3.mem_eq_of_pure.trans h2.frame.mem_eq_of_pure
  have o3 : ∀ rn, rn ≠ 30#5 → rn ≠ xTmp1 → rn ≠ 31#5 → r (.GPR rn) t3 = r (.GPR rn) s := fun rn n1 n2 n3 =>
    (f3.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm n1))).trans
      ((h2.frame.gpr rn (spares_regBit (Ne.symm n2))).trans (o1 rn n3))
  have sp3 : r (.GPR 31#5) t3 = r (.GPR 31#5) s - 16#64 := f3.sp.trans (h2.frame.sp.trans sp1)
  have mem3 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      t3.mem a = s.mem a := fun a ha =>
    (congrFun mm3 a).trans ((congrFun m1 a).trans (mem_write16_other _ _ _ _ (by omega) (by omega)))
  obtain ⟨L, hp, hL, hg, _, htr⟩ := I.mapped
  have hg3 : GuestMapped ir.version env L (syscallVm st).mem t3 := by
    refine hg.frame (fun sp hsp a h1 h2 => mem3 a ?_) (fun j hj => mem3 _ ?_)
    · have hd := (hg.owned_sep sp hsp).2
      unfold HostSpan.disjoint at hd
      omega
    · rw [I.site.wf.ctx_add (by omega)]; omega
  have a3 : CheckSPAlignment t3 := aligned_sub s I.spAligned t3 (-1) (sp3.trans (sub_ofInt 1 (by decide)))
  have hx : r (.GPR xCtx) s = env.ctx := I.inv.ctx.1.trans I.site.ctx
  have guest3 : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t3 = ((syscallVm st).regs[k.val]!).toBitVec := by
    intro k
    have ne : ∀ k : Fin 11, sbpfGpr k.val ≠ 30#5 ∧ sbpfGpr k.val ≠ xTmp1 ∧ sbpfGpr k.val ≠ 31#5 ∧ k.val.toUInt8.toNat = k.val := by decide
    obtain ⟨n1, n2, n3, n4⟩ := ne k
    rw [o3 _ n1 n2 n3, hrel.2.2 k]
    unfold VmState.getReg
    rw [n4]; rfl
  obtain ⟨k4, t4, g', r4, B⟩ := syscallHelper (vm := syscallVm st) (hash := hash) H base jh fb.toNat fixed t3 p3 f3.err a3
    (fun k hk => fetch_prog pr3 (hh k hk)) I.site.wf hg3
    (htr.congr I.site.wf (fun x h1 h2 => mem3 x (by omega)))
    ((o3 _ (by decide) (by decide) (by decide)).trans hx)
    (congrArg BitVec.toNat ((o3 _ (by decide) (by decide) (by decide)).trans I.inv.fp))
    (by rw [sp3, n16]; omega) (by rw [sp3, n16]; omega) htp guest3
    (by rw [o3 _ (by decide) (by decide) (by decide), hrel.2.1]; exact cu_refund_step st.vm.cu 0 |>.trans (BitVec.sub_zero _))
    (by
      rw [f3.gpr _ (by decide), v2]
      apply BitVec.eq_of_toNat_eq
      have h1 := hash.toNat_lt
      have h2 : hash.toUInt64.toBitVec.toNat = hash.toNat := UInt32.toNat_toUInt64 hash
      rw [BitVec.toNat_setWidth, h2]
      exact Nat.mod_eq_of_lt h1)
  have pr4 : t4.program = s.program := B.prog.trans pr3
  have sp4 : r (.GPR 31#5) t4 = r (.GPR 31#5) s - 16#64 := B.sp.trans sp3
  have loaded4 := loadedArm64_of_program_eq (s' := t4) hat.1 pr4
  have pc4 : r .PC t4 = wordAddr base (i + 1 + M + 1) := by rw [B.pc, l3]
  -- the link register back
  obtain ⟨t5, r5, p5, e5, g5, m5, sp5, l5, o5⟩ := popzr (a := 30#5) (by decide)
    (aligned_sub s I.spAligned t4 (-1) (sp4.trans (sub_ofInt 1 (by decide)))) pc4 B.err
    (fetch_emitted_word (hb3 ▸ h2.here.wf.emitFixupWord _ _ _ s3.fits) z3 (hb4 ▸ x4) loaded4)
  have sp5' : r (.GPR 31#5) t5 = r (.GPR 31#5) s := by rw [sp5, sp4, BitVec.sub_add_cancel]
  have link5 : r (.GPR 30#5) t5 = r (.GPR 30#5) s := by
    rw [l5, sp4, read_congr (s := t1) (by decide) (fun k hk => (B.above _ (by rw [sp3, add_toNat (by omega)]; omega)
        (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega)]; omega)).trans (congrFun mm3 _)),
      read_congr (by decide) (fun k _ => congrFun m1 _), read16_write16_same _ _ _ (by omega)]
    exact pair_lo _ _
  have wf4 : CodeBufFixupsWf b4 := hb4 ▸ (hb3 ▸ h2.here.wf.emitFixupWord _ _ _ s3.fits : CodeBufFixupsWf b3).emitArm64Word _
  have h5 : Here base img b4 (i + 1 + M + 2) t5 := ⟨e5, wf4, z4, loadedArm64_of_program_eq loaded4 g5, p5⟩
  have code5 : r (.GPR xTmp1) t5 = BitVec.setWidth 64 (env.exitCode t4) := (o5 _ (by decide) (by decide)).trans B.code
  -- the branch on the exit code
  have s6 := Lt.site h5 (by omega) (by omega) (by omega)
  obtain ⟨f6, p6⟩ := (Arm64CoreSpecs.stepSpec_cbnz64_patched defaultZoneMap base xTmp1 (by decide) (i + 1 + M + 2) jt s6.lo s6.hi).sound t5 e5
    ⟨p5, fetch_fixup s6 ext h5.at'.1⟩
  have r6 := stepN_arm64HostMachine_of_runSteps 1 t5
  generalize runSteps stepi_arm64_ext 1 t5 = t6 at f6 p6 r6
  rw [code5] at p6
  have all6 : ∀ rn, r (.GPR rn) t6 = r (.GPR rn) t5 := fun rn => f6.gpr rn (by simp)
  have m6 : t6.mem = t4.mem := f6.mem_eq_of_pure.trans m5
  have fld : ∀ o, env.field64 t6 o = env.field64 t4 o := fun o => read_mem_bytes_of_mem_eq m6 _ _
  have ec6 : env.exitCode t6 = env.exitCode t4 := read_mem_bytes_of_mem_eq m6 _ _
  have loaded6 := loadedArm64_of_program_eq h5.at'.1 f6.prog
  have o6 : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t6 = r (.GPR rn) t4 := fun rn n1 n2 => (all6 rn).trans (o5 rn n1 n2)
  have keep6 : ∀ rn ∈ ([xCtx, xCallDepth, 29#5, 30#5, 31#5] : List (BitVec 5)), r (.GPR rn) t6 = r (.GPR rn) s := by
    intro rn hrn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
    rcases hrn with rfl | rfl | rfl | rfl | rfl
    · exact (o6 _ (by decide) (by decide)).trans ((B.gpr _ (by simp)).trans (o3 _ (by decide) (by decide) (by decide)))
    · exact (o6 _ (by decide) (by decide)).trans ((B.gpr _ (by simp)).trans (o3 _ (by decide) (by decide) (by decide)))
    · exact (o6 _ (by decide) (by decide)).trans ((B.gpr _ (by simp)).trans (o3 _ (by decide) (by decide) (by decide)))
    · exact (all6 _).trans link5
    · exact (all6 _).trans sp5'
  have above6 : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len →
      (x.toNat < fb.toNat ∨ fb.toNat + 160 ≤ x.toNat) → t6.mem x = s.mem x := fun x h1 h2 h3 =>
    (congrFun m6 x).trans ((B.above x (by rw [sp3, n16]; omega) h2 h3).trans (mem3 x (.inr h1)))
  obtain ⟨k2, rr2⟩ := h2.run
  have run := ((stepN_oracle H (.of st.vm) (((StepN.succ r1 (.zero _)).trans rr2).trans r3)).trans r4).trans
    (stepN_oracle H g' ((StepN.succ r5 (.zero _)).trans r6))
  have guest := guest_syscall (sys := sys) hop hcu hpc hcold
  have boundary : ∀ {vm' : VmState} {pc' : Nat}, CtxHolds env vm' t4 →
      Boundary t6 { vm := { vm' with pc := pc' } } 0 := by
    intro vm' pc' hc
    refine ⟨f6.err, ?_, fun k => ?_⟩
    · rw [o6 _ (by decide) (by decide), B.cu]
      exact hc.2.trans (BitVec.sub_zero _).symm
    · have ne : ∀ k : Fin 11, sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ 30#5 ∧ k.val.toUInt8.toNat = k.val := by decide
      obtain ⟨n1, n2, n3⟩ := ne k
      rw [o6 _ n1 n2, B.regs k, hc.1 k.val k.isLt]
      show _ = (VmState.getReg { vm' with pc := pc' } k.val.toUInt8).toBitVec
      unfold VmState.getReg
      rw [n3]
  have hres := B.result
  have hside := B.side
  unfold SyscallResult at hres
  unfold SyscallOutcome
  cases hs : sys hash (syscallVm st) with
  | cont vm' =>
    rw [hs] at hres guest
    obtain ⟨hec, hholds, L', hmap, hfix, hstk⟩ := hres
    obtain ⟨hwf', hpc', hfr⟩ := hsys.pcWf hash (syscallVm st) vm' (Nat.le_of_eq hsize.symm) hs
    have hg' : g' = .of vm' := hside vm' hs
    subst hg'
    have hstk' : L'.flatPtr .stack = arena.stackPtr := hstk.trans (hp .stack)
    have p6' : r .PC t6 = wordAddr base (i + (M + 4)) := by
      rw [p6, hec, ite_eq_right (by decide), show i + (M + 4) = i + 1 + M + 2 + 1 by omega]
    refine ⟨guest, hpc', hwf', _, t6, L', run, boundary (pc' := vm'.pc) hholds, ⟨loaded6, p6'⟩, hstk', ?_⟩
    refine memInv_rehost (st' := PackedIrState.clearWins vm' false) I
      ⟨hfix hL, hmap.frame (fun _ _ a _ _ => congrFun m6 a) (fun _ _ => congrFun m6 _),
        (B.tables hmap).congr (fun x _ _ => congrFun m6 x), B.tramp.congr I.site.wf (fun x _ _ => congrFun m6 x)⟩
      hstk' hfr above6 keep6 ?_
    rw [o6 _ (by decide) (by decide), B.top, show env.field64 t4 0x78 = L'.flatPtr .stack from hmap.flat_ptr .stack,
      show env.field64 t4 80 = (vm'.regs[10]!).toBitVec from hholds.1 10 (by decide)]
    rfl
  | halt code vm' =>
    rw [hs] at hres guest
    obtain ⟨hec, hcode, hholds, _⟩ := hres
    refine ⟨guest, _, t6, g', run, boundary hholds, ⟨loaded6, ?_⟩, (keep6 _ (by simp)).trans hx,
      (keep6 _ (by simp)).trans I.inv.fp, by rw [ec6]; exact hec, fun hc => ec6.trans (hcode hc),
      fun x h1 h2 => above6 x (by omega) h2 (.inr h1)⟩
    rw [p6, ite_eq_left (fun h => hec (zext32_eq_zero.mp h))]

/-! ## An aborted syscall, up to the C caller -/

/-- **A handler that halts ends at the C caller**, with its registers, its meter and the slot's pc, and
    with the exit code the host left: the handler's own, or for `syscallAbort` any nonzero word. -/
theorem syscall_halt {ctx sp ra : BitVec 64} {bCom : CodeBuf} {iCom jt : Nat} (E : Arm64FaultPath.Epilogue bCom cb iCom)
    {vm' : VmState} {t : ArmState} (hb : Boundary t { vm := { vm' with pc := st.vm.pc } } 0) (hat : AtWord base img jt t)
    (hx : r (.GPR xCtx) t = ctx) (hf : r (.GPR 29#5) t = fb) (hpc32 : st.vm.pc < 2 ^ 32)
    (S : Arm64FaultPath.StubAt base cb offs ctx t.mem jt iCom st.vm.pc 0 .syscallAbort 0#8)
    (C : Arm64FaultPath.Caller ctx sp ra fb t.mem) :
    ∃ k u, StepN arm64HostMachine k t u ∧
      Arm64FaultPath.HaltWord ctx sp ra (read_mem_bytes 4 (ctx + 96#64) t) { vm' with pc := st.vm.pc } u := by
  obtain ⟨bs, bh, idx, helper, ft, ep, jh, jd, w1, p1, x1, L1, w2, p2, x2, site, L2, En, hi, ap⟩ := S.stub
  obtain ⟨k1, u, hk1, hau, hu, hx1, hr, hmu⟩ := Arm64FaultPath.stub_jump ⟨hb.1, w1, p1, hat⟩ x1 L1
  obtain ⟨k2, v, hk2, hh⟩ := Arm64FaultPath.abort_halt (vm := { vm' with pc := st.vm.pc }) (refund := 0#16) E ⟨hu, w2, p2, hau⟩ x2 site L2 hpc32
    ⟨hu, (hr _ (by decide)).trans hb.2.1, fun j => (hr _ (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 j.isLt)).trans (hb.2.2 j)⟩
    ((hr _ (by decide)).trans hx) ((hr _ (by decide)).trans hf) (by rw [hmu]; exact C) hx1
    (by rw [hmu]) (by rw [hmu]; exact En) hi ap
  rw [← read_state] at hh
  exact ⟨_, v, hk1.trans hk2, hh⟩

end Slot

#trjitt_verify_axioms memInv_rehost
#trjitt_verify_axioms guest_syscall
#trjitt_verify_axioms pushzr
#trjitt_verify_axioms syscall_slot
#trjitt_verify_axioms syscall_halt

end Trjitt.Backend.Arm64Call
