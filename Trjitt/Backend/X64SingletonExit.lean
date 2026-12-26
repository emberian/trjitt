import Trjitt.Backend.X64SingletonSim
import Trjitt.Backend.X64MemBetween
import Trjitt.Backend.X64ExitLabels

/-!
# The lone-access stub in a compiled program, and its way back to the C caller

`compiled_lone`: every singleton stub a compiled program asked for is where `LoneBound` says, its two
local labels included. `loneTrap_haltRel`: from the stub's fault path the host returns to the C caller in
`HaltRel`, with the fault pc the call site packed and the meter the guest halts with, or out of units.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64SingletonExit

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle (HostCallContract HostLayout HostSide rd64)
open Trjitt.Backend.X64StoreFault (K.mov32mi)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv WinPtr)
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64SingletonLayout Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64XmmProofs

/-! ## The way back -/

/-- `mov dword [base + disp], imm32`. -/
theorem CS.storeImm {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
    {k : Nat} {g : Gprs} {F : List Fact} (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (base : X64Reg)
    (disp : Int32) (imm : UInt32) (l : Loc) (hf : l.Fits a 4) (hin : l.In lo hi c 4)
    (hcl : Clear 4 l F) (hea : g.get base + disp.toBitVec.signExtend 64 = l.addr a)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.mov32mi base disp imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (Trjitt.Emit.X64Encoder.mov32mi base disp imm).length) g
      (.w32 l imm.toBitVec :: F)) := by
  obtain ⟨sp, o, h1, h2, -, h4⟩ := spanPerm_loc (h.env z) hf
  refine h.wrW z l _ hf hin hcl fun mem _ _ _ is => ?_
  have := K.mov32mi is base disp imm _ sp o (h.code z hc) h4 h1 (hea.trans h2) rfl
  rwa [← h2] at this

section Halt

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig} {vmE : VmState} {bias : Nat}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {ir : PackedIrProg}
  {sys : SyscallHandler} {H : HostCallContract ver arch.profile (oracleEnv a) sys} {st : PackedIrState}
  {ms : X64Arch.MachineState} {g : HostSide}

theorem loneArg_pc {pc : UInt32} {refund : Int} (hp : pc < 0x400000) :
    (((loneArg pc refund).setWidth 32) &&& (0x3fffff : Int32).toBitVec).setWidth 64 = BitVec.ofNat 64 pc.toNat := by
  have h := congrArg UInt32.toBitVec (unpack_packColdArgs pc (loneField refund) hp (loneField_lt refund)).1
  rw [UInt32.toBitVec_and] at h
  have e : (loneArg pc refund).setWidth 32 = (packColdArgs pc (loneField refund)).toBitVec := by
    unfold loneArg; simp
  rw [e]
  refine (congrArg (BitVec.setWidth 64) (show _ = pc.toBitVec from h)).trans ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

/-- **From the fault path of a lone access to the C caller.** The guest may have `β` units more than the meter: if it pays the access
    without them, it halted there; if not, it ran out. -/
theorem loneTrap_haltRel {off : UInt32 → Nat} {kF : Nat} {vm' : VmState} {pc span tested ooc epi : UInt32} {refund β : Int} {wr : Bool}
    {bE : CodeBuf} (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hp : pc < 0x400000) (hpc : st.vm.pc = pc.toNat)
    (hcu : 1 ≤ st.vm.cu.toInt) (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hvm : vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1)
    (h : LoneTrap arch H cfg (a.site vmE bias ret thunk) (entryTop a) img ir st ms g vm' (β + 1) (loneArg pc refund) kF)
    (hcode : ItemsAt img off kF (faultItems wr span tested)) (hT : TestedEpiAt img off tested ooc epi bE) :
    ∃ (mt : X64Arch.MachineState) (k : Nat), StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      ((stepPackedIr ir sys st = .halt .accessViolation vm' ∧ 0 ≤ st.vm.cu.toInt - 1 - β ∧
          HaltRel a .accessViolation { vm' with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } mt.1) ∨
        (st.vm.cu.toInt - 1 - β < 0 ∧ HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } mt.1)) := by
  obtain ⟨m1, k1, hg, run1, ⟨HL', hM⟩, hR, hA, hpk⟩ := h
  obtain ⟨v1, v2, v3⟩ := hvm
  have hB := (between_of_memInv (img := img) (k := kF + (alu64ri32 .add rsp 8).length) (n := β + 1) hwf hM hR hA).2
  obtain ⟨p, hp1, hp2, x0⟩ := Between.exitSite (refund := β) hwf hroom himg hB
  have x := exitSite_congr (vm' := vm') x0 v1 v3
  have hr15 : m1.1.cpu.gpr.r15 = BitVec.ofInt 64 (st.vm.cu.toInt - 1 - β) := by
    have e := meter_back st.vm.cu 0 (1 + β)
    rw [Int.zero_add, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Int.add_comm 1 β,
      show st.vm.cu.toInt - (β + 1) = st.vm.cu.toInt - 1 - β by omega] at e
    exact hR.2.trans e
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 16 := ⟨p - 16, by omega⟩
  have hw := hwf.stackRoom
  have z : RunIn arch.profile a img (q + 16) m1.1 := ⟨hwf, x.env, by omega⟩
  have hsp' : m1.1.cpu.gpr.rsp = a.stackBase.add (q + 16) := x.sp
  simp only [faultItems, ItemsAt] at hcode
  obtain ⟨-, c2, c3, c4, c5, c6, c7, c8, -⟩ := hcode
  have hs := CS.start (lo := q) (c := true) z hA.1 (_root_.Trjitt.Backend.X64OpSimCall.ExitSite.ctxFact x)
  have run : ExecReach arch.profile m1.1 (if 0 ≤ st.vm.cu.toInt - 1 - β
      then HaltRel a .accessViolation { vm' with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }
      else HaltRel a .outOfCompute { vm' with cu := 0, pc := 0 }) := by
    krun hs.load z rax rsp frameOffCtx (.stk (q + 16 + 8)) a.ctx (by kmem) (ea_stk (d := 8) hsp' (by decide +kernel) (by omega)) c2 => s2 h2
    krun h2.store z rax ctxOffFaultVaddr rdx (.ctx 0xF8) (show 0xF8 + 8 ≤ 2328 by decide)
      ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c3 => s3 h3
    krun CS.storeImm z h3 rax ctxOffFaultLen span (.ctx 0x100) (show 0x100 + 4 ≤ 2328 by decide)
      ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c4 => s4 h4
    krun CS.storeImm z h4 rax ctxOffFaultKind (if wr then 2 else 1) (.ctx 0x104) (show 0x104 + 4 ≤ 2328 by decide)
      ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c5 => s5 h5
    krun h5.and32 z rcx 0x3fffff c6 => s6 h6
    krun h6.mov32ri z rax ExitCode.accessViolation.toUInt32 c7 => s7 h7
    krun h7.jmp z (off tested) hT.testedIn c8 => s8 h8
    refine epilogueTested_haltRel (vm := vm') hwf x (Nat.le_refl _) h8 (fun i => ?_) rfl hr15 (by omega) ?_ ?_ hT
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
    · exact ⟨fun _ => (by decide +kernel : (ExitCode.accessViolation.toUInt32.toBitVec.setWidth 64).setWidth 32 =
        ExitCode.accessViolation.toUInt32.toBitVec), fun he => by cases he⟩
    · show (((m1.1.cpu.gpr.get rcx).setWidth 32) &&& (0x3fffff : Int32).toBitVec).setWidth 64 = _
      rw [hpk, loneArg_pc hp, v2, hpc]
  obtain ⟨j, t, ht, hh⟩ := of_execReach arch run m1.2
  refine ⟨t, k1 + j, run1.trans (X64Arch.stepN_oracle_of_machine arch H g ht), ?_⟩
  split at hh <;> rename_i hs
  · refine .inl ⟨hg.resolve_right fun hl => ?_, hs, hh⟩
    rw [show m1.1.cpu.gpr.get x64Cu = _ from hr15, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at hl
    omega
  · exact .inr ⟨by omega, haltRel_of_regs hh v1.symm rfl rfl⟩

end Halt

/-! ## The stub's place in a compiled program -/

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan}

/-- The two local labels of the stub, as the emitter binds them. -/
theorem emitSingleton_offs (s : EmitState) (wr : Bool) (span epi low : UInt32) (hs : s.targets.skip = 0)
    (hS : (emitSingleton s wr span epi low).targetOffs.size < 2 ^ 32) :
    s.allocTarget.2.toNat = s.targetOffs.size ∧ s.allocTarget.1.allocTarget.2.toNat = s.targetOffs.size + 1 ∧
    (emitSingleton s wr span epi low).targetOffs.size = s.targetOffs.size + 2 ∧
    (emitSingleton s wr span epi low).targetOffs[s.targetOffs.size]! =
      (loneHit s.cb wr span s.allocTarget.2).bytes.size.toUInt32 ∧
    (emitSingleton s wr span epi low).targetOffs[s.targetOffs.size + 1]! =
      (loneBack s.cb wr low span s.allocTarget.2 s.allocTarget.1.allocTarget.2 (loneHelper s.targets wr)).bytes.size.toUInt32 := by
  obtain ⟨p1, p2, p3, -⟩ := allocTarget_facts s
  obtain ⟨q1, q2, q3, -⟩ := allocTarget_facts s.allocTarget.1
  have c1 := X64DriverWalk.allocTarget_cb s
  have c2 := X64DriverWalk.allocTarget_cb s.allocTarget.1
  rw [p2] at q2 q3
  rw [p1, Array.size_push] at q3
  rw [c1] at c2
  rw [hs, Nat.add_zero] at p3 q3
  rw [p1] at q1
  have zq : s.allocTarget.1.allocTarget.1.targetOffs.size = s.targetOffs.size + 2 := by
    rw [q1, Array.size_push, Array.size_push]
  unfold emitSingleton at hS ⊢
  generalize hq : s.allocTarget.1.allocTarget = q at *
  generalize hp : s.allocTarget = p at *
  obtain ⟨P, miss⟩ := p
  obtain ⟨Q, fault⟩ := q
  dsimp only at hq hS p3 q2 q3 c2 zq ⊢
  rw [hq] at hS ⊢
  dsimp only at hS ⊢
  rw [withCb_tasks, mark_size, withCb_tasks, mark_size, withCb_tasks, zq] at hS
  have em : miss.toNat = s.targetOffs.size := by rw [p3]; exact toUInt32_toNat_of_lt (by omega)
  have ef : fault.toNat = s.targetOffs.size + 1 := by rw [q3]; exact toUInt32_toNat_of_lt (by omega)
  have skQ : Q.targets.skip = 0 := by rw [q2]; exact hs
  refine ⟨em, ef, by rw [withCb_tasks, mark_size, withCb_tasks, mark_size, withCb_tasks, zq], ?_, ?_⟩
  · rw [withCb_tasks, mark_offs _ _ (by rw [withCb_tasks, markTargetHere_targets, withCb_tasks]; exact skQ),
      set!_get!_ne _ (by rw [ef]; omega), withCb_tasks, ← em,
      mark_get (by rw [withCb_tasks]; exact skQ) (by rw [withCb_tasks, zq, em]; omega), X64LayoutProofs.withCb_cb, c2]
    rfl
  · rw [withCb_tasks, ← ef, mark_get (by rw [withCb_tasks, markTargetHere_targets, withCb_tasks]; exact skQ)
      (by rw [withCb_tasks, mark_size, withCb_tasks, zq, ef]; omega), X64LayoutProofs.withCb_cb, markTargetHere_cb, X64LayoutProofs.withCb_cb, c2,
      q2]
    unfold loneBack donePart askPart lowPart loneHit X64WinProbeLayout.lookStub X64WinProbeLayout.foundPart
      X64WinProbeLayout.rowPart X64WinProbeLayout.tagPart loneHelper X64WinProbeLayout.tblOf
    rfl

/-- The id of the translation helper of a load or a store. -/
abbrev helperTid (ir : PackedIrProg) (wr : Bool) : UInt32 := (ir.numSlots + if wr then 2 else 1).toUInt32

/-- **Every singleton stub of a compiled program is bound**, local labels included, behind the code of every
    block and cold stub. -/
theorem compiled_lone (h : DriverFits ir plan) {wr : Bool} {span tid : UInt32}
    (hk : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.singleton wr span]? = some tid) :
    ∃ (bs : CodeBuf) (miss fault : UInt32), Grew (sMid ir (drvInp plan)).1.cb bs ∧
      LoneBound (compileX64CodeBuf ir plan).1 bs (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
        tid miss fault (helperTid ir wr) (ir.numSlots + 20).toUInt32 wr span := by
  obtain ⟨u, U⟩ := compiled_sharedAt h hk
  have hf := fixedIds_lt h
  have L := U.label
  have hsm := U.small
  have hsz := U.size
  have gv := U.grew
  have keep := U.keep
  have ev : sharedNext ir (drvInp plan) (.singleton wr span) tid u =
      emitSingleton (u.markTargetHere tid) wr span (drvTargets ir (drvInp plan)).epilogueTested 256 := rfl
  rw [ev] at L hsm hsz gv keep
  have hsk : (u.markTargetHere tid).targets.skip = 0 := by rw [markTargetHere_targets]; exact U.skip
  obtain ⟨em, ef, ez, om, of'⟩ := emitSingleton_offs (u.markTargetHere tid) wr span _ _ hsk hsm
  have ecb := emitSingleton_cb (u.markTargetHere tid) wr span (drvTargets ir (drvInp plan)).epilogueTested 256
  generalize (u.markTargetHere tid).allocTarget.1.allocTarget.2 = fault at ef of' ecb
  generalize (u.markTargetHere tid).allocTarget.2 = miss at em om of' ecb
  rw [mark_size] at em ef ez om of'
  rw [markTargetHere_cb] at om of' ecb
  rw [markTargetHere_targets, U.targets] at of' ecb
  have eh : loneHelper (drvTargets ir (drvInp plan)) wr = helperTid ir wr := by cases wr <;> rfl
  have ee : (drvTargets ir (drvInp plan)).epilogueTested = (ir.numSlots + 20).toUInt32 := rfl
  rw [eh] at of'
  rw [eh] at ecb
  rw [ecb, ee] at L gv
  have g1 : Grew u.cb (loneHit u.cb wr span miss) := inferInstance
  have g2 : Grew (loneHit u.cb wr span miss) (loneBack u.cb wr 256 span miss fault (helperTid ir wr)) := by
    unfold loneBack; infer_instance
  have g3 : Grew (loneBack u.cb wr 256 span miss fault (helperTid ir wr))
      (loneStub u.cb wr 256 span miss fault (helperTid ir wr) (ir.numSlots + 20).toUInt32) := by
    unfold loneStub; infer_instance
  have hzc := L.ext.bytes.1
  have hB := h.bytes
  have l2 := g2.le; have l3 := g3.le
  have w1 := (g1.ext (by omega) L.wf).2
  have w2 := (g2.ext (by omega) w1).2
  have hbase := U.base
  have Lm := label_front h (i := u.targetOffs.size) w1 (g2.trans g3) gv (by omega)
    (by unfold fixedIds at hbase; omega) (dyn_not_tail hbase) (by rw [keep _ (Nat.le_refl _) (by omega), om])
  have Lf := label_front h (i := u.targetOffs.size + 1) w2 g3 gv (by omega)
    (by unfold fixedIds at hbase; omega) (dyn_not_tail (ir := ir) (plan := plan) (by omega)) (by rw [keep _ (by omega) (by omega), of'])
  have hh : (if wr then 2 else 1) ≤ 20 := by split <;> decide
  have hH := fixedId_lt h hh
  have h0 := fixedId_lt h (show 20 ≤ 20 by decide)
  refine ⟨u.cb, miss, fault, U.front,
    { ext := L.ext, wf := L.wf, tidLt := L.lt, tidAt := L.offset, tidIn := L.inside
      misLt := by rw [em]; exact Lm.lt
      misAt := by rw [em]; exact Lm.offset
      fauLt := by rw [ef]; exact Lf.lt
      fauAt := by rw [ef]; exact Lf.offset
      hlpLt := hH.2
      hlpLe := (compiled_valid h _ hH.2).1
      hlpIn := ?_
      epiLt := h0.2
      epiLe := (compiled_valid h _ h0.2).1 }⟩
  show _ < (compileX64 ir plan).code.size
  unfold helperTid
  rw [hH.1]
  cases wr
  · exact (compiled_translateLoad h).inside
  · exact (compiled_translateStore h).inside

/-- The operations `singletonHeadFits` lets a slice call the stub for, with the guard the planner gave the
    slice and what the slice body emits for the operation. -/
inductive LoneOp (gd : WindowGuardPlan) : IrOpView → (CodeBuf → CodeBuf) → Prop
  | load (w : MemWidth) (d : Fin 10) (base : Sbpf.Reg) (off : Int16) (hb : base.toNat < 11)
      (G : LoneGuard gd w base off false) :
      LoneOp gd (.fastWinLoad 0 w d.val.toUInt8 base off 0) (fun b => emitX64FastWinLoad b 0 w d.val.toUInt8 0)
  | storeReg (w : MemWidth) (base src : Sbpf.Reg) (off : Int16) (hb : base.toNat < 11) (hs : src.toNat < 11)
      (G : LoneGuard gd w base off true) :
      LoneOp gd (.fastWinStoreReg 0 w base src off 0) (fun b => emitX64FastWinStoreReg b 0 w src 0)
  | storeImm (w : MemWidth) (base : Sbpf.Reg) (off : Int16) (imm : Int32) (hb : base.toNat < 11)
      (G : LoneGuard gd w base off true) :
      LoneOp gd (.fastWinStoreImm 0 w base off 0 imm) (fun b => emitX64FastWinStoreImm b 0 w 0 imm)

theorem LoneOp.grew {gd : WindowGuardPlan} {op : IrOpView} {out : CodeBuf → CodeBuf} (h : LoneOp gd op out)
    (b : CodeBuf) : Grew b (out b) := by cases h <;> infer_instance

/-- **A singleton slice's first operation in a compiled program, from joint state to joint state.** The guest
    takes one step and the host is `Live` behind the access; or the guest halts with an access violation and
    the host is back in the C caller; or it is there out of units, where the guest pays the access only with the `β` units the meter
    does not have. `x` is the vector register `saveWindows` copies the pointer to, or 0. The copy is
    the pointer of the guard's window. A load moves nothing in guest memory's layout `HL` and keeps the other vector registers. -/
theorem compiled_lone_live {arch : X64Arch} {a : X64Abi} {vmE : VmState} {bias : Nat}
    {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {sys : SyscallHandler} {HL : HostLayout}
    {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {st : PackedIrState} {ms : X64Arch.MachineState}
    {g : HostSide} (h : DriverFits ir plan) (hS : X64StoreFault.ServesFaults H) (hcfg : plan.cfg = ir.cfg)
    (hg : ir.cfg.enableStackFrameGaps = false) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {gd : WindowGuardPlan} {op : IrOpView} {out : CodeBuf → CodeBuf} {b : CodeBuf} {pc tid : UInt32} {refund β : Int} {x : UInt8}
    (hO : LoneOp gd op out) (hp : pc < 0x400000) (hc : refund.natAbs < 2 ^ 30)
    (hrng : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hx : x.toNat < 16) (hwb : CodeBufFixupsWf b)
    (hk : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.singleton gd.writable gd.span]? = some tid)
    (ext : X64Ext (out (saveBuf (loneSite b gd pc refund tid) x)) (compileX64CodeBuf ir plan).1)
    (hfront : Grew (out (saveBuf (loneSite b gd pc refund tid) x)) (sMid ir (drvInp plan)).1.cb)
    (hpc : st.vm.pc = pc.toNat) (hop : ir.getSlot st.vm.pc = op) (hv : PackedIrStateValid st)
    (hcu : ¬ st.vm.cu ≤ 0) (hin : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hb : X64Boundary ms.1 st (refund + β + 1))
    (hat : X64At arch.profile.feat a.codeBase (compileX64 ir plan).code
      (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size) ms.1)
    (hI : MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st ms.1) :
    (∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), stepPackedIr ir sys st = .cont st' ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧ st'.coldMidBlock = false ∧
      StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      X64Boundary mt.1 st' (refund + β) ∧ X64At arch.profile.feat a.codeBase (compileX64 ir plan).code
        (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
          (out (saveBuf (loneSite b gd pc refund tid) x)).bytes.size) mt.1 ∧
      ∃ HL', MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL' (a.site vmE bias ret thunk) (entryTop a) st' mt.1 ∧
        (x ≠ 0 → WinPtr HL' st.vm.mem (st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt).toNat gd.span.toNat gd.writable
          (xmmLo mt.1 (xreg x))) ∧ (gd.writable = false → HL' = HL ∧ VecKept x ms.1 mt.1)) ∨
    ∃ (vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
      ((stepPackedIr ir sys st = .halt .accessViolation vm' ∧ 0 ≤ st.vm.cu.toInt - 1 - β ∧
          HaltRel a .accessViolation { vm' with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } mt.1) ∨
        (st.vm.cu.toInt - 1 - β < 0 ∧ HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } mt.1)) := by
  obtain ⟨bs, miss, fault, hbs, hB⟩ := compiled_lone h hk
  have I := X64CompiledHelpers.compiled_imageOk (env := oracleEnv a) h hS hcfg hg himg (Nat.le_refl _)
  have gO := hO.grew (saveBuf (loneSite b gd pc refund tid) x)
  have hcu1 : 1 ≤ st.vm.cu.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp hcu)
  have gS : Grew (loneSite b gd pc refund tid) (saveBuf (loneSite b gd pc refund tid) x) := by
    unfold saveBuf; split <;> infer_instance
  have P : LoneAt arch H ir b bs (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable gd pc refund tid miss fault (helperTid ir gd.writable) (ir.numSlots + 20).toUInt32 x :=
    { wf := hwb, cbWf := I.wf, buf := I.buf, len := I.len, size := I.size
      front := (((gS.trans gO).trans hfront).trans hbs).le
      stub := hB, save := hx, pc := hp, ref := hc, gaps := hg }
  have halt : ∀ {vm' : VmState},
      LoneTrap arch H ir.cfg (a.site vmE bias ret thunk) (entryTop a) (compileX64 ir plan).code ir st ms g vm'
        (refund + β + 1 - refund) (loneArg pc refund) (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
          (compileX64CodeBuf ir plan).2[fault.toNat]!.toNat) →
      vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1 →
      ∃ (vm' : VmState) (mt : X64Arch.MachineState) (k : Nat), StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧
        ((stepPackedIr ir sys st = .halt .accessViolation vm' ∧ 0 ≤ st.vm.cu.toInt - 1 - β ∧
            HaltRel a .accessViolation { vm' with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } mt.1) ∨
          (st.vm.cu.toInt - 1 - β < 0 ∧ HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } mt.1)) := fun hT hvm => by
    rw [show refund + β + 1 - refund = β + 1 by omega] at hT
    obtain ⟨-, hF⟩ := loneCode_final (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable)
      hB.wf I.wf I.buf hB.ext hB.misLt hB.misAt hB.fauLt hB.fauAt hB.hlpLt hB.hlpLe hB.epiLt hB.epiLe
    obtain ⟨mt, k, h1, h2⟩ := loneTrap_haltRel hwf hroom himg hp hpc hcu1 hrng hvm hT hF (testedEpi_compiled h)
    exact ⟨_, mt, k, h1, h2⟩
  have done : ∀ {rs : List X64Reg} {vk : Prop} {W : HostLayout → BitVec 64 → Prop} {off' : Nat},
      (gd.writable = false → vk) → (∀ HL' p, W HL' p → WinPtr HL' st.vm.mem
        (st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt).toNat gd.span.toNat gd.writable p) →
      OSlotStep arch H (LoneEff ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a)
        rs x vk W) (compileX64 ir plan).code ir st ms g (refund + β) (st.vm.pc + 1) off' →
      ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), stepPackedIr ir sys st = .cont st' ∧
        st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1 ∧ st'.coldMidBlock = false ∧
        StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧ X64Boundary mt.1 st' (refund + β) ∧
        X64At arch.profile.feat a.codeBase (compileX64 ir plan).code off' mt.1 ∧
        ∃ HL', MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL' (a.site vmE bias ret thunk) (entryTop a) st' mt.1 ∧
        (x ≠ 0 → WinPtr HL' st.vm.mem (st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt).toNat gd.span.toNat gd.writable
          (xmmLo mt.1 (xreg x))) ∧ (gd.writable = false → HL' = HL ∧ VecKept x ms.1 mt.1) := by
    rintro rs vk W off' hV hW ⟨st', mt, k, h1, h2, h3, -, h5, h6, h7, h8, ⟨HL', e1, e2, e3⟩, -, e4, -⟩
    refine ⟨st', mt, k, h1, h2, h3, h5, h6, h7, h8, HL', e1, fun hx => hW _ _ (e3 hx), fun hr => ⟨e2 (hV hr), e4 (hV hr)⟩⟩

  cases hO with
  | load w d base off hbase G =>
    have hT := I.loads
    have WW : ∀ HL' p, WinPtr HL' st.vm.mem (st.vm.getReg base + sextInt64 off.toInt).toNat w.bytes.toNat false p →
        WinPtr HL' st.vm.mem (st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt).toNat gd.span.toNat gd.writable p := fun _ p h => by
      rw [G.base, G.min, G.span, G.wr, minOff_eq, width32]; exact h
    rcases sim_loneLoad (g := g) hbase G P (by have := G.wr; rw [this]; exact hT) hop hv hcu hin hcold hI hb ext hat with r | r
    · exact .inl (done (fun _ => trivial) WW r)
    · exact .inr (halt r ⟨rfl, rfl, rfl⟩)
  | storeReg w base src off hbase hsrc G =>
    have hT := I.stores
    have WW : ∀ HL' p, WinPtr HL' st.vm.mem (st.vm.getReg base + sextInt64 off.toInt).toNat w.bytes.toNat true p →
        WinPtr HL' st.vm.mem (st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt).toNat gd.span.toNat gd.writable p := fun _ p h => by
      rw [G.base, G.min, G.span, G.wr, minOff_eq, width32]; exact h
    rcases sim_loneStoreReg (g := g) hsrc hbase G P (by have := G.wr; rw [this]; exact hT) hop hv hcu hin hcold hI hb ext hat with r | r
    · exact .inl (done (fun h => by rw [G.wr] at h; cases h) WW r)
    · exact .inr (halt r ⟨rfl, rfl, rfl⟩)
  | storeImm w base off imm hbase G =>
    have hT := I.stores
    have WW : ∀ HL' p, WinPtr HL' st.vm.mem (st.vm.getReg base + sextInt64 off.toInt).toNat w.bytes.toNat true p →
        WinPtr HL' st.vm.mem (st.vm.getReg gd.baseReg + sextInt64 gd.minOff.toInt).toNat gd.span.toNat gd.writable p := fun _ p h => by
      rw [G.base, G.min, G.span, G.wr, minOff_eq, width32]; exact h
    rcases sim_loneStoreImm (g := g) hbase G P (by have := G.wr; rw [this]; exact hT) hop hv hcu hin hcold hI hb ext hat with r | r
    · exact .inl (done (fun h => by rw [G.wr] at h; cases h) WW r)
    · exact .inr (halt r ⟨rfl, rfl, rfl⟩)

end Compiled

#trjitt_verify_axioms compiled_lone_live

#trjitt_verify_axioms loneTrap_haltRel
#trjitt_verify_axioms emitSingleton_offs
#trjitt_verify_axioms compiled_lone

end Trjitt.Backend.X64SingletonExit
