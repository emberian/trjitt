import Trjitt.Backend.X64MemBetween
import Trjitt.Backend.X64OpSimSyscall
import Trjitt.Backend.Arm64ProgramSlots

/-!
# What the two shared fault dispatchers put in the context

These results start at a fault stub. The x86-64 stub uses a descriptor
and the address already at +0xF8. The ARM64 stub uses its table entry
and two scratch registers. The proofs follow the instruction sequences
of `faultStub_to_tested` and `Stopped.halts`, keeping the fields to the
end of the epilogue.
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved.Fault

open Trjitt.Sbpf Trjitt.Backend

structure Fields where
  vaddr : UInt64
  len   : UInt32
  kind  : UInt32
  deriving DecidableEq

def Fields.ofVm (v : VmState) : Fields := ⟨v.faultVaddr, v.faultLen, v.faultKind.toUInt32⟩

open X64Adequacy in
def readX64 (a : X64Abi) (s : ZellicX86.State) : Fields :=
  ⟨.ofBitVec (load64 s.proc.mm.mem (a.ctx.add 0xF8)),
   .ofBitVec (load32 s.proc.mm.mem (a.ctx.add 0x100)),
   .ofBitVec (load32 s.proc.mm.mem (a.ctx.add 0x104))⟩

def readArm64 (ctx : BitVec 64) (s : ArmState) : Fields :=
  ⟨.ofBitVec (read_mem_bytes 8 (ctx + 0xF8#64) s),
   .ofBitVec (read_mem_bytes 4 (ctx + 0x100#64) s),
   .ofBitVec (read_mem_bytes 4 (ctx + 0x104#64) s)⟩

end Trjitt.ExportsProved.Fault

namespace Trjitt.Backend.X64Adequacy

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs

/-- Strengthen `X64EntryExit.epilogue_run`. The same instruction sequence
    gives `EpiDone` before the return. Retain its exact exit word. -/
theorem epilogue_word (prof : Profile) (a : X64Abi) (img : ByteArray) (b : CodeBuf)
    (off : Nat) (ec : ExitCode) (vm : VmState) (spOff : Nat) (s : State)
    (hwf : AbiWf a)
    (hem : EmittedAt b (emitX64EpilogueCommon b) img off)
    (hrip : s.cpu.rip = a.codeBase.add off)
    (hpre : EpilogueEntry prof a img ec vm spOff s) :
    ExecSteps prof 25 s (fun t => HaltRel a ec vm t ∧ CtxOnly a s.proc.mm.mem t.proc.mm.mem ∧
      readExitCode a t = UInt32.ofBitVec ((s.cpu.gpr.get rax).setWidth 32)) := by
  have hsl := slicesAt_of_flatten img epilogueInsns off
    (hem.to_sliceAt (emitX64EpilogueCommon_bytes b)).1
  simp only [epilogueInsns, SlicesAt] at hsl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, -⟩ := hsl
  have hD := hwf.stackRoom
  have hfit := hpre.spFits
  have hW : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = finalWord vm i.val := fun i =>
    (hpre.regs i).trans (finalWord_lt vm (by have := i.isLt; omega)).symm
  have hW0 : s.cpu.gpr.get rbx = finalWord vm 0 := hW ⟨0, by decide⟩
  have hW1 : s.cpu.gpr.get rdi = finalWord vm 1 := hW ⟨1, by decide⟩
  have hW2 : s.cpu.gpr.get rsi = finalWord vm 2 := hW ⟨2, by decide⟩
  have hW3 : s.cpu.gpr.get r8 = finalWord vm 3 := hW ⟨3, by decide⟩
  have hW4 : s.cpu.gpr.get r9 = finalWord vm 4 := hW ⟨4, by decide⟩
  have hW5 : s.cpu.gpr.get r10 = finalWord vm 5 := hW ⟨5, by decide⟩
  have hW6 : s.cpu.gpr.get r11 = finalWord vm 6 := hW ⟨6, by decide⟩
  have hW7 : s.cpu.gpr.get r12 = finalWord vm 7 := hW ⟨7, by decide⟩
  have hW8 : s.cpu.gpr.get r13 = finalWord vm 8 := hW ⟨8, by decide⟩
  have hW9 : s.cpu.gpr.get r14 = finalWord vm 9 := hW ⟨9, by decide⟩
  have hsp : ∀ (d : Int32) (k : Nat), d.toBitVec.signExtend 64 = BitVec.ofNat 64 k →
      s.cpu.gpr.get rsp + d.toBitVec.signExtend 64 = a.stackBase.add (spOff + k) := fun d k hd => by
    rw [hpre.sp]; exact addr_add_sext _ _ d k hd
  have h0 : Inv prof a img (EpiMem a s.proc.mm.mem (finalWord vm) 0) s.cpu.gpr off s :=
    ⟨hpre.env, hrip, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ => rfl⟩
  refine ExecSteps.trans (n1 := 1) (n2 := 24)
    (h0.loadStack rdx frameOffCtx (spOff + 8) a.ctx
      (fun m hm => (hm.2.load hwf _ (by omega)).trans hpre.slotCtx) c1
      (hsp frameOffCtx 8 (by decide)) (by omega)) fun s1 h1 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 23)
    (h1.storeCtx hwf rdx 0 rbx (8 * 0) (EpiMem a s.proc.mm.mem (finalWord vm) 1)
      (EpiMem.storeWord hwf (by decide) _ hW0) c2
      (ctx_ea a.ctx 0 (8 * 0) (by decide)) (by decide)) fun s2 h2 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 22)
    (h2.storeCtx hwf rdx 8 rdi (8 * 1) (EpiMem a s.proc.mm.mem (finalWord vm) 2)
      (EpiMem.storeWord hwf (by decide) _ hW1) c3
      (ctx_ea a.ctx 8 (8 * 1) (by decide)) (by decide)) fun s3 h3 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 21)
    (h3.storeCtx hwf rdx 16 rsi (8 * 2) (EpiMem a s.proc.mm.mem (finalWord vm) 3)
      (EpiMem.storeWord hwf (by decide) _ hW2) c4
      (ctx_ea a.ctx 16 (8 * 2) (by decide)) (by decide)) fun s4 h4 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 20)
    (h4.storeCtx hwf rdx 24 r8 (8 * 3) (EpiMem a s.proc.mm.mem (finalWord vm) 4)
      (EpiMem.storeWord hwf (by decide) _ hW3) c5
      (ctx_ea a.ctx 24 (8 * 3) (by decide)) (by decide)) fun s5 h5 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 19)
    (h5.storeCtx hwf rdx 32 r9 (8 * 4) (EpiMem a s.proc.mm.mem (finalWord vm) 5)
      (EpiMem.storeWord hwf (by decide) _ hW4) c6
      (ctx_ea a.ctx 32 (8 * 4) (by decide)) (by decide)) fun s6 h6 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 18)
    (h6.storeCtx hwf rdx 40 r10 (8 * 5) (EpiMem a s.proc.mm.mem (finalWord vm) 6)
      (EpiMem.storeWord hwf (by decide) _ hW5) c7
      (ctx_ea a.ctx 40 (8 * 5) (by decide)) (by decide)) fun s7 h7 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 17)
    (h7.storeCtx hwf rdx 48 r11 (8 * 6) (EpiMem a s.proc.mm.mem (finalWord vm) 7)
      (EpiMem.storeWord hwf (by decide) _ hW6) c8
      (ctx_ea a.ctx 48 (8 * 6) (by decide)) (by decide)) fun s8 h8 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 16)
    (h8.storeCtx hwf rdx 56 r12 (8 * 7) (EpiMem a s.proc.mm.mem (finalWord vm) 8)
      (EpiMem.storeWord hwf (by decide) _ hW7) c9
      (ctx_ea a.ctx 56 (8 * 7) (by decide)) (by decide)) fun s9 h9 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 15)
    (h9.storeCtx hwf rdx 64 r13 (8 * 8) (EpiMem a s.proc.mm.mem (finalWord vm) 9)
      (EpiMem.storeWord hwf (by decide) _ hW8) c10
      (ctx_ea a.ctx 64 (8 * 8) (by decide)) (by decide)) fun s10 h10 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 14)
    (h10.storeCtx hwf rdx 72 r14 (8 * 9) (EpiMem a s.proc.mm.mem (finalWord vm) 10)
      (EpiMem.storeWord hwf (by decide) _ hW9) c11
      (ctx_ea a.ctx 72 (8 * 9) (by decide)) (by decide)) fun s11 h11 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 13)
    (h11.loadStack r8 frameOffGuestR10 (spOff + 32) (vm.getReg 10).toBitVec
      (fun m hm => (hm.2.load hwf _ (by omega)).trans hpre.slotR10) c12
      (hsp frameOffGuestR10 32 (by decide)) (by omega)) fun s12 h12 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 12)
    (h12.storeCtx hwf rdx 80 r8 (8 * 10) (EpiMem a s.proc.mm.mem (finalWord vm) 11)
      (EpiMem.storeWord hwf (by decide) _ (finalWord_lt vm (by decide : 10 < 11)).symm) c13
      (ctx_ea a.ctx 80 (8 * 10) (by decide)) (by decide)) fun s13 h13 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 11)
    (h13.storeCtx hwf rdx ctxOffCu r15 (8 * 11) (EpiMem a s.proc.mm.mem (finalWord vm) 12)
      (EpiMem.storeWord hwf (by decide) _ (hpre.cu.trans (finalWord_cu vm).symm)) c14
      (ctx_ea a.ctx ctxOffCu (8 * 11) (by decide)) (by decide)) fun s14 h14 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 10)
    (h14.storeCtx32 hwf rdx ctxOffExitCode rax 96
      (EpiExit a s.proc.mm.mem (finalWord vm) ((s.cpu.gpr.get rax).setWidth 32))
      (EpiMem.storeExit hwf _) c15
      (ctx_ea a.ctx ctxOffExitCode 96 (by decide)) (by decide)) fun s15 h15 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 9)
    (h15.storeCtx hwf rdx ctxOffHaltPc rcx 192
      (EpiDone a s.proc.mm.mem (finalWord vm) ((s.cpu.gpr.get rax).setWidth 32)
        (s.cpu.gpr.get rcx))
      (EpiExit.storeHaltPc hwf _) c16
      (ctx_ea a.ctx ctxOffHaltPc 192 (by decide)) (by decide)) fun s16 h16 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 8)
    (h16.loadStack rsp frameOffEntryRsp (spOff + 48) (a.stackBase.add (a.stackDepth - 264))
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.slotEntry) c17
      (hsp frameOffEntryRsp 48 (by decide)) (by omega)) fun s17 h17 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 7)
    (h17.alu64ri32 .add (by decide) rsp entryFrameBytes (a.stackBase.add (a.stackDepth - 48))
      ((addr_add_sext a.stackBase (a.stackDepth - 264) entryFrameBytes 216 (by decide)).trans
        (congrArg (Addr.add a.stackBase) (by omega))) c18) fun s18 h18 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 6)
    (h18.pop r15 (a.stackDepth - 48) a.saved.r15
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r15) c19
      rfl (by omega)) fun s19 h19 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 5)
    (h19.pop r14 (a.stackDepth - 40) a.saved.r14
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r14) c20
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 48 + 8 = a.stackDepth - 40)) (by omega)) fun s20 h20 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (h20.pop r13 (a.stackDepth - 32) a.saved.r13
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r13) c21
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 40 + 8 = a.stackDepth - 32)) (by omega)) fun s21 h21 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (h21.pop r12 (a.stackDepth - 24) a.saved.r12
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r12) c22
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 32 + 8 = a.stackDepth - 24)) (by omega)) fun s22 h22 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (h22.pop rbp (a.stackDepth - 16) a.saved.rbp
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.rbp) c23
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 24 + 8 = a.stackDepth - 16)) (by omega)) fun s23 h23 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (h23.pop rbx (a.stackDepth - 8) a.saved.rbx
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.rbx) c24
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 16 + 8 = a.stackDepth - 8)) (by omega)) fun s24 h24 => ?_
  obtain ⟨henv, hrip24, hgpr, hmem⟩ := h24
  have hret : ofBytesLE 64 (readBytes s24.proc.mm.mem (Addr.add a.stackSpan.base a.stackDepth) 8) =
      a.retAddr := (hmem.2.1.load hwf _ (by omega)).trans hpre.saved.ret
  refine (step_ret prof s24 a.stackSpan a.stackDepth henv.tf henv.ac henv.shstk henv.stackR
    (Nat.le_refl _)
    (by rw [hgpr]; exact congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 8 + 8 = a.stackDepth))
    (by rw [hret]; exact canonical_of_lt _ _ hwf.retCanon)
    (by rw [hrip24]; exact bytesAt_of_sliceAt_x64 henv.loaded c25)).mono fun s25 hst => ?_
  have hm25 : s25.proc.mm.mem = s24.proc.mm.mem := by rw [hst.proc_eq]
  refine ⟨?_, by rw [hm25]; exact hmem.2.1, ?_⟩
  rotate_left
  · unfold readExitCode
    rw [hm25, hmem.2.2.1]
  exact {
    rip := hst.rip_eq.trans hret
    rsp := by
      rw [hst.gprs_eq, gprs_get_set_self]
      exact (addr_add_add a.stackBase a.stackDepth 8).symm
    rbx := by rw [hst.gprs_eq, hgpr]; rfl
    rbp := by rw [hst.gprs_eq, hgpr]; rfl
    r12 := by rw [hst.gprs_eq, hgpr]; rfl
    r13 := by rw [hst.gprs_eq, hgpr]; rfl
    r14 := by rw [hst.gprs_eq, hgpr]; rfl
    r15 := by rw [hst.gprs_eq, hgpr]; rfl
    regs := fun k hk => by
      rw [hm25]; exact (hmem.1 k (by omega)).trans (finalWord_lt vm hk)
    cu := by rw [hm25]; exact (hmem.1 11 (by decide)).trans (finalWord_cu vm)
    exit := by rw [hm25, hmem.2.2.1]; exact hpre.exit
    haltPc := by rw [hm25]; exact hmem.2.2.2.trans hpre.haltPc }

/-- At the abort branch of the x86-64 trampoline the concrete callback
    word has been reloaded into eax. This keeps it, even for words outside
    the enumeration of guest exit codes. -/
theorem epilogue_abort {prof : Profile} {a : X64Abi} {img : ByteArray} {b : CodeBuf}
    {off : Nat} {vm : VmState} {spOff : Nat} {s callback : State}
    (hwf : AbiWf a) (hem : EmittedAt b (emitX64EpilogueCommon b) img off)
    (hrip : s.cpu.rip = a.codeBase.add off)
    (hpre : EpilogueEntry prof a img .syscallAbort vm spOff s)
    (reload : s.cpu.gpr.get rax = (load32 callback.proc.mm.mem (a.ctx.add 0x60)).setWidth 64) :
    ExecSteps prof 25 s (fun t => HaltRel a .syscallAbort vm t ∧ readExitCode a t = readExitCode a callback) := by
  apply (epilogue_word prof a img b off _ vm spOff s hwf hem hrip hpre).mono
  rintro t ⟨halt, _, hexit⟩
  refine ⟨halt, hexit.trans ?_⟩
  rw [reload]
  unfold readExitCode
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

#trjitt_verify_axioms epilogue_abort

end Trjitt.Backend.X64Adequacy

namespace Trjitt.Backend.X64OpSimCall

open Trjitt.ExportsProved.Fault
open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)


variable {prof : Profile} {a : X64Abi} {img : ByteArray}

/-- The epilogue touches neither the fault address nor the width nor the kind. -/
theorem fields_kept {s t : State} (hwf : AbiWf a) (h : CtxOnly a s.proc.mm.mem t.proc.mm.mem) :
    readX64 a t = readX64 a s := by
  have same : ∀ d n, 248 ≤ d → d + n ≤ 264 →
      readBytes t.proc.mm.mem (a.ctx.add d) n = readBytes s.proc.mm.mem (a.ctx.add d) n := by
    intro d n lo hi
    have := hwf.ctx_lt
    apply readBytes_congr
    intro k hk
    rw [addr_add_add]
    have e := addr_add_toNat a.ctx (d + k) (by omega)
    exact h _ (by omega) (by omega)
  unfold readX64 load64 load32
  rw [same 248 8 (by decide) (by decide), same 256 4 (by decide) (by decide), same 260 4 (by decide) (by decide)]

/-- Word values after unpacking the last descriptor byte. -/
def dispatched (addr : UInt64) (aux : UInt8) : Fields :=
  ⟨addr, .ofBitVec ((aux.toBitVec &&& 15#8).setWidth 32), .ofBitVec ((aux.toBitVec >>> 4).setWidth 32)⟩

private theorem dispatched_of_held {s : State} {aux : UInt8} {v : BitVec 64} {F : List Fact}
    (held : Held a s.proc.mm.mem F)
    (addr : Fact.w64 (.ctx 248) v ∈ F)
    (len : Fact.w32 (.ctx 256) ((((aux.toBitVec.setWidth 64).setWidth 32 &&& 15#32).setWidth 64).setWidth 32) ∈ F)
    (kind : Fact.w32 (.ctx 260) ((((aux.toBitVec.setWidth 64).setWidth 32 >>> 4).setWidth 64).setWidth 32) ∈ F) :
    readX64 a s = dispatched (.ofBitVec v) aux := by
  have hv : load64 s.proc.mm.mem (a.ctx.add 248) = v := (held _ addr).2
  have hl : load32 s.proc.mm.mem (a.ctx.add 256) = (((aux.toBitVec.setWidth 64).setWidth 32 &&& 15#32).setWidth 64).setWidth 32 := (held _ len).2
  have hk : load32 s.proc.mm.mem (a.ctx.add 260) = (((aux.toBitVec.setWidth 64).setWidth 32 >>> 4).setWidth 64).setWidth 32 := (held _ kind).2
  unfold readX64 dispatched
  rw [hv, hl, hk]
  have l : ∀ b : BitVec 8, (((b.setWidth 64).setWidth 32 &&& 15#32).setWidth 64).setWidth 32 = (b &&& 15#8).setWidth 32 := by decide
  have k : ∀ b : BitVec 8, (((b.setWidth 64).setWidth 32 >>> 4).setWidth 64).setWidth 32 = (b >>> 4).setWidth 32 := by decide
  rw [l, k]

set_option maxHeartbeats 800000 in
/-- A funded x86-64 fault. The slot supplies the address and the descriptor
    supplies the length and kind. All three reach the caller unchanged. -/
theorem faultStub_fields {vm : VmState} {ec : ExitCode} {refund : Int} {p kF : Nat} {s0 : State}
    {off : UInt32 → Nat} {refundHigh idx shared table tested ooc epi haltPc : UInt32} {lo16 : UInt16}
    {aux : UInt8} {bE : CodeBuf} (hwf : AbiWf a)
    (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h0 : ExitSite prof a img vm refund p s0) (hp : 16 ≤ p) (hpD : p + 104 ≤ a.stackDepth)
    (hrip : s0.cpu.rip = a.codeBase.add kF)
    (hsum : RefundSplit lo16 refundHigh refund)
    (hcu0 : 0 ≤ vm.cu.toInt)
    (hec : ec ≠ .syscallAbort) (hpc : vm.pc = haltPc.toNat)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table tested))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (fun t => HaltRel a ec vm t ∧
      readX64 a t = dispatched (readX64 a s0).vaddr aux) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 16 := ⟨p - 16, by omega⟩
  have z : RunIn prof a img (q + 16) s0 := ⟨hwf, h0.env, by omega⟩
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add (q + 16) := h0.sp
  have hF : Held a s0.proc.mm.mem [.w64 (.stk (q + 24)) a.ctx,
      .w64 (.ctx 248) (load64 s0.proc.mm.mem (a.ctx.add 248))] := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨show q + 24 + 8 ≤ _ by omega, h0.slotCtx⟩
    · obtain rfl := List.mem_singleton.mp hf
      exact ⟨show 248 + 8 ≤ 2328 by decide, rfl⟩
  have hs := CS.start (lo := q) (c := true) z hrip hF
  obtain ⟨b1, b2⟩ := itemsAt_append.mp hstub
  obtain ⟨b2, b3, -⟩ := b2
  simp only [faultSharedItems, ItemsAt] at hsh
  obtain ⟨c1, c2, c3, c4, c4s, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, -⟩ := hsh
  unfold descBytes at hdesc
  rw [List.map_append, List.map_append] at hdesc
  have hd12 := hdesc.append_left
  have hd3 := hdesc.append_right
  have hd1 := hd12.append_left
  have hd2 := hd12.append_right
  have hd4 := hd3.append_right (xs := [byteToU8 ec.toUInt32.toUInt8.toBitVec])
    (ys := [byteToU8 aux.toBitVec])
  have hd3 := hd3.append_left (xs := [byteToU8 ec.toUInt32.toUInt8.toBitVec])
    (ys := [byteToU8 aux.toBitVec])
  simp only [List.length_append, List.length_map, zellicX86_toBytesLE_length, List.length_singleton]
    at hd2 hd3 hd4
  kruns hs.optAdd z _ x64Cu _ (fun hz => by
    have h0 : refundHigh = 0 := by simpa using hz
    subst h0; decide +kernel) b1 => s1 h1
  krun h1.mov32ri z rax idx b2 => s2 h2
  krun h2.jmp z (off shared) hshared b3 => s3 h3
  krun h3.leaRip z rdx (Or.inl rfl) (off table) htable c1 => s4 h4
  krun h4.leaSib z rdx rdx rax ⟨3, by decide⟩ 0 (by decide) c2 => s5 h5
  have ed : a.codeBase.add (off table) + idx.toBitVec.setWidth 64 * BitVec.ofNat 64 (2 ^ 3) +
      (0 : Int32).toBitVec.signExtend 64 = a.codeBase.add (off table + 8 * idx.toNat) :=
    X64OpSimFault.lea_desc _ _ _
  rw [ed] at h5
  have ea : ∀ (disp : Int32) (d : Nat), disp.toBitVec.signExtend 64 = BitVec.ofNat 64 d →
      a.codeBase.add (off table + 8 * idx.toNat) + disp.toBitVec.signExtend 64 =
        a.codeBase.add (off table + 8 * idx.toNat + d) := by
    intro disp d hd
    rw [hd]; exact addr_add_add _ _ _
  krun h5.loadImg32 z hR rcx rdx 0 (off table + 8 * idx.toNat) haltPc.toBitVec hd1
    (ea 0 0 (by decide +kernel)) c3 => s6 h6
  krun h6.loadImg16 z hR rax rdx 4 (off table + 8 * idx.toNat + 4) lo16.toBitVec hd2
    (ea 4 4 (by decide +kernel)) c4 => s7 h7
  krun h7.movsx16_64 z rax rax c4s => s7b h7b
  krun h7b.addrr z r15 rax c5 => s8 h8
  krun h8.loadImg8 z hR rax rdx 7 (off table + 8 * idx.toNat + 7) aux.toBitVec
    (by have := hd4; exact this) (ea 7 7 (by decide +kernel)) c6 => s9 h9
  krun h9.push z rdx (q + 8) hsp' (by omega) (by omega) (by kclear) c7 => s10 h10
  krun h10.load z rdx rsp 16 (.stk (q + 24)) a.ctx (by kmem) (eas 16) c8 => s11 h11
  krun h11.push z rax q rfl (by omega) (by omega) (by kclear) c9 => s12 h12
  krun h12.and32 z rax 0x0F c10 => s13 h13
  krun h13.storeW z rdx 0x100 rax (.ctx 0x100) (show 0x100 + 4 ≤ 2328 by decide)
    ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c11 => s14 h14
  krun h14.pop z rax q _ (by kmem) rfl c12 => s15 h15
  krun h15.shr32 z rax 4 (by decide) (by decide) c13 => s16 h16
  krun h16.storeW z rdx 0x104 rax (.ctx 0x104) (show 0x104 + 4 ≤ 2328 by decide)
    ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c14 => s17 h17
  krun h17.pop z rdx (q + 8) _ (by kmem) rfl c15 => s18 h18
  krun h18.loadImg8 z hR rax rdx 6 (off table + 8 * idx.toNat + 6) ec.toUInt32.toUInt8.toBitVec
    (by have := hd3; exact this) (ea 6 6 (by decide +kernel)) c16 => s19 h19
  krun h19.jmp z (off tested) hT.testedIn c17 => s20 h20
  have hecu : s0.cpu.gpr.r15 + (Int32.ofUInt32 refundHigh).toBitVec.signExtend 64 +
      ((lo16.toBitVec.setWidth 64).setWidth 16).signExtend 64 = vm.cu.toBitVec := by
    have h16 : (lo16.toBitVec.setWidth 64).setWidth 16 = lo16.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      have := lo16.toBitVec.isLt
      simp only [BitVec.toNat_setWidth]
      omega
    rw [h16, BitVec.add_assoc, hsum, show s0.cpu.gpr.r15 = _ from h0.cu, BitVec.sub_add_cancel]
  have te := hT.testItems
  simp only [epilogueTestItems, ItemsAt] at te
  obtain ⟨t1, t2, -⟩ := te
  kruns ExecReach.of_steps (h20.testJge_t z x64Cu (off epi) hT.epiIn t1 t2 (by
    change (s0.cpu.gpr.r15 + (Int32.ofUInt32 refundHigh).toBitVec.signExtend 64 +
      ((lo16.toBitVec.setWidth 64).setWidth 16).signExtend 64).msb = false
    rw [hecu, BitVec.msb_eq_toInt]; exact decide_eq_false (Int.not_lt.mpr hcu0))) => u hu
  have fields : readX64 a u = dispatched (readX64 a s0).vaddr aux :=
    dispatched_of_held (aux := aux) (v := load64 s0.proc.mm.mem (a.ctx.add 248)) hu.held (by kmem) (by kmem) (by kmem)
  have entry : EpilogueEntry prof a img ec vm (q + 16) u := by
    refine epilogueEntry_of_run_cu hwf h0 (Nat.le_refl _) hu ?_ hecu hsp'.symm ?_ ?_
    · intro i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
    · refine ⟨fun _ => ?_, fun he => absurd he hec⟩
      cases ec <;> rfl
    · rw [hpc]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rfl
  exact ExecReach.of_steps ((epilogue_run prof a img bE (off epi) ec vm (q + 16) u hwf hT.epiAt hu.rip entry).mono
    fun t ht => ⟨ht.1, (fields_kept (s := u) (t := t) hwf ht.2).trans fields⟩)

#trjitt_verify_axioms faultStub_fields

end Trjitt.Backend.X64OpSimCall

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {base sp ra fb : BitVec 64}

/-- The stub preserves both scratch registers used as fault arguments. -/
theorem Stopped.halts_fields {vm : VmState} {n q : Nat} {t : ArmState} (h : Stopped ir plan env base sp ra fb vm n q t) (hwf : EnvWf env)
    {code : ExitCode} {aux : BitVec 8} (hcode : code ≠ .syscallAbort) (hn : n < 65536) (hpc : vm.pc < 2 ^ 32) {bCom : CodeBuf} {iCom : Nat}
    (E : Epilogue bCom (fin ir plan).1 iCom) (S : StubHere base (fin ir plan).1 (fin ir plan).2 env q iCom vm.pc n code aux) :
    ∃ k u, StepN arm64HostMachine k t u ∧ haltRel env.ctx sp ra code vm u ∧
      FaultFields env.ctx (BitVec.ofNat 8 code.toUInt32.toNat) aux t u := by
  obtain ⟨bs, bh, idx, helper, ft, ep, jh, jt, w1, p1, x1, L1, w2, p2, x2, site, L2, En, hi, ap⟩ := (S.at hwf h.ready.image).stub
  obtain ⟨k1, u, hk1, hau, hu, hx1, hr, hmu⟩ := stub_jump ⟨h.rel.1, w1, p1, h.at'⟩ x1 L1
  have hrn : (BitVec.ofNat 16 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  obtain ⟨k2, v, hk2, hh, ff⟩ := fault_halt (vm := vm) E ⟨hu, w2, p2, hau⟩ x2 site L2 hcode hpc
    (by rw [hrn]
        exact ⟨hu, (hr _ (by decide)).trans h.rel.2.1, fun j => (hr _ (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 j.isLt)).trans (h.rel.2.2 j)⟩)
    ((hr _ (by decide)).trans h.ctx) ((hr _ (by decide)).trans h.fp) (by rw [hmu]; exact h.caller) hx1
    (by rw [hmu]; exact En) hi ap
  refine ⟨_, v, hk1.trans hk2, hh, ?_⟩
  unfold FaultFields at ff
  rw [hr xTmp3 (by decide), hr xTmp2 (by decide)] at ff
  exact ff

#trjitt_verify_axioms Stopped.halts_fields

end Trjitt.Backend.Arm64ProgramSim

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64Adequacy

variable {ir : PackedIrProg} {plan : MachPlan}

def packedAux (len kind : UInt8) : UInt8 := (len &&& (15 : UInt8)) ||| ((kind &&& (15 : UInt8)) <<< 4)

/-- What `allocFaultStub` appends. -/
theorem alloc_lists_aux (st : EmitState) (haltPc : UInt32) (refund : Int) (code : ExitCode) (len kind : UInt8) :
    ∃ f d, (st.allocFaultStub haltPc refund code len kind).1.faultStubs = st.faultStubs.push f ∧
      (st.allocFaultStub haltPc refund code len kind).1.faultDescs = st.faultDescs.push d ∧
      f.targetId = (st.allocFaultStub haltPc refund code len kind).2 ∧
      f.faultIdx = st.faultDescs.size.toUInt32 ∧ d.haltPc = haltPc ∧ d.exitCode = code.toUInt32.toUInt8 ∧
      d.auxInfo = packedAux len kind := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Every trap stub of a compiled program.** `st` is any state of the emission at which the stub was
    allocated; what follows only appends (`Walk.tasks`). -/
theorem trapAt_of_alloc_aux (h : DriverFits ir plan) (st : EmitState) (haltPc : UInt32) (refund : Int) (code : ExitCode)
    (len kind : UInt8) (hr : refund.natAbs < 2 ^ 30)
    (hle : TasksLe (st.allocFaultStub haltPc refund code len kind).1 (sExit ir (drvInp plan))) :
    ∃ hi idx lo, TrapAt ir plan (st.allocFaultStub haltPc refund code len kind).2 haltPc refund code hi idx lo (packedAux len kind) := by
  have hsum := allocFaultStub_refundSplit st haltPc refund code len kind hr
  obtain ⟨f, d, e1, e2, e3, e4, e5, e6, e7⟩ := alloc_lists_aux st haltPc refund code len kind
  obtain ⟨p1, p2, _⟩ := hle
  rw [e1, e2, Array.back!_push, Array.back!_push] at hsum
  rw [e1, Array.toList_push] at p1
  rw [e2, Array.toList_push] at p2
  obtain ⟨r2, p2⟩ := p2
  obtain ⟨d1, d2, d3⟩ := compiled_faultDesc h (l1 := st.faultDescs.toList) (d := d) (l2 := r2)
    (by rw [← p2, List.append_assoc]; rfl)
  obtain ⟨s1, s2⟩ := compiled_faultStub_items h (f := f) (Array.mem_toList_iff.mp (p1.subset (by simp)))
  rw [e3] at s1 s2
  refine ⟨f.refundHigh, f.faultIdx, d.cuRefund, hsum, s1, s2, ?_, d2⟩
  rw [e4, show st.faultDescs.size.toUInt32.toNat = st.faultDescs.toList.length from toUInt32_toNat_of_lt d3]
  unfold descOf at d1
  rwa [e5, e6, e7] at d1

end Trjitt.Backend.X64DriverTotal

namespace Trjitt.Backend.X64MemBetween

open Trjitt.Backend.X64ProgramMem (HostReads hostReads_of_mapped)
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle (HostLayout GuestMapped EnvOk HostCallContract HostSide TrampOk rd64
  flatPtrOff flatLenOff flatWptrOff flatWlenOff mappedBytes_not_scratch spanPerm_frame)
open Trjitt.Backend.X64StoreFault (TablesHold)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc

open Trjitt.ExportsProved.Fault

variable {arch : X64Arch} {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vmE : VmState} {bias : Nat}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {ir : PackedIrProg} {plan : MachPlan}
  {sys : SyscallHandler} {H : HostCallContract ver arch.profile (oracleEnv a) sys} {st : PackedIrState}
  {ms : X64Arch.MachineState} {g : HostSide} {E : EmitState}

/-- A memory trap, from the slot through the compiled stub and epilogue.
    The address comes from the slot proof, the width and kind from the
    descriptor allocated by the emitter. No condition on output memory. -/
theorem memTrap_fields (h : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {refund : Int} {w : MemWidth} {store : Bool} {addr : UInt64}
    (hrf : refund.natAbs < 2 ^ 30) (hpc : st.vm.pc < ir.numSlots)
    (hcu : 0 ≤ (st.vm.cu - 1).toInt) (hg : cfg.enableStackFrameGaps = false)
    (hle : TasksLe (E.allocFaultStub st.vm.pc.toUInt32 refund .accessViolation w.bytes.toUInt8
      (if store then faultKindStoreAv else faultKindLoadAv)).1 (sExit ir (drvInp plan)))
    (hm : MemTrap arch H cfg (a.site vmE bias ret thunk) (entryTop a) (compileX64 ir plan).code ir st ms g
      (if store then storeFaultVm cfg {st.vm with cu := st.vm.cu - 1} w addr else loadFaultVm cfg {st.vm with cu := st.vm.cu - 1} w addr)
      addr refund (land ir plan (E.allocFaultStub st.vm.pc.toUInt32 refund .accessViolation
        w.bytes.toUInt8 (if store then faultKindStoreAv else faultKindLoadAv)).2)) :
    ∃ vm' mt k, stepPackedIr ir sys st = .halt .accessViolation vm' ∧
      StepN (arch.oracleMachine H) k (ms, g) (mt, g) ∧ HaltRel a .accessViolation vm' mt.1 ∧
      readX64 a mt.1 = Fields.ofVm vm' := by
  let v := if store then storeFaultVm cfg {st.vm with cu := st.vm.cu - 1} w addr else loadFaultVm cfg {st.vm with cu := st.vm.cu - 1} w addr
  have v1 : v.regs = st.vm.regs := by cases store <;> rfl
  have v2 : v.pc = st.vm.pc := by cases store <;> rfl
  have v3 : v.cu = st.vm.cu - 1 := by cases store <;> rfl
  obtain ⟨ms1, k, hs, r1, at1, ⟨HL, hI⟩, ha⟩ := hm
  obtain ⟨hi, idx, lo, T⟩ := trapAt_of_alloc_aux h E _ _ _ _ _ hrf hle
  have hB := (between_of_memInv hwf hI (boundary_of_stub at1 v1 v3) at1.host).2
  obtain ⟨p, hp1, hp2, x⟩ := hB.exitSite hroom himg
  have h3 := (compiled_faultShared h).inside
  have hn : ir.numSlots < 2 ^ 32 := by have := fixedIds_lt h; unfold fixedIds at this; omega
  obtain ⟨j, t, r2, halt, fields⟩ := of_execReach arch (faultStub_fields (idx := idx) (vm := v) hwf hB.codeR
    (exitSite_congr x v1 v3) (by omega) (by omega) at1.host.1 T.sum (by rw [v3]; exact hcu) (by decide)
    (by rw [v2]; exact (toUInt32_toNat_of_lt (by omega)).symm) T.stub (compiled_faultShared_items h) T.desc
    (by rw [land_fixed h (by decide)]; exact h3) T.table (testedEpi_compiled h)) ms1.2
  refine ⟨v, t, _, hs, r1.trans (X64Arch.stepN_oracle_of_machine arch H g r2), halt, fields.trans ?_⟩
  have addr1 : (readX64 a ms1.1).vaddr = addr := congrArg UInt64.ofBitVec ha
  rw [addr1]
  simp only [v, loadFaultVm, storeFaultVm, MemRegion.isStackGapFault, hg, Bool.not_false, Bool.true_or, ↓reduceIte]
  cases store <;> cases w <;> rfl

#trjitt_verify_axioms memTrap_fields


/-- Exact kind of a funded division trap. The two alternatives correspond
    to the two stubs allocated at the start of `emitAluAt`. -/
theorem divTrap_kind (fit : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) {k : Nat} {refund : Int} {kind : UInt8}
    (hrf : refund.natAbs < 2 ^ 30) (hpc : st.vm.pc < ir.numSlots)
    (hcu : 0 ≤ (st.vm.cu - 1).toInt) (hk : kind = FAULT_DIV_BY_ZERO ∨ kind = FAULT_DIV_OVERFLOW)
    (hle : TasksLe (E.allocFaultStub st.vm.pc.toUInt32 refund .divByZeroOrOverflow 0 kind).1 (sExit ir (drvInp plan)))
    (h : Between arch.profile a (compileX64 ir plan).code ver cfg vmE bias ret thunk k st (refund + 1) ms.1)
    (ht : X64OpSimTrap.TrapStep arch a.codeBase (compileX64 ir plan).code ir sys st ms .divByZeroOrOverflow
      {st.vm with cu := st.vm.cu - 1, faultKind := kind} refund
      (land ir plan (E.allocFaultStub st.vm.pc.toUInt32 refund .divByZeroOrOverflow 0 kind).2)) :
    ∃ vm' j mt, stepPackedIr ir sys st = .halt .divByZeroOrOverflow vm' ∧ 1 ≤ j ∧ StepN arch.machine j ms mt ∧
      HaltRel a .divByZeroOrOverflow vm' mt.1 ∧ (readX64 a mt.1).kind = vm'.faultKind.toUInt32 := by
  let vm' := {st.vm with cu := st.vm.cu - 1, faultKind := kind}
  have h10 : vm'.getReg 10 = st.vm.getReg 10 := rfl
  obtain ⟨_, idx, _, T⟩ := trapAt_of_alloc_aux fit E _ _ _ _ _ hrf hle
  have h3 := (compiled_faultShared fit).inside
  have hn : ir.numSlots < 2 ^ 32 := by have := fixedIds_lt fit; unfold fixedIds at this; omega
  have hp : vm'.pc = st.vm.pc.toUInt32.toNat := (toUInt32_toNat_of_lt (show st.vm.pc < 2 ^ 32 by omega)).symm
  obtain ⟨mt, j, hg, hsteps, hf, hfr⟩ := ht
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hroom himg
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) ms.1 := h.rel.2
  have hm : ∀ o, load64 mt.1.proc.mm.mem (a.stackBase.add o) =
      load64 ms.1.proc.mm.mem (a.stackBase.add o) := fun o => load64_of_frame hfr _
  have hproc := hi.proc.of_frame hfr
  have hperm := hi.perms.of_frame hfr
  have hs := h.saved
  have x' : ExitSite arch.profile a (compileX64 ir plan).code vm' refund p mt.1 := {
    env := {
      imgFits := himg
      loaded := hf.host.2
      noAlias := hproc.noAlias
      ctxR := hperm.ctxR
      ctxW := hperm.ctxW
      stackR := hperm.stackR
      stackW := hperm.stackW
      tf := hf.regs.1
      ac := hproc.ac
      shstk := hproc.shstk }
    regs := hf.regs.2.2
    cu := hf.meter
    sp := (hfr.gpr Trjitt.Emit.X64Encoder.rsp hotMask_spares_rsp).trans x.sp
    spFits := x.spFits
    slotCtx := (hm _).trans x.slotCtx
    slotR10 := by rw [h10]; exact (hm _).trans x.slotR10
    slotEntry := (hm _).trans x.slotEntry
    saved := ⟨(hm _).trans hs.r15, (hm _).trans hs.r14, (hm _).trans hs.r13, (hm _).trans hs.r12,
      (hm _).trans hs.rbp, (hm _).trans hs.rbx, (hm _).trans hs.ret⟩ }
  obtain ⟨j2, t, ht2, halt, fields⟩ := of_execReach arch (faultStub_fields (idx := idx) hwf (hfr.spanPerm h.codeR)
    x' (by omega) (by omega) hf.host.1 T.sum hcu (by decide) hp T.stub (compiled_faultShared_items fit) T.desc
    (by rw [land_fixed fit (by decide)]; exact h3) T.table (testedEpi_compiled fit)) mt.2
  refine ⟨vm', _, t, hg, by show 1 ≤ j + 1 + j2; omega, hsteps.trans ht2, halt, ?_⟩
  rw [fields]
  rcases hk with rfl | rfl <;> rfl

#trjitt_verify_axioms divTrap_kind

end Trjitt.Backend.X64MemBetween

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64OpSimMacro (macroSlot macroSlot_meta sim_macro condSlot condSlot_meta sim_condMacro wideSlot wideSlot_meta sim_wideMacro)
open Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.PlanFlow
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.Arm64OpSimFrame (frameSlot frameStoreReg_host frameStoreImm_host bumpOf bumpOf_meta slot_frameBump)
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop)

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {base sp ra fb : BitVec 64}
variable {sys : SyscallHandler} {H : HostCallContract ir.version env sys}
  {isl : Arm64Island} {i si n : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {s : ArmState}

open Trjitt.ExportsProved.Fault

/-- A queued table entry of the relocated image. A refund of 65536 or
    more uses a different, inline path (`Stopped.wide`). -/
theorem Setting.table_fields (X : Setting ir plan H base fb) {vm : VmState} {q : Nat} {t' : ArmState}
    {j : UInt32} {x : QueuedFaultStub} (h : Stopped ir plan env base sp ra fb vm n q t')
    (hx : FaultAt ir plan j x) (hq : q = wordOf (fin ir plan).2 x.targetId) (hpc : x.haltPc = vm.pc)
    (hr : x.cuRefund = n) (hcode : trapCode x.exitCode = true) (hn : n < 65536) (hp : vm.pc < 2 ^ 32) :
    ∃ k v, StepN arm64HostMachine k t' v ∧ haltRel env.ctx sp ra x.exitCode vm v ∧
      FaultFields env.ctx (BitVec.ofNat 8 x.exitCode.toUInt32.toNat) (auxOf x.faultKind x.faultLen).toBitVec t' v := by
  obtain ⟨b, E⟩ := X.epilogue
  have S := X.cov.fits.fault_here X.cov.reloc X.img X.wf hx (by omega)
  rw [← hq, hpc, hr] at S
  exact h.halts_fields X.wf (fun e => by rw [e] at hcode; cases hcode) hn hp E S

/-- The slow helper path. The slot proof suffices for the address and
    width. Precisely the low half of xTmp2 is still needed for the kind. -/
theorem Live.memTrap_fields (X : Setting ir plan H base fb) (A : Live ir plan env base sp ra fb st (n + 1) i s)
    {g : HostSide} {L : HostLayout} {j tr : UInt32} {w : MemWidth} {store : Bool} {addr : UInt64}
    (hn : n < 65536) (hp : st.vm.pc < 2 ^ 32)
    (hx : FaultAt ir plan j ⟨tr, st.vm.pc, n, .accessViolation,
      if store then faultKindStoreAv else faultKindLoadAv, w.bytes.toUInt32⟩)
    (hm : (if store then StoreTrap else LoadTrap) H L fb.toNat base ir st s g w addr (wordOf (fin ir plan).2 tr)) :
    ∃ vm k t' d v, stepPackedIr ir sys st = .halt .accessViolation vm ∧ StepN (oracleMachine H) k (s, g) (t', g) ∧
      StepN arm64HostMachine d t' v ∧ haltRel env.ctx sp ra .accessViolation vm v ∧
      (readArm64 env.ctx v).vaddr = vm.faultVaddr ∧ (readArm64 env.ctx v).len = vm.faultLen ∧
      (readArm64 env.ctx v).kind = UInt32.ofBitVec (BitVec.setWidth 32 (r (.GPR xTmp2) t')) := by

  let vm := (if store then storeFaultVm else loadFaultVm) ir.cfg { st.vm with cu := st.vm.cu - 1 } w addr
  have trap : stepPackedIr ir sys st = .halt .accessViolation vm ∧
      ∃ k t', StepN (oracleMachine H) k (s, g) (t', g) ∧ r .PC t' = wordAddr base (wordOf (fin ir plan).2 tr) ∧
      StoreKept env fb.toNat s t' ∧ r (.GPR xTmp3) t' = addr.toBitVec ∧ HostReady env t' := by
    cases store <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
    all_goals
      obtain ⟨hs, k, t', run, pc, kept, ha, L', _, mem⟩ := hm
      exact ⟨hs, k, t', run, pc, kept, ha, mem.ready⟩
  obtain ⟨hs, k, t', run, pc, kept, ha, ready⟩ := trap
  have hpc : st.vm.pc = vm.pc := by cases store <;> rfl
  have ht := A.storeStop X.room (vm := vm) (by cases store <;> rfl) (by cases store <;> rfl) pc kept ready
  obtain ⟨d, v, hd, halt, ff⟩ := X.table_fields ht hx rfl hpc rfl rfl hn (by rw [← hpc]; exact hp)
  refine ⟨vm, k, t', d, v, hs, run, hd, halt, ?_⟩
  unfold FaultFields at ff
  rw [ite_eq_left (by rfl)] at ff
  unfold readArm64
  rw [ff.1, ff.2.1, ff.2.2, ha]
  have len : vm.faultLen = w.bytes.toUInt32 := by cases store <;> rfl
  rw [len]
  refine ⟨by cases store <;> rfl, ?_, rfl⟩
  dsimp only
  cases store <;> cases w <;> decide +kernel

-- A signed immediate can have a singleton overflow row. Keep the
-- extra case local to this proof of both fault-kind paths.
set_option maxHeartbeats 600000 in
/-- The table path of a faulting division at a covered slot. -/
theorem At.div_kind (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n)
    (g : HostSide) (hop : divSlot (ir.getSlot u.pc) = true) (hn : n < 65536)
    {vm : VmState} (hs : stepPackedIr ir sys st = .halt .divByZeroOrOverflow vm) :
    ∃ k v, StepN (oracleMachine H) k (s, g) (v, g) ∧ haltRel env.ctx sp ra .divByZeroOrOverflow vm v ∧
      (readArm64 env.ctx v).kind = vm.faultKind.toUInt32 := by
  have H' := A.blk.here X.cov.fits A.inS A.one
  have hc : (ir.getSlot u.pc).maxCu = 1 ∧ (ir.getSlot u.pc).slotSpan = 1 ∧
      trapUsed (ir.getSlot u.pc) u.cu = u.cu + (ir.getSlot u.pc).maxCu := by
    revert hop; cases ir.getSlot u.pc <;> simp only [divSlot, Bool.false_eq_true, false_implies] <;> exact fun _ => ⟨rfl, rfl, rfl⟩
  have rel := A.live.rel
  rw [hc.1] at rel
  have h := sim_div_linked (sys := sys) (n := n) (i := word u) (st := st) (b := u.buf) (cb := (fin ir plan).1) (offs := (fin ir plan).2) (base := base) (emv := slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1) X.cov.reloc
    X.cov.wf.operands (vers X).1 (by rw [A.pc]; exact hop) A.live.size (A.funded (by omega)) (A.num X) A.live.cold rel A.blk.wf H'.size (by rw [A.pc]; exact H'.ext) A.live.at'
  rw [A.pc] at h
  have stop : ∀ {vm : VmState} {q : Nat}, TrapStep base (image ir plan) ir sys st s .divByZeroOrOverflow vm n q →
      ∃ k t', StepN (oracleMachine H) k (s, g) (t', g) ∧ Stopped ir plan env base sp ra fb vm n q t' := fun T => by
    obtain ⟨-, k, t', hk, hb, ha, hf⟩ := T
    exact ⟨k, t', stepN_oracle H g hk, A.live.quietStop hb ha hf⟩
  have hp := A.num X
  have lim := X.cov.wf.numSlots_lt
  have finish : ∀ {kind : UInt8} {tr : UInt32}, (kind = FAULT_DIV_BY_ZERO ∨ kind = FAULT_DIV_OVERFLOW) →
      TrapStep base (image ir plan) ir sys st s .divByZeroOrOverflow
        {st.vm with cu := st.vm.cu - 1, faultKind := kind} n (wordOf (fin ir plan).2 tr) →
      FaultAt ir plan isl.islandId ⟨tr, u.pc, n, .divByZeroOrOverflow, kind.toUInt32, 0⟩ →
      ∃ k v, StepN (oracleMachine H) k (s, g) (v, g) ∧ haltRel env.ctx sp ra .divByZeroOrOverflow vm v ∧
        (readArm64 env.ctx v).kind = vm.faultKind.toUInt32 := by
    intro kind tr hk T hx
    have he := T.1
    rw [hs] at he
    cases he
    obtain ⟨k, t', run, S⟩ := stop T
    obtain ⟨d, v, hd, halt, ff⟩ := X.table_fields S hx rfl A.pc.symm rfl rfl hn (by dsimp only; omega)
    refine ⟨_, v, run.trans (stepN_oracle H g hd), halt, ?_⟩
    unfold FaultFields at ff
    dsimp only at ff
    rw [ite_eq_right (by decide)] at ff
    rcases hk with rfl | rfl <;> unfold readArm64 <;> rw [ff (by decide +kernel)] <;> dsimp only <;> decide +kernel
  let targets := (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1
  have sites := Arm64OpSimDiv.trap_sites (sys := sys) X.cov.wf.operands (by rw [A.pc]; exact hop) (A.funded (by omega)) (A.num X) A.live.cold
  rw [A.pc] at sites
  rcases h with h | T | T
  · obtain ⟨_, _, _, hc, _⟩ := h
    rw [hs] at hc
    contradiction
  · rcases zero_faults (ir := ir) (plan := plan) hop (sites.1 T.1) with hl | hl
    · have row := (A.stub1 X hl hc.2.2)
      exact finish (tr := targets.divZero) (kind := FAULT_DIV_BY_ZERO) (.inl rfl) T row
    · have row := (A.stub2 X hl (by decide) hc.2.2).1
      exact finish (tr := targets.divZero) (kind := FAULT_DIV_BY_ZERO) (.inl rfl) T row
  · rcases ovf_faults (ir := ir) (plan := plan) hop (sites.2 T.1) with hl | hl
    · have row := (A.stub1 X hl hc.2.2)
      exact finish (tr := targets.divOvf) (kind := FAULT_DIV_OVERFLOW) (.inr rfl) T row
    · have row := (A.stub2 X hl (by decide) hc.2.2).2
      exact finish (tr := targets.divOvf) (kind := FAULT_DIV_OVERFLOW) (.inr rfl) T row

#trjitt_verify_axioms Live.memTrap_fields
#trjitt_verify_axioms At.div_kind

end Trjitt.Backend.Arm64ProgramSim

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat HostLayout GuestMapped EnvOk CallAbi
  SyscallEntry SyscallResult SysVReturn CtxHolds HostCallContract HostSide TrampOk AtCallback)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## The whole cycle -/

section

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- If the handler aborts, the trampoline and epilogue return the very
    word supplied by that call, for every contract-permitted response.
    No enum encoding of an abort payload is assumed. -/
theorem syscall_abort_word {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {q K kS kR : Nat} {refund : Int} {s0 s1 : State} {gC : Gprs} {T X : BitVec 64} {hash pc32 refresh epi : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hp1 : q + 24 + 264 ≤ a.stackDepth)
    (hT : T = load64 s0.proc.mm.mem (a.ctx.add 0xB0))
    (h1 : SysAt arch.profile a img q s0 (T - a.codeBase).toNat gC
      (callbackFacts a s0.cpu.gpr q (oHint K) kR (pc32.toBitVec.setWidth 64) (st.vm.getReg 10).toBitVec
        (BitVec.ofNat 64 st.vm.frames.size) a.frameBase
        (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64) T X hash) s1)
    (gC1 : gC.rdi = a.ctx) (gC2 : gC.rsp = a.stackBase.add q)
    (htramp : TrampAt img off K bias refresh epi)
    (hkR : kR < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi))
    {vm' : VmState} (hs : sys hash (syscallVm st) = .halt .syscallAbort vm') :
    AtCallback (oracleEnv a) s1 ∧
      (∃ t g', H.call s1 (.of (syscallVm st)) t g') ∧
      ∀ t g', H.call s1 (.of (syscallVm st)) t g' →
        arch.OReachSide H t g' (fun u _ => HaltRel a .syscallAbort {vm' with pc := st.vm.pc} u ∧
          readExitCode a u = readExitCode a t) := by
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have hst := hwf.stack_lt
  have hD := hwf.stackRoom
  have hfb := X64Abi.frameBase_toNat hwf
  have hal : (a.stackBase.toNat + (q + 24)) % 16 = 0 := by
    have hroom' := hroom
    unfold StackRoom at hroom'
    have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
    have h1 := framesMapped_aligned hi.frames (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
    have h2 : (a.site vmE bias ret thunk).entryRsp.toNat = a.frameBase.toNat := rfl
    rw [hsp, h2, hfb, addr_add_toNat _ _ (by omega)] at h1
    have := hwf.stackAligned
    omega
  have henv := h.env himg
  obtain ⟨hent, hat⟩ := sysEntry_of_in hwf himg h hp1 hal hrefund hgm hsv htr hT h1 gC1 gC2
  refine ⟨hat, H.returns (Or.inr ⟨HL, syscallVm st, hash, hent, rfl⟩), ?_⟩
  intro t g' hcall
  have hsysv := H.sysv hcall
  obtain ⟨hres, hside⟩ := H.sys_sound hcall hent
  -- the state after the callback
  have he1 := h1.env
  have w1 := h1.wrote
  have fact1 := fun f hf => (h1.held f hf).2
  unfold callbackFacts at fact1
  obtain ⟨he2, hrip2, hrsp2, hR2, hstack2⟩ := afterCall hwf (by omega) he1
    (by rw [h1.gpr]; exact gC2) (fact1 (.w64 (.stk q) _) (by kmem)) (w1.perm h.codeR) hsysv
  have htr1 : TrampOk arch.profile.feat (oracleEnv a) s1.proc.mm.mem := by
    have e : (oracleEnv a).tramp s1.proc.mm.mem = (oracleEnv a).tramp s0.proc.mm.mem :=
      (fact1 (.w64 (.ctx 0xB0) T) (by kmem)).trans hT
    exact ⟨by rw [e]; exact htr.ne, by rw [e]; exact htr.canon, by rw [e]; exact htr.out⟩
  have htr2 := hsysv.tramp htr1
  obtain ⟨vmN, HL', hhold, hgmN, hcase⟩ := syscallResult_common hres
  have hwf' := movedAbi_wf hwf hgmN
  have he2' : HostEnv arch.profile (movedAbi a HL') img t :=
    { imgFits := he2.imgFits, loaded := he2.loaded, noAlias := he2.noAlias
      ctxR := he2.ctxR, ctxW := he2.ctxW, stackR := he2.stackR
      stackW := he2.stackW, tf := he2.tf, ac := he2.ac, shstk := he2.shstk }
  have word2 : ∀ (o : Nat) (v : BitVec 64), q + 8 ≤ o → o + 8 ≤ a.stackDepth + 8 →
      load64 s1.proc.mm.mem (a.stackBase.add o) = v → load64 t.proc.mm.mem (a.stackBase.add o) = v := by
    intro o v h3 h4 hv
    rw [← hv]
    refine load64_congr fun i hi' => hstack2 _ ?_ ?_ <;>
      (rw [addr_add_add, addr_add_toNat _ _ (by omega)]; omega)
  have hF2 : Held a t.proc.mm.mem (.w32 (.ctx 0x104) ((oracleEnv a).faultKind t.proc.mm.mem) ::
      .w64 (.stk (q + 32)) a.ctx :: .w64 (.stk (q + 72)) a.frameBase ::
      resumeFacts a q kR
        (fun i => (vmN.getReg i.toUInt8).toBitVec) (pc32.toBitVec.setWidth 64)
        (st.vm.getReg 10).toBitVec vmN.cu.toBitVec (HL'.flatPtr .stack)
        ((oracleEnv a).exitCode t.proc.mm.mem)) := by
    have sw : ∀ (o : Nat) (v : BitVec 64), q + 8 ≤ o → o + 8 ≤ a.stackDepth + 8 →
        load64 s1.proc.mm.mem (a.stackBase.add o) = v →
        (Fact.w64 (.stk o) v).loc.Fits a (Fact.w64 (.stk o) v).len ∧
          (Fact.w64 (.stk o) v).Holds a t.proc.mm.mem :=
      fun o v h3 h4 hv => ⟨h4, word2 o v h3 h4 hv⟩
    have cw : ∀ (i : Nat), i < 11 → load64 t.proc.mm.mem (a.ctx.add (8 * i)) =
        (vmN.regs[i]!).toBitVec := hhold.1
    intro f hf
    unfold resumeFacts at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨show 0x104 + 4 ≤ 2328 by decide, rfl⟩
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 24 + 8)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 24 + 48)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 8)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 16)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 24 + 32)) _) (by kmem))
    · exact ⟨show 0 + 8 ≤ 2328 by decide, cw 0 (by decide)⟩
    · exact ⟨show 8 + 8 ≤ 2328 by decide, cw 1 (by decide)⟩
    · exact ⟨show 16 + 8 ≤ 2328 by decide, cw 2 (by decide)⟩
    · exact ⟨show 24 + 8 ≤ 2328 by decide, cw 3 (by decide)⟩
    · exact ⟨show 32 + 8 ≤ 2328 by decide, cw 4 (by decide)⟩
    · exact ⟨show 40 + 8 ≤ 2328 by decide, cw 5 (by decide)⟩
    · exact ⟨show 48 + 8 ≤ 2328 by decide, cw 6 (by decide)⟩
    · exact ⟨show 56 + 8 ≤ 2328 by decide, cw 7 (by decide)⟩
    · exact ⟨show 64 + 8 ≤ 2328 by decide, cw 8 (by decide)⟩
    · exact ⟨show 72 + 8 ≤ 2328 by decide, cw 9 (by decide)⟩
    · exact ⟨show 0x58 + 8 ≤ 2328 by decide, hhold.2⟩
    · exact ⟨show 0x78 + 8 ≤ 2328 by decide, hgmN.flat_ptr .stack⟩
    · exact ⟨show 0x60 + 4 ≤ 2328 by decide, rfl⟩
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (sysBack_run (a := movedAbi a HL')
    (ver := ver) (cfg := cfg) (kR := kR)
    (v := fun i => (vmN.getReg i.toUInt8).toBitVec) (pcv := pc32.toBitVec.setWidth 64)
    (r10v := (st.vm.getReg 10).toBitVec) (cu := vmN.cu.toBitVec) (spv := HL'.flatPtr .stack)
    (ec := (oracleEnv a).exitCode t.proc.mm.mem) (fk := (oracleEnv a).faultKind t.proc.mm.mem) hwf' he2' hp1 hrip2 hrsp2 (held_moved hF2) htramp hrf
    hemR)) _) ?_
  rintro s3 _ ⟨⟨e3, r3, i3, p3, F3, w3, d3, t3, n3⟩, rfl⟩
  have z3 : RunIn arch.profile (movedAbi a HL') img (q + 24) s3 :=
    ⟨hwf', e3, by show q + 24 ≤ a.stackDepth + 8; omega⟩
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (sysResume_run (a := movedAbi a HL') z3 r3
    i3 p3 F3 htramp hbias hkR hepi)) _) ?_
  rintro s4 _ ⟨h4, rfl⟩
  -- facts common to both ends, once the run `s3 → s4` is known to stay in its zone
  have far : ∀ {k : Nat} {g : Gprs}, CS (movedAbi a HL') q (q + 24) true s3 k g [] s4 →
      FarSide arch a img ver HL' vmN q t s4 := by
    intro k g hc
    have he4 := hc.env z3
    have w4 : Wrote (OutZone a q) t s4 := Wrote.trans w3 (hc.wrote.mono fun _ => Or.inl)
    exact farSide_of_wrote hwf hp1 he2
      { imgFits := he4.imgFits, loaded := he4.loaded, noAlias := he4.noAlias
        ctxR := he4.ctxR, ctxW := he4.ctxW, stackR := he4.stackR
        stackW := he4.stackW, tf := he4.tf, ac := he4.ac, shstk := he4.shstk }
      hgmN hR2 htr2 w4 (hc.df.trans d3)
  have keep0 : FarSide arch a img ver HL' vmN q t s4 → ∀ x : Addr,
      a.stackBase.toNat + (q + 24) ≤ x.toNat →
      x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
      s4.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x := by
    intro hf x h5 h6 h7
    refine (hf.keep x h5 h6 h7).trans ((hstack2 x (by omega) h6).trans (w1.frame.read x ?_))
    have h8 := hwf.ctx_stack_nat
    unfold SysW Zone
    omega
  have hbandpc : pc32.toBitVec.setWidth 64 = BitVec.ofNat 64 st.vm.pc := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have : pc32.toBitVec.toNat < 2 ^ 32 := pc32.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  have hwfR : RegsWf (syscallVm st) := h.rel.1.1.2.1
  rw [hs] at hcase
  obtain ⟨eN, hec, hcode⟩ := hcase
  subst vmN
  replace h4 := (ite_eq_right (show ¬ (oracleEnv a).exitCode t.proc.mm.mem = 0#32 from hec)).mp h4
  have hf := far h4
  have hent4 := epilogueEntry_of_farSide (ec := .syscallAbort) (w := (oracleEnv a).exitCode t.proc.mm.mem) hwf
    h hsp hp1 hf (keep0 hf) (hkeeps.halt (vm := syscallVm st) hwfR hs) (fun i => by
      rw [h4.gpr]
      exact resumeGprs_regs (v := fun i => (vm'.getReg i.toUInt8).toBitVec) (fun _ _ => rfl) i)
    (by rw [h4.gpr]; rfl) (by rw [h4.gpr]; rfl) (by rw [h4.gpr]; rfl) hec hcode
    (by rw [h4.gpr]; exact hbandpc)
  exact X64Arch.OReachSide.mono (oreach_of_execReach H (ExecReach.of_steps
    (epilogue_abort (callback := t) hwf hemE h4.rip hent4 (by rw [h4.gpr]; rfl))) _)
    (fun _ _ hx => hx.1)

end

#trjitt_verify_axioms syscall_abort_word

end Trjitt.Backend.X64OpSimCall

namespace Trjitt.Backend.Arm64Call

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64ColdStepper (emitArm64FaultTableHelper emitArm64CompactIdxJump)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
section
variable {base : BitVec 64} {cb bCom : CodeBuf} {offs : Array UInt32} {iCom n q : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {arena : NativeArena} {env : HostEnv}
  {fixed calls : Bool} {fb sp ra : BitVec 64} {ret : Stk}

local notation "img" => applyArm64Fixups cb offs

/-- Retain the actual state at the abort stub in `syscall_ends`.
    The exit code in that state reaches the C caller bit for bit. -/
theorem syscall_stub_word (H : HostCallContract ir.version env sys) {hash : UInt32} {next : Nat} {code : ExitCode} {vm' : VmState}
    (O : SyscallOutcome H base img ir arena fixed calls fb ret st s hash next q) (hs : sys hash (syscallVm st) = .halt code vm')
    (E : Epilogue bCom cb iCom) (S : StubHere base cb offs env q iCom st.vm.pc 0 .syscallAbort 0#8) (hwf : EnvWf env)
    (hpc32 : st.vm.pc < 2 ^ 32) (hfb : fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len) (C : Caller env.ctx sp ra fb s.mem) :
    stepPackedIr ir sys st = .halt code { vm' with pc := st.vm.pc } ∧
    ∃ k t g' d u, StepN (oracleMachine H) k (s, .of st.vm) (t, g') ∧
      AtWord base img q t ∧ StepN arm64HostMachine d t u ∧
      HaltWord env.ctx sp ra (env.exitCode t) {vm' with pc := st.vm.pc} u ∧ env.exitCode t ≠ 0 := by
  unfold SyscallOutcome at O
  rw [hs] at O
  obtain ⟨hg, k, t, g', hk, hb, hat, hx, hf, hec, hcode, hr, above⟩ := O
  have Ct : Caller env.ctx sp ra fb t.mem := by
    refine { C with link := ?_ }
    rw [← read_state, read_congr (s := s) (by decide) (fun k hk => above _ ?_ ?_), read_state]
    · exact C.link
    all_goals
      have := C.fbHi
      rw [show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, add_nat (by omega)]
      omega
  obtain ⟨k', u, hk', hh⟩ := syscall_halt E hb hat hx hf hpc32 (S.at hwf hr.image) Ct
  exact ⟨hg, k, t, g', k', u, hk, hat, hk', hh, hec⟩

end

#trjitt_verify_axioms syscall_stub_word

end Trjitt.Backend.Arm64Call
