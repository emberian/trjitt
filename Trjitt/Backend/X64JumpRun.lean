import Trjitt.Backend.X64OpSimWinMacro
import Trjitt.Backend.X64CallLink

/-!
# Unconditional jumps after a run

`jmpFixup_run` and `localJmp_run` extend a `Run` along the two jumps the emitter writes: the
fixed-width `jmp rel32`, and `emitBranchWithOptionalRefund` without a condition, which adds the refund to
the meter first. `jccFixup_run` is the fixed-width conditional branch from a state whose `ZF` is known.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64OpSimWinMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64StoreFault (Is St Keep)
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

section Jumps

variable {prof : Profile} {base : Addr} {s0 : State} {k : Nat} {G : Gprs} {b cb : CodeBuf}
  {offs : Array UInt32} {ptid tid target : UInt32}

theorem run_jmp {img : ByteArray} {off fall tgt : Nat} (h : Run prof base s0 k off G)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base img) (hJ : X64RelaxedJmpAt img off fall tgt)
    (hin : tgt < img.size) (hf : fall < 2 ^ 31) (ht : tgt < 2 ^ 31) :
    Run prof base s0 (k + 1) tgt G := by
  refine ExecSteps.trans h fun t h1 => ?_
  have hl := loadedX64_of_same_mem_pkru hload (by rw [h1.proc_eq]) h1.pkru_eq
  refine (jmp_either_rel8_or_rel32_spec prof t base img _ _ _ hl h1.rip_eq h1.tf_false
    (hl _ hin).1 hf ht hJ).mono fun t' h2 => ?_
  have h3 := h1.trans h2
  rwa [h1.gprs_eq] at h3

/-- A fixed-width jump in the relaxed image. -/
theorem lay_jmp (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJmpFixup b tid) cb) (htid : tid.toNat < offs.size)
    (hbound : offs[tid.toNat]!.toNat ≤ cb.bytes.size) :
    X64RelaxedJmpAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs b.bytes.size + 5) (x64RemapOff cb offs offs[tid.toNat]!.toNat) := by
  have E : X64OpSimCall.Emits b (emitJmpFixup b tid) ([] ++ [.rel [0xE9#8] tid]) :=
    (X64OpSimCall.Emits.refl b).rel (bo := b.emitU8 0xE9) rfl rfl
  have hl := E.link offs ptid hw ext wf (fun opc t h => by
    simp only [List.nil_append, List.mem_singleton, X64CallKit.Item.rel.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨htid, hbound⟩)
  exact .inr ⟨rfl, hl.1⟩

theorem jmpFixup_run (h : Run prof base s0 k (x64RemapOff cb offs b.bytes.size) G)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs ptid).1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJmpFixup b tid) cb)
    (hsize : cb.bytes.size < 2 ^ 31) (ht : TargetOk cb offs ptid tid target) :
    Run prof base s0 (k + 1) (x64RemapOff cb offs offs[tid.toNat]!.toNat) G := by
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have hs : (emitJmpFixup b tid).bytes.size = b.bytes.size + 5 := by
    rw [X64SlowSite.emitJmpFixup_eq]; exact CodeBuf.pushBytes_size _ _
  have h1 := ext.bytes.1
  have h2 := small b.bytes.size
  exact run_jmp h hload (lay_jmp hw wf ext ht.lt ht.valid.1) ht.inImg (by omega)
    (Nat.lt_of_le_of_lt (Nat.le_trans (small _) ht.valid.1) hsize)

theorem localJmp_run {refund : Nat} (h : Run prof base s0 k (x64RemapOff cb offs b.bytes.size) G)
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs ptid).1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitBranchWithOptionalRefund b none tid refund target) cb)
    (hr : refund < 2 ^ 31) (hsize : cb.bytes.size < 2 ^ 31) (ht : TargetOk cb offs ptid tid target) :
    ∃ k' G', Run prof base s0 k' (x64RemapOff cb offs offs[tid.toNat]!.toNat) G' ∧
      (∀ r, r ≠ x64Cu → G'.get r = G.get r) ∧
      G'.get x64Cu = G.get x64Cu + BitVec.ofNat 64 refund := by
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have ext' : X64Ext (emitLocalBranch (addMeter b refund) none tid target) cb := ext
  have hle := ext'.bytes.1
  have g1 : X64DriverWalk.Grew b (addMeter b refund) := by unfold addMeter; infer_instance
  have g2 := X64DriverWalk.grew_emitLocalBranch (b₀ := addMeter b refund) (addMeter b refund) none
    tid target
  have hw1 := (g1.ext (by have := g2.le; omega) hw).2
  have x1 := (g2.ext (by omega) hw1).1.trans ext'
  obtain ⟨k1, G1, run1, hG, hcu⟩ := addMeter_run hw wf x1 hload hr h
  refine ⟨_, G1, run_jmp run1 hload (jmpSite_local hw1 wf ext' ht.lt ht.valid (ht.bound _)) ht.inImg
    (Nat.lt_of_le_of_lt (small _) (by omega))
    (Nat.lt_of_le_of_lt (Nat.le_trans (small _) ht.valid.1) hsize), hG, hcu⟩

/-- A fixed-width conditional branch from a state whose condition is known. -/
theorem jccFixup_run {cc : X64Cond} {taken : Bool} (htf : s0.cpu.rflags.tf = false)
    (hc : s0.cpu.rflags.cond cc.code = taken)
    (hrip : s0.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size))
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs ptid).1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJccFixup b cc tid) cb)
    (hsize : cb.bytes.size < 2 ^ 31) (hlt : tid.toNat < offs.size)
    (hb : offs[tid.toNat]!.toNat ≤ cb.bytes.size)
    (hin : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size) :
    Run prof base s0 1 (if taken then x64RemapOff cb offs offs[tid.toNat]!.toNat
      else x64RemapOff cb offs (emitJccFixup b cc tid).bytes.size) s0.cpu.gpr := by
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  obtain ⟨hJ, he⟩ := lay_jcc offs ptid hw wf ext hlt hb
  have h1 := Nat.le_trans (small (emitJccFixup b cc tid).bytes.size) ext.bytes.1
  rw [he] at h1 ⊢
  refine (jcc_either_rel8_or_rel32_spec prof s0 base _ cc _ _ _ hload hrip htf
    (fun _ => (hload _ hin).1) (by omega)
    (Nat.lt_of_le_of_lt (Nat.le_trans (small _) hb) hsize) hJ).mono fun t h2 => ?_
  have h2' : StateAt s0 t (if ({ s0.cpu.rflags with rf := false } : Rflags).cond cc.code
    then base.add (x64RemapOff cb offs offs[tid.toNat]!.toNat) else base.add _) s0.cpu.gpr := h2
  rw [rflags_cond_rf_false, hc] at h2'
  cases taken <;> exact h2'

/-- `jne rel32` from a state with `ZF = z`. -/
theorem jneFixup_run {z : Bool} (htf : s0.cpu.rflags.tf = false) (hz : s0.cpu.rflags.zf = z)
    (hrip : s0.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size))
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs ptid).1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJccFixup b .ne tid) cb)
    (hsize : cb.bytes.size < 2 ^ 31) (hlt : tid.toNat < offs.size)
    (hb : offs[tid.toNat]!.toNat ≤ cb.bytes.size)
    (hin : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size) :
    Run prof base s0 1 (if z then x64RemapOff cb offs (emitJccFixup b .ne tid).bytes.size
      else x64RemapOff cb offs offs[tid.toNat]!.toNat) s0.cpu.gpr := by
  have h := jccFixup_run (cc := .ne) (taken := !z) htf (by rw [← hz]; rfl) hrip hload hw wf ext hsize hlt
    hb hin
  cases z <;> exact h

/-- `je rel32` from a state with `ZF = z`. -/
theorem jeFixup_run {z : Bool} (htf : s0.cpu.rflags.tf = false) (hz : s0.cpu.rflags.zf = z)
    (hrip : s0.cpu.rip = base.add (x64RemapOff cb offs b.bytes.size))
    (hload : CodeBuf.LoadedX64 prof.feat s0 base (finalizeX64CodeBuf cb offs ptid).1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJccFixup b .e tid) cb)
    (hsize : cb.bytes.size < 2 ^ 31) (hlt : tid.toNat < offs.size)
    (hb : offs[tid.toNat]!.toNat ≤ cb.bytes.size)
    (hin : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size) :
    Run prof base s0 1 (if z then x64RemapOff cb offs offs[tid.toNat]!.toNat
      else x64RemapOff cb offs (emitJccFixup b .e tid).bytes.size) s0.cpu.gpr := by
  have h := jccFixup_run (cc := .e) (taken := z) htf (by rw [← hz]; rfl) hrip hload hw wf ext hsize hlt
    hb hin
  cases z <;> exact h

end Jumps

#trjitt_verify_axioms jmpFixup_run
#trjitt_verify_axioms localJmp_run
#trjitt_verify_axioms jccFixup_run
#trjitt_verify_axioms jneFixup_run
#trjitt_verify_axioms jeFixup_run

end Trjitt.Backend.X64OpSimWinMacro
