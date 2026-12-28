import Trjitt.Backend.X64OpSimRaw
import Trjitt.Backend.X64RunKit

/-!
# Checked loads and scratch-register code inside one x86-64 slot

`word_load` is one call to `translateLoad`, up to its landing or its fault stub, for a slot that
makes several. `piece_run` is a run of instructions that write only `rax`, `rcx`, `rdx` and vector
registers. Both keep the block invariant and the guest registers.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ScratchRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64SlowSite Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64OpSimRaw
open Trjitt.Backend.X64StoreFault (Is St Keep)

/-! ## One checked load and the instructions between two of them -/

section Steps

variable {a : X64Arch} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {n : Int} {st : PackedIrState} {ms : X64Arch.MachineState}
  {b b' cb : CodeBuf} {offs : Array UInt32} {tid tl av : UInt32}

/-- **A checked load to its landing**: either the guest load yields `v` and `rax` points at its eight
    bytes, or the guest faults and the host stands at the fault stub with the address in
    `ctx.fault_vaddr`. -/
theorem word_load {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
    {g : HostSide} {src : Sbpf.Reg} {disp : Int32} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitCheckedLoadPtr b .b8 src disp tl av) cb) (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    (∃ (k : Nat) (mt : X64Arch.MachineState) (HL' : HostLayout) (v : UInt64),
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      HL.Wider HL' ∧
      MemInv ver cfg a.profile.feat env HL' L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      (∀ x : Fin 16, xmmLo mt.1 x = xmmLo ms.1 x) ∧ Keep [rax, rcx] ms.1.cpu.gpr mt.1.cpu.gpr ∧
      st.vm.mem.loadWithCfg cfg .b8 (guestAddr st src disp) = some v ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (emitCheckedLoadPtr b .b8 src disp tl av).bytes.size) mt.1 ∧
      X86SpanPerm a.profile.feat mt.1 ⟨mt.1.cpu.gpr.get rax, 8⟩ .read ∧
      rd64 mt.1.proc.mm.mem (mt.1.cpu.gpr.get rax) = v.toBitVec) ∨
    (∃ (k : Nat) (mt : X64Arch.MachineState) (HL' : HostLayout),
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      HL'.flatPtr = HL.flatPtr ∧
      MemInv ver cfg a.profile.feat env HL' L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      st.vm.mem.loadWithCfg cfg .b8 (guestAddr st src disp) = none ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs offs[av.toNat]!.toNat) mt.1 ∧
      env.faultVaddr mt.1.proc.mm.mem = (guestAddr st src disp).toBitVec) := by
  rw [checkedLoadPtr_eq] at ext ⊢
  obtain ⟨P, he, -⟩ := placed_of hw wf ext T
  obtain ⟨hi, hhi, hroom, hle, hal⟩ := hI.rsp
  obtain ⟨k1, ⟨m1, g'⟩, run1, ⟨HL', res, hwid, B, LT, hxmm⟩, hg⟩ :=
    load_back (H := H) hsrc hI hrel hhi hroom hle hal hat P hT g ms.2
  subst hg
  cases hl : st.vm.mem.loadWithCfg cfg .b8 (guestAddr st src disp) with
  | some v =>
    obtain ⟨hne, hperm, hval⟩ := LT.hit v hl
    obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hrax, hmem, hpk, hv2, hk2⟩ :=
      X64Adequacy.X64Arch.of_execReach a (site_hit hI hrel hhi hroom hle P.site B hne) m1.2
    refine .inl ⟨_, m2, HL', v, run1.trans (X64Arch.stepN_oracle_of_machine a H g' run2), hwid,
      hI2, hrel2, fun x => (xmmLo_of_vec hv2 x).trans (hxmm x), hk2, rfl, ?_, ?_, ?_⟩
    · rw [← he, List.length_nil, Nat.add_zero]; exact hat2
    · rw [hrax]
      exact spanPerm_frame hpk (fun _ _ _ _ => by rw [hmem]) hperm
    · rw [hrax, hmem, ← hval]
      exact (BitVec.setWidth_eq _).symm
  | none =>
    have h0 := LT.fault hl
    subst h0
    obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hfv, -, -⟩ :=
      X64Adequacy.X64Arch.of_execReach a (site_miss hI hrel hhi hroom hle P.len P.size P.fIn P.site B)
        m1.2
    exact .inr ⟨_, m2, HL', run1.trans (X64Arch.stepN_oracle_of_machine a H g' run2), hwid.flatPtr, hI2,
      hrel2, rfl, hat2, hfv⟩

/-- **A piece of code that writes only scratch and vector registers** keeps the block state. -/
theorem piece_run {bs : List Byte} {k : Nat} {G : Gprs} {vec : VecRegs} {Q : Bool → Prop}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext b' cb)
    (hb : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)) (hf : b'.fixups = b.fixups)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hG : Keep [rax, rcx, rdx] ms.1.cpu.gpr G)
    (run : ∀ (e : Addr) (o : Nat) (cf zf : Bool),
      Is ms.1.cpu.pkru ms.1.cpu.rflags.df ms.1 ⟨Addr.add e o, ms.1.cpu.gpr, ms.1.proc.mm.mem,
        ms.1.cpu.vec, cf, zf⟩ → (∀ t : State, t.proc.mm.mem = ms.1.proc.mm.mem →
          t.cpu.pkru = ms.1.cpu.pkru → BytesAt a.profile.feat t (Addr.add e o) bs) →
      ExecSteps a.profile k ms.1 (fun t => ∃ cf zf, Q zf ∧ Is ms.1.cpu.pkru ms.1.cpu.rflags.df t
        ⟨Addr.add e (o + bs.length), G, ms.1.proc.mm.mem, vec, cf, zf⟩)) :
    ∃ mt : X64Arch.MachineState, StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs b'.bytes.size) mt.1 ∧
      mt.1.cpu.gpr = G ∧ mt.1.cpu.vec = vec ∧ mt.1.proc.mm.mem = ms.1.proc.mm.mem ∧
      mt.1.cpu.pkru = ms.1.cpu.pkru ∧ Q mt.1.cpu.rflags.zf := by
  obtain ⟨hc, ho⟩ := lay_bytes offs tid hw wf hb hf ext
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  obtain ⟨mt, hs, cf, zf, hq, ht⟩ := a.of_execSteps (run _ _ _ _ h0 (fun t h1 h2 =>
    zellic_bytesAt_of_x64BytesAt_enc (loadedX64_of_same_mem_pkru hat.2 h1 h2) hc)) ms.2
  have hk : ∀ r, r ≠ rax → r ≠ rcx → r ≠ rdx → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r :=
    fun r h1 h2 h3 => by rw [ht.gpr]; exact hG r (by simp [h1, h2, h3])
  refine ⟨mt, hs, hI.sameMem ht.mem ht.pkru (hk _ (by decide) (by decide) (by decide))
    (hk _ (by decide) (by decide) (by decide)) ht.ac (ht.df.trans hI.df) ht.shstk rfl rfl rfl,
    ⟨⟨ht.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩, ⟨by rw [ho]; exact ht.rip,
      loadedX64_of_same_mem_pkru hat.2 ht.mem ht.pkru⟩, ht.gpr, ht.vec, ht.mem, ht.pkru,
      by rw [ht.zf]; exact hq⟩
  · rw [hk _ (hostReg_ne_rax i) (hostReg_ne_rcx i) (hostReg_ne_rdx i)]; exact hrel.1.2.2 i
  · rw [hk _ (by decide) (by decide) (by decide)]; exact hrel.2

end Steps

#trjitt_verify_axioms word_load
#trjitt_verify_axioms piece_run

end Trjitt.Backend.X64ScratchRun
