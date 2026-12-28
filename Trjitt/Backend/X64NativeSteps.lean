import Trjitt.Backend.X64BlockCompiled
import Trjitt.Backend.X64SymRun
import Trjitt.Backend.X64JumpRun
import Trjitt.Backend.X64ConstDivSeq

/-!
# Short runs of the host between slots

A jump to a label of the image, and a comparison with its branch, from a state between slots: nothing but the meter, the flags and scratch
registers changes.
-/

namespace Trjitt.Backend.X64Native
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64RunKit Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64RunSlots Trjitt.Backend.X64BlockRun Trjitt.Backend.X64OpSimWinMacro Trjitt.Backend.X64OpSimLatch
open Trjitt.Backend.X64SymRun

/-- An id with a place in the final image. -/
structure IdAt (cb : CodeBuf) (offs : Array UInt32) (tid id : UInt32) : Prop where
  lt     : id.toNat < offs.size
  le     : offs[id.toNat]!.toNat ≤ cb.bytes.size
  inside : x64RemapOff cb offs offs[id.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size

/-- What lies between `b` and `b'` decides the condition `cc`, in the scratch registers. -/
def Decides (prof : Profile) (vm : VmState) (b b' : CodeBuf) (cc : X64Cond) (t : Bool) : Prop :=
  ∀ G0 : Gprs, Holds vm G0 → ∃ G, Sym prof (vm.getReg 10) G0 b b' G (Verdict cc t) ∧ ∀ q, q ≠ rax → q ≠ rcx → G.get q = G0.get q

/-! ## The runs -/

section Runs
variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site} {top F k off off' : Nat} {n n' : Int} {fast : Bool}
  {b cb : CodeBuf} {offs : Array UInt32} {tid id next : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState}

/-- What a run that writes only the meter register, `rax`, `rcx`, `rdx` and the flags leaves. It keeps the vector registers. -/
theorem host_of_run_all {img : ByteArray} {G : Gprs} (C : HostAt ver cfg a.profile.feat env L top fast F img off n st ms.1)
    (r : Run a.profile env.code.base ms.1 k off' G) (hG : ∀ r, r ≠ x64Cu → r ≠ rax → r ≠ rcx → r ≠ rdx → G.get r = ms.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofInt 64 n') :
    ∃ mt, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F img off' n' st mt.1 ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧ mt.1.cpu.gpr = G := by
  obtain ⟨mt, hs, h⟩ := a.of_execSteps r ms.2
  obtain ⟨HL, hM⟩ := C.inv.mem
  have key : ∀ r : X64Reg, (((regBit x64Cu.val ||| regBit rax.val ||| regBit rcx.val ||| regBit rdx.val ||| flagsBit) &&& regBit r.val) == 0) = true →
      r ≠ x64Cu ∧ r ≠ rax ∧ r ≠ rcx ∧ r ≠ rdx := by decide
  have hf : X64Frame a.profile.feat defaultZoneMap (regBit x64Cu.val ||| regBit rax.val ||| regBit rcx.val ||| regBit rdx.val ||| flagsBit) 0 ms.1 mt.1 :=
    x64Frame_of_stateAt_mask h (fun r hr => hG r (key r hr).1 (key r hr).2.1 (key r hr).2.2.1 (key r hr).2.2.2) (by decide)
  refine ⟨mt, hs, ⟨⟨⟨h.tf_false, C.rel.1.2.1, fun i => ?_⟩, by rw [h.gprs_eq]; exact hcu⟩,
    ⟨h.rip_eq, loadedX64_of_same_mem_pkru C.at_.2 (by rw [h.proc_eq]) h.pkru_eq⟩,
    ⟨HL, memInv_quiet (st' := st) ⟨quietFrame hf (by decide), rfl, rfl, rfl⟩ hM⟩, C.inv.frame⟩, h.vec_eq, h.gprs_eq⟩
  rw [h.gprs_eq, hG _ (hostReg_ne_x64Cu i) (hostReg_ne_rax i) (hostReg_ne_rcx i) (hostReg_ne_rdx i)]
  exact C.rel.1.2.2 i

theorem host_of_run_vec {img : ByteArray} {G : Gprs} (C : HostAt ver cfg a.profile.feat env L top fast F img off n st ms.1)
    (r : Run a.profile env.code.base ms.1 k off' G) (hG : ∀ r, r ≠ x64Cu → r ≠ rax → r ≠ rcx → G.get r = ms.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofInt 64 n') :
    ∃ mt, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F img off' n' st mt.1 ∧ mt.1.cpu.vec = ms.1.cpu.vec :=
  have ⟨mt, hs, C, hv, _⟩ := host_of_run_all C r (fun r h1 h2 h3 _ => hG r h1 h2 h3) hcu
  ⟨mt, hs, C, hv⟩

theorem host_of_run {img : ByteArray} {G : Gprs} (C : HostAt ver cfg a.profile.feat env L top fast F img off n st ms.1)
    (r : Run a.profile env.code.base ms.1 k off' G) (hG : ∀ r, r ≠ x64Cu → r ≠ rax → r ≠ rcx → G.get r = ms.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofInt 64 n') :
    ∃ mt, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F img off' n' st mt.1 :=
  have ⟨mt, hs, C, _⟩ := host_of_run_vec C r hG hcu
  ⟨mt, hs, C⟩

theorem small (o : Nat) : x64RemapOff cb offs o ≤ o := x64RemapOff_le_self _ _ _

/-- **A jump** to an id of the image. -/
theorem jump_host (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b) (hid : IdAt cb offs tid id)
    (ext : X64Ext (emitJmpFixup b id) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) n st ms.1) :
    ∃ mt, StepN a.machine 1 ms mt ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs offs[id.toNat]!.toNat) n st mt.1 := by
  have sm := fun o => small (cb := cb) (offs := offs) o
  have r := run_jmp (Run.start C.rel.1.1 C.at_.1) C.at_.2 (lay_jmp hw wf ext hid.lt hid.le) hid.inside
    (by have := sm b.bytes.size; have h1 := ext.bytes.1; have : (emitJmpFixup b id).bytes.size = b.bytes.size + 5 := by
          rw [X64SlowSite.emitJmpFixup_eq]; exact CodeBuf.pushBytes_size _ _
        omega)
    (by have := sm offs[id.toNat]!.toNat; have := hid.le; omega)
  exact host_of_run (n' := n) C r (fun _ _ _ _ => rfl) C.rel.2

/-- **A comparison and a branch** on its verdict `tkn`. -/
theorem split_host {b3 : CodeBuf} {cc : X64Cond} {tkn : Bool} (h : Decides a.profile st.vm b b3 cc tkn)
    (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b) (hid : IdAt cb offs tid id)
    (ext : X64Ext (emitJccFixup b3 cc id) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) n st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (if tkn then x64RemapOff cb offs offs[id.toNat]!.toNat else x64RemapOff cb offs (emitJccFixup b3 cc id).bytes.size) n st mt.1 := by
  obtain ⟨HL, hM⟩ := C.inv.mem
  obtain ⟨x1, -⟩ := ext_of_jcc wf ext
  obtain ⟨G, ⟨bs, k, hb, hf, -, hx⟩, hk⟩ := h ms.1.cpu.gpr C.rel.1.2.2
  have hw3 : CodeBufFixupsWf b3 := wf_of_ext_count hw (X64Ext.of_pure (by rw [hb]; exact CodeBuf.isPrefix_pushBytes _ _) hf) (by rw [hf])
  obtain ⟨p1, o1⟩ := lay_bytes offs tid hw wf hb hf x1
  have r := hx ms.1 C.rel.1.1 rfl ((srcOk_of hM (by decide) : SrcOk a.profile.feat ms.1 st.vm 10).elim (fun h => absurd h (by decide)) And.right)
    (by rw [C.at_.1]; exact zellic_bytesAt_of_x64BytesAt_enc C.at_.2 p1)
  obtain ⟨hJ, e2⟩ := lay_jcc offs tid hw3 wf ext hid.lt hid.le
  have hle := ext.bytes.1
  have sm := fun o => small (cb := cb) (offs := offs) o
  have r2 : Run a.profile env.code.base ms.1 (k + 1) (if tkn then x64RemapOff cb offs offs[id.toNat]!.toNat
      else x64RemapOff cb offs (emitJccFixup b3 cc id).bytes.size) G := by
    refine ExecSteps.trans r fun t ht => ?_
    have hrip : t.cpu.rip = env.code.base.add (x64RemapOff cb offs b3.bytes.size) := by rw [ht.base.rip_eq, C.at_.1, addr_add_add, o1]; rfl
    have hl := loadedX64_of_same_mem_pkru C.at_.2 (by rw [ht.base.proc_eq]) ht.base.pkru_eq
    refine (jcc_either_rel8_or_rel32_spec a.profile t env.code.base _ cc _ _ _ hl hrip ht.base.tf_false (fun _ => (hl _ hid.inside).1)
      (by have := sm (emitJccFixup b3 cc id).bytes.size; rw [e2] at this; omega)
      (by have := sm offs[id.toNat]!.toNat; have := hid.le; omega) hJ).mono fun t' h2 => ?_
    have h3 := ht.base.trans h2
    have hc' : ({ t.cpu.rflags with rf := false } : Rflags).cond cc.code = tkn := by rw [rflags_cond_rf_false]; exact ht.flags
    rw [hc', ht.base.gprs_eq] at h3
    rw [e2]
    cases tkn <;> exact h3
  obtain ⟨mt, hs, h⟩ := host_of_run (n' := n) C r2 (fun r _ hr hr' => hk r hr hr') (by rw [hk _ (by decide) (by decide)]; exact C.rel.2)
  exact ⟨_, mt, hs, h⟩

end Runs

#trjitt_verify_axioms jump_host
#trjitt_verify_axioms split_host

end Trjitt.Backend.X64Native
