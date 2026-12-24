import Trjitt.Backend.X64BlockCompiled
import Trjitt.Backend.X64SymRun
import Trjitt.Backend.X64JumpRun
import Trjitt.Backend.X64ConstDivSeq
import Trjitt.Backend.X64LazyMeterProofs

/-!
# The meter code of a block written out slot by slot

A block with a macro whose price depends on the data has a native copy for guests that cannot pay for it whole. In front of every slot the
copy looks at the meter: `emitSpentGate` leaves to the stub of the pure blocks when it is spent, `emitShortGate` when fewer than `n` units are
left, `emitRung` when exactly `k` are. The theorems run
these pieces, and a comparison with its branch, from a state between slots: nothing but the meter, the flags and scratch registers changes.
-/

namespace Trjitt.Backend.X64Native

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

/-! ## The pieces -/

/-- Take `n` units. -/
def pay (b : CodeBuf) (n : Nat) : CodeBuf := emitAlu64ri32 b .sub x64Cu (Int32.ofInt n)

instance grew_pay {b0 : CodeBuf} (b : CodeBuf) (n : Nat) [Grew b0 b] : Grew b0 (pay b n) := by unfold pay; infer_instance

/-- What the stub reads of a guest that stops at `pc` with nothing to refund. -/
def ArgsIn (pc : UInt32) (g : Gprs) : Prop := g.get rdx = pc.toBitVec.setWidth 64 ∧ (¬ pc < 0x400000 → g.get rcx = 0#64)

/-- The instructions that put it there. -/
def argInsns (prof : Profile) (pc : UInt32) : List (RegInsn prof) := if pc < 0x400000 then [iMov32ri prof rdx pc] else [iMov32ri prof rdx pc, iMov32ri prof rcx 0]

theorem args_emits {prof : Profile} (b : CodeBuf) (pc : UInt32) : Emits b (emitSpentArgs b pc) (argInsns prof pc) := by
  unfold emitSpentArgs argInsns
  split
  · exact emits_mov32ri _ _ rdx pc
  · exact .cons (emits_mov32ri _ _ rdx pc) (emits_mov32ri _ _ rcx 0)

theorem args_run {prof : Profile} (pc : UInt32) (G : Gprs) : RegInsn.Pre (argInsns prof pc) G ∧ ArgsIn pc (RegInsn.run (argInsns prof pc) G) ∧
    ∀ r, r ≠ rcx → r ≠ rdx → (RegInsn.run (argInsns prof pc) G).get r = G.get r := by
  unfold argInsns ArgsIn
  split
  · rename_i h
    refine ⟨⟨trivial, trivial⟩, ⟨?_, fun hn => absurd h hn⟩, fun r _ h2 => ?_⟩ <;> simp only [RegInsn.run, iMov32ri, RegInsn.set1]
    · exact gprs_get_set_self _ _ _
    · exact gprs_get_set_ne _ (Ne.symm h2) _
  · refine ⟨⟨trivial, trivial, trivial⟩, ⟨?_, fun _ => ?_⟩, fun r h1 h2 => ?_⟩ <;> simp only [RegInsn.run, iMov32ri, RegInsn.set1]
    · exact (gprs_get_set_ne _ (by decide) _).trans (gprs_get_set_self _ _ _)
    · exact gprs_get_set_self _ _ _
    · exact (gprs_get_set_ne _ (Ne.symm h1) _).trans (gprs_get_set_ne _ (Ne.symm h2) _)

/-! ## Flags -/

theorem flag_spent {prof : Profile} {G : Gprs} {x : Int64} (h : G.get x64Cu = x.toBitVec) :
    FlagInsn prof (test64rr x64Cu x64Cu) G .le (decide (x ≤ 0)) := fun s htf hg hb => by
  refine (step_test64rr prof s x64Cu x64Cu htf hb).mono fun s' ⟨h1, af, h2⟩ => ⟨h1, ?_⟩
  rw [h2, hg, h]
  refine (X64Lazy.rflags_cond_le_test_self x.toBitVec _ af).trans ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact (X64Lazy.int64_le_zero_iff x).symm

theorem flag_left {prof : Profile} {G : Gprs} {x : BitVec 64} {k : Nat} (h : G.get x64Cu = x) (hk : k < 2 ^ 31) :
    FlagInsn prof (alu64ri32 .cmp x64Cu (Int32.ofInt k)) G .ne (x != BitVec.ofNat 64 k) := fun s htf hg hb => by
  refine (step_cmp64ri32 prof s x64Cu (Int32.ofInt k) htf hb).mono fun s' ⟨h1, h2⟩ => ⟨h1, ?_⟩
  rw [h2, hg, h, int32_ofNat_lt31_sext64 k hk]
  exact rflags_cond_ne_sub x (BitVec.ofNat 64 k) _

theorem flag_short {prof : Profile} {G : Gprs} {x : Int64} {n : Nat} (h : G.get x64Cu = x.toBitVec) (hn : n < 2 ^ 31) :
    FlagInsn prof (alu64ri32 .cmp x64Cu (Int32.ofInt n)) G .l (decide (x.toInt < n)) := fun s htf hg hb => by
  refine (step_cmp64ri32 prof s x64Cu (Int32.ofInt n) htf hb).mono fun s' ⟨h1, h2⟩ => ⟨h1, ?_⟩
  rw [h2, hg, h, int32_ofNat_lt31_sext64 n hn]
  change (Rflags.arith _ _ _ _ _).cond 12 = _
  rw [rflags_cond_l_sub (by omega), BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
  rfl

/-! ## The runs -/

section Runs
variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site} {top F n n' k off off' : Nat} {fast : Bool}
  {b cb : CodeBuf} {offs : Array UInt32} {tid id next : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState}

/-- What a run that writes only the meter register, `rax`, `rcx`, `rdx` and the flags leaves. It keeps the vector registers. -/
theorem host_of_run_all {img : ByteArray} {G : Gprs} (C : HostAt ver cfg a.profile.feat env L top fast F img off n st ms.1)
    (r : Run a.profile env.code.base ms.1 k off' G) (hG : ∀ r, r ≠ x64Cu → r ≠ rax → r ≠ rcx → r ≠ rdx → G.get r = ms.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 n') :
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
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 n') :
    ∃ mt, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F img off' n' st mt.1 ∧ mt.1.cpu.vec = ms.1.cpu.vec :=
  have ⟨mt, hs, C, hv, _⟩ := host_of_run_all C r (fun r h1 h2 h3 _ => hG r h1 h2 h3) hcu
  ⟨mt, hs, C, hv⟩

theorem host_of_run {img : ByteArray} {G : Gprs} (C : HostAt ver cfg a.profile.feat env L top fast F img off n st ms.1)
    (r : Run a.profile env.code.base ms.1 k off' G) (hG : ∀ r, r ≠ x64Cu → r ≠ rax → r ≠ rcx → G.get r = ms.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 n') :
    ∃ mt, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F img off' n' st mt.1 :=
  have ⟨mt, hs, C, _⟩ := host_of_run_vec C r hG hcu
  ⟨mt, hs, C⟩

theorem small (o : Nat) : x64RemapOff cb offs o ≤ o := x64RemapOff_le_self _ _ _

/-- **A gate**: the pc for the stub, a comparison `tb` with the meter that decides `cc`, and the branch to the stub. -/
theorem gate_host {pc : UInt32} {cc : X64Cond} {tb : List Byte} {taken : Bool} {b' : CodeBuf}
    (hflag : ∀ G : Gprs, G.get x64Cu = st.vm.cu.toBitVec → FlagInsn a.profile tb G cc taken)
    (hb' : b'.bytes = CodeBuf.pushBytes (emitSpentArgs b pc).bytes (tb.map byteToU8)) (hf' : b'.fixups = (emitSpentArgs b pc).fixups)
    (gb : Grew (emitSpentArgs b pc) b')
    (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b) (hid : IdAt cb offs tid id)
    (ext : X64Ext (emitJccFixup b' cc id) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧ ArgsIn pc mt.1.cpu.gpr ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (if taken then x64RemapOff cb offs offs[id.toNat]!.toNat else x64RemapOff cb offs (emitJccFixup b' cc id).bytes.size) 0 st mt.1 := by
  have hcu : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by rw [C.rel.2]; exact BitVec.sub_zero _
  have hle := ext.bytes.1
  obtain ⟨x1, -⟩ := ext_of_jcc wf ext
  have h1 := x1.bytes.1
  have gA : Grew b (emitSpentArgs b pc) := inferInstance
  have l2 := gb.le
  have hwA := (gA.ext (by omega) hw).2
  have hw1 := (gb.ext (by omega) hwA).2
  have x0 := (gb.ext (by omega) hwA).1.trans x1
  have eA := args_emits (prof := a.profile) b pc
  obtain ⟨hA, e0⟩ := lay_bytes offs tid hw wf eA.1 eA.2 x0
  obtain ⟨hb, e1⟩ := lay_bytes offs tid hwA wf hb' hf' x1
  obtain ⟨hJ, e2⟩ := lay_jcc offs tid hw1 wf ext hid.lt hid.le
  obtain ⟨p1, p2, p3⟩ := args_run (prof := a.profile) pc ms.1.cpu.gpr
  have hcu' := (p3 x64Cu (by decide) (by decide)).trans hcu
  have r := (Run.start C.rel.1.1 C.at_.1).seq C.at_.2 (argInsns a.profile pc) hA p1
  rw [← e0] at r
  have r := r.cmpJcc C.at_.2 (hflag _ hcu') hb (by rw [← e1]; exact hJ) (fun _ => hid.inside)
    (by have := small (cb := cb) (offs := offs) (emitJccFixup b' cc id).bytes.size; rw [e2] at this; omega)
    (by have := small (cb := cb) (offs := offs) offs[id.toNat]!.toNat; have := hid.le; omega)
  rw [← e2] at r
  obtain ⟨mt, hs, h, hv, hg⟩ := host_of_run_all (n' := 0) C r (fun r _ _ h1 h2 => p3 r h1 h2) (by rw [hcu']; exact (BitVec.sub_zero _).symm)
  exact ⟨_, mt, hs, hv, by rw [hg]; exact p2, h⟩

/-- **The gate in front of a slot.** -/
theorem spentGate_host {T : FixedTargets} {pc : UInt32} (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b)
    (hid : IdAt cb offs tid (spentTarget T pc)) (ext : X64Ext (emitSpentGate b T pc) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧ ArgsIn pc mt.1.cpu.gpr ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (if st.vm.cu ≤ 0 then x64RemapOff cb offs offs[(spentTarget T pc).toNat]!.toNat else x64RemapOff cb offs (emitSpentGate b T pc).bytes.size) 0 st mt.1 := by
  have h := gate_host (pc := pc) (cc := .le) (taken := decide (st.vm.cu ≤ 0)) (b' := emitTest64rr (emitSpentArgs b pc) x64Cu x64Cu)
    (fun G hG => flag_spent hG) (emitTest64rr_bytes _ x64Cu x64Cu) rfl inferInstance wf hsize hw hid ext C
  simp only [decide_eq_true_eq] at h
  exact h

/-- **The gate in front of `n` units.** -/
theorem shortGate_host {T : FixedTargets} {pc : UInt32} (hn : n < 2 ^ 31) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b)
    (hid : IdAt cb offs tid (spentTarget T pc)) (ext : X64Ext (emitShortGate b T pc n) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧ ArgsIn pc mt.1.cpu.gpr ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (if st.vm.cu.toInt < n then x64RemapOff cb offs offs[(spentTarget T pc).toNat]!.toNat else x64RemapOff cb offs (emitShortGate b T pc n).bytes.size) 0 st mt.1 := by
  obtain ⟨k, mt, h1, -, h2, h3⟩ := gate_host (pc := pc) (cc := .l) (taken := decide (st.vm.cu.toInt < n)) (b' := emitAlu64ri32 (emitSpentArgs b pc) .cmp x64Cu (Int32.ofInt n))
    (fun G hG => flag_short hG hn) (emitAlu64ri32_bytes _ .cmp x64Cu (Int32.ofInt n)) rfl inferInstance wf hsize hw hid ext C
  simp only [decide_eq_true_eq] at h3
  exact ⟨k, mt, h1, h2, h3⟩

/-- **The debit.** -/
theorem pay_host_vec (wf : X64RelaxFixupsWf cb) (hw : CodeBufFixupsWf b) (hn : n < 2 ^ 31) (ext : X64Ext (pay b n) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs (pay b n).bytes.size) n st mt.1 := by
  have hcu : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by rw [C.rel.2]; exact BitVec.sub_zero _
  obtain ⟨hb, e1⟩ := lay_bytes offs tid hw wf (emitAlu64ri32_bytes b .sub x64Cu (Int32.ofInt n)) rfl ext
  have r := (Run.start C.rel.1.1 C.at_.1).seq C.at_.2 [iAlu64ri a.profile .sub (by decide) x64Cu (Int32.ofInt n)]
    (by simpa [RegInsn.bytes, iAlu64ri, RegInsn.set1] using hb) ⟨trivial, trivial⟩
  have e2 : x64RemapOff cb offs b.bytes.size + (RegInsn.bytes [iAlu64ri a.profile .sub (by decide) x64Cu (Int32.ofInt n)]).length =
      x64RemapOff cb offs (pay b n).bytes.size := by
    unfold pay; rw [e1]; simp [RegInsn.bytes, iAlu64ri, RegInsn.set1]
  rw [e2] at r
  obtain ⟨mt, hs, h, hv⟩ := host_of_run_vec (n' := n) C r (fun r hr _ _ => by
      simp only [RegInsn.run, iAlu64ri, RegInsn.set1]; exact gprs_get_set_ne _ (Ne.symm hr) _) (by
      simp only [RegInsn.run, iAlu64ri, RegInsn.set1]
      rw [gprs_get_set_self, hcu, int32_ofNat_lt31_sext64 n hn]; rfl)
  exact ⟨_, mt, hs, hv, h⟩

theorem pay_host (wf : X64RelaxFixupsWf cb) (hw : CodeBufFixupsWf b) (hn : n < 2 ^ 31) (ext : X64Ext (pay b n) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs (pay b n).bytes.size) n st mt.1 :=
  have ⟨k, mt, hs, _, C⟩ := pay_host_vec wf hw hn ext C
  ⟨k, mt, hs, C⟩

/-- **A rung**: with `k` units or more left. -/
theorem rung_host (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b) (hk : k < 2 ^ 31)
    {T : FixedTargets} {pc : UInt32} (hid : IdAt cb offs tid (spentTarget T pc)) (hnx : IdAt cb offs tid next) (ext : X64Ext (emitRung b T k pc next) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (j : Nat) (mt : X64Arch.MachineState), StepN a.machine j ms mt ∧
      ((st.vm.cu.toInt = k ∧ ArgsIn pc mt.1.cpu.gpr ∧ HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offs[(spentTarget T pc).toNat]!.toNat) k st mt.1) ∨
        (st.vm.cu.toInt ≠ k ∧ HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offs[next.toNat]!.toNat) 0 st mt.1)) := by
  have hcu : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by rw [C.rel.2]; exact BitVec.sub_zero _
  have hval : (st.vm.cu.toBitVec != BitVec.ofNat 64 k) = decide (st.vm.cu.toInt ≠ k) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
    refine not_congr ⟨fun h => ?_, fun h => BitVec.eq_of_toInt_eq ?_⟩
    · show st.vm.cu.toBitVec.toInt = k
      rw [h, BitVec.toInt_ofNat']; exact Int.bmod_eq_of_le (by omega) (by omega)
    · rw [BitVec.toInt_ofNat']; exact Eq.trans h (Int.bmod_eq_of_le (by omega) (by omega)).symm
  unfold emitRung at ext
  generalize spentTarget T pc = id at ext hid ⊢
  generalize hb1 : emitAlu64ri32 b .cmp x64Cu (Int32.ofInt k) = b1 at ext
  generalize hb2 : emitJccFixup b1 .ne next = b2 at ext
  dsimp only at ext
  generalize hb3 : emitSpentArgs (emitAlu32rr b2 .xor x64Cu x64Cu) pc = b3 at ext
  have gJ : Grew b3 (emitJmpFixup b3 id) := inferInstance
  have g3 : Grew b2 b3 := by rw [← hb3]; infer_instance
  have g2 : Grew b1 b2 := by rw [← hb2]; infer_instance
  have g1 : Grew b b1 := by rw [← hb1]; infer_instance
  have l1 := g1.le; have l2 := g2.le; have l3 := g3.le; have l4 := gJ.le
  have hle := ext.bytes.1
  have hw1 := (g1.ext (by omega) hw).2
  have hw2 := (g2.ext (by omega) hw1).2
  have hw3 := (g3.ext (by omega) hw2).2
  have x3 := (gJ.ext (by omega) hw3).1.trans ext
  have x2 := (g3.ext (by omega) hw2).1.trans x3
  have x1 := (g2.ext (by omega) hw1).1.trans x2
  obtain ⟨hb, e1⟩ := lay_bytes offs tid hw wf (b' := b1) (by rw [← hb1]; exact emitAlu64ri32_bytes b .cmp x64Cu (Int32.ofInt k)) (by rw [← hb1]; rfl) x1
  obtain ⟨hJ, e2⟩ := lay_jcc offs tid hw1 wf (by rw [hb2]; exact x2) hnx.lt hnx.le
  rw [hb2] at e2
  have sm := fun o => small (cb := cb) (offs := offs) o
  have r := (Run.start C.rel.1.1 C.at_.1).cmpJcc C.at_.2 (flag_left (prof := a.profile) hcu hk) hb (by rw [← e1]; exact hJ) (fun _ => hnx.inside)
    (by have := sm b2.bytes.size; rw [e2] at this; omega) (by have := sm offs[next.toNat]!.toNat; have := hnx.le; omega)
  rw [← e2, hval] at r
  by_cases h0 : st.vm.cu.toInt = k
  · rw [ite_eq_right (by simpa using h0)] at r
    have eA : Emits b2 b3 (iAlu32rr a.profile .xor (by decide) x64Cu x64Cu :: argInsns a.profile pc) := by
      rw [← hb3]; exact .cons (.one _ (emitAlu32rr_bytes b2 .xor x64Cu x64Cu) rfl) (args_emits _ pc)
    obtain ⟨hb', e3⟩ := lay_bytes offs tid hw2 wf eA.1 eA.2 x3
    obtain ⟨p1, p2, p3⟩ := args_run (prof := a.profile) pc (RegInsn.run [iAlu32rr a.profile .xor (by decide) x64Cu x64Cu] ms.1.cpu.gpr)
    have r2 := r.seq C.at_.2 (iAlu32rr a.profile .xor (by decide) x64Cu x64Cu :: argInsns a.profile pc) hb' ⟨trivial, p1⟩
    rw [← e3] at r2
    have r3 := run_jmp r2 C.at_.2 (lay_jmp hw3 wf ext hid.lt hid.le) hid.inside
      (by have := sm b3.bytes.size; have : (emitJmpFixup b3 id).bytes.size = b3.bytes.size + 5 := by
            rw [X64SlowSite.emitJmpFixup_eq]; exact CodeBuf.pushBytes_size _ _
          omega)
      (by have := sm offs[id.toNat]!.toNat; have := hid.le; omega)
    obtain ⟨mt, hs, h, -, hg⟩ := host_of_run_all (n' := k) C r3 (fun r hr _ h1 h2 => by
        refine (p3 r h1 h2).trans ?_
        simp only [RegInsn.run, iAlu32rr, RegInsn.set1]; exact gprs_get_set_ne _ (Ne.symm hr) _) (by
        refine (p3 x64Cu (by decide) (by decide)).trans ?_
        simp only [RegInsn.run, iAlu32rr, RegInsn.set1]
        rw [gprs_get_set_self]
        have e : st.vm.cu.toBitVec = BitVec.ofNat 64 k := by
          have := hval; rw [decide_eq_false (by simpa using h0)] at this; simpa using this
        rw [e, BitVec.sub_self]
        simp [evalX64Alu])
    exact ⟨_, mt, hs, .inl ⟨h0, by rw [hg]; exact p2, h⟩⟩
  · rw [ite_eq_left (by simpa using h0)] at r
    obtain ⟨mt, hs, h⟩ := host_of_run (n' := 0) C r (fun _ _ _ _ => rfl) (by rw [hcu]; exact (BitVec.sub_zero _).symm)
    exact ⟨_, mt, hs, .inr ⟨h0, h⟩⟩

/-- **The refund in front of the copy.** -/
theorem refund_host {c : UInt32} (wf : X64RelaxFixupsWf cb) (hw : CodeBufFixupsWf b) (hc : c.toNat < 2 ^ 31)
    (ext : X64Ext (emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 c)) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) c.toNat st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 c)).bytes.size) 0 st mt.1 := by
  obtain ⟨hb, e1⟩ := lay_bytes offs tid hw wf (emitAlu64ri32_bytes b .add x64Cu (Int32.ofUInt32 c)) rfl ext
  have r := (Run.start C.rel.1.1 C.at_.1).seq C.at_.2 [iAlu64ri a.profile .add (by decide) x64Cu (Int32.ofUInt32 c)]
    (by simpa [RegInsn.bytes, iAlu64ri, RegInsn.set1] using hb) ⟨trivial, trivial⟩
  have e2 : x64RemapOff cb offs b.bytes.size + (RegInsn.bytes [iAlu64ri a.profile .add (by decide) x64Cu (Int32.ofUInt32 c)]).length =
      x64RemapOff cb offs (emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 c)).bytes.size := by
    rw [e1]; simp [RegInsn.bytes, iAlu64ri, RegInsn.set1]
  rw [e2] at r
  obtain ⟨mt, hs, h⟩ := host_of_run (n' := 0) C r (fun r hr _ _ => by
      simp only [RegInsn.run, iAlu64ri, RegInsn.set1]; exact gprs_get_set_ne _ (Ne.symm hr) _) (by
      simp only [RegInsn.run, iAlu64ri, RegInsn.set1]
      rw [gprs_get_set_self, C.rel.2, ofUInt32_sext64 c hc]
      show _ - _ + _ = _
      rw [BitVec.sub_add_cancel]; exact (BitVec.sub_zero _).symm)
  exact ⟨_, mt, hs, h⟩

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

#trjitt_verify_axioms spentGate_host
#trjitt_verify_axioms shortGate_host
#trjitt_verify_axioms pay_host
#trjitt_verify_axioms rung_host
#trjitt_verify_axioms refund_host
#trjitt_verify_axioms jump_host
#trjitt_verify_axioms split_host

end Trjitt.Backend.X64Native
