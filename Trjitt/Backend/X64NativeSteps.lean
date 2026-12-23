import Trjitt.Backend.X64BlockCompiled
import Trjitt.Backend.X64SymRun
import Trjitt.Backend.X64JumpRun
import Trjitt.Backend.X64ConstDivSeq
import Trjitt.Backend.X64LazyMeterProofs

/-!
# The meter code of a block written out slot by slot

A block with a macro whose price depends on the data has a native copy for guests that cannot pay for it whole. In front of every slot the
copy looks at the meter: `door` leaves to a trap stub when it is spent, `rung k` when exactly `k` units are left. The theorems run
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

/-- Leave to stub `id` when no unit is left. -/
def door (b : CodeBuf) (id : UInt32) : CodeBuf := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le id

/-- Take `n` units. -/
def pay (b : CodeBuf) (n : Nat) : CodeBuf := emitAlu64ri32 b .sub x64Cu (Int32.ofInt n)

/-- Leave to stub `id` with an empty meter when exactly `k` units are left, else go on at `next`. -/
def rung (b : CodeBuf) (k : Nat) (id next : UInt32) : CodeBuf :=
  emitJmpFixup (emitAlu32rr (emitJccFixup (emitAlu64ri32 b .cmp x64Cu (Int32.ofInt k)) .ne next) .xor x64Cu x64Cu) id

instance grew_door {b0 : CodeBuf} (b : CodeBuf) (id : UInt32) [Grew b0 b] : Grew b0 (door b id) := by unfold door; infer_instance
instance grew_pay {b0 : CodeBuf} (b : CodeBuf) (n : Nat) [Grew b0 b] : Grew b0 (pay b n) := by unfold pay; infer_instance
instance grew_rung {b0 : CodeBuf} (b : CodeBuf) (k : Nat) (id next : UInt32) [Grew b0 b] : Grew b0 (rung b k id next) := by
  unfold rung; infer_instance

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

/-! ## The runs -/

section Runs
variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site} {top F n n' k off off' : Nat} {fast : Bool}
  {b cb : CodeBuf} {offs : Array UInt32} {tid id next : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState}

/-- What a run that writes only the meter register, `rax`, `rcx` and the flags leaves. It keeps the vector registers. -/
theorem host_of_run_vec {img : ByteArray} {G : Gprs} (C : HostAt ver cfg a.profile.feat env L top fast F img off n st ms.1)
    (r : Run a.profile env.code.base ms.1 k off' G) (hG : ∀ r, r ≠ x64Cu → r ≠ rax → r ≠ rcx → G.get r = ms.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 n') :
    ∃ mt, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F img off' n' st mt.1 ∧ mt.1.cpu.vec = ms.1.cpu.vec := by
  obtain ⟨mt, hs, h⟩ := a.of_execSteps r ms.2
  obtain ⟨HL, hM⟩ := C.inv.mem
  have key : ∀ r : X64Reg, (((regBit x64Cu.val ||| regBit rax.val ||| regBit rcx.val ||| flagsBit) &&& regBit r.val) == 0) = true → r ≠ x64Cu ∧ r ≠ rax ∧ r ≠ rcx := by decide
  have hf : X64Frame a.profile.feat defaultZoneMap (regBit x64Cu.val ||| regBit rax.val ||| regBit rcx.val ||| flagsBit) 0 ms.1 mt.1 :=
    x64Frame_of_stateAt_mask h (fun r hr => hG r (key r hr).1 (key r hr).2.1 (key r hr).2.2) (by decide)
  refine ⟨mt, hs, ⟨⟨⟨h.tf_false, C.rel.1.2.1, fun i => ?_⟩, by rw [h.gprs_eq]; exact hcu⟩,
    ⟨h.rip_eq, loadedX64_of_same_mem_pkru C.at_.2 (by rw [h.proc_eq]) h.pkru_eq⟩,
    ⟨HL, memInv_quiet (st' := st) ⟨quietFrame hf (by decide), rfl, rfl, rfl⟩ hM⟩, C.inv.frame⟩, h.vec_eq⟩
  rw [h.gprs_eq, hG _ (hostReg_ne_x64Cu i) (hostReg_ne_rax i) (hostReg_ne_rcx i)]
  exact C.rel.1.2.2 i

theorem host_of_run {img : ByteArray} {G : Gprs} (C : HostAt ver cfg a.profile.feat env L top fast F img off n st ms.1)
    (r : Run a.profile env.code.base ms.1 k off' G) (hG : ∀ r, r ≠ x64Cu → r ≠ rax → r ≠ rcx → G.get r = ms.1.cpu.gpr.get r)
    (hcu : G.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 n') :
    ∃ mt, StepN a.machine k ms mt ∧ HostAt ver cfg a.profile.feat env L top fast F img off' n' st mt.1 :=
  have ⟨mt, hs, C, _⟩ := host_of_run_vec C r hG hcu
  ⟨mt, hs, C⟩

theorem small (o : Nat) : x64RemapOff cb offs o ≤ o := x64RemapOff_le_self _ _ _

/-- **The door.** -/
theorem door_host_vec (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b) (hid : IdAt cb offs tid id)
    (ext : X64Ext (door b id) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (if st.vm.cu ≤ 0 then x64RemapOff cb offs offs[id.toNat]!.toNat else x64RemapOff cb offs (door b id).bytes.size) 0 st mt.1 := by
  have hcu : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by rw [C.rel.2]; exact BitVec.sub_zero _
  have hle := ext.bytes.1
  obtain ⟨x1, w1⟩ := ext_of_jcc wf ext
  have g1 : Grew b (emitTest64rr b x64Cu x64Cu) := inferInstance
  have hw1 := (g1.ext (by have := x1.bytes.1; omega) hw).2
  obtain ⟨hb, e1⟩ := lay_bytes offs tid hw wf (emitTest64rr_bytes b x64Cu x64Cu) rfl x1
  obtain ⟨hJ, e2⟩ := lay_jcc offs tid hw1 wf ext hid.lt hid.le
  have r := (Run.start C.rel.1.1 C.at_.1).cmpJcc C.at_.2 (flag_spent (prof := a.profile) hcu) hb (by rw [← e1]; exact hJ) (fun _ => hid.inside)
    (by have := small (cb := cb) (offs := offs) (emitJccFixup (emitTest64rr b x64Cu x64Cu) .le id).bytes.size; rw [e2] at this; unfold door at hle; omega)
    (by have := small (cb := cb) (offs := offs) offs[id.toNat]!.toNat; have := hid.le; omega)
  rw [← e2] at r
  obtain ⟨mt, hs, h, hv⟩ := host_of_run_vec (n' := 0) C r (fun _ _ _ _ => rfl) (by rw [hcu]; exact (BitVec.sub_zero _).symm)
  refine ⟨_, mt, hs, hv, ?_⟩
  by_cases h0 : st.vm.cu ≤ 0
  · rw [ite_eq_left h0]; rwa [ite_eq_left (by exact decide_eq_true h0)] at h
  · rw [ite_eq_right h0]; rwa [ite_eq_right (by simpa using h0)] at h

theorem door_host (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (hw : CodeBufFixupsWf b) (hid : IdAt cb offs tid id)
    (ext : X64Ext (door b id) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (if st.vm.cu ≤ 0 then x64RemapOff cb offs offs[id.toNat]!.toNat else x64RemapOff cb offs (door b id).bytes.size) 0 st mt.1 :=
  have ⟨k, mt, hs, _, C⟩ := door_host_vec wf hsize hw hid ext C
  ⟨k, mt, hs, C⟩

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
    (hid : IdAt cb offs tid id) (hnx : IdAt cb offs tid next) (ext : X64Ext (rung b k id next) cb)
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) 0 st ms.1) :
    ∃ (j : Nat) (mt : X64Arch.MachineState), StepN a.machine j ms mt ∧
      ((st.vm.cu.toInt = k ∧ HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offs[id.toNat]!.toNat) k st mt.1) ∨
        (st.vm.cu.toInt ≠ k ∧ HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offs[next.toNat]!.toNat) 0 st mt.1)) := by
  have hcu : ms.1.cpu.gpr.get x64Cu = st.vm.cu.toBitVec := by rw [C.rel.2]; exact BitVec.sub_zero _
  have hval : (st.vm.cu.toBitVec != BitVec.ofNat 64 k) = decide (st.vm.cu.toInt ≠ k) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
    refine not_congr ⟨fun h => ?_, fun h => BitVec.eq_of_toInt_eq ?_⟩
    · show st.vm.cu.toBitVec.toInt = k
      rw [h, BitVec.toInt_ofNat']; exact Int.bmod_eq_of_le (by omega) (by omega)
    · rw [BitVec.toInt_ofNat']; exact Eq.trans h (Int.bmod_eq_of_le (by omega) (by omega)).symm
  unfold rung at ext
  generalize hb1 : emitAlu64ri32 b .cmp x64Cu (Int32.ofInt k) = b1 at ext
  generalize hb2 : emitJccFixup b1 .ne next = b2 at ext
  generalize hb3 : emitAlu32rr b2 .xor x64Cu x64Cu = b3 at ext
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
    obtain ⟨hb', e3⟩ := lay_bytes offs tid hw2 wf (b' := b3) (by rw [← hb3]; exact emitAlu32rr_bytes b2 .xor x64Cu x64Cu) (by rw [← hb3]; rfl) x3
    have r2 := r.seq C.at_.2 [iAlu32rr a.profile .xor (by decide) x64Cu x64Cu] (by simpa [RegInsn.bytes, iAlu32rr, RegInsn.set1] using hb') ⟨trivial, trivial⟩
    have e4 : x64RemapOff cb offs b2.bytes.size + (RegInsn.bytes [iAlu32rr a.profile .xor (by decide) x64Cu x64Cu]).length =
        x64RemapOff cb offs b3.bytes.size := by rw [e3]; simp [RegInsn.bytes, iAlu32rr, RegInsn.set1]
    rw [e4] at r2
    have r3 := run_jmp r2 C.at_.2 (lay_jmp hw3 wf ext hid.lt hid.le) hid.inside
      (by have := sm b3.bytes.size; have : (emitJmpFixup b3 id).bytes.size = b3.bytes.size + 5 := by
            rw [X64SlowSite.emitJmpFixup_eq]; exact CodeBuf.pushBytes_size _ _
          omega)
      (by have := sm offs[id.toNat]!.toNat; have := hid.le; omega)
    obtain ⟨mt, hs, h⟩ := host_of_run (n' := k) C r3 (fun r hr _ _ => by
        simp only [RegInsn.run, iAlu32rr, RegInsn.set1]; exact gprs_get_set_ne _ (Ne.symm hr) _) (by
        simp only [RegInsn.run, iAlu32rr, RegInsn.set1]
        rw [gprs_get_set_self]
        have e : st.vm.cu.toBitVec = BitVec.ofNat 64 k := by
          have := hval; rw [decide_eq_false (by simpa using h0)] at this; simpa using this
        rw [e, BitVec.sub_self]
        simp [evalX64Alu])
    exact ⟨_, mt, hs, .inl ⟨h0, h⟩⟩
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

#trjitt_verify_axioms door_host
#trjitt_verify_axioms pay_host
#trjitt_verify_axioms rung_host
#trjitt_verify_axioms refund_host
#trjitt_verify_axioms jump_host
#trjitt_verify_axioms split_host

end Trjitt.Backend.X64Native
