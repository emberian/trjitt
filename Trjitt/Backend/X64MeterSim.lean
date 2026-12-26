-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64BranchSites
import Trjitt.Backend.X64MeterCheck

/-!
# Machine-level simulation of x86-64 meter heads, second looks, and indirect-call doors

Simulates every meter sequence emitted by `X64Emit`:
* `sim_meter_sub`: `sub r15, charge` (signed `Int32`), shifting `X64Boundary` debit by `+charge`.
* `sim_meter_door`: cold indirect-call door `add r15, phi; jmp block`, shifting debit by `-phi`.
* `sim_meter_test_jl`: `test r15, r15; jl tgt` (`charge == 0, test = true`).
* `sim_meter_sub_jl`: `sub r15, charge; jl tgt` (`charge ≠ 0, test = true`).
* `sim_meter_look`: out-of-line second look `cmp r15, mark; jl ooc; jmp back`.
* `sim_meter_emit`: unified 2-outcome theorem for `Meter.emit st m` (either exits to `oocPureShared`
  with `m.test = true ∧ v < m.paid ∧ v < m.sure`, or enters the block body with debit `m.paid + β`).
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64MeterSim

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64MeterCheck

/-! ## 1. Signed `Int32` sign-extension and flag helpers -/

theorem int32_ofInt_sext64 (c : Int) (hlo : -(2 ^ 31 : Int) ≤ c) (hhi : c < 2 ^ 31) :
    (Int32.ofInt c).toBitVec.signExtend 64 = BitVec.ofInt 64 c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  change (BitVec.ofInt 32 c).toInt = c.bmod (2 ^ 64)
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]

theorem int32_ofInt_toInt_exact (c : Int) (hlo : -(2 ^ 31 : Int) ≤ c) (hhi : c < 2 ^ 31) :
    (Int32.ofInt c).toInt = c := by
  change (BitVec.ofInt 32 c).toInt = c
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

theorem int32_sext64_toInt (imm : Int32) : (imm.toBitVec.signExtend 64).toInt = imm.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl

theorem bitvec_ofInt_sub (w : Nat) (a b : Int) :
    BitVec.ofInt w a - BitVec.ofInt w b = BitVec.ofInt w (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  rfl

theorem rflags_cond_l_test_self (x : BitVec 64) (f : Rflags) (af : Bool) :
    (Rflags.arith f (x &&& x) false false af).cond X64Cond.l.code = decide (x.toInt < 0) := by
  change (((x &&& x).msb != false) = decide (x.toInt < 0))
  rw [BitVec.and_self, Bool.bne_false, BitVec.msb_eq_toInt]

theorem boundary_toInt_exact {s : ZellicX86.State} {st : PackedIrState} {d : Int}
    (h : X64Boundary s st d) {v : Int} (hv : v = st.vm.cu.toInt - d)
    (hlo : -(2 ^ 63 : Int) ≤ v) (hhi : v < 2 ^ 63) :
    (s.cpu.gpr.get x64Cu).toInt = v := by
  rw [h.2]
  have h1 : st.vm.cu.toBitVec = BitVec.ofInt 64 st.vm.cu.toInt := by
    rw [← BitVec.ofInt_toInt (x := st.vm.cu.toBitVec)]; rfl
  rw [h1, bitvec_ofInt_sub, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega), hv]

theorem frame_of_cu_only {feat : Features} {s t : ZellicX86.State} {val : BitVec 64}
    (htf : t.cpu.rflags.tf = false) (hpk : t.cpu.pkru = s.cpu.pkru)
    (hproc : t.proc = s.proc) (hvec : t.cpu.vec = s.cpu.vec)
    (hth : t.thread = s.thread)
    (hacdf : (t.cpu.rflags.ac, t.cpu.rflags.df) = (s.cpu.rflags.ac, s.cpu.rflags.df))
    (hgpr : t.cpu.gpr = s.cpu.gpr.set x64Cu val) :
    X64Frame feat defaultZoneMap hotMask 0 s t ∧ ∀ r, r ≠ x64Cu → t.cpu.gpr.get r = s.cpu.gpr.get r := by
  refine ⟨X64Frame.of_proc_eq htf hpk hproc hvec hth hacdf (fun reg hreg => ?_) (fun h0 => absurd h0 (by decide)),
    fun r hr => by rw [hgpr, gprs_get_set_ne _ hr.symm]⟩
  rw [hgpr, gprs_get_set_ne _ (hotMask_ne_cu reg hreg)]

theorem frame_of_same_gpr {feat : Features} {s t : ZellicX86.State}
    (htf : t.cpu.rflags.tf = false) (hpk : t.cpu.pkru = s.cpu.pkru)
    (hproc : t.proc = s.proc) (hvec : t.cpu.vec = s.cpu.vec)
    (hth : t.thread = s.thread)
    (hacdf : (t.cpu.rflags.ac, t.cpu.rflags.df) = (s.cpu.rflags.ac, s.cpu.rflags.df))
    (hgpr : t.cpu.gpr = s.cpu.gpr) :
    X64Frame feat defaultZoneMap hotMask 0 s t ∧ ∀ r, r ≠ x64Cu → t.cpu.gpr.get r = s.cpu.gpr.get r :=
  ⟨X64Frame.of_proc_eq htf hpk hproc hvec hth hacdf (fun _ _ => by rw [hgpr]) (fun h0 => absurd h0 (by decide)),
   fun _ _ => by rw [hgpr]⟩

theorem x64Boundary_sub_cu {s t : ZellicX86.State} {st : PackedIrState} {d c : Int}
    (hrel : X64Boundary s st d) (hlo : -(2 ^ 31 : Int) ≤ c) (hhi : c < 2 ^ 31)
    (htf : t.cpu.rflags.tf = false)
    (hgpr : t.cpu.gpr = s.cpu.gpr.set x64Cu (s.cpu.gpr.get x64Cu - (Int32.ofInt c).toBitVec.signExtend 64)) :
    X64Boundary t st (d + c) := by
  refine ⟨⟨htf, hrel.1.2.1, fun i => by rw [hgpr, gprs_get_set_ne _ (hostReg_ne_x64Cu i).symm]; exact hrel.1.2.2 i⟩, ?_⟩
  rw [hgpr, gprs_get_set_self, hrel.2, int32_ofInt_sext64 c hlo hhi, BitVec.sub_sub, ← BitVec.ofInt_add]

theorem x64Boundary_add_cu {s t : ZellicX86.State} {st : PackedIrState} {d c : Int}
    (hrel : X64Boundary s st d) (hlo : -(2 ^ 31 : Int) ≤ c) (hhi : c < 2 ^ 31)
    (htf : t.cpu.rflags.tf = false)
    (hgpr : t.cpu.gpr = s.cpu.gpr.set x64Cu (s.cpu.gpr.get x64Cu + (Int32.ofInt c).toBitVec.signExtend 64)) :
    X64Boundary t st (d - c) := by
  refine ⟨⟨htf, hrel.1.2.1, fun i => by rw [hgpr, gprs_get_set_ne _ (hostReg_ne_x64Cu i).symm]; exact hrel.1.2.2 i⟩, ?_⟩
  rw [hgpr, gprs_get_set_self, hrel.2, int32_ofInt_sext64 c hlo hhi]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg]
  congr 1; congr 1; omega

/-! ## 2. `sub r15, charge` (1 step, no test) -/

theorem sim_meter_sub (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {tid : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState} {d charge : Int}
    (hlo : -(2 ^ 31 : Int) ≤ charge) (hhi : charge < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitAlu64ri32 b .sub x64Cu (Int32.ofInt charge)) cb)
    (hrel : X64Boundary ms.1 st d)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 1 ms mt ∧ X64Boundary mt.1 st (d + charge) ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (emitAlu64ri32 b .sub x64Cu (Int32.ofInt charge)).bytes.size) mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧
        ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  have hpure := pure_alu64ri32 b .sub x64Cu (Int32.ofInt charge)
  obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw hpure.1 hpure.2 ext wf
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 (emitAlu64ri32_bytes b .sub x64Cu (Int32.ofInt charge))
  have exec := step_alu64ri32 a.profile ms.1 .sub (by decide) x64Cu (Int32.ofInt charge)
    hrel.1.1 (by rw [hat.1]; exact hcode)
  obtain ⟨mt, hstep, h1⟩ := a.of_execSteps exec ms.2
  have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr.set x64Cu
      (ms.1.cpu.gpr.get x64Cu - (Int32.ofInt charge).toBitVec.signExtend 64) := h1.gprs_eq
  refine ⟨mt, hstep, x64Boundary_sub_cu hrel hlo hhi h1.tf_false hgpr,
    ⟨by rw [h1.rip_eq, hat.1, addr_add_add, hoff, hsz],
     loadedX64_of_same_mem_pkru hat.2 (by rw [h1.proc_eq]) h1.pkru_eq⟩,
    frame_of_cu_only h1.tf_false h1.pkru_eq h1.proc_eq h1.vec_eq h1.thread_eq h1.acdf_eq hgpr⟩

/-! ## 3. Cold indirect-call door: `add r15, phi; jmp pc` (2 steps) -/

theorem sim_meter_door (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid tgt : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState} {d phi : Int}
    (hlo : -(2 ^ 31 : Int) ≤ phi) (hhi : phi < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJmpRelaxFixup (emitAlu64ri32 b .add x64Cu (Int32.ofInt phi)) tgt) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (htgt : tgt.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tgt.toNat]!.toNat)
    (hj : x64RemapOff cb offs offs[tgt.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hrel : X64Boundary ms.1 st d)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ X64Boundary mt.1 st (d - phi) ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs offs[tgt.toNat]!.toNat) mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧
        ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  generalize hb1 : emitAlu64ri32 b .add x64Cu (Int32.ofInt phi) = b1 at ext ⊢
  generalize hb2 : emitJmpRelaxFixup b1 tgt = b2 at ext ⊢
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]; exact pure_alu64ri32 _ _ _ _
  have hw1 : CodeBufFixupsWf b1 := hw.of_appendBytes hpure.1 hpure.2
  have hb2le : b2.bytes.size ≤ cb.bytes.size := ext.bytes.1
  have hle12 : b2.bytes.size = b1.bytes.size + 5 := by rw [← hb2]; exact emitJmpRelaxFixup_size b1 tgt
  have ext1 : X64Ext b1 cb := by
    have h := X64Ext.emitJmpRelaxFixup b1 tgt (by omega)
    rw [hb2] at h; exact h.trans ext
  obtain ⟨hem, hoff⟩ := emittedAt_final offs ptid hw hpure.1 hpure.2 ext1 wf
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 (by rw [← hb1]; exact emitAlu64ri32_bytes b .add x64Cu (Int32.ofInt phi))
  have site := jmpSite (ptid := ptid) hw1 wf (by rw [hb2]; exact ext) htgt hv
  rw [hb2] at site
  have hfallLt : x64RemapOff cb offs b2.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)
  have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
      ∃ s1, StateAt ms.1 s1 (ms.1.cpu.rip.add (alu64ri32 .add x64Cu (Int32.ofInt phi)).length)
          (ms.1.cpu.gpr.set x64Cu (ms.1.cpu.gpr.get x64Cu + (Int32.ofInt phi).toBitVec.signExtend 64)) ∧
        StateAt s1 s' (base.add (x64RemapOff cb offs offs[tgt.toNat]!.toNat)) s1.cpu.gpr) := by
    refine ExecSteps.trans (step_alu64ri32 a.profile ms.1 .add (by decide) x64Cu (Int32.ofInt phi)
      hrel.1.1 (by rw [hat.1]; exact hcode)) (fun s1 h1 => ?_)
    have hload1 := loadedX64_of_same_mem_pkru hat.2 (by rw [h1.proc_eq]) h1.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
      rw [h1.rip_eq, hat.1, addr_add_add, hoff, hsz]
    exact (jmp_either_rel8_or_rel32_spec a.profile s1 base _ _ _ _ hload1 hrip1 h1.tf_false
      (hload1 _ hj).1 hfallLt (by omega) site).mono (fun s' h2 => ⟨s1, h1, h2⟩)
  obtain ⟨mt, hstep, s1, h1, h2⟩ := a.of_execSteps exec ms.2
  have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr.set x64Cu
      (ms.1.cpu.gpr.get x64Cu + (Int32.ofInt phi).toBitVec.signExtend 64) := by
    rw [h2.gprs_eq, h1.gprs_eq]
  refine ⟨mt, hstep, x64Boundary_add_cu hrel hlo hhi h2.tf_false hgpr,
    ⟨h2.rip_eq, loadedX64_of_same_mem_pkru hat.2 (by rw [h2.proc_eq, h1.proc_eq]) (h2.pkru_eq.trans h1.pkru_eq)⟩,
    frame_of_cu_only h2.tf_false (h2.pkru_eq.trans h1.pkru_eq) (h2.proc_eq.trans h1.proc_eq)
      (h2.vec_eq.trans h1.vec_eq) (h2.thread_eq.trans h1.thread_eq) (h2.acdf_eq.trans h1.acdf_eq) hgpr⟩

/-! ## 4. `test r15, r15; jl tgt` (2 steps, `charge == 0`) -/

theorem sim_meter_test_jl (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid tgt : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState} {d : Int}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup (emitTest64rr b x64Cu x64Cu) .l tgt) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (htgt : tgt.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tgt.toNat]!.toNat)
    (hj : x64RemapOff cb offs offs[tgt.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hrel : X64Boundary ms.1 st d)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ X64Boundary mt.1 st d ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (if (ms.1.cpu.gpr.get x64Cu).toInt < 0 then x64RemapOff cb offs offs[tgt.toNat]!.toNat
         else x64RemapOff cb offs (emitJccRelaxFixup (emitTest64rr b x64Cu x64Cu) .l tgt).bytes.size) mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧
        ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  generalize hb1 : emitTest64rr b x64Cu x64Cu = b1 at ext ⊢
  generalize hb2 : emitJccRelaxFixup b1 .l tgt = b2 at ext ⊢
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]
    refine ⟨rfl, ?_⟩
    rw [emitTest64rr_bytes]
    exact (CodeBuf.isPrefix_pushBytes _ _).1
  have hw1 : CodeBufFixupsWf b1 := hw.of_appendBytes hpure.1 hpure.2
  have hb2le : b2.bytes.size ≤ cb.bytes.size := ext.bytes.1
  have hle12 : b2.bytes.size = b1.bytes.size + 6 := by rw [← hb2]; exact emitJccRelaxFixup_size b1 .l tgt
  have ext1 : X64Ext b1 cb := by
    have h := X64Ext.emitJccRelaxFixup b1 .l tgt (by omega)
    rw [hb2] at h; exact h.trans ext
  obtain ⟨hem, hoff⟩ := emittedAt_final offs ptid hw hpure.1 hpure.2 ext1 wf
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 (by rw [← hb1]; exact emitTest64rr_bytes b x64Cu x64Cu)
  have site := jccSite .l (ptid := ptid) hw1 wf (by rw [hb2]; exact ext) htgt hv
  rw [hb2] at site
  have hfallLt : x64RemapOff cb offs b2.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)
  have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
      ∃ s1, StateAtFlags ms.1 s1 (ms.1.cpu.rip.add 3) ms.1.cpu.gpr
          (fun f' => ∃ af, f' = { ms.1.cpu.rflags with rf := false }.arith
            (ms.1.cpu.gpr.get x64Cu &&& ms.1.cpu.gpr.get x64Cu) false false af) ∧
        StateAt s1 s'
          (if { s1.cpu.rflags with rf := false }.cond X64Cond.l.code
           then base.add (x64RemapOff cb offs offs[tgt.toNat]!.toNat)
           else base.add (x64RemapOff cb offs b2.bytes.size)) s1.cpu.gpr) := by
    refine ExecSteps.trans (step_test64rr a.profile ms.1 x64Cu x64Cu hrel.1.1 (by rw [hat.1]; exact hcode))
      (fun s1 h1 => ?_)
    have hload1 := loadedX64_of_same_mem_pkru hat.2 (by rw [h1.base.proc_eq]) h1.base.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
      have hlen3 : (test64rr x64Cu x64Cu).length = 3 := rfl
      rw [h1.base.rip_eq, hat.1, addr_add_add, hoff, hsz, hlen3]
    exact (jcc_either_rel8_or_rel32_spec a.profile s1 base _ .l _ _ _ hload1 hrip1 h1.base.tf_false
      (fun _ => (hload1 _ hj).1) hfallLt (by omega) site).mono (fun s' h2 => ⟨s1, h1, h2⟩)
  obtain ⟨mt, hstep, s1, h1, h2⟩ := a.of_execSteps exec ms.2
  obtain ⟨af, hf⟩ := h1.flags
  have htaken : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code =
      decide ((ms.1.cpu.gpr.get x64Cu).toInt < 0) := by
    rw [rflags_cond_rf_false, hf]
    exact rflags_cond_l_test_self _ _ _
  have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr := h2.gprs_eq.trans h1.base.gprs_eq
  refine ⟨mt, hstep,
    ⟨⟨h2.tf_false, hrel.1.2.1, fun i => by rw [hgpr]; exact hrel.1.2.2 i⟩, by rw [hgpr]; exact hrel.2⟩,
    ⟨by rw [h2.rip_eq, htaken]; by_cases hlt : (ms.1.cpu.gpr.get x64Cu).toInt < 0 <;> simp [hlt],
     loadedX64_of_same_mem_pkru hat.2 (by rw [h2.proc_eq, h1.base.proc_eq]) (h2.pkru_eq.trans h1.base.pkru_eq)⟩,
    frame_of_same_gpr h2.tf_false (h2.pkru_eq.trans h1.base.pkru_eq) (h2.proc_eq.trans h1.base.proc_eq)
      (h2.vec_eq.trans h1.base.vec_eq) (h2.thread_eq.trans h1.base.thread_eq) (h2.acdf_eq.trans h1.base.acdf_eq) hgpr⟩

/-! ## 5. `sub r15, charge; jl tgt` (2 steps, signed `charge`) -/

theorem sim_meter_sub_jl (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid tgt : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState} {d charge : Int}
    (hlo : -(2 ^ 31 : Int) ≤ charge) (hhi : charge < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofInt charge)) .l tgt) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (htgt : tgt.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tgt.toNat]!.toNat)
    (hj : x64RemapOff cb offs offs[tgt.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hrel : X64Boundary ms.1 st d)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ X64Boundary mt.1 st (d + charge) ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (if (ms.1.cpu.gpr.get x64Cu).toInt < charge then x64RemapOff cb offs offs[tgt.toNat]!.toNat
         else x64RemapOff cb offs
           (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofInt charge)) .l tgt).bytes.size) mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧
        ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  generalize hb1 : emitAlu64ri32 b .sub x64Cu (Int32.ofInt charge) = b1 at ext ⊢
  generalize hb2 : emitJccRelaxFixup b1 .l tgt = b2 at ext ⊢
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]; exact pure_alu64ri32 _ _ _ _
  have hw1 : CodeBufFixupsWf b1 := hw.of_appendBytes hpure.1 hpure.2
  have hb2le : b2.bytes.size ≤ cb.bytes.size := ext.bytes.1
  have hle12 : b2.bytes.size = b1.bytes.size + 6 := by rw [← hb2]; exact emitJccRelaxFixup_size b1 .l tgt
  have ext1 : X64Ext b1 cb := by
    have h := X64Ext.emitJccRelaxFixup b1 .l tgt (by omega)
    rw [hb2] at h; exact h.trans ext
  obtain ⟨hem, hoff⟩ := emittedAt_final offs ptid hw hpure.1 hpure.2 ext1 wf
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 (by rw [← hb1]; exact emitAlu64ri32_bytes b .sub x64Cu (Int32.ofInt charge))
  have site := jccSite .l (ptid := ptid) hw1 wf (by rw [hb2]; exact ext) htgt hv
  rw [hb2] at site
  have hfallLt : x64RemapOff cb offs b2.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)
  have exec : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
      ∃ s1, StateAtFlags ms.1 s1
          (ms.1.cpu.rip.add (alu64ri32 .sub x64Cu (Int32.ofInt charge)).length)
          (ms.1.cpu.gpr.set x64Cu (ms.1.cpu.gpr.get x64Cu -
            (Int32.ofInt charge).toBitVec.signExtend 64))
          (fun f' => f' = { ms.1.cpu.rflags with rf := false }.arith
            (ms.1.cpu.gpr.get x64Cu - (Int32.ofInt charge).toBitVec.signExtend 64)
            (borrowSub (ms.1.cpu.gpr.get x64Cu) ((Int32.ofInt charge).toBitVec.signExtend 64) false)
            (overflowSub (ms.1.cpu.gpr.get x64Cu) ((Int32.ofInt charge).toBitVec.signExtend 64)
              (ms.1.cpu.gpr.get x64Cu - (Int32.ofInt charge).toBitVec.signExtend 64))
            (auxSub (ms.1.cpu.gpr.get x64Cu) ((Int32.ofInt charge).toBitVec.signExtend 64) false)) ∧
        StateAt s1 s'
          (if { s1.cpu.rflags with rf := false }.cond X64Cond.l.code
           then base.add (x64RemapOff cb offs offs[tgt.toNat]!.toNat)
           else base.add (x64RemapOff cb offs b2.bytes.size)) s1.cpu.gpr) := by
    refine ExecSteps.trans (step_sub64ri32_flags a.profile ms.1 x64Cu (Int32.ofInt charge)
      hrel.1.1 (by rw [hat.1]; exact hcode)) (fun s1 h1 => ?_)
    have hload1 := loadedX64_of_same_mem_pkru hat.2 (by rw [h1.base.proc_eq]) h1.base.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
      rw [h1.base.rip_eq, hat.1, addr_add_add, hoff, hsz]
    exact (jcc_either_rel8_or_rel32_spec a.profile s1 base _ .l _ _ _ hload1 hrip1 h1.base.tf_false
      (fun _ => (hload1 _ hj).1) hfallLt (by omega) site).mono (fun s' h2 => ⟨s1, h1, h2⟩)
  obtain ⟨mt, hstep, s1, h1, h2⟩ := a.of_execSteps exec ms.2
  have htaken : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code =
      decide ((ms.1.cpu.gpr.get x64Cu).toInt < charge) := by
    rw [rflags_cond_rf_false, h1.flags]
    change (Rflags.arith _ _ _ _ _).cond 12 = _
    rw [rflags_cond_l_sub (by omega), int32_sext64_toInt, int32_ofInt_toInt_exact charge hlo hhi]
  have hgpr : mt.1.cpu.gpr = ms.1.cpu.gpr.set x64Cu
      (ms.1.cpu.gpr.get x64Cu - (Int32.ofInt charge).toBitVec.signExtend 64) := by
    rw [h2.gprs_eq, h1.base.gprs_eq]
  refine ⟨mt, hstep, x64Boundary_sub_cu hrel hlo hhi h2.tf_false hgpr,
    ⟨by rw [h2.rip_eq, htaken]; by_cases hlt : (ms.1.cpu.gpr.get x64Cu).toInt < charge <;> simp [hlt],
     loadedX64_of_same_mem_pkru hat.2 (by rw [h2.proc_eq, h1.base.proc_eq]) (h2.pkru_eq.trans h1.base.pkru_eq)⟩,
    frame_of_cu_only h2.tf_false (h2.pkru_eq.trans h1.base.pkru_eq) (h2.proc_eq.trans h1.base.proc_eq)
      (h2.vec_eq.trans h1.base.vec_eq) (h2.thread_eq.trans h1.base.thread_eq) (h2.acdf_eq.trans h1.base.acdf_eq) hgpr⟩

/-! ## 6. Out-of-line second look: `cmp r15, mark; jl ooc; jmp back` -/

theorem sim_meter_look (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid ooc back : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState} {d : Int} (mark : Int32)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu mark) .l ooc) back) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hooc : ooc.toNat < offs.size) (hvo : ValidX64TargetOff cb offs[ooc.toNat]!.toNat)
    (hjo : x64RemapOff cb offs offs[ooc.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hback : back.toNat < offs.size) (hvb : ValidX64TargetOff cb offs[back.toNat]!.toNat)
    (hjb : x64RemapOff cb offs offs[back.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hrel : X64Boundary ms.1 st d)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ k mt, (k = 2 ∨ k = 3) ∧ StepN a.machine k ms mt ∧ X64Boundary mt.1 st d ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (if (ms.1.cpu.gpr.get x64Cu).toInt < mark.toInt then x64RemapOff cb offs offs[ooc.toNat]!.toNat
         else x64RemapOff cb offs offs[back.toNat]!.toNat) mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧
        ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  generalize hb1 : emitAlu64ri32 b .cmp x64Cu mark = b1 at ext ⊢
  generalize hb2 : emitJccRelaxFixup b1 .l ooc = b2 at ext ⊢
  generalize hb3 : emitJmpRelaxFixup b2 back = b3 at ext ⊢
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]; exact pure_alu64ri32 _ _ _ _
  have hw1 : CodeBufFixupsWf b1 := hw.of_appendBytes hpure.1 hpure.2
  have hb3le : b3.bytes.size ≤ cb.bytes.size := ext.bytes.1
  have hle23 : b3.bytes.size = b2.bytes.size + 5 := by rw [← hb3]; exact emitJmpRelaxFixup_size b2 back
  have hle12 : b2.bytes.size = b1.bytes.size + 6 := by rw [← hb2]; exact emitJccRelaxFixup_size b1 .l ooc
  have ext2 : X64Ext b2 cb := by
    have h := X64Ext.emitJmpRelaxFixup b2 back (by omega)
    rw [hb3] at h; exact h.trans ext
  have ext1 : X64Ext b1 cb := by
    have h := X64Ext.emitJccRelaxFixup b1 .l ooc (by omega)
    rw [hb2] at h; exact h.trans ext2
  have hw2 : CodeBufFixupsWf b2 := by
    rw [← hb2]; exact wf_emitJccRelaxFixup hw1 .l ooc (by omega)
  obtain ⟨hem, hoff⟩ := emittedAt_final offs ptid hw hpure.1 hpure.2 ext1 wf
  obtain ⟨hcode, hsz⟩ := hem.to_bytesAt hat.2 (by rw [← hb1]; exact emitAlu64ri32_bytes b .cmp x64Cu mark)
  have siteJcc := jccSite .l (ptid := ptid) hw1 wf (by rw [hb2]; exact ext2) hooc hvo
  rw [hb2] at siteJcc
  have siteJmp := jmpSite (ptid := ptid) hw2 wf (by rw [hb3]; exact ext) hback hvb
  rw [hb3] at siteJmp
  have hfall2Lt : x64RemapOff cb offs b2.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)
  have hfall3Lt : x64RemapOff cb offs b3.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)
  have exec2 : ExecSteps a.profile (1 + 1) ms.1 (fun s' =>
      ∃ s1, StateAtFlags ms.1 s1 (ms.1.cpu.rip.add (alu64ri32 .cmp x64Cu mark).length) ms.1.cpu.gpr
          (fun f' => f' = { ms.1.cpu.rflags with rf := false }.arith
            (ms.1.cpu.gpr.get x64Cu - mark.toBitVec.signExtend 64)
            (borrowSub (ms.1.cpu.gpr.get x64Cu) (mark.toBitVec.signExtend 64) false)
            (overflowSub (ms.1.cpu.gpr.get x64Cu) (mark.toBitVec.signExtend 64)
              (ms.1.cpu.gpr.get x64Cu - mark.toBitVec.signExtend 64))
            (auxSub (ms.1.cpu.gpr.get x64Cu) (mark.toBitVec.signExtend 64) false)) ∧
        StateAt s1 s'
          (if { s1.cpu.rflags with rf := false }.cond X64Cond.l.code
           then base.add (x64RemapOff cb offs offs[ooc.toNat]!.toNat)
           else base.add (x64RemapOff cb offs b2.bytes.size)) s1.cpu.gpr) := by
    refine ExecSteps.trans (step_cmp64ri32 a.profile ms.1 x64Cu mark hrel.1.1 (by rw [hat.1]; exact hcode))
      (fun s1 h1 => ?_)
    have hload1 := loadedX64_of_same_mem_pkru hat.2 (by rw [h1.base.proc_eq]) h1.base.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (x64RemapOff cb offs b1.bytes.size) := by
      rw [h1.base.rip_eq, hat.1, addr_add_add, hoff, hsz]
    exact (jcc_either_rel8_or_rel32_spec a.profile s1 base _ .l _ _ _ hload1 hrip1 h1.base.tf_false
      (fun _ => (hload1 _ hjo).1) hfall2Lt (by omega) siteJcc).mono (fun s' h2 => ⟨s1, h1, h2⟩)
  obtain ⟨m2, hstep2, s1, h1, h2⟩ := a.of_execSteps exec2 ms.2
  have htaken : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code =
      decide ((ms.1.cpu.gpr.get x64Cu).toInt < mark.toInt) := by
    rw [rflags_cond_rf_false, h1.flags]
    change (Rflags.arith _ _ _ _ _).cond 12 = _
    rw [rflags_cond_l_sub (by omega), int32_sext64_toInt]
  have hgpr2 : m2.1.cpu.gpr = ms.1.cpu.gpr := h2.gprs_eq.trans h1.base.gprs_eq
  have hload2 := loadedX64_of_same_mem_pkru hat.2 (by rw [h2.proc_eq, h1.base.proc_eq]) (h2.pkru_eq.trans h1.base.pkru_eq)
  by_cases hlt : (ms.1.cpu.gpr.get x64Cu).toInt < mark.toInt
  · refine ⟨2, m2, .inl rfl, hstep2,
      ⟨⟨h2.tf_false, hrel.1.2.1, fun i => by rw [hgpr2]; exact hrel.1.2.2 i⟩, by rw [hgpr2]; exact hrel.2⟩,
      ⟨by rw [h2.rip_eq, htaken, decide_eq_true hlt]; simp [hlt], hload2⟩,
      frame_of_same_gpr h2.tf_false (h2.pkru_eq.trans h1.base.pkru_eq) (h2.proc_eq.trans h1.base.proc_eq)
        (h2.vec_eq.trans h1.base.vec_eq) (h2.thread_eq.trans h1.base.thread_eq) (h2.acdf_eq.trans h1.base.acdf_eq) hgpr2⟩
  · have hrip2 : m2.1.cpu.rip = base.add (x64RemapOff cb offs b2.bytes.size) := by
      rw [h2.rip_eq, htaken, decide_eq_false hlt]; rfl
    obtain ⟨m3, hstep3, h3⟩ := a.of_execSteps
      (jmp_either_rel8_or_rel32_spec a.profile m2.1 base _ _ _ _ hload2 hrip2 h2.tf_false
        (hload2 _ hjb).1 hfall3Lt (by omega) siteJmp) m2.2
    have hgpr3 : m3.1.cpu.gpr = ms.1.cpu.gpr := h3.gprs_eq.trans hgpr2
    have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [h3.proc_eq]) h3.pkru_eq
    refine ⟨3, m3, .inr rfl, hstep2.trans hstep3,
      ⟨⟨h3.tf_false, hrel.1.2.1, fun i => by rw [hgpr3]; exact hrel.1.2.2 i⟩, by rw [hgpr3]; exact hrel.2⟩,
      ⟨by rw [h3.rip_eq]; simp [hlt], hload3⟩,
      frame_of_same_gpr h3.tf_false (h3.pkru_eq.trans (h2.pkru_eq.trans h1.base.pkru_eq))
        (h3.proc_eq.trans (h2.proc_eq.trans h1.base.proc_eq))
        (h3.vec_eq.trans (h2.vec_eq.trans h1.base.vec_eq))
        (h3.thread_eq.trans (h2.thread_eq.trans h1.base.thread_eq))
        (h3.acdf_eq.trans (h2.acdf_eq.trans h1.base.acdf_eq)) hgpr3⟩

/-! ## 7. Unified `Meter.emit` simulation (all 4 cases in one 2-outcome theorem) -/

/-- **Block-head meter execution (`Meter.emit`)**: from a block door with `X64Boundary ms.1 st (-m.phi + β)`
    (and `v := st.vm.cu.toInt - β` well inside 64-bit signed range):
    - If `m.test = true ∧ v < m.paid ∧ v < m.sure`, the host lands at `oocPureShared` in `2..4` steps.
    - Otherwise, the host lands at `(Meter.emit es m).cb.bytes.size` with `X64Boundary mt.1 st (m.paid + β)`
      in `0..5` steps.
    In both cases all non-`r15` registers and memory stay intact (`X64Frame`). -/
theorem sim_meter_emit (a : X64Arch) (base : Addr) {es : EmitState} {cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState} {m : Meter.At} {β : Int}
    (hchgLo : -(2 ^ 31 : Int) ≤ m.charge) (hchgHi : m.charge < 2 ^ 31)
    (hmarkLo : -(2 ^ 31 : Int) ≤ (m.sure : Int) - m.paid) (hmarkHi : (m.sure : Int) - m.paid < 2 ^ 31)
    (hphiLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt - β + m.phi) (hphiHi : st.vm.cu.toInt - β + m.phi < 2 ^ 63)
    (hpaidLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt - β - m.paid) (hpaidHi : st.vm.cu.toInt - β - m.paid < 2 ^ 63)
    (hw : CodeBufFixupsWf es.cb) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (Meter.emit es m).cb cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hooc : es.targets.oocPureShared.toNat < offs.size)
    (hvo : ValidX64TargetOff cb offs[es.targets.oocPureShared.toNat]!.toNat)
    (hjo : x64RemapOff cb offs offs[es.targets.oocPureShared.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hlook : m.test = true → ¬ m.paid ≤ (m.sure : Int) →
      let es1 := if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
      let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
      let lookId := es2.allocTarget.2
      let backId := es2.allocTarget.1.allocTarget.2
      lookId.toNat < offs.size ∧ ValidX64TargetOff cb offs[lookId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[lookId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      backId.toNat < offs.size ∧ ValidX64TargetOff cb offs[backId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat = x64RemapOff cb offs (Meter.emit es m).cb.bytes.size ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      ∃ bLook : CodeBuf, CodeBufFixupsWf bLook ∧ bLook.bytes.size = offs[lookId.toNat]!.toNat ∧
        X64Ext (emitJmpRelaxFixup (emitJccRelaxFixup
          (emitAlu64ri32 bLook .cmp x64Cu (Int32.ofInt ((m.sure : Int) - m.paid))) .l es.targets.oocPureShared) backId) cb)
    (hrel : X64Boundary ms.1 st (-m.phi + β))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs es.cb.bytes.size) ms.1) :
    let v := st.vm.cu.toInt - β
    ∃ k mt, StepN a.machine k ms mt ∧ X64Boundary mt.1 st (m.paid + β) ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (if m.test = true ∧ v < m.paid ∧ v < (m.sure : Int)
         then x64RemapOff cb offs offs[es.targets.oocPureShared.toNat]!.toNat
         else x64RemapOff cb offs (Meter.emit es m).cb.bytes.size) mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧
        ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  dsimp only
  have hcu0 : (ms.1.cpu.gpr.get x64Cu).toInt = st.vm.cu.toInt - β + m.phi :=
    boundary_toInt_exact hrel (by omega) hphiLo hphiHi
  have hpaidEq : -m.phi + β + m.charge = m.paid + β := by unfold Meter.At.paid; omega
  have hzeroPaid : m.charge = 0 → -m.phi + β = m.paid + β := fun hz => by unfold Meter.At.paid; omega
  by_cases htest : m.test = true
  · -- Tested block: either `charge == 0` (`test; jl`) or `charge ≠ 0` (`sub; jl`), then direct or `look`.
    by_cases hle : m.paid ≤ (m.sure : Int)
    · -- Direct jump to `oocPureShared`
      by_cases hc0 : m.charge = 0
      · have hcb : (Meter.emit es m).cb =
            emitJccRelaxFixup (emitTest64rr es.cb x64Cu x64Cu) .l es.targets.oocPureShared := by
          unfold Meter.emit; simp [hc0, htest, hle, EmitState.withCb, EmitState.withTargets]
        rw [hcb] at ext ⊢
        obtain ⟨mt, hs, hr, ha, hf⟩ := sim_meter_test_jl a base hw wf ext hsize hooc hvo hjo himg hrel hat
        refine ⟨2, mt, hs, by rwa [← hzeroPaid hc0], ?_, hf⟩
        have hcond : ((ms.1.cpu.gpr.get x64Cu).toInt < 0) ↔ (m.test = true ∧ st.vm.cu.toInt - β < m.paid ∧ st.vm.cu.toInt - β < (m.sure : Int)) := by
          simp only [htest, true_and, hcu0]; unfold Meter.At.paid at hle ⊢; omega
        by_cases hc : (ms.1.cpu.gpr.get x64Cu).toInt < 0
        · rw [if_pos hc] at ha; rw [if_pos (hcond.mp hc)]; exact ha
        · rw [if_neg hc] at ha; rw [if_neg (fun h => hc (hcond.mpr h))]; exact ha
      · have hcb : (Meter.emit es m).cb =
            emitJccRelaxFixup (emitAlu64ri32 es.cb .sub x64Cu (Int32.ofInt m.charge)) .l es.targets.oocPureShared := by
          unfold Meter.emit; simp [hc0, htest, hle, EmitState.withCb, EmitState.withTargets]
        rw [hcb] at ext ⊢
        obtain ⟨mt, hs, hr, ha, hf⟩ := sim_meter_sub_jl a base hchgLo hchgHi hw wf ext hsize hooc hvo hjo himg hrel hat
        refine ⟨2, mt, hs, by rwa [← hpaidEq], ?_, hf⟩
        have hcond : ((ms.1.cpu.gpr.get x64Cu).toInt < m.charge) ↔ (m.test = true ∧ st.vm.cu.toInt - β < m.paid ∧ st.vm.cu.toInt - β < (m.sure : Int)) := by
          simp only [htest, true_and, hcu0]; unfold Meter.At.paid at hle ⊢; omega
        by_cases hc : (ms.1.cpu.gpr.get x64Cu).toInt < m.charge
        · rw [if_pos hc] at ha; rw [if_pos (hcond.mp hc)]; exact ha
        · rw [if_neg hc] at ha; rw [if_neg (fun h => hc (hcond.mpr h))]; exact ha
    · -- Second look out of line (`look` -> `cmp; jl ooc; jmp back`)
      obtain ⟨hlkLt, hlkV, hlkJ, hbkLt, hbkV, hbkEq, hbkJ, bLook, hwL, hszL, extL⟩ := hlook htest hle
      let es1 := if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
      let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
      let lookId := es2.allocTarget.2
      let backId := es2.allocTarget.1.allocTarget.2
      have hcb_look : (Meter.emit es m).cb = emitJccRelaxFixup es2.cb .l lookId := by
        unfold Meter.emit
        dsimp only
        rw [htest]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hle]
        change (((es2.allocTarget.1.allocTarget.1.withCb
          (fun b => emitJccRelaxFixup b .l lookId)).markTargetHere backId).pushColdDeopt _).cb = _
        have h1 : ∀ (s : EmitState) (t : ColdDeoptTask), (s.pushColdDeopt t).cb = s.cb := fun ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩ _ => rfl
        have h2 : ∀ (s : EmitState) (id : UInt32), (s.markTargetHere id).cb = s.cb := fun s id => by
          rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; unfold EmitState.markTargetHere EmitState.setTargetOff; dsimp only; split <;> rfl
        have h3 : ∀ (s : EmitState) (f : CodeBuf → CodeBuf), (s.withCb f).cb = f s.cb := fun ⟨_, _⟩ _ => rfl
        have h4 : ∀ (s : EmitState), s.allocTarget.1.cb = s.cb := fun ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩ => rfl
        rw [h1, h2, h3, h4, h4]
      have step1 : ∃ m1, StepN a.machine 2 ms m1 ∧ X64Boundary m1.1 st (m.paid + β) ∧
          X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
            (if st.vm.cu.toInt - β < m.paid then x64RemapOff cb offs offs[lookId.toNat]!.toNat
             else x64RemapOff cb offs (Meter.emit es m).cb.bytes.size) m1.1 ∧
          (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 m1.1 ∧
            ∀ r, r ≠ x64Cu → m1.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
        by_cases hc0 : m.charge = 0
        · have hes2 : es2.cb = emitTest64rr es.cb x64Cu x64Cu := by simp [es2, es1, hc0, EmitState.withCb]
          rw [hes2] at hcb_look
          rw [hcb_look] at ext ⊢
          obtain ⟨m1, hs1, hr1, ha1, hf1⟩ := sim_meter_test_jl a base hw wf ext hsize hlkLt hlkV hlkJ himg hrel hat
          refine ⟨m1, hs1, by rwa [← hzeroPaid hc0], ?_, hf1⟩
          have hiff : (ms.1.cpu.gpr.get x64Cu).toInt < 0 ↔ st.vm.cu.toInt - β < m.paid := by
            rw [hcu0]; unfold Meter.At.paid; omega
          by_cases hc : st.vm.cu.toInt - β < m.paid
          · rw [if_pos (hiff.mpr hc)] at ha1; rw [if_pos hc]; exact ha1
          · rw [if_neg (fun h => hc (hiff.mp h))] at ha1; rw [if_neg hc]; exact ha1
        · have hes2 : es2.cb = emitAlu64ri32 es.cb .sub x64Cu (Int32.ofInt m.charge) := by
            simp [es2, es1, hc0, EmitState.withCb]
          rw [hes2] at hcb_look
          rw [hcb_look] at ext ⊢
          obtain ⟨m1, hs1, hr1, ha1, hf1⟩ := sim_meter_sub_jl a base hchgLo hchgHi hw wf ext hsize hlkLt hlkV hlkJ himg hrel hat
          refine ⟨m1, hs1, by rwa [← hpaidEq], ?_, hf1⟩
          have hiff : (ms.1.cpu.gpr.get x64Cu).toInt < m.charge ↔ st.vm.cu.toInt - β < m.paid := by
            rw [hcu0]; unfold Meter.At.paid; omega
          by_cases hc : st.vm.cu.toInt - β < m.paid
          · rw [if_pos (hiff.mpr hc)] at ha1; rw [if_pos hc]; exact ha1
          · rw [if_neg (fun h => hc (hiff.mp h))] at ha1; rw [if_neg hc]; exact ha1
      obtain ⟨m1, hs1, hr1, ha1, hf1, hrg1⟩ := step1
      by_cases hltP : st.vm.cu.toInt - β < m.paid
      · rw [if_pos hltP, ← hszL] at ha1
        obtain ⟨k2, m2, _, hs2, hr2, ha2, hf2, hrg2⟩ :=
          sim_meter_look a base (Int32.ofInt ((m.sure : Int) - m.paid)) hwL wf extL hsize hooc hvo hjo hbkLt hbkV hbkJ himg hr1 ha1
        have hcu1 : (m1.1.cpu.gpr.get x64Cu).toInt = st.vm.cu.toInt - β - m.paid :=
          boundary_toInt_exact hr1 (by omega) hpaidLo hpaidHi
        have hmk : (Int32.ofInt ((m.sure : Int) - m.paid)).toInt = (m.sure : Int) - m.paid :=
          int32_ofInt_toInt_exact _ hmarkLo hmarkHi
        have hiff : ((m1.1.cpu.gpr.get x64Cu).toInt < (Int32.ofInt ((m.sure : Int) - m.paid)).toInt) ↔
            (m.test = true ∧ st.vm.cu.toInt - β < m.paid ∧ st.vm.cu.toInt - β < (m.sure : Int)) := by
          simp only [htest, hltP, true_and, hcu1, hmk]; omega
        refine ⟨2 + k2, m2, hs1.trans hs2, hr2, ?_, hf1.trans hf2, fun r hr => (hrg2 r hr).trans (hrg1 r hr)⟩
        by_cases hsure : m.test = true ∧ st.vm.cu.toInt - β < m.paid ∧ st.vm.cu.toInt - β < (m.sure : Int)
        · rw [if_pos (hiff.mpr hsure)] at ha2; rw [if_pos hsure]; exact ha2
        · rw [if_neg (fun h => hsure (hiff.mp h)), hbkEq] at ha2; rw [if_neg hsure]; exact ha2
      · rw [if_neg hltP] at ha1
        have hnot : ¬ (m.test = true ∧ st.vm.cu.toInt - β < m.paid ∧ st.vm.cu.toInt - β < (m.sure : Int)) :=
          fun h => hltP h.2.1
        rw [if_neg hnot]
        exact ⟨2, m1, hs1, hr1, ha1, hf1, hrg1⟩
  · -- Untested block (`m.test = false`): either 0 steps (`charge == 0`) or 1 `sub` step!
    have hnot : ¬ (m.test = true ∧ st.vm.cu.toInt - β < m.paid ∧ st.vm.cu.toInt - β < (m.sure : Int)) :=
      fun h => htest h.1
    rw [if_neg hnot]
    by_cases hc0 : m.charge = 0
    · have hcb : (Meter.emit es m).cb = es.cb := by
        unfold Meter.emit; simp [hc0, htest]
      rw [hcb]
      exact ⟨0, ms, .zero ms, by rwa [← hzeroPaid hc0], hat,
        (X64Frame.refl a.profile.feat defaultZoneMap ms.1 hrel.1.1).weaken (by decide) (by decide),
        fun _ _ => rfl⟩
    · have hcb : (Meter.emit es m).cb = emitAlu64ri32 es.cb .sub x64Cu (Int32.ofInt m.charge) := by
        unfold Meter.emit; simp [hc0, htest, EmitState.withCb]
      rw [hcb] at ext ⊢
      obtain ⟨mt, hs, hr, ha, hf⟩ := sim_meter_sub a base hchgLo hchgHi hw wf ext hrel hat
      exact ⟨1, mt, hs, by rwa [← hpaidEq], ha, hf⟩

/-! ## The signed meter of a funded syscall block -/

/-- Run the emitted meter at zero simulation bias. For a block ending in a
    syscall the funded path falls through with the exact signed balance in
    `r15`. It is already the balance at the call for a path costing the
    header's full charge whose remaining instructions preserve the meter. -/
theorem _root_.Trjitt.Backend.X64MeterCheck.BlockMeterOk.host_exact
    {ir : PackedIrProg} {hs : Array X64Stream.Header} {callee : Nat → Bool}
    {meters : Array Meter.At} {i r : Nat} (h : BlockMeterOk ir hs callee meters i)
    (he : (Meter.scanOf ir hs[i]!).1 = .host r)
    (a : X64Arch) (base : Addr) {es : EmitState} {cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState} {m : Meter.At}
    (hm : m = meters[i]!)
    (funded : (hs[i]!.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt)
    (hchgLo : -(2 ^ 31 : Int) ≤ m.charge) (hchgHi : m.charge < 2 ^ 31)
    (hmarkLo : -(2 ^ 31 : Int) ≤ (m.sure : Int) - m.paid) (hmarkHi : (m.sure : Int) - m.paid < 2 ^ 31)
    (hphiLo : -(2 ^ 63 : Int) ≤ st.vm.cu.toInt + m.phi) (hphiHi : st.vm.cu.toInt + m.phi < 2 ^ 63)
    (hw : CodeBufFixupsWf es.cb) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (Meter.emit es m).cb cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hooc : es.targets.oocPureShared.toNat < offs.size)
    (hvo : ValidX64TargetOff cb offs[es.targets.oocPureShared.toNat]!.toNat)
    (hjo : x64RemapOff cb offs offs[es.targets.oocPureShared.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hlook : m.test = true → ¬ m.paid ≤ (m.sure : Int) →
      let es1 := if m.charge == 0 then es else es.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
      let es2 := if m.charge == 0 then es1.withCb fun b => emitTest64rr b x64Cu x64Cu else es1
      let lookId := es2.allocTarget.2
      let backId := es2.allocTarget.1.allocTarget.2
      lookId.toNat < offs.size ∧ ValidX64TargetOff cb offs[lookId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[lookId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      backId.toNat < offs.size ∧ ValidX64TargetOff cb offs[backId.toNat]!.toNat ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat = x64RemapOff cb offs (Meter.emit es m).cb.bytes.size ∧
      x64RemapOff cb offs offs[backId.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size ∧
      ∃ bLook : CodeBuf, CodeBufFixupsWf bLook ∧ bLook.bytes.size = offs[lookId.toNat]!.toNat ∧
        X64Ext (emitJmpRelaxFixup (emitJccRelaxFixup
          (emitAlu64ri32 bLook .cmp x64Cu (Int32.ofInt ((m.sure : Int) - m.paid))) .l es.targets.oocPureShared) backId) cb)
    (hrel : X64Boundary ms.1 st (-m.phi))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs es.cb.bytes.size) ms.1) :
    ∃ k mt, StepN a.machine k ms mt ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs (Meter.emit es m).cb.bytes.size) mt.1 ∧
      X64Boundary mt.1 st hs[i]!.blockMaxCu.toNat ∧
      (mt.1.cpu.gpr.get x64Cu).toInt = st.vm.cu.toInt - hs[i]!.blockMaxCu.toNat := by
  have paid : m.paid = hs[i]!.blockMaxCu.toNat := by
    have := h.host_residual_zero he
    rw [hm, Meter.At.paid]
    omega
  have hi : st.vm.cu.toInt < 2 ^ 63 := st.vm.cu.toBitVec.toInt_lt
  obtain ⟨k, mt, run, rel, here, _⟩ := sim_meter_emit a base (es := es) (ms := ms)
    (st := st) (β := 0) (ptid := ptid) hchgLo hchgHi hmarkLo hmarkHi
    (by omega) (by omega) (by omega) (by omega) hw wf ext hsize hooc hvo hjo himg hlook
    (by rw [Int.add_zero]; exact hrel) hat
  have pass : ¬ (m.test = true ∧ st.vm.cu.toInt - 0 < m.paid ∧ st.vm.cu.toInt - 0 < (m.sure : Int)) :=
    fun bad => by have := bad.2.1; omega
  rw [ite_eq_right pass] at here
  rw [Int.add_zero, paid] at rel
  exact ⟨k, mt, run, here, rel, boundary_toInt_exact rel rfl (by omega) (by omega)⟩

namespace HostExample

/-- A single syscall. The head subtracts one without a branch. -/
def prog : PackedIrProg :=
  { (default : PackedIrProg) with
    entryPc := 0
    numSlots := 1
    slots := ⟨#[16, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]⟩ }
def headers : Array X64Stream.Header := #[⟨0, 0, 1, 1⟩]
def meter : Meter.At := { charge := 1, sure := 1 }
def start : EmitState := { (default : EmitState) with cb := {} }
def buf : CodeBuf := (Meter.emit start meter).cb
def image : ByteArray := (finalizeX64CodeBuf buf #[0] 0).1
def guest : PackedIrState := { vm := { (default : VmState) with regs := Array.replicate 11 0, pc := 0, cu := 2 } }
def initial : X64Arch.MachineState :=
  let s := X64Machine.loadImage image ByteArray.empty ByteArray.empty
  ({ s with cpu := { s.cpu with gpr := { s.cpu.gpr with rdi := 0, r15 := 2 } } }, 0)

theorem checked : BlockMeterOk prog headers (fun _ => false) #[meter] 0 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, .inr (by decide),
    fun _ => rfl, (fun e => nomatch e), ?_⟩
  change (0 : Int) = 0 ∧ EdgeOk headers #[meter] meter 0 0 1
  refine ⟨rfl, fun j hj hs => ?_, fun _ => rfl⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  exact absurd hs (by decide)

end HostExample

open HostExample in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- The four bytes emitted for the one-slot syscall really execute. From two
    guest units and a matching register file the machine reaches the syscall
    boundary with one unit and the instruction pointer beyond the debit. -/
theorem host_exact_one_slot :
    prog.getSlot 0 = .callSyscall 7 ∧ BlockMeterOk prog headers (fun _ => false) #[meter] 0 ∧
    X64Boundary initial.1 guest 0 ∧ guest.vm.cu = 2 ∧
    X64At X64Target.arch.profile.feat X64Machine.x64CodeBase image 0 initial.1 ∧
    ∃ k mt, 0 < k ∧ StepN X64Target.arch.machine k initial mt ∧
      X64At X64Target.arch.profile.feat X64Machine.x64CodeBase image 4 mt.1 ∧
      (mt.1.cpu.gpr.get x64Cu).toInt = 1 := by
  have rel : X64Boundary initial.1 guest 0 := by
    refine ⟨⟨rfl, Nat.le_refl _, ?_⟩, rfl⟩
    decide +kernel
  have load : X64At X64Target.arch.profile.feat X64Machine.x64CodeBase image 0 initial.1 := by
    refine ⟨rfl, fun i hi => ?_⟩
    rw [show image.size = 4 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel
  have wf : X64RelaxFixupsWf buf :=
    ⟨by decide +kernel, fun i h => absurd h (Nat.not_lt_zero i), fun i h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨k, mt, run, here, _, exactCu⟩ :=
    HostExample.checked.host_exact (r := 1) rfl X64Target.arch X64Machine.x64CodeBase
      (es := start) (cb := buf) (offs := #[0]) (ptid := 0) (st := guest) (ms := initial)
      (m := meter) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) CodeBufFixupsWf.empty wf (.refl _) (by decide +kernel) (by decide)
      ⟨Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero i)⟩ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) rel load
  refine ⟨rfl, HostExample.checked, rel, rfl, load, k, mt, ?_, run, here, exactCu⟩
  cases run with
  | zero => exact absurd exactCu (by decide +kernel)
  | succ _ _ => omega

#trjitt_verify_axioms BlockMeterOk.host_exact
#trjitt_verify_axioms host_exact_one_slot

#trjitt_verify_axioms int32_ofInt_sext64
#trjitt_verify_axioms sim_meter_sub
#trjitt_verify_axioms sim_meter_door
#trjitt_verify_axioms sim_meter_test_jl
#trjitt_verify_axioms sim_meter_sub_jl
#trjitt_verify_axioms sim_meter_look
#trjitt_verify_axioms sim_meter_emit

end Trjitt.Backend.X64MeterSim
