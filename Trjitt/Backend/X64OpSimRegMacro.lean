import Trjitt.Backend.X64OpSimMacro
import Trjitt.Backend.X64RunKit

/-!
# Fixed-price macros of one register

`macro_emitX64Op`: the macros that write one of `r0..r9` for a fixed price, at the bytes `emitX64Op` appends for them. The window
registers and the vector registers stay. `sim_lea10` is the address of a frame slot, `dst := r10 + disp`, whose source is read from the
host frame.
-/

namespace Trjitt.Backend.X64OpSimRegMacro

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Rel Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64RunKit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-- The macros, with the operands their bytes compute correctly. -/
inductive MacroSlot : IrOpView → Prop
  | lea (sp ct ca : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) :
      MacroSlot (.macroOp .leaImm64 sp ct ca d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
  | lea10 (sp ct ca : UInt8) (d : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) :
      MacroSlot (.macroOp .leaImm64 sp ct ca d.val.toUInt8 10 r2 r3 a0 a1)
  | zext (sp ct ca : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) (h : a0 = 8 ∨ a0 = 16 ∨ a0 = 32) :
      MacroSlot (.macroOp .zextShift64 sp ct ca d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
  | sext (sp ct ca : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) (h : a0 = 8 ∨ a0 = 16 ∨ a0 = 32) :
      MacroSlot (.macroOp .sextShift64 sp ct ca d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
  | ubfx (sp ct ca : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) (h0 : a0.toNat < 64) (h1 : 0 < a1.toNat) (h2 : a1.toNat < 64) :
      MacroSlot (.macroOp .ubfx64 sp ct ca d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
  | rot (sp ct ca : UInt8) (d s : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) :
      MacroSlot (.macroOp .rot64Imm sp ct ca d.val.toUInt8 s.val.toUInt8 r2 r3 a0 a1)
  | shiftAdd (sp ct ca : UInt8) (d s i : Fin 10) (r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) (h : a0.toNat < 64) :
      MacroSlot (.macroOp .shiftAdd64 sp ct ca d.val.toUInt8 s.val.toUInt8 i.val.toUInt8 r3 a0 a1)

/-- **The guest's side**: a fixed price for one register. -/
theorem macro_guest {op : IrOpView} (h : MacroSlot op) (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) :
    ∃ (d : Fin 10) (v : UInt64), op.defRegMask = IrOpView.regBit d.val.toUInt8 ∧ stepOpView p sys op st false =
      stepMacroFixed st (opCuMax op) (PackedIrState.setReg { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (opCuMax op : Int) } }
        d.val.toUInt8 v (st.vm.pc + op.slotSpan)) := by
  have e : opCuMax op = match op with | .macroOp _ _ ct _ _ _ _ _ _ _ => decodeMacroCu ct | _ => 0 := by
    cases h <;> exact Nat.max_eq_left (by assumption)
  rw [e]
  cases h with
  | lea _ _ _ d | lea10 _ _ _ d | zext _ _ _ d | sext _ _ _ d | ubfx _ _ _ d | rot _ _ _ d | shiftAdd _ _ _ d => exact ⟨d, _, rfl, rfl⟩

theorem macro_cost {op : IrOpView} (h : MacroSlot op) : 1 ≤ opCuMax op := by
  cases h <;> exact Nat.le_trans (decodeMacroCu_pos _) (Nat.le_max_left _ _)

/-- What a step of such a macro is, when it goes on. -/
theorem macro_took {op : IrOpView} (h : MacroSlot op) {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat}
    (ht : (stepOpView p sys op st false = .cont st' ∧ c = 1) ∨ ∃ sh, stepOpView p sys op st false = .contSpan (c - 1) st' sh ∧ 1 < c) :
    c = opCuMax op ∧ ∃ (d : Fin 10) (v : UInt64), op.defRegMask = IrOpView.regBit d.val.toUInt8 ∧
      st' = PackedIrState.setReg { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (opCuMax op : Int) } } d.val.toUInt8 v (st.vm.pc + op.slotSpan) := by
  obtain ⟨d, v, h1, h2⟩ := macro_guest h p sys st
  have hp := macro_cost h
  rw [h2] at ht
  unfold stepMacroFixed stepMacroCond at ht
  dsimp only at ht
  rw [show Nat.max 1 (opCuMax op) = opCuMax op from Nat.max_eq_right hp] at ht
  rcases ht with ⟨ht, rfl⟩ | ⟨sh, ht, hc⟩ <;> (repeat' split at ht) <;> first
    | (cases ht; done)
    | (injection ht with e; subst e; exact ⟨by omega, d, v, h1, rfl⟩)
    | (injection ht with e1 e2 e3; subst e2; exact ⟨by omega, d, v, h1, rfl⟩)

theorem lea10_mask : ∀ d : Fin 10, (((regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false ∧
    (((regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) &&& regBit rax.val) == 0) = false ∧
    (((regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) &&& flagsBit) == 0) = false ∧
    ∀ j : Fin 10, j ≠ d → (((regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) &&& regBit (hostReg j).val) == 0) = true := by decide

theorem lea10_bytes (b : CodeBuf) (cuT cuA : UInt8) (d : Fin 10) (r2 r3 : UInt8) (a0 a1 : UInt32) :
    emitX64MacroStraightLine b .leaImm64 cuT cuA d.val.toUInt8 10 r2 r3 a0 a1 =
      (emitLea64Disp (emitMov64rm b rax rsp frameOffGuestR10) (hostReg d) rax (Int32.ofUInt32 a0), false, false) := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc]
  simp only [fin10_not_ge10 d, show ¬ (10 : UInt8).toNat < 10 by decide, ↓reduceIte, hostRegOf_fin10]

/-- **`leaImm64` of the frame pointer**: a load of `r10` from the host frame and one `LEA`. -/
theorem sim_lea10 (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    {span cuT cuA r2 r3 : UInt8} {a0 a1 : UInt32} {d : Fin 10}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .leaImm64 span cuT cuA d.val.toUInt8 10 r2 r3 a0 a1)
    (hsrc : SrcOk a.profile.feat ms.1 st.vm 10)
    (hfund : ((decodeMacroCu cuT : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + decodeMacroCu cuT))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (decodeMacroCu cuT) n (st.vm.pc + (if span == 0 then 1 else span.toNat))
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb.bytes.size) := by
  have hmf := MacroFixed.leaImm64 (vm := st.vm) 10 r2 a0 a1
  have hform := lea10_bytes b cuT cuA d r2 r3 a0 a1
  have guest := guest_macroFixed (sys := sys) hmf hcu hpc hcold hop hfund
  rw [hop, emitX64Op_macroFixed hmf] at ext ⊢
  dsimp only at ext ⊢
  rw [macroToBuf_of_noClob (by rw [hform]), hform] at ext ⊢
  dsimp only at ext ⊢
  let i1 := srcBytes 10 rax
  let i2 := lea64Disp (hostReg d) rax (Int32.ofUInt32 a0)
  have e1 : i1 = mov64rm rax rsp frameOffGuestR10 := by
    show (if (10 : Sbpf.Reg).toNat < 10 then _ else _) = _; exact ite_eq_right (by decide)
  have hb : (emitLea64Disp (emitMov64rm b rax rsp frameOffGuestR10) (hostReg d) rax (Int32.ofUInt32 a0)).bytes =
      CodeBuf.pushBytes b.bytes ((i1 ++ i2).map byteToU8) := by
    rw [emitLea64Disp_bytes, emitMov64rm_bytes, List.map_append, CodeBuf.pushBytes_append, e1]
  obtain ⟨hby, hoff⟩ := lay_bytes (offs := offs) (ptid := tid) hw wf hb rfl ext
  rw [List.map_append] at hby
  obtain ⟨hb1, hb2⟩ := (x64BytesAt_append_iff _ _ _ _).mp hby
  obtain ⟨k, G, hrun, hG, hkeep, -⟩ := src_run a rax hsrc hrel hat hb1
  have eS : srcReg 10 rax = rax := by unfold srcReg; exact ite_eq_right (by decide)
  rw [eS] at hG
  have hrun2 : Run a.profile base ms.1 (k + 1) (x64RemapOff cb offs b.bytes.size + i1.length + i2.length)
      (G.set (hostReg d) (G.get rax + (Int32.ofUInt32 a0).toBitVec.signExtend 64)) := by
    refine ExecSteps.trans hrun fun s1 h1 => ?_
    have hl := loadedX64_of_same_mem_pkru hat.2 (by rw [h1.proc_eq]) h1.pkru_eq
    refine (step_lea64Disp a.profile s1 (hostReg d) rax _ h1.tf_false (by
      rw [h1.rip_eq]; exact zellic_bytesAt_of_x64BytesAt_enc hl (by rw [List.length_map] at hb2; exact hb2))).mono fun s2 h2 => ?_
    have h3 := h1.trans h2.1
    rw [h1.rip_eq, addr_add_add, h1.gprs_eq] at h3
    exact h3
  obtain ⟨mt, hstep, hst⟩ := a.of_execSteps hrun2 ms.2
  have hf : X64Frame a.profile.feat defaultZoneMap (regBit (hostReg d).val ||| regBit rax.val ||| flagsBit) 0 ms.1 mt.1 :=
    x64Frame_of_stateAt_mask hst (fun r hr => by
      have n1 : hostReg d ≠ r := by rintro rfl; rw [(lea10_mask d).1] at hr; cases hr
      have n2 : r ≠ rax := by rintro rfl; rw [(lea10_mask d).2.1] at hr; cases hr
      rw [gprs_get_set_ne _ n1, hkeep r n2]) (lea10_mask d).2.2.1
  have hsim : X64SimRel (st.vm.setReg d.val.toUInt8 (st.vm.getReg 10 + sext32To64 (Int32.ofUInt32 a0))) mt.1 :=
    x64SimRel_update_of_frame hrel.1 hf (lea10_mask d).2.2.2 (by rw [hst.gprs_eq, gprs_get_set_self, hG, ← sext32To64_toBitVec]; rfl)
  refine ⟨_, mt, k + 1, guest, rfl, rfl, by simp [wroteSpan, PackedIrState.setReg, VmState.setReg], rfl, hstep,
    boundary_wroteSpan hrel hsim (hf.gpr x64Cu (mask_dst0f_cu d)), ⟨by rw [hst.rip_eq, hoff, List.length_append, Nat.add_assoc],
      loadedX64_of_same_mem_pkru hat.2 (by rw [hst.proc_eq]) hst.pkru_eq⟩,
    ⟨quietFrame hf (mask_dst0f_hot d), rfl, rfl, ?_⟩, hf.gpr rdx (mask_part (mask_dst0f_w d)).1, hf.gpr rcx (mask_part (mask_dst0f_w d)).2⟩
  exact vmState_getReg_setReg_ne _ d.val.toUInt8 10 _ (fun h => fin10_ne10 d (by rw [← h]; rfl))

/-- **A macro at the bytes `emitX64Op` appends for it.** -/
theorem macro_emitX64Op (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg}
    {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hop : MacroSlot (ir.getSlot st.vm.pc)) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hsrc : SrcOk a.profile.feat ms.1 st.vm 10)
    (hfund : ((opCuMax (ir.getSlot st.vm.pc) : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + opCuMax (ir.getSlot st.vm.pc))) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms
      (opCuMax (ir.getSlot st.vm.pc)) n (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb.bytes.size) := by
  generalize hs : ir.getSlot st.vm.pc = op at hop hfund hrel ext ⊢
  have hc : opCuMax op = match op with | .macroOp _ _ ct _ _ _ _ _ _ _ => decodeMacroCu ct | _ => 0 := by
    cases hop <;> exact Nat.max_eq_left (by assumption)
  have done : ∀ {ct sp : UInt8}, opCuMax op = decodeMacroCu ct → op.slotSpan = (if sp == 0 then 1 else sp.toNat) →
      (∀ (_ : ((decodeMacroCu ct : Nat) : Int) ≤ st.vm.cu.toInt) (_ : X64Boundary ms.1 st (n + decodeMacroCu ct))
        (_ : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb cb),
        SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms (decodeMacroCu ct) n
          (st.vm.pc + (if sp == 0 then 1 else sp.toNat))
          (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb.bytes.size)) →
      SpanStep a (QuietW a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms (opCuMax op) n (st.vm.pc + op.slotSpan)
        (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow redirect).cb.bytes.size) := fun e1 e2 h => by
    rw [e1] at hfund hrel ⊢
    rw [e2]
    have := h hfund hrel (by rw [hs]; exact ext)
    rw [hs] at this; exact this
  cases hop with
  | lea => exact done hc rfl fun hf hr hx => sim_emitX64Op_leaImm64 a base hcu hpc hcold hs hf hr hw wf hx hat
  | lea10 => exact done hc rfl fun hf hr hx => sim_lea10 a base hcu hpc hcold hs hsrc hf hr hw wf hx hat
  | zext _ _ _ _ _ _ _ _ _ _ h => exact done hc rfl fun hf hr hx => sim_emitX64Op_zextShift64 a base hcu hpc hcold hs h hf hr hw wf hx hat
  | sext _ _ _ _ _ _ _ _ _ _ h => exact done hc rfl fun hf hr hx => sim_emitX64Op_sextShift64 a base hcu hpc hcold hs h hf hr hw wf hx hat
  | ubfx _ _ _ _ _ _ _ _ _ _ h0 h1 h2 => exact done hc rfl fun hf hr hx => sim_emitX64Op_ubfx64 a base hcu hpc hcold hs h0 h1 h2 hf hr hw wf hx hat
  | rot => exact done hc rfl fun hf hr hx => sim_emitX64Op_rot64Imm a base hcu hpc hcold hs hf hr hw wf hx hat
  | shiftAdd _ _ _ _ _ _ _ _ _ _ h => exact done hc rfl fun hf hr hx => sim_emitX64Op_shiftAdd64 a base hcu hpc hcold hs h hf hr hw wf hx hat

#trjitt_verify_axioms sim_lea10
#trjitt_verify_axioms macro_emitX64Op

end Trjitt.Backend.X64OpSimRegMacro
