import Trjitt.Backend.X64RegMacro
import Trjitt.Backend.X64OpSimRegMacro

/-!
# Division by a constant behind window checks

`QuotSlot`: the two macros that divide by a constant. A division that multiplies uses `rdx`, which holds the pointer of the first window, and the emitter
reloads it from its vector register when the slice keeps it there. `quot_host` is the step on the host with what happens to both window registers.
-/

namespace Trjitt.Backend.X64QuotSlot

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64RunKit Trjitt.Backend.X64SymRun
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)
open Trjitt.Emit.ConstDiv Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64XmmProofs

/-- A division by a constant that is not zero. -/
inductive QuotSlot : IrOpView → Prop
  | q64 (sp ct ca : UInt8) (d : Fin 10) (r1 r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) (h : a1 ≠ 0) :
      QuotSlot (.macroOp .constUdiv64 sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1)
  | q32 (sp ct ca : UInt8) (d : Fin 10) (r1 r2 r3 : UInt8) (a0 a1 : UInt32) (hc : decodeMacroCu ca ≤ decodeMacroCu ct) (h : a1 ≠ 0) :
      QuotSlot (.macroOp .constUdiv32 sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1)

theorem QuotSlot.meta {op : IrOpView} (h : QuotSlot op) : op.slotStride = op.slotSpan ∧ 1 ≤ opCuMax op := by
  cases h <;> exact ⟨rfl, Nat.le_trans (decodeMacroCu_pos _) (Nat.le_max_left _ _)⟩

/-- **The guest's side**: one register, at a fixed price. -/
theorem quot_guest {op : IrOpView} (h : QuotSlot op) (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) :
    ∃ (d : Fin 10) (v : UInt64), op.defRegMask = IrOpView.regBit d.val.toUInt8 ∧ stepOpView p sys op st false =
      stepMacroFixed st (opCuMax op) (PackedIrState.setReg { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (opCuMax op : Int) } }
        d.val.toUInt8 v (st.vm.pc + op.slotSpan)) := by
  cases h with
  | q64 sp ct ca d r1 r2 r3 a0 a1 hc h =>
    have hm : opCuMax (.macroOp .constUdiv64 sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1) = decodeMacroCu ct := Nat.max_eq_left hc
    rw [hm]
    refine ⟨d, if (a0 &&& 1) == 1 then st.vm.getReg d.val.toUInt8 % divisor64 a0 a1 else st.vm.getReg d.val.toUInt8 / divisor64 a0 a1, rfl, ?_⟩
    have hz : (divisor64 a0 a1 == 0) = false := beq_eq_false_iff_ne.mpr (divisor64_ne h)
    unfold divisor64 at hz ⊢
    simp only [stepOpView, stepMacroOp, hz, Bool.false_eq_true, ↓reduceIte]
    rfl
  | q32 sp ct ca d r1 r2 r3 a0 a1 hc h =>
    have hm : opCuMax (.macroOp .constUdiv32 sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1) = decodeMacroCu ct := Nat.max_eq_left hc
    rw [hm]
    refine ⟨d, (if (a0 &&& 1) == 1 then (st.vm.getReg d.val.toUInt8).toUInt32 % a1 else (st.vm.getReg d.val.toUInt8).toUInt32 / a1).toUInt64, rfl, ?_⟩
    have hz : (a1 == 0) = false := beq_eq_false_iff_ne.mpr h
    simp only [stepOpView, stepMacroOp, hz, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- What a step of such a macro is, when it goes on. -/
theorem quot_took {op : IrOpView} (h : QuotSlot op) {p : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}
    (ht : stepOpView p sys op st false = .cont st' ∨ ∃ c sh, stepOpView p sys op st false = .contSpan c st' sh) :
    ∃ (cu : Int64) (d : Fin 10) (v : UInt64), op.defRegMask = IrOpView.regBit d.val.toUInt8 ∧
      st' = PackedIrState.setReg { st with vm := { st.vm with cu := cu } } d.val.toUInt8 v (st.vm.pc + op.slotSpan) := by
  obtain ⟨d, v, h1, h2⟩ := quot_guest h p sys st
  refine ⟨st.vm.cu - Int64.ofInt (opCuMax op : Int), d, v, h1, ?_⟩
  rw [h2] at ht
  unfold stepMacroFixed stepMacroCond at ht
  dsimp only at ht
  rcases ht with ht | ⟨_, _, ht⟩ <;> (repeat' split at ht) <;> first
    | (cases ht; done)
    | (injection ht with e; exact e.symm)
    | (injection ht with _ e; exact e.symm)

/-- What the division leaves of the window registers. -/
def QuotEff (feat : Features) (w0 : Bool) : Effect := fun st s st' t =>
  Quiet feat st s st' t ∧ t.cpu.gpr.get rcx = s.cpu.gpr.get rcx ∧
    (w0 = true → t.cpu.gpr.get rdx = s.cpu.gpr.get rdx ∨ t.cpu.gpr.get rdx = xmmLo s 5)

/-- **The division on the host**, at the bytes `emitX64Op` appends for it. -/
theorem quot_host (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hop : QuotSlot (ir.getSlot st.vm.pc)) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (h10 : SrcOk a.profile.feat ms.1 st.vm 10) (hfund : ((opCuMax (ir.getSlot st.vm.pc) : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + opCuMax (ir.getSlot st.vm.pc))) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    SpanStep a (QuotEff a.profile.feat w0) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms (opCuMax (ir.getSlot st.vm.pc)) n
      (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)
      (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 slow redirect).cb.bytes.size) := by
  have hstep := stepPackedIr_hot (sys := sys) hcu hpc hcold (rfl : ir.getSlot st.vm.pc = _)
  have hsz := hrel.1.2.1
  generalize hs : ir.getSlot st.vm.pc = op at hop hfund hrel hstep ext ⊢
  have eq : ({ st with coldMidBlock := false } : PackedIrState) = st := by rw [← hcold]
  rw [eq] at hstep
  -- both kinds: a run that computes `v` in `d`, with the window registers as `clob` says
  have key : ∀ {k : MacroKind} {sp ct ca r1 r2 r3 : UInt8} {a0 a1 : UInt32} {d : Fin 10} {v : UInt64} {clob : Bool},
      op = .macroOp k sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1 → X64OpSimMacro.RegMacro k → decodeMacroCu ca ≤ decodeMacroCu ct →
      stepOpView ir sys op st false = stepMacroFixed st (opCuMax op) (PackedIrState.setReg { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (opCuMax op : Int) } }
        d.val.toUInt8 v (st.vm.pc + op.slotSpan)) →
      Writes (ScrP clob) a.profile st.vm (fun b => (emitX64MacroStraightLine b k ct ca d.val.toUInt8 r1 r2 r3 a0 a1).1) d v →
      (∀ b, (emitX64MacroStraightLine b k ct ca d.val.toUInt8 r1 r2 r3 a0 a1).2 = (clob, false)) →
      SpanStep a (QuotEff a.profile.feat w0) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms (opCuMax op) n (st.vm.pc + op.slotSpan)
        (x64RemapOff cb offs (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow redirect).cb.bytes.size) := by
    intro k sp ct ca r1 r2 r3 a0 a1 d v clob e hk hc hg W hflag
    subst e
    obtain ⟨G, Φ, S, k1, k2⟩ := W b ms.1.cpu.gpr hrel.1.2.2
    have hmax : opCuMax (.macroOp k sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1) = decodeMacroCu ct := Nat.max_eq_left hc
    rw [hmax] at hrel hfund hg ⊢
    have es : ∀ nxt, PackedIrState.setReg { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (decodeMacroCu ct : Int) } } d.val.toUInt8 v nxt =
        wroteSpan st d.val.toUInt8 v nxt (decodeMacroCu ct) := fun nxt => by unfold wroteSpan PackedIrState.setReg; simp only [hcold]
    rw [es] at hg
    have guest := guest_cond_of_eq (ir := ir) (sys := sys) (st := st) (hstep.trans hg) (decodeMacroCu_pos ct) hfund
    have ek : ∀ q, q = rcx ∨ (q = rdx ∧ clob = false) → G.get q = ms.1.cpu.gpr.get q := fun q hq => by
      have hd := (by decide : ∀ d : Fin 10, rcx ≠ hostReg d ∧ rdx ≠ hostReg d) d
      rcases hq with rfl | ⟨rfl, hq⟩
      · exact k2 _ hd.1 fun h => h.elim (fun h => absurd h (by decide)) fun h => absurd h.1 (by decide)
      · exact k2 _ hd.2 fun h => h.elim (fun h => absurd h (by decide)) fun h => by rw [hq] at h; cases h.2
    rw [emitX64Op_regMacro hk] at ext ⊢
    unfold emitX64MacroStraightLineToBuf at ext ⊢
    have hf := hflag b
    dsimp only at S
    generalize hE : emitX64MacroStraightLine b k ct ca d.val.toUInt8 r1 r2 r3 a0 a1 = E at S hf ext ⊢
    obtain ⟨b1, c0, c1⟩ := E
    injection hf with f0 f1
    dsimp only at f0 f1 S ext ⊢
    subst f0 f1
    have sp1 := span_of_sym_to a base (n := n) (offs := offs) (tid := tid) c0 false w0 w1 (mx := decodeMacroCu ct) hrel (Nat.le_refl _) guest
      (spanSucc_wroteSpan (fin10_ne10 d)) h10 S (RegMacro.holds_set hsz hrel.1.2.2 k1 fun j hj => k2 _ (host_inj hj) (fun h => host_scratch j (RegMacro.scr_p h)))
      (by rw [k2 _ (Ne.symm (X64Proofs.hostReg_ne_x64Cu d)) (fun h => cu_scratch (RegMacro.scr_p h)), Nat.sub_self]; exact (BitVec.add_zero _).symm) hw wf ext hat
    obtain ⟨st1, mt, k', g1, g2, g3, g4, g5, g6, g7, g8, q, hr⟩ := sp1
    refine ⟨st1, mt, k', g1, g2, g3, g4, g5, g6, g7, g8, q, ?_, fun hw0 => ?_⟩
    · rw [hr]; unfold reloadGprs
      cases c0 && w0
      · exact ek _ (.inl rfl)
      · exact (gprs_get_set_ne _ (show x64Win0 ≠ rcx by decide) _).trans (ek _ (.inl rfl))
    · rw [hr]; unfold reloadGprs
      cases c0 with
      | false => exact .inl (ek _ (.inr ⟨rfl, rfl⟩))
      | true => rw [hw0]; exact .inr (gprs_get_set_self G x64Win0 (xmmLo ms.1 ⟨5, by decide⟩))
  cases hop with
  | q64 sp ct ca d r1 r2 r3 a0 a1 hc h =>
    refine key rfl trivial hc ?_ (writes_udiv64 a.profile st.vm ct ca d r2 r3 a0 a1 r1 h) fun b => ?_
    · have hz : (divisor64 a0 a1 == 0) = false := beq_eq_false_iff_ne.mpr (divisor64_ne h)
      have hm : opCuMax (.macroOp .constUdiv64 sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1) = decodeMacroCu ct := Nat.max_eq_left hc
      rw [hm]
      unfold divisor64 at hz ⊢
      simp only [stepOpView, stepMacroOp, hz, Bool.false_eq_true, ↓reduceIte]
      rfl
    · obtain ⟨pl, hp⟩ := chooseUdiv64Magic_isSome _ (divisor64_ne (a0 := a0) h)
      unfold clob64
      rw [hp]
      dsimp only [emitX64MacroStraightLine]
      unfold divisor64 at hp
      simp only [fin10_not_ge10 d, ↓reduceIte, hp]
      cases pl <;> rfl
  | q32 sp ct ca d r1 r2 r3 a0 a1 hc h =>
    refine key rfl trivial hc ?_ (writes_udiv32 a.profile st.vm ct ca d r2 r3 a0 a1 r1 h) fun b => ?_
    · have hz : (a1 == 0) = false := beq_eq_false_iff_ne.mpr h
      have hm : opCuMax (.macroOp .constUdiv32 sp ct ca d.val.toUInt8 r1 r2 r3 a0 a1) = decodeMacroCu ct := Nat.max_eq_left hc
      rw [hm]
      simp only [stepOpView, stepMacroOp, hz, Bool.false_eq_true, ↓reduceIte]
      rfl
    · obtain ⟨pl, hp⟩ := chooseUdiv32Magic_isSome _ h
      unfold clob32
      rw [hp]
      dsimp only [emitX64MacroStraightLine]
      simp only [fin10_not_ge10 d, ↓reduceIte, hp]
      cases pl <;> rfl

#trjitt_verify_axioms quot_took
#trjitt_verify_axioms quot_host

end Trjitt.Backend.X64QuotSlot
