-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdForkRun
import Trjitt.Backend.Arm64ColdPaid
import Trjitt.Backend.Arm64PooledRun
import Trjitt.Backend.Arm64MacroTotal

/-!
# An operation between two runs of the cold stepper

`metered_step`: the stepper has no word for the operation, so its own code runs, and the guest has a unit but may not have enough. It takes the step, or it halts inside the operation.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProofBase Trjitt.Backend.BitVecBridges Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike)
open Trjitt.Backend.X64OpSimMacro (SpanSucc guest_cond_of_eq)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne

open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Relocation Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.RegMacro (stopAt nextJcc)
open Trjitt.Backend.X64OpSimMacro (MacroCond spanSucc_wroteSpan spanSucc_setReg2)

open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64IsaLemmas (sbpfGpr_inj)
open Trjitt.Backend.X64SymRun (cu_lt)

open Trjitt.Backend.X64MacroTotal (inRegs)

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- Outside key and control-flow slots the stepper skips a register macro,
    or an LDDW whose next slot holds a fused operation. -/
theorem unpooled_op {pc : Nat} (hk : (ir.getSlot pc).isKey = false) (hl : leavesBlock (ir.getSlot pc) = false) (h : isPooled ir pc = false) :
    (∃ k sp ct ca r0 r1 r2 r3 a0 a1, ir.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 ∧ inRegs k = true) ∨
      ∃ d v, ir.getSlot pc = .lddw d v ∧ ColdOp.unitSlot (ir.getSlot (pc + 1)) = false := by
  simp only [isPooled, hl, hk, Bool.not_false, Bool.true_and] at h
  unfold X64ColdMacro.replaysAt at h
  generalize ir.getSlot pc = op at *
  cases op with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    refine .inl ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, rfl, ?_⟩
    cases k <;> first
      | rfl
      | (cases hk; done)
      | cases h
  | lddw d v => exact .inr ⟨d, v, rfl, h⟩
  | fusedCmpBranch => cases hl
  | _ => cases h

/-- A second slot containing a macro prevents replay of this LDDW. -/
theorem unpooled_lddw_macro :
    let p := { (default : PackedIrProg) with numSlots := 3, slots := ⟨Array.replicate 48 0⟩ }
    let prog := (p.setSlot 0 (.lddw 0 7)).setSlot 1 (.macroOp .winLoadPair64 2 2 2 0 1 2 3 0 0)
    isPooled prog 0 = false ∧ ColdOp.unitSlot (prog.getSlot 1) = false := by
  intro p prog
  have op : prog.getSlot 0 = .lddw 0 7 := by decide +kernel
  have miss : isPooled prog 0 = false := by decide +kernel
  refine ⟨miss, ?_⟩
  rcases unpooled_op (ir := prog) (pc := 0) (by rw [op]; rfl) (by rw [op]; rfl) miss with
    ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ | ⟨_, _, _, next⟩
  · rw [op] at eq; contradiction
  · exact next

/-- A slot simulated at any word, as a step of the invariant. -/
theorem Live.span {E : ArmState → Prop} {st : PackedIrState} {s : ArmState} {i j c n next : Nat} {N : Nat} (L : Live ir plan env base sp ra fb st N i s)
    (h : SpanStep Quiet base (image ir plan) ir sys st s c n next j) :
    Go s fun u => ∃ st', Took ir sys c st st' ∧ st'.vm.pc = next ∧ st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧ st'.vm.mem = st.vm.mem ∧ Live ir plan env base sp ra fb st' n j u := by
  obtain ⟨st', t, k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨k, t, h6, st', h1, h2, h3, h9.2.1, L.quiet h9 h7 h8 h4 h5⟩

/-- Halted for want of units, the host at the epilogue. -/
def ShortAt (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (sys : SyscallHandler) (base fb : BitVec 64) (st : PackedIrState) (s u : ArmState) : Prop :=
  ∃ vm vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute vm vm' ∧ Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) vm s.mem
    (wordOf (fin ir plan).2 (fid plan 1)) u

theorem metered_step (X : Setting ir plan H base fb) {st : PackedIrState} {i : Nat} {s : ArmState} {b : CodeBuf} {isl : UInt32} (L : Live ir plan env base sp ra fb st 0 i s) (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hk : (ir.getSlot st.vm.pc).isKey = false) (hl : leavesBlock (ir.getSlot st.vm.pc) = false) (hu : isPooled ir st.vm.pc = false)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitMeteredToBuf b ir (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc)) (fin ir plan).1) :
    Go s fun u => (∃ c next, Took ir sys c st next ∧ next.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotStride ∧ next.vm.mem = st.vm.mem ∧
        Live ir plan env base sp ra fb next 0 ((emitMeteredToBuf b ir (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc)).bytes.size / 4) u) ∨ ShortAt ir plan env sys base fb st s u := by
  have R := X.cov.reloc
  have F := X.cov.fits
  have hW := X.cov.wf
  have hsm := F.code
  have hok := hW.operands _ hpc
  -- an operation with one price: pay, then its own code
  have fixed : ∀ {op : IrOpView}, ir.getSlot st.vm.pc = op → emitMeteredToBuf b ir (coldEnv ir plan isl) st.vm.pc op = emitOpToBuf (emitPaidToBuf b op.maxCu st.vm.pc (fid plan 1)) (coldEnv ir plan isl) st.vm.pc op →
      1 ≤ op.maxCu → op.maxCu ≤ 1000 → op.slotSpan = op.slotStride →
      (∀ q : Nat, 1 ≤ q → q < op.maxCu → st.vm.cu.toInt = q → HaltsAt ir sys .outOfCompute { st.vm with cu := 0, pc := st.vm.pc + q } st) →
      (∀ {b' : CodeBuf} {j : Nat} {u : ArmState}, CodeBufFixupsWf b' → b'.bytes.size = 4 * j → CodeBufExtends (emitOpToBuf b' (coldEnv ir plan isl) st.vm.pc op) (fin ir plan).1 →
        (op.maxCu : Int) ≤ st.vm.cu.toInt → Live ir plan env base sp ra fb st op.maxCu j u →
        SpanStep Quiet base (image ir plan) ir sys st u op.maxCu 0 (st.vm.pc + op.slotSpan) (j + measureOpWords (coldEnv ir plan isl) st.vm.pc op)) →
      Go s fun u => (∃ c next, Took ir sys c st next ∧ next.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotStride ∧ next.vm.mem = st.vm.mem ∧
        Live ir plan env base sp ra fb next 0 ((emitMeteredToBuf b ir (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc)).bytes.size / 4) u) ∨ ShortAt ir plan env sys base fb st s u := by
    intro op hop he h1 h2 hsp short sim
    rw [hop, he] at ext ⊢
    have g1 : Grew b (emitPaidToBuf b op.maxCu st.vm.pc (fid plan 1)) := inferInstance
    have g2 : Grew (emitPaidToBuf b op.maxCu st.vm.pc (fid plan 1)) (emitOpToBuf (emitPaidToBuf b op.maxCu st.vm.pc (fid plan 1)) (coldEnv ir plan isl) st.vm.pc op) := inferInstance
    have ext1 := (g2.ext (Nat.lt_of_le_of_lt ext.bytesPrefix.1 hsm)).trans ext
    have w1 := g1.wf (Nat.lt_of_le_of_lt ext1.bytesPrefix.1 hsm) hw
    have z1 : (emitPaidToBuf b op.maxCu st.vm.pc (fid plan 1)).bytes.size = 4 * (i + len (paidL op.maxCu st.vm.pc (fid plan 1))) := by
      rw [paid_code]
      have : (codeOf (paidL op.maxCu st.vm.pc (fid plan 1)) b).bytes.size = b.bytes.size + 4 * len (paidL op.maxCu st.vm.pc (fid plan 1)) := emitL_size 0 _ (b, #[])
      rw [this, hz]; omega
    have C := placed_plain (base := base) R F.ids (plain_paid op.maxCu st.vm.pc (fid plan 1)) hw hz (by rw [← paid_code]; exact ext1)
    refine Go.trans (paid_step X L C (short_len _ (by omega) _) hcu h1 h2 fun q a b c => ⟨_, short q a b c, .refl _ _⟩) fun u h => ?_
    rcases h with ⟨hf, L1⟩ | h
    · refine (Live.span (E := fun _ => True) L1 (sim w1 z1 ext hf L1)).mono fun v ⟨st', a, b', c, d, e⟩ => .inl ⟨_, st', a, by rw [b', hsp], d, ?_⟩
      rw [emitOpToBuf_size, z1, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]; exact e
    · exact .refl (.inr h)
  rcases unpooled_op hk hl hu with ⟨k, sp', ct, ca, r0, r1, r2, r3, a0, a1, hop, hr⟩ | ⟨d, v, hop, -⟩
  · rw [hop] at hok
    have h1 : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true := by simp only [IrOpView.operandOk, Bool.and_eq_true] at hok; exact hok.1.1
    have h2 := X64MacroTotal.constOk_of hr hok
    have hF := Arm64CoverCheck.slotB_macro_total (F := ir.cfg.stackFrameSize) hr hok
    have hct := cu_lt ct
    have hca := cu_lt ca
    have pct := X64OpSim.decodeMacroCu_pos ct
    cases hf : isForkKind k with
    | true =>
      have hs : (condSlot (.macroOp k sp' ct ca r0 r1 r2 r3 a0 a1) || wideSlot (.macroOp k sp' ct ca r0 r1 r2 r3 a0 a1)) = true := by
        simp only [Arm64CoverCheck.slotB, Bool.or_eq_true] at hF ⊢
        cases k <;> first
          | (cases hf; done)
          | simpa [aluSlot, Arm64OpSimDiv.divSlot, Arm64OpSimBranch.branchSlot, Arm64ProgramSim.memSlot, Arm64OpSimFrame.frameSlot, macroSlot, Arm64OpSimFrame.bumpOf] using hF
      rw [hop, metered_fork hf] at ext
      refine (fork_step X L hop hcu hpc hs hw hz ext).mono fun u h => ?_
      rw [hop, metered_fork hf]
      refine h.imp (fun ⟨c, next, a, b', c', d⟩ => ⟨c, next, a, ?_, c', d⟩) id
      rw [b']; rfl
    | false =>
      have hs : macroSlot (.macroOp k sp' ct ca r0 r1 r2 r3 a0 a1) = true := by
        simp only [Arm64CoverCheck.slotB, Bool.or_eq_true] at hF
        cases k <;> first
          | (cases hf; done)
          | (cases hr; done)
          | simpa [aluSlot, Arm64OpSimDiv.divSlot, Arm64OpSimBranch.branchSlot, Arm64ProgramSim.memSlot, Arm64OpSimFrame.frameSlot, condSlot, wideSlot, Arm64OpSimFrame.bumpOf] using hF
      have hm := macroSlot_meta hs
      refine fixed hop (by unfold emitMeteredToBuf; dsimp only; rw [if_neg (by rw [hf]; decide)]; rfl) hm.2.2 (by show max (decodeMacroCu ct) (decodeMacroCu ca) ≤ 1000; omega) hm.2.1.symm (fun q q1 q2 q3 => ?_) fun {b' j u} w z e hfund L1 => ?_
      · -- inside a macro with one price the slots cost one unit each
        obtain ⟨f, next, _, g, hf', -⟩ := RegMacro.macro_guest (sys := sys) X64Machine.zellicBaseProfile h1 h2 hop hcu hpc L.cold L.size
        have e : RegMacro.price ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) = max (decodeMacroCu ct) (decodeMacroCu ca) := by
          have hle : decodeMacroCu ca ≤ decodeMacroCu ct := by
            cases k <;> first
              | (cases hf; done)
              | (cases hr; done)
              | (simp only [macroOperandOk, Bool.and_eq_true, decide_eq_true_eq] at h1; first | exact h1.2 | exact h1.1.2)
          rw [Nat.max_eq_left hle]
          cases k <;> first
            | rfl
            | (cases hf; done)
            | (cases hr; done)
        have hq := hf' q
        rw [show RegMacro.stopAt k _ _ _ _ st.vm.pc q = st.vm.pc + q by cases k <;> first | rfl | (cases hf; done)] at hq
        rw [← hq]
        exact X64ColdMacro.cond_short q1 (by rw [e]; exact q2) q3 g
      · have := sim_macro (sys := sys) (env := coldEnv ir plan isl) (n := 0) base (b := b') (offs := (fin ir plan).2) hW.operands (by rw [hop]; exact hs) L1.size hpc L1.cold (by rw [hop]; exact hfund)
          (by rw [hop, Nat.zero_add]; exact L1.rel) w z (by rw [hop]; exact e) L1.at'
        rw [hop] at this; exact this
  · refine fixed hop rfl (Nat.le_refl 1) (show 1 ≤ 1000 by decide) rfl (fun q q1 q2 _ => absurd q2 (by show ¬ q < 1; omega)) fun {b' j u} w z e hfund L1 => ?_
    have := slotSim_alu base b' (fin ir plan).1 (fin ir plan).2 (coldEnv ir plan isl) j 0 ir sys st u ⟨hW.operands, (vers X).1, by rw [hop]; rfl⟩ L1.size hcu hpc L1.cold (by rw [Nat.zero_add]; exact L1.rel) w z
      (by rw [hop]; exact e) L1.at'
    rw [hop] at this
    exact this.span

end

#trjitt_verify_axioms unpooled_op
#trjitt_verify_axioms metered_step

end Trjitt.Backend.Arm64Cold
