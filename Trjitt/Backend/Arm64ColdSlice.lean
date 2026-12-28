-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64KeyCold
import Trjitt.Backend.Arm64ColdSegment
import Trjitt.Backend.Arm64ColdMetered

/-!
# The replay of a slice

`replay_chain`: a guest that has paid for a slice whose window check failed goes over it on the cold path. The stepper runs what it has words for, and between its runs stand the slice's own macros. The host ends
behind the slice, or where a comparison of two keys at its end sent the guest, or reports the guest's trap, with what the guest had paid for the slots behind it given back.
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

open Trjitt.Backend.X64ColdSim (runToks)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.PlanFlow

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- **An operation the stepper has no word for**, paid for: its own code. -/
theorem funded_step (X : Setting ir plan H base fb) {st : PackedIrState} {i n : Nat} {s : ArmState} {b : CodeBuf} {isl : UInt32} (L : Live ir plan env base sp ra fb st (n + (ir.getSlot st.vm.pc).maxCu) i s)
    (fund : ((n + (ir.getSlot st.vm.pc).maxCu : Nat) : Int) ≤ st.vm.cu.toInt)
    (hpc : st.vm.pc < ir.numSlots) (hk : (ir.getSlot st.vm.pc).isKey = false) (hl : leavesBlock (ir.getSlot st.vm.pc) = false) (hu : isPooled ir st.vm.pc = false)
    (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc)) (fin ir plan).1) :
    ¬ st.vm.cu ≤ 0 ∧ Go s fun u => ∃ c next, Took ir sys c st next ∧ c ≤ (ir.getSlot st.vm.pc).maxCu ∧ next.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧
        next.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotStride ∧ next.vm.mem = st.vm.mem ∧
        Live ir plan env base sp ra fb next n ((emitOpToBuf b (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc)).bytes.size / 4) u := by
  have hW := X.cov.wf
  have hok := hW.operands _ hpc
  have hsz : (emitOpToBuf b (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc)).bytes.size / 4 = i + measureOpWords (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc) := by
    rw [emitOpToBuf_size, hz]; omega
  -- a step in the form of the simulations
  have wrap : (ir.getSlot st.vm.pc).slotSpan = (ir.getSlot st.vm.pc).slotStride → 1 ≤ (ir.getSlot st.vm.pc).maxCu →
      (∃ c, c ≤ (ir.getSlot st.vm.pc).maxCu ∧ SpanStep Quiet base (image ir plan) ir sys st s c n (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) (i + measureOpWords (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc))) →
      ¬ st.vm.cu ≤ 0 ∧ Go s fun u => ∃ c next, Took ir sys c st next ∧ c ≤ (ir.getSlot st.vm.pc).maxCu ∧ next.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧
        next.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotStride ∧ next.vm.mem = st.vm.mem ∧
        Live ir plan env base sp ra fb next n ((emitOpToBuf b (coldEnv ir plan isl) st.vm.pc (ir.getSlot st.vm.pc)).bytes.size / 4) u := by
    intro h1 h2 ⟨c, hc, h⟩
    refine ⟨by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega, ?_⟩
    rw [hsz, ← h1]
    exact (Live.span (E := fun _ => True) L h).mono fun u ⟨next, a, b, c', d, e⟩ => ⟨c, next, a, hc, c', b, d, e⟩
  have fund' : (((ir.getSlot st.vm.pc).maxCu : Nat) : Int) ≤ st.vm.cu.toInt := by omega
  rcases unpooled_op hk hl hu with ⟨k, sp', ct, ca, r0, r1, r2, r3, a0, a1, hop, hr⟩ | ⟨d, v, hop, -⟩
  · have hF := Arm64CoverCheck.slotB_macro_total (F := ir.cfg.stackFrameSize) hr (hop ▸ hok)
    have hs : macroSlot (ir.getSlot st.vm.pc) = true ∨ condSlot (ir.getSlot st.vm.pc) = true ∨ wideSlot (ir.getSlot st.vm.pc) = true := by
      rw [hop]
      simp only [Arm64CoverCheck.slotB, Bool.or_eq_true] at hF
      simpa [aluSlot, Arm64OpSimDiv.divSlot, Arm64OpSimBranch.branchSlot, Arm64ProgramSim.memSlot, Arm64OpSimFrame.frameSlot, Arm64OpSimFrame.bumpOf, _root_.or_assoc] using hF
    rcases hs with hs | hs | hs
    · have m := macroSlot_meta hs
      exact wrap m.2.1.symm m.2.2 ⟨_, Nat.le_refl _, sim_macro base hW.operands hs L.size hpc L.cold fund' L.rel hw hz ext L.at'⟩
    · have m := condSlot_meta hs
      exact wrap m.2.1.symm m.2.2 (sim_condMacro base hW.operands hs L.size hpc L.cold fund' L.rel hw hz ext L.at')
    · have m := wideSlot_meta hs
      exact wrap m.2.1.symm m.2.2 (sim_wideMacro base hW.operands hs L.size hpc L.cold fund' L.rel hw hz ext L.at')
  · have hc : (ir.getSlot st.vm.pc).maxCu = 1 := by rw [hop]; rfl
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    refine wrap (by rw [hop]; rfl) (by omega) ⟨1, by omega, ?_⟩
    exact (slotSim_alu base b (fin ir plan).1 (fin ir plan).2 (coldEnv ir plan isl) i n ir sys st s ⟨hW.operands, (vers X).1, by rw [hop]; rfl⟩ L.size hcu hpc L.cold (by rw [← hc]; exact L.rel) hw hz ext L.at').span

/-- **Where the host is behind the replay** of the slots up to `e`, with `M` units left to pay behind them. -/
def ReplayEnds (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (sys : SyscallHandler) (base sp ra fb : BitVec 64) (e M : Nat) (resume : UInt32) (g : HostSide) (st : PackedIrState) (u : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  (∃ c st1, GPath ir sys c st st1 ∧ Guest ir sys st1 g ∧ st1.vm.pc = e ∧ (M : Int) ≤ st1.vm.cu.toInt ∧ Live ir plan env base sp ra fb st1 M (wordOf (fin ir plan).2 resume) u) ∨
    (∃ c st1 c' st2, GPath ir sys c st st1 ∧ Took ir sys c' st1 st2 ∧ Guest ir sys st2 g ∧ Arrived ir plan env base sp ra fb st2 u) ∨
    ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u

theorem ReplayEnds.behind {e c M : Nat} {resume : UInt32} {g : HostSide} {st st1 : PackedIrState} {u : ArmState} (p : GPath ir sys c st st1) (h : ReplayEnds ir plan env sys base sp ra fb e M resume g st1 u) :
    ReplayEnds ir plan env sys base sp ra fb e M resume g st u := by
  rcases h with ⟨c', st2, p', h⟩ | ⟨c', st2, d, st3, p', h⟩ | ⟨code, vm, hd, h⟩
  · exact .inl ⟨_, st2, p.trans p', h⟩
  · exact .inr (.inl ⟨_, st2, d, st3, p.trans p', h⟩)
  · exact .inr (.inr ⟨code, vm, fated_behind p hd, h⟩)

theorem replay_chain (X : Setting ir plan H base fb) {isl resume : UInt32} {a0 e z M : Nat} (he : e ≤ ir.numSlots) (B : Bounds ir a0 z) (hez : e ≤ z) {g : HostSide} : ∀ (fuel : Nat) {pc owed : Nat} {t : ChainSt} {st : PackedIrState} {s : ArmState}, e - pc < fuel →
    ChainOk t → ChainIn ir plan true (chainReplay ir (coldEnv ir plan isl) (fid plan 23) resume e fuel pc owed t) → Guest ir sys st g → st.vm.pc = pc → Strides ir pc e → Strides ir a0 pc →
    (∀ q, Strides ir pc q → q < e → ((ir.getSlot q).isKey = false ∧ leavesBlock (ir.getSlot q) = false) ∨ ∃ gs, KeyIn ir gs q) → owed = blockCuSum ir pc e + M → (owed : Int) ≤ st.vm.cu.toInt → owed < 2 ^ 32 →
    Live ir plan env base sp ra fb st owed (chainWord t) s →
    OGo H g s (fun u => ReplayEnds ir plan env sys base sp ra fb e M resume g st u)
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, pc, owed, t, st, s, hf, Ok, In, Gu, hpc, hst, hs0, ops, hsum, fund, small, L => by
    have R := X.cov.reloc
    have F := X.cov.fits
    have hsm : ∀ {b : CodeBuf}, CodeBufExtends b (fin ir plan).1 → b.bytes.size < 2 ^ 32 := fun h => Nat.lt_of_le_of_lt h.bytesPrefix.1 F.code
    have hle := hst.le
    rw [chainReplay] at In
    dsimp only at In
    by_cases hlt : pc < e
    · rw [ite_eq_left hlt] at In
      have hs := blockCuSum_of_lt ir hlt
      rcases (ops pc (.refl _) hlt).symm with ⟨gs, K⟩ | ⟨o1, o2⟩
      · -- a comparison of two keys, which ends the block
        have hky : (ir.getSlot pc).isKey = true ∧ (ir.getSlot pc).maxCu = 16 := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := K; rw [h]; exact ⟨rfl, rfl⟩
        rw [ite_eq_left hky.1] at In
        have ext : CodeBufExtends (emitKeyToBuf (emitRefundToBuf t.buf owed) ir (coldEnv ir plan isl) pc) (fin ir plan).1 := In.code
        have g0 : Grew t.buf (emitRefundToBuf t.buf owed) := inferInstance
        have g1 : Grew (emitRefundToBuf t.buf owed) (emitKeyToBuf (emitRefundToBuf t.buf owed) ir (coldEnv ir plan isl) pc) := inferInstance
        have x0 := (g1.ext (hsm ext)).trans ext
        have C := placed_plain (base := base) R F.ids (is := giveBackL owed) rfl Ok.wf Ok.word (by rw [← refund_code]; exact x0)
        refine OGo.trans (refund_step L C).lift fun u L1 => ?_
        subst hpc
        have hns : ∀ h, ir.getSlot st.vm.pc ≠ .callSyscall h := fun h e => by rw [e] at hky; cases hky.1
        have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
        have hz : (emitRefundToBuf t.buf owed).bytes.size = 4 * (chainWord t + len (giveBackL owed)) := by
          have e : (codeOf (giveBackL owed) t.buf).bytes.size = t.buf.bytes.size + 4 * len (giveBackL owed) := emitL_size 0 _ (t.buf, #[])
          rw [refund_code, e, Ok.word]; omega
        refine (key_slot_cold X K Gu.cacheless B hs0 (Nat.lt_of_lt_of_le hlt hez) L1 hcu (g0.wf (hsm x0) Ok.wf) hz ext).mono fun u2 h2 => ?_
        rcases h2 with ⟨c, st1, took, hmem, h⟩ | h
        · exact .inr (.inl ⟨0, st, c, st1, .refl _, took, Gu.step hcu (by omega) L.cold hns (lay_of_eq hmem) took, h⟩)
        · exact .inr (.inr h)
      rw [ite_eq_right (by rw [o1]; decide)] at In
      have pos := IrOpView.slotStride_pos (ir.getSlot pc)
      obtain ⟨p1, p2, p3, p4, p5⟩ := pooledRun_spec (ir := ir) (stop := e) (e - pc) 0 (Nat.le_refl _) hst
      generalize pooledRun ir e (e - pc) pc 0 = r at *
      obtain ⟨m, n⟩ := r
      dsimp only at p1 p2 p3 p4 p5 In
      have hm := p2.le
      by_cases hr : pc < m
      · -- a run on the stepper
        rw [ite_eq_left hr] at In
        have hs := X64BlockRun.blockCuSum_split hst p1 hm
        have ch := chains_run ir (fid plan 23) t pc m owed
        have cr := chains_replay ir (coldEnv ir plan isl) (fid plan 23) resume e fuel m (owed - n) (chainRun ir (fid plan 23) t pc m owed)
        have In1 := In.back cr (hsm In.code)
        have Ok1 := Ok.next ch (hsm In1.code)
        refine OGo.trans (chain_run X (owed := true) (N := owed) (M := owed) Ok In1 Gu hpc hr (by omega) p1 (fun q a b => ⟨p3 q a b, by have := p3 q a b; simp only [isPooled, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1.2⟩) small ⟨rfl, fund, by omega⟩ L) fun u h => ?_
        rcases h with ⟨c, st1, p, G1, hpc1, hcu1, -, L1⟩ | h
        · rw [ite_eq_left rfl] at L1
          exact (replay_chain (M := M) X he B hez fuel (by omega) Ok1 In G1 hpc1 p2 (hs0.trans p1) (fun q a b => ops q (p1.trans a) b) (by omega) (by omega) (by omega) (by rw [show owed - n = owed - blockCuSum ir pc m by omega]; exact L1)).mono
            fun _ h => h.behind p
        · exact ⟨0, u, .zero _, .inr (.inr h)⟩
      · -- an operation of its own
        obtain rfl : m = pc := by have := p1.le; omega
        rw [ite_eq_right hr] at In
        have hu := p5 rfl hlt
        have st1 : Strides ir (m + (ir.getSlot m).slotStride) e := by
          cases hst with
          | refl => omega
          | step h => exact h
        have ch : Chains t { t with buf := emitOpToBuf t.buf (coldEnv ir plan isl) m (ir.getSlot m) } := .code t inferInstance
        have cr := chains_replay ir (coldEnv ir plan isl) (fid plan 23) resume e fuel (m + (ir.getSlot m).slotStride) (owed - (ir.getSlot m).maxCu) { t with buf := emitOpToBuf t.buf (coldEnv ir plan isl) m (ir.getSlot m) }
        have In1 := In.back cr (hsm In.code)
        have Ok1 := Ok.next ch (hsm In1.code)
        have ext : CodeBufExtends (emitOpToBuf t.buf (coldEnv ir plan isl) m (ir.getSlot m)) (fin ir plan).1 := In1.code
        have hn : st.vm.pc < ir.numSlots := by omega
        subst hpc
        obtain ⟨hcu, go⟩ := funded_step (sys := sys) (isl := isl) (n := owed - (ir.getSlot st.vm.pc).maxCu) X (by rw [Nat.sub_add_cancel (by omega)]; exact L) (by rw [Nat.sub_add_cancel (by omega)]; exact fund) hn o1 o2 hu Ok.wf Ok.word ext
        refine OGo.trans go.lift fun u2 ⟨c, next, took, hc, ecu, hp', hmem, L2⟩ => ?_
        have G2 := Gu.step hcu hn L.cold (fun h e => by rw [e] at o2; cases o2) (lay_of_eq hmem) took
        have ecu' : next.vm.cu.toInt = st.vm.cu.toInt - (c : Int) := by rw [ecu]; exact int64_sub_nat_toInt_exact _ _ (by omega)
        refine (replay_chain (M := M) X he B hez fuel (by omega) Ok1 In G2 hp' st1 (hs0.trans (.step (.refl _))) (fun q a b => ops q (.step a) b) (by omega) (by omega) (by omega) L2).mono fun _ h => ?_
        exact h.behind (.step took (.refl _))
    · -- on behind the slice
      rw [ite_eq_right hlt] at In
      have ext : CodeBufExtends (emitBToTarget t.buf resume) (fin ir plan).1 := In.code
      have C := placed_plain (base := base) R F.ids (is := [bTo resume]) rfl Ok.wf Ok.word ext
      have hz : owed = M := by rw [hsum, blockCuSum_of_ge ir (by omega), Nat.zero_add]
      subst hz
      exact ((live_b L C).mono fun u L1 => .inl ⟨0, st, .refl _, Gu, by omega, fund, L1⟩).lift

end

#trjitt_verify_axioms funded_step
#trjitt_verify_axioms replay_chain

end Trjitt.Backend.Arm64Cold
