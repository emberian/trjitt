-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdChain
import Trjitt.Backend.Arm64LastSlot
import Trjitt.Backend.X64ReplaySound
import Trjitt.Backend.X64ColdTakes

/-!
# Every underfunded block is served

`failed_block`: whatever a covered block holds, a guest that cannot pay for it ends where the guest's own steps end, or goes on in compiled code. A block of one unit leaves through the fault table, one that
only computes through the table of pure blocks, one the stepper has words for through a descriptor, and any other through its chain. Nothing is left for the compiler to check.
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdBroke (coldTakes go_takes)
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.X64ColdOoc (Inner)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

set_option maxHeartbeats 400000
set_option autoImplicit false

/-! ## Blocks that only compute -/

section
variable {ir : PackedIrProg}

/-- **What the test for a pure block says**: one slot and one unit each, and all but the last touch neither memory nor the pc. -/
theorem pure_ops (wf : TargetIrWf ir) {e : Nat} (he : e ≤ ir.numSlots) : ∀ (n pc : Nat), pc + n = e → isPureSingleSlotBlock.go ir e pc n = true →
    ∀ q, pc ≤ q → q < e → (ir.getSlot q).slotStride = 1 ∧ (ir.getSlot q).maxCu = 1 ∧ (q + 1 < e → Inner (ir.getSlot q))
  | 0, pc, hn, _ => fun q h1 h2 => by omega
  | n + 1, pc, hn, h => fun q h1 h2 => by
    unfold isPureSingleSlotBlock.go at h
    rw [ite_eq_right (by omega)] at h
    have hok := wf.operands pc (by omega)
    have hfit := wf.fits pc (by omega)
    dsimp only at h
    have key : ((ir.getSlot pc).slotStride = 1 ∧ (ir.getSlot pc).maxCu = 1 ∧ (pc + 1 < e → Inner (ir.getSlot pc))) ∧ (pc + 1 < e → isPureSingleSlotBlock.go ir e (pc + 1) n = true) := by
      generalize ir.getSlot pc = op at h hok hfit ⊢
      have last : (pc + 1 == e) = true → ¬ pc + 1 < e := fun h => by have := beq_iff_eq.mp h; omega
      cases op with
      | nop c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨⟨rfl, ?_, fun _ => h.1⟩, fun _ => h.2⟩
        have hc : c.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp h.1
        have h0 : c = 0 ∨ c = 1 := by
          rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with h | h
          · exact .inl (UInt8.toNat_inj.mp h)
          · exact .inr (UInt8.toNat_inj.mp h)
        rcases h0 with rfl | rfl <;> rfl
      | checkedWindow => cases hfit
      | frameBump => exact ⟨⟨rfl, rfl, fun _ => trivial⟩, fun _ => h⟩
      | endian => exact ⟨⟨rfl, rfl, fun _ => trivial⟩, fun _ => h⟩
      | fastFrameLoad => exact ⟨⟨rfl, rfl, fun _ => trivial⟩, fun _ => h⟩
      | alu64Imm op => cases op <;> first | (cases h; done) | exact ⟨⟨rfl, rfl, fun _ => by simp [Inner]⟩, fun _ => h⟩
      | alu64Reg op => cases op <;> first | (cases h; done) | exact ⟨⟨rfl, rfl, fun _ => by simp [Inner]⟩, fun _ => h⟩
      | alu32Imm op => cases op <;> first | (cases h; done) | (exfalso; revert hok; simp [IrOpView.operandOk, alu32OpOk]; done) | exact ⟨⟨rfl, rfl, fun _ => by simp [Inner]⟩, fun _ => h⟩
      | alu32Reg op => cases op <;> first | (cases h; done) | (exfalso; revert hok; simp [IrOpView.operandOk, alu32OpOk]; done) | exact ⟨⟨rfl, rfl, fun _ => by simp [Inner]⟩, fun _ => h⟩
      | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | exit => exact ⟨⟨rfl, rfl, fun hl => absurd hl (last h)⟩, fun hl => absurd hl (last h)⟩
      | _ => cases h
    by_cases hq : pc = q
    · subst hq; exact key.1
    · exact pure_ops wf he n (pc + 1) (by omega) (key.2 (by omega)) q (by omega) h2

theorem unit_sum {e : Nat} : ∀ (n s : Nat), s + n = e → (∀ q, s ≤ q → q < e → (ir.getSlot q).slotStride = 1 ∧ (ir.getSlot q).maxCu = 1) → blockCuSum ir s e = n
  | 0, s, he, _ => blockCuSum_of_ge ir (by omega)
  | n + 1, s, he, h => by
    obtain ⟨h1, h2⟩ := h s (Nat.le_refl _) (by omega)
    rw [blockCuSum_of_lt ir (by omega), h1, h2, unit_sum n (s + 1) (by omega) fun q a b => h q (by omega) b, Nat.add_comm]

theorem Covered.pure {plan : MachPlan} (C : Covered ir plan) {i : Nat} (hi : i < plan.blocks.size) (h : isPureSingleSlotBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true) :
    PureBlock ir plan i := by
  have hb := C.bounds hi
  have P := pure_ops C.wf hb.2 _ _ (by omega) h
  refine ⟨h, (C.cost hi).trans (unit_sum _ _ (by omega) fun q a b => ⟨(P q a b).1, (P q a b).2.1⟩), fun pc a b => (P pc a (by omega)).2.2 b, fun pc a b w dst off e => ?_⟩
  have f := C.wf.frames pc (by omega)
  rw [e] at f ⊢
  obtain ⟨-, f1, f2⟩ := f
  show FrameGuest.frameFits _ _ _ = true
  unfold FrameGuest.frameFits
  rw [decide_eq_true f1, decide_eq_true f2]; rfl

end

/-! ## The chain of a block -/

/-- The header's debit goes back. -/
def giveBackL (cost : Nat) : List L := .mv 13#5 (UInt64.ofNat cost) :: ws [addR 12#5 12#5 13#5]

theorem refund_code (b : CodeBuf) (cost : Nat) : emitRefundToBuf b cost = codeOf (giveBackL cost) b := rfl

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem refund_step {st : PackedIrState} {N i n : Nat} {T : UInt32 → Nat} {s : ArmState} (L : Live ir plan env base sp ra fb st N i s) (hN : N < 2 ^ 32) (C : LAt base (image ir plan) T n i (giveBackL N)) :
    Go s (Live ir plan env base sp ra fb st 0 (i + len (giveBackL N))) := by
  obtain ⟨c1, c2⟩ := C
  refine Go.trans ((On.start L.rel.1 L.at').mov (by decide) c1) fun u hu => ?_
  refine (hu.run _ c2 ⟨trivial, trivial⟩).mono fun u2 h2 => ?_
  have s1 : Same [12#5, 13#5] (here s).G h2.sy.G := by same
  have o : ∀ rn, rn ∉ ([12#5, 13#5] : List (BitVec 5)) → r (.GPR rn) u2 = r (.GPR rn) s := fun rn h => (h2.gpr rn).trans (s1 rn h)
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([12#5, 13#5] : List (BitVec 5)) := by decide
  have low : ∀ rn, rn ∉ slotRegs → rn ∉ ([12#5, 13#5] : List (BitVec 5)) := fun rn h e => h (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at e
    rcases e with rfl | rfl <;> decide)
  refine L.moved (On.at' (h2.cast (by simp only [giveBackL, ws_len, len, Arm64Cold.L.len, List.length_cons, List.length_nil]; omega))) h2.mem (fun rn a _ _ => o rn (low rn a)) ⟨h2.err, (h2.gpr _).trans ?_, fun k => (o _ (key k)).trans (L.rel.2.2 k)⟩ rfl rfl rfl rfl L.cold
  show (here s).G 12#5 + (UInt64.ofNat N).toBitVec = _
  rw [show (here s).G 12#5 = _ from L.rel.2.1, show (UInt64.ofNat N).toBitVec = BitVec.ofNat 64 N from rfl, BitVec.sub_add_cancel, BitVec.sub_zero]

/-- What the descriptor of a block writes when the stepper does not serve all of it. -/
theorem ooc_chained {isl : UInt32} {t : ColdSt} {x : UInt32 × ColdOocBlockDesc} (h1 : ¬ x.2.blockMaxCu.toNat ≤ 1) (h2 : isPureSingleSlotBlock ir x.2.startPc.toNat x.2.endPc.toNat = false)
    (h : ¬ (X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat = true ∧ coldTakes ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat = true)) :
    ∃ pool, PoolLe t.pool pool ∧ ∀ c, c = chainOoc ir (coldEnv ir plan isl) (fid plan 21) (pcToBlk ir plan x.2.endPc.toNat) (lastAt plan x.2.blockId.toNat).toUInt32 x.2.endPc.toNat
        (x.2.endPc.toNat - x.2.startPc.toNat + 1) x.2.startPc.toNat ⟨emitRefundToBuf t.buf x.2.blockMaxCu.toNat, pool, t.step, t.stepN⟩ →
      (oocNext ir plan isl t x).buf = c.buf ∧ (oocNext ir plan isl t x).step = c.table ∧ (oocNext ir plan isl t x).pool = c.pool := by
  unfold oocNext
  dsimp only
  rw [ite_eq_right h1, ite_eq_right (by rw [h2]; decide)]
  by_cases hr : X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat = true
  · have ht : (t.pool.appendRun ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat).2 = false :=
      (go_takes ir _ _ _ t.pool (ColdPool.init 0) _ 0).trans (Bool.eq_false_iff.mpr fun e => h ⟨hr, e⟩)
    rw [ite_eq_left hr, appendAt_eq]
    dsimp only
    rw [ht]
    exact ⟨_, poolLe_appendRun t.pool ir _ _ _, fun c e => by subst e; exact ⟨rfl, rfl, rfl⟩⟩
  · rw [ite_eq_right hr]
    exact ⟨_, .refl _, fun c e => by subst e; exact ⟨rfl, rfl, rfl⟩⟩

/-- **A block that is a chain.** -/
theorem chain_block (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h1 : 1 < plan.blocks[i]!.blockMaxCu.toNat)
    (h2 : isPureSingleSlotBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = false)
    (h : ¬ (X64ColdMacro.replays ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true ∧ coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true)) :
    BrokeTo (Seen (Failed env sp ra)) ir plan H base sp ra fb i := by
  intro st m Gu A hcu
  have F := X.cov.fits
  have R := X.cov.reloc
  obtain ⟨isl, t, k, s', run, L, O⟩ := to_ooc X A hcu
  obtain ⟨d1, d2, d3, d4⟩ := X.cov.desc hi
  have hbd := X.cov.bounds hi
  have hpc := A.pc
  have hB : i.toUInt32.toNat = i := Arm64Driver.small_id (by have := F.blocks; omega)
  have hsm : ∀ {b : CodeBuf}, CodeBufExtends b (fin ir plan).1 → b.bytes.size < 2 ^ 32 := fun h => Nat.lt_of_le_of_lt h.bytesPrefix.1 F.code
  obtain ⟨cs, G, o1, x1, -, -, ps, pl, -⟩ := O
  obtain ⟨pool, pg, e⟩ := ooc_chained (plan := plan) (isl := isl) (t := cs) (x := (t.offs.size.toUInt32, descOf plan i)) (by dsimp only; rw [d3]; omega) (by dsimp only; rw [d1, d2]; exact h2)
    (by dsimp only; rw [d1, d2, d3]; exact h)
  obtain ⟨e1, e2, e3⟩ := e _ rfl
  dsimp only at e1 e2 e3 x1 ps pl o1
  rw [e1] at x1
  rw [e2] at ps
  rw [e3] at pl
  rw [d1, d2, d3, d4, hB] at x1 ps pl
  have ch := chains_ooc ir (coldEnv ir plan isl) (fid plan 21) (pcToBlk ir plan plan.blocks[i]!.endPc.toNat) (lastAt plan i).toUInt32 plan.blocks[i]!.endPc.toNat
    (plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat + 1) plan.blocks[i]!.startPc.toNat ⟨emitRefundToBuf cs.buf plan.blocks[i]!.blockMaxCu.toNat, pool, cs.step, cs.stepN⟩
  have In : ChainIn ir plan false (chainOoc ir (coldEnv ir plan isl) (fid plan 21) (pcToBlk ir plan plan.blocks[i]!.endPc.toNat) (lastAt plan i).toUInt32 plan.blocks[i]!.endPc.toNat
    (plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat + 1) plan.blocks[i]!.startPc.toNat ⟨emitRefundToBuf cs.buf plan.blocks[i]!.blockMaxCu.toNat, pool, cs.step, cs.stepN⟩) := ⟨x1, ps, pl⟩
  have In0 := In.back ch (hsm In.code)
  have g0 : Grew cs.buf (emitRefundToBuf cs.buf plan.blocks[i]!.blockMaxCu.toNat) := inferInstance
  have x0 : CodeBufExtends (emitRefundToBuf cs.buf plan.blocks[i]!.blockMaxCu.toNat) (fin ir plan).1 := In0.code
  have Ok0 : ChainOk ⟨emitRefundToBuf cs.buf plan.blocks[i]!.blockMaxCu.toNat, pool, cs.step, cs.stepN⟩ :=
    ⟨g0.wf (hsm x0) G.wf, g0.al G.al, G.steps, by have := G.room; have := g0.le; dsimp only; omega, fun hz => pg.dict hz (G.dict (Nat.lt_of_le_of_lt pg.words.1 hz))⟩
  have hqz : cs.buf.bytes.size = 4 * oocWord ir plan t := word_of_offset G.al o1 (Nat.le_trans g0.le x0.bytesPrefix.1) F.code
  have C0 := placed_plain (base := base) R F.ids (is := giveBackL plan.blocks[i]!.blockMaxCu.toNat) rfl G.wf hqz (by rw [← refund_code]; exact x0)
  have go : OGo H m.2 s' (OocEnds ir plan env sys base sp ra fb plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat (lastAt plan i).toUInt32 m.2 st) := by
    refine OGo.trans (refund_step L plan.blocks[i]!.blockMaxCu.toNat_lt C0).lift fun u L0 => ?_
    refine ooc_chain X hbd.2 _ (by omega) Ok0 In Gu hpc (X.cov.strides hi) (fun q a b => X.cov.no_key hi a b) ?_
    have : oocWord ir plan t + len (giveBackL plan.blocks[i]!.blockMaxCu.toNat) = chainWord ⟨emitRefundToBuf cs.buf plan.blocks[i]!.blockMaxCu.toNat, pool, cs.step, cs.stepN⟩ := by
      have e : (codeOf (giveBackL plan.blocks[i]!.blockMaxCu.toNat) cs.buf).bytes.size = cs.buf.bytes.size + 4 * len (giveBackL plan.blocks[i]!.blockMaxCu.toNat) := emitL_size 0 _ (cs.buf, #[])
      show _ = (emitRefundToBuf cs.buf plan.blocks[i]!.blockMaxCu.toNat).bytes.size / 4
      rw [refund_code, e, hqz]; omega
    rw [← this]; exact L0
  obtain ⟨k2, u, r2, h⟩ := go
  have r0 := (stepN_oracle H m.2 run).trans r2
  rcases h with ⟨c, st1, p, G1, ⟨e, L1⟩ | ⟨str, lt, lv, ne, fund, L1⟩⟩ | ⟨code, vm, hd, ho⟩
  · exact .inr ⟨c, st1, _, u, p, G1, r0, .inl ⟨e, L1⟩⟩
  · have B := Arm64ProgramSim.Fits.pick X.cov.fits hi
    generalize hq : pickAt ir plan i = q at B
    obtain ⟨isl', t'⟩ := q
    have ht : (ir.getSlot st1.vm.pc).isBlockTerminator = true := by
      generalize ir.getSlot st1.vm.pc = op at lv ne
      cases op <;> first | rfl | (cases lv; done) | exact absurd rfl ne
    obtain ⟨si, v, Fr⟩ := last_front X hi B hq.symm str lt ht fund L1
    exact .inr ⟨c, st1, _, u, p, G1, r0, .inr ⟨isl', t', si, v, Fr⟩⟩
  · refine .inl ⟨code, vm, hd, k + k2, (u, m.2), ?_, r0, ho⟩
    rcases Nat.eq_zero_or_pos (k + k2) with h0 | h0
    · rw [h0] at r0
      cases r0
      exact absurd ho.2 (live_not_halted A.live)
    · exact h0

/-- **Every underfunded block of a covered program.** -/
theorem failed_block (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) : BrokeTo (Seen (Failed env sp ra)) ir plan H base sp ra fb i := by
  have wf := X.cov.wf
  have hbd := X.cov.bounds hi
  by_cases h1 : plan.blocks[i]!.blockMaxCu.toNat = 1
  · exact failed_unit X hi h1
  have h1' : 1 < plan.blocks[i]!.blockMaxCu.toNat := by
    have hc := X.cov.cost hi
    rw [blockCuSum_of_lt ir hbd.1] at hc
    obtain ⟨h0, e⟩ := X.cov.first hi
    have := (X.cov.meta hi h0 (.refl _) (X.cov.shape hi h0).lt).2.2
    rw [e] at this
    omega
  cases h2 : isPureSingleSlotBlock ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat with
  | true => exact failed_pure X hi (Covered.pure X.cov hi h2) h1'
  | false =>
    by_cases h : X64ColdMacro.replays ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat = true ∧ coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true
    · refine cold_block_ooc X hi h1' h2 (X64ColdMacro.replays_sound wf.toPackedIrWf wf.operands hbd.2 (X.cov.strides hi) (fun q a b => ?_) h.1) h.1 h.2
      have hk := X.cov.no_key hi a b
      cases ht : X64ColdMacro.inTurn (ir.getSlot q) with
      | true => exact .inl ht
      | false =>
        refine .inr (.inl ?_)
        generalize hs : ir.getSlot q = op at ht hk
        cases op with
        | macroOp k =>
          cases k <;> first
            | (cases ht; done)
            | (cases hk; done)
            | exact X64MacroTotal.pairAt_of_tails wf (by omega) hs (.inl rfl)
            | exact X64MacroTotal.pairAt_of_tails wf (by omega) hs (.inr rfl)
        | _ => cases ht
    · exact chain_block X hi h1' h2 h

end

#trjitt_verify_axioms Covered.pure
#trjitt_verify_axioms chain_block
#trjitt_verify_axioms failed_block

end Trjitt.Backend.Arm64Cold
