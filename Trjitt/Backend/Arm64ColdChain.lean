-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64KeyCold
import Trjitt.Backend.Arm64ColdSegment
import Trjitt.Backend.Arm64ColdMetered
import Trjitt.Backend.Arm64ColdShort

/-!
# A block the guest may not be able to pay for

`ooc_chain`: the host goes over the block's chain with the guest. It ends at the block behind, or in front of the last operation in compiled code, which the guest has paid for, or where a comparison of two keys sent the
guest. Or the guest runs out of
units or traps on the way, and the host reports that halt to the C caller.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (Sits Issued.streamed regOf regOf_num runToks ColdTok)
open Trjitt.Backend.X64ColdBroke (coldTakes takes_any)
open Trjitt.Backend.X64ColdSlice (RunOver run_of_success run_toks run_sum over_of_run Over Whole)
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

open Trjitt.Backend.X64ColdMacro (HaltsAt Alike)
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.PlanFlow

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem pooled_not_key {q : Nat} (h : isPooled ir q = true) : (ir.getSlot q).isKey = false := by
  simp only [isPooled, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.2

/-- The C caller sees a halt for want of units. -/
theorem ShortAt.failed (X : Setting ir plan H base fb) {st0 st : PackedIrState} {N i : Nat} {s0 s u : ArmState} (L : Live ir plan env base sp ra fb st0 N i s) (h : ShortAt ir plan env sys base fb st s u) :
    Go u fun u => ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u := by
  obtain ⟨vm, vm', hd, al, hv⟩ := h
  obtain ⟨n', u10, r4, ho⟩ := Leaving.halts X (.inl rfl) L.caller (Live.ground X L) hv
  exact ⟨n', u10, r4, _, vm', .now hd, Failed.alike ⟨by decide, ho⟩ al⟩

/-- **Where the host is behind the chain of block `i`**, which ends at `e`. -/
def OocEnds (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (sys : SyscallHandler) (base sp ra fb : BitVec 64) (a e : Nat) (last : UInt32) (g : HostSide) (st : PackedIrState) (u : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  (∃ c st1, GPath ir sys c st st1 ∧ Guest ir sys st1 g ∧ ((st1.vm.pc = e ∧ Live ir plan env base sp ra fb st1 0 (wordOf (fin ir plan).2 (pcToBlk ir plan e)) u) ∨
      (Strides ir a st1.vm.pc ∧ st1.vm.pc < e ∧ leavesBlock (ir.getSlot st1.vm.pc) = true ∧ ir.getSlot st1.vm.pc ≠ .empty ∧ ((ir.getSlot st1.vm.pc).maxCu : Int) ≤ st1.vm.cu.toInt ∧
        Live ir plan env base sp ra fb st1 (ir.getSlot st1.vm.pc).maxCu (wordOf (fin ir plan).2 last) u))) ∨
    (∃ c st1 c' st2, GPath ir sys c st st1 ∧ Took ir sys c' st1 st2 ∧ Guest ir sys st2 g ∧ Arrived ir plan env base sp ra fb st2 u) ∨
    ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u

theorem OocEnds.behind {a a' e c : Nat} {last : UInt32} {g : HostSide} {st st1 : PackedIrState} {u : ArmState} (p : GPath ir sys c st st1) (ha : Strides ir a a')
    (h : OocEnds ir plan env sys base sp ra fb a' e last g st1 u) : OocEnds ir plan env sys base sp ra fb a e last g st u := by
  rcases h with ⟨c', st2, p', G, h⟩ | ⟨c', st2, d, st3, p', h⟩ | ⟨code, vm, hd, h⟩
  · exact .inl ⟨_, st2, p.trans p', G, h.imp id fun ⟨x, y⟩ => ⟨ha.trans x, y⟩⟩
  · exact .inr (.inl ⟨_, st2, d, st3, p.trans p', h⟩)
  · exact .inr (.inr ⟨code, vm, fated_behind p hd, h⟩)

theorem ooc_chain (X : Setting ir plan H base fb) {isl last : UInt32} {a0 e : Nat} (he : e ≤ ir.numSlots) (B : Bounds ir a0 e) {g : HostSide} : ∀ (fuel : Nat) {pc : Nat} {t : ChainSt} {st : PackedIrState} {s : ArmState}, e - pc < fuel →
    ChainOk t → ChainIn ir plan false (chainOoc ir (coldEnv ir plan isl) (fid plan 21) (pcToBlk ir plan e) last e fuel pc t) → Guest ir sys st g → st.vm.pc = pc → Strides ir pc e → Strides ir a0 pc →
    (∀ q, Strides ir pc q → q < e → (ir.getSlot q).isKey = true → ∃ gs, KeyIn ir gs q) → Live ir plan env base sp ra fb st 0 (chainWord t) s →
    OGo H g s (fun u => OocEnds ir plan env sys base sp ra fb pc e last g st u)
  | 0, _, _, _, _, h, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, pc, t, st, s, hf, Ok, In, Gu, hpc, hst, hs0, keys, L => by
    have R := X.cov.reloc
    have F := X.cov.fits
    have hsm : ∀ {b : CodeBuf}, CodeBufExtends b (fin ir plan).1 → b.bytes.size < 2 ^ 32 := fun h => Nat.lt_of_le_of_lt h.bytesPrefix.1 F.code
    have hle := hst.le
    rw [chainOoc] at In
    dsimp only at In
    by_cases hlt : pc < e
    · rw [ite_eq_left hlt] at In
      have hn : st.vm.pc < ir.numSlots := by omega
      have pos := IrOpView.slotStride_pos (ir.getSlot pc)
      -- the look at the meter in front of an operation of its own
      have door : ∀ {b : CodeBuf}, Grew (emitDoorToBuf t.buf pc (fid plan 1)) b → CodeBufExtends b (fin ir plan).1 →
          Go s fun u => (¬ st.vm.cu ≤ 0 ∧ Live ir plan env base sp ra fb st 0 ((emitDoorToBuf t.buf pc (fid plan 1)).bytes.size / 4) u) ∨ ShortAt ir plan env sys base fb st s u := fun {b} gb hb => by
        have ext := (gb.ext (hsm hb)).trans hb
        have C := placed_plain (base := base) R F.ids (is := doorL pc (fid plan 1)) rfl Ok.wf Ok.word (by rw [← door_code]; exact ext)
        rw [← hpc] at C ⊢
        refine (door_step X L C).mono fun u h => h.imp (fun ⟨a, b⟩ => ⟨a, ?_⟩) fun ⟨a, b⟩ => ⟨_, _, a, .refl _ _, b⟩
        have : (emitDoorToBuf t.buf st.vm.pc (fid plan 1)).bytes.size = t.buf.bytes.size + 4 * len (doorL st.vm.pc (fid plan 1)) := by
          rw [door_code]; exact emitL_size 0 _ (t.buf, #[])
        rw [this, Ok.word, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]; exact b
      have g0 : Grew t.buf (emitDoorToBuf t.buf pc (fid plan 1)) := inferInstance
      have a0 : (emitDoorToBuf t.buf pc (fid plan 1)).bytes.size = 4 * ((emitDoorToBuf t.buf pc (fid plan 1)).bytes.size / 4) := by have := g0.al Ok.al; omega
      by_cases hky : (ir.getSlot pc).isKey = true
      · -- a comparison of two keys, which ends the block
        obtain ⟨gs, K⟩ := keys pc (.refl _) hlt hky
        rw [ite_eq_left hky] at In
        have ext : CodeBufExtends (emitKeyToBuf (emitDoorToBuf t.buf pc (fid plan 1)) ir (coldEnv ir plan isl) pc) (fin ir plan).1 := In.code
        have g1 : Grew (emitDoorToBuf t.buf pc (fid plan 1)) (emitKeyToBuf (emitDoorToBuf t.buf pc (fid plan 1)) ir (coldEnv ir plan isl) pc) := inferInstance
        have w0 := g0.wf (hsm ((g1.ext (hsm ext)).trans ext)) Ok.wf
        refine OGo.trans (door g1 ext).lift fun u h => ?_
        rcases h with ⟨hcu, L1⟩ | h
        · subst hpc
          refine (key_slot_cold X K Gu.cacheless B hs0 hlt L1 hcu w0 a0 ext).mono fun u2 h2 => ?_
          rcases h2 with ⟨c, st1, took, hmem, h⟩ | h
          · have hns : ∀ h, ir.getSlot st.vm.pc ≠ .callSyscall h := fun h e => by rw [e] at hky; cases hky
            exact .inr (.inl ⟨0, st, c, st1, .refl _, took, Gu.step hcu hn L.cold hns (lay_of_eq hmem) took, h⟩)
          · exact .inr (.inr h)
        · exact ((ShortAt.failed (s0 := s) X L h).mono fun _ h => .inr (.inr h)).lift
      have hky : (ir.getSlot pc).isKey = false := Bool.eq_false_iff.mpr hky
      rw [ite_eq_right (by rw [hky]; decide)] at In
      by_cases hl : leavesBlock (ir.getSlot pc) = true
      · -- the last operation: pay, and go to its code
        rw [ite_eq_left hl] at In
        have ext : CodeBufExtends (emitLastToBuf (emitDoorToBuf t.buf pc (fid plan 1)) (ir.getSlot pc) pc (fid plan 1) (fid plan 5) last) (fin ir plan).1 := In.code
        have g1 : Grew (emitDoorToBuf t.buf pc (fid plan 1)) (emitLastToBuf (emitDoorToBuf t.buf pc (fid plan 1)) (ir.getSlot pc) pc (fid plan 1) (fid plan 5) last) := inferInstance
        have w0 := g0.wf (hsm ((g1.ext (hsm ext)).trans ext)) Ok.wf
        refine OGo.trans (door g1 ext).lift fun u h => ?_
        rcases h with ⟨hcu, L1⟩ | h
        · generalize emitDoorToBuf t.buf pc (fid plan 1) = b0 at ext w0 a0 L1
          by_cases he : ir.getSlot pc = .empty
          · rw [he, last_empty] at ext
            have C := placed_plain (base := base) R F.ids (is := emptyL pc (fid plan 5)) rfl w0 a0 ext
            rw [← hpc] at C he
            obtain ⟨vm, hd, go⟩ := empty_step (sys := sys) X L1 C he hcu hn
            refine (Go.trans go fun u2 h2 => (Setting.leave X (Fits.exits F).2.2.2.1 L1.caller (Live.ground X L1) (k := 5) h2).mono fun u3 h3 => .inr (.inr ⟨_, vm, .now hd, by decide, h3⟩)).lift
          rw [last_paid he] at ext
          obtain ⟨c1, c2, short⟩ := leaves_short (ir := ir) (sys := sys) X.cov.wf.operands (st := st) (by rw [hpc]; exact hl) hcu hn L.cold
          have C := placed_plain (base := base) R F.ids (is := paidL (ir.getSlot pc).maxCu pc (fid plan 1) ++ [bTo last]) (plain_append (plain_paid _ _ _) rfl) w0 a0 ext
          obtain ⟨C1, C2⟩ := lat_append.mp C
          rw [← hpc] at C1 C2 he ⊢
          refine OGo.trans (paid_step X L1 C1 (short_len _ (by omega) _) hcu c1 (by omega) short).lift fun u2 h2 => ?_
          rcases h2 with ⟨hfund, L2⟩ | h
          · exact ((live_b L2 C2).mono fun u3 L3 => .inl ⟨0, st, .refl _, Gu, .inr ⟨.refl _, by omega, by rw [hpc]; exact hl, he, hfund, L3⟩⟩).lift
          · exact ((ShortAt.failed (s0 := s) X L1 h).mono fun _ h => .inr (.inr h)).lift
        · exact ((ShortAt.failed (s0 := s) X L h).mono fun _ h => .inr (.inr h)).lift
      · have hl : leavesBlock (ir.getSlot pc) = false := Bool.eq_false_iff.mpr hl
        rw [ite_eq_right (by rw [hl]; decide)] at In
        obtain ⟨p1, p2, p3, p4, p5⟩ := pooledRun_spec (ir := ir) (stop := e) (e - pc) 0 (Nat.le_refl _) hst
        generalize pooledRun ir e (e - pc) pc 0 = r at *
        obtain ⟨m, n⟩ := r
        dsimp only at p1 p2 p3 p4 p5 In
        have hm := p2.le
        by_cases hr : pc < m
        · -- a run on the stepper
          rw [ite_eq_left hr] at In
          have ch := chains_run ir (fid plan 21) t pc m 0
          have cr := chains_ooc ir (coldEnv ir plan isl) (fid plan 21) (pcToBlk ir plan e) last e fuel m (chainRun ir (fid plan 21) t pc m 0)
          have In1 := In.back cr (hsm In.code)
          have Ok1 := Ok.next ch (hsm In1.code)
          refine OGo.trans (chain_run X (owed := false) (N := 0) (M := 0) Ok In1 Gu hpc hr (by omega) p1 (fun q a b => ⟨p3 q a b, pooled_not_key (p3 q a b)⟩) (by decide) ⟨rfl, rfl⟩ L) fun u h => ?_
          rcases h with ⟨c, st1, p, G1, hpc1, -, -, L1⟩ | h
          · exact (ooc_chain X he B fuel (by omega) Ok1 In G1 hpc1 p2 (hs0.trans p1) (fun q a b => keys q (p1.trans a) b) L1).mono fun _ h => h.behind p p1
          · exact ⟨0, u, .zero _, .inr (.inr h)⟩
        · -- an operation of its own
          obtain rfl : m = pc := by have := p1.le; omega
          rw [ite_eq_right hr] at In
          have hu := p5 rfl hlt
          have st1 : Strides ir (m + (ir.getSlot m).slotStride) e := by
            cases hst with
            | refl => omega
            | step h => exact h
          have g1 : Grew (emitDoorToBuf t.buf m (fid plan 1)) (emitMeteredToBuf (emitDoorToBuf t.buf m (fid plan 1)) ir (coldEnv ir plan isl) m (ir.getSlot m)) := inferInstance
          have ch : Chains t { t with buf := emitMeteredToBuf (emitDoorToBuf t.buf m (fid plan 1)) ir (coldEnv ir plan isl) m (ir.getSlot m) } := .code t (g0.trans g1)
          have cr := chains_ooc ir (coldEnv ir plan isl) (fid plan 21) (pcToBlk ir plan e) last e fuel (m + (ir.getSlot m).slotStride)
            { t with buf := emitMeteredToBuf (emitDoorToBuf t.buf m (fid plan 1)) ir (coldEnv ir plan isl) m (ir.getSlot m) }
          have In1 := In.back cr (hsm In.code)
          have Ok1 := Ok.next ch (hsm In1.code)
          have ext : CodeBufExtends (emitMeteredToBuf (emitDoorToBuf t.buf m (fid plan 1)) ir (coldEnv ir plan isl) m (ir.getSlot m)) (fin ir plan).1 := In1.code
          have w0 := g0.wf (hsm ((g1.ext (hsm ext)).trans ext)) Ok.wf
          refine OGo.trans (door g1 ext).lift fun u h => ?_
          rcases h with ⟨hcu, L1⟩ | h
          · refine OGo.trans (metered_step (isl := isl) X L1 hcu hn (by rw [hpc]; exact hky) (by rw [hpc]; exact hl) (by rw [hpc]; exact hu) w0 a0 (by rw [hpc]; exact ext)).lift fun u2 h2 => ?_
            rcases h2 with ⟨c, next, took, hp', hmem, L2⟩ | h
            · have G2 := Gu.step hcu hn L.cold (fun h e => by rw [hpc] at e; rw [e] at hl; cases hl) (lay_of_eq hmem) took
              rw [hpc] at hp' L2
              refine (ooc_chain X he B fuel (by omega) Ok1 In G2 hp' st1 (hs0.trans (.step (.refl _))) (fun q a b => keys q (.step a) b) L2).mono fun _ h => ?_
              exact h.behind (.step took (.refl _)) (.step (.refl _))
            · exact ((ShortAt.failed (s0 := s) X L1 h).mono fun _ h => .inr (.inr h)).lift
          · exact ((ShortAt.failed (s0 := s) X L h).mono fun _ h => .inr (.inr h)).lift
    · -- on to the block behind
      rw [ite_eq_right hlt] at In
      have ext : CodeBufExtends (emitBToTarget t.buf (pcToBlk ir plan e)) (fin ir plan).1 := In.code
      have C := placed_plain (base := base) R F.ids (is := [bTo (pcToBlk ir plan e)]) rfl Ok.wf Ok.word ext
      exact ((live_b L C).mono fun u L1 => .inl ⟨0, st, .refl _, Gu, .inl ⟨by omega, L1⟩⟩).lift

end

#trjitt_verify_axioms ooc_chain

end Trjitt.Backend.Arm64Cold
