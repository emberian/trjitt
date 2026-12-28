-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64PairSlot
import Trjitt.Backend.Arm64PayNext

/-!
# From a slice into the next block, behind that block's checks

A block whose checks cover those of the next one ends in a conditional branch, which the driver emits a second time behind the checked loads (`sliceEdge`). `edge_step`: from
there one guest step, the branch, leads to the block of a taken branch, or into the next block: in front of its first slot with the windows held and the block paid for, or
at its label if the units do not suffice.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64Driver Trjitt.Backend.PlanFlow
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.Arm64Walk (pay_host payMask)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xCu sbpfGpr)
open Trjitt.Backend.WindowEdges (covers coversSlice preservesBase cleanLoads)

set_option autoImplicit false

/-! ## Windows of the two blocks -/

section Windows
variable {ver : Version} {env : HostEnv} {st : PackedIrState} {s : ArmState}

/-- A window serves a shorter one that starts where it does. -/
theorem winHeld_covers {L : X64HostOracle.HostLayout} {a b : WindowGuardPlan} (h : WinHeld L st s a) (c : covers a b = true) : WinHeld L st s b := by
  unfold covers at c
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
  have c5 := UInt32.le_iff_toNat_le.mp c5
  unfold WinHeld at h ⊢
  rw [← c1, ← c2, ← c3, ← c4]
  refine ⟨by have := h.1; omega, ?_⟩
  cases h.2 with
  | flat rid lo hi hwr hp => exact .flat rid lo (by omega) hwr hp
  | ext i hi lo hb hwr hp => exact .ext i hi lo (by omega) hwr hp

theorem held_covers {j k : SliceKind} (h : Held ver env (guardsOf k) st s) (c : coversSlice k j = true) : Held ver env (guardsOf j) st s := by
  have one : ∀ {a b : WindowGuardPlan}, a ∈ guardsOf k → covers a b = true → ∃ L, GuestMapped ver env L st.vm.mem s ∧ WinHeld L st s b := fun ha hc => by
    obtain ⟨L, h1, h2⟩ := h _ ha
    exact ⟨L, h1, winHeld_covers h2 hc⟩
  cases k <;> cases j <;> simp only [coversSlice, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true] at c
  · intro g hg
    rw [List.mem_singleton.mp hg]
    exact one List.mem_cons_self c
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rcases c with c | c
      · exact one List.mem_cons_self c.1
      · exact one (List.mem_cons_of_mem _ List.mem_cons_self) c.2
    · rw [List.mem_singleton.mp hg]
      rcases c with c | c
      · exact one (List.mem_cons_of_mem _ List.mem_cons_self) c.2
      · exact one List.mem_cons_self c.1

end Windows

section Edge
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem regBit_apart {a b : Reg} (h : a ≠ b) (ha : a.toNat < 11) (hb : b.toNat < 11) : IrOpView.regBit a &&& IrOpView.regBit b = 0 := by
  have key : ∀ x y : Fin 11, x ≠ y → IrOpView.regBit (UInt8.ofNat x.val) &&& IrOpView.regBit (UInt8.ofNat y.val) = 0 := by decide
  have := key ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩ (fun e => h (UInt8.toNat_inj.mp (Fin.mk.inj e)))
  simpa using this

/-- **The loads of a slice that hands its windows on** leave the windows' base registers alone, the last one too. -/
theorem clean_base {k : SliceKind} {g : WindowGuardPlan} (hg : g ∈ guardsOf k) (hb : g.baseReg.toNat < 11) : ∀ (n pc : Nat), cleanLoads ir k pc n = true →
    ∀ q, pc ≤ q → q < pc + n → (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0 ∧ (ir.getSlot q).slotStride = 1
  | 0, _, _, _, _, _ => by omega
  | n + 1, pc, h, q, h1, h2 => by
    unfold cleanLoads at h
    split at h
    · rename_i ws w dst b o d hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨a1, a2⟩, a3⟩ := h
      by_cases e : q = pc
      · subst e
        rw [hs]
        refine ⟨regBit_apart ?_ (by omega) hb, rfl⟩
        cases k <;> simp only [guardsOf, List.not_mem_nil, List.mem_cons, or_false] at hg <;> simp only [preservesBase, Bool.and_eq_true, bne_iff_ne, ne_eq] at a2
        · rw [hg]; exact a2
        · rcases hg with rfl | rfl
          · exact a2.1
          · exact a2.2
      · exact clean_base hg hb n (pc + 1) a3 q (by omega) (by omega)
    · cases h

/-- What the plan says of a slice that hands its windows on. -/
structure Shared (ir : PackedIrProg) (plan : MachPlan) (isl : UInt32) (i : Nat) : Prop where
  next   : i + 1 < plan.blocks.size
  /-- The slice ends in front of the block's branch, and that ends the block. -/
  stop   : stopAt ir plan i 0 + 1 = plan.blocks[i]!.endPc.toNat
  branch : WindowEdges.isConditional (ir.getSlot (stopAt ir plan i 0)) = true
  start  : plan.blocks[i + 1]!.startPc.toNat = plan.blocks[i]!.endPc.toNat
  covers : coversSlice (sliceAt ir plan i 0).kind (sliceAt ir plan (i + 1) 0).kind = true
  base   : ∀ g ∈ checks ir plan i 0, g.baseReg.toNat < 11 → ∀ q, startAt ir plan i 0 ≤ q → q < stopAt ir plan i 0 → (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0

theorem shared_of {isl : UInt32} {i k : Nat} (hi : i < plan.blocks.size) (h : shares ir plan isl i k = true) : k = 0 ∧ Shared ir plan isl i := by
  obtain ⟨h0, h1, -, E⟩ := shares_spec ir plan hi h
  have e : (sliceAt ir plan i 0).endPc = plan.blocks[i]!.slices[1]!.startPc := E.meets
  refine ⟨h0, h1, ?_, ?_, congrArg UInt32.toNat E.next.symm, E.asks, fun g hg hb q h1 h2 => ?_⟩
  · unfold stopAt; rw [e, E.one, E.ends]
  · unfold stopAt; rw [e]; exact E.branch
  · have e2 : startAt ir plan i 0 ≤ q := h1
    have e3 : q < stopAt ir plan i 0 := h2
    refine (clean_base hg hb _ _ E.loads q h1 ?_).1
    have a1 : plan.blocks[i]!.slices[0]!.startPc.toNat = startAt ir plan i 0 := rfl
    have a2 : plan.blocks[i]!.slices[0]!.endPc.toNat = stopAt ir plan i 0 := rfl
    rw [a1, a2]; omega

/-- **In front of the way into the next block**: the host is behind the slots of the first slice, with its windows held. -/
structure AtEdge (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (isl : Arm64Island) (i : Nat) (t : HotSt) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  lt    : i < plan.blocks.size
  block : BlockAt ir plan isl i t
  pick  : (isl, t) = pickAt ir plan i
  share : shares ir plan isl.islandId i 0 = true
  pc    : st.vm.pc = stopAt ir plan i 0
  live  : Live ir plan env base sp ra fb st (left ir plan i (stopAt ir plan i 0)) (word (sliceOut ir plan isl.islandId i t 0)) s
  fund  : (left ir plan i (stopAt ir plan i 0) : Int) ≤ st.vm.cu.toInt
  held  : Held ir.version env (checks ir plan i 0) st s

/-- Where the host may be behind the branch. -/
inductive EdgeRes (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (i : Nat) (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  /-- At the label of the block a taken branch goes to. -/
  | jump (ends : (ir.getSlot (stopAt ir plan i 0)).isBlockTerminator = true) (lands : st.vm.pc ∈ Reach.starts ir (stopAt ir plan i 0) (ir.getSlot (stopAt ir plan i 0))) (inside : st.vm.pc < ir.numSlots)
      (live : Live ir plan env base sp ra fb st 0 (wordOf (fin ir plan).2 (pcToBlk ir plan st.vm.pc)) s)
  /-- At the label of the next block: it cannot be paid for. -/
  | label (lt : i + 1 < plan.blocks.size) (pc : st.vm.pc = plan.blocks[i + 1]!.startPc.toNat) (live : Live ir plan env base sp ra fb st 0 (wordOf (fin ir plan).2 (i + 1).toUInt32) s)
  /-- In the next block, behind its checks. -/
  | front (isl : Arm64Island) (t : HotSt) (u : SlotSt) (h : Front ir plan env base sp ra fb isl (i + 1) t 0 u st s)

/-! ## The head of a slice -/

theorem guards_pc (d : UInt32) : ∀ (l : List WindowGuardPlan) (t : SlotSt), (l.foldl (guardNext d) t).pc = t.pc ∧ (l.foldl (guardNext d) t).cu = t.cu
  | [], _ => ⟨rfl, rfl⟩
  | g :: l, t => by have h := guards_pc d l (guardNext d t g); exact ⟨h.1, h.2⟩

theorem head_pc (i k : Nat) (t : SlotSt) : (sliceHead ir plan i k t).pc = startAt ir plan i k ∧ (sliceHead ir plan i k t).cu = (sliceAt ir plan i k).cuConsumedBefore.toNat := by
  unfold sliceHead
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · exact guards_pc _ _ _

theorem head_grew (i k : Nat) (t : SlotSt) : Grew t.buf (sliceHead ir plan i k t).buf := (keeps_sliceHead ir plan 0 i k t).buf

/-- No checks, no words. -/
theorem head_plain {i k : Nat} (t : SlotSt) (h : checks ir plan i k = []) : (sliceHead ir plan i k t).buf = t.buf := by
  unfold sliceHead
  dsimp only
  rw [show guardsOf (sliceAt ir plan i k).kind = [] from h]
  rfl

/-- **The first slot of slice `k`.** -/
theorem inBlock_head (C : Covered ir plan) {isl : Arm64Island} {i k : Nat} {t : HotSt} (hi : i < plan.blocks.size) (B : BlockAt ir plan isl i t) (hp : (isl, t) = pickAt ir plan i)
    (hk : k < plan.blocks[i]!.slices.size) : InBlock ir plan isl i t k (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)) := by
  have S := C.shape hi hk
  obtain ⟨e1, e2⟩ := head_pc (ir := ir) (plan := plan) i k (sliceIn ir plan isl.islandId i t k)
  have run : SlotRun ir plan isl.islandId i (stopAt ir plan i k) (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)) (sliceOut ir plan isl.islandId i t k) :=
    slotRun_loop isl.islandId i _ _ 0 _ (by rw [e1]; have := S.lt; show stopAt ir plan i k ≤ startAt ir plan i k + (stopAt ir plan i k - startAt ir plan i k - 0); omega)
  have g0 : Grew t.buf (blockHead plan i t).buf := by unfold blockHead; infer_instance
  have g := (g0.trans (grew_in (ir := ir) isl.islandId i t k)).trans (head_grew (ir := ir) (plan := plan) i k _)
  have small := Nat.lt_of_le_of_lt (Nat.le_trans ((run.keeps 0).buf.trans (grew_tail isl t hk)).le B.ext.bytesPrefix.1) C.fits.code
  exact ⟨hi, B, hp, hk, S, run, g.wf small B.wf, g.al B.al, by rw [e1]; exact S.lead, by rw [e1]; exact Nat.le_refl _, by rw [e1, e2]; exact S.cu⟩

/-! ## The step -/

/-- What a conditional branch is to the driver and the meter. -/
theorem jcc_meta {op : IrOpView} (h : WindowEdges.isConditional op = true) : branchSlot op = true ∧ op.maxCu = 1 ∧ op.slotSpan = 1 ∧ op.slotStride = 1 ∧ ∀ q, op ≠ .callSyscall q := by
  cases op <;> simp only [WindowEdges.isConditional, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl, rfl, rfl, fun _ h => by cases h⟩

/-- A conditional branch writes no register. -/
theorem branch_regs {c : Nat} {st st' : PackedIrState} (hb : WindowEdges.isConditional (ir.getSlot st.vm.pc) = true) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (took : Took ir sys c st st') : st'.vm.regs = st.vm.regs := by
  have h : stepOpView ir sys (ir.getSlot st.vm.pc) st false = .cont st' ∨ ∃ d sh, stepOpView ir sys (ir.getSlot st.vm.pc) st false = .contSpan d st' sh := by
    have eq : ({ st with coldMidBlock := false } : PackedIrState) = st := by rw [← hcold]
    have e := stepPackedIr_hot (sys := sys) hcu hpc hcold rfl
    rw [eq] at e
    rw [← e]
    exact took.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩
  generalize ir.getSlot st.vm.pc = op at *
  cases op <;> simp only [WindowEdges.isConditional, Bool.false_eq_true] at hb <;> rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;> (repeat' split at h) <;> cases h <;> rfl

/-- **Behind the checks of a block that is paid for**, with its windows held, the host is in front of the block's first slot. -/
theorem enter_first (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) {st : PackedIrState} {s : ArmState}
    (L : Live ir plan env base sp ra fb st plan.blocks[i]!.blockMaxCu.toNat (wordOf (fin ir plan).2 (bodyAt plan i).toUInt32) s)
    (hpc : st.vm.pc = plan.blocks[i]!.startPc.toNat) (hf : (plan.blocks[i]!.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt) (Hd : Held ir.version env (checks ir plan i 0) st s) :
    ∃ isl t u, Front ir plan env base sp ra fb isl i t 0 u st s := by
  have F := X.cov.fits
  have hB := F.base
  have B := Arm64ProgramSim.Fits.pick F hi
  generalize hp : pickAt ir plan i = p at B
  obtain ⟨isl, t⟩ := p
  dsimp only at B
  obtain ⟨h0, h01⟩ := X.cov.first hi
  have I := inBlock_head X.cov hi B hp.symm h0
  obtain ⟨e1, -⟩ := head_pc (ir := ir) (plan := plan) i 0 (sliceIn ir plan isl.islandId i t 0)
  have hcost : left ir plan i (startAt ir plan i 0) = plan.blocks[i]!.blockMaxCu.toNat := by rw [h01]; exact (X.cov.cost hi).symm
  have hw : wordOf (fin ir plan).2 (bodyAt plan i).toUInt32 = word (sliceHead ir plan i 0 (sliceIn ir plan isl.islandId i t 0)) := by
    have hb := B.body h0
    have hs : (sliceHead ir plan i 0 (sliceIn ir plan isl.islandId i t 0)).buf.bytes.size < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans ((I.run.keeps 0).buf.trans (grew_tail isl t h0)).le B.ext.bytesPrefix.1) F.code
    have hs' : (sliceHead ir plan i 0 (blockHead plan i t)).buf.bytes.size < 2 ^ 32 := hs
    unfold wordOf word
    rw [small_id (by unfold bodyAt; omega), hb, small_id hs']
    rfl
  exact ⟨isl, t, _, I, by rw [e1]; exact (X.cov.shape hi h0).lt, by rw [e1, hcost, ← hw]; exact L, by rw [e1, h01]; exact hpc, by rw [e1, hcost]; exact hf, Hd⟩

/-- **From a slice into the next block.** -/
theorem edge_step (X : Setting ir plan H base fb) {isl : Arm64Island} {i : Nat} {t : HotSt} {st : PackedIrState} {s : ArmState} (E : AtEdge ir plan env base sp ra fb isl i t st s) :
    ∃ st' k s', Took ir sys (ir.getSlot (stopAt ir plan i 0)).maxCu st st' ∧ StepN arm64HostMachine k s s' ∧ ExtMemLayoutEq st.vm.mem st'.vm.mem ∧ EdgeRes ir plan env base sp ra fb i st' s' := by
  obtain ⟨-, Sh⟩ := shared_of E.lt E.share
  have F := X.cov.fits
  have R := X.cov.reloc
  have hB := F.base
  have hbd := X.cov.bounds E.lt
  have hn := Sh.next
  obtain ⟨hop, one1, one2, one3, -⟩ := jcc_meta Sh.branch
  have one := And.intro one1 (And.intro one2 one3)
  clear one1 one2 one3
  have hstop := Sh.stop
  have hleft : left ir plan i (stopAt ir plan i 0) = 1 := by
    have h1 := blockCuSum_of_lt ir (cur := stopAt ir plan i 0) (endPc := plan.blocks[i]!.endPc.toNat) (by omega)
    have h2 := blockCuSum_of_ge ir (cur := stopAt ir plan i 0 + 1) (endPc := plan.blocks[i]!.endPc.toNat) (by omega)
    rw [one.1, one.2.2, h2] at h1
    exact h1
  -- the code
  have hk := (X.cov.first E.lt).1
  let b := (sliceOut ir plan isl.islandId i t 0).buf
  let e := coldEnv ir plan isl.islandId
  have g0 : Grew t.buf b := by
    have g : Grew t.buf (blockHead plan i t).buf := by unfold blockHead; infer_instance
    exact (g.trans (grew_in (ir := ir) isl.islandId i t 0)).trans (keeps_sliceSlots ir plan 0 isl.islandId i 0 (sliceIn ir plan isl.islandId i t 0)).buf
  have eb : (sliceIn ir plan isl.islandId i t 1).buf = emitSharedEdgeToBuf b e (stopAt ir plan i 0) (ir.getSlot (stopAt ir plan i 0)) plan.blocks[i + 1]!.blockMaxCu (i + 1).toUInt32 (bodyAt plan (i + 1)).toUInt32 := by
    rw [sliceIn_buf]; unfold sliceEdge; rw [ite_eq_left E.share]
  have ext0 : CodeBufExtends (emitSharedEdgeToBuf b e (stopAt ir plan i 0) (ir.getSlot (stopAt ir plan i 0)) plan.blocks[i + 1]!.blockMaxCu (i + 1).toUInt32 (bodyAt plan (i + 1)).toUInt32) (fin ir plan).1 := by
    rw [← eb]
    have g : Grew (sliceIn ir plan isl.islandId i t 1).buf (blockNext ir plan isl.islandId isl.endBlk i t).buf := by
      refine (slice_rest (ir := ir) (plan := plan) isl.islandId i t (k := 1) hk 0 (fun h => absurd h (by decide))).1.buf.trans ?_
      show Grew _ (islandJump _ _ _ _ _)
      unfold islandJump; infer_instance
    exact (g.ext (Nat.lt_of_le_of_lt E.block.ext.bytesPrefix.1 F.code)).trans E.block.ext
  have le0 := ext0.bytesPrefix.1
  have hc := F.code
  have pay_grew : ∀ b0 : CodeBuf, Grew b0 (emitPayToBuf b0 plan.blocks[i + 1]!.blockMaxCu (i + 1).toUInt32 (bodyAt plan (i + 1)).toUInt32) := fun b0 => by
    unfold emitPayToBuf
    dsimp only
    split <;> dsimp only <;> infer_instance
  have ext1 : CodeBufExtends (emitOpToBuf b e (stopAt ir plan i 0) (ir.getSlot (stopAt ir plan i 0))) (fin ir plan).1 := ((pay_grew _).ext (Nat.lt_of_le_of_lt le0 hc)).trans ext0
  have le1 := ext1.bytesPrefix.1
  have gop : Grew b (emitOpToBuf b e (stopAt ir plan i 0) (ir.getSlot (stopAt ir plan i 0))) := inferInstance
  have small : b.bytes.size < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans gop.le le1) hc
  have wfb := g0.wf small E.block.wf
  have hz : b.bytes.size = 4 * word (sliceOut ir plan isl.islandId i t 0) := by
    have := g0.al E.block.al
    show b.bytes.size = 4 * (b.bytes.size / 4)
    omega
  have L := branch_link (env := e) R hop hz ext1
  -- the branch
  have hpc := E.pc
  have fund := E.fund
  rw [hleft] at fund
  have live := E.live
  rw [hleft] at live
  have hnum : st.vm.pc < ir.numSlots := by omega
  rw [← hpc] at hop L ext1 one
  have rel : Boundary s st (0 + (ir.getSlot st.vm.pc).maxCu) := by rw [one.1]; exact live.rel
  obtain ⟨taken, st', t', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sim_branch (sys := sys) base X.cov.wf.operands (vers X).1 hop live.size
    (by rw [one.1]; exact fund) hnum live.cold rel wfb hz L ext1 live.at'
  have lands := branch_lands hop (X.cov.wf.operands _ hnum)
  have lay := lay_of_eq h9.2.1
  rw [hpc] at h1
  have Lq := fun j (ha : AtWord base (image ir plan) j t') => live.quiet h9 h7 ha h4 h5
  cases taken with
  | true =>
    refine ⟨st', k, t', h1, h6, lay, .jump (by rw [← hpc]; exact lands.1) (by rw [← hpc, h2]; exact lands.2.1) (by rw [h2]; exact lands.2.2) ?_⟩
    refine Lq _ ?_
    rw [h2]; exact h8
  | false =>
    have pc' : st'.vm.pc = plan.blocks[i + 1]!.startPc.toNat := by
      rw [h2, Sh.start, ← hstop]
      show st.vm.pc + (ir.getSlot st.vm.pc).slotSpan = _
      rw [one.2.1, hpc]
    have hz1 : (emitOpToBuf b e (stopAt ir plan i 0) (ir.getSlot (stopAt ir plan i 0))).bytes.size = 4 * (word (sliceOut ir plan isl.islandId i t 0) + measureOpWords e st.vm.pc (ir.getSlot st.vm.pc)) := by
      rw [emitOpToBuf_size, hz, hpc]; omega
    have h8 : AtWord base (image ir plan) (word (sliceOut ir plan isl.islandId i t 0) + measureOpWords e st.vm.pc (ir.getSlot st.vm.pc)) t' := h8
    obtain ⟨k2, u, run2, f2, res⟩ := pay_host R (cost := plan.blocks[i + 1]!.blockMaxCu) (child := (i + 1).toUInt32) (body := (bodyAt plan (i + 1)).toUInt32)
      ⟨h7.1, gop.wf (Nat.lt_of_le_of_lt le1 hc) wfb, hz1, h8⟩ ext0
    have L1 := Lq _ h8
    have hx : r (.GPR xCu) t' = st'.vm.cu.toBitVec := by rw [h7.2.1]; simp
    have hx' : (r (.GPR xCu) t').toInt = st'.vm.cu.toInt := by rw [hx]; rfl
    have key : ∀ q : Fin 11, ((payMask &&& regBit (sbpfGpr q.val).toNat) == 0) = true := by decide
    have hq : Quiet st' t' st' u := ⟨quietFrame f2 (by unfold Scratch; decide) rfl, rfl, rfl, rfl⟩
    rw [hx'] at res
    by_cases hu : st'.vm.cu.toInt < plan.blocks[i + 1]!.blockMaxCu.toNat
    · simp only [hu, ite_true] at res
      exact ⟨st', _, u, h1, h6.trans run2, lay, .label hn pc' (L1.quiet hq ⟨f2.err, res.2.trans h7.2.1, fun q => (f2.gpr _ (key q)).trans (h7.2.2 q)⟩ res.1 rfl L1.cold)⟩
    · simp only [hu, ite_false] at res
      have hg : ∀ g ∈ checks ir plan i 0, st'.vm.getReg g.baseReg = st.vm.getReg g.baseReg := fun g _ => by
        have := branch_regs (by rw [hpc]; exact Sh.branch) (by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega) hnum live.cold h1
        simp only [VmState.getReg, this]
      have hb : Boundary u st' plan.blocks[i + 1]!.blockMaxCu.toNat := ⟨f2.err, by rw [res.2, hx], fun q => (f2.gpr _ (key q)).trans (h7.2.2 q)⟩
      have L2 := L1.quiet hq hb res.1 rfl L1.cold
      have H1 := E.held.quiet X.wf h9 hg
      have H2 : Held ir.version env (checks ir plan i 0) st' u := H1.quiet X.wf hq (fun _ _ => rfl)
      obtain ⟨isl', t'', v, Fr⟩ := enter_first X hn L2 pc' (by omega) (held_covers H2 Sh.covers)
      exact ⟨st', _, u, h1, h6.trans run2, lay, .front isl' t'' v Fr⟩

end Edge

#trjitt_verify_axioms edge_step

end Trjitt.Backend.Arm64ProgramSim
