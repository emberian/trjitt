-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ProgramSim

/-!
# In front of a block's last operation

`last_front`: a cold path that has paid for the last operation of a block, and stands at the word the driver bound for it, is in front of that slot in compiled code. `Covered.plain_ops`: what a covered block
does not hold.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64Driver Trjitt.Backend.PlanFlow
open Trjitt.Backend.Reach (Strides)

set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys} {isl : Arm64Island} {i si : Nat} {t : HotSt} {u : SlotSt}

theorem access_meta {op : IrOpView} (h : (match op with | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastWinLoad .. | .fastWinStoreReg .. => true | _ => false) = true) :
    op.slotStride = 1 ∧ op.maxCu = 1 ∧ op.isBlockTerminator = false := by
  cases op <;> first | exact absurd h Bool.false_ne_true | exact ⟨rfl, rfl, rfl⟩

/-- A slot leaves behind where it began. -/
theorem after_last (h : u.pc < stopAt ir plan i si) : (after ir plan isl i si u).last = u.buf.bytes.size.toUInt32 := by
  unfold after slotNext
  rw [ite_eq_left h]
  split <;> rfl

/-- **The driver comes to the last operation of a slice**, and binds the word in front of it. -/
theorem to_last (C : Covered ir plan) {p : Nat} (hstop : p + (ir.getSlot p).slotStride = stopAt ir plan i si) (ht : (ir.getSlot p).isBlockTerminator = true) :
    ∀ (n : Nat) {u : SlotSt}, InBlock ir plan isl i t si u → p - u.pc ≤ n → Strides ir u.pc p →
      ∃ v, InBlock ir plan isl i t si v ∧ v.pc = p ∧ (sliceOut ir plan isl.islandId i t si).last = v.buf.bytes.size.toUInt32 := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro u I hn hs
    have pos := IrOpView.slotStride_pos (ir.getSlot p)
    have hle := hs.le
    have hlt : u.pc < stopAt ir plan i si := by omega
    have m := C.meta I.lt I.idx I.strideIn hlt
    by_cases e : u.pc = p
    · have one : pairAt ir plan i si u = none := by
        cases h : pairAt ir plan i si u with
        | none => rfl
        | some q =>
          have a := (access_meta (pair_access h).1).2.2
          rw [e, ht] at a; cases a
      have epc := (after_buf (isl := isl) hlt one).2.2.1
      rw [m.1, ← m.2.1, e, hstop] at epc
      have eo := (I.rest hlt).over (Nat.le_of_eq epc.symm)
      exact ⟨u, I, e, by rw [← eo]; exact after_last hlt⟩
  · omega
  · have hlt' : u.pc < p := by omega
    cases two : pairAt ir plan i si u with
    | none =>
      have epc := (after_buf (isl := isl) hlt two).2.2.1
      rw [m.1, ← m.2.1] at epc
      have pos' := IrOpView.slotStride_pos (ir.getSlot u.pc)
      refine ih (I.next C.fits hlt two m) (by omega) ?_
      rw [epc]
      cases hs with
      | refl => omega
      | step hs => exact hs
    | some q =>
      obtain ⟨a1, a2, h1, s1⟩ := pair_access two
      obtain ⟨-, c1, -⟩ := access_meta a1
      obtain ⟨s2, c2, t2⟩ := access_meta a2
      obtain ⟨-, epc, ecu⟩ := after_pair (isl := isl) hlt two
      have hin := I.shape.le
      have hs2 : Strides ir (u.pc + 1) p := by
        cases hs with
        | refl => omega
        | step hs => rwa [s1] at hs
      have hs3 : Strides ir (u.pc + 2) p := by
        cases hs2 with
        | refl => rw [t2] at ht; cases ht
        | step hs => rwa [s2] at hs
      have st : Strides ir u.pc (u.pc + 2) := by
        have a := Strides.step (ir := ir) (a := u.pc + 1) (.refl _)
        rw [s2] at a
        exact .step (by rw [s1]; exact a)
      refine ih (I.next' C.fits hlt (c := 2) (by rw [epc]; exact st) ?_ ?_) (by omega) (by rw [epc]; exact hs3)
      · rw [ecu, show machOpMaxCu (ir.getSlot u.pc) = 1 from c1]
      · rw [epc, blockCuSum_of_lt ir (cur := u.pc) (by omega), c1, s1, blockCuSum_of_lt ir (cur := u.pc + 1) (by omega), c2, s2]
        show 1 + (1 + blockCuSum ir (u.pc + 2) _) = 2 + _
        omega

theorem slotOk_not_key {F : Nat} {op : IrOpView} (h : SlotOk F op) : op.isKey = false := by
  cases op with
  | macroOp k =>
    cases k <;> first
      | rfl
      | (exfalso; revert h; simp [SlotOk, Arm64OpSimAlu.aluSlot, Arm64OpSimDiv.divSlot, Arm64OpSimBranch.branchSlot, memSlot, Arm64OpSimFrame.frameSlot, Arm64OpSimMacro.macroSlot, Arm64OpSimMacro.condSlot,
          Arm64OpSimMacro.wideSlot, Arm64OpSimFrame.bumpOf])
  | _ => rfl

theorem pairHeld_not_key {gs : List WindowGuardPlan} {q : Nat} (h : pairHeld ir gs q = true) : (ir.getSlot q).isKey = false := by
  unfold pairHeld at h
  split at h
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e]; rfl
  · cases h

theorem heldSlot_not_key {F : Nat} {gs : List WindowGuardPlan} {op : IrOpView} (h : heldSlot F gs op = true) : op.isKey = false := by
  cases op with
  | macroOp k =>
    cases k <;> first
      | rfl
      | (exfalso; revert h; simp [heldSlot, Arm64OpSimAlu.aluSlot, Arm64OpSimDiv.divSlot, loadSlot, Arm64OpSimFrame.frameSlot, Arm64OpSimMacro.macroSlot, Arm64OpSimMacro.condSlot, winB])
  | _ => rfl

/-- Every operation of a block lies in one of its slices. -/
theorem Covered.sliceOf (C : Covered ir plan) (hi : i < plan.blocks.size) {q : Nat} (hq : q < plan.blocks[i]!.endPc.toNat) :
    ∀ (n k : Nat), k < plan.blocks[i]!.slices.size → plan.blocks[i]!.slices.size - k ≤ n → startAt ir plan i k ≤ q → ∃ k, k < plan.blocks[i]!.slices.size ∧ startAt ir plan i k ≤ q ∧ q < stopAt ir plan i k
  | 0, k, hk, hn, _ => by omega
  | n + 1, k, hk, hn, hs => by
    by_cases h : q < stopAt ir plan i k
    · exact ⟨k, hk, hs, h⟩
    rcases (C.shape hi hk).next with ⟨h1, -, e⟩ | ⟨-, e⟩
    · exact C.sliceOf hi hq n (k + 1) h1 (by omega) (by rw [e]; omega)
    · omega

/-- **A comparison of two keys in a covered block** is a slice of its own: it stands behind checks of both keys. -/
theorem Covered.keyIn (C : Covered ir plan) (hi : i < plan.blocks.size) {q : Nat} (hs : Strides ir plan.blocks[i]!.startPc.toNat q) (hq : q < plan.blocks[i]!.endPc.toNat) (key : (ir.getSlot q).isKey = true) :
    ∃ gs, KeyIn ir gs q := by
  obtain ⟨h0, h1⟩ := C.first hi
  obtain ⟨k, hk, a, b⟩ := C.sliceOf hi hq _ 0 h0 (Nat.le_refl _) (by rw [h1]; exact hs.le)
  have str := (C.shape hi hk).lead.tail hs a
  have F := C.slices i hi k hk
  by_cases hc : checks ir plan i k = []
  · rw [slotOk_not_key (F.plain hc q str b)] at key; cases key
  · rcases (F.held hc q str b).slot with (h | h) | h
    · rw [heldSlot_not_key h] at key; cases key
    · rw [pairHeld_not_key h] at key; cases key
    · exact ⟨_, h⟩

/-- **In front of the last operation** of block `i`, paid for. -/
theorem last_front (X : Setting ir plan H base fb) (hi : i < plan.blocks.size) (B : BlockAt ir plan isl i t) (hp : (isl, t) = pickAt ir plan i) {st : PackedIrState} {s : ArmState}
    (hs : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hq : st.vm.pc < plan.blocks[i]!.endPc.toNat) (ht : (ir.getSlot st.vm.pc).isBlockTerminator = true)
    (nk : (ir.getSlot st.vm.pc).isKey = false) (fund : ((ir.getSlot st.vm.pc).maxCu : Int) ≤ st.vm.cu.toInt) (L : Live ir plan env base sp ra fb st (ir.getSlot st.vm.pc).maxCu (wordOf (fin ir plan).2 (Arm64Driver.lastAt plan i).toUInt32) s) :
    ∃ si v, Front ir plan env base sp ra fb isl i t si v st s := by
  have hend := (X.cov.leads hi).ends X.cov.heads X.cov.wf.operands hs hq ht
  have h0 := (X.cov.first hi).1
  obtain ⟨si, hsi⟩ : ∃ si, si + 1 = plan.blocks[i]!.slices.size := ⟨plan.blocks[i]!.slices.size - 1, by omega⟩
  have S := X.cov.shape hi (k := si) (by omega)
  have estop : stopAt ir plan i si = plan.blocks[i]!.endPc.toNat := by
    rcases S.next with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  have hlt := S.lt
  have pos := IrOpView.slotStride_pos (ir.getSlot st.vm.pc)
  have ha : startAt ir plan i si ≤ st.vm.pc := by
    rcases Nat.lt_or_ge st.vm.pc (startAt ir plan i si) with h | h
    · have := strides_next (hs.tail S.lead (Nat.le_of_lt h)) h
      omega
    · exact h
  have str := S.lead.tail hs ha
  have I := inBlock_head X.cov hi B hp (k := si) (by omega)
  have e1 := (head_pc (ir := ir) (plan := plan) i si (sliceIn ir plan isl.islandId i t si)).1
  obtain ⟨v, Iv, pv, lv⟩ := to_last X.cov (by rw [estop]; exact hend) ht _ I (Nat.le_refl _) (by rw [e1]; exact str)
  have inS : v.pc < stopAt ir plan i si := by rw [pv, estop]; exact hq
  have eleft : left ir plan i v.pc = (ir.getSlot st.vm.pc).maxCu := by
    show blockCuSum ir v.pc _ = _
    rw [pv, blockCuSum_of_lt ir hq, blockCuSum_of_ge ir (Nat.le_of_eq hend.symm)]; rfl
  -- the word the driver bound
  have hword : wordOf (fin ir plan).2 (Arm64Driver.lastAt plan i).toUInt32 = word v := by
    have hb : (Arm64Driver.lastAt plan i).toUInt32.toNat = Arm64Driver.lastAt plan i := small_id (by
      have h1 := B.room
      have h2 : t.offs.size ≤ (blockNext ir plan isl.islandId isl.endBlk i t).offs.size :=
        (keeps_block ir plan (X := Arm64Driver.lastAt plan i + 1) isl.islandId isl.endBlk i t (by unfold Arm64Driver.lastAt bodyAt; omega)).offs.size
      have := B.ids
      unfold Arm64Driver.lastAt; omega)
    have hz : v.buf.bytes.size < 2 ^ 32 := by
      have g := ((Iv.run.keeps 0).buf.trans (grew_tail isl t Iv.idx)).le
      exact Nat.lt_of_le_of_lt (Nat.le_trans g B.ext.bytesPrefix.1) X.cov.fits.code
    unfold wordOf word
    rw [hb, B.last]
    have el : (blockSlots ir plan isl.islandId i t).last = (sliceOut ir plan isl.islandId i t si).last := by
      rw [← sliceIn_all, ← hsi, sliceIn_succ]
      show (sliceEdge ir plan isl.islandId i si _).last = _
      unfold sliceEdge; split <;> rfl
    rw [el, lv, small_id hz]
  have hc : checks ir plan i si = [] := by
    by_cases h : checks ir plan i si = []
    · exact h
    exfalso
    have hh := ((X.cov.slices i hi si (by omega)).held h _ str (by rw [estop]; exact hq)).slot
    rcases hh with (hh | hh) | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩
    · rw [(heldSlot_meta hh).2] at ht; cases ht
    · rw [(pairHeld_meta hh).2.2.2.2] at ht; cases ht
    · rw [hh] at nk; cases nk
  refine ⟨si, v, Iv, inS, ?_, pv.symm, by rw [eleft]; exact fund, by rw [hc]; exact fun _ h => absurd h List.not_mem_nil⟩
  rw [eleft, ← hword]; exact L

end

#trjitt_verify_axioms Covered.keyIn
#trjitt_verify_axioms last_front

end Trjitt.Backend.Arm64ProgramSim
