import Trjitt.Backend.Arm64DriverIds
import Trjitt.Backend.X64DriverPlan

/-!
# Jump targets and descriptors of the ARM64 driver

`pcToBlk_spec`: the id a guest jump target resolves to is a block that starts there. `descOf_spec`: the
descriptor behind a block's out-of-compute stub is that block's.
-/

namespace Trjitt.Backend.Arm64Driver
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir

variable {ir : PackedIrProg} {plan : MachPlan}

theorem loop_ind {τ : Type} (P : Nat → τ → Prop) {g : Nat → τ → τ} {b : Nat} (h : ∀ i t, i < b → P i t → P (i + 1) (g i t)) :
    ∀ n i t, i + n ≤ b → P i t → P (i + n) (loop g i n t)
  | 0, _, _, _, ht => ht
  | n + 1, i, t, hb, ht => by
    have := loop_ind P h n (i + 1) (g i t) (by omega) (h i t (by omega) ht)
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact this

theorem set_at {o : Array UInt32} {i j : Nat} (v : UInt32) (h : i < o.size) : (o.set! i v)[j]! = if i = j then v else o[j]! := by
  split
  · rename_i e; subst e; simp [h]
  · rename_i e
    simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne e]

/-- **A jump target resolves to a block that starts there.** -/
theorem pcToBlk_spec (hB : plan.blocks.size < 2 ^ 32 - 1) {tgt : Nat} (ht : tgt < ir.numSlots)
    (hs : ∃ j, j < plan.blocks.size ∧ plan.blocks[j]!.startPc.toNat = tgt) :
    ∃ j, j < plan.blocks.size ∧ plan.blocks[j]!.startPc.toNat = tgt ∧ pcToBlk ir plan tgt = j.toUInt32 := by
  have key := loop_ind (b := plan.blocks.size) (fun k (arr : Array UInt32) => arr.size = ir.numSlots ∧ ∀ pc, pc < ir.numSlots →
      (∀ j, j < k → plan.blocks[j]!.startPc.toNat ≠ pc) ∨ ∃ j, j < k ∧ plan.blocks[j]!.startPc.toNat = pc ∧ arr[pc]! = j.toUInt32)
    (g := fun i arr => if plan.blocks[i]!.startPc.toNat < ir.numSlots then arr.set! plan.blocks[i]!.startPc.toNat i.toUInt32 else arr)
    (fun i arr _ ⟨h1, h2⟩ => by
      split
      · rename_i hlt
        refine ⟨by simp [h1], fun pc hpc => ?_⟩
        rw [set_at _ (by omega)]
        by_cases e : plan.blocks[i]!.startPc.toNat = pc
        · exact .inr ⟨i, by omega, e, ite_eq_left e⟩
        · rw [ite_eq_right e]
          rcases h2 pc hpc with h | ⟨j, a, b, c⟩
          · exact .inl fun j hj => by
              by_cases hji : j = i
              · rw [hji]; exact e
              · exact h j (by omega)
          · exact .inr ⟨j, by omega, b, c⟩
      · rename_i hge
        refine ⟨h1, fun pc hpc => ?_⟩
        rcases h2 pc hpc with h | ⟨j, a, b, c⟩
        · exact .inl fun j hj => by
            by_cases hji : j = i
            · rw [hji]; omega
            · exact h j (by omega)
        · exact .inr ⟨j, by omega, b, c⟩)
    (plan.blocks.size - 0) 0 (Array.replicate ir.numSlots 0xFFFFFFFF) (by omega) ⟨Array.size_replicate, fun _ _ => .inl fun j hj => by omega⟩
  obtain ⟨h1, h2⟩ := key
  rcases h2 tgt ht with h | ⟨j, a, b, c⟩
  · obtain ⟨j, hj, e⟩ := hs
    exact absurd e (h j (by omega))
  · have a : j < plan.blocks.size := by omega
    have hj : j.toUInt32.toNat = j := small_id (by omega)
    refine ⟨j, a, b, ?_⟩
    unfold pcToBlk
    have h1' : tgt < (pcMap ir plan).size := by unfold pcMap; rw [h1]; exact ht
    have c' : (pcMap ir plan)[tgt]! = j.toUInt32 := c
    rw [ite_eq_left h1', c', ite_eq_right]
    intro e
    have := congrArg UInt32.toNat (eq_of_beq e)
    rw [hj] at this
    have : j = 4294967295 := this
    omega

/-- The map has an entry for every slot. -/
theorem pcMap_size : (pcMap ir plan).size = ir.numSlots := by
  have := loop_ind (b := plan.blocks.size) (fun _ (arr : Array UInt32) => arr.size = ir.numSlots)
    (g := fun i arr => if plan.blocks[i]!.startPc.toNat < ir.numSlots then arr.set! plan.blocks[i]!.startPc.toNat i.toUInt32 else arr)
    (fun i arr _ h => by split <;> simp [h]) (plan.blocks.size - 0) 0 (Array.replicate ir.numSlots 0xFFFFFFFF) (by omega) Array.size_replicate
  exact this

theorem buildMachBlocksLoop_descs_le (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ rem i blks oocs faults d, oocs.size ≤ blks.size →
      (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).2.1.size ≤ (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).1.size
  | 0, _, _, _, _, _, h => h
  | rem + 1, i, blks, oocs, faults, d, h => by
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · refine buildMachBlocksLoop_descs_le ir cfg live rem (i + 1) _ _ _ _ ?_
        rw [Array.size_push]
        unfold buildOneMachBlock
        dsimp only
        split
        · rw [Array.size_push]; omega
        · omega
      · exact buildMachBlocksLoop_descs_le ir cfg live rem (i + 1) _ _ _ _ h
    · exact h

theorem planned_descs_le (ir : PackedIrProg) (cfg : CfgSummary) :
    (buildMachPlan ir cfg).coldOocDescs.size ≤ (buildMachPlan ir cfg).blocks.size := by
  unfold buildMachPlan
  exact buildMachBlocksLoop_descs_le _ _ _ _ _ _ _ _ _ (Nat.le_refl _)

/-- **The descriptor behind a block's out-of-compute stub** has the block's bounds and cost. -/
theorem descOf_spec {cfgS : CfgSummary} (hp : plan = buildMachPlan ir cfgS) (hB : plan.blocks.size < 2 ^ 32) {i : Nat} (hi : i < plan.blocks.size) :
    (descOf plan i).startPc = plan.blocks[i]!.startPc ∧ (descOf plan i).endPc = plan.blocks[i]!.endPc ∧
    (descOf plan i).blockMaxCu = plan.blocks[i]!.blockMaxCu ∧ (descOf plan i).blockId = i.toUInt32 := by
  have D := X64DriverTotal.planned_descs ir cfgS
  rw [← hp] at D
  have key := loop_ind (b := plan.coldOocDescs.size) (fun _ (arr : Array UInt32) => arr.size = plan.blocks.size ∧ ∀ k, k < plan.blocks.size →
      arr[k]! = 0xFFFFFFFF ∨ plan.coldOocDescs[arr[k]!.toNat]! = X64Stream.header plan.blocks[k]!)
    (g := fun i arr => if plan.coldOocDescs[i]!.blockId.toNat < plan.blocks.size then arr.set! plan.coldOocDescs[i]!.blockId.toNat i.toUInt32 else arr)
    (fun j arr hj ⟨h1, h2⟩ => by
      split
      · rename_i hlt
        refine ⟨by simp [h1], fun k hk => ?_⟩
        rw [set_at _ (by omega)]
        by_cases e : plan.coldOocDescs[j]!.blockId.toNat = k
        · right
          obtain ⟨k', hk', hd⟩ := D.sound j hj
          have hb := D.id k' hk'
          have hk2 : k' = k := by
            rw [hd] at e
            have e : plan.blocks[k']!.blockId.toNat = k := e
            rw [hb, show k'.toUInt32.toNat = k' from small_id (by omega)] at e
            exact e
          have hn : plan.coldOocDescs.size ≤ plan.blocks.size := by rw [hp]; exact planned_descs_le ir cfgS
          rw [ite_eq_left e, show j.toUInt32.toNat = j from small_id (by omega), hd, hk2]
        · rw [ite_eq_right e]; exact h2 k hk
      · exact ⟨h1, h2⟩)
    (plan.coldOocDescs.size - 0) 0 (Array.replicate plan.blocks.size 0xFFFFFFFF) (by omega)
    ⟨Array.size_replicate, fun k hk => .inl (by simp [hk])⟩
  obtain ⟨h1, h2⟩ := key
  unfold descOf
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h2 i hi with h' | h'
    · exact absurd h' h.2
    · have h' : plan.coldOocDescs[(oocMap plan)[i]!.toNat]! = X64Stream.header plan.blocks[i]! := h'
      rw [h']; exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms pcToBlk_spec
#trjitt_verify_axioms descOf_spec

end Trjitt.Backend.Arm64Driver
