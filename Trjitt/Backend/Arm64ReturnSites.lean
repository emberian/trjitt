import Trjitt.Backend.Arm64DriverTables
import Trjitt.Backend.Arm64DriverTargets
import Trjitt.Backend.Arm64BranchLinks
import Trjitt.Backend.Arm64CallSlot
import Trjitt.Backend.PlanFlow

/-!
# Return addresses of a compiled ARM64 program

A call ends its block, and its last word reloads the caller's link register. The callee returns to that word,
so the return address for a guest pc is fixed by the block that ends there (`retAt`). `FramesOk` says of a
guest call stack that every frame returns behind a call of the program.
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Call
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.MachPlanSliceProofs

variable {ir : PackedIrProg} {plan : MachPlan}

instance : Nonempty (Arm64Island × HotSt) := ⟨⟨⟨0, 0, 0⟩, ⟨CodeBuf.emptyWithCapacity 0 0, #[], #[], #[]⟩⟩⟩

/-- The island of block `i` and the driver's state in front of the block. -/
noncomputable def pickAt (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Arm64Island × HotSt :=
  Classical.epsilon fun p => BlockAt ir plan p.1 i p.2

theorem Fits.pick (F : Fits ir plan) {i : Nat} (hi : i < plan.blocks.size) : BlockAt ir plan (pickAt ir plan i).1 i (pickAt ir plan i).2 := by
  obtain ⟨isl, t, B⟩ := block_at F hi
  exact Classical.epsilon_spec (p := fun p : Arm64Island × HotSt => BlockAt ir plan p.1 i p.2) ⟨(isl, t), B⟩

/-- The driver's state behind the last slot of block `i`. -/
noncomputable def lastAt (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : SlotSt :=
  blockSlots ir plan (pickAt ir plan i).1.islandId i (pickAt ir plan i).2

/-- The word behind the last slot of block `i`. -/
noncomputable abbrev behind (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Nat := (lastAt ir plan i).buf.bytes.size / 4

/-- **The return address for guest pc `pc`**: the last word of the block that ends there. -/
noncomputable def retAt (ir : PackedIrProg) (plan : MachPlan) (base : BitVec 64) (pc : Nat) : BitVec 64 :=
  wordAddr base (behind ir plan (Classical.epsilon fun i => i < plan.blocks.size ∧ plan.blocks[i]!.endPc.toNat = pc) - 1)

/-- Block `i` ends at `pc` with a call, whose last word is the reload. -/
structure RetSite (ir : PackedIrProg) (plan : MachPlan) (pc i : Nat) : Prop where
  lt   : i < plan.blocks.size
  stop : plan.blocks[i]!.endPc.toNat = pc
  pop  : ∃ b, CodeBufFixupsWf b ∧ b.bytes.size + 4 = 4 * behind ir plan i ∧
    CodeBufExtends (b.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)) (fin ir plan).1

/-- No two blocks of a plan end at the same slot. -/
theorem ends_inj {cfgS : CfgSummary} (hp : plan = buildMachPlan ir cfgS) (hn : ir.numSlots < 2 ^ 32) {i j : Nat} (hi : i < plan.blocks.size)
    (hj : j < plan.blocks.size) (h : plan.blocks[i]!.endPc.toNat = plan.blocks[j]!.endPc.toNat) : i = j := by
  subst hp
  have key : ∀ {i j : Nat}, i < j → j < (buildMachPlan ir cfgS).blocks.size →
      (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat < (buildMachPlan ir cfgS).blocks[j]!.endPc.toNat := fun h hj => by
    have h1 := buildMachPlan_blocks_disjoint ir cfgS hn h hj
    have h2 := buildMachPlan_block_lt ir cfgS _ (Array.getElem_mem_toList hj)
    rw [← getElem!_pos (buildMachPlan ir cfgS).blocks _ hj] at h2
    omega
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · have := key h' hj; omega
  · exact h'
  · have := key h' hi; omega

/-- The return address behind a call is the call's last word. -/
theorem RetSite.addr {cfgS : CfgSummary} (hp : plan = buildMachPlan ir cfgS) (hn : ir.numSlots < 2 ^ 32) {pc i : Nat} (R : RetSite ir plan pc i)
    (base : BitVec 64) : retAt ir plan base pc = wordAddr base (behind ir plan i - 1) := by
  have h := Classical.epsilon_spec (p := fun i => i < plan.blocks.size ∧ plan.blocks[i]!.endPc.toNat = pc) ⟨i, R.lt, R.stop⟩
  unfold retAt
  rw [ends_inj hp hn h.1 R.lt (h.2.trans R.stop.symm)]

/-- **The guest's call stack**: empty in a program without calls, and every frame returns behind a call. -/
structure FramesOk (ir : PackedIrProg) (plan : MachPlan) (frames : Array CallFrame) : Prop where
  leaf  : plan.hasInternalCalls = false → frames = #[]
  sites : ∀ f ∈ frames, ∃ i, RetSite ir plan f.returnPc i

theorem FramesOk.nil : FramesOk ir plan #[] := ⟨fun _ => rfl, fun f h => absurd h (Array.not_mem_empty f)⟩

theorem FramesOk.push {frames : Array CallFrame} (h : FramesOk ir plan frames) (hc : plan.hasInternalCalls = true) {f : CallFrame} {i : Nat}
    (R : RetSite ir plan f.returnPc i) : FramesOk ir plan (frames.push f) := by
  refine ⟨fun h0 => (by rw [hc] at h0; cases h0), fun g hg => ?_⟩
  rcases Array.mem_push.mp hg with hg | rfl
  · exact h.sites g hg
  · exact ⟨i, R⟩

theorem FramesOk.pop {frames : Array CallFrame} (h : FramesOk ir plan frames) : FramesOk ir plan frames.pop :=
  ⟨fun h0 => by rw [h.leaf h0]; rfl, fun f hf => h.sites f (by
    rw [Array.mem_def, Array.toList_pop] at hf
    exact Array.mem_def.mpr (List.dropLast_subset _ hf))⟩

/-- The innermost frame returns behind a call. -/
theorem FramesOk.last {frames : Array CallFrame} (h : FramesOk ir plan frames) (hd : 0 < frames.size) : ∃ i, RetSite ir plan frames.back!.returnPc i := by
  refine h.sites _ ?_
  have : frames.back! = frames[frames.size - 1] := by rw [Array.back!, getElem!_pos _ _ (by omega)]
  rw [this]
  exact Array.getElem_mem _

/-- The pushed frame and the reload are short enough for every branch of the call. -/
theorem push_le (ver : Version) (cfg : AgaveConfig) : measureCallPushWords ver cfg ≤ 17 := by
  rw [(push_eq (CodeBuf.emptyWithCapacity 0 0) ver cfg 0).2]
  have h1 := Arm64Relocation.mov_le (UInt64.ofNat (maxDepth cfg))
  have h2 := Arm64Relocation.mov_le (UInt64.ofNat (callStackBumpBytes ver cfg))
  have a : depthWords cfg ≤ 6 := by unfold depthWords; split <;> omega
  have b : bumpLen (callStackBumpBytes ver cfg) ≤ 6 := by unfold bumpLen; (repeat' split) <;> omega
  omega

#trjitt_verify_axioms RetSite.addr
#trjitt_verify_axioms FramesOk.push
#trjitt_verify_axioms FramesOk.last

end Trjitt.Backend.Arm64ProgramSim
