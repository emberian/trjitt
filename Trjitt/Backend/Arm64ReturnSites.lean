import Trjitt.Backend.Arm64DriverTables
import Trjitt.Backend.Arm64DriverHelpers
import Trjitt.Backend.Arm64DriverTargets
import Trjitt.Backend.Arm64BranchLinks
import Trjitt.Backend.Arm64CallSlot
import Trjitt.Backend.PlanFlow
import Trjitt.Backend.CallxLive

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
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Arm64Relocation

variable {ir : PackedIrProg} {plan : MachPlan}

instance : Nonempty (Arm64Island × HotSt) := ⟨⟨⟨0, 0, 0⟩, ⟨CodeBuf.emptyWithCapacity 0 0, #[], #[], #[], #[], #[], false, false⟩⟩⟩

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
  call : ∃ q, q + 1 = pc ∧ ((∃ t, ir.getSlot q = .callImm t) ∨ ∃ r, ir.getSlot q = .callReg r)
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

/-- The word behind the `blr` of the stepper's shared call sequence, two words in front of label 19. -/
def stepAt (ir : PackedIrProg) (plan : MachPlan) (base : BitVec 64) : BitVec 64 :=
  wordAddr base (wordOf (fin ir plan).2 ((tReplay ir plan).2.size + 19).toUInt32 - 2)

/-- The native stack under a guest call chain; `o` tells the frames the stepper pushed. -/
noncomputable abbrev stk (ir : PackedIrProg) (plan : MachPlan) (base : BitVec 64) (o : Nat → Bool) : Arm64Rel.Stk := ⟨retAt ir plan base, stepAt ir plan base, o⟩

/-- Where a frame returns to: behind a call of compiled code or, if the stepper pushed it, to a slot that starts a block or
    ends the program. -/
def BackTo (ir : PackedIrProg) (plan : MachPlan) (out : Bool) (pc : Nat) : Prop :=
  if out then CallxLive ir plan ∧ pc ≤ ir.numSlots ∧ (pc < ir.numSlots → ir.isLeader pc = true) else ∃ i, RetSite ir plan pc i

theorem RetSite.back {pc i : Nat} (R : RetSite ir plan pc i) : BackTo ir plan false pc := ⟨i, R⟩

/-- **The guest's call stack**: empty in a program without calls, and every frame returns to a place the host can go on from. -/
structure FramesOk (ir : PackedIrProg) (plan : MachPlan) (o : Nat → Bool) (frames : Array CallFrame) : Prop where
  leaf  : plan.hasInternalCalls = false → frames = #[]
  sites : ∀ (j : Nat) (hj : j < frames.size), BackTo ir plan (o j) frames[j].returnPc

theorem FramesOk.nil {o : Nat → Bool} : FramesOk ir plan o #[] := ⟨fun _ => rfl, fun j h => absurd h (Nat.not_lt_zero j)⟩

/-- The next frame is of kind `b`. -/
abbrev marked (o : Nat → Bool) (n : Nat) (b : Bool) : Nat → Bool := fun j => if j = n then b else o j

theorem FramesOk.push {o : Nat → Bool} {frames : Array CallFrame} (h : FramesOk ir plan o frames) (hc : plan.hasInternalCalls = true) {f : CallFrame} {b : Bool}
    (R : BackTo ir plan b f.returnPc) : FramesOk ir plan (marked o frames.size b) (frames.push f) := by
  refine ⟨fun h0 => (by rw [hc] at h0; cases h0), fun j hj => ?_⟩
  rw [Array.size_push] at hj
  by_cases e : j = frames.size
  · subst e; rw [Array.getElem_push_eq, show marked o frames.size b frames.size = b from ite_eq_left rfl]; exact R
  · rw [Array.getElem_push_lt (by omega), show marked o frames.size b j = o j from ite_eq_right e]; exact h.sites j (by omega)

theorem FramesOk.pop {o : Nat → Bool} {frames : Array CallFrame} (h : FramesOk ir plan o frames) : FramesOk ir plan o frames.pop :=
  ⟨fun h0 => by rw [h.leaf h0]; rfl, fun j hj => by rw [Array.getElem_pop]; exact h.sites j (by rw [Array.size_pop] at hj; omega)⟩

/-- The innermost frame. -/
theorem FramesOk.last {o : Nat → Bool} {frames : Array CallFrame} (h : FramesOk ir plan o frames) (hd : 0 < frames.size) : BackTo ir plan (o (frames.size - 1)) frames.back!.returnPc := by
  have : frames.back! = frames[frames.size - 1] := by rw [Array.back!, getElem!_pos _ _ (by omega)]
  rw [this]
  exact h.sites _ (by omega)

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
