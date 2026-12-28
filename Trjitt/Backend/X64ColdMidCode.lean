import Trjitt.Backend.X64ColdMidDefs
import Trjitt.Backend.X64ColdDeoptSim
import Trjitt.Backend.X64ColdBlockRun
import Trjitt.Backend.X64LazySteps

/-!
# The part of the stepper that runs from slot to slot

A mid-block run holds one word at a time and looks the next one up in the pc table. `MidCode` is that code in an image: the two
branch continuations, the jump to a slot, and its two landings, in the stepper and in compiled code. `midCode_of` reads it off the
listing. `enter_mid` is the entry an indirect call into the middle of a block goes through.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn Trjitt.Backend.X64RunKit

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

attribute [local irreducible] LAt

theorem midCode_of {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32} {mc : X64ColdMidConfig} {dict bias : Nat}
    (h : LAt img off n k (coreL n pool tl ts epi (some mc) dict bias)) (hend : EndsIn img k (coreL n pool tl ts epi (some mc) dict bias)) :
    MidCode img off n bias pool mc (lid n (midEnd (some mc) + 2)) (lid n (midEnd (some mc) + 2 + 1)) := by
  have e : labs (jumpL n (midEnd (some mc) + 2) bias pool mc) = [some 18, some 19, some 17, none, none,
    some (midEnd (some mc) + 2), some (midEnd (some mc) + 2 + 1)] := by kernel_rfl
  have hm : ∀ j, some j ∈ labs (jumpL n (midEnd (some mc) + 2) bias pool mc) → off (lid n j) < img.size := fun j hj => by
    refine lab_lt h hend ?_
    unfold coreL
    exact mem_r (mem_l (mem_l hj))
  have i17 := hm 17 (by rw [e]; simp)
  have iJ := hm (midEnd (some mc) + 2) (by rw [e]; simp)
  have iH := hm (midEnd (some mc) + 2 + 1) (by rw [e]; simp)
  unfold coreL at h
  obtain ⟨-, h⟩ := lat_append.mp h
  dsimp only at h
  obtain ⟨h, -⟩ := lat_append.mp h
  obtain ⟨h, -⟩ := lat_append.mp h
  generalize midEnd (some mc) + 2 = c at h iJ iH ⊢
  have e2 : jumpL n c bias pool mc = .lab 18 :: (([.ins (alu64ri32 .add rsi 1), .ins (alu64rr .add rsi rbp), jm (lid n 17)] : List Item).map L.i ++
      (.lab 19 :: (([.ins (alu64ri32 .add rsi 1)] : List Item).map L.i ++ (.lab 17 :: .al :: .al ::
      (([.ins (immInsn rax mc.numSlots.toUInt64), .ins (alu64rr .cmp rsi rax), jc .b (lid n c), .ins (test64rr x64Cu x64Cu), jc .le (lid n 10)] ++
        (reloadItems bias ++ [.ins (alu64ri32 .add rsp 8), jm mc.overrunStubTgt]) : List Item).map L.i ++ (.lab c ::
      ((lookupItems mc.pcTableTgt rsi ++ [.ins (test32rr rax rax), jc .s (lid n (c + 1)), .ins (alu32ri32 .and rax 0x3FFFFFFF),
        .ins (shift64imm .shl rax 3), .rel [0x48#8, 0x8D#8, 0x15#8] pool, .ins (alu64rr .add rdx rax), jm (lid n 26)] : List Item).map L.i ++
      (.lab (c + 1) :: (([.ins (movsxd rax rax), .ins (alu64rr .add rax rcx)] ++ (reloadItems bias ++
        [.ins (alu64ri32 .add rsp 8), .ins (Trjitt.Emit.X64Encoder.jmpReg rax)]) : List Item).map L.i ++ []))))))))) := by
    unfold jumpL
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  rw [e2] at h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q1, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q2, h⟩ := seg h
  obtain ⟨p17, h⟩ := segl h
  obtain ⟨q3, h⟩ := seg (lat_al (lat_al h))
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q4, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q5, -⟩ := seg h
  exact ⟨q1, q2, by rw [p17]; simp [itemsLen, Item.len], q3, q4, q5, i17, iJ, iH⟩

#trjitt_verify_axioms midCode_of

end Trjitt.Backend.X64ColdSim
