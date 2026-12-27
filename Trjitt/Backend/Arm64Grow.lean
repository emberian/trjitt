import Trjitt.Backend.Arm64DriverPhases
import Trjitt.Backend.Arm64Fixups

/-!
# The growth law of the ARM64 emitters

`Grew b b'` says the buffer `b'` was reached from `b` by emission: whole words were appended, and while the
result stays below 4 GiB (a fixup stores its offset in 32 bits) `b'` extends `b` and keeps its fixups in order.
`GrewC B p p'` adds the target table: ids below `B` keep their offsets. Both are closed under composition, and
type-class resolution finds them through a nest of emitters.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64MemCall Trjitt.Backend.TargetCfgSim
open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdCase Trjitt.Backend.Arm64ColdStepper.emitArm64ReloadGuestRegs
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64RefreshFrameTop
  from Trjitt.Backend.Arm64ColdStepper

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- `b'` was reached from `b` by emitting whole words. -/
class Grew (b b' : CodeBuf) : Prop where
  le  : b.bytes.size ≤ b'.bytes.size
  al  : b.bytes.size % 4 = 0 → b'.bytes.size % 4 = 0
  ext : b'.bytes.size < 2 ^ 32 → CodeBufExtends b b'
  wf  : b'.bytes.size < 2 ^ 32 → CodeBufFixupsWf b → CodeBufFixupsWf b'

theorem Grew.trans {a b c : CodeBuf} (h1 : Grew a b) (h2 : Grew b c) : Grew a c where
  le := Nat.le_trans h1.le h2.le
  al h := h2.al (h1.al h)
  ext h := (h1.ext (Nat.lt_of_le_of_lt h2.le h)).trans (h2.ext h)
  wf h w := h2.wf h (h1.wf (Nat.lt_of_le_of_lt h2.le h) w)

instance (priority := high) Grew.refl (b : CodeBuf) : Grew b b := ⟨Nat.le_refl _, id, fun _ => .refl _, fun _ => id⟩

theorem grew_word (b : CodeBuf) (w : BitVec 32) : Grew b (b.emitArm64Word w) where
  le := by rw [emitArm64Word_size]; omega
  al h := by rw [emitArm64Word_size]; omega
  ext _ := .emitArm64Word _ _
  wf _ h := h.emitArm64Word _

theorem grew_fix (b : CodeBuf) (w : BitVec 32) (tgt : UInt32) (kind : UInt8) : Grew b (emitFixupWord b w tgt kind) where
  le := by rw [emitFixupWord_size]; omega
  al h := by rw [emitFixupWord_size]; omega
  ext h := .emitFixupWord _ _ _ _ (by rw [emitFixupWord_size] at h; omega)
  wf h w := w.emitFixupWord _ _ _ (by rw [emitFixupWord_size] at h; omega)

section Inst
variable {a b : CodeBuf} [g : Grew a b]
include g

instance (w : BitVec 32) : Grew a (b.emitArm64Word w) := g.trans (grew_word _ _)
instance (w : BitVec 32) (t : UInt32) (k : UInt8) : Grew a (emitFixupWord b w t k) := g.trans (grew_fix _ _ _ _)
instance (t : UInt32) : Grew a (emitBToTarget b t) := by unfold emitBToTarget; infer_instance
instance (t : UInt32) : Grew a (emitBlToTarget b t) := by unfold emitBlToTarget; infer_instance

theorem Grew.byteArray {t : ByteArray} (h : t.size % 4 = 0) : Grew a (b.emitByteArray t) := g.trans
  { le := by show _ ≤ (b.bytes ++ t).size; rw [ByteArray.size_append]; omega
    al := fun h' => by show (b.bytes ++ t).size % 4 = 0; rw [ByteArray.size_append]; omega
    ext := fun _ => .of_appendBytes (isPrefix_byteArray_append _ _) rfl
    wf := fun _ w => w.emitByteArray _ }
end Inst

instance {a b c : CodeBuf} {p : Prop} [Decidable p] [h1 : Grew a b] [h2 : Grew a c] : Grew a (if p then b else c) := by
  split <;> assumption

/-- Find the growth of an unfolded emitter: inference, or a case split first. -/
macro "grow" : tactic => `(tactic| ((try dsimp only); repeat' (first | infer_instance | split)))

theorem grew_arm64Words (l : List (BitVec 32)) : ∀ b : CodeBuf, Grew b (b.emitArm64Words l) := by
  induction l with
  | nil => intro b; exact .refl b
  | cons w l ih => intro b; exact (grew_word b w).trans (ih _)

section Inst
variable {a b : CodeBuf} [g : Grew a b]
include g

instance (c : BitVec 4) (t : UInt32) (n : Bool) : Grew a (emitBcondToTarget b c t n) := by unfold emitBcondToTarget; infer_instance
instance (c : BitVec 5) (t : UInt32) (n : Bool) : Grew a (emitCbzToTarget b c t n) := by unfold emitCbzToTarget; infer_instance
instance (c : BitVec 5) (t : UInt32) : Grew a (emitCbz32ToTarget b c t) := by unfold emitCbz32ToTarget; infer_instance
instance (c : BitVec 5) (t : UInt32) (n : Bool) : Grew a (emitCbnzToTarget b c t n) := by unfold emitCbnzToTarget; infer_instance

instance (ws : List (BitVec 32)) : Grew a (b.emitArm64Words ws) := by
  induction ws generalizing b with
  | nil => exact g
  | cons w ws ih => exact ih

instance (rd : BitVec 5) (u : UInt64) : Grew a (emitMovImm64ToBuf b rd u) := by unfold emitMovImm64ToBuf; infer_instance
instance (rd rn : BitVec 5) (u : Int32) : Grew a (emitAddFarToBuf b rd rn u) := by unfold emitAddFarToBuf; grow
instance (rd rn : BitVec 5) (u : Int32) : Grew a (emitAddImm64DeltaToBuf b rd rn u) := by unfold emitAddImm64DeltaToBuf; infer_instance
instance (v : Version) (o : AluOp) (d : Reg) (i : Int32) (x y : UInt32) : Grew a (emitAlu64ImmToBuf b v o d i x y) := by unfold emitAlu64ImmToBuf; grow
instance (o : AluOp) (d r : Reg) (x y : UInt32) : Grew a (emitAlu64RegToBuf b o d r x y) := by unfold emitAlu64RegToBuf; grow
instance (v : Version) (o : AluOp) (d : Reg) (i : Int32) (x y : UInt32) : Grew a (emitAlu32ImmToBuf b v o d i x y) := by unfold emitAlu32ImmToBuf; grow
instance (v : Version) (o : AluOp) (d r : Reg) (x y : UInt32) : Grew a (emitAlu32RegToBuf b v o d r x y) := by unfold emitAlu32RegToBuf; grow
instance (k : EndianKind) (d : Reg) : Grew a (emitEndianToBuf b k d) := by unfold emitEndianToBuf; grow
instance (w : MemWidth) (d : Reg) (o : Int16) : Grew a (emitFastFrameLoadToBuf b w d o) := by unfold emitFastFrameLoadToBuf; grow
instance (w : MemWidth) (d : Reg) (o : Int16) : Grew a (emitFastFrameStoreRegToBuf b w d o) := by unfold emitFastFrameStoreRegToBuf; grow
instance (w : MemWidth) (o : Int16) (i : Int32) : Grew a (emitFastFrameStoreImmToBuf b w o i) := by unfold emitFastFrameStoreImmToBuf; grow
instance (i : Int32) : Grew a (emitFrameBumpToBuf b i) := by unfold emitFrameBumpToBuf; grow
instance (r : BitVec 5) (w : MemWidth) (d : BitVec 5) (n : Nat) : Grew a (emitFastWinLoadToBuf b r w d n) := by unfold emitFastWinLoadToBuf; grow
instance (r : BitVec 5) (w : MemWidth) (d : BitVec 5) (n : Nat) : Grew a (emitFastWinStoreRegToBuf b r w d n) := by unfold emitFastWinStoreRegToBuf; grow
instance (r : BitVec 5) (w : MemWidth) (n : Nat) (i : Int32) : Grew a (emitFastWinStoreImmToBuf b r w n i) := by unfold emitFastWinStoreImmToBuf; grow
instance (c : BitVec 4) (x y : UInt8) : Grew a (emitCuDeltaToBuf b c x y) := by unfold emitCuDeltaToBuf; grow
instance (t g : Nat) (i : BitVec 7) (c : Bool) (r : BitVec 5) : Grew a (emitArm64InitRegionSlot b t g i c r) := by unfold emitArm64InitRegionSlot; grow
instance (t g : Nat) (i : BitVec 7) (c : Bool) (r : BitVec 5) : Grew a (emitRegionSlotWithLimit b t g i c r) := by unfold emitRegionSlotWithLimit; grow
instance (v : Version) (c : AgaveConfig) (x y : Nat) (r : BitVec 5) : Grew a (emitArm64InitRegionTables b v c x y r) := by unfold emitArm64InitRegionTables; grow
instance (e : EmitEnv) (w : MemWidth) (d r : Reg) (o : Int16) (t : UInt32) : Grew a (emitSlowLoadToBuf b e w d r o t) := by unfold emitSlowLoadToBuf; grow
instance (e : EmitEnv) (w : MemWidth) (d r : Reg) (o : Int16) (t : UInt32) : Grew a (emitSlowStoreRegToBuf b e w d r o t) := by unfold emitSlowStoreRegToBuf; grow
instance (e : EmitEnv) (w : MemWidth) (d : Reg) (o : Int16) (i : Int32) (t : UInt32) : Grew a (emitSlowStoreImmToBuf b e w d o i t) := by unfold emitSlowStoreImmToBuf; grow
instance (v : Version) (c : AgaveConfig) : Grew a (emitCallFrameToBuf b v c) := by unfold emitCallFrameToBuf; grow
instance (c : AgaveConfig) (t : UInt32) : Grew a (emitCallDepthCheckToBuf b c t) := by unfold emitCallDepthCheckToBuf; grow
instance (v : Version) (c : AgaveConfig) (t : UInt32) : Grew a (emitCallPushToBuf b v c t) := by unfold emitCallPushToBuf; grow
instance (t : UInt32) : Grew a (emitMemCallRefuseTail b t) := by unfold emitMemCallRefuseTail; grow
instance (t : UInt32) (k : X64MemCall.Key) : Grew a (emitArm64MemCallStub b t k) := by unfold emitArm64MemCallStub; grow
instance : Grew a (emitCalleeRetHelperToBuf b) := by unfold emitCalleeRetHelperToBuf; grow
instance (n m : Bool) (r : BitVec 5) (t : UInt32) : Grew a (emitBitBranch b n r t m) := by unfold emitBitBranch; grow
instance (w n : Bool) (r : BitVec 5) (t : UInt32) (z : Bool) : Grew a (emitZeroBranch b w z r t n) := by unfold emitZeroBranch; grow
instance (c : JmpCond) (l r : BitVec 5) (m : Bool) (i : Int32) : Grew a (emitCmp64FlagsToBuf b c l m r i).1 := by unfold emitCmp64FlagsToBuf; grow
instance (c : JmpCond) (l r : BitVec 5) (m : Bool) (i : Int32) : Grew a (emitCmp32FlagsToBuf b c l m r i).1 := by unfold emitCmp32FlagsToBuf; grow
instance (w : Bool) (c : JmpCond) (d : Reg) (i : Int32) (t : UInt32) (n : Bool) : Grew a (emitImmJcc b w c d i t n) := by unfold emitImmJcc; grow
instance (w m : Bool) (c : JmpCond) (d r : Reg) (i j : Int32) (t : UInt32) (n : Bool) : Grew a (emitFusedAndTest b w m c d r i j t n) := by unfold emitFusedAndTest; grow
instance (k : MacroKind) (x y p q r t : UInt8) (i j u : UInt32) (n : Bool) : Grew a (emitMacroToBuf b k x y p q r t i j u n) := by unfold emitMacroToBuf; grow
instance (e : EmitEnv) (pc : Nat) (op : IrOpView) : Grew a (emitOpToBuf b e pc op) := by unfold emitOpToBuf; grow
instance (c t : UInt32) : Grew a (emitBlockHeaderToBuf b c t) := by unfold emitBlockHeaderToBuf; grow
instance (f : Bool) : Grew a (biasFrame b f) := by unfold biasFrame; grow
instance (v : Version) (c : AgaveConfig) (f : Bool) (t : UInt32) : Grew a (emitPrologueToBuf b v c f t) := by unfold emitPrologueToBuf; grow
instance (e : UInt32) (c : ExitCode) : Grew a (emitEpEntry e b c) := by unfold emitEpEntry; grow
instance (e o : UInt32) (pc : Nat) (z : Bool) : Grew a (emitStopEntry b e o pc z) := by unfold emitStopEntry; grow
instance : Grew a (emitCommonEpilogueToBuf b) := by unfold emitCommonEpilogueToBuf; grow
instance (v : Version) (c : AgaveConfig) (w : Bool) : Grew a (emitSlowMemHelperToBuf b v c w) := by unfold emitSlowMemHelperToBuf; grow
instance (w : Bool) : Grew a (emitArm64ExtFast b w) := by unfold emitArm64ExtFast emitArm64ExtSearch emitArm64GuessTry; grow
instance (l : List (BitVec 32)) : Grew a (b.emitArm64Words l) := g.trans (grew_arm64Words l b)
instance (v : Version) (f : Bool) : Grew a (Arm64MemRoutine.emitMemFront b v f) := by unfold Arm64MemRoutine.emitMemFront; grow
instance (v : Version) (c : AgaveConfig) : Grew a (emitSyscallHelperToBuf b v c) := by unfold emitSyscallHelperToBuf; grow
instance (e : EmitEnv) (h r : Nat) (c : ExitCode) (k l : UInt32) : Grew a (emitFaultStubToBuf b e h r c k l) := by unfold emitFaultStubToBuf; grow
instance (i t : UInt32) : Grew a (emitArm64CompactIdxJump b i t) := by unfold emitArm64CompactIdxJump; grow
instance (i t : UInt32) : Grew a (emitArm64FaultTableHelper b i t) := by unfold emitArm64FaultTableHelper; grow
instance (i t : UInt32) : Grew a (emitArm64OocPureHelper b i t) := by unfold emitArm64OocPureHelper; grow
instance (i t : UInt32) : Grew a (emitArm64ColdOocEntry b i t) := by unfold emitArm64ColdOocEntry; grow
instance (i t : UInt32) : Grew a (emitArm64ColdDeoptEntry b i t) := by unfold emitArm64ColdDeoptEntry; grow
instance (w : Bool) : Grew a (emitArm64ResolveWindowExtHelper b w) := by unfold emitArm64ResolveWindowExtHelper; grow
instance (t : UInt32) : Grew a (emitArm64ColdMidEntry b t) := by unfold emitArm64ColdMidEntry; grow
instance (c : AgaveConfig) (n : Nat) (t k : UInt32) (o : UInt64) : Grew a (emitCallxHelperToBuf b c n t k o) := by unfold emitCallxHelperToBuf; grow
instance (t k : UInt32) (o : UInt64) : Grew a (emitResolvePcHelperToBuf b t k o) := by unfold emitResolvePcHelperToBuf; grow
instance (v : UInt32) : Grew a (b.emitU32LE v) := g.trans (grew_word b v.toBitVec)
instance : Grew a (emitArm64ReloadGuestRegs b) := by unfold emitArm64ReloadGuestRegs; grow
end Inst

/-! ## Cold blocks and stubs -/

theorem grew_rungs : ∀ (l : List (Nat × Nat)) (b : CodeBuf), Grew b (emitRungsToBuf b l)
  | [], b => .refl b
  | _ :: l, b => Grew.trans (by infer_instance) (grew_rungs l _)

section Cold
variable {a b : CodeBuf} [g : Grew a b]
include g

instance (l : List (Nat × Nat)) : Grew a (emitRungsToBuf b l) := g.trans (grew_rungs l b)
instance (l : List (Nat × Nat)) (t : UInt32) : Grew a (emitSettleToBuf b l t) := by unfold emitSettleToBuf; grow
instance (ct ca : Nat) (l : List (Nat × Nat)) (t : UInt32) : Grew a (emitPriceToBuf b ct ca l t) := by unfold emitPriceToBuf; grow
instance (c pc : Nat) (t : UInt32) : Grew a (emitPaidToBuf b c pc t) := by unfold emitPaidToBuf; grow
instance (pc : Nat) (t : UInt32) : Grew a (emitDoorToBuf b pc t) := by unfold emitDoorToBuf; grow
instance (pc : Nat) (t : UInt32) : Grew a (emitEmptyToBuf b pc t) := by unfold emitEmptyToBuf; grow
instance (op : IrOpView) (pc : Nat) (t inv last : UInt32) : Grew a (emitLastToBuf b op pc t inv last) := by unfold emitLastToBuf; split <;> infer_instance
instance (c : Nat) : Grew a (emitRefundToBuf b c) := by unfold emitRefundToBuf; grow
instance (i t : UInt32) : Grew a (emitArm64CompactDeoptStub b i t) := by unfold emitArm64CompactDeoptStub; grow
instance (d r : BitVec 5) (o : UInt64) (t : UInt32) (m : Nat) : Grew a (emitKeyLoadToBuf b d r o t m) := by unfold emitKeyLoadToBuf; grow
instance (x y : BitVec 5) (oa ob : UInt64) (ne : Bool) (pc : Nat) (t n l o v : UInt32) : Grew a (emitKeyColdToBuf b x y oa ob ne pc t n l o v) := by unfold emitKeyColdToBuf; grow
instance (ir : PackedIrProg) (e : EmitEnv) (pc : Nat) : Grew a (emitKeyToBuf b ir e pc) := by unfold emitKeyToBuf; split <;> infer_instance
instance (ir : PackedIrProg) (e : EmitEnv) (pc : Nat) (op : IrOpView) : Grew a (emitMeteredToBuf b ir e pc op) := by
  unfold emitMeteredToBuf
  cases op
  case macroOp => dsimp only; split <;> infer_instance
  all_goals infer_instance

end Cold

theorem grew_foldl {α : Type} {a : CodeBuf} (f : CodeBuf → α → CodeBuf) (h : ∀ b x, Grew b (f b x)) (l : List α) :
    ∀ b, Grew a b → Grew a (l.foldl f b) := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun b hb => ih _ (hb.trans (h b x))

#trjitt_verify_axioms grew_rungs

end Trjitt.Backend.Arm64Driver
