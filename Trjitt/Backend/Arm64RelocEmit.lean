import Trjitt.Backend.Arm64DriverLayout

/-!
# Where the ARM64 emitters aim their branches

`Em C T N b b'` says that `b'` was reached from `b` by emission and that every word recorded on the way names an id
below `N`: a `B`, `BL` or `ADR` any such id, a conditional branch one that satisfies `C`, a `TBZ` one that satisfies `T`.
As with `Grew`, instance resolution carries it through a nest of emitters.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64MemCall Trjitt.Backend.TargetCfgSim
open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdCase Trjitt.Backend.Arm64ColdStepper.emitArm64ReloadGuestRegs
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64RefreshFrameTop
  Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush
  from Trjitt.Backend.Arm64ColdStepper

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- What a recorded word of kind `k` may aim at. -/
def Aim (C T : UInt32 → Prop) (N : Nat) (t : UInt32) (k : UInt8) : Prop :=
  t.toNat < N ∧ ((k = 0 ∨ k = 1 ∨ k = 5) ∨ ((k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7) ∧ C t) ∨ ((k = 8 ∨ k = 9) ∧ T t))

/-- `b'` was reached from `b` by emission whose branches aim at the given ids. -/
class Em (C T : UInt32 → Prop) (N : Nat) (b b' : CodeBuf) : Prop extends Grew b b' where
  new : b'.bytes.size < 2 ^ 32 → b.bytes.size % 4 = 0 → ∀ f ∈ b'.fixups.toList, f ∈ b.fixups.toList ∨
    (b.bytes.size ≤ f.1.toNat ∧ f.1.toNat % 4 = 0 ∧ f.1.toNat + 4 ≤ b'.bytes.size ∧ Aim C T N f.2.1 f.2.2)

section Class
variable {C T : UInt32 → Prop} {N : Nat}

theorem Em.trans {a b c : CodeBuf} (h1 : Em C T N a b) (h2 : Em C T N b c) : Em C T N a c where
  toGrew := h1.toGrew.trans h2.toGrew
  new hs ha f hf := by
    have l1 := h1.le; have l2 := h2.le
    rcases h2.new hs (h1.al ha) f hf with h | ⟨p1, p2, p3, p4⟩
    · rcases h1.new (by omega) ha f h with h | ⟨p1, p2, p3, p4⟩
      · exact .inl h
      · exact .inr ⟨p1, p2, by omega, p4⟩
    · exact .inr ⟨by omega, p2, p3, p4⟩

theorem Em.mono {C' T' : UInt32 → Prop} {N' : Nat} {a b : CodeBuf} (h : Em C T N a b) (hC : ∀ t, t.toNat < N → C t → C' t) (hT : ∀ t, T t → T' t) (hN : N ≤ N') : Em C' T' N' a b where
  toGrew := h.toGrew
  new hs ha f hf := by
    rcases h.new hs ha f hf with h | ⟨p1, p2, p3, p4, p5⟩
    · exact .inl h
    · exact .inr ⟨p1, p2, p3, by omega, p5.imp id (Or.imp (fun h => ⟨h.1, hC _ p4 h.2⟩) (fun h => ⟨h.1, hT _ h.2⟩))⟩

instance (priority := high) Em.refl (b : CodeBuf) : Em C T N b b := { toGrew := .refl b, new := fun _ _ _ h => .inl h }

theorem em_word (b : CodeBuf) (w : BitVec 32) : Em C T N b (b.emitArm64Word w) := { toGrew := grew_word b w, new := fun _ _ _ h => .inl h }

theorem em_fix (b : CodeBuf) (w : BitVec 32) {t : UInt32} {k : UInt8} (h : Aim C T N t k) : Em C T N b (emitFixupWord b w t k) where
  toGrew := grew_fix b w t k
  new hs ha f hf := by
    rw [emitFixupWord_size] at hs ⊢
    have e : (emitFixupWord b w t k).fixups.toList = b.fixups.toList ++ [(b.bytes.size.toUInt32, t, k)] := by
      simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE, CodeBuf.fixups]
    rw [e] at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact .inl hf
    · rw [List.mem_singleton.mp hf]
      dsimp only
      rw [small_id (by omega)]
      exact .inr ⟨Nat.le_refl _, ha, by omega, h⟩

/-- An id a `B` may name. -/
class Jmp (C : UInt32 → Prop) (N : Nat) (t : UInt32) : Prop where lt : t.toNat < N
/-- An id a conditional branch may name. -/
class Cnd (C : UInt32 → Prop) (N : Nat) (t : UInt32) : Prop extends Jmp C N t where ok : C t
/-- An id a conditional branch may name if `n` holds; otherwise a `B` goes there. -/
class Near (C : UInt32 → Prop) (N : Nat) (n : Bool) (t : UInt32) : Prop extends Jmp C N t where ok : n = true → C t

instance {n : Bool} {t : UInt32} [h : Cnd C N t] : Near C N n t := { toJmp := h.toJmp, ok := fun _ => h.ok }

/-- The ids an environment names. -/
class EnvOk (C : UInt32 → Prop) (N : Nat) (e : EmitEnv) : Prop where
  ep : ∀ t ∈ [e.epOk, e.epOoc, e.epDiv, e.epAv, e.epCallDepth, e.epInvalidCall, e.epOverrun, e.epSyscallAbort,
    e.helperLoadSlow, e.helperStoreSlow, e.helperSyscall, e.helperCalleeRet, e.helperCallx], t.toNat < N
  blk : ∀ pc, (e.pcToBlockId pc).toNat < N
  near : ∀ pc, e.isNearBlock (e.pcToBlockId pc) = true → C (e.pcToBlockId pc)
  stub : ∀ pc, ∀ t ∈ [e.divZeroStubOf pc, e.divOvfStubOf pc, e.avLoadStubOf pc, e.avStoreStubOf pc, e.callDepthStubOf pc, e.invalidCallOf pc, e.syscallAbortOf pc],
    t.toNat < N ∧ C t
  memCall : ∀ pc tid, e.memCallStubOf pc = some tid → tid.toNat < N

instance (priority := low) (e : EmitEnv) : EnvOk (fun _ => True) UInt32.size e where
  ep t _ := t.toNat_lt
  blk pc := (e.pcToBlockId pc).toNat_lt
  near _ _ := trivial
  stub _ t _ := ⟨t.toNat_lt, trivial⟩
  memCall _ tid _ := tid.toNat_lt

/-- The ids it holds near enough for a `TBZ`. -/
class BitOk (T : UInt32 → Prop) (e : EmitEnv) : Prop where bit : ∀ pc, e.bitNear (e.pcToBlockId pc) = true → T (e.pcToBlockId pc)

section Env
variable {e : EmitEnv} [h : EnvOk C N e]
include h
instance jmp_epOk : Jmp C N e.epOk := ⟨h.ep _ (by simp)⟩
instance jmp_epOoc : Jmp C N e.epOoc := ⟨h.ep _ (by simp)⟩
instance jmp_epDiv : Jmp C N e.epDiv := ⟨h.ep _ (by simp)⟩
instance jmp_epAv : Jmp C N e.epAv := ⟨h.ep _ (by simp)⟩
instance jmp_epCallDepth : Jmp C N e.epCallDepth := ⟨h.ep _ (by simp)⟩
instance jmp_epInvalidCall : Jmp C N e.epInvalidCall := ⟨h.ep _ (by simp)⟩
instance jmp_epOverrun : Jmp C N e.epOverrun := ⟨h.ep _ (by simp)⟩
instance jmp_epSyscallAbort : Jmp C N e.epSyscallAbort := ⟨h.ep _ (by simp)⟩
instance jmp_helperLoadSlow : Jmp C N e.helperLoadSlow := ⟨h.ep _ (by simp)⟩
instance jmp_helperStoreSlow : Jmp C N e.helperStoreSlow := ⟨h.ep _ (by simp)⟩
instance jmp_helperSyscall : Jmp C N e.helperSyscall := ⟨h.ep _ (by simp)⟩
instance jmp_helperCalleeRet : Jmp C N e.helperCalleeRet := ⟨h.ep _ (by simp)⟩
instance jmp_helperCallx : Jmp C N e.helperCallx := ⟨h.ep _ (by simp)⟩
instance jmp_blk (pc : Nat) : Jmp C N (e.pcToBlockId pc) := ⟨h.blk pc⟩
instance near_blk (pc : Nat) : Near C N (e.isNearBlock (e.pcToBlockId pc)) (e.pcToBlockId pc) := { lt := h.blk pc, ok := h.near pc }
instance cnd_divZeroStubOf (pc : Nat) : Cnd C N (e.divZeroStubOf pc) := { lt := (h.stub pc _ (by simp)).1, ok := (h.stub pc _ (by simp)).2 }
instance cnd_divOvfStubOf (pc : Nat) : Cnd C N (e.divOvfStubOf pc) := { lt := (h.stub pc _ (by simp)).1, ok := (h.stub pc _ (by simp)).2 }
instance cnd_avLoadStubOf (pc : Nat) : Cnd C N (e.avLoadStubOf pc) := { lt := (h.stub pc _ (by simp)).1, ok := (h.stub pc _ (by simp)).2 }
instance cnd_avStoreStubOf (pc : Nat) : Cnd C N (e.avStoreStubOf pc) := { lt := (h.stub pc _ (by simp)).1, ok := (h.stub pc _ (by simp)).2 }
instance cnd_callDepthStubOf (pc : Nat) : Cnd C N (e.callDepthStubOf pc) := { lt := (h.stub pc _ (by simp)).1, ok := (h.stub pc _ (by simp)).2 }
instance cnd_invalidCallOf (pc : Nat) : Cnd C N (e.invalidCallOf pc) := { lt := (h.stub pc _ (by simp)).1, ok := (h.stub pc _ (by simp)).2 }
instance cnd_syscallAbortOf (pc : Nat) : Cnd C N (e.syscallAbortOf pc) := { lt := (h.stub pc _ (by simp)).1, ok := (h.stub pc _ (by simp)).2 }
end Env
end Class

section Inst
variable {C T : UInt32 → Prop} {N : Nat} {a b : CodeBuf} [g : Em C T N a b]
include g

instance (w : BitVec 32) : Em C T N a (b.emitArm64Word w) := g.trans (em_word _ _)
theorem Em.fix (w : BitVec 32) {t : UInt32} {k : UInt8} (h : Aim C T N t k) : Em C T N a (emitFixupWord b w t k) := g.trans (em_fix _ _ h)
instance (w : BitVec 32) (t : UInt32) [h : Jmp C N t] : Em C T N a (emitFixupWord b w t fixupAdr21) := .fix _ ⟨h.lt, .inl (by decide)⟩
instance (t : UInt32) [h : Jmp C N t] : Em C T N a (emitBToTarget b t) := .fix _ ⟨h.lt, .inl (by decide)⟩
instance (t : UInt32) [h : Jmp C N t] : Em C T N a (emitBlToTarget b t) := .fix _ ⟨h.lt, .inl (by decide)⟩

theorem Em.byteArray {t : ByteArray} (h : t.size % 4 = 0) : Em C T N a (b.emitByteArray t) := g.trans { toGrew := Grew.byteArray h, new := fun _ _ _ h => .inl h }
end Inst

instance {C T : UInt32 → Prop} {N : Nat} {a b c : CodeBuf} {p : Prop} [Decidable p] [h1 : Em C T N a b] [h2 : Em C T N a c] : Em C T N a (if p then b else c) := by
  split <;> assumption

/-- Find the aims of an unfolded emitter: inference, or a case split first. -/
macro "em" : tactic => `(tactic| ((try dsimp only); repeat' (first | infer_instance | split)))

theorem em_arm64Words {C T : UInt32 → Prop} {N : Nat} (l : List (BitVec 32)) : ∀ b : CodeBuf, Em C T N b (b.emitArm64Words l) := by
  induction l with
  | nil => intro b; exact .refl b
  | cons w l ih => intro b; exact (em_word b w).trans (ih _)

section Inst
variable {C T : UInt32 → Prop} {N : Nat} {a b : CodeBuf} [g : Em C T N a b]
include g

instance (c : BitVec 4) (t : UInt32) (n : Bool) [h : Near C N n t] : Em C T N a (emitBcondToTarget b c t n) := by
  haveI := h.toJmp
  cases n
  · exact inferInstanceAs (Em C T N a (emitBToTarget (b.emitArm64Word _) t))
  · exact .fix _ ⟨h.lt, .inr (.inl ⟨by decide, h.ok rfl⟩)⟩
instance (c : BitVec 5) (t : UInt32) (n : Bool) [h : Near C N n t] : Em C T N a (emitCbzToTarget b c t n) := by
  haveI := h.toJmp
  cases n
  · exact inferInstanceAs (Em C T N a (emitBToTarget (b.emitArm64Word _) t))
  · exact .fix _ ⟨h.lt, .inr (.inl ⟨by decide, h.ok rfl⟩)⟩
instance (c : BitVec 5) (t : UInt32) [h : Near C N true t] : Em C T N a (emitCbz32ToTarget b c t) :=
  .fix _ ⟨h.lt, .inr (.inl ⟨by decide, h.ok rfl⟩)⟩
instance (c : BitVec 5) (t : UInt32) (n : Bool) [h : Near C N n t] : Em C T N a (emitCbnzToTarget b c t n) := by
  haveI := h.toJmp
  cases n
  · exact inferInstanceAs (Em C T N a (emitBToTarget (b.emitArm64Word _) t))
  · exact .fix _ ⟨h.lt, .inr (.inl ⟨by decide, h.ok rfl⟩)⟩
instance (w n : Bool) (r : BitVec 5) (t : UInt32) (z : Bool) [h : Near C N n t] : Em C T N a (emitZeroBranch b w z r t n) := by
  haveI := h.toJmp
  unfold emitZeroBranch
  cases w
  · simp only [Bool.false_eq_true, ite_false]; infer_instance
  · cases n
    · simp only [Bool.false_eq_true, ite_true, ite_false]; infer_instance
    · cases z <;> exact .fix _ ⟨h.lt, .inr (.inl ⟨by decide, h.ok rfl⟩)⟩

theorem Em.bit (n m : Bool) (r : BitVec 5) (t : UInt32) (h : t.toNat < N) (hT : m = true → T t) : Em C T N a (emitBitBranch b n r t m) := by
  unfold emitBitBranch
  cases m
  · haveI : Jmp C N t := ⟨h⟩
    simp only [Bool.false_eq_true, ite_false]; infer_instance
  · exact .fix _ ⟨h, .inr (.inr ⟨by cases n <;> decide, hT rfl⟩)⟩

instance (ws : List (BitVec 32)) : Em C T N a (b.emitArm64Words ws) := by
  induction ws generalizing b with
  | nil => exact g
  | cons w ws ih => exact ih

instance (rd : BitVec 5) (u : UInt64) : Em C T N a (emitMovImm64ToBuf b rd u) := by unfold emitMovImm64ToBuf; em
instance (rd rn : BitVec 5) (u : Int32) : Em C T N a (emitAddFarToBuf b rd rn u) := by unfold emitAddFarToBuf; em
instance (rd rn : BitVec 5) (u : Int32) : Em C T N a (emitAddImm64DeltaToBuf b rd rn u) := by unfold emitAddImm64DeltaToBuf; em
instance (v : Version) (o : AluOp) (d : Reg) (i : Int32) (x y : UInt32) [Cnd C N x] [Cnd C N y] : Em C T N a (emitAlu64ImmToBuf b v o d i x y) := by unfold emitAlu64ImmToBuf; em
instance (o : AluOp) (d r : Reg) (x y : UInt32) [Cnd C N x] [Cnd C N y] : Em C T N a (emitAlu64RegToBuf b o d r x y) := by unfold emitAlu64RegToBuf; em
instance (v : Version) (o : AluOp) (d : Reg) (i : Int32) (x y : UInt32) [Cnd C N x] [Cnd C N y] : Em C T N a (emitAlu32ImmToBuf b v o d i x y) := by unfold emitAlu32ImmToBuf; em
instance (v : Version) (o : AluOp) (d r : Reg) (x y : UInt32) [Cnd C N x] [Cnd C N y] : Em C T N a (emitAlu32RegToBuf b v o d r x y) := by unfold emitAlu32RegToBuf; em
instance (k : EndianKind) (d : Reg) : Em C T N a (emitEndianToBuf b k d) := by unfold emitEndianToBuf; em
instance (w : MemWidth) (d : Reg) (o : Int16) : Em C T N a (emitFastFrameLoadToBuf b w d o) := by unfold emitFastFrameLoadToBuf; em
instance (w : MemWidth) (d : Reg) (o : Int16) : Em C T N a (emitFastFrameStoreRegToBuf b w d o) := by unfold emitFastFrameStoreRegToBuf; em
instance (w : MemWidth) (o : Int16) (i : Int32) : Em C T N a (emitFastFrameStoreImmToBuf b w o i) := by unfold emitFastFrameStoreImmToBuf; em
instance (i : Int32) : Em C T N a (emitFrameBumpToBuf b i) := by unfold emitFrameBumpToBuf; em
instance (r : BitVec 5) (w : MemWidth) (d : BitVec 5) (n : Nat) : Em C T N a (emitFastWinLoadToBuf b r w d n) := by unfold emitFastWinLoadToBuf; em
instance (r : BitVec 5) (w : MemWidth) (d : BitVec 5) (n : Nat) : Em C T N a (emitFastWinStoreRegToBuf b r w d n) := by unfold emitFastWinStoreRegToBuf; em
instance (r : BitVec 5) (w : MemWidth) (n : Nat) (i : Int32) : Em C T N a (emitFastWinStoreImmToBuf b r w n i) := by unfold emitFastWinStoreImmToBuf; em
instance (c : BitVec 4) (x y : UInt8) : Em C T N a (emitCuDeltaToBuf b c x y) := by unfold emitCuDeltaToBuf; em
instance (t g : Nat) (i : BitVec 7) (c : Bool) (r : BitVec 5) : Em C T N a (emitArm64InitRegionSlot b t g i c r) := by unfold emitArm64InitRegionSlot; em
instance (t g : Nat) (i : BitVec 7) (c : Bool) (r : BitVec 5) : Em C T N a (emitRegionSlotWithLimit b t g i c r) := by unfold emitRegionSlotWithLimit; em
instance (v : Version) (c : AgaveConfig) (x y : Nat) (r : BitVec 5) : Em C T N a (emitArm64InitRegionTables b v c x y r) := by unfold emitArm64InitRegionTables; em
instance (v : Version) (c : AgaveConfig) : Em C T N a (emitCallFrameToBuf b v c) := by unfold emitCallFrameToBuf; em
instance (c : AgaveConfig) (t : UInt32) [Cnd C N t] : Em C T N a (emitCallDepthCheckToBuf b c t) := by unfold emitCallDepthCheckToBuf; em
instance (v : Version) (c : AgaveConfig) (t : UInt32) [Cnd C N t] : Em C T N a (emitCallPushToBuf b v c t) := by unfold emitCallPushToBuf; em
instance (t : UInt32) [Jmp C N t] : Em C T N a (emitMemCallRefuseTail b t) := by unfold emitMemCallRefuseTail; em
instance (t : UInt32) (k : X64MemCall.Key) [Jmp C N t] : Em C T N a (emitArm64MemCallStub b t k) := by unfold emitArm64MemCallStub; em
instance : Em C T N a (emitCalleeRetHelperToBuf b) := by unfold emitCalleeRetHelperToBuf; em
instance (c : JmpCond) (l r : BitVec 5) (m : Bool) (i : Int32) : Em C T N a (emitCmp64FlagsToBuf b c l m r i).1 := by unfold emitCmp64FlagsToBuf; em
instance (c : JmpCond) (l r : BitVec 5) (m : Bool) (i : Int32) : Em C T N a (emitCmp32FlagsToBuf b c l m r i).1 := by unfold emitCmp32FlagsToBuf; em
instance (w : Bool) (c : JmpCond) (d : Reg) (i : Int32) (t : UInt32) (n : Bool) [Near C N n t] : Em C T N a (emitImmJcc b w c d i t n) := by unfold emitImmJcc; em
instance (w m : Bool) (c : JmpCond) (d r : Reg) (i j : Int32) (t : UInt32) (n : Bool) [Near C N n t] : Em C T N a (emitFusedAndTest b w m c d r i j t n) := by unfold emitFusedAndTest; em
instance (f : Bool) : Em C T N a (biasFrame b f) := by unfold biasFrame; em
instance (v : Version) (c : AgaveConfig) (f : Bool) (t : UInt32) [Jmp C N t] : Em C T N a (emitPrologueToBuf b v c f t) := by unfold emitPrologueToBuf; em
instance (e : UInt32) (c : ExitCode) [Jmp C N e] : Em C T N a (emitEpEntry e b c) := by unfold emitEpEntry; em
instance (e o : UInt32) (pc : Nat) (z : Bool) [Jmp C N e] [Cnd C N o] : Em C T N a (emitStopEntry b e o pc z) := by unfold emitStopEntry; em
instance : Em C T N a (emitCommonEpilogueToBuf b) := by unfold emitCommonEpilogueToBuf; em
instance (v : Version) (c : AgaveConfig) (w : Bool) : Em C T N a (emitSlowMemHelperToBuf b v c w) := by unfold emitSlowMemHelperToBuf; em
instance (w : Bool) : Em C T N a (emitArm64ExtFast b w) := by unfold emitArm64ExtFast emitArm64ExtSearch emitArm64GuessTry; em
instance (l : List (BitVec 32)) : Em C T N a (b.emitArm64Words l) := g.trans (em_arm64Words l b)
instance (v : Version) (f : Bool) : Em C T N a (Arm64MemRoutine.emitMemFront b v f) := by unfold Arm64MemRoutine.emitMemFront; em
instance (v : Version) (c : AgaveConfig) : Em C T N a (emitSyscallHelperToBuf b v c) := by unfold emitSyscallHelperToBuf; em
instance (i t : UInt32) [Jmp C N t] : Em C T N a (emitArm64CompactIdxJump b i t) := by unfold emitArm64CompactIdxJump; em
instance (i t : UInt32) [Jmp C N i] [Jmp C N t] : Em C T N a (emitArm64FaultTableHelper b i t) := by unfold emitArm64FaultTableHelper; em
instance (i t : UInt32) [Jmp C N i] [Jmp C N t] : Em C T N a (emitArm64OocPureHelper b i t) := by unfold emitArm64OocPureHelper; em
instance (i t : UInt32) [Jmp C N i] [Jmp C N t] : Em C T N a (emitArm64ColdOocEntry b i t) := by unfold emitArm64ColdOocEntry; em
instance (i t : UInt32) [Jmp C N i] [Jmp C N t] : Em C T N a (emitArm64ColdDeoptEntry b i t) := by unfold emitArm64ColdDeoptEntry; em
instance (w : Bool) : Em C T N a (emitArm64ResolveWindowExtHelper b w) := by unfold emitArm64ResolveWindowExtHelper; em
instance (t : UInt32) [Jmp C N t] : Em C T N a (emitArm64ColdMidEntry b t) := by unfold emitArm64ColdMidEntry; em
instance (c : AgaveConfig) (n : Nat) (t k : UInt32) (o : UInt64) [Jmp C N t] [Jmp C N k] : Em C T N a (emitCallxHelperToBuf b c n t k o) := by unfold emitCallxHelperToBuf; em
instance (t k : UInt32) (o : UInt64) [Jmp C N t] [Jmp C N k] : Em C T N a (emitResolvePcHelperToBuf b t k o) := by unfold emitResolvePcHelperToBuf; em
instance : Em C T N a (emitArm64ReloadGuestRegs b) := by unfold emitArm64ReloadGuestRegs; em
instance (v : UInt32) : Em C T N a (b.emitU32LE v) := g.trans { toGrew := grew_word b v.toBitVec, new := fun _ _ _ h => .inl h }

instance (e : EmitEnv) (w : MemWidth) (d r : Reg) (o : Int16) (t : UInt32) [EnvOk C N e] [Cnd C N t] : Em C T N a (emitSlowLoadToBuf b e w d r o t) := by unfold emitSlowLoadToBuf; em
instance (e : EmitEnv) (w : MemWidth) (d r : Reg) (o : Int16) (t : UInt32) [EnvOk C N e] [Cnd C N t] : Em C T N a (emitSlowStoreRegToBuf b e w d r o t) := by unfold emitSlowStoreRegToBuf; em
instance (e : EmitEnv) (w : MemWidth) (d : Reg) (o : Int16) (i : Int32) (t : UInt32) [EnvOk C N e] [Cnd C N t] : Em C T N a (emitSlowStoreImmToBuf b e w d o i t) := by unfold emitSlowStoreImmToBuf; em
instance (e : EmitEnv) (h r : Nat) (c : ExitCode) (k l : UInt32) [EnvOk C N e] : Em C T N a (emitFaultStubToBuf b e h r c k l) := by unfold emitFaultStubToBuf; em
instance (t : UInt32) [Jmp C N t] (i : UInt32) : Em C T N a (emitArm64CompactDeoptStub b i t) := by unfold emitArm64CompactDeoptStub; em

theorem Em.header (c t : UInt32) (h : c > 0 → Cnd C N t) : Em C T N a (emitBlockHeaderToBuf b c t) := by
  unfold emitBlockHeaderToBuf
  dsimp only
  split
  · exact g
  · rename_i hc
    haveI := h (by
      refine UInt32.pos_iff_ne_zero.mpr fun e => hc ?_
      subst e; rfl)
    em

/-- Only the pubkey comparison branches. -/
theorem Em.macro (k : MacroKind) (x y p q r t : UInt8) (i j u : UInt32) (n : Bool) (h : k = .pubkeyEqBranch → Near C N n u) :
    Em C T N a (emitMacroToBuf b k x y p q r t i j u n) := by
  unfold emitMacroToBuf
  cases k
  case pubkeyEqBranch => haveI := h rfl; em
  all_goals em

instance (e : EmitEnv) (pc : Nat) (op : IrOpView) [hE : EnvOk C N e] [hT : BitOk T e] : Em C T N a (emitOpToBuf b e pc op) := by
  unfold emitOpToBuf
  cases op
  case callImm targetPc =>
    dsimp only
    split
    · em
    · cases hm : e.memCallStubOf pc with
      | none => em
      | some stubId =>
        haveI : Jmp C N stubId := ⟨hE.memCall pc stubId hm⟩
        em
  case macroOp k _ _ _ _ _ _ _ _ _ =>
    dsimp only
    exact .macro k _ _ _ _ _ _ _ _ _ _ (fun h => by subst h; exact (near_blk (e := e) _ : Near C N _ _))
  case fusedCmpBranch =>
    dsimp only
    split
    · exact .bit _ _ _ _ (jmp_blk (C := C) (e := e) _).lt (hT.bit _)
    · em
  all_goals em

end Inst

section Cold
variable {C T : UInt32 → Prop} {N : Nat}

theorem em_rungs : ∀ (l : List (Nat × Nat)) (b : CodeBuf), Em C T N b (emitRungsToBuf b l)
  | [], b => .refl b
  | _ :: l, b => Em.trans (by infer_instance) (em_rungs l _)

section
variable {a b : CodeBuf} [g : Em C T N a b]
include g
instance (l : List (Nat × Nat)) : Em C T N a (emitRungsToBuf b l) := g.trans (em_rungs l b)
instance (l : List (Nat × Nat)) (t : UInt32) [Jmp C N t] : Em C T N a (emitSettleToBuf b l t) := by unfold emitSettleToBuf; em
instance (x y : Nat) (l : List (Nat × Nat)) (t : UInt32) [Jmp C N t] : Em C T N a (emitPriceToBuf b x y l t) := by unfold emitPriceToBuf; em
instance (c pc : Nat) (t : UInt32) [Jmp C N t] : Em C T N a (emitPaidToBuf b c pc t) := by unfold emitPaidToBuf; em
instance (pc : Nat) (t : UInt32) [Jmp C N t] : Em C T N a (emitDoorToBuf b pc t) := by unfold emitDoorToBuf; em
instance (pc : Nat) (t : UInt32) [Jmp C N t] : Em C T N a (emitEmptyToBuf b pc t) := by unfold emitEmptyToBuf; em
instance (op : IrOpView) (pc : Nat) (t inv last : UInt32) [Jmp C N t] [Jmp C N inv] [Jmp C N last] : Em C T N a (emitLastToBuf b op pc t inv last) := by unfold emitLastToBuf; split <;> infer_instance
instance (c : Nat) : Em C T N a (emitRefundToBuf b c) := by unfold emitRefundToBuf; em
instance (d r : BitVec 5) (o : UInt64) (t : UInt32) (m : Nat) [Jmp C N t] : Em C T N a (emitKeyLoadToBuf b d r o t m) := by unfold emitKeyLoadToBuf; em
instance (x y : BitVec 5) (oa ob : UInt64) (ne : Bool) (pc : Nat) (t n l o v : UInt32) [Jmp C N t] [Jmp C N n] [Jmp C N l] [Jmp C N o] [Jmp C N v] :
    Em C T N a (emitKeyColdToBuf b x y oa ob ne pc t n l o v) := by unfold emitKeyColdToBuf; em
instance (ir : PackedIrProg) (e : EmitEnv) (pc : Nat) [EnvOk C N e] : Em C T N a (emitKeyToBuf b ir e pc) := by unfold emitKeyToBuf; split <;> infer_instance
instance (ir : PackedIrProg) (e : EmitEnv) (pc : Nat) (op : IrOpView) [EnvOk C N e] [BitOk T e] : Em C T N a (emitMeteredToBuf b ir e pc op) := by
  unfold emitMeteredToBuf
  cases op
  case macroOp => dsimp only; split <;> infer_instance
  all_goals infer_instance
end

variable (ir : PackedIrProg) (e : EmitEnv) [EnvOk C N e] [BitOk T e]

theorem em_run (h : UInt32) [Jmp C N h] (t : ChainSt) (pc stop r : Nat) : Em C T N t.buf (chainRun ir h t pc stop r).buf :=
  (inferInstance : Em C T N t.buf (emitArm64CompactDeoptStub t.buf t.count h))

theorem em_chainOoc (h next last : UInt32) [Jmp C N h] [Jmp C N next] [Jmp C N last] (stop : Nat) : ∀ (fuel pc : Nat) (t : ChainSt), Em C T N t.buf (chainOoc ir e h next last stop fuel pc t).buf
  | 0, _, t => (inferInstance : Em C T N t.buf (emitBToTarget t.buf next))
  | fuel + 1, pc, t => by
    unfold chainOoc
    dsimp only
    split
    · split
      · exact (inferInstance : Em C T N t.buf (emitKeyToBuf (emitDoorToBuf t.buf pc e.epOoc) ir e pc))
      split
      · exact (inferInstance : Em C T N t.buf (emitLastToBuf (emitDoorToBuf t.buf pc e.epOoc) (ir.getSlot pc) pc e.epOoc e.epInvalidCall last))
      · split
        · exact (em_run ir h t _ _ _).trans (em_chainOoc h next last stop fuel _ _)
        · exact Em.trans (inferInstance : Em C T N t.buf (emitMeteredToBuf (emitDoorToBuf t.buf pc e.epOoc) ir e pc (ir.getSlot pc))) (em_chainOoc h next last stop fuel _ { t with buf := emitMeteredToBuf (emitDoorToBuf t.buf pc e.epOoc) ir e pc (ir.getSlot pc) })
    · exact (inferInstance : Em C T N t.buf (emitBToTarget t.buf next))

theorem em_chainReplay (h r : UInt32) [Jmp C N h] [Jmp C N r] (stop : Nat) : ∀ (fuel pc owed : Nat) (t : ChainSt), Em C T N t.buf (chainReplay ir e h r stop fuel pc owed t).buf
  | 0, _, _, t => (inferInstance : Em C T N t.buf (emitBToTarget t.buf r))
  | fuel + 1, pc, owed, t => by
    unfold chainReplay
    dsimp only
    split
    · split
      · exact (inferInstance : Em C T N t.buf (emitKeyToBuf (emitRefundToBuf t.buf owed) ir e pc))
      split
      · exact (em_run ir h t _ _ _).trans (em_chainReplay h r stop fuel _ _ _)
      · exact Em.trans (inferInstance : Em C T N t.buf (emitOpToBuf t.buf e pc (ir.getSlot pc))) (em_chainReplay h r stop fuel _ _ { t with buf := emitOpToBuf t.buf e pc (ir.getSlot pc) })
    · exact (inferInstance : Em C T N t.buf (emitBToTarget t.buf r))
end Cold

#trjitt_verify_axioms em_chainOoc
#trjitt_verify_axioms em_chainReplay

end Trjitt.Backend.Arm64Driver
