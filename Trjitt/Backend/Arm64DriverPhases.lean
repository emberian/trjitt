import Trjitt.Backend.Arm64Emit
import Trjitt.Tactics.OpenPrivate

/-!
# The ARM64 driver, phase by phase

`compileArm64Body` is one function of 450 lines. Here every phase is a definition of its own and every loop
a recursion, so the cursor in front of each block, slot, stub and helper has a name. `body_phases` says that
the phases compose to the driver, for `Plain` programs: each block is one plain slice, no window is carried
over a block edge, and no two accesses are paired.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xCtx xCu)
open_private Trjitt.Backend.Arm64Emit.IdxRange Trjitt.Backend.Arm64Emit.IdxRange.mk
  Trjitt.Backend.Arm64Emit.IdxRange.forInLoop Trjitt.Backend.Arm64Emit.pushFaultTableEntry
  Trjitt.Backend.Arm64Emit.pushTableU32LE Trjitt.Backend.Arm64Emit.parallelIsland
  Trjitt.Backend.Arm64Emit.IslandHot Trjitt.Backend.Arm64Emit.IslandHot.mk from Trjitt.Backend.Arm64Emit

/-! ## Loops as recursion -/

/-- `g i, g (i + 1), …`, `n` times. -/
def loop {τ : Type} (g : Nat → τ → τ) : Nat → Nat → τ → τ
  | _, 0, t => t
  | i, n + 1, t => loop g (i + 1) n (g i t)

/-- A loop that always continues is `loop`, seen through a view `abs` of its state. -/
theorem forIn_loop {σ τ : Type} (abs : τ → σ) (g : Nat → τ → τ) {f : Nat → σ → Id (ForInStep σ)} {a b : Nat} {s0 : σ} (t0 : τ)
    (h0 : s0 = abs t0) (h : ∀ i t, a ≤ i → i < b → f i (abs t) = pure (.yield (abs (g i t)))) :
    (forIn (IdxRange.mk a b) s0 f : Id σ) = pure (abs (loop g a (b - a) t0)) := by
  subst h0
  show IdxRange.forInLoop a (b - a) (abs t0) f = _
  have key : ∀ n i t, a ≤ i → i + n ≤ b ∨ n = 0 → IdxRange.forInLoop i n (abs t) f = pure (abs (loop g i n t)) := by
    intro n
    induction n with
    | zero => intro i t _ _; rfl
    | succ n ih =>
      intro i t hi hb
      show (f i (abs t) >>= _) = _
      rw [h i t hi (by omega)]
      exact ih (i + 1) (g i t) (by omega) (by omega)
  exact key _ _ _ (Nat.le_refl _) (by omega)

/-- What a loop that always continues keeps. -/
theorem forIn_inv {σ : Type} (P : Nat → σ → Prop) {f : Nat → σ → Id (ForInStep σ)} {a b : Nat} {s0 : σ} {z : Id σ}
    (hz : (forIn (IdxRange.mk a b) s0 f : Id σ) = z) (hab : a ≤ b) (h0 : P a s0) (h : ∀ i s, a ≤ i → i < b → P i s → ∃ s', f i s = pure (.yield s') ∧ P (i + 1) s') :
    ∃ s, z = pure s ∧ P b s := by
  rw [← hz]
  show ∃ s, IdxRange.forInLoop a (b - a) s0 f = _ ∧ _
  have key : ∀ n i s, a ≤ i → i + n = b → P i s → ∃ t, IdxRange.forInLoop i n s f = pure t ∧ P b t := by
    intro n
    induction n with
    | zero => intro i s _ hb hp; exact ⟨s, rfl, by rw [← hb]; exact hp⟩
    | succ n ih =>
      intro i s hi hb hp
      obtain ⟨s', e, hp'⟩ := h i s hi (by omega) hp
      obtain ⟨t, e', ht⟩ := ih (i + 1) s' (by omega) (by omega) hp'
      refine ⟨t, ?_, ht⟩
      show (f i s >>= _) = _
      rw [e]
      exact e'
  exact key _ _ _ (Nat.le_refl _) (by omega) h0

theorem forIn_array {α σ τ : Type} (abs : τ → σ) (g : τ → α → τ) {f : α → σ → Id (ForInStep σ)} {xs : Array α} {s0 : σ} (t0 : τ)
    (h0 : s0 = abs t0) (h : ∀ x ∈ xs, ∀ t, f x (abs t) = pure (.yield (abs (g t x)))) :
    (forIn xs s0 f : Id σ) = pure (abs (xs.foldl g t0)) := by
  subst h0
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  have h : ∀ x ∈ xs.toList, ∀ t, f x (abs t) = pure (.yield (abs (g t x))) := fun x hx => h x (Array.mem_toList_iff.mp hx)
  generalize xs.toList = l at h
  induction l generalizing t0 with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h a (List.mem_cons_self ..)]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Islands -/

/-- Consecutive ranges of blocks from `a` to `b`. -/
inductive Chain : Nat → List Arm64Island → Nat → Prop where
  | nil (a : Nat) : Chain a [] a
  | cons {a b : Nat} {x : Arm64Island} {l : List Arm64Island} (h1 : x.startBlk = a) (h2 : a ≤ x.endBlk) (h : Chain x.endBlk l b) : Chain a (x :: l) b

theorem Chain.snoc {a b : Nat} {l : List Arm64Island} (h : Chain a l b) {x : Arm64Island} (h1 : x.startBlk = b) (h2 : b ≤ x.endBlk) :
    Chain a (l ++ [x]) x.endBlk := by
  induction h with
  | nil => exact .cons h1 h2 (.nil _)
  | cons h3 h4 _ ih => exact .cons h3 h4 (ih h1 h2)

theorem Chain.le {a b : Nat} {l : List Arm64Island} (h : Chain a l b) : a ≤ b ∧ ∀ x ∈ l, a ≤ x.startBlk ∧ x.startBlk ≤ x.endBlk ∧ x.endBlk ≤ b := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, fun _ h => (List.not_mem_nil h).elim⟩
  | cons h1 h2 _ ih =>
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := ih.2 y hy; omega

theorem parts_chain (ir : PackedIrProg) (plan : MachPlan) (env : EmitEnv) :
    Chain 0 (partitionIslands ir plan env).1.toList plan.blocks.size := by
  unfold partitionIslands
  extract_lets nB _ _ _ _ _ _
  generalize hz : (forIn (IdxRange.mk 0 nB) _ _ : Id _) = z
  obtain ⟨⟨islands, blk, bounds, start, words, id⟩, e, h1, h2⟩ := forIn_inv (P := fun i (s : Array Arm64Island × Array UInt32 × Array Nat × Nat × Nat × UInt32) =>
      Chain 0 s.1.toList s.2.2.2.1 ∧ s.2.2.2.1 ≤ i)
    hz (Nat.zero_le _) ⟨.nil 0, Nat.le_refl _⟩ (fun i s _ _ ⟨h1, h2⟩ => by
      obtain ⟨islands, blk, bounds, start, words, id⟩ := s
      dsimp only at h1 h2 ⊢
      split
      · refine ⟨_, rfl, ?_, Nat.le_succ _⟩
        dsimp only
        rw [Array.toList_push]
        exact h1.snoc (x := ⟨id, start, i⟩) rfl h2
      · exact ⟨_, rfl, h1, Nat.le_succ_of_le h2⟩)
  rw [e]
  dsimp only at h1 h2
  rw [Id.run_bind, Id.run_pure]
  dsimp only
  split
  · show Chain 0 (islands.push _).toList _
    rw [Array.toList_push]
    exact h1.snoc (x := ⟨id, start, nB⟩) rfl h2
  · rename_i h
    have h' : start = nB := by omega
    show Chain 0 islands.toList nB
    rw [← h']; exact h1

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

/-! ## Ids and the environment -/

/-- The `k`-th id behind the blocks: epilogues, helpers and tables. -/
def fid (k : UInt32) : UInt32 := plan.blocks.size.toUInt32 + k

/-- Block of each leader pc. -/
def pcMap : Array UInt32 :=
  loop (fun i arr => if plan.blocks[i]!.startPc.toNat < ir.numSlots then arr.set! plan.blocks[i]!.startPc.toNat i.toUInt32 else arr)
    0 (plan.blocks.size - 0) (Array.replicate ir.numSlots 0xFFFFFFFF)

def pcToBlk (pc : Nat) : UInt32 :=
  if pc < (pcMap ir plan).size then
    if (pcMap ir plan)[pc]! == 0xFFFFFFFF then fid plan 6 else (pcMap ir plan)[pc]!
  else fid plan 6

def baseEnv : EmitEnv := {
  ver := plan.version, cfg := plan.cfg, numSlots := ir.numSlots
  hasInternalCalls := plan.hasInternalCalls, hasSyscalls := plan.hasSyscalls
  hasCallReg := plan.hasCallReg
  epOk := fid plan 0, epOoc := fid plan 1, epDiv := fid plan 2, epAv := fid plan 3
  epCallDepth := fid plan 4, epInvalidCall := fid plan 5
  epOverrun := fid plan 6, epSyscallAbort := fid plan 7
  helperLoadSlow := fid plan 8, helperStoreSlow := fid plan 9
  helperSyscall := fid plan 10, helperCalleeRet := fid plan 11
  helperCallx := fid plan 12, pcTableTarget := fid plan 13
  pcToBlockId := pcToBlk ir plan, isNearBlock := fun _ => false
  divZeroStubOf := fun _ => fid plan 2, divOvfStubOf := fun _ => fid plan 2
  avLoadStubOf := fun _ => fid plan 3, avStoreStubOf := fun _ => fid plan 3
  callDepthStubOf := fun _ => fid plan 4, invalidCallOf := fun _ => fid plan 5
  syscallAbortOf := fun _ => fid plan 7, coldDeoptOf := fun _ => fid plan 6
  helperWinExtLoad := fid plan 15, helperWinExtStore := fid plan 16
  useWinExt := true, useIndexedWin := true
  isInvalidCallImm := fun tgt => tgt.toNat ≥ ir.numSlots || ir.getSlot tgt.toNat == .empty
}

/-- Descriptor index of each block. -/
def oocMap : Array UInt32 :=
  loop (fun i arr => if plan.coldOocDescs[i]!.blockId.toNat < plan.blocks.size then
      arr.set! plan.coldOocDescs[i]!.blockId.toNat i.toUInt32 else arr)
    0 (plan.coldOocDescs.size - 0) (Array.replicate plan.blocks.size 0xFFFFFFFF)

def descOf (bi : Nat) : ColdOocBlockDesc :=
  if bi < (oocMap plan).size && (oocMap plan)[bi]! != 0xFFFFFFFF then plan.coldOocDescs[(oocMap plan)[bi]!.toNat]!
  else { blockId := plan.blocks[bi]!.blockId, startPc := plan.blocks[bi]!.startPc, endPc := plan.blocks[bi]!.endPc,
         blockMaxCu := plan.blocks[bi]!.blockMaxCu }

abbrev parts : Array Arm64Island × Array UInt32 × Array Nat := partitionIslands ir plan (baseEnv ir plan)

/-- Block `tgt` is in the island, within reach of a `B.cond`. -/
def nearIn (isl : UInt32) (tgt : UInt32) : Bool :=
  tgt.toNat < (parts ir plan).2.1.size && (parts ir plan).2.1[tgt.toNat]! == isl

/-- The environment of a slot of block `bi`, with its own trap targets. -/
def slotEnv (isl : UInt32) (bi : Nat) (t : TrapTargets) : EmitEnv := {
  baseEnv ir plan with
  isNearBlock := nearIn ir plan isl
  bitNear := fun tgt => nearIn ir plan isl tgt &&
    (parts ir plan).2.2[max bi tgt.toNat + 1]! - (parts ir plan).2.2[min bi tgt.toNat]! < 8192
  divZeroStubOf := fun _ => t.divZero, divOvfStubOf := fun _ => t.divOvf
  avLoadStubOf := fun _ => t.avLoad, avStoreStubOf := fun _ => t.avStore
  callDepthStubOf := fun _ => t.callDepth, invalidCallOf := fun _ => t.invalidCall
  syscallAbortOf := fun _ => t.sysAbort
  coldDeoptOf := fun _ => fid plan 6 }

def coldEnv (isl : UInt32) : EmitEnv := { baseEnv ir plan with isNearBlock := nearIn ir plan isl }

/-! ## Slots -/

/-- The emitter in front of a slot: buffer, target table, the stubs queued so far, and where the block stands. -/
structure SlotSt where
  buf : CodeBuf
  offs : Array UInt32
  faults : Array QueuedFaultStub
  pc : Nat
  cu : Nat
  misses : Array QueuedWinMiss
  deopts : Array QueuedDeoptSlice
  /-- A window check for loads, or for stores, was emitted: the program needs that resolver. -/
  ld : Bool
  wr : Bool

/-- What a trap of the slot has used of the block's debit: a fused branch traps in its first half. -/
def trapUsed (op : IrOpView) (cu : Nat) : Nat :=
  match op with
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => cu + 1
  | _ => cu + machOpMaxCu op

/-- The trap targets of the slot at `t.pc`, the target table and the queue of stubs behind it. -/
def slotTraps (bmax : Nat) (t : SlotSt) : TrapTargets × Array UInt32 × Array QueuedFaultStub :=
  allocFaults (slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot t.pc)) t.pc
    (if bmax ≥ trapUsed (ir.getSlot t.pc) t.cu then bmax - trapUsed (ir.getSlot t.pc) t.cu else 0)
    (baseEnv ir plan).sharedTraps t.offs t.faults

/-- One slot of block `bi`, in a slice that ends at `stop`. Two adjacent 64-bit accesses share one word. -/
def slotNext (isl : UInt32) (bi stop : Nat) (_ : Nat) (t : SlotSt) : SlotSt :=
  if t.pc < stop then
    match selectPair64 ir (fixedFrame4K plan.version plan.cfg) t.pc stop (ir.getSlot t.pc) with
    | some pair => { t with
        buf := t.buf.emitArm64Word pair.word
        offs := (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1
        faults := (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.2
        pc := t.pc + 2
        cu := t.cu + machOpMaxCu (ir.getSlot t.pc) + 1 }
    | none => { t with
        buf := emitOpToBuf t.buf (slotEnv ir plan isl bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).1) t.pc (ir.getSlot t.pc)
        offs := (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1
        faults := (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.2
        pc := t.pc + opSlotStride (ir.getSlot t.pc)
        cu := t.cu + machOpMaxCu (ir.getSlot t.pc) }
  else t

/-! ## Slices -/

/-- One window check over the table at `tbl`: it leaves for the miss stub or falls through with the host pointer. The
    ids of the miss stub and of the word behind the check are the next two. -/
def guardAt (tbl : Nat) (deopt : UInt32) (t : SlotSt) (g : WindowGuardPlan) : SlotSt :=
  { t with
    buf := emitArm64IndexedWinGuard t.buf g tbl t.offs.size.toUInt32 true
    offs := ((t.offs.push 0).push 0).set! (t.offs.push 0).size.toUInt32.toNat
      (emitArm64IndexedWinGuard t.buf g tbl t.offs.size.toUInt32 true).bytes.size.toUInt32
    misses := t.misses.push { targetId := t.offs.size.toUInt32, deoptTarget := deopt, resumeAfterGuard := (t.offs.push 0).size.toUInt32, guard := g } }

def guardNext (deopt : UInt32) (t : SlotSt) (g : WindowGuardPlan) : SlotSt := guardAt (if g.writable then arm64WrWinTblOff else arm64RoWinTblOff) deopt t g

/-- The window checks in front of a slice. -/
def guardsOf : SliceKind → List WindowGuardPlan
  | .plain => []
  | .guarded1 g => [g]
  | .guarded2 g h => [g, h]

/-- Slice `k` of block `bi` as the driver emits it: the first takes its checks from the edge plan. -/
def sliceAt (bi k : Nat) : MachSlice :=
  if k == 0 then { plan.blocks[bi]!.slices[k]! with kind := (WindowEdges.plan ir plan.blocks)[bi]!.kind } else plan.blocks[bi]!.slices[k]!

/-- In front of the first slot of slice `k`, behind its checks. A slice with checks queues its cold replay. -/
def sliceHead (bi k : Nat) (t : SlotSt) : SlotSt :=
  let sl := sliceAt ir plan bi k
  let t0 : SlotSt := { t with offs := t.offs.push 0, pc := sl.startPc.toNat, cu := sl.cuConsumedBefore.toNat }
  if (guardsOf sl.kind).isEmpty then t0
  else (guardsOf sl.kind).foldl (guardNext (t.offs.push 0).size.toUInt32) { t0 with
    offs := (t.offs.push 0).push 0
    deopts := t.deopts.push { targetId := (t.offs.push 0).size.toUInt32, slice := sl, resumeTarget := t.offs.size.toUInt32, blockMaxCu := plan.blocks[bi]!.blockMaxCu.toNat }
    ld := t.ld || (guardsOf sl.kind).any (!·.writable)
    wr := t.wr || (guardsOf sl.kind).any (·.writable) }

/-- Behind the last slot of slice `k`. -/
def sliceSlots (isl : UInt32) (bi k : Nat) (t : SlotSt) : SlotSt :=
  loop (slotNext ir plan isl bi (sliceAt ir plan bi k).endPc.toNat) 0 ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat - 0) (sliceHead ir plan bi k t)

/-- Slice `k`, and the target its cold replay goes on from. -/
def sliceNext (isl : UInt32) (bi k : Nat) (t : SlotSt) : SlotSt :=
  { sliceSlots ir plan isl bi k t with
    offs := (sliceSlots ir plan isl bi k t).offs.set! t.offs.size.toUInt32.toNat (sliceSlots ir plan isl bi k t).buf.bytes.size.toUInt32 }

/-! ## Blocks -/

structure HotSt where
  buf : CodeBuf
  offs : Array UInt32
  ooc : Array (UInt32 × ColdOocBlockDesc)
  faults : Array QueuedFaultStub
  misses : Array QueuedWinMiss
  deopts : Array QueuedDeoptSlice
  ld : Bool
  wr : Bool

/-- The id of the out-of-compute stub of the block about to be emitted. -/
def oocTgt (t : HotSt) : UInt32 := t.offs.size.toUInt32

/-- Behind the header of block `bi`. -/
def blockHead (bi : Nat) (t : HotSt) : SlotSt where
  buf := emitBlockHeaderToBuf t.buf plan.blocks[bi]!.blockMaxCu (t.offs.set! bi t.buf.bytes.size.toUInt32).size.toUInt32
  offs := (t.offs.set! bi t.buf.bytes.size.toUInt32).push 0
  faults := t.faults
  pc := plan.blocks[bi]!.startPc.toNat
  cu := 0
  misses := t.misses
  deopts := t.deopts
  ld := t.ld
  wr := t.wr

/-- Behind the last slice of block `bi`. -/
def blockSlots (isl : UInt32) (bi : Nat) (t : HotSt) : SlotSt :=
  loop (sliceNext ir plan isl bi) 0 (plan.blocks[bi]!.slices.size - 0) (blockHead plan bi t)

/-- The jump at the end of an island. -/
def islandJump (last : Bool) (bi : Nat) (b : CodeBuf) : CodeBuf :=
  if last then
    if plan.blocks[bi]!.endPc.toNat ≥ ir.numSlots then emitBToTarget b (fid plan 6)
    else emitBToTarget b (pcToBlk ir plan plan.blocks[bi]!.endPc.toNat)
  else b

def blockNext (isl : UInt32) (stop : Nat) (bi : Nat) (t : HotSt) : HotSt where
  buf := islandJump ir plan (bi + 1 == stop) bi (blockSlots ir plan isl bi t).buf
  offs := (blockSlots ir plan isl bi t).offs
  ooc := if plan.blocks[bi]!.blockMaxCu > 0 then t.ooc.push ((t.offs.set! bi t.buf.bytes.size.toUInt32).size.toUInt32, descOf plan bi) else t.ooc
  faults := (blockSlots ir plan isl bi t).faults
  misses := (blockSlots ir plan isl bi t).misses
  deopts := (blockSlots ir plan isl bi t).deopts
  ld := (blockSlots ir plan isl bi t).ld
  wr := (blockSlots ir plan isl bi t).wr

def hot (isl : Arm64Island) (b : CodeBuf) (o : Array UInt32) : HotSt :=
  loop (blockNext ir plan isl.islandId isl.endBlk) isl.startBlk (isl.endBlk - isl.startBlk) ⟨b, o, #[], #[], #[], #[], false, false⟩

/-! ## Stubs -/

structure ColdSt where
  offs : Array UInt32
  buf : CodeBuf
  table : ByteArray
  count : UInt32
  pure : ByteArray
  pureN : UInt32
  step : ByteArray
  stepN : UInt32
  pool : ColdPool
  deopt : ByteArray
  deoptN : UInt32
  ld : Bool
  wr : Bool

/-- The out-of-compute stub of one block. -/
def oocNext (isl : UInt32) (t : ColdSt) (x : UInt32 × ColdOocBlockDesc) : ColdSt :=
  let offs := t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32
  let sp := x.2.startPc.toNat
  let ep := x.2.endPc.toNat
  let mcu := x.2.blockMaxCu.toNat
  if mcu ≤ 1 then
    { t with offs, buf := emitArm64CompactIdxJump t.buf t.count (fid plan 17)
             table := pushFaultTableEntry t.table sp mcu .outOfCompute 0 0, count := t.count + 1 }
  else if isPureSingleSlotBlock ir sp ep then
    { t with offs, buf := emitArm64CompactIdxJump t.buf t.pureN (fid plan 19)
             pure := pushTableU32LE (pushTableU32LE t.pure x.2.startPc) x.2.blockMaxCu, pureN := t.pureN + 1 }
  else
    let r := t.pool.appendAt ir sp ep mcu
    if r.2.2 then
      { t with offs, pool := r.1, buf := emitArm64CompactIdxJump t.buf t.stepN (fid plan 21)
               step := pushTableU32LE (pushTableU32LE (pushTableU32LE t.step r.2.1) x.2.startPc) x.2.blockMaxCu, stepN := t.stepN + 1 }
    else
      let c := allocColdFaults ir (coldEnv ir plan isl) sp ep 0 offs
      let f := emitFaultStubs (coldEnv ir plan isl) (fid plan 17) c.2.2
        (emitColdOocBlockToBuf t.buf ir ((coldEnv ir plan isl).withTraps sp c.1) x.2) c.2.1 t.table t.count
      { t with offs := f.2.1, pool := r.1, buf := f.1, table := f.2.2.1, count := f.2.2.2 }

/-- The miss stub of a window check: ask the resolver for the mapped accounts, then on behind the check or to the
    slice's cold replay. -/
def missNext (t : ColdSt) (x : QueuedWinMiss) : ColdSt :=
  let w := winRegOf x.guard.winSlot
  let b := emitCbzToTarget (t.buf.emitArm64Word (encodeLdr64 xTmp2 xCtx 34#12)) xTmp2 x.deoptTarget true
  let b := (emitMovImm64ToBuf (b.emitArm64Word (encodeMovReg64 xTmp1 w)) xTmp2 x.guard.span.toUInt64).emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
  let b := (emitBlToTarget b (if x.guard.writable then fid plan 16 else fid plan 15)).emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let b := (emitCbzToTarget b xTmp1 x.deoptTarget true).emitArm64Word (encodeMovReg64 w xTmp1)
  { t with offs := t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32, buf := emitBToTarget b x.resumeAfterGuard }

/-- The cold replay of one slice. -/
def deoptNext (isl : UInt32) (t : ColdSt) (x : QueuedDeoptSlice) : ColdSt :=
  let offs := t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32
  let sp := x.slice.startPc.toNat
  let ep := x.slice.endPc.toNat
  let stop := linearDeoptEnd ir sp ep
  let r := t.pool.appendAt ir sp stop 0
  if r.2.2 then
    let b := emitArm64CompactDeoptStub t.buf t.deoptN (fid plan 23)
    let b := if stop < ep then emitOpToBuf b (coldEnv ir plan isl) stop (ir.getSlot stop) else b
    { t with offs, pool := r.1, buf := emitBToTarget b x.resumeTarget, deoptN := t.deoptN + 1
             deopt := pushTableU32LE (pushTableU32LE (pushTableU32LE t.deopt r.2.1) x.slice.startPc)
               (if x.blockMaxCu ≥ x.slice.cuConsumedBefore.toNat then UInt32.ofNat (x.blockMaxCu - x.slice.cuConsumedBefore.toNat) else 0) }
  else
    let c := allocColdFaults ir (coldEnv ir plan isl) sp ep (x.blockMaxCu - x.slice.cuConsumedBefore.toNat) offs
    let f := emitFaultStubs (coldEnv ir plan isl) (fid plan 17) c.2.2
      (emitColdDeoptSliceToBuf t.buf ir ((coldEnv ir plan isl).withTraps sp c.1) x.slice x.resumeTarget) c.2.1 t.table t.count
    { t with offs := f.2.1, pool := r.1, buf := f.1, table := f.2.2.1, count := f.2.2.2 }

/-- One island: its blocks, their fault stubs, out-of-compute stubs, miss stubs and cold replays. -/
def islandNext (t : ColdSt) (isl : Arm64Island) : ColdSt :=
  let h := hot ir plan isl t.buf t.offs
  let f := emitFaultStubs (coldEnv ir plan isl.islandId) (fid plan 17) h.faults h.buf h.offs t.table t.count
  h.deopts.foldl (deoptNext ir plan isl.islandId) <| h.misses.foldl (missNext plan) <| h.ooc.foldl (oocNext ir plan isl.islandId)
    { t with buf := f.1, offs := f.2.1, table := f.2.2.1, count := f.2.2.2, ld := t.ld || h.ld, wr := t.wr || h.wr }

/-- The driver's first buffer. -/
def buf0 : CodeBuf where
  bytes := ByteArray.emptyWithCapacity (ir.numSlots * 16 + 1024)
  pcOffs := #[]
  fixupData := FixupSlab.emptyWithCapacity (plan.blocks.size * 3 + 64)

def entryTgt : UInt32 :=
  if plan.entryBlockId.toNat < plan.blocks.size then plan.entryBlockId else pcToBlk ir plan plan.entryPc.toNat

/-- Behind the prologue. -/
def start : ColdSt where
  offs := Array.replicate (plan.blocks.size + 29) 0
  buf := emitPrologueToBuf (buf0 ir plan) plan.version plan.cfg plan.hasInternalCalls (entryTgt ir plan)
  table := ByteArray.emptyWithCapacity 512
  count := 0
  pure := ByteArray.emptyWithCapacity 256
  pureN := 0
  step := ByteArray.emptyWithCapacity 256
  stepN := 0
  pool := ColdPool.init ir.numSlots
  deopt := ByteArray.emptyWithCapacity 256
  deoptN := 0
  ld := false
  wr := false

/-- Behind the last island. -/
def cold : ColdSt := (parts ir plan).1.foldl (islandNext ir plan) (start ir plan)

/-! ## Shared code -/

abbrev Cur := CodeBuf × Array UInt32

/-- Bind `id` here and emit `f`. -/
def put (id : UInt32) (f : CodeBuf → CodeBuf) (p : Cur) : Cur := (f p.1, p.2.set! id.toNat p.1.bytes.size.toUInt32)

def epilogues (p : Cur) : Cur :=
  let ep (code : ExitCode) (b : CodeBuf) := emitEpEntry (fid plan 14) b code
  let p := put (fid plan 5) (ep .invalidCallTarget) <| put (fid plan 4) (ep .callDepthExceeded) <|
    put (fid plan 3) (ep .accessViolation) <| put (fid plan 2) (ep .divByZeroOrOverflow) <|
    put (fid plan 1) (ep .outOfCompute) <| put (fid plan 0) (ep .ok) p
  let p := put (fid plan 6) (fun b => ep .executionOverrun
    ((emitBcondToTarget (((emitMovImm64ToBuf b xTmp1 (UInt64.ofNat ir.numSlots)).emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)).emitArm64Word
      (Arm64Emit.encodeCmpImm64 xCu 0#12)) Cond.le (fid plan 1) true).emitArm64Word (encodeSubImm64 xCu xCu 1#12))) p
  put (fid plan 14) emitCommonEpilogueToBuf (put (fid plan 7) (emitBToTarget · (fid plan 14)) p)

def loadHelper (p : Cur) : Cur :=
  put (fid plan 8) (fun b => emitSlowMemHelperToBuf (emitArm64ExtFast b false) plan.version plan.cfg false) p

def storeHelper (p : Cur) : Cur :=
  put (fid plan 9) (fun b => emitSlowMemHelperToBuf (emitArm64ExtFast b true) plan.version plan.cfg true) p

def syscallHelper (p : Cur) : Cur :=
  if plan.hasSyscalls then put (fid plan 10) (emitSyscallHelperToBuf · plan.version plan.cfg) p else p

def returnHelper (p : Cur) : Cur :=
  if plan.hasInternalCalls || plan.hasCallReg then put (fid plan 11) emitCalleeRetHelperToBuf p else p

/-- The resolver of windows in mapped accounts, for loads. -/
def winLoadHelper (h : Bool) (p : Cur) : Cur :=
  if h then put (fid plan 15) (fun b => emitArm64ResolveWindowExtHelper (emitArm64ExtFast b false) false) p else p

/-- The same for stores. -/
def winStoreHelper (h : Bool) (p : Cur) : Cur :=
  if h then put (fid plan 16) (fun b => emitArm64ResolveWindowExtHelper (emitArm64ExtFast b true) true) p else p

def faultTable (n : UInt32) (t : ByteArray) (p : Cur) : Cur :=
  if n > 0 then put (fid plan 18) (·.emitByteArray t) (put (fid plan 17) (emitArm64FaultTableHelper · (fid plan 18) (fid plan 14)) p) else p

def pureTable (n : UInt32) (t : ByteArray) (p : Cur) : Cur :=
  if n > 0 then put (fid plan 20) (·.emitByteArray t) (put (fid plan 19) (emitArm64OocPureHelper · (fid plan 20) (fid plan 1)) p) else p

def stepTable (n : UInt32) (t : ByteArray) (p : Cur) : Cur :=
  if n > 0 then put (fid plan 22) (·.emitByteArray t) (put (fid plan 21) (emitArm64ColdOocEntry · (fid plan 22) (fid plan 25)) p) else p

def deoptTable (n : UInt32) (t : ByteArray) (p : Cur) : Cur :=
  if n > 0 then put (fid plan 24) (·.emitByteArray t) (put (fid plan 23) (emitArm64ColdDeoptEntry · (fid plan 24) (fid plan 25)) p) else p

/-- The cold pool with the runs an indirect call can enter in the middle of a block, the index of the entry for
    empty slots, and those of the runs. -/
def midPool (pool : ColdPool) : ColdPool × UInt32 × Array UInt32 :=
  if plan.hasCallReg then pool.addMidEntries ir plan.callxTable else (pool, 0, #[])

/-- What the cold stepper needs to go on from the middle of a block. -/
def midCfg : Option Arm64ColdMidConfig :=
  if plan.hasCallReg then some {
    ver := plan.version, cfg := plan.cfg, numSlots := ir.numSlots, hasSyscalls := plan.hasSyscalls, helperResolvePc := fid plan 28
    helperCalleeRet := fid plan 11, helperSyscall := fid plan 10, epOk := fid plan 0, epCallDepth := fid plan 4, epInvalidCall := fid plan 5
    epOverrun := fid plan 6, epSyscallAbort := fid plan 7 }
  else none

/-- The cold stepper and its pool. -/
def stepper (n : UInt32) (pool : ColdPool) (p : Cur) : Cur :=
  if n > 0 || plan.hasCallReg then
    let q := emitArm64ColdStepperCore p.1 (p.2.set! (fid plan 25).toNat p.1.bytes.size.toUInt32) (fid plan 26) (fid plan 8) (fid plan 9)
      (fid plan 1) (fid plan 2) (fid plan 3) (midCfg ir plan) pool.words.size (fixedFrame4K ir.version plan.cfg)
    -- the next instruction must be word aligned
    if pool.refs.size % 4 == 2 then
      put (fid plan 26) (fun b => ((b.emitByteArray pool.words).emitByteArray pool.refs).emitU16LE 0) q
    else put (fid plan 26) (fun b => (b.emitByteArray pool.words).emitByteArray pool.refs) q
  else p

/-- The pc table's word for slot `pc`: the offset of the block that starts there, or a tagged index of the cold pool. -/
def pcWord (offs : Array UInt32) (empty : UInt32) (runs : Array UInt32) (pc : Nat) : UInt32 :=
  if pc < plan.callxTable.size then
    match plan.callxTable[pc]! with
    | .directLeader bid => if bid.toNat < offs.size then offs[bid.toNat]! else 0x80000000 ||| empty
    | .invalidTarget => 0x80000000 ||| empty
    | .coldMidBlock midPc _ => 0x80000000 ||| (if midPc.toNat < runs.size then runs[midPc.toNat]! else empty)
  else 0x80000000 ||| empty

/-- The resolvers of indirect calls and the pc table. -/
def callxTail (empty : UInt32) (runs : Array UInt32) (p : Cur) : Cur :=
  if plan.hasCallReg then
    let q := put (fid plan 27) (emitArm64ColdMidEntry · (fid plan 25)) p
    let off := (q.1.bytes.size + 4 * measureCallxHelperWords plan.cfg ir.numSlots + 4 * measureResolvePcHelperWords).toUInt64
    let r := put (fid plan 28) (emitResolvePcHelperToBuf · (fid plan 13) (fid plan 27) off)
      (put (fid plan 12) (emitCallxHelperToBuf · plan.cfg ir.numSlots (fid plan 13) (fid plan 27) off) q)
    let o := r.2.set! (fid plan 13).toNat r.1.bytes.size.toUInt32
    (loop (fun pc b => b.emitU32LE (pcWord plan o empty runs pc)) 0 (ir.numSlots - 0) r.1, o)
  else p

def helpers (p : Cur) : Cur :=
  returnHelper plan (syscallHelper plan (storeHelper plan (loadHelper plan (epilogues ir plan p))))

/-- How often the cold stepper is needed, as far as it matters. -/
def coldUses (t : ColdSt) : UInt32 := if t.stepN > 0 then t.stepN else t.deoptN

def finish (t : ColdSt) : Cur :=
  callxTail ir plan (midPool ir plan t.pool).2.1 (midPool ir plan t.pool).2.2 <| stepper ir plan (coldUses t) (midPool ir plan t.pool).1 <|
    deoptTable plan t.deoptN t.deopt <| stepTable plan t.stepN t.step <| pureTable plan t.pureN t.pure <| faultTable plan t.count t.table <|
    winStoreHelper plan t.wr <| winLoadHelper plan t.ld <| helpers ir plan (t.buf, t.offs)

/-- **The programs this file follows**: no window is carried over a block edge. -/
def NoShare : Prop := ∀ i, i < plan.blocks.size → (WindowEdges.plan ir plan.blocks)[i]!.reuseNext = false

/-- Programs whose blocks are one plain slice each, with no two accesses paired. -/
structure Plain : Prop where
  slice : ∀ i, i < plan.blocks.size → ∃ c, plan.blocks[i]!.slices = #[⟨plan.blocks[i]!.startPc, plan.blocks[i]!.endPc, 0, c, .plain⟩]
  edge  : ∀ i, i < plan.blocks.size → (WindowEdges.plan ir plan.blocks)[i]!.kind = .plain ∧ (WindowEdges.plan ir plan.blocks)[i]!.reuseNext = false
  pair  : ∀ i, i < plan.blocks.size → ∀ pc, pc < plan.blocks[i]!.endPc.toNat →
    selectPair64 ir (fixedFrame4K plan.version plan.cfg) pc plan.blocks[i]!.endPc.toNat (ir.getSlot pc) = none

theorem Plain.noShare {ir : PackedIrProg} {plan : MachPlan} (P : Plain ir plan) : NoShare ir plan := fun i hi => (P.edge i hi).2

end Phases

/-! ## The composition -/

theorem forIn_one {σ : Type} {f : Nat → σ → Id (ForInStep σ)} {b : Nat} {s0 : σ} (s1 : σ) (hb : b = 1) (h : f 0 s0 = pure (.yield s1)) :
    (forIn (IdxRange.mk 0 b) s0 f : Id σ) = pure s1 := by
  subst hb
  show IdxRange.forInLoop 0 1 s0 f = _
  unfold IdxRange.forInLoop
  rw [h]; rfl

theorem forIn_none {α σ : Type} (f : α → σ → Id (ForInStep σ)) (s : σ) : (forIn (#[] : Array α) s f : Id σ) = pure s := by
  rw [← Array.forIn_toList]; rfl

abbrev hotView (t : HotSt) : CodeBuf × Array UInt32 × Bool × Bool × Option UInt32 × Option UInt32 ×
    Array (UInt32 × ColdOocBlockDesc) × Array QueuedFaultStub × Array QueuedWinMiss × Array QueuedDeoptSlice :=
  (t.buf, t.offs, t.ld, t.wr, none, none, t.ooc, t.faults, t.misses, t.deopts)

abbrev sliceView (t : SlotSt) : CodeBuf × Array UInt32 × Bool × Bool × Option UInt32 × Option UInt32 ×
    Array QueuedFaultStub × Array QueuedWinMiss × Array QueuedDeoptSlice :=
  (t.buf, t.offs, t.ld, t.wr, none, none, t.faults, t.misses, t.deopts)

/-- No slot's words name the slice's cold replay. -/
theorem emitOp_cold (b : CodeBuf) (e : EmitEnv) (f : UInt32 → UInt32) (pc : Nat) (op : IrOpView) :
    emitOpToBuf b { e with coldDeoptOf := f } pc op = emitOpToBuf b e pc op := by
  cases op <;> rfl

theorem set_push {o : Array UInt32} {i : Nat} (v w : UInt32) (h : i < o.size) : (o.push w).set! i v = (o.set! i v).push w := by
  grind

section Head
variable {ir : PackedIrProg} {plan : MachPlan} {bi k : Nat} {u : SlotSt} {sl : MachSlice} (h : sliceAt ir plan bi k = sl)
include h

theorem sliceHead_plain (hk : sl.kind = .plain) : sliceHead ir plan bi k u = { u with offs := u.offs.push 0, pc := sl.startPc.toNat, cu := sl.cuConsumedBefore.toNat } := by
  unfold sliceHead
  rw [h]
  dsimp only
  rw [hk]
  rfl

/-- In front of the checks of a slice. -/
def checksFrom (plan : MachPlan) (bi : Nat) (sl : MachSlice) (u : SlotSt) : SlotSt := { u with
  offs := (u.offs.push 0).push 0
  pc := sl.startPc.toNat
  cu := sl.cuConsumedBefore.toNat
  deopts := u.deopts.push { targetId := (u.offs.push 0).size.toUInt32, slice := sl, resumeTarget := u.offs.size.toUInt32, blockMaxCu := plan.blocks[bi]!.blockMaxCu.toNat }
  ld := u.ld || (guardsOf sl.kind).any (!·.writable)
  wr := u.wr || (guardsOf sl.kind).any (·.writable) }

theorem sliceHead_checks (hk : (guardsOf sl.kind).isEmpty = false) :
    sliceHead ir plan bi k u = (guardsOf sl.kind).foldl (guardNext (u.offs.push 0).size.toUInt32) (checksFrom plan bi sl u) := by
  unfold sliceHead
  rw [h]
  dsimp only
  rw [hk]
  rfl

end Head

/-- The slots leave the queues of the window checks alone. -/
theorem slots_rest {ir : PackedIrProg} {plan : MachPlan} (isl : UInt32) (bi stop : Nat) : ∀ (n k : Nat) (t : SlotSt),
    (loop (slotNext ir plan isl bi stop) k n t).misses = t.misses ∧ (loop (slotNext ir plan isl bi stop) k n t).deopts = t.deopts ∧
    (loop (slotNext ir plan isl bi stop) k n t).ld = t.ld ∧ (loop (slotNext ir plan isl bi stop) k n t).wr = t.wr
  | 0, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, k, t => by
    have h := slots_rest (ir := ir) (plan := plan) isl bi stop n (k + 1) (slotNext ir plan isl bi stop k t)
    have e : (slotNext ir plan isl bi stop k t).misses = t.misses ∧ (slotNext ir plan isl bi stop k t).deopts = t.deopts ∧
        (slotNext ir plan isl bi stop k t).ld = t.ld ∧ (slotNext ir plan isl bi stop k t).wr = t.wr := by
      unfold slotNext
      split
      · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨h.1.trans e.1, h.2.1.trans e.2.1, h.2.2.1.trans e.2.2.1, h.2.2.2.trans e.2.2.2⟩

abbrev slotView (t : SlotSt) : CodeBuf × Array UInt32 × Array QueuedFaultStub × Nat × Nat := (t.buf, t.offs, t.faults, t.pc, t.cu)

abbrev oocView (t : ColdSt) := (t.offs, t.buf, t.table, t.count, t.pure, t.pureN, t.step, t.stepN, t.pool)

abbrev coldView (t : ColdSt) :=
  (t.offs, t.buf, t.ld, t.wr, t.table, t.count, t.pure, t.pureN, t.step, t.stepN, t.deopt, t.deoptN, t.pool)

abbrev missView (t : ColdSt) := (t.offs, t.buf)

abbrev deoptView (t : ColdSt) := (t.offs, t.buf, t.table, t.count, t.deopt, t.deoptN, t.pool)

/-- Which parts of the cold state the stubs leave alone. -/
theorem ooc_rest {ir : PackedIrProg} {plan : MachPlan} (isl : UInt32) (t : ColdSt) (x : UInt32 × ColdOocBlockDesc) :
    (oocNext ir plan isl t x).deopt = t.deopt ∧ (oocNext ir plan isl t x).deoptN = t.deoptN ∧ (oocNext ir plan isl t x).ld = t.ld ∧ (oocNext ir plan isl t x).wr = t.wr := by
  unfold oocNext
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem deopt_rest {ir : PackedIrProg} {plan : MachPlan} (isl : UInt32) (t : ColdSt) (x : QueuedDeoptSlice) :
    (deoptNext ir plan isl t x).pure = t.pure ∧ (deoptNext ir plan isl t x).pureN = t.pureN ∧ (deoptNext ir plan isl t x).step = t.step ∧
    (deoptNext ir plan isl t x).stepN = t.stepN ∧ (deoptNext ir plan isl t x).ld = t.ld ∧ (deoptNext ir plan isl t x).wr = t.wr := by
  unfold deoptNext
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A projection every step keeps, the fold keeps. -/
theorem fold_keeps {α σ β : Type} (f : σ → β) {g : σ → α → σ} (h : ∀ s x, f (g s x) = f s) : ∀ (l : Array α) (s : σ), f (l.foldl g s) = f s := by
  intro l s
  rw [← Array.foldl_toList]
  generalize l.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => exact (ih _).trans (h s x)

/-- The loop that writes the pc table. -/
theorem pc_loop (ir : PackedIrProg) (plan : MachPlan) (o : Array UInt32) (e : UInt32) (m : Array UInt32) (b0 : CodeBuf) {f : Nat → CodeBuf → Id (ForInStep CodeBuf)}
    (hf : ∀ pc b, f pc b = pure (.yield (b.emitU32LE (pcWord plan o e m pc)))) :
    (forIn (IdxRange.mk 0 ir.numSlots) b0 f : Id CodeBuf) = pure (loop (fun pc b => b.emitU32LE (pcWord plan o e m pc)) 0 (ir.numSlots - 0) b0) :=
  forIn_loop (abs := id) _ _ rfl (fun i t _ _ => hf i t)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- **The phases compose to the driver.** -/
theorem body_phases {ir : PackedIrProg} {plan : MachPlan} (P : NoShare ir plan) :
    compileArm64Body ir plan = finish ir plan (cold ir plan) := by
  unfold compileArm64Body compileArm64BodyWithWorkers
  dsimp (config := {zeta := false}) only
  extract_lets nBlks nSlots arr0 pcArr epBase epOk epOoc epDiv epAv epCallDepth epInvalid epOverrun epSys hLoad hStore hSys hCallee hCallx pcTable epCommon hWinL hWinS hFault tFault hPure tPure hOoc tOoc hDeopt tDeopt hStep tPool hMid hResolve dynBase pcTo benv
    arr1 oocArr offs0 alloc bufI gl tb0 fc0 op0 pool0 entry bufP edges nb0 oocs0 fs0 wm0 ds0 dt0 gs1 emitHot mid0 jp0 midCfg
  have hpc : pcArr = pcMap ir plan := by
    exact congrArg Id.run (forIn_loop (abs := id) _ _ rfl (fun i t _ _ => by dsimp only [id]; split <;> rfl))
  have hto : pcTo = pcToBlk ir plan := by funext pc; show _ = _; simp only [pcTo, hpc]; rfl
  have hB : benv = baseEnv ir plan := by simp only [benv, hto]; rfl
  clear_value benv pcTo pcArr
  subst hB hto hpc
  rw [show partitionIslands ir plan (baseEnv ir plan) = ((parts ir plan).1, (parts ir plan).2.1, (parts ir plan).2.2) from rfl]
  have hooc : oocArr = oocMap plan := by
    exact congrArg Id.run (forIn_loop (abs := id) _ _ rfl (fun i t _ _ => by dsimp only [id]; split <;> rfl))
  clear_value oocArr
  subst hooc
  have hHot : ∀ isl : Arm64Island, isl.endBlk ≤ plan.blocks.size → ∀ b o, emitHot isl ⟨isl.startBlk, isl.endBlk⟩ b o =
      IslandHot.mk (hot ir plan isl b o).buf (hot ir plan isl b o).offs (hot ir plan isl b o).ooc (hot ir plan isl b o).faults
        (hot ir plan isl b o).misses (hot ir plan isl b o).deopts (hot ir plan isl b o).ld (hot ir plan isl b o).wr := by
    intro isl hin b o
    dsimp only [emitHot]
    rw [forIn_loop hotView (blockNext ir plan isl.islandId isl.endBlk) ⟨b, o, #[], #[], #[], #[], false, false⟩ rfl ?_]
    · rfl
    intro bi t h1 h2
    have hre : edges[bi]!.reuseNext = false := P bi (by omega)
    dsimp only [hotView]
    rw [forIn_loop sliceView (sliceNext ir plan isl.islandId bi) (blockHead plan bi t) ?_ ?_]
    · unfold blockNext islandJump
      by_cases h1 : plan.blocks[bi]!.blockMaxCu > 0 <;> by_cases h2 : (bi + 1 == isl.endBlk) = true <;>
        by_cases h3 : plan.blocks[bi]!.endPc.toNat ≥ ir.numSlots <;> simp only [h1, h2, h3, ite_true, ite_false, nSlots] <;> rfl
    · rfl
    intro k u _ hk
    dsimp only [sliceView]
    -- the slots of a slice, from any point
    have slots : ∀ (v : SlotSt) (stop n : Nat) (cold : UInt32) (f : Nat → CodeBuf × Array UInt32 × Array QueuedFaultStub × Nat × Nat →
          Id (ForInStep (CodeBuf × Array UInt32 × Array QueuedFaultStub × Nat × Nat))),
        (∀ x w, f x (slotView w) = pure (.yield (slotView (slotNext ir plan isl.islandId bi stop x w)))) →
        (forIn (IdxRange.mk 0 n) (slotView v) f : Id _) = pure (slotView (loop (slotNext ir plan isl.islandId bi stop) 0 (n - 0) v)) :=
      fun v stop n cold f h => forIn_loop slotView _ v rfl fun i w _ _ => h i w
    generalize hsl : (if (k == 0) = true then { plan.blocks[bi]!.slices[k]! with kind := edges[bi]!.kind } else plan.blocks[bi]!.slices[k]! : MachSlice) = sl
    have hsl : sliceAt ir plan bi k = sl := hsl
    have e : sliceNext ir plan isl.islandId bi k u = { loop (slotNext ir plan isl.islandId bi sl.endPc.toNat) 0 (sl.endPc.toNat - sl.startPc.toNat - 0) (sliceHead ir plan bi k u) with
        offs := (loop (slotNext ir plan isl.islandId bi sl.endPc.toNat) 0 (sl.endPc.toNat - sl.startPc.toNat - 0) (sliceHead ir plan bi k u)).offs.set! u.offs.size.toUInt32.toNat
          (loop (slotNext ir plan isl.islandId bi sl.endPc.toNat) 0 (sl.endPc.toNat - sl.startPc.toNat - 0) (sliceHead ir plan bi k u)).buf.bytes.size.toUInt32 } := by
      unfold sliceNext sliceSlots; rw [hsl]
    have rest := slots_rest (ir := ir) (plan := plan) isl.islandId bi sl.endPc.toNat (sl.endPc.toNat - sl.startPc.toNat - 0) 0 (sliceHead ir plan bi k u)
    rw [e]
    dsimp only
    rw [rest.1, rest.2.1, rest.2.2.1, rest.2.2.2]
    clear e rest
    -- one slot of the driver is `slotNext`
    have one : ∀ (cold : UInt32) (stop x : Nat) (w : SlotSt), (if w.pc < stop then
        match selectPair64 ir (fixedFrame4K plan.version plan.cfg) w.pc stop (ir.getSlot w.pc) with
        | some pair => (pure (ForInStep.yield (w.buf.emitArm64Word pair.word, (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat w).2.1,
            (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat w).2.2, w.pc + 2, w.cu + machOpMaxCu (ir.getSlot w.pc) + 1)) : Id _)
        | none => pure (ForInStep.yield (emitOpToBuf w.buf { slotEnv ir plan isl.islandId bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat w).1 with
            coldDeoptOf := fun _ => cold } w.pc (ir.getSlot w.pc), (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat w).2.1,
            (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat w).2.2, w.pc + opSlotStride (ir.getSlot w.pc), w.cu + machOpMaxCu (ir.getSlot w.pc)))
        else pure (ForInStep.yield (slotView w))) = pure (.yield (slotView (slotNext ir plan isl.islandId bi stop x w))) := by
      intro cold stop x w
      unfold slotNext
      split
      · split
        · rfl
        · rw [emitOp_cold]
      · rfl
    obtain ⟨a, b, c, d, kd⟩ := sl
    cases kd with
    | plain =>
      rw [sliceHead_plain hsl rfl]
      by_cases hk0 : (k == 0) = true <;> simp only [hk0, hre, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
      all_goals
        refine (congrArg (fun z : Id _ => z >>= _) (slots { u with offs := u.offs.push 0, pc := a.toNat, cu := c.toNat } b.toNat _ 0 _ ?_)).trans ?_
        · exact one (fid plan 6) b.toNat
        · rfl
    | guarded1 g =>
      rw [sliceHead_checks hsl rfl]
      cases hw : g.writable <;> by_cases hk0 : (k == 0) = true <;>
        simp only [hk0, hre, hw, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
      all_goals
        simp only [guardsOf, List.foldl_cons, List.foldl_nil, guardNext, hw, Bool.false_eq_true, ite_true, ite_false]
      · refine (congrArg (fun z : Id _ => z >>= _) (slots (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded1 g⟩ u) g) b.toNat _ 0 _ ?_)).trans ?_
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (slots (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded1 g⟩ u) g) b.toNat _ 0 _ ?_)).trans ?_
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (slots (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded1 g⟩ u) g) b.toNat _ 0 _ ?_)).trans ?_
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (slots (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded1 g⟩ u) g) b.toNat _ 0 _ ?_)).trans ?_
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or]
          rfl
    | guarded2 g h =>
      rw [sliceHead_checks hsl rfl]
      -- the driver takes the four ids of two checks first, `guardAt` two at a time
      have two : ∀ (t v : Nat), ((emitArm64IndexedWinGuard (emitArm64IndexedWinGuard u.buf g t ((u.offs.push 0).push 0).size.toUInt32 true) h v
            ((((u.offs.push 0).push 0).push 0).push 0).size.toUInt32 true,
          ((((((u.offs.push 0).push 0).push 0).push 0).push 0).push 0 |>.set! (((u.offs.push 0).push 0).push 0).size.toUInt32.toNat
            (emitArm64IndexedWinGuard u.buf g t ((u.offs.push 0).push 0).size.toUInt32 true).bytes.size.toUInt32).set!
            (((((u.offs.push 0).push 0).push 0).push 0).push 0).size.toUInt32.toNat
            (emitArm64IndexedWinGuard (emitArm64IndexedWinGuard u.buf g t ((u.offs.push 0).push 0).size.toUInt32 true) h v
              ((((u.offs.push 0).push 0).push 0).push 0).size.toUInt32 true).bytes.size.toUInt32, u.faults, a.toNat, c.toNat) : CodeBuf × Array UInt32 × Array QueuedFaultStub × Nat × Nat) =
          slotView (guardAt v (u.offs.push 0).size.toUInt32 (guardAt t (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) := by
        intro t v
        have hi : ∀ o : Array UInt32, o.size.toUInt32.toNat ≤ o.size := fun o => Nat.mod_le _ _
        have h3 := hi (((u.offs.push 0).push 0).push 0)
        rw [set_push _ _ (Nat.lt_of_le_of_lt h3 (by simp only [Array.size_push]; omega)), set_push _ _ (Nat.lt_of_le_of_lt h3 (by simp only [Array.size_push]; omega))]
        simp only [slotView, guardAt, checksFrom, Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
      cases hw : g.writable <;> cases hv : h.writable <;> by_cases hk0 : (k == 0) = true <;>
        simp only [hk0, hre, hw, hv, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
      all_goals
        simp only [guardsOf, List.foldl_cons, List.foldl_nil, guardNext, hw, hv, Bool.false_eq_true, ite_true, ite_false]
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64RoWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
      · refine (congrArg (fun z : Id _ => z >>= _) (Eq.trans (congrArg (fun v => forIn (IdxRange.mk 0 _) v _) ?_) (slots (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (guardAt arm64WrWinTblOff (u.offs.push 0).size.toUInt32 (checksFrom plan bi ⟨a, b, c, d, .guarded2 g h⟩ u) g) h) b.toNat _ 0 _ ?_))).trans ?_
        · exact two _ _
        · exact one (u.offs.push 0).size.toUInt32 b.toNat
        · simp only [checksFrom, guardAt, guardsOf, List.any_cons, List.any_nil, hw, hv, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.or_assoc, alloc,
            Array.set!_eq_setIfInBounds, Array.size_push, Array.size_setIfInBounds]
          rfl
  -- islands
  have hw : ∀ isl : Arm64Island, isl.endBlk ≤ plan.blocks.size → ∀ (w : Nat) c b o, w = 0 → parallelIsland dynBase w isl c (emitHot isl) b o =
      IslandHot.mk (hot ir plan isl b o).buf (hot ir plan isl b o).offs (hot ir plan isl b o).ooc (hot ir plan isl b o).faults (hot ir plan isl b o).misses (hot ir plan isl b o).deopts (hot ir plan isl b o).ld (hot ir plan isl b o).wr := by
    intro isl h w c b o h0
    subst h0
    exact hHot isl h b o
  clear_value emitHot
  rw [forIn_array coldView (islandNext ir plan) (start ir plan) ?_ ?_]
  · rw [show Array.foldl (islandNext ir plan) (start ir plan) ((parts ir plan).1, (parts ir plan).2.1, (parts ir plan).2.2).1 = cold ir plan from rfl]
    generalize cold ir plan = t
    rw [Id.run_bind, Id.run_pure]
    dsimp (config := {zeta := false}) only [coldView]
    extract_lets o1 s1 b0 s2 g1 s3 g2 s4 tb1 s5 fc1 s6 pb1 s7 pn1 s8 sb1 s9 sn1 s10 db1 s11 dn1 pool1
      b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 jp
    have h1 : (b15, (b14.recordTarget (b13.recordTarget (b12.recordTarget (b11.recordTarget (b6.recordTarget (b5.recordTarget (b4.recordTarget (b3.recordTarget (b2.recordTarget (b1.recordTarget (b0.recordTarget o1 epOk).2 epOoc).2 epDiv).2 epAv).2 epCallDepth).2 epInvalid).2 epOverrun).2 epSys).2 epCommon).2 hLoad).2 hStore).2) = storeHelper plan (loadHelper plan (epilogues ir plan (t.buf, t.offs))) := by kernel_rfl
    have key : ∀ pool e m, (jp () pool e m).run = (callxTail ir plan e m (stepper ir plan (coldUses t) pool (deoptTable plan t.deoptN t.deopt (stepTable plan t.stepN t.step (pureTable plan t.pureN t.pure (faultTable plan t.count t.table (winStoreHelper plan t.wr (winLoadHelper plan t.ld (helpers ir plan (t.buf, t.offs)))))))))) := ?_
    · unfold finish midPool
      by_cases hcr : plan.hasCallReg = true
      · simp only [ite_eq_left hcr]; exact key _ _ _
      · simp only [ite_eq_right hcr]; exact key _ _ _
    intro pool e m
    unfold helpers
    rw [← h1]
    clear h1
    dsimp (config := {zeta := false}) only [jp, b16]
    generalize (b14.recordTarget (b13.recordTarget (b12.recordTarget (b11.recordTarget (b6.recordTarget (b5.recordTarget (b4.recordTarget (b3.recordTarget (b2.recordTarget (b1.recordTarget (b0.recordTarget o1 epOk).2 epOoc).2 epDiv).2 epAv).2 epCallDepth).2 epInvalid).2 epOverrun).2 epSys).2 epCommon).2 hLoad).2 hStore).2 = o
    clear_value b15
    generalize b15 = b
    have hm : midCfg = Arm64Driver.midCfg ir plan := rfl
    clear_value midCfg
    subst hm
    extract_lets j0 j1 j2 j3 j4 j5 j6 j7 j8
    have e0 : ∀ o b, j0 () o b = pure (callxTail ir plan e m (b, o)) := fun o b => by
      unfold callxTail put
      by_cases hcr : plan.hasCallReg = true
      · refine (ite_eq_left hcr).trans (Eq.trans ?_ (congrArg pure (ite_eq_left hcr).symm))
        exact congrArg (fun z : Id CodeBuf => (z >>= fun s => (pure (s, _) : Id (CodeBuf × Array UInt32)))) (pc_loop ir plan _ e m _ (fun pc b => rfl))
      · exact (ite_eq_right hcr).trans (congrArg pure (ite_eq_right hcr).symm)
    clear_value j0
    have e1 : ∀ o b, j1 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool (b, o)) := fun o b => by
      dsimp only [j1]
      simp only [e0]
      have hc : (decide (sn1 > 0) || decide (dn1 > 0) || plan.hasCallReg) = (decide (coldUses t > 0) || plan.hasCallReg) := by
        show (decide (t.stepN > 0) || decide (t.deoptN > 0) || _) = _
        unfold coldUses
        by_cases h : t.stepN > 0
        · rw [ite_eq_left h, decide_eq_true h, Bool.true_or]
        · rw [ite_eq_right h, decide_eq_false h, Bool.false_or]
      rw [hc]
      unfold stepper put fid
      simp only [CodeBuf.recordTarget_eq]
      by_cases h : (decide (coldUses t > 0) || plan.hasCallReg) = true
      · simp only [h, ↓reduceIte]
        by_cases h' : (pool.refs.size % 4 == 2) = true <;> simp only [h', ↓reduceIte, Bool.false_eq_true] <;> rfl
      · simp only [h, ↓reduceIte, Bool.false_eq_true]
    clear_value j1
    have e2 : ∀ o b, j2 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool <| deoptTable plan t.deoptN t.deopt (b, o)) := fun o b => by
      unfold deoptTable
      by_cases h : t.deoptN > 0
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e1 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e1 _ _)
    clear_value j2
    have e3 : ∀ o b, j3 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool <| deoptTable plan t.deoptN t.deopt <| stepTable plan t.stepN t.step (b, o)) := fun o b => by
      unfold stepTable
      by_cases h : t.stepN > 0
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e2 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e2 _ _)
    clear_value j3
    have e4 : ∀ o b, j4 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool <| deoptTable plan t.deoptN t.deopt <| stepTable plan t.stepN t.step <| pureTable plan t.pureN t.pure (b, o)) := fun o b => by
      unfold pureTable
      by_cases h : t.pureN > 0
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e3 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e3 _ _)
    clear_value j4
    have e5 : ∀ o b, j5 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool <| deoptTable plan t.deoptN t.deopt <| stepTable plan t.stepN t.step <| pureTable plan t.pureN t.pure <| faultTable plan t.count t.table (b, o)) := fun o b => by
      unfold faultTable
      by_cases h : t.count > 0
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e4 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e4 _ _)
    clear_value j5
    have e6 : ∀ o b, j6 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool <| deoptTable plan t.deoptN t.deopt <| stepTable plan t.stepN t.step <| pureTable plan t.pureN t.pure <| faultTable plan t.count t.table <| winStoreHelper plan t.wr (b, o)) := fun o b => by
      unfold winStoreHelper
      by_cases h : t.wr = true
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e5 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e5 _ _)
    clear_value j6
    have e7 : ∀ o b, j7 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool <| deoptTable plan t.deoptN t.deopt <| stepTable plan t.stepN t.step <| pureTable plan t.pureN t.pure <| faultTable plan t.count t.table <| winStoreHelper plan t.wr <| winLoadHelper plan t.ld (b, o)) := fun o b => by
      unfold winLoadHelper
      by_cases h : t.ld = true
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e6 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e6 _ _)
    clear_value j7
    have e8 : ∀ o b, j8 () o b = pure (callxTail ir plan e m <| stepper ir plan (coldUses t) pool <| deoptTable plan t.deoptN t.deopt <| stepTable plan t.stepN t.step <| pureTable plan t.pureN t.pure <| faultTable plan t.count t.table <| winStoreHelper plan t.wr <| winLoadHelper plan t.ld <| returnHelper plan (b, o)) := fun o b => by
      unfold returnHelper
      by_cases h : (plan.hasInternalCalls || plan.hasCallReg) = true
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e7 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e7 _ _)
    clear_value j8
    unfold syscallHelper
    by_cases h : plan.hasSyscalls = true
    · rw [ite_eq_left h, ite_eq_left h]; exact congrArg Id.run (e8 _ _)
    · rw [ite_eq_right h, ite_eq_right h]; exact congrArg Id.run (e8 _ _)
  · rfl
  · intro isl hi t
    dsimp only [coldView]
    have h1 : (decide (1 ≤ 1) || decide (nBlks < 512)) = true := rfl
    simp only [h1, ite_true, hw isl (((parts_chain ir plan _).le.2 isl (Array.mem_toList_iff.mpr hi)).2.2) 0 _ _ _ rfl]
    rw [forIn_array oocView (oocNext ir plan isl.islandId) { t with
      buf := (emitFaultStubs (coldEnv ir plan isl.islandId) (fid plan 17) (hot ir plan isl t.buf t.offs).faults (hot ir plan isl t.buf t.offs).buf (hot ir plan isl t.buf t.offs).offs t.table t.count).1
      offs := (emitFaultStubs (coldEnv ir plan isl.islandId) (fid plan 17) (hot ir plan isl t.buf t.offs).faults (hot ir plan isl t.buf t.offs).buf (hot ir plan isl t.buf t.offs).offs t.table t.count).2.1
      table := (emitFaultStubs (coldEnv ir plan isl.islandId) (fid plan 17) (hot ir plan isl t.buf t.offs).faults (hot ir plan isl t.buf t.offs).buf (hot ir plan isl t.buf t.offs).offs t.table t.count).2.2.1
      count := (emitFaultStubs (coldEnv ir plan isl.islandId) (fid plan 17) (hot ir plan isl t.buf t.offs).faults (hot ir plan isl t.buf t.offs).buf (hot ir plan isl t.buf t.offs).offs t.table t.count).2.2.2
      ld := t.ld || (hot ir plan isl t.buf t.offs).ld
      wr := t.wr || (hot ir plan isl t.buf t.offs).wr } ?_ ?_]
    · unfold islandNext
      dsimp only
      generalize hq : Array.foldl (oocNext ir plan isl.islandId) _ (hot ir plan isl t.buf t.offs).ooc = q
      have q1 : q.deopt = t.deopt := by rw [← hq]; exact fold_keeps (·.deopt) (fun s x => (ooc_rest _ s x).1) _ _
      have q2 : q.deoptN = t.deoptN := by rw [← hq]; exact fold_keeps (·.deoptN) (fun s x => (ooc_rest _ s x).2.1) _ _
      have q3 : q.ld = (t.ld || (hot ir plan isl t.buf t.offs).ld) := by rw [← hq]; exact fold_keeps (·.ld) (fun s x => (ooc_rest _ s x).2.2.1) _ _
      have q4 : q.wr = (t.wr || (hot ir plan isl t.buf t.offs).wr) := by rw [← hq]; exact fold_keeps (·.wr) (fun s x => (ooc_rest _ s x).2.2.2) _ _
      clear hq
      dsimp only [oocView]
      simp only [pure_bind]
      rw [forIn_array missView (missNext plan) q rfl (fun x _ u => rfl)]
      have r0 : ∀ {β : Type} (f : ColdSt → β) (_ : ∀ s x, f (missNext plan s x) = f s), f (Array.foldl (missNext plan) q (hot ir plan isl t.buf t.offs).misses) = f q := fun f hf => fold_keeps f hf _ _
      have r1 := r0 (·.table) (fun _ _ => rfl)
      have r2 := r0 (·.count) (fun _ _ => rfl)
      have r3 := r0 (·.deopt) (fun _ _ => rfl)
      have r4 := r0 (·.deoptN) (fun _ _ => rfl)
      have r5 := r0 (·.pool) (fun _ _ => rfl)
      have r6 := r0 (·.pure) (fun _ _ => rfl)
      have r7 := r0 (·.pureN) (fun _ _ => rfl)
      have r8 := r0 (·.step) (fun _ _ => rfl)
      have r9 := r0 (·.stepN) (fun _ _ => rfl)
      have r10 := r0 (·.ld) (fun _ _ => rfl)
      have r11 := r0 (·.wr) (fun _ _ => rfl)
      clear r0
      generalize Array.foldl (missNext plan) q (hot ir plan isl t.buf t.offs).misses = r at *
      simp only [pure_bind]
      rw [forIn_array deoptView (deoptNext ir plan isl.islandId) r (by dsimp only [deoptView]; rw [r1, r2, r3, r4, r5, q1, q2]) ?_]
      · have p0 : ∀ {β : Type} (f : ColdSt → β) (_ : ∀ s x, f (deoptNext ir plan isl.islandId s x) = f s), f (Array.foldl (deoptNext ir plan isl.islandId) r (hot ir plan isl t.buf t.offs).deopts) = f r := fun f hf => fold_keeps f hf _ _
        have p1 := p0 (·.pure) (fun s x => (deopt_rest _ s x).1)
        have p2 := p0 (·.pureN) (fun s x => (deopt_rest _ s x).2.1)
        have p3 := p0 (·.step) (fun s x => (deopt_rest _ s x).2.2.1)
        have p4 := p0 (·.stepN) (fun s x => (deopt_rest _ s x).2.2.2.1)
        have p5 := p0 (·.ld) (fun s x => (deopt_rest _ s x).2.2.2.2.1)
        have p6 := p0 (·.wr) (fun s x => (deopt_rest _ s x).2.2.2.2.2)
        simp only [pure_bind, deoptView, coldView]
        rw [p1, p2, p3, p4, p5, p6, r6, r7, r8, r9, r10, r11, q3, q4]
      · intro x _ u
        unfold deoptNext
        dsimp only [deoptView]
        split
        · split <;> rfl
        · rfl
    · rfl
    · intro x _ u
      unfold oocNext
      dsimp only [oocView]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      · rfl

#trjitt_verify_axioms body_phases

end Trjitt.Backend.Arm64Driver
