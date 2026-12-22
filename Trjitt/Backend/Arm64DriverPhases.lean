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
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xCtx xCu)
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

structure SlotSt where
  buf : CodeBuf
  offs : Array UInt32
  faults : Array QueuedFaultStub
  pc : Nat
  cu : Nat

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

def slotNext (isl : UInt32) (bi : Nat) (_ : Nat) (t : SlotSt) : SlotSt :=
  if t.pc < plan.blocks[bi]!.endPc.toNat then
    { buf := emitOpToBuf t.buf (slotEnv ir plan isl bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).1) t.pc (ir.getSlot t.pc)
      offs := (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1
      faults := (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.2
      pc := t.pc + opSlotStride (ir.getSlot t.pc)
      cu := t.cu + machOpMaxCu (ir.getSlot t.pc) }
  else t

/-! ## Blocks -/

structure HotSt where
  buf : CodeBuf
  offs : Array UInt32
  ooc : Array (UInt32 × ColdOocBlockDesc)
  faults : Array QueuedFaultStub

/-- The id of the out-of-compute stub of the block about to be emitted. -/
def oocTgt (t : HotSt) : UInt32 := t.offs.size.toUInt32

/-- Behind the header of block `bi`. -/
def blockHead (bi : Nat) (t : HotSt) : SlotSt where
  buf := emitBlockHeaderToBuf t.buf plan.blocks[bi]!.blockMaxCu (t.offs.set! bi t.buf.bytes.size.toUInt32).size.toUInt32
  offs := ((t.offs.set! bi t.buf.bytes.size.toUInt32).push 0).push 0
  faults := t.faults
  pc := plan.blocks[bi]!.startPc.toNat
  cu := 0

/-- Behind the last slot of block `bi`. -/
def blockSlots (isl : UInt32) (bi : Nat) (t : HotSt) : SlotSt :=
  loop (slotNext ir plan isl bi) 0 (plan.blocks[bi]!.endPc.toNat - plan.blocks[bi]!.startPc.toNat - 0) (blockHead plan bi t)

/-- The jump at the end of an island. -/
def islandJump (last : Bool) (bi : Nat) (b : CodeBuf) : CodeBuf :=
  if last then
    if plan.blocks[bi]!.endPc.toNat ≥ ir.numSlots then emitBToTarget b (fid plan 6)
    else emitBToTarget b (pcToBlk ir plan plan.blocks[bi]!.endPc.toNat)
  else b

def blockNext (isl : UInt32) (stop : Nat) (bi : Nat) (t : HotSt) : HotSt where
  buf := islandJump ir plan (bi + 1 == stop) bi (blockSlots ir plan isl bi t).buf
  offs := (blockSlots ir plan isl bi t).offs.set! ((t.offs.set! bi t.buf.bytes.size.toUInt32).push 0).size.toUInt32.toNat
    (blockSlots ir plan isl bi t).buf.bytes.size.toUInt32
  ooc := if plan.blocks[bi]!.blockMaxCu > 0 then t.ooc.push ((t.offs.set! bi t.buf.bytes.size.toUInt32).size.toUInt32, descOf plan bi) else t.ooc
  faults := (blockSlots ir plan isl bi t).faults

def hot (isl : Arm64Island) (b : CodeBuf) (o : Array UInt32) : HotSt :=
  loop (blockNext ir plan isl.islandId isl.endBlk) isl.startBlk (isl.endBlk - isl.startBlk) ⟨b, o, #[], #[]⟩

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

/-- One island: its blocks, their fault stubs, their out-of-compute stubs. -/
def islandNext (t : ColdSt) (isl : Arm64Island) : ColdSt :=
  let h := hot ir plan isl t.buf t.offs
  let f := emitFaultStubs (coldEnv ir plan isl.islandId) (fid plan 17) h.faults h.buf h.offs t.table t.count
  h.ooc.foldl (oocNext ir plan isl.islandId) { t with buf := f.1, offs := f.2.1, table := f.2.2.1, count := f.2.2.2 }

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

def faultTable (n : UInt32) (t : ByteArray) (p : Cur) : Cur :=
  if n > 0 then put (fid plan 18) (·.emitByteArray t) (put (fid plan 17) (emitArm64FaultTableHelper · (fid plan 18) (fid plan 14)) p) else p

def pureTable (n : UInt32) (t : ByteArray) (p : Cur) : Cur :=
  if n > 0 then put (fid plan 20) (·.emitByteArray t) (put (fid plan 19) (emitArm64OocPureHelper · (fid plan 20) (fid plan 1)) p) else p

def stepTable (n : UInt32) (t : ByteArray) (p : Cur) : Cur :=
  if n > 0 then put (fid plan 22) (·.emitByteArray t) (put (fid plan 21) (emitArm64ColdOocEntry · (fid plan 22) (fid plan 25)) p) else p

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

def finish (t : ColdSt) : Cur :=
  callxTail ir plan (midPool ir plan t.pool).2.1 (midPool ir plan t.pool).2.2 <| stepper ir plan t.stepN (midPool ir plan t.pool).1 (stepTable plan t.stepN t.step (pureTable plan t.pureN t.pure
    (faultTable plan t.count t.table (helpers ir plan (t.buf, t.offs)))))

/-- **The programs this file follows.** -/
structure Plain : Prop where
  slice : ∀ i, i < plan.blocks.size → ∃ c, plan.blocks[i]!.slices = #[⟨plan.blocks[i]!.startPc, plan.blocks[i]!.endPc, 0, c, .plain⟩]
  edge  : ∀ i, i < plan.blocks.size → (WindowEdges.plan ir plan.blocks)[i]!.kind = .plain ∧ (WindowEdges.plan ir plan.blocks)[i]!.reuseNext = false
  pair  : ∀ i, i < plan.blocks.size → ∀ pc, pc < plan.blocks[i]!.endPc.toNat →
    selectPair64 ir (fixedFrame4K plan.version plan.cfg) pc plan.blocks[i]!.endPc.toNat (ir.getSlot pc) = none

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
  (t.buf, t.offs, false, false, none, none, t.ooc, t.faults, #[], #[])

abbrev slotView (t : SlotSt) : CodeBuf × Array UInt32 × Array QueuedFaultStub × Nat × Nat := (t.buf, t.offs, t.faults, t.pc, t.cu)

abbrev oocView (t : ColdSt) := (t.offs, t.buf, t.table, t.count, t.pure, t.pureN, t.step, t.stepN, t.pool)

abbrev coldView (t : ColdSt) :=
  (t.offs, t.buf, false, false, t.table, t.count, t.pure, t.pureN, t.step, t.stepN, ByteArray.emptyWithCapacity 256, (0 : UInt32), t.pool)

/-- The loop that writes the pc table. -/
theorem pc_loop (ir : PackedIrProg) (plan : MachPlan) (o : Array UInt32) (e : UInt32) (m : Array UInt32) (b0 : CodeBuf) {f : Nat → CodeBuf → Id (ForInStep CodeBuf)}
    (hf : ∀ pc b, f pc b = pure (.yield (b.emitU32LE (pcWord plan o e m pc)))) :
    (forIn (IdxRange.mk 0 ir.numSlots) b0 f : Id CodeBuf) = pure (loop (fun pc b => b.emitU32LE (pcWord plan o e m pc)) 0 (ir.numSlots - 0) b0) :=
  forIn_loop (abs := id) _ _ rfl (fun i t _ _ => hf i t)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- **The phases compose to the driver.** -/
theorem body_phases {ir : PackedIrProg} {plan : MachPlan} (P : Plain ir plan) :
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
      IslandHot.mk (hot ir plan isl b o).buf (hot ir plan isl b o).offs (hot ir plan isl b o).ooc (hot ir plan isl b o).faults #[] #[] false false := by
    intro isl hin b o
    dsimp only [emitHot]
    rw [forIn_loop hotView (blockNext ir plan isl.islandId isl.endBlk) ⟨b, o, #[], #[]⟩ rfl ?_]
    · rfl
    intro bi t h1 h2
    obtain ⟨sl, hsl, e1, e2, e3, e4⟩ : ∃ sl, plan.blocks[bi]!.slices = #[sl] ∧ sl.startPc = plan.blocks[bi]!.startPc ∧
        sl.endPc = plan.blocks[bi]!.endPc ∧ sl.cuConsumedBefore = 0 ∧ sl.kind = .plain := by
      obtain ⟨c, h⟩ := P.slice bi (by omega)
      exact ⟨_, h, rfl, rfl, rfl, rfl⟩
    obtain ⟨hk, hre⟩ := P.edge bi (by omega)
    dsimp only [hotView]
    rw [hsl]
    have hz : (#[sl] : Array MachSlice).size = 1 := rfl
    have hg : (#[sl] : Array MachSlice)[0]! = sl := rfl
    rw [forIn_one ((blockSlots ir plan isl.islandId bi t).buf, (blockNext ir plan isl.islandId isl.endBlk bi t).offs, false, false, none, none,
      (blockSlots ir plan isl.islandId bi t).faults, #[], #[]) hz ?_]
    · unfold blockNext islandJump
      by_cases h1 : plan.blocks[bi]!.blockMaxCu > 0 <;> by_cases h2 : (bi + 1 == isl.endBlk) = true <;>
        by_cases h3 : plan.blocks[bi]!.endPc.toNat ≥ ir.numSlots <;> simp only [h1, h2, h3, ite_true, ite_false, nSlots] <;> rfl
    have h00 : ((0 : Nat) == 0) = true := rfl
    simp only [h00, ite_true, edges, hk, hre, nb0, hg, e1, e2, e3]
    rw [forIn_loop slotView (slotNext ir plan isl.islandId bi) (blockHead plan bi t) ?_ ?_]
    · simp only [Bool.and_false, Bool.false_eq_true, ite_false]
      rfl
    · rfl
    · intro _ u _ _
      simp only [slotView]
      unfold slotNext
      split
      · rename_i h
        simp only [P.pair bi (by omega) _ h]
        rfl
      · rfl
  -- islands
  have hw : ∀ isl : Arm64Island, isl.endBlk ≤ plan.blocks.size → ∀ (w : Nat) c b o, w = 0 → parallelIsland dynBase w isl c (emitHot isl) b o =
      IslandHot.mk (hot ir plan isl b o).buf (hot ir plan isl b o).offs (hot ir plan isl b o).ooc (hot ir plan isl b o).faults #[] #[] false false := by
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
    have key : ∀ pool e m, (jp () pool e m).run = (callxTail ir plan e m (stepper ir plan t.stepN pool (stepTable plan t.stepN t.step (pureTable plan t.pureN t.pure (faultTable plan t.count t.table (helpers ir plan (t.buf, t.offs))))))) := ?_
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
    have e1 : ∀ o b, j1 () o b = pure (callxTail ir plan e m <| stepper ir plan t.stepN pool (b, o)) := fun o b => by
      dsimp only [j1]
      simp only [e0]
      have hc : (decide (sn1 > 0) || decide (dn1 > 0) || plan.hasCallReg) = (decide (t.stepN > 0) || plan.hasCallReg) := by
        show (decide (t.stepN > 0) || false || _) = _; rw [Bool.or_false]
      rw [hc]
      unfold stepper put fid
      simp only [CodeBuf.recordTarget_eq]
      by_cases h : (decide (t.stepN > 0) || plan.hasCallReg) = true
      · simp only [h, ↓reduceIte]
        by_cases h' : (pool.refs.size % 4 == 2) = true <;> simp only [h', ↓reduceIte, Bool.false_eq_true] <;> rfl
      · simp only [h, ↓reduceIte, Bool.false_eq_true]
    clear_value j1
    have e2 : ∀ o b, j2 () o b = pure (callxTail ir plan e m <| stepper ir plan t.stepN pool (b, o)) := fun o b => (ite_eq_right (show ¬ ((0 : UInt32) > 0) by decide)).trans (e1 o b)
    clear_value j2
    have e3 : ∀ o b, j3 () o b = pure (callxTail ir plan e m <| stepper ir plan t.stepN pool (stepTable plan t.stepN t.step (b, o))) := fun o b => by
      unfold stepTable
      by_cases h : t.stepN > 0
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e2 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e2 _ _)
    clear_value j3
    have e4 : ∀ o b, j4 () o b = pure (callxTail ir plan e m <| stepper ir plan t.stepN pool (stepTable plan t.stepN t.step (pureTable plan t.pureN t.pure (b, o)))) := fun o b => by
      unfold pureTable
      by_cases h : t.pureN > 0
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e3 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e3 _ _)
    clear_value j4
    have e5 : ∀ o b, j5 () o b = pure (callxTail ir plan e m <| stepper ir plan t.stepN pool (stepTable plan t.stepN t.step (pureTable plan t.pureN t.pure
        (faultTable plan t.count t.table (b, o))))) := fun o b => by
      unfold faultTable
      by_cases h : t.count > 0
      · rw [ite_eq_left h]; exact (ite_eq_left h).trans (e4 _ _)
      · rw [ite_eq_right h]; exact (ite_eq_right h).trans (e4 _ _)
    clear_value j5
    have e6 : ∀ o b, j6 () o b = _ := fun o b => (ite_eq_right (show ¬ (false = true) by decide)).trans (e5 o b)
    clear_value j6
    have e7 : ∀ o b, j7 () o b = _ := fun o b => (ite_eq_right (show ¬ (false = true) by decide)).trans (e6 o b)
    clear_value j7
    have e8 : ∀ o b, j8 () o b = pure (callxTail ir plan e m <| stepper ir plan t.stepN pool (stepTable plan t.stepN t.step (pureTable plan t.pureN t.pure
        (faultTable plan t.count t.table (returnHelper plan (b, o)))))) := fun o b => by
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
      count := (emitFaultStubs (coldEnv ir plan isl.islandId) (fid plan 17) (hot ir plan isl t.buf t.offs).faults (hot ir plan isl t.buf t.offs).buf (hot ir plan isl t.buf t.offs).offs t.table t.count).2.2.2 } ?_ ?_]
    · simp only [forIn_none]
      rfl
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
