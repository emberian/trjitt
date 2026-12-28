import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64CertFlow
import Trjitt.Backend.X64ColdMacro
import Trjitt.Backend.X64ColdTakes

/-!
# A block with window slices, as a chain

A block of a compiled program is what the meter has at its head and then its slices. `Chain` lists what the slices emit: ordinary slots, and
items. An item is the access of a lone-access slice together with its stub call and its pointer save, the operations of a
guarded slice with their guards, or a frame access the vector plan emits with a register. `block_chain`: the slices of a block that passes `SlicesOk` are laid out as a chain
behind the head, and `blockTail` closes the block.
-/

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64SingletonExit
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64RunSlots Trjitt.Backend.FrameGuest Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ColdStepper Trjitt.Backend.X64OpSimDivMacro

/-! ## Slices as the block emits them -/

section Items
variable (ir : PackedIrProg) (plan : MachPlan) (i : Nat)

/-- The private label slice `sl` binds behind its checks: the first slice of a block takes the one the block in front jumps to. -/
def slBody (sl : MachSlice) : Option UInt32 :=
  if sl.startPc == ((drvInp plan).block i).startPc then (hot ir (drvInp plan) i).2 else none

/-- Where slice `sl` sends a guest whose windows are held: the first slice of a block may hand its checks to the next block. -/
def slRoute (sl : MachSlice) : Option (UInt32 × Meter.At) :=
  if sl.startPc == ((drvInp plan).block i).startPc then routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1 else none

/-- The labels of other blocks block `i` binds: its private one. -/
def bodyIds : List Nat := ((hot ir (drvInp plan) i).2.map UInt32.toNat).toList

theorem slBody_mem {sl : MachSlice} {id : UInt32} (h : slBody ir plan i sl = some id) : id.toNat ∈ bodyIds ir plan i := by
  unfold slBody at h
  split at h
  · unfold bodyIds; rw [h]; simp
  · cases h

/-- The private label of a block was allocated in the block in front. -/
theorem body_at {s : EmitState} (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (sl : MachSlice) :
    BodyAt (fixedIds ir (drvInp plan)) s (slBody ir plan i sl) := by
  intro id hid hS _
  unfold slBody at hid
  split at hid
  · have w1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (labelSt ir (drvInp plan) i) :=
      (walk_blockIn ir _ _ i _).trans (walk_labelSt ir _ i)
    have hz := w.size
    rw [mark_size] at hz
    exact ((hot_ok ir (drvInp plan) i).body id hid (w1.small (small_mark (w.small hS)))).mono (Nat.le_trans w1.size hz)
  · cases hid

/-- Slice `sl` of block `i`, emitted from `s`. -/
def emitSl (s : EmitState) (sl : MachSlice) : EmitState :=
  if sl.startPc == ((drvInp plan).block i).startPc then
    emitX64Slice ir (hotPlan (drvInp plan)) s ((drvInp plan).block i) { sl with kind := kindAt ir (drvInp plan) i } (meterAt ir plan i).paid
      (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))
  else emitX64Slice ir (hotPlan (drvInp plan)) s ((drvInp plan).block i) sl (meterAt ir plan i).paid (xmm := drvXmm ir (drvInp plan))

/-- Both arms are one. -/
theorem emitSl_eq (s : EmitState) (sl : MachSlice) :
    emitSl ir plan i s sl = emitX64Slice ir (hotPlan (drvInp plan)) s ((drvInp plan).block i)
      { sl with kind := slKind ir plan i sl } (meterAt ir plan i).paid (slBody ir plan i sl) (slRoute ir plan i sl) (drvXmm ir (drvInp plan)) := by
  unfold emitSl slKind slBody slRoute
  split <;> rfl

theorem walk_emitSl {s : EmitState} (h : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (sl : MachSlice) :
    Walk (fixedIds ir (drvInp plan)) s (emitSl ir plan i s sl) := by
  rw [emitSl_eq]
  exact walk_emitX64Slice ir _ _ _ _ _ _ _ _ (.refl _ _) (body_at ir plan i h sl)

/-- The state behind the stub call and the pointer save of a lone access. -/
def loneIn (s : EmitState) (sl : MachSlice) (g : WindowGuardPlan) : EmitState :=
  saveWindows ((s.stubFor (.singleton g.writable g.span)).1.withCb fun b =>
    loneSite b g sl.startPc
      ((meterAt ir plan i).paid - ((sl.cuConsumedBefore.toNat : Int) + 1))
      (s.stubFor (.singleton g.writable g.span)).2) (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat)

/-- **A lone-access slice.** -/
structure LoneOk (sl : MachSlice) (g : WindowGuardPlan) : Prop where
  /-- It shares its check with no other block. -/
  body  : slBody ir plan i sl = none
  route : slRoute ir plan i sl = none
  kind  : slKind ir plan i sl = .guarded1 g
  fresh : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm = 0
  save0 : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save0.toNat < 16
  save1 : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save1 = 0
  form  : (((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair.isEmpty &&
            loneHead ir sl.startPc.toNat sl.endPc.toNat) || sl.startPc.toNat + 1 == sl.endPc.toNat) = true
  fits  : X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g = true
  op    : ∃ out, LoneOp g (ir.getSlot sl.startPc.toNat) out
  /-- The saved pointer is a certificate. A store ends all others: the host may move a region to serve it. -/
  certs : ∀ c ∈ certsAt ir plan (sl.startPc.toNat + 1), c.keptBy (ir.getSlot sl.startPc.toNat) = true ∧ 7 ≤ c.reg.toNat ∧
    c ∈ behindGuards (hintAt ir plan sl.startPc.toNat) [g] (if g.writable then [] else certsAt ir plan sl.startPc.toNat)

/-- **A slice that hands its checks to the next block.** It ends in front of the conditional branch that ends its block. The guards `gs`
    outlive it, and cover those of the first slice of the next block, which keeps no window in a vector register. -/
structure EdgeOk (sl : MachSlice) (gs : List WindowGuardPlan) : Prop where
  jcc   : ∃ off, JccOp (ir.getSlot sl.endPc.toNat) off
  last  : sl.endPc.toNat + 1 = ((drvInp plan).block i).endPc.toNat
  cost  : sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat + 1 = ((drvInp plan).block i).blockMaxCu.toNat
  keeps : ∀ g ∈ gs, ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0
  next  : ((drvInp plan).block (i + 1)).startPc.toNat = ((drvInp plan).block i).endPc.toNat
  some  : ((drvInp plan).block (i + 1)).slices.isEmpty = false
  kind  : kindAt ir (drvInp plan) (i + 1) ≠ .plain
  covers : ∀ g ∈ guardsOf (kindAt ir (drvInp plan) (i + 1)), ∃ f ∈ gs, f.winSlot = g.winSlot ∧ f.baseReg = g.baseReg ∧
    f.minOff = g.minOff ∧ f.writable = g.writable ∧ g.span.toNat ≤ f.span.toNat
  light : ∀ g ∈ guardsOf (kindAt ir (drvInp plan) (i + 1)), spills ir ((drvInp plan).block (i + 1)).slices[0]! g = false

/-- Whether slice `sl` is one window access behind its own guard, and a plain rest. -/
def headOnly (sl : MachSlice) : Bool :=
  (slRoute ir plan i sl).isNone && (slBody ir plan i sl).isNone && (hintAt ir plan sl.startPc.toNat).repair.isEmpty &&
    loneHead ir sl.startPc.toNat sl.endPc.toNat

/-- The slot a guarded slice's guards serve up to: behind its only window access, or the end of the slice. -/
def guardStop (g1 : Option WindowGuardPlan) (sl : MachSlice) : Nat :=
  if g1.isNone && headOnly ir plan i sl then sl.startPc.toNat + 1 else sl.endPc.toNat

/-- The private label of the block, if the slice binds it. -/
def bodyMark (s : EmitState) : Option UInt32 → EmitState
  | none => s
  | some id => s.markTargetHere id

/-- The state the guards are emitted from: the replay label and the rejoin label are allocated. -/
abbrev armed (s : EmitState) : EmitState := s.allocTarget.1.allocTarget.1

/-- The first guard: a probe, or a pointer taken back from a vector register. `dt` is the label a guard that fails goes to. -/
def firstOut (s : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) (dt : UInt32) : EmitState :=
  if u.xmm == 0 then emitProbeSite s g spill dt else restoreWindow s g u spill dt

/-- The second guard, if there is one. -/
def secondOut (s : EmitState) (g1 : Option WindowGuardPlan) (u : X64Xmm.Use) (w0 w1 : Bool) (dt : UInt32) : EmitState :=
  match g1 with
  | none => s
  | some g => if u.xmm == 0 then emitProbeSite s g (spillOf w0 w1 g) dt else restoreWindow s g u (spillOf w0 w1 g) dt

/-- Whether the slice copies window 0 and window 1 for operations that use their registers as scratch. -/
def spillPair (s stop : Nat) (single : Bool) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) : Bool × Bool :=
  let sc := fun g : WindowGuardPlan => if g.winSlot == 0 then (sliceClobbersWinRegs ir s stop).1 else (sliceClobbersWinRegs ir s stop).2
  match g1 with
  | none =>
    let n := (!single && g0.clobbersHostReg) || sc g0
    (if g0.winSlot == 0 then n else false, if g0.winSlot == 1 then n else false)
  | some g =>
    let n0 := g0.clobbersHostReg || sc g0
    let n1 := g.clobbersHostReg || sc g
    ((g0.winSlot == 0 && n0) || (g.winSlot == 0 && n1), (g0.winSlot == 1 && n0) || (g.winSlot == 1 && n1))

section Parts
variable (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan)

/-- `spillPair` for slice `sl` of the program. -/
abbrev spillsOf : Bool × Bool :=
  spillPair ir sl.startPc.toNat (guardStop ir plan i g1 sl) (headOnly ir plan i sl) g0 g1

/-- The state behind the first guard. -/
def firstPart : EmitState :=
  firstOut (armed s) g0 (hintAt ir plan sl.startPc.toNat).first (spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g0)
    s.allocTarget.2

/-- The state behind the guards and the copies of their pointers. -/
def guardsPart : EmitState :=
  saveWindows (secondOut (firstPart ir plan i s sl g0 g1) g1 (hintAt ir plan sl.startPc.toNat).second (spillsOf ir plan i sl g0 g1).1
    (spillsOf ir plan i sl g0 g1).2 s.allocTarget.2) (hintAt ir plan sl.startPc.toNat)

/-- The state behind the operations. -/
def bodyPart : EmitState :=
  emitX64SliceBody ir (hotPlan (drvInp plan)) (bodyMark (guardsPart ir plan i s sl g0 g1) (slBody ir plan i sl)) sl.startPc.toNat (guardStop ir plan i g1 sl)
    (meterAt ir plan i).paid sl.cuConsumedBefore.toNat (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 false
    (drvXmm ir (drvInp plan))

/-- The state behind the way out of the slice for a guest whose windows are held, if it has one of its own. -/
def edgePart : EmitState := emitCoveredEdge ir (hotPlan (drvInp plan)) (bodyPart ir plan i s sl g0 g1) sl.endPc.toNat (slRoute ir plan i sl)

/-- The replay the slice queues. -/
def replayOf : ColdDeoptTask where
  targetId := s.allocTarget.2
  blockEndPc := ((drvInp plan).block i).endPc
  paid := (meterAt ir plan i).paid
  startPc := sl.startPc
  endPc := (guardStop ir plan i g1 sl).toUInt32
  cuConsumedBefore := sl.cuConsumedBefore
  rejoinTgt := s.allocTarget.1.allocTarget.2

/-- **What a guarded slice emits** up to the slot its guards serve. -/
def guardOut : EmitState :=
  ((edgePart ir plan i s sl g0 g1).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt (replayOf ir plan i s sl g1)

end Parts

/-- The certificates in front of slot `q` of a guarded slice, behind its guards. -/
def innerCerts (sl : MachSlice) (gs : List WindowGuardPlan) (q : Nat) : List Cert :=
  if q = sl.startPc.toNat then behindGuards (hintAt ir plan sl.startPc.toNat) gs (certsAt ir plan q) else certsAt ir plan q

/-- **The guards of a slice**: each probes its window or takes the pointer from a vector register a certificate speaks for. -/
structure HeadOk (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) : Prop where
  kind   : slKind ir plan i sl = match g1 with
    | none => .guarded1 g0
    | some g => .guarded2 g0 g
  differ : ∀ g, g1 = some g → g0.winSlot ≠ g.winSlot
  /-- A guard probes, or a certificate serves it. -/
  first  : (hintAt ir plan sl.startPc.toNat).first.xmm = 0 ∨
    Serves (certsAt ir plan sl.startPc.toNat) (hintAt ir plan sl.startPc.toNat).first g0
  second : ∀ g, g1 = some g → (hintAt ir plan sl.startPc.toNat).second.xmm = 0 ∨
    Serves (certsAt ir plan sl.startPc.toNat) (hintAt ir plan sl.startPc.toNat).second g
  /-- Pointers are copied to registers of their own, and only the pointers of its guards. -/
  save0  : (hintAt ir plan sl.startPc.toNat).save0 = 0 ∨ (7 ≤ (hintAt ir plan sl.startPc.toNat).save0.toNat ∧
    (hintAt ir plan sl.startPc.toNat).save0.toNat < 16) ∧ ∃ g ∈ guardPair g0 g1, g.winSlot = 0
  save1  : (hintAt ir plan sl.startPc.toNat).save1 = 0 ∨ (7 ≤ (hintAt ir plan sl.startPc.toNat).save1.toNat ∧
    (hintAt ir plan sl.startPc.toNat).save1.toNat < 16) ∧ ∃ g ∈ guardPair g0 g1, g.winSlot = 1
  apart  : (hintAt ir plan sl.startPc.toNat).save0 = 0 ∨
    (hintAt ir plan sl.startPc.toNat).save0 ≠ (hintAt ir plan sl.startPc.toNat).save1
  slot   : ∀ g ∈ guardPair g0 g1, g.winSlot = 0 ∨ g.winSlot = 1
  base   : ∀ g ∈ guardPair g0 g1, g.baseReg.toNat < 11
  span   : ∀ g ∈ guardPair g0 g1, 0 < g.span.toNat ∧ g.span.toNat < 2 ^ 31

/-- **A guarded slice.** Its guards `g0` and `g1` serve the slots up to `guardStop`. -/
structure GuardOk (fast : Bool) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) : Prop extends HeadOk ir plan i sl g0 g1 where
  /-- What it needs to hand its checks to the next block. -/
  edge   : slRoute ir plan i sl ≠ none → EdgeOk ir plan i sl (guardPair g0 g1)
  /-- A slice another block jumps into behind its guards counts on no vector register there. -/
  bare   : slBody ir plan i sl ≠ none → innerCerts ir plan sl (guardPair g0 g1) sl.startPc.toNat = []
  /-- A slice of one access and a plain rest pays one unit for the access. -/
  head   : g1 = none → headOnly ir plan i sl = true →
    (ir.getSlot sl.startPc.toNat).maxCu = 1
  /-- It is not emitted as a lone access. -/
  notFit : g1 = none → slBody ir plan i sl = none → slRoute ir plan i sl = none → (hintAt ir plan sl.startPc.toNat).first.xmm = 0 → guardStop ir plan i g1 sl = sl.startPc.toNat + 1 →
    X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g0 = false
  lt     : sl.startPc.toNat < guardStop ir plan i g1 sl
  le     : guardStop ir plan i g1 sl ≤ sl.endPc.toNat
  lands  : Strides ir sl.startPc.toNat (guardStop ir plan i g1 sl)
  ops    : ∀ q, Strides ir sl.startPc.toNat q → q < guardStop ir plan i g1 sl →
    Behind ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (guardPair g0 g1) q (ir.getSlot q) ∨
    MirrorOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (innerCerts ir plan sl (guardPair g0 g1) q) q (ir.getSlot q)
  /-- Only the last operation may write a window's base register. -/
  bases  : ∀ g ∈ guardPair g0 g1, ∀ q, Strides ir sl.startPc.toNat q → q + (ir.getSlot q).slotStride < guardStop ir plan i g1 sl →
    (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0
  /-- The emitter's scan of the slice sees every operation that uses a window register as scratch. -/
  scan   : ∀ q, Strides ir sl.startPc.toNat q → q < guardStop ir plan i g1 sl →
    ((opClobbersWinRegs (ir.getSlot q)).1 = true → (sliceClobbersWinRegs ir sl.startPc.toNat (guardStop ir plan i g1 sl)).1 = true) ∧
    ((opClobbersWinRegs (ir.getSlot q)).2 = true → (sliceClobbersWinRegs ir sl.startPc.toNat (guardStop ir plan i g1 sl)).2 = true)
  /-- The certificates go from slot to slot, and the repair behind a replay restores the last ones. -/
  passes : ∀ q, Strides ir sl.startPc.toNat q → q < guardStop ir plan i g1 sl →
    Passes (drvXmm ir (drvInp plan)) q (ir.getSlot q) (innerCerts ir plan sl (guardPair g0 g1) q)
      (innerCerts ir plan sl (guardPair g0 g1) (q + (ir.getSlot q).slotStride))
  mend   : ∀ c ∈ certsAt ir plan (guardStop ir plan i g1 sl), mended (hintAt ir plan sl.startPc.toNat) c = true ∧
    (7 ≤ c.reg.toNat ∧ c.reg.toNat < 16)
  repair : ∀ f ∈ (hintAt ir plan sl.startPc.toNat).repair, fast = true ∧ f.xmm.toNat < 16 ∧
    FrameGuest.frameFits ir.cfg.stackFrameSize .b8 f.off = true
  /-- Its replay, when a check fails: the shared stepper takes the slice, or the emitter wrote an unguarded copy of it. -/
  linear : linearDeoptEnd ir sl.startPc.toNat (guardStop ir plan i g1 sl) = guardStop ir plan i g1 sl
  replay : (X64ColdBroke.runTakes ir sl.startPc.toNat (guardStop ir plan i g1 sl) 0 = true ∧
      ∀ q, sl.startPc.toNat ≤ q → q < guardStop ir plan i g1 sl → X64ColdMacro.MacroIn ir (guardStop ir plan i g1 sl) q) ∨
    (X64ColdBroke.runTakes ir sl.startPc.toNat (guardStop ir plan i g1 sl) 0 = false ∧
      ∀ q, Strides ir sl.startPc.toNat q → q < guardStop ir plan i g1 sl → Pairless (ir.getSlot q) ∨ ∃ i t, X64ColdMacro.PairAt ir q i t)

/-- **A pubkey comparison behind the checks of its two keys.** It is all of its slice, and nothing jumps in behind the checks or hands them on.
    When a check fails its replay is the comparison again, with a check of its own at each load. -/
structure PubkeyOk (fast : Bool) (sl : MachSlice) (g0 g1 : WindowGuardPlan) : Prop extends HeadOk ir plan i sl g0 (some g1) where
  body   : slBody ir plan i sl = none
  route  : slRoute ir plan i sl = none
  op     : ∃ r2 r3 a0 a1, ir.getSlot sl.startPc.toNat = .macroOp .pubkeyEqBranch 16 0 0 g0.winSlot g1.winSlot r2 r3 a0 a1 ∧
    (∃ ws t off d, ir.getSlot (sl.startPc.toNat + 3) = .fastWinLoad ws .b8 t g0.baseReg off d ∧
      g0.minOff.toInt + ((a0 &&& 0xFFFF).toNat : Int) + 8 = off.toInt) ∧
    (∃ ws t off d, ir.getSlot (sl.startPc.toNat + 1) = .fastWinLoad ws .b8 t g1.baseReg off d ∧
      g1.minOff.toInt + ((a0 >>> 16).toNat : Int) = off.toInt) ∧
    (a0 &&& 0xFFFF).toNat + 32 ≤ g0.span.toNat ∧ (a0 >>> 16).toNat + 32 ≤ g1.span.toNat
  stop   : sl.endPc.toNat = sl.startPc.toNat + 16
  last   : sl.endPc.toNat = ((drvInp plan).block i).endPc.toNat
  /-- The semantics looks at no cached window. -/
  bare   : Trjitt.Backend.X64ColdMacro.Windowless ir
  /-- No certificate crosses it. -/
  certs  : certsAt ir plan sl.endPc.toNat = []
  repair : ∀ f ∈ (hintAt ir plan sl.startPc.toNat).repair, fast = true ∧ f.xmm.toNat < 16 ∧
    FrameGuest.frameFits ir.cfg.stackFrameSize .b8 f.off = true

/-- **A window item of block `i`**: what is emitted from `s` in front of slot `pc` with `cu` units of the block's debit used,
    up to the state, slot and use behind it. -/
inductive WinItem (fast : Bool) : EmitState → Nat → Nat → EmitState → Nat → Nat → Prop
  | lone (s : EmitState) (sl : MachSlice) (g : WindowGuardPlan) (h : LoneOk ir plan i sl g) :
      WinItem fast s sl.startPc.toNat sl.cuConsumedBefore.toNat
        (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false sl.startPc.toNat
          sl.cuConsumedBefore.toNat (loneIn ir plan i s sl g))
        (sl.startPc.toNat + 1) (sl.cuConsumedBefore.toNat + 1)
  | guarded (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) (h : GuardOk ir plan i fast sl g0 g1) :
      WinItem fast s sl.startPc.toNat sl.cuConsumedBefore.toNat (guardOut ir plan i s sl g0 g1) (guardStop ir plan i g1 sl)
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl))
  | pubkey (s : EmitState) (sl : MachSlice) (g0 g1 : WindowGuardPlan) (h : PubkeyOk ir plan i fast sl g0 g1) :
      WinItem fast s sl.startPc.toNat sl.cuConsumedBefore.toNat (guardOut ir plan i s sl g0 (some g1)) sl.endPc.toNat
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)
  | mirror (s : EmitState) (pc cu : Nat)
      (h : MirrorOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certsAt ir plan pc) pc (ir.getSlot pc))
      (hp : Passes (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) (certsAt ir plan pc) (certsAt ir plan (pc + 1))) :
      WinItem fast s pc cu (mirrorOut (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) s) (pc + 1) (cu + 1)

end Items

theorem lone_meta {gd : WindowGuardPlan} {op : IrOpView} {out : CodeBuf → CodeBuf} (h : LoneOp gd op out) :
    op.slotStride = 1 ∧ op.slotSpan = 1 ∧ op.maxCu = 1 ∧ Falls op := by
  cases h <;> exact ⟨rfl, rfl, rfl, trivial⟩

section Facts
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool} {s s' : EmitState} {pc cu pc' cu' : Nat}

instance walk_loneIn {B : Nat} {s0 : EmitState} (s : EmitState) (sl : MachSlice) (g : WindowGuardPlan) [Walk B s0 s] :
    Walk B s0 (loneIn ir plan i s sl g) := by
  unfold loneIn loneSite; infer_instance

instance walk_firstOut {B : Nat} {s0 : EmitState} (s : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) (dt : UInt32)
    [Walk B s0 s] : Walk B s0 (firstOut s g u spill dt) := by unfold firstOut; split <;> infer_instance
instance walk_secondOut {B : Nat} {s0 : EmitState} (s : EmitState) (g1 : Option WindowGuardPlan) (u : X64Xmm.Use) (w0 w1 : Bool) (dt : UInt32)
    [Walk B s0 s] : Walk B s0 (secondOut s g1 u w0 w1 dt) := by
  unfold secondOut; cases g1 <;> dsimp only <;> (try split) <;> infer_instance
instance walk_guardsPart {B : Nat} {s0 : EmitState} (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan)
    [Walk B s0 s] : Walk B s0 (guardsPart ir plan i s sl g0 g1) := by unfold guardsPart firstPart; infer_instance

/-- Binding the private label is a step of the emission. -/
theorem walk_bodyMark {s : EmitState} (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (sl : MachSlice) :
    Walk (fixedIds ir (drvInp plan)) s (bodyMark s (slBody ir plan i sl)) := by
  have hb := body_at ir plan i w sl
  cases e : slBody ir plan i sl with
  | none => exact .refl _ _
  | some id =>
    haveI := (⟨hb id e⟩ : DynAt (fixedIds ir (drvInp plan)) s id).all
    exact (inferInstance : Walk (fixedIds ir (drvInp plan)) s (s.markTargetHere id))

/-- From behind the guards to behind the operations. -/
theorem walk_bodyPart {s : EmitState} (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) : Walk (fixedIds ir (drvInp plan)) (guardsPart ir plan i s sl g0 g1) (bodyPart ir plan i s sl g0 g1) := by
  haveI := walk_bodyMark (w.trans (inferInstance : Walk _ s (guardsPart ir plan i s sl g0 g1))) sl
  unfold bodyPart; infer_instance

instance walk_edgePart (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) :
    Walk (fixedIds ir (drvInp plan)) (bodyPart ir plan i s sl g0 g1) (edgePart ir plan i s sl g0 g1) := by unfold edgePart; infer_instance

/-- What a guarded slice emits extends the emission. -/
theorem walk_guardOut {s : EmitState} (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) : Walk (fixedIds ir (drvInp plan)) s (guardOut ir plan i s sl g0 g1) := by
  have hb := body_at ir plan i (w.trans (inferInstance : Walk _ s (guardsPart ir plan i s sl g0 g1))) sl
  unfold guardOut replayOf edgePart bodyPart
  cases e : slBody ir plan i sl with
  | none =>
    unfold bodyMark guardsPart firstPart firstOut secondOut
    cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance
  | some id =>
    haveI := (⟨(body_at ir plan i w sl) id e⟩ : DynAt (fixedIds ir (drvInp plan)) s id).all
    unfold bodyMark guardsPart firstPart firstOut secondOut
    cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance

/-- An item extends the emission. -/
theorem WinItem.from (h : WinItem ir plan i fast s pc cu s' pc' cu')
    (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) : Walk (fixedIds ir (drvInp plan)) s s' := by
  cases h with
  | guarded sl g0 g1 h => exact walk_guardOut w sl g0 g1
  | pubkey sl g0 g1 h => exact walk_guardOut w sl g0 (some g1)
  | _ => infer_instance

/-- Both kinds of slot of a guarded slice are ordinary to the guest. -/
theorem slice_plain {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {cs : List Cert} {pc : Nat} {op : IrOpView}
    (h : Behind ir fast F xmm gs pc op ∨ MirrorOp fast F xmm cs pc op) : ∃ xm, Behind ir fast F xm gs pc op :=
  h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, .inl (h.plain (ir := ir) gs)⟩

/-- The last operation of a walk. -/
theorem last_of {a b : Nat} (h : Strides ir a b) (hlt : a < b) : ∃ q, Strides ir a q ∧ q < b ∧ b = q + (ir.getSlot q).slotStride := by
  induction h with
  | refl => omega
  | @step a b hr ih =>
    have hp := (ir.getSlot a).slotStride_pos
    by_cases he : a + (ir.getSlot a).slotStride = b
    · exact ⟨a, .refl _, hlt, he.symm⟩
    · have := hr.le
      obtain ⟨q, h1, h2, h3⟩ := ih (by omega)
      exact ⟨q, .step h1, h2, h3⟩

/-- Where an item ends: a walk away, and its last operation hands on to the next one. -/
theorem WinItem.span (h : WinItem ir plan i fast s pc cu s' pc' cu') :
    pc < pc' ∧ cu ≤ cu' ∧ Strides ir pc pc' ∧ (∃ q, Strides ir pc q ∧ q < pc' ∧ pc' = q + (ir.getSlot q).slotStride ∧
      Falls (ir.getSlot q)) ∧ ∀ q, Strides ir pc q → q < pc' → (ir.getSlot q).slotStride = (ir.getSlot q).slotSpan := by
  cases h with
  | lone sl g h =>
    obtain ⟨out, ho⟩ := h.op
    obtain ⟨m1, m2, -, m4⟩ := lone_meta ho
    refine ⟨by omega, by omega, .step (by rw [m1]; exact .refl _), ⟨_, .refl _, by omega, by rw [m1], m4⟩, fun q hq hlt => ?_⟩
    cases hq with
    | refl => rw [m1, m2]
    | step hq => have := hq.le; rw [m1] at this; omega
  | guarded sl g0 g1 h =>
    obtain ⟨q, h1, h2, h3⟩ := last_of h.lands h.lt
    exact ⟨h.lt, by omega, h.lands, ⟨q, h1, h2, h3, (slice_plain (h.ops q h1 h2)).elim fun _ h => (behind_meta h).2.2⟩,
      fun q hq hlt => (slice_plain (h.ops q hq hlt)).elim fun _ h => (behind_meta h).1⟩
  | pubkey sl g0 g1 h =>
    obtain ⟨_, _, _, _, e, -⟩ := h.op
    have hst := h.stop
    have e1 : (ir.getSlot sl.startPc.toNat).slotStride = 16 := by rw [e]; rfl
    refine ⟨by omega, by omega, .step (by rw [e1, hst]; exact .refl _), ⟨_, .refl _, by omega, by rw [e1]; exact hst, by rw [e]; trivial⟩, fun q hq hlt => ?_⟩
    cases hq with
    | refl => rw [e]; rfl
    | step hq => have := hq.le; rw [e1] at this; omega
  | mirror =>
    rename_i h hp
    obtain ⟨m1, m2, -, m4⟩ := h.meta
    refine ⟨by omega, by omega, .step (by rw [m1]; exact .refl _), ⟨_, .refl _, by omega, by rw [m1], m4⟩, fun q hq hlt => ?_⟩
    cases hq with
    | refl => rw [m1, m2]
    | step hq => have := hq.le; rw [m1] at this; omega

end Facts

/-! ## The chain -/

/-- **What a block emits behind its debit**: slots of `Q` and window items, from state `s` in front of slot `pc` with `cu` units
    used, to state `e` in front of `pcE` with `cuE` used. The final index records whether a
    redirected conditional has consumed the tail. Only an ordinary prefix can be extended. -/
inductive Chain (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (fast : Bool) (Q : Nat → IrOpView → Prop) :
    EmitState → Nat → Nat → EmitState → Nat → Nat → Bool → Prop
  | nil (s : EmitState) (pc cu : Nat) : Chain ir plan i fast Q s pc cu s pc cu false
  | inverted {s : EmitState} {pc cu : Nat} (sel : invertedPc ir plan i = some pc)
      (hq : Q pc (ir.getSlot pc)) (hlt : pc < ir.numSlots) :
      Chain ir plan i fast Q s pc cu (invertedOut ir plan i pc cu s)
        ((drvInp plan).block i).endPc.toNat (cu + opCuMax (ir.getSlot pc)) true
  | slot {inv : Bool} {s e : EmitState} {pc cu pcE cuE : Nat} (hE : pc < ((drvInp plan).block i).endPc.toNat) (hq : Q pc (ir.getSlot pc))
      (hlt : pc < ir.numSlots)
      (hr : Chain ir plan i fast Q (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s
        (some ((drvInp plan).block i).startPc.toNat))
        (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc)) e pcE cuE inv) : Chain ir plan i fast Q s pc cu e pcE cuE inv
  | item {inv : Bool} {s s' e : EmitState} {pc cu pc' cu' pcE cuE : Nat} (hE : pc' ≤ ((drvInp plan).block i).endPc.toNat)
      (h : WinItem ir plan i fast s pc cu s' pc' cu') (hr : Chain ir plan i fast Q s' pc' cu' e pcE cuE inv) :
      Chain ir plan i fast Q s pc cu e pcE cuE inv

section ChainFacts
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool} {Q : Nat → IrOpView → Prop}
  {s e : EmitState} {pc cu pcE cuE : Nat} {inv : Bool}

theorem Chain.append (h : Chain ir plan i fast Q s pc cu e pcE cuE false) :
    ∀ {e' : EmitState} {pcE' cuE' : Nat}, Chain ir plan i fast Q e pcE cuE e' pcE' cuE' inv →
      Chain ir plan i fast Q s pc cu e' pcE' cuE' inv := by
  generalize he : false = dir at h
  induction h with
  | nil => exact fun h => h
  | inverted => contradiction
  | slot hE hq hlt _ ih => exact fun h => .slot hE hq hlt (ih he h)
  | item hE hi _ ih => exact fun h => .item hE hi (ih he h)

theorem Chain.walk (h : Chain ir plan i fast Q s pc cu e pcE cuE inv) (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) :
    Walk (fixedIds ir (drvInp plan)) s e := by
  induction h with
  | nil => exact Walk.refl _ _
  | inverted => infer_instance
  | slot _ _ _ _ ih => exact (inferInstance : Walk _ _ (slotOut _ _ _ _ _ _ _ _ _)).trans (ih inferInstance)
  | item _ hi _ ih => exact (hi.from w).trans (ih (w.trans (hi.from w)))

theorem Chain.cu_le (h : Chain ir plan i fast Q s pc cu e pcE cuE inv) : cu ≤ cuE := by
  induction h with
  | nil => exact Nat.le_refl _
  | inverted => omega
  | slot _ _ _ _ ih => omega
  | item _ hi _ ih => have := hi.span.2.1; omega

/-- At the end of the block the chain is over. -/
theorem Chain.done (h : Chain ir plan i fast Q s pc cu e pcE cuE inv) (hpc : ((drvInp plan).block i).endPc.toNat ≤ pc) :
    s = e ∧ pc = pcE ∧ cu = cuE := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | inverted sel => have := (X64Inverted.invertAt_spec sel).choose_spec.2.2.2.2.1; omega
  | slot hE => omega
  | item hE hi => have := hi.span.1; omega

/-- A chain beginning after the last slot cannot end in another conditional. -/
theorem Chain.ordinary (h : Chain ir plan i fast Q s pc cu e pcE cuE inv)
    (hpc : ((drvInp plan).block i).endPc.toNat ≤ pc) : inv = false := by
  cases h with
  | nil => rfl
  | inverted sel => have := (X64Inverted.invertAt_spec sel).choose_spec.2.2.2.2.1; omega
  | slot hE => omega
  | item hE hi => have := hi.span.1; omega

#trjitt_verify_axioms Chain.append
#trjitt_verify_axioms Chain.ordinary
#trjitt_verify_axioms Chain.cu_le

theorem Slots.chain {Q' : Nat → IrOpView → Prop} {len : Nat}
    (hQ : ∀ q op, Q' q op → q < ((drvInp plan).block i).endPc.toNat ∧ Q q op ∧ ∀ t, op ≠ .callImm t)
    (h : Slots ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false Q' s pc cu e pcE cuE len) :
    Chain ir plan i fast Q s pc cu e pcE cuE false := by
  induction h with
  | nil => exact .nil _ _ _
  | @cons s _ pc cu _ _ _ hq hlt _ ih =>
    have hnc := (hQ _ _ hq).2.2
    have eq : slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s
        (some ((drvInp plan).block i).startPc.toNat) =
        slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s := by
      unfold slotOut
      cases hop : ir.getSlot pc <;> first | exact absurd hop (hnc _) | rfl
    exact .slot (hQ _ _ hq).1 (hQ _ _ hq).2.1 hlt (eq ▸ ih)

end ChainFacts

/-! ## The slices of a block -/

section Layout
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool}

/-- An ordinary slot of class `Q`, or a frame access the vector plan emits with a register. -/
def Simple (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (Q : Nat → IrOpView → Prop) (q : Nat) : Prop :=
  Q q (ir.getSlot q) ∨ (MirrorOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) (certsAt ir plan q) q (ir.getSlot q) ∧
    Passes (drvXmm ir (drvInp plan)) q (ir.getSlot q) (certsAt ir plan q) (certsAt ir plan (q + 1)))

/-- What a slice has to be for its emission to be a chain. `Q` is the class of ordinary slots. -/
inductive SliceOk (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (fast : Bool) (Q : Nat → IrOpView → Prop) (sl : MachSlice) : Prop
  | plain (hk : slKind ir plan i sl = .plain)
      (hq : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → Simple ir plan fast Q q)
  | lone (g : WindowGuardPlan) (h : LoneOk ir plan i sl g)
      (hq : ∀ q, Strides ir (sl.startPc.toNat + 1) q → q < sl.endPc.toNat → Simple ir plan fast Q q)
  | guarded (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) (h : GuardOk ir plan i fast sl g0 g1)
      (hq : ∀ q, Strides ir (guardStop ir plan i g1 sl) q → q < sl.endPc.toNat → Simple ir plan fast Q q)
  | pubkey (g0 g1 : WindowGuardPlan) (h : PubkeyOk ir plan i fast sl g0 g1)

/-- The slices `l` follow one another from slot `pc` with `cu` units used to the end of the block. -/
inductive SlicesOk (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (fast : Bool) (Q : Nat → IrOpView → Prop) :
    List MachSlice → Nat → Nat → Prop
  | nil : SlicesOk ir plan i fast Q [] ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat
  | cons (sl : MachSlice) (l : List MachSlice) (h : SliceOk ir plan i fast Q sl) (hlt : sl.startPc.toNat < sl.endPc.toNat)
      (hE : sl.endPc.toNat ≤ ((drvInp plan).block i).endPc.toNat) (hs : Strides ir sl.startPc.toNat sl.endPc.toNat)
      (hr : SlicesOk ir plan i fast Q l sl.endPc.toNat
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) :
      SlicesOk ir plan i fast Q (sl :: l) sl.startPc.toNat sl.cuConsumedBefore.toNat

abbrev loneEnv (ir : PackedIrProg) (plan : MachPlan) (i e : Nat) : SliceEnv :=
  ⟨hotPlan (drvInp plan), e, (meterAt ir plan i).paid, false, false, false, drvXmm ir (drvInp plan),
    some ((drvInp plan).block i).startPc.toNat⟩

/-- Like `EmittedByOp`, preserving `env.memStart`. -/
def EmittedByOpMem (G : Frag) (ir : PackedIrProg) (env : SliceEnv) : Prop :=
  ∀ (s : EmitState) (pc cu : Nat), pc < env.endPc → G ir env pc (ir.getSlot pc) →
    sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc (ir.getSlot pc) env.paid cu env.win0Spilled env.win1Spilled false none env.memStart

variable {Q : Nat → IrOpView → Prop}

/-- A stretch of ordinary slots, as the slice loop emits it. -/
theorem body_chain {e : Nat} (hn : e ≤ ir.numSlots) (hE : e ≤ ((drvInp plan).block i).endPc.toNat)
    (hG : EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) :
    ∀ (fuel pc cu : Nat), e - pc < fuel → Strides ir pc e → (∀ q, Strides ir pc q → q < e → Simple ir plan fast Q q) →
    ∀ s : EmitState,
    Chain ir plan i fast Q s pc cu (goE ir (loneEnv ir plan i e) pc cu fuel s.toEmitTasks s.cb) e (cu + blockCuSum ir pc e) false
  | 0, _, _, h, _, _ => by omega
  | fuel + 1, pc, cu, hf, hs, hq => fun s => by
    by_cases hlt : pc < e
    · rw [go_succ ir _ _ _ _ _ _ hlt, blockCuSum_of_lt ir hlt, opSlotAdvance_eq_slotSpan, ← Nat.add_assoc]
      have hp := slotSpan_pos (ir.getSlot pc)
      have ec : opCuMax (ir.getSlot pc) = (ir.getSlot pc).maxCu := rfl
      have key : (ir.getSlot pc).slotStride = (ir.getSlot pc).slotSpan := by
        rcases hq pc (.refl _) hlt with h | ⟨h, -⟩
        · exact (hmeta _ _ h).1
        · rw [h.meta.1, h.meta.2.1]
      have hs' : Strides ir (pc + (ir.getSlot pc).slotSpan) e := by
        rw [← key]
        cases hs with
        | refl => omega
        | step h => exact h
      have ih := body_chain hn hE hG hmeta fuel (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc)) (by omega) hs'
        fun q h => hq q (.step (key ▸ h))
      rw [key, ← ec]
      rcases hq pc (.refl _) hlt with h | ⟨h, hp'⟩
      · rw [hG s _ _ hlt h]
        exact .slot (by omega) h (by omega) (ih _)
      · rw [sliceOp_mirror (env := loneEnv ir plan i e) s hlt rfl h]
        obtain ⟨-, m2, m3, -⟩ := h.meta
        have := ih (mirrorOut (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) s)
        rw [m2, show opCuMax (ir.getSlot pc) = 1 from m3] at this ⊢
        exact .item (by omega) (.mirror s pc cu h hp') this
    · have := hs.le
      obtain rfl : pc = e := by omega
      rw [go_done ir _ _ _ _ _ _ (Nat.le_refl _), blockCuSum_of_ge ir (Nat.le_refl _)]
      exact .nil _ _ _

/-- A slice with two guards is its guards and what they serve. -/
theorem emitSl_two {sl : MachSlice} {g0 g : WindowGuardPlan} (h : HeadOk ir plan i sl g0 (some g)) (s : EmitState) :
    emitSl ir plan i s sl = guardOut ir plan i s sl g0 (some g) := by
  have hsl := h.slot g0 List.mem_cons_self
  rw [emitSl_eq ir plan i, h.kind]
  have hd := h.differ g rfl
  have hsl' := h.slot g (List.mem_cons_of_mem _ List.mem_cons_self)
  have est : guardStop ir plan i (some g) sl = sl.endPc.toNat := rfl
  have e1 : spillsOf ir plan i sl g0 (some g) = ((g0.winSlot == 0 && spills ir sl g0) || (g.winSlot == 0 && spills ir sl g),
      (g0.winSlot == 1 && spills ir sl g0) || (g.winSlot == 1 && spills ir sl g)) := rfl
  have es : spillOf (spillsOf ir plan i sl g0 (some g)).1 (spillsOf ir plan i sl g0 (some g)).2 g0 = spills ir sl g0 ∧
      spillOf (spillsOf ir plan i sl g0 (some g)).1 (spillsOf ir plan i sl g0 (some g)).2 g = spills ir sl g := by
    rw [e1]
    generalize spills ir sl g0 = n0
    generalize spills ir sl g = n1
    rcases hsl with e | e <;> rcases hsl' with e' | e' <;> (try exact absurd (e.trans e'.symm) hd) <;> simp only [spillOf, e, e'] <;>
      cases n0 <;> cases n1 <;> exact ⟨rfl, rfl⟩
  unfold guardOut edgePart bodyPart guardsPart replayOf firstPart firstOut secondOut
  dsimp only
  rw [es.1, es.2, est, e1]
  generalize slBody ir plan i sl = B
  generalize slRoute ir plan i sl = R
  unfold emitX64Slice
  dsimp only
  rw [show sl.endPc.toNat.toUInt32 = sl.endPc from UInt32.ofNat_toNat]
  cases B <;> rfl

/-- **The parts of a guarded slice**: its guards and what they serve, and a plain rest. -/
theorem emitSl_guarded {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} (h : GuardOk ir plan i fast sl g0 g1)
    (s : EmitState) : emitSl ir plan i s sl = goE ir (loneEnv ir plan i sl.endPc.toNat) (guardStop ir plan i g1 sl)
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) (sl.endPc.toNat - guardStop ir plan i g1 sl + 1)
      (guardOut ir plan i s sl g0 g1).toEmitTasks (guardOut ir plan i s sl g0 g1).cb := by
  have hsl := h.slot g0 List.mem_cons_self
  have hfits := h.notFit
  have hhead := h.head
  rw [emitSl_eq ir plan i, h.kind]
  cases g1 with
  | some g =>
    rw [← h.kind, ← emitSl_eq ir plan i, show guardStop ir plan i (some g) sl = sl.endPc.toNat from rfl, go_done ir _ _ _ _ _ _ (Nat.le_refl _)]
    exact emitSl_two h.toHeadOk s
  | none =>
    have hsgl : headOnly ir plan i sl = ((slRoute ir plan i sl).isNone && (slBody ir plan i sl).isNone &&
      (hintAt ir plan sl.startPc.toNat).repair.isEmpty && loneHead ir sl.startPc.toNat sl.endPc.toNat) := rfl
    have est : guardStop ir plan i none sl = if headOnly ir plan i sl = true then sl.startPc.toNat + 1 else sl.endPc.toNat := rfl
    have e1 : ∀ n, ((!headOnly ir plan i sl && g0.clobbersHostReg) || (if g0.winSlot == 0 then
        (sliceClobbersWinRegs ir sl.startPc.toNat (guardStop ir plan i none sl)).1
        else (sliceClobbersWinRegs ir sl.startPc.toNat (guardStop ir plan i none sl)).2)) = n →
        spillsOf ir plan i sl g0 none = (if g0.winSlot == 0 then n else false, if g0.winSlot == 1 then n else false) := by
      rintro n rfl; rfl
    unfold guardOut edgePart bodyPart guardsPart replayOf firstPart firstOut secondOut
    dsimp only
    generalize spillsOf ir plan i sl g0 none = w at e1 ⊢
    generalize headOnly ir plan i sl = single at hsgl est e1 hhead ⊢
    generalize guardStop ir plan i none sl = stop at est e1 hfits ⊢
    generalize slBody ir plan i sl = B at hsgl hfits ⊢
    generalize slRoute ir plan i sl = R at hsgl hfits ⊢
    generalize hn : ((!single && g0.clobbersHostReg) || (if g0.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat stop).1
      else (sliceClobbersWinRegs ir sl.startPc.toNat stop).2)) = n at e1
    have e1 := e1 n rfl
    have es : spillOf w.1 w.2 g0 = n := by
      rw [e1]; rcases hsl with e | e <;> simp only [spillOf, e] <;> rfl
    have hfit : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0 && R.isNone && B.isNone && (single || sl.startPc.toNat + 1 == sl.endPc.toNat) &&
        X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g0 } g0) = false := by
      cases R with
      | some => simp
      | none =>
        cases B with
        | some => simp
        | none =>
          by_cases hx : (hintAt ir plan sl.startPc.toNat).first.xmm = 0
          · by_cases hs1 : stop = sl.startPc.toNat + 1
            · rw [show X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g0 } g0 = false from hfits rfl rfl rfl hx hs1,
                Bool.and_false]
            · have : (single || sl.startPc.toNat + 1 == sl.endPc.toNat) = false := by
                rw [est] at hs1
                cases single
                · rw [Bool.false_or, beq_eq_false_iff_ne]; exact fun e => hs1 e.symm
                · exact absurd rfl hs1
              rw [this, Bool.and_false, Bool.false_and]
          · rw [beq_eq_false_iff_ne.mpr hx, Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and]
    rw [es, e1]
    unfold emitX64Slice
    dsimp only
    simp only [hintAt, loneHead] at hsgl hfit ⊢
    rw [← hsgl, hfit]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← est, hn]
    cases single with
    | false =>
      have est' : stop = sl.endPc.toNat := est
      subst est'
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [go_done ir _ _ _ _ _ _ (Nat.le_refl _)]
      cases B <;> rfl
    | true =>
      have est' : stop = sl.startPc.toNat + 1 := est
      have hc : blockCuSum ir sl.startPc.toNat (sl.startPc.toNat + 1) = 1 := by
        have h1 := hhead rfl rfl
        rw [blockCuSum_of_lt ir (show sl.startPc.toNat < sl.startPc.toNat + 1 by omega), h1,
          blockCuSum_of_ge ir (by have := (ir.getSlot sl.startPc.toNat).slotStride_pos; omega)]
      subst est'
      rw [hc]
      simp only [↓reduceIte]
      rw [emitX64SliceBody_eq]
      cases B <;> rfl

/-- The lone access itself goes through `emitX64Op`. -/
theorem sliceOp_lone {g : WindowGuardPlan} {out : CodeBuf → CodeBuf} {pc cu e : Nat} (s : EmitState) (hlt : pc < e)
    (h : LoneOp g (ir.getSlot pc) out) :
    sliceOp ir (loneEnv ir plan i e) pc cu s.toEmitTasks s.cb =
      slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s := by
  rcases s with ⟨tk, b⟩
  unfold sliceOp slotOut
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte]
  generalize ir.getSlot pc = op at h
  cases h <;> rfl

/-- What a stretch costs, in two parts. -/
theorem blockCuSum_split {a b c : Nat} (h : Strides ir a c) (h1 : Strides ir a b) (hb : b ≤ c) :
    blockCuSum ir a c = blockCuSum ir a b + blockCuSum ir b c := by
  induction h1 with
  | refl a => rw [blockCuSum_of_ge ir (Nat.le_refl a), Nat.zero_add]
  | @step a b hr ih =>
    have hp := (ir.getSlot a).slotStride_pos
    have hl := hr.le
    have h' : Strides ir (a + (ir.getSlot a).slotStride) c := by
      cases h with
      | refl => omega
      | step h => exact h
    rw [blockCuSum_of_lt ir (show a < c by omega), blockCuSum_of_lt ir (show a < b by omega), ih h' hb, Nat.add_assoc]

/-- What the emitter writes in front of a lone access. -/
theorem lone_emit (b : CodeBuf) (g : WindowGuardPlan) (pc : UInt32) (refund : Int) (tid : UInt32) :
    (let fits := decide (-256 ≤ refund) && decide (refund < 768)
     let b := if fits then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)
     let b := emitX64WinStart b rdx g.baseReg g.minOff
     let b := emitCallFixup (emitMov32ri b rcx (packColdArgs pc ((if fits then refund else 0) + 256).toNat.toUInt32)) tid
     if fits then b else emitAlu64ri32 b .sub x64Cu (Int32.ofInt refund)) = loneSite b g pc refund tid := by
  dsimp only
  unfold loneSite loneCallPart loneField loneBackRef loneFits
  by_cases h : (decide (-256 ≤ refund) && decide (refund < 768)) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem slice_chain (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) {sl : MachSlice} (h : SliceOk ir plan i fast Q sl)
    (hlt : sl.startPc.toNat < sl.endPc.toNat) (hE : sl.endPc.toNat ≤ ((drvInp plan).block i).endPc.toNat)
    (hs : Strides ir sl.startPc.toNat sl.endPc.toNat) (s : EmitState) :
    Chain ir plan i fast Q s sl.startPc.toNat sl.cuConsumedBefore.toNat (emitSl ir plan i s sl) sl.endPc.toNat
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) false := by
  cases h with
  | plain hk hq =>
    rw [emitSl_eq ir plan i, hk]
    exact body_chain (Nat.le_trans hE hn) hE (hG _) hmeta _ _ _ (Nat.lt_succ_self _) hs hq s
  | guarded g0 g1 h hq =>
    rw [emitSl_guarded h, blockCuSum_split hs h.lands h.le, ← Nat.add_assoc]
    exact .item (Nat.le_trans h.le hE) (.guarded s sl g0 g1 h) (body_chain (Nat.le_trans hE hn) hE (hG _) hmeta _ _ _ (Nat.lt_succ_self _)
      (h.lands.tail hs h.le) hq _)
  | pubkey g0 g1 h =>
    rw [emitSl_two h.toHeadOk]
    exact .item hE (.pubkey s sl g0 g1 h) (.nil _ _ _)
  | lone g h hq =>
    obtain ⟨out, ho⟩ := h.op
    obtain ⟨m1, m2, m3, -⟩ := lone_meta ho
    have e1 : opCuMax (ir.getSlot sl.startPc.toNat) = 1 := m3
    have es : emitSl ir plan i s sl = goE ir (loneEnv ir plan i sl.endPc.toNat) sl.startPc.toNat sl.cuConsumedBefore.toNat
        (sl.endPc.toNat - sl.startPc.toNat + 1) (loneIn ir plan i s sl g).toEmitTasks (loneIn ir plan i s sl g).cb := by
      rw [emitSl_eq ir plan i, h.kind, h.body, h.route]
      have hf := h.fits
      have hform := h.form
      unfold emitX64Slice
      dsimp only
      have hc : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm == 0 && (none : Option (UInt32 × Meter.At)).isNone &&
          (none : Option UInt32).isNone && (((none : Option (UInt32 × Meter.At)).isNone && (none : Option UInt32).isNone &&
            (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair.isEmpty &&
              loneHead ir sl.startPc.toNat sl.endPc.toNat) || sl.startPc.toNat + 1 == sl.endPc.toNat) &&
          X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g) = true := by
        rw [h.fresh, show X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g = true from hf]
        simpa using hform
      rw [ite_eq_left hc, emitX64SliceBody_eq]
      unfold loneIn
      simp only [← lone_emit]
    have hr : Strides ir (sl.startPc.toNat + 1) sl.endPc.toNat := by
      generalize sl.endPc.toNat = e at hs hlt
      cases hs with
      | refl => omega
      | step hs => rwa [m1] at hs
    rw [es, go_succ ir (loneEnv ir plan i sl.endPc.toNat) _ _ _ _ _ hlt, sliceOp_lone _ hlt ho, opSlotAdvance_eq_slotSpan, m2, e1,
      blockCuSum_of_lt ir hlt, m1, m3, ← Nat.add_assoc]
    exact .item (by omega) (.lone s sl g h) (body_chain (Nat.le_trans hE hn) hE (hG _) hmeta _ _ _ (by omega) hr hq _)

theorem slices_chain (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) {l : List MachSlice} {pc cu : Nat}
    (h : SlicesOk ir plan i fast Q l pc cu) : ∀ s : EmitState,
    Chain ir plan i fast Q s pc cu (l.foldl (emitSl ir plan i) s) ((drvInp plan).block i).endPc.toNat
      ((drvInp plan).block i).blockMaxCu.toNat false := by
  induction h with
  | nil => exact fun s => .nil _ _ _
  | cons sl l h hlt hE hs _ ih => exact fun s => (slice_chain hn hG hmeta h hlt hE hs s).append (ih _)

/-- **A block without slices is a chain of ordinary slots behind its head**, and `blockTail` closes the block. -/
theorem plain_chain_ordinary (hnorm : invertedPc ir plan i = none) (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    (hs : ((drvInp plan).block i).slices.isEmpty = true)
    (hS : Strides ir ((drvInp plan).block i).startPc.toNat ((drvInp plan).block i).endPc.toNat)
    (hC : blockCuSum ir ((drvInp plan).block i).startPc.toNat ((drvInp plan).block i).endPc.toNat = ((drvInp plan).block i).blockMaxCu.toNat)
    (h : ∀ q, Strides ir ((drvInp plan).block i).startPc.toNat q → q < ((drvInp plan).block i).endPc.toNat → Simple ir plan fast Q q) :
    ∃ e, Chain ir plan i fast Q (headSt ir plan i) ((drvInp plan).block i).startPc.toNat 0 e
        ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat false ∧
      (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e := by
  have c := body_chain hn (Nat.le_refl _) (hG _) hmeta _ _ 0 (Nat.lt_succ_self _) hS h (headSt ir plan i)
  rw [Nat.zero_add, hC] at c
  refine ⟨_, c, ?_⟩
  rw [hot_door hnorm, emitOrdinaryBlock_empty ir _ _ _ _ _ _ _ _ hs]
  rfl

/-- **The slices of a block are a chain behind its head**, and `blockTail` closes the block. -/
theorem block_chain_ordinary (hnorm : invertedPc ir plan i = none) (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    (hs : ((drvInp plan).block i).slices.isEmpty = false)
    (h : SlicesOk ir plan i fast Q ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0) :
    Chain ir plan i fast Q (headSt ir plan i) ((drvInp plan).block i).startPc.toNat 0
        (((drvInp plan).block i).slices.toList.foldl (emitSl ir plan i) (headSt ir plan i))
        ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat false ∧
      (hot ir (drvInp plan) (i + 1)).1 =
        blockTail ir plan i (((drvInp plan).block i).slices.toList.foldl (emitSl ir plan i) (headSt ir plan i)) := by
  refine ⟨slices_chain hn hG hmeta h _, ?_⟩
  have hb : emitOrdinaryBlock ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i)
      ((drvInp plan).block i) (meterAt ir plan i) (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2
      (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan)) =
      ((drvInp plan).block i).slices.toList.foldl (emitSl ir plan i) (headSt ir plan i) := by
    unfold emitOrdinaryBlock
    simp only [hs, ↓reduceIte, Bool.false_eq_true]
    rw [← Array.foldl_toList]
    rfl
  rw [hot_door hnorm, hb]
  rfl

/-- After a redirected branch the block is complete. Otherwise it still
    has the ordinary tail. The chain index tells these two cases apart. -/
def blockFinish (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) : EmitState :=
  if (invertedPc ir plan i).isSome then s else blockTail ir plan i s

/-- The last plain interval includes a possibly empty prefix. The debit
    already covers the terminal, even when the prefix is empty. -/
theorem last_plain_chain {start cu q : Nat} (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    (sel : invertedPc ir plan i = some q)
    (hs : Strides ir start ((drvInp plan).block i).endPc.toNat)
    (hc : cu + blockCuSum ir start ((drvInp plan).block i).endPc.toNat = ((drvInp plan).block i).blockMaxCu.toNat)
    (hall : ∀ p, Strides ir start p → p < ((drvInp plan).block i).endPc.toNat → Simple ir plan fast Q p)
    (last : q = blockEndsUnconditional.go ir ((drvInp plan).block i).endPc.toNat start start
      (((drvInp plan).block i).endPc.toNat - start + 1)) (s : EmitState) :
    Chain ir plan i fast Q s start cu
      (invertedOut ir plan i q (((drvInp plan).block i).blockMaxCu.toNat - opCuMax (ir.getSlot q))
        (emitX64SliceBody ir (hotPlan (drvInp plan)) s start q (meterAt ir plan i).paid cu false false false
          (drvXmm ir (drvInp plan)) (some ((drvInp plan).block i).startPc.toNat)))
      ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat true := by
  obtain ⟨t, -, -, -, -, hlt, hend, ht⟩ := X64Inverted.invertAt_spec sel
  have stride : ∀ p, Strides ir start p → p < ((drvInp plan).block i).endPc.toNat →
      (ir.getSlot p).slotStride = (ir.getSlot p).slotSpan := by
    intro p hp hlt
    rcases hall p hp hlt with h | ⟨h, -⟩
    · exact (hmeta _ _ h).1
    · rw [h.meta.1, h.meta.2.1]
  have hq : Strides ir start q := by
    rcases selected_stride (Nat.lt_succ_self _) last.symm with ⟨_, he⟩ | ⟨hr, _⟩
    · rw [he]; exact .refl _
    · exact hr
  have hslot : Q q (ir.getSlot q) := by
    rcases hall q hq hlt with h | ⟨h, -⟩
    · exact h
    · generalize ir.getSlot q = op at h ht
      cases h <;> contradiction
  rw [opSlotAdvance_eq_slotSpan, ← stride q hq hlt] at hend
  rw [blockCuSum_split hs hq (Nat.le_of_lt hlt), blockCuSum_of_lt ir hlt, hend,
    blockCuSum_of_ge ir (Nat.le_refl _), Nat.add_zero, ← Nat.add_assoc] at hc
  have hpre := body_chain (Nat.le_trans (Nat.le_of_lt hlt) hn) (Nat.le_of_lt hlt) (hG q) hmeta
    _ _ cu (Nat.lt_succ_self _) hq (fun p hp hl => hall p hp (Nat.lt_trans hl hlt)) s
  have he : cu + blockCuSum ir start q + opCuMax (ir.getSlot q) = ((drvInp plan).block i).blockMaxCu.toNat := hc
  rw [← he, Nat.add_sub_cancel]
  exact hpre.append (.inverted sel hslot (Nat.lt_of_lt_of_le hlt hn))

/-- The final slice of a nonempty list is shortened. Earlier slices use
    their original block end for guard replay. -/
def slicedOut (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (l : List MachSlice) (s : EmitState) : EmitState :=
  match invertedPc ir plan i with
  | none => l.foldl (emitSl ir plan i) s
  | some q =>
    invertedOut ir plan i q (((drvInp plan).block i).blockMaxCu.toNat - opCuMax (ir.getSlot q))
      ((l.modify (l.length - 1) fun sl => { sl with endPc := q.toUInt32 }).foldl (emitSl ir plan i) s)

theorem slicedOut_cons (sl sl' : MachSlice) (l : List MachSlice) (s : EmitState) :
    slicedOut ir plan i (sl :: sl' :: l) s = slicedOut ir plan i (sl' :: l) (emitSl ir plan i s sl) := by
  unfold slicedOut
  cases invertedPc ir plan i <;> rfl

theorem sliced_chain (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    {l : List MachSlice} {pc cu : Nat} (h : SlicesOk ir plan i fast Q l pc cu)
    (hlast : l.getLast? = ((drvInp plan).block i).slices.toList.getLast?) (hne : l ≠ []) (s : EmitState) :
    Chain ir plan i fast Q s pc cu (slicedOut ir plan i l s) ((drvInp plan).block i).endPc.toNat
      ((drvInp plan).block i).blockMaxCu.toNat (invertedPc ir plan i).isSome := by
  induction h generalizing s with
  | nil => contradiction
  | cons sl l h hlt hE hs hr ih =>
    cases l with
    | cons sl' l =>
      rw [slicedOut_cons]
      exact (slice_chain hn hG hmeta h hlt hE hs s).append (ih hlast (by simp) _)
    | nil =>
      unfold slicedOut
      cases sel : invertedPc ir plan i with
      | none => exact slices_chain hn hG hmeta (.cons sl [] h hlt hE hs hr) s
      | some q =>
        have src := inverted_source sel
        dsimp only at src
        rw [← hlast, show [sl].getLast? = some sl from rfl] at src
        obtain ⟨hk, he, last⟩ := src
        have hc : sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat =
            ((drvInp plan).block i).blockMaxCu.toNat := by
          generalize sl.endPc.toNat = e at hr ⊢
          generalize sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat e = c at hr ⊢
          cases hr
          rfl
        rw [he] at hs hc
        have hall : ∀ p, Strides ir sl.startPc.toNat p → p < ((drvInp plan).block i).endPc.toNat → Simple ir plan fast Q p := by
          cases h with
          | plain _ hp => rw [← he]; exact hp
          | lone _ h => have := hk.symm.trans h.kind; contradiction
          | pubkey _ _ h => have := hk.symm.trans h.kind; contradiction
          | guarded _ g h => have := hk.symm.trans h.kind; cases g <;> contradiction
        have lt := (X64Inverted.invertAt_spec sel).choose_spec.2.2.2.2.1
        have eq : q.toUInt32.toNat = q := toUInt32_toNat_of_lt (Nat.lt_trans lt (UInt32.toNat_lt _))
        change Chain _ _ _ _ _ _ _ _ (invertedOut _ _ _ _ _
          (emitSl ir plan i s { sl with endPc := q.toUInt32 })) _ _ true
        rw [emitSl_eq, show slKind ir plan i { sl with endPc := q.toUInt32 } = .plain from hk]
        unfold emitX64Slice
        dsimp only
        rw [eq]
        exact last_plain_chain hn hG hmeta sel hs hc hall last s

set_option maxHeartbeats 400000 in
theorem plain_chain (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    (hs : ((drvInp plan).block i).slices.isEmpty = true)
    (hS : Strides ir ((drvInp plan).block i).startPc.toNat ((drvInp plan).block i).endPc.toNat)
    (hC : blockCuSum ir ((drvInp plan).block i).startPc.toNat ((drvInp plan).block i).endPc.toNat = ((drvInp plan).block i).blockMaxCu.toNat)
    (h : ∀ q, Strides ir ((drvInp plan).block i).startPc.toNat q → q < ((drvInp plan).block i).endPc.toNat → Simple ir plan fast Q q) :
    ∃ e, Chain ir plan i fast Q (headSt ir plan i) ((drvInp plan).block i).startPc.toNat 0 e
        ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat (invertedPc ir plan i).isSome ∧
      (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e := by
  unfold blockFinish
  cases sel : invertedPc ir plan i with
  | none => exact plain_chain_ordinary sel hn hG hmeta hs hS hC h
  | some q =>
    have src := inverted_source sel
    dsimp only at src
    rw [Array.isEmpty_iff.mp hs] at src
    have hh := last_plain_chain (cu := 0) hn hG hmeta sel hS (by rw [Nat.zero_add, hC]) h src (headSt ir plan i)
    refine ⟨_, hh, ?_⟩
    have lt := (X64Inverted.invertAt_spec sel).choose_spec.2.2.2.2.1
    have eq : q.toUInt32.toNat = q := toUInt32_toNat_of_lt (Nat.lt_trans lt (UInt32.toNat_lt _))
    rw [hot_inverted sel]
    unfold hotBody beforeCond emitOrdinaryBlock
    simp only [hs, ↓reduceIte, eq]
    rfl

theorem block_chain (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOpMem (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    (hs : ((drvInp plan).block i).slices.isEmpty = false)
    (h : SlicesOk ir plan i fast Q ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0) :
    Chain ir plan i fast Q (headSt ir plan i) ((drvInp plan).block i).startPc.toNat 0
        (slicedOut ir plan i ((drvInp plan).block i).slices.toList (headSt ir plan i))
        ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat (invertedPc ir plan i).isSome ∧
      (hot ir (drvInp plan) (i + 1)).1 =
        blockFinish ir plan i (slicedOut ir plan i ((drvInp plan).block i).slices.toList (headSt ir plan i)) := by
  refine ⟨sliced_chain hn hG hmeta h rfl (by simpa using hs) _, ?_⟩
  unfold blockFinish slicedOut
  cases sel : invertedPc ir plan i with
  | none => exact (block_chain_ordinary sel hn hG hmeta hs h).2
  | some q =>
    rw [hot_inverted sel]
    unfold hotBody beforeCond emitOrdinaryBlock
    have hem : ∀ j f, (((drvInp plan).block i).slices.modify j f).isEmpty = false := by
      intro j f
      unfold Array.isEmpty
      rw [Array.size_modify]
      exact hs
    simp only [hs, hem, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Array.length_toList]
    rw [← Array.foldl_toList, Array.toList_modify]
    rfl

#trjitt_verify_axioms last_plain_chain
#trjitt_verify_axioms slicedOut_cons
#trjitt_verify_axioms sliced_chain
end Layout

#trjitt_verify_axioms WinItem.from
#trjitt_verify_axioms WinItem.span
#trjitt_verify_axioms Chain.walk
#trjitt_verify_axioms Chain.done
#trjitt_verify_axioms slice_chain
#trjitt_verify_axioms plain_chain_ordinary
#trjitt_verify_axioms block_chain_ordinary
#trjitt_verify_axioms plain_chain
#trjitt_verify_axioms block_chain

end Trjitt.Backend.X64BlockRun
