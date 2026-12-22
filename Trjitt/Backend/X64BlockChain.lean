import Trjitt.Backend.X64ReturnSites
import Trjitt.Backend.X64SingletonExit
import Trjitt.Backend.ColdPath
import Trjitt.Backend.X64GuardedSlots

/-!
# A block with window slices, as a chain

A block of a compiled program is its debit and then its slices. `Chain` lists what the slices emit: ordinary slots, and
window items. An item is the access of a lone-access slice together with its stub call and its pointer save, or a whole
guarded slice, guards included. `block_chain`: the slices of a block that passes `SlicesOk` are laid out as a chain
behind the debit, and `blockTail` closes the block.
-/

namespace Trjitt.Backend.X64BlockRun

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

/-! ## The emitter's own tests -/

open Lean Elab Term in
/-- A constant `X64Emit` keeps private. -/
elab "emit_const% " n:ident : term =>
  return mkConst (mkPrivateNameCore `Trjitt.Backend.X64Emit (`Trjitt.Backend.X64Emit ++ n.getId))

/-- Whether slice `[s, e)` starts with its only window access. -/
abbrev loneHead : PackedIrProg → Nat → Nat → Bool := emit_const% singletonHead

/-! ## Slices as the block emits them -/

section Items
variable (ir : PackedIrProg) (plan : MachPlan) (i : Nat)

/-- The private label slice `sl` binds behind its checks: the first slice of a block takes the one the block in front jumps to. -/
def slBody (sl : MachSlice) : Option UInt32 :=
  if sl.startPc == ((drvInp plan).block i).startPc then (hot ir (drvInp plan) i).2 else none

/-- Where slice `sl` sends a guest whose windows are held: the first slice of a block may hand its checks to the next block. -/
def slRoute (sl : MachSlice) : Option (UInt32 × UInt32 × UInt32) :=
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
      (walk_blockIn ir _ _ i _).trans (walk_blockHead _ _)
    have hz := w.size
    rw [mark_size] at hz
    exact ((hot_ok ir (drvInp plan) i).body id hid (w1.small (small_mark (w.small hS)))).mono (Nat.le_trans w1.size hz)
  · cases hid

/-- The kind slice `sl` of block `i` is emitted with. -/
def slKind (sl : MachSlice) : SliceKind :=
  if sl.startPc == ((drvInp plan).block i).startPc then kindAt ir (drvInp plan) i else sl.kind

/-- Slice `sl` of block `i`, emitted from `s`. -/
def emitSl (s : EmitState) (sl : MachSlice) : EmitState :=
  if sl.startPc == ((drvInp plan).block i).startPc then
    emitX64Slice ir (hotPlan (drvInp plan)) s ((drvInp plan).block i) { sl with kind := kindAt ir (drvInp plan) i }
      (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))
  else emitX64Slice ir (hotPlan (drvInp plan)) s ((drvInp plan).block i) sl (xmm := drvXmm ir (drvInp plan))

/-- Both arms are one. -/
theorem emitSl_eq (s : EmitState) (sl : MachSlice) :
    emitSl ir plan i s sl = emitX64Slice ir (hotPlan (drvInp plan)) s ((drvInp plan).block i)
      { sl with kind := slKind ir plan i sl } (slBody ir plan i sl) (slRoute ir plan i sl) (drvXmm ir (drvInp plan)) := by
  unfold emitSl slKind slBody slRoute
  split <;> rfl

theorem walk_emitSl {s : EmitState} (h : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (sl : MachSlice) :
    Walk (fixedIds ir (drvInp plan)) s (emitSl ir plan i s sl) := by
  rw [emitSl_eq]
  exact walk_emitX64Slice ir _ _ _ _ _ _ _ (.refl _ _) (body_at ir plan i h sl)

/-- The state behind the stub call and the pointer save of a lone access. -/
def loneIn (s : EmitState) (sl : MachSlice) (g : WindowGuardPlan) : EmitState :=
  saveWindows ((s.stubFor (.singleton g.writable g.span)).1.withCb fun b =>
    loneSite b g sl.startPc
      (((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + 1)).toUInt32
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

/-- The guards of a slice kind. -/
def guardsOf : SliceKind → List WindowGuardPlan
  | .plain => []
  | .guarded1 g => [g]
  | .guarded2 g h => [g, h]

/-- Whether the emitter keeps the window of guard `g` in a vector register over the slice `sl`. -/
def spills (sl : MachSlice) (g : WindowGuardPlan) : Bool :=
  g.clobbersHostReg || (if g.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1
    else (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2)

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

/-- **A guarded slice.** `gs` lists the guards. -/
structure GuardOk (fast : Bool) (sl : MachSlice) (gs : List WindowGuardPlan) : Prop where
  /-- What it needs to hand its checks to the next block. -/
  edge   : slRoute ir plan i sl ≠ none → EdgeOk ir plan i sl gs
  kind   : (∃ g, slKind ir plan i sl = .guarded1 g ∧ gs = [g]) ∨ ∃ g h, slKind ir plan i sl = .guarded2 g h ∧ gs = [g, h] ∧
             g.winSlot ≠ h.winSlot
  /-- The vector plan moves no window and no frame slot over the slice's border. -/
  first  : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm = 0
  second : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).second.xmm = 0
  save0  : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save0 = 0
  save1  : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).save1 = 0
  repair : (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair = []
  /-- It is not emitted as a lone access. -/
  notLone : slBody ir plan i sl = none → slRoute ir plan i sl = none → loneHead ir sl.startPc.toNat sl.endPc.toNat = false
  notOne  : slBody ir plan i sl = none → slRoute ir plan i sl = none → ∀ g, gs = [g] → sl.startPc.toNat + 1 = sl.endPc.toNat →
    X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g = false
  slot   : ∀ g ∈ gs, g.winSlot = 0 ∨ g.winSlot = 1
  base   : ∀ g ∈ gs, g.baseReg.toNat < 11
  span   : ∀ g ∈ gs, 0 < g.span.toNat ∧ g.span.toNat < 2 ^ 31
  lt     : sl.startPc.toNat < sl.endPc.toNat
  lands  : Strides ir sl.startPc.toNat sl.endPc.toNat
  ops    : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat →
    GuardedOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) gs q (ir.getSlot q)
  /-- Only the last operation may write a window's base register. -/
  bases  : ∀ g ∈ gs, ∀ q, Strides ir sl.startPc.toNat q → q + (ir.getSlot q).slotStride < sl.endPc.toNat →
    (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0
  /-- The emitter's scan of the slice sees every operation that uses a window register as scratch. -/
  scan   : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat →
    ((opClobbersWinRegs (ir.getSlot q)).1 = true → (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1 = true) ∧
    ((opClobbersWinRegs (ir.getSlot q)).2 = true → (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2 = true)
  /-- The shared stepper can replay it. -/
  linear : linearDeoptEnd ir sl.startPc.toNat sl.endPc.toNat = sl.endPc.toNat
  takesP : ((ColdOp.ColdPool.init 0).appendRun ir sl.startPc.toNat sl.endPc.toNat 0).2 = true
  unit   : ∀ q, sl.startPc.toNat ≤ q → q < sl.endPc.toNat → ColdOp.unitSlot (ir.getSlot q) = true

/-- **A window item of block `i`**: what is emitted from `s` in front of slot `pc` with `cu` units of the block's debit used,
    up to the state, slot and use behind it. -/
inductive WinItem (fast : Bool) : EmitState → Nat → Nat → EmitState → Nat → Nat → Prop
  | lone (s : EmitState) (sl : MachSlice) (g : WindowGuardPlan) (h : LoneOk ir plan i sl g) :
      WinItem fast s sl.startPc.toNat sl.cuConsumedBefore.toNat
        (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false sl.startPc.toNat
          sl.cuConsumedBefore.toNat (loneIn ir plan i s sl g))
        (sl.startPc.toNat + 1) (sl.cuConsumedBefore.toNat + 1)
  | guarded (s : EmitState) (sl : MachSlice) (gs : List WindowGuardPlan) (h : GuardOk ir plan i fast sl gs) :
      WinItem fast s sl.startPc.toNat sl.cuConsumedBefore.toNat (emitSl ir plan i s sl) sl.endPc.toNat
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)

end Items

theorem lone_meta {gd : WindowGuardPlan} {op : IrOpView} {out : CodeBuf → CodeBuf} (h : LoneOp gd op out) :
    op.slotStride = 1 ∧ op.slotSpan = 1 ∧ op.maxCu = 1 ∧ Falls op := by
  cases h <;> exact ⟨rfl, rfl, rfl, trivial⟩

section Facts
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool} {s s' : EmitState} {pc cu pc' cu' : Nat}

instance walk_loneIn {B : Nat} {s0 : EmitState} (s : EmitState) (sl : MachSlice) (g : WindowGuardPlan) [Walk B s0 s] :
    Walk B s0 (loneIn ir plan i s sl g) := by
  unfold loneIn loneSite; infer_instance

/-- An item extends the emission. -/
theorem WinItem.from (h : WinItem ir plan i fast s pc cu s' pc' cu')
    (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) : Walk (fixedIds ir (drvInp plan)) s s' := by
  cases h with
  | lone sl g h => infer_instance
  | guarded sl gs h => exact walk_emitSl ir plan i w sl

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
  | guarded sl gs h =>
    obtain ⟨q, h1, h2, h3⟩ := last_of h.lands h.lt
    exact ⟨h.lt, by omega, h.lands, ⟨q, h1, h2, h3, (h.ops q h1 h2).meta.2.2⟩, fun q hq hlt => (h.ops q hq hlt).meta.1⟩

end Facts

/-! ## The chain -/

/-- **What a block emits behind its debit**: slots of `Q` and window items, from state `s` in front of slot `pc` with `cu` units
    used, to state `e` in front of `pcE` with `cuE` used. `E` is the end of the block. -/
inductive Chain (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (fast : Bool) (Q : Nat → IrOpView → Prop) :
    EmitState → Nat → Nat → EmitState → Nat → Nat → Prop
  | nil (s : EmitState) (pc cu : Nat) : Chain ir plan i fast Q s pc cu s pc cu
  | slot {s e : EmitState} {pc cu pcE cuE : Nat} (hE : pc < ((drvInp plan).block i).endPc.toNat) (hq : Q pc (ir.getSlot pc))
      (hlt : pc < ir.numSlots)
      (hr : Chain ir plan i fast Q (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s)
        (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc)) e pcE cuE) : Chain ir plan i fast Q s pc cu e pcE cuE
  | item {s s' e : EmitState} {pc cu pc' cu' pcE cuE : Nat} (hE : pc' ≤ ((drvInp plan).block i).endPc.toNat)
      (h : WinItem ir plan i fast s pc cu s' pc' cu') (hr : Chain ir plan i fast Q s' pc' cu' e pcE cuE) :
      Chain ir plan i fast Q s pc cu e pcE cuE

section ChainFacts
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool} {Q : Nat → IrOpView → Prop}
  {s e : EmitState} {pc cu pcE cuE : Nat}

theorem Chain.append (h : Chain ir plan i fast Q s pc cu e pcE cuE) :
    ∀ {e' : EmitState} {pcE' cuE' : Nat}, Chain ir plan i fast Q e pcE cuE e' pcE' cuE' →
      Chain ir plan i fast Q s pc cu e' pcE' cuE' := by
  induction h with
  | nil => exact fun h => h
  | slot hE hq hlt _ ih => exact fun h => .slot hE hq hlt (ih h)
  | item hE hi _ ih => exact fun h => .item hE hi (ih h)

theorem Chain.walk (h : Chain ir plan i fast Q s pc cu e pcE cuE) (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) :
    Walk (fixedIds ir (drvInp plan)) s e := by
  induction h with
  | nil => exact Walk.refl _ _
  | slot _ _ _ _ ih => exact (inferInstance : Walk _ _ (slotOut _ _ _ _ _ _ _ _)).trans (ih inferInstance)
  | item _ hi _ ih => exact (hi.from w).trans (ih (w.trans (hi.from w)))

theorem Chain.cu_le (h : Chain ir plan i fast Q s pc cu e pcE cuE) : cu ≤ cuE := by
  induction h with
  | nil => exact Nat.le_refl _
  | slot _ _ _ _ ih => omega
  | item _ hi _ ih => have := hi.span.2.1; omega

/-- At the end of the block the chain is over. -/
theorem Chain.done (h : Chain ir plan i fast Q s pc cu e pcE cuE) (hpc : ((drvInp plan).block i).endPc.toNat ≤ pc) :
    s = e ∧ pc = pcE ∧ cu = cuE := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | slot hE => omega
  | item hE hi => have := hi.span.1; omega

theorem Slots.chain {Q' : Nat → IrOpView → Prop} {len : Nat}
    (hQ : ∀ q op, Q' q op → q < ((drvInp plan).block i).endPc.toNat ∧ Q q op)
    (h : Slots ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false Q' s pc cu e pcE cuE len) :
    Chain ir plan i fast Q s pc cu e pcE cuE := by
  induction h with
  | nil => exact .nil _ _ _
  | cons hq hlt _ ih => exact .slot (hQ _ _ hq).1 (hQ _ _ hq).2 hlt ih

end ChainFacts

/-! ## The slices of a block -/

section Layout
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool}

/-- What a slice has to be for its emission to be a chain. `G` is the class of ordinary slots. -/
inductive SliceOk (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (fast : Bool) (Q : Nat → IrOpView → Prop) (sl : MachSlice) : Prop
  | plain (hk : slKind ir plan i sl = .plain)
      (hq : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → Q q (ir.getSlot q))
  | lone (g : WindowGuardPlan) (h : LoneOk ir plan i sl g)
      (hq : ∀ q, Strides ir (sl.startPc.toNat + 1) q → q < sl.endPc.toNat → Q q (ir.getSlot q))
  | guarded (gs : List WindowGuardPlan) (h : GuardOk ir plan i fast sl gs)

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
  ⟨hotPlan (drvInp plan), e, ((drvInp plan).block i).blockMaxCu.toNat, false, false, false, drvXmm ir (drvInp plan)⟩

variable {Q : Nat → IrOpView → Prop}

/-- A stretch of ordinary slots, as the slice loop emits it. -/
theorem body_chain {e pc cu fuel : Nat} (hn : e ≤ ir.numSlots) (hE : e ≤ ((drvInp plan).block i).endPc.toNat)
    (hG : EmittedByOp (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) (hs : Strides ir pc e)
    (hq : ∀ q, Strides ir pc q → q < e → Q q (ir.getSlot q)) (hf : e - pc < fuel) (s : EmitState) :
    Chain ir plan i fast Q s pc cu (goE ir (loneEnv ir plan i e) pc cu fuel s.toEmitTasks s.cb) e (cu + blockCuSum ir pc e) := by
  obtain ⟨len, hr, -⟩ := run_of_covered (G := fun _ _ q op => Q q op) (env := loneEnv ir plan i e) hn hmeta _ pc cu
    (Nat.le_refl _) hs hq
  exact (slots_of_run hG hr (Nat.le_refl _) fuel s hf).chain fun q op h => ⟨Nat.lt_of_lt_of_le h.1 hE, h.2⟩

/-- The lone access itself goes through `emitX64Op`. -/
theorem sliceOp_lone {g : WindowGuardPlan} {out : CodeBuf → CodeBuf} {pc cu e : Nat} (s : EmitState) (hlt : pc < e)
    (h : LoneOp g (ir.getSlot pc) out) :
    sliceOp ir (loneEnv ir plan i e) pc cu s.toEmitTasks s.cb =
      slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s := by
  rcases s with ⟨tk, b⟩
  unfold sliceOp slotOut
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte]
  generalize ir.getSlot pc = op at h
  cases h <;> rfl

theorem slice_chain (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOp (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) {sl : MachSlice} (h : SliceOk ir plan i fast Q sl)
    (hlt : sl.startPc.toNat < sl.endPc.toNat) (hE : sl.endPc.toNat ≤ ((drvInp plan).block i).endPc.toNat)
    (hs : Strides ir sl.startPc.toNat sl.endPc.toNat) (s : EmitState) :
    Chain ir plan i fast Q s sl.startPc.toNat sl.cuConsumedBefore.toNat (emitSl ir plan i s sl) sl.endPc.toNat
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) := by
  cases h with
  | plain hk hq =>
    rw [emitSl_eq ir plan i, hk]
    exact body_chain (Nat.le_trans hE hn) hE (hG _) hmeta hs hq (Nat.lt_succ_self _) s
  | guarded gs h => exact .item hE (.guarded s sl gs h) (.nil _ _ _)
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
      have hc : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm == 0 && (none : Option (UInt32 × UInt32 × UInt32)).isNone &&
          (none : Option UInt32).isNone && (((none : Option (UInt32 × UInt32 × UInt32)).isNone && (none : Option UInt32).isNone &&
            (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair.isEmpty &&
              loneHead ir sl.startPc.toNat sl.endPc.toNat) || sl.startPc.toNat + 1 == sl.endPc.toNat) &&
          X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g) = true := by
        rw [h.fresh, show X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g = true from hf]
        simpa using hform
      rw [ite_eq_left hc, emitX64SliceBody_eq]
      rfl
    have hr : Strides ir (sl.startPc.toNat + 1) sl.endPc.toNat := by
      generalize sl.endPc.toNat = e at hs hlt
      cases hs with
      | refl => omega
      | step hs => rwa [m1] at hs
    rw [es, go_succ ir (loneEnv ir plan i sl.endPc.toNat) _ _ _ _ _ hlt, sliceOp_lone _ hlt ho, opSlotAdvance_eq_slotSpan, m2, e1,
      blockCuSum_of_lt ir hlt, m1, m3, ← Nat.add_assoc]
    exact .item (by omega) (.lone s sl g h) (body_chain (Nat.le_trans hE hn) hE (hG _) hmeta hr hq (by omega) _)

theorem slices_chain (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOp (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) {l : List MachSlice} {pc cu : Nat}
    (h : SlicesOk ir plan i fast Q l pc cu) : ∀ s : EmitState,
    Chain ir plan i fast Q s pc cu (l.foldl (emitSl ir plan i) s) ((drvInp plan).block i).endPc.toNat
      ((drvInp plan).block i).blockMaxCu.toNat := by
  induction h with
  | nil => exact fun s => .nil _ _ _
  | cons sl l h hlt hE hs _ ih => exact fun s => (slice_chain hn hG hmeta h hlt hE hs s).append (ih _)

/-- **The slices of a block are a chain behind its debit**, and `blockTail` closes the block. -/
theorem block_chain {ooc : UInt32} (hn : ((drvInp plan).block i).endPc.toNat ≤ ir.numSlots)
    (hG : ∀ e, EmittedByOp (fun _ _ q op => Q q op) ir (loneEnv ir plan i e))
    (hmeta : ∀ q op, Q q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    (hooc : oocTgtAt ir (drvInp plan) i = some ooc)
    (hord : LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
      (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) = none)
    (hs : ((drvInp plan).block i).slices.isEmpty = false) (hcost : 0 < ((drvInp plan).block i).blockMaxCu.toNat)
    (h : SlicesOk ir plan i fast Q ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0) :
    Chain ir plan i fast Q (blockDebit ir plan i ooc) ((drvInp plan).block i).startPc.toNat 0
        (((drvInp plan).block i).slices.toList.foldl (emitSl ir plan i) (blockDebit ir plan i ooc))
        ((drvInp plan).block i).endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat ∧
      (hot ir (drvInp plan) (i + 1)).1 =
        blockTail ir plan i (((drvInp plan).block i).slices.toList.foldl (emitSl ir plan i) (blockDebit ir plan i ooc)) := by
  refine ⟨slices_chain hn hG hmeta h _, ?_⟩
  have hb : emitOrdinaryBlock ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i)
      ((drvInp plan).block i) (some ooc) (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2
      (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan)) =
      ((drvInp plan).block i).slices.toList.foldl (emitSl ir plan i) (blockDebit ir plan i ooc) := by
    unfold emitOrdinaryBlock
    simp only [hs, gt_iff_lt, hcost, ↓reduceIte, Bool.false_eq_true]
    rw [← Array.foldl_toList]
    rfl
  rw [hot_door hord, hooc, hb]
  rfl

end Layout

#trjitt_verify_axioms WinItem.from
#trjitt_verify_axioms WinItem.span
#trjitt_verify_axioms Chain.walk
#trjitt_verify_axioms Chain.done
#trjitt_verify_axioms slice_chain
#trjitt_verify_axioms block_chain

end Trjitt.Backend.X64BlockRun
