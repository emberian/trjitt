import Trjitt.Backend.X64RunSlots
import Trjitt.Backend.X64Inverted
import Trjitt.Backend.X64DriverTotal

/-!
# A block of x86-64 slots with its branches

`Slots` is the emission of a run of slots, state by state. `slots_of_run` shows that one slice of
`emitX64SliceBody` is such a run, and `Slots.append` joins slices. A `Slots` run of straight-line
slots is a `Straight` layout (`Slots.straight`).

`slot_step` simulates one slot at any place in the run, branches included: the host ends at the next
slot of the run, or at the label of the branch target with the unused debit returned, or the guest
halts and the host is at a trap stub. `run_block` chains it.
-/

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64OpSim (SpanStep)
open Trjitt.Backend.X64OpSimTrap (divOverflowId FaultStubEntry TrapStep)
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64CondBranch Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64RunSlots
open Trjitt.Backend.Arm64SliceSim (cu_pos_of_funded cu_pred_toInt)

/-! ## The slots of a block -/

/-- The conditional branches, with the operand ranges the decoder guarantees. -/
inductive JccOp : IrOpView → Int16 → Prop
  | imm64 (c : JmpCond) (l : Sbpf.Reg) (off : Int16) (imm : Int32) (hl : l.toNat < 11) :
      JccOp (.jcc64Imm c l off imm) off
  | imm32 (c : JmpCond) (l : Sbpf.Reg) (off : Int16) (imm : Int32) (hl : l.toNat < 11) :
      JccOp (.jcc32Imm c l off imm) off
  | reg64 (c : JmpCond) (l r : Sbpf.Reg) (off : Int16) (hl : l.toNat < 11) (hr : r.toNat < 11) :
      JccOp (.jcc64Reg c l r off) off
  | reg32 (c : JmpCond) (l r : Sbpf.Reg) (off : Int16) (hl : l.toNat < 11) (hr : r.toNat < 11) :
      JccOp (.jcc32Reg c l r off) off

theorem regOk_of_lt {r : Sbpf.Reg} (h : r.toNat < 11) : RegOk r := by
  by_cases h10 : r.toNat < 10
  · exact .inl h10
  · exact .inr (UInt8.toNat_inj.mp (by show r.toNat = 10; omega))

theorem cmpRho_lt {l r : Sbpf.Reg} (hl : l.toNat < 11) (hr : r.toNat < 11) : (cmpRho l r).toNat < 11 := by
  unfold cmpRho; split <;> assumption

theorem JccOp.any {op : IrOpView} {off : Int16} (h : JccOp op off) (vm : VmState) :
    ∃ cond cmp rho tkn, JccAny vm op cond off cmp rho tkn ∧ rho.toNat < 11 := by
  cases h with
  | imm64 c l _ imm hl => exact ⟨_, _, _, _, .imm64 c l off imm, hl⟩
  | imm32 c l _ imm hl => exact ⟨_, _, _, _, .imm32 c l off imm, hl⟩
  | reg64 c l r _ hl hr => exact ⟨_, _, _, _, .reg64 c l r off (regOk_of_lt hl) (regOk_of_lt hr), cmpRho_lt hl hr⟩
  | reg32 c l r _ hl hr => exact ⟨_, _, _, _, .reg32 c l r off (regOk_of_lt hl) (regOk_of_lt hr), cmpRho_lt hl hr⟩

/-- The conditional branches: they fall through with nothing changed but what a fused one computes. -/
inductive Branchy : IrOpView → Prop
  | jcc {op : IrOpView} {off : Int16} (h : JccOp op off) : Branchy op
  | fused (w32 isImm : Bool) (op : AluOp) (cond : JmpCond) (d : Fin 10) (src : Sbpf.Reg) (off : Int16) (a c : Int32) :
      Branchy (.fusedCmpBranch w32 isImm op cond d.val.toUInt8 src off a c)

/-- An eight-byte frame access that the vector plan does not keep in a register. -/
def FrameHome (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Prop
  | .fastFrameLoad .b8 .. | .fastFrameStoreReg .b8 .. => (X64Xmm.hint xmm pc).frame = 0
  | _ => True

/-- The slots of a block that `slot_step` covers. -/
inductive BlockOp (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Prop
  | run {op : IrOpView} (h : RunOp fast F op) (hx : FrameHome xmm pc op) : BlockOp fast F xmm pc op
  | jcc {op : IrOpView} {off : Int16} (h : JccOp op off) : BlockOp fast F xmm pc op
  | fused (w32 isImm : Bool) (op : AluOp) (cond : JmpCond) (d : Fin 10) (src : Sbpf.Reg) (off : Int16)
      (aluImm cmpImm : Int32) (hok : fusedOpOk w32 isImm op = true) (hs : isImm = false → src.toNat < 11) :
      BlockOp fast F xmm pc (.fusedCmpBranch w32 isImm op cond d.val.toUInt8 src off aluImm cmpImm)
  | ja (off : Int16) : BlockOp fast F xmm pc (.ja off)

/-- `BlockOp` as a fragment of a slice. -/
def blockFrag (fast : Bool) (F : Nat) : Frag := fun _ env pc op => BlockOp fast F env.xmm pc op

/-- A covered slot in front of `ePc`. -/
def InBlock (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (ePc pc : Nat) (op : IrOpView) : Prop :=
  pc < ePc ∧ BlockOp fast F xmm pc op

/-- A slot that can hand on to the one behind it. -/
def Falls : IrOpView → Prop
  | .ja _ | .exit => False
  | _ => True

theorem RunOp.falls {fast : Bool} {F : Nat} {op : IrOpView} (h : RunOp fast F op) : Falls op := by
  cases h with
  | alu h _ => cases h <;> trivial
  | div h _ => cases h <;> trivial
  | _ => trivial

theorem RunOp.not_branchy {fast : Bool} {F : Nat} {op : IrOpView} (h : RunOp fast F op) : ¬ Branchy op := by
  intro hb
  cases hb with
  | jcc hj => cases hj <;> cases h <;> rename_i h _ <;> cases h
  | fused => cases h <;> rename_i h _ <;> cases h

theorem RunOp.cost {fast : Bool} {F : Nat} {op : IrOpView} (h : RunOp fast F op) : opCuMax op = 1 := by
  cases h with
  | alu h _ => cases h <;> rfl
  | div h _ => cases h <;> rfl
  | _ => rfl

/-- **A slot of a hot slice is emitted by `emitX64Op`**, whichever arm of the slice loop it takes. -/
theorem sliceOp_block {fast : Bool} {F : Nat} {ir : PackedIrProg} {env : SliceEnv} {pc cu : Nat}
    (s : EmitState) (hlt : pc < env.endPc) (hslow : env.forceSlowWin = false)
    (h : BlockOp fast F env.xmm pc (ir.getSlot pc)) :
    sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc (ir.getSlot pc) env.paid cu env.win0Spilled env.win1Spilled
        false none := by
  rcases s with ⟨tk, b⟩
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow]
  generalize ir.getSlot pc = op at h
  cases h with
  | run h hx =>
    cases h with
    | alu h _ =>
      cases h with
      | reg64 op d src hp => cases op <;> first | exact hp.elim | rfl
      | reg32 op d src hp => cases op <;> first | exact hp.elim | rfl
      | imm64 op d imm hp => cases op <;> first | exact hp.elim | rfl
      | imm32 op d imm hp => cases op <;> first | exact hp.elim | rfl
      | lddw => rfl
      | endian => rfl
      | udiv64 q d imm _ => cases q <;> rfl
      | udiv32 q d imm _ => cases q <;> rfl
    | div h _ =>
      cases h with
      | reg64 sg q d src => cases sg <;> cases q <;> rfl
      | reg32 sg q d src => cases sg <;> cases q <;> rfl
      | imm64 sg q d imm => cases sg <;> cases q <;> rfl
      | imm32 sg q d imm => cases sg <;> cases q <;> rfl
    | ldx => rfl
    | stx => rfl
    | stImm => rfl
    | frameLoad w d off _ _ =>
      cases w with
      | b8 =>
        have hx : (X64Xmm.hint env.xmm pc).frame = 0 := hx
        simp only [hx, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
      | _ => rfl
    | frameStoreReg w r off _ _ _ =>
      cases w with
      | b8 =>
        have hx : (X64Xmm.hint env.xmm pc).frame = 0 := hx
        simp only [hx, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
      | _ => rfl
    | frameStoreImm => rfl
  | jcc h => cases h <;> rfl
  | fused => rfl
  | ja => rfl

/-! ## The emission of a run -/

section Emission
variable (ir : PackedIrProg) (plan : MachPlan) (paid : Int) (w0 w1 : Bool) (Q : Nat → IrOpView → Prop)

/-- The state behind slot `pc`, emitted from `s` with `cu` units of the block debit used. -/
abbrev slotOut (pc cu : Nat) (s : EmitState) (memStart : Option Nat := none) : EmitState :=
  emitX64Op ir plan s pc (ir.getSlot pc) paid cu w0 w1 false none memStart

/-- `len` slots emitted one after the other, from state `s` at `pc` with `cu` units used to state `e`
    at `pcE` with `cuE` units used. -/
inductive Slots : EmitState → Nat → Nat → EmitState → Nat → Nat → Nat → Prop
  | nil (s : EmitState) (pc cu : Nat) : Slots s pc cu s pc cu 0
  | cons {s e : EmitState} {pc cu pcE cuE len : Nat} :
      Q pc (ir.getSlot pc) → pc < ir.numSlots →
      Slots (slotOut ir plan paid w0 w1 pc cu s) (pc + (ir.getSlot pc).slotSpan)
        (cu + opCuMax (ir.getSlot pc)) e pcE cuE len →
      Slots s pc cu e pcE cuE (len + 1)

end Emission

variable {ir : PackedIrProg} {plan : MachPlan} {paid : Int} {w0 w1 : Bool} {Q : Nat → IrOpView → Prop}
  {s e : EmitState} {pc cu pcE cuE len : Nat}

theorem Slots.append (h : Slots ir plan paid w0 w1 Q s pc cu e pcE cuE len) :
    ∀ {e' : EmitState} {pcE' cuE' len' : Nat}, Slots ir plan paid w0 w1 Q e pcE cuE e' pcE' cuE' len' →
      Slots ir plan paid w0 w1 Q s pc cu e' pcE' cuE' (len' + len) := by
  induction h with
  | nil => exact fun h => h
  | cons hq hlt _ ih => exact fun h => .cons hq hlt (ih h)

theorem Slots.mono {Q' : Nat → IrOpView → Prop} (hQ : ∀ pc op, Q pc op → Q' pc op)
    (h : Slots ir plan paid w0 w1 Q s pc cu e pcE cuE len) : Slots ir plan paid w0 w1 Q' s pc cu e pcE cuE len := by
  induction h with
  | nil => exact .nil _ _ _
  | cons hq hlt _ ih => exact .cons (hQ _ _ hq) hlt ih

theorem Slots.walk (B : Nat) (h : Slots ir plan paid w0 w1 Q s pc cu e pcE cuE len) : Walk B s e := by
  induction h with
  | nil => exact Walk.refl _ _
  | cons _ _ _ ih => exact (inferInstance : Walk B _ (slotOut _ _ _ _ _ _ _ _)).trans ih

theorem Slots.cu_le (h : Slots ir plan paid w0 w1 Q s pc cu e pcE cuE len) : cu ≤ cuE := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ ih => omega

/-- The slice loop hands every slot of `G` to `emitX64Op`. -/
def EmittedByOp (G : Frag) (ir : PackedIrProg) (env : SliceEnv) : Prop :=
  ∀ (s : EmitState) (pc cu : Nat), pc < env.endPc → G ir env pc (ir.getSlot pc) →
    sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc (ir.getSlot pc) env.paid cu env.win0Spilled env.win1Spilled false none

theorem blockFrag_emitted {fast : Bool} {F : Nat} {ir : PackedIrProg} {env : SliceEnv} (hslow : env.forceSlowWin = false) :
    EmittedByOp (blockFrag fast F) ir env := fun s _ _ hlt h => sliceOp_block s hlt hslow h

/-- **One slice of the emitter is a run of slots.** The loop of `emitX64SliceBody` over a run that
    reaches the end of the slice emits exactly those slots and stops. -/
theorem slots_of_run {G : Frag} {env : SliceEnv} (hG : EmittedByOp G ir env)
    (hr : Run G ir env pc cu pcE cuE len) (hend : env.endPc ≤ pcE) :
    ∀ (fuel : Nat) (s : EmitState), env.endPc - pc < fuel →
      Slots ir env.plan env.paid env.win0Spilled env.win1Spilled (fun q op => q < env.endPc ∧ G ir env q op) s pc cu
        (goE ir env pc cu fuel s.toEmitTasks s.cb) pcE cuE len := by
  induction hr with
  | nil pc cu =>
    intro fuel s _
    rw [go_done ir env pc cu fuel _ _ hend]
    exact .nil _ _ _
  | @cons pc cu pcE cuE len hlt hnum hfrag _ ih =>
    intro fuel s hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hp := slotSpan_pos (ir.getSlot pc)
    rw [go_succ ir env pc cu f _ _ hlt, opSlotAdvance_eq_slotSpan, hG s _ _ hlt hfrag]
    exact .cons ⟨hlt, hfrag⟩ hnum (ih hend f _ (by omega))

/-- `emitX64SliceBody` over a run is a `Slots` run from the state it is entered with. -/
theorem sliceBody_slots {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {sPc ePc : Nat} (s : EmitState)
    (hr : Run (blockFrag fast F) ir ⟨plan, ePc, paid, w0, w1, false, xmm, none⟩ sPc cu pcE cuE len)
    (hend : ePc ≤ pcE) :
    Slots ir plan paid w0 w1 (InBlock fast F xmm ePc) s sPc cu
      (emitX64SliceBody ir plan s sPc ePc paid cu w0 w1 false xmm) pcE cuE len := by
  rw [emitX64SliceBody_eq]
  exact slots_of_run (env := ⟨plan, ePc, paid, w0, w1, false, xmm, none⟩) (blockFrag_emitted rfl) hr hend _ s (by simp only; omega)

/-! ## Where the run sits in the final buffer -/

/-- A guest jump target in the final table: its id is reserved, bound to an instruction boundary inside
    the image, and an offset the emission already knew at `S0` is the final one. -/
structure JumpOk (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (B : Nat) (S0 : EmitState) (id : UInt32) :
    Prop where
  fixed  : id.toNat < B
  lt     : id.toNat < offs.size
  valid  : ValidX64TargetOff cb offs[id.toNat]!.toNat
  inside : x64RemapOff cb offs offs[id.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size
  bound  : S0.targetOffs[id.toNat]! ≠ 0 → offs[id.toNat]! = S0.targetOffs[id.toNat]!

/-- The emission between `S0` and `S1` lies in the final buffer `cb`. Ids below `B` are reserved; what is
    emitted here allocates its ids in `[B, N)`. -/
structure Placed (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (T : FixedTargets) (B N : Nat)
    (S0 S1 : EmitState) : Prop where
  good    : Good B S0
  targets : S0.targets = T
  small   : Small S1
  ext     : X64Ext S1.cb cb
  ids     : S1.targetOffs.size ≤ N
  buf     : cb.bytes.size < 2 ^ 31
  jump    : ∀ tgt, JumpOk cb offs tid B S0 (resolveJumpTarget T tgt)
  inside  : ∀ s, Walk B S0 s → Walk B s S1 →
              x64RemapOff cb offs s.cb.bytes.size < (finalizeX64CodeBuf cb offs tid).1.size

section Place
variable {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {T : FixedTargets} {B N : Nat} {S0 S1 : EmitState}

theorem Placed.good_at (P : Placed cb offs tid T B N S0 S1) (h0 : Walk B S0 s) (h1 : Walk B s S1) : Good B s :=
  h0.good (h1.small P.small) P.good

theorem Placed.ext_at (P : Placed cb offs tid T B N S0 S1) (h0 : Walk B S0 s) (h1 : Walk B s S1) :
    X64Ext s.cb cb :=
  (h1.cb.ext P.small.2 (P.good_at h0 h1).wf).1.trans P.ext

theorem Placed.boundOffset_at (P : Placed cb offs tid T B N S0 S1) (h0 : Walk B S0 s) (h1 : Walk B s S1)
    (tgt : Nat) : boundOffset s (resolveJumpTarget T tgt) = S0.targetOffs[(resolveJumpTarget T tgt).toNat]! := by
  rw [boundOffset_get _ _ (P.good_at h0 h1).skip,
    h0.keep (h1.small P.small) P.good _ (P.jump tgt).fixed]

theorem Placed.target (P : Placed cb offs tid T B N S0 S1) (h0 : Walk B S0 s) (h1 : Walk B s S1) (tgt : Nat) :
    TargetOk cb offs tid (resolveJumpTarget s.targets tgt) (boundOffset s (resolveJumpTarget s.targets tgt)) := by
  have J := P.jump tgt
  rw [h0.targets, P.targets]
  refine ⟨J.lt, J.valid, fun start hs => ?_, J.inside⟩
  rw [P.boundOffset_at h0 h1] at hs ⊢
  exact J.bound ((shortBackEdge_range _ _).mp hs).1

/-- The ids a straight-line slot counts on are the ones its emission allocates. -/
theorem slotIds_le {fast : Bool} {F : Nat} {op : IrOpView} (h : RunOp fast F op) (s : EmitState) (pc cu : Nat) :
    s.targetOffs.size + slotIds op ≤ (emitX64Op ir plan s pc op paid cu w0 w1 false none).targetOffs.size := by
  have two : ∀ (s : EmitState) (r : Int) (is32 isImm : Bool) (op : AluOp) (d src : Sbpf.Reg) (imm : Int32),
      s.targetOffs.size + divIds op ≤
        (emitAluAt s ir.version pc.toUInt32 r w0 w1 is32 isImm op d src imm).targetOffs.size := by
    intro s r is32 isImm op d src imm
    rcases s with ⟨⟨_, offs, _, _, _, _, _, _, _, _⟩, _⟩
    cases op <;> first
      | exact Nat.le_refl _
      | (show offs.size + 1 ≤ (offs.push 0).size; rw [Array.size_push]; omega)
      | (show offs.size + 2 ≤ ((offs.push 0).push 0).size
         rw [Array.size_push, Array.size_push]; omega)
  cases h with
  | alu h _ => cases h <;> first | exact two _ _ _ _ _ _ _ _ | (rcases s with ⟨_, _⟩; exact Nat.le_refl _)
  | div h _ => cases h <;> exact two _ _ _ _ _ _ _ _
  | ldx | stx | stImm =>
    rcases s with ⟨⟨_, offs, _, _, _, _, _, _, _, _⟩, _⟩
    show offs.size + 1 ≤ (offs.push 0).size
    rw [Array.size_push]; omega
  | _ => exact ((inferInstance : Walk 0 s (emitX64Op ir plan s pc _ paid cu w0 w1 false none))).size

/-- **A run of straight-line slots is a `Straight` layout of the final buffer.** -/
theorem Slots.straight {fast : Bool} {F : Nat} (P : Placed cb offs tid T B N S0 S1)
    (h : Slots ir plan paid w0 w1 (fun _ op => RunOp fast F op) s pc cu e pcE cuE len) :
    Walk B S0 s → Walk B e S1 →
      Straight fast F ir plan cb offs T B N S1 paid w0 w1 pc cu s.cb.bytes.size pcE e.cb.bytes.size len := by
  induction h with
  | nil => exact fun _ _ => .nil _ _ _
  | @cons s e pc cu pcE cuE len hq hlt hr ih =>
    intro h0 h1
    have hw1 : Walk B s (slotOut ir plan paid w0 w1 pc cu s) := inferInstance
    have hw2 := (hr.walk B).trans h1
    have G := P.good_at h0 (hw1.trans hw2)
    have hc := RunOp.cost hq
    have i := ih (h0.trans hw1) h1
    rw [hc] at i
    refine .cons (b := s.cb) (tk := s.toEmitTasks) hq hlt G.wf (h0.targets.trans P.targets) G.base ?_ hw2.tasks
      (P.ext_at (h0.trans hw1) hw2) i
    have h2 : s.targetOffs.size + slotIds (ir.getSlot pc) ≤ (slotOut ir plan paid w0 w1 pc cu s).targetOffs.size :=
      slotIds_le (ir := ir) (plan := plan) (paid := paid) (w0 := w0) (w1 := w1) hq s pc cu
    have h3 := hw2.size
    have h4 := P.ids
    have h5 : s.targets.skip = 0 := G.skip
    show s.targetOffs.size + _ + s.targets.skip ≤ N
    omega

end Place

/-! ## One slot, branches included -/

/-- One guest step that charges `c` units and goes on. -/
def Took (ir : PackedIrProg) (sys : SyscallHandler) (c : Nat) (st st' : PackedIrState) : Prop :=
  (stepPackedIr ir sys st = .cont st' ∧ c = 1) ∨
    ∃ short, stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c

/-- Guest steps that go on, `n` units in all. -/
inductive GPath (ir : PackedIrProg) (sys : SyscallHandler) : Nat → PackedIrState → PackedIrState → Prop
  | refl (st : PackedIrState) : GPath ir sys 0 st st
  | step {c n : Nat} {st st' st'' : PackedIrState} :
      Took ir sys c st st' → GPath ir sys n st' st'' → GPath ir sys (n + c) st st''

/-- Where a branch at slot `pc` goes when it is taken. -/
def BranchTo (pc tgt : Nat) : IrOpView → Prop
  | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    tgt = jumpTargetPc pc off
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => tgt = jumpTargetPc (pc + 1) off
  | _ => False

theorem JccOp.branchTo {op : IrOpView} {off : Int16} (h : JccOp op off) (pc : Nat) :
    BranchTo pc (jumpTargetPc pc off) op := by cases h <;> rfl

/-- The guest is at `pc` with `c` units still needed for the rest of the block and debit `d` held,
    and the host is at image offset `off` under the invariant of the straight-line slots. -/
structure Cursor (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site) (top : Nat)
    (fast : Bool) (F : Nat) (img : ByteArray) (off : Nat) (d : Int) (c : Nat) (pc : Nat) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  pc   : st.vm.pc = pc
  cold : st.coldMidBlock = false
  fund : (c : Int) ≤ st.vm.cu.toInt
  rel  : X64Boundary s st d
  at_  : X64At feat env.code.base img off s
  inv  : RunInv ver cfg feat env L top fast F st s

/-- What the program and the site have to satisfy for a block with debit `paid`. -/
structure BlockCtx (ver : Version) (ir : PackedIrProg) (L : X64Site) (T : FixedTargets) (paid : Int) : Prop where
  wf   : OperandWf ir
  gaps : ir.cfg.enableStackFrameGaps = false
  ver  : ir.version = ver
  bias : T.frameBias = L.bias
  le   : L.bias ≤ 3968
  paid : paid.natAbs < 2 ^ 29

section Step
variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler}
  {H : HostCallContract ver a.profile env sys} {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32}
  {T : FixedTargets} {B N : Nat} {S0 S1 : EmitState} {L : X64Site} {top F : Nat} {fast : Bool}
  {st : PackedIrState} {ms : X64Arch.MachineState} {g : HostSide} {d : Int} {c off : Nat}

/-- The step moved nothing in guest memory, under any layout, and kept the vector registers. -/
def Calmly (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site) (top : Nat)
    (st : PackedIrState) (s : State) (st' : PackedIrState) (t : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  st'.vm.mem = st.vm.mem ∧ t.cpu.vec = s.cpu.vec ∧ ∀ HL, MemInv ver cfg feat env HL L top st s → MemInv ver cfg feat env HL L top st' t

/-- A register-only step moves the cursor. -/
theorem cursor_of_span {img : ByteArray} {k_cu c' : Nat} {d' : Int} {next off' : Nat} (hc : c' + k_cu ≤ c)
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F img off d c pc st ms.1)
    (h : SpanStep a (Quiet a.profile.feat) env.code.base img ir sys st ms k_cu d' next off') :
    ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys k_cu st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      Cursor ver ir.cfg a.profile.feat env L top fast F img off' d' c' next st' mt.1 ∧
      Calmly ver ir.cfg a.profile.feat env L top st ms.1 st' mt.1 := by
  obtain ⟨st', mt, k, h1, h2, h3, _, h5, h6, h7, h8, hq⟩ := h
  obtain ⟨HL, hM⟩ := C.inv.mem
  have hM' := memInv_quiet hq hM
  have hf := C.fund
  refine ⟨st', mt, k, h1, X64Arch.stepN_oracle_of_machine a H g h6, ⟨h2, h5, ?_, h7, h8, ⟨HL, hM'⟩,
    fun hfast => framePos_of hM hM' hq.2.2.2 (C.inv.frame hfast)⟩, hq.2.1, hq.vec, fun _ h => memInv_quiet hq h⟩
  rw [h3, int64_sub_nat_toInt_exact _ k_cu (by omega)]
  omega

/-- The four ways out of a slot: on to the next one (never behind a `ja`), off to a branch target,
    a halt at a stub, or a refused store (`RunLost`). -/
def SlotEnd (H : HostCallContract ver a.profile env sys) (L : X64Site) (top : Nat) (fast : Bool) (F : Nat)
    (E : EmitState) (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (T : FixedTargets) (ir : PackedIrProg)
    (offN : Nat) (dN : Int) (cN pcN pc : Nat) (β : Int) (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide) : Prop :=
  (∃ (k_cu : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys k_cu st st' ∧
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧ Falls (ir.getSlot pc) ∧
    Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1 offN dN cN pcN st' mt.1 ∧
    (Branchy (ir.getSlot pc) → Calmly ver ir.cfg a.profile.feat env L top st ms.1 st' mt.1)) ∨
  (∃ (k_cu tgt : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys k_cu st st' ∧
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧ BranchTo pc tgt (ir.getSlot pc) ∧
    Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[(resolveJumpTarget T tgt).toNat]!.toNat) dN cN tgt st' mt.1) ∨
  RunHalt a H ir.cfg L top E cb offs tid ir β st ms g ∨
  RunLost a H ir.cfg L top E cb offs tid ir β st ms g

/-- The ALU half of a fused branch is a prefix of the slot. -/
theorem fused_half_grew {redirect : Option (UInt32 × Bool)} (s : EmitState) (pc cu : Nat) (w32 isImm : Bool) (op : AluOp) (cond : JmpCond)
    (d src : Sbpf.Reg) (brOff : Int16) (aluImm cmpImm : Int32) (hd : fusedWritesDst op = true) :
    Grew (emitAluAt s ir.version pc.toUInt32 (paid - (cu + 1)) w0 w1 w32 isImm op d src aluImm).cb
      (emitX64Op ir plan s pc (.fusedCmpBranch w32 isImm op cond d src brOff aluImm cmpImm) paid cu w0 w1
        false redirect).cb := by
  unfold emitX64Op
  simp only [hd, ↓reduceIte]
  rcases redirect with _ | ⟨_, _⟩ <;> infer_instance

/-- A dividing half allocates its fault ids. -/
theorem fused_ids {redirect : Option (UInt32 × Bool)} (s : EmitState) (pc cu : Nat) (w32 isImm : Bool) {op : AluOp} (cond : JmpCond)
    (d src : Sbpf.Reg) (brOff : Int16) (aluImm cmpImm : Int32) (ht : ¬ NoTrap op) :
    s.targetOffs.size + divIds op ≤ (emitX64Op ir plan s pc (.fusedCmpBranch w32 isImm op cond d src brOff aluImm cmpImm)
      paid cu w0 w1 false redirect).targetOffs.size := by
  rcases s with ⟨⟨_, offs, _, _, _, _, _, _, _, _⟩, _⟩
  cases op <;> first
    | exact absurd trivial ht
    | (show offs.size + 1 ≤ (offs.push 0).size; rw [Array.size_push]; omega)
    | (show offs.size + 2 ≤ ((offs.push 0).push 0).size
       rw [Array.size_push, Array.size_push]; omega)

/-- A fused branch halts only at a dividing half, whose stubs its emission allocated. -/
theorem fused_traps {redirect : Option (UInt32 × Bool)} {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {d : Fin 10} {src : Sbpf.Reg} {brOff : Int16}
    {aluImm cmpImm : Int32} {tk : EmitTasks} {b : CodeBuf} {E : EmitState} {r dT : Int} (hok : fusedOpOk w32 isImm op = true)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fusedCmpBranch w32 isImm op cond d.val.toUInt8 src brOff aluImm cmpImm)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt) (hr : r = paid - (cu + 1))
    (hE : TasksLe (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fusedCmpBranch w32 isImm op cond d.val.toUInt8 src brOff
      aluImm cmpImm) paid cu w0 w1 false redirect) E)
    (h : FusedTraps op a env.code.base cb offs tid tk ir sys st ms dT) :
    TrapOf E (stubZero tk) st.vm.pc.toUInt32 r .divByZeroOrOverflow ∧
      TrapOf E (divOverflowId tk op) st.vm.pc.toUInt32 r .divByZeroOrOverflow := by
  have ht : trapsOnDiv op = true := by
    have hhalt : ∃ vm', stepPackedIr ir sys st = .halt .divByZeroOrOverflow vm' := by
      rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact ⟨_, h⟩
    obtain ⟨vm', hhalt⟩ := hhalt
    have hno : ¬ NoTrap op := fun hn' => by
      obtain ⟨v, hv⟩ := noTrap_val (ver := ir.version) (vm := st.vm) hok hn' d.val.toUInt8 src aluImm
      obtain ⟨short, h2⟩ := guest_fused_cont (sys := sys) hcu hpc hcold hop hv hfund
      rw [h2] at hhalt
      cases hhalt
    cases op <;> first | rfl | exact absurd trivial hno
  subst hr
  refine traps_of_div (tk := tk) (b := b) (ir := ir) (w0 := w0) (w1 := w1) (is32 := w32) (isImm := isImm) (op := op)
    (d := d.val.toUInt8) (src := src) (imm := aluImm) ht (TasksLe.trans ?_ hE)
  have hd : fusedWritesDst op = true := by cases op <;> first | rfl | exact absurd ht (by decide)
  unfold emitX64Op
  simp only [hd, ↓reduceIte]
  exact .of_eq rfl rfl rfl rfl

/-- Both branch directions have the same ALU prefix and fault allocation. -/
theorem fused_prefix_wf {redirect : Option (UInt32 × Bool)} {w32 isImm : Bool} {op : AluOp} {cond : JmpCond}
    {dst src : Sbpf.Reg} {off : Int16} {aluImm cmpImm : Int32} {tk : EmitTasks} {b : CodeBuf}
    (hw : CodeBufFixupsWf b) (hbuf : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ pc
      (.fusedCmpBranch w32 isImm op cond dst src off aluImm cmpImm) paid cu w0 w1 false redirect).cb cb)
    (hd : fusedWritesDst op = true) :
    CodeBufFixupsWf (emitAluAt ⟨tk, b⟩ ir.version pc.toUInt32 (paid - (cu + 1)) w0 w1
      w32 isImm op dst src aluImm).cb := by
  have hg := fused_half_grew (redirect := redirect) (ir := ir) (plan := plan) (paid := paid) (w0 := w0) (w1 := w1) ⟨tk, b⟩ pc cu
    w32 isImm op cond dst src off aluImm cmpImm hd
  have hle := Nat.le_trans hg.le ext.bytes.1
  exact (((inferInstance : Walk 0 (⟨tk, b⟩ : EmitState) (emitAluAt ⟨tk, b⟩ ir.version pc.toUInt32
    (paid - (cu + 1)) w0 w1 w32 isImm op dst src aluImm)).cb).ext (by omega) hw).2

theorem fused_stubs {redirect : Option (UInt32 × Bool)} {w32 isImm : Bool} {op : AluOp} {cond : JmpCond}
    {dst src : Sbpf.Reg} {off : Int16} {aluImm cmpImm : Int32} {tk : EmitTasks} {b : CodeBuf}
    (I : ImageOk a H ir.cfg cb offs tid T B N) (G : Good B ⟨tk, b⟩)
    (hsz : (emitX64Op ir plan ⟨tk, b⟩ pc
      (.fusedCmpBranch w32 isImm op cond dst src off aluImm cmpImm) paid cu w0 w1 false redirect).targetOffs.size ≤ N)
    (hnt : ¬ NoTrap op) : StubsOk cb offs tid (stubZero tk) (divOverflowId tk op) := by
  have h2 := fused_ids (redirect := redirect) (ir := ir) (plan := plan) (paid := paid) (w0 := w0) (w1 := w1) ⟨tk, b⟩ pc cu
    w32 isImm cond dst src off aluImm cmpImm hnt
  have hsk' : tk.targets.skip = 0 := G.skip
  have h2' : tk.targetOffs.size + divIds op ≤ N := Nat.le_trans h2 hsz
  have ht : trapsOnDiv op = true := by cases op <;> first | rfl | exact absurd trivial hnt
  obtain ⟨hp, j, hj, ej⟩ := divIndices tk ht
  have hb' : B ≤ tk.targetOffs.size := G.base
  have fr : ∀ i, B ≤ i → i < N → i.toUInt32.toNat = i := fun i _ hi =>
    toUInt32_toNat_of_lt (Nat.lt_of_lt_of_le hi I.id32)
  have e0 : (stubZero tk).toNat = tk.targetOffs.size := by
    unfold stubZero; rw [hsk']; exact fr _ hb' (by omega)
  have e1 : (divOverflowId tk op).toNat = tk.targetOffs.size + j := by
    rw [ej, hsk']; exact fr _ (by omega) (by omega)
  have b0 := I.bound tk.targetOffs.size hb' (by omega)
  have b1 := I.bound (tk.targetOffs.size + j) (by omega) (by omega)
  have hN := I.ids
  exact ⟨by rw [e0]; omega, by rw [e0]; exact b0.1, by rw [e0]; exact b0.2, by rw [e1]; omega,
    by rw [e1]; exact b1.1, by rw [e1]; exact b1.2, I.buf⟩

#trjitt_verify_axioms fused_half_grew
#trjitt_verify_axioms fused_ids
#trjitt_verify_axioms fused_traps
#trjitt_verify_axioms fused_prefix_wf
#trjitt_verify_axioms fused_stubs

/-- The selector requires a branch, so the ordinary straight-line cases cannot occur. -/
theorem RunOp.no_cond {op : IrOpView} (h : RunOp fast F op) (pc : Nat) : condTarget pc op = none := by
  cases h with
  | alu h _ => cases h <;> rfl
  | div h _ => cases h <;> rfl
  | _ => rfl

/-- An inverted conditional goes straight to a public label on both outcomes.
    The host never enters the ordinary block tail. A fused division can still
    halt at its own stub, with the first unit of the pair consumed. -/
theorem inverted_step {xmm : X64Xmm.Plan} {β : Int} {dst endPc : Nat}
    (I : ImageOk a H ir.cfg cb offs tid T B N) (P : Placed cb offs tid T B N S0 S1)
    (h0 : Walk B S0 s)
    (hout : S1 = emitInverted ir plan s pc endPc paid cu)
    (hlabel : offs[(resolveJumpTarget T dst).toNat]!.toNat = S1.cb.bytes.size)
    (hcond : condTarget pc (ir.getSlot pc) = some dst)
    (hend : pc + opSlotAdvance (ir.getSlot pc) = endPc)
    (hop : BlockOp fast F xmm pc (ir.getSlot pc)) (hlt : pc < ir.numSlots)
    (hcuB : paid.natAbs + cu + opCuMax (ir.getSlot pc) < 2 ^ 30)
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs s.cb.bytes.size) (paid - cu + β) (opCuMax (ir.getSlot pc)) pc st ms.1) :
    (∃ (tgt : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
      Took ir sys (opCuMax (ir.getSlot pc)) st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      (BranchTo pc tgt (ir.getSlot pc) ∨ tgt = endPc) ∧
      Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (X64Inverted.target T cb offs tgt) (paid - (cu + opCuMax (ir.getSlot pc)) + β) 0 tgt st' mt.1) ∨
    RunHalt a H ir.cfg L top S1 cb offs tid ir β st ms g := by
  have hw : Walk B s S1 := by rw [hout]; unfold emitInverted; infer_instance
  have G := P.good_at h0 hw
  have hT := h0.targets.trans P.targets
  have ext := P.ext
  have ids := P.ids
  have jump := P.jump endPc
  have tasks : TasksLe (emitInverted ir plan s pc endPc paid cu) S1 := by rw [← hout]; exact (Walk.refl B _).tasks
  rw [hout] at ext ids hlabel
  obtain ⟨HL, hM⟩ := C.inv.mem
  have hpc := C.pc
  subst hpc
  subst hT
  rcases s with ⟨tk, b⟩
  generalize hopv : ir.getSlot st.vm.pc = op at hop hcond hend hcuB C ⊢
  have hfund := C.fund
  have hrel := C.rel
  cases hop with
  | run hr _ => rw [RunOp.no_cond hr] at hcond; contradiction
  | ja => contradiction
  | jcc hj =>
    rename_i off
    have hc : opCuMax op = 1 := by cases hj <;> rfl
    have hsp : opSlotAdvance op = 1 := by cases hj <;> rfl
    have ht : condTarget st.vm.pc op = some (jumpTargetPc st.vm.pc off) := by cases hj <;> rfl
    rw [ht] at hcond
    cases hcond
    rw [hsp] at hend
    subst endPc
    rw [hc] at hfund C ⊢
    have hn : paid - (cu : Int) + β = (paid - ((cu : Int) + 1) + β) + 1 := by omega
    rw [hn] at hrel
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 0) (by omega)
    obtain ⟨cond, cmp, rho, tkn, hany, hrho⟩ := hj.any st.vm
    have h := X64Inverted.jcc_inverted a env.code.base (sys := sys) hany hcu hlt C.cold hopv (srcOk_of hM hrho)
      hrel G.wf I.wf P.buf ext hlabel jump.lt jump.valid jump.inside C.at_
    have h := X64OpSim.SlotStep.toSpan (h.weaken fun _ _ _ _ q => q.quiet)
    obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (c' := 0) (by omega) C h
    refine .inl ⟨_, st', mt, k, r.1, r.2.1, ?_, r.2.2.1⟩
    cases tkn
    · exact .inr rfl
    · exact .inl (hj.branchTo _)
  | fused w32 isImm op cond d src off aluImm cmpImm hok hs =>
    have hc : opCuMax (.fusedCmpBranch w32 isImm op cond d.val.toUInt8 src off aluImm cmpImm) = 2 := rfl
    change some (jumpTargetPc (st.vm.pc + 1) off) = some dst at hcond
    cases hcond
    change st.vm.pc + 2 = endPc at hend
    subst endPc
    rw [hc] at hfund hcuB C ⊢
    have hn : paid - (cu : Int) + β = (paid - ((cu : Int) + 2) + β) + 2 := by omega
    rw [hn] at hrel
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := 1) (by omega)
    have raw := ext
    unfold emitInverted at raw ids tasks
    rw [hopv] at raw ids tasks
    have h := X64Inverted.fused_inverted a env.code.base (sys := sys) (tk := tk) (plan := plan)
      hok (fun hi => srcOk_of hM (hs hi)) hcu hlt C.cold hopv (by omega)
      hrel G.wf I.wf P.buf (fused_prefix_wf G.wf P.buf raw)
      ext hlabel (fused_stubs I G ids) jump.lt jump.valid jump.inside C.at_
    rcases h with ⟨v, tkn, _, _, h⟩ | h
    · obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (c' := 0) (by omega) C h
      refine .inl ⟨_, st', mt, k, r.1, r.2.1, ?_, r.2.2.1⟩
      cases tkn
      · exact .inr rfl
      · exact .inl rfl
    · have hr := fused_traps (paid := paid) (cu := cu) (E := S1) (r := paid - (cu + 1))
        hok hcu hlt C.cold hopv (by omega) rfl tasks h
      have hrew : paid - ((cu : Int) + 2) + β + 1 = paid - ((cu : Int) + 1) + β := by omega
      rw [hrew] at h
      rcases h with h | h
      · exact .inr (halt_of_trap hM hr.1 (by omega) (by decide) h hlt ⟨rfl, rfl, rfl⟩)
      · exact .inr (halt_of_trap hM hr.2 (by omega) (by decide) h hlt ⟨rfl, rfl, rfl⟩)

#trjitt_verify_axioms RunOp.no_cond
#trjitt_verify_axioms inverted_step

/-- **One slot of a block**, wherever it stands in the emission. -/
theorem slot_step {xmm : X64Xmm.Plan} {β : Int} (X : BlockCtx ver ir L T paid)
    (I : ImageOk a H ir.cfg cb offs tid T B N) (P : Placed cb offs tid T B N S0 S1)
    (h0 : Walk B S0 s) (h1 : Walk B (slotOut ir plan paid w0 w1 pc cu s) S1)
    (hop : BlockOp fast F xmm pc (ir.getSlot pc)) (hlt : pc < ir.numSlots)
    (hcost : opCuMax (ir.getSlot pc) ≤ c) (hcuB : paid.natAbs + cu + opCuMax (ir.getSlot pc) < 2 ^ 30)
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs s.cb.bytes.size) (paid - cu + β) c pc st ms.1) :
    SlotEnd H L top fast F S1 cb offs tid T ir
      (x64RemapOff cb offs (slotOut ir plan paid w0 w1 pc cu s).cb.bytes.size)
      (paid - (cu + opCuMax (ir.getSlot pc)) + β) (c - opCuMax (ir.getSlot pc))
      (pc + (ir.getSlot pc).slotSpan) pc β st ms g := by
  have hws : Walk B s (slotOut ir plan paid w0 w1 pc cu s) := inferInstance
  have hs1 := hws.trans h1
  have G := P.good_at h0 hs1
  have hT : s.targets = T := h0.targets.trans P.targets
  have ext := P.ext_at (h0.trans hws) h1
  have hnext := P.inside _ (h0.trans hws) h1
  have ht := P.target h0 hs1
  have hin : Walk B S0 s := h0
  obtain ⟨HL, hM⟩ := C.inv.mem
  have hpc := C.pc
  subst hpc
  have hfund := C.fund
  have hrel := C.rel
  have hsk : s.targets.skip = 0 := G.skip
  have hBs := G.base
  have hsz : (slotOut ir plan paid w0 w1 st.vm.pc cu s).targetOffs.size ≤ N := Nat.le_trans h1.size P.ids
  subst hT
  rcases s with ⟨tk, b⟩
  dsimp only [slotOut] at *
  generalize hopv : ir.getSlot st.vm.pc = op at hop hcost hcuB ext hnext hsz ⊢
  cases hop with
  | run hr hx =>
    have hc := RunOp.cost hr
    rw [hc] at hcost hcuB ⊢
    have hsk' : tk.targets.skip = 0 := hsk
    have hids : tk.targetOffs.size + slotIds op ≤ _ := slotIds_le (ir := ir) (plan := plan) (paid := paid) (w0 := w0) (w1 := w1) hr ⟨tk, b⟩ st.vm.pc cu
    have hn : paid - (cu : Int) + β = (paid - ((cu + 1 : Nat) : Int)) + 1 + β := by omega
    rw [hn] at hrel
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := c - 1) (by omega)
    have R := run_slot (H := H) (g := g) (plan := plan) (cuB := cu) (paid := paid) (w0 := w0) (w1 := w1)
      (n := paid - ((cu + 1 : Nat) : Int)) (β := β) (fast := fast) (F := F) (tk := tk) (b := b) I X.wf (by rw [hopv]; exact hr) X.gaps X.ver
      X.bias X.le hBs (by rw [hopv, hsk']; exact Nat.le_trans hids hsz) h1.tasks (by unfold X64OpSimRaw.restCu; omega) (by omega) hcu hlt C.cold C.inv hrel G.wf
      (by rw [hopv]; exact ext) C.at_
    rw [hopv] at R
    rcases R with ⟨st', mt, k, r1, r2, r3, _, r5, r6, r7, r8, r9⟩ | h | h
    · refine .inl ⟨1, st', mt, k, .inl ⟨r1, rfl⟩, r6, by rw [hopv]; exact RunOp.falls hr, ⟨r2, r5, ?_, ?_, r8, r9⟩,
        fun hb => absurd hb (by rw [hopv]; exact RunOp.not_branchy hr)⟩
      · rw [r3, cu_pred_toInt (by omega)]; omega
      · rwa [show paid - ((cu : Int) + ((1 : Nat) : Int)) + β = paid - ((cu + 1 : Nat) : Int) + β by omega]
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  | ja off =>
    have hc : opCuMax (.ja off) = 1 := rfl
    rw [hc] at hcost hcuB ⊢
    have hn : paid - (cu : Int) + β = (paid - ((cu : Int) + 1) + β) + 1 := by omega
    rw [hn] at hrel
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := c - 1) (by omega)
    have eS := sliceOp_block (ir := ir) (env := ⟨plan, st.vm.pc + 1, paid, w0, w1, false, xmm, none⟩) (cu := cu)
      (fast := fast) (F := F) ⟨tk, b⟩ (Nat.lt_succ_self _) rfl (by rw [hopv]; exact .ja off)
    rw [hopv] at eS
    have t := ht (jumpTargetPc st.vm.pc off)
    have h := sim_ja_emitted a env.code.base (sys := sys)
      (env := ⟨plan, st.vm.pc + 1, paid, w0, w1, false, xmm, none⟩) (tk := tk) (cuCur := cu) hcu hlt
      (Nat.lt_succ_self _) C.cold hopv hrel G.wf I.wf
      (by rw [eS]; exact ext) P.buf t.lt t.valid
      (fun hne => by
        have e := P.boundOffset_at hin hs1 (jumpTargetPc st.vm.pc off)
        rw [e] at hne ⊢
        exact (P.jump _).bound hne)
      t.inImg I.size C.at_
    obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (d' := paid - (cu + 1) + β) (c' := c - 1) (k_cu := 1) (by omega) C
      (X64OpSim.SlotStep.toSpan h)
    exact .inr (.inl ⟨1, _, st', mt, k, r.1, r.2.1, by rw [hopv]; rfl, r.2.2.1⟩)
  | jcc hj =>
    rename_i off
    have hc : opCuMax op = 1 := by cases hj <;> rfl
    have hsp : op.slotSpan = 1 := by cases hj <;> rfl
    rw [hc] at hcost hcuB ⊢
    rw [hsp]
    have hn : paid - (cu : Int) + β = (paid - ((cu : Int) + 1) + β) + 1 := by omega
    rw [hn] at hrel
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := c - 1) (by omega)
    obtain ⟨cond, cmp, rho, tkn, hany, hrho⟩ := hj.any st.vm
    have h := jcc_emitX64Op a env.code.base (sys := sys) hany hcu hlt C.cold hopv (srcOk_of hM hrho) hrel G.wf
      I.wf P.buf ext (ht _) hnext C.at_
    have h := X64OpSim.SlotStep.toSpan (h.weaken fun _ _ _ _ q => q.quiet)
    cases tkn with
    | true =>
      obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (c' := c - 1) (by omega) C h
      exact .inr (.inl ⟨1, _, st', mt, k, r.1, r.2.1, by rw [hopv]; exact hj.branchTo _, r.2.2.1⟩)
    | false =>
      obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (c' := c - 1) (by omega) C h
      exact .inl ⟨1, st', mt, k, r.1, r.2.1, by rw [hopv]; cases hj <;> trivial, r.2.2.1, fun _ => r.2.2.2⟩
  | fused w32 isImm op cond d src off aluImm cmpImm hok hs =>
    have hc : opCuMax (.fusedCmpBranch w32 isImm op cond d.val.toUInt8 src off aluImm cmpImm) = 2 := rfl
    rw [hc] at hcost hcuB ⊢
    have hn : paid - (cu : Int) + β = (paid - ((cu : Int) + 2) + β) + 2 := by omega
    rw [hn] at hrel
    have hcu : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := c - 1) (by omega)
    have h := fused_emitX64Op a env.code.base (sys := sys) (tk := tk) (plan := plan) (w0 := w0) (w1 := w1)
      (slow := false) hok (fun hi => srcOk_of hM (hs hi)) hcu hlt C.cold hopv (by omega)
      hrel G.wf I.wf P.buf
      (fused_prefix_wf (redirect := none) G.wf P.buf ext)
      ext (fused_stubs (redirect := none) I G hsz)
      (ht _) hnext C.at_
    rcases h with ⟨v, tkn, _, _, h⟩ | h
    · cases tkn with
      | true =>
        obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (c' := c - 2) (by omega) C h
        exact .inr (.inl ⟨2, _, st', mt, k, r.1, r.2.1, by rw [hopv]; rfl, r.2.2.1⟩)
      | false =>
        obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := g) (c' := c - 2) (by omega) C h
        exact .inl ⟨2, st', mt, k, r.1, r.2.1, by rw [hopv]; trivial, r.2.2.1, fun _ => r.2.2.2⟩
    · have hr := fused_traps (redirect := none) (paid := paid) (cu := cu) (E := S1) (r := paid - (cu + 1)) hok hcu hlt C.cold hopv (by omega)
        rfl (by have e := h1.tasks; rwa [hopv] at e) h
      have hrew : paid - ((cu : Int) + 2) + β + 1 = paid - ((cu : Int) + 1) + β := by omega
      rw [hrew] at h
      rcases h with h | h
      · exact .inr (.inr (.inl (halt_of_trap hM hr.1 (by omega) (by decide) h hlt ⟨rfl, rfl, rfl⟩)))
      · exact .inr (.inr (.inl (halt_of_trap hM hr.2 (by omega) (by decide) h hlt ⟨rfl, rfl, rfl⟩)))

/-! ## A run of slots -/

theorem BlockOp.cost_pos {xmm : X64Xmm.Plan} {op : IrOpView} (h : BlockOp fast F xmm pc op) : 1 ≤ opCuMax op := by
  cases h with
  | run h _ => exact Nat.le_of_eq (RunOp.cost h).symm
  | jcc h => cases h <;> exact Nat.le_refl 1
  | fused => exact Nat.le_succ 1
  | ja => exact Nat.le_refl 1

/-- These slots cost what the block's debit counts for them. -/
theorem BlockOp.took_cost {xmm : X64Xmm.Plan} {k : Nat} {st' : PackedIrState} (h : BlockOp fast F xmm pc (ir.getSlot pc)) (hcu : ¬ st.vm.cu ≤ 0)
    (hlt : pc < ir.numSlots) (hpc : st.vm.pc = pc) (hcold : st.coldMidBlock = false) (t : Took ir sys k st st') : k = opCuMax (ir.getSlot pc) := by
  subst hpc
  unfold Took at t
  rw [Arm64SliceSim.stepPackedIr_hot hcu hlt hcold rfl] at t
  generalize ir.getSlot st.vm.pc = op at h t ⊢
  have one : (∀ s d t' sv, stepOpView ir sys op s false ≠ .contSpan d t' sv) → k = 1 := fun hn => by
    rcases t with ⟨-, h⟩ | ⟨_, h, -⟩
    · exact h
    · exact absurd h (hn _ _ _ _)
  cases h with
  | run h _ =>
    rw [RunOp.cost h]
    refine one fun s d t' sv => ?_
    cases h with
    | alu h _ => cases h <;> (simp only [stepOpView]; first | (intro e; cases e; done) | (split <;> intro e <;> cases e))
    | div h _ => cases h <;> (simp only [stepOpView]; split <;> intro e <;> cases e)
    | _ => simp only [stepOpView]; first | (split <;> intro e <;> cases e; done) | (intro e; cases e)
  | jcc h => cases h <;> exact one fun s d t' sv => by simp only [stepOpView]; intro e; cases e
  | ja => exact one fun s d t' sv => by simp only [stepOpView]; intro e; cases e
  | fused =>
    show k = 2
    rcases t with ⟨h, -⟩ | ⟨_, h, h1⟩ <;> simp only [stepOpView] at h <;> repeat' split at h
    all_goals first | (cases h; done) | (injection h with e1; omega)

/-- **A run of slots with its branches.** The guest goes through the whole run and the host is behind it;
    or a branch at one of its slots is taken and the host is at the label of its target; or the guest halts
    at one slot and the host is at that slot's trap stub; or a store is refused because the meter is below 0. -/
theorem run_block {xmm : X64Xmm.Plan} {ePc : Nat} (X : BlockCtx ver ir L T paid)
    (I : ImageOk a H ir.cfg cb offs tid T B N) (P : Placed cb offs tid T B N S0 S1)
    (h : Slots ir plan paid w0 w1 (InBlock fast F xmm ePc) s pc cu e pcE cuE len)
    (hcuB : paid.natAbs + cuE < 2 ^ 30) (hend : ePc ≤ pcE) :
    Walk B S0 s → Walk B e S1 → ∀ (β : Int) (c : Nat) (st : PackedIrState) (ms : X64Arch.MachineState),
      Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs s.cb.bytes.size) (paid - cu + β) (c + (cuE - cu)) pc st ms.1 →
      ∃ (j : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), GPath ir sys j st st' ∧
        StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
        ((j = cuE - cu ∧ Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
            (x64RemapOff cb offs e.cb.bytes.size) (paid - cuE + β) c pcE st' mt.1 ∧
            ∀ l fuel, (len = 0 → Falls (ir.getSlot l)) → ePc - pc < fuel →
              Falls (ir.getSlot (blockEndsUnconditional.go ir ePc pc l fuel))) ∨
          (∃ q tgt, j ≤ cuE - cu ∧ BranchTo q tgt (ir.getSlot q) ∧
            Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
              (x64RemapOff cb offs offs[(resolveJumpTarget T tgt).toNat]!.toNat)
              (paid - (cu + j) + β) (c + (cuE - cu) - j) tgt st' mt.1) ∨
          RunHalt a H ir.cfg L top S1 cb offs tid ir β st' mt g ∨
          RunLost a H ir.cfg L top S1 cb offs tid ir β st' mt g) := by
  induction h with
  | nil s pc cu =>
    refine fun _ _ β c st ms C => ⟨0, st, ms, 0, .refl _, .zero _, .inl ⟨by omega, ?_, fun l fuel hl hf => ?_⟩⟩
    · simpa only [Nat.sub_self, Nat.add_zero] using C
    · cases fuel with
      | zero => omega
      | succ f => rw [blockEndsUnconditional.go]; simp only [ge_iff_le, hend, ↓reduceIte]; exact hl rfl
  | @cons s e pc cu pcE cuE len hq hlt hr ih =>
    intro h0 h1 β c st ms C
    have hw1 : Walk B s (slotOut ir plan paid w0 w1 pc cu s) := inferInstance
    have hw2 := (hr.walk B).trans h1
    have hle := hr.cu_le
    have hcost_op := hq.2.cost_pos
    have hcu1 : ¬ st.vm.cu ≤ 0 := cu_pos_of_funded (m := c + (cuE - cu) - 1) (by have := C.fund; omega)
    rcases slot_step (g := g) X I P h0 hw2 hq.2 hlt (by omega) (by omega) C with
      ⟨k_cu, st', mt, k, t1, t2, tf, C', -⟩ | ⟨k_cu, tgt, st', mt, k, t1, t2, t3, C'⟩ | hh | hlost
    · have hkcu : k_cu = opCuMax (ir.getSlot pc) := hq.2.took_cost hcu1 hlt C.pc C.cold t1
      have hC' : Cursor ver ir.cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs (slotOut ir plan paid w0 w1 pc cu s).cb.bytes.size)
          (paid - (cu + opCuMax (ir.getSlot pc)) + β) (c + (cuE - (cu + opCuMax (ir.getSlot pc))))
          (pc + (ir.getSlot pc).slotSpan) st' mt.1 := by
        exact cast (by congr 1 <;> omega) C'
      obtain ⟨j, st'', mu, k', p1, p2, p3⟩ := ih hcuB hend (h0.trans hw1) h1 β c st' mt hC'
      refine ⟨j + k_cu, st'', mu, k + k', .step t1 p1, t2.trans p2, ?_⟩
      rcases p3 with ⟨hj, C2, hl⟩ | ⟨q, tgt, hj, hbr, C2⟩ | hh | hlost
      · refine .inl ⟨by omega, C2, fun l fuel _ hf => ?_⟩
        have hp := slotSpan_pos (ir.getSlot pc)
        have h1 := hq.1
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        rw [blockEndsUnconditional.go]
        simp only [ge_iff_le, Nat.not_le.mpr hq.1, ↓reduceIte, opSlotAdvance_eq_slotSpan]
        exact hl pc f (fun _ => tf) (by omega)
      · refine .inr (.inl ⟨q, tgt, by omega, hbr, ?_⟩)
        exact cast (by congr 1 <;> omega) C2
      · exact .inr (.inr (.inl hh))
      · exact .inr (.inr (.inr hlost))
    · have hkcu : k_cu = opCuMax (ir.getSlot pc) := hq.2.took_cost hcu1 hlt C.pc C.cold t1
      refine ⟨0 + k_cu, st', mt, k, .step t1 (.refl _), t2, .inr (.inl ⟨pc, tgt, by omega, t3, ?_⟩)⟩
      exact cast (by congr 1 <;> omega) C'
    · exact ⟨0, st, ms, 0, .refl _, .zero _, .inr (.inr (.inl hh))⟩
    · exact ⟨0, st, ms, 0, .refl _, .zero _, .inr (.inr (.inr hlost))⟩

end Step

#trjitt_verify_axioms sliceBody_slots
#trjitt_verify_axioms Slots.straight
#trjitt_verify_axioms Placed.target
#trjitt_verify_axioms slot_step
#trjitt_verify_axioms run_block

end Trjitt.Backend.X64BlockRun
