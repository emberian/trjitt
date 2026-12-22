import Trjitt.AxiomGate
import Trjitt.Ir.PassBase
import Trjitt.Backend.X64LazyEmitProofs

/-!
# One block of the lazy and compact emitters

`X64Lazy.emitRunLoop` is unfolded one slot at a time into the decision it takes for that slot
(`runStep`) and the recursive call. Along a block's straight-line prefix the alias array the
loop carries is shown to describe the guest state, so every op the loop emits there either takes
the same step as the decoded instruction or is the window form of a run that is still active.
-/

namespace Trjitt.Backend.X64Lazy

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit
open Trjitt.Emit.X64Encoder Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps

/-! ## The per-slot decision and the unfolding of `emitRunLoop` -/

/-- The rewrite applied to an access covered by an active run: the same access through the
    pointer the run probe left in RDX. -/
def winLower (op : IrOpView) (d : UInt16) : IrOpView :=
  match op with
  | .ldx w dst r off => .fastWinLoad 0 w dst r off d
  | .stx w r src off => .fastWinStoreReg 0 w r src off d
  | .stImm w r off k => .fastWinStoreImm 0 w r off d k
  | _ => op

/-- The probe call planted in front of a coalesced run. -/
def emitRunProbeCall (ir : PackedIrProg) (st : EmitState) (cur refund : Nat) (m : MemAccess)
    (run : AccessRun) : EmitState :=
  st.withCb fun b =>
    let b := emitX64WinStart b rdx m.base (Int32.ofInt run.lo)
    let b := emitMov32ri b rax (run.hi - run.lo).toNat.toUInt32
    emitCallFixup (emitMov32ri b rcx (packColdArgs cur.toUInt32 (refund+1).toUInt32))
      (runProbe ir.numSlots run.mode)

/-- What `emitRunLoop` decides for the slot at `cur`: the run in force afterwards, the emit
    state after any probe call, and the op handed to `emitOp`. -/
def runStep (ir : PackedIrProg) (fixed : Bool) (refund cur : Nat) (aliases : Array Int)
    (active : AccessRun) (st : EmitState) : AccessRun × EmitState × IrOpView :=
  let op := decoded ir cur
  match access? op with
  | none => (active, st, op)
  | some m =>
    let delta := if fixed then aliases[m.base.toNat]! else unknownDelta
    if delta != unknownDelta then
      if delta + m.off ≥ -4096 && delta + m.stop ≤ 0 then
        (active, st, frameLower op (Int16.ofInt (delta + m.off)))
      else (active, st, op)
    else if m.base < 10 && cur < 0x400000 then
      let fin := fun (run : AccessRun) (s : EmitState) =>
        if run.mode != 0 && cur ≤ run.last then
          (run, s, winLower op (m.off - run.lo).toNat.toUInt16)
        else (run, s, op)
      if cur > active.last || active.mode == 0 then
        if refund > 0 && written op != m.base then
          let run := scanRun ir cur refund m
          if run.last > cur then fin run (emitRunProbeCall ir st cur refund m run)
          else fin ⟨0, 0, 0, 0⟩ st
        else fin active st
      else fin active st
    else (active, st, op)

/-- Whether a call may bind its target directly. -/
def callDirect (plan : MachPlan) (ir : PackedIrProg) (op : IrOpView) (published : Option BitSet) :
    Bool :=
  match op, published with
  | .callImm dest, some done =>
    dest == plan.entryPc || (dest.toNat < ir.numSlots && done.test dest.toNat)
  | _, none => true
  | _, _ => false

/-- **One iteration of `emitRunLoop`.** -/
theorem emitRunLoop_succ (ir : PackedIrProg) (plan : MachPlan) (fixed : Bool)
    (published : Option BitSet) (refund cur : Nat) (aliases : Array Int) (active : AccessRun)
    (st : EmitState) :
    emitRunLoop ir plan fixed published (refund + 1) cur aliases active st =
      (let r := runStep ir fixed refund cur aliases active st
       let s := emitOp ir plan r.2.1 cur refund r.2.2 (callDirect plan ir (decoded ir cur) published)
       if refund == 0 then (s, decoded ir cur)
       else emitRunLoop ir plan fixed published refund (cur + opSlotAdvance (decoded ir cur))
              (if fixed then advanceAliases aliases (decoded ir cur) else aliases) r.1 s) := by
  conv => lhs; unfold emitRunLoop
  simp only [Id.run, runStep, callDirect, frameLower, winLower, emitRunProbeCall]
  generalize decoded ir cur = op
  generalize emitRunLoop ir plan fixed published refund = recur
  generalize emitOp ir plan = eo
  cases hacc : access? op with
  | none => dsimp only; split <;> rfl
  | some m =>
    dsimp only
    generalize (if fixed = true then aliases[m.base.toNat]! else unknownDelta) = δ
    generalize scanRun ir cur refund m = run
    generalize emitOp ir plan = eo2
    generalize recur (cur + opSlotAdvance op) (if fixed = true then advanceAliases aliases op else aliases) = rc
    generalize (packColdArgs cur.toUInt32 (refund + 1).toUInt32) = pk
    by_cases c1 : (δ != unknownDelta) = true
    · simp only [c1, ↓reduceIte]
      by_cases c2 : (decide (δ + m.off ≥ -4096) && decide (δ + m.stop ≤ 0)) = true
      · simp only [c2, ↓reduceIte]
        by_cases c8 : (refund == 0) = true <;> simp only [c8, ↓reduceIte, Bool.false_eq_true] <;> rfl
      · simp only [c2, ↓reduceIte, Bool.false_eq_true]
        by_cases c8 : (refund == 0) = true <;> simp only [c8, ↓reduceIte, Bool.false_eq_true] <;> rfl
    · simp only [c1, ↓reduceIte, Bool.false_eq_true]
      by_cases c3 : (decide (m.base < 10) && decide (cur < 4194304)) = true
      · simp only [c3, ↓reduceIte]
        by_cases c4 : (decide (cur > active.last) || active.mode == 0) = true
        · simp only [c4, ↓reduceIte]
          by_cases c5 : (decide (refund > 0) && written op != m.base) = true
          · simp only [c5, ↓reduceIte]
            by_cases c6 : run.last > cur
            · simp only [c6, ↓reduceIte]
              by_cases c7 : (run.mode != 0 && decide (cur ≤ run.last)) = true <;>
                simp only [c7, ↓reduceIte, Bool.false_eq_true] <;>
                by_cases c8 : (refund == 0) = true <;>
                simp only [c8, ↓reduceIte, Bool.false_eq_true] <;> rfl
            · simp only [c6, ↓reduceIte]
              by_cases c8 : (refund == 0) = true <;>
                simp only [c8, ↓reduceIte, Bool.false_eq_true] <;> rfl
          · simp only [c5, ↓reduceIte, Bool.false_eq_true]
            by_cases c7 : (active.mode != 0 && decide (cur ≤ active.last)) = true <;>
              simp only [c7, ↓reduceIte, Bool.false_eq_true] <;>
              by_cases c8 : (refund == 0) = true <;>
              simp only [c8, ↓reduceIte, Bool.false_eq_true] <;> rfl
        · simp only [c4, ↓reduceIte, Bool.false_eq_true]
          by_cases c7 : (active.mode != 0 && decide (cur ≤ active.last)) = true <;>
            simp only [c7, ↓reduceIte, Bool.false_eq_true] <;>
            by_cases c8 : (refund == 0) = true <;>
            simp only [c8, ↓reduceIte, Bool.false_eq_true] <;> rfl
      · simp only [c3, ↓reduceIte, Bool.false_eq_true]
        by_cases c8 : (refund == 0) = true <;> simp only [c8, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem emitRunLoop_zero (ir : PackedIrProg) (plan : MachPlan) (fixed : Bool)
    (published : Option BitSet) (cur : Nat) (aliases : Array Int) (active : AccessRun)
    (st : EmitState) :
    emitRunLoop ir plan fixed published 0 cur aliases active st = (st, .empty) := by
  unfold emitRunLoop; rfl

/-! ## What the emitted op means -/

/-- **Per-slot lowering soundness.** The op `emitRunLoop` hands to `emitOp` for the slot at
    `cur` either takes exactly the step of the decoded instruction, or it is the window form of
    an access that the run now in force covers (`cur ≤ run.last`, unknown alias, base below
    `r10`). The first case includes every frame-lowered access. -/
theorem runStep_lowered_sem (prog : PackedIrProg) (sys : SyscallHandler) (pst : PackedIrState)
    (cold : Bool) (ir : PackedIrProg) (fixed : Bool) (refund cur : Nat) (aliases : Array Int)
    (active : AccessRun) (st : EmitState)
    (hinv : fixed = true → AliasInv aliases pst.vm)
    (hbase : ∀ m, access? (decoded ir cur) = some m → m.base.toNat ≤ 10) :
    stepOpView prog sys (runStep ir fixed refund cur aliases active st).2.2 pst cold =
        stepOpView prog sys (decoded ir cur) pst cold ∨
    ∃ m, access? (decoded ir cur) = some m ∧
      (if fixed = true then aliases[m.base.toNat]! else unknownDelta) = unknownDelta ∧
      m.base < 10 ∧ cur < 0x400000 ∧
      (runStep ir fixed refund cur aliases active st).1.mode ≠ 0 ∧
      cur ≤ (runStep ir fixed refund cur aliases active st).1.last ∧
      (runStep ir fixed refund cur aliases active st).2.2 =
        winLower (decoded ir cur)
          (m.off - (runStep ir fixed refund cur aliases active st).1.lo).toNat.toUInt16 := by
  simp only [runStep]
  cases hacc : access? (decoded ir cur) with
  | none => exact Or.inl (by first | rfl | trivial)
  | some m =>
    dsimp only
    by_cases c1 : ((if fixed = true then aliases[m.base.toNat]! else unknownDelta) != unknownDelta) = true
    · simp only [c1, ↓reduceIte]
      by_cases c2 : (decide ((if fixed = true then aliases[m.base.toNat]! else unknownDelta) + m.off ≥ -4096) &&
          decide ((if fixed = true then aliases[m.base.toNat]! else unknownDelta) + m.stop ≤ 0)) = true
      · simp only [c2, ↓reduceIte]
        left
        cases hf : fixed with
        | false => simp [hf, unknownDelta] at c1
        | true =>
          simp only [hf, ↓reduceIte] at c1 c2 ⊢
          have hk : aliases[m.base.toNat]! ≠ unknownDelta := by simpa using c1
          have hr : -4096 ≤ aliases[m.base.toNat]! + m.off ∧ aliases[m.base.toNat]! + m.stop ≤ 0 := by
            simpa using c2
          exact frameLower_step prog sys (decoded ir cur) m pst cold aliases hacc (hinv hf)
            (hbase m hacc) hk hr.1 hr.2
      · simp only [c2, ↓reduceIte, Bool.false_eq_true]
        exact Or.inl (by first | rfl | trivial)
    · simp only [c1, ↓reduceIte, Bool.false_eq_true]
      have hδ : (if fixed = true then aliases[m.base.toNat]! else unknownDelta) = unknownDelta := by
        simpa using c1
      by_cases c3 : (decide (m.base < 10) && decide (cur < 4194304)) = true
      · simp only [c3, ↓reduceIte]
        have h3 : m.base < 10 ∧ cur < 4194304 := by simpa using c3
        have fin : ∀ (r : AccessRun) (e : EmitState),
            stepOpView prog sys (if (r.mode != 0 && decide (cur ≤ r.last)) = true then
                (r, e, winLower (decoded ir cur) (m.off - r.lo).toNat.toUInt16)
              else (r, e, decoded ir cur)).2.2 pst cold =
              stepOpView prog sys (decoded ir cur) pst cold ∨
            ∃ m', some m = some m' ∧
              (if fixed = true then aliases[m'.base.toNat]! else unknownDelta) = unknownDelta ∧
              m'.base < 10 ∧ cur < 4194304 ∧
              (if (r.mode != 0 && decide (cur ≤ r.last)) = true then
                (r, e, winLower (decoded ir cur) (m.off - r.lo).toNat.toUInt16)
              else (r, e, decoded ir cur)).1.mode ≠ 0 ∧
              cur ≤ (if (r.mode != 0 && decide (cur ≤ r.last)) = true then
                (r, e, winLower (decoded ir cur) (m.off - r.lo).toNat.toUInt16)
              else (r, e, decoded ir cur)).1.last ∧
              (if (r.mode != 0 && decide (cur ≤ r.last)) = true then
                (r, e, winLower (decoded ir cur) (m.off - r.lo).toNat.toUInt16)
              else (r, e, decoded ir cur)).2.2 =
                winLower (decoded ir cur)
                  (m'.off - (if (r.mode != 0 && decide (cur ≤ r.last)) = true then
                    (r, e, winLower (decoded ir cur) (m.off - r.lo).toNat.toUInt16)
                  else (r, e, decoded ir cur)).1.lo).toNat.toUInt16 := by
          intro r e
          by_cases c7 : (r.mode != 0 && decide (cur ≤ r.last)) = true
          · simp only [c7, ↓reduceIte]
            have h7 : r.mode ≠ 0 ∧ cur ≤ r.last := by simpa using c7
            exact Or.inr ⟨m, rfl, hδ, h3.1, h3.2, h7.1, h7.2, rfl⟩
          · simp only [c7, ↓reduceIte, Bool.false_eq_true]
            exact Or.inl (by first | rfl | trivial)
        by_cases c4 : (decide (cur > active.last) || active.mode == 0) = true
        · simp only [c4, ↓reduceIte]
          by_cases c5 : (decide (refund > 0) && written (decoded ir cur) != m.base) = true
          · simp only [c5, ↓reduceIte]
            by_cases c6 : (scanRun ir cur refund m).last > cur
            · simp only [c6, ↓reduceIte]
              exact fin (scanRun ir cur refund m)
                (emitRunProbeCall ir st cur refund m (scanRun ir cur refund m))
            · simp only [c6, ↓reduceIte]; exact fin ⟨0, 0, 0, 0⟩ st
          · simp only [c5, ↓reduceIte, Bool.false_eq_true]; exact fin active st
        · simp only [c4, ↓reduceIte, Bool.false_eq_true]; exact fin active st
      · simp only [c3, ↓reduceIte, Bool.false_eq_true]
        exact Or.inl (by first | rfl | trivial)

/-! ## The alias array along a block's straight-line prefix -/

/-- Decoded ops that fall through to the next slot: straight ops other than jumps. -/
def linear : IrOpView → Bool
  | .alu64Imm .. | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw ..
  | .ldx .. | .stx .. | .stImm .. => true
  | _ => false

theorem linear_straight {op : IrOpView} (h : linear op = true) : straight op = true := by
  cases op <;> simp_all [linear, straight]

/-- Position and alias array `emitRunLoop` reaches after `k` slots of a fixed-frame block. -/
def aliasWalk (ir : PackedIrProg) : Nat → Nat → Array Int → Nat × Array Int
  | 0, cur, a => (cur, a)
  | k + 1, cur, a =>
    aliasWalk ir k (cur + opSlotAdvance (decoded ir cur)) (advanceAliases a (decoded ir cur))

/-- After `k` slots, `emitRunLoop` is `emitRunLoop` again at the walked position. -/
theorem emitRunLoop_walk (ir : PackedIrProg) (plan : MachPlan) (published : Option BitSet) :
    ∀ (k r cur : Nat) (a : Array Int) (run : AccessRun) (st : EmitState),
      ∃ run' st', emitRunLoop ir plan true published (k + r + 1) cur a run st =
        emitRunLoop ir plan true published (r + 1) (aliasWalk ir k cur a).1 (aliasWalk ir k cur a).2
          run' st'
  | 0, r, cur, a, run, st => ⟨run, st, by simp [aliasWalk]⟩
  | k + 1, r, cur, a, run, st => by
    have hne : (k + r + 1 == 0) = false := by simp
    obtain ⟨run', st', h⟩ := emitRunLoop_walk ir plan published k r
      (cur + opSlotAdvance (decoded ir cur)) (advanceAliases a (decoded ir cur))
      (runStep ir true (k + r + 1) cur a run st).1
      (emitOp ir plan (runStep ir true (k + r + 1) cur a run st).2.1 cur (k + r + 1)
        (runStep ir true (k + r + 1) cur a run st).2.2 (callDirect plan ir (decoded ir cur) published))
    refine ⟨run', st', ?_⟩
    rw [show k + 1 + r + 1 = (k + r + 1) + 1 by omega, emitRunLoop_succ]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact h

/-- `k` consecutive cold steps over the decoded, fall-through ops starting at slot `cur`,
    none of which writes `r10`. -/
inductive LinearRun (prog : PackedIrProg) (sys : SyscallHandler) (ir : PackedIrProg) :
    Nat → Nat → PackedIrState → PackedIrState → Prop where
  | zero (cur : Nat) (st : PackedIrState) : LinearRun prog sys ir 0 cur st st
  | succ {k cur : Nat} {st st1 st2 : PackedIrState} :
      st.vm.pc = cur →
      linear (decoded ir cur) = true →
      written (decoded ir cur) ≠ 10 →
      movSrcOk (decoded ir cur) = true →
      stepOpView prog sys (decoded ir cur) st true = .cont st1 →
      LinearRun prog sys ir k (cur + opSlotAdvance (decoded ir cur)) st1 st2 →
      LinearRun prog sys ir (k + 1) cur st st2

/-- The walked alias array describes the guest state the linear run reaches. -/
theorem aliasWalk_inv (prog : PackedIrProg) (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (ir : PackedIrProg) (hfix : fixedFrame4K prog.version prog.cfg = true) :
    ∀ {k cur : Nat} {st st' : PackedIrState} (a : Array Int),
      LinearRun prog sys ir k cur st st' → RegsWf st.vm → AliasInv a st.vm →
      AliasInv (aliasWalk ir k cur a).2 st'.vm ∧ RegsWf st'.vm := by
  intro k cur st st' a hrun
  induction hrun generalizing a with
  | zero cur st => intro hw hinv; exact ⟨hinv, hw⟩
  | succ hpc hlin hw10 hsrc hstep _ ih =>
    intro hw hinv
    exact ih _ ((stepOpView_preserves_regsWf prog sys hsys _ true hw).1 hstep)
      (advanceAliases_sound prog sys _ _ _ true a hfix hw (linear_straight hlin) hw10 hsrc hstep hinv)

/-- **Block-level soundness of the `r10`-alias lowering.** Enter a block of a fixed-frame
    program at slot `pc` (alias array `frameRoot`). After any `k` fall-through instructions of
    the guest, `emitRunLoop` stands at the walked slot with an alias array that describes the
    guest state reached, and the op it emits there takes the same step as the decoded
    instruction unless it is the window form of a run still in force. -/
theorem emitRunLoop_block_lowering_sound (prog : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (ir : PackedIrProg) (plan : MachPlan) (published : Option BitSet)
    (hfix : fixedFrame4K prog.version prog.cfg = true)
    (k r pc : Nat) (st0 : EmitState) (pst pst' : PackedIrState) (cold : Bool)
    (hrun : LinearRun prog sys ir k pc pst pst') (hregs : RegsWf pst.vm)
    (hbase : ∀ m, access? (decoded ir (aliasWalk ir k pc frameRoot).1) = some m →
      m.base.toNat ≤ 10) :
    ∃ run st,
      emitRunLoop ir plan true published (k + r + 1) pc frameRoot ⟨0, 0, 0, 0⟩ st0 =
        emitRunLoop ir plan true published (r + 1) (aliasWalk ir k pc frameRoot).1
          (aliasWalk ir k pc frameRoot).2 run st ∧
      AliasInv (aliasWalk ir k pc frameRoot).2 pst'.vm ∧
      (stepOpView prog sys (runStep ir true r (aliasWalk ir k pc frameRoot).1
            (aliasWalk ir k pc frameRoot).2 run st).2.2 pst' cold =
          stepOpView prog sys (decoded ir (aliasWalk ir k pc frameRoot).1) pst' cold ∨
        ∃ m, access? (decoded ir (aliasWalk ir k pc frameRoot).1) = some m ∧
          (aliasWalk ir k pc frameRoot).2[m.base.toNat]! = unknownDelta ∧ m.base < 10 ∧
          (runStep ir true r (aliasWalk ir k pc frameRoot).1
            (aliasWalk ir k pc frameRoot).2 run st).1.mode ≠ 0 ∧
          (aliasWalk ir k pc frameRoot).1 ≤ (runStep ir true r (aliasWalk ir k pc frameRoot).1
            (aliasWalk ir k pc frameRoot).2 run st).1.last) := by
  obtain ⟨run, st, hwalk⟩ := emitRunLoop_walk ir plan published k r pc frameRoot ⟨0, 0, 0, 0⟩ st0
  have hinv := (aliasWalk_inv prog sys hsys ir hfix frameRoot hrun hregs (frameRoot_aliasInv pst.vm)).1
  refine ⟨run, st, hwalk, hinv, ?_⟩
  rcases runStep_lowered_sem prog sys pst' cold ir true r (aliasWalk ir k pc frameRoot).1
      (aliasWalk ir k pc frameRoot).2 run st (fun _ => hinv) hbase with h | ⟨m, hm, hδ, hb, _, hmode, hlast, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, by simpa using hδ, hb, hmode, hlast⟩

/-! ## Calls, jumps and `exit` end their block -/

/-- Instructions after which the verifier starts a new block. -/
def Insn.endsBlock : Insn → Bool
  | .ja .. | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg ..
  | .callImm .. | .callSyscall .. | .callReg .. | .exit => true
  | _ => false

theorem set_true_mono (l : Array Bool) (j k : Nat) (h : l[k]! = true) :
    (l.set! j true)[k]! = true := by
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j < l.size
    · exact getElem_bang_set_bang_self l j true hj
    · rw [getElem!_neg l j hj] at h; cases h
  · rw [getElem_bang_set_bang_ne l j k true hjk]; exact h

theorem set_true_self (l : Array Bool) (j : Nat) (hj : j < l.size) : (l.set! j true)[j]! = true :=
  getElem_bang_set_bang_self l j true hj

/-- One marking step only adds leaders, and it marks the slot after a block-ending
    instruction. -/
theorem markStep_facts {numSlots : Nat} {insns : _} {i : Nat}
    {l l' : Array Bool} {perm : Bool}
    (h : verifyMarkLeadersStepWithMode numSlots insns i l perm = .ok l') :
    l'.size = l.size ∧ (∀ k : Nat, l[k]! = true → l'[k]! = true) ∧
    (∀ insn, insns[i]! = some insn → Insn.endsBlock insn = true → i + 1 < numSlots →
      numSlots ≤ l.size → l'[i + 1]! = true) := by
  unfold verifyMarkLeadersStepWithMode at h
  split at h
  · rename_i hnone
    cases h
    refine ⟨rfl, fun _ hk => hk, ?_⟩
    intro insn hi
    rw [hnone] at hi; cases hi
  · rename_i insn hsome
    dsimp only at h
    have fin : ∀ l'' : Array Bool, l''.size = l.size →
        (∀ k : Nat, l[k]! = true → l''[k]! = true) →
        (Insn.endsBlock insn = true → i + 1 < numSlots → numSlots ≤ l.size → l''[i + 1]! = true) →
        l''.size = l.size ∧ (∀ k : Nat, l[k]! = true → l''[k]! = true) ∧
        (∀ insn', insns[i]! = some insn' → Insn.endsBlock insn' = true → i + 1 < numSlots →
          numSlots ≤ l.size → l''[i + 1]! = true) := by
      intro l'' h1 h2 h3
      refine ⟨h1, h2, fun insn' hi he => ?_⟩
      rw [hsome] at hi; cases hi; exact h3 he
    have shapeA : ∀ tgt : Nat,
        (if i + 1 < numSlots then (l.set! tgt true).set! (i + 1) true else l.set! tgt true).size = l.size ∧
        (∀ k : Nat, l[k]! = true →
          (if i + 1 < numSlots then (l.set! tgt true).set! (i + 1) true else l.set! tgt true)[k]! = true) ∧
        (i + 1 < numSlots → numSlots ≤ l.size →
          (if i + 1 < numSlots then (l.set! tgt true).set! (i + 1) true else l.set! tgt true)[i + 1]! = true) := by
      intro tgt
      by_cases hn : i + 1 < numSlots
      · simp only [ite_eq_left hn]
        exact ⟨by rw [array_set_bang_size, array_set_bang_size],
          fun k hk => set_true_mono _ _ _ (set_true_mono _ _ _ hk),
          fun _ hsz => set_true_self _ _ (by rw [array_set_bang_size]; omega)⟩
      · simp only [ite_eq_right hn]
        exact ⟨array_set_bang_size _ _ _, fun k hk => set_true_mono _ _ _ hk, fun h => absurd h hn⟩
    have shapeB :
        (if i + 1 < numSlots then l.set! (i + 1) true else l).size = l.size ∧
        (∀ k : Nat, l[k]! = true →
          (if i + 1 < numSlots then l.set! (i + 1) true else l)[k]! = true) ∧
        (i + 1 < numSlots → numSlots ≤ l.size →
          (if i + 1 < numSlots then l.set! (i + 1) true else l)[i + 1]! = true) := by
      by_cases hn : i + 1 < numSlots
      · simp only [ite_eq_left hn]
        exact ⟨array_set_bang_size _ _ _, fun k hk => set_true_mono _ _ _ hk,
          fun _ hsz => set_true_self _ _ (by omega)⟩
      · simp only [ite_eq_right hn]
        exact ⟨trivial, fun k hk => hk, fun h => absurd h hn⟩
    cases insn <;> dsimp only at h
    all_goals first
      | (cases h; exact fin _ rfl (fun _ hk => hk) (fun he => by simp [Insn.endsBlock] at he))
      | (cases h; exact fin _ shapeB.1 shapeB.2.1 (fun _ => shapeB.2.2))
      | (split at h
         · cases h
         · cases h; exact fin _ (shapeA _).1 (shapeA _).2.1 (fun _ => (shapeA _).2.2))
      | (split at h
         · cases h; exact fin _ shapeB.1 shapeB.2.1 (fun _ => shapeB.2.2)
         · split at h
           · cases h
           · cases h; exact fin _ (shapeA _).1 (shapeA _).2.1 (fun _ => (shapeA _).2.2))

/-- The marking loop only adds leaders, and marks the slot after every block-ending
    instruction it visits. -/
theorem markLoop_facts {numSlots : Nat} {insns : _} {perm : Bool} :
    ∀ (rem i : Nat) (l l' : Array Bool),
      verifyMarkLeadersLoopWithMode numSlots insns perm rem i l = .ok l' → numSlots ≤ l.size →
      l'.size = l.size ∧ (∀ k : Nat, l[k]! = true → l'[k]! = true) ∧
      (∀ (j : Nat) (insn : Insn), i ≤ j → j < i + rem → insns[j]! = some insn →
        Insn.endsBlock insn = true → j + 1 < numSlots → l'[j + 1]! = true)
  | 0, i, l, l', h, _ => by
    simp only [verifyMarkLeadersLoopWithMode] at h
    cases h
    exact ⟨rfl, fun _ hk => hk, fun j _ hj hj' => by omega⟩
  | rem + 1, i, l, l', h, hsz => by
    simp only [verifyMarkLeadersLoopWithMode] at h
    split at h
    · cases h
    · rename_i l1 hstep
      obtain ⟨hs1, hm1, hn1⟩ := markStep_facts hstep
      obtain ⟨hs2, hm2, hn2⟩ := markLoop_facts rem (i + 1) l1 l' h (by omega)
      refine ⟨by omega, fun k hk => hm2 k (hm1 k hk), fun j insn hj hj' hi he hlt => ?_⟩
      by_cases hji : j = i
      · subst hji
        exact hm2 _ (hn1 insn hi he hlt hsz)
      · exact hn2 j insn (by omega) (by omega) hi he hlt

/-- **Every call, jump and `exit` ends its block.** In a program the reference verifier
    accepts, the slot after any block-ending instruction is a leader. -/
theorem verified_leader_after {ver : Version} {text : ByteArray} {entry : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entry cfg = .ok prog)
    (j : Nat) (insn : Insn) (hj : j < prog.numSlots) (hi : prog.insns[j]! = some insn)
    (he : Insn.endsBlock insn = true) (hlt : j + 1 < prog.numSlots) :
    prog.isLeader[j + 1]! = true := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls
        (text.size / 8) 0 (((Array.replicate (text.size / 8) false).set! 0 true).set! entry true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      exact (markLoop_facts _ _ _ _ hmk (by simp [array_set_bang_size])).2.2 j insn
        (Nat.zero_le _) (by simpa using hj) hi he hlt

theorem endsBlock_slots {insn : Insn} (h : Insn.endsBlock insn = true) : insn.slots = 1 := by
  cases insn <;> simp_all [Insn.endsBlock, Insn.slots]

theorem linear_of_not_endsBlock {insn : Insn} (h : Insn.endsBlock insn = false) :
    linear (IrOpView.ofInsn insn) = true := by
  cases insn <;> simp_all [Insn.endsBlock, linear, IrOpView.ofInsn]

/-- **A slot `nextBlock` continues past is a fall-through op.** `nextBlock` extends a block
    over the instruction at `j` exactly when the slot after it is in range and not a leader.
    In a verified program such an instruction is neither a call, a jump nor `exit`. -/
theorem verified_interior_linear {ver : Version} {text : ByteArray} {entry : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entry cfg = .ok prog)
    (j : Nat) (insn : Insn) (hj : j < prog.numSlots) (hi : prog.insns[j]! = some insn)
    (hlt : j + insn.slots < prog.numSlots) (hnl : prog.isLeader[j + insn.slots]! = false) :
    linear (IrOpView.ofInsn insn) = true := by
  cases he : Insn.endsBlock insn with
  | false => exact linear_of_not_endsBlock he
  | true =>
    have h1 := endsBlock_slots he
    rw [h1] at hlt hnl
    rw [verified_leader_after h j insn hj hi he hlt] at hnl
    cases hnl

/-! ## The span of a coalesced run -/

/-- A predicate true of the initial state and kept by every loop body result holds of the
    result of a `for` loop in `Id`. -/
theorem list_forIn_id_inv {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β))
    (hstep : ∀ a b, P b → P (match f a b with | .done x => x | .yield x => x)) :
    ∀ (l : List α) (init : β), P init → P (forIn (m := Id) l init f)
  | [], init, h => h
  | a :: l, init, h => by
    rw [List.forIn_cons]
    have hs := hstep a init h
    cases hfa : f a init with
    | done x => rw [hfa] at hs; exact hs
    | yield x => rw [hfa] at hs; exact list_forIn_id_inv P f hstep l x hs

/-- **The span a run probe covers.** The run `scanRun` returns contains the first access,
    starts no earlier than `pc`, and is at most 4096 bytes wide, so the span handed to the probe
    never truncates. -/
theorem scanRun_bounds (ir : PackedIrProg) (pc refund : Nat) (first : MemAccess)
    (hw : first.stop - first.off ≤ 4096) :
    (scanRun ir pc refund first).lo ≤ first.off ∧ first.stop ≤ (scanRun ir pc refund first).hi ∧
    (scanRun ir pc refund first).hi - (scanRun ir pc refund first).lo ≤ 4096 ∧
    pc ≤ (scanRun ir pc refund first).last := by
  unfold scanRun
  simp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key := list_forIn_id_inv (α := Nat) (β := AccessRun × Nat)
    (fun s => s.1.lo ≤ first.off ∧ first.stop ≤ s.1.hi ∧ s.1.hi - s.1.lo ≤ 4096 ∧ pc ≤ s.1.last ∧
      pc < s.2)
    (fun x __s =>
      match access? (decoded ir __s.snd) with
      | some m =>
        if (m.base != first.base) = true then ForInStep.done (__s.fst, __s.snd)
        else
          if max __s.fst.hi m.stop - min __s.fst.lo m.off > 4096 then ForInStep.done (__s.fst, __s.snd)
          else
            if (written (decoded ir __s.snd) == first.base) = true then
              ForInStep.done
                ({ last := __s.snd, lo := min __s.fst.lo m.off, hi := max __s.fst.hi m.stop,
                    mode := __s.fst.mode ||| m.mode },
                  __s.snd)
            else
              ForInStep.yield
                ({ last := __s.snd, lo := min __s.fst.lo m.off, hi := max __s.fst.hi m.stop,
                    mode := __s.fst.mode ||| m.mode },
                  __s.snd + opSlotAdvance (decoded ir __s.snd))
      | x =>
        if (opClobbersWinRegs (decoded ir __s.snd)).fst = true then ForInStep.done (__s.fst, __s.snd)
        else
          if (written (decoded ir __s.snd) == first.base) = true then ForInStep.done (__s.fst, __s.snd)
          else ForInStep.yield (__s.fst, __s.snd + opSlotAdvance (decoded ir __s.snd)))
    (by
      intro a b hb
      obtain ⟨h1, h2, h3, h4, h5⟩ := hb
      cases hacc : access? (decoded ir b.snd) with
      | some m =>
        dsimp only
        by_cases c1 : (m.base != first.base) = true
        · simp only [c1, ↓reduceIte]; exact ⟨h1, h2, h3, h4, h5⟩
        · simp only [c1, ↓reduceIte, Bool.false_eq_true]
          by_cases c2 : max b.fst.hi m.stop - min b.fst.lo m.off > 4096
          · simp only [c2, ↓reduceIte]; exact ⟨h1, h2, h3, h4, h5⟩
          · simp only [c2, ↓reduceIte]
            by_cases c3 : (written (decoded ir b.snd) == first.base) = true
            · simp only [c3, ↓reduceIte]
              exact ⟨by omega, by omega, by omega, by omega, h5⟩
            · simp only [c3, ↓reduceIte, Bool.false_eq_true]
              exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      | none =>
        dsimp only
        by_cases c1 : (opClobbersWinRegs (decoded ir b.snd)).fst = true
        · simp only [c1, ↓reduceIte]; exact ⟨h1, h2, h3, h4, h5⟩
        · simp only [c1, ↓reduceIte, Bool.false_eq_true]
          by_cases c3 : (written (decoded ir b.snd) == first.base) = true
          · simp only [c3, ↓reduceIte]; exact ⟨h1, h2, h3, h4, h5⟩
          · simp only [c3, ↓reduceIte, Bool.false_eq_true]
            exact ⟨h1, h2, h3, h4, by omega⟩)
    (List.range' ([:refund] : Std.Legacy.Range).start ([:refund] : Std.Legacy.Range).size
      ([:refund] : Std.Legacy.Range).step)
    ({ last := pc, lo := first.off, hi := first.stop, mode := first.mode }, pc + 1)
    ⟨Int.le_refl _, Int.le_refl _, hw, Nat.le_refl _, Nat.lt_succ_self _⟩
  exact ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1⟩

/-- A loop invariant `I` kept by every `yield`, and a postcondition `Q` every `done` establishes
    and `I` implies: `Q` holds of the result of a `for` loop in `Id`. -/
theorem list_forIn_id_post {α β : Type} (I Q : β → Prop) (f : α → β → Id (ForInStep β))
    (hIQ : ∀ b, I b → Q b)
    (hstep : ∀ a b, I b → (match f a b with | .done x => Q x | .yield x => I x)) :
    ∀ (l : List α) (init : β), I init → Q (forIn (m := Id) l init f)
  | [], init, h => hIQ init h
  | a :: l, init, h => by
    rw [List.forIn_cons]
    have hs := hstep a init h
    cases hfa : f a init with
    | done x => rw [hfa] at hs; exact hs
    | yield x => rw [hfa] at hs; exact list_forIn_id_post I Q f hIQ hstep l x hs

/-- The slot `k` instructions after `pc` on the fall-through path: the slots `emitRunLoop`
    visits. -/
def slotAfter (ir : PackedIrProg) (pc : Nat) : Nat → Nat
  | 0 => pc
  | k + 1 => slotAfter ir pc k + opSlotAdvance (decoded ir (slotAfter ir pc k))

theorem opSlotAdvance_pos (op : IrOpView) : 0 < opSlotAdvance op := by
  cases op <;> simp only [opSlotAdvance] <;> first | omega | (split <;> simp_all <;> omega)

theorem slotAfter_lt_succ (ir : PackedIrProg) (pc k : Nat) :
    slotAfter ir pc k < slotAfter ir pc (k + 1) := by
  have := opSlotAdvance_pos (decoded ir (slotAfter ir pc k))
  simp only [slotAfter]; omega

theorem slotAfter_mono (ir : PackedIrProg) (pc : Nat) {j k : Nat} (h : j ≤ k) :
    slotAfter ir pc j ≤ slotAfter ir pc k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (slotAfter_lt_succ ir pc _))

/-- What the run `r` guarantees about the instruction at slot `q`, for accesses through the base
    register of `first`. -/
structure RunCovers (ir : PackedIrProg) (first : MemAccess) (r : AccessRun) (q : Nat) : Prop where
  /-- An access uses the probed base, lies in the probed span, and its mode was probed. -/
  access : ∀ m, access? (decoded ir q) = some m →
    m.base = first.base ∧ r.lo ≤ m.off ∧ m.stop ≤ r.hi ∧ r.mode ||| m.mode = r.mode
  /-- Before the last access nothing redefines the base. -/
  keep : q < r.last → written (decoded ir q) ≠ first.base
  /-- An instruction that is not an access leaves the window registers alone. -/
  clean : access? (decoded ir q) = none → (opClobbersWinRegs (decoded ir q)).1 = false

/-- The scan's loop invariant: it has passed the first `k` slots, all covered, and stands at
    slot `k`. -/
def ScanInv (ir : PackedIrProg) (pc : Nat) (first : MemAccess) (s : AccessRun × Nat) : Prop :=
  ∃ k, s.2 = slotAfter ir (pc + 1) k ∧ s.1.last < s.2 ∧
    (s.1.last = pc ∨ ∃ j, j < k ∧ s.1.last = slotAfter ir (pc + 1) j) ∧
    s.1.lo ≤ first.off ∧ first.stop ≤ s.1.hi ∧ s.1.mode ||| first.mode = s.1.mode ∧
    ∀ j, j < k → RunCovers ir first s.1 (slotAfter ir (pc + 1) j) ∧
      written (decoded ir (slotAfter ir (pc + 1) j)) ≠ first.base

/-- What holds of the run the scan returns. -/
def ScanPost (ir : PackedIrProg) (pc : Nat) (first : MemAccess) (s : AccessRun × Nat) : Prop :=
  (s.1.last = pc ∨ ∃ j, s.1.last = slotAfter ir (pc + 1) j) ∧
    s.1.lo ≤ first.off ∧ first.stop ≤ s.1.hi ∧ s.1.mode ||| first.mode = s.1.mode ∧
    ∀ j, slotAfter ir (pc + 1) j ≤ s.1.last → RunCovers ir first s.1 (slotAfter ir (pc + 1) j)

theorem lt_of_slotAfter_lt {ir : PackedIrProg} {pc j k : Nat}
    (h : slotAfter ir pc j < slotAfter ir pc k) : j < k := by
  rcases Nat.lt_or_ge j k with h1 | h1
  · exact h1
  · have := slotAfter_mono ir pc (j := k) (k := j) h1; omega

theorem ScanInv.post {ir : PackedIrProg} {pc : Nat} {first : MemAccess} {s : AccessRun × Nat}
    (h : ScanInv ir pc first s) : ScanPost ir pc first s := by
  obtain ⟨k, hcur, hlt, hlast, hlo, hhi, hm, hall⟩ := h
  refine ⟨hlast.imp id fun ⟨j, _, hj⟩ => ⟨j, hj⟩, hlo, hhi, hm, fun j hj => ?_⟩
  exact (hall j (lt_of_slotAfter_lt (ir := ir) (pc := pc + 1) (by omega))).1

theorem mode_or_or (a b c : UInt8) (h : a ||| c = a) : (a ||| b) ||| c = a ||| b := by
  rw [UInt8.or_assoc, UInt8.or_comm b c, ← UInt8.or_assoc, h]

theorem mode_or_self (a b : UInt8) : (a ||| b) ||| b = a ||| b := by
  rw [UInt8.or_assoc, UInt8.or_self]

/-- Widening a run keeps what it covers; only a slot before the new last access also needs its
    destination to differ from the base. -/
theorem RunCovers.widen {ir : PackedIrProg} {first m : MemAccess} {r : AccessRun} {q cur : Nat}
    (h : RunCovers ir first r q) (hw : written (decoded ir q) ≠ first.base) :
    RunCovers ir first ⟨cur, min r.lo m.off, max r.hi m.stop, r.mode ||| m.mode⟩ q where
  access m' hm' := by
    obtain ⟨h1, h2, h3, h4⟩ := h.access m' hm'
    exact ⟨h1, by dsimp only; omega, by dsimp only; omega, mode_or_or _ _ _ h4⟩
  keep _ := hw
  clean := h.clean

/-- The widened run covers the access it was widened by. -/
theorem runCovers_new {ir : PackedIrProg} {first m : MemAccess} {r : AccessRun} {cur : Nat}
    (hacc : access? (decoded ir cur) = some m) (hb : m.base = first.base) :
    RunCovers ir first ⟨cur, min r.lo m.off, max r.hi m.stop, r.mode ||| m.mode⟩ cur where
  access m' hm' := by
    rw [hacc] at hm'; cases hm'
    exact ⟨hb, by dsimp only; omega, by dsimp only; omega, mode_or_self _ _⟩
  keep h := absurd h (Nat.lt_irrefl _)
  clean h := by rw [hacc] at h; cases h

theorem scanRun_post (ir : PackedIrProg) (pc refund : Nat) (first : MemAccess) :
    ∃ cur, ScanPost ir pc first (scanRun ir pc refund first, cur) := by
  unfold scanRun
  simp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key := list_forIn_id_post (α := Nat) (β := AccessRun × Nat)
    (ScanInv ir pc first) (ScanPost ir pc first)
    (fun x __s =>
      match access? (decoded ir __s.snd) with
      | some m =>
        if (m.base != first.base) = true then ForInStep.done (__s.fst, __s.snd)
        else
          if max __s.fst.hi m.stop - min __s.fst.lo m.off > 4096 then ForInStep.done (__s.fst, __s.snd)
          else
            if (written (decoded ir __s.snd) == first.base) = true then
              ForInStep.done
                ({ last := __s.snd, lo := min __s.fst.lo m.off, hi := max __s.fst.hi m.stop,
                    mode := __s.fst.mode ||| m.mode },
                  __s.snd)
            else
              ForInStep.yield
                ({ last := __s.snd, lo := min __s.fst.lo m.off, hi := max __s.fst.hi m.stop,
                    mode := __s.fst.mode ||| m.mode },
                  __s.snd + opSlotAdvance (decoded ir __s.snd))
      | x =>
        if (opClobbersWinRegs (decoded ir __s.snd)).fst = true then ForInStep.done (__s.fst, __s.snd)
        else
          if (written (decoded ir __s.snd) == first.base) = true then ForInStep.done (__s.fst, __s.snd)
          else ForInStep.yield (__s.fst, __s.snd + opSlotAdvance (decoded ir __s.snd)))
    (fun _ h => h.post)
    (by
      intro a b hb
      have hpost := hb.post
      obtain ⟨k, hcur, hlt, hlast, hlo, hhi, hm, hall⟩ := hb
      have hadv := opSlotAdvance_pos (decoded ir b.snd)
      cases hacc : access? (decoded ir b.snd) with
      | some m =>
        dsimp only
        by_cases c1 : (m.base != first.base) = true
        · simp only [c1, ↓reduceIte]; exact hpost
        · simp only [c1, ↓reduceIte, Bool.false_eq_true]
          have hbase : m.base = first.base := by simpa using c1
          by_cases c2 : max b.fst.hi m.stop - min b.fst.lo m.off > 4096
          · simp only [c2, ↓reduceIte]; exact hpost
          · simp only [c2, ↓reduceIte]
            have hnew := runCovers_new (r := b.fst) hacc hbase
            by_cases c3 : (written (decoded ir b.snd) == first.base) = true
            · simp only [c3, ↓reduceIte]
              refine ⟨Or.inr ⟨k, hcur⟩, by dsimp only; omega, by dsimp only; omega,
                mode_or_or _ _ _ hm, fun j hj => ?_⟩
              dsimp only at hj ⊢
              rcases Nat.lt_or_ge j k with hjk | hjk
              · exact (hall j hjk).1.widen (hall j hjk).2
              · have := slotAfter_mono ir (pc + 1) hjk
                have hje : slotAfter ir (pc + 1) j = b.snd := by omega
                rw [hje]; exact hnew
            · simp only [c3, ↓reduceIte, Bool.false_eq_true]
              refine ⟨k + 1, by simp only [slotAfter, ← hcur], by dsimp only; omega,
                Or.inr ⟨k, Nat.lt_succ_self k, hcur⟩, by dsimp only; omega, by dsimp only; omega,
                mode_or_or _ _ _ hm, fun j hj => ?_⟩
              rcases Nat.lt_or_ge j k with hjk | hjk
              · exact ⟨(hall j hjk).1.widen (hall j hjk).2, (hall j hjk).2⟩
              · obtain rfl : j = k := by omega
                rw [← hcur]
                exact ⟨hnew, by simpa using c3⟩
      | none =>
        dsimp only
        by_cases c1 : (opClobbersWinRegs (decoded ir b.snd)).fst = true
        · simp only [c1, ↓reduceIte]; exact hpost
        · simp only [c1, ↓reduceIte, Bool.false_eq_true]
          by_cases c3 : (written (decoded ir b.snd) == first.base) = true
          · simp only [c3, ↓reduceIte]; exact hpost
          · simp only [c3, ↓reduceIte, Bool.false_eq_true]
            refine ⟨k + 1, by simp only [slotAfter, ← hcur], by dsimp only; omega,
              hlast.imp id fun ⟨j, h1, h2⟩ => ⟨j, by omega, h2⟩, hlo, hhi, hm, fun j hj => ?_⟩
            rcases Nat.lt_or_ge j k with hjk | hjk
            · exact hall j hjk
            · obtain rfl : j = k := by omega
              rw [← hcur]
              have hw : written (decoded ir b.snd) ≠ first.base := by simpa using c3
              exact ⟨⟨fun m hm => (by rw [hacc] at hm; cases hm), fun _ => hw,
                fun _ => (by simpa using c1)⟩, hw⟩)
    (List.range' ([:refund] : Std.Legacy.Range).start ([:refund] : Std.Legacy.Range).size
      ([:refund] : Std.Legacy.Range).step)
    ({ last := pc, lo := first.off, hi := first.stop, mode := first.mode }, pc + 1)
    ⟨0, rfl, Nat.lt_succ_self _, Or.inl rfl, Int.le_refl _, Int.le_refl _, UInt8.or_self,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  exact ⟨_, key⟩

/-- **Every access inside a coalesced run is covered by its probe.** Let `r` be the run
    `scanRun` returns for the access `first` at `pc`. For `first` itself and for every slot the
    emitter visits from `pc` up to `r.last`: an access there goes through the probed base, lies in
    `[r.lo, r.hi)`, and has a mode the probe checked; no instruction before `r.last` redefines the
    base; and every other instruction leaves the window registers alone. `r.last` is itself a
    visited slot. -/
theorem scanRun_covers_all (ir : PackedIrProg) (pc refund : Nat) (first : MemAccess)
    (hfirst : access? (decoded ir pc) = some first)
    (hkeep : written (decoded ir pc) ≠ first.base) :
    (∃ j, (scanRun ir pc refund first).last = slotAfter ir pc j) ∧
    ∀ j, slotAfter ir pc j ≤ (scanRun ir pc refund first).last →
      RunCovers ir first (scanRun ir pc refund first) (slotAfter ir pc j) := by
  obtain ⟨cur, hlast, hlo, hhi, hm, hall⟩ := scanRun_post ir pc refund first
  dsimp only at hlast hlo hhi hm hall
  have hadv : opSlotAdvance (decoded ir pc) = 1 := by
    cases hd : decoded ir pc <;> rw [hd] at hfirst <;> simp_all [access?, opSlotAdvance]
  have hsh : ∀ j, slotAfter ir pc (j + 1) = slotAfter ir (pc + 1) j := by
    intro j
    induction j with
    | zero => simp only [slotAfter, hadv]
    | succ j ih => rw [slotAfter, ih]; rfl
  refine ⟨?_, fun j hj => ?_⟩
  · rcases hlast with h | ⟨j, h⟩
    · exact ⟨0, h⟩
    · exact ⟨j + 1, by rw [hsh]; exact h⟩
  · cases j with
    | zero =>
      refine ⟨fun m hm' => ?_, fun _ => hkeep, fun h => ?_⟩
      · change access? (decoded ir pc) = some m at hm'
        rw [hfirst] at hm'; cases hm'
        exact ⟨rfl, hlo, hhi, hm⟩
      · change access? (decoded ir pc) = none at h
        rw [hfirst] at h; cases h
    | succ j => rw [hsh] at hj ⊢; exact hall j hj

/-- Where the window form of a covered access lands: its offset from the probed start fits the
    16-bit window displacement exactly, and the access ends inside the probed span. -/
theorem scanRun_window (ir : PackedIrProg) (pc refund : Nat) (first m : MemAccess) (j : Nat)
    (hfirst : access? (decoded ir pc) = some first) (hw : first.stop - first.off ≤ 4096)
    (hkeep : written (decoded ir pc) ≠ first.base)
    (hj : slotAfter ir pc j ≤ (scanRun ir pc refund first).last)
    (hm : access? (decoded ir (slotAfter ir pc j)) = some m) (hle : m.off ≤ m.stop) :
    ((m.off - (scanRun ir pc refund first).lo).toNat.toUInt16.toNat : Int) =
        m.off - (scanRun ir pc refund first).lo ∧
      m.stop - (scanRun ir pc refund first).lo ≤
        (scanRun ir pc refund first).hi - (scanRun ir pc refund first).lo ∧
      (scanRun ir pc refund first).hi - (scanRun ir pc refund first).lo ≤ 4096 := by
  obtain ⟨-, h2, h3, -⟩ :=
    ((scanRun_covers_all ir pc refund first hfirst hkeep).2 j hj).access m hm
  have h4 := (scanRun_bounds ir pc refund first hw).2.2.1
  refine ⟨?_, by omega, h4⟩
  rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']
  omega

/-! ## Block formation -/

/-- A measure that each loop body result raises by at most one grows by at most the number of
    iterations of a `for` loop in `Id`. -/
theorem list_forIn_id_count {α β : Type} (μ : β → Nat) (f : α → β → Id (ForInStep β))
    (hstep : ∀ a b, μ (match f a b with | .done x => x | .yield x => x) ≤ μ b + 1) :
    ∀ (l : List α) (init : β), μ (forIn (m := Id) l init f) ≤ μ init + l.length
  | [], init => Nat.le_refl _
  | a :: l, init => by
    rw [List.forIn_cons]
    have hs := hstep a init
    cases hfa : f a init with
    | done x =>
      rw [hfa] at hs
      have hs' : μ x ≤ μ init + 1 := hs
      show μ x ≤ μ init + (l.length + 1)
      omega
    | yield x =>
      rw [hfa] at hs
      have hs' : μ x ≤ μ init + 1 := hs
      have ih := list_forIn_id_count μ f hstep l x
      show μ (forIn (m := Id) l x f) ≤ μ init + (l.length + 1)
      omega

/-- **Block cost bound.** A block `nextBlock` forms charges at most 1023 instructions, and no
    more than the slots that remain; the packed `(pc, cost)` argument of the debit stub therefore
    never overflows its 10-bit cost field. -/
theorem nextBlock_insnCount_le (ir : PackedIrProg) (pc : Nat) :
    (nextBlock ir pc).insnCount ≤ min 1023 (ir.numSlots - pc) := by
  unfold nextBlock
  simp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine Nat.le_trans (list_forIn_id_count (fun s : Nat × Nat => s.2) _ ?_ _ _) ?_
  · intro a b
    by_cases hc : (decide ((b.fst + if (ir.rawText.get! (8 * b.fst) == 24) = true then 2 else 1) ≥
          ir.numSlots) ||
        ir.leaders.test (b.fst + if (ir.rawText.get! (8 * b.fst) == 24) = true then 2 else 1) ||
        ir.rawText.get! (8 * b.fst) == 0) = true
    · simp only [hc, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact Nat.le_refl _
  · simp [Std.Legacy.Range.size]

theorem nextBlock_startPc (ir : PackedIrProg) (pc : Nat) : (nextBlock ir pc).startPc = pc := by
  unfold nextBlock; rfl

#trjitt_verify_axioms emitRunLoop_succ
#trjitt_verify_axioms runStep_lowered_sem
#trjitt_verify_axioms emitRunLoop_walk
#trjitt_verify_axioms aliasWalk_inv
#trjitt_verify_axioms emitRunLoop_block_lowering_sound
#trjitt_verify_axioms markStep_facts
#trjitt_verify_axioms markLoop_facts
#trjitt_verify_axioms verified_leader_after
#trjitt_verify_axioms verified_interior_linear
#trjitt_verify_axioms scanRun_bounds
#trjitt_verify_axioms scanRun_covers_all
#trjitt_verify_axioms scanRun_window
#trjitt_verify_axioms nextBlock_insnCount_le

end Trjitt.Backend.X64Lazy
