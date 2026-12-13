/-
  Trjitt.Pass.IrWf
  Structural well-formedness of an `IrProg`: the facts the native emitters rely on.

  `IrWf prog` holds for `liftSbpf prog` of every program accepted by `Sbpf.verifyProgram`
  (`Trjitt.Pass.Contract.liftSbpf_irWf`), and every `Contract.VerifiedIrPass` preserves it, so
  every optimized program the pipeline produces satisfies it.

  Clauses (for every slot `pc` holding `some op`, see `OpWf`):
  - local: a fused compare-and-branch costs 2 CU and its ALU op is total (no divide trap);
    a `nop` costs between 1 and 4095 CU;
  - targets: every static target (jump / call target, fused target and fallthrough) is a
    block start: in range, a leader, and a non-empty slot;
  - noHole: an op that falls through lands on a non-empty slot;
  - lddwTail: the second slot of an `lddw` is not a leader;
  - succ: the slot after a block-ending op is a block start.
  Plus array sizes and the entry point being a block start.

  `SlotLe` is the slotwise refinement under which passes preserve `IrWf` (`IrWf.of_slotLe`):
  the new op keeps the old op's control shape (targets, slot advance, fallthrough, block end).
-/

import Trjitt.Pass.Ir

namespace Trjitt.Pass.Ir

open Trjitt.Sbpf

/-! ## 1. Control shape of an op -/

/-- Branch target of a fused compare-and-branch. -/
def FusedBranch.targetPc : FusedBranch → Nat
  | .movJcc64Imm _ _ t _ _ | .movJcc64Reg _ _ _ t _ | .movJcc32Imm _ _ t _ _
  | .movJcc32Reg _ _ _ t _ | .aluImmJcc64Imm _ _ _ _ t _ _ | .aluRegJcc64Imm _ _ _ _ t _ _
  | .aluImmJcc64Reg _ _ _ _ _ t _ | .aluRegJcc64Reg _ _ _ _ _ t _ => t

/-- Fallthrough of a fused compare-and-branch. -/
def FusedBranch.fallPc : FusedBranch → Nat
  | .movJcc64Imm _ _ _ f _ | .movJcc64Reg _ _ _ _ f | .movJcc32Imm _ _ _ f _
  | .movJcc32Reg _ _ _ _ f | .aluImmJcc64Imm _ _ _ _ _ f _ | .aluRegJcc64Imm _ _ _ _ _ f _
  | .aluImmJcc64Reg _ _ _ _ _ _ f | .aluRegJcc64Reg _ _ _ _ _ _ f => f

/-- The fused ALU op (if any) cannot trap. -/
def FusedBranch.aluTotal : FusedBranch → Bool
  | .aluImmJcc64Imm op _ _ _ _ _ _ | .aluRegJcc64Imm op _ _ _ _ _ _
  | .aluImmJcc64Reg op _ _ _ _ _ _ | .aluRegJcc64Reg op _ _ _ _ _ _ => isTotalAlu64 op
  | _ => true

/-- Static control-transfer targets of an sBPF instruction at `pc`. -/
def insnStaticTargets (pc : Nat) : Insn → List Nat
  | .ja off                => [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _    => [jumpTargetPc pc off]
  | .jcc64Reg _ _ _ off    => [jumpTargetPc pc off]
  | .jcc32Imm _ _ off _    => [jumpTargetPc pc off]
  | .jcc32Reg _ _ _ off    => [jumpTargetPc pc off]
  | .callImm t             => [t]
  | _                      => []

/-- Static control-transfer targets of an IR op at `pc`. -/
def IrOp.staticTargets (pc : Nat) : IrOp → List Nat
  | .sbpf insn           => insnStaticTargets pc insn
  | .fusedCmpBranch fb _ => [fb.targetPc, fb.fallPc]
  | _                    => []

/-- Slots an op advances over in straight-line layout. -/
def IrOp.slotAdvance : IrOp → Nat
  | .sbpf insn           => insn.slots
  | .fusedCmpBranch _ _  => 2
  | _                    => 1

/-- Whether an op ends a basic block. -/
def IrOp.endsBlock : IrOp → Bool
  | .sbpf insn           => insn.isBlockTerminator
  | .fusedCmpBranch _ _  => true
  | _                    => false

/-- Whether an op transfers control unconditionally (no fallthrough). -/
def IrOp.endsUncond : IrOp → Bool
  | .fusedCmpBranch _ _ => true
  | .sbpf (.ja _)       => true
  | .sbpf .exit         => true
  | _                   => false

/-- Op-local well-formedness. -/
def IrOp.LocalWf : IrOp → Prop
  | .nop c               => 1 ≤ c ∧ c < 4096
  | .fusedCmpBranch fb c => c = 2 ∧ fb.aluTotal = true
  | _                    => True

/-! ## 2. The predicate -/

/-- `t` starts a basic block of `prog`: in range, a leader, and a non-empty slot. -/
def BlockStart (prog : IrProg) (t : Nat) : Prop :=
  t < prog.numSlots ∧ prog.isLeader[t]! = true ∧ prog.ops[t]!.isSome = true

/-- Well-formedness of the op `op` at slot `pc` of `prog`. -/
structure OpWf (prog : IrProg) (pc : Nat) (op : IrOp) : Prop where
  localWf  : op.LocalWf
  targets  : ∀ t ∈ op.staticTargets pc, BlockStart prog t
  noHole   : op.endsUncond = false → pc + op.slotAdvance < prog.numSlots →
    prog.ops[pc + op.slotAdvance]!.isSome = true
  lddwTail : ∀ i, op = .sbpf i → i.slots = 2 → prog.isLeader[pc + 1]! = false
  succ     : op.endsBlock = true → pc + op.slotAdvance < prog.numSlots →
    BlockStart prog (pc + op.slotAdvance)

/-- Structural well-formedness of an IR program. -/
structure IrWf (prog : IrProg) : Prop where
  opsSize    : prog.ops.size = prog.numSlots
  leaderSize : prog.isLeader.size = prog.numSlots
  entry      : BlockStart prog prog.entryPc
  ops        : ∀ pc op, prog.ops[pc]! = some op → OpWf prog pc op

/-! ## 3. Slotwise refinement -/

/-- `n` replaces `o` at `pc` without changing its control shape. -/
structure ShapeLe (pc : Nat) (n o : IrOp) : Prop where
  localWf : n.LocalWf
  targets : ∀ t ∈ n.staticTargets pc, t ∈ o.staticTargets pc
  adv     : n.slotAdvance = o.slotAdvance
  uncond  : o.endsUncond = true → n.endsUncond = true
  block   : n.endsBlock = true → o.endsBlock = true
  lddw    : ∀ i, n = .sbpf i → i.slots = 2 → ∃ j, o = .sbpf j ∧ j.slots = 2

/-- Slotwise refinement of optional ops. -/
def SlotLe (pc : Nat) : Option IrOp → Option IrOp → Prop
  | none, none     => True
  | some n, some o => ShapeLe pc n o
  | _, _           => False

theorem ShapeLe.refl {pc : Nat} {op : IrOp} (h : op.LocalWf) : ShapeLe pc op op :=
  ⟨h, fun _ ht => ht, rfl, id, id, fun i hi hs => ⟨i, hi, hs⟩⟩

/-- A straight-line, non-branching single-slot op may replace any single-slot op that
    falls through. -/
theorem ShapeLe.straight {pc : Nat} {n o : IrOp} (hloc : n.LocalWf)
    (hnt : n.staticTargets pc = []) (hna : n.slotAdvance = 1) (hnb : n.endsBlock = false)
    (hnl : ∀ i, n = .sbpf i → i.slots = 1)
    (hoa : o.slotAdvance = 1) (hou : o.endsUncond = false) : ShapeLe pc n o where
  localWf := hloc
  targets := by intro t ht; rw [hnt] at ht; cases ht
  adv     := hna.trans hoa.symm
  uncond  := by intro h; rw [hou] at h; cases h
  block   := by intro h; rw [hnb] at h; cases h
  lddw    := by intro i hi hs; rw [hnl i hi] at hs; cases hs

theorem BlockStart.transport {p p' : IrProg} {t : Nat} (hslots : p'.numSlots = p.numSlots)
    (hlead : p'.isLeader = p.isLeader)
    (hsome : ∀ pc : Nat, p'.ops[pc]!.isSome = p.ops[pc]!.isSome) (h : BlockStart p t) :
    BlockStart p' t :=
  ⟨hslots ▸ h.1, hlead ▸ h.2.1, (hsome t).trans h.2.2⟩

theorem SlotLe.isSome_eq {pc : Nat} {n o : Option IrOp} (h : SlotLe pc n o) :
    n.isSome = o.isSome := by
  cases n <;> cases o <;> simp_all [SlotLe]

/-- **Generic preservation**: a program map that keeps `numSlots`, `isLeader`, `entryPc`, and
    the op-array size, and refines every slot (`=` or `SlotLe`), preserves `IrWf`. -/
theorem IrWf.of_slotLe {p p' : IrProg} (h : IrWf p) (hslots : p'.numSlots = p.numSlots)
    (hlead : p'.isLeader = p.isLeader) (hentry : p'.entryPc = p.entryPc)
    (hsize : p'.ops.size = p.ops.size)
    (hrel : ∀ pc : Nat, p'.ops[pc]! = p.ops[pc]! ∨ SlotLe pc p'.ops[pc]! p.ops[pc]!) : IrWf p' := by
  have hsome : ∀ pc : Nat, p'.ops[pc]!.isSome = p.ops[pc]!.isSome := fun pc => by
    rcases hrel pc with he | hs
    · rw [he]
    · exact hs.isSome_eq
  have bs : ∀ {t}, BlockStart p t → BlockStart p' t := BlockStart.transport hslots hlead hsome
  refine ⟨hsize.trans (h.opsSize.trans hslots.symm), hlead ▸ h.leaderSize.trans hslots.symm,
    hentry ▸ bs h.entry, fun pc op hop => ?_⟩
  rcases hrel pc with he | hs
  · have hw := h.ops pc op (he ▸ hop)
    exact ⟨hw.localWf, fun t ht => bs (hw.targets t ht),
      fun hu hlt => (hsome _).trans (hw.noHole hu (hslots ▸ hlt)),
      fun i hi hs => hlead ▸ hw.lddwTail i hi hs,
      fun hb hlt => bs (hw.succ hb (hslots ▸ hlt))⟩
  · rw [hop] at hs
    cases ho : p.ops[pc]! with
    | none => rw [ho] at hs; exact hs.elim
    | some o =>
      rw [ho] at hs
      have hw := h.ops pc o ho
      refine ⟨hs.localWf, fun t ht => bs (hw.targets t (hs.targets t ht)), ?_, ?_, ?_⟩
      · intro hu hlt
        have hou : o.endsUncond = false := by
          cases hc : o.endsUncond
          · rfl
          · rw [hs.uncond hc] at hu; cases hu
        rw [hs.adv] at hlt ⊢
        exact (hsome _).trans (hw.noHole hou (hslots ▸ hlt))
      · intro i hi hsl
        obtain ⟨j, hj, hjs⟩ := hs.lddw i hi hsl
        exact hlead ▸ hw.lddwTail j hj hjs
      · intro hb hlt
        rw [hs.adv] at hlt ⊢
        exact bs (hw.succ (hs.block hb) (hslots ▸ hlt))

/-- Ops-array map lemma for slotwise `Option.map`. -/
theorem getElem!_map_optionMap (ops : Array (Option IrOp)) (f : IrOp → IrOp) (pc : Nat) :
    (ops.map (Option.map f))[pc]! = ops[pc]!.map f := by
  by_cases h : pc < ops.size
  · simp [getElem!_pos, h]
  · have h1 : ops[pc]! = none := by simp [getElem!_neg, h]; rfl
    have h2 : (ops.map (Option.map f))[pc]! = none := by simp [getElem!_neg, h]; rfl
    rw [h1, h2]; rfl

theorem OpWf.transport {p p' : IrProg} {pc : Nat} {op : IrOp} (hslots : p'.numSlots = p.numSlots)
    (hlead : p'.isLeader = p.isLeader)
    (hsome : ∀ q : Nat, p'.ops[q]!.isSome = p.ops[q]!.isSome) (hw : OpWf p pc op) : OpWf p' pc op :=
  have bs : ∀ {t}, BlockStart p t → BlockStart p' t := BlockStart.transport hslots hlead hsome
  ⟨hw.localWf, fun t ht => bs (hw.targets t ht),
    fun hu hlt => (hsome _).trans (hw.noHole hu (hslots ▸ hlt)),
    fun i hi hs => hlead ▸ hw.lddwTail i hi hs,
    fun hb hlt => bs (hw.succ hb (hslots ▸ hlt))⟩

/-- Replacing one non-empty slot by an op that is well-formed there preserves `IrWf`. -/
theorem IrWf.of_set {p : IrProg} (h : IrWf p) {idx : Nat} {n : IrOp}
    (hidx : p.ops[idx]!.isSome = true) (hn : OpWf p idx n) :
    IrWf { p with ops := p.ops.set! idx (some n) } := by
  have hlt : idx < p.ops.size := by
    by_cases hc : idx < p.ops.size
    · exact hc
    · have h0 : p.ops[idx]! = none := by simp [getElem!_neg, hc]; rfl
      rw [h0] at hidx; cases hidx
  have hsome : ∀ q : Nat, (p.ops.set! idx (some n))[q]!.isSome = p.ops[q]!.isSome := by
    intro q
    by_cases hq : q = idx
    · subst hq; rw [getElem_bang_set_bang_self p.ops q (some n) hlt]; exact hidx.symm
    · rw [getElem_bang_set_bang_ne p.ops idx q (some n) hq]
  refine ⟨by simp [h.opsSize], h.leaderSize,
    BlockStart.transport (p := p) (p' := { p with ops := p.ops.set! idx (some n) }) rfl rfl hsome h.entry,
    fun q op hop => ?_⟩
  by_cases hq : q = idx
  · subst hq
    rw [getElem_bang_set_bang_self p.ops q (some n) hlt] at hop
    injection hop with hop; subst hop
    exact OpWf.transport (p := p) (p' := { p with ops := p.ops.set! q (some n) }) rfl rfl hsome hn
  · rw [getElem_bang_set_bang_ne p.ops idx q (some n) hq] at hop
    exact OpWf.transport (p := p) (p' := { p with ops := p.ops.set! idx (some n) }) rfl rfl hsome
      (h.ops q op hop)

/-- Programs that only change their op array by a slotwise map with `SlotLe` preserve `IrWf`. -/
theorem IrWf.of_ops {p : IrProg} (h : IrWf p) (ops' : Array (Option IrOp))
    (hsize : ops'.size = p.ops.size)
    (hrel : ∀ pc : Nat, ops'[pc]! = p.ops[pc]! ∨ SlotLe pc ops'[pc]! p.ops[pc]!) :
    IrWf { p with ops := ops' } :=
  h.of_slotLe rfl rfl rfl hsize hrel

theorem IrWf.opWf {p : IrProg} (h : IrWf p) {pc : Nat} {op : IrOp} (hop : p.ops[pc]! = some op) :
    OpWf p pc op := h.ops pc op hop

end Trjitt.Pass.Ir
