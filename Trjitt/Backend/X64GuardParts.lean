import Trjitt.Backend.X64HotLabels
import Trjitt.Backend.X64WindowLone
import Trjitt.Backend.X64WinProbeSite

/-!
# How a guarded slice is laid out

`guard_parts`: a guarded slice is emitted as its probes, its operations, the rejoin label and a queued replay. `Placement`: where
the labels of the slice land in the image, and that its stubs and its replay are among those the driver emits.
-/

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach

/-- The state behind the probes of guards `g0` and, if there is one, `g1`. `dt` is the label a failed probe goes to. -/
def probesOut (s : EmitState) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) (w0 w1 : Bool) (dt : UInt32) : EmitState :=
  match g1 with
  | none => (firstProbe s g0 (spillOf w0 w1 g0) dt).1
  | some g => emitProbeSite (firstProbe s g0 (spillOf w0 w1 g0) dt).1 g (spillOf w0 w1 g) dt

section Parts
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool}

/-- The state the probes start from: the replay label and the rejoin label are allocated. -/
abbrev armed (s : EmitState) : EmitState := s.allocTarget.1.allocTarget.1

/-- The replay the slice queues. -/
def replayOf (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (w0 w1 : Bool) : ColdDeoptTask where
  targetId := s.allocTarget.2
  blockEndPc := ((drvInp plan).block i).endPc
  blockMaxCu := ((drvInp plan).block i).blockMaxCu
  startPc := sl.startPc
  endPc := sl.endPc
  cuConsumedBefore := sl.cuConsumedBefore
  rejoinTgt := s.allocTarget.1.allocTarget.2
  external := (firstProbe (armed s) g0 (spillOf w0 w1 g0) s.allocTarget.2).2

/-- The state behind the operations of the slice. -/
def bodyOut (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) (w0 w1 : Bool) : EmitState :=
  emitX64SliceBody ir (hotPlan (drvInp plan)) (probesOut (armed s) g0 g1 w0 w1 s.allocTarget.2) sl.startPc.toNat sl.endPc.toNat
    ((drvInp plan).block i).blockMaxCu.toNat sl.cuConsumedBefore.toNat w0 w1 false (drvXmm ir (drvInp plan))

/-- **The parts of a guarded slice.** -/
theorem guard_parts {sl : MachSlice} {gs : List WindowGuardPlan} (h : GuardOk ir plan i fast sl gs) :
    ∃ (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) (w0 w1 : Bool), gs = g0 :: g1.toList ∧
      (∀ g, g1 = some g → g0.winSlot ≠ g.winSlot) ∧
      (∀ g ∈ gs, ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → scratches (ir.getSlot q) g = true → spillOf w0 w1 g = true) ∧
      ∀ s, emitSl ir plan i s sl = ((bodyOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt
        (replayOf ir plan i s sl g0 w0 w1) := by
  have hsave : ∀ t, saveWindows t (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat) = t := fun t => by
    unfold saveWindows; rw [h.save0, h.save1]; rfl
  have hscan : ∀ g : WindowGuardPlan, g.winSlot = 0 ∨ g.winSlot = 1 → ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat →
      scratches (ir.getSlot q) g = true → (g.clobbersHostReg || (if g.winSlot == 0 then
        (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1 else (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2)) = true := by
    intro g hg q hq hlt hs
    obtain ⟨c0, c1⟩ := h.scan q hq hlt
    rcases hg with e | e <;> simp only [scratches, e] at hs ⊢ <;> simp only [Bool.or_eq_true]
    · exact .inr (c0 hs)
    · exact .inr (c1 hs)
  rcases h.kind with ⟨g, hk, rfl⟩ | ⟨g, g', hk, rfl, hne⟩
  · have hg := h.slot g (List.mem_singleton_self _)
    let ns := g.clobbersHostReg || (if g.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1
      else (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2)
    have es : spillOf (if g.winSlot == 0 then ns else false) (if g.winSlot == 1 then ns else false) g = ns := by
      rcases hg with e | e <;> simp only [spillOf, e] <;> rfl
    refine ⟨g, none, if g.winSlot == 0 then ns else false, if g.winSlot == 1 then ns else false, rfl, (fun _ h => by cases h), ?_, fun s => ?_⟩
    · intro g' hg' q hq hlt hs
      rw [List.mem_singleton] at hg'
      subst hg'
      rw [es]; exact hscan _ hg q hq hlt hs
    · rw [emitSl_plain ir plan i h.hands h.takes, hk]
      unfold emitX64Slice bodyOut probesOut replayOf
      dsimp only
      rw [es]
      have c1 : (loneHead ir sl.startPc.toNat sl.endPc.toNat) = false := h.notLone
      have c2 : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm == 0) = true := by rw [h.first]; rfl
      have c3 : (sl.startPc.toNat + 1 == sl.endPc.toNat &&
          X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g) = false := by
        by_cases e : sl.startPc.toNat + 1 = sl.endPc.toNat
        · have := h.notOne g rfl e
          rw [show X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g = false from this, Bool.and_false]
        · rw [show (sl.startPc.toNat + 1 == sl.endPc.toNat) = false from beq_false_of_ne e, Bool.false_and]
      simp only [c1, c2, Bool.and_false, Bool.false_or, Bool.and_true, Option.isNone_none, Bool.true_and, c3, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, bne, Bool.not_true, Bool.false_and, hsave, emitCoveredEdge]
      rw [show sl.endPc.toNat.toUInt32 = sl.endPc from UInt32.ofNat_toNat]
  · have hg := h.slot g List.mem_cons_self
    have hg' := h.slot g' (List.mem_cons_of_mem _ List.mem_cons_self)
    let n0 := g.clobbersHostReg || (if g.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1
      else (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2)
    let n1 := g'.clobbersHostReg || (if g'.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1
      else (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2)
    have es : spillOf ((g.winSlot == 0 && n0) || (g'.winSlot == 0 && n1)) ((g.winSlot == 1 && n0) || (g'.winSlot == 1 && n1)) g = n0 ∧
        spillOf ((g.winSlot == 0 && n0) || (g'.winSlot == 0 && n1)) ((g.winSlot == 1 && n0) || (g'.winSlot == 1 && n1)) g' = n1 := by
      generalize n0 = x0
      generalize n1 = x1
      rcases hg with e | e <;> rcases hg' with e' | e' <;> (try exact absurd (e.trans e'.symm) hne) <;> simp only [spillOf, e, e'] <;>
        cases x0 <;> cases x1 <;> exact ⟨rfl, rfl⟩
    refine ⟨g, some g', (g.winSlot == 0 && n0) || (g'.winSlot == 0 && n1), (g.winSlot == 1 && n0) || (g'.winSlot == 1 && n1), rfl,
      (fun _ h => by cases h; exact hne), ?_, fun s => ?_⟩
    · intro x hx q hq hlt hs
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [es.1]; exact hscan _ hg q hq hlt hs
      · rw [List.mem_singleton] at hx
        subst hx
        rw [es.2]; exact hscan _ hg' q hq hlt hs
    · rw [emitSl_plain ir plan i h.hands h.takes, hk]
      unfold emitX64Slice bodyOut probesOut replayOf
      dsimp only
      rw [es.1, es.2]
      have c2 : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm == 0) = true := by rw [h.first]; rfl
      have c3 : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).second.xmm == 0) = true := by rw [h.second]; rfl
      simp only [c2, c3, ↓reduceIte, hsave, emitCoveredEdge]
      rfl

/-! ## Behind a point of the block -/

/-- What every step of the emission satisfies, the rest of a block satisfies. -/
theorem Chain.lift {R : EmitState → EmitState → Prop} (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (slot : ∀ s pc cu, R s (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s))
    (code : ∀ (s : EmitState) f, R s (s.withCb f)) (stub : ∀ (s : EmitState) k, R s (s.stubFor k).1)
    (slice : ∀ s sl, R s (emitX64Slice ir (hotPlan (drvInp plan)) s ((drvInp plan).block i) sl none none (drvXmm ir (drvInp plan))))
    {Q : Nat → IrOpView → Prop} {s e : EmitState} {pc cu pcE cuE : Nat} (h : Chain ir plan i fast Q s pc cu e pcE cuE) : R s e := by
  induction h with
  | nil => exact refl _
  | slot _ _ _ _ ih => exact trans (slot _ _ _) ih
  | item _ hi _ ih =>
    refine trans ?_ ih
    cases hi with
    | lone sl g h =>
      refine trans ?_ (slot _ _ _)
      unfold loneIn saveWindows
      split
      · exact trans (stub _ _) (code _ _)
      · exact trans (trans (stub _ _) (code _ _)) (code _ _)
    | guarded sl gs h => rw [emitSl_plain ir plan i h.hands h.takes]; exact slice _ _

theorem tidy_next (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) : Tidy (hot ir inp i).1 (hot ir inp (i + 1)).1 := by
  have h1 : Tidy (hot ir inp i).1 (blockIn ir inp i (hot ir inp i).1) := by
    unfold blockIn
    split
    · exact tidy_alloc _
    · exact .refl _
  exact h1.trans (tidy_block (i := i) ..)

theorem steps_hot {R : EmitState → EmitState → Prop} (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (ir : PackedIrProg) (inp : X64Stream.Input) (next : ∀ i, R (hot ir inp i).1 (hot ir inp (i + 1)).1) {i : Nat}
    (hi : i ≤ inp.headers.size) : R (hot ir inp i).1 (sHot ir inp) := by
  have h1 : ∀ d, R (hot ir inp i).1 (hot ir inp (i + d)).1 := by
    intro d
    induction d with
    | zero => exact refl _
    | succ d ih => exact trans ih (next (i + d))
  have := h1 (inp.headers.size - i)
  rw [Nat.add_sub_cancel' hi] at this
  exact this

/-- The state behind the slices, up to the next block. -/
structure After (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) : Prop where
  leaves : Leaves [] s (hot ir (drvInp plan) (i + 1)).1
  tidy   : Tidy s (hot ir (drvInp plan) (i + 1)).1
  flags  : Flags s (hot ir (drvInp plan) (i + 1)).1
  walk   : Walk (fixedIds ir (drvInp plan)) s (hot ir (drvInp plan) (i + 1)).1

theorem after_of_rest {s e : EmitState} {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat}
    (h : Chain ir plan i fast Q s pc cu e pcE cuE) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e) : After ir plan i s where
  leaves := (Chain.lift (R := Leaves []) (.refl []) (fun h h' => h.trans h') (fun _ _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => leaves_slice _ _ _ _ _ _ _ _ fun _ h => by cases h) h).trans (by
      rw [ht]; unfold blockTail; infer_instance)
  tidy := (Chain.lift (R := Tidy) .refl (fun h h' => h.trans h') (fun _ _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => tidy_slice ..) h).trans (by rw [ht]; unfold blockTail; infer_instance)
  flags := (Chain.lift (R := Flags) .refl (fun h h' => h.trans h') (fun _ _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => flags_slice ..) h).trans (by rw [ht]; unfold blockTail; infer_instance)
  walk := h.walk.trans (by rw [ht]; unfold blockTail; infer_instance)

/-- **A label bound in the block lands where it was bound**: `x` is the state it is bound in, `s'` a later state in which nothing
    is waiting for it, and what follows `x` rebinds only the labels in `L`. -/
theorem label_lands (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    (hh : handsNone ir plan i) {x s' : EmitState} {id : UInt32} {L : List Nat} (hB : fixedIds ir (drvInp plan) ≤ id.toNat)
    (hid : id.toNat < x.targetOffs.size) (hsk : x.targets.skip = 0) (hw : CodeBufFixupsWf x.cb) (hL : id.toNat ∉ L)
    (hl : Leaves L (x.markTargetHere id) s') (hg : Grew x.cb s'.cb) (hp : ¬ Pending s' id.toNat) (A : After ir plan i s') :
    id.toNat < (compileX64CodeBuf ir plan).2.size ∧ finalAt ir plan id.toNat = offAt ir plan x ∧
      finalAt ir plan id.toNat < (compileX64 ir plan).code.size := by
  have hSh : Small (sHot ir (drvInp plan)) := small_hot h (Nat.le_refl _)
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have l1 := hl.trans (A.leaves.mono (fun _ h => absurd h List.not_mem_nil))
  have k1 : (hot ir (drvInp plan) (i + 1)).1.targetOffs[id.toNat]! = x.cb.bytes.size.toUInt32 := by
    rw [l1.keep hS1.1 (by rw [markTargetHere_targets]; exact hsk) _ (by rw [mark_size]; exact hid) hL, mark_get hsk hid]
  have z1 : id.toNat < (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have := l1.size; rw [mark_size] at this; omega
  have hsk1 : (hot ir (drvInp plan) (i + 1)).1.targets.skip = 0 := (good_hot h hi).skip
  have t1 := A.tidy.trans (steps_hot .refl (fun h h' => h.trans h') ir (drvInp plan) (tidy_next ir (drvInp plan)) hi)
  have hsk' : s'.targets.skip = 0 := by rw [hl.targets, markTargetHere_targets]; exact hsk
  have k2 := leaves_hot hs hi (body_none ir plan (i + 1) (fun k hk => by rw [show k = i by omega]; exact hh)) hSh.1 hsk1 id.toNat
    (by unfold fixedIds at hB; omega) z1
  have z2 : id.toNat < s'.targetOffs.size := by have := hl.size; rw [mark_size] at this; omega
  have hpH : ¬ Pending (sHot ir (drvInp plan)) id.toNat := fun hq => by
    rcases t1.pend hSh.1 hsk' _ hq with hq | hq
    · exact hp hq
    · omega
  have z3 : id.toNat < (sHot ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le z2 t1.size
  obtain ⟨f1, f2⟩ := free_keep h hB z3 hpH
  have L1 := label_front h hw (hg.trans A.walk.cb) (hot_to_fault ir plan (i := i + 1) hi).1 f1
    (by unfold fixedIds at hB; omega) (dyn_not_tail hB) (by rw [f2, k2, k1])
  exact ⟨L1.lt, by unfold finalAt offAt; rw [L1.offset], L1.inside⟩

end Parts

#trjitt_verify_axioms guard_parts
#trjitt_verify_axioms after_of_rest
#trjitt_verify_axioms label_lands

end Trjitt.Backend.X64BlockRun
