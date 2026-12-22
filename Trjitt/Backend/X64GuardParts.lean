import Trjitt.Backend.X64HotLabels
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

/-- The private label of the block, if the slice binds it. -/
def bodyMark (s : EmitState) : Option UInt32 → EmitState
  | none => s
  | some id => s.markTargetHere id

theorem bodyMark_cb (s : EmitState) (b : Option UInt32) : (bodyMark s b).cb = s.cb := by
  cases b with
  | none => rfl
  | some id => exact markTargetHere_cb _ _

theorem bodyMark_size (s : EmitState) (b : Option UInt32) : (bodyMark s b).targetOffs.size = s.targetOffs.size := by
  cases b with
  | none => rfl
  | some id => exact mark_size _ _

/-- The state behind the operations of the slice. -/
def bodyOut (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) (w0 w1 : Bool) : EmitState :=
  emitX64SliceBody ir (hotPlan (drvInp plan)) (bodyMark (probesOut (armed s) g0 g1 w0 w1 s.allocTarget.2) (slBody ir plan i sl))
    sl.startPc.toNat sl.endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat sl.cuConsumedBefore.toNat w0 w1 false (drvXmm ir (drvInp plan))

/-- The state behind the way out of the slice for a guest whose windows are held, if it has one of its own. -/
def edgeOut (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) (w0 w1 : Bool) : EmitState :=
  emitCoveredEdge ir (hotPlan (drvInp plan)) (bodyOut ir plan i s sl g0 g1 w0 w1) sl.endPc.toNat (slRoute ir plan i sl)

/-- **The parts of a guarded slice.** -/
theorem guard_parts {sl : MachSlice} {gs : List WindowGuardPlan} (h : GuardOk ir plan i fast sl gs) :
    ∃ (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) (w0 w1 : Bool), gs = g0 :: g1.toList ∧
      (∀ g, g1 = some g → g0.winSlot ≠ g.winSlot) ∧
      (∀ g ∈ gs, ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → scratches (ir.getSlot q) g = true → spillOf w0 w1 g = true) ∧
      (∀ g ∈ gs, spillOf w0 w1 g = spills ir sl g) ∧
      ∀ s, emitSl ir plan i s sl = ((edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt
        (replayOf ir plan i s sl g0 w0 w1) := by
  have hsave : ∀ t, saveWindows t (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat) = t := fun t => by
    unfold saveWindows; rw [h.save0, h.save1]; rfl
  have hscan : ∀ g : WindowGuardPlan, g.winSlot = 0 ∨ g.winSlot = 1 → ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat →
      scratches (ir.getSlot q) g = true → spills ir sl g = true := by
    intro g hg q hq hlt hs
    obtain ⟨c0, c1⟩ := h.scan q hq hlt
    rcases hg with e | e <;> simp only [scratches, spills, e] at hs ⊢ <;> simp only [Bool.or_eq_true]
    · exact .inr (c0 hs)
    · exact .inr (c1 hs)
  rcases h.kind with ⟨g, hk, rfl⟩ | ⟨g, g', hk, rfl, hne⟩
  · have hg := h.slot g (List.mem_singleton_self _)
    let ns := spills ir sl g
    have es : spillOf (if g.winSlot == 0 then ns else false) (if g.winSlot == 1 then ns else false) g = ns := by
      rcases hg with e | e <;> simp only [spillOf, e] <;> rfl
    refine ⟨g, none, if g.winSlot == 0 then ns else false, if g.winSlot == 1 then ns else false, rfl, (fun _ h => by cases h), ?_,
      fun g' hg' => by rw [List.mem_singleton.mp hg']; exact es, fun s => ?_⟩
    · intro g' hg' q hq hlt hs
      rw [List.mem_singleton] at hg'
      subst hg'
      rw [es]; exact hscan _ hg q hq hlt hs
    · rw [emitSl_eq ir plan i, hk]
      unfold emitX64Slice edgeOut bodyOut probesOut replayOf
      dsimp only
      rw [es]
      generalize hB : slBody ir plan i sl = B
      generalize hR : slRoute ir plan i sl = R
      have c1 : (R.isNone && B.isNone && loneHead ir sl.startPc.toNat sl.endPc.toNat) = false := by
        cases R <;> cases B <;> first | exact h.notLone hB hR | rfl
      have c2 : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm == 0) = true := by rw [h.first]; rfl
      have c4 : (R.isNone && B.isNone && (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair.isEmpty &&
          loneHead ir sl.startPc.toNat sl.endPc.toNat) = false := by
        rw [h.repair]; simpa using c1
      have c3 : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm == 0 && R.isNone && B.isNone &&
          ((R.isNone && B.isNone && (X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair.isEmpty &&
            loneHead ir sl.startPc.toNat sl.endPc.toNat) || sl.startPc.toNat + 1 == sl.endPc.toNat) &&
          X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g) = false := by
        rw [c4, Bool.false_or]
        by_cases e : sl.startPc.toNat + 1 = sl.endPc.toNat
        · cases R with
          | some => simp
          | none =>
            cases B with
            | some => simp
            | none =>
              rw [show X64Xmm.singletonHeadFits ir ((drvInp plan).block i) { sl with kind := .guarded1 g } g = false from
                h.notOne hB hR g rfl e, Bool.and_false]
        · rw [show (sl.startPc.toNat + 1 == sl.endPc.toNat) = false from beq_false_of_ne e, Bool.and_false, Bool.false_and]
      rw [show (_ && _ && _ && (_ || _) && _ : Bool) = false from c3, c4]
      simp only [c2, Bool.false_eq_true, ↓reduceIte, Bool.not_false, bne, Bool.not_true, Bool.false_and, Bool.true_and, hsave]
      rw [show sl.endPc.toNat.toUInt32 = sl.endPc from UInt32.ofNat_toNat]
      cases B <;> rfl
  · have hg := h.slot g List.mem_cons_self
    have hg' := h.slot g' (List.mem_cons_of_mem _ List.mem_cons_self)
    let n0 := spills ir sl g
    let n1 := spills ir sl g'
    have es : spillOf ((g.winSlot == 0 && n0) || (g'.winSlot == 0 && n1)) ((g.winSlot == 1 && n0) || (g'.winSlot == 1 && n1)) g = n0 ∧
        spillOf ((g.winSlot == 0 && n0) || (g'.winSlot == 0 && n1)) ((g.winSlot == 1 && n0) || (g'.winSlot == 1 && n1)) g' = n1 := by
      generalize n0 = x0
      generalize n1 = x1
      rcases hg with e | e <;> rcases hg' with e' | e' <;> (try exact absurd (e.trans e'.symm) hne) <;> simp only [spillOf, e, e'] <;>
        cases x0 <;> cases x1 <;> exact ⟨rfl, rfl⟩
    refine ⟨g, some g', (g.winSlot == 0 && n0) || (g'.winSlot == 0 && n1), (g.winSlot == 1 && n0) || (g'.winSlot == 1 && n1), rfl,
      (fun _ h => by cases h; exact hne), ?_, fun x hx => ?_, fun s => ?_⟩
    · intro x hx q hq hlt hs
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [es.1]; exact hscan _ hg q hq hlt hs
      · rw [List.mem_singleton] at hx
        subst hx
        rw [es.2]; exact hscan _ hg' q hq hlt hs
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact es.1
      · rw [List.mem_singleton.mp hx]; exact es.2
    · rw [emitSl_eq ir plan i, hk]
      unfold emitX64Slice edgeOut bodyOut probesOut replayOf
      dsimp only
      rw [es.1, es.2]
      have c2 : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).first.xmm == 0) = true := by rw [h.first]; rfl
      have c3 : ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).second.xmm == 0) = true := by rw [h.second]; rfl
      simp only [c2, c3, ↓reduceIte, hsave]
      cases slBody ir plan i sl <;> rfl

/-! ## Behind a point of the block -/

/-- What every step of the emission satisfies, the rest of a block satisfies. -/
theorem Chain.lift {R : EmitState → EmitState → Prop} (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (slot : ∀ s pc cu, R s (slotOut ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false pc cu s))
    (code : ∀ (s : EmitState) f, R s (s.withCb f)) (stub : ∀ (s : EmitState) k, R s (s.stubFor k).1)
    (slice : ∀ s sl, R s (emitSl ir plan i s sl))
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
    | guarded sl gs h => exact slice _ _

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

theorem leaves_emitSl (s : EmitState) (sl : MachSlice) : Leaves (bodyIds ir plan i) s (emitSl ir plan i s sl) := by
  rw [emitSl_eq]
  exact leaves_slice _ _ _ _ _ _ _ _ fun id h _ => ⟨fun _ _ => .inl (slBody_mem ir plan i h)⟩

/-- Behind its first slot the block binds no other block's label. -/
theorem leaves_behind {s e : EmitState} {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat}
    (h : Chain ir plan i fast Q s pc cu e pcE cuE) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hpc : ((drvInp plan).block i).startPc.toNat < pc) : Leaves [] s (hot ir (drvInp plan) (i + 1)).1 := by
  have key : Leaves [] s e := by
    clear ht
    induction h with
    | nil => exact .refl _ _
    | @slot s e pc cu _ _ _ _ _ _ ih => exact (inferInstance : Leaves [] s (slotOut _ _ _ _ _ _ _ s)).trans (ih (by omega))
    | item _ hi _ ih =>
      refine Leaves.trans ?_ (ih (by have := hi.span.1; omega))
      cases hi with
      | lone sl g h =>
        haveI : ∀ t, Leaves [] t (loneIn ir plan i t sl g) := fun t => by unfold loneIn; infer_instance
        infer_instance
      | guarded sl gs h =>
        rw [emitSl_eq]
        exact leaves_slice _ _ _ _ _ _ _ _ fun id hb => by
          unfold slBody at hb
          rw [ite_eq_right (by rw [beq_iff_eq]; intro e; rw [e] at hpc; exact absurd hpc (Nat.lt_irrefl _))] at hb
          cases hb
  exact key.trans (by rw [ht]; unfold blockTail; infer_instance)

/-- The state behind the slices, up to the next block. -/
structure After (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) : Prop where
  leaves : Leaves (bodyIds ir plan i) s (hot ir (drvInp plan) (i + 1)).1
  tidy   : Tidy s (hot ir (drvInp plan) (i + 1)).1
  flags  : Flags s (hot ir (drvInp plan) (i + 1)).1
  walk   : Walk (fixedIds ir (drvInp plan)) s (hot ir (drvInp plan) (i + 1)).1

theorem after_of_rest {s e : EmitState} {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat}
    (h : Chain ir plan i fast Q s pc cu e pcE cuE) (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e) : After ir plan i s where
  leaves := (Chain.lift (R := Leaves (bodyIds ir plan i)) (.refl _) (fun h h' => h.trans h') (fun _ _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun s sl => leaves_emitSl s sl) h).trans (by
      rw [ht]; unfold blockTail; infer_instance)
  tidy := (Chain.lift (R := Tidy) .refl (fun h h' => h.trans h') (fun _ _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => by rw [emitSl_eq]; exact tidy_slice ..) h).trans (by rw [ht]; unfold blockTail; infer_instance)
  flags := (Chain.lift (R := Flags) .refl (fun h h' => h.trans h') (fun _ _ _ => inferInstance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => by rw [emitSl_eq]; exact flags_slice ..) h).trans (by rw [ht]; unfold blockTail; infer_instance)
  walk := (h.walk w).trans (by rw [ht]; unfold blockTail; infer_instance)

/-- The label block `i` hands to the next one, if any, was allocated first of all. -/
theorem route_id (h : DriverFits ir plan) (hi : i < (drvInp plan).headers.size) {id : UInt32}
    (e : (hot ir (drvInp plan) (i + 1)).2 = some id) : id.toNat = (hot ir (drvInp plan) i).1.targetOffs.size ∧
      (est ir (drvInp plan) i) = (hot ir (drvInp plan) i).1.allocTarget.1 := by
  have hz := (hot_ok ir (drvInp plan) (i + 1)).body id e (small_hot h hi)
  change (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1).map Prod.fst = some id at e
  unfold routeAt at e
  split at e
  · rename_i hr
    cases e
    have z := (small_hot h (i := i + 1) hi).1
    have ez : est ir (drvInp plan) i = (hot ir (drvInp plan) i).1.allocTarget.1 := by unfold est blockIn; rw [ite_eq_left hr]
    have z' : (est ir (drvInp plan) i).targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := (tidy_block (i := i) ..).size
    rw [ez, alloc_size] at z'
    refine ⟨?_, ez⟩
    rw [(allocTarget_facts _).2.2.1, (good_hot h (Nat.le_of_lt hi)).skip, alloc_id (by omega)]
  · cases e

/-- **A label bound in the block lands where it was bound**: `x` is the state it is bound in, `s'` a later state in which nothing
    is waiting for it, and what follows `x` rebinds only the labels in `L` and, behind `s'`, those in `M`. -/
theorem label_lands' (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    {x s' : EmitState} {id : UInt32} {L M : List Nat} (hB : fixedIds ir (drvInp plan) ≤ id.toNat)
    (hn : ∀ r, (hot ir (drvInp plan) (i + 1)).2 = some r → r.toNat ≠ id.toNat)
    (hid : id.toNat < x.targetOffs.size) (hsk : x.targets.skip = 0) (hw : CodeBufFixupsWf x.cb) (hL : id.toNat ∉ L) (hM : id.toNat ∉ M)
    (hl : Leaves L (x.markTargetHere id) s') (hg : Grew x.cb s'.cb) (hp : ¬ Pending s' id.toNat)
    (Al : Leaves M s' (hot ir (drvInp plan) (i + 1)).1) (At : Tidy s' (hot ir (drvInp plan) (i + 1)).1)
    (Aw : Walk (fixedIds ir (drvInp plan)) s' (hot ir (drvInp plan) (i + 1)).1) :
    id.toNat < (compileX64CodeBuf ir plan).2.size ∧ finalAt ir plan id.toNat = offAt ir plan x ∧
      finalAt ir plan id.toNat < (compileX64 ir plan).code.size := by
  have hSh : Small (sHot ir (drvInp plan)) := small_hot h (Nat.le_refl _)
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have l1 : Leaves (L ++ M) _ _ := (hl.mono fun _ h => List.mem_append_left _ h).trans (Al.mono fun _ h => List.mem_append_right _ h)
  have k1 : (hot ir (drvInp plan) (i + 1)).1.targetOffs[id.toNat]! = x.cb.bytes.size.toUInt32 := by
    rw [l1.keep hS1.1 (by rw [markTargetHere_targets]; exact hsk) _ (by rw [mark_size]; exact hid)
      (fun h => (List.mem_append.mp h).elim hL hM), mark_get hsk hid]
  have z1 : id.toNat < (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have := l1.size; rw [mark_size] at this; omega
  have hsk1 : (hot ir (drvInp plan) (i + 1)).1.targets.skip = 0 := (good_hot h hi).skip
  have t1 := At.trans (steps_hot .refl (fun h h' => h.trans h') ir (drvInp plan) (tidy_next ir (drvInp plan)) hi)
  have hsk' : s'.targets.skip = 0 := by rw [hl.targets, markTargetHere_targets]; exact hsk
  have k2 := leaves_hot hs hi hSh.1 hsk1 id.toNat (by unfold fixedIds at hB; omega) z1 hn
  have z2 : id.toNat < s'.targetOffs.size := by have := hl.size; rw [mark_size] at this; omega
  have hpH : ¬ Pending (sHot ir (drvInp plan)) id.toNat := fun hq => by
    rcases t1.pend hSh.1 hsk' _ hq with hq | hq
    · exact hp hq
    · omega
  have z3 : id.toNat < (sHot ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le z2 t1.size
  obtain ⟨f1, f2⟩ := free_keep h hB z3 hpH
  have L1 := label_front h hw (hg.trans Aw.cb) (hot_to_fault ir plan (i := i + 1) hi).1 f1
    (by unfold fixedIds at hB; omega) (dyn_not_tail hB) (by rw [f2, k2, k1])
  exact ⟨L1.lt, by unfold finalAt offAt; rw [L1.offset], L1.inside⟩

/-- The same for a label the block allocated itself. -/
theorem label_lands (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    {x s' : EmitState} {id : UInt32} {L : List Nat} (hB : (est ir (drvInp plan) i).targetOffs.size ≤ id.toNat)
    (hid : id.toNat < x.targetOffs.size) (hsk : x.targets.skip = 0) (hw : CodeBufFixupsWf x.cb) (hL : id.toNat ∉ L)
    (hl : Leaves L (x.markTargetHere id) s') (hg : Grew x.cb s'.cb) (hp : ¬ Pending s' id.toNat) (A : After ir plan i s') :
    id.toNat < (compileX64CodeBuf ir plan).2.size ∧ finalAt ir plan id.toNat = offAt ir plan x ∧
      finalAt ir plan id.toNat < (compileX64 ir plan).code.size := by
  have w : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (est ir (drvInp plan) i) := walk_blockIn ir _ _ i _
  have hz := w.size
  refine label_lands' h hs hi (Nat.le_trans (hot_ok ir (drvInp plan) i).base (Nat.le_trans hz hB)) (fun r e => ?_) hid hsk hw hL
    (fun hm => ?_) hl hg hp A.leaves A.tidy A.walk
  · obtain ⟨e1, e2⟩ := route_id h hi e
    rw [e2, alloc_size] at hB; omega
  · unfold bodyIds at hm
    cases hb : (hot ir (drvInp plan) i).2 with
    | none => rw [hb] at hm; simp at hm
    | some r =>
      rw [hb] at hm; simp at hm
      have := ((hot_ok ir (drvInp plan) i).body r hb (small_hot h (Nat.le_of_lt hi))).2
      omega

end Parts

#trjitt_verify_axioms guard_parts
#trjitt_verify_axioms after_of_rest
#trjitt_verify_axioms label_lands

end Trjitt.Backend.X64BlockRun
