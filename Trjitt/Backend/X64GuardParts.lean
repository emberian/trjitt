import Trjitt.Backend.X64HotLabels
import Trjitt.Backend.X64BlockChain
import Trjitt.Backend.X64WinProbeSite

/-!
# How a guarded slice is laid out

`guard_scratch`: a slice copies the windows its operations' scratch uses would lose. `label_lands`: where a label bound in a block
lands in the image.
-/

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach

section Parts
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat} {fast : Bool}

theorem bodyMark_cb (s : EmitState) (b : Option UInt32) : (bodyMark s b).cb = s.cb := by
  cases b with
  | none => rfl
  | some id => exact markTargetHere_cb _ _

theorem bodyMark_size (s : EmitState) (b : Option UInt32) : (bodyMark s b).targetOffs.size = s.targetOffs.size := by
  cases b with
  | none => rfl
  | some id => exact mark_size _ _

/-- The slice copies a window whenever one of its operations uses the window's register as scratch. -/
theorem guard_scratch {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} (h : GuardOk ir plan i fast sl g0 g1) :
    ∀ g ∈ guardPair g0 g1, ∀ q, Strides ir sl.startPc.toNat q → q < guardStop ir plan i g1 sl → scratches (ir.getSlot q) g = true →
      spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g = true := by
  intro g hg q hq hlt hs
  have hsc : (if g.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat (guardStop ir plan i g1 sl)).1
      else (sliceClobbersWinRegs ir sl.startPc.toNat (guardStop ir plan i g1 sl)).2) = true := by
    obtain ⟨c0, c1⟩ := h.scan q hq hlt
    rcases h.slot g hg with e | e <;> simp only [scratches, e] at hs ⊢
    · exact c0 hs
    · exact c1 hs
  cases g1 with
  | none =>
    obtain rfl : g = g0 := by simpa [guardPair] using hg
    unfold spillsOf spillPair
    dsimp only
    rw [hsc, Bool.or_true]
    rcases h.slot g hg with e | e <;> simp only [spillOf, e] <;> rfl
  | some g' =>
    have hd := h.differ g' rfl
    have h0 := h.slot g0 List.mem_cons_self
    have h1 := h.slot g' (List.mem_cons_of_mem _ List.mem_cons_self)
    unfold spillsOf spillPair
    dsimp only
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [hsc, Bool.or_true]
      rcases h0 with e | e <;> simp only [spillOf, e] <;> simp
    · obtain rfl : g = g' := by simpa using hg
      rw [hsc, Bool.or_true]
      rcases h1 with e | e <;> simp only [spillOf, e] <;> simp

/-- A guarded slice binds no other block's label but the private one of its block. -/
theorem leaves_guardOut {L : List Nat} (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan)
    (hb : ∀ id, slBody ir plan i sl = some id → id.toNat ∈ L) : Leaves L s (guardOut ir plan i s sl g0 g1) := by
  unfold guardOut replayOf edgePart bodyPart bodyMark guardsPart firstPart firstOut secondOut
  cases e : slBody ir plan i sl with
  | none =>
    cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance
  | some id =>
    haveI : ∀ t, Binds L s t id := fun _ => ⟨fun _ _ => .inl (hb id e)⟩
    cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance

theorem tidy_guardOut (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) :
    Tidy s (guardOut ir plan i s sl g0 g1) := by
  unfold guardOut replayOf edgePart bodyPart bodyMark guardsPart firstPart firstOut secondOut
  cases slBody ir plan i sl <;> cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance

theorem flags_guardOut (s : EmitState) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) :
    Flags s (guardOut ir plan i s sl g0 g1) := by
  unfold guardOut replayOf edgePart bodyPart bodyMark guardsPart firstPart firstOut secondOut
  cases slBody ir plan i sl <;> cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance

/-! ## Behind a point of the block -/

/-- What every step of the emission satisfies, the rest of a block satisfies. -/
theorem Chain.lift {inv : Bool} {R : EmitState → EmitState → Prop} (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (slot : ∀ s pc cu ms, R s (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s ms))
    (inverted : ∀ s pc cu, R s (invertedOut ir plan i pc cu s))
    (code : ∀ (s : EmitState) f, R s (s.withCb f)) (stub : ∀ (s : EmitState) k, R s (s.stubFor k).1)
    (guards : ∀ s sl g0 g1, R s (guardOut ir plan i s sl g0 g1))
    {Q : Nat → IrOpView → Prop} {s e : EmitState} {pc cu pcE cuE : Nat} (h : Chain ir plan i fast Q s pc cu e pcE cuE inv) : R s e := by
  induction h with
  | nil => exact refl _
  | inverted => exact inverted _ _ _
  | slot _ _ _ _ ih => exact trans (slot _ _ _ _) ih
  | item _ hi _ ih =>
    refine trans ?_ ih
    cases hi with
    | lone sl g h =>
      refine trans ?_ (slot _ _ _ _)
      unfold loneIn saveWindows
      split
      · exact trans (stub _ _) (code _ _)
      · exact trans (trans (stub _ _) (code _ _)) (code _ _)
    | guarded sl g0 g1 h => exact guards _ _ _ _
    | pubkey sl g0 g1 h => exact guards _ _ _ _
    | mirror => exact code _ _

#trjitt_verify_axioms Chain.lift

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

/-- Behind its first slot the block binds no other block's label. -/
theorem leaves_behind {inv : Bool} {s e : EmitState} {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat}
    (h : Chain ir plan i fast Q s pc cu e pcE cuE inv) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e)
    (hpc : ((drvInp plan).block i).startPc.toNat < pc) : Leaves [] s (hot ir (drvInp plan) (i + 1)).1 := by
  have key : Leaves [] s e := by
    clear ht
    induction h with
    | nil => exact .refl _ _
    | inverted => unfold invertedOut emitInverted; infer_instance
    | @slot _ s e pc cu _ _ _ _ _ _ ih => exact (inferInstance : Leaves [] s (slotOut _ _ _ _ _ _ _ s _)).trans (ih (by omega))
    | item _ hi _ ih =>
      refine Leaves.trans ?_ (ih (by have := hi.span.1; omega))
      cases hi with
      | lone sl g h =>
        haveI : ∀ t, Leaves [] t (loneIn ir plan i t sl g) := fun t => by unfold loneIn; infer_instance
        infer_instance
      | guarded sl g0 g1 h | pubkey sl g0 g1 h =>
        exact leaves_guardOut _ _ _ _ fun id hb => by
          unfold slBody at hb
          rw [ite_eq_right (by rw [beq_iff_eq]; intro e; rw [e] at hpc; exact absurd hpc (Nat.lt_irrefl _))] at hb
          cases hb
      | mirror => unfold mirrorOut; infer_instance
  exact key.trans (by rw [ht]; unfold blockFinish blockTail; infer_instance)

/-- The state behind the slices, up to the next block. -/
structure After (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (s : EmitState) : Prop where
  leaves : Leaves (bodyIds ir plan i) s (hot ir (drvInp plan) (i + 1)).1
  tidy   : Tidy s (hot ir (drvInp plan) (i + 1)).1
  flags  : Flags s (hot ir (drvInp plan) (i + 1)).1
  walk   : Walk (fixedIds ir (drvInp plan)) s (hot ir (drvInp plan) (i + 1)).1

theorem after_of_rest {inv : Bool} {s e : EmitState} {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat}
    (h : Chain ir plan i fast Q s pc cu e pcE cuE inv) (w : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e) : After ir plan i s where
  leaves := (Chain.lift (R := Leaves (bodyIds ir plan i)) (.refl _) (fun h h' => h.trans h') (fun _ _ _ _ => inferInstance)
    (fun _ _ _ => by unfold invertedOut emitInverted; infer_instance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun s sl g0 g1 => leaves_guardOut s sl g0 g1 fun _ h => slBody_mem ir plan i h) h).trans (by
      rw [ht]; unfold blockFinish blockTail; infer_instance)
  tidy := (Chain.lift (R := Tidy) .refl (fun h h' => h.trans h') (fun _ _ _ _ => inferInstance)
    (fun _ _ _ => by unfold invertedOut emitInverted; infer_instance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) tidy_guardOut h).trans (by rw [ht]; unfold blockFinish blockTail; infer_instance)
  flags := (Chain.lift (R := Flags) .refl (fun h h' => h.trans h') (fun _ _ _ _ => inferInstance)
    (fun _ _ _ => by unfold invertedOut emitInverted; infer_instance) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) flags_guardOut h).trans (by rw [ht]; unfold blockFinish blockTail; infer_instance)
  walk := (h.walk w).trans (by rw [ht]; unfold blockFinish blockTail; infer_instance)

#trjitt_verify_axioms leaves_behind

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
    {x s' : EmitState} {id : UInt32} {L M : List Nat} (hB : doorBound ir (drvInp plan) ≤ id.toNat)
    (hn : ∀ r, (hot ir (drvInp plan) (i + 1)).2 = some r → r.toNat ≠ id.toNat)
    (hid : id.toNat < x.targetOffs.size) (hsk : x.targets.skip = 0) (hw : CodeBufFixupsWf x.cb) (hL : id.toNat ∉ L) (hM : id.toNat ∉ M)
    (hl : Leaves L (x.markTargetHere id) s') (hg : Grew x.cb s'.cb) (hp : ¬ Pending s' id.toNat)
    (Al : Leaves M s' (hot ir (drvInp plan) (i + 1)).1) (At : Tidy s' (hot ir (drvInp plan) (i + 1)).1)
    (Aw : Walk (fixedIds ir (drvInp plan)) s' (hot ir (drvInp plan) (i + 1)).1) :
    id.toNat < (compileX64CodeBuf ir plan).2.size ∧ finalAt ir plan id.toNat = offAt ir plan x ∧
      finalAt ir plan id.toNat < (compileX64 ir plan).code.size := by
  have hBp : proBound ir (drvInp plan) ≤ id.toNat := by unfold doorBound at hB; omega
  have hBf : fixedIds ir (drvInp plan) ≤ id.toNat := by unfold proBound at hBp; omega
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
  have k2 := leaves_hot hs hi hSh.1 hsk1 id.toNat hBp z1 hn
  have z2 : id.toNat < s'.targetOffs.size := by have := hl.size; rw [mark_size] at this; omega
  have hpH : ¬ Pending (sHot ir (drvInp plan)) id.toNat := fun hq => by
    rcases t1.pend hSh.1 hsk' _ hq with hq | hq
    · exact hp hq
    · omega
  have z3 : id.toNat < (sHot ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le z2 t1.size
  obtain ⟨f1, f2⟩ := free_keep h hB z3 hpH
  have L1 := label_front h hw (hg.trans Aw.cb) (hot_to_fault ir plan (i := i + 1) hi).1 f1
    (by unfold fixedIds at hBf; omega) (dyn_not_tail hBf) (by rw [f2, k2, k1])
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
  refine label_lands' h hs hi (Nat.le_trans (hot_ok ir (drvInp plan) i).doorBase (Nat.le_trans hz hB)) (fun r e => ?_) hid hsk hw hL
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

#trjitt_verify_axioms guard_scratch
#trjitt_verify_axioms after_of_rest
#trjitt_verify_axioms label_lands

end Trjitt.Backend.X64BlockRun
