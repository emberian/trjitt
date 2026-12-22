import Trjitt.Backend.Arm64RelocBlocks

/-!
# The footers of the ARM64 islands bind what the blocks owe

One `Run` for each kind of stub, and for an island: behind it, its blocks and every stub it queued are bound.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local irreducible] fid

section Phases
variable {ir : PackedIrProg} {plan : MachPlan} {C B : UInt32 → Prop} {Q : Fixup → Prop}

/-! ## Environments of the footer -/

theorem coldEnv_ok (hB : plan.blocks.size + 29 < 2 ^ 32) {N : Nat} (hN : plan.blocks.size + 29 ≤ N) (hC : ∀ t, Fx plan t → C t) (isl : UInt32) : EnvOk C N (coldEnv ir plan isl) := by
  refine env_ok hB hN hC rfl rfl ⟨isl, rfl⟩ (fun _ x hx => ?_)
  have hx : x ∈ [fid plan 2, fid plan 2, fid plan 3, fid plan 3, fid plan 4, fid plan 5, fid plan 7] := hx
  have hx : x ∈ ([2, 2, 3, 3, 4, 5, 7] : List UInt32).map (fid plan) := hx
  exact ⟨fids_lt hB hN _ (by decide) x hx, hC _ (fids_fx _ (by decide) x hx)⟩

instance (isl : UInt32) : BitOk No (coldEnv ir plan isl) := ⟨fun _ h => (Bool.false_ne_true h).elim⟩
instance (isl : UInt32) (sp : Nat) (ts : Array TrapTargets) : BitOk No ((coldEnv ir plan isl).withTraps sp ts) := ⟨fun _ h => (Bool.false_ne_true h).elim⟩

theorem getD_append {α : Type} {P : α → Prop} {ts : Array α} {t s : α} {k : Nat} (h : ∀ i, P (ts.getD i s)) (ht : P t) (hs : P s) (i : Nat) :
    P (((ts.push t).append (Array.replicate k s)).getD i s) := by
  rw [Array.getD_eq_getD_getElem?]
  cases hg : ((ts.push t).append (Array.replicate k s))[i]? with
  | none => exact hs
  | some y =>
    show P y
    rcases Array.mem_append.mp (Array.mem_of_getElem? hg) with hm | hm
    · rcases Array.mem_push.mp hm with hm | hm
      · obtain ⟨j, hj, e2⟩ := Array.getElem_of_mem hm
        have := h j
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj] at this
        rw [← e2]; exact this
      · rw [hm]; exact ht
    · rw [(Array.mem_replicate.mp hm).2]; exact hs

theorem coldFaults_traps {P : UInt32 → Prop} (e : EmitEnv) (hs : Traps P e.sharedTraps) (stop ch : Nat) : ∀ (fuel pc used : Nat) (ts : Array TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub),
    (∀ i, Traps P (ts.getD i e.sharedTraps)) → (∀ x ∈ (allocColdFaults.go ir e stop ch pc used fuel ts o q).2.2.toList, P x.targetId) →
    ∀ i, Traps P ((allocColdFaults.go ir e stop ch pc used fuel ts o q).1.getD i e.sharedTraps) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ h _ => h
  | succ n ih =>
    intro pc used ts o q h hq
    unfold allocColdFaults.go at hq ⊢
    split
    · exact h
    · rename_i hc
      rw [ite_eq_right hc] at hq
      dsimp only at hq ⊢
      refine ih _ _ _ _ _ (fun i => ?_) hq
      obtain ⟨_, new, e1, _⟩ := coldFaults_extends ir e stop ch n _ _ _ _ _
      have t1 := allocFaults_traps (P := P) (slotFaults e.isInvalidCallImm true (ir.getSlot pc)) pc _ e.sharedTraps o q hs (fun x hx => hq x (by rw [e1]; exact List.mem_append_left _ hx))
      exact getD_append h t1 hs i

theorem Run.allocCold {x : Cur} {b : CodeBuf} (e : EmitEnv) (stop ch : Nat) : ∀ (fuel pc used : Nat) (ts : Array TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub),
    Run C B Q x (b, o) → Run C B Q x (b, (allocColdFaults.go ir e stop ch pc used fuel ts o q).2.1) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ h => h
  | succ n ih =>
    intro pc used ts o q h
    unfold allocColdFaults.go
    split
    · exact h
    · exact ih _ _ _ _ _ (Run.alloc h)

/-! ## Stubs -/

theorem run_fold {α : Type} {g : ColdSt → α → ColdSt} {id : α → UInt32} (M : Nat) : ∀ (l : List α),
    (∀ s, ∀ x ∈ l, M ≤ s.offs.size → Run C (fun u => u = id x) Q (cur s) (cur (g s x))) →
    ∀ s : ColdSt, M ≤ s.offs.size → Run C (fun u => ∃ x ∈ l, u = id x) Q (cur s) (cur (l.foldl g s)) := by
  intro l
  induction l with
  | nil => exact fun _ s _ => (Run.refl _).weak (fun _ ⟨_, h, _⟩ => (List.not_mem_nil h).elim) (fun _ h => h)
  | cons x l ih =>
    intro hg s hs
    have r := hg s x (List.mem_cons_self ..) hs
    refine (r.trans (ih (fun s y hy => hg s y (List.mem_cons_of_mem _ hy)) _ (Nat.le_trans hs r.tab))).weak (fun u ⟨y, hy, e⟩ => ?_) (fun _ h => h)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inr e
    · exact .inl ⟨y, hy, e⟩

/-- Binding an id from an unowed start. -/
theorem Run.at {b : CodeBuf} {o : Array UInt32} {t : UInt32} (h : t.toNat < o.size) : Run C (fun u => u = t) Q (b, o) (b, o.set! t.toNat b.bytes.size.toUInt32) :=
  (Run.bind t ((Run.refl (b, o)).weak (fun _ h => h.1) (fun _ h => h)) h).weak (fun _ h => .inr h) (fun _ h => h) (B := fun u => No u ∨ u = t)

section
variable (hB : plan.blocks.size + 29 < 2 ^ 32) (hC : ∀ t, Fx plan t → C t) (isl : UInt32)
include hB hC

theorem run_fault (t : ColdSt) (x : QueuedFaultStub) (hN : plan.blocks.size + 29 ≤ t.offs.size) (hx : x.targetId.toNat < t.offs.size) :
    Run C (fun u => u = x.targetId) Q (cur t) (cur (faultStep ir plan isl t x)) := by
  have r : Run C (fun u => u = x.targetId) Q (cur t) (t.buf, t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32) := Run.at hx
  haveI := coldEnv_ok (ir := ir) (C := fun u => C u ∨ u = x.targetId) hB hN (fun u h => .inl (hC u h)) isl
  haveI : Jmp (fun u => C u ∨ u = x.targetId) t.offs.size (fid plan 17) := ⟨fid_lt hB (by decide) hN⟩
  unfold faultStep faultNext
  split
  · exact r.emit (T := No) (N := t.offs.size) (b' := emitArm64CompactIdxJump t.buf t.count (fid plan 17)) inferInstance (by rw [set_size]; exact Nat.le_refl _) (fun _ _ _ h => h.elim)
  · exact r.emit (T := No) (N := t.offs.size) (b' := emitFaultStubToBuf t.buf (coldEnv ir plan isl) x.haltPc x.cuRefund x.exitCode x.faultKind x.faultLen) inferInstance
      (by rw [set_size]; exact Nat.le_refl _) (fun _ _ _ h => h.elim)

/-- A native replay with fault stubs of its own. -/
theorem run_native {x : Cur} {t : ColdSt} {o : Array UInt32} (r : Run C B Q x (t.buf, o)) (hN : plan.blocks.size + 29 ≤ o.size) (sp ep ch : Nat) {b : CodeBuf} {pool : ColdOp.ColdPool}
    (hb : ∀ (C' : UInt32 → Prop) (N : Nat), o.size ≤ N → EnvOk C' N ((coldEnv ir plan isl).withTraps sp (allocColdFaults ir (coldEnv ir plan isl) sp ep ch o).1) → Em C' No N t.buf b) :
    let c := allocColdFaults ir (coldEnv ir plan isl) sp ep ch o
    let f := emitFaultStubs (coldEnv ir plan isl) (fid plan 17) c.2.2 b c.2.1 t.table t.count
    Run C B Q x (cur { t with offs := f.2.1, pool := pool, buf := f.1, table := f.2.2.1, count := f.2.2.2 }) := by
  intro c f
  let C' : UInt32 → Prop := fun u => C u ∨ ∃ y ∈ c.2.2.toList, u = y.targetId
  have hz : o.size ≤ c.2.1.size := ((coldFaults_extends ir (coldEnv ir plan isl) ep ch _ _ _ _ _ _).1 0).size
  have hlt : ∀ y ∈ c.2.2.toList, y.targetId.toNat < c.2.1.size := by
    obtain ⟨_, new, e1, e2⟩ := coldFaults_extends ir (coldEnv ir plan isl) ep ch (ep - sp) sp 0 #[] o #[]
    intro y hy
    have e1 : c.2.2.toList = [] ++ new := e1
    rw [e1] at hy
    obtain ⟨k, _, h2, h3⟩ := e2 y hy
    rw [h3]; exact size_lt h2
  have r1 : Run C' B Q x (t.buf, c.2.1) := (Run.allocCold (ir := ir) (coldEnv ir plan isl) ep ch (ep - sp) sp 0 #[] o #[] r).weak (fun _ h => h) (fun _ h => .inl h)
  have tr : ∀ i, Traps (fun u => u.toNat < c.2.1.size ∧ (C' u ∨ B u)) (c.1.getD i (coldEnv ir plan isl).sharedTraps) := by
    have hs := (shared_traps hB (N := c.2.1.size) (by omega) (e := coldEnv ir plan isl) rfl).mono (P' := fun u => u.toNat < c.2.1.size ∧ (C' u ∨ B u)) (fun u h => ⟨h.1, .inl (.inl (hC u h.2))⟩)
    exact coldFaults_traps (coldEnv ir plan isl) hs ep ch (ep - sp) sp 0 #[] o #[] (fun i => by
      rw [Array.getD_eq_getD_getElem?]; exact hs) (fun y hy => ⟨hlt y hy, .inl (.inr ⟨y, hy, rfl⟩)⟩)
  have r2 : Run C' B Q x (b, c.2.1) := r1.emit (T := No) (hb _ _ hz (env_ok hB (by omega) (fun u h => .inl (.inl (hC u h))) rfl rfl ⟨isl, rfl⟩ (fun pc => tr (pc - sp)))) (Nat.le_refl _) (fun _ _ _ h => h.elim)
  let s1 : ColdSt := { t with offs := c.2.1, buf := b, pool := pool }
  have r3 := run_fold (C := C') (Q := Q) (id := (·.targetId)) c.2.1.size c.2.2.toList (fun s y hy hs => run_fault (ir := ir) hB (fun u h => .inl (hC u h)) isl s y (by omega) (Nat.lt_of_lt_of_le (hlt y hy) hs))
    s1 (Nat.le_refl _)
  have es := faultStep_fold ir plan isl c.2.2.toList s1
  rw [es, ← faultStubs_eq] at r3
  refine (Run.trans r2 r3).mono (fun _ h => .inr h) (fun u _ h => ?_) (fun _ _ _ h => h)
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl h)

theorem run_ooc (t : ColdSt) (x : UInt32 × ColdOocBlockDesc) (hN : plan.blocks.size + 29 ≤ t.offs.size) (hx : x.1.toNat < t.offs.size) :
    Run C (fun u => u = x.1) Q (cur t) (cur (oocNext ir plan isl t x)) := by
  have r : Run C (fun u => u = x.1) Q (cur t) (t.buf, t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) := Run.at hx
  have hz : (t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32).size = t.offs.size := set_size _ _ _
  have jump : ∀ (i k : UInt32), k.toNat < 29 → Run C (fun u => u = x.1) Q (cur t) (emitArm64CompactIdxJump t.buf i (fid plan k), t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) := fun i k hk => by
    haveI : Jmp (fun u => C u ∨ u = x.1) t.offs.size (fid plan k) := ⟨fid_lt hB hk hN⟩
    exact r.emit (T := No) (N := t.offs.size) inferInstance (Nat.le_of_eq hz.symm) (fun _ _ _ h => h.elim)
  unfold oocNext
  dsimp only
  split
  · exact jump _ _ (by decide)
  split
  · exact jump _ _ (by decide)
  split
  · exact jump _ _ (by decide)
  · exact run_native hB hC isl r (by omega) _ _ _ (fun C' N _ e => em_ooc _ _ _ _)

omit hC in
theorem run_miss (t : ColdSt) (x : QueuedWinMiss) (hN : plan.blocks.size + 29 ≤ t.offs.size) (hx : x.targetId.toNat < t.offs.size) (hr : x.resumeAfterGuard.toNat < t.offs.size)
    (hd : x.deoptTarget.toNat < t.offs.size ∧ C x.deoptTarget) : Run C (fun u => u = x.targetId) Q (cur t) (cur (missNext plan t x)) := by
  have r : Run C (fun u => u = x.targetId) Q (cur t) (t.buf, t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32) := Run.at hx
  haveI j : ∀ b : Bool, Jmp (fun u => C u ∨ u = x.targetId) t.offs.size (if b then fid plan 16 else fid plan 15) := fun b => by
    cases b
    · exact ⟨fid_lt hB (by decide) hN⟩
    · exact ⟨fid_lt hB (by decide) hN⟩
  haveI : Jmp (fun u => C u ∨ u = x.targetId) t.offs.size x.resumeAfterGuard := ⟨hr⟩
  haveI : Cnd (fun u => C u ∨ u = x.targetId) t.offs.size x.deoptTarget := { lt := hd.1, ok := .inl hd.2 }
  refine r.emit (T := No) (N := t.offs.size) (b' := (missNext plan t x).buf) ?_ (by rw [set_size]; exact Nat.le_refl _) (fun _ _ _ h => h.elim)
  unfold missNext
  dsimp only
  infer_instance

theorem run_deopt (t : ColdSt) (x : QueuedDeoptSlice) (hN : plan.blocks.size + 29 ≤ t.offs.size) (hx : x.targetId.toNat < t.offs.size) (hr : x.resumeTarget.toNat < t.offs.size) :
    Run C (fun u => u = x.targetId) Q (cur t) (cur (deoptNext ir plan isl t x)) := by
  have r : Run C (fun u => u = x.targetId) Q (cur t) (t.buf, t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32) := Run.at hx
  have hz : (t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32).size = t.offs.size := set_size _ _ _
  unfold deoptNext
  dsimp only
  split
  · haveI := coldEnv_ok (ir := ir) (C := fun u => C u ∨ u = x.targetId) hB hN (fun u h => .inl (hC u h)) isl
    haveI : Jmp (fun u => C u ∨ u = x.targetId) t.offs.size (fid plan 23) := ⟨fid_lt hB (by decide) hN⟩
    haveI : Jmp (fun u => C u ∨ u = x.targetId) t.offs.size x.resumeTarget := ⟨hr⟩
    exact r.emit (T := No) (N := t.offs.size) inferInstance (Nat.le_of_eq hz.symm) (fun _ _ _ h => h.elim)
  · refine run_native hB hC isl r (by omega) _ _ _ (b := emitColdDeoptSliceToBuf t.buf ir _ x.slice x.resumeTarget) (fun C' N hN' e => ?_)
    haveI : Jmp C' N x.resumeTarget := ⟨by omega⟩
    exact em_deoptGo _ _ _ _ _ _ _
end

/-! ## Islands -/

/-- **An island pays for itself.** Behind it, only `Fx` is owed, and its blocks are bound. -/
theorem run_island (hB : plan.blocks.size + 29 < 2 ^ 32) (t : ColdSt) (isl : Arm64Island) (h1 : isl.startBlk ≤ isl.endBlk) (h2 : isl.endBlk ≤ plan.blocks.size) (hN : plan.blocks.size + 29 ≤ t.offs.size)
    (hQ : ∀ i, isl.startBlk ≤ i → i < isl.endBlk → ∀ f : Fixup, (inIsland (ir := ir) (plan := plan) t isl i).buf.bytes.size ≤ f.1.toNat →
      f.1.toNat + 4 ≤ (inIsland (ir := ir) (plan := plan) t isl (i + 1)).buf.bytes.size →
      nearIn ir plan isl.islandId f.2.1 = true → (slotEnv ir plan isl.islandId i (baseEnv ir plan).sharedTraps).bitNear f.2.1 = true → Q f) :
    Run (Fx plan) (fun v => isl.startBlk ≤ v.toNat ∧ v.toNat < isl.endBlk) Q (cur t) (cur (islandNext ir plan t isl)) := by
  let h := hot ir plan isl t.buf t.offs
  let C : UInt32 → Prop := Owed plan h.faults h.misses h.deopts h.ooc
  have hC : ∀ u, Fx plan u → C u := fun _ h => .inl h
  obtain ⟨a1, a2, a3, -, -, a6⟩ := run_hot (ir := ir) (Q := Q) hB hC isl.islandId isl.endBlk (isl.endBlk - isl.startBlk) isl.startBlk ⟨t.buf, t.offs, #[], #[], #[], #[], false, false⟩ (by omega) hN
    ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩ (fun _ h => (List.not_mem_nil h).elim)
    (fun k hk f p1 p2 => hQ (isl.startBlk + k) (by omega) (by omega) f (by unfold inIsland; rw [Nat.add_sub_cancel_left]; exact p1)
      (by unfold inIsland; rw [show isl.startBlk + k + 1 - isl.startBlk = k + 1 by omega]; exact p2))
  have r0 : Run C (fun v => isl.startBlk ≤ v.toNat ∧ v.toNat < isl.endBlk) Q (cur t) (cur (footer ir plan t isl)) :=
    (a6 ⟨fun x hx => .inr (.inl ⟨x, hx, rfl⟩), fun x hx => .inr (.inr (.inl ⟨x, hx, rfl⟩)), fun x hx => .inr (.inr (.inr (.inl ⟨x, hx, rfl⟩)))⟩
      (fun x hx => .inr (.inr (.inr (.inr ⟨x, hx, rfl⟩))))).weak (fun v h => by omega) (fun _ h => h)
  have hN' : plan.blocks.size + 29 ≤ h.offs.size := Nat.le_trans hN a1
  have a2 : QOk h.faults h.misses h.deopts h.offs.size := a2
  have a3 : ∀ x ∈ h.ooc.toList, x.1.toNat < h.offs.size := a3
  have r1 : Run C (fun u => ∃ x ∈ h.faults.toList, u = x.targetId) Q (cur (footer ir plan t isl)) (cur (behindFaults ir plan t isl)) := run_fold (id := (·.targetId)) h.offs.size h.faults.toList
    (fun s x hx hs => run_fault hB hC isl.islandId s x (by omega) (Nat.lt_of_lt_of_le (a2.faults x hx) hs)) (footer ir plan t isl) (Nat.le_refl _)
  have z1 : h.offs.size ≤ (behindFaults ir plan t isl).offs.size := r1.tab
  have r2 : Run C (fun u => ∃ x ∈ h.ooc.toList, u = x.1) Q (cur (behindFaults ir plan t isl)) (cur (behindOoc ir plan t isl)) := run_fold (id := (·.1)) h.offs.size h.ooc.toList
    (fun s x hx hs => run_ooc hB hC isl.islandId s x (by omega) (Nat.lt_of_lt_of_le (a3 x hx) hs)) (behindFaults ir plan t isl) z1
  have z2 : h.offs.size ≤ (behindOoc ir plan t isl).offs.size := Nat.le_trans z1 r2.tab
  have r3 : Run C (fun u => ∃ x ∈ h.misses.toList, u = x.targetId) Q (cur (behindOoc ir plan t isl)) (cur (behindMisses ir plan t isl)) := run_fold (id := (·.targetId)) h.offs.size h.misses.toList
    (fun s x hx hs => by
      obtain ⟨b1, b2, y, b3, b4⟩ := a2.misses x hx
      exact run_miss hB s x (by omega) (by omega) (by omega) (by rw [← b4]; exact ⟨Nat.lt_of_lt_of_le (a2.deopts y b3).1 hs, .inr (.inr (.inr (.inl ⟨y, b3, rfl⟩)))⟩)) (behindOoc ir plan t isl) z2
  have z3 : h.offs.size ≤ (behindMisses ir plan t isl).offs.size := Nat.le_trans z2 r3.tab
  have r4 : Run C (fun u => ∃ x ∈ h.deopts.toList, u = x.targetId) Q (cur (behindMisses ir plan t isl)) (cur (islandNext ir plan t isl)) := by
    rw [islandNext_eq]
    exact run_fold (id := (·.targetId)) h.offs.size h.deopts.toList
      (fun s x hx hs => run_deopt hB hC isl.islandId s x (by omega) (Nat.lt_of_lt_of_le (a2.deopts x hx).1 hs) (Nat.lt_of_lt_of_le (a2.deopts x hx).2 hs)) (behindMisses ir plan t isl) z3
  refine ((((r0.trans r1).trans r2).trans r3).trans r4).mono (fun v h => .inr (.inr (.inr (.inr h)))) (fun u _ hu => ?_) (fun _ _ _ h => h)
  rcases hu with hu | hu | hu | hu | hu
  · exact .inl hu
  · exact .inr (.inr (.inr (.inr (.inl hu))))
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inl hu)
  · exact .inr (.inr (.inr (.inl hu)))

end Phases

#trjitt_verify_axioms run_ooc
#trjitt_verify_axioms run_deopt
#trjitt_verify_axioms run_island

end Trjitt.Backend.Arm64Driver
