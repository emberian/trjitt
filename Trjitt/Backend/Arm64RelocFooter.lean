import Trjitt.Backend.Arm64RelocBlocks

/-!
# The footers of the ARM64 islands bind what the blocks owe

One `Run` for each kind of stub, and for an island: behind it, its blocks and every stub it queued are bound.
-/

namespace Trjitt.Backend.Arm64Driver
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64MemCall Trjitt.Backend.TargetCfgSim

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local irreducible] fid

section Phases
variable {ir : PackedIrProg} {plan : MachPlan} {C B : UInt32 → Prop} {Q : Fixup → Prop}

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

theorem run_ooc (t : ColdSt) (x : UInt32 × ColdOocBlockDesc) (hN : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ t.offs.size) (hx : x.1.toNat < t.offs.size) (hb : x.2.blockId.toNat < plan.blocks.size) :
    Run C (fun u => u = x.1) Q (cur t) (cur (oocNext ir plan isl t x)) := by
  have r : Run C (fun u => u = x.1) Q (cur t) (t.buf, t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) := Run.at hx
  have hz : (t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32).size = t.offs.size := set_size _ _ _
  have jump : ∀ (i k : UInt32), k.toNat < 29 → Run C (fun u => u = x.1) Q (cur t) (emitArm64CompactIdxJump t.buf i (fid plan k), t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) := fun i k hk => by
    haveI : Jmp (fun u => C u ∨ u = x.1) t.offs.size (fid plan k) := ⟨fid_lt hB hk (by omega)⟩
    exact r.emit (T := No) (N := t.offs.size) inferInstance (Nat.le_of_eq hz.symm) (fun _ _ _ h => h.elim)
  unfold oocNext
  dsimp only
  split
  · exact jump _ 17 (by decide)
  split
  · exact jump _ 19 (by decide)
  generalize (if X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat then t.pool.appendAt ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat else (t.pool, 0, false)) = q
  split
  · exact jump _ 21 (by decide)
  · haveI := coldEnv_ok (ir := ir) (C := fun u => C u ∨ u = x.1) hB (show plan.blocks.size + 29 ≤ t.offs.size by omega) (fun u h => .inl (hC u h)) isl
    haveI : Jmp (fun u => C u ∨ u = x.1) t.offs.size (fid plan 21) := ⟨fid_lt hB (by decide) (by omega)⟩
    haveI : Jmp (fun u => C u ∨ u = x.1) t.offs.size (pcToBlk ir plan x.2.endPc.toNat) := ⟨pcToBlk_lt ir plan hB _ (by omega)⟩
    haveI : Jmp (fun u => C u ∨ u = x.1) t.offs.size (lastAt plan x.2.blockId.toNat).toUInt32 := ⟨size_lt (by unfold lastAt; omega)⟩
    exact r.emit (T := No) (N := t.offs.size) (Em.trans (inferInstance : Em _ _ _ t.buf (emitRefundToBuf t.buf x.2.blockMaxCu.toNat)) (em_chainOoc ir (coldEnv ir plan isl) _ _ _ _ _ _ ⟨_, _, _, _⟩))
      (Nat.le_of_eq hz.symm) (fun _ _ _ h => h.elim)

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
  haveI := coldEnv_ok (ir := ir) (C := fun u => C u ∨ u = x.targetId) hB hN (fun u h => .inl (hC u h)) isl
  haveI : Jmp (fun u => C u ∨ u = x.targetId) t.offs.size (fid plan 23) := ⟨fid_lt hB (by decide) hN⟩
  haveI : Jmp (fun u => C u ∨ u = x.targetId) t.offs.size x.resumeTarget := ⟨hr⟩
  exact r.emit (T := No) (N := t.offs.size) (em_chainReplay ir (coldEnv ir plan isl) _ _ _ _ _ _ ⟨t.buf, t.pool, t.deopt, t.deoptN⟩) (Nat.le_of_eq hz.symm) (fun _ _ _ h => h.elim)

omit hC in
theorem run_memCall (t : ColdSt) (x : QueuedMemCall) (hN : plan.blocks.size + 29 ≤ t.offs.size) (hx : x.targetId.toNat < t.offs.size) :
    Run C (fun u => u = x.targetId) Q (cur t) (cur (memCallNext ir plan t x)) := by
  have r : Run C (fun u => u = x.targetId) Q (cur t) (t.buf, t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32) := Run.at hx
  haveI : Jmp (fun u => C u ∨ u = x.targetId) t.offs.size (pcToBlk ir plan x.key.callee.toNat) := ⟨pcToBlk_lt ir plan hB _ hN⟩
  refine r.emit (T := No) (N := t.offs.size) (b' := (memCallNext ir plan t x).buf) ?_ (by rw [set_size]; exact Nat.le_refl _) (fun _ _ _ h => h.elim)
  unfold memCallNext
  dsimp only
  infer_instance
end

/-! ## Islands -/

/-- **An island pays for itself.** Behind it, only `Fx` is owed, and its blocks are bound. -/
theorem run_island (hB : plan.blocks.size + 29 < 2 ^ 32) (t : ColdSt) (isl : Arm64Island) (h1 : isl.startBlk ≤ isl.endBlk) (h2 : isl.endBlk ≤ plan.blocks.size) (hN : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ t.offs.size)
    (hQ : ∀ i, isl.startBlk ≤ i → i < isl.endBlk → ∀ f : Fixup, (inIsland (ir := ir) (plan := plan) t isl i).buf.bytes.size ≤ f.1.toNat →
      f.1.toNat + 4 ≤ (inIsland (ir := ir) (plan := plan) t isl (i + 1)).buf.bytes.size →
      nearIn ir plan isl.islandId f.2.1 = true → (slotEnv ir plan isl.islandId i (baseEnv ir plan).sharedTraps).bitNear f.2.1 = true → Q f) :
    Run (Fx plan) (fun v => isl.startBlk ≤ v.toNat ∧ v.toNat < isl.endBlk) Q (cur t) (cur (islandNext ir plan t isl)) := by
  let h := hot ir plan isl t.buf t.offs
  let C : UInt32 → Prop := Owed plan h.faults h.misses h.deopts h.memCalls h.ooc
  have hC : ∀ u, Fx plan u → C u := fun _ h => .inl h
  obtain ⟨a1, a2, a3, -, -, a6⟩ := run_hot (ir := ir) (Q := Q) hB hC isl.islandId isl.endBlk (isl.endBlk - isl.startBlk) isl.startBlk ⟨t.buf, t.offs, #[], #[], #[], #[], #[], false, false⟩ (by omega) hN
    ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩ (fun _ h => (List.not_mem_nil h).elim)
    (fun k hk f p1 p2 => hQ (isl.startBlk + k) (by omega) (by omega) f (by unfold inIsland; rw [Nat.add_sub_cancel_left]; exact p1)
      (by unfold inIsland; rw [show isl.startBlk + k + 1 - isl.startBlk = k + 1 by omega]; exact p2))
  have r0 : Run C (fun v => isl.startBlk ≤ v.toNat ∧ v.toNat < isl.endBlk) Q (cur t) (cur (footer ir plan t isl)) :=
    (a6 ⟨fun x hx => .inr (.inl ⟨x, hx, rfl⟩), fun x hx => .inr (.inr (.inl ⟨x, hx, rfl⟩)), fun x hx => .inr (.inr (.inr (.inl ⟨x, hx, rfl⟩))),
        fun x hx => .inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩))))⟩
      (fun x hx => .inr (.inr (.inr (.inr (.inr ⟨x, hx, rfl⟩)))))).weak (fun v h => by omega) (fun _ h => h)
  have hN' : plan.blocks.size + 29 ≤ h.offs.size := Nat.le_trans (by omega : plan.blocks.size + 29 ≤ t.offs.size) a1
  have a2 : QOk h.faults h.misses h.deopts h.memCalls h.offs.size := a2
  have a3 : ∀ x ∈ h.ooc.toList, x.1.toNat < h.offs.size ∧ x.2.blockId.toNat < plan.blocks.size := a3
  have hN2 : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ h.offs.size := Nat.le_trans hN a1
  have r1 : Run C (fun u => ∃ x ∈ h.faults.toList, u = x.targetId) Q (cur (footer ir plan t isl)) (cur (behindFaults ir plan t isl)) := run_fold (id := (·.targetId)) h.offs.size h.faults.toList
    (fun s x hx hs => run_fault hB hC isl.islandId s x (by omega) (Nat.lt_of_lt_of_le (a2.faults x hx) hs)) (footer ir plan t isl) (Nat.le_refl _)
  have z1 : h.offs.size ≤ (behindFaults ir plan t isl).offs.size := r1.tab
  have r2 : Run C (fun u => ∃ x ∈ h.ooc.toList, u = x.1) Q (cur (behindFaults ir plan t isl)) (cur (behindOoc ir plan t isl)) := run_fold (id := (·.1)) h.offs.size h.ooc.toList
    (fun s x hx hs => run_ooc hB hC isl.islandId s x (by omega) (Nat.lt_of_lt_of_le (a3 x hx).1 hs) (a3 x hx).2) (behindFaults ir plan t isl) z1
  have z2 : h.offs.size ≤ (behindOoc ir plan t isl).offs.size := Nat.le_trans z1 r2.tab
  have r3 : Run C (fun u => ∃ x ∈ h.misses.toList, u = x.targetId) Q (cur (behindOoc ir plan t isl)) (cur (behindMisses ir plan t isl)) := run_fold (id := (·.targetId)) h.offs.size h.misses.toList
    (fun s x hx hs => by
      obtain ⟨b1, b2, y, b3, b4⟩ := a2.misses x hx
      exact run_miss hB s x (by omega) (by omega) (by omega) (by rw [← b4]; exact ⟨Nat.lt_of_lt_of_le (a2.deopts y b3).1 hs, .inr (.inr (.inr (.inl ⟨y, b3, rfl⟩)))⟩)) (behindOoc ir plan t isl) z2
  have z3 : h.offs.size ≤ (behindMisses ir plan t isl).offs.size := Nat.le_trans z2 r3.tab
  have r4 : Run C (fun u => ∃ x ∈ h.deopts.toList, u = x.targetId) Q (cur (behindMisses ir plan t isl)) (cur (behindDeopts ir plan t isl)) :=
    run_fold (id := (·.targetId)) h.offs.size h.deopts.toList
      (fun s x hx hs => run_deopt hB hC isl.islandId s x (by omega) (Nat.lt_of_lt_of_le (a2.deopts x hx).1 hs) (Nat.lt_of_lt_of_le (a2.deopts x hx).2 hs)) (behindMisses ir plan t isl) z3
  have z4 : h.offs.size ≤ (behindDeopts ir plan t isl).offs.size := Nat.le_trans z3 r4.tab
  have r5 : Run C (fun u => ∃ x ∈ h.memCalls.toList, u = x.targetId) Q (cur (behindDeopts ir plan t isl)) (cur (islandNext ir plan t isl)) := by
    rw [islandNext_eq]
    exact run_fold (id := (·.targetId)) h.offs.size h.memCalls.toList
      (fun s x hx hs => run_memCall hB s x (by omega) (Nat.lt_of_lt_of_le (a2.memCalls x hx) hs)) (behindDeopts ir plan t isl) z4
  refine (((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).mono (fun v h => .inr (.inr (.inr (.inr (.inr h))))) (fun u _ hu => ?_) (fun _ _ _ h => h)
  rcases hu with hu | hu | hu | hu | hu | hu
  · exact .inl hu
  · exact .inr (.inr (.inr (.inr (.inr (.inl hu)))))
  · exact .inr (.inr (.inr (.inl hu)))
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inl hu)
  · exact .inr (.inr (.inr (.inr (.inl hu))))

end Phases

#trjitt_verify_axioms run_ooc
#trjitt_verify_axioms run_deopt
#trjitt_verify_axioms run_island

end Trjitt.Backend.Arm64Driver
