import Trjitt.Backend.Arm64DriverLayout

/-!
# Where the ARM64 driver puts its shared code

`Placed k f` says that what `f` emits is in the final buffer where the `k`-th fixed id is bound. It holds for
the epilogue entries and the common epilogue, the lookup helpers, the syscall and return helpers when the
program needs them, and the fault and pure out-of-compute tables behind their dispatchers. The prologue is at
offset 0.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xCtx xCu)

variable {ir : PackedIrProg} {plan : MachPlan}

/-- What `f` emits is in the final buffer where the `k`-th fixed id is bound. -/
def Placed (ir : PackedIrProg) (plan : MachPlan) (k : UInt32) (f : CodeBuf → CodeBuf) : Prop :=
  ∃ b, CodeBufFixupsWf b ∧ b.bytes.size % 4 = 0 ∧ (fin ir plan).2[(fid plan k).toNat]! = b.bytes.size.toUInt32 ∧
    CodeBufExtends (f b) (fin ir plan).1

/-- A state of the tail. -/
structure InTail (p : Cur) : Prop where
  wf : CodeBufFixupsWf p.1
  al : p.1.bytes.size % 4 = 0
  sz : plan.blocks.size + 29 ≤ p.2.size

theorem InTail.next {p q : Cur} (h : InTail (plan := plan) p) (k : Keeps (2 ^ 32) p q) (hq : q.1.bytes.size < 2 ^ 32) : InTail (plan := plan) q :=
  ⟨k.buf.wf hq h.wf, k.buf.al h.al, Nat.le_trans h.sz k.offs.size⟩

section
variable (F : Fits ir plan)
include F

/-- Other fixed ids. -/
theorem Fits.free (k : UInt32) (S : List UInt32) (h : (k.toNat < 29 && S.all fun j => decide (j.toNat < 29) && decide (j ≠ k)) = true) :
    Free plan (fid plan k).toNat S := by
  intro j hj e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := List.all_eq_true.mp h.2 j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have := F.blocks
  rw [fid_toNat plan (by omega), fid_toNat plan (by omega)] at e
  exact h2.2 (UInt32.toNat_inj.mp (by omega))

theorem Fits.put {k : UInt32} (hk : k.toNat < 29) {f : CodeBuf → CodeBuf} {p : Cur} (h : InTail (plan := plan) p)
    (e : Ends (fid plan k).toNat (put (fid plan k) f p) (fin ir plan)) : Placed ir plan k f := by
  have hB := F.blocks
  have hid : (fid plan k).toNat < p.2.size := by rw [fid_toNat plan (by omega)]; have := h.sz; omega
  refine ⟨p.1, h.wf, h.al, (e.offs.keep F.ids ?_).trans (set_get _ hid), e.ext F.code⟩
  show _ < (Array.set! _ _ _).size
  rw [set_size]; exact hid

end

/-! ## The states of the tail -/

section
variable (ir plan)
abbrev tEp : Cur := epilogues ir plan (cur (cold ir plan))
abbrev tLoad : Cur := loadHelper plan (tEp ir plan)
abbrev tStore : Cur := storeHelper plan (tLoad ir plan)
abbrev tSys : Cur := syscallHelper plan (tStore ir plan)
abbrev tRet : Cur := returnHelper plan (tSys ir plan)
abbrev tWinLoad : Cur := winLoadHelper plan (cold ir plan).ld (tRet ir plan)
abbrev tWinStore : Cur := winStoreHelper plan (cold ir plan).wr (tWinLoad ir plan)
abbrev tFault : Cur := faultTable plan (cold ir plan).count (cold ir plan).table (tWinStore ir plan)
abbrev tPure : Cur := pureTable plan (cold ir plan).pureN (cold ir plan).pure (tFault ir plan)
abbrev tStep : Cur := stepTable plan (cold ir plan).stepN (cold ir plan).step (tPure ir plan)
abbrev tReplay : Cur := deoptTable plan (cold ir plan).deoptN (cold ir plan).deopt (tStep ir plan)
end

section
variable (F : Fits ir plan) {X : Nat}
include F

theorem Fits.fromReplay (h : Free plan X [25, 26, 27, 12, 28, 13]) : Ends X (tReplay ir plan) (fin ir plan) :=
  (ends_stepper ir plan (fun k hk => h k (List.mem_append_left [27, 12, 28, 13] hk)) _ _ _).trans
    (keeps_callxTail ir plan (fun k hk => h k (List.mem_append_right [25, 26] hk)) _ _ _).ends

theorem Fits.fromStep (h : Free plan X [23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tStep ir plan) (fin ir plan) :=
  (keeps_deoptTable plan (fun k hk => h k (List.mem_append_left [25, 26, 27, 12, 28, 13] hk)) _ _ F.coldGood.replay _).ends.trans
    (F.fromReplay (fun k hk => h k (List.mem_append_right [23, 24] hk)))

theorem Fits.fromPure (h : Free plan X [21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tPure ir plan) (fin ir plan) :=
  (keeps_stepTable plan (fun k hk => h k (List.mem_append_left [23, 24, 25, 26, 27, 12, 28, 13] hk)) _ _ F.coldGood.step _).ends.trans
    (F.fromStep (fun k hk => h k (List.mem_append_right [21, 22] hk)))

theorem Fits.fromFault (h : Free plan X [19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tFault ir plan) (fin ir plan) :=
  (keeps_pureTable plan (fun k hk => h k (List.mem_append_left [21, 22, 23, 24, 25, 26, 27, 12, 28, 13] hk)) _ _ (by rw [F.coldGood.pure]; omega) _).ends.trans
    (F.fromPure (fun k hk => h k (List.mem_append_right [19, 20] hk)))

theorem Fits.fromWinStore (h : Free plan X [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tWinStore ir plan) (fin ir plan) :=
  (keeps_faultTable plan (fun k hk => h k (List.mem_append_left [19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13] hk)) _ _ (by rw [F.coldGood.table]; omega) _).ends.trans
    (F.fromFault (fun k hk => h k (List.mem_append_right [17, 18] hk)))

theorem Fits.fromWinLoad (h : Free plan X [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tWinLoad ir plan) (fin ir plan) :=
  (keeps_winStore plan (h _ (List.mem_cons_self ..)) _ _).ends.trans (F.fromWinStore (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem Fits.fromRet (h : Free plan X [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tRet ir plan) (fin ir plan) :=
  (keeps_winLoad plan (h _ (List.mem_cons_self ..)) _ _).ends.trans (F.fromWinLoad (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem Fits.fromSys (h : Free plan X [11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tSys ir plan) (fin ir plan) :=
  (keeps_return plan (h _ (List.mem_cons_self ..)) _).ends.trans (F.fromRet (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem Fits.fromStore (h : Free plan X [10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tStore ir plan) (fin ir plan) :=
  (keeps_syscall plan (h _ (List.mem_cons_self ..)) _).ends.trans (F.fromSys (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem Fits.fromLoad (h : Free plan X [9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tLoad ir plan) (fin ir plan) :=
  (keeps_store plan (h _ (List.mem_cons_self ..)) _).ends.trans (F.fromStore (fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem Fits.fromEp (h : Free plan X [8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 12, 28, 13]) : Ends X (tEp ir plan) (fin ir plan) :=
  (keeps_load plan (h _ (List.mem_cons_self ..)) _).ends.trans (F.fromLoad (fun k hk => h k (List.mem_cons_of_mem _ hk)))

omit F in
theorem free_big (S : List UInt32) : Free plan (2 ^ 32) S := fun k _ h => by have := (fid plan k).toNat_lt; omega

theorem Fits.tail0 : InTail (plan := plan) (cur (cold ir plan)) := by
  refine ⟨F.coldGood.wf, F.coldGood.al, ?_⟩
  have h := (cold_goes ir plan (by have := F.base; omega)).keeps.offs.size
  rw [show (cur (start ir plan)).2.size = plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size from Array.size_replicate] at h
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) h

theorem Fits.tailEp : InTail (plan := plan) (tEp ir plan) :=
  F.tail0.next (keeps_epilogues ir plan (free_big _) _) (Nat.lt_of_le_of_lt (F.fromEp (free_big _)).le F.code)
theorem Fits.tailLoad : InTail (plan := plan) (tLoad ir plan) :=
  F.tailEp.next (keeps_load plan (free_big [8] _ (List.mem_singleton.mpr rfl)) _) (Nat.lt_of_le_of_lt (F.fromLoad (free_big _)).le F.code)
theorem Fits.tailStore : InTail (plan := plan) (tStore ir plan) :=
  F.tailLoad.next (keeps_store plan (free_big [9] _ (List.mem_singleton.mpr rfl)) _) (Nat.lt_of_le_of_lt (F.fromStore (free_big _)).le F.code)
theorem Fits.tailSys : InTail (plan := plan) (tSys ir plan) :=
  F.tailStore.next (keeps_syscall plan (free_big [10] _ (List.mem_singleton.mpr rfl)) _) (Nat.lt_of_le_of_lt (F.fromSys (free_big _)).le F.code)
theorem Fits.tailRet : InTail (plan := plan) (tRet ir plan) :=
  F.tailSys.next (keeps_return plan (free_big [11] _ (List.mem_singleton.mpr rfl)) _) (Nat.lt_of_le_of_lt (F.fromRet (free_big _)).le F.code)
theorem Fits.tailWinLoad : InTail (plan := plan) (tWinLoad ir plan) :=
  F.tailRet.next (keeps_winLoad plan (free_big [15] _ (List.mem_singleton.mpr rfl)) _ _) (Nat.lt_of_le_of_lt (F.fromWinLoad (free_big _)).le F.code)
theorem Fits.tailWinStore : InTail (plan := plan) (tWinStore ir plan) :=
  F.tailWinLoad.next (keeps_winStore plan (free_big [16] _ (List.mem_singleton.mpr rfl)) _ _) (Nat.lt_of_le_of_lt (F.fromWinStore (free_big _)).le F.code)
theorem Fits.tailFault : InTail (plan := plan) (tFault ir plan) :=
  F.tailWinStore.next (keeps_faultTable plan (free_big _) _ _ (by rw [F.coldGood.table]; omega) _) (Nat.lt_of_le_of_lt (F.fromFault (free_big _)).le F.code)

theorem Fits.tailPure : InTail (plan := plan) (tPure ir plan) :=
  F.tailFault.next (keeps_pureTable plan (free_big _) _ _ (by rw [F.coldGood.pure]; omega) _) (Nat.lt_of_le_of_lt (F.fromPure (free_big _)).le F.code)
theorem Fits.tailStep : InTail (plan := plan) (tStep ir plan) :=
  F.tailPure.next (keeps_stepTable plan (free_big _) _ _ F.coldGood.step _) (Nat.lt_of_le_of_lt (F.fromStep (free_big _)).le F.code)
theorem Fits.tailReplay : InTail (plan := plan) (tReplay ir plan) :=
  F.tailStep.next (keeps_deoptTable plan (free_big _) _ _ F.coldGood.replay _) (Nat.lt_of_le_of_lt (F.fromReplay (free_big _)).le F.code)

/-! ## The helpers -/

/-- **The lookup helpers**, each behind the ext-region fast path. -/
theorem Fits.load : Placed ir plan 8 (fun b => emitSlowMemHelperToBuf (emitArm64ExtFast b false) plan.version plan.cfg false) :=
  F.put (by decide) F.tailEp (F.fromLoad (F.free 8 _ (by decide)))

theorem Fits.store : Placed ir plan 9 (fun b => emitSlowMemHelperToBuf (emitArm64ExtFast b true) plan.version plan.cfg true) :=
  F.put (by decide) F.tailLoad (F.fromStore (F.free 9 _ (by decide)))

theorem Fits.syscall (h : plan.hasSyscalls = true) : Placed ir plan 10 (emitSyscallHelperToBuf · plan.version plan.cfg) := by
  refine F.put (by decide) F.tailStore ?_
  have e := F.fromSys (F.free 10 _ (by decide))
  unfold tSys syscallHelper at e
  rwa [ite_eq_left h] at e

theorem Fits.ret (h : plan.hasInternalCalls = true) : Placed ir plan 11 emitCalleeRetHelperToBuf := by
  refine F.put (by decide) F.tailSys ?_
  have e := F.fromRet (F.free 11 _ (by decide))
  unfold tRet returnHelper at e
  rwa [ite_eq_left (by rw [h]; rfl)] at e

/-- **The epilogues.** -/
theorem Fits.epilogue : Placed ir plan 0 (fun b => emitEpEntry (fid plan 14) b .ok) ∧ Placed ir plan 1 (fun b => emitEpEntry (fid plan 14) b .outOfCompute) ∧
    Placed ir plan 14 emitCommonEpilogueToBuf := by
  have small : ∀ {p : Cur}, Keeps (2 ^ 32) p (tEp ir plan) → p.1.bytes.size < 2 ^ 32 := fun h =>
    Nat.lt_of_le_of_lt (Nat.le_trans h.buf.le (F.fromEp (free_big _)).le) F.code
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  have f0 := F.free 0 [1, 2, 3, 4, 5, 6, 7, 14] (by decide)
  have f1 := F.free 1 [2, 3, 4, 5, 6, 7, 14] (by decide)
  refine ⟨F.put (by decide) F.tail0 (Ends.trans ?_ (F.fromEp (F.free 0 _ (by decide)))), ?_, ?_⟩
  · refine Keeps.ends ?_
    unfold tEp epilogues
    dsimp only
    iterate 8 (refine keeps_put ?_ _ _ (f0 _ (by decide)))
    exact .refl _ _
  · have k1 : Keeps (2 ^ 32) (Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) (cur (cold ir plan))) (tEp ir plan) := by
      unfold tEp epilogues
      dsimp only
      iterate 8 (refine keeps_put ?_ _ _ (n _))
      exact .refl _ _
    refine F.put (by decide) (F.tail0.next (keeps_put (.refl _ _) _ _ (n 0)) (small k1)) (Ends.trans ?_ (F.fromEp (F.free 1 _ (by decide))))
    refine Keeps.ends ?_
    unfold tEp epilogues
    dsimp only
    iterate 7 (refine keeps_put ?_ _ _ (f1 _ (by decide)))
    exact .refl _ _
  · refine F.put (by decide) (F.tail0.next ?_ (small (keeps_put (.refl _ _) _ _ (n 14)))) (F.fromEp (F.free 14 _ (by decide)))
    dsimp only
    iterate 8 (refine keeps_put ?_ _ _ (n _))
    exact .refl _ _

/-- The entry for a guest without a slot to run: `outOfCompute` if the meter is used up, else one unit and `executionOverrun`. In a program
    entered at an empty slot it stands for that slot. -/
def overrunEntry (ir : PackedIrProg) (plan : MachPlan) (b : CodeBuf) : CodeBuf :=
  emitStopEntry b (fid plan 14) (fid plan 1) (if ir.getSlot ir.entryPc == .empty then ir.entryPc else ir.numSlots) (ir.getSlot ir.entryPc == .empty)

instance (b : CodeBuf) : Grew b (overrunEntry ir plan b) := by unfold overrunEntry; infer_instance

/-- **The epilogue entries of the traps.** -/
theorem Fits.exits : Placed ir plan 2 (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow) ∧ Placed ir plan 3 (fun b => emitEpEntry (fid plan 14) b .accessViolation) ∧
    Placed ir plan 4 (fun b => emitEpEntry (fid plan 14) b .callDepthExceeded) ∧ Placed ir plan 5 (fun b => emitEpEntry (fid plan 14) b .invalidCallTarget) ∧
    Placed ir plan 7 (emitBToTarget · (fid plan 14)) := by
  have small : ∀ {p : Cur}, Keeps (2 ^ 32) p (tEp ir plan) → p.1.bytes.size < 2 ^ 32 := fun h =>
    Nat.lt_of_le_of_lt (Nat.le_trans h.buf.le (F.fromEp (free_big _)).le) F.code
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  have f2 := F.free 2 [3, 4, 5, 6, 7, 14] (by decide)
  have f3 := F.free 3 [4, 5, 6, 7, 14] (by decide)
  have f4 := F.free 4 [5, 6, 7, 14] (by decide)
  have f5 := F.free 5 [6, 7, 14] (by decide)
  have f7 := F.free 7 [14] (by decide)
  have p2 : ∀ (p : Cur), InTail (plan := plan) p → Keeps (2 ^ 32) (Arm64Driver.put (fid plan 3) (fun b => emitEpEntry (fid plan 14) b .accessViolation) (Arm64Driver.put (fid plan 2) (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow)
      (Arm64Driver.put (fid plan 1) (fun b => emitEpEntry (fid plan 14) b .outOfCompute) (Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) p)))) (tEp ir plan) →
      InTail (plan := plan) (Arm64Driver.put (fid plan 3) (fun b => emitEpEntry (fid plan 14) b .accessViolation) (Arm64Driver.put (fid plan 2) (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow)
      (Arm64Driver.put (fid plan 1) (fun b => emitEpEntry (fid plan 14) b .outOfCompute) (Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) p)))) := fun p I k =>
    I.next (keeps_put (keeps_put (keeps_put (keeps_put (.refl _ _) _ _ (n 0)) _ _ (n 1)) _ _ (n 2)) _ _ (n 3)) (small k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have k1 : Keeps (2 ^ 32) (Arm64Driver.put (fid plan 1) (fun b => emitEpEntry (fid plan 14) b .outOfCompute) (Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) (cur (cold ir plan)))) (tEp ir plan) := by
      unfold tEp epilogues
      dsimp only
      iterate 7 (refine keeps_put ?_ _ _ (n _))
      exact .refl _ _
    refine F.put (by decide) (F.tail0.next (keeps_put (keeps_put (.refl _ _) _ _ (n 0)) _ _ (n 1)) (small k1)) (Ends.trans ?_ (F.fromEp (F.free 2 _ (by decide))))
    refine Keeps.ends ?_
    unfold tEp epilogues
    dsimp only
    iterate 6 (refine keeps_put ?_ _ _ (f2 _ (by decide)))
    exact .refl _ _
  · have k1 : Keeps (2 ^ 32) (Arm64Driver.put (fid plan 2) (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow) (Arm64Driver.put (fid plan 1) (fun b => emitEpEntry (fid plan 14) b .outOfCompute)
        (Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) (cur (cold ir plan))))) (tEp ir plan) := by
      unfold tEp epilogues
      dsimp only
      iterate 6 (refine keeps_put ?_ _ _ (n _))
      exact .refl _ _
    refine F.put (by decide) (F.tail0.next (keeps_put (keeps_put (keeps_put (.refl _ _) _ _ (n 0)) _ _ (n 1)) _ _ (n 2)) (small k1)) (Ends.trans ?_ (F.fromEp (F.free 3 _ (by decide))))
    refine Keeps.ends ?_
    unfold tEp epilogues
    dsimp only
    iterate 5 (refine keeps_put ?_ _ _ (f3 _ (by decide)))
    exact .refl _ _
  · refine F.put (by decide) (p2 (cur (cold ir plan)) F.tail0 ?_) (Ends.trans ?_ (F.fromEp (F.free 4 _ (by decide))))
    · unfold tEp epilogues
      dsimp only
      iterate 5 (refine keeps_put ?_ _ _ (n _))
      exact .refl _ _
    · refine Keeps.ends ?_
      unfold tEp epilogues
      dsimp only
      iterate 4 (refine keeps_put ?_ _ _ (f4 _ (by decide)))
      exact .refl _ _
  · have k4 : Keeps (2 ^ 32) (Arm64Driver.put (fid plan 4) (fun b => emitEpEntry (fid plan 14) b .callDepthExceeded) (Arm64Driver.put (fid plan 3) (fun b => emitEpEntry (fid plan 14) b .accessViolation)
        (Arm64Driver.put (fid plan 2) (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow) (Arm64Driver.put (fid plan 1) (fun b => emitEpEntry (fid plan 14) b .outOfCompute)
        (Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) (cur (cold ir plan))))))) (tEp ir plan) := by
      unfold tEp epilogues
      dsimp only
      iterate 4 (refine keeps_put ?_ _ _ (n _))
      exact .refl _ _
    refine F.put (by decide) ((p2 (cur (cold ir plan)) F.tail0 ((keeps_put (.refl _ _) _ _ (n 4)).trans k4)).next (keeps_put (.refl _ _) _ _ (n 4)) (small k4)) (Ends.trans ?_ (F.fromEp (F.free 5 _ (by decide))))
    refine Keeps.ends ?_
    unfold tEp epilogues
    dsimp only
    iterate 3 (refine keeps_put ?_ _ _ (f5 _ (by decide)))
    exact .refl _ _
  · have k6 : Keeps (2 ^ 32) (Arm64Driver.put (fid plan 6) (overrunEntry ir plan) (Arm64Driver.put (fid plan 5) (fun b => emitEpEntry (fid plan 14) b .invalidCallTarget)
        (Arm64Driver.put (fid plan 4) (fun b => emitEpEntry (fid plan 14) b .callDepthExceeded) (Arm64Driver.put (fid plan 3) (fun b => emitEpEntry (fid plan 14) b .accessViolation)
        (Arm64Driver.put (fid plan 2) (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow) (Arm64Driver.put (fid plan 1) (fun b => emitEpEntry (fid plan 14) b .outOfCompute)
        (Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) (cur (cold ir plan))))))))) (tEp ir plan) := by
      unfold tEp epilogues
      dsimp only
      iterate 2 (refine keeps_put ?_ _ _ (n _))
      exact .refl _ _
    have k456 := fun p => ((keeps_put (X := 2 ^ 32) (.refl _ p) (fid plan 4) (fun b => emitEpEntry (fid plan 14) b .callDepthExceeded) (n 4)).trans
      (keeps_put (.refl _ _) (fid plan 5) (fun b => emitEpEntry (fid plan 14) b .invalidCallTarget) (n 5))).trans (keeps_put (.refl _ _) (fid plan 6) (overrunEntry ir plan) (n 6))
    refine F.put (by decide) ((p2 (cur (cold ir plan)) F.tail0 ((k456 _).trans k6)).next (k456 _) (small k6)) (Ends.trans ?_ (F.fromEp (F.free 7 _ (by decide))))
    refine Keeps.ends ?_
    unfold tEp epilogues
    dsimp only
    iterate 1 (refine keeps_put ?_ _ _ (f7 _ (by decide)))
    exact .refl _ _

/-- **The overrun entry.** -/
theorem Fits.overrun : Placed ir plan 6 (overrunEntry ir plan) := by
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  have f6 := F.free 6 [7, 14] (by decide)
  have k1 : Keeps (2 ^ 32) (Arm64Driver.put (fid plan 5) (fun b => emitEpEntry (fid plan 14) b .invalidCallTarget) <|
      Arm64Driver.put (fid plan 4) (fun b => emitEpEntry (fid plan 14) b .callDepthExceeded) <| Arm64Driver.put (fid plan 3) (fun b => emitEpEntry (fid plan 14) b .accessViolation) <|
      Arm64Driver.put (fid plan 2) (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow) <| Arm64Driver.put (fid plan 1) (fun b => emitEpEntry (fid plan 14) b .outOfCompute) <|
      Arm64Driver.put (fid plan 0) (fun b => emitEpEntry (fid plan 14) b .ok) (cur (cold ir plan))) (tEp ir plan) := by
    unfold tEp epilogues
    dsimp only
    iterate 3 (refine keeps_put ?_ _ _ (n _))
    exact .refl _ _
  refine F.put (by decide) (F.tail0.next ?_ (Nat.lt_of_le_of_lt (Nat.le_trans k1.buf.le (F.fromEp (free_big _)).le) F.code)) (Ends.trans ?_ (F.fromEp (F.free 6 _ (by decide))))
  · iterate 6 (refine keeps_put ?_ _ _ (n _))
    exact .refl _ _
  · refine Keeps.ends ?_
    unfold tEp epilogues
    dsimp only
    iterate 2 (refine keeps_put ?_ _ _ (f6 _ (by decide)))
    exact .refl _ _

/-- **The fault table and its dispatcher.** -/
theorem Fits.faults (h : (cold ir plan).count > 0) : Placed ir plan 17 (emitArm64FaultTableHelper · (fid plan 18) (fid plan 14)) ∧
    Placed ir plan 18 (·.emitByteArray (cold ir plan).table) := by
  have ht : (cold ir plan).table.size % 4 = 0 := by rw [F.coldGood.table]; omega
  have e17 := F.fromFault (F.free 17 _ (by decide))
  have e18 := F.fromFault (F.free 18 _ (by decide))
  have big := F.fromFault (free_big _)
  unfold tFault faultTable at e17 e18 big
  rw [ite_eq_left h] at e17 e18 big
  have k18 := fun Y (hY : (fid plan 18).toNat ≠ Y) p => keeps_table plan (X := Y) (p := p) 18 hY _ ht
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  refine ⟨F.put (by decide) F.tailWinStore ((k18 _ (F.free 17 [18] (by decide) 18 (List.mem_singleton.mpr rfl)) _).ends.trans e17), F.put (by decide) ?_ e18⟩
  exact F.tailWinStore.next (keeps_put (.refl _ _) _ (emitArm64FaultTableHelper · _ _) (n 17)) (Nat.lt_of_le_of_lt (Nat.le_trans (k18 _ (n 18) _).buf.le big.le) F.code)

/-- **The window resolvers**, for programs that check a window. -/
theorem Fits.winLoad (h : (cold ir plan).ld = true) : Placed ir plan 15 (fun b => emitArm64ResolveWindowExtHelper (emitArm64ExtFast b false) false) := by
  refine F.put (by decide) F.tailRet ?_
  have e := F.fromWinLoad (F.free 15 _ (by decide))
  unfold tWinLoad winLoadHelper at e
  rwa [ite_eq_left h] at e

theorem Fits.winStore (h : (cold ir plan).wr = true) : Placed ir plan 16 (fun b => emitArm64ResolveWindowExtHelper (emitArm64ExtFast b true) true) := by
  refine F.put (by decide) F.tailWinLoad ?_
  have e := F.fromWinStore (F.free 16 _ (by decide))
  unfold tWinStore winStoreHelper at e
  rwa [ite_eq_left h] at e

/-- **The table of pure out-of-compute exits and its dispatcher.** -/
theorem Fits.pures (h : (cold ir plan).pureN > 0) : Placed ir plan 19 (emitArm64OocPureHelper · (fid plan 20) (fid plan 1)) ∧
    Placed ir plan 20 (·.emitByteArray (cold ir plan).pure) := by
  have ht : (cold ir plan).pure.size % 4 = 0 := by rw [F.coldGood.pure]; omega
  have e19 := F.fromPure (F.free 19 _ (by decide))
  have e20 := F.fromPure (F.free 20 _ (by decide))
  have big := F.fromPure (free_big _)
  unfold tPure pureTable at e19 e20 big
  rw [ite_eq_left h] at e19 e20 big
  have k20 := fun Y (hY : (fid plan 20).toNat ≠ Y) p => keeps_table plan (X := Y) (p := p) 20 hY _ ht
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  refine ⟨F.put (by decide) F.tailFault ((k20 _ (F.free 19 [20] (by decide) 20 (List.mem_singleton.mpr rfl)) _).ends.trans e19), F.put (by decide) ?_ e20⟩
  exact F.tailFault.next (keeps_put (.refl _ _) _ (emitArm64OocPureHelper · _ _) (n 19)) (Nat.lt_of_le_of_lt (Nat.le_trans (k20 _ (n 20) _).buf.le big.le) F.code)

/-- **The prologue is at offset 0.** -/
theorem Fits.prologue : CodeBufFixupsWf (buf0 ir plan) ∧ (buf0 ir plan).bytes.size = 0 ∧
    CodeBufExtends (emitPrologueToBuf (buf0 ir plan) plan.version plan.cfg plan.hasInternalCalls (entryTgt ir plan)) (fin ir plan).1 := by
  refine ⟨CodeBufFixupsWf.emptyWithCapacity (ir.numSlots * 16 + 1024) 0 (plan.blocks.size * 3 + 64), rfl, ?_⟩
  have g := cold_goes ir plan (by have := F.base; omega)
  exact (g.keeps.ends.trans (F.ends (X := 2 ^ 32) (.inr (by have := F.blocks; omega)))).ext F.code

end

#trjitt_verify_axioms Fits.load
#trjitt_verify_axioms Fits.store
#trjitt_verify_axioms Fits.syscall
#trjitt_verify_axioms Fits.ret
#trjitt_verify_axioms Fits.epilogue
#trjitt_verify_axioms Fits.overrun
#trjitt_verify_axioms Fits.faults
#trjitt_verify_axioms Fits.pures
#trjitt_verify_axioms Fits.winLoad
#trjitt_verify_axioms Fits.winStore
#trjitt_verify_axioms Fits.prologue

end Trjitt.Backend.Arm64Driver
