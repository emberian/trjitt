import Trjitt.Backend.Arm64ColdLeave
import Trjitt.Backend.Arm64DriverCallx

/-!
# The cold stepper of a compiled ARM64 program

`Fits.stepper` reads the listed stepper and its pool off the image, `Fits.coldEntry` the shared entry and its table, `Fits.exits` the
epilogue entries.
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.X64ColdSim (Sits)

set_option maxHeartbeats 200000
set_option autoImplicit false

variable {ir : PackedIrProg} {plan : MachPlan}

/-- The pool of the image. -/
abbrev thePool (ir : PackedIrProg) (plan : MachPlan) : ColdOp.ColdPool := (midPool ir plan (cold ir plan).pool).1

/-- What the driver gives the stepper. -/
def drvPar (ir : PackedIrProg) (plan : MachPlan) : Par where
  pool := fid plan 26
  tl := fid plan 8
  ts := fid plan 9
  ooc := fid plan 1
  div := fid plan 2
  av := fid plan 3
  mid := midCfg ir plan
  dict := (thePool ir plan).words.size
  fixed := fixedFrame4K ir.version plan.cfg

/-- The stepper's own ids start here. -/
abbrev coreN (ir : PackedIrProg) (plan : MachPlan) : Nat := (tStep ir plan).2.size

/-- The image holds the stepper and its pool. -/
def HasStepper (ir : PackedIrProg) (plan : MachPlan) : Prop := (decide ((cold ir plan).stepN > 0) || plan.hasCallReg) = true

theorem sits_of_table {b cb : CodeBuf} {offs : Array UInt32} {t : ByteArray} (w : CodeBufFixupsWf b) (x : CodeBufExtends (b.emitByteArray t) cb) :
    Sits (applyArm64Fixups cb offs) b.bytes.size t := by
  obtain ⟨h1, h2⟩ := table_slice (offs := offs) w x
  have hl : t.data.toList.length = t.size := by simp
  rw [hl] at h1
  refine ⟨h1, fun i hi => (h2 i (by rw [hl]; exact hi)).trans ?_⟩
  show _ = t.data[i]!
  rw [getElem!_pos t.data i hi, Array.getElem_toList]

/-- The state of the tail in front of the stepper. -/
theorem Fits.tailStep (F : Fits ir plan) : InTail (plan := plan) (tStep ir plan) :=
  F.tailFault.next ((keeps_pureTable plan (free_big _) _ _ (by rw [F.coldGood.pure]; omega) _).trans (keeps_stepTable plan (free_big _) _ _ F.coldGood.step _))
    (Nat.lt_of_le_of_lt (F.fromStep (free_big _)).le F.code)

/-- **The stepper and its pool in the image.** -/
theorem Fits.stepper (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) (h : HasStepper ir plan) (base : BitVec 64) :
    LAt base (image ir plan) (wordOf (fin ir plan).2) (coreN ir plan) (fidWord ir plan 25) (coreL (coreN ir plan) (drvPar ir plan)) ∧
    Sits (image ir plan) (4 * fidWord ir plan 26) (thePool ir plan).words ∧
    Sits (image ir plan) (4 * fidWord ir plan 26 + (thePool ir plan).words.size) (thePool ir plan).refs ∧
    ∃ (b : CodeBuf) (o : Array UInt32), CodeBufFixupsWf b ∧ b.bytes.size = 4 * fidWord ir plan 25 ∧ CodeBufExtends (emitL (coreN ir plan) (coreL (coreN ir plan) (drvPar ir plan)) (b, o)).1 (fin ir plan).1 := by
  have hB := F.blocks
  have code := F.code
  have ids := F.ids
  have I := Fits.tailStep F
  have hz : plan.blocks.size + 29 ≤ coreN ir plan := I.sz
  have idk : ∀ k : UInt32, k.toNat < 29 → (fid plan k).toNat = plan.blocks.size + k.toNat := fun k hk => fid_toNat plan (by omega)
  let p := tStep ir plan
  let o1 := p.2.set! (fid plan 25).toNat p.1.bytes.size.toUInt32
  have ho1 : o1.size = coreN ir plan := set!_size _ _ _
  let q := emitArm64ColdStepperCore p.1 o1 (fid plan 26) (fid plan 8) (fid plan 9) (fid plan 1) (fid plan 2) (fid plan 3) (midCfg ir plan) (thePool ir plan).words.size (fixedFrame4K ir.version plan.cfg)
  have eq : q = emitL (coreN ir plan) (coreL (coreN ir plan) (drvPar ir plan)) (p.1, o1) := by
    have := core_eq p.1 o1 (drvPar ir plan)
    rw [ho1] at this
    exact this
  -- behind the stepper
  let f : CodeBuf → CodeBuf := fun b => if (thePool ir plan).refs.size % 4 == 2 then ((b.emitByteArray (thePool ir plan).words).emitByteArray (thePool ir plan).refs).emitU16LE 0
    else (b.emitByteArray (thePool ir plan).words).emitByteArray (thePool ir plan).refs
  have eP : tPool ir plan = put (fid plan 26) f q := by
    show Arm64Driver.stepper ir plan _ _ _ = _
    unfold Arm64Driver.stepper
    rw [ite_eq_left (show (decide ((cold ir plan).stepN > 0) || plan.hasCallReg) = true from h)]
    dsimp only
    by_cases h2 : ((thePool ir plan).refs.size % 4 == 2) = true
    · rw [ite_eq_left h2]; unfold f; simp only [h2, ↓reduceIte]; rfl
    · rw [ite_eq_right h2]; unfold f; simp only [h2, ↓reduceIte]; rfl
  have app : ∀ (b : CodeBuf) (t : ByteArray), CodeBufExtends b (b.emitByteArray t) := fun b t => .of_appendBytes (isPrefix_byteArray_append _ _) rfl
  have hf1 : ∀ b, CodeBufExtends ((b.emitByteArray (thePool ir plan).words).emitByteArray (thePool ir plan).refs) (f b) := fun b => by
    unfold f; split
    · exact .of_appendBytes (CodeBuf.isPrefix_emitU16LE _ _) rfl
    · exact .refl _
  have hf : ∀ b, CodeBufExtends b (f b) := fun b => ((app _ _).trans (app _ _)).trans (hf1 b)
  have eP2 : ∀ X, (fid plan 26).toNat ≠ X → Ends X q (tPool ir plan) := fun X hX => by
    rw [eP]; exact ⟨(hf _).bytesPrefix.1, fun _ => hf _, (KeepsO.refl _ _).set _ hX⟩
  have eT : ∀ X, Free plan X [27, 12, 28, 13] → Ends X (tPool ir plan) (fin ir plan) := fun X hX => (keeps_callxTail ir plan hX _ _ _).ends
  have xT := (eT (2 ^ 32) (free_big _)).ext code
  have xq : CodeBufExtends q.1 (fin ir plan).1 := ((eP2 (2 ^ 32) (free_big [26] _ (List.mem_singleton.mpr rfl))).trans (eT _ (free_big _))).ext code
  have kc := keeps_core_any (2 ^ 32) p.1 o1 (fid plan 26) (fid plan 8) (fid plan 9) (fid plan 1) (fid plan 2) (fid plan 3) (midCfg ir plan) (thePool ir plan).words.size (fixedFrame4K ir.version plan.cfg)
  have hq32 : q.1.bytes.size < 2 ^ 32 := Nat.lt_of_le_of_lt xq.bytesPrefix.1 code
  have wq : CodeBufFixupsWf q.1 := kc.buf.wf hq32 I.wf
  have aq : q.1.bytes.size % 4 = 0 := kc.buf.al I.al
  have hqs : q.2.size ≤ (fin ir plan).2.size := ((eP2 (2 ^ 32) (free_big [26] _ (List.mem_singleton.mpr rfl))).trans (eT _ (free_big _))).offs.size
  have hos : coreN ir plan ≤ q.2.size := by have := kc.offs.size; rw [show ((p.1, o1) : Arm64Driver.Cur).2.size = coreN ir plan from ho1] at this; exact this
  have b26 : (fin ir plan).2[(fid plan 26).toNat]! = q.1.bytes.size.toUInt32 := by
    refine ((eT _ (F.free 26 _ (by decide))).offs.keep ids ?_).trans ?_
    · rw [eP]; show _ < (Array.set! _ _ _).size; rw [set!_size, idk 26 (by decide)]
      show plan.blocks.size + 26 < _; (first | omega | (show _ < coreN ir plan; omega) | (rw [ho1]; omega))
    · rw [eP]; exact set!_self _ _ (by rw [idk 26 (by decide)]; show plan.blocks.size + 26 < _; (first | omega | (show _ < coreN ir plan; omega) | (rw [ho1]; omega)))
  have b25 : (fin ir plan).2[(fid plan 25).toNat]! = p.1.bytes.size.toUInt32 := by
    have k := (keeps_core_any (fid plan 25).toNat p.1 o1 (fid plan 26) (fid plan 8) (fid plan 9) (fid plan 1) (fid plan 2) (fid plan 3) (midCfg ir plan) (thePool ir plan).words.size
      (fixedFrame4K ir.version plan.cfg)).ends.trans ((eP2 _ (F.free 25 [26] (by decide) 26 (List.mem_singleton.mpr rfl))).trans (eT _ (F.free 25 _ (by decide))))
    refine (k.offs.keep ids ?_).trans (set!_self _ _ ?_)
    · show _ < o1.size; rw [ho1, idk 25 (by decide)]; show plan.blocks.size + 25 < _; (first | omega | (show _ < coreN ir plan; omega))
    · rw [idk 25 (by decide)]; show plan.blocks.size + 25 < _; (first | omega | (show _ < coreN ir plan; omega))
  have z26 : q.1.bytes.size = 4 * fidWord ir plan 26 := word_of_offset aq b26 xq.bytesPrefix.1 code
  have z25 : p.1.bytes.size = 4 * fidWord ir plan 25 := word_of_offset I.al b25 (Nat.le_trans kc.buf.le xq.bytesPrefix.1) code
  have xf : CodeBufExtends (f q.1) (fin ir plan).1 := by have := xT; rw [eP] at this; exact this
  have x2 := (hf1 q.1).trans xf
  have x1 := (app (q.1.emitByteArray (thePool ir plan).words) (thePool ir plan).refs).trans x2
  refine ⟨?_, ?_, ?_, p.1, o1, I.wf, z25, by rw [← eq]; exact xq⟩
  · have hal : allocs (coreL (coreN ir plan) (drvPar ir plan)) + coreN ir plan = q.2.size := by rw [eq, emitL_offs_size, ho1]; omega
    refine placed R _ 0 [] (p.1, o1) _ (core_chk _ _) ho1 (by omega) I.wf z25 (by rw [← eq]; exact xq) (fun j h1 h2 => ?_)
    rw [← eq] at h2 ⊢
    exact ((eP2 j (fid_ne plan (by decide) hB (.inr (by omega)))).trans (eT j (fun k hk => fid_ne plan (by revert hk; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl) <;> decide) hB
      (.inr (by omega))))).offs.keep ids h2
  · have := sits_of_table (offs := (fin ir plan).2) wq x1; rwa [z26] at this
  · have := sits_of_table (offs := (fin ir plan).2) (wq.emitByteArray _) x2
    rwa [show (q.1.emitByteArray (thePool ir plan).words).bytes.size = q.1.bytes.size + (thePool ir plan).words.size from ByteArray.size_append .., z26] at this

/-- **The shared entry of underfunded blocks and its table.** -/
theorem Fits.coldEntry (F : Fits ir plan) (h : (cold ir plan).stepN > 0) : Placed ir plan 21 (emitArm64ColdOocEntry · (fid plan 22) (fid plan 25)) ∧
    Placed ir plan 22 (·.emitByteArray (cold ir plan).step) := by
  have ht := F.coldGood.step
  have e21 := F.fromStep (F.free 21 _ (by decide))
  have e22 := F.fromStep (F.free 22 _ (by decide))
  have big := F.fromStep (free_big _)
  unfold tStep stepTable at e21 e22 big
  rw [ite_eq_left h] at e21 e22 big
  have k22 := fun Y (hY : (fid plan 22).toNat ≠ Y) p => keeps_table plan (X := Y) (p := p) 22 hY _ ht
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  have I : InTail (plan := plan) (tPure ir plan) := F.tailFault.next (keeps_pureTable plan (free_big _) _ _ (by rw [F.coldGood.pure]; omega) _) (Nat.lt_of_le_of_lt (F.fromPure (free_big _)).le F.code)
  refine ⟨F.put (by decide) I ((k22 _ (F.free 21 [22] (by decide) 22 (List.mem_singleton.mpr rfl)) _).ends.trans e21), F.put (by decide) ?_ e22⟩
  exact I.next (keeps_put (.refl _ _) _ (emitArm64ColdOocEntry · _ _) (n 21)) (Nat.lt_of_le_of_lt (Nat.le_trans (k22 _ (n 22) _).buf.le big.le) F.code)

/-- **The epilogue entries of the traps.** -/
theorem Fits.exits (F : Fits ir plan) : Placed ir plan 2 (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow) ∧ Placed ir plan 3 (fun b => emitEpEntry (fid plan 14) b .accessViolation) ∧
    Placed ir plan 4 (fun b => emitEpEntry (fid plan 14) b .callDepthExceeded) ∧ Placed ir plan 5 (fun b => emitEpEntry (fid plan 14) b .invalidCallTarget) ∧
    Placed ir plan 7 (emitBToTarget · (fid plan 14)) := by
  have small : ∀ {p : Arm64Driver.Cur}, Keeps (2 ^ 32) p (tEp ir plan) → p.1.bytes.size < 2 ^ 32 := fun h =>
    Nat.lt_of_le_of_lt (Nat.le_trans h.buf.le (F.fromEp (free_big _)).le) F.code
  have n := fun k : UInt32 => free_big (plan := plan) [k] k (List.mem_singleton.mpr rfl)
  have f2 := F.free 2 [3, 4, 5, 6, 7, 14] (by decide)
  have f3 := F.free 3 [4, 5, 6, 7, 14] (by decide)
  have f4 := F.free 4 [5, 6, 7, 14] (by decide)
  have f5 := F.free 5 [6, 7, 14] (by decide)
  have f7 := F.free 7 [14] (by decide)
  have p2 : ∀ (p : Arm64Driver.Cur), InTail (plan := plan) p → Keeps (2 ^ 32) (Arm64Driver.put (fid plan 3) (fun b => emitEpEntry (fid plan 14) b .accessViolation) (Arm64Driver.put (fid plan 2) (fun b => emitEpEntry (fid plan 14) b .divByZeroOrOverflow)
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

#trjitt_verify_axioms Fits.stepper
#trjitt_verify_axioms Fits.coldEntry
#trjitt_verify_axioms Fits.exits

end Trjitt.Backend.Arm64Cold
