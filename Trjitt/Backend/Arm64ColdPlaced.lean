import Trjitt.Backend.Arm64ColdLeave
import Trjitt.Backend.Arm64DriverCallx

/-!
# The cold stepper of a compiled ARM64 program

`Fits.stepper` reads the listed stepper and its pool off the image, `Fits.coldEntry` the shared entry and its table, `Fits.exits` the
epilogue entries.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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
abbrev coreN (ir : PackedIrProg) (plan : MachPlan) : Nat := (tReplay ir plan).2.size

/-- The image holds the stepper and its pool. -/
def HasStepper (ir : PackedIrProg) (plan : MachPlan) : Prop := (decide (coldUses (cold ir plan) > 0) || plan.hasCallReg) = true

theorem sits_of_table {b cb : CodeBuf} {offs : Array UInt32} {t : ByteArray} (w : CodeBufFixupsWf b) (x : CodeBufExtends (b.emitByteArray t) cb) :
    Sits (applyArm64Fixups cb offs) b.bytes.size t := by
  obtain ⟨h1, h2⟩ := table_slice (offs := offs) w x
  have hl : t.data.toList.length = t.size := by simp
  rw [hl] at h1
  refine ⟨h1, fun i hi => (h2 i (by rw [hl]; exact hi)).trans ?_⟩
  show _ = t.data[i]!
  rw [getElem!_pos t.data i hi, Array.getElem_toList]

/-- **The stepper and its pool in the image.** -/
theorem Fits.stepper (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) (h : HasStepper ir plan) (base : BitVec 64) :
    LAt base (image ir plan) (wordOf (fin ir plan).2) (coreN ir plan) (fidWord ir plan 25) (coreL (coreN ir plan) (drvPar ir plan)) ∧
    Sits (image ir plan) (4 * fidWord ir plan 26) (thePool ir plan).words ∧
    Sits (image ir plan) (4 * fidWord ir plan 26 + (thePool ir plan).words.size) (thePool ir plan).refs ∧
    ∃ (b : CodeBuf) (o : Array UInt32), CodeBufFixupsWf b ∧ b.bytes.size = 4 * fidWord ir plan 25 ∧ CodeBufExtends (emitL (coreN ir plan) (coreL (coreN ir plan) (drvPar ir plan)) (b, o)).1 (fin ir plan).1 := by
  have hB := F.blocks
  have code := F.code
  have ids := F.ids
  have I := F.tailReplay
  have hz : plan.blocks.size + 29 ≤ coreN ir plan := I.sz
  have idk : ∀ k : UInt32, k.toNat < 29 → (fid plan k).toNat = plan.blocks.size + k.toNat := fun k hk => fid_toNat plan (by omega)
  let p := tReplay ir plan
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
    rw [ite_eq_left (show (decide (coldUses (cold ir plan) > 0) || plan.hasCallReg) = true from h)]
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

#trjitt_verify_axioms Fits.stepper
#trjitt_verify_axioms Fits.coldEntry
#trjitt_verify_axioms Fits.exits

end Trjitt.Backend.Arm64Cold
