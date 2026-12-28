import Trjitt.Backend.X64StreamWalk
import Trjitt.Backend.X64Emit

/-!
# The x86-64 layout from the records of the walk

The walk over the blocks (`X64StreamWalk.buildRecs`) has scanned every slot for the meter already. `laid` plans the meter from its records.
-/

namespace Trjitt.Backend.X64Laid

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.X64Emit Trjitt.Backend.X64StreamWalk
open X64Emit.Meter (checked checkedFrom checked_eq)
open X64Emit.Meter.Table (scanU scanned at8)

abbrev Laid := ((Trjitt.Tactics.FrameSpec.CodeBuf × Array UInt32) × UInt32) × Array Meter.At × Nat

/-- The scan reads the slots and not the leaders. -/
theorem scan_direct (ir : PackedIrProg) (e : UInt32) : ∀ k pc cu sure, scanU (Reach.directView ir) e k pc cu sure = scanU ir e k pc cu sure
  | 0, _, _, _ => rfl
  | k + 1, pc, cu, sure => by
    rw [scan_step, scan_step]
    dsimp only
    rw [scan_direct ir e k]; rfl

theorem two_words (b : ByteArray) (q : UInt32) (h : q.toNat < 2 ^ 28) (hb : 8 * q.toNat + 8 ≤ b.size) : at8 b q = IrOpView.packHi (SlotWord.get b (2 * q)) (SlotWord.get b (2 * q + 1)) := by
  have h2 : (2 * q).toNat = 2 * q.toNat := by rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt (by show 2 * q.toNat < _; omega)
  have h3 : (2 * q + 1).toNat = 2 * q.toNat + 1 := by rw [UInt32.toNat_add, h2]; exact Nat.mod_eq_of_lt (by show 2 * q.toNat + 1 < _; omega)
  unfold at8 SlotWord.get
  rw [SlotWord.off_eq (by decide), SlotWord.off_eq (by decide), SlotWord.off_eq (by decide), h2, h3,
    show 2 ^ (3 : UInt64).toNat = 8 from rfl, show 2 ^ (2 : UInt64).toNat = 4 from rfl,
    show 4 * (2 * q.toNat) = 8 * q.toNat by omega, show 4 * (2 * q.toNat + 1) = 8 * q.toNat + 4 by omega]
  unfold FastByteSlab.baReadU64LE
  rw [ite_eq_left hb]; rfl

theorem recs_meter {ir : PackedIrProg} {hs : Array X64Stream.Header} {recs : ByteArray} (hn : hs.size < 2 ^ 23) (R : Recs (Reach.directView ir) hs recs) (hr : 32 * hs.size ≤ recs.size) :
    X64Emit.Meter.Table.Recs ir hs recs := by
  have at_ : ∀ (i : UInt32) (hi : i.toNat < hs.size), Rec (Reach.directView ir) recs i.toNat hs[i.toNat]! := fun i hi => by
    have := R i.toNat hi; rwa [getElem!_pos hs i.toNat hi]
  have ix : ∀ (i w : UInt32), i.toNat < hs.size → w.toNat < 4 →
      ((4 * i + w).toNat < 2 ^ 28 ∧ 8 * (4 * i + w).toNat + 8 ≤ recs.size) ∧ 2 * (4 * i + w) = 8 * i + 2 * w := fun i w hi hw => by
    have h4 : (4 * i).toNat = 4 * i.toNat := by rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt (by show 4 * i.toNat < _; omega)
    have h5 : (4 * i + w).toNat = 4 * i.toNat + w.toNat := by rw [UInt32.toNat_add, h4]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [UInt32.mul_add, ← UInt32.mul_assoc]; rfl
  have e : ∀ i : UInt32, i.toNat.toUInt32 = i := fun i => UInt32.ofNat_toNat
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> have r := at_ i hi
  · obtain ⟨a, b⟩ := ix i 0 hi (by decide)
    rw [UInt32.add_zero] at a b
    rw [two_words _ _ a.1 a.2, b]
    have r0 := r.start; have r1 := r.stop
    unfold word at r0 r1
    rw [e] at r0 r1
    rw [show (2 : UInt32) * 0 = 0 from rfl, r0, UInt32.add_assoc, show (0 : UInt32) + 1 = 1 from rfl, r1]
  · obtain ⟨a, b⟩ := ix i 1 hi (by decide)
    rw [two_words _ _ a.1 a.2, b, IrOpView.word0_packHi]
    have := r.units; unfold word at this; rw [e] at this; exact this
  · obtain ⟨a, b⟩ := ix i 2 hi (by decide)
    rw [two_words _ _ a.1 a.2, b]
    have r0 := r.sure; have r1 := r.last
    unfold word at r0 r1
    rw [e, scan_direct] at r0 r1
    rw [show (2 : UInt32) * 2 = 4 from rfl, r0, UInt32.add_assoc, show (4 : UInt32) + 1 = 5 from rfl, r1]; rfl

/-- The blocks for `(ir, cfg)`, and their layout. -/
def laid (ir : PackedIrProg) (cfg : CfgSummary) (invertNext : Bool := true) : X64Stream.Input × Laid :=
  let (inp, recs) := buildRecs ir cfg
  let hs := inp.headers
  (inp, layoutGiven 1 ir inp (fun targets =>
    if recs.size == 0 || hs.size ≥ 0x800000 then checked ir hs (fun pc => targets.directProFor pc != 0xFFFFFFFF)
    else checkedFrom ir hs recs (fun pc => targets.directProFor pc != 0xFFFFFFFF)) invertNext)

theorem laid_eq (ir : PackedIrProg) (cfg : CfgSummary) (invertNext : Bool) :
    laid ir cfg invertNext = (X64Stream.build ir cfg, layoutWithMeter 1 ir (X64Stream.build ir cfg) invertNext) := by
  obtain ⟨h1, h2⟩ := buildRecs_eq ir cfg
  unfold laid layoutWithMeter
  generalize buildRecs ir cfg = r at h1 h2
  obtain ⟨inp, recs⟩ := r
  dsimp only at h1 h2 ⊢
  subst h1
  congr 2
  funext targets
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_le] at h
    exact (checked_eq _ fun hn => recs_meter hn (h2 h.1).1 (h2 h.1).2).symm

#trjitt_verify_axioms laid_eq

end Trjitt.Backend.X64Laid
