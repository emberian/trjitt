import Trjitt.Decompile.Fee

/-! Inductive interpretation of the destination extension scan. -/
namespace Trjitt.Decompile.Token2022
open Sbpf Layout

/-- A proof of the entire skipped prefix, including strict progress past
each nonmatching record and both bounds of the final eight-byte cell. -/
inductive FirstFee (b : ByteArray) (limit pos : Nat) : Nat → Prop
  | hit {i} : readU16LE b i = 2 → (readU16LE b (i+2)).toNat = 8 →
      pos = i + 4 → pos + 8 ≤ limit → FirstFee b limit pos i
  | skip {i} : readU16LE b i ≠ 0 → readU16LE b i ≠ 2 →
      FirstFee b limit pos (i + 4 + (readU16LE b (i+2)).toNat) → FirstFee b limit pos i

theorem findWithheld_sound {b : ByteArray} {limit n i pos : Nat}
    (ok : findWithheld b limit n i = some pos) : FirstFee b limit pos i := by
  induction n generalizing i with
  | zero => cases ok
  | succ n ih =>
    rw [findWithheld] at ok
    dsimp only at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    rename_i valid
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
    split at ok
    · rename_i ht
      split at ok
      · rename_i hs
        cases ok
        exact .hit (beq_iff_eq.mp ht) (beq_iff_eq.mp hs) rfl (by
          have := beq_iff_eq.mp hs
          omega)
      · cases ok
    · rename_i hne
      exact .skip (fun h => valid (.inl h)) (fun h => hne (beq_iff_eq.mpr h)) (ih ok)

def FeeRecord (b : ByteArray) (pos : Nat) :=
  let d := (fields b).dest
  let limit := data d + (readU64LE b (lengthField d)).toNat
  limit ≤ b.size ∧ FirstFee b limit pos (data d + 166)

theorem record_of_position {b : ByteArray} {pos : Nat}
    (h : withheldPosition b = some pos) : FeeRecord b pos := by
  dsimp only [withheldPosition] at h
  split at h
  · cases h
  · exact ⟨by omega, findWithheld_sound h⟩

/-- A successful linked scan reaches the join for a type-2 hit. It
returns the header pointer of the first fee amount, and the rest of the
machine execution remains available with its exact residual fuel. -/
theorem Found.sound {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}
    {b : ByteArray} (v : Found p sys origin b) :
    FeeRecord b v.pos ∧ v.cursor.vm.pc = 3722 ∧
    v.cursor.vm.getReg 4 = base + (v.pos - 4).toUInt64 ∧
    origin = runFuel p sys v.cursor.left v.cursor.vm :=
  ⟨record_of_position v.firstRecord, v.exit, v.pointer, v.cursor.link⟩

#trjitt_verify_axioms Found.sound
end Trjitt.Decompile.Token2022
