import Trjitt.Ir.QuickFrontModel
import Trjitt.Backend.X64LazySound

/-! # The words of the table of opcodes -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor

theorem bytes4 (a b c d : UInt8) :
    let v : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)
    v.toUInt8 = a ∧ (v >>> 8).toUInt8 = b ∧ (v >>> 16).toUInt16 = c.toUInt16 ||| (d.toUInt16 <<< 8) := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  refine ⟨?_, ?_, ?_⟩
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := BitVec.getLsbD_of_ge b.toBitVec
    simp (disch := omega) [hi, show i < 32 by omega, show i < 16 by omega, show i < 24 by omega]
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp (disch := omega) [hi, show i < 32 by omega, show 8 + i < 32 by omega, show 8 + i < 16 by omega, show 8 + i < 24 by omega]
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have e : 16 + i - 24 = i - 8 := by omega
    by_cases h8 : i < 8
    · simp (disch := omega) [hi, h8, e, show i < 32 by omega, show 16 + i < 32 by omega, show 16 + i < 24 by omega]
    · simp (disch := omega) [hi, h8, e, show i < 32 by omega, show 16 + i < 32 by omega, show ¬ 16 + i < 24 by omega, show 16 + i - 8 ≥ 8 by omega]

theorem read4 {b : ByteArray} {o : Nat} (h : o + 4 ≤ b.size) :
    b.get! o = (baReadU32LE b o).toUInt8 ∧ b.get! (o + 1) = (baReadU32LE b o >>> 8).toUInt8 ∧ baReadU16LE b (o + 2) = (baReadU32LE b o >>> 16).toUInt16 := by
  have := bytes4 (b.get! o) (b.get! (o + 1)) (b.get! (o + 2)) (b.get! (o + 3))
  unfold baReadU32LE baReadU16LE
  rw [ite_eq_left h, ite_eq_left (by omega)]
  exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩

theorem rd2_eq {b : ByteArray} {i : USize} (h : i.toNat + 2 ≤ b.size) (hi : i.toNat + 2 < 2 ^ 32) : rd2 b i h = baReadU16LE b i.toNat := by
  have : 2 ^ 32 ≤ USize.size := USize.le_size
  have e : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, show (1 : USize).toNat = 1 from lit 1 (by decide)]; exact Nat.mod_eq_of_lt (by change _ < USize.size; omega)
  unfold rd2 baReadU16LE
  rw [ite_eq_left h, uget_eq_get!, uget_eq_get!, e]; rfl

theorem rd4_eq {b : ByteArray} {i : USize} (h : i.toNat + 4 ≤ b.size) (hi : i.toNat + 4 < 2 ^ 32) : rd4 b i h = baReadU32LE b i.toNat := by
  have : 2 ^ 32 ≤ USize.size := USize.le_size
  have e : ∀ k, k < 4 → (i + USize.ofNat k).toNat = i.toNat + k := fun k hk => by
    rw [USize.toNat_add, lit k (by omega)]; exact Nat.mod_eq_of_lt (by change _ < USize.size; omega)
  unfold rd4 baReadU32LE
  rw [ite_eq_left h, uget_eq_get!, uget_eq_get!, uget_eq_get!, uget_eq_get!, show (i + 1).toNat = i.toNat + 1 from e 1 (by decide),
    show (i + 2).toNat = i.toNat + 2 from e 2 (by decide), show (i + 3).toNat = i.toNat + 3 from e 3 (by decide)]; rfl

private def upTo (f : Nat → UInt32) (n : Nat) : ByteArray := (List.range n).foldl (fun t k => baWriteU32LE t (4 * k) (f k)) (zeroByteArray 1024)

private theorem upTo_succ (f : Nat → UInt32) (n : Nat) : upTo f (n + 1) = baWriteU32LE (upTo f n) (4 * n) (f n) := by
  unfold upTo; rw [List.range_succ, List.foldl_append]; rfl

private theorem upTo_zero (f : Nat → UInt32) : upTo f 0 = zeroByteArray 1024 := by
  unfold upTo; rw [List.range_zero, List.foldl_nil]

private theorem table_eq (ver : Version) : table ver = upTo (fun k => entryOf ver k.toUInt8) 256 := by
  have h : table ver = tableOf ver := by
    have hz : ∀ f : Version → ByteArray, (#[f .v0, f .v1, f .v2, f .v3] : Array ByteArray)[ver.ctorIdx]! = f ver := fun f => by cases ver <;> rfl
    exact hz tableOf
  rw [h]
  unfold tableOf upTo
  rfl

attribute [irreducible] upTo

private theorem upTo_size (f : Nat → UInt32) (n : Nat) : (upTo f n).size = 1024 := by
  induction n with
  | zero => rw [upTo_zero]; exact zeroByteArray_size _
  | succ n ih => rw [upTo_succ, baWriteU32LE_size, ih]

private theorem upTo_read (f : Nat → UInt32) (n : Nat) (hn : n ≤ 256) (i : Nat) (hi : i < n) : baReadU32LE (upTo f n) (4 * i) = f i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    rw [upTo_succ]
    by_cases e : i = n
    · subst e
      exact baReadU32LE_write_self _ _ _ (by rw [upTo_size]; omega)
    · rw [baReadU32LE_write_disjoint _ _ _ _ (by omega)]
      exact ih (by omega) (by omega)

theorem table_size (ver : Version) : (table ver).size = 1024 := by rw [table_eq]; exact upTo_size _ _

theorem table_word (ver : Version) (opc : UInt8) : baReadU32LE (table ver) (4 * opc.toNat) = entryOf ver opc := by
  rw [table_eq, upTo_read _ 256 (Nat.le_refl _) _ opc.toNat_lt]
  exact congrArg (entryOf ver) (UInt8.toNat_inj.mp (Nat.mod_eq_of_lt opc.toNat_lt))

/-- What `lower` reads off the table. -/
theorem table_read (ver : Version) (h : (table ver).size = 1024) (opc : UInt8) :
    kindOf (table ver) h opc = kindE ver opc ∧ widthOf (table ver) h opc = (entryOf ver opc >>> 8).toUInt8.toUInt32 ∧ headOf (table ver) h opc = headE ver opc := by
  have := opc.toNat_lt
  obtain ⟨h1, h2, h3⟩ := read4 (b := table ver) (o := 4 * opc.toNat) (by omega)
  rw [table_word] at h1 h2 h3
  unfold kindOf widthOf headOf kindE headE
  have e0 := opc4 opc 0 (by decide)
  have e1 := opc4 opc 1 (by decide)
  have e2 := opc4 opc 2 (by decide)
  rw [uget_eq_get!, uget_eq_get!, rd2_eq _ (by rw [e2]; show 4 * opc.toNat + 2 + 2 < _; omega), e0, e1, e2]
  refine ⟨h1, congrArg _ h2, ?_⟩
  rw [show (2 : UInt32).toNat = 2 from rfl, h3]
  generalize entryOf ver opc = v
  have hv := v.toNat_lt
  apply UInt64.toNat_inj.mp
  show (v >>> 16).toUInt16.toUInt64.toNat = (v >>> 16).toUInt64.toNat
  rw [UInt16.toNat_toUInt64, UInt32.toNat_toUInt16, UInt32.toNat_toUInt64, UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl,
    Nat.shiftRight_eq_div_pow]
  omega

theorem classes_size (ver : Version) : (Trjitt.Backend.X64Lazy.classes ver).size = 256 := by
  cases ver
  · rw [Trjitt.Backend.X64Lazy.classes_v0]; decide +kernel
  · rw [Trjitt.Backend.X64Lazy.classes_v1]; decide +kernel
  · rw [Trjitt.Backend.X64Lazy.classes_v2]; decide +kernel
  · rw [Trjitt.Backend.X64Lazy.classes_v3]; decide +kernel

#trjitt_verify_axioms rd2_eq
#trjitt_verify_axioms rd4_eq
#trjitt_verify_axioms table_read
#trjitt_verify_axioms classes_size

end Trjitt.Ir.QuickFront
