import Trjitt.Decompile.Settlement

/-! User-level accounting laws for both TransferChecked forms. -/
namespace Trjitt.Decompile.Token2022
open Sbpf

def balance (b : ByteArray) (i : Nat) := (readU64LE b i).toNat

def Bounds (b : ByteArray) (f : Fields) (fee : UInt64) : Prop :=
  src + 8 ≤ supply f ∧ supply f + 8 ≤ dst f ∧ dst f + 8 ≤ b.size ∧
  fee ≤ request f b ∧ request f b ≤ readU64LE b src ∧
  balance b (dst f) + ((request f b).toNat - fee.toNat) < 2^64

instance (b : ByteArray) (f : Fields) (fee : UInt64) : Decidable (Bounds b f fee) := by
  unfold Bounds; infer_instance

def Balances (b out : ByteArray) (f : Fields) (fee : UInt64) : Prop :=
  balance out src = balance b src - (request f b).toNat ∧
  balance out (dst f) = balance b (dst f) + ((request f b).toNat - fee.toNat) ∧
  balance out src + balance out (dst f) + fee.toNat = balance b src + balance b (dst f) ∧
  readU64LE out (supply f) = readU64LE b (supply f)

/-- The deserializer can touch the original-data-length fields in account
headers. These equalities concern only values used by the accounting law. -/
def SameInputs (b pre : ByteArray) (f : Fields) : Prop :=
  readU64LE pre src = readU64LE b src ∧ readU64LE pre (dst f) = readU64LE b (dst f) ∧
  readU64LE pre (supply f) = readU64LE b (supply f) ∧ request f pre = request f b

instance (b pre : ByteArray) (f : Fields) : Decidable (SameInputs b pre f) := by
  unfold SameInputs; infer_instance

theorem keep {i j : Nat} (b : ByteArray) (v : UInt64)
    (h : i + 8 ≤ j ∨ j + 8 ≤ i) : readU64LE (write64 b i v) j = readU64LE b j :=
  Ir.readU64LE_writeBytesLE_disjoint b i j .b8 v h

theorem settle_correct {b pre : ByteArray} {f : Fields} {fee : UInt64}
    (same : SameInputs b pre f) (h : Bounds pre f fee) :
    Balances b (settle f pre fee) f fee := by
  obtain ⟨hs, hm, hd, ha, hb, hc⟩ := h
  obtain ⟨es, ed, em, ea⟩ := same
  have hsrc : src + 8 ≤ pre.size := by omega
  have hdiff := UInt64.toNat_sub_of_le _ _ ha
  have hdebit := UInt64.toNat_sub_of_le _ _ hb
  have hcost := UInt64.le_iff_toNat_le.mp ha
  have hfund := UInt64.le_iff_toNat_le.mp hb
  unfold balance at hc
  unfold Balances balance settle
  dsimp only
  rw [keep _ _ (Or.inr (show src + 8 ≤ dst f by omega)), read64_write64 _ _ _ hsrc,
    read64_write64 _ (dst f) _ (by rwa [write64_size]), keep _ _ (Or.inr hm),
    keep _ _ (Or.inl hs), hdebit, UInt64.toNat_add, hdiff, Nat.mod_eq_of_lt hc]
  rw [← es, ← ed, ← em, ← ea]
  refine ⟨rfl, rfl, ?_, rfl⟩
  omega

theorem withhold_correct {b pre : ByteArray} {f : Fields} {fee : UInt64} {pos : Nat}
    (paid : Balances b pre f fee)
    (order : src + 8 ≤ supply f ∧ supply f + 8 ≤ dst f ∧ dst f + 8 ≤ pos)
    (fits : pos + 8 ≤ pre.size ∧ balance pre pos + fee.toNat < 2^64)
    (unchanged : readU64LE pre pos = readU64LE b pos) :
    Balances b (withhold pre pos fee) f fee ∧
    balance (withhold pre pos fee) pos = balance b pos + fee.toNat := by
  obtain ⟨a, m, d⟩ := order
  obtain ⟨sz, limit⟩ := fits
  unfold balance at limit
  unfold Balances balance withhold
  rw [keep _ _ (Or.inr (show src + 8 ≤ pos by omega)), keep _ _ (Or.inr d),
    keep _ _ (Or.inr (show supply f + 8 ≤ pos by omega)), read64_write64 _ _ _ sz,
    UInt64.toNat_add, Nat.mod_eq_of_lt limit, unchanged]
  exact ⟨paid, rfl⟩

#trjitt_verify_axioms settle_correct
#trjitt_verify_axioms withhold_correct
end Trjitt.Decompile.Token2022
