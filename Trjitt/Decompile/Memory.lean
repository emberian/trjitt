import Trjitt.Ir.ByteFrame
import Trjitt.DiscreteExtRegions

/-!
# Separation over a fixed-size input region

A view owns a set of physical byte offsets. Its locality proof permits
arbitrary changes outside that set. Using offsets after address translation
avoids assuming disjoint virtual addresses imply disjoint backing bytes.
-/

namespace Trjitt.Decompile
open Sbpf

structure View where
  owns : Nat → Prop
  holds : ByteArray → Prop
  transport : ∀ {b b' : ByteArray}, b'.size = b.size →
    (∀ j, owns j → b'.get! j = b.get! j) → holds b → holds b'

def View.sep (p q : View) : View where
  owns j := p.owns j ∨ q.owns j
  holds b := (∀ j, p.owns j → ¬q.owns j) ∧ p.holds b ∧ q.holds b
  transport sz eq h :=
    ⟨h.1, p.transport sz (fun j hj => eq j (.inl hj)) h.2.1,
      q.transport sz (fun j hj => eq j (.inr hj)) h.2.2⟩

def within64 (i j : Nat) := i ≤ j ∧ j < i + 8

def cell64 (i : Nat) (v : UInt64) : View where
  owns := within64 i
  holds b := i + 8 ≤ b.size ∧ readU64LE b i = v
  transport := by
    intro b b' sz eq h
    refine ⟨by rw [sz]; exact h.1, ?_⟩
    rw [← h.2]
    unfold within64 at eq
    unfold readU64LE readU32LE
    repeat rw [eq _ (by omega)]

def write64 (b : ByteArray) (i : Nat) (v : UInt64) := writeBytesLE b i .b8 v

@[simp] theorem write64_size (b : ByteArray) (i : Nat) (v : UInt64) :
    (write64 b i v).size = b.size := writeBytesLE_size ..

theorem write64_outside {i j : Nat} (b : ByteArray) (v : UInt64)
    (h : ¬within64 i j) : (write64 b i v).get! j = b.get! j := by
  apply Ir.writeBytesLE_get!_out
  change j < i ∨ i + 8 ≤ j
  unfold within64 at h
  omega

theorem read64_write64 (b : ByteArray) (i : Nat) (v : UInt64) (h : i + 8 ≤ b.size) :
    readU64LE (write64 b i v) i = v := by
  rw [write64, DiscreteExtRegions.writeBytesLE_b8_eq_writeU64LE,
    DiscreteExtRegions.sbpf_readU64LE_eq_elfReloc, ElfReloc.readU64LE_writeU64LE_self _ _ _ h]

theorem write64_frame {b : ByteArray} {i : Nat} {x : UInt64} {r : View} (y : UInt64)
    (h : ((cell64 i x).sep r).holds b) :
    ((cell64 i y).sep r).holds (write64 b i y) := by
  refine ⟨h.1, ⟨by rw [write64_size]; exact h.2.1.1, read64_write64 _ _ _ h.2.1.1⟩,
    r.transport (write64_size ..) ?_ h.2.2⟩
  exact fun j hj => write64_outside _ _ (fun hi => h.1 j hi hj)

#trjitt_verify_axioms write64_frame
end Trjitt.Decompile
