import Trjitt.Tactics.FrameSpec

/-!
# Emitted bytes at their place in the final buffer
-/

namespace Trjitt.Backend.X64Proofs

open Trjitt.Tactics.FrameSpec

/-- Single-source code placement predicate: the exact bytes appended by transforming `b` into `b'`
    reside verbatim at byte offset `off` inside the host image `buf`. Works identically before
    fixup resolution (`IsPrefix`), after `applyX64Rel32Fixups`, and at remapped offsets after
    `finalizeX64CodeBuf` `rel8` branch relaxation. -/
def EmittedAt (b b' : CodeBuf) (buf : ByteArray) (off : Nat) : Prop :=
  b.bytes.size ≤ b'.bytes.size ∧
  off + (b'.bytes.size - b.bytes.size) ≤ buf.size ∧
  ∀ i, i < b'.bytes.size - b.bytes.size →
    buf.get! (off + i) = b'.bytes.get! (b.bytes.size + i)

theorem emittedAt_split {b b1 b2 : CodeBuf} {buf : ByteArray} {off : Nat}
    (hle1 : b.bytes.size ≤ b1.bytes.size)
    (hpre12 : CodeBuf.IsPrefix b1.bytes b2.bytes)
    (hem : EmittedAt b b2 buf off) :
    EmittedAt b b1 buf off ∧ EmittedAt b1 b2 buf (off + (b1.bytes.size - b.bytes.size)) := by
  have hle2 : b1.bytes.size ≤ b2.bytes.size := hpre12.1
  refine ⟨⟨hle1, by have := hem.2.1; omega, fun i hi => ?_⟩,
          ⟨hle2, by have := hem.2.1; omega, fun i hi => ?_⟩⟩
  · rw [hem.2.2 i (by omega), hpre12.2 (b.bytes.size + i) (by omega)]
  · have hidx : off + (b1.bytes.size - b.bytes.size) + i = off + ((b1.bytes.size - b.bytes.size) + i) := by omega
    have hidx2 : b.bytes.size + ((b1.bytes.size - b.bytes.size) + i) = b1.bytes.size + i := by omega
    rw [hidx, hem.2.2 _ (by omega), hidx2]

end Trjitt.Backend.X64Proofs
