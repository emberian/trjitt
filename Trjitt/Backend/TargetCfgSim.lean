import Trjitt.Backend.IndexedWinGuard
import Trjitt.Backend.WindowEdges
import Trjitt.Backend.LoopSuperblock
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedSem
import Trjitt.Backend.MachPlan
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.ColdOp
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit
import Trjitt.Tactics.FrameSpec

/-!
# Target-Independent Disjoint-Fixup Algebra & `MachPlan` Simulation Lifter (`Trjitt.Backend.TargetCfgSim`)

Shared zero-sin (`0 sorry`, `0 axiom`, `0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool`,
strictly `[propext, Classical.choice, Quot.sound]`, gated by `#trjitt_verify_axioms`) verification
foundation consumed by BOTH `Trjitt.Backend.Arm64Proofs` and `Trjitt.Backend.X64Proofs`:

1. **Linear Disjoint Fixup-Array Patching Algebra (`foldFixupsU32`, `FixupListDisjoint`, `CodeBufFixupsWf`, `CodeBufExtends`):**
   - Models append-only emission (`CodeBufFixupsWf`: strictly increasing 4-byte non-overlapping
     `patchOff`s inside `bytes.size`; `CodeBufExtends`: byte-prefix + fixup-prefix with new fixups
     starting at `≥ b₁.bytes.size`).
   - Proves `O(1)` zero-heartbeat `SliceAt` preservation for every pure instruction span AND
     exact patched-word `SliceAt` / `readU32LE` / `readI32LE` lookup across arbitrary pairwise-disjoint
     fixup arrays — including `orig`-dependent ARMv8-A fixups (`cond`/`rt`/`rd` preservation).
   - Specializes directly onto production `Arm64Emit.applyArm64Fixups` (including `LNSym.fetch_inst`
     and `ProgramLoadedAt` bridges) and production `X64Emit.applyX64Rel32Fixups` (including
     `ZellicX86Sim.BytesAt` and `[opcode ++ rel32]` instruction slices).
2. **Concrete `packedIrSemantics` Dischargers & Coalesced Block CU Algebra:**
   - Discharges `PackedSegmentSimSpec.step_valid` ONCE for concrete `packedIrSemantics`
     (`{ step := stepPackedIr }`) via `stepPackedIr_preserves_valid`, and specializes
     `PackedSegmentSimSpec.dichotomy` to `packedSegmentSim_whole_run` with zero `cu ≤ 0` boilerplate.
   - Proves the exact `Int64` coalesced block CU pre-deduction, variable-CU macro delta refund,
     `FaultDesc` trap refund, OOC header refund restore, fast-path no-OOC guarantee, and pure-OOC
     branchless `halt_pc` formula ONCE for both targets.
3. **Reusable Simulation Combinators (`PerSlotSimSpec`, `CoalescedBlockSimSpec`, `MachPlanTargetSimSpec`):**
   - Inducts ONCE over `PackedUnitPath` in `CoalescedBlockSimSpec.path_sound`.
   - Cleanly separates:
     (a) `cu ≥ blockMaxCu` fast-path native execution (`fastStateRel blk remRefund st ms`, with
         `hostCu = guestCu - remRefund` and mid-block window-miss deopt transition), and
     (b) `cu < blockMaxCu` / memory-miss / mid-macro fault / mid-block `callx` cold-stepper
         execution (`coldStateRel st0 st ms`, 1-by-1 `ColdOp64` / slow interpreter stepping to
         `haltRel`, next block entry, or deopt resume back to fast path).
-/

namespace Trjitt.Backend.TargetCfgSim

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.ColdOp
open Trjitt.Tactics.FrameSpec
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.X64Encoder

/-! ## Part 1: Linear Disjoint Fixup-Array Patching Algebra -/

section DisjointFixups

/-- Canonical 4-byte fixup record stored in `CodeBuf.fixups`: `(patchByteOff, targetId, kind)`. -/
abbrev Fixup := UInt32 × UInt32 × UInt8

/-- Byte interval `[off, off + len)` is disjoint from the 4-byte fixup slot `[patchPos, patchPos + 4)`. -/
def FixupSlotDisjoint (off len patchPos : Nat) : Prop :=
  off + len ≤ patchPos ∨ patchPos + 4 ≤ off

/-- Byte interval `[off, off + len)` is disjoint from every 4-byte fixup slot in `fs`. -/
def FixupDisjointFromSlice (fs : List Fixup) (off len : Nat) : Prop :=
  ∀ f ∈ fs, FixupSlotDisjoint off len f.1.toNat

/-- Every pair of distinct entries in `fs` occupies non-overlapping 4-byte intervals. -/
def FixupListDisjoint (fs : List Fixup) : Prop :=
  fs.Pairwise (fun f g => f.1.toNat + 4 ≤ g.1.toNat ∨ g.1.toNat + 4 ≤ f.1.toNat)

/-- Append-only strictly ordered 4-byte fixup sequence (`off_i + 4 ≤ off_{i+1}`). -/
def FixupListSorted (fs : List Fixup) : Prop :=
  fs.Pairwise (fun f g => f.1.toNat + 4 ≤ g.1.toNat)

theorem FixupListSorted.toDisjoint {fs : List Fixup} (h : FixupListSorted fs) :
    FixupListDisjoint fs :=
  h.imp (fun hlt => Or.inl hlt)

theorem FixupListDisjoint.nodup {fs : List Fixup} (h : FixupListDisjoint fs) : fs.Nodup :=
  h.imp (fun {a b} hab heq => by subst heq; omega)

theorem FixupListDisjoint.other_disjoint {fs : List Fixup} (h : FixupListDisjoint fs)
    {f g : Fixup} (hf : f ∈ fs) (hg : g ∈ fs) (hne : g ≠ f) :
    g.1.toNat + 4 ≤ f.1.toNat ∨ f.1.toNat + 4 ≤ g.1.toNat := by
  induction h with
  | nil => cases hf
  | @cons a rest hhead htail ih =>
    rcases List.mem_cons.mp hf with rfl | hf'
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact absurd rfl hne
      · exact (hhead g hg').symm
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact hhead f hf'
      · exact ih hf' hg'

theorem FixupListDisjoint.eq_of_patchOff_eq {fs : List Fixup} (h : FixupListDisjoint fs)
    {f g : Fixup} (hf : f ∈ fs) (hg : g ∈ fs) (hoff : f.1 = g.1) : f = g := by
  by_cases hne : g = f
  · exact hne.symm
  · have hd := h.other_disjoint hf hg hne
    rw [hoff] at hd
    omega

theorem FixupListSorted.append {fs₁ fs₂ : List Fixup}
    (h1 : FixupListSorted fs₁) (h2 : FixupListSorted fs₂)
    (hcross : ∀ f ∈ fs₁, ∀ g ∈ fs₂, f.1.toNat + 4 ≤ g.1.toNat) :
    FixupListSorted (fs₁ ++ fs₂) :=
  List.pairwise_append.mpr ⟨h1, h2, hcross⟩

theorem FixupListSorted.concat {fs : List Fixup} {g : Fixup}
    (h : FixupListSorted fs) (hbound : ∀ f ∈ fs, f.1.toNat + 4 ≤ g.1.toNat) :
    FixupListSorted (fs ++ [g]) :=
  h.append (List.pairwise_singleton _ g) (fun f hf x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact hbound f hf)

/-! ### 1.1 Append-Only `CodeBuf` Invariants (`CodeBufFixupsWf`, `CodeBufExtends`) -/

/-- Append-only emission well-formedness on a `CodeBuf`:
    1. Every recorded fixup's 4-byte slot lies in bounds (`f.1.toNat + 4 ≤ b.bytes.size`).
    2. Fixup patch offsets are strictly increasing with non-overlapping 4-byte slots. -/
structure CodeBufFixupsWf (b : CodeBuf) : Prop where
  inBounds : ∀ f ∈ b.fixups.toList, f.1.toNat + 4 ≤ b.bytes.size
  sorted   : FixupListSorted b.fixups.toList

theorem CodeBufFixupsWf.toDisjoint {b : CodeBuf} (h : CodeBufFixupsWf b) :
    FixupListDisjoint b.fixups.toList :=
  h.sorted.toDisjoint

theorem CodeBufFixupsWf.emptyWithCapacity (byteCap pcCap fixupCap : Nat) :
    CodeBufFixupsWf (CodeBuf.emptyWithCapacity byteCap pcCap fixupCap) := by
  have hempty : (CodeBuf.emptyWithCapacity byteCap pcCap fixupCap).fixups.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [Array.length_toList]
    change (CodeBuf.emptyWithCapacity byteCap pcCap fixupCap).fixupCount = 0
    rw [CodeBuf.fixupCount_eq]
    change (0 : Nat) / 9 = 0
    decide
  constructor
  · rw [hempty]; simp
  · rw [hempty]; exact List.Pairwise.nil

theorem CodeBufFixupsWf.empty : CodeBufFixupsWf ({} : CodeBuf) :=
  CodeBufFixupsWf.emptyWithCapacity 0 0 0

theorem CodeBufFixupsWf.of_appendBytes {b b' : CodeBuf} (h : CodeBufFixupsWf b)
    (hfix : b'.fixups = b.fixups) (hsz : b.bytes.size ≤ b'.bytes.size) :
    CodeBufFixupsWf b' where
  inBounds := fun f hf => by rw [hfix] at hf; exact Nat.le_trans (h.inBounds f hf) hsz
  sorted   := by rw [hfix]; exact h.sorted

theorem CodeBufFixupsWf.of_pushFixup {b b' : CodeBuf} (h : CodeBufFixupsWf b)
    (patchOff targetId : UInt32) (kind : UInt8)
    (hfix : b'.fixups = b.fixups.push (patchOff, targetId, kind))
    (hge : b.bytes.size ≤ patchOff.toNat)
    (hsz : patchOff.toNat + 4 ≤ b'.bytes.size) :
    CodeBufFixupsWf b' where
  inBounds := fun f hf => by
    rw [hfix, Array.toList_push, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf0 | rfl
    · have := h.inBounds f hf0; omega
    · exact hsz
  sorted := by
    rw [hfix, Array.toList_push]
    exact h.sorted.concat (fun f hf => Nat.le_trans (h.inBounds f hf) hge)

theorem CodeBufFixupsWf.emitU8 {b : CodeBuf} (h : CodeBufFixupsWf b) (v : UInt8) :
    CodeBufFixupsWf (b.emitU8 v) :=
  h.of_appendBytes rfl (CodeBuf.isPrefix_emitU8 b v).1

theorem CodeBufFixupsWf.emitU16LE {b : CodeBuf} (h : CodeBufFixupsWf b) (v : UInt16) :
    CodeBufFixupsWf (b.emitU16LE v) :=
  h.of_appendBytes rfl (CodeBuf.isPrefix_emitU16LE b v).1

theorem CodeBufFixupsWf.emitU32LE {b : CodeBuf} (h : CodeBufFixupsWf b) (v : UInt32) :
    CodeBufFixupsWf (b.emitU32LE v) :=
  h.of_appendBytes rfl (CodeBuf.isPrefix_emitU32LE b v).1

theorem CodeBufFixupsWf.emitI32LE {b : CodeBuf} (h : CodeBufFixupsWf b) (v : Int32) :
    CodeBufFixupsWf (b.emitI32LE v) :=
  h.of_appendBytes rfl (CodeBuf.isPrefix_emitI32LE b v).1

theorem CodeBufFixupsWf.emitArm64Word {b : CodeBuf} (h : CodeBufFixupsWf b) (w : BitVec 32) :
    CodeBufFixupsWf (b.emitArm64Word w) :=
  h.emitU32LE (UInt32.ofBitVec w)

theorem CodeBufFixupsWf.emitArm64Words {b : CodeBuf} (h : CodeBufFixupsWf b) (ws : List (BitVec 32)) :
    CodeBufFixupsWf (b.emitArm64Words ws) := by
  induction ws generalizing b with
  | nil => exact h
  | cons w ws ih => exact ih (h.emitArm64Word w)

theorem CodeBufFixupsWf.emitBytes {b : CodeBuf} (h : CodeBufFixupsWf b) (bs : List UInt8) :
    CodeBufFixupsWf (b.emitBytes bs) :=
  h.of_appendBytes rfl (CodeBuf.isPrefix_emitBytes b bs).1

theorem isPrefix_byteArray_append (a b : ByteArray) : CodeBuf.IsPrefix a (a ++ b) := by
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  refine ⟨by omega, fun i hi => ?_⟩
  have hi' : i < (a ++ b).size := by omega
  change (a ++ b).data[i]! = a.data[i]!
  rw [getElem!_pos _ i hi', getElem!_pos _ i hi]
  exact ByteArray.getElem_append_left hi

theorem sliceAt_byteArray_append_right (a b : ByteArray) :
    CodeBuf.SliceAt (a ++ b) a.size b.data.toList := by
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  refine ⟨by simp [hsz], fun i hi => ?_⟩
  have hi' : i < b.size := by simpa using hi
  have hlt : a.size + i < (a ++ b).size := by omega
  change (a ++ b).data[a.size + i]! = b.data.toList[i]
  rw [getElem!_pos _ (a.size + i) hlt, Array.getElem_toList]
  have hge : a.size ≤ a.size + i := Nat.le_add_right a.size i
  have hr : (a ++ b)[a.size + i]'hlt = b[a.size + i - a.size]'(by omega) :=
    ByteArray.getElem_append_right hge
  simp only [Nat.add_sub_cancel_left] at hr
  exact hr

theorem CodeBufFixupsWf.emitByteArray {b : CodeBuf} (h : CodeBufFixupsWf b) (ba : ByteArray) :
    CodeBufFixupsWf (b.emitByteArray ba) :=
  h.of_appendBytes rfl (isPrefix_byteArray_append b.bytes ba).1

/-- Appending an 8-byte little-endian `ColdOp64` word onto a bytecode pool is prefix-monotone. -/
theorem isPrefix_pushU64LE (ba : ByteArray) (v : UInt64) :
    CodeBuf.IsPrefix ba (pushU64LE ba v) := by
  unfold pushU64LE
  exact (((((((CodeBuf.isPrefix_push _ _).trans (CodeBuf.isPrefix_push _ _)).trans
    (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)).trans
    (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)).trans
    (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)

/-- Appending one block's `ColdOp64` OOC words preserves all earlier pool entries byte-for-byte. -/
theorem isPrefix_appendColdOocPool (pool : ByteArray) (ir : PackedIrProg) (startPc endPc : Nat) :
    CodeBuf.IsPrefix pool (appendColdOocPool pool ir startPc endPc) := by
  unfold appendColdOocPool
  suffices ∀ (fuel : Nat) (acc : ByteArray) (pc : Nat),
      CodeBuf.IsPrefix acc (appendColdOocPool.go ir endPc acc pc fuel) from
    this (endPc - startPc + 1) pool startPc
  intro fuel
  induction fuel with
  | zero => intro acc pc; exact isPrefix_pushU64LE acc 0
  | succ f ih =>
    intro acc pc
    unfold appendColdOocPool.go
    split
    · exact isPrefix_pushU64LE acc 0
    · split
      · exact isPrefix_pushU64LE acc 0
      · dsimp only
        split
        · exact isPrefix_pushU64LE acc 0
        · split
          · exact (isPrefix_pushU64LE acc _).trans (ih _ _)
          · exact ((isPrefix_pushU64LE acc _).trans (isPrefix_pushU64LE _ _)).trans (ih _ _)
          · exact isPrefix_pushU64LE acc 0

/-- Appending one slice's `ColdOp64` deopt words preserves all earlier pool entries byte-for-byte. -/
theorem isPrefix_appendColdDeoptPool (pool : ByteArray) (ir : PackedIrProg) (startPc endPc : Nat) :
    CodeBuf.IsPrefix pool (appendColdDeoptPool pool ir startPc endPc) := by
  unfold appendColdDeoptPool
  suffices ∀ (fuel : Nat) (acc : ByteArray) (pc : Nat),
      CodeBuf.IsPrefix acc (appendColdDeoptPool.go ir endPc acc pc fuel) from
    this (endPc - startPc + 1) pool startPc
  intro fuel
  induction fuel with
  | zero => intro acc pc; exact isPrefix_pushU64LE acc 0
  | succ f ih =>
    intro acc pc
    unfold appendColdDeoptPool.go
    split
    · exact isPrefix_pushU64LE acc 0
    · split
      · exact isPrefix_pushU64LE acc 0
      · dsimp only
        split
        · exact isPrefix_pushU64LE acc 0
        · split
          · exact (isPrefix_pushU64LE acc _).trans (ih _ _)
          · exact ((isPrefix_pushU64LE acc _).trans (isPrefix_pushU64LE _ _)).trans (ih _ _)
          · exact isPrefix_pushU64LE acc 0

theorem CodeBufFixupsWf.markPc {b : CodeBuf} (h : CodeBufFixupsWf b) (pc : Nat) :
    CodeBufFixupsWf (b.markPc pc) := by
  unfold CodeBuf.markPc
  split <;> exact h.of_appendBytes rfl (Nat.le_refl _)

private theorem toUInt32_toNat_of_lt {n : Nat} (hn : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem CodeBufFixupsWf.emitRel32Fixup {b : CodeBuf} (h : CodeBufFixupsWf b)
    (targetId : UInt32) (kind : UInt8 := 0) (hsize : b.bytes.size < 2 ^ 32) :
    CodeBufFixupsWf (b.emitRel32Fixup targetId kind) := by
  have hpo : b.bytes.size.toUInt32.toNat = b.bytes.size := toUInt32_toNat_of_lt hsize
  have hsz : (b.emitRel32Fixup targetId kind).bytes.size = b.bytes.size + 4 := by
    simp [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, ByteArray.size_push, Nat.add_assoc]
  exact h.of_pushFixup b.bytes.size.toUInt32 targetId kind
    (CodeBuf.toArray_pushFixup b.fixupData _ _ _) (by omega) (by omega)

theorem CodeBufFixupsWf.emitFixupWord {b : CodeBuf} (h : CodeBufFixupsWf b)
    (w : BitVec 32) (targetId : UInt32) (kind : UInt8) (hsize : b.bytes.size < 2 ^ 32) :
    CodeBufFixupsWf (Arm64Emit.emitFixupWord b w targetId kind) := by
  have hpo : b.bytes.size.toUInt32.toNat = b.bytes.size := toUInt32_toNat_of_lt hsize
  have hsz : (Arm64Emit.emitFixupWord b w targetId kind).bytes.size = b.bytes.size + 4 :=
    Arm64Emit.emitFixupWord_size b w targetId kind
  exact h.of_pushFixup b.bytes.size.toUInt32 targetId kind
    (CodeBuf.toArray_pushFixup b.fixupData _ _ _) (by omega) (by omega)

/-- Append-only monotonicity relation between an intermediate `CodeBuf` `b₁` and a later `b₂`:
    - `b₁.bytes` is a byte-for-byte prefix of `b₂.bytes`;
    - `b₁.fixups` is a prefix of `b₂.fixups`;
    - every fixup appended after `b₁` begins at or past `b₁.bytes.size`. -/
structure CodeBufExtends (b₁ b₂ : CodeBuf) : Prop where
  bytesPrefix  : CodeBuf.IsPrefix b₁.bytes b₂.bytes
  fixupsPrefix : ∃ tail, b₂.fixups.toList = b₁.fixups.toList ++ tail ∧
                   ∀ f ∈ tail, b₁.bytes.size ≤ f.1.toNat

theorem CodeBufExtends.refl (b : CodeBuf) : CodeBufExtends b b where
  bytesPrefix  := CodeBuf.IsPrefix.refl b.bytes
  fixupsPrefix := ⟨[], by simp, fun _ h => by cases h⟩

theorem CodeBufExtends.trans {b₁ b₂ b₃ : CodeBuf}
    (h12 : CodeBufExtends b₁ b₂) (h23 : CodeBufExtends b₂ b₃) :
    CodeBufExtends b₁ b₃ where
  bytesPrefix  := h12.bytesPrefix.trans h23.bytesPrefix
  fixupsPrefix := by
    obtain ⟨t1, ht1, hb1⟩ := h12.fixupsPrefix
    obtain ⟨t2, ht2, hb2⟩ := h23.fixupsPrefix
    refine ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc], fun f hf => ?_⟩
    rcases List.mem_append.mp hf with h1 | h2
    · exact hb1 f h1
    · exact Nat.le_trans h12.bytesPrefix.1 (hb2 f h2)

theorem CodeBufExtends.of_appendBytes {b₁ b₂ : CodeBuf}
    (hpre : CodeBuf.IsPrefix b₁.bytes b₂.bytes) (hfix : b₂.fixups = b₁.fixups) :
    CodeBufExtends b₁ b₂ where
  bytesPrefix  := hpre
  fixupsPrefix := ⟨[], by rw [hfix, List.append_nil], fun _ h => by cases h⟩

theorem CodeBufExtends.of_pushFixup {b₁ b₂ : CodeBuf}
    (hpre : CodeBuf.IsPrefix b₁.bytes b₂.bytes)
    (patchOff targetId : UInt32) (kind : UInt8)
    (hfix : b₂.fixups = b₁.fixups.push (patchOff, targetId, kind))
    (hge : b₁.bytes.size ≤ patchOff.toNat) :
    CodeBufExtends b₁ b₂ where
  bytesPrefix  := hpre
  fixupsPrefix := ⟨[(patchOff, targetId, kind)], by rw [hfix, Array.toList_push],
    fun f hf => by rw [List.mem_singleton] at hf; subst hf; exact hge⟩

theorem CodeBufExtends.emitU8 (b : CodeBuf) (v : UInt8) : CodeBufExtends b (b.emitU8 v) :=
  CodeBufExtends.of_appendBytes (CodeBuf.isPrefix_emitU8 b v) rfl

theorem CodeBufExtends.emitU16LE (b : CodeBuf) (v : UInt16) : CodeBufExtends b (b.emitU16LE v) :=
  CodeBufExtends.of_appendBytes (CodeBuf.isPrefix_emitU16LE b v) rfl

theorem CodeBufExtends.emitU32LE (b : CodeBuf) (v : UInt32) : CodeBufExtends b (b.emitU32LE v) :=
  CodeBufExtends.of_appendBytes (CodeBuf.isPrefix_emitU32LE b v) rfl

theorem CodeBufExtends.emitI32LE (b : CodeBuf) (v : Int32) : CodeBufExtends b (b.emitI32LE v) :=
  CodeBufExtends.of_appendBytes (CodeBuf.isPrefix_emitI32LE b v) rfl

theorem CodeBufExtends.emitArm64Word (b : CodeBuf) (w : BitVec 32) :
    CodeBufExtends b (b.emitArm64Word w) :=
  CodeBufExtends.emitU32LE b (UInt32.ofBitVec w)

theorem CodeBufExtends.emitArm64Words (b : CodeBuf) (ws : List (BitVec 32)) :
    CodeBufExtends b (b.emitArm64Words ws) := by
  induction ws generalizing b with
  | nil => exact CodeBufExtends.refl b
  | cons w ws ih => exact (CodeBufExtends.emitArm64Word b w).trans (ih _)

theorem CodeBufExtends.emitBytes (b : CodeBuf) (bs : List UInt8) :
    CodeBufExtends b (b.emitBytes bs) :=
  CodeBufExtends.of_appendBytes (CodeBuf.isPrefix_emitBytes b bs) rfl

theorem CodeBufExtends.emitByteArray (b : CodeBuf) (ba : ByteArray) :
    CodeBufExtends b (b.emitByteArray ba) :=
  CodeBufExtends.of_appendBytes (isPrefix_byteArray_append b.bytes ba) rfl

theorem CodeBufExtends.markPc (b : CodeBuf) (pc : Nat) :
    CodeBufExtends b (b.markPc pc) := by
  unfold CodeBuf.markPc
  split <;> exact CodeBufExtends.of_appendBytes (CodeBuf.IsPrefix.refl _) rfl

theorem CodeBufExtends.emitRel32Fixup (b : CodeBuf) (targetId : UInt32) (kind : UInt8 := 0)
    (hsize : b.bytes.size < 2 ^ 32) :
    CodeBufExtends b (b.emitRel32Fixup targetId kind) :=
  CodeBufExtends.of_pushFixup (CodeBuf.isPrefix_emitRel32Fixup b targetId kind)
    b.bytes.size.toUInt32 targetId kind
    (CodeBuf.toArray_pushFixup b.fixupData _ _ _) (by rw [toUInt32_toNat_of_lt hsize]; exact Nat.le_refl _)

theorem CodeBufExtends.emitFixupWord (b : CodeBuf) (w : BitVec 32) (targetId : UInt32) (kind : UInt8)
    (hsize : b.bytes.size < 2 ^ 32) :
    CodeBufExtends b (Arm64Emit.emitFixupWord b w targetId kind) :=
  CodeBufExtends.of_pushFixup (CodeBuf.isPrefix_emitU32LE _ (UInt32.ofBitVec w))
    b.bytes.size.toUInt32 targetId kind
    (CodeBuf.toArray_pushFixup b.fixupData _ _ _) (by rw [toUInt32_toNat_of_lt hsize]; exact Nat.le_refl _)

theorem CodeBufExtends.mem_fixups {b₁ b₂ : CodeBuf} (hext : CodeBufExtends b₁ b₂)
    {f : Fixup} (hf : f ∈ b₁.fixups.toList) : f ∈ b₂.fixups.toList := by
  obtain ⟨tail, htail, _⟩ := hext.fixupsPrefix
  rw [htail]
  exact List.mem_append_left tail hf

theorem CodeBufExtends.readU32LE_eq {b₁ b₂ : CodeBuf} (hext : CodeBufExtends b₁ b₂)
    {pos : Nat} (hbound : pos + 4 ≤ b₁.bytes.size) :
    Sbpf.readU32LE b₂.bytes pos = Sbpf.readU32LE b₁.bytes pos := by
  unfold Sbpf.readU32LE
  rw [hext.bytesPrefix.2 pos (by omega),
      hext.bytesPrefix.2 (pos + 1) (by omega),
      hext.bytesPrefix.2 (pos + 2) (by omega),
      hext.bytesPrefix.2 (pos + 3) (by omega)]

/-- **Automatic Pure-Span Fixup Disjointness:**
    Any pure (fixup-free) emission segment `[b₀ → b₁]` (`b₁.fixups = b₀.fixups`) followed by
    arbitrary append-only extension `CodeBufExtends b₁ cb` is AUTOMATICALLY disjoint from EVERY
    fixup in `cb.fixups`! -/
theorem CodeBufExtends.fixups_disjoint_pure_span {b₀ b₁ cb : CodeBuf}
    (hwf0 : CodeBufFixupsWf b₀)
    (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb)
    {off len : Nat} (hlo : b₀.bytes.size ≤ off) (hhi : off + len ≤ b₁.bytes.size) :
    FixupDisjointFromSlice cb.fixups.toList off len := by
  intro f hf
  obtain ⟨tail, htail, hge⟩ := hext.fixupsPrefix
  rw [htail, hfix] at hf
  rcases List.mem_append.mp hf with hpre | hpost
  · exact Or.inr (Nat.le_trans (hwf0.inBounds f hpre) hlo)
  · exact Or.inl (Nat.le_trans hhi (hge f hpost))

/-! ### 1.2 `SliceAt.append` & Generic `foldFixupsU32` Patching Algebra -/

/-- Concatenate two adjacent `CodeBuf.SliceAt` witnesses into one contiguous slice. -/
theorem sliceAt_append {buf : ByteArray} {off : Nat} {xs ys : List UInt8}
    (hx : CodeBuf.SliceAt buf off xs) (hy : CodeBuf.SliceAt buf (off + xs.length) ys) :
    CodeBuf.SliceAt buf off (xs ++ ys) := by
  refine ⟨by rw [List.length_append, ← Nat.add_assoc]; exact hy.1, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx.2 i hlt
  · have hge : xs.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hsub : i - xs.length < ys.length := by omega
    have heq : off + i = off + xs.length + (i - xs.length) := by omega
    rw [heq]; exact hy.2 (i - xs.length) hsub

/-- Patching a 4-byte slot `[patchPos, patchPos + 4)` leaves `readU32LE` at any disjoint 4-byte
    position `pos` completely unchanged. -/
theorem readU32LE_patchU32LE_disjoint (buf : ByteArray) (patchPos pos : Nat) (w : UInt32)
    (hdisj : pos + 4 ≤ patchPos ∨ patchPos + 4 ≤ pos) :
    Sbpf.readU32LE (CodeBuf.patchU32LE buf patchPos w) pos = Sbpf.readU32LE buf pos := by
  unfold Sbpf.readU32LE
  rw [CodeBuf.byteArray_get!_patchU32LE_ne buf patchPos pos w (by omega),
      CodeBuf.byteArray_get!_patchU32LE_ne buf patchPos (pos + 1) w (by omega),
      CodeBuf.byteArray_get!_patchU32LE_ne buf patchPos (pos + 2) w (by omega),
      CodeBuf.byteArray_get!_patchU32LE_ne buf patchPos (pos + 3) w (by omega)]

/-- Generic 4-byte little-endian fixup-array fold unifying both ARMv8-A `applyArm64Fixups`
    (which inspects the placeholder `orig` word for `cond`/`rt`/`rd`) and x86-64
    `applyX64Rel32Fixups` (which writes `disp.toUInt32` unconditionally). -/
def foldFixupsU32 (resolve : UInt32 → Fixup → Option UInt32) (buf : ByteArray)
    (fs : List Fixup) : ByteArray :=
  fs.foldl (fun bytes f =>
    match resolve (Sbpf.readU32LE bytes f.1.toNat) f with
    | some w => CodeBuf.patchU32LE bytes f.1.toNat w
    | none   => bytes) buf

theorem foldFixupsU32_size (resolve : UInt32 → Fixup → Option UInt32)
    (fs : List Fixup) (buf : ByteArray) :
    (foldFixupsU32 resolve buf fs).size = buf.size := by
  induction fs generalizing buf with
  | nil => rfl
  | cons f rest ih =>
    unfold foldFixupsU32
    dsimp only [List.foldl]
    cases resolve (Sbpf.readU32LE buf f.1.toNat) f with
    | none   => exact ih buf
    | some w =>
      dsimp only
      change (foldFixupsU32 resolve (CodeBuf.patchU32LE buf f.1.toNat w) rest).size = buf.size
      rw [ih, CodeBuf.patchU32LE_size]

theorem foldFixupsU32_get!_disjoint (resolve : UInt32 → Fixup → Option UInt32)
    (fs : List Fixup) (buf : ByteArray) (i : Nat)
    (hdisj : ∀ f ∈ fs, i < f.1.toNat ∨ f.1.toNat + 4 ≤ i) :
    (foldFixupsU32 resolve buf fs).get! i = buf.get! i := by
  induction fs generalizing buf with
  | nil => rfl
  | cons f rest ih =>
    unfold foldFixupsU32
    dsimp only [List.foldl]
    have hhead := hdisj f (List.mem_cons_self ..)
    have htail : ∀ g ∈ rest, i < g.1.toNat ∨ g.1.toNat + 4 ≤ i :=
      fun g hg => hdisj g (List.mem_cons_of_mem _ hg)
    cases resolve (Sbpf.readU32LE buf f.1.toNat) f with
    | none   => exact ih buf htail
    | some w =>
      dsimp only
      change (foldFixupsU32 resolve (CodeBuf.patchU32LE buf f.1.toNat w) rest).get! i = buf.get! i
      rw [ih _ htail, CodeBuf.byteArray_get!_patchU32LE_ne buf f.1.toNat i w hhead]

/-- **Universal Disjoint-Slice Preservation Across `foldFixupsU32`:**
    Any `SliceAt buf off slice` disjoint from all 4-byte fixup slots in `fs` survives
    `foldFixupsU32` byte-for-byte intact! -/
theorem foldFixupsU32_sliceAt_disjoint (resolve : UInt32 → Fixup → Option UInt32)
    (fs : List Fixup) (buf : ByteArray) (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt buf off slice)
    (hdisj : FixupDisjointFromSlice fs off slice.length) :
    CodeBuf.SliceAt (foldFixupsU32 resolve buf fs) off slice := by
  refine ⟨by rw [foldFixupsU32_size]; exact hs.1, fun i hi => ?_⟩
  rw [foldFixupsU32_get!_disjoint resolve fs buf (off + i) (fun f hf => by
    have := hdisj f hf
    dsimp only [FixupSlotDisjoint] at this
    omega)]
  exact hs.2 i hi

theorem foldFixupsU32_readU32LE_disjoint (resolve : UInt32 → Fixup → Option UInt32)
    (fs : List Fixup) (buf : ByteArray) (pos : Nat)
    (hdisj : FixupDisjointFromSlice fs pos 4) :
    Sbpf.readU32LE (foldFixupsU32 resolve buf fs) pos = Sbpf.readU32LE buf pos := by
  unfold Sbpf.readU32LE
  have hbyte : ∀ k < 4, (foldFixupsU32 resolve buf fs).get! (pos + k) = buf.get! (pos + k) :=
    fun k hk => foldFixupsU32_get!_disjoint resolve fs buf (pos + k) (fun f hf => by
      have := hdisj f hf; dsimp only [FixupSlotDisjoint] at this; omega)
  rw [show pos = pos + 0 from rfl, hbyte 0 (by decide), hbyte 1 (by decide),
      hbyte 2 (by decide), hbyte 3 (by decide)]

/-- **Universal `O(1)` Patched-Word Slice Recovery (`foldFixupsU32_sliceAt_hit`):**
    Under pairwise-disjoint fixups `FixupListDisjoint fs`, every fixup `f ∈ fs` resolving
    `resolve (readU32LE buf f.1.toNat) f = some w` installs `CodeBuf.u32LEBytes w` verbatim at
    `f.1.toNat` in the finalized `ByteArray` — handling BOTH `orig`-dependent ARMv8-A fixups
    and `rel32` x86-64 fixups in one theorem! -/
theorem foldFixupsU32_sliceAt_hit (resolve : UInt32 → Fixup → Option UInt32) :
    ∀ (fs : List Fixup) (buf : ByteArray) (f : Fixup) (w : UInt32),
      FixupListDisjoint fs →
      f ∈ fs →
      f.1.toNat + 4 ≤ buf.size →
      resolve (Sbpf.readU32LE buf f.1.toNat) f = some w →
      CodeBuf.SliceAt (foldFixupsU32 resolve buf fs) f.1.toNat (CodeBuf.u32LEBytes w)
  | [], _, _, _, _, hmem, _, _ => by cases hmem
  | g :: rest, buf, f, w, hdisj, hmem, hbound, hres => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
    dsimp only [foldFixupsU32, List.foldl]
    by_cases hgf : g = f
    · subst hgf
      rw [hres]
      have hs : CodeBuf.SliceAt (CodeBuf.patchU32LE buf g.1.toNat w) g.1.toNat (CodeBuf.u32LEBytes w) :=
        CodeBuf.sliceAt_patchU32LE_self buf g.1.toNat w hbound
      exact foldFixupsU32_sliceAt_disjoint resolve rest _ g.1.toNat (CodeBuf.u32LEBytes w) hs
        (fun h hh => by simpa [FixupSlotDisjoint, CodeBuf.u32LEBytes] using hhead h hh)
    · have hfRest : f ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hgf
        · exact hr
      have hdisjGF : f.1.toNat + 4 ≤ g.1.toNat ∨ g.1.toNat + 4 ≤ f.1.toNat := (hhead f hfRest).symm
      cases hrg : resolve (Sbpf.readU32LE buf g.1.toNat) g with
      | none =>
        exact foldFixupsU32_sliceAt_hit resolve rest buf f w htail hfRest hbound hres
      | some wg =>
        have hbound' : f.1.toNat + 4 ≤ (CodeBuf.patchU32LE buf g.1.toNat wg).size := by
          rw [CodeBuf.patchU32LE_size]; exact hbound
        have hres' : resolve (Sbpf.readU32LE (CodeBuf.patchU32LE buf g.1.toNat wg) f.1.toNat) f = some w := by
          rw [readU32LE_patchU32LE_disjoint buf g.1.toNat f.1.toNat wg hdisjGF]; exact hres
        exact foldFixupsU32_sliceAt_hit resolve rest (CodeBuf.patchU32LE buf g.1.toNat wg) f w
          htail hfRest hbound' hres'

theorem foldFixupsU32_readU32LE_hit (resolve : UInt32 → Fixup → Option UInt32)
    {fs : List Fixup} {buf : ByteArray} {f : Fixup} {w : UInt32}
    (hdisj : FixupListDisjoint fs) (hmem : f ∈ fs) (hbound : f.1.toNat + 4 ≤ buf.size)
    (hres : resolve (Sbpf.readU32LE buf f.1.toNat) f = some w) :
    Sbpf.readU32LE (foldFixupsU32 resolve buf fs) f.1.toNat = w :=
  CodeBuf.readU32LE_of_sliceAt (foldFixupsU32_sliceAt_hit resolve fs buf f w hdisj hmem hbound hres)

theorem foldFixupsU32_readI32LE_hit (resolve : UInt32 → Fixup → Option UInt32)
    {fs : List Fixup} {buf : ByteArray} {f : Fixup} {disp : Int32}
    (hdisj : FixupListDisjoint fs) (hmem : f ∈ fs) (hbound : f.1.toNat + 4 ≤ buf.size)
    (hres : resolve (Sbpf.readU32LE buf f.1.toNat) f = some disp.toUInt32) :
    CodeBuf.readI32LE (foldFixupsU32 resolve buf fs) f.1.toNat = disp := by
  unfold CodeBuf.readI32LE
  rw [foldFixupsU32_readU32LE_hit resolve hdisj hmem hbound hres]

/-- **Zero-Boilerplate Pure-Span Survival Across `foldFixupsU32`:**
    Combines `CodeBufFixupsWf b₀`, `b₁.fixups = b₀.fixups`, `SliceAt b₁.bytes off slice`, and
    `CodeBufExtends b₁ cb` directly into `SliceAt (foldFixupsU32 resolve cb.bytes cb.fixups.toList) off slice`! -/
theorem foldFixupsU32_sliceAt_of_pure_span (resolve : UInt32 → Fixup → Option UInt32)
    {b₀ b₁ cb : CodeBuf} (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb) {off : Nat} {slice : List UInt8}
    (hlo : b₀.bytes.size ≤ off) (hs : CodeBuf.SliceAt b₁.bytes off slice) :
    CodeBuf.SliceAt (foldFixupsU32 resolve cb.bytes cb.fixups.toList) off slice :=
  foldFixupsU32_sliceAt_disjoint resolve cb.fixups.toList cb.bytes off slice
    (CodeBuf.sliceAt_mono hext.bytesPrefix hs)
    (hext.fixups_disjoint_pure_span hwf0 hfix hlo hs.1)

/-! ### 1.3 Direct Bridges to `Arm64Emit.applyArm64Fixups` & `LNSym` Fetch -/

/-- Target resolver capturing `Arm64Emit.applyArm64Fixups` verbatim. -/
@[inline] def arm64FixupResolver (bufSize : Nat) (offs : Array UInt32)
    (orig : UInt32) (f : Fixup) : Option UInt32 :=
  let pos := f.1.toNat
  if pos + 4 ≤ bufSize && f.2.1.toNat < offs.size then
    some (Arm64Emit.patchArm64Word orig f.2.2 pos offs[f.2.1.toNat]!.toNat)
  else
    none

private theorem applyArm64Fixups_foldl_eq (bufSize : Nat) (offs : Array UInt32) :
    ∀ (fs : List Fixup) (acc : ByteArray), acc.size = bufSize →
      fs.foldl (fun bytes (f : Fixup) =>
        let pos := f.1.toNat
        if pos + 4 ≤ bytes.size && f.2.1.toNat < offs.size then
          let tgtOff := offs[f.2.1.toNat]!.toNat
          let orig := Sbpf.readU32LE bytes pos
          let patched := Arm64Emit.patchArm64Word orig f.2.2 pos tgtOff
          CodeBuf.patchU32LE bytes pos patched
        else bytes) acc =
      foldFixupsU32 (arm64FixupResolver bufSize offs) acc fs
  | [], acc, _ => rfl
  | f :: rest, acc, hsz => by
    dsimp only [List.foldl, foldFixupsU32, arm64FixupResolver]
    rw [hsz]
    by_cases hcond : (f.1.toNat + 4 ≤ bufSize && f.2.1.toNat < offs.size) = true
    · simp only [hcond, ↓reduceIte]
      exact applyArm64Fixups_foldl_eq bufSize offs rest _ (by rw [CodeBuf.patchU32LE_size, hsz])
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact applyArm64Fixups_foldl_eq bufSize offs rest acc hsz

/-- Production `Arm64Emit.applyArm64Fixups` is definitionally equal to `foldFixupsU32 arm64FixupResolver`. -/
theorem applyArm64Fixups_eq_foldFixupsU32 (buf : CodeBuf) (offs : Array UInt32) :
    Arm64Emit.applyArm64Fixups buf offs =
      foldFixupsU32 (arm64FixupResolver buf.bytes.size offs) buf.bytes buf.fixups.toList := by
  unfold Arm64Emit.applyArm64Fixups
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  exact applyArm64Fixups_foldl_eq buf.bytes.size offs buf.fixups.toList buf.bytes rfl

theorem applyArm64Fixups_sliceAt_disjoint (buf : CodeBuf) (offs : Array UInt32)
    (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt buf.bytes off slice)
    (hdisj : FixupDisjointFromSlice buf.fixups.toList off slice.length) :
    CodeBuf.SliceAt (Arm64Emit.applyArm64Fixups buf offs) off slice := by
  rw [applyArm64Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_disjoint _ _ _ off slice hs hdisj

theorem applyArm64Fixups_sliceAt_of_pure_span {b₀ b₁ cb : CodeBuf} (offs : Array UInt32)
    (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb) {off : Nat} {slice : List UInt8}
    (hlo : b₀.bytes.size ≤ off) (hs : CodeBuf.SliceAt b₁.bytes off slice) :
    CodeBuf.SliceAt (Arm64Emit.applyArm64Fixups cb offs) off slice := by
  rw [applyArm64Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_of_pure_span _ hwf0 hfix hext hlo hs

/-- **ARMv8-A `O(1)` Patched-Word Slice Recovery:**
    Every fixup `(patchOff, targetId, kind)` in a well-formed `CodeBuf` resolves to its exact
    `patchArm64Word` bytes in `applyArm64Fixups buf offs`. -/
theorem applyArm64Fixups_sliceAt_hit {buf : CodeBuf} {offs : Array UInt32}
    {patchOff targetId : UInt32} {kind : UInt8}
    (hwf : CodeBufFixupsWf buf)
    (hmem : (patchOff, targetId, kind) ∈ buf.fixups.toList)
    (htgt : targetId.toNat < offs.size) :
    CodeBuf.SliceAt (Arm64Emit.applyArm64Fixups buf offs) patchOff.toNat
      (CodeBuf.u32LEBytes (Arm64Emit.patchArm64Word
        (Sbpf.readU32LE buf.bytes patchOff.toNat) kind patchOff.toNat offs[targetId.toNat]!.toNat)) := by
  have hbound := hwf.inBounds (patchOff, targetId, kind) hmem
  rw [applyArm64Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_hit _ buf.fixups.toList buf.bytes (patchOff, targetId, kind) _
    hwf.toDisjoint hmem hbound (by simp [arm64FixupResolver, hbound, htgt])

theorem applyArm64Fixups_readU32LE_hit {buf : CodeBuf} {offs : Array UInt32}
    {patchOff targetId : UInt32} {kind : UInt8}
    (hwf : CodeBufFixupsWf buf)
    (hmem : (patchOff, targetId, kind) ∈ buf.fixups.toList)
    (htgt : targetId.toNat < offs.size) :
    Sbpf.readU32LE (Arm64Emit.applyArm64Fixups buf offs) patchOff.toNat =
      Arm64Emit.patchArm64Word
        (Sbpf.readU32LE buf.bytes patchOff.toNat) kind patchOff.toNat offs[targetId.toNat]!.toNat :=
  CodeBuf.readU32LE_of_sliceAt (applyArm64Fixups_sliceAt_hit hwf hmem htgt)

/-- **ARMv8-A Direct `LNSym.fetch_inst` Patched-Branch Lookup (`applyArm64Fixups_fetch_inst_hit`):**
    Immediately yields `fetch_inst (wordAddr base wOff) s = some (patchArm64Word ...).toBitVec`
    directly on a `LoadedArm64` finalized image! -/
theorem applyArm64Fixups_fetch_inst_hit {s : ArmState} {base : BitVec 64}
    {buf : CodeBuf} {offs : Array UInt32}
    {patchOff targetId : UInt32} {kind : UInt8} {wOff : Nat}
    (hload : CodeBuf.LoadedArm64 s base (Arm64Emit.applyArm64Fixups buf offs))
    (hwf : CodeBufFixupsWf buf)
    (hmem : (patchOff, targetId, kind) ∈ buf.fixups.toList)
    (halign : patchOff.toNat = 4 * wOff)
    (htgt : targetId.toNat < offs.size) :
    fetch_inst (wordAddr base wOff) s =
      some (Arm64Emit.patchArm64Word
        (Sbpf.readU32LE buf.bytes (4 * wOff)) kind (4 * wOff) offs[targetId.toNat]!.toNat).toBitVec := by
  have hbound : 4 * wOff + 4 ≤ (Arm64Emit.applyArm64Fixups buf offs).size := by
    rw [Arm64Emit.applyArm64Fixups_size, ← halign]
    exact hwf.inBounds (patchOff, targetId, kind) hmem
  have hf := hload wOff hbound
  have hread := applyArm64Fixups_readU32LE_hit hwf hmem htgt
  rw [halign] at hread
  rw [wordAddr, hf, hread]

/-- **ARMv8-A Direct `ProgramLoadedAt` for Any Pure Multi-Word Span:**
    Directly lifts a fixup-free `emitArm64Words` span into `LnsymSim.ProgramLoadedAt` over
    `applyArm64Fixups cb offs`! -/
theorem applyArm64Fixups_programLoadedAt_of_pure_span {s : ArmState} {base : BitVec 64}
    {b₀ b₁ cb : CodeBuf} {offs : Array UInt32} {wOff : Nat} {ws : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base (Arm64Emit.applyArm64Fixups cb offs))
    (hwf0 : CodeBufFixupsWf b₀)
    (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb)
    (hsz0 : b₀.bytes.size = 4 * wOff)
    (hs : CodeBuf.SliceAt b₁.bytes (4 * wOff) (CodeBuf.wordsToLEBytes ws)) :
    ProgramLoadedAt s (wordAddr base wOff) ws :=
  CodeBuf.sliceAt_to_programLoadedAt hload
    (applyArm64Fixups_sliceAt_of_pure_span offs hwf0 hfix hext (by omega) hs)

/-! ### 1.4 Direct Bridges to `X64Emit.applyX64Rel32Fixups` & `ZellicX86Sim.BytesAt` -/

/-- Exact signed 32-bit displacement written by `X64Emit.applyX64Rel32Fixups` for fixup `f`. -/
@[inline] def x64Rel32Disp (targetOffs : Array UInt32) (pcTableOff : Int) (f : Fixup) : Int32 :=
  let tgtOff : Int :=
    if f.2.1.toNat < targetOffs.size then (targetOffs[f.2.1.toNat]!.toNat : Int) else 0
  if f.2.2 == X64Emit.fixupKindPcTableEntry then
    Int32.ofInt (tgtOff - pcTableOff)
  else
    Int32.ofInt (tgtOff - ((f.1.toNat + 4 : Nat) : Int))

/-- Target resolver capturing `X64Emit.applyX64Rel32Fixups` verbatim. -/
@[inline] def x64Rel32FixupResolver (targetOffs : Array UInt32) (pcTableTargetId : UInt32)
    (_orig : UInt32) (f : Fixup) : Option UInt32 :=
  let pcTableOff : Int :=
    if pcTableTargetId.toNat < targetOffs.size then (targetOffs[pcTableTargetId.toNat]!.toNat : Int) else 0
  some (x64Rel32Disp targetOffs pcTableOff f).toUInt32

private theorem applyX64Rel32Fixups_foldl_eq (targetOffs : Array UInt32) (pcTableTargetId : UInt32) :
    ∀ (fs : List Fixup) (acc : ByteArray),
      fs.foldl (fun buf (f : Fixup) =>
        let pcTableOff : Int :=
          if pcTableTargetId.toNat < targetOffs.size then (targetOffs[pcTableTargetId.toNat]!.toNat : Int) else 0
        let tgtOff : Int :=
          if f.2.1.toNat < targetOffs.size then (targetOffs[f.2.1.toNat]!.toNat : Int) else 0
        let disp : Int32 :=
          if f.2.2 == X64Emit.fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
          else Int32.ofInt (tgtOff - ((f.1.toNat + 4 : Nat) : Int))
        CodeBuf.patchI32LE buf f.1.toNat disp) acc =
      foldFixupsU32 (x64Rel32FixupResolver targetOffs pcTableTargetId) acc fs
  | [], _ => rfl
  | _ :: rest, _ => applyX64Rel32Fixups_foldl_eq targetOffs pcTableTargetId rest _

/-- Production `X64Emit.applyX64Rel32Fixups` is equal to `foldFixupsU32 x64Rel32FixupResolver`. -/
theorem applyX64Rel32Fixups_eq_foldFixupsU32 (cb : CodeBuf) (targetOffs : Array UInt32)
    (pcTableTargetId : UInt32) :
    X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId =
      foldFixupsU32 (x64Rel32FixupResolver targetOffs pcTableTargetId) cb.bytes cb.fixups.toList := by
  unfold X64Emit.applyX64Rel32Fixups
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  exact applyX64Rel32Fixups_foldl_eq targetOffs pcTableTargetId cb.fixups.toList cb.bytes

theorem applyX64Rel32Fixups_sliceAt_disjoint (cb : CodeBuf) (targetOffs : Array UInt32)
    (pcTableTargetId : UInt32) (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt cb.bytes off slice)
    (hdisj : FixupDisjointFromSlice cb.fixups.toList off slice.length) :
    CodeBuf.SliceAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) off slice := by
  rw [applyX64Rel32Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_disjoint _ _ _ off slice hs hdisj

theorem applyX64Rel32Fixups_sliceAt_of_pure_span {b₀ b₁ cb : CodeBuf}
    (targetOffs : Array UInt32) (pcTableTargetId : UInt32)
    (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb) {off : Nat} {slice : List UInt8}
    (hlo : b₀.bytes.size ≤ off) (hs : CodeBuf.SliceAt b₁.bytes off slice) :
    CodeBuf.SliceAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) off slice := by
  rw [applyX64Rel32Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_of_pure_span _ hwf0 hfix hext hlo hs

/-- **x86-64 `O(1)` Patched-Displacement Slice Recovery:**
    Every fixup `(patchOff, tgtId, kind)` in a well-formed `CodeBuf` resolves to exact
    `CodeBuf.i32LEBytes disp` at `patchOff.toNat` in `applyX64Rel32Fixups cb targetOffs pcTableTargetId`. -/
theorem applyX64Rel32Fixups_sliceAt_hit {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId patchOff tgtId : UInt32} {kind : UInt8}
    (hwf : CodeBufFixupsWf cb)
    (hmem : (patchOff, tgtId, kind) ∈ cb.fixups.toList) :
    CodeBuf.SliceAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) patchOff.toNat
      (CodeBuf.i32LEBytes (x64Rel32Disp targetOffs
        (if pcTableTargetId.toNat < targetOffs.size then (targetOffs[pcTableTargetId.toNat]!.toNat : Int) else 0)
        (patchOff, tgtId, kind))) := by
  have hbound := hwf.inBounds (patchOff, tgtId, kind) hmem
  rw [applyX64Rel32Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_hit _ cb.fixups.toList cb.bytes (patchOff, tgtId, kind) _
    hwf.toDisjoint hmem hbound rfl

theorem applyX64Rel32Fixups_readI32LE_hit {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId patchOff tgtId : UInt32} {kind : UInt8}
    (hwf : CodeBufFixupsWf cb)
    (hmem : (patchOff, tgtId, kind) ∈ cb.fixups.toList)
    (hkind : kind ≠ X64Emit.fixupKindPcTableEntry)
    (htgt : tgtId.toNat < targetOffs.size) :
    CodeBuf.readI32LE (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) patchOff.toNat =
      Int32.ofInt ((targetOffs[tgtId.toNat]!.toNat : Int) - ((patchOff.toNat + 4 : Nat) : Int)) := by
  have hbound := hwf.inBounds (patchOff, tgtId, kind) hmem
  rw [applyX64Rel32Fixups_eq_foldFixupsU32]
  have h := foldFixupsU32_readI32LE_hit (x64Rel32FixupResolver targetOffs pcTableTargetId)
    hwf.toDisjoint hmem hbound rfl
  have hkfalse : (kind == X64Emit.fixupKindPcTableEntry) = false := beq_eq_false_iff_ne.mpr hkind
  simpa [x64Rel32Disp, htgt, hkfalse] using h

theorem applyX64Rel32Fixups_readI32LE_pcTable_hit {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId patchOff tgtId : UInt32}
    (hwf : CodeBufFixupsWf cb)
    (hmem : (patchOff, tgtId, X64Emit.fixupKindPcTableEntry) ∈ cb.fixups.toList)
    (htgt : tgtId.toNat < targetOffs.size)
    (hpct : pcTableTargetId.toNat < targetOffs.size) :
    CodeBuf.readI32LE (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) patchOff.toNat =
      Int32.ofInt ((targetOffs[tgtId.toNat]!.toNat : Int) - (targetOffs[pcTableTargetId.toNat]!.toNat : Int)) := by
  have hbound := hwf.inBounds (patchOff, tgtId, X64Emit.fixupKindPcTableEntry) hmem
  rw [applyX64Rel32Fixups_eq_foldFixupsU32]
  have h := foldFixupsU32_readI32LE_hit (x64Rel32FixupResolver targetOffs pcTableTargetId)
    hwf.toDisjoint hmem hbound rfl
  simpa [x64Rel32Disp, htgt, hpct] using h

/-- **x86-64 Direct `BytesAt` for Any Pure Byte Span:**
    Directly lifts a fixup-free byte span into `ZellicX86Sim.BytesAt` over
    `applyX64Rel32Fixups cb targetOffs pcTableTargetId`! -/
theorem applyX64Rel32Fixups_bytesAt_of_pure_span {feat : ZellicX86.Features} {s : ZellicX86.State}
    {base : ZellicX86.Addr} {b₀ b₁ cb : CodeBuf}
    {targetOffs : Array UInt32} {pcTableTargetId : UInt32}
    {off : Nat} {bs : List ZellicX86.Byte}
    (hload : CodeBuf.LoadedX64 feat s base (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId))
    (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb)
    (hlo : b₀.bytes.size ≤ off)
    (hs : CodeBuf.SliceAt b₁.bytes off (bs.map byteToU8)) :
    BytesAt feat s (base.add off) bs :=
  X64CodeBuf.bytesAt_of_sliceAt_x64 hload
    (applyX64Rel32Fixups_sliceAt_of_pure_span targetOffs pcTableTargetId hwf0 hfix hext hlo hs)

/-- **x86-64 Complete `[opcode ++ patched rel32]` Instruction Slice Combinator:**
    Given a pure opcode prefix `[b₀ → b₁]` (`SliceAt b₁.bytes b₀.bytes.size opcBytes`) immediately
    followed by `b₂ := b₁.emitRel32Fixup tgtId kind` (`b₁.bytes.size = b₀.bytes.size + opcBytes.length`)
    and arbitrary append-only extension `CodeBufExtends b₂ cb`, directly produces the COMPLETE
    patched instruction slice `opcBytes ++ CodeBuf.i32LEBytes disp` in `applyX64Rel32Fixups`! -/
theorem applyX64Rel32Fixups_sliceAt_opcode_plus_rel32
    {b₀ b₁ cb : CodeBuf} {targetOffs : Array UInt32} {pcTableTargetId tgtId : UInt32} {kind : UInt8}
    {opcBytes : List UInt8}
    (hwf0 : CodeBufFixupsWf b₀)
    (hfix1 : b₁.fixups = b₀.fixups)
    (hsz1 : b₁.bytes.size = b₀.bytes.size + opcBytes.length)
    (hsOpc : CodeBuf.SliceAt b₁.bytes b₀.bytes.size opcBytes)
    (hsize1 : b₁.bytes.size < 2 ^ 32)
    (hext2 : CodeBufExtends (b₁.emitRel32Fixup tgtId kind) cb)
    (hwfCb : CodeBufFixupsWf cb)
    (hkind : kind ≠ X64Emit.fixupKindPcTableEntry)
    (htgt : tgtId.toNat < targetOffs.size) :
    CodeBuf.SliceAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) b₀.bytes.size
      (opcBytes ++ CodeBuf.i32LEBytes
        (Int32.ofInt ((targetOffs[tgtId.toNat]!.toNat : Int) - ((b₁.bytes.size + 4 : Nat) : Int)))) := by
  have hext1 : CodeBufExtends b₁ cb :=
    (CodeBufExtends.emitRel32Fixup b₁ tgtId kind hsize1).trans hext2
  have hsOpcFinal : CodeBuf.SliceAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId)
      b₀.bytes.size opcBytes :=
    applyX64Rel32Fixups_sliceAt_of_pure_span targetOffs pcTableTargetId hwf0 hfix1 hext1
      (Nat.le_refl _) hsOpc
  have hmem2 : (b₁.bytes.size.toUInt32, tgtId, kind) ∈ (b₁.emitRel32Fixup tgtId kind).fixups.toList := by
    simp [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE]
  have hmemCb : (b₁.bytes.size.toUInt32, tgtId, kind) ∈ cb.fixups.toList :=
    hext2.mem_fixups hmem2
  have hsDisp := applyX64Rel32Fixups_sliceAt_hit (targetOffs := targetOffs)
    (pcTableTargetId := pcTableTargetId) hwfCb hmemCb
  have hpo : b₁.bytes.size.toUInt32.toNat = b₁.bytes.size := toUInt32_toNat_of_lt hsize1
  have hkfalse : (kind == X64Emit.fixupKindPcTableEntry) = false := beq_eq_false_iff_ne.mpr hkind
  rw [hpo] at hsDisp
  simp only [x64Rel32Disp, htgt, hkfalse, hpo, ↓reduceIte, Bool.false_eq_true] at hsDisp
  exact sliceAt_append hsOpcFinal (by rw [← hsz1]; exact hsDisp)

/-- **x86-64 Direct `BytesAt` Bridge for `[opcode ++ patched rel32]`:**
    Converts `applyX64Rel32Fixups_sliceAt_opcode_plus_rel32` directly into `ZellicX86Sim.BytesAt`! -/
theorem applyX64Rel32Fixups_bytesAt_opcode_plus_rel32
    {feat : ZellicX86.Features} {s : ZellicX86.State} {base : ZellicX86.Addr}
    {b₀ b₁ cb : CodeBuf} {targetOffs : Array UInt32} {pcTableTargetId tgtId : UInt32} {kind : UInt8}
    {opcBytes : List UInt8}
    (hload : CodeBuf.LoadedX64 feat s base (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId))
    (hwf0 : CodeBufFixupsWf b₀)
    (hfix1 : b₁.fixups = b₀.fixups)
    (hsz1 : b₁.bytes.size = b₀.bytes.size + opcBytes.length)
    (hsOpc : CodeBuf.SliceAt b₁.bytes b₀.bytes.size opcBytes)
    (hsize1 : b₁.bytes.size < 2 ^ 32)
    (hext2 : CodeBufExtends (b₁.emitRel32Fixup tgtId kind) cb)
    (hwfCb : CodeBufFixupsWf cb)
    (hkind : kind ≠ X64Emit.fixupKindPcTableEntry)
    (htgt : tgtId.toNat < targetOffs.size) :
    BytesAt feat s (base.add b₀.bytes.size)
      ((opcBytes ++ CodeBuf.i32LEBytes
        (Int32.ofInt ((targetOffs[tgtId.toNat]!.toNat : Int) - ((b₁.bytes.size + 4 : Nat) : Int)))).map
        UInt8.toBitVec) :=
  CodeBuf.sliceAt_to_bytesAt hload
    (applyX64Rel32Fixups_sliceAt_opcode_plus_rel32 hwf0 hfix1 hsz1 hsOpc hsize1 hext2 hwfCb hkind htgt)

end DisjointFixups

/-! ## Part 2: Concrete `packedIrSemantics` Dischargers & Coalesced Block CU Algebra -/

section PackedSemAndCuAlgebra

/-- Canonical alias for `Trjitt.Ir.packedSemantics` (`{ step := stepPackedIr }`). -/
abbrev packedIrSemantics : PackedSemantics := Trjitt.Ir.packedSemantics

/-- **Universal `PackedSegmentSimSpec.step_valid` Discharger (Proved ONCE for Both Targets):**
    Neither `Arm64Proofs` nor `X64Proofs` ever needs to re-prove `step_valid`! -/
theorem packedSemantics_step_valid (ir : PackedIrProg) (sys : SyscallHandler)
    {st st' : PackedIrState} (hv : PackedIrStateValid st) :
    (packedIrSemantics.step ir sys st = .cont st' → PackedIrStateValid st') ∧
    (∀ extra shortVm, packedIrSemantics.step ir sys st = .contSpan extra st' shortVm →
      PackedIrStateValid st' ∧ ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0) ∧
    (∀ extra code vm' shortVm, packedIrSemantics.step ir sys st = .haltSpan extra code vm' shortVm →
      ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0) :=
  stepPackedIr_preserves_valid ir sys hv

/-- Concrete `cu ≤ 0` discharge packaging `runState_cu_le_zero` + `stepPackedIr_cu_le_zero`. -/
theorem packedSemantics_cu_le_zero (ir : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (hle : st.vm.cu ≤ 0) (fuel' : Nat) :
    packedIrSemantics.runState ir sys (fuel' + 1) st = .halt .outOfCompute st.vm ∧
    packedIrSemantics.step ir sys st = .halt .outOfCompute st.vm :=
  ⟨runState_cu_le_zero ir sys st hle fuel', stepPackedIr_cu_le_zero ir sys st hle⟩

/-- **Whole-Run Dichotomy for Concrete `packedIrSemantics` (Arbitrary Valid `PackedIrState`):**
    Discharges `PackedSegmentSimSpec.dichotomy` with ZERO `cu ≤ 0` side conditions! -/
theorem packedSegmentSim_whole_run_state {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : PackedSegmentSimSpec M packedIrSemantics ir sys)
    (fuel : Nat) (st0 : PackedIrState) (ms : MState) {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel st0 ms)
    (hv0 : PackedIrStateValid st0)
    (hrun : packedIrSemantics.runState ir sys fuel st0 = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  spec.dichotomy fuel st0 st0 ms hentry hv0 (.refl st0)
    (packedSemantics_cu_le_zero ir sys st0)
    (fun st1 _ => packedSemantics_cu_le_zero ir sys st1)
    hrun

/-- **Whole-Program Execution Dichotomy from Initial `VmState` (`packedSegmentSim_whole_run`):** -/
theorem packedSegmentSim_whole_run {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : PackedSegmentSimSpec M packedIrSemantics ir sys)
    (fuel : Nat) (vm : VmState) (ms : MState) {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : packedIrSemantics.runFuel ir sys fuel vm = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  packedSegmentSim_whole_run_state spec fuel { vm := vm } ms hentry (packedIrStateValid_init vm) hrun

/-- **Exact Whole-Program Simulation Under Sufficient Fuel:**
    Whenever `runFuel` halts with any non-OOC exit code OR true compute exhaustion (`vmFinal.cu ≤ 0`),
    the host machine reaches a matching `spec.haltRel code vmFinal ms'` in `k ≥ 1` steps! -/
theorem packedSegmentSim_whole_run_exact {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : PackedSegmentSimSpec M packedIrSemantics ir sys)
    (fuel : Nat) (vm : VmState) (ms : MState) {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : packedIrSemantics.runFuel ir sys fuel vm = .halt code vmFinal)
    (hnontrunc : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms' := by
  rcases packedSegmentSim_whole_run spec fuel vm ms hentry hrun with h | ⟨hc, hcu⟩
  · exact h
  · rcases hnontrunc with hne | hle
    · exact absurd hc hne
    · exact absurd hle hcu

/-! ### 2.1 Coalesced-Block `Int64` CU Pre-Deduction & Refund Algebra -/

private theorem int64_sub_ofInt_eq_add_neg (x : Int64) (a : Int) :
    x - Int64.ofInt a = x + Int64.ofInt (-a) := by
  apply Int64.toBitVec_inj.mp
  change x.toBitVec - BitVec.ofInt 64 a = x.toBitVec + BitVec.ofInt 64 (-a)
  rw [BitVec.sub_eq_add_neg, BitVec.ofInt_neg]

private theorem int64_add_ofInt_add (x : Int64) (a b : Int) :
    x + Int64.ofInt a + Int64.ofInt b = x + Int64.ofInt (a + b) := by
  apply Int64.toBitVec_inj.mp
  change (x.toBitVec + BitVec.ofInt 64 a) + BitVec.ofInt 64 b =
         x.toBitVec + BitVec.ofInt 64 (a + b)
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]

private theorem int64_add_ofInt_zero (x : Int64) : x + Int64.ofInt 0 = x := by
  apply Int64.toBitVec_inj.mp
  change x.toBitVec + BitVec.ofInt 64 0 = x.toBitVec
  simp

/-- **Coalesced Straight-Line Invariant (`cu_preDeduct_invariant`):**
    If `hostCu = guestCu - rem` and a straight-line op consumes `opCu ≤ rem` CUs
    (`guestCu' = guestCu - opCu`), then `hostCu` stays UNCHANGED while `rem` drops to `rem - opCu`:
    `hostCu = guestCu' - (rem - opCu)`! -/
theorem cu_preDeduct_invariant {hostCu guestCu : Int64} {rem opCu : Nat}
    (hinv : hostCu = guestCu - Int64.ofInt (rem : Int)) (hle : opCu ≤ rem) :
    hostCu = (guestCu - Int64.ofInt (opCu : Int)) - Int64.ofInt ((rem - opCu : Nat) : Int) := by
  rw [hinv, int64_sub_ofInt_eq_add_neg, int64_sub_ofInt_eq_add_neg, int64_sub_ofInt_eq_add_neg,
      int64_add_ofInt_add]
  congr 1; congr 1; omega

/-- **Variable-CU Macro Delta Refund Invariant (`cu_variable_macro_refund_invariant`):**
    When a variable-CU macro (`csel64`, `boolCset64`, `satSub64`, `uMin64`, `uMax64`) has static
    cost `maxCu ≤ rem`, dynamic cost `actCu ≤ maxCu`, and adds `maxCu - actCu` back to `hostCu`
    (via `CSINC xCu` on ARM64 or `LEA + CMOVcc` on x86-64), the pre-deducted invariant holds
    for `rem' := rem - maxCu`! -/
theorem cu_variable_macro_refund_invariant {hostCu guestCu : Int64} {rem maxCu actCu : Nat}
    (hinv : hostCu = guestCu - Int64.ofInt (rem : Int))
    (hmax : maxCu ≤ rem) (hact : actCu ≤ maxCu) :
    hostCu + Int64.ofInt ((maxCu - actCu : Nat) : Int) =
      (guestCu - Int64.ofInt (actCu : Int)) - Int64.ofInt ((rem - maxCu : Nat) : Int) := by
  rw [hinv, int64_sub_ofInt_eq_add_neg, int64_sub_ofInt_eq_add_neg, int64_sub_ofInt_eq_add_neg,
      int64_add_ofInt_add, int64_add_ofInt_add]
  congr 1; congr 1; omega

/-- **`FaultDesc` Trap CU Refund Exactness (`cu_fault_refund_exact`):**
    Refunding `rem - trapCu` to `hostCu = guestCu - rem` recovers `guestCu - trapCu` identically! -/
theorem cu_fault_refund_exact {hostCu guestCu : Int64} {rem trapCu : Nat}
    (hinv : hostCu = guestCu - Int64.ofInt (rem : Int)) (hle : trapCu ≤ rem) :
    hostCu + Int64.ofInt ((rem - trapCu : Nat) : Int) = guestCu - Int64.ofInt (trapCu : Int) := by
  rw [hinv, int64_sub_ofInt_eq_add_neg, int64_sub_ofInt_eq_add_neg, int64_add_ofInt_add]
  congr 1; congr 1; omega

/-- **Block-Exit Zero Remaining Refund (`cu_block_exit_zero_rem`):**
    At the final op of a block (`rem = opCu`), `hostCu` already equals `guestCu - opCu` with 0 refund! -/
theorem cu_block_exit_zero_rem {hostCu guestCu : Int64} {opCu : Nat}
    (hinv : hostCu = guestCu - Int64.ofInt (opCu : Int)) :
    hostCu = guestCu - Int64.ofInt (opCu : Int) := hinv

/-- **Cold-OOC Header Refund Restoration (`cu_ooc_header_refund_restore`):**
    Adding `blockMaxCu` back after `SUB rCu, blockMaxCu` restores `cu` bit-for-bit! -/
theorem cu_ooc_header_refund_restore (cu : Int64) (blockMaxCu : Nat) :
    (cu - Int64.ofInt (blockMaxCu : Int)) + Int64.ofInt (blockMaxCu : Int) = cu := by
  rw [int64_sub_ofInt_eq_add_neg, int64_add_ofInt_add, Int.add_left_neg, int64_add_ofInt_zero]

/-- Exact signed `Int64.toInt` subtraction when `0 ≤ cu.toInt - k` (no 64-bit signed underflow). -/
theorem int64_sub_nat_toInt_exact (cu : Int64) (k : Nat) (hge : (k : Int) ≤ cu.toInt) :
    (cu - Int64.ofInt (k : Int)).toInt = cu.toInt - (k : Int) := by
  have hc_lt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  change (cu.toBitVec - BitVec.ofInt 64 (k : Int)).toInt = cu.toInt - (k : Int)
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_toInt (x := cu.toBitVec),
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add, BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 64 : Nat) + 1 : Int) / 2 = 2 ^ 63 := by decide
  have hcv : cu.toBitVec.toInt = cu.toInt := rfl
  rw [hdiv, hcv]
  have hnonneg : 0 ≤ cu.toInt + -(k : Int) := by omega
  have hm : (cu.toInt + -(k : Int)) % (2 ^ 64 : Nat) = cu.toInt + -(k : Int) :=
    Int.emod_eq_of_lt hnonneg (by omega)
  rw [hm]; simp; omega

/-- **Fast-Path Interior Non-OOC Guarantee (`cu_fast_path_no_ooc`):**
    When a block enters the fast path (`blockMaxCu ≤ entryCu.toInt`), every interior slot with
    `0 < rem ≤ blockMaxCu` (having consumed `consumed = blockMaxCu - rem` CUs so far) satisfies
    `rem ≤ curCu.toInt` and `¬ curCu ≤ 0` — proving zero mid-block OOC is possible on the fast path! -/
theorem cu_fast_path_no_ooc (entryCu : Int64) (blockMaxCu rem : Nat)
    (hfast : (blockMaxCu : Int) ≤ entryCu.toInt)
    (hrem_pos : 0 < rem) (hrem_le : rem ≤ blockMaxCu) :
    let curCu := entryCu - Int64.ofInt ((blockMaxCu - rem : Nat) : Int)
    (rem : Int) ≤ curCu.toInt ∧ ¬ curCu ≤ 0 := by
  dsimp only
  have hto := int64_sub_nat_toInt_exact entryCu (blockMaxCu - rem) (by omega)
  refine ⟨by omega, fun hle => ?_⟩
  have hleInt : (entryCu - Int64.ofInt ((blockMaxCu - rem : Nat) : Int)).toInt ≤ 0 :=
    Int64.le_iff_toInt_le.mp hle
  omega

/-- **Pure-Block Branchless OOC Formula (`cu_pure_ooc_formula`):**
    Certifies the 8-word branchless `CSEL`/`CMOVG` calculation in `helperOocPure` / `oocPureShared`:
    `steps = max(0, cu)`, `haltPc = startPc + steps`, `finalCu = min(0, cu)`. -/
theorem cu_pure_ooc_formula (cu : Int64) (blockMaxCu : Nat)
    (hooc : cu.toInt < (blockMaxCu : Int)) :
    (cu ≤ 0 → (if cu.toInt > 0 then cu.toInt.toNat else 0) = 0 ∧
              (if cu.toInt > 0 then (0 : Int64) else cu) = cu) ∧
    (¬ cu ≤ 0 →
      let steps := cu.toInt.toNat
      0 < steps ∧ steps < blockMaxCu ∧
      cu - Int64.ofInt (steps : Int) = 0) := by
  constructor
  · intro hle
    have hleI : cu.toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
    have hng : ¬ cu.toInt > 0 := by omega
    simp [hng]
  · intro hgt
    have hgtI : 0 < cu.toInt := by
      by_cases hlt : 0 < cu.toInt
      · exact hlt
      · have h0 : (0 : Int64).toInt = 0 := rfl
        exact absurd (Int64.le_iff_toInt_le.mpr (by rw [h0]; omega)) hgt
    refine ⟨by omega, by omega, ?_⟩
    apply Int64.toBitVec_inj.mp
    have hto := int64_sub_nat_toInt_exact cu cu.toInt.toNat (by omega)
    have hzero : (cu - Int64.ofInt (cu.toInt.toNat : Int)).toInt = 0 := by omega
    rw [← BitVec.ofInt_toInt (x := (cu - Int64.ofInt (cu.toInt.toNat : Int)).toBitVec)]
    change BitVec.ofInt 64 (cu - Int64.ofInt (cu.toInt.toNat : Int)).toInt = 0#64
    rw [hzero]
    rfl

end PackedSemAndCuAlgebra

/-! ## Part 3: Reusable Target-Independent Simulation Combinators -/

section SimCombinators

/-! ### 3.1 `PerSlotSimSpec → PackedSegmentSimSpec` (`endsUnit = fun _ => true`) -/

/-- When `endsUnit = fun _ => true`, every `PackedUnitPath` is trivial (`st = st0`). -/
theorem packedUnitPath_allTrue_eq {S : PackedSemantics} {ir : PackedIrProg} {sys : SyscallHandler}
    {st0 st : PackedIrState}
    (hpath : PackedUnitPath S ir sys (fun _ => true) st0 st) : st = st0 := by
  cases hpath with
  | refl => rfl
  | snoc _ hend _ => cases hend

/-- Single-step (per-slot) target simulation specification over concrete `stepPackedIr`. -/
structure PerSlotSimSpec {MState : Type} (M : HostMachine MState)
    (ir : PackedIrProg) (sys : SyscallHandler) where
  entryRel : PackedIrState → MState → Prop
  haltRel  : ExitCode → VmState → MState → Prop
  step_cont :
    ∀ (st st' : PackedIrState) (ms : MState),
      entryRel st ms → PackedIrStateValid st →
      stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  step_span :
    ∀ (st st' : PackedIrState) (ms : MState) (d : Nat) (shortVm : Nat → VmState),
      entryRel st ms → PackedIrStateValid st →
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  step_halt :
    ∀ (st : PackedIrState) (ms : MState) (code : ExitCode) (vm' : VmState),
      entryRel st ms → PackedIrStateValid st →
      stepPackedIr ir sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  step_haltSpan :
    ∀ (st : PackedIrState) (ms : MState) (d : Nat) (code : ExitCode) (vm' : VmState)
      (shortVm : Nat → VmState),
      entryRel st ms → PackedIrStateValid st →
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

/-- Lift any `PerSlotSimSpec` directly into `PackedSegmentSimSpec M packedIrSemantics ir sys`. -/
def PerSlotSimSpec.toPackedSegmentSimSpec {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : PerSlotSimSpec M ir sys) :
    PackedSegmentSimSpec M packedIrSemantics ir sys where
  endsUnit      := fun _ => true
  entryRel      := spec.entryRel
  haltRel       := spec.haltRel
  step_valid    := packedSemantics_step_valid ir sys
  unit_cont     := fun st0 ms st st' hentry hv0 hpath _ hstep => by
    have heq := packedUnitPath_allTrue_eq hpath; subst heq
    exact spec.step_cont st st' ms hentry hv0 hstep
  unit_span     := fun st0 ms st st' d shortVm hentry hv0 hpath hstep => by
    have heq := packedUnitPath_allTrue_eq hpath; subst heq
    exact spec.step_span st st' ms d shortVm hentry hv0 hstep
  unit_halt     := fun st0 ms st code vm' hentry hv0 hpath hstep => by
    have heq := packedUnitPath_allTrue_eq hpath; subst heq
    exact spec.step_halt st ms code vm' hentry hv0 hstep
  unit_haltSpan := fun st0 ms st d code vm' shortVm hentry hv0 hpath hstep => by
    have heq := packedUnitPath_allTrue_eq hpath; subst heq
    exact spec.step_haltSpan st ms d code vm' shortVm hentry hv0 hstep

theorem PerSlotSimSpec.whole_run {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : PerSlotSimSpec M ir sys) (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : packedIrSemantics.runFuel ir sys fuel vm = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  packedSegmentSim_whole_run spec.toPackedSegmentSimSpec fuel vm ms hentry hrun

/-! ### 3.2 `CoalescedBlockSimSpec → PackedSegmentSimSpec` (Single `PackedUnitPath` Induction) -/

/-- **Two-Regime Coalesced-Block Simulation Specification (`CoalescedBlockSimSpec`):**
    Inducts ONCE over `PackedUnitPath` while cleanly separating:
    - **Fast path (`fastMode st0` → `fastRel st0 st ms`)**: coalesced block header succeeded
      (`cu ≥ blockMaxCu`), stepping native straight-line instructions with pre-deducted CU,
      and allowed to deopt mid-block into `coldRel` on a `WindowGuardPlan` memory miss;
    - **Cold path (`¬ fastMode st0` → `coldRel st0 st ms`)**: OOC slow path (`cu < blockMaxCu`),
      mid-block `callx` landing, or cold deopt slice executing 1-by-1 via `ColdOp64` / slow
      interpreter, and allowed to resume back into `fastRel` after a deopt slice finishes! -/
structure CoalescedBlockSimSpec {MState : Type} (M : HostMachine MState)
    (ir : PackedIrProg) (sys : SyscallHandler) where
  endsUnit : Nat → Bool
  entryRel : PackedIrState → MState → Prop
  haltRel  : ExitCode → VmState → MState → Prop
  fastMode : PackedIrState → Prop
  fastRel  : PackedIrState → PackedIrState → MState → Prop
  coldRel  : PackedIrState → PackedIrState → MState → Prop
  /-- Unit-entry dispatch when `fastMode st0` holds (coalesced CU header not-taken). -/
  enter_fast :
    ∀ (st0 : PackedIrState) (ms0 : MState),
      entryRel st0 ms0 → PackedIrStateValid st0 → fastMode st0 →
      ∃ (k : Nat) (ms1 : MState), StepN M k ms0 ms1 ∧ fastRel st0 st0 ms1
  /-- Unit-entry dispatch when `¬ fastMode st0` holds (OOC branch taken + refund, or cold mid-block). -/
  enter_cold :
    ∀ (st0 : PackedIrState) (ms0 : MState),
      entryRel st0 ms0 → PackedIrStateValid st0 → ¬ fastMode st0 →
      ∃ (k : Nat) (ms1 : MState), StepN M k ms0 ms1 ∧ coldRel st0 st0 ms1
  /-- Fast-path interior `.cont` step (advances natively or deopts on window miss to `coldRel`). -/
  fast_step :
    ∀ (st0 st st' : PackedIrState) (ms : MState),
      fastRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = false → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ (fastRel st0 st' ms' ∨ coldRel st0 st' ms')
  /-- Cold-path interior `.cont` step (steps 1-by-1 in `coldRel`, or resumes `fastRel` post-deopt). -/
  cold_step :
    ∀ (st0 st st' : PackedIrState) (ms : MState),
      coldRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = false → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ (fastRel st0 st' ms' ∨ coldRel st0 st' ms')
  /-- Fast-path unit exit on `endsUnit = true` `.cont`. -/
  fast_exit_cont :
    ∀ (st0 st st' : PackedIrState) (ms : MState),
      fastRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = true → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- Fast-path unit exit on multi-slot `.contSpan` (fused branch / macro). -/
  fast_exit_span :
    ∀ (st0 st st' : PackedIrState) (ms : MState) (d : Nat) (shortVm : Nat → VmState),
      fastRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- Fast-path trap / exit `.halt` (with `FaultDesc` CU refund). -/
  fast_exit_halt :
    ∀ (st0 st : PackedIrState) (ms : MState) (code : ExitCode) (vm' : VmState),
      fastRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  /-- Fast-path multi-slot `.haltSpan` (mid-macro fault / OOC). -/
  fast_exit_haltSpan :
    ∀ (st0 st : PackedIrState) (ms : MState) (d : Nat) (code : ExitCode) (vm' : VmState)
      (shortVm : Nat → VmState),
      fastRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  /-- Cold-path unit exit on `endsUnit = true` `.cont`. -/
  cold_exit_cont :
    ∀ (st0 st st' : PackedIrState) (ms : MState),
      coldRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = true → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- Cold-path unit exit on multi-slot `.contSpan`. -/
  cold_exit_span :
    ∀ (st0 st st' : PackedIrState) (ms : MState) (d : Nat) (shortVm : Nat → VmState),
      coldRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- Cold-path `.halt` (OOC / trap / exit in 1-by-1 cold stepper). -/
  cold_exit_halt :
    ∀ (st0 st : PackedIrState) (ms : MState) (code : ExitCode) (vm' : VmState),
      coldRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  /-- Cold-path multi-slot `.haltSpan`. -/
  cold_exit_haltSpan :
    ∀ (st0 st : PackedIrState) (ms : MState) (d : Nat) (code : ExitCode) (vm' : VmState)
      (shortVm : Nat → VmState),
      coldRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

/-- Validity preservation along any `PackedUnitPath` under concrete `packedIrSemantics`. -/
theorem packedUnitPath_valid {ir : PackedIrProg} {sys : SyscallHandler}
    {endsUnit : Nat → Bool} {st0 st : PackedIrState}
    (hpath : PackedUnitPath packedIrSemantics ir sys endsUnit st0 st)
    (hv0 : PackedIrStateValid st0) :
    PackedIrStateValid st := by
  induction hpath with
  | refl => exact hv0
  | snoc _ _ hstep ih => exact (packedSemantics_step_valid ir sys ih).1 hstep

/-- **Single Shared `PackedUnitPath` Induction (`CoalescedBlockSimSpec.path_sound`):**
    Inducts ONCE over `PackedUnitPath` for BOTH `Arm64Proofs` and `X64Proofs`, yielding either
    an active fast-path state (`fastRel`) or an active cold-stepper state (`coldRel`)! -/
theorem CoalescedBlockSimSpec.path_sound {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : CoalescedBlockSimSpec M ir sys)
    {st0 st : PackedIrState} {ms0 : MState}
    (hentry : spec.entryRel st0 ms0)
    (hv0 : PackedIrStateValid st0)
    (hpath : PackedUnitPath packedIrSemantics ir sys spec.endsUnit st0 st) :
    ∃ (k : Nat) (ms : MState), StepN M k ms0 ms ∧ (spec.fastRel st0 st ms ∨ spec.coldRel st0 st ms) := by
  induction hpath with
  | refl =>
    by_cases hf : spec.fastMode st0
    · obtain ⟨k, ms1, hst, hfast⟩ := spec.enter_fast st0 ms0 hentry hv0 hf
      exact ⟨k, ms1, hst, Or.inl hfast⟩
    · obtain ⟨k, ms1, hst, hcold⟩ := spec.enter_cold st0 ms0 hentry hv0 hf
      exact ⟨k, ms1, hst, Or.inr hcold⟩
  | @snoc stMid stNext hpre hend hstep ih =>
    obtain ⟨k1, ms1, hsteps1, hrel1⟩ := ih
    have hvMid : PackedIrStateValid stMid := packedUnitPath_valid hpre hv0
    rcases hrel1 with hfast | hcold
    · obtain ⟨k2, ms2, hsteps2, hrel2⟩ := spec.fast_step st0 stMid stNext ms1 hfast hv0 hvMid hend hstep
      exact ⟨k1 + k2, ms2, hsteps1.trans hsteps2, hrel2⟩
    · obtain ⟨k2, ms2, hsteps2, hrel2⟩ := spec.cold_step st0 stMid stNext ms1 hcold hv0 hvMid hend hstep
      exact ⟨k1 + k2, ms2, hsteps1.trans hsteps2, hrel2⟩

/-- Lift `CoalescedBlockSimSpec` directly into `PackedSegmentSimSpec M packedIrSemantics ir sys`. -/
def CoalescedBlockSimSpec.toPackedSegmentSimSpec {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : CoalescedBlockSimSpec M ir sys) :
    PackedSegmentSimSpec M packedIrSemantics ir sys where
  endsUnit   := spec.endsUnit
  entryRel   := spec.entryRel
  haltRel    := spec.haltRel
  step_valid := packedSemantics_step_valid ir sys
  unit_cont  := fun st0 ms0 st st' hentry hv0 hpath hend hstep => by
    obtain ⟨k1, ms1, hsteps1, hrel1⟩ := spec.path_sound hentry hv0 hpath
    have hv : PackedIrStateValid st := packedUnitPath_valid hpath hv0
    rcases hrel1 with hfast | hcold
    · obtain ⟨k2, ms2, hsteps2, hentry2⟩ := spec.fast_exit_cont st0 st st' ms1 hfast hv0 hv hend hstep
      exact ⟨k1 + k2, ms2, hsteps1.trans hsteps2, hentry2⟩
    · obtain ⟨k2, ms2, hsteps2, hentry2⟩ := spec.cold_exit_cont st0 st st' ms1 hcold hv0 hv hend hstep
      exact ⟨k1 + k2, ms2, hsteps1.trans hsteps2, hentry2⟩
  unit_span  := fun st0 ms0 st st' d shortVm hentry hv0 hpath hstep => by
    obtain ⟨k1, ms1, hsteps1, hrel1⟩ := spec.path_sound hentry hv0 hpath
    have hv : PackedIrStateValid st := packedUnitPath_valid hpath hv0
    rcases hrel1 with hfast | hcold
    · obtain ⟨k2, ms2, hsteps2, hentry2⟩ := spec.fast_exit_span st0 st st' ms1 d shortVm hfast hv0 hv hstep
      exact ⟨k1 + k2, ms2, hsteps1.trans hsteps2, hentry2⟩
    · obtain ⟨k2, ms2, hsteps2, hentry2⟩ := spec.cold_exit_span st0 st st' ms1 d shortVm hcold hv0 hv hstep
      exact ⟨k1 + k2, ms2, hsteps1.trans hsteps2, hentry2⟩
  unit_halt  := fun st0 ms0 st code vm' hentry hv0 hpath hstep => by
    obtain ⟨k1, ms1, hsteps1, hrel1⟩ := spec.path_sound hentry hv0 hpath
    have hv : PackedIrStateValid st := packedUnitPath_valid hpath hv0
    rcases hrel1 with hfast | hcold
    · obtain ⟨k2, ms2, hk2, hsteps2, hhalt2⟩ := spec.fast_exit_halt st0 st ms1 code vm' hfast hv0 hv hstep
      exact ⟨k1 + k2, ms2, by omega, hsteps1.trans hsteps2, hhalt2⟩
    · obtain ⟨k2, ms2, hk2, hsteps2, hhalt2⟩ := spec.cold_exit_halt st0 st ms1 code vm' hcold hv0 hv hstep
      exact ⟨k1 + k2, ms2, by omega, hsteps1.trans hsteps2, hhalt2⟩
  unit_haltSpan := fun st0 ms0 st d code vm' shortVm hentry hv0 hpath hstep => by
    obtain ⟨k1, ms1, hsteps1, hrel1⟩ := spec.path_sound hentry hv0 hpath
    have hv : PackedIrStateValid st := packedUnitPath_valid hpath hv0
    rcases hrel1 with hfast | hcold
    · obtain ⟨k2, ms2, hk2, hsteps2, hhalt2⟩ :=
        spec.fast_exit_haltSpan st0 st ms1 d code vm' shortVm hfast hv0 hv hstep
      exact ⟨k1 + k2, ms2, by omega, hsteps1.trans hsteps2, hhalt2⟩
    · obtain ⟨k2, ms2, hk2, hsteps2, hhalt2⟩ :=
        spec.cold_exit_haltSpan st0 st ms1 d code vm' shortVm hcold hv0 hv hstep
      exact ⟨k1 + k2, ms2, by omega, hsteps1.trans hsteps2, hhalt2⟩

theorem CoalescedBlockSimSpec.whole_run {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {sys : SyscallHandler}
    (spec : CoalescedBlockSimSpec M ir sys) (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : packedIrSemantics.runFuel ir sys fuel vm = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  packedSegmentSim_whole_run spec.toPackedSegmentSimSpec fuel vm ms hentry hrun

/-! ### 3.3 `MachPlan` Structural Helpers & `MachPlanTargetSimSpec → PackedSegmentSimSpec` -/

/-- Find the `MachBlock` in `plan.blocks` whose `startPc` equals `pc`. -/
def findMachBlock (plan : MachPlan) (pc : Nat) : Option MachBlock :=
  plan.blocks.toList.find? (fun b => b.startPc.toNat == pc)

/-- Find the `MachBlock` in `plan.blocks` enclosing `pc` (`startPc ≤ pc < endPc`). -/
def findEnclosingBlock (plan : MachPlan) (pc : Nat) : Option MachBlock :=
  plan.blocks.toList.find? (fun b => b.startPc.toNat ≤ pc && pc < b.endPc.toNat)

theorem findMachBlock_some_mem {plan : MachPlan} {pc : Nat} {blk : MachBlock}
    (h : findMachBlock plan pc = some blk) :
    blk ∈ plan.blocks.toList ∧ blk.startPc.toNat = pc := by
  unfold findMachBlock at h
  have hp := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp hp⟩

theorem findMachBlock_some_wf {ir : PackedIrProg} {plan : MachPlan}
    (hwf : MachPlanWf ir plan) {pc : Nat} {blk : MachBlock}
    (h : findMachBlock plan pc = some blk) :
    blk.startPc.toNat = pc ∧
    blk.startPc.toNat < blk.endPc.toNat ∧
    blk.endPc.toNat ≤ ir.numSlots ∧
    (Reach.directView ir).isLeader pc = true := by
  obtain ⟨hmem, hsp⟩ := findMachBlock_some_mem h
  obtain ⟨hlt, hle, hlead⟩ := hwf.blocks_cov blk hmem
  exact ⟨hsp, hlt, hle, hsp ▸ hlead⟩

theorem findEnclosingBlock_some_bounds {plan : MachPlan} {pc : Nat} {blk : MachBlock}
    (h : findEnclosingBlock plan pc = some blk) :
    blk ∈ plan.blocks.toList ∧ blk.startPc.toNat ≤ pc ∧ pc < blk.endPc.toNat := by
  unfold findEnclosingBlock at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1, hpred.2⟩

/-- Target-independent control-flow / unit-exit predicate on an `IrOpView`. -/
@[inline] def isUnitTerminator : IrOpView → Bool
  | .empty => true
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => true
  | .callImm _ | .callSyscall _ | .callReg _ | .exit => true
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => true
  | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- Canonical `MachPlan`-driven `endsUnit` predicate:
    an interior straight-line op inside an enclosing `MachBlock` (`pc + stride < blk.endPc`)
    has `endsUnit = false`; every block terminator, final fallthrough op, or unblocked slot has
    `endsUnit = true`. -/
def machPlanEndsUnit (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : Bool :=
  match findEnclosingBlock plan pc with
  | none => true
  | some blk =>
    let op := ir.getSlot pc
    isUnitTerminator op || !(pc + machOpStride op < blk.endPc.toNat)

/-! ## Guarded direct fallthroughs -/

open IndexedWinGuard WindowEdges
open Trjitt.Emit.MemAndCallSim (NativeArena)

/-- Capabilities carried by the two physical window registers. -/
def HoldsWindows (arena : NativeArena) (vm : VmState) (ptr : UInt8 → BitVec 64) :
    SliceKind → Prop
  | .plain => True
  | .guarded1 a => CheckedWinPtrValid arena vm a (ptr a.winSlot)
  | .guarded2 a b => CheckedWinPtrValid arena vm a (ptr a.winSlot) ∧
    CheckedWinPtrValid arena vm b (ptr b.winSlot)

theorem checkedWindow_shrink {arena : NativeArena} {vm : VmState} {ptr : UInt8 → BitVec 64}
    {a b : WindowGuardPlan} (h : covers a b = true)
    (valid : CheckedWinPtrValid arena vm a (ptr a.winSlot)) :
    CheckedWinPtrValid arena vm b (ptr b.winSlot) := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨slot, base⟩, off⟩, wr⟩, span⟩ := h
  have le : b.span.toNat ≤ a.span.toNat := span
  obtain ⟨rid, n, hp, hw, hb⟩ := valid
  refine ⟨rid,n,by rw [← slot]; exact hp,?_,by omega⟩
  simp only [WinValid, ← base, ← off, ← wr] at hw ⊢
  obtain ⟨_, hl, hu, ho, hw, hd⟩ := hw
  refine ⟨trivial,by omega,by omega,?_,hw,?_⟩
  · have sub : b.span.toNat < UInt64.size := by omega
    simp only [MemRegion.offsetOf] at ho ⊢
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl] at ho
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt sub]
    split at ho <;> try contradiction
    split at ho <;> try contradiction
    split
    · split
      · exact ho
      · omega
    · contradiction
  · cases rid <;> simp only [regionDisjoint, decide_eq_true_eq] at hd ⊢ <;>
      first | trivial | grind

theorem holdsWindows_weaken {arena : NativeArena} {vm : VmState} {ptr : UInt8 → BitVec 64}
    {a b : SliceKind} (h : coversSlice a b = true)
    (valid : HoldsWindows arena vm ptr a) : HoldsWindows arena vm ptr b := by
  cases a <;> cases b <;> simp only [coversSlice, Bool.and_eq_true, HoldsWindows] at h valid ⊢ <;>
    try contradiction
  · exact checkedWindow_shrink h valid
  · exact ⟨checkedWindow_shrink h.1 valid.1, checkedWindow_shrink h.2 valid.2⟩

private theorem moveWindow {arena : NativeArena} {vm vm' : VmState} {ptr : BitVec 64}
    {g : WindowGuardPlan} (mem : vm'.mem = vm.mem)
    (base : vm'.getReg g.baseReg = vm.getReg g.baseReg)
    (h : CheckedWinPtrValid arena vm g ptr) : CheckedWinPtrValid arena vm' g ptr := by
  simp only [CheckedWinPtrValid, WinValid, mem, base] at h ⊢
  exact h

/-- Exact packed paths through the guarded loads before a conditional. -/
inductive LoadPath (ir : PackedIrProg) (sys : SyscallHandler) :
    Nat → Nat → PackedIrState → PackedIrState → Prop
  | nil (pc s) : LoadPath ir sys pc 0 s s
  | next {pc n s t u} : s.vm.pc = pc → stepPackedIr ir sys s = .cont t →
      s.coldMidBlock = false → LoadPath ir sys (pc+1) n t u → LoadPath ir sys pc (n+1) s u

private theorem normal_cont {ir : PackedIrProg} {sys : SyscallHandler} {s t : PackedIrState}
    {pc : Nat} (hpc : s.vm.pc = pc) (hw : s.coldMidBlock = false)
    (hs : stepPackedIr ir sys s = .cont t) :
    stepOpView ir sys (ir.getSlot pc) { s with coldMidBlock := false } false = .cont t := by
  unfold stepPackedIr at hs
  split at hs <;> try contradiction
  split at hs <;> try contradiction
  simpa only [hw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc] using hs

theorem cleanLoads_preserve {arena : NativeArena} {ptr : UInt8 → BitVec 64}
    {k : SliceKind} {ir : PackedIrProg} {sys : SyscallHandler} {pc n : Nat} {s t : PackedIrState}
    (path : LoadPath ir sys pc n s t) (clean : cleanLoads ir k pc n = true)
    (valid : HoldsWindows arena s.vm ptr k) : HoldsWindows arena t.vm ptr k := by
  induction path with
  | nil => exact valid
  | @next pc n s t u hpc hs hw _ ih =>
    have step := normal_cont hpc hw hs
    rw [cleanLoads] at clean
    split at clean <;> try contradiction
    rename_i ws width dst base orig delta hop
    simp only [Bool.and_eq_true] at clean
    apply ih clean.2
    rw [hop,stepOpView] at step
    simp only at step
    split at step
    · contradiction
    · rename_i v _
      injection step with et
      subst t
      have kept := clean.1.2
      cases k <;> simp only [preservesBase, Bool.and_eq_true, bne_iff_ne, HoldsWindows] at kept valid ⊢
      · exact moveWindow (vm := s.vm) rfl (vmState_getReg_setReg_ne s.vm dst _ v (Ne.symm kept)) valid
      · exact ⟨moveWindow (vm := s.vm) rfl (vmState_getReg_setReg_ne s.vm dst _ v (Ne.symm kept.1)) valid.1,
               moveWindow (vm := s.vm) rfl (vmState_getReg_setReg_ne s.vm dst _ v (Ne.symm kept.2)) valid.2⟩

/-- Only the not-taken edge receives a body label. All other ways into
    the child use its canonical entry and must run the guard. -/
def WindowEntryRel {MState : Type} (canonical body : PackedIrState → MState → Prop)
    (arena : NativeArena) (regs : MState → UInt8 → BitVec 64) (req : SliceKind)
    (st : PackedIrState) (ms : MState) : Prop :=
  canonical st ms ∨ (body st ms ∧ HoldsWindows arena st.vm (regs ms) req)

theorem covered_fallthrough {MState : Type} {arena : NativeArena} {ir : PackedIrProg}
    {sys : SyscallHandler} {s t u : PackedIrState} {p c : MachBlock} {req k : SliceKind}
    {canonical body : PackedIrState → MState → Prop} {ms : MState} {regs : MState → UInt8 → BitVec 64}
    (edge : edge? ir p c req = some k)
    (valid : HoldsWindows arena s.vm (regs ms) k)
    (loads : LoadPath ir sys p.slices[0]!.startPc.toNat
      (p.slices[0]!.endPc.toNat - p.slices[0]!.startPc.toNat) s t)
    (hpc : t.vm.pc = p.slices[1]!.startPc.toNat) (hw : t.coldMidBlock = false)
    (step : stepPackedIr ir sys t = .cont u) (fall : u.vm.pc = p.endPc.toNat)
    (atBody : body u ms) :
    u.vm.pc = c.startPc.toNat ∧ WindowEntryRel canonical body arena regs req u ms := by
  obtain ⟨endEq,_,hc,clean,hj⟩ := edge_coverage edge
  have h := holdsWindows_weaken hc (cleanLoads_preserve loads clean valid)
  refine ⟨by rw [fall,endEq],.inr ⟨atBody,?_⟩⟩
  have hs := normal_cont hpc hw step
  cases op : ir.getSlot p.slices[1]!.startPc.toNat <;> rw [op] at hj hs <;> try cases hj
  all_goals
    simp only [stepOpView, PackedStepOutcome.cont.injEq] at hs
    subst u
    exact h

/-- Instantiate the entry rule with the exact backward plan used for
    emission. The native step proof supplies preservation of both physical
    pointers through the loads, the untaken branch and the child CU debit. -/
theorem planned_fallthrough {MState : Type} {arena : NativeArena} {ir : PackedIrProg}
    {sys : SyscallHandler} {s t u : PackedIrState} {bs : Array MachBlock} {i : Nat}
    {canonical body : PackedIrState → MState → Prop} {before after : MState}
    {regs : MState → UInt8 → BitVec 64}
    (hi : i < bs.size) (pass : (WindowEdges.plan ir bs)[i]!.reuseNext = true)
    (valid : HoldsWindows arena s.vm (regs before) (WindowEdges.plan ir bs)[i]!.kind)
    (loads : LoadPath ir sys bs[i]!.slices[0]!.startPc.toNat
      (bs[i]!.slices[0]!.endPc.toNat - bs[i]!.slices[0]!.startPc.toNat) s t)
    (hpc : t.vm.pc = bs[i]!.slices[1]!.startPc.toNat) (hw : t.coldMidBlock = false)
    (step : stepPackedIr ir sys t = .cont u) (fall : u.vm.pc = bs[i]!.endPc.toNat)
    (stableRegs : regs after = regs before) (atBody : body u after) :
    i+1 < bs.size ∧ u.vm.pc = bs[i+1]!.startPc.toNat ∧
      WindowEntryRel canonical body arena regs (WindowEdges.plan ir bs)[i+1]!.kind u after := by
  obtain ⟨bound,edge⟩ := WindowEdges.plan_reuse ir bs i hi pass
  rw [← stableRegs] at valid
  exact ⟨bound, covered_fallthrough edge valid loads hpc hw step fall atBody⟩

#trjitt_verify_axioms planned_fallthrough
#trjitt_verify_axioms checkedWindow_shrink
#trjitt_verify_axioms holdsWindows_weaken
#trjitt_verify_axioms moveWindow
#trjitt_verify_axioms normal_cont
#trjitt_verify_axioms cleanLoads_preserve
#trjitt_verify_axioms covered_fallthrough

/-- The native batch debits each executed copy separately. An early exit
    is any prefix, including zero copies, and has no outstanding refund. -/
def loopDebit (cu : Int64) (cost : UInt32) : Nat → Int64
  | 0 => cu
  | n+1 => loopDebit cu cost n - Int64.ofInt cost.toNat

theorem loopDebit_exact (cu : Int64) (cost : UInt32) (small : cost ≤ 0x1fffffff)
    (fast : (LoopSuperblock.threshold cost).toNat ≤ cu.toInt)
    (n : Nat) (bound : n ≤ LoopSuperblock.copies.length) :
    (loopDebit cu cost n).toInt = cu.toInt - (n * cost.toNat : Nat) ∧
    0 ≤ (loopDebit cu cost n).toInt := by
  rw [(LoopSuperblock.threshold_exact cost small).1] at fast
  induction n with
  | zero =>
    simp only [loopDebit, Nat.zero_mul, Int.ofNat_zero, Int.sub_zero]
    exact ⟨trivial, Int.le_trans (Int.natCast_nonneg _) fast⟩
  | succ n ih =>
    have prev := (ih (by omega)).1
    have total := Nat.mul_le_mul_right cost.toNat bound
    rw [Nat.succ_mul] at total ⊢
    simp only [loopDebit, int64_sub_nat_toInt_exact _ _ (show (cost.toNat : Int) ≤
      (loopDebit cu cost n).toInt by omega)]
    omega

#trjitt_verify_axioms loopDebit_exact

/-- A loop may mutate memory contents. Keeping the mapping, the guest
    base register and the corresponding native register is sufficient. -/
private theorem retainChecked {arena : NativeArena} {s t : VmState}
    {g : WindowGuardPlan} {before after : BitVec 64}
    (layout : MemLayoutEq s.mem t.mem)
    (base : t.getReg g.baseReg = s.getReg g.baseReg) (host : after = before)
    (valid : CheckedWinPtrValid arena s g before) : CheckedWinPtrValid arena t g after := by
  obtain ⟨rid, pos, hp, hv, bound⟩ := valid
  refine ⟨rid, pos, host.trans hp, ?_, ?_⟩
  · rw [base]
    exact winValid_of_memLayoutEq hv base layout
  · have sz : (getRegion s.mem rid).data.size = (getRegion t.mem rid).data.size := by
      rcases layout with ⟨_, a, _, _, b, _, _, c, _, _, d, _⟩
      cases rid
      · exact a
      · exact b
      · exact c
      · exact d
    rw [← sz]
    exact bound

/-- Frame facts required of a native instruction simulation. The host
    register indexed by a *different* slot may be scratch. -/
structure LoopFrame (op : IrOpView) (s t : VmState) (before after : UInt8 → BitVec 64) : Prop where
  layout : MemLayoutEq s.mem t.mem
  guest : ∀ r : Reg, r.toNat < 10 →
    (LoopSuperblock.written op &&& IrOpView.regBit r) = 0 → t.getReg r = s.getReg r
  host : ∀ w : UInt8, w.toNat < 2 →
    (if w = 0 then op.clobbersX64Rdx else op.clobbersX64Rcx) = false → after w = before w

private theorem keepChecked {arena : NativeArena} {s t : VmState} {op : IrOpView}
    {before after : UInt8 → BitVec 64} {g : WindowGuardPlan}
    (safe : LoopSuperblock.keeps op g = true) (frame : LoopFrame op s t before after)
    (valid : CheckedWinPtrValid arena s g (before g.winSlot)) :
    CheckedWinPtrValid arena t g (after g.winSlot) := by
  simp only [LoopSuperblock.keeps, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at safe
  obtain ⟨⟨⟨⟨reg, slot⟩, _⟩, mask⟩, live⟩ := safe
  exact retainChecked frame.layout (frame.guest _ reg mask) (frame.host _ slot live) valid

/-- Each segment of the return path is scanned independently. The second
    block, if present, uses the same window requirements as the header. -/
inductive LoopPath (ir : PackedIrProg) (kind : SliceKind) :
    VmState → (UInt8 → BitVec 64) → VmState → (UInt8 → BitVec 64) → Prop
  | nil (s ptr) : LoopPath ir kind s ptr s ptr
  | next {s t u ptr mid out mem stop n pc cu tail} :
      LoopSuperblock.scan ir kind mem stop n pc cu = some tail →
      LoopSuperblock.Visited ir stop pc s.pc →
      LoopFrame (ir.getSlot s.pc) s t ptr mid →
      LoopPath ir kind t mid u out → LoopPath ir kind s ptr u out

theorem loopPath_preserves {arena : NativeArena} {ir : PackedIrProg} {kind : SliceKind}
    {s t : VmState} {p q : UInt8 → BitVec 64}
    (path : LoopPath ir kind s p t q) (valid : HoldsWindows arena s p kind) :
    HoldsWindows arena t q kind := by
  induction path with
  | nil => exact valid
  | next scan visit frame _ ih =>
    apply ih
    have safe := LoopSuperblock.scan_preserves scan visit
    cases kind <;> simp only [LoopSuperblock.preserves, HoldsWindows, Bool.and_eq_true] at safe valid ⊢
    · exact keepChecked safe frame valid
    · exact ⟨keepChecked safe.1.2 frame valid.1, keepChecked safe.2 frame valid.2⟩

theorem checked_backedge {σ : Type} {arena : NativeArena} {ir : PackedIrProg}
    {kind : SliceKind} {canonical body : PackedIrState → σ → Prop}
    {regs : σ → UInt8 → BitVec 64} {s t : PackedIrState} {a b : σ}
    (valid : HoldsWindows arena s.vm (regs a) kind)
    (path : LoopPath ir kind s.vm (regs a) t.vm (regs b))
    (atBody : body t b) : WindowEntryRel canonical body arena regs kind t b :=
  .inr ⟨atBody, loopPath_preserves path valid⟩

#trjitt_verify_axioms retainChecked
#trjitt_verify_axioms keepChecked
#trjitt_verify_axioms loopPath_preserves
#trjitt_verify_axioms checked_backedge

/-- Fast-path entry condition for `MachPlanTargetSimSpec`:
    not in cold mid-block `callx` mode, positioned at a planned `MachBlock` leader `blk`, and
    holding enough compute units (`blk.blockMaxCu ≤ st.vm.cu`) to pass the coalesced header! -/
def machPlanFastEntry (plan : MachPlan) (st : PackedIrState) : Prop :=
  st.coldMidBlock = false ∧
  ∃ blk, findMachBlock plan st.vm.pc = some blk ∧ (blk.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt

/-- **Target-Independent `MachPlan` Coalesced-Block-CU & Cold-Stepper Simulation Spec (`MachPlanTargetSimSpec`):**
    Directly mirrors the emitted machine code of both `Arm64Emit` and `X64Emit`:
    - `fastStateRel blk remRefund st ms`: host executes native fast-path code inside `blk` with
      pre-deducted compute budget `hostCu = st.vm.cu - Int64.ofInt remRefund`, starting at
      `remRefund = blk.blockMaxCu.toNat` after the coalesced CU header (`fast_header`).
    - `coldStateRel st0 st ms`: host executes the shared `ColdOp64` / OOC / mid-block `callx` /
      window-deopt 1-by-1 interpreter (starting via `cold_enter` when `cu < blockMaxCu`,
      `coldMidBlock = true`, or unblocked PC, OR entered mid-block via `fast_step` on window miss,
      and allowed to return to `fastStateRel` at `resumeTarget` when a deopt slice finishes!). -/
structure MachPlanTargetSimSpec {MState : Type} (M : HostMachine MState)
    (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) where
  endsUnit     : Nat → Bool := machPlanEndsUnit ir plan
  entryRel     : PackedIrState → MState → Prop
  haltRel      : ExitCode → VmState → MState → Prop
  fastStateRel : MachBlock → Nat → PackedIrState → MState → Prop
  coldStateRel : PackedIrState → PackedIrState → MState → Prop
  /-- (a.1) Coalesced block CU header not-taken (`cu ≥ blk.blockMaxCu`): establishes
      `fastStateRel blk blk.blockMaxCu.toNat st0 ms1` (`hostCu = st0.vm.cu - blk.blockMaxCu`). -/
  fast_header :
    ∀ (st0 : PackedIrState) (ms0 : MState) (blk : MachBlock),
      entryRel st0 ms0 → PackedIrStateValid st0 →
      st0.coldMidBlock = false →
      findMachBlock plan st0.vm.pc = some blk →
      (blk.blockMaxCu.toNat : Int) ≤ st0.vm.cu.toInt →
      ∃ (k : Nat) (ms1 : MState), StepN M k ms0 ms1 ∧ fastStateRel blk blk.blockMaxCu.toNat st0 ms1
  /-- (a.2) Straight-line native fast-path op (advances `rem → rem'` in `fastStateRel`, OR deopts
      on window-guard miss into `coldStateRel`!). -/
  fast_step :
    ∀ (st0 st st' : PackedIrState) (ms : MState) (blk : MachBlock) (rem : Nat),
      fastStateRel blk rem st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = false → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧
        ((∃ rem', fastStateRel blk rem' st' ms') ∨ coldStateRel st0 st' ms')
  /-- (a.3) Fast-path block exit on `endsUnit = true` `.cont` (branch / call / return / fallthrough). -/
  fast_exit_cont :
    ∀ (st0 st st' : PackedIrState) (ms : MState) (blk : MachBlock) (rem : Nat),
      fastStateRel blk rem st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = true → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- (a.4) Fast-path multi-slot `.contSpan` (fused cmp+branch / multi-slot macro). -/
  fast_exit_span :
    ∀ (st0 st st' : PackedIrState) (ms : MState) (blk : MachBlock) (rem d : Nat)
      (shortVm : Nat → VmState),
      fastStateRel blk rem st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- (a.5) Fast-path trap / exit `.halt` (via `FaultDesc` CU refund or `.exit` epilogue). -/
  fast_exit_halt :
    ∀ (st0 st : PackedIrState) (ms : MState) (blk : MachBlock) (rem : Nat)
      (code : ExitCode) (vm' : VmState),
      fastStateRel blk rem st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  /-- (a.6) Fast-path multi-slot `.haltSpan` (mid-macro fault). -/
  fast_exit_haltSpan :
    ∀ (st0 st : PackedIrState) (ms : MState) (blk : MachBlock) (rem d : Nat)
      (code : ExitCode) (vm' : VmState) (shortVm : Nat → VmState),
      fastStateRel blk rem st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  /-- (b.1) Cold-stepper entry (`cu < blockMaxCu` OOC header branch + refund, `cu ≤ 0`,
      cold mid-block `callx` landing pad, or unblocked overrun PC). -/
  cold_enter :
    ∀ (st0 : PackedIrState) (ms0 : MState),
      entryRel st0 ms0 → PackedIrStateValid st0 →
      ¬ machPlanFastEntry plan st0 →
      ∃ (k : Nat) (ms1 : MState), StepN M k ms0 ms1 ∧ coldStateRel st0 st0 ms1
  /-- (b.2) Cold-stepper 1-by-1 interior step (`ColdOp64` / rawText), optionally resuming
      the native fast path (`∃ blk rem', fastStateRel blk rem' st' ms'`) at slice `resumeTarget`! -/
  cold_step :
    ∀ (st0 st st' : PackedIrState) (ms : MState),
      coldStateRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = false → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧
        (coldStateRel st0 st' ms' ∨ ∃ blk rem', fastStateRel blk rem' st' ms')
  /-- (b.3) Cold-stepper exit on `endsUnit = true` `.cont`. -/
  cold_exit_cont :
    ∀ (st0 st st' : PackedIrState) (ms : MState),
      coldStateRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      endsUnit st.vm.pc = true → stepPackedIr ir sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- (b.4) Cold-stepper exit on `.contSpan`. -/
  cold_exit_span :
    ∀ (st0 st st' : PackedIrState) (ms : MState) (d : Nat) (shortVm : Nat → VmState),
      coldStateRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .contSpan d st' shortVm →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  /-- (b.5) Cold-stepper `.halt` (exact 1-by-1 OOC `halt_pc` or trap). -/
  cold_exit_halt :
    ∀ (st0 st : PackedIrState) (ms : MState) (code : ExitCode) (vm' : VmState),
      coldStateRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  /-- (b.6) Cold-stepper `.haltSpan`. -/
  cold_exit_haltSpan :
    ∀ (st0 st : PackedIrState) (ms : MState) (d : Nat) (code : ExitCode) (vm' : VmState)
      (shortVm : Nat → VmState),
      coldStateRel st0 st ms → PackedIrStateValid st0 → PackedIrStateValid st →
      stepPackedIr ir sys st = .haltSpan d code vm' shortVm →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

/-- Lower `MachPlanTargetSimSpec` cleanly onto `CoalescedBlockSimSpec`. -/
def MachPlanTargetSimSpec.toCoalescedBlockSimSpec {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (spec : MachPlanTargetSimSpec M ir plan sys) :
    CoalescedBlockSimSpec M ir sys where
  endsUnit := spec.endsUnit
  entryRel := spec.entryRel
  haltRel  := spec.haltRel
  fastMode := machPlanFastEntry plan
  fastRel  := fun _ st ms => ∃ blk rem, spec.fastStateRel blk rem st ms
  coldRel  := spec.coldStateRel
  enter_fast := fun st0 ms0 hentry hv0 ⟨hcold, blk, hblk, hcu⟩ => by
    obtain ⟨k, ms1, hst, hfast⟩ := spec.fast_header st0 ms0 blk hentry hv0 hcold hblk hcu
    exact ⟨k, ms1, hst, blk, blk.blockMaxCu.toNat, hfast⟩
  enter_cold := spec.cold_enter
  fast_step := fun st0 st st' ms ⟨blk, rem, hfast⟩ hv0 hv hend hstep => by
    obtain ⟨k, ms', hst, hnext⟩ := spec.fast_step st0 st st' ms blk rem hfast hv0 hv hend hstep
    rcases hnext with ⟨rem', hfast'⟩ | hcold'
    · exact ⟨k, ms', hst, Or.inl ⟨blk, rem', hfast'⟩⟩
    · exact ⟨k, ms', hst, Or.inr hcold'⟩
  cold_step := fun st0 st st' ms hcold hv0 hv hend hstep => by
    obtain ⟨k, ms', hst, hnext⟩ := spec.cold_step st0 st st' ms hcold hv0 hv hend hstep
    rcases hnext with hcold' | ⟨blk, rem', hfast'⟩
    · exact ⟨k, ms', hst, Or.inr hcold'⟩
    · exact ⟨k, ms', hst, Or.inl ⟨blk, rem', hfast'⟩⟩
  fast_exit_cont := fun st0 st st' ms ⟨blk, rem, hfast⟩ hv0 hv hend hstep =>
    spec.fast_exit_cont st0 st st' ms blk rem hfast hv0 hv hend hstep
  fast_exit_span := fun st0 st st' ms d shortVm ⟨blk, rem, hfast⟩ hv0 hv hstep =>
    spec.fast_exit_span st0 st st' ms blk rem d shortVm hfast hv0 hv hstep
  fast_exit_halt := fun st0 st ms code vm' ⟨blk, rem, hfast⟩ hv0 hv hstep =>
    spec.fast_exit_halt st0 st ms blk rem code vm' hfast hv0 hv hstep
  fast_exit_haltSpan := fun st0 st ms d code vm' shortVm ⟨blk, rem, hfast⟩ hv0 hv hstep =>
    spec.fast_exit_haltSpan st0 st ms blk rem d code vm' shortVm hfast hv0 hv hstep
  cold_exit_cont     := spec.cold_exit_cont
  cold_exit_span     := spec.cold_exit_span
  cold_exit_halt     := spec.cold_exit_halt
  cold_exit_haltSpan := spec.cold_exit_haltSpan

/-- **Primary Target-Independent Lifter (`MachPlanTargetSimSpec → PackedSegmentSimSpec`):**
    Produces a complete `PackedSegmentSimSpec M packedIrSemantics ir sys` with `step_valid` and
    `PackedUnitPath` induction completely discharged! -/
def MachPlanTargetSimSpec.toPackedSegmentSimSpec {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (spec : MachPlanTargetSimSpec M ir plan sys) :
    PackedSegmentSimSpec M packedIrSemantics ir sys :=
  spec.toCoalescedBlockSimSpec.toPackedSegmentSimSpec

theorem MachPlanTargetSimSpec.whole_run {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (spec : MachPlanTargetSimSpec M ir plan sys) (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : packedIrSemantics.runFuel ir sys fuel vm = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  packedSegmentSim_whole_run spec.toPackedSegmentSimSpec fuel vm ms hentry hrun

theorem MachPlanTargetSimSpec.whole_run_exact {MState : Type} {M : HostMachine MState}
    {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
    (spec : MachPlanTargetSimSpec M ir plan sys) (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : packedIrSemantics.runFuel ir sys fuel vm = .halt code vmFinal)
    (hnontrunc : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms' :=
  packedSegmentSim_whole_run_exact spec.toPackedSegmentSimSpec fuel vm ms hentry hrun hnontrunc

/-- Whole-program execution theorem for any `VerifiedTarget Arch MState packedIrSemantics`. -/
theorem verifiedTarget_whole_run {Arch MState : Type}
    [inst : VerifiedTarget Arch MState packedIrSemantics]
    (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler)
    (hir : PackedIrWf ir) (hplan : CanonicalPlanWf packedIrSemantics ir plan) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm : VmState) (ms : MState) {code : ExitCode} {vmFinal : VmState}
    (hentry : (inst.compile_sim arch ir plan sys hir hplan hsys).entryRel { vm := vm } ms)
    (hrun : packedIrSemantics.runFuel ir sys fuel vm = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧
      StepN (inst.hostMachine arch) k ms ms' ∧
      (inst.compile_sim arch ir plan sys hir hplan hsys).haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) :=
  packedSegmentSim_whole_run (inst.compile_sim arch ir plan sys hir hplan hsys) fuel vm ms hentry hrun

end SimCombinators

/-! ## Part 4: `#trjitt_verify_axioms` Gate (Zero Custom Axioms, Zero `sorry`) -/

#trjitt_verify_axioms FixupListSorted.toDisjoint
#trjitt_verify_axioms FixupListDisjoint.nodup
#trjitt_verify_axioms FixupListDisjoint.other_disjoint
#trjitt_verify_axioms FixupListDisjoint.eq_of_patchOff_eq
#trjitt_verify_axioms FixupListSorted.append
#trjitt_verify_axioms FixupListSorted.concat
#trjitt_verify_axioms CodeBufFixupsWf.toDisjoint
#trjitt_verify_axioms CodeBufFixupsWf.empty
#trjitt_verify_axioms CodeBufFixupsWf.emptyWithCapacity
#trjitt_verify_axioms CodeBufFixupsWf.of_appendBytes
#trjitt_verify_axioms CodeBufFixupsWf.of_pushFixup
#trjitt_verify_axioms CodeBufFixupsWf.emitU8
#trjitt_verify_axioms CodeBufFixupsWf.emitU16LE
#trjitt_verify_axioms CodeBufFixupsWf.emitU32LE
#trjitt_verify_axioms CodeBufFixupsWf.emitI32LE
#trjitt_verify_axioms CodeBufFixupsWf.emitArm64Word
#trjitt_verify_axioms CodeBufFixupsWf.emitArm64Words
#trjitt_verify_axioms CodeBufFixupsWf.emitBytes
#trjitt_verify_axioms CodeBufFixupsWf.markPc
#trjitt_verify_axioms CodeBufFixupsWf.emitRel32Fixup
#trjitt_verify_axioms CodeBufFixupsWf.emitFixupWord
#trjitt_verify_axioms isPrefix_byteArray_append
#trjitt_verify_axioms sliceAt_byteArray_append_right
#trjitt_verify_axioms CodeBufFixupsWf.emitByteArray
#trjitt_verify_axioms CodeBufExtends.refl
#trjitt_verify_axioms CodeBufExtends.trans
#trjitt_verify_axioms CodeBufExtends.of_appendBytes
#trjitt_verify_axioms CodeBufExtends.of_pushFixup
#trjitt_verify_axioms CodeBufExtends.emitU8
#trjitt_verify_axioms CodeBufExtends.emitU16LE
#trjitt_verify_axioms CodeBufExtends.emitU32LE
#trjitt_verify_axioms CodeBufExtends.emitI32LE
#trjitt_verify_axioms CodeBufExtends.emitArm64Word
#trjitt_verify_axioms CodeBufExtends.emitArm64Words
#trjitt_verify_axioms CodeBufExtends.emitBytes
#trjitt_verify_axioms CodeBufExtends.emitByteArray
#trjitt_verify_axioms CodeBufExtends.markPc
#trjitt_verify_axioms CodeBufExtends.emitRel32Fixup
#trjitt_verify_axioms CodeBufExtends.emitFixupWord
#trjitt_verify_axioms CodeBufExtends.mem_fixups
#trjitt_verify_axioms CodeBufExtends.readU32LE_eq
#trjitt_verify_axioms CodeBufExtends.fixups_disjoint_pure_span
#trjitt_verify_axioms isPrefix_pushU64LE
#trjitt_verify_axioms isPrefix_appendColdOocPool
#trjitt_verify_axioms isPrefix_appendColdDeoptPool
#trjitt_verify_axioms sliceAt_append
#trjitt_verify_axioms readU32LE_patchU32LE_disjoint
#trjitt_verify_axioms foldFixupsU32_size
#trjitt_verify_axioms foldFixupsU32_get!_disjoint
#trjitt_verify_axioms foldFixupsU32_sliceAt_disjoint
#trjitt_verify_axioms foldFixupsU32_readU32LE_disjoint
#trjitt_verify_axioms foldFixupsU32_sliceAt_hit
#trjitt_verify_axioms foldFixupsU32_readU32LE_hit
#trjitt_verify_axioms foldFixupsU32_readI32LE_hit
#trjitt_verify_axioms foldFixupsU32_sliceAt_of_pure_span
#trjitt_verify_axioms applyArm64Fixups_eq_foldFixupsU32
#trjitt_verify_axioms applyArm64Fixups_sliceAt_disjoint
#trjitt_verify_axioms applyArm64Fixups_sliceAt_of_pure_span
#trjitt_verify_axioms applyArm64Fixups_sliceAt_hit
#trjitt_verify_axioms applyArm64Fixups_readU32LE_hit
#trjitt_verify_axioms applyArm64Fixups_fetch_inst_hit
#trjitt_verify_axioms applyArm64Fixups_programLoadedAt_of_pure_span
#trjitt_verify_axioms applyX64Rel32Fixups_eq_foldFixupsU32
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_disjoint
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_of_pure_span
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_hit
#trjitt_verify_axioms applyX64Rel32Fixups_readI32LE_hit
#trjitt_verify_axioms applyX64Rel32Fixups_readI32LE_pcTable_hit
#trjitt_verify_axioms applyX64Rel32Fixups_bytesAt_of_pure_span
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_opcode_plus_rel32
#trjitt_verify_axioms applyX64Rel32Fixups_bytesAt_opcode_plus_rel32
#trjitt_verify_axioms packedSemantics_step_valid
#trjitt_verify_axioms packedSemantics_cu_le_zero
#trjitt_verify_axioms packedSegmentSim_whole_run_state
#trjitt_verify_axioms packedSegmentSim_whole_run
#trjitt_verify_axioms packedSegmentSim_whole_run_exact
#trjitt_verify_axioms cu_preDeduct_invariant
#trjitt_verify_axioms cu_variable_macro_refund_invariant
#trjitt_verify_axioms cu_fault_refund_exact
#trjitt_verify_axioms cu_block_exit_zero_rem
#trjitt_verify_axioms cu_ooc_header_refund_restore
#trjitt_verify_axioms int64_sub_nat_toInt_exact
#trjitt_verify_axioms cu_fast_path_no_ooc
#trjitt_verify_axioms cu_pure_ooc_formula
#trjitt_verify_axioms packedUnitPath_allTrue_eq
#trjitt_verify_axioms PerSlotSimSpec.whole_run
#trjitt_verify_axioms packedUnitPath_valid
#trjitt_verify_axioms CoalescedBlockSimSpec.path_sound
#trjitt_verify_axioms CoalescedBlockSimSpec.whole_run
#trjitt_verify_axioms findMachBlock_some_mem
#trjitt_verify_axioms findMachBlock_some_wf
#trjitt_verify_axioms findEnclosingBlock_some_bounds
#trjitt_verify_axioms MachPlanTargetSimSpec.whole_run
#trjitt_verify_axioms MachPlanTargetSimSpec.whole_run_exact
#trjitt_verify_axioms verifiedTarget_whole_run

end Trjitt.Backend.TargetCfgSim
