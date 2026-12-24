import Trjitt.Backend.X64SliceSim

/-!
# Branch sites of the x86-64 driver in the relaxed image

A jump the driver emits takes one of three shapes in the image `finalizeX64CodeBuf` produces:
a relaxable fixup resolved to `rel8` or `rel32`, a relaxable fixup a later short back edge
pinned to `rel32`, or a short back edge emitted directly as `rel8`.

`emitBackEdge` rewrites the kinds of fixups already recorded (`pinBranchWidths`). `pin_spec`
says what it rewrites; `ext_emitBackEdge` says the result still extends the cursor;
`backEdge_rigid` says why it rewrites: no relaxation between the target and the back edge can
shrink, so `x64RemapOff` is an exact shift on that span and the `rel8` displacement written
before relaxation is the right one after it.

`jmpSite`, `jccSite`, `jmpSite_backEdge` and `jccSite_backEdge` give the `X64RelaxedJmpAt` /
`X64RelaxedJccAt` fact of each shape with the landing offset identified as the remapped offset
of the bound target. `jmpSite_local` is the case split `emitLocalBranch` makes, and
`sim_ja_emitted`, `sim_header_emitted` and `sim_block_emitted` are `sim_ja`, `sim_header` and
`sim_block` at the calls `emitX64SliceBody` and the block header make, with no site hypothesis.
-/

namespace Trjitt.Backend.X64BranchSites

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim (byteArray_get!_set!_self byteArray_get!_set!_ne)
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.Arm64SliceSim (ContPath)

/-! ## Fixups by index -/

theorem fixups_mem {b : CodeBuf} {i : Nat} (hi : i < b.fixups.size) :
    b.fixups[i]! ∈ b.fixups.toList := by
  rw [getElem!_pos _ i hi, ← Array.getElem_toList (h := hi)]
  exact List.getElem_mem _

theorem wf_inBounds {b : CodeBuf} (hw : CodeBufFixupsWf b) {i : Nat} (hi : i < b.fixups.size) :
    b.fixups[i]!.1.toNat + 4 ≤ b.bytes.size :=
  hw.inBounds _ (fixups_mem hi)

theorem wf_sorted {b : CodeBuf} (hw : CodeBufFixupsWf b) {i j : Nat} (hij : i < j)
    (hj : j < b.fixups.size) : b.fixups[i]!.1.toNat + 4 ≤ b.fixups[j]!.1.toNat := by
  have hi : i < b.fixups.size := by omega
  have hs := hw.sorted
  unfold FixupListSorted at hs
  rw [List.pairwise_iff_getElem] at hs
  have h := hs i j (by simpa using hi) (by simpa using hj) hij
  rw [Array.getElem_toList, Array.getElem_toList, ← getElem!_pos _ i hi,
    ← getElem!_pos _ j hj] at h
  exact h

theorem wf_of_idx {b : CodeBuf}
    (hb : ∀ i, i < b.fixups.size → b.fixups[i]!.1.toNat + 4 ≤ b.bytes.size)
    (hs : ∀ i j, i < j → j < b.fixups.size →
      b.fixups[i]!.1.toNat + 4 ≤ b.fixups[j]!.1.toNat) : CodeBufFixupsWf b where
  inBounds := fun f hf => by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hf
    have hi' : i < b.fixups.size := by simpa using hi
    have hb' := hb i hi'
    have hgi : b.fixups.toList[i] = b.fixups[i]! := by
      rw [Array.getElem_toList, getElem!_pos _ i hi']
    rw [hgi] at heq
    subst heq
    exact hb'
  sorted := by
    unfold FixupListSorted
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < b.fixups.size := by simpa using hi
    have hj' : j < b.fixups.size := by simpa using hj
    have h := hs i j hij hj'
    rw [getElem!_pos _ i hi', getElem!_pos _ j hj'] at h
    rw [Array.getElem_toList, Array.getElem_toList]
    exact h

theorem fixups_size (b : CodeBuf) : b.fixups.size = b.fixupData.size := Array.size_ofFn

theorem fixups_read (b : CodeBuf) {i : Nat} (hi : i < b.fixupData.size) :
    b.fixups[i]! = b.fixupData.read i := by
  have hi' : i < b.fixups.size := by rw [fixups_size]; exact hi
  rw [getElem!_pos _ i hi']
  simp [CodeBuf.fixups, FixupSlab.toArray]

/-! ## Emission that records no new fixup -/

/-- A cursor extension that records no new fixup leaves a well-formed cursor well formed. -/
theorem wf_of_ext_count {b b' : CodeBuf} (hw : CodeBufFixupsWf b) (ext : X64Ext b b')
    (hcount : b'.fixups.size = b.fixups.size) : CodeBufFixupsWf b' := by
  refine wf_of_idx (fun i hi => ?_) (fun i j hij hj => ?_)
  · rw [(ext.same i (by omega)).1]
    have h1 := wf_inBounds hw (i := i) (by omega)
    have h2 := ext.bytes.1
    omega
  · rw [(ext.same i (by omega)).1, (ext.same j (by omega)).1]
    exact wf_sorted hw hij (by omega)

/-- No rewrite span of the final buffer meets the bytes appended by an extension that
    records no new fixup. `X64Ext.pure_span` is the case of unchanged kinds. -/
theorem ext_span {b b' cb : CodeBuf} (hw : CodeBufFixupsWf b) (hb : X64Ext b b')
    (hcount : b'.fixups.size = b.fixups.size) (ext : X64Ext b' cb) :
    ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ b.bytes.size ∨
        b'.bytes.size ≤ x64FixupSpanStart cb.fixups[i]! := by
  intro i hi
  by_cases hlt : i < b'.fixups.size
  · left
    rw [(ext.same i hlt).1, (hb.same i (by omega)).1]
    exact wf_inBounds hw (by omega)
  · right
    exact ext.later i (by omega) hi

/-- Transport through relaxation of the bytes appended by an extension that records no new
    fixup, whether or not it pinned earlier ones. -/
theorem emittedAt_ext {b b' cb : CodeBuf} (offs : Array UInt32) (tid : UInt32)
    (hw : CodeBufFixupsWf b) (hb : X64Ext b b') (hcount : b'.fixups.size = b.fixups.size)
    (ext : X64Ext b' cb) (wf : X64RelaxFixupsWf cb) :
    EmittedAt b b' (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ∧
    x64RemapOff cb offs b'.bytes.size =
      x64RemapOff cb offs b.bytes.size + (b'.bytes.size - b.bytes.size) := by
  have hle : b.bytes.size ≤ b'.bytes.size := hb.bytes.1
  have hpure := ext_span hw hb hcount ext
  let len := b'.bytes.size - b.bytes.size
  let bs : List UInt8 := (List.range len).map (fun i => b'.bytes.get! (b.bytes.size + i))
  have hlen : bs.length = len := by simp [bs]
  have hs : X64BytesAt cb.bytes b.bytes.size bs := by
    refine ⟨by rw [hlen]; have := ext.bytes.1; omega, fun i hi => ?_⟩
    have hi' : i < len := by rw [← hlen]; exact hi
    rw [ext.bytes.2 (b.bytes.size + i) (by omega)]
    simp [bs]
  have hdisj : ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ b.bytes.size ∨
        b.bytes.size + bs.length ≤ x64FixupSpanStart cb.fixups[i]! := by
    intro i hi
    rcases hpure i hi with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hlen]; omega)
  have hfin := finalizeX64CodeBuf_pure_x64BytesAt (targetOffs := offs) (pcTableTargetId := tid)
    wf hs hdisj
  refine ⟨⟨hle, by have := hfin.1; rw [hlen] at this; exact this, fun i hi => ?_⟩, ?_⟩
  · have hi' : i < bs.length := by rw [hlen]; exact hi
    rw [hfin.2 i hi']
    simp [bs]
  · have h := x64RemapOff_pure_span_add wf offs (off := b.bytes.size) (len := len)
      (fun i hi => by
        rcases hpure i hi with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
    have he : b.bytes.size + len = b'.bytes.size := by omega
    rw [he] at h
    exact h

/-! ## `pinBranchWidths` -/

theorem baRead_set_ne (data : ByteArray) (p off : Nat) (v : UInt8) (h : p < off ∨ off + 4 ≤ p) :
    Trjitt.FastByteSlab.baReadU32LE (data.set! p v) off =
      Trjitt.FastByteSlab.baReadU32LE data off := by
  unfold Trjitt.FastByteSlab.baReadU32LE
  rw [ByteArray.size_set!]
  split
  · rw [byteArray_get!_set!_ne _ p off _ (by omega),
      byteArray_get!_set!_ne _ p (off + 1) _ (by omega),
      byteArray_get!_set!_ne _ p (off + 2) _ (by omega),
      byteArray_get!_set!_ne _ p (off + 3) _ (by omega)]
  · rfl

theorem get!_oob (b : ByteArray) (i : Nat) (h : ¬ i < b.size) : b.get! i = 0 := by
  change b.data[i]! = 0
  rw [getElem!_neg b.data i h]
  rfl

theorem read_def (s : FixupSlab) (j : Nat) :
    s.read j = (Trjitt.FastByteSlab.baReadU32LE s.data (j * 9),
      Trjitt.FastByteSlab.baReadU32LE s.data (j * 9 + 4), s.data.get! (j * 9 + 8)) := rfl

/-- The body of one iteration of `pinBranchWidths`: record `i` loses its relaxable kind. -/
def pinOne (fs : FixupSlab) (i : Nat) : FixupSlab :=
  if fs.data.get! (9 * i + 8) == fixupKindJmpRelax ||
      fs.data.get! (9 * i + 8) == fixupKindJccRelax then
    ⟨fs.data.set! (9 * i + 8) fixupKindRel32, by rw [ByteArray.size_set!]; exact fs.aligned⟩
  else fs

theorem pinBranchWidths_succ (t n : Nat) (fs : FixupSlab) :
    pinBranchWidths t (n + 1) fs =
      if (Trjitt.FastByteSlab.baReadU32LE fs.data (9 * n)).toNat < t then fs
      else pinBranchWidths t n (pinOne fs n) := by
  rw [pinBranchWidths]
  rfl

theorem pinOne_data (fs : FixupSlab) (i : Nat) :
    (pinOne fs i).data = fs.data ∨
      ((fs.data.get! (9 * i + 8) = fixupKindJmpRelax ∨
          fs.data.get! (9 * i + 8) = fixupKindJccRelax) ∧
        (pinOne fs i).data = fs.data.set! (9 * i + 8) fixupKindRel32) := by
  unfold pinOne
  split
  · rename_i hc
    right
    refine ⟨?_, rfl⟩
    simpa [Bool.or_eq_true, beq_iff_eq] using hc
  · exact Or.inl rfl

theorem pinOne_keep (fs : FixupSlab) (i : Nat)
    (h : ¬ (fs.data.get! (9 * i + 8) = fixupKindJmpRelax ∨
      fs.data.get! (9 * i + 8) = fixupKindJccRelax)) : pinOne fs i = fs := by
  unfold pinOne
  rw [ite_eq_right]
  simpa [Bool.or_eq_true, beq_iff_eq] using h

theorem pinOne_pos (fs : FixupSlab) (i j : Nat) :
    ((pinOne fs i).read j).1 = (fs.read j).1 ∧ ((pinOne fs i).read j).2.1 = (fs.read j).2.1 := by
  rw [read_def, read_def]
  rcases pinOne_data fs i with h | ⟨_, h⟩
  · rw [h]
    exact ⟨rfl, rfl⟩
  · rw [h]
    exact ⟨baRead_set_ne _ _ _ _ (by omega), baRead_set_ne _ _ _ _ (by omega)⟩

theorem pinOne_kind_ne (fs : FixupSlab) {i j : Nat} (hne : j ≠ i) :
    ((pinOne fs i).read j).2.2 = (fs.read j).2.2 := by
  rw [read_def, read_def]
  rcases pinOne_data fs i with h | ⟨_, h⟩
  · rw [h]
  · rw [h]
    exact byteArray_get!_set!_ne _ _ _ _ (by omega)

theorem pinOne_kind_self (fs : FixupSlab) (i : Nat) :
    ((pinOne fs i).read i).2.2 ≠ fixupKindJmpRelax ∧
    ((pinOne fs i).read i).2.2 ≠ fixupKindJccRelax ∧
    (((pinOne fs i).read i).2.2 = (fs.read i).2.2 ∨
      (((fs.read i).2.2 = fixupKindJmpRelax ∨ (fs.read i).2.2 = fixupKindJccRelax) ∧
        ((pinOne fs i).read i).2.2 = fixupKindRel32)) := by
  have hk : ∀ s : FixupSlab, (s.read i).2.2 = s.data.get! (9 * i + 8) := fun s => by
    rw [read_def, Nat.mul_comm]
  by_cases hc : fs.data.get! (9 * i + 8) = fixupKindJmpRelax ∨
      fs.data.get! (9 * i + 8) = fixupKindJccRelax
  · have hin : 9 * i + 8 < fs.data.size := by
      refine Decidable.byContradiction (fun hn => ?_)
      rw [get!_oob _ _ hn] at hc
      revert hc
      decide
    have hd : (pinOne fs i).data = fs.data.set! (9 * i + 8) fixupKindRel32 := by
      rcases pinOne_data fs i with h | ⟨_, h⟩
      · unfold pinOne at h ⊢
        rw [ite_eq_left (by simpa [Bool.or_eq_true, beq_iff_eq] using hc)]
      · exact h
    have hset : ((pinOne fs i).read i).2.2 = fixupKindRel32 := by
      rw [hk, hd]
      exact byteArray_get!_set!_self _ _ _ hin
    rw [hset, hk fs]
    exact ⟨by decide, by decide, Or.inr ⟨hc, rfl⟩⟩
  · rw [pinOne_keep fs i hc, hk fs]
    exact ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h), Or.inl rfl⟩

/-- **What `pinBranchWidths` does.** Walking down from record `n`, it stops at the first
    record whose patch offset is below `t`. Every record keeps its patch offset and target;
    a kind changes only from relaxable to `rel32`; records from `n` up are untouched; and a
    record all of whose successors below `n` sit at or after `t` is no longer relaxable. -/
theorem pin_spec (t : Nat) : ∀ (n : Nat) (fs : FixupSlab),
    (∀ j, Pinned (fs.read j) ((pinBranchWidths t n fs).read j)) ∧
    (∀ j, n ≤ j → (pinBranchWidths t n fs).read j = fs.read j) ∧
    (∀ j, j < n → (∀ k, j ≤ k → k < n → t ≤ (fs.read k).1.toNat) →
      ((pinBranchWidths t n fs).read j).2.2 ≠ fixupKindJmpRelax ∧
      ((pinBranchWidths t n fs).read j).2.2 ≠ fixupKindJccRelax) := by
  intro n
  induction n with
  | zero =>
    intro fs
    exact ⟨fun _ => Pinned.refl _, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro fs
    rw [pinBranchWidths_succ]
    by_cases hlt : (Trjitt.FastByteSlab.baReadU32LE fs.data (9 * n)).toNat < t
    · rw [ite_eq_left hlt]
      refine ⟨fun _ => Pinned.refl _, fun _ _ => rfl, fun j hj hall => ?_⟩
      have h := hall n (by omega) (by omega)
      have hr : (fs.read n).1 = Trjitt.FastByteSlab.baReadU32LE fs.data (9 * n) := by
        rw [read_def, Nat.mul_comm]
      rw [hr] at h
      omega
    · rw [ite_eq_right hlt]
      obtain ⟨hA, hC, hB⟩ := ih (pinOne fs n)
      have hone : ∀ j, Pinned (fs.read j) ((pinOne fs n).read j) := fun j => by
        obtain ⟨h1, h2⟩ := pinOne_pos fs n j
        refine ⟨h1, h2, ?_⟩
        by_cases hj : j = n
        · subst hj
          exact (pinOne_kind_self fs j).2.2
        · exact Or.inl (pinOne_kind_ne fs hj)
      refine ⟨fun j => (hone j).trans (hA j), fun j hj => ?_, fun j hj hall => ?_⟩
      · rw [hC j (by omega)]
        obtain ⟨h1, h2⟩ := pinOne_pos fs n j
        exact Prod.ext h1 (Prod.ext h2 (pinOne_kind_ne fs (by omega)))
      · by_cases hjn : j = n
        · subst hjn
          rw [hC j (Nat.le_refl _)]
          exact ⟨(pinOne_kind_self fs j).1, (pinOne_kind_self fs j).2.1⟩
        · exact hB j (by omega) (fun k hk1 hk2 => by
            rw [(pinOne_pos fs n k).1]
            exact hall k hk1 (by omega))

/-! ## `emitBackEdge` -/

theorem emitBackEdge_fixupData (b : CodeBuf) (cc : Option X64Cond) (target : UInt32) :
    (emitBackEdge b cc target).fixupData =
      pinBranchWidths target.toNat b.fixupData.size b.fixupData := by
  cases b
  cases cc <;> rfl

theorem emitBackEdge_none_bytes (b : CodeBuf) (target : UInt32) :
    (emitBackEdge b none target).bytes = CodeBuf.pushBytes b.bytes
      ((jmpRel8 (Int8.ofInt ((target.toNat : Int) - ((b.bytes.size + 2 : Nat) : Int)))).map
        byteToU8) := by
  cases b
  rfl

theorem emitBackEdge_some_bytes (b : CodeBuf) (c : X64Cond) (target : UInt32) :
    (emitBackEdge b (some c) target).bytes = CodeBuf.pushBytes b.bytes
      ((jccRel8 c (Int8.ofInt ((target.toNat : Int) - ((b.bytes.size + 2 : Nat) : Int)))).map
        byteToU8) := by
  cases b
  rfl

theorem emitBackEdge_size (b : CodeBuf) (cc : Option X64Cond) (target : UInt32) :
    (emitBackEdge b cc target).bytes.size = b.bytes.size + 2 := by
  cases cc with
  | none => rw [emitBackEdge_none_bytes, CodeBuf.pushBytes_size]; rfl
  | some c => rw [emitBackEdge_some_bytes, CodeBuf.pushBytes_size]; rfl

theorem emitBackEdge_count (b : CodeBuf) (cc : Option X64Cond) (target : UInt32) :
    (emitBackEdge b cc target).fixups.size = b.fixups.size := by
  rw [fixups_size, fixups_size, emitBackEdge_fixupData]
  exact pinBranchWidths_size _ _ _

theorem emitBackEdge_pinned (b : CodeBuf) (cc : Option X64Cond) (target : UInt32) {i : Nat}
    (hi : i < b.fixups.size) : Pinned b.fixups[i]! (emitBackEdge b cc target).fixups[i]! := by
  have hi1 : i < b.fixupData.size := by rw [← fixups_size]; exact hi
  have hi2 : i < (emitBackEdge b cc target).fixupData.size := by
    rw [← fixups_size, emitBackEdge_count]; exact hi
  rw [fixups_read b hi1, fixups_read _ hi2, emitBackEdge_fixupData]
  exact (pin_spec _ _ _).1 i

/-- **A short back edge extends the cursor.** It appends two bytes and pins earlier
    relaxable fixups in place; `X64Ext` is the relation that survives the pinning. -/
theorem ext_emitBackEdge (b : CodeBuf) (cc : Option X64Cond) (target : UInt32) :
    X64Ext b (emitBackEdge b cc target) := by
  refine ⟨?_, by rw [emitBackEdge_count]; exact Nat.le_refl _,
    fun i hi => emitBackEdge_pinned b cc target hi,
    fun i h1 h2 => by rw [emitBackEdge_count] at h2; omega⟩
  cases cc with
  | none => rw [emitBackEdge_none_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
  | some c => rw [emitBackEdge_some_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem wf_emitBackEdge {b : CodeBuf} (hw : CodeBufFixupsWf b) (cc : Option X64Cond)
    (target : UInt32) : CodeBufFixupsWf (emitBackEdge b cc target) :=
  wf_of_ext_count hw (ext_emitBackEdge b cc target) (emitBackEdge_count b cc target)

/-- After a short back edge to `target`, no fixup of the cursor at or after `target` is
    relaxable. -/
theorem emitBackEdge_noRelax {b : CodeBuf} (hw : CodeBufFixupsWf b) (cc : Option X64Cond)
    (target : UInt32) {i : Nat} (hi : i < b.fixups.size)
    (hge : target.toNat ≤ b.fixups[i]!.1.toNat) :
    (emitBackEdge b cc target).fixups[i]!.2.2 ≠ fixupKindJmpRelax ∧
    (emitBackEdge b cc target).fixups[i]!.2.2 ≠ fixupKindJccRelax := by
  have hi1 : i < b.fixupData.size := by rw [← fixups_size]; exact hi
  have hi2 : i < (emitBackEdge b cc target).fixupData.size := by
    rw [← fixups_size, emitBackEdge_count]; exact hi
  rw [fixups_read _ hi2, emitBackEdge_fixupData]
  refine (pin_spec _ _ _).2.2 i hi1 (fun k hk1 hk2 => ?_)
  rw [← fixups_read b hk2]
  by_cases hik : k = i
  · subst hik
    exact hge
  · have := wf_sorted hw (i := i) (j := k) (by omega) (by rw [fixups_size]; exact hk2)
    omega

/-! ## Relaxation is rigid across a pinned span -/

theorem saved_zero_of_kind (offs : Array UInt32) {f : Fixup}
    (h2 : f.2.2 ≠ fixupKindJmpRelax) (h3 : f.2.2 ≠ fixupKindJccRelax) :
    x64FixupSaved offs f = 0 := by
  have hne2 : (f.2.2 == fixupKindJmpRelax) = false := beq_eq_false_iff_ne.mpr h2
  have hne3 : (f.2.2 == fixupKindJccRelax) = false := beq_eq_false_iff_ne.mpr h3
  have hsh : x64FixupShrinks offs f = false := by
    unfold x64FixupShrinks
    dsimp only
    simp only [hne2, hne3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  unfold x64FixupSaved
  simp only [hsh, Bool.false_eq_true, ↓reduceIte]

/-- Two offsets with no shrinking fixup ending strictly between them have the same
    cumulative saving. -/
theorem savedUpTo_congr (cb : CodeBuf) (offs : Array UInt32) {lo hi : Nat}
    (h : ∀ i, i < cb.fixups.size →
      (cb.fixups[i]!.1.toNat + 4 ≤ lo ∧ cb.fixups[i]!.1.toNat + 4 ≤ hi) ∨
      (lo < cb.fixups[i]!.1.toNat + 4 ∧ hi < cb.fixups[i]!.1.toNat + 4) ∨
      x64FixupSaved offs cb.fixups[i]! = 0) :
    x64SavedUpTo cb offs hi = x64SavedUpTo cb offs lo := by
  unfold x64SavedUpTo
  refine foldRange_rel (R := fun _ a b => a = b) rfl (fun i a b hi hab => ?_)
  subst hab
  rcases h i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h0
  · rw [ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [h0]
    simp

/-- **What pinning is for.** After a short back edge to `target` is emitted from a
    well-formed cursor, in every buffer extending it relaxation shifts the span from the
    target to the end of the back edge rigidly: nothing in between can still shrink. The
    target must not lie inside a displacement field of the cursor. -/
theorem backEdge_rigid {b cb : CodeBuf} {cc : Option X64Cond} {target : UInt32}
    (offs : Array UInt32) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitBackEdge b cc target) cb) (hle : target.toNat ≤ b.bytes.size)
    (hvalid : ∀ i, i < b.fixups.size →
      b.fixups[i]!.1.toNat + 4 ≤ target.toNat ∨ target.toNat ≤ b.fixups[i]!.1.toNat) :
    x64RemapOff cb offs (emitBackEdge b cc target).bytes.size =
      x64RemapOff cb offs target.toNat +
        ((emitBackEdge b cc target).bytes.size - target.toNat) := by
  have hsz := emitBackEdge_size b cc target
  have hcount := emitBackEdge_count b cc target
  have hS : x64SavedUpTo cb offs (emitBackEdge b cc target).bytes.size =
      x64SavedUpTo cb offs target.toNat := by
    refine savedUpTo_congr cb offs (fun i hi => ?_)
    by_cases hlt : i < (emitBackEdge b cc target).fixups.size
    · have hib : i < b.fixups.size := by rw [hcount] at hlt; exact hlt
      have hp := ext.same i hlt
      have hp0 := emitBackEdge_pinned b cc target hib
      have hpos : cb.fixups[i]!.1 = b.fixups[i]!.1 := hp.1.trans hp0.1
      rcases hvalid i hib with h | h
      · left
        rw [hpos]
        exact ⟨h, by omega⟩
      · right; right
        obtain ⟨n2, n3⟩ := emitBackEdge_noRelax hw cc target hib h
        have hk : cb.fixups[i]!.2.2 = (emitBackEdge b cc target).fixups[i]!.2.2 := by
          rcases hp.2.2 with e | ⟨r, _⟩
          · exact e
          · rcases r with r | r
            · exact absurd r n2
            · exact absurd r n3
        exact saved_zero_of_kind offs (by rw [hk]; exact n2) (by rw [hk]; exact n3)
    · right; left
      have h1 := ext.later i (by omega) hi
      have h2 := x64FixupSpanStart_le cb.fixups[i]!
      omega
  have hself := x64SavedUpTo_le_self wf offs target.toNat
  unfold x64RemapOff
  rw [hS]
  omega

/-! ## The three shapes of a jump site -/

/-- A cursor of the emission is an instruction boundary of every buffer extending it. -/
theorem valid_of_cursor {bT cb : CodeBuf} (hw : CodeBufFixupsWf bT) (ext : X64Ext bT cb) :
    ValidX64TargetOff cb bT.bytes.size :=
  ⟨ext.bytes.1, fun i hi => by
    by_cases hlt : i < bT.fixups.size
    · left
      rw [(ext.same i hlt).1]
      exact wf_inBounds hw hlt
    · right
      exact ext.later i (by omega) hi⟩

theorem valid_zero (cb : CodeBuf) : ValidX64TargetOff cb 0 :=
  ⟨Nat.zero_le _, fun _ _ => Or.inr (Nat.zero_le _)⟩

theorem emitRel32Fixup_size (b : CodeBuf) (tid : UInt32) (kind : UInt8) :
    (b.emitRel32Fixup tid kind).bytes.size = b.bytes.size + 4 := by
  simp [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE]

theorem emitJmpRelaxFixup_size (b : CodeBuf) (tid : UInt32) :
    (emitJmpRelaxFixup b tid).bytes.size = b.bytes.size + 5 := by
  have h1 : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
  change ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindJmpRelax).bytes.size = _
  rw [emitRel32Fixup_size, h1]

theorem emitJccRelaxFixup_size (b : CodeBuf) (cc : X64Cond) (tid : UInt32) :
    (emitJccRelaxFixup b cc tid).bytes.size = b.bytes.size + 6 := by
  have h1 : ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size = b.bytes.size + 2 := by
    change ((b.bytes.push 0x0F).push _).size = _
    rw [ByteArray.size_push, ByteArray.size_push]
  change (((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).emitRel32Fixup tid
    fixupKindJccRelax).bytes.size = _
  rw [emitRel32Fixup_size, h1]

/-- The record `emitRel32Fixup` appends, and the ones before it. -/
theorem emitRel32Fixup_fixups (b : CodeBuf) (tid : UInt32) (kind : UInt8) :
    (b.emitRel32Fixup tid kind).fixups = b.fixups.push (b.bytes.size.toUInt32, tid, kind) :=
  CodeBuf.toArray_pushFixup b.fixupData _ _ _

/-- The fixup the final buffer holds for a fixup the cursor `b1` recorded last, when `b1`
    appended opcode bytes to the well-formed cursor `b` without recording anything else. -/
theorem lastFixup_final {b b1 cb : CodeBuf} {tid : UInt32} {kind : UInt8}
    (hfix1 : b1.fixups = b.fixups) (ext : X64Ext (b1.emitRel32Fixup tid kind) cb)
    (hsize : b1.bytes.size < 2 ^ 32) :
    b.fixups.size < cb.fixups.size ∧
    cb.fixups[b.fixups.size]!.1.toNat = b1.bytes.size ∧
    cb.fixups[b.fixups.size]!.2.1 = tid ∧
    (cb.fixups[b.fixups.size]!.2.2 = kind ∨
      ((kind = fixupKindJmpRelax ∨ kind = fixupKindJccRelax) ∧
        cb.fixups[b.fixups.size]!.2.2 = fixupKindRel32)) := by
  have hfx := emitRel32Fixup_fixups b1 tid kind
  have hsz : (b1.emitRel32Fixup tid kind).fixups.size = b.fixups.size + 1 := by
    rw [hfx, Array.size_push, hfix1]
  have hk : b.fixups.size < cb.fixups.size := by have := ext.count; omega
  have hp := ext.same b.fixups.size (by omega)
  have hlast : (b1.emitRel32Fixup tid kind).fixups[b.fixups.size]! =
      (b1.bytes.size.toUInt32, tid, kind) := by
    rw [hfx, getElem!_pos _ _ (by rw [Array.size_push, hfix1]; omega)]
    simp [hfix1]
  rw [hlast] at hp
  obtain ⟨p1, p2, p3⟩ := hp
  exact ⟨hk, by rw [p1]; exact toUInt32_toNat_of_lt hsize, p2, p3⟩

/-- The fixups of the final buffer other than the one recorded last by `b1.emitRel32Fixup`
    leave the opcode bytes `b → b1` alone. -/
theorem opcode_disjoint {b b1 cb : CodeBuf} {tid : UInt32} {kind : UInt8}
    (hw : CodeBufFixupsWf b) (hfix1 : b1.fixups = b.fixups)
    (ext : X64Ext (b1.emitRel32Fixup tid kind) cb) (wf : X64RelaxFixupsWf cb) :
    ∀ i, i < cb.fixups.size → i ≠ b.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ b.bytes.size ∨
        cb.fixups[b.fixups.size]!.1.toNat + 4 ≤ x64FixupSpanStart cb.fixups[i]! := by
  intro i hi hne
  have hfx := emitRel32Fixup_fixups b1 tid kind
  by_cases hlt : i < b.fixups.size
  · left
    have hp := ext.same i (by rw [hfx, Array.size_push, hfix1]; omega)
    have hget : (b1.emitRel32Fixup tid kind).fixups[i]! = b.fixups[i]! := by
      rw [hfx, getElem!_pos _ i (by rw [Array.size_push, hfix1]; omega),
        Array.getElem_push_lt (by rw [hfix1]; exact hlt), getElem!_pos _ i hlt]
      simp [hfix1]
    rw [hp.1, hget]
    exact wf_inBounds hw hlt
  · right
    exact wf.ordered_lt (i := b.fixups.size) (j := i) (by omega) hi

/-- **A relaxable jump in the relaxed image.** Whether relaxation shrank it, left it wide, or
    a later short back edge pinned it, the jump recorded at the well-formed cursor `b` stands
    at the remapped offset of `b`, falls through to the remapped end of its five bytes, and
    lands on the remapped offset bound to its target id. -/
theorem jmpSite {b cb : CodeBuf} {offs : Array UInt32} {ptid tid : UInt32}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJmpRelaxFixup b tid) cb)
    (htid : tid.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tid.toNat]!.toNat) :
    X64RelaxedJmpAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs (emitJmpRelaxFixup b tid).bytes.size)
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) := by
  have hsz := emitJmpRelaxFixup_size b tid
  have h1 : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
  have hcb : b.bytes.size + 5 ≤ cb.bytes.size := by have := ext.bytes.1; omega
  have hlt32 := wf.sizeLt
  have ext' : X64Ext ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindJmpRelax) cb := ext
  have hsz' : ((b.emitU8 0xE9).emitRel32Fixup tid fixupKindJmpRelax).bytes.size =
      b.bytes.size + 5 := hsz
  obtain ⟨hk, hpos, htg, hkind⟩ :=
    lastFixup_final (b := b) (b1 := b.emitU8 0xE9) rfl ext' (by omega)
  rw [h1] at hpos
  have hopc : cb.bytes.get! b.bytes.size = 0xE9 := by
    rw [ext'.bytes.2 b.bytes.size (by omega),
      (CodeBuf.isPrefix_emitRel32Fixup (b.emitU8 0xE9) tid fixupKindJmpRelax).2 b.bytes.size
        (by omega)]
    exact CodeBuf.byteArray_get!_push_self b.bytes 0xE9
  generalize hg : cb.fixups[b.fixups.size]! = g at hpos htg hkind
  obtain ⟨gp, gt, gk⟩ := g
  dsimp only at hpos htg hkind
  subst htg
  have hsrc : gp.toNat - 1 = b.bytes.size := by omega
  have hfall : gp.toNat + 4 = (emitJmpRelaxFixup b gt).bytes.size := by omega
  rcases hkind with hkind | ⟨_, hkind⟩
  · subst hkind
    have h := finalizeX64CodeBuf_relaxJmp_x64BytesAt (pcTableTargetId := ptid) wf hk hg
      (by rw [hsrc]; exact hopc) htid hv
    rw [hsrc, hfall] at h
    exact h
  · subst hkind
    have hdisj := opcode_disjoint (b1 := b.emitU8 0xE9) hw rfl ext' wf
    have h := finalizeX64CodeBuf_fixedRel32_x64BytesAt (pcTableTargetId := ptid)
      (opcBytes := [0xE9]) wf hk hg (by decide) (by decide) (by decide)
      (by change 1 ≤ gp.toNat; omega)
      (by
        change X64BytesAt cb.bytes (gp.toNat - 1) [0xE9]
        rw [hsrc]
        exact (x64BytesAt_singleton ..).mpr ⟨by omega, hopc⟩)
      (fun i hi => by
        change cb.fixups[i]!.1.toNat + 4 ≤ gp.toNat - 1 ∨ _
        by_cases hik : i = b.fixups.size
        · right
          subst hik
          rw [hg]
          exact Nat.le_refl _
        · rcases hdisj i hi hik with h | h
          · exact Or.inl (by omega)
          · right
            rw [hg] at h
            change gp.toNat + 4 ≤ _ at h
            omega)
      htid hv.1
    dsimp only at h
    change x64RemapOff cb offs (gp.toNat + 4) = x64RemapOff cb offs (gp.toNat - 1) + 1 + 4 ∧ _ at h
    rw [hsrc, hfall] at h
    right
    refine ⟨by omega, ?_⟩
    have henc : ∀ d, (jmpRel32 d).map byteToU8 = [0xE9] ++ CodeBuf.i32LEBytes d := fun d => by
      rw [← le32i_map_byteToU8_eq]
      rfl
    rw [henc]
    have h2 := h.2
    change X64BytesAt _ (x64RemapOff cb offs (gp.toNat - 1)) _ at h2
    rw [hsrc] at h2
    exact h2

/-- **A relaxable conditional branch in the relaxed image**, in any of its three widths. -/
theorem jccSite {b cb : CodeBuf} {offs : Array UInt32} {ptid tid : UInt32} (cc : X64Cond)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup b cc tid) cb)
    (htid : tid.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tid.toNat]!.toNat) :
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 cc (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs (emitJccRelaxFixup b cc tid).bytes.size)
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) := by
  have hsz := emitJccRelaxFixup_size b cc tid
  let op : UInt8 := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
  have h1 : ((b.emitU8 0x0F).emitU8 op).bytes.size = b.bytes.size + 2 := by
    change ((b.bytes.push 0x0F).push op).size = _
    rw [ByteArray.size_push, ByteArray.size_push]
  have hcb : b.bytes.size + 6 ≤ cb.bytes.size := by have := ext.bytes.1; omega
  have hlt32 := wf.sizeLt
  have ext' : X64Ext (((b.emitU8 0x0F).emitU8 op).emitRel32Fixup tid fixupKindJccRelax) cb := ext
  have hsz' : (((b.emitU8 0x0F).emitU8 op).emitRel32Fixup tid fixupKindJccRelax).bytes.size =
      b.bytes.size + 6 := hsz
  obtain ⟨hk, hpos, htg, hkind⟩ :=
    lastFixup_final (b := b) (b1 := (b.emitU8 0x0F).emitU8 op) rfl ext' (by omega)
  rw [h1] at hpos
  have hpre := (CodeBuf.isPrefix_emitRel32Fixup ((b.emitU8 0x0F).emitU8 op) tid
    fixupKindJccRelax)
  have hopc0 : cb.bytes.get! b.bytes.size = 0x0F := by
    rw [ext'.bytes.2 b.bytes.size (by omega), hpre.2 b.bytes.size (by omega)]
    change ((b.bytes.push 0x0F).push op).get! b.bytes.size = 0x0F
    rw [CodeBuf.byteArray_get!_push_lt _ _ (by rw [ByteArray.size_push]; omega)]
    exact CodeBuf.byteArray_get!_push_self b.bytes 0x0F
  have hopc1 : cb.bytes.get! (b.bytes.size + 1) = op := by
    rw [ext'.bytes.2 (b.bytes.size + 1) (by omega), hpre.2 (b.bytes.size + 1) (by omega)]
    change ((b.bytes.push 0x0F).push op).get! (b.bytes.size + 1) = op
    have hs : (b.bytes.push 0x0F).size = b.bytes.size + 1 := ByteArray.size_push
    rw [← hs]
    exact CodeBuf.byteArray_get!_push_self (b.bytes.push 0x0F) op
  generalize hg : cb.fixups[b.fixups.size]! = g at hpos htg hkind
  obtain ⟨gp, gt, gk⟩ := g
  dsimp only at hpos htg hkind
  subst htg
  have hsrc : gp.toNat - 2 = b.bytes.size := by omega
  have hsrc1 : gp.toNat - 1 = b.bytes.size + 1 := by omega
  have hfall : gp.toNat + 4 = (emitJccRelaxFixup b cc gt).bytes.size := by omega
  rcases hkind with hkind | ⟨_, hkind⟩
  · subst hkind
    have h := finalizeX64CodeBuf_relaxJcc_x64BytesAt (pcTableTargetId := ptid) (cc := cc) wf hk hg
      (by rw [hsrc]; exact hopc0) (by rw [hsrc1]; exact hopc1) htid hv
    rw [hsrc, hfall] at h
    exact h
  · subst hkind
    have hdisj := opcode_disjoint (b1 := (b.emitU8 0x0F).emitU8 op) hw rfl ext' wf
    have h := finalizeX64CodeBuf_fixedRel32_x64BytesAt (pcTableTargetId := ptid)
      (opcBytes := [0x0F, op]) wf hk hg (by decide) (by decide) (by decide)
      (by change 2 ≤ gp.toNat; omega)
      (by
        change X64BytesAt cb.bytes (gp.toNat - 2) [0x0F, op]
        rw [hsrc]
        refine ⟨by change b.bytes.size + 2 ≤ _; omega, fun i hi => ?_⟩
        have hi2 : i < 2 := hi
        rcases Nat.lt_or_ge i 1 with h0 | h0
        · have : i = 0 := by omega
          subst this
          exact hopc0
        · have : i = 1 := by omega
          subst this
          exact hopc1)
      (fun i hi => by
        change cb.fixups[i]!.1.toNat + 4 ≤ gp.toNat - 2 ∨ _
        by_cases hik : i = b.fixups.size
        · right
          subst hik
          rw [hg]
          exact Nat.le_refl _
        · rcases hdisj i hi hik with h | h
          · exact Or.inl (by omega)
          · right
            rw [hg] at h
            change gp.toNat + 4 ≤ _ at h
            omega)
      htid hv.1
    dsimp only at h
    change x64RemapOff cb offs (gp.toNat + 4) = x64RemapOff cb offs (gp.toNat - 2) + 2 + 4 ∧ _ at h
    rw [hsrc, hfall] at h
    right
    refine ⟨by omega, ?_⟩
    have henc : ∀ d, (jccRel32 cc d).map byteToU8 = [0x0F, op] ++ CodeBuf.i32LEBytes d :=
      fun d => by
        rw [← le32i_map_byteToU8_eq]
        rfl
    rw [henc]
    have h2 := h.2
    change X64BytesAt _ (x64RemapOff cb offs (gp.toNat - 2)) _ at h2
    rw [hsrc] at h2
    exact h2

/-- **A short back edge in the relaxed image.** The two bytes sit at the remapped offset of
    the cursor, and the displacement written before relaxation reaches the remapped target:
    `backEdge_rigid` makes the pre-relaxation distance the post-relaxation one. -/
theorem jmpSite_backEdge {b cb : CodeBuf} {offs : Array UInt32} {ptid : UInt32}
    {target : UInt32} (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitBackEdge b none target) cb)
    (hshort : shortBackEdge target b.bytes.size = true)
    (hvalid : ∀ i, i < b.fixups.size →
      b.fixups[i]!.1.toNat + 4 ≤ target.toNat ∨ target.toNat ≤ b.fixups[i]!.1.toNat) :
    X64RelaxedJmpAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs (emitBackEdge b none target).bytes.size)
      (x64RemapOff cb offs target.toNat) := by
  obtain ⟨_, hle, hlo, hhi⟩ := (shortBackEdge_range target b.bytes.size).mp hshort
  have hsz := emitBackEdge_size b none target
  obtain ⟨hem, hoff⟩ := emittedAt_ext offs ptid hw (ext_emitBackEdge b none target)
    (emitBackEdge_count b none target) ext wf
  obtain ⟨hs, _⟩ := hem.to_sliceAt (emitBackEdge_none_bytes b target)
  have hrig := backEdge_rigid offs hw wf ext hle hvalid
  have hd : ((x64RemapOff cb offs target.toNat : Nat) : Int) -
      ((x64RemapOff cb offs (emitBackEdge b none target).bytes.size : Nat) : Int) =
      (target.toNat : Int) - ((b.bytes.size + 2 : Nat) : Int) := by
    rw [hrig, hsz]
    omega
  left
  refine ⟨by rw [hoff, hsz]; omega, ?_, ?_, ?_⟩
  · rw [hd]; exact hlo
  · rw [hd]; exact hhi
  · rw [hd]; exact hs

/-- The conditional short back edge. -/
theorem jccSite_backEdge {b cb : CodeBuf} {offs : Array UInt32} {ptid : UInt32}
    {target : UInt32} (c : X64Cond) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitBackEdge b (some c) target) cb)
    (hshort : shortBackEdge target b.bytes.size = true)
    (hvalid : ∀ i, i < b.fixups.size →
      b.fixups[i]!.1.toNat + 4 ≤ target.toNat ∨ target.toNat ≤ b.fixups[i]!.1.toNat) :
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 c (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs (emitBackEdge b (some c) target).bytes.size)
      (x64RemapOff cb offs target.toNat) := by
  obtain ⟨_, hle, hlo, hhi⟩ := (shortBackEdge_range target b.bytes.size).mp hshort
  have hsz := emitBackEdge_size b (some c) target
  obtain ⟨hem, hoff⟩ := emittedAt_ext offs ptid hw (ext_emitBackEdge b (some c) target)
    (emitBackEdge_count b (some c) target) ext wf
  obtain ⟨hs, _⟩ := hem.to_sliceAt (emitBackEdge_some_bytes b c target)
  have hrig := backEdge_rigid offs hw wf ext hle hvalid
  have hd : ((x64RemapOff cb offs target.toNat : Nat) : Int) -
      ((x64RemapOff cb offs (emitBackEdge b (some c) target).bytes.size : Nat) : Int) =
      (target.toNat : Int) - ((b.bytes.size + 2 : Nat) : Int) := by
    rw [hrig, hsz]
    omega
  left
  refine ⟨by rw [hoff, hsz]; omega, ?_, ?_, ?_⟩
  · rw [hd]; exact hlo
  · rw [hd]; exact hhi
  · rw [hd]; exact hs

/-! ## The driver's local branch -/

theorem emitLocalBranch_none (b : CodeBuf) (tid target : UInt32) :
    emitLocalBranch b none tid target =
      if shortBackEdge target b.bytes.size then emitBackEdge b none target
      else emitJmpRelaxFixup b tid := rfl

theorem emitLocalBranch_some (b : CodeBuf) (c : X64Cond) (tid target : UInt32) :
    emitLocalBranch b (some c) tid target =
      if shortBackEdge target b.bytes.size then emitBackEdge b (some c) target
      else emitJccRelaxFixup b c tid := rfl

/-- A target that is a valid instruction boundary of the final buffer is not inside a
    displacement field of any cursor the final buffer extends. -/
theorem valid_at_cursor {b b' cb : CodeBuf} (ext : X64Ext b' cb) (hb : X64Ext b b') {t : Nat}
    (hv : ValidX64TargetOff cb t) :
    ∀ i, i < b.fixups.size → b.fixups[i]!.1.toNat + 4 ≤ t ∨ t ≤ b.fixups[i]!.1.toNat := by
  intro i hi
  have hi' : i < b'.fixups.size := by have := hb.count; omega
  have hpos : cb.fixups[i]!.1 = b.fixups[i]!.1 := (ext.same i hi').1.trans (hb.same i hi).1
  rcases hv.2 i (by have := ext.count; omega) with h | h
  · left
    rw [← hpos]
    exact h
  · right
    have := x64FixupSpanStart_le cb.fixups[i]!
    rw [← hpos]
    omega

/-- **The jump `emitLocalBranch` emits lands on the bound target**, in all three shapes. A
    short back edge is chosen from the offset `target` the id had when the branch was
    emitted; the binding must be the final one. -/
theorem jmpSite_local {b cb : CodeBuf} {offs : Array UInt32} {ptid tid target : UInt32}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitLocalBranch b none tid target) cb)
    (htid : tid.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tid.toNat]!.toNat)
    (hbound : shortBackEdge target b.bytes.size = true → offs[tid.toNat]! = target) :
    X64RelaxedJmpAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs (emitLocalBranch b none tid target).bytes.size)
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) := by
  rw [emitLocalBranch_none] at ext ⊢
  by_cases hshort : shortBackEdge target b.bytes.size = true
  · rw [ite_eq_left hshort] at ext ⊢
    have he := hbound hshort
    rw [he] at hv ⊢
    exact jmpSite_backEdge hw wf ext hshort
      (valid_at_cursor ext (ext_emitBackEdge b none target) hv)
  · rw [ite_eq_right hshort] at ext ⊢
    exact jmpSite hw wf ext htid hv

/-- The conditional branch `emitLocalBranch` emits. -/
theorem jccSite_local {b cb : CodeBuf} {offs : Array UInt32} {ptid tid target : UInt32}
    (c : X64Cond) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitLocalBranch b (some c) tid target) cb)
    (htid : tid.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tid.toNat]!.toNat)
    (hbound : shortBackEdge target b.bytes.size = true → offs[tid.toNat]! = target) :
    X64RelaxedJccAt (finalizeX64CodeBuf cb offs ptid).1 c (x64RemapOff cb offs b.bytes.size)
      (x64RemapOff cb offs (emitLocalBranch b (some c) tid target).bytes.size)
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) := by
  rw [emitLocalBranch_some] at ext ⊢
  by_cases hshort : shortBackEdge target b.bytes.size = true
  · rw [ite_eq_left hshort] at ext ⊢
    have he := hbound hshort
    rw [he] at hv ⊢
    exact jccSite_backEdge c hw wf ext hshort
      (valid_at_cursor ext (ext_emitBackEdge b (some c) target) hv)
  · rw [ite_eq_right hshort] at ext ⊢
    exact jccSite c hw wf ext htid hv

/-- `emitLocalBranch` extends the cursor. -/
theorem ext_emitLocalBranch (b : CodeBuf) (cc : Option X64Cond) (tid target : UInt32)
    (hsize : b.bytes.size + 2 < 2 ^ 32) : X64Ext b (emitLocalBranch b cc tid target) := by
  cases cc with
  | none =>
    rw [emitLocalBranch_none]
    split
    · exact ext_emitBackEdge b none target
    · exact X64Ext.emitJmpRelaxFixup b tid (by omega)
  | some c =>
    rw [emitLocalBranch_some]
    split
    · exact ext_emitBackEdge b (some c) target
    · exact X64Ext.emitJccRelaxFixup b c tid hsize

theorem wf_emitJmpRelaxFixup {b : CodeBuf} (hw : CodeBufFixupsWf b) (tid : UInt32)
    (hsize : b.bytes.size + 1 < 2 ^ 32) : CodeBufFixupsWf (emitJmpRelaxFixup b tid) :=
  (hw.emitU8 0xE9).emitRel32Fixup tid fixupKindJmpRelax
    (by have : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push; omega)

theorem wf_emitJccRelaxFixup {b : CodeBuf} (hw : CodeBufFixupsWf b) (cc : X64Cond) (tid : UInt32)
    (hsize : b.bytes.size + 2 < 2 ^ 32) : CodeBufFixupsWf (emitJccRelaxFixup b cc tid) :=
  ((hw.emitU8 0x0F).emitU8 _).emitRel32Fixup tid fixupKindJccRelax
    (by
      have : ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).bytes.size = b.bytes.size + 2 := by
        change ((b.bytes.push 0x0F).push _).size = _
        rw [ByteArray.size_push, ByteArray.size_push]
      omega)

theorem wf_emitLocalBranch {b : CodeBuf} (hw : CodeBufFixupsWf b) (cc : Option X64Cond)
    (tid target : UInt32) (hsize : b.bytes.size + 2 < 2 ^ 32) :
    CodeBufFixupsWf (emitLocalBranch b cc tid target) := by
  cases cc with
  | none =>
    rw [emitLocalBranch_none]
    split
    · exact wf_emitBackEdge hw none target
    · exact wf_emitJmpRelaxFixup hw tid (by omega)
  | some c =>
    rw [emitLocalBranch_some]
    split
    · exact wf_emitBackEdge hw (some c) target
    · exact wf_emitJccRelaxFixup hw c tid hsize

/-! ## `ja`, the block debit and a funded block, from the emitted calls -/

/-- What `emitX64SliceBody` emits for `ja`, with the branch form's input named: the offset
    the target id is bound to in the emitter state at that moment. -/
theorem sliceOp_ja_bound {ir : PackedIrProg} {env : SliceEnv} {pc cuCur : Nat} {tk : EmitTasks}
    {b : CodeBuf} {off : Int16} (hlt : pc < env.endPc) (hop : ir.getSlot pc = .ja off) :
    sliceOp ir env pc cuCur tk b =
      ⟨tk, emitLocalBranch
        (if (env.blockMaxCu - min env.blockMaxCu (cuCur + 1) == 0) = true then b
         else emitAlu64ri32 b .add x64Cu
           (Int32.ofInt (env.blockMaxCu - min env.blockMaxCu (cuCur + 1) : Nat)))
        none (resolveJumpTarget tk.targets (jumpTargetPc pc off))
        (boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc pc off)))⟩ := by
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hop]
  rfl

/-- **`ja` from the production call, with no site hypothesis.** The slot `emitX64SliceBody`
    emits for `ja` at the well-formed cursor `b` is simulated in every relaxed image whose
    buffer extends the emission, and the host lands on the remapped offset the final target
    table binds to the jump's target id. If the emitter chose a short back edge, the offset it
    read for the id must be the final one. -/
theorem sim_ja_emitted (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {ms : X64Arch.MachineState} {off : Int16} {env : SliceEnv} {tk : EmitTasks} {cuCur : Nat}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hend : st.vm.pc < env.endPc)
    (hcold : st.coldMidBlock = false) (hop : ir.getSlot st.vm.pc = .ja off)
    (hrefund : env.blockMaxCu - min env.blockMaxCu (cuCur + 1) < 2 ^ 31)
    (hrel : X64Boundary ms.1 st (env.blockMaxCu - min env.blockMaxCu (cuCur + 1) + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (sliceOp ir env st.vm.pc cuCur tk b).cb cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (htid : (resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat < offs.size)
    (hv : ValidX64TargetOff cb
      offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat)
    (hbound : boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)) ≠ 0 →
      offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]! =
        boundOffset ⟨tk, b⟩ (resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)))
    (hj : x64RemapOff cb offs
        offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms 0
      (jumpTargetPc st.vm.pc off)
      (x64RemapOff cb offs
        offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat) := by
  rw [sliceOp_ja_bound hend hop] at ext
  dsimp only at ext
  generalize resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off) = tid
    at ext htid hv hbound hj ⊢
  generalize boundOffset ⟨tk, b⟩ tid = target at ext hbound
  generalize hb1 : (if (env.blockMaxCu - min env.blockMaxCu (cuCur + 1) == 0) = true then b
      else emitAlu64ri32 b .add x64Cu
        (Int32.ofInt (env.blockMaxCu - min env.blockMaxCu (cuCur + 1) : Nat))) = b1 at ext
  have hpure : b1.fixups = b.fixups ∧ b.bytes.size ≤ b1.bytes.size := by
    rw [← hb1]
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · exact pure_alu64ri32 _ _ _ _
  have hw1 : CodeBufFixupsWf b1 := hw.of_appendBytes hpure.1 hpure.2
  have hle := ext.bytes.1
  have h32 := wf.sizeLt
  have hsz2 : b1.bytes.size + 2 ≤ (emitLocalBranch b1 none tid target).bytes.size := by
    rw [emitLocalBranch_none]
    split
    · rw [emitBackEdge_size]; exact Nat.le_refl _
    · rw [emitJmpRelaxFixup_size]; omega
  have ext1 : X64Ext b1 cb := (ext_emitLocalBranch b1 none tid target (by omega)).trans ext
  have site := jmpSite_local (ptid := ptid) hw1 wf ext htid hv (fun hshort => by
    refine hbound (fun h0 => ?_)
    rw [h0] at hshort
    revert hshort
    simp [shortBackEdge])
  refine sim_ja a base hcu hpc hcold hop hrefund hrel hw wf (by rw [hb1]; exact ext1)
    (by rw [hb1]; exact site) hj himg ?_ hat
  exact Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)

/-- **The block debit from the production call, with no site hypothesis**: `sim_header` at
    the header's emission, the out-of-compute landing identified as the remapped offset bound to
    the block's out-of-compute id. -/
theorem sim_header_emitted (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid ooc : UInt32} {st : PackedIrState} {ms : X64Arch.MachineState}
    (cost : UInt32) (hcost : cost.toNat < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hooc : ooc.toNat < offs.size) (hv : ValidX64TargetOff cb offs[ooc.toNat]!.toNat)
    (hj : x64RemapOff cb offs offs[ooc.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ mt, StepN a.machine 2 ms mt ∧ X64Boundary mt.1 st cost.toNat ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (if st.vm.cu.toInt < cost.toNat then x64RemapOff cb offs offs[ooc.toNat]!.toNat
         else x64RemapOff cb offs
           (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc).bytes.size)
        mt.1 ∧
      (X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 ∧ ∀ r, r ≠ x64Cu → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r) := by
  have hpure := pure_alu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)
  have hw1 : CodeBufFixupsWf (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) :=
    hw.of_appendBytes hpure.1 hpure.2
  exact sim_header a base cost hcost hw wf ext hsize (jccSite .l hw1 wf ext hooc hv) hj himg
    hrel hat

/-- **A funded block prefix from the production calls**: `sim_block` with the debit's site
    discharged. -/
theorem sim_block_emitted (a : X64Arch) {E : Effect}
    {I : PackedIrState → ZellicX86.State → Prop}
    (hE : ∀ st s st' t, E st s st' t → I st s → I st' t)
    (hQ : ∀ st s t, X64Frame a.profile.feat defaultZoneMap hotMask 0 s t → I st s → I st t)
    {base : Addr} {frag : Frag} (hsim : SlotSim a E base frag)
    {ir : PackedIrProg} {env : SliceEnv} {b cb : CodeBuf} {offs : Array UInt32}
    {ptid ooc : UInt32} (sys : SyscallHandler) {pcEnd offEnd len n : Nat}
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (cost : UInt32) (hcost : cost.toNat = n + len) (hcost31 : cost.toNat < 2 ^ 31)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc) cb)
    (hsize : cb.bytes.size < 2 ^ 31)
    (hooc : ooc.toNat < offs.size) (hv : ValidX64TargetOff cb offs[ooc.toNat]!.toNat)
    (hj : x64RemapOff cb offs offs[ooc.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (lay : Laid frag ir env cb st.vm.pc
      (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) .l ooc).bytes.size
      pcEnd offEnd len)
    (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hI : I st ms.1) :
    ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
      ContPath ir sys (fun q => frag ir env q (ir.getSlot q)) len st st' ∧
      st'.vm.pc = pcEnd ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - len ∧
      StepN a.machine k ms mt ∧ X64Boundary mt.1 st' n ∧
      X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs offEnd) mt.1 ∧ I st' mt.1 := by
  have hpure := pure_alu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)
  have hw1 : CodeBufFixupsWf (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 cost)) :=
    hw.of_appendBytes hpure.1 hpure.2
  exact sim_block a hE hQ hsim sys cost hcost hcost31 hw wf ext hsize
    (jccSite .l hw1 wf ext hooc hv) hj himg lay hcold hfund hrel hat hI

#trjitt_verify_axioms wf_of_ext_count
#trjitt_verify_axioms emittedAt_ext
#trjitt_verify_axioms pin_spec
#trjitt_verify_axioms ext_emitBackEdge
#trjitt_verify_axioms wf_emitBackEdge
#trjitt_verify_axioms emitBackEdge_noRelax
#trjitt_verify_axioms savedUpTo_congr
#trjitt_verify_axioms backEdge_rigid
#trjitt_verify_axioms valid_of_cursor
#trjitt_verify_axioms jmpSite
#trjitt_verify_axioms jccSite
#trjitt_verify_axioms jmpSite_backEdge
#trjitt_verify_axioms jccSite_backEdge
#trjitt_verify_axioms jmpSite_local
#trjitt_verify_axioms jccSite_local
#trjitt_verify_axioms ext_emitLocalBranch
#trjitt_verify_axioms wf_emitLocalBranch
#trjitt_verify_axioms sliceOp_ja_bound
#trjitt_verify_axioms sim_ja_emitted
#trjitt_verify_axioms sim_header_emitted
#trjitt_verify_axioms sim_block_emitted

end Trjitt.Backend.X64BranchSites
