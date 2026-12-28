import Trjitt.Backend.X64ExitLabels

/-!
# The label of the pc table

`compiled_pcTable`: in a program with indirect calls, the id `numSlots + 7` is bound to the start of the
pc table, inside the image. The table starts with its group directory, which records no fixup, so
relaxation leaves at least one byte behind the label.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64BranchSites

/-- `c` has at least `n` bytes, and each fixup it recorded after `b` starts at or behind byte `n`. -/
class Behind (n : Nat) (b c : CodeBuf) : Prop where
  size  : n ≤ c.bytes.size
  later : c.bytes.size < 2 ^ 32 → ∀ i, b.fixups.size ≤ i → i < c.fixups.size → n ≤ x64FixupSpanStart c.fixups[i]!

theorem Behind.pure {n : Nat} {b c d : CodeBuf} (h : Behind n b c) (hf : d.fixups = c.fixups)
    (hs : c.bytes.size ≤ d.bytes.size) : Behind n b d :=
  ⟨Nat.le_trans h.size hs, fun hS i h1 h2 => by rw [hf] at h2 ⊢; exact h.later (by omega) i h1 h2⟩

instance behind_u16 {n : Nat} {b : CodeBuf} (c : CodeBuf) (v : UInt16) [h : Behind n b c] : Behind n b (c.emitU16LE v) :=
  h.pure (by rcases c with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU16LE c v).1

instance behind_u32 {n : Nat} {b : CodeBuf} (c : CodeBuf) (v : UInt32) [h : Behind n b c] : Behind n b (c.emitU32LE v) :=
  h.pure (by rcases c with ⟨_, _, _⟩; rfl) (CodeBuf.isPrefix_emitU32LE c v).1

instance behind_write {n : Nat} {b : CodeBuf} (c : CodeBuf) (at_ : Nat) (v : UInt32) [h : Behind n b c] :
    Behind n b (c.withBytes fun bytes => Trjitt.FastByteSlab.baWriteU32LE bytes at_ v) :=
  h.pure (by rcases c with ⟨_, _, _⟩; rfl) (by
    rcases c with ⟨bs, _, _⟩
    show bs.size ≤ (Trjitt.FastByteSlab.baWriteU32LE bs at_ v).size
    rw [Trjitt.FastByteSlab.baWriteU32LE_size]; exact Nat.le_refl _)

instance behind_ite {n : Nat} {b c d : CodeBuf} {p : Prop} [Decidable p] [h1 : Behind n b c] [h2 : Behind n b d] :
    Behind n b (if p then c else d) := by split <;> assumption

instance behind_fst_ite {n : Nat} {b : CodeBuf} {α : Type} {p : Prop} [Decidable p] {x y : CodeBuf × α}
    [h1 : Behind n b x.1] [h2 : Behind n b y.1] : Behind n b (if p then x else y).1 := by split <;> assumption

instance behind_entry {n : Nat} {b : CodeBuf} (c : CodeBuf) (id : UInt32) [h : Behind n b c] :
    Behind n b (emitPcTableFixup c id) := by
  have hsz := emitRel32Fixup_size c id fixupKindPcTableEntry
  have hfx : (emitPcTableFixup c id).fixups =
      c.fixups.push (c.bytes.size.toUInt32, id, fixupKindPcTableEntry) := emitRel32Fixup_fixups _ _ _
  refine ⟨?_, fun hS i h1 h2 => ?_⟩
  · show n ≤ (c.emitRel32Fixup id fixupKindPcTableEntry).bytes.size
    rw [hsz]; have := h.size; omega
  · have hS' : (c.emitRel32Fixup id fixupKindPcTableEntry).bytes.size < 2 ^ 32 := hS
    rw [hsz] at hS'
    rw [hfx, Array.size_push] at h2
    rw [hfx]
    by_cases hi : i < c.fixups.size
    · rw [push_get!_lt _ _ hi]; exact h.later (by omega) i h1 hi
    · have : i = c.fixups.size := by omega
      subst this
      rw [push_get!_eq]
      show n ≤ (if fixupKindPcTableEntry == fixupKindJmpRelax then _
        else if fixupKindPcTableEntry == fixupKindJccRelax then _ else c.bytes.size.toUInt32.toNat)
      rw [show (fixupKindPcTableEntry == fixupKindJmpRelax) = false from by decide,
        show (fixupKindPcTableEntry == fixupKindJccRelax) = false from by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toUInt32_toNat_of_lt (by omega)]
      exact h.size

/-- The table's first byte is behind the cursor and in front of its fixups. -/
theorem behind_table (ir : PackedIrProg) (inp : X64Stream.Input) (ds : Array UInt32) (e : UInt32) (m : Array UInt32) (st : EmitState)
    (hcr : inp.info.hasCallReg = true) (hn : 0 < ir.numSlots) :
    Behind (st.cb.bytes.size + 1) st.cb (pcTablePhase ir inp ds e m st).cb := by
  unfold pcTablePhase
  dsimp only
  simp only [hcr, ↓reduceIte]
  rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
  generalize st.cb = b
  simp only [Id.run_bind, Id.run_pure]
  refine forIn_range_inv (fun c : CodeBuf => Behind (b.bytes.size + 1) b c) _ _ _ ?_ ?_
  · refine ⟨?_, fun _ i h1 h2 => ?_⟩
    · show b.bytes.size + 1 ≤ (b.bytes ++ _).size
      rw [ByteArray.size_append, Trjitt.ElfReloc.zeroByteArray_size]
      have : 1 ≤ (ir.numSlots + 255) / 256 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      omega
    · have : (b.emitByteArray (Trjitt.ElfReloc.zeroByteArray (4 * ((ir.numSlots + 255) / 256)))).fixups = b.fixups := by
        rcases b with ⟨_, _, _⟩; rfl
      rw [this] at h2; omega
  · intro g s hs
    haveI := hs
    simp only [Id.run_bind, Id.run_pure, stepVal]
    refine forIn_array_inv (fun c : CodeBuf => Behind (b.bytes.size + 1) b c) _ _ _ ?_ ?_
    · refine forIn_range_inv (fun r : CodeBuf × Array UInt32 => Behind (b.bytes.size + 1) b r.1) _ _ _ ?_ ?_
      · infer_instance
      · intro pc r hr
        haveI := hr
        simp only [Id.run_ite', Id.run_pure, apply_ite stepVal, stepVal_yield]
        infer_instance
    · intro v s2 hs2
      haveI := hs2
      simp only [Id.run_pure, stepVal]
      infer_instance

/-- A cursor with a fixup-free byte behind it relaxes to an offset inside the image. -/
theorem inside_of_behind {b c cb : CodeBuf} (offs : Array UInt32) (ptid : UInt32) (hw : CodeBufFixupsWf b)
    (g : Grew b c) (hc : c.bytes.size < 2 ^ 32) (hb : Behind (b.bytes.size + 1) b c) (ext : X64Ext c cb)
    (wf : X64RelaxFixupsWf cb) : x64RemapOff cb offs b.bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size := by
  have hbc := (g.ext hc hw).1.trans ext
  have hsz := hb.size
  have hle := ext.bytes.1
  let b' : CodeBuf := ⟨cb.bytes.extract 0 (b.bytes.size + 1), b.pcOffs, b.fixupData⟩
  have hs' : b'.bytes.size = b.bytes.size + 1 := by
    show (cb.bytes.extract 0 (b.bytes.size + 1)).size = _
    rw [ByteArray.size_extract]; omega
  have hf' : b'.fixups = b.fixups := rfl
  refine inside_of_next offs ptid hw hf' (by omega) ⟨⟨by omega, fun i hi => ?_⟩, hbc.count, hbc.same, fun i h1 h2 => ?_⟩ wf
  · rw [hs'] at hi
    show cb.bytes.data[i]! = (cb.bytes.extract 0 (b.bytes.size + 1)).data[i]!
    have h1 : i < cb.bytes.data.size := by have : cb.bytes.data.size = cb.bytes.size := rfl; omega
    have h2 : i < (cb.bytes.extract 0 (b.bytes.size + 1)).data.size := by
      have : (cb.bytes.extract 0 (b.bytes.size + 1)).data.size = b.bytes.size + 1 := hs'; omega
    rw [getElem!_pos _ i h1, getElem!_pos _ i h2]
    simp [ByteArray.data_extract]
  · rw [hs']
    by_cases hi : i < c.fixups.size
    · exact Nat.le_trans (hb.later hc i h1 hi) (ext.same i hi).spanStart_le
    · exact Nat.le_trans hsz (ext.later i (by omega) h2)

/-- The phase binds the table's id to its cursor and allocates none. -/
theorem pcTable_offs (ir : PackedIrProg) (inp : X64Stream.Input) (ds : Array UInt32) (e : UInt32) (m : Array UInt32) (st : EmitState) :
    (pcTablePhase ir inp ds e m st).targetOffs = (st.markTargetHere (drvTargets ir inp).pcTable).targetOffs := by
  unfold pcTablePhase
  dsimp only
  split
  · rw [withCb_tasks]
  · rfl

section Table
attribute [local irreducible] sPool sEnd sCore sFaultTable sMidEntry pcTablePhase

/-- **The pc table in the compiled image** (`numSlots + 7`), for a program with indirect calls. -/
theorem compiled_pcTable {ir : PackedIrProg} {plan : MachPlan} (h : DriverFits ir plan)
    (hcr : plan.hasCallReg = true) (hn : 0 < ir.numSlots) :
    LabelAt ir plan (ir.numSlots + 7) (sPool ir (drvInp plan)).cb (sEnd ir (drvInp plan)).cb := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  have hS := h.small
  have s1 : Stage ir (drvInp plan) (sCore ir (drvInp plan)) :=
    (st_midEntry h).next ir _ (r_core ir _ hf hk hS) (small_of_reach (t_core ir _ hf hk).reach hS).2
  have s2 := s1.next ir _ (r_faultTable ir _ hf hk) (small_of_reach (t_faultTable ir _ hf hk).reach hS).2
  have s3 := s2.next ir _ (r_pool ir _ hf hk) (small_of_reach (t_pool ir _ hf hk).reach hS).2
  have r := r_end ir (drvInp plan) hf hk
  refine label_phase h (ks := []) (by decide) (by simp) s3 ⟨skip_next s3.skip r, .refl _ _⟩ r.tab.cb (fun hs hlt => ?_) ?_
  · have e : (sEnd ir (drvInp plan)).targetOffs =
        ((sPool ir (drvInp plan)).markTargetHere (ir.numSlots + 7).toUInt32).targetOffs := by
      unfold sEnd; exact pcTable_offs ir (drvInp plan) _ _ _ _
    rw [e]
    exact ⟨mark_size _ _, mark_get hs hlt⟩
  · have hb : Behind ((sPool ir (drvInp plan)).cb.bytes.size + 1) (sPool ir (drvInp plan)).cb
        (sEnd ir (drvInp plan)).cb := by
      unfold sEnd; exact behind_table ir (drvInp plan) _ _ _ _ hcr hn
    exact inside_of_behind _ _ s3.tab.wf r.tab.cb hS.2 hb
      (ext_compiled h (r.tab.cb.ext hS.2 s3.tab.wf).2 (Grew.refl _)) (wf_compiled h)

end Table

#trjitt_verify_axioms behind_table
#trjitt_verify_axioms compiled_pcTable

end Trjitt.Backend.X64DriverTotal
