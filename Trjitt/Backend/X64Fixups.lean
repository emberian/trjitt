import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.X64Emit

/-!
# The x86-64 emitter's fixups, as the shared patching algebra
-/

namespace Trjitt.Backend.TargetCfgSim

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Tactics.FrameSpec
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder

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
  have hpo : b₁.bytes.size.toUInt32.toNat = b₁.bytes.size := TargetCfgSim.toUInt32_toNat_of_lt hsize1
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

#trjitt_verify_axioms applyX64Rel32Fixups_eq_foldFixupsU32
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_disjoint
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_of_pure_span
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_hit
#trjitt_verify_axioms applyX64Rel32Fixups_readI32LE_hit
#trjitt_verify_axioms applyX64Rel32Fixups_readI32LE_pcTable_hit
#trjitt_verify_axioms applyX64Rel32Fixups_bytesAt_of_pure_span
#trjitt_verify_axioms applyX64Rel32Fixups_sliceAt_opcode_plus_rel32
#trjitt_verify_axioms applyX64Rel32Fixups_bytesAt_opcode_plus_rel32

end Trjitt.Backend.TargetCfgSim
