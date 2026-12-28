import Trjitt.Backend.X64DriverPlan
import Trjitt.Backend.X64CallKit
import Trjitt.Backend.EmittedAt

/-!
# From emitted code to items of the image

`ItemsAt` describes code in the relaxed image as fixed bytes and `rel32` fields aimed at targets;
the host runs of stubs and helpers are stated over it. `items_final` derives it from the emitter:
code appended as items (`emitItems`) at a cursor the final buffer extends sits in the image at
the cursor's relaxed offset, with every field aimed at the relaxed offset of its target id.
`items_label` is the same at a label of a compiled program.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Stepper (rel32Disp)
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64Proofs (EmittedAt)
open ZellicX86 (Byte)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Append one item: its bytes, or its opcode and a fixed `rel32` fixup. -/
def emitItem (b : CodeBuf) : Item → CodeBuf
  | .ins bs => emitX64List b bs
  | .rel opc t => (emitX64List b opc).emitRel32Fixup t fixupKindRel32

def emitItems (b : CodeBuf) (is : List Item) : CodeBuf := is.foldl emitItem b

theorem emitX64List_size (b : CodeBuf) (bs : List Byte) :
    (emitX64List b bs).bytes.size = b.bytes.size + bs.length := by
  rw [emitX64List_bytes, CodeBuf.pushBytes_size, List.length_map]

theorem emitItem_size (b : CodeBuf) (i : Item) :
    (emitItem b i).bytes.size = b.bytes.size + i.len := by
  cases i with
  | ins bs => exact emitX64List_size b bs
  | rel opc t =>
    change ((emitX64List b opc).emitRel32Fixup t fixupKindRel32).bytes.size = _
    rw [X64BranchSites.emitRel32Fixup_size, emitX64List_size]
    change _ = b.bytes.size + (opc.length + 4); omega

instance grew_emitItem {b₀ : CodeBuf} (b : CodeBuf) (i : Item) [h : Grew b₀ b] :
    Grew b₀ (emitItem b i) := by
  cases i <;> (simp only [emitItem]; infer_instance)

theorem grew_emitItems (is : List Item) : ∀ b : CodeBuf, Grew b (emitItems b is) := by
  induction is with
  | nil => exact fun b => Grew.refl b
  | cons i is ih => exact fun b => (inferInstance : Grew b (emitItem b i)).trans (ih _)

/-- Where a target id lands in the relaxed image. -/
def landing (cb : CodeBuf) (offs : Array UInt32) (t : UInt32) : Nat :=
  x64RemapOff cb offs offs[t.toNat]!.toNat

/-- The ids the items aim at are bound inside the buffer. -/
def TargetsOk (cb : CodeBuf) (offs : Array UInt32) (is : List Item) : Prop :=
  ∀ opc t, Item.rel opc t ∈ is → t.toNat < offs.size ∧ offs[t.toNat]!.toNat ≤ cb.bytes.size

theorem sliceAt_of_x64BytesAt {buf : ByteArray} {off : Nat} {bs : List UInt8}
    (h : X64BytesAt buf off bs) : CodeBuf.SliceAt buf off bs := h

/-- **A `rel32` item in the image.** -/
theorem rel_final {b cb : CodeBuf} (offs : Array UInt32) (ptid : UInt32) {opc : List Byte}
    {t : UInt32} (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitItem b (.rel opc t)) cb) (ht : t.toNat < offs.size)
    (hb : offs[t.toNat]!.toNat ≤ cb.bytes.size) :
    CodeBuf.SliceAt (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size)
      ((opc ++ le32i (rel32Disp (x64RemapOff cb offs b.bytes.size + opc.length + 4)
        (landing cb offs t))).map byteToU8) ∧
    x64RemapOff cb offs (emitItem b (.rel opc t)).bytes.size =
      x64RemapOff cb offs b.bytes.size + opc.length + 4 := by
  have hsz := emitItem_size b (.rel opc t)
  have hlen : (Item.rel opc t).len = opc.length + 4 := rfl
  have h32 := wf.sizeLt
  have hle := ext.bytes.1
  have hn : (b.bytes.size + opc.length).toUInt32.toNat = b.bytes.size + opc.length :=
    toUInt32_toNat_of_lt (by omega)
  have hfixs : (emitItem b (.rel opc t)).fixups =
      b.fixups.push ((b.bytes.size + opc.length).toUInt32, t, fixupKindRel32) := by
    change ((emitX64List b opc).emitRel32Fixup t fixupKindRel32).fixups = _
    rw [emitRel32Fixup_fixups, emitX64List_size]
    rfl
  have hcount : (emitItem b (.rel opc t)).fixups.size = b.fixups.size + 1 := by
    rw [hfixs, Array.size_push]
  have hk : b.fixups.size < cb.fixups.size := by have := ext.count; omega
  have hsame := ext.same b.fixups.size (by omega)
  have hthis : (emitItem b (.rel opc t)).fixups[b.fixups.size]! =
      ((b.bytes.size + opc.length).toUInt32, t, fixupKindRel32) := by
    rw [hfixs, push_get!_eq]
  rw [hthis] at hsame
  obtain ⟨p1, p2, p3⟩ := hsame
  have hfix : cb.fixups[b.fixups.size]! =
      ((b.bytes.size + opc.length).toUInt32, t, fixupKindRel32) := by
    have p3' : cb.fixups[b.fixups.size]!.2.2 = fixupKindRel32 := by
      rcases p3 with e | ⟨r, _⟩
      · exact e
      · have hk : ¬ (fixupKindRel32 = fixupKindJmpRelax ∨ fixupKindRel32 = fixupKindJccRelax) := by
          decide
        exact absurd r hk
    exact Prod.ext p1 (Prod.ext p2 p3')
  have hpre : CodeBuf.IsPrefix (emitX64List b opc).bytes cb.bytes :=
    (CodeBuf.isPrefix_emitRel32Fixup (emitX64List b opc) t fixupKindRel32).trans ext.bytes
  have hopc : X64BytesAt cb.bytes b.bytes.size (opc.map byteToU8) :=
    x64BytesAt_mono hpre (sliceAt_emitX64List b opc)
  have main := finalizeX64CodeBuf_fixedRel32_x64BytesAt (pcTableTargetId := ptid)
    (targetOffs := offs) (opcBytes := opc.map byteToU8) wf hk hfix (by decide) (by decide)
    (by decide) (by rw [List.length_map, hn]; omega)
    (by rw [List.length_map, hn, Nat.add_sub_cancel]; exact hopc)
    (fun i hi => by
      rw [List.length_map, hn, Nat.add_sub_cancel]
      by_cases hlt : i < b.fixups.size
      · left
        rw [(ext.same i (by omega)).1, hfixs, push_get!_lt _ _ hlt]
        exact wf_inBounds hw hlt
      · right
        by_cases he : i = b.fixups.size
        · subst he
          rw [hfix]
          change _ ≤ (b.bytes.size + opc.length).toUInt32.toNat
          omega
        · have := ext.later i (by omega) hi
          rw [hsz, hlen] at this
          omega) ht hb
  dsimp only at main
  rw [List.length_map, hn, Nat.add_sub_cancel] at main
  obtain ⟨m1, m2⟩ := main
  rw [hsz, hlen, ← Nat.add_assoc, m1]
  refine ⟨?_, rfl⟩
  rw [m1] at m2
  have e : (opc ++ le32i (rel32Disp (x64RemapOff cb offs b.bytes.size + opc.length + 4)
      (landing cb offs t))).map byteToU8 = opc.map byteToU8 ++ CodeBuf.i32LEBytes (Int32.ofInt
        ((landing cb offs t : Int) -
          ((x64RemapOff cb offs b.bytes.size + opc.length + 4 : Nat) : Int))) := by
    rw [List.map_append, le32i_map_byteToU8_eq]; rfl
  rw [e]
  exact m2

/-- **Items in the image.** -/
theorem items_final {cb : CodeBuf} (offs : Array UInt32) (ptid : UInt32)
    (wf : X64RelaxFixupsWf cb) : ∀ (is : List Item) (b : CodeBuf), CodeBufFixupsWf b →
      X64Ext (emitItems b is) cb → TargetsOk cb offs is →
      ItemsAt (finalizeX64CodeBuf cb offs ptid).1 (landing cb offs)
        (x64RemapOff cb offs b.bytes.size) is ∧
      x64RemapOff cb offs (emitItems b is).bytes.size =
        x64RemapOff cb offs b.bytes.size + itemsLen is
  | [], b, _, _, _ => ⟨trivial, rfl⟩
  | i :: is, b, hw, ext, ht => by
    have g1 : Grew b (emitItem b i) := inferInstance
    have g2 := grew_emitItems is (emitItem b i)
    have hsz : (emitItems (emitItem b i) is).bytes.size < 2 ^ 32 :=
      Nat.lt_of_le_of_lt ext.bytes.1 wf.sizeLt
    have hw1 := (g1.ext (Nat.lt_of_le_of_lt g2.le hsz) hw).2
    have ext1 : X64Ext (emitItem b i) cb := (g2.ext hsz hw1).1.trans ext
    obtain ⟨r1, r2⟩ := items_final offs ptid wf is (emitItem b i) hw1 ext
      (fun opc t hm => ht opc t (List.mem_cons_of_mem _ hm))
    have hsum : itemsLen (i :: is) = i.len + itemsLen is := by simp [itemsLen]
    rw [show emitItems b (i :: is) = emitItems (emitItem b i) is from rfl, r2, hsum]
    cases i with
    | ins bs =>
      have hsize := emitItem_size b (.ins bs)
      obtain ⟨e1, e2⟩ := emittedAt_final offs ptid hw (b' := emitItem b (.ins bs)) rfl
        (by omega) ext1 wf
      have hl : (Item.ins bs).len = bs.length := rfl
      rw [hsize, hl, Nat.add_sub_cancel_left] at e2
      rw [show (emitItem b (.ins bs)).bytes.size = b.bytes.size + bs.length from hsize, e2] at r1 ⊢
      exact ⟨⟨(e1.to_sliceAt (emitX64List_bytes b bs)).1, r1⟩, by rw [hl]; omega⟩
    | rel opc t =>
      obtain ⟨h1, h2⟩ := ht opc t List.mem_cons_self
      obtain ⟨e1, e2⟩ := rel_final offs ptid hw wf ext1 h1 h2
      rw [e2] at r1 ⊢
      have hl : (Item.rel opc t).len = opc.length + 4 := rfl
      exact ⟨⟨e1, r1⟩, by rw [hl]; omega⟩

/-- The items at a label of a compiled program. -/
theorem items_label {ir : PackedIrProg} {plan : MachPlan} (h : DriverFits ir plan) {tid : Nat}
    {b b' : CodeBuf} (L : LabelAt ir plan tid b b') (is : List Item) (hb : b' = emitItems b is)
    (ht : ∀ opc t, Item.rel opc t ∈ is → t.toNat < (compileX64CodeBuf ir plan).2.size) :
    ItemsAt (compileX64 ir plan).code
      (landing (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2)
      (finalAt ir plan tid) is := by
  unfold finalAt
  rw [L.offset]
  exact (items_final _ _ (wf_compiled h) is b L.wf (by rw [← hb]; exact L.ext)
    fun opc t hm => ⟨ht opc t hm, (compiled_valid h _ (ht opc t hm)).1⟩).1

/-- Where a target id lands in the compiled image. -/
abbrev land (ir : PackedIrProg) (plan : MachPlan) : UInt32 → Nat :=
  landing (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2

theorem land_fixed {ir : PackedIrProg} {plan : MachPlan} (h : DriverFits ir plan) {k : Nat}
    (hk : k < 21) :
    land ir plan (ir.numSlots + k).toUInt32 = finalAt ir plan (ir.numSlots + k) := by
  unfold land landing finalAt
  rw [fixed_toNat ir (drvInp plan) (fixedIds_lt h) hk]

theorem epilogue_fixups (b : CodeBuf) : (emitX64EpilogueCommon b).fixups = b.fixups := by
  have f1 : ∀ (b : CodeBuf) d s k, (emitMov64rm b d s k).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f2 : ∀ (b : CodeBuf) d k s, (emitMov64mr b d k s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f3 : ∀ (b : CodeBuf) d k s, (emitMov32mr b d k s).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f4 : ∀ (b : CodeBuf) o d i, (emitAlu64ri32 b o d i).fixups = b.fixups := by
    intro b _ _ _; rcases b with ⟨_, _, _⟩; rfl
  have f5 : ∀ (b : CodeBuf) r, (emitPop64 b r).fixups = b.fixups := by
    intro b _; rcases b with ⟨_, _, _⟩; rfl
  have f6 : ∀ b : CodeBuf, (emitRet b).fixups = b.fixups := by
    intro b; rcases b with ⟨_, _, _⟩; rfl
  unfold emitX64EpilogueCommon
  dsimp only
  simp only [f1, f2, f3, f4, f5, f6]

theorem epilogueAt_compiled {ir : PackedIrProg} {plan : MachPlan} (h : DriverFits ir plan) :
    EmittedAt (sOocPure ir (drvInp plan)).cb
      (emitX64EpilogueCommon (sOocPure ir (drvInp plan)).cb) (compileX64 ir plan).code
      (land ir plan (ir.numSlots + 0).toUInt32) := by
  have L0 := compiled_epilogue h
  rw [land_fixed h (by decide)]
  unfold finalAt
  rw [L0.offset]
  exact (emittedAt_final _ (mkFixedTargets ir.numSlots).pcTable L0.wf (epilogue_fixups _)
    (inferInstance : Trjitt.Backend.X64DriverWalk.Grew _ _).le L0.ext (wf_compiled h)).1

#trjitt_verify_axioms rel_final
#trjitt_verify_axioms items_final
#trjitt_verify_axioms items_label
#trjitt_verify_axioms land_fixed
#trjitt_verify_axioms epilogueAt_compiled

end Trjitt.Backend.X64DriverTotal
