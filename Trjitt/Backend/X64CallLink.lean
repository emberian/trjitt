import Trjitt.Backend.X64CallIndirect

/-!
# From emitted code to the relaxed image

`Emits b b' is`: the emission `b → b'` appended exactly the bytes and fixups of the items `is`.
`Emits.link` carries it through the final relaxation: the items sit at the remapped offset of
`b`, every `rel32` field aimed at the remapped offset its target is bound to (`ItemsAt`, the form
in which the call theorems read code).
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSimTrap

/-! ## Emissions as item lists -/

/-- The bytes an item appends; a `rel32` field is zero until the image is linked. -/
def rawItem : Item → List UInt8
  | .ins bs => bs.map byteToU8
  | .rel opc _ => opc.map byteToU8 ++ [0, 0, 0, 0]

def rawItems (is : List Item) : List UInt8 := is.flatMap rawItem

/-- The fixups items record when they are appended at byte `p`. -/
def relocs : Nat → List Item → List Fixup
  | _, [] => []
  | p, .ins bs :: is => relocs (p + bs.length) is
  | p, .rel opc t :: is =>
    ((p + opc.length).toUInt32, t, fixupKindRel32) :: relocs (p + opc.length + 4) is

/-- The emission `b → b'` appended the items `is` and nothing else. -/
structure Emits (b b' : CodeBuf) (is : List Item) : Prop where
  bytes  : b'.bytes = CodeBuf.pushBytes b.bytes (rawItems is)
  fixups : b'.fixups.toList = b.fixups.toList ++ relocs b.bytes.size is

theorem rawItem_length (i : Item) : (rawItem i).length = i.len := by
  cases i <;> simp [rawItem, Item.len]

theorem rawItems_length (is : List Item) : (rawItems is).length = itemsLen is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [rawItems, itemsLen, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons, rawItem_length] at ih ⊢
    rw [ih]

theorem relocs_append (p : Nat) (xs ys : List Item) :
    relocs p (xs ++ ys) = relocs p xs ++ relocs (p + itemsLen xs) ys := by
  induction xs generalizing p with
  | nil => simp [relocs, itemsLen]
  | cons x xs ih =>
    cases x with
    | ins bs =>
      simp only [List.cons_append, relocs, ih, itemsLen, List.map_cons, List.sum_cons, Item.len,
        Nat.add_assoc]
    | rel opc t =>
      simp only [List.cons_append, relocs, ih, itemsLen, List.map_cons, List.sum_cons, Item.len,
        Nat.add_assoc]

theorem Emits.refl (b : CodeBuf) : Emits b b [] := ⟨rfl, by simp [relocs]⟩

theorem Emits.size {b b' : CodeBuf} {is : List Item} (h : Emits b b' is) :
    b'.bytes.size = b.bytes.size + itemsLen is := by
  rw [h.bytes, CodeBuf.pushBytes_size, rawItems_length]

theorem Emits.trans {b b1 b2 : CodeBuf} {xs ys : List Item} (h1 : Emits b b1 xs)
    (h2 : Emits b1 b2 ys) : Emits b b2 (xs ++ ys) := by
  refine ⟨?_, ?_⟩
  · have e : rawItems (xs ++ ys) = rawItems xs ++ rawItems ys := by simp [rawItems]
    rw [h2.bytes, h1.bytes, e, CodeBuf.pushBytes_append]
  · rw [h2.fixups, h1.fixups, h1.size, relocs_append, List.append_assoc]

/-- An instruction without a fixup. -/
theorem Emits.ins {b b1 b2 : CodeBuf} {xs : List Item} (h : Emits b b1 xs) {bs : List Byte}
    (hb : b2.bytes = CodeBuf.pushBytes b1.bytes (bs.map byteToU8)) (hf : b2.fixups = b1.fixups) :
    Emits b b2 (xs ++ [.ins bs]) :=
  h.trans ⟨by simpa [rawItems, rawItem] using hb, by simp [relocs, hf]⟩

/-- Opcode bytes and a `rel32` fixup. -/
theorem Emits.rel {b b1 bo : CodeBuf} {xs : List Item} (h : Emits b b1 xs) {opc : List Byte}
    {tid : UInt32} (hb : bo.bytes = CodeBuf.pushBytes b1.bytes (opc.map byteToU8))
    (hf : bo.fixups = b1.fixups) :
    Emits b (bo.emitRel32Fixup tid fixupKindRel32) (xs ++ [.rel opc tid]) := by
  refine h.trans ⟨?_, ?_⟩
  · have e : (bo.emitRel32Fixup tid fixupKindRel32).bytes =
        CodeBuf.pushBytes bo.bytes [0, 0, 0, 0] := by
      unfold CodeBuf.emitRel32Fixup CodeBuf.emitU32LE
      simp [CodeBuf.appendWord_eq_pushWord, CodeBuf.pushWord, CodeBuf.pushBytes]
    rw [e, hb, ← CodeBuf.pushBytes_append]
    simp [rawItems, rawItem]
  · rw [emitRel32Fixup_fixups, Array.toList_push, hf, hb, CodeBuf.pushBytes_size, List.length_map]
    simp [relocs]

theorem Emits.opt {b b1 b2 : CodeBuf} {xs : List Item} (h : Emits b b1 xs) (skip : Bool)
    {bs : List Byte} (hb : b2.bytes = CodeBuf.pushBytes b1.bytes (bs.map byteToU8))
    (hf : b2.fixups = b1.fixups) :
    Emits b (if skip then b1 else b2) (xs ++ optIns skip bs) := by
  cases skip with
  | true => simpa [optIns] using h
  | false => exact h.ins hb hf

/-! ## Linking -/

theorem relocs_bounds {p : Nat} {is : List Item} (h : p + itemsLen is < 2 ^ 32) :
    ∀ f ∈ relocs p is, f.2.2 = fixupKindRel32 ∧ p ≤ f.1.toNat ∧
      f.1.toNat + 4 ≤ p + itemsLen is := by
  induction is generalizing p with
  | nil => intro f hf; exact nomatch hf
  | cons x xs ih =>
    have hl : itemsLen (x :: xs) = x.len + itemsLen xs := by
      simp [itemsLen]
    rw [hl] at h ⊢
    cases x with
    | ins bs =>
      intro f hf
      have hx : (Item.ins bs).len = bs.length := rfl
      rw [hx] at h ⊢
      obtain ⟨h1, h2, h3⟩ := ih (p := p + bs.length) (by omega) f hf
      exact ⟨h1, by omega, by omega⟩
    | rel opc t =>
      intro f hf
      have hx : (Item.rel opc t).len = opc.length + 4 := rfl
      rw [hx] at h ⊢
      rcases List.mem_cons.mp hf with rfl | hf
      · have : (p + opc.length).toUInt32.toNat = p + opc.length := toUInt32_toNat_of_lt (by omega)
        exact ⟨rfl, by show p ≤ (p + opc.length).toUInt32.toNat; omega,
          by show (p + opc.length).toUInt32.toNat + 4 ≤ _; omega⟩
      · obtain ⟨h1, h2, h3⟩ := ih (p := p + opc.length + 4) (by omega) f hf
        exact ⟨h1, by omega, by omega⟩

/-- The `k`-th fixup of `b'` past those of `b`. -/
theorem Emits.new_fixup {b b' : CodeBuf} {is : List Item} (h : Emits b b' is) {k : Nat}
    (h1 : b.fixups.size ≤ k) (h2 : k < b'.fixups.size) :
    ∃ hk : k - b.fixups.size < (relocs b.bytes.size is).length,
      b'.fixups[k]! = (relocs b.bytes.size is)[k - b.fixups.size] := by
  have hs : b'.fixups.size = b.fixups.size + (relocs b.bytes.size is).length := by
    have := congrArg List.length h.fixups
    simpa using this
  refine ⟨by omega, ?_⟩
  rw [getElem!_pos _ k h2, ← Array.getElem_toList]
  have : ∀ (l : List Fixup) (hl : l = b.fixups.toList ++ relocs b.bytes.size is) (hk : k < l.length),
      l[k] = (relocs b.bytes.size is)[k - b.fixups.size]'(by omega) := by
    intro l hl hk
    subst hl
    rw [List.getElem_append_right (by simpa using h1)]
    simp
  exact this _ h.fixups _

/-- An item list is a fixed-width span: relaxation moves it as one piece. -/
theorem Emits.fixedSpan {b b' : CodeBuf} {is : List Item} (h : Emits b b' is)
    (hsize : b'.bytes.size < 2 ^ 32) : FixedSpan b b' := by
  have hs := h.size
  have hc : b'.fixups.size = b.fixups.size + (relocs b.bytes.size is).length := by
    have := congrArg List.length h.fixups
    simpa using this
  refine ⟨by omega, by omega, fun i hi => ?_, fun k h1 h2 => ?_⟩
  · have e : b'.fixups[i]! = b.fixups[i]! := by
      rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi, ← Array.getElem_toList,
        ← Array.getElem_toList]
      have : ∀ (l : List Fixup) (hl : l = b.fixups.toList ++ relocs b.bytes.size is)
          (hk : i < l.length), l[i] = b.fixups.toList[i]'(by simpa using hi) := by
        intro l hl hk
        subst hl
        exact List.getElem_append_left (by simpa using hi)
      exact this _ h.fixups _
    rw [e]; exact Pinned.refl _
  · obtain ⟨hk, e⟩ := h.new_fixup h1 h2
    obtain ⟨h3, h4, h5⟩ := relocs_bounds (p := b.bytes.size) (is := is) (by omega) _
      (List.getElem_mem hk)
    rw [e]
    exact ⟨h3, h4, by omega⟩

/-- **Linking.** Items emitted from a well-formed cursor `b` into a buffer the final buffer `cb`
    extends sit in the relaxed image at the remapped offset of `b`, each branch aimed at the
    remapped offset its target id is bound to. -/
theorem Emits.link {b b' cb : CodeBuf} {is : List Item} (offs : Array UInt32) (ptid : UInt32)
    (h : Emits b b' is) (hw : CodeBufFixupsWf b) (ext : X64Ext b' cb) (wf : X64RelaxFixupsWf cb)
    (htgt : ∀ opc t, Item.rel opc t ∈ is → t.toNat < offs.size ∧
      offs[t.toNat]!.toNat ≤ cb.bytes.size) :
    ItemsAt (finalizeX64CodeBuf cb offs ptid).1 (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat)
      (x64RemapOff cb offs b.bytes.size) is := by
  have hsz := h.size
  have hcb := ext.bytes.1
  have h32 := wf.sizeLt
  have fs := h.fixedSpan (by omega)
  have hcount : b'.fixups.size = b.fixups.size + (relocs b.bytes.size is).length := by
    have := congrArg List.length h.fixups
    simpa using this
  have aux : ∀ (post pre : List Item), is = pre ++ post →
      ItemsAt (finalizeX64CodeBuf cb offs ptid).1
        (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat)
        (x64RemapOff cb offs b.bytes.size + itemsLen pre) post := by
    intro post
    induction post with
    | nil => intro pre _; trivial
    | cons x rest ih =>
      intro pre hpre
      have hlen : itemsLen is = itemsLen pre + (x.len + itemsLen rest) := by
        rw [hpre]; simp [itemsLen]
      have hnext := ih (pre ++ [x]) (by rw [hpre]; simp)
      have hl1 : itemsLen (pre ++ [x]) = itemsLen pre + x.len := by simp [itemsLen]
      rw [hl1, ← Nat.add_assoc] at hnext
      -- the raw bytes of `x` in the pass-one buffer
      have hraw : X64BytesAt b'.bytes (b.bytes.size + itemsLen pre) (rawItem x) := by
        have hs : CodeBuf.SliceAt b'.bytes b.bytes.size (rawItems is) := by
          rw [h.bytes]; exact CodeBuf.sliceAt_pushBytes _ _
        have e : rawItems is = rawItems pre ++ (rawItem x ++ rawItems rest) := by
          rw [hpre]; simp [rawItems]
        rw [e] at hs
        have := (hs.append_right).append_left
        rw [rawItems_length] at this
        exact this
      -- where the other fixups are
      have hrel : relocs b.bytes.size is = relocs b.bytes.size pre ++
          relocs (b.bytes.size + itemsLen pre) (x :: rest) := by rw [hpre, relocs_append]
      have hother : ∀ k, b.fixups.size ≤ k → k < b'.fixups.size →
          b'.fixups[k]!.1.toNat + 4 ≤ b.bytes.size + itemsLen pre ∨
          b'.fixups[k]! ∈ relocs (b.bytes.size + itemsLen pre) (x :: rest) := by
        intro k h1 h2
        obtain ⟨hk, e⟩ := h.new_fixup h1 h2
        have hm : b'.fixups[k]! ∈ relocs b.bytes.size is := by rw [e]; exact List.getElem_mem hk
        rw [hrel] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact Or.inl (relocs_bounds (p := b.bytes.size) (is := pre) (by omega) _ hm).2.2
        · exact Or.inr hm
      have hsub : b.bytes.size + itemsLen pre - b.bytes.size = itemsLen pre := by omega
      cases x with
      | ins bs =>
        refine ⟨?_, hnext⟩
        have hx : (Item.ins bs).len = bs.length := rfl
        have := fixedSpan_bytes offs ptid hw fs ext wf (off := b.bytes.size + itemsLen pre)
          (bs := bs.map byteToU8) (by omega) hraw (fun k h1 h2 => by
            rcases hother k h1 h2 with hk | hk
            · exact Or.inl hk
            · right
              have := (relocs_bounds (p := b.bytes.size + itemsLen pre + bs.length) (is := rest)
                (by omega) _ hk).2.1
              rw [List.length_map]; exact this)
        rw [hsub] at this
        exact this
      | rel opc t =>
        have hx : (Item.rel opc t).len = opc.length + 4 := rfl
        refine ⟨?_, by rw [hx, ← Nat.add_assoc] at hnext; exact hnext⟩
        have hrawo : X64BytesAt b'.bytes (b.bytes.size + itemsLen pre) (opc.map byteToU8) :=
          hraw.append_left
        have hpos : (b.bytes.size + itemsLen pre + opc.length).toUInt32.toNat =
            b.bytes.size + itemsLen pre + opc.length := toUInt32_toNat_of_lt (by omega)
        have hopc := fixedSpan_bytes offs ptid hw fs ext wf (off := b.bytes.size + itemsLen pre)
          (bs := opc.map byteToU8) (by omega) hrawo (fun k h1 h2 => by
            rcases hother k h1 h2 with hk | hk
            · exact Or.inl hk
            · right
              rw [List.length_map]
              rcases List.mem_cons.mp hk with he | hk
              · rw [he]; exact Nat.le_of_eq hpos.symm
              · have := (relocs_bounds (p := b.bytes.size + itemsLen pre + opc.length + 4)
                  (is := rest) (by omega) _ hk).2.1
                omega)
        rw [hsub] at hopc
        -- the field of this item's own fixup
        have hki : b.fixups.size + (relocs b.bytes.size pre).length < b'.fixups.size := by
          rw [hcount, hrel]; simp [relocs]
        obtain ⟨hk', e⟩ := h.new_fixup (k := b.fixups.size + (relocs b.bytes.size pre).length)
          (by omega) hki
        have hfx : b'.fixups[b.fixups.size + (relocs b.bytes.size pre).length]! =
            ((b.bytes.size + itemsLen pre + opc.length).toUInt32, t, fixupKindRel32) := by
          rw [e]
          have : ∀ (l : List Fixup) (hl : l = relocs b.bytes.size pre ++
              relocs (b.bytes.size + itemsLen pre) (Item.rel opc t :: rest))
              (hk : b.fixups.size + (relocs b.bytes.size pre).length - b.fixups.size < l.length),
              l[b.fixups.size + (relocs b.bytes.size pre).length - b.fixups.size] =
                ((b.bytes.size + itemsLen pre + opc.length).toUInt32, t, fixupKindRel32) := by
            intro l hl hk
            subst hl
            rw [List.getElem_append_right (by omega)]
            simp [relocs]
          exact this _ hrel hk'
        obtain ⟨ht1, ht2⟩ := htgt opc t (by rw [hpre]; simp)
        have hfld := fixedSpan_field offs ptid hw fs ext wf
          (k := b.fixups.size + (relocs b.bytes.size pre).length)
          (pos := b.bytes.size + itemsLen pre + opc.length) (tid := t) (by omega) hki
          (by rw [hfx]; exact hpos) (by rw [hfx]) ht1 ht2
        have e1 : b.bytes.size + itemsLen pre + opc.length - b.bytes.size =
            itemsLen pre + opc.length := by omega
        have e2 : b.bytes.size + itemsLen pre + opc.length + 4 - b.bytes.size =
            itemsLen pre + opc.length + 4 := by omega
        rw [e1, e2] at hfld
        rw [List.map_append, le32i_map_byteToU8_eq]
        refine (x64BytesAt_append_iff _ _ _ _).mpr ⟨hopc, ?_⟩
        rw [List.length_map]
        have e3 : x64RemapOff cb offs b.bytes.size + itemsLen pre + opc.length =
            x64RemapOff cb offs b.bytes.size + (itemsLen pre + opc.length) := by omega
        have e4 : x64RemapOff cb offs b.bytes.size + (itemsLen pre + opc.length) + 4 =
            x64RemapOff cb offs b.bytes.size + (itemsLen pre + opc.length + 4) := by omega
        rw [e3, e4]
        exact hfld
  have := aux is [] rfl
  simpa [itemsLen] using this

#trjitt_verify_axioms Emits.trans
#trjitt_verify_axioms Emits.rel
#trjitt_verify_axioms Emits.link

end Trjitt.Backend.X64OpSimCall
