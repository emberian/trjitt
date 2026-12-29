-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatChains
import Trjitt.Ir.FlatMacros
import Trjitt.Ir.FlatForward
import Trjitt.Ir.FlatStarted
import Trjitt.Ir.FlatTabled
import Trjitt.Ir.FlatOrder
import Trjitt.Ir.FlatDegrees
import Trjitt.Ir.FlatLiveBury
import Trjitt.Ir.FlatFlow

/-!
# The walks one after the other

`walks_good`: what `walks` returns may stand for the program in front of every back end, and runs as it does.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.Reach (Strides HeadsWf)

theorem chains_ok (p : PackedIrProg) (h : Plain 27 p) (B : ByteArray) (nb : UInt32) (hb : Outline p B nb.toNat) : Chained p (chains B nb 0 0 0 0 0 false p.slots) := Live.chains_ok h hb

/-- `p` is the program after `forward`, `s` its slots after `chains`. -/
theorem live_ok (p : PackedIrProg) (h : Plain 27 p) (hm : (scanProgFlags p).hasMacroOp = false) (B H order : ByteArray) (nb : UInt32) (hb : Outline p B nb.toNat) (hl : Links p B H nb.toNat)
    (hw : Clear B nb.toNat 0xC0) (exit : UInt8) (hx : exit.toUInt16 = exitMask p) (dead0 : ByteArray) (h0 : dead0.size = 0) (s : ByteArray) (hs : Chained p s) :
    let T := effects.push exit
    let r := backward p.slots T order nb nb 0 0 0 (fresh (p.numSlots.toUInt32 <<< 1) 6) dead0 B 0
    let d := degrees r.B nb 0 0xFFFFFFFF (fresh (p.numSlots.toUInt32 + 16) 7)
    let L := if d.seen &&& 128 == 0 then allLive r.L else settle s T H nb 0xFFFFFFFF 0 r.wait r.B r.L
    SameTable r.B B nb.toNat ∧ LiveOk (withSlots p s) L ∧ Buried (withSlots p s) L (bury r.dead L (r.dead.size.toUInt32 >>> 3) s) :=
  Live.live_ok p h hm B H order nb hb hl hw exit hx dead0 h0 s hs

/-- `p'` may stand for `p`, and nothing further is fused after it. -/
structure Good (p' p : PackedIrProg) : Prop where
  hdr   : SameHeader p' p
  entry : p'.entryPc = p.entryPc
  wf    : PackedIrWf p → PackedIrWf p'
  opWf  : OperandWf p → OperandWf p'
  ir    : TargetIrWf p → TargetIrWf p'
  sound : ∀ (sys : SyscallHandler), SyscallPcWf sys → ∀ (fuel : Nat) (vm : VmState), EntryState p vm →
    OutcomeObsEq (packedSemantics.runFuel p' sys fuel vm) (packedSemantics.runFuel p sys fuel vm)

theorem Good.refl (p : PackedIrProg) : Good p p := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, id, id, id, fun _ _ _ _ _ => OutcomeObsEq.refl _⟩

/-- The table that `dfs` starts from: the block of the entry is marked. -/
def entered (t : Tables) : Order :=
  if t.main == none32 then ⟨t.B, fresh ((t.nb <<< 2) + 4) 3, 0⟩ else ⟨put t.B t.main 28 (fld t.B t.main 28 ||| 8), w32 (fresh ((t.nb <<< 2) + 4) 3) 0 (t.main <<< 1), 1⟩

/-- The walks behind `dfs`, which left `d`. -/
def rear (ver : Version) (cfg : AgaveConfig) (e : Nat) (n : UInt32) (slots lead : ByteArray) (flags : UInt32) (t : Tables) (d : Order) : Done :=
  let C : Ctx := { order := d.order, nb := t.nb, least := (FusedPipeline.frameMin ver cfg).toInt32.toUInt32, manual := ver.manualStackFrameBump, r10Win := !cfg.enableStackFrameGaps
                   swap := ver.swapSubImm, callx := flags &&& 2 != 0 }
  let f := forward C 0 0 0 0 0 0 0 0 0 slots (fresh 144 5) (ByteArray.emptyWithCapacity 65536) .empty d.B
  let T := effects.push (if flags &&& 3 != 0 then 0x3F else 1)
  let r := backward f.s T d.order t.nb t.nb 0 0 0 (fresh (n <<< 1) 6) (ByteArray.emptyWithCapacity 4096) f.B 0
  let g := degrees r.B t.nb 0 0xFFFFFFFF (fresh (n + 16) 7)
  let s := chains r.B t.nb 0 0 0 0 0 false f.s
  let L := if g.seen &&& 128 == 0 then allLive r.L else settle s T t.H t.nb 0xFFFFFFFF 0 r.wait r.B r.L
  let s := bury r.dead L (r.dead.size.toUInt32 >>> 3) s
  macros { L, D := g.D, n, swap := ver.swapSubImm, pqr := ver.enablePqr, callx := flags &&& 2 != 0 } arms e.toUInt32 0 (slot s 0) s lead

/-- `walks` in three pieces. -/
theorem walks_eq (ver : Version) (cfg : AgaveConfig) (e : Nat) (n : UInt32) (hn : n.toNat < 2 ^ 27) (slots leaders raw : ByteArray) (own : Bool) (first : Starts) :
    walks ver cfg e n hn slots leaders raw own first =
      let t := tables n hn e.toUInt32 slots raw own first.bits
        (if first.flags &&& 2 != 0 && own then setBit (setBit first.pub 0) e.toUInt32 else leaders.copySlice 0 (fresh (setSize n) 11) 0 leaders.size)
      if t.H.size == 0 then ⟨slots, leaders⟩
      else rear ver cfg e n slots (t.lead.extract 0 leaders.size) first.flags t (dfs t.nb ((t.nb <<< 2) + 4) 0 (entered t).B (entered t).order (fresh ((t.nb <<< 2) + 4) 4) (entered t).left t.nb) := by
  unfold walks rear
  -- each table is opened as it comes; nothing is evaluated
  dsimp only
  generalize tables _ _ _ _ _ _ _ _ = t
  obtain ⟨lead, B, H, nb, main⟩ := t
  dsimp only
  split
  · rfl
  unfold entered
  dsimp only
  generalize (if (main == none32) = true then (⟨B, fresh ((nb <<< 2) + 4) 3, 0⟩ : Order) else _) = o
  obtain ⟨B', st, sp⟩ := o
  dsimp only
  generalize dfs _ _ _ _ _ _ _ _ = d
  obtain ⟨Bd, order, left⟩ := d
  dsimp only
  generalize forward _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = f
  obtain ⟨sf, Bf⟩ := f
  dsimp only
  generalize backward _ _ _ _ _ _ _ _ _ _ _ _ = r
  obtain ⟨L, dead, Br, wait⟩ := r
  dsimp only
  generalize degrees _ _ _ _ _ = g
  obtain ⟨D, seen⟩ := g
  rfl

/-! ## Bits and leaders -/

theorem bit_test (t : ByteArray) (n : Nat) (i : UInt32) : bit t i = (⟨n, t⟩ : BitSet).test i.toNat := by
  rw [← SlabCursor.testU32_eq]
  unfold bit r8 SlabCursor.testU32
  show ((if h : (i >>> 3).toNat < t.size then _ else (0 : UInt8)) >>> _ &&& 1 == 1) = _
  split
  · rfl
  · show ((0 : UInt8) >>> (i &&& 7).toUInt8 &&& 1 == 1) = false
    have : (0 : UInt8) >>> (i &&& 7).toUInt8 = 0 := by
      apply UInt8.toNat_inj.mp; rw [UInt8.toNat_shiftRight]; exact Nat.zero_shiftRight _
    rw [this]; rfl

/-- The leaders of a program among the first `m` bytes of a set. -/
theorem lead_bit (p : PackedIrProg) (t : ByteArray) (m q : Nat) (hq : q / 8 < m) (hs : m ≤ t.size) (hlt : q < 2 ^ 32) :
    (withLead p (t.extract 0 m)).isLeader q = bit t q.toUInt32 := by
  have e : q.toUInt32.toNat = q := Nat.mod_eq_of_lt hlt
  rw [bit_test t p.numSlots, e]
  show (⟨p.numSlots, t.extract 0 m⟩ : BitSet).test q = _
  unfold BitSet.test
  dsimp only
  have h1 : q / 8 < (t.extract 0 m).size := by rw [ByteArray.size_extract]; omega
  rw [ite_eq_left h1, ite_eq_left (by omega)]
  have : (t.extract 0 m).get! (q / 8) = t.get! (q / 8) := by
    show (t.extract 0 m).data[q / 8]! = t.data[q / 8]!
    rw [getElem!_pos (t.extract 0 m).data (q / 8) h1, getElem!_pos t.data (q / 8) (show q / 8 < t.data.size from (by omega : q / 8 < t.size))]
    simp [ByteArray.data_extract, Array.getElem_extract]
  rw [this]

/-! ## The composition -/

theorem Plain.of_flow {p' p : PackedIrProg} (h : Plain 27 p) (f : FlowEq p' p) (hp : ∀ q < p.numSlots, PlainAt p' q) : Plain 27 p' where
  slots := by rw [f.hdr.slotsSz_eq, f.hdr.numSlots_eq]; exact h.slots
  lt := f.hdr.numSlots_eq ▸ h.lt
  pos := f.hdr.numSlots_eq ▸ h.pos
  entry := by rw [f.hdr.entryPc_eq, f.hdr.numSlots_eq]; exact h.entry
  at_ q hq := hp q (f.hdr.numSlots_eq ▸ hq)
  tags q hq := by
    have hq := f.hdr.numSlots_eq ▸ hq
    have a := h.tags q hq
    rw [(h.at_ q hq).tag] at a
    rw [(hp q hq).tag]
    have : tagNo (p.getSlot q) ≤ 27 := UInt8.le_iff_toNat_le.mpr (by have := UInt32.le_iff_toNat_le.mp a; rwa [UInt8.toNat_toUInt32] at this)
    have := UInt8.le_iff_toNat_le.mp ((f.at_ q).top this)
    exact UInt32.le_iff_toNat_le.mpr (by rw [UInt8.toNat_toUInt32]; exact this)
  wide q hq d v e := by
    have ⟨a, b⟩ := h.wide q (f.hdr.numSlots_eq ▸ hq) d v (((f.at_ q).wide d v).mp e)
    exact ⟨f.hdr.numSlots_eq.symm ▸ a, (f.at_ _).empty.mpr b⟩


theorem Blocks.outline {p : PackedIrProg} {B : ByteArray} {nb : Nat} (b : Blocks p B nb) : Outline p B nb :=
  ⟨b.pos, b.size, b.zero, b.lt, b.next, b.last, b.whole, fun q hq h => b.leaves q hq (.inl h), b.jumps, b.callee, b.tag⟩

theorem and_of_mask {a b m k : UInt32} (h : a &&& m = b &&& m) (hk : k &&& m = k) : a &&& k = b &&& k := by
  rw [← hk, ← UInt32.and_comm m k, ← UInt32.and_assoc, ← UInt32.and_assoc, h]

theorem Outline.same_table {p : PackedIrProg} {B' B : ByteArray} {nb : Nat} (b : Outline p B nb) (s : SameTable B' B nb) : Outline p B' nb := by
  have e1 : ∀ a < nb, first B' a = first B a := fun a ha => congrArg UInt32.toNat (s.ends a ha).1
  have e2 : ∀ a < nb, stop B' a = stop B a := fun a ha => congrArg UInt32.toNat (s.ends a ha).2
  have st : ∀ t, IsStart B nb t → IsStart B' nb t := fun t ⟨a, ha, e⟩ => ⟨a, ha, (e1 a ha).trans e⟩
  refine ⟨b.pos, s.size ▸ b.size, (e1 0 b.pos).trans b.zero, fun a ha => ?_, fun a ha => ?_, ?_, fun a ha d v => ?_, fun q hq h => st _ (b.leaves q hq h), fun q hq t ht h e => st _ (b.jumps q hq t ht h e),
    fun q hq c e hc hn => st _ (b.callee q hq c e hc hn), fun a ha k h1 h2 => ?_⟩
  · rw [e1 a ha, e2 a ha]; exact b.lt a ha
  · rw [e2 a (by omega), e1 _ ha]; exact b.next a ha
  · rw [e2 _ (by have := b.pos; omega)]; exact b.last
  · rw [e2 a ha]; exact b.whole a ha d v
  · rw [e2 a ha]
    have : wordOf B' a 28 >>> 16 = wordOf B a 28 >>> 16 := by
      have h := s.flags a ha
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (16 + i)) h
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at h
      rw [UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftRight]
      show ((wordOf B' a 28).toBitVec >>> 16).getLsbD i = ((wordOf B a 28).toBitVec >>> 16).getLsbD i
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      by_cases hi : i < 16
      · have m : (0xFFFF0007 : UInt32).toBitVec.getLsbD (16 + i) = true := by
          have : ∀ j : Fin 16, (0xFFFF0007#32).getLsbD (16 + j.val) = true := by decide
          exact this ⟨i, hi⟩
        rwa [m, Bool.and_true, Bool.and_true] at h
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
    rw [this]; exact b.tag a ha k h1 h2

theorem Links.same {p : PackedIrProg} {B' B H : ByteArray} {nb : Nat} (l : Links p B H nb) (s : SameTable B' B nb) : Links p B' H nb := fun b hb t ht h =>
  l b hb t ht (by
    have e1 : first B' t = first B t := congrArg UInt32.toNat (s.ends t ht).1
    have e2 : stop B' b = stop B b := congrArg UInt32.toNat (s.ends b hb).2
    rw [e1, e2] at h; exact h)

end Trjitt.Ir.FlatOptimizer
