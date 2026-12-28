import Trjitt.Ir.FrameOps
import Trjitt.Ir.SlabCursor
import Trjitt.Ir.PassBase

/-! # Frame and window accesses, one slot at a time

`LowerInv` says what a slab keeps while accesses in it are lowered. `lowerFrame`, `lowerBump` and `lowerWin` each write one slot and keep it.
`Trjitt.Ir.FrameWindowScan` decides which slots to write. -/
namespace Trjitt.Ir.FusedPipeline

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.Ir
open Trjitt.Ir.SlabCursor

/-- Exact single-slot lowering relation for the fused `r10`-frame + dual-window lowering pass. -/
def FusedFrameWinSlotRel (op' op : IrOpView) : Prop :=
  op' = op ∨
  (∃ w dst off, op = .ldx w dst 10 off ∧ op' = .fastFrameLoad w dst off) ∨
  (∃ w src off, op = .stx w 10 src off ∧ op' = .fastFrameStoreReg w src off) ∨
  (∃ w off imm, op = .stImm w 10 off imm ∧ op' = .fastFrameStoreImm w off imm) ∨
  (∃ delta, op = .alu64Imm .add 10 delta ∧ op' = .frameBump delta) ∨
  (∃ ws w dst base off delta, ws.toNat < 2 ∧ op = .ldx w dst base off ∧ op' = .fastWinLoad ws w dst base off delta) ∨
  (∃ ws w base src off delta, ws.toNat < 2 ∧ op = .stx w base src off ∧ op' = .fastWinStoreReg ws w base src off delta) ∨
  (∃ ws w base off delta imm, ws.toNat < 2 ∧ op = .stImm w base off imm ∧ op' = .fastWinStoreImm ws w base off delta imm)

theorem fusedFrameWinSlotRel_emp {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) :
    (op' == .empty) = (op == .empty) := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> rfl

/-- Linearity inversion lemmas: whenever `acc.prog.getSlot pc` is an un-lowered `ldx`/`stx`/`stImm`
    or `alu64Imm .add 10`, it MUST equal the original `p.getSlot pc`!
    This allows `runFusedFrameWinAccWith` to read exclusively from `acc.prog` with zero `p`
    retention at runtime (`RC = 1` in-place mutation via `setSlotLinear`). -/
theorem fusedFrameWinSlotRel_inv_ldx {w dst src off orig}
    (h : FusedFrameWinSlotRel (.ldx w dst src off) orig) : orig = .ldx w dst src off := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

theorem fusedFrameWinSlotRel_inv_stx {w dst src off orig}
    (h : FusedFrameWinSlotRel (.stx w dst src off) orig) : orig = .stx w dst src off := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

theorem fusedFrameWinSlotRel_inv_stImm {w dst off imm orig}
    (h : FusedFrameWinSlotRel (.stImm w dst off imm) orig) : orig = .stImm w dst off imm := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

theorem fusedFrameWinSlotRel_inv_add10 {delta orig}
    (h : FusedFrameWinSlotRel (.alu64Imm .add 10 delta) orig) : orig = .alu64Imm .add 10 delta := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

/-! ## The invariant -/

/-- `p` over the slab `s`. -/
abbrev withSlots (p : PackedIrProg) (s : ByteArray) : PackedIrProg := { p with slots := s }

/-- The slab `s` is that of `p` but for lowered accesses, none of them in a slot that `mprot` protects. -/
structure LowerInv (p : PackedIrProg) (mprot : BitSet) (s : ByteArray) : Prop where
  size       : s.size = p.slots.size
  emptyEq    : ∀ q, ((withSlots p s).getSlot q == .empty) = (p.getSlot q == .empty)
  macroTails : ∀ q, mprot.test q = true → (withSlots p s).getSlot q = p.getSlot q
  slotRel    : ∀ q < p.numSlots, FusedFrameWinSlotRel ((withSlots p s).getSlot q) (p.getSlot q)
  frameOk    : ∀ q, (withSlots p s).getSlot q = p.getSlot q ∨ FrameOpOk p.version p.cfg ((withSlots p s).getSlot q)

theorem LowerInv.refl (p : PackedIrProg) (mprot : BitSet) : LowerInv p mprot p.slots :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => .inl rfl, fun _ => .inl rfl⟩

theorem LowerInv.write {p : PackedIrProg} {mprot : BitSet} {s : ByteArray} (h : LowerInv p mprot s) {pc : Nat} {op' : IrOpView}
    (hslot : 16 * pc + 16 ≤ s.size) (hunp : mprot.test pc = false) (hwf : op'.WellFormed) (hrel : FusedFrameWinSlotRel op' (p.getSlot pc))
    (hfr : FrameOpOk p.version p.cfg op') :
    LowerInv p mprot (writeSlotRawSlots s (16 * pc) op'.encodeSlot.1 op'.encodeSlot.2) := by
  have e : withSlots p (writeSlotRawSlots s (16 * pc) op'.encodeSlot.1 op'.encodeSlot.2) = (withSlots p s).setSlot pc op' :=
    mk_writeSlotRawSlots_eq_setSlot (withSlots p s) pc op'
  have hself : ((withSlots p s).setSlot pc op').getSlot pc = op' := PackedIrProg.getSlot_setSlot_self (withSlots p s) pc op' hslot hwf
  have hne : ∀ q, q ≠ pc → ((withSlots p s).setSlot pc op').getSlot q = (withSlots p s).getSlot q := fun q hq =>
    PackedIrProg.getSlot_setSlot_ne (withSlots p s) pc q op' (Ne.symm hq)
  refine ⟨(writeSlotRawSlots_size _ _ _ _).trans h.size, ?_, ?_, ?_, ?_⟩ <;> intro q <;> rw [e] <;> by_cases hq : q = pc
  · subst hq; rw [hself]; exact fusedFrameWinSlotRel_emp hrel
  · rw [hne q hq]; exact h.emptyEq q
  · subst hq; intro ht; rw [hunp] at ht; cases ht
  · rw [hne q hq]; exact h.macroTails q
  · subst hq; intro _; rw [hself]; exact hrel
  · rw [hne q hq]; exact h.slotRel q
  · subst hq; rw [hself]; exact .inr hfr
  · rw [hne q hq]; exact h.frameOk q

/-- A slab with its invariant. At run time it is the slab. -/
abbrev Lowered (p : PackedIrProg) (mprot : BitSet) := { s : ByteArray // LowerInv p mprot s }

/-! ## A slot by its words -/

@[inline] def fusedW (lo : UInt64) : MemWidth := memWidthOfU8 (IrOpView.byte1 lo)
@[inline] def fusedOff (lo : UInt64) : Int16 := Int16.ofUInt16 (IrOpView.half2 lo)

private theorem slot_words {p : PackedIrProg} {s : ByteArray} {pc : Nat} (h : 16 * pc + 16 ≤ s.size) :
    (withSlots p s).getSlot pc = IrOpView.decodeSlot (baReadU64LE s (16 * pc)) (baReadU64LE s (16 * pc + 8)) := by
  unfold PackedIrProg.getSlot
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  dsimp only
  rw [ite_eq_left h]

private theorem decode_ldx {lo hi : UInt64} (h : IrOpView.byte0 lo = 7) :
    IrOpView.decodeSlot lo hi = .ldx (fusedW lo) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (fusedOff lo) := by
  unfold IrOpView.decodeSlot; rw [h]; rfl

private theorem decode_stx {lo hi : UInt64} (h : IrOpView.byte0 lo = 8) :
    IrOpView.decodeSlot lo hi = .stx (fusedW lo) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (fusedOff lo) := by
  unfold IrOpView.decodeSlot; rw [h]; rfl

private theorem decode_stImm {lo hi : UInt64} (h : IrOpView.byte0 lo = 9) :
    IrOpView.decodeSlot lo hi = .stImm (fusedW lo) (IrOpView.byte2 lo) (fusedOff lo) (Int32.ofUInt32 (IrOpView.word0 hi)) := by
  unfold IrOpView.decodeSlot; rw [h]; rfl

private theorem decode_add {lo hi : UInt64} (h : IrOpView.byte0 lo = 1) (h1 : IrOpView.byte1 lo = 0) :
    IrOpView.decodeSlot lo hi = .alu64Imm .add (IrOpView.byte2 lo) (Int32.ofUInt32 (IrOpView.word0 hi)) := by
  unfold IrOpView.decodeSlot; rw [h]; dsimp only; rw [h1]; rfl

/-- The access that `lo` holds stays inside the frame below `r10`. -/
def InFrame (p : PackedIrProg) (lo : UInt64) : Prop :=
  p.version.manualStackFrameBump = false ∧
    -(p.cfg.stackFrameSize : Int) ≤ (fusedOff lo).toInt ∧ (fusedOff lo).toInt + ((fusedW lo).bytes.toNat : Int) ≤ 0

private theorem slot_fits {p : PackedIrProg} {mprot : BitSet} {s : ByteArray} (h : LowerInv p mprot s) (hsz : p.slots.size = 16 * p.numSlots)
    {pc : Nat} (hpc : pc < p.numSlots) : 16 * pc + 16 ≤ s.size := by rw [h.size, hsz]; omega

/-! ## The rewrites, each out of line -/

/-- The access to the frame at `pc` becomes one of the frame. -/
@[noinline] def lowerFrame {p : PackedIrProg} {mprot : BitSet} (hsz : p.slots.size = 16 * p.numSlots) (s : Lowered p mprot) (pos : UInt32)
    (pc : Nat) (hpos : pos.toNat = 16 * pc) (hpc : pc < p.numSlots) (hunp : mprot.test pc = false)
    (hin : InFrame p (baReadU64LE s.1 (16 * pc))) : Lowered p mprot :=
  have hfit := slot_fits s.2 hsz hpc
  have hrel := s.2.slotRel pc hpc
  let lo := baReadU64LE s.1 pos.toNat
  have hlo : lo = baReadU64LE s.1 (16 * pc) := congrArg (baReadU64LE s.1) hpos
  have hin' : InFrame p lo := by rw [hlo]; exact hin
  if h7 : IrOpView.byte0 lo = 7 then
    if hb : IrOpView.byte3 lo = 10 then
      let op := IrOpView.fastFrameLoad (fusedW lo) (IrOpView.byte2 lo) (fusedOff lo)
      ⟨writeSlotRawSlots s.1 pos.toNat op.encodeSlot.1 op.encodeSlot.2, by
        rw [slot_words hfit, ← hlo, decode_ldx h7, hb] at hrel
        rw [hpos]
        exact s.2.write hfit hunp trivial (.inr (.inl ⟨_, _, _, fusedFrameWinSlotRel_inv_ldx hrel, rfl⟩)) hin'⟩
    else s
  else if h8 : IrOpView.byte0 lo = 8 then
    if hb : IrOpView.byte2 lo = 10 then
      let op := IrOpView.fastFrameStoreReg (fusedW lo) (IrOpView.byte3 lo) (fusedOff lo)
      ⟨writeSlotRawSlots s.1 pos.toNat op.encodeSlot.1 op.encodeSlot.2, by
        rw [slot_words hfit, ← hlo, decode_stx h8, hb] at hrel
        rw [hpos]
        exact s.2.write hfit hunp trivial (.inr (.inr (.inl ⟨_, _, _, fusedFrameWinSlotRel_inv_stx hrel, rfl⟩))) hin'⟩
    else s
  else if h9 : IrOpView.byte0 lo = 9 then
    if hb : IrOpView.byte2 lo = 10 then
      let op := IrOpView.fastFrameStoreImm (fusedW lo) (fusedOff lo) (Int32.ofUInt32 (IrOpView.word0 (baReadU64LE s.1 (pos.toNat + 8))))
      ⟨writeSlotRawSlots s.1 pos.toNat op.encodeSlot.1 op.encodeSlot.2, by
        rw [slot_words hfit, ← hlo, decode_stImm h9, hb, ← hpos] at hrel
        have h := s.2.write (op' := op) hfit hunp trivial (.inr (.inr (.inr (.inl ⟨_, _, _, fusedFrameWinSlotRel_inv_stImm hrel, rfl⟩)))) hin'
        rwa [← hpos] at h⟩
    else s
  else s

/-- `add r10, delta` moves the frame where the program does that by hand. -/
@[noinline] def lowerBump {p : PackedIrProg} {mprot : BitSet} (hsz : p.slots.size = 16 * p.numSlots) (hman : p.version.manualStackFrameBump = true)
    (s : Lowered p mprot) (pos : UInt32) (pc : Nat) (hpos : pos.toNat = 16 * pc) (hpc : pc < p.numSlots) (hunp : mprot.test pc = false) :
    Lowered p mprot :=
  have hfit := slot_fits s.2 hsz hpc
  have hrel := s.2.slotRel pc hpc
  let lo := baReadU64LE s.1 pos.toNat
  have hlo : lo = baReadU64LE s.1 (16 * pc) := congrArg (baReadU64LE s.1) hpos
  if h : IrOpView.byte0 lo = 1 ∧ IrOpView.byte1 lo = 0 ∧ IrOpView.byte2 lo = 10 then
    let op := IrOpView.frameBump (Int32.ofUInt32 (IrOpView.word0 (baReadU64LE s.1 (pos.toNat + 8))))
    ⟨writeSlotRawSlots s.1 pos.toNat op.encodeSlot.1 op.encodeSlot.2, by
      rw [slot_words hfit, ← hlo, decode_add h.1 h.2.1, h.2.2, ← hpos] at hrel
      have h := s.2.write (op' := op) hfit hunp trivial (.inr (.inr (.inr (.inr (.inl ⟨_, fusedFrameWinSlotRel_inv_add10 hrel, rfl⟩))))) hman
      rwa [← hpos] at h⟩
  else s

/-- The access at `pc` goes through window `ws`, whose run begins at `minOff`. -/
@[noinline] def lowerWin {p : PackedIrProg} {mprot : BitSet} (hsz : p.slots.size = 16 * p.numSlots) (s : Lowered p mprot) (pos : UInt32)
    (pc : Nat) (hpos : pos.toNat = 16 * pc) (hpc : pc < p.numSlots) (hunp : mprot.test pc = false) (ws : UInt8) (hws : ws.toNat < 2)
    (minOff : Int32) : Lowered p mprot :=
  have hfit := slot_fits s.2 hsz hpc
  have hrel := s.2.slotRel pc hpc
  let lo := baReadU64LE s.1 pos.toNat
  have hlo : lo = baReadU64LE s.1 (16 * pc) := congrArg (baReadU64LE s.1) hpos
  let delta := ((fusedOff lo).toInt32 - minOff).toUInt32.toUInt16
  if h7 : IrOpView.byte0 lo = 7 then
    let op := IrOpView.fastWinLoad ws (fusedW lo) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (fusedOff lo) delta
    ⟨writeSlotRawSlots s.1 pos.toNat op.encodeSlot.1 op.encodeSlot.2, by
      rw [slot_words hfit, ← hlo, decode_ldx h7] at hrel
      rw [hpos]
      exact s.2.write hfit hunp hws
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨ws, _, _, _, _, _, hws, fusedFrameWinSlotRel_inv_ldx hrel, rfl⟩)))))) trivial⟩
  else if h8 : IrOpView.byte0 lo = 8 then
    let op := IrOpView.fastWinStoreReg ws (fusedW lo) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (fusedOff lo) delta
    ⟨writeSlotRawSlots s.1 pos.toNat op.encodeSlot.1 op.encodeSlot.2, by
      rw [slot_words hfit, ← hlo, decode_stx h8] at hrel
      rw [hpos]
      exact s.2.write hfit hunp hws
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ws, _, _, _, _, _, hws, fusedFrameWinSlotRel_inv_stx hrel, rfl⟩))))))) trivial⟩
  else if h9 : IrOpView.byte0 lo = 9 then
    let op := IrOpView.fastWinStoreImm ws (fusedW lo) (IrOpView.byte2 lo) (fusedOff lo) delta (Int32.ofUInt32 (IrOpView.word0 (baReadU64LE s.1 (pos.toNat + 8))))
    ⟨writeSlotRawSlots s.1 pos.toNat op.encodeSlot.1 op.encodeSlot.2, by
      rw [slot_words hfit, ← hlo, decode_stImm h9, ← hpos] at hrel
      have h := s.2.write (op' := op) hfit hunp hws
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ws, _, _, _, _, _, hws, fusedFrameWinSlotRel_inv_stImm hrel, rfl⟩))))))) trivial
      rwa [← hpos] at h⟩
  else s

end Trjitt.Ir.FusedPipeline
