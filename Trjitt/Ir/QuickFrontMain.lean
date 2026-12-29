import Trjitt.Ir.QuickFrontLoop

/-! # Quick's pass over a lifted program is `lower` -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n Trjitt.Ir.FusedPipeline.Walk.count from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.runOptimizePackedQuickLinear Trjitt.Ir.FusedPipeline.runQuickFrameWinAcc Trjitt.Ir.FusedPipeline.buildFusedMacroProt from Trjitt.Ir.FusedPipeline
open_private Trjitt.Ir.StackAliasFold.buildBarriers Trjitt.Ir.StackAliasFold.foldStackAliasLoop from Trjitt.Ir.StackAliasFold

/-! ## Slabs by their words -/

theorem slab_ext {a b : ByteArray} {n : Nat} (ha : a.size = 16 * n) (hb : b.size = 16 * n) (h : ∀ q < n, (loW a q, hiW a q) = (loW b q, hiW b q)) : a = b := by
  have byte : ∀ i, i < 16 * n → a.get! i = b.get! i := by
    intro i hi
    have hw := h (i / 16) (by omega)
    have h1 : baReadU64LE a (16 * (i / 16)) = baReadU64LE b (16 * (i / 16)) := congrArg Prod.fst hw
    have h2 : baReadU64LE a (16 * (i / 16) + 8) = baReadU64LE b (16 * (i / 16) + 8) := congrArg Prod.snd hw
    apply UInt8.toNat_inj.mp
    by_cases h8 : i % 16 < 8
    · have x := u64_byte a (16 * (i / 16)) (i % 16) (by omega) h8
      have y := u64_byte b (16 * (i / 16)) (i % 16) (by omega) h8
      rw [show 16 * (i / 16) + i % 16 = i by omega] at x y
      rw [← x, ← y, h1]
    · have x := u64_byte a (16 * (i / 16) + 8) (i % 16 - 8) (by omega) (by omega)
      have y := u64_byte b (16 * (i / 16) + 8) (i % 16 - 8) (by omega) (by omega)
      rw [show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at x y
      rw [← x, ← y, h2]
  cases a with | mk a => cases b with | mk b =>
  congr 1
  refine Array.ext (ha.trans hb.symm) fun i h1 h2 => ?_
  have := byte i (by have : a.size = 16 * n := ha; omega)
  have x : (ByteArray.mk a).get! i = a[i] := getElem!_pos a i h1
  have y : (ByteArray.mk b).get! i = b[i] := getElem!_pos b i h2
  rw [x, y] at this; exact this

/-! ## The matcher sees only what no other pass changes -/

/-- An operation with no part in any macro. -/
def Inert (op : IrOpView) : Prop := (∀ d s, op ≠ .alu64Reg .mov d s) ∧ ∀ o x i, op = .alu64Imm o x i → o ≠ .lsh ∧ o ≠ .rsh ∧ o ≠ .arsh ∧ o ≠ .and ∧ (o = .add → x = 10)

theorem inert_acc {op : IrOpView} (h : (∃ w d b o, op = .ldx w d b o) ∨ (∃ w b s o, op = .stx w b s o) ∨ ∃ w b o i, op = .stImm w b o i) : Inert op := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem slotRel_inert {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) : op' = op ∨ (Inert op' ∧ Inert op) := by
  rcases h with h | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · exact .inl h
  all_goals
    right
    constructor <;> refine ⟨fun _ _ h => ?_, fun _ _ _ h => ?_⟩ <;> cases h
    try exact ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩

theorem ten_ne {d : UInt8} (h : d.toNat < 10) : ((10 : UInt8) == d) = false := beq_eq_false_iff_ne.mpr fun e => by rw [← e] at h; exact absurd h (by decide)

theorem second_inert {x : PackedIrProg} {B : BitSet} {q : Nat} (h : Inert (x.getSlot (q + 1))) : matchQuickMacro x B q = none := by
  unfold matchQuickMacro
  generalize x.getSlot (q + 1) = o1 at h
  generalize x.getSlot q = o0
  obtain ⟨_, h⟩ := h
  cases o0 with
  | alu64Reg o d s =>
    cases o <;> try rfl
    dsimp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      cases o1 with
      | alu64Imm o1 d1 i1 =>
        obtain ⟨a1, a2, a3, a4, a5⟩ := h _ _ _ rfl
        cases o1 <;> try first | rfl | exact absurd rfl a1 | exact absurd rfl a2 | exact absurd rfl a3 | exact absurd rfl a4
        obtain rfl := a5 rfl
        dsimp only
        rw [ten_ne hg.1.1]; rfl
      | _ => rfl
    · rfl
  | alu64Imm o d i =>
    cases o <;> try rfl
    all_goals
      dsimp only
      split
      · cases o1 with
        | alu64Imm o1 d1 i1 =>
          obtain ⟨a1, a2, a3, a4, a5⟩ := h _ _ _ rfl
          cases o1 <;> first | rfl | exact absurd rfl a1 | exact absurd rfl a2 | exact absurd rfl a3 | exact absurd rfl a4
        | _ => rfl
      · rfl
  | _ => rfl

theorem third_inert {x x' : PackedIrProg} {B : BitSet} {q : Nat} (hn : x'.numSlots = x.numSlots) (hf : interiorFree x' B = interiorFree x B) (h0 : x'.getSlot q = x.getSlot q)
    (h1 : x'.getSlot (q + 1) = x.getSlot (q + 1)) (h' : Inert (x'.getSlot (q + 2))) (h : Inert (x.getSlot (q + 2))) : matchQuickMacro x' B q = matchQuickMacro x B q := by
  unfold matchQuickMacro
  rw [h0, h1, hf, hn]
  generalize x'.getSlot (q + 2) = a' at h'
  generalize x.getSlot (q + 2) = a at h
  generalize x.getSlot (q + 1) = o1
  generalize x.getSlot q = o0
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  cases o0 with
  | alu64Reg o d s =>
    cases o <;> try rfl
    dsimp only
    split
    · cases o1 with
      | alu64Imm o1 d1 i1 =>
        cases o1 <;> try rfl
        all_goals
          dsimp only
          split
          · refine Eq.trans (b := none) ?_ ?_
            · cases a' with
              | alu64Imm o2 d2 i2 =>
                obtain ⟨a1, a2, a3, a4, _⟩ := h' _ _ _ rfl
                cases o2 <;> first | rfl | exact absurd rfl a1 | exact absurd rfl a2 | exact absurd rfl a3 | exact absurd rfl a4
              | _ => rfl
            · cases a with
              | alu64Imm o2 d2 i2 =>
                obtain ⟨a1, a2, a3, a4, _⟩ := h _ _ _ rfl
                cases o2 <;> first | rfl | exact absurd rfl a1 | exact absurd rfl a2 | exact absurd rfl a3 | exact absurd rfl a4
              | _ => rfl
          · rfl
      | _ => rfl
    · rfl
  | alu64Imm o d i => cases o <;> rfl
  | _ => rfl

theorem match_congr {p p' : PackedIrProg} {B : BitSet} (hn : p'.numSlots = p.numSlots) (hl : p'.leaders = p.leaders)
    (hs : ∀ r, p'.getSlot r = p.getSlot r ∨ (Inert (p'.getSlot r) ∧ Inert (p.getSlot r))) (q : Nat) : matchQuickMacro p' B q = matchQuickMacro p B q := by
  have hf : interiorFree p' B = interiorFree p B := by funext r; unfold interiorFree PackedIrProg.isLeader; rw [hl]
  have none0 : ∀ x : PackedIrProg, Inert (x.getSlot q) → matchQuickMacro x B q = none := fun x h =>
    match_dull h.1 (fun d i e => (h.2 _ _ _ e).1 rfl) (fun d i e => (h.2 _ _ _ e).2.1 rfl)
  rcases hs q with h0 | ⟨a, b⟩
  · rcases hs (q + 1) with h1 | ⟨a, b⟩
    · rcases hs (q + 2) with h2 | ⟨a, b⟩
      · unfold matchQuickMacro; rw [h0, h1, h2, hf, hn]
      · exact third_inert hn hf h0 h1 a b
    · rw [second_inert a, second_inert b]
  · rw [none0 _ a, none0 _ b]

/-! ## The pass -/

theorem grow_size : (grow .empty).size = 2144 := by
  unfold grow; rw [ite_eq_left (by rfl), zeroByteArray_size]; rfl

section
variable {C : Ctx}

/-- An operation behind the fold is that of the lifted slot, or both are accesses. -/
theorem fold_rel (P : C.Ok) {q : Nat} (hq : q < C.n) :
    IrOpView.decodeSlot (C.S q).1 (C.S q).2 = op0 C.ver C.T C.n q ∨ (Inert (IrOpView.decodeSlot (C.S q).1 (C.S q).2) ∧ Inert (op0 C.ver C.T C.n q)) := by
  by_cases h0 : opcT C.T q = 0
  · left; rw [Ctx.S_zero P h0]; unfold op0 slot0; simp only [h0, ↓reduceIte]
  by_cases hk : kindE C.ver (opcT C.T q) < 3
  · right
    obtain ⟨tag, sub, d, s, off, f⟩ := Ctx.S_form P hq h0
    obtain ⟨tag', sub', d', s', off', f'⟩ := form C.ver (P.fine q hq) h0
    have acc : ∀ {w hi : UInt64} {tag sub d s : UInt8} {off : UInt16}, w = IrOpView.packLo tag sub d s off 0 → tag - 7 < 3 → Inert (IrOpView.decodeSlot w hi) := by
      intro w hi tag sub d s off hw ht
      apply inert_acc
      rw [hw]; unfold IrOpView.decodeSlot
      simp only [IrOpView.byte0_packLo]
      rcases three_tags ht with rfl | rfl | rfl
      · exact .inl ⟨_, _, _, _, rfl⟩
      · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
      · exact .inr (.inr ⟨_, _, _, _, rfl⟩)
    have t7 : ∀ k : UInt8, k < 3 → k + 7 - 7 < 3 := u8_all (by decide +kernel)
    exact ⟨acc f.word (by rw [(f.acc hk).1]; exact t7 _ hk), acc f'.word (by rw [(f'.acc hk).1]; exact t7 _ hk)⟩
  · left; rw [Ctx.S_plain P hq h0 hk]; rfl

/-- **Quick's pass is `lower`.** -/
theorem quick_run (P : C.Ok) (hbar : buildBarriers C.prog = (⟨C.n, C.barr⟩, C.hcr, false)) (hb : (table C.ver).size = 1024) {bar : ByteArray}
    (hb2 : ∀ q < C.n, bitAt bar q.toUInt32 = bitAt (if C.hcr then C.lead else C.barr) q.toUInt32) (hn : C.n.toUInt32.toNat < 2 ^ 27) (ht : C.T.size = 8 * C.n.toUInt32.toNat) (h0 : 0 < C.n) :
    optimizePackedQuick.run C.prog = { C.prog with
      slots := lower C.T (table C.ver) hb C.lead bar C.n.toUInt32 hn ht (configOf C.ver C.cfg C.hcr) 0 0 0 C.n.toUInt32 (grow .empty) (zeroByteArray (16 * C.n)) } := by
  have hsm := P.small
  have hN : C.n.toUInt32.toNat = C.n := toUInt32_toNat (by omega)
  -- the fold
  obtain ⟨s1, f1, f2, f3⟩ := fold_words P C.hcr C.n 0 .empty .empty C.prog (Nat.add_zero _) rfl P.slab (fun q _ hq => P.slot q hq)
  have hres : runStackAliasFoldWithBarriers C.prog = ({ C.prog with slots := s1 }, C.B, false) := by
    unfold runStackAliasFoldWithBarriers
    rw [ite_eq_left (show (C.prog.slots.size == 16 * C.prog.numSlots) = true from beq_iff_eq.mpr P.slab), hbar]
    show (foldStackAliasLoop C.prog C.B C.hcr C.n 0 .empty .empty C.prog, C.B, false) = _
    rw [f1]
  have hsz1 : ({ C.prog with slots := s1 } : PackedIrProg).slots.size = 16 * ({ C.prog with slots := s1 } : PackedIrProg).numSlots := f2
  have hw1 : ∀ q < C.n, (loW s1 q, hiW s1 q) = C.S q := fun q hq => by rw [f3, ite_eq_left ⟨Nat.zero_le _, hq⟩]; rfl
  -- the lowering
  obtain ⟨W, R, w1, w2, w3, w4, w5, w6⟩ := lower_start { C.prog with slots := s1 } hsz1 (by show C.n < _; omega)
  have hrun : optimizePackedQuick.run C.prog = QuickMacroFusion.runWithBarriers (lowerLeaderBlocks { C.prog with slots := s1 } (BitSet.empty 0) hsz1).prog C.B := by
    show runOptimizePackedQuickLinear C.prog = _
    unfold runOptimizePackedQuickLinear
    rw [dite_eq_left ⟨P.slab, by show C.n < _; omega⟩]
    have key : ∀ (res : PackedIrProg × BitSet × Bool) (h : res.1.slots.size = 16 * res.1.numSlots), res = ({ C.prog with slots := s1 }, C.B, false) →
        (if res.2.2 = true then (runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) h).prog else QuickMacroFusion.runWithBarriers (runQuickFrameWinAcc res.1 (BitSet.empty 0) h).prog res.2.1) =
          QuickMacroFusion.runWithBarriers (lowerLeaderBlocks { C.prog with slots := s1 } (BitSet.empty 0) hsz1).prog C.B := by rintro _ h rfl; rfl
    exact key _ _ hres
  -- the matcher on the lowered program
  have hRsz : R.1.size = 16 * C.n := R.2.size.trans f2
  have out0 : ∀ (x : PackedIrProg) r, x.slots.size = 16 * C.n → ¬ r < C.n → x.getSlot r = IrOpView.decodeSlot 0 0 := by
    intro x r h1 h2
    unfold PackedIrProg.getSlot
    rw [PackedIrProg.getSlotRaw_eq_fast]
    unfold PackedIrProg.getSlotRawFast
    rw [ite_eq_right (by omega)]
  have hslot := (lowerLeaderBlocks { C.prog with slots := s1 } (BitSet.empty 0) hsz1).slotRel
  rw [w5] at hslot
  have hM : ∀ q < C.n, matchQuickMacro ({ C.prog with slots := R.1 } : PackedIrProg) C.B q = C.M q := by
    intro q _
    have a := match_congr (B := C.B) (p := ({ C.prog with slots := s1 } : PackedIrProg)) (p' := ({ C.prog with slots := R.1 } : PackedIrProg)) rfl rfl (fun r => by
      by_cases hr : r < C.n
      · exact slotRel_inert (hslot r hr)
      · left; rw [out0 _ r hRsz hr, out0 _ r f2 hr]) q
    have b := match_congr (B := C.B) (p := C.prog) (p' := ({ C.prog with slots := s1 } : PackedIrProg)) rfl rfl (fun r => by
      by_cases hr : r < C.n
      · have h1 := get_words (p := ({ C.prog with slots := s1 } : PackedIrProg)) (q := r) (by show 16 * r + 16 ≤ s1.size; omega)
        have h2 : (loW s1 r, hiW s1 r) = C.S r := hw1 r hr
        have h3 : loW s1 r = (C.S r).1 := congrArg Prod.fst h2
        have h4 : hiW s1 r = (C.S r).2 := congrArg Prod.snd h2
        have h1 : ({ C.prog with slots := s1 } : PackedIrProg).getSlot r = IrOpView.decodeSlot (loW s1 r) (hiW s1 r) := h1
        rw [h1, h3, h4, P.op hr]; exact fold_rel P hr
      · left; rw [out0 _ r f2 hr, out0 _ r P.slab hr]) q
    exact a.trans b
  obtain ⟨s3, m1, m2, m3⟩ := macro_words (p := ({ C.prog with slots := R.1 } : PackedIrProg)) (barr := C.B) (n := C.n) rfl hRsz (M := C.M) hM (fun q hq x hx => Ctx.M_span P hq x hx) C.n 0
    { C.prog with slots := R.1 } (Nat.le_add_right _ _) (Nat.le_refl _) hRsz
  have hrun2 : QuickMacroFusion.runWithBarriers ({ C.prog with slots := R.1 } : PackedIrProg) C.B = { C.prog with slots := s3 } := by
    unfold QuickMacroFusion.runWithBarriers
    rw [ite_eq_left (show (({ C.prog with slots := R.1 } : PackedIrProg).slots.size == 16 * ({ C.prog with slots := R.1 } : PackedIrProg).numSlots) = true from beq_iff_eq.mpr hRsz)]
    exact m1
  -- `lower` from its start
  have Y : MainOk C W := ⟨rfl, rfl, w1, w2, w3, w4, rfl, fun s => s.2.size.trans f2⟩
  have hw27 : (Walk.n W).toNat < 2 ^ 27 := by rw [w1]; show C.n < _; omega
  have hzero : nextGroup C.L s1 (Walk.n W) 0 hw27 = 0 := by
    obtain ⟨_, _, _, a4⟩ := nextGroup_spec C.L s1 (Walk.n W) hw27 _ 0 rfl (Nat.zero_le _)
    apply Classical.byContradiction
    intro hne
    have hlt : (0 : UInt32) < nextGroup C.L s1 (Walk.n W) 0 hw27 := UInt32.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hne (UInt32.toNat_inj.mp h))
    have := a4 0 (Nat.le_refl _) hlt P.first
    rw [main_go f2 hsm (pc := 0) h0, ite_eq_left (.inl (by decide))] at this; cases this
  have hat := w6 hw27
  rw [show nextGroup ({ C.prog with slots := s1 } : PackedIrProg).leaders ({ C.prog with slots := s1 } : PackedIrProg).slots (Walk.n W) 0 hw27 = 0 from hzero] at hat
  have I : Inv C W R 0 0 0 C.n.toUInt32 (grow .empty) (zeroByteArray (16 * C.n)) 0 ⟨s1, LowerInv.refl { C.prog with slots := s1 } _⟩ := by
    refine ⟨Nat.zero_le _, fun _ => P.leadOp 0 h0 P.first, rel_zero _, by decide, by rw [grow_size]; exact Nat.le_refl _, fun h => absurd rfl h, rfl, zeroByteArray_size _, fun q _ _ => ?_,
      fun q _ h => absurd h (Nat.not_lt_zero _), fun q h => absurd h (Nat.not_lt_zero _), hat, Nat.le_refl _, fun q _ hq => hw1 q hq, fun q h => absurd h (Nat.not_lt_zero _),
      fun c _ h => absurd h (Nat.not_lt_zero _), fun q _ h => absurd h (Nat.not_lt_zero _), .inl hN⟩
    unfold loW hiW
    rw [← Text.read_eq (by rw [zeroByteArray_size]; omega), ← Text.read_eq (by rw [zeroByteArray_size]; omega), readU64LE_zeroByteArray, readU64LE_zeroByteArray]
  obtain ⟨l1, l2⟩ := lower_fin P Y hb hb2 hn ht _ 0 0 0 C.n.toUInt32 _ _ 0 _ rfl I (fun _ => P.first)
  rw [hrun, w5]
  show QuickMacroFusion.runWithBarriers ({ C.prog with slots := R.1 } : PackedIrProg) C.B = _
  rw [hrun2]
  have : s3 = lower C.T (table C.ver) hb C.lead bar C.n.toUInt32 hn ht (configOf C.ver C.cfg C.hcr) 0 0 0 C.n.toUInt32 (grow .empty) (zeroByteArray (16 * C.n)) :=
    slab_ext m2 l1 fun q hq => by rw [m3, ite_eq_left ⟨Nat.zero_le _, hq⟩, l2 q hq]
  rw [this]

end
end Trjitt.Ir.QuickFront.Fuse
