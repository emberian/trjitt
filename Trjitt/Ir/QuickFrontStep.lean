import Trjitt.Ir.QuickFrontAlias

/-! # One slot of main's fold, in the words of `lower` -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.Rep Trjitt.Ir.StackAliasFold.Rep.mask Trjitt.Ir.StackAliasFold.foldBaseOff Trjitt.Ir.StackAliasFold.get?_rep
  Trjitt.Ir.StackAliasFold.liveM Trjitt.Ir.StackAliasFold.offOf Trjitt.Ir.StackAliasFold.sumOff Trjitt.Ir.StackAliasFold.fits16
  Trjitt.Ir.StackAliasFold.fold_rep Trjitt.Ir.StackAliasFold.off_pos Trjitt.Ir.StackAliasFold.killM from Trjitt.Ir.StackAliasFold

/-- The operation of the lifted slot `q`. -/
def op0 (ver : Version) (T : ByteArray) (n q : Nat) : IrOpView := IrOpView.decodeSlot (slot0 ver T n q).1 (slot0 ver T n q).2

/-- The environment behind a slot that is not an `lddw`, or behind both slots of an `lddw`. -/
def nxt (x : Option IrOpView × UInt8 × AliasEnv) : AliasEnv := if x.2.1 == 0 then .empty else x.2.2

/-- The slot as main's fold leaves it. -/
def s1 (ver : Version) (T : ByteArray) (n : Nat) (a : Bool) (e : AliasEnv) (q : Nat) : UInt64 × UInt64 :=
  match (stepAliasOp ver a e (op0 ver T n q)).1 with
  | some op => op.encodeSlot
  | none => slot0 ver T n q

theorem get_rel {m : UInt64} {t : ByteArray} {e : AliasEnv} (h : RelA m t e) {r : UInt8} (hr : r < 10) :
    e.get? r = if bit m r.toUInt64 then some (Int32.ofUInt32 (r32 t (r.toUInt32 ◁ 2))) else none := by
  rw [get?_rep h, bit16 m hr]; rfl

theorem rel_none {m : UInt64} {t : ByteArray} {e : AliasEnv} (h : RelA m t e) (h0 : (e.mask == 0) = true) {d : UInt8} (hd : d < 10) : RelA (kill m d.toUInt64) t e := by
  have h1 : m.toUInt16 = 0 := by rw [← Rep.mask h]; exact beq_iff_eq.mp h0
  refine rel_mask h ?_
  rw [kill16 m hd, h1]
  rcases u8_lt10 hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem not10 {d : UInt8} (h : d < 10) : (d == 10) = false := u8_all (P := fun d => d < 10 → (d == 10) = false) (by decide +kernel) d h

section
variable {ver : Version} {T : ByteArray} {n q : Nat} {m : UInt64} {t : ByteArray} {e : AliasEnv} {a : Bool}

local notation "opc" => opcT T q
local notation "dst" => (regsT T q &&& 15)
local notation "src" => (regsT T q ▷ 4)

theorem kind_ne0 (h0 : opc ≠ 0) {k : UInt8} (_h : kindE ver opc = k) : opc ≠ 0 := h0

/-! ### The operations -/

theorem op_kind3 (h0 : opc ≠ 0) (h : kindE ver opc = 3) :
    (∃ o s, o ≠ .mov ∧ op0 ver T n q = .alu64Reg o dst s) ∨ (∃ o s, op0 ver T n q = .alu32Reg o dst s) ∨ (∃ i, op0 ver T n q = .alu64Imm .neg dst i) ∨
      (∃ i, op0 ver T n q = .alu32Imm .neg dst i) := by
  unfold op0 slot0
  simp only [h, h0, ↓reduceIte, show ¬ (3 : UInt8) < 2 by decide, show ¬ (3 : UInt8) = 2 by decide, head_ds]
  unfold IrOpView.decodeSlot
  rcases (kindOk ver opc).k3 h with ⟨ht, ho⟩ | ht | ⟨ht | ht, hs⟩
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht]; exact .inl ⟨_, _, ho, rfl⟩
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht]; exact .inr (.inl ⟨_, _, rfl⟩)
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht, hs]; exact .inr (.inr (.inl ⟨_, rfl⟩))
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht, hs]; exact .inr (.inr (.inr ⟨_, rfl⟩))

theorem op_kind4 (h0 : opc ≠ 0) (h : kindE ver opc = 4) :
    (∃ o i, o ≠ .add ∧ (o = .sub → ver.swapSubImm = true) ∧ op0 ver T n q = .alu64Imm o dst i) ∨ (∃ o i, op0 ver T n q = .alu32Imm o dst i) := by
  unfold op0 slot0
  simp only [h, h0, ↓reduceIte, show ¬ (4 : UInt8) < 2 by decide, show ¬ (4 : UInt8) = 2 by decide, show ¬ (4 : UInt8) = 3 by decide, head_d]
  unfold IrOpView.decodeSlot
  rcases (kindOk ver opc).k4 h with ⟨ht, h1, h2, _, _⟩ | ht
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht]; exact .inl ⟨_, _, h1, h2, rfl⟩
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht]; exact .inr ⟨_, _, rfl⟩

theorem op_kind5 (h0 : opc ≠ 0) (h : kindE ver opc = 5) :
    (∃ c o, op0 ver T n q = .jcc64Reg c dst src o) ∨ (∃ c o, op0 ver T n q = .jcc32Reg c dst src o) := by
  unfold op0 slot0
  simp only [h, h0, ↓reduceIte, show ¬ (5 : UInt8) < 2 by decide, show ¬ (5 : UInt8) = 2 by decide, show ¬ (5 : UInt8) = 3 by decide,
    show ¬ (5 : UInt8) = 4 by decide, head_fields]
  unfold IrOpView.decodeSlot
  rcases (kindOk ver opc).k5 h with ht | ht
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, ht]; exact .inl ⟨_, _, rfl⟩
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, ht]; exact .inr ⟨_, _, rfl⟩

theorem op_kind6 (h0 : opc ≠ 0) (h : kindE ver opc = 6) :
    (∃ c o i, op0 ver T n q = .jcc64Imm c dst o i) ∨ (∃ c o i, op0 ver T n q = .jcc32Imm c dst o i) := by
  unfold op0 slot0
  simp only [h, h0, ↓reduceIte, show ¬ (6 : UInt8) < 2 by decide, show ¬ (6 : UInt8) = 2 by decide, show ¬ (6 : UInt8) = 3 by decide,
    show ¬ (6 : UInt8) = 4 by decide, show ¬ (6 : UInt8) = 5 by decide, head_do]
  unfold IrOpView.decodeSlot
  rcases (kindOk ver opc).k6 h with ht | ht
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, ht]; exact .inl ⟨_, _, _, rfl⟩
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, ht]; exact .inr ⟨_, _, _, rfl⟩

theorem op_kind7 (h0 : opc ≠ 0) (h : kindE ver opc = 7) : (∃ o, op0 ver T n q = .ja o) ∨ op0 ver T n q = .exit := by
  unfold op0 slot0
  simp only [h, h0, ↓reduceIte, show ¬ (7 : UInt8) < 2 by decide, show ¬ (7 : UInt8) = 2 by decide, show ¬ (7 : UInt8) = 3 by decide,
    show ¬ (7 : UInt8) = 4 by decide, show ¬ (7 : UInt8) = 5 by decide, show ¬ (7 : UInt8) = 6 by decide]
  rcases (kindOk ver opc).k7 h with ⟨ho, hh⟩ | ⟨ho, hh⟩
  · have ht : tagE ver opc = 10 := by unfold tagE; rw [hh]; rfl
    rw [ho] at *
    simp only [show ((0x05 : UInt8) == 0x05) = true by decide, ↓reduceIte, head_o]
    unfold IrOpView.decodeSlot
    simp only [IrOpView.byte0_packLo, ht]
    exact .inl ⟨_, rfl⟩
  · rw [ho] at *
    simp only [show ((0x95 : UInt8) == 0x05) = false by decide, Bool.false_eq_true, ↓reduceIte, or0, hh]
    exact .inr rfl

theorem op_kind8 (h : opc = 0xbf) : op0 ver T n q = .alu64Reg .mov dst src := by
  have hk := (kindOk ver opc).k8.mpr h
  have hh := (kindOk ver opc).h8 h
  have ht : tagE ver opc = 2 := by unfold tagE; rw [hh]; rfl
  have hs : subE ver opc = 11 := by unfold subE; rw [hh]; rfl
  unfold op0 slot0
  simp only [hk, show ¬ opc = 0 by rw [h]; decide, ↓reduceIte, show ¬ (8 : UInt8) < 2 by decide, show ¬ (8 : UInt8) = 2 by decide, show ¬ (8 : UInt8) = 3 by decide,
    show ¬ (8 : UInt8) = 4 by decide, show ¬ (8 : UInt8) = 5 by decide, show ¬ (8 : UInt8) = 6 by decide, show ¬ (8 : UInt8) = 7 by decide, head_ds]
  unfold IrOpView.decodeSlot
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, ht, hs]
  rfl

/-- `add`, `sub`, and the shifts to the left and right by a constant. -/
theorem op_imm (o : AluOp) (h : (opc = 0x07 ∧ o = .add) ∨ (opc = 0x17 ∧ kindE ver opc = 10 ∧ o = .sub) ∨ (opc = 0x67 ∧ o = .lsh) ∨ (opc = 0x77 ∧ o = .rsh)) :
    op0 ver T n q = .alu64Imm o dst (Int32.ofUInt32 (immT T q)) := by
  have K := kindOk ver opc
  have hk : kindE ver opc < 13 ∧ 8 < kindE ver opc := by
    rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rw [K.k9.mpr h]; decide
    · rw [h]; decide
    · rw [K.k11.mpr h]; decide
    · rw [K.k12.mpr h]; decide
  have h0 : opc ≠ 0 := by rcases h with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have ks := u8_all (P := fun k => k < 13 ∧ 8 < k → ¬ k < 2 ∧ ¬ k = 2 ∧ ¬ k = 3 ∧ ¬ k = 4 ∧ ¬ k = 5 ∧ ¬ k = 6 ∧ ¬ k = 7 ∧ ¬ k = 8) (by decide +kernel) _ hk
  unfold op0 slot0
  simp only [h0, ks, hk.1, ↓reduceIte, head_d]
  unfold IrOpView.decodeSlot
  have hw : headE ver opc = 0x0001 ∧ o = .add ∨ headE ver opc = 0x0101 ∧ o = .sub ∨ headE ver opc = 0x0601 ∧ o = .lsh ∨ headE ver opc = 0x0701 ∧ o = .rsh := by
    rcases h with ⟨h, r⟩ | ⟨h, _, r⟩ | ⟨h, r⟩ | ⟨h, r⟩
    · exact .inl ⟨K.h9 h, r⟩
    · exact .inr (.inl ⟨K.h10 h, r⟩)
    · exact .inr (.inr (.inl ⟨K.h11 h, r⟩))
    · exact .inr (.inr (.inr ⟨K.h12 h, r⟩))
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, word0_u32]
  rcases hw with ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl⟩ <;>
    (rw [show tagE ver opc = 1 by unfold tagE; rw [hw]; rfl]; unfold subE; rw [hw]; rfl)

theorem op_wide (h : opc = 0x18) : ∃ x, op0 ver T n q = .lddw dst x := by
  have hk := (kindOk ver opc).k14.mpr h
  unfold op0 slot0
  simp only [hk, show ¬ opc = 0 by rw [h]; decide, ↓reduceIte, show ¬ (14 : UInt8) < 2 by decide, show ¬ (14 : UInt8) = 2 by decide, show ¬ (14 : UInt8) = 3 by decide,
    show ¬ (14 : UInt8) = 4 by decide, show ¬ (14 : UInt8) = 5 by decide, show ¬ (14 : UInt8) = 6 by decide, show ¬ (14 : UInt8) = 7 by decide,
    show ¬ (14 : UInt8) = 8 by decide, show ¬ (14 : UInt8) < 13 by decide, show ¬ (14 : UInt8) = 13 by decide]
  have hw : ((6 : UInt64) ||| dstIn dst) = IrOpView.packLo 6 0 dst 0 0 0 := by
    rw [← pack_fields, src0, off0, or0, or0]; rfl
  rw [hw]
  unfold IrOpView.decodeSlot
  simp only [IrOpView.byte0_packLo, IrOpView.byte2_packLo]
  exact ⟨_, rfl⟩

theorem op_callx (h : opc = 0x8d) : ∃ r, op0 ver T n q = .callReg r := by
  have hk := (kindOk ver opc).k15.mpr h
  unfold op0 slot0
  simp only [hk, show ¬ opc = 0 by rw [h]; decide, ↓reduceIte, show ¬ (15 : UInt8) < 2 by decide, show ¬ (15 : UInt8) = 2 by decide, show ¬ (15 : UInt8) = 3 by decide,
    show ¬ (15 : UInt8) = 4 by decide, show ¬ (15 : UInt8) = 5 by decide, show ¬ (15 : UInt8) = 6 by decide, show ¬ (15 : UInt8) = 7 by decide,
    show ¬ (15 : UInt8) = 8 by decide, show ¬ (15 : UInt8) < 13 by decide, show ¬ (15 : UInt8) = 13 by decide, show ¬ (15 : UInt8) = 14 by decide]
  have hw : ∀ r, ((17 : UInt64) ||| dstIn r) = IrOpView.packLo 17 0 r 0 0 0 := fun r => by
    rw [← pack_fields, src0, off0, or0, or0]; rfl
  rw [hw]
  unfold IrOpView.decodeSlot
  simp only [IrOpView.byte0_packLo, IrOpView.byte2_packLo]
  exact ⟨_, rfl⟩

theorem op_call (h : opc = 0x85) :
    op0 ver T n q = if (src == 1 || (src != 0 && ver == .v3)) = true then .callImm (let dest := q.toUInt32 + 1 + immT T q; if src == 1 && dest < n.toUInt32 then dest else n.toUInt32)
      else .callSyscall (immT T q) := by
  have hk := (kindOk ver opc).k13.mpr h
  unfold op0 slot0
  simp only [hk, show ¬ opc = 0 by rw [h]; decide, ↓reduceIte, show ¬ (13 : UInt8) < 2 by decide, show ¬ (13 : UInt8) = 2 by decide, show ¬ (13 : UInt8) = 3 by decide,
    show ¬ (13 : UInt8) = 4 by decide, show ¬ (13 : UInt8) = 5 by decide, show ¬ (13 : UInt8) = 6 by decide, show ¬ (13 : UInt8) = 7 by decide,
    show ¬ (13 : UInt8) = 8 by decide, show ¬ (13 : UInt8) < 13 by decide]
  generalize (src == 1 || (src != 0 && ver == .v3)) = c
  generalize (if (src == 1 && decide (q.toUInt32 + 1 + immT T q < n.toUInt32)) = true then q.toUInt32 + 1 + immT T q else n.toUInt32) = x
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold IrOpView.decodeSlot
    rw [show IrOpView.byte0 16 = 16 by decide]
    simp only [word0_u32]
  · simp only [↓reduceIte]
    unfold IrOpView.decodeSlot
    rw [show IrOpView.byte0 15 = 15 by decide]
    simp only [word0_u32]

theorem endian_word (h : kindE ver opc = 16) (x : UInt32) :
    ((headE ver opc ||| dstIn dst) + ((x &&& 3).toUInt64 ◁ 8)) = IrOpView.packLo 5 (subE ver opc + (x &&& 3).toUInt8) dst 0 0 0 := by
  rw [head_d, (kindOk ver opc).k16 h]
  apply UInt64.toNat_inj.mp
  have h1 := UInt8.le_iff_toNat_le.mp (endian_sub ver opc h)
  have h2 : (x &&& 3).toNat < 4 := by rw [UInt32.toNat_and]; exact Nat.lt_succ_of_le (Nat.and_le_right)
  have h3 := (dst).toNat_lt
  have e3 : (3 : UInt8).toNat = 3 := rfl
  have e1 : ((x &&& 3).toUInt64 ◁ 8).toNat = 256 * (x &&& 3).toNat := by
    show ((x &&& 3).toUInt64 <<< 8).toNat = _
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq]; omega
  have e2 : (subE ver opc + (x &&& 3).toUInt8).toNat = (subE ver opc).toNat + (x &&& 3).toNat := by
    rw [UInt8.toNat_add, UInt32.toNat_toUInt8]; omega
  rw [UInt64.toNat_add, e1, packLo_nat, packLo_nat, e2]
  simp only [show (5 : UInt8).toNat = 5 from rfl, show (0 : UInt8).toNat = 0 from rfl, show (0 : UInt16).toNat = 0 from rfl]
  omega

theorem op_endian (h0 : opc ≠ 0) (h : kindE ver opc = 16) : ∃ k, op0 ver T n q = .endian k dst := by
  unfold op0 slot0
  simp only [h, h0, ↓reduceIte, show ¬ (16 : UInt8) < 2 by decide, show ¬ (16 : UInt8) = 2 by decide, show ¬ (16 : UInt8) = 3 by decide,
    show ¬ (16 : UInt8) = 4 by decide, show ¬ (16 : UInt8) = 5 by decide, show ¬ (16 : UInt8) = 6 by decide, show ¬ (16 : UInt8) = 7 by decide,
    show ¬ (16 : UInt8) = 8 by decide, show ¬ (16 : UInt8) < 13 by decide, show ¬ (16 : UInt8) = 13 by decide, show ¬ (16 : UInt8) = 14 by decide,
    show ¬ (16 : UInt8) = 15 by decide]
  rw [endian_word h]
  unfold IrOpView.decodeSlot
  simp only [IrOpView.byte0_packLo, IrOpView.byte2_packLo]
  exact ⟨_, rfl⟩


/-! ### What each step of the fold does to `m` and `t` -/

theorem step_kill (h0 : opc ≠ 0) (hk : kindE ver opc = 3 ∨ kindE ver opc = 4 ∨ kindE ver opc = 16) (hr : RelA m t e) (hd : dst < 10) :
    (stepAliasOp ver a e (op0 ver T n q)).1 = none ∧ (stepAliasOp ver a e (op0 ver T n q)).2.1 = 1 ∧
      RelA (kill m (dst).toUInt64) t (nxt (stepAliasOp ver a e (op0 ver T n q))) := by
  have H : ∀ x : IrOpView, (stepAliasOp ver a e x = (none, 1, e.kill dst) ∨ ((e.mask == 0) = true ∧ stepAliasOp ver a e x = (none, 1, e))) →
      (stepAliasOp ver a e x).1 = none ∧ (stepAliasOp ver a e x).2.1 = 1 ∧ RelA (kill m (dst).toUInt64) t (nxt (stepAliasOp ver a e x)) := by
    rintro x (hx | ⟨hz, hx⟩) <;> rw [hx]
    · exact ⟨rfl, rfl, rel_kill hr hd⟩
    · exact ⟨rfl, rfl, rel_none hr hz hd⟩
  apply H
  rcases hk with hk | hk | hk
  · rcases op_kind3 (n := n) h0 hk with ⟨o, s, ho, hx⟩ | ⟨o, s, hx⟩ | ⟨i, hx⟩ | ⟨i, hx⟩ <;> rw [hx]
    · left; cases o <;> first | rfl | exact absurd rfl ho
    all_goals exact .inl rfl
  · rcases op_kind4 (n := n) h0 hk with ⟨o, i, h1, h2, hx⟩ | ⟨o, i, hx⟩ <;> rw [hx]
    · cases o
      case add => exact absurd rfl h1
      case sub =>
        unfold stepAliasOp
        simp only [not10 hd, h2 rfl, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        by_cases hz : (e.mask == 0) = true
        · exact .inr ⟨hz, by rw [ite_eq_left hz]⟩
        · exact .inl (by rw [ite_eq_right hz])
      all_goals exact .inl rfl
    · exact .inl rfl
  · obtain ⟨k, hx⟩ := op_endian (n := n) h0 hk
    rw [hx]; exact .inl rfl

theorem step_branch (h0 : opc ≠ 0) (hk : kindE ver opc = 5 ∨ kindE ver opc = 6) (hr : RelA m t e) :
    (stepAliasOp ver a e (op0 ver T n q)).1 = none ∧ (stepAliasOp ver a e (op0 ver T n q)).2.1 = 1 ∧ RelA m t (nxt (stepAliasOp ver a e (op0 ver T n q))) := by
  rcases hk with hk | hk
  · rcases op_kind5 (n := n) h0 hk with ⟨_, _, hx⟩ | ⟨_, _, hx⟩ <;> rw [hx] <;> exact ⟨rfl, rfl, hr⟩
  · rcases op_kind6 (n := n) h0 hk with ⟨_, _, _, hx⟩ | ⟨_, _, _, hx⟩ <;> rw [hx] <;> exact ⟨rfl, rfl, hr⟩

theorem step_none (h0 : opc ≠ 0) (hk : kindE ver opc = 7 ∨ kindE ver opc = 15) :
    (stepAliasOp ver a e (op0 ver T n q)).1 = none ∧ (stepAliasOp ver a e (op0 ver T n q)).2.1 = 0 ∧ RelA 0 t (nxt (stepAliasOp ver a e (op0 ver T n q))) := by
  rcases hk with hk | hk
  · rcases op_kind7 (n := n) h0 hk with ⟨_, hx⟩ | hx <;> rw [hx] <;> exact ⟨rfl, rfl, rel_zero t⟩
  · obtain ⟨_, hx⟩ := op_callx (ver := ver) (n := n) ((kindOk ver opc).k15.mp hk)
    rw [hx]; exact ⟨rfl, rfl, rel_zero t⟩

theorem step_call (hk : opc = 0x85) (hr : RelA m t e) :
    (stepAliasOp ver a e (op0 ver T n q)).1 = none ∧ (stepAliasOp ver a e (op0 ver T n q)).2.1 ≠ 2 ∧
      RelA (if (src == 1 || (src != 0 && ver == .v3)) = true then (if a = true then m &&& 0x3C0 else 0) else 0) t (nxt (stepAliasOp ver a e (op0 ver T n q))) := by
  rw [op_call hk]
  by_cases h : (src == 1 || (src != 0 && ver == .v3)) = true
  · simp only [h, ↓reduceIte]
    cases a
    · exact ⟨rfl, (by decide : (0 : UInt8) ≠ 2), rel_zero t⟩
    · exact ⟨rfl, (by decide : (1 : UInt8) ≠ 2), rel_saved hr⟩
  · simp only [h, ↓reduceIte]
    exact ⟨rfl, (by decide : (0 : UInt8) ≠ 2), rel_zero t⟩

theorem step_wide (hk : opc = 0x18) (hr : RelA m t e) (hd : dst < 10) :
    (stepAliasOp ver a e (op0 ver T n q)).1 = none ∧ (stepAliasOp ver a e (op0 ver T n q)).2.1 = 2 ∧
      RelA (kill m (dst).toUInt64) t (stepAliasOp ver a e (op0 ver T n q)).2.2 := by
  obtain ⟨_, hx⟩ := op_wide (ver := ver) (n := n) hk
  rw [hx]; exact ⟨rfl, rfl, rel_kill hr hd⟩

theorem step_copy (hk : opc = 0xbf) (hr : RelA m t e) (hd : dst < 10) (hs : src ≤ 10) (ht : 40 ≤ t.size) :
    (stepAliasOp ver a e (op0 ver T n q)).1 = none ∧ (stepAliasOp ver a e (op0 ver T n q)).2.1 = 1 ∧
      (if src = 10 then RelA (copies m dst) (w32 t ((dst).toUInt32 ◁ 2) 0) (nxt (stepAliasOp ver a e (op0 ver T n q)))
       else if bit m (src).toUInt64 = true then
        RelA (copies m dst) (w32 t ((dst).toUInt32 ◁ 2) (r32 t ((src).toUInt32 ◁ 2))) (nxt (stepAliasOp ver a e (op0 ver T n q)))
       else RelA (kill m (dst).toUInt64) t (nxt (stepAliasOp ver a e (op0 ver T n q)))) := by
  rw [op_kind8 hk]
  unfold stepAliasOp
  simp only [not10 hd, Bool.false_eq_true, ↓reduceIte]
  by_cases h10 : src = 10
  · simp only [h10, beq_self_eq_true, ↓reduceIte]
    exact ⟨by trivial, by trivial, rel_set hr ht hd 0⟩
  · have hs' : src < 10 := by
      have := UInt8.le_iff_toNat_le.mp hs
      exact UInt8.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne this fun h => h10 (UInt8.toNat_inj.mp h))
    simp only [h10, beq_eq_false_iff_ne.mpr h10, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : (e.mask == 0) = true
    · have h1 : m.toUInt16 = 0 := by rw [← Rep.mask hr]; exact beq_iff_eq.mp hz
      have hb : bit m (src).toUInt64 = false := by rw [bit16 m hs', h1]; unfold liveM; rw [show (0 : UInt16) &&& _ = 0 from UInt16.zero_and]; rfl
      simp only [hz, hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by trivial, by trivial, rel_none hr hz hd⟩
    · rw [ite_eq_right hz, get_rel hr hs']
      cases hb : bit m (src).toUInt64
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by trivial, by trivial, rel_kill hr hd⟩
      · simp only [↓reduceIte]
        exact ⟨by trivial, by trivial, rel_set hr ht hd _⟩

end
end Trjitt.Ir.QuickFront.Fuse
