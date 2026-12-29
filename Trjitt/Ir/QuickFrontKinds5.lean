import Trjitt.Ir.QuickFrontKinds4

/-! # Copies and shifts, with which a macro may begin -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan

section
variable {C : Ctx} {p1 : PackedIrProg} {mprot : BitSet} {W : Walk p1 mprot} {R s : Lowered p1 mprot} {pc g b : UInt32} {m m1 lw : UInt64} {t outb : ByteArray}

local notation "opc" => opcT C.T pc.toNat
local notation "dst" => (regsT C.T pc.toNat &&& 15)
local notation "src" => (regsT C.T pc.toNat ▷ 4)

/-- What the text says of the slot behind `pc`, as `lower` asks for a macro. -/
theorem mac_ask (H : Here C W R pc m m1 lw g t outb b s) (x : Bool) (hx : x = (opc != 0xbf || opcT C.T (pc.toNat + 1) &&& 0x8F == 7)) :
    (if (decide (pc + 1 < C.n.toUInt32) && (if opc == 0xbf then opcOr C.T (pc + 1) &&& 0x8F == 7 else true) && regsOr C.T (pc + 1) &&& 15 == dst && !bitAt C.lead (pc + 1)) = true then
      macroLo C.T C.lead C.n.toUInt32 pc (wordAt C.T pc) (wordAt C.T (pc + 1)) else 0) = macAt C.T C.lead C.n pc.toNat := by
  have hsm := H.ok.small
  have hlt := H.lt
  have p1' : (pc + 1).toNat = pc.toNat + 1 := add_nat (k := 1) (by decide) (by omega)
  have hN : C.n.toUInt32.toNat = C.n := toUInt32_toNat (by omega)
  have ep : pc.toNat.toUInt32 = pc := UInt32.ofNat_toNat
  have ep1 : (pc.toNat + 1).toUInt32 = pc + 1 := by rw [← p1']; exact UInt32.ofNat_toNat
  have hd : decide (pc + 1 < C.n.toUInt32) = decide (pc.toNat + 1 < C.n) := decide_eq_decide.mpr (by rw [UInt32.lt_iff_toNat_lt, p1', hN])
  unfold macAt
  rw [hd, ep, ep1]
  by_cases h1 : pc.toNat + 1 < C.n
  · obtain ⟨o1, r1, _⟩ := text_or H.ok.size hsm p1' h1
    have hl : bitAt C.lead (pc + 1) = C.L.test (pc.toNat + 1) := by rw [bitAt_eq C.n, p1']
    rw [o1, r1, hl]
    by_cases hb : opc = 0xbf
    · simp only [hb, beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_or]
    · simp only [beq_eq_false_iff_ne.mpr hb, bne_iff_ne.mpr hb, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  · rw [decide_eq_false h1]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem mask_low (m x : UInt64) (c : Bool) : (if c = true then m else (m &&& 0xFFFFFFFF) ||| (x ◁ 32)).toUInt16 = m.toUInt16 := by
  split
  · rfl
  · exact low_or_high m x

/-- `mov`. -/
theorem Here.k8 (H : Here C W R pc m m1 lw g t outb b s) (h : opc = 0xbf) {mac : UInt64} (hm : mac = macAt C.T C.lead C.n pc.toNat) {mm : UInt64} {sl : ByteArray}
    (hmm : mm = if (mac == 0) = true then m1 else (m1 &&& 0xFFFFFFFF) ||| ((pc.toUInt64 + ((mac ▷ 16) &&& 15)) ◁ 32))
    (hsl : sl = if (mac == 0) = true then out outb pc (headE C.ver opc ||| dstIn dst ||| srcIn src) else out2 outb pc mac (macroHi C.T pc mac)) :
    (src = 10 → Inv C W R (pc + 1) (copies mm dst) lw g (w32 t ((dst).toUInt32 ◁ 2) 0) sl b s) ∧
    (src ≠ 10 → bit mm (src).toUInt64 = true → Inv C W R (pc + 1) (copies mm dst) lw g (w32 t ((dst).toUInt32 ◁ 2) (r32 t ((src).toUInt32 ◁ 2))) sl b s) ∧
    (src ≠ 10 → ¬ bit mm (src).toUInt64 = true → Inv C W R (pc + 1) (kill mm (dst).toUInt64) lw g t sl b s) := by
  have K := kindOk C.ver opc
  have k := K.k8.mpr h
  have hsm := H.ok.small
  have hlt := H.lt
  have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h' => by rw [h] at h'; exact absurd h'.1 (by decide))
  have h16 : mm.toUInt16 = m1.toUInt16 := by rw [hmm]; exact mask_low m1 _ _
  have hrel : RelA mm t (C.cur pc.toNat) := rel_mask H.rel h16
  have hlow : mm.toUInt16.toNat < 1024 := by rw [h16]; exact H.low
  have hr : reach C.M pc.toNat ≤ pc.toNat := H.after (not_tail _ _ (.inr (.inr (.inr (.inr k)))))
  have hsz : sl.size = 16 * C.n := by rw [hsl]; split; rw [out_size]; exact H.inv.size; rw [out2_size]; exact H.inv.size
  have htop : (mm ▷ 32).toNat = if mac = 0 then (m1 ▷ 32).toNat else pc.toNat + ((mac ▷ 16) &&& 15).toNat := by
    rw [hmm]
    by_cases e : mac = 0
    · rw [ite_eq_left (beq_iff_eq.mpr e), ite_eq_left e]
    · rw [ite_eq_right (fun x => e (beq_iff_eq.mp x)), ite_eq_right e]
      have h15 : ((mac ▷ 16) &&& 15).toNat ≤ 15 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      have hs : (pc.toUInt64 + ((mac ▷ 16) &&& 15)).toNat = pc.toNat + ((mac ▷ 16) &&& 15).toNat := by rw [UInt64.toNat_add, UInt32.toNat_toUInt64]; omega
      rw [macro_top _ _ (by rw [hs]; omega), hs]
  have hw : ∀ q, (loW sl q, hiW sl q) = if q = pc.toNat then (if mac = 0 then slot0 C.ver C.T C.n pc.toNat else (mac, macroHi C.T pc mac)) else (loW outb q, hiW outb q) := by
    intro q
    rw [hsl]
    by_cases e : mac = 0
    · rw [ite_eq_left (beq_iff_eq.mpr e), ite_eq_left e, one_write H]
      split
      · unfold slot0; simp only [k, H.op, ↓reduceIte, show ¬ (8 : UInt8) < 2 by decide, show ¬ (8 : UInt8) = 2 by decide, show ¬ (8 : UInt8) = 3 by decide, show ¬ (8 : UInt8) = 4 by decide,
          show ¬ (8 : UInt8) = 5 by decide, show ¬ (8 : UInt8) = 6 by decide, show ¬ (8 : UInt8) = 7 by decide]
      · rfl
    · rw [ite_eq_right (fun x => e (beq_iff_eq.mp x)), ite_eq_right e, out2_words H.inv.size hsm hlt]
  have hmr : mac = if reach C.M pc.toNat ≤ pc.toNat then macAt C.T C.lead C.n pc.toNat else 0 := by rw [ite_eq_left hr]; exact hm
  have st := (step_copy (ver := C.ver) (n := C.n) (a := !C.hcr) h hrel hd (H.ok.src10 hlt H.op) H.tsz).2.2
  have ts : ∀ x, 2144 ≤ (w32 t ((dst).toUInt32 ◁ 2) x).size := fun x => by unfold w32; rw [baWriteU32LE_size]; exact H.inv.tsize
  refine ⟨fun e => ?_, fun e e2 => ?_, fun e e2 => ?_⟩
  · rw [ite_eq_left e] at st
    exact H.head (.inl h) hmr st (copies_low hlow hd) (ts _) (by rw [copies_top _ hd]; exact htop) hsz hw
  · rw [ite_eq_right e, ite_eq_left e2] at st
    exact H.head (.inl h) hmr st (copies_low hlow hd) (ts _) (by rw [copies_top _ hd]; exact htop) hsz hw
  · rw [ite_eq_right e, ite_eq_right e2] at st
    exact H.head (.inl h) hmr st (kill_low hlow _) H.inv.tsize (by rw [kill_top _ hd]; exact htop) hsz hw

/-- A macro that begins with a shift has two slots. -/
theorem span_two (P : C.Ok) {q : Nat} (hq : q < C.n) (h : opcT C.T q = 0x67 ∨ opcT C.T q = 0x77) {op : IrOpView} {sp : Nat} (hm : C.M q = some (op, sp)) : sp = 2 := by
  have two : ∀ (o : AluOp), (o = .lsh ∨ o = .rsh) → C.prog.getSlot q = .alu64Imm o (regsT C.T q &&& 15) (Int32.ofUInt32 (immT C.T q)) → sp = 2 := by
    intro o ho hop
    unfold Ctx.M matchQuickMacro at hm
    rw [hop] at hm
    rcases ho with rfl | rfl
    all_goals
      dsimp only at hm
      repeat' split at hm
      all_goals first | (cases hm; done) | (cases hm; rfl)
  rcases h with h | h
  · exact two .lsh (.inl rfl) (by rw [P.op hq]; exact op_imm .lsh (.inr (.inr (.inl ⟨h, rfl⟩))))
  · exact two .rsh (.inr rfl) (by rw [P.op hq]; exact op_imm .rsh (.inr (.inr (.inr ⟨h, rfl⟩))))

/-- A shift by a constant. -/
theorem Here.k11 (H : Here C W R pc m m1 lw g t outb b s) (h : opc = 0x67 ∨ opc = 0x77) {mac : UInt64}
    (hm : mac = if ((m1 ▷ 32).toUInt32 ≤ pc) then macAt C.T C.lead C.n pc.toNat else 0) :
    (mac = 0 → Inv C W R (pc + 1) (kill m1 (dst).toUInt64) lw g t (outHi (out outb pc (headE C.ver opc ||| dstIn dst)) pc (immT C.T pc.toNat)) b s) ∧
    (mac ≠ 0 → Inv C W R (pc + 1) ((kill m1 (dst).toUInt64 &&& 0xFFFFFFFF) ||| ((pc + 2).toUInt64 ◁ 32)) lw g t (out2 outb pc mac (macroHi C.T pc mac)) b s) := by
  have K := kindOk C.ver opc
  have hsm := H.ok.small
  have hlt := H.lt
  have hk : kindE C.ver opc < 13 ∧ 8 < kindE C.ver opc ∧ kindE C.ver opc ≠ 1 ∧ kindE C.ver opc ≠ 2 ∧ opc ≠ 0x07 := by
    rcases h with h | h
    · rw [K.k11.mpr h, h]; decide
    · rw [K.k12.mpr h, h]; decide
  have hd := H.dst10 hk.2.2.1 hk.2.2.2.1 (fun h' => hk.2.2.2.2 h'.1)
  have hop : opc = 0xbf ∨ opc = 0x67 ∨ opc = 0x77 := .inr h
  have hc : ((m1 ▷ 32).toUInt32 ≤ pc) ↔ reach C.M pc.toNat ≤ pc.toNat := by
    have := H.mac
    have hlt32 : (m1 ▷ 32).toNat < 4294967296 := by rw [shr_nat]; have := m1.toNat_lt; omega
    rw [UInt32.le_iff_toNat_le, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hlt32]
    omega
  have hmr : mac = if reach C.M pc.toNat ≤ pc.toNat then macAt C.T C.lead C.n pc.toNat else 0 := by
    rw [hm]; by_cases e : reach C.M pc.toNat ≤ pc.toNat
    · rw [ite_eq_left (hc.mpr e), ite_eq_left e]
    · rw [ite_eq_right (fun x => e (hc.mp x)), ite_eq_right e]
  have st : RelA (kill m1 (dst).toUInt64) t (nxt (stepAliasOp C.ver (!C.hcr) (C.cur pc.toNat) (op0 C.ver C.T C.n pc.toNat))) := by
    rcases h with h | h
    · rw [op_imm .lsh (.inr (.inr (.inl ⟨h, rfl⟩)))]; exact rel_kill H.rel hd
    · rw [op_imm .rsh (.inr (.inr (.inr ⟨h, rfl⟩)))]; exact rel_kill H.rel hd
  refine ⟨fun e => ?_, fun e => ?_⟩
  · refine H.head hop hmr st (kill_low H.low _) H.inv.tsize (by rw [kill_top _ hd, ite_eq_left e]) (by rw [outHi_size, out_size]; exact H.inv.size) fun q => ?_
    rw [two_writes H, ite_eq_left e, slot_sum H.op hk.1 hk.2.1]
  · have hrc : reach C.M pc.toNat ≤ pc.toNat := Classical.byContradiction fun x => e (by rw [hmr, ite_eq_right x])
    have h2 : ((mac ▷ 16) &&& 15).toNat = 2 := by
      rw [ite_eq_left hrc] at hmr
      rcases Ctx.M_cases H.ok hlt with ⟨_, h0⟩ | ⟨op, sp, e', _, mk⟩
      · exact absurd (hmr.trans (h0 hop)) e
      · obtain ⟨k, sp', s', hk', hsp, h3, hs', hform⟩ := mk.form
        rw [← hmr] at hform
        obtain ⟨_, _, _, h15, _⟩ := mac_read true hk' hsp (le10 hd) hs'
        rw [hform, h15, UInt8.toNat_toUInt64, ← h3]
        exact span_two H.ok hlt h e'
    have p2' : (pc + 2).toNat = pc.toNat + 2 := add_nat (k := 2) (by decide) (by omega)
    refine H.head hop hmr (rel_mask st (low_or_high _ _)) (by rw [low_or_high]; exact kill_low H.low _) H.inv.tsize ?_ (by rw [out2_size]; exact H.inv.size) fun q => ?_
    · rw [ite_eq_right e, h2, macro_top _ _ (by rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _), UInt32.toNat_toUInt64, p2']
    · rw [out2_words H.inv.size hsm hlt, ite_eq_right e]

end
end Trjitt.Ir.QuickFront.Fuse
