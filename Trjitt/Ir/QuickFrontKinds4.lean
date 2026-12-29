import Trjitt.Ir.QuickFrontKinds3

/-! # Sums, copies, shifts, accesses -/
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

theorem slot_sum {ver : Version} {T : ByteArray} {n q : Nat} (h0 : opcT T q ≠ 0) (h1 : kindE ver (opcT T q) < 13) (h2 : 8 < kindE ver (opcT T q)) :
    slot0 ver T n q = (headE ver (opcT T q) ||| dstIn (regsT T q &&& 15), (immT T q).toUInt64) := by
  have ks := u8_all (P := fun k => k < 13 ∧ 8 < k → ¬ k < 2 ∧ ¬ k = 2 ∧ ¬ k = 3 ∧ ¬ k = 4 ∧ ¬ k = 5 ∧ ¬ k = 6 ∧ ¬ k = 7 ∧ ¬ k = 8) (by decide +kernel) _ ⟨h1, h2⟩
  unfold slot0; simp only [h0, ks, h1, ↓reduceIte]

/-- `add r10` moves the frame. -/
theorem Here.bump (H : Here C W R pc m m1 lw g t outb b s) (h7 : opc = 0x07) (hd : dst = 10) :
    Inv C W R (pc + 1) 0 lw g t (outHi (out outb pc 20) pc (immT C.T pc.toNat)) b s := by
  have K := kindOk C.ver opc
  have k := K.k9.mpr h7
  have hM := M_none H.ok H.lt (by rw [h7]; decide)
  have hS := Ctx.S_plain H.ok H.lt H.op (by rw [k]; decide)
  have hman : C.ver.manualStackFrameBump = true := by
    rcases (H.ok.fine _ H.lt).dst with h | h | ⟨_, h' | h' | h'⟩
    · rw [hd] at h; exact absurd h (by decide)
    · exact absurd h H.op
    · rw [k] at h'; exact absurd h' (by decide)
    · rw [k] at h'; exact absurd h' (by decide)
    · exact h'.2
  have hr : reach C.M pc.toNat ≤ pc.toNat := by
    apply Classical.byContradiction
    intro hc
    have := (inside H.ok (Nat.le_of_lt H.lt) (by omega)).2.2.1
    rw [hd] at this; exact absurd this (by decide)
  have hw : slot0 C.ver C.T C.n pc.toNat = (IrOpView.packLo 1 0 10 0 0 0, (immT C.T pc.toNat).toUInt64) := by
    rw [slot_sum H.op (by rw [k]; decide) (by rw [k]; decide), head_d, hd]
    unfold tagE subE; rw [K.h9 h7]; rfl
  have hF : C.F pc.toNat = 20 := by
    unfold Ctx.F; rw [hS, hw]; exact fr_bump hman (by dsimp only; decide) (by dsimp only; decide)
  have hc : isCand C.win10 (C.F pc.toNat) = false := by rw [hF]; unfold isCand; rw [ev_none (by decide)]; rfl
  have st : stepAliasOp C.ver (!C.hcr) (C.cur pc.toNat) (op0 C.ver C.T C.n pc.toNat) = (none, 1, .empty) := step_bump h7 hd
  refine H.inv.next H.ok H.lt H.goes H.word (by rw [h7]; decide) (by rw [H.env (by rw [h7]; decide), st]; exact rel_zero t) (by decide) H.inv.tsize ?_ (by rw [outHi_size, out_size]; exact H.inv.size)
    (fun q _ => ?_) (by rw [hc]; simp)
  · rw [reach_same (.inl hM)]; have := zero_top pc.toNat; omega
  · rw [two_writes H, wait_none (.inl hM), hF, hS, hw]

/-- A sum with a constant, where the copy stays within reach. -/
theorem Here.sum_in (H : Here C W R pc m m1 lw g t outb b s) (down : Bool) (hk : (down = false ∧ kindE C.ver opc = 9) ∨ (down = true ∧ kindE C.ver opc = 10)) (hd : dst < 10)
    (hb : bit m1 (dst).toUInt64 = true) (hx : moved t (dst).toUInt32 down (immT C.T pc.toNat) ≠ 0x80000000) :
    Inv C W R (pc + 1) m1 lw g (w32 t ((dst).toUInt32 ◁ 2) (moved t (dst).toUInt32 down (immT C.T pc.toNat))) (outHi (out outb pc (headE C.ver opc ||| dstIn dst)) pc (immT C.T pc.toNat)) b s := by
  have K := kindOk C.ver opc
  have st := step_add (ver := C.ver) (n := C.n) (a := !C.hcr) down hk H.rel hd H.tsz
  have st2 := st.2.2
  dsimp only at st2
  rw [ite_eq_left ⟨hb, hx⟩] at st2
  have ko : kindE C.ver opc < 13 ∧ 8 < kindE C.ver opc ∧ ¬ kindE C.ver opc < 3 ∧ opc ≠ 0xbf ∧ opc ≠ 0x67 ∧ opc ≠ 0x77 ∧ opc ≠ 0x18 := by
    rcases hk with ⟨_, k⟩ | ⟨_, k⟩
    · rw [k, K.k9.mp k]; decide
    · rw [k, (K.k10 k).1]; decide
  refine H.plain ko.2.2.1 (fun h => by rw [h.2] at hd; exact absurd hd (by decide)) ⟨ko.2.2.2.1, ko.2.2.2.2.1, ko.2.2.2.2.2.1⟩ ko.2.2.2.2.2.2 st2 H.low (by unfold w32; rw [baWriteU32LE_size]; exact H.inv.tsize)
    (.inl rfl) (by rw [outHi_size, out_size]; exact H.inv.size) fun q => ?_
  rw [two_writes H, slot_sum H.op ko.1 ko.2.1]

theorem Here.sum_out (H : Here C W R pc m m1 lw g t outb b s) (down : Bool) (hk : (down = false ∧ kindE C.ver opc = 9) ∨ (down = true ∧ kindE C.ver opc = 10)) (hd : dst < 10)
    (hb : ¬ (bit m1 (dst).toUInt64 = true ∧ moved t (dst).toUInt32 down (immT C.T pc.toNat) ≠ 0x80000000)) :
    Inv C W R (pc + 1) (kill m1 (dst).toUInt64) lw g t (outHi (out outb pc (headE C.ver opc ||| dstIn dst)) pc (immT C.T pc.toNat)) b s := by
  have K := kindOk C.ver opc
  have st := step_add (ver := C.ver) (n := C.n) (a := !C.hcr) down hk H.rel hd H.tsz
  have st2 := st.2.2
  dsimp only at st2
  rw [ite_eq_right hb] at st2
  have ko : kindE C.ver opc < 13 ∧ 8 < kindE C.ver opc ∧ ¬ kindE C.ver opc < 3 ∧ opc ≠ 0xbf ∧ opc ≠ 0x67 ∧ opc ≠ 0x77 ∧ opc ≠ 0x18 := by
    rcases hk with ⟨_, k⟩ | ⟨_, k⟩
    · rw [k, K.k9.mp k]; decide
    · rw [k, (K.k10 k).1]; decide
  refine H.plain ko.2.2.1 (fun h => by rw [h.2] at hd; exact absurd hd (by decide)) ⟨ko.2.2.2.1, ko.2.2.2.2.1, ko.2.2.2.2.2.1⟩ ko.2.2.2.2.2.2 st2 (kill_low H.low _) H.inv.tsize
    (.inl (kill_top _ hd)) (by rw [outHi_size, out_size]; exact H.inv.size) fun q => ?_
  rw [two_writes H, slot_sum H.op ko.1 ko.2.1]

/-- An instruction with which a macro may begin. -/
theorem Here.head (H : Here C W R pc m m1 lw g t outb b s) (hop : opc = 0xbf ∨ opc = 0x67 ∨ opc = 0x77) {mac : UInt64}
    (hm : mac = if reach C.M pc.toNat ≤ pc.toNat then macAt C.T C.lead C.n pc.toNat else 0) {m' : UInt64} {t' out' : ByteArray}
    (hrel : RelA m' t' (nxt (stepAliasOp C.ver (!C.hcr) (C.cur pc.toNat) (op0 C.ver C.T C.n pc.toNat)))) (hlow : m'.toUInt16.toNat < 1024) (ht : 2144 ≤ t'.size)
    (htop : (m' ▷ 32).toNat = if mac = 0 then (m1 ▷ 32).toNat else pc.toNat + ((mac ▷ 16) &&& 15).toNat) (hsz : out'.size = 16 * C.n)
    (hout : ∀ q, (loW out' q, hiW out' q) = if q = pc.toNat then (if mac = 0 then slot0 C.ver C.T C.n pc.toNat else (mac, macroHi C.T pc mac)) else (loW outb q, hiW outb q)) :
    Inv C W R (pc + 1) m' lw g t' out' b s := by
  have K := kindOk C.ver opc
  have hk : ¬ kindE C.ver opc < 3 := by
    rcases hop with h | h | h
    · rw [K.k8.mpr h]; decide
    · rw [K.k11.mpr h]; decide
    · rw [K.k12.mpr h]; decide
  have h18 : opc ≠ 0x18 := by rcases hop with h | h | h <;> rw [h] <;> decide
  have hS := Ctx.S_plain H.ok H.lt H.op hk
  obtain ⟨tag, sub, d, x, off, f⟩ := Ctx.S_form H.ok H.lt H.op
  obtain ⟨_, hd, hd10⟩ := f.head hop
  have hF : C.F pc.toNat = (C.S pc.toNat).1 := by
    apply fr_plain
    · rw [f.word, IrOpView.byte0_packLo]; exact f.other hk
    · rintro ⟨_, _, h2⟩
      rw [f.word, IrOpView.byte2_packLo] at h2; rw [h2] at hd10; exact absurd hd10 (by decide)
  have hc : isCand C.win10 (C.F pc.toNat) = false := by
    rw [hF]; unfold isCand; rw [ev_none (by rw [f.word, IrOpView.byte0_packLo]; exact f.other hk)]; rfl
  have hmac := H.mac
  have ep : pc.toNat.toUInt32 = pc := UInt32.ofNat_toNat
  have both : max (pc.toNat + 1) (m' ▷ 32).toNat = max (pc.toNat + 1) (reach C.M (pc.toNat + 1)) ∧ C.wait pc.toNat = if mac = 0 then slot0 C.ver C.T C.n pc.toNat else (mac, macroHi C.T pc mac) := by
    by_cases hr : reach C.M pc.toNat ≤ pc.toNat
    · rw [ite_eq_left hr] at hm
      rcases Ctx.M_cases H.ok H.lt with ⟨e, h0⟩ | ⟨op, sp, e, _, mk⟩
      · have m0 : mac = 0 := hm.trans (h0 hop)
        rw [ite_eq_left m0] at htop ⊢
        rw [htop, reach_same (.inl e), wait_none (.inl e), hF, hS]
        exact ⟨by omega, rfl⟩
      · obtain ⟨k, sp', s', hk', hsp, h3, hs', hform⟩ := mk.form
        rw [← hm] at hform mk
        obtain ⟨n0, _, _, h15, _⟩ := mac_read true hk' hsp (le10 (hd ▸ hd10)) hs'
        rw [← hform] at n0 h15
        rw [ite_eq_right n0] at htop ⊢
        refine ⟨?_, ?_⟩
        · rw [htop, h15, UInt8.toNat_toUInt64, ← h3, reach, ite_eq_right (by omega), e]
        · unfold Ctx.wait withMac headOp
          rw [ite_eq_right (by omega), e]
          show op.encodeSlot = _
          rw [mk.enc, ep]
    · rw [ite_eq_right hr] at hm
      rw [ite_eq_left hm] at htop ⊢
      rw [htop, reach_same (.inr (by omega)), wait_none (.inr (by omega)), hF, hS]
      exact ⟨by omega, rfl⟩
  refine H.inv.next H.ok H.lt H.goes H.word h18 (by rw [H.env h18]; exact hrel) hlow ht both.1 hsz (fun q _ => ?_) (by rw [hc]; simp)
  rw [hout, both.2]

theorem acc_words (H : Here C W R pc m m1 lw g t outb b s) (lo : UInt64) (hi : UInt32) (q : Nat) :
    (loW (out (outHi outb pc hi) pc lo) q, hiW (out (outHi outb pc hi) pc lo) q) = if q = pc.toNat then (lo, hi.toUInt64) else (loW outb q, hiW outb q) := by
  have hw := outHi_words H.inv.size H.ok.small H.lt hi q
  rw [out_words (by rw [outHi_size]; exact H.inv.size) H.ok.small H.lt]
  by_cases e : q = pc.toNat
  · rw [ite_eq_left e] at hw ⊢; rw [ite_eq_left e, show hiW (outHi outb pc hi) q = _ from congrArg Prod.snd hw]
  · rw [ite_eq_right e] at hw ⊢; rw [ite_eq_right e]; exact hw

/-- An access. -/
theorem Here.acc (H : Here C W R pc m m1 lw g t outb b s) (hk : kindE C.ver opc < 3) {g' : UInt32}
    (hg : g' = if g.toNat = C.n ∧ (accWord C.ver (configOf C.ver C.cfg C.hcr) m1 t opc dst src (offT C.T pc.toNat)).2 = true then pc else g) :
    Inv C W R (pc + 1) (if (kindE C.ver opc == 0) = true then kill m1 (dst).toUInt64 else m1) lw g' t
      (out (if (kindE C.ver opc == 2) = true then outHi outb pc (immT C.T pc.toNat) else outb) pc (accWord C.ver (configOf C.ver C.cfg C.hcr) m1 t opc dst src (offT C.T pc.toNat)).1) b s := by
  have K := kindOk C.ver opc
  have he := H.ok.entryOk H.lt H.op
  have hs := H.ok.src10 H.lt H.op
  have hd10 : dst ≤ 10 := le10_and (by rcases (H.ok.fine _ H.lt).dst with h | h | h; exact .inl h; exact absurd h H.op; exact .inr h.1)
  have hop : opc ≠ 0xbf ∧ opc ≠ 0x67 ∧ opc ≠ 0x77 := ⟨fun e => by rw [K.k8.mpr e] at hk; exact absurd hk (by decide), fun e => by rw [K.k11.mpr e] at hk; exact absurd hk (by decide),
    fun e => by rw [K.k12.mpr e] at hk; exact absurd hk (by decide)⟩
  have h18 : opc ≠ 0x18 := fun e => by rw [K.k14.mpr e] at hk; exact absurd hk (by decide)
  have hM := M_none H.ok H.lt hop
  have ks : kindE C.ver opc = 0 ∨ kindE C.ver opc = 1 ∨ kindE C.ver opc = 2 := u8_all (P := fun k => k < 3 → k = 0 ∨ k = 1 ∨ k = 2) (by decide +kernel) _ hk
  have A := acc_eq C.ver C.cfg C.hcr m1 t (offT C.T pc.toNat) hk he (bit10_low H.low) hd10 hs (fun _ => trivial)
  dsimp only at A
  -- the step of the fold, and its word
  have key : RelA (if (kindE C.ver opc == 0) = true then kill m1 (dst).toUInt64 else m1) t (nxt (stepAliasOp C.ver (!C.hcr) (C.cur pc.toNat) (op0 C.ver C.T C.n pc.toNat))) ∧
      accWord C.ver (configOf C.ver C.cfg C.hcr) m1 t opc dst src (offT C.T pc.toNat) = (C.F pc.toNat, isCand C.win10 (C.F pc.toNat)) ∧
      (C.S pc.toNat).2 = if (kindE C.ver opc == 2) = true then (immT C.T pc.toNat).toUInt64 else 0 := by
    rcases ks with k | k | k
    · have hd := H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => by rw [K.k9.mpr h.1] at k; exact absurd k (by decide))
      obtain ⟨_, r, w⟩ := step_load (n := C.n) (a := !C.hcr) H.op he k H.rel hd hs
      have w : C.S pc.toNat = _ := w
      rw [slot_load H.op he k] at w
      rw [A]; unfold Ctx.F Ctx.win10; rw [w]
      simp only [k]
      refine ⟨r, ?_, ?_⟩
      · show (fr C.ver C.cfg (if Through m1 t src (offT C.T pc.toNat) then IrOpView.packLo 7 (subE C.ver opc) dst 10 (farOff t src (offT C.T pc.toNat)) 0 else IrOpView.packLo 7 (subE C.ver opc) dst src (offT C.T pc.toNat) 0),
          isCand (!C.cfg.enableStackFrameGaps) (fr C.ver C.cfg (if Through m1 t src (offT C.T pc.toNat) then IrOpView.packLo 7 (subE C.ver opc) dst 10 (farOff t src (offT C.T pc.toNat)) 0 else IrOpView.packLo 7 (subE C.ver opc) dst src (offT C.T pc.toNat) 0))) = _
        by_cases hT : Through m1 t src (offT C.T pc.toNat) <;> simp only [hT, ↓reduceIte]
      · by_cases hT : Through m1 t src (offT C.T pc.toNat) <;> simp only [hT, ↓reduceIte] <;> rfl
    · obtain ⟨_, r, w⟩ := step_store (n := C.n) (a := !C.hcr) H.op he k H.rel hd10
      have w : C.S pc.toNat = _ := w
      rw [slot_store H.op he k] at w
      rw [A]; unfold Ctx.F Ctx.win10; rw [w]
      simp only [k]
      refine ⟨r, ?_, ?_⟩
      · show (fr C.ver C.cfg (if Through m1 t dst (offT C.T pc.toNat) then IrOpView.packLo 8 (subE C.ver opc) 10 src (farOff t dst (offT C.T pc.toNat)) 0 else IrOpView.packLo 8 (subE C.ver opc) dst src (offT C.T pc.toNat) 0),
          isCand (!C.cfg.enableStackFrameGaps) (fr C.ver C.cfg (if Through m1 t dst (offT C.T pc.toNat) then IrOpView.packLo 8 (subE C.ver opc) 10 src (farOff t dst (offT C.T pc.toNat)) 0 else IrOpView.packLo 8 (subE C.ver opc) dst src (offT C.T pc.toNat) 0))) = _
        by_cases hT : Through m1 t dst (offT C.T pc.toNat) <;> simp only [hT, ↓reduceIte]
      · by_cases hT : Through m1 t dst (offT C.T pc.toNat) <;> simp only [hT, ↓reduceIte] <;> rfl
    · obtain ⟨_, r, w⟩ := step_storeImm (n := C.n) (a := !C.hcr) H.op he k H.rel hd10
      have w : C.S pc.toNat = _ := w
      rw [slot_storeImm H.op he k] at w
      rw [A]; unfold Ctx.F Ctx.win10; rw [w]
      simp only [k]
      refine ⟨r, ?_, ?_⟩
      · show (fr C.ver C.cfg (if Through m1 t dst (offT C.T pc.toNat) then IrOpView.packLo 9 (subE C.ver opc) 10 0 (farOff t dst (offT C.T pc.toNat)) 0 else IrOpView.packLo 9 (subE C.ver opc) dst 0 (offT C.T pc.toNat) 0),
          isCand (!C.cfg.enableStackFrameGaps) (fr C.ver C.cfg (if Through m1 t dst (offT C.T pc.toNat) then IrOpView.packLo 9 (subE C.ver opc) 10 0 (farOff t dst (offT C.T pc.toNat)) 0 else IrOpView.packLo 9 (subE C.ver opc) dst 0 (offT C.T pc.toNat) 0))) = _
        by_cases hT : Through m1 t dst (offT C.T pc.toNat) <;> simp only [hT, ↓reduceIte]
      · by_cases hT : Through m1 t dst (offT C.T pc.toNat) <;> simp only [hT, ↓reduceIte] <;> rfl
  obtain ⟨r, a, hi⟩ := key
  rw [a] at hg ⊢
  have htop : (if (kindE C.ver opc == 0) = true then kill m1 (dst).toUInt64 else m1) ▷ 32 = m1 ▷ 32 := by
    split
    · rename_i k
      have k := beq_iff_eq.mp k
      exact kill_top _ (H.dst10 (by rw [k]; decide) (by rw [k]; decide) (fun h => by rw [K.k9.mpr h.1] at k; exact absurd k (by decide)))
    · rfl
  refine H.inv.next H.ok H.lt H.goes H.word h18 (by rw [H.env h18]; exact r) (by split; exact kill_low H.low _; exact H.low) H.inv.tsize ?_ ?_ (fun q _ => ?_) hg
  · rw [reach_same (.inl hM), htop]; have := H.mac; omega
  · rw [out_size]; split; rw [outHi_size]; exact H.inv.size; exact H.inv.size
  · rw [wait_none (.inl hM), hi]
    by_cases k : (kindE C.ver opc == 2) = true
    · rw [ite_eq_left k, ite_eq_left k, acc_words H]
    · rw [ite_eq_right k, ite_eq_right k, one_write H]

end
end Trjitt.Ir.QuickFront.Fuse
