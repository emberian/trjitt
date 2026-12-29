import Trjitt.Ir.QuickFrontTextRare
import Trjitt.Ir.QuickFrontTextRareV2
import Trjitt.Ir.QuickFrontTextRareV3

/-! # Calls, wide constants and the rest: `slot_is` -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend
open Trjitt.Backend.X64Lazy (decode_callx decode_lddw decode_call_rel decode_call_other decode_add64 int32_mod64 imm_small readRawWord_scan nibble_hi)

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FastFrontend.regs_ok Trjitt.Ir.FastFrontend.regs_store Trjitt.Ir.FastFrontend.u8_ne10 Trjitt.Ir.FastFrontend.le10 from Trjitt.Ir.FastFrontend

/-! ## The text by its fields -/

theorem join_parts (lo hi : UInt32) :
    let w : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    w.toUInt8 = lo.toUInt8 ∧ (w >>> 8).toUInt8 = (lo >>> 8).toUInt8 ∧ (w >>> 16).toUInt16 = (lo >>> 16).toUInt16 ∧ (w >>> 32).toUInt32 = hi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first | apply UInt8.eq_of_toBitVec_eq | apply UInt16.eq_of_toBitVec_eq | apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i h
  · simp (disch := omega) [h, show i < 32 by omega]
  · simp (disch := omega) [h, show 8 + i < 32 by omega]
  · simp (disch := omega) [h, show 16 + i < 32 by omega]
  · simp (disch := omega) [h]

/-- The word of the instruction at `q` holds its fields. -/
theorem word_fields {T : ByteArray} {q : Nat} (h : 8 * q + 8 ≤ T.size) :
    (baReadU64LE T (8 * q)).toUInt8 = opcT T q ∧ (baReadU64LE T (8 * q) >>> 8).toUInt8 = regsT T q ∧
    (baReadU64LE T (8 * q) >>> 16).toUInt16 = offT T q ∧ (baReadU64LE T (8 * q) >>> 32).toUInt32 = immT T q := by
  obtain ⟨h1, h2, h3⟩ := read4 (b := T) (o := 8 * q) (by omega)
  have j := join_parts (baReadU32LE T (8 * q)) (baReadU32LE T (8 * q + 4))
  unfold baReadU64LE
  rw [ite_eq_left h]
  exact ⟨j.1.trans h1.symm, j.2.1.trans h2.symm, j.2.2.1.trans h3.symm, j.2.2.2⟩

theorem raw_at {T : ByteArray} {q : Nat} (h : 8 * q + 8 ≤ T.size) :
    readRawWord T q = some ⟨opcT T q, regsT T q &&& 15, regsT T q ▷ 4, Int16.ofUInt16 (offT T q), immT T q⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := word_fields h
  rw [readRawWord_scan T q h, h1, h2, h3, h4, nibble_hi]; rfl

/-- A target in 32 bits and as a number. -/
theorem dest_int {pc n : Nat} (hpc : pc < n) (hn : n < 2 ^ 27) (imm : UInt32) :
    let t : Int := (pc : Int) + 1 + (Int32.ofUInt32 imm).toInt
    let u := pc.toUInt32 + 1 + imm
    (u < n.toUInt32 → 0 ≤ t ∧ t < n ∧ t.toNat.toUInt32 = u) ∧ (¬ u < n.toUInt32 → t < 0 ∨ t ≥ n) := by
  dsimp only
  have hi : ((Int32.ofUInt32 imm).toInt : Int) = if 2 * imm.toNat < 2 ^ 32 then (imm.toNat : Int) else (imm.toNat : Int) - (2 ^ 32 : Nat) :=
    BitVec.toInt_eq_toNat_cond imm.toBitVec
  have hb := imm.toNat_lt
  have hp := toUInt32_toNat (n := pc) (by omega)
  have hn' := toUInt32_toNat hn
  have hs : (pc.toUInt32 + 1 + imm).toNat = (pc + 1 + imm.toNat) % 2 ^ 32 := by
    rw [UInt32.toNat_add, u32_add_toNat (by rw [hp]; show pc + 1 < 2 ^ 32; omega), hp]; rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h := UInt32.lt_iff_toNat_lt.mp h
    rw [hs, hn'] at h
    have hr : (pc : Int) + 1 + (Int32.ofUInt32 imm).toInt = ((pc + 1 + imm.toNat) % 2 ^ 32 : Nat) := by rw [hi]; split <;> omega
    rw [hr]
    refine ⟨by omega, by omega, ?_⟩
    apply UInt32.toNat_inj.mp
    rw [hs]
    show ((pc + 1 + imm.toNat) % 2 ^ 32) % 2 ^ 32 = _
    omega
  · have h : ¬ (pc.toUInt32 + 1 + imm).toNat < n.toUInt32.toNat := fun g => h (UInt32.lt_iff_toNat_lt.mpr g)
    rw [hs, hn'] at h
    rw [hi]; split <;> omega

section
variable {ver : Version} {T : ByteArray} {n pc : Nat} {opc d s : UInt8} {off : UInt16} {imm imm' : UInt32}

theorem bump_is (hr : readRawWord T pc = some ⟨0x07, 10, s, Int16.ofUInt16 off, imm⟩) (hs : s ≤ 10) (hm : ver.manualStackFrameBump = true) (hi : imm &&& 63 = 0) (x y : UInt32) :
    Is ver T n pc (slotW ver 0x07 10 s off imm imm' x y) 1 := by
  have hs' : ¬ s > 10 := UInt8.not_lt.mpr hs
  refine ⟨_, _, hr, decode_add64 hr rfl, rfl, ?_, ?_, ?_⟩
  · unfold checkRegistersRaw
    simp [hs', hm, bind, Except.bind, pure, Except.pure]
  · have h64 := int32_mod64 imm hi
    unfold checkInsnStaticWithMode
    simp [hm, h64, bind, Except.bind, pure, Except.pure]
    rfl
  · cases ver <;> rfl

theorem callx_is (hr : readRawWord T pc = some ⟨0x8d, d, s, Int16.ofUInt16 off, imm⟩) (a : Acc ver T n pc 0x8d d s off imm) (hd : d < 10) (x y : UInt32) :
    Is ver T n pc (slotW ver 0x8d d s off imm imm' x y) 1 := by
  have h2 := a.callx (by cases ver <;> decide +kernel)
  have nd : ¬ d ≥ 10 := UInt8.not_le.mpr hd
  refine ⟨_, _, hr, decode_callx hr rfl, rfl, regs_ok _ pc _ _ a.src (le9 hd), ?_, ?_⟩
  · unfold checkInsnStaticWithMode
    cases ver
    · have := imm_small imm (by simpa [Version.callxUsesDst, Version.callxUsesSrc] using h2)
      simp [Version.callxUsesDst, Version.callxUsesSrc, this.1, this.2, pure, Except.pure]
    · have := imm_small imm (by simpa [Version.callxUsesDst, Version.callxUsesSrc] using h2)
      simp [Version.callxUsesDst, Version.callxUsesSrc, this.1, this.2, pure, Except.pure]
    · have : s < 10 := by simpa [Version.callxUsesDst, Version.callxUsesSrc] using h2
      simp [Version.callxUsesDst, Version.callxUsesSrc, UInt8.not_le.mpr this, pure, Except.pure]
    · simp [Version.callxUsesDst, Version.callxUsesSrc, nd, pure, Except.pure]
  · have low : imm < 10 → imm < 16 ∧ imm.toUInt8 &&& 15 = imm.toUInt8 := fun h => by
      refine ⟨(imm_small imm h).1, ?_⟩
      have h := UInt32.lt_iff_toNat_lt.mp h
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_and, show (15 : UInt8).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_toUInt8]
      have : (10 : UInt32).toNat = 10 := rfl
      omega
    cases ver
    · have := low (by simpa [Version.callxUsesDst, Version.callxUsesSrc] using h2)
      show _ = (IrOpView.packLo 17 0 (imm.toUInt8 &&& 15) 0 0 0, 0)
      rw [this.2]
      show (IrOpView.ofInsn (.callReg (if imm < 16 then imm.toUInt8 else 0xFF))).encodeSlot = _
      rw [ite_eq_left this.1]; rfl
    · have := low (by simpa [Version.callxUsesDst, Version.callxUsesSrc] using h2)
      show _ = (IrOpView.packLo 17 0 (imm.toUInt8 &&& 15) 0 0 0, 0)
      rw [this.2]
      show (IrOpView.ofInsn (.callReg (if imm < 16 then imm.toUInt8 else 0xFF))).encodeSlot = _
      rw [ite_eq_left this.1]; rfl
    · rfl
    · rfl

theorem call_is (hpc : pc < n) (hn : n < 2 ^ 27) (hT : T.size = 8 * n) (hr : readRawWord T pc = some ⟨0x85, d, s, Int16.ofUInt16 off, imm⟩)
    (a : Acc ver T n pc 0x85 d s off imm) (hd : d < 10) :
    Is ver T n pc (slotW ver 0x85 d s off imm imm' n.toUInt32 (pc.toUInt32 + 1 + imm)) 1 := by
  have hc := a.call (by cases ver <;> decide +kernel)
  have hs8 : T.size / 8 = n := by omega
  obtain ⟨din, dout⟩ := dest_int hpc hn imm
  have words : slotW ver 0x85 d s off imm imm' n.toUInt32 (pc.toUInt32 + 1 + imm) =
      if s == 1 || (s != 0 && ver == .v3) then (IrOpView.packLo 15 0 0 0 0 0, IrOpView.packHi (if s == 1 && pc.toUInt32 + 1 + imm < n.toUInt32 then pc.toUInt32 + 1 + imm else n.toUInt32) 0)
      else (IrOpView.packLo 16 0 0 0 0 0, IrOpView.packHi imm 0) := by cases ver <;> rfl
  rw [words]
  by_cases h1 : s = 1
  · subst h1
    have dec := decode_call_rel (ver := ver) hr rfl rfl
    rw [hs8] at dec
    dsimp only at dec
    by_cases hin : pc.toUInt32 + 1 + imm < n.toUInt32
    · obtain ⟨t1, t2, t3⟩ := din hin
      rw [decide_eq_false (by omega : ¬ (pc : Int) + 1 + (Int32.ofUInt32 imm).toInt < 0), decide_eq_false (by omega)] at dec
      refine ⟨_, _, hr, dec, rfl, regs_ok _ pc _ _ a.src (le9 hd), ?_, ?_⟩
      · have : ¬ n ≤ ((pc : Int) + 1 + (Int32.ofUInt32 imm).toInt).toNat := by omega
        unfold checkInsnStaticWithMode
        simp [this, bind, Except.bind, pure, Except.pure]
      · simp only [hin, decide_true, Bool.and_true, beq_self_eq_true, Bool.true_or, ↓reduceIte]
        rw [← t3]; rfl
    · cases hv : ver.staticSyscalls with
      | false => exact absurd (hc hv rfl) hin
      | true =>
        have out := dout hin
        have : (decide ((pc : Int) + 1 + (Int32.ofUInt32 imm).toInt < 0) || decide ((pc : Int) + 1 + (Int32.ofUInt32 imm).toInt ≥ (n : Int))) = true := by
          rcases out with h | h
          · rw [decide_eq_true h, Bool.true_or]
          · rw [decide_eq_true h, Bool.or_true]
        rw [this, ite_eq_left rfl, hv, ite_eq_left rfl, ← hv] at dec
        refine ⟨_, _, hr, dec, rfl, regs_ok _ pc _ _ a.src (le9 hd), ?_, ?_⟩
        · unfold checkInsnStaticWithMode
          simp [hv, bind, Except.bind, pure, Except.pure]
        · simp only [hin, decide_false, Bool.and_false, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
          rfl
  · have dec := decode_call_other (ver := ver) hr rfl h1
    rw [hs8] at dec
    dsimp only at dec
    have e1 : (s == 1) = false := beq_eq_false_iff_ne.mpr h1
    have st : ver.staticSyscalls = (ver == .v3) := by cases ver <;> rfl
    by_cases h0 : ver.staticSyscalls = true ∧ s ≠ 0
    · rw [ite_eq_left h0] at dec
      refine ⟨_, _, hr, dec, rfl, regs_ok _ pc _ _ a.src (le9 hd), ?_, ?_⟩
      · unfold checkInsnStaticWithMode
        simp [h0.1, bind, Except.bind, pure, Except.pure]
      · have e0 : (s != 0) = true := bne_iff_ne.mpr h0.2
        rw [st] at h0
        simp only [e1, e0, h0.1, Bool.false_or, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
        rfl
    · rw [ite_eq_right h0] at dec
      refine ⟨_, _, hr, dec, rfl, regs_ok _ pc _ _ a.src (le9 hd), rfl, ?_⟩
      have : (s != 0 && ver == .v3) = false := by
        rw [← st]
        cases hv : ver.staticSyscalls
        · exact Bool.and_false _
        · have : s = 0 := Decidable.byContradiction fun h => h0 ⟨hv, h⟩
          subst this; rfl
      simp only [e1, this, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
      rfl

theorem wide_is (hr : readRawWord T pc = some ⟨0x18, d, s, Int16.ofUInt16 off, imm⟩) (hv : ver.disableLddw = false) (hs : s ≤ 10) (hd : d < 10)
    {opc2 d2 s2 : UInt8} {off2 : Int16} (hr2 : readRawWord T (pc + 1) = some ⟨opc2, d2, s2, off2, imm'⟩) (h2 : opc2 = 0) (x y : UInt32) :
    Is ver T n pc (slotW ver 0x18 d s off imm imm' x y) 2 := by
  obtain ⟨n1, n2⟩ := u8_ne10 (le9 hd)
  refine ⟨_, _, hr, decode_lddw hr rfl hv hr2 h2, rfl, regs_ok _ pc _ _ hs (le9 hd), ?_, ?_⟩
  · unfold checkInsnStaticWithMode
    simp only [n1, n2, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  · have : slotW ver 0x18 d s off imm imm' x y = (IrOpView.packLo 6 0 d 0 0 0, pair imm imm') := by cases ver <;> first | rfl | exact absurd hv (by decide)
    rw [this]; rfl

theorem swap_words (u : UInt8) (hu : u = 0 ∨ u = 3) (i : UInt32) (hi : i = 16 ∨ i = 32 ∨ i = 64) (d : UInt8) :
    IrOpView.packLo 5 u d 0 0 0 + (((i ▷ 5) &&& 3).toUInt64 ◁ 8) = IrOpView.packLo 5 (u + ((i ▷ 5) &&& 3).toUInt8) d 0 0 0 := by
  rcases hu with rfl | rfl <;> rcases hi with rfl | rfl | rfl
  · exact u8_all (P := fun d => IrOpView.packLo 5 0 d 0 0 0 + ((((16 : UInt32) ▷ 5) &&& 3).toUInt64 ◁ 8) = IrOpView.packLo 5 (0 + (((16 : UInt32) ▷ 5) &&& 3).toUInt8) d 0 0 0) (by decide +kernel) d
  · exact u8_all (P := fun d => IrOpView.packLo 5 0 d 0 0 0 + ((((32 : UInt32) ▷ 5) &&& 3).toUInt64 ◁ 8) = IrOpView.packLo 5 (0 + (((32 : UInt32) ▷ 5) &&& 3).toUInt8) d 0 0 0) (by decide +kernel) d
  · exact u8_all (P := fun d => IrOpView.packLo 5 0 d 0 0 0 + ((((64 : UInt32) ▷ 5) &&& 3).toUInt64 ◁ 8) = IrOpView.packLo 5 (0 + (((64 : UInt32) ▷ 5) &&& 3).toUInt8) d 0 0 0) (by decide +kernel) d
  · exact u8_all (P := fun d => IrOpView.packLo 5 3 d 0 0 0 + ((((16 : UInt32) ▷ 5) &&& 3).toUInt64 ◁ 8) = IrOpView.packLo 5 (3 + (((16 : UInt32) ▷ 5) &&& 3).toUInt8) d 0 0 0) (by decide +kernel) d
  · exact u8_all (P := fun d => IrOpView.packLo 5 3 d 0 0 0 + ((((32 : UInt32) ▷ 5) &&& 3).toUInt64 ◁ 8) = IrOpView.packLo 5 (3 + (((32 : UInt32) ▷ 5) &&& 3).toUInt8) d 0 0 0) (by decide +kernel) d
  · exact u8_all (P := fun d => IrOpView.packLo 5 3 d 0 0 0 + ((((64 : UInt32) ▷ 5) &&& 3).toUInt64 ◁ 8) = IrOpView.packLo 5 (3 + (((64 : UInt32) ▷ 5) &&& 3).toUInt8) d 0 0 0) (by decide +kernel) d

theorem slotW16 {ver : Version} {opc t u : UInt8} (h0 : opc ≠ 0) (hk : kindE ver opc = 16) (ht : tagE ver opc = t) (hu : subE ver opc = u) (d s : UInt8) (off : UInt16)
    (imm imm' x y : UInt32) : slotW ver opc d s off imm imm' x y = (IrOpView.packLo t u d 0 0 0 + (((imm ▷ 5) &&& 3).toUInt64 ◁ 8), 0) := by
  unfold slotW
  simp only [h0, hk, ht, hu, ↓reduceIte, show ¬ (16 : UInt8) < 2 by decide, show ¬ (16 : UInt8) = 2 by decide, show ¬ (16 : UInt8) = 3 by decide,
    show ¬ (16 : UInt8) = 4 by decide, show ¬ (16 : UInt8) = 5 by decide, show ¬ (16 : UInt8) = 6 by decide, show ¬ (16 : UInt8) = 7 by decide,
    show ¬ (16 : UInt8) = 8 by decide, show ¬ (16 : UInt8) < 13 by decide, show ¬ (16 : UInt8) = 13 by decide, show ¬ (16 : UInt8) = 14 by decide,
    show ¬ (16 : UInt8) = 15 by decide]

theorem endian_is (hr : readRawWord T pc = some ⟨opc, d, s, Int16.ofUInt16 off, imm⟩) (ho : opc = 0xd4 ∧ ver.disableLe = false ∨ opc = 0xdc) (hs : s ≤ 10) (hd : d < 10)
    (hi : imm = 16 ∨ imm = 32 ∨ imm = 64) (x y : UInt32) : Is ver T n pc (slotW ver opc d s off imm imm' x y) 1 := by
  obtain ⟨n1, n2⟩ := u8_ne10 (le9 hd)
  have st : ∀ k, checkInsnStaticWithMode ver pc n (.endian k d) ver.staticSyscalls = .ok () := fun k => by
    unfold checkInsnStaticWithMode
    simp only [n1, n2, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  have w : ∃ u : UInt8, (u = 0 ∨ u = 3) ∧ slotW ver opc d s off imm imm' x y = (IrOpView.packLo 5 (u + ((imm ▷ 5) &&& 3).toUInt8) d 0 0 0, 0) ∧
      ((opc = 0xd4 ∧ ver.disableLe = false ∧ u = 0) ∨ (opc = 0xdc ∧ u = 3)) := by
    rcases ho with ⟨rfl, h⟩ | rfl
    · refine ⟨0, .inl rfl, ?_, .inl ⟨rfl, h, rfl⟩⟩
      rw [← swap_words 0 (.inl rfl) imm hi d]
      exact slotW16 (by decide) (by cases ver <;> decide) (by cases ver <;> decide) (by cases ver <;> decide) _ _ _ _ _ _ _
    · refine ⟨3, .inr rfl, ?_, .inr ⟨rfl, rfl⟩⟩
      rw [← swap_words 3 (.inr rfl) imm hi d]
      exact slotW16 (by decide) (by cases ver <;> decide) (by cases ver <;> decide) (by cases ver <;> decide) _ _ _ _ _ _ _
  obtain ⟨u, -, w, hu⟩ := w
  rw [w]
  clear w ho
  have go : ∀ k (v : UInt8), u + ((imm ▷ 5) &&& 3).toUInt8 = v → decodeAtWithMode ver T pc ver.staticSyscalls = .ok (.endian k d) →
      (IrOpView.ofInsn (.endian k d)).encodeSlot = (IrOpView.packLo 5 v d 0 0 0, 0) →
      Is ver T n pc (IrOpView.packLo 5 (u + ((imm ▷ 5) &&& 3).toUInt8) d 0 0 0, 0) 1 := fun k v e h1 h2 => by
    rw [e]; exact ⟨_, _, hr, h1, rfl, regs_ok _ pc _ _ hs (le9 hd), st k, h2⟩
  rcases hu with ⟨rfl, h, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hi with rfl | rfl | rfl
    · refine go _ 0 (by decide) (by unfold decodeAtWithMode; rw [hr]; cases ver <;> first | rfl | exact absurd h (by decide)) ?_; rfl
    · refine go _ 1 (by decide) (by unfold decodeAtWithMode; rw [hr]; cases ver <;> first | rfl | exact absurd h (by decide)) ?_; rfl
    · refine go _ 2 (by decide) (by unfold decodeAtWithMode; rw [hr]; cases ver <;> first | rfl | exact absurd h (by decide)) ?_; rfl
  · rcases hi with rfl | rfl | rfl
    · refine go _ 3 (by decide) (by unfold decodeAtWithMode; rw [hr]; cases ver <;> rfl) ?_; rfl
    · refine go _ 4 (by decide) (by unfold decodeAtWithMode; rw [hr]; cases ver <;> rfl) ?_; rfl
    · refine go _ 5 (by decide) (by unfold decodeAtWithMode; rw [hr]; cases ver <;> rfl) ?_; rfl

end

/-- **An instruction that the first walk lets pass is accepted by the verifier, and the lift writes `slot0`.** -/
theorem slot_is {ver : Version} {T : ByteArray} {n pc : Nat} (hpc : pc < n) (hn : n < 2 ^ 27) (hT : T.size = 8 * n)
    (a : Acc ver T n pc (opcT T pc) (regsT T pc &&& 15) (regsT T pc ▷ 4) (offT T pc) (immT T pc)) :
    Is ver T n pc (slot0 ver T n pc) (if cls ver (opcT T pc) = 8 then 2 else 1) := by
  rw [slot0_eq]
  have hr := raw_at (T := T) (q := pc) (by omega)
  have two : pc + 1 < n → readRawWord T (pc + 1) = _ := fun h => raw_at (T := T) (q := pc + 1) (by omega)
  have ok := cls_ok ver (opcT T pc)
  generalize opcT T pc = opc at *
  generalize regsT T pc &&& 15 = d at *
  generalize regsT T pc ▷ 4 = s at *
  obtain ⟨-, -, -, -, -, k11, k8, k2, k1, k4⟩ := ok
  have low : cls ver opc ≠ 6 → ¬ opc = 0x07 → d < 10 := fun h6 h7 => a.dst.resolve_right fun h => h.2.elim h6 fun h => h7 h.1
  by_cases h8 : cls ver opc = 8
  · obtain ⟨rfl, hv⟩ := k8.mp h8
    rw [ite_eq_left h8]
    obtain ⟨h1, h2⟩ := a.wide h8
    exact wide_is hr hv a.src (low (by rw [h8]; decide) (by decide)) (two h1) h2 _ _
  rw [ite_eq_right h8]
  by_cases hc : wordClass ver opc = 0
  · rcases rare_mem ver opc hc with h | h | h | h | h | h
    · exact absurd h a.known
    · obtain rfl := k1 h; exact call_is hpc hn hT hr a (low (by rw [h]; decide) (by decide))
    · obtain rfl := k2 h; exact callx_is hr a (low (by rw [h]; decide) (by decide)) _ _
    · refine endian_is hr (k4 h) a.src (low (by rw [h]; decide) ?_) (a.endi h) _ _
      rcases k4 h with ⟨rfl, _⟩ | rfl <;> decide
    · exact absurd h h8
    · cases ver
      · exact rare_v0 hr a h _ _
      · exact rare_v1 hr a h _ _
      · exact rare_v2 hr a h _ _
      · exact rare_v3 hr a h _ _
  · by_cases hd : d < 10 ∨ cls ver opc = 6
    · exact common_is hr a hc hd
    · rcases a.dst with h | ⟨rfl, h | ⟨rfl, hm, hi⟩⟩
      · exact absurd (.inl h) hd
      · exact absurd (.inr h) hd
      · exact bump_is hr a.src hm hi _ _

#trjitt_verify_axioms slot_is

end Trjitt.Ir.QuickFront.Text
