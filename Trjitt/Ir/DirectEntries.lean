import Trjitt.Ir.PassBase
import Trjitt.Backend.Reach
import Trjitt.Ir.MacroLiveness
import Trjitt.Ir.FastFrontend

/-! Separate canonical callx entry points from direct native block starts.
    Only freshly lifted slots can opt in. After an indirect landing the existing
    raw interpreter follows branches until it reaches a canonical entry. -/
namespace Trjitt.Ir.DirectEntries

open Trjitt.Sbpf

/-! ### Zero-Allocation Raw-Tag `scanProgFlags` `@[csimp]` Accelerator -/

private def scanProgFlagsFastLoop (slots : ByteArray) :
    Nat → Nat → Bool → Bool → Bool → ProgFlags
  | 0, _, hImm, hReg, hMac =>
    { hasCallImm := hImm, hasCallReg := hReg, hasMacroOp := hMac }
  | rem + 1, i, hImm, hReg, hMac =>
    let base := 16 * i
    let tag : UInt8 :=
      if base + 16 ≤ slots.size then IrOpView.byte0 (FastByteSlab.baReadU64LE slots base) else 0
    let hImm' := if tag == 15 then true else hImm
    let hReg' := if tag == 17 then true else hReg
    let hMac' := if tag ≥ 28 then true else hMac
    scanProgFlagsFastLoop slots rem (i + 1) hImm' hReg' hMac'

def scanProgFlagsFast (p : PackedIrProg) : ProgFlags :=
  scanProgFlagsFastLoop p.slots p.numSlots 0 false false false

private theorem scanProgFlagsFastLoop_eq (p : PackedIrProg) :
    ∀ rem i (fl : ProgFlags),
      scanProgFlagsFastLoop p.slots rem i fl.hasCallImm fl.hasCallReg fl.hasMacroOp =
        scanProgFlagsLoop p rem i fl
  | 0, _, fl => by cases fl; rfl
  | rem + 1, i, fl => by
    unfold scanProgFlagsFastLoop scanProgFlagsLoop
    have hslot : p.getSlot i =
        if 16 * i + 16 ≤ p.slots.size then
          IrOpView.decodeSlot (FastByteSlab.baReadU64LE p.slots (16 * i))
                              (FastByteSlab.baReadU64LE p.slots (16 * i + 8))
        else .empty := by
      unfold PackedIrProg.getSlot
      rw [PackedIrProg.getSlotRaw_eq_fast]
      unfold PackedIrProg.getSlotRawFast
      by_cases h : 16 * i + 16 ≤ p.slots.size
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; rfl
    rw [hslot]
    by_cases hsz : 16 * i + 16 ≤ p.slots.size
    · simp only [hsz, ↓reduceIte]
      generalize FastByteSlab.baReadU64LE p.slots (16 * i) = lo
      generalize FastByteSlab.baReadU64LE p.slots (16 * i + 8) = hi
      by_cases h15 : IrOpView.byte0 lo = 15
      · have hge : ¬ (IrOpView.byte0 lo ≥ 28) := by rw [h15]; decide
        unfold IrOpView.decodeSlot
        rw [h15]
        have h15_17 : ((15 : UInt8) == 17) = false := rfl
        have h15_28 : ¬ ((15 : UInt8) ≥ 28) := by decide
        simp only [beq_self_eq_true, h15_17, h15_28, Bool.false_eq_true, ↓reduceIte]
        exact scanProgFlagsFastLoop_eq p rem (i + 1) { fl with hasCallImm := true }
      · by_cases h17 : IrOpView.byte0 lo = 17
        · have hge : ¬ (IrOpView.byte0 lo ≥ 28) := by rw [h17]; decide
          unfold IrOpView.decodeSlot
          rw [h17]
          have h17_15 : ((17 : UInt8) == 15) = false := rfl
          have h17_28 : ¬ ((17 : UInt8) ≥ 28) := by decide
          simp only [h17_15, beq_self_eq_true, h17_28, Bool.false_eq_true, ↓reduceIte]
          exact scanProgFlagsFastLoop_eq p rem (i + 1) { fl with hasCallReg := true }
        · by_cases h28 : IrOpView.byte0 lo ≥ 28
          · have hb15 : (IrOpView.byte0 lo == 15) = false := beq_false_of_ne h15
            have hb17 : (IrOpView.byte0 lo == 17) = false := beq_false_of_ne h17
            simp only [hb15, hb17, Bool.false_eq_true, ↓reduceIte, h28]
            refine (scanProgFlagsFastLoop_eq p rem (i + 1) { fl with hasMacroOp := true }).trans ?_
            congr 1
            generalize hop : IrOpView.decodeSlot lo hi = op
            unfold IrOpView.decodeSlot at hop
            split at hop <;> subst hop <;> first | rfl | (rename_i heq; rw [heq] at h28; exact absurd h28 (by decide))
          · have hb15 : (IrOpView.byte0 lo == 15) = false := beq_false_of_ne h15
            have hb17 : (IrOpView.byte0 lo == 17) = false := beq_false_of_ne h17
            simp only [hb15, hb17, Bool.false_eq_true, ↓reduceIte, h28]
            refine (scanProgFlagsFastLoop_eq p rem (i + 1) fl).trans ?_
            congr 1
            generalize hop : IrOpView.decodeSlot lo hi = op
            unfold IrOpView.decodeSlot at hop
            split at hop <;> subst hop
            all_goals try rfl
            · exact absurd ‹_› h15
            · exact absurd ‹_› h17
            · rename_i heq; rw [heq] at h28; exact absurd (by decide) h28
            · exfalso
              exact Classical.byContradiction fun _ => by
                have hnot28 : ¬ (28 ≤ (IrOpView.byte0 lo).toNat) := h28
                have hlt : (IrOpView.byte0 lo).toNat < 28 := by omega
                have hu8 : ∀ (x : UInt8) (k : Nat), x.toNat = k → k < 256 → x = k.toUInt8 := by
                  intro x k hxk hkl
                  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  change x.toNat = k % 256; rw [hxk, Nat.mod_eq_of_lt hkl]
                match hk : (IrOpView.byte0 lo).toNat, hlt with
                | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
                | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _
                | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ =>
                  have hx := hu8 _ _ hk (by omega)
                  contradiction
                | _ + 28, h => omega
    · simp only [hsz, ↓reduceIte]
      have h0_15 : ((0 : UInt8) == 15) = false := rfl
      have h0_17 : ((0 : UInt8) == 17) = false := rfl
      have h0_28 : ¬ ((0 : UInt8) ≥ 28) := by decide
      simp only [h0_15, h0_17, h0_28, Bool.false_eq_true, ↓reduceIte]
      exact scanProgFlagsFastLoop_eq p rem (i + 1) fl

@[csimp] theorem scanProgFlags_eq_fast : @Trjitt.Ir.scanProgFlags = @scanProgFlagsFast := by
  funext p
  exact (scanProgFlagsFastLoop_eq p p.numSlots 0 {}).symm

#trjitt_verify_axioms scanProgFlags_eq_fast

def decoded (p : PackedIrProg) (pc : Nat) :=
  decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls

def agrees (p : PackedIrProg) (pc : Nat) : Bool :=
  if p.getSlot pc == .empty then true
  else match decoded p pc with
    | .ok i => decide (p.getSlot pc = IrOpView.ofInsn i)
    | .error _ => false

/-- A constant, or a direct call a v3 verifier lets through, can point into
    the continuation word of an LDDW. Such targets are invalid. Making them
    leaders would split the wide instruction and debit its continuation on
    normal fallthrough. -/
@[inline] def markCandidate (p : PackedIrProg) (bs : BitSet) (tgt : Nat) : BitSet :=
  if tgt < p.numSlots && !Backend.Reach.emptySlotFast p tgt then bs.set tgt else bs

theorem markCandidate_cases {p : PackedIrProg} {bs : BitSet} {t i : Nat} (h : (markCandidate p bs t).test i = true) :
    bs.test i = true ∨ (i = t ∧ t < p.numSlots ∧ (p.getSlot t == .empty) = false) := by
  unfold markCandidate at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    by_cases e : i = t
    · exact .inr ⟨e, of_decide_eq_true h1, by rw [← Backend.Reach.emptySlotFast_eq]; simpa using h2⟩
    · rw [BitSet.test_set_ne bs t i (Ne.symm e)] at h; exact .inl h
  · exact .inl h

theorem markCandidate_size (p : PackedIrProg) (bs : BitSet) (t : Nat) : (markCandidate p bs t).bytes.size = bs.bytes.size := by
  unfold markCandidate; split
  · exact BitSet.size_set _ _
  · rfl

/-- Check the packed source before changing any landing policy. Keep native
    rejoin points at continuations, loop headers and long jumps. A call ends its
    block like a jump does, so that one charge pays for the call and what leads to it. -/
def scan (p : PackedIrProg) : Nat → Nat → BitSet → Option BitSet
  | 0, _, bs => some bs
  | n+1, pc, bs =>
    if agrees p pc then
      let next := match p.getSlot pc with
        | .callImm dst => (markCandidate p bs dst.toNat).set (pc+1)
        | .callReg _ | .callSyscall _ | .exit => bs.set (pc+1)
        | .lddw _ imm =>
          let tv := p.cfg.textVaddr
          if imm ≥ tv && ((imm - tv) &&& 7) == 0 then
            let tgt := ((imm - tv) / 8).toNat
            markCandidate p bs tgt
          else bs
        | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
        | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
          if off.toInt ≤ 0 then bs.set (jumpTargetPc pc off) else bs
        | _ => bs
      scan p n (pc+1) next
    else none

/-! ### Zero-Allocation Unboxed Raw-Word `DirectEntries.scan` `@[csimp]` Accelerator -/

section FastScan

@[inline] private def deRawOpc (w : UInt64) : UInt8 := w.toUInt8
@[inline] private def deRawDst (w : UInt64) : UInt8 := ((w >>> 8).toUInt8) &&& 0x0F
@[inline] private def deRawSrc (w : UInt64) : UInt8 := (((w >>> 8).toUInt8) >>> 4) &&& 0x0F
@[inline] private def deRawOff (w : UInt64) : Int16 := Int16.ofUInt16 (w >>> 16).toUInt16
@[inline] private def deRawImm (w : UInt64) : UInt32 := (w >>> 32).toUInt32

private theorem de_readRawWord_eq_baReadU64LE (text : ByteArray) (pc : Nat) :
    readRawWord text pc =
      if pc * 8 + 8 ≤ text.size then
        let w := FastByteSlab.baReadU64LE text (pc * 8)
        some { opc := deRawOpc w, dst := deRawDst w, src := deRawSrc w,
               off := deRawOff w, imm := deRawImm w }
      else none := by
  unfold readRawWord
  by_cases hsz : pc * 8 + 8 ≤ text.size
  · simp only [hsz, ↓reduceIte]
    have h4 : pc * 8 + 4 ≤ text.size := by omega
    have h4hi : pc * 8 + 4 + 4 ≤ text.size := by omega
    let lo32 := FastByteSlab.baReadU32LE text (pc * 8)
    let hi32 := FastByteSlab.baReadU32LE text (pc * 8 + 4)
    have hw : FastByteSlab.baReadU64LE text (pc * 8) = IrOpView.packHi lo32 hi32 := by
      unfold FastByteSlab.baReadU64LE IrOpView.packHi
      simp [hsz, lo32, hi32]
    have himm : deRawImm (FastByteSlab.baReadU64LE text (pc * 8)) = readU32LE text (pc * 8 + 4) := by
      change IrOpView.word1 (FastByteSlab.baReadU64LE text (pc * 8)) = _
      rw [hw, IrOpView.word1_packHi]
      unfold hi32 FastByteSlab.baReadU32LE readU32LE
      simp [h4hi]
    have hlo0 : (FastByteSlab.baReadU64LE text (pc * 8)).toUInt32 = lo32 := by
      change IrOpView.word0 (FastByteSlab.baReadU64LE text (pc * 8)) = lo32
      rw [hw, IrOpView.word0_packHi]
    have hloDef : lo32 =
        (text.get! (pc * 8)).toUInt32 |||
        ((text.get! (pc * 8 + 1)).toUInt32 <<< 8) |||
        ((text.get! (pc * 8 + 2)).toUInt32 <<< 16) |||
        ((text.get! (pc * 8 + 3)).toUInt32 <<< 24) := by
      unfold lo32 FastByteSlab.baReadU32LE; simp [h4]
    have h255_32 : ∀ k : Nat, k < 8 → (255#32 : BitVec 32).getLsbD k = true := fun k hk => by
      have : ∀ x : Fin 8, (255#32 : BitVec 32).getLsbD x.val = true := by decide
      exact this ⟨k, hk⟩
    have hu8_32 : ∀ (b : UInt8) (i : Nat), b.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
      intro b i
      have hc : b.toUInt32.toBitVec = b.toBitVec.setWidth 32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
        change b.toUInt32.toNat = b.toNat % 2 ^ 32
        rw [UInt8.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))).symm
      rw [hc, BitVec.getLsbD_setWidth]
      by_cases hi8 : i < 8
      · simp [hi8, show i < 32 by omega]
      · simp [hi8, BitVec.getLsbD_of_ge b.toBitVec i (by omega)]
    have hshl32 : ∀ (x s : UInt32) (hs : s.toNat < 32) (i : Nat) (hi : i < 32),
        (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
      intro x s hs i hi
      have hsn : (s.toBitVec % 32#32).toNat = s.toNat := by
        rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
      rw [UInt32.toBitVec_shiftLeft]
      change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD i = _
      rw [hsn, BitVec.getLsbD_shiftLeft]
      by_cases hlt : i < s.toNat
      · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
      · simp [hi, hlt, show s.toNat ≤ i by omega]
    have hloBit : ∀ (i : Nat) (hi : i < 32),
        lo32.toBitVec.getLsbD i =
          if i < 8 then (text.get! (pc * 8)).toBitVec.getLsbD i
          else if i < 16 then (text.get! (pc * 8 + 1)).toBitVec.getLsbD (i - 8)
          else if i < 24 then (text.get! (pc * 8 + 2)).toBitVec.getLsbD (i - 16)
          else (text.get! (pc * 8 + 3)).toBitVec.getLsbD (i - 24) := by
      intro i hi
      rw [hloDef]
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
      rw [hshl32 _ 8 (by decide) i hi, hshl32 _ 16 (by decide) i hi, hshl32 _ 24 (by decide) i hi,
          hu8_32, hu8_32, hu8_32, hu8_32]
      have h8 : (8 : UInt32).toNat = 8 := rfl
      have h16 : (16 : UInt32).toNat = 16 := rfl
      have h24 : (24 : UInt32).toNat = 24 := rfl
      simp only [h8, h16, h24]
      by_cases c1 : i < 8
      · simp [c1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
      · by_cases c2 : i < 16
        · simp [c1, c2, show 8 ≤ i by omega, show i - 8 < 8 by omega,
                show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
        · by_cases c3 : i < 24
          · simp [c1, c2, c3, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega,
                  show i - 16 < 8 by omega, show ¬ (24 ≤ i) by omega]
          · simp [c1, c2, c3, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                  show 24 ≤ i by omega, show i - 24 < 8 by omega]
    have hwLowBit : ∀ (i : Nat) (hi : i < 32),
        (FastByteSlab.baReadU64LE text (pc * 8)).toBitVec.getLsbD i = lo32.toBitVec.getLsbD i := by
      intro i hi
      have hc : (FastByteSlab.baReadU64LE text (pc * 8)).toUInt32.toBitVec =
          (FastByteSlab.baReadU64LE text (pc * 8)).toBitVec.setWidth 32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt32 _
      have h1 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hlo0
      rw [hc, BitVec.getLsbD_setWidth] at h1
      simpa [hi] using h1
    have hopc : deRawOpc (FastByteSlab.baReadU64LE text (pc * 8)) = text.get! (pc * 8) := by
      unfold deRawOpc
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hc : (FastByteSlab.baReadU64LE text (pc * 8)).toUInt8.toBitVec =
          (FastByteSlab.baReadU64LE text (pc * 8)).toBitVec.setWidth 8 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt8 _
      rw [hc, BitVec.getLsbD_setWidth]
      simp only [hi, decide_true, Bool.true_and, hwLowBit i (by omega), hloBit i (by omega), ↓reduceIte]
    have hregs : ((FastByteSlab.baReadU64LE text (pc * 8)) >>> 8).toUInt8 = text.get! (pc * 8 + 1) := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hc : (((FastByteSlab.baReadU64LE text (pc * 8)) >>> 8).toUInt8).toBitVec =
          ((FastByteSlab.baReadU64LE text (pc * 8)) >>> 8).toBitVec.setWidth 8 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt8 _
      have hm8 : ((8 : UInt64).toBitVec % 64#64).toNat = 8 := by decide
      rw [hc, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight]
      change (decide (i < 8) && ((FastByteSlab.baReadU64LE text (pc * 8)).toBitVec >>> ((8 : UInt64).toBitVec % 64#64).toNat).getLsbD i) = _
      rw [hm8, BitVec.getLsbD_ushiftRight, hwLowBit (8 + i) (by omega), hloBit (8 + i) (by omega)]
      simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
    have hoff : ((FastByteSlab.baReadU64LE text (pc * 8)) >>> 16).toUInt16 = readU16LE text (pc * 8 + 2) := by
      unfold readU16LE
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hc : (((FastByteSlab.baReadU64LE text (pc * 8)) >>> 16).toUInt16).toBitVec =
          ((FastByteSlab.baReadU64LE text (pc * 8)) >>> 16).toBitVec.setWidth 16 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt16 _
      have hm16 : ((16 : UInt64).toBitVec % 64#64).toNat = 16 := by decide
      have hu8_16 : ∀ (b : UInt8) (k : Nat), b.toUInt16.toBitVec.getLsbD k = (decide (k < 8) && b.toBitVec.getLsbD k) := by
        intro b k
        have hc16 : b.toUInt16.toBitVec = b.toBitVec.setWidth 16 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
          change b.toUInt16.toNat = b.toNat % 2 ^ 16
          rw [UInt8.toNat_toUInt16]; exact (Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))).symm
        rw [hc16, BitVec.getLsbD_setWidth]
        by_cases hk8 : k < 8
        · simp [hk8, show k < 16 by omega]
        · simp [hk8, BitVec.getLsbD_of_ge b.toBitVec k (by omega)]
      have hshl16 : ∀ (x : UInt16), (x <<< 8).toBitVec.getLsbD i = (decide (8 ≤ i) && x.toBitVec.getLsbD (i - 8)) := by
        intro x
        have hm8_16 : ((8 : UInt16).toBitVec % 16#16).toNat = 8 := by decide
        rw [UInt16.toBitVec_shiftLeft]
        change (x.toBitVec <<< ((8 : UInt16).toBitVec % 16#16).toNat).getLsbD i = _
        rw [hm8_16, BitVec.getLsbD_shiftLeft]
        by_cases hlt : i < 8
        · simp [hi, hlt, show ¬ (8 ≤ i) by omega]
        · simp [hi, hlt, show 8 ≤ i by omega]
      rw [hc, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight]
      change (decide (i < 16) && ((FastByteSlab.baReadU64LE text (pc * 8)).toBitVec >>> ((16 : UInt64).toBitVec % 64#64).toNat).getLsbD i) = _
      rw [hm16, BitVec.getLsbD_ushiftRight, hwLowBit (16 + i) (by omega), hloBit (16 + i) (by omega),
          UInt16.toBitVec_or, BitVec.getLsbD_or, hshl16, hu8_16, hu8_16]
      by_cases hi8 : i < 8
      · simp [hi, hi8, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega,
              show 16 + i < 24 by omega, show ¬ (8 ≤ i) by omega]
      · simp [hi, hi8, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega,
              show ¬ (16 + i < 24) by omega, show 8 ≤ i by omega, show i - 8 < 8 by omega,
              show 16 + i - 24 = i - 8 by omega, show pc * 8 + 2 + 1 = pc * 8 + 3 by omega]
    unfold deRawDst deRawSrc deRawOff
    rw [hopc, hregs, hoff, himm]
  · simp [hsz]

@[inline] private def eqSlotOp (lo hi : UInt64) (expected : IrOpView) : Bool :=
  match expected with
  | .alu64Imm op dst imm    => IrOpView.byte0 lo == 1 && aluOpOfU8 (IrOpView.byte1 lo) == op && IrOpView.byte2 lo == dst && Int32.ofUInt32 (IrOpView.word0 hi) == imm
  | .alu64Reg op dst src    => IrOpView.byte0 lo == 2 && aluOpOfU8 (IrOpView.byte1 lo) == op && IrOpView.byte2 lo == dst && IrOpView.byte3 lo == src
  | .alu32Imm op dst imm    => IrOpView.byte0 lo == 3 && aluOpOfU8 (IrOpView.byte1 lo) == op && IrOpView.byte2 lo == dst && Int32.ofUInt32 (IrOpView.word0 hi) == imm
  | .alu32Reg op dst src    => IrOpView.byte0 lo == 4 && aluOpOfU8 (IrOpView.byte1 lo) == op && IrOpView.byte2 lo == dst && IrOpView.byte3 lo == src
  | .endian kind dst        => IrOpView.byte0 lo == 5 && endianOfU8 (IrOpView.byte1 lo) == kind && IrOpView.byte2 lo == dst
  | .lddw dst imm64         => IrOpView.byte0 lo == 6 && IrOpView.byte2 lo == dst && hi == imm64
  | .ldx w dst src off      => IrOpView.byte0 lo == 7 && memWidthOfU8 (IrOpView.byte1 lo) == w && IrOpView.byte2 lo == dst && IrOpView.byte3 lo == src && Int16.ofUInt16 (IrOpView.half2 lo) == off
  | .stx w dst src off      => IrOpView.byte0 lo == 8 && memWidthOfU8 (IrOpView.byte1 lo) == w && IrOpView.byte2 lo == dst && IrOpView.byte3 lo == src && Int16.ofUInt16 (IrOpView.half2 lo) == off
  | .stImm w dst off imm    => IrOpView.byte0 lo == 9 && memWidthOfU8 (IrOpView.byte1 lo) == w && IrOpView.byte2 lo == dst && Int16.ofUInt16 (IrOpView.half2 lo) == off && Int32.ofUInt32 (IrOpView.word0 hi) == imm
  | .ja off                 => IrOpView.byte0 lo == 10 && Int16.ofUInt16 (IrOpView.half2 lo) == off
  | .jcc64Imm c dst off imm => IrOpView.byte0 lo == 11 && jmpCondOfU8 (IrOpView.byte1 lo) == c && IrOpView.byte2 lo == dst && Int16.ofUInt16 (IrOpView.half2 lo) == off && Int32.ofUInt32 (IrOpView.word0 hi) == imm
  | .jcc64Reg c dst src off => IrOpView.byte0 lo == 12 && jmpCondOfU8 (IrOpView.byte1 lo) == c && IrOpView.byte2 lo == dst && IrOpView.byte3 lo == src && Int16.ofUInt16 (IrOpView.half2 lo) == off
  | .jcc32Imm c dst off imm => IrOpView.byte0 lo == 13 && jmpCondOfU8 (IrOpView.byte1 lo) == c && IrOpView.byte2 lo == dst && Int16.ofUInt16 (IrOpView.half2 lo) == off && Int32.ofUInt32 (IrOpView.word0 hi) == imm
  | .jcc32Reg c dst src off => IrOpView.byte0 lo == 14 && jmpCondOfU8 (IrOpView.byte1 lo) == c && IrOpView.byte2 lo == dst && IrOpView.byte3 lo == src && Int16.ofUInt16 (IrOpView.half2 lo) == off
  | .callImm tgt            => IrOpView.byte0 lo == 15 && IrOpView.word0 hi == tgt
  | .callSyscall hash       => IrOpView.byte0 lo == 16 && IrOpView.word0 hi == hash
  | .callReg r              => IrOpView.byte0 lo == 17 && IrOpView.byte2 lo == r
  | .exit                   => IrOpView.byte0 lo == 18
  | _                       => false

private theorem eqSlotOp_ofInsn (lo hi : UInt64) (i : Insn) :
    eqSlotOp lo hi (IrOpView.ofInsn i) = decide (IrOpView.decodeSlot lo hi = IrOpView.ofInsn i) := by
  have hAlu : ∀ a b : AluOp, (a == b) = decide (a = b) := fun a b => by cases a <;> cases b <;> rfl
  have hMem : ∀ a b : MemWidth, (a == b) = decide (a = b) := fun a b => by cases a <;> cases b <;> rfl
  have hEnd : ∀ a b : EndianKind, (a == b) = decide (a = b) := fun a b => by cases a <;> cases b <;> rfl
  have hJmp : ∀ a b : JmpCond, (a == b) = decide (a = b) := fun a b => by cases a <;> cases b <;> rfl
  have hI16 : ∀ a b : Int16, (a == b) = decide (a = b) := fun a b => by
    by_cases h : a = b <;> simp [h]
  have hI32 : ∀ a b : Int32, (a == b) = decide (a = b) := fun a b => by
    by_cases h : a = b <;> simp [h]
  have proveTag : ∀ (t : UInt8) (rhs : IrOpView) (cond : Bool),
      (IrOpView.byte0 lo = t → (cond = true ↔ IrOpView.decodeSlot lo hi = rhs)) →
      (IrOpView.byte0 lo ≠ t → IrOpView.decodeSlot lo hi ≠ rhs) →
      (IrOpView.byte0 lo == t && cond) = decide (IrOpView.decodeSlot lo hi = rhs) := by
    intro t rhs cond hhit hmiss
    by_cases ht : IrOpView.byte0 lo = t
    · have hb : (IrOpView.byte0 lo == t) = true := beq_iff_eq.mpr ht
      rw [hb, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact hhit ht
    · have hb : (IrOpView.byte0 lo == t) = false := beq_false_of_ne ht
      rw [hb, Bool.false_and]
      exact (decide_eq_false (hmiss ht)).symm
  cases i <;> dsimp only [IrOpView.ofInsn, eqSlotOp]
  · simp only [Bool.and_assoc]
    apply proveTag 1
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hAlu, hI32, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 2
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hAlu, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 3
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hAlu, hI32, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 4
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hAlu, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 5
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hEnd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 6
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [Bool.and_eq_true, beq_iff_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 7
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hMem, hI16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 8
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hMem, hI16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 9
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hMem, hI16, hI32, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · apply proveTag 10
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hI16, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 11
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hJmp, hI16, hI32, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 12
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hJmp, hI16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 13
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hJmp, hI16, hI32, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · simp only [Bool.and_assoc]
    apply proveTag 14
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [hJmp, hI16, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · apply proveTag 15
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [beq_iff_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · apply proveTag 16
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [beq_iff_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · apply proveTag 17
    · intro h; unfold IrOpView.decodeSlot; rw [h]; simp [beq_iff_eq]
    · intro h; unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)
  · by_cases h : IrOpView.byte0 lo = 18
    · unfold IrOpView.decodeSlot; rw [h]; simp [h]
    · have hb : (IrOpView.byte0 lo == 18) = false := beq_false_of_ne h
      rw [hb]; symm; apply decide_eq_false
      unfold IrOpView.decodeSlot; split <;> first | exact absurd ‹_› h | (intro hc; cases hc)

/-- Zero-allocation unboxed single-`UInt64` raw-word agreement check (`0` `RawWord`, `0` `Insn`, `0` `IrOpView`). -/
private def agreesRawFast (ver : Version) (text : ByteArray) (pc : Nat) (permissiveV3Call : Bool)
    (lo hi : UInt64) : Bool :=
  if pc * 8 + 8 ≤ text.size then
    let rawW := FastByteSlab.baReadU64LE text (pc * 8)
    let opc  := deRawOpc rawW
    let dst  := deRawDst rawW
    let src  := deRawSrc rawW
    let off  := deRawOff rawW
    let imm  := deRawImm rawW
    let immS : Int32 := Int32.ofUInt32 imm
    let numInsns := text.size / 8
    match opc with
    | 0x18 =>
      if ver.disableLddw then false
      else if (pc + 1) * 8 + 8 ≤ text.size then
        let rawW2 := FastByteSlab.baReadU64LE text ((pc + 1) * 8)
        if deRawOpc rawW2 != 0x00 then false
        else
          let full : UInt64 := imm.toUInt64 ||| ((deRawImm rawW2).toUInt64 <<< 32)
          eqSlotOp lo hi (.lddw dst full)
      else false
    | 0x71 => if ver.moveMemClasses then false else eqSlotOp lo hi (.ldx .b1 dst src off)
    | 0x69 => if ver.moveMemClasses then false else eqSlotOp lo hi (.ldx .b2 dst src off)
    | 0x61 => if ver.moveMemClasses then false else eqSlotOp lo hi (.ldx .b4 dst src off)
    | 0x79 => if ver.moveMemClasses then false else eqSlotOp lo hi (.ldx .b8 dst src off)
    | 0x73 => if ver.moveMemClasses then false else eqSlotOp lo hi (.stx .b1 dst src off)
    | 0x6b => if ver.moveMemClasses then false else eqSlotOp lo hi (.stx .b2 dst src off)
    | 0x63 => if ver.moveMemClasses then false else eqSlotOp lo hi (.stx .b4 dst src off)
    | 0x7b => if ver.moveMemClasses then false else eqSlotOp lo hi (.stx .b8 dst src off)
    | 0x72 => if ver.moveMemClasses then false else eqSlotOp lo hi (.stImm .b1 dst off immS)
    | 0x6a => if ver.moveMemClasses then false else eqSlotOp lo hi (.stImm .b2 dst off immS)
    | 0x62 => if ver.moveMemClasses then false else eqSlotOp lo hi (.stImm .b4 dst off immS)
    | 0x7a => if ver.moveMemClasses then false else eqSlotOp lo hi (.stImm .b8 dst off immS)
    | 0x04 => eqSlotOp lo hi (.alu32Imm .add dst immS)
    | 0x14 => eqSlotOp lo hi (.alu32Imm .sub dst immS)
    | 0x24 => if ver.enablePqr then false else eqSlotOp lo hi (.alu32Imm .mul dst immS)
    | 0x34 => if ver.enablePqr then false else eqSlotOp lo hi (.alu32Imm .div dst immS)
    | 0x44 => eqSlotOp lo hi (.alu32Imm .or dst immS)
    | 0x54 => eqSlotOp lo hi (.alu32Imm .and dst immS)
    | 0x64 => eqSlotOp lo hi (.alu32Imm .lsh dst immS)
    | 0x74 => eqSlotOp lo hi (.alu32Imm .rsh dst immS)
    | 0x84 => if ver.disableNeg then false else eqSlotOp lo hi (.alu32Imm .neg dst 0)
    | 0x94 => if ver.enablePqr then false else eqSlotOp lo hi (.alu32Imm .mod dst immS)
    | 0xa4 => eqSlotOp lo hi (.alu32Imm .xor dst immS)
    | 0xb4 => eqSlotOp lo hi (.alu32Imm .mov dst immS)
    | 0xc4 => eqSlotOp lo hi (.alu32Imm .arsh dst immS)
    | 0x0c => eqSlotOp lo hi (.alu32Reg .add dst src)
    | 0x1c => eqSlotOp lo hi (.alu32Reg .sub dst src)
    | 0x2c => if ver.moveMemClasses then eqSlotOp lo hi (.ldx .b1 dst src off) else eqSlotOp lo hi (.alu32Reg .mul dst src)
    | 0x3c => if ver.moveMemClasses then eqSlotOp lo hi (.ldx .b2 dst src off) else eqSlotOp lo hi (.alu32Reg .div dst src)
    | 0x4c => eqSlotOp lo hi (.alu32Reg .or dst src)
    | 0x5c => eqSlotOp lo hi (.alu32Reg .and dst src)
    | 0x6c => eqSlotOp lo hi (.alu32Reg .lsh dst src)
    | 0x7c => eqSlotOp lo hi (.alu32Reg .rsh dst src)
    | 0x8c => if ver.moveMemClasses then eqSlotOp lo hi (.ldx .b4 dst src off) else false
    | 0x9c => if ver.moveMemClasses then eqSlotOp lo hi (.ldx .b8 dst src off) else eqSlotOp lo hi (.alu32Reg .mod dst src)
    | 0xac => eqSlotOp lo hi (.alu32Reg .xor dst src)
    | 0xbc => eqSlotOp lo hi (.alu32Reg .mov dst src)
    | 0xcc => eqSlotOp lo hi (.alu32Reg .arsh dst src)
    | 0x07 => eqSlotOp lo hi (.alu64Imm .add dst immS)
    | 0x17 => eqSlotOp lo hi (.alu64Imm .sub dst immS)
    | 0x27 => if ver.moveMemClasses then eqSlotOp lo hi (.stImm .b1 dst off immS) else eqSlotOp lo hi (.alu64Imm .mul dst immS)
    | 0x37 => if ver.moveMemClasses then eqSlotOp lo hi (.stImm .b2 dst off immS) else eqSlotOp lo hi (.alu64Imm .div dst immS)
    | 0x47 => eqSlotOp lo hi (.alu64Imm .or dst immS)
    | 0x57 => eqSlotOp lo hi (.alu64Imm .and dst immS)
    | 0x67 => eqSlotOp lo hi (.alu64Imm .lsh dst immS)
    | 0x77 => eqSlotOp lo hi (.alu64Imm .rsh dst immS)
    | 0x87 => if ver.moveMemClasses then eqSlotOp lo hi (.stImm .b4 dst off immS) else eqSlotOp lo hi (.alu64Imm .neg dst 0)
    | 0x97 => if ver.moveMemClasses then eqSlotOp lo hi (.stImm .b8 dst off immS) else eqSlotOp lo hi (.alu64Imm .mod dst immS)
    | 0xa7 => eqSlotOp lo hi (.alu64Imm .xor dst immS)
    | 0xb7 => eqSlotOp lo hi (.alu64Imm .mov dst immS)
    | 0xc7 => eqSlotOp lo hi (.alu64Imm .arsh dst immS)
    | 0xf7 => if ver.disableLddw then eqSlotOp lo hi (.alu64Imm .hor64 dst immS) else false
    | 0x0f => eqSlotOp lo hi (.alu64Reg .add dst src)
    | 0x1f => eqSlotOp lo hi (.alu64Reg .sub dst src)
    | 0x2f => if ver.moveMemClasses then eqSlotOp lo hi (.stx .b1 dst src off) else eqSlotOp lo hi (.alu64Reg .mul dst src)
    | 0x3f => if ver.moveMemClasses then eqSlotOp lo hi (.stx .b2 dst src off) else eqSlotOp lo hi (.alu64Reg .div dst src)
    | 0x4f => eqSlotOp lo hi (.alu64Reg .or dst src)
    | 0x5f => eqSlotOp lo hi (.alu64Reg .and dst src)
    | 0x6f => eqSlotOp lo hi (.alu64Reg .lsh dst src)
    | 0x7f => eqSlotOp lo hi (.alu64Reg .rsh dst src)
    | 0x8f => if ver.moveMemClasses then eqSlotOp lo hi (.stx .b4 dst src off) else false
    | 0x9f => if ver.moveMemClasses then eqSlotOp lo hi (.stx .b8 dst src off) else eqSlotOp lo hi (.alu64Reg .mod dst src)
    | 0xaf => eqSlotOp lo hi (.alu64Reg .xor dst src)
    | 0xbf => eqSlotOp lo hi (.alu64Reg .mov dst src)
    | 0xcf => eqSlotOp lo hi (.alu64Reg .arsh dst src)
    | 0x16 => if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .eq dst off immS) else false
    | 0x1e => if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .eq dst src off) else false
    | 0x26 => if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .gt dst off immS) else false
    | 0x2e => if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .gt dst src off) else false
    | 0x36 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Imm .uhmul dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .ge dst off immS) else false
    | 0x3e =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Reg .uhmul dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .ge dst src off) else false
    | 0x46 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu32Imm .div dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .set dst off immS) else false
    | 0x4e =>
      if ver.enablePqr then eqSlotOp lo hi (.alu32Reg .div dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .set dst src off) else false
    | 0x56 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Imm .div dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .ne dst off immS) else false
    | 0x5e =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Reg .div dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .ne dst src off) else false
    | 0x66 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu32Imm .mod dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .sgt dst off immS) else false
    | 0x6e =>
      if ver.enablePqr then eqSlotOp lo hi (.alu32Reg .mod dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .sgt dst src off) else false
    | 0x76 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Imm .mod dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .sge dst off immS) else false
    | 0x7e =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Reg .mod dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .sge dst src off) else false
    | 0x86 => if ver.enablePqr then eqSlotOp lo hi (.alu32Imm .mul dst immS) else false
    | 0x8e => if ver.enablePqr then eqSlotOp lo hi (.alu32Reg .mul dst src) else false
    | 0x96 => if ver.enablePqr then eqSlotOp lo hi (.alu64Imm .mul dst immS) else false
    | 0x9e => if ver.enablePqr then eqSlotOp lo hi (.alu64Reg .mul dst src) else false
    | 0xa6 => if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .lt dst off immS) else false
    | 0xae => if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .lt dst src off) else false
    | 0xb6 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Imm .shmul dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .le dst off immS) else false
    | 0xbe =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Reg .shmul dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .le dst src off) else false
    | 0xc6 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu32Imm .sdiv dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .slt dst off immS) else false
    | 0xce =>
      if ver.enablePqr then eqSlotOp lo hi (.alu32Reg .sdiv dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .slt dst src off) else false
    | 0xd6 =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Imm .sdiv dst immS)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Imm .sle dst off immS) else false
    | 0xde =>
      if ver.enablePqr then eqSlotOp lo hi (.alu64Reg .sdiv dst src)
      else if ver.enableJmp32 then eqSlotOp lo hi (.jcc32Reg .sle dst src off) else false
    | 0xe6 => if ver.enablePqr then eqSlotOp lo hi (.alu32Imm .smod dst immS) else false
    | 0xee => if ver.enablePqr then eqSlotOp lo hi (.alu32Reg .smod dst src) else false
    | 0xf6 => if ver.enablePqr then eqSlotOp lo hi (.alu64Imm .smod dst immS) else false
    | 0xfe => if ver.enablePqr then eqSlotOp lo hi (.alu64Reg .smod dst src) else false
    | 0xd4 =>
      if ver.disableLe then false
      else match imm with
        | 16 => eqSlotOp lo hi (.endian .le16 dst)
        | 32 => eqSlotOp lo hi (.endian .le32 dst)
        | 64 => eqSlotOp lo hi (.endian .le64 dst)
        | _  => false
    | 0xdc =>
      match imm with
      | 16 => eqSlotOp lo hi (.endian .be16 dst)
      | 32 => eqSlotOp lo hi (.endian .be32 dst)
      | 64 => eqSlotOp lo hi (.endian .be64 dst)
      | _  => false
    | 0x05 => eqSlotOp lo hi (.ja off)
    | 0x15 => eqSlotOp lo hi (.jcc64Imm .eq dst off immS)
    | 0x25 => eqSlotOp lo hi (.jcc64Imm .gt dst off immS)
    | 0x35 => eqSlotOp lo hi (.jcc64Imm .ge dst off immS)
    | 0x45 => eqSlotOp lo hi (.jcc64Imm .set dst off immS)
    | 0x55 => eqSlotOp lo hi (.jcc64Imm .ne dst off immS)
    | 0x65 => eqSlotOp lo hi (.jcc64Imm .sgt dst off immS)
    | 0x75 => eqSlotOp lo hi (.jcc64Imm .sge dst off immS)
    | 0xa5 => eqSlotOp lo hi (.jcc64Imm .lt dst off immS)
    | 0xb5 => eqSlotOp lo hi (.jcc64Imm .le dst off immS)
    | 0xc5 => eqSlotOp lo hi (.jcc64Imm .slt dst off immS)
    | 0xd5 => eqSlotOp lo hi (.jcc64Imm .sle dst off immS)
    | 0x1d => eqSlotOp lo hi (.jcc64Reg .eq dst src off)
    | 0x2d => eqSlotOp lo hi (.jcc64Reg .gt dst src off)
    | 0x3d => eqSlotOp lo hi (.jcc64Reg .ge dst src off)
    | 0x4d => eqSlotOp lo hi (.jcc64Reg .set dst src off)
    | 0x5d => eqSlotOp lo hi (.jcc64Reg .ne dst src off)
    | 0x6d => eqSlotOp lo hi (.jcc64Reg .sgt dst src off)
    | 0x7d => eqSlotOp lo hi (.jcc64Reg .sge dst src off)
    | 0xad => eqSlotOp lo hi (.jcc64Reg .lt dst src off)
    | 0xbd => eqSlotOp lo hi (.jcc64Reg .le dst src off)
    | 0xcd => eqSlotOp lo hi (.jcc64Reg .slt dst src off)
    | 0xdd => eqSlotOp lo hi (.jcc64Reg .sle dst src off)
    | 0x85 =>
      if ver.staticSyscalls then
        if src == 1 then
          let tgt : Int := (pc : Int) + 1 + immS.toInt
          if tgt < 0 || tgt ≥ numInsns then
            if permissiveV3Call then eqSlotOp lo hi (.callImm numInsns.toUInt32) else false
          else eqSlotOp lo hi (.callImm tgt.toNat.toUInt32)
        else if src == 0 then eqSlotOp lo hi (.callSyscall imm)
        else if permissiveV3Call then eqSlotOp lo hi (.callImm numInsns.toUInt32)
        else false
      else
        if src == 1 then
          let tgt : Int := (pc : Int) + 1 + immS.toInt
          if tgt < 0 || tgt ≥ numInsns then false
          else eqSlotOp lo hi (.callImm tgt.toNat.toUInt32)
        else eqSlotOp lo hi (.callSyscall imm)
    | 0x8d =>
      let r : Reg :=
        if ver.callxUsesDst then dst
        else if ver.callxUsesSrc then src
        else if imm < 16 then imm.toUInt8 else 0xFF
      eqSlotOp lo hi (.callReg r)
    | 0x95 => eqSlotOp lo hi .exit
    | _ => false
  else false

private theorem matchEndianImm_eq (imm : UInt32) (chk : IrOpView → Bool) (decOp : IrOpView)
    (hEq : ∀ i : Insn, chk (IrOpView.ofInsn i) = decide (decOp = IrOpView.ofInsn i))
    (k16 k32 k64 : EndianKind) (dst : Reg) (err : VerifyError) :
    (match imm with
     | 16 => chk (.endian k16 dst)
     | 32 => chk (.endian k32 dst)
     | 64 => chk (.endian k64 dst)
     | _  => false) =
    (match (match imm with
            | 16 => Except.ok (Insn.endian k16 dst)
            | 32 => Except.ok (Insn.endian k32 dst)
            | 64 => Except.ok (Insn.endian k64 dst)
            | _  => Except.error err) with
     | .ok i => decide (decOp = IrOpView.ofInsn i)
     | .error _ => false) := by
  split
  · exact hEq (.endian k16 dst)
  · exact hEq (.endian k32 dst)
  · exact hEq (.endian k64 dst)
  · rfl

set_option maxHeartbeats 1600000 in
private theorem agreesRawFast_eq (ver : Version) (text : ByteArray) (pc : Nat) (perm : Bool)
    (lo hi : UInt64) :
    agreesRawFast ver text pc perm lo hi =
      match decodeAtWithMode ver text pc perm with
      | .ok i => decide (IrOpView.decodeSlot lo hi = IrOpView.ofInsn i)
      | .error _ => false := by
  have hEqSlot : ∀ i : Insn, eqSlotOp lo hi (IrOpView.ofInsn i) =
      decide (IrOpView.decodeSlot lo hi = IrOpView.ofInsn i) := eqSlotOp_ofInsn lo hi
  unfold agreesRawFast decodeAtWithMode
  generalize eqSlotOp lo hi = chk at hEqSlot ⊢
  generalize IrOpView.decodeSlot lo hi = decOp at hEqSlot ⊢
  rw [de_readRawWord_eq_baReadU64LE text pc]
  by_cases hsz : pc * 8 + 8 ≤ text.size
  · simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    generalize FastByteSlab.baReadU64LE text (pc * 8) = rawW
    generalize deRawOpc rawW = opc
    split
    · -- 0x18 LDDW
      by_cases hd : ver.disableLddw = true
      · simp [hd]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        rw [de_readRawWord_eq_baReadU64LE text (pc + 1)]
        by_cases hsz2 : (pc + 1) * 8 + 8 ≤ text.size
        · simp only [hsz2, ↓reduceIte]
          by_cases hop2 : (deRawOpc (FastByteSlab.baReadU64LE text ((pc + 1) * 8)) != 0x00) = true
          · simp [hop2]
          · simp only [hop2, Bool.false_eq_true, ↓reduceIte]
            exact hEqSlot (.lddw (deRawDst rawW) _)
        · simp [hsz2]
    all_goals
      first
      | rfl
      | (symm; exact (hEqSlot _).symm)
      | exact matchEndianImm_eq _ chk decOp hEqSlot _ _ _ _ _
      | (change false = _; symm; split
         · rename_i i hok
           split at hok <;> first | contradiction | cases hok
         · rfl)
      | (cases ver <;>
         simp only [Version.moveMemClasses, Version.enablePqr, Version.enableJmp32,
                    Version.disableNeg, Version.disableLddw, Version.disableLe,
                    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
                    throw, throwThe, MonadExceptOf.throw] <;>
         first
         | rfl
         | (symm; exact (hEqSlot _).symm)
         | exact matchEndianImm_eq _ chk decOp hEqSlot _ _ _ _ _)
      | (cases ver <;> cases perm <;>
         by_cases hs1 : (deRawSrc rawW == 1) = true <;>
         by_cases hs0 : (deRawSrc rawW == 0) = true <;>
         by_cases hb : ((pc : Int) + 1 + (Int32.ofUInt32 (deRawImm rawW)).toInt < 0 ||
                        (pc : Int) + 1 + (Int32.ofUInt32 (deRawImm rawW)).toInt ≥ ↑(text.size / 8)) = true <;>
         simp only [Version.staticSyscalls, hs1, hs0, hb, ↓reduceIte, Bool.false_eq_true,
                    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] <;>
         first | rfl | (symm; exact (hEqSlot _).symm))
  · simp only [hsz, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- `agreesRawFast`, asked only where the slot's words are not at once those that the frontend writes for the instruction. -/
@[inline] private def agreesWords (p : PackedIrProg) (pc : Nat) (lo hi : UInt64) : Bool :=
  if FastFrontend.wordsAgree p.version p.rawText p.numSlots pc lo hi then true
  else agreesRawFast p.version p.rawText pc p.version.staticSyscalls lo hi

private theorem agreesWords_eq (p : PackedIrProg) (pc : Nat) (lo hi : UInt64) :
    agreesWords p pc lo hi = agreesRawFast p.version p.rawText pc p.version.staticSyscalls lo hi := by
  unfold agreesWords
  split
  · rename_i h
    obtain ⟨i, h1, h2⟩ := FastFrontend.wordsAgree_sound h p.version.staticSyscalls
    rw [agreesRawFast_eq, h1]
    exact (decide_eq_true h2).symm
  · rfl

private def scanFast (p : PackedIrProg) : Nat → Nat → BitSet → Option BitSet
  | 0, _, bs => some bs
  | n + 1, pc, bs =>
    let slotBase := 16 * pc
    if slotBase + 16 ≤ p.slots.size then
      let slotLo := FastByteSlab.baReadU64LE p.slots slotBase
      let tag := IrOpView.byte0 slotLo
      if tag == 0 then
        scanFast p n (pc + 1) bs
      else
        let slotHi := FastByteSlab.baReadU64LE p.slots (slotBase + 8)
        if agreesWords p pc slotLo slotHi then
          let next :=
            match tag with
            | 15 =>
              let dst := IrOpView.word0 slotHi
              (markCandidate p bs dst.toNat).set (pc + 1)
            | 16 | 17 =>
              bs.set (pc + 1)
            | 18 =>
              bs.set (pc + 1)
            | 6 =>
              let tv := p.cfg.textVaddr
              if slotHi ≥ tv && ((slotHi - tv) &&& 7) == 0 then
                let tgt := ((slotHi - tv) / 8).toNat
                markCandidate p bs tgt
              else bs
            | 10 | 11 | 12 | 13 | 14 =>
              let off := Int16.ofUInt16 (IrOpView.half2 slotLo)
              if off.toInt ≤ 0 then bs.set (jumpTargetPc pc off) else bs
            | _ => bs
          scanFast p n (pc + 1) next
        else none
    else
      scanFast p n (pc + 1) bs

@[csimp] private theorem scan_eq_fast : @scan = @scanFast := by
  funext p n pc bs
  induction n generalizing pc bs with
  | zero => rfl
  | succ n ih =>
    unfold scan scanFast agrees decoded
    have hslot : p.getSlot pc =
        if 16 * pc + 16 ≤ p.slots.size then
          IrOpView.decodeSlot (FastByteSlab.baReadU64LE p.slots (16 * pc))
                              (FastByteSlab.baReadU64LE p.slots (16 * pc + 8))
        else .empty := by
      unfold PackedIrProg.getSlot
      rw [PackedIrProg.getSlotRaw_eq_fast]
      unfold PackedIrProg.getSlotRawFast
      by_cases h : 16 * pc + 16 ≤ p.slots.size
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; rfl
    rw [hslot]
    by_cases hsz : 16 * pc + 16 ≤ p.slots.size
    · simp only [hsz, ↓reduceIte]
      generalize FastByteSlab.baReadU64LE p.slots (16 * pc) = lo
      generalize FastByteSlab.baReadU64LE p.slots (16 * pc + 8) = hi
      by_cases h0 : IrOpView.byte0 lo = 0
      · unfold IrOpView.decodeSlot
        simp only [h0, beq_self_eq_true, ↓reduceIte]
        exact ih (pc + 1) bs
      · have hb0 : (IrOpView.byte0 lo == 0) = false := beq_false_of_ne h0
        have hneEmp : (IrOpView.decodeSlot lo hi == .empty) = false := by
          unfold IrOpView.decodeSlot
          split <;> first | exact absurd ‹_› h0 | rfl
        simp only [hb0, hneEmp, Bool.false_eq_true, ↓reduceIte]
        rw [agreesWords_eq, agreesRawFast_eq]
        by_cases hag : (match decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls with
            | .ok i => decide (IrOpView.decodeSlot lo hi = IrOpView.ofInsn i)
            | .error _ => false) = true
        · simp only [hag, ↓reduceIte]
          rw [ih]
          congr 1
          generalize hop : IrOpView.decodeSlot lo hi = op
          unfold IrOpView.decodeSlot at hop
          split at hop <;> subst hop
          all_goals try (rename_i htag; rw [htag]; rfl)
          · change bs = _
            symm
            split <;> first | rfl | contradiction
        · simp only [hag, Bool.false_eq_true, ↓reduceIte]
    · simp only [hsz, ↓reduceIte]
      exact ih (pc + 1) bs

end FastScan

#trjitt_verify_axioms scan_eq_fast

theorem scan_ok (p : PackedIrProg) (out : BitSet) :
    ∀ n pc bs, scan p n pc bs = some out →
      ∀ i, pc ≤ i → i < pc + n → agrees p i = true := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro pc bs h i hlo hhi
    rw [scan] at h
    split at h
    · rename_i ok
      by_cases he : pc = i
      · exact he ▸ ok
      · exact ih _ _ h i (by omega) (by omega)
    · contradiction

private def sameVm (s t : PackedIrState) := s.vm = t.vm

private theorem raw_step (p : PackedIrProg) (sys : SyscallHandler) (bs : BitSet)
    (i : Insn) (s t : PackedIrState) (he : s.vm = t.vm) (a b : Bool) :
    StepOutcomeRel sameVm
      (stepOpView { p with leaders := bs } sys (.ofInsn i) s a)
      (stepOpView p sys (.ofInsn i) t b) := by
  cases i <;> simp only [stepOpView, IrOpView.ofInsn, IrOpView.slotSpan, he,
    show ∀ k, ({ p with leaders := bs }).getSlot k = p.getSlot k from fun _ => rfl]
  all_goals repeat' first | split | exact rfl | exact ⟨rfl, rfl⟩

private theorem raw_slot (p : PackedIrProg) (sys : SyscallHandler) (bs : BitSet)
    (s : PackedIrState) (i : Insn) (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < p.numSlots)
    (hne : (p.getSlot s.vm.pc == .empty) = false)
    (hslot : p.getSlot s.vm.pc = IrOpView.ofInsn i)
    (hd : decoded p s.vm.pc = .ok i) :
    ∃ (a : Bool) (u : PackedIrState), u.vm = s.vm ∧ stepPackedIr { p with leaders := bs } sys s =
      stepOpView { p with leaders := bs } sys (.ofInsn i) u a := by
  unfold decoded at hd
  rw [hslot] at hne
  simp only [stepPackedIr, hcu, Nat.not_le.mpr hlt, ↓reduceIte,
    show ∀ k, ({ p with leaders := bs }).getSlot k = p.getSlot k from fun _ => rfl, hne,
    Bool.false_eq_true, hd, hslot]
  split
  · exact ⟨true, s, rfl, rfl⟩
  · exact ⟨false, {s with coldMidBlock := false}, rfl, rfl⟩

/-- Any landing set is sound for a program whose packed slots all agree with their raw decode. -/
theorem run_eq (p : PackedIrProg) (sys : SyscallHandler) (bs : BitSet)
    (h : ∀ i < p.numSlots, agrees p i = true) (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (packedSemantics.runFuel { p with leaders := bs } sys fuel vm)
      (packedSemantics.runFuel p sys fuel vm) := by
  refine runFuel_obsEq_of_stepRel sameVm (fun _ _ he => he) ?_ fuel vm rfl
  intro s t he
  unfold sameVm at he
  by_cases hc : s.vm.cu ≤ 0
  · simp only [stepPackedIr, ← he, hc, ↓reduceIte]; exact ⟨rfl,rfl⟩
  by_cases hl : s.vm.pc < p.numSlots
  · have ha := h s.vm.pc hl
    cases hem : (p.getSlot s.vm.pc == .empty) with
    | true =>
      have hemp : p.getSlot s.vm.pc = .empty := by
        cases hh : p.getSlot s.vm.pc <;> rw [hh] at hem <;> first | rfl | cases hem
      simp only [stepPackedIr, ← he, hc, Nat.not_le.mpr hl, ↓reduceIte,
        show ∀ k, ({ p with leaders := bs }).getSlot k = p.getSlot k from fun _ => rfl,
        hemp, stepOpView, show (IrOpView.empty == .empty) = true from rfl, ite_self]
      exact ⟨rfl,rfl⟩
    | false =>
      unfold agrees at ha
      simp only [hem, Bool.false_eq_true, ↓reduceIte] at ha
      cases hd : decoded p s.vm.pc with
      | error e => simp [hd] at ha
      | ok i =>
        simp only [hd, decide_eq_true_eq] at ha
        obtain ⟨a,u,hu,ha'⟩ := raw_slot p sys bs s i hc hl hem ha hd
        rw [he] at hc hl hem ha hd
        obtain ⟨b,v,hv,hb'⟩ := raw_slot p sys p.leaders t i hc hl hem ha hd
        rw [ha', show stepPackedIr p sys t = _ from hb']
        exact raw_step p sys bs i u v (hu.trans (he.trans hv.symm)) a b
  · simp only [stepPackedIr, ← he, hc, Nat.le_of_not_gt hl, ↓reduceIte]; exact ⟨rfl,rfl⟩

/-- The entries that indirect calls need. -/
def entrySet (p : PackedIrProg) : BitSet :=
  if (scanProgFlags p).hasCallReg then
    match scan p p.numSlots 0 (BitSet.empty p.numSlots) with
    | some bs => if (bs.set 0 |>.set p.entryPc).test p.entryPc then (bs.set 0).set p.entryPc else p.leaders
    | none => p.leaders
  else p.leaders

/-- No block may be longer than this. What runs behind the end of the units is then bounded, whatever the program: see the meter's plan
    (`X64Emit.Meter`). A slot costs one unit at most. -/
def maxBlock : Nat := 1024

/-- Walks the blocks that the planner will see (`q`) and starts a new one where one has run for `maxBlock` slots. -/
def splitLong (p q : PackedIrProg) : Nat → Nat → Nat → BitSet → Bool → BitSet × Bool
  | 0, _, _, bs, any => (bs, any)
  | n+1, pc, len, bs, any =>
    if q.isLeader pc then splitLong p q n (pc+1) 1 bs any
    else if len ≥ maxBlock - 1 && !Backend.Reach.emptySlotFast p pc then splitLong p q n (pc+1) 1 (bs.set pc) true
    else splitLong p q n (pc+1) (len+1) bs any

/-- `base` with the blocks it makes split. Left as it is where nothing is too long, or the packed slots are not the raw text's. -/
def splitSet (p : PackedIrProg) (base : BitSet) : BitSet :=
  let (bs, any) := splitLong p (Backend.Reach.directView { p with leaders := base }) p.numSlots 0 0 base false
  if any && (scan p p.numSlots 0 (BitSet.empty p.numSlots)).isSome && bs.test p.entryPc then bs else base

/-- Whether the starts in `base` from slot `pc` on leave no block of `maxBlock` slots. -/
def allShort (base : BitSet) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, pc, len =>
    if base.test pc then allShort base n (pc+1) 1
    else if len ≥ maxBlock - 1 then false
    else allShort base n (pc+1) (len+1)

/-! A nonzero word in the leader bitmap contains at least one start in its
64 slots. The distance from the last start is then at most 64. Keep an
upper bound on that distance and check it before each word. If the bound
is inconclusive, use the original bit-by-bit test. -/

private def shortWords (bytes : ByteArray) : Nat → Nat → Nat → Bool
  | 0, _, bound => decide (bound + 63 < maxBlock)
  | n + 1, off, bound =>
    if bound + 64 < maxBlock then
      shortWords bytes n (off + 8) (if FastByteSlab.baReadU64LE bytes off == 0 then bound + 64 else 64)
    else false

private theorem leader_of_word (base : BitSet) (off : Nat) (h : FastByteSlab.baReadU64LE base.bytes off ≠ 0) :
    ∃ j, 8 * off ≤ j ∧ j < 8 * off + 64 ∧ base.test j = true := by
  apply Classical.byContradiction
  intro noneSet
  apply h
  unfold FastByteSlab.baReadU64LE
  split
  · rename_i hsz
    have zero : ∀ j, off ≤ j → j < off + 8 → base.bytes.get! j = 0 := by
      intro j hj hk
      apply SlabCursor.u8_all (P := fun x => (∀ k : Fin 8, ((x >>> k.val.toUInt8) &&& 1 == 1) ≠ true) → x = 0)
        (by decide +kernel) (base.bytes.get! j)
      intro k hbit
      apply noneSet
      refine ⟨8 * j + k.val, by omega, by omega, ?_⟩
      unfold BitSet.test
      dsimp only
      rw [show (8 * j + k.val) / 8 = j by omega, show (8 * j + k.val) % 8 = k.val by omega,
        ite_eq_left (by omega : j < base.bytes.size)]
      exact hbit
    unfold FastByteSlab.baReadU32LE
    rw [ite_eq_left (by omega : off + 4 ≤ base.bytes.size), ite_eq_left (by omega : off + 4 + 4 ≤ base.bytes.size),
        zero off (by omega) (by omega), zero (off + 1) (by omega) (by omega),
        zero (off + 2) (by omega) (by omega), zero (off + 3) (by omega) (by omega),
        zero (off + 4) (by omega) (by omega), zero (off + 4 + 1) (by omega) (by omega),
        zero (off + 4 + 2) (by omega) (by omega), zero (off + 4 + 3) (by omega) (by omega)]
    rfl
  · rfl

/-- Consume a prefix that fits even if it has no starts. The length
    carried into the suffix is at most the prefix length if it has a start. -/
private theorem allShort_prefix (base : BitSet) :
    ∀ k pc len, len + k < maxBlock →
      ∃ m, m ≤ len + k ∧
        ((∃ j, pc ≤ j ∧ j < pc + k ∧ base.test j = true) → m ≤ k) ∧
        ∀ n, allShort base (n + k) pc len = allShort base n (pc + k) m
  | 0, _, len, _ => ⟨len, Nat.le_refl _, by rintro ⟨j, hj, hk, _⟩; omega, fun _ => rfl⟩
  | k + 1, pc, len, h => by
    let next := if base.test pc then 1 else len + 1
    have hn : next ≤ len + 1 := by unfold next; split <;> omega
    obtain ⟨m, hm, hs, tail⟩ := allShort_prefix base k (pc + 1) next (by omega)
    refine ⟨m, by omega, ?_, fun n => ?_⟩
    · rintro ⟨j, hj, hk, hb⟩
      by_cases e : j = pc
      · subst j
        have : next = 1 := ite_eq_left hb
        omega
      · have := hs ⟨j, by omega, by omega, hb⟩
        omega
    · rw [Nat.add_succ, allShort, show pc + (k + 1) = pc + 1 + k by omega, ← tail n]
      unfold next
      split
      · rfl
      · rw [ite_eq_right (by omega : ¬ len ≥ maxBlock - 1)]

private theorem shortWords_sound (base : BitSet) (r : Nat) (hr : r < 64) :
    ∀ n off bound len, len ≤ bound → shortWords base.bytes n off bound = true →
      allShort base (r + 64 * n) (8 * off) len = true
  | 0, off, bound, len, hl, h => by
    have hb := of_decide_eq_true (show decide (bound + 63 < maxBlock) = true from h)
    obtain ⟨m, _, _, tail⟩ := allShort_prefix base r (8 * off) len (by omega)
    rw [show r + 64 * 0 = 0 + r by omega, tail 0]
    rfl
  | n + 1, off, bound, len, hl, h => by
    rw [shortWords] at h
    split at h
    · rename_i hb
      obtain ⟨m, hm, hs, tail⟩ := allShort_prefix base 64 (8 * off) len (by omega)
      rw [show r + 64 * (n + 1) = r + 64 * n + 64 by omega, tail, show 8 * off + 64 = 8 * (off + 8) by omega]
      refine shortWords_sound base r hr n (off + 8) _ m ?_ h
      split
      · omega
      · rename_i hn
        exact hs (leader_of_word base off (fun e => hn (beq_iff_eq.mpr e)))
    · cases h

/-- Scan whole words only. The last zero to 63 slots fit under the final bound. -/
def allShortFast (base : BitSet) (n : Nat) : Bool :=
  if shortWords base.bytes (n / 64) 0 0 then true else allShort base n 0 0

theorem allShortFast_eq (base : BitSet) (n : Nat) : allShortFast base n = allShort base n 0 0 := by
  unfold allShortFast
  split
  · rename_i h
    have hs := shortWords_sound base (n % 64) (by omega) (n / 64) 0 0 0 (Nat.le_refl _) h
    rw [Nat.mod_add_div] at hs
    exact hs.symm
  · rfl

#trjitt_verify_axioms allShortFast_eq

theorem splitLong_short (p q : PackedIrProg) (base : BitSet) (hq : ∀ i, base.test i = true → q.isLeader i = true) :
    ∀ n pc len len' bs any, len' ≤ len → allShort base n pc len = true → splitLong p q n pc len' bs any = (bs, any)
  | 0, _, _, _, _, _, _, _ => rfl
  | n+1, pc, len, len', bs, any, hl, h => by
    unfold allShort at h
    unfold splitLong
    by_cases hb : base.test pc = true
    · rw [ite_eq_left hb] at h
      rw [ite_eq_left (hq pc hb)]
      exact splitLong_short p q base hq n _ _ _ _ _ (Nat.le_refl _) h
    · rw [ite_eq_right hb] at h
      split at h
      · cases h
      · rename_i hs
        split
        · exact splitLong_short p q base hq n _ _ _ _ _ (by omega) h
        · have : (decide (len' ≥ maxBlock - 1)) = false := decide_eq_false (by omega)
          rw [this, Bool.false_and, ite_eq_right Bool.false_ne_true]
          exact splitLong_short p q base hq n _ _ _ _ _ (by omega) h

theorem splitSet_lead (p : PackedIrProg) (base : BitSet) (h : base.test p.entryPc = true) : (splitSet p base).test p.entryPc = true := by
  unfold splitSet
  dsimp only
  split
  · rename_i hc
    exact (Bool.and_eq_true_iff.mp hc).2
  · exact h

/-- The walk only adds starts, and only at slots that hold an operation. -/
theorem splitLong_spec (p q : PackedIrProg) : ∀ (n pc len : Nat) (bs : BitSet) (any : Bool),
    (splitLong p q n pc len bs any).1.bytes.size = bs.bytes.size ∧
    (∀ i, bs.test i = true → (splitLong p q n pc len bs any).1.test i = true) ∧
    ∀ i, (splitLong p q n pc len bs any).1.test i = true → bs.test i = true ∨ (p.getSlot i == .empty) = false
  | 0, _, _, _, _ => ⟨rfl, fun _ h => h, fun _ h => .inl h⟩
  | n + 1, pc, len, bs, any => by
    unfold splitLong
    split
    · exact splitLong_spec p q n (pc + 1) 1 bs any
    · split
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := splitLong_spec p q n (pc + 1) 1 (bs.set pc) true
        have he : (p.getSlot pc == .empty) = false := by
          rw [← Backend.Reach.emptySlotFast_eq]; simpa using (Bool.and_eq_true_iff.mp hc).2
        refine ⟨by rw [h1, BitSet.size_set], fun i h => h2 i (BitSet.test_set_mono _ _ _ h), fun i h => ?_⟩
        by_cases e : pc = i
        · exact .inr (e ▸ he)
        · exact (h3 i h).imp_left fun h => by rwa [BitSet.test_set_ne _ _ _ e] at h
      · exact splitLong_spec p q n (pc + 1) (len + 1) bs any

/-- There are at most a few extra block starts per thousand slots. Save their
    indices until validation has finished so that a possible fallback to
    `base` does not keep its bitmap shared during the writes. -/
private def splitPoints (p q : PackedIrProg) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, xs => xs
  | n+1, pc, len, xs =>
    if q.isLeader pc then splitPoints p q n (pc+1) 1 xs
    else if len ≥ maxBlock - 1 && !Backend.Reach.emptySlotFast p pc then
      splitPoints p q n (pc+1) 1 (xs.push pc)
    else splitPoints p q n (pc+1) (len+1) xs

private theorem splitPoints_eq (p q : PackedIrProg) (base : BitSet) :
    ∀ n pc len xs,
      let cuts := splitPoints p q n pc len xs
      (cuts.foldl BitSet.set base, !cuts.isEmpty) =
        splitLong p q n pc len (xs.foldl BitSet.set base) (!xs.isEmpty)
  | 0, _, _, _ => rfl
  | n+1, pc, len, xs => by
    rw [splitPoints, splitLong]
    split
    · exact splitPoints_eq p q base n _ _ _
    · split
      · simpa only [Array.foldl_push, Array.isEmpty_push, Bool.not_false] using
          splitPoints_eq p q base n (pc+1) 1 (xs.push pc)
      · exact splitPoints_eq p q base n _ _ _

/-- Check for a long block first, then commit all validated starts together. -/
def splitSetFast (p : PackedIrProg) (base : BitSet) : BitSet :=
  if allShortFast base p.numSlots then base else
  let q := Backend.Reach.directView { p with leaders := base }
  if base.test p.entryPc then
    let cuts := splitPoints p q p.numSlots 0 0 #[]
    if !cuts.isEmpty && (scan p p.numSlots 0 (BitSet.empty p.numSlots)).isSome then
      cuts.foldl BitSet.set base
    else base
  else
    let (bs, any) := splitLong p q p.numSlots 0 0 base false
    if any && (scan p p.numSlots 0 (BitSet.empty p.numSlots)).isSome && bs.test p.entryPc then bs else base

@[csimp] theorem splitSet_eq_fast : @splitSet = @splitSetFast := by
  funext p base
  unfold splitSetFast
  rw [allShortFast_eq]
  split
  · rename_i h
    unfold splitSet
    rw [splitLong_short p _ base (fun i hi => Backend.Reach.directView_keeps { p with leaders := base } i hi) _ _ _ _ _ _ (Nat.le_refl _) h]
    rfl
  · dsimp only
    split
    · rename_i h
      unfold splitSet
      dsimp only
      let q := Backend.Reach.directView { p with leaders := base }
      have he := (splitLong_spec p q p.numSlots 0 0 base false).2.1 _ h
      have eq := splitPoints_eq p q base p.numSlots 0 0 #[]
      simp only [Array.foldl_empty, Array.isEmpty_empty, Bool.not_true] at eq
      simp only [q] at he eq
      rw [he, Bool.and_true, ← eq]
    · rfl

#trjitt_verify_axioms splitSet_eq_fast

theorem splitSet_size (p : PackedIrProg) (base : BitSet) : (splitSet p base).bytes.size = base.bytes.size := by
  unfold splitSet
  dsimp only
  split
  · exact (splitLong_spec _ _ _ _ _ _ _).1
  · rfl

/-- **The split keeps every start.** -/
theorem splitSet_mono (p : PackedIrProg) (base : BitSet) {i : Nat} (h : base.test i = true) : (splitSet p base).test i = true := by
  unfold splitSet
  dsimp only
  split
  · exact (splitLong_spec _ _ _ _ _ _ _).2.1 i h
  · exact h

/-- **What the split adds is an operation of a program whose packed slots are the raw text's.** -/
theorem splitSet_new (p : PackedIrProg) (base : BitSet) {i : Nat} (h : (splitSet p base).test i = true) :
    base.test i = true ∨ ((∀ j, j < p.numSlots → agrees p j = true) ∧ (p.getSlot i == .empty) = false) := by
  unfold splitSet at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
    exact ((splitLong_spec _ _ _ _ _ _ _).2.2 i h).imp_right fun h => ⟨fun j hj => scan_ok p out _ _ _ ho j (by omega) (by omega), h⟩
  · exact .inl h

theorem splitSet_sound (p : PackedIrProg) (sys : SyscallHandler) (base : BitSet) (fuel : Nat) (vm : VmState)
    (h : OutcomeObsEq (packedSemantics.runFuel { p with leaders := base } sys fuel vm) (packedSemantics.runFuel p sys fuel vm)) :
    OutcomeObsEq (packedSemantics.runFuel { p with leaders := splitSet p base } sys fuel vm) (packedSemantics.runFuel p sys fuel vm) := by
  unfold splitSet
  dsimp only
  split
  · rename_i hc
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
    exact run_eq p sys _ (fun i hi => scan_ok p out _ _ _ ho i (by omega) (by omega)) fuel vm
  · exact h

def landingSet (p : PackedIrProg) : BitSet := splitSet p (entrySet p)

theorem entrySet_lead (p : PackedIrProg) (h : p.leaders.test p.entryPc = true) : (entrySet p).test p.entryPc = true := by
  unfold entrySet
  split
  · split
    · split
      · assumption
      · exact h
    · exact h
  · exact h

theorem entrySet_sound (p : PackedIrProg) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (packedSemantics.runFuel { p with leaders := entrySet p } sys fuel vm) (packedSemantics.runFuel p sys fuel vm) := by
  unfold entrySet
  split
  · split
    · rename_i bs he
      split
      · exact run_eq p sys _ (fun i hi => scan_ok p bs _ _ _ he i (by omega) (by omega)) fuel vm
      · exact OutcomeObsEq.refl _
    · exact OutcomeObsEq.refl _
  · exact OutcomeObsEq.refl _

def specialize : VerifiedPackedPass packedSemantics.runFuel where
  name := "directEntries"
  run p := { p with leaders := landingSet p }
  entryPc_eq _ := rfl
  wf p h := ⟨h.slotsSize, h.rawSize, h.entryLt, splitSet_lead p _ (entrySet_lead p h.entryLead)⟩
  sound p sys _ fuel vm _ := splitSet_sound p sys _ fuel vm (entrySet_sound p sys fuel vm)

/-- The split alone, for the preset that keeps every canonical entry. -/
def splitBlocks : VerifiedPackedPass packedSemantics.runFuel where
  name := "splitBlocks"
  run p := { p with leaders := splitSet p p.leaders }
  entryPc_eq _ := rfl
  wf p h := ⟨h.slotsSize, h.rawSize, h.entryLt, splitSet_lead p _ h.entryLead⟩
  sound p sys _ fuel vm _ := splitSet_sound p sys _ fuel vm (OutcomeObsEq.refl _)

#trjitt_verify_axioms splitBlocks
#trjitt_verify_axioms scan_ok
#trjitt_verify_axioms raw_step
#trjitt_verify_axioms raw_slot
#trjitt_verify_axioms run_eq
#trjitt_verify_axioms specialize

end Trjitt.Ir.DirectEntries
