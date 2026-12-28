import Trjitt.Backend.X64ColdSim
import Trjitt.Backend.ColdPoolDict

/-!
# The pool of cold words in the image

`Issued.streamed` reads the reference stream a run appended back from an image that holds the pool: words, then references.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.ColdOp
open Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder Trjitt.Backend.CodeSep Trjitt.Backend.TargetCfgSim

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Bytes -/

/-- `xs` stands in `img` from offset `k` on. -/
def Sits (img : ByteArray) (k : Nat) (xs : ByteArray) : Prop :=
  k + xs.size ≤ img.size ∧ ∀ i, i < xs.size → img.get! (k + i) = xs.get! i

theorem Sits.slice {img xs : ByteArray} {k o : Nat} {bs : List UInt8} (h : Sits img k xs) (hs : CodeBuf.SliceAt xs o bs) :
    CodeBuf.SliceAt img (k + o) bs :=
  ⟨by have := h.1; have := hs.1; omega, fun i hi => by
    rw [Nat.add_assoc, h.2 _ (by have := hs.1; omega)]; exact hs.2 i hi⟩

/-! ## A word and its fields -/

theorem byte_extract (x : BitVec 64) (s n i : Nat) (h : 8 * i + 8 ≤ n) :
    ((x.extractLsb' s n) >>> (8 * i)).setWidth 8 = (x >>> (s + 8 * i)).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [decide_eq_true (by omega), Bool.true_and, Nat.add_assoc]

/-- The bytes of a word are its fields. -/
theorem wordAt_of_slice {img : ByteArray} {q : Nat} {w : UInt64} (h : CodeBuf.SliceAt img q (word8 w)) :
    WordAt img q (unpackColdWord w) := by
  have hb : ∀ i (hi : i < 8), img.get! (q + i) = byteToU8 ((w.toBitVec >>> (8 * i)).setWidth 8) := by
    intro i hi
    rw [h.2 i (by rw [word8_length]; exact hi)]
    simp [word8, toBytesLE]
  have hsz : q + 8 ≤ img.size := by have := h.1; rwa [word8_length] at this
  have nib : ∀ x : BitVec 64, ∀ s, ((x.extractLsb' s 4).setWidth 8).toNat < 16 := fun x s => by
    rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (x.extractLsb' s 4).isLt
  refine ⟨⟨by show q + 1 ≤ _; omega, fun i hi => ?_⟩, ⟨by show q + 1 + 1 ≤ _; omega, fun i hi => ?_⟩,
    ⟨by simp [toBytesLE]; omega, fun i hi => ?_⟩, ⟨by simp [toBytesLE]; omega, fun i hi => ?_⟩, nib _ _, nib _ _⟩
  · have : i = 0 := by simpa using hi
    subst this
    exact (hb 0 (by decide)).trans (congrArg UInt8.ofBitVec (by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [hj]))
  · have : i = 0 := by simpa using hi
    subst this
    refine (hb 1 (by decide)).trans (UInt8.eq_of_toBitVec_eq ?_)
    show (w.toBitVec >>> 8).setWidth 8 = (_ ||| (_ <<< (4 : UInt8))).toBitVec
    rw [UInt8.toBitVec_or, UInt8.toBitVec_shiftLeft]
    show _ = (w.toBitVec.extractLsb' 8 4).setWidth 8 ||| ((w.toBitVec.extractLsb' 12 4).setWidth 8) <<< 4
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
    by_cases h4 : j < 4
    · simp [h4]
    · rw [decide_eq_false h4, decide_eq_true (show j - 4 < 8 by omega), decide_eq_true (show j - 4 < 4 by omega)]
      simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
      congr 1; omega
  · have hi' : i < 2 := by simpa [toBytesLE] using hi
    rw [Nat.add_assoc, hb _ (by omega)]
    simp only [toBytesLE, List.getElem_map, List.getElem_range]
    refine congrArg byteToU8 (Eq.trans ?_ (byte_extract w.toBitVec 16 16 i (by omega)).symm)
    rw [Nat.mul_add]
  · have hi' : i < 4 := by simpa [toBytesLE] using hi
    rw [Nat.add_assoc, hb _ (by omega)]
    simp only [toBytesLE, List.getElem_map, List.getElem_range]
    refine congrArg byteToU8 (Eq.trans ?_ (byte_extract w.toBitVec 32 32 i (by omega)).symm)
    rw [Nat.mul_add]

theorem tokAt_of_slice {img : ByteArray} {q : Nat} {t : Token} (h : CodeBuf.SliceAt img q (tokBytes t)) : TokAt img q t := by
  obtain ⟨h1, h2⟩ := slice_append.mp h
  refine ⟨wordAt_of_slice h1, fun v hv => ?_⟩
  rw [hv, word8_length] at h2
  exact h2

/-! ## References -/

theorem refAt_of_slice {img : ByteArray} {q : Nat} {i : UInt32} (h : CodeBuf.SliceAt img q (refBytes i)) :
    RefAt img q i.toNat (q + (refBytes i).length) := by
  unfold refBytes at h ⊢
  have hi := i.toNat_lt
  have e32 : BitVec.ofNat 32 i.toNat = i.toBitVec := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi)
  split at h
  · rename_i hc
    have hc' : i.toNat < 65535 := hc
    rw [ite_eq_left hc]
    refine Or.inl ⟨hc', ?_, rfl⟩
    have e : (toBytesLE (BitVec.ofNat 16 i.toNat) 2).map byteToU8 = [i.toUInt8, (i >>> 8).toUInt8] := by
      simp only [toBytesLE, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_⟩
      · show ((BitVec.ofNat 16 i.toNat >>> (8 * 0)).setWidth 8).toNat = i.toNat % 256
        simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · show ((BitVec.ofNat 16 i.toNat >>> (8 * 1)).setWidth 8).toNat = (i.toNat >>> 8) % 256
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    rw [e]; exact h
  · rename_i hc
    rw [ite_eq_right hc]
    rw [show [255, 255, i.toUInt8, (i >>> 8).toUInt8, (i >>> 16).toUInt8, (i >>> 24).toUInt8] =
      [(255 : UInt8), 255] ++ [i.toUInt8, (i >>> 8).toUInt8, (i >>> 16).toUInt8, (i >>> 24).toUInt8] from rfl] at h
    obtain ⟨h1, h2⟩ := slice_append.mp h
    refine Or.inr ⟨hi, ?_, ?_, rfl⟩
    · rw [show (toBytesLE (65535#16) 2).map byteToU8 = [255, 255] by decide +kernel]; exact h1
    · rw [e32]
      have e : (toBytesLE i.toBitVec 4).map byteToU8 = [i.toUInt8, (i >>> 8).toUInt8, (i >>> 16).toUInt8, (i >>> 24).toUInt8] := by
        simp only [toBytesLE, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
      rw [e]; exact h2

/-! ## The stream of a run -/

/-- What an accepted run leaves behind. -/
structure Streamed (p q : ColdPool) (toks : List Token) : Prop where
  dict : Dict q
  pre  : CodeBuf.IsPrefix p.words q.words
  refs : CodeBuf.IsPrefix p.refs q.refs
  read : ∀ {img W : ByteArray} {k r : Nat}, CodeBuf.IsPrefix q.words W → Sits img k W → Sits img r q.refs →
           StreamAt img k toks (r + p.refs.size)

theorem Sits.mono {img xs zs : ByteArray} {k : Nat} (h : Sits img k zs) (hp : CodeBuf.IsPrefix xs zs) : Sits img k xs :=
  ⟨by have := h.1; have := hp.1; omega, fun i hi => (h.2 i (by have := hp.1; omega)).trans (hp.2 i hi)⟩

/-- **The references a run appended are its stream.** -/
theorem Issued.streamed {p q : ColdPool} {toks : List Token} (h : Issued p toks q) (D : Dict p) (hs : q.words.size < 2 ^ 32) :
    Streamed p q toks := by
  induction h with
  | stop p =>
    have e : (p.pushRef 0).refs = CodeBuf.pushBytes p.refs (refBytes 0) := by
      obtain ⟨ws, rs, ix, wd⟩ := p; exact pushIndex_eq rs 0
    refine ⟨⟨D.align, D.zero⟩, CodeBuf.IsPrefix.refl _, by rw [e]; exact prefix_push _ _, ?_⟩
    intro img W k r hW h1 h2
    rw [e] at h2
    exact .stop (refAt_of_slice (h2.slice (CodeBuf.sliceAt_pushBytes p.refs (refBytes 0)))) (by
      have := h1.slice (slice_mono (show CodeBuf.SliceAt p.words 0 [0] from D.zero) hW)
      rwa [Nat.add_zero] at this)
  | @next p q toks w lit hq ih =>
    have hle : ∀ {p q : ColdPool} {toks : List Token}, Issued p toks q → p.words.size ≤ q.words.size := by
      intro p q toks h
      induction h with
      | stop => exact Nat.le_refl _
      | @next p q toks w lit _ ih =>
        refine Nat.le_trans ?_ ih
        obtain ⟨words, refs, index, wide⟩ := p
        show words.size ≤ (ColdPool.intern ⟨words, refs, index, wide⟩ w lit).1.words.size
        cases lit <;> simp only [ColdPool.intern] <;> split <;> simp only [pushU64LE_size] <;> omega
    have hs1 : (p.intern w lit).1.words.size < 2 ^ 32 := Nat.lt_of_le_of_lt (by have := hle hq; generalize (p.intern w lit).1 = p1 at this ⊢; obtain ⟨_, _, _, _⟩ := p1; exact this) hs
    have I := intern_spec D w lit hs1
    have S := ih ⟨I.dict.align, I.dict.zero⟩ hs
    have e : ((p.intern w lit).1.pushRef (p.intern w lit).2).refs = CodeBuf.pushBytes p.refs (refBytes (p.intern w lit).2) := by
      rw [← I.refs]
      generalize (p.intern w lit).1 = p1
      obtain ⟨_, _, _, _⟩ := p1
      exact pushIndex_eq _ _
    have hw : ((p.intern w lit).1.pushRef (p.intern w lit).2).words = (p.intern w lit).1.words := by
      generalize (p.intern w lit).1 = p1
      obtain ⟨_, _, _, _⟩ := p1
      rfl
    have hpr : CodeBuf.IsPrefix p.refs ((p.intern w lit).1.pushRef (p.intern w lit).2).refs := by rw [e]; exact prefix_push _ _
    refine ⟨S.dict, I.pre.trans S.pre, hpr.trans S.refs, ?_⟩
    intro img W k r hW h1 h2
    have hrd := S.read hW h1 h2
    rw [e, CodeBuf.pushBytes_size, ← Nat.add_assoc] at hrd
    refine .next (refAt_of_slice ((h2.mono S.refs).slice (by rw [e]; exact CodeBuf.sliceAt_pushBytes p.refs _))) ?_ hrd
    exact tokAt_of_slice (h1.slice (slice_mono (slice_mono I.at_ S.pre) hW))

#trjitt_verify_axioms wordAt_of_slice
#trjitt_verify_axioms refAt_of_slice
#trjitt_verify_axioms Issued.streamed

end Trjitt.Backend.X64ColdSim
