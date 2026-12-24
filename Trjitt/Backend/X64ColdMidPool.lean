import Trjitt.Backend.X64CodeBuf
import Trjitt.Backend.X64ColdDecodeLocal
import Trjitt.ArenaSlabs

/-!
# The words of the slots in the middle of a block

`midEntries_spec`: `addMidEntriesBy` leaves, for every slot it is asked about whose text decodes, the dictionary index of that
instruction's word. An instruction seen before is looked up in a table of raw words (`MemoOk`) instead of being encoded again.
-/

namespace Trjitt.Backend.ColdOp

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder Trjitt.Backend.CodeSep Trjitt.Backend.TargetCfgSim
open Trjitt.FastByteSlab

/-! ## Reads behind writes of another width -/

theorem read64_write32 (b : ByteArray) (o p : Nat) (v : UInt32) (h : o + 4 ≤ p ∨ p + 8 ≤ o) :
    baReadU64LE (baWriteU32LE b o v) p = baReadU64LE b p := by
  unfold baReadU64LE
  rw [baWriteU32LE_size, baReadU32LE_write_disjoint _ _ _ _ (by omega), baReadU32LE_write_disjoint _ _ _ _ (by omega)]

theorem read32_write64 (b : ByteArray) (o p : Nat) (v : UInt64) (h : o + 8 ≤ p ∨ p + 4 ≤ o) :
    baReadU32LE (baWriteU64LE b o v) p = baReadU32LE b p := by
  unfold baReadU32LE
  rw [baWriteU64LE_size]
  split
  · repeat rw [baWriteU64LE_get!_out b o _ v (by omega)]
  · rfl

/-! ## The raw word of a slot -/

/-- The instruction word of a slot is a function of its eight bytes. -/
theorem rawWord_of_bytes {text : ByteArray} {pc pc' : Nat} {w w' : RawWord} (h : readRawWord text pc = some w)
    (h' : readRawWord text pc' = some w') (e : baReadU64LE text (pc * 8) = baReadU64LE text (pc' * 8)) : w = w' := by
  rw [readRawWord_eq_fast] at h h'
  unfold readRawWordFast at h h'
  dsimp only at h h'
  split at h
  · split at h'
    · rw [e, Option.some.injEq] at h
      rw [Option.some.injEq] at h'
      exact h.symm.trans h'
    · cases h'
  · cases h

theorem opc_of_bytes {text : ByteArray} {pc : Nat} {w : RawWord} (h : readRawWord text pc = some w) :
    w.opc = (baReadU64LE text (pc * 8)).toUInt8 := by
  rw [readRawWord_eq_fast] at h
  unfold readRawWordFast at h
  dsimp only at h
  split at h
  · rw [Option.some.injEq] at h
    rw [← h]
    show (baReadU64LE text (pc * 8)).toUInt32.toUInt8 = _
    simp
  · cases h

theorem word_of_decode {ver : Version} {text : ByteArray} {perm : Bool} {pc : Nat} {i : Insn} (h : decodeAtWithMode ver text pc perm = .ok i) :
    ∃ w, readRawWord text pc = some w := by
  cases hr : readRawWord text pc with
  | none => unfold decodeAtWithMode at h; simp [hr, throw, throwThe, MonadExceptOf.throw] at h
  | some w => exact ⟨w, rfl⟩

/-- Two slots with the same bytes decode alike, `lddw` and calls aside. -/
theorem decode_same {ver : Version} {text : ByteArray} {perm : Bool} {pc pc' : Nat} {i i' : Insn}
    (h : decodeAtWithMode ver text pc perm = .ok i) (h' : decodeAtWithMode ver text pc' perm = .ok i')
    (e : baReadU64LE text (pc * 8) = baReadU64LE text (pc' * 8)) (h1 : (baReadU64LE text (pc * 8)).toUInt8 ≠ 0x18)
    (h2 : (baReadU64LE text (pc * 8)).toUInt8 ≠ 0x85) : i = i' := by
  obtain ⟨w, hw⟩ := word_of_decode h
  obtain ⟨w', hw'⟩ := word_of_decode h'
  have ew := rawWord_of_bytes hw hw' e
  subst ew
  have ho := opc_of_bytes hw
  have := decode_local hw hw' (by rw [ho]; exact h1) (by rw [ho]; exact h2) h
  rw [h'] at this
  cases this; rfl

theorem raw_of_bytes {text : ByteArray} {pc : Nat} (h : baReadU64LE text (pc * 8) ≠ 0) : ∃ w, readRawWord text pc = some w := by
  rw [readRawWord_eq_fast]
  unfold readRawWordFast
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rename_i hs
    exact absurd (by unfold baReadU64LE; rw [ite_eq_right hs]) h

/-- A slot with the bytes of one that decodes decodes too. -/
theorem decode_copy {ver : Version} {text : ByteArray} {perm : Bool} {pc pc' : Nat} {i : Insn}
    (h : decodeAtWithMode ver text pc perm = .ok i) (e : baReadU64LE text (pc * 8) = baReadU64LE text (pc' * 8))
    (h0 : baReadU64LE text (pc' * 8) ≠ 0) (h1 : (baReadU64LE text (pc * 8)).toUInt8 ≠ 0x18)
    (h2 : (baReadU64LE text (pc * 8)).toUInt8 ≠ 0x85) : decodeAtWithMode ver text pc' perm = .ok i := by
  obtain ⟨w, hw⟩ := word_of_decode h
  obtain ⟨w', hw'⟩ := raw_of_bytes h0
  have ew := rawWord_of_bytes hw hw' e
  subst ew
  have ho := opc_of_bytes hw
  exact decode_local hw hw' (by rw [ho]; exact h1) (by rw [ho]; exact h2) h

/-! ## The loop -/

/-- The word of a mid-block instruction, for a program. -/
abbrev midWord (ir : PackedIrProg) (i : Insn) : Token :=
  encodeColdMidInsn ir.version ir.numSlots (fun q => q < ir.numSlots && ir.getSlot q == .empty) i

abbrev rawAt (ir : PackedIrProg) (pc : Nat) : UInt64 := baReadU64LE ir.rawText (pc * 8)
abbrev decodesTo (ir : PackedIrProg) (pc : Nat) (i : Insn) : Prop :=
  decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok i

/-- The word of a slot without an instruction. -/
abbrev emptyWord : Token := (packColdWord coldOpcEmpty 0 0 0 0, none)

/-- Every used bucket of the table holds a raw word and the index of what it encodes to. -/
structure MemoOk (ir : PackedIrProg) (words : ByteArray) (B : Nat) (memo : ByteArray) : Prop where
  size : memo.size = 12 * B
  ok   : ∀ b, b < B → baReadU64LE memo (12 * b) ≠ 0 → (baReadU64LE memo (12 * b)).toUInt8 ≠ 0x18 →
    (baReadU64LE memo (12 * b)).toUInt8 ≠ 0x85 → ∀ pc i, rawAt ir pc = baReadU64LE memo (12 * b) → decodesTo ir pc i →
    CodeBuf.SliceAt words (8 * (baReadU32LE memo (12 * b + 8)).toNat) (tokBytes (midWord ir i))
  lt   : ∀ b, b < B → (baReadU32LE memo (12 * b + 8)).toNat < 2 ^ 29
  /-- The raw word was met at a slot that decodes. -/
  met  : ∀ b, b < B → baReadU64LE memo (12 * b) ≠ 0 → ∃ pc i, rawAt ir pc = baReadU64LE memo (12 * b) ∧ decodesTo ir pc i

/-- The indices found so far. -/
structure OffsOk (ir : PackedIrProg) (mid : Nat → Bool) (words : ByteArray) (n : Nat) (offs : Array UInt32) : Prop where
  size : offs.size = n
  ok   : ∀ pc, pc < n → mid pc = true → ∀ i, decodesTo ir pc i → CodeBuf.SliceAt words (8 * offs[pc]!.toNat) (tokBytes (midWord ir i))
  lt   : ∀ pc, pc < n → offs[pc]!.toNat < 2 ^ 29
  none : ∀ pc, pc < n → mid pc = true → (∀ i, ¬ decodesTo ir pc i) → CodeBuf.SliceAt words (8 * offs[pc]!.toNat) (tokBytes emptyWord)

/-- An index into a pool of less than 4 GiB. -/
theorem index_lt {words : ByteArray} {i : UInt32} {t : Token} (h : CodeBuf.SliceAt words (8 * i.toNat) (tokBytes t)) (hs : words.size < 2 ^ 32) :
    i.toNat < 2 ^ 29 := by
  have h1 := h.1
  have h2 : 8 ≤ (tokBytes t).length := by unfold tokBytes; rw [List.length_append, word8_length]; omega
  omega

theorem MemoOk.mono {ir : PackedIrProg} {words words' : ByteArray} {B : Nat} {memo : ByteArray} (h : MemoOk ir words B memo)
    (hp : CodeBuf.IsPrefix words words') : MemoOk ir words' B memo :=
  ⟨h.size, fun b hb h1 h2 h3 pc i h4 h5 => slice_mono (h.ok b hb h1 h2 h3 pc i h4 h5) hp, h.lt, h.met⟩

theorem OffsOk.push {ir : PackedIrProg} {mid : Nat → Bool} {words words' : ByteArray} {n : Nat} {offs : Array UInt32}
    (h : OffsOk ir mid words n offs) (hp : CodeBuf.IsPrefix words words') (x : UInt32)
    (hx : mid n = true → ∀ i, decodesTo ir n i → CodeBuf.SliceAt words' (8 * x.toNat) (tokBytes (midWord ir i))) (hl : x.toNat < 2 ^ 29)
    (hz : mid n = true → (∀ i, ¬ decodesTo ir n i) → CodeBuf.SliceAt words' (8 * x.toNat) (tokBytes emptyWord)) :
    OffsOk ir mid words' (n + 1) (offs.push x) := by
  refine ⟨by rw [Array.size_push, h.size], fun pc hpc hm i hi => ?_, fun pc hpc => ?_, fun pc hpc hm hi => ?_⟩
  rotate_right
  · by_cases e : pc = n
    · subst e
      have hz' := h.size
      subst hz'
      rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]
      exact hz hm hi
    · have hlt : pc < offs.size := by rw [h.size]; omega
      rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_lt hlt, ← getElem!_pos offs pc hlt]
      exact slice_mono (h.none pc (by omega) hm hi) hp
  rotate_left
  · by_cases e : pc = n
    · subst e
      have hz := h.size
      subst hz
      rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]
      exact hl
    · have hlt : pc < offs.size := by rw [h.size]; omega
      rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_lt hlt, ← getElem!_pos offs pc hlt]
      exact h.lt pc (by omega)
  by_cases e : pc = n
  · subst e
    have hz := h.size
    subst hz
    rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]
    exact hx hm i hi
  · have hlt : pc < offs.size := by rw [h.size]; omega
    rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push_lt hlt, ← getElem!_pos offs pc hlt]
    exact slice_mono (h.ok pc (by omega) hm i hi) hp

theorem midGo_spec (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) (empty : UInt32) (he : empty.toNat < 2 ^ 29) (buckets : UInt64)
    (hB : 0 < buckets.toNat) :
    ∀ (fuel pc : Nat) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray), count ≤ pc + fuel → pc ≤ count →
      Dict p → CodeBuf.SliceAt p.words (8 * empty.toNat) (tokBytes emptyWord) → OffsOk ir mid p.words pc offs → MemoOk ir p.words buckets.toNat memo →
      (ColdPool.addMidEntriesBy.go ir count mid empty (fun q => q < ir.numSlots && ir.getSlot q == .empty) buckets pc fuel p offs memo).1.words.size < 2 ^ 32 →
      OffsOk ir mid
        (ColdPool.addMidEntriesBy.go ir count mid empty (fun q => q < ir.numSlots && ir.getSlot q == .empty) buckets pc fuel p offs memo).1.words count
        (ColdPool.addMidEntriesBy.go ir count mid empty (fun q => q < ir.numSlots && ir.getSlot q == .empty) buckets pc fuel p offs memo).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc p offs memo h1 h2 _ _ hO _ _
    rw [ColdPool.addMidEntriesBy.go]
    rw [show count = pc by omega]; exact hO
  | succ fuel ih =>
    intro pc p offs memo h1 h2 D hZ hO hM hs
    rw [ColdPool.addMidEntriesBy.go] at hs ⊢
    dsimp only at hs ⊢
    by_cases hge : pc ≥ count
    · rw [ite_eq_left hge] at hs ⊢
      rw [show count = pc by omega]; exact hO
    rw [ite_eq_right hge] at hs ⊢
    by_cases hm : mid pc = true
    · rw [ite_eq_left hm] at hs ⊢
      generalize hb : (((baReadU64LE ir.rawText (pc * 8) ^^^ (baReadU64LE ir.rawText (pc * 8) >>> 32)) * 0x9e3779b97f4a7c15) >>> 32 % buckets) = b at hs ⊢
      have hlt : b.toNat < buckets.toNat := by
        rw [← hb, UInt64.toNat_mod]; exact Nat.mod_lt _ hB
      split at hs
      · rename_i hit
        rw [ite_eq_left hit]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hit
        obtain ⟨⟨⟨n0, n18⟩, n85⟩, hr⟩ := hit
        rw [Nat.mul_comm] at hr
        refine ih (pc + 1) p _ memo (by omega) (by omega) D hZ (hO.push (CodeBuf.IsPrefix.refl _) _ (fun _ i hi => ?_)
          (by rw [Nat.mul_comm b.toNat 12]; exact hM.lt b.toNat hlt) (fun _ hno => ?_)) hM hs
        rotate_left
        · obtain ⟨pc', i, g1, g2⟩ := hM.met b.toNat hlt (by rw [hr]; exact n0)
          have g1 : baReadU64LE ir.rawText (pc' * 8) = baReadU64LE ir.rawText (pc * 8) := g1.trans hr
          exact absurd (decode_copy g2 g1 n0 (by rw [g1]; exact n18) (by rw [g1]; exact n85)) (hno i)
        have := hM.ok b.toNat hlt (by rw [hr]; exact n0) (by rw [hr]; exact n18) (by rw [hr]; exact n85) pc i hr.symm hi
        rwa [Nat.mul_comm b.toNat 12]
      · rename_i miss
        rw [ite_eq_right miss]
        cases hd : decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
        | error e =>
          rw [hd] at hs
          dsimp only at hs ⊢
          exact ih (pc + 1) p _ memo (by omega) (by omega) D hZ (hO.push (CodeBuf.IsPrefix.refl _) _ (fun _ i hi => by
            unfold decodesTo at hi; rw [hd] at hi; cases hi) he fun _ _ => hZ) hM hs
        | ok insn =>
          rw [hd] at hs
          simp only [inline] at hs ⊢
          have hle := Nat.lt_of_le_of_lt (poolLe_midGo ir count mid empty (fun q => q < ir.numSlots && ir.getSlot q == .empty) buckets fuel (pc + 1)
            (p.intern (midWord ir insn).1 (midWord ir insn).2).1 _ _).words.1 hs
          have hI := intern_spec D (midWord ir insn).1 (midWord ir insn).2 hle
          have hword : ∀ i, decodesTo ir pc i → CodeBuf.SliceAt (p.intern (midWord ir insn).1 (midWord ir insn).2).1.words
              (8 * (p.intern (midWord ir insn).1 (midWord ir insn).2).2.toNat) (tokBytes (midWord ir i)) := fun i hi => by
            unfold decodesTo at hi; rw [hd] at hi; cases hi; exact hI.at_
          refine ih (pc + 1) _ _ _ (by omega) (by omega) hI.dict (slice_mono hZ hI.pre) (hO.push hI.pre _ (fun _ => hword) (index_lt hI.at_ hle)
            fun _ hno => absurd hd (hno insn)) ?_ hs
          have hM' := hM.mono hI.pre
          split
          · rename_i hc
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
            obtain ⟨⟨n0, n18⟩, n85⟩ := hc
            have hsz := hM.size
            refine ⟨by rw [baWriteU32LE_size, baWriteU64LE_size]; exact hsz, fun b' hb' => ?_, fun b' hb' => ?_, fun b' hb' h0 => ?_⟩
            rotate_right
            · by_cases e : b' = b.toNat
              · subst e
                refine ⟨pc, insn, ?_, hd⟩
                rw [read64_write32 _ _ _ _ (by omega), Nat.mul_comm 12, baReadU64LE_write_self _ _ _ (by omega)]
              · rw [read64_write32 _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)] at h0 ⊢
                exact hM.met b' hb' h0
            rotate_left
            · by_cases e : b' = b.toNat
              · subst e
                rw [Nat.mul_comm 12, baReadU32LE_write_self _ _ _ (by rw [baWriteU64LE_size]; omega)]
                exact index_lt hI.at_ hle
              · rw [baReadU32LE_write_disjoint _ _ _ _ (by omega), read32_write64 _ _ _ _ (by omega)]
                exact hM.lt b' hb'
            by_cases e : b' = b.toNat
            · subst e
              have r1 : baReadU64LE (baWriteU32LE (baWriteU64LE memo (b.toNat * 12) (baReadU64LE ir.rawText (pc * 8))) (b.toNat * 12 + 8)
                  (p.intern (midWord ir insn).1 (midWord ir insn).2).2) (12 * b.toNat) = baReadU64LE ir.rawText (pc * 8) := by
                rw [read64_write32 _ _ _ _ (by omega), Nat.mul_comm 12, baReadU64LE_write_self _ _ _ (by omega)]
              have r2 : baReadU32LE (baWriteU32LE (baWriteU64LE memo (b.toNat * 12) (baReadU64LE ir.rawText (pc * 8))) (b.toNat * 12 + 8)
                  (p.intern (midWord ir insn).1 (midWord ir insn).2).2) (12 * b.toNat + 8) =
                  (p.intern (midWord ir insn).1 (midWord ir insn).2).2 := by
                rw [Nat.mul_comm 12, baReadU32LE_write_self _ _ _ (by rw [baWriteU64LE_size]; omega)]
              intro _ _ _ pc' i h4 h5
              rw [r1] at h4
              rw [r2]
              have h4 : baReadU64LE ir.rawText (pc' * 8) = baReadU64LE ir.rawText (pc * 8) := h4
              have : i = insn := decode_same h5 hd h4 (by rw [h4]; exact n18) (by rw [h4]; exact n85)
              subst this
              exact hI.at_
            · have r1 : baReadU64LE (baWriteU32LE (baWriteU64LE memo (b.toNat * 12) (baReadU64LE ir.rawText (pc * 8))) (b.toNat * 12 + 8)
                  (p.intern (midWord ir insn).1 (midWord ir insn).2).2) (12 * b') = baReadU64LE memo (12 * b') := by
                rw [read64_write32 _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]
              have r2 : baReadU32LE (baWriteU32LE (baWriteU64LE memo (b.toNat * 12) (baReadU64LE ir.rawText (pc * 8))) (b.toNat * 12 + 8)
                  (p.intern (midWord ir insn).1 (midWord ir insn).2).2) (12 * b' + 8) = baReadU32LE memo (12 * b' + 8) := by
                rw [baReadU32LE_write_disjoint _ _ _ _ (by omega), read32_write64 _ _ _ _ (by omega)]
              rw [r1, r2]
              exact hM'.ok b' hb'
          · exact hM'
    · rw [ite_eq_right hm] at hs ⊢
      exact ih (pc + 1) p _ memo (by omega) (by omega) D hZ (hO.push (CodeBuf.IsPrefix.refl _) _ (fun h => absurd h hm) he fun h => absurd h hm) hM hs

/-- **The words of the slots in the middle of a block.** -/
theorem midEntries_spec (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) {p : ColdPool} (D : Dict p) (hn : ir.numSlots < 2 ^ 32)
    (hs : (p.addMidEntriesBy ir count mid).1.words.size < 2 ^ 32) :
    OffsOk ir mid (p.addMidEntriesBy ir count mid).1.words count (p.addMidEntriesBy ir count mid).2.2 ∧
      (p.addMidEntriesBy ir count mid).2.1.toNat < 2 ^ 29 ∧
      CodeBuf.SliceAt (p.addMidEntriesBy ir count mid).1.words (8 * (p.addMidEntriesBy ir count mid).2.1.toNat) (tokBytes emptyWord) := by
  unfold ColdPool.addMidEntriesBy at hs ⊢
  dsimp only at hs ⊢
  have hgo := poolLe_midGo ir count mid (p.intern (packColdWord coldOpcEmpty 0 0 0 0) none).2
    (fun q => q < ir.numSlots && ir.getSlot q == .empty) (ir.numSlots / 4 + 1).toUInt64 count 0
    (p.intern (packColdWord coldOpcEmpty 0 0 0 0) none).1 (Array.emptyWithCapacity count)
    (zeroByteArray (12 * (ir.numSlots / 4 + 1).toUInt64.toNat))
  have hle := Nat.lt_of_le_of_lt hgo.words.1 hs
  have hI := intern_spec D (packColdWord coldOpcEmpty 0 0 0 0) none hle
  have hB : (ir.numSlots / 4 + 1).toUInt64.toNat = ir.numSlots / 4 + 1 := Nat.mod_eq_of_lt (by omega)
  have he := index_lt hI.at_ hle
  exact ⟨midGo_spec ir count mid _ he _ (by omega) count 0 _ _ _ (by omega) (Nat.zero_le _) hI.dict hI.at_
    ⟨rfl, fun pc h => absurd h (Nat.not_lt_zero _), fun pc h => absurd h (Nat.not_lt_zero _), fun pc h => absurd h (Nat.not_lt_zero _)⟩
    ⟨zeroByteArray_size _, fun b hb h => absurd (Trjitt.ArenaSlabs.baReadU64LE_zeroByteArray _ _) h, fun b hb => by
      rw [Trjitt.ArenaSlabs.baReadU32LE_zeroByteArray]; decide, fun b hb h => absurd (Trjitt.ArenaSlabs.baReadU64LE_zeroByteArray _ _) h⟩ hs, he,
    slice_mono hI.at_ hgo.words⟩

#trjitt_verify_axioms midGo_spec
#trjitt_verify_axioms midEntries_spec

end Trjitt.Backend.ColdOp
