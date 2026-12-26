import Trjitt.ElfRelocProofs

namespace Trjitt.ElfReloc

open Elf64Spec

theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem throw_bind_ne_ok {ε α β : Type} {e : ε} {f : α → Except ε β} {b : β}
    (h : ((throw e : Except ε α) >>= f) = .ok b) : False := by
  cases h

theorem throw_ne_ok {ε β : Type} {e : ε} {b : β}
    (h : (throw e : Except ε β) = .ok b) : False := by
  cases h

theorem peel_guard {ε β : Type} {c : Prop} [Decidable c] {e : ε} {k : PUnit → Except ε β} {r : β}
    (h : (if c then (throw e : Except ε PUnit) >>= k else k ⟨⟩) = .ok r) : ¬ c ∧ k ⟨⟩ = .ok r := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

theorem ite_eq_cases {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact .inl ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact .inr ⟨hc, h⟩

theorem ok_inj {ε α : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : a = b := by
  cases h; rfl

/-! ## Bounds folded over the read-only sections -/

theorem list_foldl_min_le {α : Type} (g : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun lo a => min lo (g a)) init ≤ init ∧
    ∀ a ∈ l, l.foldl (fun lo a => min lo (g a)) init ≤ g a := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun a ha => by cases ha⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h := ih (min init (g x))
    refine ⟨Nat.le_trans h.1 (Nat.min_le_left _ _), fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_trans h.1 (Nat.min_le_right _ _)
    · exact h.2 a ha

theorem list_le_foldl_max {α : Type} (g : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun hi a => max hi (g a)) init ∧
    ∀ a ∈ l, g a ≤ l.foldl (fun hi a => max hi (g a)) init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun a ha => by cases ha⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h := ih (max init (g x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_trans (Nat.le_max_right _ _) h.1
    · exact h.2 a ha

theorem copyBytesInto_size (dst : ByteArray) (dstOff : Nat) (src : ByteArray) (srcOff len : Nat)
    (h : dstOff + len ≤ dst.size) : (copyBytesInto dst dstOff src srcOff len).size = dst.size := by
  unfold copyBytesInto
  have hn : ¬ dstOff + len > dst.size := by omega
  simp only [Id.run, hn, ↓reduceIte, pure, ByteArray.copySlice_eq_append,
    ByteArray.size_append, ByteArray.size_extract]
  have hd : dst.data.size = dst.size := rfl
  have hs : src.data.size = src.size := rfl
  omega

/-- Copying every section whose target range lies inside the image keeps the image length. -/
theorem list_foldl_copy_size (elf : ByteArray) (lo : Nat) (l : List ElfShdr) (init : ByteArray)
    (h : ∀ sh ∈ l, shRelBase sh - lo + sh.shSize ≤ init.size) :
    (l.foldl (fun img sh =>
      if sh.shSize > 0 then copyBytesInto img (shRelBase sh - lo) elf sh.shOffset sh.shSize
      else img) init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := h x List.mem_cons_self
    have hstep : (if x.shSize > 0 then copyBytesInto init (shRelBase x - lo) elf x.shOffset x.shSize
        else init).size = init.size := by
      split
      · exact copyBytesInto_size _ _ _ _ _ hx
      · rfl
    rw [ih _ (fun sh hsh => by rw [hstep]; exact h sh (List.mem_cons_of_mem _ hsh)), hstep]

theorem tagLegacyInternalCallsWithFlag_size {buf : ByteArray} {textRoOff textSize : Nat}
    {isRel32Slot : Array Bool} {strictOob : Bool} {out : ByteArray} {m : Bool}
    (h : tagLegacyInternalCallsWithFlag buf textRoOff textSize isRel32Slot strictOob = .ok (out, m)) :
    out.size = buf.size :=
  tagLegacyInternalCallsGo_preserves_size _ _ _ _ _ _ _ _ h

theorem entry_bound (E n : Nat) (h1 : ¬ ((E % 8 != 0 || decide (E ≥ n)) = true))
    (h2 : n % 8 = 0) : E / 8 < n / 8 := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not,
    Nat.not_le] at h1
  omega

/-- The image the section path builds has exactly the folded span as its length, and the
    span contains `.text`. -/
theorem ro_image_size (elf : ByteArray) (sortedRo : Array ElfShdr) (tb ts : Nat) :
    (sortedRo.foldl (fun img sh =>
        if sh.shSize > 0 then
          copyBytesInto img
            (shRelBase sh - sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) tb)
            elf sh.shOffset sh.shSize
        else img)
      (zeroByteArray
        (sortedRo.foldl (fun hi sh => max hi (shRelBase sh + sh.shSize)) (tb + ts) -
          sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) tb))).size =
      sortedRo.foldl (fun hi sh => max hi (shRelBase sh + sh.shSize)) (tb + ts) -
        sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) tb ∧
    sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) tb ≤ tb ∧
    tb + ts ≤ sortedRo.foldl (fun hi sh => max hi (shRelBase sh + sh.shSize)) (tb + ts) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  have hmin := list_foldl_min_le shRelBase sortedRo.toList tb
  have hmax := list_le_foldl_max (fun sh : ElfShdr => shRelBase sh + sh.shSize) sortedRo.toList (tb + ts)
  refine ⟨?_, hmin.1, hmax.1⟩
  rw [list_foldl_copy_size elf _ sortedRo.toList _ (fun sh hsh => by
    rw [zeroByteArray_size]
    have h1 := hmin.2 sh hsh
    have h2 : shRelBase sh + sh.shSize ≤ _ := hmax.2 sh hsh
    omega), zeroByteArray_size]

theorem section_text_wf (rodata : ByteArray) (tb lo hi ts E : Nat)
    (hsize : rodata.size = hi - lo) (hlo : lo ≤ tb) (hhi : tb + ts ≤ hi)
    (hts : ts % 8 = 0) (hE : ¬ ((E % 8 != 0 || decide (E ≥ ts)) = true)) :
    (rodata.extract (tb - lo) (tb - lo + ts)).size % 8 = 0 ∧
    E / 8 < (rodata.extract (tb - lo) (tb - lo + ts)).size / 8 := by
  have hx : (rodata.extract (tb - lo) (tb - lo + ts)).size = ts := by
    rw [ByteArray.size_extract]; omega
  rw [hx]
  exact ⟨hts, entry_bound _ _ hE hts⟩

/-- The byte offset patch `p` is applied at. -/
def RelocPatch.off : RelocPatch → Nat
  | .bpf64_64 o _ | .bpf64_relativeText o | .bpf64_relativeData o
  | .bpf64_32_internal o _ | .bpf64_32_syscall o _ => o

theorem applyReloc_frame_window (buf : ByteArray) (p : RelocPatch) (j : Nat)
    (h : ¬ (p.off ≤ j ∧ j < p.off + 16)) : (applyReloc buf p).get! j = buf.get! j := by
  refine applyReloc_frame buf p j ?_
  cases p <;> simp only [RelocPatch.writes, RelocPatch.off] at h ⊢ <;> omega

/-- `a` lies in the text `[tb, tb + ts)` as the runtime tests it, with a saturating end. -/
def InText (tb ts : Nat) (a : UInt64) : Prop :=
  tb.toUInt64 ≤ a ∧ a < satAddU64 tb.toUInt64 ts.toUInt64

/-- What the section path demands of the relocation entry at file offset `p`: a supported
    type, an in-file symbol where one is read, and a target the mapped sections contain
    (a data `R_BPF_64_RELATIVE` may instead miss every mapped section while inside the file).
    An `R_BPF_64_32` through a function symbol patches the text and points into it. -/
def RelocEntryOk (elf : ByteArray) (symOff? : Option Nat) (strRange? : Option (Nat × Nat))
    (sortedRo : Array ElfShdr) (tb te ts p : Nat) : Prop :=
  (Rel.read elf p).rType = R_BPF_NONE ∨
  ((Rel.read elf p).rType = R_BPF_64_64 ∧
    (∃ symBase, symOff? = some symBase ∧ symBase + (Rel.read elf p).rSym * 24 + 24 ≤ elf.size) ∧
    mappedRange sortedRo tb te (Rel.read elf p).rOffset 16 = true) ∨
  ((Rel.read elf p).rType = R_BPF_64_RELATIVE ∧
    (mappedRange sortedRo tb te (Rel.read elf p).rOffset 16 = true ∨
     mappedRange sortedRo tb te (Rel.read elf p).rOffset 8 = true ∨
     ((Rel.read elf p).rOffset + 8 ≤ elf.size ∧
       touchesMapped sortedRo (Rel.read elf p).rOffset 8 = false))) ∨
  ((Rel.read elf p).rType = R_BPF_64_32 ∧
    (∃ symBase, symOff? = some symBase ∧ symBase + (Rel.read elf p).rSym * 24 + 24 ≤ elf.size ∧
      ((Sym.read elf (symBase + (Rel.read elf p).rSym * 24)).isFunction = true →
        (tb ≤ (Rel.read elf p).rOffset ∧ (Rel.read elf p).rOffset < te) ∧
        InText tb ts (Sym.read elf (symBase + (Rel.read elf p).rSym * 24)).stValue)) ∧
    strRange?.isSome = true ∧
    mappedRange sortedRo tb te (Rel.read elf p).rOffset 8 = true)

theorem not_bnot_true {x : Bool} (h : ¬ (!x) = true) : x = true := by
  cases x <;> simp at h ⊢

/-- One accepted turn of the section path's relocation loop: the entry is well formed, a text
    relative one does not hold address 0, and the loop goes on with the image unchanged or
    patched at the entry's target. -/
theorem relocateSections_step {elf : ByteArray} {symOff? : Option Nat}
    {strRange? : Option (Nat × Nat)} {textSh : ElfShdr} {sortedRo : Array ElfShdr}
    {a b c d k i : Nat} {rodata : ByteArray} {cnt : Nat} {res : ByteArray × Nat}
    (h : loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
        (k + 1) i rodata cnt = .ok res) :
    RelocEntryOk elf symOff? strRange? sortedRo b c textSh.shSize (d + i * 16) ∧
    ((Rel.read elf (d + i * 16)).rType = R_BPF_64_RELATIVE →
      b ≤ (Rel.read elf (d + i * 16)).rOffset → (Rel.read elf (d + i * 16)).rOffset < c →
      lddwImm rodata ((Rel.read elf (d + i * 16)).rOffset - a) ≠ 0) ∧
    ∃ rodata' cnt1,
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
        k (i + 1) rodata' cnt1 = .ok res ∧
      (rodata' = rodata ∨
        ∃ p : RelocPatch, p.off = (Rel.read elf (d + i * 16)).rOffset - a ∧
          rodata' = applyReloc rodata p) := by
  unfold loadRelocatedElf.relocateSections loadRelocatedElf.relocateSections.go at h
  rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc0, h⟩
  · have ht : (Rel.read elf (d + i * 16)).rType = R_BPF_NONE := beq_iff_eq.mp hc
    exact ⟨.inl ht, fun h8 => absurd (ht.symm.trans h8) (by decide), _, _, h, .inl rfl⟩
  rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc1, h⟩
  · have ht : (Rel.read elf (d + i * 16)).rType = R_BPF_64_64 := beq_iff_eq.mp hc
    cases symOff? with
    | none => exact (throw_bind_ne_ok h).elim
    | some symBase =>
      obtain ⟨g1, h⟩ := peel_guard h
      obtain ⟨g2, h⟩ := peel_guard h
      exact ⟨.inr (.inl ⟨ht, ⟨symBase, rfl, Nat.le_of_not_lt g1⟩, not_bnot_true g2⟩),
        fun h8 => absurd (ht.symm.trans h8) (by decide), _, _, h, .inr ⟨_, rfl, rfl⟩⟩
  rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc2, h⟩
  · have ht : (Rel.read elf (d + i * 16)).rType = R_BPF_64_RELATIVE := beq_iff_eq.mp hc
    rcases ite_eq_cases h with ⟨hin, h⟩ | ⟨hout, h⟩
    · obtain ⟨g1, h⟩ := peel_guard h
      obtain ⟨g2, h⟩ := peel_guard h
      exact ⟨.inr (.inr (.inl ⟨ht, .inl (not_bnot_true g1)⟩)),
        fun _ _ _ h0 => g2 (beq_iff_eq.mpr h0), _, _, h, .inr ⟨_, rfl, rfl⟩⟩
    have hnot : b ≤ (Rel.read elf (d + i * 16)).rOffset →
        (Rel.read elf (d + i * 16)).rOffset < c → False := fun h1 h2 =>
      hout (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩)
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc3, h⟩
    · exact ⟨.inr (.inr (.inl ⟨ht, .inr (.inl hc)⟩)), fun _ h1 h2 => (hnot h1 h2).elim,
        _, _, h, .inr ⟨_, rfl, rfl⟩⟩
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc4, h⟩
    · exact (throw_bind_ne_ok h).elim
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Bool.not_eq_true] at hc4
      exact ⟨.inr (.inr (.inl ⟨ht, .inr (.inr ⟨hc4.1, hc4.2⟩)⟩)),
        fun _ h1 h2 => (hnot h1 h2).elim, _, _, h, .inl rfl⟩
  rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc3, h⟩
  · have ht : (Rel.read elf (d + i * 16)).rType = R_BPF_64_32 := beq_iff_eq.mp hc
    have h8 : (Rel.read elf (d + i * 16)).rType = R_BPF_64_RELATIVE → False :=
      fun h8 => absurd (ht.symm.trans h8) (by decide)
    cases symOff? with
    | none => exact (throw_bind_ne_ok h).elim
    | some symBase =>
      cases strRange? with
      | none => exact (throw_bind_ne_ok h).elim
      | some sr =>
        obtain ⟨strBase, strEnd⟩ := sr
        obtain ⟨g1, h⟩ := peel_guard h
        obtain ⟨g2, h⟩ := peel_guard h
        rcases ite_eq_cases h with ⟨hf, h⟩ | ⟨hf, h⟩
        · obtain ⟨g3, h⟩ := peel_guard h
          obtain ⟨g4, h⟩ := peel_guard h
          obtain ⟨g5, h⟩ := peel_guard h
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le,
            UInt64.not_lt, UInt64.not_le, ge_iff_le] at g3 g4
          exact ⟨.inr (.inr (.inr ⟨ht, ⟨symBase, rfl, Nat.le_of_not_lt g1, fun _ => ⟨g4, g3⟩⟩,
            rfl, not_bnot_true g2⟩)), fun h => (h8 h).elim, _, _, h, .inr ⟨_, rfl, rfl⟩⟩
        · exact ⟨.inr (.inr (.inr ⟨ht, ⟨symBase, rfl, Nat.le_of_not_lt g1, fun h => (hf h).elim⟩,
            rfl, not_bnot_true g2⟩)), fun h => (h8 h).elim, _, _, h, .inr ⟨_, rfl, rfl⟩⟩
  · exact (throw_bind_ne_ok h).elim

/-- Relocating the section image never changes its length. -/
theorem relocateSections_size (elf : ByteArray) (symOff? : Option Nat)
    (strRange? : Option (Nat × Nat)) (textSh : ElfShdr) (sortedRo : Array ElfShdr)
    (a b c d : Nat) :
    ∀ (fuel i : Nat) (rodata : ByteArray) (cnt : Nat) (out : ByteArray) (cnt' : Nat),
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
        fuel i rodata cnt = .ok (out, cnt') → out.size = rodata.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rodata cnt out cnt' h
    unfold loadRelocatedElf.relocateSections loadRelocatedElf.relocateSections.go at h
    rw [← (Prod.mk.inj (ok_inj h)).1]
  | succ k ih =>
    intro i rodata cnt out cnt' h
    obtain ⟨-, -, rodata', _, h, hr⟩ := relocateSections_step h
    rw [ih _ _ _ _ _ h]
    rcases hr with rfl | ⟨p, -, rfl⟩
    · rfl
    · exact applyReloc_preserves_size _ _

/-- The relocation loop of the section path leaves every image byte alone that lies outside
    the 16-byte window `[r_offset - lowest, r_offset - lowest + 16)` of each table entry. -/
theorem relocateSections_frame (elf : ByteArray) (symOff? : Option Nat)
    (strRange? : Option (Nat × Nat)) (textSh : ElfShdr) (sortedRo : Array ElfShdr)
    (a b c d : Nat) :
    ∀ (fuel i : Nat) (rodata : ByteArray) (cnt : Nat) (out : ByteArray) (cnt' : Nat),
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
        fuel i rodata cnt = .ok (out, cnt') →
      ∀ j, (∀ n, i ≤ n → n < i + fuel →
          ¬ ((readU64LE elf (d + n * 16)).toNat - a ≤ j ∧
              j < (readU64LE elf (d + n * 16)).toNat - a + 16)) →
        out.get! j = rodata.get! j := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rodata cnt out cnt' h j hj
    unfold loadRelocatedElf.relocateSections loadRelocatedElf.relocateSections.go at h
    rw [← (Prod.mk.inj (ok_inj h)).1]
  | succ k ih =>
    intro i rodata cnt out cnt' h j hj
    have hwin := hj i (Nat.le_refl _) (by omega)
    obtain ⟨-, -, rodata', _, h, hr⟩ := relocateSections_step h
    rw [ih _ _ _ _ _ h j (fun n h1 h2 => hj n (by omega) (by omega))]
    rcases hr with rfl | ⟨p, hp, rfl⟩
    · rfl
    · exact applyReloc_frame_window _ _ j (by rw [hp]; exact hwin)

/-- Every relocation entry the section path accepts is well formed. -/
theorem relocateSections_entries_ok (elf : ByteArray) (symOff? : Option Nat)
    (strRange? : Option (Nat × Nat)) (textSh : ElfShdr) (sortedRo : Array ElfShdr)
    (a b c d : Nat) :
    ∀ (fuel i : Nat) (rodata : ByteArray) (cnt : Nat) (out : ByteArray) (cnt' : Nat),
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
        fuel i rodata cnt = .ok (out, cnt') →
      ∀ n, i ≤ n → n < i + fuel →
        RelocEntryOk elf symOff? strRange? sortedRo b c textSh.shSize (d + n * 16) := by
  intro fuel
  induction fuel with
  | zero => intro i rodata cnt out cnt' h n h1 h2; omega
  | succ k ih =>
    intro i rodata cnt out cnt' h n h1 h2
    obtain ⟨hok, -, _, _, h, -⟩ := relocateSections_step h
    by_cases hn : n = i
    · subst hn; exact hok
    · exact ih _ _ _ _ _ h n (by omega) (by omega)

/-- An accepted relocation loop met no text `R_BPF_64_RELATIVE` whose 64-bit immediate, not
    touched by an earlier entry, was 0. -/
theorem relocateSections_relative_va_zero (elf : ByteArray) (symOff? : Option Nat)
    (strRange? : Option (Nat × Nat)) (textSh : ElfShdr) (sortedRo : Array ElfShdr)
    (a b c d : Nat) :
    ∀ (fuel i : Nat) (rodata : ByteArray) (cnt : Nat) (res : ByteArray × Nat),
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
        fuel i rodata cnt = .ok res →
      ∀ n, i ≤ n → n < i + fuel →
        (Rel.read elf (d + n * 16)).rType = R_BPF_64_RELATIVE →
        b ≤ (Rel.read elf (d + n * 16)).rOffset → (Rel.read elf (d + n * 16)).rOffset < c →
        (∀ m, i ≤ m → m < n →
          (Rel.read elf (d + m * 16)).rOffset - a + 16 ≤ (Rel.read elf (d + n * 16)).rOffset - a ∨
          (Rel.read elf (d + n * 16)).rOffset - a + 16 ≤ (Rel.read elf (d + m * 16)).rOffset - a) →
        lddwImm rodata ((Rel.read elf (d + n * 16)).rOffset - a) ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro i rodata cnt res h n h1 h2; omega
  | succ k ih =>
    intro i rodata cnt res h n h1 h2 ht hlo hhi hdisj
    obtain ⟨-, h0, rodata', _, h, hr⟩ := relocateSections_step h
    by_cases hn : n = i
    · subst hn; exact h0 ht hlo hhi
    · have hrest := ih _ _ _ _ h n (by omega) (by omega) ht hlo hhi
        (fun m h1 h2 => hdisj m (by omega) h2)
      have hd := hdisj i (Nat.le_refl _) (by omega)
      rcases hr with rfl | ⟨p, hp, rfl⟩
      · exact hrest
      · have hb : ∀ j, j < 16 →
            (applyReloc rodata p).get! ((Rel.read elf (d + n * 16)).rOffset - a + j) =
              rodata.get! ((Rel.read elf (d + n * 16)).rOffset - a + j) := fun j hj =>
          applyReloc_frame_window _ _ _ (by rw [hp]; omega)
        have he : lddwImm (applyReloc rodata p) ((Rel.read elf (d + n * 16)).rOffset - a) =
            lddwImm rodata ((Rel.read elf (d + n * 16)).rOffset - a) := by
          unfold lddwImm readU32LE
          simp only [Nat.add_assoc, Nat.reduceAdd]
          rw [hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
            hb 12 (by omega), hb 13 (by omega), hb 14 (by omega), hb 15 (by omega)]
        rw [he] at hrest; exact hrest

set_option pp.deepTerms false in
set_option pp.deepTerms.threshold 7 in
set_option pp.proofs false in
/-- **`loadRelocatedElf_wf`.** Every image the loader returns has a valid ELF64 sBPF header,
    carries the file's `e_flags` (at most 3), has a text of whole 8-byte slots, and enters
    at a slot inside it. -/
theorem loadRelocatedElf_wf {elf : ByteArray} {rel : RelocatedElf}
    (h : loadRelocatedElf elf = .ok rel) :
    HeaderOk elf ∧ rel.eFlags = eFlags elf ∧ rel.eFlags ≤ 3 ∧
    rel.text.size % 8 = 0 ∧ rel.entryPc < rel.text.size / 8 := by
  unfold loadRelocatedElf at h
  obtain ⟨h1, h⟩ := peel_guard h
  obtain ⟨h2, h⟩ := peel_guard h
  obtain ⟨h3, h⟩ := peel_guard h
  obtain ⟨h4, h⟩ := peel_guard h
  obtain ⟨h5, h⟩ := peel_guard h
  have hhdr : HeaderOk elf := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h2 h3
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at h4
    refine ⟨by omega, ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩, h3.1, h3.2, ?_, ?_⟩
    · show readU16LE elf 18 = 247 ∨ readU16LE elf 18 = 263
      by_cases hm : readU16LE elf 18 = 247
      · exact .inl hm
      · exact .inr (h4 hm)
    · exact UInt32.not_lt.mp h5
  have hfl : readU32LE elf 48 ≤ 3 := UInt32.not_lt.mp h5
  rcases ite_eq_cases h with ⟨hp, h⟩ | ⟨hp, h⟩
  · -- section path
    obtain ⟨hab, h⟩ := peel_guard h
    obtain ⟨hty, h⟩ := peel_guard h
    obtain ⟨h6, h⟩ := peel_guard h
    obtain ⟨h7, h⟩ := peel_guard h
    obtain ⟨secs, hsecs, h⟩ := bind_eq_ok h
    obtain ⟨allShdrs, textSh?, dynsymSh?, dynstrSh?, strtabSh?, reldynSh?, roSections⟩ := secs
    cases textSh? with
    | none => exact (throw_ne_ok h).elim
    | some textSh =>
      obtain ⟨htext, h⟩ := peel_guard h
      obtain ⟨hro, h⟩ := peel_guard h
      obtain ⟨tag, htag, h⟩ := bind_eq_ok h
      obtain ⟨rodataTagged, taggedAny⟩ := tag
      obtain ⟨res, hres, h⟩ := bind_eq_ok h
      obtain ⟨rodata, appliedCount⟩ := res
      obtain ⟨hentry, h⟩ := peel_guard h
      have hrel := ok_inj h
      subst hrel
      have him := ro_image_size elf (roSections.qsort fun a b => shRelBase a < shRelBase b)
        (shRelBase textSh) textSh.shSize
      have htagsz := tagLegacyInternalCallsWithFlag_size htag
      have hrsz : rodata.size = rodataTagged.size := by
        split at hres
        · exact relocateSections_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres
        · rw [(Prod.mk.inj (ok_inj hres)).1]
      have hts : textSh.shSize % 8 = 0 := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at htext
        exact htext.2
      refine ⟨hhdr, rfl, hfl, ?_⟩
      exact section_text_wf rodata _ _ _ _ _ (by rw [hrsz, htagsz]; exact him.1) him.2.1 him.2.2
        hts hentry
  · obtain ⟨hph, h⟩ := peel_guard h
    obtain ⟨segs, hsegs, h⟩ := bind_eq_ok h
    obtain ⟨text0, textVaddr, textPVaddr, textFileOff, rodata0, rodataVaddr, rodataPVaddr,
      rodataFileOff, roSegCount, foundText⟩ := segs
    obtain ⟨hft, h⟩ := peel_guard h
    obtain ⟨res, hres, h⟩ := bind_eq_ok h
    obtain ⟨text, rodata, rodataRelocated, appliedCount⟩ := res
    obtain ⟨hv3, h⟩ := peel_guard h
    obtain ⟨hent, h⟩ := peel_guard h
    obtain ⟨hsz, h⟩ := peel_guard h
    obtain ⟨hentry, h⟩ := peel_guard h
    have hrel := ok_inj h
    subst hrel
    have hsz' : text.size % 8 = 0 := by simpa using hsz
    exact ⟨hhdr, rfl, hfl, hsz', entry_bound _ _ hentry hsz'⟩

/-! ## Refusals with their exact diagnostics -/

theorem guard_pass {ε β : Type} {c : Prop} [Decidable c] {e : ε} {k : PUnit → Except ε β}
    (hc : ¬ c) : (if c then (throw e : Except ε PUnit) >>= k else k ⟨⟩) = k ⟨⟩ :=
  ite_eq_right hc

theorem guard_fail {ε β : Type} {c : Prop} [Decidable c] {e : ε} {k : PUnit → Except ε β}
    (hc : c) : (if c then (throw e : Except ε PUnit) >>= k else k ⟨⟩) = .error e := by
  rw [ite_eq_left hc]; rfl

/-- The loader's five header guards, in the form it tests them, all pass on a good header. -/
theorem headerOk_guards {elf : ByteArray} (hk : HeaderOk elf) :
    ¬ elf.size < 64 ∧
    ¬ (elf.get! 0 != 0x7f || elf.get! 1 != 0x45 || elf.get! 2 != 0x4c || elf.get! 3 != 0x46) = true ∧
    ¬ (elf.get! 4 != 2 || elf.get! 5 != 1) = true ∧
    ¬ (readU16LE elf 18 != 247 && readU16LE elf 18 != 263) = true ∧
    ¬ readU32LE elf 48 > 3 := by
  obtain ⟨hsz, ⟨m0, m1, m2, m3⟩, hc, hl, hm, hf⟩ := hk
  refine ⟨by omega, ?_, ?_, ?_, UInt32.not_lt.mpr hf⟩
  · simp [m0, m1, m2, m3]
  · simp [hc, hl]
  · rcases hm with hm | hm <;> simp [eMachine] at hm <;> simp [hm]

theorem loadRelocatedElf_truncated (elf : ByteArray) (h : elf.size < 64) :
    loadRelocatedElf elf = .error "ELF header < 64 bytes" := by
  unfold loadRelocatedElf
  exact guard_fail h

theorem loadRelocatedElf_bad_magic (elf : ByteArray) (hsz : 64 ≤ elf.size)
    (h : elf.get! 0 ≠ 0x7f ∨ elf.get! 1 ≠ 0x45 ∨ elf.get! 2 ≠ 0x4c ∨ elf.get! 3 ≠ 0x46) :
    loadRelocatedElf elf = .error "bad ELF magic" := by
  unfold loadRelocatedElf
  refine (guard_pass (by omega)).trans ?_
  refine guard_fail ?_
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
  rcases h with h | h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

theorem loadRelocatedElf_not_elf64_le (elf : ByteArray) (hsz : 64 ≤ elf.size)
    (hmagic : elf.get! 0 = 0x7f ∧ elf.get! 1 = 0x45 ∧ elf.get! 2 = 0x4c ∧ elf.get! 3 = 0x46)
    (h : elf.get! 4 ≠ 2 ∨ elf.get! 5 ≠ 1) :
    loadRelocatedElf elf = .error "expected ELF64 little-endian" := by
  unfold loadRelocatedElf
  refine (guard_pass (by omega)).trans ?_
  refine (guard_pass (by simp [hmagic.1, hmagic.2.1, hmagic.2.2.1, hmagic.2.2.2])).trans ?_
  refine guard_fail ?_
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
  exact h

theorem loadRelocatedElf_bad_machine (elf : ByteArray) (hsz : 64 ≤ elf.size)
    (hmagic : elf.get! 0 = 0x7f ∧ elf.get! 1 = 0x45 ∧ elf.get! 2 = 0x4c ∧ elf.get! 3 = 0x46)
    (hclass : elf.get! 4 = 2) (hdata : elf.get! 5 = 1)
    (h : eMachine elf ≠ 247 ∧ eMachine elf ≠ 263) :
    loadRelocatedElf elf = .error s!"unsupported e_machine {eMachine elf}" := by
  unfold loadRelocatedElf
  refine (guard_pass (by omega)).trans ?_
  refine (guard_pass (by simp [hmagic.1, hmagic.2.1, hmagic.2.2.1, hmagic.2.2.2])).trans ?_
  refine (guard_pass (by simp [hclass, hdata])).trans ?_
  refine guard_fail ?_
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact h

theorem loadRelocatedElf_bad_flags (elf : ByteArray) (hsz : 64 ≤ elf.size)
    (hmagic : elf.get! 0 = 0x7f ∧ elf.get! 1 = 0x45 ∧ elf.get! 2 = 0x4c ∧ elf.get! 3 = 0x46)
    (hclass : elf.get! 4 = 2) (hdata : elf.get! 5 = 1)
    (hmach : eMachine elf = 247 ∨ eMachine elf = 263) (h : eFlags elf > 3) :
    loadRelocatedElf elf = .error s!"unsupported sBPF e_flags {eFlags elf}" := by
  unfold loadRelocatedElf
  refine (guard_pass (by omega)).trans ?_
  refine (guard_pass (by simp [hmagic.1, hmagic.2.1, hmagic.2.2.1, hmagic.2.2.2])).trans ?_
  refine (guard_pass (by simp [hclass, hdata])).trans ?_
  refine (guard_pass (by rcases hmach with hm | hm <;> simp [eMachine] at hm <;> simp [hm])).trans ?_
  exact guard_fail h

/-- The image takes the section path: not strict v3, and it has a section header table. -/
def SectionPath (elf : ByteArray) : Prop :=
  eFlags elf ≠ 3 ∧ 0 < eShnum elf ∧ 0 < eShoff elf

theorem sectionPath_iff (elf : ByteArray) :
    (!(readU32LE elf 48 == 3) && decide ((readU16LE elf 60).toNat > 0) &&
      decide ((readU64LE elf 40).toNat > 0)) = true ↔ SectionPath elf := by
  simp [SectionPath, eFlags, eShnum, eShoff, and_assoc]

/-- On the section path an `EI_OSABI` other than `ELFOSABI_NONE` is refused. -/
theorem loadRelocatedElf_bad_osabi (elf : ByteArray) (hk : HeaderOk elf)
    (hpath : SectionPath elf) (h : eOsabi elf ≠ 0) :
    loadRelocatedElf elf = .error "unsupported ELF OSABI" := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := headerOk_guards hk
  unfold loadRelocatedElf
  refine (guard_pass g1).trans ?_
  refine (guard_pass g2).trans ?_
  refine (guard_pass g3).trans ?_
  refine (guard_pass g4).trans ?_
  refine (guard_pass g5).trans ?_
  refine (ite_eq_left ((sectionPath_iff elf).mpr hpath)).trans ?_
  exact guard_fail (bne_iff_ne.mpr h)

/-- On the section path an `e_type` other than `ET_DYN` is refused. -/
theorem loadRelocatedElf_bad_type (elf : ByteArray) (hk : HeaderOk elf)
    (hpath : SectionPath elf) (habi : eOsabi elf = 0) (h : eType elf ≠ 3) :
    loadRelocatedElf elf = .error "unsupported ELF e_type (expected ET_DYN)" := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := headerOk_guards hk
  unfold loadRelocatedElf
  refine (guard_pass g1).trans ?_
  refine (guard_pass g2).trans ?_
  refine (guard_pass g3).trans ?_
  refine (guard_pass g4).trans ?_
  refine (guard_pass g5).trans ?_
  refine (ite_eq_left ((sectionPath_iff elf).mpr hpath)).trans ?_
  refine (guard_pass (fun hc => bne_iff_ne.mp hc habi)).trans ?_
  exact guard_fail (bne_iff_ne.mpr h)

theorem loadRelocatedElf_bad_section_table (elf : ByteArray) (hk : HeaderOk elf)
    (hpath : SectionPath elf) (habi : eOsabi elf = 0) (hty : eType elf = 3)
    (h : eShentsize elf < 64 ∨ eShoff elf + eShnum elf * eShentsize elf > elf.size ∨
      eShstrndx elf ≥ eShnum elf) :
    loadRelocatedElf elf = .error "invalid section header table" := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := headerOk_guards hk
  unfold loadRelocatedElf
  refine (guard_pass g1).trans ?_
  refine (guard_pass g2).trans ?_
  refine (guard_pass g3).trans ?_
  refine (guard_pass g4).trans ?_
  refine (guard_pass g5).trans ?_
  refine (ite_eq_left ((sectionPath_iff elf).mpr hpath)).trans ?_
  refine (guard_pass (fun hc => bne_iff_ne.mp hc habi)).trans ?_
  refine (guard_pass (fun hc => bne_iff_ne.mp hc hty)).trans ?_
  refine guard_fail ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

theorem loadRelocatedElf_bad_program_table (elf : ByteArray) (hk : HeaderOk elf)
    (hpath : ¬ SectionPath elf)
    (h : ePhentsize elf < 56 ∨ ePhoff elf + ePhnum elf * ePhentsize elf > elf.size) :
    loadRelocatedElf elf = .error "invalid program header table" := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := headerOk_guards hk
  unfold loadRelocatedElf
  refine (guard_pass g1).trans ?_
  refine (guard_pass g2).trans ?_
  refine (guard_pass g3).trans ?_
  refine (guard_pass g4).trans ?_
  refine (guard_pass g5).trans ?_
  refine (ite_eq_right (fun hc => hpath ((sectionPath_iff elf).mp hc))).trans ?_
  refine guard_fail ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact h

/-! ## What the loader demands of every section header -/

/-- File offset of the section name string table. -/
def strTabBase (elf : ByteArray) : Nat :=
  (readU64LE elf (eShoff elf + eShstrndx elf * eShentsize elf + 24)).toNat

/-- End of the section name string table; a `SHT_NOBITS` one is empty. -/
def strTabEnd (elf : ByteArray) : Nat :=
  if readU32LE elf (eShoff elf + eShstrndx elf * eShentsize elf + 4) != 8 then
    strTabBase elf + (readU64LE elf (eShoff elf + eShstrndx elf * eShentsize elf + 32)).toNat
  else strTabBase elf

/-- `[sh_offset, sh_offset + sh_size)` of section header `j` of a table at `shoff` with entries
    of `shentsize` bytes lies inside the file, `SHT_NOBITS` or not. -/
def SecInFile (elf : ByteArray) (shoff shentsize j : Nat) : Prop :=
  (readU64LE elf (shoff + j * shentsize + 24)).toNat +
    (readU64LE elf (shoff + j * shentsize + 32)).toNat ≤ elf.size

/-- `(start, length)` in the file of the name of section `j`, names lying in `[sb, se)`. -/
def secName (elf : ByteArray) (shoff shentsize sb se j : Nat) : Nat × Nat :=
  cstrSliceBounds elf sb se (readU32LE elf (shoff + j * shentsize)).toNat

/-- Section `j` is named `.text`. -/
def secIsText (elf : ByteArray) (shoff shentsize sb se j : Nat) : Bool :=
  sliceEqBytes elf (secName elf shoff shentsize sb se j).1 (secName elf shoff shentsize sb se j).2
    secNameText

/-- Section `j` is one of those the runtime calls writable (`writableSection`). -/
def secIsWritable (elf : ByteArray) (shoff shentsize sb se j : Nat) : Bool :=
  writableSection elf (secName elf shoff shentsize sb se j).1 (secName elf shoff shentsize sb se j).2
    (readU64LE elf (shoff + j * shentsize + 8))

/-- What the section scan returns: all headers, `.text`, `.dynsym`, `.dynstr`, `.strtab`,
    `.rel.dyn`, and the read-only sections. -/
abbrev SectionScan := Array ElfShdr × Option ElfShdr × Option ElfShdr × Option ElfShdr ×
  Option ElfShdr × Option ElfShdr × Array ElfShdr

/-- One accepted turn of the section scan. -/
theorem readSections_step {elf : ByteArray} {shoff shentsize sb se k i : Nat}
    {all : Array ElfShdr} {t ds dstr st rd : Option ElfShdr} {ro : Array ElfShdr}
    {res : SectionScan}
    (h : loadRelocatedElf.readSections elf shoff shentsize sb se (k + 1) i all t ds dstr st rd ro =
        .ok res) :
    SecInFile elf shoff shentsize i ∧ secIsWritable elf shoff shentsize sb se i = false ∧
    ∃ all' t' ds' dstr' st' rd' ro',
      loadRelocatedElf.readSections elf shoff shentsize sb se k (i + 1) all' t' ds' dstr' st' rd' ro' =
        .ok res ∧
      (secIsText elf shoff shentsize sb se i = true → t = none ∧ t'.isSome = true) ∧
      (secIsText elf shoff shentsize sb se i = false → t' = t) := by
  unfold loadRelocatedElf.readSections at h
  obtain ⟨hg, h⟩ := peel_guard h
  obtain ⟨hw, h⟩ := peel_guard h
  refine ⟨Nat.le_of_not_lt hg, Bool.eq_false_iff.mpr hw, ?_⟩
  rcases ite_eq_cases h with ⟨ht, h⟩ | ⟨ht, h⟩
  · obtain ⟨hs, h⟩ := peel_guard h
    refine ⟨_, _, _, _, _, _, _, h, fun _ => ⟨by simpa using hs, rfl⟩, fun hf => ?_⟩
    exact absurd (hf.symm.trans ht) (by decide)
  · have hf : ¬ secIsText elf shoff shentsize sb se i = true := ht
    repeat' first
      | exact ⟨_, _, _, _, _, _, _, h, fun h' => absurd h' hf, fun _ => rfl⟩
      | (rcases ite_eq_cases h with ⟨_, h⟩ | ⟨_, h⟩)

/-- Every header an accepted scan walked lies in the file and is not writable. -/
theorem readSections_all_ok (elf : ByteArray) (shoff shentsize sb se : Nat) :
    ∀ (fuel i : Nat) (all : Array ElfShdr) (t ds dstr st rd : Option ElfShdr)
      (ro : Array ElfShdr) (res : SectionScan),
      loadRelocatedElf.readSections elf shoff shentsize sb se fuel i all t ds dstr st rd ro =
        .ok res →
      ∀ j, i ≤ j → j < i + fuel → SecInFile elf shoff shentsize j ∧
        secIsWritable elf shoff shentsize sb se j = false := by
  intro fuel
  induction fuel with
  | zero => intro i all t ds dstr st rd ro res h j h1 h2; omega
  | succ k ih =>
    intro i all t ds dstr st rd ro res h j h1 h2
    obtain ⟨hin, hw, _, _, _, _, _, _, _, h, -, -⟩ := readSections_step h
    by_cases hji : j = i
    · subst hji; exact ⟨hin, hw⟩
    · exact ih _ _ _ _ _ _ _ _ _ h j (by omega) (by omega)

/-- An accepted scan that already holds a `.text` meets no other; one that holds none meets at
    most one, and returns none if it met none. -/
theorem readSections_text (elf : ByteArray) (shoff shentsize sb se : Nat) :
    ∀ (fuel i : Nat) (all : Array ElfShdr) (t ds dstr st rd : Option ElfShdr)
      (ro : Array ElfShdr) (res : SectionScan),
      loadRelocatedElf.readSections elf shoff shentsize sb se fuel i all t ds dstr st rd ro =
        .ok res →
      (t.isSome = true → ∀ j, i ≤ j → j < i + fuel →
        secIsText elf shoff shentsize sb se j = false) ∧
      (∀ j j', i ≤ j → j < j' → j' < i + fuel →
        ¬ (secIsText elf shoff shentsize sb se j = true ∧
           secIsText elf shoff shentsize sb se j' = true)) ∧
      ((∀ j, i ≤ j → j < i + fuel → secIsText elf shoff shentsize sb se j = false) →
        res.2.1 = t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i all t ds dstr st rd ro res h
    unfold loadRelocatedElf.readSections at h
    have := ok_inj h
    subst this
    exact ⟨fun _ j h1 h2 => by omega, fun j j' h1 h2 h3 => by omega, fun _ => rfl⟩
  | succ k ih =>
    intro i all t ds dstr st rd ro res h
    obtain ⟨-, -, _, t', _, _, _, _, _, h, htext, hother⟩ := readSections_step h
    obtain ⟨i1, i2, i3⟩ := ih _ _ _ _ _ _ _ _ _ h
    refine ⟨fun hs j h1 h2 => ?_, fun j j' h1 h2 h3 hb => ?_, fun hno => ?_⟩
    · by_cases hc : secIsText elf shoff shentsize sb se i = true
      · rw [(htext hc).1] at hs; cases hs
      · have hf := Bool.eq_false_iff.mpr hc
        by_cases hji : j = i
        · subst hji; exact hf
        · exact i1 (by rw [hother hf]; exact hs) j (by omega) (by omega)
    · by_cases hji : j = i
      · subst hji
        have := i1 (htext hb.1).2 j' (by omega) (by omega)
        rw [this] at hb; cases hb.2
      · exact i2 j j' (by omega) h2 (by omega) hb
    · rw [i3 (fun j h1 h2 => hno j (by omega) (by omega))]
      exact hother (hno i (Nat.le_refl _) (by omega))

/-- The section scan of the whole table, as `loadRelocatedElf` runs it. -/
def sectionScan (elf : ByteArray) : Except String SectionScan :=
  loadRelocatedElf.readSections elf (eShoff elf) (eShentsize elf) (strTabBase elf) (strTabEnd elf)
    (eShnum elf) 0 (Array.emptyWithCapacity (eShnum elf)) none none none none none #[]

/-- On the section path an accepted file has `ELFOSABI_NONE` and `ET_DYN`, a section header
    table inside it that names a string table, and headers the scan accepts with a `.text`. -/
theorem loadRelocatedElf_scan_ok {elf : ByteArray} {rel : RelocatedElf}
    (h : loadRelocatedElf elf = .ok rel) (hpath : SectionPath elf) :
    eOsabi elf = 0 ∧ eType elf = 3 ∧
    64 ≤ eShentsize elf ∧ eShoff elf + eShnum elf * eShentsize elf ≤ elf.size ∧
    eShstrndx elf < eShnum elf ∧
    ∃ all textSh ds dstr st rd ro,
      sectionScan elf = .ok (all, some textSh, ds, dstr, st, rd, ro) := by
  unfold loadRelocatedElf at h
  obtain ⟨h1, h⟩ := peel_guard h
  obtain ⟨h2, h⟩ := peel_guard h
  obtain ⟨h3, h⟩ := peel_guard h
  obtain ⟨h4, h⟩ := peel_guard h
  obtain ⟨h5, h⟩ := peel_guard h
  rcases ite_eq_cases h with ⟨hp, h⟩ | ⟨hp, h⟩
  · obtain ⟨hab, h⟩ := peel_guard h
    obtain ⟨hty, h⟩ := peel_guard h
    obtain ⟨h6, h⟩ := peel_guard h
    obtain ⟨h7, h⟩ := peel_guard h
    obtain ⟨secs, hsecs, h⟩ := bind_eq_ok h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at h6
    obtain ⟨all, textSh?, ds, dstr, st, rd, ro⟩ := secs
    cases textSh? with
    | none => exact (throw_ne_ok h).elim
    | some textSh =>
      exact ⟨Decidable.not_not.mp fun hc => hab (bne_iff_ne.mpr hc),
        Decidable.not_not.mp fun hc => hty (bne_iff_ne.mpr hc), h6.1.1, h6.1.2, h6.2,
        all, textSh, ds, dstr, st, rd, ro, hsecs⟩
  · exact absurd ((sectionPath_iff elf).mpr hpath) hp

/-- On the section path the section header table lies in the file, names a string table, and
    every section it describes lies in the file. -/
theorem loadRelocatedElf_section_table_wf {elf : ByteArray} {rel : RelocatedElf}
    (h : loadRelocatedElf elf = .ok rel) (hpath : SectionPath elf) :
    64 ≤ eShentsize elf ∧ eShoff elf + eShnum elf * eShentsize elf ≤ elf.size ∧
    eShstrndx elf < eShnum elf ∧
    ∀ j, j < eShnum elf → SecInFile elf (eShoff elf) (eShentsize elf) j := by
  obtain ⟨-, -, h1, h2, h3, _, _, _, _, _, _, _, hs⟩ := loadRelocatedElf_scan_ok h hpath
  exact ⟨h1, h2, h3, fun j hj =>
    (readSections_all_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs j (Nat.zero_le _) (by omega)).1⟩

theorem error_of_not_ok {ε α : Type} {x : Except ε α} (h : ∀ a, x ≠ .ok a) : ∃ e, x = .error e := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact absurd rfl (h a)

/-- A section reaching past the end of the file is refused, `SHT_NOBITS` included. -/
theorem loadRelocatedElf_section_oob (elf : ByteArray) (hpath : SectionPath elf) (j : Nat)
    (hj : j < eShnum elf) (h : ¬ SecInFile elf (eShoff elf) (eShentsize elf) j) :
    ∃ e, loadRelocatedElf elf = .error e :=
  error_of_not_ok fun _ hok => h ((loadRelocatedElf_section_table_wf hok hpath).2.2.2 j hj)

/-- A file with no section named `.text` is refused. -/
theorem loadRelocatedElf_no_text (elf : ByteArray) (hpath : SectionPath elf)
    (h : ∀ j, j < eShnum elf →
      secIsText elf (eShoff elf) (eShentsize elf) (strTabBase elf) (strTabEnd elf) j = false) :
    ∃ e, loadRelocatedElf elf = .error e :=
  error_of_not_ok fun _ hok => by
    obtain ⟨-, -, -, -, -, _, _, _, _, _, _, _, hs⟩ := loadRelocatedElf_scan_ok hok hpath
    have := (readSections_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs).2.2
      (fun j _ hj => h j (by omega))
    cases this

/-- A file with two sections named `.text` is refused. -/
theorem loadRelocatedElf_two_texts (elf : ByteArray) (hpath : SectionPath elf) (j j' : Nat)
    (hlt : j < j') (hj' : j' < eShnum elf)
    (h : secIsText elf (eShoff elf) (eShentsize elf) (strTabBase elf) (strTabEnd elf) j = true)
    (h' : secIsText elf (eShoff elf) (eShentsize elf) (strTabBase elf) (strTabEnd elf) j' = true) :
    ∃ e, loadRelocatedElf elf = .error e :=
  error_of_not_ok fun _ hok => by
    obtain ⟨-, -, -, -, -, _, _, _, _, _, _, _, hs⟩ := loadRelocatedElf_scan_ok hok hpath
    exact (readSections_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs).2.1 j j' (Nat.zero_le _) hlt
      (by omega) ⟨h, h'⟩

/-- A file with a `.bss*` section, or a writable `.data*` one that is not `.data.rel*`, is
    refused. -/
theorem loadRelocatedElf_writable_section (elf : ByteArray) (hpath : SectionPath elf) (j : Nat)
    (hj : j < eShnum elf)
    (h : secIsWritable elf (eShoff elf) (eShentsize elf) (strTabBase elf) (strTabEnd elf) j = true) :
    ∃ e, loadRelocatedElf elf = .error e :=
  error_of_not_ok fun _ hok => by
    obtain ⟨-, -, -, -, -, _, _, _, _, _, _, _, hs⟩ := loadRelocatedElf_scan_ok hok hpath
    have := (readSections_all_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs j (Nat.zero_le _) (by omega)).2
    rw [this] at h; cases h

/-! ## Resource bound: the mapped image is never longer than the file -/

theorem runtimeCallEncoding_go_size (text orig : ByteArray) (textOff : Nat) (origOff : Option Nat) :
    ∀ (rem pc : Nat) (out : ByteArray),
      (runtimeCallEncoding.go text orig textOff origOff rem pc out).size = out.size := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc out
    cases rem with
    | zero => rfl
    | succ r =>
      unfold runtimeCallEncoding.go
      dsimp only
      split
      · cases r with
        | zero => rfl
        | succ k => exact ih k (by omega) _ _
      · split
        · rw [ih r (by omega)]
          split
          · split
            · rw [writeU32LE_size, ByteArray.size_set!]
            · rw [ByteArray.size_set!]
          · rw [ByteArray.size_set!]
        · exact ih r (by omega) _ _

theorem runtimeCallEncoding_size (text orig img : ByteArray) (textOff : Nat) (origOff : Option Nat := some textOff) :
    (runtimeCallEncoding text orig img textOff origOff).size = img.size :=
  runtimeCallEncoding_go_size text orig textOff origOff _ _ _

theorem tagLegacyInternalCalls_size {buf : ByteArray} {textRoOff textSize : Nat}
    {isRel32Slot : Array Bool} {strictOob : Bool} {out : ByteArray}
    (h : tagLegacyInternalCalls buf textRoOff textSize isRel32Slot strictOob = .ok out) :
    out.size = buf.size := by
  unfold tagLegacyInternalCalls at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨o, m⟩ := r
  have := ok_inj h
  subst this
  exact tagLegacyInternalCallsWithFlag_size hr

/-- Each `PT_LOAD` slice the segment path keeps is a slice of the file. -/
theorem readSegments_sizes (elf : ByteArray) (phoff phentsize : Nat) :
    ∀ (fuel i : Nat) (text : ByteArray) (tv tpv : UInt64) (tfo : Nat) (rodata : ByteArray)
      (rv rpv : UInt64) (rfo cnt : Nat) (found : Bool)
      (res : ByteArray × UInt64 × UInt64 × Nat × ByteArray × UInt64 × UInt64 × Nat × Nat × Bool),
      loadRelocatedElf.readSegments elf phoff phentsize fuel i text tv tpv tfo rodata rv rpv
        rfo cnt found = .ok res →
      text.size ≤ elf.size → rodata.size ≤ elf.size →
      res.1.size ≤ elf.size ∧ res.2.2.2.2.1.size ≤ elf.size := by
  have hx : ∀ a b, (elf.extract a b).size ≤ elf.size := fun a b => by
    rw [ByteArray.size_extract]; omega
  intro fuel
  induction fuel with
  | zero =>
    intro i text tv tpv tfo rodata rv rpv rfo cnt found res h ht hr
    unfold loadRelocatedElf.readSegments at h
    have := ok_inj h
    subst this
    exact ⟨ht, hr⟩
  | succ k ih =>
    intro i text tv tpv tfo rodata rv rpv rfo cnt found res h ht hr
    unfold loadRelocatedElf.readSegments at h
    repeat' first
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h ht hr
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (hx _ _) hr
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h ht (hx _ _)
      | (obtain ⟨_, h⟩ := peel_guard h)
      | (rcases ite_eq_cases h with ⟨_, h⟩ | ⟨_, h⟩)

set_option hygiene false in
macro "reloc_seg_ih" : tactic => `(tactic|
  repeat' first
    | exact (throw_ne_ok h).elim
    | exact (throw_bind_ne_ok h).elim
    | (have hs := ih _ _ _ _ _ _ h
       first
       | exact hs
       | (rw [applyReloc_preserves_size] at hs; exact hs))
    | (obtain ⟨_, h⟩ := peel_guard h)
    | (rcases ite_eq_cases h with ⟨_, h⟩ | ⟨_, h⟩)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h))

/-- Relocating the loaded segments never changes the length of either. -/
theorem relocateSegments_sizes (elf : ByteArray) (tvaddr : UInt64) (dynTbl : DynTable)
    (a b : Nat) (strRange? : Option (Nat × Nat)) (d : Nat) :
    ∀ (fuel i : Nat) (text rodata : ByteArray) (rr : Bool) (cnt : Nat)
      (res : ByteArray × ByteArray × Bool × Nat),
      loadRelocatedElf.relocateSegments elf tvaddr dynTbl a b strRange? d fuel i text rodata
        rr cnt = .ok res →
      res.1.size = text.size ∧ res.2.1.size = rodata.size := by
  obtain ⟨dtRel, dtRelSz, dtSymtab, dtStrtab, dtStrsz⟩ := dynTbl
  rcases dtSymtab with _ | symBase <;> rcases strRange? with _ | ⟨strBase, strEnd⟩ <;>
  · intro fuel
    induction fuel with
    | zero =>
      intro i text rodata rr cnt res h
      unfold loadRelocatedElf.relocateSegments loadRelocatedElf.relocateSegments.go at h
      have := ok_inj h
      subst this
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro i text rodata rr cnt res h
      unfold loadRelocatedElf.relocateSegments loadRelocatedElf.relocateSegments.go at h
      reloc_seg_ih

theorem section_sizes (rodata : ByteArray) (tb lo hi ts n : Nat)
    (hsize : rodata.size = hi - lo) (hn : ¬ hi - lo > n) :
    (rodata.extract (tb - lo) (tb - lo + ts)).size ≤ n ∧ rodata.size ≤ n := by
  rw [ByteArray.size_extract]; omega

/-- **Resource bound.** The text and the read-only image the loader returns are never
    longer than the file they came from. -/
theorem loadRelocatedElf_sizes {elf : ByteArray} {rel : RelocatedElf}
    (h : loadRelocatedElf elf = .ok rel) :
    rel.text.size ≤ elf.size ∧ rel.rodata.size ≤ elf.size := by
  unfold loadRelocatedElf at h
  obtain ⟨h1, h⟩ := peel_guard h
  obtain ⟨h2, h⟩ := peel_guard h
  obtain ⟨h3, h⟩ := peel_guard h
  obtain ⟨h4, h⟩ := peel_guard h
  obtain ⟨h5, h⟩ := peel_guard h
  rcases ite_eq_cases h with ⟨hp, h⟩ | ⟨hp, h⟩
  · obtain ⟨hab, h⟩ := peel_guard h
    obtain ⟨hty, h⟩ := peel_guard h
    obtain ⟨h6, h⟩ := peel_guard h
    obtain ⟨h7, h⟩ := peel_guard h
    obtain ⟨secs, hsecs, h⟩ := bind_eq_ok h
    obtain ⟨allShdrs, textSh?, dynsymSh?, dynstrSh?, strtabSh?, reldynSh?, roSections⟩ := secs
    cases textSh? with
    | none => exact (throw_ne_ok h).elim
    | some textSh =>
      obtain ⟨htext, h⟩ := peel_guard h
      obtain ⟨hro, h⟩ := peel_guard h
      obtain ⟨tag, htag, h⟩ := bind_eq_ok h
      obtain ⟨rodataTagged, taggedAny⟩ := tag
      obtain ⟨res, hres, h⟩ := bind_eq_ok h
      obtain ⟨rodata, appliedCount⟩ := res
      obtain ⟨hentry, h⟩ := peel_guard h
      have hrel := ok_inj h
      subst hrel
      have him := ro_image_size elf (roSections.qsort fun a b => shRelBase a < shRelBase b)
        (shRelBase textSh) textSh.shSize
      have htagsz := tagLegacyInternalCallsWithFlag_size htag
      have hrsz : rodata.size = rodataTagged.size := by
        split at hres
        · exact relocateSections_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres
        · rw [(Prod.mk.inj (ok_inj hres)).1]
      have hs := section_sizes rodata (shRelBase textSh) _ _ textSh.shSize elf.size
        (by rw [hrsz, htagsz]; exact him.1) hro
      refine ⟨hs.1, ?_⟩
      show (runtimeCallEncoding _ _ _ _ _).size ≤ elf.size
      rw [@runtimeCallEncoding_size]
      exact hs.2
  · obtain ⟨hph, h⟩ := peel_guard h
    obtain ⟨segs, hsegs, h⟩ := bind_eq_ok h
    obtain ⟨text0, textVaddr, textPVaddr, textFileOff, rodata0, rodataVaddr, rodataPVaddr,
      rodataFileOff, roSegCount, foundText⟩ := segs
    obtain ⟨hft, h⟩ := peel_guard h
    obtain ⟨res, hres, h⟩ := bind_eq_ok h
    obtain ⟨text, rodata, rodataRelocated, appliedCount⟩ := res
    obtain ⟨hv3, h⟩ := peel_guard h
    obtain ⟨hent, h⟩ := peel_guard h
    obtain ⟨hsz, h⟩ := peel_guard h
    obtain ⟨hentry, h⟩ := peel_guard h
    have hrel := ok_inj h
    subst hrel
    have h0 : text0.size ≤ elf.size ∧ rodata0.size ≤ elf.size :=
      readSegments_sizes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsegs (Nat.zero_le _) (Nat.zero_le _)
    show text.size ≤ elf.size ∧ rodata.size ≤ elf.size
    rcases ite_eq_cases hres with ⟨_, hres⟩ | ⟨_, hres⟩
    · have hinj := ok_inj hres
      rw [← (Prod.mk.inj hinj).1, ← (Prod.mk.inj (Prod.mk.inj hinj).2).1]
      exact h0
    · obtain ⟨t1, ht1, hres⟩ := bind_eq_ok hres
      have ht1sz := tagLegacyInternalCalls_size ht1
      repeat' (split at hres)
      all_goals first
        | (have hs := relocateSegments_sizes _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres
           have hs1 : text.size = t1.size := hs.1
           have hs2 : rodata.size = rodata0.size := hs.2
           omega)
        | (have hinj := ok_inj hres
           rw [← (Prod.mk.inj hinj).1, ← (Prod.mk.inj (Prod.mk.inj hinj).2).1]
           omega)

/-- A target range the section path accepts as mapped lies inside the image it built: the
    patch offset `addr - lowest` is exact (no truncated subtraction) and the patch ends inside
    the image, so `applyReloc` takes its in-range branch there. -/
theorem mappedRange_in_image (sortedRo : Array ElfShdr) (tb ts addr len : Nat)
    (h : mappedRange sortedRo tb (tb + ts) addr len = true) :
    sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) tb ≤ addr ∧
    addr + len ≤ sortedRo.foldl (fun hi sh => max hi (shRelBase sh + sh.shSize)) (tb + ts) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hmin := list_foldl_min_le shRelBase sortedRo.toList tb
  have hmax := list_le_foldl_max (fun sh : ElfShdr => shRelBase sh + sh.shSize) sortedRo.toList (tb + ts)
  unfold mappedRange at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := hmin.1
    have := hmax.1
    omega
  · obtain ⟨sh, hsh, hp⟩ := Array.any_eq_true'.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have h1 := hmin.2 sh (Array.mem_toList_iff.mpr hsh)
    have h2 : shRelBase sh + sh.shSize ≤ _ := hmax.2 sh (Array.mem_toList_iff.mpr hsh)
    omega

/-! ## Relocations the loader refuses -/

/-- The read-only image before relocation: every section of `sortedRo` copied to its place in
    the span that covers them and the text `[tb, tb + ts)`. -/
def sectionImage (elf : ByteArray) (sortedRo : Array ElfShdr) (tb ts : Nat) : ByteArray :=
  sortedRo.foldl (fun img sh =>
      if sh.shSize > 0 then
        copyBytesInto img (shRelBase sh - sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) tb)
          elf sh.shOffset sh.shSize
      else img)
    (zeroByteArray (sortedRo.foldl (fun hi sh => max hi (shRelBase sh + sh.shSize)) (tb + ts) -
      sortedRo.foldl (fun lo sh => min lo (shRelBase sh)) tb))

/-- The read-only sections in the order the loader copies them. -/
def sortRo (ro : Array ElfShdr) : Array ElfShdr :=
  ro.qsort fun a b => shRelBase a < shRelBase b

/-- The lowest mapped address, where the image starts. -/
def imageBase (ro : Array ElfShdr) (textSh : ElfShdr) : Nat :=
  (sortRo ro).foldl (fun lo sh => min lo (shRelBase sh)) (shRelBase textSh)

/-- The image the relocation loop starts from: the mapped sections with the text's PC-relative
    calls tagged, except in the slots the table `relS` relocates. -/
def taggedImage (elf : ByteArray) (textSh relS : ElfShdr) (ro : Array ElfShdr) :
    Except String (ByteArray × Bool) :=
  tagLegacyInternalCallsWithFlag (sectionImage elf (sortRo ro) (shRelBase textSh) textSh.shSize)
    (shRelBase textSh - imageBase ro textSh) textSh.shSize
    (rel32Slots elf relS.shOffset (relS.shSize / 16) (shRelBase textSh)
      (shRelBase textSh + textSh.shSize) (textSh.shSize / 8)) true

/-- When a file with a `.rel.dyn` section `relS` is accepted, the relocation loop ran over all of
    that table, from the tagged image, and accepted it. -/
theorem loadRelocatedElf_relocs_ok {elf : ByteArray} {rel : RelocatedElf}
    (h : loadRelocatedElf elf = .ok rel) (hpath : SectionPath elf)
    {all : Array ElfShdr} {textSh relS : ElfShdr} {ds dstr st : Option ElfShdr}
    {ro : Array ElfShdr}
    (hscan : sectionScan elf = .ok (all, some textSh, ds, dstr, st, some relS, ro)) :
    ∃ symOff? strRange? img tagged res,
      (∀ s, ds = some s → symOff? = some s.shOffset) ∧
      taggedImage elf textSh relS ro = .ok (img, tagged) ∧
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh (sortRo ro)
        (imageBase ro textSh) (shRelBase textSh) (shRelBase textSh + textSh.shSize) relS.shOffset
        (relS.shSize / 16) 0 img 0 = .ok res := by
  unfold loadRelocatedElf at h
  obtain ⟨h1, h⟩ := peel_guard h
  obtain ⟨h2, h⟩ := peel_guard h
  obtain ⟨h3, h⟩ := peel_guard h
  obtain ⟨h4, h⟩ := peel_guard h
  obtain ⟨h5, h⟩ := peel_guard h
  rcases ite_eq_cases h with ⟨hp, h⟩ | ⟨hp, h⟩
  · obtain ⟨hab, h⟩ := peel_guard h
    obtain ⟨hty, h⟩ := peel_guard h
    obtain ⟨h6, h⟩ := peel_guard h
    obtain ⟨h7, h⟩ := peel_guard h
    obtain ⟨secs, hsecs, h⟩ := bind_eq_ok h
    have heq : secs = (all, some textSh, ds, dstr, st, some relS, ro) :=
      Except.ok.inj ((show sectionScan elf = .ok secs from hsecs).symm.trans hscan)
    subst heq
    obtain ⟨htext, h⟩ := peel_guard h
    obtain ⟨hro, h⟩ := peel_guard h
    obtain ⟨tag, htag, h⟩ := bind_eq_ok h
    obtain ⟨img, tagged⟩ := tag
    obtain ⟨res, hres, h⟩ := bind_eq_ok h
    exact ⟨_, _, img, tagged, res, fun s hs => by subst hs; rfl, htag, hres⟩
  · exact absurd ((sectionPath_iff elf).mpr hpath) hp

/-- An `R_BPF_64_32` in `.rel.dyn` through a function symbol of `.dynsym` (`STT_FUNC`, non-zero
    `st_value`) whose value lies outside `.text` is refused; it never becomes a syscall. -/
theorem loadRelocatedElf_function_outside_text (elf : ByteArray) (hpath : SectionPath elf)
    {all : Array ElfShdr} {textSh symS relS : ElfShdr} {dstr st : Option ElfShdr}
    {ro : Array ElfShdr}
    (hscan : sectionScan elf = .ok (all, some textSh, some symS, dstr, st, some relS, ro))
    (n : Nat) (hn : n < relS.shSize / 16)
    (ht : (Rel.read elf (relS.shOffset + n * 16)).rType = R_BPF_64_32)
    (hf : (Sym.read elf (symS.shOffset +
      (Rel.read elf (relS.shOffset + n * 16)).rSym * 24)).isFunction = true)
    (hout : ¬ InText (shRelBase textSh) textSh.shSize (Sym.read elf (symS.shOffset +
      (Rel.read elf (relS.shOffset + n * 16)).rSym * 24)).stValue) :
    ∃ e, loadRelocatedElf elf = .error e :=
  error_of_not_ok fun _ hok => by
    obtain ⟨symOff?, strRange?, img, tagged, ⟨out, cnt⟩, hsym, -, hloop⟩ :=
      loadRelocatedElf_relocs_ok hok hpath hscan
    have he := relocateSections_entries_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop n (Nat.zero_le _)
      (by omega)
    rcases he with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨symBase, hb, -, hin⟩, -⟩
    · exact absurd (ht.symm.trans h) (by decide)
    · exact absurd (ht.symm.trans h) (by decide)
    · exact absurd (ht.symm.trans h) (by decide)
    · rw [hsym symS rfl] at hb
      cases hb
      exact hout (hin hf).2

/-- An `R_BPF_64_RELATIVE` in `.rel.dyn` that targets `.text`, where the image holds the 64-bit
    immediate 0 and no earlier entry patches those bytes, is refused. -/
theorem loadRelocatedElf_relative_va_zero (elf : ByteArray) (hpath : SectionPath elf)
    {all : Array ElfShdr} {textSh relS : ElfShdr} {ds dstr st : Option ElfShdr}
    {ro : Array ElfShdr} {img : ByteArray} {tagged : Bool}
    (hscan : sectionScan elf = .ok (all, some textSh, ds, dstr, st, some relS, ro))
    (himg : taggedImage elf textSh relS ro = .ok (img, tagged))
    (n : Nat) (hn : n < relS.shSize / 16)
    (ht : (Rel.read elf (relS.shOffset + n * 16)).rType = R_BPF_64_RELATIVE)
    (hlo : shRelBase textSh ≤ (Rel.read elf (relS.shOffset + n * 16)).rOffset)
    (hhi : (Rel.read elf (relS.shOffset + n * 16)).rOffset < shRelBase textSh + textSh.shSize)
    (hzero : lddwImm img
      ((Rel.read elf (relS.shOffset + n * 16)).rOffset - imageBase ro textSh) = 0)
    (hfirst : ∀ m, m < n →
      (Rel.read elf (relS.shOffset + m * 16)).rOffset - imageBase ro textSh + 16 ≤
        (Rel.read elf (relS.shOffset + n * 16)).rOffset - imageBase ro textSh ∨
      (Rel.read elf (relS.shOffset + n * 16)).rOffset - imageBase ro textSh + 16 ≤
        (Rel.read elf (relS.shOffset + m * 16)).rOffset - imageBase ro textSh) :
    ∃ e, loadRelocatedElf elf = .error e :=
  error_of_not_ok fun _ hok => by
    obtain ⟨_, _, img', tagged', res, -, htag, hloop⟩ := loadRelocatedElf_relocs_ok hok hpath hscan
    cases htag.symm.trans himg
    exact relocateSections_relative_va_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop n (Nat.zero_le _)
      (by omega) ht hlo hhi (fun m _ hm => hfirst m hm) hzero

/-- The segment path refuses a text `R_BPF_64_RELATIVE` whose 64-bit immediate is 0. -/
theorem relocateSegments_relative_va_zero (elf : ByteArray) (tvaddr : UInt64) (dynTbl : DynTable)
    (tb rb : Nat) (strRange? : Option (Nat × Nat)) (d k i : Nat) (text rodata : ByteArray)
    (rr : Bool) (cnt : Nat)
    (ht : (Rel.read elf (d + i * 16)).rType = R_BPF_64_RELATIVE)
    (hlo : tb ≤ (Rel.read elf (d + i * 16)).rOffset)
    (hhi : (Rel.read elf (d + i * 16)).rOffset < tb + text.size)
    (hzero : lddwImm text ((Rel.read elf (d + i * 16)).rOffset - tb) = 0) :
    ∃ e, loadRelocatedElf.relocateSegments elf tvaddr dynTbl tb rb strRange? d (k + 1) i text rodata
      rr cnt = .error e :=
  error_of_not_ok fun _ h => by
    unfold loadRelocatedElf.relocateSegments loadRelocatedElf.relocateSegments.go at h
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨-, h⟩
    · exact absurd ((beq_iff_eq.mp hc).symm.trans ht) (by decide)
    rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hc, h⟩
    · rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨-, h⟩
      · exact absurd ((beq_iff_eq.mp hc).symm.trans ht) (by decide)
      rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hc, h⟩
      · obtain ⟨-, h⟩ := peel_guard h
        obtain ⟨hz, h⟩ := peel_guard h
        exact hz (beq_iff_eq.mpr hzero)
      · exact hc (beq_iff_eq.mpr ht)
    · exact hc (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩)

/-- The segment path refuses an `R_BPF_64_32` through a function symbol whose value lies in the
    text at neither its mapped nor its unrebased address. -/
theorem relocateSegments_function_outside_text (elf : ByteArray) (tvaddr : UInt64)
    (dynTbl : DynTable) (tb rb : Nat) (strRange? : Option (Nat × Nat)) (d k i symBase : Nat)
    (text rodata : ByteArray) (rr : Bool) (cnt : Nat)
    (hsym : dynTbl.dtSymtab = some symBase)
    (ht : (Rel.read elf (d + i * 16)).rType = R_BPF_64_32)
    (hf : (Sym.read elf (symBase + (Rel.read elf (d + i * 16)).rSym * 24)).isFunction = true)
    (hout : ∀ base, base = tvaddr ∨
        base = (if tvaddr ≥ 0x100000000 then tvaddr - 0x100000000 else tvaddr) →
      ¬ (base ≤ (Sym.read elf (symBase + (Rel.read elf (d + i * 16)).rSym * 24)).stValue ∧
         (Sym.read elf (symBase + (Rel.read elf (d + i * 16)).rSym * 24)).stValue <
           satAddU64 base text.size.toUInt64)) :
    ∃ e, loadRelocatedElf.relocateSegments elf tvaddr dynTbl tb rb strRange? d (k + 1) i text rodata
      rr cnt = .error e :=
  error_of_not_ok fun _ h => by
    obtain ⟨dtRel, dtRelSz, dtSymtab, dtStrtab, dtStrsz⟩ := dynTbl
    have hsym : dtSymtab = some symBase := hsym
    subst hsym
    unfold loadRelocatedElf.relocateSegments loadRelocatedElf.relocateSegments.go at h
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨-, h⟩
    · exact absurd ((beq_iff_eq.mp hc).symm.trans ht) (by decide)
    rcases ite_eq_cases h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨-, h⟩
      · exact absurd ((beq_iff_eq.mp hc).symm.trans ht) (by decide)
      rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨-, h⟩
      · exact absurd ((beq_iff_eq.mp hc).symm.trans ht) (by decide)
      rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hc, h⟩
      · rcases strRange? with _ | ⟨strBase, strEnd⟩
        · exact (throw_bind_ne_ok h).elim
        obtain ⟨-, h⟩ := peel_guard h
        rcases ite_eq_cases h with ⟨-, h⟩ | ⟨hc, h⟩
        · obtain ⟨hin, h⟩ := peel_guard h
          have hin := not_bnot_true hin
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
          rcases hin with hin | hin
          · exact hout _ (.inl rfl) hin
          · exact hout _ (.inr rfl) hin
        · exact hc hf
      · exact hc (beq_iff_eq.mpr ht)
    · rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨-, h⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact absurd (hc.1.1.symm.trans ht) (by decide)
      · exact (throw_bind_ne_ok h).elim

#trjitt_verify_axioms relocateSections_size
#trjitt_verify_axioms loadRelocatedElf_wf
#trjitt_verify_axioms loadRelocatedElf_truncated
#trjitt_verify_axioms loadRelocatedElf_bad_magic
#trjitt_verify_axioms loadRelocatedElf_not_elf64_le
#trjitt_verify_axioms loadRelocatedElf_bad_machine
#trjitt_verify_axioms loadRelocatedElf_bad_flags
#trjitt_verify_axioms loadRelocatedElf_bad_section_table
#trjitt_verify_axioms loadRelocatedElf_bad_program_table
#trjitt_verify_axioms loadRelocatedElf_bad_osabi
#trjitt_verify_axioms loadRelocatedElf_bad_type
#trjitt_verify_axioms readSections_step
#trjitt_verify_axioms loadRelocatedElf_scan_ok
#trjitt_verify_axioms loadRelocatedElf_section_table_wf
#trjitt_verify_axioms loadRelocatedElf_section_oob
#trjitt_verify_axioms loadRelocatedElf_no_text
#trjitt_verify_axioms loadRelocatedElf_two_texts
#trjitt_verify_axioms loadRelocatedElf_writable_section
#trjitt_verify_axioms relocateSections_step
#trjitt_verify_axioms relocateSections_relative_va_zero
#trjitt_verify_axioms loadRelocatedElf_relocs_ok
#trjitt_verify_axioms loadRelocatedElf_function_outside_text
#trjitt_verify_axioms loadRelocatedElf_relative_va_zero
#trjitt_verify_axioms relocateSegments_function_outside_text
#trjitt_verify_axioms relocateSegments_relative_va_zero
#trjitt_verify_axioms relocateSegments_sizes
#trjitt_verify_axioms loadRelocatedElf_sizes
#trjitt_verify_axioms mappedRange_in_image
#trjitt_verify_axioms relocateSections_frame
#trjitt_verify_axioms relocateSections_entries_ok

end Trjitt.ElfReloc
