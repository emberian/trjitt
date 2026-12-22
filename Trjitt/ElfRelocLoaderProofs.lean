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

set_option hygiene false in
macro "reloc_ih" : tactic => `(tactic|
  first
  | exact (throw_ne_ok h).elim
  | exact (throw_bind_ne_ok h).elim
  | exact ih _ _ _ _ _ h
  | (have hs := ih _ _ _ _ _ h; rw [applyReloc_preserves_size] at hs; exact hs)
  | (obtain ⟨_, _, h⟩ := bind_eq_ok h
     first
     | exact ih _ _ _ _ _ h
     | (have hs := ih _ _ _ _ _ h; rw [applyReloc_preserves_size] at hs; exact hs)))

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
    unfold loadRelocatedElf.relocateSections at h
    have := ok_inj h
    rw [← (Prod.mk.inj this).1]
  | succ k ih =>
    intro i rodata cnt out cnt' h
    unfold loadRelocatedElf.relocateSections at h
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
    · reloc_ih
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
    · cases symOff? with
      | none => reloc_ih
      | some symBase =>
        obtain ⟨_, h⟩ := peel_guard h
        obtain ⟨_, h⟩ := peel_guard h
        reloc_ih
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
    · rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · obtain ⟨_, h⟩ := peel_guard h
        reloc_ih
      rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · reloc_ih
      rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · reloc_ih
      · reloc_ih
    rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
    · cases symOff? with
      | none => reloc_ih
      | some symBase =>
        cases strRange? with
        | none => reloc_ih
        | some sr =>
          obtain ⟨strBase, strEnd⟩ := sr
          obtain ⟨_, h⟩ := peel_guard h
          obtain ⟨_, h⟩ := peel_guard h
          rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
          · obtain ⟨_, h⟩ := peel_guard h
            obtain ⟨_, h⟩ := peel_guard h
            reloc_ih
          · reloc_ih
    · reloc_ih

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

theorem loadRelocatedElf_bad_section_table (elf : ByteArray) (hk : HeaderOk elf)
    (hpath : SectionPath elf)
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

/-! ## Every section the loader walks lies in the file -/

/-- Section header `j` of a table at `shoff` with entries of `shentsize` bytes is `SHT_NOBITS`
    or its `[sh_offset, sh_offset + sh_size)` lies inside the file. -/
def SecInFile (elf : ByteArray) (shoff shentsize j : Nat) : Prop :=
  readU32LE elf (shoff + j * shentsize + 4) = 8 ∨
  (readU64LE elf (shoff + j * shentsize + 24)).toNat +
    (readU64LE elf (shoff + j * shentsize + 32)).toNat ≤ elf.size

theorem readSections_in_file (elf : ByteArray) (shoff shentsize sb se : Nat) :
    ∀ (fuel i : Nat) (all : Array ElfShdr) (t ds dstr st rd : Option ElfShdr)
      (ro : Array ElfShdr) (res : Array ElfShdr × Option ElfShdr × Option ElfShdr ×
        Option ElfShdr × Option ElfShdr × Option ElfShdr × Array ElfShdr),
      loadRelocatedElf.readSections elf shoff shentsize sb se fuel i all t ds dstr st rd ro =
        .ok res →
      ∀ j, i ≤ j → j < i + fuel → SecInFile elf shoff shentsize j := by
  intro fuel
  induction fuel with
  | zero => intro i all t ds dstr st rd ro res h j h1 h2; omega
  | succ k ih =>
    intro i all t ds dstr st rd ro res h j h1 h2
    unfold loadRelocatedElf.readSections at h
    obtain ⟨hg, h⟩ := peel_guard h
    by_cases hji : j = i
    · subst hji
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and,
        Nat.not_lt] at hg
      unfold SecInFile
      by_cases h8 : readU32LE elf (shoff + j * shentsize + 4) = 8
      · exact .inl h8
      · exact .inr (by have := hg h8; omega)
    · have hrest : ∀ all' t' ds' dstr' st' rd' ro',
          loadRelocatedElf.readSections elf shoff shentsize sb se k (i + 1) all' t' ds' dstr' st' rd' ro'
            = .ok res → SecInFile elf shoff shentsize j :=
        fun _ _ _ _ _ _ _ h' => ih _ _ _ _ _ _ _ _ _ h' j (by omega) (by omega)
      repeat' first
        | exact hrest _ _ _ _ _ _ _ h
        | (rcases ite_eq_cases h with ⟨_, h⟩ | ⟨_, h⟩)

/-- On the section path the section header table lies in the file, names a string table,
    and every header in it is `SHT_NOBITS` or lies in the file. -/
theorem loadRelocatedElf_section_table_wf {elf : ByteArray} {rel : RelocatedElf}
    (h : loadRelocatedElf elf = .ok rel) (hpath : SectionPath elf) :
    64 ≤ eShentsize elf ∧ eShoff elf + eShnum elf * eShentsize elf ≤ elf.size ∧
    eShstrndx elf < eShnum elf ∧
    ∀ j, j < eShnum elf → SecInFile elf (eShoff elf) (eShentsize elf) j := by
  unfold loadRelocatedElf at h
  obtain ⟨h1, h⟩ := peel_guard h
  obtain ⟨h2, h⟩ := peel_guard h
  obtain ⟨h3, h⟩ := peel_guard h
  obtain ⟨h4, h⟩ := peel_guard h
  obtain ⟨h5, h⟩ := peel_guard h
  rcases ite_eq_cases h with ⟨hp, h⟩ | ⟨hp, h⟩
  · obtain ⟨h6, h⟩ := peel_guard h
    obtain ⟨h7, h⟩ := peel_guard h
    obtain ⟨secs, hsecs, h⟩ := bind_eq_ok h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at h6
    refine ⟨h6.1.1, h6.1.2, h6.2, fun j hj => ?_⟩
    exact readSections_in_file _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsecs j (Nat.zero_le _)
      (by have : j < (readU16LE elf 60).toNat := hj; omega)
  · exact absurd ((sectionPath_iff elf).mpr hpath) hp

/-! ## Resource bound: the mapped image is never longer than the file -/

theorem runtimeCallEncoding_go_size (text orig : ByteArray) (textOff : Nat) :
    ∀ (rem pc : Nat) (out : ByteArray),
      (runtimeCallEncoding.go text orig textOff rem pc out).size = out.size := by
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

theorem runtimeCallEncoding_size (text orig img : ByteArray) (textOff : Nat) :
    (runtimeCallEncoding text orig img textOff).size = img.size :=
  runtimeCallEncoding_go_size text orig textOff _ _ _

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
      unfold loadRelocatedElf.relocateSegments at h
      have := ok_inj h
      subst this
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro i text rodata rr cnt res h
      unfold loadRelocatedElf.relocateSegments at h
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
  · obtain ⟨h6, h⟩ := peel_guard h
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
      show (runtimeCallEncoding _ _ _ _).size ≤ elf.size
      rw [runtimeCallEncoding_size]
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

/-! ## Read-only separation: relocation writes only inside the entries' target windows -/

/-- The byte offset patch `p` is applied at. -/
def RelocPatch.off : RelocPatch → Nat
  | .bpf64_64 o _ | .bpf64_relativeText o | .bpf64_relativeData o
  | .bpf64_32_internal o _ | .bpf64_32_syscall o _ => o

theorem applyReloc_frame_window (buf : ByteArray) (p : RelocPatch) (j : Nat)
    (h : ¬ (p.off ≤ j ∧ j < p.off + 16)) : (applyReloc buf p).get! j = buf.get! j := by
  refine applyReloc_frame buf p j ?_
  cases p <;> simp only [RelocPatch.writes, RelocPatch.off] at h ⊢ <;> omega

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
  rcases symOff? with _ | symBase <;> rcases strRange? with _ | ⟨strBase, strEnd⟩ <;>
  · intro fuel
    induction fuel with
    | zero =>
      intro i rodata cnt out cnt' h j hj
      unfold loadRelocatedElf.relocateSections at h
      rw [← (Prod.mk.inj (ok_inj h)).1]
    | succ k ih =>
      intro i rodata cnt out cnt' h j hj
      have hwin := hj i (Nat.le_refl _) (by omega)
      have hrest : ∀ n, i + 1 ≤ n → n < i + 1 + k →
          ¬ ((readU64LE elf (d + n * 16)).toNat - a ≤ j ∧
              j < (readU64LE elf (d + n * 16)).toNat - a + 16) :=
        fun n h1 h2 => hj n (by omega) (by omega)
      unfold loadRelocatedElf.relocateSections at h
      repeat' first
        | exact (throw_ne_ok h).elim
        | exact (throw_bind_ne_ok h).elim
        | (have hs := ih _ _ _ _ _ h j hrest
           first
           | exact hs
           | exact hs.trans (applyReloc_frame_window _ _ j (by exact hwin)))
        | (obtain ⟨_, h⟩ := peel_guard h)
        | (rcases ite_eq_cases h with ⟨_, h⟩ | ⟨_, h⟩)
        | (obtain ⟨_, _, h⟩ := bind_eq_ok h)

/-! ## Every relocation entry the section path accepts is well formed -/

/-- What the section path demands of the relocation entry at file offset `p`: a supported
    type, an in-file symbol where one is read, and a target the mapped sections contain
    (a data `R_BPF_64_RELATIVE` may instead miss every mapped section while inside the file). -/
def RelocEntryOk (elf : ByteArray) (symOff? : Option Nat) (strRange? : Option (Nat × Nat))
    (sortedRo : Array ElfShdr) (tb te p : Nat) : Prop :=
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
    (∃ symBase, symOff? = some symBase ∧ symBase + (Rel.read elf p).rSym * 24 + 24 ≤ elf.size) ∧
    strRange?.isSome = true ∧
    mappedRange sortedRo tb te (Rel.read elf p).rOffset 8 = true)

theorem not_bnot_true {x : Bool} (h : ¬ (!x) = true) : x = true := by
  cases x <;> simp at h ⊢

theorem relocateSections_entries_ok (elf : ByteArray) (symOff? : Option Nat)
    (strRange? : Option (Nat × Nat)) (textSh : ElfShdr) (sortedRo : Array ElfShdr)
    (a b c d : Nat) :
    ∀ (fuel i : Nat) (rodata : ByteArray) (cnt : Nat) (out : ByteArray) (cnt' : Nat),
      loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
        fuel i rodata cnt = .ok (out, cnt') →
      ∀ n, i ≤ n → n < i + fuel → RelocEntryOk elf symOff? strRange? sortedRo b c (d + n * 16) := by
  intro fuel
  induction fuel with
  | zero => intro i rodata cnt out cnt' h n h1 h2; omega
  | succ k ih =>
    intro i rodata cnt out cnt' h n h1 h2
    by_cases hn : n = i
    · subst hn
      unfold loadRelocatedElf.relocateSections at h
      rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · exact .inl (beq_iff_eq.mp hc)
      rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · refine .inr (.inl ⟨beq_iff_eq.mp hc, ?_⟩)
        cases symOff? with
        | none => exact (throw_bind_ne_ok h).elim
        | some symBase =>
          obtain ⟨g1, h⟩ := peel_guard h
          obtain ⟨g2, h⟩ := peel_guard h
          exact ⟨⟨symBase, rfl, Nat.le_of_not_lt g1⟩, not_bnot_true g2⟩
      rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · refine .inr (.inr (.inl ⟨beq_iff_eq.mp hc, ?_⟩))
        rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
        · obtain ⟨g1, h⟩ := peel_guard h
          exact .inl (not_bnot_true g1)
        rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
        · exact .inr (.inl hc)
        rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
        · exact (throw_bind_ne_ok h).elim
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Bool.not_eq_true] at hc
          exact .inr (.inr ⟨hc.1, hc.2⟩)
      rcases ite_eq_cases h with ⟨hc, h⟩ | ⟨hc, h⟩
      · refine .inr (.inr (.inr ⟨beq_iff_eq.mp hc, ?_⟩))
        cases symOff? with
        | none => exact (throw_bind_ne_ok h).elim
        | some symBase =>
          cases strRange? with
          | none => exact (throw_bind_ne_ok h).elim
          | some sr =>
            obtain ⟨strBase, strEnd⟩ := sr
            obtain ⟨g1, h⟩ := peel_guard h
            obtain ⟨g2, h⟩ := peel_guard h
            exact ⟨⟨symBase, rfl, Nat.le_of_not_lt g1⟩, rfl, not_bnot_true g2⟩
      · exact (throw_bind_ne_ok h).elim
    · have hrest : ∀ rodata' cnt2,
          loadRelocatedElf.relocateSections elf symOff? strRange? textSh sortedRo a b c d
            k (i + 1) rodata' cnt2 = .ok (out, cnt') →
          RelocEntryOk elf symOff? strRange? sortedRo b c (d + n * 16) :=
        fun _ _ h' => ih _ _ _ _ _ h' n (by omega) (by omega)
      unfold loadRelocatedElf.relocateSections at h
      rcases symOff? with _ | symBase <;> rcases strRange? with _ | ⟨strBase, strEnd⟩ <;>
      repeat' first
        | exact (throw_ne_ok h).elim
        | exact (throw_bind_ne_ok h).elim
        | exact hrest _ _ h
        | (obtain ⟨_, h⟩ := peel_guard h)
        | (rcases ite_eq_cases h with ⟨_, h⟩ | ⟨_, h⟩)
        | (obtain ⟨_, _, h⟩ := bind_eq_ok h)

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

#trjitt_verify_axioms relocateSections_size
#trjitt_verify_axioms loadRelocatedElf_wf
#trjitt_verify_axioms loadRelocatedElf_truncated
#trjitt_verify_axioms loadRelocatedElf_bad_magic
#trjitt_verify_axioms loadRelocatedElf_not_elf64_le
#trjitt_verify_axioms loadRelocatedElf_bad_machine
#trjitt_verify_axioms loadRelocatedElf_bad_flags
#trjitt_verify_axioms loadRelocatedElf_bad_section_table
#trjitt_verify_axioms loadRelocatedElf_bad_program_table
#trjitt_verify_axioms readSections_in_file
#trjitt_verify_axioms loadRelocatedElf_section_table_wf
#trjitt_verify_axioms relocateSegments_sizes
#trjitt_verify_axioms loadRelocatedElf_sizes
#trjitt_verify_axioms mappedRange_in_image
#trjitt_verify_axioms relocateSections_frame
#trjitt_verify_axioms relocateSections_entries_ok

end Trjitt.ElfReloc
