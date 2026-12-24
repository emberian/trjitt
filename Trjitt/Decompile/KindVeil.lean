-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeStep

/-!
# Calls that may look at anything

A call into another program looks at much of the caller's memory, and nobody says where. The code's memory differs from the program's in the code's own
words. `veiled` puts zeros there for the time of the call. The program has zeros there too (`QRel.blank`), so the handler finds exactly the program's memory
(`veil_rel`), and what it leaves is what it would leave for the program (`veil_after`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

theorem own_any {own : List (Nat × Nat)} {x : Nat} : (own.any fun r => decide (r.1 ≤ x ∧ x < r.2)) = true ↔ InStale own x := by
  simp only [List.any_eq_true, decide_eq_true_eq, InStale]

theorem get_ofFn {n : Nat} (f : Fin n → UInt8) {i : Nat} (hi : i < n) : (ByteArray.mk (Array.ofFn f)).get! i = f ⟨i, hi⟩ := by
  show (Array.ofFn f)[i]! = _
  rw [getElem!_pos _ i (by simpa using hi)]; simp

section
variable {own : List (Nat × Nat)} {old new m : GuestMem}

theorem cover_other {ix : RIx} (h : ix ≠ .flat .stack) : regionAt (coverMem own old new) ix = regionAt new ix := by
  cases ix with
  | ext i => rfl
  | flat r => cases r <;> first | rfl | exact absurd rfl h

theorem cover_lay : SameLay (coverMem own old new) new := by
  refine ⟨rfl, fun ix => ?_⟩
  by_cases h : ix = .flat .stack
  · subst h
    refine ⟨rfl, ?_, rfl⟩
    show (Array.ofFn _).size = _
    simp; rfl
  · rw [cover_other h]; exact ⟨rfl, rfl, rfl⟩

theorem cover_byte {i : Nat} (hi : i < new.stack.data.size) :
    (coverMem own old new).stack.data.get! i = if (own.any fun r => decide (r.1 ≤ 0x200000000 + i ∧ 0x200000000 + i < r.2)) = true then old.stack.data.get! i else new.stack.data.get! i := get_ofFn _ hi

theorem blank_other {ix : RIx} (h : ix ≠ .flat .stack) : regionAt (blankMem own m) ix = regionAt m ix := by
  cases ix with
  | ext i => rfl
  | flat r => cases r <;> first | rfl | exact absurd rfl h

theorem blank_lay : SameLay (blankMem own m) m := by
  refine ⟨rfl, fun ix => ?_⟩
  by_cases h : ix = .flat .stack
  · subst h
    refine ⟨rfl, ?_, rfl⟩
    show (Array.ofFn _).size = _
    simp; rfl
  · rw [blank_other h]; exact ⟨rfl, rfl, rfl⟩

theorem blank_byte {i : Nat} (hi : i < m.stack.data.size) :
    (blankMem own m).stack.data.get! i = if (own.any fun r => decide (r.1 ≤ 0x200000000 + i ∧ 0x200000000 + i < r.2)) = true then 0 else m.stack.data.get! i := get_ofFn _ hi

end

section
variable {L : Lims} {own : List (Nat × Nat)}

/-- The code's own words are on the stack. -/
theorem own_stack {m : GuestMem} (hW : World L m) (ho : own.all (fun r => decide (0x200000000 ≤ r.1 ∧ r.2 ≤ 0x200000000 + L.stack)) = true) {ix : RIx} {i : Nat}
    (hi : i < (regionAt m ix).data.size) (hx : InStale own ((regionAt m ix).vaddr.toNat + i)) : ix = .flat .stack := by
  obtain ⟨r, hr, h1, h2⟩ := hx
  have := (List.all_eq_true.mp ho) r hr
  rw [decide_eq_true_eq] at this
  apply Classical.byContradiction
  intro hne
  have hs : m.stack.vaddr.toNat = 0x200000000 := by rw [hW.stack.1]; rfl
  have b := hW.stack.2.1
  refine hW.apart ix (.flat .stack) i ((regionAt m ix).vaddr.toNat + i - 0x200000000) hne hi (by show _ < m.stack.data.size; omega) ?_
  show _ = m.stack.vaddr.toNat + _
  omega

theorem stack_at {m : GuestMem} (hW : World L m) (i : Nat) : (regionAt m (.flat .stack)).vaddr.toNat + i = 0x200000000 + i := by
  show m.stack.vaddr.toNat + i = _; rw [hW.stack.1]; rfl

/-- **What the handler finds is the program's memory.** `q`: the code's memory, `m`: the program's, as the graph has it. -/
theorem veil_rel {S : Nat → Prop} {q m : GuestMem} (hW : World L q) (ho : own.all (fun r => decide (0x200000000 ≤ r.1 ∧ r.2 ≤ 0x200000000 + L.stack)) = true) (hM : MemRel S q m)
    (hS : ∀ x, S x → InStale own x) (hz : ∀ x, InStale own x → ZeroAt m x) : MemRel (fun _ => False) m (blankMem own q) := by
  refine ⟨hM.lay.symm.trans blank_lay.symm, fun ix i hi _ => ?_⟩
  have e := hM.lay.reg ix
  have hi' : i < (regionAt q ix).data.size := by rw [e.2.1]; exact hi
  by_cases hs : ix = .flat .stack
  · subst hs
    show _ = (blankMem own q).stack.data.get! i
    rw [blank_byte hi']
    split
    · rename_i h
      exact hz _ (own_any.mp h) (.flat .stack) i hi (by rw [← e.1]; exact stack_at hW i)
    · rename_i h
      refine (hM.byte (.flat .stack) i hi' fun hx => h (own_any.mpr ?_)).symm
      rw [← stack_at hW i]; exact hS _ hx
  · rw [blank_other hs]
    exact (hM.byte ix i hi' fun hx => hs (own_stack hW ho hi' (hS _ hx))).symm

/-- **What the call leaves** in the code's memory, but for its own words: `g` on what it found, `gg` on the program's memory. `W`: what it writes. -/
theorem veil_after {S W : Nat → Prop} {q m g gg : GuestMem} (hW : World L q) (hM : MemRel S q m)
    (hO : ∀ x, W x → ¬ InStale own x) (h1 : MemRel (fun _ => False) gg g) (h2 : MemRel W gg m) (h3 : MemRel W g (blankMem own q)) :
    MemRel S (coverMem own q g) gg ∧ MemRel W (coverMem own q g) q := by
  have lg : SameLay g q := h3.lay.trans blank_lay
  refine ⟨⟨cover_lay.trans h1.lay.symm, fun ix i hi hs => ?_⟩, ⟨cover_lay.trans lg, fun ix i hi hs => ?_⟩⟩
  all_goals
    have ec := (cover_lay (own := own) (old := q) (new := g)).reg ix
    have eg := lg.reg ix
    have ig : i < (regionAt g ix).data.size := by rw [← ec.2.1]; exact hi
    have iq : i < (regionAt q ix).data.size := by rw [← eg.2.1]; exact ig
    have aq : (regionAt (coverMem own q g) ix).vaddr.toNat + i = (regionAt q ix).vaddr.toNat + i := by rw [ec.1, eg.1]
    rw [aq] at hs
  · have egg := h1.lay.reg ix
    have igg : i < (regionAt gg ix).data.size := by rw [egg.2.1]; exact ig
    have fromg : (regionAt g ix).data.get! i = (regionAt gg ix).data.get! i := (h1.byte ix i igg (fun h => h)).symm
    by_cases hx : ix = .flat .stack
    · subst hx
      show (coverMem own q g).stack.data.get! i = _
      rw [cover_byte ig]
      split
      · rename_i h
        have hin := own_any.mp h
        have a1 : (regionAt gg (.flat .stack)).vaddr.toNat + i = 0x200000000 + i := by rw [egg.1, eg.1]; exact stack_at hW i
        rw [h2.byte (.flat .stack) i igg (fun hw => hO _ hw (by rw [a1]; exact hin))]
        exact hM.byte (.flat .stack) i iq hs
      · exact fromg
    · rw [cover_other hx]; exact fromg
  · have eb := (blank_lay (own := own) (m := q)).reg ix
    have fromb : (regionAt g ix).data.get! i = (regionAt (blankMem own q) ix).data.get! i := h3.byte ix i ig (by rw [eg.1]; exact hs)
    by_cases hx : ix = .flat .stack
    · subst hx
      show (coverMem own q g).stack.data.get! i = q.stack.data.get! i
      rw [cover_byte ig]
      split
      · rfl
      · rename_i h
        have e2 : g.stack.data.get! i = (blankMem own q).stack.data.get! i := fromb
        rw [e2, blank_byte iq, ite_eq_right h]
    · rw [cover_other hx, fromb, blank_other hx]

end
end Trjitt.Decompile.Kind
