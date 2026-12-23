-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.KindRel
import Trjitt.Decompile.Memory

/-!
# One instruction, and the graph's operation for it

`StepAlu`, `StepLoad`, `StepStore`: what `kstep` accepts as settled, or as the node's next operation, is what the instruction
does. The program's state goes on as the certificate's does, and the graph's values and memory with it.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-! ## Arithmetic -/

theorem fold_sound {ver : Version} {w32 imm : Bool} {op : AluOp} {a b x : Vl} {n : Nat} (ρ : Vals) (h : fold ver w32 imm op a b = some x)
    (ha : a.ok n = true) (hb : b.ok n = true) : x.ok n = true ∧ aluV ver w32 imm op (a.ev ρ) (b.ev ρ) = some (x.ev ρ) := by
  unfold fold at h
  split at h
  · cases h; exact ⟨hb, by cases imm <;> simp [aluV, evalAlu64]⟩
  · cases h; exact ⟨rfl, by simp [aluV, evalAlu64, Vl.ev]⟩
  · cases h; exact ⟨ha, by simp [aluV, evalAlu64, Vl.ev, UInt64.add_assoc]⟩
  · cases h
    refine ⟨hb, ?_⟩
    simp only [aluV, Bool.false_eq_true, ↓reduceIte, evalAlu64, Vl.ev]
    congr 1
    rw [UInt64.add_comm, UInt64.add_assoc]
  · rename_i a b
    rw [Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨rfl, hy⟩
  · cases h

/-- What was known stays known when variables are added. -/
def Grows (ρ ρ' : Vals) : Prop := ∀ x : Vl, x.ok ρ.size = true → x.ok ρ'.size = true ∧ x.ev ρ' = x.ev ρ

theorem Grows.refl (ρ : Vals) : Grows ρ ρ := fun _ h => ⟨h, rfl⟩
theorem Grows.push (ρ : Vals) (z : UInt64) : Grows ρ (ρ.push z) := fun _ h => ⟨Vl.ok_mono h (by simp), Vl.ev_push h z⟩

theorem stepAlu_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w32 imm : Bool} {op : AluOp} {d : Reg} {a b : Option Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem} {res : Res}
    (hd : d.toNat < 10) (hs : stepAlu ver σ w32 imm op d a b t = some (σ', t')) (ht : gtree ver t ρ m = some res) (hn : ρ.size = σ.n) :
    ∃ ρ', gtree ver t' ρ' m = some res ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
      ∀ p x y, Is ρ a x → Is ρ b y → KRel L σ ρ m p → ∃ v, aluV ver w32 imm op x y = some v ∧ KRel L σ' ρ' m (p.setReg d v) := by
  unfold stepAlu at hs
  split at hs
  · rename_i a b
    split at hs
    · rename_i v hf
      cases hs
      refine ⟨ρ, ht, hn, rfl, .refl ρ, fun p x y ha hb hr => ?_⟩
      obtain ⟨ha1, ha2⟩ := ha a rfl
      obtain ⟨hb1, hb2⟩ := hb b rfl
      obtain ⟨h1, h2⟩ := fold_sound ρ hf ha1 hb1
      exact ⟨v.ev ρ, by rw [ha2, hb2, h2], hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨h1, rfl⟩)⟩
    · split at hs
      · rename_i w32' imm' op' a' b' t''
        split at hs
        · rename_i hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
          cases hs
          simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
          obtain ⟨q, ⟨z, hz, rfl⟩, ht⟩ := ht
          refine ⟨ρ.push z, ht, by simp [KSt.def, hn], rfl, .push ρ z, fun p x y ha hb hr => ?_⟩
          obtain ⟨ha1, ha2⟩ := ha a rfl
          obtain ⟨hb1, hb2⟩ := hb b rfl
          exact ⟨z, by rw [ha2, hb2, hz], hr.defReg (by omega) z⟩
        · cases hs
      · cases hs
  · cases hs

/-! ## Where addresses are -/

theorem shiftBnd_sound {lo hi l h : Nat} {d y : UInt64} (hs : shiftBnd lo hi d = some (l, h)) (h1 : lo ≤ y.toNat) (h2 : y.toNat ≤ hi) :
    l ≤ (y + d).toNat ∧ (y + d).toNat ≤ h ∧ (y + d).toNat + lo = y.toNat + l := by
  have hy := y.toNat_lt; have hd := d.toNat_lt
  unfold shiftBnd at hs
  rw [UInt64.toNat_add]
  generalize y.toNat = y at *
  generalize d.toNat = d at *
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs; omega
  · split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs; omega
    · cases hs

theorem findBnd_sound {ρ : Vals} {i : Nat} {c : UInt64} : ∀ {l : List Bnd} {lo hi : Nat}, findBnd i c l = some (lo, hi) → (∀ b ∈ l, BndIs ρ b) →
    ∃ b ∈ l, ∃ c', b.a = .v i c' ∧ shiftBnd b.lo.toNat b.hi.toNat (c - c') = some (lo, hi)
  | [], _, _, h, _ => by cases h
  | b :: l, lo, hi, h, hb => by
    unfold findBnd at h
    split at h
    · rename_i j c' hj
      split at h
      · rename_i e; subst e
        exact ⟨b, List.mem_cons_self, c', hj, h⟩
      · obtain ⟨b', hm, r⟩ := findBnd_sound h fun b hb' => hb b (List.mem_cons_of_mem _ hb')
        exact ⟨b', List.mem_cons_of_mem _ hm, r⟩
    · obtain ⟨b', hm, r⟩ := findBnd_sound h fun b hb' => hb b (List.mem_cons_of_mem _ hb')
      exact ⟨b', List.mem_cons_of_mem _ hm, r⟩

theorem span_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {l h : Nat} (hs : σ.span a = some (l, h)) : l ≤ (a.ev ρ).toNat ∧ (a.ev ρ).toNat ≤ h := by
  cases a with
  | k c => simp only [KSt.span, Option.some.injEq, Prod.mk.injEq] at hs; simp only [Vl.ev]; omega
  | v i c =>
    obtain ⟨b, hm, c', ha, hs⟩ := findBnd_sound hs hb
    have hB := hb b hm
    have h1 := hB.lo; have h2 := hB.hi
    rw [ha, UInt64.le_iff_toNat_le] at h1 h2
    have := shiftBnd_sound hs h1 h2
    have e : (Vl.v i c').ev ρ + (c - c') = (Vl.v i c).ev ρ := by
      simp only [Vl.ev]; rw [UInt64.add_assoc, UInt64.add_comm c', UInt64.sub_add_cancel]
    rw [e] at this
    exact ⟨this.1, this.2.1⟩

/-- The same variable twice: the distance of the values is that of their spans. -/
theorem span_dist {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {i : Nat} {c d : UInt64} {l h l' h' : Nat} (hs : σ.span (.v i c) = some (l, h))
    (hs' : σ.span (.v i d) = some (l', h')) : ((Vl.v i c).ev ρ).toNat + l' = ((Vl.v i d).ev ρ).toNat + l := by
  have key : ∀ (bs : List Bnd), (∀ b ∈ bs, BndIs ρ b) → findBnd i c bs = some (l, h) → findBnd i d bs = some (l', h') →
      ((Vl.v i c).ev ρ).toNat + l' = ((Vl.v i d).ev ρ).toNat + l := by
    intro bs
    induction bs with
    | nil => intro _ h; cases h
    | cons b bs ih =>
      intro hB h1 h2
      unfold findBnd at h1 h2
      split at h1
      · rename_i j c' hj
        simp only [hj] at h2
        split at h1
        · rename_i e; subst e
          simp only [↓reduceIte] at h2
          have hb := hB b List.mem_cons_self
          have g1 := hb.lo; have g2 := hb.hi
          rw [hj, UInt64.le_iff_toNat_le] at g1 g2
          have r1 := (shiftBnd_sound h1 g1 g2).2.2
          have r2 := (shiftBnd_sound h2 g1 g2).2.2
          have e : ∀ z, (Vl.v i c').ev ρ + (z - c') = (Vl.v i z).ev ρ := by
            intro z; simp only [Vl.ev]; rw [UInt64.add_assoc, UInt64.add_comm c', UInt64.sub_add_cancel]
          rw [e] at r1 r2
          omega
        · rename_i e
          rw [ite_eq_right e] at h2
          exact ih (fun b hb => hB b (List.mem_cons_of_mem _ hb)) h1 h2
      · rename_i c' hk
        simp only [hk] at h2
        exact ih (fun b hb => hB b (List.mem_cons_of_mem _ hb)) h1 h2
  exact key σ.bnds hb hs hs'

theorem apart_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a b : Vl} {la lb : Nat} (h : σ.apart a la b lb = true) :
    (a.ev ρ).toNat + la ≤ (b.ev ρ).toNat ∨ (b.ev ρ).toNat + lb ≤ (a.ev ρ).toNat := by
  unfold KSt.apart at h
  split at h
  · rename_i l h1 l' h2 hs hs'
    have g := span_sound hb hs; have g' := span_sound hb hs'
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · split at h
      · rename_i i c j d
        rw [decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        have := span_dist hb hs hs'
        omega
      · cases h
  · cases h

theorem fresh_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a : Vl} {la : Nat} (h : σ.fresh a la = true) :
    ∀ i, i < la → ¬ InStale σ.stale ((a.ev ρ).toNat + i) := by
  intro i hi ⟨s, hs, h1, h2⟩
  unfold KSt.fresh at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.isEmpty_iff] at h; rw [h] at hs; cases hs
  · split at h
    · rename_i l h' hs'
      have g := span_sound hb hs'
      rw [List.all_eq_true] at h
      have := h s hs
      rw [decide_eq_true_eq] at this
      omega
    · cases h

/-! ## Stores -/

theorem in_cut {l h : Nat} {z : List (Nat × Nat)} {a : Nat} (H : InStale (cutRange l h z) a) : InStale z a ∧ (a < l ∨ h ≤ a) := by
  obtain ⟨s, hs, h1, h2⟩ := H
  unfold cutRange at hs
  rw [List.mem_flatMap] at hs
  obtain ⟨t, ht, hs⟩ := hs
  have hs := (List.mem_filter.mp hs).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · dsimp only at h1 h2; exact ⟨⟨t, ht, by omega, by omega⟩, .inl (by omega)⟩
  · dsimp only at h1 h2; exact ⟨⟨t, ht, by omega, by omega⟩, .inr (by omega)⟩

/-- A store leaves what is zero elsewhere. -/
theorem zero_after {m m' : GuestMem} {w : MemWidth} {b v : UInt64} (hs : m.store w b v = some m') {a : Nat} (hz : ZeroAt m a) (ha : a < b.toNat ∨ b.toNat + w.bytes.toNat ≤ a) :
    ZeroAt m' a := by
  have h0 : MemRel (fun x => b.toNat ≤ x ∧ x < b.toNat + w.bytes.toNat) m' m := (MemRel.refl _ m).store_left hs (fun i hi => ⟨by omega, by omega⟩)
  intro ix i hi he
  rw [h0.byte ix i hi (by rw [he]; omega)]
  have e := h0.lay.reg ix
  exact hz ix i (by rw [← e.2.1]; exact hi) (by rw [← e.1]; exact he)

theorem cutZero_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {m m' : GuestMem} {w : MemWidth} {a : Vl} {v : UInt64} (hz : ∀ x, InStale σ.zero x → ZeroAt m x)
    (hs : m.store w (a.ev ρ) v = some m') : ∀ x, InStale (σ.cutZero w a) x → ZeroAt m' x := by
  intro x hx
  unfold KSt.cutZero at hx
  split at hx
  · rename_i l h hsp
    obtain ⟨h1, h2⟩ := in_cut hx
    have := span_sound hb hsp
    exact zero_after hs (hz x h1) (by omega)
  · obtain ⟨s, hs, _⟩ := hx; cases hs

theorem writable_own {L : Lims} {m : GuestMem} (hW : World L m) {c v : UInt64} {w : MemWidth} (h : L.own c.toNat w.bytes.toNat = true) :
    ∃ m', m.store w c v = some m' := by
  have hs : m.stack.vaddr.toNat = 0x200000000 := by rw [hW.stack.1]; rfl
  have hh : m.heap.vaddr.toNat = 0x300000000 := by rw [hW.heap.1]; rfl
  have hin : ∀ r : MemRegion, r.vaddr.toNat ≤ c.toNat → c.toNat + w.bytes.toNat ≤ r.vaddr.toNat + r.data.size →
      r.offsetOf c w.bytes = some (c.toNat - r.vaddr.toNat) := by
    intro r h1 h2
    unfold MemRegion.offsetOf
    have hge : c ≥ r.vaddr := by rw [ge_iff_le, UInt64.le_iff_toNat_le]; exact h1
    rw [ite_eq_left hge]
    dsimp only
    rw [UInt64.toNat_sub_of_le _ _ hge, ite_eq_left (by omega)]
  rw [← Option.isSome_iff_exists]
  unfold Lims.own at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have := hW.stack.2.1
    unfold GuestMem.store
    dsimp only
    rw [hin m.stack (by omega) (by omega)]
    dsimp only
    rw [ite_eq_left hW.stack.2.2]
    rfl
  · have := hW.heap.2.1
    have eh : regionAt m (.flat .heap) = m.heap := rfl
    have hw : 0 < w.bytes.toNat := by cases w <;> decide
    -- nothing before the heap takes the address
    have none_of : ∀ rid o, rid ≠ MemRegionId.heap → (getRegion m rid).offsetOf c w.bytes = some o → False := by
      intro rid o e ho
      obtain ⟨g1, g2⟩ := offsetOf_spec ho
      refine hW.apart (.flat rid) (.flat .heap) o (c.toNat - 0x300000000) (fun x => e (by cases x; rfl)) ?_ ?_ ?_
      · show o < (getRegion m rid).data.size; omega
      · rw [eh]; omega
      · rw [eh, hh]; show (getRegion m rid).vaddr.toNat + o = _; omega
    unfold GuestMem.store
    dsimp only
    cases e1 : m.stack.offsetOf c w.bytes with
    | some o => exact (none_of .stack o (by decide) e1).elim
    | none =>
      cases e2 : m.input.offsetOf c w.bytes with
      | some o => exact (none_of .input o (by decide) e2).elim
      | none =>
        dsimp only
        rw [hin m.heap (by omega) (by omega)]
        dsimp only
        rw [ite_eq_left hW.heap.2.2]
        rfl

theorem readInput_write_b8 (b : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ b.size) : readRegionBytes ⟨0, writeBytesLE b o .b8 v, false⟩ .b8 o = v :=
  read64_write64 b o v h

theorem load_after_self {m m' : GuestMem} {a v : UInt64} (hs : m.store .b8 a v = some m') : m'.load .b8 a = some v := by
  have hl := store_lay hs
  obtain ⟨ix, o, hp, rfl⟩ := store_place hs
  obtain ⟨-, h2, h3⟩ := place_spec hp
  rw [load_place, place_same hl, hp]
  simp only [Option.map_some, Option.some.injEq]
  rw [regionAt_setAt_self h3, readRegion_data]
  exact readInput_write_b8 _ _ _ h2

/-- A word of zero bytes in the stack or the heap. -/
theorem load_blank {L : Lims} {m : GuestMem} (hW : World L m) {c : UInt64} {w : MemWidth} (ho : L.own c.toNat w.bytes.toNat = true)
    (hz : ∀ i, i < w.bytes.toNat → ZeroAt m (c.toNat + i)) : m.load w c = some 0 := by
  obtain ⟨m', hs⟩ := writable_own (v := 0) hW ho
  obtain ⟨ix, o, hp, -⟩ := store_place hs
  obtain ⟨h1, h2, -⟩ := place_spec hp
  rw [load_place, hp]
  simp only [Option.map_some, Option.some.injEq]
  rw [readRegion_data]
  have key : readRegionBytes ⟨0, (regionAt m ix).data, false⟩ w o = readInput (regionAt m ix).data w o := by cases w <;> rfl
  rw [key]
  apply Sym.u64_ext
  intro k hk
  rw [Sym.readInput_bit]
  unfold Sym.byteBit
  by_cases hb : k < 8 * w.bytes.toNat
  · rw [hz (k / 8) (by omega) ix (o + k / 8) (by omega) (by omega)]
    simp
  · simp [hb]

theorem blank_sound {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {a : Vl} {w : MemWidth} (h : σ.blank L a w = true) :
    p.mem.load w (a.ev ρ) = some 0 := by
  unfold KSt.blank at h
  split at h
  · rename_i c
    rw [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨ho, s, hs, hc⟩ := h
    rw [decide_eq_true_eq] at hc
    show p.mem.load w c = some 0
    exact load_blank hr.world ho fun i hi => hr.zero _ ⟨s, hs, by omega, by omega⟩
  · cases h

/-! ## Loads -/

theorem find_sound {σ : KSt} {ρ : Vals} {m : GuestMem} (hc : ∀ c ∈ σ.cells, CellIs ρ m c) {a x : Vl} {w : MemWidth} (h : σ.find a w = some x) :
    x.ok ρ.size = true ∧ m.load w (a.ev ρ) = some (x.ev ρ) := by
  unfold KSt.find at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨c, hf, rfl⟩ := h
  have h1 := List.find?_some hf
  rw [decide_eq_true_eq] at h1
  have := hc c (List.mem_of_find?_eq_some hf)
  exact ⟨this.x, by rw [← h1.1, ← h1.2]; exact this.eq⟩

theorem stepLoad_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w : MemWidth} {d : Reg} {a : Option Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem} {res : Res}
    (hd : d.toNat < 10) (hs : stepLoad L σ w d a t = some (σ', t')) (ht : gtree ver t ρ m = some res) (hn : ρ.size = σ.n) :
    ∃ ρ', gtree ver t' ρ' m = some res ∧ ρ'.size = σ'.n ∧ σ'.units = σ.units ∧ Grows ρ ρ' ∧
      ∀ p x, Is ρ a x → KRel L σ ρ m p → ∃ y, p.mem.load w x = some y ∧ KRel L σ' ρ' m (p.setReg d y) := by
  unfold stepLoad at hs
  split at hs
  · cases hs
  rename_i a
  split at hs
  · rename_i v hf
    cases hs
    refine ⟨ρ, ht, hn, rfl, .refl ρ, fun p x ha hr => ?_⟩
    obtain ⟨h1, h2⟩ := find_sound hr.cells hf
    rw [(ha a rfl).2]
    exact ⟨_, h2, hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨h1, rfl⟩)⟩
  · split at hs
    · rename_i hbl
      cases hs
      refine ⟨ρ, ht, hn, rfl, .refl ρ, fun p x ha hr => ?_⟩
      rw [(ha a rfl).2]
      exact ⟨0, blank_sound hr hbl, hr.setReg (by omega) (fun w hw => by cases hw; exact ⟨rfl, rfl⟩)⟩
    split at hs
    · rename_i w' a' t''
      split at hs
      · rename_i hc
        obtain ⟨rfl, rfl, hfr⟩ := hc
        cases hs
        simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨q, ⟨z, hz, rfl⟩, ht⟩ := ht
        refine ⟨ρ.push z, ht, by simp [KSt.def, hn], rfl, .push ρ z, fun p x ha hr => ?_⟩
        obtain ⟨h1, h2⟩ := ha a rfl
        have hl : p.mem.load w x = some z := by rw [h2, hr.mem.load w _ (fresh_sound hr.bnds hfr)]; exact hz
        have hk := hr.defReg (d := d) (by omega) z
        refine ⟨z, hl, { hk with cells := fun c hc => ?_ }⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨Vl.ok_mono h1 (by simp), by simp [Vl.ok, hn], ?_⟩
          show p.mem.load w (a.ev (ρ.push z)) = some ((Vl.v σ.n 0).ev (ρ.push z))
          rw [Vl.ev_push h1, ← h2, hl, ← hn, Vl.ev_new]
        · exact (hr.cells c hc).push z
      · cases hs
    · cases hs

theorem put_cells {L : Lims} {σ : KSt} {w : MemWidth} {a x : Vl} {ρ : Vals} {m : GuestMem} {p : VmState} {q : GuestMem} {y z : UInt64}
    (ha : Is ρ (some a) y) (hx : Is ρ (some x) z) (hr : KRel L σ ρ m p) (hq : p.mem.store w y z = some q) : ∀ c ∈ (σ.put w a x).cells, CellIs ρ q c := by
  intro c hc
  obtain ⟨a1, a2⟩ := ha a rfl
  obtain ⟨x1, x2⟩ := hx x rfl
  simp only [KSt.put, List.mem_append] at hc
  rcases hc with hc | hc
  · unfold stored at hc
    split at hc
    · simp only [List.mem_singleton] at hc; subst hc
      exact ⟨a1, x1, by show q.load .b8 (a.ev ρ) = _; rw [← a2, load_after_self hq, x2]⟩
    · cases hc
  · simp only [KSt.kill, List.mem_filter] at hc
    obtain ⟨hm, hap⟩ := hc
    have hC := hr.cells c hm
    refine ⟨hC.a, hC.x, ?_⟩
    rw [load_after_apart hq, hC.eq]
    have := apart_sound hr.bnds hap
    rw [← a2] at this
    exact this

/-- A store of the program: the graph stores the same, or leaves it out. -/
def StoreStep (L : Lims) (ver : Version) (σ σ' : KSt) (w : MemWidth) (a x : Vl) (t' : GTree) (ρ : Vals) (m : GuestMem) (res : Res) : Prop :=
  ∃ m', gtree ver t' ρ m' = some res ∧ σ'.n = σ.n ∧ σ'.units = σ.units ∧
    ∀ p y z, Is ρ (some a) y → Is ρ (some x) z → KRel L σ ρ m p → ∃ q, p.mem.store w y z = some q ∧ KRel L σ' ρ m' { p with mem := q }

theorem dropStore_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w : MemWidth} {a x : Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem} {res : Res}
    (hs : dropStore L (σ.put w a x) w a t = some (σ', t')) (ht : gtree ver t ρ m = some res) : StoreStep L ver σ σ' w a x t' ρ m res := by
  unfold dropStore at hs
  split at hs
  · rename_i c
    split at hs
    · rename_i ho
      cases hs
      refine ⟨m, ht, rfl, rfl, fun p y z ha hx hr => ?_⟩
      have a2 := (ha _ rfl).2
      simp only [Vl.ev] at a2
      obtain ⟨q, hq⟩ := writable_own (v := z) hr.world ho
      rw [← a2] at hq
      have hz : ∀ b, InStale (σ.cutZero w (.k c)) b → ZeroAt q b := cutZero_sound hr.bnds hr.zero (v := z) (by show p.mem.store w c z = _; rw [← a2]; exact hq)
      refine ⟨q, hq, { hr with cells := put_cells ha hx hr hq, mem := ?_, world := hr.world.same (store_lay hq), own := ?own, zero := hz }⟩
      case own =>
        rintro b ⟨s, h1, h2⟩
        rcases List.mem_cons.mp h1 with rfl | h1
        · unfold Lims.own at ho
          simp only [Bool.or_eq_true, decide_eq_true_eq] at ho
          dsimp only at h2
          unfold OwnAddr
          omega
        · exact hr.own b ⟨s, h1, h2⟩
      refine (hr.mem.mono fun b hb => ?_).store_left hq fun i hi => ?_
      · obtain ⟨s, h1, h2⟩ := hb; exact ⟨s, List.mem_cons_of_mem _ h1, h2⟩
      · exact ⟨_, List.mem_cons_self, by rw [a2]; exact ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · cases hs
  · cases hs

theorem stepStore_sound {L : Lims} {ver : Version} {σ σ' : KSt} {w : MemWidth} {a x : Option Vl} {t t' : GTree} {ρ : Vals} {m : GuestMem} {res : Res}
    (hs : stepStore L σ w a x t = some (σ', t')) (ht : gtree ver t ρ m = some res) :
    ∃ a' x', a = some a' ∧ x = some x' ∧ StoreStep L ver σ σ' w a' x' t' ρ m res := by
  unfold stepStore at hs
  split at hs
  · rename_i a x
    refine ⟨a, x, rfl, rfl, ?_⟩
    split at hs
    · rename_i w' a' x' t''
      split at hs
      · rename_i hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        cases hs
        simp only [gtree, gop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨r, ⟨m', hm, rfl⟩, ht⟩ := ht
        refine ⟨m', ht, rfl, rfl, fun p y z ha hx hr => ?_⟩
        have a2 := (ha a rfl).2; have x2 := (hx x rfl).2
        rw [← a2, ← x2] at hm
        obtain ⟨q, hq, hM⟩ := hr.mem.store_both hr.world.apart hm
        have hz : ∀ b, InStale (σ.cutZero w a) b → ZeroAt q b := cutZero_sound hr.bnds hr.zero (v := z) (by rw [← a2]; exact hq)
        exact ⟨q, hq, { hr with cells := put_cells ha hx hr hq, mem := hM.mono fun _ h => h.1, world := hr.world.same (store_lay hq), zero := hz }⟩
      · exact dropStore_sound hs ht
    · exact dropStore_sound hs ht
  · cases hs

end Trjitt.Decompile.Kind
