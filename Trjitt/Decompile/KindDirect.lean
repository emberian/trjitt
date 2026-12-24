-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindTrack

/-!
# A call done word by word is the call

`direct_sound`: where `direct` follows a system call with some operations, the operations and the call leave the same: the same bytes, the same units, and `r0 = 0`. The host
promises what the call does (`Obeys.direct`); `KindObeys.lean` proves that promise for the runtime's handler.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {ver : Version}

/-! ## Words -/

theorem gops_append (ver : Version) : ∀ (os os' : List GOp) (ρ : Vals) (m : GuestMem), gops ver (os ++ os') ρ m = (gops ver os ρ m).bind fun q => gops ver os' q.1 q.2
  | [], _, _, _ => rfl
  | o :: l, os', ρ, m => by
    simp only [List.cons_append, gops, Option.bind_assoc]
    congr 1; funext q; exact gops_append ver l os' q.1 q.2

/-- What is said of some operations with a jump behind them, said of the operations. -/
theorem ops_end {os : List GOp} {ρ ρ' : Vals} {m m' : GuestMem} {n : Nat} {q : Vals × GuestMem} (hq : gops ver os ρ m = some q)
    (h : gtree ver (wrap os (.jump 0 (allVars n))) ρ m = gtree ver (.jump 0 (allVars n)) ρ' m') (h1 : ρ.size + vals os = n) (h2 : ρ'.size = n) : q = (ρ', m') := by
  rw [gtree_wrap, hq] at h
  simp only [Option.bind_some, gtree, Option.some.injEq, Res.jump.injEq, true_and] at h
  have hz : q.1.size = n := by rw [gops_size hq, h1]
  obtain ⟨g1, g2⟩ := h
  rw [← hz, allVars_ev, hz, ← h2, allVars_ev] at g1
  exact Prod.ext g1 g2

theorem ops_miss {os : List GOp} {ρ : Vals} {m : GuestMem} {n : Nat} {q : Vals × GuestMem} (hq : gops ver os ρ m = some q) : gtree ver (wrap os (.jump 0 (allVars n))) ρ m ≠ none := by
  rw [gtree_wrap, hq]; simp [gtree]

theorem setReg_setReg {p : VmState} (y v : UInt64) : (p.setReg 0 y).setReg 0 v = p.setReg 0 v := by
  simp only [VmState.setReg]
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at h1 h2 ⊢
    by_cases e : (0 : Reg).toNat = i
    · subst e; simp
    · rw [Array.getElem_setIfInBounds_ne (h := e), Array.getElem_setIfInBounds_ne (h := e), Array.getElem_setIfInBounds_ne (h := e)] <;> simpa using h2

theorem getWord_sound {σ τ : KSt} {w : MemWidth} {a x : Vl} {os : List GOp} {ρ : Vals} {m : GuestMem} {q : Vals × GuestMem} (h : getWord L σ w a os = some (τ, x)) (hn : ρ.size = σ.n)
    (hq : gops ver os ρ m = some q) : q.2 = m ∧ q.1.size = τ.n ∧ τ.units = σ.units ∧ Grows ρ q.1 ∧ ∀ p, KRel L σ ρ m p → a.ok ρ.size = true →
      ∃ y, p.mem.load w (a.ev ρ) = some y ∧ x.ok q.1.size = true ∧ x.ev q.1 = y ∧ KRel L τ q.1 m (p.setReg 0 y) := by
  unfold getWord at h
  split at h
  · rename_i τ' hs
    rw [Option.map_eq_some_iff] at h
    obtain ⟨x', hx, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨g1, g2⟩ := front_load (σ := σ) L w 0 (some a) os _ hs
    rcases stepLoad_sound (ver := ver) (ρ := ρ) (m := m) (by decide) (g2 (.jump 0 (allVars τ'.n)) rfl) hn with ⟨k, -⟩ | ⟨ρ', k1, k2, k3, k4, k5⟩
    · exact absurd k (ops_miss hq)
    · cases ops_end hq k1 (by rw [hn, g1]) k2
      refine ⟨rfl, k2, k3, k4, fun p hr ha => ?_⟩
      obtain ⟨y, l1, l2⟩ := k5 p (a.ev ρ) (fun v hv => by cases hv; exact ⟨ha, rfl⟩) hr
      have := l2.reg' 0 _ hx
      have e : (p.setReg 0 y).getReg 0 = y := by
        have := setReg_get p 0 y hr.psz (by decide) 0 (by decide)
        exact this
      rw [e] at this
      exact ⟨y, l1, this.1, this.2.symm, l2⟩
  · cases h

theorem getWords_sound (sel : Piece → List GOp) : ∀ {ps : List Piece} {σ τ : KSt} {a : Vl} {xs : List Vl} {ρ : Vals} {m : GuestMem} {q : Vals × GuestMem}, getWords L sel ps σ a = some (τ, xs) →
    ρ.size = σ.n → gops ver (ps.flatMap sel) ρ m = some q → q.2 = m ∧ q.1.size = τ.n ∧ τ.units = σ.units ∧ Grows ρ q.1 ∧ ∀ p, KRel L σ ρ m p → a.ok ρ.size = true →
      ∃ p', Has p.mem (a.ev ρ) (widthsOf ps) (xs.map (·.ev q.1)) ∧ (∀ x ∈ xs, x.ok q.1.size = true) ∧ KRel L τ q.1 m p' ∧ p'.mem = p.mem ∧ ∀ v, p'.setReg 0 v = p.setReg 0 v
  | [], σ, τ, a, xs, ρ, m, q, h, hn, hq => by
    simp only [getWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hq
    exact ⟨rfl, hn, rfl, .refl _, fun p hr _ => ⟨p, trivial, fun x hx => (by cases hx), hr, rfl, fun _ => rfl⟩⟩
  | s :: l, σ, τ, a, xs, ρ, m, q, h, hn, hq => by
    unfold getWords at h
    split at h
    · rename_i τ₁ x h1
      split at h
      · rename_i τ₂ xs' h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [List.flatMap_cons, gops_append, Option.bind_eq_some_iff] at hq
        obtain ⟨q₁, hq₁, hq₂⟩ := hq
        obtain ⟨e1, e2, e3, e4, e5⟩ := getWord_sound h1 hn hq₁
        obtain ⟨ρ₁, m₁⟩ := q₁
        dsimp only at e1 e2 e4 e5 hq₂
        subst e1
        obtain ⟨f1, f2, f3, f4, f5⟩ := getWords_sound sel h2 e2 hq₂
        refine ⟨f1, f2, f3.trans e3, e4.trans f4, fun p hr ha => ?_⟩
        obtain ⟨y, l1, l2, l3, l4⟩ := e5 p hr ha
        obtain ⟨g1, g2⟩ := e4 a ha
        obtain ⟨p', k1, k2, k3, k4, k5⟩ := f5 _ l4 (Vl.ok_plus _ g1)
        refine ⟨p', ⟨?_, ?_⟩, ?_, k3, k4, fun v => (k5 v).trans (setReg_setReg y v)⟩
        · show p.mem.load s.w (a.ev ρ) = some (x.ev q.1)
          rw [(f4 x l2).2, l3]; exact l1
        · rw [Vl.ev_plus, g2] at k1; exact k1
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact (f4 _ l2).1
          · exact k2 z hz
      · cases h
    · cases h

theorem storePiece_sound {σ τ : KSt} {w : MemWidth} {a x : Vl} {os : List GOp} {ρ : Vals} {m : GuestMem} {q : Vals × GuestMem} (h : storePiece L σ w a x os = some τ) (hn : ρ.size = σ.n)
    (hq : gops ver os ρ m = some q) : q.1 = ρ ∧ τ.n = σ.n ∧ τ.units = σ.units ∧ ∀ p, KRel L σ ρ m p → a.ok ρ.size = true → x.ok ρ.size = true →
      ∃ g, p.mem.store w (a.ev ρ) (x.ev ρ) = some g ∧ KRel L τ ρ q.2 { p with mem := g } := by
  unfold storePiece at h
  split at h
  · rename_i τ' hs
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨g1, g2⟩ := front_store (σ := σ) L w (some a) (some x) os _ hs
    obtain ⟨a', ha', k⟩ := stepStore_sound (ver := ver) (ρ := ρ) (m := m) (g2 (.jump 0 (allVars τ'.n)) rfl)
    cases ha'
    rcases k with ⟨k, -⟩ | ⟨m', k1, k2, k3, -, k5⟩
    · exact absurd k (ops_miss hq)
    · cases ops_end hq k1 (by rw [hn, g1]) (by rw [k2, hn])
      exact ⟨rfl, k2, k3, fun p hr ha hx => k5 p _ _ (fun v hv => by cases hv; exact ⟨ha, rfl⟩) (fun v hv => by cases hv; exact ⟨hx, rfl⟩) hr⟩
  · cases h

theorem putWords_sound : ∀ {ps : List Piece} {xs : List Vl} {σ τ : KSt} {a : Vl} {ρ : Vals} {m : GuestMem} {q : Vals × GuestMem}, putWords L ps xs σ a = some τ → ρ.size = σ.n →
    gops ver (ps.flatMap (·.put)) ρ m = some q → q.1 = ρ ∧ τ.n = σ.n ∧ τ.units = σ.units ∧ ∀ p, KRel L σ ρ m p → a.ok ρ.size = true → (∀ x ∈ xs, x.ok ρ.size = true) →
      ∃ g, Stores p.mem (a.ev ρ) (widthsOf ps) (xs.map (·.ev ρ)) g ∧ KRel L τ ρ q.2 { p with mem := g }
  | [], [], σ, τ, a, ρ, m, q, h, hn, hq => by
    simp only [putWords, Option.some.injEq] at h
    subst h; cases hq
    exact ⟨rfl, rfl, rfl, fun p hr _ _ => ⟨p.mem, rfl, hr⟩⟩
  | [], _ :: _, _, _, _, _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, h, _, _ => by cases h
  | s :: l, x :: xs, σ, τ, a, ρ, m, q, h, hn, hq => by
    unfold putWords at h
    split at h
    · rename_i τ₁ h1
      rw [List.flatMap_cons, gops_append, Option.bind_eq_some_iff] at hq
      obtain ⟨⟨ρ₁, m₁⟩, hq₁, hq₂⟩ := hq
      obtain ⟨e1, e2, e3, e4⟩ := storePiece_sound h1 hn hq₁
      dsimp only at e1 e4 hq₂
      subst e1
      obtain ⟨f1, f2, f3, f4⟩ := putWords_sound h (hn.trans e2.symm) hq₂
      refine ⟨f1, f2.trans e2, f3.trans e3, fun p hr ha hx => ?_⟩
      obtain ⟨g, l1, l2⟩ := e4 p hr ha (hx x List.mem_cons_self)
      obtain ⟨g', k1, k2⟩ := f4 _ l2 (Vl.ok_plus _ ha) fun z hz => hx z (List.mem_cons_of_mem _ hz)
      rw [Vl.ev_plus] at k1
      exact ⟨g', ⟨g, l1, k1⟩, k2⟩
    · cases h

/-! ## The whole range -/

/-- A range of the stack or the heap is there. -/
theorem place_own {m : GuestMem} (hW : World L m) {c n : UInt64} (hn : 0 < n.toNat) (h : L.own c.toNat n.toNat = true) :
    ∃ r o, (r = .stack ∨ r = .heap) ∧ place m c n = some (.flat r, o) ∧ (regionAt m (.flat r)).vaddr.toNat % 4 = 0 := by
  have s1 : (regionAt m (.flat .stack)).vaddr.toNat = 0x200000000 := by show m.stack.vaddr.toNat = _; rw [hW.stack.1]; rfl
  have s2 : (regionAt m (.flat .heap)).vaddr.toNat = 0x300000000 := by show m.heap.vaddr.toNat = _; rw [hW.heap.1]; rfl
  have t1 : L.stack ≤ (regionAt m (.flat .stack)).data.size := hW.stack.2.1
  have t2 : L.heap ≤ (regionAt m (.flat .heap)).data.size := hW.heap.2.1
  unfold Lims.own at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨.stack, c.toNat - 0x200000000, .inl rfl, place_in hW.apart hn (fun i e => by cases e) (by omega) (by omega), by omega⟩
  · exact ⟨.heap, c.toNat - 0x300000000, .inr rfl, place_in hW.apart hn (fun i e => by cases e) (by omega) (by omega), by omega⟩

theorem whole_sound {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {a : Vl} {n : UInt64} {ws : List MemWidth} (h : σ.whole L a n.toNat = true) (hs : Sits p.mem (a.ev ρ) ws)
    (hn : n.toNat = total ws) (h0 : 0 < n.toNat) : ∃ ix o, place p.mem (a.ev ρ) n = some (ix, o) := by
  unfold KSt.whole at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hs.solid hr.world.apart hr.world.fits (hr.world.solid h) hn h0
  · split at h
    · rename_i l u hsp
      obtain ⟨g1, g2⟩ := span_sound hr.bnds hsp
      obtain ⟨r, o, -, hp, -⟩ := place_own hr.world h0 (Lims.own_sub h g1 (by omega))
      exact ⟨_, _, hp⟩
    · cases h

theorem fill_all : ∀ w ∈ [MemWidth.b1, .b2, .b4, .b8], ∀ i, i < w.bytes.toNat → ∀ n, n < 256 → Sym.selByte (fill (UInt8.ofNat n) w) i = UInt8.ofNat n := by decide +kernel

theorem fill_byte (x : UInt8) (w : MemWidth) (i : Nat) (hi : i < w.bytes.toNat) : Sym.selByte (fill x w) i = x := by
  have h := fill_all w (by cases w <;> simp) i hi x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem fill_bytes (x : UInt8) : ∀ (ws : List MemWidth) (i : Nat), i < total ws → byteAt ws (ws.map (fill x)) i = x
  | [], i, h => by simp [total] at h
  | w :: ws, i, h => by
    simp only [List.map_cons, byteAt]
    split
    · rename_i hc; exact fill_byte x w i hc
    · refine fill_bytes x ws _ ?_
      simp only [total, List.map_cons, List.sum_cons] at h ⊢; omega

/-! ## The call -/

/-- What the operations leave, and what the call does. `p`: the program at the call; its memory is `g` behind it. -/
def Done (L : Lims) (σ τ : KSt) (f : MemFn) (ρ : Vals) (m : GuestMem) (q : Vals × GuestMem) : Prop :=
  q.1.size = τ.n ∧ τ.units = σ.units ∧ Grows ρ q.1 ∧ ∀ p, KRel L σ ρ m p → ∃ (p' : VmState) (g : GuestMem), Moved f p g ∧ KRel L τ q.1 q.2 { p' with mem := g } ∧ ∀ v, p'.setReg 0 v = p.setReg 0 v

theorem evs_eq {ρ ρ' : Vals} (hg : Grows ρ ρ') {xs : List Vl} (hx : ∀ x ∈ xs, x.ok ρ.size = true) : xs.map (·.ev ρ') = xs.map (·.ev ρ) :=
  List.map_congr_left fun x h => (hg x (hx x h)).2

theorem writable_of {m g : GuestMem} {ws : List MemWidth} {a n : UInt64} {ys : List UInt64} {ix : RIx} {o : Nat} (hA : Apart m) (h : Stores m a ws ys g) (hn : n.toNat = total ws) (h0 : 0 < n.toNat)
    (hp : place m a n = some (ix, o)) : (regionAt m ix).writable = true := by
  cases ws with
  | nil => simp [total] at hn; omega
  | cons w ws => exact h.writable hA (by rw [hn]; simp [total]) hp

theorem not_image {m : GuestMem} (hW : World L m) {ix : RIx} (h : (regionAt m ix).writable = true) : ix ≠ .flat .rodata := by
  rintro rfl
  rw [show (regionAt m (.flat .rodata)).writable = false from hW.image] at h; cases h

theorem directOps_sound {σ τ : KSt} {f : MemFn} {a b : Vl} {n : UInt64} {ps : List Piece} {last os : List GOp} {ρ : Vals} {m : GuestMem} {q : Vals × GuestMem}
    (h : directOps L σ f a b n.toNat ps last = some (τ, os)) (hn : n.toNat = total (widthsOf ps)) (h0 : 0 < n.toNat) (ha : σ.reg 1 = some a) (hb : σ.reg 2 = some b) (hc : σ.reg 3 = some (.k n))
    (hz : ρ.size = σ.n) (hq : gops ver os ρ m = some q) : Done L σ τ f ρ m q := by
  have args : ∀ {p}, KRel L σ ρ m p → (a.ok ρ.size = true ∧ p.regs[1]! = a.ev ρ) ∧ (b.ok ρ.size = true ∧ p.regs[2]! = b.ev ρ) ∧ p.regs[3]! = n := fun hr =>
    ⟨hr.reg' 1 _ ha, hr.reg' 2 _ hb, (hr.reg' 3 _ hc).2⟩
  -- a copy
  have copy : ∀ f, (f = .copy ∨ f = .move) → (match getWords L (·.get) ps σ b with
        | some (τ, xs) => (putWords L ps xs τ a).map fun τ => (τ, ps.flatMap (·.get) ++ ps.flatMap (·.put))
        | none => none) = some (τ, os) → (f = .copy → σ.apart a n.toNat b n.toNat = true) ∧ σ.whole L a n.toNat = true ∧ σ.whole L b n.toNat = true → Done L σ τ f ρ m q := by
    intro f hf h hw
    split at h
    · rename_i τ₁ xs h1
      rw [Option.map_eq_some_iff] at h
      obtain ⟨τ₂, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rw [gops_append, Option.bind_eq_some_iff] at hq
      obtain ⟨⟨ρ₁, m₁⟩, hq₁, hq₂⟩ := hq
      obtain ⟨e1, e2, e3, e4, e5⟩ := getWords_sound _ h1 hz hq₁
      dsimp only at e1 e2 e4 e5 hq₂
      subst e1
      obtain ⟨f1, f2, f3, f4⟩ := putWords_sound h2 e2 hq₂
      refine ⟨by rw [f1, f2]; exact e2, f3.trans e3, by rw [f1]; exact e4, fun p hr => ?_⟩
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c2⟩ := args hr
      obtain ⟨p', k1, k2, k3, k4, k5⟩ := e5 p hr b1
      obtain ⟨g, l1, l2⟩ := f4 p' k3 (e4 a a1).1 k2
      rw [k4, (e4 a a1).2] at l1
      obtain ⟨ix, o, p1⟩ := whole_sound hr hw.2.1 l1.sits hn h0
      obtain ⟨jx, o', p2⟩ := whole_sound hr hw.2.2 k1.sits hn h0
      refine ⟨p', g, ?_, by rw [f1]; exact l2, k5⟩
      have hA := hr.world.apart
      have key : ∃ ix o jx o', place p.mem p.regs[1]! p.regs[3]! = some (ix, o) ∧ ix ≠ .flat .rodata ∧ (regionAt p.mem ix).writable = true ∧ place p.mem p.regs[2]! p.regs[3]! = some (jx, o') ∧
          (f = .copy → p.regs[1]!.toNat + p.regs[3]!.toNat ≤ p.regs[2]!.toNat ∨ p.regs[2]!.toNat + p.regs[3]!.toNat ≤ p.regs[1]!.toNat) ∧
          Put p.mem ix o p.regs[3]!.toNat (fun i => (regionAt p.mem jx).data.get! (o' + i)) g := by
        rw [a2, b2, c2]
        have hwr := writable_of hA l1 hn h0 p1
        refine ⟨ix, o, jx, o', p1, not_image hr.world hwr, hwr, p2, fun e => apart_sound hr.bnds (hw.1 e), ?_⟩
        obtain ⟨d, r1, r2, r3⟩ := (l1.whole hA hr.world.fits hn p1).data
        refine ⟨d, r1, r2, fun j hj => ?_⟩
        rw [r3 j hj]
        split
        · exact (k1.bytes hA hr.world.fits hn p2 _ (by omega)).symm
        · rfl
      rcases hf with rfl | rfl <;> exact key
    · cases h
  unfold directOps at h
  cases f with
  | set =>
    dsimp only at h
    split at h
    · rename_i x
      split at h
      · rename_i hw
        rw [Option.map_eq_some_iff] at h
        obtain ⟨τ₂, h2, h3⟩ := h
        simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        obtain ⟨f1, f2, f3, f4⟩ := putWords_sound h2 hz hq
        refine ⟨by rw [f1, f2]; exact hz, f3, by rw [f1]; exact .refl _, fun p hr => ?_⟩
        obtain ⟨⟨a1, a2⟩, ⟨-, b2⟩, c2⟩ := args hr
        obtain ⟨g, l1, l2⟩ := f4 p hr a1 (by intro y hy; rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl)
        obtain ⟨ix, o, p1⟩ := whole_sound hr hw l1.sits hn h0
        have hA := hr.world.apart
        refine ⟨p, g, ?_, by rw [f1]; exact l2, fun _ => rfl⟩
        show ∃ ix o, place p.mem p.regs[1]! p.regs[3]! = some (ix, o) ∧ _ ∧ _ ∧ Put p.mem ix o p.regs[3]!.toNat (fun _ => p.regs[2]!.toUInt8) g
        rw [a2, b2, c2]
        have hwr := writable_of hA l1 hn h0 p1
        refine ⟨ix, o, p1, not_image hr.world hwr, hwr, ?_⟩
        obtain ⟨d, r1, r2, r3⟩ := (l1.whole hA hr.world.fits hn p1).data
        refine ⟨d, r1, r2, fun j hj => ?_⟩
        rw [r3 j hj]
        split
        · refine Eq.trans ?_ (fill_bytes x.toUInt8 (widthsOf ps) (j - o) (by omega))
          simp only [widthsOf, List.map_map]; rfl
        · rfl
      · cases h
    · cases h
  | copy =>
    dsimp only at h
    split at h
    · rename_i hw; exact copy _ (.inl rfl) h hw
    · cases h
  | move =>
    dsimp only at h
    split at h
    · rename_i hw; exact copy _ (.inr rfl) h hw
    · cases h
  | compare =>
    dsimp only at h
    split at h
    · rename_i r hr4
      split at h
      · rename_i hw
        obtain ⟨w1, w2, w3, w4⟩ := hw
        split at h
        · rename_i τ₁ xs h1
          split at h
          · rename_i τ₂ ys h2
            split at h
            · rename_i hxy
              subst hxy
              rw [Option.map_eq_some_iff] at h
              obtain ⟨τ₃, h3, h4⟩ := h
              simp only [Prod.mk.injEq] at h4
              obtain ⟨rfl, rfl⟩ := h4
              rw [gops_append, Option.bind_eq_some_iff] at hq
              obtain ⟨⟨ρ₁, m₁⟩, hq₁, hq₂⟩ := hq
              rw [gops_append, Option.bind_eq_some_iff] at hq₂
              obtain ⟨⟨ρ₂, m₂⟩, hq₂, hq₃⟩ := hq₂
              obtain ⟨e1, e2, e3, e4, e5⟩ := getWords_sound _ h1 hz hq₁
              dsimp only at e1 e2 e4 e5 hq₂
              subst e1
              obtain ⟨f1, f2, f3, f4, f5⟩ := getWords_sound _ h2 e2 hq₂
              dsimp only at f1 f2 f4 f5 hq₃
              subst f1
              obtain ⟨g1, g2, g3, g4⟩ := storePiece_sound h3 f2 hq₃
              refine ⟨by rw [g1, g2]; exact f2, g3.trans (f3.trans e3), by rw [g1]; exact e4.trans f4, fun p hr => ?_⟩
              obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c2⟩ := args hr
              have d2 : p.regs[4]! = r := (hr.reg' 4 _ hr4).2
              obtain ⟨p', k1, k2, k3, k4, k5⟩ := e5 p hr a1
              obtain ⟨p'', l1, l2, l3, l4, l5⟩ := f5 p' k3 (e4 b b1).1
              obtain ⟨g, n1, n2⟩ := g4 p'' l3 rfl rfl
              rw [k4, (e4 b b1).2, evs_eq f4 k2] at l1
              rw [l4, k4] at n1
              obtain ⟨ix, o, p1⟩ := whole_sound hr w3 k1.sits hn h0
              obtain ⟨jx, o', p2⟩ := whole_sound hr w4 l1.sits hn h0
              refine ⟨p'', g, ?_, by rw [g1]; exact n2, fun v => (l5 v).trans (k5 v)⟩
              show ∃ ix o jx o', place p.mem p.regs[1]! p.regs[3]! = some (ix, o) ∧ place p.mem p.regs[2]! p.regs[3]! = some (jx, o') ∧
                (∀ i, i < p.regs[3]!.toNat → _) ∧ p.regs[4]!.toNat % 4 = 0 ∧ (∃ r o, _ ∧ place p.mem p.regs[4]! 4 = some (.flat r, o) ∧ _) ∧ p.mem.store .b4 p.regs[4]! 0 = some g
              rw [a2, b2, c2, d2]
              have hA := hr.world.apart
              exact ⟨ix, o, jx, o', p1, p2, fun i hi => (k1.bytes hA hr.world.fits hn p1 i hi).trans (l1.bytes hA hr.world.fits hn p2 i hi).symm, w2, place_own hr.world (by decide) w1, n1⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

/-- Twelve units and more are enough for the instruction and the call. -/
theorem cu_sub {c : Int64} {k : Int64} (hk : 0 ≤ k.toInt) (h : k.toInt ≤ c.toInt) : (c - k).toInt = c.toInt - k.toInt := by
  have := Int64.toInt_lt c
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem units_eleven {c : Int64} {x : UInt64} (h : c.toUInt64 = x) : (c - 1 - 10).toUInt64 = x + (0 - 11) := by
  subst h
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
  show (c - 1 - 10).toBitVec = _
  rw [Int64.toBitVec_sub, Int64.toBitVec_sub]
  show c.toBitVec - 1#64 - 10#64 = c.toBitVec + (0#64 - 11#64)
  bv_omega

/-- **A call done word by word is the call.** -/
theorem direct_sound {C : CallSpec} (hC : Obeys sys C) {σ σ' : KSt} {ps : List Piece} {last os : List GOp} (h : direct P L C σ ps last = some (σ', os)) {ρ : Vals} {m : GuestMem} {q : Vals × GuestMem}
    (hn : ρ.size = σ.n) (hq : gops ver os ρ m = some q) : q.1.size = σ'.n ∧ Grows ρ q.1 ∧ σ'.units = σ.units.map (·.plus (0 - 11)) ∧
      ∀ p, KRel L σ ρ m p → 11 ≤ p.cu.toInt → ∃ p', stepInsn P sys p = .cont p' ∧ p'.cu.toInt = p.cu.toInt - 11 ∧ p'.returnData = p.returnData ∧ p'.returnProgramId = p.returnProgramId ∧
        KRel L σ' q.1 q.2 p' := by
  unfold direct at h
  split at h
  · cases h
  rename_i hlt
  split at h
  · rename_i x hi
    split at h
    · rename_i f a b n hf ha hb hc
      split at h
      · rename_i hs
        obtain ⟨s1, s2, s3⟩ := hs
        rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨τ, os'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨d1, d2, d3, d4⟩ := directOps_sound h1 s1 s2 ha hb hc hn hq
        refine ⟨d1, d3, rfl, fun p hr hcu => ?_⟩
        obtain ⟨p₁, g, e1, e2, e3⟩ := d4 p hr
        have hpos : 0 < p.cu := cu_steps (k := 1) (by omega) (by omega)
        have c1 : (p.cu - 1).toInt = p.cu.toInt - 1 := cu_pred hpos
        have c2 : (p.cu - 1 - 10).toInt = p.cu.toInt - 11 := by
          have t : (10 : Int64).toInt = 10 := rfl
          rw [cu_sub (by rw [t]; decide) (by rw [t]; omega), c1, t]; omega
        have hr3 : p.regs[3]! = n := (hr.reg' 3 _ hc).2
        have call := hC.direct x f hf { p with cu := p.cu - 1, pc := σ.pc + 1 } g hr.psz (by rw [hr3]; exact s2) (by rw [hr3]; exact s3) (by show (10 : Int) ≤ (p.cu - 1).toInt; omega) e1
        refine ⟨{ ({ p with cu := p.cu - 1, pc := σ.pc + 1 } : VmState).setReg 0 0 with mem := g, cu := p.cu - 1 - 10 }, ?_, c2, rfl, rfl, ?_⟩
        · unfold stepInsn
          rw [ite_eq_right (not_le_zero hpos), ite_eq_right (by rw [hr.pc]; exact hlt), hr.pc, hi]
          show (match sys x { p with cu := p.cu - 1, pc := σ.pc + 1 } with | .cont st' => StepOutcome.cont st' | .halt c st' => .halt c { st' with pc := σ.pc }) = _
          rw [call]
        · have k := e2.setReg (d := 0) (by decide) (.const q.1 0)
          have er : (p₁.setReg 0 0).regs = (p.setReg 0 0).regs := congrArg VmState.regs (e3 0)
          have ef : (p₁.setReg 0 0).frames = (p.setReg 0 0).frames := congrArg VmState.frames (e3 0)
          exact {
            pc := rfl
            vars := k.vars
            psz := by show (p.setReg 0 0).regs.size = 11; rw [← er]; exact k.psz
            ssz := k.ssz
            regs := fun r hr' => by
              have := k.regs r hr'
              show Is _ _ ((p.setReg 0 0).regs[r]!)
              rw [← er]; exact this
            frames := by
              have := k.frames
              show FramesAre _ _ p.frames.toList.reverse
              exact ef ▸ this
            units := by
              intro v hv
              simp only [KSt.called, Option.map_eq_some_iff] at hv
              obtain ⟨u, hu, rfl⟩ := hv
              obtain ⟨u1, u2⟩ := hr.units u hu
              obtain ⟨v1, v2⟩ := d3 u u1
              exact ⟨Vl.ok_plus _ v1, by rw [Vl.ev_plus, v2]; exact units_eleven u2⟩
            cells := k.cells
            mem := k.mem
            bnds := k.bnds
            world := k.world
            own := k.own
            zero := k.zero }
      · cases h
    · cases h
  · cases h

end
end Trjitt.Decompile.Kind
