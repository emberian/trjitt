import Trjitt.Ir.QuickFrontNext

/-! # The end of a group -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.Walk Trjitt.Ir.FusedPipeline.Walk.n Trjitt.Ir.FusedPipeline.Walk.r10Win Trjitt.Ir.FusedPipeline.Walk.src Trjitt.Ir.FusedPipeline.Walk.count
  from Trjitt.Ir.FrameWindowScan

/-- `W` is main's walk over the folded program of `C`. -/
structure MainOk (C : Ctx) {p1 : PackedIrProg} {mprot : BitSet} (W : Walk p1 mprot) : Prop where
  ver   : p1.version = C.ver
  cfg   : p1.cfg = C.cfg
  num   : (Walk.n W).toNat = C.n
  win   : Walk.r10Win W = C.win10
  src   : Walk.src W = .leaders C.L
  count : Walk.count W = Walk.n W
  mp    : mprot = BitSet.empty 0
  size  : ∀ s : Lowered p1 mprot, s.1.size = 16 * C.n

/-- An access through a window has another tag. -/
theorem winLo_tag (s : UInt64) (x : UInt32) (w : Bool) : IrOpView.byte0 (winLo s ((if w then 274 else 18) - ((x.toUInt64 ◁ 48) ^^^ 0x8000000000000000))) = IrOpView.byte0 s + 18 := by
  show (winLo s ((if w then 274 else 18) - ((x.toUInt64 ◁ 48) ^^^ 0x8000000000000000))).toUInt8 = s.toUInt8 + 18
  unfold winLo
  have h48 : (x.toUInt64 ◁ 48).toUInt8 = 0 := by
    apply UInt8.toNat_inj.mp
    show (x.toUInt64 <<< 48).toUInt8.toNat = 0
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftLeft, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftLeft_eq]; omega
  rw [UInt64.toUInt8_add, UInt64.toUInt8_add, UInt64.toUInt8_add, UInt64.toUInt8_and, UInt64.toUInt8_and, UInt64.toUInt8_sub, UInt64.toUInt8_xor, h48,
    show (0xFF00 : UInt64).toUInt8 = 0 by decide, show (0xFFFF000000000000 : UInt64).toUInt8 = 0 by decide, show (0x8000000000000000 : UInt64).toUInt8 = 0 by decide]
  cases w <;> simp

theorem grouped_cases {win10 : Bool} {f : Nat → UInt64} {b e q : Nat} (hq : b ≤ q ∧ q < e) :
    (isCand win10 (f q) = false ∧ grouped win10 f b e q = f q) ∨ (isCand win10 (f q) = true ∧ IrOpView.byte0 (grouped win10 f b e q) = IrOpView.byte0 (f q) + 18) := by
  have h := winOf_isSome (win10 := win10) (f := f) (b := b) (e := e) (q := q)
  cases hc : isCand win10 (f q) with
  | false =>
    left
    refine ⟨rfl, ?_⟩
    unfold grouped
    cases hw : winOf win10 f b e q with
    | none => rfl
    | some a => rw [hw] at h; have := (h.mp rfl).2.2; rw [hc] at this; cases this
  | true =>
    right
    refine ⟨rfl, ?_⟩
    have := h.mpr ⟨hq.1, hq.2, hc⟩
    unfold grouped
    cases hw : winOf win10 f b e q with
    | none => rw [hw] at this; cases this
    | some a =>
      dsimp only
      unfold winOf at hw
      dsimp only at hw
      rw [Option.map_eq_some_iff] at hw
      obtain ⟨c, _, hw⟩ := hw
      rw [← hw]; exact winLo_tag _ _ _

section
variable {C : Ctx} {p1 : PackedIrProg} {mprot : BitSet} {W : Walk p1 mprot} {R s : Lowered p1 mprot} {pc g b : UInt32} {m lw : UInt64} {t out : ByteArray}

/-- Where main's group ends. -/
theorem group_end (P : C.Ok) (Y : MainOk C W) (I : Inv C W R pc m lw g t out b s) (hb : b.toNat < pc.toNat)
    (hend : pc.toNat < C.n → C.L.test pc.toNat = true ∧ quickLoadContinuation C.L s.1 pc = false) (hn : (Walk.n W).toNat < 2 ^ 27) :
    nextGroup C.L s.1 (Walk.n W) (b + 1) hn = pc := by
  have hsm := P.small
  have hle := I.le
  have hN := Y.num
  have b1 : (b + 1).toNat = b.toNat + 1 := add_nat (k := 1) (by decide) (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := nextGroup_spec C.L s.1 (Walk.n W) hn _ (b + 1) rfl (by omega)
  generalize nextGroup C.L s.1 (Walk.n W) (b + 1) hn = e at a1 a2 a3 a4 ⊢
  apply UInt32.toNat_inj.mp
  rcases Nat.lt_trichotomy e.toNat pc.toNat with h | h | h
  · obtain ⟨c1, c2⟩ := a3 (UInt32.lt_iff_toNat_lt.mpr (by omega))
    rw [I.cont e (by omega) h c1] at c2; cases c2
  · exact h
  · obtain ⟨c1, c2⟩ := hend (by omega)
    rw [a4 pc (by omega) (UInt32.lt_iff_toNat_lt.mpr h) c1] at c2; cases c2

/-- Main goes on to the group at `pc`. -/
theorem main_move (P : C.Ok) (Y : MainOk C W) (I : Inv C W R pc m lw g t out b s) (hb : b.toNat < pc.toNat) (hbl : C.L.test b.toNat = true)
    (hend : pc.toNat < C.n → C.L.test pc.toNat = true ∧ quickLoadContinuation C.L s.1 pc = false) :
    ∃ s', At W R pc s' ∧ (∀ q, b.toNat ≤ q → q < pc.toNat → (loW s'.1 q, hiW s'.1 q) = (grouped C.win10 C.F b.toNat pc.toNat q, (C.S q).2)) ∧
      ∀ q, ¬ (b.toNat ≤ q ∧ q < pc.toNat) → (loW s'.1 q, hiW s'.1 q) = (loW s.1 q, hiW s.1 q) := by
  have hsm := P.small
  have hle := I.le
  have hN := Y.num
  have ok : SlotsOk (loW s.1) (hiW s.1) b.toNat pc.toNat := Ctx.slots_ok P hbl hb hle (fun h => (hend h).1) I.sfold
  obtain ⟨s', h1, _, h3⟩ := at_step Y.src Y.count (by omega) Y.mp I.at' (UInt32.lt_iff_toNat_lt.mpr (by omega)) (group_end P Y I hb hend (by omega)) (UInt32.lt_iff_toNat_lt.mpr hb)
    (UInt32.le_iff_toNat_le.mpr (by omega)) ok
  refine ⟨s', h1, fun q a1 a2 => ?_, fun q a => ?_⟩
  · obtain ⟨c1, c2⟩ := h3 q
    rw [c1, c2, ite_eq_left ⟨a1, a2⟩, Y.ver, Y.cfg, Y.win]
    have e : ∀ k, b.toNat ≤ k → k < pc.toNat → fr C.ver C.cfg (loW s.1 k) = C.F k := fun k k1 k2 => by
      have : loW s.1 k = (C.S k).1 := congrArg Prod.fst (I.sfold k k1 (by omega))
      rw [this]; rfl
    rw [grouped_congr e ⟨a1, a2⟩]
    have : hiW s.1 q = (C.S q).2 := congrArg Prod.snd (I.sfold q a1 (by omega))
    rw [this]
  · obtain ⟨c1, c2⟩ := h3 q; rw [c1, c2, ite_eq_right a]

/-- A finished slot of the group with its macro. -/
theorem group_done (P : C.Ok) {q : Nat} (hqn : q < C.n) {b e : Nat} (hq : b ≤ q ∧ q < e) :
    withMac C.M (grouped C.win10 C.F b e q, (C.S q).2) q = if isCand C.win10 (C.F q) = true then (grouped C.win10 C.F b e q, (C.S q).2) else C.wait q := by
  rcases grouped_cases (win10 := C.win10) (f := C.F) hq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rw [h1, h2, ite_eq_right Bool.false_ne_true]; rfl
  · rw [ite_eq_left h1]
    rcases withMac_cases P hqn (grouped C.win10 C.F b e q, (C.S q).2) with h | ⟨_, h⟩
    · exact h
    · have := (cand_acc (lo := (C.S q).1) (ver := C.ver) (cfg := C.cfg) h1).2
      rcases h with h | h <;> rw [h] at this <;> exact absurd this (by decide)

/-- The invariant with a new group at `pc`, once the slots in front of it are finished. -/
theorem Inv.regroup (P : C.Ok) (Y : MainOk C W) (I : Inv C W R pc m lw g t out b s) (hb : b.toNat < pc.toNat) (hbl : C.L.test b.toNat = true)
    (hend : pc.toNat < C.n → C.L.test pc.toNat = true ∧ quickLoadContinuation C.L s.1 pc = false) {t' out' : ByteArray} {g' : UInt32} (hg : g'.toNat = C.n)
    (ht : 2144 ≤ t'.size) (htab : ∀ i < 10, baReadU32LE t' (4 * i) = baReadU32LE t (4 * i)) (hsz : out'.size = 16 * C.n)
    (hout : ∀ q, b.toNat ≤ q → q < pc.toNat → (loW out' q, hiW out' q) = if isCand C.win10 (C.F q) = true then (grouped C.win10 C.F b.toNat pc.toNat q, (C.S q).2) else C.wait q)
    (hrest : ∀ q < C.n, ¬ (b.toNat ≤ q ∧ q < pc.toNat) → (loW out' q, hiW out' q) = (loW out q, hiW out q)) : ∃ s', Inv C W R pc m lw g' t' out' pc s' := by
  obtain ⟨s', h1, h2, h3⟩ := main_move P Y I hb hbl hend
  have hle := I.le
  refine ⟨s', I.le, I.op, rel_table I.rel htab, I.low, ht, I.word, I.mac, hsz, fun q a1 a2 => ?_, fun q a1 a2 => absurd a2 (by omega), fun q a1 => ?_, h1, Nat.le_refl _, fun q a1 a2 => ?_,
    fun q a1 a2 => ?_, fun c a1 a2 => absurd a2 (by omega), fun q a1 a2 => absurd a2 (by omega), .inl hg⟩
  · rw [hrest q a2 (by omega)]; exact I.zero q a1 a2
  · by_cases hq : b.toNat ≤ q
    · rw [hout q hq a1, h2 q hq a1, group_done P (by omega) ⟨hq, a1⟩]
    · rw [hrest q (by omega) (by omega), h3 q (by omega)]; exact I.done q (by omega)
  · rw [h3 q (by omega)]; exact I.sfold q (by omega) a2
  · by_cases hq : b.toNat ≤ q
    · have e : loW s'.1 q = _ := congrArg Prod.fst (h2 q hq a1)
      rw [e] at a2 ⊢
      rcases grouped_cases (win10 := C.win10) (f := C.F) ⟨hq, a1⟩ with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rw [show (grouped C.win10 C.F b.toNat pc.toNat q, (C.S q).2).1 = C.F q from c2] at a2 ⊢
        intro h3
        have : isCand C.win10 (C.F q) = true := by
          unfold isCand
          rw [ev_acc (by rw [a2]; decide), show baseW (C.F q) = IrOpView.byte3 (C.F q) by unfold baseW; rw [a2]; rfl, decide_eq_true h3]; rfl
        rw [this] at c1; cases c1
      · have := (cand_acc (lo := (C.S q).1) (ver := C.ver) (cfg := C.cfg) c1)
        have h7 : IrOpView.byte0 (C.F q) - 7 < 3 := by have e : C.F q = (C.S q).1 := this.1; rw [e]; exact this.2
        have a2 : IrOpView.byte0 (grouped C.win10 C.F b.toNat pc.toNat q) = 7 := a2
        rw [c2] at a2
        rcases three_tags h7 with e | e | e <;> rw [e] at a2 <;> exact absurd a2 (by decide)
    · have e : loW s'.1 q = _ := congrArg Prod.fst (h3 q (by omega))
      rw [e] at a2 ⊢; exact I.sdone q (by omega) a2

/-- The end of a group in which no access may use a window. -/
theorem Inv.quiet (P : C.Ok) (Y : MainOk C W) (I : Inv C W R pc m lw g t out b s) (hb : b.toNat < pc.toNat) (hbl : C.L.test b.toNat = true)
    (hend : pc.toNat < C.n → C.L.test pc.toNat = true ∧ quickLoadContinuation C.L s.1 pc = false) (hg : g.toNat = C.n) : ∃ s', Inv C W R pc m lw g t out pc s' := by
  refine I.regroup P Y hb hbl hend hg I.tsize (fun _ _ => rfl) I.size (fun q a1 a2 => ?_) (fun _ _ _ => rfl)
  rw [I.none q a1 a2 (.inl hg), ite_eq_right Bool.false_ne_true]; exact I.open' q a1 a2

/-- The end of a group whose accesses get their windows. -/
theorem Inv.flushed (P : C.Ok) (Y : MainOk C W) (I : Inv C W R pc m lw g t out b s) (hbl : C.L.test b.toNat = true)
    (hend : pc.toNat < C.n → C.L.test pc.toNat = true ∧ quickLoadContinuation C.L s.1 pc = false) (hg : g.toNat ≠ C.n) {w : Bool} (hw : w = C.win10) :
    ∃ s', Inv C W R pc m lw C.n.toUInt32 (windows out w g pc t) (flush (windows out w g pc t) out) pc s' := by
  subst hw
  obtain ⟨g1, g2⟩ := I.first.resolve_left hg
  have hle := I.le
  have hsm := P.small
  have low : ∀ q, b.toNat ≤ q → q < pc.toNat → loW out q = (C.wait q).1 := fun q a1 a2 => congrArg Prod.fst (I.open' q a1 a2)
  have high : ∀ q, b.toNat ≤ q → q < pc.toNat → hiW out q = (C.wait q).2 := fun q a1 a2 => congrArg Prod.snd (I.open' q a1 a2)
  have ev : ∀ q, b.toNat ≤ q → q < pc.toNat → evOf C.win10 (loW out q) = evOf C.win10 (C.F q) := by
    intro q a1 a2
    rw [low q a1 a2]
    rcases Ctx.wait_facts P (q := q) (by omega) with h | ⟨_, _, _, h⟩
    · rw [h]
    · exact h
  have evok : ∀ q, g.toNat ≤ q → q < pc.toNat → EvOk C.win10 (loW out q) := by
    intro q a1 a2 b' x y h
    rw [ev q (by omega) a2] at h
    exact ev_ok (win10 := C.win10) (ver := C.ver) (cfg := C.cfg) (Ctx.word_ok P (q := q) (by omega)) b' x y h
  obtain ⟨f1, f2, f3, f4⟩ := flush_windows (win10 := C.win10) (n := C.n) (by omega) (by rw [I.size]; exact Nat.le_refl _) (Nat.le_of_lt g2) hle I.tsize evok
  have hwin : ∀ q, g.toNat ≤ q → q < pc.toNat → winOf C.win10 (loW out) g.toNat pc.toNat q = winOf C.win10 C.F b.toNat pc.toNat q := by
    intro q _ _
    rw [winOf_congr (f' := C.F) fun k k1 k2 => ev k (by omega) k2]
    exact (winOf_start g1 (Nat.le_of_lt g2) (fun k k1 k2 => I.none k k1 (by omega) (.inr k2)) q).symm
  refine I.regroup P Y (by omega) hbl hend (toUInt32_toNat (by omega)) f1 (fun i hi => f2 i hi) (by rw [f3]; exact I.size) (fun q a1 a2 => ?_) (fun q a1 a2 => ?_)
  · obtain ⟨c1, c2⟩ := f4 q
    rw [c1, c2]
    by_cases hq : g.toNat ≤ q
    · rw [ite_eq_left ⟨hq, a2⟩]
      have hgr : grouped C.win10 (loW out) g.toNat pc.toNat q = match winOf C.win10 C.F b.toNat pc.toNat q with | some a => winLo (loW out q) a | Option.none => loW out q := by
        unfold grouped; rw [hwin q hq a2]; cases winOf C.win10 C.F b.toNat pc.toNat q <;> rfl
      rw [hgr]
      have hs := winOf_isSome (win10 := C.win10) (f := C.F) (b := b.toNat) (e := pc.toNat) (q := q)
      cases hc : isCand C.win10 (C.F q) with
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases hw : winOf C.win10 C.F b.toNat pc.toNat q with
        | none => rw [low q a1 a2, high q a1 a2]
        | some a => rw [hw] at hs; have := (hs.mp rfl).2.2; rw [hc] at this; cases this
      | true =>
        rw [ite_eq_left rfl]
        -- an access is no macro
        have hwait : C.wait q = (C.F q, (C.S q).2) := by
          rcases withMac_cases P (q := q) (by omega) (C.F q, (C.S q).2) with h | ⟨_, h⟩
          · exact h
          · have := (cand_acc (lo := (C.S q).1) (ver := C.ver) (cfg := C.cfg) hc).2
            rcases h with h | h <;> rw [h] at this <;> exact absurd this (by decide)
        rw [low q a1 a2, high q a1 a2, hwait]
        unfold grouped
        cases winOf C.win10 C.F b.toNat pc.toNat q <;> rfl
    · rw [ite_eq_right (by omega), I.none q a1 a2 (.inr (by omega)), ite_eq_right Bool.false_ne_true, low q a1 a2, high q a1 a2]
  · obtain ⟨c1, c2⟩ := f4 q
    rw [c1, c2, ite_eq_right (by omega)]

end
end Trjitt.Ir.QuickFront.Fuse
