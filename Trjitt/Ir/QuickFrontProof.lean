import Trjitt.Ir.QuickFrontMain
import Trjitt.Ir.OptPresetProofs
import Trjitt.Ir.QuickFrontCalls
import Trjitt.Ir.QuickFrontCut
import Trjitt.Ir.TargetIrWfPasses

/-! # The front end of Quick is main's passes one after the other -/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold FusedPipeline

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.buildBarriers Trjitt.Ir.StackAliasFold.scanBarriersLoop from Trjitt.Ir.StackAliasFold
open_private Trjitt.Ir.FastFrontend.slotTag from Trjitt.Ir.FastFrontend

/-! ## What does not depend on the leaders or on the pass -/

theorem scan_leaders (p : PackedIrProg) (L : BitSet) : ∀ rem q bs a b, scanBarriersLoop { p with leaders := L } rem q bs a b = scanBarriersLoop p rem q bs a b
  | 0, _, _, _, _ => rfl
  | rem + 1, q, bs, a, b => by
    unfold scanBarriersLoop
    have e : ∀ r, ({ p with leaders := L } : PackedIrProg).getSlot r = p.getSlot r := fun _ => rfl
    simp only [e, scan_leaders p L rem]

theorem barriers_leaders (p : PackedIrProg) (L : BitSet) : buildBarriers { p with leaders := L } = buildBarriers p := scan_leaders p L _ _ _ _ _

theorem dec_call (lo hi : UInt64) : ((IrOpView.byte0 lo == 15) = true ↔ ∃ t, IrOpView.decodeSlot lo hi = .callImm t) ∧ ((IrOpView.byte0 lo == 16) = true ↔ ∃ t, IrOpView.decodeSlot lo hi = .callSyscall t) ∧
    ((IrOpView.byte0 lo == 17) = true ↔ ∃ r, IrOpView.decodeSlot lo hi = .callReg r) := by
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = t
  split <;> refine ⟨⟨fun a => ?_, fun ⟨_, a⟩ => ?_⟩, ⟨fun a => ?_, fun ⟨_, a⟩ => ?_⟩, ⟨fun a => ?_, fun ⟨_, a⟩ => ?_⟩⟩ <;>
    first | exact ⟨_, rfl⟩ | rfl | (cases a; done) | exact absurd a (by decide) | (rw [beq_iff_eq] at a; subst a; contradiction)

/-- The flags are read off the calls. -/
theorem flags_calls {p' p : PackedIrProg} (h : KeepsCalls p' p) : FastFrontend.buildCallFlagsCfg p' = FastFrontend.buildCallFlagsCfg p := by
  have tag : ∀ (x : PackedIrProg) q, ((slotTag x q == 15) = true ↔ ∃ t, x.getSlot q = .callImm t) ∧ ((slotTag x q == 16) = true ↔ ∃ t, x.getSlot q = .callSyscall t) ∧
      ((slotTag x q == 17) = true ↔ ∃ r, x.getSlot q = .callReg r) := by
    intro x q; exact dec_call _ _
  have same : ∀ q < p.numSlots, (slotTag p' q == 15) = (slotTag p q == 15) ∧ (slotTag p' q == 16) = (slotTag p q == 16) ∧ (slotTag p' q == 17) = (slotTag p q == 17) := by
    intro q hq
    obtain ⟨a1, a2, a3⟩ := tag p' q
    obtain ⟨b1, b2, b3⟩ := tag p q
    have hc := h.calls q hq
    refine ⟨Bool.eq_iff_iff.mpr ⟨fun x => ?_, fun x => ?_⟩, Bool.eq_iff_iff.mpr ⟨fun x => ?_, fun x => ?_⟩, Bool.eq_iff_iff.mpr ⟨fun x => ?_, fun x => ?_⟩⟩
    · obtain ⟨t, e⟩ := a1.mp x; exact b1.mpr ⟨t, (hc (.inl (by rw [e]; rfl))).symm.trans e⟩
    · obtain ⟨t, e⟩ := b1.mp x; exact a1.mpr ⟨t, (hc (.inr (by rw [e]; rfl))).trans e⟩
    · obtain ⟨t, e⟩ := a2.mp x; exact b2.mpr ⟨t, (hc (.inl (by rw [e]; rfl))).symm.trans e⟩
    · obtain ⟨t, e⟩ := b2.mp x; exact a2.mpr ⟨t, (hc (.inr (by rw [e]; rfl))).trans e⟩
    · obtain ⟨t, e⟩ := a3.mp x; exact b3.mpr ⟨t, (hc (.inl (by rw [e]; rfl))).symm.trans e⟩
    · obtain ⟨t, e⟩ := b3.mp x; exact a3.mpr ⟨t, (hc (.inr (by rw [e]; rfl))).trans e⟩
  have loop : ∀ rem q a b c, q + rem = p.numSlots → FastFrontend.callFlagsLoop p' rem q a b c = FastFrontend.callFlagsLoop p rem q a b c := by
    intro rem
    induction rem with
    | zero => intros; rfl
    | succ rem ih =>
      intro q a b c hq
      obtain ⟨s1, s2, s3⟩ := same q (by omega)
      unfold FastFrontend.callFlagsLoop
      dsimp only
      rw [s1, s2, s3]
      split
      · rfl
      · exact ih _ _ _ _ (by omega)
  unfold FastFrontend.buildCallFlagsCfg
  rw [h.num, loop _ 0 _ _ _ (by omega)]

theorem flags_leaders (p : PackedIrProg) (L : BitSet) : FastFrontend.buildCallFlagsCfg { p with leaders := L } = FastFrontend.buildCallFlagsCfg p := by
  have loop : ∀ rem q a b c, FastFrontend.callFlagsLoop { p with leaders := L } rem q a b c = FastFrontend.callFlagsLoop p rem q a b c := by
    intro rem
    induction rem with
    | zero => intros; rfl
    | succ rem ih =>
      intro q a b c
      unfold FastFrontend.callFlagsLoop
      dsimp only
      rw [ih]; rfl
  unfold FastFrontend.buildCallFlagsCfg
  rw [show ({ p with leaders := L } : PackedIrProg).numSlots = p.numSlots from rfl, loop]

/-! ## The split -/

open_private Trjitt.Ir.DirectEntries.shortWords from Trjitt.Ir.DirectEntries

/-- `cut` changes nothing where no block is long. -/
theorem cut_short (T lead : ByteArray) (n : Nat) (hn : n < 2 ^ 25) : ∀ k pc len, n - pc.toNat = k → len.toNat < 2 ^ 31 - (n - pc.toNat) → DirectEntries.allShort ⟨n, lead⟩ k pc.toNat len.toNat = true →
    cut T n.toUInt32 pc len lead = lead := by
  have hN : n.toUInt32.toNat = n := toUInt32_toNat (by omega)
  intro k
  induction k with
  | zero => intro pc len hk _ _; rw [cut, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]
  | succ k ih =>
    intro pc len hk hl h
    have p1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
    have l1 : (len + 1).toNat = len.toNat + 1 := u32_add_toNat (by show len.toNat + 1 < 2 ^ 32; omega)
    rw [cut, dite_eq_left (UInt32.lt_iff_toNat_lt.mpr (by omega)), Fuse.bitAt_eq n]
    unfold DirectEntries.allShort at h
    by_cases hb : (⟨n, lead⟩ : BitSet).test pc.toNat = true
    · rw [ite_eq_left hb] at h ⊢
      exact ih (pc + 1) 1 (by omega) (by show 1 < _; omega) (by rw [p1]; exact h)
    · rw [ite_eq_right hb] at h ⊢
      split at h
      · cases h
      · rename_i hs
        have : ¬ len ≥ 1023 := fun h' => hs (UInt32.le_iff_toNat_le.mp h')
        rw [decide_eq_false this, Bool.false_and, ite_eq_right Bool.false_ne_true]
        exact ih (pc + 1) (len + 1) (by omega) (by omega) (by rw [p1, l1]; exact h)

theorem starts_eq (T lead : ByteArray) {n : Nat} (hn : n < 2 ^ 25) : starts T lead n n.toUInt32 = if DirectEntries.allShortFast ⟨n, lead⟩ n then lead else cut T n.toUInt32 0 0 lead := by
  unfold starts
  by_cases h : shortWords lead (n / 64) 0 0 = true
  · rw [ite_eq_left h, ite_eq_left]
    unfold DirectEntries.allShortFast; rw [ite_eq_left h]
  · rw [ite_eq_right h]
    split
    · rename_i h2
      rw [DirectEntries.allShortFast_eq] at h2
      exact cut_short T lead n hn n 0 0 (Nat.sub_zero _) (by show 0 < 2 ^ 31 - (n - 0); omega) h2
    · rfl

/-! ## An accepted text -/

/-- The passes over a lifted program, by `cut` and `lower`. -/
theorem passes_eq {ver : Version} {cfg : AgaveConfig} {T : ByteArray} {n entry : Nat} {lead barr : ByteArray} {fl : UInt32} {p : PackedIrProg} (h : Lifted ver cfg T n entry lead barr fl p)
    (hb : (table ver).size = 1024) (hn : n.toUInt32.toNat < 2 ^ 27) (ht : T.size = 8 * n.toUInt32.toNat) :
    let L := if DirectEntries.allShortFast ⟨n, lead⟩ n then lead else cut T n.toUInt32 0 0 lead
    OptPreset.quick.pass.run p = ⟨ver, cfg, entry, n, lower T (table ver) hb L (if (fl &&& 4 != 0) = true then L else barr) n.toUInt32 hn ht (configOf ver cfg (fl &&& 4 != 0)) 0 0 0 n.toUInt32
      (grow .empty) (zeroByteArray (16 * n)), ⟨n, L⟩, T⟩ ∧ FastFrontend.buildCallFlagsCfg (OptPreset.quick.pass.run p) = summary fl := by
  intro L
  obtain ⟨c1, c2, c3, c4⟩ := Calls.cut_split h
  obtain ⟨slots, hp, hsz, hw⟩ := h.slab
  obtain ⟨b, hbar, hbs, hbt⟩ := h.barriers
  have hsm := h.small
  let C : Fuse.Ctx := ⟨ver, cfg, T, n, entry, L, b, slots, fl &&& 4 != 0⟩
  have hprog : (DirectEntries.splitBlocks.run p) = C.prog := by
    show { p with leaders := DirectEntries.splitSet p p.leaders } = _
    rw [c1, hp]; rfl
  have P : C.Ok := by
    refine ⟨h.text, h.small, hsz, hw, h.fine, ?_, c3 0 h.first, c4, fun q hq ht => c3 q (h.sub q hq (by rw [← hbt q hq]; exact ht))⟩
    show L.size = _
    rw [c2, h.leadSize, BitSet.size_empty]
  have hbar' : buildBarriers C.prog = (⟨C.n, C.barr⟩, C.hcr, false) := by
    have : C.prog = { p with leaders := ⟨n, L⟩ } := by rw [hp]; rfl
    rw [this, barriers_leaders, hbar]
  have hb2 : ∀ q < C.n, bitAt (if (fl &&& 4 != 0) = true then L else barr) q.toUInt32 = bitAt (if C.hcr then C.lead else C.barr) q.toUInt32 := by
    intro q hq
    have hq' : q.toUInt32.toNat = q := toUInt32_toNat (by have : C.n = n := rfl; omega)
    show bitAt (if (fl &&& 4 != 0) = true then L else barr) _ = bitAt (if (fl &&& 4 != 0) = true then L else b) _
    split
    · rfl
    · rw [Fuse.bitAt_eq n, Fuse.bitAt_eq n, hq']; exact (hbt q hq).symm
  have run := Fuse.quick_run P hbar' hb hb2 hn ht (by have := h.entryLt; show 0 < n; omega)
  have hrun : OptPreset.quick.pass.run p = optimizePackedQuick.run C.prog := by
    show optimizePackedQuick.run (DirectEntries.splitBlocks.run p) = _
    rw [hprog]
  refine ⟨hrun.trans run, ?_⟩
  rw [hrun, flags_calls (optimizePackedQuick_calls C.prog), ← h.flags]
  have : C.prog = { p with leaders := ⟨n, L⟩ } := by rw [hp]; rfl
  rw [this, flags_leaders]

/-- What `front` makes of the first walk's result, once that is right about the text `R`. -/
theorem finish {ver : Version} {cfg : AgaveConfig} {R rest : ByteArray} {n entry : Nat} (hn : n < 2 ^ 25) (he : entry < n) (hR : R.size = 8 * n.toUInt32.toNat) (small : n.toUInt32.toNat < 2 ^ 27)
    (hg : (Trjitt.Backend.X64Lazy.classes ver).size = 256) (hb : (table ver).size = 1024) {reg funcs : ByteArray} {r r' : Marks}
    (h' : mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n.toUInt32 small 0 0 R (((BitSet.empty n).set 0).set entry).bytes (((BitSet.empty n).set 0).set entry).bytes hR = r')
    (same : r.fine = r'.fine ∧ (r.fine = true → r.text = R ∧ r.lead = r'.lead ∧ r.barr = r'.barr ∧ r.flags = r'.flags) ∧ rest = R) :
    (if ht : (r.fine = true ∧ opcOr r.text entry.toUInt32 ≠ 0) ∧ r.text.size = 8 * n.toUInt32.toNat then
        let lead := starts r.text r.lead n n.toUInt32
        let hcr := r.flags &&& 4 != 0
        let slots := lower r.text (table ver) hb lead (if hcr then lead else r.barr) n.toUInt32 small ht.2 (configOf ver cfg hcr) 0 0 0 n.toUInt32 (grow .empty) (zeroByteArray (16 * n))
        (.ok (⟨ver, cfg, entry, n, slots, ⟨n, lead⟩, r.text⟩, summary r.flags) : Except VerifyError (PackedIrProg × CfgSummary))
      else byPasses ver cfg rest entry) = byPasses ver cfg R entry := by
  obtain ⟨s1, s2, s3⟩ := same
  by_cases ht : (r.fine = true ∧ opcOr r.text entry.toUInt32 ≠ 0) ∧ r.text.size = 8 * n.toUInt32.toNat
  · rw [dite_eq_left ht]
    obtain ⟨⟨hf, ho⟩, hs⟩ := ht
    obtain ⟨a1, a2, a3, a4⟩ := s2 hf
    obtain ⟨t, l, b, st, fl, fi⟩ := r
    rw [starts_eq _ _ hn]
    dsimp only at a1 a2 a3 a4 hf ho hs s1 ⊢
    subst a1 a2 a3 a4
    have hN : n.toUInt32.toNat = n := toUInt32_toNat (by omega)
    have h2 := h'
    rw [show (BitSet.empty n) = BitSet.empty n.toUInt32.toNat by rw [hN]] at h2
    obtain ⟨_, _, p, hp⟩ := Text.mark_lifted cfg (by rw [hN]; exact hn) (by rw [hN]; exact he) h2 (s1 ▸ hf) ho
    rw [hN] at hp
    obtain ⟨p1, p2⟩ := passes_eq hp hb small hs
    unfold byPasses
    rw [hp.lifted]
    show _ = Except.ok (OptPreset.quick.pass.run p, FastFrontend.buildCallFlagsCfg (OptPreset.quick.pass.run p))
    rw [p2, p1]
  · rw [dite_eq_right ht, s3]

theorem dite_eq_of {c : Prop} [Decidable c] {α : Type} {a : c → α} {b : ¬ c → α} {x : α} (h1 : ∀ h, a h = x) (h2 : ∀ h, b h = x) : dite c a b = x := by
  split
  · exact h1 _
  · exact h2 _

/-- **The front end of Quick gives what main's verifier, lift and passes give**, for every text, every table of calls and every entry point: the same program and flags, or the same error. -/
theorem front_eq (ver : Version) (cfg : AgaveConfig) (calls : Option (ByteArray × ByteArray)) (text : ByteArray) (entryPc : Nat) :
    front ver cfg calls text entryPc = (do
      let ir := OptPreset.quick.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg (callsOf ver calls text) entryPc)
      return (ir, FastFrontend.buildCallFlagsCfg ir)) := by
  show _ = byPasses ver cfg (callsOf ver calls text) entryPc
  unfold front
  dsimp only
  refine dite_eq_of (fun h => ?_) (fun _ => rfl)
  · obtain ⟨⟨hsm, hsz, hg, hb⟩, he, hk, hf, hz, _⟩ := h
    have hn : text.size / 8 < 2 ^ 25 := by omega
    have small : (text.size / 8).toUInt32.toNat < 2 ^ 27 := by omega
    have h31 : (text.size / 8).toUInt32.toNat ≤ 2 ^ 31 := by omega
    by_cases hr : (calls.isNone || ver.staticSyscalls) = true
    · -- the calls are resolved
      have hR : callsOf ver calls text = text := by
        unfold callsOf
        cases calls with
        | none => rfl
        | some c =>
          have hs : ver.staticSyscalls = true := by simpa using hr
          have : (ver == Version.v3) = true := by cases ver <;> first | rfl | (cases hs)
          exact LegacyRegistry.resolveLegacyCalls_staticSyscalls_id ver _ _ _ this
      rw [hR]
      simp only [hr, ↓reduceIte]
      have F := fun reg funcs =>
        have ht := Calls.mark_text ver reg funcs _ hg (text.size / 8).toUInt32 small text (((BitSet.empty (text.size / 8)).set 0).set entryPc).bytes
          (((BitSet.empty (text.size / 8)).set 0).set entryPc).bytes hsz 0 0
        finish (cfg := cfg) hn he hsz small hg hb (reg := reg) (funcs := funcs) rfl ⟨rfl, fun _ => ⟨ht, rfl, rfl, rfl⟩, ht⟩
      exact F _ _
    · have hr' : (calls.isNone || ver.staticSyscalls) = false := Bool.eq_false_iff.mpr hr
      rw [Bool.or_eq_false_iff] at hr'
      obtain ⟨c1, c2⟩ := hr'
      cases calls with
      | none => cases c1
      | some c =>
        obtain ⟨keys, funcs⟩ := c
        have hz := hz.resolve_left hr
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at hz ⊢
        have hsR : (LegacyRegistry.resolveLegacyCalls ver keys funcs text).size = 8 * (text.size / 8).toUInt32.toNat := by rw [LegacyRegistry.resolveLegacyCalls_size]; exact hsz
        have M := Calls.mark_calls hk hf hz ver c2 _ hg rfl (text.size / 8).toUInt32 small hsm h31 .empty .empty text (((BitSet.empty (text.size / 8)).set 0).set entryPc).bytes (((BitSet.empty (text.size / 8)).set 0).set entryPc).bytes hsz hsR
        have F := finish (cfg := cfg) hn he hsR small hg hb rfl M
        exact F

#trjitt_verify_axioms front_eq

end Trjitt.Ir.QuickFront
