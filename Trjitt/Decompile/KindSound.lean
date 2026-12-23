-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.AxiomGate
import Trjitt.Decompile.KindInsn

/-!
# What an accepted graph is worth

`certifyKind_sound`: on any memory of the right shape, where an accepted graph gives an answer, the program run from its entry gives
that answer: the same value, the same units, and the same bytes in every region but the stack and the heap. A miss promises nothing.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

section
variable {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims}

/-! ## Arriving at a node -/

theorem Vl.ev_sub {args : Array Vl} {ρ : Vals} (x : Vl) (h : x.ok args.size = true) : (x.sub args).ev ρ = x.ev (args.map (·.ev ρ)) := by
  cases x with
  | k c => rfl
  | v i c =>
    have hi : i < args.size := by simpa [Vl.ok] using h
    rw [Vl.sub, Vl.ev_plus]
    show _ = (args.map (·.ev ρ)).getD i 0 + c
    simp [Array.getD_eq_getD_getElem?, hi]

theorem ent_is {args : Array Vl} {ρ : Vals} {want have_ : Option Vl} {y : UInt64} (h : entReg args want have_ = true) (hw : ∀ x, want = some x → x.ok args.size = true)
    (hv : Is ρ have_ y) : Is (args.map (·.ev ρ)) want y := by
  intro x hx
  subst hx
  simp only [entReg, beq_iff_eq] at h
  obtain ⟨-, h2⟩ := hv _ h
  exact ⟨by simpa using hw x rfl, by rw [h2, Vl.ev_sub _ (hw x rfl)]⟩

theorem optOk_some {n : Nat} {x : Option Vl} (h : optOk n x = true) : ∀ v, x = some v → v.ok n = true := by
  intro v hv; subst hv; exact h

theorem ent_frames {args : Array Vl} {ρ : Vals} {n : Nat} {sf : List KFrame} {pf : List CallFrame} (hF : FramesAre ρ sf pf) (hn : args.size = n) :
    ∀ {tf : List KFrame}, (tf.all fun f => optOk n f.r6 && optOk n f.r7 && optOk n f.r8 && optOk n f.r9) = true → sf.length = tf.length →
      ((tf.zip sf).all fun q => entFrame args q.1 q.2) = true → FramesAre (args.map (·.ev ρ)) tf pf := by
  induction hF with
  | nil =>
    intro tf _ h6 _
    cases tf with
    | nil => exact .nil
    | cons _ _ => simp at h6
  | cons hf _ ih =>
    intro tf w2 h6 h7
    cases tf with
    | nil => simp at h6
    | cons g tl =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h7 w2
      obtain ⟨h7a, h7b⟩ := h7
      obtain ⟨⟨⟨⟨a6, a7⟩, a8⟩, a9⟩, w2b⟩ := w2
      refine .cons ?_ (ih w2b (by simpa using h6) h7b)
      unfold entFrame at h7a
      simp only [Bool.and_eq_true, beq_iff_eq] at h7a
      obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := h7a
      rw [← hn] at a6 a7 a8 a9
      exact ⟨hf.ret.trans b1.symm, ent_is b3 (optOk_some a6) hf.r6, ent_is b4 (optOk_some a7) hf.r7, ent_is b5 (optOk_some a8) hf.r8,
        ent_is b6 (optOk_some a9) hf.r9, hf.r10.trans b2.symm⟩

theorem entails_sound {σ τ : KSt} {args : Array Vl} {ρ : Vals} {m : GuestMem} {p : VmState} (hw : τ.wf L = true) (h : entails σ τ args = true)
    (hr : KRel L σ ρ m p) : KRel L τ (args.map (·.ev ρ)) m p := by
  unfold entails at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h12⟩, h11⟩ := h
  unfold KSt.wf at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  have hsz : (args.map (·.ev ρ)).size = τ.n := by simp [h2]
  refine ⟨hr.pc.trans h1, hsz, hr.psz, h4, ?_, ?_, ?_, ?_, ?_, ?_, hr.world, ?_, ?_⟩
  · intro r hr'
    rw [List.all_eq_true] at h5
    refine ent_is (h5 r (List.mem_range.mpr hr')) (fun x hx => ?_) (hr.regs r hr')
    rw [h2]
    rw [Array.all_eq_true] at w1
    have hlt : r < τ.regs.size := by omega
    have := w1 r hlt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at hx
    exact optOk_some this x hx
  · exact ent_frames hr.frames h2 w2 h6 h7
  · have hu : τ.units.ok args.size = true := by rw [h2]; exact w3
    exact ⟨by rw [hsz]; exact w3, by rw [hr.units.2, h8, Vl.ev_sub _ hu]⟩
  · intro c hc
    rw [List.all_eq_true] at h9 w4
    have := h9 c hc
    rw [beq_iff_eq] at this
    have w := w4 c hc
    rw [Bool.and_eq_true] at w
    obtain ⟨-, g⟩ := find_sound hr.cells this
    rw [Vl.ev_sub _ (by rw [h2]; exact w.1), Vl.ev_sub _ (by rw [h2]; exact w.2)] at g
    exact ⟨by rw [hsz]; exact w.1, by rw [hsz]; exact w.2, g⟩
  · refine hr.mem.mono fun a ⟨s, hs, ha⟩ => ?_
    rw [List.all_eq_true] at h10
    have := h10 s hs
    rw [List.any_eq_true] at this
    obtain ⟨t, ht, hc⟩ := this
    rw [decide_eq_true_eq] at hc
    exact ⟨t, ht, by omega, by omega⟩
  · intro b hb
    rw [List.all_eq_true] at h11 w5
    have w := w5 b hb
    have := h11 b hb
    split at this
    · rename_i l h hs
      rw [decide_eq_true_eq] at this
      have g := span_sound hr.bnds hs
      rw [Vl.ev_sub _ (by rw [h2]; exact w)] at g
      exact ⟨by rw [hsz]; exact w, by rw [UInt64.le_iff_toNat_le]; omega, by rw [UInt64.le_iff_toNat_le]; omega⟩
    · cases this
  · rintro a ⟨s, hs, h1, h2⟩
    rw [List.all_eq_true] at w0
    have := w0 s hs
    unfold Lims.own at this
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    unfold OwnAddr
    omega
  · rintro a ⟨s, hs, h1, h2⟩
    rw [List.all_eq_true] at h12
    have := h12 s hs
    rw [List.any_eq_true] at this
    obtain ⟨t, ht, hc⟩ := this
    rw [decide_eq_true_eq] at hc
    exact hr.zero a ⟨t, ht, by omega, by omega⟩

/-! ## A tree -/

/-- `k` steps of the machine. -/
inductive Steps (P : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → VmState → Prop
  | nil (p) : Steps P sys 0 p p
  | cons {k p q r} : stepInsn P sys p = .cont q → Steps P sys k q r → Steps P sys (k + 1) p r

theorem Steps.trans {j k : Nat} {p q r : VmState} (h : Steps P sys j p q) (g : Steps P sys k q r) : Steps P sys (j + k) p r := by
  induction h with
  | nil => simpa using g
  | cons h _ ih => rw [Nat.add_right_comm]; exact .cons h (ih g)

theorem Steps.run {k n : Nat} {p q : VmState} (h : Steps P sys k p q) : runFuel P sys (k + n) p = runFuel P sys n q := by
  induction h with
  | nil => simp
  | cons h _ ih => rw [Nat.add_right_comm, runFuel, h]; exact ih

theorem cu_steps {c : Int64} {k : Nat} (h : (k : Int) ≤ c.toInt) (hk : 0 < k) : 0 < c := by
  rw [Int64.lt_iff_toInt_lt]
  have : (0 : Int64).toInt = 0 := rfl
  omega

theorem cu_pred {c : Int64} (h : 0 < c) : (c - 1).toInt = c.toInt - 1 := by
  rw [Int64.lt_iff_toInt_lt] at h
  have h0 : (0 : Int64).toInt = 0 := rfl
  have h1 : (1 : Int64).toInt = 1 := rfl
  have h2 := Int64.toInt_lt c
  rw [Int64.toInt_sub, h1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `k` less, in 64 bits. -/
def less (u : UInt64) (k : Nat) : UInt64 := u - UInt64.ofNat k

theorem sub_two (u a b : UInt64) : u - a - b = u - (a + b) := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
theorem sub_one' (u : UInt64) : u + (0 - 1) = u - 1 := by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_ofNat]; bv_omega

theorem less_zero (u : UInt64) : less u 0 = u := by simp [less]
theorem less_less (u : UInt64) (j k : Nat) : less (less u j) k = less u (j + k) := by
  simp only [less, UInt64.ofNat_add, sub_two]
theorem less_succ (u : UInt64) (k : Nat) : less u (k + 1) = less (u + (0 - 1)) k := by
  rw [Nat.add_comm, ← less_less, sub_one']; rfl
theorem less_toNat (u : UInt64) (k : Nat) (h : k < 2 ^ 64) : (less u k).toNat = (u.toNat + (2 ^ 64 - k)) % 2 ^ 64 := by
  have : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' h
  rw [less, UInt64.toNat_sub, this, Nat.add_comm]

/-- The units a tree's result names: `k` less than at its start. -/
def Units (A : Array KSt) (u : UInt64) (k : Nat) : Res → Prop
  | .jump j ρ' _ => ∃ τ : KSt, A[j]? = some τ ∧ ρ'.size = τ.n ∧ τ.units.ok ρ'.size = true ∧ τ.units.ev ρ' = less u k
  | .done _ v _ => 0 < k ∧ v = less u k

theorem toInt_pred_le {a b : Int} {k : Nat} (h : ((k + 1 : Nat) : Int) ≤ a) (e : b = a - 1) : (k : Int) ≤ b := by omega
theorem cu_first {c : Int64} {k : Nat} (h : ((k + 1 : Nat) : Int) ≤ c.toInt) : 0 < c := cu_steps h (Nat.succ_pos k)

/-- What the program does while the graph runs a tree: `k` instructions. -/
def Does (P : VerifiedProgram) (sys : SyscallHandler) (L : Lims) (A : Array KSt) (p : VmState) (k : Nat) : Res → Prop
  | .jump j ρ' m' => ∃ q, Steps P sys k p q ∧ q.cu.toInt = p.cu.toInt - k ∧ ∀ τ, A[j]? = some τ → KRel L τ ρ' m' q
  | .done r _ m' => ∃ q z, Steps P sys (k - 1) p q ∧ stepInsn P sys q = .halt .ok z ∧ z.getReg 0 = r ∧ z.cu.toInt = p.cu.toInt - k ∧ World L z.mem ∧ MemRel (OwnAddr L) z.mem m'

theorem Does.cons {A : Array KSt} {p q : VmState} {k : Nat} (h : stepInsn P sys p = .cont q) (hc : 0 < p.cu) (hq : q.cu = p.cu - 1) :
    ∀ {res : Res}, (∀ r v m', res = .done r v m' → 0 < k) → Does P sys L A q k res → Does P sys L A p (k + 1) res := by
  have hcu : q.cu.toInt = p.cu.toInt - 1 := by rw [hq]; exact cu_pred hc
  intro res
  cases res with
  | jump j ρ' m' =>
    rintro - ⟨z, h1, h2, h3⟩
    exact ⟨z, .cons h h1, by omega, h3⟩
  | done r v m' =>
    rintro hk ⟨z, w, h1, h2, h3, h4, h5⟩
    have := hk r v m' rfl
    refine ⟨z, w, ?_, h2, h3, by omega, h5⟩
    rw [show k + 1 - 1 = (k - 1) + 1 by omega]
    exact .cons h h1

theorem entails_units {L : Lims} {σ τ : KSt} {args : Array Vl} {ρ : Vals} (hw : τ.wf L = true) (h : entails σ τ args = true) :
    (args.map (·.ev ρ)).size = τ.n ∧ τ.units.ok (args.map (·.ev ρ)).size = true ∧ τ.units.ev (args.map (·.ev ρ)) = σ.units.ev ρ := by
  unfold entails at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h8⟩, -⟩, -⟩, -⟩, -⟩ := h
  unfold KSt.wf at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨-, w3⟩, -⟩, -⟩ := hw
  have hsz : (args.map (·.ev ρ)).size = τ.n := by simp [h2]
  exact ⟨hsz, by rw [hsz]; exact w3, by rw [h8, Vl.ev_sub _ (by rw [h2]; exact w3)]⟩

set_option maxRecDepth 4000 in
/-- **A tree**: the program follows it to its end. -/
theorem chk_sound (hg : P.cfg.enableStackFrameGaps = false) {A : Array KSt} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true) :
    ∀ (n : Nat) (σ : KSt) (t : GTree) (ρ : Vals) (m : GuestMem) (res : Res), chk P L A n σ t = true → gtree P.version t ρ m = some res → ρ.size = σ.n →
      σ.units.ok ρ.size = true → ∃ k, k ≤ n ∧ Units A (σ.units.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L A p k res
  | 0, σ, t, ρ, m, res, h, _, _, _ => by simp [chk] at h
  | n + 1, σ, t, ρ, m, res, h, ht, hn, hu => by
    unfold chk at h
    split at h
    · simp [gtree] at ht
    · rename_i a lo hi t'
      rw [Bool.and_eq_true] at h
      obtain ⟨ha, h⟩ := h
      simp only [gtree, gop, Option.bind_eq_some_iff] at ht
      obtain ⟨q, hq, ht⟩ := ht
      split at hq
      · rename_i hb
        cases hq
        obtain ⟨k, h1, h2, h3⟩ := chk_sound hg hA n _ t' ρ m res h ht hn hu
        refine ⟨k, by omega, h2, fun p hr hc => h3 p { hr with bnds := fun b hb' => ?_ } hc⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact ⟨by rw [hn]; exact ha, hb.1, hb.2⟩
        · exact hr.bnds b hb'
      · cases hq
    · rename_i t' _ _
      dsimp only at h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · rename_i j args
          split at h
          · rename_i τ hτ
            simp only [gtree, Option.some.injEq] at ht
            subst ht
            obtain ⟨g1, g2, g3⟩ := entails_units (ρ := ρ) (hA _ τ hτ) h
            refine ⟨0, by omega, ⟨τ, hτ, g1, g2, by rw [less_zero]; exact g3⟩, fun p hr _ => ⟨p, .nil p, by simp, fun τ' hτ' => ?_⟩⟩
            rw [hτ] at hτ'; cases hτ'
            exact entails_sound (hA _ τ hτ) h hr
          · cases h
        · cases h
      · have one : ∀ σ' t'', Follow P sys L σ σ' t'' ρ m res → chk P L A n σ' t'' = true →
            ∃ k, k ≤ n + 1 ∧ Units A (σ.units.ev ρ) k res ∧ ∀ p, KRel L σ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L A p k res := by
          intro σ' t'' ⟨ρ', m', f1, f2, f3, f4⟩ hc
          obtain ⟨u1, u2⟩ := f3 hu
          obtain ⟨k, h1, h2, h3⟩ := chk_sound hg hA n σ' t'' ρ' m' res hc f1 f2 u1
          rw [u2] at h2
          refine ⟨k + 1, by omega, ?_, fun p hr hcu => ?_⟩
          · cases res with
            | jump j r q => obtain ⟨τ, a1, a2, a3, a4⟩ := h2; exact ⟨τ, a1, a2, a3, by rw [less_succ]; exact a4⟩
            | done r v q => exact ⟨Nat.succ_pos k, by rw [less_succ]; exact h2.2⟩
          · have hpos := cu_steps (by omega : ((k + 1 : Nat) : Int) ≤ p.cu.toInt) (by omega)
            obtain ⟨p', s1, s2, s3⟩ := f4 p hpos hr
            have hcu' : p'.cu.toInt = p.cu.toInt - 1 := by rw [s2]; exact cu_pred hpos
            exact Does.cons s1 hpos s2 (fun r v q e => by subst e; exact h2.1) (h3 p' s3 (by omega))
        split at h
        · rename_i σ' t'' hs
          exact one σ' t'' (kstep_sound (sys := sys) hg hs ht hn) h
        · rename_i σ' t₁ τ' t₂ hs
          rw [Bool.and_eq_true] at h
          rcases kstep_sound (sys := sys) hg hs ht hn with g | g
          · exact one _ _ g h.1
          · exact one _ _ g h.2
        · rename_i hs
          obtain ⟨r, u, rfl, e2, e3⟩ := kstep_sound (sys := sys) hg hs ht hn
          refine ⟨1, by omega, ⟨by omega, by rw [show 1 = 0 + 1 from rfl, less_succ, less_zero]; exact e2⟩, fun p hr hcu => ?_⟩
          have hpos := cu_steps hcu (by omega)
          obtain ⟨q, s1, s2, s3, s4⟩ := e3 p hpos hr
          exact ⟨p, q, .nil p, s1, s2, by rw [s3, cu_pred hpos]; rfl, s4⟩
        · cases h

/-! ## The graph -/

set_option maxRecDepth 4000 in
/-- **A graph**: the program follows it from node to node, to its end. -/
theorem grun_sound (hg : P.cfg.enableStackFrameGaps = false) {G : Graph} {A : Array KSt} {F : Nat} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true)
    (hc : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → chk P L A F τ (G.nodes.getD j .miss) = true) {r u : UInt64} {m' : GuestMem} :
    ∀ (n j : Nat) (ρ : Vals) (m : GuestMem) (τ : KSt), grun P.version G n j ρ m = some (r, u, m') → A[j]? = some τ → ρ.size = τ.n → τ.units.ok ρ.size = true →
      ∃ k, 0 < k ∧ k ≤ n * F ∧ u = less (τ.units.ev ρ) k ∧ ∀ p, KRel L τ ρ m p → (k : Int) ≤ p.cu.toInt → Does P sys L A p k (.done r u m')
  | 0, _, _, _, _, h, _, _, _ => by simp [grun] at h
  | n + 1, j, ρ, m, τ, h, hτ, hn, hu => by
    unfold grun at h
    split at h
    · rename_i j' ρ' m₁ ht
      obtain ⟨k, h1, ⟨τ', g1, g2, g3, g4⟩, h3⟩ := chk_sound (sys := sys) hg hA F τ _ ρ m _ (hc _ τ hτ) ht hn hu
      obtain ⟨l, i1, i2, i3, i4⟩ := grun_sound hg hA hc n j' ρ' m₁ τ' h g1 g2 g3
      refine ⟨k + l, by omega, by rw [Nat.succ_mul]; omega, by rw [i3, g4, less_less], fun p hr hcu => ?_⟩
      obtain ⟨q, s1, s2, s3⟩ := h3 p hr (by omega)
      obtain ⟨q', z, t1, t2, t3, t4, t5⟩ := i4 q (s3 τ' g1) (by omega)
      refine ⟨q', z, ?_, t2, t3, by omega, t5⟩
      rw [show k + l - 1 = k + (l - 1) by omega]
      exact s1.trans t1
    · rename_i r' u' m₁ ht
      cases h
      obtain ⟨k, h1, ⟨g1, g2⟩, h3⟩ := chk_sound (sys := sys) hg hA F τ _ ρ m _ (hc _ τ hτ) ht hn hu
      exact ⟨k, g1, by rw [Nat.succ_mul]; omega, g2, h3⟩
    · cases h

/-! ## The program -/

/-- How the runtime starts a program. -/
structure Starts (P : VerifiedProgram) (L : Lims) (p : VmState) : Prop where
  pc : p.pc = P.entryPc
  size : p.regs.size = 11
  regs : p.regs[0]! = 0 ∧ p.regs[1]! = 0x400000000 ∧ (∀ r, 3 ≤ r → r < 10 → p.regs[r]! = 0) ∧ p.regs[10]! = 0x200001000
  frames : p.frames = #[]
  world : World L p.mem
  /-- The stack and the heap are zero. -/
  zero : ∀ a, OwnAddr L a → ZeroAt p.mem a

theorem starts_rel {p : VmState} (h : Starts P L p) : KRel L (startSt P L) #[p.regs[2]!, p.cu.toUInt64] p.mem p where
  pc := h.pc
  vars := rfl
  psz := h.size
  ssz := rfl
  regs := by
    obtain ⟨h0, h1, hr, h10⟩ := h.regs
    intro r hr'
    have key : ∀ (c y : UInt64), y = c → Is #[p.regs[2]!, p.cu.toUInt64] (some (.k c)) y := by
      intro c y e; rw [e]; exact .const _ c
    match r, hr' with
    | 0, _ => exact key _ _ h0
    | 1, _ => exact key _ _ h1
    | 2, _ => intro v hv; cases hv; exact ⟨rfl, by simp [Vl.ev]⟩
    | 3, _ => exact key _ _ (hr 3 (by omega) (by omega))
    | 4, _ => exact key _ _ (hr 4 (by omega) (by omega))
    | 5, _ => exact key _ _ (hr 5 (by omega) (by omega))
    | 6, _ => exact key _ _ (hr 6 (by omega) (by omega))
    | 7, _ => exact key _ _ (hr 7 (by omega) (by omega))
    | 8, _ => exact key _ _ (hr 8 (by omega) (by omega))
    | 9, _ => exact key _ _ (hr 9 (by omega) (by omega))
    | 10, _ => exact key _ _ h10
    | n + 11, h => omega
  frames := by rw [h.frames]; exact .nil
  units := ⟨rfl, by simp [startSt, Vl.ev]⟩
  cells := fun c hc => by cases hc
  mem := .refl _ _
  bnds := fun b hb => by cases hb
  world := h.world
  own := fun a ⟨s, hs, _⟩ => by cases hs
  zero := fun a ⟨s, hs, h1, h2⟩ => by
    refine h.zero a ?_
    simp only [startSt, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩

/-- The accounts as the program leaves them: every region but the stack and the heap has the same bytes. -/
def SameAccounts (p g : GuestMem) : Prop :=
  SameLay p g ∧ ∀ ix, ix ≠ .flat .stack → ix ≠ .flat .heap → ∀ i, i < (regionAt p ix).data.size → (regionAt p ix).data.get! i = (regionAt g ix).data.get! i

/-- An address as a number. -/
abbrev m0 (a : UInt64) : Nat := a.toNat

theorem toUInt64_nonneg {c : Int64} (h : 0 ≤ c.toInt) : (c.toUInt64.toNat : Int) = c.toInt := by
  have h1 : c.toUInt64.toNat = c.toBitVec.toNat := rfl
  have h2 : c.toInt = c.toBitVec.toInt := rfl
  have h3 := c.toBitVec.isLt
  have h4 := BitVec.toInt_eq_toNat_cond c.toBitVec
  rw [h1, h2]
  rw [h2] at h
  split at h4 <;> omega

theorem accounts_same {p g : GuestMem} (hW : World L p) (h : MemRel (OwnAddr L) p g) : SameAccounts p g := by
  refine ⟨h.lay, fun ix h1 h2 i hi => h.byte ix i hi fun ho => ?_⟩
  have hs : m0 p.stack.vaddr = 0x200000000 := by rw [hW.stack.1]; rfl
  have hh : m0 p.heap.vaddr = 0x300000000 := by rw [hW.heap.1]; rfl
  have b1 := hW.stack.2.1; have b2 := hW.heap.2.1
  rcases ho with ⟨a, b⟩ | ⟨a, b⟩
  · refine hW.apart ix (.flat .stack) i ((regionAt p ix).vaddr.toNat + i - 0x200000000) h1 hi (by simp only [regionAt, getRegion] at *; omega) ?_
    show _ = m0 p.stack.vaddr + _
    omega
  · refine hW.apart ix (.flat .heap) i ((regionAt p ix).vaddr.toNat + i - 0x300000000) h2 hi (by simp only [regionAt, getRegion] at *; omega) ?_
    show _ = m0 p.heap.vaddr + _
    omega

/-- **What an accepted graph is worth.** Started as the runtime starts it (`Starts`), with some units and no more than `2 ^ 62` between
them and the graph's steps, the program ends well, with the value `r`, the units `u` and the accounts of `m'` that the graph gave,
if the graph gave an answer and its units are not negative. -/
theorem certifyKind_sound {C : KCert} (hC : certifyKind P L C = true) {p : VmState} (hp : Starts P L p) {n : Nat} (hn : n * C.fuel < 2 ^ 62)
    (hcu : 0 ≤ p.cu.toInt) {r u : UInt64} {m' : GuestMem} (h : grun P.version C.graph n 0 #[p.regs[2]!, p.cu.toUInt64] p.mem = some (r, u, m')) (hu : u.toNat < 2 ^ 63) :
    ∃ k z, (∀ f, runFuel P sys (k + f) p = .halt .ok z) ∧ z.getReg 0 = r ∧ z.cu.toUInt64 = u ∧ SameAccounts z.mem m' := by
  unfold certifyKind at hC
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨⟨⟨hg, hw⟩, h0⟩, hc⟩ := hC
  have hA : ∀ (j : Nat) (τ : KSt), C.states[j]? = some τ → τ.wf L = true := by
    intro j τ hj
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hj
    exact (Array.all_eq_true.mp hw) j hlt
  have hall : ∀ (j : Nat) (τ : KSt), C.states[j]? = some τ → chk P L C.states C.fuel τ (C.graph.nodes.getD j .miss) = true := by
    intro j τ hj
    rw [List.all_eq_true] at hc
    have := hc j (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hj).1)
    rw [hj] at this; exact this
  split at h0
  · rename_i σ hσ
    have hr := starts_rel hp
    have hargs : (#[Vl.v 0 0, Vl.v 1 0].map (·.ev #[p.regs[2]!, p.cu.toUInt64])) = #[p.regs[2]!, p.cu.toUInt64] := by simp [Vl.ev]
    have e := entails_sound (hA 0 σ hσ) h0 hr
    obtain ⟨g1, g2, g3⟩ := entails_units (ρ := #[p.regs[2]!, p.cu.toUInt64]) (hA 0 σ hσ) h0
    rw [hargs] at e g1 g2 g3
    obtain ⟨k, k1, k2, k3, k4⟩ := grun_sound (sys := sys) hg hA hall n 0 _ _ σ h hσ g1 g2
    have hstart : σ.units.ev #[p.regs[2]!, p.cu.toUInt64] = p.cu.toUInt64 := by rw [g3]; simp [startSt, Vl.ev]
    rw [hstart] at k3
    -- the units cannot have run out
    have hle : (k : Int) ≤ p.cu.toInt := by
      have hx := less_toNat p.cu.toUInt64 k (by omega)
      rw [← k3] at hx
      have hv : (p.cu.toUInt64.toNat : Int) = p.cu.toInt := toUInt64_nonneg hcu
      have := Int64.toInt_lt p.cu
      omega
    obtain ⟨q, z, s1, s2, s3, s4, sw, s5⟩ := k4 p e hle
    refine ⟨k, z, fun f => ?_, s3, ?_, accounts_same sw s5⟩
    · rw [show k + f = (k - 1) + (f + 1) by omega, s1.run, runFuel, s2]
    · have hx := less_toNat p.cu.toUInt64 k (by omega)
      rw [← k3] at hx
      have hv := toUInt64_nonneg hcu
      have hz := toUInt64_nonneg (c := z.cu) (by omega)
      have hb := Int64.toInt_lt p.cu
      apply UInt64.toNat_inj.mp
      omega
  · cases h0

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.certifyKind_sound
