-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Decompile.KindInsn
import Trjitt.Decompile.KindBytes

/-!
# Arriving at a node, and system calls

`entails_sound`: where the state is what the certificate says of a node, in the arguments, it is so in the node's parameters.
`Obeys`: what a host promises of its system calls: an answer depends on the arguments, the units, the return data and the memory the
call reads, and only `r0`, the units, the return data and the memory it writes change. `call_step`: then a call of the program and the
call that ends a tree give the same.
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
    ∀ {tf : List KFrame}, (tf.all fun f => f.ret.ok n && optOk n f.r6 && optOk n f.r7 && optOk n f.r8 && optOk n f.r9) = true → sf.length = tf.length →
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
      obtain ⟨⟨⟨⟨⟨a5, a6⟩, a7⟩, a8⟩, a9⟩, w2b⟩ := w2
      refine .cons ?_ (ih w2b (by simpa using h6) h7b)
      unfold entFrame at h7a
      simp only [Bool.and_eq_true, beq_iff_eq] at h7a
      obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := h7a
      rw [← hn] at a5 a6 a7 a8 a9
      exact ⟨⟨by simpa using a5, by rw [hf.ret.2, ← b1, Vl.ev_sub _ a5]⟩, ent_is b3 (optOk_some a6) hf.r6, ent_is b4 (optOk_some a7) hf.r7, ent_is b5 (optOk_some a8) hf.r8,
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
  · exact ent_is h8 (fun x hx => by rw [h2]; exact optOk_some w3 x hx) hr.units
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

theorem entails_units {L : Lims} {σ τ : KSt} {args : Array Vl} {ρ : Vals} (hw : τ.wf L = true) (h : entails σ τ args = true) {u : Vl} (hu : τ.units = some u) :
    (args.map (·.ev ρ)).size = τ.n ∧ u.ok (args.map (·.ev ρ)).size = true ∧ ∃ v, σ.units = some v ∧ u.ev (args.map (·.ev ρ)) = v.ev ρ := by
  unfold entails at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h8⟩, -⟩, -⟩, -⟩, -⟩ := h
  unfold KSt.wf at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨-, w3⟩, -⟩, -⟩ := hw
  have hsz : (args.map (·.ev ρ)).size = τ.n := by simp [h2]
  have w := optOk_some w3 u hu
  rw [hu] at h8
  simp only [entReg, beq_iff_eq] at h8
  exact ⟨hsz, by rw [hsz]; exact w, _, h8, (Vl.ev_sub _ (by rw [h2]; exact w)).symm⟩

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

/-! ## What a host promises -/

/-- The addresses of a part. `m`: the memory at the call. -/
def Part.has (regs : Array UInt64) (m : GuestMem) : Part → Nat → Prop
  | .fixed r n, a => regs[r.toNat]!.toNat ≤ a ∧ a < regs[r.toNat]!.toNat + n
  | .upTo r l, a => regs[r.toNat]!.toNat ≤ a ∧ a < regs[r.toNat]!.toNat + regs[l.toNat]!.toNat
  | .table r l, a => regs[r.toNat]!.toNat ≤ a ∧ a < regs[r.toNat]!.toNat + 16 * regs[l.toNat]!.toNat
  | .slices r l, a => ∃ i p n, i < regs[l.toNat]!.toNat ∧ m.load .b8 (regs[r.toNat]! + (16 * i).toUInt64) = some p ∧ m.load .b8 (regs[r.toNat]! + (16 * i + 8).toUInt64) = some n ∧
      p.toNat ≤ a ∧ a < p.toNat + n.toNat
  | .place lo n, a => lo.toNat ≤ a ∧ a < lo.toNat + n
  | .invoke rust, a => match (invokeRd rust regs[1]! regs[2]! regs[3]! regs[4]! regs[5]!).run (m.load .b8 ·) with
    | some l => ∃ s ∈ l, s.1.toNat ≤ a ∧ a < s.1.toNat + s.2
    | none => True

theorem has_place (regs : Array UInt64) (m : GuestMem) (lo : UInt64) (n a : Nat) : (Part.place lo n).has regs m a = (lo.toNat ≤ a ∧ a < lo.toNat + n) := by unfold Part.has; rfl

def InParts (regs : Array UInt64) (m : GuestMem) : Option (List Part) → Nat → Prop
  | none, _ => True
  | some ps, a => ∃ q ∈ ps, q.has regs m a

/-- **The host's promise.** `p` is the program at the call, `q` what the graph shows the handler, on a memory that differs in `S`. -/
structure Obeys (sys : SyscallHandler) (C : CallSpec) : Prop where
  same : ∀ h (p q q' : VmState) (S : Nat → Prop), p.regs.size = 11 → q.regs.size = 11 → (∀ i, 1 ≤ i → i ≤ 5 → i ≤ C.args h → p.regs[i]! = q.regs[i]!) → p.cu = q.cu → 0 ≤ p.cu.toInt →
    p.returnData = q.returnData → p.returnProgramId = q.returnProgramId → Apart p.mem → Fits p.mem → MemRel S p.mem q.mem → (∀ a, S a → ¬ InParts p.regs p.mem (C.reads h) a) →
    sys h q = .cont q' → ∃ p', sys h p = .cont p' ∧ p'.regs.size = 11 ∧ p'.regs[0]! = q'.regs[0]! ∧ (∀ i, 0 < i → i < 11 → p'.regs[i]! = p.regs[i]!) ∧
      p'.cu = q'.cu ∧ p'.pc = p.pc ∧ p'.frames = p.frames ∧ p'.returnData = q'.returnData ∧ p'.returnProgramId = q'.returnProgramId ∧
      MemRel S p'.mem q'.mem ∧ MemRel (InParts p.regs p.mem (C.writes h)) p'.mem p.mem
  /-- A call that goes on has not used more units than there were. -/
  units : ∀ h (q q' : VmState), 0 ≤ q.cu.toInt → sys h q = .cont q' → 0 ≤ q'.cu.toInt
  /-- A call that stops the program has changed at most what it writes. -/
  halts : ∀ h (p q : VmState) (c : ExitCode), p.regs.size = 11 → sys h p = .halt c q → c ≠ .ok ∧ MemRel (InParts p.regs p.mem (C.writes h)) q.mem p.mem
  /-- Nothing that is read-only changes, whether the program goes on or stops: the journal could not put it back. A call that may look at anything, into another
  program, is free of this. An account in a region of its own is read-only for a program that does not own it, and its owner changes it when it is called. -/
  fixed : ∀ h, (C.reads h).isSome = true → C.veil h = false → ∀ (p q : VmState), p.regs.size = 11 → (sys h p = .cont q ∨ ∃ c, sys h p = .halt c q) → ∀ ix, (regionAt p.mem ix).writable = false →
    (regionAt q.mem ix).data = (regionAt p.mem ix).data
  /-- A call that only moves or compares bytes takes ten units for up to 2048 of them, and does that. -/
  direct : ∀ h f, C.direct h = some f → ∀ (p : VmState) (m : GuestMem), p.regs.size = 11 → 0 < p.regs[3]!.toNat → p.regs[3]!.toNat ≤ 2048 → 10 ≤ p.cu.toInt → Moved f p m →
    sys h p = .cont { p.setReg 0 0 with mem := m, cu := p.cu - 10 }

/-- Who keeps the promise keeps the wider one. -/
theorem Obeys.wide {sys : SyscallHandler} {C : CallSpec} (h : Obeys sys C) : Obeys sys C.wide where
  same i p q q' S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 := by
    refine h.same i p q q' S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun a ha => ?_) h12
    have := h11 a ha
    unfold CallSpec.wide at this
    dsimp only at this
    split at this
    · exact (this trivial).elim
    · exact this
  units := h.units
  halts := h.halts
  fixed i hr _ := by
    unfold CallSpec.wide at hr
    dsimp only at hr
    split at hr
    · cases hr
    · rename_i hv; exact h.fixed i hr (Bool.eq_false_iff.mpr hv)
  direct := h.direct

/-! ## A call -/

theorem range_sound {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) {a n : Option Vl} {y z : UInt64} (ha : Is ρ a y) (hn : Is ρ n z) {s : Vl × Nat} (h : σ.range a n = some s) :
    y = s.1.ev ρ ∧ z.toNat ≤ s.2 := by
  unfold KSt.range at h
  split at h
  · rename_i a n
    rw [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨(ha _ rfl).2, by rw [(hn _ rfl).2]; exact (span_sound hb ht).2⟩
  · cases h

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, ∃ y ∈ r, f x = some y
  | [], _, _, _, hx => by cases hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, hf⟩ := mapM_mem hr' x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hf⟩

/-- What is read does not change when more is known. -/
theorem Rd.run_mono {f g : UInt64 → Option UInt64} (h : ∀ a v, f a = some v → g a = some v) : ∀ (t : Rd) (l : List (UInt64 × Nat)), t.run f = some l → t.run g = some l
  | .stop, l, e => e
  | .take a n k, l, e => by
    simp only [Rd.run, Option.map_eq_some_iff] at e ⊢
    obtain ⟨l', e, rfl⟩ := e
    exact ⟨l', Rd.run_mono h k l' e, rfl⟩
  | .look a k, l, e => by
    unfold Rd.run at e ⊢
    split at e
    · rename_i v hv
      rw [h a v hv]
      simp only [Option.map_eq_some_iff] at e ⊢
      obtain ⟨l', e, rfl⟩ := e
      exact ⟨l', Rd.run_mono h (k v) l' e, rfl⟩
    · cases e

/-- The addresses of a part are in the ranges the certificate's state gives for it. -/
theorem part_sound {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {q : Part} {l : List (Vl × Nat)} (h : σ.part q = some l) :
    ∀ x, q.has p.regs p.mem x → ∃ s ∈ l, (s.1.ev ρ).toNat ≤ x ∧ x < (s.1.ev ρ).toNat + s.2 := by
  intro x hx
  unfold KSt.part at h
  cases q with
  | fixed r k =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    have := (hr.reg' r _ hb).2
    simp only [Part.has, VmState.getReg] at this hx
    rw [this] at hx
    exact ⟨_, List.mem_singleton_self _, hx⟩
  | upTo r k =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := range_sound hr.bnds (hr.reg' r) (hr.reg' k) hs
    simp only [Part.has, VmState.getReg] at h1 h2 hx
    exact ⟨_, List.mem_singleton_self _, by rw [← h1]; omega⟩
  | table r k =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := range_sound hr.bnds (hr.reg' r) (hr.reg' k) hs
    simp only [Part.has, VmState.getReg] at h1 h2 hx
    exact ⟨_, List.mem_singleton_self _, by dsimp only; rw [← h1]; omega⟩
  | slices r k =>
    simp only at h
    split at h
    · rename_i b n hb hk
      split at h
      · obtain ⟨i, p', n', hi, e1, e2, e3⟩ := hx
        have h1 := (hr.reg' r _ hb).2
        have h2 := (hr.reg' k _ hk).2
        simp only [VmState.getReg, Vl.ev] at h1 h2
        rw [h2] at hi
        rw [h1] at e1 e2
        obtain ⟨s, hs, hf⟩ := mapM_mem h i (List.mem_range.mpr hi)
        have look : ∀ (d v : UInt64), p.mem.load .b8 (b.ev ρ + d) = some v → Is ρ (σ.find (b.plus d) .b8) v := by
          intro d v hv x hx
          obtain ⟨g1, g2⟩ := find_sound hr.cells hx
          rw [Vl.ev_plus, hv] at g2
          exact ⟨g1, by simpa using g2⟩
        obtain ⟨g1, g2⟩ := range_sound hr.bnds (look _ _ e1) (look _ _ e2) hf
        exact ⟨s, hs, by rw [← g1]; omega⟩
      · cases h
    · cases h
  | place lo n =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [Part.has] at hx
    exact ⟨_, List.mem_singleton_self _, hx⟩
  | invoke rust =>
    simp only at h
    split at h
    · rename_i r1 r2 r3 r4 r5 e1 e2 e3 e4 e5
      rw [Option.map_eq_some_iff] at h
      obtain ⟨l', h, rfl⟩ := h
      have g := Rd.run_mono (g := (p.mem.load .b8 ·)) (fun a v hv => by
        split at hv
        · rename_i v' hf
          cases hv
          exact (find_sound hr.cells hf).2
        · cases hv) _ _ h
      have c1 := (hr.reg' 1 _ e1).2; have c2 := (hr.reg' 2 _ e2).2; have c3 := (hr.reg' 3 _ e3).2; have c4 := (hr.reg' 4 _ e4).2; have c5 := (hr.reg' 5 _ e5).2
      change p.regs[1]! = r1 at c1; change p.regs[2]! = r2 at c2; change p.regs[3]! = r3 at c3; change p.regs[4]! = r4 at c4; change p.regs[5]! = r5 at c5
      simp only [Part.has, c1, c2, c3, c4, c5, g] at hx
      obtain ⟨s, hs, hx⟩ := hx
      exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, hx⟩
    · cases h

theorem Part.mem_all (q : Part) : q ∈ q.all := by cases q <;> simp [Part.all]

/-- What the call reads, and the tables that name it. -/
def WithTables : Option (List Part) → Option (List Part) := Option.map (·.flatMap Part.all)

theorem readable_tables {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {ps : Option (List Part)} (h : σ.readable ps = true) :
    ∀ a, InStale σ.stale a → ¬ InParts p.regs p.mem (WithTables ps) a := by
  intro a ha hi
  unfold KSt.readable at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.isEmpty_iff] at h; rw [h] at ha; obtain ⟨s, hs, _⟩ := ha; cases hs
  · cases ps with
    | none => cases h
    | some ps =>
      obtain ⟨q, hq, hx⟩ := hi
      simp only [List.all_eq_true] at h
      have := h q hq
      split at this
      · rename_i l hp
        obtain ⟨⟨b, n⟩, hs, hx⟩ := part_sound hr hp a hx
        rw [List.all_eq_true] at this
        dsimp only at hx
        have g := fresh_sound hr.bnds (this _ hs) (a - (b.ev ρ).toNat) (by dsimp only; omega)
        rw [show (b.ev ρ).toNat + (a - (b.ev ρ).toNat) = a by omega] at g
        exact g ha
      · cases this

theorem readable_sound {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {ps : Option (List Part)} (h : σ.readable ps = true) :
    ∀ a, InStale σ.stale a → ¬ InParts p.regs p.mem ps a := by
  intro a ha hi
  refine readable_tables hr h a ha ?_
  cases ps with
  | none => trivial
  | some ps => obtain ⟨q, hq, hx⟩ := hi; exact ⟨q, List.mem_flatMap.mpr ⟨q, hq, q.mem_all⟩, hx⟩

/-- All but the cells and the zero ranges is as it was. -/
structure SameBut (σ τ : KSt) : Prop where
  pc : τ.pc = σ.pc
  regs : τ.regs = σ.regs
  frames : τ.frames = σ.frames
  stale : τ.stale = σ.stale
  bnds : τ.bnds = σ.bnds
  n : τ.n = σ.n

theorem SameBut.trans {σ τ υ : KSt} (h : SameBut σ τ) (g : SameBut τ υ) : SameBut σ υ :=
  ⟨g.pc.trans h.pc, g.regs.trans h.regs, g.frames.trans h.frames, g.stale.trans h.stale, g.bnds.trans h.bnds, g.n.trans h.n⟩

theorem spoil0_sound {σ τ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) (s : Vl × Nat) :
    let In := fun x => (s.1.ev ρ).toNat ≤ x ∧ x < (s.1.ev ρ).toNat + s.2
    SameBut τ (σ.spoil0 τ s) ∧ (∀ c ∈ (σ.spoil0 τ s).cells, c ∈ τ.cells ∧ ∀ i, i < c.w.bytes.toNat → ¬ In ((c.a.ev ρ).toNat + i)) ∧
      ∀ a, InStale (σ.spoil0 τ s).zero a → InStale τ.zero a ∧ ¬ In a := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hc => ?_, fun x hx => ?_⟩
  · obtain ⟨k1, k2⟩ := List.mem_filter.mp hc
    refine ⟨k1, fun i hi hh => ?_⟩
    have := apart_sound hb k2
    omega
  · simp only [KSt.spoil0] at hx
    split at hx
    · rename_i lo hi hsp
      obtain ⟨c1, c2⟩ := in_cut hx
      refine ⟨c1, fun hh => ?_⟩
      have := span_sound hb hsp
      omega
    · obtain ⟨s, hs, _⟩ := hx; cases hs

theorem spoil0_list {σ : KSt} {ρ : Vals} (hb : ∀ b ∈ σ.bnds, BndIs ρ b) : ∀ (l : List (Vl × Nat)) (τ : KSt),
    let In := fun x => ∃ s ∈ l, (s.1.ev ρ).toNat ≤ x ∧ x < (s.1.ev ρ).toNat + s.2
    SameBut τ (l.foldl σ.spoil0 τ) ∧ (∀ c ∈ (l.foldl σ.spoil0 τ).cells, c ∈ τ.cells ∧ ∀ i, i < c.w.bytes.toNat → ¬ In ((c.a.ev ρ).toNat + i)) ∧
      ∀ a, InStale (l.foldl σ.spoil0 τ).zero a → InStale τ.zero a ∧ ¬ In a
  | [], τ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hc => ⟨hc, fun _ _ ⟨_, h, _⟩ => by cases h⟩, fun a ha => ⟨ha, fun ⟨_, h, _⟩ => by cases h⟩⟩
  | s :: l, τ => by
    obtain ⟨g1, g2, g3⟩ := spoil0_list hb l (σ.spoil0 τ s)
    obtain ⟨h1, h2, h3⟩ := spoil0_sound (τ := τ) hb s
    rw [List.foldl_cons]
    refine ⟨h1.trans g1, fun c hc => ?_, fun a ha => ?_⟩
    · obtain ⟨k1, k2⟩ := g2 c hc
      obtain ⟨k3, k4⟩ := h2 c k1
      refine ⟨k3, fun i hi ⟨t, ht, hx⟩ => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact k4 i hi hx
      · exact k2 i hi ⟨t, ht, hx⟩
    · obtain ⟨k1, k2⟩ := g3 a ha
      obtain ⟨k3, k4⟩ := h3 a k1
      refine ⟨k3, fun ⟨t, ht, hx⟩ => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact k4 hx
      · exact k2 ⟨t, ht, hx⟩

theorem spoil1_sound {σ τ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) (q : Part) :
    SameBut τ (σ.spoil1 τ q) ∧ (∀ c ∈ (σ.spoil1 τ q).cells, c ∈ τ.cells ∧ ∀ i, i < c.w.bytes.toNat → ¬ q.has p.regs p.mem ((c.a.ev ρ).toNat + i)) ∧
      ∀ a, InStale (σ.spoil1 τ q).zero a → InStale τ.zero a ∧ ¬ q.has p.regs p.mem a := by
  unfold KSt.spoil1
  split
  · rename_i l hp
    have hpart := part_sound hr hp
    obtain ⟨h1, h2, h3⟩ := spoil0_list (τ := τ) hr.bnds l
    exact ⟨h1, fun c hc => ⟨(h2 c hc).1, fun i hi hh => (h2 c hc).2 i hi (hpart _ hh)⟩, fun a ha => ⟨(h3 a ha).1, fun hh => (h3 a ha).2 (hpart _ hh)⟩⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hc => (nomatch hc), fun a ⟨s, hs, _⟩ => (nomatch hs)⟩

theorem spoil_list {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) : ∀ (l : List Part) (τ : KSt),
    SameBut τ (l.foldl σ.spoil1 τ) ∧ (∀ c ∈ (l.foldl σ.spoil1 τ).cells, c ∈ τ.cells ∧ ∀ q ∈ l, ∀ i, i < c.w.bytes.toNat → ¬ q.has p.regs p.mem ((c.a.ev ρ).toNat + i)) ∧
      ∀ a, InStale (l.foldl σ.spoil1 τ).zero a → InStale τ.zero a ∧ ∀ q ∈ l, ¬ q.has p.regs p.mem a
  | [], τ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hc => ⟨hc, fun q hq => by cases hq⟩, fun a ha => ⟨ha, fun q hq => by cases hq⟩⟩
  | q :: l, τ => by
    obtain ⟨g1, g2, g3⟩ := spoil_list hr l (σ.spoil1 τ q)
    obtain ⟨h1, h2, h3⟩ := spoil1_sound (τ := τ) hr q
    rw [List.foldl_cons]
    refine ⟨⟨g1.pc.trans h1.pc, g1.regs.trans h1.regs, g1.frames.trans h1.frames, g1.stale.trans h1.stale, g1.bnds.trans h1.bnds, g1.n.trans h1.n⟩, fun c hc => ?_, fun a ha => ?_⟩
    · obtain ⟨k1, k2⟩ := g2 c hc
      obtain ⟨k3, k4⟩ := h2 c k1
      refine ⟨k3, fun q' hq' => ?_⟩
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact k4
      · exact k2 q' hq'
    · obtain ⟨k1, k2⟩ := g3 a ha
      obtain ⟨k3, k4⟩ := h3 a k1
      refine ⟨k3, fun q' hq' => ?_⟩
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact k4
      · exact k2 q' hq'

/-- What is known after a call that writes only `ps`. -/
theorem spoil_sound {σ : KSt} {ρ : Vals} {m m' : GuestMem} {p : VmState} (hr : KRel L σ ρ m p) {ps : Option (List Part)} (hm : MemRel (InParts p.regs p.mem ps) m' p.mem) :
    SameBut σ (σ.spoil ps) ∧ (∀ c ∈ (σ.spoil ps).cells, CellIs ρ m' c) ∧ ∀ a, InStale (σ.spoil ps).zero a → FirstAt L m' a := by
  cases ps with
  | none => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hc => (nomatch hc), fun a ⟨s, hs, _⟩ => (nomatch hs)⟩
  | some ps =>
    obtain ⟨g1, g2, g3⟩ := spoil_list hr ps σ
    refine ⟨g1, fun c hc => ?_, fun a ha => ?_⟩
    · obtain ⟨k1, k2⟩ := g2 c hc
      have := hr.cells c k1
      refine ⟨this.a, this.x, ?_⟩
      rw [hm.load c.w _ fun i hi ⟨q, hq, hx⟩ => k2 q hq i hi hx]
      exact this.eq
    · obtain ⟨k1, k2⟩ := g3 a ha
      intro ix i hi he
      rw [hm.byte ix i hi (by rw [he]; exact fun ⟨q, hq, hx⟩ => k2 q hq hx)]
      have e := hm.lay.reg ix
      exact hr.zero a k1 ix i (by rw [← e.2.1]; exact hi) (by rw [← e.1]; exact he)

/-- A state goes on when a value and a unit count are added, the memory is another and `r0` is the value. -/
theorem after_rel {σ : KSt} {ρ : Vals} {m gm : GuestMem} {p p' : VmState} {C : CallSpec} {h : UInt32} (hr : KRel L σ ρ m p) (hsz : p'.regs.size = 11)
    (h0 : ∀ i, 0 < i → i < 11 → p'.regs[i]! = p.regs[i]!) (hpc : p'.pc = σ.pc + 1) (hf : p'.frames = p.frames) (hM : MemRel (InStale σ.stale) p'.mem gm)
    (hW : MemRel (InParts p.regs p.mem (C.writes h)) p'.mem p.mem) : KRel L (σ.after C h) ((ρ.push p'.regs[0]!).push p'.cu.toUInt64) gm p' := by
  obtain ⟨sb, sc, sz⟩ := spoil_sound hr hW
  have up : ∀ {x : Option Vl} {y : UInt64}, Is ρ x y → Is ((ρ.push p'.regs[0]!).push p'.cu.toUInt64) x y := fun hx => (hx.push _).push _
  refine ⟨hpc, by simp [KSt.after, hr.vars], hsz, by simp [KSt.after, KSt.set, sb.regs, hr.ssz], ?_, ?_, ?_, ?_, ?_, ?_, hr.world.same hW.lay, ?_, ?_⟩
  · intro r hr'
    show Is _ (((σ.spoil (C.writes h)).set 0 (some (.v σ.n 0))).regs.getD r none) _
    simp only [KSt.set]
    rw [set_getD _ _ _ _ (by rw [sb.regs, hr.ssz]; decide), sb.regs]
    split
    · rename_i e; subst e
      exact (Is.new _ hr.vars).push _
    · rename_i e
      rw [h0 r (by have : (0 : Reg).toNat = 0 := rfl; omega) hr']
      exact up (hr.regs r hr')
  · show FramesAre _ (σ.spoil (C.writes h)).frames _
    rw [sb.frames, hf]
    exact (hr.frames.push _).push _
  · intro v hv
    cases hv
    refine ⟨by simp [Vl.ok, hr.vars], ?_⟩
    show _ = (Vl.v (σ.n + 1) 0).ev _
    have e : σ.n + 1 = (ρ.push p'.regs[0]!).size := by simp [hr.vars]
    rw [e, Vl.ev_new]
  · intro c hc
    exact ((sc c hc).push _).push _
  · show MemRel (InStale (σ.spoil (C.writes h)).stale) _ _
    rw [sb.stale]; exact hM
  · intro b hb
    have hb : b ∈ (σ.spoil (C.writes h)).bnds := hb
    rw [sb.bnds] at hb
    exact ((hr.bnds b hb).push _).push _
  · intro a ha
    have ha : InStale (σ.spoil (C.writes h)).stale a := ha
    rw [sb.stale] at ha
    exact hr.own a ha
  · exact sz

/-- **A call**: the program's and the one that ends the tree. -/
theorem call_step {C : CallSpec} (hC : Obeys sys C) {A : Array KSt} (hA : ∀ (j : Nat) (τ : KSt), A[j]? = some τ → τ.wf L = true) {σ : KSt} {ρ : Vals} {m : GuestMem} {p z : VmState}
    (hr : KRel L σ ρ m p) (hcu : 0 < p.cu) {h : UInt32} {regs : Array Vl} {u : Vl} {j : Nat} {args : Array Vl} (hc : callOk P C A σ (.call h regs u j args) = true)
    (hz : sys h (seen (regs.map (·.ev ρ)) (u.ev ρ) m p.returnData p.returnProgramId) = .cont z) :
    ∃ p' τ, stepInsn P sys p = .cont p' ∧ A[j]? = some τ ∧ p'.cu = z.cu ∧ p'.returnData = z.returnData ∧ p'.returnProgramId = z.returnProgramId ∧
      KRel L τ (args.map (·.ev ((ρ.push z.regs[0]!).push z.cu.toUInt64))) z.mem p' := by
  unfold callOk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  split at h7
  · rename_i τ hτ
    have hcu1 : (p.cu - 1).toInt = p.cu.toInt - 1 := cu_pred hcu
    have hcu0 : 0 ≤ (p.cu - 1).toInt := by rw [Int64.lt_iff_toInt_lt] at hcu; have : (0 : Int64).toInt = 0 := rfl; omega
    have hu : (u.ev ρ).toInt64 = p.cu - 1 := by
      rw [eq_comm, Option.map_eq_some_iff] at h5
      obtain ⟨v, hv, rfl⟩ := h5
      rw [Vl.ev_plus, ← cu_step (hr.units v hv).2]; simp
    have hregs : ∀ i, 1 ≤ i → i ≤ 5 → i ≤ C.args h → p.regs[i]! = (seen (regs.map (·.ev ρ)) (u.ev ρ) m p.returnData p.returnProgramId).regs[i]! := by
      have key : ∀ i, i < 5 → i + 1 ≤ C.args h → p.regs[i + 1]! = (regs.map (·.ev ρ)).getD i 0 := by
        intro i hi ha
        rw [List.all_eq_true] at h4
        have g := h4 i (List.mem_range.mpr hi)
        rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at g
        have g := g.resolve_left (by omega)
        have := (hr.regs (i + 1) (by omega) _ g).2
        rw [this]
        simp [Array.getD_eq_getD_getElem?, h3, hi]
      intro i g1 g2 g3
      match i, g1, g2, g3 with
      | 1, _, _, g => exact key 0 (by omega) g
      | 2, _, _, g => exact key 1 (by omega) g
      | 3, _, _, g => exact key 2 (by omega) g
      | 4, _, _, g => exact key 3 (by omega) g
      | 5, _, _, g => exact key 4 (by omega) g
      | n + 6, _, g, _ => omega
    obtain ⟨p', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hC.same h { p with cu := p.cu - 1, pc := σ.pc + 1 } _ z (InStale σ.stale) hr.psz rfl hregs hu.symm hcu0 rfl rfl hr.world.apart hr.world.fits hr.mem
      (readable_sound hr h6) hz
    have hk := after_rel (h := h) (C := C) hr a2 a4 a6 a7 a10 a11
    rw [a3, a5] at hk
    refine ⟨p', τ, ?_, hτ, a5, a8, a9, entails_sound (hA j τ hτ) h7 hk⟩
    unfold stepInsn
    rw [ite_eq_right (not_le_zero hcu), ite_eq_right (by rw [hr.pc]; omega), hr.pc, h2]
    show (match sys h { p with cu := p.cu - 1, pc := σ.pc + 1 } with | .cont st' => StepOutcome.cont st' | .halt c st' => .halt c { st' with pc := σ.pc }) = _
    rw [a1]
  · cases h7

end
end Trjitt.Decompile.Kind
