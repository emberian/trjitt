-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeWalk

/-!
# The code of paths does what their tapes say

`code_sound`: a run of checked code that ends well with `r0 = 1 + n` is one on which tape `n` evaluates, and writing the results where
`Leaf.writes` says gives the memory the tape gives.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- The results as stores, the newest first. -/
def Leaf.writes (L : Leaf) (S : Mem) (base : Nat) : List (Nat × MemWidth × UInt64) := (L.puts.map (Put.write S base)).reverse

/-- The caller's part before the run: the inputs lie in the frame. -/
def PathCode.Loaded (C : PathCode) (M : Mem) (S : Mem) : Prop := ∀ p ∈ C.inputs, readM S (C.base + 8 * p.1) .b8 = readM M p.2 .b8

/-- What the code is started on: registers and stack of a transaction, and the accounts' memory, where the code may look at it itself. -/
structure Set (Ps : Array Prog) (Q : VerifiedProgram) (C : PathCode) (M : Mem) (s : VmState) : Prop where
  pc     : s.pc = Q.entryPc
  sane   : Sane s
  r10    : s.getReg 10 = 0x200001000
  frames : s.frames = #[]
  loaded : C.Loaded M (stk s)
  mapped : Mapped Q.cfg (world Ps M) s.mem
  data   : ∀ p P, C.data = some p → Ps[p]? = some P → DataAt P Q.cfg s.mem

section
variable {Ps : Array Prog} {D : Dag} {M : Mem} {T : Nat → UInt64} {σ : SSt} {S : Mem} {G : Ground}

theorem srcOk_sound (hV : Values Ps D M T) (hF : Left G M T σ S) {a : Nat} {q : Src} (h : srcOk D σ a q = true) : q.read S G.base = T a := by
  cases q with
  | lit c => exact isRef_sound hV h
  | word j =>
    simp only [srcOk] at h
    split at h
    · rename_i x hx
      rw [Src.read, (hF j x hx).2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨h1, h2⟩, h3⟩
      · exact isRef_sound hV h
      · split at h3
        · rename_i o ho
          have := isNd_sound (Ps := Ps) hV (fun k i e => by cases e) h3
          rw [this, ← ho, ← hV.node _ h2, show D.nc + (a - D.nc) = a by omega]
        · cases h3
    · cases h

theorem putsOk_sound (hV : Values Ps D M T) (hF : Left G M T σ S) {num : Num} : ∀ (l : List FissionOp) (ps : List Put), putsOk D num σ l ps = true →
    (ps.map (Put.write S G.base)).reverse = storesOn (T ∘ at! num) l := by
  intro l
  induction l with
  | nil => intro ps h; cases ps with
    | nil => rfl
    | cons => cases h
  | cons o l ih =>
    intro ps h
    cases o
    case store w a at' =>
      cases ps with
      | nil => cases h
      | cons p ps =>
        simp only [putsOk, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
        simp only [List.map_cons, List.reverse_cons, storesOn, ih ps h5, Put.write, h1, h2, h3, srcOk_sound hV hF h4, Function.comp]
    case storex w a b at' =>
      cases ps with
      | nil => cases h
      | cons p ps =>
        simp only [putsOk, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
        split at h4
        · rename_i y hy
          simp only [List.map_cons, List.reverse_cons, storesOn, ih ps h5, Put.write, h1, h2, hy, srcOk_sound hV hF h3, srcOk_sound hV hF h4, Function.comp]
        · cases h4
    all_goals exact ih ps (by simpa [putsOk] using h)

theorem unitsOn_at {U : Nat → UInt64} : ∀ (l : List FissionOp) (u0 : Option Nat) (u : Nat) (x : UInt64), unitsAt l u0 = some u → (∀ a, u0 = some a → x = U a) → unitsOn U l x = U u := by
  intro l
  induction l with
  | nil => intro u0 u x h h0; exact h0 u h
  | cons o l ih =>
    intro u0 u x h h0
    cases o
    case out a slot =>
      simp only [unitsAt] at h
      refine ih _ u _ h fun b hb => ?_
      split at hb
      · rename_i e; cases hb; simp [e]
      · rename_i e; rw [ite_eq_right e]; exact h0 b hb
    all_goals exact ih u0 u x (by simpa [unitsAt] using h) h0

/-! ## The start -/

/-- The calls the code starts with put frames on the stack that return to exits. -/
theorem nest_goes {Q : VerifiedProgram} {sys : SyscallHandler} (hver : Q.version = .v0) (hgap : Q.cfg.enableStackFrameGaps = false) (hfsz : Q.cfg.stackFrameSize = 4096) :
    ∀ (k pc : Nat) (s : VmState) (m : Nat) (sF : VmState) (b : Nat), nestOk Q k pc = true → s.pc = pc → Sane s → s.getReg 10 = 0x200000000 + (b + 4096).toUInt64 → b + 4096 * k ≤ 32768 → Rets Q s.frames → Ends Q sys m s sF →
      ∃ m' t, Ends Q sys m' t sF ∧ t.pc = pc + 2 * k ∧ Sane t ∧ t.getReg 10 = 0x200000000 + (b + 4096 * k + 4096).toUInt64 ∧ Rets Q t.frames ∧ t.mem = s.mem := by
  intro k
  induction k with
  | zero => intro pc s m sF b _ hpc hs h10 _ hr he; exact ⟨m, s, he, hpc, hs, h10, hr, rfl⟩
  | succ k ih =>
    intro pc s m sF b hn hpc hs h10 hb hr he
    simp only [nestOk, Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    obtain ⟨m', t, -, rfl, e⟩ := he.goes (goes_call (P := fun t => t = _) (by rw [hpc]; exact h1) rfl)
    have hbump : callFrameBump Q.version Q.cfg = 4096 := by unfold callFrameBump; rw [hver, hgap, hfsz]; decide
    rw [hbump] at e
    have r10 : (called s 4096 (pc + 2)).getReg 10 = 0x200000000 + (b + 4096 + 4096).toUInt64 := by
      have : (called s 4096 (pc + 2)).getReg 10 = s.getReg 10 + 4096 := vmState_getReg_setReg_self _ _ _ (by have := hs.regs; unfold RegsWf at this; exact this)
      rw [this, h10]
      apply UInt64.toNat.inj
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, nat_word (by omega), nat_word (by omega), show (4096 : UInt64).toNat = 4096 from rfl, show (0x200000000 : UInt64).toNat = 0x200000000 from rfl]
      omega
    obtain ⟨m2, t, g1, g2, g3, g4, g5, g6⟩ := ih (pc + 2) (called s 4096 (pc + 2)) m' sF (b + 4096) h3 rfl (called_sane hs) r10 (by omega) (fun f hf => by
      have hf : f ∈ s.frames.push (frameOf s (s.pc + 1)) := hf
      rcases Array.mem_push.mp hf with hf | rfl
      · exact hr f hf
      · show Q.insns[s.pc + 1]! = _; rw [hpc]; exact h2) e
    exact ⟨m2, t, g1, by omega, g3, by rw [g4]; congr 2; omega, g5, g6⟩

theorem start_word {C : PathCode} (hl : C.Loaded M S) {j : Nat} {x : Sx} (h : C.start.word j = some x) : j < 512 ∧ readM S (C.base + 8 * j) .b8 = x.eval M T := by
  have fold : ∀ (l : List (Nat × Nat)) (f : Array (Option Sx)), f.size = 512 → (∀ p ∈ l, readM S (C.base + 8 * p.1) .b8 = readM M p.2 .b8) →
      (∀ j x, f.getD j none = some x → j < 512 ∧ readM S (C.base + 8 * j) .b8 = x.eval M T) →
      ∀ j x, (l.foldl (fun f p => f.setIfInBounds p.1 (some (.mem .b8 p.2))) f).getD j none = some x → j < 512 ∧ readM S (C.base + 8 * j) .b8 = x.eval M T := by
    intro l
    induction l with
    | nil => intro f _ _ hf; exact hf
    | cons p l ih =>
      intro f hs hl hf
      refine ih _ (by simpa using hs) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) fun j x hx => ?_
      by_cases e : p.1 = j
      · subst e
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_true] at hx
        split at hx
        · rename_i hlt
          simp only [Option.getD_some, Option.some.injEq] at hx
          subst hx
          exact ⟨by omega, hl p (by simp)⟩
        · simp at hx
      · exact hf j x (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne e] using hx)
  refine fold C.inputs.toList (Array.replicate 512 none) (by simp) (fun p hp => hl p (by simpa using hp)) (fun j x h => ?_) j x (by simpa [SSt.word, PathCode.start] using h)
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
  split at h <;> simp_all

/-! ## The end -/

theorem few_paths {Q : VerifiedProgram} {paths : Array Path} {C : PathCode} (hc : codeOk Ps Q D paths C = true) : paths.size ≤ 1000 := by
  simp only [codeOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.1.1.1.1.2.2.2.2.2

/-- Which path it was, from `r0`. -/
theorem path_num {m n : Nat} (hm : m < 1000) (hn : n < 1000) (h : (m + 1).toUInt64 = (n + 1).toUInt64) : m = n := by
  have := congrArg UInt64.toNat h
  rw [small_word (by omega), small_word (by omega)] at this
  omega

/-- **A run of checked code that ends well with `r0 = 1 + n` is path `n`'s**: its tape runs on the memory the inputs came from, to the stores and the units that lie in the frame, and the values that were
wanted beside them are where the notes say. -/
theorem code_run {Q : VerifiedProgram} {paths : Array Path} {C : PathCode} (hc : codeOk Ps Q D paths C = true) {sys : SyscallHandler} (hD : C.acts.derives = true → Derives sys) {m : Nat} {s sF : VmState} (h : Set Ps Q C M s)
    (hrun : runFuel Q sys m s = .halt .ok sF) (h0 : sF.getReg 0 ≠ 0) :
    ∃ n, n < paths.size ∧ sF.getReg 0 = (n + 1).toUInt64 ∧ ∃ fin, trun Ps paths[n]!.t M paths[n]!.t.ops.toList { vals := paths[n]!.t.consts } = some fin ∧
      fin.stores = C.leaves[n]!.writes (stk sF) C.base ∧ fin.units = C.leaves[n]!.units.read (stk sF) C.base ∧ ∀ q ∈ C.leaves[n]!.rets, q.2.read (stk sF) C.base = fin.vals.getD q.1 0 := by
  simp only [codeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.all_eq_true_iff_forall_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2, c3, c4, c5, -⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩ := hc
  obtain ⟨T, hV⟩ := exists_values c1 Ps M
  split at c11
  · cases c11
  rename_i l hw
  have hb : C.base = 4096 * C.nest := rfl
  obtain ⟨m', t, e1, g2, g3, g4, g5, g6⟩ := nest_goes c2 c6 c7 C.nest Q.entryPc s m sF 0 c8 h.pc h.sane (by rw [h.r10]; rfl) (by omega) (by rw [h.frames]; intro f hf; simp at hf) hrun
  have hl : stackLen = 262144 := by unfold stackLen; rfl
  have hK : ∀ K ∈ C.copies, ∃ P, Ps[K.c.prog]? = some P ∧ calleeOk (siteOf P Q C K.c) K.args K.pc K.nodes = true := fun K hK => by
    have := c10 K hK
    split at this
    · rename_i P hP; exact ⟨P, hP, this⟩
    · cases this
  have hS : Sound Ps Q C ⟨C.base, s.mem, t.frames⟩ :=
    { ver := c2, gap := c6, fsz := c7, fail := c9, base := ⟨rfl, by show C.base ≤ _; omega⟩, cw := ⟨c4, c5⟩, copy := hK, rets := g5, data := h.data, m0 := ⟨h.sane.base, h.sane.size⟩ }
  have hH : Holds ⟨C.base, s.mem, t.frames⟩ M T C.start t :=
    { sane := g3, room := by show C.base + 8192 ≤ stackLen; omega, sregs := by simp [PathCode.start]
      regs := fun r x hx => by
        simp only [SSt.reg, PathCode.start, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hx
        split at hx <;> simp_all
      r10 := by rw [g4]; unfold Ground.fp; rw [Nat.zero_add, hb]
      frames := rfl
      frame := fun j x hx => by have := start_word (T := T) h.loaded hx; unfold stk; rw [g6]; exact this
      cells := fun e he => absurd he List.not_mem_nil
      rest := by rw [g6] }
  rcases walk_sound hS hV h.mapped _ hD _ _ _ _ hw m' t sF g2 hH (fun f hf => absurd hf List.not_mem_nil) e1 with r | ⟨e, q1, q2, q3, q4⟩
  · exact absurd r h0
  · rw [List.all_eq_true] at c11
    have := c11 e q1
    unfold endOk at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := this
    obtain ⟨fin, f1, f2, f3, f4⟩ := leaf_run hV q4 p3
    refine ⟨e.1, p1, q2, fin, f1, ?_, ?_, fun q hq => ?_⟩
    · rw [f3]; exact (putsOk_sound (G := ⟨C.base, s.mem, t.frames⟩) hV q3 _ _ p4).symm
    · split at p5
      · rename_i u hu
        rw [f4, unitsOn_at _ _ u 0 hu (fun a ha => by cases ha)]
        exact (srcOk_sound (G := ⟨C.base, s.mem, t.frames⟩) hV q3 p5).symm
      · cases p5
    · obtain ⟨r1, r2⟩ := p6 q hq
      rw [f2 _ r1]; exact srcOk_sound (G := ⟨C.base, s.mem, t.frames⟩) hV q3 r2

/-- ... so the tape evaluates, to the results of the run. -/
theorem code_sound {Q : VerifiedProgram} {paths : Array Path} {C : PathCode} (hc : codeOk Ps Q D paths C = true) {sys : SyscallHandler} (hD : C.acts.derives = true → Derives sys) {m : Nat} {s sF : VmState} (h : Set Ps Q C M s)
    (hrun : runFuel Q sys m s = .halt .ok sF) (h0 : sF.getReg 0 ≠ 0) :
    ∃ n, n < paths.size ∧ sF.getReg 0 = (n + 1).toUInt64 ∧ evalTape Ps paths[n]!.t M = some (applyStores M (C.leaves[n]!.writes (stk sF) C.base), C.leaves[n]!.units.read (stk sF) C.base) := by
  obtain ⟨n, h1, h2, fin, f1, f2, f3, -⟩ := code_run hc hD h hrun h0
  exact ⟨n, h1, h2, by unfold evalTape; rw [f1, Option.map_some, f2, f3]⟩

end

#trjitt_verify_axioms code_run
#trjitt_verify_axioms code_sound

end Trjitt.Decompile.TapeCode
