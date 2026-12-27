-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindScribe

/-!
# A graph's code as a program

`Written`: the code of one node, the notes it starts from, and the fact that it follows the node's tree. The fact is a proof and costs nothing at run time.
`written_follows`: **a program in which such code lies (`placed`) follows the graph**, so `QFollows.sound` holds for it: nobody has to follow the code again.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- The notes at the start of the code, wherever it is. -/
def startNotes (L : Lims) (Y : Lay) : QSt :=
  { st := { pc := 0, regs := codeRegs L Y, frames := [], units := none, cells := codeCells L Y, stale := codeStale L Y, bnds := [], n := startSize L, zero := codeZero L Y },
    top := .k Y.jnl, logged := [] }

/-- Notes that a node may have. -/
def QSt.fit (L : Lims) (s : QSt) : Bool := s.wf L && s.st.frames.isEmpty

/-- **The code of a tree**, with where it starts. -/
structure Written (ver : Version) (L : Lims) (C : CallSpec) (Y : Lay) (t : GTree) where
  notes : QSt
  code : CTree
  fit : notes.fit L = true
  tracks : ∀ (Q : VerifiedProgram) (E : Array QSt) (at_ : Array Nat) (mv : Bool) (p : Nat), Q.version = ver → placed Q at_ (code.link ver Y E) mv p = true →
    QTracks Q L C Y (notesAt E at_) mv (notes.on p) t

theorem Midway.code_ok (E : Midway) {r : Nat} (hr : r < 12) : optOk E.n (E.code r) = true := by
  unfold Midway.code
  split
  · exact decide_eq_true (by unfold Midway.n; omega)
  · exact E.reg_ok hr

theorem codeRegs_ok (L : Lims) (Y : Lay) : (codeRegs L Y).all (optOk (startSize L)) = true := by
  unfold codeRegs startSize
  cases L.entry with
  | none => simp [optOk, Vl.ok]
  | some E =>
    simp [Midway.code_ok]
    simp [optOk, Vl.ok]

theorem codeRegs_ent (L : Lims) (Y : Lay) {r : Nat} (hr : r < 11) : entReg (startArgs L) ((codeRegs L Y).getD r none) ((codeRegs L Y).getD r none) = true := by
  unfold codeRegs startArgs
  cases L.entry with
  | none =>
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => simp [entReg, Vl.sub, Vl.plus]
    | n + 11, h => omega
  | some E =>
    have key : ∀ r, r < 10 → entReg E.argsOf (E.code r) (E.code r) = true := by
      intro r hr
      unfold Midway.code
      split
      · simp [entReg, Vl.sub, E.argsOf_getD (r := 11) (by unfold Midway.n; omega), Vl.plus]
      · exact E.reg_ent (by omega)
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact key _ (by omega)
    | 10, _ => simp [entReg, Vl.sub]
    | n + 11, h => omega

private theorem codeCells_wf (L : Lims) (Y : Lay) :
    (codeCells L Y).all (fun c => c.a.ok (startSize L) && c.x.ok (startSize L)) = true := by
  rw [List.all_eq_true]
  intro c hc
  unfold codeCells at hc
  cases he : L.entry with
  | none => rw [he] at hc; cases hc
  | some E =>
    rw [he] at hc; dsimp only at hc
    split at hc
    · split at hc
      · have go : ∀ (mfs : List MidwayFrame) (k : Nat) (c : Cell),
            c ∈ Midway.frameCells.go Y.fregs k mfs → c.a.ok (12 + 4 * (k + mfs.length)) = true ∧ c.x.ok (12 + 4 * (k + mfs.length)) = true := by
          intro mfs
          induction mfs with
          | nil => intro _ _ h; cases h
          | cons mf rest ih =>
            intro k c h
            simp only [Midway.frameCells.go, List.mem_append, List.mem_filterMap, List.mem_range] at h
            rcases h with ⟨j, hj, hfc⟩ | hrest
            · split at hfc
              · simp only [Option.some.injEq] at hfc; subst hfc
                exact ⟨rfl, by simp only [Vl.ok, List.length_cons, decide_eq_true_eq]; omega⟩
              · cases hfc
            · obtain ⟨h1, h2⟩ := ih (k + 1) c hrest
              have hEq : 12 + 4 * (k + 1 + rest.length) = 12 + 4 * (k + (mf :: rest).length) := by
                simp only [List.length_cons]; omega
              exact ⟨hEq ▸ h1, hEq ▸ h2⟩
        obtain ⟨h1, h2⟩ := go E.frames 0 c hc
        simp only [startSize, he, Midway.n, Bool.and_eq_true]
        exact ⟨by simpa using h1, by simpa using h2⟩
      · cases hc
    · cases hc

private theorem codeStale_wf (L : Lims) (Y : Lay) :
    (codeStale L Y).all (fun s => decide (s.2 ≤ s.1) || L.own s.1 (s.2 - s.1)) = true := by
  unfold codeStale
  cases he : L.entry with
  | none => rfl
  | some E =>
    dsimp only
    by_cases hne : (Y.fregs != 0 && !E.frames.isEmpty && L.own Y.fregs.toNat (32 * E.frames.length)) = true
    · rw [ite_eq_left hne]
      simp only [Bool.and_eq_true] at hne
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Nat.add_sub_cancel_left]
      exact Or.inr hne.2
    · rw [ite_eq_right hne]; rfl

theorem startNotes_fit (L : Lims) (Y : Lay) : (startNotes L Y).fit L = true := by
  simp only [QSt.fit, QSt.wf, KSt.wf, startNotes, codeRegs_ok, codeCells_wf, codeStale_wf,
    List.all_nil, Bool.and_true, Bool.true_and, List.isEmpty_nil, optOk]
  rfl

section
variable {ver : Version} {L : Lims} {C : CallSpec} {Y : Lay}

theorem fit_frames {s : QSt} (h : s.fit L = true) : s.st.frames = [] := by
  unfold QSt.fit at h; rw [Bool.and_eq_true] at h; exact List.isEmpty_iff.mp h.2

/-- Code that gives up at once. -/
def Written.none (t : GTree) : Written ver L C Y t :=
  let s0 : QSt := { st := { pc := 0, regs := Array.replicate 11 Option.none, frames := [], units := Option.none, cells := [], stale := [], bnds := [], n := 0, zero := [] }, top := .k Y.jnl, logged := [] }
  have hfit : s0.fit L = true := by
    simp only [s0, QSt.fit, QSt.wf, KSt.wf, List.all_nil, Bool.and_true, Bool.true_and, List.isEmpty_nil, optOk, Vl.ok]
    exact Array.all_eq_true.mpr fun _ _ => by simp [optOk]
  ⟨s0, .miss, hfit, fun _ _ _ _ _ _ h => miss_tracks h _ (fit_frames hfit) t⟩

instance {t : GTree} : Inhabited (Written ver L C Y t) := ⟨.none t⟩

/-- Write the code of a tree from these notes, if a node may have them. -/
def Written.make {α β : Type} (adv : QSt → GTree → β → α → List Pen × (β × β) × α) (n : Nat) (s : QSt) (t : GTree) (b : β) (g : α) : Written ver L C Y t × α :=
  if h : s.fit L = true then
    let r := scribe ver L C Y adv n [] s t (b, b) g
    (⟨s, r.1, h, fun _ E at_ mv p hv hp => scribe_tracks hv E at_ n [] s t (b, b) g mv p (fit_frames h) hp⟩, r.2)
  else (.none t, g)

/-- The code of a graph: node by node, each with its tree. The first starts as the host starts the code. -/
abbrev Script (ver : Version) (L : Lims) (C : CallSpec) (Y : Lay) := Array ((t : GTree) × Written ver L C Y t)

def Script.graph (W : Script ver L C Y) : Graph := ⟨W.map (·.1)⟩
def Script.notes (W : Script ver L C Y) : Array QSt := W.map (·.2.notes)

/-- All of it lies in the program, the first node where the program starts. `script_lies` (`KindSynth.lean`): so it is with every program that `assemble` makes. -/
def Script.lies (W : Script ver L C Y) (Q : VerifiedProgram) (at_ : Array Nat) : Prop :=
  Q.entryPc = at_.getD 0 0 ∧ ∀ (j : Nat) (w : (t : GTree) × Written ver L C Y t), W[j]? = some w → placed Q at_ (w.2.code.link ver Y W.notes) false (at_.getD j 0) = true

theorem start_notes_entail (Q : VerifiedProgram) (L : Lims) : qentails Y (codeStart Q L Y) ((startNotes L Y).on Q.entryPc) (startArgs L) = true := by
  have hk : Y.jnl.toNat ≤ Y.jEnd := by unfold Lay.jEnd; omega
  have hcells_self : (codeCells L Y).all (fun c => (codeStart Q L Y).st.find (c.a.sub (startArgs L)) c.w == some (c.x.sub (startArgs L))) = true := by
    rw [List.all_eq_true]
    intro c hc
    have hwf := List.all_eq_true.mp (codeCells_wf L Y) c hc
    simp only [Bool.and_eq_true] at hwf
    have hsub : ∀ v : Vl, v.ok (startSize L) = true → v.sub (startArgs L) = v := by
      intro v hv
      cases v with
      | k _ => rfl
      | v i d =>
        unfold startArgs
        unfold startSize at hv
        cases he : L.entry with
        | none =>
          rw [he] at hv; simp only [Vl.ok, decide_eq_true_eq] at hv
          match i, hv with
          | 0, _ => simp [Vl.sub, Vl.plus]
          | 1, _ => simp [Vl.sub, Vl.plus]
          | n + 2, h => omega
        | some E =>
          rw [he] at hv; simp only [Vl.ok, decide_eq_true_eq] at hv
          simp [Vl.sub, E.argsOf_getD hv, Vl.plus]
    rw [hsub c.a hwf.1, hsub c.x hwf.2]
    unfold KSt.find codeStart
    dsimp only
    unfold codeCells at hc ⊢
    cases he : L.entry with
    | none => rw [he] at hc; cases hc
    | some E =>
      rw [he] at hc; dsimp only at hc ⊢
      split at hc
      · rename_i hne
        rw [ite_eq_left hne]
        split at hc
        · rename_i hok
          rw [ite_eq_left hok]
          exact List.all_eq_true.mp hok c hc
        · cases hc
      · cases hc
  have e : entails (codeStart Q L Y).st ((startNotes L Y).on Q.entryPc).st (startArgs L) = true := by
    simp only [entails, codeStart, startNotes, QSt.on, KSt.on, Bool.and_eq_true, beq_self_eq_true, List.all_nil, List.zip_nil_left, and_true, true_and]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩, hcells_self⟩, ?_⟩, ?_⟩
    · unfold startArgs startSize; cases L.entry with | none => rfl | some E => simp [Midway.argsOf]
    · unfold startArgs startSize
      cases L.entry with
      | none => simp [Vl.ok]
      | some E =>
        rw [Array.all_eq_true]; intro i hi
        simp only [Midway.argsOf, Array.size_ofFn] at hi
        simp only [Midway.argsOf, Array.getElem_ofFn, Vl.ok, decide_eq_true_eq]; exact hi
    · unfold codeRegs; cases L.entry <;> rfl
    · rw [List.all_eq_true]; exact fun r hr => codeRegs_ent L Y (List.mem_range.mp hr)
    · rw [List.all_eq_true]; exact fun s hs => List.any_eq_true.mpr ⟨s, hs, by simp⟩
    · rw [List.all_eq_true]; exact fun s hs => List.any_eq_true.mpr ⟨s, hs, by simp⟩
  unfold qentails
  rw [e]
  simp only [codeStart, startNotes, QSt.on, List.all_nil, Bool.true_and, Bool.and_true, decide_eq_true_eq]
  exact ⟨UInt64.le_refl _, by simp, hk⟩

/-- **The code follows the graph.** -/
theorem written_follows {Q : VerifiedProgram} (hv : Q.version = ver) (hg : Q.cfg.enableStackFrameGaps = false) (hY : Y.wf L = true) {W : Script ver L C Y} {at_ : Array Nat}
    (h0 : (W[0]?).map (·.2.notes) = some (startNotes L Y)) (h : W.lies Q at_) : QFollows Q L C ver Y W.graph (notesAt W.notes at_) := by
  obtain ⟨he, h⟩ := h
  have look : ∀ (j : Nat) (r : QSt), (notesAt W.notes at_)[j]? = some r → ∃ w, W[j]? = some w ∧ r = w.2.notes.on (at_.getD j 0) := by
    intro j r hj
    simp only [notesAt, Script.notes, Array.getElem?_mapIdx, Array.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hj
    obtain ⟨w, hw, rfl⟩ := hj
    exact ⟨w, hw, rfl⟩
  refine ⟨hv, hg, hY, fun j r hj => ?_, ?_, fun j r hj => ?_⟩
  · obtain ⟨w, -, rfl⟩ := look j r hj
    have := w.2.fit
    unfold QSt.fit at this
    rw [Bool.and_eq_true] at this
    exact this.1
  · rw [Option.map_eq_some_iff] at h0
    obtain ⟨w, hw, h0⟩ := h0
    refine ⟨(startNotes L Y).on Q.entryPc, ?_, start_notes_entail Q L⟩
    simp [notesAt, Script.notes, Array.getElem?_mapIdx, hw, h0, he]
  · obtain ⟨w, hw, rfl⟩ := look j r hj
    have := h j w hw
    simp only [Script.graph, Array.getD_eq_getD_getElem?, Array.getElem?_map, hw, Option.map_some, Option.getD_some]
    rw [← Array.getD_eq_getD_getElem?]
    exact w.2.tracks Q _ at_ false _ hv this

/-- **Synthesized code, from the program to the machine.** A graph whose answers are the program's (`knit_follows` and `trim_answers` say so of every graph
that was made here), its code written with its notes and put into a program `Q`. With a non-free layout, rollback is available on every exit. On `.ok` with
`r0 = 1`, the program ends well from the same start, with the value, the units, the return data and the accounts that the code leaves. -/
theorem synthesized_sound {P Q : VerifiedProgram} {sys : SyscallHandler} (hS : Obeys sys C) (hv : Q.version = P.version) (hg : Q.cfg.enableStackFrameGaps = false) (hY : Y.wf L = true)
    {W : Script P.version L C Y} {at_ : Array Nat} (h0 : (W[0]?).map (·.2.notes) = some (startNotes L Y)) (h : W.lies Q at_) {F : Nat} (hG : Answers P sys L W.graph F) {p q z : VmState}
    (hp : BeginsAt P L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeBegins Q L Y p q) {n : Nat} {c : ExitCode} (hn : (n + 1) * F < 2 ^ 62) (hrun : runFuel Q (metered (veiled sys C Y) Y.units) n q = .halt c z) :
    Undoable L Y p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd Y y z) :=
  let proof := (written_follows hv hg hY h0 h).sound hS hG hp hcu hq hn hrun
  ⟨proof.1, fun ok hit => proof.2.2 ⟨ok, hit⟩⟩

/-- **Synthesized `G_pre` code with a handover cut (`L.cut = some cut`, `Y.aboveCut L cut = true`)**:
    with a non-free layout the journal takes the accounts back on every exit. On `.ok` with `r0 = 1`, either
    `z.mem.load .b8 cut.sentinelAddr = some 0` (early exit matching `P`) or `P` reaches `cut.pc` and `z` records that state
    (`HandoverCodeEnd`): registers and frames at `cut.hoBase`, the units at `Y.units`, and the same memory outside the
    journal, that save area and the code's own words. -/
theorem synthesized_sound_cut {P Q : VerifiedProgram} {sys : SyscallHandler} (hS : Obeys sys C) (hv : Q.version = P.version) (hg : Q.cfg.enableStackFrameGaps = false) (hY : Y.wf L = true)
    {cut : HandoverCut} (hstk : cut.stackOk L = true) (hab : Y.aboveCut L cut = true)
    {W : Script P.version L C Y} {at_ : Array Nat} (h0 : (W[0]?).map (·.2.notes) = some (startNotes L Y)) (h : W.lies Q at_) {F : Nat} (hG : AnswersCut P sys L cut W.graph F) {p q z : VmState}
    (hp : BeginsAt P L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeBegins Q L Y p q) {n : Nat} {c : ExitCode} (hn : (n + 1) * F < 2 ^ 62) (hrun : runFuel Q (metered (veiled sys C Y) Y.units) n q = .halt c z) :
    Undoable L Y p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 →
      (z.mem.load .b8 cut.sentinelAddr = some 0 ∧ ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd Y y z) ∨
      (∃ k y, Steps P sys k p y ∧ y.pc = cut.pc ∧ HandoverCodeEnd L Y cut y z)) :=
  (written_follows hv hg hY h0 h).sound_cut hS hstk hab hG hp hcu hq hn hrun

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesized_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesized_sound_cut
