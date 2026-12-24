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
  { st := { pc := 0, regs := #[none, some (.k 0x400000000), some (.v 0 0), some (.v 1 0), none, none, none, none, none, none, some (.k 0x200001000)],
            frames := [], units := none, cells := [], stale := [], bnds := [], n := 2, zero := [(0x200000000, 0x200000000 + L.stack), (0x300000000, 0x300000000 + L.heap)] },
    top := .k Y.jnl, logged := [] }

/-- Notes that a node may have. -/
def QSt.fit (L : Lims) (s : QSt) : Bool := s.wf L && s.st.frames.isEmpty

/-- **The code of a tree**, with where it starts. -/
structure Written (ver : Version) (L : Lims) (C : CallSpec) (Y : Lay) (t : GTree) where
  notes : QSt
  code : CTree
  fit : notes.fit L = true
  tracks : ∀ (Q : VerifiedProgram) (E : Array QSt) (at_ : Array Nat) (mv : Bool) (p : Nat), Q.version = ver → placed Q at_ (code.link Y E) mv p = true →
    QTracks Q L C Y (notesAt E at_) mv (notes.on p) t

theorem startNotes_fit (L : Lims) (Y : Lay) : (startNotes L Y).fit L = true := by
  simp [QSt.fit, QSt.wf, KSt.wf, startNotes, optOk, Vl.ok]

section
variable {ver : Version} {L : Lims} {C : CallSpec} {Y : Lay}

theorem fit_frames {s : QSt} (h : s.fit L = true) : s.st.frames = [] := by
  unfold QSt.fit at h; rw [Bool.and_eq_true] at h; exact List.isEmpty_iff.mp h.2

/-- Code that gives up at once. -/
def Written.none (t : GTree) : Written ver L C Y t :=
  ⟨startNotes L Y, .miss, startNotes_fit L Y, fun _ _ _ _ _ _ h => miss_tracks h _ (fit_frames (startNotes_fit L Y)) t⟩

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

/-- All of it lies in the program, the first node where the program starts. -/
def Script.lies (W : Script ver L C Y) (Q : VerifiedProgram) (at_ : Array Nat) : Bool :=
  let E := W.notes
  at_.size == W.size && Q.entryPc == at_.getD 0 0 && (List.range W.size).all fun j => match W[j]? with
    | some w => placed Q at_ (w.2.code.link Y E) false (at_.getD j 0)
    | none => true

theorem start_notes_entail (Q : VerifiedProgram) (L : Lims) : qentails Y (codeStart Q L Y) ((startNotes L Y).on Q.entryPc) #[.v 0 0, .v 1 0] = true := by
  have hk : Y.jnl.toNat ≤ Y.jEnd := by unfold Lay.jEnd; omega
  have e : entails (codeStart Q L Y).st ((startNotes L Y).on Q.entryPc).st #[.v 0 0, .v 1 0] = true := by
    simp only [entails, codeStart, startNotes, QSt.on, KSt.on, Bool.and_eq_true, beq_self_eq_true, List.all_nil, List.zip_nil_left, List.all_cons, List.any_cons, List.any_nil, Bool.or_false, and_true, true_and]
    refine ⟨⟨⟨⟨⟨rfl, by simp [Vl.ok]⟩, by decide⟩, by decide⟩, by decide⟩, ?_⟩
    simp
  unfold qentails
  rw [e]
  simp only [codeStart, startNotes, QSt.on, List.all_nil, Bool.true_and, Bool.and_true, decide_eq_true_eq]
  exact ⟨UInt64.le_refl _, by simp, hk⟩

/-- **The code follows the graph.** -/
theorem written_follows {Q : VerifiedProgram} (hv : Q.version = ver) (hg : Q.cfg.enableStackFrameGaps = false) (hY : Y.wf L = true) {W : Script ver L C Y} {at_ : Array Nat}
    (h0 : (W[0]?).map (·.2.notes) = some (startNotes L Y)) (h : W.lies Q at_ = true) : QFollows Q L C ver Y W.graph (notesAt W.notes at_) := by
  simp only [Script.lies, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨-, he⟩, h⟩ := h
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
    have hlt : j < W.size := (Array.getElem?_eq_some_iff.mp hw).1
    have := h j hlt
    rw [hw] at this
    simp only [Script.graph, Array.getD_eq_getD_getElem?, Array.getElem?_map, hw, Option.map_some, Option.getD_some]
    rw [← Array.getD_eq_getD_getElem?]
    exact w.2.tracks Q _ at_ false _ hv this

/-- **Synthesized code, from the program to the machine.** A graph whose answers are the program's (`knit_follows` and `trim_answers` say so of every graph
that was made here), its code written with its notes and put into a program `Q`. However a run of `Q` ends, its journal takes the accounts back; if it ends with
`r0 = 1`, the program ends well from the same start, with the value, the units, the return data and the accounts that the code leaves. -/
theorem synthesized_sound {P Q : VerifiedProgram} {sys : SyscallHandler} (hS : Obeys sys C) (hv : Q.version = P.version) (hg : Q.cfg.enableStackFrameGaps = false) (hY : Y.wf L = true)
    {W : Script P.version L C Y} {at_ : Array Nat} (h0 : (W[0]?).map (·.2.notes) = some (startNotes L Y)) (h : W.lies Q at_ = true) {F : Nat} (hG : Answers P sys L W.graph F) {p q z : VmState}
    (hp : Starts P L p) (hcu : 0 ≤ p.cu.toInt) (hq : CodeStarts Q p q) {n : Nat} {c : ExitCode} (hn : (n + 1) * F < 2 ^ 62) (hrun : runFuel Q (metered (veiled sys C Y) Y.units) n q = .halt c z) :
    Undoable L Y p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd Y y z) :=
  (written_follows hv hg hY h0 h).sound hS hG hp hcu hq hn hrun

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesized_sound
