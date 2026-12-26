-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindBuild
import Trjitt.Decompile.KindLower

/-!
# From runs of a program to code that needs no check

`synthesize` looks at what some runs of a program did and gives an sBPF program for the proved compiler, with the proof of what it is worth (`Synth.sound`).
The graph follows the program because of how it was made (`build_answers`), and so does the code follow the graph (`written_follows`). The verifier's program is the code that was written (`script_lies`). Nothing is
looked at a second time.

A record carries what ties its parts together: `verified` says that `code` is the verifier's reading of the bytes `text`, so the bytes fix the program that `sound` speaks of
(`Synth.code_of_text`), and a `SynthCut` also carries that its cut is the one the limits name (`cutOk`) and that the handover words fit on the stack (`stackOk`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf Sbpf.Encode

/-- One frame that is as large as `r10` reaches. The code calls no function of its own. -/
def codeConfig (ver : Version) : AgaveConfig := { AgaveConfig.forVersion ver with stackFrameSize := 32768 }

/-- **Synthesized code for the program `P`.** -/
structure Synth (P : VerifiedProgram) (L : Lims) (S : CallSpec) where
  text : ByteArray
  code : VerifiedProgram
  lay : Lay
  /-- **The code is what the verifier makes of the text.** `sound` is about `code`; this is why it is about the bytes. -/
  verified : verifyProgramWithConfig P.version text 0 (codeConfig P.version) = .ok code
  /-- For whoever wants to know: nodes and operations of the graph, rounds of the builder and of the writer, and why something is missing. -/
  nodes : Nat
  ops : Nat
  rounds : Nat × Nat
  why : Array String
  layOk : lay.wf L = true
  flat : code.cfg.enableStackFrameGaps = false
  /-- **What it is worth.** On the memory that the program would start on: however a run of the code ends, its journal takes the accounts back (`undo_sound`). And if it
  ends with `r0 = 1`, the program ends well from the same start, with the value, the units, the return data and the accounts that the code leaves. -/
  sound : ∀ {sys : SyscallHandler}, Obeys sys S → ∀ {p q z : VmState} {n : Nat} {c : ExitCode}, BeginsAt P L p → 0 ≤ p.cu.toInt → CodeBegins code L lay p q → (n + 1) * nodeFuel < 2 ^ 62 →
    runFuel code (metered (veiled sys S.wide lay) lay.units) n q = .halt c z →
    Undoable L lay p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd lay y z)

/-- **The verifier's program is what was written.** -/
theorem script_lies {ver : Version} {L : Lims} {S : CallSpec} {Y : Lay} {W : Script ver L S Y} {t : ByteArray} {at_ : Array Nat}
    (h : assemble ver (W.map (·.2.code.link ver Y W.notes)) = .ok (t, at_)) {cfg : AgaveConfig} {Q : VerifiedProgram} (hQ : verifyProgramWithConfig ver t 0 cfg = .ok Q) : W.lies Q at_ := by
  obtain ⟨-, h1, h2⟩ := assembled_placed (fun c hc => by
    obtain ⟨w, -, rfl⟩ := Array.mem_map.mp hc; exact link_fits _) h hQ
  exact ⟨h1, fun j w hw => h2 j _ (by rw [Array.getElem?_map, hw]; rfl)⟩

/-- **Synthesized `G_pre` code with a verified handover cut (`L.cut = some cut`).** -/
structure SynthCut (P : VerifiedProgram) (L : Lims) (cut : HandoverCut) (S : CallSpec) where
  text : ByteArray
  code : VerifiedProgram
  lay : Lay
  /-- **The code is what the verifier makes of the text.** -/
  verified : verifyProgramWithConfig P.version text 0 (codeConfig P.version) = .ok code
  /-- **The cut is the one that the limits name**, which the graph was built for. -/
  cutOk : L.cut = some cut
  /-- The words of the handover lie on the stack. -/
  stackOk : cut.stackOk L = true
  nodes : Nat
  ops : Nat
  rounds : Nat × Nat
  why : Array String
  layOk : lay.wf L = true
  aboveOk : lay.aboveCut L cut = true
  flat : code.cfg.enableStackFrameGaps = false
  sound : ∀ {sys : SyscallHandler}, Obeys sys S → ∀ {p q z : VmState} {n : Nat} {c : ExitCode}, BeginsAt P L p → 0 ≤ p.cu.toInt → CodeBegins code L lay p q → (n + 1) * nodeFuel < 2 ^ 62 →
    runFuel code (metered (veiled sys S.wide lay) lay.units) n q = .halt c z →
    Undoable L lay p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 →
      (z.mem.load .b8 cut.sentinelAddr = some 0 ∧ ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd lay y z) ∨
      (∃ k y, Steps P sys k p y ∧ y.pc = cut.pc ∧ HandoverCodeEnd L lay cut y z))

/-- **Code for what was seen.** `apart`: a function has a copy for every chain of calls that leads to it. `most`: operations of the graph at most. `busy`: where on the stack
the code should have no words of its own, though the graph does not go there. -/
def synthesize (P : VerifiedProgram) (L : Lims) (S : CallSpec) (seen : Seen) (apart : Bool := true) (most : Nat := 60000) (busy : List (Nat × Nat) := []) : Except String (Synth P L S) :=
  if hg : P.cfg.enableStackFrameGaps = false then
    if hcut : L.cut = none then
      let B := build P L S seen apart 40 1000000 [] 0
      if B.ops > most then .error "too large" else
      if B.ops = 0 && B.whole.nodes.size ≤ 1 then .error s!"{B.why.toList}" else
      match lowerKind P.version L S.wide (fun e g => B.graph e g) B.hints (busy ++ B.roams) with
      | .error e => .error e
      | .ok K =>
        let W := K.code
        match ha : assemble P.version (W.script.map (·.2.code.link P.version W.lay W.script.notes)) with
        | .error e => .error e
        | .ok (text, _) =>
          match hQ : verifyProgramWithConfig P.version text 0 (codeConfig P.version) with
          | .error e => .error s!"verifier: {repr e}"
          | .ok Q =>
            if h : W.lay.wf L = true ∧ 0 < (B.graph K.extra K.ghost).nodes.size then
              .ok { text, code := Q, lay := W.lay, verified := hQ, nodes := B.whole.nodes.size, ops := B.ops, rounds := (B.rounds, W.rounds), why := B.why ++ W.why, layOk := h.1, flat := by rw [(verified_reads hQ).2.1]; rfl,
                    sound := fun hS _ _ _ _ _ hp hcu hq hn hrun =>
                      synthesized_sound hS.wide (verified_reads hQ).1 (by rw [(verified_reads hQ).2.1]; rfl) h.1 (W.first h.2) (script_lies ha hQ)
                        (by rw [W.graph]; exact build_answers hg hS seen apart _ _ hcut 40 1000000 _ 0 _) hp hcu hq hn hrun }
            else .error "no room for the code's words"
    else .error "unexpected handover cut"
  else .error "stack frames with gaps"

/-- **Synthesize native `G_pre` code (`entry -> cut.pc`)** with verified handover at `cut`. -/
def synthesizeCut (P : VerifiedProgram) (L : Lims) (cut : HandoverCut) (S : CallSpec) (seen : Seen) (apart : Bool := true) (most : Nat := 60000) (busy : List (Nat × Nat) := []) :
    Except String (SynthCut P L cut S) :=
  if hg : P.cfg.enableStackFrameGaps = false then
    if hcut : L.cut = some cut then
      if hstk : cut.stackOk L = true then
        let B := build P L S seen apart 40 1000000 [] 0
        if B.ops > most then .error "too large" else
        if B.ops = 0 && B.whole.nodes.size ≤ 1 then .error s!"{B.why.toList}" else
        let busy' := (0x200000000, cut.hoBase.toNat + cut.bytes) :: busy
        match lowerKind P.version L S.wide (fun e g => B.graph e g) B.hints (busy' ++ B.roams) with
        | .error e => .error e
        | .ok K =>
          let W := K.code
          match ha : assemble P.version (W.script.map (·.2.code.link P.version W.lay W.script.notes)) with
          | .error e => .error e
          | .ok (text, _) =>
            match hQ : verifyProgramWithConfig P.version text 0 (codeConfig P.version) with
            | .error e => .error s!"verifier: {repr e}"
            | .ok Q =>
              if h : W.lay.wf L = true ∧ W.lay.aboveCut L cut = true ∧ 0 < (B.graph K.extra K.ghost).nodes.size then
                .ok { text, code := Q, lay := W.lay, verified := hQ, cutOk := hcut, stackOk := hstk, nodes := B.whole.nodes.size, ops := B.ops, rounds := (B.rounds, W.rounds), why := B.why ++ W.why,
                      layOk := h.1, aboveOk := h.2.1, flat := by rw [(verified_reads hQ).2.1]; rfl,
                      sound := fun hS _ _ _ _ _ hp hcu hq hn hrun =>
                        synthesized_sound_cut hS.wide (verified_reads hQ).1 (by rw [(verified_reads hQ).2.1]; rfl) h.1 hstk h.2.1 (W.first h.2.2) (script_lies ha hQ)
                          (by rw [W.graph]; exact build_answersCut hg hS hcut seen apart _ _ 40 1000000 _ 0 _) hp hcu hq hn hrun }
              else .error "no room above handover cut for the code's words"
      else .error "handover cut out of stack bounds"
    else .error "missing handover cut in Lims"
  else .error "stack frames with gaps"

/-! ## What a record certifies of its own bytes and cut -/

/-- **The bytes fix the program.** Two records for one program with the same text carry the same code, so no record can keep the proof of one text beside the bytes of another. -/
theorem Synth.code_of_text {P : VerifiedProgram} {L L' : Lims} {S S' : CallSpec} (k : Synth P L S) (k' : Synth P L' S') (h : k.text = k'.text) : k.code = k'.code :=
  Except.ok.inj ((h ▸ k.verified).symm.trans k'.verified)

/-- The text is whole instructions, as many as the code has, and the code has the version of the program and one flat frame of 32,768 bytes. -/
theorem Synth.reads {P : VerifiedProgram} {L : Lims} {S : CallSpec} (k : Synth P L S) :
    k.code.version = P.version ∧ k.code.cfg = codeConfig P.version ∧ k.code.entryPc = 0 ∧ k.code.numSlots = k.text.size / 8 :=
  let h := verified_reads k.verified
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem SynthCut.code_of_text {P : VerifiedProgram} {L L' : Lims} {c c' : HandoverCut} {S S' : CallSpec} (k : SynthCut P L c S) (k' : SynthCut P L' c' S')
    (h : k.text = k'.text) : k.code = k'.code :=
  Except.ok.inj ((h ▸ k.verified).symm.trans k'.verified)

theorem SynthCut.reads {P : VerifiedProgram} {L : Lims} {c : HandoverCut} {S : CallSpec} (k : SynthCut P L c S) :
    k.code.version = P.version ∧ k.code.cfg = codeConfig P.version ∧ k.code.entryPc = 0 ∧ k.code.numSlots = k.text.size / 8 :=
  let h := verified_reads k.verified
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **A record is for one cut.** Under the same limits there is no record for another cut than the one they name. -/
theorem SynthCut.cut_unique {P : VerifiedProgram} {L : Lims} {c c' : HandoverCut} {S S' : CallSpec} (k : SynthCut P L c S) (k' : SynthCut P L c' S') : c = c' :=
  Option.some.inj (k.cutOk.symm.trans k'.cutOk)

/-- What `synthesize` returns is a reading of its own text, and it is for limits that name no cut. -/
theorem synthesize_verified {P : VerifiedProgram} {L : Lims} {S : CallSpec} {seen : Seen} {apart : Bool} {most : Nat} {busy : List (Nat × Nat)} {k : Synth P L S}
    (h : synthesize P L S seen apart most busy = .ok k) : verifyProgramWithConfig P.version k.text 0 (codeConfig P.version) = .ok k.code ∧ L.cut = none := by
  refine ⟨k.verified, ?_⟩
  unfold synthesize at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

/-- **What a record for a cut certifies**: its code is a reading of its own text, its cut is the one the limits name, the handover words lie on the stack, and the code's own words lie above them. -/
theorem SynthCut.certifies {P : VerifiedProgram} {L : Lims} {cut : HandoverCut} {S : CallSpec} (k : SynthCut P L cut S) :
    verifyProgramWithConfig P.version k.text 0 (codeConfig P.version) = .ok k.code ∧ L.cut = some cut ∧ cut.stackOk L = true ∧ k.lay.aboveCut L cut = true :=
  ⟨k.verified, k.cutOk, k.stackOk, k.aboveOk⟩

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.script_lies
#trjitt_verify_axioms Trjitt.Decompile.Kind.Synth.code_of_text
#trjitt_verify_axioms Trjitt.Decompile.Kind.Synth.reads
#trjitt_verify_axioms Trjitt.Decompile.Kind.SynthCut.code_of_text
#trjitt_verify_axioms Trjitt.Decompile.Kind.SynthCut.reads
#trjitt_verify_axioms Trjitt.Decompile.Kind.SynthCut.cut_unique
#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesize_verified
#trjitt_verify_axioms Trjitt.Decompile.Kind.SynthCut.certifies
#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesize
#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesizeCut
