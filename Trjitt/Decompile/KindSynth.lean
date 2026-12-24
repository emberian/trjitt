-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindBuild
import Trjitt.Decompile.KindLower

/-!
# From runs of a program to code that needs no check

`synthesize` looks at what some runs of a program did and gives an sBPF program for the proved compiler, with the proof of what it is worth (`Synth.sound`).
The graph follows the program because of how it was made (`build_answers`), and so does the code follow the graph (`written_follows`). The verifier's program is the code that was written (`script_lies`). Nothing is
looked at a second time.
-/

namespace Trjitt.Decompile.Kind
open Sbpf Sbpf.Encode

/-- **Synthesized code for the program `P`.** -/
structure Synth (P : VerifiedProgram) (L : Lims) (S : CallSpec) where
  text : ByteArray
  code : VerifiedProgram
  lay : Lay
  /-- For whoever wants to know: nodes and operations of the graph, rounds of the builder and of the writer, and why something is missing. -/
  nodes : Nat
  ops : Nat
  rounds : Nat × Nat
  why : Array String
  layOk : lay.wf L = true
  flat : code.cfg.enableStackFrameGaps = false
  /-- **What it is worth.** On the memory that the program would start on: however a run of the code ends, its journal takes the accounts back (`undo_sound`). And if it
  ends with `r0 = 1`, the program ends well from the same start, with the value, the units, the return data and the accounts that the code leaves. -/
  sound : ∀ {sys : SyscallHandler}, Obeys sys S → ∀ {p q z : VmState} {n : Nat} {c : ExitCode}, Starts P L p → 0 ≤ p.cu.toInt → CodeStarts code lay p q → (n + 1) * nodeFuel < 2 ^ 62 →
    runFuel code (metered (veiled sys S lay) lay.units) n q = .halt c z →
    Undoable L lay p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd lay y z)

/-- **The verifier's program is what was written.** -/
theorem script_lies {ver : Version} {L : Lims} {S : CallSpec} {Y : Lay} {W : Script ver L S Y} {t : ByteArray} {at_ : Array Nat}
    (h : assemble ver (W.map (·.2.code.link ver Y W.notes)) = .ok (t, at_)) {cfg : AgaveConfig} {Q : VerifiedProgram} (hQ : verifyProgramWithConfig ver t 0 cfg = .ok Q) : W.lies Q at_ := by
  obtain ⟨-, h1, h2⟩ := assembled_placed (fun c hc => by
    obtain ⟨w, -, rfl⟩ := Array.mem_map.mp hc; exact link_fits _) h hQ
  exact ⟨h1, fun j w hw => h2 j _ (by rw [Array.getElem?_map, hw]; rfl)⟩

/-- Calls that may look at anything find all that the program has stored: then its stores to the stack and the heap stay from the start. -/
def keepFirst (S : CallSpec) (L : Lims) (seen : Seen) : List (Nat × Nat) :=
  if seen.calls.any fun h => (S.reads h).isNone && (S.writes h).isSome then [(0x200000000, 0x200000000 + L.stack), (0x300000000, 0x300000000 + L.heap)] else []

/-- One frame that is as large as `r10` reaches. The code calls no function of its own. -/
def codeConfig (ver : Version) : AgaveConfig := { AgaveConfig.forVersion ver with stackFrameSize := 32768 }

/-- **Code for what was seen.** `apart`: a function has a copy for every chain of calls that leads to it. `most`: operations of the graph at most. -/
def synthesize (P : VerifiedProgram) (L : Lims) (S : CallSpec) (seen : Seen) (apart : Bool := true) (most : Nat := 20000) : Except String (Synth P L S) :=
  if hg : P.cfg.enableStackFrameGaps = false then
    let B := build P L S seen apart 40 120000 (keepFirst S L seen) 0
    if B.ops > most then .error "too large" else
    if B.ops = 0 && B.whole.nodes.size ≤ 1 then .error s!"{B.why.toList}" else
    match lowerKind P.version L S (fun e g => B.graph e g) B.hints B.roams with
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
            .ok { text, code := Q, lay := W.lay, nodes := B.whole.nodes.size, ops := B.ops, rounds := (B.rounds, W.rounds), why := B.why ++ W.why, layOk := h.1, flat := by rw [(verified_reads hQ).2.1]; rfl,
                  sound := fun hS _ _ _ _ _ hp hcu hq hn hrun =>
                    synthesized_sound hS (verified_reads hQ).1 (by rw [(verified_reads hQ).2.1]; rfl) h.1 (W.first h.2) (script_lies ha hQ)
                      (by rw [W.graph]; exact build_answers hg hS seen apart _ _ 40 120000 _ 0) hp hcu hq hn hrun }
          else .error "no room for the code's words"
  else .error "stack frames with gaps"

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.script_lies
#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesize
