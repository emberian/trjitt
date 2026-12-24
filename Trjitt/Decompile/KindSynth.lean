-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindBuild
import Trjitt.Decompile.KindLower

/-!
# From runs of a program to code that needs no check

`synthesize` looks at what some runs of a program did and gives an sBPF program for the proved compiler, with the proof of what it is worth (`Synth.sound`).
The graph follows the program because of how it was made (`build_answers`), and so does the code follow the graph (`written_follows`). Neither is followed a second time:
what is looked at in the end is that the verifier's instructions are the ones that were written, one comparison for each.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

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
  /-- **What it is worth.** On the memory that the program would start on: however a run of the code ends, its journal takes the accounts back (`undo_sound`). And if it
  ends with `r0 = 1`, the program ends well from the same start, with the value, the units, the return data and the accounts that the code leaves. -/
  sound : ∀ {sys : SyscallHandler}, Obeys sys S → ∀ {p q z : VmState} {n : Nat} {c : ExitCode}, Starts P L p → 0 ≤ p.cu.toInt → CodeStarts code p q → (n + 1) * nodeFuel < 2 ^ 62 →
    runFuel code (metered (veiled sys S lay) lay.units) n q = .halt c z →
    Undoable L lay p.mem z.mem ∧ (c = .ok → z.getReg 0 = 1 → ∃ k y, (∀ e, runFuel P sys (k + e) p = .halt .ok y) ∧ SameEnd lay y z)

/-- The text of instructions by slot. -/
def textOf (insns : Array (Option Insn)) : ByteArray :=
  insns.foldl (fun b i => match i with | some i => pushCode b i | none => b) (.emptyWithCapacity (8 * insns.size))

/-- Calls that may look at anything find all that the program has stored: then its stores to the stack and the heap stay from the start. -/
def keepFirst (S : CallSpec) (L : Lims) (seen : Seen) : List (Nat × Nat) :=
  if seen.calls.any fun h => (S.reads h).isNone && (S.writes h).isSome then [(0x200000000, 0x200000000 + L.stack), (0x300000000, 0x300000000 + L.heap)] else []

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
      let E := W.script.notes
      match assemble (W.script.map (·.2.code.link W.lay E)) with
      | .error e => .error e
      | .ok (insns, at_) =>
        let text := textOf insns
        match verifyProgramWithConfig P.version text 0 (.forVersion P.version) with
        | .error e => .error s!"verifier: {repr e}"
        | .ok Q =>
          if h : (Q.version = P.version ∧ Q.cfg.enableStackFrameGaps = false) ∧ W.lay.wf L = true ∧ 0 < (B.graph K.extra K.ghost).nodes.size ∧ W.script.lies Q at_ = true then
            .ok { text, code := Q, lay := W.lay, nodes := B.whole.nodes.size, ops := B.ops, rounds := (B.rounds, W.rounds), why := B.why ++ W.why, layOk := h.2.1,
                  sound := fun hS _ _ _ _ _ hp hcu hq hn hrun =>
                    synthesized_sound hS h.1.1 h.1.2 h.2.1 (W.first h.2.2.1) h.2.2.2 (by rw [W.graph]; exact build_answers hg hS seen apart _ _ 40 120000 _ 0) hp hcu hq hn hrun }
          else .error "the text is not what was written"
  else .error "stack frames with gaps"

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.synthesize
