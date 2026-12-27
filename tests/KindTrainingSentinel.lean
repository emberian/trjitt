-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep

/-! Run with tests/run_lean.sh tests/KindTrainingSentinel.lean.
A successful synthesized exit may finish the program or hand control
back to it. Only the second has the saved registers for a continuation. -/

open Trjitt Trjitt.Sbpf Trjitt.Sbpf.Encode Trjitt.Decompile.Kind

namespace TrainingSentinel

def marked (status : ExitCode) (r0 : UInt64) (tag : Option UInt64) : Bool :=
  decide (status = .ok) && r0 == 1 && tag == some handoverMagic

/-- On a certified run, checking the marker rules out the successful
    whole-program alternative of SynthCut.sound. -/
theorem marked_handover {P : VerifiedProgram} {L : Lims} {cut : HandoverCut}
    {S : CallSpec} (k : SynthCut P L cut S) {sys : SyscallHandler} (hs : Obeys sys S)
    {p q z : VmState} {n : Nat} {e : ExitCode} (hp : BeginsAt P L p) (hu : 0 ≤ p.cu.toInt)
    (hq : CodeBegins k.code L k.lay p q) (hn : (n + 1) * nodeFuel < 2 ^ 62)
    (hr : runFuel k.code (metered (veiled sys S.wide k.lay) k.lay.units) n q = .halt e z)
    (hm : marked e (z.getReg 0) (z.mem.load .b8 cut.sentinelAddr) = true) :
    ∃ steps y, Steps P sys steps p y ∧ y.pc = cut.pc ∧ HandoverCodeEnd L k.lay cut y z := by
  simp only [marked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  rcases (k.sound hs hp hu hq hn hr).2 hm.1.1 hm.1.2 with done | resumed
  · have same := done.1.symm.trans hm.2
    exact absurd same (by decide)
  · exact resumed

/-- Both paths below halt successfully with r0=1. The ordinary return
    leaves the tag zero. Neither a stale tag nor a missing word suffices. -/
theorem exit_witnesses :
    marked .ok 1 (some 0x484f4e444f564552) = true ∧
    marked .ok 1 (some 0) = false ∧ marked .ok 1 none = false ∧
    marked .ok 0 (some handoverMagic) = false ∧
    marked .outOfCompute 1 (some handoverMagic) = false := by decide

/-- Update a balance before choosing between a local exit and the
    reporting tail at pc 7. Both branches occur during synthesis. -/
private def program : List Insn :=
  [.ldx .b8 3 1 8, .alu64Imm .add 3 7, .stx .b8 1 3 8,
   .ldx .b8 4 1 16, .jcc64Imm .ne 4 2 0,
   .alu64Imm .mov 0 0, .exit,
   .alu64Reg .mov 0 3, .exit]

private def sample (balance report units : UInt64) : Launch :=
  { input := [0, balance, report].foldl pushW .empty, r2 := 0x400000008, units }

private def check (ver : Version) : IO Unit := do
  let text := program.foldl (pushInsn ver) .empty
  let .ok prog := verifyProgramWithConfig ver text 0 (.forVersion ver)
    | throw <| IO.userError "fixture did not verify"
  let P : Loaded := { prog, ro := .empty, roAt := if ver == .v3 then 0 else 0x100000000 }
  let cut : HandoverCut := ⟨7, 0x200001000, []⟩
  let L : Lims := { stack := 262144, heap := 32768, cut := some cut }
  let a := sample 30 1 50000
  let b := sample 70 1 40000
  let early := sample 50 0 50000
  let J : KindJob := { lims := L, sysvars := [], runs := #[a, early] }
  let start := fun (l : Launch) => l.state prog L P.ro P.roAt
  let sys : SyscallHandler := fun _ s => .halt .syscallAbort s
  let seen := J.runs.foldl (fun s l => (trace prog sys l.units.toNat (start l) s).1) (Seen.new prog)
  let .ok k := synthesizeCut prog L cut (runtimeSpec J.changes) seen
    | throw <| IO.userError "no synthesized cut"
  if k.lay.free then throw <| IO.userError "expected a journaled cut"
  let run := fun (l : Launch) =>
    let fuel := min (2 ^ 32) (8 * l.units.toNat + 65536)
    let q := { ((start l).setReg 3 l.units).setReg 10 k.lay.fp with
               pc := k.code.entryPc, cu := fuel.toUInt64.toInt64 }
    runFuel k.code (metered (veiled sys (runtimeSpec J.changes).wide k.lay) k.lay.units) fuel q
  for (l, balance, resume) in [(a, (37 : UInt64), true), (b, 77, true), (early, 57, false)] do
    let .halt .ok z := run l | throw <| IO.userError "synthesized execution did not succeed"
    let tag := z.mem.load .b8 cut.sentinelAddr
    unless z.getReg 0 == 1 && tag == some (if resume then handoverMagic else 0) &&
           z.mem.load .b8 0x400000008 == some balance do
      throw <| IO.userError s!"unexpected exit r0={z.getReg 0} tag={tag}"
    let .halt .ok ref := runFuel prog sys l.units.toNat (start l)
      | throw <| IO.userError "reference execution failed"
    unless ref.mem.input.data == z.mem.input.data do throw <| IO.userError "balance differs"
    if resume then
      let .halt .outOfCompute y := runFuel prog sys 5 (start l)
        | throw <| IO.userError "reference stopped before the cut"
      unless y.pc == cut.pc && y.frames.isEmpty && z.mem.load .b8 k.lay.units == some y.cu.toUInt64 &&
             (List.range 11).all (fun i => z.mem.load .b8 (cut.hoBase + 8*i.toUInt64) == some y.regs[i]!) do
        throw <| IO.userError "wrong continuation state"
    else
      unless z.mem.load .b8 k.lay.units == some ref.cu.toUInt64 &&
             z.mem.load .b8 k.lay.ret == some (ref.getReg 0) do
        throw <| IO.userError "wrong local return"
  let admit := fun (rows : Array Launch) => rows.all fun l =>
    match run l with
    | .halt status z => marked status (z.getReg 0) (z.mem.load .b8 cut.sentinelAddr)
    | .cont _ => false
  unless admit #[a, b] do throw <| IO.userError "two valid handovers refused"
  if admit #[a, early] then throw <| IO.userError "accepted local exit in second sample"
  if admit #[early, b] then throw <| IO.userError "accepted local exit in first sample"
  IO.println s!"{repr ver}: two handovers accepted, both mixed pairs refused, registers, units and balance agree"

end TrainingSentinel

#trjitt_verify_axioms TrainingSentinel.marked_handover
#trjitt_verify_axioms TrainingSentinel.exit_witnesses

def main : IO Unit := do
  for v in [Version.v0, Version.v3] do TrainingSentinel.check v
