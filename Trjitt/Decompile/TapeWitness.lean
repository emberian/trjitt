-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCompiled

/-!
# Two small paths

The check of `TapeCode.lean` accepts something, and refuses notes that are wrong: a counter that goes up while it is below 200, and is left alone from 200 on.
-/

namespace Trjitt.Decompile.TapeCode.Witness
open Sbpf FissionCert

/-- Below 200: one more; six units. -/
def up : FissionTape :=
  { consts := #[200, 1, 6], ops := #[.load .b8 8, .bin .ltu 3 0, .guard 4 true, .bin .add 3 1, .store .b8 6 8, .out 2 0], calls := #[], ros := #[] }
/-- From 200 on: nothing; one unit. -/
def full : FissionTape :=
  { consts := #[200, 1], ops := #[.load .b8 8, .bin .ltu 2 0, .guard 3 false, .out 1 0], calls := #[], ros := #[] }

def dag : Dag := { consts := #[0, 200, 1, 6], nds := #[.op (.load .b8 8), .op (.bin .ltu 4 1), .op (.bin .add 4 2)] }
def paths : Array Path := #[⟨up, #[1, 2, 3, 4, 5, 0, 6, 0, 0]⟩, ⟨full, #[1, 2, 4, 5, 0, 0]⟩]

/-- `ldxdw r1, [r10-8]; jge r1, 200, +4; add64 r1, 1; stxdw [r10-8], r1; mov64 r0, 1; exit; mov64 r0, 2; exit; mov64 r0, 0; exit` -/
def text : ByteArray := ⟨#[
  0x79, 0xa1, 0xf8, 0xff, 0, 0, 0, 0,  0x35, 0x01, 0x04, 0x00, 200, 0, 0, 0,  0x07, 0x01, 0, 0, 1, 0, 0, 0,  0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0,
  0xb7, 0, 0, 0, 1, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0,  0xb7, 0, 0, 0, 2, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0,  0xb7, 0, 0, 0, 0, 0, 0, 0,  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

def goUp : Acts := .seq .step (.seq (.bind 1 2) (.seq .step (.stop 0)))
def code : PathCode :=
  { inputs := #[(511, 8)], fail := 8, acts := .seq .step (.seq (.bind 1 0) (.fork 5 true goUp (.stop 1)))
    leaves := #[{ puts := [{ w := .b8, a := 8, x := .word 511, d := none }], units := .lit 6 }, { puts := [], units := .lit 1 }] }

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem checked : codeOk #[] prog dag paths code = true := by decide +kernel

/-- The other side of the fork without the fact it needs: the first path said to be there as well. -/
theorem swapped_refused : codeOk #[] prog dag paths { code with acts := .seq .step (.seq (.bind 1 0) (.fork 5 false goUp (.stop 1))) } = false := by decide +kernel
/-- A path whose guard was not tested. -/
theorem untested_refused : codeOk #[] prog dag #[⟨up, #[1, 2, 3, 4, 5, 0, 6, 0, 0]⟩, ⟨up, #[1, 2, 3, 4, 5, 0, 6, 0, 0]⟩] code = false := by decide +kernel
/-- A result read from a word that nothing was written to. -/
theorem unwritten_refused : codeOk #[] prog dag paths { code with leaves := code.leaves.modify 0 fun L => { L with puts := [{ w := .b8, a := 8, x := .word 510, d := none }] } } = false := by decide +kernel
/-- A result that is stored elsewhere. -/
theorem misplaced_refused : codeOk #[] prog dag paths { code with leaves := code.leaves.modify 0 fun L => { L with puts := [{ w := .b8, a := 16, x := .word 511, d := none }] } } = false := by decide +kernel
/-- Units that are not the path's. -/
theorem units_refused : codeOk #[] prog dag paths { code with leaves := code.leaves.modify 1 fun L => { L with units := .lit 2 } } = false := by decide +kernel

end Trjitt.Decompile.TapeCode.Witness
