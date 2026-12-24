-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.PackedIr

/-!
# Where a guest stops that runs out of units inside a macro

The numbers are those of `PackedSem.stepPackedIr`, for the emitters of both targets.
-/

set_option autoImplicit false

namespace Trjitt.Backend.RegMacro

open Trjitt.Sbpf Trjitt.Ir

/-- The instruction behind slot `pc` is a comparison of two registers. -/
def nextJcc (ir : PackedIrProg) (pc : Nat) : Bool := match ir.getSlot (pc + 1) with
  | .jcc64Reg _ _ _ _ => true
  | _ => false

/-- Where the guest stands when `i` units take it into a macro at `pc`. -/
def stopAt (k : MacroKind) (span ct : Nat) (jcc t : Bool) (pc i : Nat) : Nat := match k with
  | .csel64 | .boolCset64 | .uMin64 | .uMax64 => if span == 4 && t then pc + 3 else pc + i
  | .satSub64 => if span == 4 && ct == 2 && t then pc + 3 else pc + i
  | .u128Add => if jcc && t && i == 2 then pc + 3 else pc + i
  | .u128Sub => match t, jcc with
    | true, true => if i == 2 then pc + 3 else pc + i
    | true, false => if i == 1 then pc + 2 else if i == 2 then pc + 3 else pc + i
    | false, _ => pc + i
  | _ => pc + i

end Trjitt.Backend.RegMacro
