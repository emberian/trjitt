/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.Arm64MeterRun

/-! Execute relocated skew headers on the LNSym stepper, including both signs
    of the charge and tests on both sides of a possible earlier fault. -/

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit.Meter
open Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim Trjitt.Emit.Arm64Stepper
open Arm64Meter Arm64Emit Arm64MemCallProofs Arm64IsaLemmas Arm64ExtStepper

private def trial (m : At) (cu : Int) (live : Bool) : IO Unit := do
  let header := if live then emitLive else emit
  let b := header (CodeBuf.emptyWithCapacity 64 0 1) m 0
  let cost := if live then liveWords m else words m
  let size := 4 * cost
  unless b.bytes.size == size && b.fixupCount == (if m.test then 1 else 0) do
    throw (IO.userError "header measure")
  let code := applyArm64Fixups b #[128]
  let s := w (.GPR xCu) (BitVec.ofInt 64 (cu + m.phi)) (entry code)
  let short := m.test && cu < m.paid && cu < (m.sure : Int)
  let steps := if !short then cost else
    if live then debitWords (trim m) + loadWords (cut (trimmed m)) + 2 else loadWords (cut m) + 2
  let t := runSteps stepi_arm64_ext steps s
  let expected := if short then min m.paid (m.sure : Int) else m.paid
  let dest := if short then 128 else size
  unless decide (r .ERR t = .None) && r .PC t == BitVec.ofNat 64 (65536 + dest) &&
      r (.GPR xCu) t == BitVec.ofInt 64 (cu - expected) do
    throw (IO.userError s!"charge {m.charge}, phi {m.phi}, sure {m.sure}, CU {cu}, steps {steps}")

def main : IO Unit := do
  let mut n := 0
  for charge in ([-4294967295, -4096, -4095, -1, 0, 1, 4095, 4096, 65536, 217543, 4294967295] : List Int) do
    for phi in ([-19, 0, 23] : List Int) do
      for test in [false, true] do
        let m : At := { charge, phi, test, sure := 3 }
        for cu in [-3, 0, 2, 3, 4, m.paid - 1, m.paid, m.paid + 1] do
          trial m cu false
          trial m cu true
          n := n + 2
        for cu in [-(2^62), 2^63 - 2, 2^63 - 1] do
          trial m cu true
          n := n + 1
  IO.println s!"{n} ARM64 skew header executions passed"
