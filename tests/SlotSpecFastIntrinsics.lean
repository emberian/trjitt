-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecFast
import Trjitt.Ir.FastFrontend
import Trjitt.SbpfEncode

/-! Differential checks for the exact prepared call path, including cuts inside calls. -/
namespace Trjitt.Tests.SlotSpecFastIntrinsics
open Trjitt.Decompile
open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Ir Trjitt.Ir.SlotSpec
open Trjitt.Ir.SlotSpecialize Trjitt.Ir.SlotSpecFast Trjitt.Ir.SlotSpecFast.Intrinsics

private def helper : ByteArray :=
  let start := Encode.pushInsn .v0 (Encode.pushInsn .v0 .empty (.callImm 2)) .exit
  Multi3Packed.multi3Ops.foldl (fun b op => Encode.pushInsn .v0 b ((toInsn op).getD .exit)) start

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def sample (x y out : UInt64) : Trail :=
  let t : VmState := {
    pc := 0, cu := 100, frames := #[]
    regs := #[77, out, x, 13, y, 17, 21, 22, 23, 24, 0x200001000]
    mem := {
      rodata := ⟨0x100000000, .empty, false⟩, stack := ⟨0x200000000, zeros 16384, true⟩,
      heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, .empty, true⟩ } }
  let m : Marks := ⟨zeros 16, zeros 16384, .empty, .empty, #[], #[]⟩
  ⟨t, m, .start t m, 0⟩

private def same (a b : Trail) : Bool :=
  a.k == b.k && a.t.pc == b.t.pc && a.t.cu == b.t.cu && a.t.regs == b.t.regs &&
  a.t.frames.size == b.t.frames.size && a.t.mem.stack.data == b.t.mem.stack.data &&
  a.T.regs == b.T.regs && a.T.stack == b.T.stack && a.T.fm == b.T.fm &&
  a.S.regs == b.S.regs && a.S.stack == b.S.stack && a.S.fr == b.S.fr

private def check (p : PackedIrProg) (pp : PreparedPrefix p) (x y : UInt64) (expected : Nat) : IO Unit := do
  let a := sample x y 0x200000ff0
  let c : SyscallCfg := { vm := p.cfg }
  let allow := fun _ : UInt32 => false
  let some (n, b) := fastIntrinsicStep pp.intrinsics 45 a | throw <| IO.userError "no multiply jump"
  unless n == expected && n == Multi3Packed.multi3Steps x y && b.k == n && b.t.pc == 1 do
    throw <| IO.userError s!"wrong return/count {n} vs {expected}"
  unless (fastIntrinsicStep pp.intrinsics (n-1) a).isNone do throw <| IO.userError "short budget"
  let env : SlotEnv := { template := a.t, marks := a.T, maxSteps := n }
  let some (sp, log, calls) := planPrepared pp c allow .stop env 0 | throw <| IO.userError "lost cut"
  unless sp.steps == n && sp.cuCost == n && sp.resumePc == 1 && log.isEmpty && calls == 0 do
    throw <| IO.userError "wrong prepared plan"
  unless (planPrepared pp c allow .stop { env with maxSteps := n-1 } 0).isNone do
    throw <| IO.userError "published a nested cut"
  let aliased := sample x y 0x200001ff0
  let dirty := { a with T := { a.T with regs := (a.T.regs.set! 6 9).set! 14 77 },
                         S := (a.S.setReg 3 #[11,12]).setReg 6 #[77] }
  let taint := { a with T := a.T.setReg 2 true }
  unless (fastIntrinsicStep pp.intrinsics 45 taint).isNone do throw <| IO.userError "tainted carry"
  let out := (ByteArray.empty.push 27, 9)
  for z in [a, aliased, dirty, taint, sample x y 0] do
    for fuel in [0, 1, 7, 22, 29, 40, n-1, n, n+1] do
      let slow := skipRun c allow .stop pp.opened fuel z
      let fast := replay pp.intrinsics c allow .stop fuel z out
      match slow, fast with
      | none, none => pure ()
      | some l, some (r, bytes, count) =>
        unless same l r && bytes == out.1 && count == out.2 do throw <| IO.userError "trail mismatch"
      | _, _ => throw <| IO.userError s!"different stop at {fuel}"

def tests : IO Unit := do
  let .ok p := FastFrontend.verifyAndLiftPacked .v0 {} helper | throw <| IO.userError "verify"
  let some pp := preparePrefix p | throw <| IO.userError "prepare"
  unless pp.intrinsics.has 2 do throw <| IO.userError "missing table entry"
  check p pp 0 0 45
  check p pp 0xffffffff 0x180000001 44
  check p pp 0xfffffffffffffffe 0x80000000fedcba98 44
  check p pp 0xffffffffffffffff 0xffffffffffffffff 43
  -- A prologue match is only a hint. Introduce an actual syscall after both
  -- spills. The cached body must stop there, and replay must log it once.
  let q := p.setSlot 4 (.callSyscall SYS_SOL_LOG)
  let table := prepare q
  let c : SyscallCfg := { vm := q.cfg }
  let m := hostModel c .empty
  let a := sample 3 0 0x200000fe0
  let allow := fun h => h == SYS_SOL_LOG
  unless table.has 2 && (fastIntrinsicStep table 45 a).isNone do throw <| IO.userError "bad prologue hit"
  let some (r, bytes, calls) := replay table c allow m 4 a (.empty, 0)
    | throw <| IO.userError "lost syscall"
  unless calls == 1 && bytes.data == #[3,0,0,0,0,0,0] && r.k == 104 && r.t.pc == 5 do
    throw <| IO.userError "bad syscall record"
  unless (replay table c (fun _ => false) m 4 a (.empty, 0)).isNone do
    throw <| IO.userError "crossed a disallowed syscall"


/-- Optional native differential sweep on a relocated text image. The source
    certifier supplies the expected path-dependent cost independently of the
    packed effect compiler. -/
def real (ver : Version) (entry : Nat) (file : String) : IO Unit := do
  let raw ← IO.FS.readBinFile file
  let .ok p := FastFrontend.verifyAndLiftPacked ver {} raw entry | throw <| IO.userError "lift"
  let some pp := preparePrefix p | throw <| IO.userError "direct entries"
  let q := asProg pp.opened
  let fs := (Udiv128.targets q).filter fun f => plausible q 4000 [f] {}
  let specs := Udiv128.scanOf q fs
  let c : SyscallCfg := { vm := p.cfg }
  let allow := fun _ : UInt32 => false
  let mut failures := 0
  for (f, spec) in specs do
    let some pc := (Array.range p.numSlots).find? (fun pc => p.getSlot pc == .callImm f.toUInt32)
      | throw <| IO.userError "call site"
    let mut counts := #[]
    for (lo,hi,y,z) in #[(17,13,12345,0), (0xffffffffffffffff,0xffffffffffffffff,12345,3),
        (17,0xffffffffffffffff,12345,3), (0,0,1,0), (12,3,64,1), (1,0,127,0)] do
      let base := sample lo y 0x200000fe0
      let rs : Array UInt64 := if spec.regs then #[0,lo,hi,y,z,0] else #[0,0x200000fe0,lo,hi,y,z]
      let regs := rs ++ #[6,7,8,9,0x200001000]
      let a := { base with t := { base.t with regs, pc } }
      let fuel := 1 + spec.steps (Summary.Regs.ofArray regs)
      let some slow := skipRun c allow .stop pp.opened fuel a | throw <| IO.userError s!"scalar {f}"
      let some (fast, _, k) := replay pp.intrinsics c allow .stop fuel a (.empty, 0)
        | throw <| IO.userError s!"replay {f}"
      unless same slow fast && k == 0 && fast.t.pc == pc + 1 && fast.k == fuel do
        throw <| IO.userError s!"wrong trail for {f}"
      match fastIntrinsicStep pp.intrinsics fuel a with
      | some (n, b) =>
        unless n == fuel && same b slow do throw <| IO.userError s!"wrong charge at {f}"
        counts := counts.push n
      | none =>
        failures := failures + 1
        let some b := skipStep c allow .stop pp.opened a | throw <| IO.userError "call"
        let some h := follow pp.intrinsics f ignoreWrites 0 (fuel-1) b | throw <| IO.userError "failed"
        IO.println s!"fallback {f} after {h.steps} at {h.trail.t.pc}, budget {fuel}"
    let fixed := decide (spec.cost.w = .nil ∧ spec.cost.way = .done)
    IO.println s!"{file} {f} {repr spec.kind} constant={fixed} counts={counts}"
  if failures > 0 || specs.isEmpty then throw <| IO.userError s!"{failures} missed calls"

#trjitt_verify_axioms fastIntrinsicStep_sound
#trjitt_verify_axioms replay_eq
#trjitt_verify_axioms evalPrepared_eq
#trjitt_verify_axioms planPrepared_checked

end Trjitt.Tests.SlotSpecFastIntrinsics

/-- Supply optional triples of sBPF version, entry PC and relocated raw text. -/
def main (args : List String) : IO Unit := do
  Trjitt.Tests.SlotSpecFastIntrinsics.tests
  for i in [0:args.length:3] do
    let some v := Trjitt.Sbpf.Version.ofFlags args[i]!.toNat!.toUInt32 | throw <| IO.userError "version"
    Trjitt.Tests.SlotSpecFastIntrinsics.real v args[i+1]!.toNat! args[i+2]!
