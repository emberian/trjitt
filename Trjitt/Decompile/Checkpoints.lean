import Trjitt.Decompile.Components

/-! Resumable certificates. A checkpoint carries the equation back to the
original machine. Every check below is executable, including the PC at a
join. A missed stop, early exit or exhausted budget cannot supply a proof. -/

namespace Trjitt.Decompile
open Sbpf

structure Cursor (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome) where
  left : Nat
  vm : VmState
  link : origin = runFuel p sys left vm

namespace Cursor
variable {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}

def start (p : VerifiedProgram) (sys : SyscallHandler) (fuel : Nat) (s : VmState) :
    Cursor p sys (runFuel p sys fuel s) := ⟨fuel, s, rfl⟩

def through (x : Cursor p sys origin) (fn : Segment p) (stop : Stop) :
    Except String (Cursor p sys origin) :=
  match h : fn.run sys stop x.left x.vm with
  | .leave m t => .ok ⟨m, t, x.link.trans (Segment.leave h)⟩
  | .halt c t => .error s!"unexpected halt {repr c} at PC {t.pc}"

def seek (x : Cursor p sys origin) (g : Graph p) (pc : Nat) :
    Except String (Cursor p sys origin) := do
  let y ← x.through g.program (·.pc == pc)
  unless y.vm.pc == pc do throw s!"expected PC {pc}, reached {y.vm.pc}"
  return y

def finish (x : Cursor p sys origin) (g : Graph p) :
    Except String { s : VmState // origin = .halt .ok s } :=
  match h : g.program.run sys (fun _ => false) x.left x.vm with
  | .halt .ok s => .ok ⟨s, x.link.trans (Segment.halt h)⟩
  | .halt c s => .error s!"unexpected exit {repr c} at PC {s.pc}"
  | .leave _ s => .error s!"unfinished at PC {s.pc}"

end Cursor

namespace Token2022

/-- The extension lookup for type 2 (TransferFeeAmount). The SCC contains
the length-reader call, type comparisons, bounds tests and back edges. -/
def scan {elf : ByteArray} (c : Image elf) : Except String (Segment c.prog) := do
  let some part := c.graph.componentAt 3681 | throw "missing TLV scan"
  unless part.cyclic && part.heads.contains 3680 && part.heads.contains 3697 do
    throw "unexpected TLV component"
  return part.fn

theorem scan_sound {elf : ByteArray} (c : Image elf) {fn : Segment c.prog}
    (_h : scan c = .ok fn) (sys : SyscallHandler) (fuel : Nat) (s : VmState) :
    (fn.run sys (fun _ => false) fuel s).resume c.prog sys = runFuel c.prog sys fuel s :=
  fn.sound ..

#trjitt_verify_axioms scan_sound
#trjitt_verify_axioms Cursor.through
#trjitt_verify_axioms Cursor.finish
end Token2022
end Trjitt.Decompile
