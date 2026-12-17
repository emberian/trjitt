import Trjitt.Decompile.SymStep
import Trjitt.Decompile.Replay

/-!
# Running the symbolic executor on the Token-2022 TransferChecked example

An untrusted measurement: it runs `Sym.run` from the scenario entry state
with a chosen set of input bytes left symbolic (branches on them follow the
concrete example input) and reports how far the run gets. Nothing here is
part of a proof; `Sym.run_sound` is what turns a successful run into a
statement about the reference semantics.
-/

namespace Trjitt.Decompile.Sym
open Sbpf MainnetBench Layout

/-- The context and entry state for an image, an example input and a
predicate selecting the input bytes left symbolic. -/
def probeStart {elf : ByteArray} (c : Image elf) (b : ByteArray) (symbolic : Nat → Bool) :
    Ctx × St := Id.run do
  let vm := scenarioVm c.loaded c.prog b 200000
  let known := (List.range b.size).filter (fun j => !symbolic j) |>.map (fun j => (j, b.get! j))
  let ro := (List.range c.loaded.rodata.size).map (fun j => (j, c.loaded.rodata.get! j))
  let cx : Ctx := {
    ver := c.prog.version, cfg := c.prog.cfg, code := [(0, c.prog.insns)],
    stack := ⟨vm.mem.stack.vaddr, vm.mem.stack.data.size⟩,
    heap := ⟨vm.mem.heap.vaddr, vm.mem.heap.data.size⟩,
    input := ⟨vm.mem.input.vaddr, vm.mem.input.data.size⟩,
    rodata := ⟨vm.mem.rodata.vaddr, vm.mem.rodata.data.size⟩,
    known, ro }
  let σ0 : St :=
    { pc := vm.pc, regs := vm.regs.map E.k, frames := #[], stack := [], heap := [], input := [],
      used := 0, steps := 0 }
  return (cx, σ0)

def probe {elf : ByteArray} (c : Image elf) (b : ByteArray) (label : String)
    (symbolic : Nat → Bool) : IO Unit := do
  let (cx, σ0) := probeStart c b symbolic
  let ρ : Env := { ver := c.prog.version, input := b }
  let t0 ← IO.monoMsNow
  let res := run cx (some ρ) (fun _ => false) 200000 20000 σ0 [] []
  match res with
  | .error e => IO.println s!"{label}: error: {e}"
  | .ok (o, _, conds) =>
    let (st, ex) := match o with | .next s => (s, false) | .exit s => (s, true)
    IO.println (s!"{label}: exit={ex} steps={st.steps} cu={st.used} conditions={conds.length} " ++
      s!"stack writes={st.stack.length} input writes={st.input.length} r0={repr st.regs[0]!}")
  IO.println s!"{label}: {(← IO.monoMsNow) - t0} ms"

/-- Concrete input; then the three amounts (source, destination, request)
symbolic. -/
def probeTransferChecked {elf : ByteArray} (c : Image elf) : IO Unit := do
  let b := Token2022.exampleInput false false
  let f := Token2022.fields b
  probe c b "TransferChecked, concrete input" (fun _ => false)
  let amounts (j : Nat) : Bool :=
    (Token2022.src ≤ j && j < Token2022.src + 8) || (Token2022.dst f ≤ j && j < Token2022.dst f + 8) ||
    (f.ix + 1 ≤ j && j < f.ix + 9)
  probe c b "TransferChecked, symbolic amounts" amounts
  -- Everything but the layout: account count, duplicate markers, data
  -- lengths and the instruction length stay fixed.
  let layout (j : Nat) : Bool :=
    j < 8 || [first, f.mint, f.dest, f.auth].any (fun h => j == h ||
      (Layout.lengthField h ≤ j && j < Layout.lengthField h + 8)) ||
    (f.ix - 8 ≤ j && j < f.ix)
  probe c b "TransferChecked, symbolic except layout" (fun j => !layout j)

end Trjitt.Decompile.Sym
