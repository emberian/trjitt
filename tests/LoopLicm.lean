import Trjitt.Backend.TargetBytes
import Trjitt.Backend.LoopWindowHoist
import Trjitt.Ir.LoopLicm
import Trjitt.Ir.OperandWf
import Trjitt.Backend.X64Replay

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend LoopLicm

namespace LoopTests

def pack (ops : Array IrOpView) : PackedIrProg := Id.run do
  let n := ops.size
  let mut p : PackedIrProg := {
    version := .v0, entryPc := 0, numSlots := n,
    leaders := (BitSet.empty n).set 0, slots := zeroByteArray (16*n), rawText := zeroByteArray (8*n) }
  for q in [:n] do p := p.setSlot q ops[q]!
  return Reach.directView p

def obs (out : StepOutcome) : Option ExitCode × Nat × Int64 × Array UInt64 :=
  match out with
  | .halt c vm => (some c, vm.pc, vm.cu, vm.regs)
  | .cont vm => (none, vm.pc, vm.cu, vm.regs)

def imageSize (p : PackedIrProg) : Nat :=
  (x64Bytes 1 p (FastFrontend.buildBlockBoundsCfg p)).size

def test (label : String) (ops : Array IrOpView) (hits : List Nat) : IO Unit := do
  let p := pack ops
  let q := loopLicmPass.run p
  let edits := (List.range p.numSlots).filter fun pc => p.getSlot pc != q.getSlot pc
  unless edits == hits do throw (IO.userError s!"{label} expected {hits}, got {edits}")
  unless operandWfBool q do throw (IO.userError s!"operand error {label}")
  for x in edits do
    unless q.getSlot x == replacement (p.getSlot x) &&
        (p.getSlot x).slotStride == (q.getSlot x).slotStride &&
        (p.getSlot x).maxCu == (q.getSlot x).maxCu do
      throw (IO.userError s!"bad rewrite at {x}")
  for fuel in [:25] do
    for c in [:25] do
      let vm : VmState := {
        regs := #[0,129,771,3,0,0,0,0,0,0,0], pc := 0, cu := Int64.ofNat c,
        frames := #[], mem := default}
      let run := fun ir => obs (packedSemantics.runFuel ir defaultSyscallHandler fuel vm)
      unless run p == run q do throw (IO.userError s!"{label} fuel {fuel} CU {c}")
  if hits.isEmpty then IO.println s!"{label} rejected"
  else
    let replay := fun ir => X64ColdMacro.replaysAt ir hits.head!
    IO.println s!"{label} {edits} image {imageSize p} -> {imageSize q} replay {replay p} -> {replay q}"

def all : IO Unit := do
  let m : IrOpView := .alu64Imm .mov 2 (-17)
  let r : IrOpView := .alu64Reg .mov 2 1
  let w : IrOpView := .lddw 2 0x123456789abcdef0
  let l : IrOpView := .macroOp .leaImm64 2 2 2 2 1 0 0 17 0
  let inc : IrOpView := .alu64Imm .add 2 17
  let use : IrOpView := .alu64Reg .xor 0 2
  let dec : IrOpView := .alu64Imm .sub 3 1
  let br : Int16 → IrOpView := fun d => .jcc64Imm .ne 3 d 0
  test "movImm" #[m,m,use,dec,br (-4),.exit] [1]
  test "copy" #[r,r,use,dec,br (-4),.exit] [1]
  test "lddw" #[w,.empty,w,.empty,use,dec,br (-5),.exit] [2]
  test "lea" #[l,inc,.nop 1,.nop 1,l,inc,use,dec,br (-5),.exit] [4]
  test "cross-width" #[.lddw 2 (sext32To64 (-17)),.empty,m,use,dec,br (-4),.exit] [2]
  test "diamond" #[m,.jcc64Imm .eq 3 2 2,m,use,dec,br (-5),.exit] [2]
  test "changed-constant" #[.alu64Imm .mov 2 18,m,use,dec,br (-4),.exit] []
  test "changed-source" #[r,r,.alu64Imm .add 1 1,dec,br (-4),.exit] []
  test "changed-destination" #[m,m,inc,dec,br (-4),.exit] []
  test "entry-at-header" #[m,use,dec,br (-4),.exit] []
  test "bypass" #[.jcc64Imm .eq 1 1 5,m,m,use,dec,br (-4),.exit] []
  test "callx" #[m,m,use,dec,br (-4),.callReg 1,.exit] []
  test "alias" #[.alu64Reg .mov 2 2,.alu64Reg .mov 2 2,use,dec,br (-4),.exit] []
  test "cached" #[m,.checkedWindow 0 false 2 0 8,m,use,dec,br (-4),.exit] []
  let g : WindowGuardPlan := ⟨0,false,1,0,8,false,0⟩
  let check := fun op => LoopWindowHoist.keep?
    (pack #[.fastWinLoad 0 .b8 2 1 0 0,op,dec,br (-4),.exit]) (.guarded1 g) [0,1,2,3]
  unless check use && !check (.alu64Imm .add 1 1) && !check (.alu64Imm .div 2 7) &&
      !check (.callSyscall 123) do throw (IO.userError "window routing")
  let route := fun (ir : PackedIrProg) =>
    let bs := (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)).blocks.map X64Stream.localBlock
    (bs, X64Emit.streamEdges ir (bs.map X64Stream.header) (fun i => bs[i]!))
  -- A read-only check at PC 0 reaches PC 2 through the conditional fallthrough.
  -- The taken latch at PC 3 targets the public entry for PC 2.
  let warm := pack #[.fastWinLoad 0 .b8 2 1 0 0, .jcc64Imm .eq 3 3 0,
    .fastWinLoad 0 .b8 3 1 0 0, br (-2), .exit]
  let (bs, edges) := route warm
  unless bs.size == 3 && bs[1]!.startPc == 2 && edges[0]!.reuseNext &&
      !edges[1]!.reuseNext && LoopWindowHoist.keep? warm (WindowEdges.firstKind bs[1]!) [2,3] do
    throw (IO.userError s!"warm window route {bs.size} {edges.map (·.reuseNext)}")
  -- WindowEdges.cleanLoads admits loads only. With the counter update in the checked
  -- slice of the loop block the fallthrough takes the public entry, and the loop path
  -- still keeps the window.
  let mixed := pack #[.fastWinLoad 0 .b8 2 1 0 0, .jcc64Imm .eq 3 3 0,
    .fastWinLoad 0 .b8 4 1 0 0, dec, br (-3), .exit]
  let (ms, medges) := route mixed
  unless ms.size == 3 && ms[1]!.startPc == 2 && !medges[0]!.reuseNext &&
      !medges[1]!.reuseNext && LoopWindowHoist.keep? mixed (WindowEdges.firstKind ms[1]!) [2,3,4] do
    throw (IO.userError s!"mixed window route {ms.size} {medges.map (·.reuseNext)}")
  let store := pack #[.fastWinStoreReg 0 .b8 1 2 0 0, dec, br (-3), .exit]
  unless LoopWindowHoist.keep? store (.guarded1 {g with writable := true}) [0,1,2] do
    throw (IO.userError "checked store")
  -- With a plain intervening block the vector planner supplies the copy.
  let multi := pack #[.fastWinLoad 0 .b8 2 1 0 0, .jcc64Imm .eq 3 5 0, .nop 1,
    .jcc64Imm .eq 3 3 0, .fastWinLoad 0 .b8 4 1 0 0, dec, br (-3), .exit]
  let vs := (buildMachPlan multi (FastFrontend.buildBlockBoundsCfg multi)).blocks.map X64Stream.localBlock
  let es := X64Emit.streamEdges multi (vs.map X64Stream.header) (fun i => vs[i]!)
  let plan := X64Xmm.plan multi vs.size (fun i => vs[i]!) es
  let .guarded1 w := WindowEdges.firstKind vs[2]! | throw (IO.userError "missing guard")
  let x := (X64Xmm.hint plan 4).first.xmm
  let can := fun ir ps => LoopWindowHoist.keepXmm? ir ps vs[2]! [4,5,6] w x
  let overwrite := plan.modify 4 fun h => {h with save0 := x}
  unless can multi plan && !can multi overwrite && !can (multi.setSlot 5 (.alu64Imm .add 1 8)) plan do
    throw (IO.userError "XMM loop path")
  IO.println "window, preheader edge, checked store, and XMM cases passed"

end LoopTests

def main : IO Unit := LoopTests.all
