import Trjitt.CAbiExports

/-! Exercise both entry maps and the emitters of a window check.
    Pass ELF paths to collect static full-pipeline counts. -/
open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Tactics.FrameSpec

private def compileText (text : ByteArray) : IO (PackedIrProg × MachPlan) := do
  let .ok p := FastFrontend.verifyAndLiftPacked .v3 {} text
    | throw <| IO.userError "verification failed"
  let q := FusedPipeline.optimizePackedFusedFull.run p
  return (q, buildMachPlan q (FastFrontend.buildBlockBoundsCfg q))

/-- Conditional entry followed by callx and an exit. The test body starts at PC 3 and holds a branch around a move, which costs less on one
    side. It stays a branch: no operation of the optimized program has two costs, so every block has a replay in the shared cold stream. -/
private def checkBranch (name : String) (body : Array UInt8) : IO Unit := do
  let text := ByteArray.mk (#[0x55,2,2,0,255,255,255,255, 0x8d,2,0,0,0,0,0,0,
    0x95,0,0,0,0,0,0,0] ++ body ++ #[0x95,0,0,0,0,0,0,0])
  let (ir,pl) ← compileText text
  for pc in [:ir.numSlots] do
    if let .macroOp k _ taken other .. := ir.getSlot pc then
      unless taken == other do throw <| IO.userError s!"{name}: {repr k} at {pc} costs {taken} or {other}"
  for b in pl.blocks do
    unless b.blockMaxCu ≤ 1 || (ColdOp.ColdPool.appendRun (.init 8) ir b.startPc.toNat b.endPc.toNat b.blockMaxCu.toNat).2 do
      throw <| IO.userError s!"{name}: the block at {b.startPc} needs a native replay"

private def checkShapes : IO Unit := do
  -- LDDW r7, textVaddr+8 followed by callx r7. The value names an
  -- invalid target. It must not split the instruction loading it.
  let (_, wide) ← compileText (ByteArray.mk #[
    0x18,7,0,0,8,0,0,0, 0,0,0,0,1,0,0,0,
    0x8d,7,0,0,0,0,0,0, 0x07,0,0,0,1,0,0,0, 0x95,0,0,0,0,0,0,0])
  -- A call ends its block and does not start one, so the first block is the load and the call.
  unless wide.blocks[0]!.endPc == 3 && wide.blocks[0]!.blockMaxCu == 2 &&
      wide.callxTable[1]! == .invalidTarget do
    throw <| IO.userError s!"LDDW continuation became a separate block: {repr wide.blocks[0]!}, {repr wide.callxTable[1]!}"
  let g : WindowGuardPlan := ⟨0,false,1,0,8,false,0⟩
  let x := (X64Emit.emitProbeSite default g false 0).cb
  let a := Arm64Emit.emitArm64IndexedWinGuard {} g Arm64Emit.arm64RoWinTblOff 0
  unless x.bytes.size == 14 && a.bytes.size == 40 do
    throw <| IO.userError s!"guard bytes x86 {x.bytes.size}, ARM {a.bytes.size}"
  let (q, plan) ← compileText (ByteArray.mk #[
    0x15,2,2,0,0,0,0,0, 0x8d,2,0,0,0,0,0,0, 0x95,0,0,0,0,0,0,0,
    0xb7,0,0,0,1,0,0,0, 0x15,3,1,0,23,0,0,0, 0xb7,0,0,0,0,0,0,0, 0x95,0,0,0,0,0,0,0])
  let .alu64Imm .mov 0 1 := q.getSlot 3
    | throw <| IO.userError s!"a Boolean result was fused: {repr (q.getSlot 3)}"
  let .coldMidBlock 4 _ := plan.callxTable[4]!
    | throw <| IO.userError "callx must replay the raw branch"
  unless plan.blocks.any (·.startPc == 3) && plan.blocks.any (·.startPc == 5) && !(plan.blocks.any (·.startPc == 4)) do
    throw <| IO.userError "incorrect direct boundaries"
  let tail : Array UInt8 := #[0xbf,0x20,0,0,0,0,0,0, 0xaf,0x40,0,0,0,0,0,0]
  checkBranch "128-bit sum" (#[0x0f,0x32,0,0,0,0,0,0, 0x3d,0x32,1,0,0,0,0,0,
    0x07,4,0,0,1,0,0,0, 0x0f,0x64,0,0,0,0,0,0] ++ tail)
  checkBranch "128-bit difference" (#[0x3d,0x32,1,0,0,0,0,0, 0x07,4,0,0,255,255,255,255,
    0x1f,0x32,0,0,0,0,0,0, 0x1f,0x64,0,0,0,0,0,0] ++ tail)
  checkBranch "saturating difference" #[0x3d,0x32,2,0,0,0,0,0, 0xb7,2,0,0,0,0,0,0,
    0x05,0,1,0,0,0,0,0, 0x1f,0x32,0,0,0,0,0,0, 0xbf,0x20,0,0,0,0,0,0]
  for (k,op) in ([("minimum",0xad),("maximum",0x2d),("selection",0x1d)] : List (String × UInt8)) do
    checkBranch k #[0xbf,0x20,0,0,0,0,0,0, op,0x32,1,0,0,0,0,0, 0xbf,0x30,0,0,0,0,0,0]
  let (r, _) ← compileText (ByteArray.mk #[
    0x15,2,2,0,0,0,0,0, 0x8d,2,0,0,0,0,0,0, 0x95,0,0,0,0,0,0,0,
    0xbf,0x14,0,0,0,0,0,0, 0x55,3,1,0,23,0,0,0, 0x79,0x40,0,0,0,0,0,0, 0x95,0,0,0,0,0,0,0])
  let .fastWinLoad _ _ _ 1 .. := r.getSlot 5
    | throw <| IO.userError s!"missing forwarded base {repr (r.getSlot 5)}"
  let (ir, pl) ← compileText (ByteArray.mk #[
    0x79,0x10,0,0,0,0,0,0, 0x55,0,3,0,7,0,0,0,
    0x79,0x10,8,0,0,0,0,0, 0x55,0,1,0,19,0,0,0,
    0x79,0x10,16,0,0,0,0,0, 0x95,0,0,0,0,0,0,0])
  let edges := WindowEdges.plan ir pl.blocks
  unless edges[0]!.reuseNext && edges[1]!.reuseNext do
    throw <| IO.userError s!"missing fallthrough {repr pl.blocks}"
  let .guarded1 top := edges[0]!.kind | throw <| IO.userError "missing parent guard"
  unless top.span == 24 do throw <| IO.userError s!"expected 24 bytes, got {top.span}"
  IO.println "Guard sizes, seven branches around moves, direct forwarding, cold landing and two fallthroughs passed"

private def counts (file : String) : IO Unit := do
  let .ok l := parseElf (← IO.FS.readBinFile file) | throw <| IO.userError file
  let .ok p := FastFrontend.verifyAndLiftPacked l.version { textVaddr := l.textVaddr } l.text l.entryPc
    | throw <| IO.userError file
  let q := FusedPipeline.optimizePackedFusedFull.run p
  let pl := buildMachPlan q (FastFrontend.buildBlockBoundsCfg q)
  let edges := WindowEdges.plan q pl.blocks
  let mut sites := 0
  let mut skips := 0
  let mut direct := 0
  for i in [:pl.blocks.size] do
    let blk := pl.blocks[i]!
    if !q.isLeader blk.startPc.toNat then direct := direct + 1
    for sl in blk.slices do
      if sl.kind != .plain then sites := sites + 1
    if edges[i]!.reuseNext then
      skips := skips + (match edges[i]!.kind with | .guarded2 .. => 2 | _ => 1)
  IO.println s!"{file}  {sites}  {skips}  {direct}"

def main (args : List String) : IO Unit := do
  checkShapes
  if !args.isEmpty then
    IO.println "ELF  first probes  bypassable probes  direct-only blocks"
    for file in args do counts file
