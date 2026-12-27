import Trjitt.CAbiExports

/-! Exercise both entry maps and the emitters of a window check.
    Pass ELF paths to collect static full-pipeline counts. -/
open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Tactics.FrameSpec

private def compileText (text : ByteArray) : IO (PackedIrProg × MachPlan) := do
  let .ok p := FastFrontend.verifyAndLiftPacked .v3 {} text
    | throw <| IO.userError "verification failed"
  let q := FusedPipeline.optimizePackedFusedFull.run p
  return (q, buildMachPlan q (FastFrontend.buildBlockBoundsCfg q))

/-- Conditional entry followed by callx and an exit. The test body starts
    at PC 3 and all of its interior slots are possible indirect landings. -/
private def checkDiamond (kind : MacroKind) (body : Array UInt8) : IO Unit := do
  let text := ByteArray.mk (#[0x55,2,2,0,255,255,255,255, 0x8d,2,0,0,0,0,0,0,
    0x95,0,0,0,0,0,0,0] ++ body ++ #[0x95,0,0,0,0,0,0,0])
  let (ir,pl) ← compileText text
  let .macroOp k span .. := ir.getSlot 3
    | throw <| IO.userError s!"expected {repr kind}, found {repr (ir.getSlot 3)}"
  unless k == kind do throw <| IO.userError s!"expected {repr kind}, found {repr k}"
  for i in [1:span.toNat] do
    let .coldMidBlock .. := pl.callxTable[3+i]! | throw <| IO.userError "warm macro interior"

/-- Check the actual right-to-left plans on the Quick path. The child's
    public entry stays checked even when the hot fallthrough skips it. -/
private def checkQuickEdges : IO Unit := do
  let text := ByteArray.mk #[
    0x79,0x10,0,0,0,0,0,0, 0xa5,0,3,0,136,0,0,0,
    0x79,0x13,8,0,0,0,0,0, 0x55,3,1,0,0,0,0,0,
    0x79,0x10,128,0,0,0,0,0, 0x95,0,0,0,0,0,0,0]
  let .ok ir := FastFrontend.verifyAndLiftPacked .v3 {} text
    | throw <| IO.userError "verification failed for the length check"
  let q := OptPreset.quick.pass.run ir
  let cfg := FastFrontend.buildBlockBoundsCfg q
  let pl := buildMachPlan q cfg
  let stream := X64Stream.build q cfg
  for edges in [WindowEdges.plan q pl.blocks, X64Emit.streamEdges q stream.headers stream.block] do
    let .guarded1 g := edges[0]!.kind | throw <| IO.userError "missing Quick guard"
    unless edges[0]!.reuseNext && edges[1]!.reuseNext && !edges[2]!.reuseNext &&
        g.baseReg == 1 && g.minOff == 0 && g.span == 136 && !g.writable do
      throw <| IO.userError s!"expected one read check over 136 bytes on fallthrough, got {repr pl.blocks}"

  -- Load the same two keys in the opposite order. The second pair must
  -- keep the first pair's physical slots, with different spans.
  let dual := ByteArray.mk #[
    0x79,0x13,8,0,0,0,0,0, 0x79,0x24,8,0,0,0,0,0,
    0x5d,0x43,2,0,0,0,0,0, 0x79,0x23,24,0,0,0,0,0,
    0x79,0x14,0,0,0,0,0,0, 0x95,0,0,0,0,0,0,0]
  let .ok raw := FastFrontend.verifyAndLiftPacked .v3 {} dual
    | throw <| IO.userError "verification failed for the key pair"
  let r := OptPreset.quick.pass.run raw
  let blocks := X64Stream.build r (FastFrontend.buildBlockBoundsCfg r)
  let ab := X64Emit.streamEdges r blocks.headers blocks.block
  let .guarded2 a b := ab[0]!.kind | throw <| IO.userError "missing Quick pair"
  unless ab[0]!.reuseNext && a.baseReg == 1 && a.minOff == 0 && a.span == 16 &&
      b.baseReg == 2 && b.minOff == 8 && b.span == 24 && a.winSlot != b.winSlot do
    throw <| IO.userError "Quick lost the two window pointers on reversed use"
  -- The constant between the load and the branch prevents the private
  -- route. The ordinary fallthrough can still use a checked XMM copy.
  let mixed := ByteArray.mk #[
    0x79,0x10,0,0,0,0,0,0, 0x18,3,0,0,42,0,0,0, 0,0,0,0,1,0,0,0,
    0x5d,0x30,2,0,0,0,0,0, 0x79,0x12,160,0,0,0,0,0,
    0x79,0x11,168,0,0,0,0,0, 0x95,0,0,0,0,0,0,0]
  let .ok raw := FastFrontend.verifyAndLiftPacked .v3 {} mixed
    | throw <| IO.userError "verification failed for the XMM copy"
  let r := OptPreset.quick.pass.run raw
  let bs := X64Stream.build r (FastFrontend.buildBlockBoundsCfg r)
  let edges := X64Emit.streamEdges r bs.headers bs.block
  let hints := X64Xmm.plan r bs.headers.size bs.block edges
  let copy := (X64Xmm.hint hints 4).first
  unless !edges[0]!.reuseNext && copy.xmm != 0 && copy.delta == 160 &&
      copy.xmm == (X64Xmm.hint hints 0).save0 do
    throw <| IO.userError "missing checked copy on the ordinary fallthrough"

private def checkShapes : IO Unit := do
  checkQuickEdges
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
  let .macroOp .boolCset64 3 .. := q.getSlot 3
    | throw <| IO.userError s!"missed diamond {repr (q.getSlot 3)}"
  let .coldMidBlock 5 _ := plan.callxTable[5]!
    | throw <| IO.userError "callx must replay the raw arm"
  unless plan.blocks.any (·.startPc == 3) && !(plan.blocks.any (·.startPc == 5)) do
    throw <| IO.userError "incorrect direct boundaries"
  let tail : Array UInt8 := #[0xbf,0x20,0,0,0,0,0,0, 0xaf,0x40,0,0,0,0,0,0]
  checkDiamond .u128Add (#[0x0f,0x32,0,0,0,0,0,0, 0x3d,0x32,1,0,0,0,0,0,
    0x07,4,0,0,1,0,0,0, 0x0f,0x64,0,0,0,0,0,0] ++ tail)
  checkDiamond .u128Sub (#[0x3d,0x32,1,0,0,0,0,0, 0x07,4,0,0,255,255,255,255,
    0x1f,0x32,0,0,0,0,0,0, 0x1f,0x64,0,0,0,0,0,0] ++ tail)
  checkDiamond .satSub64 #[0x3d,0x32,2,0,0,0,0,0, 0xb7,2,0,0,0,0,0,0,
    0x05,0,1,0,0,0,0,0, 0x1f,0x32,0,0,0,0,0,0, 0xbf,0x20,0,0,0,0,0,0]
  for (k,op) in ([(.uMin64,0xad),(.uMax64,0x2d),(.csel64,0x1d)] : List (MacroKind × UInt8)) do
    checkDiamond k #[0xbf,0x20,0,0,0,0,0,0, op,0x32,1,0,0,0,0,0, 0xbf,0x30,0,0,0,0,0,0]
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
  IO.println "Guard sizes, seven callx diamonds, direct forwarding, cold landing and two fallthroughs passed"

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
  let mut macros := Array.replicate 7 0
  let mut pc := 0
  for _ in [:q.numSlots] do
    if pc ≥ q.numSlots then break
    let op := q.getSlot pc
    if let .macroOp k .. := op then
      let kinds : Array MacroKind := #[.u128Add,.u128Sub,.satSub64,.uMin64,.uMax64,.boolCset64,.csel64]
      let i := kinds.idxOf k
      if i < 7 then macros := macros.modify i (· + 1)
    pc := pc + op.slotStride
  for i in [:pl.blocks.size] do
    let blk := pl.blocks[i]!
    if !q.isLeader blk.startPc.toNat then direct := direct + 1
    for sl in blk.slices do
      if sl.kind != .plain then sites := sites + 1
    if edges[i]!.reuseNext then
      skips := skips + (match edges[i]!.kind with | .guarded2 .. => 2 | _ => 1)
  IO.println s!"{file}  {sites}  {skips}  {direct}  {macros}"

def main (args : List String) : IO Unit := do
  checkShapes
  if !args.isEmpty then
    IO.println "ELF  first probes  bypassable probes  direct-only blocks  add/sub/sat/min/max/bool/select"
    for file in args do counts file
