import Trjitt.Backend.X64Emit
import Trjitt.Backend.X64Machine

/-! Run with tests/run_lean.sh tests/X64Xmm.lean [movq.bin].
    The optional output is xmm-major, then GPR, then both directions. -/

open Trjitt.Backend Trjitt.Ir Trjitt.Sbpf Trjitt.Emit.X64Encoder

private def encodings : IO ByteArray := do
  let mut all := ByteArray.empty
  for i in [:16] do
    for j in [:16] do
      let r : X64Reg := ⟨j % 16, by omega⟩
      for toXmm in [true, false] do
        let b := if toXmm then X64CodeBuf.emitMovqXmmFromGpr {} i.toUInt8 r
                 else X64CodeBuf.emitMovqGprFromXmm {} r i.toUInt8
        let .ok inst := ZellicX86.Decode.decode X64Machine.zellicBaseProfile.feat
          (fun k => b.bytes[k]?.map (·.toBitVec))
          | throw <| IO.userError "undecodable MOVQ"
        let ops := if toXmm then inst.ops else inst.ops.reverse
        let (.sse .movq, 5, [.xmm x, .reg g]) := (inst.mn, inst.len, ops)
          | throw <| IO.userError s!"unexpected decode {repr inst}"
        unless x == i && g.num == j && g.width == 64 && b.bytes.size == 5 do
          throw <| IO.userError s!"wrong operands {repr inst}"
        all := all ++ b.bytes
  return all

private def guardFor (r : Reg) (off : Int32 := 0) (span : UInt32 := 8) : WindowGuardPlan :=
  ⟨0, false, r, off, span, false, 0⟩

private def load (r : Reg) : IrOpView := .fastWinLoad 0 .b8 0 r 0 0

private def program (ops : Array IrOpView) (split : Nat) : PackedIrProg × Array MachBlock := Id.run do
  let n := ops.size
  let mut ir : PackedIrProg := {
    version := .v3, entryPc := 0, numSlots := n,
    slots := zeroByteArray (16*n), leaders := .empty n, rawText := ByteArray.empty }
  let mut blocks : Array MachBlock := #[]
  let mut slices : Array MachSlice := #[]
  let mut start := 0
  for i in [:n] do
    let op := ops[i]!
    ir := ir.setSlot i op
    let kind : SliceKind := match op with
      | .fastWinLoad _ _ _ r .. => .guarded1 (guardFor r)
      | _ => .plain
    slices := slices.push ⟨i.toUInt32, (i+1).toUInt32, (i-start).toUInt32, 1, kind⟩
    if i+1 == n || i+1 == split then
      blocks := blocks.push ⟨blocks.size.toUInt32, start.toUInt32, (i+1).toUInt32,
        slices.size.toUInt32, 0, 0, slices⟩
      start := i+1
      slices := #[]
  return (ir, blocks)

private def hints (ops : Array IrOpView) (split : Nat := 0) : X64Xmm.Plan :=
  let (ir, blocks) := program ops split
  X64Xmm.plan ir blocks.size (fun i => blocks[i]!) (WindowEdges.plan ir blocks)

private def checkHot (ops : Array IrOpView) (moves : Array ByteArray) : IO Unit := do
  let (ir, blocks) := program ops 0
  let plan : MachPlan := { (default : MachPlan) with
    version := ir.version,
    blocks, numSlots := ops.size.toUInt32, cfg := ir.cfg }
  let ((cb, targets), stop) := X64Emit.compileX64Layout ir plan
  for move in moves do
    let mut found := false
    for i in [targets[0]!.toNat:stop.toNat] do
      if (List.range move.size).all (fun j => cb.bytes[i+j]? == move[j]?) then found := true
    unless found do throw <| IO.userError s!"missing MOVQ {repr move.data}"

private def checkPlan : IO Unit := do
  let p := hints #[load 1, load 2, load 3, load 4, load 5, load 6,
                   load 1, load 2, load 3, load 4, load 5, load 6]
  for i in [:6] do
    unless p[i]!.save0 == i.toUInt8 + 7 && p[i+6]!.first.xmm == p[i]!.save0 do throw <| IO.userError "window reuse"
  checkHot #[load 1, load 2, load 1, .exit]
    #[(X64CodeBuf.emitMovqXmmFromGpr {} 7 rdx).bytes, (X64CodeBuf.emitMovqGprFromXmm {} rdx 7).bytes]
  let cross := hints #[load 1, load 2, .jcc64Imm .eq 2 2 0, load 1] 3
  unless cross[3]!.incoming != 0 && cross[3]!.first.xmm != 0 do
    throw <| IO.userError "unguarded public entry"
  let a := guardFor 1 (-16) 32
  unless X64Xmm.covers a (guardFor 1 8) && !X64Xmm.covers a (guardFor 1 9) &&
      !X64Xmm.covers a { a with writable := true } do throw <| IO.userError "range"
  for op in [IrOpView.alu64Imm .add 1 1, .callReg 2, .callSyscall 0, .stx .b8 1 2 0] do
    let miss := hints #[load 1, op, load 1]
    unless miss[0]!.save0 == 0 && miss[2]!.first.xmm == 0 do throw <| IO.userError "stale window"
    -- A whole plain block can be encoded by an empty slice array. Check
    -- that it invalidates the same cached bases as a materialized slice.
    let (ir, blocks) := program #[load 1, op, load 1] 0
    let slices := blocks[0]!.slices
    let bs : Array MachBlock := #[
      ⟨0, 0, 1, 1, 0, 0, #[slices[0]!]⟩, ⟨1, 1, 2, 1, 0, 0, #[]⟩,
      ⟨2, 2, 3, 1, 0, 0, #[{ slices[2]! with cuConsumedBefore := 0 }]⟩]
    let mid := X64Xmm.plan ir bs.size (fun i => bs[i]!) (WindowEdges.plan ir bs)
    unless mid[0]!.save0 == 0 && mid[2]!.first.xmm == 0 do
      throw <| IO.userError "stale window across implicit plain block"
  let st := IrOpView.fastFrameStoreReg .b8 1 (-16)
  let ld := IrOpView.fastFrameLoad .b8 2 (-16)
  for op in [IrOpView.fastFrameStoreImm .b4 (-9) 0, .fastFrameStoreReg .b2 3 (-17),
      .frameBump 8, .callReg 1, .stx .b8 3 2 0, .fastWinStoreReg 0 .b8 1 2 0 0] do
    let miss := hints #[st, op, ld]
    unless miss[0]!.frame == 0 && miss[2]!.frame == 0 do throw <| IO.userError "stale frame"
  let (frameIr, frameBlocks) := program #[st, .alu64Imm .add 1 1, ld, .exit] 0
  let implicit := #[{ frameBlocks[0]! with slices := #[] }]
  let f := X64Xmm.plan frameIr 1 (fun i => implicit[i]!) (WindowEdges.plan frameIr implicit)
  unless f[0]!.frame == 13 && f[2]!.frame == 13 do
    throw <| IO.userError "missing mirror inside implicit plain block"
  checkHot #[st, .alu64Imm .add 1 1, ld, .exit]
    #[(X64CodeBuf.emitMovqXmmFromGpr {} 13 rdi).bytes, (X64CodeBuf.emitMovqGprFromXmm {} rsi 13).bytes]
  let hit := hints #[st, .alu64Imm .add 1 1, .fastFrameStoreImm .b8 (-8) 0, load 2, ld]
  unless hit[0]!.frame == 13 && hit[4]!.frame == 13 && hit[3]!.repair.length == 1 do
    throw <| IO.userError "live frame"
  unless (hints #[st,ld] 1)[0]!.frame == 0 do throw <| IO.userError "frame escaped block"

open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps in
private def checkCompact : IO Unit := do
  let check (b : ByteArray) (expected : Array UInt8) : IO Unit := do
    unless b.data == expected do
      throw <| IO.userError s!"x64 expected {expected}, got {b.data}"
  check (emitMovzx8_64 {} rbx rbx).bytes #[0x0F, 0xB6, 0xDB]
  check (emitMovzx8_64 {} rax rsp).bytes #[0x48, 0x0F, 0xB6, 0xC4]
  check (emitMovzx8_64 {} r9 rdi).bytes #[0x4C, 0x0F, 0xB6, 0xCF]
  check (emitMovzx16_64 {} rsi rdi).bytes #[0x0F, 0xB7, 0xF7]
  check (emitMovzx16_64 {} rax r8).bytes #[0x49, 0x0F, 0xB7, 0xC0]
  check (emitMov8mr {} rbp 0 rbx).bytes #[0x88, 0x5D, 0]
  check (emitMov8mr {} rdx 0 rsi).bytes #[0x40, 0x88, 0x32]
  check (emitMov8mr {} r13 0 rax).bytes #[0x41, 0x88, 0x45, 0]
  check (emitMov8mr {} rsp (-128) rcx).bytes #[0x88, 0x4C, 0x24, 0x80]
  check (emitMov8mr {} rsp 128 r8).bytes #[0x44, 0x88, 0x84, 0x24, 0x80, 0, 0, 0]
  check (emitX64FastFrameStoreImm {} .b8 (-8) (-1)).bytes #[0x48, 0xC7, 0x45, 0xF8, 255, 255, 255, 255]
  check (emitX64FastWinStoreImm {} 0 .b8 0 2147483647).bytes #[0x48, 0xC7, 2, 255, 255, 255, 127]
  check (emitMov64mi {} r12 0 (-2147483648)).bytes #[0x49, 0xC7, 4, 0x24, 0, 0, 0, 128]
  check (emitX64FastWinStoreImm {} 0 .b8 0 0).bytes #[0x31, 0xC0, 0x48, 0x89, 2]
  check (emitX64FastWinStoreImm {} 0 .b4 0 1).bytes #[0xC7, 2, 1, 0, 0, 0]

def main (args : List String) : IO Unit := do
  checkCompact
  let bytes ← encodings
  if let some path := args.head? then IO.FS.writeBinFile path bytes
  checkPlan
  IO.println "512 MOVQ decodes and XMM plan checks passed"
