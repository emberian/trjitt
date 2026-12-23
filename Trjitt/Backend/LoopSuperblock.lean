import Trjitt.CAbiExports

/-! Run with lake env lean --run tests/LoopSuperblock.lean.
    Inspect the same optimized plans and pass-one bytes used by the native
    tests, so an always-scalar emitter cannot satisfy the boundary tests. -/

open Trjitt.Ir Trjitt.Sbpf Trjitt.Backend

private def checkLoop (text : ByteArray) (expected : Option (Bool × Bool)) : IO Unit := do
  let .ok p := FastFrontend.verifyAndLiftPacked .v3 {} text
    | throw <| IO.userError "loop input rejected"
  for preset in [Trjitt.Ir.OptPreset.quick, .full] do
    let ir := preset.pass.run p
    let plan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
    let blk := plan.blocks[0]!
    let kind := WindowEdges.firstKind blk
    let loop := LoopSuperblock.select? ir blk kind plan.blocks[1]?
    unless loop.map (fun l => (l.unroll, l.second.isSome)) == expected do
      throw <| IO.userError s!"unexpected loop shape {repr blk}"
    let some (true, _) := expected | continue
    let ((cb, offset), _) := X64Emit.compileX64Layout ir plan
    let start := offset[blk.startPc.toNat]!.toNat
    let stop := offset[blk.endPc.toNat]!.toNat
    let needle := X64CodeBuf.emitAlu64ri32 {} .cmp X64IsaLemmas.x64Cu
      (Int32.ofUInt32 (LoopSuperblock.threshold blk.blockMaxCu))
    let mut found := false
    for i in [start:stop] do
      if cb.bytes.extract i (i+needle.bytes.size) == needle.bytes then
        unless (i > start) == LoopSuperblock.guarded kind do
          throw <| IO.userError "canonical entry bypasses the probe"
        found := true
    unless found do throw <| IO.userError "missing four-trip comparison"

private def shapes : IO Unit := do
  checkLoop (ByteArray.mk #[
    0x07,0,0,0,1,0,0,0, 0xad,0x20,254,255,0,0,0,0, 0x95,0,0,0,0,0,0,0])
    (some (true,false))
  -- A loop behind a window check, and one of two blocks, keep the code of their blocks.
  checkLoop (ByteArray.mk #[
    0x79,0x10,0,0,0,0,0,0, 0x07,0,0,0,1,0,0,0, 0x7b,1,0,0,0,0,0,0,
    0x07,2,0,0,255,255,255,255, 0x55,2,251,255,0,0,0,0, 0x95,0,0,0,0,0,0,0])
    none
  checkLoop (ByteArray.mk #[
    0x79,0x10,0,0,0,0,0,0, 0x15,2,2,0,3,0,0,0, 0x07,2,0,0,255,255,255,255,
    0x55,2,252,255,0,0,0,0, 0x95,0,0,0,0,0,0,0]) none
  checkLoop (ByteArray.mk #[
    0x79,0x10,0,0,0,0,0,0, 0x07,1,0,0,8,0,0,0, 0x07,2,0,0,255,255,255,255,
    0x55,2,252,255,0,0,0,0, 0x95,0,0,0,0,0,0,0]) none
  IO.println "Loop shapes and CU comparisons passed for both presets"

private def measureElf (path : String) : IO Unit := do
  let .ok rel := Trjitt.ElfReloc.loadRelocatedElf (← IO.FS.readBinFile path)
    | throw <| IO.userError s!"invalid ELF {path}"
  let some ver := Version.ofFlags rel.eFlags | throw <| IO.userError "unsupported version"
  let .ok p := FastFrontend.verifyAndLiftPacked ver { textVaddr := rel.textVaddr } rel.text rel.entryPc
    | throw <| IO.userError s!"verification failed for {path}"
  for preset in [Trjitt.Ir.OptPreset.quick, .full] do
    let ir := preset.pass.run p
    let plan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
    let edges := WindowEdges.plan ir plan.blocks
    let mut groups := 0
    let mut checked := 0
    let mut multi := 0
    let mut probes := 0
    for i in [:plan.blocks.size] do
      let b := plan.blocks[i]!
      for sl in b.slices do
        probes := probes + (match sl.kind with | .plain => 0 | .guarded1 _ => 1 | _ => 2)
      if edges[i]!.reuseNext || (i > 0 && edges[i-1]!.reuseNext) then continue
      let some l := LoopSuperblock.select? ir b edges[i]!.kind plan.blocks[i+1]? | continue
      if l.unroll then groups := groups + 1
      if LoopSuperblock.guarded edges[i]!.kind then checked := checked + 1
      if l.second.isSome then multi := multi + 1
    let ((cb, offs), hot) := X64Emit.compileX64Layout ir plan
    let tid := (X64Emit.mkFixedTargets ir.numSlots).pcTable
    let (total, hotBytes) := match preset with
      | .quick => (cb.bytes.size, hot)
      | .full =>
        let (code, bounds) := FastFinalize.finalizeX64CodeBufFast { cb with pcOffs := #[hot] } offs tid
        (code.size, bounds[0]!)
    let tag := match preset with | .quick => "quick" | .full => "full"
    IO.println s!"{path},{tag},{probes},{groups},{checked},{multi},{hotBytes},{total}"

def main (paths : List String) : IO Unit := do
  shapes
  if !paths.isEmpty then
    IO.println "elf,preset,guards,batches,checked,two_block,hot_bytes,total_bytes"
    for path in paths do measureElf path
