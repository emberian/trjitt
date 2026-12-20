import Trjitt.CAbiExports

/-! Cross-target differential tests. Comparing the unpatched buffer as well
as the executable catches stale unused labels and changed relaxation kinds.
Pass a list of ELF paths to the native test executable. -/
open Trjitt Trjitt.Backend Trjitt.Tactics.FrameSpec Trjitt.Sbpf Trjitt.Ir

private def compareLayout (name : String) (serial parallel : CodeBuf × Array UInt32) :
    IO Unit := do
  unless serial.1.bytes == parallel.1.bytes do throw <| IO.userError s!"{name} unpatched bytes"
  unless serial.1.pcOffs == parallel.1.pcOffs do throw <| IO.userError s!"{name} PC offsets"
  unless serial.1.fixupData.data == parallel.1.fixupData.data do
    throw <| IO.userError s!"{name} packed fixups"
  unless serial.2 == parallel.2 do throw <| IO.userError s!"{name} target bindings"

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw <| IO.userError "pass one or more ELF files"
  for path in paths do
    let .ok rel := ElfReloc.loadRelocatedElf (← IO.FS.readBinFile path)
      | throw <| IO.userError s!"{path} invalid ELF"
    let some ver := Version.ofFlags rel.eFlags | throw <| IO.userError "unsupported version"
    let .ok p := FastFrontend.verifyAndLiftPacked ver { textVaddr := rel.textVaddr } rel.text rel.entryPc
      | throw <| IO.userError s!"{path} verification failed"
    for preset in [CAbiExports.OptPreset.quick, .full] do
      let ir := preset.pass.run p
      let cfg := FastFrontend.buildBlockBoundsCfg ir
      let plan := buildMachPlan ir cfg
      let x := X64Emit.compileX64Layout ir plan
      let a := Arm64Emit.compileArm64Body ir plan
      for workers in [3,8] do
        let label := s!"{path} {repr preset} {workers} workers"
        let y := X64Emit.compileX64LayoutWithWorkers workers ir plan
        let fused := X64Emit.compileX64FusedWithWorkers workers ir cfg
        unless y.2 == fused.2 do throw <| IO.userError s!"{label} fused hot boundary"
        compareLayout s!"{label} x64 fused" y.1 fused.1
        unless x.2 == y.2 do throw <| IO.userError s!"{label} x64 hot boundary"
        compareLayout s!"{label} x64" x.1 y.1
        compareLayout s!"{label} arm64" a (Arm64Emit.compileArm64BodyWithWorkers workers ir plan)
      for arch in [1,2] do
        let code := CAbiExports.compilePackedForArchWithPreset preset arch ir plan
        unless !code.isEmpty && code == CAbiExports.compileParallel 8 preset arch ir plan do
          throw <| IO.userError s!"{path} target {arch} fixed-up bytes"
      IO.println s!"{path} {repr preset} {plan.blocks.size} blocks, both layouts and images identical"
