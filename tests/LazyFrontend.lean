import Trjitt.Backend.X64Lazy
import Trjitt.ElfReloc

/-! Compare lazy verification with the full frontend at register, immediate,
    and branch boundaries for every opcode. Run with
    lake env lean --load-dynlib=.lake/build/lib/libleansvm_jit.so --run tests/LazyFrontend.lean [corpus/mainnet/*.so] -/

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend

private def compareScan (v : Version) (bytes : ByteArray) (entry := 0) : IO Unit := do
  let cfg := AgaveConfig.forVersion v
  match FastFrontend.verifyAndLiftPacked v cfg bytes entry, X64Lazy.verify v cfg bytes entry with
  | .ok a, .ok b =>
    if (X64Lazy.scan? v bytes entry).isSome && b.slots.size == 0 && a.leaders.bytes == b.leaders.bytes && a.numSlots == b.numSlots &&
        b.rawText == bytes then return
  | .error e, .error f => if (X64Lazy.scan? v bytes entry).isNone && e == f then return
  | _, _ => pure ()
  throw <| IO.userError s!"lazy verifier mismatch {repr v} {bytes.data}"

def main (paths : List String) : IO Unit := do
  let mut count := 0
  for v in [Version.v0, .v1, .v2, .v3] do
    for op in [:256] do
      for reg in ([0, 9, 10, 11, 0xa9, 0xaa, 0xb0, 255] : List UInt8) do
        for imm in ([0, 1, 31, 32, 63, 64, 255] : List UInt8) do
          let text := ByteArray.mk #[op.toUInt8, reg, 0, 0, imm, 0, 0, 0,
            0x95, 0, 0, 0, 0, 0, 0, 0]
          compareScan v text
          compareScan v ((text.set! 2 0xfe).set! 3 255)
          compareScan v (((text.set! 8 0).set! 7 255).set! 4 imm)
          count := count + 3
    -- Distinguish CALLX operands across versions, signed calls, aligned
    -- negative bumps, and the endian width missing from the main grid.
    for reg in ([0x19, 0x9a, 0xa1, 0x11, 0x0a] : List UInt8) do
      for op in ([0x85, 0x8d, 0x07, 0xdc, 0xd4] : List UInt8) do
        for imm in ([9, 10, 16, 256, 0xffffffc0, 0xffffffff] : List UInt32) do
          compareScan v (ByteArray.mk #[op, reg, 0, 0, imm.toUInt8, (imm >>> 8).toUInt8,
            (imm >>> 16).toUInt8, (imm >>> 24).toUInt8, 0x95, 0, 0, 0, 0, 0, 0, 0])
  for path in paths do
    let .ok rel := Trjitt.ElfReloc.loadRelocatedElf (← IO.FS.readBinFile path)
      | throw <| IO.userError s!"relocation failed {path}"
    let some v := Version.ofFlags rel.eFlags | throw <| IO.userError s!"unknown version {path}"
    unless (X64Lazy.scan? v rel.text rel.entryPc).isSome do
      throw <| IO.userError s!"unexpected fallback {path}"
    compareScan v rel.text rel.entryPc
  IO.println s!"{paths.length} ELFs, zero fallbacks and zero packed slot bytes"
  IO.println s!"{count} lazy frontend comparisons passed"
