import Trjitt.Backend.X64Lazy

/-! Compare lazy verification with the full frontend at register, immediate,
    and branch boundaries for every opcode. Run with
    lake env lean --load-dynlib=.lake/build/lib/libleansvm_jit.so --run tests/LazyFrontend.lean -/

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend

private def compareScan (v : Version) (bytes : ByteArray) : IO Unit := do
  let cfg := AgaveConfig.forVersion v
  match FastFrontend.verifyAndLiftPacked v cfg bytes 0, X64Lazy.verify v cfg bytes 0 with
  | .ok a, .ok b =>
    if a.leaders.bytes == b.leaders.bytes && a.numSlots == b.numSlots &&
        b.rawText == bytes then return
  | .error e, .error f => if e == f then return
  | _, _ => pure ()
  throw <| IO.userError s!"lazy verifier mismatch {repr v} {bytes.data}"

def main : IO Unit := do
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
  IO.println s!"{count} lazy frontend comparisons passed"
