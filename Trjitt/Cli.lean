import Trjitt

open Trjitt.NativeExec

-- Compile-time 3-axiom allowlist verification across authoritative ISAs & Trjitt proofs:
#trjitt_verify_axioms decode_raw_inst
#trjitt_verify_axioms exec_inst
#trjitt_verify_axioms stepi
#trjitt_verify_axioms ZellicX86.fetchByte
#trjitt_verify_axioms ZellicX86.step
#trjitt_verify_axioms Trjitt.Machine.PagePerm.not_write_and_exec
#trjitt_verify_axioms Trjitt.Machine.CostedIsa.writeThenExecWithoutFlush_traps
#trjitt_verify_axioms Trjitt.Pass.ParallelMoves.execMoves_spec
#trjitt_verify_axioms Trjitt.Pass.Ir.liftSbpf_exact
#trjitt_verify_axioms Trjitt.Pass.WindowedRce.windowedRce_sound
#trjitt_verify_axioms Trjitt.Pass.DynamicFrame.dynamicFrame_sound
#trjitt_verify_axioms Trjitt.Pass.Peephole.peephole_sound
#trjitt_verify_axioms Trjitt.Pass.Pipeline.optimizeSbpf_sound

/-- Assemble little-endian 32-bit words into a `ByteArray`. -/
private def wordsToBytes (ws : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (ws.size * 4)
  for w in ws do
    out := out.push (w &&& 0xFF).toUInt8
    out := out.push ((w >>> 8) &&& 0xFF).toUInt8
    out := out.push ((w >>> 16) &&& 0xFF).toUInt8
    out := out.push ((w >>> 24) &&& 0xFF).toUInt8
  return out

def main : IO Unit := do
  let arch ← hostArch
  IO.println s!"trjitt v0.2.0 — authoritative LNSym ARMv8-A + ZellicX86 Linux/x86-64 cutover (host: {repr arch})"

  -- 1. Decode 4 raw ARMv8-A words through `leanprover/LNSym` (`decode_raw_inst`):
  --    0xf9400009 = ldr x9, [x0, #0]
  --    0x9100a929 = add x9, x9, #42
  --    0xf9000009 = str x9, [x0, #0]
  --    0xd65f03c0 = ret
  let armWords : Array UInt32 := #[0xf9400009, 0x9100a929, 0xf9000009, 0xd65f03c0]
  for w in armWords do
    match decode_raw_inst (BitVec.ofNat 32 w.toNat) with
    | none => throw <| IO.userError s!"LNSym decode_raw_inst rejected 0x{String.ofList (Nat.toDigits 16 w.toNat)}"
    | some _ => pure ()
  IO.println "  [LNSym ARMv8-A] decoded all 4 raw AArch64 words via `decode_raw_inst`"

  -- 2. Decode raw x86-64 bytes (`mov rax, [rdi]; add rax, 42; mov [rdi], rax; ret`) via `ZellicX86.Decode.decode`:
  let x64Bytes : Array UInt8 := #[0x48, 0x8b, 0x07, 0x48, 0x83, 0xc0, 0x2a, 0x48, 0x89, 0x07, 0xc3]
  let baseFeat : ZellicX86.Features := {
    ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
    avx := false, avx512f := false, apx := false, pku := false, nx := true,
    la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
    avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
    fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
  }
  match ZellicX86.Decode.decode baseFeat (fun i => (x64Bytes[i]?).map fun b => BitVec.ofNat 8 b.toNat) with
  | .ok inst =>
    IO.println s!"  [ZellicX86 SDM] decoded x86-64 entry instruction ({inst.len} bytes)"
  | _ =>
    throw <| IO.userError "ZellicX86.Decode.decode rejected valid x86-64 entry bytes"

  -- 3. Execute the exact raw machine bytes natively under strict W^X + icache flush:
  match arch with
  | .arm64 =>
    let bytes := wordsToBytes armWords
    let res ← execNative bytes 0 (#[1337] ++ Array.replicate 10 0) 1000
    IO.println s!"  [Native Apple Silicon MAP_JIT] r0={res.regs[0]!} (expected 1379), elapsed={res.elapsedNs}ns"
    if res.regs[0]! != 1379 then
      throw <| IO.userError s!"native arm64 mismatch: {res.regs[0]!}"
  | .x86_64 =>
    let bytes := ByteArray.mk x64Bytes
    let res ← execNative bytes 0 (#[1337] ++ Array.replicate 10 0) 1000
    IO.println s!"  [Native Linux x86-64 W^X] r0={res.regs[0]!} (expected 1379), elapsed={res.elapsedNs}ns"
    if res.regs[0]! != 1379 then
      throw <| IO.userError s!"native x86-64 mismatch: {res.regs[0]!}"
  | .unknown =>
    pure ()
