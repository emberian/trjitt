import Trjitt

open Trjitt.Isa
open Trjitt.NativeExec

/-- Smoke-test native W^X + I-cache execution of Lean-encoded machine code manipulating
`TrjittNativeCtx.regs[0]` (`[ctx + 0]`) directly on the host CPU! -/
def main : IO Unit := do
  let arch ← hostArch
  IO.println s!"trjitt v0.1.0 — trustless jit for toly (host: {repr arch})"
  match arch with
  | .arm64 =>
    -- Emit AArch64:
    --   ldr x9, [x0, #0]       (load regs[0])
    --   add x9, x9, #42        (add 42)
    --   str x9, [x0, #0]       (store regs[0])
    --   ret
    let prog : List Arm64.Arm64Insn := [
      .ldrUoff .b8 Arm64.x9 Arm64.x0 0#12,
      .addImm64 Arm64.x9 Arm64.x9 42#12 false,
      .strUoff .b8 Arm64.x9 Arm64.x0 0#12,
      .ret
    ]
    let bytes := ByteArray.mk (Arm64.encodeArm64Insns prog).toArray
    let initRegs := #[1337] ++ Array.replicate 10 0
    let res ← execNative bytes 0 initRegs 1000
    IO.println s!"  arm64 W^X native smoke check: r0={res.regs[0]!} (expected 1379), code={bytes.size}B, elapsed={res.elapsedNs}ns"
    if res.regs[0]! != 1379 then
      throw <| IO.userError s!"native arm64 smoke check mismatch: got {res.regs[0]!}"
  | .x86_64 =>
    -- Emit x86-64: `mov rax, [rdi + 0]; add rax, 42; mov [rdi + 0], rax; ret`
    let prog : List X64.Insn := [
      .load64 .rax .rdi 0,
      .addImm64 .rax 42,
      .store64 .rdi .rax 0,
      .ret
    ]
    let bytes := ByteArray.mk (prog.foldl (fun acc i => acc ++ X64.encodeInsn i) []).toArray
    let initRegs := #[1337] ++ Array.replicate 10 0
    let res ← execNative bytes 0 initRegs 1000
    IO.println s!"  x86-64 W^X native smoke check: r0={res.regs[0]!} (expected 1379), code={bytes.size}B, elapsed={res.elapsedNs}ns"
    if res.regs[0]! != 1379 then
      throw <| IO.userError s!"native x86-64 smoke check mismatch: got {res.regs[0]!}"
  | .unknown =>
    IO.println "  host architecture unsupported for native execution smoke check"

#print axioms Trjitt.Machine.PagePerm.not_write_and_exec
#print axioms Trjitt.Machine.CostedIsa.writeThenExecWithoutFlush_traps
#print axioms Trjitt.Pass.ParallelMoves.execMoves_spec
