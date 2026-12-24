-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep

/-! A kind of a program that copies, fills and compares short ranges by system calls, against the program on the reference machine. The kind makes none of these calls:
    tests/run_lean.sh tests/KindBytes.lean -/

open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Decompile.Kind Trjitt.Sbpf.Encode

/-- `r1 .. r3` from a base register and an offset each, and the call. -/
def bytesCall (h : UInt32) (a : Reg × Int32) (b : Reg × Int32) (n : Int32) : List Insn :=
  [.alu64Reg .mov 1 a.1, .alu64Imm .add 1 a.2, .alu64Reg .mov 2 b.1, .alu64Imm .add 2 b.2, .alu64Imm .mov 3 n, .callSyscall h]

/-- `r6`: the input: eight words. What the comparison says is at `r10 - 200`. -/
def prog : List Insn :=
  [.alu64Reg .mov 6 1] ++
  bytesCall SYS_SOL_MEMCPY (10, -64) (6, 0) 32 ++        -- a key
  bytesCall SYS_SOL_MEMCPY (10, -120) (6, 3) 37 ++       -- a length and places that fit no word
  bytesCall SYS_SOL_MEMMOVE (10, -116) (10, -120) 24 ++  -- onto itself
  [.alu64Reg .mov 1 10, .alu64Imm .add 1 (-150), .alu64Imm .mov 2 0x1ab, .alu64Imm .mov 3 13, .callSyscall SYS_SOL_MEMSET] ++
  [.alu64Reg .mov 4 10, .alu64Imm .add 4 (-200)] ++
  bytesCall SYS_SOL_MEMCMP (10, -64) (6, 32) 32 ++
  [.ldx .b4 7 10 (-200), .ldx .b8 0 10 (-116), .ldx .b4 8 10 (-141), .alu64Reg .add 0 8, .jcc64Imm .eq 7 1 0, .alu64Imm .add 0 1000,
   .ldx .b8 8 10 (-93), .alu64Reg .xor 0 8] ++
  bytesCall SYS_SOL_MEMCPY (6, 64) (10, -117) 29 ++      -- out into the account
  [.ldx .b8 0 6 70, .exit]

def main : IO UInt32 := do
  let text := prog.foldl (pushInsn .v0) .empty
  match verifyProgramWithConfig .v0 text 0 (.forVersion .v0) with
  | .error e => IO.println s!"verifier: {repr e}"; return 1
  | .ok P =>
    let L : Lims := { stack := 262144, heap := 32768, solid := true }
    let sys := solanaBuiltinSyscallHandler { vm := P.cfg }
    let next (g : UInt64) : UInt64 := g * 6364136223846793005 + 1442695040888963407
    -- 64 bytes, the second half like the first where `same` is, and 40 more
    let input (g : UInt64) (same : Nat) : ByteArray := Id.run do
      let mut g := g; let mut b := ByteArray.empty
      for _ in [0:104] do g := next g; b := b.push (g >>> 56).toUInt8
      for i in [0:32] do if same = 0 || i + 1 != same then b := b.set! (32 + i) (b.get! i) else b := b.set! (32 + i) (b.get! i + 1)
      return b
    let state (g : UInt64) (same : Nat) (units : UInt64) : VmState := ({ input := input g same, r2 := 0x400000008, units } : Launch).state P L .empty 0
    let mut s := Seen.new P
    for g in [(1 : UInt64), 2, 3] do s := (trace P sys 100000 (state g 0 100000) s).1
    match synthesize P L builtinSpec s with
    | .error e => IO.println s!"no code: {e}"; return 1
    | .ok c =>
      let calls := (List.range c.code.numSlots).filter fun i => match c.code.insns[i]! with | some (.callSyscall _) => true | _ => false
      let mut hit := 0; let mut wrong := 0; let mut miss := 0; let mut g : UInt64 := 12345
      for i in List.range 600 do
        g := next g
        -- every third run has one byte that is not the same, every fifth too few units
        let st := state g (if i % 3 = 0 then i / 3 % 32 + 1 else 0) (if i % 5 = 0 then (g >>> 56) else 100000)
        let q : VmState := { st with regs := #[0, 0x400000000, 0x400000008, st.cu.toUInt64, 0, 0, 0, 0, 0, 0, c.lay.fp], pc := c.code.entryPc, cu := 1000000000 }
        match runFuel c.code (metered (veiled sys builtinSpec c.lay) c.lay.units) 1000000 q with
        | .halt .ok z =>
          -- units below zero are for the host to see
          if z.getReg 0 != 1 || ((z.mem.load .b8 c.lay.units).getD 0) ≥ 0x8000000000000000 then miss := miss + 1 else
          match runFuel P sys 100000 st with
          | .halt .ok y => if z.mem.input.data == y.mem.input.data && z.mem.load .b8 c.lay.ret == some (y.getReg 0) && z.mem.load .b8 c.lay.units == some y.cu.toUInt64 then hit := hit + 1 else wrong := wrong + 1
          | _ => wrong := wrong + 1
        | _ => miss := miss + 1
      IO.println s!"{c.nodes} nodes, {c.code.numSlots} slots, {calls.length} system calls; hits {hit}, misses {miss}, wrong {wrong}; {c.why}"
      return if wrong = 0 && hit ≥ 300 && calls.isEmpty then 0 else 1
