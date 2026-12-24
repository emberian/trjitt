-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep

/-! A kind of a version 3 program with 32-bit branches, against the program on the reference machine:
    tests/run_lean.sh tests/KindBranch32.lean -/

open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Decompile.Kind Trjitt.Sbpf.Encode

/-- 32-bit branches of all forms: sums over words of the input, whose upper halves are to be ignored. -/
def prog : List Insn := [
  .ldx .b8 2 1 8,            -- 0: a word with rubbish above
  .ldx .b8 3 1 16,           -- 1
  .alu64Imm .mov 0 0,        -- 2
  .alu64Imm .mov 4 0,        -- 3
  -- loop: 4
  .jcc32Reg .ge 4 2 6,       -- 4: until r4 >= r2 (32 bits) -> 11
  .alu64Reg .add 0 3,        -- 5
  .jcc32Imm .set 3 1 1,      -- 6: an odd word -> 8
  .alu64Imm .add 0 7,        -- 7
  .alu64Imm .add 3 5,        -- 8
  .alu64Imm .add 4 1,        -- 9
  .ja (-7),                  -- 10 -> 4
  .jcc32Imm .slt 3 2 0,      -- 11: negative in 32 bits -> 14
  .jcc32Reg .ne 3 2 1,       -- 12 -> 14
  .alu64Imm .add 0 1000,     -- 13
  .stx .b8 1 0 24,           -- 14
  .jcc32Imm .sgt 0 1 100,    -- 15 -> 17
  .alu64Imm .add 0 1,        -- 16
  .alu64Imm .mov 0 0,        -- 17
  .exit]

def main : IO UInt32 := do
  let text := prog.foldl (pushInsn .v3) .empty
  match verifyProgramWithConfig .v3 text 0 (.forVersion .v3) with
  | .error e => IO.println s!"verifier: {repr e}"; return 1
  | .ok P =>
    let L : Lims := { stack := 262144, heap := 32768 }
    let word (v : UInt64) : ByteArray := pushW .empty v
    let input (a b : UInt64) : ByteArray := word 0 ++ word a ++ word b ++ word 0 ++ word 0
    let state (a b : UInt64) : VmState := ({ input := input a b, r2 := 0x400000008, units := 100000 } : Launch).state P L .empty 0
    let sys : SyscallHandler := fun _ s => .halt .syscallAbort s
    let mut s := Seen.new P
    let hi : UInt64 := 0xdeadbeef00000000
    for (a, b) in [((3 : UInt64), (4 : UInt64)), (hi + 6, hi + 5), (2, 0xfffffff0), (hi + 9, 1), (0, 50), (hi, 0), (5, 0xffffffffffffffe0), (4, hi + 0xffffffff)] do s := (trace P sys 100000 (state a b) s).1
    match synthesize P L builtinSpec s with
    | .error e => IO.println s!"no code: {e}"; return 1
    | .ok c =>
      let jumps := (List.range c.code.numSlots).filter fun i => match c.code.insns[i]! with | some (.jcc32Imm ..) | some (.jcc32Reg ..) => true | _ => false
      let mut hit := 0; let mut wrong := 0; let mut miss := 0; let mut g : UInt64 := 12345
      for i in List.range 2000 do
        g := g * 6364136223846793005 + 1442695040888963407
        let a := (g >>> 60) + (if i % 2 = 0 then g &&& 0xffffffff00000000 else 0)
        g := g * 6364136223846793005 + 1442695040888963407
        let b := if i % 3 = 0 then (g >>> 58) + (g <<< 32) else g >>> (g >>> 59)
        let st := state a b
        let q : VmState := { st with regs := #[0, 0x400000000, 0x400000008, st.cu.toUInt64, 0, 0, 0, 0, 0, 0, c.lay.fp], pc := c.code.entryPc, cu := 1000000000 }
        match runFuel c.code (metered (veiled sys builtinSpec c.lay) c.lay.units) 1000000 q, runFuel P sys 100000 st with
        | .halt .ok z, .halt .ok y =>
          if z.getReg 0 != 1 then miss := miss + 1
          else if z.mem.input.data == y.mem.input.data && z.mem.load .b8 c.lay.ret == some (y.getReg 0) && z.mem.load .b8 c.lay.units == some y.cu.toUInt64 then hit := hit + 1 else wrong := wrong + 1
        | _, _ => miss := miss + 1
      IO.println s!"version {repr c.code.version}: {c.nodes} nodes, {c.code.numSlots} slots, {jumps.length} jumps of 32 bits; hits {hit}, misses {miss}, wrong {wrong}; {c.why}"
      return if wrong = 0 && hit > 0 && jumps.length > 0 then 0 else 1
