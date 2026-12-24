-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep

/-! A kind of a program that compares bytes which are not the same, against the program on the reference machine. The runs it learns from differ first at a fixed
    byte, so the kind takes the difference of those two bytes itself and makes no call. It must then give what `sol_memcmp_` gives, whichever byte is greater, and
    say nothing where the bytes before are not the same or where these two are:
    tests/run_lean.sh tests/KindUnequal.lean -/

open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Decompile.Kind Trjitt.Sbpf.Encode

/-- `r6`: the input. 32 bytes at 0 against 32 at 32, then 16 at 64 against 16 at 80; what the comparisons say goes to `r10 - 200` and `r10 - 196`, and both are
returned. -/
def prog : List Insn :=
  [.alu64Reg .mov 6 1,
   .alu64Reg .mov 1 6, .alu64Reg .mov 2 6, .alu64Imm .add 2 32, .alu64Imm .mov 3 32, .alu64Reg .mov 4 10, .alu64Imm .add 4 (-200), .callSyscall SYS_SOL_MEMCMP,
   .alu64Reg .mov 1 6, .alu64Imm .add 1 64, .alu64Reg .mov 2 6, .alu64Imm .add 2 80, .alu64Imm .mov 3 16, .alu64Reg .mov 4 10, .alu64Imm .add 4 (-196), .callSyscall SYS_SOL_MEMCMP,
   .ldx .b4 0 10 (-200), .alu64Imm .lsh 0 32, .ldx .b4 7 10 (-196), .alu64Reg .or 0 7, .exit]

def main : IO UInt32 := do
  let text := prog.foldl (pushInsn .v0) .empty
  match verifyProgramWithConfig .v0 text 0 (.forVersion .v0) with
  | .error e => IO.println s!"verifier: {repr e}"; return 1
  | .ok P =>
    let L : Lims := { stack := 262144, heap := 32768, solid := true }
    let sys := solanaBuiltinSyscallHandler { vm := P.cfg }
    let next (g : UInt64) : UInt64 := g * 6364136223846793005 + 1442695040888963407
    -- 96 bytes and 8 more: the second half of each comparison like the first, but for the byte `a` of the first and `b` of the second, which is `d` more;
    -- `e`: a byte that is one more as well, or 99 for none
    let input (g : UInt64) (a b : Nat) (d : UInt8) (e : Nat) : ByteArray := Id.run do
      let mut g := g; let mut x := ByteArray.empty
      for _ in [0:104] do g := next g; x := x.push (g >>> 56).toUInt8
      for i in [0:32] do x := x.set! (32 + i) (x.get! i + (if i = a then d else 0) + (if i = e then 1 else 0))
      for i in [0:16] do x := x.set! (80 + i) (x.get! (64 + i) + (if i = b then d else 0))
      return x
    let state (x : ByteArray) : VmState := ({ input := x, r2 := 0x400000008, units := 100000 } : Launch).state P L .empty 0
    let mut s := Seen.new P
    -- they differ at byte 5 of the first and at byte 0 of the second
    for g in [(1 : UInt64), 2, 3] do s := (trace P sys 100000 (state (input g 5 0 (g.toUInt8 * 71 + 1) 99)) s).1
    match synthesize P L builtinSpec s with
    | .error e => IO.println s!"no code: {e}"; return 1
    | .ok c =>
      let calls := (List.range c.code.numSlots).filter fun i => match c.code.insns[i]! with | some (.callSyscall _) => true | _ => false
      let mut hit := 0; let mut wrong := 0; let mut miss := 0; let mut both := 0; let mut g : UInt64 := 12345
      for i in List.range 800 do
        g := next g
        -- as learned, with every difference there is (four in eight); the same bytes; a byte before is not the same; another byte differs first; a later one too
        let d : UInt8 := (g >>> 40).toUInt8
        let x := match i % 8 with
          | 0 | 1 | 2 | 3 => input g 5 0 d 99
          | 4 => input g 5 0 0 99
          | 5 => input g 5 0 (d ||| 1) (i / 8 % 5)
          | 6 => input g (i / 8 % 32) (i / 8 % 16) (d ||| 1) 99
          | _ => input g 5 0 (d ||| 1) (6 + i / 8 % 26)
        let st := state x
        let q : VmState := { st with regs := #[0, 0x400000000, 0x400000008, st.cu.toUInt64, 0, 0, 0, 0, 0, 0, c.lay.fp], pc := c.code.entryPc, cu := 1000000000 }
        match runFuel c.code (metered (veiled sys builtinSpec c.lay) c.lay.units) 1000000 q with
        | .halt .ok z =>
          if z.getReg 0 != 1 || ((z.mem.load .b8 c.lay.units).getD 0) ≥ 0x8000000000000000 then miss := miss + 1 else
          match runFuel P sys 100000 st with
          | .halt .ok y =>
            if z.mem.input.data == y.mem.input.data && z.mem.load .b8 c.lay.ret == some (y.getReg 0) && z.mem.load .b8 c.lay.units == some y.cu.toUInt64 then
              hit := hit + 1
              -- a hit where the first byte is the smaller one and where it is the greater
              if y.getReg 0 >>> 63 == 1 then both := both ||| 1 else both := both ||| 2
            else wrong := wrong + 1
          | _ => wrong := wrong + 1
        | _ => miss := miss + 1
      IO.println s!"{c.nodes} nodes, {c.code.numSlots} slots, {calls.length} system calls; hits {hit}, misses {miss}, wrong {wrong}, both signs {both == 3}; {c.why}"
      return if wrong = 0 && hit ≥ 350 && both == 3 && calls.isEmpty then 0 else 1
