-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.X64PlannerCover
import Trjitt.Ir.OptPresetProofs

/-! ARM64 images of programs that compare two keys at once (`pubkeyEqBranch`), and what the interpreter makes of each program's text, for `tests/arm64_pubkey.c`:
`tests/run_lean.sh tests/Arm64Pubkey.lean out.bin`. -/

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit

def w64 (b : ByteArray) (x : UInt64) : ByteArray := (List.range 8).foldl (fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8) b
def insn (op dst src : Nat) (off imm : Int) : UInt64 :=
  op.toUInt64 ||| ((src * 16 + dst).toUInt64 <<< 8) ||| ((Int16.ofInt off).toUInt16.toUInt64 <<< 16) ||| ((Int32.ofInt imm).toUInt32.toUInt64 <<< 32)

/-- The program: `front` picks what stands in the block in front of the comparison, `swap` the operand order of each XOR, `oa` and `ob` are the offsets of the keys. -/
def text (ne : Bool) (front swap : Nat) (oa ob : Int) : ByteArray :=
  let ldx d s o := insn 0x79 d s o 0
  let head : List UInt64 := match front with
    | 0 => [insn 0xb7 0 0 0 5]
    | 1 => [insn 0xb7 0 0 0 5, insn 0xbf 7 8 0 0, insn 0xad 7 9 1 0, insn 0xbf 7 9 0 0]  -- `min`: the stepper has no word for it
    | _ => [insn 0xb7 0 0 0 5, insn 0x7b 10 8 (-8) 0, insn 0x79 6 10 (-8) 0]
  let round (k : Nat) : List UInt64 :=
    let a := if k == 0 then 3 else 5
    let x := if (swap >>> k) % 2 == 1 then (4, a) else (a, 4)
    [ldx a 1 (oa + 8 * k), ldx 4 2 (ob + 8 * k), insn 0xaf x.1 x.2 0 0] ++ if k == 0 then (if x.1 == 3 then [] else [insn 0xbf 3 4 0 0]) else [insn 0x4f 3 x.1 0 0]
  let l := head ++ round 0 ++ round 1 ++ round 2 ++ round 3 ++
    [insn (if ne then 0x55 else 0x15) 3 0 1 0, insn 0x07 0 0 0 9] ++
    [insn 0x0f 0 1 0 0, insn 0xaf 0 2 0 0, insn 0x0f 0 6 0 0, insn 0xaf 0 7 0 0, insn 0x0f 0 8 0 0, insn 0x95 0 0 0 0]
  l.foldl w64 .empty

def keyA : UInt64 := 0x400010000
def keyB : UInt64 := 0x400020000

/-- A key in one region, in two that touch, or with its rest missing: `n` words, then `more`. -/
def pieces (va : UInt64) (w : Nat → UInt64) (n : Nat) (more : Bool) : List (UInt64 × Nat × Nat) :=
  ((if n > 0 then [(va, 0, n)] else []) ++ if n < 4 && more then [(va + (8 * n).toUInt64, n, 4 - n)] else [])

def noSys : SyscallHandler := fun _ vm => .halt .syscallAbort vm

def main (args : List String) : IO Unit := do
  let [out] := args | throw (.userError "an output file")
  let h ← IO.FS.Handle.mk out .write
  let mut images := 0
  let mut runs := 0
  for ne in [false, true] do
    for front in [0, 1, 2] do
      for (swap, oa, ob) in [(0, (0 : Int), (0 : Int)), (14, 1016, -4096)] do
        let t := text ne front swap oa ob
        let cfg := AgaveConfig.forVersion .v0
        let .ok prog := verifyProgramWithConfig .v0 t 0 cfg | throw (.userError "the program does not verify")
        let ir0 := liftVerifiedProgramWithRaw prog t
        let ir := OptPreset.full.pass.run ir0
        let keys := (List.range ir.numSlots).filter fun q => (ir.getSlot q).isKey
        if keys.isEmpty then throw (.userError s!"no comparison was fused: {ne} {front} {swap}")
        let plan := X64PlannerCover.planOf ir
        let code := (compileArm64 ir plan).code
        images := images + 1
        let mut b := w64 (w64 .empty 1) code.size.toUInt64 ++ code
        for diff in [0, 1, 3, 4] do
          let wa k : UInt64 := 0x1111 * (k + 1).toUInt64
          let wb k : UInt64 := if k == diff then wa k ^^^ 0x8000000000000000 else wa k
          for (na, ma, nb, mb) in [(4, true, 4, true), (1, true, 4, true), (4, true, 3, true), (2, true, 2, true)] ++ (List.range 4).flatMap (fun n => [(n, false, 4, true), (4, true, n, false), (n, false, 2, true), (n, false, n, false)]) do
            let ra := pieces keyA wa na ma
            let rb := pieces keyB wb nb mb
            let data (w : Nat → UInt64) (p : UInt64 × Nat × Nat) : MemRegion := ⟨p.1, (List.range p.2.2).foldl (fun b i => w64 b (w (p.2.1 + i))) .empty, true⟩
            let mem : GuestMem := {
              rodata := ⟨0x100000000, .empty, false⟩, stack := ⟨0x200000000, ⟨Array.replicate 4096 0⟩, true⟩, heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, .empty, true⟩
              extRegions := (ra.map (data wa) ++ rb.map (data wb)).toArray }
            let regs : Array UInt64 := #[0, keyA - (sextInt64 oa), keyB - (sextInt64 ob), 0, 0, 0, 66, 77, 88, 99, 0x200001000]
            for cu in [0 : 32] do
              let vm : VmState := { (default : VmState) with regs, pc := 0, cu := Int64.ofInt cu, frames := #[], mem }
              let .halt c v := packedSemantics.runFuel ir0 noSys 100 vm | throw (.userError "no halt")
              runs := runs + 1
              b := w64 (w64 b 2) (ra.length + rb.length).toUInt64
              for (w, l) in [(wa, ra), (wb, rb)] do
                for (va, s, n) in l do
                  b := w64 (w64 b va) n.toUInt64
                  for i in [0 : 4] do b := w64 b (if i < n then w (s + i) else 0)
              b := regs.foldl w64 b
              b := w64 (w64 (w64 (w64 (w64 b vm.cu.toUInt64) c.toUInt32.toUInt64) v.pc.toUInt64) v.cu.toUInt64) (v.getReg 0)
        h.write b
  IO.println s!"{images} images, {runs} runs"
