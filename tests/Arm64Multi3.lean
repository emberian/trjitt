-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.X64PlannerCover
import Trjitt.Ir.OptPresetProofs

/-! ARM64 images of programs that call `__multi3` twice, and what the interpreter makes of each program, for `tests/arm64_multi3.c`:
`tests/run_lean.sh tests/Arm64Multi3.lean out.bin`. The bodies are eleven that programs on mainnet contain; the last returns its high word in `r2`. The second call multiplies the first result, so both sites have the same shared routine
where the result goes to registers, and two of them where it goes to two places in the frame. -/

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit

def w64 (b : ByteArray) (x : UInt64) : ByteArray := (List.range 8).foldl (fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8) b
def insn (op dst src : Nat) (off imm : Int) : UInt64 :=
  op.toUInt64 ||| ((src * 16 + dst).toUInt64 <<< 8) ||| ((Int16.ofInt off).toUInt16.toUInt64 <<< 16) ||| ((Int32.ofInt imm).toUInt32.toUInt64 <<< 32)

def decode (s : String) : ByteArray := Id.run do
  let v := s.toUTF8
  let nib := fun (c : UInt8) => if c < 58 then c - 48 else c - 87
  let mut b := ByteArray.empty
  for i in [:v.size:2] do b := b.push (16 * nib v[i]! + nib v[i + 1]!)
  return b

/-- The caller, with the body behind it. `x` and `y` are where the two results go when the body takes a pointer. -/
def text (byReg : Bool) (x y : Int) (body : ByteArray) : ByteArray :=
  let mov d s := insn 0xbf d s 0 0
  let ldx d o := insn 0x79 d 10 o 0
  let front (call : Int → UInt64) : List UInt64 :=
    if byReg then
      [mov 8 3, mov 9 4, call 2, insn 0xaf 1 2 0 0, mov 6 0, mov 7 1, mov 1 0, mov 2 7, mov 3 8, mov 4 9, call 10, insn 0xaf 0 1 0 0, insn 0xaf 0 2 0 0, insn 0x0f 0 6 0 0, insn 0xaf 0 7 0 0, insn 0x95 0 0 0 0]
    else
      [mov 8 4, mov 9 5, mov 1 10, insn 0x07 1 0 0 x, call 4, ldx 6 x, ldx 7 (x + 8), mov 1 10, insn 0x07 1 0 0 y, mov 2 6, mov 3 7, mov 4 8, mov 5 9, call 13,
       ldx 0 y, ldx 1 (y + 8), insn 0xaf 0 1 0 0, insn 0x0f 0 6 0 0, insn 0xaf 0 7 0 0, insn 0x95 0 0 0 0]
  let n := (front fun _ => 0).length
  (front fun pc => insn 0x85 0 1 0 (n - 1 - pc)).foldl w64 .empty ++ body

def noSys : SyscallHandler := fun _ vm => .halt .syscallAbort vm

def operands : List (UInt64 × UInt64 × UInt64 × UInt64) :=
  [(0, 0, 0, 0), (0xffffffffffffffff, 1, 0xffffffffffffffff, 2), (0x100000001, 3, 0x100000001, 4), (0xffffffff00000001, 0, 0x1ffffffff, 0),
   (0x123456789abcdef0, 0xfedcba9876543210, 0x9876543210fedcba, 0xabcdef0123456789)]

def stackBytes : Nat := 64 * 4096

/-- The two frames the program writes. -/
def digest (m : GuestMem) : UInt64 :=
  (List.range 1024).foldl (fun h i => (h ^^^ readU64LE m.stack.data (8 * i)) * 1099511628211) 14695981039346656037

def main (args : List String) : IO Unit := do
  let [out] := args | throw (.userError "an output file")
  let h ← IO.FS.Handle.mk out .write
  let bodies := ((← IO.FS.readFile "tests/fixtures/multi3_bodies.hex").splitOn "\n").filter (· ≠ "")
  let mut images := 0
  let mut runs := 0
  for s in bodies do
    let body := decode s
    for ver in [Version.v0, .v3] do
      let some q := X64FundedMulti3.multi3Cert ver body 0 | throw (.userError "a body without a certificate")
      for (x, y) in if q.byReg then [((0 : Int), (0 : Int))] else [(-16, -40), (-4096, -16)] do
        let t := text q.byReg x y body
        let cfg := { AgaveConfig.forVersion ver with enableStackFrameGaps := false }
        let prog ← match verifyProgramWithConfig ver t 0 cfg with
          | .ok p => pure p
          | .error _ => throw (.userError "the program does not verify")
        let ir0 := liftVerifiedProgramWithRaw prog t
        for ir in [OptPreset.quick.pass.run ir0, OptPreset.full.pass.run ir0] do
          let plan := X64PlannerCover.planOf ir
          let mut keyed := 0
          for b in plan.blocks do
            for pc in [b.startPc.toNat : b.endPc.toNat] do
              if let .callImm f := ir.getSlot pc then
                if let some (.multi3 ..) := Arm64MemCall.callKeyAt ir b.startPc.toNat pc f then keyed := keyed + 1
          unless keyed == 2 do throw (.userError s!"{keyed} of 2 calls have a shared routine")
          let code := (compileArm64 ir plan).code
          images := images + 1
          let mut b := w64 (w64 .empty 1) code.size.toUInt64 ++ code
          for (a, ah, c, ch) in operands do
            let regs : Array UInt64 := if q.byReg then #[5, a, ah, c, ch, 0xabc, 66, 77, 88, 99, 0x200001000] else #[5, 0xabc, a, ah, c, ch, 66, 77, 88, 99, 0x200001000]
            let mem : GuestMem := {
              rodata := ⟨0x100000000, .empty, false⟩, stack := ⟨0x200000000, ⟨Array.replicate stackBytes 0⟩, true⟩, heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, .empty, true⟩ }
            for cu in [0 : 126] do
              let vm : VmState := { (default : VmState) with regs, pc := 0, cu := Int64.ofInt cu, frames := #[], mem }
              let .halt k v := packedSemantics.runFuel ir0 noSys 400 vm | throw (.userError "no halt")
              runs := runs + 1
              let d := if k == .ok && cu % 8 == 3 then digest v.mem else 0
              b := regs.foldl w64 (w64 b 2)
              b := w64 (w64 (w64 (w64 (w64 (w64 b vm.cu.toUInt64) k.toUInt32.toUInt64) v.pc.toUInt64) v.cu.toUInt64) (v.getReg 0)) d
          h.write b
  IO.println s!"{images} images, {runs} runs"
