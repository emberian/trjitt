import Trjitt.SbpfSem

/-! Independent silicon inputs from the verifier and executable semantics.
Sweep CU to observe intermediate r0 values, then run to exit or fault. -/
open Trjitt.Sbpf

private def zeroes (n : Nat) := Trjitt.ElfReloc.pushZeroBytes n (.emptyWithCapacity n)

private def ins (op : UInt8) (regs : UInt8 := 0) (off : Int := 0) (imm : Int := 0) :=
  let w := (zeroes 8).set! 0 op |>.set! 1 regs
  writeBytesLE (writeBytesLE w 2 .b2 (UInt64.ofInt off)) 4 .b4 (UInt64.ofInt imm)

private def program (v : Version) : ByteArray := Id.run do
  let v2 := v == .v2
  let load : Array UInt8 := if v2 then #[0x2c,0x3c,0x8c,0x9c] else #[0x71,0x69,0x61,0x79]
  let stx : Array UInt8 := if v2 then #[0x2f,0x3f,0x8f,0x9f] else #[0x73,0x6b,0x63,0x7b]
  let store : Array UInt8 := if v2 then #[0x27,0x37,0x87,0x97] else #[0x72,0x6a,0x62,0x7a]
  let mut b := ins load[3]! 0x10 ++ ins load[3]! 0x12 8
  for i in [:4] do
    let off := 17 + 13 * i
    b := b ++ ins store[i]! 1 off (-3123) ++ ins stx[i]! 0x2a (-17)
    b := b ++ ins load[i]! 0xa0 (-17) ++ ins stx[i]! 1 (off+3)
  b := b ++ ins load[3]! 0x10
  if v2 then b := b ++ ins 0xf7 0 0 (-8)
  else b := b ++ ins 0x18 0 0 (-999) ++ ins 0 0 0 (-13)
  for w in [16,32,64] do
    b := b ++ ins 0xdc 0 0 w
    if !v2 then b := b ++ ins 0xd4 0 0 w
  for k in ([1,2,3,4,5,6,7,10,11,12,13] : List UInt8) do
    for cls in (if v == .v3 then [5,6] else [5] : List UInt8) do
      b := b ++ ins (16*k+cls) 0 1 (-1) ++ ins 7 0 0 5
      b := b ++ ins (16*k+cls+8) 0x20 1 ++ ins 7 0 0 7
  for cls in ([4,7] : List UInt8) do
    for k in [:13] do
      if v2 && [2,3,8,9].contains k then continue
      let op := 16*k.toUInt8+cls
      b := b ++ ins load[3]! 0x10 ++ ins op 0 0 (if [6,7,12].contains k then 13 else -7)
      if k != 8 then b := b ++ ins (op+8) 0x20
  if v2 then
    for k in ([3,11,8,9,4,5,6,7,12,13,14,15] : List UInt8) do
      b := b ++ ins load[3]! 0x10 ++ ins (16*k+6) 0 0 (-11)
      b := b ++ ins load[3]! 0x10 ++ ins (16*k+14) 0x20
  -- Call via the version-specific register field. Callee clobbers r6.
  let target := 8 * (b.size / 8 + 6)
  b := b ++ ins 0xb7 6 0 123
  if v2 then b := b ++ ins 0xb7 3 0 target ++ ins 0xf7 3 0 1
  else b := b ++ ins 0x18 3 0 target ++ ins 0 0 0 (if v == .v3 then 0 else 1)
  b := b ++ (if v2 then ins 0x8d 0x30 else if v == .v3 then ins 0x8d 3 else ins 0x8d 0 0 3)
  b := b ++ ins 0x0f 0x60 ++ ins 0x95 ++ ins 0xb7 6 0 42
  if v.manualStackFrameBump then b := b ++ ins 7 10 0 (-64)
  b := b ++ ins stx[3]! 0x6a (-8) ++ ins load[3]! 0xa0 (-8)
  -- Returning restores r6. A second path recursively calls the final
  -- slot until the VM refuses a 64th saved frame.
  b := b ++ ins 0x15 2 1 3 ++ ins 0x95 ++ ins 0x85 0x10 0 (-1) ++ ins 0x95
  -- A verified unreachable suffix forces the global fetch path.
  if v == .v1 then
    for _ in [:4096] do b := b ++ ins 0x95
  return b

def main (args : List String) : IO Unit := do
  let dir := System.FilePath.mk (args.headD ".lake/gpu")
  IO.FS.createDirAll dir
  for v in [Version.v0,.v1,.v2,.v3], k in [:4] do
    let b := program v
    let .ok p := verifyProgram v b | throw (IO.userError s!"invalid v{k} program")
    let mut cases := ByteArray.empty
    for i in [:512] do
      let a : UInt64 := if i % 7 == 0 then 0x8000000000000000 else i.toUInt64 * 0x9e3779b97f4a7c15
      let d : UInt64 := if i < 256 || i % 23 == 1 then 3 else if i % 11 == 0 then 0 else
        if i % 7 == 0 then 0xffffffffffffffff else i.toUInt64 * 0x156cb47262db449f
      let input := writeBytesLE (writeBytesLE (zeroes 128) 0 .b8 a) 8 .b8 d
      let cu := if i < 256 then i else 512
      let state : VmState := {
        regs := #[0,0x400000000,0x400000070,0,0,0,0,0,0,0,0x200001000]
        pc := 0
        frames := #[]
        cu := cu.toInt64
        mem := {
          rodata := ⟨0, .empty, false⟩
          stack := ⟨0x200000000, zeroes 8192, true⟩
          heap := ⟨0x300000000, .empty, true⟩
          input := ⟨0x400000000, input, true⟩
        }
      }
      let .halt code s := runFuel p defaultSyscallHandler 1024 state
        | throw (IO.userError "unexpected continuation")
      let result := writeBytesLE (zeroes 20) 0 .b8 s.cu.toUInt64
      let result := writeBytesLE result 8 .b8 (s.getReg 0)
      cases := cases ++ input ++ writeBytesLE (zeroes 20) 0 .b8 cu.toUInt64
      cases := cases ++ s.mem.input.data ++ writeBytesLE result 16 .b4 code.toUInt32.toUInt64
    IO.FS.writeBinFile (dir / s!"v{k}.bin") b
    IO.FS.writeBinFile (dir / s!"v{k}.cases") cases
    IO.println s!"v{k} {p.numSlots} slots"
