import Trjitt.SbpfSem

/-! Replay one entire period of each generated batch through the project semantics.
Run with lake env lean --run gpu/Oracle.lean .lake/gpu after build_and_bench.sh. -/
open Trjitt.Sbpf

def checkCases (dir : System.FilePath) (name : String) (entry : Nat) : IO Unit := do
  let text ← IO.FS.readBinFile (dir / (name ++ ".bin"))
  let cases ← IO.FS.readBinFile (dir / (name ++ ".cases"))
  let .ok prog := verifyProgram .v3 text entry
    | throw (IO.userError s!"{name} verification failed")
  unless cases.size == 512 * 296 do throw (IO.userError "incomplete fixtures")
  let stack := Trjitt.ElfReloc.pushZeroBytes 4096 (.emptyWithCapacity 4096)
  for i in [:512] do
    let off := i * 296
    let state : VmState := {
      regs := #[0,0x400000000,0x400000070,0,0,0,0,0,0,0,0x200001000]
      pc := entry
      frames := #[]
      cu := Int64.ofUInt64 (readU64LE cases (off+128))
      mem := {
        rodata := ⟨0, .empty, false⟩
        stack := ⟨0x200000000, stack, true⟩
        heap := ⟨0x300000000, .empty, true⟩
        input := ⟨0x400000000, cases.extract off (off+128), true⟩
      }
    }
    let .halt code s := runFuel prog defaultSyscallHandler 2048 state
      | throw (IO.userError "unexpected continuation")
    let out := off + 148
    unless code.toUInt32 == readU32LE cases (out+144) &&
        s.getReg 0 == readU64LE cases (out+136) &&
        s.cu.toUInt64 == readU64LE cases (out+128) &&
        s.mem.input.data == cases.extract out (out+128) do
      throw (IO.userError s!"{name} fixture {i} differs at pc {s.pc}, cu {s.cu}, {repr code}")
  IO.println s!"{name} 512 scalar fixtures match runFuel"

def main (args : List String) : IO Unit := do
  let dir := System.FilePath.mk (args.headD ".lake/gpu")
  checkCases dir "market" 0
  checkCases dir "helper" 777
  checkCases dir "fee" 0
