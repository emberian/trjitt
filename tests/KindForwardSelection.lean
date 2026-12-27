-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindKeep

/-! Selection at the public forward builder. Exercise the returned bytes
    independently of the builder's private trace and cut functions. -/

open Trjitt Trjitt.Sbpf Trjitt.Sbpf.Encode Trjitt.Decompile.Kind

namespace KindForwardSelection

/-- Credit the balance before branching. The selector is beyond the
    instruction discriminator, so changing it keeps the same layout. -/
private def program : List Insn :=
  [.ldx .b8 3 1 24, .alu64Imm .add 3 7, .stx .b8 1 3 24,
   .ldx .b8 4 1 32, .jcc64Imm .ne 4 2 0,
   .alu64Imm .mov 0 0, .exit,
   .alu64Reg .mov 0 3, .exit]

private def sample (balance selector units : UInt64) : Launch :=
  { input := [0, 24, 99, balance, selector].foldl pushW .empty, r2 := 0x400000010, units }

/-- Version 3 job with word-aligned inputs, no sysvars or child calls. -/
private def job (rows : List Launch) : ByteArray := Id.run do
  let mut b := [3, 262144, 32768, 0, rows.length.toUInt64].foldl pushW .empty
  for l in rows do
    b := [l.r2, l.units, 0, l.input.size.toUInt64].foldl pushW b ++ l.input
    b := pushW (pushW b 0) 0
  return pushW (pushW b 0) 0

private structure Image where
  code : VerifiedProgram
  ret : UInt64
  units : UInt64
  fp : UInt64
  info : ByteArray

/-- As in kind_decode_built, the text follows the 16 header words,
    the 66 dirty words and two words per owned range. -/
private def forwardImage (ver : Version) (text : ByteArray) (rows : List Launch)
    (good : Nat) (dest : Option Nat) : IO Image := do
  let flag : UInt32 := if ver == .v3 then 3 else 0
  let roAt : UInt64 := if ver == .v3 then 0 else 0x100000000
  let (info, bytes) := keepForwardCodeCAbi text .empty 0 flag 0x100000000 roAt
    64 4096 0 .empty .empty (job rows)
  let w := fun (i : Nat) => readU64LE bytes (8*i)
  unless 16 * 8 ≤ bytes.size && w 0 == 1 && w 1 == flag.toUInt64 && w 6 == good.toUInt64 &&
         w 11 == roAt && w 12 == 0 && (w 13 &&& 1) == 0 do
    throw <| IO.userError "expected a journaled image with the successful run count"
  match dest with
  | some pc =>
    unless info.size == 16 && readU64LE info 0 == pc.toUInt64 && readU64LE info 8 == 4096 do
      throw <| IO.userError s!"expected the unobserved successor at pc {pc}"
  | none =>
    let plain := keepKindCodeCAbi text .empty 0 flag 0x100000000 roAt 64 4096 0 .empty .empty (job rows)
    unless info.size == 0 && bytes == plain do
      throw <| IO.userError "fallback differs from the ordinary kind"
  let first := (16 + 66 + 2 * (w 15).toNat) * 8
  let stop := first + (w 10).toNat
  unless first < stop && stop + 8 == bytes.size && readU64LE bytes stop == 0 do
    throw <| IO.userError "expected nonempty code and no extra facts"
  let .ok code := verifyProgramWithConfig ver (bytes.extract first stop) 0 (codeConfig ver)
    | throw <| IO.userError "returned code did not verify"
  return { code, ret := w 2, units := w 3, fp := w 14, info }

/-- Compare the actual exit with the guest. This program writes only
    input, so the guest stack and heap at resumption are still blank. -/
private def exercise (p : VerifiedProgram) (k : Image) (l : Launch) (resume : Bool) : IO Unit := do
  let s := l.state p { stack := 262144, heap := 32768 } .empty (if p.version == .v3 then 0 else 0x100000000)
  let .halt status ref := runFuel p defaultSyscallHandler l.units.toNat s
    | throw <| IO.userError "reference did not halt"
  let expected : ExitCode := if l.units == 6 then .outOfCompute else .ok
  unless status == expected && ref.mem.load .b8 0x400000018 == some (readU64LE l.input 24 + 7) do
    throw <| IO.userError "reference did not reach the expected balance and exit"
  let q := { (s.setReg 3 l.units).setReg 10 k.fp with pc := k.code.entryPc, cu := 1000000 }
  let .halt .ok z := runFuel k.code defaultSyscallHandler 1000000 q
    | throw <| IO.userError "image did not halt successfully"
  let some left := z.mem.load .b8 k.units | throw <| IO.userError "missing guest units"
  unless z.getReg 0 == 1 && z.mem.input.data == ref.mem.input.data do
    throw <| IO.userError "image missed or wrote a different balance"
  if k.info.size != 0 then
    let pc := (readU64LE k.info 0).toNat
    let off := (readU64LE k.info 8).toNat
    let tag := readU64LE z.mem.stack.data (off + 88)
    unless tag == (if resume then handoverMagic else 0) do
      throw <| IO.userError s!"unexpected tag {tag} for pc {pc}"
    if resume then
      let regs := (Array.range 11).map fun i => readU64LE z.mem.stack.data (off + 8*i)
      let .halt .outOfCompute atCut := runFuel p defaultSyscallHandler 5 s
        | throw <| IO.userError "guest stopped before the branch"
      unless atCut.pc == pc && atCut.regs == regs && atCut.cu.toUInt64 == left do
        throw <| IO.userError "handover disagrees with guest pc, registers or units"
      let r := { s with pc, regs, cu := left.toInt64, mem := { s.mem with input := z.mem.input } }
      let .halt rc tailState := runFuel p defaultSyscallHandler 10 r
        | throw <| IO.userError "tail did not halt"
      unless rc == status && tailState.cu == ref.cu && tailState.regs == ref.regs &&
             tailState.mem.input.data == ref.mem.input.data do
        throw <| IO.userError "resumed tail differs from uninterrupted execution"
      return
  unless !resume && status == .ok && left == ref.cu.toUInt64 && z.mem.load .b8 k.ret == some (ref.getReg 0) do
    throw <| IO.userError "wrong local return"

private def check (ver : Version) : IO Unit := do
  let text := program.foldl (pushInsn ver) .empty
  let .ok p := verifyProgramWithConfig ver text 0 (.forVersion ver)
    | throw <| IO.userError "fixture did not verify"
  let a := sample 30 0 50000
  let b := sample 70 0 40000
  let c := sample 50 1 50000
  let d := sample 80 2 40000
  let forward ← forwardImage ver text [a, b] 2 (some 7)
  exercise p forward a false
  exercise p forward b false
  exercise p forward c true
  -- The taken arm returns a nonzero balance. A successful VM halt counts.
  let taken ← forwardImage ver text [c, d] 2 (some 5)
  exercise p taken c false
  exercise p taken d false
  exercise p taken a true
  let both ← forwardImage ver text [a, c] 2 none
  exercise p both a false
  exercise p both c false
  IO.println s!"{repr ver}: unseen pcs 7 and 5, four local training exits, both held-out tails agree, mixed fallback agrees"

  -- This trace visits pc 7 but runs out of units before the exit.
  -- Its visits must not suppress the cut selected from the other row.
  let short := { c with units := 6 }
  let filtered ← forwardImage ver text [a, short] 1 (some 7)
  exercise p filtered a false
  exercise p filtered short true
  let (info, failure) := keepForwardCodeCAbi text .empty 0 (if ver == .v3 then 3 else 0)
    0x100000000 (if ver == .v3 then 0 else 0x100000000) 64 4096 0 .empty .empty (job [short])
  unless info.size == 0 && failure == (pushW .empty 0 ++ "no run ends well".toUTF8) do
    throw <| IO.userError "expected refusal without a successful run"

  -- Touch the last stack word. The next frame boundary leaves no room
  -- for a cut, even though the conditional still has an unseen successor.
  let high : List Insn := [.alu64Reg .mov 5 10, .alu64Imm .add 5 (262144 - 4096 - 8), .ldx .b8 5 5 0]
  let deep := (high ++ program).foldl (pushInsn ver) .empty
  let .ok deepProg := verifyProgramWithConfig ver deep 0 (.forVersion ver)
    | throw <| IO.userError "stack fixture did not verify"
  let fallback ← forwardImage ver deep [a, b] 2 none
  exercise deepProg fallback a false
  IO.println s!"{repr ver}: failed trace discarded, six-unit input resumes and exhausts, all-failed job refused, stack fallback agrees"

end KindForwardSelection

def main : IO Unit := do
  for v in [Version.v0, Version.v3] do KindForwardSelection.check v
