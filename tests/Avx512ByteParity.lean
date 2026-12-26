import Trjitt.Avx512WholeRunSound

/-!
The first block is the two-visit proof witness. Compile both versions together with more
ALU, arena and branch forms. Read the first block's EVEX slices back out of the patched
image and execute them with the image pool. The C companion checks the loaded image.
-/

open Trjitt Trjitt.Sbpf Trjitt.Backend.Simd8Select Trjitt.Backend.X64Simd8Emit
open Trjitt.Avx512WholeRunSound Trjitt.Avx512CodecSound

private def fixture : VerifiedProgram := Id.run do
  let mut ins : Array (Option Sbpf.Insn) := #[
    some (.alu64Imm .add 0 1), some (.jcc64Imm .gt 0 (-2) 4),
    some (.alu64Reg .add 3 4), some (.alu64Imm .lsh 3 5),
    some (.alu64Reg .sub 2 3), some (.alu64Reg .mul 8 9),
    some (.alu64Reg .and 1 2), some (.alu64Reg .or 1 3), some (.alu64Reg .xor 1 4),
    some (.alu64Reg .lsh 1 5), some (.alu64Reg .rsh 1 6), some (.alu64Reg .arsh 1 7),
    some (.alu64Imm .rsh 2 63), some (.alu64Imm .arsh 2 32),
    some (.alu64Reg .mov 6 7), some (.alu32Reg .mul 8 9),
    some (.stx .b4 1 2 0), some (.ldx .b4 5 1 0),
    some (.stx .b2 10 3 (-6)), some (.ldx .b2 3 10 (-6)),
    some (.endian .be64 3)]
  -- Pass the disp8*8 boundary in the pool.
  for j in [0:140] do ins := ins.push (some (.alu64Imm .mov 6 (Int32.ofInt (1000 + j))))
  ins := ins.push (some (.jcc64Reg .set 5 6 1))
  ins := ins.push (some (.alu64Reg .mov 0 5))
  ins := ins.push (some .exit)
  let leaders := (Array.replicate ins.size false).set! 0 true |>.set! 2 true
    |>.set! (ins.size - 2) true |>.set! (ins.size - 1) true
  let (blocks, pcs) := verifyBuildBlocksLoop ins.size ins leaders 0 #[] (Array.replicate ins.size none)
  return { witnessProg with
    numSlots := ins.size, insns := ins, blocks, isLeader := leaders,
    pcToBlock := pcs }

private def slice (img : ByteArray) (uni : Bool) : IO Site := do
  let ref := (exampleBlock uni).image {}
  let table := (readU32LE img (if uni then 64 else 28)).toNat
  let start := (readU32LE img table).toNat
  let stop := (readU32LE img (table + 4)).toNat
  let some (.evex _, body) := decodeList ref.code | throw (.userError "invalid CU compare")
  let n := ref.code.length - body.length
  -- Skip KORTESTB and the rel32 conditional branch between the compare and debit.
  for pos in [start:stop] do
    let post := pos + n + 10
    if post + body.length > stop then break
    let site : Site := ⟨ref, [(pos, n), (post, body.length)]⟩
    if (site.checked img).isSome then return site
  throw (.userError s!"missing EVEX slices for uni={uni}")

private def checkArena : IO Unit := do
  let line := { base := R12, index := some RCX, scale := 3 : Emit.X64Avx512Encoder.Mem }
  let parts := [access line 2 true [] (storeDynSel 4 0), access line 2 true [] (loadDynSel 4 5)]
  let m : Mode := ⟨false⟩
  let out := ((emitParts m parts).run {}).2
  let some ((s, _), []) := execute m 0xA5#8 (readPool out.pool) (schedule parts)
      (bytes out.cb.bytes) (witnessBatch.s, 0#8) | throw (.userError "arena decode")
  for i in List.finRange 8 do
    let want := if (0xA5#8).getLsbD i then i.val.toUInt64 else 0
    unless s.z i 5 == want && s.ar.tile i == want <<< 16 do
      throw (.userError s!"arena mismatch, lane {i}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (.userError "expected output path")
  let img := Backend.X64Simd8Emit.compile fixture
  let unified ← slice img true
  let split ← slice img false
  let some [u, s] := checkedImages img [unified, split] | throw (.userError "image check")
  let some c := runImages [u, s] witnessBatch | throw (.userError "block decode")
  unless c.pend 0 == 0xF0#8 && c.pend 2 == 0x0F#8 do throw (.userError "split")
  for i in List.finRange 8 do
    let n : UInt64 := if i.val < 4 then 1 else 2
    unless c.s.z i 0 == i.val.toUInt64 + n && c.s.z i 11 == 100 - 2 * n do
      throw (.userError s!"register or debit mismatch, lane {i}")
  unless (runBlock { u with code := u.code.dropLast } witnessBatch).isNone do
    throw (.userError "truncated comparison accepted")
  unless (runBlock { u with pool := u.pool.set! 0 101 } witnessBatch).isNone do
    throw (.userError "short CU budget accepted")
  let (off, n) := unified.ranges.head!
  let cut := { unified with ranges := (off, 1) :: (off + 1, n - 1) :: unified.ranges.tail }
  let overlap := { unified with ranges := (off, n) :: unified.ranges }
  unless (cut.project img).isNone && (overlap.project img).isNone do
    throw (.userError "invalid instruction ranges accepted")
  let offset := (readU32LE img 8).toNat + off
  let pool := (readU32LE img 16).toNat
  for j in [offset + 3, pool] do
    let changed := img.set! j (img[j]! ^^^ 1)
    unless (checkedImages changed [unified, split]).isNone do
      throw (.userError s!"changed image byte {j} accepted")
  checkArena
  IO.FS.writeBinFile path img
  IO.println "EVEX execution passed for unified, split, truncated, short-budget, arena and image checks"
