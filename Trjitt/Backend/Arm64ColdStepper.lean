import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.Arm64Select
import Trjitt.Backend.ColdOp

/-!
# ARMv8-A Shared `ext_regions` Window Resolver, Compact `FaultDesc` Dispatcher & Cold Bytecode Stepper
(`Trjitt.Backend.Arm64ColdStepper`)

Eliminates per-op fault stub bloat, per-block cold OOC native clones, per-slice cold deopt
native clones, and `direct_mapping` (`10 × 1 MB`) `WindowGuardPlan` misses on ARMv8-A:

1. **`emitArm64ResolveWindowExtHelper` (`helperResolveWindowExt`):**
   - Called on flat-region miss when `ctx->ext_regions_count != 0` inside `WindowGuardPlan`.
   - Enforces a 64-bit wrap guard (`vaddr + (span - 1)` carry check), scans `ext_regions_ptr[0..n-1]`,
     requires `(!writable) || ((flags & 3) == 1)` (writable AND not COW!), and returns
     `host_ptr + (vaddr - vm_addr)` directly for caching into `xWin0`/`xWin1` (`x16`/`x17`).
   - Preserves all guest registers `x1..x11`, `xCu`, `xWin0`, `xWin1`, `xCallDepth`, `xFrameTop`.
2. **`emitArm64FaultTableHelper` & `emitArm64OocPureHelper`:**
   - Shrinks every trapping op's island-local stub to 2 words (`MOVZ xTmp1, #idx; B helperFaultTable`)
     reading an 8-byte `FaultDesc` table entry embedded directly after the helper (`ADR < 100 B`).
   - Shrinks every pure multi-op block's cold OOC stub to 2 words (`MOVZ xTmp1, #idx; B helperOocPure`)
     reading an 8-byte `(startPc, blockMaxCu)` table entry.
3. **`emitArm64ColdStepper` (`helperColdOocStep` / `helperColdDeoptStep` / `helperColdStep`):**
   - Single per-program compact ARMv8-A interpreter loop (~1.1 KiB) executing canonical 8-byte
     `ColdOp64` words from `.cold_raw_pool`, replacing 12–20 words/slot of duplicated native code
     in every side-effecting OOC block and guarded deopt slice!
   - Uses symbolic `CodeBuf` integer target IDs (zero hand-counted branch offsets inside the stepper).
-/

namespace Trjitt.Backend.Arm64ColdStepper

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.ColdOp
open Trjitt.Emit.Arm64Encoder
open Trjitt.Tactics.FrameSpec

private abbrev encCmpImm64 := Emit.Arm64Encoder.encodeCmpImm64
private abbrev encAdr := Arm64Emit.encodeAdr

/-! ## 1. Shared `ext_regions` Window Resolver (`helperResolveWindowExt`) -/

/-- Exact word count of `emitArm64GuessTry`. -/
@[inline] def measureArm64GuessTryWords (writable : Bool) : Nat :=
  22 + (if writable then 4 else 0)

/-- **The guessed entry, tried first**, with one pair of registers saved: `x19` and the return address, which the processor predicts, so nothing waits for its reload.
    - Entry, hit and the guess table as for `emitArm64ExtFast`, which follows. Without a region table, or if the guess does not serve the access, control
      falls through with everything but `xTmp3` and the flags as at entry. -/
def emitArm64GuessTry (b : CodeBuf) (writable : Bool) : CodeBuf :=
  let n : Nat := 21 + (if writable then 4 else 0)
  let to := fun (idx : Nat) => BitVec.ofNat 19 (n - idx)
  let b := b.emitArm64Word (encodeLdr64 xTmp3 xCtx 34#12)                          -- `count`
  let b := b.emitArm64Word (encodeCbz64 xTmp3 (to 0))
  let b := b.emitArm64Word (encodeStp64Pre xCallDepth 30#5 31#5 (BitVec.ofInt 7 (-2)))
  let b := b.emitArm64Word (encodeLdp64Signed xTmp3 30#5 xCtx 33#7)                -- `table, count`
  let b := b.emitArm64Word (encodeUbfx64 xCallDepth xTmp1 13 9)                    -- page
  let b := b.emitArm64Word (encodeAddReg64 xCallDepth xCtx xCallDepth 0#2 2#6)
  let b := b.emitArm64Word (encodeLdrh xCallDepth xCallDepth 140#12)               -- `region_guess` `row0` (`+0x118`)
  let b := b.emitArm64Word (encodeCmpReg64 xCallDepth 30#5)
  let b := b.emitArm64Word (encodeBcond Cond.cs (to 8))
  let b := b.emitArm64Word (encodeAddReg64 xTmp3 xTmp3 xCallDepth 0#2 5#6)
  let b := b.emitArm64Word (encodeLdp64Signed xCallDepth 30#5 xTmp3 0#7)           -- `vm_addr, len`
  let b := b.emitArm64Word (encodeSubsReg64 xCallDepth xTmp1 xCallDepth)           -- `off`
  let b := b.emitArm64Word (encodeBcond Cond.cc (to 12))
  let b := b.emitArm64Word (encodeSubsReg64 30#5 30#5 xCallDepth)                  -- `len - off`
  let b := b.emitArm64Word (encodeBcond Cond.cc (to 14))
  let b := b.emitArm64Word (encodeCmpReg64 30#5 xTmp2)
  let b := b.emitArm64Word (encodeBcond Cond.cc (to 16))
  let b :=
    if writable then
      let b := b.emitArm64Word (encodeLdr32 30#5 xTmp3 6#12)                       -- `flags`
      let b := b.emitArm64Word (encodeUbfx64 30#5 30#5 0 2)
      let b := b.emitArm64Word (encCmpImm64 30#5 1#12)
      b.emitArm64Word (encodeBcond Cond.ne (to 20))
    else b
  let b := b.emitArm64Word (encodeLdr64 30#5 xTmp3 2#12)                           -- `host_ptr`
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 30#5 xCallDepth)
  let b := b.emitArm64Word (encodeLdp64Post xCallDepth 30#5 31#5 2#7)
  let b := b.emitArm64Word (encodeRet 30#5)
  b.emitArm64Word (encodeLdp64Post xCallDepth 30#5 31#5 2#7)

@[simp] theorem emitArm64GuessTry_size (b : CodeBuf) (writable : Bool) :
    (emitArm64GuessTry b writable).bytes.size = b.bytes.size + 4 * measureArm64GuessTryWords writable := by
  cases writable <;> simp [emitArm64GuessTry, measureArm64GuessTryWords]

/-- Exact word count of `emitArm64ExtSearch` (`64` load / `72` store). -/
@[inline] def measureArm64ExtSearchWords (writable : Bool) : Nat :=
  64 + (if writable then 8 else 0)

/-- The lookup in the region table, in front of a region lookup helper (`emitSlowMemHelperToBuf` or
    `emitArm64ResolveWindowExtHelper`), as `X64EmitOps.emitX64ExtFast`: resolves an access that lies
    inside one `ext_regions` entry and falls through into the helper for everything else.
    - Entry as for the helpers: `xTmp1 = vaddr`, `xTmp2 = len`, `xCtx = ctx`.
    - An address below the first entry (every flat region) leaves after one comparison. Otherwise
      the secondary guessed entry `row1` for the page is tried (rotating `(row0, row1) -> (row1, row0)`
      in `region_guess[page]` on hit so subsequent accesses hit `emitArm64GuessTry` inline), then a
      binary search over the sorted table. An entry is taken only when `[vaddr, vaddr + len)` lies
      inside it, and for a store only when `(flags & 3) == 1`. Entries may overlap: a store whose guess
      holds it but calls the host goes on to the search, which ends at the last entry at or below `vaddr`.
    - The guess table lies behind the context (`X64EmitOps.ctxOffRegionGuess`): one 32-bit 2-way
      `(row1 << 16) | row0` entry for each of 512 pages of 8 KiB. The host fills it, a `row1` hit
      rotates it to MRU, and a search shifts `old_row0` into `row1` and writes `found` to `row0`.
      Any value is only a guess.
    - Hit: `xTmp1 := host_ptr + (vaddr - vm_addr)` and `RET`. Fall-through: `xTmp1`, `xTmp2` and SP
      as at entry. Clobbers only `xTmp3` and flags. -/
def emitArm64ExtSearch (b : CodeBuf) (writable : Bool) : CodeBuf :=
  let srchIdx : Nat := 30 + (if writable then 4 else 0)
  let hitIdx : Nat := srchIdx + 27
  let outIdx : Nat := hitIdx + (if writable then 4 else 0) + 5
  let to := fun (tgt idx : Nat) => BitVec.ofInt 19 ((tgt : Int) - (idx : Int))
  let b := b.emitArm64Word (encodeLdr64 xTmp3 xCtx 34#12)                          -- `count`
  let b := b.emitArm64Word (encodeCbz64 xTmp3 (to (outIdx + 2) 1))
  let b := b.emitArm64Word (encodeLdr64 xTmp3 xCtx 33#12)                          -- `table`
  let b := b.emitArm64Word (encodeCbz64 xTmp3 (to (outIdx + 2) 3))
  let b := b.emitArm64Word (encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-4)))
  let b := b.emitArm64Word (encodeLdr64 xCallDepth xTmp3 0#12)
  let b := b.emitArm64Word (encodeCmpReg64 xTmp1 xCallDepth)                       -- below `table[0]`
  let b := b.emitArm64Word (encodeBcond Cond.cc (to (outIdx + 1) 7))
  let b := b.emitArm64Word (encodeStp64Signed xWin0 xWin1 31#5 2#7)
  -- Secondary guessed entry `row1` (high 16 bits, idx 9..29 load / 9..33 store)
  let b := b.emitArm64Word (encodeUbfx64 xCallDepth xTmp1 13 9)                    -- page
  let b := b.emitArm64Word (encodeAddReg64 xCallDepth xCtx xCallDepth 0#2 2#6)
  let b := b.emitArm64Word (encodeLdrh xCallDepth xCallDepth 141#12)               -- `region_guess` `row1` (`+0x11A`)
  let b := b.emitArm64Word (encodeLdr64 xFrameTop xCtx 34#12)
  let b := b.emitArm64Word (encodeCmpReg64 xCallDepth xFrameTop)
  let b := b.emitArm64Word (encodeBcond Cond.cs (to srchIdx 14))
  let b := b.emitArm64Word (encodeAddReg64 xCallDepth xTmp3 xCallDepth 0#2 5#6)
  let b := b.emitArm64Word (encodeLdp64Signed xWin0 xWin1 xCallDepth 0#7)          -- `vm_addr, len`
  let b := b.emitArm64Word (encodeSubsReg64 xWin0 xTmp1 xWin0)                     -- `off`
  let b := b.emitArm64Word (encodeBcond Cond.cc (to srchIdx 18))
  let b := b.emitArm64Word (encodeSubsReg64 xWin1 xWin1 xWin0)                     -- `len - off`
  let b := b.emitArm64Word (encodeBcond Cond.cc (to srchIdx 20))
  let b := b.emitArm64Word (encodeCmpReg64 xWin1 xTmp2)
  let b :=
    if writable then
      let b := b.emitArm64Word (encodeBcond Cond.cc (to srchIdx 22))
      let b := b.emitArm64Word (encodeLdr32 xWin1 xCallDepth 6#12)                 -- `flags`
      let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 0 2)
      let b := b.emitArm64Word (encCmpImm64 xWin1 1#12)
      let b := b.emitArm64Word (encodeBcond Cond.ne (to srchIdx 26))               -- else the search
      let b := b.emitArm64Word (encodeUbfx64 xWin1 xTmp1 13 9)                     -- rotate `(row0, row1) -> (row1, row0)`
      let b := b.emitArm64Word (encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6)
      let b := b.emitArm64Word (encodeLdr32 xTmp3 xWin1 70#12)
      let b := b.emitArm64Word (encodeLsrImm64 xFrameTop xTmp3 16#6)
      let b := b.emitArm64Word (encodeAddReg64 xTmp3 xFrameTop xTmp3 0#2 16#6)
      let b := b.emitArm64Word (encodeStr32 xTmp3 xWin1 70#12)
      b.emitArm64Word (encodeB (BitVec.ofInt 26 ((hitIdx + 4 : Int) - 33)))
    else
      let b := b.emitArm64Word (encodeBcond Cond.cc (to srchIdx 22))
      let b := b.emitArm64Word (encodeUbfx64 xWin1 xTmp1 13 9)                     -- rotate `(row0, row1) -> (row1, row0)`
      let b := b.emitArm64Word (encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6)
      let b := b.emitArm64Word (encodeLdr32 xTmp3 xWin1 70#12)
      let b := b.emitArm64Word (encodeLsrImm64 xFrameTop xTmp3 16#6)
      let b := b.emitArm64Word (encodeAddReg64 xTmp3 xFrameTop xTmp3 0#2 16#6)
      let b := b.emitArm64Word (encodeStr32 xTmp3 xWin1 70#12)
      b.emitArm64Word (encodeB (BitVec.ofInt 26 ((hitIdx : Int) - 29)))
  -- The indices from here on are those of the load form; the store form has 4 more words in front.
  -- Last entry at or below `vaddr` (idx 30..40): `lo = xCallDepth`, `size = xFrameTop`
  let b := b.emitArm64Word (encodeMovz64 xCallDepth 0#16 0#2)
  let b := b.emitArm64Word (encCmpImm64 xFrameTop 1#12)
  let b := b.emitArm64Word (encodeBcond Cond.ls (to 34 25))
  let b := b.emitArm64Word (encodeLsrImm64 xWin0 xFrameTop 1#6)                    -- `half`
  let b := b.emitArm64Word (encodeAddReg64 xWin1 xCallDepth xWin0)                 -- `mid`
  let b := b.emitArm64Word (encodeSubReg64 xFrameTop xFrameTop xWin0)
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xTmp3 xWin1 0#2 5#6)
  let b := b.emitArm64Word (encodeLdr64 xWin0 xWin0 0#12)
  let b := b.emitArm64Word (encodeCmpReg64 xTmp1 xWin0)
  let b := b.emitArm64Word (encodeCsel64 xCallDepth xWin1 xCallDepth Cond.cs)
  let b := b.emitArm64Word (encodeB (BitVec.ofInt 26 (-9)))
  -- Range check, then shift `old_row0` into `row1` and write `(old_row0 << 16) | found` when `found < 65536` (idx 34..49)
  let b := b.emitArm64Word (encodeAddReg64 xFrameTop xTmp3 xCallDepth 0#2 5#6)
  let b := b.emitArm64Word (encodeLdp64Signed xWin0 xWin1 xFrameTop 0#7)
  let b := b.emitArm64Word (encodeSubsReg64 xWin0 xTmp1 xWin0)
  let b := b.emitArm64Word (encodeBcond Cond.cc (to outIdx (srchIdx + 14)))
  let b := b.emitArm64Word (encodeSubsReg64 xWin1 xWin1 xWin0)
  let b := b.emitArm64Word (encodeBcond Cond.cc (to outIdx (srchIdx + 16)))
  let b := b.emitArm64Word (encodeCmpReg64 xWin1 xTmp2)
  let b := b.emitArm64Word (encodeBcond Cond.cc (to outIdx (srchIdx + 18)))
  let b := b.emitArm64Word (encodeLsrImm64 xTmp3 xCallDepth 16#6)
  let b := b.emitArm64Word (encodeCbnz64 xTmp3 6#19)
  let b := b.emitArm64Word (encodeUbfx64 xWin1 xTmp1 13 9)
  let b := b.emitArm64Word (encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6)
  let b := b.emitArm64Word (encodeLdr32 xTmp3 xWin1 70#12)
  let b := b.emitArm64Word (encodeAddReg64 xTmp3 xCallDepth xTmp3 0#2 16#6)
  let b := b.emitArm64Word (encodeStr32 xTmp3 xWin1 70#12)
  let b := b.emitArm64Word (encodeMovReg64 xCallDepth xFrameTop)
  -- Hit: `xCallDepth = &entry`, `xWin0 = off`
  let b :=
    if writable then
      let b := b.emitArm64Word (encodeLdr32 xWin1 xCallDepth 6#12)                 -- `flags`
      let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 0 2)
      let b := b.emitArm64Word (encCmpImm64 xWin1 1#12)
      b.emitArm64Word (encodeBcond Cond.ne (to outIdx (hitIdx + 3)))
    else b
  let b := b.emitArm64Word (encodeLdr64 xWin1 xCallDepth 2#12)                     -- `host_ptr`
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xWin1 xWin0)
  let b := b.emitArm64Word (encodeLdp64Signed xWin0 xWin1 31#5 2#7)
  let b := b.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 4#7)
  let b := b.emitArm64Word (encodeRet 30#5)
  let b := b.emitArm64Word (encodeLdp64Signed xWin0 xWin1 31#5 2#7)
  b.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 4#7)

@[simp] theorem emitArm64ExtSearch_size (b : CodeBuf) (writable : Bool) :
    (emitArm64ExtSearch b writable).bytes.size =
      b.bytes.size + 4 * measureArm64ExtSearchWords writable := by
  cases writable <;> simp [emitArm64ExtSearch, measureArm64ExtSearchWords]

/-- Exact word count of `emitArm64ExtFast`. -/
@[inline] def measureArm64ExtFastWords (writable : Bool) : Nat := measureArm64GuessTryWords writable + measureArm64ExtSearchWords writable

/-- **What stands in front of a region lookup helper**: the guessed entry, then the search of the table. -/
def emitArm64ExtFast (b : CodeBuf) (writable : Bool) : CodeBuf := emitArm64ExtSearch (emitArm64GuessTry b writable) writable

@[simp] theorem emitArm64ExtFast_size (b : CodeBuf) (writable : Bool) :
    (emitArm64ExtFast b writable).bytes.size = b.bytes.size + 4 * measureArm64ExtFastWords writable := by
  unfold emitArm64ExtFast measureArm64ExtFastWords
  rw [emitArm64ExtSearch_size, emitArm64GuessTry_size]; omega

/-- Exact closed-form word count of `emitArm64ResolveWindowExtHelper` (`33` load / `37` store). -/
@[inline] def measureArm64ResolveWindowExtWords (writable : Bool) : Nat :=
  33 + (if writable then 4 else 0)

/-- Emit shared `ext_regions` window resolution helper (`helperResolveWindowExt`):
    - Inputs: `xTmp1 = windowStart (vaddr)`, `xTmp2 = span`, `xCtx = ctx`.
    - Output: `xTmp1 = host_ptr + (windowStart - vm_addr)` on hit, or `0` on miss/wrap/RO/COW.
    - Checks 64-bit wraparound (`vaddr + (span - 1)` no carry) and `(!writable) || ((flags & 3) == 1)`
      (writable AND NOT COW!). Preserves ALL guest regs `x1..x11`, `xCu`, `xWin0`, `xWin1`,
      `xCallDepth`, `xFrameTop`, `x29`, `x30`. -/
def emitArm64ResolveWindowExtHelper (b : CodeBuf) (writable : Bool) : CodeBuf :=
  let wExtra : Nat := if writable then 4 else 0
  let nextIdx : Nat := 24 + wExtra
  let failIdx : Nat := 26 + wExtra
  -- Prolog (idx 0..3)
  let b := b.emitArm64Word (encodeStp64Pre xWin0 xWin1 31#5 (BitVec.ofInt 7 (-2)))
  let b := b.emitArm64Word (encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2)))
  let b := b.emitArm64Word (encodeMovReg64 xWin0 xTmp1)   -- `xWin0 = vaddr`
  let b := b.emitArm64Word (encodeMovReg64 xWin1 xTmp2)   -- `xWin1 = span`
  -- 64-bit wrap guard (idx 4..7): if `span != 0`, check `vaddr + (span - 1)` does not overflow 64 bits
  let b := b.emitArm64Word (encodeCbz64 xWin1 4#19)
  let b := b.emitArm64Word (encodeSubImm64 xTmp3 xWin1 1#12)
  let b := b.emitArm64Word (encodeAddsReg64 31#5 xWin0 xTmp3)
  let b := b.emitArm64Word (encodeBcond Cond.cs (BitVec.ofInt 19 (Int.ofNat (failIdx - 7))))
  -- Load `ext_regions_ptr` (`+0x108`) & `ext_regions_count` (`+0x110`, `imm7 = 33`) (idx 8..11)
  let b := b.emitArm64Word (encodeLdp64Signed xCallDepth xFrameTop xCtx 33#7)
  let b := b.emitArm64Word (encodeCbz64 xFrameTop (BitVec.ofInt 19 (Int.ofNat (failIdx - 9))))
  let b := b.emitArm64Word (encodeCbz64 xCallDepth (BitVec.ofInt 19 (Int.ofNat (failIdx - 10))))
  let b := b.emitArm64Word (encodeAddReg64 xFrameTop xCallDepth xFrameTop 0#2 5#6) -- `end = ptr + cnt*32`
  -- Loop header (idx 12..20)
  let b := b.emitArm64Word (encodeCmpReg64 xCallDepth xFrameTop)
  let b := b.emitArm64Word (encodeBcond Cond.cs (BitVec.ofInt 19 (Int.ofNat (failIdx - 13))))
  let b := b.emitArm64Word (encodeLdp64Signed xTmp2 xTmp3 xCallDepth 0#7)          -- `vm_addr, len`
  let b := b.emitArm64Word (encodeSubsReg64 xTmp1 xWin0 xTmp2)                     -- `off = vaddr - vm_addr`
  let b := b.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (nextIdx - 16))))
  let b := b.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp1)                     -- `rem = len - off`
  let b := b.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (nextIdx - 18))))
  let b := b.emitArm64Word (encodeCmpReg64 xTmp3 xWin1)                            -- `rem >= span`
  let b := b.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (nextIdx - 20))))
  -- Writable & NOT COW check (idx 21..24 when `writable = true`): `(flags & 3) == 1`
  let b :=
    if writable then
      let b1 := b.emitArm64Word (encodeLdr32 xTmp3 xCallDepth 6#12)                -- `flags` at `+0x18`
      let b2 := b1.emitArm64Word (encodeUbfx64 xTmp3 xTmp3 0 2)                    -- `flags & 3`
      let b3 := b2.emitArm64Word (encCmpImm64 xTmp3 1#12)                       -- writable && !COW
      b3.emitArm64Word (encodeBcond Cond.ne 4#19)                                  -- skip hit -> `next`
    else b
  -- Hit (idx `21+wExtra .. 23+wExtra`): `xTmp1 := host_ptr + off`, jump to `ok` (+7 words)
  let b := b.emitArm64Word (encodeLdr64 xTmp2 xCallDepth 2#12)                     -- `host_ptr` at `+0x10`
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)
  let b := b.emitArm64Word (encodeB 7#26)
  -- `next` (idx `24+wExtra .. 25+wExtra`): `cur += 32; B loop`
  let b := b.emitArm64Word (encodeAddImm64 xCallDepth xCallDepth 32#12)
  let b := b.emitArm64Word (encodeB (BitVec.ofInt 26 (-(Int.ofNat (13 + wExtra)))))
  -- `fail` (idx `26+wExtra .. 29+wExtra`): `xTmp1 := 0; pop; RET`
  let b := b.emitArm64Word (encodeMovz64 xTmp1 0#16 0#2)
  let b := b.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 2#7)
  let b := b.emitArm64Word (encodeLdp64Post xWin0 xWin1 31#5 2#7)
  let b := b.emitArm64Word (encodeRet 30#5)
  -- `ok` (idx `30+wExtra .. 32+wExtra`): `pop; RET`
  let b := b.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 2#7)
  let b := b.emitArm64Word (encodeLdp64Post xWin0 xWin1 31#5 2#7)
  b.emitArm64Word (encodeRet 30#5)

@[simp] theorem emitArm64ResolveWindowExtHelper_size (b : CodeBuf) (writable : Bool) :
    (emitArm64ResolveWindowExtHelper b writable).bytes.size =
      b.bytes.size + 4 * measureArm64ResolveWindowExtWords writable := by
  cases writable <;> simp [emitArm64ResolveWindowExtHelper, measureArm64ResolveWindowExtWords]

/-! ## 2. Compact Shared `FaultDesc` & Pure-OOC Table Dispatchers (`2` Words Per Trap Site!) -/

/-- Emit a compact 2-word (or 3-word if `idx ≥ 65536`) island-local cold dispatch stub:
    `MOVZ xTmp1, #idx; B helperTarget`. Preserves `xTmp2` (`faultKind`) and `xTmp3` (`faultVaddr`)! -/
def emitArm64CompactIdxJump (b : CodeBuf) (idx : UInt32) (helperTarget : UInt32) : CodeBuf :=
  let b1 := emitMovImm64ToBuf b xTmp1 idx.toUInt64
  emitBToTarget b1 helperTarget

/-- Emit a compact 4-word (or 5-word if `idx ≥ 65536`) cold deopt dispatch stub preserving `x30`:
    `STP x30, xzr, [SP, #-16]!; MOVZ xTmp1, #idx; BL helperColdDeoptStep; LDP x30, xzr, [SP], #16`. -/
def emitArm64CompactDeoptStub (b : CodeBuf) (idx : UInt32)
    (helperDeoptTarget : UInt32) : CodeBuf :=
  let b0 := b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
  let b1 := emitMovImm64ToBuf b0 xTmp1 idx.toUInt64
  let b2 := emitBlToTarget b1 helperDeoptTarget
  let b3 := b2.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  b3

/-- Emit shared 22-word `FaultDesc` table dispatcher (`helperFaultTable`), placed immediately
    before `.fault_table` so `ADR xWin0, faultTableTarget` is always `< 100 bytes`.
    - Input: `xTmp1 = faultIdx`; for `accessViolation` (`exitCode = 3`), `xTmp2 = runtime faultKind`,
      `xTmp3 = runtime faultVaddr`. -/
def emitArm64FaultTableHelper (b : CodeBuf) (faultTableTarget epCommonTarget : UInt32) : CodeBuf :=
  let b := emitFixupWord b (encAdr xWin0 0#21) faultTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 3#6)   -- `&faultTable[faultIdx]`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 0#12)               -- `haltPc : u32`
  let b := b.emitArm64Word (encodeStr64 xWin1 xCtx 24#12)               -- `ctx->halt_pc` (`+0xC0`)
  let b := b.emitArm64Word (encodeLdrh xWin1 xWin0 2#12)                -- `cuRefund : u16` (`+4`)
  let b := b.emitArm64Word (encodeAddReg64 xCu xCu xWin1)               -- `xCu += cuRefund`
  let b := b.emitArm64Word (encodeLdrb xTmp1 xWin0 6#12)                -- `exitCode : u8` (`+6`)
  let b := b.emitArm64Word (encodeLdrb xWin1 xWin0 7#12)                -- `auxInfo : u8` (`+7`)
  -- If `exitCode == 7` (`syscallAbort`), `ctx->exit_code` was already set by syscall callback!
  let b := b.emitArm64Word (encCmpImm64 xTmp1 7#12)
  let b := b.emitArm64Word (encodeBcond Cond.eq 2#19)
  let b := b.emitArm64Word (encodeStr32 xTmp1 xCtx 24#12)               -- `ctx->exit_code` (`+0x60`)
  -- If `exitCode == 3` (`accessViolation`), store `fault_vaddr`/`fault_len`/`fault_kind`
  let b := b.emitArm64Word (encCmpImm64 xTmp1 3#12)
  let b := b.emitArm64Word (encodeBcond Cond.ne 6#19)
  let b := b.emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)               -- `ctx->fault_vaddr` (`+0xF8`)
  let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 0 4)               -- `faultLen = auxInfo & 0xF`
  let b := b.emitArm64Word (encodeStr32 xWin1 xCtx 64#12)               -- `ctx->fault_len` (`+0x100`)
  let b := b.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)               -- `ctx->fault_kind` (`+0x104`)
  let b := emitBToTarget b epCommonTarget
  -- Non-AV: if `(auxInfo >>> 4) != 0`, write `ctx->fault_kind`
  let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 4 4)
  let b := b.emitArm64Word (encodeCbz64 xWin1 2#19)
  let b := b.emitArm64Word (encodeStr32 xWin1 xCtx 65#12)
  emitBToTarget b epCommonTarget

@[simp] theorem emitArm64FaultTableHelper_size (b : CodeBuf) (ft ep : UInt32) :
    (emitArm64FaultTableHelper b ft ep).bytes.size = b.bytes.size + 4 * 22 := by
  simp [emitArm64FaultTableHelper]

/-- Emit shared 11-word pure-OOC table dispatcher (`helperOocPure`), placed immediately before
    `.ooc_pure_table` (`(startPc : u32, blockMaxCu : u32)` 8 B/entry). -/
def emitArm64OocPureHelper (b : CodeBuf) (oocPureTableTarget epOocTarget : UInt32) : CodeBuf :=
  let b := emitFixupWord b (encAdr xWin0 0#21) oocPureTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 3#6)   -- `&oocPureTable[idx]`
  let b := b.emitArm64Word (encodeLdr32 xTmp2 xWin0 0#12)               -- `startPc`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 1#12)               -- `blockMaxCu`
  let b := b.emitArm64Word (encodeAddReg64 xCu xCu xWin1)               -- restore pre-block `xCu`
  let b := b.emitArm64Word (encCmpImm64 xCu 0#12)
  let b := b.emitArm64Word (encodeCsel64 xTmp1 xCu 31#5 Cond.gt)        -- `steps = max(0, xCu)`
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)           -- `haltPc = startPc + steps`
  let b := b.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)               -- `ctx->halt_pc` (`+0xC0`)
  let b := b.emitArm64Word (encodeCsel64 xCu 31#5 xCu Cond.gt)          -- `xCu' = min(0, xCu)`
  emitBToTarget b epOocTarget

@[simp] theorem emitArm64OocPureHelper_size (b : CodeBuf) (ot ep : UInt32) :
    (emitArm64OocPureHelper b ot ep).bytes.size = b.bytes.size + 4 * 11 := by
  simp [emitArm64OocPureHelper]

/-! ## 3. Shared Compact ARMv8-A Cold `ColdOp64` Bytecode Stepper (`helperColdStep`) -/

/-- Entry stubs for `helperColdOocStep` (placed right before `.ooc_step_table`, 12 B/entry)
    and `helperColdDeoptStep` (placed right before `.deopt_step_table`, 12 B/entry). -/
def emitArm64ColdOocEntry (b : CodeBuf) (oocStepTableTarget helperColdStepTarget : UInt32) : CodeBuf :=
  -- `xTmp1 = idx`; entry at `&tbl + idx * 12 = (poolByteOff : u32, startPc : u32, blockMaxCu : u32)`
  let b := emitFixupWord b (encAdr xWin0 0#21) oocStepTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp1 xTmp1 0#2 1#6)   -- `idx * 3`
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 2#6)   -- `&tbl + idx * 12`
  let b := b.emitArm64Word (encodeLdr32 xTmp1 xWin0 0#12)               -- `poolByteOff`
  let b := b.emitArm64Word (encodeLdr32 xTmp2 xWin0 1#12)               -- `startPc`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 2#12)               -- `blockMaxCu`
  let b := b.emitArm64Word (encodeAddReg64 xCu xCu xWin1)               -- refund `blockMaxCu`
  let b := b.emitArm64Word (encodeMovz64 xTmp3 0#16 0#2)                -- `mode = 0 (OOC)`
  emitBToTarget b helperColdStepTarget

def emitArm64ColdDeoptEntry (b : CodeBuf) (deoptStepTableTarget helperColdStepTarget : UInt32) : CodeBuf :=
  -- `xTmp1 = idx`; entry at `&tbl + idx * 12 = (poolByteOff : u32, startPc : u32, cuRefundBase : u32)`
  let b := emitFixupWord b (encAdr xWin0 0#21) deoptStepTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp1 xTmp1 0#2 1#6)   -- `idx * 3`
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 2#6)   -- `&tbl + idx * 12`
  let b := b.emitArm64Word (encodeLdr32 xTmp1 xWin0 0#12)               -- `poolByteOff`
  let b := b.emitArm64Word (encodeLdr32 xTmp2 xWin0 1#12)               -- `startPc`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 2#12)               -- `cuRefundBase`
  let b := b.emitArm64Word (encodeMovz64 xTmp3 1#16 0#2)                -- `mode = 1 (DEOPT)`
  emitBToTarget b helperColdStepTarget

/-- Entry stub for `helperColdMid` (entered via `BLR xTmp1` or `BR xTmp1` with
    `xWin0 = poolByteOff`, `xWin1 = startPc`, `x30 = callerRetIp`).
    Enters `helperColdStep` in `mode = 2` (`MIDBLOCK`) with `refundRem = 0`. -/
def emitArm64ColdMidEntry (b : CodeBuf) (helperColdStepTarget : UInt32) : CodeBuf :=
  let b := b.emitArm64Word (encodeMovReg64 xTmp1 xWin0)                 -- `poolByteOff`
  let b := b.emitArm64Word (encodeMovReg64 xTmp2 xWin1)                 -- `startPc`
  let b := b.emitArm64Word (encodeMovz64 xTmp3 2#16 0#2)                -- `mode = 2 (MIDBLOCK)`
  let b := b.emitArm64Word (encodeMovz64 xWin1 0#16 0#2)                -- `refundRem = 0`
  emitBToTarget b helperColdStepTarget

@[simp] theorem emitArm64ColdMidEntry_size (b : CodeBuf) (tgt : UInt32) :
    (emitArm64ColdMidEntry b tgt).bytes.size = b.bytes.size + 4 * 5 := by
  simp [emitArm64ColdMidEntry]

/-- Configuration enabling shared mid-block `callx` interpretation (`coldOpcEmpty .. coldOpcExit`)
    inside `emitArm64ColdStepperCore`. -/
structure Arm64ColdMidConfig where
  ver             : Version
  cfg             : AgaveConfig
  numSlots        : Nat
  hasSyscalls     : Bool
  helperResolvePc : UInt32
  helperCalleeRet : UInt32
  helperSyscall   : UInt32
  epOk            : UInt32
  epCallDepth     : UInt32
  epInvalidCall   : UInt32
  epOverrun       : UInt32
  epSyscallAbort  : UInt32
  deriving Inhabited

private def emitArm64ColdCase (st : CodeBuf × Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (doneLbl : UInt32) : CodeBuf × Array UInt32 :=
  let (bIn, oIn) := st
  let nextLbl : UInt32 := oIn.size.toUInt32
  let o1 := oIn.push 0
  let b1 := bIn.emitArm64Word (encCmpImm64 xTmp2 (BitVec.ofNat 12 tag.toNat))
  let b2 := emitBcondToTarget b1 Cond.ne nextLbl true
  let b3 := body b2
  let b4 := emitBToTarget b3 doneLbl
  let o2 := o1.set! nextLbl.toNat b4.bytes.size.toUInt32
  (b4, o2)

private def emitArm64ReloadGuestRegs (b : CodeBuf) : CodeBuf :=
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 0) (gprOf 1) xCtx 0#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 2) (gprOf 3) xCtx 2#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 4) (gprOf 5) xCtx 4#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 6) (gprOf 7) xCtx 6#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 8) (gprOf 9) xCtx 8#7)
  b.emitArm64Word (encodeLdr64 (gprOf 10) xCtx 10#12)

private def emitArm64ColdAlu64Cases (st : CodeBuf × Array UInt32)
    (lblStoreNext1 lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let st := emitArm64ColdCase st coldOpcAdd64    (fun b => b.emitArm64Word (encodeAddReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSub64    (fun b => b.emitArm64Word (encodeSubReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSub64Rev (fun b => b.emitArm64Word (encodeSubReg64 10#5 11#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMul64    (fun b => b.emitArm64Word (encodeMul64 10#5 10#5 11#5))    lblStoreNext1
  let st := emitArm64ColdCase st coldOpcDiv64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    b.emitArm64Word (encodeUdiv64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcDiv64Zext (fun b =>
    let b := emitCbzToTarget b 9#5 lblTrapDivZ true
    b.emitArm64Word (encodeUdiv64 10#5 10#5 9#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcOr64     (fun b => b.emitArm64Word (encodeOrrReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcAnd64    (fun b => b.emitArm64Word (encodeAndReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcLsh64    (fun b => b.emitArm64Word (encodeLslv64 10#5 10#5 11#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcRsh64    (fun b => b.emitArm64Word (encodeLsrv64 10#5 10#5 11#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcNeg64    (fun b => b.emitArm64Word (encodeNeg64 10#5 10#5))         lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMod64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeUdiv64 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub64 10#5 xTmp1 11#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMod64Zext (fun b =>
    let b := emitCbzToTarget b 9#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeUdiv64 xTmp1 10#5 9#5)
    b.emitArm64Word (encodeMsub64 10#5 xTmp1 9#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcXor64    (fun b => b.emitArm64Word (encodeEorReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMov64    (fun b => b.emitArm64Word (encodeMovReg64 10#5 11#5))      lblStoreNext1
  let st := emitArm64ColdCase st coldOpcArsh64   (fun b => b.emitArm64Word (encodeAsrv64 10#5 10#5 11#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSdiv64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm64 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)
    let b := b.emitArm64Word (encodeCmpReg64 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    b.emitArm64Word (encodeSdiv64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSmod64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm64 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)
    let b := b.emitArm64Word (encodeCmpReg64 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    let b := b.emitArm64Word (encodeSdiv64 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub64 10#5 xTmp1 11#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcHor64 (fun b =>
    let b := b.emitArm64Word (encodeLslImm64 xTmp1 9#5 32)
    b.emitArm64Word (encodeOrrReg64 10#5 10#5 xTmp1)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcUhmul64 (fun b =>
    let b := b.emitArm64Word (encodeUbfx64 xTmp1 5#5 7 1)
    let b := b.emitArm64Word (encCmpImm64 xTmp1 0#12)
    let b := b.emitArm64Word (encodeCsel64 11#5 9#5 11#5 Cond.eq)
    b.emitArm64Word (encodeUmulh64 10#5 10#5 11#5)) lblStoreNext1
  emitArm64ColdCase st coldOpcShmul64 (fun b => b.emitArm64Word (encodeSmulh64 10#5 10#5 11#5)) lblStoreNext1

private def emitArm64ColdAlu32Cases (st : CodeBuf × Array UInt32)
    (lblAlu32Fin lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let st := emitArm64ColdCase st coldOpcAdd32    (fun b => b.emitArm64Word (encodeAddReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcSub32    (fun b => b.emitArm64Word (encodeSubReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcSub32Rev (fun b => b.emitArm64Word (encodeSubReg32 10#5 11#5 10#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcMul32    (fun b => b.emitArm64Word (encodeMul32 10#5 10#5 11#5))    lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcDiv32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    b.emitArm64Word (encodeUdiv32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcOr32     (fun b => b.emitArm64Word (encodeOrrReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcAnd32    (fun b => b.emitArm64Word (encodeAndReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcLsh32    (fun b => b.emitArm64Word (encodeLslv32 10#5 10#5 11#5))   lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcRsh32    (fun b => b.emitArm64Word (encodeLsrv32 10#5 10#5 11#5))   lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcNeg32    (fun b => b.emitArm64Word (encodeSubReg32 10#5 31#5 10#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcMod32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    let b := b.emitArm64Word (encodeUdiv32 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub32 10#5 xTmp1 11#5 10#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcXor32    (fun b => b.emitArm64Word (encodeEorReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcMov32    (fun b => b.emitArm64Word (encodeMovReg32 10#5 11#5))      lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcArsh32   (fun b => b.emitArm64Word (encodeAsrv32 10#5 10#5 11#5))   lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcSdiv32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm32 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
    let b := b.emitArm64Word (encodeCmpReg32 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    b.emitArm64Word (encodeSdiv32 10#5 10#5 11#5)) lblAlu32Fin
  emitArm64ColdCase st coldOpcSmod32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm32 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
    let b := b.emitArm64Word (encodeCmpReg32 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    let b := b.emitArm64Word (encodeSdiv32 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub32 10#5 xTmp1 11#5 10#5)) lblAlu32Fin

private def emitArm64ColdMemAndEndianCases (st : CodeBuf × Array UInt32)
    (lblLoop lblStoreNext1 lblNext1 lblTrapAv helperLoadSlow helperStoreSlow : UInt32) :
    CodeBuf × Array UInt32 :=
  -- Architectural 1-CU no-op (`0x1E`: `.nop 1` / `.checkedWindow`, `curPc += 1`)
  let st := emitArm64ColdCase st coldOpcNop (fun b => b) lblNext1
  -- LDDW literals occupy the next dictionary word, with no second token.
  let st := emitArm64ColdCase st coldOpcLddw (fun b =>
    let b := b.emitArm64Word (encodeLdr64 10#5 xTmp3 1#12)
    let b := b.emitArm64Word (encodeAddReg64 xTmp1 xCtx 6#5 0#2 3#6)
    let b := b.emitArm64Word (encodeStr64 10#5 xTmp1 0#12)
    b.emitArm64Word (encodeAddImm64 2#5 2#5 2#12)) lblLoop
  -- Endian (`0x32 .. 0x37`)
  let st := emitArm64ColdCase st coldOpcLe16 (fun b => b.emitArm64Word (encodeUxth64 10#5 10#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcLe32 (fun b => b.emitArm64Word (encodeMovReg32 10#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcLe64 (fun b => b)                                          lblNext1
  let st := emitArm64ColdCase st coldOpcBe16 (fun b =>
    (b.emitArm64Word (encodeRev16_32 10#5 10#5)).emitArm64Word (encodeUxth64 10#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcBe32 (fun b => b.emitArm64Word (encodeRev32 10#5 10#5))    lblStoreNext1
  let st := emitArm64ColdCase st coldOpcBe64 (fun b => b.emitArm64Word (encodeRev64 10#5 10#5))    lblStoreNext1
  -- Memory Loads (`LDX`: `0x38 .. 0x3B`)
  let emitLdx (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitArm64ColdCase s tag (fun b =>
      let b := b.emitArm64Word (encodeAddReg64 xTmp1 xCtx 7#5 0#2 3#6)
      let b := b.emitArm64Word (encodeLdr64 xTmp1 xTmp1 0#12)
      let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp1 8#5)
      let b := b.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := b.emitArm64Word (encodeMovz64 9#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := emitBlToTarget b helperLoadSlow
      let b := emitCbzToTarget b xTmp1 lblTrapAv true
      b.emitArm64Word (encodeLoadWidth w 10#5 xTmp1 0#12)) lblStoreNext1
  let st := emitLdx st coldOpcLdx1 .b1
  let st := emitLdx st coldOpcLdx2 .b2
  let st := emitLdx st coldOpcLdx4 .b4
  let st := emitLdx st coldOpcLdx8 .b8
  -- Memory Stores (`STX`/`STImm`: `0x3C .. 0x3F`, value already in `x11`)
  let emitSt (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitArm64ColdCase s tag (fun b =>
      let b := b.emitArm64Word (encodeAddReg64 xTmp1 10#5 8#5)
      let b := b.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := b.emitArm64Word (encodeMovz64 9#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := emitBlToTarget b helperStoreSlow
      let b := emitCbzToTarget b xTmp1 lblTrapAv true
      b.emitArm64Word (encodeStoreWidth w 11#5 xTmp1 0#12)) lblNext1
  let st := emitSt st coldOpcSt1 .b1
  let st := emitSt st coldOpcSt2 .b2
  let st := emitSt st coldOpcSt4 .b4
  emitSt st coldOpcSt8 .b8

/-- Recompute `xFrameTop := stack_ptr + (r10 - 0x200000000)` using ONLY `xTmp2`/`xTmp3`
    (preserving `xTmp1`, `xWin0`, and `xWin1`). -/
private def emitArm64RefreshFrameTop (fixed : Bool) (b : CodeBuf) : CodeBuf :=
  let b := b.emitArm64Word (encodeLdr64 xTmp2 xCtx 15#12)
  let b := b.emitArm64Word (encodeMovz64 xTmp3 2#16 2#2)
  let b := b.emitArm64Word (encodeSubReg64 xTmp3 (gprOf 10) xTmp3)
  biasFrame (b.emitArm64Word (encodeAddReg64 xFrameTop xTmp2 xTmp3)) fixed

/-- Push uniform 64-byte callee-pop frame + bump `xCallDepth`/`r10`/`xFrameTop` (after depth check
    already passed), preserving `xTmp1`, `xWin0`, and `xWin1`. -/
private def emitArm64MidCallPush (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) : CodeBuf :=
  let b := b.emitArm64Word (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-8)))
  let b := b.emitArm64Word (encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 2#7)
  let b := b.emitArm64Word (encodeStp64Signed (gprOf 10) xFrameTop 31#5 4#7)
  let b := b.emitArm64Word (encodeStp64Signed 30#5 31#5 31#5 6#7)
  let b := b.emitArm64Word (encodeAddImm64 xCallDepth xCallDepth 1#12)
  let bump :=
    if ver.manualStackFrameBump then 0
    else if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize
    else cfg.stackFrameSize
  if bump == 0 then b
  else if bump < 4096 then
    let imm := BitVec.ofNat 12 bump
    (b.emitArm64Word (encodeAddImm64 (gprOf 10) (gprOf 10) imm)).emitArm64Word
      (encodeAddImm64 xFrameTop xFrameTop imm)
  else if bump % 4096 == 0 && bump / 4096 < 4096 then
    let imm := BitVec.ofNat 12 (bump / 4096)
    (b.emitArm64Word (encodeAddImm64 (gprOf 10) (gprOf 10) imm 1#1)).emitArm64Word
      (encodeAddImm64 xFrameTop xFrameTop imm 1#1)
  else
    let b := emitMovImm64ToBuf b xTmp2 (UInt64.ofNat bump)
    let b := b.emitArm64Word (encodeAddReg64 (gprOf 10) (gprOf 10) xTmp2)
    b.emitArm64Word (encodeAddReg64 xFrameTop xFrameTop xTmp2)

private def emitArm64ColdJccDispatch (st : CodeBuf × Array UInt32) (is32 : Bool)
    (lblTaken lblNotTaken : UInt32) : CodeBuf × Array UInt32 :=
  let (b, o) := st
  -- `xTmp1 := if isReg (x5 & 0x80) then x9 (immU32) else x7 (src nibble)`
  let b := b.emitArm64Word (encodeUbfx64 xTmp2 5#5 7 1)
  let b := b.emitArm64Word (encCmpImm64 xTmp2 0#12)
  let b := b.emitArm64Word (encodeCsel64 xTmp1 9#5 7#5 Cond.ne)
  -- `.set` (`3`): `TST x10/w10, x11/w11; B.NE lblTaken`
  let notSetLbl : UInt32 := o.size.toUInt32
  let o := o.push 0
  let b := b.emitArm64Word (encCmpImm64 xTmp1 3#12)
  let b := emitBcondToTarget b Cond.ne notSetLbl true
  let b := b.emitArm64Word (if is32 then encodeTstReg32 10#5 11#5 else encodeTstReg64 10#5 11#5)
  let b := emitBcondToTarget b Cond.ne lblTaken true
  let b := emitBToTarget b lblNotTaken
  let o := o.set! notSetLbl.toNat b.bytes.size.toUInt32
  let conds : List (UInt8 × BitVec 4) := [
    (0, Cond.eq), (1, Cond.hi), (2, Cond.cs), (4, Cond.ne), (5, Cond.gt),
    (6, Cond.ge), (7, Cond.cc), (8, Cond.ls), (9, Cond.lt), (10, Cond.le)
  ]
  let (bFin, oFin) := conds.foldl (fun (bCur, oCur) (code, armCond) =>
    let nextLbl : UInt32 := oCur.size.toUInt32
    let o1 := oCur.push 0
    let b1 := bCur.emitArm64Word (encCmpImm64 xTmp1 (BitVec.ofNat 12 code.toNat))
    let b2 := emitBcondToTarget b1 Cond.ne nextLbl true
    let b3 := b2.emitArm64Word (if is32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5)
    let b4 := emitBcondToTarget b3 armCond lblTaken true
    let b5 := emitBToTarget b4 lblNotTaken
    (b5, o1.set! nextLbl.toNat b5.bytes.size.toUInt32)) (b, o)
  (emitBToTarget bFin lblNotTaken, oFin)

private def emitArm64ColdMidCases (st : CodeBuf × Array UInt32) (mc : Arm64ColdMidConfig)
    (lblMidTaken lblMidNotTaken lblMidDoCall lblHotDispatchPc lblMidExitTop lblMidSysAbort
     lblTrapEmpty lblTrapCallDepth lblTrapInvalidCall : UInt32) : CodeBuf × Array UInt32 :=
  let maxDepth := if mc.cfg.maxCallDepth == 0 then 0 else mc.cfg.maxCallDepth - 1
  let emitDepthCheck (b : CodeBuf) : CodeBuf :=
    let b1 :=
      if maxDepth < 4096 then
        b.emitArm64Word (encCmpImm64 xCallDepth (BitVec.ofNat 12 maxDepth))
      else
        (emitMovImm64ToBuf b xTmp1 (UInt64.ofNat maxDepth)).emitArm64Word
          (encodeCmpReg64 xCallDepth xTmp1)
    emitBcondToTarget b1 Cond.cs lblTrapCallDepth true
  -- `coldOpcEmpty` (`0x16`)
  let st := emitArm64ColdCase st coldOpcEmpty (fun b => b) lblTrapEmpty
  -- `coldOpcJa` (`0x17`)
  let st := emitArm64ColdCase st coldOpcJa (fun b => b) lblMidTaken
  -- `coldOpcJcc64` (`0x18`)
  let (b, o) := st
  let nextJcc64 : UInt32 := o.size.toUInt32; let o := o.push 0
  let b := b.emitArm64Word (encCmpImm64 xTmp2 (BitVec.ofNat 12 coldOpcJcc64.toNat))
  let b := emitBcondToTarget b Cond.ne nextJcc64 true
  let (b, o) := emitArm64ColdJccDispatch (b, o) false lblMidTaken lblMidNotTaken
  let o := o.set! nextJcc64.toNat b.bytes.size.toUInt32
  -- `coldOpcJcc32` (`0x19`)
  let nextJcc32 : UInt32 := o.size.toUInt32; let o := o.push 0
  let b := b.emitArm64Word (encCmpImm64 xTmp2 (BitVec.ofNat 12 coldOpcJcc32.toNat))
  let b := emitBcondToTarget b Cond.ne nextJcc32 true
  let (b, o) := emitArm64ColdJccDispatch (b, o) true lblMidTaken lblMidNotTaken
  let o := o.set! nextJcc32.toNat b.bytes.size.toUInt32
  let st := (b, o)
  -- `coldOpcCallImm` (`0x1A`): `x9 = tgtPc`
  let st := emitArm64ColdCase st coldOpcCallImm (fun b =>
    let b := emitMovImm64ToBuf b xTmp1 (UInt64.ofNat mc.numSlots)
    let b := b.emitArm64Word (encodeCmpReg64 9#5 xTmp1)
    let b := emitBcondToTarget b Cond.cs lblTrapEmpty true
    let b := emitDepthCheck b
    let b := b.emitArm64Word (encodeAddImm64 xWin0 2#5 1#12)
    let b := b.emitArm64Word (encodeMovReg64 xWin1 9#5)
    let b := b.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let b := emitArm64ReloadGuestRegs b
    emitArm64RefreshFrameTop (fixedFrame4K mc.ver mc.cfg) b) lblMidDoCall
  -- `coldOpcCallSys` (`0x1B`): `x9 = syscallHash`, `x2 = callPc`
  let st :=
    if mc.hasSyscalls then
      emitArm64ColdCase st coldOpcCallSys (fun b =>
        let b := b.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
        let b := b.emitArm64Word (encodeStp64Pre 30#5 2#5 31#5 (BitVec.ofInt 7 (-2)))
        let b := b.emitArm64Word (encodeMovReg64 xTmp1 9#5)
        let b := emitArm64ReloadGuestRegs b
        let b := emitBlToTarget b mc.helperSyscall
        let b := b.emitArm64Word (encodeLdp64Post 30#5 xTmp2 31#5 2#7)
        let b := emitCbnzToTarget b xTmp1 lblMidSysAbort true
        b.emitArm64Word (encodeAddImm64 xTmp1 xTmp2 1#12)) lblHotDispatchPc
    else st
  -- `coldOpcCallReg` (`0x1C`): check `callDepth` FIRST, then `vaddr >= textVaddr`, truncating `/ 8`!
  let st := emitArm64ColdCase st coldOpcCallReg (fun b =>
    let b := emitDepthCheck b
    let b := emitMovImm64ToBuf b xTmp1 mc.cfg.textVaddr
    let b := b.emitArm64Word (encodeSubsReg64 xTmp1 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.cc lblTrapInvalidCall true
    let b := b.emitArm64Word (encodeLsrImm64 xTmp1 xTmp1 3#6)
    let b := emitMovImm64ToBuf b xTmp2 (UInt64.ofNat mc.numSlots)
    let b := b.emitArm64Word (encodeCmpReg64 xTmp1 xTmp2)
    let b := emitBcondToTarget b Cond.cs lblTrapInvalidCall true
    let b := b.emitArm64Word (encodeAddImm64 xWin0 2#5 1#12)
    let b := b.emitArm64Word (encodeMovReg64 xWin1 xTmp1)
    let b := b.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let b := emitArm64ReloadGuestRegs b
    emitArm64RefreshFrameTop (fixedFrame4K mc.ver mc.cfg) b) lblMidDoCall
  -- `coldOpcExit` (`0x1D`): if `xCallDepth == 0`, top-level `.ok`; else `helperCalleeRet`!
  let (b, o) := st
  let nextExit : UInt32 := o.size.toUInt32; let o := o.push 0
  let b := b.emitArm64Word (encCmpImm64 xTmp2 (BitVec.ofNat 12 coldOpcExit.toNat))
  let b := emitBcondToTarget b Cond.ne nextExit true
  let b := emitCbzToTarget b xCallDepth lblMidExitTop true
  let b := b.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let b := emitArm64ReloadGuestRegs b
  let b := emitBToTarget b mc.helperCalleeRet
  (b, o.set! nextExit.toNat b.bytes.size.toUInt32)

/-- Emit the shared ARMv8-A cold `ColdOp64` bytecode stepper (`helperColdStep`), placed immediately
    before `.cold_raw_pool` (`ADR` distance `< 3 KiB << 1 MiB`), using symbolic `CodeBuf` target IDs
    allocated in `targetOffs` (zero hand-counted branch offsets!). -/
def emitArm64ColdStepperCore (buf0 : CodeBuf) (targetOffs0 : Array UInt32)
    (coldPoolTarget helperLoadSlow helperStoreSlow epOoc epDiv epAv : UInt32)
    (midCfg? : Option Arm64ColdMidConfig := none) (dictBytes : Nat := 0) (fixed : Bool := false) :
    CodeBuf × Array UInt32 :=
  let allocT (o : Array UInt32) : UInt32 × Array UInt32 := (o.size.toUInt32, o.push 0)
  let (lblLoop, o)            := allocT targetOffs0
  let (lblSubCuDecode, o)     := allocT o
  let (lblDeoptCheck, o)      := allocT o
  let (lblDecode, o)          := allocT o
  let (lblRhsImm, o)          := allocT o
  let (lblDispatch, o)        := allocT o
  let (lblAlu32Fin, o)        := allocT o
  let (lblStoreNext1, o)      := allocT o
  let (lblNext1, o)           := allocT o
  let (lblDeoptDone, o)       := allocT o
  let (lblHaltOoc, o)         := allocT o
  let (lblTrapDivZ, o)        := allocT o
  let (lblTrapDivOvf, o)      := allocT o
  let (lblTrapDivCmn, o)      := allocT o
  let (lblTrapAv, o)          := allocT o
  let (lblMidJumpPc, o)       := allocT o
  let (lblMidTaken, o)        := allocT o
  let (lblMidNotTaken, o)     := allocT o
  let (lblMidDoCall, o)       := allocT o
  let (lblHotDispatchPc, o)   := allocT o
  let (lblMidExitTop, o)      := allocT o
  let (lblMidSysAbort, o)     := allocT o
  let (lblTrapEmpty, o)       := allocT o
  let (lblTrapCallDepth, o)   := allocT o
  let (lblTrapInvalidCall, o) := allocT o
  -- 1. Spill `r0..r10` into `ctx->regs[0..10]` and save `x30` on host stack.
  let buf := buf0.emitArm64Word (encodeStp64Signed (gprOf 0) (gprOf 1) xCtx 0#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 2) (gprOf 3) xCtx 2#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 4) (gprOf 5) xCtx 4#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 6) (gprOf 7) xCtx 6#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 8) (gprOf 9) xCtx 8#7)
  let buf := buf.emitArm64Word (encodeStr64 (gprOf 10) xCtx 10#12)
  let buf := buf.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
  -- 2. Initialize stepper state in `x1..x4` (`x1..x11` are preserved across helpers!).
  let buf := emitFixupWord buf (encAdr 1#5 0#21) coldPoolTarget fixupAdr21
  let buf := buf.emitArm64Word (encodeAddReg64 1#5 1#5 xTmp1)
  let buf := buf.emitArm64Word (encodeMovReg64 2#5 xTmp2)
  let buf := buf.emitArm64Word (encodeMovReg64 3#5 xTmp3)
  let buf := buf.emitArm64Word (encodeMovReg64 4#5 xWin1)
  -- MID receives a direct dictionary address. OOC/deopt receive an offset
  -- into the index stream immediately following the dictionary.
  let (lblWord, o) := allocT o
  let (lblIndex, o) := allocT o
  let (lblNext, o) := allocT o
  let buf := buf.emitArm64Word (encodeMovReg64 xTmp3 1#5)
  let buf := buf.emitArm64Word (encCmpImm64 3#5 2#12)
  let buf := emitBcondToTarget buf Cond.eq lblWord true
  let buf := emitMovImm64ToBuf buf xTmp1 dictBytes.toUInt64
  let buf := buf.emitArm64Word (encodeAddReg64 1#5 1#5 xTmp1)
  let o := o.set! lblLoop.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdrh xTmp1 1#5 0#12)
  let buf := buf.emitArm64Word (encodeAddImm64 1#5 1#5 2#12)
  let buf := buf.emitArm64Word (encodeMovz64 xTmp2 65535#16 0#2)
  let buf := buf.emitArm64Word (encodeCmpReg64 xTmp1 xTmp2)
  let buf := emitBcondToTarget buf Cond.ne lblIndex true
  let buf := buf.emitArm64Word (encodeLdr32 xTmp1 1#5 0#12)
  let buf := buf.emitArm64Word (encodeAddImm64 1#5 1#5 4#12)
  let o := o.set! lblIndex.toNat buf.bytes.size.toUInt32
  let buf := emitFixupWord buf (encAdr xTmp3 0#21) coldPoolTarget fixupAdr21
  let buf := buf.emitArm64Word (encodeAddReg64 xTmp3 xTmp3 xTmp1 0#2 3#6)
  let o := o.set! lblWord.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdrb 5#5 xTmp3 0#12)
  let buf := buf.emitArm64Word (encCmpImm64 3#5 1#12)
  let buf := emitBcondToTarget buf Cond.eq lblDeoptCheck true                -- `mode == 1 => DEOPT`
  -- `OOC` (`mode == 0`) or `MIDBLOCK` (`mode == 2`): check `xCu ≤ 0` FIRST!
  let buf := buf.emitArm64Word (encCmpImm64 xCu 0#12)
  let buf := emitBcondToTarget buf Cond.le lblHaltOoc true
  let buf := emitCbnzToTarget buf 5#5 lblSubCuDecode true
  -- `rawOpc == 0` (`END`) and `xCu > 0`: a metered run goes back to its caller with the units that are left.
  let buf :=
    match midCfg? with
    | none => emitBToTarget buf lblDeoptDone
    | some _ =>
      let b1 := emitCbzToTarget buf 3#5 lblDeoptDone true
      emitBToTarget b1 lblMidJumpPc
  let o := o.set! lblSubCuDecode.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeSubImm64 xCu xCu 1#12)
  let buf := emitBToTarget buf lblDecode
  -- DEOPT mode (`mode == 1`): stop on `END (0)`, else decrement `refundRem`
  let o := o.set! lblDeoptCheck.toNat buf.bytes.size.toUInt32
  let buf := emitCbzToTarget buf 5#5 lblDeoptDone true
  let buf := buf.emitArm64Word (encodeSubImm64 4#5 4#5 1#12)
  -- 4. Decode `ColdOp64` header at `[xTmp3]` (`x6=dst, x7=src, x8=sext16(off), x9=immU32, x10=regs[dst], x11=rhs`)
  let o := o.set! lblDecode.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdrb xTmp1 xTmp3 1#12)
  let buf := buf.emitArm64Word (encodeUbfx64 6#5 xTmp1 0 4)
  let buf := buf.emitArm64Word (encodeUbfx64 7#5 xTmp1 4 4)
  let buf := buf.emitArm64Word (encodeLdrh 8#5 xTmp3 1#12)
  let buf := buf.emitArm64Word (encodeSxth64 8#5 8#5)
  let buf := buf.emitArm64Word (encodeLdr32 9#5 xTmp3 1#12)
  let buf := buf.emitArm64Word (encodeAddReg64 xTmp1 xCtx 6#5 0#2 3#6)
  let buf := buf.emitArm64Word (encodeLdr64 10#5 xTmp1 0#12)
  let buf := buf.emitArm64Word (encodeUbfx64 xTmp1 5#5 7 1)
  let buf := emitCbzToTarget buf xTmp1 lblRhsImm true
  let buf := buf.emitArm64Word (encodeAddReg64 xTmp1 xCtx 7#5 0#2 3#6)
  let buf := buf.emitArm64Word (encodeLdr64 11#5 xTmp1 0#12)
  let buf := emitBToTarget buf lblDispatch
  let o := o.set! lblRhsImm.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeSxtw 11#5 9#5)
  -- 5. Dispatch on canonical 6-bit tag `xTmp2 = rawOpc & 0x3F`
  let o := o.set! lblDispatch.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeUbfx64 xTmp2 5#5 0 6)
  let st := emitArm64ColdAlu64Cases (buf, o) lblStoreNext1 lblTrapDivZ lblTrapDivOvf
  let st := emitArm64ColdAlu32Cases st lblAlu32Fin lblTrapDivZ lblTrapDivOvf
  let st := emitArm64ColdMemAndEndianCases st lblNext lblStoreNext1 lblNext1 lblTrapAv
    helperLoadSlow helperStoreSlow
  let (buf, o) :=
    match midCfg? with
    | none => st
    | some mc =>
      emitArm64ColdMidCases st mc lblMidTaken lblMidNotTaken lblMidDoCall lblHotDispatchPc
        lblMidExitTop lblMidSysAbort lblTrapEmpty lblTrapCallDepth lblTrapInvalidCall
  let buf := emitBToTarget buf lblHaltOoc
  -- 6. Shared ALU32 sign-extend + store-back + `curPc += 1` tail
  let o := o.set! lblAlu32Fin.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeUbfx64 xTmp1 5#5 6 1)
  let buf := buf.emitArm64Word (encodeCbz64 xTmp1 2#19)
  let buf := buf.emitArm64Word (encodeSxtw 10#5 10#5)
  let o := o.set! lblStoreNext1.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeAddReg64 xTmp1 xCtx 6#5 0#2 3#6)
  let buf := buf.emitArm64Word (encodeStr64 10#5 xTmp1 0#12)
  let o := o.set! lblNext1.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeAddImm64 2#5 2#5 1#12)
  let o := o.set! lblNext.toNat buf.bytes.size.toUInt32
  let buf := if midCfg?.isSome then
      let b := buf.emitArm64Word (encCmpImm64 3#5 2#12)
      emitBcondToTarget b Cond.eq lblMidJumpPc true
    else buf
  let buf := emitBToTarget buf lblLoop
  -- 7. Clean DEOPT return (`lblDeoptDone`): pop `x30`, reload `r0..r10`, refresh `xFrameTop`, `RET`!
  let o := o.set! lblDeoptDone.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := emitArm64RefreshFrameTop fixed buf
  let buf := buf.emitArm64Word (encodeRet 30#5)
  -- 8. OOC halt (`lblHaltOoc`): pop `x30`, `ctx->halt_pc := curPc`, reload `r0..r10`, `B epOoc`
  let o := o.set! lblHaltOoc.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := emitBToTarget buf epOoc
  -- 9. Division trap (`lblTrapDivZ` / `lblTrapDivOvf`): refund `x4` ONLY in DEOPT (`mode == 1`)!
  let o := o.set! lblTrapDivZ.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindDivByZero.toNat) 0#2)
  let buf := emitBToTarget buf lblTrapDivCmn
  let o := o.set! lblTrapDivOvf.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindDivOverflow.toNat) 0#2)
  let o := o.set! lblTrapDivCmn.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := buf.emitArm64Word (encCmpImm64 3#5 1#12)
  let buf := buf.emitArm64Word (encodeBcond Cond.ne 2#19)
  let buf := buf.emitArm64Word (encodeAddReg64 xCu xCu 4#5)
  let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
  let buf := buf.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := emitBToTarget buf epDiv
  -- 10. AccessViolation trap (`lblTrapAv`): `xTmp3 = fault_vaddr`, `xTmp2 = fault_kind`, `x9 = fault_len`
  let o := o.set! lblTrapAv.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := buf.emitArm64Word (encCmpImm64 3#5 1#12)
  let buf := buf.emitArm64Word (encodeBcond Cond.ne 2#19)
  let buf := buf.emitArm64Word (encodeAddReg64 xCu xCu 4#5)
  let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
  let buf := buf.emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)
  let buf := buf.emitArm64Word (encodeStr32 9#5 xCtx 64#12)
  let buf := buf.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := emitBToTarget buf epAv
  -- 11. Shared MIDBLOCK continuation, call, exit, and trap tails (emitted ONLY when `hasCallReg = true`!)
  match midCfg? with
  | none => (buf, o)
  | some mc =>
    -- `lblMidTaken`: `x2 := curPc + 1 + sext16(off)`
    let o := o.set! lblMidTaken.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeAddImm64 2#5 2#5 1#12)
    let buf := buf.emitArm64Word (encodeAddReg64 2#5 2#5 8#5)
    let buf := emitBToTarget buf lblMidJumpPc
    -- `lblMidNotTaken`: `x2 := curPc + 1`
    let o := o.set! lblMidNotTaken.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeAddImm64 2#5 2#5 1#12)
    -- `lblMidJumpPc` (regs spilled in `ctx`, `[SP] = callerRetIp`, `x2 = targetPc`):
    let o := o.set! lblMidJumpPc.toNat buf.bytes.size.toUInt32
    let (lblMidJumpInB, o) := allocT o
    let (lblMidJumpHot, o) := allocT o
    let buf := emitMovImm64ToBuf buf xTmp1 (UInt64.ofNat mc.numSlots)
    let buf := buf.emitArm64Word (encodeCmpReg64 2#5 xTmp1)
    let buf := emitBcondToTarget buf Cond.cc lblMidJumpInB true
    let buf := buf.emitArm64Word (encCmpImm64 xCu 0#12)
    let buf := emitBcondToTarget buf Cond.le lblHaltOoc true
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := emitArm64ReloadGuestRegs buf
    let buf := emitBToTarget buf mc.epOverrun
    let o := o.set! lblMidJumpInB.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeMovReg64 xTmp1 2#5)
    let buf := emitBlToTarget buf mc.helperResolvePc
    let buf := emitCbzToTarget buf xTmp2 lblMidJumpHot true
    -- Cold-to-cold jump: stay inside `helperColdStep` (`ADR` distance `< 3 KiB << 1 MiB`)!
    let buf := emitFixupWord buf (encAdr xTmp3 0#21) coldPoolTarget fixupAdr21
    let buf := buf.emitArm64Word (encodeAddReg64 xTmp3 xTmp3 xWin0)
    let buf := emitBToTarget buf lblWord
    -- Hot `.directLeader` jump (`xTmp1 = hotBlockAddr`): pop `x30`, reload regs & `xFrameTop`, `BR xTmp1`!
    let o := o.set! lblMidJumpHot.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := emitArm64ReloadGuestRegs buf
    let buf := emitArm64RefreshFrameTop fixed buf
    let buf := buf.emitArm64Word (encodeBr xTmp1)
    -- `lblMidDoCall` (guest regs live, `x30 = callerRetIp`, `xWin0 = retPc`, `xWin1 = tgtPc`):
    let o := o.set! lblMidDoCall.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeStp64Pre 30#5 xWin0 31#5 (BitVec.ofInt 7 (-2)))
    let buf := buf.emitArm64Word (encodeMovReg64 xTmp1 xWin1)
    let buf := emitBlToTarget buf mc.helperResolvePc
    let buf := emitArm64MidCallPush buf mc.ver mc.cfg
    let buf := buf.emitArm64Word (encodeBlr xTmp1)
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 xTmp1 31#5 2#7)
    -- `lblHotDispatchPc` (guest regs live, `x30 = callerRetIp`, `xTmp1 = targetPc`):
    let o := o.set! lblHotDispatchPc.toNat buf.bytes.size.toUInt32
    let (lblHotDispInB, o) := allocT o
    let (lblHotDispOoc, o) := allocT o
    let buf := emitMovImm64ToBuf buf xTmp2 (UInt64.ofNat mc.numSlots)
    let buf := buf.emitArm64Word (encodeCmpReg64 xTmp1 xTmp2)
    let buf := emitBcondToTarget buf Cond.cc lblHotDispInB true
    let buf := buf.emitArm64Word (encCmpImm64 xCu 0#12)
    let buf := emitBcondToTarget buf Cond.le lblHotDispOoc true
    -- The overrun entry charges the unit and stores the halt pc.
    let buf := emitBToTarget buf mc.epOverrun
    let o := o.set! lblHotDispOoc.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)
    let buf := emitBToTarget buf epOoc
    let o := o.set! lblHotDispInB.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))
    let buf := emitBlToTarget buf mc.helperResolvePc
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := buf.emitArm64Word (encodeBr xTmp1)
    -- `lblMidExitTop`: depth-0 clean `.ok` exit
    let o := o.set! lblMidExitTop.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
    let buf := emitArm64ReloadGuestRegs buf
    let buf := emitBToTarget buf mc.epOk
    -- `lblMidSysAbort`: `xTmp2 = callPc`
    let o := o.set! lblMidSysAbort.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeStr64 xTmp2 xCtx 24#12)
    let buf := emitBToTarget buf mc.epSyscallAbort
    -- `lblTrapEmpty`: `.empty` (LDDW 2nd slot) / unsupported (`invalidCallTarget`, `FAULT_UNSUPPORTED_INSN`)
    let o := o.set! lblTrapEmpty.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
    let buf := buf.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2)
    let buf := buf.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)
    let buf := emitArm64ReloadGuestRegs buf
    let buf := emitBToTarget buf mc.epInvalidCall
    -- `lblTrapCallDepth`: `callDepthExceeded` (`fault_kind = 0`)
    let o := o.set! lblTrapCallDepth.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
    let buf := buf.emitArm64Word (encodeStr32 31#5 xCtx 65#12)
    let buf := emitArm64ReloadGuestRegs buf
    let buf := emitBToTarget buf mc.epCallDepth
    -- `lblTrapInvalidCall`: `vaddr < textVaddr` or `tgt ≥ numSlots` (`invalidCallTarget`, `fault_kind = 0`)
    let o := o.set! lblTrapInvalidCall.toNat buf.bytes.size.toUInt32
    let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
    let buf := buf.emitArm64Word (encodeStr32 31#5 xCtx 65#12)
    let buf := emitArm64ReloadGuestRegs buf
    let buf := emitBToTarget buf mc.epInvalidCall
    (buf, o)

#trjitt_verify_axioms emitArm64GuessTry_size
#trjitt_verify_axioms emitArm64ExtSearch_size
#trjitt_verify_axioms emitArm64ExtFast_size
#trjitt_verify_axioms emitArm64ResolveWindowExtHelper_size
#trjitt_verify_axioms emitArm64FaultTableHelper_size
#trjitt_verify_axioms emitArm64OocPureHelper_size
#trjitt_verify_axioms emitArm64ColdMidEntry_size

end Trjitt.Backend.Arm64ColdStepper

namespace Trjitt.Backend.Arm64Emit

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Emit.Arm64Encoder
open Trjitt.Tactics.FrameSpec

/-- Exact closed-form word count of `emitSlowMemHelperToBuf`. -/
@[inline] def measureSlowMemHelperWords (ver : Version) (cfg : AgaveConfig) (isStore : Bool) : Nat :=
  let checkGap := cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096
  let stackProbeW := if checkGap then 17 else 10
  let roProbeW    := if isStore then 0 else 10
  let extLoopW    := if isStore then 33 else 26
  9 + stackProbeW + 20 + roProbeW + extLoopW + 11 + 35 + measureArm64InitRegionTablesWords ver cfg

/-- Emit shared slow-path memory lookup helper (`helperLoadSlow` / `helperStoreSlow`).
    - Inputs: `xTmp1 = vaddr`, `xTmp2 = len` (`1/2/4/8`, or slice length `< 2^32` for loads).
    - Outputs: on hit, `xTmp1 = hostPtr` (`!= 0`); on miss, `xTmp1 = 0`, `xTmp2 = faultKind` (`1/2/3`),
      `xTmp3 = vaddr`. Preserves ALL guest regs, `xWin0`/`xWin1`, `xCallDepth`, `xFrameTop`, `xCu`!
    - Supports all 4 standard regions, `v0` stack guard gaps (`fault_kind = 3`), `ext_regions`
      (`+0x108` ptr, `+0x110` count, 32B/entry: `vm_addr, len, host_ptr, flags, region_index`),
      `(isStore = false)` `TRJITT_EXT_REGION_LAZY_READ` (`1 << 3`) `FAULT_LOAD_AV` (`1`) host callbacks,
      AND `(isStore = true)` `TRJITT_EXT_REGION_COW` (`1 << 1`) & `TRJITT_EXT_REGION_GROWABLE`
      (`1 << 2`) `FAULT_STORE_AV` (`2`) host callbacks with `[roTbl, wrTbl]` table refresh and bounded retry! -/
def emitSlowMemHelperToBuf (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (isStore : Bool) : CodeBuf :=
  let checkGap := cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096
  let stackProbeW := if checkGap then 17 else 10
  let inputProbeW := 10
  let heapProbeW  := 10
  let roProbeW    := if isStore then 0 else 10
  let extLoopW    := if isStore then 33 else 26
  let failW       := 6
  let okW         := 4
  let tailBeforeOk := 1 + failW
  let toFailAvFromWrap := 1 + stackProbeW + inputProbeW + heapProbeW + roProbeW + extLoopW
  let b0Pre := (((b.emitArm64Word (encodeStp64Pre xWin0 xWin1 31#5 (BitVec.ofInt 7 (-2))))
                  |>.emitArm64Word (encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2))))
                  |>.emitArm64Word (encodeStp64Pre 21#5 22#5 31#5 (BitVec.ofInt 7 (-2))))
                  |>.emitArm64Word (encodeMovz64 21#5 0#16 0#2)
  let b0 := (b0Pre.emitArm64Word (encodeMovReg64 xWin0 xTmp1))   -- `xWin0 := vaddr`
             |>.emitArm64Word (encodeMovReg64 xWin1 xTmp2)       -- `xWin1 := len`
             -- 64-bit wrap guard: reject if `vaddr + (len - 1)` overflows 64 bits
             |>.emitArm64Word (encodeSubImm64 xTmp3 xWin1 1#12)
             |>.emitArm64Word (encodeAddsReg64 31#5 xWin0 xTmp3)
             |>.emitArm64Word (encodeBcond Cond.cs (BitVec.ofInt 19 (Int.ofNat toFailAvFromWrap)))
  let retryTopByteOff := b0.bytes.size
  let (stPair, inPair, hpPair) : BitVec 7 × BitVec 7 × BitVec 7 :=
    if isStore then (25#7, 29#7, 27#7) else (15#7, 19#7, 17#7)
  let toOkFromStack := inputProbeW + heapProbeW + roProbeW + extLoopW + tailBeforeOk
  let toOkFromInput := heapProbeW + roProbeW + extLoopW + tailBeforeOk
  let toOkFromHeap  := roProbeW + extLoopW + tailBeforeOk
  let toOkFromRo    := extLoopW + tailBeforeOk
  let emitFixedProbe (bIn : CodeBuf) (regHi : BitVec 16) (pair7 : BitVec 7) (toOk : Nat) : CodeBuf :=
    let b1 := bIn.emitArm64Word (encodeMovz64 xTmp1 regHi 2#2)
    let b2 := b1.emitArm64Word (encodeSubsReg64 xTmp1 xWin0 xTmp1)
    let b3 := b2.emitArm64Word (encodeBcond Cond.cc 8#19)
    let b4 := b3.emitArm64Word (encodeLdp64Signed xTmp2 xTmp3 xCtx pair7)
    let b5 := b4.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp1)
    let b6 := b5.emitArm64Word (encodeBcond Cond.cc 5#19)
    let b7 := b6.emitArm64Word (encodeCmpReg64 xTmp3 xWin1)
    let b8 := b7.emitArm64Word (encodeBcond Cond.cc 3#19)
    let b9 := b8.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)
    b9.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (toOk + 1))))
  let s1 :=
    let missSkip := if checkGap then 15 else 8
    let ba := b0.emitArm64Word (encodeMovz64 xTmp1 2#16 2#2)
    let bb := ba.emitArm64Word (encodeSubsReg64 xTmp1 xWin0 xTmp1)
    let bc := bb.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat missSkip)))
    let bd := bc.emitArm64Word (encodeLdp64Signed xTmp2 xTmp3 xCtx stPair)
    let be := bd.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp1)
    let bf := be.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (missSkip - 3))))
    let bg := bf.emitArm64Word (encodeCmpReg64 xTmp3 xWin1)
    let bh := bg.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (missSkip - 5))))
    let bi :=
      if checkGap then
        let g1 := bh.emitArm64Word (encodeSubImm64 xTmp3 xWin1 1#12)
        let g2 := g1.emitArm64Word (encodeAddReg64 xTmp3 xTmp1 xTmp3)
        let g3 := g2.emitArm64Word (encodeOrrReg64 xTmp3 xTmp3 xTmp1)
        let g4 := g3.emitArm64Word (encodeUbfx64 xTmp3 xTmp3 12 1)
        let g5 := g4.emitArm64Word (encodeCbz64 xTmp3 3#19)
        let g6 := g5.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindStackGapAv.toNat) 0#2)
        let skipToFail := 3 + inputProbeW + heapProbeW + roProbeW + extLoopW + 1
        g6.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat skipToFail)))
      else bh
    let bj := bi.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)
    bj.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (toOkFromStack + 1))))
  let s2 := emitFixedProbe s1 4#16 inPair toOkFromInput
  let s3 := emitFixedProbe s2 3#16 hpPair toOkFromHeap
  let s4 :=
    if isStore then s3
    else
      let r0 :=
        if ver.lowerRodataVaddr then s3.emitArm64Word (encodeMovz64 xTmp1 0#16 0#2)
        else s3.emitArm64Word (encodeLdr64 xTmp1 xCtx 21#12)
      let r1 := r0.emitArm64Word (encodeSubsReg64 xTmp1 xWin0 xTmp1)
      let r2 := r1.emitArm64Word (encodeBcond Cond.cc 8#19)
      let r3 := r2.emitArm64Word (encodeLdp64Signed xTmp2 xTmp3 xCtx 13#7)
      let r4 := r3.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp1)
      let r5 := r4.emitArm64Word (encodeBcond Cond.cc 5#19)
      let r6 := r5.emitArm64Word (encodeCmpReg64 xTmp3 xWin1)
      let r7 := r6.emitArm64Word (encodeBcond Cond.cc 3#19)
      let r8 := r7.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)
      r8.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (toOkFromRo + 1))))
  let okIdx  := extLoopW + tailBeforeOk -- 40 (store) / 33 (load)
  let cbIdx  := okIdx + okW             -- 44 (store) / 37 (load)
  let to := fun (tgt idx : Nat) => BitVec.ofInt 19 (Int.ofNat (tgt - idx))
  -- Shared binary search (`idx 0..18`) locating the last entry at or below `vaddr`:
  let e0  := s4.emitArm64Word (encodeLdp64Signed xCallDepth xFrameTop xCtx 33#7)               -- idx 0: entry, count
  let e1  := e0.emitArm64Word (encodeCbz64 xFrameTop (to extLoopW 1))                          -- idx 1 -> failAv
  let e2  := e1.emitArm64Word (encodeCmpImm64 xFrameTop 1#12)                                  -- idx 2
  let e3  := e2.emitArm64Word (encodeBcond Cond.ls (to 12 3))                                  -- idx 3 -> 12
  let e4  := e3.emitArm64Word (encodeUbfx64 xTmp2 xFrameTop 1 63)                              -- idx 4: half
  let e5  := e4.emitArm64Word (encodeAddReg64 xTmp1 xCallDepth xTmp2 0#2 5#6)                  -- idx 5: middle entry
  let e6  := e5.emitArm64Word (encodeSubReg64 xFrameTop xFrameTop xTmp2)                       -- idx 6
  let e7  := e6.emitArm64Word (encodeLdr64 xTmp3 xTmp1 0#12)                                   -- idx 7: its `vm_addr`
  let e8  := e7.emitArm64Word (encodeCmpReg64 xWin0 xTmp3)                                     -- idx 8
  let e9  := e8.emitArm64Word (encodeCsel64 xCallDepth xTmp1 xCallDepth Cond.cs)               -- idx 9
  let e10 := e9.emitArm64Word (encodeCmpImm64 xFrameTop 1#12)                                  -- idx 10
  let e11 := e10.emitArm64Word (encodeBcond Cond.hi (BitVec.ofInt 19 (-7)))                    -- idx 11 -> 4
  let pastIdx := if isStore then 29 else 22
  let e12 := e11.emitArm64Word (encodeLdp64Signed xTmp2 xTmp3 xCallDepth 0#7)                  -- idx 12
  let e13 := e12.emitArm64Word (encodeSubsReg64 xTmp1 xWin0 xTmp2)                             -- idx 13
  let e14 := e13.emitArm64Word (encodeBcond Cond.cc (to extLoopW 14))                          -- idx 14: below table -> failAv
  let e15 := e14.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp1)                             -- idx 15
  let e16 := e15.emitArm64Word (encodeBcond Cond.cc (to pastIdx 16))                           -- idx 16 -> past
  let e17 := e16.emitArm64Word (encodeCmpReg64 xTmp3 xWin1)                                    -- idx 17
  let e18 := e17.emitArm64Word (encodeBcond Cond.cc (to pastIdx 18))                           -- idx 18 -> past
  let eEnd :=
    if !isStore then
      -- In-bounds load hit (`idx 19..21`) + out-of-bounds `LAZY_READ` check (`idx 22..25`):
      let l19 := e18.emitArm64Word (encodeLdr64 xTmp2 xCallDepth 2#12)                         -- idx 19
      let l20 := l19.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)                          -- idx 20
      let l21 := l20.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (okIdx - 21))))        -- idx 21 -> ok (33)
      let l22 := l21.emitArm64Word (encodeLdr32 xTmp3 xCallDepth 6#12)                         -- idx 22
      let l23 := l22.emitArm64Word (encodeUbfx64 xTmp3 xTmp3 3 1)                              -- idx 23: (flags >> 3) & 1
      let l24 := l23.emitArm64Word (encodeCbz64 xTmp3 (to extLoopW 24))                        -- idx 24 -> failAv (26)
      l24.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (cbIdx - 25))))                   -- idx 25 -> lazy (37)
    else
      -- In-bounds store permission dispatch (`idx 19..25`) + hit (`26..28`) + past (`29..32`):
      let e19 := e18.emitArm64Word (encodeLdr32 xTmp3 xCallDepth 6#12)                         -- idx 19
      let e20 := e19.emitArm64Word (encodeUbfx64 xTmp3 xTmp3 0 2)                              -- idx 20: flags & 3
      let e21 := e20.emitArm64Word (encodeCmpImm64 xTmp3 1#12)                                 -- idx 21: WRITABLE && !COW?
      let e22 := e21.emitArm64Word (encodeBcond Cond.eq (to 26 22))                            -- idx 22 -> hit (26)
      let e23 := e22.emitArm64Word (encodeCmpImm64 xTmp3 2#12)                                 -- idx 23: in-bounds COW?
      let e24 := e23.emitArm64Word (encodeBcond Cond.eq (to cbIdx 24))                         -- idx 24 -> cow (44)
      let e25 := e24.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (extLoopW - 25))))     -- idx 25 -> failAv (33)
      let e26 := e25.emitArm64Word (encodeLdr64 xTmp2 xCallDepth 2#12)                         -- idx 26
      let e27 := e26.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)                          -- idx 27
      let e28 := e27.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (okIdx - 28))))        -- idx 28 -> ok (40)
      let e29 := e28.emitArm64Word (encodeLdr32 xTmp3 xCallDepth 6#12)                         -- idx 29
      let e30 := e29.emitArm64Word (encodeUbfx64 xTmp3 xTmp3 1 2)                              -- idx 30: (flags >> 1) & 3
      let e31 := e30.emitArm64Word (encodeCbz64 xTmp3 (to extLoopW 31))                        -- idx 31 -> failAv (33)
      e31.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (cbIdx - 32))))                   -- idx 32 -> cow (44)
  let fk := if isStore then faultKindStoreAv else faultKindLoadAv
  -- `failAv` (1 word) + `fail` (6 words) + `ok` (4 words):
  let failAvByteOff := eEnd.bytes.size
  let f0 := eEnd.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 fk.toNat) 0#2)
  let f1 := f0.emitArm64Word (encodeMovz64 xTmp1 0#16 0#2)
  let f2 := f1.emitArm64Word (encodeMovReg64 xTmp3 xWin0)
  let f3 := f2.emitArm64Word (encodeLdp64Post 21#5 22#5 31#5 2#7)
  let f4 := f3.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 2#7)
  let f5 := f4.emitArm64Word (encodeLdp64Post xWin0 xWin1 31#5 2#7)
  let f6 := f5.emitArm64Word (encodeRet 30#5)
  let o1 := f6.emitArm64Word (encodeLdp64Post 21#5 22#5 31#5 2#7)
  let o2 := o1.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 2#7)
  let o3 := o2.emitArm64Word (encodeLdp64Post xWin0 xWin1 31#5 2#7)
  let o4 := o3.emitArm64Word (encodeRet 30#5)
  -- `lazy` / `cow`: bounded `FAULT_LOAD_AV` / `FAULT_STORE_AV` host callback + region-table refresh + retry!
  let c0 := o4.emitArm64Word (encodeCmpImm64 21#5 2#12)
  let toFailFromC0 : Int := -(((c0.bytes.size - failAvByteOff) / 4 : Nat) : Int)
  let c1 := c0.emitArm64Word (encodeBcond Cond.cs (BitVec.ofInt 19 toFailFromC0))
  let c2 := c1.emitArm64Word (encodeLdr64 xTmp2 xCtx 22#12) -- `ctx->syscall_trampoline` (`+0xB0`)
  let toFailFromC2 : Int := -(((c2.bytes.size - failAvByteOff) / 4 : Nat) : Int)
  let c3 := c2.emitArm64Word (encodeCbz64 xTmp2 (BitVec.ofInt 19 toFailFromC2))
  let c4 := c3.emitArm64Word (encodeAddImm64 21#5 21#5 1#12)
  let c5 := c4.emitArm64Word (encodeMovReg64 xCallDepth xWin0) -- `x19 := vaddr` (callee-saved!)
  let c6 := c5.emitArm64Word (encodeMovReg64 xFrameTop xWin1)  -- `x20 := width` (callee-saved!)
  let c7 := c6.emitArm64Word (encodeStr64 xCu xCtx 11#12)      -- `ctx->cu := xCu` (`+0x58`)
  let c8 := c7.emitArm64Word (encodeStr64 xCallDepth xCtx 31#12) -- `ctx->fault_vaddr := vaddr` (`+0xF8`)
  let c9 := c8.emitArm64Word (encodeStr32 xFrameTop xCtx 64#12)  -- `ctx->fault_len := width` (`+0x100`)
  let c10 := c9.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 fk.toNat) 0#2)
  let c11 := c10.emitArm64Word (encodeStr32 xTmp1 xCtx 65#12)    -- `ctx->fault_kind` (`+0x104`)
  let c12 := c11.emitArm64Word (encodeStr32 31#5 xCtx 24#12)     -- `ctx->exit_code := 0` (`+0x60`)
  -- Spill `x0, x30` and `x1..x11` across C callback (`112` B = 16-byte aligned!)
  let c13 := c12.emitArm64Word (encodeStp64Pre xCtx 30#5 31#5 (BitVec.ofInt 7 (-14)))
  let c14 := c13.emitArm64Word (encodeStp64Signed (gprOf 0) (gprOf 1) 31#5 2#7)
  let c15 := c14.emitArm64Word (encodeStp64Signed (gprOf 2) (gprOf 3) 31#5 4#7)
  let c16 := c15.emitArm64Word (encodeStp64Signed (gprOf 4) (gprOf 5) 31#5 6#7)
  let c17 := c16.emitArm64Word (encodeStp64Signed (gprOf 6) (gprOf 7) 31#5 8#7)
  let c18 := c17.emitArm64Word (encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 10#7)
  let c19 := c18.emitArm64Word (encodeStr64 (gprOf 10) 31#5 12#12)
  let c20 := c19.emitArm64Word (encodeBlr xTmp2)
  let c21 := c20.emitArm64Word (encodeLdr64 (gprOf 10) 31#5 12#12)
  let c22 := c21.emitArm64Word (encodeLdp64Signed (gprOf 8) (gprOf 9) 31#5 10#7)
  let c23 := c22.emitArm64Word (encodeLdp64Signed (gprOf 6) (gprOf 7) 31#5 8#7)
  let c24 := c23.emitArm64Word (encodeLdp64Signed (gprOf 4) (gprOf 5) 31#5 6#7)
  let c25 := c24.emitArm64Word (encodeLdp64Signed (gprOf 2) (gprOf 3) 31#5 4#7)
  let c26 := c25.emitArm64Word (encodeLdp64Signed (gprOf 0) (gprOf 1) 31#5 2#7)
  let c27 := c26.emitArm64Word (encodeLdp64Post xCtx 30#5 31#5 14#7)
  let c28 := c27.emitArm64Word (encodeLdr64 xCu xCtx 11#12)
  let c29 := c28.emitArm64Word (encodeLdr32 xTmp1 xCtx 24#12)
  let c30 := c29.emitArm64Word (encodeMovReg64 xWin0 xCallDepth) -- ensure `xWin0 == vaddr` if `failAv` taken
  let toFailFromC30 : Int := -(((c30.bytes.size - failAvByteOff) / 4 : Nat) : Int)
  let c31 := c30.emitArm64Word (encodeCbnz64 xTmp1 (BitVec.ofInt 19 toFailFromC30))
  let c32 := emitArm64InitRegionTables c31 ver cfg arm64RoWinTblOff arm64WrWinTblOff
  let c33 := (c32.emitArm64Word (encodeMovReg64 xWin0 xCallDepth))
               |>.emitArm64Word (encodeMovReg64 xWin1 xFrameTop)
  let toRetryDelta : Int := -(((c33.bytes.size - retryTopByteOff) / 4 : Nat) : Int)
  c33.emitArm64Word (encodeB (BitVec.ofInt 26 toRetryDelta))

@[simp] theorem emitSlowMemHelperToBuf_size (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (isStore : Bool) :
    (emitSlowMemHelperToBuf b ver cfg isStore).bytes.size =
      b.bytes.size + 4 * measureSlowMemHelperWords ver cfg isStore := by
  unfold emitSlowMemHelperToBuf measureSlowMemHelperWords
  cases isStore <;> cases (cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096) <;>
    cases ver.lowerRodataVaddr <;> simp [emitArm64InitRegionTables_size] <;> omega

#trjitt_verify_axioms emitSlowMemHelperToBuf_size

end Trjitt.Backend.Arm64Emit
