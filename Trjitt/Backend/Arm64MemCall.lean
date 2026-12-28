-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCall
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.Arm64MemRoutine
import Trjitt.Backend.X64FundedMulti3Core

/-!
# Wrapper-Call Memory Routines on ARMv8-A (`Trjitt.Backend.Arm64MemCall`)

Specializes direct `.callImm` sites targeting standard 4-, 5-, and 8-slot `sol_memcpy_`,
`sol_memmove_`, `sol_memset_`, and `sol_memcmp_` sBPF wrappers on ARMv8-A, reusing the
target-independent `X64MemCall` recognizer (`Kind`, `Side`, `Key`, `Kind.units`, `shapeAt`,
`ownLen`, `callAt`).

Call-site lowering (`measureCallDepthCheckWords cfg + 3` = 5 words when `maxCallDepth ≤ 4096`):
1. `emitCallDepthCheckToBuf b env.cfg (env.callDepthStubOf pc)` preserves exact per-site
   `callDepthExceeded` `halt_pc = pc` traps before entering the shared per-island stub.
2. `STP x30, xzr, [SP, #-16]!; BL stubId; LDP x30, xzr, [SP], #16` keeps the return-site
   shape identical to normal `.callImm` slots while leaving `x30 = retSite` and
   `[SP] = caller_x30` live on entry to `stubId`.

Shared per-island routine (`emitArm64MemCallStub`):
1. Pre-commit guards (`ctx.halt_pc == TRJITT_HOST_ANSWER_MEM`, `xCu ≥ k.kind.units`, length,
   overlap, `[r10 + 4092]` stack slot for `cmp`, and flat `[x29]` + 2-way `(row0, row1)`
   `region_guess[p]` operand resolution) never push to stack, never execute an internal `BL`,
   and never mutate memory.
2. Any refusal branches to `lOut` (`emitMemCallRefuseTail`), which pushes the remaining 48 bytes
   of the standard 64-byte `Pushed` frame below `[SP] = caller_x30`, increments `xCallDepth` and
   `(r10, xFrameTop)` by `4096`, and jumps directly to `k.callee` (`B calleeBlk`).
3. On hit, executes unrolled `LDP`/`STP` (for constant lengths `≤ 256`), 16-byte `EOR`/`ORR`
   fast equality + byte-diff scan (for constant `memcmp` `16..64`), or `64B/16B/8/4/2/1B` loops,
   debits `k.kind.units` from `xCu`, sets the wrapper output registers, and returns via `RET`.

A direct call of a certified `__multi3` body takes the same site and the same refusal tail. Its shared routine
(`multi3Words`) checks the meter, the depth and the frame displacement of a result pointer, multiplies with `MUL` and
`UMULH`, writes what the body would have written, and debits the body's exact price.
-/

namespace Trjitt.Backend.Arm64MemCall

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Emit.Arm64Encoder
open Trjitt.Tactics.FrameSpec

/-! ## 1. Per-Island Queue & Recognition Gate -/

/-- What a shared routine answers: a memory wrapper, or the `__multi3` body at `callee` with its result at word `off` of the caller's frame. -/
inductive StubKey where
  | mem (k : X64MemCall.Key)
  | multi3 (callee : UInt32) (shape : X64FundedMulti3.Shape) (off : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- The slot a refusal goes to. -/
def StubKey.callee : StubKey → UInt32
  | .mem k => k.callee
  | .multi3 f _ _ => f

/-- Deduplicated per-island shared routine entry. -/
structure QueuedMemCall where
  targetId : UInt32
  key      : StubKey
  deriving DecidableEq, Inhabited, Repr

@[inline] def canonicalSide : X64MemCall.Side → X64MemCall.Side
  | .frame => .region 2
  | s => s

/-- ARM64 splats the live fill byte and always guards overlap. The refusal
    branch still needs the original callee. Normalize before queue lookup. -/
@[inline] def canonicalKey (k : X64MemCall.Key) : X64MemCall.Key :=
  { k with
    fill := 0, apart := false, dst := canonicalSide k.dst
    src := match k.kind with | .set => .any | _ => canonicalSide k.src }

/-- The frame convention the multiply routine is written for. -/
def multi3Cfg (ver : Version) (cfg : AgaveConfig) : Bool :=
  !ver.manualStackFrameBump && !cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096 && cfg.maxCallDepth == 64

/-- The word of the caller's frame at `r10 + o`, if the routine can store a pair there. -/
def frameWord (o : Int) : Option Nat :=
  let a := (4096 + o).toNat
  if 0 ≤ 4096 + o ∧ a % 8 = 0 ∧ a / 8 ≤ 510 then some (a / 8) else none

/-- The body saves an operand in its own frame first, without a check. A program with such a slot is entered with a stack that covers every frame. -/
def frameEntry : IrOpView → Bool
  | .fastFrameStoreReg .b8 _ off => decide (-((4096 : Nat) : Int) ≤ off.toInt) && decide (off.toInt + MemWidth.b8.bytes.toNat ≤ 0)
  | _ => false

/-- A call of a certified `__multi3` body. The displacement of a result pointer is a hint, which the routine compares with the registers. -/
def multi3KeyAt (ir : PackedIrProg) (blockStart pc : Nat) (tgt : UInt32) : Option StubKey :=
  if multi3Cfg ir.version ir.cfg && !(decide (tgt.toNat ≥ ir.numSlots) || ir.getSlot tgt.toNat == .empty) && frameEntry (ir.getSlot tgt.toNat) then
    match X64FundedMulti3.atEntry ir tgt.toNat with
    | none => none
    | some q =>
      if X64FundedMulti3.packedCert ir tgt.toNat q then
        if q.byReg then some (.multi3 tgt q 0)
        else match (X64MemCall.valuesAt ir blockStart pc)[1]! with
          | .frame o => (frameWord o).map (.multi3 tgt q)
          | _ => none
      else none
  else none

/-- Recognize a specializable `.callImm tgt` at `pc` inside block starting at `blockStart`. -/
def callKeyAt (ir : PackedIrProg) (blockStart pc : Nat) (tgt : UInt32) : Option StubKey :=
  match X64MemCall.callAt ir blockStart pc with
  | some k => if k.callee == tgt then some (.mem (canonicalKey k)) else none
  | none => multi3KeyAt ir blockStart pc tgt

/-- Look up an already-queued routine for `k` in the current island chunk. -/
def findMemCall (q : Array QueuedMemCall) (k : StubKey) : Option UInt32 :=
  (q.find? (fun e => e.key == k)).map (·.targetId)

/-- Routines an island may hold. A call that would need one more is an ordinary call. Without a bound, a text that calls many wrappers with
    many lengths gets a routine of several hundred bytes for every two slots, and calls that no longer reach. No program of the corpus has
    more than 251 in all its islands together (Whirlpool). -/
abbrev memCallCap : Nat := 256

/-- Reuse or allocate a dense target ID for `k?` in `(offs, q)`. A new routine asks for room in the queue. -/
def allocMemCall (k? : Option StubKey) (offs : Array UInt32) (q : Array QueuedMemCall) :
    Option UInt32 × Array UInt32 × Array QueuedMemCall :=
  match k? with
  | none => (none, offs, q)
  | some k =>
    match findMemCall q k with
    | some tid => (some tid, offs, q)
    | none =>
      if q.size < memCallCap then
        let tid := offs.size.toUInt32
        (some tid, offs.push 0, q.push ⟨tid, k⟩)
      else (none, offs, q)

/-! ## 2. Call-Site Depth Check & 7-Word Refusal Tail -/

/-- Exact word count of `emitCallDepthCheckToBuf` (2 words whenever `maxCallDepth ≤ 4096`). -/
@[inline] def measureCallDepthCheckWords (cfg : AgaveConfig) : Nat :=
  let maxDepth := if cfg.maxCallDepth == 0 then 0 else cfg.maxCallDepth - 1
  (if maxDepth < 4096 then 1 else measureMovImm64Words (UInt64.ofNat maxDepth) + 1) + 1

/-- Per-site call-depth guard branching to `depthStub` when `xCallDepth ≥ maxCallDepth - 1`. -/
def emitCallDepthCheckToBuf (b : CodeBuf) (cfg : AgaveConfig) (depthStub : UInt32) : CodeBuf :=
  let maxDepth := if cfg.maxCallDepth == 0 then 0 else cfg.maxCallDepth - 1
  let b0 :=
    if maxDepth < 4096 then
      b.emitArm64Word (Arm64Emit.encodeCmpImm64 xCallDepth (BitVec.ofNat 12 maxDepth))
    else
      (emitMovImm64ToBuf b xTmp2 (UInt64.ofNat maxDepth)).emitArm64Word (encodeCmpReg64 xCallDepth xTmp2)
  emitBcondToTarget b0 Cond.cs depthStub true

@[simp] theorem emitCallDepthCheckToBuf_size (b : CodeBuf) (cfg : AgaveConfig) (ds : UInt32) :
    (emitCallDepthCheckToBuf b cfg ds).bytes.size = b.bytes.size + 4 * measureCallDepthCheckWords cfg := by
  unfold emitCallDepthCheckToBuf measureCallDepthCheckWords
  dsimp only
  by_cases hmd : (if cfg.maxCallDepth == 0 then 0 else cfg.maxCallDepth - 1) < 4096 <;>
    simp only [hmd, ↓reduceIte, emitBcondToTarget_size, measureBcondWords,
      emitArm64Word_size, emitMovImm64ToBuf_size] <;>
    omega

/-- 7-word refusal tail at `lOut`: completes the 64-byte `Pushed` frame below `[SP] = caller_x30`,
    advances `xCallDepth` by `1` and `(r10, xFrameTop)` by `4096`, and jumps to `calleeBlk`. -/
def emitMemCallRefuseTail (b : CodeBuf) (calleeBlk : UInt32) : CodeBuf :=
  let b := b.emitArm64Word (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-6)))
  let b := b.emitArm64Word (encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 2#7)
  let b := b.emitArm64Word (encodeStp64Signed (gprOf 10) xFrameTop 31#5 4#7)
  let b := b.emitArm64Word (encodeAddImm64 xCallDepth xCallDepth 1#12)
  let b := b.emitArm64Word (encodeAddImm64 (gprOf 10) (gprOf 10) 1#12 1#1)
  let b := b.emitArm64Word (encodeAddImm64 xFrameTop xFrameTop 1#12 1#1)
  emitBToTarget b calleeBlk

@[simp] theorem emitMemCallRefuseTail_size (b : CodeBuf) (calleeBlk : UInt32) :
    (emitMemCallRefuseTail b calleeBlk).bytes.size = b.bytes.size + 28 := by
  simp [emitMemCallRefuseTail, Nat.add_assoc]

/-! ## 3. Structured Relative-Offset Word Combinators -/

/-- Branch on `c` past `rem` (to the word immediately after `rem`). -/
@[inline] def brOut (c : BitVec 4) (rem : List (BitVec 32)) : List (BitVec 32) :=
  encodeBcond c (BitVec.ofInt 19 (Int.ofNat (rem.length + 1))) :: rem

/-- Branch on `Xt == 0` past `rem`. -/
@[inline] def cbzOut (rt : BitVec 5) (rem : List (BitVec 32)) : List (BitVec 32) :=
  encodeCbz64 rt (BitVec.ofInt 19 (Int.ofNat (rem.length + 1))) :: rem

/-- Branch on `Xt != 0` past `rem`. -/
@[inline] def cbnzOut (rt : BitVec 5) (rem : List (BitVec 32)) : List (BitVec 32) :=
  encodeCbnz64 rt (BitVec.ofInt 19 (Int.ofNat (rem.length + 1))) :: rem

/-- Unconditional branch past `rem`. -/
@[inline] def bOut (rem : List (BitVec 32)) : List (BitVec 32) :=
  encodeB (BitVec.ofInt 26 (Int.ofNat (rem.length + 1))) :: rem

/-- Repeated round while `x14 ≥ n`: executes `body`, subtracts `n` from `x14`, and loops. -/
def loopGe (n : BitVec 12) (body rest : List (BitVec 32)) : List (BitVec 32) :=
  Arm64Emit.encodeCmpImm64 14#5 n ::
  encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (body.length + 3))) ::
  (body ++ [encodeSubImm64 14#5 14#5 n, encodeB (BitVec.ofInt 26 (-Int.ofNat (body.length + 3)))] ++ rest)

/-- Single tail stage if `x14 ≥ n`: executes `body` and subtracts `n` from `x14`. -/
def stepGe (n : BitVec 12) (body rest : List (BitVec 32)) : List (BitVec 32) :=
  Arm64Emit.encodeCmpImm64 14#5 n ::
  encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (body.length + 2))) ::
  (body ++ [encodeSubImm64 14#5 14#5 n] ++ rest)

/-! ## 4. Read-Only Pre-Commit Operand Resolution (`findSideWords`) -/

/-- Exact word count of the secondary `row1` guess probe before `rest` (`20` read, `24` write). -/
@[inline] def way1WordsLen (wr : Bool) : Nat := if wr then 24 else 20

/-- Secondary `region_guess` probe (`row1` at `ctx + 4*page + 0x11A`, `imm = 141#12`); misses go to `lOut`. -/
def tryWay1Words (va out : BitVec 5) (wr : Bool) (rest : List (BitVec 32)) : List (BitVec 32) :=
  [encodeUbfx64 13#5 va 13 9,
   encodeAddReg64 13#5 0#5 13#5 0#2 2#6,
   encodeLoadWidth .b2 13#5 13#5 141#12,
   encodeLoadWidth .b8 14#5 0#5 34#12,
   encodeCmpReg64 13#5 14#5] ++
  brOut Cond.cs (
    [encodeLoadWidth .b8 14#5 0#5 33#12] ++
    cbzOut 14#5 (
      [encodeAddReg64 13#5 14#5 13#5 0#2 5#6,
       encodeLdp64Signed 14#5 15#5 13#5 0#7,
       encodeCmpReg64 va 14#5] ++
      brOut Cond.cc (
        [encodeSubReg64 14#5 va 14#5,
         encodeCmpReg64 15#5 14#5] ++
        brOut Cond.cc (
          [encodeSubReg64 15#5 15#5 14#5,
           encodeCmpReg64 15#5 4#5] ++
          brOut Cond.cc (
            if wr then
              [encodeLoadWidth .b4 15#5 13#5 6#12,
               encodeUbfx64 15#5 15#5 0 2,
               Arm64Emit.encodeCmpImm64 15#5 1#12] ++
              brOut Cond.ne (
                [encodeLoadWidth .b8 out 13#5 2#12,
                 encodeAddReg64 out out 14#5] ++ rest)
            else
              [encodeLoadWidth .b8 out 13#5 2#12,
               encodeAddReg64 out out 14#5] ++ rest)))))

/-- Primary `region_guess` probe (`row0` at `ctx + 4*page + 0x118`, `imm = 140#12`); misses fall into `way1`,
    hit jumps `way1WordsLen wr + 1` words forward onto `rest`. -/
def tryWay0Block (va out : BitVec 5) (wr : Bool) : List (BitVec 32) :=
  let hitJump : List (BitVec 32) :=
    [encodeLoadWidth .b8 out 13#5 2#12,
     encodeAddReg64 out out 14#5,
     encodeB (BitVec.ofInt 26 (Int.ofNat (way1WordsLen wr + 1)))]
  [encodeUbfx64 13#5 va 13 9,
   encodeAddReg64 13#5 0#5 13#5 0#2 2#6,
   encodeLoadWidth .b2 13#5 13#5 140#12,
   encodeLoadWidth .b8 14#5 0#5 34#12,
   encodeCmpReg64 13#5 14#5] ++
  brOut Cond.cs (
    [encodeLoadWidth .b8 14#5 0#5 33#12] ++
    cbzOut 14#5 (
      [encodeAddReg64 13#5 14#5 13#5 0#2 5#6,
       encodeLdp64Signed 14#5 15#5 13#5 0#7,
       encodeCmpReg64 va 14#5] ++
      brOut Cond.cc (
        [encodeSubReg64 14#5 va 14#5,
         encodeCmpReg64 15#5 14#5] ++
        brOut Cond.cc (
          [encodeSubReg64 15#5 15#5 14#5,
           encodeCmpReg64 15#5 4#5] ++
          brOut Cond.cc (
            if wr then
              [encodeLoadWidth .b4 15#5 13#5 6#12,
               encodeUbfx64 15#5 15#5 0 2,
               Arm64Emit.encodeCmpImm64 15#5 1#12] ++
              brOut Cond.ne hitJump
            else
              hitJump)))))

/-- Flat `[x29]` lookup (`band ≤ 4`) falling into `way0 ++ way1` on miss and jumping onto `rest` on hit. -/
def flatAnyBlock (va out : BitVec 5) (wr : Bool) (extPrefixLen : Nat) : List (BitVec 32) :=
  let tblOff : BitVec 7 := if wr then 10#7 else 0#7
  [encodeUbfx64 15#5 va 32 32,
   Arm64Emit.encodeCmpImm64 15#5 4#12] ++
  brOut Cond.hi (
    [encodeAddReg64 15#5 29#5 15#5 0#2 4#6,
     encodeLdp64Signed out 14#5 15#5 tblOff,
     encodeUbfx64 15#5 va 0 32,
     encodeAddReg64 15#5 15#5 4#5,
     encodeCmpReg64 14#5 15#5] ++
    brOut Cond.cc [
      encodeAddReg64 out out va,
      encodeB (BitVec.ofInt 26 (Int.ofNat (extPrefixLen + 1)))])

/-- The flat table band an operand is known to lie in, or `0` when it must be looked up. -/
def sideTag : X64MemCall.Side → Nat
  | .frame => 2
  | .region idx => idx.toNat
  | .any => 0

/-- Resolve `[va, va + x4)` into host pointer `out` using only `{out, 13#5, 14#5, 15#5}` (zero memory writes). -/
def findSideWords (va out : BitVec 5) (side : X64MemCall.Side) (wr : Bool)
    (rest : List (BitVec 32)) : List (BitVec 32) :=
  let tag := sideTag side
  if 1 ≤ tag && tag ≤ 3 then
    let entryOff : BitVec 7 := BitVec.ofNat 7 ((if wr then 10 else 0) + 2 * tag)
    [encodeUbfx64 15#5 va 32 32,
     Arm64Emit.encodeCmpImm64 15#5 (BitVec.ofNat 12 tag)] ++
    brOut Cond.ne (
      [encodeLdp64Signed out 14#5 29#5 entryOff,
       encodeUbfx64 15#5 va 0 32,
       encodeAddReg64 15#5 15#5 4#5,
       encodeCmpReg64 14#5 15#5] ++
      brOut Cond.cc (
        encodeAddReg64 out out va :: rest))
  else
    let w0 := tryWay0Block va out wr
    let w1 := tryWay1Words va out wr rest
    let extLen := w0.length + way1WordsLen wr
    flatAnyBlock va out wr extLen ++ (w0 ++ w1)

/-! ## 5. Wrapper Operation Bodies -/

/-- Non-overlap guard (`|r1 - r2| ≥ r3`) branching to `lOut` on overlap. -/
def apartWords (rest : List (BitVec 32)) : List (BitVec 32) :=
  [encodeSubReg64 14#5 2#5 3#5, encodeCmpReg64 14#5 4#5] ++
  brOut Cond.cc (
    [encodeSubReg64 14#5 3#5 2#5, encodeCmpReg64 14#5 4#5] ++
    brOut Cond.cc rest)

/-- Unrolled constant-length forward copy (`8 ≤ n ≤ 256`) from `S = x13` to `D = x16`. -/
def copyUnrollWords (n : Nat) : List (BitVec 32) :=
  if n == 8 then
    [encodeLoadWidth .b8 14#5 13#5 0#12,
     encodeStr64 14#5 16#5 0#12]
  else if n < 16 then
    let d := BitVec.ofNat 12 (n - 8)
    [encodeLoadWidth .b8 14#5 13#5 0#12,
     encodeAddImm64 15#5 13#5 d,
     encodeLoadWidth .b8 17#5 15#5 0#12,
     encodeStr64 14#5 16#5 0#12,
     encodeAddImm64 15#5 16#5 d,
     encodeStr64 17#5 15#5 0#12]
  else
    let pairs := (List.range (n / 16)).flatMap fun q =>
      let imm := BitVec.ofNat 7 (2 * q)
      [encodeLdp64Signed 14#5 15#5 13#5 imm,
       encodeStp64Signed 14#5 15#5 16#5 imm]
    let tail :=
      if n % 16 == 0 then []
      else
        let d := BitVec.ofNat 12 (n - 16)
        [encodeAddImm64 17#5 13#5 d,
         encodeLdp64Signed 14#5 15#5 17#5 0#7,
         encodeAddImm64 17#5 16#5 d,
         encodeStp64Signed 14#5 15#5 17#5 0#7]
    pairs ++ tail

/-- Forward `64B/16B/8/4/2/1B` copy loop from `S = x13` to `D = x16` with count `x14 = x4`. -/
def copyLoopWords (rest : List (BitVec 32)) : List (BitVec 32) :=
  let pair (off : BitVec 7) :=
    [encodeLdp64Signed 15#5 17#5 13#5 off, encodeStp64Signed 15#5 17#5 16#5 off]
  let up64 := pair 0#7 ++ pair 2#7 ++ pair 4#7 ++ pair 6#7 ++
    [encodeAddImm64 13#5 13#5 64#12, encodeAddImm64 16#5 16#5 64#12]
  let up16 : List (BitVec 32) :=
    [encodeLdp64Signed 15#5 17#5 13#5 0#7,
     encodeStp64Signed 15#5 17#5 16#5 0#7,
     encodeAddImm64 13#5 13#5 16#12,
     encodeAddImm64 16#5 16#5 16#12]
  let upOne (w : MemWidth) (imm : BitVec 12) : List (BitVec 32) :=
    [encodeLoadWidth w 15#5 13#5 0#12,
     encodeStoreWidth w 15#5 16#5 0#12,
     encodeAddImm64 13#5 13#5 imm,
     encodeAddImm64 16#5 16#5 imm]
  encodeMovReg64 14#5 4#5 ::
  loopGe 64#12 up64 (
    loopGe 16#12 up16 (
      stepGe 8#12 (upOne .b8 8#12) (
        stepGe 4#12 (upOne .b4 4#12) (
          stepGe 2#12 (upOne .b2 2#12) (
            stepGe 1#12 (upOne .b1 1#12) rest)))))

/-- Splat `x3 & 0xFF` across all 8 bytes of `x15`. -/
def spreadByteWords : List (BitVec 32) :=
  [encodeUbfx64 15#5 3#5 0 8,
   encodeAddReg64 15#5 15#5 15#5 0#2 8#6,
   encodeAddReg64 15#5 15#5 15#5 0#2 16#6,
   encodeAddReg64 15#5 15#5 15#5 0#2 32#6]

/-- Unrolled constant-length `memset` (`16 ≤ n ≤ 256`) at `D = x16` using splatted `x15`. -/
def setUnrollWords (n : Nat) : List (BitVec 32) :=
  let pairs := (List.range (n / 16)).map fun q =>
    encodeStp64Signed 15#5 15#5 16#5 (BitVec.ofNat 7 (2 * q))
  let tail :=
    if n % 16 == 0 then []
    else
      let d := BitVec.ofNat 12 (n - 16)
      [encodeAddImm64 14#5 16#5 d,
       encodeStp64Signed 15#5 15#5 14#5 0#7]
  spreadByteWords ++ pairs ++ tail

/-- Forward `64B/16B/8/4/2/1B` `memset` loop at `D = x16` (`x13 := x16`, `x14 := x4`). -/
def setLoopWords (rest : List (BitVec 32)) : List (BitVec 32) :=
  let fill64 :=
    [encodeStp64Signed 15#5 15#5 13#5 0#7, encodeStp64Signed 15#5 15#5 13#5 2#7,
     encodeStp64Signed 15#5 15#5 13#5 4#7, encodeStp64Signed 15#5 15#5 13#5 6#7,
     encodeAddImm64 13#5 13#5 64#12]
  let fill16 : List (BitVec 32) :=
    [encodeStp64Signed 15#5 15#5 13#5 0#7,
     encodeAddImm64 13#5 13#5 16#12]
  let fillOne (w : MemWidth) (imm : BitVec 12) : List (BitVec 32) :=
    [encodeStoreWidth w 15#5 13#5 0#12,
     encodeAddImm64 13#5 13#5 imm]
  spreadByteWords ++
  [encodeMovReg64 13#5 16#5, encodeMovReg64 14#5 4#5] ++
  loopGe 64#12 fill64 (
    loopGe 16#12 fill16 (
      stepGe 8#12 (fillOne .b8 8#12) (
        stepGe 4#12 (fillOne .b4 4#12) (
          stepGe 2#12 (fillOne .b2 2#12) (
            stepGe 1#12 (fillOne .b1 1#12) rest)))))

/-- Verify `[r10 + 4092]` lies in `wrWinTbl[2]` (stack) and is 4-byte aligned before `memcmp` commits. -/
def cmpSlotGuardWords (rest : List (BitVec 32)) : List (BitVec 32) :=
  [encodeAddImm64 15#5 11#5 4092#12,
   encodeUbfx64 14#5 15#5 32 32,
   Arm64Emit.encodeCmpImm64 14#5 2#12] ++
  brOut Cond.ne (
    [encodeUbfx64 14#5 15#5 0 2] ++
    cbnzOut 14#5 (
      [encodeUbfx64 14#5 15#5 0 32,
       encodeAddImm64 14#5 14#5 4#12,
       encodeLoadWidth .b8 15#5 29#5 15#12,
       encodeCmpReg64 15#5 14#5] ++
      brOut Cond.cc rest))

/-- Fixed 20-word 8-byte + 1-byte `Diff` scan (`A = x16`, `B = x13`, `count = x14`, result in `w15`). -/
def cmpScanWords : List (BitVec 32) :=
  [Arm64Emit.encodeCmpImm64 14#5 8#12,
   encodeBcond Cond.cc 9#19,
   encodeLoadWidth .b8 15#5 16#5 0#12,
   encodeLoadWidth .b8 17#5 13#5 0#12,
   encodeCmpReg64 15#5 17#5,
   encodeBcond Cond.ne 5#19,
   encodeAddImm64 13#5 13#5 8#12,
   encodeAddImm64 16#5 16#5 8#12,
   encodeSubImm64 14#5 14#5 8#12,
   encodeB (BitVec.ofInt 26 (-9)),
   encodeMovz64 15#5 0#16 0#2,
   encodeCbz64 14#5 9#19,
   encodeLoadWidth .b1 15#5 16#5 0#12,
   encodeLoadWidth .b1 17#5 13#5 0#12,
   encodeSubReg64 15#5 15#5 17#5,
   encodeCbnz64 15#5 5#19,
   encodeAddImm64 13#5 13#5 1#12,
   encodeAddImm64 16#5 16#5 1#12,
   encodeSubImm64 14#5 14#5 1#12,
   encodeB (BitVec.ofInt 26 (-8))]

/-- Committed `memcmp` byte-diff scan + result writeback (`[r10 + 4092] := w15`, `r0 := sxtw w15`, `r4 := r10 + 4092`, `xCu -= 18`, `RET`). -/
def cmpMismatchTailWords : List (BitVec 32) :=
  [encodeMovReg64 13#5 17#5,
   encodeMovReg64 14#5 4#5] ++
  cmpScanWords ++
  [encodeLoadWidth .b8 17#5 29#5 14#12,
   encodeAddImm64 5#5 11#5 4092#12,
   encodeAddReg64 17#5 17#5 5#5,
   encodeStr32 15#5 17#5 0#12,
   encodeSxtw 1#5 15#5,
   encodeSubImm64 12#5 12#5 18#12,
   encodeRet 30#5]

/-- Unrolled 16-byte fast equality checks (`q ∈ 0 .. chunks - 1`), branching to `cmpMismatchTailWords`
    on any non-zero XOR word and returning `0` directly on full equality. -/
def cmpFastEqChunks : Nat → Nat → List (BitVec 32)
  | 0, _ =>
    [encodeMovz64 1#5 0#16 0#2,
     encodeAddImm64 5#5 11#5 4092#12,
     encodeSubImm64 12#5 12#5 18#12,
     encodeRet 30#5]
  | c + 1, q =>
    let imm := BitVec.ofNat 7 (2 * q)
    let rem := cmpFastEqChunks c (q + 1)
    [encodeLdp64Signed 13#5 14#5 16#5 imm,
     encodeLdp64Signed 15#5 1#5 17#5 imm,
     encodeEorReg64 13#5 13#5 15#5,
     encodeEorReg64 14#5 14#5 1#5,
     encodeOrrReg64 13#5 13#5 14#5] ++
    cbnzOut 13#5 rem

/-! ## 6. Complete `memCallBodyWords` & `emitArm64MemCallStub` -/

/-- Pure 32-bit instruction word list for the fast path of `k` (all refusals land at word `(memCallBodyWords k).length`). -/
def memCallBodyWords (k : X64MemCall.Key) : List (BitVec 32) :=
  let n := k.len.toNat
  if n != 0 && !X64MemCall.ownLen k.kind k.len.toUInt64 then
    bOut []
  else
    let inner : List (BitVec 32) :=
      match k.kind with
      | .copy | .move =>
        let commitCopy : List (BitVec 32) :=
          let epilogue :=
            [encodeMovReg64 1#5 2#5,
             encodeSubImm64 12#5 12#5 14#12,
             encodeRet 30#5]
          encodeMovReg64 13#5 17#5 ::
          (if n != 0 && n ≤ 256 then copyUnrollWords n ++ epilogue
           else copyLoopWords epilogue)
        apartWords (
          findSideWords 2#5 16#5 k.dst true (
            findSideWords 3#5 17#5 k.src false commitCopy))
      | .set =>
        let epilogue :=
          [encodeUbfx64 3#5 3#5 0 8,
           encodeMovReg64 1#5 2#5,
           encodeSubImm64 12#5 12#5 15#12,
           encodeRet 30#5]
        let commitSet : List (BitVec 32) :=
          if n != 0 && n ≤ 256 then setUnrollWords n ++ epilogue
          else setLoopWords epilogue
        findSideWords 2#5 16#5 k.dst true commitSet
      | .cmp =>
        let clearRes : List (BitVec 32) :=
          [encodeLoadWidth .b8 15#5 29#5 14#12,
           encodeAddImm64 14#5 11#5 4092#12,
           encodeAddReg64 15#5 15#5 14#5,
           encodeStr32 31#5 15#5 0#12]
        let commitCmp : List (BitVec 32) :=
          clearRes ++
          (if n != 0 then cmpFastEqChunks (n / 16) 0 ++ cmpMismatchTailWords
           else cmpMismatchTailWords)
        cmpSlotGuardWords (
          findSideWords 2#5 16#5 k.dst false (
            findSideWords 3#5 17#5 k.src false commitCmp))
    let lenChecked : List (BitVec 32) :=
      if n != 0 then
        Arm64Emit.encodeCmpImm64 4#5 (BitVec.ofNat 12 n) :: brOut Cond.ne inner
      else
        [encodeSubImm64 14#5 4#5 1#12,
         Arm64Emit.encodeCmpImm64 14#5 2749#12] ++
        brOut Cond.cs inner
    [encodeLoadWidth .b8 14#5 0#5 24#12,
     encodeAddsImm64 31#5 14#5 2#12] ++
    brOut Cond.ne (
      Arm64Emit.encodeCmpImm64 12#5 (BitVec.ofNat 12 k.kind.units) ::
      brOut Cond.cc lenChecked)

private theorem findSideWords_canonical (va out : BitVec 5) (s : X64MemCall.Side) (wr : Bool)
    (rest : List (BitVec 32)) :
    findSideWords va out (canonicalSide s) wr rest = findSideWords va out s wr rest := by
  cases s <;> rfl

theorem canonicalKey_body (k : X64MemCall.Key) :
    memCallBodyWords (canonicalKey k) = memCallBodyWords k := by
  obtain ⟨kind, len, dst, src, fill, apart, callee⟩ := k
  cases kind <;> simp only [memCallBodyWords, canonicalKey, findSideWords_canonical] <;> rfl

#trjitt_verify_axioms canonicalKey_body

/-! ## 7. The shared `__multi3` routine -/

/-- Leave for the refusal tail behind `rem` when `c` holds. -/
def rejectOver (c : BitVec 4) (rem : List (BitVec 32)) : List (BitVec 32) := encodeBcond c (BitVec.ofNat 19 (1 + rem.length)) :: rem

/-- The words of the frame at `x20` where the body saves the high half of its first operand and its `r1`. -/
def multi3First (q : X64FundedMulti3.Shape) : Nat := (8192 + q.first.toInt).toNat / 8
def multi3Second (q : X64FundedMulti3.Shape) : Nat := (8192 + q.second.toInt).toNat / 8

/-- The multiply and its effects. `x3..x6` hold the operands `a, ah, b, bh`, `x13` and `x15` receive the low and the high half, and the two carries of
    the body's halfword products come back into the meter. -/
def multi3Hot (q : X64FundedMulti3.Shape) (off : Nat) : List (BitVec 32) :=
  let out := [encodeStr64 13#5 20#5 (BitVec.ofNat 12 off), encodeStr64 15#5 20#5 (BitVec.ofNat 12 (off + 1))]
  (if q.byReg then [encodeMovReg64 6#5 5#5, encodeMovReg64 5#5 4#5, encodeMovReg64 4#5 3#5, encodeMovReg64 3#5 2#5] else []) ++
  [encodeStr64 4#5 20#5 (BitVec.ofNat 12 (multi3First q)), encodeStr64 2#5 20#5 (BitVec.ofNat 12 (multi3Second q)),
   encodeSubImm64 12#5 12#5 (BitVec.ofNat 12 q.bound),
   encodeMovReg32 13#5 3#5, encodeMovReg32 14#5 5#5, encodeLsrImm64 15#5 5#5 32#6, encodeLsrImm64 16#5 3#5 32#6,
   encodeMul64 15#5 15#5 13#5, encodeMadd64 16#5 14#5 16#5 15#5, encodeCmpReg64 16#5 15#5, encodeCset64 16#5 Cond.cc, encodeAddReg64 12#5 12#5 16#5,
   encodeMul64 14#5 14#5 13#5, encodeMul64 13#5 3#5 5#5, encodeCmpReg64 13#5 14#5, encodeCset64 14#5 Cond.cc, encodeAddReg64 12#5 12#5 14#5,
   encodeUmulh64 1#5 3#5 5#5, encodeMul64 5#5 5#5 4#5, encodeMadd64 6#5 6#5 3#5 5#5, encodeAddReg64 15#5 1#5 6#5] ++
  (match q with
   | .regs _ false => [encodeMovReg64 1#5 13#5, encodeMovReg64 2#5 15#5, encodeMovReg64 3#5 14#5, encodeMovReg64 4#5 5#5, encodeMovReg64 5#5 6#5, encodeMovReg64 6#5 15#5]
   | .regs _ true => [encodeMovReg64 1#5 13#5, encodeLsrImm64 2#5 3#5 32#6, encodeMovReg64 3#5 15#5, encodeMovReg64 4#5 5#5, encodeMovReg64 5#5 6#5, encodeMovReg64 6#5 15#5]
   | .ptr _ tail => out ++ [if tail = .swap then encodeMovReg64 6#5 15#5 else encodeMovReg64 1#5 15#5,
       encodeMovReg64 14#5 2#5, encodeMovReg64 2#5 4#5, encodeMovReg64 4#5 14#5]
   | .spill => [encodeStr64 14#5 20#5 1023#12, encodeAddReg64 12#5 12#5 14#5, encodeMovReg64 1#5 15#5, encodeMovReg64 3#5 14#5] ++ out)

/-- The routine: the meter covers the dearest path, the body's own frame fits, a result pointer is where the site said it would be. Then the multiply, and `RET`. -/
def multi3Words (q : X64FundedMulti3.Shape) (off : Nat) : List (BitVec 32) :=
  let hot := multi3Hot q off ++ [encodeRet 30#5]
  let p := if q.byReg then hot else
    [encodeSubReg64 13#5 11#5 2#5, encodeMovz64 14#5 (BitVec.ofNat 16 (4096 - 8 * off)) 0#2, encodeCmpReg64 13#5 14#5] ++ rejectOver Cond.ne hot
  Arm64Emit.encodeCmpImm64 xCu (BitVec.ofNat 12 q.bound) :: rejectOver Cond.lt (Arm64Emit.encodeCmpImm64 xCallDepth 63#12 :: rejectOver Cond.cs p)

/-- The words of a shared routine in front of its refusal tail. -/
def stubBodyWords : StubKey → List (BitVec 32)
  | .mem k => memCallBodyWords k
  | .multi3 _ q off => multi3Words q off

/-- Closed-form word count of `emitArm64MemCallStub`. -/
@[inline] def measureArm64MemCallStubWords (k : StubKey) : Nat :=
  (stubBodyWords k).length + 7

/-- Emit the complete shared routine for `k` followed by its 7-word refusal tail to `calleeBlk`. -/
def emitArm64MemCallStub (b : CodeBuf) (calleeBlk : UInt32) (k : StubKey) : CodeBuf :=
  emitMemCallRefuseTail (b.emitArm64Words (stubBodyWords k)) calleeBlk

@[simp] theorem emitArm64MemCallStub_size (b : CodeBuf) (calleeBlk : UInt32) (k : StubKey) :
    (emitArm64MemCallStub b calleeBlk k).bytes.size = b.bytes.size + 4 * measureArm64MemCallStubWords k := by
  unfold emitArm64MemCallStub measureArm64MemCallStubWords
  simp only [emitMemCallRefuseTail_size, emitArm64Words_size]
  omega

#trjitt_verify_axioms emitCallDepthCheckToBuf_size
#trjitt_verify_axioms emitMemCallRefuseTail_size
#trjitt_verify_axioms emitArm64MemCallStub_size

end Trjitt.Backend.Arm64MemCall
