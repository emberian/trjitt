-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemRoutine

/-!
# Wrapper-Call Memory Routines (`Trjitt.Backend.X64MemCall`)

A Solana sBPF program's `memcpy`, `memmove`, `memset`, and `memcmp` wrappers are 4-, 5-, and
8-slot functions around the corresponding `sol_mem*` syscall. `shapeAt` recognizes them directly
on `PackedIrProg.getSlot`, and `callAt` specializes direct `.callImm` sites to a shared per-image
routine keyed by `(kind, len, dst, src, fill, apart, callee)`.

The routine runs on `main`'s `r15 = cu` ABI at the exact call site (`mov ecx, pc; call stub`),
preserving every guest register, `rcx` (for exact `callDepthExceeded` `halt_pc`), and `r15`
before committing:
1. Checks host leave (`[ctx + 0xC0] == -2`, `TRJITT_HOST_ANSWER_MEM`) so arbitrary syscall
   handlers (`answers = false`) fall straight through to the callee prologue.
2. Checks call depth (`[rsp + 48] < maxCallDepth - 1`) before touching `rcx`.
3. Compares `r15` and `units` as unsigned values. A smaller value takes the real wrapper.
   A negative signed balance passes this guard. The later meter test or exit handles exhaustion.
4. For any refusal (host without leave, max depth, insufficient budget, overlap, unopened store
   region, out-of-range length), jumps directly to the callee prologue with `r15` untouched.
-/

namespace Trjitt.Backend.X64MemCall

open ZellicX86 Trjitt.Emit.X64Encoder Trjitt.Ir Trjitt.Sbpf
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64SsePubkey Trjitt.Backend.X64MemFill
open Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64MemRoutine Trjitt.SvmSyscalls
open Trjitt.Tactics.FrameSpec (CodeBuf)

/-! ## 1. Wrapper Shapes & Specialization Keys -/

inductive Kind where
  | copy | move | set | cmp
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

/-- What straight-line block analysis proves about an operand before the call:
    nothing (`.any`), inside the caller's own stack frame (`.frame`), or a fixed flat region
    (`1 = rodata`, `2 = stack`, `3 = heap`). -/
inductive Side where
  | any
  | frame
  | region (i : UInt8)
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

/-- Shared routine key. `len = 0` selects the variable-length routine (length in `r3`). -/
structure Key where
  kind   : Kind
  len    : UInt32
  dst    : Side
  src    : Side
  fill   : UInt8
  /-- The operands are statically known not to overlap. -/
  apart  : Bool
  callee : UInt32
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

deriving instance ReflBEq, LawfulBEq for Kind
deriving instance ReflBEq, LawfulBEq for Side
deriving instance ReflBEq, LawfulBEq for Key

/-- Compute units consumed inside the wrapper (wrapper slots + 10-CU base syscall cost). -/
def Kind.units : Kind → Nat
  | .copy | .move => 14
  | .set => 15
  | .cmp => 18

/-- Recognize the standard 4-, 5-, and 8-slot sBPF memory wrappers directly on `ir.getSlot`
    (accepting both unoptimized and `FusedPipeline`-optimized forms of `memcmp`). -/
def shapeAt (ir : PackedIrProg) (t : Nat) : Option Kind :=
  let s (i : Nat) : IrOpView := ir.getSlot (t + i)
  let save : Prop := s 0 = .alu64Reg .mov 6 1
  let back (i : Nat) : Prop := s i = .alu64Reg .mov 0 6 ∧ s (i + 1) = .exit
  if t + 4 ≤ ir.numSlots ∧ save ∧ s 1 = .callSyscall SYS_SOL_MEMCPY ∧ back 2 then
    some .copy
  else if t + 4 ≤ ir.numSlots ∧ save ∧ s 1 = .callSyscall SYS_SOL_MEMMOVE ∧ back 2 then
    some .move
  else if t + 5 ≤ ir.numSlots ∧ save ∧ s 1 = .alu64Imm .and 2 255 ∧
      s 2 = .callSyscall SYS_SOL_MEMSET ∧ back 3 then
    some .set
  else if t + 8 ≤ ir.numSlots ∧
      (s 0 = .stImm .b4 10 (-4) 0 ∨ s 0 = .fastFrameStoreImm .b4 (-4) 0) ∧
      ((s 1 = .alu64Reg .mov 4 10 ∧ s 2 = .alu64Imm .add 4 (-4)) ∨
       s 1 = .macroOp .leaImm64 2 2 2 4 10 0 0 ((-4 : Int32).toUInt32) 0) ∧
      s 3 = .callSyscall SYS_SOL_MEMCMP ∧
      (s 4 = .ldx .b4 0 10 (-4) ∨ s 4 = .fastFrameLoad .b4 0 (-4)) ∧
      ((s 5 = .alu64Imm .lsh 0 32 ∧ s 6 = .alu64Imm .arsh 0 32) ∨
       s 5 = .macroOp .sextShift64 2 2 2 0 0 0 0 32 0) ∧
      s 7 = .exit then
    some .cmp
  else none

/-! ## 2. Intra-Block Operand Abstract Domain -/

inductive Val where
  | none
  | const (v : UInt64)
  | frame (off : Int)
  deriving BEq, DecidableEq, Inhabited, Repr

def Val.add (v : Val) (d : Int32) : Val :=
  match v with
  | .none => .none
  | .const c => .const (c + (Int64.ofInt d.toInt).toUInt64)
  | .frame o => .frame (o + d.toInt)

/-- Abstract transfer of one `IrOpView` over `vs : Array Val` (`vs[0..9]` = `r0..r9`, `vs[10]` = `r10`).
    If `r10` is modified (or a call/exit occurs), clears the whole table so no `.frame o` goes stale. -/
def after (op : IrOpView) (vs : Array Val) : Array Val :=
  let blank := Array.replicate 11 Val.none
  let get (r : Sbpf.Reg) : Val := vs[r.toNat]?.getD .none
  let put (r : Sbpf.Reg) (v : Val) : Array Val :=
    if r.toNat < 10 then vs.set! r.toNat v
    else if r.toNat == 10 then blank
    else vs
  match op with
  | .alu64Imm .mov d i => put d (.const (Int64.ofInt i.toInt).toUInt64)
  | .alu32Imm .mov d i => put d (.const i.toUInt32.toUInt64)
  | .lddw d v => put d (.const v)
  | .alu64Reg .mov d s => put d (get s)
  | .alu64Imm .add d i => put d ((get d).add i)
  | .frameBump _ | .callImm _ | .callSyscall _ | .callReg _ | .exit => blank
  | .macroOp .leaImm64 _ _ _ d s _ _ i _ => put d ((get s).add (Int32.ofUInt32 i))
  | _ =>
    let m := op.defRegMask
    if m &&& ((1 : UInt16) <<< 10) != 0 then blank
    else (List.range 10).foldl (fun out r => if m &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) vs

/-- Abstract register values just before slot `pc` of the basic block starting at `start`. -/
def valuesAt (ir : PackedIrProg) (start pc : Nat) : Array Val :=
  let clean := (Array.replicate 11 Val.none).set! 10 (.frame 0)
  let rec go : Nat → Nat → Array Val → Array Val
    | 0, _, _ => clean
    | f + 1, q, vs =>
      if q == pc then vs else if q > pc then clean else
      let op := ir.getSlot q
      go f (q + max 1 op.slotStride) (after op vs)
  go (pc - start + 1) start clean

def sideOf (frameSize : Nat) (len : Nat) : Val → Side
  | .none => .any
  | .frame o => if len != 0 && -(frameSize : Int) ≤ o && o + (len : Int) ≤ 0 then .frame else .any
  | .const c =>
    let i := c >>> 32
    if 1 ≤ i && i ≤ 3 then .region i.toUInt8 else .any

/-- Two operands proven not to overlap in `[0, len)`. -/
def disjoint (len : Nat) (a b : Val) (x y : Side) : Bool :=
  match a, b, x, y with
  | .frame o, .frame p, .frame, .frame => o + (len : Int) ≤ p || p + (len : Int) ≤ o
  | _, _, .frame, .region i | _, _, .region i, .frame => i != 2
  | _, _, .region i, .region j => i != j
  | _, _, _, _ => false

/-- Constant lengths that receive specialized straight-line/unrolled code. -/
def ownLen (k : Kind) (n : UInt64) : Bool :=
  match k with
  | .copy | .move => 8 ≤ n && n < 2750
  | .set => 16 ≤ n && n < 2750
  | .cmp => 16 ≤ n && n ≤ 64 && n % 16 == 0

/-- Wrapper kind and callee slot if slot `pc` is a specializable direct call to a memory wrapper. -/
def kindAt (ir : PackedIrProg) (pc : Nat) : Option (Kind × UInt32) :=
  match ir.getSlot pc with
  | .callImm t =>
    if ir.version.manualStackFrameBump || ir.cfg.enableStackFrameGaps ||
        ir.cfg.stackFrameSize != 4096 || ir.cfg.maxCallDepth < 1 || ir.cfg.maxCallDepth > 128 then
      none
    else
      (shapeAt ir t.toNat).map fun k => (k, t)
  | _ => none

/-- Compute the shared-routine key for a direct call at `pc` inside the block starting at `start`. -/
def callAt (ir : PackedIrProg) (start pc : Nat) : Option Key :=
  match kindAt ir pc with
  | none => none
  | some (k, t) =>
    let vs := valuesAt ir start pc
    let v1 := vs[1]!
    let v2 := vs[2]!
    let whole : Key := ⟨k, 0, .any, .any, 0, false, t⟩
    match vs[3]! with
    | .const n =>
      if !ownLen k n then some whole else
      let a := sideOf 4096 n.toNat v1
      let b := sideOf 4096 n.toNat v2
      match k, v2 with
      | .set, .const c => if c < 256 then some ⟨k, n.toUInt32, a, .any, c.toUInt8, true, t⟩ else some whole
      | .set, _ => some whole
      | .cmp, _ => some ⟨k, n.toUInt32, a, b, 0, true, t⟩
      | _, _ => some ⟨k, n.toUInt32, a, b, 0, disjoint n.toNat v1 v2 a b, t⟩
    | _ => some whole

/-! ## 3. Native x86-64 Routines (`r15 = cu` ABI)

On entry (`CALL stub`):
- `[rsp + 0]` = return IP into caller block;
- `[rsp + 16]` = `ctx`; `[rsp + 40]` = caller `r10`; `[rsp + 48]` = `call_depth`; `[rsp + 56]` = `entry_rsp`.
- `rcx` = caller `pc` (must survive untouched until `depth` passes);
- `r15` = remaining CU after caller's `.callImm` (must survive untouched until we commit);
- Guest `r0..r9` in `rbx, rdi, rsi, r8..r14`; `rbp` = `x64FrameTop`.
- Free scratch: `rax`, `rdx`, `xmm0..xmm7` (and `rcx` after `depth`, `rbx` after all checks pass). -/

def lOut : Nat := 90

/-- `CMP qword [rsp + d], imm8` (`d < 128`, `i < 128`). -/
def cmpRsp8 (d i : UInt8) : List Byte := [0x48#8, 0x83#8, 0x7C#8, 0x24#8, d.toBitVec, i.toBitVec]
/-- `PCMPEQB a, b`, `PAND a, b`, `PMOVMSKB eax, a`, `PUNPCKLQDQ a, b`, `XORPS a, b` for `xmm0..xmm7`. -/
def pcmpeqb (a b : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0x74#8, modrmByte 3 a.val b.val]
def pand (a b : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0xDB#8, modrmByte 3 a.val b.val]
def pmovmskb (a : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0xD7#8, modrmByte 3 0 a.val]
def punpcklqdq (a b : Fin 8) : List Byte := [0x66#8, 0x0F#8, 0x6C#8, modrmByte 3 a.val b.val]
def xorps (a b : Fin 8) : List Byte := [0x0F#8, 0x57#8, modrmByte 3 a.val b.val]

/-- Host-leave gate: without `TRJITT_HOST_ANSWER_MEM` (`ctx.halt_pc == -2`), jump to `lOut`. -/
def gate : List Asm := [
  .ins (mov64rm rdx rsp 16), .ins cmpMemLeave, .jcc .ne lOut]

/-- Call-depth guard: caller may go one frame deeper (`call_depth < maxCallDepth - 1`). -/
def depth (deepest : UInt8) : List Asm := [.ins (cmpRsp8 48 deepest), .jcc .ae lOut]

/-- Budget guard: from 0 up to `units` left the real wrapper runs and stops where it should. The test has no sign:
    below 0 it passes, and the next exit or test of the meter ends the run without units. -/
def budget (units : Nat) : List Asm := [.ins (alu64ri32 .cmp r15 (Int32.ofNat units)), .jcc .b lOut]

/-- Alignment check for `memcmp`'s result word `[r10 + 4092]`: `(r10 & 3) == 0`. -/
def cmpAlign : List Asm := [.ins (mov64rm rax rsp 40), .ins (test64ri32 rax 3), .jcc .ne lOut]

def tblOf (store : Bool) : Int32 := if store then 136 else 56

/-- Single 16-bit guess-way probe at `disp` (`0x118` for `row0`, `0x11A` for `row1`). -/
def findExtWay (va out : X64Reg) (store : Bool) (n : Int32) (disp : Int32)
    (lHere lMissWay lBack : Nat) : List Asm :=
  [.lbl lHere, .ins (mov64rr out va), .ins (shift64imm .shr out guessShift),
   .ins (alu32ri32 .and out guessMask), .ins (add64rm out rsp 16),
   .ins (movzx16rm rax out disp), .ins (mov64rm out rsp 16),
   .ins (cmp64rm rax out ctxOffExtRegionsCount), .jcc .ae lMissWay,
   .ins (shift64imm .shl rax 5), .ins (add64rm rax out ctxOffExtRegionsPtr),
   .ins (mov64rr out va), .ins (sub64rm out rax 0), .jcc .b lMissWay,
   .ins (alu64ri32 .add out n), .ins (cmp64rm out rax 8), .jcc .a lMissWay] ++
  (if store then
     [.ins (mov32rm out rax 24), .ins (alu32ri32 .and out 3), .ins (alu32ri32 .cmp out 1),
      .jcc .ne lMissWay, .ins (mov64rr out va), .ins (sub64rm out rax 0)]
   else [.ins (alu64ri32 .sub out n)]) ++
  [.ins (add64rm out rax 16), .jmp lBack]

/-- Resolve `[va, va + n)` into host pointer `out`, else branch to `lOut`. Clobbers `rax` and `out`. -/
def find (va out : X64Reg) (s : Side) (store : Bool) (n : Int32) (l : Nat) : List Asm × List Asm :=
  let tbl := tblOf store
  match s with
  | .frame =>
    -- Always read `roWinTbl[2].base` (`56 + 32 = 88`), which holds `stack_ptr - 0x200000000`
    -- even if a host left `stack_wptr == NULL` with `stack_wlen == 0`.
    ([.ins (mov64rm out rsp 56), .ins (mov64rm out out 88), .ins (alu64rr .add out va)], [])
  | .region i =>
    let e := tbl + 16 * Int32.ofNat i.toNat
    ([.ins (mov64rm out rsp 56), .ins (mov32rr rax va), .ins (alu64ri32 .add rax n),
      .ins (cmp64rm rax out (e + 8)), .jcc .a lOut,
      .ins (mov64rm out out e), .ins (alu64rr .add out va)], [])
  | .any =>
    -- Row 4 covers the flat input prefix. Check the full span against the
    -- selected read or write row before trying the external regions.
    ([.ins (mov64rr out va), .ins (shift64imm .shr out 32), .ins (alu32ri32 .cmp out 4),
      .jcc .a lOut,
      .ins (shift32imm .shl out 4), .ins (add64rm out rsp 56),
      .ins (mov32rr rax va), .ins (alu64ri32 .add rax n), .ins (cmp64rm rax out (tbl + 8)),
      .jcc .a l, .ins (mov64rm out out tbl), .ins (alu64rr .add out va), .lbl (l + 1)],
     -- A flat miss still needs a checked external mapping to succeed.
     findExtWay va out store n ctxOffRegionGuess l (l + 20) (l + 1) ++
     findExtWay va out store n ctxOffRegionGuessHi (l + 20) lOut (l + 1))

/-- Branch to `lOut` if `[r1, r1 + n)` and `[r2, r2 + n)` overlap. -/
def overlap (n : Int32) : List Asm := [
  .ins (mov64rr rax rdi), .ins (alu64rr .sub rax rsi),
  .ins (alu64ri32 .add rax (n - 1)), .ins (alu64ri32 .cmp rax (2 * n - 2)), .jcc .be lOut]

/-- Offsets of `w`-byte chunks covering `[0, n)`, with the final chunk flush with `n`. -/
def pieces (w n : Nat) : List Nat :=
  (List.range (n / w)).map (· * w) ++ (if n % w == 0 then [] else [n - w])

def xmm (i : Nat) : Fin 8 := Fin.ofNat 8 i

/-- Load up to 8 16-byte chunks into `xmm0..xmm7` before storing them. -/
def movePieces : Nat → List Nat → List Asm
  | 0, _ => []
  | f + 1, ps =>
    if ps.isEmpty then [] else
    let now := (ps.take 8).zipIdx
    now.map (fun (d, i) => .ins (movupsRm (xmm i) rcx (Int32.ofNat d))) ++
    now.map (fun (d, i) => .ins (movupsMr rdx (Int32.ofNat d) (xmm i))) ++
    movePieces f (ps.drop 8)

/-- Copy `n` bytes (`8 ≤ n < 2750`) from `rcx` to `rdx`. -/
def moveBody (n : Nat) : List Asm :=
  if n < 16 then
    if n == 8 then [.ins (mov64rm rax rcx 0), .ins (mov64mr rdx 0 rax)]
    else [.ins (mov64rm rax rcx 0), .ins (mov64rm rbx rcx (Int32.ofNat (n - 8))),
          .ins (mov64mr rdx 0 rax), .ins (mov64mr rdx (Int32.ofNat (n - 8)) rbx)]
  else if n ≤ 256 then movePieces 3 (pieces 16 n)
  else
    [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60] ++ movePieces 1 (pieces 16 64) ++
    [.ins (alu64ri32 .add rcx 64), .ins (alu64ri32 .add rdx 64),
     .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
    (let r := n % 64
     if r == 0 then []
     else if r < 16 then
       [.ins (movupsRm 0 rcx (Int32.ofInt ((r : Int) - 16))),
        .ins (movupsMr rdx (Int32.ofInt ((r : Int) - 16)) 0)]
     else movePieces 1 (pieces 16 r))

/-- Fill `n` bytes (`16 ≤ n < 2750`) at `rdx` with constant byte `c`. -/
def setBody (n : Nat) (c : UInt8) : List Asm :=
  let st (d : Int) : Asm := .ins (movupsMr rdx (Int32.ofInt d) 0)
  (if c == 0 then [.ins (xorps 0 0)]
   else [.ins (mov64ri rax (0x0101010101010101 * c.toUInt64)),
         .ins (movqXmmFromGprBytes 0 rax), .ins (punpcklqdq 0 0)]) ++
  (if n ≤ 256 then (pieces 16 n).map fun (d : Nat) => st (d : Int)
   else
    [.ins (mov32ri rax (UInt32.ofNat (n / 64))), .lbl 60, st 0, st 16, st 32, st 48,
     .ins (alu64ri32 .add rdx 64), .ins (alu32ri32 .sub rax 1), .jcc .ne 60] ++
    (let r := n % 64
     if r == 0 then []
     else if r < 16 then [st ((r : Int) - 16)]
     else (pieces 16 r).map fun (d : Nat) => st (d : Int)))

/-- Debit `units`, set `r0 := r1`, and return to caller block. -/
def doneDst (units : Nat) : List Asm :=
  [.ins (alu64ri32 .sub r15 (Int32.ofNat units)), .ins (mov64rr rbx rdi), .ins ret]

/-- Zero the `memcmp` result word `[r10 + 4092]` before reading operands (matches wrapper semantics
    when an operand aliases that word). -/
def clearCmp (res : Int32) : Asm := .ins (mov32mi rbp res 0)

/-- Commit `memcmp`: mark host-stack depth watermark (`own_stack`), debit 18 CU, set `r0` and
    `r4 := r10 + 4092`, and return. -/
def doneCmp (result : List Byte) : List Asm := [
  .ins (mov64mr rsp (-96) rsp), .ins (alu64ri32 .sub r15 18), .ins result,
  .ins (mov64rm r9 rsp 40), .ins (alu64ri32 .add r9 4092), .ins ret]

/-- Store non-zero `eax` result to `[rbp + res]` and finish `memcmp`. -/
def storeCmp (res : Int32) : List Asm := .ins (mov32mr rbp res rax) :: doneCmp (movsxd rbx rax)

/-- Compare `n` bytes (`16 ≤ n ≤ 64`, `16 ∣ n`) at `rdx` and `rcx`: fast 8-byte pre-check
    followed by SSE2 `PCMPEQB`/`PAND`/`PMOVMSKB`, falling to exact byte-diff scan on mismatch. -/
def cmpBody (n : Nat) (res : Int32) : List Asm × List Asm :=
  let ps := pieces 16 (min n 64)
  let one (i d : Nat) : List Asm :=
    [.ins (movupsRm (xmm (i + 1)) rdx (Int32.ofNat d)),
     .ins (movupsRm 7 rcx (Int32.ofNat d)),
     .ins (pcmpeqb (xmm (i + 1)) 7)] ++
    (if i == 0 then [] else [.ins (pand 1 (xmm (i + 1)))])
  ([clearCmp res, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71] ++
   (ps.zipIdx.map fun (d, i) => one i d).flatten ++
   [.ins (pmovmskb 1), .ins (alu32ri32 .sub rax 0xFFFF), .jcc .ne 70] ++
   doneCmp (mov64rr rbx rax),
   [.lbl 70, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rcx 0), .jcc .ne 71,
    .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rcx 8), .jmp 70,
    .lbl 71, .ins (bsf64rr rax rax), .ins (shift32imm .shr rax 3),
    .ins (alu64rr .add rdx rax), .ins (alu64rr .add rcx rax),
    .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rcx 0), .ins (alu32rr .sub rax rcx)] ++
   storeCmp res)

/-- Variable-length (`len = 0`, runtime length in `r3` = `r8`) routines reusing `X64MemRoutine`. -/
def wholeCode (k : Kind) (deepest : UInt8) (res : Int32) (load store : UInt32) : List Asm :=
  let enter' : List Asm := [
    .ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx),
    frame, .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss]
  let undo : List Asm := [
    .lbl lMiss, .ins (movqGprFromXmmBytes rcx 1), .ins (movqGprFromXmmBytes rbx 2),
    .ins (pop64 rax), .jmp lOut]
  let pop : Asm := .ins (alu64ri32 .add rsp 8)
  gate ++ depth deepest ++ budget k.units ++
  (match k with | .cmp => cmpAlign | _ => []) ++
  enter' ++
  match k with
  | .copy | .move =>
    [.ins (test64rr r8 r8), .jcc .e lMiss,
     .ins (mov64rr rax rdi), .ins (alu64rr .sub rax rsi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss,
     .ins (mov64rr rax rsi), .ins (alu64rr .sub rax rdi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss] ++
    look rdi rdx 136 20 21 ++ look rsi rbx 56 22 23 ++ copyMove ++
    [.lbl lDone, pop] ++ doneDst k.units ++
    viaExt rdi rdx store 20 21 ++ viaExt rsi rbx load 22 23 ++ undo
  | .set =>
    [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss] ++ look rdi rdx 136 28 29 ++ setFill ++
    [.lbl lDone, pop, .ins (alu32ri32 .and rsi 255)] ++ doneDst k.units ++
    viaExt rdi rdx store 28 29 ++ undo
  | .cmp =>
    [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss] ++
    look rdi rdx 56 24 25 ++ look rsi rbx 56 26 27 ++ clearCmp res :: cmpDiff ++
    [pop] ++ storeCmp res ++ viaExt rdi rdx load 24 25 ++ viaExt rsi rbx load 26 27 ++ undo

/-- Full routine assembly up to `lOut`. -/
def code (k : Key) (deepest : UInt8) (bias : Nat) (load store : UInt32) : List Asm :=
  let res : Int32 := Int32.ofNat (4092 + bias)
  let n := k.len.toNat
  let i32 := Int32.ofNat n
  if n == 0 then wholeCode k.kind deepest res load store else
  match k.kind with
  | .copy | .move =>
    let d := find rdi rdx k.dst true i32 80
    let s := find rsi rcx k.src false i32 82
    gate ++ depth deepest ++ budget k.kind.units ++
      (if k.apart then [] else overlap i32) ++ d.1 ++ s.1 ++ moveBody n ++ doneDst k.kind.units ++ d.2 ++ s.2
  | .set =>
    let d := find rdi rdx k.dst true i32 80
    gate ++ depth deepest ++ budget k.kind.units ++ d.1 ++ setBody n k.fill ++ doneDst k.kind.units ++ d.2
  | .cmp =>
    let d := find rdi rdx k.dst false i32 80
    let s := find rsi rcx k.src false i32 82
    let c := cmpBody n res
    gate ++ depth deepest ++ budget k.kind.units ++ cmpAlign ++ d.1 ++ s.1 ++ c.1 ++ c.2 ++ d.2 ++ s.2

/-- Resolved items of the routine for `k`, ending in `jmp pro`. -/
def memCallItems (k : Key) (deepest : UInt8) (bias : Nat) (load store pro : UInt32) : List Item :=
  let cs := code k deepest bias load store ++ [.lbl lOut]
  resolve (labelAt · 0 cs) 0 cs ++ [.rel [0xE9#8] pro]

/-- Emit the routine for `k` into `b`; `pro` is the prologue target of `k.callee`. -/
def emit (b : CodeBuf) (k : Key) (deepest : UInt8) (bias : Nat) (load store pro : UInt32) : CodeBuf :=
  let cs := code k deepest bias 0 1 ++ [.lbl lOut]
  let b := (resolve (labelAt · 0 cs) 0 cs).foldl (emitPiece load store) b
  (emitX64List b [0xE9#8]).emitRel32Fixup pro fixupKindRel32

end Trjitt.Backend.X64MemCall
