-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdStepper
import Trjitt.SvmSyscalls

/-!
# The memory system calls in ARM64 code

`emitMemFront` is the code in front of the syscall helper that answers `sol_memcpy_`, `sol_memmove_`,
`sol_memset_` and `sol_memcmp_` itself, without the C callback and without spilling the guest's
registers. It runs where the helper is called: the hash in `xTmp1`, the guest's registers in theirs.

It answers a call when the host allows it (`ctx->halt_pc`, as on x86-64), no slice is empty, every
slice lies inside one region with the access the call needs, the charge is the base charge of 10 units
and the meter covers it. Every other call falls into the helper behind it with the registers it came
with, so errors, copy-on-write, longer charges and host calls stay in one place. A `sol_memmove_` may
overlap: the copy then runs from the end.

A slice is looked up in the region tables at `x29` first, then by the search over further input
regions (`emitArm64ExtFast`).
-/

namespace Trjitt.Backend.Arm64MemRoutine

open Trjitt.Sbpf Trjitt.Backend Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper
open Trjitt.SvmSyscalls

/-! ## Code with labels -/

/-- An instruction, a branch to a label, a label, or `n` words that somebody else writes. -/
inductive Asm where
  | ins (w : BitVec 32)
  | bc (c : BitVec 4) (l : Nat)
  | bz (rt : BitVec 5) (l : Nat)
  | bnz (rt : BitVec 5) (l : Nat)
  | b (l : Nat)
  | bl (l : Nat)
  | lbl (l : Nat)
  | gap (n : Nat)

def Asm.len : Asm → Nat
  | .lbl _ => 0
  | .gap n => n
  | _ => 1

/-- The word at which label `l` is, in code that starts at word `k`. -/
def labelAt (l : Nat) : Nat → List Asm → Nat
  | k, [] => k
  | k, .lbl m :: cs => if m = l then k else labelAt l k cs
  | k, c :: cs => labelAt l (k + c.len) cs

/-- Word `j` seen from word `k`. -/
def dist (n k j : Nat) : BitVec n := BitVec.ofInt n ((j : Int) - (k : Int))

/-- The words from word `k` on, with labels resolved by `L`. -/
def resolve (L : Nat → Nat) : Nat → List Asm → List (BitVec 32)
  | _, [] => []
  | k, .ins w :: cs => w :: resolve L (k + 1) cs
  | k, .bc c l :: cs => encodeBcond c (dist 19 k (L l)) :: resolve L (k + 1) cs
  | k, .bz rt l :: cs => encodeCbz64 rt (dist 19 k (L l)) :: resolve L (k + 1) cs
  | k, .bnz rt l :: cs => encodeCbnz64 rt (dist 19 k (L l)) :: resolve L (k + 1) cs
  | k, .b l :: cs => encodeB (dist 26 k (L l)) :: resolve L (k + 1) cs
  | k, .bl l :: cs => encodeBl (dist 26 k (L l)) :: resolve L (k + 1) cs
  | k, .lbl _ :: cs => resolve L k cs
  | k, .gap n :: cs => resolve L (k + n) cs

/-! ## Registers and labels -/

abbrev xR0 : BitVec 5 := 1#5
abbrev xR1 : BitVec 5 := 2#5
abbrev xR2 : BitVec 5 := 3#5
abbrev xR3 : BitVec 5 := 4#5
abbrev xR4 : BitVec 5 := 5#5

def lOut : Nat := 0
def lMiss : Nat := 1
def lDone : Nat := 2
def lRead : Nat := 3
def lWrite : Nat := 4

/-! ## Pieces -/

/-- Leave, a meter of 10 units, and 1 to 2749 bytes. The leave is `2 ^ 64 - 2` in `ctx->halt_pc`. -/
def enter : List Asm := [
  .ins (encodeLdr64 xTmp2 xCtx 24#12), .ins (encodeAddsImm64 31#5 xTmp2 2#12), .bc Cond.ne lOut,
  .ins (Arm64Emit.encodeCmpImm64 xCu 10#12), .bc Cond.cc lOut,
  .ins (encodeSubImm64 xTmp2 xR3 1#12), .ins (Arm64Emit.encodeCmpImm64 xTmp2 2749#12), .bc Cond.cs lOut]

/-- Compare the hash. -/
def isHash (h : UInt32) (c : BitVec 4) (l : Nat) : List Asm := [
  .ins (encodeMovz64 xTmp2 (h.toBitVec.extractLsb' 0 16) 0#2), .ins (encodeMovk64 xTmp2 (h.toBitVec.extractLsb' 16 16) 1#2),
  .ins (encodeCmpReg64 xTmp1 xTmp2), .bc c l]

def dispatch : List Asm :=
  isHash SYS_SOL_MEMCMP Cond.eq 11 ++ isHash SYS_SOL_MEMSET Cond.eq 12 ++ isHash SYS_SOL_MEMMOVE Cond.eq 10 ++
  isHash SYS_SOL_MEMCPY Cond.ne lOut

/-- `sol_memcpy_` may not overlap: the helper reports it. -/
def apart : List Asm := [
  .ins (encodeSubReg64 xTmp2 xR1 xR2), .ins (encodeCmpReg64 xTmp2 xR3), .bc Cond.cc lOut,
  .ins (encodeSubReg64 xTmp2 xR2 xR1), .ins (encodeCmpReg64 xTmp2 xR3), .bc Cond.cc lOut]

/-- The link register and the hash. -/
def save : Asm := .ins (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))
def restore : Asm := .ins (encodeLdp64Post 30#5 xTmp1 31#5 2#7)

/-- `xTmp1 :=` the host address of the `r3` bytes at `va`; to `lMiss` without one. -/
def find (va : BitVec 5) (routine : Nat) : List Asm := [
  .ins (encodeMovReg64 xTmp1 va), .bl routine, .bz xTmp1 lMiss]

/-- Both slices: the one at `r1` to `xWin0`, the one at `r2` to `xTmp1`, the length to `xTmp2`. -/
def findBoth (routine : Nat) : List Asm :=
  save :: find xR1 routine ++ .ins (encodeMovReg64 xWin0 xTmp1) :: find xR2 lRead ++ [.ins (encodeMovReg64 xTmp2 xR3)]

/-- One round over `n` bytes: leave to `next` below `n`, else run `body` and count. -/
def round (n : BitVec 12) (next : Nat) (body : List (BitVec 32)) : List Asm :=
  .ins (Arm64Emit.encodeCmpImm64 xTmp2 n) :: .bc Cond.cc next :: (body ++ [encodeSubImm64 xTmp2 xTmp2 n]).map .ins

/-- Rounds of 16 bytes, then one each of 8, 4, 2 and 1. Uses the labels `l` to `l + 5`. -/
def rounds (l : Nat) (pair : List (BitVec 32)) (one : MemWidth → BitVec 12 → List (BitVec 32)) : List Asm :=
  .lbl l :: round 16#12 (l + 1) pair ++ .b l ::
  .lbl (l + 1) :: round 8#12 (l + 2) (one .b8 8#12) ++
  .lbl (l + 2) :: round 4#12 (l + 3) (one .b4 4#12) ++
  .lbl (l + 3) :: round 2#12 (l + 4) (one .b2 2#12) ++
  .lbl (l + 4) :: round 1#12 (l + 5) (one .b1 1#12) ++ [.lbl (l + 5)]

/-- Rounds of 64 bytes, four times `pair`, in front of `rounds next`. -/
def long (l next : Nat) (pair : List (BitVec 32)) : List Asm :=
  .lbl l :: round 64#12 next (pair ++ (pair ++ (pair ++ pair))) ++ [.b l]

def up2 (n : BitVec 12) : List (BitVec 32) := [encodeAddImm64 xTmp1 xTmp1 n, encodeAddImm64 xWin0 xWin0 n]
def down2 (n : BitVec 12) : List (BitVec 32) := [encodeSubImm64 xTmp1 xTmp1 n, encodeSubImm64 xWin0 xWin0 n]
def move16 : List (BitVec 32) := [encodeLdp64Signed xTmp3 xWin1 xTmp1 0#7, encodeStp64Signed xTmp3 xWin1 xWin0 0#7]
def move (w : MemWidth) : List (BitVec 32) := [encodeLoadWidth w xTmp3 xTmp1 0#12, encodeStoreWidth w xTmp3 xWin0 0#12]

/-- To `13` if the destination starts inside the source. -/
def inside : List Asm := [.ins (encodeSubReg64 xTmp3 xWin0 xTmp1), .ins (encodeCmpReg64 xTmp3 xTmp2), .bc Cond.cc 13]
/-- The end of the way up, and both pointers to the ends. -/
def toEnds : List Asm := [.b lDone, .lbl 13, .ins (encodeAddReg64 xTmp1 xTmp1 xTmp2), .ins (encodeAddReg64 xWin0 xWin0 xTmp2)]

/-- `sol_memmove_`, and `sol_memcpy_` behind its check. A destination that starts inside the source is filled from the end. -/
def copy : List Asm :=
  .lbl 10 :: findBoth lWrite ++ inside ++ long 14 20 (move16 ++ up2 16#12) ++ rounds 20 (move16 ++ up2 16#12) (fun w n => move w ++ up2 n) ++ toEnds ++
  rounds 30 (down2 16#12 ++ move16) (fun w n => down2 n ++ move w) ++ [.b lDone]

/-- `sol_memcmp_`: the result has to go to the stack, where its host address is aligned exactly when its guest address is. -/
def resultFits : List Asm := [
  .ins (encodeUbfx64 xTmp2 xR4 32 32), .ins (Arm64Emit.encodeCmpImm64 xTmp2 2#12), .bc Cond.ne lOut,
  .ins (encodeUbfx64 xTmp2 xR4 0 2), .bnz xTmp2 lOut,
  .ins (encodeUbfx64 xTmp2 xR4 0 32), .ins (encodeAddImm64 xTmp2 xTmp2 4#12), .ins (encodeLdr64 xTmp3 29#5 15#12),
  .ins (encodeCmpReg64 xTmp3 xTmp2), .bc Cond.cc lOut]

/-- Eight bytes at a time while they agree. -/
def sameWords : List Asm := [
  .lbl 40, .ins (Arm64Emit.encodeCmpImm64 xTmp2 8#12), .bc Cond.cc 41,
  .ins (encodeLoadWidth .b8 xTmp3 xWin0 0#12), .ins (encodeLoadWidth .b8 xWin1 xTmp1 0#12),
  .ins (encodeCmpReg64 xTmp3 xWin1), .bc Cond.ne 41,
  .ins (encodeAddImm64 xTmp1 xTmp1 8#12), .ins (encodeAddImm64 xWin0 xWin0 8#12), .ins (encodeSubImm64 xTmp2 xTmp2 8#12), .b 40]

/-- `xTmp3 :=` the difference of the first pair of bytes that differ. -/
def sameBytes : List Asm := [
  .lbl 41, .ins (encodeMovz64 xTmp3 0#16 0#2),
  .lbl 42, .bz xTmp2 43,
  .ins (encodeLoadWidth .b1 xTmp3 xWin0 0#12), .ins (encodeLoadWidth .b1 xWin1 xTmp1 0#12),
  .ins (encodeSubReg64 xTmp3 xTmp3 xWin1), .bnz xTmp3 43,
  .ins (encodeAddImm64 xTmp1 xTmp1 1#12), .ins (encodeAddImm64 xWin0 xWin0 1#12), .ins (encodeSubImm64 xTmp2 xTmp2 1#12), .b 42]

/-- The result to where `r4` points, on the stack. -/
def putResult : List Asm := [
  .lbl 43, .ins (encodeLdr64 xWin1 29#5 14#12), .ins (encodeAddReg64 xWin1 xWin1 xR4), .ins (encodeStr32 xTmp3 xWin1 0#12), .b lDone]

def compare : List Asm := .lbl 11 :: resultFits ++ findBoth lRead ++ sameWords ++ sameBytes ++ putResult

/-- `sol_memset_`: eight copies of the byte in `xTmp3`. -/
def spread : List Asm := [
  .ins (encodeUbfx64 xTmp3 xR2 0 8), .ins (encodeAddReg64 xTmp3 xTmp3 xTmp3 0#2 8#6), .ins (encodeAddReg64 xTmp3 xTmp3 xTmp3 0#2 16#6),
  .ins (encodeAddReg64 xTmp3 xTmp3 xTmp3 0#2 32#6), .ins (encodeMovReg64 xTmp2 xR3)]
def set16 : List (BitVec 32) := [encodeStp64Signed xTmp3 xTmp3 xTmp1 0#7, encodeAddImm64 xTmp1 xTmp1 16#12]
def set (w : MemWidth) (n : BitVec 12) : List (BitVec 32) := [encodeStoreWidth w xTmp3 xTmp1 0#12, encodeAddImm64 xTmp1 xTmp1 n]

def fill : List Asm := .lbl 12 :: save :: find xR1 lWrite ++ spread ++ long 15 50 set16 ++ rounds 50 set16 set

/-- Charge the call, `r0 := 0`, and the frame pointer from `r10`: the cold stepper relies on the helper for it. The word that takes the
    fixed frame's 4,096 bytes off (`topWord`) is left out here. -/
def leave : List Asm := [
  .lbl lDone, restore, .ins (encodeSubImm64 xCu xCu 10#12), .ins (encodeMovz64 xR0 0#16 0#2),
  .ins (encodeLdr64 xTmp1 xCtx 15#12), .ins (encodeMovz64 xTmp2 2#16 2#2), .ins (encodeSubReg64 xTmp2 11#5 xTmp2),
  .ins (encodeAddReg64 xFrameTop xTmp1 xTmp2)]

/-- `SUB xFrameTop, xFrameTop, #4096` for a fixed frame, `#0` without one. -/
def topWord (fixed : Bool) : BitVec 32 := encodeSubImm64 xFrameTop xFrameTop (if fixed then 1#12 else 0#12) 1#1

/-- Exit code 0, and back to the site. -/
def back : List Asm := [.ins (encodeMovz64 xTmp1 0#16 0#2), .ins (encodeRet 30#5)]

def refuse : List Asm := [.lbl lMiss, restore, .b lOut]

/-- `xTmp1 :=` the host address of the `r3` bytes at `xTmp1` by the table `off` bytes above `x29`; the search behind it goes on. -/
def lookup (l e : Nat) (off : BitVec 7) : List Asm := [
  .lbl l, .ins (encodeUbfx64 xTmp3 xTmp1 32 32), .ins (Arm64Emit.encodeCmpImm64 xTmp3 4#12), .bc Cond.hi e,
  .ins (encodeAddReg64 xTmp3 29#5 xTmp3 0#2 4#6), .ins (encodeLdp64Signed xTmp3 xTmp2 xTmp3 off),
  .ins (encodeUbfx64 xWin1 xTmp1 0 32), .ins (encodeAddReg64 xWin1 xWin1 xR3), .ins (encodeCmpReg64 xTmp2 xWin1), .bc Cond.cc e,
  .ins (encodeAddReg64 xTmp1 xTmp3 xTmp1), .ins (encodeRet 30#5),
  .lbl e, .ins (encodeMovReg64 xTmp2 xR3)]

/-- No region serves the slice. -/
def none' : List Asm := [.ins (encodeMovz64 xTmp1 0#16 0#2), .ins (encodeRet 30#5)]

/-! ## The whole -/

/-- Up to `topWord`, up to the search for a readable slice, between the searches, and behind the one for a writable slice. -/
def part0 : List Asm := enter ++ dispatch ++ apart ++ copy ++ compare ++ fill ++ leave
def part1 : List Asm := back ++ refuse ++ lookup lRead 5 0#7
def part2 : List Asm := none' ++ lookup lWrite 6 10#7
def part3 : List Asm := none' ++ [.lbl lOut]

def memCode : List Asm := part0 ++ .gap 1 :: part1 ++ .gap (measureArm64ExtFastWords false) :: part2 ++ .gap (measureArm64ExtFastWords true) :: part3

def lens (cs : List Asm) : Nat := (cs.map Asm.len).sum

def words0 : List (BitVec 32) := resolve (labelAt · 0 memCode) 0 part0
def words1 : List (BitVec 32) := resolve (labelAt · 0 memCode) (lens part0 + 1) part1
def words2 : List (BitVec 32) := resolve (labelAt · 0 memCode) (lens part0 + 1 + lens part1 + measureArm64ExtFastWords false) part2
def words3 : List (BitVec 32) := resolve (labelAt · 0 memCode) (lens part0 + 1 + lens part1 + measureArm64ExtFastWords false + lens part2 + measureArm64ExtFastWords true) part3

/-- The code in front of the syscall helper. -/
def emitMemFront (b : CodeBuf) (fixed : Bool) : CodeBuf :=
  let b := (b.emitArm64Words words0).emitArm64Word (topWord fixed)
  let b := emitArm64ExtFast (b.emitArm64Words words1) false
  let b := emitArm64ExtFast (b.emitArm64Words words2) true
  b.emitArm64Words words3

end Trjitt.Backend.Arm64MemRoutine
