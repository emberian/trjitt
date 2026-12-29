import Trjitt.Backend.X64EmitOps
import Trjitt.SvmSyscalls

/-!
# The memory system calls in machine code

`memItems` is the code in front of the syscall trampoline that answers `sol_memcpy_`,
`sol_memmove_`, `sol_memset_` and `sol_memcmp_` itself. It runs where the trampoline is called:
the syscall's hash in `eax`, its pc in `ecx`, the guest's registers in theirs. It answers a call
when no slice is empty, every slice lies inside one region with the access the call needs, the charge is the base
charge of 10 units and the meter covers it. For every other call it puts back what it used and
falls into the trampoline, which asks the host: so errors, copy-on-write, longer charges and
overlapping operands stay with the host.

A slice is looked up in the window tables of the entry frame first (`look`), then by the shared
resolver of further input regions (`viaExt`). Sizes were chosen by what mainnet programs call:
of 4.1 million calls in 193 blocks, 98% of the compares are of 32 bytes, half of the copies are
of 33 to 128 bytes, and 0.03% cost more than the base charge.
-/

/-! ## Pieces of code, and four encodings -/

namespace Trjitt.Backend.X64CallKit

open ZellicX86 Trjitt.Emit.X64Encoder

/-- A piece of emitted code: fixed bytes, or an opcode with a `rel32` field aimed at a target. -/
inductive Item where
  | ins (bs : List Byte)
  | rel (opc : List Byte) (tid : UInt32)

def Item.len : Item → Nat
  | .ins bs => bs.length
  | .rel opc _ => opc.length + 4

/-- Bytes of a run of items. -/
def itemsLen (is : List Item) : Nat := (is.map Item.len).sum

end Trjitt.Backend.X64CallKit

namespace Trjitt.Backend.X64XmmProofs

open ZellicX86 Trjitt.Emit.X64Encoder

/-- `MOVQ xmm, r64` (`66 REX.W 0F 6E /r`): the XMM index is ModRM.reg, the GPR is r/m. -/
def movqXmmFromGprBytes (x : Fin 16) (gpr : X64Reg) : List Byte :=
  [0x66#8, rexByte true (x.val ≥ 8) false (gpr.val ≥ 8), 0x0F#8, 0x6E#8, modrmByte 3 x.val gpr.val]

/-- `MOVQ r64, xmm` (`66 REX.W 0F 7E /r`): same operand placement, opposite direction. -/
def movqGprFromXmmBytes (gpr : X64Reg) (x : Fin 16) : List Byte :=
  [0x66#8, rexByte true (x.val ≥ 8) false (gpr.val ≥ 8), 0x0F#8, 0x7E#8, modrmByte 3 x.val gpr.val]

end Trjitt.Backend.X64XmmProofs

namespace Trjitt.Backend.X64SsePubkey

open ZellicX86 Trjitt.Emit.X64Encoder

/-- `MOVUPS xmm, [base + disp]` for `xmm0..xmm7` and a base below `r8`. -/
def movupsRm (x : Fin 8) (base : X64Reg) (disp : Int32) : List Byte :=
  [0x0F#8, 0x10#8] ++ encodeMemRM x.val base disp

end Trjitt.Backend.X64SsePubkey

namespace Trjitt.Backend.X64MemFill

open ZellicX86 Trjitt.Emit.X64Encoder

/-- `MOVUPS [base + disp], xmm` for `xmm0..xmm7` and a base below `r8`. -/
def movupsMr (base : X64Reg) (disp : Int32) (x : Fin 8) : List Byte :=
  [0x0F#8, 0x11#8] ++ encodeMemRM x.val base disp

end Trjitt.Backend.X64MemFill

namespace Trjitt.Backend.X64MemRoutine

open ZellicX86 Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64SsePubkey (movupsRm)
open Trjitt.Backend.X64MemFill (movupsMr)
open Trjitt.Backend.X64XmmProofs
open Trjitt.SvmSyscalls
open Trjitt.Tactics.FrameSpec (CodeBuf)

/-! ## Code with labels -/

/-- An instruction, a branch to a label, a label, or a call of another routine of the image. -/
inductive Asm where
  | ins (bs : List Byte)
  | jcc (cc : X64Cond) (l : Nat)
  | jmp (l : Nat)
  | lbl (l : Nat)
  | call (tid : UInt32)

def Asm.len : Asm → Nat
  | .ins bs => bs.length
  | .jcc _ _ => 6
  | .jmp _ => 5
  | .lbl _ => 0
  | .call _ => 5

/-- The offset of label `l` in code that starts at `k`. -/
def labelAt (l : Nat) : Nat → List Asm → Nat
  | k, [] => k
  | k, .lbl m :: cs => if m = l then k else labelAt l k cs
  | k, c :: cs => labelAt l (k + c.len) cs

/-- The displacement from the end of a branch at `f` to `t`. -/
def toward (f t : Nat) : Int32 := Int32.ofInt ((t : Int) - (f : Int))

/-- The code from offset `k` on, with branches resolved by `L`. -/
def resolve (L : Nat → Nat) : Nat → List Asm → List Item
  | _, [] => []
  | k, .ins bs :: cs => .ins bs :: resolve L (k + bs.length) cs
  | k, .jcc cc l :: cs => .ins (jccRel32 cc (toward (k + 6) (L l))) :: resolve L (k + 6) cs
  | k, .jmp l :: cs => .ins (jmpRel32 (toward (k + 5) (L l))) :: resolve L (k + 5) cs
  | k, .lbl _ :: cs => resolve L k cs
  | k, .call t :: cs => .rel [0xE8#8] t :: resolve L (k + 5) cs

/-! ## Pieces -/

/-- `BSF r64, r64`. -/
def bsf64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0xBC#8, modrmByte 3 dst.val src.val]

/-- The base charge, and the first length that costs more. -/
def memUnits : Int32 := 10
def memLimit : Int32 := 2750

def lMiss : Nat := 8
def lDone : Nat := 7

/-- The entry frame, where the window tables are. -/
def frame : Asm := .ins (mov64rm rcx rsp 64)

/-- Save what a miss has to put back, and test meter and length. -/
def enter : List Asm := [
  .ins (push64 rax), .ins (movqXmmFromGprBytes 1 rcx), .ins (movqXmmFromGprBytes 2 rbx), frame,
  .ins (alu64ri32 .cmp r15 memUnits), .jcc .b lMiss,
  .ins (alu64ri32 .cmp r8 memLimit), .jcc .ae lMiss]

/-- `out :=` the host address of `[va, va + r8)` by the window table at `tbl`; else to `ext`. -/
def look (va out : X64Reg) (tbl : Int32) (ext back : Nat) : List Asm := [
  .ins (mov32rr rax va), .ins (alu64rr .add rax r8),
  .ins (mov64rr out va), .ins (shift64imm .shr out 32),
  .ins (alu64ri32 .cmp out 4), .jcc .a ext,
  .ins (shift64imm .shl out 4), .ins (alu64rr .add out rcx),
  .ins (cmp64rm rax out (tbl + 8)), .jcc .a ext,
  .ins (mov64rm out out tbl), .ins (alu64rr .add out va), .lbl back]

/-- `out :=` the host address of `[va, va + r8)` by the resolver of further input regions. -/
def viaExt (va out : X64Reg) (tid : UInt32) (ext back : Nat) : List Asm := [
  .lbl ext, .ins (mov64rr rax va), .ins (mov64rr rcx r8), .call tid,
  .ins (test64rr rax rax), .jcc .e lMiss, .ins (mov64rr out rax), frame, .jmp back]

/-- `out :=` the host address of a read slice `[va, va + r8)` by the resolver, falling back to
    `lazy` (which calls `translateLoad` so `TRJITT_EXT_REGION_LAZY_READ` entries are upgraded). -/
def viaExtLoad (va out : X64Reg) (tid : UInt32) (ext lazy back : Nat) : List Asm := [
  .lbl ext, .ins (mov64rr rax va), .ins (mov64rr rcx r8), .call tid,
  .ins (test64rr rax rax), .jcc .e lazy, .ins (mov64rr out rax), frame, .jmp back]

/-- Upgrade an unopened `TRJITT_EXT_REGION_LAZY_READ` read slice via `translateLoad` (`tl`):
    pop the pushed syscall hash into `xmm0` (`translateLoad` preserves all 16 `xmm` low qwords and
    expects `rsp` at the routine's entry depth), call `tl` with `rax = va` and `rcx = r8`, push the
    hash back, branch to `lMiss` on `0`, else store `out := rax` and reload `rcx := entry_rsp`. -/
def lazyHead (va out : X64Reg) (tl : UInt32) (lazy : Nat) : List Asm := [
  .lbl lazy, .ins (pop64 rax), .ins (movqXmmFromGprBytes 0 rax),
  .ins (mov64rr rax va), .ins (mov64rr rcx r8), .call tl,
  .ins (movqGprFromXmmBytes rcx 0), .ins (push64 rcx),
  .ins (test64rr rax rax), .jcc .e lMiss, .ins (mov64rr out rax), frame]

/-- Re-verify `c.toNat % 2^32 + 4 ≤ wrTbl[stack].len` after a `translateLoad` table refresh. -/
def stackRecheck : List Asm := [
  .ins (mov32rr rax r9), .ins (alu64ri32 .add rax 4),
  .ins (cmp64rm rax rcx 176), .jcc .a lMiss]

/-- Cold lazy-read fallback for `sol_memcpy_` / `sol_memmove_` source (`rsi -> rbx`), re-resolving
    destination (`rdi -> rdx`) under the post-callback layout before rejoining `copyMove` (`23`). -/
def lazyCopy2 (tl extStore : UInt32) : List Asm :=
  lazyHead rsi rbx tl 62 ++
  look rdi rdx 136 70 71 ++ [.jmp 23] ++ viaExt rdi rdx extStore 70 23

/-- Cold lazy-read fallback for `sol_memcmp_` first operand (`rdi -> rdx`), re-verifying the stack
    result row before continuing to the second operand (`25`). -/
def lazyCmp1 (tl : UInt32) : List Asm :=
  lazyHead rdi rdx tl 64 ++ stackRecheck ++ [.jmp 25]

/-- Cold lazy-read fallback for `sol_memcmp_` second operand (`rsi -> rbx`), re-verifying the stack
    result row and re-resolving the first operand (`rdi -> rdx`) under the post-callback layout
    before rejoining `cmpDiff` (`27`). -/
def lazyCmp2 (tl extLoad : UInt32) : List Asm :=
  lazyHead rsi rbx tl 66 ++ stackRecheck ++
  look rdi rdx 56 72 73 ++ [.jmp 27] ++ viaExt rdi rdx extLoad 72 27

def copy16 (d : Int32) : List Asm := [.ins (movupsRm 0 rbx d), .ins (movupsMr rdx d 0)]
def copy8 (d : Int32) : List Asm := [.ins (mov64rm rax rbx d), .ins (mov64mr rdx d rax)]
def set8 (d : Int32) : List Asm := [.ins (mov64mr rdx d rax)]

/-- From the front of both buffers to their ends. -/
def toEnd (n : X64Reg) : List Asm := [.ins (alu64rr .add rbx n), .ins (alu64rr .add rdx n)]

def dispatch : List Asm := [
  .ins (alu32ri32 .cmp rax (Int32.ofUInt32 SYS_SOL_MEMCPY)), .jcc .e 1,
  .ins (alu32ri32 .cmp rax (Int32.ofUInt32 SYS_SOL_MEMCMP)), .jcc .e 2,
  .ins (alu32ri32 .cmp rax (Int32.ofUInt32 SYS_SOL_MEMSET)), .jcc .e 3,
  .ins (alu32ri32 .cmp rax (Int32.ofUInt32 SYS_SOL_MEMMOVE)), .jcc .ne 9]

/-- `rdx`, `rbx` := the host addresses of destination and source, which must not overlap. -/
def copyFind : List Asm :=
  .lbl 1 :: enter ++ [.ins (test64rr r8 r8), .jcc .e lMiss,
  .ins (mov64rr rax rdi), .ins (alu64rr .sub rax rsi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss,
  .ins (mov64rr rax rsi), .ins (alu64rr .sub rax rdi), .ins (alu64rr .cmp rax r8), .jcc .b lMiss] ++
  look rdi rdx 136 20 21 ++ look rsi rbx 56 22 23

/-- `r8` bytes from `rbx` to `rdx`. -/
def copyMove : List Asm :=
  [.ins (alu64ri32 .cmp r8 128), .jcc .a 30, .ins (alu64ri32 .cmp r8 64), .jcc .a 31,
   .ins (alu64ri32 .cmp r8 32), .jcc .a 32, .ins (alu64ri32 .cmp r8 16), .jcc .a 33,
   .ins (alu64ri32 .cmp r8 8), .jcc .ae 34,
   -- up to 7 bytes, one at a time
   .ins (mov64rr rcx r8),
   .lbl 35, .ins (alu64ri32 .sub rcx 1), .jcc .b lDone,
   .ins (movzx8rm rax rbx 0), .ins (mov8mr rdx 0 rax),
   .ins (alu64ri32 .add rbx 1), .ins (alu64ri32 .add rdx 1), .jmp 35] ++
  -- 8 to 16, 17 to 32, 33 to 64, 65 to 128: a half from the front and a half from the end
  .lbl 34 :: copy8 0 ++ toEnd r8 ++ copy8 (-8) ++ .jmp lDone ::
  .lbl 33 :: copy16 0 ++ toEnd r8 ++ copy16 (-16) ++ .jmp lDone ::
  .lbl 32 :: copy16 0 ++ copy16 16 ++ toEnd r8 ++ copy16 (-32) ++ copy16 (-16) ++ .jmp lDone ::
  .lbl 31 :: copy16 0 ++ copy16 16 ++ copy16 32 ++ copy16 48 ++ toEnd r8 ++
    copy16 (-64) ++ copy16 (-48) ++ copy16 (-32) ++ copy16 (-16) ++ .jmp lDone ::
  -- more: blocks of 32, and the last 32
  .lbl 30 :: .ins (mov64rr rcx r8) ::
  .lbl 36 :: copy16 0 ++ copy16 16 ++
    [.ins (alu64ri32 .add rbx 32), .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32),
     .ins (alu64ri32 .cmp rcx 32), .jcc .a 36] ++ toEnd rcx ++ copy16 (-32) ++ copy16 (-16) ++
  [.jmp lDone]

/-- `rdx`, `rbx` := the host addresses of the operands. The result has to go to the stack, where
    its host address is aligned exactly when its guest address is. -/
def cmpFind : List Asm :=
  .lbl 2 :: enter ++ [
  .ins (alu64ri32 .cmp r8 8), .jcc .b lMiss,
  .ins (mov32rr rax r9), .ins (alu64ri32 .add rax 4),
  .ins (mov64rr rdx r9), .ins (shift64imm .shr rdx 32), .ins (alu64ri32 .cmp rdx 2), .jcc .ne lMiss,
  .ins (cmp64rm rax rcx 176), .jcc .a lMiss, .ins (test64ri32 r9 3), .jcc .ne lMiss] ++
  look rdi rdx 56 24 25 ++ look rsi rbx 56 26 27

/-- The dynamic syscall has already checked both spans. For a 32-byte key, compare
    four unaligned words without pointer updates. A first-word mismatch has the
    base and XOR ready for BSF. Later mismatches restart the ordered scan.
    On equality the fourth XOR supplies the zero result directly. -/
def cmpKey : List Asm := [
  .ins (alu64ri32 .cmp r8 32), .jcc .ne 43,
  .ins (mov64rm rax rdx 0), .ins (xor64rm rax rbx 0), .jcc .ne 41,
  .ins (mov64rm rax rdx 8), .ins (xor64rm rax rbx 8), .jcc .ne 43,
  .ins (mov64rm rax rdx 16), .ins (xor64rm rax rbx 16), .jcc .ne 43,
  .ins (mov64rm rax rdx 24), .ins (xor64rm rax rbx 24), .jcc .e 42,
  .lbl 43]

/-- `rax :=` the difference of the first pair of bytes that differ. -/
def cmpDiff : List Asm := [
  .ins (mov64rr rcx r8),
  .lbl 40, .ins (mov64rm rax rdx 0), .ins (xor64rm rax rbx 0), .jcc .ne 41,
  .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .add rbx 8), .ins (alu64ri32 .sub rcx 8),
  .ins (alu64ri32 .cmp rcx 8), .jcc .a 40,
  -- the last eight bytes; those before them are equal
  .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
  .ins (mov64rm rax rdx (-8)), .ins (xor64rm rax rbx (-8)), .jcc .e 42,
  .ins (alu64ri32 .sub rdx 8), .ins (alu64ri32 .sub rbx 8),
  .lbl 41, .ins (bsf64rr rcx rax), .ins (shift64imm .shr rcx 3),
  .ins (alu64rr .add rdx rcx), .ins (alu64rr .add rbx rcx),
  .ins (movzx8rm rax rdx 0), .ins (movzx8rm rcx rbx 0), .ins (alu64rr .sub rax rcx),
  .lbl 42]

/-- The result to where `r9` points, on the stack. -/
def cmpStore : List Asm :=
  [frame, .ins (mov64rm rcx rcx 168), .ins (alu64rr .add rcx r9), .ins (mov32mr rcx 0 rax), .jmp lDone]

def setFind : List Asm :=
  .lbl 3 :: enter ++ [.ins (alu64ri32 .cmp r8 8), .jcc .b lMiss] ++ look rdi rdx 136 28 29

/-- `r8` bytes at `rdx`, eight or more, to the low byte of `rsi`. -/
def setFill : List Asm := [
  .ins (mov64rr rax rsi), .ins (alu32ri32 .and rax 255), .ins (mov64ri rcx 0x0101010101010101),
  .ins (imul64rr rax rcx), .ins (mov64rr rcx r8),
  .lbl 50, .ins (alu64ri32 .cmp rcx 32), .jcc .b 51] ++
  set8 0 ++ set8 8 ++ set8 16 ++ set8 24 ++ [
  .ins (alu64ri32 .add rdx 32), .ins (alu64ri32 .sub rcx 32), .jmp 50,
  .lbl 51, .ins (alu64ri32 .cmp rcx 8), .jcc .b 52] ++ set8 0 ++ [
  .ins (alu64ri32 .add rdx 8), .ins (alu64ri32 .sub rcx 8), .jmp 51,
  -- An exact multiple of eight has no partial tail.
  .lbl 52, .ins (alu64ri32 .cmp rcx 0), .jcc .e lDone,
  .ins (alu64rr .add rdx rcx)] ++ set8 (-8)

/-- Charge the call, `r0 := 0`, and back to the site. -/
def leave : List Asm := [
  .lbl lDone, .ins (alu64ri32 .add rsp 8), .ins (alu64ri32 .sub r15 memUnits),
  .ins (alu32rr .xor rbx rbx), .ins ret]

/-- Put everything back and jump past the cold lazy-read blocks into the trampoline. -/
def refuse : List Asm := [
  .lbl lMiss, .ins (movqGprFromXmmBytes rcx 1), .ins (movqGprFromXmmBytes rbx 2), .ins (pop64 rax),
  .jmp 9]

def memCode (extLoad extStore translateLoad : UInt32) : List Asm :=
  dispatch ++ copyFind ++ copyMove ++ cmpFind ++ cmpKey ++ cmpDiff ++ cmpStore ++ setFind ++ setFill ++ leave ++
  viaExt rdi rdx extStore 20 21 ++ viaExtLoad rsi rbx extLoad 22 62 23 ++
  viaExtLoad rdi rdx extLoad 24 64 25 ++ viaExtLoad rsi rbx extLoad 26 66 27 ++
  viaExt rdi rdx extStore 28 29 ++ refuse ++
  lazyCopy2 translateLoad extStore ++ lazyCmp1 translateLoad ++ lazyCmp2 translateLoad extLoad ++
  [.lbl 9]

/-- The code in front of the trampoline. -/
def memItems (extLoad extStore translateLoad : UInt32) : List Item :=
  resolve (labelAt · 0 (memCode extLoad extStore translateLoad)) 0
    (memCode extLoad extStore translateLoad)

/-! ## The host's leave -/

/-- The word of the context that lets the image answer: `halt_pc`. The value -2 at entry says that the
    host's callback would answer the four calls as the built-in handler does; no halt leaves that
    value there. -/
def memLeave : Int32 := 0xC0

/-- `CMP qword [rdx + memLeave], -2`. The imm8 is sign extended to the full word. -/
def cmpMemLeave : List Byte :=
  [0x48#8, 0x83#8] ++ encodeMemRM 7 rdx memLeave ++ [0xFE#8]

/-- Without the host's leave the call goes on to the trampoline, behind `len` more bytes. -/
def gateItems (len : Nat) : List Item := [
  .ins (mov64rm rdx rsp 16), .ins cmpMemLeave,
  .ins (jccRel32 .ne (Int32.ofInt len))]

def frontItems (extLoad extStore translateLoad : UInt32) : List Item :=
  gateItems 1643 ++ memItems extLoad extStore translateLoad

/-! ## Emission -/

/-- The routine with its three callees named 0, 1 and 2, resolved once. -/
def frontCode : List Item := frontItems 0 1 2

def aim (extLoad extStore t : UInt32) : UInt32 := if t == 0 then extLoad else extStore

def emitPiece (extLoad extStore : UInt32) (b : CodeBuf) : Item → CodeBuf
  | .ins bs => emitX64List b bs
  | .rel opc t => (emitX64List b opc).emitRel32Fixup (aim extLoad extStore t) fixupKindRel32

def aim3 (extLoad extStore translateLoad t : UInt32) : UInt32 :=
  if t == 0 then extLoad else if t == 1 then extStore else translateLoad

def emitPiece3 (extLoad extStore translateLoad : UInt32) (b : CodeBuf) : Item → CodeBuf
  | .ins bs => emitX64List b bs
  | .rel opc t =>
      (emitX64List b opc).emitRel32Fixup (aim3 extLoad extStore translateLoad t) fixupKindRel32

/-- Append `frontItems extLoad extStore translateLoad`. -/
def emitX64MemFront (b : CodeBuf) (extLoad extStore translateLoad : UInt32) : CodeBuf :=
  frontCode.foldl (emitPiece3 extLoad extStore translateLoad) b

/-! ### Pre-baked `frontCode` Template (`1` `ByteArray` copy + `9` fixup pushes) -/

private def packItems : List Item → ByteArray × List (Nat × UInt32)
  | [] => (ByteArray.empty, [])
  | .ins bs :: cs =>
    let head := pushByteList ByteArray.empty bs
    let (tail, rels) := packItems cs
    (head ++ tail, rels.map fun (off, t) => (head.size + off, t))
  | .rel opc t :: cs =>
    let pre := pushByteList ByteArray.empty opc
    let head := CodeBuf.appendWord pre 0
    let (tail, rels) := packItems cs
    (head ++ tail, (pre.size, t) :: rels.map fun (off, u) => (head.size + off, u))

private def applyFrontRels (e0 e1 e2 : UInt32) (base : Nat) :
    List (Nat × UInt32) → Trjitt.Tactics.FrameSpec.FixupSlab → Trjitt.Tactics.FrameSpec.FixupSlab
  | [], fx => fx
  | (off, t) :: rs, fx =>
    applyFrontRels e0 e1 e2 base rs
      (CodeBuf.pushFixup fx (base + off).toUInt32 (aim3 e0 e1 e2 t) fixupKindRel32)

private theorem applyFrontRels_map (e0 e1 e2 : UInt32) (base shift : Nat)
    (rels : List (Nat × UInt32)) (fx : Trjitt.Tactics.FrameSpec.FixupSlab) :
    applyFrontRels e0 e1 e2 base (rels.map fun (off, t) => (shift + off, t)) fx =
      applyFrontRels e0 e1 e2 (base + shift) rels fx := by
  induction rels generalizing fx with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨off, t⟩
    simp only [List.map_cons, applyFrontRels, Nat.add_assoc, ih]

private theorem foldl_emitPiece3_eq_pack (e0 e1 e2 : UInt32) (cs : List Item) (b : CodeBuf) :
    cs.foldl (emitPiece3 e0 e1 e2) b =
      ⟨b.bytes ++ (packItems cs).1, b.pcOffs,
       applyFrontRels e0 e1 e2 b.bytes.size (packItems cs).2 b.fixupData⟩ := by
  induction cs generalizing b with
  | nil =>
    cases b
    simp [packItems, applyFrontRels, ba_append_empty]
  | cons item cs ih =>
    cases item with
    | ins bs =>
      dsimp only [List.foldl, emitPiece3, packItems]
      rw [ih]
      rcases b with ⟨bytes, pcs, fx⟩
      have hb : pushByteList bytes bs = bytes ++ pushByteList ByteArray.empty bs := by
        simpa [ba_append_empty] using ba_pushByteList_append bytes ByteArray.empty bs
      have hsz : (pushByteList bytes bs).size = bytes.size + (pushByteList ByteArray.empty bs).size := by
        rw [hb, ByteArray.size_append]
      dsimp only [emitX64List, CodeBuf.withBytes]
      rw [hsz, ← applyFrontRels_map, hb, ba_append_assoc]
    | rel opc t =>
      dsimp only [List.foldl, emitPiece3, packItems]
      rw [ih]
      rcases b with ⟨bytes, pcs, fx⟩
      have hb0 : pushByteList bytes opc = bytes ++ pushByteList ByteArray.empty opc := by
        simpa [ba_append_empty] using ba_pushByteList_append bytes ByteArray.empty opc
      have hsz0 : (pushByteList bytes opc).size = bytes.size + (pushByteList ByteArray.empty opc).size := by
        rw [hb0, ByteArray.size_append]
      have hb1 : CodeBuf.appendWord (pushByteList bytes opc) 0 =
          bytes ++ CodeBuf.appendWord (pushByteList ByteArray.empty opc) 0 := by
        rw [hb0, ba_appendWord_append]
      have hsz1 : (CodeBuf.appendWord (pushByteList bytes opc) 0).size =
          bytes.size + (CodeBuf.appendWord (pushByteList ByteArray.empty opc) 0).size := by
        rw [hb1, ByteArray.size_append]
      dsimp only [emitX64List, CodeBuf.withBytes, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE]
      rw [hsz0, hsz1, ← applyFrontRels_map, hb1, ba_append_assoc]
      rfl

private def frontBytes : ByteArray := (packItems frontCode).1
private def frontRels : List (Nat × UInt32) := (packItems frontCode).2

private def emitX64MemFrontFast (b : CodeBuf) (extLoad extStore translateLoad : UInt32) : CodeBuf :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ =>
    let sz := bytes.size
    ⟨bytes ++ frontBytes, pcOffs, applyFrontRels extLoad extStore translateLoad sz frontRels fixups⟩

@[csimp] theorem emitX64MemFront_eq_fast : @emitX64MemFront = @emitX64MemFrontFast := by
  funext b e0 e1 e2
  unfold emitX64MemFront emitX64MemFrontFast frontBytes frontRels
  rw [foldl_emitPiece3_eq_pack]

#trjitt_verify_axioms emitX64MemFront_eq_fast

end Trjitt.Backend.X64MemRoutine
