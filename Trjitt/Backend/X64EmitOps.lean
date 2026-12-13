import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.X64IsaLemmas
import Trjitt.Backend.X64CodeBuf
import Trjitt.Emit.ConstDiv

/-!
# Zen 5 Straight-Line Code Generation Primitives (`Trjitt.Backend.X64EmitOps`)

Single-source straight-line Zen 5 x86-64 `CodeBuf` emitters consumed directly by `X64Emit` and
proved directly by `X64Proofs` (`0` mirror functions, `0` `String` labels, `0` intermediate
`List Byte` allocations on hot paths):

- **Zen 5 Register ABI (`X64IsaLemmas`):**
  * `r0..r9` permanently pinned in `rbx, rdi, rsi, r8..r14`.
  * `rbp` (`x64FrameTop`) = `stack_ptr + (r10 - 0x200000000)` (`1`-instruction `.fastFrame*`!).
  * `r15` (`x64Cu`) = compute-unit counter (`1` coalesced `SUB` per block).
  * `rdx` (`x64Win0`), `rcx` (`x64Win1`) = live window host pointers (`1`-instruction `.fastWin*`!).
  * `rax` = primary scratch.
- **Uniform 16-Byte-Aligned Host Stack Frame (at every call depth `0..maxCallDepth`):**
  * `[rsp + 0]`  = return IP (`0` at depth `0`, hardware `CALL` return IP at depth `> 0`)
  * `[rsp + 8]`  = `ctx : TrjittNativeCtx*`
  * `[rsp + 16]` = `win0` spill slot (written ONLY when `g0.clobbersHostReg = true`)
  * `[rsp + 24]` = `win1` spill slot (written ONLY when `g1.clobbersHostReg = true`)
  * `[rsp + 32]` = current frame's guest `r10` virtual address
  * `[rsp + 40]` = current `call_depth` (`0` at entry)
  * `[rsp + 48]` = `entry_rsp` (depth-`0` `rsp` for 1-instruction `MOV rsp, [rsp + 48]` fault unwind)
- **Complete `TrjittNativeCtx` (`sizeof = 0x118 = 280` bytes):**
  * `+0x00..+0x50` `regs[0..10]`, `+0x58` `cu`, `+0x60` `exit_code`, `+0x64` `syscall_id`,
  * `+0x68..+0xA0` `rodata/stack/heap/input` `(ptr, len)`, `+0xA8` `rodata_vaddr`,
  * `+0xB0` `syscall_trampoline`, `+0xB8` `user_data`, `+0xC0` `halt_pc`,
  * `+0xC8..+0xF0` `stack/heap/input` `(wptr, wlen)`,
  * `+0xF8` `fault_vaddr`, `+0x100` `fault_len`, `+0x104` `fault_kind`,
  * `+0x108` `ext_regions_ptr`, `+0x110` `ext_regions_count`.
-/

namespace Trjitt.Backend.X64EmitOps

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.ConstDiv
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf

/-! ## 1. `TrjittNativeCtx` & Host Stack Layout Constants -/

abbrev ctxOffRegs            : Int32 := 0x00
abbrev ctxOffCu              : Int32 := 0x58
abbrev ctxOffExitCode        : Int32 := 0x60
abbrev ctxOffSyscallId       : Int32 := 0x64
abbrev ctxOffRodataPtr       : Int32 := 0x68
abbrev ctxOffRodataLen       : Int32 := 0x70
abbrev ctxOffStackPtr        : Int32 := 0x78
abbrev ctxOffStackLen        : Int32 := 0x80
abbrev ctxOffHeapPtr         : Int32 := 0x88
abbrev ctxOffHeapLen         : Int32 := 0x90
abbrev ctxOffInputPtr        : Int32 := 0x98
abbrev ctxOffInputLen        : Int32 := 0xA0
abbrev ctxOffRodataVaddr     : Int32 := 0xA8
abbrev ctxOffSyscallTramp    : Int32 := 0xB0
abbrev ctxOffUserData        : Int32 := 0xB8
abbrev ctxOffHaltPc          : Int32 := 0xC0
abbrev ctxOffStackWptr       : Int32 := 0xC8
abbrev ctxOffStackWlen       : Int32 := 0xD0
abbrev ctxOffHeapWptr        : Int32 := 0xD8
abbrev ctxOffHeapWlen        : Int32 := 0xE0
abbrev ctxOffInputWptr       : Int32 := 0xE8
abbrev ctxOffInputWlen       : Int32 := 0xF0
abbrev ctxOffFaultVaddr      : Int32 := 0xF8
abbrev ctxOffFaultLen        : Int32 := 0x100
abbrev ctxOffFaultKind       : Int32 := 0x104
abbrev ctxOffExtRegionsPtr   : Int32 := 0x108
abbrev ctxOffExtRegionsCount : Int32 := 0x110

/-- Canonical `fault_kind` ordinals written to `ctx + 0x104`. -/
abbrev faultKindNone           : UInt8 := 0
abbrev faultKindLoadAv         : UInt8 := 1
abbrev faultKindStoreAv        : UInt8 := 2
abbrev faultKindStackGapAv     : UInt8 := 3
abbrev faultKindDivZero        : UInt8 := 4
abbrev faultKindDivOverflow    : UInt8 := 5
abbrev faultKindUnsupported    : UInt8 := 6

/-- Uniform per-frame host stack offsets (identical at every call depth `0..maxCallDepth`). -/
abbrev frameOffRetAddr   : Int32 := 0
abbrev frameOffCtx       : Int32 := 8
abbrev frameOffWin0Spill : Int32 := 16
abbrev frameOffWin1Spill : Int32 := 24
abbrev frameOffGuestR10  : Int32 := 32
abbrev frameOffCallDepth : Int32 := 40
abbrev frameOffEntryRsp  : Int32 := 48
abbrev entryFrameBytes   : Int32 := 56
abbrev calleeHeaderBytes : Int32 := 48

/-- Invert an x86-64 condition code (exact bit-0 flip). -/
@[inline] def invertCond : X64Cond → X64Cond
  | .o  => .no | .no => .o
  | .b  => .ae | .ae => .b
  | .e  => .ne | .ne => .e
  | .be => .a  | .a  => .be
  | .s  => .ns | .ns => .s
  | .p  => .np | .np => .p
  | .l  => .ge | .ge => .l
  | .le => .g  | .g  => .le

@[simp] theorem invertCond_invert (cc : X64Cond) : invertCond (invertCond cc) = cc := by
  cases cc <;> rfl

/-- Host register for a live window slot (`0 → rdx`, `1 → rcx`, `2 → rbp`). -/
@[inline] def winHostReg (winSlot : UInt8) : X64Reg :=
  if winSlot == 0 then x64Win0
  else if winSlot == 1 then x64Win1
  else x64FrameTop

/-- Load a guest register `r` (`0..10`) into a chosen destination host register `dst`.
    For `r = 10` reads `[rsp + 32]` (`guest_r10`), avoiding any `ctx` reload! -/
@[inline] def emitLoadGuestReg (b : CodeBuf) (dst : X64Reg) (r : Reg) : CodeBuf :=
  if r.toNat < 10 then
    let hr := hostRegOf r
    if hr == dst then b else emitMov64rr b dst hr
  else
    emitMov64rm b dst rsp frameOffGuestR10

/-- Resolve a guest source operand (`r < 10` in-place; `r = 10` materialized into `scratch`). -/
@[inline] def resolveGuestSrc (b : CodeBuf) (r : Reg) (scratch : X64Reg) : CodeBuf × X64Reg :=
  if r.toNat < 10 then (b, hostRegOf r)
  else (emitMov64rm b scratch rsp frameOffGuestR10, scratch)

/-- Materialize a 64-bit constant into `dst` using the shortest Zen 5 encoding:
    `0 → XOR r32, r32 (2-3 B)`, `[1, 2^32) → MOV r32, imm32 (5-6 B)`,
    `[-2^31, -1] → MOV r64, imm32 (7 B)`, else `MOVABS r64, imm64 (10 B)`. -/
@[inline] def emitImm64Compact (b : CodeBuf) (dst : X64Reg) (v : UInt64) : CodeBuf :=
  if v == 0 then
    emitAlu32rr b .xor dst dst
  else if v < 0x100000000 then
    emitMov32ri b dst v.toUInt32
  else if v ≥ 0xFFFFFFFF80000000 then
    emitMov64ri32 b dst (Int32.ofUInt32 v.toUInt32)
  else
    emitMov64ri b dst v

/-- Materialize a sign-extended 32-bit immediate (`sext32To64 imm`) compactly into `dst`. -/
@[inline] def emitSext32Compact (b : CodeBuf) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  if imm == 0 then
    emitAlu32rr b .xor dst dst
  else if imm.toInt ≥ 0 then
    emitMov32ri b dst imm.toUInt32
  else
    emitMov64ri32 b dst imm

/-- Emit a single-instruction 1/2/4/8-byte memory load `dst := mem[base + disp]`. -/
@[inline] def emitMemLoadWidth (b : CodeBuf) (w : MemWidth) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  match w with
  | .b1 => emitMovzx8rm b dst base disp
  | .b2 => emitMovzx16rm b dst base disp
  | .b4 => emitMov32rm b dst base disp
  | .b8 => emitMov64rm b dst base disp

/-- Emit a single-instruction 1/2/4/8-byte memory store `mem[base + disp] := src`. -/
@[inline] def emitMemStoreWidth (b : CodeBuf) (w : MemWidth) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  match w with
  | .b1 => emitMov8mr b base disp src
  | .b2 => emitMov16mr b base disp src
  | .b4 => emitMov32mr b base disp src
  | .b8 => emitMov64mr b base disp src

/-- Emit a 1-instruction `fastFrameLoad`: `dst := mem[rbp + off]` (`4–7 B`, `0` bounds check!). -/
@[inline] def emitX64FastFrameLoad (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) : CodeBuf :=
  if dst.toNat < 10 then
    emitMemLoadWidth b w (hostRegOf dst) x64FrameTop (Int32.ofInt off.toInt)
  else b

/-- Emit a 1-instruction `fastFrameStoreReg`: `mem[rbp + off] := src` (`4–7 B`, `0` bounds check!). -/
@[inline] def emitX64FastFrameStoreReg (b : CodeBuf) (w : MemWidth) (src : Reg) (off : Int16) : CodeBuf :=
  let (b1, hSrc) := resolveGuestSrc b src rax
  emitMemStoreWidth b1 w x64FrameTop (Int32.ofInt off.toInt) hSrc

/-- Emit a `fastFrameStoreImm`: `mem[rbp + off] := sext32(imm)` (`0` bounds check!). -/
@[inline] def emitX64FastFrameStoreImm (b : CodeBuf) (w : MemWidth) (off : Int16) (imm : Int32) : CodeBuf :=
  let disp := Int32.ofInt off.toInt
  match w with
  | .b4 => emitMov32mi b x64FrameTop disp imm.toUInt32
  | _ =>
    let b1 := emitSext32Compact b rax imm
    emitMemStoreWidth b1 w x64FrameTop disp rax

/-- Emit a 1-instruction `fastWinLoad`: `dst := mem[winReg + delta]` (`0` `test rcx; je`!). -/
@[inline] def emitX64FastWinLoad (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (dst : Reg) (delta : UInt16) : CodeBuf :=
  if dst.toNat < 10 then
    emitMemLoadWidth b w (hostRegOf dst) (winHostReg winSlot) (Int32.ofInt delta.toNat)
  else b

/-- Emit a 1-instruction `fastWinStoreReg`: `mem[winReg + delta] := src` (`0` `test rcx; je`!). -/
@[inline] def emitX64FastWinStoreReg (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (src : Reg) (delta : UInt16) : CodeBuf :=
  let (b1, hSrc) := resolveGuestSrc b src rax
  emitMemStoreWidth b1 w (winHostReg winSlot) (Int32.ofInt delta.toNat) hSrc

/-- Emit a `fastWinStoreImm`: `mem[winReg + delta] := sext32(imm)` (`0` `test rcx; je`!). -/
@[inline] def emitX64FastWinStoreImm (b : CodeBuf) (winSlot : UInt8) (w : MemWidth) (delta : UInt16) (imm : Int32) : CodeBuf :=
  let disp := Int32.ofInt delta.toNat
  let wr := winHostReg winSlot
  match w with
  | .b4 => emitMov32mi b wr disp imm.toUInt32
  | _ =>
    let b1 := emitSext32Compact b rax imm
    emitMemStoreWidth b1 w wr disp rax

/-! ## 2. Granlund-Montgomery Constant Division & Modulo on Zen 5 (`0` 30-Cycle `DIV`!) -/

/-- Emit verified 64-bit unsigned constant division `dst := dst / d` using `ConstDiv.Udiv64Magic`.
    Uses ONLY `rax` and `rdx` (preserving `rcx` and all other guest registers!). -/
def emitX64ConstUdiv64Plan (b : CodeBuf) (dst : X64Reg) (plan : Udiv64Magic) : CodeBuf :=
  match plan with
  | .one => b
  | .pow2 k => emitShift64imm b .shr dst k.toUInt8
  | .mulShift m sh =>
    let b := emitImm64Compact b rax m
    let b := emitMul64 b dst
    let b := emitMov64rr b dst rdx
    if sh == 0 then b else emitShift64imm b .shr dst sh.toUInt8
  | .mulAddShift mLow sh =>
    let b := emitImm64Compact b rax mLow
    let b := emitMul64 b dst
    let b := emitAlu64rr b .sub dst rdx
    let b := emitShift64imm b .shr dst 1
    let b := emitAlu64rr b .add dst rdx
    if sh ≤ 1 then b else emitShift64imm b .shr dst (sh - 1).toUInt8

/-- Emit verified 64-bit unsigned constant modulo `dst := dst % d` using `ConstDiv.Udiv64Magic`.
    Uses ONLY `rax` and `rdx` (preserving `rcx` and all other guest registers!). -/
def emitX64ConstUmod64Plan (b : CodeBuf) (dst : X64Reg) (d : UInt64) (plan : Udiv64Magic) : CodeBuf :=
  match plan with
  | .one => emitAlu32rr b .xor dst dst
  | .pow2 k =>
    if k == 8 then emitMovzx8_64 b dst dst
    else if k == 16 then emitMovzx16_64 b dst dst
    else if k == 32 then emitMov32rr b dst dst
    else if k < 31 then emitAlu64ri32 b .and dst (Int32.ofInt ((1 <<< k) - 1))
    else
      let b := emitImm64Compact b rax (((1 : UInt64) <<< k.toUInt64) - 1)
      emitAlu64rr b .and dst rax
  | .mulShift m sh =>
    let b := emitImm64Compact b rax m
    let b := emitMul64 b dst
    let b := if sh == 0 then b else emitShift64imm b .shr rdx sh.toUInt8
    let b :=
      if d < 0x80000000 then emitImul64rri32 b rdx rdx (Int32.ofInt d.toNat)
      else
        let b := emitImm64Compact b rax d
        emitImul64rr b rdx rax
    emitAlu64rr b .sub dst rdx
  | .mulAddShift mLow sh =>
    let b := emitImm64Compact b rax mLow
    let b := emitMul64 b dst
    let b := emitMov64rr b rax dst
    let b := emitAlu64rr b .sub rax rdx
    let b := emitShift64imm b .shr rax 1
    let b := emitAlu64rr b .add rax rdx
    let b := if sh ≤ 1 then b else emitShift64imm b .shr rax (sh - 1).toUInt8
    let b :=
      if d < 0x80000000 then emitImul64rri32 b rax rax (Int32.ofInt d.toNat)
      else
        let b := emitImm64Compact b rdx d
        emitImul64rr b rax rdx
    emitAlu64rr b .sub dst rax

/-- Emit verified 32-bit unsigned constant division `dst := zext32(dst.toUInt32 / d)`.
    Zero post-shift `MUL64` for all non-power-of-two 32-bit divisors! Uses ONLY `rax`, `rdx`. -/
def emitX64ConstUdiv32Plan (b : CodeBuf) (dst : X64Reg) (plan : Udiv32Magic) : CodeBuf :=
  match plan with
  | .one => emitMov32rr b dst dst
  | .pow2 k => emitShift32imm b .shr dst k.toUInt8
  | .umulh m =>
    let b := emitMov32rr b rax dst
    let b := emitImm64Compact b rdx m
    let b := emitMul64 b rdx
    emitMov64rr b dst rdx

/-- Emit verified 32-bit unsigned constant modulo `dst := zext32(dst.toUInt32 % d)`.
    Uses ONLY `rax`, `rdx`. -/
def emitX64ConstUmod32Plan (b : CodeBuf) (dst : X64Reg) (d : UInt32) (plan : Udiv32Magic) : CodeBuf :=
  match plan with
  | .one => emitAlu32rr b .xor dst dst
  | .pow2 k =>
    if k == 8 then emitMovzx8_64 b dst dst
    else if k == 16 then emitMovzx16_64 b dst dst
    else emitAlu32ri32 b .and dst (Int32.ofInt ((1 <<< k) - 1))
  | .umulh m =>
    let b := emitMov32rr b rax dst
    let b := emitImm64Compact b rdx m
    let b := emitMul64 b rdx
    let b :=
      if d < 0x80000000 then emitImul32rri32 b rdx rdx (Int32.ofInt d.toNat)
      else
        let b := emitMov32ri b rax d
        emitImul32rr b rdx rax
    emitAlu32rr b .sub dst rdx

/-! ## 3. Core sBPF v0..v3 ALU64, ALU32, Endian, & LDDW Emitters -/

/-- Emit sBPF `LDDW dst, imm64` using shortest Zen 5 immediate form. -/
@[inline] def emitX64Lddw (b : CodeBuf) (dst : Reg) (imm64 : UInt64) : CodeBuf :=
  if dst.toNat < 10 then emitImm64Compact b (hostRegOf dst) imm64 else b

/-- Emit sBPF `endian` (`le16/le32/le64/be16/be32/be64`) on `dst`. -/
def emitX64Endian (b : CodeBuf) (kind : EndianKind) (dst : Reg) : CodeBuf :=
  if dst.toNat ≥ 10 then b
  else
    let hDst := hostRegOf dst
    match kind with
    | .le16 => emitMovzx16_64 b hDst hDst
    | .le32 => emitMov32rr b hDst hDst
    | .le64 => b
    | .be16 =>
      let b := emitRor16imm b hDst 8
      emitMovzx16_64 b hDst hDst
    | .be32 => emitBswap32 b hDst
    | .be64 => emitBswap64 b hDst

/-- Emit pure (non-trapping) 64-bit immediate ALU operation on `dst`.
    Returns `(code, clobbersWin0, clobbersWin1)`. -/
def emitX64Alu64ImmPure (ver : Version) (b : CodeBuf) (op : AluOp) (dst : X64Reg) (imm : Int32) :
    CodeBuf × Bool × Bool :=
  match op with
  | .add => (if imm == 0 then b else emitAlu64ri32 b .add dst imm, false, false)
  | .sub =>
    if ver.swapSubImm then
      if imm == 0 then (emitNeg64 b dst, false, false)
      else
        let b := emitSext32Compact b rax imm
        let b := emitAlu64rr b .sub rax dst
        (emitMov64rr b dst rax, false, false)
    else
      (if imm == 0 then b else emitAlu64ri32 b .sub dst imm, false, false)
  | .mul => (emitImul64rri32 b dst dst imm, false, false)
  | .or  => (if imm == 0 then b else emitAlu64ri32 b .or dst imm, false, false)
  | .and => (emitAlu64ri32 b .and dst imm, false, false)
  | .xor => (if imm == 0 then b else emitAlu64ri32 b .xor dst imm, false, false)
  | .mov => (emitSext32Compact b dst imm, false, false)
  | .neg => (emitNeg64 b dst, false, false)
  | .lsh =>
    let sh := imm.toUInt32.toUInt8 &&& 63
    (if sh == 0 then b else emitShift64imm b .shl dst sh, false, false)
  | .rsh =>
    let sh := imm.toUInt32.toUInt8 &&& 63
    (if sh == 0 then b else emitShift64imm b .shr dst sh, false, false)
  | .arsh =>
    let sh := imm.toUInt32.toUInt8 &&& 63
    (if sh == 0 then b else emitShift64imm b .sar dst sh, false, false)
  | .hor64 =>
    if imm == 0 then (b, false, false)
    else
      let b := emitMov32ri b rax imm.toUInt32
      let b := emitShift64imm b .shl rax 32
      (emitAlu64rr b .or dst rax, false, false)
  | .uhmul =>
    let b := emitMov32ri b rax imm.toUInt32
    let b := emitMul64 b dst
    (emitMov64rr b dst rdx, true, false)
  | .shmul =>
    let b := emitSext32Compact b rax imm
    let b := emitImul64Wide b dst
    (emitMov64rr b dst rdx, true, false)
  | .div | .mod | .sdiv | .smod => (b, false, false)

/-- Emit full 64-bit immediate ALU operation (including `#DE`-free division/modulo with
    Granlund-Montgomery strength reduction and cold fault jumps). -/
def emitX64Alu64Imm (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then (b, false, false)
  else
    let hDst := hostRegOf dst
    match op with
    | .div | .mod =>
      let bVal := sext32To64 imm
      let d := if ver.enablePqr then zext32 bVal else bVal
      if d == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else
        match chooseUdiv64Magic d with
        | some plan =>
          let b' := if op == .div then emitX64ConstUdiv64Plan b hDst plan
                    else emitX64ConstUmod64Plan b hDst d plan
          let clob0 := match plan with | .one | .pow2 _ => false | _ => true
          (b', clob0, false)
        | none =>
          let b := emitMov64rr b rax hDst
          let b := emitAlu32rr b .xor rdx rdx
          let b := emitImm64Compact b rcx d
          let b := emitDiv64 b rcx
          let b := emitMov64rr b hDst (if op == .div then rax else rdx)
          (b, true, true)
    | .sdiv | .smod =>
      let d := sext32To64 imm
      if d == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else if d == 0xFFFFFFFFFFFFFFFF then
        let b := emitMov64ri b rax 0x8000000000000000
        let b := emitAlu64rr b .cmp hDst rax
        let b := emitJccFixup b .e divOvfTgt
        let b := if op == .sdiv then emitNeg64 b hDst else emitAlu32rr b .xor hDst hDst
        (b, false, false)
      else
        let b := emitMov64rr b rax hDst
        let b := emitCqo b
        let b := emitSext32Compact b rcx imm
        let b := emitIdiv64 b rcx
        let b := emitMov64rr b hDst (if op == .sdiv then rax else rdx)
        (b, true, true)
    | _ => emitX64Alu64ImmPure ver b op hDst imm

/-- Emit pure (non-trapping) 64-bit register-register ALU operation (`dst`, `src` already resolved). -/
def emitX64Alu64RegPure (b : CodeBuf) (op : AluOp) (dst src : X64Reg) : CodeBuf × Bool × Bool :=
  match op with
  | .add  => (emitAlu64rr b .add dst src, false, false)
  | .sub  => (emitAlu64rr b .sub dst src, false, false)
  | .mul  => (emitImul64rr b dst src, false, false)
  | .or   => (emitAlu64rr b .or dst src, false, false)
  | .and  => (emitAlu64rr b .and dst src, false, false)
  | .xor  => (emitAlu64rr b .xor dst src, false, false)
  | .mov  => (if dst == src then b else emitMov64rr b dst src, false, false)
  | .neg  => (emitNeg64 b dst, false, false)
  | .lsh  => (emitShift64cl (emitMov64rr b rcx src) .shl dst, false, true)
  | .rsh  => (emitShift64cl (emitMov64rr b rcx src) .shr dst, false, true)
  | .arsh => (emitShift64cl (emitMov64rr b rcx src) .sar dst, false, true)
  | .uhmul =>
    let b := emitMov64rr b rax dst
    let b := emitMul64 b src
    (emitMov64rr b dst rdx, true, false)
  | .shmul =>
    let b := emitMov64rr b rax dst
    let b := emitImul64Wide b src
    (emitMov64rr b dst rdx, true, false)
  | .hor64 | .div | .mod | .sdiv | .smod => (b, false, false)

/-- Emit full 64-bit register-register ALU operation (including `#DE`-free `div`/`mod`/`sdiv`/`smod`). -/
def emitX64Alu64Reg (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then (b, false, false)
  else
    let hDst := hostRegOf dst
    let useRcx := src.toNat ≥ 10
    match op with
    | .div | .mod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest64rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      let b := emitMov64rr b rax hDst
      let b := emitAlu32rr b .xor rdx rdx
      let b := emitDiv64 b hSrc
      let b := emitMov64rr b hDst (if op == .div then rax else rdx)
      (b, true, useRcx)
    | .sdiv | .smod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest64rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      -- Guard `INT64_MIN / -1`: `cmp hSrc, -1; jne +19; movabs rax, INT64_MIN; cmp hDst, rax; je divOvfTgt`
      let b := emitAlu64ri32 b .cmp hSrc (-1)
      let b := emitJccRel8 b .ne 19
      let b := emitMov64ri b rax 0x8000000000000000
      let b := emitAlu64rr b .cmp hDst rax
      let b := emitJccFixup b .e divOvfTgt
      let b := emitMov64rr b rax hDst
      let b := emitCqo b
      let b := emitIdiv64 b hSrc
      let b := emitMov64rr b hDst (if op == .sdiv then rax else rdx)
      (b, true, useRcx)
    | _ =>
      let (b, hSrc) := resolveGuestSrc b src rax
      match op with
      | .uhmul | .shmul =>
        -- Avoid `hSrc == rax` clobber when `src == 10`: use `rcx` instead.
        let (b0, hSrc') := resolveGuestSrc b src rcx
        let (b1, c0, _) := emitX64Alu64RegPure b0 op hDst hSrc'
        (b1, c0, useRcx)
      | _ => emitX64Alu64RegPure b op hDst hSrc

/-- Emit full 32-bit immediate ALU operation matching `SbpfSem.evalAlu32` for v0..v3. -/
def emitX64Alu32Imm (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then (b, false, false)
  else
    let hDst := hostRegOf dst
    let ext32 (b : CodeBuf) : CodeBuf :=
      if ver.explicitSignExt then b else emitMovsxd b hDst hDst
    match op with
    | .add => (ext32 (emitAlu32ri32 b .add hDst imm), false, false)
    | .sub =>
      let b1 :=
        if ver.swapSubImm then
          if imm == 0 then emitNeg32 b hDst
          else
            let b := emitMov32ri b rax imm.toUInt32
            let b := emitAlu32rr b .sub rax hDst
            emitMov32rr b hDst rax
        else emitAlu32ri32 b .sub hDst imm
      (ext32 b1, false, false)
    | .mul =>
      let b1 := emitImul32rri32 b hDst hDst imm
      (if ver.enablePqr then b1 else ext32 b1, false, false)
    | .or  => (emitAlu32ri32 b .or hDst imm, false, false)
    | .and => (emitAlu32ri32 b .and hDst imm, false, false)
    | .xor => (emitAlu32ri32 b .xor hDst imm, false, false)
    | .mov =>
      if imm == 0 then (emitAlu32rr b .xor hDst hDst, false, false)
      else (emitMov32ri b hDst imm.toUInt32, false, false)
    | .neg => (emitNeg32 b hDst, false, false)
    | .lsh =>
      let sh := imm.toUInt32.toUInt8 &&& 31
      (if sh == 0 then emitMov32rr b hDst hDst else emitShift32imm b .shl hDst sh, false, false)
    | .rsh =>
      let sh := imm.toUInt32.toUInt8 &&& 31
      (if sh == 0 then emitMov32rr b hDst hDst else emitShift32imm b .shr hDst sh, false, false)
    | .arsh =>
      let sh := imm.toUInt32.toUInt8 &&& 31
      (if sh == 0 then emitMov32rr b hDst hDst else emitShift32imm b .sar hDst sh, false, false)
    | .div | .mod =>
      let d32 := imm.toUInt32
      if d32 == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else
        match chooseUdiv32Magic d32 with
        | some plan =>
          let b' := if op == .div then emitX64ConstUdiv32Plan b hDst plan
                    else emitX64ConstUmod32Plan b hDst d32 plan
          let clob0 := match plan with | .one | .pow2 _ => false | _ => true
          (b', clob0, false)
        | none =>
          let b := emitMov32rr b rax hDst
          let b := emitAlu32rr b .xor rdx rdx
          let b := emitMov32ri b rcx d32
          let b := emitDiv32 b rcx
          let b := emitMov32rr b hDst (if op == .div then rax else rdx)
          (b, true, true)
    | .sdiv | .smod =>
      let d32 := imm.toUInt32
      if d32 == 0 then
        (emitJmpFixup b divZeroTgt, false, false)
      else if d32 == 0xFFFFFFFF then
        let b := emitMov32ri b rax 0x80000000
        let b := emitAlu32rr b .cmp hDst rax
        let b := emitJccFixup b .e divOvfTgt
        let b := if op == .sdiv then emitNeg32 b hDst else emitAlu32rr b .xor hDst hDst
        (b, false, false)
      else
        let b := emitMov32rr b rax hDst
        let b := emitCdq b
        let b := emitMov32ri b rcx d32
        let b := emitIdiv32 b rcx
        let b := emitMov32rr b hDst (if op == .sdiv then rax else rdx)
        (b, true, true)
    | .uhmul | .shmul | .hor64 => (b, false, false)

/-- Emit full 32-bit register-register ALU operation matching `SbpfSem.evalAlu32` for v0..v3. -/
def emitX64Alu32Reg (ver : Version) (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (divZeroTgt divOvfTgt : UInt32) : CodeBuf × Bool × Bool :=
  if dst.toNat ≥ 10 then (b, false, false)
  else
    let hDst := hostRegOf dst
    let ext32 (b : CodeBuf) : CodeBuf :=
      if ver.explicitSignExt then b else emitMovsxd b hDst hDst
    let useRcx := src.toNat ≥ 10
    match op with
    | .div | .mod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest32rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      let b := emitMov32rr b rax hDst
      let b := emitAlu32rr b .xor rdx rdx
      let b := emitDiv32 b hSrc
      let b := emitMov32rr b hDst (if op == .div then rax else rdx)
      (b, true, useRcx)
    | .sdiv | .smod =>
      let (b, hSrc) := resolveGuestSrc b src rcx
      let b := emitTest32rr b hSrc hSrc
      let b := emitJccFixup b .e divZeroTgt
      -- Guard `INT32_MIN / -1`: `cmp r32, -1; jne +13; mov eax, 0x80000000; cmp hDst32, eax; je divOvfTgt`
      let b := emitAlu32ri32 b .cmp hSrc (-1)
      let b := emitJccRel8 b .ne (if hDst.val ≥ 8 then 14 else 13)
      let b := emitMov32ri b rax 0x80000000
      let b := emitAlu32rr b .cmp hDst rax
      let b := emitJccFixup b .e divOvfTgt
      let b := emitMov32rr b rax hDst
      let b := emitCdq b
      let b := emitIdiv32 b hSrc
      let b := emitMov32rr b hDst (if op == .sdiv then rax else rdx)
      (b, true, useRcx)
    | _ =>
      let (b, hSrc) := resolveGuestSrc b src rax
      match op with
      | .add  => (ext32 (emitAlu32rr b .add hDst hSrc), false, false)
      | .sub  => (ext32 (emitAlu32rr b .sub hDst hSrc), false, false)
      | .mul  =>
        let b1 := emitImul32rr b hDst hSrc
        (if ver.enablePqr then b1 else ext32 b1, false, false)
      | .or   => (emitAlu32rr b .or hDst hSrc, false, false)
      | .and  => (emitAlu32rr b .and hDst hSrc, false, false)
      | .xor  => (emitAlu32rr b .xor hDst hSrc, false, false)
      | .mov  =>
        if ver.explicitSignExt then (emitMovsxd b hDst hSrc, false, false)
        else (emitMov32rr b hDst hSrc, false, false)
      | .neg  => (emitNeg32 b hDst, false, false)
      | .lsh  => (emitShift32cl (emitMov64rr b rcx hSrc) .shl hDst, false, true)
      | .rsh  => (emitShift32cl (emitMov64rr b rcx hSrc) .shr hDst, false, true)
      | .arsh => (emitShift32cl (emitMov64rr b rcx hSrc) .sar hDst, false, true)
      | .uhmul | .shmul | .hor64 | .div | .mod | .sdiv | .smod => (b, false, false)

/-! ## 4. Compact Compare/Test Emitters (`TEST r, r` for Zero, `3 B` vs `4 B`) -/

/-- Emit 64-bit compare/test setting `RFLAGS` for `JmpCond` with immediate operand. -/
@[inline] def emitX64Cmp64Imm (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) : CodeBuf :=
  let (b, hLhs) := resolveGuestSrc b lhs rax
  match cond with
  | .set => emitTest64ri32 b hLhs imm
  | _ =>
    if imm == 0 then emitTest64rr b hLhs hLhs
    else emitAlu64ri32 b .cmp hLhs imm

/-- Emit 64-bit compare/test setting `RFLAGS` for `JmpCond` with register operand. -/
@[inline] def emitX64Cmp64Reg (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) : CodeBuf :=
  if lhs.toNat < 10 && rhs.toNat < 10 then
    let hLhs := hostRegOf lhs
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest64rr b hLhs hRhs
    | _    => emitAlu64rr b .cmp hLhs hRhs
  else if lhs.toNat ≥ 10 && rhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest64rr b rax rax
    | _    => emitAlu64rr b .cmp rax rax
  else if lhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest64rr b rax hRhs
    | _    => emitAlu64rr b .cmp rax hRhs
  else
    let hLhs := hostRegOf lhs
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest64rr b hLhs rax
    | _    => emitAlu64rr b .cmp hLhs rax

/-- Emit 32-bit compare/test setting `RFLAGS` for `JmpCond` with immediate operand. -/
@[inline] def emitX64Cmp32Imm (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) : CodeBuf :=
  let (b, hLhs) := resolveGuestSrc b lhs rax
  match cond with
  | .set => emitTest32ri32 b hLhs imm.toUInt32
  | _ =>
    if imm == 0 then emitTest32rr b hLhs hLhs
    else emitAlu32ri32 b .cmp hLhs imm

/-- Emit 32-bit compare/test setting `RFLAGS` for `JmpCond` with register operand. -/
@[inline] def emitX64Cmp32Reg (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) : CodeBuf :=
  if lhs.toNat < 10 && rhs.toNat < 10 then
    let hLhs := hostRegOf lhs
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest32rr b hLhs hRhs
    | _    => emitAlu32rr b .cmp hLhs hRhs
  else if lhs.toNat ≥ 10 && rhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest32rr b rax rax
    | _    => emitAlu32rr b .cmp rax rax
  else if lhs.toNat ≥ 10 then
    let b := emitMov64rm b rax rsp frameOffGuestR10
    let hRhs := hostRegOf rhs
    match cond with
    | .set => emitTest32rr b rax hRhs
    | _    => emitAlu32rr b .cmp rax hRhs
  else
    let hLhs := hostRegOf lhs
    let b := emitMov64rm b rax rsp frameOffGuestR10
    match cond with
    | .set => emitTest32rr b hLhs rax
    | _    => emitAlu32rr b .cmp hLhs rax

/-! ## 5. All 19 Native Zen 5 `MacroKind` Emitters -/

/-- Emit branchless 256-bit (`4 × u64`) `Pubkey` equality comparison setting `ZF = 1` iff equal.
    Uses `XOR r64, [winB + dB + 8*i]` (`0x33`) and preserves `win0`, `win1`, and all guest regs! -/
def emitX64PubkeyEqCmp (b : CodeBuf) (winSlotA winSlotB : UInt8) (deltaA deltaB : UInt16) : CodeBuf :=
  let wA := winHostReg winSlotA
  let wB := winHostReg winSlotB
  let dA : Int32 := Int32.ofInt deltaA.toNat
  let dB : Int32 := Int32.ofInt deltaB.toNat
  -- Save `r11` on stack (`PUSH`/`POP` do NOT modify `RFLAGS`!) so `OR r11, rax` leaves exact `ZF`!
  let b := emitPush64 b r11
  let b := emitMov64rm b r11 wA dA
  let b := emitXor64rm b r11 wB dB
  let b := emitMov64rm b rax wA (dA + 8)
  let b := emitXor64rm b rax wB (dB + 8)
  let b := emitAlu64rr b .or r11 rax
  let b := emitMov64rm b rax wA (dA + 16)
  let b := emitXor64rm b rax wB (dB + 16)
  let b := emitAlu64rr b .or r11 rax
  let b := emitMov64rm b rax wA (dA + 24)
  let b := emitXor64rm b rax wB (dB + 24)
  let b := emitAlu64rr b .or r11 rax
  emitPop64 b r11

/-- Decode 4-bit macro CU cost (`0` encodes `16`, matching `PackedSem.decodeMacroCu`). -/
@[inline] def decodeMacroCuX64 (raw : UInt8) : Nat :=
  if raw == 0 then 16 else raw.toNat

/-- Branchless 2-instruction (`8 B`) macro CU refund (`LEA tmp, [r15 + diff]; CMOVcc r15, tmp`).
    Preserves ALL `RFLAGS`! Assumes `blockMaxCu` pre-deducted `max(ct, ca)` and `RFLAGS` reflects `ccTaken`. -/
@[inline] def emitX64MacroCuRefund (b : CodeBuf) (tmp : X64Reg) (ccTaken : X64Cond)
    (cuTaken cuAlt : UInt8) : CodeBuf :=
  let ct := decodeMacroCuX64 cuTaken
  let ca := decodeMacroCuX64 cuAlt
  if ct == ca then b
  else if ct < ca then
    let b := emitLea64Disp b tmp x64Cu (Int32.ofInt (ca - ct))
    emitCmovcc64rr b ccTaken x64Cu tmp
  else
    let b := emitLea64Disp b tmp x64Cu (Int32.ofInt (ct - ca))
    emitCmovcc64rr b (invertCond ccTaken) x64Cu tmp

/-- Emit any of the 18 non-branching `MacroKind`s natively on Zen 5 (`pubkeyEqBranch` is handled
    at the block level with its branch target fixup).
    Returns `(code, clobbersWin0, clobbersWin1)`. -/
def emitX64MacroStraightLine (b : CodeBuf) (kind : MacroKind) (cuTaken cuAlt : UInt8)
    (r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32) : CodeBuf × Bool × Bool :=
  match kind with
  | .rot64Imm =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b := emitLoadGuestReg b hDst r1
      let k := arg0.toNat % 64
      let rorAmt := ((64 - k) % 64).toUInt8
      (if rorAmt == 0 then b else emitRor64ri8 b hDst rorAmt, false, false)
  | .rot32Imm =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      let k := arg0.toNat % 32
      let rorAmt := ((32 - k) % 32).toUInt8
      let b := if hDst == hSrc && rorAmt != 0 then b else emitMov32rr b hDst hSrc
      (if rorAmt == 0 then b else emitRor32ri8 b hDst rorAmt, false, false)
  | .csel64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let cond := jmpCondOfU8 arg0.toUInt8
      let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
      let cmpRhsReg := (arg0 >>> 16).toUInt8
      let cmpImm := Int32.ofUInt32 arg1
      let cc := jmpCondToX64 cond
      let b :=
        if isImmCmp then emitX64Cmp64Imm b cond r1 cmpImm
        else emitX64Cmp64Reg b cond r1 cmpRhsReg
      -- `MOV` and `CMOV` do not modify `RFLAGS`, so compare flags stay intact through value selection + CU refund!
      let b :=
        if r0 == r2 then
          let (b, hFalse) := resolveGuestSrc b r3 rax
          emitCmovcc64rr b (invertCond cc) hDst hFalse
        else if r0 == r3 then
          let (b, hTrue) := resolveGuestSrc b r2 rax
          emitCmovcc64rr b cc hDst hTrue
        else
          let b := emitLoadGuestReg b hDst r3
          let (b, hTrue) := resolveGuestSrc b r2 rax
          emitCmovcc64rr b cc hDst hTrue
      (emitX64MacroCuRefund b rax cc cuTaken cuAlt, false, false)
  | .boolCset64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let cond := jmpCondOfU8 arg0.toUInt8
      let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
      let invert := ((arg0 >>> 16) &&& 1) == 1
      let cmpImm := Int32.ofUInt32 arg1
      let cc := jmpCondToX64 cond
      let setCc := if invert then invertCond cc else cc
      let b :=
        if isImmCmp then emitX64Cmp64Imm b cond r1 cmpImm
        else emitX64Cmp64Reg b cond r1 r2
      -- `SETcc` and `MOVZX8_64` preserve `RFLAGS`, so `emitX64MacroCuRefund` still observes exact `cc`!
      let b := emitSetcc8r b setCc hDst
      let b := emitMovzx8_64 b hDst hDst
      (emitX64MacroCuRefund b rax cc cuTaken cuAlt, false, false)
  | .satSub64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      if r2.toNat < 10 then
        let hRhs := hostRegOf r2
        let b :=
          if r0 == r2 then
            if r1 == r2 then
              let b := emitAlu32rr b .xor hDst hDst
              let ct := decodeMacroCuX64 cuTaken
              let ca := decodeMacroCuX64 cuAlt
              if ct < ca then emitLea64Disp b x64Cu x64Cu (Int32.ofInt (ca - ct)) else b
            else
              let b := emitLoadGuestReg b rax r1
              let b := emitAlu64rr b .sub rax hRhs
              let b := emitMov32ri b hDst 0
              let b := emitCmovcc64rr b .ae hDst rax
              emitX64MacroCuRefund b rax .ae cuTaken cuAlt
          else
            let b := emitAlu32rr b .xor rax rax
            let b := emitLoadGuestReg b hDst r1
            let b := emitAlu64rr b .sub hDst hRhs
            let b := emitCmovcc64rr b .b hDst rax
            emitX64MacroCuRefund b rax .ae cuTaken cuAlt
        (b, false, false)
      else
        let b := emitLoadGuestReg b hDst r1
        let b := emitMov64rm b rax rsp frameOffGuestR10
        let b := emitAlu64rr b .sub hDst rax
        -- `MOV eax, 0` (NOT `XOR eax, eax`!) preserves `CF` from `SUB` for `CMOVB` + CU refund!
        let b := emitMov32ri b rax 0
        let b := emitCmovcc64rr b .b hDst rax
        (emitX64MacroCuRefund b rax .ae cuTaken cuAlt, false, false)
  | .uMin64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b :=
        if r0 == r1 then
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .a hDst hRhs
        else if r0 == r2 then
          let (b, hLhs) := resolveGuestSrc b r1 rax
          let b := emitAlu64rr b .cmp hLhs hDst
          emitCmovcc64rr b .b hDst hLhs
        else
          let b := emitLoadGuestReg b hDst r1
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .a hDst hRhs
      (emitX64MacroCuRefund b rax .b cuTaken cuAlt, false, false)
  | .uMax64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b :=
        if r0 == r1 then
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .b hDst hRhs
        else if r0 == r2 then
          let (b, hLhs) := resolveGuestSrc b r1 rax
          let b := emitAlu64rr b .cmp hLhs hDst
          emitCmovcc64rr b .a hDst hLhs
        else
          let b := emitLoadGuestReg b hDst r1
          let (b, hRhs) := resolveGuestSrc b r2 rax
          let b := emitAlu64rr b .cmp hDst hRhs
          emitCmovcc64rr b .b hDst hRhs
      (emitX64MacroCuRefund b rax .a cuTaken cuAlt, false, false)
  | .zextShift64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      match arg0.toNat with
      | 8  => (emitMovzx8_64 b hDst hSrc, false, false)
      | 16 => (emitMovzx16_64 b hDst hSrc, false, false)
      | 32 => (emitMov32rr b hDst hSrc, false, false)
      | w =>
        let sh := ((64 - w) % 64).toUInt8
        let b := if hDst == hSrc then b else emitMov64rr b hDst hSrc
        let b := if sh == 0 then b else emitShift64imm (emitShift64imm b .shl hDst sh) .shr hDst sh
        (b, false, false)
  | .sextShift64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      match arg0.toNat with
      | 8  => (emitMovsx8_64 b hDst hSrc, false, false)
      | 16 => (emitMovsx16_64 b hDst hSrc, false, false)
      | 32 => (emitMovsxd b hDst hSrc, false, false)
      | w =>
        let sh := ((64 - w) % 64).toUInt8
        let b := if hDst == hSrc then b else emitMov64rr b hDst hSrc
        let b := if sh == 0 then b else emitShift64imm (emitShift64imm b .shl hDst sh) .sar hDst sh
        (b, false, false)
  | .ubfx64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let b := emitLoadGuestReg b hDst r1
      let lsb := arg0.toNat % 64
      let width := arg1.toNat
      let b := if lsb == 0 then b else emitShift64imm b .shr hDst lsb.toUInt8
      let b :=
        if width == 8 then emitMovzx8_64 b hDst hDst
        else if width == 16 then emitMovzx16_64 b hDst hDst
        else if width == 32 then emitMov32rr b hDst hDst
        else if width == 0 then emitAlu32rr b .xor hDst hDst
        else if width < 31 then emitAlu64ri32 b .and hDst (Int32.ofInt ((1 <<< width) - 1))
        else if width < 64 then
          let b := emitImm64Compact b rax (((1 : UInt64) <<< width.toUInt64) - 1)
          emitAlu64rr b .and hDst rax
        else b
      (b, false, false)
  | .shiftAdd64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let sh := arg0.toNat
      if h : sh < 4 then
        if r1.toNat < 10 && r2.toNat < 10 then
          -- Pure 1-instruction 3-operand `LEA hDst, [hBase + hIdx*(1<<sh)]` (`4–5 B`)!
          (emitLea64Sib b hDst (hostRegOf r1) (hostRegOf r2) ⟨sh, h⟩ 0, false, false)
        else if r1.toNat ≥ 10 && r2.toNat < 10 then
          let b := emitMov64rm b rax rsp frameOffGuestR10
          (emitLea64Sib b hDst rax (hostRegOf r2) ⟨sh, h⟩ 0, false, false)
        else if r1.toNat < 10 then
          let b := emitMov64rm b rax rsp frameOffGuestR10
          (emitLea64Sib b hDst (hostRegOf r1) rax ⟨sh, h⟩ 0, false, false)
        else
          let b := emitMov64rm b rax rsp frameOffGuestR10
          (emitLea64Sib b hDst rax rax ⟨sh, h⟩ 0, false, false)
      else
        let b := emitLoadGuestReg b rax r2
        let b := emitShift64imm b .shl rax (sh % 64).toUInt8
        if r1.toNat < 10 then
          (emitLea64Sib b hDst (hostRegOf r1) rax ⟨0, by decide⟩ 0, false, false)
        else
          let b := emitMov64rm b hDst rsp frameOffGuestR10
          (emitAlu64rr b .add hDst rax, false, false)
  | .leaImm64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let disp := Int32.ofUInt32 arg0
      let (b, hSrc) := resolveGuestSrc b r1 rax
      -- Pure 1-instruction 3-operand `LEA hDst, [hSrc + disp]` (`4–7 B`)!
      (emitLea64Disp b hDst hSrc disp, false, false)
  | .u128Add =>
    if r0.toNat ≥ 10 || r1.toNat ≥ 10 then (b, false, false)
    else
      let hLoDst := hostRegOf r0
      let hHiDst := hostRegOf r1
      let hasCuDiff := decodeMacroCuX64 cuTaken != decodeMacroCuX64 cuAlt
      if r0 == r3 || r3.toNat ≥ 10 then
        -- Save `hiSrc` into `rax` before `ADD` mutates `loDst`; `LEA`/`CMOV` preserve `CF` for `ADC`!
        let b := emitLoadGuestReg b rax r3
        let (b, hLoSrc) := if r2.toNat < 10 then (b, hostRegOf r2) else (emitMov64rm b rcx rsp frameOffGuestR10, rcx)
        let b := emitAlu64rr b .add hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rcx .ae cuTaken cuAlt
        let b := emitAdc64rr b hHiDst rax
        (b, false, r2.toNat ≥ 10 || hasCuDiff)
      else
        let (b, hLoSrc) := resolveGuestSrc b r2 rax
        let hHiSrc := hostRegOf r3
        let b := emitAlu64rr b .add hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rax .ae cuTaken cuAlt
        let b := emitAdc64rr b hHiDst hHiSrc
        (b, false, false)
  | .u128Sub =>
    if r0.toNat ≥ 10 || r1.toNat ≥ 10 then (b, false, false)
    else
      let hLoDst := hostRegOf r0
      let hHiDst := hostRegOf r1
      let hasCuDiff := decodeMacroCuX64 cuTaken != decodeMacroCuX64 cuAlt
      if r0 == r3 || r3.toNat ≥ 10 then
        let b := emitLoadGuestReg b rax r3
        let (b, hLoSrc) := if r2.toNat < 10 then (b, hostRegOf r2) else (emitMov64rm b rcx rsp frameOffGuestR10, rcx)
        let b := emitAlu64rr b .sub hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rcx .ae cuTaken cuAlt
        let b := emitSbb64rr b hHiDst rax
        (b, false, r2.toNat ≥ 10 || hasCuDiff)
      else
        let (b, hLoSrc) := resolveGuestSrc b r2 rax
        let hHiSrc := hostRegOf r3
        let b := emitAlu64rr b .sub hLoDst hLoSrc
        let b := emitX64MacroCuRefund b rax .ae cuTaken cuAlt
        let b := emitSbb64rr b hHiDst hHiSrc
        (b, false, false)
  | .constUdiv64 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let isMod := (arg0 &&& 1) == 1
      let zextImm := ((arg0 >>> 1) &&& 1) == 1
      let d : UInt64 := if zextImm then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
      match chooseUdiv64Magic d with
      | some plan =>
        let b' := if !isMod then emitX64ConstUdiv64Plan b hDst plan
                  else emitX64ConstUmod64Plan b hDst d plan
        let clob0 := match plan with | .one | .pow2 _ => false | _ => true
        (b', clob0, false)
      | none => (b, false, false)
  | .constUdiv32 =>
    if r0.toNat ≥ 10 then (b, false, false)
    else
      let hDst := hostRegOf r0
      let isMod := (arg0 &&& 1) == 1
      let d := arg1
      match chooseUdiv32Magic d with
      | some plan =>
        let b' := if !isMod then emitX64ConstUdiv32Plan b hDst plan
                  else emitX64ConstUmod32Plan b hDst d plan
        let clob0 := match plan with | .one | .pow2 _ => false | _ => true
        (b', clob0, false)
      | none => (b, false, false)
  | .pubkeyEqBranch => (b, false, false)
  | .winLoadPair64 =>
    let wr := winHostReg r0
    let d0 := Int32.ofInt arg0.toNat
    let b := if r1.toNat < 10 then emitMov64rm b (hostRegOf r1) wr d0 else b
    let b := if r2.toNat < 10 then emitMov64rm b (hostRegOf r2) wr (d0 + 8) else b
    (b, false, false)
  | .winStorePair64 =>
    let wr := winHostReg r0
    let d0 := Int32.ofInt arg0.toNat
    let (b, hSrc1) := resolveGuestSrc b r1 rax
    let b := emitMov64mr b wr d0 hSrc1
    let (b, hSrc2) := resolveGuestSrc b r2 rax
    let b := emitMov64mr b wr (d0 + 8) hSrc2
    (b, false, false)

/-! ## 6. 1-Branch `WindowGuardPlan` Slice Guard (`0` Clobber of Sibling Window Reg!) -/

/-- Emit a 1-branch `WindowGuardPlan` guard setting `wReg` (`rdx` for slot `0`, `rcx` for slot `1`)
    to the validated host pointer of `[baseReg + minOff, baseReg + minOff + span)`, or jumping
    to `deoptTgt` on any miss/overflow/RO violation.
    Checks flat `input`/`heap`/`stack`/`rodata` inline first; on flat-region miss, if
    `ctx.ext_regions_count > 0` (direct-mapping multi-region tables), delegates once per slice
    to `translateTgt` (`translateLoad`/`translateStore`) and caches the matched host pointer in
    `wReg` so the slice body executes 1-instruction `[rdx/rcx + delta]` loads/stores at full speed!
    Preserves the sibling window register untouched (`g0` never touches `rcx`, `g1` never touches `rdx`)! -/
def emitX64WinGuard (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (g : WindowGuardPlan)
    (translateTgt deoptTgt : UInt32) (needSpill : Bool) : CodeBuf :=
  let wReg := winHostReg g.winSlot
  let siblingWinReg := if g.winSlot == 0 then x64Win1 else x64Win0
  let spillOff : Int32 := if g.winSlot == 0 then frameOffWin0Spill else frameOffWin1Spill
  let spanI32 : Int32 := Int32.ofUInt32 g.span
  let emitWinStart (b : CodeBuf) : CodeBuf :=
    if g.baseReg.toNat < 10 then
      if g.minOff == 0 then emitMov64rr b wReg (hostRegOf g.baseReg)
      else emitLea64Disp b wReg (hostRegOf g.baseReg) g.minOff
    else
      let b := emitMov64rm b wReg rsp frameOffGuestR10
      if g.minOff == 0 then b else emitLea64Disp b wReg wReg g.minOff
  -- 1. Compute `winStart := baseVal + sext32(g.minOff)` into `wReg`.
  let b := emitWinStart b
  -- 2. Extract region tag `rax := winStart >>> 32`.
  let b := emitMov64rr b rax wReg
  let b := emitShift64imm b .shr rax 32
  -- Helper emitting the region-hit fast path (`len - span` checked BEFORE truncating `wReg` so
  -- `len == 0` direct-mapping misses jump straight to `tryExt` with `wReg` intact!).
  -- Returns `(b', jbExtPatchOff, jaRecompPatchOff)` (each is the 4-byte `rel32` imm offset).
  let emitFixedRegionCheck (b : CodeBuf) (ptrOff lenOff : Int32) : CodeBuf × Nat × Nat :=
    let b := emitMov64rm b rax rsp frameOffCtx
    let b := emitMov64rm b rax rax lenOff
    let b :=
      if g.span < 0x80000000 then emitAlu64ri32 b .sub rax spanI32
      else
        let b := emitPush64 b r11
        let b := emitMov32ri b r11 g.span
        let b := emitAlu64rr b .sub rax r11
        emitPop64 b r11
    let jbPatchOff := b.bytes.size + 2
    let b := emitJccRel32 b .b 0
    let b := emitMov32rr b wReg wReg
    let b := emitAlu64rr b .cmp wReg rax
    let jaPatchOff := b.bytes.size + 2
    let b := emitJccRel32 b .a 0
    let b := emitMov64rm b rax rsp frameOffCtx
    let b := emitMov64rm b rax rax ptrOff
    let b := emitAlu64rr b .add wReg rax
    let b := if needSpill then emitMov64mr b rsp spillOff wReg else b
    (b, jbPatchOff, jaPatchOff)
  -- 3. Dispatch on region tag (`4 = input`, `3 = heap`, `2 = stack`, `0/1 = rodata` if `!writable`).
  let inpPtr := if g.writable then ctxOffInputWptr else ctxOffInputPtr
  let inpLen := if g.writable then ctxOffInputWlen else ctxOffInputLen
  let hpPtr  := if g.writable then ctxOffHeapWptr  else ctxOffHeapPtr
  let hpLen  := if g.writable then ctxOffHeapWlen  else ctxOffHeapLen
  let stPtr  := if g.writable then ctxOffStackWptr else ctxOffStackPtr
  let stLen  := if g.writable then ctxOffStackWlen else ctxOffStackLen
  let roTag : Int32 := if ver.lowerRodataVaddr then 0 else 1
  -- Arm 1: `cmp rax, 4` (`input`)
  let b := emitAlu64ri32 b .cmp rax 4
  let skipInpOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let (b, inpJbOff, inpJaOff) := emitFixedRegionCheck b inpPtr inpLen
  let doneInpOff := b.bytes.size
  let b := emitJmpRel8 b 0
  let afterInpOff := b.bytes.size
  -- Arm 2: `cmp rax, 3` (`heap`)
  let b := emitAlu64ri32 b .cmp rax 3
  let skipHpOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let (b, hpJbOff, hpJaOff) := emitFixedRegionCheck b hpPtr hpLen
  let doneHpOff := b.bytes.size
  let b := emitJmpRel8 b 0
  let afterHpOff := b.bytes.size
  -- Arm 3: `cmp rax, 2` (`stack`)
  let b := emitAlu64ri32 b .cmp rax 2
  let skipStOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let (b, stMissOffs?) :=
    if cfg.enableStackFrameGaps then (emitJmpFixup b deoptTgt, none)
    else
      let (b', jb, ja) := emitFixedRegionCheck b stPtr stLen
      (b', some (jb, ja))
  let doneStOff := b.bytes.size
  let b := emitJmpRel8 b 0
  let afterStOff := b.bytes.size
  -- Arm 4: `rodata` (only when `!g.writable`), else jump straight to `tryExt` (`wReg` intact!).
  let (b, roExtPatches, roRecompPatches, doneRoOff?) :=
    if g.writable then
      let jmpExtPatch := b.bytes.size + 1
      let b := emitJmpRel32 b 0
      (b, [jmpExtPatch], ([] : List Nat), none)
    else
      let b := if roTag == 0 then emitTest64rr b rax rax else emitAlu64ri32 b .cmp rax roTag
      let jneExtPatch := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      if ver.lowerRodataVaddr then
        let (b, jb, ja) := emitFixedRegionCheck b ctxOffRodataPtr ctxOffRodataLen
        let doneRo := b.bytes.size
        let b := emitJmpRel8 b 0
        (b, [jneExtPatch, jb], [ja], some doneRo)
      else
        let b := emitMov64rm b rax rsp frameOffCtx
        let b := emitMov64rm b rax rax ctxOffRodataVaddr
        let b := emitAlu64rr b .sub wReg rax
        let jb1 := b.bytes.size + 2
        let b := emitJccRel32 b .b 0
        let b := emitMov64rm b rax rsp frameOffCtx
        let b := emitMov64rm b rax rax ctxOffRodataLen
        let b :=
          if g.span < 0x80000000 then emitAlu64ri32 b .sub rax spanI32
          else
            let b := emitPush64 b r11
            let b := emitMov32ri b r11 g.span
            let b := emitAlu64rr b .sub rax r11
            emitPop64 b r11
        let jb2 := b.bytes.size + 2
        let b := emitJccRel32 b .b 0
        let b := emitAlu64rr b .cmp wReg rax
        let ja2 := b.bytes.size + 2
        let b := emitJccRel32 b .a 0
        let b := emitMov64rm b rax rsp frameOffCtx
        let b := emitMov64rm b rax rax ctxOffRodataPtr
        let b := emitAlu64rr b .add wReg rax
        let b := if needSpill then emitMov64mr b rsp spillOff wReg else b
        let doneRo := b.bytes.size
        let b := emitJmpRel8 b 0
        (b, [jneExtPatch], [jb1, jb2, ja2], some doneRo)
  -- 4. Multi-region `ext_regions` fallback (zero call overhead when `ext_regions_count == 0`):
  --    On `direct_mapping`, caches the matched subregion host pointer into `wReg` once per slice!
  let tryExtRecompOff := b.bytes.size
  let b := emitWinStart b
  let tryExtOff := b.bytes.size
  let b := emitMov64rm b rax rsp frameOffCtx
  let b := emitMov64rm b rax rax ctxOffExtRegionsCount
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e deoptTgt
  let b := emitMov64rr b rax wReg
  let b := emitPush64 b siblingWinReg
  let b := emitMov32ri b rcx g.span
  let b := emitCallFixup b translateTgt
  let b := emitPop64 b siblingWinReg
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e deoptTgt
  let b := emitMov64rr b wReg rax
  let b := if needSpill then emitMov64mr b rsp spillOff wReg else b
  let endOff := b.bytes.size
  let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
    let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
    buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
  let patchRel32 (buf : ByteArray) (patchOff tgtOff : Nat) : ByteArray :=
    let delta : Int := (tgtOff : Int) - ((patchOff + 4 : Nat) : Int)
    CodeBuf.patchI32LE buf patchOff (Int32.ofInt delta)
  let bytes := patchRel8 b.bytes skipInpOff afterInpOff
  let bytes := patchRel8 bytes skipHpOff afterHpOff
  let bytes := patchRel8 bytes skipStOff afterStOff
  -- Chain `doneInp -> doneHp -> doneSt -> (doneRo ->) endOff` (`≤ 80 B` per hop!).
  let bytes := patchRel8 bytes doneInpOff doneHpOff
  let bytes := patchRel8 bytes doneHpOff doneStOff
  let bytes := match doneRoOff? with
    | some doneRo =>
      let bytes := patchRel8 bytes doneStOff doneRo
      patchRel8 bytes doneRo endOff
    | none => patchRel8 bytes doneStOff endOff
  -- Patch all local `rel32` branches into `tryExtOff` and `tryExtRecompOff`.
  let bytes := patchRel32 bytes inpJbOff tryExtOff
  let bytes := patchRel32 bytes inpJaOff tryExtRecompOff
  let bytes := patchRel32 bytes hpJbOff tryExtOff
  let bytes := patchRel32 bytes hpJaOff tryExtRecompOff
  let bytes := match stMissOffs? with
    | some (jb, ja) => patchRel32 (patchRel32 bytes jb tryExtOff) ja tryExtRecompOff
    | none => bytes
  let bytes := roExtPatches.foldl (fun acc po => patchRel32 acc po tryExtOff) bytes
  let bytes := roRecompPatches.foldl (fun acc po => patchRel32 acc po tryExtRecompOff) bytes
  { b with bytes }

/-! ## 7. Shared Out-Of-Line Slow-Path Memory Translation Helpers (Zero Inline Bloat!) -/

/-- Emit the shared out-of-line memory translation subroutine (called via `CALL rel32`).
    - Entry: `rax = vaddr`, `rcx = widthBytes` (or window `span`); caller pushed 1 saved qword
      immediately before `CALL`, so at entry `[rsp + 0]` is return IP and `[rsp + 24]` is `ctx`
      (after `PUSH r11`, `ctx` sits at `[rsp + frameOffCtx + 24] = [rsp + 32]`).
    - Exit: `rax = hostPtr` on success, or `rax = 0` on access violation.
    - Preserves ALL guest regs `rbx, rdi, rsi, r8..r14`, `rbp`, `r15`, AND `rdx`!
      Clobbers only `rax`, `rcx`, and `RFLAGS`. -/
def emitX64TranslateHelper (ver : Version) (cfg : AgaveConfig) (writable : Bool) (b : CodeBuf) : CodeBuf :=
  let helperCtxOff : Int32 := frameOffCtx + 24
  let b := emitPush64 b r11
  -- 64-bit wrap guard: if `width != 0` and `vaddr + (width - 1)` overflows 64 bits -> AV (`rax = 0`)!
  let b := emitTest64rr b rcx rcx
  let wrapSkipOff := b.bytes.size
  let b := emitJccRel8 b .e 0
  let b := emitLea64Disp b r11 rcx (-1)
  let b := emitAlu64rr b .add r11 rax
  let wrapOkOff := b.bytes.size
  let b := emitJccRel8 b .ae 0
  let b := emitPop64 b r11
  let b := emitAlu32rr b .xor rax rax
  let b := emitRet b
  let wrapDoneOff := b.bytes.size
  let b :=
    let d1 : Int := (wrapDoneOff : Int) - ((wrapSkipOff + 2 : Nat) : Int)
    let d2 : Int := (wrapDoneOff : Int) - ((wrapOkOff + 2 : Nat) : Int)
    let bs := b.bytes.set! (wrapSkipOff + 1) (Int8.ofInt d1).toUInt8
    { b with bytes := bs.set! (wrapOkOff + 1) (Int8.ofInt d2).toUInt8 }
  let b := emitMov64rm b r11 rsp helperCtxOff
  let emitRegionTry (b : CodeBuf) (tag : Int32) (ptrOff lenOff : Int32) (checkStackGap : Bool) : CodeBuf :=
    let b := emitPush64 b rax
    let b := emitShift64imm b .shr rax 32
    let b := if tag == 0 then emitTest64rr b rax rax else emitAlu64ri32 b .cmp rax tag
    let b := emitPop64 b rax
    let skipOff := b.bytes.size
    let b := emitJccRel8 b .ne 0
    let b := emitPush64 b rax
    let b := emitMov32rr b rax rax
    let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
    let b := emitMov64rm b r11 r11 lenOff
    let b := emitAlu64rr b .sub r11 rcx
    let miss1Off := b.bytes.size
    let b := emitJccRel8 b .b 0
    let b := emitAlu64rr b .cmp rax r11
    let miss2Off := b.bytes.size
    let b := emitJccRel8 b .a 0
    -- Optional stack-frame gap check (`enableStackFrameGaps`): odd frame index `(off / frameSize) % 2 == 1` faults!
    let (b, gapMissOff?) :=
      if checkStackGap && cfg.stackFrameSize > 0 then
        let b := emitPush64 b rax
        let sh := Nat.log2 cfg.stackFrameSize
        let b := emitShift64imm b .shr rax sh.toUInt8
        let b := emitTest64ri32 b rax 1
        let b := emitPop64 b rax
        let goff := b.bytes.size
        let b := emitJccRel8 b .ne 0
        (b, some goff)
      else (b, none)
    let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
    let b := emitMov64rm b r11 r11 ptrOff
    let b := emitAlu64rr b .add rax r11
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitPop64 b r11
    let b := emitRet b
    let missLandOff := b.bytes.size
    let b := emitPop64 b rax
    let b := emitMov64rm b r11 rsp helperCtxOff
    let afterOff := b.bytes.size
    let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
      let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
      buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
    let bytes := patchRel8 b.bytes skipOff afterOff
    let bytes := patchRel8 bytes miss1Off missLandOff
    let bytes := patchRel8 bytes miss2Off missLandOff
    let bytes := match gapMissOff? with
      | some goff => patchRel8 bytes goff missLandOff
      | none => bytes
    { b with bytes }
  let inpPtr := if writable then ctxOffInputWptr else ctxOffInputPtr
  let inpLen := if writable then ctxOffInputWlen else ctxOffInputLen
  let hpPtr  := if writable then ctxOffHeapWptr  else ctxOffHeapPtr
  let hpLen  := if writable then ctxOffHeapWlen  else ctxOffHeapLen
  let stPtr  := if writable then ctxOffStackWptr else ctxOffStackPtr
  let stLen  := if writable then ctxOffStackWlen else ctxOffStackLen
  let b := emitRegionTry b 2 stPtr stLen cfg.enableStackFrameGaps
  let b := emitRegionTry b 4 inpPtr inpLen false
  let b := emitRegionTry b 3 hpPtr hpLen false
  let b :=
    if writable then b
    else if ver.lowerRodataVaddr then
      emitRegionTry b 0 ctxOffRodataPtr ctxOffRodataLen false
    else
      -- v0..v2 rodata at arbitrary `ctx.rodata_vaddr` (`+0xA8`):
      let b := emitPush64 b rax
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataVaddr
      let b := emitAlu64rr b .sub rax r11
      let miss1Off := b.bytes.size
      let b := emitJccRel8 b .b 0
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataLen
      let b := emitAlu64rr b .sub r11 rcx
      let miss2Off := b.bytes.size
      let b := emitJccRel8 b .b 0
      let b := emitAlu64rr b .cmp rax r11
      let miss3Off := b.bytes.size
      let b := emitJccRel8 b .a 0
      let b := emitMov64rm b r11 rsp (helperCtxOff + 8)
      let b := emitMov64rm b r11 r11 ctxOffRodataPtr
      let b := emitAlu64rr b .add rax r11
      let b := emitAlu64ri32 b .add rsp 8
      let b := emitPop64 b r11
      let b := emitRet b
      let missLandOff := b.bytes.size
      let b := emitPop64 b rax
      let b := emitMov64rm b r11 rsp helperCtxOff
      let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
        let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
        buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
      let bytes := patchRel8 b.bytes miss1Off missLandOff
      let bytes := patchRel8 bytes miss2Off missLandOff
      let bytes := patchRel8 bytes miss3Off missLandOff
      { b with bytes }
  -- Extended regions loop (`ctx.ext_regions_ptr` at `+0x108`, `ctx.ext_regions_count` at `+0x110`, 32 B/entry):
  -- Entry layout: `+0 vm_addr: u64`, `+8 len: u64`, `+16 host_ptr: u64`, `+24 flags: u32` (bit 0 = writable).
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  -- Stack now has `[r13, r12, r11, retAddr, ...]`: `ctx` is at `helperCtxOff + 16`.
  let b := emitMov64rm b r11 rsp (helperCtxOff + 16)
  let b := emitMov64rm b r12 r11 ctxOffExtRegionsCount
  let b := emitTest64rr b r12 r12
  let skipExtOff := b.bytes.size
  let b := emitJccRel8 b .e 0
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsPtr
  let b := emitTest64rr b r11 r11
  let nullExtOff := b.bytes.size
  let b := emitJccRel8 b .e 0
  let loopHeadOff := b.bytes.size
  -- Check writable AND NOT COW (`(flags & 3) == 1`) if `writable = true`.
  let (b, nextWOff?) :=
    if writable then
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 3
      let b := emitAlu32ri32 b .cmp r13 1
      let off := b.bytes.size
      let b := emitJccRel8 b .ne 0
      (b, some off)
    else (b, none)
  let b := emitMov64rm b r13 r11 0         -- `r13 := vm_addr`
  let b := emitAlu64rr b .cmp rax r13
  let next1Off := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitPush64 b rax
  let b := emitAlu64rr b .sub rax r13      -- `rax := off`
  let b := emitMov64rm b r13 r11 8         -- `r13 := len`
  let b := emitAlu64rr b .sub r13 rcx      -- `r13 := len - width`
  let next2Off := b.bytes.size
  let b := emitJccRel8 b .b 0
  let b := emitAlu64rr b .cmp rax r13
  let next3Off := b.bytes.size
  let b := emitJccRel8 b .a 0
  -- Extended region hit! `rax := host_ptr + off`.
  let b := emitMov64rm b r13 r11 16
  let b := emitAlu64rr b .add rax r13
  let b := emitAlu64ri32 b .add rsp 8
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r11
  let b := emitRet b
  let nextPopOff := b.bytes.size
  let b := emitPop64 b rax
  let nextEntryOff := b.bytes.size
  let b := emitAlu64ri32 b .add r11 32
  let b := emitAlu64ri32 b .sub r12 1
  let backOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let failOff := b.bytes.size
  -- Miss: return `rax = 0` (`fault_vaddr` is preserved by caller before call).
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r11
  let b := emitAlu32rr b .xor rax rax
  let b := emitRet b
  let patchRel8 (buf : ByteArray) (jmpOff tgtOff : Nat) : ByteArray :=
    let delta : Int := (tgtOff : Int) - ((jmpOff + 2 : Nat) : Int)
    buf.set! (jmpOff + 1) (Int8.ofInt delta).toUInt8
  let bytes := patchRel8 b.bytes skipExtOff failOff
  let bytes := patchRel8 bytes nullExtOff failOff
  let bytes := match nextWOff? with
    | some off => patchRel8 bytes off nextEntryOff
    | none => bytes
  let bytes := patchRel8 bytes next1Off nextEntryOff
  let bytes := patchRel8 bytes next2Off nextPopOff
  let bytes := patchRel8 bytes next3Off nextPopOff
  let bytes := patchRel8 bytes backOff loopHeadOff
  { b with bytes }

/-- Emit compact slow-path load (`ldx w dst src off`): `~22 B`, calls shared `translateLoadTgt`.
    Writes `fault_vaddr` on miss before jumping to `faultAvTgt`. -/
def emitX64SlowLoad (b : CodeBuf) (w : MemWidth) (dst src : Reg) (off : Int16)
    (translateLoadTgt faultAvTgt : UInt32) : CodeBuf :=
  let disp := Int32.ofInt off.toInt
  let b :=
    if src.toNat < 10 then
      if disp == 0 then emitMov64rr b rax (hostRegOf src)
      else emitLea64Disp b rax (hostRegOf src) disp
    else
      let b := emitMov64rm b rax rsp frameOffGuestR10
      if disp == 0 then b else emitLea64Disp b rax rax disp
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitPush64 b rax              -- save `vaddr` in case of AV fault
  let b := emitCallFixup b translateLoadTgt
  let b := emitTest64rr b rax rax
  let okOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  -- Fault path: store `fault_vaddr` into `ctx + 0xF8` and jump to cold AV fault stub!
  let b := emitPop64 b rax
  let b := emitMov64rm b rcx rsp frameOffCtx
  let b := emitMov64mr b rcx ctxOffFaultVaddr rax
  let b := emitJmpFixup b faultAvTgt
  let okLandOff := b.bytes.size
  let b := emitAlu64ri32 b .add rsp 8    -- drop saved `vaddr`
  let b := if dst.toNat < 10 then emitMemLoadWidth b w (hostRegOf dst) rax 0 else b
  let delta : Int := (okLandOff : Int) - ((okOff + 2 : Nat) : Int)
  { b with bytes := b.bytes.set! (okOff + 1) (Int8.ofInt delta).toUInt8 }

/-- Emit compact slow-path store (`stx w dst src off` or `stImm w dst off imm`), calling `translateStoreTgt`. -/
def emitX64SlowStoreReg (b : CodeBuf) (w : MemWidth) (dst src : Reg) (off : Int16)
    (translateStoreTgt faultAvTgt : UInt32) : CodeBuf :=
  let disp := Int32.ofInt off.toInt
  let b :=
    if dst.toNat < 10 then
      if disp == 0 then emitMov64rr b rax (hostRegOf dst)
      else emitLea64Disp b rax (hostRegOf dst) disp
    else
      let b := emitMov64rm b rax rsp frameOffGuestR10
      if disp == 0 then b else emitLea64Disp b rax rax disp
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitPush64 b rax
  let b := emitCallFixup b translateStoreTgt
  let b := emitTest64rr b rax rax
  let okOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let b := emitPop64 b rax
  let b := emitMov64rm b rcx rsp frameOffCtx
  let b := emitMov64mr b rcx ctxOffFaultVaddr rax
  let b := emitJmpFixup b faultAvTgt
  let okLandOff := b.bytes.size
  let b := emitAlu64ri32 b .add rsp 8
  let b :=
    if src.toNat < 10 then emitMemStoreWidth b w rax 0 (hostRegOf src)
    else
      let b := emitMov64rm b rcx rsp frameOffGuestR10
      emitMemStoreWidth b w rax 0 rcx
  let delta : Int := (okLandOff : Int) - ((okOff + 2 : Nat) : Int)
  { b with bytes := b.bytes.set! (okOff + 1) (Int8.ofInt delta).toUInt8 }

def emitX64SlowStoreImm (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32)
    (translateStoreTgt faultAvTgt : UInt32) : CodeBuf :=
  let disp := Int32.ofInt off.toInt
  let b :=
    if dst.toNat < 10 then
      if disp == 0 then emitMov64rr b rax (hostRegOf dst)
      else emitLea64Disp b rax (hostRegOf dst) disp
    else
      let b := emitMov64rm b rax rsp frameOffGuestR10
      if disp == 0 then b else emitLea64Disp b rax rax disp
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitPush64 b rax
  let b := emitCallFixup b translateStoreTgt
  let b := emitTest64rr b rax rax
  let okOff := b.bytes.size
  let b := emitJccRel8 b .ne 0
  let b := emitPop64 b rax
  let b := emitMov64rm b rcx rsp frameOffCtx
  let b := emitMov64mr b rcx ctxOffFaultVaddr rax
  let b := emitJmpFixup b faultAvTgt
  let okLandOff := b.bytes.size
  let b := emitAlu64ri32 b .add rsp 8
  let b :=
    match w with
    | .b4 => emitMov32mi b rax 0 imm.toUInt32
    | _ =>
      let b := emitSext32Compact b rcx imm
      emitMemStoreWidth b w rax 0 rcx
  let delta : Int := (okLandOff : Int) - ((okOff + 2 : Nat) : Int)
  { b with bytes := b.bytes.set! (okOff + 1) (Int8.ofInt delta).toUInt8 }

#trjitt_verify_axioms invertCond_invert

end Trjitt.Backend.X64EmitOps
