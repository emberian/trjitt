import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.X64IsaLemmas
import Trjitt.Backend.X64CodeBuf
import Trjitt.Backend.X64EmitOps
import Trjitt.Backend.ColdOp

/-!
# Zen 5 x86-64 Shared `ext_regions` Window Resolver & Compact `ColdOp64` Bytecode Stepper
(`Trjitt.Backend.X64ColdStepper`)

Closes Zen 5 binary-size bloat and `direct_mapping` (`10 × 1 MB`) window-guard overhead:

1. **`emitX64ResolveWindowExtHelper` (`helperResolveWindowExt`):**
   - Called on flat-region miss inside `emitX64WinGuard` ONLY when `ctx->ext_regions_count != 0`.
   - Skips all 4 redundant flat-region probes, enforces a 64-bit wrap guard (`vaddr + (span - 1)`),
     enforces `ext_regions_ptr != NULL` and `(!writable) || ((flags & 3) == 1)` (WRITABLE and NOT COW!),
     and returns `rax = host_ptr + (vaddr - vm_addr)` directly for caching into `rdx`/`rcx` (`x64Win0`/`x64Win1`)!
2. **`emitX64ColdStepperCore`** (`X64Emit.emitDeoptEntry` in front of it):
   - Single per-program compact Zen 5 interpreter loop executing canonical 8-byte `ColdOp64` words
     from `.cold_raw_pool`, replacing per-slice native cold deopt clones (12–15-byte stub per guarded slice!).
   - Uses symbolic `CodeBuf` integer target IDs (`emitJmpFixup`/`emitJccFixup`/`emitLeaRipFixup`),
     working cleanly with both non-shrinking `applyX64Rel32Fixups` and 2-pass `finalizeX64CodeBuf`.
-/

namespace Trjitt.Backend.X64ColdStepper

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.ColdOp

/-! ## 1. Dedicated Zen 5 `ext_regions` Window Resolver (`helperResolveWindowExt`) -/

/-- Emit dedicated Zen 5 `ext_regions`-only window resolution subroutine (`CALL rel32`):
    - The probe saved the sibling window register. With two return addresses
      and the five saves below, the frame is 64 bytes above RSP.
      RAX holds the guest address and RCX holds the span.
    - Uses branchless `CMOV` `O(log R)` binary search over sorted `ext_regions` (`32` B/entry).
    - When `writable = true`, requires `(flags & 3) == 1` (`EXT_REGION_WRITABLE && !EXT_REGION_COW`),
      returning `0` on pending-COW regions so execution cleanly deopts to `translateStore` at the
      exact faulting store PC with exact `cu`.
    - Exit: `rax = host_ptr + (vaddr - vm_addr)` on hit, or `rax = 0` on miss/wrap/RO/COW.
    - Preserves ALL guest regs `rbx, rdi, rsi, r8..r14`, `rbp`, `r15`, AND `rdx`! -/
def emitX64ResolveWindowExtHelper (writable : Bool) (b : CodeBuf) : CodeBuf :=
  let ctxOff : Int32 := frameOffCtx + 64
  let b := emitPush64 b r10
  let b := emitPush64 b r11
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  -- 64-bit wrap guard: if `span != 0`, verify `vaddr + (span - 1)` does not overflow 64 bits
  let b := emitTest64rr b rcx rcx
  let wrapSkipPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitLea64Disp b r13 rcx (-1)
  let b := emitAlu64rr b .add r13 rax
  let wrapFailPatch := b.bytes.size + 2
  let b := emitJccRel32 b .b 0           -- `JC fail` (`CF == 1`)
  let wrapOkOff := b.bytes.size
  -- Load `ext_regions_count` (`+0x110`) and `ext_regions_ptr` (`+0x108`)
  let b := emitMov64rm b r11 rsp ctxOff
  let b := emitMov64rm b r12 r11 ctxOffExtRegionsCount       -- `r12 := hi = count`
  let b := emitTest64rr b r12 r12
  let cntZeroPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitMov64rm b r11 r11 ctxOffExtRegionsPtr         -- `r11 := ptr`
  let b := emitTest64rr b r11 r11
  let ptrNullPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  -- Branchless `CMOV` `O(log R)` binary search over sorted `TrjittExtRegion` (`32` B/entry)
  let b := emitAlu32rr b .xor r13 r13                        -- `r13 := lo = 0`
  let loopHeadOff := b.bytes.size
  let b := emitAlu64rr b .cmp r13 r12                        -- `lo >= hi`?
  let bsDonePatch := b.bytes.size + 2
  let b := emitJccRel32 b .ae 0
  let b := emitMov64rr b r14 r12
  let b := emitAlu64rr b .sub r14 r13
  let b := emitShift64imm b .shr r14 1
  let b := emitAlu64rr b .add r14 r13                        -- `r14 := mid = lo + ((hi - lo) >>> 1)`
  let b := emitMov64rr b r10 r14
  let b := emitShift64imm b .shl r10 5                       -- `mid * 32`
  let b := emitAlu64rr b .add r10 r11                        -- `&ext_regions[mid]`
  let b := emitMov64rm b r10 r10 0                           -- `entry[mid].vm_addr`
  let b := emitAlu64rr b .cmp rax r10                        -- `vaddr` vs `vm_addr`
  let b := emitCmovcc64rr b .b r12 r14                       -- `vaddr < vm_addr => hi := mid`
  let b := emitLea64Disp b r14 r14 1                         -- `r14 := mid + 1` (preserves RFLAGS!)
  let b := emitCmovcc64rr b .ae r13 r14                      -- `vaddr >= vm_addr => lo := mid + 1`
  let backPatch := b.bytes.size + 1
  let b := emitJmpRel32 b 0
  let bsDoneOff := b.bytes.size
  -- Candidate is `idx = lo - 1` iff `lo > 0`
  let b := emitTest64rr b r13 r13
  let loZeroPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  let b := emitAlu64ri32 b .sub r13 1
  let b := emitShift64imm b .shl r13 5
  let b := emitAlu64rr b .add r11 r13                        -- `r11 := &ext_regions[lo - 1]`
  -- Bounds check (`off = vaddr - vm_addr`, `off + span <= len`)
  let b := emitMov64rr b r12 rax
  let b := emitMov64rm b r13 r11 0                           -- `vm_addr`
  let b := emitAlu64rr b .sub r12 r13                        -- `r12 := off`
  let belowPatch := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitMov64rm b r13 r11 8                           -- `len`
  let b := emitAlu64rr b .sub r13 rcx                        -- `len - span`
  let spanTooBigPatch := b.bytes.size + 2
  let b := emitJccRel32 b .b 0
  let b := emitAlu64rr b .cmp r12 r13                        -- `off <= len - span`
  let offTooBigPatch := b.bytes.size + 2
  let b := emitJccRel32 b .a 0
  -- Require WRITABLE and NOT COW (`(flags & 3) == 1`) when `writable = true`
  let (b, flagsNePatch?) :=
    if writable then
      let b := emitMov32rm b r13 r11 24
      let b := emitAlu32ri32 b .and r13 3
      let b := emitAlu32ri32 b .cmp r13 1
      let p := b.bytes.size + 2
      let b := emitJccRel32 b .ne 0
      (b, some p)
    else (b, none)
  -- Hit! `rax := host_ptr + off`
  let b := emitMov64rm b rax r11 16
  let b := emitAlu64rr b .add rax r12
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r11
  let b := emitPop64 b r10
  let b := emitRet b
  let failOff := b.bytes.size
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r11
  let b := emitPop64 b r10
  let b := emitAlu32rr b .xor rax rax
  let b := emitRet b
  let patchRel32 (buf : ByteArray) (patchOff tgtOff : Nat) : ByteArray :=
    let delta : Int := (tgtOff : Int) - ((patchOff + 4 : Nat) : Int)
    CodeBuf.patchI32LE buf patchOff (Int32.ofInt delta)
  b.withBytes fun bytes0 =>
    let bytes := patchRel32 bytes0 wrapSkipPatch wrapOkOff
    let bytes := patchRel32 bytes wrapFailPatch failOff
    let bytes := patchRel32 bytes cntZeroPatch failOff
    let bytes := patchRel32 bytes ptrNullPatch failOff
    let bytes := patchRel32 bytes bsDonePatch bsDoneOff
    let bytes := patchRel32 bytes backPatch loopHeadOff
    let bytes := patchRel32 bytes loZeroPatch failOff
    let bytes := patchRel32 bytes belowPatch failOff
    let bytes := patchRel32 bytes spanTooBigPatch failOff
    let bytes := patchRel32 bytes offTooBigPatch failOff
    match flagsNePatch? with
    | some p => patchRel32 bytes p failOff
    | none => bytes

/-! ## 2. Shared Hardware RSB `.pc_table` Call Sequence & Zen 5 `ColdOp64` Stepper -/

/-- Compute per-call frame pointer increment (`0` for v1/v2 manual frames, `2*frameSize` if gaps,
    else `frameSize`). -/
@[inline] def x64CallFrameStep (ver : Version) (cfg : AgaveConfig) : Int32 :=
  if ver.manualStackFrameBump then 0
  else if cfg.enableStackFrameGaps then Int32.ofInt (2 * cfg.stackFrameSize)
  else Int32.ofInt cfg.stackFrameSize

/-- Each group of 256 PCs has a pointer to a vector of 16-bit dictionary
    indices. Its top 256 values index the sparse tail of signed leader
    displacements and large dictionary indices. Keep RCX at the table base
    for direct jumps. The caller has already checked the PC bound. -/
def lookupCallPc (b : CodeBuf) (pc : X64Reg) (table : UInt32) : CodeBuf :=
  let b := emitPush64 b r11
  let b := emitLeaRipFixup b rcx table
  let b := emitMov32rr b rax pc
  let b := emitShift32imm b .shr rax 8
  let b := emitLea64Sib b rax rcx rax ⟨2, by decide⟩ 0
  let b := emitMov32rm b r11 rax 0
  let b := emitAlu64rr b .add r11 rcx
  let b := emitMov32rr b rax pc
  let b := emitAlu32ri32 b .and rax 255
  let b := emitLea64Sib b rax r11 rax ⟨1, by decide⟩ 0
  let b := emitMovzx16rm b rax rax 0
  let b := emitAlu32ri32 b .cmp rax 0xff00
  let skip := b.bytes.size + 1
  let b := emitJccRel8 b .b 0
  let b := emitLea64Sib b rax r11 rax ⟨2, by decide⟩ (512 - 4 * 0xff00)
  let b := emitMov32rm b rax rax 0
  let delta := (b.bytes.size - skip - 1).toUInt8
  let b := b.withBytes fun bytes => bytes.set! skip delta
  emitPop64 b r11

/-- Exact byte displacement from the end of `lea rcx, [rip + disp32]` to the instruction
    immediately after `emitX64RsbCallPcTableSeq` (`jmp rdx`). Zero relaxable fixups appear inside
    the sequence, so this displacement is completely fixed by `step`. -/
@[inline] def rsbAfterDisp (step : Int32) : Int32 :=
  if step == 0 then 159
  else if -128 ≤ step.toInt && step.toInt ≤ 127 then 167
  else 173

/-- Emit caller-side uniform 112-byte RSB call frame setup and PC dispatch ; the callee's `exit` takes the frame off.
    - Entry: `rax = old_depth` (depth check already passed!), `rdx = tgtPc` (`0 ≤ tgtPc < numSlots`),
      guest regs live, `rsp ≡ 0 mod 16`.
    - Pushes the return IP (`after`) above `r11..rbp` + 64-byte header so `EXIT` unwinds identically
      for direct, indirect (`callReg`) and mid-block calls.
    - Positive `.pc_table[tgtPc]` (`0x40000000 ||| wordOff`) routes through `coldMidShared` passing
      `poolByteOff` and `tgtPc` in the callee's `[callee_rsp + 16/24]` slots (`0` interior code/fixups!).
    - Negative `.pc_table[tgtPc]` jumps directly to the hot `.directLeader` `MachBlock`. -/
def emitX64RsbCallPcTableSeq (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (pcTableTgt coldMidSharedTgt : UInt32) : CodeBuf :=
  let step := x64CallFrameStep ver cfg
  let b := emitLeaRipRel b rcx (rsbAfterDisp step)
  let b := emitPush64 b rcx
  let b := emitPush64 b r11
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitPush64 b rbp
  let b := emitAlu64ri32 b .sub rsp (calleeHeaderBytes + 16)
  -- Caller frame sits at `rsp + 112` (8 retIp + 40 saves + 64 header = 112 B, `rsp ≡ 0 mod 16`).
  let b := emitMov64rm b rcx rsp (112 + frameOffCtx)
  let b := emitMov64mr b rsp frameOffCtx rcx
  let b := emitMov64rm b rcx rsp (112 + frameOffEntryRsp)
  let b := emitMov64mr b rsp frameOffEntryRsp rcx
  let b := emitAlu64ri32 b .add rax 1
  let b := emitMov64mr b rsp frameOffCallDepth rax
  let b := emitMov64rm b rcx rsp (112 + frameOffGuestR10)
  let b := if step == 0 then b else emitAlu64ri32 b .add rcx step
  let b := emitMov64mr b rsp frameOffGuestR10 rcx
  let b := if step == 0 then b else emitAlu64ri32 b .add rbp step
  -- Resolve `.pc_table[rdx]`: negative = `.directLeader` hot block, positive = tagged `ColdOp64` mid-block/empty!
  let b := lookupCallPc b rdx pcTableTgt
  let b := emitTest32rr b rax rax
  let jnsOff := b.bytes.size
  let b := emitJccRel8 b .ns 0
  -- Direct leader (`eax < 0`): `rdx := &pc_table + sext32(eax)`
  let b := emitMovsxd b rdx rax
  let b := emitAlu64rr b .add rdx rcx
  let jmpOff := b.bytes.size
  let b := emitJmpRel8 b 0
  -- Cold mid-block / `.empty` (`eax = 0x40000000 | wordOff > 0`):
  let coldOff := b.bytes.size
  let b := emitAlu32ri32 b .and rax 0x3FFFFFFF
  let b := emitShift64imm b .shl rax 3
  let b := emitMov64mr b rsp 16 rax
  let b := emitMov64mr b rsp 24 rdx
  let b := emitLeaRipFixup b rdx coldMidSharedTgt
  let callOff := b.bytes.size
  let jnsDelta : Int := (coldOff : Int) - ((jnsOff + 2 : Nat) : Int)
  let jmpDelta : Int := (callOff : Int) - ((jmpOff + 2 : Nat) : Int)
  let b := b.withBytes fun bytes0 =>
    let bytes1 := bytes0.set! (jnsOff + 1) (Int8.ofInt jnsDelta).toUInt8
    bytes1.set! (jmpOff + 1) (Int8.ofInt jmpDelta).toUInt8
  emitJmpReg b rdx

/-- Entry stub for `coldMidShared` (entered via `CALL rdx` from `.callReg` or mid-block call).
    Reads `(poolByteOff, startPc)` from callee `[rsp + 16/24]`, pushes mode marker `1` (`MIDBLOCK`),
    zeroes `rcx` (`refundRem = 0`), and jumps directly to `coldStepCore`. -/
def emitX64ColdMidEntry (b : CodeBuf) (coldStepCoreTgt : UInt32) : CodeBuf :=
  let b := emitMov64rm b rax rsp frameOffWin0Spill         -- `rax := poolByteOff`
  let b := emitMov64rm b rdx rsp frameOffWin1Spill         -- `rdx := startPc`
  let b := emitMov32ri b rcx 1
  let b := emitPush64 b rcx                                -- `[rsp + 0] := 1` (`MIDBLOCK` mode!)
  let b := emitAlu32rr b .xor rcx rcx                      -- `rcx := 0` (`refundRem = 0`)
  emitJmpFixup b coldStepCoreTgt

/-- Configuration enabling shared mid-block `callx` interpretation (`coldOpcEmpty .. coldOpcExit`)
    inside `emitX64ColdStepperCore`. -/
structure X64ColdMidConfig where
  ver             : Version
  cfg             : AgaveConfig
  numSlots        : Nat
  hasSyscalls     : Bool
  pcTableTgt      : UInt32
  coldMidTgt      : UInt32
  coldStepCoreTgt : UInt32
  syscallTrampTgt : UInt32
  overrunStubTgt  : UInt32
  deriving Inhabited

def allocLbl (o : Array UInt32) : UInt32 × Array UInt32 :=
  (o.size.toUInt32, o.push 0)

def emitX64ColdCase (st : CodeBuf × Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (doneLbl : UInt32) : CodeBuf × Array UInt32 :=
  let (bIn, oIn) := st
  let (nextLbl, o1) := allocLbl oIn
  let b1 := emitAlu32ri32 bIn .cmp rax (Int32.ofInt tag.toNat)
  let b2 := emitJccFixup b1 .ne nextLbl
  let b3 := body b2
  let b4 := emitJmpFixup b3 doneLbl
  b4.recordTarget o1 nextLbl

/-- Reload guest `r0..r9` from `ctx` (`rbx`, loaded LAST) and sync `[rsp + frameOffGuestR10 + 8] := ctx.regs[10]`.
    Preserves `rax` (`exitCode`) and `rcx` (`haltPc`) for trap paths jumping to `epilogueCommon`. -/
def emitX64ReloadGuestRegs (bias : Nat) (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rm b rdx rbx 80
  let b := emitMov64mr b rsp (frameOffGuestR10 + 8) rdx
  let b := emitMov64ri b r12 0x200000000
  let b := emitAlu64rr b .sub rdx r12
  let b := emitMov64rm b rbp rbx ctxOffStackPtr
  let b := emitX64PinFrame b rdx bias
  let b := emitMov64rm b rdi rbx 8
  let b := emitMov64rm b rsi rbx 16
  let b := emitMov64rm b r8  rbx 24
  let b := emitMov64rm b r9  rbx 32
  let b := emitMov64rm b r10 rbx 40
  let b := emitMov64rm b r11 rbx 48
  let b := emitMov64rm b r12 rbx 56
  let b := emitMov64rm b r13 rbx 64
  let b := emitMov64rm b r14 rbx 72
  emitMov64rm b rbx rbx 0

def emitX64ColdAlu64Cases (st : CodeBuf × Array UInt32)
    (lblStoreNext1 lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  -- Stepper live regs: `r12 = valDst`, `r13 = rhs`, `r14 = immU32`, `r10 = rawOpc`; `rax/rcx/rdx` scratch!
  let st := emitX64ColdCase st coldOpcAdd64    (fun b => emitAlu64rr b .add r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcSub64    (fun b => emitAlu64rr b .sub r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcSub64Rev (fun b =>
    let b := emitMov64rr b rdx r13
    let b := emitAlu64rr b .sub rdx r12
    emitMov64rr b r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMul64    (fun b => emitImul64rr b r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcDiv64 (fun b =>
    let b := emitTest64rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r13
    emitMov64rr b r12 rax) lblStoreNext1
  let st := emitX64ColdCase st coldOpcDiv64Zext (fun b =>
    let b := emitTest64rr b r14 r14
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r14
    emitMov64rr b r12 rax) lblStoreNext1
  let st := emitX64ColdCase st coldOpcOr64     (fun b => emitAlu64rr b .or r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcAnd64    (fun b => emitAlu64rr b .and r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcLsh64 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift64cl b .shl r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcRsh64 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift64cl b .shr r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcNeg64    (fun b => emitNeg64 b r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMod64 (fun b =>
    let b := emitTest64rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r13
    emitMov64rr b r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMod64Zext (fun b =>
    let b := emitTest64rr b r14 r14
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r14
    emitMov64rr b r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcXor64    (fun b => emitAlu64rr b .xor r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMov64    (fun b => emitMov64rr b r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcArsh64 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift64cl b .sar r12) lblStoreNext1
  let emitSignedDivMod64 (s : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool) :=
    let (bIn, oIn) := s
    let (nextLbl, o1) := allocLbl oIn
    let (doIdivLbl, o2) := allocLbl o1
    let b := emitAlu32ri32 bIn .cmp rax (Int32.ofInt tag.toNat)
    let b := emitJccFixup b .ne nextLbl
    let b := emitTest64rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitAlu64ri32 b .cmp r13 (-1)
    let b := emitJccFixup b .ne doIdivLbl
    let b := emitMov64ri b rax 0x8000000000000000
    let b := emitAlu64rr b .cmp r12 rax
    let b := emitJccFixup b .e lblTrapDivOvf
    let (b, o2) := b.recordTarget o2 doIdivLbl
    let b := emitMov64rr b rax r12
    let b := emitCqo b
    let b := emitIdiv64 b r13
    let b := emitMov64rr b r12 (if isMod then rdx else rax)
    let b := emitJmpFixup b lblStoreNext1
    b.recordTarget o2 nextLbl
  let st := emitSignedDivMod64 st coldOpcSdiv64 false
  let st := emitSignedDivMod64 st coldOpcSmod64 true
  let st := emitX64ColdCase st coldOpcHor64 (fun b =>
    let b := emitMov64rr b rdx r14
    let b := emitShift64imm b .shl rdx 32
    emitAlu64rr b .or r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcUhmul64 (fun b =>
    let b := emitMov64rr b rax r12
    let b := emitMov64rr b rcx r13
    let b := emitTest32ri32 b r10 0x80
    let b := emitCmovcc64rr b .e rcx r14
    let b := emitMul64 b rcx
    emitMov64rr b r12 rdx) lblStoreNext1
  emitX64ColdCase st coldOpcShmul64 (fun b =>
    let b := emitMov64rr b rax r12
    let b := emitImul64Wide b r13
    emitMov64rr b r12 rdx) lblStoreNext1

def emitX64ColdAlu32Cases (st : CodeBuf × Array UInt32)
    (lblAlu32Fin lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let st := emitX64ColdCase st coldOpcAdd32    (fun b => emitAlu32rr b .add r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcSub32    (fun b => emitAlu32rr b .sub r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcSub32Rev (fun b =>
    let b := emitMov32rr b rdx r13
    let b := emitAlu32rr b .sub rdx r12
    emitMov32rr b r12 rdx) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcMul32    (fun b => emitImul32rr b r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcDiv32 (fun b =>
    let b := emitTest32rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov32rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv32 b r13
    emitMov32rr b r12 rax) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcOr32     (fun b => emitAlu32rr b .or r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcAnd32    (fun b => emitAlu32rr b .and r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcLsh32 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift32cl b .shl r12) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcRsh32 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift32cl b .shr r12) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcNeg32    (fun b => emitNeg32 b r12) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcMod32 (fun b =>
    let b := emitTest32rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov32rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv32 b r13
    emitMov32rr b r12 rdx) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcXor32    (fun b => emitAlu32rr b .xor r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcMov32    (fun b => emitMov32rr b r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcArsh32 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift32cl b .sar r12) lblAlu32Fin
  let emitSignedDivMod32 (s : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool) :=
    let (bIn, oIn) := s
    let (nextLbl, o1) := allocLbl oIn
    let (doIdivLbl, o2) := allocLbl o1
    let b := emitAlu32ri32 bIn .cmp rax (Int32.ofInt tag.toNat)
    let b := emitJccFixup b .ne nextLbl
    let b := emitTest32rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitAlu32ri32 b .cmp r13 (-1)
    let b := emitJccFixup b .ne doIdivLbl
    let b := emitAlu32ri32 b .cmp r12 (Int32.ofUInt32 0x80000000)
    let b := emitJccFixup b .e lblTrapDivOvf
    let (b, o2) := b.recordTarget o2 doIdivLbl
    let b := emitMov32rr b rax r12
    let b := emitCdq b
    let b := emitIdiv32 b r13
    let b := emitMov32rr b r12 (if isMod then rdx else rax)
    let b := emitJmpFixup b lblAlu32Fin
    b.recordTarget o2 nextLbl
  let st := emitSignedDivMod32 st coldOpcSdiv32 false
  emitSignedDivMod32 st coldOpcSmod32 true

def emitX64ColdMemAndEndianCases (st : CodeBuf × Array UInt32)
    (lblLoop lblStoreNext1 lblNext1 lblTrapAvLoad lblTrapAvStore translateLoad translateStore : UInt32) :
    CodeBuf × Array UInt32 :=
  -- Architectural 1-CU no-op (`0x1E`: `.nop 1` / `.checkedWindow`, `curPc += 1`)
  let st := emitX64ColdCase st coldOpcNop (fun b => b) lblNext1
  -- The dictionary entry for LDDW includes its literal at +8.
  let st := emitX64ColdCase st coldOpcLddw (fun b =>
    let b := emitMov64rm b r12 rdx 8
    let b := emitLea64Sib b rdx rbx r11 ⟨3, by decide⟩ 0
    let b := emitMov64mr b rdx 0 r12
    emitAlu64ri32 b .add rsi 2) lblLoop
  -- Endian (`0x32 .. 0x37`)
  let st := emitX64ColdCase st coldOpcLe16 (fun b => emitMovzx16_64 b r12 r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcLe32 (fun b => emitMov32rr b r12 r12)    lblStoreNext1
  let st := emitX64ColdCase st coldOpcLe64 (fun b => b)                        lblNext1
  let st := emitX64ColdCase st coldOpcBe16 (fun b =>
    let b := emitRor16imm b r12 8
    emitMovzx16_64 b r12 r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcBe32 (fun b => emitBswap32 b r12)        lblStoreNext1
  let st := emitX64ColdCase st coldOpcBe64 (fun b => emitBswap64 b r12)        lblStoreNext1
  -- Memory Loads (`LDX`: `0x38 .. 0x3B`; `r13 = regs[src]`, `rbp = sext16(off)`)
  -- Note: `[rsp + 16]` ALREADY holds `ctx`, matching `translateLoad`/`translateStore` ABI directly!
  let emitLdx (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitX64ColdCase s tag (fun b =>
      let b := emitMov64rr b rax r13
      let b := emitAlu64rr b .add rax rbp
      let b := emitMov64rr b rdx rax                 -- preserved across `translateLoad` for `fault_vaddr`!
      let b := emitMov32ri b rcx w.bytes.toUInt32
      let b := emitMov32ri b r14 w.bytes.toUInt32    -- preserved across `translateLoad` for `fault_len`!
      -- In `DEOPT` mode (`r8 > 1`), temporarily restore `r9` (`refundRem`) onto `r15` so
      -- `EXT_REGION_LAZY_READ` inside `translateLoad` observes exact guest `ctx.cu`.
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePreOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .add x64Cu r9
      let afterPreOff := b.bytes.size
      let preDelta : Int := (afterPreOff : Int) - ((jbePreOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePreOff + 1) (Int8.ofInt preDelta).toUInt8
      let b := emitCallFixup b translateLoad
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePostOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .sub x64Cu r9
      let afterPostOff := b.bytes.size
      let postDelta : Int := (afterPostOff : Int) - ((jbePostOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePostOff + 1) (Int8.ofInt postDelta).toUInt8
      let b := emitTest64rr b rax rax
      let b := emitJccFixup b .e lblTrapAvLoad
      match w with
      | .b1 => emitMovzx8rm b r12 rax 0
      | .b2 => emitMovzx16rm b r12 rax 0
      | .b4 => emitMov32rm b r12 rax 0
      | .b8 => emitMov64rm b r12 rax 0) lblStoreNext1
  let st := emitLdx st coldOpcLdx1 .b1
  let st := emitLdx st coldOpcLdx2 .b2
  let st := emitLdx st coldOpcLdx4 .b4
  let st := emitLdx st coldOpcLdx8 .b8
  -- Memory Stores (`STX`/`STImm`: `0x3C .. 0x3F`; `r12 = regs[dst]`, `rbp = sext16(off)`, `r13 = val`)
  let emitSt (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitX64ColdCase s tag (fun b =>
      let b := emitMov64rr b rax r12
      let b := emitAlu64rr b .add rax rbp
      let b := emitMov64rr b rdx rax
      let b := emitMov32ri b rcx w.bytes.toUInt32
      let b := emitMov32ri b r14 w.bytes.toUInt32
      -- In `DEOPT` mode (`r8 > 1`), temporarily restore `r9` (`refundRem`) onto `r15` so
      -- `EXT_REGION_COW` `syscall_trampoline` inside `translateStore` observes exact guest `ctx.cu`.
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePreOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .add x64Cu r9
      let afterPreOff := b.bytes.size
      let preDelta : Int := (afterPreOff : Int) - ((jbePreOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePreOff + 1) (Int8.ofInt preDelta).toUInt8
      let b := emitCallFixup b translateStore
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePostOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .sub x64Cu r9
      let afterPostOff := b.bytes.size
      let postDelta : Int := (afterPostOff : Int) - ((jbePostOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePostOff + 1) (Int8.ofInt postDelta).toUInt8
      let b := emitTest64rr b rax rax
      let b := emitJccFixup b .e lblTrapAvStore
      match w with
      | .b1 => emitMov8mr b rax 0 r13
      | .b2 => emitMov16mr b rax 0 r13
      | .b4 => emitMov32mr b rax 0 r13
      | .b8 => emitMov64mr b rax 0 r13) lblNext1
  let st := emitSt st coldOpcSt1 .b1
  let st := emitSt st coldOpcSt2 .b2
  let st := emitSt st coldOpcSt4 .b4
  emitSt st coldOpcSt8 .b8

def emitX64ColdJccDispatch (st : CodeBuf × Array UInt32) (is32 : Bool)
    (lblTaken lblNotTaken : UInt32) : CodeBuf × Array UInt32 :=
  let (b, o) := st
  -- `condCode = if isReg (r10 & 0x80) then r14 (immU32) else rcx (src nibble)`
  let b := emitMov32rr b rax rcx
  let b := emitTest32ri32 b r10 0x80
  let b := emitCmovcc64rr b .ne rax r14
  -- Handle `.set` (`3`) via `TEST r12, r13; JNE lblTaken`
  let (lblNotSet, o) := allocLbl o
  let b := emitAlu32ri32 b .cmp rax 3
  let b := emitJccFixup b .ne lblNotSet
  let b := if is32 then emitTest32rr b r12 r13 else emitTest64rr b r12 r13
  let b := emitJccFixup b .ne lblTaken
  let b := emitJmpFixup b lblNotTaken
  let (b, o) := b.recordTarget o lblNotSet
  -- Handle remaining 10 ordered/equality conditions via `CMP r12, r13; Jcc lblTaken`
  let conds : List (UInt8 × X64Cond) := [
    (0, .e), (1, .a), (2, .ae), (4, .ne), (5, .g),
    (6, .ge), (7, .b), (8, .be), (9, .l), (10, .le)
  ]
  let (bFin, oFin) := conds.foldl (fun (bCur, oCur) (code, cc) =>
    let (nextLbl, o1) := allocLbl oCur
    let b1 := emitAlu32ri32 bCur .cmp rax (Int32.ofInt code.toNat)
    let b2 := emitJccFixup b1 .ne nextLbl
    let b3 := if is32 then emitAlu32rr b2 .cmp r12 r13 else emitAlu64rr b2 .cmp r12 r13
    let b4 := emitJccFixup b3 cc lblTaken
    let b5 := emitJmpFixup b4 lblNotTaken
    b5.recordTarget o1 nextLbl) (b, o)
  (emitJmpFixup bFin lblNotTaken, oFin)


/-! ## 4. Pre-Baked 75-Block Cold Stepper Case Tables (`Alu64`, `Alu32`, `MemAndEndian`, `JccDispatch`) -/

section ColdCasesTemplate

@[inline] private def lblMap (o₀ : Array UInt32) (mapExt : UInt32 → UInt32) (s : UInt32) : UInt32 :=
  if s < 100 then o₀.size.toUInt32 + s else mapExt s

private structure ShiftedLbl (b₀ : CodeBuf) (o₀ : Array UInt32) (mapExt : UInt32 → UInt32)
    (pe pf : CodeBuf × Array UInt32) : Prop where
  buf   : ShiftedFx b₀ (lblMap o₀ mapExt) pe.1 pf.1
  offs  : pf.2 = o₀ ++ pe.2.map (b₀.bytes.size.toUInt32 + ·)
  small : pe.2.size ≤ 90

private theorem list_push_set_self : ∀ (xs : List UInt32) (z v : UInt32),
    (xs ++ [z]).set xs.length v = xs ++ [v]
  | [], _, _ => rfl
  | x :: xs, z, v => congrArg (x :: ·) (list_push_set_self xs z v)

private theorem list_push2_set : ∀ (xs : List UInt32) (z v0 v1 : UInt32),
    ((xs ++ [z, z]).set (xs.length + 1) v1).set xs.length v0 = xs ++ [v0, v1]
  | [], _, _, _ => rfl
  | x :: xs, z, v0, v1 => by
    show (x :: ((xs ++ [z, z]).set (xs.length + 1) v1)).set (xs.length + 1) v0 = x :: (xs ++ [v0, v1])
    exact congrArg (x :: ·) (list_push2_set xs z v0 v1)

private theorem array_push_set_self (a : Array UInt32) (z v : UInt32) :
    (a.push z).set! a.size v = a.push v := by
  apply Array.ext'
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.toList_push, ← Array.length_toList]
  exact list_push_set_self a.toList z v

private theorem array_push2_set (a : Array UInt32) (z v0 v1 : UInt32) :
    (((a.push z).push z).set! (a.size + 1) v1).set! a.size v0 = (a.push v0).push v1 := by
  apply Array.ext'
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, Array.toList_push,
    List.append_assoc, List.singleton_append, ← Array.length_toList]
  exact list_push2_set a.toList z v0 v1

private theorem foldl_push_eq_append_map (arr : Array UInt32) (base : UInt32) (o : Array UInt32) :
    arr.foldl (fun acc x => acc.push (base + x)) o = o ++ arr.map (base + ·) := by
  apply Array.ext'
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List UInt32) (acc : Array UInt32),
      (xs.foldl (fun a x => a.push (base + x)) acc).toList = acc.toList ++ xs.map (base + ·) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp [ih, List.append_assoc]
  rw [h]; simp

private theorem shiftedLbl_base (b₀ : CodeBuf) (o₀ : Array UInt32) (mapExt : UInt32 → UInt32) :
    ShiftedLbl b₀ o₀ mapExt (emptyCodeBuf, #[]) (b₀, o₀) where
  buf := ShiftedFx.base b₀ (lblMap o₀ mapExt)
  offs := by simp
  small := Nat.zero_le 90

private theorem shiftedFx_callExt {b₀ : CodeBuf} {o₀ : Array UInt32} {mapExt : UInt32 → UInt32}
    (be bf : CodeBuf) (k tgt : UInt32) (hk : ¬ (k < 100)) (ht : mapExt k = tgt)
    [h : ShiftedFx b₀ (lblMap o₀ mapExt) be bf] :
    ShiftedFx b₀ (lblMap o₀ mapExt) (emitCallFixup be k) (emitCallFixup bf tgt) := by
  have hm : lblMap o₀ mapExt k = tgt := by unfold lblMap; rw [ite_eq_right hk, ht]
  rw [← hm]
  exact shifted_emitCallFixup (b₀ := b₀) (m := lblMap o₀ mapExt) be bf k

private theorem shiftedFx_jccExt {b₀ : CodeBuf} {o₀ : Array UInt32} {mapExt : UInt32 → UInt32}
    (be bf : CodeBuf) (cc : X64Cond) (k tgt : UInt32) (hk : ¬ (k < 100)) (ht : mapExt k = tgt)
    [h : ShiftedFx b₀ (lblMap o₀ mapExt) be bf] :
    ShiftedFx b₀ (lblMap o₀ mapExt) (emitJccFixup be cc k) (emitJccFixup bf cc tgt) := by
  have hm : lblMap o₀ mapExt k = tgt := by unfold lblMap; rw [ite_eq_right hk, ht]
  rw [← hm]
  exact shifted_emitJccFixup (b₀ := b₀) (m := lblMap o₀ mapExt) be bf cc k

private theorem shiftedFx_jmpExt {b₀ : CodeBuf} {o₀ : Array UInt32} {mapExt : UInt32 → UInt32}
    (be bf : CodeBuf) (k tgt : UInt32) (hk : ¬ (k < 100)) (ht : mapExt k = tgt)
    [h : ShiftedFx b₀ (lblMap o₀ mapExt) be bf] :
    ShiftedFx b₀ (lblMap o₀ mapExt) (emitJmpFixup be k) (emitJmpFixup bf tgt) := by
  have hm : lblMap o₀ mapExt k = tgt := by unfold lblMap; rw [ite_eq_right hk, ht]
  rw [← hm]
  exact shifted_emitJmpFixup (b₀ := b₀) (m := lblMap o₀ mapExt) be bf k

private theorem coldCase_offs_size (st : CodeBuf × Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (done : UInt32) :
    (emitX64ColdCase st tag body done).2.size = st.2.size + 1 := by
  rcases st with ⟨b, o⟩
  simp [emitX64ColdCase, allocLbl, CodeBuf.recordTarget_eq]

private theorem shiftedLbl_coldCase {b₀ : CodeBuf} {o₀ : Array UInt32} {mapExt : UInt32 → UInt32}
    (ho : o₀.size < 0x10000000)
    {pe pf : CodeBuf × Array UInt32}
    {tag : UInt8} {bodyE bodyF : CodeBuf → CodeBuf} {doneE doneF : UInt32}
    (h : ShiftedLbl b₀ o₀ mapExt pe pf)
    (hbody : ∀ xe xf, ShiftedFx b₀ (lblMap o₀ mapExt) xe xf →
      ShiftedFx b₀ (lblMap o₀ mapExt) (bodyE xe) (bodyF xf))
    (hdE : ¬ (doneE < 100)) (hdM : mapExt doneE = doneF)
    (hsm : pe.2.size + 1 ≤ 90) :
    ShiftedLbl b₀ o₀ mapExt
      (emitX64ColdCase pe tag bodyE doneE)
      (emitX64ColdCase pf tag bodyF doneF) := by
  rcases pe with ⟨be, oe⟩
  rcases pf with ⟨bf, of_⟩
  rcases h with ⟨hbuf, hoffs, _⟩
  try dsimp only at hbuf hoffs hsm
  have hof_sz : of_.size = o₀.size + oe.size := by rw [hoffs, Array.size_append, Array.size_map]
  have hoe_u : oe.size.toUInt32.toNat = oe.size := by
    simp [Nat.toUInt32, Nat.mod_eq_of_lt (show oe.size < 2 ^ 32 by omega)]
  have hof_u : of_.size.toUInt32.toNat = of_.size := by
    simp [Nat.toUInt32, hof_sz, Nat.mod_eq_of_lt (show o₀.size + oe.size < 2 ^ 32 by omega)]
  have hlt100 : oe.size.toUInt32 < 100 := by
    rw [UInt32.lt_iff_toNat_lt, hoe_u]; change oe.size < 100; omega
  have hm_next : lblMap o₀ mapExt oe.size.toUInt32 = of_.size.toUInt32 := by
    unfold lblMap; rw [ite_eq_left hlt100, hof_sz, nat_add_toUInt32]
  haveI : ShiftedFx b₀ (lblMap o₀ mapExt) be bf := hbuf
  haveI h1 : ShiftedFx b₀ (lblMap o₀ mapExt)
      (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat))
      (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) := inferInstance
  haveI h2 : ShiftedFx b₀ (lblMap o₀ mapExt)
      (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32)
      (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32) := by
    rw [← hm_next]; infer_instance
  haveI h3 : ShiftedFx b₀ (lblMap o₀ mapExt)
      (bodyE (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32))
      (bodyF (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32)) :=
    hbody _ _ h2
  have h4 : ShiftedFx b₀ (lblMap o₀ mapExt)
      (emitJmpFixup (bodyE (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32)) doneE)
      (emitJmpFixup (bodyF (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32)) doneF) :=
    shiftedFx_jmpExt _ _ doneE doneF hdE hdM (h := h3)
  unfold emitX64ColdCase allocLbl
  dsimp only
  rw [CodeBuf.recordTarget_eq, CodeBuf.recordTarget_eq, hoe_u, hof_u, array_push_set_self, array_push_set_self]
  refine ⟨h4, ?_, by rw [Array.size_push]; exact hsm⟩
  dsimp only
  rw [h4.size_eq, nat_add_toUInt32, hoffs]
  apply Array.ext'; simp [List.append_assoc]

@[inline] private def applyColdTmpl (b : CodeBuf) (o : Array UInt32)
    (mapExt : UInt32 → UInt32)
    (tmpl : ByteArray × Array Trjitt.Tactics.FrameSpec.FixupSlab.Entry × Array UInt32) :
    CodeBuf × Array UInt32 :=
  match b with
  | ⟨bytes, pcOffs, fixups⟩ =>
    let base := bytes.size.toUInt32
    let m := lblMap o mapExt
    (⟨bytes ++ tmpl.1, pcOffs, replayFixups base m tmpl.2.1 fixups⟩,
     tmpl.2.2.foldl (fun acc x => acc.push (base + x)) o)

private theorem ShiftedLbl.to_applyColdTmpl {b₀ : CodeBuf} {o₀ : Array UInt32} {mapExt : UInt32 → UInt32}
    {pe pf : CodeBuf × Array UInt32} (h : ShiftedLbl b₀ o₀ mapExt pe pf) :
    pf = applyColdTmpl b₀ o₀ mapExt (pe.1.bytes, pe.1.fixups, pe.2) := by
  rcases pf with ⟨bf, of_⟩
  rcases pe with ⟨be, oe⟩
  rcases b₀ with ⟨bb, bp, bfx⟩
  rcases h with ⟨hbuf, hoffs, _⟩
  have hb := hbuf.to_template
  dsimp only [applyColdTmpl] at hb hoffs ⊢
  rw [foldl_push_eq_append_map, hb, hoffs]

/-! ### 4.1 Pre-Baked `emitX64ColdMemAndEndianCases` (16 cases, 0 `sdiv`, 7 external targets) -/

@[inline] private def memExtMap (lLoop lStore lNext lAvL lAvS tl ts : UInt32) (s : UInt32) : UInt32 :=
  if s == 100 then lLoop
  else if s == 101 then lStore
  else if s == 102 then lNext
  else if s == 103 then lAvL
  else if s == 104 then lAvS
  else if s == 105 then tl
  else ts

private def coldMemTmpl : ByteArray × Array Trjitt.Tactics.FrameSpec.FixupSlab.Entry × Array UInt32 :=
  let (c, o) := emitX64ColdMemAndEndianCases (emptyCodeBuf, #[]) 100 101 102 103 104 105 106
  (c.bytes, c.fixups, o)

@[noinline] private def emitX64ColdMemAndEndianCasesSlow (st : CodeBuf × Array UInt32)
    (lblLoop lblStoreNext1 lblNext1 lblTrapAvLoad lblTrapAvStore translateLoad translateStore : UInt32) :
    CodeBuf × Array UInt32 :=
  let st := emitX64ColdCase st coldOpcNop (fun b => b) lblNext1
  let st := emitX64ColdCase st coldOpcLddw (fun b =>
    let b := emitMov64rm b r12 rdx 8
    let b := emitLea64Sib b rdx rbx r11 ⟨3, by decide⟩ 0
    let b := emitMov64mr b rdx 0 r12
    emitAlu64ri32 b .add rsi 2) lblLoop
  let st := emitX64ColdCase st coldOpcLe16 (fun b => emitMovzx16_64 b r12 r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcLe32 (fun b => emitMov32rr b r12 r12)    lblStoreNext1
  let st := emitX64ColdCase st coldOpcLe64 (fun b => b)                        lblNext1
  let st := emitX64ColdCase st coldOpcBe16 (fun b =>
    let b := emitRor16imm b r12 8
    emitMovzx16_64 b r12 r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcBe32 (fun b => emitBswap32 b r12)        lblStoreNext1
  let st := emitX64ColdCase st coldOpcBe64 (fun b => emitBswap64 b r12)        lblStoreNext1
  let emitLdx (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitX64ColdCase s tag (fun b =>
      let b := emitMov64rr b rax r13
      let b := emitAlu64rr b .add rax rbp
      let b := emitMov64rr b rdx rax
      let b := emitMov32ri b rcx w.bytes.toUInt32
      let b := emitMov32ri b r14 w.bytes.toUInt32
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePreOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .add x64Cu r9
      let afterPreOff := b.bytes.size
      let preDelta : Int := (afterPreOff : Int) - ((jbePreOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePreOff + 1) (Int8.ofInt preDelta).toUInt8
      let b := emitCallFixup b translateLoad
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePostOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .sub x64Cu r9
      let afterPostOff := b.bytes.size
      let postDelta : Int := (afterPostOff : Int) - ((jbePostOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePostOff + 1) (Int8.ofInt postDelta).toUInt8
      let b := emitTest64rr b rax rax
      let b := emitJccFixup b .e lblTrapAvLoad
      match w with
      | .b1 => emitMovzx8rm b r12 rax 0
      | .b2 => emitMovzx16rm b r12 rax 0
      | .b4 => emitMov32rm b r12 rax 0
      | .b8 => emitMov64rm b r12 rax 0) lblStoreNext1
  let st := emitLdx st coldOpcLdx1 .b1
  let st := emitLdx st coldOpcLdx2 .b2
  let st := emitLdx st coldOpcLdx4 .b4
  let st := emitLdx st coldOpcLdx8 .b8
  let emitSt (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitX64ColdCase s tag (fun b =>
      let b := emitMov64rr b rax r12
      let b := emitAlu64rr b .add rax rbp
      let b := emitMov64rr b rdx rax
      let b := emitMov32ri b rcx w.bytes.toUInt32
      let b := emitMov32ri b r14 w.bytes.toUInt32
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePreOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .add x64Cu r9
      let afterPreOff := b.bytes.size
      let preDelta : Int := (afterPreOff : Int) - ((jbePreOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePreOff + 1) (Int8.ofInt preDelta).toUInt8
      let b := emitCallFixup b translateStore
      let b := emitAlu64ri32 b .cmp r8 1
      let jbePostOff := b.bytes.size
      let b := emitJccRel8 b .be 0
      let b := emitAlu64rr b .sub x64Cu r9
      let afterPostOff := b.bytes.size
      let postDelta : Int := (afterPostOff : Int) - ((jbePostOff + 2 : Nat) : Int)
      let b := b.withBytes fun bytes => bytes.set! (jbePostOff + 1) (Int8.ofInt postDelta).toUInt8
      let b := emitTest64rr b rax rax
      let b := emitJccFixup b .e lblTrapAvStore
      match w with
      | .b1 => emitMov8mr b rax 0 r13
      | .b2 => emitMov16mr b rax 0 r13
      | .b4 => emitMov32mr b rax 0 r13
      | .b8 => emitMov64mr b rax 0 r13) lblNext1
  let st := emitSt st coldOpcSt1 .b1
  let st := emitSt st coldOpcSt2 .b2
  let st := emitSt st coldOpcSt4 .b4
  emitSt st coldOpcSt8 .b8

private def emitX64ColdMemAndEndianCasesFast (st : CodeBuf × Array UInt32)
    (lblLoop lblStoreNext1 lblNext1 lblTrapAvLoad lblTrapAvStore translateLoad translateStore : UInt32) :
    CodeBuf × Array UInt32 :=
  if st.2.size < 0x10000000 then
    applyColdTmpl st.1 st.2
      (memExtMap lblLoop lblStoreNext1 lblNext1 lblTrapAvLoad lblTrapAvStore translateLoad translateStore)
      coldMemTmpl
  else
    emitX64ColdMemAndEndianCasesSlow st lblLoop lblStoreNext1 lblNext1 lblTrapAvLoad lblTrapAvStore translateLoad translateStore

set_option synthInstance.maxSize 400000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
@[csimp] theorem emitX64ColdMemAndEndianCases_eq_fast :
    @emitX64ColdMemAndEndianCases = @emitX64ColdMemAndEndianCasesFast := by
  funext ⟨b₀, o₀⟩ l0 l1 l2 l3 l4 l5 l6
  unfold emitX64ColdMemAndEndianCasesFast
  dsimp only
  by_cases ho : o₀.size < 0x10000000
  · simp only [ho, ↓reduceIte]
    haveI icall5 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) xe xf] :
        ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) (emitCallFixup xe 105) (emitCallFixup xf l5) :=
      shiftedFx_callExt xe xf 105 l5 (by decide) rfl
    haveI icall6 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) xe xf] :
        ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) (emitCallFixup xe 106) (emitCallFixup xf l6) :=
      shiftedFx_callExt xe xf 106 l6 (by decide) rfl
    haveI ijcc3 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) xe xf] :
        ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) (emitJccFixup xe .e 103) (emitJccFixup xf .e l3) :=
      shiftedFx_jccExt xe xf .e 103 l3 (by decide) rfl
    haveI ijcc4 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) xe xf] :
        ShiftedFx b₀ (lblMap o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)) (emitJccFixup xe .e 104) (emitJccFixup xf .e l4) :=
      shiftedFx_jccExt xe xf .e 104 l4 (by decide) rfl
    dsimp only [coldMemTmpl]
    refine ShiftedLbl.to_applyColdTmpl (mapExt := memExtMap l0 l1 l2 l3 l4 l5 l6) ?_
    unfold emitX64ColdMemAndEndianCases
    dsimp only
    iterate 16
      refine shiftedLbl_coldCase ho ?_
        (fun _ _ h => by haveI := h; infer_instance)
        (by decide) rfl
        (by simp only [coldCase_offs_size, List.size_toArray, List.length]; omega)
    exact shiftedLbl_base b₀ o₀ (memExtMap l0 l1 l2 l3 l4 l5 l6)
  · simp only [ho, ↓reduceIte]; rfl

#trjitt_verify_axioms emitX64ColdMemAndEndianCases_eq_fast

/-! ### 4.2 Pre-Baked `emitX64ColdAlu64Cases` (21 cases) & `emitX64ColdAlu32Cases` (16 cases) -/

@[inline] private def aluExtMap (lDone lDivZ lDivOvf : UInt32) (s : UInt32) : UInt32 :=
  if s == 100 then lDone
  else if s == 101 then lDivZ
  else lDivOvf

private def sdiv64Step (st : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool)
    (lDone lDivZ lDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let (bIn, oIn) := st
  let (nextLbl, o1) := allocLbl oIn
  let (doIdivLbl, o2) := allocLbl o1
  let b := emitAlu32ri32 bIn .cmp rax (Int32.ofInt tag.toNat)
  let b := emitJccFixup b .ne nextLbl
  let b := emitTest64rr b r13 r13
  let b := emitJccFixup b .e lDivZ
  let b := emitAlu64ri32 b .cmp r13 (-1)
  let b := emitJccFixup b .ne doIdivLbl
  let b := emitMov64ri b rax 0x8000000000000000
  let b := emitAlu64rr b .cmp r12 rax
  let b := emitJccFixup b .e lDivOvf
  let (b, o2) := b.recordTarget o2 doIdivLbl
  let b := emitMov64rr b rax r12
  let b := emitCqo b
  let b := emitIdiv64 b r13
  let b := emitMov64rr b r12 (if isMod then rdx else rax)
  let b := emitJmpFixup b lDone
  b.recordTarget o2 nextLbl

private def sdiv32Step (st : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool)
    (lDone lDivZ lDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let (bIn, oIn) := st
  let (nextLbl, o1) := allocLbl oIn
  let (doIdivLbl, o2) := allocLbl o1
  let b := emitAlu32ri32 bIn .cmp rax (Int32.ofInt tag.toNat)
  let b := emitJccFixup b .ne nextLbl
  let b := emitTest32rr b r13 r13
  let b := emitJccFixup b .e lDivZ
  let b := emitAlu32ri32 b .cmp r13 (-1)
  let b := emitJccFixup b .ne doIdivLbl
  let b := emitAlu32ri32 b .cmp r12 (Int32.ofUInt32 0x80000000)
  let b := emitJccFixup b .e lDivOvf
  let (b, o2) := b.recordTarget o2 doIdivLbl
  let b := emitMov32rr b rax r12
  let b := emitCdq b
  let b := emitIdiv32 b r13
  let b := emitMov32rr b r12 (if isMod then rdx else rax)
  let b := emitJmpFixup b lDone
  b.recordTarget o2 nextLbl

private theorem sdiv64_offs_size (st : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool)
    (l0 l1 l2 : UInt32) :
    (sdiv64Step st tag isMod l0 l1 l2).2.size = st.2.size + 2 := by
  rcases st with ⟨b, o⟩
  simp [sdiv64Step, allocLbl, CodeBuf.recordTarget_eq]

private theorem sdiv32_offs_size (st : CodeBuf × Array UInt32) (tag : UInt8) (isMod : Bool)
    (l0 l1 l2 : UInt32) :
    (sdiv32Step st tag isMod l0 l1 l2).2.size = st.2.size + 2 := by
  rcases st with ⟨b, o⟩
  simp [sdiv32Step, allocLbl, CodeBuf.recordTarget_eq]

private theorem shiftedLbl_sdiv64 {b₀ : CodeBuf} {o₀ : Array UInt32}
    {lDone lDivZ lDivOvf : UInt32} (ho : o₀.size < 0x10000000)
    {pe pf : CodeBuf × Array UInt32} {tag : UInt8} {isMod : Bool}
    (h : ShiftedLbl b₀ o₀ (aluExtMap lDone lDivZ lDivOvf) pe pf)
    (hsm : pe.2.size + 2 ≤ 90) :
    ShiftedLbl b₀ o₀ (aluExtMap lDone lDivZ lDivOvf)
      (sdiv64Step pe tag isMod 100 101 102)
      (sdiv64Step pf tag isMod lDone lDivZ lDivOvf) := by
  let mp := aluExtMap lDone lDivZ lDivOvf
  rcases pe with ⟨be, oe⟩
  rcases pf with ⟨bf, of_⟩
  rcases h with ⟨hbuf, hoffs, _⟩
  try dsimp only at hbuf hoffs hsm
  have hof_sz : of_.size = o₀.size + oe.size := by rw [hoffs, Array.size_append, Array.size_map]
  have hoe_u0 : oe.size.toUInt32.toNat = oe.size := by
    simp [Nat.toUInt32, Nat.mod_eq_of_lt (show oe.size < 2 ^ 32 by omega)]
  have hoe_u1 : (oe.size + 1).toUInt32.toNat = oe.size + 1 := by
    simp [Nat.toUInt32, Nat.mod_eq_of_lt (show oe.size + 1 < 2 ^ 32 by omega)]
  have hof_u0 : of_.size.toUInt32.toNat = of_.size := by
    simp [Nat.toUInt32, hof_sz, Nat.mod_eq_of_lt (show o₀.size + oe.size < 2 ^ 32 by omega)]
  have hof_u1 : (of_.size + 1).toUInt32.toNat = of_.size + 1 := by
    simp [Nat.toUInt32, hof_sz, Nat.mod_eq_of_lt (show o₀.size + oe.size + 1 < 2 ^ 32 by omega)]
  have hm0 : lblMap o₀ mp oe.size.toUInt32 = of_.size.toUInt32 := by
    have hlt : oe.size.toUInt32 < 100 := by rw [UInt32.lt_iff_toNat_lt, hoe_u0]; change oe.size < 100; omega
    unfold lblMap; rw [ite_eq_left hlt, hof_sz, nat_add_toUInt32]
  have hm1 : lblMap o₀ mp (oe.size + 1).toUInt32 = (of_.size + 1).toUInt32 := by
    have hlt : (oe.size + 1).toUInt32 < 100 := by rw [UInt32.lt_iff_toNat_lt, hoe_u1]; change oe.size + 1 < 100; omega
    unfold lblMap; rw [ite_eq_left hlt, hof_sz, Nat.add_assoc, ← nat_add_toUInt32]
  haveI : ShiftedFx b₀ (lblMap o₀ mp) be bf := hbuf
  haveI ij1 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
      ShiftedFx b₀ (lblMap o₀ mp) (emitJccFixup xe .e 101) (emitJccFixup xf .e lDivZ) :=
    shiftedFx_jccExt xe xf .e 101 lDivZ (by decide) rfl
  haveI ij2 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
      ShiftedFx b₀ (lblMap o₀ mp) (emitJccFixup xe .e 102) (emitJccFixup xf .e lDivOvf) :=
    shiftedFx_jccExt xe xf .e 102 lDivOvf (by decide) rfl
  haveI ijmp0 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
      ShiftedFx b₀ (lblMap o₀ mp) (emitJmpFixup xe 100) (emitJmpFixup xf lDone) :=
    shiftedFx_jmpExt xe xf 100 lDone (by decide) rfl
  haveI hnext : ShiftedFx b₀ (lblMap o₀ mp)
      (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32)
      (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32) := by
    rw [← hm0]; infer_instance
  haveI hdoidiv : ShiftedFx b₀ (lblMap o₀ mp)
      (emitJccFixup (emitAlu64ri32 (emitJccFixup (emitTest64rr (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32) r13 r13) .e 101) .cmp r13 (-1)) .ne (oe.size + 1).toUInt32)
      (emitJccFixup (emitAlu64ri32 (emitJccFixup (emitTest64rr (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32) r13 r13) .e lDivZ) .cmp r13 (-1)) .ne (of_.size + 1).toUInt32) := by
    rw [← hm1]; infer_instance
  unfold sdiv64Step allocLbl
  dsimp only
  rw [CodeBuf.recordTarget_eq, CodeBuf.recordTarget_eq]
  dsimp only
  rw [CodeBuf.recordTarget_eq, CodeBuf.recordTarget_eq]
  simp only [Array.size_push]
  rw [hoe_u1, hof_u1, hoe_u0, hof_u0, array_push2_set, array_push2_set]
  let midE := emitJccFixup (emitAlu64rr (emitMov64ri (emitJccFixup (emitAlu64ri32 (emitJccFixup (emitTest64rr (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32) r13 r13) .e 101) .cmp r13 (-1)) .ne (oe.size + 1).toUInt32) rax 0x8000000000000000) .cmp r12 rax) .e 102
  let midF := emitJccFixup (emitAlu64rr (emitMov64ri (emitJccFixup (emitAlu64ri32 (emitJccFixup (emitTest64rr (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32) r13 r13) .e lDivZ) .cmp r13 (-1)) .ne (of_.size + 1).toUInt32) rax 0x8000000000000000) .cmp r12 rax) .e lDivOvf
  haveI hmid : ShiftedFx b₀ (lblMap o₀ mp) midE midF := inferInstance
  have hend : ShiftedFx b₀ (lblMap o₀ mp)
      (emitJmpFixup (emitMov64rr (emitIdiv64 (emitCqo (emitMov64rr midE rax r12)) r13) r12 (if isMod then rdx else rax)) 100)
      (emitJmpFixup (emitMov64rr (emitIdiv64 (emitCqo (emitMov64rr midF rax r12)) r13) r12 (if isMod then rdx else rax)) lDone) :=
    inferInstance
  refine ⟨hend, ?_, by simp only [Array.size_push]; exact hsm⟩
  dsimp only [midE]
  rw [hend.size_eq, hmid.size_eq, nat_add_toUInt32, nat_add_toUInt32, hoffs]
  dsimp only [midE]
  apply Array.ext'
  simp [Array.toList_push, Array.toList_append, Array.toList_map, List.append_assoc]

private theorem shiftedLbl_sdiv32 {b₀ : CodeBuf} {o₀ : Array UInt32}
    {lDone lDivZ lDivOvf : UInt32} (ho : o₀.size < 0x10000000)
    {pe pf : CodeBuf × Array UInt32} {tag : UInt8} {isMod : Bool}
    (h : ShiftedLbl b₀ o₀ (aluExtMap lDone lDivZ lDivOvf) pe pf)
    (hsm : pe.2.size + 2 ≤ 90) :
    ShiftedLbl b₀ o₀ (aluExtMap lDone lDivZ lDivOvf)
      (sdiv32Step pe tag isMod 100 101 102)
      (sdiv32Step pf tag isMod lDone lDivZ lDivOvf) := by
  let mp := aluExtMap lDone lDivZ lDivOvf
  rcases pe with ⟨be, oe⟩
  rcases pf with ⟨bf, of_⟩
  rcases h with ⟨hbuf, hoffs, _⟩
  try dsimp only at hbuf hoffs hsm
  have hof_sz : of_.size = o₀.size + oe.size := by rw [hoffs, Array.size_append, Array.size_map]
  have hoe_u0 : oe.size.toUInt32.toNat = oe.size := by
    simp [Nat.toUInt32, Nat.mod_eq_of_lt (show oe.size < 2 ^ 32 by omega)]
  have hoe_u1 : (oe.size + 1).toUInt32.toNat = oe.size + 1 := by
    simp [Nat.toUInt32, Nat.mod_eq_of_lt (show oe.size + 1 < 2 ^ 32 by omega)]
  have hof_u0 : of_.size.toUInt32.toNat = of_.size := by
    simp [Nat.toUInt32, hof_sz, Nat.mod_eq_of_lt (show o₀.size + oe.size < 2 ^ 32 by omega)]
  have hof_u1 : (of_.size + 1).toUInt32.toNat = of_.size + 1 := by
    simp [Nat.toUInt32, hof_sz, Nat.mod_eq_of_lt (show o₀.size + oe.size + 1 < 2 ^ 32 by omega)]
  have hm0 : lblMap o₀ mp oe.size.toUInt32 = of_.size.toUInt32 := by
    have hlt : oe.size.toUInt32 < 100 := by rw [UInt32.lt_iff_toNat_lt, hoe_u0]; change oe.size < 100; omega
    unfold lblMap; rw [ite_eq_left hlt, hof_sz, nat_add_toUInt32]
  have hm1 : lblMap o₀ mp (oe.size + 1).toUInt32 = (of_.size + 1).toUInt32 := by
    have hlt : (oe.size + 1).toUInt32 < 100 := by rw [UInt32.lt_iff_toNat_lt, hoe_u1]; change oe.size + 1 < 100; omega
    unfold lblMap; rw [ite_eq_left hlt, hof_sz, Nat.add_assoc, ← nat_add_toUInt32]
  haveI : ShiftedFx b₀ (lblMap o₀ mp) be bf := hbuf
  haveI ij1 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
      ShiftedFx b₀ (lblMap o₀ mp) (emitJccFixup xe .e 101) (emitJccFixup xf .e lDivZ) :=
    shiftedFx_jccExt xe xf .e 101 lDivZ (by decide) rfl
  haveI ij2 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
      ShiftedFx b₀ (lblMap o₀ mp) (emitJccFixup xe .e 102) (emitJccFixup xf .e lDivOvf) :=
    shiftedFx_jccExt xe xf .e 102 lDivOvf (by decide) rfl
  haveI ijmp0 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
      ShiftedFx b₀ (lblMap o₀ mp) (emitJmpFixup xe 100) (emitJmpFixup xf lDone) :=
    shiftedFx_jmpExt xe xf 100 lDone (by decide) rfl
  haveI hnext : ShiftedFx b₀ (lblMap o₀ mp)
      (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32)
      (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32) := by
    rw [← hm0]; infer_instance
  haveI hdoidiv : ShiftedFx b₀ (lblMap o₀ mp)
      (emitJccFixup (emitAlu32ri32 (emitJccFixup (emitTest32rr (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32) r13 r13) .e 101) .cmp r13 (-1)) .ne (oe.size + 1).toUInt32)
      (emitJccFixup (emitAlu32ri32 (emitJccFixup (emitTest32rr (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32) r13 r13) .e lDivZ) .cmp r13 (-1)) .ne (of_.size + 1).toUInt32) := by
    rw [← hm1]; infer_instance
  unfold sdiv32Step allocLbl
  dsimp only
  rw [CodeBuf.recordTarget_eq, CodeBuf.recordTarget_eq]
  dsimp only
  rw [CodeBuf.recordTarget_eq, CodeBuf.recordTarget_eq]
  simp only [Array.size_push]
  rw [hoe_u1, hof_u1, hoe_u0, hof_u0, array_push2_set, array_push2_set]
  let midE := emitJccFixup (emitAlu32ri32 (emitJccFixup (emitAlu32ri32 (emitJccFixup (emitTest32rr (emitJccFixup (emitAlu32ri32 be .cmp rax (Int32.ofInt tag.toNat)) .ne oe.size.toUInt32) r13 r13) .e 101) .cmp r13 (-1)) .ne (oe.size + 1).toUInt32) .cmp r12 (Int32.ofUInt32 0x80000000)) .e 102
  let midF := emitJccFixup (emitAlu32ri32 (emitJccFixup (emitAlu32ri32 (emitJccFixup (emitTest32rr (emitJccFixup (emitAlu32ri32 bf .cmp rax (Int32.ofInt tag.toNat)) .ne of_.size.toUInt32) r13 r13) .e lDivZ) .cmp r13 (-1)) .ne (of_.size + 1).toUInt32) .cmp r12 (Int32.ofUInt32 0x80000000)) .e lDivOvf
  haveI hmid : ShiftedFx b₀ (lblMap o₀ mp) midE midF := inferInstance
  have hend : ShiftedFx b₀ (lblMap o₀ mp)
      (emitJmpFixup (emitMov32rr (emitIdiv32 (emitCdq (emitMov32rr midE rax r12)) r13) r12 (if isMod then rdx else rax)) 100)
      (emitJmpFixup (emitMov32rr (emitIdiv32 (emitCdq (emitMov32rr midF rax r12)) r13) r12 (if isMod then rdx else rax)) lDone) :=
    inferInstance
  refine ⟨hend, ?_, by simp only [Array.size_push]; exact hsm⟩
  dsimp only [midE]
  rw [hend.size_eq, hmid.size_eq, nat_add_toUInt32, nat_add_toUInt32, hoffs]
  dsimp only [midE]
  apply Array.ext'
  simp [Array.toList_push, Array.toList_append, Array.toList_map, List.append_assoc]

private def coldAlu64Tmpl : ByteArray × Array Trjitt.Tactics.FrameSpec.FixupSlab.Entry × Array UInt32 :=
  let (c, o) := emitX64ColdAlu64Cases (emptyCodeBuf, #[]) 100 101 102
  (c.bytes, c.fixups, o)

@[noinline] private def emitX64ColdAlu64CasesSlow (st : CodeBuf × Array UInt32)
    (lblStoreNext1 lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let st := emitX64ColdCase st coldOpcAdd64    (fun b => emitAlu64rr b .add r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcSub64    (fun b => emitAlu64rr b .sub r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcSub64Rev (fun b =>
    let b := emitMov64rr b rdx r13
    let b := emitAlu64rr b .sub rdx r12
    emitMov64rr b r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMul64    (fun b => emitImul64rr b r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcDiv64 (fun b =>
    let b := emitTest64rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r13
    emitMov64rr b r12 rax) lblStoreNext1
  let st := emitX64ColdCase st coldOpcDiv64Zext (fun b =>
    let b := emitTest64rr b r14 r14
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r14
    emitMov64rr b r12 rax) lblStoreNext1
  let st := emitX64ColdCase st coldOpcOr64     (fun b => emitAlu64rr b .or r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcAnd64    (fun b => emitAlu64rr b .and r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcLsh64 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift64cl b .shl r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcRsh64 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift64cl b .shr r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcNeg64    (fun b => emitNeg64 b r12) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMod64 (fun b =>
    let b := emitTest64rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r13
    emitMov64rr b r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMod64Zext (fun b =>
    let b := emitTest64rr b r14 r14
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov64rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv64 b r14
    emitMov64rr b r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcXor64    (fun b => emitAlu64rr b .xor r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcMov64    (fun b => emitMov64rr b r12 r13) lblStoreNext1
  let st := emitX64ColdCase st coldOpcArsh64 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift64cl b .sar r12) lblStoreNext1
  let st := sdiv64Step st coldOpcSdiv64 false lblStoreNext1 lblTrapDivZ lblTrapDivOvf
  let st := sdiv64Step st coldOpcSmod64 true  lblStoreNext1 lblTrapDivZ lblTrapDivOvf
  let st := emitX64ColdCase st coldOpcHor64 (fun b =>
    let b := emitMov64rr b rdx r14
    let b := emitShift64imm b .shl rdx 32
    emitAlu64rr b .or r12 rdx) lblStoreNext1
  let st := emitX64ColdCase st coldOpcUhmul64 (fun b =>
    let b := emitMov64rr b rax r12
    let b := emitMov64rr b rcx r13
    let b := emitTest32ri32 b r10 0x80
    let b := emitCmovcc64rr b .e rcx r14
    let b := emitMul64 b rcx
    emitMov64rr b r12 rdx) lblStoreNext1
  emitX64ColdCase st coldOpcShmul64 (fun b =>
    let b := emitMov64rr b rax r12
    let b := emitImul64Wide b r13
    emitMov64rr b r12 rdx) lblStoreNext1

private def emitX64ColdAlu64CasesFast (st : CodeBuf × Array UInt32)
    (lblStoreNext1 lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  if st.2.size < 0x10000000 then
    applyColdTmpl st.1 st.2 (aluExtMap lblStoreNext1 lblTrapDivZ lblTrapDivOvf) coldAlu64Tmpl
  else
    emitX64ColdAlu64CasesSlow st lblStoreNext1 lblTrapDivZ lblTrapDivOvf

set_option synthInstance.maxSize 400000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
@[csimp] theorem emitX64ColdAlu64Cases_eq_fast :
    @emitX64ColdAlu64Cases = @emitX64ColdAlu64CasesFast := by
  funext ⟨b₀, o₀⟩ l0 l1 l2
  unfold emitX64ColdAlu64CasesFast
  dsimp only
  by_cases ho : o₀.size < 0x10000000
  · simp only [ho, ↓reduceIte]
    let mp := aluExtMap l0 l1 l2
    haveI ij1 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
        ShiftedFx b₀ (lblMap o₀ mp) (emitJccFixup xe .e 101) (emitJccFixup xf .e l1) :=
      shiftedFx_jccExt xe xf .e 101 l1 (by decide) rfl
    dsimp only [coldAlu64Tmpl]
    refine ShiftedLbl.to_applyColdTmpl (mapExt := mp) ?_
    change ShiftedLbl b₀ o₀ mp
      (emitX64ColdAlu64CasesSlow (emptyCodeBuf, #[]) 100 101 102)
      (emitX64ColdAlu64CasesSlow (b₀, o₀) l0 l1 l2)
    unfold emitX64ColdAlu64CasesSlow
    iterate 3
      refine shiftedLbl_coldCase ho ?_
        (fun _ _ h => by haveI := h; infer_instance)
        (by decide) rfl
        (by simp only [coldCase_offs_size, sdiv64_offs_size, List.size_toArray, List.length]; omega)
    iterate 2
      refine shiftedLbl_sdiv64 ho ?_
        (by simp only [coldCase_offs_size, sdiv64_offs_size, List.size_toArray, List.length]; omega)
    iterate 16
      refine shiftedLbl_coldCase ho ?_
        (fun _ _ h => by haveI := h; infer_instance)
        (by decide) rfl
        (by simp only [coldCase_offs_size, List.size_toArray, List.length]; omega)
    exact shiftedLbl_base b₀ o₀ mp
  · simp only [ho, ↓reduceIte]; rfl

#trjitt_verify_axioms emitX64ColdAlu64Cases_eq_fast

private def coldAlu32Tmpl : ByteArray × Array Trjitt.Tactics.FrameSpec.FixupSlab.Entry × Array UInt32 :=
  let (c, o) := emitX64ColdAlu32Cases (emptyCodeBuf, #[]) 100 101 102
  (c.bytes, c.fixups, o)

@[noinline] private def emitX64ColdAlu32CasesSlow (st : CodeBuf × Array UInt32)
    (lblAlu32Fin lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let st := emitX64ColdCase st coldOpcAdd32    (fun b => emitAlu32rr b .add r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcSub32    (fun b => emitAlu32rr b .sub r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcSub32Rev (fun b =>
    let b := emitMov32rr b rdx r13
    let b := emitAlu32rr b .sub rdx r12
    emitMov32rr b r12 rdx) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcMul32    (fun b => emitImul32rr b r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcDiv32 (fun b =>
    let b := emitTest32rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov32rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv32 b r13
    emitMov32rr b r12 rax) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcOr32     (fun b => emitAlu32rr b .or r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcAnd32    (fun b => emitAlu32rr b .and r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcLsh32 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift32cl b .shl r12) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcRsh32 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift32cl b .shr r12) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcNeg32    (fun b => emitNeg32 b r12) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcMod32 (fun b =>
    let b := emitTest32rr b r13 r13
    let b := emitJccFixup b .e lblTrapDivZ
    let b := emitMov32rr b rax r12
    let b := emitAlu32rr b .xor rdx rdx
    let b := emitDiv32 b r13
    emitMov32rr b r12 rdx) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcXor32    (fun b => emitAlu32rr b .xor r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcMov32    (fun b => emitMov32rr b r12 r13) lblAlu32Fin
  let st := emitX64ColdCase st coldOpcArsh32 (fun b =>
    let b := emitMov32rr b rcx r13
    emitShift32cl b .sar r12) lblAlu32Fin
  let st := sdiv32Step st coldOpcSdiv32 false lblAlu32Fin lblTrapDivZ lblTrapDivOvf
  sdiv32Step st coldOpcSmod32 true lblAlu32Fin lblTrapDivZ lblTrapDivOvf

private def emitX64ColdAlu32CasesFast (st : CodeBuf × Array UInt32)
    (lblAlu32Fin lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  if st.2.size < 0x10000000 then
    applyColdTmpl st.1 st.2 (aluExtMap lblAlu32Fin lblTrapDivZ lblTrapDivOvf) coldAlu32Tmpl
  else
    emitX64ColdAlu32CasesSlow st lblAlu32Fin lblTrapDivZ lblTrapDivOvf

set_option synthInstance.maxSize 400000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
@[csimp] theorem emitX64ColdAlu32Cases_eq_fast :
    @emitX64ColdAlu32Cases = @emitX64ColdAlu32CasesFast := by
  funext ⟨b₀, o₀⟩ l0 l1 l2
  unfold emitX64ColdAlu32CasesFast
  dsimp only
  by_cases ho : o₀.size < 0x10000000
  · simp only [ho, ↓reduceIte]
    let mp := aluExtMap l0 l1 l2
    haveI ij1 (xe xf : CodeBuf) [ShiftedFx b₀ (lblMap o₀ mp) xe xf] :
        ShiftedFx b₀ (lblMap o₀ mp) (emitJccFixup xe .e 101) (emitJccFixup xf .e l1) :=
      shiftedFx_jccExt xe xf .e 101 l1 (by decide) rfl
    dsimp only [coldAlu32Tmpl]
    refine ShiftedLbl.to_applyColdTmpl (mapExt := mp) ?_
    change ShiftedLbl b₀ o₀ mp
      (emitX64ColdAlu32CasesSlow (emptyCodeBuf, #[]) 100 101 102)
      (emitX64ColdAlu32CasesSlow (b₀, o₀) l0 l1 l2)
    unfold emitX64ColdAlu32CasesSlow
    iterate 2
      refine shiftedLbl_sdiv32 ho ?_
        (by simp only [coldCase_offs_size, sdiv32_offs_size, List.size_toArray, List.length]; omega)
    iterate 14
      refine shiftedLbl_coldCase ho ?_
        (fun _ _ h => by haveI := h; infer_instance)
        (by decide) rfl
        (by simp only [coldCase_offs_size, List.size_toArray, List.length]; omega)
    exact shiftedLbl_base b₀ o₀ mp
  · simp only [ho, ↓reduceIte]; rfl

#trjitt_verify_axioms emitX64ColdAlu32Cases_eq_fast

end ColdCasesTemplate


def emitX64ColdMidCases (bias : Nat) (st : CodeBuf × Array UInt32) (mc : X64ColdMidConfig)
    (lblMidTaken lblMidNotTaken lblMidDoCall lblHotDispatchPc lblMidExitTop
     lblTrapEmpty lblTrapCallDepth lblTrapInvalidCall : UInt32) : CodeBuf × Array UInt32 :=
  let maxD : Int32 := Int32.ofInt (if mc.cfg.maxCallDepth > 0 then mc.cfg.maxCallDepth - 1 else 0)
  -- `coldOpcEmpty` (`0x16`): `.empty` (LDDW 2nd slot) / unsupported
  let st := emitX64ColdCase st coldOpcEmpty (fun b => b) lblTrapEmpty
  -- `coldOpcJa` (`0x17`): `curPc += 1 + sext16(off)`
  let st := emitX64ColdCase st coldOpcJa (fun b => b) lblMidTaken
  -- `coldOpcJcc64` (`0x18`)
  let (b, o) := st
  let (nextJcc64, o) := allocLbl o
  let b := emitAlu32ri32 b .cmp rax (Int32.ofInt coldOpcJcc64.toNat)
  let b := emitJccFixup b .ne nextJcc64
  let (b, o) := emitX64ColdJccDispatch (b, o) false lblMidTaken lblMidNotTaken
  let (b, o) := b.recordTarget o nextJcc64
  -- `coldOpcJcc32` (`0x19`)
  let (nextJcc32, o) := allocLbl o
  let b := emitAlu32ri32 b .cmp rax (Int32.ofInt coldOpcJcc32.toNat)
  let b := emitJccFixup b .ne nextJcc32
  let (b, o) := emitX64ColdJccDispatch (b, o) true lblMidTaken lblMidNotTaken
  let (b, o) := b.recordTarget o nextJcc32
  let st := (b, o)
  -- `coldOpcCallImm` (`0x1A`): `r14 = tgtPc` (invalid/empty `callImm` already lowered to `coldOpcEmpty`!)
  let st := emitX64ColdCase st coldOpcCallImm (fun b =>
    let b := emitImm64Compact b rdx mc.numSlots.toUInt64
    let b := emitAlu64rr b .cmp r14 rdx
    let b := emitJccFixup b .ae lblTrapEmpty
    let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
    let b := emitAlu64ri32 b .cmp rax maxD
    let b := emitJccFixup b .ae lblTrapCallDepth
    let b := emitLea64Disp b rax rsi 1
    let b := emitMov64mr b rsp (frameOffWin0Spill + 8) rax
    let b := emitMov64mr b rsp (frameOffWin1Spill + 8) r14
    let b := emitX64ReloadGuestRegs bias b
    emitAlu64ri32 b .add rsp 8) lblMidDoCall
  -- `coldOpcCallSys` (`0x1B`): `r14 = syscallHash`, `rsi = callPc`
  let st :=
    if mc.hasSyscalls then
      emitX64ColdCase st coldOpcCallSys (fun b =>
        let b := emitLea64Disp b rax rsi 1
        let b := emitMov64mr b rsp (frameOffWin0Spill + 8) rax
        let b := emitMov32rr b rax r14
        let b := emitMov32rr b rcx rsi
        let b := emitX64ReloadGuestRegs bias b
        let b := emitAlu64ri32 b .add rsp 8
        let b := emitCallFixup b mc.syscallTrampTgt
        emitMov64rm b rdx rsp frameOffWin0Spill) lblHotDispatchPc
    else st
  -- `coldOpcCallReg` (`0x1C`): check `callDepth` FIRST, then `vaddr >= textVaddr`, truncating `/ 8`!
  let st := emitX64ColdCase st coldOpcCallReg (fun b =>
    let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
    let b := emitAlu64ri32 b .cmp rax maxD
    let b := emitJccFixup b .ae lblTrapCallDepth
    let b := emitMov64rr b rax r12
    let b := emitImm64Compact b rdx mc.cfg.textVaddr
    let b := emitAlu64rr b .sub rax rdx
    let b := emitJccFixup b .b lblTrapInvalidCall
    let b := emitShift64imm b .shr rax 3
    let b := emitImm64Compact b rdx mc.numSlots.toUInt64
    let b := emitAlu64rr b .cmp rax rdx
    let b := emitJccFixup b .ae lblTrapInvalidCall
    let b := emitLea64Disp b rdx rsi 1
    let b := emitMov64mr b rsp (frameOffWin0Spill + 8) rdx
    let b := emitMov64mr b rsp (frameOffWin1Spill + 8) rax
    let b := emitX64ReloadGuestRegs bias b
    emitAlu64ri32 b .add rsp 8) lblMidDoCall
  -- `coldOpcExit` (`0x1D`): if `call_depth == 0`, top-level `.ok`; else reload regs, pop mode, `RET`!
  let (b, o) := st
  let (nextExit, o) := allocLbl o
  let b := emitAlu32ri32 b .cmp rax (Int32.ofInt coldOpcExit.toNat)
  let b := emitJccFixup b .ne nextExit
  let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e lblMidExitTop
  let b := emitX64ReloadGuestRegs bias b
  let b := emitAlu64ri32 b .add rsp 8
  let b := emitAlu64ri32 b .add rsp (calleeHeaderBytes + 16)
  let b := emitPop64 b rbp
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b r11
  let b := emitRet b
  b.recordTarget o nextExit

/-- Emit the shared Zen 5 `ColdOp64` bytecode stepper (`coldStepCore`):
    - Entry: `rax = poolByteOff`, `rdx = startPc`, `rcx = cuRefundBase`, `[rsp+0] = 0` (`OOC`),
      `1` (`MIDBLOCK`), or `retIp > 1` (`DEOPT`); `[rsp+16] = ctx`, `[rsp+40] = guest_r10`,
      guest `r0..r9` live.
    - All internal branches use symbolic `CodeBuf` target IDs allocated in `targetOffs`. -/
def emitX64ColdStepperCore (buf0 : CodeBuf) (targetOffs0 : Array UInt32)
    (coldPoolTgt translateLoad translateStore epilogueCommon : UInt32)
    (midCfg? : Option X64ColdMidConfig := none) (dictBytes : Nat := 0) (bias : Nat := 0) :
    CodeBuf × Array UInt32 :=
  let (lblLoop, o)            := allocLbl targetOffs0
  let (lblSubCuDecode, o)     := allocLbl o
  let (lblDeoptCheck, o)      := allocLbl o
  let (lblDecode, o)          := allocLbl o
  let (lblRhsImm, o)          := allocLbl o
  let (lblDispatch, o)        := allocLbl o
  let (lblAlu32Fin, o)        := allocLbl o
  let (lblStoreNext1, o)      := allocLbl o
  let (lblNext1, o)           := allocLbl o
  let (lblDeoptDone, o)       := allocLbl o
  let (lblHaltOoc, o)         := allocLbl o
  let (lblTrapDivZ, o)        := allocLbl o
  let (lblTrapDivOvf, o)      := allocLbl o
  let (lblTrapDivCmn, o)      := allocLbl o
  let (lblTrapAvLoad, o)      := allocLbl o
  let (lblTrapAvStore, o)     := allocLbl o
  let (lblTrapAv, o)          := allocLbl o
  let (lblMidJumpPc, o)       := allocLbl o
  let (lblMidTaken, o)        := allocLbl o
  let (lblMidNotTaken, o)     := allocLbl o
  let (lblMidDoCall, o)       := allocLbl o
  let (lblHotDispatchPc, o)   := allocLbl o
  let (lblMidExitTop, o)      := allocLbl o
  let (lblTrapEmpty, o)       := allocLbl o
  let (lblTrapCallDepth, o)   := allocLbl o
  let (lblTrapInvalidCall, o) := allocLbl o
  -- 1. Spill guest `r0..r9` + `guest_r10` into `ctx->regs[0..10]` without losing `rax/rdx/rcx`!
  let buf := emitPush64 buf0 rax                                -- `[rsp+24] = ctx`, `[rsp+48] = guest_r10`
  let buf := emitMov64rm buf rax rsp (frameOffCtx + 16)
  let buf := emitMov64mr buf rax 0  rbx
  let buf := emitMov64mr buf rax 8  rdi
  let buf := emitMov64mr buf rax 16 rsi
  let buf := emitMov64mr buf rax 24 r8
  let buf := emitMov64mr buf rax 32 r9
  let buf := emitMov64mr buf rax 40 r10
  let buf := emitMov64mr buf rax 48 r11
  let buf := emitMov64mr buf rax 56 r12
  let buf := emitMov64mr buf rax 64 r13
  let buf := emitMov64mr buf rax 72 r14
  let buf := emitMov64rm buf r8 rsp (frameOffGuestR10 + 16)
  let buf := emitMov64mr buf rax 80 r8
  -- 2. Initialize stepper state in callee/translate-preserved registers (`rbx, rdi, rsi, r8, r9`):
  --    `rbx = ctx`, `rdi = &coldRawPool + poolByteOff`, `rsi = curPc`, `r8 = mode (0/1/retIp)`, `r9 = refundRem`
  let buf := emitMov64rr buf rbx rax
  let buf := emitPop64 buf rdi                                  -- `rdi := poolByteOff`; `[rsp+0] = mode`, `[rsp+16] = ctx`
  let buf := emitLeaRipFixup buf rax coldPoolTgt
  let buf := emitAlu64rr buf .add rdi rax
  let buf := emitMov64rr buf rsi rdx
  let buf := emitMov64rr buf r9 rcx
  let buf := emitMov64rm buf r8 rsp 0
  -- OOC/deopt descriptors are relative to the index stream after the dictionary.
  -- MID enters with a direct word address and looks up the next PC on every step.
  let (lblWord, o) := allocLbl o
  let (lblIndex, o) := allocLbl o
  let (lblNext, o) := allocLbl o
  let buf := emitMov64rr buf rdx rdi
  let buf := emitAlu64ri32 buf .cmp r8 1
  let buf := emitJccFixup buf .e lblWord
  let buf := emitMov32ri buf rax dictBytes.toUInt32
  let buf := emitAlu64rr buf .add rdi rax
  let (buf, o) := buf.recordTarget o lblLoop
  let buf := emitMovzx16rm buf rax rdi 0
  let buf := emitAlu64ri32 buf .add rdi 2
  let buf := emitAlu32ri32 buf .cmp rax 65535
  let buf := emitJccFixup buf .ne lblIndex
  let buf := emitMov32rm buf rax rdi 0
  let buf := emitAlu64ri32 buf .add rdi 4
  let (buf, o) := buf.recordTarget o lblIndex
  let buf := emitLeaRipFixup buf rdx coldPoolTgt
  let buf := emitLea64Sib buf rdx rdx rax ⟨3, by decide⟩ 0
  let (buf, o) := buf.recordTarget o lblWord
  let buf := emitMovzx8rm buf r10 rdx 0
  let buf := emitAlu64ri32 buf .cmp r8 1
  let buf := emitJccFixup buf .a lblDeoptCheck                  -- `r8 > 1 => DEOPT`
  -- `OOC` (`r8 == 0`) or `MIDBLOCK` (`r8 == 1`): check `r15 ≤ 0` FIRST!
  let buf := emitTest64rr buf x64Cu x64Cu
  let buf := emitJccFixup buf .le lblHaltOoc
  let buf := emitTest32rr buf r10 r10
  let buf := emitJccFixup buf .ne lblSubCuDecode
  -- `rawOpc == 0` (`END`) with `r15 > 0`:
  let buf :=
    match midCfg? with
    | none => emitJmpFixup buf lblHaltOoc
    | some _ =>
      let b1 := emitTest64rr buf r8 r8
      let b2 := emitJccFixup b1 .e lblHaltOoc
      emitJmpFixup b2 lblMidJumpPc
  let (buf, o) := buf.recordTarget o lblSubCuDecode
  let buf := emitAlu64ri32 buf .sub x64Cu 1
  let buf := emitJmpFixup buf lblDecode
  -- DEOPT mode (`r8 > 1`): stop on `END (0)`, else decrement `refundRem` (`r9`)
  let (buf, o) := buf.recordTarget o lblDeoptCheck
  let buf := emitTest32rr buf r10 r10
  let buf := emitJccFixup buf .e lblDeoptDone
  let buf := emitAlu64ri32 buf .sub r9 1
  -- 4. Decode the dictionary word at `[rdx]`
  --    `r11 = dst`, `rcx = src`, `rbp = sext16(off)`, `r14 = immU32`, `r12 = regs[dst]`, `r13 = rhs`
  let (buf, o) := buf.recordTarget o lblDecode
  let buf := emitMovzx8rm buf r11 rdx 1
  let buf := emitMov32rr buf rcx r11
  let buf := emitAlu32ri32 buf .and r11 0x0F                    -- `r11 = dst`
  let buf := emitShift32imm buf .shr rcx 4                      -- `rcx = src`
  let buf := emitMovzx16rm buf rax rdx 2
  let buf := emitMovsx16_64 buf rbp rax                         -- `rbp = sext16(off)`
  let buf := emitMov32rm buf r14 rdx 4                          -- `r14 = immU32` (zero-extended)
  let buf := emitMov64rmSib buf r12 rbx r11 ⟨3, by decide⟩ 0
  let buf := emitTest32ri32 buf r10 0x80                        -- `isReg` (bit 7)
  let buf := emitJccFixup buf .e lblRhsImm
  let buf := emitMov64rmSib buf r13 rbx rcx ⟨3, by decide⟩ 0
  let buf := emitJmpFixup buf lblDispatch
  let (buf, o) := buf.recordTarget o lblRhsImm
  let buf := emitMovsxd buf r13 r14                             -- `r13 = sext32(imm)`
  -- 5. Dispatch on canonical 6-bit tag `eax = r10 & 0x3F`
  let (buf, o) := buf.recordTarget o lblDispatch
  let buf := emitMov32rr buf rax r10
  let buf := emitAlu32ri32 buf .and rax 0x3F
  let st := emitX64ColdAlu64Cases (buf, o) lblStoreNext1 lblTrapDivZ lblTrapDivOvf
  let st := emitX64ColdAlu32Cases st lblAlu32Fin lblTrapDivZ lblTrapDivOvf
  let st := emitX64ColdMemAndEndianCases st lblNext lblStoreNext1 lblNext1
    lblTrapAvLoad lblTrapAvStore translateLoad translateStore
  let (buf, o) :=
    match midCfg? with
    | none => st
    | some mc =>
      emitX64ColdMidCases bias st mc lblMidTaken lblMidNotTaken lblMidDoCall lblHotDispatchPc
        lblMidExitTop lblTrapEmpty lblTrapCallDepth lblTrapInvalidCall
  let buf := emitJmpFixup buf lblHaltOoc
  -- 6. Shared ALU32 optional `MOVSXD`, store-back `ctx->regs[dst]`, and `curPc += 1`
  let (buf, o) := buf.recordTarget o lblAlu32Fin
  let buf := emitTest32ri32 buf r10 0x40                        -- `coldFlagSext` (bit 6)
  let buf := emitJccFixup buf .e lblStoreNext1
  let buf := emitMovsxd buf r12 r12
  let (buf, o) := buf.recordTarget o lblStoreNext1
  let buf := emitLea64Sib buf rdx rbx r11 ⟨3, by decide⟩ 0
  let buf := emitMov64mr buf rdx 0 r12
  let (buf, o) := buf.recordTarget o lblNext1
  let buf := emitAlu64ri32 buf .add rsi 1
  let (buf, o) := buf.recordTarget o lblNext
  let buf := if midCfg?.isSome then
      emitJccFixup (emitAlu64ri32 buf .cmp r8 1) .e lblMidJumpPc
    else buf
  let buf := emitJmpFixup buf lblLoop
  -- 7. Clean DEOPT return (`lblDeoptDone`): reload `r0..r9`, sync `guest_r10`, refresh `rbp`, `RET`!
  let (buf, o) := buf.recordTarget o lblDeoptDone
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitRet buf
  -- 8. OOC halt (`lblHaltOoc`): `rcx = curPc`, `eax = outOfCompute (1)`, reload regs, drop `[rsp+0]`, `JMP epilogueCommon`
  let (buf, o) := buf.recordTarget o lblHaltOoc
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.outOfCompute.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  -- 9. Division trap (`lblTrapDivZ` / `lblTrapDivOvf`)
  let (buf, o) := buf.recordTarget o lblTrapDivZ
  let buf := emitMov32ri buf rax faultKindDivZero.toUInt32
  let buf := emitJmpFixup buf lblTrapDivCmn
  let (buf, o) := buf.recordTarget o lblTrapDivOvf
  let buf := emitMov32ri buf rax faultKindDivOverflow.toUInt32
  let (buf, o) := buf.recordTarget o lblTrapDivCmn
  let buf := emitMov32mr buf rbx ctxOffFaultKind rax
  let buf := emitMov32mi buf rbx ctxOffFaultLen 0
  let buf := emitAlu64ri32 buf .cmp r8 1
  let (lblDivNoRef, o) := allocLbl o
  let buf := emitJccFixup buf .be lblDivNoRef
  let buf := emitAlu64rr buf .add x64Cu r9
  let (buf, o) := buf.recordTarget o lblDivNoRef
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.divByZeroOrOverflow.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  -- 10. AccessViolation trap (`lblTrapAvLoad` / `lblTrapAvStore` -> `lblTrapAv`):
  --     `rdx = fault_vaddr`, `r14d = fault_len`, `eax = fault_kind`
  let (buf, o) := buf.recordTarget o lblTrapAvLoad
  let buf := emitMov32ri buf rax faultKindLoadAv.toUInt32
  let buf := emitJmpFixup buf lblTrapAv
  let (buf, o) := buf.recordTarget o lblTrapAvStore
  let buf := emitMov32ri buf rax faultKindStoreAv.toUInt32
  let (buf, o) := buf.recordTarget o lblTrapAv
  let buf := emitMov64mr buf rbx ctxOffFaultVaddr rdx
  let buf := emitMov32mr buf rbx ctxOffFaultLen r14
  let buf := emitMov32mr buf rbx ctxOffFaultKind rax
  let buf := emitAlu64ri32 buf .cmp r8 1
  let (lblAvNoRef, o) := allocLbl o
  let buf := emitJccFixup buf .be lblAvNoRef
  let buf := emitAlu64rr buf .add x64Cu r9
  let (buf, o) := buf.recordTarget o lblAvNoRef
  let buf := emitMov64rr buf rcx rsi
  let buf := emitMov32ri buf rax ExitCode.accessViolation.toUInt32
  let buf := emitX64ReloadGuestRegs bias buf
  let buf := emitAlu64ri32 buf .add rsp 8
  let buf := emitJmpFixup buf epilogueCommon
  -- 11. Shared MIDBLOCK continuation, call, exit, and trap tails (emitted ONLY when `hasCallReg = true`!)
  match midCfg? with
  | none => (buf, o)
  | some mc =>
    -- `lblMidTaken`: `rsi := curPc + 1 + sext16(off)`
    let (buf, o) := buf.recordTarget o lblMidTaken
    let buf := emitAlu64ri32 buf .add rsi 1
    let buf := emitAlu64rr buf .add rsi rbp
    let buf := emitJmpFixup buf lblMidJumpPc
    -- `lblMidNotTaken`: `rsi := curPc + 1`
    let (buf, o) := buf.recordTarget o lblMidNotTaken
    let buf := emitAlu64ri32 buf .add rsi 1
    -- `lblMidJumpPc` (regs spilled in `ctx`, `[rsp+0] = 1`, `rsi = targetPc`):
    let (buf, o) := buf.recordTarget o lblMidJumpPc
    let (lblMidJumpInB, o) := allocLbl o
    let (lblMidJumpHot, o) := allocLbl o
    let buf := emitImm64Compact buf rax mc.numSlots.toUInt64
    let buf := emitAlu64rr buf .cmp rsi rax
    let buf := emitJccFixup buf .b lblMidJumpInB
    let buf := emitTest64rr buf x64Cu x64Cu
    let buf := emitJccFixup buf .le lblHaltOoc
    let buf := emitX64ReloadGuestRegs bias buf
    let buf := emitAlu64ri32 buf .add rsp 8
    let buf := emitJmpFixup buf mc.overrunStubTgt
    let (buf, o) := buf.recordTarget o lblMidJumpInB
    let buf := lookupCallPc buf rsi mc.pcTableTgt
    let buf := emitTest32rr buf rax rax
    let buf := emitJccFixup buf .s lblMidJumpHot
    -- Positive `.pc_table` entry (`0x40000000 | wordOff`): stay in `coldStepCore` with zero reg reload!
    let buf := emitAlu32ri32 buf .and rax 0x3FFFFFFF
    let buf := emitShift64imm buf .shl rax 3
    let buf := emitLeaRipFixup buf rdx coldPoolTgt
    let buf := emitAlu64rr buf .add rdx rax
    let buf := emitJmpFixup buf lblWord
    -- Negative `.pc_table` entry (`.directLeader` hot `MachBlock`): reload regs, drop mode, `JMP rax`!
    let (buf, o) := buf.recordTarget o lblMidJumpHot
    let buf := emitMovsxd buf rax rax
    let buf := emitAlu64rr buf .add rax rcx
    let buf := emitX64ReloadGuestRegs bias buf
    let buf := emitAlu64ri32 buf .add rsp 8
    let buf := emitJmpReg buf rax
    -- `lblMidDoCall` (guest regs live, `rsp ≡ 0 mod 16`, `[rsp+16] = retPc`, `[rsp+24] = tgtPc`):
    let (buf, o) := buf.recordTarget o lblMidDoCall
    let buf := emitMov64rm buf rdx rsp frameOffWin1Spill
    let buf := emitMov64rm buf rax rsp frameOffCallDepth
    let buf := emitX64RsbCallPcTableSeq mc.ver mc.cfg buf mc.pcTableTgt mc.coldMidTgt
    let buf := emitMov64rm buf rdx rsp frameOffWin0Spill
    -- `lblHotDispatchPc` (guest regs live, `rsp ≡ 0 mod 16`, `rdx = targetPc`):
    let (buf, o) := buf.recordTarget o lblHotDispatchPc
    let (lblHotDispInB, o) := allocLbl o
    let (lblHotDispOoc, o) := allocLbl o
    let (lblHotDispHot, o) := allocLbl o
    let buf := emitImm64Compact buf rax mc.numSlots.toUInt64
    let buf := emitAlu64rr buf .cmp rdx rax
    let buf := emitJccFixup buf .b lblHotDispInB
    let buf := emitTest64rr buf x64Cu x64Cu
    let buf := emitJccFixup buf .le lblHotDispOoc
    let buf := emitJmpFixup buf mc.overrunStubTgt
    let (buf, o) := buf.recordTarget o lblHotDispOoc
    let buf := emitMov64rr buf rcx rdx
    let buf := emitMov32ri buf rax ExitCode.outOfCompute.toUInt32
    let buf := emitJmpFixup buf epilogueCommon
    let (buf, o) := buf.recordTarget o lblHotDispInB
    let buf := lookupCallPc buf rdx mc.pcTableTgt
    let buf := emitTest32rr buf rax rax
    let buf := emitJccFixup buf .s lblHotDispHot
    -- Cold mid-block / `.empty`: re-enter `coldStepCore` in `MIDBLOCK` mode (`[rsp+0] = 1`)!
    let buf := emitAlu32ri32 buf .and rax 0x3FFFFFFF
    let buf := emitShift64imm buf .shl rax 3
    let buf := emitMov32ri buf rcx 1
    let buf := emitPush64 buf rcx
    let buf := emitAlu32rr buf .xor rcx rcx
    let buf := emitJmpFixup buf mc.coldStepCoreTgt
    let (buf, o) := buf.recordTarget o lblHotDispHot
    let buf := emitMovsxd buf rax rax
    let buf := emitAlu64rr buf .add rax rcx
    let buf := emitJmpReg buf rax
    -- `lblMidExitTop`: depth-0 clean `.ok` exit from mid-block
    let (buf, o) := buf.recordTarget o lblMidExitTop
    let buf := emitMov64rr buf rcx rsi
    let buf := emitAlu32rr buf .xor rax rax
    let buf := emitX64ReloadGuestRegs bias buf
    let buf := emitAlu64ri32 buf .add rsp 8
    let buf := emitJmpFixup buf epilogueCommon
    -- `lblTrapEmpty`: `.empty` (LDDW 2nd slot) / unsupported (`invalidCallTarget`, `FAULT_UNSUPPORTED_INSN`)
    let (buf, o) := buf.recordTarget o lblTrapEmpty
    let buf := emitMov32mi buf rbx ctxOffFaultKind faultKindUnsupported.toUInt32
    let buf := emitMov32mi buf rbx ctxOffFaultLen 0
    let buf := emitMov64rr buf rcx rsi
    let buf := emitMov32ri buf rax ExitCode.invalidCallTarget.toUInt32
    let buf := emitX64ReloadGuestRegs bias buf
    let buf := emitAlu64ri32 buf .add rsp 8
    let buf := emitJmpFixup buf epilogueCommon
    -- `lblTrapCallDepth`: `callDepthExceeded` (`fault_kind = 0`)
    let (buf, o) := buf.recordTarget o lblTrapCallDepth
    let buf := emitMov32mi buf rbx ctxOffFaultKind 0
    let buf := emitMov32mi buf rbx ctxOffFaultLen 0
    let buf := emitMov64rr buf rcx rsi
    let buf := emitMov32ri buf rax ExitCode.callDepthExceeded.toUInt32
    let buf := emitX64ReloadGuestRegs bias buf
    let buf := emitAlu64ri32 buf .add rsp 8
    let buf := emitJmpFixup buf epilogueCommon
    -- `lblTrapInvalidCall`: `vaddr < textVaddr` or `tgt ≥ numSlots` (`invalidCallTarget`, `fault_kind = 0`)
    let (buf, o) := buf.recordTarget o lblTrapInvalidCall
    let buf := emitMov32mi buf rbx ctxOffFaultKind 0
    let buf := emitMov32mi buf rbx ctxOffFaultLen 0
    let buf := emitMov64rr buf rcx rsi
    let buf := emitMov32ri buf rax ExitCode.invalidCallTarget.toUInt32
    let buf := emitX64ReloadGuestRegs bias buf
    let buf := emitAlu64ri32 buf .add rsp 8
    let buf := emitJmpFixup buf epilogueCommon
    (buf, o)

/-! ## 3. Pre-Baked Window Resolver Template (`0` per-compile instruction encoding!) -/

section ResolverTemplate

private def resolveWinExtFalseBytes : ByteArray :=
  (emitX64ResolveWindowExtHelper false emptyCodeBuf).bytes

private def resolveWinExtTrueBytes : ByteArray :=
  (emitX64ResolveWindowExtHelper true emptyCodeBuf).bytes

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 400000 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
private theorem resolveWinExt_shifted (writable : Bool) (b : CodeBuf) :
    emitX64ResolveWindowExtHelper writable b =
      b.emitByteArray (if writable then resolveWinExtTrueBytes else resolveWinExtFalseBytes) := by
  cases writable
  · have hS : ShiftedFx b id (emitX64ResolveWindowExtHelper false emptyCodeBuf)
        (emitX64ResolveWindowExtHelper false b) := by
      unfold emitX64ResolveWindowExtHelper
      simp only [Bool.false_eq_true, ↓reduceIte]
      infer_instance
    have hfx : NoFixups (emitX64ResolveWindowExtHelper false emptyCodeBuf) := by
      unfold emitX64ResolveWindowExtHelper
      simp only [Bool.false_eq_true, ↓reduceIte]
      infer_instance
    exact hS.to_emitByteArray hfx.eq
  · have hS : ShiftedFx b id (emitX64ResolveWindowExtHelper true emptyCodeBuf)
        (emitX64ResolveWindowExtHelper true b) := by
      unfold emitX64ResolveWindowExtHelper
      simp only [eq_self, ↓reduceIte]
      infer_instance
    have hfx : NoFixups (emitX64ResolveWindowExtHelper true emptyCodeBuf) := by
      unfold emitX64ResolveWindowExtHelper
      simp only [eq_self, ↓reduceIte]
      infer_instance
    exact hS.to_emitByteArray hfx.eq

private def emitX64ResolveWindowExtHelperFast (writable : Bool) (b : CodeBuf) : CodeBuf :=
  b.emitByteArray (if writable then resolveWinExtTrueBytes else resolveWinExtFalseBytes)

@[csimp] theorem emitX64ResolveWindowExtHelper_eq_fast :
    @emitX64ResolveWindowExtHelper = @emitX64ResolveWindowExtHelperFast := by
  funext writable b
  exact resolveWinExt_shifted writable b

#trjitt_verify_axioms emitX64ResolveWindowExtHelper_eq_fast

end ResolverTemplate

end Trjitt.Backend.X64ColdStepper
