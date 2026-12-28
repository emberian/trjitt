import Trjitt.Backend.X64WinProbe
import Trjitt.Backend.X64CallEmit
import Trjitt.Backend.X64DriverWalk
import Trjitt.Backend.X64GuessTry

/-!
# Where the instructions of the shared window probe stand

`emitProbe_cb`: what `emitProbe` appends. `probeCode_final`: in the relaxed image, every instruction
of the stub is where `ProbeCode` says, whichever widths relaxation gave its branches.
-/

namespace Trjitt.Backend.X64WinProbeLayout
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimTrap Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64CallKit (Item itemsLen ItemsAt)
open Trjitt.Backend.X64StoreFault (tryItems tryItemsOne tryItemsSmall tryItemsWide tryItems_no_rel tryEnd tryItems_len tryCode_of_items Pair ProbeLookCode ProbeCode MissCode AddChunkCode JccP CodeK Act FastW fastW_other)
open Trjitt.Backend.X64DriverWalk (grew_emitX64AddSpanChunks)

instance em_emitRor32ri8 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d : X64Reg) (i : UInt8) :
    Em b (emitRor32ri8 b1 d i) (xs ++ [.ins (ror32ri8 d i)]) :=
  ⟨h.out.ins (emitRor32ri8_bytes b1 d i) (by rcases b1 with ⟨_, _, _⟩; rfl)⟩

instance em_emitAdd64rm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitAdd64rm b1 d s o) (xs ++ [.ins (add64rm d s o)]) :=
  ⟨h.out.ins (Trjitt.Backend.IndexedWinGuard.emitAdd64rm_bytes b1 d s o) rfl⟩

instance em_emitSub64rm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitSub64rm b1 d s o) (xs ++ [.ins (sub64rm d s o)]) :=
  ⟨h.out.ins (Trjitt.Backend.X64StoreFault.emitSub64rm_bytes b1 d s o) (by rcases b1 with ⟨_, _, _⟩; rfl)⟩

instance em_emitCmp64rm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitCmp64rm b1 d s o) (xs ++ [.ins (cmp64rm d s o)]) :=
  ⟨h.out.ins (Trjitt.Backend.IndexedWinGuard.emitCmp64rm_bytes b1 d s o) (by rcases b1 with ⟨_, _, _⟩; rfl)⟩

/-! ## The stub in pieces -/

section Pieces

variable (b : CodeBuf) (w o : X64Reg) (d : Int32) (span miss res : UInt32)

def tagPart : CodeBuf :=
  emitAlu32ri32 (emitShift64imm (emitMov64rr (emitPush64 b o) o w) .shr o 32) .cmp o 4

def foundPart : CodeBuf := emitPop64 (emitAdd64rm b w o d) o

def hitPart : CodeBuf := emitRet b

def probeLoShlPart : CodeBuf :=
  emitShift32imm (emitMov32rr b rax w) .shl o 4

def probeCmpTblPart : CodeBuf :=
  emitCmp64rm (emitAdd64rm b o rsp (frameOffEntryRsp + 16)) rax o (d + 8)

def missPart : CodeBuf :=
  emitRet (emitTest64rr (emitMov64rr (emitPop64 (emitCallFixup (emitMov32ri (emitMov64rr b rax w) rcx
    span) res) o) w rax) rax rax)

theorem tagPart_emits : Emits b (tagPart b w o) [.ins (Trjitt.Emit.X64Encoder.push64 o), .ins (Trjitt.Emit.X64Encoder.mov64rr o w),
    .ins (Trjitt.Emit.X64Encoder.shift64imm .shr o 32), .ins (alu32ri32 .cmp o 4)] := by unfold tagPart; exact Emits.via rfl

theorem foundPart_emits : Emits b (foundPart b w o d) [.ins (add64rm w o d),
    .ins (Trjitt.Emit.X64Encoder.pop64 o)] := by unfold foundPart; exact Emits.via rfl

theorem hitPart_emits : Emits b (hitPart b) [.ins Trjitt.Emit.X64Encoder.ret] := by
  unfold hitPart; exact Emits.via rfl

theorem probeLoShlPart_emits : Emits b (probeLoShlPart b w o)
    [.ins (Trjitt.Emit.X64Encoder.mov32rr rax w), .ins (Trjitt.Emit.X64Encoder.shift32imm .shl o 4)] := by
  unfold probeLoShlPart; exact Emits.via rfl

theorem probeCmpTblPart_emits : Emits b (probeCmpTblPart b o d)
    [.ins (add64rm o rsp 64), .ins (cmp64rm rax o (d + 8))] := by
  unfold probeCmpTblPart; exact Emits.via rfl

theorem missPart_emits : Emits b (missPart b w o span res) [.ins (Trjitt.Emit.X64Encoder.mov64rr rax w), .ins (Trjitt.Emit.X64Encoder.mov32ri rcx span),
    .rel [0xE8#8] res, .ins (Trjitt.Emit.X64Encoder.pop64 o), .ins (Trjitt.Emit.X64Encoder.mov64rr w rax), .ins (Trjitt.Emit.X64Encoder.test64rr rax rax), .ins Trjitt.Emit.X64Encoder.ret] := by
  unfold missPart; exact Emits.via rfl

/-- The common lookup through the instruction restoring the sibling. -/
def probeLookStub : CodeBuf :=
  foundPart (emitJccRelaxFixup (probeCmpTblPart (emitX64AddSpanChunks
    (probeLoShlPart (emitJccRelaxFixup (tagPart b w o) .a miss) w o)
    (if span == 1 then [] else x64SpanSubChunks span)) o d) (if span == 1 then .ae else .a) miss) w o d

/-- The stub up to the end of the table path. -/
def probeHead : CodeBuf := hitPart (probeLookStub b w o d span miss)

/-- The stub up to the call of the resolver: a window that is not in the table is tried against the guessed region entries. -/
def probeTry (wr : Bool) : CodeBuf := emitGuessTry (probeHead b w o d span miss) wr span w o

def probeStub (wr : Bool) : CodeBuf := missPart (probeTry b w o d span miss wr) w o span res

private def tryWay0OnePart (b : CodeBuf) (write : Bool) (w o : X64Reg) : CodeBuf :=
  let b := emitMov64rm b o rsp (frameOffCtx + 16)
  let b := emitGuessSlot b rax w o
  let b := emitMovzx16rm b rax rax ctxOffRegionGuess
  let b := emitCmp64rm b rax o ctxOffExtRegionsCount
  let b := emitJccRel8 b .ae (if write then 42 else 31)
  let b := emitShift64imm b .shl rax 5
  let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
  let b := emitSub64rm b w rax 0
  let b := emitJccRel8 b .b (if write then 23 else 12)
  let b := emitCmp64rm b w rax 8
  let b := emitJccRel8 b .ae (if write then 17 else 6)
  let b :=
    if write then
      let b := emitMov32rm b o rax 24
      let b := emitAlu32ri32 b .and o 3
      emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 6
    else b
  let b := emitAdd64rm b w rax 16
  let b := emitRet (emitPop64 b o)
  emitAdd64rm b w rax 0

private def tryWay1CheckOnePart (b : CodeBuf) (write : Bool) (w o : X64Reg) : CodeBuf :=
  let b := emitMov64rm b o rsp (frameOffCtx + 16)
  let b := emitGuessSlot b rax w o
  let b := emitMovzx16rm b rax rax ctxOffRegionGuessHi
  let b := emitCmp64rm b rax o ctxOffExtRegionsCount
  let b := emitJccRel8 b .ae (if write then 81 else 70)
  let b := emitShift64imm b .shl rax 5
  let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
  let b := emitSub64rm b w rax 0
  let b := emitJccRel8 b .b (if write then 62 else 51)
  let b := emitCmp64rm b w rax 8
  let b := emitJccRel8 b .ae (if write then 56 else 45)
  if write then
    let b := emitMov32rm b o rax 24
    let b := emitAlu32ri32 b .and o 3
    emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 45
  else b

private def tryWay0SmallPart (b : CodeBuf) (write : Bool) (span : UInt32) (w o : X64Reg) : CodeBuf :=
  let sp := Int32.ofUInt32 span
  let b := emitMov64rm b o rsp (frameOffCtx + 16)
  let b := emitGuessSlot b rax w o
  let b := emitMovzx16rm b rax rax ctxOffRegionGuess
  let b := emitCmp64rm b rax o ctxOffExtRegionsCount
  let b := emitJccRel8 b .ae (if write then 51 else 40)
  let b := emitShift64imm b .shl rax 5
  let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
  let b := emitSub64rm b w rax 0
  let b := emitJccRel8 b .b (if write then 32 else 21)
  let b := emitMov64rm b o rax 8
  let b := emitAlu64ri32 b .sub o sp
  let b := emitJccRel8 b .b (if write then 22 else 11)
  let b := emitAlu64rr b .cmp w o
  let b := emitJccRel8 b .a (if write then 17 else 6)
  let b :=
    if write then
      let b := emitMov32rm b o rax 24
      let b := emitAlu32ri32 b .and o 3
      emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 6
    else b
  let b := emitAdd64rm b w rax 16
  let b := emitRet (emitPop64 b o)
  emitAdd64rm b w rax 0

private def tryWay1CheckSmallPart (b : CodeBuf) (write : Bool) (span : UInt32) (w o : X64Reg) : CodeBuf :=
  let sp := Int32.ofUInt32 span
  let b := emitMov64rm b o rsp (frameOffCtx + 16)
  let b := emitGuessSlot b rax w o
  let b := emitMovzx16rm b rax rax ctxOffRegionGuessHi
  let b := emitCmp64rm b rax o ctxOffExtRegionsCount
  let b := emitJccRel8 b .ae (if write then 90 else 79)
  let b := emitShift64imm b .shl rax 5
  let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
  let b := emitSub64rm b w rax 0
  let b := emitJccRel8 b .b (if write then 71 else 60)
  let b := emitMov64rm b o rax 8
  let b := emitAlu64ri32 b .sub o sp
  let b := emitJccRel8 b .b (if write then 61 else 50)
  let b := emitAlu64rr b .cmp w o
  let b := emitJccRel8 b .a (if write then 56 else 45)
  if write then
    let b := emitMov32rm b o rax 24
    let b := emitAlu32ri32 b .and o 3
    emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 45
  else b

private def tryWay1TailSubPart (b : CodeBuf) (w o : X64Reg) : CodeBuf :=
  let b := emitMov64rr b o w
  let b := emitAdd64rm b o rax 0
  let b := emitAdd64rm b w rax 16
  let b := emitShift64imm b .shr o guessShift
  let b := emitAlu32ri32 b .and o guessMask
  let b := emitAdd64rm b o rsp (frameOffCtx + 16)
  let b := emitMov32rm b rax o ctxOffRegionGuess
  let b := emitRor32ri8 b rax 16
  let b := emitMov32mr b o ctxOffRegionGuess rax
  let b := emitTest64rr b w w
  let b := emitRet (emitPop64 b o)
  emitAdd64rm b w rax 0

private def tryWay0Part (b : CodeBuf) (write : Bool) (span : UInt32) (w o : X64Reg) : CodeBuf :=
  let b := emitMov64rm b o rsp (frameOffCtx + 16)
  let b := emitGuessSlot b rax w o
  let b := emitMovzx16rm b rax rax ctxOffRegionGuess
  let b := emitCmp64rm b rax o ctxOffExtRegionsCount
  let b := emitJccRel8 b .ae (if write then 55 else 44)
  let b := emitShift64imm b .shl rax 5
  let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
  let b := emitCmp64rm b w rax 0
  let b := emitJccRel8 b .b (if write then 39 else 28)
  let b := emitMov32ri b o span
  let b := emitAlu64rr b .add o w
  let b := emitJccRel8 b .b (if write then 29 else 18)
  let b := emitSub64rm b o rax 0
  let b := emitCmp64rm b o rax 8
  let b := emitJccRel8 b .a (if write then 20 else 9)
  let b :=
    if write then
      let b := emitMov32rm b o rax 24
      let b := emitAlu32ri32 b .and o 3
      emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 9
    else b
  let b := emitSub64rm b w rax 0
  let b := emitAdd64rm b w rax 16
  emitRet (emitPop64 b o)

private def tryWay1CheckPart (b : CodeBuf) (write : Bool) (span : UInt32) (w o : X64Reg) : CodeBuf :=
  let b := emitMov64rm b o rsp (frameOffCtx + 16)
  let b := emitGuessSlot b rax w o
  let b := emitMovzx16rm b rax rax ctxOffRegionGuessHi
  let b := emitCmp64rm b rax o ctxOffExtRegionsCount
  let b := emitJccRel8 b .ae (if write then 91 else 80)
  let b := emitShift64imm b .shl rax 5
  let b := emitAdd64rm b rax o ctxOffExtRegionsPtr
  let b := emitCmp64rm b w rax 0
  let b := emitJccRel8 b .b (if write then 75 else 64)
  let b := emitMov32ri b o span
  let b := emitAlu64rr b .add o w
  let b := emitJccRel8 b .b (if write then 65 else 54)
  let b := emitSub64rm b o rax 0
  let b := emitCmp64rm b o rax 8
  let b := emitJccRel8 b .a (if write then 56 else 45)
  if write then
    let b := emitMov32rm b o rax 24
    let b := emitAlu32ri32 b .and o 3
    emitJccRel8 (emitAlu32ri32 b .cmp o 1) .ne 45
  else b

private def tryWay1TailPart (b : CodeBuf) (w o : X64Reg) : CodeBuf :=
  let b := emitMov64rr b o w
  let b := emitSub64rm b w rax 0
  let b := emitAdd64rm b w rax 16
  let b := emitShift64imm b .shr o guessShift
  let b := emitAlu32ri32 b .and o guessMask
  let b := emitAdd64rm b o rsp (frameOffCtx + 16)
  let b := emitMov32rm b rax o ctxOffRegionGuess
  let b := emitRor32ri8 b rax 16
  let b := emitMov32mr b o ctxOffRegionGuess rax
  let b := emitTest64rr b w w
  emitRet (emitPop64 b o)

private def tryWay0OneItems (wr : Bool) (w o : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuess),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 42 else 31)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (sub64rm w rax 0), .ins (jccRel8 .b (if wr then 23 else 12)),
   .ins (cmp64rm w rax 8), .ins (jccRel8 .ae (if wr then 17 else 6))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 6)] else []) ++
  [.ins (add64rm w rax 16), .ins (Trjitt.Emit.X64Encoder.pop64 o),
   .ins Trjitt.Emit.X64Encoder.ret, .ins (add64rm w rax 0)]

private def tryWay1CheckOneItems (wr : Bool) (w o : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuessHi),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 81 else 70)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (sub64rm w rax 0), .ins (jccRel8 .b (if wr then 62 else 51)),
   .ins (cmp64rm w rax 8), .ins (jccRel8 .ae (if wr then 56 else 45))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 45)] else [])

private def tryWay0SmallItems (wr : Bool) (span : UInt32) (w o : X64Reg) : List Item :=
  let sp := Int32.ofUInt32 span
  [.ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuess),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 51 else 40)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (sub64rm w rax 0), .ins (jccRel8 .b (if wr then 32 else 21)),
   .ins (Trjitt.Emit.X64Encoder.mov64rm o rax 8), .ins (alu64ri32 .sub o sp),
   .ins (jccRel8 .b (if wr then 22 else 11)), .ins (alu64rr .cmp w o),
   .ins (jccRel8 .a (if wr then 17 else 6))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 6)] else []) ++
  [.ins (add64rm w rax 16), .ins (Trjitt.Emit.X64Encoder.pop64 o),
   .ins Trjitt.Emit.X64Encoder.ret, .ins (add64rm w rax 0)]

private def tryWay1CheckSmallItems (wr : Bool) (span : UInt32) (w o : X64Reg) : List Item :=
  let sp := Int32.ofUInt32 span
  [.ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuessHi),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 90 else 79)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (sub64rm w rax 0), .ins (jccRel8 .b (if wr then 71 else 60)),
   .ins (Trjitt.Emit.X64Encoder.mov64rm o rax 8), .ins (alu64ri32 .sub o sp),
   .ins (jccRel8 .b (if wr then 61 else 50)), .ins (alu64rr .cmp w o),
   .ins (jccRel8 .a (if wr then 56 else 45))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 45)] else [])

private def tryWay1TailSubItems (w o : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rr o w), .ins (add64rm o rax 0), .ins (add64rm w rax 16),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr o guessShift), .ins (alu32ri32 .and o guessMask),
   .ins (add64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov32rm rax o ctxOffRegionGuess),
   .ins (ror32ri8 rax 16), .ins (Trjitt.Emit.X64Encoder.mov32mr o ctxOffRegionGuess rax),
   .ins (Trjitt.Emit.X64Encoder.test64rr w w), .ins (Trjitt.Emit.X64Encoder.pop64 o),
   .ins Trjitt.Emit.X64Encoder.ret, .ins (add64rm w rax 0)]

private def tryWay0Items (wr : Bool) (span : UInt32) (w o : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuess),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 55 else 44)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (cmp64rm w rax 0), .ins (jccRel8 .b (if wr then 39 else 28)),
   .ins (Trjitt.Emit.X64Encoder.mov32ri o span), .ins (alu64rr .add o w),
   .ins (jccRel8 .b (if wr then 29 else 18)), .ins (sub64rm o rax 0), .ins (cmp64rm o rax 8),
   .ins (jccRel8 .a (if wr then 20 else 9))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 9)] else []) ++
  [.ins (sub64rm w rax 0), .ins (add64rm w rax 16), .ins (Trjitt.Emit.X64Encoder.pop64 o),
   .ins Trjitt.Emit.X64Encoder.ret]

private def tryWay1CheckItems (wr : Bool) (span : UInt32) (w o : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuessHi),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 91 else 80)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (cmp64rm w rax 0), .ins (jccRel8 .b (if wr then 75 else 64)),
   .ins (Trjitt.Emit.X64Encoder.mov32ri o span), .ins (alu64rr .add o w),
   .ins (jccRel8 .b (if wr then 65 else 54)), .ins (sub64rm o rax 0), .ins (cmp64rm o rax 8),
   .ins (jccRel8 .a (if wr then 56 else 45))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 45)] else [])

private def tryWay1TailItems (w o : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rr o w), .ins (sub64rm w rax 0), .ins (add64rm w rax 16),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr o guessShift), .ins (alu32ri32 .and o guessMask),
   .ins (add64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov32rm rax o ctxOffRegionGuess),
   .ins (ror32ri8 rax 16), .ins (Trjitt.Emit.X64Encoder.mov32mr o ctxOffRegionGuess rax),
   .ins (Trjitt.Emit.X64Encoder.test64rr w w), .ins (Trjitt.Emit.X64Encoder.pop64 o),
   .ins Trjitt.Emit.X64Encoder.ret]

set_option maxHeartbeats 1200000 in
private theorem tryWay0One_emits (hwo : Pair w o) (wr : Bool) :
    Emits b (tryWay0OnePart b wr w o) (tryWay0OneItems wr w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr <;>
    unfold tryWay0OnePart emitGuessSlot tryWay0OneItems <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Emits.via rfl

set_option maxHeartbeats 1200000 in
private theorem tryWay1CheckOne_emits (hwo : Pair w o) (wr : Bool) :
    Emits b (tryWay1CheckOnePart b wr w o) (tryWay1CheckOneItems wr w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr <;>
    unfold tryWay1CheckOnePart emitGuessSlot tryWay1CheckOneItems <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Emits.via rfl

set_option maxHeartbeats 1200000 in
private theorem tryWay0Small_emits (hwo : Pair w o) (wr : Bool) :
    Emits b (tryWay0SmallPart b wr span w o) (tryWay0SmallItems wr span w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr <;>
    unfold tryWay0SmallPart emitGuessSlot tryWay0SmallItems <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Emits.via rfl

set_option maxHeartbeats 1200000 in
private theorem tryWay1CheckSmall_emits (hwo : Pair w o) (wr : Bool) :
    Emits b (tryWay1CheckSmallPart b wr span w o) (tryWay1CheckSmallItems wr span w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr <;>
    unfold tryWay1CheckSmallPart emitGuessSlot tryWay1CheckSmallItems <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Emits.via rfl

private theorem tryWay1TailSub_emits (hwo : Pair w o) :
    Emits b (tryWay1TailSubPart b w o) (tryWay1TailSubItems w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    unfold tryWay1TailSubPart tryWay1TailSubItems <;> exact Emits.via rfl

set_option maxHeartbeats 1200000 in
private theorem tryWay0_emits (hwo : Pair w o) (wr : Bool) :
    Emits b (tryWay0Part b wr span w o) (tryWay0Items wr span w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr <;>
    unfold tryWay0Part emitGuessSlot tryWay0Items <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Emits.via rfl

set_option maxHeartbeats 1200000 in
private theorem tryWay1Check_emits (hwo : Pair w o) (wr : Bool) :
    Emits b (tryWay1CheckPart b wr span w o) (tryWay1CheckItems wr span w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr <;>
    unfold tryWay1CheckPart emitGuessSlot tryWay1CheckItems <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact Emits.via rfl

private theorem tryWay1Tail_emits (hwo : Pair w o) :
    Emits b (tryWay1TailPart b w o) (tryWay1TailItems w o) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    unfold tryWay1TailPart tryWay1TailItems <;> exact Emits.via rfl

theorem tryPart_emits (hwo : Pair w o) (wr : Bool) : Emits b (emitGuessTry b wr span w o) (tryItems wr span w o) := by
  unfold emitGuessTry tryItems
  split
  · have heq : tryItemsOne wr w o =
        (tryWay0OneItems wr w o ++ tryWay1CheckOneItems wr w o) ++ tryWay1TailSubItems w o := by
      cases wr <;> simp only [tryItemsOne, tryWay0OneItems, tryWay1CheckOneItems, tryWay1TailSubItems,
        Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    rw [heq]
    exact ((tryWay0One_emits b w o hwo wr).trans
      (tryWay1CheckOne_emits _ w o hwo wr)).trans (tryWay1TailSub_emits _ w o hwo)
  · split
    · have heq : tryItemsSmall wr span w o =
          (tryWay0SmallItems wr span w o ++ tryWay1CheckSmallItems wr span w o) ++ tryWay1TailSubItems w o := by
        cases wr <;> simp only [tryItemsSmall, tryWay0SmallItems, tryWay1CheckSmallItems, tryWay1TailSubItems,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [heq]
      exact ((tryWay0Small_emits b w o span hwo wr).trans
        (tryWay1CheckSmall_emits _ w o span hwo wr)).trans (tryWay1TailSub_emits _ w o hwo)
    · have heq : tryItemsWide wr span w o =
          (tryWay0Items wr span w o ++ tryWay1CheckItems wr span w o) ++ tryWay1TailItems w o := by
        cases wr <;> simp only [tryItemsWide, tryWay0Items, tryWay1CheckItems, tryWay1TailItems,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [heq]
      exact ((tryWay0_emits b w o span hwo wr).trans
        (tryWay1Check_emits _ w o span hwo wr)).trans (tryWay1Tail_emits _ w o hwo)

end Pieces

/-- The table `emitProbe` looks in. -/
def tblOf (wr : Bool) : Int32 := if wr then frameOffWrWinTbl else frameOffRoWinTbl

/-- The sibling of window `slot`. -/
def sib (slot : UInt8) : X64Reg := if slot == 0 then x64Win1 else x64Win0

/-- The resolver `emitProbe` calls. -/
def resolverId (t : FixedTargets) (wr : Bool) : UInt32 := if wr then t.winExtStore else t.winExtLoad

theorem emitProbe_cb (es : EmitState) (slot : UInt8) (wr : Bool) (span : UInt32) :
    (emitProbe es slot wr span).cb = probeStub es.cb (winHostReg slot) (sib slot) (tblOf wr) span
      es.allocTarget.2 (resolverId es.targets wr) wr := by
  rcases es with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  unfold emitProbe
  dsimp only
  rw [X64LayoutProofs.withCb_cb, X64LayoutProofs.markTargetHere_cb, X64LayoutProofs.withCb_cb]
  rfl

theorem pair_slot {slot : UInt8} (h : slot = 0 ∨ slot = 1) : Pair (winHostReg slot) (sib slot) := by
  rcases h with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-! ## Placement -/

/-- The bytes `bs` stand at image offset `k`. -/
def At (img : ByteArray) (k : Nat) (bs : List Byte) : Prop := X64BytesAt img k (bs.map byteToU8)

theorem jccP_of_relaxed {img : ByteArray} {cc : X64Cond} {k kf kt : Nat}
    (h : X64RelaxedJccAt img cc k kf kt) (hf : kf < 2 ^ 31) (ht : kt < 2 ^ 31) :
    JccP (At img) k cc kf kt := by
  have z : ∀ n : Nat, Addr.add 0 n = BitVec.ofNat 64 n := fun n => BitVec.zero_add _
  rcases h with ⟨h2, hlo, hhi, hb⟩ | ⟨h6, hb⟩
  · exact .inl ⟨_, hb, h2.symm, by rw [← z, ← z]; exact rel8_target_exact 0 kf kt hlo hhi⟩
  · exact .inr ⟨_, hb, h6.symm, by rw [← z, ← z]; exact rel32_target_exact 0 kf kt hf ht⟩

section Final

variable {b b' cb : CodeBuf} {offs : Array UInt32} {ptid : UInt32} {is : List Item}

theorem seg (h : Emits b b' is) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext b' cb) (htgt : ∀ opc t, Item.rel opc t ∈ is → t.toNat < offs.size ∧
      offs[t.toNat]!.toNat ≤ cb.bytes.size) :
    ItemsAt (finalizeX64CodeBuf cb offs ptid).1 (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat)
      (x64RemapOff cb offs b.bytes.size) is ∧
    x64RemapOff cb offs b'.bytes.size = x64RemapOff cb offs b.bytes.size + itemsLen is := by
  have hs := h.size
  have h1 := ext.bytes.1
  have h2 := wf.sizeLt
  refine ⟨h.link offs ptid hw ext wf htgt, ?_⟩
  rw [fixedSpan_rigid offs hw (h.fixedSpan (by omega)) ext wf (by omega) (Nat.le_refl _), hs]
  omega

theorem addChunks_final (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) :
    ∀ (cs : List Int32) (b : CodeBuf), CodeBufFixupsWf b → X64Ext (emitX64AddSpanChunks b cs) cb →
      AddChunkCode (At (finalizeX64CodeBuf cb offs ptid).1)
        (x64RemapOff cb offs (emitX64AddSpanChunks b cs).bytes.size)
        cs (x64RemapOff cb offs b.bytes.size) := by
  intro cs
  induction cs with
  | nil => intro b _ _; exact rfl
  | cons c cs ih =>
    intro b hw ext
    unfold emitX64AddSpanChunks at ext ⊢
    have h31 := ext.bytes.1
    have g := grew_emitX64AddSpanChunks (b₀ := emitAlu64ri32 b .add rax c) cs (emitAlu64ri32 b .add rax c)
    have g0 : X64DriverWalk.Grew b (emitAlu64ri32 b .add rax c) := inferInstance
    have l := g.le
    have w0 := (g0.ext (by omega) hw).2
    have x0 := (g.ext (by omega) w0).1.trans ext
    obtain ⟨hA, hB⟩ := lay_bytes offs ptid hw wf (emitAlu64ri32_bytes b .add rax c) rfl x0
    refine ⟨hA, ?_⟩
    rw [← hB]
    exact ih _ w0 ext

theorem len2 (x y : List Byte) :
    itemsLen [.ins x, .ins y] = x.length + y.length := by
  simp [itemsLen, Item.len, Nat.add_assoc]

theorem len3 (x y z : List Byte) :
    itemsLen [.ins x, .ins y, .ins z] = x.length + y.length + z.length := by
  simp [itemsLen, Item.len, Nat.add_assoc]

theorem len4 (x y z u : List Byte) :
    itemsLen [.ins x, .ins y, .ins z, .ins u] = x.length + y.length + z.length + u.length := by
  simp [itemsLen, Item.len, Nat.add_assoc]

/-- The miss path stands at the offset of its cursor. -/
theorem missCode_final {w o : X64Reg} {span res : UInt32} (hw : CodeBufFixupsWf b)
    (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (ext : X64Ext (missPart b w o span res) cb)
    (hres : res.toNat < offs.size) (hresB : offs[res.toNat]!.toNat ≤ cb.bytes.size) :
    MissCode (At (finalizeX64CodeBuf cb offs ptid).1) w o span
      (x64RemapOff cb offs offs[res.toNat]!.toNat) (x64RemapOff cb offs b.bytes.size) := by
  have small : ∀ x, x64RemapOff cb offs x ≤ x := fun x => x64RemapOff_le_self _ _ _
  have e8 := missPart_emits b w o span res
  obtain ⟨i8, -⟩ := seg (offs := offs) (ptid := ptid) e8 hw wf ext (fun opc t h => by
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      false_or, Item.rel.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hres, hresB⟩)
  have hsz := ext.bytes.1
  have sm := small b.bytes.size
  have sr := small offs[res.toNat]!.toNat
  have hcallEnd : x64RemapOff cb offs b.bytes.size + 3 +
      (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5 < 2 ^ 31 := by
    have hl := e8.size
    simp only [itemsLen, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Item.len, List.length_cons, List.length_nil] at hl
    have : (Trjitt.Emit.X64Encoder.mov64rr rax w).length = 3 := rfl
    omega
  have hTlt : x64RemapOff cb offs offs[res.toNat]!.toNat < 2 ^ 31 := by omega
  exact ⟨i8.1, i8.2.1, ⟨_, i8.2.2.1, fun e => rel32_target_exact e _ _ hcallEnd hTlt⟩,
    i8.2.2.2.1, i8.2.2.2.2.1, i8.2.2.2.2.2.1, i8.2.2.2.2.2.2.1⟩

/-- The table lookup in the relaxed image of either kind of probe. -/
theorem probeLookCode_final {w o : X64Reg} {d : Int32} {span miss : UInt32}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (probeLookStub b w o d span miss) cb)
    (hid : miss.toNat < offs.size)
    (hv : ValidX64TargetOff cb offs[miss.toNat]!.toNat) :
    ∃ B D F, ProbeLookCode (At (finalizeX64CodeBuf cb offs ptid).1) w o d span
      (x64RemapOff cb offs b.bytes.size) B D F (x64RemapOff cb offs offs[miss.toNat]!.toNat) ∧
      x64RemapOff cb offs (probeLookStub b w o d span miss).bytes.size = F + (add64rm w o d).length +
        (Trjitt.Emit.X64Encoder.pop64 o).length := by
  have small : ∀ x, x64RemapOff cb offs x ≤ x := fun x => x64RemapOff_le_self _ _ _
  have hsz := ext.bytes.1
  generalize hHead : probeLookStub b w o d span miss = b7 at *
  unfold probeLookStub at hHead
  generalize hb1 : tagPart b w o = b1 at hHead
  generalize hb2 : emitJccRelaxFixup b1 .a miss = b2 at hHead
  generalize hb3 : probeLoShlPart b2 w o = b3 at hHead
  generalize hb4 : emitX64AddSpanChunks b3 (if span == 1 then [] else x64SpanSubChunks span) = b4 at hHead
  generalize hb5 : probeCmpTblPart b4 o d = b5 at hHead
  generalize hb6 : emitJccRelaxFixup b5 (if span == 1 then .ae else .a) miss = b6 at hHead
  have e1 := tagPart_emits b w o
  rw [hb1] at e1
  have e3 := probeLoShlPart_emits b2 w o
  rw [hb3] at e3
  have e5 := probeCmpTblPart_emits b4 o d
  rw [hb5] at e5
  have e7 := foundPart_emits b6 w o d
  rw [hHead] at e7
  have g1 : X64DriverWalk.Grew b b1 := by rw [← hb1]; unfold tagPart; infer_instance
  have g2 : X64DriverWalk.Grew b1 b2 := by rw [← hb2]; infer_instance
  have g3 : X64DriverWalk.Grew b2 b3 := by rw [← hb3]; unfold probeLoShlPart; infer_instance
  have g4 : X64DriverWalk.Grew b3 b4 := by rw [← hb4]; infer_instance
  have g5 : X64DriverWalk.Grew b4 b5 := by rw [← hb5]; unfold probeCmpTblPart; infer_instance
  have g6 : X64DriverWalk.Grew b5 b6 := by rw [← hb6]; infer_instance
  have g7 : X64DriverWalk.Grew b6 b7 := by rw [← hHead]; unfold foundPart; infer_instance
  have l1 := g1.le; have l2 := g2.le; have l3 := g3.le; have l4 := g4.le
  have l5 := g5.le; have l6 := g6.le; have l7 := g7.le
  have w1 := (g1.ext (by omega) hw).2
  obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
  obtain ⟨x3, w3⟩ := g3.ext (by omega) w2
  obtain ⟨x4, w4⟩ := g4.ext (by omega) w3
  obtain ⟨x5, w5⟩ := g5.ext (by omega) w4
  obtain ⟨x6, w6⟩ := g6.ext (by omega) w5
  obtain ⟨x7, -⟩ := g7.ext (by omega) w6
  have y7 := ext
  have y6 := x7.trans y7
  have y5 := x6.trans y6
  have y4 := x5.trans y5
  have y3 := x4.trans y4
  have y2 := x3.trans y3
  have y1 := x2.trans y2
  have none1 : ∀ (l : List (List Byte)) opc t, Item.rel opc t ∈ l.map Item.ins → t.toNat < offs.size ∧
      offs[t.toNat]!.toNat ≤ cb.bytes.size := by
    intro l opc t h
    obtain ⟨x, -, hx⟩ := List.mem_map.mp h
    cases hx
  obtain ⟨i1, o1⟩ := seg (offs := offs) (ptid := ptid) e1 hw wf y1 (none1 [_, _, _, _])
  obtain ⟨i3, o3⟩ := seg (offs := offs) (ptid := ptid) e3 w2 wf y3 (none1 [_, _])
  obtain ⟨i5, o5⟩ := seg (offs := offs) (ptid := ptid) e5 w4 wf y5 (none1 [_, _])
  obtain ⟨i7, o7⟩ := seg (offs := offs) (ptid := ptid) e7 w6 wf y7 (none1 [_, _])
  have hc := addChunks_final (offs := offs) (ptid := ptid) wf hsize (if span == 1 then [] else x64SpanSubChunks span) b3 w3
    (by rw [hb4]; exact y4)
  have j2 := jccSite (offs := offs) (ptid := ptid) .a w1 wf (by rw [hb2]; exact y2) hid hv
  have j6 := jccSite (offs := offs) (ptid := ptid) (if span == 1 then .ae else .a) w5 wf (by rw [hb6]; exact y6) hid hv
  have q1 : ∀ k, k + itemsLen [.ins (Trjitt.Emit.X64Encoder.push64 o), .ins (Trjitt.Emit.X64Encoder.mov64rr o w),
      .ins (Trjitt.Emit.X64Encoder.shift64imm .shr o 32), .ins (alu32ri32 .cmp o 4)] =
      k + (Trjitt.Emit.X64Encoder.push64 o).length + 3 + 4 + (alu32ri32 .cmp o 4).length := fun k => by
    rw [len4, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; rfl
  have q3 : ∀ (k : Nat) (x y : List Byte), k + itemsLen [.ins x, .ins y] =
      k + x.length + y.length := fun k x y => by
    rw [len2, ← Nat.add_assoc]
  rw [hb2, o1, q1] at j2
  rw [hb6, o5, q3] at j6
  rw [hb4, o3, q3] at hc
  have sm := small offs[miss.toNat]!.toNat
  have s2 := small b2.bytes.size
  have s6 := small b6.bytes.size
  have z2 := y2.bytes.1
  have z6 := y6.bytes.1
  have zm := hv.1
  refine ⟨_, _, _, ⟨i1.1, i1.2.1, i1.2.2.1, i1.2.2.2.1, jccP_of_relaxed j2 (by omega) (by omega),
    i3.1, i3.2.1, hc, i5.1, i5.2.1, jccP_of_relaxed j6 (by omega) (by omega), i7.1, i7.2.1⟩, ?_⟩
  rw [o7]
  simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, Nat.add_zero,
    Nat.add_assoc]

/-- **The stub in the relaxed image.** -/
theorem probeCode_final {w o : X64Reg} (hwo : Pair w o) {d : Int32} {span miss res : UInt32} {wr : Bool}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (probeStub b w o d span miss res wr) cb)
    (hid : miss.toNat < offs.size)
    (hmiss : offs[miss.toNat]!.toNat = (probeHead b w o d span miss).bytes.size)
    (hres : res.toNat < offs.size) (hresB : offs[res.toNat]!.toNat ≤ cb.bytes.size) :
    ∃ B D F, ProbeCode (At (finalizeX64CodeBuf cb offs ptid).1) w o d wr span
      (x64RemapOff cb offs offs[res.toNat]!.toNat) (x64RemapOff cb offs b.bytes.size) B D F
      (x64RemapOff cb offs offs[miss.toNat]!.toNat) := by
  have hsz := ext.bytes.1
  have h32 := wf.sizeLt
  have g1 : X64DriverWalk.Grew b (probeLookStub b w o d span miss) := by
    unfold probeLookStub foundPart probeCmpTblPart probeLoShlPart tagPart; infer_instance
  have g2 : X64DriverWalk.Grew (probeLookStub b w o d span miss) (probeHead b w o d span miss) := by
    unfold probeHead hitPart; infer_instance
  have gt : X64DriverWalk.Grew (probeHead b w o d span miss) (probeTry b w o d span miss wr) := by
    unfold probeTry; infer_instance
  have g3 : X64DriverWalk.Grew (probeTry b w o d span miss wr) (probeStub b w o d span miss res wr) := by
    unfold probeStub missPart; infer_instance
  have l1 := g1.le; have l2 := g2.le; have lt := gt.le; have l3 := g3.le
  have w1 := (g1.ext (by omega) hw).2
  obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
  obtain ⟨xt, wt⟩ := gt.ext (by omega) w2
  have yt := (g3.ext (by omega) wt).1.trans ext
  have y2 := xt.trans yt
  have hv : ValidX64TargetOff cb offs[miss.toNat]!.toNat := by rw [hmiss]; exact valid_of_cursor w2 y2
  obtain ⟨B, D, F, L, hF⟩ := probeLookCode_final (offs := offs) (ptid := ptid) hw wf hsize (x2.trans y2) hid hv
  obtain ⟨i, -⟩ := seg (offs := offs) (ptid := ptid) (hitPart_emits (probeLookStub b w o d span miss)) w1 wf y2
    (fun opc t h => by simp at h)
  obtain ⟨it, ot⟩ := seg (offs := offs) (ptid := ptid) (tryPart_emits (probeHead b w o d span miss) w o span hwo wr) w2 wf yt
    (fun opc t h => absurd h (tryItems_no_rel wr span w o opc t))
  rw [tryItems_len wr span hwo] at ot
  have hmc := missCode_final (offs := offs) (ptid := ptid) wt wf hsize ext hres hresB
  unfold probeTry at hmc
  rw [ot] at hmc
  rw [← hmiss] at it hmc
  rw [hF] at i
  exact ⟨B, D, F, L, i.1, tryCode_of_items hwo it, hmc⟩

end Final

#trjitt_verify_axioms emitProbe_cb
#trjitt_verify_axioms missCode_final
#trjitt_verify_axioms probeLookCode_final
#trjitt_verify_axioms probeCode_final

end Trjitt.Backend.X64WinProbeLayout
