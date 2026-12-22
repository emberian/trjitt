import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.X64MemCallProofs
import Trjitt.Backend.X64Adequacy
import Trjitt.Backend.Arm64SliceSim

/-!
# The x86-64 block-boundary relation

`X64Boundary` relates the meter `r15` and guest `r0..r9` in their host registers, with part of
the block's debit already taken from the meter. `X64HostInv` is the rest of what hot code
reads between two slots: the frame header at `rsp`, the pinned frame pointer `rbp`, the caller
frames of internal calls, the synced guest regions, the context metadata and the page
permissions, and `X64ProcInv`, the three facts every memory-operand and call step asks for
(alignment checking off, no shadow stack, private unaliased pages). `X64Rel` is their conjunction.

Every field of `X64HostInv` is a fact about registers outside the hot footprint `hotMask`, about
memory bytes, about access checks, or one that every `X64Frame` keeps, so a step that only
computes in registers preserves it (`X64HostInv.of_frame`, `inv_of_frame`).
-/

namespace Trjitt.Backend.X64Rel

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64Adequacy (load64 load64_congr)
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (wrote charged)

/-! ## Meter and guest registers -/

/-- Guest `r0..r9` sit in their host registers and the meter holds the guest's compute units
    less the `refund` units of the block debit not yet consumed. -/
def X64Boundary (s : ZellicX86.State) (st : PackedIrState) (refund : Nat) : Prop :=
  X64SimRel st.vm s ∧ s.cpu.gpr.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 refund

/-- `X64SimRel` reads only the register file. -/
theorem x64SimRel_of_regs {vm vm' : VmState} {s : ZellicX86.State} (h : X64SimRel vm s)
    (hr : vm'.regs = vm.regs) : X64SimRel vm' s := by
  refine ⟨h.1, by rw [hr]; exact h.2.1, fun i => ?_⟩
  rw [h.2.2 i]
  simp only [VmState.getReg, hr]

theorem boundaryReg {s : ZellicX86.State} {st : PackedIrState} {n : Nat}
    (h : X64Boundary s st n) (i : Fin 10) :
    s.cpu.gpr.get (hostReg i) = (st.vm.getReg i.val.toUInt8).toBitVec :=
  h.1.2.2 i

/-- After a slot that wrote `dst`: the host relates to the written register file and left the
    meter alone. -/
theorem boundary_wrote {s t : ZellicX86.State} {st : PackedIrState} {n next : Nat}
    {dst : Sbpf.Reg} {v : UInt64}
    (hrel : X64Boundary s st (n + 1)) (hsim : X64SimRel (st.vm.setReg dst v) t)
    (hcu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu) :
    X64Boundary t (wrote st dst v next) n := by
  refine ⟨x64SimRel_of_regs hsim rfl, ?_⟩
  rw [hcu, hrel.2]
  exact cu_refund_step st.vm.cu n

/-- After a slot that wrote no register. -/
theorem boundary_charged {s t : ZellicX86.State} {st : PackedIrState} {n next : Nat}
    (hrel : X64Boundary s st (n + 1)) (hsim : X64SimRel st.vm t)
    (hcu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu) :
    X64Boundary t (charged st next) n := by
  refine ⟨x64SimRel_of_regs hsim rfl, ?_⟩
  rw [hcu, hrel.2]
  exact cu_refund_step st.vm.cu n

/-! ## Host state outside the boundary -/

/-- Where one activation of a compiled image lives. `entryRsp` is `rsp` after the prologue.
    `ret pc` is the host address a direct-call thunk returns to for guest return pc `pc`, and
    `thunk pc` the address inside the thunk that the callee's `ret` returns to. -/
structure X64Site where
  arena    : NativeArena
  bias     : Nat
  entryRsp : Addr
  ret      : Nat → Addr
  thunk    : Nat → Addr

/-- Bytes of host stack one internal call consumes: the thunk's return address, five saved
    registers, the callee header and the callee's return address. -/
abbrev callFrameBytes : Nat := 112

/-- `rsp` at call depth `d`. -/
def frameBase (L : X64Site) (d : Nat) : Addr :=
  L.entryRsp - BitVec.ofNat 64 (callFrameBytes * d)

/-- The value of the pinned frame pointer `rbp` when guest `r10` is `r10`: the stack region's
    host pointer plus the offset of `r10` in the guest stack, less the emitter's frame bias.
    `emitX64FastFrameLoad` and the frame stores address `[rbp + x64FrameDisp bias off]`. -/
def x64HostFrameTop (arena : NativeArena) (bias : Nat) (r10 : UInt64) : BitVec 64 :=
  arena.stackPtr + (r10.toBitVec - 0x200000000#64) - BitVec.ofNat 64 bias

/-- The frame header at host address `p`.
    `ctx` (`[p+8]`) is read by the epilogue, the fault dispatcher, the syscall trampoline and
    the call sequence; `r10` (`[p+32]`) by every operand that names guest `r10`, by `frameBump`
    and by the epilogue; `depth` (`[p+40]`) by `exit` and `callReg`; `entry` (`[p+48]`) by the
    epilogue unwind and by callee frames reaching the window tables. -/
structure X64Header (s : ZellicX86.State) (p ctx : Addr) (r10 : UInt64) (depth : Nat)
    (entryRsp : Addr) : Prop where
  ctx   : load64 s.proc.mm.mem (p.add 8) = ctx
  r10   : load64 s.proc.mm.mem (p.add 32) = r10.toBitVec
  depth : load64 s.proc.mm.mem (p.add 40) = BitVec.ofNat 64 depth
  entry : load64 s.proc.mm.mem (p.add 48) = entryRsp

/-- What `emitX64RsbCallSeq` left above a callee frame at `p` for the guest frame `cf`: the
    callee's return address into the thunk, the caller's pinned frame pointer and `r6..r9`,
    and the thunk's return address into the call site. -/
structure X64Saved (L : X64Site) (s : ZellicX86.State) (p : Addr) (cf : CallFrame) : Prop where
  thunk : load64 s.proc.mm.mem p = L.thunk cf.returnPc
  top   : load64 s.proc.mm.mem (p.add 64) = x64HostFrameTop L.arena L.bias cf.savedR10
  r9    : load64 s.proc.mm.mem (p.add 72) = cf.savedR9.toBitVec
  r8    : load64 s.proc.mm.mem (p.add 80) = cf.savedR8.toBitVec
  r7    : load64 s.proc.mm.mem (p.add 88) = cf.savedR7.toBitVec
  r6    : load64 s.proc.mm.mem (p.add 96) = cf.savedR6.toBitVec
  site  : load64 s.proc.mm.mem (p.add 104) = L.ret cf.returnPc

/-- The region pointers and lengths of `TrjittNativeCtx` (`+0x68..+0xA0`) and its store views
    (`+0xC8..+0xF0`), read by the address-translation helpers and the window-table refresh.
    A store view's length is `0` for a region that is not writable. -/
structure X64CtxMeta (arena : NativeArena) (s : ZellicX86.State) : Prop where
  rodataPtr : load64 s.proc.mm.mem (arena.ctxBase.add 0x68) = arena.rodataPtr
  rodataLen : load64 s.proc.mm.mem (arena.ctxBase.add 0x70) = BitVec.ofNat 64 arena.rodataLen
  stackPtr  : load64 s.proc.mm.mem (arena.ctxBase.add 0x78) = arena.stackPtr
  stackLen  : load64 s.proc.mm.mem (arena.ctxBase.add 0x80) = BitVec.ofNat 64 arena.stackLen
  heapPtr   : load64 s.proc.mm.mem (arena.ctxBase.add 0x88) = arena.heapPtr
  heapLen   : load64 s.proc.mm.mem (arena.ctxBase.add 0x90) = BitVec.ofNat 64 arena.heapLen
  inputPtr  : load64 s.proc.mm.mem (arena.ctxBase.add 0x98) = arena.inputPtr
  inputLen  : load64 s.proc.mm.mem (arena.ctxBase.add 0xA0) = BitVec.ofNat 64 arena.inputLen
  stackWptr : load64 s.proc.mm.mem (arena.ctxBase.add 0xC8) = arena.stackPtr
  stackWlen : load64 s.proc.mm.mem (arena.ctxBase.add 0xD0) =
                BitVec.ofNat 64 (arena.regionWriteLen .stack)
  heapWptr  : load64 s.proc.mm.mem (arena.ctxBase.add 0xD8) = arena.heapPtr
  heapWlen  : load64 s.proc.mm.mem (arena.ctxBase.add 0xE0) =
                BitVec.ofNat 64 (arena.regionWriteLen .heap)
  inputWptr : load64 s.proc.mm.mem (arena.ctxBase.add 0xE8) = arena.inputPtr
  inputWlen : load64 s.proc.mm.mem (arena.ctxBase.add 0xF0) =
                BitVec.ofNat 64 (arena.regionWriteLen .input)

/-- Access rights the emitted loads and stores rely on: guest regions readable, writable
    regions writable, host stack and context readable and writable. -/
structure X64Perms (feat : Features) (arena : NativeArena) (s : ZellicX86.State) : Prop where
  regionR : ∀ rid, X86SpanPerm feat s (arena.regionSpan rid) .read
  regionW : ∀ rid, arena.regionWritable rid = true →
              X86SpanPerm feat s (arena.regionSpan rid) .write
  stackR  : X86SpanPerm feat s arena.hostSpSpan .read
  stackW  : X86SpanPerm feat s arena.hostSpSpan .write
  ctxR    : X86SpanPerm feat s arena.ctxSpan .read
  ctxW    : X86SpanPerm feat s arena.ctxSpan .write

/-- Facts every memory-operand and call step lemma asks for that are not about registers,
    memory bytes or access checks: alignment checking off, no shadow stack, and every mapped
    page backed by its own private frame. -/
structure X64ProcInv (s : ZellicX86.State) : Prop where
  ac      : s.cpu.rflags.ac = false
  shstk   : s.thread.shstk = none
  noAlias : X86PrivNoAlias s.proc.mm.mem

/-- Every frame keeps `X64ProcInv`, whatever its register and memory footprint. -/
theorem X64ProcInv.of_frame {feat : Features} {zones : ZoneMap} {m : UInt32} {z : UInt8}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m z s t) (h : X64ProcInv s) :
    X64ProcInv t :=
  ⟨hf.ac_false h.ac, hf.shstk_none h.shstk, hf.noAlias h.noAlias⟩

/-- Everything a block boundary maintains besides the meter and guest `r0..r9`, against the
    guest memory `mem`, call stack `frames` and frame pointer `r10`. Frame `j` of `frames` was
    pushed by the caller at depth `j`, whose header keeps the caller's `r10`. -/
structure X64HostInv (feat : Features) (L : X64Site) (mem : GuestMem) (frames : Array CallFrame)
    (r10 : UInt64) (s : ZellicX86.State) : Prop where
  sp      : s.cpu.gpr.get rsp = frameBase L frames.size
  top     : s.cpu.gpr.get x64FrameTop = x64HostFrameTop L.arena L.bias r10
  header  : X64Header s (frameBase L frames.size) L.arena.ctxBase r10 frames.size L.entryRsp
  callers : ∀ (j : Nat) (hj : j < frames.size),
              X64Header s (frameBase L j) L.arena.ctxBase frames[j].savedR10 j L.entryRsp ∧
              X64Saved L s (frameBase L (j + 1)) frames[j]
  gmem    : X86GuestMemMapped L.arena mem s.proc.mm.mem
  ctx     : X64CtxMeta L.arena s
  perms   : X64Perms feat L.arena s
  proc    : X64ProcInv s

/-- Host registers a register-only slot may clobber: the registers of guest `r0..r9`, the
    meter `r15`, `rax`, `rcx`, `rdx` and the flags. `rsp` and `rbp` lie outside it. -/
def hotMask : UInt32 := 0x8000FFCF

theorem hotMask_spares_rsp : ((hotMask &&& regBit rsp.val) == 0) = true := by decide
theorem hotMask_spares_rbp : ((hotMask &&& regBit rbp.val) == 0) = true := by decide

theorem load64_of_frame {feat : Features} {zones : ZoneMap} {m : UInt32} {s t : ZellicX86.State}
    (hf : X64Frame feat zones m 0 s t) (a : Addr) :
    load64 t.proc.mm.mem a = load64 s.proc.mm.mem a :=
  load64_congr (fun _ _ => hf.mem _ (by simp))

theorem X64Header.of_frame {feat : Features} {zones : ZoneMap} {m : UInt32}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m 0 s t) {p ctx : Addr} {r10 : UInt64}
    {depth : Nat} {entryRsp : Addr} (h : X64Header s p ctx r10 depth entryRsp) :
    X64Header t p ctx r10 depth entryRsp :=
  ⟨(load64_of_frame hf _).trans h.ctx, (load64_of_frame hf _).trans h.r10,
    (load64_of_frame hf _).trans h.depth, (load64_of_frame hf _).trans h.entry⟩

theorem X64Saved.of_frame {feat : Features} {zones : ZoneMap} {m : UInt32}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m 0 s t) {L : X64Site} {p : Addr}
    {cf : CallFrame} (h : X64Saved L s p cf) : X64Saved L t p cf :=
  ⟨(load64_of_frame hf _).trans h.thunk, (load64_of_frame hf _).trans h.top,
    (load64_of_frame hf _).trans h.r9, (load64_of_frame hf _).trans h.r8,
    (load64_of_frame hf _).trans h.r7, (load64_of_frame hf _).trans h.r6,
    (load64_of_frame hf _).trans h.site⟩

theorem X64CtxMeta.of_frame {feat : Features} {zones : ZoneMap} {m : UInt32}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m 0 s t) {arena : NativeArena}
    (h : X64CtxMeta arena s) : X64CtxMeta arena t :=
  ⟨(load64_of_frame hf _).trans h.rodataPtr, (load64_of_frame hf _).trans h.rodataLen,
    (load64_of_frame hf _).trans h.stackPtr, (load64_of_frame hf _).trans h.stackLen,
    (load64_of_frame hf _).trans h.heapPtr, (load64_of_frame hf _).trans h.heapLen,
    (load64_of_frame hf _).trans h.inputPtr, (load64_of_frame hf _).trans h.inputLen,
    (load64_of_frame hf _).trans h.stackWptr, (load64_of_frame hf _).trans h.stackWlen,
    (load64_of_frame hf _).trans h.heapWptr, (load64_of_frame hf _).trans h.heapWlen,
    (load64_of_frame hf _).trans h.inputWptr, (load64_of_frame hf _).trans h.inputWlen⟩

theorem X64Perms.of_frame {feat : Features} {zones : ZoneMap} {m : UInt32} {z : UInt8}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m z s t) {arena : NativeArena}
    (h : X64Perms feat arena s) : X64Perms feat arena t :=
  ⟨fun rid => hf.spanPerm (h.regionR rid), fun rid hw => hf.spanPerm (h.regionW rid hw),
    hf.spanPerm h.stackR, hf.spanPerm h.stackW, hf.spanPerm h.ctxR, hf.spanPerm h.ctxW⟩

theorem guestMemMapped_of_frame {feat : Features} {zones : ZoneMap} {m : UInt32}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m 0 s t) {arena : NativeArena}
    {mem : GuestMem} (h : X86GuestMemMapped arena mem s.proc.mm.mem) :
    X86GuestMemMapped arena mem t.proc.mm.mem := by
  have sync : ∀ (p : Addr) (reg : MemRegion), X86RegionBytesSynced p reg s.proc.mm.mem →
      X86RegionBytesSynced p reg t.proc.mm.mem :=
    fun p reg hb i hi => (hf.mem _ (by simp)).trans (hb i hi)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h
  exact ⟨g1, g2, sync _ _ g3, g4, g5, sync _ _ g6, g7, g8, sync _ _ g9, g10, g11, sync _ _ g12⟩

/-- **The lift.** A step that writes no memory and stays inside the hot footprint preserves
    the invariant. -/
theorem X64HostInv.of_frame {feat : Features} {zones : ZoneMap} {L : X64Site} {mem : GuestMem}
    {frames : Array CallFrame} {r10 : UInt64} {s t : ZellicX86.State}
    (hf : X64Frame feat zones hotMask 0 s t) (h : X64HostInv feat L mem frames r10 s) :
    X64HostInv feat L mem frames r10 t :=
  ⟨(hf.gpr Trjitt.Emit.X64Encoder.rsp hotMask_spares_rsp).trans h.sp,
    (hf.gpr Trjitt.Emit.X64Encoder.rbp hotMask_spares_rbp).trans h.top,
    h.header.of_frame hf,
    fun j hj => ⟨(h.callers j hj).1.of_frame hf, (h.callers j hj).2.of_frame hf⟩,
    guestMemMapped_of_frame hf h.gmem, h.ctx.of_frame hf, h.perms.of_frame hf,
    h.proc.of_frame hf⟩

/-- The invariant as a predicate on a guest and a host state. -/
def Inv (feat : Features) (L : X64Site) : PackedIrState → ZellicX86.State → Prop :=
  fun st s => X64HostInv feat L st.vm.mem st.vm.frames (st.vm.getReg 10) s

/-- The full block-boundary relation with `n` units of the block debit still to consume. -/
def X64Rel (feat : Features) (L : X64Site) (s : ZellicX86.State) (st : PackedIrState)
    (n : Nat) : Prop :=
  X64Boundary s st n ∧ Inv feat L st s

theorem inv_frame {feat : Features} {zones : ZoneMap} {L : X64Site} {st : PackedIrState}
    {s t : ZellicX86.State} (hf : X64Frame feat zones hotMask 0 s t) (h : Inv feat L st s) :
    Inv feat L st t :=
  X64HostInv.of_frame hf h

/-- A step inside the hot footprint that writes no memory and leaves the guest's memory, call
    stack and `r10` alone carries the invariant to the next guest state. -/
theorem inv_of_frame {feat : Features} {zones : ZoneMap} {L : X64Site} {st st' : PackedIrState}
    {s t : ZellicX86.State} (hf : X64Frame feat zones hotMask 0 s t)
    (hm : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames)
    (h10 : st'.vm.getReg 10 = st.vm.getReg 10) (h : Inv feat L st s) : Inv feat L st' t := by
  unfold Inv at h ⊢
  rw [hm, hfr, h10]
  exact h.of_frame hf

/-! ## The relation is inhabited

A joint inhabitant of `X64Boundary` and `X64HostInv`: a mapped context page, a 56-byte host
frame holding a header for the context, guest `r10` at the base of the guest stack, call depth
`0` and its own address as the entry `rsp`, empty guest regions and no call frames. The
inhabitant a compiled program starts from is the state after the prologue. -/

/-- The frame header bytes: `[8] = ctx`, `[32] = r10`, `[40] = 0`, `[48] = entry rsp`. -/
def demoFrame : ByteArray :=
  ⟨#[0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0x20, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 2, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0x40, 0, 0, 0, 0, 0]⟩

def demoArena : NativeArena :=
  { codeBase := 0x100000, codeBytes := 0, ctxBase := 0x200000, spBase := 0x400000, spSize := 56,
    rodataPtr := 0, rodataLen := 0, stackPtr := 0, stackLen := 0, heapPtr := 0, heapLen := 0,
    inputPtr := 0, inputLen := 0 }

def demoSite : X64Site :=
  { arena := demoArena, bias := 0, entryRsp := 0x400000#64, ret := fun _ => 0, thunk := fun _ => 0 }

def demoVm : VmState :=
  { regs := #[0, 0x200000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000], pc := 0, cu := 0, frames := #[],
    mem := canonicalEmptyGuestMem .v3 }

def demoHost : ZellicX86.State :=
  let s := X64Machine.loadImage ByteArray.empty ByteArray.empty demoFrame
  { s with cpu := { s.cpu with gpr := { s.cpu.gpr with rsp := 0x400000#64 } } }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem demo_perms : X64Perms X64Machine.zellicBaseProfile.feat demoArena demoHost := by
  refine ⟨fun rid i hi => ?_, fun rid _ i hi => ?_, ?_, ?_, ?_, ?_⟩
  · cases rid <;> exact absurd hi (Nat.not_lt_zero i)
  · cases rid <;> exact absurd hi (Nat.not_lt_zero i)
  · unfold X86SpanPerm; decide +kernel
  · unfold X86SpanPerm; decide +kernel
  · unfold X86SpanPerm; decide +kernel
  · unfold X86SpanPerm; decide +kernel

/-- The page a mapping of `X64Machine.loadImage` with backing `i` sits on. -/
def loadImagePage : Nat → PageNum
  | 0 => 0x100
  | 4 => 0x101
  | 1 => 0x200
  | 2 => 0x300
  | _ => 0x400

theorem loadImage_map_page (code ctxBuf initMem : ByteArray) (p : PageNum) (m : Mapping)
    (h : (X64Machine.loadImage code ctxBuf initMem).proc.mm.mem.map p = some m) :
    p = loadImagePage m.backing := by
  simp only [X64Machine.loadImage, mapOn] at h
  repeat' split at h
  all_goals cases h
  all_goals rename_i hc
  all_goals first
    | exact beq_iff_eq.mp hc
    | exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1

/-- Every image `X64Machine.loadImage` builds maps each page to its own private frame. -/
theorem loadImage_noAlias (code ctxBuf initMem : ByteArray) :
    X86PrivNoAlias (X64Machine.loadImage code ctxBuf initMem).proc.mm.mem := by
  refine ⟨fun p m _ => ?_, fun p1 p2 m1 m2 h1 h2 hb => ?_⟩
  · simp only [X64Machine.loadImage]
    split <;> exact ⟨_, rfl⟩
  · rw [loadImage_map_page _ _ _ p1 m1 h1, loadImage_map_page _ _ _ p2 m2 h2, hb]

theorem demo_procInv : X64ProcInv demoHost :=
  ⟨rfl, rfl, loadImage_noAlias _ _ _⟩

set_option maxRecDepth 20000 in
theorem x64Rel_inhabited :
    X64Rel X64Machine.zellicBaseProfile.feat demoSite demoHost { vm := demoVm } 0 := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, fun j hj => ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, demo_perms, demo_procInv⟩⟩
  any_goals decide +kernel
  · exact absurd hj (Nat.not_lt_zero j)
  · refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩ <;>
      exact fun i hi => absurd hi (Nat.not_lt_zero i)

#trjitt_verify_axioms x64SimRel_of_regs
#trjitt_verify_axioms boundary_wrote
#trjitt_verify_axioms boundary_charged
#trjitt_verify_axioms load64_of_frame
#trjitt_verify_axioms guestMemMapped_of_frame
#trjitt_verify_axioms X64HostInv.of_frame
#trjitt_verify_axioms inv_of_frame
#trjitt_verify_axioms demo_perms
#trjitt_verify_axioms X64ProcInv.of_frame
#trjitt_verify_axioms loadImage_noAlias
#trjitt_verify_axioms x64Rel_inhabited

end Trjitt.Backend.X64Rel
