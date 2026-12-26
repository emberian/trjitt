import Trjitt.Backend.Arm64Rel
import Trjitt.Backend.Arm64WholeSimWitness
import Trjitt.ArenaSlabs

/-!
# `Arm64Rel` on machine states of compiled programs

`HostInv` was written from the emitter source. Here it is evaluated on states the production
compiler's code actually reaches under LNSym:

* the internal-call program, at the entry block header (after the prologue, call flag set) and
  at the callee's block header, where one caller frame is on the host stack;
* the stack-loop program, at the entry block header (4 KiB guest stack mapped), and, for
  every clause but the stack byte sync, at a block header after the loop body has stored a
  non-zero accumulator through the pinned frame pointer (there the stored word is compared).

In each case the guest state is the one `stepPackedIr` reaches from the entry state, the host
state is the one `stepi_arm64_ext` reaches from the loader state, the frame ABI and call flag are
the ones the plan selects, and the host program counter is at the block's `SUBS xCu` header.
-/

namespace Trjitt.Backend.Arm64RelWitness

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64MemCallProofs.MovExit
open Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64WholeSim
open Trjitt.Backend.Arm64WholeSim.LoopFrameCfg
open Trjitt.Backend.Arm64WholeSim.CallAndOocCfg
open Trjitt.EndToEnd

/-! ## Guest runs and decidable clauses -/

/-- The guest state after `n` continuing steps, if all of them continue. -/
def contN (ir : PackedIrProg) : Nat → PackedIrState → Option PackedIrState
  | 0, st => some st
  | n + 1, st =>
    match stepPackedIr ir defaultSyscallHandler st with
    | .cont st' => contN ir n st'
    | _ => none

theorem contN_get {ir : PackedIrProg} {n : Nat} {st : PackedIrState}
    (h : (contN ir n st).isSome = true) : contN ir n st = some ((contN ir n st).getD default) := by
  cases hc : contN ir n st with
  | none => rw [hc] at h; cases h
  | some v => rfl

/-- The loader of the witnesses: context at `0x20000`, one guest stack region, nothing else. -/
def witnessArena (stackPtr : BitVec 64) (stackLen : Nat) : NativeArena :=
  { codeBase := 0x10000#64, codeBytes := 0, ctxBase := 0x20000#64, spBase := 0, spSize := 0,
    rodataPtr := 0, rodataLen := 0, stackPtr := stackPtr, stackLen := stackLen, heapPtr := 0,
    heapLen := 0, inputPtr := 0, inputLen := 0 }

/-- Byte-for-byte comparison of the first `n` bytes of a guest region with host memory. -/
def syncedBelow (s : ArmState) (ptr : BitVec 64) (data : ByteArray) : Nat → Bool
  | 0 => true
  | n + 1 => (s.mem (ptr + BitVec.ofNat 64 n) == (data.get! n).toBitVec) && syncedBelow s ptr data n

theorem syncedBelow_sound {s : ArmState} {ptr : BitVec 64} {data : ByteArray} :
    ∀ {n : Nat}, syncedBelow s ptr data n = true →
      ∀ i, i < n → s.mem (ptr + BitVec.ofNat 64 i) = (data.get! i).toBitVec
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    simp only [syncedBelow, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hin : i = n
    · subst hin; exact h.1
    · exact syncedBelow_sound h.2 i (by omega)

theorem regionSynced_of {s : ArmState} {ptr : BitVec 64} {reg : MemRegion}
    (h : syncedBelow s ptr reg.data reg.data.size = true) : RegionBytesSynced ptr reg s :=
  fun i hi => syncedBelow_sound h i hi

/-- The same comparison for the `n` bytes from offset `lo`, so that a large region is checked
    in pieces. -/
def syncedFrom (s : ArmState) (ptr : BitVec 64) (data : ByteArray) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (s.mem (ptr + BitVec.ofNat 64 (lo + n)) == (data.get! (lo + n)).toBitVec) &&
      syncedFrom s ptr data lo n

theorem syncedFrom_sound {s : ArmState} {ptr : BitVec 64} {data : ByteArray} {lo : Nat} :
    ∀ {n : Nat}, syncedFrom s ptr data lo n = true →
      ∀ i, lo ≤ i → i < lo + n → s.mem (ptr + BitVec.ofNat 64 i) = (data.get! i).toBitVec
  | 0, _, i, h1, h2 => by omega
  | n + 1, h, i, h1, h2 => by
    simp only [syncedFrom, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hin : i = lo + n
    · subst hin; exact h.1
    · exact syncedFrom_sound h.2 i h1 (by omega)

/-- The `n` host bytes from offset `lo` are zero. -/
def hostZeroFrom (s : ArmState) (ptr : BitVec 64) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (s.mem (ptr + BitVec.ofNat 64 (lo + n)) == 0#8) && hostZeroFrom s ptr lo n

theorem hostZeroFrom_sound {s : ArmState} {ptr : BitVec 64} {lo : Nat} :
    ∀ {n : Nat}, hostZeroFrom s ptr lo n = true →
      ∀ i, lo ≤ i → i < lo + n → s.mem (ptr + BitVec.ofNat 64 i) = 0#8
  | 0, _, i, h1, h2 => by omega
  | n + 1, h, i, h1, h2 => by
    simp only [hostZeroFrom, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hin : i = lo + n
    · subst hin; exact h.1
    · exact hostZeroFrom_sound h.2 i h1 (by omega)

/-- A 4 KiB host range checked zero in eight pieces of 512 bytes. -/
def hostZero4K (s : ArmState) (ptr : BitVec 64) : Prop :=
  hostZeroFrom s ptr 0 512 = true ∧ hostZeroFrom s ptr 512 512 = true ∧
  hostZeroFrom s ptr 1024 512 = true ∧ hostZeroFrom s ptr 1536 512 = true ∧
  hostZeroFrom s ptr 2048 512 = true ∧ hostZeroFrom s ptr 2560 512 = true ∧
  hostZeroFrom s ptr 3072 512 = true ∧ hostZeroFrom s ptr 3584 512 = true

/-- A zero-filled 4 KiB guest region is synced with a zero host range. -/
theorem regionSynced_zero4K {s : ArmState} {ptr : BitVec 64} {reg : MemRegion}
    (hdata : reg.data = zeroByteArray 4096) (h : hostZero4K s ptr) :
    RegionBytesSynced ptr reg s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro i hi
  rw [hdata, zeroByteArray_size] at hi
  rw [hdata, Trjitt.ArenaSlabs.zeroByteArray_get!]
  change s.mem (ptr + BitVec.ofNat 64 i) = 0#8
  by_cases c1 : i < 512
  · exact hostZeroFrom_sound h0 i (by omega) (by omega)
  by_cases c2 : i < 1024
  · exact hostZeroFrom_sound h1 i (by omega) (by omega)
  by_cases c3 : i < 1536
  · exact hostZeroFrom_sound h2 i (by omega) (by omega)
  by_cases c4 : i < 2048
  · exact hostZeroFrom_sound h3 i (by omega) (by omega)
  by_cases c5 : i < 2560
  · exact hostZeroFrom_sound h4 i (by omega) (by omega)
  by_cases c6 : i < 3072
  · exact hostZeroFrom_sound h5 i (by omega) (by omega)
  by_cases c7 : i < 3584
  · exact hostZeroFrom_sound h6 i (by omega) (by omega)
  · exact hostZeroFrom_sound h7 i (by omega) (by omega)

instance (s : ArmState) (st : PackedIrState) (n : Nat) : Decidable (Boundary s st n) := by
  unfold Boundary; infer_instance

instance (arena : NativeArena) (s : ArmState) : Decidable (CtxMetadataLoaded arena s) := by
  unfold CtxMetadataLoaded; infer_instance

/-- Every clause of `Arm64Rel` at refund 0 except the byte sync of the guest stack, for a
    guest with at most one call frame whose return address is `x30`, as one decidable
    statement. -/
def Checks (arena : NativeArena) (fixed calls : Bool) (fb x30 : BitVec 64) (s : ArmState)
    (st : PackedIrState) : Prop :=
  Boundary s st 0 ∧ CtxMetadataLoaded arena s ∧
  (st.vm.mem.rodata.data.size = arena.rodataLen ∧ st.vm.mem.rodata.writable = false ∧
   syncedBelow s arena.rodataPtr st.vm.mem.rodata.data st.vm.mem.rodata.data.size = true ∧
   st.vm.mem.stack.data.size = arena.stackLen ∧ st.vm.mem.stack.writable = arena.stackWritable ∧
   st.vm.mem.heap.data.size = arena.heapLen ∧ st.vm.mem.heap.writable = arena.heapWritable ∧
   syncedBelow s arena.heapPtr st.vm.mem.heap.data st.vm.mem.heap.data.size = true ∧
   st.vm.mem.input.data.size = arena.inputLen ∧ st.vm.mem.input.writable = arena.inputWritable ∧
   syncedBelow s arena.inputPtr st.vm.mem.input.data st.vm.mem.input.data.size = true) ∧
  (calls = true → r (.GPR xCallDepth) s = BitVec.ofNat 64 st.vm.frames.size) ∧
  r (.GPR xFrameTop) s = hostFrameTop arena fixed (st.vm.getReg 10) ∧
  r (.GPR 29#5) s = fb ∧
  r (.GPR 31#5) s = fb - BitVec.ofNat 64 (64 * st.vm.frames.size) ∧
  st.vm.frames.size ≤ 1 ∧
  (st.vm.frames.size = 0 ∨
    (read_mem_bytes 8 (frameAt { site := fun _ => x30 } fb 0) s = st.vm.frames[0]!.savedR6.toBitVec ∧
     read_mem_bytes 8 (frameAt { site := fun _ => x30 } fb 0 + 8#64) s = st.vm.frames[0]!.savedR7.toBitVec ∧
     read_mem_bytes 8 (frameAt { site := fun _ => x30 } fb 0 + 16#64) s = st.vm.frames[0]!.savedR8.toBitVec ∧
     read_mem_bytes 8 (frameAt { site := fun _ => x30 } fb 0 + 24#64) s = st.vm.frames[0]!.savedR9.toBitVec ∧
     read_mem_bytes 8 (frameAt { site := fun _ => x30 } fb 0 + 32#64) s = st.vm.frames[0]!.savedR10.toBitVec ∧
     read_mem_bytes 8 (frameAt { site := fun _ => x30 } fb 0 + 40#64) s =
       hostFrameTop arena fixed st.vm.frames[0]!.savedR10 ∧
     r (.GPR 30#5) s = x30))

instance (arena : NativeArena) (fixed calls : Bool) (fb x30 : BitVec 64) (s : ArmState)
    (st : PackedIrState) : Decidable (Checks arena fixed calls fb x30 s st) := by
  unfold Checks; infer_instance

/-- The decidable clauses and the stack sync are the relation, for any return-address map that
    sends the single frame's return pc to the live link register. -/
theorem arm64Rel_of_checks {arena : NativeArena} {fixed calls : Bool} {fb x30 : BitVec 64}
    {s : ArmState} {st : PackedIrState} (ret : Nat → BitVec 64)
    (hret : ∀ h : 0 < st.vm.frames.size, ret (st.vm.frames[0]'h).returnPc = x30)
    (hstack : RegionBytesSynced arena.stackPtr st.vm.mem.stack s)
    (h : Checks arena fixed calls fb x30 s st) : Arm64Rel arena fixed calls fb { site := ret } s st 0 := by
  obtain ⟨hb, hc, ⟨g1, g2, g3, g4, g5, g7, g8, g9, g10, g11, g12⟩, hd, ht, hfp, hsp, hle,
    hfr⟩ := h
  refine ⟨hb, hc, ⟨g1, g2, regionSynced_of g3, g4, g5, hstack, g7, g8,
    regionSynced_of g9, g10, g11, regionSynced_of g12⟩, hd, ht, hfp, hsp.trans ?_, fun j hj => ?_,
    fun j hj => ?_, fun j _ ho => (by cases ho)⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with e | e <;> rw [e] <;> rfl
  · obtain rfl : j = 0 := by omega
    rcases hfr with h0 | ⟨a6, a7, a8, a9, a10, atop, _⟩
    · omega
    · have e : st.vm.frames[0]'hj = st.vm.frames[0]! := (getElem!_pos st.vm.frames 0 hj).symm
      rw [e]
      exact ⟨a6, a7, a8, a9, a10, atop⟩
  · obtain rfl : j = 0 := by omega
    rcases hfr with h0 | ⟨_, _, _, _, _, _, hl⟩
    · omega
    · rw [ite_eq_left (by omega), show Stk.addr { site := ret } 0 = ret from rfl, hret hj]
      exact hl

/-! ## The internal-call program -/

def callEntryHost : ArmState := runSteps stepi_arm64_ext 67 (entry callBytes)
def calleeHost : ArmState := runSteps stepi_arm64_ext 84 (entry callBytes)
def calleeSt : PackedIrState := (contN callIr 4 { vm := nonVacSbpfVm0 }).getD default

/-- Return address of the call at guest pc 3: the word after its `BL`. -/
def callRet (pc : Nat) : BitVec 64 := if pc = 4 then 0x10150#64 else 0#64

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem call_checks :
    (fixedFrame4K callIr.version callIr.cfg = true ∧ callPlan.hasInternalCalls = true ∧
     (contN callIr 4 { vm := nonVacSbpfVm0 }).isSome = true ∧
     calleeSt.vm.pc = 6 ∧ calleeSt.vm.frames.size = 1 ∧ calleeSt.vm.frames[0]!.returnPc = 4 ∧
     calleeSt.vm.regs.size = 11 ∧ calleeSt.coldMidBlock = false ∧
     calleeSt.vm.mem.stack.data.size = 0) ∧
    (r .PC callEntryHost = 0x10000#64 + BitVec.ofNat 64 (4 * 67) ∧
     fetch_inst (r .PC callEntryHost) callEntryHost = some (encodeSubsImm64 xCu xCu 3#12) ∧
     Checks (witnessArena 0#64 0) true true 0x3ff40#64 0#64 callEntryHost
       { vm := nonVacSbpfVm0 }) ∧
    (r .PC calleeHost = 0x10000#64 + BitVec.ofNat 64 (4 * 93) ∧
     fetch_inst (r .PC calleeHost) calleeHost = some (encodeSubsImm64 xCu xCu 4#12) ∧
     Checks (witnessArena 0#64 0) true true 0x3ff40#64 0x10150#64 calleeHost calleeSt) := by
  decide +kernel

/-- **After the real prologue.** At the entry block header of the compiled internal-call
    program the full boundary relation holds for the entry guest state, with the frame ABI and
    call flag the plan selects and the frame base 192 bytes below the caller's stack pointer
    (`0x40000 - 192 = 0x3ff40`). -/
theorem call_entry_rel (ret : Nat → BitVec 64) :
    fixedFrame4K callIr.version callIr.cfg = true ∧ callPlan.hasInternalCalls = true ∧
    StepN arm64HostMachine 67 (entry callBytes) callEntryHost ∧
    r .PC callEntryHost = 0x10000#64 + BitVec.ofNat 64 (4 * 67) ∧
    fetch_inst (r .PC callEntryHost) callEntryHost = some (encodeSubsImm64 xCu xCu 3#12) ∧
    Arm64Rel (witnessArena 0#64 0) true true 0x3ff40#64 { site := ret } callEntryHost
      { vm := nonVacSbpfVm0 } 0 := by
  obtain ⟨⟨hfix, hcalls, _⟩, ⟨hpc, hfetch, hchk⟩, _⟩ := call_checks
  exact ⟨hfix, hcalls, stepN_arm64HostMachine_of_runSteps 67 _, hpc, hfetch,
    arm64Rel_of_checks ret (fun h => absurd h (by decide))
      (fun i hi => absurd hi (Nat.not_lt_zero i)) hchk⟩

set_option maxRecDepth 4096 in
/-- **Inside the callee.** After the caller's `callImm` the guest has one call frame, and at
    the callee's block header the host satisfies the full relation: call depth 1, the stack
    pointer one 64-byte frame below the frame base, the saved `r6..r10` and pinned frame
    pointer in that frame, both frame pointers advanced by the call stride, and the live link
    register holding the address after the caller's `BL`. -/
theorem callee_header_rel :
    contN callIr 4 { vm := nonVacSbpfVm0 } = some calleeSt ∧
    calleeSt.vm.pc = 6 ∧ calleeSt.vm.frames.size = 1 ∧ calleeSt.vm.regs.size = 11 ∧
    calleeSt.coldMidBlock = false ∧
    StepN arm64HostMachine 84 (entry callBytes) calleeHost ∧
    r .PC calleeHost = 0x10000#64 + BitVec.ofNat 64 (4 * 93) ∧
    fetch_inst (r .PC calleeHost) calleeHost = some (encodeSubsImm64 xCu xCu 4#12) ∧
    Arm64Rel (witnessArena 0#64 0) true true 0x3ff40#64 { site := callRet } calleeHost
      calleeSt 0 := by
  obtain ⟨⟨_, _, hsome, hpcg, hsize, hretpc, hregs, hcold, hstk⟩, _, ⟨hpc, hfetch, hchk⟩⟩ :=
    call_checks
  refine ⟨contN_get hsome, hpcg, hsize, hregs, hcold, stepN_arm64HostMachine_of_runSteps 84 _,
    hpc, hfetch, arm64Rel_of_checks callRet (fun h => ?_) (fun i hi => ?_) hchk⟩
  · rw [(getElem!_pos calleeSt.vm.frames 0 h).symm, hretpc]
    rfl
  · rw [hstk] at hi
    exact absurd hi (Nat.not_lt_zero i)

/-! ## The stack-loop program -/

def loopEntryHost : ArmState := runSteps stepi_arm64_ext 66 (entryWithStack loopBytes)
def loopStoredHost : ArmState := runSteps stepi_arm64_ext 82 (entryWithStack loopBytes)
def loopStoredSt : PackedIrState := (contN loopIr 9 { vm := loopVm0 }).getD default

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem loop_entry_zero_lo :
    hostZeroFrom loopEntryHost 0x60000#64 0 512 = true ∧
    hostZeroFrom loopEntryHost 0x60000#64 512 512 = true ∧
    hostZeroFrom loopEntryHost 0x60000#64 1024 512 = true ∧
    hostZeroFrom loopEntryHost 0x60000#64 1536 512 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem loop_entry_zero_hi :
    hostZeroFrom loopEntryHost 0x60000#64 2048 512 = true ∧
    hostZeroFrom loopEntryHost 0x60000#64 2560 512 = true ∧
    hostZeroFrom loopEntryHost 0x60000#64 3072 512 = true ∧
    hostZeroFrom loopEntryHost 0x60000#64 3584 512 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
/-- The eight bytes the loop body stored: host memory at `0x60ff8` against the guest stack at
    offset 4088. -/
theorem loop_stored_word :
    syncedFrom loopStoredHost 0x60000#64 loopStoredSt.vm.mem.stack.data 4088 8 = true ∧
    read_mem_bytes 8 0x60ff8#64 loopStoredHost = 5#64 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem loop_checks :
    (fixedFrame4K loopIr.version loopIr.cfg = true ∧ loopPlan.hasInternalCalls = false ∧
     (contN loopIr 9 { vm := loopVm0 }).isSome = true ∧
     loopStoredSt.vm.pc = 4 ∧ loopStoredSt.vm.getReg 0 = 5 ∧
     loopStoredSt.vm.mem.stack.data.get! 4088 = 5 ∧ loopStoredSt.vm.frames.size = 0 ∧
     loopVm0.mem.stack.data.size = 4096 ∧ loopStoredSt.vm.mem.stack.data.size = 4096) ∧
    (r .PC loopEntryHost = 0x10000#64 + BitVec.ofNat 64 (4 * 66) ∧
     fetch_inst (r .PC loopEntryHost) loopEntryHost = some (encodeSubsImm64 xCu xCu 3#12) ∧
     Checks (witnessArena 0x60000#64 4096) true false 0x3ff40#64 0#64 loopEntryHost
       { vm := loopVm0 }) ∧
    (r .PC loopStoredHost = 0x10000#64 + BitVec.ofNat 64 (4 * 73) ∧
     fetch_inst (r .PC loopStoredHost) loopStoredHost = some (encodeSubsImm64 xCu xCu 1#12) ∧
     Checks (witnessArena 0x60000#64 4096) true false 0x3ff40#64 0#64 loopStoredHost
       loopStoredSt) := by
  decide +kernel

/-- **After the real prologue, with guest memory.** At the entry block header of the compiled
    stack-loop program the full relation holds with a 4 KiB guest stack mapped at host
    `0x60000`: the region metadata, the byte sync of all 4096 bytes, and the pinned frame
    pointer at the region's host address plus the offset of `r10`, less the fixed-frame bias. -/
theorem loop_entry_rel (ret : Nat → BitVec 64) :
    fixedFrame4K loopIr.version loopIr.cfg = true ∧ loopPlan.hasInternalCalls = false ∧
    StepN arm64HostMachine 66 (entryWithStack loopBytes) loopEntryHost ∧
    r .PC loopEntryHost = 0x10000#64 + BitVec.ofNat 64 (4 * 66) ∧
    fetch_inst (r .PC loopEntryHost) loopEntryHost = some (encodeSubsImm64 xCu xCu 3#12) ∧
    Arm64Rel (witnessArena 0x60000#64 4096) true false 0x3ff40#64 { site := ret } loopEntryHost
      { vm := loopVm0 } 0 := by
  obtain ⟨⟨hfix, hcalls, _, _, _, _, _, hsz, _⟩, ⟨hpc, hfetch, hchk⟩, _⟩ := loop_checks
  obtain ⟨a0, a1, a2, a3⟩ := loop_entry_zero_lo
  obtain ⟨a4, a5, a6, a7⟩ := loop_entry_zero_hi
  have hd : loopVm0.mem.stack.data = zeroByteArray 4096 := by simp only [loopVm0]
  have hstack : RegionBytesSynced 0x60000#64 loopVm0.mem.stack loopEntryHost :=
    regionSynced_zero4K hd ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  exact ⟨hfix, hcalls, stepN_arm64HostMachine_of_runSteps 66 _, hpc, hfetch,
    arm64Rel_of_checks ret (fun h => absurd h (by decide)) hstack hchk⟩

/-- **After a store through the pinned frame pointer.** Nine guest steps in, the loop body has
    written the accumulator `5` to `[r10 - 8]`. At the next block header every clause of the
    relation other than the stack byte sync holds, and the stored word agrees: the eight host
    bytes at `0x60ff8` equal the guest stack bytes at offset 4088 and read as 5. The byte sync
    of the rest of the 4 KiB stack is not evaluated at this state. -/
theorem loop_stored_checks :
    contN loopIr 9 { vm := loopVm0 } = some loopStoredSt ∧
    loopStoredSt.vm.pc = 4 ∧ loopStoredSt.vm.getReg 0 = 5 ∧
    loopStoredSt.vm.mem.stack.data.get! 4088 = 5 ∧
    StepN arm64HostMachine 82 (entryWithStack loopBytes) loopStoredHost ∧
    r .PC loopStoredHost = 0x10000#64 + BitVec.ofNat 64 (4 * 73) ∧
    fetch_inst (r .PC loopStoredHost) loopStoredHost = some (encodeSubsImm64 xCu xCu 1#12) ∧
    Checks (witnessArena 0x60000#64 4096) true false 0x3ff40#64 0#64 loopStoredHost
      loopStoredSt ∧
    (∀ i, 4088 ≤ i → i < 4096 → loopStoredHost.mem (0x60000#64 + BitVec.ofNat 64 i) =
      (loopStoredSt.vm.mem.stack.data.get! i).toBitVec) ∧
    read_mem_bytes 8 0x60ff8#64 loopStoredHost = 5#64 := by
  obtain ⟨⟨_, _, hsome, hpcg, hr0, hbyte, _⟩, _, ⟨hpc, hfetch, hchk⟩⟩ := loop_checks
  obtain ⟨hw, hrd⟩ := loop_stored_word
  exact ⟨contN_get hsome, hpcg, hr0, hbyte, stepN_arm64HostMachine_of_runSteps 82 _, hpc,
    hfetch, hchk, fun i h1 h2 => syncedFrom_sound hw i h1 (by omega), hrd⟩

#trjitt_verify_axioms contN_get
#trjitt_verify_axioms syncedBelow_sound
#trjitt_verify_axioms regionSynced_of
#trjitt_verify_axioms syncedFrom_sound
#trjitt_verify_axioms hostZeroFrom_sound
#trjitt_verify_axioms regionSynced_zero4K
#trjitt_verify_axioms loop_entry_zero_lo
#trjitt_verify_axioms loop_entry_zero_hi
#trjitt_verify_axioms loop_stored_word
#trjitt_verify_axioms arm64Rel_of_checks
#trjitt_verify_axioms call_checks
#trjitt_verify_axioms call_entry_rel
#trjitt_verify_axioms callee_header_rel
#trjitt_verify_axioms loop_checks
#trjitt_verify_axioms loop_entry_rel
#trjitt_verify_axioms loop_stored_checks

end Trjitt.Backend.Arm64RelWitness
