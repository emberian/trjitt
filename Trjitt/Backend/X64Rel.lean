import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.X64MemCallProofs
import Trjitt.Backend.X64Adequacy
import Trjitt.Backend.GuestStep

/-!
# The x86-64 block-boundary relation

`X64Boundary` relates the meter `r15` and guest `r0..r9` in their host registers, with part of
the block's debit already taken from the meter. `X64HostInv` is the rest of what hot code
reads between two slots: the pinned frame pointer `rbp`, the host call stack from `rsp` up to the
entry frame (`FramesMapped`), the synced guest regions, the context metadata and the page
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
open Trjitt.Backend.X64Emit (heldRegs)
open Trjitt.Backend.X64Adequacy (load64 load64_congr)
open Trjitt.Backend.Arm64SliceSim (wrote charged)

/-! ## Meter and guest registers -/

/-- Guest `r0..r9` sit in their host registers and the meter holds the guest's compute units
    less `debit`: what was taken in front of the guest's slot and is not yet used, or, below 0, what is still to be taken. -/
def X64Boundary (s : ZellicX86.State) (st : PackedIrState) (debit : Int) : Prop :=
  X64SimRel st.vm s ∧ s.cpu.gpr.get x64Cu = st.vm.cu.toBitVec - BitVec.ofInt 64 debit

/-- One unit used is one less outstanding. -/
theorem cu_debit_step (cu : Int64) (n : Int) : cu.toBitVec - BitVec.ofInt 64 (n + 1) = (cu - 1).toBitVec - BitVec.ofInt 64 n := by
  rw [Int64.toBitVec_sub, BitVec.ofInt_add, BitVec.sub_sub, BitVec.add_comm]; rfl

theorem cu_debit_steps (cu : Int64) (n : Int) (c : Nat) :
    cu.toBitVec - BitVec.ofInt 64 (n + c) = (cu - Int64.ofInt c).toBitVec - BitVec.ofInt 64 n := by
  rw [Int64.toBitVec_sub, BitVec.ofInt_add, BitVec.sub_sub, BitVec.add_comm]; rfl

theorem ofInt_nat (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := BitVec.ofInt_natCast 64 n

/-- **The meter does not see how a sum is split** between the guest's units and what is outstanding. -/
theorem boundary_shift {s : ZellicX86.State} {st st' : PackedIrState} {n n' : Int} (h : X64Boundary s st n) (hr : st'.vm.regs = st.vm.regs)
    (hc : st'.vm.cu.toBitVec - BitVec.ofInt 64 n' = st.vm.cu.toBitVec - BitVec.ofInt 64 n) : X64Boundary s st' n' :=
  ⟨⟨h.1.1, by rw [hr]; exact h.1.2.1, fun i => by rw [h.1.2.2 i]; simp only [VmState.getReg, hr]⟩, h.2.trans hc.symm⟩

/-- `X64SimRel` reads only the register file. -/
theorem x64SimRel_of_regs {vm vm' : VmState} {s : ZellicX86.State} (h : X64SimRel vm s)
    (hr : vm'.regs = vm.regs) : X64SimRel vm' s := by
  refine ⟨h.1, by rw [hr]; exact h.2.1, fun i => ?_⟩
  rw [h.2.2 i]
  simp only [VmState.getReg, hr]

theorem boundaryReg {s : ZellicX86.State} {st : PackedIrState} {n : Int}
    (h : X64Boundary s st n) (i : Fin 10) :
    s.cpu.gpr.get (hostReg i) = (st.vm.getReg i.val.toUInt8).toBitVec :=
  h.1.2.2 i

/-- After a slot that wrote `dst`: the host relates to the written register file and left the
    meter alone. -/
theorem boundary_wrote {s t : ZellicX86.State} {st : PackedIrState} {n : Int} {next : Nat}
    {dst : Sbpf.Reg} {v : UInt64}
    (hrel : X64Boundary s st (n + 1)) (hsim : X64SimRel (st.vm.setReg dst v) t)
    (hcu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu) :
    X64Boundary t (wrote st dst v next) n := by
  refine ⟨x64SimRel_of_regs hsim rfl, ?_⟩
  rw [hcu, hrel.2]
  exact cu_debit_step st.vm.cu n

/-- After a slot that wrote no register. -/
theorem boundary_charged {s t : ZellicX86.State} {st : PackedIrState} {n : Int} {next : Nat}
    (hrel : X64Boundary s st (n + 1)) (hsim : X64SimRel st.vm t)
    (hcu : t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu) :
    X64Boundary t (charged st next) n := by
  refine ⟨x64SimRel_of_regs hsim rfl, ?_⟩
  rw [hcu, hrel.2]
  exact cu_debit_step st.vm.cu n

/-! ## Host state outside the boundary -/

/-- Who made the frame of an internal call: the callee's prologue, the shared stub of the `callReg`s, or the shared
    stepper, which keeps the guest return pc in the caller's header at `[rsp+16]`. -/
inductive CallKind where
  /-- The frame holds `held` registers, and the callee returns to guest slot `back`. -/
  | direct (held back : Nat)
  | indirect
  | mid
  deriving DecidableEq, Repr

/-- Bytes of host stack between the caller's `rsp` and the callee's. Uniform 112 B for all call kinds. -/
def CallKind.bytes : CallKind → Nat
  | _ => 112

/-- The registers the call pushed, in that order. -/
def CallKind.saves : CallKind → List X64Reg
  | .direct n _ => heldRegs n
  | _ => heldRegs 5

theorem heldRegs_length : ∀ n : Nat, (heldRegs n).length = min n 5
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n + 5 => (Nat.min_eq_right (Nat.le_add_left 5 n)).symm

/-- A frame that holds fewer registers holds the first ones, in the same places. -/
theorem heldRegs_get : ∀ (n i : Nat), i < n → (heldRegs n)[i]? = (heldRegs 5)[i]?
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, 0, _ => rfl
  | 2, 0, _ | 2, 1, _ => rfl
  | 3, 0, _ | 3, 1, _ | 3, 2, _ => rfl
  | 4, 0, _ | 4, 1, _ | 4, 2, _ | 4, 3, _ => rfl
  | _ + 5, _, _ => rfl
  | 1, _ + 1, h | 2, _ + 2, h | 3, _ + 3, h | 4, _ + 4, h => by omega

theorem rsp_not_held : ∀ n : Nat, Trjitt.Emit.X64Encoder.rsp ∉ heldRegs n
  | 0 | 1 | 2 | 3 | 4 => by decide
  | _ + 5 => show Trjitt.Emit.X64Encoder.rsp ∉ heldRegs 5 by decide

/-- Offset from the callee's `rsp` of the word above the saved registers (`[rsp+104]` = return IP). -/
def CallKind.top : CallKind → Nat
  | _ => 104

theorem CallKind.saves_length (k : CallKind) : k.saves.length ≤ 5 := by
  cases k with
  | direct n _ => exact Nat.le_trans (Nat.le_of_eq (heldRegs_length n)) (Nat.min_le_right _ _)
  | _ => exact Nat.le_refl 5

theorem CallKind.top_eq (k : CallKind) : (k.top = 104 ∨ k.top = 96) ∧ k.top ≤ k.bytes := by
  cases k <;> simp [CallKind.top, CallKind.bytes]

theorem CallKind.bytes_le (k : CallKind) : k.bytes ≤ 112 := by cases k <;> simp [CallKind.bytes]

theorem CallKind.le_bytes (k : CallKind) : 96 ≤ k.bytes := by cases k <;> simp [CallKind.bytes]

/-- What a call site runs once its callee returned to give the registers back: nothing, `exit` has done it. -/
def popTail : CallKind → List (List Byte)
  | _ => []

/-- Where one activation of a compiled image lives. `entryRsp` is `rsp` after the prologue.
    `ret pc x`: at host address `x` the caller goes on once a callee whose guest return pc is
    `pc` has returned and the saved registers are back. `thunk k x`: `popTail k` sits at `x`.
    Both are predicates because one slot can be emitted at several places. `caller i` is word `i`
    of what the prologue left above its frame, from `[entryRsp + 216]`: the C caller's `r15`,
    `r14`, `r13`, `r12`, `rbp`, `rbx`, and the return address. -/
structure X64Site where
  arena    : NativeArena
  bias     : Nat
  entryRsp : Addr
  caller   : Nat → BitVec 64
  ret      : Nat → Addr → Prop
  thunk    : CallKind → Addr → Prop

/-- The value of the pinned frame pointer `rbp` when guest `r10` is `r10`: the stack region's
    host pointer plus the offset of `r10` in the guest stack, less the emitter's frame bias.
    `emitX64FastFrameLoad` and the frame stores address `[rbp + x64FrameDisp bias off]`. -/
def x64HostFrameTop (arena : NativeArena) (bias : Nat) (r10 : UInt64) : BitVec 64 :=
  arena.stackPtr + (r10.toBitVec - 0x200000000#64) - BitVec.ofNat 64 bias

/-- The frame header at host address `p`.
    `ctx` (`[p+8]`) is read by the epilogue, the fault dispatcher, the syscall trampoline and
    the call sequence; `r10` (`[p+32]`) by every operand that names guest `r10`, by `frameBump`
    and by the epilogue; `depth` (`[p+40]`) by `exit` and the calls; `entry` (`[p+48]`) by the
    epilogue unwind and by callee frames reaching the window tables. -/
structure X64Header (m : ZellicX86.Memory) (p ctx : Addr) (r10 : UInt64) (depth : Nat)
    (entryRsp : Addr) : Prop where
  ctx   : load64 m (p.add 8) = ctx
  r10   : load64 m (p.add 32) = r10.toBitVec
  depth : load64 m (p.add 40) = BitVec.ofNat 64 depth
  entry : load64 m (p.add 48) = entryRsp

/-- Where the caller goes on after the callee at `p` returned (`[p+104]` for all call kinds). -/
def CallKind.resume (_k : CallKind) (m : ZellicX86.Memory) (p : Addr) : Addr :=
  load64 m (p.add 104)

/-- What host register `r` held in the caller of the guest frame `cf`: `r6..r9`, or the pinned frame pointer. -/
def savedVal (L : X64Site) (cf : CallFrame) (r : X64Reg) : BitVec 64 :=
  if r = r11 then cf.savedR6.toBitVec
  else if r = r12 then cf.savedR7.toBitVec
  else if r = r13 then cf.savedR8.toBitVec
  else if r = r14 then cf.savedR9.toBitVec
  else x64HostFrameTop L.arena L.bias cf.savedR10

/-- What a call of kind `k` left above the callee's `rsp = p` for the guest frame `cf`:
    the return IP at `[p+104]`, the registers the frame holds from `[p+96]` down, and for `.mid`, the
    guest return pc in the caller's header at `[p+128]`. What it does not hold the callee leaves alone
    (`FrameSaves.kept_of_nearly`). -/
structure X64Saved (L : X64Site) (m : ZellicX86.Memory) (k : CallKind) (p : Addr)
    (cf : CallFrame) : Prop where
  thunk : L.thunk k (load64 m (p.add 104))
  regs  : ∀ i r, k.saves[i]? = some r → load64 m (p.add (k.top - 8 * (i + 1))) = savedVal L cf r
  /-- A call out of the middle of a block goes on in the shared stepper, whatever the slot. -/
  site  : k ≠ .mid → L.ret cf.returnPc (k.resume m p)
  mid   : k = .mid → load64 m (p.add 128) = BitVec.ofNat 64 cf.returnPc
  back  : ∀ n q, k = .direct n q → q = cf.returnPc

/-- **The host call stack.** `FramesMapped L m frames p r10`: with `rsp = p` and current guest
    frame pointer `r10`, memory `m` holds the activation the prologue built at `L.entryRsp`
    and, below it, one call record per guest frame of `frames`, oldest first. Every activation
    has its own header, which keeps the frame pointer of that activation. -/
inductive FramesMapped (L : X64Site) (m : ZellicX86.Memory) :
    Array CallFrame → Addr → UInt64 → Prop
  | entry {r10 : UInt64} (h : X64Header m L.entryRsp L.arena.ctxBase r10 0 L.entryRsp) :
      FramesMapped L m #[] L.entryRsp r10
  | push {frames : Array CallFrame} {p : Addr} {cf : CallFrame} {r10 : UInt64} (k : CallKind)
      (caller : FramesMapped L m frames p cf.savedR10)
      (h : X64Header m (p - BitVec.ofNat 64 k.bytes) L.arena.ctxBase r10 (frames.size + 1)
        L.entryRsp)
      (saved : X64Saved L m k (p - BitVec.ofNat 64 k.bytes) cf) :
      FramesMapped L m (frames.push cf) (p - BitVec.ofNat 64 k.bytes) r10

theorem FramesMapped.header {L : X64Site} {m : ZellicX86.Memory} {frames : Array CallFrame}
    {p : Addr} {r10 : UInt64} (h : FramesMapped L m frames p r10) :
    X64Header m p L.arena.ctxBase r10 frames.size L.entryRsp := by
  cases h with
  | entry h => exact h
  | push k _ h _ => rw [Array.size_push]; exact h

theorem FramesMapped.nil_sp {L : X64Site} {m : ZellicX86.Memory} {frames : Array CallFrame}
    {p : Addr} {r10 : UInt64} (h : FramesMapped L m frames p r10) (h0 : frames.size = 0) :
    p = L.entryRsp := by
  cases h with
  | entry _ => rfl
  | push _ _ _ _ => rw [Array.size_push] at h0; omega

/-- The stack grew by at most 112 bytes per guest frame. -/
theorem FramesMapped.offset {L : X64Site} {m : ZellicX86.Memory} {frames : Array CallFrame}
    {p : Addr} {r10 : UInt64} (h : FramesMapped L m frames p r10) :
    ∃ o, o ≤ 112 * frames.size ∧ p = L.entryRsp - BitVec.ofNat 64 o := by
  induction h with
  | entry _ => exact ⟨0, by omega, by simp⟩
  | push k _ _ _ ih =>
    obtain ⟨o, ho, hp⟩ := ih
    have := k.bytes_le
    refine ⟨o + k.bytes, by rw [Array.size_push]; omega, ?_⟩
    rw [hp, BitVec.sub_sub, BitVec.ofNat_add]

theorem FramesMapped.offset_nat {L : X64Site} {m : ZellicX86.Memory} {frames : Array CallFrame}
    {p : Addr} {r10 : UInt64} (h : FramesMapped L m frames p r10)
    (hroom : 112 * frames.size ≤ L.entryRsp.toNat) :
    p.toNat ≤ L.entryRsp.toNat ∧ L.entryRsp.toNat ≤ p.toNat + 112 * frames.size := by
  obtain ⟨o, ho, hp⟩ := h.offset
  have hlt := L.entryRsp.isLt
  have e : p.toNat = L.entryRsp.toNat - o := by
    rw [hp, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The header reads bytes `[p+8, p+56)`. -/
theorem X64Header.congr {m m' : ZellicX86.Memory} {p ctx : Addr} {r10 : UInt64} {depth : Nat}
    {entryRsp : Addr} (h : X64Header m p ctx r10 depth entryRsp)
    (hs : ∀ i, 8 ≤ i → i < 56 → m'.readByte (p.add i) = m.readByte (p.add i)) :
    X64Header m' p ctx r10 depth entryRsp := by
  have w : ∀ o, 8 ≤ o → o + 8 ≤ 56 → load64 m' (p.add o) = load64 m (p.add o) := by
    intro o h1 h2
    refine load64_congr fun i hi => ?_
    rw [addr_add_add]
    exact hs _ (by omega) (by omega)
  exact ⟨(w _ (by omega) (by omega)).trans h.ctx, (w _ (by omega) (by omega)).trans h.r10,
    (w _ (by omega) (by omega)).trans h.depth, (w _ (by omega) (by omega)).trans h.entry⟩

/-- A call record that has all five registers at `[p+64..96]` and return IP at `[p+104]`. -/
theorem X64Saved.of_all {L : X64Site} {m : ZellicX86.Memory} {k : CallKind} {p : Addr} {cf : CallFrame} (hk : ∀ n q, k ≠ .direct n q)
    (thunk : L.thunk k (load64 m (p.add 104))) (top : load64 m (p.add 64) = x64HostFrameTop L.arena L.bias cf.savedR10)
    (r9 : load64 m (p.add 72) = cf.savedR9.toBitVec) (r8 : load64 m (p.add 80) = cf.savedR8.toBitVec)
    (r7 : load64 m (p.add 88) = cf.savedR7.toBitVec) (r6 : load64 m (p.add 96) = cf.savedR6.toBitVec)
    (site : k ≠ .mid → L.ret cf.returnPc (k.resume m p)) (mid : k = .mid → load64 m (p.add 128) = BitVec.ofNat 64 cf.returnPc) :
    X64Saved L m k p cf := by
  refine ⟨thunk, fun i r h => ?_, site, mid, fun n q e => absurd e (hk n q)⟩
  have e1 : k.saves = [r11, r12, r13, r14, rbp] ∧ k.top = 104 := by
    cases k with
    | direct n q => exact absurd rfl (hk n q)
    | _ => exact ⟨rfl, rfl⟩
  rw [e1.1] at h
  rw [e1.2]
  match i, h with
  | 0, h => injection h with h; subst h; exact r6
  | 1, h => injection h with h; subst h; exact r7
  | 2, h => injection h with h; subst h; exact r8
  | 3, h => injection h with h; subst h; exact r9
  | 4, h => injection h with h; subst h; exact top
  | n + 5, h => exact nomatch h

/-- The call record reads words of `[p+40, p+136)`. -/
theorem X64Saved.of_words {L : X64Site} {m m' : ZellicX86.Memory} {k : CallKind} {p : Addr}
    {cf : CallFrame} (h : X64Saved L m k p cf) (_w0 : load64 m' p = load64 m p)
    (w : ∀ o, 40 ≤ o → o + 8 ≤ 136 → load64 m' (p.add o) = load64 m (p.add o)) : X64Saved L m' k p cf := by
  have h104 : load64 m' (p.add 104) = load64 m (p.add 104) := w 104 (by omega) (by omega)
  have hres : k.resume m' p = k.resume m p := h104
  refine ⟨by rw [h104]; exact h.thunk, fun i r hr => ?_, by rw [hres]; exact h.site,
    fun hm => (w _ (by omega) (by omega)).trans (h.mid hm), h.back⟩
  have h1 := k.saves_length
  have h2 := (List.getElem?_eq_some_iff.mp hr).1
  have h3 := k.top_eq.1
  exact (w _ (by omega) (by omega)).trans (h.regs i r hr)

/-- The call record reads bytes `[p, p+136)`. -/
theorem X64Saved.congr {L : X64Site} {m m' : ZellicX86.Memory} {k : CallKind} {p : Addr}
    {cf : CallFrame} (h : X64Saved L m k p cf)
    (hs : ∀ i, i < 136 → m'.readByte (p.add i) = m.readByte (p.add i)) :
    X64Saved L m' k p cf := by
  have w : ∀ o, o + 8 ≤ 136 → load64 m' (p.add o) = load64 m (p.add o) := by
    intro o h2
    refine load64_congr fun i hi => ?_
    rw [addr_add_add]
    exact hs _ (by omega)
  have w0 := w 0 (by omega)
  rw [addr_add_zero] at w0
  exact h.of_words w0 fun o _ ho => w o ho

/-- `FramesMapped` depends only on the bytes from the current `rsp` to the end of the entry
    header. -/
theorem FramesMapped.congr {L : X64Site} {m m' : ZellicX86.Memory} {frames : Array CallFrame}
    {p : Addr} {r10 : UInt64} (h : FramesMapped L m frames p r10)
    (hroom : 112 * frames.size ≤ L.entryRsp.toNat) (htop : L.entryRsp.toNat + 56 ≤ 2 ^ 64)
    (hs : ∀ x : Addr, p.toNat ≤ x.toNat → x.toNat < L.entryRsp.toNat + 56 →
      m'.readByte x = m.readByte x) : FramesMapped L m' frames p r10 := by
  have at_ : ∀ (q : Addr) (i : Nat), q.toNat + i < 2 ^ 64 → (q.add i).toNat = q.toNat + i := by
    intro q i hq
    rw [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt hq]
  induction h with
  | entry h =>
    exact .entry (h.congr fun i _ hi => hs _ (by rw [at_ _ _ (by omega)]; omega)
      (by rw [at_ _ _ (by omega)]; omega))
  | @push frames p cf r10 k caller h saved ih =>
    rw [Array.size_push] at hroom
    obtain ⟨b1, b2⟩ := caller.offset_nat (by omega)
    have hk := k.bytes_le
    have hk' := k.le_bytes
    have e : (p - BitVec.ofNat 64 k.bytes).toNat = p.toNat - k.bytes := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e] at hs
    refine .push k (ih (by omega) fun x h1 h2 => hs x (by omega) h2)
      (h.congr fun i _ hi => hs _ ?_ ?_) (saved.congr fun i hi => hs _ ?_ ?_) <;>
      rw [at_ _ _ (by omega), e] <;> omega

/-- The host may move or resize any guest region except the stack: the records of outer frames
    keep the pinned frame pointer computed from the stack's host address. -/
theorem FramesMapped.rearena {L : X64Site} {A : NativeArena} {m : ZellicX86.Memory}
    {frames : Array CallFrame} {p : Addr} {r10 : UInt64} (h : FramesMapped L m frames p r10)
    (hctx : A.ctxBase = L.arena.ctxBase) (hst : A.stackPtr = L.arena.stackPtr) :
    FramesMapped { L with arena := A } m frames p r10 := by
  induction h with
  | entry h => exact .entry (hctx ▸ h)
  | push k _ h saved ih =>
    refine .push k ih (hctx ▸ h) ⟨saved.thunk, fun i r hr => (saved.regs i r hr).trans ?_, saved.site, saved.mid, saved.back⟩
    simp only [savedVal, x64HostFrameTop, hst]

/-- The region pointers and lengths of `TrjittNativeCtx` (`+0x68..+0xA0`) and its store views
    (`+0xC8..+0xF0`), read by the address-translation helpers and the window-table refresh.
    How far the store views go is the host's business (`HostLayout.opened`). -/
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
  heapWptr  : load64 s.proc.mm.mem (arena.ctxBase.add 0xD8) = arena.heapPtr
  inputWptr : load64 s.proc.mm.mem (arena.ctxBase.add 0xE8) = arena.inputPtr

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
    guest memory `mem`, call stack `frames` and frame pointer `r10`. -/
structure X64HostInv (feat : Features) (L : X64Site) (mem : GuestMem) (frames : Array CallFrame)
    (r10 : UInt64) (s : ZellicX86.State) : Prop where
  top     : s.cpu.gpr.get x64FrameTop = x64HostFrameTop L.arena L.bias r10
  frames  : FramesMapped L s.proc.mm.mem frames (s.cpu.gpr.get rsp) r10
  gmem    : X86GuestMemMapped L.arena mem s.proc.mm.mem
  ctx     : X64CtxMeta L.arena s
  perms   : X64Perms feat L.arena s
  proc    : X64ProcInv s

/-- The header of the current activation, addressed from `rsp`, at every call depth. -/
theorem X64HostInv.header {feat : Features} {L : X64Site} {mem : GuestMem}
    {frames : Array CallFrame} {r10 : UInt64} {s : ZellicX86.State}
    (h : X64HostInv feat L mem frames r10 s) :
    X64Header s.proc.mm.mem (s.cpu.gpr.get rsp) L.arena.ctxBase r10 frames.size L.entryRsp :=
  h.frames.header

/-- Host registers a register-only slot may clobber: the registers of guest `r0..r9`, the
    meter `r15`, `rax`, `rcx`, `rdx` and the flags. `rsp` and `rbp` lie outside it. -/
def hotMask : UInt32 := 0x8000FFCF

theorem hotMask_spares_rsp : ((hotMask &&& regBit rsp.val) == 0) = true := by decide
theorem hotMask_spares_rbp : ((hotMask &&& regBit rbp.val) == 0) = true := by decide

theorem load64_of_frame {feat : Features} {zones : ZoneMap} {m : UInt32} {s t : ZellicX86.State}
    (hf : X64Frame feat zones m 0 s t) (a : Addr) :
    load64 t.proc.mm.mem a = load64 s.proc.mm.mem a :=
  load64_congr (fun _ _ => hf.mem _ (by simp))

/-- A step that writes no memory keeps the host call stack. -/
theorem FramesMapped.of_frame {feat : Features} {zones : ZoneMap} {m : UInt32}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m 0 s t) {L : X64Site}
    {frames : Array CallFrame} {p : Addr} {r10 : UInt64}
    (h : FramesMapped L s.proc.mm.mem frames p r10) :
    FramesMapped L t.proc.mm.mem frames p r10 := by
  have w : ∀ i (x : Addr), t.proc.mm.mem.readByte (x.add i) = s.proc.mm.mem.readByte (x.add i) :=
    fun _ _ => hf.mem _ (by simp)
  induction h with
  | entry h => exact .entry (h.congr fun i _ _ => w i _)
  | push k _ h saved ih => exact .push k ih (h.congr fun i _ _ => w i _) (saved.congr fun i _ => w i _)

theorem X64CtxMeta.of_frame {feat : Features} {zones : ZoneMap} {m : UInt32}
    {s t : ZellicX86.State} (hf : X64Frame feat zones m 0 s t) {arena : NativeArena}
    (h : X64CtxMeta arena s) : X64CtxMeta arena t :=
  ⟨(load64_of_frame hf _).trans h.rodataPtr, (load64_of_frame hf _).trans h.rodataLen,
    (load64_of_frame hf _).trans h.stackPtr, (load64_of_frame hf _).trans h.stackLen,
    (load64_of_frame hf _).trans h.heapPtr, (load64_of_frame hf _).trans h.heapLen,
    (load64_of_frame hf _).trans h.inputPtr, (load64_of_frame hf _).trans h.inputLen,
    (load64_of_frame hf _).trans h.stackWptr, (load64_of_frame hf _).trans h.heapWptr, (load64_of_frame hf _).trans h.inputWptr⟩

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
  ⟨(hf.gpr Trjitt.Emit.X64Encoder.rbp hotMask_spares_rbp).trans h.top,
    by rw [hf.gpr Trjitt.Emit.X64Encoder.rsp hotMask_spares_rsp]; exact h.frames.of_frame hf,
    guestMemMapped_of_frame hf h.gmem, h.ctx.of_frame hf, h.perms.of_frame hf,
    h.proc.of_frame hf⟩

/-- The invariant as a predicate on a guest and a host state. -/
def Inv (feat : Features) (L : X64Site) : PackedIrState → ZellicX86.State → Prop :=
  fun st s => X64HostInv feat L st.vm.mem st.vm.frames (st.vm.getReg 10) s

/-- The full block-boundary relation with `n` units of the block debit still to consume. -/
def X64Rel (feat : Features) (L : X64Site) (s : ZellicX86.State) (st : PackedIrState)
    (n : Int) : Prop :=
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
  { arena := demoArena, bias := 0, entryRsp := 0x400000#64, caller := fun _ => 0, ret := fun _ _ => True, thunk := fun _ _ => True }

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
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, .entry ⟨?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, demo_perms, demo_procInv⟩⟩
  any_goals decide +kernel
  · refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩ <;>
      exact fun i hi => absurd hi (Nat.not_lt_zero i)

#trjitt_verify_axioms x64SimRel_of_regs
#trjitt_verify_axioms boundary_wrote
#trjitt_verify_axioms boundary_charged
#trjitt_verify_axioms load64_of_frame
#trjitt_verify_axioms guestMemMapped_of_frame
#trjitt_verify_axioms FramesMapped.offset_nat
#trjitt_verify_axioms FramesMapped.congr
#trjitt_verify_axioms FramesMapped.rearena
#trjitt_verify_axioms X64HostInv.header
#trjitt_verify_axioms X64HostInv.of_frame
#trjitt_verify_axioms inv_of_frame
#trjitt_verify_axioms demo_perms
#trjitt_verify_axioms X64ProcInv.of_frame
#trjitt_verify_axioms loadImage_noAlias
#trjitt_verify_axioms x64Rel_inhabited

end Trjitt.Backend.X64Rel
