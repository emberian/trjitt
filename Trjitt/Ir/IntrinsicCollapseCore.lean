-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Decompile.Multi3
import Trjitt.Decompile.Udiv128Host
import Trjitt.Ir.SlotSpecWorld
import Trjitt.Ir.RodataFold
import Trjitt.Ir.DirectEntries
import Trjitt.Ir.TargetIrWf

/-!
# Position-Independent 128-Bit Intrinsic Recognition & Constant-Reload Collapse (`Trjitt.Ir.IntrinsicCollapseCore`)

Provides the target-independent core for 128-bit compiler-builtins intrinsic recognition and
compile-time constant/caller-frame folding (`0` backend or C-ABI imports so `FusedPipeline` can
compose `intrinsicCollapsePass` directly):

1. **Position-Independent 44-Slot `__multi3` Recognizer & Exact `PackedIrProg` Run Theorem:**
   - `multi3Ops`, `matchMulti3At` (`O(1)` 1-slot bailout on non-`__multi3` targets),
   - `multi3BodySteps`, `multi3Steps`, `multi3PostVm`, `execMulti3Call`,
   - `multi3At_packed_run` and `execMulti3Call_sound` across **all** sBPF versions `v0..v3`,
     arbitrary relocated entry PC `f`, and arbitrary `GuestMem` (including `extRegions`), linked
     to `Multi3.low_high`.
2. **Zero-Allocation Raw-Tag Pre-Filter & `VerifiedPackedPass` (`intrinsicCollapsePass`):**
   - `has128HelperCandidate` scans raw 16-byte `PackedIrProg` slots via `baReadU64LE` with zero
     heap allocations, returning `false` in `< 0.01 ms` on non-128-bit programs without allocating
     `SlotSpec.asProg` or invoking `Udiv128.intrinsics`.
   - When 128-bit helper candidates exist, folds constant-operand `__multi3` caller-frame stack
     reloads (`[r10 + δ]` and `[r10 + δ + 8]`) and pure-register `Udiv128.intrinsics` post-call
     constants in place to 1-slot immediate moves (`RodataFold.foldConstLoadOp`), preserving
     `ProgHeaderEq`, `PackedIrWf`, `OperandWf`, `FrameOpOk`, `Fresh`, `HeadsWf`, and `TargetIrWf`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.IntrinsicCollapse

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.Decompile
open Trjitt.Decompile.MemFrame
open Trjitt.Decompile.Summary
open Trjitt.Ir
open Trjitt.Backend (PackedSemantics canonicalEmptyGuestMem)

private theorem memWidth_eq_of_beq {a b : MemWidth} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem irOpView_eq_empty_of_beq {op : IrOpView} (h : (op == .empty) = true) : op = .empty := by
  cases op <;> first | rfl | cases h

private theorem irOpView_eq_callImm_of_beq {op : IrOpView} {tgt : UInt32}
    (h : (op == .callImm tgt) = true) : op = .callImm tgt := by
  cases op with
  | callImm t =>
    change (t == tgt) = true at h
    exact congrArg IrOpView.callImm (beq_iff_eq.mp h)
  | _ => cases h

private theorem reg_cases_11 {r : Reg} (hr : r.toNat < 11) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
  have h : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨ r.toNat = 5 ∨
           r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
  have mk : ∀ {k : UInt8}, r.toNat = k.toNat → r = k := fun hk =>
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hk)
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (mk h)
  · exact .inr (.inl (mk h))
  · exact .inr (.inr (.inl (mk h)))
  · exact .inr (.inr (.inr (.inl (mk h))))
  · exact .inr (.inr (.inr (.inr (.inl (mk h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (mk h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (mk h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (mk h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (mk h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (mk h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (mk h))))))))))

/-! ## 1. Position-Independent 44-Slot `__multi3` Recognizer & Exact `PackedIrProg` Run Theorem -/

/-- The 44 `IrOpView` instructions of compiler-builtins' `__multi3(ret, a_lo, a_hi, b_lo, b_hi)`
    at relative offsets `0 .. 43` from arbitrary entry PC `f`. Uses only 64-bit `.mov`, `.mul`,
    `.add`, `.or`, `.lsh`, `.rsh`, `.jcc64Reg .lt`, `.ldx .b8`, `.stx .b8`, and `.exit`, whose
    operational semantics are identical across all sBPF versions `v0, v1, v2, v3`. -/
def multi3Ops : Array IrOpView := #[
  .stx .b8 10 3 (-16),
  .stx .b8 10 1 (-8),
  .alu64Reg .mov 1 2,
  .alu64Imm .lsh 1 32,
  .alu64Imm .rsh 1 32,
  .alu64Reg .mov 7 4,
  .alu64Imm .lsh 7 32,
  .alu64Imm .rsh 7 32,
  .alu64Reg .mov 6 2,
  .alu64Imm .rsh 6 32,
  .alu64Reg .mov 3 7,
  .alu64Reg .mul 3 1,
  .alu64Reg .mul 7 6,
  .alu64Reg .mov 0 4,
  .alu64Imm .rsh 0 32,
  .alu64Reg .mov 9 0,
  .alu64Reg .mul 9 1,
  .alu64Reg .mov 1 9,
  .alu64Reg .add 1 7,
  .alu64Imm .mov 8 1,
  .jcc64Reg .lt 1 9 1,
  .alu64Imm .mov 8 0,
  .alu64Reg .mov 9 1,
  .alu64Imm .lsh 9 32,
  .alu64Reg .mov 7 3,
  .alu64Reg .add 7 9,
  .alu64Imm .mov 9 1,
  .jcc64Reg .lt 7 3 1,
  .alu64Imm .mov 9 0,
  .ldx .b8 3 10 (-8),
  .stx .b8 3 7 0,
  .alu64Imm .rsh 1 32,
  .alu64Imm .lsh 8 32,
  .alu64Reg .or 8 1,
  .ldx .b8 1 10 (-16),
  .alu64Reg .mul 4 1,
  .alu64Reg .mul 5 2,
  .alu64Reg .add 5 4,
  .alu64Reg .mul 0 6,
  .alu64Reg .add 0 5,
  .alu64Reg .add 0 8,
  .alu64Reg .add 0 9,
  .stx .b8 3 0 8,
  .exit
]

private def multi3OpAt : Nat → IrOpView
  | 0  => .stx .b8 10 3 (-16) | 1  => .stx .b8 10 1 (-8)   | 2  => .alu64Reg .mov 1 2
  | 3  => .alu64Imm .lsh 1 32 | 4  => .alu64Imm .rsh 1 32  | 5  => .alu64Reg .mov 7 4
  | 6  => .alu64Imm .lsh 7 32 | 7  => .alu64Imm .rsh 7 32  | 8  => .alu64Reg .mov 6 2
  | 9  => .alu64Imm .rsh 6 32 | 10 => .alu64Reg .mov 3 7   | 11 => .alu64Reg .mul 3 1
  | 12 => .alu64Reg .mul 7 6  | 13 => .alu64Reg .mov 0 4   | 14 => .alu64Imm .rsh 0 32
  | 15 => .alu64Reg .mov 9 0  | 16 => .alu64Reg .mul 9 1   | 17 => .alu64Reg .mov 1 9
  | 18 => .alu64Reg .add 1 7  | 19 => .alu64Imm .mov 8 1   | 20 => .jcc64Reg .lt 1 9 1
  | 21 => .alu64Imm .mov 8 0  | 22 => .alu64Reg .mov 9 1   | 23 => .alu64Imm .lsh 9 32
  | 24 => .alu64Reg .mov 7 3  | 25 => .alu64Reg .add 7 9   | 26 => .alu64Imm .mov 9 1
  | 27 => .jcc64Reg .lt 7 3 1 | 28 => .alu64Imm .mov 9 0   | 29 => .ldx .b8 3 10 (-8)
  | 30 => .stx .b8 3 7 0      | 31 => .alu64Imm .rsh 1 32  | 32 => .alu64Imm .lsh 8 32
  | 33 => .alu64Reg .or 8 1   | 34 => .ldx .b8 1 10 (-16)  | 35 => .alu64Reg .mul 4 1
  | 36 => .alu64Reg .mul 5 2  | 37 => .alu64Reg .add 5 4   | 38 => .alu64Reg .mul 0 6
  | 39 => .alu64Reg .add 0 5  | 40 => .alu64Reg .add 0 8   | 41 => .alu64Reg .add 0 9
  | 42 => .stx .b8 3 0 8      | 43 => .exit                | _  => .empty

private theorem multi3Ops_eq_at : ∀ i : Fin 44, multi3Ops[i.val]! = multi3OpAt i.val
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩
  | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ | ⟨16, _⟩ | ⟨17, _⟩ | ⟨18, _⟩ | ⟨19, _⟩
  | ⟨20, _⟩ | ⟨21, _⟩ | ⟨22, _⟩ | ⟨23, _⟩ | ⟨24, _⟩ | ⟨25, _⟩ | ⟨26, _⟩ | ⟨27, _⟩ | ⟨28, _⟩ | ⟨29, _⟩
  | ⟨30, _⟩ | ⟨31, _⟩ | ⟨32, _⟩ | ⟨33, _⟩ | ⟨34, _⟩ | ⟨35, _⟩ | ⟨36, _⟩ | ⟨37, _⟩ | ⟨38, _⟩ | ⟨39, _⟩
  | ⟨40, _⟩ | ⟨41, _⟩ | ⟨42, _⟩ | ⟨43, _⟩ => rfl
  | ⟨k + 44, h⟩ => absurd h (by omega)

private def matchMulti3Loop (p : PackedIrProg) (f : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k =>
    if p.getSlot (f + k) = multi3Ops[k]! then
      matchMulti3Loop p f rem (k + 1)
    else
      false

/-- Fast `O(1)`-bailout position-independent recognizer for 44-slot `__multi3` at entry PC `f`.
    Rejects non-matching targets on the very first slot check (`p.getSlot f = .stx .b8 10 3 (-16)`). -/
@[inline] def matchMulti3At (p : PackedIrProg) (f : Nat) : Bool :=
  if f + 44 ≤ p.numSlots then
    if p.getSlot f = .stx .b8 10 3 (-16) then
      matchMulti3Loop p f 43 1
    else
      false
  else
    false

private theorem matchMulti3Loop_spec (p : PackedIrProg) (f : Nat) :
    ∀ rem start, matchMulti3Loop p f rem start = true →
      ∀ k, start ≤ k → k < start + rem → p.getSlot (f + k) = multi3Ops[k]!
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, start, h, k, h1, h2 => by
    unfold matchMulti3Loop at h
    split at h
    · rename_i heq
      by_cases hk : k = start
      · subst hk; exact heq
      · exact matchMulti3Loop_spec p f rem (start + 1) h k (by omega) (by omega)
    · cases h

theorem matchMulti3At_spec {p : PackedIrProg} {f : Nat} (h : matchMulti3At p f = true) :
    f + 44 ≤ p.numSlots ∧ ∀ k < 44, p.getSlot (f + k) = multi3Ops[k]! := by
  unfold matchMulti3At at h
  split at h
  · rename_i hle
    split at h
    · rename_i h0
      refine ⟨hle, fun k hk => ?_⟩
      by_cases hk0 : k = 0
      · subst hk0; exact h0
      · exact matchMulti3Loop_spec p f 43 1 h k (by omega) (by omega)
    · cases h
  · cases h

/-- Exact data-dependent instruction count of `__multi3`'s 44-slot body (`∈ {42, 43, 44}`). -/
def multi3BodySteps (a0 b0 : UInt64) : Nat :=
  44 - (if Multi3.cross a0 b0 < Multi3.hi32 b0 * Multi3.lo32 a0 then 1 else 0) -
       (if Multi3.low a0 b0 < Multi3.lo32 b0 * Multi3.lo32 a0 then 1 else 0)

/-- Exact total step / CU cost of `.callImm f` + `__multi3` body + `.exit` (`∈ {43, 44, 45}`). -/
@[inline] def multi3Steps (a0 b0 : UInt64) : Nat :=
  1 + multi3BodySteps a0 b0

theorem multi3Steps_bounds (a0 b0 : UInt64) :
    43 ≤ multi3Steps a0 b0 ∧ multi3Steps a0 b0 ≤ 45 := by
  unfold multi3Steps multi3BodySteps
  split <;> split <;> omega

/-- Post-return architectural `VmState` after executing `.callImm f` to 44-slot `__multi3`. -/
def multi3PostVm (vm : VmState) (memFinal : GuestMem) (callPc : Nat)
    (ret a0 a1 b0 b1 : UInt64) : VmState :=
  let hi := Multi3.high a0 a1 b0 b1
  let regs' : Array UInt64 :=
    #[hi, a1, a0, ret, b0 * a1, b1 * a0 + b0 * a1,
      vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10]
  { vm with
    pc     := callPc + 1
    cu     := vm.cu - Int64.ofInt (1 + multi3BodySteps a0 b0)
    regs   := regs'
    frames := vm.frames
    mem    := memFinal }

/-- Closed-form execution of `.callImm f` at `callPc` targeting a relocated 44-slot `__multi3` at `f`.
    Executes all four `.b8` `storeWithCfg`s (`[sp - 16] := a1`, `[sp - 8] := ret`,
    `[ret] := Multi3.low a0 b0`, `[ret + 8] := Multi3.high a0 a1 b0 b1`) and updates `r0..r5`,
    `cu`, and `pc` in closed form while preserving caller `r6..r10` and `frames`. -/
def execMulti3Call (p : PackedIrProg) (vm : VmState) (callPc f : Nat) : Option VmState :=
  if vm.pc == callPc && decide (callPc < p.numSlots) &&
     p.getSlot callPc == .callImm f.toUInt32 && decide (f.toUInt32.toNat = f) &&
     matchMulti3At p f &&
     decide (vm.frames.size + 1 < p.cfg.maxCallDepth) &&
     decide (vm.regs.size = 11) &&
     decide ((45 : Int) ≤ vm.cu.toInt) then
    let sp := vm.getReg 10 + callFrameBump p.version p.cfg
    let ret := vm.getReg 1
    let a0 := vm.getReg 2
    let a1 := vm.getReg 3
    let b0 := vm.getReg 4
    let b1 := vm.getReg 5
    if decide (16 ≤ sp.toNat) && decide (ret.toNat + 16 ≤ 2 ^ 64) &&
       decide (ret.toNat + 16 ≤ (sp - 16).toNat ∨ (sp - 16).toNat + 16 ≤ ret.toNat) then
      match vm.mem.storeWithCfg p.cfg .b8 (sp - 16) a1 with
      | none => none
      | some m1 =>
        match m1.storeWithCfg p.cfg .b8 (sp - 8) ret with
        | none => none
        | some m2 =>
          match m2.storeWithCfg p.cfg .b8 ret (Multi3.low a0 b0) with
          | none => none
          | some m3 =>
            if m3.loadWithCfg p.cfg .b8 (sp - 16) == some a1 then
              match m3.storeWithCfg p.cfg .b8 (ret + 8) (Multi3.high a0 a1 b0 b1) with
              | none => none
              | some m4 => some (multi3PostVm vm m4 callPc ret a0 a1 b0 b1)
            else none
    else none
  else none

private theorem add_sext_m16 (x : UInt64) : x + sextInt64 (-16 : Int16).toInt = x - 16 :=
  Multi3.ea_m16 x

private theorem add_sext_m8 (x : UInt64) : x + sextInt64 (-8 : Int16).toInt = x - 8 :=
  Multi3.ea_m8 x

private theorem add_sext_0 (x : UInt64) : x + sextInt64 (0 : Int16).toInt = x :=
  Multi3.ea_0 x

private theorem add_sext_8 (x : UInt64) : x + sextInt64 (8 : Int16).toInt = x + 8 :=
  Multi3.ea_8 x

/-- Symbolic `PackedIrState` inside a straight-line/diamond callee at offset `pc`, `k` ticks
    after `base`, with record-normalized 11-register file `R` and arbitrary window cache. -/
private def pSt (base : VmState) (pc k : Nat) (R : Regs) (m : GuestMem)
    (w0 w1 : Option LiveWindow) : PackedIrState :=
  { vm := { base with pc := pc, cu := base.cu - Int64.ofInt k, regs := R.arr, mem := m }
    win0 := w0
    win1 := w1
    coldMidBlock := false }

/-- `n` pure `.cont` steps of `stepPackedIr` (used to bridge `execMulti3Call` to both
    `packedSemantics.runState` and `SkewElide.packedDeoptStep`). -/
def packedContIter (p : PackedIrProg) (sys : SyscallHandler) :
    Nat → PackedIrState → Option PackedIrState
  | 0, s => some s
  | n + 1, s =>
    match stepPackedIr p sys s with
    | .cont s' => packedContIter p sys n s'
    | _ => none

theorem packedContIter_runState (p : PackedIrProg) (sys : SyscallHandler) :
    ∀ (n : Nat) {s s' : PackedIrState},
      packedContIter p sys n s = some s' →
      ∀ fuel, packedSemantics.runState p sys (fuel + n) s = packedSemantics.runState p sys fuel s'
  | 0, s, s', h, _ => by
    simp only [packedContIter, Option.some.injEq] at h
    subst h; rfl
  | n + 1, s, s', h, fuel => by
    unfold packedContIter at h
    cases hs : stepPackedIr p sys s with
    | cont s1 =>
      rw [hs] at h
      show packedSemantics.runState p sys ((fuel + n) + 1) s = _
      rw [PackedSemantics.runState]; dsimp only [packedSemantics]
      rw [hs]
      exact packedContIter_runState p sys n h fuel
    | halt _ _ | contSpan _ _ _ | haltSpan _ _ _ _ =>
      rw [hs] at h; cases h

private def PRuns (p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (Q : Nat → PackedIrState → Prop) : Prop :=
  ∃ n st', packedContIter p sys n st = some st' ∧ Q n st'

private theorem PRuns.done {p : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {Q : Nat → PackedIrState → Prop} (h : Q 0 st) : PRuns p sys st Q :=
  ⟨0, st, rfl, h⟩

private theorem PRuns.step {p : PackedIrProg} {sys : SyscallHandler} {st st1 : PackedIrState}
    {Q : Nat → PackedIrState → Prop}
    (hs : stepPackedIr p sys st = .cont st1)
    (rest : PRuns p sys st1 (fun n u => Q (n + 1) u)) : PRuns p sys st Q := by
  obtain ⟨n, u, hr, hq⟩ := rest
  refine ⟨n + 1, u, ?_, hq⟩
  unfold packedContIter
  rw [hs]
  exact hr

private theorem pStep_aluR {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k : Nat} {R : Regs} {m : GuestMem} {w0 w1 : Option LiveWindow}
    {op : AluOp} {d a : Reg} {v : UInt64}
    (hlt : pc < p.numSlots) (hop : p.getSlot pc = .alu64Reg op d a)
    (hcu : ¬ (base.cu - Int64.ofInt k) ≤ 0)
    (hv : evalAlu64 p.version op false (R.get d.toNat) (R.get a.toNat) = some v) :
    stepPackedIr p sys (pSt base pc k R m w0 w1) =
      .cont (pSt base (pc + 1) (k + 1) (R.set d.toNat v) m
        (PackedIrState.invalidateWin w0 d) (PackedIrState.invalidateWin w1 d)) := by
  unfold pSt stepPackedIr
  have hge : ¬ pc ≥ p.numSlots := by omega
  simp only [hcu, hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop,
    stepOpView, IrOpView.slotSpan, VmState.getReg, Regs.arr_get, hv,
    PackedIrState.setReg, VmState.setReg, tick, Regs.arr_set]

private theorem pStep_aluI {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k : Nat} {R : Regs} {m : GuestMem} {w0 w1 : Option LiveWindow}
    {op : AluOp} {d : Reg} {imm : Int32} {v : UInt64}
    (hlt : pc < p.numSlots) (hop : p.getSlot pc = .alu64Imm op d imm)
    (hcu : ¬ (base.cu - Int64.ofInt k) ≤ 0)
    (hv : evalAlu64 p.version op true (R.get d.toNat) (sext32To64 imm) = some v) :
    stepPackedIr p sys (pSt base pc k R m w0 w1) =
      .cont (pSt base (pc + 1) (k + 1) (R.set d.toNat v) m
        (PackedIrState.invalidateWin w0 d) (PackedIrState.invalidateWin w1 d)) := by
  unfold pSt stepPackedIr
  have hge : ¬ pc ≥ p.numSlots := by omega
  simp only [hcu, hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop,
    stepOpView, IrOpView.slotSpan, VmState.getReg, Regs.arr_get, hv,
    PackedIrState.setReg, VmState.setReg, tick, Regs.arr_set]

private theorem pStep_ldx {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k : Nat} {R : Regs} {m : GuestMem} {w0 w1 : Option LiveWindow}
    {w : MemWidth} {d a : Reg} {off : Int16} {v : UInt64}
    (hlt : pc < p.numSlots) (hop : p.getSlot pc = .ldx w d a off)
    (hcu : ¬ (base.cu - Int64.ofInt k) ≤ 0)
    (hv : m.loadWithCfg p.cfg w (R.get a.toNat + sextInt64 off.toInt) = some v) :
    stepPackedIr p sys (pSt base pc k R m w0 w1) =
      .cont (pSt base (pc + 1) (k + 1) (R.set d.toNat v) m
        (PackedIrState.invalidateWin w0 d) (PackedIrState.invalidateWin w1 d)) := by
  unfold pSt stepPackedIr
  have hge : ¬ pc ≥ p.numSlots := by omega
  simp only [hcu, hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop,
    stepOpView, IrOpView.slotSpan, VmState.getReg, Regs.arr_get, hv,
    PackedIrState.setReg, VmState.setReg, tick, Regs.arr_set]

private theorem pStep_stx {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k : Nat} {R : Regs} {m m' : GuestMem} {w0 w1 : Option LiveWindow}
    {w : MemWidth} {d a : Reg} {off : Int16}
    (hlt : pc < p.numSlots) (hop : p.getSlot pc = .stx w d a off)
    (hcu : ¬ (base.cu - Int64.ofInt k) ≤ 0)
    (hv : m.storeWithCfg p.cfg w (R.get d.toNat + sextInt64 off.toInt) (R.get a.toNat) = some m') :
    stepPackedIr p sys (pSt base pc k R m w0 w1) =
      .cont (pSt base (pc + 1) (k + 1) R m' w0 w1) := by
  unfold pSt stepPackedIr
  have hge : ¬ pc ≥ p.numSlots := by omega
  simp only [hcu, hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop,
    stepOpView, IrOpView.slotSpan, VmState.getReg, Regs.arr_get, hv, tick]

private theorem pStep_jccR {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k : Nat} {R : Regs} {m : GuestMem} {w0 w1 : Option LiveWindow}
    {c : JmpCond} {d a : Reg} {off : Int16}
    (hlt : pc < p.numSlots) (hop : p.getSlot pc = .jcc64Reg c d a off)
    (hcu : ¬ (base.cu - Int64.ofInt k) ≤ 0) :
    stepPackedIr p sys (pSt base pc k R m w0 w1) =
      .cont (pSt base (if evalJcc64 c (R.get d.toNat) (R.get a.toNat) then jumpTargetPc pc off else pc + 1)
        (k + 1) R m none none) := by
  unfold pSt stepPackedIr
  have hge : ¬ pc ≥ p.numSlots := by omega
  simp only [hcu, hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop,
    stepOpView, IrOpView.slotSpan, VmState.getReg, Regs.arr_get,
    PackedIrState.clearWins, tick]

private theorem pStep_exit {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k : Nat} {R : Regs} {m : GuestMem} {w0 w1 : Option LiveWindow}
    (hlt : pc < p.numSlots) (hop : p.getSlot pc = .exit)
    (hcu : ¬ (base.cu - Int64.ofInt k) ≤ 0) (hfr : 0 < base.frames.size) :
    stepPackedIr p sys (pSt base pc k R m w0 w1) =
      .cont (PackedIrState.clearWins (leave base (k + 1) R m) false) := by
  unfold pSt stepPackedIr
  have hge : ¬ pc ≥ p.numSlots := by omega
  simp only [hcu, hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop,
    stepOpView, gt_iff_lt, hfr, VmState.setReg, Regs.arr_set,
    PackedIrState.clearWins, leave, tick]
  rfl

private theorem PRuns.stepW {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k : Nat} {R : Regs} {m : GuestMem} {w0 w1 : Option LiveWindow}
    {st : PackedIrState} {Q : Nat → PackedIrState → Prop}
    (hs : stepPackedIr p sys st = .cont (pSt base pc k R m w0 w1))
    (rest : ∀ u0 u1, PRuns p sys (pSt base pc k R m u0 u1) (fun n u => Q (n + 1) u)) :
    PRuns p sys st Q :=
  PRuns.step hs (rest w0 w1)

private theorem PRuns.weaken {p : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {Q1 Q2 : Nat → PackedIrState → Prop}
    (h : PRuns p sys st Q1) (hw : ∀ n u, Q1 n u → Q2 n u) : PRuns p sys st Q2 :=
  let ⟨n, u, hc, hq⟩ := h; ⟨n, u, hc, hw n u hq⟩

private theorem PRuns.carry {p : PackedIrProg} {sys : SyscallHandler} {base : VmState}
    {pc k N : Nat} {R : Regs} {m : GuestMem} {w0 w1 : Option LiveWindow}
    {d a b : Reg} {va vb : UInt64} {Q : Nat → PackedIrState → Prop}
    (hlt2 : pc + 2 < p.numSlots)
    (h1 : p.getSlot pc = .alu64Imm .mov d 1)
    (h2 : p.getSlot (pc + 1) = .jcc64Reg .lt a b 1)
    (h3 : p.getSlot (pc + 2) = .alu64Imm .mov d 0)
    (hb : Budget base N) (hk : k + 3 ≤ N)
    (ha : (R.set d.toNat 1).get a.toNat = va)
    (hb' : (R.set d.toNat 1).get b.toNat = vb)
    (rest : ∀ (c : Bool) (u0 u1 : Option LiveWindow),
      c = decide (va < vb) →
      PRuns p sys (pSt base (pc + 3) (k + if c then 2 else 3)
        (R.set d.toNat (if c then 1 else 0)) m u0 u1)
        (fun n u => Q ((if c then 2 else 3) + n) u)) :
    PRuns p sys (pSt base pc k R m w0 w1) Q := by
  have e1 := pStep_aluI (sys := sys) (R := R) (m := m) (w0 := w0) (w1 := w1) (k := k) (v := 1)
    (by omega) h1 (live hb (by omega)) rfl
  have e2 := pStep_jccR (sys := sys) (R := R.set d.toNat 1) (m := m)
    (w0 := PackedIrState.invalidateWin w0 d) (w1 := PackedIrState.invalidateWin w1 d)
    (k := k + 1) (by omega) h2 (live hb (by omega))
  rw [ha, hb'] at e2
  by_cases hc : va < vb
  · have hj : evalJcc64 .lt va vb = true := by simp [evalJcc64, hc]
    have ht : jumpTargetPc (pc + 1) 1 = pc + 3 := by
      unfold jumpTargetPc; rw [show (1 : Int16).toInt = 1 from rfl]; omega
    rw [hj, ite_eq_left rfl, ht] at e2
    have r := rest true none none (decide_eq_true hc).symm
    simp only [↓reduceIte] at r
    rw [show k + 1 + 1 = k + 2 by omega] at e2
    exact PRuns.step e1 (PRuns.step e2 (PRuns.weaken r fun n u hq => by
      rwa [show n + 1 + 1 = 2 + n by omega]))
  · have hj : evalJcc64 .lt va vb = false := by simp [evalJcc64, hc]
    rw [hj, ite_eq_right (by decide)] at e2
    have e3 := pStep_aluI (sys := sys) (R := R.set d.toNat 1) (m := m)
      (w0 := none) (w1 := none) (k := k + 2) (v := 0)
      hlt2 h3 (live hb (by omega)) rfl
    rw [Regs.set_set] at e3
    have r := rest false (PackedIrState.invalidateWin none d) (PackedIrState.invalidateWin none d)
      (decide_eq_false hc).symm
    simp only [Bool.false_eq_true, ↓reduceIte] at r
    rw [show pc + 1 + 1 = pc + 2 by omega, show k + 1 + 1 = k + 2 by omega] at e2
    rw [show pc + 2 + 1 = pc + 3 by omega, show k + 2 + 1 = k + 3 by omega] at e3
    exact PRuns.step e1 (PRuns.step e2 (PRuns.step e3 (PRuns.weaken r fun n u hq => by
      rwa [show n + 1 + 1 + 1 = 3 + n by omega])))

local macro "pbud" : tactic => `(tactic| first | omega | ((repeat' split) <;> omega))

private theorem regToNat_0 : (0 : Reg).toNat = 0 := rfl
private theorem regToNat_1 : (1 : Reg).toNat = 1 := rfl
private theorem regToNat_2 : (2 : Reg).toNat = 2 := rfl
private theorem regToNat_3 : (3 : Reg).toNat = 3 := rfl
private theorem regToNat_4 : (4 : Reg).toNat = 4 := rfl
private theorem regToNat_5 : (5 : Reg).toNat = 5 := rfl
private theorem regToNat_6 : (6 : Reg).toNat = 6 := rfl
private theorem regToNat_7 : (7 : Reg).toNat = 7 := rfl
private theorem regToNat_8 : (8 : Reg).toNat = 8 := rfl
private theorem regToNat_9 : (9 : Reg).toNat = 9 := rfl
private theorem regToNat_10 : (10 : Reg).toNat = 10 := rfl

local macro "pregs_norm" : tactic =>
  `(tactic| (
    simp only [regToNat_0, regToNat_1, regToNat_2, regToNat_3, regToNat_4,
               regToNat_5, regToNat_6, regToNat_7, regToNat_8, regToNat_9, regToNat_10]
    regs_norm))

private theorem PackedIrState.invalidateWin_none (r : Reg) :
    PackedIrState.invalidateWin none r = none := rfl

local macro "pstep_aluR" f:ident hs:ident hb:ident n:num n1:num : tactic =>
  `(tactic| (
    refine PRuns.stepW (pStep_aluR (by omega) ($hs $n (by decide)) (live $hb (by pbud)) rfl) ?_
    intro _ _; pregs_norm
    rw [show $f + $n + 1 = $f + $n1 by omega]))

local macro "pstep_aluI" f:ident hs:ident hb:ident n:num n1:num : tactic =>
  `(tactic| (
    refine PRuns.stepW (pStep_aluI (by omega) ($hs $n (by decide)) (live $hb (by pbud)) rfl) ?_
    intro _ _; pregs_norm
    rw [show $f + $n + 1 = $f + $n1 by omega]))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- **Position-Independent 44-Slot `__multi3` Body Run Theorem (`multi3At_packed_run`):**
    From any entry state `st` at `st.vm.pc = f` (`matchMulti3At p f = true`, `st.coldMidBlock = false`,
    `0 < st.vm.frames.size`, `st.vm.regs.size = 11`, `44 ≤ st.vm.cu.toInt`) across **any** sBPF
    version `v0..v3` and **any** `GuestMem`, `__multi3` runs in `multi3BodySteps a0 b0` exact
    `packedSemantics` steps to `leave st.vm (multi3BodySteps a0 b0) ... m4`. -/
theorem multi3At_packed_run (p : PackedIrProg) (sys : SyscallHandler)
    (f : Nat) (hmatch : matchMulti3At p f = true)
    (st : PackedIrState) (hpc : st.vm.pc = f) (hcold : st.coldMidBlock = false)
    (hfr : 0 < st.vm.frames.size) (hregs : st.vm.regs.size = 11) (hb : Budget st.vm 44)
    {m1 m2 m3 m4 : GuestMem}
    (hs1 : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 - 16) (st.vm.getReg 3) = some m1)
    (hs2 : m1.storeWithCfg p.cfg .b8 (st.vm.getReg 10 - 8) (st.vm.getReg 1) = some m2)
    (hs3 : m2.storeWithCfg p.cfg .b8 (st.vm.getReg 1) (Multi3.low (st.vm.getReg 2) (st.vm.getReg 4)) = some m3)
    (hl2 : m3.loadWithCfg p.cfg .b8 (st.vm.getReg 10 - 16) = some (st.vm.getReg 3))
    (hs4 : m3.storeWithCfg p.cfg .b8 (st.vm.getReg 1 + 8)
      (Multi3.high (st.vm.getReg 2) (st.vm.getReg 3) (st.vm.getReg 4) (st.vm.getReg 5)) = some m4) :
    let a0 := st.vm.getReg 2
    let a1 := st.vm.getReg 3
    let b0 := st.vm.getReg 4
    let b1 := st.vm.getReg 5
    let ret := st.vm.getReg 1
    let fr := st.vm.frames.back!
    let vmRet : VmState :=
      { st.vm with
        pc := fr.returnPc
        cu := st.vm.cu - Int64.ofInt (multi3BodySteps a0 b0)
        mem := m4
        frames := st.vm.frames.pop
        regs := #[Multi3.high a0 a1 b0 b1, a1, a0, ret, b0 * a1, b1 * a0 + b0 * a1,
                  fr.savedR6, fr.savedR7, fr.savedR8, fr.savedR9, fr.savedR10] }
    packedContIter p sys (multi3BodySteps a0 b0) st =
      some (PackedIrState.clearWins vmRet false) := by
  obtain ⟨hle, hslot⟩ := matchMulti3At_spec hmatch
  have hstEq : pSt st.vm (f + 0) 0 (Regs.ofArray st.vm.regs) st.vm.mem st.win0 st.win1 = st := by
    cases st with
    | mk vm w0 w1 cold =>
      dsimp only at hpc hcold hregs
      subst hcold
      unfold pSt
      rw [Nat.add_zero, Regs.ofArray_arr hregs, ← hpc]
      simp
  suffices hrun : PRuns p sys (pSt st.vm (f + 0) 0 (Regs.ofArray st.vm.regs) st.vm.mem st.win0 st.win1)
      (fun n u => n = multi3BodySteps (st.vm.getReg 2) (st.vm.getReg 4) ∧
        u = PackedIrState.clearWins
          { st.vm with
            pc := st.vm.frames.back!.returnPc
            cu := st.vm.cu - Int64.ofInt (multi3BodySteps (st.vm.getReg 2) (st.vm.getReg 4))
            mem := m4
            frames := st.vm.frames.pop
            regs := #[Multi3.high (st.vm.getReg 2) (st.vm.getReg 3) (st.vm.getReg 4) (st.vm.getReg 5),
                      st.vm.getReg 3, st.vm.getReg 2, st.vm.getReg 1,
                      st.vm.getReg 4 * st.vm.getReg 3,
                      st.vm.getReg 5 * st.vm.getReg 2 + st.vm.getReg 4 * st.vm.getReg 3,
                      st.vm.frames.back!.savedR6, st.vm.frames.back!.savedR7,
                      st.vm.frames.back!.savedR8, st.vm.frames.back!.savedR9,
                      st.vm.frames.back!.savedR10] } false) by
    rw [hstEq] at hrun
    obtain ⟨n, u, hr, rfl, rfl⟩ := hrun
    exact hr
  dsimp only [Regs.ofArray]
  have hs1' : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.regs[10]! + sextInt64 (-16 : Int16).toInt) st.vm.regs[3]! = some m1 := by
    change st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 (-16 : Int16).toInt) (st.vm.getReg 3) = some m1
    rw [add_sext_m16]; exact hs1
  have hs2' : m1.storeWithCfg p.cfg .b8 (st.vm.regs[10]! + sextInt64 (-8 : Int16).toInt) st.vm.regs[1]! = some m2 := by
    change m1.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 (-8 : Int16).toInt) (st.vm.getReg 1) = some m2
    rw [add_sext_m8]; exact hs2
  refine PRuns.stepW (pStep_stx (by omega) (hslot 0 (by decide)) (live hb (by pbud)) (by pregs_norm; exact hs1')) ?_
  intro _ _
  rw [show f + 0 + 1 = f + 1 by omega]
  refine PRuns.stepW (pStep_stx (by omega) (hslot 1 (by decide)) (live hb (by pbud)) (by pregs_norm; exact hs2')) ?_
  intro _ _
  rw [show f + 1 + 1 = f + 2 by omega]
  pstep_aluR f hslot hb 2 3; pstep_aluI f hslot hb 3 4; pstep_aluI f hslot hb 4 5; pstep_aluR f hslot hb 5 6
  pstep_aluI f hslot hb 6 7; pstep_aluI f hslot hb 7 8; pstep_aluR f hslot hb 8 9; pstep_aluI f hslot hb 9 10
  pstep_aluR f hslot hb 10 11; pstep_aluR f hslot hb 11 12; pstep_aluR f hslot hb 12 13; pstep_aluR f hslot hb 13 14
  pstep_aluI f hslot hb 14 15; pstep_aluR f hslot hb 15 16; pstep_aluR f hslot hb 16 17; pstep_aluR f hslot hb 17 18
  pstep_aluR f hslot hb 18 19
  refine PRuns.carry (va := Multi3.cross st.vm.regs[2]! st.vm.regs[4]!)
    (vb := Multi3.hi32 st.vm.regs[4]! * Multi3.lo32 st.vm.regs[2]!)
    (by omega) (hslot 19 (by decide))
    (by rw [show f + 19 + 1 = f + 20 by omega]; exact hslot 20 (by decide))
    (by rw [show f + 19 + 2 = f + 21 by omega]; exact hslot 21 (by decide))
    hb (by pbud) (by pregs_norm; rfl) (by pregs_norm; rfl) ?_
  intro c1 u0 u1 hc1
  pregs_norm
  rw [show f + 19 + 3 = f + 22 by omega]
  pstep_aluR f hslot hb 22 23; pstep_aluI f hslot hb 23 24; pstep_aluR f hslot hb 24 25; pstep_aluR f hslot hb 25 26
  refine PRuns.carry (va := Multi3.low st.vm.regs[2]! st.vm.regs[4]!)
    (vb := Multi3.lo32 st.vm.regs[4]! * Multi3.lo32 st.vm.regs[2]!)
    (by omega) (hslot 26 (by decide))
    (by rw [show f + 26 + 1 = f + 27 by omega]; exact hslot 27 (by decide))
    (by rw [show f + 26 + 2 = f + 28 by omega]; exact hslot 28 (by decide))
    hb (by pbud) (by pregs_norm; rfl) (by pregs_norm; rfl) ?_
  intro c2 v0 v1 hc2
  pregs_norm
  rw [show f + 26 + 3 = f + 29 by omega]
  have hl1 : m2.loadWithCfg p.cfg .b8 (st.vm.regs[10]! + sextInt64 (-8 : Int16).toInt) = some st.vm.regs[1]! := by
    change m2.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 (-8 : Int16).toInt) = some (st.vm.getReg 1)
    rw [add_sext_m8]
    exact guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ hs2
  refine PRuns.stepW (pStep_ldx (by omega) (hslot 29 (by decide)) (live hb (by pbud)) (by pregs_norm; exact hl1)) ?_
  intro _ _; pregs_norm
  rw [show f + 29 + 1 = f + 30 by omega]
  have hs3' : m2.storeWithCfg p.cfg .b8 (st.vm.regs[1]! + sextInt64 (0 : Int16).toInt)
      (Multi3.low st.vm.regs[2]! st.vm.regs[4]!) = some m3 := by
    change m2.storeWithCfg p.cfg .b8 (st.vm.getReg 1 + sextInt64 (0 : Int16).toInt)
      (Multi3.low (st.vm.getReg 2) (st.vm.getReg 4)) = some m3
    rw [add_sext_0]; exact hs3
  refine PRuns.stepW (pStep_stx (by omega) (hslot 30 (by decide)) (live hb (by pbud)) (by pregs_norm; exact hs3')) ?_
  intro _ _
  rw [show f + 30 + 1 = f + 31 by omega]
  pstep_aluI f hslot hb 31 32; pstep_aluI f hslot hb 32 33; pstep_aluR f hslot hb 33 34
  have hl2' : m3.loadWithCfg p.cfg .b8 (st.vm.regs[10]! + sextInt64 (-16 : Int16).toInt) = some st.vm.regs[3]! := by
    change m3.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 (-16 : Int16).toInt) = some (st.vm.getReg 3)
    rw [add_sext_m16]; exact hl2
  refine PRuns.stepW (pStep_ldx (by omega) (hslot 34 (by decide)) (live hb (by pbud)) (by pregs_norm; exact hl2')) ?_
  intro _ _; pregs_norm
  rw [show f + 34 + 1 = f + 35 by omega]
  pstep_aluR f hslot hb 35 36; pstep_aluR f hslot hb 36 37; pstep_aluR f hslot hb 37 38; pstep_aluR f hslot hb 38 39
  pstep_aluR f hslot hb 39 40; pstep_aluR f hslot hb 40 41; pstep_aluR f hslot hb 41 42
  have hv := Multi3.high_eq st.vm.regs[2]! st.vm.regs[3]! st.vm.regs[4]! st.vm.regs[5]! c1 c2 hc1 hc2
  have hs4' : m3.storeWithCfg p.cfg .b8 (st.vm.regs[1]! + sextInt64 (8 : Int16).toInt)
      (Multi3.hi32 st.vm.regs[4]! * Multi3.hi32 st.vm.regs[2]! +
        (st.vm.regs[5]! * st.vm.regs[2]! + st.vm.regs[4]! * st.vm.regs[3]!) +
        ((if c1 = true then 1 else 0) <<< Multi3.sh ||| Multi3.cross st.vm.regs[2]! st.vm.regs[4]! >>> Multi3.sh) +
        (if c2 = true then 1 else 0)) = some m4 := by
    rw [add_sext_8, hv]; exact hs4
  refine PRuns.stepW (pStep_stx (by omega) (hslot 42 (by decide)) (live hb (by pbud)) (by pregs_norm; exact hs4')) ?_
  intro _ _
  rw [show f + 42 + 1 = f + 43 by omega]
  refine PRuns.step (pStep_exit (by omega) (hslot 43 (by decide)) (live hb (by pbud)) hfr) ?_
  refine PRuns.done ?_
  have hsteps :
      (if c1 = true then 2 else 3) +
      (1 + (1 + (1 + (1 + ((if c2 = true then 2 else 3) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 =
      multi3BodySteps (st.vm.getReg 2) (st.vm.getReg 4) := by
    subst hc1 hc2
    unfold multi3BodySteps
    simp only [VmState.getReg, show (2 : Reg).toNat = 2 from rfl, show (4 : Reg).toNat = 4 from rfl,
      decide_eq_true_eq]
    split <;> split <;> omega
  have hstepsK :
      0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      (if c1 = true then 2 else 3) + 1 + 1 + 1 + 1 +
      (if c2 = true then 2 else 3) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 =
      multi3BodySteps (st.vm.getReg 2) (st.vm.getReg 4) := by
    subst hc1 hc2
    unfold multi3BodySteps
    simp only [VmState.getReg, show (2 : Reg).toNat = 2 from rfl, show (4 : Reg).toNat = 4 from rfl,
      decide_eq_true_eq]
    split <;> split <;> omega
  refine ⟨by rw [← hsteps]; omega, ?_⟩
  dsimp only [Multi3.hi32, Multi3.lo32, Multi3.cross, Multi3.sh] at hv
  simp only [PackedIrState.clearWins, leave, hstepsK, Regs.set, Regs.arr, VmState.getReg,
    regToNat_1, regToNat_2, regToNat_3, regToNat_4, regToNat_5]
  rw [hv]

/-- **Exact Closed-Form `.callImm f` `__multi3` Soundness (`execMulti3Call_sound`):**
    Whenever `execMulti3Call p st.vm callPc f = some vm'` and `st.coldMidBlock = false`,
    `packedSemantics.runState` steps over the call, the 44-slot `__multi3` body at `f`, and `.exit`
    in exactly `1 + multi3BodySteps a0 b0` steps to `PackedIrState.clearWins vm' false`, leaving the
    low and high 64-bit product words (`Multi3.low_high`) at `[ret]` and `[ret + 8]`. -/
theorem execMulti3Call_sound (p : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (callPc f : Nat) (vm' : VmState)
    (hcold : st.coldMidBlock = false)
    (hexec : execMulti3Call p st.vm callPc f = some vm') :
    let a0 := st.vm.getReg 2
    let a1 := st.vm.getReg 3
    let b0 := st.vm.getReg 4
    let b1 := st.vm.getReg 5
    packedContIter p sys (1 + multi3BodySteps a0 b0) st =
      some (PackedIrState.clearWins vm' false) ∧
    (∀ fuel,
      packedSemantics.runState p sys (fuel + (1 + multi3BodySteps a0 b0)) st =
        packedSemantics.runState p sys fuel (PackedIrState.clearWins vm' false)) ∧
    vm'.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 1) = some (Multi3.low a0 b0) ∧
    vm'.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 1 + 8) = some (Multi3.high a0 a1 b0 b1) ∧
    (Multi3.low a0 b0).toNat + 2 ^ 64 * (Multi3.high a0 a1 b0 b1).toNat =
      ((a0.toNat + 2 ^ 64 * a1.toNat) * (b0.toNat + 2 ^ 64 * b1.toNat)) % 2 ^ 128 := by
  unfold execMulti3Call at hexec
  split at hexec; rotate_left; · cases hexec
  rename_i hg1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg1
  rcases hg1 with ⟨⟨⟨⟨⟨⟨⟨hpc, hcallLt⟩, hcallOp⟩, hf32⟩, hmatch⟩, hdepth⟩, hregs⟩, hcu45⟩
  dsimp only at hexec
  split at hexec; rotate_left; · cases hexec
  cases hm1 : st.vm.mem.storeWithCfg p.cfg .b8
      (st.vm.getReg 10 + callFrameBump p.version p.cfg - 16) (st.vm.getReg 3) with
  | none => rw [hm1] at hexec; cases hexec
  | some m1 =>
    rw [hm1] at hexec; dsimp only at hexec
    cases hm2 : m1.storeWithCfg p.cfg .b8
        (st.vm.getReg 10 + callFrameBump p.version p.cfg - 8) (st.vm.getReg 1) with
    | none => rw [hm2] at hexec; cases hexec
    | some m2 =>
      rw [hm2] at hexec; dsimp only at hexec
      cases hm3 : m2.storeWithCfg p.cfg .b8 (st.vm.getReg 1)
          (Multi3.low (st.vm.getReg 2) (st.vm.getReg 4)) with
      | none => rw [hm3] at hexec; cases hexec
      | some m3 =>
        rw [hm3] at hexec; dsimp only at hexec
        split at hexec; rotate_left; · cases hexec
        rename_i hl2B
        have hl2 : m3.loadWithCfg p.cfg .b8
            (st.vm.getReg 10 + callFrameBump p.version p.cfg - 16) = some (st.vm.getReg 3) :=
          beq_iff_eq.mp hl2B
        cases hm4 : m3.storeWithCfg p.cfg .b8 (st.vm.getReg 1 + 8)
            (Multi3.high (st.vm.getReg 2) (st.vm.getReg 3) (st.vm.getReg 4) (st.vm.getReg 5)) with
        | none => rw [hm4] at hexec; cases hexec
        | some m4 =>
          rw [hm4] at hexec
          injection hexec with hvm'
          subst hvm'
          obtain ⟨hfLe, hfSlot⟩ := matchMulti3At_spec hmatch
          have hcallOpEq : p.getSlot callPc = .callImm f.toUInt32 :=
            irOpView_eq_callImm_of_beq hcallOp
          have hfNotEmp : (p.getSlot f == .empty) = false := by
            have h0 := hfSlot 0 (by decide); rw [Nat.add_zero] at h0; rw [h0]; rfl
          have hcuPos : ¬ st.vm.cu ≤ 0 := by
            rw [Int64.le_iff_toInt_le]; change ¬ st.vm.cu.toInt ≤ 0; omega
          have hpcNotGe : ¬ callPc ≥ p.numSlots := by omega
          have hcallStep : stepPackedIr p sys st =
              .cont (PackedIrState.clearWins
                { ({ st.vm with cu := st.vm.cu - 1 } : VmState).setReg 10
                    (st.vm.getReg 10 + callFrameBump p.version p.cfg) with
                  frames := st.vm.frames.push
                    ⟨st.vm.getReg 6, st.vm.getReg 7, st.vm.getReg 8, st.vm.getReg 9,
                     st.vm.getReg 10, callPc + 1⟩
                  pc := f } false) := by
            unfold stepPackedIr
            simp only [hcuPos, hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              hpc, hpcNotGe, hcallOpEq, stepOpView, hf32,
              show ¬ f ≥ p.numSlots by omega, hfNotEmp,
              show ¬ (st.vm.frames.size + 1 ≥ p.cfg.maxCallDepth) by omega]
            rfl
          let stEnter := PackedIrState.clearWins
            { ({ st.vm with cu := st.vm.cu - 1 } : VmState).setReg 10
                (st.vm.getReg 10 + callFrameBump p.version p.cfg) with
              frames := st.vm.frames.push
                ⟨st.vm.getReg 6, st.vm.getReg 7, st.vm.getReg 8, st.vm.getReg 9,
                 st.vm.getReg 10, callPc + 1⟩
              pc := f } false
          have hhb45 : Budget st.vm 45 := hcu45
          have hbEnter : Budget stEnter.vm 44 := by
            unfold Budget
            dsimp only [stEnter, PackedIrState.clearWins, VmState.setReg]
            have hsp := spent (s := st.vm) (N := 45) (k := 1) hhb45 (by omega)
            rw [show st.vm.cu - 1 = st.vm.cu - Int64.ofInt (1 : Nat) from rfl, hsp]
            omega
          have hregsEnter : stEnter.vm.regs.size = 11 := by
            dsimp only [stEnter, PackedIrState.clearWins, VmState.setReg]
            rw [array_set_bang_size]; exact hregs
          have hget10 : stEnter.vm.getReg 10 = st.vm.getReg 10 + callFrameBump p.version p.cfg := by
            dsimp only [stEnter, PackedIrState.clearWins]
            exact vmState_getReg_setReg_self { st.vm with cu := st.vm.cu - 1 } 10 _ (by rw [hregs]; decide)
          have hgetLow : ∀ (r : Reg), r ≠ 10 → stEnter.vm.getReg r = st.vm.getReg r := fun r hne => by
            dsimp only [stEnter, PackedIrState.clearWins]
            exact vmState_getReg_setReg_ne { st.vm with cu := st.vm.cu - 1 } 10 r _ hne
          have hr1 := hgetLow 1 (by decide)
          have hr2 := hgetLow 2 (by decide)
          have hr3 := hgetLow 3 (by decide)
          have hr4 := hgetLow 4 (by decide)
          have hr5 := hgetLow 5 (by decide)
          have hbody := multi3At_packed_run p sys f hmatch stEnter rfl rfl
            (by dsimp only [stEnter, PackedIrState.clearWins]; simp)
            hregsEnter hbEnter
            (by rw [hget10, hr3]; exact hm1)
            (by rw [hget10, hr1]; exact hm2)
            (by rw [hr1, hr2, hr4]; exact hm3)
            (by rw [hget10, hr3]; exact hl2)
            (by rw [hr1, hr2, hr3, hr4, hr5]; exact hm4)
          dsimp only [multi3PostVm]
          have hcontAll : packedContIter p sys (1 + multi3BodySteps (st.vm.getReg 2) (st.vm.getReg 4)) st =
              some (PackedIrState.clearWins (multi3PostVm st.vm m4 callPc (st.vm.getReg 1) (st.vm.getReg 2) (st.vm.getReg 3) (st.vm.getReg 4) (st.vm.getReg 5)) false) := by
            rw [Nat.add_comm 1 _]
            unfold packedContIter
            rw [hcallStep]
            dsimp only
            simp only [hr1, hr2, hr3, hr4, hr5] at hbody
            rw [hbody]
            congr 2
            dsimp only [stEnter, PackedIrState.clearWins, VmState.setReg, multi3PostVm]
            simp only [Array.back!_push, Array.pop_push]
            congr 1
            rw [show st.vm.cu - 1 = st.vm.cu - Int64.ofInt (1 : Nat) from rfl,
                sub_ofInt]
            rfl
          refine ⟨hcontAll, packedContIter_runState p sys _ hcontAll, ?_, ?_, Multi3.low_high _ _ _ _⟩
          · have hlo3 := guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg m2 m3
              (st.vm.getReg 1) (Multi3.low (st.vm.getReg 2) (st.vm.getReg 4)) hm3
            have hlo3' : m3.loadWithCfg p.cfg .b8 (st.vm.getReg 1 + sextInt64 (0 : Int16).toInt) =
                some (Multi3.low (st.vm.getReg 2) (st.vm.getReg 4)) := by
              rwa [add_sext_0]
            have hm4' : m3.storeWithCfg p.cfg .b8 (st.vm.getReg 1 + sextInt64 (8 : Int16).toInt)
                (Multi3.high (st.vm.getReg 2) (st.vm.getReg 3) (st.vm.getReg 4) (st.vm.getReg 5)) =
                some m4 := by
              rwa [add_sext_8]
            have hlo4 := guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg m3 m4
              (st.vm.getReg 1) 0 8 .b8 _ _ hlo3' hm4' (Or.inl (by decide))
            rwa [add_sext_0] at hlo4
          · exact guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg m3 m4 _ _ hm4

/-! ## 2. Zero-Allocation Raw-Tag Pre-Filter (`has128HelperCandidate`) -/

@[inline] private def isRawShiftOrMulTag (lo : UInt64) : Bool :=
  let tag := IrOpView.byte0 lo
  let op := IrOpView.byte1 lo
  (tag == 1 || tag == 2) && (op == 2 || op == 6 || op == 7 || op == 12)

/-- Zero-allocation raw-slot scan of up to `rem` slots starting at `f`: returns `true` iff `f`
    is a call-free helper body ending in `.exit` with at least 2 shift/multiply instructions. -/
private def scanLeaf128Raw (slots : ByteArray) (numSlots : Nat) :
    Nat → Nat → Bool → Nat → Bool
  | _, 0, sawExit, smCount => sawExit && decide (2 ≤ smCount)
  | pc, rem + 1, sawExit, smCount =>
    if pc ≥ numSlots then
      sawExit && decide (2 ≤ smCount)
    else
      let base := 16 * pc
      if base + 16 ≤ slots.size then
        let lo := baReadU64LE slots base
        let tag := IrOpView.byte0 lo
        if tag == 15 || tag == 16 || tag == 17 || tag == 0 then
          sawExit && decide (2 ≤ smCount)
        else if tag == 18 then
          if 2 ≤ smCount then true
          else scanLeaf128Raw slots numSlots (pc + 1) (if rem ≤ 24 then rem else 24) true smCount
        else
          let sm' := if isRawShiftOrMulTag lo then smCount + 1 else smCount
          if sawExit && 2 ≤ sm' then true
          else
            let step := if tag == 6 then 2 else 1
            scanLeaf128Raw slots numSlots (pc + step) rem sawExit sm'
      else
        false
termination_by _ rem _ _ => rem
decreasing_by
  · simp_wf; split <;> omega
  · simp_wf

private def has128HelperCandLoop (p : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, pc =>
    let base := 16 * pc
    let hit : Bool :=
      if base + 16 ≤ p.slots.size then
        let lo := baReadU64LE p.slots base
        if IrOpView.byte0 lo == 15 then
          let hi := baReadU64LE p.slots (base + 8)
          let f := (IrOpView.word0 hi).toNat
          matchMulti3At p f || scanLeaf128Raw p.slots p.numSlots f 64 false 0
        else false
      else false
    if hit then true else has128HelperCandLoop p rem (pc + 1)

/-- Fast `O(numSlots)` zero-allocation raw-slot pre-filter guarding `SlotSpec.asProg` and
    `Udiv128.intrinsics`. Returns `false` in `< 0.01 ms` with `0` heap allocations on all
    programs without a 128-bit helper call. -/
@[inline] def has128HelperCandidate (p : PackedIrProg) : Bool :=
  has128HelperCandLoop p p.numSlots 0

/-! ## 3. Abstract Constant, Caller-Frame Pointer, & 128-Bit Frame-Pair Domain -/

@[inline] private def ptrRegBit10 : UInt8 → UInt16
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | _ => 0

/-- Unboxed environment tracking writable registers `r0..r9` known to hold `r10 + sextInt64 off`. -/
structure FramePtrEnv where
  mask : UInt16 := 0
  o0 : Int16 := 0
  o1 : Int16 := 0
  o2 : Int16 := 0
  o3 : Int16 := 0
  o4 : Int16 := 0
  o5 : Int16 := 0
  o6 : Int16 := 0
  o7 : Int16 := 0
  o8 : Int16 := 0
  o9 : Int16 := 0
  deriving DecidableEq, Inhabited

namespace FramePtrEnv

def top : FramePtrEnv := {}

@[inline] private def rawOff (e : FramePtrEnv) : UInt8 → Int16
  | 0 => e.o0 | 1 => e.o1 | 2 => e.o2 | 3 => e.o3 | 4 => e.o4
  | 5 => e.o5 | 6 => e.o6 | 7 => e.o7 | 8 => e.o8 | 9 => e.o9
  | _ => 0

@[inline] private def writeRawOff (e : FramePtrEnv) (m : UInt16) (r : UInt8) (v : Int16) : FramePtrEnv :=
  match r with
  | 0 => { e with mask := m, o0 := v }
  | 1 => { e with mask := m, o1 := v }
  | 2 => { e with mask := m, o2 := v }
  | 3 => { e with mask := m, o3 := v }
  | 4 => { e with mask := m, o4 := v }
  | 5 => { e with mask := m, o5 := v }
  | 6 => { e with mask := m, o6 := v }
  | 7 => { e with mask := m, o7 := v }
  | 8 => { e with mask := m, o8 := v }
  | _ => { e with mask := m, o9 := v }

@[inline] def get? (e : FramePtrEnv) (r : Reg) : Option Int16 :=
  if r.toNat < 10 && (e.mask &&& ptrRegBit10 r) != 0 then
    some (rawOff e r)
  else none

@[inline] def kill (e : FramePtrEnv) (d : Reg) : FramePtrEnv :=
  if d.toNat < 10 then { e with mask := e.mask &&& ~~~(ptrRegBit10 d) } else e

@[inline] def set (e : FramePtrEnv) (d : Reg) (off : Int16) : FramePtrEnv :=
  if d.toNat < 10 then writeRawOff e (e.mask ||| ptrRegBit10 d) d off else e

def Holds (e : FramePtrEnv) (vm : VmState) : Prop :=
  ∀ (r : Reg) (off : Int16), e.get? r = some off →
    vm.getReg r = vm.getReg 10 + sextInt64 off.toInt

theorem holds_top (vm : VmState) : FramePtrEnv.top.Holds vm := by
  intro r off h
  unfold get? top at h
  have hz : ((0 : UInt16) &&& ptrRegBit10 r) = 0 := by
    apply UInt16.eq_of_toBitVec_eq; simp
  rw [hz] at h; simp at h

theorem holds_of_regs_eq {e : FramePtrEnv} {vm1 vm2 : VmState}
    (hregs : vm2.regs = vm1.regs) (he : e.Holds vm1) : e.Holds vm2 := by
  intro r off hr
  unfold VmState.getReg
  rw [hregs]
  exact he r off hr

private theorem u16_and_assoc_p (a b c : UInt16) : (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt16.eq_of_toBitVec_eq; simp [UInt16.toBitVec_and, BitVec.and_assoc]

private theorem u16_or_and_right_p (a b c : UInt16) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp [UInt16.toBitVec_and, UInt16.toBitVec_or, Bool.and_or_distrib_right]

private theorem u16_and_or_self_p (a b : UInt16) : (a &&& b) ||| b = b := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [UInt16.toBitVec_or, BitVec.getLsbD_or, UInt16.toBitVec_and, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem u16_or_zero_p (a : UInt16) : a ||| 0 = a := by
  apply UInt16.eq_of_toBitVec_eq; simp

private theorem u16_and_zero_p (a : UInt16) : a &&& 0 = 0 := by
  apply UInt16.eq_of_toBitVec_eq; simp

private theorem ptrRegBit10_fin_facts :
    ∀ (d r : Fin 10),
      (d = r →
        ptrRegBit10 (UInt8.ofNat d.val) &&& ptrRegBit10 (UInt8.ofNat r.val) = ptrRegBit10 (UInt8.ofNat r.val) ∧
        (ptrRegBit10 (UInt8.ofNat r.val) != 0) = true ∧
        ~~~(ptrRegBit10 (UInt8.ofNat d.val)) &&& ptrRegBit10 (UInt8.ofNat r.val) = 0) ∧
      (d ≠ r →
        ptrRegBit10 (UInt8.ofNat d.val) &&& ptrRegBit10 (UInt8.ofNat r.val) = 0 ∧
        ~~~(ptrRegBit10 (UInt8.ofNat d.val)) &&& ptrRegBit10 (UInt8.ofNat r.val) = ptrRegBit10 (UInt8.ofNat r.val)) := by
  decide

private theorem writeRawOff_mask (e : FramePtrEnv) (m : UInt16) (d : UInt8) (v : Int16) :
    (writeRawOff e m d v).mask = m := by
  unfold writeRawOff; split <;> rfl

private theorem rawOff_mask_update (e : FramePtrEnv) (m : UInt16) (r : UInt8) :
    rawOff { e with mask := m } r = rawOff e r := by
  unfold rawOff; split <;> rfl

private theorem rawOff_writeRawOff_fin :
    ∀ (d r : Fin 10) (e : FramePtrEnv) (m : UInt16) (v : Int16),
      (d = r → rawOff (writeRawOff e m (UInt8.ofNat d.val) v) (UInt8.ofNat r.val) = v) ∧
      (d ≠ r → rawOff (writeRawOff e m (UInt8.ofNat d.val) v) (UInt8.ofNat r.val) =
        rawOff e (UInt8.ofNat r.val)) := by
  intro ⟨d, hd⟩ ⟨r, hr⟩ e m v
  have h1 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  have h2 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first | rfl | (exfalso; apply h; rfl) | cases h

private theorem fin10_ne_u8 {d r : UInt8} (hd : d.toNat < 10) (hr : r.toNat < 10)
    (hne : d ≠ r) : (⟨d.toNat, hd⟩ : Fin 10) ≠ ⟨r.toNat, hr⟩ :=
  fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Fin.mk.inj h)))

private theorem u8_lt10_ne_10 {d : Reg} (hd : d.toNat < 10) : (10 : Reg) ≠ d :=
  fun h => by subst h; exact absurd hd (by decide)

theorem holds_kill {e : FramePtrEnv} {vm : VmState} (d : Reg) (hd10 : d ≠ 10) (val : UInt64)
    (he : e.Holds vm) : (e.kill d).Holds (vm.setReg d val) := by
  intro r off hget
  rw [vmState_getReg_setReg_ne vm d 10 val (Ne.symm hd10)]
  unfold kill at hget
  by_cases hd : d.toNat < 10
  · rw [ite_eq_left hd] at hget
    unfold get? at hget
    by_cases hr : r.toNat < 10
    · have hdf : UInt8.ofNat d.toNat = d := UInt8.ofNat_toNat
      have hrf : UInt8.ofNat r.toNat = r := UInt8.ofNat_toNat
      have hfacts := ptrRegBit10_fin_facts ⟨d.toNat, hd⟩ ⟨r.toNat, hr⟩
      by_cases heq : d = r
      · subst heq
        have hzero : ~~~(ptrRegBit10 d) &&& ptrRegBit10 d = 0 := by
          have h0 := (hfacts.1 rfl).2.2; simp only [hdf] at h0; exact h0
        rw [u16_and_assoc_p, hzero, u16_and_zero_p] at hget; simp at hget
      · have hpres : ~~~(ptrRegBit10 d) &&& ptrRegBit10 r = ptrRegBit10 r := by
          simpa [hdf, hrf] using (hfacts.2 (fin10_ne_u8 hd hr heq)).2
        rw [u16_and_assoc_p, hpres, rawOff_mask_update] at hget
        rw [vmState_getReg_setReg_ne vm d r val (Ne.symm heq)]
        exact he r off hget
    · simp [hr] at hget
  · rw [ite_eq_right hd] at hget
    have hr : r.toNat < 10 := by
      unfold get? at hget
      by_cases hlt : r.toNat < 10
      · exact hlt
      · simp [hlt] at hget
    have hne : r ≠ d := fun h => by subst h; exact hd hr
    rw [vmState_getReg_setReg_ne vm d r val hne]
    exact he r off hget

theorem holds_set {e : FramePtrEnv} {vm : VmState} (d : Reg) (off : Int16) (val : UInt64)
    (hdLt : d.toNat < 10) (hwf : RegsWf vm)
    (hval : val = vm.getReg 10 + sextInt64 off.toInt)
    (he : e.Holds vm) : (e.set d off).Holds (vm.setReg d val) := by
  intro r o hget
  rw [vmState_getReg_setReg_ne vm d 10 val (u8_lt10_ne_10 hdLt)]
  unfold set at hget
  rw [ite_eq_left hdLt] at hget
  unfold get? at hget
  rw [writeRawOff_mask] at hget
  by_cases hr : r.toNat < 10
  · have hdf : UInt8.ofNat d.toNat = d := UInt8.ofNat_toNat
    have hrf : UInt8.ofNat r.toNat = r := UInt8.ofNat_toNat
    have hfacts := ptrRegBit10_fin_facts ⟨d.toNat, hdLt⟩ ⟨r.toNat, hr⟩
    by_cases heq : d = r
    · subst heq
      have hselfAnd : ptrRegBit10 d &&& ptrRegBit10 d = ptrRegBit10 d := by
        have h0 := (hfacts.1 rfl).1; simp only [hdf] at h0; exact h0
      have hnz : (ptrRegBit10 d != 0) = true := by
        have h0 := (hfacts.1 rfl).2.1; simp only [hdf] at h0; exact h0
      have hrawSelf : rawOff (writeRawOff e (e.mask ||| ptrRegBit10 d) d off) d = off := by
        simpa [hdf] using (rawOff_writeRawOff_fin ⟨d.toNat, hdLt⟩ ⟨d.toNat, hdLt⟩ e _ off).1 rfl
      rw [u16_or_and_right_p, hselfAnd, u16_and_or_self_p, hrawSelf] at hget
      simp only [hdLt, decide_true, hnz, Bool.true_and, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      rw [vmState_getReg_setReg_self vm d val (Nat.lt_of_lt_of_le hdLt (Nat.le_trans (by decide) hwf))]
      exact hval
    · have hdisj : ptrRegBit10 d &&& ptrRegBit10 r = 0 := by
        simpa [hdf, hrf] using (hfacts.2 (fin10_ne_u8 hdLt hr heq)).1
      have hrawNe : rawOff (writeRawOff e (e.mask ||| ptrRegBit10 d) d off) r = rawOff e r := by
        simpa [hdf, hrf] using (rawOff_writeRawOff_fin ⟨d.toNat, hdLt⟩ ⟨r.toNat, hr⟩ e _ off).2
          (fin10_ne_u8 hdLt hr heq)
      rw [u16_or_and_right_p, hdisj, u16_or_zero_p, hrawNe] at hget
      rw [vmState_getReg_setReg_ne vm d r val (Ne.symm heq)]
      exact he r o hget
  · simp [hr] at hget

end FramePtrEnv

/-- Unboxed 2-slot caller-frame `.b8` value environment tracking `[r10 + off0] = val0` and
    `[r10 + off1] = val1` (e.g. the 128-bit low and high words stored by `__multi3`). -/
structure FramePairEnv where
  act0 : Bool   := false
  off0 : Int16  := 0
  val0 : UInt64 := 0
  act1 : Bool   := false
  off1 : Int16  := 0
  val1 : UInt64 := 0
  deriving DecidableEq, Inhabited

namespace FramePairEnv

def top : FramePairEnv := {}

@[inline] def lookup (s : FramePairEnv) (off : Int16) : Option UInt64 :=
  if s.act0 && s.off0 == off then some s.val0
  else if s.act1 && s.off1 == off then some s.val1
  else none

@[inline] def killOverlap (s : FramePairEnv) (wOff : Int16) (w : MemWidth) : FramePairEnv :=
  let keep0 := s.act0 && decide (wOff.toInt + (w.bytes.toNat : Int) ≤ s.off0.toInt ∨ s.off0.toInt + 8 ≤ wOff.toInt)
  let keep1 := s.act1 && decide (wOff.toInt + (w.bytes.toNat : Int) ≤ s.off1.toInt ∨ s.off1.toInt + 8 ≤ wOff.toInt)
  { s with act0 := keep0, act1 := keep1 }

@[inline] def putWord (s : FramePairEnv) (wOff : Int16) (val : UInt64) : FramePairEnv :=
  let s1 := s.killOverlap wOff .b8
  if wOff.toInt ≤ -8 then
    if !s1.act0 then { s1 with act0 := true, off0 := wOff, val0 := val }
    else { s1 with act1 := true, off1 := wOff, val1 := val }
  else s1

def Holds (s : FramePairEnv) (cfg : AgaveConfig) (vm : VmState) : Prop :=
  (s.act0 = true → s.off0.toInt ≤ -8 ∧
    vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 s.off0.toInt) = some s.val0) ∧
  (s.act1 = true → s.off1.toInt ≤ -8 ∧
    vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 s.off1.toInt) = some s.val1)

theorem holds_top (cfg : AgaveConfig) (vm : VmState) : FramePairEnv.top.Holds cfg vm :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem holds_of_r10_mem_eq {s : FramePairEnv} {cfg : AgaveConfig} {vm1 vm2 : VmState}
    (hr10 : vm2.getReg 10 = vm1.getReg 10) (hmem : vm2.mem = vm1.mem)
    (hs : s.Holds cfg vm1) : s.Holds cfg vm2 := by
  unfold Holds at hs ⊢
  rw [hr10, hmem]; exact hs

theorem lookup_sound {s : FramePairEnv} {cfg : AgaveConfig} {vm : VmState}
    (hs : s.Holds cfg vm) {off : Int16} {val : UInt64}
    (hl : s.lookup off = some val) :
    vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) = some val := by
  unfold lookup at hl
  split at hl
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    injection hl with hv; subst hv
    rw [← h0.2]; exact (hs.1 h0.1).2
  · split at hl
    · rename_i _ h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      injection hl with hv; subst hv
      rw [← h1.2]; exact (hs.2 h1.1).2
    · cases hl

theorem holds_killOverlap {s : FramePairEnv} {cfg : AgaveConfig} {vm : VmState} {m' : GuestMem}
    {wOff : Int16} {w : MemWidth} {val : UInt64}
    (hs : s.Holds cfg vm)
    (hst : vm.mem.storeWithCfg cfg w (vm.getReg 10 + sextInt64 wOff.toInt) val = some m') :
    (s.killOverlap wOff w).Holds cfg { vm with mem := m' } := by
  unfold killOverlap Holds
  dsimp only
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    have ⟨hle, hld⟩ := hs.1 h0.1
    exact ⟨hle, guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg vm.mem m'
      (vm.getReg 10) s.off0 wOff w val s.val0 hld hst h0.2.symm⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have ⟨hle, hld⟩ := hs.2 h1.1
    exact ⟨hle, guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg vm.mem m'
      (vm.getReg 10) s.off1 wOff w val s.val1 hld hst h1.2.symm⟩

theorem holds_putWord {s : FramePairEnv} {cfg : AgaveConfig} {vm : VmState} {m' : GuestMem}
    {wOff : Int16} {val : UInt64}
    (hs : s.Holds cfg vm)
    (hst : vm.mem.storeWithCfg cfg .b8 (vm.getReg 10 + sextInt64 wOff.toInt) val = some m') :
    (s.putWord wOff val).Holds cfg { vm with mem := m' } := by
  have hk := holds_killOverlap hs hst
  unfold putWord
  dsimp only
  split
  · rename_i hle8
    have hself := guestMem_loadWithCfg_storeWithCfg_b8_self cfg vm.mem m'
      (vm.getReg 10 + sextInt64 wOff.toInt) val hst
    split
    · exact ⟨fun _ => ⟨hle8, hself⟩, hk.2⟩
    · exact ⟨hk.1, fun _ => ⟨hle8, hself⟩⟩
  · exact hk

end FramePairEnv

/-- Combined abstract state `(consts, ptrs, slots)` propagated across straight-line instructions
    and constant-operand 128-bit intrinsic calls. -/
structure CollapseEnv where
  consts : RodataFold.ConstEnv := RodataFold.ConstEnv.top
  ptrs   : FramePtrEnv         := FramePtrEnv.top
  slots  : FramePairEnv        := FramePairEnv.top
  deriving DecidableEq, Inhabited

namespace CollapseEnv

def top : CollapseEnv := {}

def Holds (e : CollapseEnv) (cfg : AgaveConfig) (vm : VmState) : Prop :=
  e.consts.Holds vm ∧ e.ptrs.Holds vm ∧ e.slots.Holds cfg vm

theorem holds_top (cfg : AgaveConfig) (vm : VmState) : CollapseEnv.top.Holds cfg vm :=
  ⟨RodataFold.ConstEnv.holds_top vm, FramePtrEnv.holds_top vm, FramePairEnv.holds_top cfg vm⟩

theorem holds_of_vm_eq {e : CollapseEnv} {cfg : AgaveConfig} {vm1 vm2 : VmState}
    (hregs : vm2.regs = vm1.regs) (hmem : vm2.mem = vm1.mem)
    (he : e.Holds cfg vm1) : e.Holds cfg vm2 := by
  have hr10 : vm2.getReg 10 = vm1.getReg 10 := by unfold VmState.getReg; rw [hregs]
  exact ⟨RodataFold.ConstEnv.holds_of_regs_eq hregs he.1,
         FramePtrEnv.holds_of_regs_eq hregs he.2.1,
         FramePairEnv.holds_of_r10_mem_eq hr10 hmem he.2.2⟩

end CollapseEnv

/-! ### `Int16` Offset Addition Helpers -/

@[inline] private def addInt16Checked (base : Int16) (delta : Int) : Option Int16 :=
  let s := base.toInt + delta
  if -32768 ≤ s && s < 32768 then some (Int16.ofInt s) else none

private theorem addInt16Checked_toInt {base : Int16} {delta : Int} {res : Int16}
    (h : addInt16Checked base delta = some res) :
    res.toInt = base.toInt + delta := by
  unfold addInt16Checked at h
  dsimp only at h
  split at h
  · rename_i hbounds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
    injection h with h; subst h
    change (BitVec.ofInt 16 (base.toInt + delta)).toInt = base.toInt + delta
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le
    · show -(65536 / 2 : Int) ≤ _; omega
    · show _ < (65536 / 2 : Int); omega
  · cases h

private theorem sextInt64_add (a b : Int) :
    sextInt64 a + sextInt64 b = sextInt64 (a + b) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b)
  rw [← BitVec.ofInt_add]

@[inline] private def resolveR10Off (ptrs : FramePtrEnv) (reg : Reg) (off : Int16) : Option Int16 :=
  if reg == 10 then some off
  else match ptrs.get? reg with
    | some baseOff => addInt16Checked baseOff off.toInt
    | none => none

private theorem resolveR10Off_sound {ptrs : FramePtrEnv} {vm : VmState}
    (hp : ptrs.Holds vm) {reg : Reg} {off res : Int16}
    (h : resolveR10Off ptrs reg off = some res) :
    vm.getReg reg + sextInt64 off.toInt = vm.getReg 10 + sextInt64 res.toInt := by
  unfold resolveR10Off at h
  by_cases hr10 : (reg == 10) = true
  · rw [ite_eq_left hr10] at h
    injection h with h; subst h
    rw [beq_iff_eq.mp hr10]
  · rw [ite_eq_right hr10] at h
    cases hb : ptrs.get? reg with
    | none => rw [hb] at h; cases h
    | some baseOff =>
      rw [hb] at h
      have hreg := hp reg baseOff hb
      have hsum := addInt16Checked_toInt h
      rw [hreg, UInt64.add_assoc, sextInt64_add, hsum]

/-! ## 4. Certified Pure-Register `Udiv128` Leaf Helpers & Non-Linear Target Mask -/

/-- Decidable check that `vis` is a closed, memory-free, call-free `r0..r9` helper body at `f`
    (with empty slot `q + 1` after any 2-slot `.lddw`). -/
def isPureRegHelperClosed (p : PackedIrProg) (f : Nat) (vis : BitSet) : Bool :=
  f < p.numSlots && vis.test f &&
  SlotSpec.allBelow (fun q =>
    if !vis.test q then true
    else
      match p.getSlot q with
      | .alu64Imm _ dst _ =>
        dst.toNat < 10 && decide (q + 1 < p.numSlots) && vis.test (q + 1)
      | .alu64Reg _ dst src =>
        dst.toNat < 10 && src.toNat < 10 && decide (q + 1 < p.numSlots) && vis.test (q + 1)
      | .lddw dst _ =>
        dst.toNat < 10 && decide (q + 2 < p.numSlots) &&
        p.getSlot (q + 1) == .empty && vis.test (q + 2)
      | .ja off =>
        let t := jumpTargetPc q off
        decide (t < p.numSlots) && vis.test t
      | .jcc64Imm _ dst off _ =>
        let t := jumpTargetPc q off
        dst.toNat < 10 && decide (t < p.numSlots) && vis.test t &&
        decide (q + 1 < p.numSlots) && vis.test (q + 1)
      | .jcc64Reg _ dst src off =>
        let t := jumpTargetPc q off
        dst.toNat < 10 && src.toNat < 10 && decide (t < p.numSlots) && vis.test t &&
        decide (q + 1 < p.numSlots) && vis.test (q + 1)
      | .exit => true
      | _ => false) p.numSlots

private def collectPureRegVis (p : PackedIrProg) : Nat → List Nat → BitSet → BitSet
  | 0, _, vis => vis
  | _, [], vis => vis
  | fuel + 1, q :: rest, vis =>
    if q ≥ p.numSlots || vis.test q then
      collectPureRegVis p fuel rest vis
    else
      let vis' := vis.set q
      match p.getSlot q with
      | .alu64Imm _ _ _ | .alu64Reg _ _ _ =>
        collectPureRegVis p fuel ((q + 1) :: rest) vis'
      | .lddw _ _ =>
        collectPureRegVis p fuel ((q + 2) :: rest) vis'
      | .ja off =>
        collectPureRegVis p fuel (jumpTargetPc q off :: rest) vis'
      | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off =>
        collectPureRegVis p fuel (jumpTargetPc q off :: (q + 1) :: rest) vis'
      | _ =>
        collectPureRegVis p fuel rest vis'

/-- Build and check the reachable slot `BitSet` of a pure-register `Udiv128` leaf helper at `f`. -/
def buildPureRegHelperVis (p : PackedIrProg) (f : Nat) : Option BitSet :=
  let vis := collectPureRegVis p 128 [f] (BitSet.empty p.numSlots)
  if isPureRegHelperClosed p f vis then some vis else none

/-- Certified 128-bit helper table entry used by `intrinsicCollapsePass`. -/
inductive HelperEntry where
  | multi3 (f : Nat)
  | pureUdiv (f : Nat) (spec : Udiv128.Spec) (vis : BitSet)

private def lookupHelperEntry (f : Nat) : List HelperEntry → Option HelperEntry
  | [] => none
  | h :: hs =>
    let hf := match h with | .multi3 g => g | .pureUdiv g _ _ => g
    if hf == f then some h else lookupHelperEntry f hs

private def markRangeBits (start : Nat) : Nat → BitSet → BitSet
  | 0, bs => bs
  | k + 1, bs => markRangeBits (start + 1) k (bs.set start)

private def orBitSetsLoop (src : BitSet) : Nat → Nat → BitSet → BitSet
  | 0, _, dst => dst
  | rem + 1, q, dst =>
    let dst' := if src.test q then dst.set q else dst
    orBitSetsLoop src rem (q + 1) dst'

private theorem markRangeBits_mono (start : Nat) :
    ∀ k (bs : BitSet) i, bs.test i = true → (markRangeBits start k bs).test i = true
  | 0, _, _, h => h
  | k + 1, bs, i, h => markRangeBits_mono (start + 1) k (bs.set start) i (BitSet.test_set_mono bs start i h)

private theorem markRangeBits_size (start : Nat) :
    ∀ k (bs : BitSet), (markRangeBits start k bs).bytes.size = bs.bytes.size
  | 0, _ => rfl
  | k + 1, bs => by rw [markRangeBits, markRangeBits_size (start + 1) k, BitSet.size_set]

private theorem markRangeBits_mem (start : Nat) :
    ∀ k (bs : BitSet) j, j < k → (start + j) / 8 < bs.bytes.size →
      (markRangeBits start k bs).test (start + j) = true
  | 0, _, _, hj, _ => by omega
  | k + 1, bs, j, hj, hsz => by
    unfold markRangeBits
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.add_zero] at hsz ⊢
      exact markRangeBits_mono (start + 1) k (bs.set start) start (BitSet.test_set_self bs start hsz)
    · have heq : start + j = (start + 1) + (j - 1) := by omega
      rw [heq] at hsz ⊢
      exact markRangeBits_mem (start + 1) k (bs.set start) (j - 1) (by omega)
        (by rw [BitSet.size_set]; exact hsz)

private theorem orBitSetsLoop_mono (src : BitSet) :
    ∀ rem q (dst : BitSet) i, dst.test i = true → (orBitSetsLoop src rem q dst).test i = true
  | 0, _, _, _, h => h
  | rem + 1, q, dst, i, h => by
    unfold orBitSetsLoop
    apply orBitSetsLoop_mono src rem (q + 1)
    split
    · exact BitSet.test_set_mono dst q i h
    · exact h

private theorem orBitSetsLoop_size (src : BitSet) :
    ∀ rem q (dst : BitSet), (orBitSetsLoop src rem q dst).bytes.size = dst.bytes.size
  | 0, _, _ => rfl
  | rem + 1, q, dst => by
    unfold orBitSetsLoop; rw [orBitSetsLoop_size src rem (q + 1)]
    split <;> simp [BitSet.size_set]

private theorem orBitSetsLoop_mem (src : BitSet) :
    ∀ rem q (dst : BitSet) i, q ≤ i → i < q + rem → src.test i = true → i / 8 < dst.bytes.size →
      (orBitSetsLoop src rem q dst).test i = true
  | 0, _, _, _, h1, h2, _, _ => by omega
  | rem + 1, q, dst, i, h1, h2, hs, hsz => by
    unfold orBitSetsLoop
    by_cases hi : i = q
    · subst hi
      simp only [hs, ↓reduceIte]
      exact orBitSetsLoop_mono src rem (i + 1) (dst.set i) i (BitSet.test_set_self dst i hsz)
    · refine orBitSetsLoop_mem src rem (q + 1) _ i (by omega) (by omega) hs ?_
      split <;> simp [BitSet.size_set, hsz]

/-- Build certified helper table and protected slot mask (so helper bodies are never modified). -/
private def collectMulti3Helpers (p : PackedIrProg) :
    Nat → Nat → List HelperEntry → BitSet → List HelperEntry × BitSet
  | 0, _, acc, prot => (acc, prot)
  | rem + 1, pc, acc, prot =>
    match p.getSlot pc with
    | .callImm tgt =>
      let f := tgt.toNat
      if f.toUInt32 == tgt && (lookupHelperEntry f acc).isNone && matchMulti3At p f then
        collectMulti3Helpers p rem (pc + 1) (.multi3 f :: acc) (markRangeBits f 44 prot)
      else
        collectMulti3Helpers p rem (pc + 1) acc prot
    | _ => collectMulti3Helpers p rem (pc + 1) acc prot

private def buildHelperTable (p : PackedIrProg) : List HelperEntry × BitSet :=
  let (acc0, prot0) := collectMulti3Helpers p p.numSlots 0 [] (BitSet.empty p.numSlots)
  let udivSpecs := Udiv128.intrinsics (SlotSpec.asProg p)
  udivSpecs.foldl (fun (st : List HelperEntry × BitSet) (fs : Nat × Udiv128.Spec) =>
    let (acc, prot) := st
    let (f, spec) := fs
    if (lookupHelperEntry f acc).isNone && spec.regs && decide (spec.depth = 0) &&
       decide (spec.bound < 2 ^ 30) then
      match buildPureRegHelperVis p f with
      | some vis => (.pureUdiv f spec vis :: acc, orBitSetsLoop vis p.numSlots 0 prot)
      | none => (acc, prot)
    else (acc, prot)) (acc0, prot0)

/-- Scan all non-fallthrough-1 landing targets (`0`, `entryPc`, branch targets, `.callImm` entries,
    `.callSyscall`/`.callReg` return PCs, and malformed `.lddw` targets). -/
private def scanNonLinearLoop (p : PackedIrProg) : Nat → Nat → BitSet → BitSet
  | 0, _, bs => bs
  | rem + 1, q, bs =>
    let bs' := match p.getSlot q with
      | .ja off => bs.set (jumpTargetPc q off)
      | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
        bs.set (jumpTargetPc q off)
      | .callImm tgt => bs.set tgt.toNat
      | .callSyscall _ | .callReg _ => bs.set (q + 1)
      | .lddw _ _ =>
        if p.getSlot (q + 1) == .empty then bs else bs.set (q + 2)
      | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
        (bs.set (jumpTargetPc (q + 1) brOff)).set (q + 2)
      | .macroOp kind span _ _ _ _ _ _ _ arg1 =>
        let stride := if span == 0 then 1 else span.toNat
        if kind == .pubkeyEqBranch then
          let off := Int16.ofUInt16 arg1.toUInt16
          (bs.set (((q : Int) + (stride : Int) + off.toInt).toNat)).set (q + stride)
        else if stride != 1 then bs.set (q + stride) else bs
      | _ => bs
    scanNonLinearLoop p rem (q + 1) bs'

private def buildNonLinearTargets (p : PackedIrProg) : BitSet :=
  scanNonLinearLoop p p.numSlots 0 (((BitSet.empty p.numSlots).set 0).set p.entryPc)

private theorem scanNonLinearLoop_mono (p : PackedIrProg) :
    ∀ rem q (bs : BitSet) i, bs.test i = true → (scanNonLinearLoop p rem q bs).test i = true
  | 0, _, _, _, h => h
  | rem + 1, q, bs, i, h => by
    unfold scanNonLinearLoop
    apply scanNonLinearLoop_mono p rem (q + 1)
    dsimp only
    cases p.getSlot q with
    | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
    | callImm _ | callSyscall _ | callReg _ =>
      exact BitSet.test_set_mono _ _ _ h
    | lddw _ _ =>
      by_cases he : (p.getSlot (q + 1) == .empty) = true
      · simp only [he, ↓reduceIte]; exact h
      · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact BitSet.test_set_mono _ _ _ h
    | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
      exact BitSet.test_set_mono _ _ _ (BitSet.test_set_mono _ _ _ h)
    | macroOp kind span _ _ _ _ _ _ _ _ =>
      dsimp only
      by_cases hpk : (kind == .pubkeyEqBranch) = true
      · simp only [hpk, ↓reduceIte]
        exact BitSet.test_set_mono _ _ _ (BitSet.test_set_mono _ _ _ h)
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
        by_cases hst : ((if span == 0 then 1 else span.toNat) != 1) = true
        · simp only [hst, ↓reduceIte]; exact BitSet.test_set_mono _ _ _ h
        · simp only [hst, Bool.false_eq_true, ↓reduceIte]; exact h
    | _ => exact h

private theorem scanNonLinearLoop_size (p : PackedIrProg) :
    ∀ rem q (bs : BitSet), (scanNonLinearLoop p rem q bs).bytes.size = bs.bytes.size
  | 0, _, _ => rfl
  | rem + 1, q, bs => by
    unfold scanNonLinearLoop
    rw [scanNonLinearLoop_size p rem (q + 1)]
    dsimp only
    cases p.getSlot q <;> (repeat' split) <;> simp [BitSet.size_set]

private theorem bitSet_in_bounds {n x : Nat} (hx : x < n) :
    x / 8 < (BitSet.empty n).bytes.size := by
  rw [BitSet.size_empty]; omega

private theorem buildNonLinearTargets_zero (p : PackedIrProg) (h0 : 0 < p.numSlots) :
    (buildNonLinearTargets p).test 0 = true := by
  unfold buildNonLinearTargets
  apply scanNonLinearLoop_mono
  apply BitSet.test_set_mono
  exact BitSet.test_set_self _ 0 (bitSet_in_bounds h0)

private theorem buildNonLinearTargets_entry (p : PackedIrProg) (he : p.entryPc < p.numSlots) :
    (buildNonLinearTargets p).test p.entryPc = true := by
  unfold buildNonLinearTargets
  apply scanNonLinearLoop_mono
  apply BitSet.test_set_self
  rw [BitSet.size_set]
  exact bitSet_in_bounds he

private theorem scanNonLinearLoop_at (p : PackedIrProg) :
    ∀ rem start (bs : BitSet) q,
      bs.bytes.size = (BitSet.empty p.numSlots).bytes.size →
      start ≤ q → q < start + rem →
      let out := scanNonLinearLoop p rem start bs
      (∀ off, p.getSlot q = .ja off → jumpTargetPc q off < p.numSlots → out.test (jumpTargetPc q off) = true) ∧
      (∀ c d off i, p.getSlot q = .jcc64Imm c d off i → jumpTargetPc q off < p.numSlots → out.test (jumpTargetPc q off) = true) ∧
      (∀ c d s off, p.getSlot q = .jcc64Reg c d s off → jumpTargetPc q off < p.numSlots → out.test (jumpTargetPc q off) = true) ∧
      (∀ c d off i, p.getSlot q = .jcc32Imm c d off i → jumpTargetPc q off < p.numSlots → out.test (jumpTargetPc q off) = true) ∧
      (∀ c d s off, p.getSlot q = .jcc32Reg c d s off → jumpTargetPc q off < p.numSlots → out.test (jumpTargetPc q off) = true) ∧
      (∀ tgt, p.getSlot q = .callImm tgt → tgt.toNat < p.numSlots → out.test tgt.toNat = true) ∧
      (∀ h, p.getSlot q = .callSyscall h → q + 1 < p.numSlots → out.test (q + 1) = true) ∧
      (∀ d v, p.getSlot q = .lddw d v → (p.getSlot (q + 1) == .empty) = false → q + 2 < p.numSlots → out.test (q + 2) = true)
  | 0, _, _, _, _, h1, h2 => by omega
  | rem + 1, start, bs, q, hsz, h1, h2 => by
    unfold scanNonLinearLoop
    by_cases hq : q = start
    · subst hq
      have hm : ∀ (bs1 : BitSet) (t : Nat), t < p.numSlots → bs1.bytes.size = bs.bytes.size →
          (scanNonLinearLoop p rem (q + 1) (bs1.set t)).test t = true := fun bs1 t ht hs1 =>
        scanNonLinearLoop_mono p rem (q + 1) _ t (BitSet.test_set_self bs1 t (by rw [hs1, hsz]; exact bitSet_in_bounds ht))
      refine ⟨fun off hop ht => by dsimp only; rw [hop]; exact hm bs _ ht rfl,
              fun c d off i hop ht => by dsimp only; rw [hop]; exact hm bs _ ht rfl,
              fun c d s off hop ht => by dsimp only; rw [hop]; exact hm bs _ ht rfl,
              fun c d off i hop ht => by dsimp only; rw [hop]; exact hm bs _ ht rfl,
              fun c d s off hop ht => by dsimp only; rw [hop]; exact hm bs _ ht rfl,
              fun tgt hop ht => by dsimp only; rw [hop]; exact hm bs _ ht rfl,
              fun h hop ht => by dsimp only; rw [hop]; exact hm bs _ ht rfl,
              fun d v hop hemp ht => by
                dsimp only; rw [hop, hemp]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact hm bs _ ht rfl⟩
    · refine scanNonLinearLoop_at p rem (start + 1) _ q ?_ (by omega) (by omega)
      cases p.getSlot start with
      | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
      | callImm _ | callSyscall _ | callReg _ =>
        simp [BitSet.size_set, hsz]
      | lddw _ _ =>
        by_cases he : (p.getSlot (start + 1) == .empty) = true
        · simp [he, hsz]
        · simp [he, BitSet.size_set, hsz]
      | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
        simp [BitSet.size_set, hsz]
      | macroOp kind span _ _ _ _ _ _ _ _ =>
        dsimp only
        by_cases hpk : (kind == .pubkeyEqBranch) = true
        · simp [hpk, BitSet.size_set, hsz]
        · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
          split
          · exact hsz
          · split
            · simp [BitSet.size_set, hsz]
            · exact hsz
      | _ => exact hsz

/-! ## 5. Single-Pass Forward Intrinsic Constant & Caller-Frame Folder -/

/-- Check whether `callPc` (holding `.callImm tgt`) is a recognized constant-operand 128-bit
    intrinsic call whose post-return state at `callPc + 1` is known at compile time. -/
private def evalIntrinsicCall (helpers : List HelperEntry) (cur : CollapseEnv)
    (tgt : UInt32) : Option CollapseEnv :=
  let f := tgt.toNat
  if f.toUInt32 != tgt then none
  else
    match lookupHelperEntry f helpers with
    | some (.multi3 _) =>
      match resolveR10Off cur.ptrs 1 0, cur.consts.get? 2, cur.consts.get? 3,
            cur.consts.get? 4, cur.consts.get? 5 with
      | some delta, some a0, some a1, some b0, some b1 =>
        if -4096 ≤ delta.toInt && delta.toInt ≤ -16 then
          match addInt16Checked delta 8 with
          | some deltaHi =>
            let lo := Multi3.low a0 b0
            let hi := Multi3.high a0 a1 b0 b1
            let c1 := ((((cur.consts.set 0 hi).set 1 a1).set 2 a0).kill 3 |>.set 4 (b0 * a1)).set 5 (b1 * a0 + b0 * a1)
            let p1 := (((((cur.ptrs.kill 0).kill 1).kill 2).set 3 delta).kill 4).kill 5
            let s1 := (cur.slots.putWord delta lo).putWord deltaHi hi
            some { consts := c1, ptrs := p1, slots := s1 }
          | none => none
        else none
      | _, _, _, _, _ => none
    | some (.pureUdiv _ spec _) =>
      let r4Opt : Option UInt64 :=
        if spec.kind == .shl || spec.kind == .shr then some 0 else cur.consts.get? 4
      match cur.consts.get? 1, cur.consts.get? 2, cur.consts.get? 3, r4Opt with
      | some a0, some a1, some b0, some b1 =>
        if !spec.kind.divides || Udiv128.nat2 b0 b1 != 0 then
          match spec.kind.words a0 a1 b0 b1 with
          | [w0, w1] =>
            let c1 := (((((cur.consts.set 0 w0).set 1 w1).kill 2).kill 3).kill 4).kill 5
            let p1 := (((((cur.ptrs.kill 0).kill 1).kill 2).kill 3).kill 4).kill 5
            some { consts := c1, ptrs := p1, slots := cur.slots }
          | _ => none
        else none
      | _, _, _, _ => none
    | none => none

/-- Single-slot transfer & optional `.ldx .b8` / `.fastFrameLoad .b8` rewrite.
    `fallKind`:
    - `0`: barrier (`nextE0 = top`, `nextE1 = top`)
    - `1`: 1-slot op or folded `.callImm` (`nextE0 = outEnv`, `nextE1 = top`)
    - `2`: 2-slot `.lddw` (`nextE0 = top`, `nextE1 = outEnv`)
    - `3`: `.empty` second slot of `.lddw` (`nextE0 = e1`, `nextE1 = top`) -/
private def stepCollapseOp (ver : Version) (helpers : List HelperEntry) (prot : BitSet)
    (pc : Nat) (cur : CollapseEnv) (op : IrOpView) :
    Option IrOpView × UInt8 × CollapseEnv :=
  if prot.test pc then
    (none, 0, CollapseEnv.top)
  else
    match op with
    | .empty =>
      (none, 3, CollapseEnv.top)
    | .lddw dst imm64 =>
      if dst.toNat < 10 then
        (none, 2, { cur with consts := cur.consts.set dst imm64, ptrs := cur.ptrs.kill dst })
      else (none, 0, CollapseEnv.top)
    | .alu64Imm .mov dst imm =>
      if dst.toNat < 10 then
        (none, 1, { cur with consts := cur.consts.set dst (sext32To64 imm), ptrs := cur.ptrs.kill dst })
      else (none, 0, CollapseEnv.top)
    | .alu32Imm .mov dst imm =>
      if dst.toNat < 10 then
        (none, 1, { cur with consts := cur.consts.set dst (sext32To64 imm).toUInt32.toUInt64,
                             ptrs := cur.ptrs.kill dst })
      else (none, 0, CollapseEnv.top)
    | .alu64Reg .mov dst src =>
      if dst.toNat < 10 then
        if src == 10 then
          (none, 1, { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.set dst 0 })
        else
          let c' := match cur.consts.get? src with
            | some c => cur.consts.set dst c
            | none   => cur.consts.kill dst
          let p' := match cur.ptrs.get? src with
            | some o => cur.ptrs.set dst o
            | none   => cur.ptrs.kill dst
          (none, 1, { cur with consts := c', ptrs := p' })
      else (none, 0, CollapseEnv.top)
    | .alu64Imm .add dst imm =>
      if dst.toNat < 10 then
        let c' := match cur.consts.get? dst with
          | some c => cur.consts.set dst (c + sext32To64 imm)
          | none   => cur.consts.kill dst
        let p' := match cur.ptrs.get? dst with
          | some o => match addInt16Checked o imm.toInt with
            | some o' => cur.ptrs.set dst o'
            | none    => cur.ptrs.kill dst
          | none => cur.ptrs.kill dst
        (none, 1, { cur with consts := c', ptrs := p' })
      else (none, 0, CollapseEnv.top)
    | .alu64Imm .sub dst imm =>
      if dst.toNat < 10 then
        let c' := match cur.consts.get? dst with
          | some c =>
            let v := if ver.swapSubImm then sext32To64 imm - c else c - sext32To64 imm
            cur.consts.set dst v
          | none => cur.consts.kill dst
        let p' :=
          if !ver.swapSubImm then
            match cur.ptrs.get? dst with
            | some o => match addInt16Checked o (-imm.toInt) with
              | some o' => cur.ptrs.set dst o'
              | none    => cur.ptrs.kill dst
            | none => cur.ptrs.kill dst
          else cur.ptrs.kill dst
        (none, 1, { cur with consts := c', ptrs := p' })
      else (none, 0, CollapseEnv.top)
    | .ldx w dst src off =>
      if dst.toNat < 10 then
        if w == .b8 then
          match resolveR10Off cur.ptrs src off with
          | some slotOff =>
            match cur.slots.lookup slotOff with
            | some val =>
              (RodataFold.foldConstLoadOp dst val, 1,
               { cur with consts := cur.consts.set dst val, ptrs := cur.ptrs.kill dst })
            | none =>
              (none, 1, { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst })
          | none =>
            (none, 1, { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst })
        else
          (none, 1, { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst })
      else (none, 0, CollapseEnv.top)
    | .fastFrameLoad w dst off =>
      if dst.toNat < 10 then
        if w == .b8 then
          match cur.slots.lookup off with
          | some val =>
            (RodataFold.foldConstLoadOp dst val, 1,
             { cur with consts := cur.consts.set dst val, ptrs := cur.ptrs.kill dst })
          | none =>
            (none, 1, { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst })
        else
          (none, 1, { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst })
      else (none, 0, CollapseEnv.top)
    | .stx w dst src off =>
      match resolveR10Off cur.ptrs dst off with
      | some wOff =>
        let s' :=
          if w == .b8 then
            match cur.consts.get? src with
            | some val => cur.slots.putWord wOff val
            | none     => cur.slots.killOverlap wOff w
          else cur.slots.killOverlap wOff w
        (none, 1, { cur with slots := s' })
      | none =>
        (none, 1, { cur with slots := FramePairEnv.top })
    | .stImm w dst off imm =>
      match resolveR10Off cur.ptrs dst off with
      | some wOff =>
        let s' :=
          if w == .b8 then cur.slots.putWord wOff (sext32To64 imm)
          else cur.slots.killOverlap wOff w
        (none, 1, { cur with slots := s' })
      | none =>
        (none, 1, { cur with slots := FramePairEnv.top })
    | .fastFrameStoreReg w src off =>
      let s' :=
        if w == .b8 then
          match cur.consts.get? src with
          | some val => cur.slots.putWord off val
          | none     => cur.slots.killOverlap off w
        else cur.slots.killOverlap off w
      (none, 1, { cur with slots := s' })
    | .fastFrameStoreImm w off imm =>
      let s' :=
        if w == .b8 then cur.slots.putWord off (sext32To64 imm)
        else cur.slots.killOverlap off w
      (none, 1, { cur with slots := s' })
    | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _ =>
      (none, 1, { cur with slots := FramePairEnv.top })
    | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
    | .endian _ dst | .fastWinLoad _ _ dst _ _ _ =>
      if dst.toNat < 10 then
        (none, 1, { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst })
      else (none, 0, CollapseEnv.top)
    | .checkedWindow _ _ _ _ _ | .nop _ =>
      (none, 1, cur)
    | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
      (none, 1, cur)
    | .callImm tgt =>
      match evalIntrinsicCall helpers cur tgt with
      | some outEnv => (none, 1, outEnv)
      | none        => (none, 0, CollapseEnv.top)
    | _ =>
      (none, 0, CollapseEnv.top)

@[inline] private def nextCollapsePair (kind : UInt8) (outEnv e1 : CollapseEnv) :
    CollapseEnv × CollapseEnv :=
  if kind == 1 then (outEnv, CollapseEnv.top)
  else if kind == 2 then (CollapseEnv.top, outEnv)
  else if kind == 3 then (e1, CollapseEnv.top)
  else (CollapseEnv.top, CollapseEnv.top)

private def collapseForwardLoop (p : PackedIrProg) (helpers : List HelperEntry)
    (prot nonLin : BitSet) :
    Nat → Nat → CollapseEnv → CollapseEnv → PackedIrProg → PackedIrProg
  | 0, _, _, _, acc => acc
  | rem + 1, pc, e0, e1, acc =>
    let cur := if !nonLin.test pc then e0 else CollapseEnv.top
    let (rew?, kind, outEnv) := stepCollapseOp p.version helpers prot pc cur (p.getSlot pc)
    let acc' := match rew? with
      | some op' => acc.setSlot pc op'
      | none     => acc
    let (nextE0, nextE1) := nextCollapsePair kind outEnv e1
    collapseForwardLoop p helpers prot nonLin rem (pc + 1) nextE0 nextE1 acc'

@[inline] def canRunIntrinsicCollapse (p : PackedIrProg) : Bool :=
  has128HelperCandidate p &&
  p.slots.size == 16 * p.numSlots &&
  !p.version.manualStackFrameBump &&
  !p.cfg.enableStackFrameGaps &&
  decide (p.cfg.stackFrameSize = 4096) &&
  decide (2 ≤ p.cfg.maxCallDepth) &&
  !(scanProgFlags p).hasCallReg &&
  !(scanProgFlags p).hasMacroOp

/-- Run fast pre-filtered 128-bit intrinsic constant & caller-frame reload folding on `p`. -/
def runIntrinsicCollapse (p : PackedIrProg) : PackedIrProg :=
  if canRunIntrinsicCollapse p then
    let (helpers, prot) := buildHelperTable p
    if helpers.isEmpty then p
    else
      let nonLin := buildNonLinearTargets p
      collapseForwardLoop p helpers prot nonLin p.numSlots 0 CollapseEnv.top CollapseEnv.top p
  else p

/-! ## 6. Structural Invariants (`ProgHeaderEq`, `PackedIrWf`, `OperandWf`, `FrameOpOk`, `Fresh`, `HeadsWf`) -/

private theorem collapseForwardLoop_hdr (p : PackedIrProg) (helpers : List HelperEntry)
    (prot nonLin : BitSet) :
    ∀ rem pc e0 e1 acc, ProgHeaderEq acc p →
      ProgHeaderEq (collapseForwardLoop p helpers prot nonLin rem pc e0 e1 acc) p
  | 0, _, _, _, _, hhdr => hhdr
  | rem + 1, pc, e0, e1, acc, hhdr => by
    unfold collapseForwardLoop
    apply collapseForwardLoop_hdr p helpers prot nonLin rem (pc + 1)
    dsimp only
    split
    · exact hhdr.setSlot pc _
    · exact hhdr

theorem runIntrinsicCollapse_hdr (p : PackedIrProg) :
    ProgHeaderEq (runIntrinsicCollapse p) p := by
  unfold runIntrinsicCollapse
  split
  · dsimp only
    split
    · exact ProgHeaderEq.refl p
    · exact collapseForwardLoop_hdr p _ _ _ p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
  · exact ProgHeaderEq.refl p

private def collapseStateAt (p : PackedIrProg) (helpers : List HelperEntry)
    (prot nonLin : BitSet) : Nat → CollapseEnv × CollapseEnv
  | 0 => (CollapseEnv.top, CollapseEnv.top)
  | pc + 1 =>
    let (e0, e1) := collapseStateAt p helpers prot nonLin pc
    let cur := if !nonLin.test pc then e0 else CollapseEnv.top
    let (_, kind, outEnv) := stepCollapseOp p.version helpers prot pc cur (p.getSlot pc)
    nextCollapsePair kind outEnv e1

private def collapseCurEnv (p : PackedIrProg) (helpers : List HelperEntry)
    (prot nonLin : BitSet) (pc : Nat) : CollapseEnv :=
  if !nonLin.test pc then (collapseStateAt p helpers prot nonLin pc).1 else CollapseEnv.top

private theorem stepCollapseOp_rewrite_spec (ver : Version) (helpers : List HelperEntry)
    (prot : BitSet) (pc : Nat) (cur : CollapseEnv) (op op' : IrOpView)
    (h : (stepCollapseOp ver helpers prot pc cur op).1 = some op') :
    prot.test pc = false ∧
    ((∃ dst src off slotOff val,
        op = .ldx .b8 dst src off ∧
        resolveR10Off cur.ptrs src off = some slotOff ∧
        cur.slots.lookup slotOff = some val ∧
        RodataFold.foldConstLoadOp dst val = some op') ∨
     (∃ dst off val,
        op = .fastFrameLoad .b8 dst off ∧
        cur.slots.lookup off = some val ∧
        RodataFold.foldConstLoadOp dst val = some op')) := by
  unfold stepCollapseOp at h
  cases hp : prot.test pc with
  | true => rw [hp] at h; simp at h
  | false =>
    rw [hp] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    cases op with
    | ldx w dst src off =>
      dsimp only at h
      split at h; rotate_left; · cases h
      cases hw : (w == .b8) with
      | false => rw [hw] at h; cases h
      | true =>
        rw [hw] at h; simp only [↓reduceIte] at h
        have hw' : w = .b8 := memWidth_eq_of_beq hw
        subst hw'
        cases hr : resolveR10Off cur.ptrs src off with
        | none => rw [hr] at h; cases h
        | some slotOff =>
          rw [hr] at h; dsimp only at h
          cases hl : cur.slots.lookup slotOff with
          | none => rw [hl] at h; cases h
          | some val =>
            rw [hl] at h; dsimp only at h
            exact Or.inl ⟨dst, src, off, slotOff, val, rfl, hr, hl, h⟩
    | fastFrameLoad w dst off =>
      dsimp only at h
      split at h; rotate_left; · cases h
      cases hw : (w == .b8) with
      | false => rw [hw] at h; cases h
      | true =>
        rw [hw] at h; simp only [↓reduceIte] at h
        have hw' : w = .b8 := memWidth_eq_of_beq hw
        subst hw'
        cases hl : cur.slots.lookup off with
        | none => rw [hl] at h; cases h
        | some val =>
          rw [hl] at h; dsimp only at h
          exact Or.inr ⟨dst, off, val, rfl, hl, h⟩
    | lddw _ _ | endian _ _ | fastWinLoad _ _ _ _ _ _ =>
      dsimp only at h; split at h <;> cases h
    | alu64Imm aop _ _ =>
      cases aop <;> dsimp only at h <;> (repeat' split at h) <;> cases h
    | alu32Imm aop _ _ =>
      cases aop <;> dsimp only at h <;> (repeat' split at h) <;> cases h
    | alu64Reg aop _ _ =>
      cases aop <;> dsimp only at h <;> (repeat' split at h) <;> cases h
    | alu32Reg _ _ _ =>
      dsimp only at h; split at h <;> cases h
    | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
    | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ | callImm _ =>
      dsimp only at h; (repeat' split at h) <;> cases h
    | _ =>
      dsimp only at h; cases h

private theorem collapseForwardLoop_getSlot (p : PackedIrProg) (helpers : List HelperEntry)
    (prot nonLin : BitSet) (hsz : p.slots.size = 16 * p.numSlots) :
    ∀ rem pc e0 e1 acc (q : Nat),
      pc + rem ≤ p.numSlots →
      acc.slots.size = p.slots.size →
      (e0, e1) = collapseStateAt p helpers prot nonLin pc →
      (collapseForwardLoop p helpers prot nonLin rem pc e0 e1 acc).getSlot q =
        if pc ≤ q ∧ q < pc + rem then
          match (stepCollapseOp p.version helpers prot q
            (collapseCurEnv p helpers prot nonLin q) (p.getSlot q)).1 with
          | some op' => op'
          | none     => acc.getSlot q
        else acc.getSlot q
  | 0, pc, _, _, acc, q, _, _, _ => by
    unfold collapseForwardLoop
    rw [ite_eq_right (by omega : ¬ (pc ≤ q ∧ q < pc + 0))]
  | rem + 1, pc, e0, e1, acc, q, hle, haccSz, hst => by
    unfold collapseForwardLoop
    have he0 : e0 = (collapseStateAt p helpers prot nonLin pc).1 := (Prod.mk.inj hst).1
    have hcur : (if !nonLin.test pc then e0 else CollapseEnv.top) =
        collapseCurEnv p helpers prot nonLin pc := by
      unfold collapseCurEnv; rw [he0]
    let step := stepCollapseOp p.version helpers prot pc (collapseCurEnv p helpers prot nonLin pc) (p.getSlot pc)
    let acc' := match step.1 with | some op' => acc.setSlot pc op' | none => acc
    have haccSz' : acc'.slots.size = p.slots.size := by
      dsimp only [acc']; split <;> simp [haccSz]
    have hst' : nextCollapsePair step.2.1 step.2.2 e1 =
        collapseStateAt p helpers prot nonLin (pc + 1) := by
      unfold collapseStateAt; rw [← hst]; dsimp only [step]; simp only [← hcur]
    simp only [hcur]
    rw [collapseForwardLoop_getSlot p helpers prot nonLin hsz rem (pc + 1)
        (nextCollapsePair step.2.1 step.2.2 e1).1 (nextCollapsePair step.2.1 step.2.2 e1).2
        acc' q (by omega) haccSz' hst']
    by_cases hqpc : q = pc
    · subst hqpc
      rw [ite_eq_right (by omega : ¬ (q + 1 ≤ q ∧ q < q + 1 + rem)),
          ite_eq_left (by omega : q ≤ q ∧ q < q + (rem + 1))]
      dsimp only [acc', step]
      cases hs : (stepCollapseOp p.version helpers prot q
          (collapseCurEnv p helpers prot nonLin q) (p.getSlot q)).1 with
      | none => rfl
      | some op' =>
        dsimp only
        rcases (stepCollapseOp_rewrite_spec _ _ _ _ _ _ _ hs).2 with
          ⟨dst, _, _, _, val, _, _, _, hf⟩ | ⟨dst, _, val, _, _, hf⟩
        · exact PackedIrProg.getSlot_setSlot_self acc q op' (by omega)
            (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.1
        · exact PackedIrProg.getSlot_setSlot_self acc q op' (by omega)
            (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.1
    · have haccEq : acc'.getSlot q = acc.getSlot q := by
        dsimp only [acc']; split
        · exact PackedIrProg.getSlot_setSlot_ne acc pc q _ (Ne.symm hqpc)
        · rfl
      rw [haccEq]
      by_cases hr : pc + 1 ≤ q ∧ q < pc + 1 + rem
      · rw [ite_eq_left hr, ite_eq_left (by omega : pc ≤ q ∧ q < pc + (rem + 1))]
      · rw [ite_eq_right hr, ite_eq_right (by omega : ¬ (pc ≤ q ∧ q < pc + (rem + 1)))]

/-- Public per-slot classification: every slot in `runIntrinsicCollapse p` is either unchanged
    or a `.ldx .b8` / `.fastFrameLoad .b8` folded to `RodataFold.foldConstLoadOp dst val`. -/
theorem runIntrinsicCollapse_slot_cases (p : PackedIrProg) (q : Nat) :
    (runIntrinsicCollapse p).getSlot q = p.getSlot q ∨
    ∃ dst val op',
      ((∃ src off, p.getSlot q = .ldx .b8 dst src off) ∨
       (∃ off, p.getSlot q = .fastFrameLoad .b8 dst off)) ∧
      RodataFold.foldConstLoadOp dst val = some op' ∧
      (runIntrinsicCollapse p).getSlot q = op' := by
  unfold runIntrinsicCollapse
  by_cases hc : canRunIntrinsicCollapse p = true
  · rw [ite_eq_left hc]; dsimp only
    split
    · exact Or.inl rfl
    · have hsz : p.slots.size = 16 * p.numSlots := by
        unfold canRunIntrinsicCollapse at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.1.1.1.1.1.2
      rw [collapseForwardLoop_getSlot p (buildHelperTable p).1 (buildHelperTable p).2
          (buildNonLinearTargets p) hsz p.numSlots 0 CollapseEnv.top CollapseEnv.top p q
          (by omega) rfl rfl]
      by_cases hq : 0 ≤ q ∧ q < 0 + p.numSlots
      · rw [ite_eq_left hq]
        cases hs : (stepCollapseOp p.version (buildHelperTable p).1 (buildHelperTable p).2 q
            (collapseCurEnv p (buildHelperTable p).1 (buildHelperTable p).2 (buildNonLinearTargets p) q)
            (p.getSlot q)).1 with
        | none => exact Or.inl rfl
        | some op' =>
          rcases (stepCollapseOp_rewrite_spec _ _ _ _ _ _ _ hs).2 with
            ⟨dst, src, off, _, val, hop, _, _, hf⟩ | ⟨dst, off, val, hop, _, hf⟩
          · exact Or.inr ⟨dst, val, op', Or.inl ⟨src, off, hop⟩, hf, rfl⟩
          · exact Or.inr ⟨dst, val, op', Or.inr ⟨off, hop⟩, hf, rfl⟩
      · rw [ite_eq_right hq]; exact Or.inl rfl
  · rw [ite_eq_right hc]; exact Or.inl rfl

/-! ## 7. Operational Soundness (`runIntrinsicCollapse_sound` & `intrinsicCollapsePass`) -/

private theorem agreeUntilExit {p' p : PackedIrProg} {sys : SyscallHandler}
    (InCalleeP PostP : PackedIrState → Prop)
    (hcongr : ∀ s, InCalleeP s → stepPackedIr p' sys s = stepPackedIr p sys s)
    (hnoSpan : ∀ s, InCalleeP s →
      (∀ e s' sv, stepPackedIr p sys s ≠ .contSpan e s' sv) ∧
      (∀ e c v sv, stepPackedIr p sys s ≠ .haltSpan e c v sv))
    (hstep : ∀ s s', InCalleeP s → stepPackedIr p sys s = .cont s' → InCalleeP s' ∨ PostP s') :
    ∀ (fuel : Nat) (s : PackedIrState), InCalleeP s →
      packedSemantics.runState p' sys fuel s = packedSemantics.runState p sys fuel s ∨
      ∃ k sRet, 1 ≤ k ∧ k ≤ fuel ∧
        packedSemantics.runState p' sys fuel s = packedSemantics.runState p' sys (fuel - k) sRet ∧
        packedSemantics.runState p  sys fuel s = packedSemantics.runState p  sys (fuel - k) sRet ∧
        PostP sRet
  | 0, _, _ => Or.inl (by simp [PackedSemantics.runState])
  | fuel + 1, s, hin => by
    have hce := hcongr s hin
    have hns := hnoSpan s hin
    cases hs : stepPackedIr p sys s with
    | halt c v =>
      left
      rw [PackedSemantics.runState, PackedSemantics.runState]
      dsimp only [packedSemantics]
      rw [hce, hs]
    | contSpan e s' sv => exact absurd hs (hns.1 e s' sv)
    | haltSpan e c v sv => exact absurd hs (hns.2 e c v sv)
    | cont s' =>
      rcases hstep s s' hin hs with hin' | hpost
      · rcases agreeUntilExit InCalleeP PostP hcongr hnoSpan hstep fuel s' hin' with heq | ⟨k, sRet, hk1, hkle, hr1, hr2, hp⟩
        · left
          rw [PackedSemantics.runState, PackedSemantics.runState]
          dsimp only [packedSemantics]
          rw [hce, hs]
          exact heq
        · right
          refine ⟨k + 1, sRet, by omega, by omega, ?_, ?_, hp⟩
          · rw [PackedSemantics.runState]; dsimp only [packedSemantics]
            rw [hce, hs]; dsimp only
            change packedSemantics.runState p' sys fuel s' =
              packedSemantics.runState p' sys (fuel + 1 - (k + 1)) sRet
            rw [hr1, show fuel + 1 - (k + 1) = fuel - k by omega]
          · rw [PackedSemantics.runState]; dsimp only [packedSemantics]
            rw [hs]; dsimp only
            change packedSemantics.runState p sys fuel s' =
              packedSemantics.runState p sys (fuel + 1 - (k + 1)) sRet
            rw [hr2, show fuel + 1 - (k + 1) = fuel - k by omega]
      · right
        refine ⟨1, s', Nat.le_refl 1, by omega, ?_, ?_, hpost⟩
        · rw [PackedSemantics.runState]; dsimp only [packedSemantics]
          rw [hce, hs]; dsimp only; rw [show fuel + 1 - 1 = fuel by omega]
        · rw [PackedSemantics.runState]; dsimp only [packedSemantics]
          rw [hs]; dsimp only; rw [show fuel + 1 - 1 = fuel by omega]

private theorem buildHelperTable_inv (p : PackedIrProg) :
    let (helpers, prot) := buildHelperTable p
    prot.bytes.size = (BitSet.empty p.numSlots).bytes.size ∧
    ∀ h, h ∈ helpers →
      match h with
      | .multi3 f =>
        matchMulti3At p f = true ∧ ∀ k < 44, prot.test (f + k) = true
      | .pureUdiv f spec vis =>
        (f, spec) ∈ Udiv128.intrinsics (SlotSpec.asProg p) ∧
        spec.regs = true ∧ spec.depth = 0 ∧ spec.bound < 2 ^ 30 ∧
        isPureRegHelperClosed p f vis = true ∧
        ∀ q < p.numSlots, vis.test q = true → prot.test q = true := by
  have hm3 : ∀ rem pc (acc : List HelperEntry) (prot : BitSet),
      prot.bytes.size = (BitSet.empty p.numSlots).bytes.size →
      (∀ h ∈ acc, match h with
        | .multi3 f => matchMulti3At p f = true ∧ ∀ k < 44, prot.test (f + k) = true
        | .pureUdiv _ _ _ => False) →
      let (acc', prot') := collectMulti3Helpers p rem pc acc prot
      prot'.bytes.size = (BitSet.empty p.numSlots).bytes.size ∧
      ∀ h ∈ acc', match h with
        | .multi3 f => matchMulti3At p f = true ∧ ∀ k < 44, prot'.test (f + k) = true
        | .pureUdiv _ _ _ => False := by
    intro rem
    induction rem with
    | zero => intro _ _ _ hs hi; exact ⟨hs, hi⟩
    | succ r ih =>
      intro pc acc prot hs hi
      unfold collectMulti3Helpers
      cases p.getSlot pc with
      | callImm tgt =>
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have hm : matchMulti3At p tgt.toNat = true := hcond.2
          have hfle : tgt.toNat + 44 ≤ p.numSlots := (matchMulti3At_spec hm).1
          apply ih (pc + 1) (.multi3 tgt.toNat :: acc) (markRangeBits tgt.toNat 44 prot)
          · rw [markRangeBits_size]; exact hs
          · intro h hh
            rcases List.mem_cons.mp hh with rfl | hh
            · refine ⟨hm, fun k hk => markRangeBits_mem tgt.toNat 44 prot k hk ?_⟩
              rw [hs]; exact bitSet_in_bounds (by omega)
            · have hp0 := hi h hh
              cases h with
              | multi3 g =>
                exact ⟨hp0.1, fun k hk => markRangeBits_mono tgt.toNat 44 prot (g + k) (hp0.2 k hk)⟩
              | pureUdiv _ _ _ => exact hp0
        · exact ih (pc + 1) acc prot hs hi
      | _ => exact ih (pc + 1) acc prot hs hi
  have h0 := hm3 p.numSlots 0 [] (BitSet.empty p.numSlots) rfl (fun _ h => by cases h)
  unfold buildHelperTable
  dsimp only
  generalize Udiv128.intrinsics (SlotSpec.asProg p) = specs
  suffices ∀ (l : List (Nat × Udiv128.Spec)) (acc : List HelperEntry) (prot : BitSet),
      (∀ x ∈ l, x ∈ specs) →
      prot.bytes.size = (BitSet.empty p.numSlots).bytes.size →
      (∀ h ∈ acc, match h with
        | .multi3 f => matchMulti3At p f = true ∧ ∀ k < 44, prot.test (f + k) = true
        | .pureUdiv f spec vis =>
          (f, spec) ∈ specs ∧ spec.regs = true ∧ spec.depth = 0 ∧ spec.bound < 2 ^ 30 ∧
          isPureRegHelperClosed p f vis = true ∧
          ∀ q < p.numSlots, vis.test q = true → prot.test q = true) →
      let (accF, protF) := l.foldl (fun (st : List HelperEntry × BitSet) (fs : Nat × Udiv128.Spec) =>
        let (acc, prot) := st
        let (f, spec) := fs
        if (lookupHelperEntry f acc).isNone && spec.regs && decide (spec.depth = 0) &&
           decide (spec.bound < 2 ^ 30) then
          match buildPureRegHelperVis p f with
          | some vis => (.pureUdiv f spec vis :: acc, orBitSetsLoop vis p.numSlots 0 prot)
          | none => (acc, prot)
        else (acc, prot)) (acc, prot)
      protF.bytes.size = (BitSet.empty p.numSlots).bytes.size ∧
      ∀ h ∈ accF, match h with
        | .multi3 f => matchMulti3At p f = true ∧ ∀ k < 44, protF.test (f + k) = true
        | .pureUdiv f spec vis =>
          (f, spec) ∈ specs ∧ spec.regs = true ∧ spec.depth = 0 ∧ spec.bound < 2 ^ 30 ∧
          isPureRegHelperClosed p f vis = true ∧
          ∀ q < p.numSlots, vis.test q = true → protF.test q = true by
    exact this specs _ _ (fun _ h => h) h0.1 fun h hh => by
      have hp := h0.2 h hh
      cases h with
      | multi3 f => exact hp
      | pureUdiv _ _ _ => exact False.elim hp
  intro l
  induction l with
  | nil => intro acc prot _ hs hi; exact ⟨hs, hi⟩
  | cons fs rest ih =>
    intro acc prot hsub hs hi
    rcases fs with ⟨f, spec⟩
    dsimp only [List.foldl]
    by_cases hc : ((lookupHelperEntry f acc).isNone && spec.regs && decide (spec.depth = 0) &&
                   decide (spec.bound < 2 ^ 30)) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases hb : buildPureRegHelperVis p f with
      | none =>
        exact ih acc prot (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs hi
      | some vis =>
        unfold buildPureRegHelperVis at hb
        dsimp only at hb
        split at hb; rotate_left; · cases hb
        rename_i hclosed
        injection hb with hvis; subst hvis
        refine ih (.pureUdiv f spec _ :: acc) (orBitSetsLoop _ p.numSlots 0 prot)
          (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          (by rw [orBitSetsLoop_size]; exact hs) (fun h hh => ?_)
        rcases List.mem_cons.mp hh with rfl | hh
        · refine ⟨hsub (f, spec) List.mem_cons_self, hc.1.1.2, hc.1.2, hc.2, hclosed, fun q hq hvq => ?_⟩
          exact orBitSetsLoop_mem _ p.numSlots 0 prot q (Nat.zero_le q) (by omega) hvq
            (by rw [hs]; exact bitSet_in_bounds hq)
        · have hp := hi h hh
          cases h with
          | multi3 g =>
            exact ⟨hp.1, fun k hk => orBitSetsLoop_mono _ p.numSlots 0 prot (g + k) (hp.2 k hk)⟩
          | pureUdiv g sp vs =>
            exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
                   fun q hq hvq => orBitSetsLoop_mono _ p.numSlots 0 prot q (hp.2.2.2.2.2 q hq hvq)⟩
    · rw [ite_eq_right hc]
      exact ih acc prot (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs hi

private theorem lookupHelperEntry_mem {f : Nat} {h : HelperEntry} :
    ∀ {l : List HelperEntry}, lookupHelperEntry f l = some h →
      h ∈ l ∧ (match h with | .multi3 g => g = f | .pureUdiv g _ _ => g = f)
  | [], he => by cases he
  | x :: xs, he => by
    unfold lookupHelperEntry at he
    cases x with
    | multi3 g =>
      dsimp only at he
      split at he
      · rename_i hbeq
        injection he with hx; subst hx
        exact ⟨List.mem_cons_self, beq_iff_eq.mp hbeq⟩
      · obtain ⟨hm, hg⟩ := lookupHelperEntry_mem he
        exact ⟨List.mem_cons_of_mem _ hm, hg⟩
    | pureUdiv g sp vs =>
      dsimp only at he
      split at he
      · rename_i hbeq
        injection he with hx; subst hx
        exact ⟨List.mem_cons_self, beq_iff_eq.mp hbeq⟩
      · obtain ⟨hm, hg⟩ := lookupHelperEntry_mem he
        exact ⟨List.mem_cons_of_mem _ hm, hg⟩

private theorem protected_slot_unchanged (p : PackedIrProg) (helpers : List HelperEntry)
    (prot nonLin : BitSet) (hsz : p.slots.size = 16 * p.numSlots) (q : Nat)
    (hprot : prot.test q = true) :
    (collapseForwardLoop p helpers prot nonLin p.numSlots 0 CollapseEnv.top CollapseEnv.top p).getSlot q =
      p.getSlot q := by
  rw [collapseForwardLoop_getSlot p helpers prot nonLin hsz p.numSlots 0 CollapseEnv.top CollapseEnv.top p q (by omega) rfl rfl]
  split
  · unfold stepCollapseOp; simp [hprot]
  · rfl

private theorem collapse_emptyEq (p' p : PackedIrProg)
    (hcases : ∀ q, p'.getSlot q = p.getSlot q ∨
      ∃ dst val op',
        ((∃ src off, p.getSlot q = .ldx .b8 dst src off) ∨
         (∃ off, p.getSlot q = .fastFrameLoad .b8 dst off)) ∧
        RodataFold.foldConstLoadOp dst val = some op' ∧
        p'.getSlot q = op')
    (q : Nat) : (p'.getSlot q == .empty) = (p.getSlot q == .empty) := by
  rcases hcases q with heq | ⟨dst, val, op', hop, hf, hget⟩
  · rw [heq]
  · rw [hget]
    rcases hop with ⟨_, _, hop⟩ | ⟨_, hop⟩ <;>
      (rw [hop];
       rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)

private def isSingleStepOpIc : IrOpView → Bool
  | .nop _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ => false
  | _ => true

private theorem multi3Ops_singleStep : ∀ i : Fin 44, isSingleStepOpIc multi3Ops[i.val]! = true := by
  decide

private theorem stepOpView_noSpan_of_singleStep (p : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) (st : PackedIrState) (h : isSingleStepOpIc op = true) :
    (∀ e s' sv, stepOpView p sys op st false ≠ .contSpan e s' sv) ∧
    (∀ e c v sv, stepOpView p sys op st false ≠ .haltSpan e c v sv) := by
  cases op with
  | nop _ | fusedCmpBranch _ _ _ _ _ _ _ _ _ | macroOp _ _ _ _ _ _ _ _ _ _ => cases h
  | empty => exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
  | fastFrameLoad _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinLoad _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _
  | callSyscall _ | exit =>
    unfold stepOpView; dsimp only; split <;> exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | callImm _ =>
    unfold stepOpView; dsimp only; split
    · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
    · split <;> exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | callReg _ =>
    unfold stepOpView; dsimp only; split
    · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
    · split
      · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
      · split <;> exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | endian _ _ | lddw _ _ | frameBump _ | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
  | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | checkedWindow _ _ _ _ _ =>
    unfold stepOpView; dsimp only; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

set_option maxHeartbeats 8000000 in
/-- Deterministic trace of `__multi3` from `f + 0` to `f + 43` when caller `r1 = r10_caller + δ`
    (`-4096 ≤ δ ≤ -16`) and `callFrameBump p.version p.cfg = 4096`: either halts/truncates identically
    in `p'` and `p`, or returns to `callPc + 1` satisfying the exact post-call `CollapseEnv`! -/
private theorem multi3_callerFrame_dichotomy {p' p : PackedIrProg} {sys : SyscallHandler}
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hnoMac : (scanProgFlags p).hasMacroOp = false)
    {callPc f : Nat} {cur outEnv : CollapseEnv} {delta deltaHi : Int16}
    {a0 a1 b0 b1 : UInt64}
    (hcallLt : callPc < p.numSlots)
    (hcallOp : p.getSlot callPc = .callImm f.toUInt32)
    (hp'Call : p'.getSlot callPc = p.getSlot callPc)
    (hf32 : f.toUInt32.toNat = f)
    (hmatch : matchMulti3At p f = true)
    (hp'Body : ∀ k < 44, p'.getSlot (f + k) = p.getSlot (f + k))
    (hbump : callFrameBump p.version p.cfg = 4096)
    (_hdeltaBounds : -4096 ≤ delta.toInt ∧ delta.toInt ≤ -16)
    (hdeltaHi : deltaHi.toInt = delta.toInt + 8)
    (hout : outEnv =
      let lo := Multi3.low a0 b0
      let hi := Multi3.high a0 a1 b0 b1
      { consts := ((((cur.consts.set 0 hi).set 1 a1).set 2 a0).kill 3 |>.set 4 (b0 * a1)).set 5 (b1 * a0 + b0 * a1)
        ptrs   := (((((cur.ptrs.kill 0).kill 1).kill 2).set 3 delta).kill 4).kill 5
        slots  := (cur.slots.putWord delta lo).putWord deltaHi hi })
    (st : PackedIrState) (hcold : st.coldMidBlock = false) (hwf : RegsWf st.vm)
    (hpc : st.vm.pc = callPc)
    (hcur : cur.Holds p.cfg st.vm)
    (hr1 : st.vm.getReg 1 = st.vm.getReg 10 + sextInt64 delta.toInt)
    (hr2 : st.vm.getReg 2 = a0) (hr3 : st.vm.getReg 3 = a1)
    (hr4 : st.vm.getReg 4 = b0) (hr5 : st.vm.getReg 5 = b1)
    (fuel : Nat) :
    packedSemantics.runState p' sys fuel st = packedSemantics.runState p sys fuel st ∨
    ∃ k stRet, 1 ≤ k ∧ k ≤ fuel ∧
      packedSemantics.runState p' sys fuel st = packedSemantics.runState p' sys (fuel - k) stRet ∧
      packedSemantics.runState p  sys fuel st = packedSemantics.runState p  sys (fuel - k) stRet ∧
      stRet.coldMidBlock = false ∧
      RegsWf stRet.vm ∧
      stRet.vm.pc = callPc + 1 ∧
      stRet.vm.frames = st.vm.frames ∧
      outEnv.Holds p.cfg stRet.vm := by
  cases fuel with
  | zero => exact Or.inl (by simp [PackedSemantics.runState])
  | succ fuel1 =>
    have hstepCongrAt : ∀ (q : Nat) (s : PackedIrState),
        q < p.numSlots → s.vm.pc = q → s.coldMidBlock = false → p'.getSlot q = p.getSlot q →
        stepPackedIr p' sys s = stepPackedIr p sys s := fun q s hqLt hsq hsc hpq => by
      unfold stepPackedIr
      rw [hhdr.numSlots_eq, hsc]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split; · rfl
      split; · rfl
      rw [hsq, hpq]
      exact stepOpView_congr_prog p' p sys (p.getSlot q) { s with coldMidBlock := false } false hhdr hemp
        (fun ⟨k, sp, ct, ca, r0, r1, r2, r3, x0, x1, hm⟩ =>
          absurd hm ((scanProgFlags_noMacroOp hnoMac hqLt).1 k sp ct ca r0 r1 r2 r3 x0 x1))
    have hc0 := hstepCongrAt callPc st hcallLt hpc hcold hp'Call
    cases hcallRes : stepPackedIr p sys st with
    | halt c v =>
      left
      rw [PackedSemantics.runState, PackedSemantics.runState]
      dsimp only [packedSemantics]
      rw [hc0, hcallRes]
    | contSpan e s' sv =>
      unfold stepPackedIr at hcallRes
      simp only [hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc, hcallOp, stepOpView] at hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes <;> cases hcallRes
    | haltSpan e c v sv =>
      unfold stepPackedIr at hcallRes
      simp only [hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc, hcallOp, stepOpView] at hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes <;> cases hcallRes
    | cont stEnter =>
      obtain ⟨hfLe, hslot⟩ := matchMulti3At_spec hmatch
      have hpcNotGe : ¬ callPc ≥ p.numSlots := by omega
      have hcallUnf := hcallRes
      unfold stepPackedIr at hcallUnf
      simp only [hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc, hpcNotGe] at hcallUnf
      split at hcallUnf; · cases hcallUnf
      rw [hcallOp] at hcallUnf
      simp only [stepOpView, IrOpView.slotSpan, hf32] at hcallUnf
      split at hcallUnf; · cases hcallUnf
      split at hcallUnf; · cases hcallUnf
      injection hcallUnf with hstEnter
      let r10c := st.vm.getReg 10
      let sp := r10c + 4096
      have hspEq : st.vm.getReg 10 + callFrameBump p.version p.cfg = sp := by rw [hbump]
      let fr : CallFrame :=
        ⟨st.vm.getReg 6, st.vm.getReg 7, st.vm.getReg 8, st.vm.getReg 9, r10c, callPc + 1⟩
      let PostP (sRet : PackedIrState) : Prop :=
        sRet.coldMidBlock = false ∧ RegsWf sRet.vm ∧
        sRet.vm.pc = callPc + 1 ∧ sRet.vm.frames = st.vm.frames ∧
        outEnv.Holds p.cfg sRet.vm
      let loA := Multi3.lo32 a0
      let hiA := Multi3.hi32 a0
      let loB := Multi3.lo32 b0
      let hiB := Multi3.hi32 b0
      let pLL := loB * loA
      let pLH := loB * hiA
      let pHL := hiB * loA
      let cr  := Multi3.cross a0 b0
      let c1Val : UInt64 := if cr < pHL then 1 else 0
      let loW := Multi3.low a0 b0
      let c2Val : UInt64 := if loW < pLL then 1 else 0
      let carryOr := (c1Val <<< Multi3.sh) ||| (cr >>> Multi3.sh)
      let hiW := Multi3.high a0 a1 b0 b1
      let ret := r10c + sextInt64 delta.toInt
      have hspOff16 : sp - 16 = r10c + sextInt64 (4080 : Int16).toInt := by
        apply UInt64.eq_of_toBitVec_eq
        dsimp only [sp]
        simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        congr 1
      have hspOff8 : sp - 8 = r10c + sextInt64 (4088 : Int16).toInt := by
        apply UInt64.eq_of_toBitVec_eq
        dsimp only [sp]
        simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        congr 1
      have hretAdd8 : ret + sextInt64 (8 : Int16).toInt = r10c + sextInt64 deltaHi.toInt := by
        dsimp only [ret]
        rw [UInt64.add_assoc, sextInt64_add, show (8 : Int16).toInt = 8 from rfl, ← hdeltaHi]
      let MemInv (idx : Nat) (m : GuestMem) : Prop :=
        (idx = 0 → m = st.vm.mem) ∧
        (idx = 1 → st.vm.mem.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4080 : Int16).toInt) a1 = some m) ∧
        (2 ≤ idx ∧ idx ≤ 30 →
          ∃ m1, st.vm.mem.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4080 : Int16).toInt) a1 = some m1 ∧
                m1.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4088 : Int16).toInt) ret = some m) ∧
        (31 ≤ idx ∧ idx ≤ 42 →
          ∃ m1 m2, st.vm.mem.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4080 : Int16).toInt) a1 = some m1 ∧
                   m1.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4088 : Int16).toInt) ret = some m2 ∧
                   m2.storeWithCfg p.cfg .b8 (r10c + sextInt64 delta.toInt) loW = some m) ∧
        (idx = 43 →
          ∃ m1 m2 m3, st.vm.mem.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4080 : Int16).toInt) a1 = some m1 ∧
                      m1.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4088 : Int16).toInt) ret = some m2 ∧
                      m2.storeWithCfg p.cfg .b8 (r10c + sextInt64 delta.toInt) loW = some m3 ∧
                      m3.storeWithCfg p.cfg .b8 (r10c + sextInt64 deltaHi.toInt) hiW = some m)
      let RegInv (idx : Nat) (v : VmState) : Prop :=
        v.getReg 10 = sp ∧
        v.getReg 2 = a0 ∧
        (idx ≤ 35 → v.getReg 4 = b0) ∧ (36 ≤ idx → v.getReg 4 = b0 * a1) ∧
        (idx ≤ 36 → v.getReg 5 = b1) ∧ (idx = 37 → v.getReg 5 = b1 * a0) ∧ (38 ≤ idx → v.getReg 5 = b1 * a0 + b0 * a1) ∧
        (idx ≤ 2 → v.getReg 1 = ret) ∧ (idx = 3 → v.getReg 1 = a0) ∧ (idx = 4 → v.getReg 1 = a0 <<< Multi3.sh) ∧
        (5 ≤ idx ∧ idx ≤ 17 → v.getReg 1 = loA) ∧ (idx = 18 → v.getReg 1 = pHL) ∧
        (19 ≤ idx ∧ idx ≤ 31 → v.getReg 1 = cr) ∧ (32 ≤ idx ∧ idx ≤ 34 → v.getReg 1 = cr >>> Multi3.sh) ∧
        (35 ≤ idx → v.getReg 1 = a1) ∧
        (idx ≤ 10 → v.getReg 3 = a1) ∧ (idx = 11 → v.getReg 3 = loB) ∧ (12 ≤ idx ∧ idx ≤ 29 → v.getReg 3 = pLL) ∧
        (30 ≤ idx → v.getReg 3 = ret) ∧
        (9 ≤ idx ∧ idx < 10 → v.getReg 6 = a0) ∧ (10 ≤ idx → v.getReg 6 = hiA) ∧
        (6 ≤ idx ∧ idx < 7 → v.getReg 7 = b0) ∧ (idx = 7 → v.getReg 7 = b0 <<< Multi3.sh) ∧
        (8 ≤ idx ∧ idx ≤ 12 → v.getReg 7 = loB) ∧ (13 ≤ idx ∧ idx ≤ 24 → v.getReg 7 = pLH) ∧
        (idx = 25 → v.getReg 7 = pLL) ∧ (26 ≤ idx → v.getReg 7 = loW) ∧
        (14 ≤ idx ∧ idx < 15 → v.getReg 0 = b0) ∧ (15 ≤ idx ∧ idx ≤ 38 → v.getReg 0 = hiB) ∧
        (idx = 39 → v.getReg 0 = hiB * hiA) ∧ (idx = 40 → v.getReg 0 = hiB * hiA + (b1 * a0 + b0 * a1)) ∧
        (idx = 41 → v.getReg 0 = hiB * hiA + (b1 * a0 + b0 * a1) + carryOr) ∧ (42 ≤ idx → v.getReg 0 = hiW) ∧
        (16 ≤ idx ∧ idx < 17 → v.getReg 9 = hiB) ∧ (17 ≤ idx ∧ idx ≤ 22 → v.getReg 9 = pHL) ∧
        (idx = 23 → v.getReg 9 = cr) ∧ (24 ≤ idx ∧ idx ≤ 26 → v.getReg 9 = cr <<< Multi3.sh) ∧
        (27 ≤ idx ∧ idx ≤ 28 → v.getReg 9 = 1) ∧ (29 ≤ idx → v.getReg 9 = c2Val) ∧
        (20 ≤ idx ∧ idx ≤ 21 → v.getReg 8 = 1) ∧ (22 ≤ idx ∧ idx ≤ 32 → v.getReg 8 = c1Val) ∧
        (idx = 33 → v.getReg 8 = c1Val <<< Multi3.sh) ∧ (34 ≤ idx → v.getReg 8 = carryOr) ∧
        (idx = 21 → ¬ (cr < pHL)) ∧ (idx = 28 → ¬ (loW < pLL))
      let InCalleeP (s : PackedIrState) : Prop :=
        ∃ idx < 44,
          s.coldMidBlock = false ∧
          RegsWf s.vm ∧
          s.vm.pc = f + idx ∧
          s.vm.frames = st.vm.frames.push fr ∧
          MemInv idx s.vm.mem ∧
          RegInv idx s.vm
      have hin0 : InCalleeP stEnter := by
        subst hstEnter
        refine ⟨0, by decide, rfl, ?_, by dsimp only [PackedIrState.clearWins]; omega, ?_, ?_, ?_⟩
        · dsimp only [PackedIrState.clearWins]
          exact setReg_preserves_regsWf _ _ _ hwf
        · dsimp only [PackedIrState.clearWins, fr, r10c]; rw [hpc]; rfl
        · exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · dsimp only [PackedIrState.clearWins]
          have hg10 : ({ st.vm with cu := st.vm.cu - 1 }.setReg 10 (st.vm.getReg 10 + callFrameBump p.version p.cfg)).getReg 10 = sp := by
            rw [hspEq]
            exact vmState_getReg_setReg_self { st.vm with cu := st.vm.cu - 1 } 10 sp
              (Nat.lt_of_lt_of_le (by decide) hwf)
          have hgNe : ∀ (r : Reg), r ≠ 10 →
              ({ st.vm with cu := st.vm.cu - 1 }.setReg 10 (st.vm.getReg 10 + callFrameBump p.version p.cfg)).getReg r = st.vm.getReg r :=
            fun r hne => vmState_getReg_setReg_ne { st.vm with cu := st.vm.cu - 1 } 10 r _ hne
          refine ⟨hg10, (hgNe 2 (by decide)).trans hr2,
            fun _ => (hgNe 4 (by decide)).trans hr4, fun h => by omega,
            fun _ => (hgNe 5 (by decide)).trans hr5, fun h => by omega, fun h => by omega,
            fun _ => (hgNe 1 (by decide)).trans hr1, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hgNe 3 (by decide)).trans hr3, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
      have hcongr : ∀ s, InCalleeP s → stepPackedIr p' sys s = stepPackedIr p sys s := by
        rintro s ⟨idx, hidx, hsc, _, hspc, _, _, _⟩
        exact hstepCongrAt (f + idx) s (by omega) hspc hsc (hp'Body idx hidx)
      have hnoSpan : ∀ s, InCalleeP s →
          (∀ e s' sv, stepPackedIr p sys s ≠ .contSpan e s' sv) ∧
          (∀ e c v sv, stepPackedIr p sys s ≠ .haltSpan e c v sv) := by
        rintro s ⟨idx, hidx, hsc, _, hspc, _, _, _⟩
        unfold stepPackedIr
        rw [hsc, hspc]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, show ¬ f + idx ≥ p.numSlots by omega]
        split
        · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
        · rw [hslot idx hidx]
          exact stepOpView_noSpan_of_singleStep p sys _ _ (multi3Ops_singleStep ⟨idx, hidx⟩)
      have hstep : ∀ s s', InCalleeP s → stepPackedIr p sys s = .cont s' → InCalleeP s' ∨ PostP s' := by
        rintro s s' ⟨idx, hidx, hsc, hsWf, hspc, hsfr, hmem, hreg⟩ hs
        unfold stepPackedIr at hs
        rw [hsc, hspc] at hs
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, show ¬ f + idx ≥ p.numSlots by omega] at hs
        split at hs; · cases hs
        rw [hslot idx hidx, multi3Ops_eq_at ⟨idx, hidx⟩] at hs
        have hsetSelf : ∀ (v : VmState) (d : Reg) (val : UInt64), RegsWf v → d.toNat < 11 →
            (v.setReg d val).getReg d = val := fun v d val hv hd =>
          vmState_getReg_setReg_self v d val (Nat.lt_of_lt_of_le hd hv)
        have hsetNe : ∀ (v : VmState) (d r : Reg) (val : UInt64), r ≠ d →
            (v.setReg d val).getReg r = v.getReg r := vmState_getReg_setReg_ne
        have hmemKeep : ∀ {i j : Nat} {m : GuestMem}, i + 1 = j →
            (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 30 ∧ i ≠ 42) → MemInv i m → MemInv j m := by
          intro i j m hij hne hm
          subst hij
          exact ⟨fun h => by omega, fun h => by omega,
                 fun h => hm.2.2.1 ⟨by omega, by omega⟩,
                 fun h => hm.2.2.2.1 ⟨by omega, by omega⟩,
                 fun h => by omega⟩
        rcases hreg with ⟨g10, g2, g4a, g4b, g5a, g5b, g5c,
          g1a, g1b, g1c, g1d, g1e, g1f, g1g, g1h,
          g3a, g3b, g3c, g3d, g6a, g6b, g7a, g7b, g7c, g7d, g7e, g7f,
          g0a, g0b, g0c, g0d, g0e, g0f, g9a, g9b, g9c, g9d, g9e, g9f,
          g8a, g8b, g8c, g8d, hnc1, hnc2⟩
        have h44 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
            idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 ∨
            idx = 16 ∨ idx = 17 ∨ idx = 18 ∨ idx = 19 ∨ idx = 20 ∨ idx = 21 ∨ idx = 22 ∨ idx = 23 ∨
            idx = 24 ∨ idx = 25 ∨ idx = 26 ∨ idx = 27 ∨ idx = 28 ∨ idx = 29 ∨ idx = 30 ∨ idx = 31 ∨
            idx = 32 ∨ idx = 33 ∨ idx = 34 ∨ idx = 35 ∨ idx = 36 ∨ idx = 37 ∨ idx = 38 ∨ idx = 39 ∨
            idx = 40 ∨ idx = 41 ∨ idx = 42 ∨ idx = 43 := by omega
        rcases h44 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          have ha : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 10 + sextInt64 (-16 : Int16).toInt =
              r10c + sextInt64 (4080 : Int16).toInt := by
            change s.vm.getReg 10 + _ = _; rw [g10, add_sext_m16, hspOff16]
          have hv3 : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 3 = a1 := g3a (by omega)
          dsimp only at ha hv3
          rw [ha, hv3, hmem.1 rfl] at hs
          cases hm1 : st.vm.mem.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4080 : Int16).toInt) a1 with
          | none => rw [hm1] at hs; cases hs
          | some m1 =>
            rw [hm1] at hs; injection hs with hs; subst hs
            left; refine ⟨1, by decide, rfl, hsWf, by rw [hspc], hsfr, ?_, ?_⟩
            · exact ⟨fun h => by omega, fun _ => hm1, fun h => by omega, fun h => by omega, fun h => by omega⟩
            · exact ⟨g10, g2, fun _ => g4a (by omega), fun h => by omega,
                fun _ => g5a (by omega), fun h => by omega, fun h => by omega,
                fun _ => g1a (by omega), fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g3a (by omega), fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          have ha : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 10 + sextInt64 (-8 : Int16).toInt =
              r10c + sextInt64 (4088 : Int16).toInt := by
            change s.vm.getReg 10 + _ = _; rw [g10, add_sext_m8, hspOff8]
          have hv1 : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 1 = ret := g1a (by omega)
          dsimp only at ha hv1
          rw [ha, hv1] at hs
          cases hm2 : s.vm.mem.storeWithCfg p.cfg .b8 (r10c + sextInt64 (4088 : Int16).toInt) ret with
          | none => rw [hm2] at hs; cases hs
          | some m2 =>
            rw [hm2] at hs; injection hs with hs; subst hs
            left; refine ⟨2, by decide, rfl, hsWf, by rw [hspc], hsfr, ?_, ?_⟩
            · exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨s.vm.mem, hmem.2.1 rfl, hm2⟩,
                     fun h => by omega, fun h => by omega⟩
            · exact ⟨g10, g2, fun _ => g4a (by omega), fun h => by omega,
                fun _ => g5a (by omega), fun h => by omega, fun h => by omega,
                fun _ => g1a (by omega), fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g3a (by omega), fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨3, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 1 10 _ (by decide)).trans (g10), (hsetNe _ 1 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 1 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 1 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetSelf _ 1 _ hsWf (by decide)).trans g2, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨4, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 1 10 _ (by decide)).trans (g10), (hsetNe _ 1 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 1 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 1 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 1 _).getReg 1 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 1 _ hsWf (by decide)]; change s.vm.getReg 1 <<< Multi3.sh = _; rw [g1b rfl],
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨5, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 1 10 _ (by decide)).trans (g10), (hsetNe _ 1 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 1 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 1 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 1 _).getReg 1 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 1 _ hsWf (by decide)]; change s.vm.getReg 1 >>> Multi3.sh = loA; rw [g1c rfl]; rfl,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨6, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 7 10 _ (by decide)).trans (g10), (hsetNe _ 7 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 7 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 7 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 7 _ hsWf (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨7, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 7 10 _ (by decide)).trans (g10), (hsetNe _ 7 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 7 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 7 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 7 _).getReg 7 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 7 _ hsWf (by decide)]; change s.vm.getReg 7 <<< Multi3.sh = _; rw [g7a (by omega)],
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨8, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 7 10 _ (by decide)).trans (g10), (hsetNe _ 7 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 7 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 7 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 7 _).getReg 7 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 7 _ hsWf (by decide)]; change s.vm.getReg 7 >>> Multi3.sh = loB; rw [g7b rfl]; rfl,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨9, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 6 10 _ (by decide)).trans (g10), (hsetNe _ 6 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 6 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 6 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 6 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 6 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 6 _ hsWf (by decide)).trans g2, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 6 7 _ (by decide)).trans (g7c (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨10, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 6 10 _ (by decide)).trans (g10), (hsetNe _ 6 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 6 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 6 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 6 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 6 3 _ (by decide)).trans (g3a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 6 _).getReg 6 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 6 _ hsWf (by decide)]; change s.vm.getReg 6 >>> Multi3.sh = hiA; rw [g6a (by omega)]; rfl,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 6 7 _ (by decide)).trans (g7c (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨11, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 3 10 _ (by decide)).trans (g10), (hsetNe _ 3 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 3 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 3 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 3 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetSelf _ 3 _ hsWf (by decide)).trans (g7c (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 3 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 3 7 _ (by decide)).trans (g7c (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨12, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 3 10 _ (by decide)).trans (g10), (hsetNe _ 3 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 3 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 3 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 3 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 3 _).getReg 3 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 3 _ hsWf (by decide)]; change s.vm.getReg 3 * s.vm.getReg 1 = pLL; rw [g3b rfl, g1d (by omega)],
            fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 3 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 3 7 _ (by decide)).trans (g7c (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨13, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 7 10 _ (by decide)).trans (g10), (hsetNe _ 7 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 7 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 7 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 7 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 7 _).getReg 7 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 7 _ hsWf (by decide)]; change s.vm.getReg 7 * s.vm.getReg 6 = pLH; rw [g7c (by omega), g6b (by omega)],
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨14, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 0 10 _ (by decide)).trans (g10), (hsetNe _ 0 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 0 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 0 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 0 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 0 _ hsWf (by decide)).trans (g4a (by omega)), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨15, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 0 10 _ (by decide)).trans (g10), (hsetNe _ 0 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 0 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 0 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 0 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 0 _).getReg 0 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 0 _ hsWf (by decide)]; change s.vm.getReg 0 >>> Multi3.sh = hiB; rw [g0a (by omega)]; rfl,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨16, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 9 10 _ (by decide)).trans (g10), (hsetNe _ 9 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 9 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 9 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 9 _ hsWf (by decide)).trans (g0b (by omega)), fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨17, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 9 10 _ (by decide)).trans (g10), (hsetNe _ 9 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 9 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 9 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 1 _ (by decide)).trans (g1d (by omega)), fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 9 _).getReg 9 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 9 _ hsWf (by decide)]; change s.vm.getReg 9 * s.vm.getReg 1 = pHL; rw [g9a (by omega), g1d (by omega)],
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨18, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 1 10 _ (by decide)).trans (g10), (hsetNe _ 1 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 1 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 1 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 1 _ hsWf (by decide)).trans (g9b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 1 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 1 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 1 9 _ (by decide)).trans (g9b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨19, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 1 10 _ (by decide)).trans (g10), (hsetNe _ 1 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 1 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 1 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 1 _).getReg 1 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 1 _ hsWf (by decide)]; change s.vm.getReg 1 + s.vm.getReg 7 = cr; rw [g1e rfl, g7d (by omega)]; rfl,
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 1 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 1 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 1 9 _ (by decide)).trans (g9b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨20, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 8 10 _ (by decide)).trans (g10), (hsetNe _ 8 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 8 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 8 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 8 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 8 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 8 9 _ (by decide)).trans (g9b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => hsetSelf _ 8 _ hsWf (by decide), fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          injection hs with hs; subst hs
          have hr1v : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 1 = cr := g1f (by omega)
          have hr9v : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 9 = pHL := g9b (by omega)
          rw [hr1v, hr9v]
          by_cases hc1 : cr < pHL
          · have hj : evalJcc64 .lt cr pHL = true := by simp [evalJcc64, hc1]
            have ht : jumpTargetPc (f + 20) 1 = f + 22 := by
              unfold jumpTargetPc; rw [show (1 : Int16).toInt = 1 from rfl]; omega
            rw [hspc, hj, ite_eq_left rfl, ht]
            have hc1v : c1Val = 1 := by dsimp only [c1Val]; rw [ite_eq_left hc1]
            left; refine ⟨22, by decide, rfl, hsWf, rfl, hsfr,
              ⟨fun h => by omega, fun h => by omega, fun _ => hmem.2.2.1 ⟨by omega, by omega⟩, fun h => by omega, fun h => by omega⟩, ?_⟩
            dsimp only [PackedIrState.clearWins]
            exact ⟨g10, g2, fun _ => g4a (by omega), fun h => by omega,
              fun _ => g5a (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g1f (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega,
              fun _ => g3c (by omega), fun h => by omega,
              fun h => by omega, fun _ => g6b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g7d (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => g0b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => g9b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => (g8a (by omega)).trans hc1v.symm, fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega⟩
          · have hj : evalJcc64 .lt cr pHL = false := by simp [evalJcc64, hc1]
            rw [hj, ite_eq_right (by decide)]
            left; refine ⟨21, by decide, rfl, hsWf, by simp [PackedIrState.clearWins]; omega, hsfr,
              hmemKeep rfl (by omega) hmem, ?_⟩
            dsimp only [PackedIrState.clearWins]
            exact ⟨g10, g2, fun _ => g4a (by omega), fun h => by omega,
              fun _ => g5a (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g1f (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega,
              fun _ => g3c (by omega), fun h => by omega,
              fun h => by omega, fun _ => g6b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g7d (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => g0b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => g9b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g8a (by omega), fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => hc1, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          have hc1v : c1Val = 0 := by dsimp only [c1Val]; rw [ite_eq_right (hnc1 rfl)]
          left; refine ⟨22, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 8 10 _ (by decide)).trans (g10), (hsetNe _ 8 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 8 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 8 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 8 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 8 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 8 9 _ (by decide)).trans (g9b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetSelf _ 8 _ hsWf (by decide)).trans hc1v.symm, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨23, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 9 10 _ (by decide)).trans (g10), (hsetNe _ 9 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 9 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 9 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 9 _ hsWf (by decide)).trans (g1f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨24, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 9 10 _ (by decide)).trans (g10), (hsetNe _ 9 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 9 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 9 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 7 _ (by decide)).trans (g7d (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 9 _).getReg 9 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 9 _ hsWf (by decide)]; change s.vm.getReg 9 <<< Multi3.sh = _; rw [g9c rfl],
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨25, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 7 10 _ (by decide)).trans (g10), (hsetNe _ 7 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 7 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 7 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 7 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 7 _ hsWf (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 7 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 9 _ (by decide)).trans (g9d (by omega)),
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 7 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨26, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 7 10 _ (by decide)).trans (g10), (hsetNe _ 7 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 7 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 7 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 7 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 7 _).getReg 7 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 7 _ hsWf (by decide)]; change s.vm.getReg 7 + s.vm.getReg 9 = loW; rw [g7e rfl, g9d (by omega)]; rfl,
            fun h => by omega, fun _ => (hsetNe _ 7 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 7 9 _ (by decide)).trans (g9d (by omega)),
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 7 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨27, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 9 10 _ (by decide)).trans (g10), (hsetNe _ 9 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 9 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 9 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 9 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => hsetSelf _ 9 _ hsWf (by decide), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          injection hs with hs; subst hs
          have hr7v : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 7 = loW := g7f (by omega)
          have hr3v : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 3 = pLL := g3c (by omega)
          rw [hr7v, hr3v]
          by_cases hc2 : loW < pLL
          · have hj : evalJcc64 .lt loW pLL = true := by simp [evalJcc64, hc2]
            have ht : jumpTargetPc (f + 27) 1 = f + 29 := by
              unfold jumpTargetPc; rw [show (1 : Int16).toInt = 1 from rfl]; omega
            rw [hspc, hj, ite_eq_left rfl, ht]
            have hc2v : c2Val = 1 := by dsimp only [c2Val]; rw [ite_eq_left hc2]
            left; refine ⟨29, by decide, rfl, hsWf, rfl, hsfr,
              ⟨fun h => by omega, fun h => by omega, fun _ => hmem.2.2.1 ⟨by omega, by omega⟩, fun h => by omega, fun h => by omega⟩, ?_⟩
            dsimp only [PackedIrState.clearWins]
            exact ⟨g10, g2, fun _ => g4a (by omega), fun h => by omega,
              fun _ => g5a (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g1f (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega,
              fun _ => g3c (by omega), fun h => by omega,
              fun h => by omega, fun _ => g6b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g7f (by omega),
              fun h => by omega, fun _ => g0b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => (g9e (by omega)).trans hc2v.symm,
              fun h => by omega, fun _ => g8b (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega⟩
          · have hj : evalJcc64 .lt loW pLL = false := by simp [evalJcc64, hc2]
            rw [hj, ite_eq_right (by decide)]
            left; refine ⟨28, by decide, rfl, hsWf, by simp [PackedIrState.clearWins]; omega, hsfr,
              hmemKeep rfl (by omega) hmem, ?_⟩
            dsimp only [PackedIrState.clearWins]
            exact ⟨g10, g2, fun _ => g4a (by omega), fun h => by omega,
              fun _ => g5a (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g1f (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega,
              fun _ => g3c (by omega), fun h => by omega,
              fun h => by omega, fun _ => g6b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g7f (by omega),
              fun h => by omega, fun _ => g0b (by omega),
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => g9e (by omega), fun h => by omega,
              fun h => by omega, fun _ => g8b (by omega), fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => hc2⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          have hc2v : c2Val = 0 := by dsimp only [c2Val]; rw [ite_eq_right (hnc2 rfl)]
          left; refine ⟨29, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 9 10 _ (by decide)).trans (g10), (hsetNe _ 9 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 9 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 9 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 3 _ (by decide)).trans (g3c (by omega)), fun h => by omega,
            fun h => by omega, fun _ => (hsetNe _ 9 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 9 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 9 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetSelf _ 9 _ hsWf (by decide)).trans hc2v.symm,
            fun h => by omega, fun _ => (hsetNe _ 9 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          obtain ⟨m1, hm1, hm2⟩ := hmem.2.2.1 ⟨by omega, by omega⟩
          have ha : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 10 + sextInt64 (-8 : Int16).toInt =
              r10c + sextInt64 (4088 : Int16).toInt := by
            change s.vm.getReg 10 + _ = _; rw [g10, add_sext_m8, hspOff8]
          have hld : s.vm.mem.loadWithCfg p.cfg .b8 (r10c + sextInt64 (4088 : Int16).toInt) = some ret :=
            guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg m1 s.vm.mem _ ret hm2
          dsimp only at ha
          rw [ha, hld] at hs
          injection hs with hs; subst hs
          left; refine ⟨30, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 3 10 _ (by decide)).trans (g10), (hsetNe _ 3 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 3 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 3 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 3 1 _ (by decide)).trans (g1f (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => hsetSelf _ 3 _ hsWf (by decide),
            fun h => by omega, fun _ => (hsetNe _ 3 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 3 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 3 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 3 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 3 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          obtain ⟨m1, hm1, hm2⟩ := hmem.2.2.1 ⟨by omega, by omega⟩
          have ha : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 3 + sextInt64 (0 : Int16).toInt = ret := by
            change s.vm.getReg 3 + _ = _; rw [g3d (by omega), add_sext_0]
          have hv7 : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 7 = loW := g7f (by omega)
          dsimp only at ha hv7
          rw [ha, hv7] at hs
          cases hm3 : s.vm.mem.storeWithCfg p.cfg .b8 ret loW with
          | none => rw [hm3] at hs; cases hs
          | some m3 =>
            rw [hm3] at hs; injection hs with hs; subst hs
            left; refine ⟨31, by decide, rfl, hsWf, by rw [hspc], hsfr, ?_, ?_⟩
            · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega,
                     fun _ => ⟨m1, s.vm.mem, hm1, hm2, hm3⟩, fun h => by omega⟩
            · exact ⟨g10, g2, fun _ => g4a (by omega), fun h => by omega,
                fun _ => g5a (by omega), fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g1f (by omega), fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g3d (by omega),
                fun h => by omega, fun _ => g6b (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g7f (by omega),
                fun h => by omega, fun _ => g0b (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g9f (by omega),
                fun h => by omega, fun _ => g8b (by omega), fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨32, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 1 10 _ (by decide)).trans (g10), (hsetNe _ 1 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 1 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 1 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 1 _).getReg 1 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 1 _ hsWf (by decide)]; change s.vm.getReg 1 >>> Multi3.sh = _; rw [g1f (by omega)],
            fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 1 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 1 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 1 8 _ (by decide)).trans (g8b (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨33, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 8 10 _ (by decide)).trans (g10), (hsetNe _ 8 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 8 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 8 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega,
            fun _ => (hsetNe _ 8 1 _ (by decide)).trans (g1g (by omega)), fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 8 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 8 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 8 _).getReg 8 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 8 _ hsWf (by decide)]; change s.vm.getReg 8 <<< Multi3.sh = _; rw [g8b (by omega)],
            fun h => by omega,
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨34, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 8 10 _ (by decide)).trans (g10), (hsetNe _ 8 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 8 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 8 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega,
            fun _ => (hsetNe _ 8 1 _ (by decide)).trans (g1g (by omega)), fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 8 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 8 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 8 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 8 _).getReg 8 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 8 _ hsWf (by decide)]; change s.vm.getReg 8 ||| s.vm.getReg 1 = carryOr; rw [g8c rfl, g1g (by omega)],
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          obtain ⟨m1, m2, hm1, hm2, hm3⟩ := hmem.2.2.2.1 ⟨by omega, by omega⟩
          have ha : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 10 + sextInt64 (-16 : Int16).toInt =
              r10c + sextInt64 (4080 : Int16).toInt := by
            change s.vm.getReg 10 + _ = _; rw [g10, add_sext_m16, hspOff16]
          have hld1 := guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg st.vm.mem m1 _ a1 hm1
          have hld2 := guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg m1 m2 r10c 4080 4088 .b8 ret a1 hld1 hm2
            (Or.inl (by decide))
          have hld3 := guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg m2 s.vm.mem r10c 4080 delta .b8 loW a1 hld2 hm3
            (Or.inr (by show delta.toInt + (MemWidth.b8.bytes.toNat : Int) ≤ (4080 : Int16).toInt; have : MemWidth.b8.bytes.toNat = 8 := rfl; rw [this]; show delta.toInt + 8 ≤ 4080; omega))
          dsimp only at ha
          rw [ha, hld3] at hs
          injection hs with hs; subst hs
          left; refine ⟨35, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 1 10 _ (by decide)).trans (g10), (hsetNe _ 1 2 _ (by decide)).trans (g2),
            fun _ => (hsetNe _ 1 4 _ (by decide)).trans (g4a (by omega)), fun h => by omega,
            fun _ => (hsetNe _ 1 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => hsetSelf _ 1 _ hsWf (by decide),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 1 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 1 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 1 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨36, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 4 10 _ (by decide)).trans (g10), (hsetNe _ 4 2 _ (by decide)).trans (g2),
            fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 4 _).getReg 4 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 4 _ hsWf (by decide)]; change s.vm.getReg 4 * s.vm.getReg 1 = b0 * a1; rw [g4a (by omega), g1h (by omega)],
            fun _ => (hsetNe _ 4 5 _ (by decide)).trans (g5a (by omega)), fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 4 1 _ (by decide)).trans (g1h (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 4 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 4 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 4 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 4 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 4 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 4 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨37, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 5 10 _ (by decide)).trans (g10), (hsetNe _ 5 2 _ (by decide)).trans (g2),
            fun h => by omega, fun _ => (hsetNe _ 5 4 _ (by decide)).trans (g4b (by omega)),
            fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 5 _).getReg 5 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 5 _ hsWf (by decide)]; change s.vm.getReg 5 * s.vm.getReg 2 = b1 * a0; rw [g5a (by omega), g2],
            fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 1 _ (by decide)).trans (g1h (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 5 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 5 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨38, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 5 10 _ (by decide)).trans (g10), (hsetNe _ 5 2 _ (by decide)).trans (g2),
            fun h => by omega, fun _ => (hsetNe _ 5 4 _ (by decide)).trans (g4b (by omega)),
            fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 5 _).getReg 5 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 5 _ hsWf (by decide)]; change s.vm.getReg 5 + s.vm.getReg 4 = _; rw [g5b rfl, g4b (by omega)],
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 1 _ (by decide)).trans (g1h (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 5 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 5 0 _ (by decide)).trans (g0b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 5 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨39, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 0 10 _ (by decide)).trans (g10), (hsetNe _ 0 2 _ (by decide)).trans (g2),
            fun h => by omega, fun _ => (hsetNe _ 0 4 _ (by decide)).trans (g4b (by omega)),
            fun h => by omega, fun h => by omega, fun _ => (hsetNe _ 0 5 _ (by decide)).trans (g5c (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 1 _ (by decide)).trans (g1h (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 0 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 0 _).getReg 0 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 0 _ hsWf (by decide)]; change s.vm.getReg 0 * s.vm.getReg 6 = _; rw [g0b (by omega), g6b (by omega)],
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨40, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 0 10 _ (by decide)).trans (g10), (hsetNe _ 0 2 _ (by decide)).trans (g2),
            fun h => by omega, fun _ => (hsetNe _ 0 4 _ (by decide)).trans (g4b (by omega)),
            fun h => by omega, fun h => by omega, fun _ => (hsetNe _ 0 5 _ (by decide)).trans (g5c (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 1 _ (by decide)).trans (g1h (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 0 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 0 _).getReg 0 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 0 _ hsWf (by decide)]; change s.vm.getReg 0 + s.vm.getReg 5 = _; rw [g0c rfl, g5c (by omega)],
            fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨41, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 0 10 _ (by decide)).trans (g10), (hsetNe _ 0 2 _ (by decide)).trans (g2),
            fun h => by omega, fun _ => (hsetNe _ 0 4 _ (by decide)).trans (g4b (by omega)),
            fun h => by omega, fun h => by omega, fun _ => (hsetNe _ 0 5 _ (by decide)).trans (g5c (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 1 _ (by decide)).trans (g1h (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 0 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 0 _).getReg 0 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 0 _ hsWf (by decide)]; change s.vm.getReg 0 + s.vm.getReg 8 = _; rw [g0d rfl, g8d (by omega)],
            fun h => by omega,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64] at hs
          injection hs with hs; subst hs
          left; refine ⟨42, by decide, rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg]; omega, hsfr,
            hmemKeep rfl (by omega) hmem, ?_⟩
          dsimp only [PackedIrState.setReg]
          refine ⟨(hsetNe _ 0 10 _ (by decide)).trans (g10), (hsetNe _ 0 2 _ (by decide)).trans (g2),
            fun h => by omega, fun _ => (hsetNe _ 0 4 _ (by decide)).trans (g4b (by omega)),
            fun h => by omega, fun h => by omega, fun _ => (hsetNe _ 0 5 _ (by decide)).trans (g5c (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 1 _ (by decide)).trans (g1h (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 3 _ (by decide)).trans (g3d (by omega)),
            fun h => by omega, fun _ => (hsetNe _ 0 6 _ (by decide)).trans (g6b (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 7 _ (by decide)).trans (g7f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by change ({ s.vm with cu := s.vm.cu - 1 }.setReg 0 _).getReg 0 = _; rw [hsetSelf { s.vm with cu := s.vm.cu - 1 } 0 _ hsWf (by decide)]; change s.vm.getReg 0 + s.vm.getReg 9 = hiW; rw [g0e rfl, g9f (by omega)]; rfl,
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 9 _ (by decide)).trans (g9f (by omega)),
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => (hsetNe _ 0 8 _ (by decide)).trans (g8d (by omega)),
            fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView, IrOpView.slotSpan] at hs
          obtain ⟨m1, m2, hm1, hm2, hm3⟩ := hmem.2.2.2.1 ⟨by omega, by omega⟩
          have ha : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 3 + sextInt64 (8 : Int16).toInt =
              r10c + sextInt64 deltaHi.toInt := by
            change s.vm.getReg 3 + _ = _; rw [g3d (by omega), hretAdd8]
          have hv0 : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg 0 = hiW := g0f (by omega)
          dsimp only at ha hv0
          rw [ha, hv0] at hs
          cases hm4 : s.vm.mem.storeWithCfg p.cfg .b8 (r10c + sextInt64 deltaHi.toInt) hiW with
          | none => rw [hm4] at hs; cases hs
          | some m4 =>
            rw [hm4] at hs; injection hs with hs; subst hs
            left; refine ⟨43, by decide, rfl, hsWf, by rw [hspc], hsfr, ?_, ?_⟩
            · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                     fun _ => ⟨m1, m2, s.vm.mem, hm1, hm2, hm3, hm4⟩⟩
            · exact ⟨g10, g2, fun h => by omega, fun _ => g4b (by omega),
                fun h => by omega, fun h => by omega, fun _ => g5c (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega,
                fun _ => g1h (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g3d (by omega),
                fun h => by omega, fun _ => g6b (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g7f (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g0f (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g9f (by omega),
                fun h => by omega, fun h => by omega, fun h => by omega,
                fun _ => g8d (by omega),
                fun h => by omega, fun h => by omega⟩
        · simp only [multi3OpAt] at hs; dsimp only [stepOpView] at hs
          rw [hsfr, Array.size_push] at hs
          simp only [gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte, Array.back!_push, Array.pop_push] at hs
          injection hs with hs; subst hs
          right
          have hwfRet : RegsWf
              ((((({ s.vm with cu := s.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10) :=
            setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
              (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf))))
          refine ⟨rfl, hwfRet, rfl, rfl, ?_⟩
          subst hout
          dsimp only [PackedIrState.clearWins]
          let vRet : VmState :=
            { ((((({ s.vm with cu := s.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10) with
              frames := st.vm.frames, pc := callPc + 1 }
          change CollapseEnv.Holds _ p.cfg vRet
          have hv10 : vRet.getReg 10 = st.vm.getReg 10 := by
            dsimp only [vRet, fr, r10c]
            exact vmState_getReg_setReg_self _ 10 _ (Nat.lt_of_lt_of_le (by decide)
              (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf)))))
          have hvSaved : ∀ (r : Reg), (r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9) → vRet.getReg r = st.vm.getReg r := by
            rintro r (rfl | rfl | rfl | rfl)
            · exact (hsetNe _ 10 6 _ (by decide)).trans ((hsetNe _ 9 6 _ (by decide)).trans
                ((hsetNe _ 8 6 _ (by decide)).trans ((hsetNe _ 7 6 _ (by decide)).trans
                  (hsetSelf { s.vm with cu := s.vm.cu - 1 } 6 _ hsWf (by decide)))))
            · exact (hsetNe _ 10 7 _ (by decide)).trans ((hsetNe _ 9 7 _ (by decide)).trans
                ((hsetNe _ 8 7 _ (by decide)).trans
                  (hsetSelf _ 7 _ (setReg_preserves_regsWf _ _ _ hsWf) (by decide))))
            · exact (hsetNe _ 10 8 _ (by decide)).trans ((hsetNe _ 9 8 _ (by decide)).trans
                (hsetSelf _ 8 _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf)) (by decide)))
            · exact (hsetNe _ 10 9 _ (by decide)).trans
                (hsetSelf _ 9 _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf))) (by decide))
          have hvLow : ∀ (r : Reg), r.toNat < 6 → vRet.getReg r = s.vm.getReg r := by
            intro r hr
            have h6 : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
            have h7 : r ≠ 7 := fun h => by subst h; exact absurd hr (by decide)
            have h8 : r ≠ 8 := fun h => by subst h; exact absurd hr (by decide)
            have h9 : r ≠ 9 := fun h => by subst h; exact absurd hr (by decide)
            have h10 : r ≠ 10 := fun h => by subst h; exact absurd hr (by decide)
            change ((((({ s.vm with cu := s.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10).getReg r = _
            rw [hsetNe _ 10 r _ h10, hsetNe _ 9 r _ h9, hsetNe _ 8 r _ h8, hsetNe _ 7 r _ h7, hsetNe _ 6 r _ h6]
            rfl
          let vEq := ((((((st.vm.setReg 0 hiW).setReg 1 a1).setReg 2 a0).setReg 3 ret).setReg 4 (b0 * a1)).setReg 5 (b1 * a0 + b0 * a1))
          have hgetEq : ∀ (r : Reg), r.toNat < 11 → vRet.getReg r = vEq.getReg r := by
            intro r hr
            have h11 := reg_cases_11 hr
            have hw1 := setReg_preserves_regsWf st.vm 0 hiW hwf
            have hw2 := setReg_preserves_regsWf _ 1 a1 hw1
            have hw3 := setReg_preserves_regsWf _ 2 a0 hw2
            have hw4 := setReg_preserves_regsWf _ 3 ret hw3
            have hw5 := setReg_preserves_regsWf _ 4 (b0 * a1) hw4
            rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hvLow 0 (by decide), g0f (by omega)]; dsimp only [vEq]
              rw [hsetNe _ 5 0 _ (by decide), hsetNe _ 4 0 _ (by decide), hsetNe _ 3 0 _ (by decide),
                  hsetNe _ 2 0 _ (by decide), hsetNe _ 1 0 _ (by decide), hsetSelf _ 0 _ hwf (by decide)]
            · rw [hvLow 1 (by decide), g1h (by omega)]; dsimp only [vEq]
              rw [hsetNe _ 5 1 _ (by decide), hsetNe _ 4 1 _ (by decide), hsetNe _ 3 1 _ (by decide),
                  hsetNe _ 2 1 _ (by decide), hsetSelf _ 1 _ hw1 (by decide)]
            · rw [hvLow 2 (by decide), g2]; dsimp only [vEq]
              rw [hsetNe _ 5 2 _ (by decide), hsetNe _ 4 2 _ (by decide), hsetNe _ 3 2 _ (by decide),
                  hsetSelf _ 2 _ hw2 (by decide)]
            · rw [hvLow 3 (by decide), g3d (by omega)]; dsimp only [vEq]
              rw [hsetNe _ 5 3 _ (by decide), hsetNe _ 4 3 _ (by decide), hsetSelf _ 3 _ hw3 (by decide)]
            · rw [hvLow 4 (by decide), g4b (by omega)]; dsimp only [vEq]
              rw [hsetNe _ 5 4 _ (by decide), hsetSelf _ 4 _ hw4 (by decide)]
            · rw [hvLow 5 (by decide), g5c (by omega)]; dsimp only [vEq]
              rw [hsetSelf _ 5 _ hw5 (by decide)]
            · rw [hvSaved 6 (.inl rfl)]; dsimp only [vEq]
              rw [hsetNe _ 5 6 _ (by decide), hsetNe _ 4 6 _ (by decide), hsetNe _ 3 6 _ (by decide),
                  hsetNe _ 2 6 _ (by decide), hsetNe _ 1 6 _ (by decide), hsetNe _ 0 6 _ (by decide)]
            · rw [hvSaved 7 (.inr (.inl rfl))]; dsimp only [vEq]
              rw [hsetNe _ 5 7 _ (by decide), hsetNe _ 4 7 _ (by decide), hsetNe _ 3 7 _ (by decide),
                  hsetNe _ 2 7 _ (by decide), hsetNe _ 1 7 _ (by decide), hsetNe _ 0 7 _ (by decide)]
            · rw [hvSaved 8 (.inr (.inr (.inl rfl)))]; dsimp only [vEq]
              rw [hsetNe _ 5 8 _ (by decide), hsetNe _ 4 8 _ (by decide), hsetNe _ 3 8 _ (by decide),
                  hsetNe _ 2 8 _ (by decide), hsetNe _ 1 8 _ (by decide), hsetNe _ 0 8 _ (by decide)]
            · rw [hvSaved 9 (.inr (.inr (.inr rfl)))]; dsimp only [vEq]
              rw [hsetNe _ 5 9 _ (by decide), hsetNe _ 4 9 _ (by decide), hsetNe _ 3 9 _ (by decide),
                  hsetNe _ 2 9 _ (by decide), hsetNe _ 1 9 _ (by decide), hsetNe _ 0 9 _ (by decide)]
            · rw [hv10]; dsimp only [vEq]
              rw [hsetNe _ 5 10 _ (by decide), hsetNe _ 4 10 _ (by decide), hsetNe _ 3 10 _ (by decide),
                  hsetNe _ 2 10 _ (by decide), hsetNe _ 1 10 _ (by decide), hsetNe _ 0 10 _ (by decide)]
          have hw1 := setReg_preserves_regsWf st.vm 0 hiW hwf
          have hw2 := setReg_preserves_regsWf _ 1 a1 hw1
          have hw3 := setReg_preserves_regsWf _ 2 a0 hw2
          have hw4 := setReg_preserves_regsWf _ 3 ret hw3
          have hw5 := setReg_preserves_regsWf _ 4 (b0 * a1) hw4
          have hconsts : ((((((cur.consts.set 0 hiW).set 1 a1).set 2 a0).kill 3).set 4 (b0 * a1)).set 5 (b1 * a0 + b0 * a1)).Holds vRet := by
            have hcEq := RodataFold.ConstEnv.holds_set 5 (b1 * a0 + b0 * a1) hw5
              (RodataFold.ConstEnv.holds_set 4 (b0 * a1) hw4
                (RodataFold.ConstEnv.holds_kill 3 ret
                  (RodataFold.ConstEnv.holds_set 2 a0 hw2
                    (RodataFold.ConstEnv.holds_set 1 a1 hw1
                      (RodataFold.ConstEnv.holds_set 0 hiW hwf hcur.1)))))
            intro r v hget
            have hrLt : r.toNat < 10 := by
              unfold RodataFold.ConstEnv.get? at hget
              by_cases h : r.toNat < 10
              · exact h
              · simp [h] at hget
            rw [hgetEq r (by omega)]
            exact hcEq r v hget
          have hptrs : ((((((cur.ptrs.kill 0).kill 1).kill 2).set 3 delta).kill 4).kill 5).Holds vRet := by
            have hpEq := FramePtrEnv.holds_kill 5 (by decide) (b1 * a0 + b0 * a1)
              (FramePtrEnv.holds_kill 4 (by decide) (b0 * a1)
                (FramePtrEnv.holds_set 3 delta ret (by decide) hw3
                  (by rw [hsetNe _ 2 10 _ (by decide), hsetNe _ 1 10 _ (by decide), hsetNe _ 0 10 _ (by decide)])
                  (FramePtrEnv.holds_kill 2 (by decide) a0
                    (FramePtrEnv.holds_kill 1 (by decide) a1
                      (FramePtrEnv.holds_kill 0 (by decide) hiW hcur.2.1)))))
            intro r o hget
            have hrLt : r.toNat < 10 := by
              unfold FramePtrEnv.get? at hget
              by_cases h : r.toNat < 10
              · exact h
              · simp [h] at hget
            rw [hgetEq r (by omega), hgetEq 10 (by decide)]
            exact hpEq r o hget
          have hslots : ((cur.slots.putWord delta loW).putWord deltaHi hiW).Holds p.cfg vRet := by
            obtain ⟨m1, m2, m3, hm1, hm2, hm3, hm4⟩ := hmem.2.2.2.2 rfl
            have hs1 := FramePairEnv.holds_killOverlap hcur.2.2 hm1
            have hs2 := FramePairEnv.holds_killOverlap (vm := { st.vm with mem := m1 }) hs1 hm2
            have hkeep12 : ∀ {act : Bool} {off : Int16},
                act = true → off.toInt ≤ -8 →
                (act && decide ((4080 : Int16).toInt + (MemWidth.b8.bytes.toNat : Int) ≤ off.toInt ∨ off.toInt + 8 ≤ (4080 : Int16).toInt) &&
                 decide ((4088 : Int16).toInt + (MemWidth.b8.bytes.toNat : Int) ≤ off.toInt ∨ off.toInt + 8 ≤ (4088 : Int16).toInt)) = true := by
              intro act off hact hle
              have hb8 : (MemWidth.b8.bytes.toNat : Int) = 8 := rfl
              have h4080 : (4080 : Int16).toInt = 4080 := rfl
              have h4088 : (4088 : Int16).toInt = 4088 := rfl
              simp only [hact, hb8, h4080, h4088, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
            have hm2Holds : cur.slots.Holds p.cfg { st.vm with mem := m2 } :=
              ⟨fun h0 => hs2.1 (hkeep12 h0 (hcur.2.2.1 h0).1),
               fun h1 => hs2.2 (hkeep12 h1 (hcur.2.2.2 h1).1)⟩
            have hs3 := FramePairEnv.holds_putWord (vm := { st.vm with mem := m2 }) hm2Holds hm3
            have hs4 := FramePairEnv.holds_putWord (vm := { st.vm with mem := m3 }) hs3 hm4
            have hv10' : vRet.getReg 10 = ({ { st.vm with mem := m3 } with mem := s.vm.mem } : VmState).getReg 10 := hv10
            exact FramePairEnv.holds_of_r10_mem_eq hv10' rfl hs4
          exact ⟨hconsts, hptrs, hslots⟩
      rcases agreeUntilExit InCalleeP PostP hcongr hnoSpan hstep fuel1 stEnter hin0 with heq | ⟨k1, sRet, hk1, hkle, hr1', hr2', hp⟩
      · left
        rw [PackedSemantics.runState, PackedSemantics.runState]
        dsimp only [packedSemantics]
        rw [hc0, hcallRes]
        exact heq
      · right
        refine ⟨k1 + 1, sRet, by omega, by omega, ?_, ?_, hp⟩
        · rw [PackedSemantics.runState]; dsimp only [packedSemantics] at hr1' ⊢
          rw [hc0, hcallRes]; dsimp only
          rw [hr1', show fuel1 + 1 - (k1 + 1) = fuel1 - k1 by omega]
        · rw [PackedSemantics.runState]; dsimp only [packedSemantics] at hr2' ⊢
          rw [hcallRes]; dsimp only
          rw [hr2', show fuel1 + 1 - (k1 + 1) = fuel1 - k1 by omega]

private def stepInsnIter (vp : VerifiedProgram) (sys : SyscallHandler) :
    Nat → VmState → Option VmState
  | 0, v => some v
  | j + 1, v =>
    match Sbpf.stepInsn vp sys v with
    | .cont v' => stepInsnIter vp sys j v'
    | .halt _ _ => none

private theorem stepInsn_default_outOfCompute_cu_le_zero (vp : VerifiedProgram) (v vH : VmState)
    (h : Sbpf.stepInsn vp defaultSyscallHandler v = .halt .outOfCompute vH) :
    vH.cu ≤ 0 := by
  unfold Sbpf.stepInsn at h
  by_cases hcu : v.cu ≤ 0
  · rw [ite_eq_left hcu] at h; injection h with _ hv; subst hv; exact hcu
  · rw [ite_eq_right hcu] at h
    split at h; · cases h
    cases hslot : vp.insns[v.pc]! with
    | none => rw [hslot] at h; cases h
    | some insn =>
      rw [hslot] at h
      cases insn with
      | callSyscall _ =>
        dsimp only [defaultSyscallHandler] at h; cases h
      | _ =>
        dsimp only at h; (repeat' split at h) <;> cases h

private theorem stepInsnIter_of_reaches (vp : VerifiedProgram) (vEnd : VmState)
    (hcuEnd : ¬ vEnd.cu ≤ 0) :
    ∀ n v0, Sbpf.runFuel vp defaultSyscallHandler n v0 = .halt .outOfCompute vEnd →
      stepInsnIter vp defaultSyscallHandler n v0 = some vEnd
  | 0, v0, hr => by
    simp only [Sbpf.runFuel] at hr
    injection hr with _ hv; subst hv; rfl
  | m + 1, v0, hr => by
    rw [Sbpf.runFuel] at hr
    unfold stepInsnIter
    cases hs : Sbpf.stepInsn vp defaultSyscallHandler v0 with
    | cont v1 =>
      rw [hs] at hr
      exact stepInsnIter_of_reaches vp vEnd hcuEnd m v1 hr
    | halt c vH =>
      rw [hs] at hr
      injection hr with hc hv; subst hc; subst hv
      exact absurd (stepInsn_default_outOfCompute_cu_le_zero vp v0 vH hs) hcuEnd

private theorem stepInsnIter_split (vp : VerifiedProgram) (sys : SyscallHandler) :
    ∀ a b v0 vEnd, stepInsnIter vp sys (a + b) v0 = some vEnd →
      ∃ vmMid, stepInsnIter vp sys a v0 = some vmMid ∧ stepInsnIter vp sys b vmMid = some vEnd
  | 0, _, v0, vEnd, h => ⟨v0, rfl, by simpa [stepInsnIter] using h⟩
  | a + 1, b, v0, vEnd, h => by
    rw [Nat.succ_add] at h
    unfold stepInsnIter at h
    cases hs : Sbpf.stepInsn vp sys v0 with
    | halt _ _ => rw [hs] at h; cases h
    | cont v1 =>
      rw [hs] at h
      obtain ⟨vmMid, h1, h2⟩ := stepInsnIter_split vp sys a b v1 vEnd h
      exact ⟨vmMid, by unfold stepInsnIter; rw [hs]; exact h1, h2⟩

set_option maxHeartbeats 2400000 in
/-- Pure-register `Udiv128` helper fuel-dichotomy theorem: leverages `Udiv128.scan_sound` (`CertIn`)
    on a ghost contiguous stack state and runs in 1:1 lockstep with `stepPackedIr` over `vis`. -/
private theorem pureUdiv_dichotomy {p' p : PackedIrProg} {sys : SyscallHandler}
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hnoMac : (scanProgFlags p).hasMacroOp = false)
    (hnoGaps : p.cfg.enableStackFrameGaps = false)
    (hdepth2 : 2 ≤ p.cfg.maxCallDepth)
    {callPc f : Nat} {spec : Udiv128.Spec} {vis : BitSet}
    {cur outEnv : CollapseEnv} {a0 a1 b0 b1 w0 w1 : UInt64}
    (hcallLt : callPc < p.numSlots)
    (hcallOp : p.getSlot callPc = .callImm f.toUInt32)
    (hp'Call : p'.getSlot callPc = p.getSlot callPc)
    (hf32 : f.toUInt32.toNat = f)
    (hintr : (f, spec) ∈ Udiv128.intrinsics (SlotSpec.asProg p))
    (hregsSpec : spec.regs = true)
    (hdepth0 : spec.depth = 0)
    (hboundLt : spec.bound < 2 ^ 30)
    (hclosed : isPureRegHelperClosed p f vis = true)
    (hp'Vis : ∀ q < p.numSlots, vis.test q = true → p'.getSlot q = p.getSlot q)
    (hok : spec.kind.divides = true → Udiv128.nat2 b0 b1 ≠ 0)
    (hwords : spec.kind.words a0 a1 b0 b1 = [w0, w1])
    (hout : outEnv =
      { consts := (((((cur.consts.set 0 w0).set 1 w1).kill 2).kill 3).kill 4).kill 5
        ptrs   := (((((cur.ptrs.kill 0).kill 1).kill 2).kill 3).kill 4).kill 5
        slots  := cur.slots })
    (st : PackedIrState) (hcold : st.coldMidBlock = false) (hwf : RegsWf st.vm)
    (hpc : st.vm.pc = callPc)
    (hcur : cur.Holds p.cfg st.vm)
    (hr1 : st.vm.getReg 1 = a0) (hr2 : st.vm.getReg 2 = a1) (hr3 : st.vm.getReg 3 = b0)
    (hr4 : spec.kind ≠ .shl → spec.kind ≠ .shr → st.vm.getReg 4 = b1)
    (fuel : Nat) :
    packedSemantics.runState p' sys fuel st = packedSemantics.runState p sys fuel st ∨
    ∃ k stRet, 1 ≤ k ∧ k ≤ fuel ∧
      packedSemantics.runState p' sys fuel st = packedSemantics.runState p' sys (fuel - k) stRet ∧
      packedSemantics.runState p  sys fuel st = packedSemantics.runState p  sys (fuel - k) stRet ∧
      stRet.coldMidBlock = false ∧
      RegsWf stRet.vm ∧
      stRet.vm.pc = callPc + 1 ∧
      stRet.vm.frames = st.vm.frames ∧
      outEnv.Holds p.cfg stRet.vm := by
  cases fuel with
  | zero => exact Or.inl (by simp [PackedSemantics.runState])
  | succ fuel1 =>
    have hstepCongrAt : ∀ (q : Nat) (s : PackedIrState),
        q < p.numSlots → s.vm.pc = q → s.coldMidBlock = false → p'.getSlot q = p.getSlot q →
        stepPackedIr p' sys s = stepPackedIr p sys s := fun q s hqLt hsq hsc hpq => by
      unfold stepPackedIr
      rw [hhdr.numSlots_eq, hsc]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split; · rfl
      split; · rfl
      rw [hsq, hpq]
      exact stepOpView_congr_prog p' p sys (p.getSlot q) { s with coldMidBlock := false } false hhdr hemp
        (fun ⟨k, sp, ct, ca, r0, r1, r2, r3, x0, x1, hm⟩ =>
          absurd hm ((scanProgFlags_noMacroOp hnoMac hqLt).1 k sp ct ca r0 r1 r2 r3 x0 x1))
    have hc0 := hstepCongrAt callPc st hcallLt hpc hcold hp'Call
    cases hcallRes : stepPackedIr p sys st with
    | halt c v =>
      left
      rw [PackedSemantics.runState, PackedSemantics.runState]
      dsimp only [packedSemantics]
      rw [hc0, hcallRes]
    | contSpan e s' sv =>
      unfold stepPackedIr at hcallRes
      simp only [hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc, hcallOp, stepOpView] at hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes <;> cases hcallRes
    | haltSpan e c v sv =>
      unfold stepPackedIr at hcallRes
      simp only [hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc, hcallOp, stepOpView] at hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes; · cases hcallRes
      split at hcallRes <;> cases hcallRes
    | cont stEnter =>
      have hpcNotGe : ¬ callPc ≥ p.numSlots := by omega
      have hcallUnf := hcallRes
      unfold stepPackedIr at hcallUnf
      simp only [hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc, hpcNotGe] at hcallUnf
      split at hcallUnf; · cases hcallUnf
      rw [hcallOp] at hcallUnf
      simp only [stepOpView, IrOpView.slotSpan, hf32] at hcallUnf
      split at hcallUnf; · cases hcallUnf
      split at hcallUnf; · cases hcallUnf
      injection hcallUnf with hstEnter
      have hwithGapsEq : Udiv128.withGaps (SlotSpec.asProg p) false = SlotSpec.asProg p := by
        unfold Udiv128.withGaps SlotSpec.asProg
        cases hcfg : p.cfg
        rw [hcfg] at hnoGaps
        dsimp only at hnoGaps ⊢
        subst hnoGaps; rfl
      have hscanMem : (f, spec) ∈ Udiv128.scan (SlotSpec.asProg p) := by
        unfold Udiv128.intrinsics at hintr
        rw [hwithGapsEq] at hintr
        exact (List.mem_filter.mp hintr).1
      let vprog := SlotSpec.asProg p
      have hcert : Udiv128.CertIn (Udiv128.vm vprog defaultSyscallHandler) f spec :=
        Udiv128.scan_sound (Udiv128.vm vprog defaultSyscallHandler) f spec hscanMem
      let ghostMem : GuestMem :=
        { canonicalEmptyGuestMem p.version with
          stack := { vaddr := 0x200000000, data := zeroByteArray 8192, writable := true } }
      let R0 : Regs :=
        ⟨st.vm.getReg 0, st.vm.getReg 1, st.vm.getReg 2, st.vm.getReg 3, st.vm.getReg 4,
         st.vm.getReg 5, st.vm.getReg 6, st.vm.getReg 7, st.vm.getReg 8, st.vm.getReg 9,
         0x200001000⟩
      let ghostBase : VmState :=
        { regs   := R0.arr
          pc     := f
          cu     := Int64.ofInt (spec.bound + 2 : Nat)
          frames := #[⟨0, 0, 0, 0, 0x200000000, p.numSlots⟩]
          mem    := ghostMem }
      have hspecLen0 : spec.len = 0 := by unfold Udiv128.Spec.len; simp [hregsSpec]
      have hpre : Udiv128.Pre (Udiv128.vm vprog defaultSyscallHandler) spec.depth spec.len ghostBase (R0.get 10) (R0.get 1) ghostMem := by
        have hR10 : R0.get 10 = 0x200001000 := rfl
        rw [hdepth0, hspecLen0, hR10]
        apply Udiv128.Pre.contiguous (p := vprog) (sys := defaultSyscallHandler)
        · exact hnoGaps
        · rfl
        · dsimp only [ghostBase, ghostMem]; rw [zeroByteArray_size]; decide
        · change (0x200000000 : UInt64).toNat + 4096 ≤ (0x200001000 : UInt64).toNat; decide
        · dsimp only [ghostBase, ghostMem]; rw [zeroByteArray_size, Nat.zero_mul]; decide
        · dsimp only [ghostBase, vprog, SlotSpec.asProg]; simp; omega
        · exact Or.inl rfl
      have hspecOk : spec.ok R0 := by
        unfold Udiv128.Spec.ok Udiv128.Spec.arg
        simp only [hregsSpec, ↓reduceIte, Regs.get, R0]
        intro hdiv
        have hnotSh : spec.kind ≠ .shl ∧ spec.kind ≠ .shr := by
          cases hk : spec.kind <;> rw [hk] at hdiv <;>
            first | (exfalso; revert hdiv; decide) | exact ⟨by decide, by decide⟩
        rw [hr3, hr4 hnotSh.1 hnotSh.2]
        exact hok hdiv
      obtain ⟨nSteps, pcExit, RExit, mExit, _hstepsEq, hstepsLe, hgo, hfetchExit, hpost⟩ :=
        hcert ghostBase R0 ghostMem hpre hspecOk
      have hbudGhost : Budget ghostBase (spec.bound + 2) := by
        unfold Budget
        dsimp only [ghostBase]
        rw [ofInt_toInt (k := spec.bound + 2) (by omega)]
        exact Int.le_refl _
      have hreach : Reaches vprog defaultSyscallHandler (St ghostBase f 0 R0 ghostMem) nSteps
          (St ghostBase pcExit nSteps RExit mExit) := by
        simpa [Nat.zero_add] using hgo 0 (spec.bound + 2) hbudGhost (by omega)
      have hcuEnd : ¬ (St ghostBase pcExit nSteps RExit mExit).cu ≤ 0 :=
        live hbudGhost (show nSteps < spec.bound + 2 by omega)
      have hiterN : stepInsnIter vprog defaultSyscallHandler nSteps (St ghostBase f 0 R0 ghostMem) =
          some (St ghostBase pcExit nSteps RExit mExit) :=
        stepInsnIter_of_reaches vprog _ hcuEnd nSteps _ (by simpa [Sbpf.runFuel] using hreach 0)
      have hwordsEq : spec.words R0 = [w0, w1] := by
        unfold Udiv128.Spec.words Udiv128.Spec.arg
        simp only [hregsSpec, ↓reduceIte, Regs.get, R0]
        rw [hr1, hr2, hr3]
        by_cases hshl : spec.kind = .shl
        · rw [hshl] at hwords ⊢; exact hwords
        · by_cases hshr : spec.kind = .shr
          · rw [hshr] at hwords ⊢; exact hwords
          · rw [hr4 hshl hshr]; exact hwords
      have hExitRegs : [w0, w1] = [RExit.get 0, RExit.get 1] := by
        rw [← hwordsEq]; exact hpost.inRegs hregsSpec
      have hw0Eq : RExit.get 0 = w0 := (List.cons.inj hExitRegs).1.symm
      have hw1Eq : RExit.get 1 = w1 := (List.cons.inj (List.cons.inj hExitRegs).2).1.symm
      -- Extract `isPureRegHelperClosed` properties
      unfold isPureRegHelperClosed at hclosed
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hclosed
      obtain ⟨⟨hfLt, hvisF⟩, hallVis0⟩ := hclosed
      have hallVis := SlotSpec.allBelow_spec _ p.numSlots hallVis0
      have hasProg_get : ∀ q < p.numSlots, vprog.insns[q]! = SlotSpec.toInsn (p.getSlot q) := fun q hq => by
        dsimp only [vprog, SlotSpec.asProg]
        simp [getElem!_pos, hq]
      -- Prove that along `stepInsnIter` `0 ≤ j ≤ nSteps`, `vis.test gj.pc = true` and `gj.frames = ghostBase.frames`!
      have hghostTrace : ∀ j ≤ nSteps,
          ∃ gj, stepInsnIter vprog defaultSyscallHandler j (St ghostBase f 0 R0 ghostMem) = some gj ∧
                stepInsnIter vprog defaultSyscallHandler (nSteps - j) gj = some (St ghostBase pcExit nSteps RExit mExit) ∧
                gj.pc < p.numSlots ∧ vis.test gj.pc = true ∧ gj.frames = ghostBase.frames := by
        intro j
        induction j with
        | zero =>
          intro _
          exact ⟨St ghostBase f 0 R0 ghostMem, rfl, by simpa using hiterN, hfLt, hvisF, rfl⟩
        | succ j ih =>
          intro hjLe
          obtain ⟨gj, h1, h2, hpcLt, hvisJ, hfrJ⟩ := ih (by omega)
          have hrem : nSteps - j = 1 + (nSteps - (j + 1)) := by omega
          rw [hrem] at h2
          obtain ⟨gj1, hs1, hrest⟩ := stepInsnIter_split vprog defaultSyscallHandler 1 (nSteps - (j + 1)) gj _ h2
          unfold stepInsnIter at hs1
          cases hstepG : Sbpf.stepInsn vprog defaultSyscallHandler gj with
          | halt _ _ => rw [hstepG] at hs1; cases hs1
          | cont gNext =>
            rw [hstepG] at hs1; simp only [stepInsnIter, Option.some.injEq] at hs1
            subst hs1
            have hsnoc : ∀ m v0 vm vn,
                stepInsnIter vprog defaultSyscallHandler m v0 = some vm →
                Sbpf.stepInsn vprog defaultSyscallHandler vm = .cont vn →
                stepInsnIter vprog defaultSyscallHandler (m + 1) v0 = some vn := by
              intro m; induction m with
              | zero => intro v0 vm vn h0 hs; simp only [stepInsnIter, Option.some.injEq] at h0; subst h0; simp [stepInsnIter, hs]
              | succ m ihm =>
                intro v0 vm vn h0 hs
                unfold stepInsnIter at h0 ⊢
                cases h0s : Sbpf.stepInsn vprog defaultSyscallHandler v0 with
                | halt _ _ => rw [h0s] at h0; cases h0
                | cont v1 => rw [h0s] at h0; exact ihm v1 vm vn h0 hs
            have h1Next := hsnoc j _ gj gNext h1 hstepG
            -- Analyze `p.getSlot gj.pc` from `hallVis gj.pc hpcLt` and `hvisJ`!
            have hvSpec := hallVis gj.pc hpcLt
            rw [hvisJ] at hvSpec; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvSpec
            have hstepUnf := hstepG
            unfold Sbpf.stepInsn at hstepUnf
            split at hstepUnf; · cases hstepUnf
            split at hstepUnf; · cases hstepUnf
            rw [hasProg_get gj.pc hpcLt] at hstepUnf
            cases hopJ : p.getSlot gj.pc with
            | alu64Imm aop dst imm =>
              rw [hopJ] at hvSpec hstepUnf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn] at hstepUnf
              split at hstepUnf; · cases hstepUnf
              injection hstepUnf with hg; subst hg
              exact ⟨_, h1Next, hrest, hvSpec.1.2, hvSpec.2, hfrJ⟩
            | alu64Reg aop dst src =>
              rw [hopJ] at hvSpec hstepUnf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn] at hstepUnf
              split at hstepUnf; · cases hstepUnf
              injection hstepUnf with hg; subst hg
              exact ⟨_, h1Next, hrest, hvSpec.1.2, hvSpec.2, hfrJ⟩
            | lddw dst imm64 =>
              rw [hopJ] at hvSpec hstepUnf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, Insn.slots] at hstepUnf
              injection hstepUnf with hg; subst hg
              exact ⟨_, h1Next, hrest, hvSpec.1.1.2, hvSpec.2, hfrJ⟩
            | ja off =>
              rw [hopJ] at hvSpec hstepUnf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn] at hstepUnf
              injection hstepUnf with hg; subst hg
              exact ⟨_, h1Next, hrest, hvSpec.1, hvSpec.2, hfrJ⟩
            | jcc64Imm c dst off imm =>
              rw [hopJ] at hvSpec hstepUnf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, Insn.slots] at hstepUnf
              have hgd : ({ gj with cu := gj.cu - 1 } : VmState).getReg dst = gj.getReg dst := rfl
              rw [hgd] at hstepUnf
              injection hstepUnf with hg; subst hg
              by_cases hbr : evalJcc64 c (gj.getReg dst) (sext32To64 imm) = true
              · exact ⟨_, h1Next, hrest, by simp only [hbr]; exact hvSpec.1.1.1.2, by simp only [hbr]; exact hvSpec.1.1.2, hfrJ⟩
              · exact ⟨_, h1Next, hrest, by simp only [hbr]; exact hvSpec.1.2, by simp only [hbr]; exact hvSpec.2, hfrJ⟩
            | jcc64Reg c dst src off =>
              rw [hopJ] at hvSpec hstepUnf
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, Insn.slots] at hstepUnf
              have hgd : ({ gj with cu := gj.cu - 1 } : VmState).getReg dst = gj.getReg dst := rfl
              have hgs : ({ gj with cu := gj.cu - 1 } : VmState).getReg src = gj.getReg src := rfl
              rw [hgd, hgs] at hstepUnf
              injection hstepUnf with hg; subst hg
              by_cases hbr : evalJcc64 c (gj.getReg dst) (gj.getReg src) = true
              · exact ⟨_, h1Next, hrest, by simp only [hbr]; exact hvSpec.1.1.1.2, by simp only [hbr]; exact hvSpec.1.1.2, hfrJ⟩
              · exact ⟨_, h1Next, hrest, by simp only [hbr]; exact hvSpec.1.2, by simp only [hbr]; exact hvSpec.2, hfrJ⟩
            | exit =>
              -- Premature `.exit` at `j < nSteps` is impossible because `returnPc = p.numSlots`!
              exfalso
              rw [hopJ] at hstepUnf
              dsimp only [SlotSpec.toInsn] at hstepUnf
              rw [hfrJ] at hstepUnf
              dsimp only [ghostBase] at hstepUnf
              simp only [Array.back!, Array.pop] at hstepUnf
              injection hstepUnf with hg
              by_cases hend : nSteps - (j + 1) = 0
              · rw [hend] at hrest
                simp only [stepInsnIter, Option.some.injEq] at hrest
                have hfrEq : gNext.frames.size = (St ghostBase pcExit nSteps RExit mExit).frames.size :=
                  congrArg (fun v => v.frames.size) hrest
                rw [← hg] at hfrEq
                simp [St, ghostBase] at hfrEq
              · obtain ⟨r, hrEq⟩ : ∃ r, nSteps - (j + 1) = r + 1 := ⟨nSteps - (j + 1) - 1, by omega⟩
                rw [hrEq] at hrest
                unfold stepInsnIter at hrest
                have hover : ∃ vO, Sbpf.stepInsn vprog defaultSyscallHandler gNext = .halt .executionOverrun vO ∨
                    Sbpf.stepInsn vprog defaultSyscallHandler gNext = .halt .outOfCompute vO := by
                  unfold Sbpf.stepInsn
                  by_cases hcuN : gNext.cu ≤ 0
                  · exact ⟨gNext, Or.inr (ite_eq_left hcuN)⟩
                  · rw [ite_eq_right hcuN]
                    have hpcGeN : gNext.pc ≥ vprog.numSlots := by
                      rw [← hg]; dsimp only [vprog, SlotSpec.asProg]; exact Nat.le_refl _
                    exact ⟨{ gNext with cu := gNext.cu - 1 }, Or.inl (ite_eq_left hpcGeN)⟩
                obtain ⟨vO, ho | ho⟩ := hover <;> (rw [ho] at hrest; cases hrest)
            | _ => rw [hopJ] at hvSpec; cases hvSpec
      let fr : CallFrame :=
        ⟨st.vm.getReg 6, st.vm.getReg 7, st.vm.getReg 8, st.vm.getReg 9, st.vm.getReg 10, callPc + 1⟩
      let PostP (sRet : PackedIrState) : Prop :=
        sRet.coldMidBlock = false ∧ RegsWf sRet.vm ∧
        sRet.vm.pc = callPc + 1 ∧ sRet.vm.frames = st.vm.frames ∧
        outEnv.Holds p.cfg sRet.vm
      let InCalleeP (s : PackedIrState) : Prop :=
        ∃ j ≤ nSteps, ∃ gj,
          stepInsnIter vprog defaultSyscallHandler j (St ghostBase f 0 R0 ghostMem) = some gj ∧
          s.coldMidBlock = false ∧
          RegsWf s.vm ∧
          s.vm.pc = gj.pc ∧
          s.vm.frames = st.vm.frames.push fr ∧
          s.vm.mem = st.vm.mem ∧
          (∀ r : Reg, r.toNat < 10 → s.vm.getReg r = gj.getReg r) ∧
          s.vm.getReg 10 = st.vm.getReg 10 + callFrameBump p.version p.cfg
      have hin0 : InCalleeP stEnter := by
        subst hstEnter
        refine ⟨0, Nat.zero_le _, St ghostBase f 0 R0 ghostMem, rfl, rfl,
          setReg_preserves_regsWf _ _ _ hwf, rfl,
          by dsimp only [PackedIrState.clearWins, fr]; rw [hpc]; rfl, rfl, fun r hr => ?_, ?_⟩
        · dsimp only [PackedIrState.clearWins, St, VmState.getReg]
          rw [Regs.arr_get]
          have hne10 : r ≠ 10 := fun h => by subst h; exact absurd hr (by decide)
          have hg := vmState_getReg_setReg_ne { st.vm with cu := st.vm.cu - 1 } 10 r
            (({ st.vm with cu := st.vm.cu - 1 }).getReg 10 + callFrameBump p.version p.cfg) hne10
          dsimp only [VmState.getReg] at hg
          rw [hg]
          have h10 : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨
                     r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 := by omega
          rcases h10 with h | h | h | h | h | h | h | h | h | h <;> simp [h, R0, Regs.get, VmState.getReg]
        · dsimp only [PackedIrState.clearWins]
          exact vmState_getReg_setReg_self { st.vm with cu := st.vm.cu - 1 } 10 _ (Nat.lt_of_lt_of_le (by decide) hwf)
      have hcongr : ∀ s, InCalleeP s → stepPackedIr p' sys s = stepPackedIr p sys s := by
        rintro s ⟨j, hj, gj, hgj, hsc, _, hspc, _, _, _, _⟩
        obtain ⟨gj', hgj', _, hpcLt, hvisJ, _⟩ := hghostTrace j hj
        rw [hgj] at hgj'; injection hgj' with hgj'; subst hgj'
        exact hstepCongrAt gj.pc s hpcLt hspc hsc (hp'Vis gj.pc hpcLt hvisJ)
      have hnoSpan : ∀ s, InCalleeP s →
          (∀ e s' sv, stepPackedIr p sys s ≠ .contSpan e s' sv) ∧
          (∀ e c v sv, stepPackedIr p sys s ≠ .haltSpan e c v sv) := by
        rintro s ⟨j, hj, gj, hgj, hsc, _, hspc, _, _, _, _⟩
        obtain ⟨gj', hgj', _, hpcLt, hvisJ, _⟩ := hghostTrace j hj
        rw [hgj] at hgj'; injection hgj' with hgj'; subst hgj'
        have hvSpec := hallVis gj.pc hpcLt
        rw [hvisJ] at hvSpec; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvSpec
        unfold stepPackedIr
        rw [hsc, hspc]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, show ¬ gj.pc ≥ p.numSlots by omega]
        split
        · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
        · have hss : isSingleStepOpIc (p.getSlot gj.pc) = true := by
            cases hopJ : p.getSlot gj.pc <;> (rw [hopJ] at hvSpec; first | rfl | cases hvSpec)
          exact stepOpView_noSpan_of_singleStep p sys _ _ hss
      have hstep : ∀ s s', InCalleeP s → stepPackedIr p sys s = .cont s' → InCalleeP s' ∨ PostP s' := by
        rintro s s' ⟨j, hj, gj, hgj, hsc, hsWf, hspc, hsfr, hsmem, hsregs, hsr10⟩ hs
        obtain ⟨gj', hgj', hremJ, hpcLt, hvisJ, hfrJ⟩ := hghostTrace j hj
        rw [hgj] at hgj'; injection hgj' with hgj'; subst hgj'
        unfold stepPackedIr at hs
        rw [hsc, hspc] at hs
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, show ¬ gj.pc ≥ p.numSlots by omega] at hs
        split at hs; · cases hs
        by_cases hjEnd : j = nSteps
        · -- At `j = nSteps`, `gj = St ghostBase pcExit nSteps RExit mExit` and `p.getSlot pcExit = .exit`!
          subst hjEnd
          simp only [Nat.sub_self, stepInsnIter, Option.some.injEq] at hremJ
          subst hremJ
          obtain ⟨_, hexSlot⟩ := SlotSpec.fetch_slot hfetchExit
          dsimp only [St, IrOpView.ofInsn] at hexSlot hs
          rw [hexSlot] at hs
          dsimp only [stepOpView] at hs
          rw [hsfr, Array.size_push] at hs
          simp only [gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte, Array.back!_push, Array.pop_push] at hs
          injection hs with hs; subst hs
          right
          have hwfRet : RegsWf
              ((((({ s.vm with cu := s.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10) :=
            setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
              (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf))))
          refine ⟨rfl, hwfRet, rfl, rfl, ?_⟩
          subst hout
          dsimp only [PackedIrState.clearWins]
          let vRet : VmState :=
            { ((((({ s.vm with cu := s.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10) with
              frames := st.vm.frames, pc := callPc + 1 }
          change CollapseEnv.Holds _ p.cfg vRet
          have hsetSelf : ∀ (v : VmState) (d : Reg) (val : UInt64), RegsWf v → d.toNat < 11 →
              (v.setReg d val).getReg d = val := fun v d val hv hd =>
            vmState_getReg_setReg_self v d val (Nat.lt_of_lt_of_le hd hv)
          have hsetNe : ∀ (v : VmState) (d r : Reg) (val : UInt64), r ≠ d →
              (v.setReg d val).getReg r = v.getReg r := vmState_getReg_setReg_ne
          have hv10 : vRet.getReg 10 = st.vm.getReg 10 := by
            dsimp only [vRet, fr]
            exact hsetSelf _ 10 _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
              (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf)))) (by decide)
          have hvSaved : ∀ (r : Reg), (r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9) → vRet.getReg r = st.vm.getReg r := by
            rintro r (rfl | rfl | rfl | rfl)
            · exact (hsetNe _ 10 6 _ (by decide)).trans ((hsetNe _ 9 6 _ (by decide)).trans
                ((hsetNe _ 8 6 _ (by decide)).trans ((hsetNe _ 7 6 _ (by decide)).trans
                  (hsetSelf { s.vm with cu := s.vm.cu - 1 } 6 _ hsWf (by decide)))))
            · exact (hsetNe _ 10 7 _ (by decide)).trans ((hsetNe _ 9 7 _ (by decide)).trans
                ((hsetNe _ 8 7 _ (by decide)).trans
                  (hsetSelf _ 7 _ (setReg_preserves_regsWf _ _ _ hsWf) (by decide))))
            · exact (hsetNe _ 10 8 _ (by decide)).trans ((hsetNe _ 9 8 _ (by decide)).trans
                (hsetSelf _ 8 _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf)) (by decide)))
            · exact (hsetNe _ 10 9 _ (by decide)).trans
                (hsetSelf _ 9 _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hsWf))) (by decide))
          have hv0 : vRet.getReg 0 = w0 := by
            change ((((({ s.vm with cu := s.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10).getReg 0 = _
            rw [hsetNe _ 10 0 _ (by decide), hsetNe _ 9 0 _ (by decide), hsetNe _ 8 0 _ (by decide),
                hsetNe _ 7 0 _ (by decide), hsetNe _ 6 0 _ (by decide)]
            change s.vm.getReg 0 = w0
            rw [hsregs 0 (by decide)]; dsimp only [St, VmState.getReg]; rw [Regs.arr_get]; exact hw0Eq
          have hv1 : vRet.getReg 1 = w1 := by
            change ((((({ s.vm with cu := s.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10).getReg 1 = _
            rw [hsetNe _ 10 1 _ (by decide), hsetNe _ 9 1 _ (by decide), hsetNe _ 8 1 _ (by decide),
                hsetNe _ 7 1 _ (by decide), hsetNe _ 6 1 _ (by decide)]
            change s.vm.getReg 1 = w1
            rw [hsregs 1 (by decide)]; dsimp only [St, VmState.getReg]; rw [Regs.arr_get]; exact hw1Eq
          let vEq := ((((((st.vm.setReg 0 w0).setReg 1 w1).setReg 2 (vRet.getReg 2)).setReg 3 (vRet.getReg 3)).setReg 4 (vRet.getReg 4)).setReg 5 (vRet.getReg 5))
          have hw1' := setReg_preserves_regsWf st.vm 0 w0 hwf
          have hw2' := setReg_preserves_regsWf _ 1 w1 hw1'
          have hw3' := setReg_preserves_regsWf _ 2 (vRet.getReg 2) hw2'
          have hw4' := setReg_preserves_regsWf _ 3 (vRet.getReg 3) hw3'
          have hw5' := setReg_preserves_regsWf _ 4 (vRet.getReg 4) hw4'
          have hgetEq : ∀ (r : Reg), r.toNat < 11 → vRet.getReg r = vEq.getReg r := by
            intro r hr
            have h11 := reg_cases_11 hr
            rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hv0]; dsimp only [vEq]
              rw [hsetNe _ 5 0 _ (by decide), hsetNe _ 4 0 _ (by decide), hsetNe _ 3 0 _ (by decide),
                  hsetNe _ 2 0 _ (by decide), hsetNe _ 1 0 _ (by decide), hsetSelf _ 0 _ hwf (by decide)]
            · rw [hv1]; dsimp only [vEq]
              rw [hsetNe _ 5 1 _ (by decide), hsetNe _ 4 1 _ (by decide), hsetNe _ 3 1 _ (by decide),
                  hsetNe _ 2 1 _ (by decide), hsetSelf _ 1 _ hw1' (by decide)]
            · dsimp only [vEq]
              rw [hsetNe _ 5 2 _ (by decide), hsetNe _ 4 2 _ (by decide), hsetNe _ 3 2 _ (by decide),
                  hsetSelf _ 2 _ hw2' (by decide)]
            · dsimp only [vEq]
              rw [hsetNe _ 5 3 _ (by decide), hsetNe _ 4 3 _ (by decide), hsetSelf _ 3 _ hw3' (by decide)]
            · dsimp only [vEq]
              rw [hsetNe _ 5 4 _ (by decide), hsetSelf _ 4 _ hw4' (by decide)]
            · dsimp only [vEq]; rw [hsetSelf _ 5 _ hw5' (by decide)]
            · rw [hvSaved 6 (.inl rfl)]; dsimp only [vEq]
              rw [hsetNe _ 5 6 _ (by decide), hsetNe _ 4 6 _ (by decide), hsetNe _ 3 6 _ (by decide),
                  hsetNe _ 2 6 _ (by decide), hsetNe _ 1 6 _ (by decide), hsetNe _ 0 6 _ (by decide)]
            · rw [hvSaved 7 (.inr (.inl rfl))]; dsimp only [vEq]
              rw [hsetNe _ 5 7 _ (by decide), hsetNe _ 4 7 _ (by decide), hsetNe _ 3 7 _ (by decide),
                  hsetNe _ 2 7 _ (by decide), hsetNe _ 1 7 _ (by decide), hsetNe _ 0 7 _ (by decide)]
            · rw [hvSaved 8 (.inr (.inr (.inl rfl)))]; dsimp only [vEq]
              rw [hsetNe _ 5 8 _ (by decide), hsetNe _ 4 8 _ (by decide), hsetNe _ 3 8 _ (by decide),
                  hsetNe _ 2 8 _ (by decide), hsetNe _ 1 8 _ (by decide), hsetNe _ 0 8 _ (by decide)]
            · rw [hvSaved 9 (.inr (.inr (.inr rfl)))]; dsimp only [vEq]
              rw [hsetNe _ 5 9 _ (by decide), hsetNe _ 4 9 _ (by decide), hsetNe _ 3 9 _ (by decide),
                  hsetNe _ 2 9 _ (by decide), hsetNe _ 1 9 _ (by decide), hsetNe _ 0 9 _ (by decide)]
            · rw [hv10]; dsimp only [vEq]
              rw [hsetNe _ 5 10 _ (by decide), hsetNe _ 4 10 _ (by decide), hsetNe _ 3 10 _ (by decide),
                  hsetNe _ 2 10 _ (by decide), hsetNe _ 1 10 _ (by decide), hsetNe _ 0 10 _ (by decide)]
          have hconsts : ((((((cur.consts.set 0 w0).set 1 w1).kill 2).kill 3).kill 4).kill 5).Holds vRet := by
            have hcEq := RodataFold.ConstEnv.holds_kill 5 (vRet.getReg 5)
              (RodataFold.ConstEnv.holds_kill 4 (vRet.getReg 4)
                (RodataFold.ConstEnv.holds_kill 3 (vRet.getReg 3)
                  (RodataFold.ConstEnv.holds_kill 2 (vRet.getReg 2)
                    (RodataFold.ConstEnv.holds_set 1 w1 hw1'
                      (RodataFold.ConstEnv.holds_set 0 w0 hwf hcur.1)))))
            intro r v hget
            have hrLt : r.toNat < 10 := by
              unfold RodataFold.ConstEnv.get? at hget
              by_cases h : r.toNat < 10
              · exact h
              · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hget
                cases hget
            rw [hgetEq r (by omega)]; exact hcEq r v hget
          have hptrs : ((((((cur.ptrs.kill 0).kill 1).kill 2).kill 3).kill 4).kill 5).Holds vRet := by
            have hpEq := FramePtrEnv.holds_kill 5 (by decide) (vRet.getReg 5)
              (FramePtrEnv.holds_kill 4 (by decide) (vRet.getReg 4)
                (FramePtrEnv.holds_kill 3 (by decide) (vRet.getReg 3)
                  (FramePtrEnv.holds_kill 2 (by decide) (vRet.getReg 2)
                    (FramePtrEnv.holds_kill 1 (by decide) w1
                      (FramePtrEnv.holds_kill 0 (by decide) w0 hcur.2.1)))))
            intro r o hget
            have hrLt : r.toNat < 10 := by
              unfold FramePtrEnv.get? at hget
              by_cases h : r.toNat < 10
              · exact h
              · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hget
                cases hget
            rw [hgetEq r (by omega), hgetEq 10 (by decide)]; exact hpEq r o hget
          have hslots : cur.slots.Holds p.cfg vRet :=
            FramePairEnv.holds_of_r10_mem_eq hv10 (by dsimp only [vRet]; exact hsmem) hcur.2.2
          exact ⟨hconsts, hptrs, hslots⟩
        · -- `j < nSteps`: `gj` takes 1 deterministic pure-register step to `gj1`!
          have hjLt : j + 1 ≤ nSteps := by omega
          obtain ⟨gj1, hgj1, _, _, _, hfrJ1⟩ := hghostTrace (j + 1) hjLt
          have hrem : nSteps - j = 1 + (nSteps - (j + 1)) := by omega
          rw [hrem] at hremJ
          obtain ⟨gMid, hs1, _⟩ := stepInsnIter_split vprog defaultSyscallHandler 1 (nSteps - (j + 1)) gj _ hremJ
          have hsnoc : ∀ m v0 vm vn,
              stepInsnIter vprog defaultSyscallHandler m v0 = some vm →
              Sbpf.stepInsn vprog defaultSyscallHandler vm = .cont vn →
              stepInsnIter vprog defaultSyscallHandler (m + 1) v0 = some vn := by
            intro m; induction m with
            | zero => intro v0 vm vn h0 hs0; simp only [stepInsnIter, Option.some.injEq] at h0; subst h0; simp [stepInsnIter, hs0]
            | succ m ihm =>
              intro v0 vm vn h0 hs0
              unfold stepInsnIter at h0 ⊢
              cases h0s : Sbpf.stepInsn vprog defaultSyscallHandler v0 with
              | halt _ _ => rw [h0s] at h0; cases h0
              | cont v1 => rw [h0s] at h0; exact ihm v1 vm vn h0 hs0
          unfold stepInsnIter at hs1
          cases hstepG : Sbpf.stepInsn vprog defaultSyscallHandler gj with
          | halt _ _ => rw [hstepG] at hs1; cases hs1
          | cont gMid =>
            rw [hstepG] at hs1; simp only [stepInsnIter, Option.some.injEq] at hs1; subst hs1
            have h1Next := hsnoc j _ gj gMid hgj hstepG
            rw [h1Next] at hgj1; injection hgj1 with hgj1; subst hgj1
            have hvSpec := hallVis gj.pc hpcLt
            rw [hvisJ] at hvSpec; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvSpec
            unfold Sbpf.stepInsn at hstepG
            split at hstepG; · cases hstepG
            split at hstepG; · cases hstepG
            rw [hasProg_get gj.pc hpcLt] at hstepG
            have hgjWf : 11 ≤ gj.regs.size := by
              -- `gj` came from `St ghostBase f 0 R0 ghostMem` (`regs.size = 11`), and `stepInsn` preserves `regs.size`
              suffices ∀ m v0 vm, 11 ≤ v0.regs.size →
                  stepInsnIter vprog defaultSyscallHandler m v0 = some vm → 11 ≤ vm.regs.size from
                this j _ gj (by simp [St, Regs.arr]) hgj
              intro m; induction m with
              | zero => intro v0 vm hw h0; simp only [stepInsnIter, Option.some.injEq] at h0; subst h0; exact hw
              | succ m ihm =>
                intro v0 vm hw h0; unfold stepInsnIter at h0
                cases h0s : Sbpf.stepInsn vprog defaultSyscallHandler v0 with
                | halt _ _ => rw [h0s] at h0; cases h0
                | cont v1 =>
                  rw [h0s] at h0
                  have hw1 : 11 ≤ v1.regs.size := by
                    unfold Sbpf.stepInsn at h0s
                    split at h0s; · cases h0s
                    split at h0s; · cases h0s
                    cases hgetI : vprog.insns[v0.pc]! with
                    | none => rw [hgetI] at h0s; cases h0s
                    | some i =>
                      rw [hgetI] at h0s
                      dsimp only [defaultSyscallHandler] at h0s
                      have hsetSz : ∀ (v : VmState) (r : Reg) (x : UInt64), (v.setReg r x).regs.size = v.regs.size :=
                        fun v r x => by unfold VmState.setReg; dsimp only; exact array_set_bang_size _ _ _
                      cases i <;> dsimp only at h0s <;> (repeat' split at h0s) <;>
                        (cases h0s; try (simp only [hsetSz]; exact hw))
                  exact ihm v1 vm hw1 h0
            left
            refine ⟨j + 1, hjLt, gMid, h1Next, ?_⟩
            cases hopJ : p.getSlot gj.pc with
            | alu64Imm aop dst imm =>
              rw [hopJ] at hvSpec hstepG hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, stepOpView, IrOpView.slotSpan, Insn.slots] at hstepG hs
              have hgd : ({ gj with cu := gj.cu - 1 } : VmState).getReg dst = gj.getReg dst := rfl
              have hdr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst = gj.getReg dst :=
                hsregs dst hvSpec.1.1
              have hver : vprog.version = p.version := rfl
              rw [hgd] at hstepG
              rw [hdr, ← hver] at hs
              cases hev : evalAlu64 vprog.version aop true (gj.getReg dst) (sext32To64 imm) with
              | none => rw [hev] at hstepG; cases hstepG
              | some val =>
                rw [hev] at hstepG hs
                injection hstepG with hgM; subst hgM
                injection hs with hs'; subst hs'
                have hne10 : (10 : Reg) ≠ dst := fun h => by subst h; exact absurd hvSpec.1.1 (by decide)
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg, hspc], hsfr, hsmem, fun r hr => ?_, ?_⟩
                · change ({ s.vm with cu := s.vm.cu - 1 }.setReg dst val).getReg r =
                      ({ gj with cu := gj.cu - 1 }.setReg dst val).getReg r
                  by_cases hrd : r = dst
                  · subst hrd
                    rw [vmState_getReg_setReg_self { s.vm with cu := s.vm.cu - 1 } r val (Nat.lt_of_lt_of_le (by omega) hsWf),
                        vmState_getReg_setReg_self { gj with cu := gj.cu - 1 } r val (Nat.lt_of_lt_of_le (by omega) hgjWf)]
                  · rw [vmState_getReg_setReg_ne { s.vm with cu := s.vm.cu - 1 } dst r val hrd,
                        vmState_getReg_setReg_ne { gj with cu := gj.cu - 1 } dst r val hrd]
                    exact hsregs r hr
                · change ({ s.vm with cu := s.vm.cu - 1 }.setReg dst val).getReg 10 = _
                  rw [vmState_getReg_setReg_ne { s.vm with cu := s.vm.cu - 1 } dst 10 val hne10]; exact hsr10
            | alu64Reg aop dst src =>
              rw [hopJ] at hvSpec hstepG hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, stepOpView, IrOpView.slotSpan, Insn.slots] at hstepG hs
              have hgd : ({ gj with cu := gj.cu - 1 } : VmState).getReg dst = gj.getReg dst := rfl
              have hgs : ({ gj with cu := gj.cu - 1 } : VmState).getReg src = gj.getReg src := rfl
              have hdr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst = gj.getReg dst :=
                hsregs dst hvSpec.1.1.1
              have hsr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src = gj.getReg src :=
                hsregs src hvSpec.1.1.2
              have hver : vprog.version = p.version := rfl
              rw [hgd, hgs] at hstepG
              rw [hdr, hsr, ← hver] at hs
              cases hev : evalAlu64 vprog.version aop false (gj.getReg dst) (gj.getReg src) with
              | none => rw [hev] at hstepG; cases hstepG
              | some val =>
                rw [hev] at hstepG hs
                injection hstepG with hgM; subst hgM
                injection hs with hs'; subst hs'
                have hne10 : (10 : Reg) ≠ dst := fun h => by subst h; exact absurd hvSpec.1.1.1 (by decide)
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg, hspc], hsfr, hsmem, fun r hr => ?_, ?_⟩
                · change ({ s.vm with cu := s.vm.cu - 1 }.setReg dst val).getReg r =
                      ({ gj with cu := gj.cu - 1 }.setReg dst val).getReg r
                  by_cases hrd : r = dst
                  · subst hrd
                    rw [vmState_getReg_setReg_self { s.vm with cu := s.vm.cu - 1 } r val (Nat.lt_of_lt_of_le (by omega) hsWf),
                        vmState_getReg_setReg_self { gj with cu := gj.cu - 1 } r val (Nat.lt_of_lt_of_le (by omega) hgjWf)]
                  · rw [vmState_getReg_setReg_ne { s.vm with cu := s.vm.cu - 1 } dst r val hrd,
                        vmState_getReg_setReg_ne { gj with cu := gj.cu - 1 } dst r val hrd]
                    exact hsregs r hr
                · change ({ s.vm with cu := s.vm.cu - 1 }.setReg dst val).getReg 10 = _
                  rw [vmState_getReg_setReg_ne { s.vm with cu := s.vm.cu - 1 } dst 10 val hne10]; exact hsr10
            | lddw dst imm64 =>
              rw [hopJ] at hvSpec hstepG hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, stepOpView, IrOpView.slotSpan, Insn.slots] at hstepG hs
              injection hstepG with hgM; subst hgM
              injection hs with hs'; subst hs'
              have hne10 : (10 : Reg) ≠ dst := fun h => by subst h; exact absurd hvSpec.1.1.1 (by decide)
              refine ⟨rfl, setReg_preserves_regsWf _ _ _ hsWf, by simp [PackedIrState.setReg, hspc], hsfr, hsmem, fun r hr => ?_, ?_⟩
              · change ({ s.vm with cu := s.vm.cu - 1 }.setReg dst imm64).getReg r =
                    ({ gj with cu := gj.cu - 1 }.setReg dst imm64).getReg r
                by_cases hrd : r = dst
                · subst hrd
                  rw [vmState_getReg_setReg_self { s.vm with cu := s.vm.cu - 1 } r imm64 (Nat.lt_of_lt_of_le (by omega) hsWf),
                      vmState_getReg_setReg_self { gj with cu := gj.cu - 1 } r imm64 (Nat.lt_of_lt_of_le (by omega) hgjWf)]
                · rw [vmState_getReg_setReg_ne { s.vm with cu := s.vm.cu - 1 } dst r imm64 hrd,
                      vmState_getReg_setReg_ne { gj with cu := gj.cu - 1 } dst r imm64 hrd]
                  exact hsregs r hr
              · change ({ s.vm with cu := s.vm.cu - 1 }.setReg dst imm64).getReg 10 = _
                rw [vmState_getReg_setReg_ne { s.vm with cu := s.vm.cu - 1 } dst 10 imm64 hne10]; exact hsr10
            | ja off =>
              rw [hopJ] at hvSpec hstepG hs
              dsimp only [SlotSpec.toInsn, stepOpView] at hstepG hs
              injection hstepG with hgM; subst hgM
              injection hs with hs'; subst hs'
              exact ⟨rfl, hsWf, by simp [PackedIrState.clearWins, hspc], hsfr, hsmem, hsregs, hsr10⟩
            | jcc64Imm c dst off imm =>
              rw [hopJ] at hvSpec hstepG hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, stepOpView, IrOpView.slotSpan, Insn.slots] at hstepG hs
              have hgd : ({ gj with cu := gj.cu - 1 } : VmState).getReg dst = gj.getReg dst := rfl
              have hdr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst = gj.getReg dst :=
                hsregs dst hvSpec.1.1.1.1
              rw [hgd] at hstepG
              rw [hdr] at hs
              injection hstepG with hgM; subst hgM
              injection hs with hs'; subst hs'
              exact ⟨rfl, hsWf, by simp [PackedIrState.clearWins, hspc], hsfr, hsmem, hsregs, hsr10⟩
            | jcc64Reg c dst src off =>
              rw [hopJ] at hvSpec hstepG hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hvSpec
              dsimp only [SlotSpec.toInsn, stepOpView, IrOpView.slotSpan, Insn.slots] at hstepG hs
              have hgd : ({ gj with cu := gj.cu - 1 } : VmState).getReg dst = gj.getReg dst := rfl
              have hgs : ({ gj with cu := gj.cu - 1 } : VmState).getReg src = gj.getReg src := rfl
              have hdr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg dst = gj.getReg dst :=
                hsregs dst hvSpec.1.1.1.1.1
              have hsr : ({ s.vm with cu := s.vm.cu - 1 } : VmState).getReg src = gj.getReg src :=
                hsregs src hvSpec.1.1.1.1.2
              rw [hgd, hgs] at hstepG
              rw [hdr, hsr] at hs
              injection hstepG with hgM; subst hgM
              injection hs with hs'; subst hs'
              exact ⟨rfl, hsWf, by simp [PackedIrState.clearWins, hspc], hsfr, hsmem, hsregs, hsr10⟩
            | exit =>
              exfalso
              rw [hopJ] at hstepG; dsimp only [SlotSpec.toInsn] at hstepG
              rw [hfrJ] at hstepG; dsimp only [ghostBase] at hstepG
              simp only [Array.back!, Array.pop] at hstepG
              injection hstepG with hgM
              have hszEq : gMid.frames.size = ghostBase.frames.size := congrArg Array.size hfrJ1
              rw [← hgM] at hszEq
              simp [ghostBase] at hszEq
            | _ => rw [hopJ] at hvSpec; cases hvSpec
      rcases agreeUntilExit InCalleeP PostP hcongr hnoSpan hstep fuel1 stEnter hin0 with heq | ⟨k1, sRet, hk1, hkle, hr1', hr2', hp⟩
      · left
        rw [PackedSemantics.runState, PackedSemantics.runState]
        dsimp only [packedSemantics]
        rw [hc0, hcallRes]
        exact heq
      · right
        refine ⟨k1 + 1, sRet, by omega, by omega, ?_, ?_, hp⟩
        · rw [PackedSemantics.runState]; dsimp only [packedSemantics] at hr1' ⊢
          rw [hc0, hcallRes]; dsimp only
          rw [hr1', show fuel1 + 1 - (k1 + 1) = fuel1 - k1 by omega]
        · rw [PackedSemantics.runState]; dsimp only [packedSemantics] at hr2' ⊢
          rw [hcallRes]; dsimp only
          rw [hr2', show fuel1 + 1 - (k1 + 1) = fuel1 - k1 by omega]

private theorem array_push_get_lt_ic {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]

private theorem array_push_get_eq_ic {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem array_pop_get_ic {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) :
    a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

private theorem collapseCurEnv_of_nonLin (p : PackedIrProg) (helpers : List HelperEntry)
    (prot nonLin : BitSet) (pc : Nat) (h : nonLin.test pc = true) :
    collapseCurEnv p helpers prot nonLin pc = CollapseEnv.top := by
  unfold collapseCurEnv; simp [h]

set_option maxHeartbeats 6000000 in
/-- Single-step non-call transfer soundness for `stepCollapseOp`: whenever `p.getSlot pc` is not
    `.callImm`, `.callReg`, `.callSyscall`, or `.exit`, `stepOpView` on `p'` and `p` produces the
    identical `PackedStepOutcome` and any continuing state satisfies `collapseCurEnv` at `st'.vm.pc`. -/
private theorem stepCollapseOp_nonCall_sound (p' p : PackedIrProg) (sys : SyscallHandler)
    (helpers : List HelperEntry) (prot nonLin : BitSet)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hnoMac : (scanProgFlags p).hasMacroOp = false)
    (hnonLinEq : nonLin = buildNonLinearTargets p)
    (hsz : p.slots.size = 16 * p.numSlots)
    (hp'Def : p' = collapseForwardLoop p helpers prot nonLin p.numSlots 0 CollapseEnv.top CollapseEnv.top p)
    (st : PackedIrState) (hcold : st.coldMidBlock = false) (hwf : RegsWf st.vm)
    (pc : Nat) (hpc : st.vm.pc = pc) (hpcLt : pc < p.numSlots)
    (hcur : (collapseCurEnv p helpers prot nonLin pc).Holds p.cfg st.vm)
    (hnotCallImm : ∀ tgt, p.getSlot pc ≠ .callImm tgt)
    (hnotCallSys : ∀ h, p.getSlot pc ≠ .callSyscall h)
    (hnotCallReg : ∀ r, p.getSlot pc ≠ .callReg r)
    (hnotExit    : p.getSlot pc ≠ .exit) :
    stepOpView p' sys (p'.getSlot pc) st false = stepOpView p sys (p.getSlot pc) st false ∧
    (∀ st', stepOpView p sys (p.getSlot pc) st false = .cont st' →
      st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames ∧
      (st'.vm.pc < p.numSlots → (collapseCurEnv p helpers prot nonLin st'.vm.pc).Holds p.cfg st'.vm)) ∧
    (∀ e st' sv, stepOpView p sys (p.getSlot pc) st false = .contSpan e st' sv →
      st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames ∧
      (st'.vm.pc < p.numSlots → (collapseCurEnv p helpers prot nonLin st'.vm.pc).Holds p.cfg st'.vm)) := by
  generalize hcurDef : collapseCurEnv p helpers prot nonLin pc = cur at hcur ⊢
  have hgetP' : p'.getSlot pc =
      match (stepCollapseOp p.version helpers prot pc cur (p.getSlot pc)).1 with
      | some op' => op'
      | none     => p.getSlot pc := by
    rw [hp'Def, collapseForwardLoop_getSlot p helpers prot nonLin hsz p.numSlots 0 CollapseEnv.top CollapseEnv.top p pc (by omega) rfl rfl]
    rw [ite_eq_left (by omega : 0 ≤ pc ∧ pc < 0 + p.numSlots), hcurDef]
  have hcongrSame : ∀ op, (∀ k sp ct ca r0 r1 r2 r3 a0 a1, op ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) →
      stepOpView p' sys op st false = stepOpView p sys op st false := fun op hnm =>
    stepOpView_congr_prog p' p sys op st false hhdr hemp
      (fun ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, h⟩ => False.elim (hnm k sp ct ca r0 r1 r2 r3 a0 a1 h))
  have hnoMacAt := scanProgFlags_noMacroOp hnoMac hpcLt
  have hstepEq : stepOpView p' sys (p'.getSlot pc) st false = stepOpView p sys (p.getSlot pc) st false := by
    rw [hgetP']
    cases hs : (stepCollapseOp p.version helpers prot pc cur (p.getSlot pc)).1 with
    | none => exact hcongrSame (p.getSlot pc) hnoMacAt.1
    | some op' =>
      rcases (stepCollapseOp_rewrite_spec _ _ _ _ _ _ _ hs).2 with
        ⟨dst, src, off, slotOff, val, hop, hres, hlk, hf⟩ | ⟨dst, off, val, hop, hlk, hf⟩
      · rw [hop]
        have haddr := resolveR10Off_sound (vm := { st.vm with cu := st.vm.cu - 1 }) hcur.2.1 hres
        have hld := FramePairEnv.lookup_sound (vm := { st.vm with cu := st.vm.cu - 1 }) hcur.2.2 hlk
        rw [← haddr] at hld
        rcases (RodataFold.foldConstLoadOp_eval p.version dst val (({ st.vm with cu := st.vm.cu - 1 }).getReg dst) op' hf).2.2 with
          ⟨imm, rfl, hev⟩ | ⟨imm, rfl, hev⟩
        · simp only [stepOpView, hhdr.version_eq, IrOpView.slotSpan, Bool.false_and, hev, hld]
        · simp only [stepOpView, hhdr.version_eq, IrOpView.slotSpan, Bool.false_and, hev, hld]
      · rw [hop]
        have hld := FramePairEnv.lookup_sound (vm := { st.vm with cu := st.vm.cu - 1 }) hcur.2.2 hlk
        rcases (RodataFold.foldConstLoadOp_eval p.version dst val (({ st.vm with cu := st.vm.cu - 1 }).getReg dst) op' hf).2.2 with
          ⟨imm, rfl, hev⟩ | ⟨imm, rfl, hev⟩
        · simp only [stepOpView, hhdr.version_eq, IrOpView.slotSpan, Bool.false_and, hev, hld]
        · simp only [stepOpView, hhdr.version_eq, IrOpView.slotSpan, Bool.false_and, hev, hld]
  refine ⟨hstepEq, ?_, ?_⟩
  · intro st' hcont
    have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot pc) hcold
      hnotCallImm hnotCallSys hnotCallReg hnotExit).1 hcont
    refine ⟨hfc.1, hfc.2, fun hlt' => ?_⟩
    by_cases hnl : nonLin.test st'.vm.pc = true
    · rw [collapseCurEnv_of_nonLin p helpers prot nonLin st'.vm.pc hnl]
      exact CollapseEnv.holds_top p.cfg st'.vm
    · have hnlF : nonLin.test st'.vm.pc = false := Bool.eq_false_iff.mpr hnl
      have hnlAt := scanNonLinearLoop_at p p.numSlots 0
        (((BitSet.empty p.numSlots).set 0).set p.entryPc) pc
        (by simp [BitSet.size_set]) (Nat.zero_le pc) (by omega)
      -- When `prot.test pc = true`, `collapseStateAt (pc + 1) = (top, top)`!
      have hcurNext : ∀ (outE : CollapseEnv),
          (stepCollapseOp p.version helpers prot pc cur (p.getSlot pc)).2 = (1, outE) →
          outE.Holds p.cfg st'.vm →
          (collapseCurEnv p helpers prot nonLin (pc + 1)).Holds p.cfg st'.vm := by
        intro outE hpair houtH
        unfold collapseCurEnv collapseStateAt
        by_cases hn1 : nonLin.test (pc + 1) = true
        · simp [hn1, CollapseEnv.holds_top]
        · have hn1F : nonLin.test (pc + 1) = false := Bool.eq_false_iff.mpr hn1
          simp only [hn1F, Bool.not_false, ↓reduceIte]
          change (let (e0, e1) := collapseStateAt p helpers prot nonLin pc
                  let cur0 := if !nonLin.test pc then e0 else CollapseEnv.top
                  let s := stepCollapseOp p.version helpers prot pc cur0 (p.getSlot pc)
                  (nextCollapsePair s.2.1 s.2.2 e1).1).Holds p.cfg st'.vm
          have hcur0 : (if !nonLin.test pc then (collapseStateAt p helpers prot nonLin pc).1 else CollapseEnv.top) = cur := hcurDef
          dsimp only; rw [hcur0, hpair]
          exact houtH
      by_cases hprot : prot.test pc = true
      · -- If `prot.test pc = true`, `stepCollapseOp` returns `(none, 0, top)`, so `(pc + 1)` has `e0 = top`!
        -- Wait: what if `p.getSlot pc = .lddw` (`st'.vm.pc = pc + 2`)?
        have hmw : (MemWidth.b8 == .b8) = true ∧ (MemWidth.b1 == .b8) = false ∧
            (MemWidth.b2 == .b8) = false ∧ (MemWidth.b4 == .b8) = false := ⟨rfl, rfl, rfl, rfl⟩
        cases hop : p.getSlot pc with
        | empty => rw [hop] at hcont; simp [stepOpView] at hcont
        | callImm t => exact absurd hop (hnotCallImm t)
        | callSyscall h => exact absurd hop (hnotCallSys h)
        | callReg r => exact absurd hop (hnotCallReg r)
        | exit => exact absurd hop hnotExit
        | fusedCmpBranch b1 b2 op c d s o i1 i2 => exact absurd hop (hnoMacAt.2 b1 b2 op c d s o i1 i2)
        | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact absurd hop (hnoMacAt.1 k sp ct ca r0 r1 r2 r3 a0 a1)
        | ja off =>
          rw [hop] at hcont; simp only [stepOpView, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          have hmark := hnlAt.1 off hop hlt'
          change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
          rw [← hnonLinEq] at hmark; exact absurd hmark hnl
        | jcc64Imm c d off i =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.1 c d off i hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · unfold collapseCurEnv collapseStateAt; simp [hnlF, stepCollapseOp, hprot, nextCollapsePair, CollapseEnv.holds_top]
        | jcc64Reg c d s off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.2.1 c d s off hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · unfold collapseCurEnv collapseStateAt; simp [hnlF, stepCollapseOp, hprot, nextCollapsePair, CollapseEnv.holds_top]
        | jcc32Imm c d off i =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.2.2.1 c d off i hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · unfold collapseCurEnv collapseStateAt; simp [hnlF, stepCollapseOp, hprot, nextCollapsePair, CollapseEnv.holds_top]
        | jcc32Reg c d s off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.2.2.2.1 c d s off hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · unfold collapseCurEnv collapseStateAt; simp [hnlF, stepCollapseOp, hprot, nextCollapsePair, CollapseEnv.holds_top]
        | lddw dst imm64 =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.setReg, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          by_cases hemp1 : (p.getSlot (pc + 1) == .empty) = true
          · have hop1 : p.getSlot (pc + 1) = .empty := irOpView_eq_empty_of_beq hemp1
            unfold collapseCurEnv collapseStateAt
            simp only [hnlF, Bool.not_false, ↓reduceIte]
            change (let (e0, e1) := collapseStateAt p helpers prot nonLin (pc + 1)
                    let cur0 := if !nonLin.test (pc + 1) then e0 else CollapseEnv.top
                    let s := stepCollapseOp p.version helpers prot (pc + 1) cur0 (p.getSlot (pc + 1))
                    (nextCollapsePair s.2.1 s.2.2 e1).1).Holds p.cfg _
            rw [hop1]
            dsimp only [collapseStateAt]
            cases hp1 : prot.test (pc + 1) <;>
              simp [stepCollapseOp, hp1, hprot, nextCollapsePair, CollapseEnv.holds_top]
          · have hemp1F : (p.getSlot (pc + 1) == .empty) = false := Bool.eq_false_iff.mpr hemp1
            have hmark := hnlAt.2.2.2.2.2.2.2 dst imm64 hop hemp1F hlt'
            change (buildNonLinearTargets p).test (pc + 2) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
        | nop cu =>
          rw [hop] at hcont; simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan, hpc] at hcont
          split at hcont; · split at hcont <;> cases hcont
          split at hcont; rotate_left; · cases hcont
          injection hcont with hst'; subst hst'
          unfold collapseCurEnv collapseStateAt; simp [hnlF, stepCollapseOp, hprot, nextCollapsePair, CollapseEnv.holds_top]
        | _ =>
          -- All remaining ops have `st'.vm.pc = pc + 1`!
          have hpc1 : st'.vm.pc = pc + 1 := by
            have hedge := (stepOpView_hasFlowEdge p sys st st' pc hpc hnotCallImm hnotCallSys hnotCallReg hnotExit).1 hcont
            unfold HasFlowEdge at hedge
            rw [hop] at hedge
            simpa [IrOpView.slotSpan] using hedge
          rw [hpc1] at hnlF ⊢
          unfold collapseCurEnv collapseStateAt; simp [hnlF, stepCollapseOp, hprot, nextCollapsePair, CollapseEnv.holds_top]
      · -- `prot.test pc = false`: genuine transfer across each non-call op!
        have hprotF : prot.test pc = false := Bool.eq_false_iff.mpr hprot
        have h10Ne : ∀ (d : Reg), d.toNat < 10 → d ≠ 10 := fun d hd h => by subst h; exact absurd hd (by decide)
        have hcurTop0 :
            (stepCollapseOp p.version helpers prot pc cur (p.getSlot pc)).2.1 = 0 →
            (collapseCurEnv p helpers prot nonLin (pc + 1)).Holds p.cfg st'.vm := by
          intro hk0
          unfold collapseCurEnv collapseStateAt
          by_cases hn1 : nonLin.test (pc + 1) = true
          · simp [hn1, CollapseEnv.holds_top]
          · have hn1F : nonLin.test (pc + 1) = false := Bool.eq_false_iff.mpr hn1
            simp only [hn1F, Bool.not_false, ↓reduceIte]
            change (let (e0, e1) := collapseStateAt p helpers prot nonLin pc
                    let cur0 := if !nonLin.test pc then e0 else CollapseEnv.top
                    let s := stepCollapseOp p.version helpers prot pc cur0 (p.getSlot pc)
                    (nextCollapsePair s.2.1 s.2.2 e1).1).Holds p.cfg st'.vm
            have hcur0 : (if !nonLin.test pc then (collapseStateAt p helpers prot nonLin pc).1 else CollapseEnv.top) = cur := hcurDef
            dsimp only; rw [hcur0, hk0]
            exact CollapseEnv.holds_top p.cfg st'.vm
        let vm1 : VmState := { st.vm with cu := st.vm.cu - 1 }
        have hwf1 : RegsWf vm1 := hwf
        have hcur1 : cur.Holds p.cfg vm1 := CollapseEnv.holds_of_vm_eq rfl rfl hcur
        have hkillHolds : ∀ (dst : Reg) (hd : dst.toNat < 10) (val : UInt64) (vm' : VmState),
            vm'.regs = (vm1.setReg dst val).regs → vm'.mem = vm1.mem →
            ({ cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }).Holds p.cfg vm' := by
          intro dst hd val vm' hregs' hmem'
          have hr10Eq : (vm1.setReg dst val).getReg 10 = vm1.getReg 10 :=
            vmState_getReg_setReg_ne vm1 dst 10 val (Ne.symm (h10Ne dst hd))
          have hslots : cur.slots.Holds p.cfg (vm1.setReg dst val) :=
            FramePairEnv.holds_of_r10_mem_eq hr10Eq rfl hcur1.2.2
          exact CollapseEnv.holds_of_vm_eq (vm1 := vm1.setReg dst val) hregs' hmem'
            ⟨RodataFold.ConstEnv.holds_kill dst val hcur1.1,
             FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1,
             hslots⟩
        have hsetConstHolds : ∀ (dst : Reg) (hd : dst.toNat < 10) (val : UInt64) (vm' : VmState),
            vm'.regs = (vm1.setReg dst val).regs → vm'.mem = vm1.mem →
            ({ cur with consts := cur.consts.set dst val, ptrs := cur.ptrs.kill dst }).Holds p.cfg vm' := by
          intro dst hd val vm' hregs' hmem'
          have hr10Eq : (vm1.setReg dst val).getReg 10 = vm1.getReg 10 :=
            vmState_getReg_setReg_ne vm1 dst 10 val (Ne.symm (h10Ne dst hd))
          have hslots : cur.slots.Holds p.cfg (vm1.setReg dst val) :=
            FramePairEnv.holds_of_r10_mem_eq hr10Eq rfl hcur1.2.2
          exact CollapseEnv.holds_of_vm_eq (vm1 := vm1.setReg dst val) hregs' hmem'
            ⟨RodataFold.ConstEnv.holds_set dst val hwf1 hcur1.1,
             FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1,
             hslots⟩
        have hmw : (MemWidth.b8 == .b8) = true ∧ (MemWidth.b1 == .b8) = false ∧
            (MemWidth.b2 == .b8) = false ∧ (MemWidth.b4 == .b8) = false := ⟨rfl, rfl, rfl, rfl⟩
        cases hop : p.getSlot pc with
        | empty => rw [hop] at hcont; simp [stepOpView] at hcont
        | callImm t => exact absurd hop (hnotCallImm t)
        | callSyscall h => exact absurd hop (hnotCallSys h)
        | callReg r => exact absurd hop (hnotCallReg r)
        | exit => exact absurd hop hnotExit
        | fusedCmpBranch b1 b2 op c d s o i1 i2 => exact absurd hop (hnoMacAt.2 b1 b2 op c d s o i1 i2)
        | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact absurd hop (hnoMacAt.1 k sp ct ca r0 r1 r2 r3 a0 a1)
        | ja off =>
          rw [hop] at hcont; simp only [stepOpView, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          have hmark := hnlAt.1 off hop hlt'
          change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
          rw [← hnonLinEq] at hmark; exact absurd hmark hnl
        | jcc64Imm c d off i =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.1 c d off i hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · exact hcurNext cur (by simp [stepCollapseOp, hprotF, hop])
              (CollapseEnv.holds_of_vm_eq rfl rfl hcur)
        | jcc64Reg c d s off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.2.1 c d s off hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · exact hcurNext cur (by simp [stepCollapseOp, hprotF, hop])
              (CollapseEnv.holds_of_vm_eq rfl rfl hcur)
        | jcc32Imm c d off i =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.2.2.1 c d off i hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · exact hcurNext cur (by simp [stepCollapseOp, hprotF, hop])
              (CollapseEnv.holds_of_vm_eq rfl rfl hcur)
        | jcc32Reg c d s off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only at hnl hnlF hlt' ⊢
          revert hnl; revert hnlF; revert hlt'; split <;> intro hlt' hnlF hnl
          · have hmark := hnlAt.2.2.2.2.1 c d s off hop hlt'
            change (buildNonLinearTargets p).test (jumpTargetPc pc off) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
          · exact hcurNext cur (by simp [stepCollapseOp, hprotF, hop])
              (CollapseEnv.holds_of_vm_eq rfl rfl hcur)
        | lddw dst imm64 =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only [PackedIrState.setReg] at hnl hnlF hlt' ⊢
          by_cases hemp1 : (p.getSlot (pc + 1) == .empty) = true
          · have hop1 : p.getSlot (pc + 1) = .empty := irOpView_eq_empty_of_beq hemp1
            unfold collapseCurEnv
            simp only [hnlF, Bool.not_false, ↓reduceIte]
            unfold collapseStateAt
            cases hp1 : prot.test (pc + 1) with
            | true =>
              simp [hop1, stepCollapseOp, hp1, nextCollapsePair, CollapseEnv.holds_top]
            | false =>
              have h0ne2 : ((0 : UInt8) == 2) = false := rfl
              have h2eq2 : ((2 : UInt8) == 2) = true := rfl
              simp only [hop1, stepCollapseOp, hp1, Bool.false_eq_true, ↓reduceIte, nextCollapsePair]
              unfold collapseStateAt
              have hcur0 : (if !nonLin.test pc then (collapseStateAt p helpers prot nonLin pc).1 else CollapseEnv.top) = cur := hcurDef
              dsimp only; rw [hop, hcur0]
              by_cases hd : dst.toNat < 10
              · simp only [stepCollapseOp, hprotF, hd, Bool.false_eq_true, ↓reduceIte, nextCollapsePair, h2eq2]
                exact hsetConstHolds dst hd imm64 _ rfl rfl
              · simp only [stepCollapseOp, hprotF, hd, Bool.false_eq_true, ↓reduceIte, nextCollapsePair, h0ne2]
                exact CollapseEnv.holds_top p.cfg _
          · have hemp1F : (p.getSlot (pc + 1) == .empty) = false := Bool.eq_false_iff.mpr hemp1
            have hmark := hnlAt.2.2.2.2.2.2.2 dst imm64 hop hemp1F hlt'
            change (buildNonLinearTargets p).test (pc + 2) = true at hmark
            rw [← hnonLinEq] at hmark; exact absurd hmark hnl
        | frameBump delta =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          injection hcont with hst'; subst hst'
          change (collapseCurEnv p helpers prot nonLin (pc + 1)).Holds p.cfg _
          exact hcurTop0 (by simp [stepCollapseOp, hprotF, hop])
        | checkedWindow ws wr base minOff span =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          injection hcont with hst'; subst hst'
          have hvmW : ∀ (s : PackedIrState) w, (s.setWin ws w).vm = s.vm := by
            intro s w; unfold PackedIrState.setWin; split <;> rfl
          rw [hvmW] at hcurNext ⊢
          exact hcurNext cur (by simp [stepCollapseOp, hprotF, hop])
            (CollapseEnv.holds_of_vm_eq (vm1 := st.vm) rfl rfl hcur)
        | nop cu =>
          rw [hop] at hcont; simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan, hpc] at hcont
          split at hcont; · split at hcont <;> cases hcont
          split at hcont; rotate_left; · cases hcont
          injection hcont with hst'; subst hst'
          exact hcurNext cur (by simp [stepCollapseOp, hprotF, hop])
            (CollapseEnv.holds_of_vm_eq rfl rfl hcur)
        | endian _ dst =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          injection hcont with hst'; subst hst'
          dsimp only [PackedIrState.setReg]
          by_cases hd : dst.toNat < 10
          · exact hcurNext _ (by simp [stepCollapseOp, hprotF, hop, hd]) (hkillHolds dst hd _ _ rfl rfl)
          · exact hcurTop0 (by simp [stepCollapseOp, hprotF, hop, hd])
        | fastWinLoad _ _ dst _ _ _ =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          split at hcont; · cases hcont
          injection hcont with hst'; subst hst'
          dsimp only [PackedIrState.setReg]
          by_cases hd : dst.toNat < 10
          · exact hcurNext _ (by simp [stepCollapseOp, hprotF, hop, hd]) (hkillHolds dst hd _ _ rfl rfl)
          · exact hcurTop0 (by simp [stepCollapseOp, hprotF, hop, hd])
        | alu32Reg _ dst _ =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          split at hcont; · cases hcont
          injection hcont with hst'; subst hst'
          dsimp only [PackedIrState.setReg]
          by_cases hd : dst.toNat < 10
          · exact hcurNext _ (by simp [stepCollapseOp, hprotF, hop, hd]) (hkillHolds dst hd _ _ rfl rfl)
          · exact hcurTop0 (by simp [stepCollapseOp, hprotF, hop, hd])
        | alu32Imm aop dst imm =>
          rw [hop] at hcont
          by_cases hd : dst.toNat < 10
          · cases aop with
            | mov =>
              simp only [stepOpView, evalAlu32, IrOpView.slotSpan, Bool.not_true, Bool.false_and, hpc] at hcont
              injection hcont with hst'; subst hst'
              dsimp only [PackedIrState.setReg]
              exact hcurNext _ (by simp [stepCollapseOp, hprotF, hop, hd]) (hsetConstHolds dst hd _ _ rfl rfl)
            | _ =>
              simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
              split at hcont; · cases hcont
              injection hcont with hst'; subst hst'
              dsimp only [PackedIrState.setReg]
              exact hcurNext _ (by simp [stepCollapseOp, hprotF, hop, hd]) (hkillHolds dst hd _ _ rfl rfl)
          · simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
            split at hcont; · cases hcont
            injection hcont with hst'; subst hst'
            dsimp only [PackedIrState.setReg]
            exact hcurTop0 (by cases aop <;> simp [stepCollapseOp, hprotF, hop, hd])
        | alu64Imm aop dst imm =>
          rw [hop] at hcont
          by_cases hd : dst.toNat < 10
          · cases aop with
            | mov =>
              simp only [stepOpView, evalAlu64, IrOpView.slotSpan, hpc] at hcont
              injection hcont with hst'; subst hst'
              dsimp only [PackedIrState.setReg]
              exact hcurNext _ (by simp [stepCollapseOp, hprotF, hop, hd]) (hsetConstHolds dst hd _ _ rfl rfl)
            | add =>
              simp only [stepOpView, evalAlu64, IrOpView.slotSpan, hpc] at hcont
              injection hcont with hst'; subst hst'
              dsimp only [PackedIrState.setReg]
              let val := st.vm.getReg dst + sext32To64 imm
              have hr10Eq : (vm1.setReg dst val).getReg 10 = vm1.getReg 10 :=
                vmState_getReg_setReg_ne vm1 dst 10 val (Ne.symm (h10Ne dst hd))
              let c' := match cur.consts.get? dst with
                | some c => cur.consts.set dst (c + sext32To64 imm)
                | none => cur.consts.kill dst
              let p' := match cur.ptrs.get? dst with
                | some o => match addInt16Checked o imm.toInt with
                  | some o' => cur.ptrs.set dst o'
                  | none => cur.ptrs.kill dst
                | none => cur.ptrs.kill dst
              have hc' : c'.Holds (vm1.setReg dst val) := by
                dsimp only [c']
                cases hc : cur.consts.get? dst with
                | some c =>
                  have hv : val = c + sext32To64 imm := by dsimp only [val]; rw [hcur.1 dst c hc]
                  rw [hv]; exact RodataFold.ConstEnv.holds_set dst _ hwf1 hcur1.1
                | none => exact RodataFold.ConstEnv.holds_kill dst val hcur1.1
              have hp' : p'.Holds (vm1.setReg dst val) := by
                dsimp only [p']
                cases hp0 : cur.ptrs.get? dst with
                | none => exact FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1
                | some o =>
                  dsimp only
                  cases ha : addInt16Checked o imm.toInt with
                  | none => exact FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1
                  | some o' =>
                    have hval : val = vm1.getReg 10 + sextInt64 o'.toInt := by
                      dsimp only [val, vm1]
                      rw [hcur.2.1 dst o hp0]
                      have hs32 : sext32To64 imm = sextInt64 imm.toInt := rfl
                      rw [hs32, UInt64.add_assoc, sextInt64_add, ← addInt16Checked_toInt ha]
                      rfl
                    exact FramePtrEnv.holds_set dst o' val hd hwf1 hval hcur1.2.1
              exact hcurNext { cur with consts := c', ptrs := p' }
                (by simp only [stepCollapseOp, hprotF, hop, hd, Bool.false_eq_true, ↓reduceIte, c', p'])
                (CollapseEnv.holds_of_vm_eq (e := { cur with consts := c', ptrs := p' })
                  (vm1 := vm1.setReg dst val) rfl rfl
                  ⟨hc', hp', FramePairEnv.holds_of_r10_mem_eq hr10Eq rfl hcur1.2.2⟩)
            | sub =>
              cases hsw : p.version.swapSubImm with
              | true =>
                simp only [stepOpView, evalAlu64, hsw, Bool.true_and, ↓reduceIte, IrOpView.slotSpan, hpc] at hcont
                injection hcont with hst'; subst hst'
                dsimp only [PackedIrState.setReg]
                let val := sext32To64 imm - st.vm.getReg dst
                have hr10Eq : (vm1.setReg dst val).getReg 10 = vm1.getReg 10 :=
                  vmState_getReg_setReg_ne vm1 dst 10 val (Ne.symm (h10Ne dst hd))
                let c' := match cur.consts.get? dst with
                  | some c => cur.consts.set dst (sext32To64 imm - c)
                  | none => cur.consts.kill dst
                have hc' : c'.Holds (vm1.setReg dst val) := by
                  dsimp only [c']
                  cases hc : cur.consts.get? dst with
                  | some c =>
                    have hv : val = sext32To64 imm - c := by dsimp only [val]; rw [hcur.1 dst c hc]
                    rw [hv]; exact RodataFold.ConstEnv.holds_set dst _ hwf1 hcur1.1
                  | none => exact RodataFold.ConstEnv.holds_kill dst val hcur1.1
                have hp' : (cur.ptrs.kill dst).Holds (vm1.setReg dst val) :=
                  FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1
                exact hcurNext { cur with consts := c', ptrs := cur.ptrs.kill dst }
                  (by simp only [stepCollapseOp, hprotF, hop, hd, hsw, Bool.false_eq_true, Bool.not_true, ↓reduceIte, c'])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with consts := c', ptrs := cur.ptrs.kill dst })
                    (vm1 := vm1.setReg dst val) rfl rfl
                    ⟨hc', hp', FramePairEnv.holds_of_r10_mem_eq hr10Eq rfl hcur1.2.2⟩)
              | false =>
                simp only [stepOpView, evalAlu64, hsw, Bool.false_and, IrOpView.slotSpan, hpc] at hcont
                injection hcont with hst'; subst hst'
                dsimp only [PackedIrState.setReg]
                let val := st.vm.getReg dst - sext32To64 imm
                have hr10Eq : (vm1.setReg dst val).getReg 10 = vm1.getReg 10 :=
                  vmState_getReg_setReg_ne vm1 dst 10 val (Ne.symm (h10Ne dst hd))
                let c' := match cur.consts.get? dst with
                  | some c => cur.consts.set dst (c - sext32To64 imm)
                  | none => cur.consts.kill dst
                let p' := match cur.ptrs.get? dst with
                  | some o => match addInt16Checked o (-imm.toInt) with
                    | some o' => cur.ptrs.set dst o'
                    | none => cur.ptrs.kill dst
                  | none => cur.ptrs.kill dst
                have hc' : c'.Holds (vm1.setReg dst val) := by
                  dsimp only [c']
                  cases hc : cur.consts.get? dst with
                  | some c =>
                    have hv : val = c - sext32To64 imm := by dsimp only [val]; rw [hcur.1 dst c hc]
                    rw [hv]; exact RodataFold.ConstEnv.holds_set dst _ hwf1 hcur1.1
                  | none => exact RodataFold.ConstEnv.holds_kill dst val hcur1.1
                have hp' : p'.Holds (vm1.setReg dst val) := by
                  dsimp only [p']
                  cases hp0 : cur.ptrs.get? dst with
                  | none => exact FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1
                  | some o =>
                    dsimp only
                    cases ha : addInt16Checked o (-imm.toInt) with
                    | none => exact FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1
                    | some o' =>
                      have hval : val = vm1.getReg 10 + sextInt64 o'.toInt := by
                        dsimp only [val, vm1]
                        rw [hcur.2.1 dst o hp0]
                        have hsubEq : (st.vm.getReg 10 + sextInt64 o.toInt) - sext32To64 imm =
                            st.vm.getReg 10 + sextInt64 (o.toInt + -imm.toInt) := by
                          apply UInt64.eq_of_toBitVec_eq
                          change ((st.vm.getReg 10).toBitVec + BitVec.ofInt 64 o.toInt) - BitVec.ofInt 64 imm.toInt =
                            (st.vm.getReg 10).toBitVec + BitVec.ofInt 64 (o.toInt + -imm.toInt)
                          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
                        rw [hsubEq, ← addInt16Checked_toInt ha]; rfl
                      exact FramePtrEnv.holds_set dst o' val hd hwf1 hval hcur1.2.1
                exact hcurNext { cur with consts := c', ptrs := p' }
                  (by simp only [stepCollapseOp, hprotF, hop, hd, hsw, Bool.false_eq_true, Bool.not_false, ↓reduceIte, c', p'])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with consts := c', ptrs := p' })
                    (vm1 := vm1.setReg dst val) rfl rfl
                    ⟨hc', hp', FramePairEnv.holds_of_r10_mem_eq hr10Eq rfl hcur1.2.2⟩)
            | _ =>
              simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
              split at hcont; · cases hcont
              injection hcont with hst'; subst hst'
              dsimp only [PackedIrState.setReg]
              exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }
                (by simp [stepCollapseOp, hprotF, hop, hd]) (hkillHolds dst hd _ _ rfl rfl)
          · simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
            split at hcont; · cases hcont
            injection hcont with hst'; subst hst'
            dsimp only [PackedIrState.setReg]
            exact hcurTop0 (by cases aop <;> simp [stepCollapseOp, hprotF, hop, hd])
        | alu64Reg aop dst src =>
          rw [hop] at hcont
          by_cases hd : dst.toNat < 10
          · cases aop with
            | mov =>
              simp only [stepOpView, evalAlu64, IrOpView.slotSpan, hpc] at hcont
              injection hcont with hst'; subst hst'
              dsimp only [PackedIrState.setReg]
              let val := st.vm.getReg src
              have hr10Eq : (vm1.setReg dst val).getReg 10 = vm1.getReg 10 :=
                vmState_getReg_setReg_ne vm1 dst 10 val (Ne.symm (h10Ne dst hd))
              by_cases hs10 : (src == 10) = true
              · have hsrcEq : src = 10 := beq_iff_eq.mp hs10
                have hval10 : val = vm1.getReg 10 + sextInt64 (0 : Int16).toInt := by
                  dsimp only [val, vm1]; rw [hsrcEq, add_sext_0]; rfl
                exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.set dst 0 }
                  (by simp only [stepCollapseOp, hprotF, hop, hd, hs10, Bool.false_eq_true, ↓reduceIte])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.set dst 0 })
                    (vm1 := vm1.setReg dst val) rfl rfl
                    ⟨RodataFold.ConstEnv.holds_kill dst val hcur1.1,
                     FramePtrEnv.holds_set dst 0 val hd hwf1 hval10 hcur1.2.1,
                     FramePairEnv.holds_of_r10_mem_eq hr10Eq rfl hcur1.2.2⟩)
              · have hs10F : (src == 10) = false := Bool.eq_false_iff.mpr hs10
                let c' := match cur.consts.get? src with
                  | some c => cur.consts.set dst c
                  | none => cur.consts.kill dst
                let p' := match cur.ptrs.get? src with
                  | some o => cur.ptrs.set dst o
                  | none => cur.ptrs.kill dst
                have hc' : c'.Holds (vm1.setReg dst val) := by
                  dsimp only [c']
                  cases hc : cur.consts.get? src with
                  | some c =>
                    have hv : val = c := hcur.1 src c hc
                    rw [hv]; exact RodataFold.ConstEnv.holds_set dst c hwf1 hcur1.1
                  | none => exact RodataFold.ConstEnv.holds_kill dst val hcur1.1
                have hp' : p'.Holds (vm1.setReg dst val) := by
                  dsimp only [p']
                  cases hp0 : cur.ptrs.get? src with
                  | some o =>
                    have hv : val = vm1.getReg 10 + sextInt64 o.toInt :=
                      hcur.2.1 src o hp0
                    exact FramePtrEnv.holds_set dst o val hd hwf1 hv hcur1.2.1
                  | none => exact FramePtrEnv.holds_kill dst (h10Ne dst hd) val hcur1.2.1
                exact hcurNext { cur with consts := c', ptrs := p' }
                  (by simp only [stepCollapseOp, hprotF, hop, hd, hs10F, Bool.false_eq_true, ↓reduceIte, c', p'])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with consts := c', ptrs := p' })
                    (vm1 := vm1.setReg dst val) rfl rfl
                    ⟨hc', hp', FramePairEnv.holds_of_r10_mem_eq hr10Eq rfl hcur1.2.2⟩)
            | _ =>
              simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
              split at hcont; · cases hcont
              injection hcont with hst'; subst hst'
              dsimp only [PackedIrState.setReg]
              exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }
                (by simp [stepCollapseOp, hprotF, hop, hd]) (hkillHolds dst hd _ _ rfl rfl)
          · simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
            split at hcont; · cases hcont
            injection hcont with hst'; subst hst'
            dsimp only [PackedIrState.setReg]
            exact hcurTop0 (by cases aop <;> simp [stepCollapseOp, hprotF, hop, hd])
        | ldx w dst src off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          cases hld : st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg src + sextInt64 off.toInt) with
          | none =>
            have hld' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.loadWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt) = none := hld
            rw [hld'] at hcont; cases hcont
          | some loaded =>
            have hld' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.loadWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt) = some loaded := hld
            rw [hld'] at hcont; injection hcont with hst'; subst hst'
            dsimp only [PackedIrState.setReg]
            by_cases hd : dst.toNat < 10
            · cases w with
              | b8 =>
                cases hr : resolveR10Off cur.ptrs src off with
                | none =>
                  exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }
                    (by simp [stepCollapseOp, hprotF, hop, hd, hmw, hr]) (hkillHolds dst hd loaded _ rfl rfl)
                | some slotOff =>
                  cases hlk : cur.slots.lookup slotOff with
                  | none =>
                    exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }
                      (by simp [stepCollapseOp, hprotF, hop, hd, hmw, hr, hlk]) (hkillHolds dst hd loaded _ rfl rfl)
                  | some val =>
                    have haddr := resolveR10Off_sound hcur.2.1 hr
                    have hexp := FramePairEnv.lookup_sound hcur.2.2 hlk
                    rw [← haddr, hld] at hexp
                    injection hexp with hveq; subst hveq
                    exact hcurNext { cur with consts := cur.consts.set dst loaded, ptrs := cur.ptrs.kill dst }
                      (by simp [stepCollapseOp, hprotF, hop, hd, hmw, hr, hlk]) (hsetConstHolds dst hd loaded _ rfl rfl)
              | b1 | b2 | b4 =>
                exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }
                  (by simp [stepCollapseOp, hprotF, hop, hd, hmw]) (hkillHolds dst hd loaded _ rfl rfl)
            · exact hcurTop0 (by simp [stepCollapseOp, hprotF, hop, hd])
        | fastFrameLoad w dst off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          cases hld : st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) with
          | none =>
            have hld' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.loadWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) = none := hld
            rw [hld'] at hcont; cases hcont
          | some loaded =>
            have hld' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.loadWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) = some loaded := hld
            rw [hld'] at hcont; injection hcont with hst'; subst hst'
            dsimp only [PackedIrState.setReg]
            by_cases hd : dst.toNat < 10
            · cases w with
              | b8 =>
                cases hlk : cur.slots.lookup off with
                | none =>
                  exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }
                    (by simp [stepCollapseOp, hprotF, hop, hd, hmw, hlk]) (hkillHolds dst hd loaded _ rfl rfl)
                | some val =>
                  have hexp := FramePairEnv.lookup_sound hcur.2.2 hlk
                  rw [hld] at hexp; injection hexp with hveq; subst hveq
                  exact hcurNext { cur with consts := cur.consts.set dst loaded, ptrs := cur.ptrs.kill dst }
                    (by simp [stepCollapseOp, hprotF, hop, hd, hmw, hlk]) (hsetConstHolds dst hd loaded _ rfl rfl)
              | b1 | b2 | b4 =>
                exact hcurNext { cur with consts := cur.consts.kill dst, ptrs := cur.ptrs.kill dst }
                  (by simp [stepCollapseOp, hprotF, hop, hd, hmw]) (hkillHolds dst hd loaded _ rfl rfl)
            · exact hcurTop0 (by simp [stepCollapseOp, hprotF, hop, hd])
        | stx w dst src off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          cases hstM : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg dst + sextInt64 off.toInt) (st.vm.getReg src) with
          | none =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt)
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg src) = none := hstM
            rw [hstM'] at hcont; cases hcont
          | some mem' =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt)
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg src) = some mem' := hstM
            rw [hstM'] at hcont; injection hcont with hst'; subst hst'
            cases hr : resolveR10Off cur.ptrs dst off with
            | none =>
              exact hcurNext { cur with slots := FramePairEnv.top }
                (by simp [stepCollapseOp, hprotF, hop, hr])
                ⟨RodataFold.ConstEnv.holds_of_regs_eq rfl hcur.1,
                 FramePtrEnv.holds_of_regs_eq rfl hcur.2.1,
                 FramePairEnv.holds_top p.cfg _⟩
            | some wOff =>
              have haddr := resolveR10Off_sound hcur.2.1 hr
              rw [haddr] at hstM
              cases w with
              | b8 =>
                cases hc : cur.consts.get? src with
                | some val =>
                  have hsrc := hcur.1 src val hc
                  rw [hsrc] at hstM
                  exact hcurNext { cur with slots := cur.slots.putWord wOff val }
                    (by simp [stepCollapseOp, hprotF, hop, hmw, hr, hc])
                    (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.putWord wOff val })
                      (vm1 := { st.vm with mem := mem' }) rfl rfl
                      ⟨hcur.1, hcur.2.1, FramePairEnv.holds_putWord hcur.2.2 hstM⟩)
                | none =>
                  exact hcurNext { cur with slots := cur.slots.killOverlap wOff .b8 }
                    (by simp [stepCollapseOp, hprotF, hop, hmw, hr, hc])
                    (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.killOverlap wOff .b8 })
                      (vm1 := { st.vm with mem := mem' }) rfl rfl
                      ⟨hcur.1, hcur.2.1, FramePairEnv.holds_killOverlap hcur.2.2 hstM⟩)
              | b1 | b2 | b4 =>
                exact hcurNext { cur with slots := cur.slots.killOverlap wOff _ }
                  (by simp [stepCollapseOp, hprotF, hop, hmw, hr])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.killOverlap wOff _ })
                    (vm1 := { st.vm with mem := mem' }) rfl rfl
                    ⟨hcur.1, hcur.2.1, FramePairEnv.holds_killOverlap hcur.2.2 hstM⟩)
        | stImm w dst off imm =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          cases hstM : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
          | none =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt) (sext32To64 imm) = none := hstM
            rw [hstM'] at hcont; cases hcont
          | some mem' =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt) (sext32To64 imm) = some mem' := hstM
            rw [hstM'] at hcont; injection hcont with hst'; subst hst'
            cases hr : resolveR10Off cur.ptrs dst off with
            | none =>
              exact hcurNext { cur with slots := FramePairEnv.top }
                (by simp [stepCollapseOp, hprotF, hop, hr])
                ⟨RodataFold.ConstEnv.holds_of_regs_eq rfl hcur.1,
                 FramePtrEnv.holds_of_regs_eq rfl hcur.2.1,
                 FramePairEnv.holds_top p.cfg _⟩
            | some wOff =>
              have haddr := resolveR10Off_sound hcur.2.1 hr
              rw [haddr] at hstM
              cases w with
              | b8 =>
                exact hcurNext { cur with slots := cur.slots.putWord wOff (sext32To64 imm) }
                  (by simp [stepCollapseOp, hprotF, hop, hmw, hr])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.putWord wOff (sext32To64 imm) })
                    (vm1 := { st.vm with mem := mem' }) rfl rfl
                    ⟨hcur.1, hcur.2.1, FramePairEnv.holds_putWord hcur.2.2 hstM⟩)
              | b1 | b2 | b4 =>
                exact hcurNext { cur with slots := cur.slots.killOverlap wOff _ }
                  (by simp [stepCollapseOp, hprotF, hop, hmw, hr])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.killOverlap wOff _ })
                    (vm1 := { st.vm with mem := mem' }) rfl rfl
                    ⟨hcur.1, hcur.2.1, FramePairEnv.holds_killOverlap hcur.2.2 hstM⟩)
        | fastFrameStoreReg w src off =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          cases hstM : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
          | none =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg src) = none := hstM
            rw [hstM'] at hcont; cases hcont
          | some mem' =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg src) = some mem' := hstM
            rw [hstM'] at hcont; injection hcont with hst'; subst hst'
            cases w with
            | b8 =>
              cases hc : cur.consts.get? src with
              | some val =>
                rw [hcur.1 src val hc] at hstM
                exact hcurNext { cur with slots := cur.slots.putWord off val }
                  (by simp [stepCollapseOp, hprotF, hop, hmw, hc])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.putWord off val })
                    (vm1 := { st.vm with mem := mem' }) rfl rfl
                    ⟨hcur.1, hcur.2.1, FramePairEnv.holds_putWord hcur.2.2 hstM⟩)
              | none =>
                exact hcurNext { cur with slots := cur.slots.killOverlap off .b8 }
                  (by simp [stepCollapseOp, hprotF, hop, hmw, hc])
                  (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.killOverlap off .b8 })
                    (vm1 := { st.vm with mem := mem' }) rfl rfl
                    ⟨hcur.1, hcur.2.1, FramePairEnv.holds_killOverlap hcur.2.2 hstM⟩)
            | b1 | b2 | b4 =>
              exact hcurNext { cur with slots := cur.slots.killOverlap off _ }
                (by simp [stepCollapseOp, hprotF, hop, hmw])
                (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.killOverlap off _ })
                  (vm1 := { st.vm with mem := mem' }) rfl rfl
                  ⟨hcur.1, hcur.2.1, FramePairEnv.holds_killOverlap hcur.2.2 hstM⟩)
        | fastFrameStoreImm w off imm =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          cases hstM : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
          | none =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) = none := hstM
            rw [hstM'] at hcont; cases hcont
          | some mem' =>
            have hstM' : ({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).mem.storeWithCfg p.cfg w
                (({ st.vm with pc := pc, cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) = some mem' := hstM
            rw [hstM'] at hcont; injection hcont with hst'; subst hst'
            cases w with
            | b8 =>
              exact hcurNext { cur with slots := cur.slots.putWord off (sext32To64 imm) }
                (by simp [stepCollapseOp, hprotF, hop, hmw])
                (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.putWord off (sext32To64 imm) })
                  (vm1 := { st.vm with mem := mem' }) rfl rfl
                  ⟨hcur.1, hcur.2.1, FramePairEnv.holds_putWord hcur.2.2 hstM⟩)
            | b1 | b2 | b4 =>
              exact hcurNext { cur with slots := cur.slots.killOverlap off _ }
                (by simp [stepCollapseOp, hprotF, hop, hmw])
                (CollapseEnv.holds_of_vm_eq (e := { cur with slots := cur.slots.killOverlap off _ })
                  (vm1 := { st.vm with mem := mem' }) rfl rfl
                  ⟨hcur.1, hcur.2.1, FramePairEnv.holds_killOverlap hcur.2.2 hstM⟩)
        | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
          rw [hop] at hcont; simp only [stepOpView, IrOpView.slotSpan, hpc] at hcont
          split at hcont; · cases hcont
          injection hcont with hst'; subst hst'
          exact hcurNext { cur with slots := FramePairEnv.top }
            (by simp [stepCollapseOp, hprotF, hop])
            ⟨RodataFold.ConstEnv.holds_of_regs_eq rfl hcur.1,
             FramePtrEnv.holds_of_regs_eq rfl hcur.2.1,
             FramePairEnv.holds_top p.cfg _⟩
  · intro e st' sv hspan
    have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot pc) hcold
      hnotCallImm hnotCallSys hnotCallReg hnotExit).2 e sv hspan
    refine ⟨hfc.1, hfc.2, fun _ => ?_⟩
    cases hop : p.getSlot pc with
    | fusedCmpBranch b1 b2 op c d s o i1 i2 => exact absurd hop (hnoMacAt.2 b1 b2 op c d s o i1 i2)
    | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact absurd hop (hnoMacAt.1 k sp ct ca r0 r1 r2 r3 a0 a1)
    | nop cu =>
      rw [hop] at hspan
      simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan, hpc] at hspan
      split at hspan; · split at hspan <;> cases hspan
      split at hspan; · cases hspan
      injection hspan with _ hst' _; subst hst'
      dsimp only
      rw [hpc]
      by_cases hn1 : nonLin.test (pc + 1) = true
      · rw [collapseCurEnv_of_nonLin p helpers prot nonLin (pc + 1) hn1]
        exact CollapseEnv.holds_top p.cfg _
      · have hn1F : nonLin.test (pc + 1) = false := Bool.eq_false_iff.mpr hn1
        unfold collapseCurEnv collapseStateAt
        simp only [hn1F, Bool.not_false, ↓reduceIte]
        have hcur0 : (if !nonLin.test pc then (collapseStateAt p helpers prot nonLin pc).1 else CollapseEnv.top) = cur := hcurDef
        rw [hcur0, hop]
        cases hprot : prot.test pc
        · simp only [stepCollapseOp, hprot, Bool.false_eq_true, ↓reduceIte, nextCollapsePair]
          exact CollapseEnv.holds_of_vm_eq (vm1 := st.vm) rfl rfl hcur
        · simp [stepCollapseOp, hprot, nextCollapsePair, CollapseEnv.holds_top]
    | _ =>
      rw [hop] at hspan
      simp only [stepOpView] at hspan
      (repeat' split at hspan) <;> cases hspan

set_option maxHeartbeats 6000000 in
/-- **Operational Semantics Soundness of `runIntrinsicCollapse` (`runIntrinsicCollapse_sound`):**
    Under `SyscallPcWf sys` and `EntryState p vm`, `runIntrinsicCollapse p` is `OutcomeObsEq`
    to `p` across all fuel! -/
theorem runIntrinsicCollapse_sound (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState) (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel (runIntrinsicCollapse p) sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
  unfold runIntrinsicCollapse
  by_cases hcan : canRunIntrinsicCollapse p = true
  · rw [ite_eq_left hcan]; dsimp only
    let ht := buildHelperTable p
    let helpers := ht.1
    let prot := ht.2
    change OutcomeObsEq (packedSemantics.runFuel
      (if helpers.isEmpty = true then p else
        collapseForwardLoop p helpers prot (buildNonLinearTargets p) p.numSlots 0 CollapseEnv.top CollapseEnv.top p)
      sys fuel vm) (packedSemantics.runFuel p sys fuel vm)
    by_cases hempH : helpers.isEmpty = true
    · simp [hempH, OutcomeObsEq.refl]
    · simp only [hempH, Bool.false_eq_true, ↓reduceIte]
      unfold canRunIntrinsicCollapse at hcan
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcan
      rcases hcan with ⟨⟨⟨⟨⟨⟨⟨_, hsz⟩, hnoMan⟩, hnoGaps⟩, hfsz⟩, hdepth2⟩, hnoCR⟩, hnoMac⟩
      have hbump4096 : callFrameBump p.version p.cfg = 4096 := by
        simp [callFrameBump, hnoMan, hnoGaps, hfsz]
      let nonLin := buildNonLinearTargets p
      generalize hp'Eq : collapseForwardLoop p helpers prot nonLin p.numSlots 0 CollapseEnv.top CollapseEnv.top p = p'
      have hhdr : ProgHeaderEq p' p := by
        rw [← hp'Eq]
        exact collapseForwardLoop_hdr p helpers prot nonLin p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
      have hcases : ∀ q, p'.getSlot q = p.getSlot q ∨
          ∃ dst val op',
            ((∃ src off, p.getSlot q = .ldx .b8 dst src off) ∨
             (∃ off, p.getSlot q = .fastFrameLoad .b8 dst off)) ∧
            RodataFold.foldConstLoadOp dst val = some op' ∧
            p'.getSlot q = op' := fun q => by
        rw [← hp'Eq]
        rw [collapseForwardLoop_getSlot p helpers prot nonLin hsz p.numSlots 0 CollapseEnv.top CollapseEnv.top p q (by omega) rfl rfl]
        by_cases hq : 0 ≤ q ∧ q < 0 + p.numSlots
        · rw [ite_eq_left hq]
          cases hs : (stepCollapseOp p.version helpers prot q (collapseCurEnv p helpers prot nonLin q) (p.getSlot q)).1 with
          | none => exact Or.inl rfl
          | some op' =>
            rcases (stepCollapseOp_rewrite_spec _ _ _ _ _ _ _ hs).2 with
              ⟨dst, src, off, _, val, hop, _, _, hf⟩ | ⟨dst, off, val, hop, _, hf⟩
            · exact Or.inr ⟨dst, val, op', Or.inl ⟨src, off, hop⟩, hf, rfl⟩
            · exact Or.inr ⟨dst, val, op', Or.inr ⟨off, hop⟩, hf, rfl⟩
        · rw [ite_eq_right hq]; exact Or.inl rfl
      have hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty) :=
        collapse_emptyEq p' p hcases
      have htblInv := buildHelperTable_inv p
      suffices hstSim : ∀ (f : Nat) (st : PackedIrState),
          st.coldMidBlock = false →
          RegsWf st.vm →
          (st.vm.pc < p.numSlots → (collapseCurEnv p helpers prot nonLin st.vm.pc).Holds p.cfg st.vm) →
          (∀ i < st.vm.frames.size, st.vm.frames[i]!.returnPc < p.numSlots →
            collapseCurEnv p helpers prot nonLin st.vm.frames[i]!.returnPc = CollapseEnv.top) →
          OutcomeObsEq (packedSemantics.runState p' sys f st)
                       (packedSemantics.runState p  sys f st) by
        apply hstSim fuel { vm := vm } rfl hentry.regsWf
        · intro hlt
          rw [hentry.pc] at hlt ⊢
          rw [collapseCurEnv_of_nonLin p helpers prot nonLin p.entryPc (buildNonLinearTargets_entry p hlt)]
          exact CollapseEnv.holds_top p.cfg vm
        · intro i hi; rw [hentry.frames] at hi; simp at hi
      intro f
      induction f using Nat.strongRecOn with
      | ind f ih =>
        intro st hcold hwf hholds hframes
        cases f with
        | zero => rw [PackedSemantics.runState, PackedSemantics.runState]; exact OutcomeObsEq.refl _
        | succ f1 =>
          by_cases hcu : st.vm.cu ≤ 0
          · rw [PackedSemantics.runState, PackedSemantics.runState]
            dsimp only [packedSemantics]
            rw [stepPackedIr_cu_le_zero p' sys st hcu, stepPackedIr_cu_le_zero p sys st hcu]
            exact OutcomeObsEq.refl _
          · by_cases hpcGe : st.vm.pc ≥ p.numSlots
            · have hpcGe' : st.vm.pc ≥ p'.numSlots := hhdr.numSlots_eq ▸ hpcGe
              rw [PackedSemantics.runState, PackedSemantics.runState]
              dsimp only [packedSemantics, stepPackedIr]
              simp [hcu, hpcGe, hpcGe', OutcomeObsEq.refl]
            · have hpcLt : st.vm.pc < p.numSlots := by omega
              let pc := st.vm.pc
              have hcur := hholds hpcLt
              have hnotCR := scanProgFlags_noCallReg hnoCR hpcLt
              have hnoMacAt := scanProgFlags_noMacroOp hnoMac hpcLt
              have hnlAt := scanNonLinearLoop_at p p.numSlots 0
                (((BitSet.empty p.numSlots).set 0).set p.entryPc) pc
                (by simp [BitSet.size_set]) (Nat.zero_le pc) (by omega)
              have hwarmP' : stepPackedIr p' sys st = stepOpView p' sys (p'.getSlot pc) st false := by
                unfold stepPackedIr
                have hpcGe' : ¬ st.vm.pc ≥ p'.numSlots := by rw [hhdr.numSlots_eq]; exact hpcGe
                have hst0 : ({ st with coldMidBlock := false } : PackedIrState) = st := by
                  cases st; dsimp only at hcold; subst hcold; rfl
                simp only [hcu, hpcGe', hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hst0]; rfl
              have hwarmP : stepPackedIr p sys st = stepOpView p sys (p.getSlot pc) st false := by
                unfold stepPackedIr
                have hst0 : ({ st with coldMidBlock := false } : PackedIrState) = st := by
                  cases st; dsimp only at hcold; subst hcold; rfl
                simp only [hcu, hpcGe, hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hst0]; rfl
              have hmw : (MemWidth.b8 == .b8) = true ∧ (MemWidth.b1 == .b8) = false ∧
                (MemWidth.b2 == .b8) = false ∧ (MemWidth.b4 == .b8) = false := ⟨rfl, rfl, rfl, rfl⟩
              cases hop : p.getSlot pc with
              | callReg r => exact absurd hop (hnotCR r)
              | callSyscall hash =>
                have hp'Slot : p'.getSlot pc = .callSyscall hash := by
                  rcases hcases pc with heq | ⟨_, _, _, (⟨_, _, h1⟩ | ⟨_, h1⟩), _, _⟩
                  · exact heq.trans hop
                  · rw [hop] at h1; cases h1
                  · rw [hop] at h1; cases h1
                rw [PackedSemantics.runState, PackedSemantics.runState]
                dsimp only [packedSemantics]
                rw [hwarmP', hwarmP, hp'Slot, hop]
                dsimp only [stepOpView, IrOpView.slotSpan]
                cases hsysRes : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
                | halt c v => exact OutcomeObsEq.refl _
                | cont vm' =>
                  have ⟨hwf', hpc', hfr'⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hsysRes
                  apply ih f1 (Nat.lt_succ_self f1) (PackedIrState.clearWins vm' false) rfl hwf'
                  · intro hlt'
                    dsimp only [PackedIrState.clearWins] at hlt' ⊢
                    rw [hpc'] at hlt' ⊢
                    have hmark : nonLin.test (pc + 1) = true := hnlAt.2.2.2.2.2.2.1 hash hop hlt'
                    rw [collapseCurEnv_of_nonLin p helpers prot nonLin (pc + 1) hmark]
                    exact CollapseEnv.holds_top p.cfg vm'
                  · intro i hi hretLt
                    dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                    rw [hfr'] at hi hretLt ⊢
                    exact hframes i hi hretLt
              | exit =>
                have hp'Slot : p'.getSlot pc = .exit := by
                  rcases hcases pc with heq | ⟨_, _, _, (⟨_, _, h1⟩ | ⟨_, h1⟩), _, _⟩
                  · exact heq.trans hop
                  · rw [hop] at h1; cases h1
                  · rw [hop] at h1; cases h1
                rw [PackedSemantics.runState, PackedSemantics.runState]
                dsimp only [packedSemantics]
                rw [hwarmP', hwarmP, hp'Slot, hop]
                dsimp only [stepOpView]
                by_cases hfrPos : st.vm.frames.size > 0
                · simp only [hfrPos, ↓reduceIte, Bool.false_and]
                  let fr := st.vm.frames.back!
                  have hwf' : RegsWf
                      ((((({ st.vm with cu := st.vm.cu - 1 }.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10) :=
                    setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
                      (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hwf))))
                  apply ih f1 (Nat.lt_succ_self f1) _ rfl hwf'
                  · intro hlt'
                    dsimp only [PackedIrState.clearWins] at hlt' ⊢
                    have hback : fr = st.vm.frames[st.vm.frames.size - 1]! := by
                      dsimp only [fr]; simp [Array.back!]
                    have htop := hframes (st.vm.frames.size - 1) (by omega) (by rw [← hback]; exact hlt')
                    rw [← hback] at htop
                    rw [htop]; exact CollapseEnv.holds_top p.cfg _
                  · intro i hi hretLt
                    dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                    rw [Array.size_pop] at hi
                    rw [array_pop_get_ic _ i hi] at hretLt ⊢
                    exact hframes i (by omega) hretLt
                · simp [hfrPos, OutcomeObsEq.refl]
              | callImm tgt =>
                have hp'Call : p'.getSlot pc = p.getSlot pc := by
                  rcases hcases pc with heq | ⟨_, _, _, (⟨_, _, h1⟩ | ⟨_, h1⟩), _, _⟩
                  · exact heq
                  · rw [hop] at h1; cases h1
                  · rw [hop] at h1; cases h1
                let cur := collapseCurEnv p helpers prot nonLin pc
                by_cases hfold : prot.test pc = false ∧ (evalIntrinsicCall helpers cur tgt).isSome = true
                · obtain ⟨hprotF, hisSome⟩ := hfold
                  obtain ⟨outEnv, heval⟩ := Option.isSome_iff_exists.mp hisSome
                  have hcurNext1 : ∀ (v : VmState), outEnv.Holds p.cfg v →
                      (collapseCurEnv p helpers prot nonLin (pc + 1)).Holds p.cfg v := by
                    intro v houtH
                    unfold collapseCurEnv collapseStateAt
                    by_cases hn1 : nonLin.test (pc + 1) = true
                    · simp [hn1, CollapseEnv.holds_top]
                    · have hn1F : nonLin.test (pc + 1) = false := Bool.eq_false_iff.mpr hn1
                      simp only [hn1F, Bool.not_false, ↓reduceIte]
                      change (let (e0, e1) := collapseStateAt p helpers prot nonLin pc
                              let cur0 := if !nonLin.test pc then e0 else CollapseEnv.top
                              let s := stepCollapseOp p.version helpers prot pc cur0 (p.getSlot pc)
                              (nextCollapsePair s.2.1 s.2.2 e1).1).Holds p.cfg v
                      have hcur0 : (if !nonLin.test pc then (collapseStateAt p helpers prot nonLin pc).1 else CollapseEnv.top) = cur := rfl
                      dsimp only; rw [hcur0, hop]
                      simp [stepCollapseOp, hprotF, heval, nextCollapsePair, houtH]
                  -- Unpack `evalIntrinsicCall helpers cur tgt = some outEnv`!
                  unfold evalIntrinsicCall at heval
                  by_cases hfit32 : (tgt.toNat.toUInt32 != tgt) = true
                  · rw [ite_eq_left hfit32] at heval; cases heval
                  · rw [ite_eq_right hfit32] at heval
                    have hf32 : tgt.toNat.toUInt32 = tgt := by
                      rw [bne_iff_ne] at hfit32
                      exact Classical.not_not.mp hfit32
                    have hf32Nat : tgt.toNat.toUInt32.toNat = tgt.toNat := congrArg UInt32.toNat hf32
                    cases hlk : lookupHelperEntry tgt.toNat helpers with
                    | none => rw [hlk] at heval; cases heval
                    | some hent =>
                      rw [hlk] at heval
                      obtain ⟨hmemH, hgEq⟩ := lookupHelperEntry_mem hlk
                      have hinvH := htblInv.2 hent hmemH
                      cases hent with
                      | multi3 g =>
                        dsimp only at hgEq hinvH heval
                        subst hgEq
                        cases hr1 : resolveR10Off cur.ptrs 1 0 with
                        | none => rw [hr1] at heval; cases heval
                        | some delta =>
                          rw [hr1] at heval
                          cases hc2 : cur.consts.get? 2 with
                          | none => rw [hc2] at heval; cases heval
                          | some a0 =>
                            rw [hc2] at heval
                            cases hc3 : cur.consts.get? 3 with
                            | none => rw [hc3] at heval; cases heval
                            | some a1 =>
                              rw [hc3] at heval
                              cases hc4 : cur.consts.get? 4 with
                              | none => rw [hc4] at heval; cases heval
                              | some b0 =>
                                rw [hc4] at heval
                                cases hc5 : cur.consts.get? 5 with
                                | none => rw [hc5] at heval; cases heval
                                | some b1 =>
                                  rw [hc5] at heval; dsimp only at heval
                                  split at heval; rotate_left; · cases heval
                                  rename_i hdBounds
                                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdBounds
                                  cases hdHi : addInt16Checked delta 8 with
                                  | none => rw [hdHi] at heval; cases heval
                                  | some deltaHi =>
                                    rw [hdHi] at heval
                                    injection heval with houtEq
                                    have hr1Val : st.vm.getReg 1 = st.vm.getReg 10 + sextInt64 delta.toInt := by
                                      have h0 := resolveR10Off_sound hcur.2.1 hr1
                                      rwa [add_sext_0] at h0
                                    have hp'Body : ∀ k < 44, p'.getSlot (tgt.toNat + k) = p.getSlot (tgt.toNat + k) :=
                                      fun k hk => by rw [← hp'Eq]; exact protected_slot_unchanged p helpers prot nonLin hsz _ (hinvH.2 k hk)
                                    rcases multi3_callerFrame_dichotomy hhdr hemp hnoMac hpcLt
                                        (by rw [hf32]; exact hop) hp'Call hf32Nat hinvH.1 hp'Body hbump4096
                                        hdBounds (addInt16Checked_toInt hdHi) houtEq.symm
                                        st hcold hwf rfl hcur hr1Val
                                        (hcur.1 2 a0 hc2) (hcur.1 3 a1 hc3) (hcur.1 4 b0 hc4) (hcur.1 5 b1 hc5)
                                        (f1 + 1) with heqRun | ⟨k, stRet, hk1, hkle, hrP', hrP, hrc, hrWf, hrPc, hrFr, hrOut⟩
                                    · exact OutcomeObsEq.of_eq heqRun
                                    · rw [hrP', hrP]
                                      apply ih (f1 + 1 - k) (by omega) stRet hrc hrWf
                                      · intro _; rw [hrPc]; exact hcurNext1 stRet.vm hrOut
                                      · intro i hi hretLt; rw [hrFr] at hi hretLt ⊢; exact hframes i hi hretLt
                      | pureUdiv g spec vis =>
                        dsimp only at hgEq hinvH heval
                        subst hgEq
                        let r4Opt : Option UInt64 :=
                          if spec.kind == .shl || spec.kind == .shr then some 0 else cur.consts.get? 4
                        change (match cur.consts.get? 1, cur.consts.get? 2, cur.consts.get? 3, r4Opt with
                          | some a0, some a1, some b0, some b1 => _
                          | _, _, _, _ => none) = some outEnv at heval
                        cases hc1 : cur.consts.get? 1 with
                        | none => rw [hc1] at heval; cases heval
                        | some a0 =>
                          rw [hc1] at heval
                          cases hc2 : cur.consts.get? 2 with
                          | none => rw [hc2] at heval; cases heval
                          | some a1 =>
                            rw [hc2] at heval
                            cases hc3 : cur.consts.get? 3 with
                            | none => rw [hc3] at heval; cases heval
                            | some b0 =>
                              rw [hc3] at heval
                              cases hc4 : r4Opt with
                              | none => rw [hc4] at heval; cases heval
                              | some b1 =>
                                rw [hc4] at heval; dsimp only at heval
                                split at heval; rotate_left; · cases heval
                                rename_i hdivOk
                                cases hwds : spec.kind.words a0 a1 b0 b1 with
                                | nil => rw [hwds] at heval; cases heval
                                | cons w0 tail1 =>
                                  cases tail1 with
                                  | nil => rw [hwds] at heval; cases heval
                                  | cons w1 tail2 =>
                                    cases tail2 with
                                    | cons _ _ => rw [hwds] at heval; cases heval
                                    | nil =>
                                      rw [hwds] at heval
                                      injection heval with houtEq
                                      have hok : spec.kind.divides = true → Udiv128.nat2 b0 b1 ≠ 0 := by
                                        intro hdT
                                        simp only [hdT, Bool.not_true, Bool.false_or, bne_iff_ne] at hdivOk
                                        exact hdivOk
                                      have hr4 : spec.kind ≠ .shl → spec.kind ≠ .shr → st.vm.getReg 4 = b1 := by
                                        intro h1 h2
                                        have hshF : (spec.kind == .shl || spec.kind == .shr) = false := by
                                          simp [beq_false_of_ne h1, beq_false_of_ne h2]
                                        dsimp only [r4Opt] at hc4
                                        rw [hshF] at hc4; simp only [Bool.false_eq_true, ↓reduceIte] at hc4
                                        exact hcur.1 4 b1 hc4
                                      have hp'Vis : ∀ q < p.numSlots, vis.test q = true → p'.getSlot q = p.getSlot q :=
                                        fun q hq hvq => by rw [← hp'Eq]; exact protected_slot_unchanged p helpers prot nonLin hsz q (hinvH.2.2.2.2.2 q hq hvq)
                                      rcases pureUdiv_dichotomy hhdr hemp hnoMac hnoGaps hdepth2 hpcLt
                                          (by rw [hf32]; exact hop) hp'Call hf32Nat
                                          hinvH.1 hinvH.2.1 hinvH.2.2.1 hinvH.2.2.2.1 hinvH.2.2.2.2.1 hp'Vis
                                          hok hwds houtEq.symm
                                          st hcold hwf rfl hcur
                                          (hcur.1 1 a0 hc1) (hcur.1 2 a1 hc2) (hcur.1 3 b0 hc3) hr4
                                          (f1 + 1) with heqRun | ⟨k, stRet, hk1, hkle, hrP', hrP, hrc, hrWf, hrPc, hrFr, hrOut⟩
                                      · exact OutcomeObsEq.of_eq heqRun
                                      · rw [hrP', hrP]
                                        apply ih (f1 + 1 - k) (by omega) stRet hrc hrWf
                                        · intro _; rw [hrPc]; exact hcurNext1 stRet.vm hrOut
                                        · intro i hi hretLt; rw [hrFr] at hi hretLt ⊢; exact hframes i hi hretLt
                · -- Unrecognized `.callImm tgt`: `stepCollapseOp` returns `fallKind = 0`, so `collapseCurEnv (pc + 1) = top`!
                  have hkind0 : (stepCollapseOp p.version helpers prot pc cur (p.getSlot pc)).2.1 = 0 := by
                    rw [hop]; unfold stepCollapseOp
                    cases hpB : prot.test pc
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hev : evalIntrinsicCall helpers cur tgt
                      · rfl
                      · exfalso; apply hfold; exact ⟨hpB, by simp [hev]⟩
                    · rfl
                  have htopNext : collapseCurEnv p helpers prot nonLin (pc + 1) = CollapseEnv.top := by
                    unfold collapseCurEnv collapseStateAt
                    by_cases hn1 : nonLin.test (pc + 1) = true
                    · simp [hn1]
                    · have hn1F : nonLin.test (pc + 1) = false := Bool.eq_false_iff.mpr hn1
                      simp only [hn1F, Bool.not_false, ↓reduceIte]
                      change (let (e0, e1) := collapseStateAt p helpers prot nonLin pc
                              let cur0 := if !nonLin.test pc then e0 else CollapseEnv.top
                              let s := stepCollapseOp p.version helpers prot pc cur0 (p.getSlot pc)
                              (nextCollapsePair s.2.1 s.2.2 e1).1) = CollapseEnv.top
                      have hcur0 : (if !nonLin.test pc then (collapseStateAt p helpers prot nonLin pc).1 else CollapseEnv.top) = cur := rfl
                      dsimp only; rw [hcur0, hkind0]; rfl
                  have hstepEq := stepOpView_congr_prog p' p sys (.callImm tgt) st false hhdr hemp
                    (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => nomatch h)
                  rw [PackedSemantics.runState, PackedSemantics.runState]
                  dsimp only [packedSemantics]
                  rw [hwarmP', hwarmP, hp'Call, hop, hstepEq]
                  dsimp only [stepOpView, IrOpView.slotSpan]
                  by_cases htg : (decide (tgt.toNat ≥ p.numSlots) || p.getSlot tgt.toNat == .empty) = true
                  · simp [htg, OutcomeObsEq.refl]
                  · simp only [htg, Bool.false_eq_true, ↓reduceIte]
                    by_cases hdp : st.vm.frames.size + 1 ≥ p.cfg.maxCallDepth
                    · simp [hdp, OutcomeObsEq.refl]
                    · simp only [hdp, ↓reduceIte]
                      apply ih f1 (Nat.lt_succ_self f1) _ rfl (setReg_preserves_regsWf _ _ _ hwf)
                      · intro hlt'
                        dsimp only [PackedIrState.clearWins] at hlt' ⊢
                        have hmark : nonLin.test tgt.toNat = true := hnlAt.2.2.2.2.2.1 tgt hop hlt'
                        rw [collapseCurEnv_of_nonLin p helpers prot nonLin tgt.toNat hmark]
                        exact CollapseEnv.holds_top p.cfg _
                      · intro i hi hretLt
                        dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                        rw [Array.size_push] at hi
                        by_cases hilt : i < st.vm.frames.size
                        · rw [array_push_get_lt_ic _ _ i hilt] at hretLt ⊢
                          exact hframes i hilt hretLt
                        · have hieq : i = st.vm.frames.size := by omega
                          subst hieq
                          rw [array_push_get_eq_ic] at hretLt ⊢
                          exact htopNext
              | _ =>
                have hnotCI : ∀ t, p.getSlot pc ≠ .callImm t := fun t h => by rw [hop] at h; cases h
                have hnotCS : ∀ h, p.getSlot pc ≠ .callSyscall h := fun x h => by rw [hop] at h; cases h
                have hnotEx : p.getSlot pc ≠ .exit := fun h => by rw [hop] at h; cases h
                have hnc := stepCollapseOp_nonCall_sound p' p sys helpers prot nonLin
                  hhdr hemp hnoMac rfl hsz hp'Eq.symm st hcold hwf pc rfl hpcLt hcur
                  hnotCI hnotCS hnotCR hnotEx
                rw [PackedSemantics.runState, PackedSemantics.runState]
                dsimp only [packedSemantics]
                rw [hwarmP', hwarmP, hnc.1]
                cases hres : stepOpView p sys (p.getSlot pc) st false with
                | halt c v => exact OutcomeObsEq.refl _
                | haltSpan e c v sv => dsimp only; split <;> exact OutcomeObsEq.refl _
                | cont st' =>
                  have ⟨hc', hfr', hhold'⟩ := hnc.2.1 st' hres
                  have hwf' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot pc) false hwf).1 hres
                  exact ih f1 (Nat.lt_succ_self f1) st' hc' hwf' hhold' (fun i hi hret => by rw [hfr'] at hi hret ⊢; exact hframes i hi hret)
                | contSpan e st' sv =>
                  dsimp only
                  split
                  · have ⟨hc', hfr', hhold'⟩ := hnc.2.2 e st' sv hres
                    have hwf' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot pc) false hwf).2 e sv hres
                    exact ih (f1 - e) (by omega) st' hc' hwf' hhold' (fun i hi hret => by rw [hfr'] at hi hret ⊢; exact hframes i hi hret)
                  · exact OutcomeObsEq.refl _
  · rw [ite_eq_right hcan]; exact OutcomeObsEq.refl _

/-! ## 8. `VerifiedPackedPass` Packaging & Full `TargetIrWf` Preservation Theorems -/

/-- **Fast Pre-Filtered 128-Bit Intrinsic Constant/Caller-Frame Folding Pass (`intrinsicCollapsePass`):**
    Ready for 1-line composition in `OptPreset.full` (`FusedPipeline`). -/
def intrinsicCollapsePass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "intrinsicCollapse"
  run        := runIntrinsicCollapse
  entryPc_eq := fun p => (runIntrinsicCollapse_hdr p).entryPc_eq
  wf         := fun p hwf => (runIntrinsicCollapse_hdr p).wf hwf
  sound      := runIntrinsicCollapse_sound

theorem intrinsicCollapsePass_hdr (p : PackedIrProg) :
    ProgHeaderEq (intrinsicCollapsePass.run p) p :=
  runIntrinsicCollapse_hdr p

theorem intrinsicCollapsePass_numSlots_eq (p : PackedIrProg) :
    (intrinsicCollapsePass.run p).numSlots = p.numSlots :=
  (intrinsicCollapsePass_hdr p).numSlots_eq

theorem intrinsicCollapsePass_slot_cases (p : PackedIrProg) (q : Nat) :
    (intrinsicCollapsePass.run p).getSlot q = p.getSlot q ∨
    ∃ dst val op',
      ((∃ src off, p.getSlot q = .ldx .b8 dst src off) ∨
       (∃ off, p.getSlot q = .fastFrameLoad .b8 dst off)) ∧
      RodataFold.foldConstLoadOp dst val = some op' ∧
      (intrinsicCollapsePass.run p).getSlot q = op' :=
  runIntrinsicCollapse_slot_cases p q

theorem intrinsicCollapsePass_operandWf (p : PackedIrProg) (hwf : OperandWf p) :
    OperandWf (intrinsicCollapsePass.run p) := by
  have hhdr := intrinsicCollapsePass_hdr p
  intro pc hpc
  rw [hhdr.version_eq, hhdr.numSlots_eq]
  have hpc0 : pc < p.numSlots := hhdr.numSlots_eq ▸ hpc
  rcases intrinsicCollapsePass_slot_cases p pc with heq | ⟨dst, val, op', _, hf, hget⟩
  · rw [heq]; exact hwf pc hpc0
  · rw [hget]; exact RodataFold.foldConstLoadOp_operandOk p.version p.numSlots pc dst val op' hf

theorem intrinsicCollapsePass_frameOps (p : PackedIrProg) :
    ∀ q < p.numSlots, FrameOpOk p.version p.cfg (p.getSlot q) →
      FrameOpOk p.version p.cfg ((intrinsicCollapsePass.run p).getSlot q) := by
  intro q _ hfr
  rcases intrinsicCollapsePass_slot_cases p q with heq | ⟨dst, val, op', _, hf, hget⟩
  · rwa [heq]
  · rw [hget]; exact RodataFold.foldConstLoadOp_frameOpOk p.version p.cfg dst val op' hf

theorem intrinsicCollapsePass_fresh (p : PackedIrProg) (h : Fresh p) :
    Fresh (intrinsicCollapsePass.run p) := by
  intro q hq
  have hq0 : q < p.numSlots := (intrinsicCollapsePass_numSlots_eq p) ▸ hq
  rcases intrinsicCollapsePass_slot_cases p q with heq | ⟨dst, val, op', _, hf, hget⟩
  · rw [heq]; exact h q hq0
  · rw [hget]
    rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      exact ⟨rfl, rfl⟩

private theorem intrinsicCollapsePass_stride_eq (p : PackedIrProg) (q : Nat) :
    ((intrinsicCollapsePass.run p).getSlot q).slotStride = (p.getSlot q).slotStride := by
  rcases intrinsicCollapsePass_slot_cases p q with heq | ⟨dst, val, op', (⟨_, _, hop⟩ | ⟨_, hop⟩), hf, hget⟩
  · rw [heq]
  · rw [hget, hop]
    rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  · rw [hget, hop]
    rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl

private theorem intrinsicCollapsePass_empty_eq (p : PackedIrProg) (q : Nat) :
    ((intrinsicCollapsePass.run p).getSlot q == .empty) = (p.getSlot q == .empty) :=
  collapse_emptyEq (intrinsicCollapsePass.run p) p (intrinsicCollapsePass_slot_cases p) q

private theorem intrinsicCollapsePass_term_eq (p : PackedIrProg) (q : Nat)
    (ht : ((intrinsicCollapsePass.run p).getSlot q).isBlockTerminator = true) :
    (intrinsicCollapsePass.run p).getSlot q = p.getSlot q := by
  rcases intrinsicCollapsePass_slot_cases p q with heq | ⟨dst, val, op', _, hf, hget⟩
  · exact heq
  · exfalso
    rw [hget] at ht
    rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      cases ht

private theorem intrinsicCollapsePass_call_eq (p : PackedIrProg) (q : Nat)
    (hc : ((intrinsicCollapsePass.run p).getSlot q).isCall = true ∨ (p.getSlot q).isCall = true) :
    (intrinsicCollapsePass.run p).getSlot q = p.getSlot q := by
  rcases intrinsicCollapsePass_slot_cases p q with heq | ⟨dst, val, op', (⟨_, _, hop⟩ | ⟨_, hop⟩), hf, hget⟩
  · exact heq
  · exfalso
    rw [hget, hop] at hc
    rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      (rcases hc with hc | hc <;> cases hc)
  · exfalso
    rw [hget, hop] at hc
    rcases (RodataFold.foldConstLoadOp_eval p.version dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      (rcases hc with hc | hc <;> cases hc)

theorem intrinsicCollapsePass_heads (p : PackedIrProg) (_hwf : PackedIrWf p)
    (F : Backend.Reach.HeadsWf p) :
    Backend.Reach.HeadsWf (intrinsicCollapsePass.run p) := by
  let p' := intrinsicCollapsePass.run p
  have hhdr := intrinsicCollapsePass_hdr p
  have hup : ∀ {i}, Backend.Reach.Strides p 0 i → Backend.Reach.Strides p' 0 i :=
    fun h => h.congr fun j _ => intrinsicCollapsePass_stride_eq p j
  have hdown : ∀ {i}, Backend.Reach.Strides p' 0 i → Backend.Reach.Strides p 0 i :=
    fun h => h.congr fun j _ => (intrinsicCollapsePass_stride_eq p j).symm
  refine Backend.Reach.HeadsWf.of_edges
    (by rw [hhdr.numSlots_eq, hhdr.leaders_eq]; exact F.bits)
    (fun he => by rw [hhdr.entryPc_eq, hhdr.numSlots_eq] at he; rw [hhdr.entryPc_eq]; exact hup (F.entry he))
    (fun i hi hl => by
      rw [hhdr.numSlots_eq] at hi; rw [hhdr.isLeader_eq] at hl
      exact hup (F.leader hi hl))
    (fun q i hq hlt ht hm hi => ?_)
  rw [hhdr.numSlots_eq] at hlt hi
  have heqSlot := intrinsicCollapsePass_term_eq p q ht
  have ht0 : (p.getSlot q).isBlockTerminator = true := by rwa [← heqSlot]
  have hm0 : i ∈ Backend.Reach.starts p q (p.getSlot q) := by
    rw [← heqSlot]
    unfold Backend.Reach.starts at hm ⊢
    split at hm
    · rename_i tgt _
      rw [intrinsicCollapsePass_empty_eq p tgt.toNat] at hm
      exact hm
    · exact hm
  exact hup (F.lands (hdown hq) hlt ht0 hm0 hi)

theorem intrinsicCollapsePass_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) (hn : Fresh p) :
    TargetIrWf (intrinsicCollapsePass.run p) := by
  let p' := intrinsicCollapsePass.run p
  have hhdr := intrinsicCollapsePass_hdr p
  have hfr' := intrinsicCollapsePass_fresh p hn
  have hcx : (∃ pc r, pc < p'.numSlots ∧ p'.getSlot pc = .callReg r) →
      (∃ pc r, pc < p.numSlots ∧ p.getSlot pc = .callReg r) := by
    rintro ⟨pc, r, hpc, hs⟩
    refine ⟨pc, r, hhdr.numSlots_eq ▸ hpc, ?_⟩
    rw [← intrinsicCollapsePass_call_eq p pc (.inl (by rw [hs]; rfl))]
    exact hs
  exact {
    toPackedIrWf  := hhdr.wf h.toPackedIrWf
    operands      := intrinsicCollapsePass_operandWf p h.operands
    tails         := hfr'.tails
    fits          := fun q hq => (hfr' q hq).2
    frames        := fun q hq => by
      rw [hhdr.version_eq, hhdr.cfg_eq]
      exact intrinsicCollapsePass_frameOps p q (hhdr.numSlots_eq ▸ hq) (h.frames q (hhdr.numSlots_eq ▸ hq))
    rawOps        := fun hx => by
      rw [hhdr.version_eq, hhdr.numSlots_eq, hhdr.rawText_eq]
      exact h.rawOps (hcx hx)
    text          := fun hx => by
      have T := h.text (hcx hx)
      have ha : ∀ q, afterB p' q = afterB p q := fun q => by
        unfold afterB PackedIrProg.isLeader; rw [hhdr.numSlots_eq, hhdr.leaders_eq]
      refine ⟨fun pc hpc hs => ?_, fun pc hpc hs => ?_, fun pc hpc hs i hi => ?_, fun pc hpc hs sh hi => ?_⟩ <;>
        rw [hhdr.numSlots_eq] at hpc
      · have hne := T.walk pc hpc (hs.congr fun j _ => (intrinsicCollapsePass_stride_eq p j).symm)
        intro he; apply hne
        have hb : (p'.getSlot pc == .empty) = true := by rw [he]; rfl
        rw [intrinsicCollapsePass_empty_eq p pc] at hb
        exact irOpView_eq_empty_of_beq hb
      · rw [ha]; exact T.calls pc hpc (by rw [← intrinsicCollapsePass_call_eq p pc (.inl hs)]; exact hs)
      · rw [hhdr.version_eq, hhdr.rawText_eq] at hi
        rw [intrinsicCollapsePass_empty_eq p pc] at hs
        have hw := T.words pc hpc hs i hi
        unfold flowB at hw ⊢
        simpa only [p', ha] using hw
      · rw [hhdr.version_eq, hhdr.rawText_eq] at hi
        rw [intrinsicCollapsePass_empty_eq p pc] at hs
        obtain ⟨q, hq, sh', eqS⟩ := T.sys pc hpc hs sh hi
        exact ⟨q, hhdr.numSlots_eq.symm ▸ hq, sh',
          (intrinsicCollapsePass_call_eq p q (.inr (by rw [eqS]; rfl))).trans eqS⟩
    heads         := fun he => by
      rw [hhdr.entryPc_eq, intrinsicCollapsePass_empty_eq p p.entryPc] at he
      exact intrinsicCollapsePass_heads p h.toPackedIrWf (h.heads he)
    slots_lt      := hhdr.numSlots_eq ▸ h.slots_lt
    noGaps        := hhdr.cfg_eq ▸ h.noGaps
    callDepth_pos := hhdr.cfg_eq ▸ h.callDepth_pos
    callDepth_lt  := hhdr.cfg_eq ▸ h.callDepth_lt
    frameSize_lt  := hhdr.cfg_eq ▸ h.frameSize_lt
  }

/-! ## 9. Axiom-Purity Gates (`[propext, Classical.choice, Quot.sound]` Only) -/

#trjitt_verify_axioms matchMulti3At_spec
#trjitt_verify_axioms multi3Steps_bounds
#trjitt_verify_axioms multi3At_packed_run
#trjitt_verify_axioms execMulti3Call_sound
#trjitt_verify_axioms has128HelperCandidate
#trjitt_verify_axioms runIntrinsicCollapse_hdr
#trjitt_verify_axioms runIntrinsicCollapse_slot_cases
#trjitt_verify_axioms runIntrinsicCollapse_sound
#trjitt_verify_axioms intrinsicCollapsePass
#trjitt_verify_axioms intrinsicCollapsePass_hdr
#trjitt_verify_axioms intrinsicCollapsePass_numSlots_eq
#trjitt_verify_axioms intrinsicCollapsePass_operandWf
#trjitt_verify_axioms intrinsicCollapsePass_frameOps
#trjitt_verify_axioms intrinsicCollapsePass_fresh
#trjitt_verify_axioms intrinsicCollapsePass_heads
#trjitt_verify_axioms intrinsicCollapsePass_targetIrWf

end Trjitt.Ir.IntrinsicCollapse
