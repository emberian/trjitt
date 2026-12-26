-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Multi3
import Trjitt.Ir.PassBase

/-! The relocated 44-slot multiply, its exact packed state transition and metering.
    Extracted from f43ff34, without the constant folder. -/

set_option autoImplicit false
namespace Trjitt.Ir.Multi3Packed
open Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.MemFrame Trjitt.Decompile.Summary
open Trjitt.Ir
open Trjitt.Backend (PackedSemantics)

private theorem irOpView_eq_callImm_of_beq {op : IrOpView} {tgt : UInt32}
    (h : (op == .callImm tgt) = true) : op = .callImm tgt := by
  cases op with
  | callImm t =>
    change (t == tgt) = true at h
    exact congrArg IrOpView.callImm (beq_iff_eq.mp h)
  | _ => cases h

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

#trjitt_verify_axioms matchMulti3At_spec
#trjitt_verify_axioms multi3Steps_bounds
#trjitt_verify_axioms multi3At_packed_run
#trjitt_verify_axioms execMulti3Call_sound

end Trjitt.Ir.Multi3Packed
