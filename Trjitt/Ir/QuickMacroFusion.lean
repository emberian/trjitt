-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.OpMeta
import Trjitt.Ir.PassBase
import Trjitt.Ir.MacroLiveness
import Trjitt.Ir.OperandWf
import Trjitt.Ir.FrameOps
import Trjitt.Ir.TailsWf
import Trjitt.Backend.BitVecBridges
import Trjitt.Backend.OpHeads

/-!
# Liveness-Free Single-Pass Quick Macro Fusion (`Trjitt.Ir.QuickMacroFusion`)

Fuses the highest-frequency single-destination Rust/LLVM sBPF instruction idioms in one linear
`O(N)` pass with **zero CFG construction, zero `ExactFlow`, and zero backward liveness**:

1. **`leaImm64` (2-slot)**:
   - `mov64 dst, src; add64 dst, imm` (`dst < 10`, `src < 11`, `dst ≠ src`)
2. **`zextShift64` (3-slot & 2-slot)**:
   - `mov64 dst, src; lsh64 dst, k; rsh64 dst, k` (`k ∈ {32, 48, 56}`, `dst < 10`, `src < 10`)
   - `lsh64 dst, k; rsh64 dst, k` (`k ∈ {32, 48, 56}`, `dst < 10`)
3. **`sextShift64` (3-slot & 2-slot)**:
   - `mov64 dst, src; lsh64 dst, k; arsh64 dst, k` (`k ∈ {32, 48, 56}`, `dst < 10`, `src < 10`)
   - `lsh64 dst, k; arsh64 dst, k` (`k ∈ {32, 48, 56}`, `dst < 10`)
4. **`ubfx64` (3-slot & 2-slot)**:
   - `mov64 dst, src; rsh64 dst, lsb; and64 dst, ((1 << w) - 1)` (`1 ≤ lsb < 64`, `1 ≤ w ≤ 30`, `lsb + w ≤ 64`)
   - `rsh64 dst, lsb; and64 dst, ((1 << w) - 1)`

Every fused sequence mutates ONLY the single destination register `dst < 10`, leaves all tail
slots `pc + 1 .. pc + span - 1` untouched in `slots`, matches the compact cold-replay decoder
(`ColdOp` / `X64Replay.macroInsns`) so guarded deopt slices never fall back to native clones,
and never crosses a leader or barrier bit.
Hence:
- Full `OutcomeObsEq` soundness holds with ZERO liveness analysis.
- Exact `VmState` equality holds on every non-OOC halt (`.ok` and all faults).
- `ProgHeaderEq`, `OperandWf`, `Fresh`/`TailsWf`, `FrameOpOk`, `KeepsCalls`, and `HeadsWf` are all preserved.
- The `@[csimp]` fast loop threads `slots : ByteArray` directly with inline `ByteArray.uget`
  byte pre-filtering (`0` FFI calls and `0` `PackedIrProg` field loads on non-candidates) and
  `@[noinline]` linear `RC = 1` `baWriteU64LE` slot writes.
-/

set_option autoImplicit false

namespace Trjitt.Ir.QuickMacroFusion

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Reach

/-! ## 1. Barrier Contract & Constant Helpers -/

/-- Barrier contract sufficient for straight-line macro fusion without CFG or `ExactFlow`:
    `entryPc` and every direct jump/branch/call target `< p.numSlots` is set in `barr`, and `p`
    contains no `.macroOp` slots. -/
structure BarriersOk (p : PackedIrProg) (barr : BitSet) : Prop where
  noMacro : ∀ q < p.numSlots,
    ∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1
  entry   : p.entryPc < p.numSlots → barr.test p.entryPc = true
  ja      : ∀ q < p.numSlots, ∀ off, p.getSlot q = .ja off →
    jumpTargetPc q off < p.numSlots → barr.test (jumpTargetPc q off) = true
  jcc64I  : ∀ q < p.numSlots, ∀ c d off i, p.getSlot q = .jcc64Imm c d off i →
    jumpTargetPc q off < p.numSlots → barr.test (jumpTargetPc q off) = true
  jcc64R  : ∀ q < p.numSlots, ∀ c d s off, p.getSlot q = .jcc64Reg c d s off →
    jumpTargetPc q off < p.numSlots → barr.test (jumpTargetPc q off) = true
  jcc32I  : ∀ q < p.numSlots, ∀ c d off i, p.getSlot q = .jcc32Imm c d off i →
    jumpTargetPc q off < p.numSlots → barr.test (jumpTargetPc q off) = true
  jcc32R  : ∀ q < p.numSlots, ∀ c d s off, p.getSlot q = .jcc32Reg c d s off →
    jumpTargetPc q off < p.numSlots → barr.test (jumpTargetPc q off) = true
  callImm : ∀ q < p.numSlots, ∀ tgt, p.getSlot q = .callImm tgt →
    tgt.toNat < p.numSlots → barr.test tgt.toNat = true
  fused   : ∀ q < p.numSlots, ∀ b1 b2 op c d s o i1 i2,
    p.getSlot q = .fusedCmpBranch b1 b2 op c d s o i1 i2 →
    (jumpTargetPc (q + 1) o < p.numSlots → barr.test (jumpTargetPc (q + 1) o) = true) ∧
    (q + 2 < p.numSlots → barr.test (q + 2) = true)

/-- `O(1)` unboxed bitfield mask width decoder: returns `w ∈ [1, 30]` iff `m = (1 <<< w) - 1`, else `0`. -/
@[inline] def maskWidthU32 (m : UInt32) : UInt32 :=
  if m == 0 || m ≥ 0x40000000 || (m &&& (m + 1)) != 0 then 0
  else match m with
    | 0x00000001 => 1  | 0x00000003 => 2  | 0x00000007 => 3  | 0x0000000F => 4
    | 0x0000001F => 5  | 0x0000003F => 6  | 0x0000007F => 7  | 0x000000FF => 8
    | 0x000001FF => 9  | 0x000003FF => 10 | 0x000007FF => 11 | 0x00000FFF => 12
    | 0x00001FFF => 13 | 0x00003FFF => 14 | 0x00007FFF => 15 | 0x0000FFFF => 16
    | 0x0001FFFF => 17 | 0x0003FFFF => 18 | 0x0007FFFF => 19 | 0x000FFFFF => 20
    | 0x001FFFFF => 21 | 0x003FFFFF => 22 | 0x007FFFFF => 23 | 0x00FFFFFF => 24
    | 0x01FFFFFF => 25 | 0x03FFFFFF => 26 | 0x07FFFFFF => 27 | 0x0FFFFFFF => 28
    | 0x1FFFFFFF => 29 | 0x3FFFFFFF => 30 | _ => 0

theorem maskWidthU32_spec {m : UInt32} (hne : maskWidthU32 m ≠ 0) :
    1 ≤ (maskWidthU32 m).toNat ∧ (maskWidthU32 m).toNat ≤ 30 ∧
    sext32To64 (Int32.ofUInt32 m) = (1 <<< UInt64.ofNat (maskWidthU32 m).toNat) - 1 := by
  unfold maskWidthU32 at hne ⊢
  split at hne
  · exact absurd rfl hne
  · split at hne
    all_goals first | exact absurd rfl hne | decide

/-- An interior slot `q` is free to be covered by a straight-line macro when it is neither a
    leader nor a barrier target. -/
@[inline] def interiorFree (p : PackedIrProg) (barr : BitSet) (q : Nat) : Bool :=
  !p.isLeader q && !barr.test q

theorem interiorFree_iff {p : PackedIrProg} {barr : BitSet} {q : Nat} :
    interiorFree p barr q = true ↔ p.isLeader q = false ∧ barr.test q = false := by
  unfold interiorFree
  simp only [Bool.and_eq_true, Bool.not_eq_true']

/-! ## 2. Specification Matcher & Greedy Left-to-Right Loop -/

/-- Pure `IrOpView` specification of liveness-free quick macro matching at slot `pc`.
    Every returned `(op', span)` has `span ∈ {2, 3}`, writes ONLY a single destination register
    `dst < 10`, matches `ColdOp` / `X64Replay.macroInsns` compact cold replay, and checks
    `interiorFree` on every interior slot `pc + 1 .. pc + span - 1`. -/
def matchQuickMacro (p : PackedIrProg) (barr : BitSet) (pc : Nat) : Option (IrOpView × Nat) :=
  match p.getSlot pc with
  | .alu64Reg .mov dst src =>
    if dst.toNat < 10 && pc + 2 ≤ p.numSlots && interiorFree p barr (pc + 1) then
      match p.getSlot (pc + 1) with
      | .alu64Imm .add d1 imm =>
        if d1 == dst && src.toNat < 11 && dst != src then
          some (.macroOp .leaImm64 2 2 2 dst src 0 0 imm.toUInt32 0, 2)
        else none
      | .alu64Imm .lsh d1 imm1 =>
        if d1 == dst && src.toNat < 10 && pc + 3 ≤ p.numSlots && interiorFree p barr (pc + 2) then
          let u1 := imm1.toUInt32
          match p.getSlot (pc + 2) with
          | .alu64Imm .rsh d2 imm2 =>
            if d2 == dst && u1 == imm2.toUInt32 && (u1 == 32 || u1 == 48 || u1 == 56) then
              let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
              some (.macroOp .zextShift64 3 3 3 dst src 0 0 w 0, 3)
            else none
          | .alu64Imm .arsh d2 imm2 =>
            if d2 == dst && u1 == imm2.toUInt32 && (u1 == 32 || u1 == 48 || u1 == 56) then
              let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
              some (.macroOp .sextShift64 3 3 3 dst src 0 0 w 0, 3)
            else none
          | _ => none
        else none
      | .alu64Imm .rsh d1 lsbImm =>
        let lsb := lsbImm.toUInt32
        if d1 == dst && src.toNat < 10 && pc + 3 ≤ p.numSlots && interiorFree p barr (pc + 2) &&
           (1 ≤ lsb && lsb < 64) then
          match p.getSlot (pc + 2) with
          | .alu64Imm .and d2 maskImm =>
            let w := maskWidthU32 maskImm.toUInt32
            if d2 == dst && w != 0 && lsb + w ≤ 64 then
              some (.macroOp .ubfx64 3 3 3 dst src 0 0 lsb w, 3)
            else none
          | _ => none
        else none
      | _ => none
    else none
  | .alu64Imm .lsh dst imm1 =>
    if dst.toNat < 10 && pc + 2 ≤ p.numSlots && interiorFree p barr (pc + 1) then
      let u1 := imm1.toUInt32
      match p.getSlot (pc + 1) with
      | .alu64Imm .rsh d2 imm2 =>
        if d2 == dst && u1 == imm2.toUInt32 && (u1 == 32 || u1 == 48 || u1 == 56) then
          let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
          some (.macroOp .zextShift64 2 2 2 dst dst 0 0 w 0, 2)
        else none
      | .alu64Imm .arsh d2 imm2 =>
        if d2 == dst && u1 == imm2.toUInt32 && (u1 == 32 || u1 == 48 || u1 == 56) then
          let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
          some (.macroOp .sextShift64 2 2 2 dst dst 0 0 w 0, 2)
        else none
      | _ => none
    else none
  | .alu64Imm .rsh dst lsbImm =>
    let lsb := lsbImm.toUInt32
    if dst.toNat < 10 && pc + 2 ≤ p.numSlots && interiorFree p barr (pc + 1) &&
       (1 ≤ lsb && lsb < 64) then
      match p.getSlot (pc + 1) with
      | .alu64Imm .and d2 maskImm =>
        let w := maskWidthU32 maskImm.toUInt32
        if d2 == dst && w != 0 && lsb + w ≤ 64 then
          some (.macroOp .ubfx64 2 2 2 dst dst 0 0 lsb w, 2)
        else none
      | _ => none
    else none
  | _ => none

/-- Greedy left-to-right non-overlapping quick macro fusion loop. -/
def quickMacroLoop (p : PackedIrProg) (barr : BitSet) : Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, acc => acc
  | rem + 1, pc, acc =>
    if pc ≥ p.numSlots then acc
    else
      match matchQuickMacro p barr pc with
      | some (op', sp) => quickMacroLoop p barr rem (pc + sp) (acc.setSlot pc op')
      | none => quickMacroLoop p barr rem (pc + 1) acc

/-- Run liveness-free quick macro fusion using a pre-built barrier bitset `barr`. -/
def runWithBarriers (p : PackedIrProg) (barr : BitSet) : PackedIrProg :=
  if p.slots.size == 16 * p.numSlots then
    quickMacroLoop p barr p.numSlots 0 p
  else p

/-! ## 3. Per-Rule Semantic & Structural Contract (`QuickRuleSpec`) -/

/-- Exact 2-step or 3-step single-destination simulation witness for a quick macro rule. -/
def QuickRuleStep (p : PackedIrProg) (pc : Nat) (op' : IrOpView) (sp : Nat) : Prop :=
  ∃ (dst : Reg) (valFn : VmState → UInt64),
    dst.toNat < 10 ∧
    (∀ (p2 : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState),
      s.vm.pc = pc →
      stepOpView p2 sys op' s false =
        stepMacroFixed s sp ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt sp } }.setReg dst (valFn s.vm) (pc + sp))) ∧
    (sp = 2 → ∀ (sys : SyscallHandler) (s : PackedIrState),
      RegsWf s.vm → s.vm.pc = pc → s.coldMidBlock = false →
      ∃ v1,
        stepOpView p sys (p.getSlot pc) s false =
          .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)) ∧
        stepOpView p sys (p.getSlot (pc + 1))
          ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)) false =
          .cont ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 } }.setReg dst (valFn s.vm) (pc + 2))) ∧
    (sp = 3 → ∀ (sys : SyscallHandler) (s : PackedIrState),
      RegsWf s.vm → s.vm.pc = pc → s.coldMidBlock = false →
      ∃ v1 v2,
        stepOpView p sys (p.getSlot pc) s false =
          .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)) ∧
        stepOpView p sys (p.getSlot (pc + 1))
          ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)) false =
          .cont ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 } }.setReg dst v2 (pc + 2)) ∧
        stepOpView p sys (p.getSlot (pc + 2))
          ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 } }.setReg dst v2 (pc + 2)) false =
          .cont ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 3 } }.setReg dst (valFn s.vm) (pc + 3)))

/-- Unified per-rule proof bundle for any match produced by `matchQuickMacro p barr pc`. -/
structure QuickRuleSpec (p : PackedIrProg) (barr : BitSet) (pc : Nat) (op' : IrOpView) (sp : Nat) : Prop where
  span_cases : sp = 2 ∨ sp = 3
  bound      : pc + sp ≤ p.numSlots
  op_wf      : op'.WellFormed
  op_ne_emp  : (op' == .empty) = false
  op_notFr   : op'.isFrameOp = false
  op_isMacro : ∃ k sp' ct ca r0 r1 r2 r3 a0 a1, op' = .macroOp k sp' ct ca r0 r1 r2 r3 a0 a1
  op_fresh   : op'.readsTail = false ∧ op'.fits = true
  op_ok      : op'.operandOk p.version p.numSlots pc = true
  op_stride  : op'.slotStride = sp
  op_notTerm : op'.isBlockTerminator = false
  orig_unit  : ∀ k < sp, (p.getSlot (pc + k)).slotStride = 1 ∧
               ((∀ t, p.getSlot (pc + k) ≠ .callImm t) ∧
                (∀ h, p.getSlot (pc + k) ≠ .callSyscall h) ∧
                (∀ r, p.getSlot (pc + k) ≠ .callReg r)) ∧
               (p.getSlot (pc + k)).isBlockTerminator = false ∧
               (p.getSlot (pc + k) == .empty) = false
  interior   : ∀ k, 1 ≤ k → k < sp → p.isLeader (pc + k) = false ∧ barr.test (pc + k) = false
  step       : QuickRuleStep p pc op' sp

/-! ### Helper Lemmas for State Collapsing & BitVec Algebra -/

private theorem invalidateWin_idem (w : Option LiveWindow) (dst : Reg) :
    PackedIrState.invalidateWin (PackedIrState.invalidateWin w dst) dst =
      PackedIrState.invalidateWin w dst := by
  cases w with
  | none => rfl
  | some lw =>
    unfold PackedIrState.invalidateWin
    by_cases h : (lw.baseReg == dst) = true
    · simp [h]
    · simp [h]

private theorem vmState_setReg_setReg_self (vm : VmState) (dst : Reg) (v1 v2 : UInt64) :
    (vm.setReg dst v1).setReg dst v2 = vm.setReg dst v2 := by
  unfold VmState.setReg
  congr 1
  apply Array.ext
  · simp [Array.size_set!]
  · intro i hi1 hi2
    have h1 := getElem!_pos ((vm.regs.set! dst.toNat v1).set! dst.toNat v2) i hi1
    have h2 := getElem!_pos (vm.regs.set! dst.toNat v2) i hi2
    rw [← h1, ← h2]
    by_cases he : i = dst.toNat
    · subst he
      have hlt : dst.toNat < vm.regs.size := by simp [Array.size_set!] at hi2; exact hi2
      rw [getElem_bang_set_bang_self _ _ _ (by simp [Array.size_set!]; exact hlt),
          getElem_bang_set_bang_self _ _ _ hlt]
    · rw [getElem_bang_set_bang_ne _ _ _ _ (Ne.symm he),
          getElem_bang_set_bang_ne _ _ _ _ (Ne.symm he),
          getElem_bang_set_bang_ne _ _ _ _ (Ne.symm he)]

private theorem setReg_step_collapse (s : PackedIrState) (dst : Reg) (v1 v2 : UInt64)
    (cu1 cu2 : Int64) (pc1 pc2 : Nat) :
    ({ ({ s with vm := { s.vm with cu := cu1 } }.setReg dst v1 pc1) with
         vm := { ({ s with vm := { s.vm with cu := cu1 } }.setReg dst v1 pc1).vm with cu := cu2 } }.setReg dst v2 pc2) =
    ({ s with vm := { s.vm with cu := cu2 } }.setReg dst v2 pc2) := by
  unfold PackedIrState.setReg VmState.setReg
  dsimp only
  rw [invalidateWin_idem, invalidateWin_idem]
  congr 1; congr 1
  have h1 := congrArg VmState.regs (vmState_setReg_setReg_self s.vm dst v1 v2)
  simpa only [VmState.setReg] using h1

private theorem cu_sub1_sub1 (cu : Int64) : cu - 1 - 1 = cu - Int64.ofInt 2 := by
  simpa using int64_sub_succ cu 1

private theorem cu_sub2_sub1 (cu : Int64) : cu - Int64.ofInt 2 - 1 = cu - Int64.ofInt 3 :=
  int64_sub_succ cu 2

private theorem sext32To64_neg_of_ne_min (x : UInt64) {imm : Int32}
    (hne : imm.toUInt32 ≠ 0x80000000) :
    x - sext32To64 imm = x + sext32To64 (-imm) := by
  have hgt : imm.toInt > -2147483648 := by
    have hge := imm.le_toInt
    apply Classical.byContradiction
    intro hle
    have heq : imm.toInt = -2147483648 := by omega
    apply hne
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq
    change imm.toBitVec.toInt = (0x80000000 : UInt32).toBitVec.toInt
    have : (0x80000000 : UInt32).toBitVec.toInt = -2147483648 := by decide
    rw [this]; exact heq
  have hneg : (-imm).toInt = -imm.toInt := by
    have hti : imm.toInt = imm.toBitVec.toInt := rfl
    have hlt := imm.toBitVec.toInt_lt
    have hge := imm.toBitVec.le_toInt
    change (-imm.toBitVec).toInt = -imm.toBitVec.toInt
    rw [BitVec.toInt_neg, Int.bmod_def]
    have h32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    rw [h32]; split <;> omega
  have hs : sext32To64 (-imm) = -sext32To64 imm := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 (-imm).toInt).toNat = (-(BitVec.ofInt 64 imm.toInt)).toNat
    rw [hneg, BitVec.toNat_neg, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hlt := imm.toBitVec.toInt_lt
    have h64 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
    have h64n : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    rw [h64, h64n]
    by_cases h0 : imm.toInt = 0
    · simp [h0]
    · by_cases hp : 0 < imm.toInt <;> omega
  rw [hs]; apply UInt64.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg]

private theorem int32_toUInt32_ofUInt32 (u : UInt32) : (Int32.ofUInt32 u).toUInt32 = u := rfl

private theorem int32_ofUInt32_toUInt32_qm (x : Int32) : Int32.ofUInt32 x.toUInt32 = x := by
  cases x; rfl

private theorem int32_eq_of_toUInt32_eq {a b : Int32} (h : a.toUInt32 = b.toUInt32) : a = b := by
  cases a; cases b; congr 1

private theorem int32_mk_neg (a : Int32) : ({ toUInt32 := -a.toUInt32 } : Int32) = -a :=
  int32_eq_of_toUInt32_eq (Int32.toUInt32_neg a).symm

private theorem sext32To64_and63_of_u32_lt64 {imm : Int32} (h : imm.toUInt32 < 64) :
    (sext32To64 imm &&& 63) = UInt64.ofNat imm.toUInt32.toNat := by
  have hlt : imm.toUInt32.toNat < 64 := UInt32.lt_iff_toNat_lt.mp h
  have heq : imm = Int32.ofNat imm.toUInt32.toNat := by
    apply int32_eq_of_toUInt32_eq
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change imm.toUInt32.toNat = imm.toUInt32.toNat % 2 ^ 32
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hres := sext32To64_ofNat_and_63 imm.toUInt32.toNat hlt
  rwa [← heq] at hres

private theorem sext32_u32_ff : sext32To64 (Int32.ofUInt32 0xFF) = 0xFF := by decide
private theorem sext32_u32_ffff : sext32To64 (Int32.ofUInt32 0xFFFF) = 0xFFFF := by decide
private theorem sext32_32 : sext32To64 32 = 32 := by decide
private theorem sext32_48 : sext32To64 48 = 48 := by decide
private theorem sext32_56 : sext32To64 56 = 56 := by decide
private theorem sext32_32_and63 : (sext32To64 32 &&& 63) = 32 := by decide
private theorem sext32_48_and63 : (sext32To64 48 &&& 63) = 48 := by decide
private theorem sext32_56_and63 : (sext32To64 56 &&& 63) = 56 := by decide

private theorem evalShiftAdd64_zero (a b : UInt64) : evalShiftAdd64 a b 0 = a + b := by
  unfold evalShiftAdd64
  apply UInt64.eq_of_toBitVec_eq
  simp

private theorem orig_step_alu64Reg_mov {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {dst src : Reg} {pc : Nat} (hpc : s.vm.pc = pc) (hcold : s.coldMidBlock = false) :
    stepOpView p sys (.alu64Reg .mov dst src) s false =
      .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst (s.vm.getReg src) (pc + 1)) := by
  simp [stepOpView, evalAlu64, IrOpView.slotSpan, hpc, hcold, PackedIrState.setReg, VmState.getReg]

private theorem orig_step_alu64Imm_pure {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {aop : AluOp} {dst : Reg} {imm : Int32} {v : UInt64} {pc : Nat}
    (hpc : s.vm.pc = pc) (hcold : s.coldMidBlock = false)
    (hev : evalAlu64 p.version aop true (s.vm.getReg dst) (sext32To64 imm) = some v) :
    stepOpView p sys (.alu64Imm aop dst imm) s false =
      .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v (pc + 1)) := by
  unfold stepOpView
  dsimp only [IrOpView.slotSpan, Bool.false_and]
  change (match evalAlu64 p.version aop true (s.vm.getReg dst) (sext32To64 imm) with
    | none => _ | some v' => _) = _
  rw [hev, hpc]
  simp [hcold]

private theorem orig_step_alu64Reg_add {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {dst src : Reg} {pc : Nat} (hpc : s.vm.pc = pc) (hcold : s.coldMidBlock = false) :
    stepOpView p sys (.alu64Reg .add dst src) s false =
      .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst (s.vm.getReg dst + s.vm.getReg src) (pc + 1)) := by
  simp [stepOpView, evalAlu64, IrOpView.slotSpan, hpc, hcold, PackedIrState.setReg, VmState.getReg]

private theorem orig_step_alu64Reg_add_pure {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {dst src : Reg} {v : UInt64} {pc : Nat}
    (hpc : s.vm.pc = pc) (hcold : s.coldMidBlock = false)
    (hev : s.vm.getReg dst + s.vm.getReg src = v) :
    stepOpView p sys (.alu64Reg .add dst src) s false =
      .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v (pc + 1)) := by
  rw [orig_step_alu64Reg_add hpc hcold, hev]

private theorem getReg_setReg_self_st {s : PackedIrState} {dst : Reg} {v : UInt64} {cu' : Int64} {pc' : Nat}
    (hwf : RegsWf s.vm) (hdst : dst.toNat < 10) :
    (({ s with vm := { s.vm with cu := cu' } }.setReg dst v pc').vm).getReg dst = v :=
  vmState_getReg_setReg_self { s.vm with cu := cu' } dst v (Nat.lt_of_lt_of_le hdst (Nat.le_trans (by decide) hwf))

private theorem getReg_setReg_ne_st {s : PackedIrState} {dst r : Reg} {v : UInt64} {cu' : Int64} {pc' : Nat}
    (hne : r ≠ dst) :
    (({ s with vm := { s.vm with cu := cu' } }.setReg dst v pc').vm).getReg r = s.vm.getReg r :=
  vmState_getReg_setReg_ne { s.vm with cu := cu' } dst r v hne

private theorem step_orig2_alu {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {pc : Nat} {dst : Reg} {v1 v2 : UInt64}
    (h1 : stepOpView p sys (p.getSlot pc) s false =
      .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)))
    (h2 : let s1 := { s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)
      stepOpView p sys (p.getSlot (pc + 1)) s1 false =
        .cont ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }.setReg dst v2 (pc + 2))) :
    ∃ v1',
      stepOpView p sys (p.getSlot pc) s false =
        .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1' (pc + 1)) ∧
      stepOpView p sys (p.getSlot (pc + 1))
        ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1' (pc + 1)) false =
        .cont ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 } }.setReg dst v2 (pc + 2)) := by
  refine ⟨v1, h1, ?_⟩
  rw [h2, setReg_step_collapse]
  change PackedStepOutcome.cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 - 1 } }.setReg dst v2 (pc + 2)) = _
  rw [cu_sub1_sub1]

private theorem step_orig3_alu {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {pc : Nat} {dst : Reg} {v1 v2 v3 : UInt64}
    (h1 : stepOpView p sys (p.getSlot pc) s false =
      .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)))
    (h2 : let s1 := { s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1 (pc + 1)
      stepOpView p sys (p.getSlot (pc + 1)) s1 false =
        .cont ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }.setReg dst v2 (pc + 2)))
    (h3 : let s2 := { s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 } }.setReg dst v2 (pc + 2)
      stepOpView p sys (p.getSlot (pc + 2)) s2 false =
        .cont ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 } }.setReg dst v3 (pc + 3))) :
    ∃ v1' v2',
      stepOpView p sys (p.getSlot pc) s false =
        .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1' (pc + 1)) ∧
      stepOpView p sys (p.getSlot (pc + 1))
        ({ s with vm := { s.vm with cu := s.vm.cu - 1 } }.setReg dst v1' (pc + 1)) false =
        .cont ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 } }.setReg dst v2' (pc + 2)) ∧
      stepOpView p sys (p.getSlot (pc + 2))
        ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 } }.setReg dst v2' (pc + 2)) false =
        .cont ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 3 } }.setReg dst v3 (pc + 3)) := by
  refine ⟨v1, v2, h1, ?_, ?_⟩
  · rw [h2, setReg_step_collapse]
    change PackedStepOutcome.cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 - 1 } }.setReg dst v2 (pc + 2)) = _
    rw [cu_sub1_sub1]
  · rw [h3, setReg_step_collapse]
    change PackedStepOutcome.cont ({ s with vm := { s.vm with cu := s.vm.cu - Int64.ofInt 2 - 1 } }.setReg dst v3 (pc + 3)) = _
    rw [cu_sub2_sub1]

private theorem alu64_unit_props (op : IrOpView)
    (h : (∃ a d i, op = .alu64Imm a d i) ∨ (∃ a d s, op = .alu64Reg a d s)) :
    op.slotStride = 1 ∧
    ((∀ t, op ≠ .callImm t) ∧ (∀ h, op ≠ .callSyscall h) ∧ (∀ r, op ≠ .callReg r)) ∧
    op.isBlockTerminator = false ∧ (op == .empty) = false := by
  rcases h with ⟨a, d, i, rfl⟩ | ⟨a, d, s, rfl⟩
  · exact ⟨rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩, rfl, rfl⟩
  · exact ⟨rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
/-- **Master Rule Certification (`matchQuickMacro_spec`):**
    Every match produced by `matchQuickMacro p barr pc` satisfies the full `QuickRuleSpec` bundle. -/
theorem matchQuickMacro_spec {p : PackedIrProg} {barr : BitSet} {pc : Nat} {op' : IrOpView} {sp : Nat}
    (hm : matchQuickMacro p barr pc = some (op', sp)) :
    QuickRuleSpec p barr pc op' sp := by
  unfold matchQuickMacro at hm
  cases h0 : p.getSlot pc with
  | alu64Reg aop0 dst src =>
    rw [h0] at hm
    cases aop0 with
    | mov =>
      dsimp only at hm
      by_cases hpre : (dst.toNat < 10 && pc + 2 ≤ p.numSlots && interiorFree p barr (pc + 1)) = true
      · rw [ite_eq_left hpre] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
        obtain ⟨⟨hdst, h2⟩, hif1⟩ := hpre
        have hif1' := interiorFree_iff.mp hif1
        cases h1 : p.getSlot (pc + 1) with
        | alu64Imm aop1 d1 imm1 =>
          rw [h1] at hm
          cases aop1 with
          | add =>
            dsimp only at hm
            by_cases hc : (d1 == dst && src.toNat < 11 && dst != src) = true
            · rw [ite_eq_left hc] at hm; injection hm with he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hc
              obtain ⟨⟨hd1, hsrc⟩, hne⟩ := hc; subst d1
              refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => vm.getReg src + sext32To64 imm1, hdst, ?_, ?_, fun h => by omega⟩⟩
              · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, hsrc, h2, macroSpan]
              · intro k hk; match k with
                | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                | _ + 2 => omega
              · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
              · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc]
              · intro _ sys s hwf hpc hcold
                refine step_orig2_alu (v1 := s.vm.getReg src) ?_ ?_
                · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                · rw [h1]
                  exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst])
            · rw [ite_eq_right hc] at hm; cases hm
          | lsh =>
            dsimp only at hm
            by_cases h3c : (d1 == dst && src.toNat < 10 && pc + 3 ≤ p.numSlots && interiorFree p barr (pc + 2)) = true
            · rw [ite_eq_left h3c] at hm
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3c
              obtain ⟨⟨⟨hd1, hsrc⟩, h3⟩, hif2⟩ := h3c; subst d1
              have hif2' := interiorFree_iff.mp hif2
              cases h2s : p.getSlot (pc + 2) with
              | alu64Imm aop2 d2 imm2 =>
                rw [h2s] at hm
                cases aop2 with
                | rsh =>
                  dsimp only at hm
                  by_cases hc : (d2 == dst && imm1.toUInt32 == imm2.toUInt32 && (imm1.toUInt32 == 32 || imm1.toUInt32 == 48 || imm1.toUInt32 == 56)) = true
                  · rw [ite_eq_left hc] at hm; injection hm with he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                    obtain ⟨⟨hd2, hu12⟩, hcases⟩ := hc; subst d2; rcases hcases with (hu32 | hu48) | hu56
                    · have hi1 : imm1 = 32 := int32_eq_of_toUInt32_eq hu32
                      have hi2 : imm2 = 32 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu32)
                      refine ⟨.inr rfl, h3, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                        ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => zext32 (vm.getReg src), hdst, ?_, fun h => by omega, ?_⟩⟩
                      · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show src.toNat < 11 by omega, h3, macroSpan, hu32]
                      · intro k hk; match k with
                        | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                        | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                        | 2 => exact alu64_unit_props _ (.inl ⟨_, _, _, h2s⟩)
                        | _ + 3 => omega
                      · intro k hk1 hk2; have : k = 1 ∨ k = 2 := (by omega); rcases this with rfl | rfl <;> assumption
                      · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu32]
                      · intro _ sys s hwf hpc hcold
                        refine step_orig3_alu (v1 := s.vm.getReg src) (v2 := s.vm.getReg src <<< (sext32To64 32 &&& 63)) ?_ ?_ ?_
                        · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                        · rw [h1, hi1]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst])
                        · rw [h2s, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, zextShift64_32])
                    · have hi1 : imm1 = 48 := int32_eq_of_toUInt32_eq hu48
                      have hi2 : imm2 = 48 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu48)
                      refine ⟨.inr rfl, h3, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                        ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => vm.getReg src &&& 0xFFFF, hdst, ?_, fun h => by omega, ?_⟩⟩
                      · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show src.toNat < 11 by omega, h3, macroSpan, hu48]
                      · intro k hk; match k with
                        | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                        | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                        | 2 => exact alu64_unit_props _ (.inl ⟨_, _, _, h2s⟩)
                        | _ + 3 => omega
                      · intro k hk1 hk2; have : k = 1 ∨ k = 2 := (by omega); rcases this with rfl | rfl <;> assumption
                      · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu48]
                      · intro _ sys s hwf hpc hcold
                        refine step_orig3_alu (v1 := s.vm.getReg src) (v2 := s.vm.getReg src <<< (sext32To64 48 &&& 63)) ?_ ?_ ?_
                        · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                        · rw [h1, hi1]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst])
                        · rw [h2s, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, zextShift64_16])
                    · have hi1 : imm1 = 56 := int32_eq_of_toUInt32_eq hu56
                      have hi2 : imm2 = 56 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu56)
                      refine ⟨.inr rfl, h3, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                        ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => vm.getReg src &&& 0xFF, hdst, ?_, fun h => by omega, ?_⟩⟩
                      · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show src.toNat < 11 by omega, h3, macroSpan, hu56]
                      · intro k hk; match k with
                        | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                        | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                        | 2 => exact alu64_unit_props _ (.inl ⟨_, _, _, h2s⟩)
                        | _ + 3 => omega
                      · intro k hk1 hk2; have : k = 1 ∨ k = 2 := (by omega); rcases this with rfl | rfl <;> assumption
                      · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu56]
                      · intro _ sys s hwf hpc hcold
                        refine step_orig3_alu (v1 := s.vm.getReg src) (v2 := s.vm.getReg src <<< (sext32To64 56 &&& 63)) ?_ ?_ ?_
                        · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                        · rw [h1, hi1]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst])
                        · rw [h2s, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, zextShift64_8])
                  · rw [ite_eq_right hc] at hm; cases hm
                | arsh =>
                  dsimp only at hm
                  by_cases hc : (d2 == dst && imm1.toUInt32 == imm2.toUInt32 && (imm1.toUInt32 == 32 || imm1.toUInt32 == 48 || imm1.toUInt32 == 56)) = true
                  · rw [ite_eq_left hc] at hm; injection hm with he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                    obtain ⟨⟨hd2, hu12⟩, hcases⟩ := hc; subst d2; rcases hcases with (hu32 | hu48) | hu56
                    · have hi1 : imm1 = 32 := int32_eq_of_toUInt32_eq hu32
                      have hi2 : imm2 = 32 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu32)
                      refine ⟨.inr rfl, h3, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                        ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => arsh64 (vm.getReg src <<< UInt64.ofNat 32) (UInt64.ofNat 32), hdst, ?_, fun h => by omega, ?_⟩⟩
                      · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show src.toNat < 11 by omega, h3, macroSpan, hu32]
                      · intro k hk; match k with
                        | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                        | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                        | 2 => exact alu64_unit_props _ (.inl ⟨_, _, _, h2s⟩)
                        | _ + 3 => omega
                      · intro k hk1 hk2; have : k = 1 ∨ k = 2 := (by omega); rcases this with rfl | rfl <;> assumption
                      · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu32]
                      · intro _ sys s hwf hpc hcold
                        refine step_orig3_alu (v1 := s.vm.getReg src) (v2 := s.vm.getReg src <<< (sext32To64 32 &&& 63)) ?_ ?_ ?_
                        · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                        · rw [h1, hi1]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst])
                        · rw [h2s, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, sext32_32, sext32_32_and63])
                    · have hi1 : imm1 = 48 := int32_eq_of_toUInt32_eq hu48
                      have hi2 : imm2 = 48 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu48)
                      refine ⟨.inr rfl, h3, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                        ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => arsh64 (vm.getReg src <<< UInt64.ofNat 48) (UInt64.ofNat 48), hdst, ?_, fun h => by omega, ?_⟩⟩
                      · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show src.toNat < 11 by omega, h3, macroSpan, hu48]
                      · intro k hk; match k with
                        | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                        | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                        | 2 => exact alu64_unit_props _ (.inl ⟨_, _, _, h2s⟩)
                        | _ + 3 => omega
                      · intro k hk1 hk2; have : k = 1 ∨ k = 2 := (by omega); rcases this with rfl | rfl <;> assumption
                      · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu48]
                      · intro _ sys s hwf hpc hcold
                        refine step_orig3_alu (v1 := s.vm.getReg src) (v2 := s.vm.getReg src <<< (sext32To64 48 &&& 63)) ?_ ?_ ?_
                        · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                        · rw [h1, hi1]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst])
                        · rw [h2s, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, sext32_48, sext32_48_and63])
                    · have hi1 : imm1 = 56 := int32_eq_of_toUInt32_eq hu56
                      have hi2 : imm2 = 56 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu56)
                      refine ⟨.inr rfl, h3, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                        ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => arsh64 (vm.getReg src <<< UInt64.ofNat 56) (UInt64.ofNat 56), hdst, ?_, fun h => by omega, ?_⟩⟩
                      · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show src.toNat < 11 by omega, h3, macroSpan, hu56]
                      · intro k hk; match k with
                        | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                        | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                        | 2 => exact alu64_unit_props _ (.inl ⟨_, _, _, h2s⟩)
                        | _ + 3 => omega
                      · intro k hk1 hk2; have : k = 1 ∨ k = 2 := (by omega); rcases this with rfl | rfl <;> assumption
                      · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu56]
                      · intro _ sys s hwf hpc hcold
                        refine step_orig3_alu (v1 := s.vm.getReg src) (v2 := s.vm.getReg src <<< (sext32To64 56 &&& 63)) ?_ ?_ ?_
                        · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                        · rw [h1, hi1]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst])
                        · rw [h2s, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, sext32_56, sext32_56_and63])
                  · rw [ite_eq_right hc] at hm; cases hm
                | _ => cases hm
              | _ => rw [h2s] at hm; cases hm
            · rw [ite_eq_right h3c] at hm; cases hm
          | rsh =>
            dsimp only at hm
            by_cases h3c : (d1 == dst && src.toNat < 10 && pc + 3 ≤ p.numSlots && interiorFree p barr (pc + 2) && (1 ≤ imm1.toUInt32 && imm1.toUInt32 < 64)) = true
            · rw [ite_eq_left h3c] at hm
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3c
              obtain ⟨⟨⟨⟨hd1, hsrc⟩, h3⟩, hif2⟩, hlsbLo, hlsbHi⟩ := h3c; subst d1
              have hif2' := interiorFree_iff.mp hif2
              cases h2s : p.getSlot (pc + 2) with
              | alu64Imm aop2 d2 maskImm =>
                rw [h2s] at hm
                cases aop2 with
                | and =>
                  dsimp only at hm
                  by_cases hc : (d2 == dst && maskWidthU32 maskImm.toUInt32 != 0 && imm1.toUInt32 + maskWidthU32 maskImm.toUInt32 ≤ 64) = true
                  · rw [ite_eq_left hc] at hm; injection hm with he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
                    obtain ⟨⟨hd2, hwNe⟩, hsum⟩ := hc; subst d2
                    obtain ⟨hw1, hw30, hmask⟩ := maskWidthU32_spec hwNe
                    have hlsbNat : imm1.toUInt32.toNat < 64 := UInt32.lt_iff_toNat_lt.mp hlsbHi
                    have hsumNat : imm1.toUInt32.toNat + (maskWidthU32 maskImm.toUInt32).toNat ≤ 64 := by
                      have hadd : (imm1.toUInt32 + maskWidthU32 maskImm.toUInt32).toNat = imm1.toUInt32.toNat + (maskWidthU32 maskImm.toUInt32).toNat := by
                        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
                      have hle : (imm1.toUInt32 + maskWidthU32 maskImm.toUInt32).toNat ≤ 64 := UInt32.le_iff_toNat_le.mp hsum
                      omega
                    refine ⟨.inr rfl, h3, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                      ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => evalUbfx64 (vm.getReg src) imm1.toUInt32.toNat (maskWidthU32 maskImm.toUInt32).toNat, hdst, ?_, fun h => by omega, ?_⟩⟩
                    · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show src.toNat < 11 by omega, h3, macroSpan, hw1, show (maskWidthU32 maskImm.toUInt32).toNat < 64 by omega, hsumNat]
                    · intro k hk; match k with
                      | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inr ⟨_, _, _, h0⟩)
                      | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                      | 2 => exact alu64_unit_props _ (.inl ⟨_, _, _, h2s⟩)
                      | _ + 3 => omega
                    · intro k hk1 hk2; have : k = 1 ∨ k = 2 := (by omega); rcases this with rfl | rfl <;> assumption
                    · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc]
                    · intro _ sys s hwf hpc hcold
                      refine step_orig3_alu (v1 := s.vm.getReg src)
                        (v2 := s.vm.getReg src >>> UInt64.ofNat imm1.toUInt32.toNat) ?_ ?_ ?_
                      · rw [h0]; exact orig_step_alu64Reg_mov hpc hcold
                      · rw [h1]
                        exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, sext32To64_and63_of_u32_lt64 hlsbHi])
                      · rw [h2s]
                        exact orig_step_alu64Imm_pure rfl hcold (by
                          have hms : sext32To64 maskImm = (1 <<< UInt64.ofNat (maskWidthU32 maskImm.toUInt32).toNat) - 1 := by
                            simpa [int32_ofUInt32_toUInt32_qm] using hmask
                          simp [evalAlu64, getReg_setReg_self_st hwf hdst, evalUbfx64, hms])
                  · rw [ite_eq_right hc] at hm; cases hm
                | _ => cases hm
              | _ => rw [h2s] at hm; cases hm
            · rw [ite_eq_right h3c] at hm; cases hm
          | _ => cases hm
        | _ => rw [h1] at hm; cases hm
      · rw [ite_eq_right hpre] at hm; cases hm
    | _ => cases hm
  | alu64Imm aop0 dst imm1 =>
    rw [h0] at hm
    cases aop0 with
    | lsh =>
      dsimp only at hm
      by_cases hpre : (dst.toNat < 10 && pc + 2 ≤ p.numSlots && interiorFree p barr (pc + 1)) = true
      · rw [ite_eq_left hpre] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
        obtain ⟨⟨hdst, h2⟩, hif1⟩ := hpre
        have hif1' := interiorFree_iff.mp hif1
        cases h1 : p.getSlot (pc + 1) with
        | alu64Imm aop1 d2 imm2 =>
          rw [h1] at hm
          cases aop1 with
          | rsh =>
            dsimp only at hm
            by_cases hc : (d2 == dst && imm1.toUInt32 == imm2.toUInt32 && (imm1.toUInt32 == 32 || imm1.toUInt32 == 48 || imm1.toUInt32 == 56)) = true
            · rw [ite_eq_left hc] at hm; injection hm with he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨hd2, hu12⟩, hcases⟩ := hc; subst d2; rcases hcases with (hu32 | hu48) | hu56
              · have hi1 : imm1 = 32 := int32_eq_of_toUInt32_eq hu32
                have hi2 : imm2 = 32 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu32)
                refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                  ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => zext32 (vm.getReg dst), hdst, ?_, ?_, fun h => by omega⟩⟩
                · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show dst.toNat < 11 by omega, h2, macroSpan, hu32]
                · intro k hk; match k with
                  | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inl ⟨_, _, _, h0⟩)
                  | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                  | _ + 2 => omega
                · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
                · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu32]
                · intro _ sys s hwf hpc hcold
                  refine step_orig2_alu (v1 := s.vm.getReg dst <<< (sext32To64 32 &&& 63)) ?_ ?_
                  · rw [h0, hi1]; exact orig_step_alu64Imm_pure hpc hcold rfl
                  · rw [h1, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, zextShift64_32])
              · have hi1 : imm1 = 48 := int32_eq_of_toUInt32_eq hu48
                have hi2 : imm2 = 48 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu48)
                refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                  ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => vm.getReg dst &&& 0xFFFF, hdst, ?_, ?_, fun h => by omega⟩⟩
                · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show dst.toNat < 11 by omega, h2, macroSpan, hu48]
                · intro k hk; match k with
                  | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inl ⟨_, _, _, h0⟩)
                  | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                  | _ + 2 => omega
                · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
                · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu48]
                · intro _ sys s hwf hpc hcold
                  refine step_orig2_alu (v1 := s.vm.getReg dst <<< (sext32To64 48 &&& 63)) ?_ ?_
                  · rw [h0, hi1]; exact orig_step_alu64Imm_pure hpc hcold rfl
                  · rw [h1, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, zextShift64_16])
              · have hi1 : imm1 = 56 := int32_eq_of_toUInt32_eq hu56
                have hi2 : imm2 = 56 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu56)
                refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                  ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => vm.getReg dst &&& 0xFF, hdst, ?_, ?_, fun h => by omega⟩⟩
                · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show dst.toNat < 11 by omega, h2, macroSpan, hu56]
                · intro k hk; match k with
                  | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inl ⟨_, _, _, h0⟩)
                  | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                  | _ + 2 => omega
                · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
                · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu56]
                · intro _ sys s hwf hpc hcold
                  refine step_orig2_alu (v1 := s.vm.getReg dst <<< (sext32To64 56 &&& 63)) ?_ ?_
                  · rw [h0, hi1]; exact orig_step_alu64Imm_pure hpc hcold rfl
                  · rw [h1, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, zextShift64_8])
            · rw [ite_eq_right hc] at hm; cases hm
          | arsh =>
            dsimp only at hm
            by_cases hc : (d2 == dst && imm1.toUInt32 == imm2.toUInt32 && (imm1.toUInt32 == 32 || imm1.toUInt32 == 48 || imm1.toUInt32 == 56)) = true
            · rw [ite_eq_left hc] at hm; injection hm with he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨hd2, hu12⟩, hcases⟩ := hc; subst d2; rcases hcases with (hu32 | hu48) | hu56
              · have hi1 : imm1 = 32 := int32_eq_of_toUInt32_eq hu32
                have hi2 : imm2 = 32 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu32)
                refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                  ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => arsh64 (vm.getReg dst <<< UInt64.ofNat 32) (UInt64.ofNat 32), hdst, ?_, ?_, fun h => by omega⟩⟩
                · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show dst.toNat < 11 by omega, h2, macroSpan, hu32]
                · intro k hk; match k with
                  | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inl ⟨_, _, _, h0⟩)
                  | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                  | _ + 2 => omega
                · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
                · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu32]
                · intro _ sys s hwf hpc hcold
                  refine step_orig2_alu (v1 := s.vm.getReg dst <<< (sext32To64 32 &&& 63)) ?_ ?_
                  · rw [h0, hi1]; exact orig_step_alu64Imm_pure hpc hcold rfl
                  · rw [h1, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, sext32_32, sext32_32_and63])
              · have hi1 : imm1 = 48 := int32_eq_of_toUInt32_eq hu48
                have hi2 : imm2 = 48 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu48)
                refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                  ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => arsh64 (vm.getReg dst <<< UInt64.ofNat 48) (UInt64.ofNat 48), hdst, ?_, ?_, fun h => by omega⟩⟩
                · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show dst.toNat < 11 by omega, h2, macroSpan, hu48]
                · intro k hk; match k with
                  | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inl ⟨_, _, _, h0⟩)
                  | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                  | _ + 2 => omega
                · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
                · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu48]
                · intro _ sys s hwf hpc hcold
                  refine step_orig2_alu (v1 := s.vm.getReg dst <<< (sext32To64 48 &&& 63)) ?_ ?_
                  · rw [h0, hi1]; exact orig_step_alu64Imm_pure hpc hcold rfl
                  · rw [h1, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, sext32_48, sext32_48_and63])
              · have hi1 : imm1 = 56 := int32_eq_of_toUInt32_eq hu56
                have hi2 : imm2 = 56 := int32_eq_of_toUInt32_eq (hu12.symm.trans hu56)
                refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                  ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => arsh64 (vm.getReg dst <<< UInt64.ofNat 56) (UInt64.ofNat 56), hdst, ?_, ?_, fun h => by omega⟩⟩
                · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show dst.toNat < 11 by omega, h2, macroSpan, hu56]
                · intro k hk; match k with
                  | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inl ⟨_, _, _, h0⟩)
                  | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                  | _ + 2 => omega
                · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
                · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc, hu56]
                · intro _ sys s hwf hpc hcold
                  refine step_orig2_alu (v1 := s.vm.getReg dst <<< (sext32To64 56 &&& 63)) ?_ ?_
                  · rw [h0, hi1]; exact orig_step_alu64Imm_pure hpc hcold rfl
                  · rw [h1, hi2]; exact orig_step_alu64Imm_pure rfl hcold (by simp [evalAlu64, getReg_setReg_self_st hwf hdst, sext32_56, sext32_56_and63])
            · rw [ite_eq_right hc] at hm; cases hm
          | _ => cases hm
        | _ => rw [h1] at hm; cases hm
      · rw [ite_eq_right hpre] at hm; cases hm
    | rsh =>
      dsimp only at hm
      by_cases hpre : (dst.toNat < 10 && pc + 2 ≤ p.numSlots && interiorFree p barr (pc + 1) && (1 ≤ imm1.toUInt32 && imm1.toUInt32 < 64)) = true
      · rw [ite_eq_left hpre] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
        obtain ⟨⟨⟨hdst, h2⟩, hif1⟩, hlsbLo, hlsbHi⟩ := hpre
        have hif1' := interiorFree_iff.mp hif1
        cases h1 : p.getSlot (pc + 1) with
        | alu64Imm aop1 d2 maskImm =>
          rw [h1] at hm
          cases aop1 with
          | and =>
            dsimp only at hm
            by_cases hc : (d2 == dst && maskWidthU32 maskImm.toUInt32 != 0 && imm1.toUInt32 + maskWidthU32 maskImm.toUInt32 ≤ 64) = true
            · rw [ite_eq_left hc] at hm; injection hm with he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
              obtain ⟨⟨hd2, hwNe⟩, hsum⟩ := hc; subst d2
              obtain ⟨hw1, hw30, hmask⟩ := maskWidthU32_spec hwNe
              have hlsbNat : imm1.toUInt32.toNat < 64 := UInt32.lt_iff_toNat_lt.mp hlsbHi
              have hsumNat : imm1.toUInt32.toNat + (maskWidthU32 maskImm.toUInt32).toNat ≤ 64 := by
                have hadd : (imm1.toUInt32 + maskWidthU32 maskImm.toUInt32).toNat = imm1.toUInt32.toNat + (maskWidthU32 maskImm.toUInt32).toNat := by
                  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hle : (imm1.toUInt32 + maskWidthU32 maskImm.toUInt32).toNat ≤ 64 := UInt32.le_iff_toNat_le.mp hsum
                omega
              refine ⟨.inl rfl, h2, ⟨by decide, by decide⟩, rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩,
                ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ⟨dst, fun vm => evalUbfx64 (vm.getReg dst) imm1.toUInt32.toNat (maskWidthU32 maskImm.toUInt32).toNat, hdst, ?_, ?_, fun h => by omega⟩⟩
              · simp [IrOpView.operandOk, macroOperandOk, macroArgsOk, wregOk, rregOk, hdst, show dst.toNat < 11 by omega, h2, macroSpan, hw1, show (maskWidthU32 maskImm.toUInt32).toNat < 64 by omega, hsumNat]
              · intro k hk; match k with
                | 0 => rw [Nat.add_zero]; exact alu64_unit_props _ (.inl ⟨_, _, _, h0⟩)
                | 1 => exact alu64_unit_props _ (.inl ⟨_, _, _, h1⟩)
                | _ + 2 => omega
              · intro k hk1 hk2; obtain rfl : k = 1 := (by omega); exact hif1'
              · intro p2 sys s hpc; simp [stepOpView, stepMacroOp, decodeMacroCu, IrOpView.slotSpan, hpc]
              · intro _ sys s hwf hpc hcold
                refine step_orig2_alu (v1 := s.vm.getReg dst >>> UInt64.ofNat imm1.toUInt32.toNat) ?_ ?_
                · rw [h0]
                  exact orig_step_alu64Imm_pure hpc hcold (by simp [evalAlu64, sext32To64_and63_of_u32_lt64 hlsbHi])
                · rw [h1]
                  exact orig_step_alu64Imm_pure rfl hcold (by
                    have hms : sext32To64 maskImm = (1 <<< UInt64.ofNat (maskWidthU32 maskImm.toUInt32).toNat) - 1 := by
                      simpa [int32_ofUInt32_toUInt32_qm] using hmask
                    simp [evalAlu64, getReg_setReg_self_st hwf hdst, evalUbfx64, hms])
            · rw [ite_eq_right hc] at hm; cases hm
          | _ => cases hm
        | _ => rw [h1] at hm; cases hm
      · rw [ite_eq_right hpre] at hm; cases hm
    | _ => cases hm
  | _ => rw [h0] at hm; cases hm

/-! ## 4. Zero-Allocation `RC = 1` Inline-`uget` Raw-Slab `@[csimp]` Fast Loop -/

section FastImpl

private theorem u32_toUSize_toNat (x : UInt32) : x.toUSize.toNat = x.toNat := by
  have hsz : 2 ^ 32 ≤ USize.size := USize.le_size
  have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  simp [UInt32.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x.toNat < USize.size)]

private theorem u32_shl4_toNat {pc : UInt32} (h : pc.toNat < 2 ^ 27) :
    (pc <<< 4).toNat = 16 * pc.toNat := by
  rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem u32_add_toNat {a k : UInt32} (h : a.toNat + k.toNat < 2 ^ 32) :
    (a + k).toNat = a.toNat + k.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem uget_slot_bound {slots : ByteArray} {n pc pos k : UInt32}
    (hlt : pc < n) (hn : n.toNat < 2 ^ 27) (hpos : pos = pc <<< 4)
    (hsz : slots.size = 16 * n.toNat) (hk : k.toNat < 16) :
    (pos + k).toUSize.toNat < slots.size := by
  have hpc : pc.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
  have hp : pos.toNat = 16 * pc.toNat := by rw [hpos]; exact u32_shl4_toNat (by omega)
  rw [u32_toUSize_toNat, u32_add_toNat (by omega)]; omega

private theorem uget_slot1_bound {slots : ByteArray} {n pc pos k : UInt32}
    (hlt : pc < n) (h2 : pc + 2 ≤ n) (hn : n.toNat < 2 ^ 27) (hpos : pos = pc <<< 4)
    (hsz : slots.size = 16 * n.toNat) (hk : k.toNat < 16) :
    (pos + 16 + k).toUSize.toNat < slots.size := by
  have hpc : pc.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
  have hpc2 : pc.toNat + 2 ≤ n.toNat := by
    have hle := UInt32.le_iff_toNat_le.mp h2
    rwa [u32_add_toNat (by show pc.toNat + 2 < 2 ^ 32; omega)] at hle
  have hp : pos.toNat = 16 * pc.toNat := by rw [hpos]; exact u32_shl4_toNat (by omega)
  have hp1 : (pos + 16).toNat = 16 * pc.toNat + 16 := by
    rw [u32_add_toNat (by show pos.toNat + 16 < 2 ^ 32; omega)]; exact congrArg (· + 16) hp
  rw [u32_toUSize_toNat, u32_add_toNat (by omega)]; omega

private theorem uget_slot2_bound {slots : ByteArray} {n pc pos k : UInt32}
    (hlt : pc < n) (h3 : pc + 3 ≤ n) (hn : n.toNat < 2 ^ 27) (hpos : pos = pc <<< 4)
    (hsz : slots.size = 16 * n.toNat) (hk : k.toNat < 16) :
    (pos + 32 + k).toUSize.toNat < slots.size := by
  have hpc : pc.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
  have hpc3 : pc.toNat + 3 ≤ n.toNat := by
    have hle := UInt32.le_iff_toNat_le.mp h3
    rwa [u32_add_toNat (by show pc.toNat + 3 < 2 ^ 32; omega)] at hle
  have hp : pos.toNat = 16 * pc.toNat := by rw [hpos]; exact u32_shl4_toNat (by omega)
  have hp2 : (pos + 32).toNat = 16 * pc.toNat + 32 := by
    rw [u32_add_toNat (by show pos.toNat + 32 < 2 ^ 32; omega)]; exact congrArg (· + 32) hp
  rw [u32_toUSize_toNat, u32_add_toNat (by omega)]; omega

/-- Out-of-line `RC = 1` 16-byte raw slot writer: keeps `quickMacroLoopFast` tiny for L1 I-cache. -/
@[noinline] private def writeSlotRawSlots (slots : ByteArray) (pos : Nat) (lo hi : UInt64) : ByteArray :=
  if pos + 16 ≤ slots.size then
    baWriteU64LE (baWriteU64LE slots pos lo) (pos + 8) hi
  else slots

private theorem writeSlotRawSlots_size (slots : ByteArray) (pos : Nat) (lo hi : UInt64) :
    (writeSlotRawSlots slots pos lo hi).size = slots.size := by
  unfold writeSlotRawSlots
  split <;> simp [baWriteU64LE_size]

private theorem mk_writeSlotRawSlots_eq_setSlot (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    { p with slots := writeSlotRawSlots p.slots (16 * pc) op.encodeSlot.1 op.encodeSlot.2 } =
      p.setSlot pc op := by
  rw [PackedIrProg.setSlot_eq_fast]
  cases p
  unfold writeSlotRawSlots PackedIrProg.setSlotFast
  dsimp only
  split <;> rfl

/-- Out-of-line interior barrier probe (only called after opcode + register match). -/
@[noinline] private def interiorFreeU32 (leaders barr : BitSet) (q : UInt32) : Bool :=
  !leaders.test q.toNat && !barr.test q.toNat

/-- Encode a fixed-cost macro `(span = cuTaken = cuAlt ∈ {2, 3})` directly into `(lo, hi)` words. -/
@[inline] private def packFixedMacroLo (kind : MacroKind) (sp r0 r1 r2 : UInt8) : UInt64 :=
  let r01 : UInt16 := r0.toUInt16 ||| (r1.toUInt16 <<< 8)
  let r23 : UInt16 := r2.toUInt16
  let cuPack : UInt8 := (sp &&& (0x0F : UInt8)) ||| ((sp &&& (0x0F : UInt8)) <<< 4)
  IrOpView.packLo 29 kind.toU8 sp cuPack r01 r23

private theorem packFixedMacro_eq_encode (kind : MacroKind) (sp r0 r1 r2 : UInt8) (a0 a1 : UInt32) :
    (packFixedMacroLo kind sp r0 r1 r2, IrOpView.packHi a0 a1) =
      (IrOpView.macroOp kind sp sp sp r0 r1 r2 0 a0 a1).encodeSlot := by
  unfold packFixedMacroLo IrOpView.encodeSlot
  simp only [show ((0 : UInt8).toUInt16 <<< 8) = 0 from rfl, UInt16.or_zero]

/-- Inline-`uget` raw-slab CPS matcher for the 7 cold-replay-certified quick macro rules.
    Zero FFI calls and zero `Nat` conversions until opcodes and destination registers match;
    zero `Option`/`Prod`/`IrOpView` allocations on both misses and hits. -/
@[macro_inline] private def matchQuickRawSlotsCPS {α : Type}
    (slots : ByteArray) (leaders barr : BitSet) (n pc pos : UInt32)
    (hn : n.toNat < 2 ^ 27) (hlt : pc < n) (hpos : pos = pc <<< 4)
    (hsz : slots.size = 16 * n.toNat) (b0 b1 : UInt8)
    (onHit : UInt64 → UInt64 → (sp : UInt32) → (1 ≤ sp.toNat ∧ sp.toNat ≤ 3) → α)
    (onMiss : Unit → α) : α :=
  if b0 == 2 then
    if b1 == 11 then
      let dst := slots.uget (pos + 2).toUSize (uget_slot_bound hlt hn hpos hsz (by decide))
      if h2 : dst < 10 && pc + 2 ≤ n then
        have hpc2 : pc + 2 ≤ n := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2
        let pos1 := pos + 16
        let b0_1 := slots.uget (pos + 16 + 0).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
        if b0_1 == 1 then
          let d1 := slots.uget (pos + 16 + 2).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
          if d1 == dst then
            let b1_1 := slots.uget (pos + 16 + 1).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
            let src := slots.uget (pos + 3).toUSize (uget_slot_bound hlt hn hpos hsz (by decide))
            if b1_1 == 0 then
              if src < 11 && dst != src && interiorFreeU32 leaders barr (pc + 1) then
                let u1 := baReadU32LE slots (pos1 + 8).toNat
                onHit (packFixedMacroLo .leaImm64 2 dst src 0) (IrOpView.packHi u1 0) 2 ⟨by decide, by decide⟩
              else onMiss ()
            else if b1_1 == 6 then
              if h3 : src < 10 && pc + 3 ≤ n then
                have hpc3 : pc + 3 ≤ n := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; exact h3.2
                let b0_2 := slots.uget (pos + 32 + 0).toUSize (uget_slot2_bound hlt hpc3 hn hpos hsz (by decide))
                let d2 := slots.uget (pos + 32 + 2).toUSize (uget_slot2_bound hlt hpc3 hn hpos hsz (by decide))
                if b0_2 == 1 && d2 == dst then
                  let b1_2 := slots.uget (pos + 32 + 1).toUSize (uget_slot2_bound hlt hpc3 hn hpos hsz (by decide))
                  if b1_2 == 7 then
                    let u1 := baReadU32LE slots (pos1 + 8).toNat
                    let u2 := baReadU32LE slots (pos + 40).toNat
                    if u1 == u2 && (u1 == 32 || u1 == 48 || u1 == 56) &&
                       interiorFreeU32 leaders barr (pc + 1) && interiorFreeU32 leaders barr (pc + 2) then
                      let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
                      onHit (packFixedMacroLo .zextShift64 3 dst src 0) (IrOpView.packHi w 0) 3 ⟨by decide, by decide⟩
                    else onMiss ()
                  else if b1_2 == 12 then
                    let u1 := baReadU32LE slots (pos1 + 8).toNat
                    let u2 := baReadU32LE slots (pos + 40).toNat
                    if u1 == u2 && (u1 == 32 || u1 == 48 || u1 == 56) &&
                       interiorFreeU32 leaders barr (pc + 1) && interiorFreeU32 leaders barr (pc + 2) then
                      let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
                      onHit (packFixedMacroLo .sextShift64 3 dst src 0) (IrOpView.packHi w 0) 3 ⟨by decide, by decide⟩
                    else onMiss ()
                  else onMiss ()
                else onMiss ()
              else onMiss ()
            else if b1_1 == 7 then
              if h3 : src < 10 && pc + 3 ≤ n then
                have hpc3 : pc + 3 ≤ n := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; exact h3.2
                let b0_2 := slots.uget (pos + 32 + 0).toUSize (uget_slot2_bound hlt hpc3 hn hpos hsz (by decide))
                let b1_2 := slots.uget (pos + 32 + 1).toUSize (uget_slot2_bound hlt hpc3 hn hpos hsz (by decide))
                let d2 := slots.uget (pos + 32 + 2).toUSize (uget_slot2_bound hlt hpc3 hn hpos hsz (by decide))
                if b0_2 == 1 && b1_2 == 5 && d2 == dst then
                  let lsb := baReadU32LE slots (pos1 + 8).toNat
                  if 1 ≤ lsb && lsb < 64 then
                    let w := maskWidthU32 (baReadU32LE slots (pos + 40).toNat)
                    if w != 0 && lsb + w ≤ 64 &&
                       interiorFreeU32 leaders barr (pc + 1) && interiorFreeU32 leaders barr (pc + 2) then
                      onHit (packFixedMacroLo .ubfx64 3 dst src 0) (IrOpView.packHi lsb w) 3 ⟨by decide, by decide⟩
                    else onMiss ()
                  else onMiss ()
                else onMiss ()
              else onMiss ()
            else onMiss ()
          else onMiss ()
        else onMiss ()
      else onMiss ()
    else onMiss ()
  else if b0 == 1 then
    if b1 == 6 then
      let dst := slots.uget (pos + 2).toUSize (uget_slot_bound hlt hn hpos hsz (by decide))
      if h2 : dst < 10 && pc + 2 ≤ n then
        have hpc2 : pc + 2 ≤ n := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2
        let b0_1 := slots.uget (pos + 16 + 0).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
        let d1 := slots.uget (pos + 16 + 2).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
        if b0_1 == 1 && d1 == dst then
          let b1_1 := slots.uget (pos + 16 + 1).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
          if b1_1 == 7 then
            let u1 := baReadU32LE slots (pos + 8).toNat
            let u2 := baReadU32LE slots (pos + 24).toNat
            if u1 == u2 && (u1 == 32 || u1 == 48 || u1 == 56) && interiorFreeU32 leaders barr (pc + 1) then
              let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
              onHit (packFixedMacroLo .zextShift64 2 dst dst 0) (IrOpView.packHi w 0) 2 ⟨by decide, by decide⟩
            else onMiss ()
          else if b1_1 == 12 then
            let u1 := baReadU32LE slots (pos + 8).toNat
            let u2 := baReadU32LE slots (pos + 24).toNat
            if u1 == u2 && (u1 == 32 || u1 == 48 || u1 == 56) && interiorFreeU32 leaders barr (pc + 1) then
              let w : UInt32 := if u1 == 56 then 8 else if u1 == 48 then 16 else 32
              onHit (packFixedMacroLo .sextShift64 2 dst dst 0) (IrOpView.packHi w 0) 2 ⟨by decide, by decide⟩
            else onMiss ()
          else onMiss ()
        else onMiss ()
      else onMiss ()
    else if b1 == 7 then
      let dst := slots.uget (pos + 2).toUSize (uget_slot_bound hlt hn hpos hsz (by decide))
      if h2 : dst < 10 && pc + 2 ≤ n then
        have hpc2 : pc + 2 ≤ n := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2
        let b0_1 := slots.uget (pos + 16 + 0).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
        let b1_1 := slots.uget (pos + 16 + 1).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
        let d1 := slots.uget (pos + 16 + 2).toUSize (uget_slot1_bound hlt hpc2 hn hpos hsz (by decide))
        if b0_1 == 1 && b1_1 == 5 && d1 == dst then
          let lsb := baReadU32LE slots (pos + 8).toNat
          if 1 ≤ lsb && lsb < 64 then
            let w := maskWidthU32 (baReadU32LE slots (pos + 24).toNat)
            if w != 0 && lsb + w ≤ 64 && interiorFreeU32 leaders barr (pc + 1) then
              onHit (packFixedMacroLo .ubfx64 2 dst dst 0) (IrOpView.packHi lsb w) 2 ⟨by decide, by decide⟩
            else onMiss ()
          else onMiss ()
        else onMiss ()
      else onMiss ()
    else onMiss ()
  else onMiss ()

/-- Unboxed `UInt32`-cursor in-place `RC = 1` quick macro fusion loop over raw `slots : ByteArray`.
    Zero `PackedIrProg` field loads, zero FFI calls on non-candidates, and zero heap allocations. -/
private def quickMacroLoopFast (leaders barr : BitSet) (n : UInt32) (hn : n.toNat < 2 ^ 27)
    (pc : UInt32) (slots : ByteArray) (hsz : slots.size = 16 * n.toNat) : ByteArray :=
  if hlt : pc < n then
    let pos : UInt32 := pc <<< 4
    let b0 := slots.uget (pos + 0).toUSize (uget_slot_bound hlt hn rfl hsz (by decide))
    if b0 != 2 && b0 != 1 then
      quickMacroLoopFast leaders barr n hn (pc + 1) slots hsz
    else
      let b1 := slots.uget (pos + 1).toUSize (uget_slot_bound hlt hn rfl hsz (by decide))
      if (b0 == 2 && b1 != 11) || (b0 == 1 && b1 != 6 && b1 != 7) then
        quickMacroLoopFast leaders barr n hn (pc + 1) slots hsz
      else
        matchQuickRawSlotsCPS slots leaders barr n pc pos hn hlt rfl hsz b0 b1
          (fun mlo mhi sp hsp =>
            let slots' := writeSlotRawSlots slots pos.toNat mlo mhi
            quickMacroLoopFast leaders barr n hn (pc + sp) slots' (by rw [writeSlotRawSlots_size]; exact hsz))
          (fun _ => quickMacroLoopFast leaders barr n hn (pc + 1) slots hsz)
  else slots
termination_by n.toNat - pc.toNat
decreasing_by
  all_goals
    have hltN : pc.toNat < n.toNat := UInt32.lt_iff_toNat_lt.mp hlt
    first
      | (rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
      | (obtain ⟨hlo, hhi⟩ := hsp; rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)

/-- Fast runtime entry point for `runWithBarriers`: destructures `p` once for `RC = 1` linear
    ownership of `slots`, runs `quickMacroLoopFast`, and rebuilds `PackedIrProg` once at exit. -/
def runWithBarriersFast (p : PackedIrProg) (barr : BitSet) : PackedIrProg :=
  match p with
  | ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩ =>
    if hsz : slots.size = 16 * numSlots then
      if hn : numSlots < 2 ^ 27 then
        let n := numSlots.toUInt32
        have hnEq : n.toNat = numSlots := by
          simp [n, Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : numSlots < 2 ^ 32)]
        have hn32 : n.toNat < 2 ^ 27 := hnEq ▸ hn
        have hsz' : slots.size = 16 * n.toNat := hnEq.symm ▸ hsz
        let slots' := quickMacroLoopFast leaders barr n hn32 0 slots hsz'
        ⟨version, cfg, entryPc, numSlots, slots', leaders, rawText⟩
      else
        let orig : PackedIrProg := ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩
        quickMacroLoop orig barr numSlots 0 orig
    else
      ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩

/-! ### Bit-Exact Equivalence Proof (`runWithBarriers_eq_fast`) -/

private theorem uget_eq_get! (b : ByteArray) (i : USize) (hi : i.toNat < b.size) :
    b.uget i hi = b.get! i.toNat := by
  change b.data[i.toNat]'hi = b.data[i.toNat]!
  exact (getElem!_pos b.data i.toNat hi).symm

private theorem u8_toUInt32_toBitVec_eq (b : UInt8) :
    b.toUInt32.toBitVec = b.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change b.toUInt32.toNat = b.toNat % 2 ^ 32
  rw [UInt8.toNat_toUInt32]
  have hb : b.toNat < 256 := b.toBitVec.isLt
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem u32_toUInt64_toBitVec_eq (x : UInt32) :
    x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toUInt64.toNat = x.toNat % 2 ^ 64
  rw [UInt32.toNat_toUInt64]
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem baReadU32LE_getLsbD (b : ByteArray) (off : Nat) (h : off + 4 ≤ b.size)
    (i : Nat) (hi : i < 32) :
    (baReadU32LE b off).toBitVec.getLsbD i =
      if i < 8 then (b.get! off).toBitVec.getLsbD i
      else if i < 16 then (b.get! (off + 1)).toBitVec.getLsbD (i - 8)
      else if i < 24 then (b.get! (off + 2)).toBitVec.getLsbD (i - 16)
      else (b.get! (off + 3)).toBitVec.getLsbD (i - 24) := by
  unfold baReadU32LE
  rw [ite_eq_left h]
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft, u8_toUInt32_toBitVec_eq]
  have hs8  : ((8  : UInt32).toBitVec % 32).toNat = 8  := by decide
  have hs16 : ((16 : UInt32).toBitVec % 32).toNat = 16 := by decide
  have hs24 : ((24 : UInt32).toBitVec % 32).toNat = 24 := by decide
  simp only [hs8, hs16, hs24, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, hi, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · have g0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [h8, h16, hi, g0, show i < 24 by omega, show i - 8 < 32 by omega]
    · by_cases h24 : i < 24
      · have g0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        have g1 : (b.get! (off + 1)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ (i - 8) (by omega)
        simp [h8, h16, h24, hi, g0, g1, show i - 16 < 32 by omega]
      · have g0 : (b.get! off).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        have g1 : (b.get! (off + 1)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ (i - 8) (by omega)
        have g2 : (b.get! (off + 2)).toBitVec.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ (i - 16) (by omega)
        simp [h8, h16, h24, hi, g0, g1, g2, show i - 24 < 32 by omega]

private theorem word0_baReadU64LE (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    IrOpView.word0 (baReadU64LE b off) = baReadU32LE b off := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold IrOpView.word0 baReadU64LE
  rw [ite_eq_left h]
  change (BitVec.setWidth 32 ((baReadU32LE b off).toUInt64 ||| (baReadU32LE b (off + 4)).toUInt64 <<< 32).toBitVec).getLsbD i = _
  rw [BitVec.getLsbD_setWidth, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft,
      u32_toUInt64_toBitVec_eq, u32_toUInt64_toBitVec_eq]
  have hs32 : (UInt64.toBitVec 32 % 64) = 32#64 := by decide
  rw [hs32, show ((BitVec.setWidth 64 (baReadU32LE b (off + 4)).toBitVec) <<< (32#64)) =
      ((BitVec.setWidth 64 (baReadU32LE b (off + 4)).toBitVec) <<< (32 : Nat)) from rfl,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  simp [hi, show i < 64 by omega]

private theorem baReadU64LE_getLsbD_lo (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size)
    (i : Nat) (hi : i < 32) :
    (baReadU64LE b off).toBitVec.getLsbD i = (baReadU32LE b off).toBitVec.getLsbD i := by
  have hw := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) (word0_baReadU64LE b off h)
  unfold IrOpView.word0 at hw
  change ((baReadU64LE b off).toBitVec.setWidth 32).getLsbD i = _ at hw
  rw [BitVec.getLsbD_setWidth] at hw
  simpa [hi] using hw

private theorem byte0_baReadU64LE (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    IrOpView.byte0 (baReadU64LE b off) = b.get! off := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold IrOpView.byte0
  change ((baReadU64LE b off).toBitVec.setWidth 8).getLsbD i = _
  rw [BitVec.getLsbD_setWidth, baReadU64LE_getLsbD_lo b off h i (by omega), baReadU32LE_getLsbD b off (by omega) i (by omega)]
  simp [hi]

private theorem byte1_baReadU64LE (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    IrOpView.byte1 (baReadU64LE b off) = b.get! (off + 1) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold IrOpView.byte1
  change (((baReadU64LE b off).toBitVec >>> ((8 : UInt64).toBitVec % 64).toNat).setWidth 8).getLsbD i = _
  have hm : ((8 : UInt64).toBitVec % 64).toNat = 8 := by decide
  rw [hm, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      baReadU64LE_getLsbD_lo b off h (8 + i) (by omega), baReadU32LE_getLsbD b off (by omega) (8 + i) (by omega)]
  simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]

private theorem byte2_baReadU64LE (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    IrOpView.byte2 (baReadU64LE b off) = b.get! (off + 2) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold IrOpView.byte2
  change (((baReadU64LE b off).toBitVec >>> ((16 : UInt64).toBitVec % 64).toNat).setWidth 8).getLsbD i = _
  have hm : ((16 : UInt64).toBitVec % 64).toNat = 16 := by decide
  rw [hm, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      baReadU64LE_getLsbD_lo b off h (16 + i) (by omega), baReadU32LE_getLsbD b off (by omega) (16 + i) (by omega)]
  simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]

private theorem byte3_baReadU64LE (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    IrOpView.byte3 (baReadU64LE b off) = b.get! (off + 3) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold IrOpView.byte3
  change (((baReadU64LE b off).toBitVec >>> ((24 : UInt64).toBitVec % 64).toNat).setWidth 8).getLsbD i = _
  have hm : ((24 : UInt64).toBitVec % 64).toNat = 24 := by decide
  rw [hm, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      baReadU64LE_getLsbD_lo b off h (24 + i) (by omega), baReadU32LE_getLsbD b off (by omega) (24 + i) (by omega)]
  simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega]

private theorem aluOpOfU8_eq_iff (b : UInt8) :
    (aluOpOfU8 b = .add ↔ b = 0) ∧
    (aluOpOfU8 b = .and ↔ b = 5) ∧
    (aluOpOfU8 b = .lsh ↔ b = 6) ∧
    (aluOpOfU8 b = .rsh ↔ b = 7) ∧
    (aluOpOfU8 b = .mov ↔ b = 11) ∧
    (aluOpOfU8 b = .arsh ↔ b = 12) := by
  have hall : ∀ x : Fin 256,
      (aluOpOfU8 (UInt8.ofNat x.val) = .add ↔ UInt8.ofNat x.val = 0) ∧
      (aluOpOfU8 (UInt8.ofNat x.val) = .and ↔ UInt8.ofNat x.val = 5) ∧
      (aluOpOfU8 (UInt8.ofNat x.val) = .lsh ↔ UInt8.ofNat x.val = 6) ∧
      (aluOpOfU8 (UInt8.ofNat x.val) = .rsh ↔ UInt8.ofNat x.val = 7) ∧
      (aluOpOfU8 (UInt8.ofNat x.val) = .mov ↔ UInt8.ofNat x.val = 11) ∧
      (aluOpOfU8 (UInt8.ofNat x.val) = .arsh ↔ UInt8.ofNat x.val = 12) := by
    decide +kernel
  have hb : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  simpa only [hb] using hall ⟨b.toNat, b.toBitVec.isLt⟩

private theorem getSlot_decode_raw {p : PackedIrProg} {q : Nat}
    (hsz : p.slots.size = 16 * p.numSlots) (hq : q < p.numSlots) :
    p.getSlot q = IrOpView.decodeSlot (baReadU64LE p.slots (16 * q)) (baReadU64LE p.slots (16 * q + 8)) := by
  rw [Trjitt.Backend.Reach.getSlot_eq_words, ite_eq_left (by omega)]

private theorem decodeSlot_alu64Imm_eq {lo hi : UInt64} {b1 : UInt8}
    (h0 : IrOpView.byte0 lo = 1) (h1 : IrOpView.byte1 lo = b1) :
    IrOpView.decodeSlot lo hi = .alu64Imm (aluOpOfU8 b1) (IrOpView.byte2 lo) (Int32.ofUInt32 (IrOpView.word0 hi)) := by
  unfold IrOpView.decodeSlot; rw [h0, h1]; rfl

private theorem decodeSlot_alu64Reg_eq {lo hi : UInt64} {b1 : UInt8}
    (h0 : IrOpView.byte0 lo = 2) (h1 : IrOpView.byte1 lo = b1) :
    IrOpView.decodeSlot lo hi = .alu64Reg (aluOpOfU8 b1) (IrOpView.byte2 lo) (IrOpView.byte3 lo) := by
  unfold IrOpView.decodeSlot; rw [h0, h1]; rfl

private theorem decodeSlot_ne_imm_reg {lo hi : UInt64}
    (h1 : IrOpView.byte0 lo ≠ 1) (h2 : IrOpView.byte0 lo ≠ 2) :
    (∀ a d i, IrOpView.decodeSlot lo hi ≠ .alu64Imm a d i) ∧
    (∀ a d s, IrOpView.decodeSlot lo hi ≠ .alu64Reg a d s) := by
  unfold IrOpView.decodeSlot
  split
  all_goals first
    | contradiction
    | exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

private theorem decodeSlot_ne_imm {lo hi : UInt64} (h1 : IrOpView.byte0 lo ≠ 1) :
    ∀ a d i, IrOpView.decodeSlot lo hi ≠ .alu64Imm a d i := by
  unfold IrOpView.decodeSlot
  split
  all_goals first
    | contradiction
    | exact fun _ _ _ h => (by cases h)

private theorem matchQuickMacro_none_of_b0 {p : PackedIrProg} {barr : BitSet} {pc : Nat}
    (hsz : p.slots.size = 16 * p.numSlots) (hpc : pc < p.numSlots)
    (hnot : (p.slots.get! (16 * pc) != 2 && p.slots.get! (16 * pc) != 1) = true) :
    matchQuickMacro p barr pc = none := by
  simp only [Bool.and_eq_true, bne_iff_ne] at hnot
  obtain ⟨hn2, hn1⟩ := hnot
  unfold matchQuickMacro
  rw [getSlot_decode_raw hsz hpc]
  have hb0 : IrOpView.byte0 (baReadU64LE p.slots (16 * pc)) = p.slots.get! (16 * pc) :=
    byte0_baReadU64LE p.slots (16 * pc) (by omega)
  have hne := decodeSlot_ne_imm_reg (hi := baReadU64LE p.slots (16 * pc + 8)) (hb0.symm ▸ hn1) (hb0.symm ▸ hn2)
  cases hd : IrOpView.decodeSlot (baReadU64LE p.slots (16 * pc)) (baReadU64LE p.slots (16 * pc + 8)) with
  | alu64Imm a d i => exact absurd hd (hne.1 a d i)
  | alu64Reg a d s => exact absurd hd (hne.2 a d s)
  | _ => rfl

private theorem matchQuickMacro_none_of_b01 {p : PackedIrProg} {barr : BitSet} {pc : Nat}
    (hsz : p.slots.size = 16 * p.numSlots) (hpc : pc < p.numSlots)
    (hnot : ((p.slots.get! (16 * pc) == 2 && p.slots.get! (16 * pc + 1) != 11) ||
             (p.slots.get! (16 * pc) == 1 && p.slots.get! (16 * pc + 1) != 6 &&
              p.slots.get! (16 * pc + 1) != 7)) = true) :
    matchQuickMacro p barr pc = none := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnot
  unfold matchQuickMacro
  rw [getSlot_decode_raw hsz hpc]
  have hb0 : IrOpView.byte0 (baReadU64LE p.slots (16 * pc)) = p.slots.get! (16 * pc) :=
    byte0_baReadU64LE p.slots (16 * pc) (by omega)
  have hb1 : IrOpView.byte1 (baReadU64LE p.slots (16 * pc)) = p.slots.get! (16 * pc + 1) :=
    byte1_baReadU64LE p.slots (16 * pc) (by omega)
  rcases hnot with ⟨h2, hn11⟩ | ⟨⟨h1, hn6⟩, hn7⟩
  · rw [decodeSlot_alu64Reg_eq (hb0.trans h2) hb1]
    cases ha : aluOpOfU8 (p.slots.get! (16 * pc + 1)) with
    | mov => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.2.1.mp ha) hn11
    | _ => rfl
  · rw [decodeSlot_alu64Imm_eq (hb0.trans h1) hb1]
    cases ha : aluOpOfU8 (p.slots.get! (16 * pc + 1)) with
    | lsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.1.mp ha) hn6
    | rsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.1.mp ha) hn7
    | _ => rfl

set_option maxHeartbeats 1200000 in
private theorem matchQuickRawSlotsCPS_eq {α : Type} (acc : PackedIrProg) (barr : BitSet)
    (n pc pos : UInt32) (hn : n.toNat < 2 ^ 27) (hlt : pc < n) (hpos : pos = pc <<< 4)
    (hszN : acc.slots.size = 16 * n.toNat) (hnEq : n = acc.numSlots.toUInt32)
    (hnumLt : acc.numSlots < 2 ^ 27)
    (b0 b1 : UInt8)
    (hb0 : b0 = acc.slots.get! (16 * pc.toNat))
    (hb1 : b1 = acc.slots.get! (16 * pc.toNat + 1))
    (onHit : UInt64 → UInt64 → (sp : UInt32) → (1 ≤ sp.toNat ∧ sp.toNat ≤ 3) → α)
    (onMiss : Unit → α) :
    matchQuickRawSlotsCPS acc.slots acc.leaders barr n pc pos hn hlt hpos hszN b0 b1 onHit onMiss =
      match matchQuickMacro acc barr pc.toNat with
      | some (op, sp) =>
        if hsp : 1 ≤ sp.toUInt32.toNat ∧ sp.toUInt32.toNat ≤ 3 then
          onHit op.encodeSlot.1 op.encodeSlot.2 sp.toUInt32 hsp
        else onMiss ()
      | none => onMiss () := by
  have hnVal : n.toNat = acc.numSlots := by
    rw [hnEq]; simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : acc.numSlots < 2 ^ 32)]
  have hsz : acc.slots.size = 16 * acc.numSlots := hnVal ▸ hszN
  have hpc : pc.toNat < acc.numSlots := by rw [← hnVal]; exact UInt32.lt_iff_toNat_lt.mp hlt
  have hposN : pos.toNat = 16 * pc.toNat := by rw [hpos]; exact u32_shl4_toNat (by omega)
  have hpc1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
  have hpc2 : (pc + 2).toNat = pc.toNat + 2 := u32_add_toNat (by show pc.toNat + 2 < 2 ^ 32; omega)
  have hpc3 : (pc + 3).toNat = pc.toNat + 3 := u32_add_toNat (by show pc.toNat + 3 < 2 ^ 32; omega)
  have hle2 : (pc + 2 ≤ n) ↔ pc.toNat + 2 ≤ acc.numSlots := by
    rw [UInt32.le_iff_toNat_le, hpc2, hnVal]
  have hle3 : (pc + 3 ≤ n) ↔ pc.toNat + 3 ≤ acc.numSlots := by
    rw [UInt32.le_iff_toNat_le, hpc3, hnVal]
  have hposOff : ∀ k : UInt32, k.toNat < 48 → (pos + k).toNat = 16 * pc.toNat + k.toNat := fun k hk => by
    rw [u32_add_toNat (by omega), hposN]
  have hpos1Off : ∀ k : UInt32, k.toNat < 16 → (pos + 16 + k).toNat = 16 * (pc.toNat + 1) + k.toNat := fun k hk => by
    have h16 : (pos + 16).toNat = 16 * pc.toNat + 16 := hposOff 16 (by decide)
    rw [u32_add_toNat (by omega), h16]; omega
  have hpos2Off : ∀ k : UInt32, k.toNat < 16 → (pos + 32 + k).toNat = 16 * (pc.toNat + 2) + k.toNat := fun k hk => by
    have h32 : (pos + 32).toNat = 16 * pc.toNat + 32 := hposOff 32 (by decide)
    rw [u32_add_toNat (by omega), h32]; omega
  have hpos8 : (pos + 8).toNat = 16 * pc.toNat + 8 := hposOff 8 (by decide)
  have hpos18 : (pos + 16 + 8).toNat = 16 * (pc.toNat + 1) + 8 := hpos1Off 8 (by decide)
  have hpos24 : (pos + 24).toNat = 16 * (pc.toNat + 1) + 8 := by rw [hposOff 24 (by decide)]; show 16 * pc.toNat + 24 = _; omega
  have hpos40 : (pos + 40).toNat = 16 * (pc.toNat + 2) + 8 := by rw [hposOff 40 (by decide)]; show 16 * pc.toNat + 40 = _; omega
  have hslot0 : acc.getSlot pc.toNat =
      IrOpView.decodeSlot (baReadU64LE acc.slots (16 * pc.toNat)) (baReadU64LE acc.slots (16 * pc.toNat + 8)) :=
    getSlot_decode_raw hsz hpc
  have hlo0_b0 : IrOpView.byte0 (baReadU64LE acc.slots (16 * pc.toNat)) = b0 :=
    (byte0_baReadU64LE acc.slots (16 * pc.toNat) (by omega)).trans hb0.symm
  have hlo0_b1 : IrOpView.byte1 (baReadU64LE acc.slots (16 * pc.toNat)) = b1 :=
    (byte1_baReadU64LE acc.slots (16 * pc.toNat) (by omega)).trans hb1.symm
  have hlo0_b2 : IrOpView.byte2 (baReadU64LE acc.slots (16 * pc.toNat)) = acc.slots.get! (16 * pc.toNat + 2) :=
    byte2_baReadU64LE acc.slots (16 * pc.toNat) (by omega)
  have hlo0_b3 : IrOpView.byte3 (baReadU64LE acc.slots (16 * pc.toNat)) = acc.slots.get! (16 * pc.toNat + 3) :=
    byte3_baReadU64LE acc.slots (16 * pc.toNat) (by omega)
  have hhi0_w0 : IrOpView.word0 (baReadU64LE acc.slots (16 * pc.toNat + 8)) = baReadU32LE acc.slots (16 * pc.toNat + 8) :=
    word0_baReadU64LE acc.slots (16 * pc.toNat + 8) (by omega)
  have hif1Eq : interiorFreeU32 acc.leaders barr (pc + 1) = interiorFree acc barr (pc.toNat + 1) := by
    rw [← hpc1]; rfl
  have hif2Eq : interiorFreeU32 acc.leaders barr (pc + 2) = interiorFree acc barr (pc.toNat + 2) := by
    rw [← hpc2]; rfl
  have hsp2 : (1 ≤ (2 : Nat).toUInt32.toNat ∧ (2 : Nat).toUInt32.toNat ≤ 3) := ⟨by decide, by decide⟩
  have hsp3 : (1 ≤ (3 : Nat).toUInt32.toNat ∧ (3 : Nat).toUInt32.toNat ≤ 3) := ⟨by decide, by decide⟩
  have hu8_10 : (10 : UInt8).toNat = 10 := rfl
  have hu8_11 : (11 : UInt8).toNat = 11 := rfl
  unfold matchQuickRawSlotsCPS matchQuickMacro
  dsimp only
  simp only [uget_eq_get!, u32_toUSize_toNat, hpos8, hpos18, hpos24, hpos40, hif1Eq, hif2Eq,
    hposOff 2 (by decide), hposOff 3 (by decide),
    hpos1Off 0 (by decide), hpos1Off 1 (by decide), hpos1Off 2 (by decide),
    hpos2Off 0 (by decide), hpos2Off 1 (by decide), hpos2Off 2 (by decide),
    show (0 : UInt32).toNat = 0 from rfl, show (1 : UInt32).toNat = 1 from rfl,
    show (2 : UInt32).toNat = 2 from rfl, show (3 : UInt32).toNat = 3 from rfl, Nat.add_zero]
  by_cases h0_2 : b0 = 2
  · simp only [h0_2, beq_self_eq_true, ↓reduceIte]
    rw [hslot0, decodeSlot_alu64Reg_eq (hlo0_b0.trans h0_2) hlo0_b1, hlo0_b2, hlo0_b3]
    by_cases h1_11 : b1 = 11
    · simp only [h1_11, beq_self_eq_true, ↓reduceIte, aluOpOfU8]
      by_cases h2c : (acc.slots.get! (16 * pc.toNat + 2) < 10 && pc + 2 ≤ n) = true
      · simp only [h2c, ↓reduceDIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle2] at h2c
        obtain ⟨hdstN, h2N⟩ := h2c
        simp only [hdstN, h2N, decide_true, Bool.true_and]
        rw [getSlot_decode_raw hsz (by omega)]
        have hlo1_b0 := byte0_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
        have hlo1_b1 := byte1_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
        have hlo1_b2 := byte2_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
        have hhi1_w0 := word0_baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8) (by omega)
        by_cases h1_b0 : acc.slots.get! (16 * (pc.toNat + 1)) = 1
        · simp only [h1_b0, beq_self_eq_true, ↓reduceIte]
          rw [decodeSlot_alu64Imm_eq (hlo1_b0.trans h1_b0) hlo1_b1, hlo1_b2, hhi1_w0]
          by_cases hd1 : acc.slots.get! (16 * (pc.toNat + 1) + 2) = acc.slots.get! (16 * pc.toNat + 2)
          · simp only [hd1, beq_self_eq_true, ↓reduceIte]
            by_cases h1_0 : acc.slots.get! (16 * (pc.toNat + 1) + 1) = 0
            · simp only [h1_0, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32, UInt8.lt_iff_toNat_lt, hu8_11]
              by_cases hif1 : interiorFree acc barr (pc.toNat + 1) = true
              · simp only [hif1, Bool.and_true, Bool.true_and, ↓reduceIte]
                split <;> (rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcond; simp [hcond, ← packFixedMacro_eq_encode, hsp2])
              · simp only [hif1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            · simp only [beq_eq_false_iff_ne.mpr h1_0, Bool.false_eq_true, ↓reduceIte]
              by_cases h1_6 : acc.slots.get! (16 * (pc.toNat + 1) + 1) = 6
              · simp only [h1_6, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                by_cases h3c : (acc.slots.get! (16 * pc.toNat + 3) < 10 && pc + 3 ≤ n) = true
                · simp only [h3c, ↓reduceDIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle3] at h3c
                  obtain ⟨hsrcN, h3N⟩ := h3c
                  simp only [hsrcN, h3N, decide_true, Bool.true_and]
                  rw [getSlot_decode_raw hsz (by omega)]
                  have hlo2_b0 := byte0_baReadU64LE acc.slots (16 * (pc.toNat + 2)) (by omega)
                  have hlo2_b1 := byte1_baReadU64LE acc.slots (16 * (pc.toNat + 2)) (by omega)
                  have hlo2_b2 := byte2_baReadU64LE acc.slots (16 * (pc.toNat + 2)) (by omega)
                  have hhi2_w0 := word0_baReadU64LE acc.slots (16 * (pc.toNat + 2) + 8) (by omega)
                  by_cases h2_b0 : acc.slots.get! (16 * (pc.toNat + 2)) = 1
                  · simp only [h2_b0, beq_self_eq_true, Bool.true_and, ↓reduceIte]
                    rw [decodeSlot_alu64Imm_eq (hlo2_b0.trans h2_b0) hlo2_b1, hlo2_b2, hhi2_w0]
                    by_cases hd2 : acc.slots.get! (16 * (pc.toNat + 2) + 2) = acc.slots.get! (16 * pc.toNat + 2)
                    · simp only [hd2, beq_self_eq_true, ↓reduceIte]
                      by_cases h2_7 : acc.slots.get! (16 * (pc.toNat + 2) + 1) = 7
                      · simp only [h2_7, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                        by_cases hif1 : interiorFree acc barr (pc.toNat + 1) = true
                        · by_cases hif2 : interiorFree acc barr (pc.toNat + 2) = true
                          · simp only [hif1, hif2, Bool.and_true, Bool.true_and, ↓reduceIte]
                            split <;> (rename_i hcond; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; first | (simp [hcond, ← packFixedMacro_eq_encode, hsp3]; done) | (rcases hcond with ⟨h12, hrest⟩; rw [h12] at hrest; simp [h12, hrest, ← packFixedMacro_eq_encode, hsp3]))
                          · simp only [hif1, hif2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                        · simp only [hif1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      · simp only [beq_eq_false_iff_ne.mpr h2_7, Bool.false_eq_true, ↓reduceIte]
                        by_cases h2_12 : acc.slots.get! (16 * (pc.toNat + 2) + 1) = 12
                        · simp only [h2_12, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                          by_cases hif1 : interiorFree acc barr (pc.toNat + 1) = true
                          · by_cases hif2 : interiorFree acc barr (pc.toNat + 2) = true
                            · simp only [hif1, hif2, Bool.and_true, Bool.true_and, ↓reduceIte]
                              split <;> (rename_i hcond; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; first | (simp [hcond, ← packFixedMacro_eq_encode, hsp3]; done) | (rcases hcond with ⟨h12, hrest⟩; rw [h12] at hrest; simp [h12, hrest, ← packFixedMacro_eq_encode, hsp3]))
                            · simp only [hif1, hif2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                          · simp only [hif1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        · simp only [beq_eq_false_iff_ne.mpr h2_12, Bool.false_eq_true, ↓reduceIte]
                          cases ha2 : aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 2) + 1)) with
                          | rsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.1.mp ha2) h2_7
                          | arsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.2.2.mp ha2) h2_12
                          | _ => simp [ite_self]
                    · simp only [beq_eq_false_iff_ne.mpr hd2, Bool.false_eq_true, ↓reduceIte]
                      cases aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 2) + 1)) <;> simp [beq_eq_false_iff_ne.mpr hd2, ite_self]
                  · simp only [beq_eq_false_iff_ne.mpr h2_b0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    have hne := decodeSlot_ne_imm (hi := baReadU64LE acc.slots (16 * (pc.toNat + 2) + 8)) (hlo2_b0.symm ▸ h2_b0)
                    cases hd : IrOpView.decodeSlot (baReadU64LE acc.slots (16 * (pc.toNat + 2))) (baReadU64LE acc.slots (16 * (pc.toNat + 2) + 8)) with
                    | alu64Imm a d i => exact absurd hd (hne a d i)
                    | _ => simp [ite_self]
                · simp only [h3c, ↓reduceDIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle3] at h3c
                  have hF : (decide ((acc.slots.get! (16 * pc.toNat + 3)).toNat < 10) && decide (pc.toNat + 3 ≤ acc.numSlots)) = false := by
                    rw [Bool.eq_false_iff]; intro hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact h3c hT
                  simp [hF, ite_self]
              · simp only [beq_eq_false_iff_ne.mpr h1_6, Bool.false_eq_true, ↓reduceIte]
                by_cases h1_7 : acc.slots.get! (16 * (pc.toNat + 1) + 1) = 7
                · simp only [h1_7, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                  by_cases h3c : (acc.slots.get! (16 * pc.toNat + 3) < 10 && pc + 3 ≤ n) = true
                  · simp only [h3c, ↓reduceDIte]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle3] at h3c
                    obtain ⟨hsrcN, h3N⟩ := h3c
                    simp only [hsrcN, h3N, decide_true, Bool.true_and]
                    rw [getSlot_decode_raw hsz (by omega)]
                    have hlo2_b0 := byte0_baReadU64LE acc.slots (16 * (pc.toNat + 2)) (by omega)
                    have hlo2_b1 := byte1_baReadU64LE acc.slots (16 * (pc.toNat + 2)) (by omega)
                    have hlo2_b2 := byte2_baReadU64LE acc.slots (16 * (pc.toNat + 2)) (by omega)
                    have hhi2_w0 := word0_baReadU64LE acc.slots (16 * (pc.toNat + 2) + 8) (by omega)
                    by_cases h2_b0 : acc.slots.get! (16 * (pc.toNat + 2)) = 1
                    · simp only [h2_b0, beq_self_eq_true, Bool.true_and, ↓reduceIte]
                      rw [decodeSlot_alu64Imm_eq (hlo2_b0.trans h2_b0) hlo2_b1, hlo2_b2, hhi2_w0]
                      by_cases h2_5 : acc.slots.get! (16 * (pc.toNat + 2) + 1) = 5
                      · simp only [h2_5, beq_self_eq_true, Bool.true_and, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                        by_cases hd2 : acc.slots.get! (16 * (pc.toNat + 2) + 2) = acc.slots.get! (16 * pc.toNat + 2)
                        · simp only [hd2, beq_self_eq_true, Bool.true_and, ↓reduceIte]
                          by_cases hlsb : (1 ≤ baReadU32LE acc.slots (16 * (pc.toNat + 1) + 8) &&
                                           baReadU32LE acc.slots (16 * (pc.toNat + 1) + 8) < 64) = true
                          · simp only [hlsb, Bool.and_true, ↓reduceIte]
                            by_cases hif1 : interiorFree acc barr (pc.toNat + 1) = true
                            · by_cases hif2 : interiorFree acc barr (pc.toNat + 2) = true
                              · simp only [hif1, hif2, Bool.and_true, Bool.true_and, ↓reduceIte]
                                split <;> (rename_i hcond; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond; simp [hcond, ← packFixedMacro_eq_encode, hsp3])
                              · simp only [hif1, hif2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                            · simp only [hif1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                          · simp only [hlsb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_self]
                        · simp [beq_eq_false_iff_ne.mpr hd2, ite_self]
                      · simp only [beq_eq_false_iff_ne.mpr h2_5, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        cases ha2 : aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 2) + 1)) with
                        | and => exact absurd ((aluOpOfU8_eq_iff _).2.1.mp ha2) h2_5
                        | _ => simp [ite_self]
                    · simp only [beq_eq_false_iff_ne.mpr h2_b0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      have hne := decodeSlot_ne_imm (hi := baReadU64LE acc.slots (16 * (pc.toNat + 2) + 8)) (hlo2_b0.symm ▸ h2_b0)
                      cases hd : IrOpView.decodeSlot (baReadU64LE acc.slots (16 * (pc.toNat + 2))) (baReadU64LE acc.slots (16 * (pc.toNat + 2) + 8)) with
                      | alu64Imm a d i => exact absurd hd (hne a d i)
                      | _ => simp [ite_self]
                  · simp only [h3c, ↓reduceDIte]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle3] at h3c
                    have hF : (decide ((acc.slots.get! (16 * pc.toNat + 3)).toNat < 10) && decide (pc.toNat + 3 ≤ acc.numSlots)) = false := by
                      rw [Bool.eq_false_iff]; intro hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact h3c hT
                    simp [hF, ite_self]
                · simp only [beq_eq_false_iff_ne.mpr h1_7, Bool.false_eq_true, ↓reduceIte]
                  cases ha1 : aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 1) + 1)) with
                  | add => exact absurd ((aluOpOfU8_eq_iff _).1.mp ha1) h1_0
                  | lsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.1.mp ha1) h1_6
                  | rsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.1.mp ha1) h1_7
                  | _ => simp [ite_self]
          · simp only [beq_eq_false_iff_ne.mpr hd1, Bool.false_eq_true, ↓reduceIte]
            cases aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 1) + 1)) <;> simp [beq_eq_false_iff_ne.mpr hd1, ite_self]
        · simp only [beq_eq_false_iff_ne.mpr h1_b0, Bool.false_eq_true, ↓reduceIte]
          have hne := decodeSlot_ne_imm (hi := baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8)) (hlo1_b0.symm ▸ h1_b0)
          cases hd : IrOpView.decodeSlot (baReadU64LE acc.slots (16 * (pc.toNat + 1))) (baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8)) with
          | alu64Imm a d i => exact absurd hd (hne a d i)
          | _ => simp [ite_self]
      · simp only [h2c, ↓reduceDIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle2] at h2c
        have hF : (decide ((acc.slots.get! (16 * pc.toNat + 2)).toNat < 10) && decide (pc.toNat + 2 ≤ acc.numSlots)) = false := by
          rw [Bool.eq_false_iff]; intro hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact h2c hT
        simp [hF]
    · simp only [beq_eq_false_iff_ne.mpr h1_11, Bool.false_eq_true, ↓reduceIte]
      cases ha0 : aluOpOfU8 b1 with
      | mov => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.2.1.mp ha0) h1_11
      | _ => rfl
  · simp only [beq_eq_false_iff_ne.mpr h0_2, Bool.false_eq_true, ↓reduceIte]
    by_cases h0_1 : b0 = 1
    · simp only [h0_1, beq_self_eq_true, ↓reduceIte]
      rw [hslot0, decodeSlot_alu64Imm_eq (hlo0_b0.trans h0_1) hlo0_b1, hlo0_b2, hhi0_w0]
      by_cases h1_6 : b1 = 6
      · simp only [h1_6, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
        by_cases h2c : (acc.slots.get! (16 * pc.toNat + 2) < 10 && pc + 2 ≤ n) = true
        · simp only [h2c, ↓reduceDIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle2] at h2c
          obtain ⟨hdstN, h2N⟩ := h2c
          simp only [hdstN, h2N, decide_true, Bool.true_and]
          rw [getSlot_decode_raw hsz (by omega)]
          have hlo1_b0 := byte0_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
          have hlo1_b1 := byte1_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
          have hlo1_b2 := byte2_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
          have hhi1_w0 := word0_baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8) (by omega)
          by_cases h1_b0 : acc.slots.get! (16 * (pc.toNat + 1)) = 1
          · simp only [h1_b0, beq_self_eq_true, Bool.true_and, ↓reduceIte]
            rw [decodeSlot_alu64Imm_eq (hlo1_b0.trans h1_b0) hlo1_b1, hlo1_b2, hhi1_w0]
            by_cases hd1 : acc.slots.get! (16 * (pc.toNat + 1) + 2) = acc.slots.get! (16 * pc.toNat + 2)
            · simp only [hd1, beq_self_eq_true, ↓reduceIte]
              by_cases h1_7 : acc.slots.get! (16 * (pc.toNat + 1) + 1) = 7
              · simp only [h1_7, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                by_cases hif1 : interiorFree acc barr (pc.toNat + 1) = true
                · simp only [hif1, Bool.and_true, Bool.true_and, ↓reduceIte]
                  split <;> (rename_i hcond; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; first | (simp [hcond, ← packFixedMacro_eq_encode, hsp2]; done) | (rcases hcond with ⟨h12, hrest⟩; rw [h12] at hrest; simp [h12, hrest, ← packFixedMacro_eq_encode, hsp2]))
                · simp only [hif1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              · simp only [beq_eq_false_iff_ne.mpr h1_7, Bool.false_eq_true, ↓reduceIte]
                by_cases h1_12 : acc.slots.get! (16 * (pc.toNat + 1) + 1) = 12
                · simp only [h1_12, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                  by_cases hif1 : interiorFree acc barr (pc.toNat + 1) = true
                  · simp only [hif1, Bool.and_true, Bool.true_and, ↓reduceIte]
                    split <;> (rename_i hcond; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; first | (simp [hcond, ← packFixedMacro_eq_encode, hsp2]; done) | (rcases hcond with ⟨h12, hrest⟩; rw [h12] at hrest; simp [h12, hrest, ← packFixedMacro_eq_encode, hsp2]))
                  · simp only [hif1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                · simp only [beq_eq_false_iff_ne.mpr h1_12, Bool.false_eq_true, ↓reduceIte]
                  cases ha1 : aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 1) + 1)) with
                  | rsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.1.mp ha1) h1_7
                  | arsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.2.2.mp ha1) h1_12
                  | _ => simp [ite_self]
            · simp only [beq_eq_false_iff_ne.mpr hd1, Bool.false_eq_true, ↓reduceIte]
              cases aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 1) + 1)) <;> simp [beq_eq_false_iff_ne.mpr hd1, ite_self]
          · simp only [beq_eq_false_iff_ne.mpr h1_b0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hne := decodeSlot_ne_imm (hi := baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8)) (hlo1_b0.symm ▸ h1_b0)
            cases hd : IrOpView.decodeSlot (baReadU64LE acc.slots (16 * (pc.toNat + 1))) (baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8)) with
            | alu64Imm a d i => exact absurd hd (hne a d i)
            | _ => simp [ite_self]
        · simp only [h2c, ↓reduceDIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle2] at h2c
          have hF : (decide ((acc.slots.get! (16 * pc.toNat + 2)).toNat < 10) && decide (pc.toNat + 2 ≤ acc.numSlots)) = false := by
            rw [Bool.eq_false_iff]; intro hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact h2c hT
          simp [hF]
      · simp only [beq_eq_false_iff_ne.mpr h1_6, Bool.false_eq_true, ↓reduceIte]
        by_cases h1_7 : b1 = 7
        · simp only [h1_7, beq_self_eq_true, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
          by_cases h2c : (acc.slots.get! (16 * pc.toNat + 2) < 10 && pc + 2 ≤ n) = true
          · simp only [h2c, ↓reduceDIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle2] at h2c
            obtain ⟨hdstN, h2N⟩ := h2c
            simp only [hdstN, h2N, decide_true, Bool.true_and]
            rw [getSlot_decode_raw hsz (by omega)]
            have hlo1_b0 := byte0_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
            have hlo1_b1 := byte1_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
            have hlo1_b2 := byte2_baReadU64LE acc.slots (16 * (pc.toNat + 1)) (by omega)
            have hhi1_w0 := word0_baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8) (by omega)
            by_cases h1_b0 : acc.slots.get! (16 * (pc.toNat + 1)) = 1
            · simp only [h1_b0, beq_self_eq_true, Bool.true_and, ↓reduceIte]
              rw [decodeSlot_alu64Imm_eq (hlo1_b0.trans h1_b0) hlo1_b1, hlo1_b2, hhi1_w0]
              by_cases h1_5 : acc.slots.get! (16 * (pc.toNat + 1) + 1) = 5
              · simp only [h1_5, beq_self_eq_true, Bool.true_and, ↓reduceIte, aluOpOfU8, int32_toUInt32_ofUInt32]
                by_cases hd1 : acc.slots.get! (16 * (pc.toNat + 1) + 2) = acc.slots.get! (16 * pc.toNat + 2)
                · simp only [hd1, beq_self_eq_true, Bool.true_and, ↓reduceIte]
                  by_cases hlsb : (1 ≤ baReadU32LE acc.slots (16 * pc.toNat + 8) &&
                                   baReadU32LE acc.slots (16 * pc.toNat + 8) < 64) = true
                  · simp only [hlsb, Bool.and_true, ↓reduceIte]
                    by_cases hif1 : interiorFree acc barr (pc.toNat + 1) = true
                    · simp only [hif1, Bool.and_true, Bool.true_and, ↓reduceIte]
                      split <;> (rename_i hcond; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond; simp [hcond, ← packFixedMacro_eq_encode, hsp2])
                    · simp only [hif1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  · simp only [hlsb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_self]
                · simp [beq_eq_false_iff_ne.mpr hd1, ite_self]
              · simp only [beq_eq_false_iff_ne.mpr h1_5, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                cases ha1 : aluOpOfU8 (acc.slots.get! (16 * (pc.toNat + 1) + 1)) with
                | and => exact absurd ((aluOpOfU8_eq_iff _).2.1.mp ha1) h1_5
                | _ => simp [ite_self]
            · simp only [beq_eq_false_iff_ne.mpr h1_b0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hne := decodeSlot_ne_imm (hi := baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8)) (hlo1_b0.symm ▸ h1_b0)
              cases hd : IrOpView.decodeSlot (baReadU64LE acc.slots (16 * (pc.toNat + 1))) (baReadU64LE acc.slots (16 * (pc.toNat + 1) + 8)) with
              | alu64Imm a d i => exact absurd hd (hne a d i)
              | _ => simp [ite_self]
          · simp only [h2c, ↓reduceDIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, hu8_10, hle2] at h2c
            have hF : (decide ((acc.slots.get! (16 * pc.toNat + 2)).toNat < 10) && decide (pc.toNat + 2 ≤ acc.numSlots)) = false := by
              rw [Bool.eq_false_iff]; intro hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact h2c hT
            simp [hF]
        · simp only [beq_eq_false_iff_ne.mpr h1_7, Bool.false_eq_true, ↓reduceIte]
          cases ha0 : aluOpOfU8 b1 with
          | lsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.1.mp ha0) h1_6
          | rsh => exact absurd ((aluOpOfU8_eq_iff _).2.2.2.1.mp ha0) h1_7
          | _ => rfl
    · simp only [beq_eq_false_iff_ne.mpr h0_1, Bool.false_eq_true, ↓reduceIte]
      have hnone : matchQuickMacro acc barr pc.toNat = none :=
        matchQuickMacro_none_of_b0 hsz hpc (by rw [← hb0]; simp [bne_iff_ne, h0_2, h0_1])
      unfold matchQuickMacro at hnone; dsimp only at hnone; rw [hnone]

private theorem matchQuickMacro_congr {acc p : PackedIrProg} {barr : BitSet} {pc : Nat}
    (hhdr : ProgHeaderEq acc p) (htail : ∀ q, pc ≤ q → acc.getSlot q = p.getSlot q) :
    matchQuickMacro acc barr pc = matchQuickMacro p barr pc := by
  unfold matchQuickMacro interiorFree PackedIrProg.isLeader
  rw [hhdr.numSlots_eq, hhdr.leaders_eq,
      htail pc (Nat.le_refl _), htail (pc + 1) (by omega), htail (pc + 2) (by omega)]

private theorem matchQuickMacro_span_bounds {p : PackedIrProg} {barr : BitSet} {pc : Nat}
    {op' : IrOpView} {sp : Nat} (h : matchQuickMacro p barr pc = some (op', sp)) :
    (sp = 2 ∨ sp = 3) ∧ pc + sp ≤ p.numSlots :=
  ⟨(matchQuickMacro_spec h).span_cases, (matchQuickMacro_spec h).bound⟩

private theorem quickMacroLoopFast_eq (p : PackedIrProg) (barr : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) (hn : p.numSlots < 2 ^ 27)
    (hn32 : p.numSlots.toUInt32.toNat < 2 ^ 27) :
    ∀ (rem : Nat) (pc : UInt32) (acc : PackedIrProg) (hszA : acc.slots.size = 16 * p.numSlots.toUInt32.toNat),
      p.numSlots - pc.toNat ≤ rem →
      ProgHeaderEq acc p →
      (∀ q, pc.toNat ≤ q → acc.getSlot q = p.getSlot q) →
      { acc with slots := quickMacroLoopFast acc.leaders barr p.numSlots.toUInt32 hn32 pc acc.slots hszA } =
        quickMacroLoop p barr rem pc.toNat acc := by
  intro rem
  induction rem with
  | zero =>
    intro pc acc hszA hrem _ _
    have hnVal : p.numSlots.toUInt32.toNat = p.numSlots := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : p.numSlots < 2 ^ 32)]
    have hge : ¬ (pc < p.numSlots.toUInt32) := by rw [UInt32.lt_iff_toNat_lt, hnVal]; omega
    unfold quickMacroLoopFast quickMacroLoop
    simp [hge]
  | succ rem ih =>
    intro pc acc hszA hrem hhdr htail
    have hnVal : p.numSlots.toUInt32.toNat = p.numSlots := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : p.numSlots < 2 ^ 32)]
    unfold quickMacroLoopFast quickMacroLoop
    by_cases hlt : pc < p.numSlots.toUInt32
    · have hpc : pc.toNat < p.numSlots := by rw [UInt32.lt_iff_toNat_lt, hnVal] at hlt; exact hlt
      have hgeF : ¬ (pc.toNat ≥ p.numSlots) := by omega
      simp only [hlt, hgeF, ↓reduceDIte, ↓reduceIte]
      have haccSz : acc.slots.size = 16 * acc.numSlots := by
        rw [hhdr.slotsSz_eq, hhdr.numSlots_eq]; exact hsz
      have hpos : (pc <<< 4).toNat = 16 * pc.toNat := u32_shl4_toNat (by omega)
      have hpos0 : ((pc <<< 4) + 0).toUSize.toNat = 16 * pc.toNat := by
        rw [u32_toUSize_toNat, u32_add_toNat (by show (pc <<< 4).toNat + 0 < 2 ^ 32; omega), hpos]; rfl
      have hpos1 : ((pc <<< 4) + 1).toUSize.toNat = 16 * pc.toNat + 1 := by
        rw [u32_toUSize_toNat, u32_add_toNat (by show (pc <<< 4).toNat + 1 < 2 ^ 32; omega), hpos]; rfl
      have hpc1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
      simp only [uget_eq_get!, hpos0, hpos1]
      by_cases hskip0 : (acc.slots.get! (16 * pc.toNat) != 2 && acc.slots.get! (16 * pc.toNat) != 1) = true
      · simp only [hskip0, ↓reduceIte]
        have hnoneA : matchQuickMacro acc barr pc.toNat = none :=
          matchQuickMacro_none_of_b0 haccSz (by rw [hhdr.numSlots_eq]; exact hpc) hskip0
        rw [matchQuickMacro_congr hhdr htail] at hnoneA
        rw [hnoneA]
        have := ih (pc + 1) acc hszA (by omega) hhdr (fun q hq => htail q (by omega))
        rwa [hpc1] at this
      · simp only [hskip0, Bool.false_eq_true, ↓reduceIte]
        by_cases hskip1 : ((acc.slots.get! (16 * pc.toNat) == 2 && acc.slots.get! (16 * pc.toNat + 1) != 11) ||
                           (acc.slots.get! (16 * pc.toNat) == 1 && acc.slots.get! (16 * pc.toNat + 1) != 6 &&
                            acc.slots.get! (16 * pc.toNat + 1) != 7)) = true
        · simp only [hskip1, ↓reduceIte]
          have hnoneA : matchQuickMacro acc barr pc.toNat = none :=
            matchQuickMacro_none_of_b01 haccSz (by rw [hhdr.numSlots_eq]; exact hpc) hskip1
          rw [matchQuickMacro_congr hhdr htail] at hnoneA
          rw [hnoneA]
          have := ih (pc + 1) acc hszA (by omega) hhdr (fun q hq => htail q (by omega))
          rwa [hpc1] at this
        · simp only [hskip1, Bool.false_eq_true, ↓reduceIte]
          have hcps := matchQuickRawSlotsCPS_eq acc barr p.numSlots.toUInt32 pc (pc <<< 4) hn32 hlt rfl hszA
            (by rw [hhdr.numSlots_eq]) (by rw [hhdr.numSlots_eq]; exact hn)
            (acc.slots.get! (16 * pc.toNat)) (acc.slots.get! (16 * pc.toNat + 1)) rfl rfl
            (fun mlo mhi sp hsp =>
              let slots' := writeSlotRawSlots acc.slots (pc <<< 4).toNat mlo mhi
              quickMacroLoopFast acc.leaders barr p.numSlots.toUInt32 hn32 (pc + sp) slots' (by rw [writeSlotRawSlots_size]; exact hszA))
            (fun _ => quickMacroLoopFast acc.leaders barr p.numSlots.toUInt32 hn32 (pc + 1) acc.slots hszA)
          rw [hcps, matchQuickMacro_congr hhdr htail]
          cases hm : matchQuickMacro p barr pc.toNat with
          | none =>
            dsimp only
            have := ih (pc + 1) acc hszA (by omega) hhdr (fun q hq => htail q (by omega))
            rwa [hpc1] at this
          | some v =>
            rcases v with ⟨op', sp⟩
            dsimp only
            have hspB := matchQuickMacro_span_bounds hm
            have hspOk : 1 ≤ sp.toUInt32.toNat ∧ sp.toUInt32.toNat ≤ 3 := by
              rcases hspB.1 with rfl | rfl <;> exact ⟨by decide, by decide⟩
            have hspVal : sp.toUInt32.toNat = sp := by
              rcases hspB.1 with rfl | rfl <;> rfl
            have hpcSp : (pc + sp.toUInt32).toNat = pc.toNat + sp := by
              rw [u32_add_toNat (by omega), hspVal]
            simp only [hspOk, and_self, ↓reduceDIte]
            let acc' : PackedIrProg :=
              { acc with slots := writeSlotRawSlots acc.slots (pc <<< 4).toNat op'.encodeSlot.1 op'.encodeSlot.2 }
            have hacc' : acc' = acc.setSlot pc.toNat op' := by
              change { acc with slots := writeSlotRawSlots acc.slots (pc <<< 4).toNat op'.encodeSlot.1 op'.encodeSlot.2 } = _
              rw [hpos]; exact mk_writeSlotRawSlots_eq_setSlot acc pc.toNat op'
            have hszA' : acc'.slots.size = 16 * p.numSlots.toUInt32.toNat := by
              change (writeSlotRawSlots acc.slots (pc <<< 4).toNat op'.encodeSlot.1 op'.encodeSlot.2).size = _
              rw [writeSlotRawSlots_size]; exact hszA
            have hih := ih (pc + sp.toUInt32) acc' hszA'
              (by rcases hspB.1 with rfl | rfl <;> omega)
              (hacc' ▸ hhdr.setSlot pc.toNat op')
              (fun q hq => by
                rw [hacc', PackedIrProg.getSlot_setSlot_ne acc pc.toNat q op' (by rcases hspB.1 with rfl | rfl <;> omega)]
                exact htail q (by rcases hspB.1 with rfl | rfl <;> omega))
            rw [hpcSp] at hih
            rw [← hacc']
            exact hih
    · have hge : pc.toNat ≥ p.numSlots := by rw [UInt32.lt_iff_toNat_lt, hnVal] at hlt; omega
      simp [hlt, hge]

@[csimp] theorem runWithBarriers_eq_fast : @runWithBarriers = @runWithBarriersFast := by
  funext p barr
  cases p with
  | mk version cfg entryPc numSlots slots leaders rawText =>
    unfold runWithBarriers runWithBarriersFast
    dsimp only
    by_cases hsz : slots.size = 16 * numSlots
    · have hszB : (slots.size == 16 * numSlots) = true := beq_iff_eq.mpr hsz
      simp only [hsz, hszB, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
      by_cases hn : numSlots < 2 ^ 27
      · simp only [hn, ↓reduceDIte]
        have hnEq : numSlots.toUInt32.toNat = numSlots := by
          simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : numSlots < 2 ^ 32)]
        have hn32 : numSlots.toUInt32.toNat < 2 ^ 27 := by rw [hnEq]; exact hn
        have hsz32 : slots.size = 16 * numSlots.toUInt32.toNat := by rw [hnEq]; exact hsz
        let orig : PackedIrProg := ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩
        have h := quickMacroLoopFast_eq orig barr hsz hn hn32 numSlots 0 orig hsz32
          (by change numSlots - 0 ≤ numSlots; omega) (ProgHeaderEq.refl orig) (fun _ _ => rfl)
        exact h.symm
      · simp only [hn, ↓reduceDIte]
    · have hszB : (slots.size == 16 * numSlots) = false := beq_eq_false_iff_ne.mpr hsz
      simp only [hsz, hszB, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

end FastImpl

/-! ## 5. Loop Invariant & Structural Preservation (`ProgHeaderEq`, `OperandWf`, `Fresh`, `FrameOpOk`, `HeadsWf`) -/

/-- Structural invariant across `quickMacroLoop`. -/
structure QuickMacroOut (p : PackedIrProg) (barr : BitSet) (out : PackedIrProg) : Prop where
  hdr       : ProgHeaderEq out p
  emptyEq   : ∀ q, (out.getSlot q == .empty) = (p.getSlot q == .empty)
  slots     : ∀ q, out.getSlot q = p.getSlot q ∨
                ∃ sp, matchQuickMacro p barr q = some (out.getSlot q, sp) ∧
                  QuickRuleSpec p barr q (out.getSlot q) sp

private structure QuickLoopInv (p : PackedIrProg) (barr : BitSet) (curPc : Nat) (acc : PackedIrProg) : Prop where
  hdr     : ProgHeaderEq acc p
  emptyEq : ∀ q, (acc.getSlot q == .empty) = (p.getSlot q == .empty)
  tailEq  : ∀ q, curPc ≤ q → acc.getSlot q = p.getSlot q
  slots   : ∀ q < curPc, acc.getSlot q = p.getSlot q ∨
              ∃ sp, matchQuickMacro p barr q = some (acc.getSlot q, sp) ∧
                QuickRuleSpec p barr q (acc.getSlot q) sp

private theorem quickMacroLoop_inv (p : PackedIrProg) (barr : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) :
    ∀ rem pc acc, QuickLoopInv p barr pc acc →
      QuickMacroOut p barr (quickMacroLoop p barr rem pc acc)
  | 0, pc, acc, hinv => by
    unfold quickMacroLoop
    refine ⟨hinv.hdr, hinv.emptyEq, fun q => ?_⟩
    by_cases hlt : q < pc
    · exact hinv.slots q hlt
    · exact .inl (hinv.tailEq q (by omega))
  | rem + 1, pc, acc, hinv => by
    unfold quickMacroLoop
    by_cases hge : pc ≥ p.numSlots
    · simp only [hge, ↓reduceIte]
      refine ⟨hinv.hdr, hinv.emptyEq, fun q => ?_⟩
      by_cases hlt : q < pc
      · exact hinv.slots q hlt
      · exact .inl (hinv.tailEq q (by omega))
    · simp only [hge, ↓reduceIte]
      cases hm : matchQuickMacro p barr pc with
      | none =>
        exact quickMacroLoop_inv p barr hsz rem (pc + 1) acc {
          hdr := hinv.hdr, emptyEq := hinv.emptyEq
          tailEq := fun q hq => hinv.tailEq q (by omega)
          slots := fun q hq => by
            by_cases he : q = pc
            · subst he; exact .inl (hinv.tailEq q (Nat.le_refl _))
            · exact hinv.slots q (by omega)
        }
      | some v =>
        rcases v with ⟨op', sp⟩
        have hspec := matchQuickMacro_spec hm
        have hspPos : 1 ≤ sp := by rcases hspec.span_cases with rfl | rfl <;> omega
        have haccSz : acc.slots.size = 16 * p.numSlots := by rw [hinv.hdr.slotsSz_eq, hsz]
        have hself : (acc.setSlot pc op').getSlot pc = op' :=
          PackedIrProg.getSlot_setSlot_self acc pc op' (by omega) hspec.op_wf
        have hne : ∀ q, q ≠ pc → (acc.setSlot pc op').getSlot q = acc.getSlot q := fun q hq =>
          PackedIrProg.getSlot_setSlot_ne acc pc q op' (Ne.symm hq)
        exact quickMacroLoop_inv p barr hsz rem (pc + sp) (acc.setSlot pc op') {
          hdr := hinv.hdr.setSlot pc op'
          emptyEq := fun q => by
            by_cases he : q = pc
            · subst q
              have he0 : (p.getSlot pc == .empty) = false := by
                simpa using (hspec.orig_unit 0 (by omega)).2.2.2
              rw [hself, hspec.op_ne_emp, he0]
            · rw [hne q he]; exact hinv.emptyEq q
          tailEq := fun q hq => by rw [hne q (by omega)]; exact hinv.tailEq q (by omega)
          slots := fun q hq => by
            by_cases hlt : q < pc
            · rw [hne q (by omega)]; exact hinv.slots q hlt
            · by_cases he : q = pc
              · subst he; rw [hself]; exact .inr ⟨sp, hm, hspec⟩
              · rw [hne q (by omega)]; exact .inl (hinv.tailEq q (by omega))
        }

theorem runWithBarriers_out (p : PackedIrProg) (barr : BitSet) :
    QuickMacroOut p barr (runWithBarriers p barr) := by
  unfold runWithBarriers
  by_cases hszB : (p.slots.size == 16 * p.numSlots) = true
  · rw [ite_eq_left hszB]
    exact quickMacroLoop_inv p barr (beq_iff_eq.mp hszB) p.numSlots 0 p {
      hdr := ProgHeaderEq.refl p
      emptyEq := fun _ => rfl
      tailEq := fun _ _ => rfl
      slots := fun _ h => absurd h (Nat.not_lt_zero _)
    }
  · rw [ite_eq_right hszB]
    exact ⟨ProgHeaderEq.refl p, fun _ => rfl, fun _ => .inl rfl⟩

theorem runWithBarriers_hdr (p : PackedIrProg) (barr : BitSet) :
    ProgHeaderEq (runWithBarriers p barr) p :=
  (runWithBarriers_out p barr).hdr

theorem runWithBarriers_numSlots_eq (p : PackedIrProg) (barr : BitSet) :
    (runWithBarriers p barr).numSlots = p.numSlots :=
  (runWithBarriers_hdr p barr).numSlots_eq

theorem runWithBarriers_operandWf (p : PackedIrProg) (barr : BitSet) (h : OperandWf p) :
    OperandWf (runWithBarriers p barr) := by
  have hout := runWithBarriers_out p barr
  intro q hq
  rw [hout.hdr.version_eq, hout.hdr.numSlots_eq]
  have hq0 : q < p.numSlots := hout.hdr.numSlots_eq ▸ hq
  rcases hout.slots q with he | ⟨_, _, hspec⟩
  · rw [he]; exact h q hq0
  · exact hspec.op_ok

theorem runWithBarriers_fresh (p : PackedIrProg) (barr : BitSet) (h : Fresh p) :
    Fresh (runWithBarriers p barr) := by
  have hout := runWithBarriers_out p barr
  intro q hq
  have hq0 : q < p.numSlots := hout.hdr.numSlots_eq ▸ hq
  rcases hout.slots q with he | ⟨_, _, hspec⟩
  · rw [he]; exact h q hq0
  · exact hspec.op_fresh

theorem runWithBarriers_frameOps (p : PackedIrProg) (barr : BitSet) (q : Nat)
    (h : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((runWithBarriers p barr).getSlot q) := by
  have hout := runWithBarriers_out p barr
  rcases hout.slots q with he | ⟨_, _, hspec⟩
  · rw [he]; exact h
  · exact FrameOpOk.of_not_frameOp hspec.op_notFr

private theorem strides_unit_qm {p : PackedIrProg} {a : Nat} :
    ∀ {n : Nat}, (∀ j < n, (p.getSlot (a + j)).slotStride = 1) → Strides p a (a + n)
  | 0, _ => .refl _
  | n + 1, h => by
    have := (strides_unit_qm (n := n) fun j hj => h j (by omega)).snoc
    rwa [h n (by omega)] at this

theorem runWithBarriers_down (p : PackedIrProg) (barr : BitSet) :
    ∀ {a b : Nat}, Strides (runWithBarriers p barr) a b → Strides p 0 a → Strides p 0 b := by
  have hout := runWithBarriers_out p barr
  intro a b h
  induction h with
  | refl => exact id
  | @step a b _ ih =>
    intro ha
    refine ih ?_
    rcases hout.slots a with he | ⟨sp, _, hspec⟩
    · rw [he]; exact ha.snoc
    · rw [hspec.op_stride]
      exact ha.trans (strides_unit_qm fun j hj => (hspec.orig_unit j hj).1)

/-- **`HeadsWf` preservation without CFG or `ExactFlow` (`runWithBarriers_heads`):**
    Because every interior slot of every fused span has `isLeader = false` AND `barr.test = false`,
    no entry, leader, or direct branch/call target can ever fall inside a fused span. -/
theorem runWithBarriers_heads (p : PackedIrProg) (barr : BitSet)
    (hb : BarriersOk p barr) (hwf : PackedIrWf p) (F : HeadsWf p) :
    HeadsWf (runWithBarriers p barr) := by
  have hout := runWithBarriers_out p barr
  let out := runWithBarriers p barr
  have down : ∀ {a b}, Strides out a b → Strides p 0 a → Strides p 0 b := runWithBarriers_down p barr
  have cover : ∀ {i}, Strides p 0 i → ∀ m a, Strides out 0 a → a ≤ i → i - a ≤ m →
      Strides out 0 i ∨
      ∃ a sp, Strides out 0 a ∧ a < i ∧ i < a + sp ∧
        QuickRuleSpec p barr a (out.getSlot a) sp := by
    intro i hi m
    induction m with
    | zero => intro a ha h1 h2; obtain rfl : a = i := (by omega); exact .inl ha
    | succ m ih =>
      intro a ha h1 h2
      by_cases e : a = i
      · subst e; exact .inl ha
      by_cases h3 : a + (out.getSlot a).slotStride ≤ i
      · have := (out.getSlot a).slotStride_pos
        exact ih _ ha.snoc h3 (by omega)
      · rcases hout.slots a with he | ⟨sp, _, hspec⟩
        · rw [he] at h3
          exact ((down ha (.refl _)).not_inside hi (by omega) (by omega)).elim
        · rw [hspec.op_stride] at h3
          exact .inr ⟨a, sp, ha, by omega, by omega, hspec⟩
  have up_of_bar : ∀ {i}, Strides p 0 i → (p.isLeader i = true ∨ barr.test i = true) → Strides out 0 i := by
    intro i hi hmark
    refine (cover hi i 0 (.refl _) (Nat.zero_le _) (by omega)).resolve_right ?_
    rintro ⟨a, sp, _, h1, h2, hspec⟩
    have ⟨hl, hb'⟩ := hspec.interior (i - a) (by omega) (by omega)
    rw [show a + (i - a) = i by omega] at hl hb'
    rcases hmark with h | h
    · rw [hl] at h; cases h
    · rw [hb'] at h; cases h
  refine .of_edges (by rw [hout.hdr.numSlots_eq, hout.hdr.leaders_eq]; exact F.bits)
    (fun _ => by rw [hout.hdr.entryPc_eq]; exact up_of_bar (F.entry hwf.entryLt) (.inr (hb.entry hwf.entryLt)))
    (fun i hi hl => by
      rw [hout.hdr.numSlots_eq] at hi
      rw [hout.hdr.isLeader_eq] at hl
      exact up_of_bar (F.leader hi hl) (.inl hl))
    (fun q i hq hlt ht hm hi => ?_)
  rw [hout.hdr.numSlots_eq] at hlt hi
  rcases hout.slots q with he | ⟨_, _, hspec⟩
  · have hm' : i ∈ starts p q (p.getSlot q) := by
      rw [he] at hm
      generalize p.getSlot q = op at hm ⊢
      cases op with
      | callImm tgt =>
        unfold starts at hm ⊢
        dsimp only at hm ⊢
        rwa [hout.emptyEq tgt.toNat] at hm
      | _ => exact hm
    have hq' : Strides out 0 (q + (p.getSlot q).slotStride) := by
      have := hq.snoc; rwa [he] at this
    rw [he] at ht
    have pq := down hq (.refl _)
    have hland := F.lands pq hlt ht hm' hi
    cases hop : p.getSlot q with
    | ja off =>
      rw [hop] at hm'
      rcases List.mem_singleton.mp hm' with rfl
      exact up_of_bar hland (.inr (hb.ja q hlt off hop hi))
    | jcc64Imm c d off imm =>
      rw [hop] at hm'
      rcases List.mem_cons.mp hm' with rfl | hm''
      · exact up_of_bar hland (.inr (hb.jcc64I q hlt c d off imm hop hi))
      · rcases List.mem_singleton.mp hm'' with rfl
        rw [hop] at hq'; exact hq'
    | jcc64Reg c d s off =>
      rw [hop] at hm'
      rcases List.mem_cons.mp hm' with rfl | hm''
      · exact up_of_bar hland (.inr (hb.jcc64R q hlt c d s off hop hi))
      · rcases List.mem_singleton.mp hm'' with rfl
        rw [hop] at hq'; exact hq'
    | jcc32Imm c d off imm =>
      rw [hop] at hm'
      rcases List.mem_cons.mp hm' with rfl | hm''
      · exact up_of_bar hland (.inr (hb.jcc32I q hlt c d off imm hop hi))
      · rcases List.mem_singleton.mp hm'' with rfl
        rw [hop] at hq'; exact hq'
    | jcc32Reg c d s off =>
      rw [hop] at hm'
      rcases List.mem_cons.mp hm' with rfl | hm''
      · exact up_of_bar hland (.inr (hb.jcc32R q hlt c d s off hop hi))
      · rcases List.mem_singleton.mp hm'' with rfl
        rw [hop] at hq'; exact hq'
    | callImm tgt =>
      rw [hop] at hm'
      unfold starts at hm'
      by_cases hemp : (p.getSlot tgt.toNat == .empty) = true
      · simp only [hemp, ↓reduceIte] at hm'
        rcases List.mem_singleton.mp hm' with rfl
        rw [hop] at hq'; exact hq'
      · simp only [hemp, ↓reduceIte] at hm'
        rcases List.mem_cons.mp hm' with rfl | hm''
        · exact up_of_bar hland (.inr (hb.callImm q hlt tgt hop hi))
        · rcases List.mem_singleton.mp hm'' with rfl
          rw [hop] at hq'; exact hq'
    | callSyscall _ =>
      rw [hop] at hm'
      rcases List.mem_singleton.mp hm' with rfl
      rw [hop] at hq'; exact hq'
    | fusedCmpBranch b1 b2 op c d s o i1 i2 =>
      rw [hop] at hm'
      have hf := hb.fused q hlt b1 b2 op c d s o i1 i2 hop
      rcases List.mem_cons.mp hm' with rfl | hm''
      · exact up_of_bar hland (.inr (hf.1 hi))
      · rcases List.mem_singleton.mp hm'' with rfl
        exact up_of_bar hland (.inr (hf.2 hi))
    | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
      exact absurd hop (hb.noMacro q hlt k sp ct ca r0 r1 r2 r3 a0 a1)
    | callReg _ | exit => rw [hop] at hm'; cases hm'
    | _ => rw [hop] at ht; cases ht
  · rw [hspec.op_notTerm] at ht; cases ht

/-! ## 6. Operational Semantics Soundness (`OutcomeObsEq` AND Exact Non-OOC Halt Equality) -/

private theorem cu_not_le_zero_sub1 {cu : Int64} (h : (1 : Int) < cu.toInt) : ¬ (cu - 1) ≤ 0 := by
  have hc_lt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  have h1 : (cu - 1).toInt = cu.toInt - 1 := by
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  intro hle
  have := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := rfl
  omega

private theorem cu_not_le_zero_sub2 {cu : Int64} (h : (2 : Int) < cu.toInt) : ¬ (cu - Int64.ofInt 2) ≤ 0 := by
  have hc_lt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  have h2 : (cu - Int64.ofInt 2).toInt = cu.toInt - 2 := by
    rw [Int64.toInt_sub, show (Int64.ofInt 2).toInt = 2 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  intro hle
  have := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := rfl
  omega

private theorem stepPackedIr_of_hot {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    (hcu : ¬ s.vm.cu ≤ 0) (hpc : s.vm.pc < p.numSlots) (hcold : s.coldMidBlock = false) :
    stepPackedIr p sys s = stepOpView p sys (p.getSlot s.vm.pc) s false := by
  cases s with
  | mk vm w0 w1 cold =>
    simp only at hcu hpc hcold ⊢
    subst hcold
    unfold stepPackedIr
    have hge : ¬ vm.pc ≥ p.numSlots := by omega
    simp [hcu, hge]

/-- Unified relation on `StepOutcome`:
    - `OutcomeObsEq o1 o2` ALWAYS holds (including `.outOfCompute`!), AND
    - for EVERY `c ≠ .outOfCompute`, `o2 = .halt c v → o1 = .halt c v` (EXACT `VmState` equality!). -/
def QuickOutcomeRel (o1 o2 : StepOutcome) : Prop :=
  OutcomeObsEq o1 o2 ∧ ∀ c v, c ≠ .outOfCompute → o2 = .halt c v → o1 = .halt c v

private theorem quickOutcomeRel_refl (o : StepOutcome) : QuickOutcomeRel o o :=
  ⟨OutcomeObsEq.refl o, fun _ _ _ h => h⟩

private theorem quickOutcomeRel_ooc {v1 v2 : VmState}
    (hobs : VmObsEq v1 v2) : QuickOutcomeRel (.halt .outOfCompute v1) (.halt .outOfCompute v2) :=
  ⟨⟨rfl, hobs.1, hobs.2.1, hobs.2.2.1, hobs.2.2.2, fun h => by cases h⟩,
   fun _ _ hne h => by cases h; exact absurd rfl hne⟩

/-- **Unified Lockstep Soundness (`runWithBarriers_runState_rel`):**
    Simultaneously proves `OutcomeObsEq` (for `VerifiedPackedPass`) and exact `VmState` halt
    equality for every `c ≠ .outOfCompute` (for `FaultQuick` / `FaultObsProved`), using literal
    state equality `s2 = s1` with ZERO liveness analysis. -/
theorem runWithBarriers_runState_rel (p : PackedIrProg) (barr : BitSet)
    (hnoMacro : ∀ q < p.numSlots,
      ∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) :
    ∀ (fuel : Nat) (s : PackedIrState), RegsWf s.vm →
      QuickOutcomeRel (packedSemantics.runState (runWithBarriers p barr) sys fuel s)
                      (packedSemantics.runState p sys fuel s) := by
  have hout := runWithBarriers_out p barr
  let p' := runWithBarriers p barr
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s hwf
    cases fuel with
    | zero => simp only [PackedSemantics.runState]; exact quickOutcomeRel_refl _
    | succ f =>
      by_cases hbd : s.vm.cu ≤ 0 ∨ s.vm.pc ≥ p.numSlots ∨ (s.coldMidBlock && !p.isLeader s.vm.pc) = true
      · have hstepEq : stepPackedIr p' sys s = stepPackedIr p sys s := by
          unfold stepPackedIr
          rw [hout.hdr.numSlots_eq, hout.hdr.isLeader_eq, hout.emptyEq, hout.hdr.version_eq, hout.hdr.rawText_eq]
          rcases hbd with hcu | hpcGe | hcold
          · simp [hcu]
          · split; · rfl
            simp [hpcGe]
          · split; · rfl
            split; · rfl
            simp only [hcold, ↓reduceIte]
            split; · rfl
            cases decodeAtWithMode p.version p.rawText s.vm.pc p.version.staticSyscalls with
            | error _ => rfl
            | ok insn =>
              exact stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) s true hout.hdr hout.emptyEq
                (fun ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ => by cases insn <;> cases hm)
        rw [PackedSemantics.runState, PackedSemantics.runState]
        dsimp only [packedSemantics]; rw [hstepEq]
        cases hres : stepPackedIr p sys s with
        | halt c v => exact quickOutcomeRel_refl _
        | haltSpan e c v sv => exact quickOutcomeRel_refl _
        | cont s' =>
          have hwf' : RegsWf s'.vm := by
            unfold stepPackedIr at hres
            split at hres; · cases hres
            split at hres; · cases hres
            split at hres
            · split at hres; · cases hres
              cases hd : decodeAtWithMode p.version p.rawText s.vm.pc p.version.staticSyscalls with
              | error _ => rw [hd] at hres; cases hres
              | ok insn =>
                rw [hd] at hres
                exact (stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) true hwf).1 hres
            · exact (stepOpView_preserves_regsWf p sys hsys (p.getSlot s.vm.pc) false (st := { s with coldMidBlock := false }) hwf).1 hres
          exact ih f (by omega) s' hwf'
        | contSpan e s' sv =>
          dsimp only
          split
          · have hwf' : RegsWf s'.vm := by
              unfold stepPackedIr at hres
              split at hres; · cases hres
              split at hres; · cases hres
              split at hres
              · split at hres; · cases hres
                cases hd : decodeAtWithMode p.version p.rawText s.vm.pc p.version.staticSyscalls with
                | error _ => rw [hd] at hres; cases hres
                | ok insn =>
                  rw [hd] at hres
                  exact (stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) true hwf).2 e sv hres
              · exact (stepOpView_preserves_regsWf p sys hsys (p.getSlot s.vm.pc) false (st := { s with coldMidBlock := false }) hwf).2 e sv hres
            exact ih (f - e) (by omega) s' hwf'
          · exact quickOutcomeRel_refl _
      · have hcu : ¬ s.vm.cu ≤ 0 := fun h => hbd (.inl h)
        have hpc : s.vm.pc < p.numSlots := by have : ¬ s.vm.pc ≥ p.numSlots := fun h => hbd (.inr (.inl h)); omega
        have hcold : ¬ (s.coldMidBlock && !p.isLeader s.vm.pc) = true := fun h => hbd (.inr (.inr h))
        have hcuGt : 0 < s.vm.cu.toInt := by
          have : ¬ s.vm.cu.toInt ≤ 0 := fun h => hcu (Int64.le_iff_toInt_le.mpr h); omega
        let s0 : PackedIrState := { s with coldMidBlock := false }
        have hstepP : stepPackedIr p sys s = stepOpView p sys (p.getSlot s.vm.pc) s0 false := by
          unfold stepPackedIr
          have hge : ¬ s.vm.pc ≥ p.numSlots := by omega
          simp [hcu, hge, hcold, s0]
        have hstepP' : stepPackedIr p' sys s = stepOpView p' sys (p'.getSlot s.vm.pc) s0 false := by
          unfold stepPackedIr
          rw [hout.hdr.numSlots_eq, hout.hdr.isLeader_eq]
          have hge : ¬ s.vm.pc ≥ p.numSlots := by omega
          simp [hcu, hge, hcold, s0]
        rcases hout.slots s.vm.pc with hsame | ⟨sp, _, hspec⟩
        · have hstepEq : stepPackedIr p' sys s = stepPackedIr p sys s := by
            rw [hstepP', hstepP, hsame]
            exact stepOpView_congr_prog p' p sys (p.getSlot s.vm.pc) s0 false hout.hdr hout.emptyEq
              (fun ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, hm⟩ =>
                absurd hm (hnoMacro s.vm.pc hpc k sp ct ca r0 r1 r2 r3 a0 a1))
          rw [PackedSemantics.runState, PackedSemantics.runState]
          dsimp only [packedSemantics]; rw [hstepEq]
          cases hres : stepPackedIr p sys s with
          | halt c v => exact quickOutcomeRel_refl _
          | haltSpan e c v sv => exact quickOutcomeRel_refl _
          | cont s' =>
            rw [hstepP] at hres
            exact ih f (by omega) s' ((stepOpView_preserves_regsWf p sys hsys (p.getSlot s.vm.pc) false (st := s0) hwf).1 hres)
          | contSpan e s' sv =>
            dsimp only
            split
            · rw [hstepP] at hres
              exact ih (f - e) (by omega) s' ((stepOpView_preserves_regsWf p sys hsys (p.getSlot s.vm.pc) false (st := s0) hwf).2 e sv hres)
            · exact quickOutcomeRel_refl _
        · -- Fused straight-line macro of span 2 or 3!
          have hbound := hspec.bound
          have hs0cu : s0.vm.cu.toInt = s.vm.cu.toInt := rfl
          obtain ⟨dst, valFn, _, hstepMacro, hstepOrig2, hstepOrig3⟩ := hspec.step
          rw [hstepMacro p' sys s0 rfl] at hstepP'
          rcases hspec.span_cases with rfl | rfl
          · -- 2-slot macro
            have hof2 : Int64.ofInt ((2 : Nat) : Int) = Int64.ofInt 2 := rfl
            rw [hof2] at hstepP'
            obtain ⟨v1, ho1, ho2⟩ := hstepOrig2 rfl sys s0 hwf rfl rfl
            let s1 := { s0 with vm := { s0.vm with cu := s0.vm.cu - 1 } }.setReg dst v1 (s.vm.pc + 1)
            let s2 := { s0 with vm := { s0.vm with cu := s0.vm.cu - Int64.ofInt 2 } }.setReg dst (valFn s0.vm) (s.vm.pc + 2)
            have hrunP1 : packedSemantics.runState p sys (f + 1) s = packedSemantics.runState p sys f s1 := by
              rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstepP, ho1]
            rw [hrunP1]
            generalize hR : packedSemantics.runState p sys f s1 = rhs
            rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstepP']; subst hR
            unfold stepMacroFixed stepMacroCond; dsimp only
            rw [show Nat.max 1 2 = 2 from rfl]
            by_cases hlt2 : s0.vm.cu.toInt < ((2 : Nat) : Int)
            · have hk1 : s0.vm.cu.toInt.toNat = 1 := by omega
              have hcuZ : s1.vm.cu = 0 := int64_sub_zero_of_eq s.vm.cu 1 (by omega)
              simp only [hlt2, hk1, show (1 : Nat) ≤ 1 by omega, ↓reduceIte]
              cases f with
              | zero =>
                rw [PackedSemantics.runState]
                exact quickOutcomeRel_ooc ⟨rfl, hcuZ.symm, rfl, rfl⟩
              | succ f' =>
                rw [runState_cu_le_zero p sys s1 (by rw [hcuZ]; decide)]
                exact quickOutcomeRel_ooc ⟨rfl, hcuZ.symm, rfl, rfl⟩
            · simp only [hlt2, show ¬ (2 ≤ 1) by omega, show 2 - 1 = 1 from rfl, ↓reduceIte]
              cases f with
              | zero =>
                simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte]
                rw [PackedSemantics.runState]
                exact quickOutcomeRel_ooc ⟨rfl, rfl, rfl, rfl⟩
              | succ f' =>
                have hge1 : 1 ≤ f' + 1 := by omega
                simp only [hge1, ↓reduceIte, show f' + 1 - 1 = f' by omega]
                have hstep1 : stepPackedIr p sys s1 = .cont s2 := by
                  have hs1cu : ¬ s1.vm.cu ≤ 0 := cu_not_le_zero_sub1 (cu := s.vm.cu) (by omega)
                  have hs1pc : s1.vm.pc < p.numSlots := by change s.vm.pc + 1 < p.numSlots; omega
                  rw [stepPackedIr_of_hot hs1cu hs1pc rfl]; exact ho2
                have hrunP2 : packedSemantics.runState p sys (f' + 1) s1 = packedSemantics.runState p sys f' s2 := by
                  rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstep1]
                rw [hrunP2]
                change QuickOutcomeRel (packedSemantics.runState p' sys f' s2) (packedSemantics.runState p sys f' s2)
                exact ih f' (by omega) s2 (setReg_preserves_regsWf _ _ _ hwf)
          · -- 3-slot macro
            have hof3 : Int64.ofInt ((3 : Nat) : Int) = Int64.ofInt 3 := rfl
            rw [hof3] at hstepP'
            obtain ⟨v1, v2, ho1, ho2, ho3⟩ := hstepOrig3 rfl sys s0 hwf rfl rfl
            let s1 := { s0 with vm := { s0.vm with cu := s0.vm.cu - 1 } }.setReg dst v1 (s.vm.pc + 1)
            let s2 := { s0 with vm := { s0.vm with cu := s0.vm.cu - Int64.ofInt 2 } }.setReg dst v2 (s.vm.pc + 2)
            let s3 := { s0 with vm := { s0.vm with cu := s0.vm.cu - Int64.ofInt 3 } }.setReg dst (valFn s0.vm) (s.vm.pc + 3)
            have hrunP1 : packedSemantics.runState p sys (f + 1) s = packedSemantics.runState p sys f s1 := by
              rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstepP, ho1]
            rw [hrunP1]
            generalize hR : packedSemantics.runState p sys f s1 = rhs
            rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstepP']; subst hR
            unfold stepMacroFixed stepMacroCond; dsimp only
            rw [show Nat.max 1 3 = 3 from rfl]
            by_cases hlt3 : s0.vm.cu.toInt < ((3 : Nat) : Int)
            · simp only [hlt3, ↓reduceIte]
              by_cases hcu1 : s0.vm.cu.toInt = 1
              · have hk1 : s0.vm.cu.toInt.toNat = 1 := by omega
                have hcuZ : s1.vm.cu = 0 := int64_sub_zero_of_eq s.vm.cu 1 (by omega)
                simp only [hk1, show (1 : Nat) ≤ 1 by omega, ↓reduceIte]
                cases f with
                | zero => rw [PackedSemantics.runState]; exact quickOutcomeRel_ooc ⟨rfl, hcuZ.symm, rfl, rfl⟩
                | succ f' =>
                  rw [runState_cu_le_zero p sys s1 (by rw [hcuZ]; decide)]
                  exact quickOutcomeRel_ooc ⟨rfl, hcuZ.symm, rfl, rfl⟩
              · have hcu2 : s0.vm.cu.toInt = 2 := by omega
                have hk2 : s0.vm.cu.toInt.toNat = 2 := by omega
                have hcuZ2 : s2.vm.cu = 0 := int64_sub_zero_of_eq s.vm.cu 2 (by omega)
                simp only [hk2, show ¬ ((2 : Nat) ≤ 1) by omega, show 2 - 1 = 1 from rfl, ↓reduceIte]
                cases f with
                | zero =>
                  simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte]
                  rw [PackedSemantics.runState]
                  exact quickOutcomeRel_ooc ⟨rfl, rfl, rfl, rfl⟩
                | succ f' =>
                  simp only [show 1 ≤ f' + 1 by omega, ↓reduceIte]
                  have hstep1 : stepPackedIr p sys s1 = .cont s2 := by
                    have hs1cu : ¬ s1.vm.cu ≤ 0 := cu_not_le_zero_sub1 (cu := s.vm.cu) (by omega)
                    have hs1pc : s1.vm.pc < p.numSlots := by change s.vm.pc + 1 < p.numSlots; omega
                    rw [stepPackedIr_of_hot hs1cu hs1pc rfl]; exact ho2
                  have hrunP2 : packedSemantics.runState p sys (f' + 1) s1 = packedSemantics.runState p sys f' s2 := by
                    rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstep1]
                  rw [hrunP2]
                  cases f' with
                  | zero => rw [PackedSemantics.runState]; exact quickOutcomeRel_ooc ⟨rfl, hcuZ2.symm, rfl, rfl⟩
                  | succ f'' =>
                    rw [runState_cu_le_zero p sys s2 (by rw [hcuZ2]; decide)]
                    exact quickOutcomeRel_ooc ⟨rfl, hcuZ2.symm, rfl, rfl⟩
            · simp only [hlt3, show ¬ (3 ≤ 1) by omega, show 3 - 1 = 2 from rfl, ↓reduceIte]
              cases f with
              | zero =>
                simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte]
                rw [PackedSemantics.runState]
                exact quickOutcomeRel_ooc ⟨rfl, rfl, rfl, rfl⟩
              | succ f' =>
                have hstep1 : stepPackedIr p sys s1 = .cont s2 := by
                  have hs1cu : ¬ s1.vm.cu ≤ 0 := cu_not_le_zero_sub1 (cu := s.vm.cu) (by omega)
                  have hs1pc : s1.vm.pc < p.numSlots := by change s.vm.pc + 1 < p.numSlots; omega
                  rw [stepPackedIr_of_hot hs1cu hs1pc rfl]; exact ho2
                have hrunP2 : packedSemantics.runState p sys (f' + 1) s1 = packedSemantics.runState p sys f' s2 := by
                  rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstep1]
                rw [hrunP2]
                cases f' with
                | zero =>
                  simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
                  rw [PackedSemantics.runState]
                  exact quickOutcomeRel_ooc ⟨rfl, rfl, rfl, rfl⟩
                | succ f'' =>
                  simp only [show 2 ≤ f'' + 2 by omega, ↓reduceIte, show f'' + 2 - 2 = f'' by omega]
                  have hstep2 : stepPackedIr p sys s2 = .cont s3 := by
                    have hs2cu : ¬ s2.vm.cu ≤ 0 := cu_not_le_zero_sub2 (cu := s.vm.cu) (by omega)
                    have hs2pc : s2.vm.pc < p.numSlots := by change s.vm.pc + 2 < p.numSlots; omega
                    rw [stepPackedIr_of_hot hs2cu hs2pc rfl]; exact ho3
                  have hrunP3 : packedSemantics.runState p sys (f'' + 1) s2 = packedSemantics.runState p sys f'' s3 := by
                    rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstep2]
                  rw [hrunP3]
                  change QuickOutcomeRel (packedSemantics.runState p' sys f'' s3) (packedSemantics.runState p sys f'' s3)
                  exact ih f'' (by omega) s3 (setReg_preserves_regsWf _ _ _ hwf)

theorem runWithBarriers_sound (p : PackedIrProg) (barr : BitSet)
    (hnoMacro : ∀ q < p.numSlots,
      ∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState)
    (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel (runWithBarriers p barr) sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) :=
  (runWithBarriers_runState_rel p barr hnoMacro sys hsys fuel { vm := vm } hentry.regsWf).1

theorem runWithBarriers_exact_halt (p : PackedIrProg) (barr : BitSet)
    (hnoMacro : ∀ q < p.numSlots,
      ∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (fuel : Nat) (vm v : VmState)
    (c : ExitCode) (hc : c ≠ .outOfCompute) (hentry : EntryState p vm)
    (hr : packedSemantics.runFuel p sys fuel vm = .halt c v) :
    packedSemantics.runFuel (runWithBarriers p barr) sys fuel vm = .halt c v :=
  (runWithBarriers_runState_rel p barr hnoMacro sys hsys fuel { vm := vm } hentry.regsWf).2 c v hc hr

/-! ## 7. Axiom-Purity Gates -/

#trjitt_verify_axioms maskWidthU32_spec
#trjitt_verify_axioms matchQuickMacro_spec
#trjitt_verify_axioms runWithBarriers_eq_fast
#trjitt_verify_axioms runWithBarriers_hdr
#trjitt_verify_axioms runWithBarriers_operandWf
#trjitt_verify_axioms runWithBarriers_fresh
#trjitt_verify_axioms runWithBarriers_frameOps
#trjitt_verify_axioms runWithBarriers_heads
#trjitt_verify_axioms runWithBarriers_sound
#trjitt_verify_axioms runWithBarriers_exact_halt

end Trjitt.Ir.QuickMacroFusion
