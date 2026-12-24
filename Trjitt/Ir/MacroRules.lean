import Trjitt.Backend.Reach
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.MacroLiveness
import Trjitt.Ir.FastLiveness
import Trjitt.Ir.SymbolicMacroRule
import Trjitt.Backend.BitVecBridges

/-!
# Verified Single-Pass Macro & Branch Fusion Rules (`Trjitt.Ir.MacroRules`)

Implements the **12 `MacroKind`s of fixed cost + `.fusedCmpBranch`** (13 rules, all multi-form variants) using
McBride–McKinna certified views (`guardP`, `orElseCert`, `CertifiedSpanRule`) and the universal
symbolic-execution & span-simulation combinators from `Trjitt.Ir.SymbolicMacroRule`:

- **Zero boolean re-inversion**, **zero `MatchWitness` boilerplate**, **zero runtime validators**,
  **zero `sorry`**, **zero custom axioms**, **zero `bv_decide`**, **zero `native_decide`**,
  **zero `Array (Option ...)`**, and **zero tactic-generated `And.casesOn`/`Eq.ndrec` in runtime code**.
- Reuses `Trjitt.Ir.FastLiveness` (`@[csimp]` sparse-worklist liveness on `computeVerifiedLiveness`).
- Exports `macroAndBranchFusionPass`, gated by `#trjitt_verify_axioms` and concrete non-vacuity proofs.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. Certified Mini-Views, Symbolic Step Builders, & BitVec/UInt64 Algebra -/

section Helpers

/-- 0-step symbolic execution terminator. -/
private theorem symDone {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {cur j : Nat} {rf : Reg → UInt64} :
    SymExec p1 ooc w cur j 0 cur rf rf := ⟨rfl, rfl⟩

/-- 1-step symbolic `.alu64Reg`. -/
private theorem symAlu64Reg {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {aop : AluOp} {dst src : Reg} {v : UInt64} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .alu64Reg aop dst src)
    (hv : evalAlu64 p1.version aop false (rf dst) (rf src) = some v)
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hdst : dst.toNat < 10) (hw : w dst)
    (hrest : SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf dst v) rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin :=
  ⟨hlt, hne, cur + 1, rfSet rf dst v, some dst, false,
    (by unfold stepPureSym; rw [hop]; simp only [hv, Option.map_some]),
    fun h => hooc (Nat.pos_of_ne_zero h),
    fun r hr => (by injection hr with e; subst e; exact ⟨hdst, hw⟩), hrest⟩

/-- 1-step symbolic `.alu64Imm`. -/
private theorem symAlu64Imm {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {aop : AluOp} {dst : Reg} {imm : Int32} {v : UInt64} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .alu64Imm aop dst imm)
    (hv : evalAlu64 p1.version aop true (rf dst) (sext32To64 imm) = some v)
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hdst : dst.toNat < 10) (hw : w dst)
    (hrest : SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf dst v) rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin :=
  ⟨hlt, hne, cur + 1, rfSet rf dst v, some dst, false,
    (by unfold stepPureSym; rw [hop]; simp only [hv, Option.map_some]),
    fun h => hooc (Nat.pos_of_ne_zero h),
    fun r hr => (by injection hr with e; subst e; exact ⟨hdst, hw⟩), hrest⟩

/-- 1-step symbolic `.alu32Reg`. -/
private theorem symAlu32Reg {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {aop : AluOp} {dst src : Reg} {v : UInt64} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .alu32Reg aop dst src)
    (hv : evalAlu32 p1.version aop false (rf dst) (rf src) = some v)
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hdst : dst.toNat < 10) (hw : w dst)
    (hrest : SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf dst v) rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin :=
  ⟨hlt, hne, cur + 1, rfSet rf dst v, some dst, false,
    (by unfold stepPureSym; rw [hop]; simp only [hv, Option.map_some]),
    fun h => hooc (Nat.pos_of_ne_zero h),
    fun r hr => (by injection hr with e; subst e; exact ⟨hdst, hw⟩), hrest⟩

/-- 1-step symbolic `.alu32Imm`. -/
private theorem symAlu32Imm {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {aop : AluOp} {dst : Reg} {imm : Int32} {v : UInt64} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .alu32Imm aop dst imm)
    (hv : evalAlu32 p1.version aop true (rf dst) (sext32To64 imm) = some v)
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hdst : dst.toNat < 10) (hw : w dst)
    (hrest : SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf dst v) rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin :=
  ⟨hlt, hne, cur + 1, rfSet rf dst v, some dst, false,
    (by unfold stepPureSym; rw [hop]; simp only [hv, Option.map_some]),
    fun h => hooc (Nat.pos_of_ne_zero h),
    fun r hr => (by injection hr with e; subst e; exact ⟨hdst, hw⟩), hrest⟩

/-- Existential-chaining wrapper for 1-step symbolic `.alu32Imm`. -/
private theorem symAlu32ImmEx {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {aop : AluOp} {dst : Reg} {imm : Int32} {v : UInt64} {rf : Reg → UInt64}
    {P : (Reg → UInt64) → Prop}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .alu32Imm aop dst imm)
    (hv : evalAlu32 p1.version aop true (rf dst) (sext32To64 imm) = some v)
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hdst : dst.toNat < 10) (hw : w dst)
    (hrest : ∃ rfFin, SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf dst v) rfFin ∧ P rfFin)
    (hne : cur ≠ endPc := by omega) :
    ∃ rfFin, SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin ∧ P rfFin := by
  obtain ⟨rfFin, hS, hP⟩ := hrest
  exact ⟨rfFin, symAlu32Imm hlt hop hv hooc hdst hw hS hne, hP⟩

/-- 1-step symbolic `.ja`. -/
private theorem symJa {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur tgt : Nat} {off : Int16} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .ja off)
    (htgt : jumpTargetPc cur off = tgt)
    (hooc : 0 < rem → tgt = ooc (j + 1))
    (hrest : SymExec p1 ooc w endPc (j + 1) rem tgt rf rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin :=
  ⟨hlt, hne, tgt, rf, none, true,
    (by unfold stepPureSym; rw [hop]; dsimp only; rw [htgt]),
    fun h => hooc (Nat.pos_of_ne_zero h), fun _ h => (by cases h), hrest⟩

/-- 1-step symbolic `.jcc64Reg`. -/
private theorem symJcc64Reg {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur nextPc : Nat} {cond : JmpCond} {lhs rhs : Reg} {off : Int16} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .jcc64Reg cond lhs rhs off)
    (hnp : (if evalJcc64 cond (rf lhs) (rf rhs) then jumpTargetPc cur off else cur + 1) = nextPc)
    (hooc : 0 < rem → nextPc = ooc (j + 1))
    (hrest : SymExec p1 ooc w endPc (j + 1) rem nextPc rf rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin :=
  ⟨hlt, hne, nextPc, rf, none, true,
    (by unfold stepPureSym; rw [hop]; dsimp only; rw [hnp]),
    fun h => hooc (Nat.pos_of_ne_zero h), fun _ h => (by cases h), hrest⟩

/-- 1-step symbolic `.jcc64Imm`. -/
private theorem symJcc64Imm {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur nextPc : Nat} {cond : JmpCond} {lhs : Reg} {off : Int16} {imm : Int32} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots) (hop : p1.getSlot cur = .jcc64Imm cond lhs off imm)
    (hnp : (if evalJcc64 cond (rf lhs) (sext32To64 imm) then jumpTargetPc cur off else cur + 1) = nextPc)
    (hooc : 0 < rem → nextPc = ooc (j + 1))
    (hrest : SymExec p1 ooc w endPc (j + 1) rem nextPc rf rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin :=
  ⟨hlt, hne, nextPc, rf, none, true,
    (by unfold stepPureSym; rw [hop]; dsimp only; rw [hnp]),
    fun h => hooc (Nat.pos_of_ne_zero h), fun _ h => (by cases h), hrest⟩

/-- Certified view for `mov64 dst, 0` / `mov32 dst, 0`. -/
@[inline] def viewMovZero (op : IrOpView) (dst : Reg) :
    Option (PLift (op = .alu64Imm .mov dst 0 ∨ op = .alu32Imm .mov dst 0)) :=
  match op with
  | .alu64Imm .mov d 0 => if h : d = dst then some ⟨Or.inl (by subst h; rfl)⟩ else none
  | .alu32Imm .mov d 0 => if h : d = dst then some ⟨Or.inr (by subst h; rfl)⟩ else none
  | _ => none

/-- Certified view for `mov64/mov32 dst, (0 | 1)`. -/
@[inline] def viewMovBool (op : IrOpView) (dst : Reg) :
    Option (Σ' b : Bool, PLift (op = .alu64Imm .mov dst (if b then 1 else 0) ∨
                                op = .alu32Imm .mov dst (if b then 1 else 0))) :=
  match op with
  | .alu64Imm .mov d 0 => if h : d = dst then some ⟨false, ⟨Or.inl (by subst h; rfl)⟩⟩ else none
  | .alu32Imm .mov d 0 => if h : d = dst then some ⟨false, ⟨Or.inr (by subst h; rfl)⟩⟩ else none
  | .alu64Imm .mov d 1 => if h : d = dst then some ⟨true,  ⟨Or.inl (by subst h; rfl)⟩⟩ else none
  | .alu32Imm .mov d 1 => if h : d = dst then some ⟨true,  ⟨Or.inr (by subst h; rfl)⟩⟩ else none
  | _ => none

/-- Certified view for `mov64/mov32 dst, src`. -/
@[inline] def viewMov32Or64Reg (op : IrOpView) (dst src : Reg) :
    Option (PLift (op = .alu64Reg .mov dst src ∨ op = .alu32Reg .mov dst src)) :=
  match op with
  | .alu64Reg .mov d s => if h : d = dst ∧ s = src then some ⟨Or.inl (by rw [h.1, h.2])⟩ else none
  | .alu32Reg .mov d s => if h : d = dst ∧ s = src then some ⟨Or.inr (by rw [h.1, h.2])⟩ else none
  | _ => none

/-- Certified view for `mov64/mov32 dst, ?src` extracting `src`. -/
@[inline] def viewMov32Or64From (op : IrOpView) (dst : Reg) :
    Option (Σ' src : Reg, PLift (op = .alu64Reg .mov dst src ∨ op = .alu32Reg .mov dst src)) :=
  match op with
  | .alu64Reg .mov d s => if h : d = dst then some ⟨s, ⟨Or.inl (by rw [h])⟩⟩ else none
  | .alu32Reg .mov d s => if h : d = dst then some ⟨s, ⟨Or.inr (by rw [h])⟩⟩ else none
  | _ => none

/-- Certified view for decrement-by-1 (`add64 r, -1` or `!swapSubImm ∧ sub64 r, 1`). -/
@[inline] def viewDec1 (ver : Version) (op : IrOpView) (r : Reg) :
    Option (PLift (op = .alu64Imm .add r (-1) ∨ (ver.swapSubImm = false ∧ op = .alu64Imm .sub r 1))) :=
  match op with
  | .alu64Imm .add d (-1) => if h : d = r then some ⟨Or.inl (by subst h; rfl)⟩ else none
  | .alu64Imm .sub d 1 =>
    if h : ver.swapSubImm = false ∧ d = r then some ⟨Or.inr ⟨h.1, by rw [h.2]⟩⟩ else none
  | _ => none

/-- Certified view for unsigned `<` branch (`jlt a, b, off` or `jgt b, a, off`). -/
@[inline] def viewULtBranch (op : IrOpView) (a b : Reg) (off : Int16) :
    Option (PLift (op = .jcc64Reg .lt a b off ∨ op = .jcc64Reg .gt b a off)) :=
  match op with
  | .jcc64Reg .lt x y o => if h : x = a ∧ y = b ∧ o = off then some ⟨Or.inl (by rw [h.1, h.2.1, h.2.2])⟩ else none
  | .jcc64Reg .gt x y o => if h : x = b ∧ y = a ∧ o = off then some ⟨Or.inr (by rw [h.1, h.2.1, h.2.2])⟩ else none
  | _ => none

/-- Certified view for unsigned `>` branch (`jgt a, b, off` or `jlt b, a, off`). -/
@[inline] def viewUGtBranch (op : IrOpView) (a b : Reg) (off : Int16) :
    Option (PLift (op = .jcc64Reg .gt a b off ∨ op = .jcc64Reg .lt b a off)) :=
  match op with
  | .jcc64Reg .gt x y o => if h : x = a ∧ y = b ∧ o = off then some ⟨Or.inl (by rw [h.1, h.2.1, h.2.2])⟩ else none
  | .jcc64Reg .lt x y o => if h : x = b ∧ y = a ∧ o = off then some ⟨Or.inr (by rw [h.1, h.2.1, h.2.2])⟩ else none
  | _ => none

/-- Certified view for 64-bit conditional jump at exact offset `wantOff`. -/
@[inline] def viewJcc64At (op : IrOpView) (wantOff : Int16) :
    Option (Σ' (cond : JmpCond) (isImm : Bool) (lhs rhs : Reg) (imm : Int32),
      PLift (op = if isImm then .jcc64Imm cond lhs wantOff imm else .jcc64Reg cond lhs rhs wantOff)) :=
  match op with
  | .jcc64Imm cond lhs off imm =>
    if h : off = wantOff then some ⟨cond, true, lhs, 0, imm, ⟨by subst h; rfl⟩⟩ else none
  | .jcc64Reg cond lhs rhs off =>
    if h : off = wantOff then some ⟨cond, false, lhs, rhs, 0, ⟨by subst h; rfl⟩⟩ else none
  | _ => none

/-- Certified view for `maskWidthOfInt32`. -/
@[inline] def viewMaskWidth (imm : Int32) :
    Option (Σ' w : Nat, PLift (1 ≤ w ∧ w ≤ 31 ∧ sext32To64 imm = (1 <<< UInt64.ofNat w) - 1)) :=
  match h : maskWidthOfInt32 imm with
  | some w => some ⟨w, ⟨maskWidthOfInt32_spec h⟩⟩
  | none   => none

/-- Single-slot certified view for `.alu64Reg` (keeps LCNF linear on multi-slot rules). -/
@[inline] def viewAlu64Reg (op : IrOpView) :
    Option (Σ' (aop : AluOp) (dst src : Reg), PLift (op = .alu64Reg aop dst src)) :=
  match op with
  | .alu64Reg aop dst src => some ⟨aop, dst, src, ⟨rfl⟩⟩
  | _ => none

/-- Single-slot certified view for `.alu64Imm` (keeps LCNF linear on multi-slot rules). -/
@[inline] def viewAlu64Imm (op : IrOpView) :
    Option (Σ' (aop : AluOp) (dst : Reg) (imm : Int32), PLift (op = .alu64Imm aop dst imm)) :=
  match op with
  | .alu64Imm aop dst imm => some ⟨aop, dst, imm, ⟨rfl⟩⟩
  | _ => none

/-- Single-slot certified view for `.jcc64Reg` (keeps LCNF linear on multi-slot rules). -/
@[inline] def viewJcc64Reg (op : IrOpView) :
    Option (Σ' (cond : JmpCond) (lhs rhs : Reg) (off : Int16), PLift (op = .jcc64Reg cond lhs rhs off)) :=
  match op with
  | .jcc64Reg cond lhs rhs off => some ⟨cond, lhs, rhs, off, ⟨rfl⟩⟩
  | _ => none

/-- Single-slot certified view for `.fastWinLoad ws .b8 dst base off d`. -/
@[inline] def viewFastWinLoadB8 (op : IrOpView) :
    Option (Σ' (ws : UInt8) (dst base : Reg) (off : Int16) (d : UInt16),
      PLift (op = .fastWinLoad ws .b8 dst base off d)) :=
  match op with
  | .fastWinLoad ws .b8 dst base off d => some ⟨ws, dst, base, off, d, ⟨rfl⟩⟩
  | _ => none

/-- Single-slot certified view for `.jcc64Imm cond reg off 0`. -/
@[inline] def viewJcc64ImmZero (op : IrOpView) :
    Option (Σ' (cond : JmpCond) (r : Reg) (off : Int16), PLift (op = .jcc64Imm cond r off 0)) :=
  match op with
  | .jcc64Imm cond r off 0 => some ⟨cond, r, off, ⟨rfl⟩⟩
  | _ => none

private theorem spanU8_2 : (if ((2 : UInt8) == 0) = true then 1 else (2 : UInt8).toNat) = 2 := rfl
private theorem spanU8_3 : (if ((3 : UInt8) == 0) = true then 1 else (3 : UInt8).toNat) = 3 := rfl
private theorem spanU8_4 : (if ((4 : UInt8) == 0) = true then 1 else (4 : UInt8).toNat) = 4 := rfl
private theorem nat_beq_4_4 : ((4 : Nat) == 4) = true := rfl
private theorem nat_beq_3_4 : ((3 : Nat) == 4) = false := rfl
private theorem nat_beq_2_4 : ((2 : Nat) == 4) = false := rfl
private theorem nat_beq_2_2 : ((2 : Nat) == 2) = true := rfl
private theorem nat_beq_4_2 : ((4 : Nat) == 2) = false := rfl
private theorem nat_beq_3_2 : ((3 : Nat) == 2) = false := rfl
private theorem alu_lsh_lsh : (AluOp.lsh == .lsh) = true := rfl
private theorem alu_rsh_lsh : (AluOp.rsh == .lsh) = false := rfl
private theorem alu_or_or   : (AluOp.or == .or) = true := rfl
private theorem alu_xor_or  : (AluOp.xor == .or) = false := rfl
private theorem sext_one    : sext32To64 1 = 1 := by decide
private theorem sext_zero   : sext32To64 0 = 0 := by decide

private theorem jumpTargetPc_add (pc k m : Nat) (off : Int16)
    (h : (k : Int) + 1 + off.toInt = (m : Int)) :
    jumpTargetPc (pc + k) off = pc + m := by
  unfold jumpTargetPc; omega

private theorem jumpTargetPc_0 (pc m : Nat) (off : Int16)
    (h : 1 + off.toInt = (m : Int)) :
    jumpTargetPc pc off = pc + m := by
  unfold jumpTargetPc; omega

private theorem nat_toUInt32_toNat {k : Nat} (hk : k < 2 ^ 32) : k.toUInt32.toNat = k := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk]

private theorem int32_eq_of_toBitVec_eq {a b : Int32} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b; congr 1; exact UInt32.eq_of_toBitVec_eq h

private theorem int32_toInt_ofNat_lt_local (k : Nat) (hk : k < 2 ^ 31) :
    (Int32.ofNat k).toInt = (k : Int) := by
  change (BitVec.ofNat 32 k).toInt = (k : Int)
  unfold BitVec.toInt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

private theorem sext32To64_and63_of_range {imm : Int32} (h0 : 0 ≤ imm.toInt) (h64 : imm.toInt < 64) :
    (sext32To64 imm &&& 63) = UInt64.ofNat imm.toInt.toNat := by
  have heq : imm = Int32.ofNat imm.toInt.toNat := by
    apply int32_eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq
    have h1 : (Int32.ofNat imm.toInt.toNat).toInt = (imm.toInt.toNat : Int) :=
      int32_toInt_ofNat_lt_local imm.toInt.toNat (by omega)
    change imm.toInt = (Int32.ofNat imm.toInt.toNat).toInt; omega
  have hres := sext32To64_ofNat_and_63 imm.toInt.toNat (by omega)
  rwa [← heq] at hres

private theorem sext32To64_u32_and31_of_range {imm : Int32} (h0 : 0 ≤ imm.toInt) (h32 : imm.toInt < 32) :
    ((sext32To64 imm).toUInt32 &&& 31) = UInt32.ofNat imm.toInt.toNat := by
  have heq : imm = Int32.ofNat imm.toInt.toNat := by
    apply int32_eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq
    have h1 : (Int32.ofNat imm.toInt.toNat).toInt = (imm.toInt.toNat : Int) :=
      int32_toInt_ofNat_lt_local imm.toInt.toNat (by omega)
    change imm.toInt = (Int32.ofNat imm.toInt.toNat).toInt; omega
  have hres := sext32To64_ofNat_toUInt32_and_31 imm.toInt.toNat (by omega)
  rwa [← heq] at hres

private theorem u32_toUInt64_toUInt32 (x : UInt32) : x.toUInt64.toUInt32 = x := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.toUInt64.toUInt32.toNat = x.toBitVec.toNat
  rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem sext32_ofUInt32_toUInt32 (x : UInt32) :
    (sext32To64 (Int32.ofUInt32 x)).toUInt32 = x := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 64 (Int32.ofUInt32 x).toInt).toNat % 2 ^ 32 = x.toBitVec.toNat
  have hti : (Int32.ofUInt32 x).toInt = x.toBitVec.toInt := rfl
  rw [hti, BitVec.toNat_ofInt]
  have hlt : x.toBitVec.toNat < 2 ^ 32 := x.toBitVec.isLt
  unfold BitVec.toInt
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · have hmod : ((x.toBitVec.toNat : Int) - (2 ^ 32 : Int)) % (2 ^ 64 : Int) =
        (x.toBitVec.toNat : Int) - (2 ^ 32 : Int) + (2 ^ 64 : Int) := by
      have h32 : (2 ^ 32 : Int) = 4294967296 := rfl
      have h64 : (2 ^ 64 : Int) = 18446744073709551616 := rfl
      rw [h32, h64]; omega
    change (((x.toBitVec.toNat : Int) - (2 ^ 32 : Int)) % (2 ^ 64 : Int)).toNat % 2 ^ 32 = x.toBitVec.toNat
    rw [hmod]; omega

private theorem sext32To64_toUInt32 (imm : Int32) : (sext32To64 imm).toUInt32 = imm.toUInt32 := by
  have := sext32_ofUInt32_toUInt32 imm.toUInt32
  rwa [int32_ofUInt32_toUInt32] at this

private theorem u64_and_ffff_eq_toUInt32 (x : UInt64) : (x &&& 0xFFFFFFFF) = x.toUInt32.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_and, BitVec.toNat_and, UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  change x.toBitVec.toNat &&& (2 ^ 32 - 1) = (x.toBitVec.toNat % 2 ^ 32) % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem sext32To64_neg_imm (x : UInt64) {imm : Int32} (hgt : imm.toInt > -2147483648) :
    x - sext32To64 imm = x + sext32To64 (-imm) := by
  have hneg : (-imm).toInt = -imm.toInt := by
    have hti : imm.toInt = imm.toBitVec.toInt := rfl
    have hlt : imm.toBitVec.toInt < 2 ^ 31 := imm.toBitVec.toInt_lt
    have hge : -(2 ^ 31 : Int) ≤ imm.toBitVec.toInt := imm.toBitVec.le_toInt
    change (-imm.toBitVec).toInt = -imm.toBitVec.toInt
    rw [BitVec.toInt_neg]
    unfold Int.bmod; dsimp only
    have h32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    rw [h32]; split <;> omega
  have hs : sext32To64 (-imm) = -sext32To64 imm := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 (-imm).toInt).toNat = (-(BitVec.ofInt 64 imm.toInt)).toNat
    rw [hneg, BitVec.toNat_neg, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have h1 : imm.toInt < 2 ^ 31 := imm.toBitVec.toInt_lt
    have h64 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
    have h64n : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    rw [h64, h64n]
    by_cases h0 : imm.toInt = 0
    · simp [h0]
    · by_cases hp : 0 < imm.toInt <;> omega
  rw [hs]; apply UInt64.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg]

private theorem u64_add_sext_neg1 (x : UInt64) : x + sext32To64 (-1) = x - 1 := by
  have h1 : sext32To64 (-1) = -(1 : UInt64) := by decide
  rw [h1]; apply UInt64.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg]

private theorem u64_add_1_comm (a b : UInt64) : a + 1 + b = a + b + 1 := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_add, UInt64.toBitVec_add, UInt64.toBitVec_add, UInt64.toBitVec_add,
      BitVec.add_assoc, BitVec.add_comm (1 : UInt64).toBitVec b.toBitVec, ← BitVec.add_assoc]

private theorem u64_sub_1_comm (a b : UInt64) : a - 1 - b = a - b - 1 := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_sub, UInt64.toBitVec_sub, UInt64.toBitVec_sub, UInt64.toBitVec_sub,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_comm (-(1 : UInt64).toBitVec) (-b.toBitVec), ← BitVec.add_assoc]

private theorem constUdiv64_imm_div {imm : Int32} (hne : imm.toUInt32 ≠ 0) :
    zext32 (sext32To64 imm) = imm.toUInt32.toUInt64 ∧
    imm.toUInt32.toUInt64 ≠ 0 ∧
    sext32To64 imm ≠ 0 := by
  have hz : zext32 (sext32To64 imm) = imm.toUInt32.toUInt64 := by
    unfold zext32; rw [u64_and_ffff_eq_toUInt32, sext32To64_toUInt32]
  have h1 : imm.toUInt32.toUInt64 ≠ 0 := fun h => hne (by
    have := congrArg UInt64.toUInt32 h
    rw [u32_toUInt64_toUInt32] at this; exact this)
  have h2 : sext32To64 imm ≠ 0 := fun h => hne (by
    have := congrArg UInt64.toUInt32 h
    rw [sext32To64_toUInt32] at this; exact this)
  exact ⟨hz, h1, h2⟩

private theorem u64_gt_iff_lt (a b : UInt64) : decide (b > a) = decide (a < b) := rfl
private theorem u64_lt_iff_gt (a b : UInt64) : decide (b < a) = decide (a > b) := rfl

private theorem evalMovBool_eq (ver : Version) (b : Bool) (a : UInt64) :
    evalAlu64 ver .mov true a (sext32To64 (if b then 1 else 0)) = some (if b then 1 else 0) ∧
    evalAlu32 ver .mov true a (sext32To64 (if b then 1 else 0)) = some (if b then 1 else 0) := by
  cases b <;> cases ver.explicitSignExt <;> constructor <;>
    simp [evalAlu64, evalAlu32, sext_zero, sext_one]

private theorem symMovBool {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {dst : Reg} {b : Bool} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots)
    (hop : p1.getSlot cur = .alu64Imm .mov dst (if b then 1 else 0) ∨
           p1.getSlot cur = .alu32Imm .mov dst (if b then 1 else 0))
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hdst : dst.toNat < 10) (hw : w dst)
    (hrest : SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf dst (if b then 1 else 0)) rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin := by
  rcases hop with h64 | h32
  · exact symAlu64Imm hlt h64 (evalMovBool_eq p1.version b (rf dst)).1 hooc hdst hw hrest hne
  · exact symAlu32Imm hlt h32 (evalMovBool_eq p1.version b (rf dst)).2 hooc hdst hw hrest hne

private theorem symDec1 {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {r : Reg} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots)
    (hop : p1.getSlot cur = .alu64Imm .add r (-1) ∨
           (p1.version.swapSubImm = false ∧ p1.getSlot cur = .alu64Imm .sub r 1))
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hr : r.toNat < 10) (hw : w r)
    (hrest : SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf r (rf r - 1)) rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin := by
  rcases hop with hadd | ⟨hns, hsub⟩
  · exact symAlu64Imm hlt hadd (by simp [evalAlu64, u64_add_sext_neg1]) hooc hr hw hrest hne
  · exact symAlu64Imm hlt hsub (by simp [evalAlu64, hns, sext_one]) hooc hr hw hrest hne

private theorem symJcc64At {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur nextPc : Nat} {cond : JmpCond} {isImm : Bool} {lhs rhs : Reg} {off : Int16}
    {imm : Int32} {rf rfFin : Reg → UInt64}
    (hlt : cur < p1.numSlots)
    (hop : p1.getSlot cur = if isImm then .jcc64Imm cond lhs off imm else .jcc64Reg cond lhs rhs off)
    (hnp : (if evalJcc64 cond (rf lhs) (if isImm then sext32To64 imm else rf rhs)
            then jumpTargetPc cur off else cur + 1) = nextPc)
    (hooc : 0 < rem → nextPc = ooc (j + 1))
    (hrest : SymExec p1 ooc w endPc (j + 1) rem nextPc rf rfFin)
    (hne : cur ≠ endPc := by omega) :
    SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin := by
  cases isImm
  · simp only [Bool.false_eq_true, ↓reduceIte] at hop hnp
    exact symJcc64Reg hlt hop hnp hooc hrest hne
  · simp only [↓reduceIte] at hop hnp
    exact symJcc64Imm hlt hop hnp hooc hrest hne

private theorem symMov32Or64Ex {p1 : PackedIrProg} {ooc : Nat → Nat} {w : Reg → Prop}
    {endPc j rem cur : Nat} {dst src : Reg} {rf : Reg → UInt64} {P : (Reg → UInt64) → Prop}
    (hlt : cur < p1.numSlots)
    (hop : p1.getSlot cur = .alu64Reg .mov dst src ∨ p1.getSlot cur = .alu32Reg .mov dst src)
    (hooc : 0 < rem → cur + 1 = ooc (j + 1)) (hdst : dst.toNat < 10) (hw : w dst)
    (hrest : ∀ v : UInt64, v.toUInt32 = (rf src).toUInt32 →
      ∃ rfFin, SymExec p1 ooc w endPc (j + 1) rem (cur + 1) (rfSet rf dst v) rfFin ∧ P rfFin)
    (hne : cur ≠ endPc := by omega) :
    ∃ rfFin, SymExec p1 ooc w endPc j (rem + 1) cur rf rfFin ∧ P rfFin := by
  rcases hop with h64 | h32
  · obtain ⟨rfFin, hS, hP⟩ := hrest (rf src) rfl
    exact ⟨rfFin, symAlu64Reg hlt h64 rfl hooc hdst hw hS hne, hP⟩
  · cases hext : p1.version.explicitSignExt
    · obtain ⟨rfFin, hS, hP⟩ := hrest (rf src).toUInt32.toUInt64 (u32_toUInt64_toUInt32 _)
      exact ⟨rfFin, symAlu32Reg hlt h32 (by simp [evalAlu32, hext]) hooc hdst hw hS hne, hP⟩
    · obtain ⟨rfFin, hS, hP⟩ := hrest (sext32To64 (Int32.ofUInt32 (rf src).toUInt32)) (sext32_ofUInt32_toUInt32 _)
      exact ⟨rfFin, symAlu32Reg hlt h32 (by simp [evalAlu32, hext]) hooc hdst hw hS hne, hP⟩

private theorem rot64_eval (x : UInt64) (s1 s2 : Nat) (h1 : 1 ≤ s1) (h2 : s1 < 64)
    (h3 : 1 ≤ s2) (h4 : s2 < 64) (hsum : s1 + s2 = 64)
    (shOp1 shOp2 combOp : AluOp)
    (hsh : (shOp1 = .lsh ∧ shOp2 = .rsh) ∨ (shOp1 = .rsh ∧ shOp2 = .lsh))
    (hcb : combOp = .or ∨ combOp = .xor) :
    let v1 := if shOp1 == .lsh then x <<< UInt64.ofNat s1 else x >>> UInt64.ofNat s1
    let v2 := if shOp2 == .lsh then x <<< UInt64.ofNat s2 else x >>> UInt64.ofNat s2
    (if combOp == .or then v2 ||| v1 else v2 ^^^ v1) = evalRotl64 x (if shOp1 == .lsh then s1 else s2) := by
  have hs2 : s2 = 64 - s1 := by omega
  have hs1 : s1 = 64 - s2 := by omega
  rcases hsh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcb with rfl | rfl
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_or_or, Bool.false_eq_true, ↓reduceIte, hs2]
    exact rotl64_or_comm x s1 h1 h2
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_xor_or, Bool.false_eq_true, ↓reduceIte, hs2]
    exact rotl64_xor_comm x s1 h1 h2
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_or_or, Bool.false_eq_true, ↓reduceIte, hs1]
    simp only [evalRotl64, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt (show 64 - s2 < 64 by omega)]
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_xor_or, Bool.false_eq_true, ↓reduceIte, hs1]
    exact rotl64_xor_eq_or x s2 h3 h4

private theorem rot32_eval (x : UInt64) (s1 s2 : Nat) (h1 : 1 ≤ s1) (h2 : s1 < 32)
    (h3 : 1 ≤ s2) (h4 : s2 < 32) (hsum : s1 + s2 = 32)
    (shOp1 shOp2 combOp : AluOp)
    (hsh : (shOp1 = .lsh ∧ shOp2 = .rsh) ∨ (shOp1 = .rsh ∧ shOp2 = .lsh))
    (hcb : combOp = .or ∨ combOp = .xor) :
    let v1 := if shOp1 == .lsh then x.toUInt32 <<< UInt32.ofNat s1 else x.toUInt32 >>> UInt32.ofNat s1
    let v2 := if shOp2 == .lsh then x.toUInt32 <<< UInt32.ofNat s2 else x.toUInt32 >>> UInt32.ofNat s2
    (if combOp == .or then (v2 ||| v1).toUInt64 else (v2 ^^^ v1).toUInt64) =
      evalRotl32 x (if shOp1 == .lsh then s1 else s2) := by
  have hs2 : s2 = 32 - s1 := by omega
  have hs1 : s1 = 32 - s2 := by omega
  rcases hsh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcb with rfl | rfl
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_or_or, Bool.false_eq_true, ↓reduceIte, hs2]
    exact rotl32_or_comm x s1 h1 h2
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_xor_or, Bool.false_eq_true, ↓reduceIte, hs2]
    exact rotl32_xor_comm x s1 h1 h2
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_or_or, Bool.false_eq_true, ↓reduceIte, hs1]
    simp only [evalRotl32, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt (show 32 - s2 < 32 by omega)]
  · simp only [alu_lsh_lsh, alu_rsh_lsh, alu_xor_or, Bool.false_eq_true, ↓reduceIte, hs1]
    exact rotl32_xor_eq_or x s2 h3 h4

end Helpers

/-! ## 2. Straight-Line Pure Chain Rules (9 `MacroKind`s) -/

section StraightLineRules

/-- Rule 2: `rot64Imm` (5-slot out-of-place & 4-slot in-place 64-bit immediate rotate). -/
def matchRot64Imm (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) :=
  let m5 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 5 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 4 = true)
    let ⟨op0, tmp, src, ⟨h0⟩⟩ ← viewAlu64Reg (p1.getSlot pc)
    let ⟨hMov0⟩ ← guardP (op0 = .mov)
    let ⟨shOp1, tmp1, imm1, ⟨h1⟩⟩ ← viewAlu64Imm (p1.getSlot (pc + 1))
    let ⟨op2, dst, src2, ⟨h2⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 2))
    let ⟨hMov2⟩ ← guardP (op2 = .mov)
    let ⟨shOp2, dst2, imm2, ⟨h3⟩⟩ ← viewAlu64Imm (p1.getSlot (pc + 3))
    let ⟨combOp, dst3, tmp3, ⟨h4⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 4))
    let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ src.toNat < 11 ∧ tmp.toNat < 10 ∧
      tmp = tmp1 ∧ src = src2 ∧ dst = dst2 ∧ dst = dst3 ∧ tmp = tmp3 ∧ tmp ≠ src ∧ tmp ≠ dst)
    let ⟨hSh⟩ ← guardP ((shOp1 = .lsh ∧ shOp2 = .rsh) ∨ (shOp1 = .rsh ∧ shOp2 = .lsh))
    let ⟨hCb⟩ ← guardP (combOp = .or ∨ combOp = .xor)
    let ⟨hAmt⟩ ← guardP (1 ≤ imm1.toInt ∧ imm1.toInt < 64 ∧ 1 ≤ imm2.toInt ∧ imm2.toInt < 64 ∧
      imm1.toInt + imm2.toInt = 64)
    let ⟨hDead⟩ ← guardP (isRegDeadAt live p1.numSlots (pc + 5) tmp = true)
    let s1 := imm1.toInt.toNat
    let s2 := imm2.toInt.toNat
    let rotLeft := if shOp1 == .lsh then s1 else s2
    some <| mkCertPureChain (.macroOp .rot64Imm 5 5 5 dst src 0 0 rotLeft.toUInt32 0) 5 dst
      (fun rf => evalRotl64 (rf src) rotLeft) (by omega) hEnd
      (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hRegs.1
      (fun j hj => by match j with
        | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?]
        | 2 => simp [h2, pureWriteDst?] | 3 => simp [h3, pureWriteDst?]
        | 4 => simp [h4, pureWriteDst?] | _ + 5 => omega)
      ⟨4, by omega, by rcases hRegs with ⟨_, _, _, _, _, _, rfl, _, _, _⟩; rw [h4]; rfl⟩
      (fun {_ _ _} _ hPc => by
        have hrot : rotLeft.toUInt32.toNat = rotLeft := nat_toUInt32_toNat (by dsimp only [rotLeft, s1, s2]; split <;> omega)
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 5 = 5 from rfl, hrot, hPc]; rfl)
      (fun rf => by
        rcases hMov0 with rfl; rcases hMov2 with rfl
        rcases hRegs with ⟨hDst, _, hTmp, rfl, rfl, rfl, rfl, rfl, hTmpSrc, hTmpDst⟩
        let v1 := if shOp1 == .lsh then rf src <<< UInt64.ofNat s1 else rf src >>> UInt64.ofNat s1
        let v2 := if shOp2 == .lsh then rf src <<< UInt64.ofNat s2 else rf src >>> UInt64.ofNat s2
        let vf := if combOp == .or then v2 ||| v1 else v2 ^^^ v1
        have hM1 : (sext32To64 imm1 &&& 63) = UInt64.ofNat s1 := sext32To64_and63_of_range (by omega) hAmt.2.1
        have hM2 : (sext32To64 imm2 &&& 63) = UInt64.ofNat s2 := sext32To64_and63_of_range (by omega) hAmt.2.2.2.1
        have hEv1 : evalAlu64 p1.version shOp1 true (rf src) (sext32To64 imm1) = some v1 := by
          rcases hSh with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            simp only [evalAlu64, v1, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM1]
        have hEv2 : evalAlu64 p1.version shOp2 true (rf src) (sext32To64 imm2) = some v2 := by
          rcases hSh with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp only [evalAlu64, v2, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM2]
        have hEvC : evalAlu64 p1.version combOp false v2 v1 = some vf := by
          rcases hCb with rfl | rfl <;>
            simp only [evalAlu64, vf, alu_or_or, alu_xor_or, Bool.false_eq_true, ↓reduceIte]
        have hTmpOk : tmp = dst ∨ (getSlotLive live p1.numSlots (pc + 5) &&& regBit tmp) = 0 :=
          Or.inr (beq_iff_eq.mp hDead)
        refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hTmp hTmpOk <|
          symAlu64Imm (by omega) h1 (by simpa [rfSet] using hEv1) (fun _ => by omega) hTmp hTmpOk <|
          symAlu64Reg (v := rf src) (by omega) h2 (by simp [evalAlu64, rfSet, beq_false_of_ne hTmpSrc.symm]) (fun _ => by omega) hDst (Or.inl rfl) <|
          symAlu64Imm (by omega) h3 (by simpa [rfSet] using hEv2) (fun _ => by omega) hDst (Or.inl rfl) <|
          symAlu64Reg (by omega) h4 (by simpa [rfSet, beq_false_of_ne hTmpDst] using hEvC) (fun h => by omega) hDst (Or.inl rfl) <|
          by simpa [Nat.add_assoc] using symDone, ?_⟩
        simp only [rfSet_self]
        exact rot64_eval (rf src) s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega) shOp1 shOp2 combOp hSh hCb)
  orElseCert m5 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 3 = true)
    let ⟨op0, tmp, dst, ⟨h0⟩⟩ ← viewAlu64Reg (p1.getSlot pc)
    let ⟨hMov0⟩ ← guardP (op0 = .mov)
    let ⟨shOp1, tmp1, imm1, ⟨h1⟩⟩ ← viewAlu64Imm (p1.getSlot (pc + 1))
    let ⟨shOp2, dst2, imm2, ⟨h2⟩⟩ ← viewAlu64Imm (p1.getSlot (pc + 2))
    let ⟨combOp, dst3, tmp3, ⟨h3⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 3))
    let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ tmp.toNat < 10 ∧
      tmp = tmp1 ∧ dst = dst2 ∧ dst = dst3 ∧ tmp = tmp3 ∧ tmp ≠ dst)
    let ⟨hSh⟩ ← guardP ((shOp1 = .lsh ∧ shOp2 = .rsh) ∨ (shOp1 = .rsh ∧ shOp2 = .lsh))
    let ⟨hCb⟩ ← guardP (combOp = .or ∨ combOp = .xor)
    let ⟨hAmt⟩ ← guardP (1 ≤ imm1.toInt ∧ imm1.toInt < 64 ∧ 1 ≤ imm2.toInt ∧ imm2.toInt < 64 ∧
      imm1.toInt + imm2.toInt = 64)
    let ⟨hDead⟩ ← guardP (isRegDeadAt live p1.numSlots (pc + 4) tmp = true)
    let s1 := imm1.toInt.toNat
    let s2 := imm2.toInt.toNat
    let rotLeft := if shOp1 == .lsh then s1 else s2
    some <| mkCertPureChain (.macroOp .rot64Imm 4 4 4 dst dst 0 0 rotLeft.toUInt32 0) 4 dst
      (fun rf => evalRotl64 (rf dst) rotLeft) (by omega) hEnd
      (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hRegs.1
      (fun j hj => by match j with
        | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?]
        | 2 => simp [h2, pureWriteDst?] | 3 => simp [h3, pureWriteDst?] | _ + 4 => omega)
      ⟨3, by omega, by rcases hRegs with ⟨_, _, _, _, rfl, _, _⟩; rw [h3]; rfl⟩
      (fun {_ _ _} _ hPc => by
        have hrot : rotLeft.toUInt32.toNat = rotLeft := nat_toUInt32_toNat (by dsimp only [rotLeft, s1, s2]; split <;> omega)
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 4 = 4 from rfl, hrot, hPc]; rfl)
      (fun rf => by
        rcases hMov0 with rfl
        rcases hRegs with ⟨hDst, hTmp, rfl, rfl, rfl, rfl, hTmpDst⟩
        let v1 := if shOp1 == .lsh then rf dst <<< UInt64.ofNat s1 else rf dst >>> UInt64.ofNat s1
        let v2 := if shOp2 == .lsh then rf dst <<< UInt64.ofNat s2 else rf dst >>> UInt64.ofNat s2
        let vf := if combOp == .or then v2 ||| v1 else v2 ^^^ v1
        have hM1 : (sext32To64 imm1 &&& 63) = UInt64.ofNat s1 := sext32To64_and63_of_range (by omega) hAmt.2.1
        have hM2 : (sext32To64 imm2 &&& 63) = UInt64.ofNat s2 := sext32To64_and63_of_range (by omega) hAmt.2.2.2.1
        have hEv1 : evalAlu64 p1.version shOp1 true (rf dst) (sext32To64 imm1) = some v1 := by
          rcases hSh with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            simp only [evalAlu64, v1, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM1]
        have hEv2 : evalAlu64 p1.version shOp2 true (rf dst) (sext32To64 imm2) = some v2 := by
          rcases hSh with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp only [evalAlu64, v2, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM2]
        have hEvC : evalAlu64 p1.version combOp false v2 v1 = some vf := by
          rcases hCb with rfl | rfl <;>
            simp only [evalAlu64, vf, alu_or_or, alu_xor_or, Bool.false_eq_true, ↓reduceIte]
        have hTmpOk : tmp = dst ∨ (getSlotLive live p1.numSlots (pc + 4) &&& regBit tmp) = 0 :=
          Or.inr (beq_iff_eq.mp hDead)
        refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hTmp hTmpOk <|
          symAlu64Imm (by omega) h1 (by simpa [rfSet] using hEv1) (fun _ => by omega) hTmp hTmpOk <|
          symAlu64Imm (by omega) h2 (by simpa [rfSet, beq_false_of_ne hTmpDst.symm] using hEv2) (fun _ => by omega) hDst (Or.inl rfl) <|
          symAlu64Reg (by omega) h3 (by simpa [rfSet, beq_false_of_ne hTmpDst] using hEvC) (fun h => by omega) hDst (Or.inl rfl) <|
          by simpa [Nat.add_assoc] using symDone, ?_⟩
        simp only [rfSet_self]
        exact rot64_eval (rf dst) s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega) shOp1 shOp2 combOp hSh hCb)

/-- Rule 3: `rot32Imm` (5-slot out-of-place & 4-slot in-place 32-bit immediate rotate). -/
def matchRot32Imm (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) :=
  let m5 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 5 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 4 = true)
    match h1 : p1.getSlot (pc + 1), h3 : p1.getSlot (pc + 3), h4 : p1.getSlot (pc + 4) with
    | .alu32Imm shOp1 tmp imm1, .alu32Imm shOp2 dst imm2, .alu32Reg combOp dst3 tmp3 =>
      let ⟨src, ⟨h0⟩⟩ ← viewMov32Or64From (p1.getSlot pc) tmp
      let ⟨h2⟩ ← viewMov32Or64Reg (p1.getSlot (pc + 2)) dst src
      let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ src.toNat < 11 ∧ tmp.toNat < 10 ∧
        dst = dst3 ∧ tmp = tmp3 ∧ tmp ≠ src ∧ tmp ≠ dst)
      let ⟨hSh⟩ ← guardP ((shOp1 = .lsh ∧ shOp2 = .rsh) ∨ (shOp1 = .rsh ∧ shOp2 = .lsh))
      let ⟨hCb⟩ ← guardP (combOp = .or ∨ combOp = .xor)
      let ⟨hAmt⟩ ← guardP (1 ≤ imm1.toInt ∧ imm1.toInt < 32 ∧ 1 ≤ imm2.toInt ∧ imm2.toInt < 32 ∧
        imm1.toInt + imm2.toInt = 32)
      let ⟨hDead⟩ ← guardP (isRegDeadAt live p1.numSlots (pc + 5) tmp = true)
      let s1 := imm1.toInt.toNat
      let s2 := imm2.toInt.toNat
      let rotLeft := if shOp1 == .lsh then s1 else s2
      some <| mkCertPureChain (.macroOp .rot32Imm 5 5 5 dst src 0 0 rotLeft.toUInt32 0) 5 dst
        (fun rf => evalRotl32 (rf src) rotLeft) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl
        (by rcases h0 with h | h <;> rw [h] <;> rfl) hRegs.1
        (fun j hj => by match j with
          | 0 => rcases h0 with h | h <;> simp [h, pureWriteDst?]
          | 1 => simp [h1, pureWriteDst?]
          | 2 => rcases h2 with h | h <;> simp [h, pureWriteDst?]
          | 3 => simp [h3, pureWriteDst?]
          | 4 => simp [h4, pureWriteDst?]
          | _ + 5 => omega)
        ⟨4, by omega, by rcases hRegs with ⟨_, _, _, rfl, _, _, _⟩; rw [h4]; rfl⟩
        (fun {_ _ _} _ hPc => by
          have hrot : rotLeft.toUInt32.toNat = rotLeft := nat_toUInt32_toNat (by dsimp only [rotLeft, s1, s2]; split <;> omega)
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 5 = 5 from rfl, hrot, hPc]; rfl)
        (fun rf => by
          rcases hRegs with ⟨hDst, _, hTmp, rfl, rfl, hTmpSrc, hTmpDst⟩
          let v1 := if shOp1 == .lsh then (rf src).toUInt32 <<< UInt32.ofNat s1 else (rf src).toUInt32 >>> UInt32.ofNat s1
          let v2 := if shOp2 == .lsh then (rf src).toUInt32 <<< UInt32.ofNat s2 else (rf src).toUInt32 >>> UInt32.ofNat s2
          let vf := if combOp == .or then (v2 ||| v1).toUInt64 else (v2 ^^^ v1).toUInt64
          have hM1 : ((sext32To64 imm1).toUInt32 &&& 31) = UInt32.ofNat s1 := sext32To64_u32_and31_of_range (by omega) hAmt.2.1
          have hM2 : ((sext32To64 imm2).toUInt32 &&& 31) = UInt32.ofNat s2 := sext32To64_u32_and31_of_range (by omega) hAmt.2.2.2.1
          have hTmpOk : tmp = dst ∨ (getSlotLive live p1.numSlots (pc + 5) &&& regBit tmp) = 0 :=
            Or.inr (beq_iff_eq.mp hDead)
          have hEvC : evalAlu32 p1.version combOp false v2.toUInt64 v1.toUInt64 = some vf := by
            rcases hCb with rfl | rfl <;>
              simp only [evalAlu32, vf, alu_or_or, alu_xor_or, Bool.false_eq_true, ↓reduceIte, u32_toUInt64_toUInt32]
          exact symMov32Or64Ex (by omega) h0 (fun _ => rfl) hTmp hTmpOk fun m1 hm1 =>
            symAlu32ImmEx (v := v1.toUInt64) (by omega) h1 (by
                rcases hSh with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  simp only [evalAlu32, rfSet_self, hm1, v1, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM1])
              (fun _ => by omega) hTmp hTmpOk <|
            symMov32Or64Ex (by omega) h2 (fun _ => by omega) hDst (Or.inl rfl) fun m2 hm2 => by
              have hms : m2.toUInt32 = (rf src).toUInt32 := by simpa [rfSet, beq_false_of_ne hTmpSrc.symm] using hm2
              refine ⟨_, symAlu32Imm (v := v2.toUInt64) (by omega) h3 (by
                  rcases hSh with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                    simp only [evalAlu32, rfSet_self, hms, v2, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM2])
                  (fun _ => by omega) hDst (Or.inl rfl) <|
                symAlu32Reg (by omega) h4 (by simpa [rfSet, beq_false_of_ne hTmpDst] using hEvC)
                  (fun h => by omega) hDst (Or.inl rfl) <|
                by simpa [Nat.add_assoc] using symDone, ?_⟩
              simp only [rfSet_self]
              exact rot32_eval (rf src) s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega) shOp1 shOp2 combOp hSh hCb)
    | _, _, _ => none
  orElseCert m5 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 3 = true)
    match h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2), h3 : p1.getSlot (pc + 3) with
    | .alu32Imm shOp1 tmp imm1, .alu32Imm shOp2 dst imm2, .alu32Reg combOp dst3 tmp3 =>
      let ⟨h0⟩ ← viewMov32Or64Reg (p1.getSlot pc) tmp dst
      let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ tmp.toNat < 10 ∧ dst = dst3 ∧ tmp = tmp3 ∧ tmp ≠ dst)
      let ⟨hSh⟩ ← guardP ((shOp1 = .lsh ∧ shOp2 = .rsh) ∨ (shOp1 = .rsh ∧ shOp2 = .lsh))
      let ⟨hCb⟩ ← guardP (combOp = .or ∨ combOp = .xor)
      let ⟨hAmt⟩ ← guardP (1 ≤ imm1.toInt ∧ imm1.toInt < 32 ∧ 1 ≤ imm2.toInt ∧ imm2.toInt < 32 ∧
        imm1.toInt + imm2.toInt = 32)
      let ⟨hDead⟩ ← guardP (isRegDeadAt live p1.numSlots (pc + 4) tmp = true)
      let s1 := imm1.toInt.toNat
      let s2 := imm2.toInt.toNat
      let rotLeft := if shOp1 == .lsh then s1 else s2
      some <| mkCertPureChain (.macroOp .rot32Imm 4 4 4 dst dst 0 0 rotLeft.toUInt32 0) 4 dst
        (fun rf => evalRotl32 (rf dst) rotLeft) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl
        (by rcases h0 with h | h <;> rw [h] <;> rfl) hRegs.1
        (fun j hj => by match j with
          | 0 => rcases h0 with h | h <;> simp [h, pureWriteDst?]
          | 1 => simp [h1, pureWriteDst?]
          | 2 => simp [h2, pureWriteDst?]
          | 3 => simp [h3, pureWriteDst?]
          | _ + 4 => omega)
        ⟨3, by omega, by rcases hRegs with ⟨_, _, rfl, _, _⟩; rw [h3]; rfl⟩
        (fun {_ _ _} _ hPc => by
          have hrot : rotLeft.toUInt32.toNat = rotLeft := nat_toUInt32_toNat (by dsimp only [rotLeft, s1, s2]; split <;> omega)
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 4 = 4 from rfl, hrot, hPc]; rfl)
        (fun rf => by
          rcases hRegs with ⟨hDst, hTmp, rfl, rfl, hTmpDst⟩
          let v1 := if shOp1 == .lsh then (rf dst).toUInt32 <<< UInt32.ofNat s1 else (rf dst).toUInt32 >>> UInt32.ofNat s1
          let v2 := if shOp2 == .lsh then (rf dst).toUInt32 <<< UInt32.ofNat s2 else (rf dst).toUInt32 >>> UInt32.ofNat s2
          let vf := if combOp == .or then (v2 ||| v1).toUInt64 else (v2 ^^^ v1).toUInt64
          have hM1 : ((sext32To64 imm1).toUInt32 &&& 31) = UInt32.ofNat s1 := sext32To64_u32_and31_of_range (by omega) hAmt.2.1
          have hM2 : ((sext32To64 imm2).toUInt32 &&& 31) = UInt32.ofNat s2 := sext32To64_u32_and31_of_range (by omega) hAmt.2.2.2.1
          have hTmpOk : tmp = dst ∨ (getSlotLive live p1.numSlots (pc + 4) &&& regBit tmp) = 0 :=
            Or.inr (beq_iff_eq.mp hDead)
          have hEvC : evalAlu32 p1.version combOp false v2.toUInt64 v1.toUInt64 = some vf := by
            rcases hCb with rfl | rfl <;>
              simp only [evalAlu32, vf, alu_or_or, alu_xor_or, Bool.false_eq_true, ↓reduceIte, u32_toUInt64_toUInt32]
          exact symMov32Or64Ex (by omega) h0 (fun _ => rfl) hTmp hTmpOk fun m1 hm1 => by
            refine ⟨_, symAlu32Imm (v := v1.toUInt64) (by omega) h1 (by
                rcases hSh with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                  simp only [evalAlu32, rfSet_self, hm1, v1, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM1])
                (fun _ => by omega) hTmp hTmpOk <|
              symAlu32Imm (v := v2.toUInt64) (by omega) h2 (by
                rcases hSh with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                  simp only [evalAlu32, rfSet_ne _ _ hTmpDst.symm, v2, alu_lsh_lsh, alu_rsh_lsh, Bool.false_eq_true, ↓reduceIte, hM2])
                (fun _ => by omega) hDst (Or.inl rfl) <|
              symAlu32Reg (by omega) h3 (by simpa [rfSet, beq_false_of_ne hTmpDst] using hEvC)
                (fun h => by omega) hDst (Or.inl rfl) <|
              by simpa [Nat.add_assoc] using symDone, ?_⟩
            simp only [rfSet_self]
            exact rot32_eval (rf dst) s1 s2 (by omega) (by omega) (by omega) (by omega) (by omega) shOp1 shOp2 combOp hSh hCb)
    | _, _, _ => none

/-- Rule 11: `zextShift64` (3-slot `mov; lsh; rsh` & 2-slot `lsh; rsh`, widths 8/16/32). -/
def matchZextShift64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) :=
  let m3 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 2 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst src, .alu64Imm .lsh d1 imm1, .alu64Imm .rsh d2 imm2 =>
      let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ src.toNat < 11 ∧ dst = d1 ∧ dst = d2 ∧ imm1 = imm2)
      let ⟨hImm⟩ ← guardP (imm1 = 32 ∨ imm1 = 48 ∨ imm1 = 56)
      let width : UInt32 := if imm1 == 56 then 8 else if imm1 == 48 then 16 else 32
      let valFn (rf : Reg → UInt64) : UInt64 := match width with
        | 8 => rf src &&& 0xFF | 16 => rf src &&& 0xFFFF | _ => zext32 (rf src)
      some <| mkCertPureChain (.macroOp .zextShift64 3 3 3 dst src 0 0 width 0) 3 dst valFn
        (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hRegs.1
        (fun j hj => by match j with
          | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | 2 => simp [h2, pureWriteDst?] | _ + 3 => omega)
        ⟨2, by omega, by rcases hRegs with ⟨_, _, _, rfl, _⟩; rw [h2]; rfl⟩
        (fun {_ _ _} _ hPc => by simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl, hPc]; rfl)
        (fun rf => by
          rcases hRegs with ⟨hDst, _, rfl, rfl, rfl⟩
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h1 rfl (fun _ => by omega) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h2 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self]
          rcases hImm with rfl | rfl | rfl
          · exact zextShift64_32 (rf src)
          · exact zextShift64_16 (rf src)
          · exact zextShift64_8 (rf src))
    | _, _, _ => none
  orElseCert m3 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
    | .alu64Imm .lsh dst imm1, .alu64Imm .rsh d2 imm2 =>
      let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ dst = d2 ∧ imm1 = imm2)
      let ⟨hImm⟩ ← guardP (imm1 = 32 ∨ imm1 = 48 ∨ imm1 = 56)
      let width : UInt32 := if imm1 == 56 then 8 else if imm1 == 48 then 16 else 32
      let valFn (rf : Reg → UInt64) : UInt64 := match width with
        | 8 => rf dst &&& 0xFF | 16 => rf dst &&& 0xFFFF | _ => zext32 (rf dst)
      some <| mkCertPureChain (.macroOp .zextShift64 2 2 2 dst dst 0 0 width 0) 2 dst valFn
        (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hRegs.1
        (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | _ + 2 => omega)
        ⟨1, by omega, by rcases hRegs with ⟨_, rfl, _⟩; rw [h1]; rfl⟩
        (fun {_ _ _} _ hPc => by simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl, hPc]; rfl)
        (fun rf => by
          rcases hRegs with ⟨hDst, rfl, rfl⟩
          refine ⟨_, symAlu64Imm (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h1 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self]
          rcases hImm with rfl | rfl | rfl
          · exact zextShift64_32 (rf dst)
          · exact zextShift64_16 (rf dst)
          · exact zextShift64_8 (rf dst))
    | _, _ => none

/-- Rule 12: `sextShift64` (3-slot `mov; lsh; arsh` & 2-slot `lsh; arsh`, widths 8/16/32). -/
def matchSextShift64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) :=
  let m3 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 2 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst src, .alu64Imm .lsh d1 imm1, .alu64Imm .arsh d2 imm2 =>
      let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ src.toNat < 11 ∧ dst = d1 ∧ dst = d2 ∧ imm1 = imm2)
      let ⟨hImm⟩ ← guardP (imm1 = 32 ∨ imm1 = 48 ∨ imm1 = 56)
      let width : UInt32 := if imm1 == 56 then 8 else if imm1 == 48 then 16 else 32
      let sh : UInt64 := UInt64.ofNat (64 - width.toNat)
      some <| mkCertPureChain (.macroOp .sextShift64 3 3 3 dst src 0 0 width 0) 3 dst
        (fun rf => arsh64 (rf src <<< sh) sh) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hRegs.1
        (fun j hj => by match j with
          | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | 2 => simp [h2, pureWriteDst?] | _ + 3 => omega)
        ⟨2, by omega, by rcases hRegs with ⟨_, _, _, rfl, _⟩; rw [h2]; rfl⟩
        (fun {_ _ _} _ hPc => by simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl, hPc]; rfl)
        (fun rf => by
          rcases hRegs with ⟨hDst, _, rfl, rfl, rfl⟩
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h1 rfl (fun _ => by omega) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h2 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self]
          rcases hImm with rfl | rfl | rfl
          · exact sextShift64_eq (rf src) 32 (Or.inl rfl)
          · exact sextShift64_eq (rf src) 48 (Or.inr (Or.inl rfl))
          · exact sextShift64_eq (rf src) 56 (Or.inr (Or.inr rfl)))
    | _, _, _ => none
  orElseCert m3 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
    | .alu64Imm .lsh dst imm1, .alu64Imm .arsh d2 imm2 =>
      let ⟨hRegs⟩ ← guardP (dst.toNat < 10 ∧ dst = d2 ∧ imm1 = imm2)
      let ⟨hImm⟩ ← guardP (imm1 = 32 ∨ imm1 = 48 ∨ imm1 = 56)
      let width : UInt32 := if imm1 == 56 then 8 else if imm1 == 48 then 16 else 32
      let sh : UInt64 := UInt64.ofNat (64 - width.toNat)
      some <| mkCertPureChain (.macroOp .sextShift64 2 2 2 dst dst 0 0 width 0) 2 dst
        (fun rf => arsh64 (rf dst <<< sh) sh) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hRegs.1
        (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | _ + 2 => omega)
        ⟨1, by omega, by rcases hRegs with ⟨_, rfl, _⟩; rw [h1]; rfl⟩
        (fun {_ _ _} _ hPc => by simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl, hPc]; rfl)
        (fun rf => by
          rcases hRegs with ⟨hDst, rfl, rfl⟩
          refine ⟨_, symAlu64Imm (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h1 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self]
          rcases hImm with rfl | rfl | rfl
          · exact sextShift64_eq (rf dst) 32 (Or.inl rfl)
          · exact sextShift64_eq (rf dst) 48 (Or.inr (Or.inl rfl))
          · exact sextShift64_eq (rf dst) 56 (Or.inr (Or.inr rfl)))
    | _, _ => none

/-- Rule 13: `ubfx64` (3-slot `mov; rsh; and` & 2-slot `rsh; and` via `BitVecBridges.maskWidthOfInt32`). -/
def matchUbfx64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) :=
  let m3 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 2 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst src, .alu64Imm .rsh d1 lsbImm, .alu64Imm .and d2 maskImm =>
      let ⟨w, ⟨hw⟩⟩ ← viewMaskWidth maskImm
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ src.toNat < 11 ∧ dst = d1 ∧ dst = d2 ∧
        1 ≤ lsbImm.toInt ∧ lsbImm.toInt < 64 ∧ lsbImm.toInt.toNat + w ≤ 64)
      let lsb := lsbImm.toInt.toNat
      some <| mkCertPureChain (.macroOp .ubfx64 3 3 3 dst src 0 0 lsb.toUInt32 w.toUInt32) 3 dst
        (fun rf => evalUbfx64 (rf src) lsb w) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun j hj => by match j with
          | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | 2 => simp [h2, pureWriteDst?] | _ + 3 => omega)
        ⟨2, by omega, by rcases hOk with ⟨_, _, _, rfl, _, _, _⟩; rw [h2]; rfl⟩
        (fun {_ _ _} _ hPc => by
          have hl : lsb.toUInt32.toNat = lsb := nat_toUInt32_toNat (by rcases hOk with ⟨_, _, _, _, _, _, _⟩; dsimp only [lsb]; omega)
          have hwn : w.toUInt32.toNat = w := nat_toUInt32_toNat (by omega)
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl, hl, hwn, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, rfl, rfl, hLsb1, hLsb64, _⟩
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h1 rfl (fun _ => by omega) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h2 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self, evalUbfx64, lsb, sext32To64_and63_of_range (by omega) hLsb64, hw.2.2])
    | _, _, _ => none
  orElseCert m3 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
    | .alu64Imm .rsh dst lsbImm, .alu64Imm .and d2 maskImm =>
      let ⟨w, ⟨hw⟩⟩ ← viewMaskWidth maskImm
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ dst = d2 ∧
        1 ≤ lsbImm.toInt ∧ lsbImm.toInt < 64 ∧ lsbImm.toInt.toNat + w ≤ 64)
      let lsb := lsbImm.toInt.toNat
      some <| mkCertPureChain (.macroOp .ubfx64 2 2 2 dst dst 0 0 lsb.toUInt32 w.toUInt32) 2 dst
        (fun rf => evalUbfx64 (rf dst) lsb w) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | _ + 2 => omega)
        ⟨1, by omega, by rcases hOk with ⟨_, rfl, _, _, _⟩; rw [h1]; rfl⟩
        (fun {_ _ _} _ hPc => by
          have hl : lsb.toUInt32.toNat = lsb := nat_toUInt32_toNat (by rcases hOk with ⟨_, _, _, _, _⟩; dsimp only [lsb]; omega)
          have hwn : w.toUInt32.toNat = w := nat_toUInt32_toNat (by omega)
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl, hl, hwn, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, rfl, hLsb1, hLsb64, _⟩
          refine ⟨_, symAlu64Imm (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h1 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self, evalUbfx64, lsb, sext32To64_and63_of_range (by omega) hLsb64, hw.2.2])
    | _, _ => none

/-- Rule 14: `shiftAdd64` (3-slot dead-temp Form A, 3-slot out-of-place Form B, 2-slot dead-idx Form C). -/
def matchShiftAdd64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) :=
  let m3A : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 2 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov tmp idx, .alu64Imm .lsh tmp2 shImm, .alu64Reg .add dst tmp3 =>
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ idx.toNat < 11 ∧ tmp.toNat < 10 ∧
        tmp = tmp2 ∧ tmp = tmp3 ∧ tmp ≠ dst ∧ 1 ≤ shImm.toInt ∧ shImm.toInt ≤ 3)
      let ⟨hDead⟩ ← guardP (isRegDeadAt live p1.numSlots (pc + 3) tmp = true)
      let sh := shImm.toInt.toNat
      some <| mkCertPureChain (.macroOp .shiftAdd64 3 3 3 dst dst idx 0 sh.toUInt32 0) 3 dst
        (fun rf => evalShiftAdd64 (rf dst) (rf idx) sh) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun j hj => by match j with
          | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | 2 => simp [h2, pureWriteDst?] | _ + 3 => omega)
        ⟨2, by omega, by rw [h2]; rfl⟩
        (fun {_ _ _} _ hPc => by
          have hs : sh.toUInt32.toNat = sh := nat_toUInt32_toNat (by rcases hOk with ⟨_, _, _, _, _, _, _, _⟩; dsimp only [sh]; omega)
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl, hs, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, hTmp, rfl, rfl, hTmpDst, hSh1, hSh3⟩
          have hTmpOk : tmp = dst ∨ (getSlotLive live p1.numSlots (pc + 3) &&& regBit tmp) = 0 :=
            Or.inr (beq_iff_eq.mp hDead)
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hTmp hTmpOk <|
            symAlu64Imm (by omega) h1 rfl (fun _ => by omega) hTmp hTmpOk <|
            symAlu64Reg (by omega) h2 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self, rfSet_ne _ _ hTmpDst.symm, evalShiftAdd64, sh,
            sext32To64_and63_of_range (by omega) (by omega : shImm.toInt < 64)])
    | _, _, _ => none
  orElseCert m3A fun _ =>
  let m3B : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 2 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst idx, .alu64Imm .lsh dst2 shImm, .alu64Reg .add dst3 base =>
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ idx.toNat < 11 ∧ base.toNat < 11 ∧
        dst = dst2 ∧ dst = dst3 ∧ dst ≠ base ∧ 1 ≤ shImm.toInt ∧ shImm.toInt ≤ 3)
      let sh := shImm.toInt.toNat
      some <| mkCertPureChain (.macroOp .shiftAdd64 3 3 3 dst base idx 0 sh.toUInt32 0) 3 dst
        (fun rf => evalShiftAdd64 (rf base) (rf idx) sh) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun j hj => by match j with
          | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | 2 => simp [h2, pureWriteDst?] | _ + 3 => omega)
        ⟨2, by omega, by rcases hOk with ⟨_, _, _, _, rfl, _, _, _⟩; rw [h2]; rfl⟩
        (fun {_ _ _} _ hPc => by
          have hs : sh.toUInt32.toNat = sh := nat_toUInt32_toNat (by rcases hOk with ⟨_, _, _, _, _, _, _, _⟩; dsimp only [sh]; omega)
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl, hs, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, rfl, rfl, hDstBase, hSh1, hSh3⟩
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
            symAlu64Imm (by omega) h1 rfl (fun _ => by omega) hDst (Or.inl rfl) <|
            symAlu64Reg (by omega) h2 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self, rfSet_ne _ _ hDstBase.symm, evalShiftAdd64, sh,
            sext32To64_and63_of_range (by omega) (by omega : shImm.toInt < 64)]
          exact UInt64.add_comm _ _)
    | _, _, _ => none
  orElseCert m3B fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
    | .alu64Imm .lsh idx shImm, .alu64Reg .add dst idx2 =>
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ idx.toNat < 10 ∧ idx = idx2 ∧ idx ≠ dst ∧
        1 ≤ shImm.toInt ∧ shImm.toInt ≤ 3)
      let ⟨hDead⟩ ← guardP (isRegDeadAt live p1.numSlots (pc + 2) idx = true)
      let sh := shImm.toInt.toNat
      some <| mkCertPureChain (.macroOp .shiftAdd64 2 2 2 dst dst idx 0 sh.toUInt32 0) 2 dst
        (fun rf => evalShiftAdd64 (rf dst) (rf idx) sh) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | _ + 2 => omega)
        ⟨1, by omega, by rw [h1]; rfl⟩
        (fun {_ _ _} _ hPc => by
          have hs : sh.toUInt32.toNat = sh := nat_toUInt32_toNat (by rcases hOk with ⟨_, _, _, _, _, _⟩; dsimp only [sh]; omega)
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl, hs, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, hIdx, rfl, hIdxDst, hSh1, hSh3⟩
          have hIdxOk : idx = dst ∨ (getSlotLive live p1.numSlots (pc + 2) &&& regBit idx) = 0 :=
            Or.inr (beq_iff_eq.mp hDead)
          refine ⟨_, symAlu64Imm (by omega) h0 rfl (fun _ => rfl) hIdx hIdxOk <|
            symAlu64Reg (by omega) h1 rfl (fun h => by omega) hDst (Or.inl rfl) <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self, rfSet_ne _ _ hIdxDst.symm, evalShiftAdd64, sh,
            sext32To64_and63_of_range (by omega) (by omega : shImm.toInt < 64)])
    | _, _ => none

/-- Rule 15: `leaImm64` (2-slot `mov64 dst, src; add64/sub64 dst, imm`). -/
def matchLeaImm64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
  let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
  match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
  | .alu64Reg .mov dst src, .alu64Imm .add dst2 imm =>
    let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ src.toNat < 11 ∧ dst = dst2 ∧ dst ≠ src)
    some <| mkCertPureChain (.macroOp .leaImm64 2 2 2 dst src 0 0 imm.toUInt32 0) 2 dst
      (fun rf => rf src + sext32To64 imm) (by omega) hEnd
      (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
      (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | _ + 2 => omega)
      ⟨1, by omega, by rcases hOk with ⟨_, _, rfl, _⟩; rw [h1]; rfl⟩
      (fun {_ _ _} _ hPc => by
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl, int32_ofUInt32_toUInt32, hPc]; rfl)
      (fun rf => by
        rcases hOk with ⟨hDst, _, rfl, _⟩
        exact ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
          symAlu64Imm (by omega) h1 rfl (fun h => by omega) hDst (Or.inl rfl) <|
          by simpa [Nat.add_assoc] using symDone, by simp [rfSet]⟩)
  | .alu64Reg .mov dst src, .alu64Imm .sub dst2 imm =>
    let ⟨hOk⟩ ← guardP (p1.version.swapSubImm = false ∧ dst.toNat < 10 ∧ src.toNat < 11 ∧
      dst = dst2 ∧ dst ≠ src ∧ imm.toInt > -2147483648)
    some <| mkCertPureChain (.macroOp .leaImm64 2 2 2 dst src 0 0 (-imm).toUInt32 0) 2 dst
      (fun rf => rf src + sext32To64 (-imm)) (by omega) hEnd
      (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.2.1
      (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | 1 => simp [h1, pureWriteDst?] | _ + 2 => omega)
      ⟨1, by omega, by rcases hOk with ⟨_, _, _, rfl, _, _⟩; rw [h1]; rfl⟩
      (fun {_ _ _} _ hPc => by
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl, int32_ofUInt32_toUInt32, hPc]; rfl)
      (fun rf => by
        rcases hOk with ⟨hNoSwap, hDst, _, rfl, _, hGt⟩
        have hSub : evalAlu64 p1.version .sub true (rfSet rf dst (rf src) dst) (sext32To64 imm) =
            some (rf src - sext32To64 imm) := by simp [evalAlu64, hNoSwap, rfSet_self]
        exact ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst (Or.inl rfl) <|
          symAlu64Imm (by omega) h1 hSub (fun h => by omega) hDst (Or.inl rfl) <|
          by simpa [Nat.add_assoc] using symDone, by rw [rfSet_self, sext32To64_neg_imm _ hGt]⟩)
  | _, _ => none

/-- Rule 19: `constUdiv64` (1-slot constant unsigned 64-bit div/mod with exact `enablePqr` semantics). -/
def matchConstUdiv64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 1 ≤ p1.numSlots)
  match h0 : p1.getSlot pc with
  | .alu64Imm aop dst imm =>
    let ⟨hAop⟩ ← guardP (aop = .div ∨ aop = .mod)
    let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ imm.toUInt32 ≠ 0)
    let isMod := aop == .mod
    let arg0 : UInt32 := (if isMod then 1 else 0) ||| (if p1.version.enablePqr then 2 else 0)
    let d : UInt64 := if p1.version.enablePqr then imm.toUInt32.toUInt64 else sext32To64 imm
    let valFn (rf : Reg → UInt64) : UInt64 := if isMod then rf dst % d else rf dst / d
    some <| mkCertPureChain (.macroOp .constUdiv64 1 1 1 dst 0 0 0 arg0 imm.toUInt32) 1 dst valFn
      (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
      (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | _ + 1 => omega)
      ⟨0, by omega, by rw [Nat.add_zero, h0]; rfl⟩
      (fun {_ _ _} _ hPc => by
        have hdInfo := constUdiv64_imm_div hOk.2
        have hdNe0 : (if p1.version.enablePqr = true then imm.toUInt32.toUInt64 else sext32To64 imm) ≠ 0 := by
          cases p1.version.enablePqr <;> simp [hdInfo.2.1, hdInfo.2.2]
        have h1 : ((arg0 &&& 1) == 1) = isMod := by dsimp only [arg0, isMod]; cases aop <;> cases p1.version.enablePqr <;> decide
        have h2 : (((arg0 >>> 1) &&& 1) == 1) = p1.version.enablePqr := by dsimp only [arg0, isMod]; cases aop <;> cases p1.version.enablePqr <;> decide
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 1 = 1 from rfl, h1, h2,
          int32_ofUInt32_toUInt32, beq_false_of_ne hdNe0, Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
      (fun rf => by
        have hdInfo := constUdiv64_imm_div hOk.2
        have hEv : evalAlu64 p1.version aop true (rf dst) (sext32To64 imm) = some (valFn rf) := by
          rcases hAop with rfl | rfl <;> cases hpqr : p1.version.enablePqr <;>
            simp only [evalAlu64, valFn, isMod, d, hpqr, hdInfo.1, Bool.true_and,
              show (AluOp.div == .mod) = false from rfl, show (AluOp.mod == .mod) = true from rfl,
              beq_false_of_ne hdInfo.2.1, beq_false_of_ne hdInfo.2.2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, symAlu64Imm (by omega) h0 hEv (fun h => by omega) hOk.1 (Or.inl rfl) symDone, by simp [rfSet]⟩)
  | _ => none

/-- Rule 20: `constUdiv32` (1-slot constant unsigned 32-bit div/mod). -/
def matchConstUdiv32 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 1 ≤ p1.numSlots)
  match h0 : p1.getSlot pc with
  | .alu32Imm aop dst imm =>
    let ⟨hAop⟩ ← guardP (aop = .div ∨ aop = .mod)
    let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ imm.toUInt32 ≠ 0)
    let isMod := aop == .mod
    let arg0 : UInt32 := if isMod then 1 else 0
    let valFn (rf : Reg → UInt64) : UInt64 :=
      (if isMod then (rf dst).toUInt32 % imm.toUInt32 else (rf dst).toUInt32 / imm.toUInt32).toUInt64
    some <| mkCertPureChain (.macroOp .constUdiv32 1 1 1 dst 0 0 0 arg0 imm.toUInt32) 1 dst valFn
      (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
      (fun j hj => by match j with | 0 => simp [h0, pureWriteDst?] | _ + 1 => omega)
      ⟨0, by omega, by rw [Nat.add_zero, h0]; rfl⟩
      (fun {_ _ _} _ hPc => by
        have h1 : ((arg0 &&& 1) == 1) = isMod := by dsimp only [arg0, isMod]; cases aop <;> decide
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 1 = 1 from rfl, h1,
          beq_false_of_ne hOk.2, Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
      (fun rf => by
        have hEv : evalAlu32 p1.version aop true (rf dst) (sext32To64 imm) = some (valFn rf) := by
          rcases hAop with rfl | rfl <;>
            simp only [evalAlu32, valFn, isMod,
              show (AluOp.div == .mod) = false from rfl, show (AluOp.mod == .mod) = true from rfl,
              sext32To64_toUInt32, beq_false_of_ne hOk.2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, symAlu32Imm (by omega) h0 hEv (fun h => by omega) hOk.1 (Or.inl rfl) symDone, by simp [rfSet]⟩)
  | _ => none

end StraightLineRules

/-! ## 3. Window-Pair, Pubkey-Equality, & Fused-Cmp-Branch Rules (4 Rules) -/

section SpecializedRules

/-- For an uninstalled window, infer the minimum guard from the scalar
    access. Packed execution takes the original fault-precise fallback.
    An installed window must agree with the original base and displacement. -/
@[inline] def spanFact (e : WinExpect) (base : Reg) (off : Int16) (d : UInt16)
    (bytes : Nat) (wr : Bool) : Option { wf : WinFact // e.le (.exact wf) } :=
  match e with
  | .any => none
  | .exact wf => some ⟨wf, rfl⟩
  | .empty => some ⟨⟨base, Int32.ofInt (off.toInt - d.toNat), (d.toNat + bytes).toUInt32, wr⟩, trivial⟩

/-- Rule 16: `winLoadPair64` (2-slot adjacent `.b8` `fastWinLoad` pair under dominating window fact). -/
def matchWinLoadPair64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) (curWin : WinExpect × WinExpect) (hWinEq : curWin = winSpecAt p1 pc) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
  let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
  match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
  | .fastWinLoad ws .b8 dst1 base off1 d1, .fastWinLoad ws2 .b8 dst2 base2 off2 d2 =>
    let ⟨hOk⟩ ← guardP (ws.toNat < 2 ∧ ws = ws2 ∧ base = base2 ∧
      dst1.toNat < 10 ∧ dst2.toNat < 10 ∧ base.toNat < 11 ∧
      dst1 ≠ base ∧ dst1 ≠ dst2 ∧ off2.toInt = off1.toInt + 8 ∧ d2.toNat = d1.toNat + 8)
    let ⟨wf, hw⟩ ← spanFact (winPairGet curWin ws) base off1 d1 16 false
    let ⟨hWf⟩ ← guardP (wf.baseReg = base ∧ wf.minOff.toInt + (d1.toNat : Int) = off1.toInt)
    some <| mkCertWinLoadPair64 ws dst1 dst2 base off1 off2 d1 d2 wf hEnd
      hOk.1 hOk.2.2.2.1 hOk.2.2.2.2.1 hOk.2.2.2.2.2.1
      hOk.2.2.2.2.2.2.1 hOk.2.2.2.2.2.2.2.1 hOk.2.2.2.2.2.2.2.2.1 hOk.2.2.2.2.2.2.2.2.2
      (by rw [← hWinEq]; exact hw) hWf.1 hWf.2 h0
      (by rcases hOk with ⟨_, rfl, rfl, _, _, _, _, _, _, _⟩; exact h1)
  | _, _ => none

/-- Rule 17: `winStorePair64` (2-slot adjacent `.b8` `fastWinStoreReg` pair under dominating window fact). -/
def matchWinStorePair64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) (curWin : WinExpect × WinExpect) (hWinEq : curWin = winSpecAt p1 pc) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
  let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
  match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
  | .fastWinStoreReg ws .b8 base src1 off1 d1, .fastWinStoreReg ws2 .b8 base2 src2 off2 d2 =>
    let ⟨hOk⟩ ← guardP (ws.toNat < 2 ∧ ws = ws2 ∧ base = base2 ∧
      base.toNat < 11 ∧ src1.toNat < 11 ∧ src2.toNat < 11 ∧
      off2.toInt = off1.toInt + 8 ∧ d2.toNat = d1.toNat + 8)
    let ⟨wf, hw⟩ ← spanFact (winPairGet curWin ws) base off1 d1 16 true
    let ⟨hWf⟩ ← guardP (wf.baseReg = base ∧ wf.minOff.toInt + (d1.toNat : Int) = off1.toInt)
    some <| mkCertWinStorePair64 ws base src1 src2 off1 off2 d1 d2 wf hEnd
      hOk.1 hOk.2.2.2.1 hOk.2.2.2.2.1 hOk.2.2.2.2.2.1 hOk.2.2.2.2.2.2.1 hOk.2.2.2.2.2.2.2
      (by rw [← hWinEq]; exact hw) hWf.1 hWf.2 h0
      (by rcases hOk with ⟨_, rfl, rfl, _, _, _, _, _⟩; exact h1)
  | _, _ => none

/-- Rule 1: `pubkeyEqBranch` (16-slot branchless 32-byte `Pubkey` equality/inequality compare + branch). -/
def matchPubkeyEqBranch (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) (curWin : WinExpect × WinExpect) (hWinEq : curWin = winSpecAt p1 pc) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 16 ≤ p1.numSlots)
  let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 15 = true)
  let ⟨wsA, tA0, baseA, offA0, dA0, ⟨hs0⟩⟩ ← viewFastWinLoadB8 (p1.getSlot pc)
  let ⟨wsB, tB0, baseB, offB0, dB0, ⟨hs1⟩⟩ ← viewFastWinLoadB8 (p1.getSlot (pc + 1))
  let ⟨xop0, xA0, xB0, ⟨hs2⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 2))
  let ⟨wsA1, tA1, baseA1, offA1, dA1, ⟨hs3⟩⟩ ← viewFastWinLoadB8 (p1.getSlot (pc + 3))
  let ⟨wsB1, tB1, baseB1, offB1, dB1, ⟨hs4⟩⟩ ← viewFastWinLoadB8 (p1.getSlot (pc + 4))
  let ⟨xop1, xA1, xB1, ⟨hs5⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 5))
  let ⟨oop1, oA0, o1, ⟨hs6⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 6))
  let ⟨wsA2, tA2, baseA2, offA2, dA2, ⟨hs7⟩⟩ ← viewFastWinLoadB8 (p1.getSlot (pc + 7))
  let ⟨wsB2, tB2, baseB2, offB2, dB2, ⟨hs8⟩⟩ ← viewFastWinLoadB8 (p1.getSlot (pc + 8))
  let ⟨xop2, xA2, xB2, ⟨hs9⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 9))
  let ⟨oop2, oA0', o2, ⟨hs10⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 10))
  let ⟨wsA3, tA3, baseA3, offA3, dA3, ⟨hs11⟩⟩ ← viewFastWinLoadB8 (p1.getSlot (pc + 11))
  let ⟨wsB3, tB3, baseB3, offB3, dB3, ⟨hs12⟩⟩ ← viewFastWinLoadB8 (p1.getSlot (pc + 12))
  let ⟨xop3, xA3, xB3, ⟨hs13⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 13))
  let ⟨oop3, oA0'', o3, ⟨hs14⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 14))
  let ⟨cond, brReg, brOff, ⟨hs15⟩⟩ ← viewJcc64ImmZero (p1.getSlot (pc + 15))
  let ⟨hOps⟩ ← guardP (xop0 = .xor ∧ xop1 = .xor ∧ oop1 = .or ∧ xop2 = .xor ∧ oop2 = .or ∧ xop3 = .xor ∧ oop3 = .or)
  let ⟨hWs⟩ ← guardP (wsA.toNat < 2 ∧ wsB.toNat < 2 ∧ (cond = .eq ∨ cond = .ne))
  let ⟨hEqs⟩ ← guardP (
    wsA = wsA1 ∧ wsA = wsA2 ∧ wsA = wsA3 ∧ wsB = wsB1 ∧ wsB = wsB2 ∧ wsB = wsB3 ∧
    baseA = baseA1 ∧ baseA = baseA2 ∧ baseA = baseA3 ∧ baseB = baseB1 ∧ baseB = baseB2 ∧ baseB = baseB3)
  let ⟨hOrders⟩ ← guardP (BothOrders tA0 tB0 xA0 xB0 ∧
    BothOrders tA1 tB1 xA1 xB1 ∧
    BothOrders xA0 xA1 oA0 o1 ∧
    BothOrders tA2 tB2 xA2 xB2 ∧
    BothOrders oA0 xA2 oA0' o2 ∧
    BothOrders tA3 tB3 xA3 xB3 ∧
    BothOrders oA0' xA3 oA0'' o3)
  let ⟨hBr⟩ ← guardP (oA0'' = brReg)
  let ⟨hOffA⟩ ← guardP (offA1.toInt = offA0.toInt + 8 ∧ offA2.toInt = offA0.toInt + 16 ∧ offA3.toInt = offA0.toInt + 24)
  let ⟨hOffB⟩ ← guardP (offB1.toInt = offB0.toInt + 8 ∧ offB2.toInt = offB0.toInt + 16 ∧ offB3.toInt = offB0.toInt + 24)
  let ⟨_⟩ ← guardP (dA1.toNat = dA0.toNat + 8 ∧ dA2.toNat = dA0.toNat + 16 ∧ dA3.toNat = dA0.toNat + 24 ∧
    dB1.toNat = dB0.toNat + 8 ∧ dB2.toNat = dB0.toNat + 16 ∧ dB3.toNat = dB0.toNat + 24)
  let ⟨hBase⟩ ← guardP (baseA.toNat < 11 ∧ baseB.toNat < 11)
  let ⟨hTemps⟩ ← guardP (tA0.toNat < 10 ∧ tB0.toNat < 10 ∧ tA1.toNat < 10 ∧ tB1.toNat < 10 ∧
    tA2.toNat < 10 ∧ tB2.toNat < 10 ∧ tA3.toNat < 10 ∧ tB3.toNat < 10)
  let ⟨hDisj⟩ ← guardP ((tA0 ≠ baseA ∧ tA0 ≠ baseB) ∧
    (tB0 ≠ baseA ∧ tB0 ≠ baseB ∧ tB0 ≠ tA0) ∧
    (tA1 ≠ baseA ∧ tA1 ≠ baseB ∧ tA1 ≠ xA0) ∧
    (tB1 ≠ baseA ∧ tB1 ≠ baseB ∧ tB1 ≠ xA0 ∧ tB1 ≠ tA1) ∧
    (tA2 ≠ baseA ∧ tA2 ≠ baseB ∧ tA2 ≠ oA0) ∧
    (tB2 ≠ baseA ∧ tB2 ≠ baseB ∧ tB2 ≠ oA0 ∧ tB2 ≠ tA2) ∧
    (tA3 ≠ baseA ∧ tA3 ≠ baseB ∧ tA3 ≠ oA0') ∧
    (tB3 ≠ baseA ∧ tB3 ≠ baseB ∧ tB3 ≠ oA0' ∧ tB3 ≠ tA3))
  let ⟨_⟩ ← guardP (wsA ≠ wsB)
  let ⟨wfA, hwA⟩ ← spanFact (winPairGet curWin wsA) baseA offA0 dA0 32 false
  let ⟨wfB, hwB⟩ ← spanFact (winPairGet curWin wsB) baseB offB0 dB0 32 false
  let ⟨hWfA⟩ ← guardP (wfA.baseReg = baseA ∧ wfA.minOff.toInt + (dA0.toNat : Int) = offA0.toInt ∧ dA0.toNat + 32 ≤ wfA.span.toNat)
  let ⟨hWfB⟩ ← guardP (wfB.baseReg = baseB ∧ wfB.minOff.toInt + (dB0.toNat : Int) = offB0.toInt ∧ dB0.toNat + 32 ≤ wfB.span.toNat)
  let tgt := ((pc : Int) + 16 + brOff.toInt).toNat
  let fall := pc + 16
  let allDeadP (q : Nat) : Prop :=
    isRegDeadAt live p1.numSlots q tA0 = true ∧ isRegDeadAt live p1.numSlots q tB0 = true ∧
    isRegDeadAt live p1.numSlots q tA1 = true ∧ isRegDeadAt live p1.numSlots q tB1 = true ∧
    isRegDeadAt live p1.numSlots q tA2 = true ∧ isRegDeadAt live p1.numSlots q tB2 = true ∧
    isRegDeadAt live p1.numSlots q tA3 = true ∧ isRegDeadAt live p1.numSlots q tB3 = true
  let ⟨hDeadBoth⟩ ← guardP (allDeadP tgt ∧ allDeadP fall)
  some <| mkCertPubkeyEqBranch wsA wsB baseA baseB tA0 tB0 tA1 tB1 tA2 tB2 tA3 tB3
    xA0 xB0 xA1 xB1 oA0 o1 xA2 xB2 oA0' o2 xA3 xB3 oA0'' o3 hOrders
    offA0 offA1 offA2 offA3 offB0 offB1 offB2 offB3 dA0 dA1 dA2 dA3 dB0 dB1 dB2 dB3
    cond brOff wfA wfB hEnd hWs.1 hWs.2.1 hWs.2.2 hOffA hOffB hBase hTemps hDisj
    (by rw [← hWinEq]; exact hwA) (by rw [← hWinEq]; exact hwB) hWfA hWfB
    (fun q hq => hq.elim (fun h => h ▸ hDeadBoth.1) (fun h => h ▸ hDeadBoth.2))
    (by
      rcases hOps with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases hEqs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      subst brReg
      exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15⟩)

/-- Rule 18: `.fusedCmpBranch` (all 4 `(is32, isImm)` variants of 2-slot pure flag-ALU + Jcc on dead `dst`).
    Deadness of `dst` is the fusion policy for every op. Soundness needs it only for `and`, whose
    fused form does not write `dst`; the certificate takes it under `fusedWritesDst aop = false`. -/
def matchFusedCmpBranch (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
  let ⟨_⟩ ← guardP (noInteriorLeaders p1 pc 1 = true)
  match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1) with
  | .alu64Imm aop dst aluImm, .jcc64Imm cond dst2 brOff cmpImm =>
    let ⟨hOk⟩ ← guardP (isFlagAluOp aop = true ∧ dst.toNat < 10 ∧ dst = dst2 ∧ cmpImm = 0 ∧ cond ≠ .set ∧
      isRegDeadAt live p1.numSlots (jumpTargetPc (pc + 1) brOff) dst = true ∧
      isRegDeadAt live p1.numSlots (pc + 2) dst = true)
    some <| mkCertFusedCmpBranch false true aop cond dst 0 brOff aluImm cmpImm hEnd
      hOk.1 hOk.2.1 (by decide) (fun _ => hOk.2.2.2.2.2.1) (fun _ => hOk.2.2.2.2.2.2) h0
      (by rcases hOk with ⟨_, _, rfl, _, _, _, _⟩; exact h1)
  | .alu64Reg aop dst src, .jcc64Imm cond dst2 brOff cmpImm =>
    let ⟨hOk⟩ ← guardP (isFlagAluOp aop = true ∧ dst.toNat < 10 ∧ src.toNat < 11 ∧ dst = dst2 ∧ cmpImm = 0 ∧ cond ≠ .set ∧
      isRegDeadAt live p1.numSlots (jumpTargetPc (pc + 1) brOff) dst = true ∧
      isRegDeadAt live p1.numSlots (pc + 2) dst = true)
    some <| mkCertFusedCmpBranch false false aop cond dst src brOff 0 cmpImm hEnd
      hOk.1 hOk.2.1 hOk.2.2.1 (fun _ => hOk.2.2.2.2.2.2.1) (fun _ => hOk.2.2.2.2.2.2.2) h0
      (by rcases hOk with ⟨_, _, _, rfl, _, _, _, _⟩; exact h1)
  | .alu32Imm aop dst aluImm, .jcc32Imm cond dst2 brOff cmpImm =>
    let ⟨hOk⟩ ← guardP (isFlagAluOp aop = true ∧ dst.toNat < 10 ∧ dst = dst2 ∧ cmpImm = 0 ∧ cond ≠ .set ∧
      isRegDeadAt live p1.numSlots (jumpTargetPc (pc + 1) brOff) dst = true ∧
      isRegDeadAt live p1.numSlots (pc + 2) dst = true)
    some <| mkCertFusedCmpBranch true true aop cond dst 0 brOff aluImm cmpImm hEnd
      hOk.1 hOk.2.1 (by decide) (fun _ => hOk.2.2.2.2.2.1) (fun _ => hOk.2.2.2.2.2.2) h0
      (by rcases hOk with ⟨_, _, rfl, _, _, _, _⟩; exact h1)
  | .alu32Reg aop dst src, .jcc32Imm cond dst2 brOff cmpImm =>
    let ⟨hOk⟩ ← guardP (isFlagAluOp aop = true ∧ dst.toNat < 10 ∧ src.toNat < 11 ∧ dst = dst2 ∧ cmpImm = 0 ∧ cond ≠ .set ∧
      isRegDeadAt live p1.numSlots (jumpTargetPc (pc + 1) brOff) dst = true ∧
      isRegDeadAt live p1.numSlots (pc + 2) dst = true)
    some <| mkCertFusedCmpBranch true false aop cond dst src brOff 0 cmpImm hEnd
      hOk.1 hOk.2.1 hOk.2.2.1 (fun _ => hOk.2.2.2.2.2.2.1) (fun _ => hOk.2.2.2.2.2.2.2) h0
      (by rcases hOk with ⟨_, _, _, rfl, _, _, _, _⟩; exact h1)
  | _, _ => none

end SpecializedRules

/-! ## 4. Tag-Indexed Certified Scanner & Exported Verified Passes -/

/-- The rule for each opcode, by priority. Every rule has one cost on every path. An idiom of a branch around a move (`cond ? 1 : 0`, minimum,
    maximum, saturating difference) costs a guest less on one path than on the other, so a block that holds one has no fixed cost, cannot be
    replayed from the shared cold stream, and needs a replay of its own in native code: about 1 KB each and a third of the image of a large
    program, for idioms that hardly ever run. They stay branches. -/
def scanCandidate (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16) (live : ByteArray) : CertifiedScanner p1 fl exitMask live :=
  fun pc curWin hWinEq =>
    match p1.getSlot pc with
    | .fastWinLoad _ _ _ _ _ _ =>
      orElseCert (matchPubkeyEqBranch p1 fl exitMask live pc curWin hWinEq) fun _ =>
        matchWinLoadPair64 p1 fl exitMask live pc curWin hWinEq
    | .fastWinStoreReg _ _ _ _ _ _ =>
      matchWinStorePair64 p1 fl exitMask live pc curWin hWinEq
    | .alu64Reg .mov _ _ =>
      -- What starts with a move goes on with an immediate operand.
      match p1.getSlot (pc + 1) with
      | .alu64Imm _ _ _ | .alu32Imm _ _ _ =>
        orElseCert (matchRot64Imm p1 fl exitMask live pc) fun _ =>
        orElseCert (matchRot32Imm p1 fl exitMask live pc) fun _ =>
        orElseCert (matchZextShift64 p1 fl exitMask live pc) fun _ =>
        orElseCert (matchSextShift64 p1 fl exitMask live pc) fun _ =>
        orElseCert (matchUbfx64 p1 fl exitMask live pc) fun _ =>
        orElseCert (matchShiftAdd64 p1 fl exitMask live pc) fun _ =>
          matchLeaImm64 p1 fl exitMask live pc
      | _ => none
    | .alu32Reg .mov _ _ =>
      matchRot32Imm p1 fl exitMask live pc
    | .alu64Imm .mov _ _ | .alu32Imm .mov _ _ => none
    | .alu64Imm .lsh _ _ =>
      orElseCert (matchZextShift64 p1 fl exitMask live pc) fun _ =>
      orElseCert (matchSextShift64 p1 fl exitMask live pc) fun _ =>
        matchShiftAdd64 p1 fl exitMask live pc
    | .alu64Imm .rsh _ _ =>
      matchUbfx64 p1 fl exitMask live pc
    | .alu64Imm .div _ _ | .alu64Imm .mod _ _ =>
      matchConstUdiv64 p1 fl exitMask live pc
    | .alu32Imm .div _ _ | .alu32Imm .mod _ _ =>
      matchConstUdiv32 p1 fl exitMask live pc
    | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _ =>
      matchFusedCmpBranch p1 fl exitMask live pc
    | _ => none

/-- A rewrite needs every direct branch to miss the interior of its span. The
    leader set alone does not say so: a target can have moved to raw `callx` dispatch, or been
    dropped from the leaders by specialization. The edge counts of `flow` decide it for every
    program. -/
def scanMacroAt (p : PackedIrProg) (fl : ProgFlags) (mask : UInt16)
    (live : ByteArray) (flow : ExactFlow) : CertifiedScanner p fl mask live :=
  fun pc win hw => do
    let r ← scanCandidate p fl mask live pc win hw
    if diamondInteriorSafe p flow pc r.span 0 then some r else none

/-- Minimal `CfgSummary` containing `(numBlocks, blockStart, blockEnd, pcToBlock)` for `buildExactFlow`
    (skips successor scanning, RPO DFS, and full-sweep liveness while staying 100% kernel-`decide` reducible). -/
def buildFlowBlocksOnlyCfg (p : PackedIrProg) : CfgSummary :=
  let n := p.numSlots
  let (starts, ends, p2b) := partitionBlocksLoop (Trjitt.Backend.Reach.directView p) n 0 #[] #[] (zeroByteArray (4 * n))
  { numBlocks := starts.size, blockStart := starts, blockEnd := ends, pcToBlock := p2b,
    rpoOrder := #[], predCount := ByteArray.empty, singlePred := ByteArray.empty,
    liveIn := ByteArray.empty, liveOut := ByteArray.empty,
    hasInternalCalls := false, hasSyscalls := false, hasCallReg := false }

/-- Arity-1 concrete-return runner hoisting `buildExactFlow` ONCE per program `p`
    (prevents Lean 4 LCNF arity-7 closure merging from sinking `buildExactFlow` inside the per-slot `pc` loop!). -/
def runMacroAndBranchFusion (p : PackedIrProg) : PackedIrProg :=
  let fl := scanProgFlags p
  let flow : ExactFlow :=
    if fl.hasMacroOp || p.slots.size != 16 * p.numSlots then default
    else buildExactFlow p (buildFlowBlocksOnlyCfg p)
  if p.slots.size = 16 * p.numSlots then
    applyCertifiedScannerWithFlags
      (fun p1 fl1 exitMask live => scanMacroAt p1 fl1 exitMask live flow) p fl rfl
  else p

/-- **Verified Single-Pass Macro & Branch Fusion Pass (`macroAndBranchFusionPass`):**
    Fuses the 12 `MacroKind`s of fixed cost + `.fusedCmpBranch` in one greedy left-to-right pass over
    `FastLiveness`-accelerated backward liveness and `O(1)` dominating window specs. -/
def macroAndBranchFusionPass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "macroAndBranchFusion"
  run        := runMacroAndBranchFusion
  entryPc_eq := fun p => by
    unfold runMacroAndBranchFusion
    exact (applyCertifiedScanner_sound _ p).1
  wf         := fun p => by
    unfold runMacroAndBranchFusion
    exact (applyCertifiedScanner_sound _ p).2.2.1
  sound      := fun p => by
    unfold runMacroAndBranchFusion
    exact (applyCertifiedScanner_sound _ p).2.2.2

theorem macroAndBranchFusionPass_numSlots_eq (p : PackedIrProg) :
    (macroAndBranchFusionPass.run p).numSlots = p.numSlots := by
  dsimp only [macroAndBranchFusionPass, runMacroAndBranchFusion]
  exact (applyCertifiedScanner_sound _ p).2.1

/-! ## 6. Concrete Non-Vacuity Tests & Axiom-Cleanliness Gates -/

section NonVacuity

private def mkTestProg (ops : List IrOpView) (leaders : List Nat := [0]) : PackedIrProg :=
  let n := ops.length
  let base : PackedIrProg := {
    version := .v2
    cfg := default
    entryPc := 0
    numSlots := n
    slots := zeroByteArray (16 * n)
    rawText := zeroByteArray (8 * n)
    leaders := leaders.foldl (fun bs idx => bs.set idx) (BitSet.empty n)
  }
  (ops.zipIdx).foldl (fun p (op, idx) => p.setSlot idx op) base

/-- Non-vacuity 1: `leaImm64` fires on `mov64 r1, r2; add64 r1, 16; exit`. -/
theorem nonvac_leaImm64 :
    (macroAndBranchFusionPass.run
      (mkTestProg [.alu64Reg .mov 1 2, .alu64Imm .add 1 16, .exit])).getSlot 0 =
    .macroOp .leaImm64 2 2 2 1 2 0 0 16 0 := by decide

/-- Non-vacuity 2: `zextShift64` fires on `lsh64 r1, 32; rsh64 r1, 32; exit`. -/
theorem nonvac_zextShift64 :
    (macroAndBranchFusionPass.run
      (mkTestProg [.alu64Imm .lsh 1 32, .alu64Imm .rsh 1 32, .exit])).getSlot 0 =
    .macroOp .zextShift64 2 2 2 1 1 0 0 32 0 := by decide

/-- Non-vacuity 3: `constUdiv64` fires on `div64 r1, 10; exit`. -/
theorem nonvac_constUdiv64 :
    (macroAndBranchFusionPass.run
      (mkTestProg [.alu64Imm .div 1 10, .exit])).getSlot 0 =
    .macroOp .constUdiv64 1 1 1 1 0 0 0 2 10 := by decide

/-- Non-vacuity 5: `fusedCmpBranch` fires on `and64 r1, 7; jeq r1, 0, +1; mov64 r0, 1; exit` (with `r1` dead). -/
theorem nonvac_fusedCmpBranch :
    (macroAndBranchFusionPass.run
      (mkTestProg [.alu64Imm .and 1 7, .jcc64Imm .eq 1 1 0, .alu64Imm .mov 0 1, .exit] [0, 2, 3])).getSlot 0 =
    .fusedCmpBranch false true .and .eq 1 0 1 7 0 := by
  dsimp only [macroAndBranchFusionPass, runMacroAndBranchFusion, applyCertifiedScannerWithFlags, computeVerifiedLiveness]
  rw [livenessFixpoint]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rw [livenessFixpoint]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by decide))]
  decide

/-- Non-vacuity 5b: `fusedCmpBranch` fires on a writing op, `add64 r1, 7; jeq r1, 0, +1; mov64 r0, 1; exit`. -/
theorem nonvac_fusedCmpBranch_add :
    (macroAndBranchFusionPass.run
      (mkTestProg [.alu64Imm .add 1 7, .jcc64Imm .eq 1 1 0, .alu64Imm .mov 0 1, .exit] [0, 2, 3])).getSlot 0 =
    .fusedCmpBranch false true .add .eq 1 0 1 7 0 := by
  dsimp only [macroAndBranchFusionPass, runMacroAndBranchFusion, applyCertifiedScannerWithFlags, computeVerifiedLiveness]
  rw [livenessFixpoint]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (by decide))]; rw [livenessFixpoint]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by decide))]
  decide

/-- A program whose leaders omit a branch target: slot 0 jumps to slot 2, inside the latch at
    slots 1 and 2. -/
private def interiorTarget : PackedIrProg :=
  mkTestProg [.jcc64Imm .eq 2 1 0, .alu64Imm .and 1 7, .jcc64Imm .eq 1 1 0, .alu64Imm .mov 0 1, .exit]
    [0, 1, 3, 4]

/-- The latch stays two ops although no leader marks its interior. -/
theorem interiorTarget_not_fused :
    (macroAndBranchFusionPass.run interiorTarget).getSlot 1 = .alu64Imm .and 1 7 := by
  decide +kernel

/-- Non-vacuity 6: `winLoadPair64` fires under a dominating `.checkedWindow`. -/
theorem nonvac_winLoadPair64 :
    (macroAndBranchFusionPass.run
      (mkTestProg [.checkedWindow 0 false 1 0 32,
                   .fastWinLoad 0 .b8 2 1 0 0,
                   .fastWinLoad 0 .b8 3 1 8 8,
                   .exit])).getSlot 1 =
    .macroOp .winLoadPair64 2 2 2 0 2 3 0 0 0 := by decide

/-- The production pipeline emits fast slots directly, without a check. -/
theorem nonvac_inferredPairs :
    (macroAndBranchFusionPass.run (mkTestProg [
      .fastWinLoad 0 .b8 2 1 (-8) 16, .fastWinLoad 0 .b8 3 1 0 24, .exit])).getSlot 0 =
      .macroOp .winLoadPair64 2 2 2 0 2 3 0 16 0 ∧
    (macroAndBranchFusionPass.run (mkTestProg [
      .fastWinStoreReg 1 .b8 1 2 0 0, .fastWinStoreReg 1 .b8 1 3 8 8, .exit])).getSlot 0 =
      .macroOp .winStorePair64 2 2 2 1 2 3 0 0 0 := by decide

end NonVacuity

#trjitt_verify_axioms nonvac_inferredPairs
#trjitt_verify_axioms nonvac_fusedCmpBranch
#trjitt_verify_axioms nonvac_fusedCmpBranch_add
#trjitt_verify_axioms interiorTarget_not_fused
#trjitt_verify_axioms spanFact
#trjitt_verify_axioms matchPubkeyEqBranch
#trjitt_verify_axioms matchRot64Imm
#trjitt_verify_axioms matchRot32Imm
#trjitt_verify_axioms matchZextShift64
#trjitt_verify_axioms matchSextShift64
#trjitt_verify_axioms matchUbfx64
#trjitt_verify_axioms matchShiftAdd64
#trjitt_verify_axioms matchLeaImm64
#trjitt_verify_axioms matchWinLoadPair64
#trjitt_verify_axioms matchWinStorePair64
#trjitt_verify_axioms matchFusedCmpBranch
#trjitt_verify_axioms matchConstUdiv64
#trjitt_verify_axioms matchConstUdiv32
#trjitt_verify_axioms scanMacroAt
#trjitt_verify_axioms macroAndBranchFusionPass
#trjitt_verify_axioms macroAndBranchFusionPass_numSlots_eq

end Trjitt.Ir
