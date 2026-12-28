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

Implements all **19 `MacroKind`s + `.fusedCmpBranch`** (20 rules, all multi-form variants) using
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

/-- The second instruction rules out most spans before decoding their
    other instructions or walking the edges into the interior. -/
private inductive Following
  | imm64 | reg64 | imm32 | branchImm64 | branchReg64 | branchImm32 | other
  deriving BEq

private def classifyFollowing : IrOpView → Following
  | .alu64Imm .. => .imm64
  | .alu64Reg .. => .reg64
  | .alu32Imm .. => .imm32
  | .jcc64Imm .. => .branchImm64
  | .jcc64Reg .. => .branchReg64
  | .jcc32Imm .. => .branchImm32
  | _ => .other

private def following (p : PackedIrProg) (pc : Nat) : Following :=
  classifyFollowing (p.getSlot (pc + 1))

@[inline] private def followingPacked (p : PackedIrProg) (pc : Nat) : Following :=
  match IrOpView.byte0 (p.getSlotRaw (pc + 1)).1 with
  | 1 => .imm64
  | 2 => .reg64
  | 3 => .imm32
  | 11 => .branchImm64
  | 12 => .branchReg64
  | 13 => .branchImm32
  | _ => .other

@[csimp] private theorem following_eq : following = followingPacked := by
  funext p pc
  unfold following followingPacked PackedIrProg.getSlot
  dsimp only
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 _ = tag
  split <;> first | rfl | (split <;> first | rfl | contradiction)

#trjitt_verify_axioms following_eq

section StraightLineRules

/-- Rule 2: `rot64Imm` (5-slot out-of-place & 4-slot in-place 64-bit immediate rotate). -/
def matchRot64Imm (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) : Option (CertifiedSpanRule p1 fl exitMask live pc) :=
  let m5 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 5 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm32) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm32) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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
    let ⟨_⟩ ← guardP ((following p1 pc == .reg64) = true)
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
  let ⟨_⟩ ← guardP ((following p1 pc == .imm64) = true)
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

/-! ## 3. Diamond & 2-Output Macro Rules (7 `MacroKind`s) -/

section DiamondRules

/-- Rule 4: `u128Add` (4-slot Form 1 & Form 2 128-bit unsigned addition). -/
def matchU128Add (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) (pc : Nat) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
  let ⟨op0, loDst, loSrc, ⟨h0⟩⟩ ← viewAlu64Reg (p1.getSlot pc)
  let ⟨hAdd0⟩ ← guardP (op0 = .add)
  let m1 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 3 = true)
    let ⟨c1, jLo, jSrc, off1, ⟨h1⟩⟩ ← viewJcc64Reg (p1.getSlot (pc + 1))
    let ⟨op2, hiDst, imm2, ⟨h2⟩⟩ ← viewAlu64Imm (p1.getSlot (pc + 2))
    let ⟨op3, hiDst2, hiSrc, ⟨h3⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 3))
    let ⟨hOps⟩ ← guardP (c1 = .ge ∧ off1 = 1 ∧ op2 = .add ∧ imm2 = 1 ∧ op3 = .add)
    let ⟨hOk⟩ ← guardP (loDst.toNat < 10 ∧ hiDst.toNat < 10 ∧ loSrc.toNat < 11 ∧ hiSrc.toNat < 11 ∧
      loDst = jLo ∧ loSrc = jSrc ∧ hiDst = hiDst2 ∧
      loDst ≠ hiDst ∧ loDst ≠ loSrc ∧ loDst ≠ hiSrc ∧ hiDst ≠ hiSrc)
    some <| mkCertPure2Out (.macroOp .u128Add 4 3 4 loDst hiDst loSrc hiSrc 0 0) 4 loDst hiDst
      (fun rf => if rf loDst + rf loSrc ≥ rf loSrc then 3 else 4)
      (fun rf k => if (decide (rf loDst + rf loSrc ≥ rf loSrc) && (k == 2)) = true then pc + 3 else pc + k)
      (fun rf => rf loDst + rf loSrc)
      (fun rf => rf hiDst + rf hiSrc + (if rf loDst + rf loSrc ≥ rf loSrc then 0 else 1))
      (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl)
      hOk.1 hOk.2.1 hOk.2.2.2.2.2.2.2.1 (fun rf => by split <;> omega)
      (winSpecAt_diamond (fun j hj => by
        match j with | 0 => rw [Nat.add_zero, h0]; rfl | 1 => rw [h1]; rfl | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
      (fun {_ _ _} _ hPc htails => by
        have ht1 : _ = IrOpView.jcc64Reg c1 jLo jSrc off1 := (htails 1 (by omega) (by omega)).trans h1
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl,
          show decodeMacroCu 4 = 4 from rfl, hPc, ht1, Bool.true_and]; rfl)
      (fun rf => by
        rcases hAdd0 with rfl
        rcases hOps with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases hOk with ⟨hLo, hHi, _, _, rfl, rfl, rfl, hLoHi, hLoS, hLoHS, hHiHS⟩
        by_cases hnc : rf loDst + rf loSrc ≥ rf loSrc
        · simp only [hnc, ↓reduceIte, decide_true, Bool.true_and]
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hLo (Or.inl rfl) <|
            symJcc64Reg (nextPc := pc + 3) (by omega) h1 (by
                simp only [evalJcc64, rfSet_self, rfSet_ne _ _ hLoS.symm, hnc, decide_true, ↓reduceIte]
                exact jumpTargetPc_add pc 1 3 _ (by decide))
              (fun _ => rfl) <|
            symAlu64Reg (by omega) h3 rfl (fun h => by omega) hHi (Or.inr rfl) <|
            by simpa [Nat.add_assoc] using symDone,
            by simp [rfSet, beq_false_of_ne hLoHi],
            by simp [rfSet, beq_false_of_ne hLoHi.symm, beq_false_of_ne hLoHS.symm]⟩
        · simp only [hnc, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hLo (Or.inl rfl) <|
            symJcc64Reg (nextPc := pc + 2) (by omega) h1 (by simp [evalJcc64, rfSet, beq_false_of_ne hLoS.symm, hnc])
              (fun _ => by omega) <|
            symAlu64Imm (by omega) h2 rfl (fun _ => by omega) hHi (Or.inr rfl) <|
            symAlu64Reg (by omega) h3 rfl (fun h => by omega) hHi (Or.inr rfl) <|
            by simpa [Nat.add_assoc] using symDone,
            by simp [rfSet, beq_false_of_ne hLoHi],
            by simp only [rfSet_self, rfSet_ne _ _ hLoHi.symm, rfSet_ne _ _ hLoHS.symm, rfSet_ne _ _ hHiHS.symm,
                 sext_one, u64_add_1_comm]⟩)
  orElseCert m1 fun _ => do
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 0 = true)
    let ⟨op1, hiDst, hiSrc, ⟨h1⟩⟩ ← viewAlu64Reg (p1.getSlot (pc + 1))
    let ⟨c2, jLo, jSrc, off2, ⟨h2⟩⟩ ← viewJcc64Reg (p1.getSlot (pc + 2))
    let ⟨op3, hiDst2, imm3, ⟨h3⟩⟩ ← viewAlu64Imm (p1.getSlot (pc + 3))
    let ⟨hOps⟩ ← guardP (op1 = .add ∧ c2 = .ge ∧ off2 = 1 ∧ op3 = .add ∧ imm3 = 1)
    let ⟨hOk⟩ ← guardP (loDst.toNat < 10 ∧ hiDst.toNat < 10 ∧ loSrc.toNat < 11 ∧ hiSrc.toNat < 11 ∧
      loDst = jLo ∧ loSrc = jSrc ∧ hiDst = hiDst2 ∧
      loDst ≠ hiDst ∧ loDst ≠ loSrc ∧ loDst ≠ hiSrc ∧ hiDst ≠ loSrc)
    some <| mkCertPure2Out (.macroOp .u128Add 4 3 4 loDst hiDst loSrc hiSrc 0 0) 4 loDst hiDst
      (fun rf => if rf loDst + rf loSrc ≥ rf loSrc then 3 else 4)
      (fun _ k => pc + k)
      (fun rf => rf loDst + rf loSrc)
      (fun rf => rf hiDst + rf hiSrc + (if rf loDst + rf loSrc ≥ rf loSrc then 0 else 1))
      (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl)
      hOk.1 hOk.2.1 hOk.2.2.2.2.2.2.2.1 (fun rf => by split <;> omega)
      (winSpecAt_diamond (fun j hj => by
        match j with | 0 => rw [Nat.add_zero, h0]; rfl | 1 => rw [h1]; rfl | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
      (fun {_ _ _} _ hPc htails => by
        have ht1 : _ = IrOpView.alu64Reg op1 hiDst hiSrc := (htails 1 (by omega) (by omega)).trans h1
        simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl,
          show decodeMacroCu 4 = 4 from rfl, hPc, ht1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl)
      (fun rf => by
        rcases hAdd0 with rfl
        rcases hOps with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases hOk with ⟨hLo, hHi, _, _, rfl, rfl, rfl, hLoHi, hLoS, hLoHS, hHiLS⟩
        by_cases hnc : rf loDst + rf loSrc ≥ rf loSrc
        · simp only [hnc, ↓reduceIte]
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hLo (Or.inl rfl) <|
            symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hHi (Or.inr rfl) <|
            symJcc64Reg (nextPc := pc + 4) (by omega) h2 (by
                simp only [evalJcc64, rfSet_ne _ _ hLoHi, rfSet_self, rfSet_ne _ _ hLoS.symm,
                  rfSet_ne _ _ hHiLS.symm, hnc, decide_true, ↓reduceIte]
                exact jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) <|
            symDone,
            by simp [rfSet, beq_false_of_ne hLoHi],
            by simp [rfSet, beq_false_of_ne hLoHi.symm, beq_false_of_ne hLoHS.symm]⟩
        · simp only [hnc, ↓reduceIte]
          refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hLo (Or.inl rfl) <|
            symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hHi (Or.inr rfl) <|
            symJcc64Reg (nextPc := pc + 3) (by omega) h2 (by simp [evalJcc64, rfSet, beq_false_of_ne hLoHi, beq_false_of_ne hLoS.symm,
              beq_false_of_ne hHiLS.symm, hnc]) (fun _ => by omega) <|
            symAlu64Imm (by omega) h3 rfl (fun h => by omega) hHi (Or.inr rfl) <|
            by simpa [Nat.add_assoc] using symDone,
            by simp [rfSet, beq_false_of_ne hLoHi],
            by simp only [rfSet_self, rfSet_ne _ _ hLoHi.symm, rfSet_ne _ _ hLoHS.symm, sext_one]⟩)

/-- Rule 5: `u128Sub` (4-slot Form 4 `isForm1=true` & Form 3 `isForm1=false` 128-bit unsigned subtraction). -/
def matchU128Sub (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) (pc : Nat) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
  let m4 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 3 = true)
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1), h3 : p1.getSlot (pc + 3) with
    | .alu64Reg .sub hiDst hiSrc, .jcc64Reg .ge loDst loSrc 1, .alu64Reg .sub loDst2 loSrc2 =>
      let ⟨h2⟩ ← viewDec1 p1.version (p1.getSlot (pc + 2)) hiDst
      let ⟨hOk⟩ ← guardP (loDst.toNat < 10 ∧ hiDst.toNat < 10 ∧ loSrc.toNat < 11 ∧ hiSrc.toNat < 11 ∧
        loDst = loDst2 ∧ loSrc = loSrc2 ∧ loDst ≠ hiDst ∧ hiDst ≠ loSrc)
      some <| mkCertPure2Out (.macroOp .u128Sub 4 3 4 loDst hiDst loSrc hiSrc 0 0) 4 loDst hiDst
        (fun rf => if decide (rf loDst ≥ rf loSrc) then 3 else 4)
        (fun rf k => match decide (rf loDst ≥ rf loSrc) with
          | true => if k == 2 then pc + 3 else pc + k | false => pc + k)
        (fun rf => rf loDst - rf loSrc)
        (fun rf => rf hiDst - rf hiSrc - (if decide (rf loDst ≥ rf loSrc) then 0 else 1))
        (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl)
        hOk.1 hOk.2.1 hOk.2.2.2.2.2.2.1 (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by
          match j with
          | 0 => rw [Nat.add_zero, h0]; rfl | 1 => rw [h1]; rfl
          | 2 => rcases h2 with h | ⟨_, h⟩ <;> rw [h] <;> rfl
          | 3 => rw [h3]; rfl | _ + 4 => omega))
        (fun {_ _ s2} _ hPc htails => by
          have ht1 : _ = IrOpView.jcc64Reg .ge loDst loSrc 1 := (htails 1 (by omega) (by omega)).trans h1
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl,
            show decodeMacroCu 4 = 4 from rfl, hPc, ht1]
          cases decide (s2.vm.getReg loDst ≥ s2.vm.getReg loSrc) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl)
        (fun rf => by
          rcases hOk with ⟨hLo, hHi, _, _, rfl, rfl, hLoHi, hHiLS⟩
          by_cases hnb : rf loDst ≥ rf loSrc
          · simp only [hnb, decide_true, ↓reduceIte]
            refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hHi (Or.inr rfl) <|
              symJcc64Reg (nextPc := pc + 3) (by omega) h1 (by
                  simp only [evalJcc64, rfSet_ne _ _ hLoHi, rfSet_ne _ _ hHiLS.symm, hnb, decide_true, ↓reduceIte]
                  exact jumpTargetPc_add pc 1 3 _ (by decide)) (fun _ => rfl) <|
              symAlu64Reg (by omega) h3 rfl (fun h => by omega) hLo (Or.inl rfl) <|
              by simpa [Nat.add_assoc] using symDone,
              by simp [rfSet, beq_false_of_ne hLoHi, beq_false_of_ne hHiLS.symm],
              by simp [rfSet, beq_false_of_ne hLoHi.symm]⟩
          · simp only [hnb, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hHi (Or.inr rfl) <|
              symJcc64Reg (nextPc := pc + 2) (by omega) h1 (by simp [evalJcc64, rfSet, beq_false_of_ne hLoHi, beq_false_of_ne hHiLS.symm, hnb])
                (fun _ => by omega) <|
              symDec1 (by omega) h2 (fun _ => by omega) hHi (Or.inr rfl) <|
              symAlu64Reg (by omega) h3 rfl (fun h => by omega) hLo (Or.inl rfl) <|
              by simpa [Nat.add_assoc] using symDone,
              by simp [rfSet, beq_false_of_ne hLoHi, beq_false_of_ne hHiLS.symm],
              by simp [rfSet, beq_false_of_ne hLoHi.symm]⟩)
    | _, _, _ => none
  orElseCert m4 fun _ => do
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 2 = true)
    match h0 : p1.getSlot pc, h2 : p1.getSlot (pc + 2), h3 : p1.getSlot (pc + 3) with
    | .jcc64Reg .ge loDst loSrc 1, .alu64Reg .sub loDst2 loSrc2, .alu64Reg .sub hiDst hiSrc =>
      let ⟨h1⟩ ← viewDec1 p1.version (p1.getSlot (pc + 1)) hiDst
      let ⟨hOk⟩ ← guardP (loDst.toNat < 10 ∧ hiDst.toNat < 10 ∧ loSrc.toNat < 11 ∧ hiSrc.toNat < 11 ∧
        loDst = loDst2 ∧ loSrc = loSrc2 ∧ loDst ≠ hiDst ∧ loDst ≠ hiSrc ∧ hiDst ≠ loSrc ∧ hiDst ≠ hiSrc)
      some <| mkCertPure2Out (.macroOp .u128Sub 4 3 4 loDst hiDst loSrc hiSrc 0 0) 4 loDst hiDst
        (fun rf => if decide (rf loDst ≥ rf loSrc) then 3 else 4)
        (fun rf k => match decide (rf loDst ≥ rf loSrc) with
          | true => if k == 1 then pc + 2 else if k == 2 then pc + 3 else pc + k
          | false => pc + k)
        (fun rf => rf loDst - rf loSrc)
        (fun rf => rf hiDst - rf hiSrc - (if decide (rf loDst ≥ rf loSrc) then 0 else 1))
        (by omega) hEnd (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl)
        hOk.1 hOk.2.1 hOk.2.2.2.2.2.2.1 (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by
          match j with
          | 0 => rw [Nat.add_zero, h0]; rfl
          | 1 => rcases h1 with h | ⟨_, h⟩ <;> rw [h] <;> rfl
          | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
        (fun {_ _ s2} _ hPc htails => by
          have ht1 := htails 1 (by omega) (by omega)
          rcases h1 with h1' | ⟨_, h1'⟩ <;>
          · simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl,
              show decodeMacroCu 4 = 4 from rfl, hPc, ht1, h1']
            cases decide (s2.vm.getReg loDst ≥ s2.vm.getReg loSrc) <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl)
        (fun rf => by
          rcases hOk with ⟨hLo, hHi, _, _, rfl, rfl, hLoHi, hLoHS, hHiLS, hHiHS⟩
          by_cases hnb : rf loDst ≥ rf loSrc
          · simp only [hnb, decide_true, ↓reduceIte]
            refine ⟨_, symJcc64Reg (nextPc := pc + 2) (by omega) h0 (by
                  simp only [evalJcc64, hnb, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 2 _ (by decide))
                (fun _ => rfl) <|
              symAlu64Reg (by omega) h2 rfl (fun _ => rfl) hLo (Or.inl rfl) <|
              symAlu64Reg (by omega) h3 rfl (fun h => by omega) hHi (Or.inr rfl) <|
              by simpa [Nat.add_assoc] using symDone,
              by simp [rfSet, beq_false_of_ne hLoHi],
              by simp [rfSet, beq_false_of_ne hLoHi.symm, beq_false_of_ne hLoHS.symm]⟩
          · simp only [hnb, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, symJcc64Reg (nextPc := pc + 1) (by omega) h0 (by simp [evalJcc64, hnb]) (fun _ => rfl) <|
              symDec1 (by omega) h1 (fun _ => by omega) hHi (Or.inr rfl) <|
              symAlu64Reg (by omega) h2 rfl (fun _ => by omega) hLo (Or.inl rfl) <|
              symAlu64Reg (by omega) h3 rfl (fun h => by omega) hHi (Or.inr rfl) <|
              by simpa [Nat.add_assoc] using symDone,
              by simp [rfSet, beq_false_of_ne hLoHi, beq_false_of_ne hHiLS.symm],
              by simp [rfSet, beq_false_of_ne hLoHi.symm, beq_false_of_ne hLoHS.symm, beq_false_of_ne hHiHS.symm,
                   u64_sub_1_comm]⟩)
    | _, _, _ => none

/-- Rule 6: `satSub64` (4-slot Forms 1, 2, 3 saturating subtraction). -/
def matchSatSub64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) (pc : Nat) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
  let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 0 = true)
  let m1 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    match h0 : p1.getSlot pc, h2 : p1.getSlot (pc + 2), h3 : p1.getSlot (pc + 3) with
    | .jcc64Reg .ge a b 2, .ja 1, .alu64Reg .sub a2 b2 =>
      let ⟨h1⟩ ← viewMovZero (p1.getSlot (pc + 1)) a
      let ⟨hOk⟩ ← guardP (a.toNat < 10 ∧ b.toNat < 11 ∧ a = a2 ∧ b = b2)
      some <| mkCertPureDiamond (.macroOp .satSub64 4 2 3 a a b 0 0 0) 4 a
        (fun rf => if rf a ≥ rf b then 2 else 3)
        (fun rf k => if rf a ≥ rf b then pc + 3 else pc + k)
        (fun rf => evalSatSub64 (rf a) (rf b)) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by
          match j with
          | 0 => rw [Nat.add_zero, h0]; rfl
          | 1 => rcases h1 with h | h <;> rw [h] <;> rfl
          | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_4, nat_beq_4_4, nat_beq_2_2,
            Bool.true_and, decide_eq_true_eq, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hA, _, rfl, rfl⟩
          by_cases hge : rf a ≥ rf b
          · simp only [hge, ↓reduceIte, evalSatSub64]
            refine ⟨_, symJcc64Reg (by omega) h0 (by
                  simp only [evalJcc64, hge, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 3 _ (by decide))
                (fun _ => rfl) <|
              symAlu64Reg (by omega) h3 rfl (fun h => by omega) hA rfl <|
              by simpa [Nat.add_assoc] using symDone, by simp [rfSet]⟩
          · simp only [hge, ↓reduceIte, evalSatSub64]
            refine ⟨_, symJcc64Reg (by omega) h0 (by simp [evalJcc64, hge]) (fun _ => rfl) <|
              symMovBool (b := false) (by omega) h1 (fun _ => by omega) hA rfl <|
              symJa (by omega) h2 (jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) <|
              symDone, by simp [rfSet]⟩)
    | _, _, _ => none
  orElseCert m1 fun _ =>
  let m2 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    match h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2), h3 : p1.getSlot (pc + 3) with
    | .jcc64Reg .lt a b 2, .alu64Reg .mov dst a2, .alu64Reg .sub dst2 b2 =>
      let ⟨h0⟩ ← viewMovZero (p1.getSlot pc) dst
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ a.toNat < 11 ∧ b.toNat < 11 ∧
        a = a2 ∧ dst = dst2 ∧ b = b2 ∧ dst ≠ a ∧ dst ≠ b)
      some <| mkCertPureDiamond (.macroOp .satSub64 4 4 2 dst a b 0 0 0) 4 dst
        (fun rf => if rf a ≥ rf b then 4 else 2) (fun _ k => pc + k)
        (fun rf => evalSatSub64 (rf a) (rf b)) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rcases h0 with h | h <;> rw [h] <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by
          match j with | 0 => rcases h0 with h | h <;> rw [Nat.add_zero, h] <;> rfl | 1 => rw [h1]; rfl | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 4 = 4 from rfl,
            show decodeMacroCu 2 = 2 from rfl, spanU8_4, nat_beq_4_4, nat_beq_4_2,
            Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, rfl, rfl, rfl, hDA, hDB⟩
          have hltIff : (rf a < rf b) ↔ ¬ (rf a ≥ rf b) := by
            simp only [ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega
          by_cases hge : rf a ≥ rf b
          · have hnlt : ¬ (rf a < rf b) := fun h => hltIff.mp h hge
            simp only [hge, ↓reduceIte, evalSatSub64]
            refine ⟨_, symMovBool (b := false) (by omega) h0 (fun _ => rfl) hDst rfl <|
              symJcc64Reg (by omega) h1 (by simp [evalJcc64, rfSet, beq_false_of_ne hDA.symm, beq_false_of_ne hDB.symm, hnlt])
                (fun _ => by omega) <|
              symAlu64Reg (by omega) h2 rfl (fun _ => by omega) hDst rfl <|
              symAlu64Reg (by omega) h3 rfl (fun h => by omega) hDst rfl <|
              by simpa [Nat.add_assoc] using symDone,
              by simp [rfSet, beq_false_of_ne hDA.symm, beq_false_of_ne hDB.symm]⟩
          · have hlt : rf a < rf b := hltIff.mpr hge
            simp only [hge, ↓reduceIte, evalSatSub64]
            refine ⟨_, symMovBool (b := false) (by omega) h0 (fun _ => rfl) hDst rfl <|
              symJcc64Reg (by omega) h1 (by
                  simp only [evalJcc64, rfSet_ne _ _ hDA.symm, rfSet_ne _ _ hDB.symm, hlt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_add pc 1 4 _ (by decide)) (fun h => by omega) <|
              symDone, by simp [rfSet]⟩)
    | _, _, _ => none
  orElseCert m2 fun _ => do
    match h0 : p1.getSlot pc, h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst a, .alu64Reg .sub dst2 b, .jcc64Reg .ge a2 b2 1 =>
      let ⟨h3⟩ ← viewMovZero (p1.getSlot (pc + 3)) dst
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ a.toNat < 11 ∧ b.toNat < 11 ∧
        dst = dst2 ∧ a = a2 ∧ b = b2 ∧ dst ≠ a ∧ dst ≠ b)
      some <| mkCertPureDiamond (.macroOp .satSub64 4 3 4 dst a b 0 0 0) 4 dst
        (fun rf => if rf a ≥ rf b then 3 else 4) (fun _ k => pc + k)
        (fun rf => evalSatSub64 (rf a) (rf b)) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by
          match j with | 0 => rw [Nat.add_zero, h0]; rfl | 1 => rw [h1]; rfl | 2 => rw [h2]; rfl | 3 => rcases h3 with h | h <;> rw [h] <;> rfl | _ + 4 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 3 = 3 from rfl,
            show decodeMacroCu 4 = 4 from rfl, spanU8_4, nat_beq_4_4, nat_beq_3_2,
            Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, rfl, rfl, rfl, hDA, hDB⟩
          by_cases hge : rf a ≥ rf b
          · simp only [hge, ↓reduceIte, evalSatSub64]
            refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl <|
              symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hDst rfl <|
              symJcc64Reg (by omega) h2 (by
                  simp only [evalJcc64, rfSet_ne _ _ hDA.symm, rfSet_ne _ _ hDB.symm, hge, decide_true, ↓reduceIte]
                  exact jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) <|
              symDone, by simp [rfSet, beq_false_of_ne hDB.symm]⟩
          · simp only [hge, ↓reduceIte, evalSatSub64]
            refine ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl <|
              symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hDst rfl <|
              symJcc64Reg (by omega) h2 (by simp [evalJcc64, rfSet, beq_false_of_ne hDA.symm, beq_false_of_ne hDB.symm, hge])
                (fun _ => by omega) <|
              symMovBool (b := false) (by omega) h3 (fun h => by omega) hDst rfl <|
              by simpa [Nat.add_assoc] using symDone, by simp [rfSet]⟩)
    | _, _, _ => none

/-- Rule 7: `uMin64` (4-slot diamond, 3-slot branch-over-mov, 2-slot in-place). -/
def matchUMin64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) (pc : Nat) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let m4 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .reg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 0 = true)
    match h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2), h3 : p1.getSlot (pc + 3) with
    | .alu64Reg .mov dst b, .ja 1, .alu64Reg .mov dst2 a =>
      let ⟨h0⟩ ← viewULtBranch (p1.getSlot pc) a b 2
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ a.toNat < 11 ∧ b.toNat < 11 ∧ dst = dst2)
      some <| mkCertPureDiamond (.macroOp .uMin64 4 2 3 dst a b 0 0 0) 4 dst
        (fun rf => if rf a < rf b then 2 else 3)
        (fun rf k => if rf a < rf b then pc + 3 else pc + k)
        (fun rf => if rf a < rf b then rf a else rf b) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rcases h0 with h | h <;> rw [h] <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rcases h0 with h | h <;> rw [Nat.add_zero, h] <;> rfl | 1 => rw [h1]; rfl | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_4, nat_beq_4_4, Bool.true_and,
            decide_eq_true_eq, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, rfl⟩
          by_cases hlt : rf a < rf b
          · simp only [hlt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf a), ?_, by simp [rfSet]⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hlt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 3 _ (by decide)) (fun _ => rfl) <|
                symAlu64Reg (by omega) h3 rfl (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hlt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 3 _ (by decide)) (fun _ => rfl) <|
                symAlu64Reg (by omega) h3 rfl (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone
          · simp only [hlt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf b), ?_, by simp [rfSet]⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hlt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hDst rfl <|
                symJa (by omega) h2 (jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) symDone
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hlt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hDst rfl <|
                symJa (by omega) h2 (jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) symDone)
    | _, _, _ => none
  orElseCert m4 fun _ =>
  let m3 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .branchReg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 3 0 = true)
    match h0 : p1.getSlot pc, h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst a, .alu64Reg .mov dst2 b =>
      let ⟨h1⟩ ← viewULtBranch (p1.getSlot (pc + 1)) a b 1
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ a.toNat < 11 ∧ b.toNat < 11 ∧ dst = dst2 ∧ dst ≠ b)
      some <| mkCertPureDiamond (.macroOp .uMin64 3 2 3 dst a b 0 0 0) 3 dst
        (fun rf => if rf a < rf b then 2 else 3) (fun _ k => pc + k)
        (fun rf => if rf a < rf b then rf a else rf b) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rw [Nat.add_zero, h0]; rfl | 1 => rcases h1 with h | h <;> rw [h] <;> rfl | 2 => rw [h2]; rfl | _ + 3 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_3, nat_beq_3_4, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, rfl, hDB⟩
          have ha1 : rfSet rf dst (rf a) a = rf a := by by_cases h : a = dst <;> simp [rfSet, h]
          have hb1 : rfSet rf dst (rf a) b = rf b := rfSet_ne rf (rf a) hDB.symm
          by_cases hlt : rf a < rf b
          · simp only [hlt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf a), symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl ?_, by simp [rfSet]⟩
            rcases h1 with h1' | h1'
            · exact symJcc64Reg (by omega) h1' (by
                  simp only [evalJcc64, ha1, hb1, hlt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_add pc 1 3 _ (by decide)) (fun h => by omega) symDone
            · exact symJcc64Reg (by omega) h1' (by
                  simp only [evalJcc64, ha1, hb1, hlt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_add pc 1 3 _ (by decide)) (fun h => by omega) symDone
          · simp only [hlt, ↓reduceIte]
            refine ⟨rfSet (rfSet rf dst (rf a)) dst (rf b), symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl ?_, by simp [rfSet]⟩
            rcases h1 with h1' | h1'
            · exact symJcc64Reg (by omega) h1' (by simp [evalJcc64, ha1, hb1, hlt]) (fun _ => by omega) <|
                symAlu64Reg (v := rf b) (by omega) h2 (by simp [evalAlu64, hb1]) (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone
            · exact symJcc64Reg (by omega) h1' (by simp [evalJcc64, ha1, hb1, hlt]) (fun _ => by omega) <|
                symAlu64Reg (v := rf b) (by omega) h2 (by simp [evalAlu64, hb1]) (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone)
    | _, _ => none
  orElseCert m3 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .reg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 2 0 = true)
    match h1 : p1.getSlot (pc + 1) with
    | .alu64Reg .mov dst b =>
      let ⟨h0⟩ ← viewULtBranch (p1.getSlot pc) dst b 1
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ b.toNat < 11)
      some <| mkCertPureDiamond (.macroOp .uMin64 2 1 2 dst dst b 0 0 0) 2 dst
        (fun rf => if rf dst < rf b then 1 else 2) (fun _ k => pc + k)
        (fun rf => if rf dst < rf b then rf dst else rf b) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rcases h0 with h | h <;> rw [h] <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rcases h0 with h | h <;> rw [Nat.add_zero, h] <;> rfl | 1 => rw [h1]; rfl | _ + 2 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 1 = 1 from rfl,
            show decodeMacroCu 2 = 2 from rfl, spanU8_2, nat_beq_2_4, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
        (fun rf => by
          by_cases hlt : rf dst < rf b
          · simp only [hlt, ↓reduceIte]
            refine ⟨_, ?_, rfl⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hlt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 2 _ (by decide)) (fun h => by omega) symDone
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hlt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 2 _ (by decide)) (fun h => by omega) symDone
          · simp only [hlt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf b), ?_, by simp [rfSet]⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hlt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun h => by omega) hOk.1 rfl <| by simpa [Nat.add_assoc] using symDone
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hlt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun h => by omega) hOk.1 rfl <| by simpa [Nat.add_assoc] using symDone)
    | _ => none

/-- Rule 8: `uMax64` (4-slot diamond, 3-slot branch-over-mov, 2-slot in-place). -/
def matchUMax64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) (pc : Nat) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let m4 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .reg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 0 = true)
    match h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2), h3 : p1.getSlot (pc + 3) with
    | .alu64Reg .mov dst b, .ja 1, .alu64Reg .mov dst2 a =>
      let ⟨h0⟩ ← viewUGtBranch (p1.getSlot pc) a b 2
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ a.toNat < 11 ∧ b.toNat < 11 ∧ dst = dst2)
      some <| mkCertPureDiamond (.macroOp .uMax64 4 2 3 dst a b 0 0 0) 4 dst
        (fun rf => if rf a > rf b then 2 else 3)
        (fun rf k => if rf a > rf b then pc + 3 else pc + k)
        (fun rf => if rf a > rf b then rf a else rf b) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rcases h0 with h | h <;> rw [h] <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rcases h0 with h | h <;> rw [Nat.add_zero, h] <;> rfl | 1 => rw [h1]; rfl | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_4, nat_beq_4_4, Bool.true_and,
            decide_eq_true_eq, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, rfl⟩
          by_cases hgt : rf a > rf b
          · simp only [hgt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf a), ?_, by simp [rfSet]⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hgt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 3 _ (by decide)) (fun _ => rfl) <|
                symAlu64Reg (by omega) h3 rfl (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hgt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 3 _ (by decide)) (fun _ => rfl) <|
                symAlu64Reg (by omega) h3 rfl (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone
          · simp only [hgt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf b), ?_, by simp [rfSet]⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hgt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hDst rfl <|
                symJa (by omega) h2 (jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) symDone
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hgt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hDst rfl <|
                symJa (by omega) h2 (jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) symDone)
    | _, _, _ => none
  orElseCert m4 fun _ =>
  let m3 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .branchReg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 3 0 = true)
    match h0 : p1.getSlot pc, h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst a, .alu64Reg .mov dst2 b =>
      let ⟨h1⟩ ← viewUGtBranch (p1.getSlot (pc + 1)) a b 1
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ a.toNat < 11 ∧ b.toNat < 11 ∧ dst = dst2 ∧ dst ≠ b)
      some <| mkCertPureDiamond (.macroOp .uMax64 3 2 3 dst a b 0 0 0) 3 dst
        (fun rf => if rf a > rf b then 2 else 3) (fun _ k => pc + k)
        (fun rf => if rf a > rf b then rf a else rf b) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rw [Nat.add_zero, h0]; rfl | 1 => rcases h1 with h | h <;> rw [h] <;> rfl | 2 => rw [h2]; rfl | _ + 3 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_3, nat_beq_3_4, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, rfl, hDB⟩
          have ha1 : rfSet rf dst (rf a) a = rf a := by by_cases h : a = dst <;> simp [rfSet, h]
          have hb1 : rfSet rf dst (rf a) b = rf b := rfSet_ne rf (rf a) hDB.symm
          by_cases hgt : rf a > rf b
          · simp only [hgt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf a), symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl ?_, by simp [rfSet]⟩
            rcases h1 with h1' | h1'
            · exact symJcc64Reg (by omega) h1' (by
                  simp only [evalJcc64, ha1, hb1, hgt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_add pc 1 3 _ (by decide)) (fun h => by omega) symDone
            · exact symJcc64Reg (by omega) h1' (by
                  simp only [evalJcc64, ha1, hb1, hgt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_add pc 1 3 _ (by decide)) (fun h => by omega) symDone
          · simp only [hgt, ↓reduceIte]
            refine ⟨rfSet (rfSet rf dst (rf a)) dst (rf b), symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl ?_, by simp [rfSet]⟩
            rcases h1 with h1' | h1'
            · exact symJcc64Reg (by omega) h1' (by simp [evalJcc64, ha1, hb1, hgt]) (fun _ => by omega) <|
                symAlu64Reg (v := rf b) (by omega) h2 (by simp [evalAlu64, hb1]) (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone
            · exact symJcc64Reg (by omega) h1' (by simp [evalJcc64, ha1, hb1, hgt]) (fun _ => by omega) <|
                symAlu64Reg (v := rf b) (by omega) h2 (by simp [evalAlu64, hb1]) (fun h => by omega) hDst rfl <| by simpa [Nat.add_assoc] using symDone)
    | _, _ => none
  orElseCert m3 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .reg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 2 0 = true)
    match h1 : p1.getSlot (pc + 1) with
    | .alu64Reg .mov dst b =>
      let ⟨h0⟩ ← viewUGtBranch (p1.getSlot pc) dst b 1
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ b.toNat < 11)
      some <| mkCertPureDiamond (.macroOp .uMax64 2 1 2 dst dst b 0 0 0) 2 dst
        (fun rf => if rf dst > rf b then 1 else 2) (fun _ k => pc + k)
        (fun rf => if rf dst > rf b then rf dst else rf b) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rcases h0 with h | h <;> rw [h] <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rcases h0 with h | h <;> rw [Nat.add_zero, h] <;> rfl | 1 => rw [h1]; rfl | _ + 2 => omega))
        (fun {_ _ _} _ hPc _ => by
          simp only [stepOpView, stepMacroOp, show decodeMacroCu 1 = 1 from rfl,
            show decodeMacroCu 2 = 2 from rfl, spanU8_2, nat_beq_2_4, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hPc]; rfl)
        (fun rf => by
          by_cases hgt : rf dst > rf b
          · simp only [hgt, ↓reduceIte]
            refine ⟨_, ?_, rfl⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hgt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 2 _ (by decide)) (fun h => by omega) symDone
            · exact symJcc64Reg (by omega) h0' (by
                  simp only [evalJcc64, hgt, decide_true, ↓reduceIte]
                  exact jumpTargetPc_0 pc 2 _ (by decide)) (fun h => by omega) symDone
          · simp only [hgt, ↓reduceIte]
            refine ⟨rfSet rf dst (rf b), ?_, by simp [rfSet]⟩
            rcases h0 with h0' | h0'
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hgt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun h => by omega) hOk.1 rfl <| by simpa [Nat.add_assoc] using symDone
            · exact symJcc64Reg (by omega) h0' (by simp [evalJcc64, hgt]) (fun _ => rfl) <|
                symAlu64Reg (by omega) h1 rfl (fun h => by omega) hOk.1 rfl <| by simpa [Nat.add_assoc] using symDone)
    | _ => none

/-- Rule 9: `boolCset64` (4-slot diamond & 3-slot branch-over-mov boolean materialization). -/
def matchBoolCset64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) (pc : Nat) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let m4 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .imm64 || following p1 pc == .imm32) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 0 = true)
    let ⟨cond, isImm, lhs, rhsReg, cmpImm, ⟨h0⟩⟩ ← viewJcc64At (p1.getSlot pc) 2
    match h2 : p1.getSlot (pc + 2) with
    | .ja 1 =>
      let dst ← match p1.getSlot (pc + 1) with
        | .alu64Imm .mov d _ | .alu32Imm .mov d _ => some d | _ => none
      let ⟨falseVal, ⟨h1⟩⟩ ← viewMovBool (p1.getSlot (pc + 1)) dst
      let ⟨trueVal, ⟨h3⟩⟩ ← viewMovBool (p1.getSlot (pc + 3)) dst
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ lhs.toNat < 11 ∧ rhsReg.toNat < 11 ∧ trueVal = !falseVal)
      let inv := !trueVal
      let arg0 : UInt32 := (jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| ((if inv then (1 : UInt32) else 0) <<< 16)
      let takenFn (rf : Reg → UInt64) := evalJcc64 cond (rf lhs) (if isImm then sext32To64 cmpImm else rf rhsReg)
      some <| mkCertPureDiamond (.macroOp .boolCset64 4 2 3 dst lhs rhsReg 0 arg0 cmpImm.toUInt32) 4 dst
        (fun rf => if takenFn rf then 2 else 3)
        (fun rf k => if takenFn rf then pc + 3 else pc + k)
        (fun rf => if takenFn rf != inv then 1 else 0) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; cases isImm <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with
            | 0 => rw [Nat.add_zero, h0]; cases isImm <;> rfl
            | 1 => rcases h1 with h | h <;> rw [h] <;> rfl
            | 2 => rw [h2]; rfl
            | 3 => rcases h3 with h | h <;> rw [h] <;> rfl | _ + 4 => omega))
        (fun {_ _ _} _ hPc _ => by
          have hu := boolCset64_arg0_unpack cond isImm inv
          simp only [stepOpView, stepMacroOp, arg0, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_4, nat_beq_4_4, Bool.true_and,
            hu.1, hu.2.1, hu.2.2, int32_ofUInt32_toUInt32, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, hFlip⟩
          cases ht : takenFn rf
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, symJcc64At (by omega) h0 (by simp [takenFn] at ht; simp [ht]) (fun _ => rfl) <|
              symMovBool (by omega) h1 (fun _ => by omega) hDst rfl <|
              symJa (by omega) h2 (jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) symDone, ?_⟩
            simp only [rfSet_self, inv, hFlip]; cases falseVal <;> rfl
          · simp only [↓reduceIte]
            refine ⟨_, symJcc64At (by omega) h0 (by
                  simp only [takenFn] at ht; simp only [ht, ↓reduceIte]
                  exact jumpTargetPc_0 pc 3 _ (by decide)) (fun _ => rfl) <|
              symMovBool (by omega) h3 (fun h => by omega) hDst rfl <|
              by simpa [Nat.add_assoc] using symDone, ?_⟩
            simp only [rfSet_self, inv]; cases trueVal <;> rfl)
    | _ => none
  orElseCert m4 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .branchImm64 || following p1 pc == .branchReg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 3 0 = true)
    let ⟨cond, isImm, lhs, rhsReg, cmpImm, ⟨h1⟩⟩ ← viewJcc64At (p1.getSlot (pc + 1)) 1
    let dst ← match p1.getSlot pc with
      | .alu64Imm .mov d _ | .alu32Imm .mov d _ => some d | _ => none
    let ⟨trueVal, ⟨h0⟩⟩ ← viewMovBool (p1.getSlot pc) dst
    let ⟨falseVal, ⟨h2⟩⟩ ← viewMovBool (p1.getSlot (pc + 2)) dst
    let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ lhs.toNat < 11 ∧ rhsReg.toNat < 11 ∧
      falseVal = !trueVal ∧ dst ≠ lhs ∧ (isImm = true ∨ dst ≠ rhsReg))
    let inv := !trueVal
    let arg0 : UInt32 := (jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| ((if inv then (1 : UInt32) else 0) <<< 16)
    let takenFn (rf : Reg → UInt64) := evalJcc64 cond (rf lhs) (if isImm then sext32To64 cmpImm else rf rhsReg)
    some <| mkCertPureDiamond (.macroOp .boolCset64 3 2 3 dst lhs rhsReg 0 arg0 cmpImm.toUInt32) 3 dst
      (fun rf => if takenFn rf then 2 else 3) (fun _ k => pc + k)
      (fun rf => if takenFn rf != inv then 1 else 0) (by omega) hEnd
      (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rcases h0 with h | h <;> rw [h] <;> rfl) hOk.1
      (fun rf => by split <;> omega)
      (winSpecAt_diamond (fun j hj => by match j with | 0 => rcases h0 with h | h <;> rw [Nat.add_zero, h] <;> rfl | 1 => rw [h1]; cases isImm <;> rfl | 2 => rcases h2 with h | h <;> rw [h] <;> rfl | _ + 3 => omega))
      (fun {_ _ _} _ hPc _ => by
        have hu := boolCset64_arg0_unpack cond isImm inv
        simp only [stepOpView, stepMacroOp, arg0, show decodeMacroCu 2 = 2 from rfl,
          show decodeMacroCu 3 = 3 from rfl, spanU8_3, nat_beq_3_4, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hu.1, hu.2.1, hu.2.2, int32_ofUInt32_toUInt32, hPc]; rfl)
      (fun rf => by
        rcases hOk with ⟨hDst, _, _, hFlip, hDL, hDR⟩
        have hCondEq : evalJcc64 cond (rfSet rf dst (if trueVal then 1 else 0) lhs)
            (if isImm then sext32To64 cmpImm else rfSet rf dst (if trueVal then 1 else 0) rhsReg) = takenFn rf := by
          rw [rfSet_ne _ _ hDL.symm]
          cases isImm
          · rcases hDR with h | hne
            · cases h
            · rw [rfSet_ne _ _ hne.symm]
          · rfl
        cases ht : takenFn rf
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, symMovBool (by omega) h0 (fun _ => rfl) hDst rfl <|
            symJcc64At (by omega) h1 (by rw [hCondEq, ht]; rfl) (fun _ => by omega) <|
            symMovBool (by omega) h2 (fun h => by omega) hDst rfl <|
            by simpa [Nat.add_assoc] using symDone, ?_⟩
          simp only [rfSet_self, inv, hFlip]; cases trueVal <;> rfl
        · simp only [↓reduceIte]
          refine ⟨_, symMovBool (by omega) h0 (fun _ => rfl) hDst rfl <|
            symJcc64At (by omega) h1 (by
                rw [hCondEq, ht]; simp only [↓reduceIte]
                exact jumpTargetPc_add pc 1 3 _ (by decide)) (fun h => by omega) <|
            symDone, ?_⟩
          simp only [rfSet_self, inv]; cases trueVal <;> rfl)

/-- Rule 10: `csel64` (4-slot diamond, 3-slot branch-over-mov, 2-slot conditional move). -/
def matchCsel64 (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) (pc : Nat) :
    Option (CertifiedSpanRule p1 fl exitMask live pc) := do
  let m4 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 4 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .reg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 4 0 = true)
    let ⟨cond, isImm, lhs, cmpRhs, cmpImm, ⟨h0⟩⟩ ← viewJcc64At (p1.getSlot pc) 2
    match h1 : p1.getSlot (pc + 1), h2 : p1.getSlot (pc + 2), h3 : p1.getSlot (pc + 3) with
    | .alu64Reg .mov dst falseReg, .ja 1, .alu64Reg .mov dst2 trueReg =>
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ lhs.toNat < 11 ∧ cmpRhs.toNat < 11 ∧
        trueReg.toNat < 11 ∧ falseReg.toNat < 11 ∧ dst = dst2)
      let arg0 : UInt32 := (jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| (cmpRhs.toUInt32 <<< 16)
      let takenFn (rf : Reg → UInt64) := evalJcc64 cond (rf lhs) (if isImm then sext32To64 cmpImm else rf cmpRhs)
      some <| mkCertPureDiamond (.macroOp .csel64 4 2 3 dst lhs trueReg falseReg arg0 cmpImm.toUInt32) 4 dst
        (fun rf => if takenFn rf then 2 else 3)
        (fun rf k => if takenFn rf then pc + 3 else pc + k)
        (fun rf => if takenFn rf then rf trueReg else rf falseReg) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; cases isImm <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rw [Nat.add_zero, h0]; cases isImm <;> rfl | 1 => rw [h1]; rfl | 2 => rw [h2]; rfl | 3 => rw [h3]; rfl | _ + 4 => omega))
        (fun {_ _ _} _ hPc _ => by
          have hu := csel64_arg0_unpack cond isImm cmpRhs
          simp only [stepOpView, stepMacroOp, arg0, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_4, nat_beq_4_4, Bool.true_and,
            hu.1, hu.2.1, hu.2.2, int32_ofUInt32_toUInt32, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, _, _, rfl⟩
          cases ht : takenFn rf
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, symJcc64At (by omega) h0 (by simp [takenFn] at ht; simp [ht]) (fun _ => rfl) <|
              symAlu64Reg (by omega) h1 rfl (fun _ => by omega) hDst rfl <|
              symJa (by omega) h2 (jumpTargetPc_add pc 2 4 _ (by decide)) (fun h => by omega) symDone, by simp [rfSet]⟩
          · simp only [↓reduceIte]
            exact ⟨_, symJcc64At (by omega) h0 (by
                  simp only [takenFn] at ht; simp only [ht, ↓reduceIte]
                  exact jumpTargetPc_0 pc 3 _ (by decide)) (fun _ => rfl) <|
              symAlu64Reg (by omega) h3 rfl (fun h => by omega) hDst rfl <|
              by simpa [Nat.add_assoc] using symDone, by simp [rfSet]⟩)
    | _, _, _ => none
  orElseCert m4 fun _ =>
  let m3 : Option (CertifiedSpanRule p1 fl exitMask live pc) := do
    let ⟨hEnd⟩ ← guardP (pc + 3 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .branchImm64 || following p1 pc == .branchReg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 3 0 = true)
    let ⟨cond, isImm, lhs, cmpRhs, cmpImm, ⟨h1⟩⟩ ← viewJcc64At (p1.getSlot (pc + 1)) 1
    match h0 : p1.getSlot pc, h2 : p1.getSlot (pc + 2) with
    | .alu64Reg .mov dst trueReg, .alu64Reg .mov dst2 falseReg =>
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ lhs.toNat < 11 ∧ cmpRhs.toNat < 11 ∧
        trueReg.toNat < 11 ∧ falseReg.toNat < 11 ∧ dst = dst2 ∧
        (dst = trueReg ∨ (dst ≠ lhs ∧ (isImm = true ∨ dst ≠ cmpRhs) ∧ dst ≠ falseReg)))
      let arg0 : UInt32 := (jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| (cmpRhs.toUInt32 <<< 16)
      let takenFn (rf : Reg → UInt64) := evalJcc64 cond (rf lhs) (if isImm then sext32To64 cmpImm else rf cmpRhs)
      some <| mkCertPureDiamond (.macroOp .csel64 3 2 3 dst lhs trueReg falseReg arg0 cmpImm.toUInt32) 3 dst
        (fun rf => if takenFn rf then 2 else 3) (fun _ k => pc + k)
        (fun rf => if takenFn rf then rf trueReg else rf falseReg) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rw [Nat.add_zero, h0]; rfl | 1 => rw [h1]; cases isImm <;> rfl | 2 => rw [h2]; rfl | _ + 3 => omega))
        (fun {_ _ _} _ hPc _ => by
          have hu := csel64_arg0_unpack cond isImm cmpRhs
          simp only [stepOpView, stepMacroOp, arg0, show decodeMacroCu 2 = 2 from rfl,
            show decodeMacroCu 3 = 3 from rfl, spanU8_3, nat_beq_3_4, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hu.1, hu.2.1, hu.2.2, int32_ofUInt32_toUInt32, hPc]; rfl)
        (fun rf => by
          rcases hOk with ⟨hDst, _, _, _, _, rfl, hAlias⟩
          have hCondEq : evalJcc64 cond (rfSet rf dst (rf trueReg) lhs)
              (if isImm then sext32To64 cmpImm else rfSet rf dst (rf trueReg) cmpRhs) = takenFn rf := by
            rcases hAlias with rfl | ⟨hDL, hDR, _⟩
            · have hnoop : rfSet rf dst (rf dst) = rf := by funext q; by_cases h : q = dst <;> simp [rfSet, h]
              rw [hnoop]
            · rw [rfSet_ne _ _ hDL.symm]
              cases isImm
              · rcases hDR with h | hne
                · cases h
                · rw [rfSet_ne _ _ hne.symm]
              · rfl
          have hFalseEq : rfSet rf dst (rf trueReg) falseReg = rf falseReg := by
            rcases hAlias with rfl | ⟨_, _, hDF⟩
            · by_cases h : falseReg = dst <;> simp [rfSet, h]
            · exact rfSet_ne _ _ hDF.symm
          cases ht : takenFn rf
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl <|
              symJcc64At (by omega) h1 (by rw [hCondEq, ht]; rfl) (fun _ => by omega) <|
              symAlu64Reg (by omega) h2 rfl (fun h => by omega) hDst rfl <|
              by simpa [Nat.add_assoc] using symDone, by rw [rfSet_self, hFalseEq]⟩
          · simp only [↓reduceIte]
            exact ⟨_, symAlu64Reg (by omega) h0 rfl (fun _ => rfl) hDst rfl <|
              symJcc64At (by omega) h1 (by
                  rw [hCondEq, ht]; simp only [↓reduceIte]
                  exact jumpTargetPc_add pc 1 3 _ (by decide)) (fun h => by omega) <|
              symDone, by simp [rfSet]⟩)
    | _, _ => none
  orElseCert m3 fun _ => do
    let ⟨hEnd⟩ ← guardP (pc + 2 ≤ p1.numSlots)
    let ⟨_⟩ ← guardP ((following p1 pc == .reg64) = true)
    let ⟨_⟩ ← guardP (diamondInteriorSafe p1 flow pc 2 0 = true)
    let ⟨cond, isImm, lhs, cmpRhs, cmpImm, ⟨h0⟩⟩ ← viewJcc64At (p1.getSlot pc) 1
    match h1 : p1.getSlot (pc + 1) with
    | .alu64Reg .mov dst falseReg =>
      let ⟨hOk⟩ ← guardP (dst.toNat < 10 ∧ lhs.toNat < 11 ∧ cmpRhs.toNat < 11 ∧ falseReg.toNat < 11)
      let arg0 : UInt32 := (jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| (cmpRhs.toUInt32 <<< 16)
      let takenFn (rf : Reg → UInt64) := evalJcc64 cond (rf lhs) (if isImm then sext32To64 cmpImm else rf cmpRhs)
      some <| mkCertPureDiamond (.macroOp .csel64 2 1 2 dst lhs dst falseReg arg0 cmpImm.toUInt32) 2 dst
        (fun rf => if takenFn rf then 1 else 2) (fun _ k => pc + k)
        (fun rf => if takenFn rf then rf dst else rf falseReg) (by omega) hEnd
        (by dsimp only [IrOpView.WellFormed]; decide) rfl (by rw [h0]; cases isImm <;> rfl) hOk.1
        (fun rf => by split <;> omega)
        (winSpecAt_diamond (fun j hj => by match j with | 0 => rw [Nat.add_zero, h0]; cases isImm <;> rfl | 1 => rw [h1]; rfl | _ + 2 => omega))
        (fun {_ _ _} _ hPc _ => by
          have hu := csel64_arg0_unpack cond isImm cmpRhs
          simp only [stepOpView, stepMacroOp, arg0, show decodeMacroCu 1 = 1 from rfl,
            show decodeMacroCu 2 = 2 from rfl, spanU8_2, nat_beq_2_4, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hu.1, hu.2.1, hu.2.2, int32_ofUInt32_toUInt32, hPc]; rfl)
        (fun rf => by
          cases ht : takenFn rf
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, symJcc64At (by omega) h0 (by simp [takenFn] at ht; simp [ht]) (fun _ => rfl) <|
              symAlu64Reg (by omega) h1 rfl (fun h => by omega) hOk.1 rfl <|
              by simpa [Nat.add_assoc] using symDone, by simp [rfSet]⟩
          · simp only [↓reduceIte]
            exact ⟨_, symJcc64At (by omega) h0 (by
                  simp only [takenFn] at ht; simp only [ht, ↓reduceIte]
                  exact jumpTargetPc_0 pc 2 _ (by decide))
              (fun h => by omega) symDone, rfl⟩)
    | _ => none

end DiamondRules

/-! ## 4. Window-Pair, Pubkey-Equality, & Fused-Cmp-Branch Rules (4 Rules) -/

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
  let ⟨_⟩ ← guardP ((following p1 pc == .branchImm64 || following p1 pc == .branchImm32) = true)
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

/-! ## 5. Tag-Indexed Certified Scanner & Exported Verified Passes -/

/-- Tag-indexed priority dispatcher over all 20 certified macro & branch fusion rules
    (`O(1)` rejection on non-matching opcodes; zero dispatch soundness proof required!). -/
def scanCandidate (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (flow : ExactFlow) :
    CertifiedScanner p1 fl exitMask live :=
  fun pc curWin hWinEq =>
    match p1.getSlot pc with
    | .fastWinLoad _ _ _ _ _ _ =>
      orElseCert (matchPubkeyEqBranch p1 fl exitMask live pc curWin hWinEq) fun _ =>
        matchWinLoadPair64 p1 fl exitMask live pc curWin hWinEq
    | .fastWinStoreReg _ _ _ _ _ _ =>
      matchWinStorePair64 p1 fl exitMask live pc curWin hWinEq
    | .alu64Reg .mov _ _ =>
      orElseCert (matchRot64Imm p1 fl exitMask live pc) fun _ =>
      orElseCert (matchRot32Imm p1 fl exitMask live pc) fun _ =>
      orElseCert (matchSatSub64 p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchUMin64 p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchUMax64 p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchCsel64 p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchZextShift64 p1 fl exitMask live pc) fun _ =>
      orElseCert (matchSextShift64 p1 fl exitMask live pc) fun _ =>
      orElseCert (matchUbfx64 p1 fl exitMask live pc) fun _ =>
      orElseCert (matchShiftAdd64 p1 fl exitMask live pc) fun _ =>
        matchLeaImm64 p1 fl exitMask live pc
    | .alu32Reg .mov _ _ =>
      matchRot32Imm p1 fl exitMask live pc
    | .alu64Imm .mov _ _ | .alu32Imm .mov _ _ =>
      orElseCert (matchSatSub64 p1 fl exitMask live flow pc) fun _ =>
        matchBoolCset64 p1 fl exitMask live flow pc
    | .alu64Reg .add _ _ =>
      orElseCert (matchU128Add p1 fl exitMask live flow pc) fun _ =>
        matchFusedCmpBranch p1 fl exitMask live pc
    | .alu64Reg .sub _ _ =>
      orElseCert (matchU128Sub p1 fl exitMask live flow pc) fun _ =>
        matchFusedCmpBranch p1 fl exitMask live pc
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
    | .jcc64Reg _ _ _ _ =>
      orElseCert (matchU128Sub p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchSatSub64 p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchUMin64 p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchUMax64 p1 fl exitMask live flow pc) fun _ =>
      orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ =>
        matchCsel64 p1 fl exitMask live flow pc
    | .jcc64Imm _ _ _ _ =>
      orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ =>
        matchCsel64 p1 fl exitMask live flow pc
    | _ => none

/-! ### Dispatch on two tags

`scanCandidate` asks its matchers one after the other, and each looks at the second slot of its span first. The compiled code looks at that slot once and asks only the matchers that accept its tag. -/

section TagDispatch

private theorem guard_ok {P : Prop} [Decidable P] {α : Type} {k : PLift P → Option α} (h : ∀ a, k a = none) : (guardP P >>= k) = none := by
  unfold guardP
  split
  · exact h _
  · rfl

private theorem guard_no {P : Prop} [Decidable P] {α : Type} {k : PLift P → Option α} (h : ¬ P) : (guardP P >>= k) = none := by
  unfold guardP
  rw [dite_eq_right h]; rfl

private theorem or_none {α : Type} {a : Option α} {b : Unit → Option α} (h : a = none) : orElseCert a b = b () := by rw [h]; rfl

variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {flow : ExactFlow} {pc : Nat}

private theorem rot64_none (h : ¬ (following p pc == .imm64) = true) : matchRot64Imm p fl m live pc = none := by unfold matchRot64Imm; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans (guard_ok fun ⟨_⟩ => guard_no h)
private theorem rot32_none (h : ¬ (following p pc == .imm32) = true) : matchRot32Imm p fl m live pc = none := by unfold matchRot32Imm; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans (guard_ok fun ⟨_⟩ => guard_no h)
private theorem zext_none (h : ¬ (following p pc == .imm64) = true) : matchZextShift64 p fl m live pc = none := by unfold matchZextShift64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans (guard_ok fun ⟨_⟩ => guard_no h)
private theorem sext_none (h : ¬ (following p pc == .imm64) = true) : matchSextShift64 p fl m live pc = none := by unfold matchSextShift64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans (guard_ok fun ⟨_⟩ => guard_no h)
private theorem ubfx_none (h : ¬ (following p pc == .imm64) = true) : matchUbfx64 p fl m live pc = none := by unfold matchUbfx64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans (guard_ok fun ⟨_⟩ => guard_no h)
private theorem lea_none (h : ¬ (following p pc == .imm64) = true) : matchLeaImm64 p fl m live pc = none := by unfold matchLeaImm64; exact guard_ok fun ⟨_⟩ => guard_no h
private theorem shiftAdd_none (h : ¬ (following p pc == .imm64) = true) (h' : ¬ (following p pc == .reg64) = true) : matchShiftAdd64 p fl m live pc = none := by
  unfold matchShiftAdd64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans ((or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans (guard_ok fun ⟨_⟩ => guard_no h'))
private theorem umin_none (h : ¬ (following p pc == .reg64) = true) (h' : ¬ (following p pc == .branchReg64) = true) : matchUMin64 p fl m live flow pc = none := by
  unfold matchUMin64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans ((or_none (guard_ok fun ⟨_⟩ => guard_no h')).trans (guard_ok fun ⟨_⟩ => guard_no h))
private theorem umax_none (h : ¬ (following p pc == .reg64) = true) (h' : ¬ (following p pc == .branchReg64) = true) : matchUMax64 p fl m live flow pc = none := by
  unfold matchUMax64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans ((or_none (guard_ok fun ⟨_⟩ => guard_no h')).trans (guard_ok fun ⟨_⟩ => guard_no h))
private theorem csel_none (h : ¬ (following p pc == .reg64) = true) (h' : ¬ (following p pc == .branchImm64 || following p pc == .branchReg64) = true) :
    matchCsel64 p fl m live flow pc = none := by
  unfold matchCsel64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans ((or_none (guard_ok fun ⟨_⟩ => guard_no h')).trans (guard_ok fun ⟨_⟩ => guard_no h))
private theorem cset_none (h : ¬ (following p pc == .imm64 || following p pc == .imm32) = true) (h' : ¬ (following p pc == .branchImm64 || following p pc == .branchReg64) = true) :
    matchBoolCset64 p fl m live flow pc = none := by unfold matchBoolCset64; exact (or_none (guard_ok fun ⟨_⟩ => guard_no h)).trans (guard_ok fun ⟨_⟩ => guard_no h')
private theorem fused_none (h : ¬ (following p pc == .branchImm64 || following p pc == .branchImm32) = true) : matchFusedCmpBranch p fl m live pc = none := by unfold matchFusedCmpBranch; exact guard_ok fun ⟨_⟩ => guard_no h

private theorem view_ok {α β : Type} {v : Option α} {k : α → Option β} (h : ∀ a, k a = none) : (v >>= k) = none := by
  cases v with
  | none => rfl
  | some a => exact h a

/-- The tag of the second slot, when its operation is known. -/
private theorem following_of {op : IrOpView} (h : p.getSlot (pc + 1) = op) : following p pc = classifyFollowing op := by unfold following; rw [h]

private theorem view_no {P : Prop} {α : Type} {v : Option (PLift P)} {k : PLift P → Option α} (h : ¬ P) : (v >>= k) = none := by
  cases v with
  | none => rfl
  | some a => exact (h a.down).elim

/-- No branch of a match on the slots of a span survives what is known of its first two. -/
local macro "no_span" e:ident h:ident : tactic => `(tactic|
  (split <;> first
    | rfl
    | (rename_i h0 _ _; rw [$e:ident] at h0; exact IrOpView.noConfusion h0)
    | (rename_i h1 _ _; exact absurd (by rw [following_of h1]; rfl) $h:ident)
    | (rename_i _ h1 _; exact absurd (by rw [following_of h1]; rfl) $h:ident)
    | exact view_no (by rw [$e:ident]; rintro (h | h) <;> exact IrOpView.noConfusion h)))

private theorem satSub_mov {d s : Reg} (e : p.getSlot pc = .alu64Reg .mov d s) (h : ¬ (following p pc == .reg64) = true) : matchSatSub64 p fl m live flow pc = none := by
  unfold matchSatSub64
  refine guard_ok fun ⟨_⟩ => guard_ok fun ⟨_⟩ => (or_none ?_).trans ((or_none ?_).trans ?_)
  · no_span e h
  · no_span e h
  · no_span e h

private theorem satSub_imm {op : IrOpView} (e : p.getSlot pc = op) (ho : match op with | .alu64Imm .. | .alu32Imm .. => True | _ => False) (h : ¬ (following p pc == .branchReg64) = true) :
    matchSatSub64 p fl m live flow pc = none := by
  unfold matchSatSub64
  refine guard_ok fun ⟨_⟩ => guard_ok fun ⟨_⟩ => (or_none ?_).trans ((or_none ?_).trans ?_)
  · split
    · rename_i h0 _ _; rw [e] at h0; subst h0; exact ho.elim
    · rfl
  · split
    · rename_i h1 _ _; exact absurd (by rw [following_of h1]; rfl) h
    · rfl
  · split
    · rename_i h0 _ _; rw [e] at h0; subst h0; exact ho.elim
    · rfl

/-- `mov r, 0` in the second slot. -/
private theorem no_zero {r : Reg} (h : ¬ (following p pc == .imm64) = true) (h' : ¬ (following p pc == .imm32) = true) :
    ¬ (p.getSlot (pc + 1) = .alu64Imm .mov r 0 ∨ p.getSlot (pc + 1) = .alu32Imm .mov r 0) := by
  rintro (e | e)
  · exact h (by rw [following_of e]; rfl)
  · exact h' (by rw [following_of e]; rfl)

private theorem satSub_jcc {c : JmpCond} {a b : Reg} {o : Int16} (e : p.getSlot pc = .jcc64Reg c a b o) (h : ¬ (following p pc == .imm64) = true) (h' : ¬ (following p pc == .imm32) = true) :
    matchSatSub64 p fl m live flow pc = none := by
  unfold matchSatSub64
  refine guard_ok fun ⟨_⟩ => guard_ok fun ⟨_⟩ => (or_none ?_).trans ((or_none ?_).trans ?_)
  · split
    · exact view_no (no_zero h h')
    · rfl
  · no_span e h
  · no_span e h

private theorem u128Add_none (h : ¬ (following p pc == .branchReg64) = true) (h' : ¬ (following p pc == .reg64) = true) : matchU128Add p fl m live flow pc = none := by
  unfold matchU128Add
  refine guard_ok fun ⟨_⟩ => view_ok fun ⟨op0, loDst, loSrc, ⟨h0⟩⟩ => guard_ok fun ⟨_⟩ => (or_none ?_).trans ?_
  · exact guard_ok fun ⟨_⟩ => view_ok fun ⟨_, _, _, _, ⟨h1⟩⟩ => absurd (by rw [following_of h1]; rfl) h
  · exact guard_ok fun ⟨_⟩ => view_ok fun ⟨_, _, _, ⟨h1⟩⟩ => absurd (by rw [following_of h1]; rfl) h'

private theorem u128Sub_reg {a : AluOp} {d s : Reg} (e : p.getSlot pc = .alu64Reg a d s) (h : ¬ (following p pc == .branchReg64) = true) : matchU128Sub p fl m live flow pc = none := by
  unfold matchU128Sub
  refine guard_ok fun ⟨_⟩ => (or_none ?_).trans ?_
  · refine guard_ok fun ⟨_⟩ => ?_
    dsimp only
    no_span e h
  · refine guard_ok fun ⟨_⟩ => ?_
    dsimp only
    no_span e h

private theorem u128Sub_jcc {c : JmpCond} {a b : Reg} {o : Int16} (e : p.getSlot pc = .jcc64Reg c a b o) (h : ¬ (following p pc == .imm64) = true) : matchU128Sub p fl m live flow pc = none := by
  unfold matchU128Sub
  refine guard_ok fun ⟨_⟩ => (or_none ?_).trans ?_
  · refine guard_ok fun ⟨_⟩ => ?_
    dsimp only
    no_span e h
  · refine guard_ok fun ⟨_⟩ => ?_
    dsimp only
    split
    · refine view_no ?_
      rintro (h1 | ⟨_, h1⟩) <;> exact h (by rw [following_of h1]; rfl)
    · rfl

private theorem tag_of_window {lo hi : UInt64} : (∀ {s w d b o x}, IrOpView.decodeSlot lo hi = .fastWinLoad s w d b o x → IrOpView.byte0 lo = 25) ∧
    (∀ {s w d b o x}, IrOpView.decodeSlot lo hi = .fastWinStoreReg s w d b o x → IrOpView.byte0 lo = 26) := by
  unfold IrOpView.decodeSlot
  constructor
  all_goals
    intros; rename_i h
    split at h <;> first | assumption | exact IrOpView.noConfusion h

private theorem winLoad_none {curWin : WinExpect × WinExpect} {hw : curWin = winSpecAt p pc} (h : ¬ IrOpView.byte0 (p.getSlotRaw (pc + 1)).1 = 25) :
    matchPubkeyEqBranch p fl m live pc curWin hw = none ∧ matchWinLoadPair64 p fl m live pc curWin hw = none := by
  have h : ∀ {s w d b o x}, p.getSlot (pc + 1) ≠ .fastWinLoad s w d b o x := fun e => h (tag_of_window.1 e)
  constructor
  · unfold matchPubkeyEqBranch
    exact guard_ok fun ⟨_⟩ => guard_ok fun ⟨_⟩ => view_ok fun ⟨_, _, _, _, _, ⟨_⟩⟩ => view_ok fun ⟨_, _, _, _, _, ⟨e⟩⟩ => absurd e h
  · unfold matchWinLoadPair64
    refine guard_ok fun ⟨_⟩ => guard_ok fun ⟨_⟩ => ?_
    dsimp only
    split
    · rename_i e; exact absurd e h
    · rfl

private theorem winStore_none {curWin : WinExpect × WinExpect} {hw : curWin = winSpecAt p pc} (h : ¬ IrOpView.byte0 (p.getSlotRaw (pc + 1)).1 = 26) :
    matchWinStorePair64 p fl m live pc curWin hw = none := by
  have h : ∀ {s w d b o x}, p.getSlot (pc + 1) ≠ .fastWinStoreReg s w d b o x := fun e => h (tag_of_window.2 e)
  unfold matchWinStorePair64
  refine guard_ok fun ⟨_⟩ => guard_ok fun ⟨_⟩ => ?_
  dsimp only
  split
  · rename_i e; exact absurd e h
  · rfl

/-- What a slot can open: the arms of `scanCandidate`. -/
private inductive Opens where
  | winLoad | winStore | movReg | movReg32 | movImm | addReg | subReg | shl | shr | div64 | div32 | flags | jccReg | jccImm | nothing

private def opens : IrOpView → Opens
  | .fastWinLoad .. => .winLoad
  | .fastWinStoreReg .. => .winStore
  | .alu64Reg a _ _ => match a with | .mov => .movReg | .add => .addReg | .sub => .subReg | _ => .flags
  | .alu32Reg a _ _ => match a with | .mov => .movReg32 | _ => .flags
  | .alu64Imm a _ _ => match a with | .mov => .movImm | .lsh => .shl | .rsh => .shr | .div | .mod => .div64 | _ => .flags
  | .alu32Imm a _ _ => match a with | .mov => .movImm | .div | .mod => .div32 | _ => .flags
  | .jcc64Reg .. => .jccReg
  | .jcc64Imm .. => .jccImm
  | _ => .nothing

open IrOpView in
@[inline] private def opensRaw (lo : UInt64) : Opens :=
  match byte0 lo with
  | 25 => .winLoad
  | 26 => .winStore
  | 2 => match aluOpOfU8 (byte1 lo) with | .mov => .movReg | .add => .addReg | .sub => .subReg | _ => .flags
  | 4 => match aluOpOfU8 (byte1 lo) with | .mov => .movReg32 | _ => .flags
  | 1 => match aluOpOfU8 (byte1 lo) with | .mov => .movImm | .lsh => .shl | .rsh => .shr | .div | .mod => .div64 | _ => .flags
  | 3 => match aluOpOfU8 (byte1 lo) with | .mov => .movImm | .div | .mod => .div32 | _ => .flags
  | 12 => .jccReg
  | 11 => .jccImm
  | _ => .nothing

private theorem opensRaw_eq (lo hi : UInt64) : opensRaw lo = opens (IrOpView.decodeSlot lo hi) := by
  unfold opensRaw IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = tag
  split <;> first | rfl | (split <;> first | rfl | contradiction)

/-- `scanCandidate`, asking only the matchers that accept the tag of the second slot. -/
def scanTagged (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16) (live : ByteArray) (flow : ExactFlow) : CertifiedScanner p1 fl exitMask live :=
  fun pc curWin hWinEq =>
    match opensRaw (p1.getSlotRaw pc).1 with
    | .nothing => none
    | .winLoad =>
      if IrOpView.byte0 (p1.getSlotRaw (pc + 1)).1 = 25 then
        orElseCert (matchPubkeyEqBranch p1 fl exitMask live pc curWin hWinEq) fun _ => matchWinLoadPair64 p1 fl exitMask live pc curWin hWinEq
      else none
    | .winStore => if IrOpView.byte0 (p1.getSlotRaw (pc + 1)).1 = 26 then matchWinStorePair64 p1 fl exitMask live pc curWin hWinEq else none
    | .movReg =>
      match following p1 pc with
      | .imm64 =>
        orElseCert (matchRot64Imm p1 fl exitMask live pc) fun _ =>
        orElseCert (matchZextShift64 p1 fl exitMask live pc) fun _ =>
        orElseCert (matchSextShift64 p1 fl exitMask live pc) fun _ =>
        orElseCert (matchUbfx64 p1 fl exitMask live pc) fun _ =>
        orElseCert (matchShiftAdd64 p1 fl exitMask live pc) fun _ =>
          matchLeaImm64 p1 fl exitMask live pc
      | .reg64 =>
        orElseCert (matchSatSub64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchUMin64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchUMax64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchCsel64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchShiftAdd64 p1 fl exitMask live pc) fun _ => none
      | .imm32 => orElseCert (matchRot32Imm p1 fl exitMask live pc) fun _ => none
      | .branchReg64 =>
        orElseCert (matchUMin64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchUMax64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchCsel64 p1 fl exitMask live flow pc) fun _ => none
      | .branchImm64 => orElseCert (matchCsel64 p1 fl exitMask live flow pc) fun _ => none
      | _ => none
    | .movReg32 => match following p1 pc with | .imm32 => matchRot32Imm p1 fl exitMask live pc | _ => none
    | .movImm =>
      match following p1 pc with
      | .branchReg64 => orElseCert (matchSatSub64 p1 fl exitMask live flow pc) fun _ => matchBoolCset64 p1 fl exitMask live flow pc
      | .imm64 | .imm32 | .branchImm64 => matchBoolCset64 p1 fl exitMask live flow pc
      | _ => none
    | .addReg =>
      match following p1 pc with
      | .branchReg64 | .reg64 => orElseCert (matchU128Add p1 fl exitMask live flow pc) fun _ => none
      | .branchImm64 | .branchImm32 => matchFusedCmpBranch p1 fl exitMask live pc
      | _ => none
    | .subReg =>
      match following p1 pc with
      | .branchReg64 => orElseCert (matchU128Sub p1 fl exitMask live flow pc) fun _ => none
      | .branchImm64 | .branchImm32 => matchFusedCmpBranch p1 fl exitMask live pc
      | _ => none
    | .shl =>
      match following p1 pc with
      | .imm64 =>
        orElseCert (matchZextShift64 p1 fl exitMask live pc) fun _ =>
        orElseCert (matchSextShift64 p1 fl exitMask live pc) fun _ =>
          matchShiftAdd64 p1 fl exitMask live pc
      | .reg64 => matchShiftAdd64 p1 fl exitMask live pc
      | _ => none
    | .shr => match following p1 pc with | .imm64 => matchUbfx64 p1 fl exitMask live pc | _ => none
    | .div64 => matchConstUdiv64 p1 fl exitMask live pc
    | .div32 => matchConstUdiv32 p1 fl exitMask live pc
    | .flags => match following p1 pc with | .branchImm64 | .branchImm32 => matchFusedCmpBranch p1 fl exitMask live pc | _ => none
    | .jccReg =>
      match following p1 pc with
      | .imm64 =>
        orElseCert (matchU128Sub p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchSatSub64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ => none
      | .imm32 =>
        orElseCert (matchSatSub64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ => none
      | .reg64 =>
        orElseCert (matchUMin64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchUMax64 p1 fl exitMask live flow pc) fun _ =>
          matchCsel64 p1 fl exitMask live flow pc
      | .branchReg64 =>
        orElseCert (matchUMin64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchUMax64 p1 fl exitMask live flow pc) fun _ =>
        orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ =>
          matchCsel64 p1 fl exitMask live flow pc
      | .branchImm64 =>
        orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ =>
          matchCsel64 p1 fl exitMask live flow pc
      | _ => none
    | .jccImm =>
      match following p1 pc with
      | .imm64 | .imm32 => orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ => none
      | .reg64 => matchCsel64 p1 fl exitMask live flow pc
      | .branchReg64 | .branchImm64 =>
        orElseCert (matchBoolCset64 p1 fl exitMask live flow pc) fun _ =>
          matchCsel64 p1 fl exitMask live flow pc
      | _ => none

private theorem or_congr {α : Type} {a : Option α} {b b' : Unit → Option α} (h : b () = b' ()) : orElseCert a b = orElseCert a b' := by unfold orElseCert; split <;> first | rfl | exact h

/-- Drop the matchers that `f`, the tag of the second slot, rules out. -/
local macro "drop_none" e:ident f:ident : tactic => `(tactic|
  repeat (first
    | with_reducible rfl
    | with_reducible exact rot32_none (by rw [$f:ident]; decide)
    | with_reducible exact lea_none (by rw [$f:ident]; decide)
    | with_reducible exact ubfx_none (by rw [$f:ident]; decide)
    | with_reducible exact fused_none (by rw [$f:ident]; decide)
    | with_reducible exact shiftAdd_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide)
    | with_reducible exact csel_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide)
    | with_reducible exact cset_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide)
    | with_reducible refine (or_none (rot64_none (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (rot32_none (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (zext_none (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (sext_none (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (ubfx_none (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (shiftAdd_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (umin_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (umax_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (csel_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (cset_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (satSub_mov $e (by rw [$f:ident]; decide))).trans ?_
    | refine (or_none (satSub_imm $e trivial (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (satSub_jcc $e (by rw [$f:ident]; decide) (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (u128Add_none (by rw [$f:ident]; decide) (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (u128Sub_reg $e (by rw [$f:ident]; decide))).trans ?_
    | with_reducible refine (or_none (u128Sub_jcc $e (by rw [$f:ident]; decide))).trans ?_
    | refine or_congr ?_))

set_option maxHeartbeats 2000000 in
@[csimp] theorem scanCandidate_eq_tagged : @scanCandidate = @scanTagged := by
  funext p fl m live flow pc win hw
  unfold scanCandidate scanTagged
  rw [opensRaw_eq _ (p.getSlotRaw pc).2, show IrOpView.decodeSlot (p.getSlotRaw pc).1 (p.getSlotRaw pc).2 = p.getSlot pc from rfl]
  generalize e : p.getSlot pc = op
  cases op with
  | fastWinLoad =>
    dsimp only [opens]
    by_cases h : IrOpView.byte0 (p.getSlotRaw (pc + 1)).1 = 25
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have h := @winLoad_none p fl m live pc win hw h
      exact (or_none h.1).trans h.2
  | fastWinStoreReg =>
    dsimp only [opens]
    by_cases h : IrOpView.byte0 (p.getSlotRaw (pc + 1)).1 = 26
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact winStore_none h
  | alu64Reg a d s => cases a <;> dsimp only [opens] <;> cases f : following p pc <;> dsimp only <;> drop_none e f
  | alu32Reg a d s => cases a <;> dsimp only [opens] <;> cases f : following p pc <;> dsimp only <;> drop_none e f
  | alu64Imm a d s => cases a <;> dsimp only [opens] <;> cases f : following p pc <;> dsimp only <;> drop_none e f
  | alu32Imm a d s => cases a <;> dsimp only [opens] <;> cases f : following p pc <;> dsimp only <;> drop_none e f
  | jcc64Reg c a b o => dsimp only [opens]; cases f : following p pc <;> dsimp only <;> drop_none e f
  | jcc64Imm c a o i => dsimp only [opens]; cases f : following p pc <;> dsimp only <;> drop_none e f
  | _ => rfl

#trjitt_verify_axioms scanCandidate_eq_tagged

end TagDispatch

/-- A straight-line rewrite needs every direct branch to miss the interior of its span. The
    leader set alone does not say so: a target can have moved to raw `callx` dispatch, or been
    dropped from the leaders by specialization. The edge counts of `flow` decide it for every
    program. Diamond candidates already checked the exact multiplicity of each internal edge. -/
def scanMacroAt (p : PackedIrProg) (fl : ProgFlags) (mask : UInt16)
    (live : ByteArray) (flow : ExactFlow) : CertifiedScanner p fl mask live :=
  fun pc win hw => do
    let r ← scanCandidate p fl mask live flow pc win hw
    match r.op2 with
    | .macroOp k .. =>
      match k with
      | .u128Add | .u128Sub | .satSub64 | .uMin64 | .uMax64 | .boolCset64 | .csel64 => some r
      | _ => if diamondInteriorSafe p flow pc r.span 0 then some r else none
    | _ => if diamondInteriorSafe p flow pc r.span 0 then some r else none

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
    Fuses all 19 `MacroKind`s + `.fusedCmpBranch` in one greedy left-to-right pass over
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

/-- Non-vacuity 4: `uMin64` diamond fires on `jlt r1, r2, +1; mov64 r1, r2; exit`. -/
theorem nonvac_uMin64_diamond :
    (macroAndBranchFusionPass.run
      (mkTestProg [.jcc64Reg .lt 1 2 1, .alu64Reg .mov 1 2, .exit] [0, 2])).getSlot 0 =
    .macroOp .uMin64 2 1 2 1 1 2 0 0 0 := by decide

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

/-- Non-vacuity 7: `u128Add` 2-output diamond fires on Form 1 (`add lo; jge +1; add hi, 1; add hi, hiSrc; exit`). -/
theorem nonvac_u128Add :
    (macroAndBranchFusionPass.run
      (mkTestProg [.alu64Reg .add 1 3, .jcc64Reg .ge 1 3 1, .alu64Imm .add 2 1, .alu64Reg .add 2 4, .exit]
                  [0, 3, 4])).getSlot 0 =
    .macroOp .u128Add 4 3 4 1 2 3 4 0 0 := by decide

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
#trjitt_verify_axioms matchU128Add
#trjitt_verify_axioms matchU128Sub
#trjitt_verify_axioms matchSatSub64
#trjitt_verify_axioms matchUMin64
#trjitt_verify_axioms matchUMax64
#trjitt_verify_axioms matchBoolCset64
#trjitt_verify_axioms matchCsel64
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
