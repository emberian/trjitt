import Trjitt.Backend.X64RunKit
import Trjitt.Backend.X64ConstDivSeq
import Trjitt.Backend.X64FusedTest

/-!
# Division and modulo slots of the x86-64 backend

Every `div`/`mod`/`sdiv`/`smod` slot, 64- and 32-bit, register and immediate, for any spill
flags and for a source in `r0..r10`: the continuing path, the divide-by-zero edge and the
signed-overflow edge.

The three axes of a division are parameters: `w32` for the 32-bit form, `sg` for the signed one
and `q` for the quotient. `DivOutcome` is the result: the slot step, or the trap step to one of
the slot's allocated fault stubs.
-/

namespace Trjitt.Backend.X64OpSimDivMacro

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Adequacy (load64)
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64FusedTest (low32_toUInt64)
open Trjitt.Emit.ConstDiv
open Trjitt.Backend.Arm64OpSim (stepPackedIr_alu64Reg)
open Trjitt.Backend.Arm64SliceSim (wrote charged stepPackedIr_hot guest_alu64Imm)

/-! ## Division instructions -/

section DivInsns

variable (prof : Profile)

def iMov64ri (dst : X64Reg) (imm : UInt64) : RegInsn prof :=
  .set1 (mov64ri dst imm) dst (fun _ => imm.toBitVec)
    (fun s htf hb => step_mov64ri prof s dst imm htf hb)

def iCqo : RegInsn prof :=
  .set1 cqo rdx (fun g => if (g.get rax).msb then BitVec.allOnes 64 else 0)
    (fun s htf hb => step_cqo prof s htf hb)

def iCdq : RegInsn prof :=
  .set1 cdq rdx
    (fun g => (if ((g.get rax).setWidth 32).msb then BitVec.allOnes 32 else 0).setWidth 64)
    (fun s htf hb => step_cdq prof s htf hb)

def iDiv64 (src : X64Reg) : RegInsn prof :=
  .set2 (div64 src) rax rdx
    (fun g => BitVec.ofNat 64 ((g.get rax).toNat / (g.get src).toNat))
    (fun g => BitVec.ofNat 64 ((g.get rax).toNat % (g.get src).toNat))
    (fun g => g.get rdx = 0 ∧ g.get src ≠ 0)
    (fun s htf hp hb => step_div64 prof s src htf hp.1 hp.2 hb)

def iDiv32 (src : X64Reg) : RegInsn prof :=
  .set2 (div32 src) rax rdx
    (fun g => (BitVec.ofNat 32
      (((g.get rax).setWidth 32).toNat / ((g.get src).setWidth 32).toNat)).setWidth 64)
    (fun g => (BitVec.ofNat 32
      (((g.get rax).setWidth 32).toNat % ((g.get src).setWidth 32).toNat)).setWidth 64)
    (fun g => (g.get rdx).setWidth 32 = 0 ∧ (g.get src).setWidth 32 ≠ 0)
    (fun s htf hp hb => step_div32 prof s src htf hp.1 hp.2 hb)

def iIdiv64 (src : X64Reg) : RegInsn prof :=
  .set2 (idiv64 src) rax rdx
    (fun g => BitVec.ofInt 64 ((g.get rax).toInt.tdiv (g.get src).toInt))
    (fun g => BitVec.ofInt 64 ((g.get rax).toInt.tmod (g.get src).toInt))
    (fun g => (g.get rdx = if (g.get rax).msb then BitVec.allOnes 64 else 0) ∧ g.get src ≠ 0 ∧
      ¬ (g.get rax = BitVec.ofNat 64 (2 ^ 63) ∧ g.get src = BitVec.allOnes 64))
    (fun s htf hp hb => step_idiv64 prof s src htf hp.1 hp.2.1 hp.2.2 hb)

def iIdiv32 (src : X64Reg) : RegInsn prof :=
  .set2 (idiv32 src) rax rdx
    (fun g => (BitVec.ofInt 32
      (((g.get rax).setWidth 32).toInt.tdiv ((g.get src).setWidth 32).toInt)).setWidth 64)
    (fun g => (BitVec.ofInt 32
      (((g.get rax).setWidth 32).toInt.tmod ((g.get src).setWidth 32).toInt)).setWidth 64)
    (fun g => ((g.get rdx).setWidth 32 =
        if ((g.get rax).setWidth 32).msb then BitVec.allOnes 32 else 0) ∧
      (g.get src).setWidth 32 ≠ 0 ∧
      ¬ ((g.get rax).setWidth 32 = BitVec.ofNat 32 (2 ^ 31) ∧
        (g.get src).setWidth 32 = BitVec.allOnes 32))
    (fun s htf hp hb => step_idiv32 prof s src htf hp.1 hp.2.1 hp.2.2 hb)

variable (b : CodeBuf)

theorem emits_mov64ri (dst : X64Reg) (imm : UInt64) :
    Emits b (emitMov64ri b dst imm) [iMov64ri prof dst imm] :=
  .one _ (emitMov64ri_bytes b dst imm) rfl

theorem emits_cqo : Emits b (emitCqo b) [iCqo prof] := .one _ rfl rfl

theorem emits_cdq : Emits b (emitCdq b) [iCdq prof] := .one _ rfl rfl

theorem emits_div64 (src : X64Reg) : Emits b (emitDiv64 b src) [iDiv64 prof src] := .one _ rfl rfl

theorem emits_idiv64 (src : X64Reg) : Emits b (emitIdiv64 b src) [iIdiv64 prof src] :=
  .one _ rfl rfl

theorem emits_div32 (src : X64Reg) : Emits b (emitDiv32 b src) [iDiv32 prof src] :=
  .one _ (by
    simp only [emitDiv32, iDiv32, RegInsn.set2, div32, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
      pushByteList_append, pushByteList, byteToU8]; rfl) rfl

theorem emits_idiv32 (src : X64Reg) : Emits b (emitIdiv32 b src) [iIdiv32 prof src] :=
  .one _ (by
    simp only [emitIdiv32, iIdiv32, RegInsn.set2, idiv32, pushRexOpt_eq,
      ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl) rfl

end DivInsns

/-! ## The dividing sequence

`w32` selects the 32-bit form, `sg` the signed one and `q` the quotient. -/

/-- The guest operation. -/
def divOp (sg q : Bool) : AluOp :=
  if sg then (if q then .sdiv else .smod) else (if q then .div else .mod)

theorem divOp_trap (sg q : Bool) : ¬ NoTrap (divOp sg q) := by
  cases sg <;> cases q <;> exact fun h => h

/-- Dividend to `rax`, its extension to `rdx`, the divide by `S`, the result to `D`. The
    instructions `mid` sit before the divide. -/
def divBody (prof : Profile) (w32 sg q : Bool) (D S : X64Reg) (mid : List (RegInsn prof)) :
    List (RegInsn prof) :=
  (if w32 then iMov32rr prof rax D else iMov64rr prof rax D) ::
  (if sg then (if w32 then iCdq prof else iCqo prof) else iAlu32rr prof .xor (by decide) rdx rdx) ::
  (mid ++ [if w32 then (if sg then iIdiv32 prof S else iDiv32 prof S)
      else (if sg then iIdiv64 prof S else iDiv64 prof S),
    if w32 then iMov32rr prof D (if q then rax else rdx)
      else iMov64rr prof D (if q then rax else rdx)])

/-- The divisor the instruction reads is zero. -/
def isZero (w32 : Bool) (y : UInt64) : Bool := if w32 then y.toUInt32 == 0 else y == 0

/-- The divisor the instruction reads is `-1`. -/
def isM1 (w32 : Bool) (y : UInt64) : Bool :=
  if w32 then y.toUInt32 == 0xFFFFFFFF else y == 0xFFFFFFFFFFFFFFFF

/-- The dividend the instruction reads is the least signed value. -/
def isMin (w32 : Bool) (x : UInt64) : Bool :=
  if w32 then x.toUInt32 == 0x80000000 else x == 0x8000000000000000

/-- The value of a division that does not trap. -/
def divVal (w32 sg q : Bool) (x y : UInt64) : UInt64 :=
  if w32 then
    (if sg then Int32.toUInt32 (Int32.ofInt
        (if q then (Int32.ofUInt32 x.toUInt32).toInt.tdiv (Int32.ofUInt32 y.toUInt32).toInt
         else (Int32.ofUInt32 x.toUInt32).toInt.tmod (Int32.ofUInt32 y.toUInt32).toInt))
     else if q then x.toUInt32 / y.toUInt32 else x.toUInt32 % y.toUInt32).toUInt64
  else
    if sg then Int64.toUInt64 (Int64.ofInt
        (if q then (Int64.ofUInt64 x).toInt.tdiv (Int64.ofUInt64 y).toInt
         else (Int64.ofUInt64 x).toInt.tmod (Int64.ofUInt64 y).toInt))
    else if q then x / y else x % y

theorem int32_beq_zero (y : UInt32) : ((Int32.ofUInt32 y).toInt == 0) = (y == 0) := by
  by_cases h : y = 0
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    intro h0
    exact h (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq (h0.trans (by decide))))

theorem int64_beq_zero (y : UInt64) : ((Int64.ofUInt64 y).toInt == 0) = (y == 0) := by
  by_cases h : y = 0
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    intro h0
    exact h (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq (h0.trans (by decide))))

/-- The guest's evaluation of a division by an operand `y` in either width, with the immediate
    form's divisor already extended. -/
theorem eval_div (ver : Version) (w32 sg q isImm : Bool) (x y : UInt64)
    (himm : (isImm && ver.enablePqr && !w32 && !sg) = false) :
    (if w32 then evalAlu32 ver (divOp sg q) isImm x y else evalAlu64 ver (divOp sg q) isImm x y) =
      if isZero w32 y || (sg && isMin w32 x && isM1 w32 y) then none
      else some (divVal w32 sg q x y) := by
  cases w32 <;> cases sg
  · have hz : (if isImm && ver.enablePqr then zext32 y else y) = y := by
      have : (isImm && ver.enablePqr) = false := by simpa using himm
      rw [this]; rfl
    cases q
    · show (if (if isImm && ver.enablePqr then zext32 y else y) == 0 then none
        else some (x % (if isImm && ver.enablePqr then zext32 y else y))) = _
      rw [hz]
      simp [isZero, divVal]
    · show (if (if isImm && ver.enablePqr then zext32 y else y) == 0 then none
        else some (x / (if isImm && ver.enablePqr then zext32 y else y))) = _
      rw [hz]
      simp [isZero, divVal]
  · cases q
    · show smod64Checked x y = _
      unfold smod64Checked
      dsimp only
      rw [int64_beq_zero]
      cases h1 : (y == 0) <;> cases h2 : (x == 0x8000000000000000) <;>
        cases h3 : (y == 0xFFFFFFFFFFFFFFFF) <;> simp [isZero, isMin, isM1, divVal, h1, h2, h3]
    · show sdiv64Checked x y = _
      unfold sdiv64Checked
      dsimp only
      rw [int64_beq_zero]
      cases h1 : (y == 0) <;> cases h2 : (x == 0x8000000000000000) <;>
        cases h3 : (y == 0xFFFFFFFFFFFFFFFF) <;> simp [isZero, isMin, isM1, divVal, h1, h2, h3]
  · cases q
    · show (if y.toUInt32 == 0 then none else some ((x.toUInt32 % y.toUInt32).toUInt64)) = _
      simp [isZero, divVal]
    · show (if y.toUInt32 == 0 then none else some ((x.toUInt32 / y.toUInt32).toUInt64)) = _
      simp [isZero, divVal]
  · cases q
    · show (smod32Checked x.toUInt32 y.toUInt32).map UInt32.toUInt64 = _
      unfold smod32Checked
      dsimp only
      rw [int32_beq_zero]
      cases h1 : (y.toUInt32 == 0) <;> cases h2 : (x.toUInt32 == 0x80000000) <;>
        cases h3 : (y.toUInt32 == 0xFFFFFFFF) <;> simp [isZero, isMin, isM1, divVal, h1, h2, h3]
    · show (sdiv32Checked x.toUInt32 y.toUInt32).map UInt32.toUInt64 = _
      unfold sdiv32Checked
      dsimp only
      rw [int32_beq_zero]
      cases h1 : (y.toUInt32 == 0) <;> cases h2 : (x.toUInt32 == 0x80000000) <;>
        cases h3 : (y.toUInt32 == 0xFFFFFFFF) <;> simp [isZero, isMin, isM1, divVal, h1, h2, h3]

/-- The fault kind of a trapping division. -/
theorem kind_div (w32 sg q : Bool) (x y : UInt64) :
    (isZero w32 y = true →
      (if w32 then divFaultKind32 (divOp sg q) x y else divFaultKind64 (divOp sg q) x y) =
        FAULT_DIV_BY_ZERO) ∧
    ((sg && isMin w32 x && isM1 w32 y) = true →
      (if w32 then divFaultKind32 (divOp sg q) x y else divFaultKind64 (divOp sg q) x y) =
        FAULT_DIV_OVERFLOW) := by
  constructor
  · intro h
    cases w32
    · have hy : y = 0 := by simpa [isZero] using h
      subst hy
      exact divFaultKind64_zero _ _
    · have hy : y.toUInt32 = 0 := by simpa [isZero] using h
      cases sg <;> cases q <;> simp [divOp, divFaultKind32, hy]
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst h1
    cases w32
    · have hx : x = 0x8000000000000000 := by simpa [isMin] using h2
      have hy : y = 0xFFFFFFFFFFFFFFFF := by simpa [isM1] using h3
      subst hx
      subst hy
      cases q <;> rfl
    · have hx : x.toUInt32 = 0x80000000 := by simpa [isMin] using h2
      have hy : y.toUInt32 = 0xFFFFFFFF := by simpa [isM1] using h3
      cases q <;> simp [divOp, divFaultKind32, hx, hy]

theorem low32_bv (x : UInt64) :
    ((x.toBitVec.setWidth 32).setWidth 64).setWidth 32 = x.toUInt32.toBitVec := by
  rw [bv32_rt, UInt64.toBitVec_toUInt32]

theorem res_reg (prof : Profile) (q : Bool) (g : Gprs) (D : X64Reg) (a b : BitVec 64) :
    (RegInsn.run [iMov64rr prof D (if q then rax else rdx)] ((g.set rax a).set rdx b)).get D =
      (if q then a else b) ∧
    (RegInsn.run [iMov32rr prof D (if q then rax else rdx)] ((g.set rax a).set rdx b)).get D =
      ((if q then a else b).setWidth 32).setWidth 64 := by
  cases q <;>
    simp only [RegInsn.run_cons, RegInsn.run_nil, iMov64rr, iMov32rr, RegInsn.set1,
      Bool.false_eq_true, ↓reduceIte, gprs_get_set_self,
      gprs_get_set_ne _ (by decide : rdx ≠ rax), and_self]

/-- What a dividing instruction needs and leaves, for each width and signedness. -/
theorem divCore (prof : Profile) (w32 sg q : Bool) (D S : X64Reg) (g : Gprs) (x y : UInt64)
    (hS : g.get S = y.toBitVec)
    (hA : g.get rax = if w32 then (x.toBitVec.setWidth 32).setWidth 64 else x.toBitVec)
    (hB : g.get rdx = if w32 then (if sg then (if x.toUInt32.toBitVec.msb then BitVec.allOnes 32
        else 0) else 0#32).setWidth 64
      else if sg then (if x.toBitVec.msb then BitVec.allOnes 64 else 0) else 0)
    (hz : isZero w32 y = false) (hov : (sg && isMin w32 x && isM1 w32 y) = false) :
    RegInsn.Pre [if w32 then (if sg then iIdiv32 prof S else iDiv32 prof S)
        else (if sg then iIdiv64 prof S else iDiv64 prof S),
      if w32 then iMov32rr prof D (if q then rax else rdx)
        else iMov64rr prof D (if q then rax else rdx)] g ∧
    (RegInsn.run [if w32 then (if sg then iIdiv32 prof S else iDiv32 prof S)
        else (if sg then iIdiv64 prof S else iDiv64 prof S),
      if w32 then iMov32rr prof D (if q then rax else rdx)
        else iMov64rr prof D (if q then rax else rdx)] g).get D =
      (divVal w32 sg q x y).toBitVec := by
  cases w32
  · have hy : y.toBitVec ≠ 0 := by
      intro h
      have : y = 0 := UInt64.eq_of_toBitVec_eq h
      simp [isZero, this] at hz
    simp only [Bool.false_eq_true, ↓reduceIte] at hA hB ⊢
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
      refine ⟨⟨⟨hB, by rw [hS]; exact hy⟩, trivial, trivial⟩, ?_⟩
      refine (res_reg prof q g D _ _).1.trans ?_
      dsimp only
      rw [hS, hA]
      cases q
      · exact (umod64_bv x y).symm
      · exact (udiv64_bv x y).symm
    · simp only [↓reduceIte] at hB ⊢
      refine ⟨⟨⟨by rw [hB, hA], by rw [hS]; exact hy, ?_⟩, trivial, trivial⟩, ?_⟩
      · rw [hA, hS]
        rintro ⟨hx, hy'⟩
        have e1 : x = 0x8000000000000000 := UInt64.eq_of_toBitVec_eq hx
        have e2 : y = 0xFFFFFFFFFFFFFFFF := UInt64.eq_of_toBitVec_eq hy'
        simp [isMin, isM1, e1, e2] at hov
      · refine (res_reg prof q g D _ _).1.trans ?_
        dsimp only
        rw [hS, hA]
        cases q <;> rfl
  · have hy : y.toUInt32.toBitVec ≠ 0 := by
      intro h
      have : y.toUInt32 = 0 := UInt32.eq_of_toBitVec_eq h
      simp [isZero, this] at hz
    have hS' : (g.get S).setWidth 32 = y.toUInt32.toBitVec := by
      rw [hS, UInt64.toBitVec_toUInt32]
    simp only [↓reduceIte] at hA hB ⊢
    have hA' : (g.get rax).setWidth 32 = x.toUInt32.toBitVec := by rw [hA, low32_bv]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
      refine ⟨⟨⟨by rw [hB]; rfl, by rw [hS']; exact hy⟩, trivial, trivial⟩, ?_⟩
      refine (res_reg prof q g D _ _).2.trans ?_
      dsimp only
      rw [hS', hA']
      cases q
      · simp only [Bool.false_eq_true, ↓reduceIte, bv32_rt, divVal]
        rw [uint32_toUInt64_toBitVec]
        exact congrArg _ (u32_ofNat_bv (UInt32.toNat_mod _ _).symm)
      · simp only [Bool.false_eq_true, ↓reduceIte, bv32_rt, divVal]
        rw [uint32_toUInt64_toBitVec]
        exact congrArg _ (u32_ofNat_bv (UInt32.toNat_div _ _).symm)
    · simp only [↓reduceIte] at hB ⊢
      refine ⟨⟨⟨by rw [hB, hA', bv32_rt], by rw [hS']; exact hy, ?_⟩, trivial, trivial⟩, ?_⟩
      · rw [hA', hS']
        rintro ⟨hx, hy'⟩
        have e1 : x.toUInt32 = 0x80000000 := UInt32.eq_of_toBitVec_eq hx
        have e2 : y.toUInt32 = 0xFFFFFFFF := UInt32.eq_of_toBitVec_eq hy'
        simp [isMin, isM1, e1, e2] at hov
      · refine (res_reg prof q g D _ _).2.trans ?_
        dsimp only
        rw [hS', hA']
        cases q <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, bv32_rt, divVal]
           rw [uint32_toUInt64_toBitVec]
           rfl)

/-- The dividend in `rax` and its extension in `rdx`. -/
theorem divSetup (prof : Profile) (w32 sg : Bool) {D : X64Reg} {g : Gprs} {x : UInt64}
    (hD : g.get D = x.toBitVec) :
    let g1 := RegInsn.run [if w32 then iMov32rr prof rax D else iMov64rr prof rax D,
      if sg then (if w32 then iCdq prof else iCqo prof)
      else iAlu32rr prof .xor (by decide) rdx rdx] g
    g1.get rax = (if w32 then (x.toBitVec.setWidth 32).setWidth 64 else x.toBitVec) ∧
    g1.get rdx = (if w32 then (if sg then (if x.toUInt32.toBitVec.msb then BitVec.allOnes 32
        else 0) else 0#32).setWidth 64
      else if sg then (if x.toBitVec.msb then BitVec.allOnes 64 else 0) else 0) ∧
    ∀ r, r ≠ rax → r ≠ rdx → g1.get r = g.get r := by
  have n20 : (rdx : X64Reg) ≠ rax := by decide
  have hk : ∀ (a b : BitVec 64) (r : X64Reg), r ≠ rax → r ≠ rdx →
      ((g.set rax a).set rdx b).get r = g.get r := fun a b r h0 h2 => by
    rw [gprs_get_set_ne _ h2.symm, gprs_get_set_ne _ h0.symm]
  cases w32 <;> cases sg <;>
    simp only [RegInsn.run_cons, RegInsn.run_nil, iMov32rr, iMov64rr, iCdq, iCqo, iAlu32rr,
      evalX64Alu, RegInsn.set1, Bool.false_eq_true, ↓reduceIte, gprs_get_set_self,
      gprs_get_set_ne _ n20, hD, low32_bv, BitVec.xor_self]
  · exact ⟨trivial, rfl, hk _ _⟩
  · exact ⟨trivial, trivial, hk _ _⟩
  · exact ⟨trivial, trivial, hk _ _⟩
  · exact ⟨trivial, trivial, hk _ _⟩

/-- **The dividing sequence computes the guest's division** when the divisor is not zero and
    the signed quotient fits, and hardware `#DE` does not occur. `mid` loads the divisor, if
    anything does, and leaves `rax` and `rdx` alone. -/
theorem divBody_spec (prof : Profile) (w32 sg q : Bool) {D S : X64Reg}
    {mid : List (RegInsn prof)} {g : Gprs} {x y : UInt64} (hD : g.get D = x.toBitVec)
    (hmid : ∀ g' : Gprs, (∀ r, r ≠ rax → r ≠ rdx → g'.get r = g.get r) →
      RegInsn.Pre mid g' ∧ (RegInsn.run mid g').get S = y.toBitVec ∧
      (RegInsn.run mid g').get rax = g'.get rax ∧ (RegInsn.run mid g').get rdx = g'.get rdx)
    (hz : isZero w32 y = false) (hov : (sg && isMin w32 x && isM1 w32 y) = false) :
    RegInsn.Pre (divBody prof w32 sg q D S mid) g ∧
      (RegInsn.run (divBody prof w32 sg q D S mid) g).get D = (divVal w32 sg q x y).toBitVec := by
  obtain ⟨hA, hB, hk⟩ := divSetup prof w32 sg hD
  obtain ⟨h1, h2, h3, h4⟩ := hmid _ hk
  obtain ⟨c1, c2⟩ := divCore prof w32 sg q D S _ x y h2 (h3.trans hA) (h4.trans hB) hz hov
  constructor
  · refine ⟨?_, ?_, RegInsn.pre_append _ _ _ h1 c1⟩
    · cases w32 <;> trivial
    · cases sg <;> cases w32 <;> trivial
  · unfold divBody
    rw [RegInsn.run_cons, RegInsn.run_cons, RegInsn.run_append]
    exact c2

theorem divBody_within (prof : Profile) (w32 sg q : Bool) (d : Fin 10) (S : X64Reg) (c1 : Bool)
    {mid : List (RegInsn prof)} (hmid : RegInsn.Within (footprint d true c1) mid) :
    RegInsn.Within (footprint d true c1) (divBody prof w32 sg q (hostReg d) S mid) := by
  refine ⟨?_, ?_, RegInsn.within_append _ _ hmid ⟨?_, ?_, trivial⟩⟩
  · cases w32 <;> exact fp_rax d true c1
  · cases sg <;> cases w32 <;> exact fp_rdx d c1
  · cases sg <;> cases w32 <;> exact fp_rax_rdx d c1
  · cases w32 <;> exact fp_dst d true c1

/-- What the emitter appends for the dividing sequence with no `mid`. -/
def emitDivTail (w32 sg q : Bool) (b : CodeBuf) (D S : X64Reg) : CodeBuf :=
  let b := if w32 then emitMov32rr b rax D else emitMov64rr b rax D
  let b := if sg then (if w32 then emitCdq b else emitCqo b) else emitAlu32rr b .xor rdx rdx
  let b := if w32 then (if sg then emitIdiv32 b S else emitDiv32 b S)
    else (if sg then emitIdiv64 b S else emitDiv64 b S)
  if w32 then emitMov32rr b D (if q then rax else rdx)
  else emitMov64rr b D (if q then rax else rdx)

theorem emits_divTail (prof : Profile) (w32 sg q : Bool) (b : CodeBuf) (D S : X64Reg) :
    Emits b (emitDivTail w32 sg q b D S) (divBody prof w32 sg q D S []) := by
  cases w32 <;> cases sg
  · exact (emits_mov64rr prof b rax D).cons ((emits_alu32rr prof _ .xor (by decide) rdx rdx).cons
      ((emits_div64 prof _ S).cons (emits_mov64rr prof _ D _)))
  · exact (emits_mov64rr prof b rax D).cons ((emits_cqo prof _).cons
      ((emits_idiv64 prof _ S).cons (emits_mov64rr prof _ D _)))
  · exact (emits_mov32rr prof b rax D).cons ((emits_alu32rr prof _ .xor (by decide) rdx rdx).cons
      ((emits_div32 prof _ S).cons (emits_mov32rr prof _ D _)))
  · exact (emits_mov32rr prof b rax D).cons ((emits_cdq prof _).cons
      ((emits_idiv32 prof _ S).cons (emits_mov32rr prof _ D _)))

/-! ## The guards -/

def testBytes (w32 : Bool) (S : X64Reg) : List Byte := if w32 then test32rr S S else test64rr S S

def cmpM1Bytes (w32 : Bool) (S : X64Reg) : List Byte :=
  if w32 then alu32ri32 .cmp S (-1) else alu64ri32 .cmp S (-1)

/-- The least signed value, to `rax`. -/
def iMin (prof : Profile) (w32 : Bool) : RegInsn prof :=
  if w32 then iMov32ri prof rax 0x80000000 else iMov64ri prof rax 0x8000000000000000

def minBytes (w32 : Bool) : List Byte :=
  if w32 then mov32ri rax 0x80000000 else mov64ri rax 0x8000000000000000

def cmpMinBytes (w32 : Bool) (D : X64Reg) : List Byte :=
  if w32 then alu32rr .cmp D rax else alu64rr .cmp D rax

theorem u32_beq_bv (x y : UInt32) : (x.toBitVec == y.toBitVec) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    exact fun hb => h (UInt32.eq_of_toBitVec_eq hb)

theorem u64_beq_bv (x y : UInt64) : (x.toBitVec == y.toBitVec) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    exact fun hb => h (UInt64.eq_of_toBitVec_eq hb)

theorem flag_test (prof : Profile) (w32 : Bool) {S : X64Reg} {G : Gprs} {y : UInt64}
    (hS : G.get S = y.toBitVec) :
    FlagInsn prof (testBytes w32 S) G .e (isZero w32 y) := by
  intro s htf hg hb
  cases w32
  · refine (step_test64rr prof s S S htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
    obtain ⟨af, hf⟩ := h.flags
    rw [hf]
    show (Rflags.arith _ _ _ _ _).cond 4 = _
    rw [rflags_cond_e_test, BitVec.and_self, hg, hS]
    exact u64_beq_bv y 0
  · refine (step_test32rr prof s S S htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
    obtain ⟨af, hf⟩ := h.flags
    rw [hf]
    show (Rflags.arith _ _ _ _ _).cond 4 = _
    rw [rflags_cond_e_test, BitVec.and_self, hg, hS, ← UInt64.toBitVec_toUInt32]
    exact u32_beq_bv y.toUInt32 0

theorem flag_cmpM1 (prof : Profile) (w32 : Bool) {S : X64Reg} {G : Gprs} {y : UInt64}
    (hS : G.get S = y.toBitVec) :
    FlagInsn prof (cmpM1Bytes w32 S) G .ne (!isM1 w32 y) := by
  intro s htf hg hb
  cases w32
  · refine (step_cmp64ri32 prof s S (-1) htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
    rw [h.flags]
    show (Rflags.arith _ _ _ _ _).cond 5 = _
    rw [rflags_cond_ne_sub, hg, hS]
    exact congrArg (!·) (u64_beq_bv y 0xFFFFFFFFFFFFFFFF)
  · refine (step_cmp32ri32 prof s S (-1) htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
    rw [h.flags]
    show (Rflags.arith _ _ _ _ _).cond 5 = _
    rw [rflags_cond_ne_sub, hg, hS, ← UInt64.toBitVec_toUInt32]
    exact congrArg (!·) (u32_beq_bv y.toUInt32 0xFFFFFFFF)

theorem flag_cmpMin (prof : Profile) (w32 : Bool) {D : X64Reg} {G : Gprs} {x : UInt64}
    (hD : G.get D = x.toBitVec)
    (hA : G.get rax = if w32 then (0x80000000 : UInt32).toBitVec.setWidth 64
      else (0x8000000000000000 : UInt64).toBitVec) :
    FlagInsn prof (cmpMinBytes w32 D) G .e (isMin w32 x) := by
  intro s htf hg hb
  cases w32
  · refine (step_cmp64rr prof s D rax htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
    rw [h.flags]
    show (Rflags.arith _ _ _ _ _).cond 4 = _
    rw [rflags_cond_e_sub, hg, hD, hA]
    exact u64_beq_bv x 0x8000000000000000
  · refine (step_cmp32rr prof s D rax htf hb).mono (fun s' h => ⟨h.base, ?_⟩)
    rw [h.flags]
    show (Rflags.arith _ _ _ _ _).cond 4 = _
    rw [rflags_cond_e_sub, hg, hD, hA, ← UInt64.toBitVec_toUInt32]
    exact u32_beq_bv x.toUInt32 0x80000000

/-! ## Outcomes -/

/-- Both fault arguments of a dividing slot refer to stubs in the image. They may coincide. -/
structure StubsOk (cb : CodeBuf) (offs : Array UInt32) (ptid zero ovf : UInt32) : Prop where
  zlt    : zero.toNat < offs.size
  zbound : offs[zero.toNat]!.toNat ≤ cb.bytes.size
  zin    : x64RemapOff cb offs offs[zero.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  olt    : ovf.toNat < offs.size
  obound : offs[ovf.toNat]!.toNat ≤ cb.bytes.size
  oin    : x64RemapOff cb offs offs[ovf.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  size   : cb.bytes.size < 2 ^ 31

/-- **What a dividing slot does.** The slot step to the end of its bytes; or the guest halts on
    a zero divisor and the host stands at the first byte of stub `zero`; or the guest halts on
    a signed overflow and the host stands at the first byte of stub `ovf`. -/
def DivOutcome (a : X64Arch) (E : Effect) (base : Addr) (cb : CodeBuf) (offs : Array UInt32)
    (ptid zero ovf : UInt32) (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (ms : X64Arch.MachineState) (n : Int) (off' : Nat) : Prop :=
  SlotStep a E base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n (st.vm.pc + 1) off' ∨
  TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
    { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } n
    (x64RemapOff cb offs offs[zero.toNat]!.toNat) ∨
  TrapStep a base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms .divByZeroOrOverflow
    { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_OVERFLOW } n
    (x64RemapOff cb offs offs[ovf.toNat]!.toNat)

/-- The guest side of a dividing slot: the step continues with the value of the division, or
    halts with the fault kind the operands call for. -/
def DivGuest (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) (w32 sg q : Bool)
    (d : Fin 10) (y : UInt64) : Prop :=
  let x := st.vm.getReg d.val.toUInt8
  (isZero w32 y = false → (sg && isMin w32 x && isM1 w32 y) = false →
    stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 (divVal w32 sg q x y)
      (st.vm.pc + 1))) ∧
  (isZero w32 y = true → stepPackedIr ir sys st = .halt .divByZeroOrOverflow
    { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO }) ∧
  ((sg && isMin w32 x && isM1 w32 y) = true → stepPackedIr ir sys st =
    .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_OVERFLOW })

/-! ## Division by a register -/

/-- The signed-overflow guard before its branch to the stub. -/
def emitOvfHead (w32 : Bool) (b : CodeBuf) (D S : X64Reg) : CodeBuf :=
  let b := if w32 then emitAlu32ri32 b .cmp S (-1) else emitAlu64ri32 b .cmp S (-1)
  let b := emitJccRel8 b .ne (if w32 then (if D.val ≥ 8 then 14 else 13) else 19)
  let b := if w32 then emitMov32ri b rax 0x80000000 else emitMov64ri b rax 0x8000000000000000
  if w32 then emitAlu32rr b .cmp D rax else emitAlu64rr b .cmp D rax

/-- What the emitter appends for a register division before the window reload. -/
def divRegBuf (w32 sg q : Bool) (b : CodeBuf) (D : X64Reg) (src : Sbpf.Reg) (zero ovf : UInt32) :
    CodeBuf :=
  let p := resolveGuestSrc b src rcx
  let b2 := if w32 then emitTest32rr p.1 p.2 p.2 else emitTest64rr p.1 p.2 p.2
  let b3 := emitJccFixup b2 .e zero
  let b5 := if sg then emitJccFixup (emitOvfHead w32 b3 D p.2) .e ovf else b3
  emitDivTail w32 sg q b5 D p.2

theorem alu64RegToBuf_div (b : CodeBuf) (sg q : Bool) (d : Fin 10) (src : Sbpf.Reg)
    (zero ovf : UInt32) (w0 w1 : Bool) :
    emitX64Alu64RegToBuf b (divOp sg q) d.val.toUInt8 src zero ovf w0 w1 =
      reloadWindows (divRegBuf false sg q b (hostReg d) src zero ovf) true
        (decide (src.toNat ≥ 10)) w0 w1 := by
  unfold divRegBuf
  cases sg <;> cases q <;>
    simp only [emitX64Alu64RegToBuf, emitX64Alu64Reg, divOp, fin10_not_ge10 d, ↓reduceIte,
      Bool.false_eq_true, hostRegOf_fin10, emitDivTail, emitOvfHead,
      show (AluOp.div == AluOp.div) = true from rfl, show (AluOp.sdiv == AluOp.sdiv) = true from rfl,
      show (AluOp.mod == AluOp.div) = false from rfl, show (AluOp.smod == AluOp.sdiv) = false from rfl]

theorem alu32RegToBuf_div (ver : Version) (b : CodeBuf) (sg q : Bool) (d : Fin 10)
    (src : Sbpf.Reg) (zero ovf : UInt32) (w0 w1 : Bool) :
    emitX64Alu32RegToBuf ver b (divOp sg q) d.val.toUInt8 src zero ovf w0 w1 =
      reloadWindows (divRegBuf true sg q b (hostReg d) src zero ovf) true
        (decide (src.toNat ≥ 10)) w0 w1 := by
  unfold divRegBuf
  cases sg <;> cases q <;>
    simp only [emitX64Alu32RegToBuf, emitX64Alu32Reg, divOp, fin10_not_ge10 d, ↓reduceIte,
      Bool.false_eq_true, hostRegOf_fin10, emitDivTail, emitOvfHead,
      show (AluOp.div == AluOp.div) = true from rfl, show (AluOp.sdiv == AluOp.sdiv) = true from rfl,
      show (AluOp.mod == AluOp.div) = false from rfl, show (AluOp.smod == AluOp.sdiv) = false from rfl]

theorem emitTestW_emits (w32 : Bool) (b : CodeBuf) (S : X64Reg) :
    (if w32 then emitTest32rr b S S else emitTest64rr b S S).bytes =
      CodeBuf.pushBytes b.bytes ((testBytes w32 S).map byteToU8) ∧
    (if w32 then emitTest32rr b S S else emitTest64rr b S S).fixups = b.fixups := by
  cases w32
  · exact ⟨emitTest64rr_bytes b S S, rfl⟩
  · exact ⟨X64OpSim.emitTest32rr_bytes b S S, rfl⟩

def ovfDisp (w32 : Bool) (D : X64Reg) : Int8 := if w32 then (if D.val ≥ 8 then 14 else 13) else 19

theorem emitOvfHead_emits (w32 : Bool) (b : CodeBuf) (D S : X64Reg) :
    (emitOvfHead w32 b D S).bytes = CodeBuf.pushBytes b.bytes
      ((cmpM1Bytes w32 S ++ jccRel8 .ne (ovfDisp w32 D) ++ minBytes w32 ++
        cmpMinBytes w32 D).map byteToU8) ∧
    (emitOvfHead w32 b D S).fixups = b.fixups := by
  have f1 : ∀ (b : CodeBuf) (op : X64AluOp) (x y : X64Reg),
      (emitAlu64rr b op x y).fixups = b.fixups := fun _ _ _ _ => rfl
  have f2 : ∀ (b : CodeBuf) (op : X64AluOp) (x y : X64Reg),
      (emitAlu32rr b op x y).fixups = b.fixups := fun _ _ _ _ => rfl
  have f3 : ∀ (b : CodeBuf) (x : X64Reg) (v : UInt64), (emitMov64ri b x v).fixups = b.fixups :=
    fun _ _ _ => rfl
  have f4 : ∀ (b : CodeBuf) (x : X64Reg) (v : UInt32), (emitMov32ri b x v).fixups = b.fixups :=
    fun _ _ _ => rfl
  have f5 : ∀ (b : CodeBuf) (cc : X64Cond) (v : Int8), (emitJccRel8 b cc v).fixups = b.fixups :=
    fun _ _ _ => rfl
  have f6 : ∀ (b : CodeBuf) (op : X64AluOp) (x : X64Reg) (v : Int32),
      (emitAlu64ri32 b op x v).fixups = b.fixups := fun _ _ _ _ => rfl
  have f7 : ∀ (b : CodeBuf) (op : X64AluOp) (x : X64Reg) (v : Int32),
      (emitAlu32ri32 b op x v).fixups = b.fixups := fun _ _ _ _ => by unfold emitAlu32ri32; x64_fix
  cases w32
  · refine ⟨?_, by simp only [emitOvfHead, Bool.false_eq_true, ↓reduceIte, f1, f3, f5, f6]⟩
    simp only [emitOvfHead, Bool.false_eq_true, ↓reduceIte, emitAlu64rr_bytes, emitMov64ri_bytes,
      emitJccRel8_bytes, emitAlu64ri32_bytes, cmpM1Bytes, ovfDisp, minBytes, cmpMinBytes,
      List.map_append, CodeBuf.pushBytes_append]
  · refine ⟨?_, by simp only [emitOvfHead, ↓reduceIte, f2, f4, f5, f7]⟩
    simp only [emitOvfHead, ↓reduceIte, emitAlu32rr_bytes, emitMov32ri_bytes,
      emitJccRel8_bytes, emitAlu32ri32_bytes, cmpM1Bytes, ovfDisp, minBytes, cmpMinBytes,
      List.map_append, CodeBuf.pushBytes_append]

/-- The skip over the overflow guard lands right after the guard's six-byte branch. -/
theorem ovfDisp_eq : ∀ (w32 : Bool) (d : Fin 10), (ovfDisp w32 (hostReg d)).toInt =
    ((minBytes w32).length + (cmpMinBytes w32 (hostReg d)).length + 6 : Nat) := by decide

theorem ovfDisp_le : ∀ (w32 : Bool) (d : Fin 10),
    (minBytes w32).length + (cmpMinBytes w32 (hostReg d)).length + 6 ≤ 127 := by decide

theorem mov_pos : ∀ d : Fin 10, 0 < (mov64rr rax (hostReg d)).length ∧
    0 < (mov32rr rax (hostReg d)).length := by decide

theorem ovf_skip {img : ByteArray} {o : Nat} (w32 : Bool) (d : Fin 10)
    (hb : X64BytesAt img o ((jccRel8 .ne (ovfDisp w32 (hostReg d))).map byteToU8)) :
    X64RelaxedJccAt img .ne o (o + 2)
      (o + 2 + (minBytes w32).length + (cmpMinBytes w32 (hostReg d)).length + 6) := by
  have h := ovfDisp_eq w32 d
  have hlen := ovfDisp_le w32 d
  have hD : ((o + 2 + (minBytes w32).length + (cmpMinBytes w32 (hostReg d)).length + 6 : Nat) :
      Int) - ((o + 2 : Nat) : Int) = (ovfDisp w32 (hostReg d)).toInt := by omega
  refine Or.inl ⟨rfl, by omega, by omega, ?_⟩
  rw [hD, Int8.ofInt_toInt]
  exact hb

theorem iMin_run (prof : Profile) (w32 : Bool) (G : Gprs) :
    RegInsn.bytes [iMin prof w32] = minBytes w32 ∧
    RegInsn.run [iMin prof w32] G = G.set rax (if w32 then (0x80000000 : UInt32).toBitVec.setWidth 64
      else (0x8000000000000000 : UInt64).toBitVec) := by
  cases w32 <;> exact ⟨rfl, rfl⟩

/-- **Division by a register, every form**: 64- or 32-bit, signed or unsigned, quotient or
    remainder, source in `r0..r10`, any spill flags. -/
theorem divReg_outcome (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid zero ovf : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {src : Sbpf.Reg}
    (w32 sg q w0 w1 : Bool)
    (hguest : DivGuest ir sys st w32 sg q d (st.vm.getReg src))
    (hsrc : SrcOk a.profile.feat ms.1 st.vm src)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows (divRegBuf w32 sg q b (hostReg d) src zero ovf) true
      (decide (src.toNat ≥ 10)) w0 w1) cb)
    (stubs : StubsOk cb offs ptid zero ovf)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    DivOutcome a (QuietWins a.profile.feat true (decide (src.toNat ≥ 10)) w0 w1) base cb offs ptid
      zero ovf ir sys st ms n
      (x64RemapOff cb offs (reloadWindows (divRegBuf w32 sg q b (hostReg d) src zero ovf) true
        (decide (src.toNat ≥ 10)) w0 w1).bytes.size) := by
  obtain ⟨gCont, gZero, gOvf⟩ := hguest
  have hload := hat.2
  have hsz := stubs.size
  -- the pieces, in order
  unfold divRegBuf at ext ⊢
  dsimp only at ext ⊢
  obtain ⟨e1b, e1f, e1r⟩ := resolve_emits b src rcx
  generalize resolveGuestSrc b src rcx = p at ext e1b e1f e1r ⊢
  obtain ⟨b1, S⟩ := p
  dsimp only at ext e1b e1f e1r ⊢
  subst e1r
  obtain ⟨e2b, e2f⟩ := emitTestW_emits w32 b1 (srcReg src rcx)
  generalize (if w32 then emitTest32rr b1 (srcReg src rcx) (srcReg src rcx)
    else emitTest64rr b1 (srcReg src rcx) (srcReg src rcx)) = b2 at ext e2b e2f ⊢
  generalize hb5 : (if sg then emitJccFixup (emitOvfHead w32 (emitJccFixup b2 .e zero) (hostReg d)
    (srcReg src rcx)) .e ovf else emitJccFixup b2 .e zero) = b5 at ext ⊢
  have e6 := emits_divTail a.profile w32 sg q b5 (hostReg d) (srcReg src rcx)
  generalize emitDivTail w32 sg q b5 (hostReg d) (srcReg src rcx) = b6 at ext e6 ⊢
  obtain ⟨e7b, e7f⟩ := reloadWindows_emits b6 true (decide (src.toNat ≥ 10)) w0 w1
  generalize reloadWindows b6 true (decide (src.toNat ≥ 10)) w0 w1 = b7 at ext e7b e7f ⊢
  -- extensions, last to first
  have x6 : X64Ext b6 cb :=
    (X64Ext.of_pure (by rw [e7b]; exact CodeBuf.isPrefix_pushBytes _ _) e7f).trans ext
  have x5 : X64Ext b5 cb := ext_of_seq e6 x6
  have x3 : X64Ext (emitJccFixup b2 .e zero) cb ∧
      (CodeBufFixupsWf (emitJccFixup b2 .e zero) → CodeBufFixupsWf b5) := by
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb5
      subst hb5
      exact ⟨x5, id⟩
    · simp only [↓reduceIte] at hb5
      subst hb5
      obtain ⟨x4, w5⟩ := ext_of_jcc wf x5
      obtain ⟨e4b, e4f⟩ := emitOvfHead_emits w32 (emitJccFixup b2 .e zero) (hostReg d)
        (srcReg src rcx)
      have x34 := X64Ext.of_pure (b := emitJccFixup b2 .e zero)
        (by rw [e4b]; exact CodeBuf.isPrefix_pushBytes _ _) e4f
      exact ⟨x34.trans x4, fun h => w5 (wf_of_ext_count h x34 (by rw [e4f]))⟩
  obtain ⟨x3, w35⟩ := x3
  obtain ⟨x2, w23⟩ := ext_of_jcc wf x3
  have x12 := X64Ext.of_pure (b := b1) (by rw [e2b]; exact CodeBuf.isPrefix_pushBytes _ _) e2f
  have x1 := x12.trans x2
  have x01 := X64Ext.of_pure (b := b) (by rw [e1b]; exact CodeBuf.isPrefix_pushBytes _ _) e1f
  -- well-formed cursors, first to last
  have hw1 := wf_of_ext_count hw x01 (by rw [e1f])
  have hw2 := wf_of_ext_count hw1 x12 (by rw [e2f])
  have hw3 := w23 hw2
  have hw5 := w35 hw3
  have hw6 := wf_of_seq e6 hw5
  -- placements
  obtain ⟨p1, o1⟩ := lay_bytes offs ptid hw wf e1b e1f x1
  obtain ⟨p2, o2⟩ := lay_bytes offs ptid hw1 wf e2b e2f x2
  obtain ⟨p3, o3⟩ := lay_jcc offs ptid hw2 wf x3 stubs.zlt stubs.zbound
  obtain ⟨p6, o6⟩ := lay_bytes offs ptid hw5 wf e6.1 e6.2 x6
  obtain ⟨p7, o7⟩ := lay_bytes offs ptid hw6 wf e7b e7f ext
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have hJz := Nat.lt_of_le_of_lt (Nat.le_trans (small _) stubs.zbound) hsz
  have hJo := Nat.lt_of_le_of_lt (Nat.le_trans (small _) stubs.obound) hsz
  have hlt3 : x64RemapOff cb offs (emitJccFixup b2 .e zero).bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (small _) x3.bytes.1) hsz
  have hlt5 : x64RemapOff cb offs b5.bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (small _) x5.bytes.1) hsz
  -- the run to the first branch
  obtain ⟨k1, G1, r1, hS1, hk1, hG1⟩ := src_run a rcx hsrc hrel hat p1
  rw [← o1] at r1
  have hD1 : G1.get (hostReg d) = (st.vm.getReg d.val.toUInt8).toBitVec := by
    rw [hk1 _ (hostReg_ne_rcx d)]
    exact hrel.1.2.2 d
  rw [o2] at p3
  have r2 := r1.cmpJcc hload (flag_test a.profile w32 hS1) p2 p3 (fun _ => stubs.zin)
    (by rw [← o2, ← o3]; exact hlt3) hJz
  cases hz : isZero w32 (st.vm.getReg src)
  case true =>
    rw [hz] at r2
    exact Or.inr (Or.inl (trap_of_run a (k := k1 + 1) hrel (gZero hz) hload r2
      (fun r _ hr => hk1 r hr)))
  case false =>
    rw [hz] at r2
    simp only [Bool.false_eq_true, ↓reduceIte] at r2
    rw [← o2, ← o3] at r2
    -- reach the dividing sequence, or the overflow stub
    have reach : (∃ k5 G5, Run a.profile base ms.1 k5 (x64RemapOff cb offs b5.bytes.size) G5 ∧
          (∀ r, r ≠ rax → G5.get r = G1.get r) ∧
          (sg && isMin w32 (st.vm.getReg d.val.toUInt8) && isM1 w32 (st.vm.getReg src)) = false) ∨
        (∃ k5 G5, Run a.profile base ms.1 (k5 + 1)
          (x64RemapOff cb offs offs[ovf.toNat]!.toNat) G5 ∧
          (∀ r, r ≠ rax → G5.get r = G1.get r) ∧
          (sg && isMin w32 (st.vm.getReg d.val.toUInt8) && isM1 w32 (st.vm.getReg src)) = true) := by
      cases sg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb5
        subst hb5
        exact Or.inl ⟨_, _, r2, fun _ _ => rfl, rfl⟩
      · simp only [↓reduceIte] at hb5
        subst hb5
        obtain ⟨e4b, e4f⟩ := emitOvfHead_emits w32 (emitJccFixup b2 .e zero) (hostReg d)
          (srcReg src rcx)
        obtain ⟨x4, -⟩ := ext_of_jcc wf x5
        have hw4 := wf_of_ext_count hw3 (X64Ext.of_pure
          (by rw [e4b]; exact CodeBuf.isPrefix_pushBytes _ _) e4f) (by rw [e4f])
        obtain ⟨p4, o4⟩ := lay_bytes offs ptid hw3 wf e4b e4f x4
        obtain ⟨p5, o5⟩ := lay_jcc offs ptid hw4 wf x5 stubs.olt stubs.obound
        generalize x64RemapOff cb offs (emitJccFixup b2 .e zero).bytes.size = R3 at *
        rw [List.map_append, List.map_append, List.map_append, x64BytesAt_append_iff,
          x64BytesAt_append_iff, x64BytesAt_append_iff] at p4
        obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := p4
        simp only [List.length_append, List.length_map] at q2 q3 q4 o4
        have hj2 : (jccRel8 .ne (ovfDisp w32 (hostReg d))).length = 2 := rfl
        rw [hj2] at q3 q4 o4
        have hskip := ovf_skip w32 d q2
        have hend5 : x64RemapOff cb offs (emitJccFixup (emitOvfHead w32 (emitJccFixup b2 .e zero)
            (hostReg d) (srcReg src rcx)) .e ovf).bytes.size =
            R3 + (cmpM1Bytes w32 (srcReg src rcx)).length + 2 + (minBytes w32).length +
              (cmpMinBytes w32 (hostReg d)).length + 6 := by rw [o5, o4]; omega
        rw [hend5] at hlt5
        have hin5 : R3 + (cmpM1Bytes w32 (srcReg src rcx)).length + 2 + (minBytes w32).length +
            (cmpMinBytes w32 (hostReg d)).length + 6 <
            (finalizeX64CodeBuf cb offs ptid).1.size := by
          have h1 := p6.1
          rw [hend5, List.length_map] at h1
          have h2 : 0 < (RegInsn.bytes (divBody a.profile w32 true q (hostReg d) (srcReg src rcx)
              [])).length := by
            cases w32
            · show 0 < ((mov64rr rax (hostReg d)) ++ _).length
              rw [List.length_append]
              exact Nat.add_pos_left (mov_pos d).1 _
            · show 0 < ((mov32rr rax (hostReg d)) ++ _).length
              rw [List.length_append]
              exact Nat.add_pos_left (mov_pos d).2 _
          omega
        have r3 := r2.cmpJcc hload (flag_cmpM1 a.profile w32 hS1) q1 hskip (fun _ => hin5)
          (by omega) hlt5
        cases hm1 : isM1 w32 (st.vm.getReg src)
        · rw [hm1] at r3
          simp only [Bool.not_false, ↓reduceIte] at r3
          rw [← hend5] at r3
          exact Or.inl ⟨_, _, r3, fun _ _ => rfl, by simp⟩
        · rw [hm1] at r3
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at r3
          obtain ⟨m1, m2⟩ := iMin_run a.profile w32 G1
          have r4 := r3.seq hload [iMin a.profile w32] (by rw [m1]; exact bytesAt_cast q3 (by omega))
            (by cases w32 <;> exact ⟨trivial, trivial⟩)
          rw [m1, m2] at r4
          have hD4 : (G1.set rax (if w32 then (0x80000000 : UInt32).toBitVec.setWidth 64
              else (0x8000000000000000 : UInt64).toBitVec)).get (hostReg d) =
              (st.vm.getReg d.val.toUInt8).toBitVec := by
            rw [gprs_get_set_ne _ (hostReg_ne_rax d).symm]
            exact hD1
          have r5 := r4.cmpJcc hload (flag_cmpMin a.profile w32 hD4 (gprs_get_set_self _ _ _))
            (bytesAt_cast q4 (by omega))
            (fall := x64RemapOff cb offs (emitOvfHead w32 (emitJccFixup b2 .e zero) (hostReg d)
              (srcReg src rcx)).bytes.size + 6)
            (J := x64RemapOff cb offs offs[ovf.toNat]!.toNat)
            (by
              have e : R3 + (cmpM1Bytes w32 (srcReg src rcx)).length + 2 + (minBytes w32).length +
                  (cmpMinBytes w32 (hostReg d)).length =
                  x64RemapOff cb offs (emitOvfHead w32 (emitJccFixup b2 .e zero) (hostReg d)
                    (srcReg src rcx)).bytes.size := by rw [o4]; omega
              rw [e]
              exact p5) (fun _ => stubs.oin) (by omega) hJo
          have hkeep5 : ∀ r, r ≠ rax → (G1.set rax (if w32 then
              (0x80000000 : UInt32).toBitVec.setWidth 64
              else (0x8000000000000000 : UInt64).toBitVec)).get r = G1.get r :=
            fun r hr => gprs_get_set_ne _ (Ne.symm hr) _
          cases hmn : isMin w32 (st.vm.getReg d.val.toUInt8)
          · rw [hmn] at r5
            simp only [Bool.false_eq_true, ↓reduceIte] at r5
            rw [← o5] at r5
            exact Or.inl ⟨_, _, r5, hkeep5, rfl⟩
          · rw [hmn] at r5
            exact Or.inr ⟨_, _, r5, hkeep5, rfl⟩
    rcases reach with ⟨k5, G5, r5, hk5, hno⟩ | ⟨k5, G5, r5, hk5, hyes⟩
    · left
      have hSne : srcReg src rcx ≠ rax ∧ srcReg src rcx ≠ rdx := by
        rcases srcReg_cases src rcx with ⟨i, hi⟩ | hi
        · rw [hi]; exact ⟨hostReg_ne_rax i, hostReg_ne_rdx i⟩
        · rw [hi]; exact ⟨by decide, by decide⟩
      have hS5 : G5.get (srcReg src rcx) = (st.vm.getReg src).toBitVec := by
        rw [hk5 _ hSne.1]; exact hS1
      have hD5 : G5.get (hostReg d) = (st.vm.getReg d.val.toUInt8).toBitVec := by
        rw [hk5 _ (hostReg_ne_rax d)]; exact hD1
      obtain ⟨hpre, hval⟩ := divBody_spec a.profile w32 sg q (mid := []) (S := srcReg src rcx)
        hD5
        (fun g' hg' => ⟨trivial, (hg' _ hSne.1 hSne.2).trans hS5, rfl, rfl⟩) hz hno
      have r6 := r5.seq hload _ p6 hpre
      rw [← o6] at r6
      have hwithin := divBody_within a.profile w32 sg q d (srcReg src rcx)
        (decide (src.toNat ≥ 10)) (mid := []) trivial
      have hs := slot_of_run a (d := d) true (decide (src.toNat ≥ 10)) w0 w1 hrel (gCont hz hno)
        hload r6 (fun r hr => ?_) hval p7
      · rw [← o7] at hs
        exact hs
      · rw [RegInsn.run_frame _ hwithin G5 r hr]
        have hr0 : r ≠ rax := footprint_ne_rax d _ _ r hr
        rw [hk5 r hr0]
        by_cases hlt : src.toNat < 10
        · rw [hG1 hlt]
        · have hc : decide (src.toNat ≥ 10) = true := decide_eq_true (by omega)
          rw [hc] at hr
          exact hk1 r (footprint_ne_win1 d true r hr).symm
    · right; right
      exact trap_of_run a hrel (gOvf hyes) hload r5
        (fun r h0 h1 => (hk5 r h0).trans (hk1 r h1))

/-! ## Division by an immediate -/

/-- In the 32-bit forms only the low half of the divisor counts. -/
theorem div_low {y y' : UInt64} (h : y.toUInt32 = y'.toUInt32) (sg q : Bool) (x : UInt64) :
    divVal true sg q x y = divVal true sg q x y' ∧ isZero true y = isZero true y' ∧
      isM1 true y = isM1 true y' := by
  simp only [divVal, isZero, isM1, ↓reduceIte, h, and_self]

/-- Divide by `-1`: negation, or zero for the remainder. -/
theorem divVal_neg1 (q : Bool) (x : UInt64) :
    divVal false true q x 0xFFFFFFFFFFFFFFFF = (if q then 0 - x else 0) ∧
    divVal true true q x 0xFFFFFFFFFFFFFFFF =
      (if q then (0 - x.toUInt32).toUInt64 else 0) := by
  have h64 : (Int64.ofUInt64 0xFFFFFFFFFFFFFFFF).toInt = -1 := by decide
  have h32 : (Int32.ofUInt32 (0xFFFFFFFFFFFFFFFF : UInt64).toUInt32).toInt = -1 := by decide
  cases q
  · constructor
    · simp only [divVal, Bool.false_eq_true, ↓reduceIte, h64, Int.tmod_neg, Int.tmod_one]
      rfl
    · simp only [divVal, Bool.false_eq_true, ↓reduceIte, h32, Int.tmod_neg, Int.tmod_one]
      rfl
  · constructor
    · simp only [divVal, Bool.false_eq_true, ↓reduceIte, h64, Int.tdiv_neg, Int.tdiv_one]
      apply UInt64.eq_of_toBitVec_eq
      show BitVec.ofInt 64 (-(x.toBitVec.toInt)) = 0#64 - x.toBitVec
      rw [BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.zero_sub]
    · simp only [divVal, ↓reduceIte, h32, Int.tdiv_neg, Int.tdiv_one]
      refine congrArg UInt32.toUInt64 (UInt32.eq_of_toBitVec_eq ?_)
      show BitVec.ofInt 32 (-(x.toUInt32.toBitVec.toInt)) = 0#32 - x.toUInt32.toBitVec
      rw [BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.zero_sub]

/-- What the emitter appends for a signed division by the immediate `-1`. -/
def divM1Buf (w32 q : Bool) (b : CodeBuf) (D : X64Reg) (ovf : UInt32) : CodeBuf :=
  let b := if w32 then emitMov32ri b rax 0x80000000 else emitMov64ri b rax 0x8000000000000000
  let b := if w32 then emitAlu32rr b .cmp D rax else emitAlu64rr b .cmp D rax
  let b := emitJccFixup b .e ovf
  if q then (if w32 then emitNeg32 b D else emitNeg64 b D) else emitAlu32rr b .xor D D

/-- The instructions after the overflow branch. -/
def m1Seq (prof : Profile) (w32 q : Bool) (D : X64Reg) : List (RegInsn prof) :=
  [if q then (if w32 then iNeg32 prof D else iNeg64 prof D) else iAlu32rr prof .xor (by decide) D D]

theorem m1Seq_val (prof : Profile) (w32 q : Bool) {D : X64Reg} {g : Gprs} {x : UInt64}
    (hD : g.get D = x.toBitVec) : (RegInsn.run (m1Seq prof w32 q D) g).get D =
      (divVal w32 true q x 0xFFFFFFFFFFFFFFFF).toBitVec := by
  obtain ⟨h64, h32⟩ := divVal_neg1 q x
  cases w32 <;> cases q <;>
    simp only [h64, h32, m1Seq, RegInsn.run_cons, RegInsn.run_nil, iNeg32, iNeg64, iAlu32rr,
      RegInsn.set1, Bool.false_eq_true, ↓reduceIte, gprs_get_set_self, hD, evalX64Alu,
      BitVec.xor_self]
  · rfl
  · rfl
  · rfl
  · rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_sub, UInt64.toBitVec_toUInt32]
    rfl

/-- **Signed division by the immediate `-1`**: the overflow edge, or a negation (the remainder
    is zero). No window register is touched. -/
theorem divM1_outcome (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid zero ovf : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} (w32 q w0 w1 : Bool)
    (hguest : DivGuest ir sys st w32 true q d 0xFFFFFFFFFFFFFFFF)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (divM1Buf w32 q b (hostReg d) ovf) cb) (stubs : StubsOk cb offs ptid zero ovf)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    DivOutcome a (QuietWins a.profile.feat false false w0 w1) base cb offs ptid zero ovf ir sys
      st ms n (x64RemapOff cb offs (divM1Buf w32 q b (hostReg d) ovf).bytes.size) := by
  obtain ⟨gCont, -, gOvf⟩ := hguest
  have hload := hat.2
  have hz : isZero w32 0xFFFFFFFFFFFFFFFF = false := by cases w32 <;> decide
  have hm : isM1 w32 0xFFFFFFFFFFFFFFFF = true := by cases w32 <;> decide
  unfold divM1Buf at ext ⊢
  dsimp only at ext ⊢
  have e1 : (if w32 then emitAlu32rr (if w32 then emitMov32ri b rax 0x80000000
      else emitMov64ri b rax 0x8000000000000000) .cmp (hostReg d) rax
      else emitAlu64rr (if w32 then emitMov32ri b rax 0x80000000
      else emitMov64ri b rax 0x8000000000000000) .cmp (hostReg d) rax).bytes =
      CodeBuf.pushBytes b.bytes ((minBytes w32 ++ cmpMinBytes w32 (hostReg d)).map byteToU8) ∧
      (if w32 then emitAlu32rr (if w32 then emitMov32ri b rax 0x80000000
      else emitMov64ri b rax 0x8000000000000000) .cmp (hostReg d) rax
      else emitAlu64rr (if w32 then emitMov32ri b rax 0x80000000
      else emitMov64ri b rax 0x8000000000000000) .cmp (hostReg d) rax).fixups = b.fixups := by
    have f1 : ∀ (b : CodeBuf) (op : X64AluOp) (x y : X64Reg),
        (emitAlu64rr b op x y).fixups = b.fixups := fun _ _ _ _ => rfl
    have f3 : ∀ (b : CodeBuf) (x : X64Reg) (v : UInt64), (emitMov64ri b x v).fixups = b.fixups :=
      fun _ _ _ => rfl
    cases w32
    · simp only [Bool.false_eq_true, ↓reduceIte, f1, f3, emitAlu64rr_bytes, emitMov64ri_bytes,
        minBytes, cmpMinBytes, List.map_append, CodeBuf.pushBytes_append, and_self]
    · exact ⟨by simp only [↓reduceIte, emitAlu32rr_bytes, emitMov32ri_bytes,
        minBytes, cmpMinBytes, List.map_append, CodeBuf.pushBytes_append], rfl⟩
  generalize (if w32 then emitAlu32rr (if w32 then emitMov32ri b rax 0x80000000
      else emitMov64ri b rax 0x8000000000000000) .cmp (hostReg d) rax
      else emitAlu64rr (if w32 then emitMov32ri b rax 0x80000000
      else emitMov64ri b rax 0x8000000000000000) .cmp (hostReg d) rax) = b1 at ext e1 ⊢
  obtain ⟨e1b, e1f⟩ := e1
  have e3 : Emits (emitJccFixup b1 .e ovf) (if q then (if w32 then emitNeg32 (emitJccFixup b1 .e
      ovf) (hostReg d) else emitNeg64 (emitJccFixup b1 .e ovf) (hostReg d))
      else emitAlu32rr (emitJccFixup b1 .e ovf) .xor (hostReg d) (hostReg d))
      (m1Seq a.profile w32 q (hostReg d)) := by
    cases q
    · exact emits_alu32rr _ _ .xor (by decide) _ _
    · cases w32
      · exact emits_neg64 _ _ _
      · exact emits_neg32 _ _ _
  generalize (if q then (if w32 then emitNeg32 (emitJccFixup b1 .e ovf) (hostReg d)
      else emitNeg64 (emitJccFixup b1 .e ovf) (hostReg d))
      else emitAlu32rr (emitJccFixup b1 .e ovf) .xor (hostReg d) (hostReg d)) = b3 at ext e3 ⊢
  have x2 := ext_of_seq e3 ext
  obtain ⟨x1, w12⟩ := ext_of_jcc wf x2
  have hw1 := wf_of_ext_count hw (X64Ext.of_pure
    (by rw [e1b]; exact CodeBuf.isPrefix_pushBytes _ _) e1f) (by rw [e1f])
  have hw2 := w12 hw1
  obtain ⟨p1, o1⟩ := lay_bytes offs ptid hw wf e1b e1f x1
  obtain ⟨p2, o2⟩ := lay_jcc offs ptid hw1 wf x2 stubs.olt stubs.obound
  obtain ⟨p3, o3⟩ := lay_bytes offs ptid hw2 wf e3.1 e3.2 ext
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have hJo := Nat.lt_of_le_of_lt (Nat.le_trans (small _) stubs.obound) stubs.size
  have hlt2 : x64RemapOff cb offs (emitJccFixup b1 .e ovf).bytes.size < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (small _) x2.bytes.1) stubs.size
  rw [List.map_append, x64BytesAt_append_iff, List.length_map] at p1
  obtain ⟨m1, m2⟩ := iMin_run a.profile w32 ms.1.cpu.gpr
  have r1 := (Run.start (prof := a.profile) hrel.1.1 hat.1).seq hload [iMin a.profile w32]
    (by rw [m1]; exact p1.1) (by cases w32 <;> exact ⟨trivial, trivial⟩)
  rw [m1, m2] at r1
  have hD1 : (ms.1.cpu.gpr.set rax (if w32 then (0x80000000 : UInt32).toBitVec.setWidth 64
      else (0x8000000000000000 : UInt64).toBitVec)).get (hostReg d) =
      (st.vm.getReg d.val.toUInt8).toBitVec := by
    rw [gprs_get_set_ne _ (hostReg_ne_rax d).symm]
    exact hrel.1.2.2 d
  rw [List.length_append, ← Nat.add_assoc] at o1
  have r2 := r1.cmpJcc hload (flag_cmpMin a.profile w32 hD1 (gprs_get_set_self _ _ _)) p1.2
    (by rw [← o1]; exact p2) (fun _ => stubs.oin) (by rw [← o2]; exact hlt2) hJo
  cases hmn : isMin w32 (st.vm.getReg d.val.toUInt8)
  · rw [hmn] at r2
    simp only [Bool.false_eq_true, ↓reduceIte] at r2
    rw [← o2] at r2
    have r3 := r2.seq hload _ p3 ⟨by cases q <;> cases w32 <;> trivial, trivial⟩
    rw [← o3] at r3
    left
    have hs := slot_of_run a (d := d) false false w0 w1 hrel (gCont hz (by simp [hmn])) hload r3
      (fun r hr => ?_) (m1Seq_val a.profile w32 q hD1) (by
        have h := p3.1
        rw [List.length_map] at h
        exact (x64BytesAt_nil _ _).mpr (by rw [o3]; exact h))
    · exact hs
    · have hwi : RegInsn.Within (footprint d false false) (m1Seq a.profile w32 q (hostReg d)) :=
        ⟨by cases q <;> cases w32 <;> exact fp_dst d false false, trivial⟩
      rw [RegInsn.run_frame _ hwi _ r hr,
        gprs_get_set_ne _ (footprint_ne_rax d _ _ r hr).symm]
  · rw [hmn] at r2
    right; right
    exact trap_of_run a hrel (gOvf (by simp [hmn, hm])) hload r2
      (fun r h0 _ => gprs_get_set_ne _ (Ne.symm h0) _)

/-- What the emitter appends for a signed division by any other non-zero immediate, before the
    window reload. -/
def divImmBuf (w32 q : Bool) (b : CodeBuf) (D : X64Reg) (imm : Int32) : CodeBuf :=
  let b := if w32 then emitMov32rr b rax D else emitMov64rr b rax D
  let b := if w32 then emitCdq b else emitCqo b
  let b := if w32 then emitMov32ri b rcx imm.toUInt32 else emitSext32Compact b rcx imm
  let b := if w32 then emitIdiv32 b rcx else emitIdiv64 b rcx
  if w32 then emitMov32rr b D (if q then rax else rdx)
  else emitMov64rr b D (if q then rax else rdx)

/-- The divisor load. -/
def immMid (prof : Profile) (w32 : Bool) (imm : Int32) : List (RegInsn prof) :=
  if w32 then [iMov32ri prof rcx imm.toUInt32] else sext32Seq prof rcx imm

/-- The divisor the host loads. -/
def immDivisor (w32 : Bool) (imm : Int32) : UInt64 :=
  if w32 then imm.toUInt32.toUInt64 else sext32To64 imm

theorem emits_divImm (prof : Profile) (w32 q : Bool) (b : CodeBuf) (D : X64Reg) (imm : Int32) :
    Emits b (divImmBuf w32 q b D imm) (divBody prof w32 true q D rcx (immMid prof w32 imm)) := by
  cases w32
  · exact (emits_mov64rr prof b rax D).cons ((emits_cqo prof _).cons
      ((emits_sext32 prof _ rcx imm).append
        ((emits_idiv64 prof _ rcx).cons (emits_mov64rr prof _ D _))))
  · exact (emits_mov32rr prof b rax D).cons ((emits_cdq prof _).cons
      ((emits_mov32ri prof _ rcx _).cons
        ((emits_idiv32 prof _ rcx).cons (emits_mov32rr prof _ D _))))

theorem immMid_run (prof : Profile) (w32 : Bool) (imm : Int32) (g : Gprs) :
    RegInsn.Pre (immMid prof w32 imm) g ∧
      RegInsn.run (immMid prof w32 imm) g = g.set rcx (immDivisor w32 imm).toBitVec := by
  cases w32
  · exact ⟨pre_sext32 prof rcx imm g, sext32Seq_run prof rcx imm g⟩
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    show g.set rcx (imm.toUInt32.toBitVec.setWidth 64) = g.set rcx imm.toUInt32.toUInt64.toBitVec
    rw [uint32_toUInt64_toBitVec]

/-- **Signed division by an immediate other than `0` and `-1`**: no guard, one `IDIV`. -/
theorem divImm_slot (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {imm : Int32}
    (w32 q w0 w1 : Bool) (hguest : DivGuest ir sys st w32 true q d (immDivisor w32 imm))
    (hz : isZero w32 (immDivisor w32 imm) = false) (hm1 : isM1 w32 (immDivisor w32 imm) = false)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows (divImmBuf w32 q b (hostReg d) imm) true true w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietWins a.profile.feat true true w0 w1) base (finalizeX64CodeBuf cb offs ptid).1
      ir sys st ms n (st.vm.pc + 1) (x64RemapOff cb offs
        (reloadWindows (divImmBuf w32 q b (hostReg d) imm) true true w0 w1).bytes.size) := by
  obtain ⟨hpre, hval⟩ := divBody_spec a.profile w32 true q (D := hostReg d) (S := rcx)
    (mid := immMid a.profile w32 imm) (g := ms.1.cpu.gpr) (hrel.1.2.2 d)
    (fun g' _ => by
      obtain ⟨h1, h2⟩ := immMid_run a.profile w32 imm g'
      refine ⟨h1, ?_, ?_, ?_⟩
      · rw [h2, gprs_get_set_self]
      · rw [h2, gprs_get_set_ne _ (by decide : rcx ≠ rax)]
      · rw [h2, gprs_get_set_ne _ (by decide : rcx ≠ rdx)]) hz (by simp [hm1])
  refine slot_of_seq a base true true w0 w1 _ hrel (hguest.1 hz (by simp [hm1]))
    (emits_divImm a.profile w32 q b (hostReg d) imm)
    (divBody_within a.profile w32 true q d rcx true ?_) hpre hval hw wf ext hat
  cases w32
  · exact within_sext32 a.profile rcx imm (fp_rcx d true)
  · exact ⟨fp_rcx d true, trivial⟩

/-- **Unsigned division by a non-zero constant, quotient or remainder**, by its multiply plan. -/
theorem constDiv_slot (a : X64Arch) (base : Addr) {b b1 cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {n : Int} {next : Nat} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {v : UInt64} (clob w0 w1 : Bool)
    (is : List (RegInsn a.profile))
    (hplan : (∃ q dv pl, Udiv64MagicValid dv pl ∧ clob = plan64Clob pl ∧
        is = constDiv64Seq a.profile q (hostReg d) dv pl ∧
        b1 = (if q then emitX64ConstUdiv64Plan b (hostReg d) pl
          else emitX64ConstUmod64Plan b (hostReg d) dv pl) ∧
        v = (if q then st.vm.getReg d.val.toUInt8 / dv else st.vm.getReg d.val.toUInt8 % dv)) ∨
      (∃ q dv pl, Udiv32MagicValid dv pl ∧ clob = plan32Clob pl ∧
        is = constDiv32Seq a.profile q (hostReg d) dv pl ∧
        b1 = (if q then emitX64ConstUdiv32Plan b (hostReg d) pl
          else emitX64ConstUmod32Plan b (hostReg d) dv pl) ∧
        v = (if q then (st.vm.getReg d.val.toUInt8).toUInt32 / dv
          else (st.vm.getReg d.val.toUInt8).toUInt32 % dv).toUInt64))
    (guest : stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v next))
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b1 clob false w0 w1) cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (QuietWins a.profile.feat clob false w0 w1) base
      (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n next
      (x64RemapOff cb offs (reloadWindows b1 clob false w0 w1).bytes.size) := by
  have h2 : clob = true → ((FrameSpec.regBit rdx.val &&& footprint d clob false) ==
      FrameSpec.regBit rdx.val) = true ∧
      (((FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val) &&& footprint d clob false) ==
        (FrameSpec.regBit rax.val ||| FrameSpec.regBit rdx.val)) = true := by
    intro h
    subst h
    exact ⟨fp_rdx d false, fp_rax_rdx d false⟩
  rcases hplan with ⟨q, dv, pl, hv, rfl, rfl, rfl, rfl⟩ | ⟨q, dv, pl, hv, rfl, rfl, rfl, rfl⟩
  · exact slot_of_seq a base _ false w0 w1 _ hrel guest (emits_constDiv64 a.profile q b _ dv pl)
      (constDiv64_within a.profile q dv pl (fp_dst d _ _) (fp_rax d _ _) h2)
      (constDiv64_pre a.profile q _ dv pl _)
      (constDiv64_val a.profile q (hostReg_ne_rax d) (hostReg_ne_rdx d) hv _ (hrel.1.2.2 d))
      hw wf ext hat
  · exact slot_of_seq a base _ false w0 w1 _ hrel guest (emits_constDiv32 a.profile q b _ dv pl)
      (constDiv32_within a.profile q dv pl (fp_dst d _ _) (fp_rax d _ _) h2)
      (constDiv32_pre a.profile q _ dv pl _)
      (constDiv32_val a.profile q (hostReg_ne_rax d) (hostReg_ne_rdx d) hv _ (hrel.1.2.2 d))
      hw wf ext hat

/-! ## The guest side -/

theorem guest_alu32Reg_trap {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {aop : AluOp} {dst src : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .alu32Reg aop dst src)
    (hv : evalAlu32 ir.version aop false (st.vm.getReg dst) (st.vm.getReg src) = none) :
    stepPackedIr ir sys st = .halt .divByZeroOrOverflow
      { st.vm with cu := st.vm.cu - 1,
                   faultKind := divFaultKind32 aop (st.vm.getReg dst) (st.vm.getReg src) } := by
  have hv' : evalAlu32 ir.version aop false
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = none := hv
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hv']
  rfl

/-- `DivGuest` from the two guest case lemmas of a slot. -/
theorem DivGuest.of_eval {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {w32 sg q isImm : Bool} {d : Fin 10} {y : UInt64}
    (himm : (isImm && ir.version.enablePqr && !w32 && !sg) = false)
    (hcont : ∀ v, (if w32 then evalAlu32 ir.version (divOp sg q) isImm
        (st.vm.getReg d.val.toUInt8) y
        else evalAlu64 ir.version (divOp sg q) isImm (st.vm.getReg d.val.toUInt8) y) = some v →
      stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v (st.vm.pc + 1)))
    (htrap : (if w32 then evalAlu32 ir.version (divOp sg q) isImm
        (st.vm.getReg d.val.toUInt8) y
        else evalAlu64 ir.version (divOp sg q) isImm (st.vm.getReg d.val.toUInt8) y) = none →
      stepPackedIr ir sys st = .halt .divByZeroOrOverflow
        { st.vm with cu := st.vm.cu - 1, faultKind :=
          if w32 then divFaultKind32 (divOp sg q) (st.vm.getReg d.val.toUInt8) y
          else divFaultKind64 (divOp sg q) (st.vm.getReg d.val.toUInt8) y }) :
    DivGuest ir sys st w32 sg q d y := by
  rw [eval_div ir.version w32 sg q isImm _ y himm] at hcont htrap
  obtain ⟨k1, k2⟩ := kind_div w32 sg q (st.vm.getReg d.val.toUInt8) y
  refine ⟨fun hz ho => hcont _ (by simp only [hz, ho]; rfl), fun hz => ?_, fun ho => ?_⟩
  · rw [htrap (by simp only [hz]; rfl), k1 hz]
  · rw [htrap (by simp only [ho, Bool.or_true]; rfl), k2 ho]

theorem DivGuest.reg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {w32 sg q : Bool} {d : Fin 10} {src : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = if w32 then .alu32Reg (divOp sg q) d.val.toUInt8 src
      else .alu64Reg (divOp sg q) d.val.toUInt8 src) :
    DivGuest ir sys st w32 sg q d (st.vm.getReg src) := by
  cases w32
  · exact DivGuest.of_eval (isImm := false) rfl
      (fun v hv => stepPackedIr_alu64Reg hcu hpc hcold hop hv)
      (fun hv => guest_alu64Reg_trap hcu hpc hcold hop hv)
  · exact DivGuest.of_eval (isImm := false) rfl
      (fun v hv => guest_alu32Reg hcu hpc hcold hop hv)
      (fun hv => guest_alu32Reg_trap hcu hpc hcold hop hv)

theorem DivGuest.imm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {w32 sg q : Bool} {d : Fin 10} {imm : Int32} (hs : (w32 || sg) = true)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = if w32 then .alu32Imm (divOp sg q) d.val.toUInt8 imm
      else .alu64Imm (divOp sg q) d.val.toUInt8 imm) :
    DivGuest ir sys st w32 sg q d (sext32To64 imm) := by
  cases w32
  · have hsg : sg = true := by simpa using hs
    subst hsg
    exact DivGuest.of_eval (isImm := true) (by simp)
      (fun v hv => guest_alu64Imm hcu hpc hcold hop hv)
      (fun hv => guest_alu64Imm_trap hcu hpc hcold hop hv)
  · exact DivGuest.of_eval (isImm := true) (by simp)
      (fun v hv => guest_alu32Imm hcu hpc hcold hop hv)
      (fun hv => guest_alu32Imm_trap hcu hpc hcold hop hv)

/-- `DivGuest` reads only the half of the divisor the operation reads. -/
theorem DivGuest.congr {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {sg q : Bool} {d : Fin 10} {y y' : UInt64} (h : y.toUInt32 = y'.toUInt32)
    (hg : DivGuest ir sys st true sg q d y) : DivGuest ir sys st true sg q d y' := by
  obtain ⟨h1, h2, h3⟩ := div_low h sg q (st.vm.getReg d.val.toUInt8)
  unfold DivGuest at hg ⊢
  dsimp only at hg ⊢
  rw [h1, h2, h3] at hg
  exact hg

/-! ## What the emitter appends for an immediate -/

theorem i32_of_u32 {a b : Int32} (h : a.toUInt32 = b.toUInt32) : a = b := by
  cases a; cases b; cases h; rfl

theorem imm_neg1 (imm : Int32) : ((sext32To64 imm == 0xFFFFFFFFFFFFFFFF) = (imm == -1)) ∧
    ((imm.toUInt32 == 0xFFFFFFFF) = (imm == -1)) ∧ ((sext32To64 imm == 0) = (imm == 0)) ∧
    ((imm.toUInt32 == 0) = (imm == 0)) := by
  have hlow : ∀ j : Int32, sext32To64 imm = sext32To64 j → imm = j := fun j h => by
    have := congrArg UInt64.toUInt32 h
    rw [sext32_toUInt32, sext32_toUInt32] at this
    exact i32_of_u32 this
  have h1 : sext32To64 (-1) = 0xFFFFFFFFFFFFFFFF := by decide
  have h2 : (-1 : Int32).toUInt32 = 0xFFFFFFFF := by decide
  have h3 : (0 : Int32).toUInt32 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : imm = -1
    · subst h; decide
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne, ← h1]
      exact fun he => h (hlow _ he)
  · by_cases h : imm = -1
    · subst h; decide
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne, ← h2]
      exact fun he => h (i32_of_u32 he)
  · by_cases h : imm = 0
    · subst h; decide
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne, ← sext32_zero]
      exact fun he => h (hlow _ he)
  · by_cases h : imm = 0
    · subst h; decide
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne, ← h3]
      exact fun he => h (i32_of_u32 he)

theorem reload_ff (b : CodeBuf) (w0 w1 : Bool) : reloadWindows b false false w0 w1 = b := rfl

/-- The immediate forms of the emitters, by the value of the immediate. -/
theorem aluImmToBuf_div (ver : Version) (b : CodeBuf) (w32 sg q : Bool) (d : Fin 10)
    (imm : Int32) (zero ovf : UInt32) (w0 w1 : Bool) :
    let out := if w32 then emitX64Alu32ImmToBuf ver b (divOp sg q) d.val.toUInt8 imm zero ovf w0 w1
      else emitX64Alu64ImmToBuf ver b (divOp sg q) d.val.toUInt8 imm zero ovf w0 w1
    (imm = 0 → out = emitJmpFixup b zero) ∧
    (sg = true → imm = -1 → out = divM1Buf w32 q b (hostReg d) ovf) ∧
    (sg = true → imm ≠ 0 → imm ≠ -1 →
      out = reloadWindows (divImmBuf w32 q b (hostReg d) imm) true true w0 w1) ∧
    (sg = false → imm ≠ 0 → w32 = false → ∀ pl,
      chooseUdiv64Magic (if ver.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) =
        some pl →
      out = reloadWindows (if q then emitX64ConstUdiv64Plan b (hostReg d) pl
        else emitX64ConstUmod64Plan b (hostReg d)
          (if ver.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) pl)
        (plan64Clob pl) false w0 w1) ∧
    (sg = false → imm ≠ 0 → w32 = true → ∀ pl, chooseUdiv32Magic imm.toUInt32 = some pl →
      out = reloadWindows (if q then emitX64ConstUdiv32Plan b (hostReg d) pl
        else emitX64ConstUmod32Plan b (hostReg d) imm.toUInt32 pl)
        (plan32Clob pl) false w0 w1) := by
  obtain ⟨n1, n2, n3, n4⟩ := imm_neg1 imm
  have t1 : (AluOp.div == AluOp.div) = true := rfl
  have t2 : (AluOp.sdiv == AluOp.sdiv) = true := rfl
  have t3 : (AluOp.mod == AluOp.div) = false := rfl
  have t4 : (AluOp.smod == AluOp.sdiv) = false := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    subst h
    cases w32
    · cases sg
      · refine alu64ImmToBuf_zero ver b (by cases q <;> simp [divOp]) d 0 zero ovf w0 w1 ?_
        cases ver.enablePqr <;> decide
      · exact alu64ImmToBuf_szero ver b (by cases q <;> simp [divOp]) d zero ovf w0 w1
    · exact alu32ImmToBuf_zero ver b (divOp_trap sg q) d zero ovf w0 w1
  · intro hs h
    subst hs
    subst h
    cases w32 <;> cases q <;>
      simp only [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu32ImmToBuf, emitX64Alu32Imm,
        divOp, fin10_not_ge10 d, ↓reduceIte, Bool.false_eq_true, hostRegOf_fin10, n1, n2, n3, n4,
        beq_self_eq_true, show ((-1 : Int32) == 0) = false from rfl, t2, t4, divM1Buf, reload_ff]
  · intro hs h0 h1
    subst hs
    cases w32 <;> cases q <;>
      simp only [emitX64Alu64ImmToBuf, emitX64Alu64Imm, emitX64Alu32ImmToBuf, emitX64Alu32Imm,
        divOp, fin10_not_ge10 d, ↓reduceIte, Bool.false_eq_true, hostRegOf_fin10, n1, n2, n3, n4,
        beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, t2, t4, divImmBuf]
  · intro hs h0 hw32 pl hpl
    subst hs
    subst hw32
    have hd0 : ((if ver.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) == 0) =
        false := by
      apply beq_eq_false_iff_ne.mpr
      intro h
      rw [h, show chooseUdiv64Magic 0 = none from rfl] at hpl
      cases hpl
    cases q <;> cases pl <;>
      simp only [emitX64Alu64ImmToBuf, emitX64Alu64Imm, divOp, fin10_not_ge10 d, ↓reduceIte,
        Bool.false_eq_true, hostRegOf_fin10, hd0, hpl, t1, t3, plan64Clob]
  · intro hs h0 hw32 pl hpl
    subst hs
    subst hw32
    cases q <;> cases pl <;>
      simp only [emitX64Alu32ImmToBuf, emitX64Alu32Imm, divOp, fin10_not_ge10 d, ↓reduceIte,
        Bool.false_eq_true, hostRegOf_fin10, n4, beq_eq_false_iff_ne.mpr h0, hpl, t1, t3,
        plan32Clob]

/-! ## Every dividing slot at the bytes `emitX64Op` emits -/

/-- The id of the divide-by-zero stub `emitX64Op` allocates for a dividing slot. -/
def stubZero (tk : EmitTasks) : UInt32 := (tk.targetOffs.size + tk.targets.skip).toUInt32

/-- Select the ALU operation for the proof of a scalar slot. -/
def divAlu : IrOpView → AluOp
  | .alu64Imm a .. | .alu64Reg a .. | .alu32Imm a .. | .alu32Reg a .. => a
  | _ => .add

/-- The dividing slots: `div`, `mod`, `sdiv`, `smod` in either width, by a register `r0..r10` or
    an immediate. -/
inductive DivSlot : IrOpView → Prop
  | reg64 (sg q : Bool) (d : Fin 10) (src : Sbpf.Reg) :
      DivSlot (.alu64Reg (divOp sg q) d.val.toUInt8 src)
  | reg32 (sg q : Bool) (d : Fin 10) (src : Sbpf.Reg) :
      DivSlot (.alu32Reg (divOp sg q) d.val.toUInt8 src)
  | imm64 (sg q : Bool) (d : Fin 10) (imm : Int32) :
      DivSlot (.alu64Imm (divOp sg q) d.val.toUInt8 imm)
  | imm32 (sg q : Bool) (d : Fin 10) (imm : Int32) :
      DivSlot (.alu32Imm (divOp sg q) d.val.toUInt8 imm)

/-- The source register an ALU slot reads, if it reads one besides its destination. -/
def aluSrc : IrOpView → Option Sbpf.Reg
  | .alu64Reg _ _ src | .alu32Reg _ _ src => some src
  | _ => none

theorem DivOutcome.weaken {a : X64Arch} {E E' : Effect}
    (hE : ∀ st s st' t, E st s st' t → E' st s st' t) {base : Addr} {cb : CodeBuf}
    {offs : Array UInt32} {ptid zero ovf : UInt32} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {n : Int} {off' : Nat}
    (h : DivOutcome a E base cb offs ptid zero ovf ir sys st ms n off') :
    DivOutcome a E' base cb offs ptid zero ovf ir sys st ms n off' :=
  h.imp (fun h => h.weaken hE) id

theorem emitX64Op_alu32Reg_trap {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks}
    {b : CodeBuf} {pc : Nat} {aop : AluOp} {dst src : Sbpf.Reg} {paid : Int} {cuB : Nat}
    {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)} (ht : ¬ NoTrap aop) :
    (emitX64Op ir plan ⟨tk, b⟩ pc (.alu32Reg aop dst src) paid cuB w0 w1 slow redirect).cb =
      emitX64Alu32RegToBuf ir.version b aop dst src (stubZero tk) (divOverflowId tk aop) w0 w1 := by
  cases aop <;> first | exact absurd trivial ht | rfl

/-- **Unsigned division by an immediate other than zero**: a multiply plan, which cannot trap. -/
theorem udivImm_slot (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid zero ovf : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {imm : Int32}
    (w32 q w0 w1 : Bool)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = if w32 then .alu32Imm (divOp false q) d.val.toUInt8 imm
      else .alu64Imm (divOp false q) d.val.toUInt8 imm) (h0 : imm ≠ 0)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    {out : CodeBuf}
    (hout : out = if w32 then
        emitX64Alu32ImmToBuf ir.version b (divOp false q) d.val.toUInt8 imm zero ovf w0 w1
      else emitX64Alu64ImmToBuf ir.version b (divOp false q) d.val.toUInt8 imm zero ovf w0 w1)
    (ext : X64Ext out cb)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (WinsKept a.profile.feat true true w0 w1) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n (st.vm.pc + 1)
      (x64RemapOff cb offs out.bytes.size) := by
  obtain ⟨-, -, -, f3, f4⟩ := aluImmToBuf_div ir.version b w32 false q d imm zero ovf w0 w1
  rw [← hout] at f3 f4
  obtain ⟨n1, n2, n3, n4⟩ := imm_neg1 imm
  have weak : ∀ c0 c1 : Bool, ∀ st s st' t, QuietWins a.profile.feat c0 c1 w0 w1 st s st' t →
      WinsKept a.profile.feat true true w0 w1 st s st' t :=
    fun _ _ _ _ _ _ h => h.kept.mono (fun _ => rfl) (fun _ => rfl)
  have hz64 : (sext32To64 imm == 0) = false := by rw [n3]; exact beq_eq_false_iff_ne.mpr h0
  have hz32 : (imm.toUInt32 == 0) = false := by rw [n4]; exact beq_eq_false_iff_ne.mpr h0
  cases w32
  · have hd0 : (if ir.version.enablePqr then zext32 (sext32To64 imm) else sext32To64 imm) ≠
        0 := by
      split
      · intro h
        have h1 := congrArg UInt64.toUInt32 h
        have h2 : (zext32 (sext32To64 imm)).toUInt32 = imm.toUInt32 := by
          rw [← sext32_toUInt32]
          apply UInt32.eq_of_toBitVec_eq
          rw [UInt64.toBitVec_toUInt32, zext32_toBitVec, bv32_rt, UInt64.toBitVec_toUInt32]
        rw [h2] at h1
        exact beq_eq_false_iff_ne.mp hz32 h1
      · exact beq_eq_false_iff_ne.mp hz64
    obtain ⟨pl, hpl⟩ := chooseUdiv64Magic_isSome _ hd0
    have hf := f3 rfl h0 rfl pl hpl
    rw [hf] at ext ⊢
    refine SlotStep.weaken (weak _ _) (constDiv_slot a base (plan64Clob pl) w0 w1 _
      (Or.inl ⟨q, _, pl, chooseUdiv64Magic_valid _ pl hpl, rfl, rfl, rfl, rfl⟩)
      (guest_alu64Imm hcu hpc hcold hop ?_) hrel hw wf ext hat)
    have hb := beq_eq_false_iff_ne.mpr hd0
    cases q
    · show (if (if (true && ir.version.enablePqr) = true then zext32 (sext32To64 imm)
        else sext32To64 imm) == 0 then none else some (_ % (if (true && ir.version.enablePqr) =
          true then zext32 (sext32To64 imm) else sext32To64 imm))) = _
      simp only [Bool.true_and, hb, Bool.false_eq_true, ↓reduceIte]
    · show (if (if (true && ir.version.enablePqr) = true then zext32 (sext32To64 imm)
        else sext32To64 imm) == 0 then none else some (_ / (if (true && ir.version.enablePqr) =
          true then zext32 (sext32To64 imm) else sext32To64 imm))) = _
      simp only [Bool.true_and, hb, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨pl, hpl⟩ := chooseUdiv32Magic_isSome _ (beq_eq_false_iff_ne.mp hz32)
    have hf := f4 rfl h0 rfl pl hpl
    rw [hf] at ext ⊢
    refine SlotStep.weaken (weak _ _) (constDiv_slot a base (plan32Clob pl) w0 w1 _
      (Or.inr ⟨q, _, pl, chooseUdiv32Magic_valid _ pl hpl, rfl, rfl, rfl, rfl⟩)
      (guest_alu32Imm hcu hpc hcold hop ?_) hrel hw wf ext hat)
    cases q
    · show evalAlu32 ir.version .mod true _ _ = _
      rw [eval32_mod, sext32_toUInt32, hz32]
      rfl
    · show evalAlu32 ir.version .div true _ _ = _
      rw [eval32_div, sext32_toUInt32, hz32]
      rfl

/-- **Signed and 32-bit division by an immediate, and 64-bit unsigned**: every value of the
    immediate, at the emitter's own buffer. -/
theorem divImm_outcome (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid zero ovf : UInt32} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {d : Fin 10} {imm : Int32}
    (w32 sg q w0 w1 : Bool)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = if w32 then .alu32Imm (divOp sg q) d.val.toUInt8 imm
      else .alu64Imm (divOp sg q) d.val.toUInt8 imm)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    {out : CodeBuf}
    (hout : out = if w32 then
        emitX64Alu32ImmToBuf ir.version b (divOp sg q) d.val.toUInt8 imm zero ovf w0 w1
      else emitX64Alu64ImmToBuf ir.version b (divOp sg q) d.val.toUInt8 imm zero ovf w0 w1)
    (ext : X64Ext out cb) (stubs : StubsOk cb offs ptid zero ovf)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    DivOutcome a (WinsKept a.profile.feat true true w0 w1) base cb offs ptid zero ovf ir sys
      st ms n (x64RemapOff cb offs out.bytes.size) := by
  obtain ⟨f0, f1, f2, f3, f4⟩ := aluImmToBuf_div ir.version b w32 sg q d imm zero ovf w0 w1
  rw [← hout] at f0 f1 f2 f3 f4
  obtain ⟨n1, n2, n3, n4⟩ := imm_neg1 imm
  have weak : ∀ c0 c1 : Bool, ∀ st s st' t, QuietWins a.profile.feat c0 c1 w0 w1 st s st' t →
      WinsKept a.profile.feat true true w0 w1 st s st' t :=
    fun _ _ _ _ _ _ h => h.kept.mono (fun _ => rfl) (fun _ => rfl)
  by_cases h0 : imm = 0
  · -- one jump to the divide-by-zero stub
    rw [f0 h0] at ext
    subst h0
    refine Or.inr (Or.inl ?_)
    have hguest : stepPackedIr ir sys st = .halt .divByZeroOrOverflow
        { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO } := by
      cases w32
      · have h := guest_alu64Imm_trap (sys := sys) hcu hpc hcold hop (by
          rw [sext32_zero]
          cases sg
          · have hz : (if (true && ir.version.enablePqr) = true then zext32 0 else 0) = 0 := by
              cases ir.version.enablePqr <;> decide
            cases q
            · show (if (if (true && ir.version.enablePqr) = true then zext32 0 else 0) == 0
                then none else _) = none
              rw [hz]; rfl
            · show (if (if (true && ir.version.enablePqr) = true then zext32 0 else 0) == 0
                then none else _) = none
              rw [hz]; rfl
          · exact eval64_sdivZero ir.version (by cases q <;> simp [divOp]) _)
        rw [sext32_zero, divFaultKind64_zero] at h
        exact h
      · have h := guest_alu32Imm_trap (sys := sys) hcu hpc hcold hop
          (by rw [sext32_zero]; exact eval32_divZero ir.version (divOp_trap sg q) _)
        rw [sext32_zero, divFaultKind32_zero] at h
        exact h
    exact trap_jmpStub a base hguest hrel hw wf ext stubs.zlt stubs.zbound stubs.size stubs.zin hat
  · have hz64 : (sext32To64 imm == 0) = false := by rw [n3]; exact beq_eq_false_iff_ne.mpr h0
    have hz32 : (imm.toUInt32 == 0) = false := by rw [n4]; exact beq_eq_false_iff_ne.mpr h0
    cases sg
    · exact .inl (udivImm_slot a base w32 q w0 w1 hcu hpc hcold hop h0 hrel hw wf hout ext hat)
    · have hg := DivGuest.imm (sys := sys) (sg := true) (by simp) hcu hpc hcold hop
      by_cases h1 : imm = -1
      · -- the overflow guard
        have hf := f1 rfl h1
        rw [hf] at ext ⊢
        subst h1
        exact (divM1_outcome a base w32 q w0 w1 hg hrel hw wf ext stubs hat).weaken (weak _ _)
      · -- one `IDIV`
        left
        have hf := f2 rfl h0 h1
        rw [hf] at ext ⊢
        have hdv : (sext32To64 imm).toUInt32 = (immDivisor true imm).toUInt32 := by
          rw [sext32_toUInt32]
          apply UInt32.eq_of_toBitVec_eq
          exact (low32_toUInt64 _).symm
        refine SlotStep.weaken (weak _ _) (divImm_slot a base w32 q w0 w1 ?_ ?_ ?_ hrel hw wf
          ext hat)
        · cases w32
          · exact hg
          · exact hg.congr hdv
        · cases w32
          · exact hz64
          · rw [← (div_low hdv true q 0).2.1]
            show ((sext32To64 imm).toUInt32 == 0) = false
            rw [sext32_toUInt32]
            exact hz32
        · cases w32
          · show (sext32To64 imm == 0xFFFFFFFFFFFFFFFF) = false
            rw [n1]
            exact beq_eq_false_iff_ne.mpr h1
          · rw [← (div_low hdv true q 0).2.2]
            show ((sext32To64 imm).toUInt32 == 0xFFFFFFFF) = false
            rw [sext32_toUInt32, n2]
            exact beq_eq_false_iff_ne.mpr h1

/-- **Every dividing slot at the bytes `emitX64Op` emits for it**, for any block debit,
    consumed-debit count, spill flags, slow-window mode and redirect. -/
theorem div_emitX64Op (a : X64Arch) (base : Addr) {b cb : CodeBuf} {offs : Array UInt32}
    {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool}
    {redirect : Option (UInt32 × Bool)} {n : Int} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {op : IrOpView} (hd : DivSlot op)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op)
    (hsrc : ∀ src, aluSrc op = some src → SrcOk a.profile.feat ms.1 st.vm src)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow redirect).cb cb)
    (stubs : StubsOk cb offs ptid (stubZero tk) (divOverflowId tk (divAlu op)))
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    DivOutcome a (WinsKept a.profile.feat (opClobbersWinRegs op).1 (opClobbersWinRegs op).2 w0 w1)
      base cb offs ptid (stubZero tk) (divOverflowId tk (divAlu op)) ir sys st ms n
      (x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc op paid cuB w0 w1 slow redirect).cb.bytes.size) := by
  have weak : ∀ c1 : Bool, ∀ st s st' t, QuietWins a.profile.feat true c1 w0 w1 st s st' t →
      WinsKept a.profile.feat true true w0 w1 st s st' t :=
    fun _ _ _ _ _ h => h.kept.mono id (fun _ => rfl)
  cases hd with
  | reg64 sg q d src =>
    have hc : opClobbersWinRegs (.alu64Reg (divOp sg q) d.val.toUInt8 src) = (true, true) := by
      cases sg <;> cases q <;> rfl
    rw [hc, emitX64Op_alu64Reg_trap (divOp_trap sg q)] at *
    rw [alu64RegToBuf_div] at ext ⊢
    exact (divReg_outcome a base false sg q w0 w1 (DivGuest.reg (w32 := false) hcu hpc hcold hop)
      (hsrc src rfl) hrel hw wf ext stubs hat).weaken (weak _)
  | reg32 sg q d src =>
    have hc : opClobbersWinRegs (.alu32Reg (divOp sg q) d.val.toUInt8 src) = (true, true) := by
      cases sg <;> cases q <;> rfl
    rw [hc, emitX64Op_alu32Reg_trap (divOp_trap sg q)] at *
    rw [alu32RegToBuf_div] at ext ⊢
    exact (divReg_outcome a base true sg q w0 w1 (DivGuest.reg (w32 := true) hcu hpc hcold hop)
      (hsrc src rfl) hrel hw wf ext stubs hat).weaken (weak _)
  | imm64 sg q d imm =>
    have hc : opClobbersWinRegs (.alu64Imm (divOp sg q) d.val.toUInt8 imm) = (true, true) := by
      cases sg <;> cases q <;> rfl
    rw [hc, emitX64Op_alu64Imm_trap (divOp_trap sg q)] at *
    exact divImm_outcome a base false sg q w0 w1 hcu hpc hcold hop hrel hw wf rfl ext stubs hat
  | imm32 sg q d imm =>
    have hc : opClobbersWinRegs (.alu32Imm (divOp sg q) d.val.toUInt8 imm) = (true, true) := by
      cases sg <;> cases q <;> rfl
    rw [hc, emitX64Op_alu32Imm_trap (divOp_trap sg q)] at *
    exact divImm_outcome a base true sg q w0 w1 hcu hpc hcold hop hrel hw wf rfl ext stubs hat

#trjitt_verify_axioms divBody_spec
#trjitt_verify_axioms divReg_outcome
#trjitt_verify_axioms divM1_outcome
#trjitt_verify_axioms divImm_slot
#trjitt_verify_axioms constDiv_slot
#trjitt_verify_axioms aluImmToBuf_div
#trjitt_verify_axioms udivImm_slot
#trjitt_verify_axioms divImm_outcome
#trjitt_verify_axioms div_emitX64Op

end Trjitt.Backend.X64OpSimDivMacro
