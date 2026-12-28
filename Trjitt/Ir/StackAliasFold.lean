-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.OpMeta
import Trjitt.Ir.PassBase
import Trjitt.Ir.OperandWf
import Trjitt.Ir.FrameOps
import Trjitt.Ir.TailsWf
import Trjitt.Ir.SlabCursor

/-!
# Single-Pass `O(N)` `r10`-Offset Stack-Alias Folding (`Trjitt.Ir.StackAliasFold`)

Folds intra-block and callee-saved (`r6..r9` across `.callImm`) stack-pointer aliases of the form
`r_k = r10 + d` (`-65536 ≤ d ≤ 65536`) directly into `r10`-based memory accesses:

```
r1 = r10
r1 += -96
r0 = *(u64 *)(r1 + 8)   ==>   r0 = *(u64 *)(r10 - 88)
```

so `FrameBounds` (`runFusedFrameWinAccWith` / `runQuickFrameWinAcc`) and `fastSpillForwardSpec`
recognize them as direct `[rbp + disp]` stack accesses instead of runtime memory probes.

Design highlights:
1. **Unboxed `O(N)` 10-Register Environment (`AliasEnv`):**
   - Tracks `r0..r9 → Option Int32` in a 10-bit `UInt16` active mask + 10 unboxed `Int32` offsets
     (`0` heap allocations for `AliasEnv`, `O(1)` `mask == 0` fast-exit).
   - Tracks `alu64Reg .mov dst 10` (`some 0`), `alu64Reg .mov dst src` (`env[src]`),
     `alu64Imm .add dst imm` (`some (d + imm.toInt)` when in `[-65536, 65536]`), and
     `alu64Imm .sub dst imm` (`some (d - imm.toInt)` when `!ver.swapSubImm` and in `[-65536, 65536]`).
   - Clears the entire environment on any write to `r10` (`.frameBump` or `dst = 10`).
   - Preserves callee-saved `r6..r9` across `.callImm` (`mask &&& 0x03C0`) on `callReg`-free
     programs whenever `callPc + 1` has no other incoming control-flow edges.
2. **Exact `UInt64` Modular Arithmetic Proof (`stackAlias_addr_eq`):**
   - Proves `(r10 + sextInt64 d) + sextInt64 off.toInt = r10 + sextInt64 (Int16.ofInt (d + off.toInt)).toInt`
     whenever `-32768 ≤ d + off.toInt ≤ 32767`, yielding bit-exact 1-to-1 `stepPackedIr` lockstep
     equivalence (`OutcomeObsEq` across all `sys`, `fuel`, `vm`, and all sBPF versions `v0..v3`).
3. **Full Pipeline Contract (`StackAliasSlotRel`, `ProgHeaderEq`, `OperandWf`, `FrameOpOk`, `Fresh`):**
   - Verified `VerifiedPackedPass packedSemantics.runFuel` (`stackAliasFoldPass`) ready for both
     `OptPreset.full` and `OptPreset.quick` before frame lowering.
-/

set_option autoImplicit false

namespace Trjitt.Ir.StackAliasFold

open Trjitt.Sbpf
open Trjitt.Ir

/-! ## 1. Pure-Kernel `UInt64` / `BitVec 64` Modular Address Algebra -/

theorem sextInt64_zero : sextInt64 0 = 0 := rfl

theorem sext32To64_eq_sextInt64 (x : Int32) : sext32To64 x = sextInt64 x.toInt := rfl

theorem sextInt64_add (a b : Int) : sextInt64 a + sextInt64 b = sextInt64 (a + b) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b)
  rw [← BitVec.ofInt_add]

theorem sextInt64_sub (a b : Int) : sextInt64 a - sextInt64 b = sextInt64 (a - b) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b)
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]

theorem uint64_add_sextInt64 (base : UInt64) (a b : Int) :
    (base + sextInt64 a) + sextInt64 b = base + sextInt64 (a + b) := by
  rw [UInt64.add_assoc, sextInt64_add]

theorem uint64_sub_sextInt64 (base : UInt64) (a b : Int) :
    (base + sextInt64 a) - sextInt64 b = base + sextInt64 (a - b) := by
  apply UInt64.eq_of_toBitVec_eq
  change (base.toBitVec + BitVec.ofInt 64 a) - BitVec.ofInt 64 b =
    base.toBitVec + BitVec.ofInt 64 (a - b)
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
      Int.sub_eq_add_neg]

theorem int16_toInt_ofInt {x : Int} (hlo : -32768 ≤ x) (hhi : x ≤ 32767) :
    (Int16.ofInt x).toInt = x := by
  change (BitVec.ofInt 16 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 16 : Nat) + 1 : Int) / 2 = 32768 := by decide
  rw [hdiv]
  by_cases hneg : 0 ≤ x
  · rw [Int.emod_eq_of_lt hneg (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 16 : Nat) = x + (2 ^ 16 : Nat) := by
      have h1 : (x + (2 ^ 16 : Nat)) % (2 ^ 16 : Nat) = x + (2 ^ 16 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hm, ite_eq_right (by omega)]; omega

theorem int32_toInt_ofInt {x : Int} (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 32 : Nat) + 1 : Int) / 2 = 2147483648 := by decide
  rw [hdiv]
  by_cases hneg : 0 ≤ x
  · rw [Int.emod_eq_of_lt hneg (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) := by
      have h1 : (x + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hm, ite_eq_right (by omega)]; omega

/-- **Core `UInt64` Ring Identity (`stackAlias_addr_eq`):**
    When `base = r10 + sextInt64 d` and `d + off.toInt` fits in signed `Int16`,
    `base + sextInt64 off.toInt` equals `r10 + sextInt64 (Int16.ofInt (d + off.toInt)).toInt`. -/
theorem stackAlias_addr_eq (r10 : UInt64) (d : Int) (off : Int16)
    (hlo : -32768 ≤ d + off.toInt) (hhi : d + off.toInt ≤ 32767) :
    (r10 + sextInt64 d) + sextInt64 off.toInt =
      r10 + sextInt64 (Int16.ofInt (d + off.toInt)).toInt := by
  rw [uint64_add_sextInt64, int16_toInt_ofInt hlo hhi]

/-! ## 2. Unboxed 10-Register Stack-Alias Environment (`AliasEnv`) -/

/-- Unboxed abstract map `r0..r9 → Option Int32` (offsets bounded in `[-65536, 65536]`)
    recording `vm.getReg r = vm.getReg 10 + sextInt64 d.toInt`. -/
structure AliasEnv where
  mask : UInt16 := 0
  r0   : Int32  := 0
  r1   : Int32  := 0
  r2   : Int32  := 0
  r3   : Int32  := 0
  r4   : Int32  := 0
  r5   : Int32  := 0
  r6   : Int32  := 0
  r7   : Int32  := 0
  r8   : Int32  := 0
  r9   : Int32  := 0
  deriving DecidableEq, Inhabited

namespace AliasEnv

def empty : AliasEnv := {}

@[inline] def regBit10 : UInt8 → UInt16
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | _ => 0

@[inline] private def rawOff (e : AliasEnv) : UInt8 → Int32
  | 0 => e.r0 | 1 => e.r1 | 2 => e.r2 | 3 => e.r3 | 4 => e.r4
  | 5 => e.r5 | 6 => e.r6 | 7 => e.r7 | 8 => e.r8 | 9 => e.r9
  | _ => 0

@[inline] private def writeRawOff (e : AliasEnv) (m : UInt16) (r : UInt8) (d : Int32) : AliasEnv :=
  match r with
  | 0 => { e with mask := m, r0 := d }
  | 1 => { e with mask := m, r1 := d }
  | 2 => { e with mask := m, r2 := d }
  | 3 => { e with mask := m, r3 := d }
  | 4 => { e with mask := m, r4 := d }
  | 5 => { e with mask := m, r5 := d }
  | 6 => { e with mask := m, r6 := d }
  | 7 => { e with mask := m, r7 := d }
  | 8 => { e with mask := m, r8 := d }
  | _ => { e with mask := m, r9 := d }

@[inline] def get? (e : AliasEnv) (r : Reg) : Option Int32 :=
  if r.toNat < 10 && (e.mask &&& regBit10 r) != 0 then
    some (rawOff e r)
  else none

@[inline] def kill (e : AliasEnv) (d : Reg) : AliasEnv :=
  if d.toNat < 10 then
    if e.mask == 0 then e else { e with mask := e.mask &&& ~~~(regBit10 d) }
  else if d == 10 then empty
  else e

@[inline] def set (e : AliasEnv) (d : Reg) (off : Int32) : AliasEnv :=
  if d.toNat < 10 then writeRawOff e (e.mask ||| regBit10 d) d off
  else if d == 10 then empty
  else e

/-- Clobber caller-saved `r0..r5`, preserving callee-saved `r6..r9` (`bits 6..9 = 0x03C0`). -/
@[inline] def killCallerSaved (e : AliasEnv) : AliasEnv :=
  if e.mask == 0 then e else { e with mask := e.mask &&& 0x03C0 }

/-- Semantic validity of `e : AliasEnv` against concrete `vm : VmState`. -/
def Holds (e : AliasEnv) (vm : VmState) : Prop :=
  ∀ (r : Reg) (d : Int32), e.get? r = some d →
    vm.getReg r = vm.getReg 10 + sextInt64 d.toInt

/-- Callee-saved validity of `e : AliasEnv` against a pushed `CallFrame`:
    only `r6..r9` may be active, and each active `r_k` matches `fr.savedR_k = fr.savedR10 + sextInt64 d`. -/
def HoldsSaved (e : AliasEnv) (fr : CallFrame) : Prop :=
  (∀ r : Reg, r.toNat < 6 → e.get? r = none) ∧
  (∀ d, e.get? 6 = some d → fr.savedR6 = fr.savedR10 + sextInt64 d.toInt) ∧
  (∀ d, e.get? 7 = some d → fr.savedR7 = fr.savedR10 + sextInt64 d.toInt) ∧
  (∀ d, e.get? 8 = some d → fr.savedR8 = fr.savedR10 + sextInt64 d.toInt) ∧
  (∀ d, e.get? 9 = some d → fr.savedR9 = fr.savedR10 + sextInt64 d.toInt)

theorem u16_and_zero_left (x : UInt16) : ((0 : UInt16) &&& x) = 0 := by
  apply UInt16.eq_of_toBitVec_eq; simp

private theorem u16_and_zero_right (x : UInt16) : (x &&& (0 : UInt16)) = 0 := by
  apply UInt16.eq_of_toBitVec_eq; simp

private theorem u16_or_zero_right (x : UInt16) : (x ||| (0 : UInt16)) = x := by
  apply UInt16.eq_of_toBitVec_eq; simp

private theorem u16_and_assoc (a b c : UInt16) : (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt16.eq_of_toBitVec_eq; simp [BitVec.and_assoc]

private theorem u16_or_and_right (a b c : UInt16) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

private theorem u16_and_or_self (a b : UInt16) : (a &&& b) ||| b = b := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp [BitVec.getLsbD_or, BitVec.getLsbD_and]

private theorem regBit10_facts : ∀ (i j : Fin 10),
    (i = j → regBit10 i.val.toUInt8 &&& regBit10 j.val.toUInt8 = regBit10 i.val.toUInt8 ∧
             (regBit10 i.val.toUInt8 != 0) = true ∧
             ~~~(regBit10 i.val.toUInt8) &&& regBit10 j.val.toUInt8 = 0) ∧
    (i ≠ j → regBit10 i.val.toUInt8 &&& regBit10 j.val.toUInt8 = 0 ∧
             ~~~(regBit10 i.val.toUInt8) &&& regBit10 j.val.toUInt8 = regBit10 j.val.toUInt8) := by
  decide

private theorem regBit10_calleeSaved_facts : ∀ (i : Fin 10),
    (i.val < 6 → (0x03C0 : UInt16) &&& regBit10 i.val.toUInt8 = 0) ∧
    (6 ≤ i.val → (0x03C0 : UInt16) &&& regBit10 i.val.toUInt8 = regBit10 i.val.toUInt8) := by
  decide

private theorem u8_toNat_toUInt8 (r : Reg) : r.toNat.toUInt8 = r := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change r.toNat % 256 = r.toNat; exact Nat.mod_eq_of_lt r.toBitVec.isLt

private theorem fin10_ne_u8 {a b : Reg} (ha : a.toNat < 10) (hb : b.toNat < 10) (hne : a ≠ b) :
    (⟨a.toNat, ha⟩ : Fin 10) ≠ ⟨b.toNat, hb⟩ := fun h => by
  have heq : a.toNat = b.toNat := congrArg (fun x : Fin 10 => x.val) h
  exact hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))

private theorem writeRawOff_mask (e : AliasEnv) (m : UInt16) (r : Reg) (off : Int32) :
    (writeRawOff e m r off).mask = m := by
  unfold writeRawOff; (repeat' split) <;> rfl

private theorem rawOff_writeRawOff_fin (d r : Fin 10) (e : AliasEnv) (m : UInt16) (off : Int32) :
    (d = r → rawOff (writeRawOff e m d.val.toUInt8 off) r.val.toUInt8 = off) ∧
    (d ≠ r → rawOff (writeRawOff e m d.val.toUInt8 off) r.val.toUInt8 = rawOff e r.val.toUInt8) := by
  rcases d with ⟨dv, hdv⟩; rcases r with ⟨rv, hrv⟩
  have hdv' : dv = 0 ∨ dv = 1 ∨ dv = 2 ∨ dv = 3 ∨ dv = 4 ∨ dv = 5 ∨ dv = 6 ∨ dv = 7 ∨ dv = 8 ∨ dv = 9 := by omega
  have hrv' : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 ∨ rv = 7 ∨ rv = 8 ∨ rv = 9 := by omega
  rcases hdv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [writeRawOff, rawOff]

theorem get?_empty (r : Reg) : empty.get? r = none := by
  unfold get? empty; rw [u16_and_zero_left]; simp

theorem holds_empty (vm : VmState) : empty.Holds vm := by
  intro r d h; rw [get?_empty] at h; cases h

theorem holdsSaved_empty (fr : CallFrame) : empty.HoldsSaved fr :=
  ⟨fun r _ => get?_empty r,
   fun _ h => by (rw [get?_empty] at h; cases h),
   fun _ h => by (rw [get?_empty] at h; cases h),
   fun _ h => by (rw [get?_empty] at h; cases h),
   fun _ h => by (rw [get?_empty] at h; cases h)⟩

theorem get?_lt10 {e : AliasEnv} {r : Reg} {d : Int32} (h : e.get? r = some d) : r.toNat < 10 := by
  unfold get? at h
  by_cases hr : r.toNat < 10
  · exact hr
  · simp [hr] at h

theorem holds_of_regs_eq {e : AliasEnv} {vm1 vm2 : VmState}
    (hregs : vm2.regs = vm1.regs) (he : e.Holds vm1) : e.Holds vm2 := by
  intro r d hr
  unfold VmState.getReg; rw [hregs]; exact he r d hr

theorem holds_kill {e : AliasEnv} {vm : VmState} (d : Reg) (val : UInt64)
    (he : e.Holds vm) : (e.kill d).Holds (vm.setReg d val) := by
  unfold kill
  by_cases hd : d.toNat < 10
  · rw [ite_eq_left hd]
    have hd10 : d ≠ 10 := fun h => by subst h; exact absurd hd (by decide)
    by_cases hz : (e.mask == 0) = true
    · rw [ite_eq_left hz]
      intro r off hr
      unfold get? at hr; rw [beq_iff_eq.mp hz, u16_and_zero_left] at hr; simp at hr
    · rw [ite_eq_right hz]
      intro r off hr
      unfold get? at hr
      by_cases hrl : r.toNat < 10
      · have hdf : (⟨d.toNat, hd⟩ : Fin 10).val.toUInt8 = d := u8_toNat_toUInt8 d
        have hrf : (⟨r.toNat, hrl⟩ : Fin 10).val.toUInt8 = r := u8_toNat_toUInt8 r
        have hfacts := regBit10_facts ⟨d.toNat, hd⟩ ⟨r.toNat, hrl⟩
        by_cases heq : d = r
        · subst heq
          have h0 : ~~~regBit10 d &&& regBit10 d = 0 := by
            have h := (hfacts.1 rfl).2.2; simp only [hdf] at h; exact h
          rw [u16_and_assoc, h0, u16_and_zero_right] at hr; simp at hr
        · have hkeep : ~~~regBit10 d &&& regBit10 r = regBit10 r := by
            have h := (hfacts.2 (fin10_ne_u8 hd hrl heq)).2; simpa [hdf, hrf] using h
          rw [u16_and_assoc, hkeep] at hr
          have hget : e.get? r = some off := by
            unfold get?; simpa [hrl, rawOff] using hr
          rw [vmState_getReg_setReg_ne vm d r val (Ne.symm heq),
              vmState_getReg_setReg_ne vm d 10 val (Ne.symm hd10)]
          exact he r off hget
      · simp [hrl] at hr
  · rw [ite_eq_right hd]
    by_cases h10 : (d == 10) = true
    · rw [ite_eq_left h10]; exact holds_empty _
    · rw [ite_eq_right h10]
      have hd10 : d ≠ 10 := fun h => h10 (beq_iff_eq.mpr h)
      intro r off hr
      have hrl := get?_lt10 hr
      have hne : r ≠ d := fun h => by subst h; exact hd hrl
      rw [vmState_getReg_setReg_ne vm d r val hne,
          vmState_getReg_setReg_ne vm d 10 val (Ne.symm hd10)]
      exact he r off hr

theorem holds_set {e : AliasEnv} {vm : VmState} (d : Reg) (off : Int32) (val : UInt64)
    (hwf : RegsWf vm) (hval : val = vm.getReg 10 + sextInt64 off.toInt)
    (he : e.Holds vm) : (e.set d off).Holds (vm.setReg d val) := by
  unfold set
  by_cases hd : d.toNat < 10
  · rw [ite_eq_left hd]
    have hd10 : d ≠ 10 := fun h => by subst h; exact absurd hd (by decide)
    intro r o hget
    unfold get? at hget
    by_cases hrl : r.toNat < 10
    · have hdf : (⟨d.toNat, hd⟩ : Fin 10).val.toUInt8 = d := u8_toNat_toUInt8 d
      have hrf : (⟨r.toNat, hrl⟩ : Fin 10).val.toUInt8 = r := u8_toNat_toUInt8 r
      have hfacts := regBit10_facts ⟨d.toNat, hd⟩ ⟨r.toNat, hrl⟩
      rw [vmState_getReg_setReg_ne vm d 10 val (Ne.symm hd10)]
      by_cases heq : d = r
      · subst heq
        have hself : regBit10 d &&& regBit10 d = regBit10 d := by
          have h := (hfacts.1 rfl).1; simp only [hdf] at h; exact h
        have hnz : (regBit10 d != 0) = true := by
          have h := (hfacts.1 rfl).2.1; simp only [hdf] at h; exact h
        have hraw : rawOff (writeRawOff e (e.mask ||| regBit10 d) d off) d = off := by
          have h := (rawOff_writeRawOff_fin ⟨d.toNat, hd⟩ ⟨d.toNat, hd⟩ e (e.mask ||| regBit10 d) off).1 rfl
          simp only [hdf] at h; exact h
        rw [writeRawOff_mask, u16_or_and_right, hself, u16_and_or_self, hraw] at hget
        simp only [hd, decide_true, hnz, Bool.true_and, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        rw [vmState_getReg_setReg_self vm d val (Nat.lt_of_lt_of_le hd (Nat.le_trans (by decide) hwf))]
        exact hval
      · have hdisj : regBit10 d &&& regBit10 r = 0 := by
          simpa [hdf, hrf] using (hfacts.2 (fin10_ne_u8 hd hrl heq)).1
        have hraw : rawOff (writeRawOff e (e.mask ||| regBit10 d) d off) r = rawOff e r := by
          simpa [hdf, hrf] using (rawOff_writeRawOff_fin ⟨d.toNat, hd⟩ ⟨r.toNat, hrl⟩ e _ off).2
            (fin10_ne_u8 hd hrl heq)
        rw [writeRawOff_mask, u16_or_and_right, hdisj, u16_or_zero_right, hraw] at hget
        rw [vmState_getReg_setReg_ne vm d r val (Ne.symm heq)]
        exact he r o hget
    · simp [hrl] at hget
  · rw [ite_eq_right hd]
    by_cases h10 : (d == 10) = true
    · rw [ite_eq_left h10]; exact holds_empty _
    · rw [ite_eq_right h10]
      have hd10 : d ≠ 10 := fun h => h10 (beq_iff_eq.mpr h)
      intro r o hr
      have hrl := get?_lt10 hr
      have hne : r ≠ d := fun h => by subst h; exact hd hrl
      rw [vmState_getReg_setReg_ne vm d r val hne,
          vmState_getReg_setReg_ne vm d 10 val (Ne.symm hd10)]
      exact he r o hr

theorem get?_killCallerSaved_lt6 (e : AliasEnv) (r : Reg) (hr : r.toNat < 6) :
    e.killCallerSaved.get? r = none := by
  unfold killCallerSaved get?
  by_cases hz : (e.mask == 0) = true
  · rw [ite_eq_left hz, beq_iff_eq.mp hz, u16_and_zero_left]; simp
  · rw [ite_eq_right hz]
    have hlt10 : r.toNat < 10 := by omega
    have hrf : (⟨r.toNat, hlt10⟩ : Fin 10).val.toUInt8 = r := u8_toNat_toUInt8 r
    have h0 : (0x03C0 : UInt16) &&& regBit10 r = 0 := by
      have h := (regBit10_calleeSaved_facts ⟨r.toNat, hlt10⟩).1 hr
      simpa [hrf] using h
    dsimp only; rw [u16_and_assoc, h0, u16_and_zero_right]; simp

theorem get?_killCallerSaved_ge6 (e : AliasEnv) (r : Reg) (hlo : 6 ≤ r.toNat) (hhi : r.toNat < 10) :
    e.killCallerSaved.get? r = e.get? r := by
  unfold killCallerSaved get?
  by_cases hz : (e.mask == 0) = true
  · rw [ite_eq_left hz]
  · rw [ite_eq_right hz]
    have hrf : (⟨r.toNat, hhi⟩ : Fin 10).val.toUInt8 = r := u8_toNat_toUInt8 r
    have hkeep : (0x03C0 : UInt16) &&& regBit10 r = regBit10 r := by
      have h := (regBit10_calleeSaved_facts ⟨r.toNat, hhi⟩).2 hlo
      simpa [hrf] using h
    dsimp only; rw [u16_and_assoc, hkeep]
    have hraw : rawOff { e with mask := e.mask &&& 0x03C0 } r = rawOff e r := by
      have hv : r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 := by omega
      rcases hv with h | h | h | h
      · have : r = 6 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); rw [this]; rfl
      · have : r = 7 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); rw [this]; rfl
      · have : r = 8 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); rw [this]; rfl
      · have : r = 9 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); rw [this]; rfl
    rw [hraw]

theorem holdsSaved_killCallerSaved {e : AliasEnv} {vm : VmState} (he : e.Holds vm) (retPc : Nat) :
    e.killCallerSaved.HoldsSaved
      ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, retPc⟩ := by
  refine ⟨fun r hr => get?_killCallerSaved_lt6 e r hr, ?_, ?_, ?_, ?_⟩
  · intro d hd; rw [get?_killCallerSaved_ge6 e 6 (by decide) (by decide)] at hd; exact he 6 d hd
  · intro d hd; rw [get?_killCallerSaved_ge6 e 7 (by decide) (by decide)] at hd; exact he 7 d hd
  · intro d hd; rw [get?_killCallerSaved_ge6 e 8 (by decide) (by decide)] at hd; exact he 8 d hd
  · intro d hd; rw [get?_killCallerSaved_ge6 e 9 (by decide) (by decide)] at hd; exact he 9 d hd

theorem holds_of_holdsSaved {e : AliasEnv} {vm : VmState} {fr : CallFrame}
    (hwf : RegsWf vm) (hs : e.HoldsSaved fr) (pc : Nat) (frs : Array CallFrame) :
    e.Holds { ((((vm.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9 fr.savedR9).setReg 10 fr.savedR10
              with frames := frs, pc := pc } := by
  generalize hvm6 : vm.setReg 6 fr.savedR6 = vm6
  generalize hvm7 : vm6.setReg 7 fr.savedR7 = vm7
  generalize hvm8 : vm7.setReg 8 fr.savedR8 = vm8
  generalize hvm9 : vm8.setReg 9 fr.savedR9 = vm9
  generalize hvm10 : vm9.setReg 10 fr.savedR10 = vm10
  have hw6 : RegsWf vm6 := hvm6 ▸ setReg_preserves_regsWf vm 6 fr.savedR6 hwf
  have hw7 : RegsWf vm7 := hvm7 ▸ setReg_preserves_regsWf vm6 7 fr.savedR7 hw6
  have hw8 : RegsWf vm8 := hvm8 ▸ setReg_preserves_regsWf vm7 8 fr.savedR8 hw7
  have hw9 : RegsWf vm9 := hvm9 ▸ setReg_preserves_regsWf vm8 9 fr.savedR9 hw8
  intro r d hr
  have hlt10 := get?_lt10 hr
  have hge6 : ¬ r.toNat < 6 := fun h => by rw [hs.1 r h] at hr; cases hr
  have hcases : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
    have hv : r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 := by omega
    rcases hv with h | h | h | h
    · exact .inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
    · exact .inr (.inr (.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))
    · exact .inr (.inr (.inr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))
  have hr10 : ({ vm10 with frames := frs, pc := pc } : VmState).getReg 10 = fr.savedR10 := by
    change vm10.getReg 10 = fr.savedR10
    rw [← hvm10]
    exact vmState_getReg_setReg_self vm9 10 fr.savedR10 (Nat.lt_of_lt_of_le (by decide) hw9)
  rw [hr10]
  rcases hcases with rfl | rfl | rfl | rfl
  · change vm10.getReg 6 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 6 _ (by decide),
        ← hvm9, vmState_getReg_setReg_ne vm8 9 6 _ (by decide),
        ← hvm8, vmState_getReg_setReg_ne vm7 8 6 _ (by decide),
        ← hvm7, vmState_getReg_setReg_ne vm6 7 6 _ (by decide),
        ← hvm6, vmState_getReg_setReg_self vm 6 _ (Nat.lt_of_lt_of_le (by decide) hwf)]
    exact hs.2.1 d hr
  · change vm10.getReg 7 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 7 _ (by decide),
        ← hvm9, vmState_getReg_setReg_ne vm8 9 7 _ (by decide),
        ← hvm8, vmState_getReg_setReg_ne vm7 8 7 _ (by decide),
        ← hvm7, vmState_getReg_setReg_self vm6 7 _ (Nat.lt_of_lt_of_le (by decide) hw6)]
    exact hs.2.2.1 d hr
  · change vm10.getReg 8 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 8 _ (by decide),
        ← hvm9, vmState_getReg_setReg_ne vm8 9 8 _ (by decide),
        ← hvm8, vmState_getReg_setReg_self vm7 8 _ (Nat.lt_of_lt_of_le (by decide) hw7)]
    exact hs.2.2.2.1 d hr
  · change vm10.getReg 9 = _
    rw [← hvm10, vmState_getReg_setReg_ne vm9 10 9 _ (by decide),
        ← hvm9, vmState_getReg_setReg_self vm8 9 _ (Nat.lt_of_lt_of_le (by decide) hw8)]
    exact hs.2.2.2.2 d hr

end AliasEnv

/-! ## 3. Single-Slot Rewriter, Transfer, & Linear Barrier Scanner -/

@[inline] private def foldBaseOff (env : AliasEnv) (base : Reg) (off : Int16) : Option Int16 :=
  if env.mask == 0 || base == 10 then none
  else
    match env.get? base with
    | some d =>
      let off' : Int := d.toInt + off.toInt
      if -32768 ≤ off' && off' ≤ 32767 then some (Int16.ofInt off') else none
    | none => none

private theorem foldBaseOff_spec {env : AliasEnv} {base : Reg} {off off' : Int16}
    (h : foldBaseOff env base off = some off') :
    ∃ d : Int32, env.get? base = some d ∧
      -32768 ≤ d.toInt + off.toInt ∧ d.toInt + off.toInt ≤ 32767 ∧
      off' = Int16.ofInt (d.toInt + off.toInt) := by
  unfold foldBaseOff at h
  split at h
  · cases h
  · cases hg : env.get? base with
    | none => rw [hg] at h; cases h
    | some d =>
      rw [hg] at h; dsimp only at h
      split at h
      · rename_i hrng
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
        injection h with h
        exact ⟨d, rfl, hrng.1, hrng.2, h.symm⟩
      · cases h

/-- One-slot step `(rew?, fallKind, outEnv)`:
    - `fallKind = 0`: no fallthrough (next slot gets `e1` from a preceding `lddw` or `empty`),
    - `fallKind = 1`: linear 1-slot fallthrough to `pc + 1`,
    - `fallKind = 2`: 2-slot `lddw` fallthrough to `pc + 2`. -/
@[inline] def stepAliasOp (ver : Version) (allowCallSave : Bool) (env : AliasEnv) (op : IrOpView) :
    Option IrOpView × UInt8 × AliasEnv :=
  match op with
  | .alu64Reg .mov dst src =>
    if dst == 10 then (none, 1, AliasEnv.empty)
    else if src == 10 then (none, 1, env.set dst 0)
    else if env.mask == 0 then (none, 1, env)
    else
      match env.get? src with
      | some d => (none, 1, env.set dst d)
      | none   => (none, 1, env.kill dst)
  | .alu64Imm .add dst imm =>
    if dst == 10 then (none, 1, AliasEnv.empty)
    else if env.mask == 0 then (none, 1, env)
    else
      match env.get? dst with
      | some d =>
        let s : Int := d.toInt + imm.toInt
        if -65536 ≤ s && s ≤ 65536 then (none, 1, env.set dst (Int32.ofInt s))
        else (none, 1, env.kill dst)
      | none => (none, 1, env.kill dst)
  | .alu64Imm .sub dst imm =>
    if dst == 10 then (none, 1, AliasEnv.empty)
    else if env.mask == 0 then (none, 1, env)
    else if !ver.swapSubImm then
      match env.get? dst with
      | some d =>
        let s : Int := d.toInt - imm.toInt
        if -65536 ≤ s && s ≤ 65536 then (none, 1, env.set dst (Int32.ofInt s))
        else (none, 1, env.kill dst)
      | none => (none, 1, env.kill dst)
    else (none, 1, env.kill dst)
  | .ldx w dst base off =>
    let rew? := (foldBaseOff env base off).map fun off' => .ldx w dst 10 off'
    (rew?, 1, env.kill dst)
  | .stx w base src off =>
    let rew? := (foldBaseOff env base off).map fun off' => .stx w 10 src off'
    (rew?, 1, env)
  | .stImm w base off imm =>
    let rew? := (foldBaseOff env base off).map fun off' => .stImm w 10 off' imm
    (rew?, 1, env)
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    (none, 1, env.kill dst)
  | .lddw dst _ =>
    (none, 2, env.kill dst)
  | .frameBump _ =>
    (none, 1, AliasEnv.empty)
  | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .checkedWindow _ _ _ _ _ | .nop _ =>
    (none, 1, env)
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
    (none, 1, env)
  | .callImm _ =>
    if allowCallSave then (none, 1, env.killCallerSaved)
    else (none, 0, AliasEnv.empty)
  | .callSyscall _ | .callReg _ | .ja _ | .exit | .empty
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ =>
    (none, 0, AliasEnv.empty)

@[inline] private def nextAliasPair (kind : UInt8) (outEnv e1 : AliasEnv) : AliasEnv × AliasEnv :=
  (if kind == 1 then outEnv else e1,
   if kind == 2 then outEnv else AliasEnv.empty)

/-- Single linear scan collecting non-fallthrough landing barriers, `hasCallReg`, and `hasMacroOp`.
    Notably, `.callImm` marks ONLY `tgt.toNat` (NOT `q + 1`), allowing `r6..r9` to survive
    direct calls when `hasCallReg = false` and no other edge targets `q + 1`. -/
private def scanBarriersLoop (p : PackedIrProg) :
    Nat → Nat → BitSet → Bool → Bool → BitSet × Bool × Bool
  | 0, _, bs, hcr, hmac => (bs, hcr, hmac)
  | rem + 1, q, bs, hcr, hmac =>
    match p.getSlot q with
    | .ja off =>
      scanBarriersLoop p rem (q + 1) (bs.set (jumpTargetPc q off)) hcr hmac
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
      scanBarriersLoop p rem (q + 1) (bs.set (jumpTargetPc q off)) hcr hmac
    | .callImm tgt =>
      scanBarriersLoop p rem (q + 1) (bs.set tgt.toNat) hcr hmac
    | .callSyscall _ =>
      scanBarriersLoop p rem (q + 1) (bs.set (q + 1)) hcr hmac
    | .callReg _ =>
      scanBarriersLoop p rem (q + 1) (bs.set (q + 1)) true hmac
    | .lddw _ _ =>
      let bs' := if p.getSlot (q + 1) == .empty then bs else bs.set (q + 2)
      scanBarriersLoop p rem (q + 1) bs' hcr hmac
    | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
      scanBarriersLoop p rem (q + 1) ((bs.set (jumpTargetPc (q + 1) brOff)).set (q + 2)) hcr hmac
    | .macroOp _ _ _ _ _ _ _ _ _ _ =>
      scanBarriersLoop p rem (q + 1) bs hcr true
    | _ =>
      scanBarriersLoop p rem (q + 1) bs hcr hmac

private def buildBarriers (p : PackedIrProg) : BitSet × Bool × Bool :=
  scanBarriersLoop p p.numSlots 0 (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false

@[inline] private def isEntryBarrier (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) (pc : Nat) : Bool :=
  barr.test pc || (hasCallReg && (p.isLeader pc || (decide (0 < pc) && rawTextIsCallOpcode p (pc - 1))))

private def foldStackAliasLoop (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) :
    Nat → Nat → AliasEnv → AliasEnv → PackedIrProg → PackedIrProg
  | 0, _, _, _, acc => acc
  | rem + 1, pc, e0, e1, acc =>
    let cur := if isEntryBarrier p barr hasCallReg pc then AliasEnv.empty else e0
    let (rew?, kind, outEnv) := stepAliasOp p.version (!hasCallReg) cur (p.getSlot pc)
    let acc' := match rew? with
      | some op' => acc.setSlot pc op'
      | none     => acc
    let (nextE0, nextE1) := nextAliasPair kind outEnv e1
    foldStackAliasLoop p barr hasCallReg rem (pc + 1) nextE0 nextE1 acc'

/-- **Fast `O(N)` Single-Pass `r10` Stack-Alias Folder (`runStackAliasFold`):** -/
def runStackAliasFold (p : PackedIrProg) : PackedIrProg :=
  if p.slots.size == 16 * p.numSlots then
    let (barr, hasCallReg, hasMacro) := buildBarriers p
    if hasMacro then p
    else foldStackAliasLoop p barr hasCallReg p.numSlots 0 AliasEnv.empty AliasEnv.empty p
  else p

/-! ### Unboxed walks

The loops above allocate an environment for every slot behind an alias, and a slot's operation. `aliasLoop` keeps the masks of both environments
in registers and their offsets in one table of 40 bytes. One table is enough for two: a step that writes an offset drops the second environment.
While no register is an alias, a slot matters only when it copies `r10`. A slot is read before it is written, so the slab that is being written
is the only one there is: a second reference would copy all slots at the first write. -/

@[inline] private def loAt (p : PackedIrProg) (pc : Nat) : UInt64 := if 16 * pc + 16 ≤ p.slots.size then FastByteSlab.baReadU64LE p.slots (16 * pc) else 0
@[inline] private def hiAt (p : PackedIrProg) (pc : Nat) : UInt64 := if 16 * pc + 16 ≤ p.slots.size then FastByteSlab.baReadU64LE p.slots (16 * pc + 8) else 0

private theorem slot_words (p : PackedIrProg) (pc : Nat) : p.getSlot pc = IrOpView.decodeSlot (loAt p pc) (hiAt p pc) := by
  unfold PackedIrProg.getSlot loAt hiAt
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  by_cases h : 16 * pc + 16 ≤ p.slots.size
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- The slot is `mov r, r10`. -/
@[inline] private def copiesFrame (lo : UInt64) : Bool := IrOpView.byte0 lo == 2 && IrOpView.byte1 lo == 11 && IrOpView.byte3 lo == 10

section Unboxed
open SlabCursor FastByteSlab AliasEnv

/-- `e` by its mask and a table of offsets. What the mask leaves out is not compared. -/
private structure Rep (m : UInt16) (t : ByteArray) (e : AliasEnv) : Prop where
  mask : e.mask = m
  off  : ∀ r : Reg, r.toNat < 10 → (m &&& regBit10 r) ≠ 0 → rawOff e r = Int32.ofUInt32 (baReadU32LE t (4 * r.toNat))

@[inline] private def bit10 (r : UInt8) : UInt16 := if r < 10 then (1 : UInt16) <<< r.toUInt16 else 0

private theorem bit10_eq (r : UInt8) : bit10 r = regBit10 r := by
  have h : ∀ i : Fin 256, bit10 i.val.toUInt8 = regBit10 i.val.toUInt8 := by decide +kernel
  have := h ⟨r.toNat, r.toNat_lt⟩
  simpa using this

@[inline] private def killM (m : UInt16) (d : UInt8) : UInt16 := if d == 10 then 0 else m &&& ~~~(bit10 d)
@[inline] private def liveM (m : UInt16) (r : UInt8) : Bool := (m &&& bit10 r) != 0
@[inline] private def offOf (t : ByteArray) (r : UInt8) : Int32 := Int32.ofUInt32 (baReadU32LE t (r.toUInt32 <<< 2).toNat)
@[inline] private def setOff (t : ByteArray) (r : UInt8) (v : Int32) : ByteArray := baWriteU32LE t (r.toUInt32 <<< 2).toNat v.toUInt32

private theorem off_pos (r : UInt8) : (r.toUInt32 <<< 2).toNat = 4 * r.toNat := by
  have := r.toNat_lt
  rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (2 : UInt32).toNat % 32 = 2 from rfl, Nat.shiftLeft_eq]; omega

private theorem rep_empty (t : ByteArray) : Rep 0 t AliasEnv.empty :=
  ⟨rfl, fun r _ h => absurd (u16_and_zero_left _) h⟩

private theorem get?_rep {m : UInt16} {t : ByteArray} {e : AliasEnv} (h : Rep m t e) (r : Reg) :
    e.get? r = if liveM m r then some (offOf t r) else none := by
  unfold AliasEnv.get? liveM offOf
  rw [bit10_eq, h.mask, off_pos]
  by_cases hr : r.toNat < 10
  · by_cases hm : (m &&& regBit10 r) = 0
    · simp [hr, hm]
    · simp [hr, hm, h.off r hr hm]
  · have : regBit10 r = 0 := by
      rw [← bit10_eq]; unfold bit10; rw [ite_eq_right (by rw [UInt8.lt_iff_toNat_lt]; exact hr)]
    simp [hr, this]

private theorem rep_and {m x : UInt16} {t : ByteArray} {e e' : AliasEnv} (h : Rep m t e) (hm : e'.mask = m &&& x) (ho : ∀ r, rawOff e' r = rawOff e r) :
    Rep (m &&& x) t e' :=
  ⟨hm, fun r hr hb => by
    rw [ho]
    refine h.off r hr fun h0 => hb ?_
    apply UInt16.eq_of_toBitVec_eq
    have h0 := congrArg UInt16.toBitVec h0
    simp only [UInt16.toBitVec_and] at h0 ⊢
    rw [BitVec.and_assoc, BitVec.and_comm x.toBitVec, ← BitVec.and_assoc, h0]; simp⟩

private theorem rep_kill {m : UInt16} {t : ByteArray} {e : AliasEnv} (h : Rep m t e) (d : Reg) : Rep (killM m d) t (e.kill d) := by
  unfold killM AliasEnv.kill
  by_cases hd : d.toNat < 10
  · have h10 : (d == 10) = false := beq_eq_false_iff_ne.mpr fun e => by subst e; exact absurd hd (by decide)
    rw [ite_eq_left hd, h10, bit10_eq, ite_eq_right Bool.false_ne_true]
    split
    · rename_i h0
      have h0 : m = 0 := by rw [← h.mask]; exact beq_iff_eq.mp h0
      subst h0
      exact rep_and h (by rw [h.mask]; exact (u16_and_zero_left _).symm) fun _ => rfl
    · exact rep_and h (by rw [← h.mask]) fun r => by unfold rawOff; split <;> rfl
  · rw [ite_eq_right hd]
    split
    · exact rep_empty t
    · have : bit10 d = 0 := by unfold bit10; rw [ite_eq_right (by rw [UInt8.lt_iff_toNat_lt]; exact hd)]
      rw [this]
      exact rep_and h (by rw [h.mask]; simp) fun _ => rfl

private theorem rep_saved {m : UInt16} {t : ByteArray} {e : AliasEnv} (h : Rep m t e) : Rep (m &&& 0x03C0) t e.killCallerSaved := by
  unfold AliasEnv.killCallerSaved
  split
  · rename_i h0
    have h0 : m = 0 := by rw [← h.mask]; exact beq_iff_eq.mp h0
    subst h0
    exact rep_and h (by rw [h.mask]; exact (u16_and_zero_left _).symm) fun _ => rfl
  · exact rep_and h (by rw [← h.mask]) fun r => by unfold rawOff; split <;> rfl

private theorem rep_set {m : UInt16} {t : ByteArray} {e : AliasEnv} (h : Rep m t e) (ht : t.size = 40) (d : Reg) (hd : d.toNat < 10) (v : Int32) :
    Rep (m ||| bit10 d) (setOff t d v) (e.set d v) := by
  unfold AliasEnv.set setOff
  rw [ite_eq_left hd, off_pos, bit10_eq, h.mask]
  refine ⟨writeRawOff_mask _ _ _ _, fun r hr hb => ?_⟩
  have hw := rawOff_writeRawOff_fin ⟨d.toNat, hd⟩ ⟨r.toNat, hr⟩ e (m ||| regBit10 d) v
  have hf := regBit10_facts ⟨d.toNat, hd⟩ ⟨r.toNat, hr⟩
  simp only [u8_toNat_toUInt8] at hw hf
  by_cases hrd : r = d
  · subst hrd
    rw [hw.1 rfl, baReadU32LE_write_self _ _ _ (by omega)]
  · have hne := fin10_ne_u8 hd hr (Ne.symm hrd)
    have hn : r.toNat ≠ d.toNat := fun h => hrd (UInt8.toNat_inj.mp h)
    rw [hw.2 hne, baReadU32LE_write_disjoint _ _ _ _ (by omega)]
    refine h.off r hr fun h0 => hb ?_
    rw [u16_or_and_right, h0, (hf.2 hne).1]; decide

private theorem setOff_size (t : ByteArray) (r : UInt8) (v : Int32) : (setOff t r v).size = t.size := baWriteU32LE_size _ _ _

/-- The sum in 64 bits is the sum. -/
private theorem sum64 (a b : Int32) : (a.toInt64 + b.toInt64).toInt = a.toInt + b.toInt ∧ (a.toInt64 - b.toInt64).toInt = a.toInt - b.toInt := by
  have h1 := a.toInt_lt; have h2 := a.le_toInt; have h3 := b.toInt_lt; have h4 := b.le_toInt
  rw [Int64.toInt_add, Int64.toInt_sub, Int32.toInt_toInt64, Int32.toInt_toInt64]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem toInt32_ofInt (x : Int64) : x.toInt32 = Int32.ofInt x.toInt := by
  apply Int32.toInt_inj.mp
  rw [Int64.toInt_toInt32, Int32.toInt_ofInt]

/-- Whether the access through a copy of `r10` at distance `d` reaches with a signed 16-bit offset from `r10` itself, and that offset. -/
@[inline] private def sumOff (d : Int32) (off : Int16) : Int64 := d.toInt64 + off.toInt32.toInt64
@[inline] private def fits16 (x : Int64) : Bool := -32768 ≤ x && x ≤ 32767

private theorem fold_rep {m : UInt16} {t : ByteArray} {e : AliasEnv} (h : Rep m t e) (base : Reg) (off : Int16) :
    foldBaseOff e base off =
      if (base != 10 && liveM m base && fits16 (sumOff (offOf t base) off)) = true then some (sumOff (offOf t base) off).toInt16 else none := by
  unfold foldBaseOff
  rw [get?_rep h, h.mask]
  have hs : (sumOff (offOf t base) off).toInt = (offOf t base).toInt + off.toInt := by
    unfold sumOff; rw [(sum64 _ _).1, Int16.toInt_toInt32]
  have h16 : (sumOff (offOf t base) off).toInt16 = Int16.ofInt ((offOf t base).toInt + off.toInt) := by
    rw [← hs]; apply Int16.toInt_inj.mp; rw [Int64.toInt_toInt16, Int16.toInt_ofInt]
  have hf : fits16 (sumOff (offOf t base) off) =
      (decide (-32768 ≤ (offOf t base).toInt + off.toInt) && decide ((offOf t base).toInt + off.toInt ≤ 32767)) := by
    unfold fits16
    simp only [Int64.le_iff_toInt_le, hs]; rfl
  rw [hf, h16]
  by_cases hb : base = 10
  · subst hb; simp
  · by_cases hl : liveM m base = true
    · have hm : m ≠ 0 := by rintro rfl; unfold liveM at hl; rw [u16_and_zero_left] at hl; cases hl
      simp [hb, hl, hm]
    · simp [hb, hl]

/-- `isEntryBarrier` where registers are aliases. The second half is only asked in programs with `callx`. -/
@[noinline] private def callxEntry (leaders : BitSet) (raw : ByteArray) (pc : Nat) : Bool :=
  leaders.test pc || (decide (0 < pc) &&
    (let off := 8 * (pc - 1)
     if off < raw.size then let opc := raw.get! off; opc == 0x85 || opc == 0x8d else false))

@[inline] private def entryU32 (leaders barr : BitSet) (raw : ByteArray) (hcr : Bool) (pc : UInt32) : Bool :=
  testU32 barr pc || (hcr && callxEntry leaders raw pc.toNat)

private theorem entryU32_eq (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (pc : UInt32) :
    entryU32 p.leaders barr p.rawText hcr pc = isEntryBarrier p barr hcr pc.toNat := by
  unfold entryU32 isEntryBarrier
  rw [testU32_eq]; rfl

/-- The access of tag `tag` goes to `r10` directly. Only the base and the offset of the first word change. -/
@[noinline] private def rebase (slots : ByteArray) (pos : Nat) (lo : UInt64) (off : Int16) : ByteArray :=
  match IrOpView.byte0 lo with
  | 7 =>
    let op := IrOpView.ldx (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) 10 off
    writeSlotRawSlots slots pos op.encodeSlot.1 op.encodeSlot.2
  | 8 =>
    let op := IrOpView.stx (memWidthOfU8 (IrOpView.byte1 lo)) 10 (IrOpView.byte3 lo) off
    writeSlotRawSlots slots pos op.encodeSlot.1 op.encodeSlot.2
  | 9 =>
    let op := IrOpView.stImm (memWidthOfU8 (IrOpView.byte1 lo)) 10 off (Int32.ofUInt32 (IrOpView.word0 (baReadU64LE slots (pos + 8))))
    writeSlotRawSlots slots pos op.encodeSlot.1 op.encodeSlot.2
  | _ => slots

private theorem rebase_size (slots : ByteArray) (pos : Nat) (lo : UInt64) (off : Int16) : (rebase slots pos lo off).size = slots.size := by
  unfold rebase; split <;> first | exact writeSlotRawSlots_size _ _ _ _ | rfl

/-- `foldStackAliasLoop` over the bare slab. `m0` and `m1` are the masks of the environments for this slot and the next. -/
private def aliasLoop (leaders barr : BitSet) (raw : ByteArray) (hcr swapSub : Bool) (n pc : UInt32) (m0 m1 : UInt16) (t slots : ByteArray) : ByteArray :=
  if h : pc < n then
    let lo := baReadU64LE slots (pc <<< 4).toNat
    let m := if m0 != 0 && entryU32 leaders barr raw hcr pc then 0 else m0
    if m ||| m1 == 0 && !copiesFrame lo then aliasLoop leaders barr raw hcr swapSub n (pc + 1) 0 0 t slots
    else
      let d := IrOpView.byte2 lo
      match IrOpView.byte0 lo with
      | 2 =>
        if IrOpView.byte1 lo == 11 && d < 10 && (IrOpView.byte3 lo == 10 || liveM m (IrOpView.byte3 lo)) then
          aliasLoop leaders barr raw hcr swapSub n (pc + 1) (m ||| bit10 d) 0 (setOff t d (if IrOpView.byte3 lo == 10 then 0 else offOf t (IrOpView.byte3 lo))) slots
        else aliasLoop leaders barr raw hcr swapSub n (pc + 1) (killM m d) 0 t slots
      | 1 =>
        if (IrOpView.byte1 lo == 0 || (IrOpView.byte1 lo == 1 && !swapSub)) && liveM m d then
          let imm := (Int32.ofUInt32 (baReadU32LE slots ((pc <<< 4).toNat + 8))).toInt64
          let s := if IrOpView.byte1 lo == 0 then (offOf t d).toInt64 + imm else (offOf t d).toInt64 - imm
          if -65536 ≤ s && s ≤ 65536 then aliasLoop leaders barr raw hcr swapSub n (pc + 1) m 0 (setOff t d s.toInt32) slots
          else aliasLoop leaders barr raw hcr swapSub n (pc + 1) (killM m d) 0 t slots
        else aliasLoop leaders barr raw hcr swapSub n (pc + 1) (killM m d) 0 t slots
      | 3 | 4 | 5 | 21 | 25 => aliasLoop leaders barr raw hcr swapSub n (pc + 1) (killM m d) 0 t slots
      | 7 =>
        let x := sumOff (offOf t (IrOpView.byte3 lo)) (Int16.ofUInt16 (IrOpView.half2 lo))
        if IrOpView.byte3 lo != 10 && liveM m (IrOpView.byte3 lo) && fits16 x then
          aliasLoop leaders barr raw hcr swapSub n (pc + 1) (killM m d) 0 t (rebase slots (pc <<< 4).toNat lo x.toInt16)
        else aliasLoop leaders barr raw hcr swapSub n (pc + 1) (killM m d) 0 t slots
      | 8 | 9 =>
        let x := sumOff (offOf t d) (Int16.ofUInt16 (IrOpView.half2 lo))
        if d != 10 && liveM m d && fits16 x then
          aliasLoop leaders barr raw hcr swapSub n (pc + 1) m 0 t (rebase slots (pc <<< 4).toNat lo x.toInt16)
        else aliasLoop leaders barr raw hcr swapSub n (pc + 1) m 0 t slots
      | 6 => aliasLoop leaders barr raw hcr swapSub n (pc + 1) m1 (killM m d) t slots
      | 11 | 12 | 13 | 14 | 19 | 22 | 23 | 24 | 26 | 27 => aliasLoop leaders barr raw hcr swapSub n (pc + 1) m 0 t slots
      | 20 => aliasLoop leaders barr raw hcr swapSub n (pc + 1) 0 0 t slots
      | 15 => aliasLoop leaders barr raw hcr swapSub n (pc + 1) (if hcr then m1 else m &&& 0x03C0) 0 t slots
      | _ => aliasLoop leaders barr raw hcr swapSub n (pc + 1) m1 0 t slots
  else slots
termination_by n.toNat - pc.toNat
decreasing_by all_goals exact next_lt h


/-- What the fold does with the step of one slot. -/
private def after (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (rem pc : Nat) (e1 : AliasEnv) (acc : PackedIrProg)
    (x : Option IrOpView × UInt8 × AliasEnv) : PackedIrProg :=
  foldStackAliasLoop p barr hcr rem (pc + 1) (if x.2.1 == 1 then x.2.2 else e1) (if x.2.1 == 2 then x.2.2 else AliasEnv.empty)
    (match x.1 with | some op' => acc.setSlot pc op' | none => acc)

private theorem fold_after (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (rem pc : Nat) (e0 e1 : AliasEnv) (acc : PackedIrProg) :
    foldStackAliasLoop p barr hcr (rem + 1) pc e0 e1 acc =
      after p barr hcr rem pc e1 acc (stepAliasOp p.version (!hcr) (if isEntryBarrier p barr hcr pc then AliasEnv.empty else e0) (p.getSlot pc)) := rfl

/-- What an access through a copy of `r10` becomes. -/
private def rebased (lo hi : UInt64) (off : Int16) : IrOpView :=
  match IrOpView.byte0 lo with
  | 7 => .ldx (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) 10 off
  | 8 => .stx (memWidthOfU8 (IrOpView.byte1 lo)) 10 (IrOpView.byte3 lo) off
  | _ => .stImm (memWidthOfU8 (IrOpView.byte1 lo)) 10 off (Int32.ofUInt32 (IrOpView.word0 hi))

private theorem rebase_eq (p : PackedIrProg) (pc : Nat) (off : Int16) (lo : UInt64)
    (h : IrOpView.byte0 lo = 7 ∨ IrOpView.byte0 lo = 8 ∨ IrOpView.byte0 lo = 9) :
    { p with slots := rebase p.slots (16 * pc) lo off } = p.setSlot pc (rebased lo (baReadU64LE p.slots (16 * pc + 8)) off) := by
  unfold rebase rebased
  rcases h with h | h | h <;> rw [h] <;> exact mk_writeSlotRawSlots_eq_setSlot p pc _

private theorem step_mov {ver : Version} {acs : Bool} {m : UInt16} {t : ByteArray} {e : AliasEnv} (h : Rep m t e) (ht : t.size = 40) {lo hi : UInt64}
    (h0 : IrOpView.byte0 lo = 2) :
    ∃ e', stepAliasOp ver acs e (IrOpView.decodeSlot lo hi) = (none, 1, e') ∧
      if (IrOpView.byte1 lo == 11 && IrOpView.byte2 lo < 10 && (IrOpView.byte3 lo == 10 || liveM m (IrOpView.byte3 lo))) = true then
        Rep (m ||| bit10 (IrOpView.byte2 lo)) (setOff t (IrOpView.byte2 lo) (if IrOpView.byte3 lo == 10 then 0 else offOf t (IrOpView.byte3 lo))) e'
      else Rep (killM m (IrOpView.byte2 lo)) t e' := by
  unfold IrOpView.decodeSlot
  rw [h0]
  dsimp only
  generalize IrOpView.byte1 lo = b
  generalize IrOpView.byte2 lo = d
  generalize IrOpView.byte3 lo = r
  by_cases hb : b = 11
  · subst hb
    show ∃ e', stepAliasOp ver acs e (.alu64Reg .mov d r) = _ ∧ _
    unfold stepAliasOp
    dsimp only
    rw [h.mask, get?_rep h]
    by_cases hd10 : d = 10
    · subst hd10
      exact ⟨_, rfl, rep_empty t⟩
    have hd' : (d == 10) = false := beq_eq_false_iff_ne.mpr hd10
    rw [hd', ite_eq_right Bool.false_ne_true]
    have hge : ¬ d < 10 → ∀ v, e.set d v = e ∧ killM m d = m := fun hn v => by
      have hn' : ¬ d.toNat < 10 := fun h => hn (UInt8.lt_iff_toNat_lt.mpr h)
      refine ⟨?_, ?_⟩
      · unfold AliasEnv.set; rw [ite_eq_right hn', hd', ite_eq_right Bool.false_ne_true]
      · unfold killM bit10; rw [hd', ite_eq_right Bool.false_ne_true, ite_eq_right hn]; simp
    by_cases hr : r = 10
    · subst hr
      refine ⟨_, rfl, ?_⟩
      by_cases hd : d < 10
      · simp only [hd, beq_self_eq_true, Bool.true_or, decide_true, Bool.and_self, ↓reduceIte]
        exact rep_set h ht d (UInt8.lt_iff_toNat_lt.mp hd) 0
      · simp only [hd, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [(hge hd 0).1, (hge hd 0).2]; exact h
    · have hr' : (r == 10) = false := beq_eq_false_iff_ne.mpr hr
      rw [hr', ite_eq_right Bool.false_ne_true]
      by_cases hm : m = 0
      · subst hm
        have hl : liveM 0 r = false := by unfold liveM; rw [u16_and_zero_left]; rfl
        refine ⟨e, rfl, ?_⟩
        rw [hl]
        simp only [Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        unfold killM; rw [hd', ite_eq_right Bool.false_ne_true, u16_and_zero_left]; exact h
      · have hm' : (m == 0) = false := beq_eq_false_iff_ne.mpr hm
        rw [hm', ite_eq_right Bool.false_ne_true]
        by_cases hl : liveM m r = true
        · rw [hl]
          simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.and_true, decide_eq_true_eq, Bool.false_eq_true]
          refine ⟨_, rfl, ?_⟩
          by_cases hd : d < 10
          · rw [ite_eq_left hd]; exact rep_set h ht d (UInt8.lt_iff_toNat_lt.mp hd) _
          · rw [ite_eq_right hd, (hge hd _).1, (hge hd 0).2]; exact h
        · have hl : liveM m r = false := by simpa using hl
          rw [hl]
          simp only [Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, rep_kill h d⟩
  · have hb' : (b == 11) = false := beq_eq_false_iff_ne.mpr hb
    rw [hb']
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨e.kill d, ?_, rep_kill h d⟩
    generalize ha : aluOpOfU8 b = a
    cases a <;> first | rfl | (exfalso; revert ha; unfold aluOpOfU8; split <;> intro ha <;> first | exact hb rfl | cases ha)

private theorem step_add {ver : Version} {acs : Bool} {m : UInt16} {t : ByteArray} {e : AliasEnv} (h : Rep m t e) (ht : t.size = 40) {lo hi : UInt64}
    (h0 : IrOpView.byte0 lo = 1) :
    ∃ e', stepAliasOp ver acs e (IrOpView.decodeSlot lo hi) = (none, 1, e') ∧
      let d := IrOpView.byte2 lo
      let imm := (Int32.ofUInt32 (IrOpView.word0 hi)).toInt64
      let s := if IrOpView.byte1 lo == 0 then (offOf t d).toInt64 + imm else (offOf t d).toInt64 - imm
      if ((IrOpView.byte1 lo == 0 || (IrOpView.byte1 lo == 1 && !ver.swapSubImm)) && liveM m d) = true then
        if (-65536 ≤ s && s ≤ 65536) = true then Rep m (setOff t d s.toInt32) e' else Rep (killM m d) t e'
      else Rep (killM m d) t e' := by
  unfold IrOpView.decodeSlot
  rw [h0]
  dsimp only
  generalize IrOpView.byte1 lo = b
  generalize IrOpView.byte2 lo = d
  generalize Int32.ofUInt32 (IrOpView.word0 hi) = imm
  have hkill0 : m = 0 → d ≠ 10 → Rep (killM m d) t e := fun hm hd => by
    subst hm; unfold killM; rw [beq_eq_false_iff_ne.mpr hd, ite_eq_right Bool.false_ne_true, u16_and_zero_left]; exact h
  have hlive : liveM m d = true → d.toNat < 10 ∧ m ||| bit10 d = m := fun hl => by
    have hd : d.toNat < 10 := by
      false_or_by_contra
      rename_i hn
      unfold liveM bit10 at hl
      rw [ite_eq_right (by rw [UInt8.lt_iff_toNat_lt]; exact hn), u16_and_zero_right] at hl; cases hl
    refine ⟨hd, ?_⟩
    have hp : ∀ i : Fin 10, ∃ k : Fin 16, bit10 i.val.toUInt8 = UInt16.ofBitVec (BitVec.twoPow 16 k.val) := by decide +kernel
    obtain ⟨k, hk⟩ := hp ⟨d.toNat, hd⟩
    simp only [u8_toNat_toUInt8] at hk
    unfold liveM at hl
    rw [hk] at hl ⊢
    have hkm : m.toBitVec.getLsbD k.val = true := by
      false_or_by_contra
      rename_i hn
      refine absurd hl (by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not]
        apply UInt16.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
        by_cases hik : k.val = i
        · subst hik
          have hn := Bool.eq_false_iff.mpr hn
          rw [hn, Bool.false_and]; simp
        · simp [hik])
    apply UInt16.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt16.toBitVec_or, BitVec.getLsbD_or, BitVec.getLsbD_twoPow]
    by_cases hik : k.val = i
    · subst hik; simp [hkm]
    · simp [hik]
  have hsum : ∀ (s : Int64) (i : Int), s.toInt = i →
      ((-65536 ≤ s && s ≤ 65536) = (decide (-65536 ≤ i) && decide (i ≤ 65536)) ∧ s.toInt32 = Int32.ofInt i) := fun s i hs => by
    simp only [Int64.le_iff_toInt_le, hs, toInt32_ofInt, and_true]; rfl
  -- `add` and `sub` differ in the sum alone.
  have both : ∀ (s : Int64) (f : Int32 → Int), s.toInt = f (offOf t d) → d ≠ 10 →
      ∃ e', (if (e.mask == 0) = true then ((none : Option IrOpView), (1 : UInt8), e) else
          match e.get? d with
          | some x => if (decide (-65536 ≤ f x) && decide (f x ≤ 65536)) = true then (none, 1, e.set d (Int32.ofInt (f x))) else (none, 1, e.kill d)
          | none => (none, 1, e.kill d)) = (none, 1, e') ∧
        if liveM m d = true then if (-65536 ≤ s && s ≤ 65536) = true then Rep m (setOff t d s.toInt32) e' else Rep (killM m d) t e'
        else Rep (killM m d) t e' := fun s f hs hd => by
    rw [h.mask, get?_rep h, (hsum s _ hs).1, (hsum s _ hs).2]
    by_cases hm : m = 0
    · have hl : liveM m d = false := by subst hm; unfold liveM; rw [u16_and_zero_left]; rfl
      rw [hl, hm]
      exact ⟨e, rfl, hm ▸ hkill0 hm hd⟩
    · rw [beq_eq_false_iff_ne.mpr hm, ite_eq_right Bool.false_ne_true]
      by_cases hl : liveM m d = true
      · rw [hl]
        simp only [↓reduceIte]
        split
        · refine ⟨_, rfl, ?_⟩
          have := rep_set h ht d (hlive hl).1 (Int32.ofInt (f (offOf t d)))
          rwa [(hlive hl).2] at this
        · exact ⟨_, rfl, rep_kill h d⟩
      · have hl : liveM m d = false := by simpa using hl
        rw [hl]
        exact ⟨_, rfl, rep_kill h d⟩
  have ten : ∀ op : AluOp, op = .add ∨ op = .sub → stepAliasOp ver acs e (.alu64Imm op 10 imm) = (none, 1, AliasEnv.empty) := fun op ho => by
    rcases ho with rfl | rfl <;> rfl
  have live10 : liveM m 10 = false := by unfold liveM; rw [show bit10 10 = 0 from by decide, u16_and_zero_right]; rfl
  by_cases hb0 : b = 0
  · subst hb0
    show ∃ e', stepAliasOp ver acs e (.alu64Imm .add d imm) = _ ∧ _
    by_cases hd : d = 10
    · subst hd
      refine ⟨_, ten _ (.inl rfl), ?_⟩
      rw [live10]; exact rep_empty t
    · obtain ⟨e', h1, h2⟩ := both ((offOf t d).toInt64 + imm.toInt64) (fun x => x.toInt + imm.toInt) (sum64 _ _).1 hd
      refine ⟨e', ?_, h2⟩
      unfold stepAliasOp
      dsimp only
      rw [beq_eq_false_iff_ne.mpr hd, ite_eq_right Bool.false_ne_true]
      exact h1
  · by_cases hb1 : b = 1
    · subst hb1
      show ∃ e', stepAliasOp ver acs e (.alu64Imm .sub d imm) = _ ∧ _
      by_cases hd : d = 10
      · subst hd
        refine ⟨_, ten _ (.inr rfl), ?_⟩
        rw [live10, Bool.and_false]; exact rep_empty t
      · cases hv : ver.swapSubImm with
        | false =>
          obtain ⟨e', h1, h2⟩ := both ((offOf t d).toInt64 - imm.toInt64) (fun x => x.toInt - imm.toInt) (sum64 _ _).2 hd
          refine ⟨e', ?_, h2⟩
          unfold stepAliasOp
          dsimp only
          rw [beq_eq_false_iff_ne.mpr hd, ite_eq_right Bool.false_ne_true, hv]
          exact h1
        | true =>
          unfold stepAliasOp
          dsimp only
          rw [beq_eq_false_iff_ne.mpr hd, ite_eq_right Bool.false_ne_true, hv, h.mask]
          by_cases hm : m = 0
          · subst hm; exact ⟨e, rfl, hkill0 rfl hd⟩
          · rw [beq_eq_false_iff_ne.mpr hm]; exact ⟨_, rfl, rep_kill h d⟩
    · refine ⟨e.kill d, ?_, ?_⟩
      · generalize ha : aluOpOfU8 b = a
        cases a <;> first
          | rfl
          | (exfalso; revert ha; unfold aluOpOfU8; split <;> intro ha <;> first | exact hb0 rfl | exact hb1 rfl | cases ha)
      · rw [beq_eq_false_iff_ne.mpr hb0, beq_eq_false_iff_ne.mpr hb1]
        exact rep_kill h d

private theorem kill0 (d : UInt8) : killM 0 d = 0 := by
  unfold killM; split
  · rfl
  · exact u16_and_zero_left _

/-- With no alias at hand a slot matters only when it copies `r10`. -/
private theorem step_rest {ver : Version} {acs : Bool} {t : ByteArray} {e : AliasEnv} (h : Rep 0 t e) {lo hi : UInt64} (hc : copiesFrame lo = false) :
    ∃ k out, stepAliasOp ver acs e (IrOpView.decodeSlot lo hi) = (none, k, out) ∧ Rep 0 t out := by
  have hk : ∀ d, Rep 0 t (e.kill d) := fun d => by have := rep_kill h d; rwa [kill0] at this
  have hs : Rep 0 t e.killCallerSaved := by have := rep_saved h; rwa [u16_and_zero_left] at this
  have h0 : (e.mask == 0) = true := beq_iff_eq.mpr h.mask
  have hf : ∀ b o, foldBaseOff e b o = none := fun b o => by unfold foldBaseOff; rw [h0]; rfl
  have he := rep_empty t
  cases hop : IrOpView.decodeSlot lo hi with
  | alu64Reg aop d r =>
    cases aop with
    | mov =>
      have hs : r ≠ 10 := by
        intro e; subst e
        unfold copiesFrame at hc
        unfold IrOpView.decodeSlot at hop
        split at hop <;> first | cases hop | skip
        rename_i ht
        injection hop with h1 h2 h3
        rw [ht, h3] at hc
        have : IrOpView.byte1 lo = 11 := by
          revert h1; generalize IrOpView.byte1 lo = b
          unfold aluOpOfU8
          split <;> intro h1 <;> first | rfl | cases h1
        rw [this] at hc
        exact absurd hc (by decide)
      unfold stepAliasOp
      dsimp only
      rw [beq_eq_false_iff_ne.mpr hs, h0]
      split
      · exact ⟨_, _, rfl, he⟩
      · exact ⟨_, _, rfl, h⟩
    | _ => exact ⟨_, _, rfl, hk _⟩
  | alu64Imm aop d imm =>
    cases aop with
    | add | sub =>
      unfold stepAliasOp
      dsimp only
      rw [h0]
      split
      · exact ⟨_, _, rfl, he⟩
      · exact ⟨_, _, rfl, h⟩
    | _ => exact ⟨_, _, rfl, hk _⟩
  | ldx w dst base off => unfold stepAliasOp; dsimp only; rw [hf]; exact ⟨_, _, rfl, hk _⟩
  | stx w base src off => unfold stepAliasOp; dsimp only; rw [hf]; exact ⟨_, _, rfl, h⟩
  | stImm w base off imm => unfold stepAliasOp; dsimp only; rw [hf]; exact ⟨_, _, rfl, h⟩
  | callImm x => unfold stepAliasOp; dsimp only; split <;> first | exact ⟨_, _, rfl, hs⟩ | exact ⟨_, _, rfl, he⟩
  | alu32Imm | alu32Reg | endian | fastFrameLoad | fastWinLoad | lddw => exact ⟨_, _, rfl, hk _⟩
  | fastFrameStoreReg | fastFrameStoreImm | fastWinStoreReg | fastWinStoreImm | checkedWindow | nop | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
    exact ⟨_, _, rfl, h⟩
  | _ => exact ⟨_, _, rfl, he⟩

/-- A register with a bit in the mask is below `r10`, so a slot's own tag decides alone whether the fold changes it. -/
private theorem aliasLoop_eq (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (n : UInt32) (hn : n.toNat < 2 ^ 27) :
    ∀ rem pc m0 m1 t slots e0 e1, n.toNat - pc.toNat = rem → Rep m0 t e0 → Rep m1 t e1 → t.size = 40 → slots.size = 16 * n.toNat →
      (∀ q, pc.toNat ≤ q → ({ p with slots := slots } : PackedIrProg).getSlot q = p.getSlot q) →
      { p with slots := aliasLoop p.leaders barr p.rawText hcr p.version.swapSubImm n pc m0 m1 t slots } =
        foldStackAliasLoop p barr hcr rem pc.toNat e0 e1 { p with slots := slots }
  | 0, pc, m0, m1, t, slots, e0, e1, hrem, _, _, _, _, _ => by
    rw [aliasLoop, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | rem + 1, pc, m0, m1, t, slots, e0, e1, hrem, h0, h1, ht, hsz, hsame => by
    have hlt : pc < n := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have hpc : (pc <<< 4).toNat = 16 * pc.toNat := u32_shl4_toNat (by omega)
    have hpc1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
    have hfit : 16 * pc.toNat + 16 ≤ slots.size := by omega
    have hslot : p.getSlot pc.toNat = IrOpView.decodeSlot (baReadU64LE slots (16 * pc.toNat)) (baReadU64LE slots (16 * pc.toNat + 8)) := by
      rw [← hsame _ (Nat.le_refl _), slot_words]
      unfold loAt hiAt
      dsimp only
      rw [ite_eq_left hfit, ite_eq_left hfit]
    rw [aliasLoop, dite_eq_left hlt, fold_after, hslot, hpc]
    dsimp only
    rw [entryU32_eq]
    -- The masks after a barrier.
    have hcur : Rep (if (m0 != 0 && isEntryBarrier p barr hcr pc.toNat) = true then 0 else m0) t
        (if isEntryBarrier p barr hcr pc.toNat = true then AliasEnv.empty else e0) := by
      cases isEntryBarrier p barr hcr pc.toNat with
      | false => simpa using h0
      | true =>
        by_cases hm : m0 = 0
        · subst hm; exact rep_empty t
        · simpa [hm] using rep_empty t
    generalize (if (m0 != 0 && isEntryBarrier p barr hcr pc.toNat) = true then 0 else m0) = m at hcur ⊢
    generalize (if isEntryBarrier p barr hcr pc.toNat = true then AliasEnv.empty else e0) = e at hcur ⊢
    have hword : baReadU32LE slots (16 * pc.toNat + 8) = IrOpView.word0 (baReadU64LE slots (16 * pc.toNat + 8)) := by
      unfold baReadU64LE
      rw [ite_eq_left (by omega : 16 * pc.toNat + 8 + 8 ≤ slots.size)]
      exact (IrOpView.word0_packHi _ _).symm
    rw [hword]
    generalize hlo : baReadU64LE slots (16 * pc.toNat) = lo
    generalize hhi : baReadU64LE slots (16 * pc.toNat + 8) = hi
    -- A step that writes no slot, and one that does.
    have go : ∀ m0' m1' t' x k out, x = ((none : Option IrOpView), k, out) → t'.size = 40 →
        Rep m0' t' (if (k == 1) = true then out else e1) → Rep m1' t' (if (k == 2) = true then out else AliasEnv.empty) →
        { p with slots := aliasLoop p.leaders barr p.rawText hcr p.version.swapSubImm n (pc + 1) m0' m1' t' slots } =
          after p barr hcr rem pc.toNat e1 { p with slots := slots } x := fun m0' m1' t' x k out hx ht' r0 r1 => by
      subst hx
      have := aliasLoop_eq p barr hcr n hn rem (pc + 1) m0' m1' t' slots _ _ (by omega) r0 r1 ht' hsz (fun q hq => hsame q (by omega))
      rw [this, hpc1]; rfl
    have wr : ∀ m0' off out x, x = (some (rebased lo hi off), (1 : UInt8), out) → (IrOpView.byte0 lo = 7 ∨ IrOpView.byte0 lo = 8 ∨ IrOpView.byte0 lo = 9) →
        Rep m0' t out →
        { p with slots := aliasLoop p.leaders barr p.rawText hcr p.version.swapSubImm n (pc + 1) m0' 0 t (rebase slots (16 * pc.toNat) lo off) } =
          after p barr hcr rem pc.toNat e1 { p with slots := slots } x := fun m0' off out x hx h7 r0 => by
      subst hx
      have he := rebase_eq { p with slots := slots } pc.toNat off lo h7
      dsimp only at he
      rw [hhi] at he
      have := aliasLoop_eq p barr hcr n hn rem (pc + 1) m0' 0 t (rebase slots (16 * pc.toNat) lo off) _ _ (by omega) r0 (rep_empty t) ht
        (by rw [rebase_size]; exact hsz) (fun q hq => by
          rw [he, PackedIrProg.getSlot_setSlot_ne _ _ _ _ (by omega)]; exact hsame q (by omega))
      rw [this, hpc1, he]; rfl
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hz : m = 0 ∧ m1 = 0 := by
        have hb := congrArg UInt16.toNat hc.1
        rw [UInt16.toNat_or, show (0 : UInt16).toNat = 0 from rfl, Nat.or_eq_zero_iff] at hb
        exact ⟨UInt16.toNat_inj.mp hb.1, UInt16.toNat_inj.mp hb.2⟩
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨k, out, hx, ho⟩ := step_rest (ver := p.version) (acs := !hcr) (hi := hi) hcur hc.2
      exact go 0 0 t _ k out hx ht (by split <;> assumption) (by split <;> first | assumption | exact rep_empty t)
    · have hfold := fun base off => fold_rep hcur base off
      split
      · rename_i htag
        obtain ⟨e', hx, hr⟩ := step_mov (ver := p.version) (acs := !hcr) (hi := hi) hcur ht htag
        split
        · rename_i hc; rw [ite_eq_left hc] at hr
          exact go _ 0 _ _ 1 e' hx (by rw [setOff_size]; exact ht) hr (rep_empty _)
        · rename_i hc; rw [ite_eq_right hc] at hr
          exact go _ 0 _ _ 1 e' hx ht hr (rep_empty _)
      · rename_i htag
        obtain ⟨e', hx, hr⟩ := step_add (ver := p.version) (acs := !hcr) (hi := hi) hcur ht htag
        dsimp only at hr
        generalize (if (IrOpView.byte1 lo == 0) = true then (offOf t (IrOpView.byte2 lo)).toInt64 + (Int32.ofUInt32 (IrOpView.word0 hi)).toInt64
          else (offOf t (IrOpView.byte2 lo)).toInt64 - (Int32.ofUInt32 (IrOpView.word0 hi)).toInt64) = x at hr ⊢
        split
        · rename_i hc; rw [ite_eq_left hc] at hr
          split
          · rename_i hd; rw [ite_eq_left hd] at hr
            exact go _ 0 _ _ 1 e' hx (by rw [setOff_size]; exact ht) hr (rep_empty _)
          · rename_i hd; rw [ite_eq_right hd] at hr
            exact go _ 0 _ _ 1 e' hx ht hr (rep_empty _)
        · rename_i hc; rw [ite_eq_right hc] at hr
          exact go _ 0 _ _ 1 e' hx ht hr (rep_empty _)
      iterate 5
        · rename_i htag
          exact go _ 0 _ _ 1 _ (by unfold IrOpView.decodeSlot; rw [htag]; rfl) ht (rep_kill hcur _) (rep_empty _)
      · rename_i htag
        have hop : IrOpView.decodeSlot lo hi =
            .ldx (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) := by
          unfold IrOpView.decodeSlot; rw [htag]; rfl
        split
        · rename_i hc
          refine wr _ _ (e.kill (IrOpView.byte2 lo)) _ ?_ (.inl htag) (rep_kill hcur _)
          rw [hop]; unfold stepAliasOp rebased; dsimp only
          rw [hfold, ite_eq_left hc, htag]; rfl
        · rename_i hc
          refine go _ 0 _ _ 1 (e.kill (IrOpView.byte2 lo)) ?_ ht (rep_kill hcur _) (rep_empty _)
          rw [hop]; unfold stepAliasOp; dsimp only
          rw [hfold, ite_eq_right hc]; rfl
      · rename_i htag
        have hop : IrOpView.decodeSlot lo hi =
            .stx (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) := by
          unfold IrOpView.decodeSlot; rw [htag]; rfl
        split
        · rename_i hc
          refine wr _ _ e _ ?_ (.inr (.inl htag)) hcur
          rw [hop]; unfold stepAliasOp rebased; dsimp only
          rw [hfold, ite_eq_left hc, htag]; rfl
        · rename_i hc
          refine go _ 0 _ _ 1 e ?_ ht hcur (rep_empty _)
          rw [hop]; unfold stepAliasOp; dsimp only
          rw [hfold, ite_eq_right hc]; rfl
      · rename_i htag
        have hop : IrOpView.decodeSlot lo hi =
            .stImm (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) (Int32.ofUInt32 (IrOpView.word0 hi)) := by
          unfold IrOpView.decodeSlot; rw [htag]; rfl
        split
        · rename_i hc
          refine wr _ _ e _ ?_ (.inr (.inr htag)) hcur
          rw [hop]; unfold stepAliasOp rebased; dsimp only
          rw [hfold, ite_eq_left hc, htag]; rfl
        · rename_i hc
          refine go _ 0 _ _ 1 e ?_ ht hcur (rep_empty _)
          rw [hop]; unfold stepAliasOp; dsimp only
          rw [hfold, ite_eq_right hc]; rfl
      · rename_i htag
        exact go _ _ _ _ 2 _ (by unfold IrOpView.decodeSlot; rw [htag]; rfl) ht h1 (rep_kill hcur _)
      iterate 10
        · rename_i htag
          exact go _ 0 _ _ 1 _ (by unfold IrOpView.decodeSlot; rw [htag]; rfl) ht hcur (rep_empty _)
      · rename_i htag
        exact go _ 0 _ _ 1 _ (by unfold IrOpView.decodeSlot; rw [htag]; rfl) ht (rep_empty _) (rep_empty _)
      · rename_i htag
        have hop : IrOpView.decodeSlot lo hi = .callImm (IrOpView.word0 hi) := by unfold IrOpView.decodeSlot; rw [htag]; rfl
        rw [hop]
        cases hcr with
        | true => exact go _ 0 _ _ 0 _ rfl ht h1 (rep_empty _)
        | false => exact go _ 0 _ _ 1 _ rfl ht (rep_saved hcur) (rep_empty _)
      · refine go _ 0 _ _ 0 AliasEnv.empty ?_ ht h1 (rep_empty _)
        unfold IrOpView.decodeSlot
        split <;> first | rfl | contradiction


/-- `scanBarriersLoop` over the bare slab and the bare bits. The slots that go on to the next one and call nothing leave at the first test. -/
private def barrierLoop (slots : ByteArray) (n q : UInt32) (bits : ByteArray) (hcr hmac : Bool) : ByteArray × Bool × Bool :=
  if h : q < n then
    let lo := baReadU64LE slots (q <<< 4).toNat
    let tag := IrOpView.byte0 lo
    if tag < 28 && tag - 10 ≥ 8 && tag != 6 then barrierLoop slots n (q + 1) bits hcr hmac
    else if tag - 10 < 5 then barrierLoop slots n (q + 1) (setU32 bits (jumpU32 q (Int16.ofUInt16 (IrOpView.half2 lo)))) hcr hmac
    else if tag == 15 then barrierLoop slots n (q + 1) (setU32 bits (baReadU32LE slots ((q <<< 4).toNat + 8))) hcr hmac
    else if tag == 16 then barrierLoop slots n (q + 1) (setU32 bits (q + 1)) hcr hmac
    else if tag == 17 then barrierLoop slots n (q + 1) (setU32 bits (q + 1)) true hmac
    else if tag == 6 then
      let next := (q <<< 4).toNat + 16
      let wide := if next + 16 ≤ slots.size then IrOpView.byte0 (baReadU64LE slots next) == 0 else true
      barrierLoop slots n (q + 1) (if wide then bits else setU32 bits (q + 2)) hcr hmac
    else if tag == 28 then
      barrierLoop slots n (q + 1) (setU32 (setU32 bits (jumpU32 (q + 1) (Int16.ofUInt16 (IrOpView.half2 lo)))) (q + 2)) hcr hmac
    else barrierLoop slots n (q + 1) bits hcr true
  else (bits, hcr, hmac)
termination_by n.toNat - q.toNat
decreasing_by all_goals exact next_lt h

private theorem empty_iff (lo hi : UInt64) : (IrOpView.decodeSlot lo hi == .empty) = (IrOpView.byte0 lo == 0) := by
  unfold IrOpView.decodeSlot
  split
  iterate 29
    · rename_i h; rw [h]; rfl
  · have h0 : (IrOpView.byte0 lo == 0) = false := beq_eq_false_iff_ne.mpr (by assumption)
    rw [h0]; rfl

/-- The tags one by one, and what the first tests of `barrierLoop` make of all the others. -/
private theorem tag_cases (t : UInt8) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨
    t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨
    (¬ t < 28 ∧ ¬ t - 10 < 5 ∧ (t == 15) = false ∧ (t == 16) = false ∧ (t == 17) = false ∧ (t == 6) = false ∧ (t == 28) = false) := by
  have h : ∀ i : Fin 256, (fun t : UInt8 => t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨
    t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨
    (¬ t < 28 ∧ ¬ t - 10 < 5 ∧ (t == 15) = false ∧ (t == 16) = false ∧ (t == 17) = false ∧ (t == 6) = false ∧ (t == 28) = false)) i.val.toUInt8 := by
    decide +kernel
  have := h ⟨t.toNat, t.toNat_lt⟩
  simpa only [u8_toNat_toUInt8] using this

private theorem decode_macro (lo hi : UInt64) (h : ¬ IrOpView.byte0 lo < 28 ∧ ¬ IrOpView.byte0 lo - 10 < 5 ∧ (IrOpView.byte0 lo == 15) = false ∧ (IrOpView.byte0 lo == 16) = false ∧ (IrOpView.byte0 lo == 17) = false ∧ (IrOpView.byte0 lo == 6) = false ∧ (IrOpView.byte0 lo == 28) = false) :
    ∃ k sp ct ca r0 r1 r2 r3 a0 a1, IrOpView.decodeSlot lo hi = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 := by
  unfold IrOpView.decodeSlot
  split
  iterate 29
    · rename_i ht; rw [ht] at h; exact absurd h (by decide)
  · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

private theorem barrierLoop_eq (p : PackedIrProg) (nb : Nat) (n : UInt32) (hn : n.toNat < 2 ^ 27 - 1) (hsz : p.slots.size = 16 * n.toNat) :
    ∀ rem q bits hcr hmac, n.toNat - q.toNat = rem →
      (let r := barrierLoop p.slots n q bits hcr hmac; ((⟨nb, r.1⟩ : BitSet), r.2.1, r.2.2)) = scanBarriersLoop p rem q.toNat ⟨nb, bits⟩ hcr hmac
  | 0, q, bits, hcr, hmac, hrem => by
    rw [barrierLoop, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | rem + 1, q, bits, hcr, hmac, hrem => by
    have hlt : q < n := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have hpc : (q <<< 4).toNat = 16 * q.toNat := u32_shl4_toNat (by omega)
    have hq1 : (q + 1).toNat = q.toNat + 1 := u32_add_toNat (by show q.toNat + 1 < 2 ^ 32; omega)
    have hq2 : (q + 2).toNat = q.toNat + 2 := u32_add_toNat (by show q.toNat + 2 < 2 ^ 32; omega)
    have hfit : 16 * q.toNat + 16 ≤ p.slots.size := by omega
    have hslot : ∀ k, p.getSlot k = IrOpView.decodeSlot (loAt p k) (hiAt p k) := slot_words p
    have hlo : loAt p q.toNat = baReadU64LE p.slots (16 * q.toNat) := ite_eq_left hfit
    have hhi : hiAt p q.toNat = baReadU64LE p.slots (16 * q.toNat + 8) := ite_eq_left hfit
    have hword : baReadU32LE p.slots (16 * q.toNat + 8) = IrOpView.word0 (hiAt p q.toNat) := by
      rw [hhi]; unfold baReadU64LE
      rw [ite_eq_left (by omega : 16 * q.toNat + 8 + 8 ≤ p.slots.size)]
      exact (IrOpView.word0_packHi _ _).symm
    have hnext : (p.getSlot (q.toNat + 1) == .empty) =
        (if 16 * q.toNat + 16 + 16 ≤ p.slots.size then IrOpView.byte0 (baReadU64LE p.slots (16 * q.toNat + 16)) == 0 else true) := by
      rw [hslot, empty_iff]
      unfold loAt
      rw [show 16 * (q.toNat + 1) = 16 * q.toNat + 16 from by omega]
      split <;> rfl
    have ih := fun bits hcr hmac => barrierLoop_eq p nb n hn hsz rem (q + 1) bits hcr hmac (by omega)
    dsimp only at ih ⊢
    rw [barrierLoop, dite_eq_left hlt]
    unfold scanBarriersLoop
    rw [hslot q.toNat, hnext, hpc, hword, ← hlo]
    generalize loAt p q.toNat = lo
    generalize hiAt p q.toNat = hi
    dsimp only
    have hj1 := jumpU32_eq (pc := q) (by omega) (Int16.ofUInt16 (IrOpView.half2 lo))
    have hj2 := jumpU32_eq (pc := q + 1) (by omega) (Int16.ofUInt16 (IrOpView.half2 lo))
    rw [hq1] at hj2
    simp only [hq1] at ih
    by_cases hb : ¬ IrOpView.byte0 lo < 28 ∧ ¬ IrOpView.byte0 lo - 10 < 5 ∧ (IrOpView.byte0 lo == 15) = false ∧ (IrOpView.byte0 lo == 16) = false ∧ (IrOpView.byte0 lo == 17) = false ∧ (IrOpView.byte0 lo == 6) = false ∧ (IrOpView.byte0 lo == 28) = false
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hd⟩ := decode_macro lo hi hb
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
      rw [hd]
      simp only [b1, b2, b3, b4, b5, b6, b7, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _
    unfold IrOpView.decodeSlot
    generalize IrOpView.byte0 lo = tag at hb ⊢
    rcases tag_cases tag with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
    iterate 6 (rw [ite_eq_left (by decide)]; exact ih _ _ _)
    · -- lddw
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      refine (ih _ _ _).trans ?_
      congr 1
      generalize (if 16 * q.toNat + 16 + 16 ≤ p.slots.size then IrOpView.byte0 (baReadU64LE p.slots (16 * q.toNat + 16)) == 0 else true) = wide
      cases wide
      · show (⟨nb, setU32 bits (q + 2)⟩ : BitSet) = _
        rw [setU32_eq, hq2]; rfl
      · rfl
    iterate 3 (rw [ite_eq_left (by decide)]; exact ih _ _ _)
    iterate 5 (rw [ite_eq_right (by decide), ite_eq_left (by decide)]; refine (ih _ _ _).trans ?_; rw [setU32_eq, hj1]; rfl)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; refine (ih _ _ _).trans ?_; rw [setU32_eq]; rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; refine (ih _ _ _).trans ?_; rw [setU32_eq, hq1]; rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; refine (ih _ _ _).trans ?_; rw [setU32_eq, hq1]; rfl
    iterate 10 (rw [ite_eq_left (by decide)]; exact ih _ _ _)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; refine (ih _ _ _).trans ?_; rw [setU32_eq, setU32_eq, hj2, hq2]; rfl
    · exact absurd hbig hb

/-- Both walks over the bare slab. The table of offsets is written only behind a copy of `r10`. -/
private def foldUnboxed (p : PackedIrProg) : PackedIrProg × BitSet × Bool :=
  match p with
  | ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩ =>
    let n := numSlots.toUInt32
    let r := barrierLoop slots n 0 (((BitSet.empty numSlots).set 0).set entryPc).bytes false false
    let barr : BitSet := ⟨numSlots, r.1⟩
    if r.2.2 then (⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩, barr, true)
    else (⟨version, cfg, entryPc, numSlots, aliasLoop leaders barr rawText r.2.1 version.swapSubImm n 0 0 0 (zeroByteArray 40) slots, leaders, rawText⟩, barr, false)

private theorem empty_set_numBits (n i j : Nat) : (((BitSet.empty n).set i).set j).numBits = n := by
  have h : ∀ (b : BitSet) k, (b.set k).numBits = b.numBits := fun b k => by unfold BitSet.set; dsimp only; split <;> rfl
  rw [h, h]; rfl

private theorem foldUnboxed_eq (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots) (hn : p.numSlots < 2 ^ 27 - 1) :
    foldUnboxed p =
      (let (barr, hcr, hmac) := buildBarriers p
       if hmac then (p, barr, true) else (foldStackAliasLoop p barr hcr p.numSlots 0 AliasEnv.empty AliasEnv.empty p, barr, false)) := by
  have hu : p.numSlots.toUInt32.toNat = p.numSlots := toUInt32_toNat (by omega)
  have hb := barrierLoop_eq p p.numSlots p.numSlots.toUInt32 (by rw [hu]; exact hn) (by rw [hu]; exact hsz) p.numSlots 0
    (((BitSet.empty p.numSlots).set 0).set p.entryPc).bytes false false (by rw [hu]; rfl)
  have he : (⟨p.numSlots, (((BitSet.empty p.numSlots).set 0).set p.entryPc).bytes⟩ : BitSet) = ((BitSet.empty p.numSlots).set 0).set p.entryPc := by
    have := empty_set_numBits p.numSlots 0 p.entryPc
    generalize ((BitSet.empty p.numSlots).set 0).set p.entryPc = b at this ⊢
    cases b; cases this; rfl
  rw [he] at hb
  unfold foldUnboxed buildBarriers
  rw [show (0 : UInt32).toNat = 0 from rfl] at hb
  rw [← hb]
  dsimp only
  split
  · rfl
  · congr 1
    exact aliasLoop_eq p _ _ p.numSlots.toUInt32 (by rw [hu]; omega) p.numSlots 0 0 0 (zeroByteArray 40) p.slots _ _ (by rw [hu]; rfl)
      (rep_empty _) (rep_empty _) (zeroByteArray_size 40) (by rw [hu]; exact hsz) (fun _ _ => rfl)

end Unboxed

/-- Single-pass `r10` stack-alias fold returning `(foldedProg, barriers, hasMacro)` so downstream
    Quick passes reuse the exact barrier bitset and macro-absence flag with zero extra slot scans. -/
def runStackAliasFoldWithBarriers (p : PackedIrProg) : PackedIrProg × BitSet × Bool :=
  if p.slots.size == 16 * p.numSlots then
    let (barr, hasCallReg, hasMacro) := buildBarriers p
    if hasMacro then (p, barr, true)
    else (foldStackAliasLoop p barr hasCallReg p.numSlots 0 AliasEnv.empty AliasEnv.empty p, barr, false)
  else (p, BitSet.empty 0, true)

def runStackAliasFoldWithBarriersFast (p : PackedIrProg) : PackedIrProg × BitSet × Bool :=
  if p.slots.size == 16 * p.numSlots then
    if p.numSlots < 2 ^ 27 - 1 then foldUnboxed p
    else
      let (barr, hasCallReg, hasMacro) := buildBarriers p
      if hasMacro then (p, barr, true)
      else (foldStackAliasLoop p barr hasCallReg p.numSlots 0 AliasEnv.empty AliasEnv.empty p, barr, false)
  else (p, BitSet.empty 0, true)

@[csimp] theorem runStackAliasFoldWithBarriers_eq_fast :
    @runStackAliasFoldWithBarriers = @runStackAliasFoldWithBarriersFast := by
  funext p
  unfold runStackAliasFoldWithBarriers runStackAliasFoldWithBarriersFast
  split
  · rename_i h
    by_cases hn : p.numSlots < 2 ^ 27 - 1
    · rw [ite_eq_left hn]; exact (foldUnboxed_eq p (beq_iff_eq.mp h) hn).symm
    · rw [ite_eq_right hn]
  · rfl

theorem runStackAliasFoldWithBarriers_fst (p : PackedIrProg) :
    (runStackAliasFoldWithBarriers p).1 = runStackAliasFold p := by
  unfold runStackAliasFoldWithBarriers runStackAliasFold
  split
  · dsimp only; split <;> rfl
  · rfl

def runStackAliasFoldFast (p : PackedIrProg) : PackedIrProg := (runStackAliasFoldWithBarriers p).1

@[csimp] theorem runStackAliasFold_eq_fast : @runStackAliasFold = @runStackAliasFoldFast :=
  funext fun p => (runStackAliasFoldWithBarriers_fst p).symm

#trjitt_verify_axioms runStackAliasFold_eq_fast
#trjitt_verify_axioms runStackAliasFoldWithBarriers_eq_fast
#trjitt_verify_axioms runStackAliasFoldWithBarriers_fst

/-! ## 4. Per-Slot Relation, Header, `OperandWf`, `FrameOpOk`, & `Fresh` Preservation -/

/-- Exact 1-slot relation of `StackAliasFold`: every rewritten slot is an `ldx`/`stx`/`stImm`
    rebased onto `r10` with a folded signed 16-bit displacement. -/
inductive StackAliasSlotRel : IrOpView → IrOpView → Prop
  | refl (op : IrOpView) : StackAliasSlotRel op op
  | ldx (w : MemWidth) (dst base : Reg) (off off' : Int16) :
      StackAliasSlotRel (.ldx w dst 10 off') (.ldx w dst base off)
  | stx (w : MemWidth) (base src : Reg) (off off' : Int16) :
      StackAliasSlotRel (.stx w 10 src off') (.stx w base src off)
  | stImm (w : MemWidth) (base : Reg) (off off' : Int16) (imm : Int32) :
      StackAliasSlotRel (.stImm w 10 off' imm) (.stImm w base off imm)

private def aliasStateAt (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) :
    Nat → AliasEnv × AliasEnv
  | 0 => (AliasEnv.empty, AliasEnv.empty)
  | pc + 1 =>
    let (e0, e1) := aliasStateAt p barr hasCallReg pc
    let cur := if isEntryBarrier p barr hasCallReg pc then AliasEnv.empty else e0
    let (_, kind, outEnv) := stepAliasOp p.version (!hasCallReg) cur (p.getSlot pc)
    nextAliasPair kind outEnv e1

private def aliasCurEnv (p : PackedIrProg) (barr : BitSet) (hasCallReg : Bool) (pc : Nat) : AliasEnv :=
  if isEntryBarrier p barr hasCallReg pc then AliasEnv.empty
  else (aliasStateAt p barr hasCallReg pc).1

private theorem stepAliasOp_rewrite_spec (ver : Version) (acs : Bool) (env : AliasEnv)
    (op op' : IrOpView) (h : (stepAliasOp ver acs env op).1 = some op') :
    op'.WellFormed ∧
    ((∃ w dst base off off', op = .ldx w dst base off ∧ foldBaseOff env base off = some off' ∧ op' = .ldx w dst 10 off') ∨
     (∃ w base src off off', op = .stx w base src off ∧ foldBaseOff env base off = some off' ∧ op' = .stx w 10 src off') ∨
     (∃ w base off imm off', op = .stImm w base off imm ∧ foldBaseOff env base off = some off' ∧ op' = .stImm w 10 off' imm)) := by
  unfold stepAliasOp at h
  cases op with
  | ldx w dst base off =>
    dsimp only at h
    cases hf : foldBaseOff env base off with
    | none => rw [hf] at h; cases h
    | some off' =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨trivial, .inl ⟨w, dst, base, off, off', rfl, hf, rfl⟩⟩
  | stx w base src off =>
    dsimp only at h
    cases hf : foldBaseOff env base off with
    | none => rw [hf] at h; cases h
    | some off' =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨trivial, .inr (.inl ⟨w, base, src, off, off', rfl, hf, rfl⟩)⟩
  | stImm w base off imm =>
    dsimp only at h
    cases hf : foldBaseOff env base off with
    | none => rw [hf] at h; cases h
    | some off' =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨trivial, .inr (.inr ⟨w, base, off, imm, off', rfl, hf, rfl⟩)⟩
  | alu64Reg aop _ _ =>
    cases aop <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | alu64Imm aop _ _ =>
    cases aop <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | callImm _ =>
    dsimp only at h; split at h <;> cases h
  | _ => cases h

private theorem foldStackAliasLoop_hdr (p : PackedIrProg) (barr : BitSet) (hcr : Bool) :
    ∀ rem pc e0 e1 acc, ProgHeaderEq acc p →
      ProgHeaderEq (foldStackAliasLoop p barr hcr rem pc e0 e1 acc) p
  | 0, _, _, _, _, hhdr => hhdr
  | rem + 1, pc, e0, e1, acc, hhdr => by
    unfold foldStackAliasLoop
    apply foldStackAliasLoop_hdr p barr hcr rem (pc + 1)
    dsimp only; split
    · exact hhdr.setSlot pc _
    · exact hhdr

theorem runStackAliasFold_hdr (p : PackedIrProg) : ProgHeaderEq (runStackAliasFold p) p := by
  unfold runStackAliasFold
  split
  · dsimp only; split
    · exact ProgHeaderEq.refl p
    · exact foldStackAliasLoop_hdr p _ _ p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
  · exact ProgHeaderEq.refl p

private theorem foldStackAliasLoop_getSlot (p : PackedIrProg) (barr : BitSet) (hcr : Bool)
    (hsz : p.slots.size = 16 * p.numSlots) :
    ∀ rem pc e0 e1 acc q,
      pc + rem ≤ p.numSlots →
      acc.slots.size = p.slots.size →
      (e0, e1) = aliasStateAt p barr hcr pc →
      (foldStackAliasLoop p barr hcr rem pc e0 e1 acc).getSlot q =
        if pc ≤ q ∧ q < pc + rem then
          ((stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1).getD (acc.getSlot q)
        else acc.getSlot q
  | 0, pc, _, _, acc, q, _, _, _ => by
    unfold foldStackAliasLoop
    rw [ite_eq_right (by omega)]
  | rem + 1, pc, e0, e1, acc, q, hbound, haccSz, hst => by
    unfold foldStackAliasLoop
    have he0 : e0 = (aliasStateAt p barr hcr pc).1 := congrArg Prod.fst hst
    have hcur : (if isEntryBarrier p barr hcr pc then AliasEnv.empty else e0) =
        aliasCurEnv p barr hcr pc := by
      unfold aliasCurEnv; rw [he0]
    let s := stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr pc) (p.getSlot pc)
    let acc' := match s.1 with | some op' => acc.setSlot pc op' | none => acc
    have haccSz' : acc'.slots.size = p.slots.size := by
      dsimp only [acc']; split <;> simp [haccSz]
    have hst' : nextAliasPair s.2.1 s.2.2 e1 = aliasStateAt p barr hcr (pc + 1) := by
      unfold aliasStateAt; rw [← hst]; dsimp only [s]; simp only [← hcur]
    have hloopEq :
        (foldStackAliasLoop p barr hcr rem (pc + 1) (nextAliasPair s.2.1 s.2.2 e1).1 (nextAliasPair s.2.1 s.2.2 e1).2 acc').getSlot q =
          if pc + 1 ≤ q ∧ q < pc + 1 + rem then
            ((stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1).getD (acc'.getSlot q)
          else acc'.getSlot q :=
      foldStackAliasLoop_getSlot p barr hcr hsz rem (pc + 1) _ _ acc' q (by omega) haccSz' hst'
    dsimp only; rw [hcur]
    change (foldStackAliasLoop p barr hcr rem (pc + 1) (nextAliasPair s.2.1 s.2.2 e1).1 (nextAliasPair s.2.1 s.2.2 e1).2 acc').getSlot q = _
    rw [hloopEq]
    by_cases hqpc : q = pc
    · subst hqpc
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      dsimp only [acc', s]
      cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1 with
      | none => rfl
      | some op' =>
        dsimp only
        have hwf := (stepAliasOp_rewrite_spec _ _ _ _ _ hs).1
        exact PackedIrProg.getSlot_setSlot_self acc q op' (by omega) hwf
    · have haccEq : acc'.getSlot q = acc.getSlot q := by
        dsimp only [acc']; split
        · exact PackedIrProg.getSlot_setSlot_ne acc pc q _ (Ne.symm hqpc)
        · rfl
      rw [haccEq]
      by_cases hr : pc + 1 ≤ q ∧ q < pc + 1 + rem
      · rw [ite_eq_left hr, ite_eq_left (by omega)]
      · rw [ite_eq_right hr, ite_eq_right (by omega)]

theorem runStackAliasFold_slotRel (p : PackedIrProg) (q : Nat) :
    StackAliasSlotRel ((runStackAliasFold p).getSlot q) (p.getSlot q) := by
  unfold runStackAliasFold
  split
  · rename_i hszB
    have hsz : p.slots.size = 16 * p.numSlots := beq_iff_eq.mp hszB
    cases hbar : buildBarriers p with
    | mk barr rest =>
      rcases rest with ⟨hcr, hmac⟩
      cases hmac with
      | true => exact .refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [foldStackAliasLoop_getSlot p barr hcr hsz p.numSlots 0 _ _ p q (by omega) rfl rfl]
        split
        · cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1 with
          | none => exact .refl _
          | some op' =>
            dsimp only [Option.getD]
            rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
              ⟨w, dst, base, off, off', hop, _, rfl⟩ |
              ⟨w, base, src, off, off', hop, _, rfl⟩ |
              ⟨w, base, off, imm, off', hop, _, rfl⟩
            · rw [hop]; exact .ldx w dst base off off'
            · rw [hop]; exact .stx w base src off off'
            · rw [hop]; exact .stImm w base off off' imm
        · exact .refl _
  · exact .refl _

/-! ## 5. Barrier Scanner Invariant & Operational Semantics Soundness -/

private theorem scanBarriersLoop_mono (p : PackedIrProg) :
    ∀ rem q (bs : BitSet) hcr hmac,
      (∀ i, bs.test i = true → (scanBarriersLoop p rem q bs hcr hmac).1.test i = true) ∧
      (hcr = true → (scanBarriersLoop p rem q bs hcr hmac).2.1 = true) ∧
      (hmac = true → (scanBarriersLoop p rem q bs hcr hmac).2.2 = true)
  | 0, _, _, _, _ => ⟨fun _ h => h, fun h => h, fun h => h⟩
  | rem + 1, q, bs, hcr, hmac => by
    unfold scanBarriersLoop
    cases p.getSlot q with
    | ja off =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (jumpTargetPc q off)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (jumpTargetPc q off)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | callImm tgt =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set tgt.toNat) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | callSyscall _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (q + 1)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), ih.2.1, ih.2.2⟩
    | callReg _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (bs.set (q + 1)) true hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ hi), fun _ => ih.2.1 rfl, ih.2.2⟩
    | lddw _ _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) (if p.getSlot (q + 1) == .empty then bs else bs.set (q + 2)) hcr hmac
      refine ⟨fun i hi => ih.1 i ?_, ih.2.1, ih.2.2⟩
      split
      · exact hi
      · exact BitSet.test_set_mono _ _ _ hi
    | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) ((bs.set (jumpTargetPc (q + 1) brOff)).set (q + 2)) hcr hmac
      exact ⟨fun i hi => ih.1 i (BitSet.test_set_mono _ _ _ (BitSet.test_set_mono _ _ _ hi)), ih.2.1, ih.2.2⟩
    | macroOp _ _ _ _ _ _ _ _ _ _ =>
      have ih := scanBarriersLoop_mono p rem (q + 1) bs hcr true
      exact ⟨ih.1, ih.2.1, fun _ => ih.2.2 rfl⟩
    | _ =>
      exact scanBarriersLoop_mono p rem (q + 1) bs hcr hmac

private theorem scanBarriersLoop_at (p : PackedIrProg) :
    ∀ rem q (bs : BitSet) hcr hmac pc,
      bs.bytes.size = (p.numSlots + 7) / 8 →
      q ≤ pc → pc < q + rem →
      let res := scanBarriersLoop p rem q bs hcr hmac
      (∀ off, p.getSlot pc = .ja off → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d off i, p.getSlot pc = .jcc64Imm c d off i → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d s off, p.getSlot pc = .jcc64Reg c d s off → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d off i, p.getSlot pc = .jcc32Imm c d off i → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ c d s off, p.getSlot pc = .jcc32Reg c d s off → jumpTargetPc pc off < p.numSlots → res.1.test (jumpTargetPc pc off) = true) ∧
      (∀ tgt, p.getSlot pc = .callImm tgt → tgt.toNat < p.numSlots → res.1.test tgt.toNat = true) ∧
      (∀ h, p.getSlot pc = .callSyscall h → pc + 1 < p.numSlots → res.1.test (pc + 1) = true) ∧
      (∀ r, p.getSlot pc = .callReg r → res.2.1 = true ∧ (pc + 1 < p.numSlots → res.1.test (pc + 1) = true)) ∧
      (∀ d i, p.getSlot pc = .lddw d i → (p.getSlot (pc + 1) == .empty) = false → pc + 2 < p.numSlots → res.1.test (pc + 2) = true) ∧
      (∀ b1 b2 op c d s o i1 i2, p.getSlot pc = .fusedCmpBranch b1 b2 op c d s o i1 i2 →
        (jumpTargetPc (pc + 1) o < p.numSlots → res.1.test (jumpTargetPc (pc + 1) o) = true) ∧
        (pc + 2 < p.numSlots → res.1.test (pc + 2) = true)) ∧
      (∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot pc = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 → res.2.2 = true)
  | 0, _, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, q, bs, hcr, hmac, pc, hsz, h1, h2 => by
    have hin : ∀ x, x < p.numSlots → x / 8 < bs.bytes.size := fun x hx => by rw [hsz]; omega
    by_cases hqp : pc = q
    · subst hqp
      dsimp only; unfold scanBarriersLoop
      have hm := scanBarriersLoop_mono p rem (pc + 1)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro off hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d off i hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d s off hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d off i hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro c d s off hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro tgt hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro h hop hlt; rw [hop]; exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro r hop; rw [hop]
        exact ⟨(hm _ _ _).2.1 rfl, fun hlt => (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))⟩
      · intro d i hop hne hlt; rw [hop]; dsimp only
        rw [ite_eq_right (by rw [hne]; decide)]
        exact (hm _ _ _).1 _ (BitSet.test_set_self _ _ (hin _ hlt))
      · intro b1 b2 op c d s o i1 i2 hop; rw [hop]
        exact ⟨fun hlt => (hm _ _ _).1 _ (BitSet.test_set_mono _ _ _ (BitSet.test_set_self _ _ (hin _ hlt))),
               fun hlt => (hm _ _ _).1 _ (BitSet.test_set_self _ _ (by rw [BitSet.size_set]; exact hin _ hlt))⟩
      · intro k sp ct ca r0 r1 r2 r3 a0 a1 hop; rw [hop]; exact (hm _ _ _).2.2 rfl
    · dsimp only; unfold scanBarriersLoop
      cases p.getSlot q with
      | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
      | callImm _ | callSyscall _ | callReg _ =>
        exact scanBarriersLoop_at p rem (q + 1) _ _ _ pc (by rw [BitSet.size_set]; exact hsz) (by omega) (by omega)
      | lddw _ _ =>
        refine scanBarriersLoop_at p rem (q + 1) _ _ _ pc ?_ (by omega) (by omega)
        split
        · exact hsz
        · rw [BitSet.size_set]; exact hsz
      | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
        exact scanBarriersLoop_at p rem (q + 1) _ _ _ pc (by rw [BitSet.size_set, BitSet.size_set]; exact hsz) (by omega) (by omega)
      | _ =>
        exact scanBarriersLoop_at p rem (q + 1) _ _ _ pc hsz (by omega) (by omega)

private theorem buildBarriers_entry (p : PackedIrProg) (he : p.entryPc < p.numSlots) :
    (buildBarriers p).1.test p.entryPc = true := by
  unfold buildBarriers
  apply (scanBarriersLoop_mono p p.numSlots 0 _ false false).1
  apply BitSet.test_set_self
  rw [BitSet.size_set, BitSet.size_empty]; omega

private theorem aliasCurEnv_of_barrier (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (pc : Nat)
    (h : isEntryBarrier p barr hcr pc = true) :
    aliasCurEnv p barr hcr pc = AliasEnv.empty := by
  unfold aliasCurEnv; simp [h]

private theorem irOpView_eq_empty_of_beq {op : IrOpView} (h : (op == .empty) = true) : op = .empty := by
  cases op <;> first | rfl | cases h

private theorem stackAliasSlotRel_empty_eq {op' op : IrOpView} (h : StackAliasSlotRel op' op) :
    (op' == .empty) = (op == .empty) := by
  cases h <;> rfl

private theorem array_push_get!_lt_sa {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]

private theorem array_push_get!_eq_sa {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem array_pop_get!_sa {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) :
    a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

private theorem decodeAtWithMode_call_rawOpcode_sa (ver : Version) (rawText : ByteArray)
    (pc : Nat) (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver rawText pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    8 * pc < rawText.size ∧
      (rawText.get! (8 * pc) = 0x85 ∨ rawText.get! (8 * pc) = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord rawText pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < rawText.size := by omega
      have hopc : rawText.get! (8 * pc) = w.opc := by
        have hcomm : pc * 8 = 8 * pc := Nat.mul_comm pc 8
        rw [← hw]; dsimp only; rw [hcomm]
      refine ⟨hoff, ?_⟩
      rw [hopc]; dsimp only at hdec
      split at hdec
      all_goals first
        | (left; assumption)
        | (right; assumption)
        | (rcases hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (repeat (first | split at hdec | cases hdec)))
    · cases hr

private theorem stepOpView_ofInsn_cold_step_sa (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (insn : Insn) {st st' : PackedIrState} (hwf : RegsWf st.vm) :
    (stepOpView p sys (IrOpView.ofInsn insn) st true = .cont st' →
      st'.coldMidBlock = !p.isLeader st'.vm.pc ∧
      (st'.vm.frames = st.vm.frames ∨
       (0 < st.vm.frames.size ∧ st'.vm.frames = st.vm.frames.pop) ∨
       (((∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) ∧
        ∃ f, f.returnPc = st.vm.pc + 1 ∧ st'.vm.frames = st.vm.frames.push f))) ∧
    (∀ e sv, stepOpView p sys (IrOpView.ofInsn insn) st true = .contSpan e st' sv → False) := by
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | endian _ _ | lddw _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | ldx _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, Or.inl rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], Or.inl rfl⟩
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inl ⟨tgt, rfl⟩, _, rfl, rfl⟩)⟩
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hfr := (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).2.2
      exact ⟨by simp [PackedIrState.clearWins], Or.inl hfr⟩
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inr ⟨r, rfl⟩, _, rfl, rfl⟩)⟩
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · rename_i hpos
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inl ⟨hpos, rfl⟩)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem stepAliasOp_transfer_sound (p : PackedIrProg) (sys : SyscallHandler)
    (barr : BitSet) (hcr : Bool) (hresEq : buildBarriers p = (barr, hcr, false))
    (pc : Nat) (hpcLt : pc < p.numSlots) (st : PackedIrState) (hpc : st.vm.pc = pc)
    (hwf : RegsWf st.vm) (hcur : (aliasCurEnv p barr hcr pc).Holds st.vm)
    (hni : ∀ t, p.getSlot pc ≠ .callImm t) (hns : ∀ h, p.getSlot pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot pc ≠ .callReg r) (hnx : p.getSlot pc ≠ .exit) :
    (∀ st', stepOpView p sys (p.getSlot pc) { st with coldMidBlock := false } false = .cont st' →
      st'.vm.pc < p.numSlots → (aliasCurEnv p barr hcr st'.vm.pc).Holds st'.vm) ∧
    (∀ e st' sv, stepOpView p sys (p.getSlot pc) { st with coldMidBlock := false } false = .contSpan e st' sv →
      st'.vm.pc < p.numSlots → (aliasCurEnv p barr hcr st'.vm.pc).Holds st'.vm) := by
  have hAt := scanBarriersLoop_at p p.numSlots 0
    (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false pc
    (by simp [BitSet.size_set]) (Nat.zero_le pc) (by omega)
  unfold buildBarriers at hresEq
  rw [hresEq] at hAt; dsimp only at hAt
  let cur := aliasCurEnv p barr hcr pc
  change cur.Holds st.vm at hcur
  have hcur1 : cur.Holds { st.vm with cu := st.vm.cu - 1 } := AliasEnv.holds_of_regs_eq rfl hcur
  have hnext1 : ∀ (outE : AliasEnv) (vm' : VmState),
      (stepAliasOp p.version (!hcr) cur (p.getSlot pc)).2 = (1, outE) →
      outE.Holds vm' →
      (aliasCurEnv p barr hcr (pc + 1)).Holds vm' := by
    intro outE vm' hpair houtH
    unfold aliasCurEnv aliasStateAt
    by_cases hb : isEntryBarrier p barr hcr (pc + 1) = true
    · simp [hb, AliasEnv.holds_empty]
    · have hbF : isEntryBarrier p barr hcr (pc + 1) = false := Bool.eq_false_iff.mpr hb
      simp only [hbF, Bool.false_eq_true, ↓reduceIte]
      change (let (e0, e1) := aliasStateAt p barr hcr pc
              let cur0 := if isEntryBarrier p barr hcr pc then AliasEnv.empty else e0
              let s := stepAliasOp p.version (!hcr) cur0 (p.getSlot pc)
              (nextAliasPair s.2.1 s.2.2 e1).1).Holds vm'
      have hcur0 : (if isEntryBarrier p barr hcr pc then AliasEnv.empty else (aliasStateAt p barr hcr pc).1) = cur := rfl
      dsimp only; rw [hcur0, hpair]; exact houtH
  have hbarrTrue : ∀ (q : Nat) (vm' : VmState), barr.test q = true → (aliasCurEnv p barr hcr q).Holds vm' := by
    intro q vm' hb
    rw [aliasCurEnv_of_barrier p barr hcr q (by unfold isEntryBarrier; simp [hb])]
    exact AliasEnv.holds_empty vm'
  have hkillStep : ∀ (dst : Reg) (val : UInt64),
      (stepAliasOp p.version (!hcr) cur (p.getSlot pc)).2 = (1, cur.kill dst) →
      (aliasCurEnv p barr hcr (pc + 1)).Holds
        ((({ st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false }).setReg dst val (pc + 1)).vm) := by
    intro dst val hpair
    exact hnext1 (cur.kill dst) _ hpair
      (AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst val) rfl
        (AliasEnv.holds_kill dst val hcur1))
  cases hop : p.getSlot pc with
  | empty => exact ⟨fun _ h => by simp [stepOpView] at h, fun _ _ _ h => by simp [stepOpView] at h⟩
  | callImm t => exact absurd hop (hni t)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact absurd (hAt.2.2.2.2.2.2.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 hop) (by decide)
  | fusedCmpBranch b1 b2 op c d s o i1 i2 =>
    refine ⟨fun _ h => ?_, fun e st' sv h hlt' => ?_⟩
    · simp only [stepOpView] at h; split at h; · cases h
      split at h; · cases h
      cases h
    · simp only [stepOpView, IrOpView.slotSpan, hpc] at h
      split at h; · cases h
      split at h; · cases h
      injection h with _ hst' _; subst hst'
      have hfb := hAt.2.2.2.2.2.2.2.2.2.1 b1 b2 op c d s o i1 i2 hop
      dsimp only [PackedIrState.clearWins] at hlt' ⊢
      rw [hpc] at hlt' ⊢
      revert hlt'; split <;> split <;> intro hlt'
      · exact hbarrTrue _ _ (hfb.1 hlt')
      · exact hbarrTrue _ _ (hfb.2 hlt')
      · exact hbarrTrue _ _ (hfb.1 hlt')
      · exact hbarrTrue _ _ (hfb.2 hlt')
  | ja off =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    exact hbarrTrue _ _ (hAt.1 off hop hlt')
  | jcc64Imm c d off i =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.1 c d off i hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | jcc64Reg c d s off =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.2.1 c d s off hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | jcc32Imm c d off i =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.2.2.1 c d off i hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | jcc32Reg c d s off =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, hpc] at h; injection h with h; subst h
    dsimp only at hlt' ⊢; revert hlt'; split <;> intro hlt'
    · exact hbarrTrue _ _ (hAt.2.2.2.2.1 c d s off hop hlt')
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | alu64Reg aop dst src =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    rename_i val hev
    injection h with h; subst h
    cases aop with
    | mov =>
      have hvalEq : val = ({ st.vm with cu := st.vm.cu - 1 }).getReg src := by
        simp only [evalAlu64, Option.some.injEq] at hev; exact hev.symm
      subst hvalEq
      by_cases hd10 : (dst == 10) = true
      · exact hnext1 AliasEnv.empty _ (by simp [stepAliasOp, hop, hd10]) (AliasEnv.holds_empty _)
      · by_cases hs10 : (src == 10) = true
        · have hs10' : src = 10 := beq_iff_eq.mp hs10; subst hs10'
          exact hnext1 (cur.set dst 0) _ (by simp [stepAliasOp, hop, hd10])
            (AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst ({ st.vm with cu := st.vm.cu - 1 }.getReg 10)) rfl
              (AliasEnv.holds_set dst 0 _ hwf (by change _ = _ + sextInt64 0; rw [sextInt64_zero, UInt64.add_zero]; rfl) hcur1))
        · by_cases hm0 : (cur.mask == 0) = true
          · exact hnext1 cur _ (by simp [stepAliasOp, hop, hd10, hs10, hm0]) (by
              intro r d hr; unfold AliasEnv.get? at hr
              rw [beq_iff_eq.mp hm0, AliasEnv.u16_and_zero_left] at hr; simp at hr)
          · cases hg : cur.get? src with
            | none =>
              exact hkillStep dst _ (by simp [stepAliasOp, hop, hd10, hs10, hm0, hg])
            | some d =>
              exact hnext1 (cur.set dst d) _ (by simp [stepAliasOp, hop, hd10, hs10, hm0, hg])
                (AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
                  (AliasEnv.holds_set dst d _ hwf (hcur1 src d hg) hcur1))
    | _ => exact hkillStep dst val (by simp [stepAliasOp, hop])
  | alu64Imm aop dst imm =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    rename_i val hev
    injection h with h; subst h
    cases aop with
    | add =>
      have hvalEq : val = ({ st.vm with cu := st.vm.cu - 1 }).getReg dst + sext32To64 imm := by
        simp only [evalAlu64, Option.some.injEq] at hev; exact hev.symm
      subst hvalEq
      by_cases hd10 : (dst == 10) = true
      · exact hnext1 AliasEnv.empty _ (by simp [stepAliasOp, hop, hd10]) (AliasEnv.holds_empty _)
      · by_cases hm0 : (cur.mask == 0) = true
        · exact hnext1 cur _ (by simp [stepAliasOp, hop, hd10, hm0]) (by
            intro r d hr; unfold AliasEnv.get? at hr
            rw [beq_iff_eq.mp hm0, AliasEnv.u16_and_zero_left] at hr; simp at hr)
        · cases hg : cur.get? dst with
          | none => exact hkillStep dst _ (by simp [stepAliasOp, hop, hd10, hm0, hg])
          | some d =>
            by_cases hrng : (-65536 ≤ d.toInt + imm.toInt && d.toInt + imm.toInt ≤ 65536) = true
            · have hpair : (stepAliasOp p.version (!hcr) cur (p.getSlot pc)).2 =
                  (1, cur.set dst (Int32.ofInt (d.toInt + imm.toInt))) := by
                simp only [hop, stepAliasOp, hd10, hm0, hg, hrng, Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
              have hval : ({ st.vm with cu := st.vm.cu - 1 }).getReg dst + sext32To64 imm =
                  ({ st.vm with cu := st.vm.cu - 1 }).getReg 10 + sextInt64 (Int32.ofInt (d.toInt + imm.toInt)).toInt := by
                rw [hcur1 dst d hg, sext32To64_eq_sextInt64, uint64_add_sextInt64,
                    int32_toInt_ofInt (by omega) (by omega)]
              exact hnext1 _ _ hpair
                (AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
                  (AliasEnv.holds_set dst _ _ hwf hval hcur1))
            · exact hkillStep dst _ (by
                simp only [hop, stepAliasOp, hd10, hm0, hg, hrng, Bool.false_eq_true, ↓reduceIte])
    | sub =>
      by_cases hd10 : (dst == 10) = true
      · exact hnext1 AliasEnv.empty _ (by simp [stepAliasOp, hop, hd10]) (AliasEnv.holds_empty _)
      · by_cases hm0 : (cur.mask == 0) = true
        · exact hnext1 cur _ (by simp [stepAliasOp, hop, hd10, hm0]) (by
            intro r d hr; unfold AliasEnv.get? at hr
            rw [beq_iff_eq.mp hm0, AliasEnv.u16_and_zero_left] at hr; simp at hr)
        · cases hsw : p.version.swapSubImm with
          | false =>
            have hvalEq : val = ({ st.vm with cu := st.vm.cu - 1 }).getReg dst - sext32To64 imm := by
              simp only [evalAlu64, hsw, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
              exact hev.symm
            subst hvalEq
            cases hg : cur.get? dst with
            | none => exact hkillStep dst _ (by simp [stepAliasOp, hop, hd10, hm0, hsw, hg])
            | some d =>
              by_cases hrng : (-65536 ≤ d.toInt - imm.toInt && d.toInt - imm.toInt ≤ 65536) = true
              · have hpair : (stepAliasOp p.version (!hcr) cur (p.getSlot pc)).2 =
                    (1, cur.set dst (Int32.ofInt (d.toInt - imm.toInt))) := by
                  simp only [hop, stepAliasOp, hd10, hm0, hsw, Bool.not_false, hg, hrng, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
                have hval : ({ st.vm with cu := st.vm.cu - 1 }).getReg dst - sext32To64 imm =
                    ({ st.vm with cu := st.vm.cu - 1 }).getReg 10 + sextInt64 (Int32.ofInt (d.toInt - imm.toInt)).toInt := by
                  rw [hcur1 dst d hg, sext32To64_eq_sextInt64, uint64_sub_sextInt64,
                      int32_toInt_ofInt (by omega) (by omega)]
                exact hnext1 _ _ hpair
                  (AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
                    (AliasEnv.holds_set dst _ _ hwf hval hcur1))
              · exact hkillStep dst _ (by
                  simp only [hop, stepAliasOp, hd10, hm0, hsw, Bool.not_false, hg, hrng, Bool.false_eq_true, ↓reduceIte])
          | true =>
            exact hkillStep dst val (by simp [stepAliasOp, hop, hd10, hm0, hsw])
    | _ => exact hkillStep dst val (by simp [stepAliasOp, hop])
  | alu32Imm _ dst _ | alu32Reg _ dst _ | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    injection h with h; subst h
    exact hkillStep dst _ (by simp [stepAliasOp, hop])
  | endian _ dst =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    exact hkillStep dst _ (by simp [stepAliasOp, hop])
  | frameBump _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    exact hnext1 AliasEnv.empty _ (by simp [stepAliasOp, hop]) (AliasEnv.holds_empty _)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp only [stepOpView] at h; split at h <;> cases h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    split at h; · cases h
    injection h with h; subst h
    exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | checkedWindow _ _ _ _ _ =>
    refine ⟨fun st' h _ => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    unfold PackedIrState.setWin; split
    · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
    · split
      · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
      · exact hnext1 cur _ (by simp [stepAliasOp, hop]) hcur1
  | nop _ =>
    refine ⟨fun st' h _ => ?_, fun e st' sv h _ => ?_⟩
    · simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan] at h
      rw [hpc] at h
      split at h; · split at h <;> cases h
      split at h; rotate_left; · cases h
      injection h with h; subst h
      exact hnext1 cur _ (by simp [stepAliasOp, hop]) (AliasEnv.holds_of_regs_eq (vm1 := st.vm) rfl hcur)
    · simp only [stepOpView, stepMacroFixed, stepMacroCond, IrOpView.slotSpan] at h
      rw [hpc] at h
      split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h
      exact hnext1 cur _ (by simp [stepAliasOp, hop]) (AliasEnv.holds_of_regs_eq (vm1 := st.vm) rfl hcur)
  | lddw dst imm64 =>
    refine ⟨fun st' h hlt' => ?_, fun _ _ _ h => by simp [stepOpView] at h⟩
    simp only [stepOpView, IrOpView.slotSpan, hpc] at h
    injection h with h; subst h
    change (aliasCurEnv p barr hcr (pc + 2)).Holds _
    by_cases hb2 : isEntryBarrier p barr hcr (pc + 2) = true
    · rw [aliasCurEnv_of_barrier p barr hcr (pc + 2) hb2]; exact AliasEnv.holds_empty _
    · by_cases hemp1 : (p.getSlot (pc + 1) == .empty) = true
      · have hop1 : p.getSlot (pc + 1) = .empty := irOpView_eq_empty_of_beq hemp1
        have hb2F : isEntryBarrier p barr hcr (pc + 2) = false := Bool.eq_false_iff.mpr hb2
        unfold aliasCurEnv
        simp only [hb2F, Bool.false_eq_true, ↓reduceIte]
        unfold aliasStateAt
        simp only [hop1, stepAliasOp, nextAliasPair]
        have h0ne1 : ((0 : UInt8) == 1) = false := rfl
        have h2eq2 : ((2 : UInt8) == 2) = true := rfl
        rw [h0ne1]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold aliasStateAt
        have hcur0 : (if isEntryBarrier p barr hcr pc then AliasEnv.empty else (aliasStateAt p barr hcr pc).1) = cur := rfl
        rw [hop]; dsimp only [stepAliasOp, nextAliasPair]; rw [hcur0, h2eq2]; simp only [↓reduceIte]
        exact AliasEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst imm64) rfl
          (AliasEnv.holds_kill dst imm64 hcur1)
      · have hemp1F : (p.getSlot (pc + 1) == .empty) = false := Bool.eq_false_iff.mpr hemp1
        exact hbarrTrue (pc + 2) _ (hAt.2.2.2.2.2.2.2.2.1 dst imm64 hop hemp1F hlt')

private theorem stepAliasOp_kind_eq_two (ver : Version) (acs : Bool) (env : AliasEnv) (op : IrOpView)
    (h : (stepAliasOp ver acs env op).2.1 = 2) : ∃ d imm, op = .lddw d imm := by
  cases op with
  | lddw d imm => exact ⟨d, imm, rfl⟩
  | alu64Reg aop _ _ => cases aop <;> unfold stepAliasOp at h <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | alu64Imm aop _ _ => cases aop <;> unfold stepAliasOp at h <;> dsimp only at h <;> (repeat' split at h) <;> cases h
  | callImm _ => unfold stepAliasOp at h; dsimp only at h; split at h <;> cases h
  | _ => unfold stepAliasOp at h; cases h

set_option maxHeartbeats 400000 in
/-- **Operational Semantics Soundness (`runStackAliasFold_sound`):**
    100% lockstep `OutcomeObsEq` (bit-exact `VmState`, registers, memory, PC, CU, and frames)
    across all sBPF versions `v0..v3`, all `SyscallPcWf` handlers, all `fuel`, and all `EntryState`. -/
theorem runStackAliasFold_sound (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState) (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel (runStackAliasFold p) sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
  unfold runStackAliasFold
  by_cases hszB : (p.slots.size == 16 * p.numSlots) = true
  · rw [ite_eq_left hszB]
    have hsz : p.slots.size = 16 * p.numSlots := beq_iff_eq.mp hszB
    cases hbar : buildBarriers p with
    | mk barr rest =>
      rcases rest with ⟨hcr, hmac⟩
      cases hmac with
      | true => exact OutcomeObsEq.refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        generalize hp'Eq : foldStackAliasLoop p barr hcr p.numSlots 0 AliasEnv.empty AliasEnv.empty p = p'
        have hhdr : ProgHeaderEq p' p := by
          rw [← hp'Eq]; exact foldStackAliasLoop_hdr p barr hcr p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
        have hgetP' : ∀ q < p.numSlots,
            p'.getSlot q = ((stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1).getD (p.getSlot q) := fun q hq => by
          rw [← hp'Eq, foldStackAliasLoop_getSlot p barr hcr hsz p.numSlots 0 _ _ p q (by omega) rfl rfl]
          rw [ite_eq_left (by omega)]
        have hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty) := fun q => by
          by_cases hq : q < p.numSlots
          · rw [hgetP' q hq]
            cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr q) (p.getSlot q)).1 with
            | none => rfl
            | some op' =>
              dsimp only [Option.getD]
              rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
                ⟨_, _, _, _, _, hop, _, rfl⟩ | ⟨_, _, _, _, _, hop, _, rfl⟩ | ⟨_, _, _, _, _, hop, _, rfl⟩ <;>
                rw [hop] <;> rfl
          · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
            rw [hhdr.slotsSz_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hAtAll : ∀ q < p.numSlots,
            (∀ tgt, p.getSlot q = .callImm tgt → tgt.toNat < p.numSlots → barr.test tgt.toNat = true) ∧
            (∀ h, p.getSlot q = .callSyscall h → q + 1 < p.numSlots → barr.test (q + 1) = true) ∧
            (∀ r, p.getSlot q = .callReg r → hcr = true ∧ (q + 1 < p.numSlots → barr.test (q + 1) = true)) ∧
            (∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := fun q hq => by
          have hA := scanBarriersLoop_at p p.numSlots 0
            (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false q
            (by simp [BitSet.size_set]) (Nat.zero_le q) (by omega)
          have hbar' := hbar; unfold buildBarriers at hbar'
          rw [hbar'] at hA; dsimp only at hA
          exact ⟨hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1,
                 fun k sp ct ca r0 r1 r2 r3 a0 a1 hop => absurd (hA.2.2.2.2.2.2.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 hop) (by decide)⟩
        let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
          st1 = st2 ∧
          RegsWf st2.vm ∧
          (st2.coldMidBlock = false → st2.vm.pc < p.numSlots →
            (aliasCurEnv p barr hcr st2.vm.pc).Holds st2.vm) ∧
          (st2.coldMidBlock = true → hcr = true) ∧
          (∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots →
            (aliasCurEnv p barr hcr st2.vm.frames[i]!.returnPc).HoldsSaved st2.vm.frames[i]!)
        apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
        · intro st st2 ⟨hstEq, hregs, hholds, hcrImp, hframes⟩
          subst hstEq
          unfold stepPackedIr
          rw [hhdr.numSlots_eq, hhdr.isLeader_eq, hemp, hhdr.version_eq, hhdr.rawText_eq]
          split; · exact ⟨rfl, rfl⟩
          split; · exact ⟨rfl, rfl⟩
          rename_i hcu hpcGe
          have hpcLt : st.vm.pc < p.numSlots := by omega
          split
          · rename_i hcoldCond
            have hcoldT : st.coldMidBlock = true := (Bool.and_eq_true _ _ |>.mp hcoldCond).1
            have hcrT : hcr = true := hcrImp hcoldT
            split; · exact ⟨rfl, rfl⟩
            cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
            | error _ => exact ⟨rfl, rfl⟩
            | ok insn =>
              have hcongr : stepOpView p' sys (IrOpView.ofInsn insn) st true =
                  stepOpView p sys (IrOpView.ofInsn insn) st true :=
                stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true hhdr hemp
                  (fun ⟨_, _, _, _, _, _, _, _, _, _, hmac⟩ => by cases insn <;> cases hmac)
              dsimp only; rw [hcongr]
              cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                exact False.elim ((stepOpView_ofInsn_cold_step_sa p sys hsys insn hregs).2 e sv hres)
              | cont st' =>
                obtain ⟨hcold', hfrCase⟩ := (stepOpView_ofInsn_cold_step_sa p sys hsys insn hregs).1 hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) true hregs).1 hres
                refine ⟨rfl, hreg', fun hcF _ => ?_, fun _ => hcrT, fun i hi hretLt => ?_⟩
                · have hlead : p.isLeader st'.vm.pc = true := by
                    rw [hcF] at hcold'
                    cases hl : p.isLeader st'.vm.pc
                    · rw [hl] at hcold'; cases hcold'
                    · rfl
                  rw [aliasCurEnv_of_barrier p barr hcr st'.vm.pc (by unfold isEntryBarrier; simp [hcrT, hlead])]
                  exact AliasEnv.holds_empty _
                · rcases hfrCase with hfeq | ⟨_, hfpop⟩ | ⟨hcall, fr, hfret, hfpush⟩
                  · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                  · rw [hfpop, Array.size_pop] at hi
                    rw [hfpop, array_pop_get!_sa _ i hi] at hretLt ⊢
                    exact hframes i (by omega) hretLt
                  · rw [hfpush, Array.size_push] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · rw [hfpush, array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      rw [hfpush, array_push_get!_eq_sa, hfret] at hretLt ⊢
                      have hraw := decodeAtWithMode_call_rawOpcode_sa p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                      have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                        unfold rawTextIsCallOpcode
                        simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; exact hraw.2
                      have hbarrRet : isEntryBarrier p barr hcr (st.vm.pc + 1) = true := by
                        unfold isEntryBarrier
                        simp [hcrT, hrawB]
                      rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) hbarrRet]
                      exact AliasEnv.holdsSaved_empty _
          · rename_i hnotCold
            let st0 : PackedIrState := { st with coldMidBlock := false }
            have hholds0 : (aliasCurEnv p barr hcr st.vm.pc).Holds st.vm := by
              cases hc : st.coldMidBlock with
              | false => exact hholds hc hpcLt
              | true =>
                have hlead : p.isLeader st.vm.pc = true := by
                  cases hl : p.isLeader st.vm.pc
                  · exfalso; apply hnotCold; simp [hc, hl]
                  · rfl
                rw [aliasCurEnv_of_barrier p barr hcr st.vm.pc (by unfold isEntryBarrier; simp [hcrImp hc, hlead])]
                exact AliasEnv.holds_empty _
            have hstepEq : stepOpView p' sys (p'.getSlot st.vm.pc) st0 false =
                stepOpView p sys (p.getSlot st.vm.pc) st0 false := by
              rw [hgetP' st.vm.pc hpcLt]
              cases hs : (stepAliasOp p.version (!hcr) (aliasCurEnv p barr hcr st.vm.pc) (p.getSlot st.vm.pc)).1 with
              | none =>
                exact stepOpView_congr_prog p' p sys (p.getSlot st.vm.pc) st0 false hhdr hemp
                  (fun ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, hm⟩ =>
                    absurd hm ((hAtAll st.vm.pc hpcLt).2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1))
              | some op' =>
                dsimp only [Option.getD]
                rcases (stepAliasOp_rewrite_spec _ _ _ _ _ hs).2 with
                  ⟨w, dst, base, off, off', hop, hfb, rfl⟩ |
                  ⟨w, base, src, off, off', hop, hfb, rfl⟩ |
                  ⟨w, base, off, imm, off', hop, hfb, rfl⟩
                · obtain ⟨d, hg, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg 10 + sextInt64 (Int16.ofInt (d.toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg 10 + _
                    rw [hholds0 base d hg, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
                · obtain ⟨d, hg, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg 10 + sextInt64 (Int16.ofInt (d.toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg 10 + _
                    rw [hholds0 base d hg, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
                · obtain ⟨d, hg, hlo, hhi, rfl⟩ := foldBaseOff_spec hfb
                  have haddr : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg base + sextInt64 off.toInt =
                      ({ st0.vm with cu := st0.vm.cu - 1 }).getReg 10 + sextInt64 (Int16.ofInt (d.toInt + off.toInt)).toInt := by
                    change st.vm.getReg base + _ = st.vm.getReg 10 + _
                    rw [hholds0 base d hg, stackAlias_addr_eq _ _ _ hlo hhi]
                  rw [hop]; simp only [stepOpView, hhdr.cfg_eq, hhdr.isLeader_eq, IrOpView.slotSpan, haddr]
            change StepOutcomeRel R (stepOpView p' sys (p'.getSlot st.vm.pc) st0 false)
              (stepOpView p sys (p.getSlot st.vm.pc) st0 false)
            rw [hstepEq]
            have hAtPc := hAtAll st.vm.pc hpcLt
            cases hop : p.getSlot st.vm.pc with
            | callImm tgt =>
              cases hres : stepOpView p sys (.callImm tgt) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ =>
                simp only [stepOpView] at hres; split at hres; · cases hres
                split at hres; · cases hres
                cases hres
              | cont st' =>
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                split at hres; · cases hres
                split at hres; · cases hres
                injection hres with hst'; subst hst'
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hregs, fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  rw [aliasCurEnv_of_barrier p barr hcr tgt.toNat (by unfold isEntryBarrier; simp [hAtPc.1 tgt hop hlt'])]
                  exact AliasEnv.holds_empty _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_push] at hi
                  by_cases hilt : i < st.vm.frames.size
                  · rw [array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢; exact hframes i hilt hretLt
                  · have hieq : i = st.vm.frames.size := by omega
                    subst hieq
                    rw [array_push_get!_eq_sa] at hretLt ⊢
                    dsimp only
                    by_cases hb1 : isEntryBarrier p barr hcr (st.vm.pc + 1) = true
                    · rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) hb1]
                      exact AliasEnv.holdsSaved_empty _
                    · have hb1F : isEntryBarrier p barr hcr (st.vm.pc + 1) = false := Bool.eq_false_iff.mpr hb1
                      unfold aliasCurEnv aliasStateAt
                      simp only [hb1F, Bool.false_eq_true, ↓reduceIte]
                      change (let (e0, e1) := aliasStateAt p barr hcr st.vm.pc
                              let cur0 := if isEntryBarrier p barr hcr st.vm.pc then AliasEnv.empty else e0
                              let s := stepAliasOp p.version (!hcr) cur0 (p.getSlot st.vm.pc)
                              (nextAliasPair s.2.1 s.2.2 e1).1).HoldsSaved _
                      have hcur0 : (if isEntryBarrier p barr hcr st.vm.pc then AliasEnv.empty else (aliasStateAt p barr hcr st.vm.pc).1) =
                          aliasCurEnv p barr hcr st.vm.pc := rfl
                      dsimp only; rw [hcur0, hop]
                      cases hcr with
                      | false =>
                        dsimp only [stepAliasOp, nextAliasPair, Bool.not_false, ↓reduceIte]
                        exact AliasEnv.holdsSaved_killCallerSaved hholds0 (st.vm.pc + 1)
                      | true =>
                        -- When `hcr = true`, `stepAliasOp` returns `kind = 0`, so `nextE0 = e1`!
                        -- `e1` is non-empty ONLY if `pc - 1` was `.lddw`, in which case `p.getSlot pc = .callImm ≠ .empty`
                        -- forced `scanBarriersLoop` to set `barr.test (pc + 1) = true`, contradicting `hb1`!
                        dsimp only [stepAliasOp, nextAliasPair, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        cases hpc0 : st.vm.pc with
                        | zero => exact AliasEnv.holdsSaved_empty _
                        | succ prev =>
                          unfold aliasStateAt; dsimp only [nextAliasPair]
                          by_cases hk2 :
                              ((stepAliasOp p.version (!true)
                                (if isEntryBarrier p barr true prev then AliasEnv.empty
                                 else (aliasStateAt p barr true prev).1)
                                (p.getSlot prev)).2.1 == 2) = true
                          · exfalso
                            obtain ⟨d, imm64, hopPrev⟩ := stepAliasOp_kind_eq_two _ _ _ _ (beq_iff_eq.mp hk2)
                            have hAtPrev := scanBarriersLoop_at p p.numSlots 0
                              (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false prev
                              (by simp [BitSet.size_set]) (Nat.zero_le prev) (by omega)
                            have hbar' := hbar; unfold buildBarriers at hbar'
                            rw [hbar'] at hAtPrev; dsimp only at hAtPrev
                            have hneE : (p.getSlot (prev + 1) == .empty) = false := by rw [← hpc0, hop]; rfl
                            have hbPrev : barr.test (prev + 2) = true := hAtPrev.2.2.2.2.2.2.2.2.1 d imm64 hopPrev hneE (by rw [hpc0] at hretLt; omega)
                            have hbT : isEntryBarrier p barr true (st.vm.pc + 1) = true := by
                              unfold isEntryBarrier; rw [hpc0, show prev + 1 + 1 = prev + 2 by omega, hbPrev]; rfl
                            exact hb1 hbT
                          · rw [ite_eq_right hk2]; exact AliasEnv.holdsSaved_empty _
            | callSyscall hash =>
              cases hres : stepOpView p sys (.callSyscall hash) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ => simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
                | halt _ _ => rw [hs] at hres; cases hres
                | cont vm' =>
                  rw [hs] at hres; injection hres with hst'; subst hst'
                  obtain ⟨hwf', hpc', hfr'⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                  refine ⟨rfl, hwf', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                  · dsimp only [PackedIrState.clearWins] at hlt' ⊢; rw [hpc'] at hlt' ⊢
                    rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) (by unfold isEntryBarrier; simp [hAtPc.2.1 hash hop hlt'])]
                    exact AliasEnv.holds_empty _
                  · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢; rw [hfr'] at hi hretLt ⊢
                    exact hframes i hi hretLt
            | callReg r =>
              cases hres : stepOpView p sys (.callReg r) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ =>
                simp only [stepOpView] at hres; split at hres; · cases hres
                split at hres; · cases hres
                split at hres; · cases hres
                cases hres
              | cont st' =>
                obtain ⟨hcrT, hbarrNext⟩ := hAtPc.2.2.1 r hop
                simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
                split at hres; · cases hres
                split at hres; · cases hres
                split at hres; · cases hres
                injection hres with hst'; subst hst'
                refine ⟨rfl, setReg_preserves_regsWf _ _ _ hregs, fun hcF _ => ?_, fun _ => hcrT, fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hcF ⊢
                  let tgt := (({ st.vm with cu := st.vm.cu - 1 }).getReg r - p.cfg.textVaddr).toNat / 8
                  have hlead : p.isLeader tgt = true := by
                    cases hl : p.isLeader tgt
                    · rw [hl] at hcF; cases hcF
                    · rfl
                  rw [aliasCurEnv_of_barrier p barr hcr tgt (by unfold isEntryBarrier; simp [hcrT, hlead])]
                  exact AliasEnv.holds_empty _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_push] at hi
                  by_cases hilt : i < st.vm.frames.size
                  · rw [array_push_get!_lt_sa _ _ i hilt] at hretLt ⊢; exact hframes i hilt hretLt
                  · have hieq : i = st.vm.frames.size := by omega
                    subst hieq
                    rw [array_push_get!_eq_sa] at hretLt ⊢
                    rw [aliasCurEnv_of_barrier p barr hcr (st.vm.pc + 1) (by unfold isEntryBarrier; simp [hbarrNext hretLt])]
                    exact AliasEnv.holdsSaved_empty _
            | exit =>
              cases hres : stepOpView p sys .exit st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan _ _ _ => simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                simp only [stepOpView] at hres; dsimp only [st0] at hres
                split at hres; rotate_left; · cases hres
                rename_i hpos
                injection hres with hst'; subst hst'
                have hwf' : RegsWf
                    ((((({ st.vm with cu := st.vm.cu - 1 }.setReg 6 st.vm.frames.back!.savedR6).setReg 7 st.vm.frames.back!.savedR7).setReg 8 st.vm.frames.back!.savedR8).setReg 9 st.vm.frames.back!.savedR9).setReg 10 st.vm.frames.back!.savedR10) :=
                  setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
                    (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hregs))))
                refine ⟨rfl, hwf', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  have hback : st.vm.frames.back! = st.vm.frames[st.vm.frames.size - 1]! := by simp [Array.back!]
                  have hfrS := hframes (st.vm.frames.size - 1) (by omega) (by rw [← hback]; exact hlt')
                  rw [← hback] at hfrS
                  exact AliasEnv.holds_of_holdsSaved hregs hfrS st.vm.frames.back!.returnPc st.vm.frames.pop
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_pop] at hi
                  rw [array_pop_get!_sa _ i hi] at hretLt ⊢
                  exact hframes i (by omega) hretLt
            | _ =>
              have hni : ∀ t, p.getSlot st.vm.pc ≠ .callImm t := fun _ h => by rw [hop] at h; cases h
              have hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h := fun _ h => by rw [hop] at h; cases h
              have hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r := fun _ h => by rw [hop] at h; cases h
              have hnx : p.getSlot st.vm.pc ≠ .exit := fun h => by rw [hop] at h; cases h
              have htr := stepAliasOp_transfer_sound p sys barr hcr hbar st.vm.pc hpcLt st rfl hregs hholds0 hni hns hnr hnx
              rw [← hop]
              cases hres : stepOpView p sys (p.getSlot st.vm.pc) st0 false with
              | halt _ _ => exact ⟨rfl, rfl⟩
              | haltSpan _ _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | cont st' =>
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).1 hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) false (st := st0) hregs).1 hres
                exact ⟨rfl, hreg', fun _ hlt' => htr.1 st' hres hlt', fun hc => absurd hfc.1 (by rw [hc]; decide),
                       fun i hi hret => by rw [hfc.2] at hi hret ⊢; exact hframes i hi hret⟩
              | contSpan e st' sv =>
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).2 e sv hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) false (st := st0) hregs).2 e sv hres
                exact ⟨rfl, ⟨rfl, hreg', fun _ hlt' => htr.2 e st' sv hres hlt', fun hc => absurd hfc.1 (by rw [hc]; decide),
                       fun i hi hret => by rw [hfc.2] at hi hret ⊢; exact hframes i hi hret⟩, fun _ => rfl⟩
        · refine ⟨rfl, hentry.regsWf, fun _ hlt => ?_, fun h => (by cases h), fun i hi => by (rw [hentry.frames] at hi; simp at hi)⟩
          rw [hentry.pc] at hlt ⊢
          have hbe : barr.test p.entryPc = true := by
            have hb := buildBarriers_entry p hlt; rw [hbar] at hb; exact hb
          rw [aliasCurEnv_of_barrier p barr hcr p.entryPc (by unfold isEntryBarrier; simp [hbe])]
          exact AliasEnv.holds_empty vm
  · rw [ite_eq_right hszB]; exact OutcomeObsEq.refl _

/-! ## 6. `VerifiedPackedPass` Packaging & Preservation Corollaries -/

/-- **Verified `O(N)` `r10` Stack-Alias Folding Pass (`stackAliasFoldPass`):** -/
def stackAliasFoldPass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "stackAliasFold"
  run        := runStackAliasFold
  entryPc_eq := fun p => (runStackAliasFold_hdr p).entryPc_eq
  wf         := fun p hwf => (runStackAliasFold_hdr p).wf hwf
  sound      := runStackAliasFold_sound

theorem stackAliasFoldPass_hdr (p : PackedIrProg) :
    ProgHeaderEq (stackAliasFoldPass.run p) p :=
  runStackAliasFold_hdr p

theorem stackAliasFoldPass_numSlots_eq (p : PackedIrProg) :
    (stackAliasFoldPass.run p).numSlots = p.numSlots :=
  (stackAliasFoldPass_hdr p).numSlots_eq

theorem stackAliasFoldPass_slotRel (p : PackedIrProg) (q : Nat) :
    StackAliasSlotRel ((stackAliasFoldPass.run p).getSlot q) (p.getSlot q) :=
  runStackAliasFold_slotRel p q

theorem stackAliasFoldPass_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (stackAliasFoldPass.run p) := by
  have hhdr := stackAliasFoldPass_hdr p
  intro pc hpc
  rw [hhdr.version_eq, hhdr.numSlots_eq]
  have hpc0 : pc < p.numSlots := hhdr.numSlots_eq ▸ hpc
  have hok := h pc hpc0
  have hrel := stackAliasFoldPass_slotRel p pc
  generalize hop' : (stackAliasFoldPass.run p).getSlot pc = op' at hrel ⊢
  generalize hop0 : p.getSlot pc = op0 at hrel hok
  cases hrel with
  | refl => exact hok
  | ldx _ _ _ _ _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨hok.1, by decide⟩
  | stx _ _ _ _ _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨by decide, hok.2⟩
  | stImm _ _ _ _ _ =>
    simp only [IrOpView.operandOk] at hok ⊢; decide

theorem stackAliasFoldPass_frameOps (p : PackedIrProg) (q : Nat)
    (h : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((stackAliasFoldPass.run p).getSlot q) := by
  have hrel := stackAliasFoldPass_slotRel p q
  generalize (stackAliasFoldPass.run p).getSlot q = op' at hrel ⊢
  generalize hop0 : p.getSlot q = op0 at hrel h
  cases hrel with
  | refl => exact h
  | ldx _ _ _ _ _ | stx _ _ _ _ _ | stImm _ _ _ _ _ => trivial

theorem stackAliasFoldPass_fresh (p : PackedIrProg) (h : Fresh p) :
    Fresh (stackAliasFoldPass.run p) := by
  intro q hq
  have hq0 : q < p.numSlots := (stackAliasFoldPass_numSlots_eq p) ▸ hq
  have hrel := stackAliasFoldPass_slotRel p q
  generalize (stackAliasFoldPass.run p).getSlot q = op' at hrel ⊢
  generalize hop0 : p.getSlot q = op0 at hrel
  cases hrel with
  | refl => rw [← hop0]; exact h q hq0
  | ldx _ _ _ _ _ | stx _ _ _ _ _ | stImm _ _ _ _ _ => exact ⟨rfl, rfl⟩

/-- When `runStackAliasFoldWithBarriers p` reports `hasMacro = false`, the returned barrier bitset
    marks `entryPc` and every direct jump/branch/call target of the folded output, and the output
    contains no `.macroOp` slots. -/
theorem runStackAliasFoldWithBarriers_barriers (p : PackedIrProg)
    (hnoM : (runStackAliasFoldWithBarriers p).2.2 = false) :
    let p1 := (runStackAliasFoldWithBarriers p).1
    let barr := (runStackAliasFoldWithBarriers p).2.1
    (p1.entryPc < p1.numSlots → barr.test p1.entryPc = true) ∧
    ∀ q < p1.numSlots,
      (∀ k sp ct ca r0 r1 r2 r3 a0 a1, p1.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) ∧
      (∀ off, p1.getSlot q = .ja off → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
      (∀ c d off i, p1.getSlot q = .jcc64Imm c d off i → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
      (∀ c d s off, p1.getSlot q = .jcc64Reg c d s off → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
      (∀ c d off i, p1.getSlot q = .jcc32Imm c d off i → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
      (∀ c d s off, p1.getSlot q = .jcc32Reg c d s off → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
      (∀ tgt, p1.getSlot q = .callImm tgt → tgt.toNat < p1.numSlots → barr.test tgt.toNat = true) ∧
      (∀ b1 b2 op c d s o i1 i2, p1.getSlot q = .fusedCmpBranch b1 b2 op c d s o i1 i2 →
        (jumpTargetPc (q + 1) o < p1.numSlots → barr.test (jumpTargetPc (q + 1) o) = true) ∧
        (q + 2 < p1.numSlots → barr.test (q + 2) = true)) := by
  have hfst := runStackAliasFoldWithBarriers_fst p
  have hhdr : ProgHeaderEq (runStackAliasFoldWithBarriers p).1 p := hfst ▸ runStackAliasFold_hdr p
  have hslot : ∀ q, StackAliasSlotRel ((runStackAliasFoldWithBarriers p).1.getSlot q) (p.getSlot q) :=
    fun q => hfst ▸ runStackAliasFold_slotRel p q
  unfold runStackAliasFoldWithBarriers at hnoM ⊢
  split at hnoM
  · rename_i hszB
    rw [ite_eq_left hszB]
    cases hbar : buildBarriers p with
    | mk barr rest =>
      rcases rest with ⟨hcr, hmac⟩
      rw [hbar] at hnoM
      cases hmac with
      | true => simp at hnoM
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hbarEq : (runStackAliasFoldWithBarriers p).2.1 = barr := by
          unfold runStackAliasFoldWithBarriers; rw [ite_eq_left hszB, hbar]; rfl
        have h1Eq : (runStackAliasFoldWithBarriers p).1 = foldStackAliasLoop p barr hcr p.numSlots 0 AliasEnv.empty AliasEnv.empty p := by
          unfold runStackAliasFoldWithBarriers; rw [ite_eq_left hszB, hbar]; rfl
        rw [← h1Eq]
        have hent : p.entryPc < p.numSlots → barr.test p.entryPc = true := fun hlt => by
          have hb := buildBarriers_entry p hlt; rw [hbar] at hb; exact hb
        refine ⟨fun hlt => by rw [hhdr.entryPc_eq, hhdr.numSlots_eq] at hlt; rw [hhdr.entryPc_eq]; exact hent hlt,
                fun q hq => ?_⟩
        rw [hhdr.numSlots_eq] at hq
        have hA := scanBarriersLoop_at p p.numSlots 0
          (((BitSet.empty p.numSlots).set 0).set p.entryPc) false false q
          (by simp [BitSet.size_set]) (Nat.zero_le q) (by omega)
        have hbar' := hbar; unfold buildBarriers at hbar'
        rw [hbar'] at hA; dsimp only at hA
        have hkeep : ∀ op, (match op with | .ldx .. | .stx .. | .stImm .. => False | _ => True) →
            (runStackAliasFoldWithBarriers p).1.getSlot q = op → p.getSlot q = op := fun op hok he => by
          have hr := hslot q
          rw [he] at hr
          generalize hpq : p.getSlot q = op0 at hr
          cases hr with
          | refl => rfl
          | ldx _ _ _ _ _ | stx _ _ _ _ _ | stImm _ _ _ _ _ => exact False.elim hok
        rw [hhdr.numSlots_eq]
        exact ⟨fun k sp ct ca r0 r1 r2 r3 a0 a1 hop =>
            absurd (hA.2.2.2.2.2.2.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 (hkeep _ trivial hop)) (by decide),
          fun off hop => hA.1 off (hkeep _ trivial hop),
          fun c d off i hop => hA.2.1 c d off i (hkeep _ trivial hop),
          fun c d s off hop => hA.2.2.1 c d s off (hkeep _ trivial hop),
          fun c d off i hop => hA.2.2.2.1 c d off i (hkeep _ trivial hop),
          fun c d s off hop => hA.2.2.2.2.1 c d s off (hkeep _ trivial hop),
          fun tgt hop => hA.2.2.2.2.2.1 tgt (hkeep _ trivial hop),
          fun b1 b2 op c d s o i1 i2 hop => hA.2.2.2.2.2.2.2.2.2.1 b1 b2 op c d s o i1 i2 (hkeep _ trivial hop)⟩
  · cases hnoM

#trjitt_verify_axioms runStackAliasFoldWithBarriers_barriers

/-! ## 7. Concrete Kernel-Checked Non-Vacuity Witness -/

private def mkAliasWitnessProg (ver : Version) (ops : List IrOpView) (leadPcs : List Nat := [0]) : PackedIrProg :=
  let n := ops.length
  let base : PackedIrProg := {
    version  := ver
    cfg      := .forVersion ver
    entryPc  := 0
    numSlots := n
    slots    := zeroByteArray (16 * n)
    leaders  := leadPcs.foldl (fun bs pc => bs.set pc) ((BitSet.empty n).set 0)
    rawText  := zeroByteArray (8 * n)
  }
  (ops.zipIdx).foldl (fun acc (op, pc) => acc.setSlot pc op) base

/-- Concrete witness exercising:
    1. `r1 = r10; r1 += -96; r0 = *(u64 *)(r1 + 8)` → `r0 = *(u64 *)(r10 - 88)`
    2. `r2 = r1; *(u32 *)(r2 + 4) = 7` → `*(u32 *)(r10 - 92) = 7`
    3. `r6 = r10; r6 -= 64; callImm 9; *(u64 *)(r6 + 16) = r0` → `r6` survives `.callImm` and folds to `*(u64 *)(r10 - 48) = r0`! -/
private def witnessStackAliasProg : PackedIrProg :=
  mkAliasWitnessProg .v0 [
    .alu64Reg .mov 1 10,       -- pc 0: r1 = r10 + 0
    .alu64Imm .add 1 (-96),    -- pc 1: r1 = r10 - 96
    .ldx .b8 0 1 8,            -- pc 2: r0 = *(u64 *)(r1 + 8)   ==> *(u64 *)(r10 - 88)
    .alu64Reg .mov 2 1,        -- pc 3: r2 = r10 - 96
    .stImm .b4 2 4 7,          -- pc 4: *(u32 *)(r2 + 4) = 7    ==> *(u32 *)(r10 - 92) = 7
    .alu64Reg .mov 6 10,       -- pc 5: r6 = r10 + 0
    .alu64Imm .sub 6 64,       -- pc 6: r6 = r10 - 64 (v0: dst - imm)
    .callImm 10,               -- pc 7: clobbers r0..r5, preserves r6..r9
    .stx .b8 6 0 16,           -- pc 8: *(u64 *)(r6 + 16) = r0  ==> *(u64 *)(r10 - 48) = r0
    .exit,                     -- pc 9
    .alu64Imm .add 0 1,        -- pc 10: leaf helper
    .exit                      -- pc 11
  ] [0, 8, 10]

set_option maxRecDepth 8192 in
theorem witness_stackAliasFold_fires :
    (stackAliasFoldPass.run witnessStackAliasProg).getSlot 2 = .ldx .b8 0 10 (-88) ∧
    (stackAliasFoldPass.run witnessStackAliasProg).getSlot 4 = .stImm .b4 10 (-92) 7 ∧
    (stackAliasFoldPass.run witnessStackAliasProg).getSlot 8 = .stx .b8 10 0 (-48) := by
  decide

/-! ## 8. Axiom-Purity Gates (`[propext, Classical.choice, Quot.sound]` Only) -/

#trjitt_verify_axioms stackAlias_addr_eq
#trjitt_verify_axioms runStackAliasFold_hdr
#trjitt_verify_axioms runStackAliasFold_slotRel
#trjitt_verify_axioms runStackAliasFold_sound
#trjitt_verify_axioms stackAliasFoldPass
#trjitt_verify_axioms stackAliasFoldPass_hdr
#trjitt_verify_axioms stackAliasFoldPass_numSlots_eq
#trjitt_verify_axioms stackAliasFoldPass_slotRel
#trjitt_verify_axioms stackAliasFoldPass_operandWf
#trjitt_verify_axioms stackAliasFoldPass_frameOps
#trjitt_verify_axioms stackAliasFoldPass_fresh
#trjitt_verify_axioms witness_stackAliasFold_fires

end Trjitt.Ir.StackAliasFold
