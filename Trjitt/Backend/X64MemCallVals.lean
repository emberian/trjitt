-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCall
import Trjitt.Backend.X64MemServe
import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.OpHeads

/-!
# Intra-Block Operand Soundness & Multi-Step Wrapper Semantics (`Trjitt.Backend.X64MemCallVals`)

Pure-IR (`PackedSem`) soundness layer for `X64MemCall`:
1. **`ValsHold`**: proves `X64MemCall.valuesAt ir start pc` soundly tracks constants and
   caller-frame offsets across every straight-line block slot (`after_sound`, `valsHold_step`),
   establishing:
   - `sideOf_frame_bounds`: `.frame` operands lie inside the writable guest stack (`FramePos`).
   - `disjoint_sound` gives disjoint byte ranges when the operand facts hold and
     each region slice stays within its 32-bit offset space (`hin1`, `hin2`).
2. `wrapper_copy_goes`, `wrapper_set_goes` and `wrapper_cmp_goes` give the guest
   path back to `pc + 1` for the specified successful handler answer. Wrapper shape,
   stack and depth conditions and funding are also required. Comparison additionally
   needs the result-slot store and load. The respective debits are 15, 16 and 19 units.
-/

namespace Trjitt.Backend.X64MemCall
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.SvmSyscalls
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Reach
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.X64OpSimCall (AnswersMem guestFrame calledVm)
open Trjitt.Backend.X64BlockRun (Took GPath)
open Trjitt.Backend.X64MemRoutine (answer)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## 0. Tiny Width / Arithmetic Helpers -/

private theorem toUInt8_toNat_lt {k : Nat} (hk : k < 256) : k.toUInt8.toNat = k := by
  show (BitVec.ofNat 8 k).toNat = k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem toUInt16_toNat_lt {k : Nat} (hk : k < 65536) : k.toUInt16.toNat = k := by
  show (BitVec.ofNat 16 k).toNat = k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem int64_sub_sub (x a b c : Int64) (h : a + b = c) : (x - a) - b = x - c := by
  subst h
  cases x; cases a; cases b
  exact congrArg Int64.ofBitVec (BitVec.sub_sub _ _ _)

private theorem step_at {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {pc : Nat} {op : IrOpView}
    (hpc_eq : st.vm.pc = pc) (hcu : ¬ st.vm.cu ≤ 0) (hpc : pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot pc = op) : stepPackedIr ir sys st = stepOpView ir sys op st false := by
  have h := stepPackedIr_hot (ir := ir) (sys := sys) (st := st) hcu (hpc_eq ▸ hpc) hcold (hpc_eq ▸ hop)
  have hst : ({ vm := st.vm, win0 := st.win0, win1 := st.win1, coldMidBlock := false } : PackedIrState) = st := by
    cases st; simp_all
  rwa [hst] at h

/-! ## 1. `Val.Holds`, `ValsAgree`, & `ValsHold` -/

/-- Semantics of an abstract register value against the concrete `r10` and register contents. -/
def Val.Holds (r10 v : UInt64) : Val → Prop
  | .none => True
  | .const c => v = c
  | .frame o => v = r10 + sextInt64 o

/-- Every register `r0..r10` agrees with `vs : Array Val`. -/
def ValsAgree (vs : Array Val) (vm : VmState) : Prop :=
  vs.size = 11 ∧ ∀ r : Fin 11, (vs[r.val]!).Holds (vm.getReg 10) (vm.getReg r.val.toUInt8)

/-- Initial clean abstract state (`r10 = .frame 0`, all others `.none`). -/
def cleanVals : Array Val := (Array.replicate 11 Val.none).set! 10 (.frame 0)

theorem cleanVals_size : cleanVals.size = 11 := by decide

theorem valsAgree_blank (vm : VmState) : ValsAgree (Array.replicate 11 Val.none) vm := by
  refine ⟨by decide, fun r => ?_⟩
  rw [getElem!_pos (Array.replicate 11 Val.none) r.val (by simp [r.isLt]), Array.getElem_replicate]
  trivial

theorem valsAgree_clean (vm : VmState) : ValsAgree cleanVals vm := by
  refine ⟨cleanVals_size, fun r => ?_⟩
  rcases r with ⟨r, hr⟩
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (simp [cleanVals, Val.Holds]; done)
    | (simp [cleanVals, Val.Holds]; decide)

/-- `valuesAt` agrees with `vm` at `pc` inside the block starting at `start`. -/
def ValsHold (ir : PackedIrProg) (start pc : Nat) (vm : VmState) : Prop :=
  ValsAgree (valuesAt ir start pc) vm

theorem valuesAt_self (ir : PackedIrProg) (start : Nat) :
    valuesAt ir start start = cleanVals := by
  unfold valuesAt cleanVals
  simp [valuesAt.go]

theorem valsHold_start (ir : PackedIrProg) (start : Nat) (vm : VmState) :
    ValsHold ir start start vm := by
  unfold ValsHold
  rw [valuesAt_self]
  exact valsAgree_clean vm

private theorem valuesAt_go_fuel (ir : PackedIrProg) (pc : Nat) (cl : Array Val) :
    ∀ (d f1 f2 q : Nat) (vs : Array Val), pc - q ≤ d → d < f1 → d < f2 →
      valuesAt.go ir pc cl f1 q vs = valuesAt.go ir pc cl f2 q vs
  | 0, f1 + 1, f2 + 1, q, vs, hd, _, _ => by
    unfold valuesAt.go
    by_cases he : q = pc
    · subst he; simp
    · have hgt : q > pc := by omega
      simp [he, hgt]
  | d + 1, f1 + 1, f2 + 1, q, vs, hd, h1, h2 => by
    unfold valuesAt.go
    by_cases he : q = pc
    · subst he; simp
    · by_cases hgt : q > pc
      · simp [he, hgt]
      · simp only [beq_iff_eq, he, ↓reduceIte, hgt]
        have hpos : 1 ≤ max 1 (ir.getSlot q).slotStride := Nat.le_max_left _ _
        exact valuesAt_go_fuel ir pc cl d f1 f2 (q + max 1 (ir.getSlot q).slotStride)
          (after (ir.getSlot q) vs) (by omega) (by omega) (by omega)

private theorem valuesAt_go_step (ir : PackedIrProg) {q pc : Nat} (hs : Strides ir q pc) :
    ∀ (vs : Array Val),
      valuesAt.go ir (pc + max 1 (ir.getSlot pc).slotStride) cleanVals
        (pc + max 1 (ir.getSlot pc).slotStride - q + 1) q vs =
      after (ir.getSlot pc) (valuesAt.go ir pc cleanVals (pc - q + 1) q vs) := by
  induction hs with
  | refl q =>
    intro vs
    have hpos : 1 ≤ max 1 (ir.getSlot q).slotStride := Nat.le_max_left _ _
    have hne : q ≠ q + max 1 (ir.getSlot q).slotStride := by omega
    have hng : ¬ (q > q + max 1 (ir.getSlot q).slotStride) := by omega
    unfold valuesAt.go
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, hne, hng]
    have hsub : q + max 1 (ir.getSlot q).slotStride - q = max 1 (ir.getSlot q).slotStride := by omega
    rw [hsub]
    cases hm : max 1 (ir.getSlot q).slotStride with
    | zero => omega
    | succ m =>
      rw [valuesAt.go]
      simp [hm]
  | @step q pc hs ih =>
    intro vs
    have hstr := (ir.getSlot q).slotStride_pos
    have hm : max 1 (ir.getSlot q).slotStride = (ir.getSlot q).slotStride := by omega
    have hle := hs.le
    have hne1 : q ≠ pc := by omega
    have hng1 : ¬ (q > pc) := by omega
    have hne2 : q ≠ pc + max 1 (ir.getSlot pc).slotStride := by omega
    have hng2 : ¬ (q > pc + max 1 (ir.getSlot pc).slotStride) := by omega
    have hstep1 : valuesAt.go ir pc cleanVals (pc - q + 1) q vs =
        valuesAt.go ir pc cleanVals (pc - (q + (ir.getSlot q).slotStride) + 1)
          (q + (ir.getSlot q).slotStride) (after (ir.getSlot q) vs) := by
      rw [valuesAt.go]
      simp only [beq_iff_eq, hne1, ↓reduceIte, hng1, hm]
      exact valuesAt_go_fuel ir pc cleanVals (pc - (q + (ir.getSlot q).slotStride))
        (pc - q) (pc - (q + (ir.getSlot q).slotStride) + 1)
        (q + (ir.getSlot q).slotStride) (after (ir.getSlot q) vs) (Nat.le_refl _) (by omega) (by omega)
    have hstep2 : valuesAt.go ir (pc + max 1 (ir.getSlot pc).slotStride) cleanVals
          (pc + max 1 (ir.getSlot pc).slotStride - q + 1) q vs =
        valuesAt.go ir (pc + max 1 (ir.getSlot pc).slotStride) cleanVals
          (pc + max 1 (ir.getSlot pc).slotStride - (q + (ir.getSlot q).slotStride) + 1)
          (q + (ir.getSlot q).slotStride) (after (ir.getSlot q) vs) := by
      rw [valuesAt.go]
      simp only [beq_iff_eq, hne2, ↓reduceIte, hng2, hm]
      exact valuesAt_go_fuel ir (pc + max 1 (ir.getSlot pc).slotStride) cleanVals
        (pc + max 1 (ir.getSlot pc).slotStride - (q + (ir.getSlot q).slotStride))
        (pc + max 1 (ir.getSlot pc).slotStride - q)
        (pc + max 1 (ir.getSlot pc).slotStride - (q + (ir.getSlot q).slotStride) + 1)
        (q + (ir.getSlot q).slotStride) (after (ir.getSlot q) vs) (Nat.le_refl _) (by omega) (by omega)
    rw [hstep1, hstep2]
    exact ih (after (ir.getSlot q) vs)

/-- Stepping `valuesAt` by one slot along a valid `Strides` path applies `after`. -/
theorem valuesAt_step (ir : PackedIrProg) {start pc : Nat} (h : Strides ir start pc) :
    valuesAt ir start (pc + max 1 (ir.getSlot pc).slotStride) =
      after (ir.getSlot pc) (valuesAt ir start pc) :=
  valuesAt_go_step ir h cleanVals

/-! ## 2. `Val.add`, `sideOf`, & `disjoint` Soundness -/

theorem sextInt64_eq_sext32 (i : Int32) :
    (Int64.ofInt i.toInt).toUInt64 = sext32To64 i := rfl

theorem sextInt64_add (o : Int) (i : Int32) :
    sextInt64 (o + i.toInt) = sextInt64 o + sext32To64 i := by
  unfold sextInt64 sext32To64
  apply UInt64.eq_of_toBitVec_eq
  show BitVec.ofInt 64 (o + i.toInt) = BitVec.ofInt 64 o + BitVec.ofInt 64 i.toInt
  exact BitVec.ofInt_add o i.toInt

theorem val_add_holds {r10 v : UInt64} {val : Val} (i : Int32) (h : val.Holds r10 v) :
    (val.add i).Holds r10 (v + sext32To64 i) := by
  cases val with
  | none => trivial
  | const c => simp only [Val.Holds, Val.add] at h ⊢; rw [h]; rfl
  | frame o =>
    simp only [Val.Holds, Val.add] at h ⊢
    rw [h, sextInt64_add, UInt64.add_assoc]

theorem sideOf_frame_bounds {r10 va : UInt64} {o : Int} {n : Nat} {st : PackedIrState}
    (hF : FramePos 4096 st) (hr10 : st.vm.getReg 10 = r10)
    (hv : (Val.frame o).Holds r10 va) (hs : sideOf 4096 n (.frame o) = .frame) :
    0 < n ∧
    FrameGuest.stackBase.toNat ≤ va.toNat ∧
    va.toNat - FrameGuest.stackBase.toNat + n ≤ st.vm.mem.stack.data.size ∧
    va.toNat + n ≤ FrameGuest.stackBase.toNat + st.vm.mem.stack.data.size := by
  simp only [sideOf, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
  split at hs
  · rename_i hcond
    obtain ⟨⟨hn0, hlo⟩, hhi⟩ := hcond
    have hFl := hF.lo
    have hFh := hF.hi
    rw [hr10] at hFl hFh
    have hva : va = r10 + sextInt64 o := hv
    have hr10_lt : r10.toNat < 2 ^ 64 := r10.toNat_lt
    have hsext : (sextInt64 o).toNat = (2 ^ 64 - (-o).toNat) % 2 ^ 64 := by
      unfold sextInt64
      change (BitVec.ofInt 64 o).toNat = _
      rw [BitVec.toNat_ofInt]
      have ho : -(4096 : Int) ≤ o ∧ o ≤ 0 := by omega
      omega
    have hv_nat : (va.toNat : Int) = (r10.toNat : Int) + o := by
      rw [hva, UInt64.toNat_add, hsext]
      have ho : -(4096 : Int) ≤ o ∧ o ≤ 0 := by omega
      have hsb : FrameGuest.stackBase.toNat = 0x200000000 := rfl
      omega
    omega
  · cases hs

theorem disjoint_sound {r10 v1 v2 : UInt64} {a b : Val} {x y : Side} {n : Nat} {st : PackedIrState}
    (hF : FramePos 4096 st) (hr10 : st.vm.getReg 10 = r10)
    (hss : st.vm.mem.stack.data.size < 2 ^ 32)
    (h1 : a.Holds r10 v1) (h2 : b.Holds r10 v2)
    (hx : x = sideOf 4096 n a) (hy : y = sideOf 4096 n b)
    (hd : disjoint n a b x y = true)
    (hin1 : ∀ i, x = .region i → v1.toNat % 2 ^ 32 + n ≤ 2 ^ 32)
    (hin2 : ∀ j, y = .region j → v2.toNat % 2 ^ 32 + n ≤ 2 ^ 32) :
    v1.toNat + n ≤ v2.toNat ∨ v2.toNat + n ≤ v1.toNat := by
  have hsb : FrameGuest.stackBase.toNat = 2 * 2 ^ 32 := rfl
  have frame_range : ∀ (o : Int) (v : UInt64), (Val.frame o).Holds r10 v → sideOf 4096 n (.frame o) = .frame →
      (v.toNat : Int) = (r10.toNat : Int) + o ∧ 2 * 2 ^ 32 ≤ v.toNat ∧ v.toNat + n ≤ 3 * 2 ^ 32 := by
    intro o v hv hs
    have hb := sideOf_frame_bounds hF hr10 hv hs
    have hFl := hF.lo; have hFh := hF.hi; rw [hr10] at hFl hFh
    simp only [sideOf, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
    split at hs
    · rename_i hc
      have hsext : (sextInt64 o).toNat = (2 ^ 64 - (-o).toNat) % 2 ^ 64 := by
        unfold sextInt64; change (BitVec.ofInt 64 o).toNat = _; rw [BitVec.toNat_ofInt]; omega
      have hvn : (v.toNat : Int) = (r10.toNat : Int) + o := by
        rw [hv, UInt64.toNat_add, hsext]; omega
      omega
    · cases hs
  have region_range : ∀ (val : Val) (v : UInt64) (i : UInt8), val.Holds r10 v → sideOf 4096 n val = .region i →
      v.toNat % 2 ^ 32 + n ≤ 2 ^ 32 →
      i.toNat * 2 ^ 32 ≤ v.toNat ∧ v.toNat + n ≤ (i.toNat + 1) * 2 ^ 32 := by
    intro val v i hv hs hfit
    cases val with
    | none => simp [sideOf] at hs
    | frame o => simp only [sideOf] at hs; split at hs <;> cases hs
    | const c =>
      have hc : v = c := hv
      subst hc
      simp only [sideOf, Bool.and_eq_true, decide_eq_true_eq] at hs
      split at hs
      · rename_i hci
        cases hs
        have hshr : (v >>> 32).toNat = v.toNat / 2 ^ 32 := by
          rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
        have h13 : 1 ≤ (v >>> 32).toNat ∧ (v >>> 32).toNat ≤ 3 := by
          constructor
          · exact UInt64.le_iff_toNat_le.mp hci.1
          · exact UInt64.le_iff_toNat_le.mp hci.2
        have hi : (v >>> 32).toUInt8.toNat = v.toNat / 2 ^ 32 := by
          rw [UInt64.toNat_toUInt8, hshr]; omega
        rw [hi]; omega
      · cases hs
  have frame_val : ∀ (val : Val) (v : UInt64), val.Holds r10 v → sideOf 4096 n val = .frame →
      2 * 2 ^ 32 ≤ v.toNat ∧ v.toNat + n ≤ 3 * 2 ^ 32 := by
    intro val v hv hs
    cases val with
    | none => simp [sideOf] at hs
    | const c => simp only [sideOf] at hs; split at hs <;> cases hs
    | frame o => have h := frame_range o v hv hs; exact ⟨h.2.1, h.2.2⟩
  cases hx' : x with
  | any =>
    subst hx'; cases y <;> cases a <;> cases b <;> simp [disjoint] at hd
  | frame =>
    subst hx'
    cases hy' : y with
    | any => subst hy'; cases a <;> cases b <;> simp [disjoint] at hd
    | frame =>
      subst hy'
      cases a with
      | none => simp [sideOf] at hx
      | const _ => simp only [sideOf] at hx; split at hx <;> cases hx
      | frame o =>
        cases b with
        | none => simp [sideOf] at hy
        | const _ => simp only [sideOf] at hy; split at hy <;> cases hy
        | frame p =>
          have hfr1 := frame_range o v1 h1 hx.symm
          have hfr2 := frame_range p v2 h2 hy.symm
          simp only [disjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
          omega
    | region i =>
      subst hy'
      have hfr1 := frame_val a v1 h1 hx.symm
      have hrg2 := region_range b v2 i h2 hy.symm (hin2 i rfl)
      have hne : i.toNat ≠ 2 := fun e => by
        have hi2 : i = 2 := UInt8.toNat_inj.mp e
        subst hi2; cases a <;> cases b <;> simp [disjoint] at hd
      omega
  | region i =>
    subst hx'
    cases hy' : y with
    | any => subst hy'; cases a <;> cases b <;> simp [disjoint] at hd
    | frame =>
      subst hy'
      have hrg1 := region_range a v1 i h1 hx.symm (hin1 i rfl)
      have hfr2 := frame_val b v2 h2 hy.symm
      have hne : i.toNat ≠ 2 := fun e => by
        have hi2 : i = 2 := UInt8.toNat_inj.mp e
        subst hi2; cases a <;> cases b <;> simp [disjoint] at hd
      omega
    | region j =>
      subst hy'
      have hrg1 := region_range a v1 i h1 hx.symm (hin1 i rfl)
      have hrg2 := region_range b v2 j h2 hy.symm (hin2 j rfl)
      have hne : i.toNat ≠ j.toNat := fun e => by
        have hij : i = j := UInt8.toNat_inj.mp e
        subst hij; cases a <;> cases b <;> simp [disjoint] at hd
      omega

/-! ## 3. Register Update Helpers & `after_sound` -/

private theorem getReg_setReg_self (vm : VmState) (k : UInt8) (v : UInt64)
    (hsz : 11 ≤ vm.regs.size) (hk : k.toNat < 11) : (vm.setReg k v).getReg k = v := by
  simp only [VmState.setReg, VmState.getReg, Array.set!_eq_setIfInBounds]
  rw [getElem!_pos _ k.toNat (by rw [Array.size_setIfInBounds]; omega), Array.getElem_setIfInBounds_self]

private theorem getReg_setReg_ne (vm : VmState) (k j : UInt8) (v : UInt64) (hne : k ≠ j) :
    (vm.setReg k v).getReg j = vm.getReg j :=
  vmState_getReg_setReg_ne vm k j v (Ne.symm hne)

private theorem setReg_size (vm : VmState) (k : UInt8) (v : UInt64) :
    (vm.setReg k v).regs.size = vm.regs.size := by
  simp [VmState.setReg]

private theorem clearFold_spec (m : UInt16) : ∀ (rs : List Nat) (vs : Array Val), vs.size = 11 →
    let out := rs.foldl (fun out r => if m &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) vs
    out.size = 11 ∧ ∀ k, k < 11 →
      out[k]! = if k ∈ rs ∧ (m &&& ((1 : UInt16) <<< k.toUInt16) != 0) then .none else vs[k]!
  | [], vs, hsz => ⟨hsz, fun k _ => by simp⟩
  | r :: rs, vs, hsz => by
    dsimp only [List.foldl_cons]
    have h1 : (if (m &&& ((1 : UInt16) <<< r.toUInt16) != 0) = true then vs.set! r .none else vs).size = 11 := by
      split <;> simp [hsz]
    obtain ⟨hsz', hget⟩ := clearFold_spec m rs _ h1
    refine ⟨hsz', fun k hk => ?_⟩
    rw [hget k hk]
    by_cases hkr : k = r
    · subst hkr
      by_cases hb : (m &&& ((1 : UInt16) <<< k.toUInt16) != 0) = true
      · simp only [hb, ↓reduceIte, List.mem_cons, true_or, true_and]
        split
        · rfl
        · rw [Array.set!_eq_setIfInBounds, getElem!_pos _ k (by rw [Array.size_setIfInBounds]; omega),
            Array.getElem_setIfInBounds_self]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, and_false]
    · simp only [List.mem_cons, hkr, false_or]
      split
      · rfl
      · split
        · rw [Array.set!_eq_setIfInBounds, getElem!_pos _ k (by rw [Array.size_setIfInBounds]; omega),
            getElem!_pos vs k (by omega)]
          exact Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hkr)
        · rfl

private theorem valsAgree_put {vs : Array Val} {vm vm' : VmState} {d : Sbpf.Reg} {v : Val}
    (ha : ValsAgree vs vm)
    (h10 : d.toNat ≠ 10 → vm'.getReg 10 = vm.getReg 10)
    (hother : ∀ r : Fin 11, r.val ≠ d.toNat → vm'.getReg r.val.toUInt8 = vm.getReg r.val.toUInt8)
    (hval : d.toNat < 10 → v.Holds (vm.getReg 10) (vm'.getReg d)) :
    ValsAgree (if d.toNat < 10 then vs.set! d.toNat v
               else if d.toNat == 10 then Array.replicate 11 Val.none else vs) vm' := by
  have hsz := ha.1
  by_cases hlt : d.toNat < 10
  · simp only [hlt, ↓reduceIte]
    have h10' : vm'.getReg 10 = vm.getReg 10 := h10 (by omega)
    refine ⟨by simp [hsz], fun r => ?_⟩
    rw [h10']
    by_cases he : r.val = d.toNat
    · have hru : r.val.toUInt8 = d := UInt8.toNat_inj.mp ((toUInt8_toNat_lt (by omega)).trans he)
      rw [hru, he, Array.set!_eq_setIfInBounds, getElem!_pos _ d.toNat (by rw [Array.size_setIfInBounds]; omega),
        Array.getElem_setIfInBounds_self]
      exact hval hlt
    · rw [Array.set!_eq_setIfInBounds, getElem!_pos _ r.val (by rw [Array.size_setIfInBounds]; omega),
        Array.getElem_setIfInBounds_ne (by omega) (Ne.symm he), ← getElem!_pos vs r.val (by omega),
        hother r he]
      exact ha.2 r
  · simp only [hlt, ↓reduceIte]
    by_cases h10e : d.toNat = 10
    · simp only [h10e, beq_self_eq_true, ↓reduceIte]; exact valsAgree_blank vm'
    · simp only [beq_iff_eq, h10e, ↓reduceIte]
      refine ⟨hsz, fun r => ?_⟩
      rw [h10 h10e, hother r (by omega)]
      exact ha.2 r

private theorem valsAgree_clearMask {vs : Array Val} {vm vm' : VmState} (m : UInt16)
    (ha : ValsAgree vs vm)
    (h10 : m &&& ((1 : UInt16) <<< 10) = 0 → vm'.getReg 10 = vm.getReg 10)
    (hother : ∀ r : Fin 11, m &&& ((1 : UInt16) <<< r.val.toUInt16) = 0 → vm'.getReg r.val.toUInt8 = vm.getReg r.val.toUInt8) :
    ValsAgree (if m &&& ((1 : UInt16) <<< 10) != 0 then Array.replicate 11 Val.none
      else (List.range 10).foldl (fun out r => if m &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) vs) vm' := by
  by_cases h10b : (m &&& ((1 : UInt16) <<< 10) != 0) = true
  · simp only [h10b, ↓reduceIte]; exact valsAgree_blank vm'
  · simp only [h10b, Bool.false_eq_true, ↓reduceIte]
    have h10z : m &&& ((1 : UInt16) <<< 10) = 0 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h10b)
    obtain ⟨hsz, hget⟩ := clearFold_spec m (List.range 10) vs ha.1
    refine ⟨hsz, fun r => ?_⟩
    rw [hget r.val r.isLt, h10 h10z]
    by_cases h10r : r.val = 10
    · have hnr : ¬ (r.val ∈ List.range 10) := by simp [h10r]
      simp only [hnr, false_and, ↓reduceIte]
      have hru : r.val.toUInt8 = 10 := by rw [h10r]; rfl
      rw [hru, h10 h10z]
      have := ha.2 ⟨10, by decide⟩
      simpa [h10r] using this
    · have hmem : r.val ∈ List.range 10 := List.mem_range.mpr (by omega)
      by_cases hbit : (m &&& ((1 : UInt16) <<< r.val.toUInt16) != 0) = true
      · simp only [hmem, hbit, and_self, ↓reduceIte, Val.Holds]
      · simp only [hbit, and_false, Bool.false_eq_true, ↓reduceIte]
        have hbz : m &&& ((1 : UInt16) <<< r.val.toUInt16) = 0 :=
          bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbit)
        rw [hother r hbz]
        exact ha.2 r

private theorem bit_in_regBit {d : Sbpf.Reg} {k : Nat} (hk : k < 11) (h : d.toNat = k) :
    (IrOpView.regBit d &&& ((1 : UInt16) <<< k.toUInt16)) ≠ 0 := by
  unfold IrOpView.regBit
  have hlt : d.toNat < 11 := by omega
  simp only [hlt, ↓reduceIte]
  have hd : d.toUInt16 = k.toUInt16 :=
    UInt16.toNat_inj.mp (by rw [UInt8.toNat_toUInt16, toUInt16_toNat_lt (by omega), h])
  rw [hd, UInt16.and_self]
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem valsAgree_clearMask_same {vs : Array Val} {vm vm' : VmState} (m : UInt16)
    (ha : ValsAgree vs vm) (hregs : vm'.regs = vm.regs) :
    ValsAgree (if m &&& ((1 : UInt16) <<< 10) != 0 then Array.replicate 11 Val.none
      else (List.range 10).foldl (fun out r => if m &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) vs) vm' :=
  valsAgree_clearMask m ha (fun _ => by simp [VmState.getReg, hregs]) (fun _ _ => by simp [VmState.getReg, hregs])

private theorem valsAgree_clearMask_set1 {vs : Array Val} {vm vm' : VmState} (d : Sbpf.Reg) (v : UInt64)
    (ha : ValsAgree vs vm) (hregs : vm'.regs = (vm.setReg d v).regs) :
    ValsAgree (if IrOpView.regBit d &&& ((1 : UInt16) <<< 10) != 0 then Array.replicate 11 Val.none
      else (List.range 10).foldl (fun out r => if IrOpView.regBit d &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) vs) vm' := by
  refine valsAgree_clearMask (IrOpView.regBit d) ha ?_ ?_
  · intro h10
    have hne : d ≠ 10 := fun e => bit_in_regBit (d := d) (k := 10) (by decide) (by rw [e]; rfl) h10
    unfold VmState.getReg; rw [hregs]; exact getReg_setReg_ne vm d 10 v hne
  · intro r hr
    have hne : d ≠ r.val.toUInt8 := fun e =>
      bit_in_regBit (d := d) (k := r.val) r.isLt (by rw [e, toUInt8_toNat_lt (by omega)]) hr
    unfold VmState.getReg; rw [hregs]; exact getReg_setReg_ne vm d r.val.toUInt8 v hne

private theorem valsAgree_clearMask_set2 {vs : Array Val} {vm vm' : VmState}
    (d1 d2 : Sbpf.Reg) (v1 v2 : UInt64)
    (ha : ValsAgree vs vm) (hregs : vm'.regs = ((vm.setReg d1 v1).setReg d2 v2).regs) :
    let m := IrOpView.regBit d1 ||| IrOpView.regBit d2
    ValsAgree (if m &&& ((1 : UInt16) <<< 10) != 0 then Array.replicate 11 Val.none
      else (List.range 10).foldl (fun out r => if m &&& ((1 : UInt16) <<< r.toUInt16) != 0 then out.set! r .none else out) vs) vm' := by
  intro m
  have hsplit : ∀ k : UInt16, (m &&& ((1 : UInt16) <<< k)) = 0 →
      (IrOpView.regBit d1 &&& ((1 : UInt16) <<< k)) = 0 ∧ (IrOpView.regBit d2 &&& ((1 : UInt16) <<< k)) = 0 := by
    intro k hk
    have hbit : ∀ i,
        (((IrOpView.regBit d1).toBitVec.getLsbD i || (IrOpView.regBit d2).toBitVec.getLsbD i) &&
          (((1 : UInt16) <<< k).toBitVec.getLsbD i)) = false := fun i => by
      have := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hk
      simp only [m, UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
        UInt16.toBitVec_ofNat, BitVec.getLsbD_zero] at this
      exact this
    constructor
    · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := hbit i
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, UInt16.toBitVec_ofNat, BitVec.getLsbD_zero]
      cases h1 : (IrOpView.regBit d1).toBitVec.getLsbD i <;>
        cases h2 : (((1 : UInt16) <<< k).toBitVec.getLsbD i)
      all_goals try rfl
      rw [h1, h2] at hb; cases hb
    · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := hbit i
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, UInt16.toBitVec_ofNat, BitVec.getLsbD_zero]
      cases h1 : (IrOpView.regBit d2).toBitVec.getLsbD i <;>
        cases h2 : (((1 : UInt16) <<< k).toBitVec.getLsbD i)
      all_goals try rfl
      rw [h1, h2] at hb; simp at hb
  refine valsAgree_clearMask m ha ?_ ?_
  · intro h10
    obtain ⟨h1, h2⟩ := hsplit 10 h10
    have hne1 : d1 ≠ 10 := fun e => bit_in_regBit (d := d1) (k := 10) (by decide) (by rw [e]; rfl) h1
    have hne2 : d2 ≠ 10 := fun e => bit_in_regBit (d := d2) (k := 10) (by decide) (by rw [e]; rfl) h2
    unfold VmState.getReg; rw [hregs]
    exact (getReg_setReg_ne (vm.setReg d1 v1) d2 10 v2 hne2).trans (getReg_setReg_ne vm d1 10 v1 hne1)
  · intro r hr
    obtain ⟨h1, h2⟩ := hsplit r.val.toUInt16 hr
    have hne1 : d1 ≠ r.val.toUInt8 := fun e =>
      bit_in_regBit (d := d1) (k := r.val) r.isLt (by rw [e, toUInt8_toNat_lt (by omega)]) h1
    have hne2 : d2 ≠ r.val.toUInt8 := fun e =>
      bit_in_regBit (d := d2) (k := r.val) r.isLt (by rw [e, toUInt8_toNat_lt (by omega)]) h2
    unfold VmState.getReg; rw [hregs]
    exact (getReg_setReg_ne (vm.setReg d1 v1) d2 r.val.toUInt8 v2 hne2).trans
      (getReg_setReg_ne vm d1 r.val.toUInt8 v1 hne1)

private theorem stepMacroCond_cont_eq {st nextSt st' : PackedIrState} {cost : Nat} {oocPc : Nat → Nat}
    (h : stepMacroCond st cost oocPc nextSt = .cont st' ∨
         ∃ d sh, stepMacroCond st cost oocPc nextSt = .contSpan d st' sh) : st' = nextSt := by
  unfold stepMacroCond at h
  dsimp only at h
  rcases h with h | ⟨d, sh, h⟩ <;>
    (split at h
     · try dsimp only at h
       split at h <;> cases h
     · split at h <;> cases h <;> rfl)

private theorem stepMacroFixed_cont_eq {st nextSt st' : PackedIrState} {cost : Nat}
    (h : stepMacroFixed st cost nextSt = .cont st' ∨
         ∃ d sh, stepMacroFixed st cost nextSt = .contSpan d st' sh) : st' = nextSt :=
  stepMacroCond_cont_eq h

private theorem sext32_toBitVec (x : Int32) : BitVec.ofInt 64 x.toInt = x.toBitVec.signExtend 64 := by
  have h1 : (x.toBitVec.signExtend 64).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl
  rw [← h1, BitVec.ofInt_toInt]

private theorem sext32_toUInt32 (i : Int32) : (sext32To64 i).toUInt32 = i.toUInt32 := by
  unfold sext32To64
  apply UInt32.eq_of_toBitVec_eq
  show (BitVec.ofInt 64 i.toInt).setWidth 32 = i.toBitVec
  rw [sext32_toBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hj, show j < 64 by omega]

private theorem stepMacroFaultAt_ne_cont {st st' : PackedIrState} {idx : Nat} {c : ExitCode}
    {fv : VmState} {ma : Nat → GuestMem} :
    (stepMacroFaultAt st idx c fv ma = .cont st' ∨
      ∃ d sh, stepMacroFaultAt st idx c fv ma = .contSpan d st' sh) → False := by
  intro hf
  unfold stepMacroFaultAt at hf
  by_cases h1 : st.vm.cu.toInt < ((idx + 1 : Nat) : Int)
  · simp only [h1, ↓reduceIte] at hf
    by_cases h2 : st.vm.cu.toInt.toNat ≤ 1 <;> simp only [h2, ↓reduceIte] at hf <;>
      (rcases hf with hf | ⟨_, _, hf⟩ <;> cases hf)
  · simp only [h1, ↓reduceIte] at hf
    by_cases h2 : (idx == 0) = true <;> simp only [h2, ↓reduceIte] at hf <;>
      (rcases hf with hf | ⟨_, _, hf⟩ <;> cases hf)

/-- **`after` is unconditionally sound across all 30 `IrOpView`s and all 19 `MacroKind`s.** -/
theorem after_sound {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {vs : Array Val}
    (hcold : st.coldMidBlock = false) (hsz : 11 ≤ st.vm.regs.size)
    (ha : ValsAgree vs st.vm)
    (hstep : stepPackedIr ir sys st = .cont st' ∨ ∃ d sh, stepPackedIr ir sys st = .contSpan d st' sh) :
    ValsAgree (after (ir.getSlot st.vm.pc) vs) st'.vm := by
  have hcu : ¬ st.vm.cu ≤ 0 := by
    intro hle; unfold stepPackedIr at hstep; simp [hle] at hstep
  have hpc : st.vm.pc < ir.numSlots :=
    match Nat.lt_or_ge st.vm.pc ir.numSlots with
    | .inl h => h
    | .inr hge => by unfold stepPackedIr at hstep; simp [hcu, hge] at hstep
  rw [step_at rfl hcu hpc hcold rfl] at hstep
  have hvs := ha.1
  have hget_cu : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hne_of_val : ∀ {d : Sbpf.Reg} {r : Fin 11}, r.val ≠ d.toNat → d ≠ r.val.toUInt8 :=
    fun hr e => hr ((toUInt8_toNat_lt (by omega)).symm.trans (congrArg UInt8.toNat e.symm))
  generalize ir.getSlot st.vm.pc = op at hstep ⊢
  cases op with
  | empty => simp [stepOpView] at hstep
  | alu64Imm aop d i =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : evalAlu64 ir.version aop true (st.vm.getReg d) (sext32To64 i) with
    | none => rw [he] at hstep; simp at hstep
    | some v =>
      rw [he] at hstep
      have hst' : st' = ({ st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false }.setReg d v (st.vm.pc + 1)) := by
        rcases hstep with h | ⟨_, _, h⟩ <;> cases h; rfl
      subst hst'
      cases aop with
      | mov =>
        have hv : v = sext32To64 i := by simp [evalAlu64] at he; exact he.symm
        subst hv
        exact valsAgree_put ha
          (fun h10 => getReg_setReg_ne st.vm d 10 _ (fun e => h10 (by rw [e]; rfl)))
          (fun r hr => getReg_setReg_ne st.vm d r.val.toUInt8 _ (hne_of_val hr))
          (fun hlt => by
            show (st.vm.setReg d (sext32To64 i)).getReg d = _
            rw [getReg_setReg_self st.vm d _ hsz (by omega)]; rfl)
      | add =>
        have hv : v = st.vm.getReg d + sext32To64 i := by simp [evalAlu64] at he; exact he.symm
        subst hv
        exact valsAgree_put ha
          (fun h10 => getReg_setReg_ne st.vm d 10 _ (fun e => h10 (by rw [e]; rfl)))
          (fun r hr => getReg_setReg_ne st.vm d r.val.toUInt8 _ (hne_of_val hr))
          (fun hlt => by
            show Val.Holds (st.vm.getReg 10) ((st.vm.setReg d _).getReg d) _
            rw [getReg_setReg_self st.vm d _ hsz (by omega)]
            have hd : (vs[d.toNat]?.getD .none).Holds (st.vm.getReg 10) (st.vm.getReg d) := by
              rw [getElem?_pos vs d.toNat (by omega), Option.getD_some]
              have h2 := ha.2 ⟨d.toNat, by omega⟩
              rw [getElem!_pos vs d.toNat (by omega)] at h2
              have hdu : d.toNat.toUInt8 = d := UInt8.toNat_inj.mp (toUInt8_toNat_lt (by omega))
              rwa [hdu] at h2
            exact val_add_holds i hd)
      | _ =>
        exact valsAgree_clearMask_set1 d v ha rfl
  | alu32Imm aop d i =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : evalAlu32 ir.version aop true (st.vm.getReg d) (sext32To64 i) with
    | none => rw [he] at hstep; simp at hstep
    | some v =>
      rw [he] at hstep
      have hst' : st' = ({ st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false }.setReg d v (st.vm.pc + 1)) := by
        rcases hstep with h | ⟨_, _, h⟩ <;> cases h; rfl
      subst hst'
      cases aop with
      | mov =>
        have hv : v = i.toUInt32.toUInt64 := by
          simp only [evalAlu32, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at he
          rw [← he, sext32_toUInt32]
        subst hv
        exact valsAgree_put ha
          (fun h10 => getReg_setReg_ne st.vm d 10 _ (fun e => h10 (by rw [e]; rfl)))
          (fun r hr => getReg_setReg_ne st.vm d r.val.toUInt8 _ (hne_of_val hr))
          (fun hlt => by
            show (st.vm.setReg d _).getReg d = _
            rw [getReg_setReg_self st.vm d _ hsz (by omega)])
      | _ => exact valsAgree_clearMask_set1 d v ha rfl
  | alu64Reg aop d s =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : evalAlu64 ir.version aop false (st.vm.getReg d) (st.vm.getReg s) with
    | none => rw [he] at hstep; simp at hstep
    | some v =>
      rw [he] at hstep
      have hst' : st' = ({ st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false }.setReg d v (st.vm.pc + 1)) := by
        rcases hstep with h | ⟨_, _, h⟩ <;> cases h; rfl
      subst hst'
      cases aop with
      | mov =>
        have hv : v = st.vm.getReg s := by simp [evalAlu64] at he; exact he.symm
        subst hv
        exact valsAgree_put ha
          (fun h10 => getReg_setReg_ne st.vm d 10 _ (fun e => h10 (by rw [e]; rfl)))
          (fun r hr => getReg_setReg_ne st.vm d r.val.toUInt8 _ (hne_of_val hr))
          (fun hlt => by
            show Val.Holds (st.vm.getReg 10) ((st.vm.setReg d (st.vm.getReg s)).getReg d) _
            rw [getReg_setReg_self st.vm d _ hsz (by omega)]
            dsimp only
            by_cases hs : s.toNat < 11
            · rw [getElem?_pos vs s.toNat (by omega), Option.getD_some]
              have h2 := ha.2 ⟨s.toNat, hs⟩
              rw [getElem!_pos vs s.toNat (by omega)] at h2
              have hsu : s.toNat.toUInt8 = s := UInt8.toNat_inj.mp (toUInt8_toNat_lt (by omega))
              rwa [hsu] at h2
            · rw [getElem?_neg vs s.toNat (by omega), Option.getD_none]; trivial)
      | _ => exact valsAgree_clearMask_set1 d v ha rfl
  | alu32Reg aop d s =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : evalAlu32 ir.version aop false (st.vm.getReg d) (st.vm.getReg s) with
    | none => rw [he] at hstep; simp at hstep
    | some v =>
      rw [he] at hstep
      rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_set1 d v ha rfl
  | endian k d =>
    dsimp only [stepOpView] at hstep
    rcases hstep with h | ⟨_, _, h⟩ <;> cases h
    exact valsAgree_clearMask_set1 d _ ha rfl
  | lddw d v =>
    dsimp only [stepOpView] at hstep
    rcases hstep with h | ⟨_, _, h⟩ <;> cases h
    exact valsAgree_put ha
      (fun h10 => getReg_setReg_ne st.vm d 10 _ (fun e => h10 (by rw [e]; rfl)))
      (fun r hr => getReg_setReg_ne st.vm d r.val.toUInt8 _ (hne_of_val hr))
      (fun hlt => by
        show (st.vm.setReg d v).getReg d = v
        rw [getReg_setReg_self st.vm d v hsz (by omega)])
  | ldx w d s off =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg s + sextInt64 off.toInt) with
    | none => rw [he] at hstep; simp at hstep
    | some v =>
      rw [he] at hstep
      rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_set1 d v ha rfl
  | stx w d s off =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg d + sextInt64 off.toInt) (st.vm.getReg s) with
    | none => rw [he] at hstep; simp at hstep
    | some m' =>
      rw [he] at hstep; rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_same _ ha rfl
  | stImm w d off i =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg d + sextInt64 off.toInt) (sext32To64 i) with
    | none => rw [he] at hstep; simp at hstep
    | some m' =>
      rw [he] at hstep; rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_same _ ha rfl
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | checkedWindow _ _ _ _ _ =>
    dsimp only [stepOpView] at hstep
    rcases hstep with h | ⟨_, _, h⟩ <;> cases h
    exact valsAgree_clearMask_same _ ha (by simp [PackedIrState.clearWins, PackedIrState.setWin]; try split <;> rfl)
  | callImm _ | callSyscall _ | callReg _ | exit | frameBump _ =>
    exact valsAgree_blank st'.vm
  | nop c =>
    dsimp only [stepOpView] at hstep
    have hst' := stepMacroFixed_cont_eq hstep; subst hst'
    exact valsAgree_clearMask_same _ ha rfl
  | fastFrameLoad w d off =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) with
    | none => rw [he] at hstep; simp at hstep
    | some v =>
      rw [he] at hstep; rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_set1 d v ha rfl
  | fastFrameStoreReg w s off =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg s) with
    | none => rw [he] at hstep; simp at hstep
    | some m' =>
      rw [he] at hstep; rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_same _ ha rfl
  | fastFrameStoreImm w off i =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    cases he : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 i) with
    | none => rw [he] at hstep; simp at hstep
    | some m' =>
      rw [he] at hstep; rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_same _ ha rfl
  | fastWinLoad ws w d b oo delta =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    split at hstep
    · simp at hstep
    · rename_i v _; rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_set1 d v ha rfl
  | fastWinStoreReg ws w b s oo delta =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    split at hstep
    · simp at hstep
    · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_same _ ha rfl
  | fastWinStoreImm ws w b oo delta i =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    split at hstep
    · simp at hstep
    · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      exact valsAgree_clearMask_same _ ha rfl
  | fusedCmpBranch is32 isImm aop cond d src off ai ci =>
    dsimp only [stepOpView] at hstep; simp only [hget_cu] at hstep
    split at hstep
    · simp at hstep
    · rename_i v _; try dsimp only at hstep
      split at hstep
      · simp at hstep
      · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
        unfold after IrOpView.defRegMask
        cases hwr : fusedWritesDst aop
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact valsAgree_clearMask_same 0 ha (by simp [PackedIrState.clearWins, hwr])
        · simp only [↓reduceIte]
          exact valsAgree_clearMask_set1 d v ha (by simp [PackedIrState.clearWins, hwr]; rfl)
  | macroOp kind span cuT cuA r0 r1 r2 r3 arg0 arg1 =>
    dsimp only [stepOpView, stepMacroOp] at hstep
    cases kind with
    | leaImm64 =>
      have hst' := stepMacroFixed_cont_eq hstep; subst hst'
      exact valsAgree_put ha
        (fun h10 => getReg_setReg_ne st.vm r0 10 _ (fun e => h10 (by rw [e]; rfl)))
        (fun r hr => getReg_setReg_ne st.vm r0 r.val.toUInt8 _ (hne_of_val hr))
        (fun hlt => by
          show Val.Holds (st.vm.getReg 10) ((st.vm.setReg r0 _).getReg r0) _
          rw [getReg_setReg_self st.vm r0 _ hsz (by omega)]
          dsimp only
          by_cases hs : r1.toNat < 11
          · rw [getElem?_pos vs r1.toNat (by omega), Option.getD_some]
            have h2 := ha.2 ⟨r1.toNat, hs⟩
            rw [getElem!_pos vs r1.toNat (by omega)] at h2
            have hsu : r1.toNat.toUInt8 = r1 := UInt8.toNat_inj.mp (toUInt8_toNat_lt (by omega))
            rw [hsu] at h2
            exact val_add_holds (Int32.ofUInt32 arg0) h2
          · rw [getElem?_neg vs r1.toNat (by omega), Option.getD_none]; trivial)
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 =>
      have hst' := stepMacroFixed_cont_eq hstep; subst hst'
      exact valsAgree_clearMask_set1 r0 _ ha rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
      have hst' := stepMacroCond_cont_eq hstep; subst hst'
      exact valsAgree_clearMask_set1 r0 _ ha rfl
    | u128Add | u128Sub =>
      have hst' := stepMacroCond_cont_eq hstep; subst hst'
      exact valsAgree_clearMask_set2 r0 r1 _ _ ha rfl
    | constUdiv64 =>
      dsimp only at hstep
      by_cases hd0 : ((if ((arg0 >>> 1) &&& 1 == 1) = true then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)) == 0) = true
      · simp only [hd0, ↓reduceIte] at hstep; simp at hstep
      · simp only [hd0, ↓reduceIte] at hstep
        have hst' := stepMacroFixed_cont_eq hstep; subst hst'
        exact valsAgree_clearMask_set1 r0 _ ha rfl
    | constUdiv32 =>
      dsimp only at hstep
      split at hstep
      · simp at hstep
      · have hst' := stepMacroFixed_cont_eq hstep; subst hst'
        exact valsAgree_clearMask_set1 r0 _ ha rfl
    | pubkeyEqBranch =>
      dsimp only at hstep
      split at hstep
      · split at hstep
        · have hst' := stepMacroCond_cont_eq hstep; subst hst'
          exact valsAgree_clearMask_same 0 ha rfl
        · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      · split at hstep
        · split at hstep
          · have hst' := stepMacroCond_cont_eq hstep; subst hst'
            exact valsAgree_clearMask_same 0 ha rfl
          all_goals exact (stepMacroFaultAt_ne_cont hstep).elim
        · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
    | winLoadPair64 =>
      dsimp only at hstep
      split at hstep
      · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
      · split at hstep
        · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
        · split at hstep
          · exact (stepMacroFaultAt_ne_cont hstep).elim
          · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
            exact valsAgree_clearMask_set2 r1 r2 _ _ ha rfl
    | winStorePair64 =>
      dsimp only at hstep
      have hcold_eq : ∀ s, (stepWinStorePairCold ir st r1 r2 (st.vm.pc + if span == 0 then 1 else span.toNat) = .cont s ∨
          ∃ d sh, stepWinStorePairCold ir st r1 r2 (st.vm.pc + if span == 0 then 1 else span.toNat) = .contSpan d s sh) →
          s.vm.regs = st.vm.regs := by
        intro s hs
        unfold stepWinStorePairCold at hs; dsimp only at hs
        split at hs
        · split at hs
          · rcases hs with h | ⟨_, _, h⟩ <;> cases h
          · split at hs
            · rcases hs with h | ⟨_, _, h⟩ <;> cases h
            · split at hs
              · exact (stepMacroFaultAt_ne_cont hs).elim
              · rcases hs with h | ⟨_, _, h⟩ <;> cases h; rfl
        · rcases hs with h | ⟨_, _, h⟩ <;> cases h
      split at hstep
      · split at hstep
        · split at hstep
          · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
          · rcases hstep with h | ⟨_, _, h⟩ <;> cases h
            exact valsAgree_clearMask_same 0 ha rfl
        · exact valsAgree_clearMask_same 0 ha (hcold_eq st' hstep)
      · exact valsAgree_clearMask_same 0 ha (hcold_eq st' hstep)

/-- `ValsHold` advances across any straight-line non-terminating step. -/
theorem valsHold_step {ir : PackedIrProg} {sys : SyscallHandler} {start c : Nat} {st st' : PackedIrState}
    (hs : Strides ir start st.vm.pc) (hcold : st.coldMidBlock = false) (hsz : 11 ≤ st.vm.regs.size)
    (hv : ValsHold ir start st.vm.pc st.vm) (ht : Took ir sys c st st')
    (hpc : st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotStride) :
    ValsHold ir start st'.vm.pc st'.vm := by
  have hpos := (ir.getSlot st.vm.pc).slotStride_pos
  have hm : max 1 (ir.getSlot st.vm.pc).slotStride = (ir.getSlot st.vm.pc).slotStride := by omega
  unfold ValsHold
  rw [hpc, ← hm, valuesAt_step ir hs]
  refine after_sound (sys := sys) hcold hsz hv ?_
  rcases ht with ⟨h, _⟩ | ⟨sh, h, _⟩
  · exact .inl h
  · exact .inr ⟨_, sh, h⟩

/-! ## 4. Multi-Step Wrapper Execution (`GPath`) -/

private theorem arsh64_sext32 (x : Int32) :
    arsh64 (x.toUInt32.toUInt64 <<< 32) 32 = sext32To64 x := by
  unfold arsh64 sext32To64
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs : ((32 : UInt64) &&& 63).toNat = 32 := by decide
  have hsh : ((32 : UInt64) &&& 63).toNat.toUInt64 = 32 := by decide
  have hm : ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - ((32 : UInt64) &&& 63).toNat).toUInt64) =
      0xFFFFFFFF00000000 := by decide
  have hmsb : ((x.toUInt32.toUInt64 <<< 32 &&& 0x8000000000000000) != 0) = x.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    have hbit : ((x.toUInt32.toUInt64 <<< 32 &&& 0x8000000000000000).toBitVec.getLsbD 63) =
        x.toBitVec.getLsbD 31 := by
      simp [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64]
    by_cases hb : x.toBitVec.getLsbD 31 = true
    · rw [hb]; simp only [bne_iff_ne, ne_eq]
      intro h0
      have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD 63) h0
      rw [hbit, hb] at this; exact Bool.noConfusion this
    · simp only [Bool.not_eq_true] at hb
      rw [hb]; simp only [bne_eq_false_iff_eq]
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hj63 : j = 63
      · subst hj63; simpa [hbit] using hb
      · have hmask : (0x8000000000000000 : BitVec 64).getLsbD j = false := by
          have : (0x8000000000000000 : BitVec 64) = 1#64 <<< 63 := by decide
          rw [this, BitVec.getLsbD_shiftLeft]
          by_cases h63 : j < 63
          · simp [show ¬(63 ≤ j) by omega]
          · exfalso; omega
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and,
          show (0x8000000000000000 : UInt64).toBitVec = (0x8000000000000000 : BitVec 64) from rfl,
          hmask, Bool.and_false]
        simp
  dsimp only
  rw [hsh, hm, hs, hmsb]
  show ((if x.toBitVec.msb && decide (32 > 0) then _ else _ : UInt64).toBitVec).getLsbD i =
    (BitVec.ofInt 64 x.toInt).getLsbD i
  rw [sext32_toBitVec, BitVec.getLsbD_signExtend]
  simp only [show (decide (32 > 0)) = true by decide, Bool.and_true, hi, decide_true, Bool.true_and]
  have hlo32 : ∀ j, j < 32 → (0xFFFFFFFF00000000 : BitVec 64).getLsbD j = false := by
    intro j hj
    have : (0xFFFFFFFF00000000 : BitVec 64) = (BitVec.allOnes 64) <<< 32 := by decide
    rw [this, BitVec.getLsbD_shiftLeft]; simp [show ¬ (32 ≤ j) by omega]
  have hhi32 : ∀ j, 32 ≤ j → j < 64 → (0xFFFFFFFF00000000 : BitVec 64).getLsbD j = true := by
    intro j hj1 hj2
    have : (0xFFFFFFFF00000000 : BitVec 64) = (BitVec.allOnes 64) <<< 32 := by decide
    rw [this, BitVec.getLsbD_shiftLeft, decide_eq_true hj2, decide_eq_false (by omega : ¬ j < 32),
      BitVec.getLsbD_allOnes, decide_eq_true (by omega)]; rfl
  by_cases hi32 : i < 32
  · cases hbx : x.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, hi32, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, show (32 : UInt64).toNat = 32 from rfl]
      simp [show 32 + i < 64 by omega, show 32 ≤ 32 + i by omega, show 32 + i - 32 = i by omega, hi32]
    · simp only [↓reduceIte, hi32, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, BitVec.getLsbD_or,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        show (32 : UInt64).toNat = 32 from rfl,
        show (0xFFFFFFFF00000000 : UInt64).toBitVec = (0xFFFFFFFF00000000 : BitVec 64) from rfl,
        hlo32 i hi32, Bool.or_false]
      simp [show 32 + i < 64 by omega, show 32 ≤ 32 + i by omega, show 32 + i - 32 = i by omega, hi32]
  · cases hbx : x.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, hi32, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_shiftLeft]
      have hsh' : ∀ (a : BitVec 64), a <<< (UInt64.toBitVec 32 % 64) >>> (UInt64.toBitVec 32 % 64) =
          (a <<< 32) >>> 32 := fun _ => rfl
      rw [hsh', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        decide_eq_false (by omega : ¬ (32 + i < 64))]; rfl
    · simp only [↓reduceIte, hi32, UInt64.toBitVec_or, BitVec.getLsbD_or,
        show (0xFFFFFFFF00000000 : UInt64).toBitVec = (0xFFFFFFFF00000000 : BitVec 64) from rfl,
        hhi32 i (by omega) hi, Bool.or_true]

private theorem int64_sub_toInt {cu : Int64} {k : Nat} (hk : (k : Int) ≤ cu.toInt) :
    (cu - Int64.ofInt k).toInt = cu.toInt - (k : Int) := by
  have hhi : cu.toInt ≤ 2 ^ 63 - 1 := by
    have := Int64.toInt_le cu
    have hm : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
    omega
  have hlo : -(2 ^ 63 : Int) ≤ cu.toInt := by
    have := Int64.le_toInt cu
    have hm : Int64.minValue.toInt = -(2 ^ 63 : Int) := by decide
    omega
  have hsz : Int64.size = 2 ^ 64 := rfl
  have hof : (Int64.ofInt k).toInt = (k : Int) := by
    rw [Int64.toInt_ofInt, hsz, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [Int64.toInt_sub, hof, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_not_le_zero {cu : Int64} (h : 0 < cu.toInt) : ¬ (cu ≤ 0) := by
  intro hle
  have := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := rfl
  omega

private theorem int64_sub_pos {cu : Int64} {k : Nat} (h : (k : Int) < cu.toInt) :
    ¬ (cu - Int64.ofInt k ≤ 0) :=
  int64_not_le_zero (by rw [int64_sub_toInt (by omega)]; omega)

private theorem regs_ext_of_getReg {a b : VmState} (hsz : a.regs.size = b.regs.size)
    (hlo : ∀ r : Fin 11, a.getReg r.val.toUInt8 = b.getReg r.val.toUInt8)
    (hhi : ∀ i, 11 ≤ i → a.regs[i]! = b.regs[i]!) : a.regs = b.regs := by
  apply Array.ext hsz
  intro i hi1 hi2
  by_cases h11 : i < 11
  · have hr := hlo ⟨i, h11⟩
    have hiu : i.toUInt8.toNat = i := toUInt8_toNat_lt (by omega)
    simp only [VmState.getReg, hiu, getElem!_pos a.regs i hi1, getElem!_pos b.regs i hi2] at hr
    exact hr
  · have := hhi i (by omega)
    rwa [getElem!_pos a.regs i hi1, getElem!_pos b.regs i hi2] at this

/-- Register equality after restoring caller's saved `r6..r10`. -/
theorem restore_caller_regs (vm : VmState) (st : PackedIrState) (r0' r2' r4' : UInt64)
    (hsz : 11 ≤ vm.regs.size)
    (h1 : vm.getReg 1 = st.vm.getReg 1) (h2 : vm.getReg 2 = r2') (h3 : vm.getReg 3 = st.vm.getReg 3)
    (h4 : vm.getReg 4 = r4') (h5 : vm.getReg 5 = st.vm.getReg 5) (h0 : vm.getReg 0 = r0') :
    let f := guestFrame st
    let vm' := vm.setReg 6 f.savedR6 |>.setReg 7 f.savedR7 |>.setReg 8 f.savedR8
      |>.setReg 9 f.savedR9 |>.setReg 10 f.savedR10
    ∀ r : Fin 11, vm'.getReg r.val.toUInt8 =
      if r.val = 0 then r0' else if r.val = 2 then r2' else if r.val = 4 then r4' else st.vm.getReg r.val.toUInt8 := by
  intro f vm' r
  have s6 : 11 ≤ (vm.setReg 6 f.savedR6).regs.size := by rw [setReg_size]; exact hsz
  have s7 : 11 ≤ ((vm.setReg 6 f.savedR6).setReg 7 f.savedR7).regs.size := by rw [setReg_size]; exact s6
  have s8 : 11 ≤ (((vm.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).regs.size := by rw [setReg_size]; exact s7
  have s9 : 11 ≤ ((((vm.setReg 6 f.savedR6).setReg 7 f.savedR7).setReg 8 f.savedR8).setReg 9 f.savedR9).regs.size := by rw [setReg_size]; exact s8
  rcases r with ⟨r, hr⟩
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte]; show vm'.getReg 0 = r0'
    rw [getReg_setReg_ne _ 10 0 _ (by decide), getReg_setReg_ne _ 9 0 _ (by decide),
      getReg_setReg_ne _ 8 0 _ (by decide), getReg_setReg_ne _ 7 0 _ (by decide),
      getReg_setReg_ne _ 6 0 _ (by decide)]; exact h0
  · simp only [show ¬(1 = 0) by decide, show ¬(1 = 2) by decide, show ¬(1 = 4) by decide, ↓reduceIte]
    show vm'.getReg 1 = st.vm.getReg 1
    rw [getReg_setReg_ne _ 10 1 _ (by decide), getReg_setReg_ne _ 9 1 _ (by decide),
      getReg_setReg_ne _ 8 1 _ (by decide), getReg_setReg_ne _ 7 1 _ (by decide),
      getReg_setReg_ne _ 6 1 _ (by decide)]; exact h1
  · simp only [show ¬(2 = 0) by decide, ↓reduceIte]; show vm'.getReg 2 = r2'
    rw [getReg_setReg_ne _ 10 2 _ (by decide), getReg_setReg_ne _ 9 2 _ (by decide),
      getReg_setReg_ne _ 8 2 _ (by decide), getReg_setReg_ne _ 7 2 _ (by decide),
      getReg_setReg_ne _ 6 2 _ (by decide)]; exact h2
  · simp only [show ¬(3 = 0) by decide, show ¬(3 = 2) by decide, show ¬(3 = 4) by decide, ↓reduceIte]
    show vm'.getReg 3 = st.vm.getReg 3
    rw [getReg_setReg_ne _ 10 3 _ (by decide), getReg_setReg_ne _ 9 3 _ (by decide),
      getReg_setReg_ne _ 8 3 _ (by decide), getReg_setReg_ne _ 7 3 _ (by decide),
      getReg_setReg_ne _ 6 3 _ (by decide)]; exact h3
  · simp only [show ¬(4 = 0) by decide, show ¬(4 = 2) by decide, ↓reduceIte]; show vm'.getReg 4 = r4'
    rw [getReg_setReg_ne _ 10 4 _ (by decide), getReg_setReg_ne _ 9 4 _ (by decide),
      getReg_setReg_ne _ 8 4 _ (by decide), getReg_setReg_ne _ 7 4 _ (by decide),
      getReg_setReg_ne _ 6 4 _ (by decide)]; exact h4
  · simp only [show ¬(5 = 0) by decide, show ¬(5 = 2) by decide, show ¬(5 = 4) by decide, ↓reduceIte]
    show vm'.getReg 5 = st.vm.getReg 5
    rw [getReg_setReg_ne _ 10 5 _ (by decide), getReg_setReg_ne _ 9 5 _ (by decide),
      getReg_setReg_ne _ 8 5 _ (by decide), getReg_setReg_ne _ 7 5 _ (by decide),
      getReg_setReg_ne _ 6 5 _ (by decide)]; exact h5
  · simp only [show ¬(6 = 0) by decide, show ¬(6 = 2) by decide, show ¬(6 = 4) by decide, ↓reduceIte]
    show vm'.getReg 6 = st.vm.getReg 6
    rw [getReg_setReg_ne _ 10 6 _ (by decide), getReg_setReg_ne _ 9 6 _ (by decide),
      getReg_setReg_ne _ 8 6 _ (by decide), getReg_setReg_ne _ 7 6 _ (by decide),
      getReg_setReg_self _ 6 _ hsz (by decide)]; rfl
  · simp only [show ¬(7 = 0) by decide, show ¬(7 = 2) by decide, show ¬(7 = 4) by decide, ↓reduceIte]
    show vm'.getReg 7 = st.vm.getReg 7
    rw [getReg_setReg_ne _ 10 7 _ (by decide), getReg_setReg_ne _ 9 7 _ (by decide),
      getReg_setReg_ne _ 8 7 _ (by decide), getReg_setReg_self _ 7 _ s6 (by decide)]; rfl
  · simp only [show ¬(8 = 0) by decide, show ¬(8 = 2) by decide, show ¬(8 = 4) by decide, ↓reduceIte]
    show vm'.getReg 8 = st.vm.getReg 8
    rw [getReg_setReg_ne _ 10 8 _ (by decide), getReg_setReg_ne _ 9 8 _ (by decide),
      getReg_setReg_self _ 8 _ s7 (by decide)]; rfl
  · simp only [show ¬(9 = 0) by decide, show ¬(9 = 2) by decide, show ¬(9 = 4) by decide, ↓reduceIte]
    show vm'.getReg 9 = st.vm.getReg 9
    rw [getReg_setReg_ne _ 10 9 _ (by decide), getReg_setReg_self _ 9 _ s8 (by decide)]; rfl
  · simp only [show ¬(10 = 0) by decide, show ¬(10 = 2) by decide, show ¬(10 = 4) by decide, ↓reduceIte]
    show vm'.getReg 10 = st.vm.getReg 10
    rw [getReg_setReg_self _ 10 _ s9 (by decide)]; rfl

private theorem gpath_of_step {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}
    (h : stepPackedIr ir sys st = .cont st') : Took ir sys 1 st st' := .inl ⟨h, rfl⟩

private theorem gpath_trans {ir : PackedIrProg} {sys : SyscallHandler} {n1 n2 : Nat} {a b c : PackedIrState}
    (h1 : GPath ir sys n1 a b) (h2 : GPath ir sys n2 b c) : GPath ir sys (n2 + n1) a c := by
  induction h1 with
  | refl => simpa using h2
  | @step c1 n1' x y z ht _ ih =>
    have h' := ih h2
    rw [show n2 + (n1' + c1) = (n2 + n1') + c1 by omega]
    exact .step ht h'

private theorem vm_eq {a b : VmState}
    (h1 : a.regs = b.regs) (h2 : a.pc = b.pc) (h3 : a.cu = b.cu) (h4 : a.frames = b.frames)
    (h5 : a.mem = b.mem) (h6 : a.faultVaddr = b.faultVaddr) (h7 : a.faultLen = b.faultLen)
    (h8 : a.faultKind = b.faultKind) (h9 : a.returnData = b.returnData)
    (h10 : a.returnProgramId = b.returnProgramId) : a = b := by
  cases a; cases b; simp_all

private theorem restore_vm_eq (vm base : VmState) (f : CallFrame) (fs : Array CallFrame)
    (cu' : Int64) (mem' : GuestMem) (pc' : Nat)
    (hregs : (({ vm with cu := vm.cu - 1 }.setReg 6 f.savedR6).setReg 7 f.savedR7
      |>.setReg 8 f.savedR8 |>.setReg 9 f.savedR9 |>.setReg 10 f.savedR10).regs = base.regs)
    (hpc : f.returnPc = pc') (hcu : vm.cu - 1 = cu') (hmem : vm.mem = mem')
    (hfr : fs = base.frames)
    (hfv : vm.faultVaddr = base.faultVaddr) (hfl : vm.faultLen = base.faultLen)
    (hfk : vm.faultKind = base.faultKind) (hrd : vm.returnData = base.returnData)
    (hrp : vm.returnProgramId = base.returnProgramId) :
    { (({ vm with cu := vm.cu - 1 }.setReg 6 f.savedR6).setReg 7 f.savedR7
       |>.setReg 8 f.savedR8 |>.setReg 9 f.savedR9 |>.setReg 10 f.savedR10) with
      frames := fs, pc := f.returnPc } = { base with cu := cu', mem := mem', pc := pc' } := by
  cases vm; cases base
  dsimp only [VmState.setReg] at hregs ⊢
  exact vm_eq hregs hpc hcu hfr hmem hfv hfl hfk hrd hrp

private theorem setReg2_vm_eq (vm : VmState) (r : Sbpf.Reg) (v1 v2 : UInt64) (pc0 pc1 : Nat) (cu0 cu1 : Int64)
    (hregs : ((vm.setReg r v1).setReg r v2).regs = (vm.setReg r v2).regs) :
    { ({ vm.setReg r v1 with cu := cu0, pc := pc0 }.setReg r v2) with cu := cu1, pc := pc1 } =
      { vm.setReg r v2 with cu := cu1, pc := pc1 } := by
  cases vm
  dsimp only [VmState.setReg] at hregs ⊢
  exact vm_eq hregs rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem setReg2_vm_eq' (vm : VmState) (r : Sbpf.Reg) (v1 v2 : UInt64) (pc0 pc1 : Nat) (cu1 : Int64)
    (hregs : ((vm.setReg r v1).setReg r v2).regs = (vm.setReg r v2).regs) :
    { ({ vm.setReg r v1 with cu := cu1, pc := pc0 }.setReg r v2) with pc := pc1 } =
      { vm.setReg r v2 with cu := cu1, pc := pc1 } := by
  cases vm
  dsimp only [VmState.setReg] at hregs ⊢
  exact vm_eq hregs rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem exit_step_eq {ir : PackedIrProg} {sys : SyscallHandler} {vm : VmState}
    {f : CallFrame} {fs : Array CallFrame} {pc : Nat}
    (hpc_eq : vm.pc = pc) (hfr : vm.frames = fs.push f) (hcu : ¬ vm.cu ≤ 0) (hpc : pc < ir.numSlots)
    (hop : ir.getSlot pc = .exit) :
    stepPackedIr ir sys (PackedIrState.clearWins vm) =
      .cont (PackedIrState.clearWins
        { (({ vm with cu := vm.cu - 1 }.setReg 6 f.savedR6).setReg 7 f.savedR7
           |>.setReg 8 f.savedR8 |>.setReg 9 f.savedR9 |>.setReg 10 f.savedR10) with
          frames := fs, pc := f.returnPc }) := by
  rw [step_at (st := PackedIrState.clearWins vm) (pc := pc) hpc_eq hcu hpc rfl hop]
  dsimp only [stepOpView, PackedIrState.clearWins]
  have hfsz : 0 < (fs.push f).size := by simp
  have hback : (fs.push f).back! = f := by simp [Array.back!]
  have hpop : (fs.push f).pop = fs := Array.pop_push
  rw [hfr, ite_eq_left hfsz, hback, hpop]
  exact congrArg (fun v => PackedStepOutcome.cont (PackedIrState.clearWins v))
    (vm_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- Given the specified successful memcpy or memmove answer, the guest wrapper
    returns in five steps with a total debit of 15 units. -/
theorem wrapper_copy_goes {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {t hash : UInt32} {m' : GuestMem}
    (hcold : st.coldMidBlock = false) (hsz : 11 ≤ st.vm.regs.size) (hpc : st.vm.pc < ir.numSlots)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (hsh : shapeAt ir t.toNat = some (if hash = SYS_SOL_MEMCPY then .copy else .move))
    (hhash : hash = SYS_SOL_MEMCPY ∨ hash = SYS_SOL_MEMMOVE)
    (hdepth : st.vm.frames.size + 1 < ir.cfg.maxCallDepth)
    (hcu : 15 ≤ st.vm.cu.toInt)
    (hsys : let vm2 := { (calledVm ir st t.toNat).setReg 6 (st.vm.getReg 1) with
              cu := st.vm.cu - 3, pc := t.toNat + 2 }
            sys hash vm2 = .cont (answer vm2 m')) :
    GPath ir sys 5 st (PackedIrState.clearWins
      { st.vm.setReg 0 (st.vm.getReg 1) with cu := st.vm.cu - 15, mem := m', pc := st.vm.pc + 1 }) := by
  have hslots : t.toNat + 4 ≤ ir.numSlots ∧ ir.getSlot (t.toNat + 0) = .alu64Reg .mov 6 1 ∧
      ir.getSlot (t.toNat + 1) = .callSyscall hash ∧ ir.getSlot (t.toNat + 2) = .alu64Reg .mov 0 6 ∧
      ir.getSlot (t.toNat + 3) = .exit := by
    unfold shapeAt at hsh; dsimp only at hsh
    rcases hhash with rfl | rfl
    · simp only [↓reduceIte] at hsh
      split at hsh
      · rename_i hc; rcases hc with ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
      · split at hsh <;> (try cases hsh); split at hsh <;> (try cases hsh); split at hsh <;> cases hsh
    · simp only [show ¬(SYS_SOL_MEMMOVE = SYS_SOL_MEMCPY) by decide, ↓reduceIte] at hsh
      split at hsh
      · cases hsh
      · split at hsh
        · rename_i hc; rcases hc with ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
        · split at hsh <;> (try cases hsh); split at hsh <;> cases hsh
  obtain ⟨hnum, hs0, hs1, hs2, hs3⟩ := hslots
  rw [Nat.add_zero] at hs0
  have htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false := by
    rw [hs0]; simp only [show ¬(t.toNat ≥ ir.numSlots) by omega, decide_false, Bool.false_or]; decide
  have hst0 : stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) :=
    X64OpSimCall.guest_callImm (int64_not_le_zero (by omega)) hpc hcold hop htgt (by omega)
  let vm1 := calledVm ir st t.toNat
  have hsz1 : 11 ≤ vm1.regs.size := by simp [vm1, calledVm, setReg_size]; exact hsz
  have hr1_1 : vm1.getReg 1 = st.vm.getReg 1 := getReg_setReg_ne st.vm 10 1 _ (by decide)
  have hcu1 : ¬ (PackedIrState.clearWins vm1).vm.cu ≤ 0 := int64_sub_pos (k := 1) (by omega)
  have hst1 : stepPackedIr ir sys (PackedIrState.clearWins vm1) =
      .cont ((PackedIrState.clearWins { vm1 with cu := vm1.cu - 1 }).setReg 6 (st.vm.getReg 1) (t.toNat + 1)) := by
    rw [step_at (pc := t.toNat) rfl hcu1 (by omega) rfl hs0]
    simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and, PackedIrState.clearWins]
    have : ({ vm1 with cu := vm1.cu - 1 }).getReg 1 = st.vm.getReg 1 := hr1_1
    rw [this]; rfl
  let vm2 := { vm1.setReg 6 (st.vm.getReg 1) with cu := st.vm.cu - 3, pc := t.toNat + 2 }
  have hcu2 : ¬ ((PackedIrState.clearWins { vm1 with cu := vm1.cu - 1 }).setReg 6 (st.vm.getReg 1) (t.toNat + 1)).vm.cu ≤ 0 := by
    show ¬ (vm1.cu - 1) ≤ 0
    have e : vm1.cu - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub_sub st.vm.cu 1 1 2 rfl
    rw [e]; exact int64_sub_pos (k := 2) (by omega)
  have hst2 : stepPackedIr ir sys ((PackedIrState.clearWins { vm1 with cu := vm1.cu - 1 }).setReg 6 (st.vm.getReg 1) (t.toNat + 1)) =
      .cont (PackedIrState.clearWins (answer vm2 m')) := by
    rw [step_at (pc := t.toNat + 1) rfl hcu2 (by omega) rfl hs1]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, PackedIrState.setReg, PackedIrState.clearWins]
    have hcuEq : vm1.cu - 1 - 1 = st.vm.cu - 3 :=
      (congrArg (· - 1) (int64_sub_sub st.vm.cu 1 1 2 rfl)).trans (int64_sub_sub st.vm.cu 2 1 3 rfl)
    have hcu_s : ({ vm1 with cu := vm1.cu - 1 }.setReg 6 (st.vm.getReg 1)).cu = vm1.cu - 1 := rfl
    have evm2 : { ({ vm1 with cu := vm1.cu - 1 }.setReg 6 (st.vm.getReg 1)) with
        cu := ({ vm1 with cu := vm1.cu - 1 }.setReg 6 (st.vm.getReg 1)).cu - 1, pc := t.toNat + 1 + 1 } = vm2 := by
      exact vm_eq rfl rfl (by rw [hcu_s, hcuEq]) rfl rfl rfl rfl rfl rfl rfl
    rw [evm2, hsys]
  let vm3 := answer vm2 m'
  have hcu3 : ¬ (PackedIrState.clearWins vm3).vm.cu ≤ 0 := by
    show ¬ vm3.cu ≤ 0
    have e : vm3.cu = st.vm.cu - Int64.ofInt 13 := int64_sub_sub st.vm.cu 3 10 13 rfl
    rw [e]; exact int64_sub_pos (k := 13) (by omega)
  have hr6_3 : vm3.getReg 6 = st.vm.getReg 1 := by
    have h1 : vm3.getReg 6 = vm2.getReg 6 := getReg_setReg_ne _ 0 6 0 (by decide)
    rw [h1]
    exact getReg_setReg_self vm1 6 (st.vm.getReg 1) hsz1 (by decide)
  have hst3 : stepPackedIr ir sys (PackedIrState.clearWins vm3) =
      .cont ((PackedIrState.clearWins { vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) (t.toNat + 3)) := by
    rw [step_at (pc := t.toNat + 2) rfl hcu3 (by omega) rfl hs2]
    simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and, PackedIrState.clearWins]
    have : ({ vm3 with cu := vm3.cu - 1 }).getReg 6 = st.vm.getReg 1 := hr6_3
    rw [this]; rfl
  let vm4 := { ({ vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) with pc := t.toNat + 3 }
  have hcu4 : ¬ vm4.cu ≤ 0 := by
    have e : vm4.cu = st.vm.cu - Int64.ofInt 14 :=
      (congrArg (· - 1) (int64_sub_sub st.vm.cu 3 10 13 rfl)).trans (int64_sub_sub st.vm.cu 13 1 14 rfl)
    rw [e]; exact int64_sub_pos (k := 14) (by omega)
  have hst4 : stepPackedIr ir sys ((PackedIrState.clearWins { vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) (t.toNat + 3)) =
      .cont (PackedIrState.clearWins
        { st.vm.setReg 0 (st.vm.getReg 1) with cu := st.vm.cu - 15, mem := m', pc := st.vm.pc + 1 }) := by
    have hst4_eq : ((PackedIrState.clearWins { vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) (t.toNat + 3)) =
        PackedIrState.clearWins vm4 := rfl
    rw [hst4_eq, exit_step_eq (pc := t.toNat + 3) (f := guestFrame st) (fs := st.vm.frames) rfl rfl hcu4 (by omega) hs3]
    refine congrArg (fun v => PackedStepOutcome.cont (PackedIrState.clearWins v)) ?_
    have hsz4 : 11 ≤ ({ vm4 with cu := vm4.cu - 1 }).regs.size := by
      simp [vm4, vm3, answer, vm2, setReg_size]; exact hsz1
    have hget4 : ∀ k, ({ vm4 with cu := vm4.cu - 1 }).getReg k = (vm3.setReg 0 (st.vm.getReg 1)).getReg k := fun _ => rfl
    have hget3 : ∀ k, vm3.getReg k = (vm2.setReg 0 0).getReg k := fun _ => rfl
    have hget2 : ∀ k, vm2.getReg k = (vm1.setReg 6 (st.vm.getReg 1)).getReg k := fun _ => rfl
    have hrest := restore_caller_regs { vm4 with cu := vm4.cu - 1 } st
      (st.vm.getReg 1) (st.vm.getReg 2) (st.vm.getReg 4) hsz4
      (by rw [hget4, getReg_setReg_ne _ 0 1 _ (by decide), hget3, getReg_setReg_ne _ 0 1 _ (by decide), hget2, getReg_setReg_ne _ 6 1 _ (by decide)]; exact hr1_1)
      (by rw [hget4, getReg_setReg_ne _ 0 2 _ (by decide), hget3, getReg_setReg_ne _ 0 2 _ (by decide), hget2, getReg_setReg_ne _ 6 2 _ (by decide)]; exact getReg_setReg_ne st.vm 10 2 _ (by decide))
      (by rw [hget4, getReg_setReg_ne _ 0 3 _ (by decide), hget3, getReg_setReg_ne _ 0 3 _ (by decide), hget2, getReg_setReg_ne _ 6 3 _ (by decide)]; exact getReg_setReg_ne st.vm 10 3 _ (by decide))
      (by rw [hget4, getReg_setReg_ne _ 0 4 _ (by decide), hget3, getReg_setReg_ne _ 0 4 _ (by decide), hget2, getReg_setReg_ne _ 6 4 _ (by decide)]; exact getReg_setReg_ne st.vm 10 4 _ (by decide))
      (by rw [hget4, getReg_setReg_ne _ 0 5 _ (by decide), hget3, getReg_setReg_ne _ 0 5 _ (by decide), hget2, getReg_setReg_ne _ 6 5 _ (by decide)]; exact getReg_setReg_ne st.vm 10 5 _ (by decide))
      (by rw [hget4]; exact getReg_setReg_self vm3 0 _ (by simp [vm3, answer, vm2, setReg_size]; exact hsz1) (by decide))
    have hregs : ({ vm4 with cu := vm4.cu - 1 }.setReg 6 (guestFrame st).savedR6 |>.setReg 7 (guestFrame st).savedR7
        |>.setReg 8 (guestFrame st).savedR8 |>.setReg 9 (guestFrame st).savedR9 |>.setReg 10 (guestFrame st).savedR10).regs =
        (st.vm.setReg 0 (st.vm.getReg 1)).regs := by
      refine regs_ext_of_getReg (by simp [vm4, vm3, answer, vm2, vm1, calledVm, setReg_size]) (fun r => ?_)
        (fun i hi => by simp only [vm4, vm3, answer, vm2, vm1, calledVm, VmState.setReg, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; repeat rw [Array.getElem?_setIfInBounds_ne (by simp; omega)])
      rw [hrest r]
      rcases r with ⟨r, hr⟩
      by_cases h0 : r = 0
      · simp only [h0, ↓reduceIte]
        exact (getReg_setReg_self st.vm 0 (st.vm.getReg 1) hsz (by decide)).symm
      · simp only [h0, ↓reduceIte]
        have hne : (0 : UInt8) ≠ r.toUInt8 := fun e => h0 (by
          have := congrArg UInt8.toNat e; rw [toUInt8_toNat_lt (by omega)] at this; exact this.symm)
        rw [getReg_setReg_ne st.vm 0 r.toUInt8 _ hne]
        by_cases h2 : r = 2
        · subst h2; rfl
        · simp only [h2, ↓reduceIte]
          by_cases h4 : r = 4
          · subst h4; rfl
          · simp only [h4, ↓reduceIte]
    have hcuEq : vm4.cu - 1 = st.vm.cu - 15 :=
      (congrArg (· - 1) ((congrArg (· - 1) (int64_sub_sub st.vm.cu 3 10 13 rfl)).trans
        (int64_sub_sub st.vm.cu 13 1 14 rfl))).trans (int64_sub_sub st.vm.cu 14 1 15 rfl)
    refine restore_vm_eq vm4 (st.vm.setReg 0 (st.vm.getReg 1)) (guestFrame st) st.vm.frames
      (st.vm.cu - 15) m' (st.vm.pc + 1) ?_ rfl hcuEq rfl rfl rfl rfl rfl rfl rfl
    exact hregs
  exact .step (gpath_of_step hst0) (.step (gpath_of_step hst1) (.step (gpath_of_step hst2)
    (.step (gpath_of_step hst3) (.step (gpath_of_step hst4) (.refl _)))))

set_option maxHeartbeats 600000 in
/-- Given the specified successful memset answer, the guest wrapper returns in
    six steps with a masked fill byte and a total debit of 16 units. -/
theorem wrapper_set_goes {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {t : UInt32} {m' : GuestMem}
    (hcold : st.coldMidBlock = false) (hsz : 11 ≤ st.vm.regs.size) (hpc : st.vm.pc < ir.numSlots)
    (hop : ir.getSlot st.vm.pc = .callImm t) (hsh : shapeAt ir t.toNat = some .set)
    (hdepth : st.vm.frames.size + 1 < ir.cfg.maxCallDepth) (hcu : 16 ≤ st.vm.cu.toInt)
    (hsys : let vm2 := { ((calledVm ir st t.toNat).setReg 6 (st.vm.getReg 1)).setReg 2 (st.vm.getReg 2 &&& 255) with
              cu := st.vm.cu - 4, pc := t.toNat + 3 }
            sys SYS_SOL_MEMSET vm2 = .cont (answer vm2 m')) :
    GPath ir sys 6 st (PackedIrState.clearWins
      { (st.vm.setReg 2 (st.vm.getReg 2 &&& 255)).setReg 0 (st.vm.getReg 1) with
        cu := st.vm.cu - 16, mem := m', pc := st.vm.pc + 1 }) := by
  have hslots : t.toNat + 5 ≤ ir.numSlots ∧ ir.getSlot (t.toNat + 0) = .alu64Reg .mov 6 1 ∧
      ir.getSlot (t.toNat + 1) = .alu64Imm .and 2 255 ∧ ir.getSlot (t.toNat + 2) = .callSyscall SYS_SOL_MEMSET ∧
      ir.getSlot (t.toNat + 3) = .alu64Reg .mov 0 6 ∧ ir.getSlot (t.toNat + 4) = .exit := by
    unfold shapeAt at hsh; dsimp only at hsh
    split at hsh
    · cases hsh
    · split at hsh
      · cases hsh
      · split at hsh
        · rename_i hc; rcases hc with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
        · split at hsh <;> cases hsh
  obtain ⟨hnum, hs0, hs1, hs2, hs3, hs4⟩ := hslots
  rw [Nat.add_zero] at hs0
  have htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false := by
    rw [hs0]; simp only [show ¬(t.toNat ≥ ir.numSlots) by omega, decide_false, Bool.false_or]; decide
  have hst0 : stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) :=
    X64OpSimCall.guest_callImm (int64_not_le_zero (by omega)) hpc hcold hop htgt (by omega)
  let vm1 := calledVm ir st t.toNat
  have hsz1 : 11 ≤ vm1.regs.size := by simp [vm1, calledVm, setReg_size]; exact hsz
  have hr1_1 : vm1.getReg 1 = st.vm.getReg 1 := getReg_setReg_ne st.vm 10 1 _ (by decide)
  have hcu1 : ¬ (PackedIrState.clearWins vm1).vm.cu ≤ 0 := int64_sub_pos (k := 1) (by omega)
  have hst1 : stepPackedIr ir sys (PackedIrState.clearWins vm1) =
      .cont ((PackedIrState.clearWins { vm1 with cu := vm1.cu - 1 }).setReg 6 (st.vm.getReg 1) (t.toNat + 1)) := by
    rw [step_at (pc := t.toNat) rfl hcu1 (by omega) rfl hs0]
    simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and, PackedIrState.clearWins]
    have : ({ vm1 with cu := vm1.cu - 1 }).getReg 1 = st.vm.getReg 1 := hr1_1
    rw [this]; rfl
  let st1 := (PackedIrState.clearWins { vm1 with cu := vm1.cu - 1 }).setReg 6 (st.vm.getReg 1) (t.toNat + 1)
  have hcu2 : ¬ st1.vm.cu ≤ 0 := by
    have e : st1.vm.cu = st.vm.cu - Int64.ofInt 2 := int64_sub_sub st.vm.cu 1 1 2 rfl
    rw [e]; exact int64_sub_pos (k := 2) (by omega)
  have hr2_1 : st1.vm.getReg 2 = st.vm.getReg 2 := by
    show (vm1.setReg 6 (st.vm.getReg 1)).getReg 2 = _
    rw [getReg_setReg_ne _ 6 2 _ (by decide)]; exact getReg_setReg_ne st.vm 10 2 _ (by decide)
  have h255 : sext32To64 (255 : Int32) = (255 : UInt64) := by decide
  have hst2 : stepPackedIr ir sys st1 =
      .cont ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 }, coldMidBlock := false }.setReg 2 (st.vm.getReg 2 &&& 255) (t.toNat + 2)) := by
    rw [step_at (pc := t.toNat + 1) rfl hcu2 (by omega) rfl hs1]
    simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and, h255]
    have h2' : ({ st1.vm with cu := st1.vm.cu - 1 }).getReg 2 = st.vm.getReg 2 := hr2_1
    have hpc2 : st1.vm.pc + 1 = t.toNat + 2 := rfl
    rw [h2', hpc2]
  let st2 := { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 }, coldMidBlock := false }.setReg 2 (st.vm.getReg 2 &&& 255) (t.toNat + 2)
  let vm2 := { (vm1.setReg 6 (st.vm.getReg 1)).setReg 2 (st.vm.getReg 2 &&& 255) with cu := st.vm.cu - 4, pc := t.toNat + 3 }
  have hcu3 : ¬ st2.vm.cu ≤ 0 := by
    have e : st2.vm.cu = st.vm.cu - Int64.ofInt 3 :=
      (congrArg (· - 1) (int64_sub_sub st.vm.cu 1 1 2 rfl)).trans (int64_sub_sub st.vm.cu 2 1 3 rfl)
    rw [e]; exact int64_sub_pos (k := 3) (by omega)
  have hst3 : stepPackedIr ir sys st2 = .cont (PackedIrState.clearWins (answer vm2 m')) := by
    rw [step_at (pc := t.toNat + 2) rfl hcu3 (by omega) rfl hs2]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
    have hcuEq : vm1.cu - 1 - 1 - 1 = st.vm.cu - 4 :=
      (congrArg (· - 1) ((congrArg (· - 1) (int64_sub_sub st.vm.cu 1 1 2 rfl)).trans
        (int64_sub_sub st.vm.cu 2 1 3 rfl))).trans (int64_sub_sub st.vm.cu 3 1 4 rfl)
    have evm2 : { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } = vm2 := by
      simp only [st2, st1, vm2, PackedIrState.setReg, PackedIrState.clearWins, VmState.setReg, hcuEq]
    rw [evm2, hsys]
  let vm3 := answer vm2 m'
  have hcu4 : ¬ (PackedIrState.clearWins vm3).vm.cu ≤ 0 := by
    show ¬ vm3.cu ≤ 0
    have e : vm3.cu = st.vm.cu - Int64.ofInt 14 := int64_sub_sub st.vm.cu 4 10 14 rfl
    rw [e]; exact int64_sub_pos (k := 14) (by omega)
  have hr6_3 : vm3.getReg 6 = st.vm.getReg 1 := by
    show (vm2.setReg 0 0).getReg 6 = _
    rw [getReg_setReg_ne _ 0 6 _ (by decide)]
    show ((vm1.setReg 6 (st.vm.getReg 1)).setReg 2 _).getReg 6 = _
    rw [getReg_setReg_ne _ 2 6 _ (by decide)]
    exact getReg_setReg_self vm1 6 _ hsz1 (by decide)
  have hst4 : stepPackedIr ir sys (PackedIrState.clearWins vm3) =
      .cont ((PackedIrState.clearWins { vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) (t.toNat + 4)) := by
    rw [step_at (pc := t.toNat + 3) rfl hcu4 (by omega) rfl hs3]
    simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and, PackedIrState.clearWins]
    have : ({ vm3 with cu := vm3.cu - 1 }).getReg 6 = st.vm.getReg 1 := hr6_3
    rw [this]; rfl
  let vm4 := { ({ vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) with pc := t.toNat + 4 }
  have hcu5 : ¬ vm4.cu ≤ 0 := by
    have e : vm4.cu = st.vm.cu - Int64.ofInt 15 :=
      (congrArg (· - 1) (int64_sub_sub st.vm.cu 4 10 14 rfl)).trans (int64_sub_sub st.vm.cu 14 1 15 rfl)
    rw [e]; exact int64_sub_pos (k := 15) (by omega)
  have hst5 : stepPackedIr ir sys ((PackedIrState.clearWins { vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) (t.toNat + 4)) =
      .cont (PackedIrState.clearWins
        { (st.vm.setReg 2 (st.vm.getReg 2 &&& 255)).setReg 0 (st.vm.getReg 1) with
          cu := st.vm.cu - 16, mem := m', pc := st.vm.pc + 1 }) := by
    have hst5_eq : ((PackedIrState.clearWins { vm3 with cu := vm3.cu - 1 }).setReg 0 (st.vm.getReg 1) (t.toNat + 4)) =
        PackedIrState.clearWins vm4 := rfl
    rw [hst5_eq, exit_step_eq (pc := t.toNat + 4) (f := guestFrame st) (fs := st.vm.frames) rfl rfl hcu5 (by omega) hs4]
    refine congrArg (fun v => PackedStepOutcome.cont (PackedIrState.clearWins v)) ?_
    have hsz2 : 11 ≤ vm2.regs.size := by simp [vm2, setReg_size]; exact hsz1
    have hsz4 : 11 ≤ ({ vm4 with cu := vm4.cu - 1 }).regs.size := by simp [vm4, vm3, answer, setReg_size]; exact hsz2
    have hget4 : ∀ k, ({ vm4 with cu := vm4.cu - 1 }).getReg k = (vm3.setReg 0 (st.vm.getReg 1)).getReg k := fun _ => rfl
    have hget3 : ∀ k, vm3.getReg k = (vm2.setReg 0 0).getReg k := fun _ => rfl
    have hget2 : ∀ k, vm2.getReg k = ((vm1.setReg 6 (st.vm.getReg 1)).setReg 2 (st.vm.getReg 2 &&& 255)).getReg k := fun _ => rfl
    have hrest := restore_caller_regs { vm4 with cu := vm4.cu - 1 } st
      (st.vm.getReg 1) (st.vm.getReg 2 &&& 255) (st.vm.getReg 4) hsz4
      (by rw [hget4, getReg_setReg_ne _ 0 1 _ (by decide), hget3, getReg_setReg_ne _ 0 1 _ (by decide), hget2, getReg_setReg_ne _ 2 1 _ (by decide), getReg_setReg_ne _ 6 1 _ (by decide)]; exact hr1_1)
      (by rw [hget4, getReg_setReg_ne _ 0 2 _ (by decide), hget3, getReg_setReg_ne _ 0 2 _ (by decide), hget2]; exact getReg_setReg_self _ 2 _ (by rw [setReg_size]; exact hsz1) (by decide))
      (by rw [hget4, getReg_setReg_ne _ 0 3 _ (by decide), hget3, getReg_setReg_ne _ 0 3 _ (by decide), hget2, getReg_setReg_ne _ 2 3 _ (by decide), getReg_setReg_ne _ 6 3 _ (by decide)]; exact getReg_setReg_ne st.vm 10 3 _ (by decide))
      (by rw [hget4, getReg_setReg_ne _ 0 4 _ (by decide), hget3, getReg_setReg_ne _ 0 4 _ (by decide), hget2, getReg_setReg_ne _ 2 4 _ (by decide), getReg_setReg_ne _ 6 4 _ (by decide)]; exact getReg_setReg_ne st.vm 10 4 _ (by decide))
      (by rw [hget4, getReg_setReg_ne _ 0 5 _ (by decide), hget3, getReg_setReg_ne _ 0 5 _ (by decide), hget2, getReg_setReg_ne _ 2 5 _ (by decide), getReg_setReg_ne _ 6 5 _ (by decide)]; exact getReg_setReg_ne st.vm 10 5 _ (by decide))
      (by rw [hget4]; exact getReg_setReg_self vm3 0 _ (by simp [vm3, answer, setReg_size]; exact hsz2) (by decide))
    have hregs : ({ vm4 with cu := vm4.cu - 1 }.setReg 6 (guestFrame st).savedR6 |>.setReg 7 (guestFrame st).savedR7
        |>.setReg 8 (guestFrame st).savedR8 |>.setReg 9 (guestFrame st).savedR9 |>.setReg 10 (guestFrame st).savedR10).regs =
        ((st.vm.setReg 2 (st.vm.getReg 2 &&& 255)).setReg 0 (st.vm.getReg 1)).regs := by
      refine regs_ext_of_getReg (by simp [vm4, vm3, answer, vm2, vm1, calledVm, setReg_size]) (fun r => ?_)
        (fun i hi => by simp only [vm4, vm3, answer, vm2, vm1, calledVm, VmState.setReg, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; repeat rw [Array.getElem?_setIfInBounds_ne (by simp; omega)])
      rw [hrest r]
      rcases r with ⟨r, hr⟩
      by_cases h0 : r = 0
      · simp only [h0, ↓reduceIte]
        exact (getReg_setReg_self _ 0 _ (by rw [setReg_size]; exact hsz) (by decide)).symm
      · simp only [h0, ↓reduceIte]
        have hne0 : (0 : UInt8) ≠ r.toUInt8 := fun e => h0 (by
          have := congrArg UInt8.toNat e; rw [toUInt8_toNat_lt (by omega)] at this; exact this.symm)
        rw [getReg_setReg_ne _ 0 r.toUInt8 _ hne0]
        by_cases h2 : r = 2
        · simp only [h2, ↓reduceIte]
          exact (getReg_setReg_self st.vm 2 _ hsz (by decide)).symm
        · simp only [h2, ↓reduceIte]
          have hne2 : (2 : UInt8) ≠ r.toUInt8 := fun e => h2 (by
            have := congrArg UInt8.toNat e; rw [toUInt8_toNat_lt (by omega)] at this; exact this.symm)
          rw [getReg_setReg_ne st.vm 2 r.toUInt8 _ hne2]
          by_cases h4 : r = 4
          · subst h4; rfl
          · simp only [h4, ↓reduceIte]
    have hcuEq : vm4.cu - 1 = st.vm.cu - 16 :=
      (congrArg (· - 1) ((congrArg (· - 1) (int64_sub_sub st.vm.cu 4 10 14 rfl)).trans
        (int64_sub_sub st.vm.cu 14 1 15 rfl))).trans (int64_sub_sub st.vm.cu 15 1 16 rfl)
    refine restore_vm_eq vm4 ((st.vm.setReg 2 (st.vm.getReg 2 &&& 255)).setReg 0 (st.vm.getReg 1))
      (guestFrame st) st.vm.frames (st.vm.cu - 16) m' (st.vm.pc + 1) ?_ rfl hcuEq rfl rfl rfl rfl rfl rfl rfl
    exact hregs
  exact .step (gpath_of_step hst0) (.step (gpath_of_step hst1) (.step (gpath_of_step hst2)
    (.step (gpath_of_step hst3) (.step (gpath_of_step hst4) (.step (gpath_of_step hst5) (.refl _))))))

set_option maxHeartbeats 600000 in
/-- Given the result-slot store, successful memcmp answer and result load, either
    accepted wrapper shape returns the sign-extended result with a 19-unit debit. -/
theorem wrapper_cmp_goes {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {t : UInt32} {mem1 mem2 : GuestMem} {res : Int32}
    (hcold : st.coldMidBlock = false) (hsz : 11 ≤ st.vm.regs.size) (hpc : st.vm.pc < ir.numSlots)
    (hop : ir.getSlot st.vm.pc = .callImm t) (hsh : shapeAt ir t.toNat = some .cmp)
    (hbum : ir.version.manualStackFrameBump = false) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hfs : ir.cfg.stackFrameSize = 4096)
    (hdepth : st.vm.frames.size + 1 < ir.cfg.maxCallDepth) (hcu : 19 ≤ st.vm.cu.toInt)
    (hclear : st.vm.mem.storeWithCfg ir.cfg .b4 (st.vm.getReg 10 + 4092) 0 = some mem1)
    (hsys : let vm2 := { (calledVm ir st t.toNat).setReg 4 (st.vm.getReg 10 + 4092) with
              cu := st.vm.cu - 5, mem := mem1, pc := t.toNat + 4 }
            sys SYS_SOL_MEMCMP vm2 = .cont (answer vm2 mem2))
    (hload : mem2.loadWithCfg ir.cfg .b4 (st.vm.getReg 10 + 4092) = some res.toUInt32.toUInt64) :
    ∃ n, GPath ir sys n st (PackedIrState.clearWins
      { (st.vm.setReg 4 (st.vm.getReg 10 + 4092)).setReg 0 (sext32To64 res) with
        cu := st.vm.cu - 19, mem := mem2, pc := st.vm.pc + 1 }) := by
  have hslots : t.toNat + 8 ≤ ir.numSlots ∧
      (ir.getSlot (t.toNat + 0) = .stImm .b4 10 (-4) 0 ∨ ir.getSlot (t.toNat + 0) = .fastFrameStoreImm .b4 (-4) 0) ∧
      ((ir.getSlot (t.toNat + 1) = .alu64Reg .mov 4 10 ∧ ir.getSlot (t.toNat + 2) = .alu64Imm .add 4 (-4)) ∨
       ir.getSlot (t.toNat + 1) = .macroOp .leaImm64 2 2 2 4 10 0 0 ((-4 : Int32).toUInt32) 0) ∧
      ir.getSlot (t.toNat + 3) = .callSyscall SYS_SOL_MEMCMP ∧
      (ir.getSlot (t.toNat + 4) = .ldx .b4 0 10 (-4) ∨ ir.getSlot (t.toNat + 4) = .fastFrameLoad .b4 0 (-4)) ∧
      ((ir.getSlot (t.toNat + 5) = .alu64Imm .lsh 0 32 ∧ ir.getSlot (t.toNat + 6) = .alu64Imm .arsh 0 32) ∨
       ir.getSlot (t.toNat + 5) = .macroOp .sextShift64 2 2 2 0 0 0 0 32 0) ∧
      ir.getSlot (t.toNat + 7) = .exit := by
    unfold shapeAt at hsh; dsimp only at hsh
    split at hsh
    · cases hsh
    · split at hsh
      · cases hsh
      · split at hsh
        · cases hsh
        · split at hsh
          · rename_i hc; exact hc
          · cases hsh
  obtain ⟨hnum, hs0, hs12, hs3, hs4, hs56, hs7⟩ := hslots
  rw [Nat.add_zero] at hs0
  have htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false := by
    rcases hs0 with h | h <;> (rw [h]; simp only [show ¬(t.toNat ≥ ir.numSlots) by omega, decide_false, Bool.false_or]; decide)
  have hst0 : stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) :=
    X64OpSimCall.guest_callImm (int64_not_le_zero (by omega)) hpc hcold hop htgt (by omega)
  let vm1 := calledVm ir st t.toNat
  have hsz1 : 11 ≤ vm1.regs.size := by simp [vm1, calledVm, setReg_size]; exact hsz
  have hbump : callFrameBump ir.version ir.cfg = 4096 := by
    unfold callFrameBump; simp [hbum, hgap, hfs]
  have hr10_1 : vm1.getReg 10 = st.vm.getReg 10 + 4096 := by
    show (st.vm.setReg 10 (st.vm.getReg 10 + callFrameBump ir.version ir.cfg)).getReg 10 = _
    rw [hbump, getReg_setReg_self st.vm 10 _ hsz (by decide)]
  have h4092 : st.vm.getReg 10 + 4096 + sextInt64 (-4 : Int16).toInt = st.vm.getReg 10 + 4092 := by
    have : (4096 : UInt64) + sextInt64 (-4 : Int16).toInt = 4092 := by decide
    rw [UInt64.add_assoc, this]
  have h4092_32 : st.vm.getReg 10 + 4096 + sext32To64 (-4 : Int32) = st.vm.getReg 10 + 4092 := by
    have : (4096 : UInt64) + sext32To64 (-4 : Int32) = 4092 := by decide
    rw [UInt64.add_assoc, this]
  -- Step 1: clear [r10_callee - 4] = [r10_caller + 4092]
  have hcu1 : ¬ (PackedIrState.clearWins vm1).vm.cu ≤ 0 := int64_sub_pos (k := 1) (by omega)
  let st1 : PackedIrState := PackedIrState.clearWins { vm1 with cu := st.vm.cu - 2, mem := mem1, pc := t.toNat + 1 }
  have hst1 : stepPackedIr ir sys (PackedIrState.clearWins vm1) = .cont st1 := by
    have h0' : sext32To64 (0 : Int32) = 0 := by decide
    have hcuEq : vm1.cu - 1 = st.vm.cu - 2 := int64_sub_sub st.vm.cu 1 1 2 rfl
    have hr10' : ({ vm1 with cu := st.vm.cu - 2 }).getReg 10 = st.vm.getReg 10 + 4096 := hr10_1
    have hclear1 : vm1.mem.storeWithCfg ir.cfg .b4 (st.vm.getReg 10 + 4092) 0 = some mem1 := hclear
    rcases hs0 with h | h
    · rw [step_at (pc := t.toNat) rfl hcu1 (by omega) rfl h]
      dsimp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins]
      rw [hcuEq, hr10', h4092, h0', hclear1]; rfl
    · rw [step_at (pc := t.toNat) rfl hcu1 (by omega) rfl h]
      dsimp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins]
      rw [hcuEq, hr10', h4092, h0', hclear1]; rfl
  -- Step 2: compute r4 := r10_caller + 4092 (either 2 slots or leaImm64 macro)
  let st2 : PackedIrState := PackedIrState.clearWins
    { vm1.setReg 4 (st.vm.getReg 10 + 4092) with cu := st.vm.cu - 4, mem := mem1, pc := t.toNat + 3 }
  have hp12 : ∃ n12, GPath ir sys n12 st1 st2 := by
    have hcu2a : ¬ st1.vm.cu ≤ 0 := int64_sub_pos (k := 2) (by omega)
    rcases hs12 with ⟨h1, h2⟩ | hm
    · have ha : stepPackedIr ir sys st1 =
          .cont (PackedIrState.clearWins { vm1.setReg 4 (st.vm.getReg 10 + 4096) with cu := st.vm.cu - 3, mem := mem1, pc := t.toNat + 2 }) := by
        rw [step_at (pc := t.toNat + 1) rfl hcu2a (by omega) rfl h1]
        have hcuEq : (st.vm.cu - 2) - 1 = st.vm.cu - 3 := int64_sub_sub st.vm.cu 2 1 3 rfl
        dsimp only [stepOpView, evalAlu64, IrOpView.slotSpan, st1, PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
        rw [hcuEq]
        have hr10'' : ({ vm1 with cu := st.vm.cu - 3, mem := mem1, pc := t.toNat + 1 }).getReg 10 = st.vm.getReg 10 + 4096 := hr10_1
        rw [hr10'']; rfl
      have hcu2b : ¬ (PackedIrState.clearWins { vm1.setReg 4 (st.vm.getReg 10 + 4096) with cu := st.vm.cu - 3, mem := mem1, pc := t.toNat + 2 }).vm.cu ≤ 0 :=
        int64_sub_pos (k := 3) (by omega)
      have hb : stepPackedIr ir sys (PackedIrState.clearWins { vm1.setReg 4 (st.vm.getReg 10 + 4096) with cu := st.vm.cu - 3, mem := mem1, pc := t.toNat + 2 }) =
          .cont st2 := by
        rw [step_at (pc := t.toNat + 2) rfl hcu2b (by omega) rfl h2]
        have hcuEq : (st.vm.cu - 3) - 1 = st.vm.cu - 4 := int64_sub_sub st.vm.cu 3 1 4 rfl
        have hr4 : ({ vm1.setReg 4 (st.vm.getReg 10 + 4096) with cu := st.vm.cu - 4, mem := mem1, pc := t.toNat + 2 }).getReg 4 = st.vm.getReg 10 + 4096 :=
          getReg_setReg_self vm1 4 _ hsz1 (by decide)
        have hss : ((vm1.setReg 4 (st.vm.getReg 10 + 4096)).setReg 4 (st.vm.getReg 10 + 4092)).regs =
            (vm1.setReg 4 (st.vm.getReg 10 + 4092)).regs := by
          refine regs_ext_of_getReg (by simp [setReg_size]) (fun r => ?_)
            (fun i hi => by simp only [VmState.setReg, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; repeat rw [Array.getElem?_setIfInBounds_ne (by simp; omega)])
          rcases r with ⟨r, hr⟩
          by_cases h4 : r = 4
          · subst h4; show ((vm1.setReg 4 _).setReg 4 _).getReg 4 = (vm1.setReg 4 _).getReg 4
            rw [getReg_setReg_self _ 4 _ (by rw [setReg_size]; exact hsz1) (by decide),
              getReg_setReg_self _ 4 _ hsz1 (by decide)]
          · have hne : (4 : UInt8) ≠ r.toUInt8 := fun e => h4 (by
              have := congrArg UInt8.toNat e; rw [toUInt8_toNat_lt (by omega)] at this; exact this.symm)
            rw [getReg_setReg_ne _ 4 _ _ hne, getReg_setReg_ne _ 4 _ _ hne, getReg_setReg_ne _ 4 _ _ hne]
        dsimp only [stepOpView, evalAlu64, IrOpView.slotSpan, PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
        rw [hcuEq, hr4, h4092_32]
        exact congrArg (fun r => PackedStepOutcome.cont (PackedIrState.clearWins { vm1 with regs := r, cu := st.vm.cu - 4, mem := mem1, pc := t.toNat + 3 })) hss
      exact ⟨2, .step (gpath_of_step ha) (.step (gpath_of_step hb) (.refl _))⟩
    · have ha : ∃ sh, stepPackedIr ir sys st1 = .contSpan 1 st2 sh := by
        rw [step_at (pc := t.toNat + 1) rfl hcu2a (by omega) rfl hm]
        have hdec : decodeMacroCu 2 = 2 := rfl
        have hm12 : Nat.max 1 2 = 2 := rfl
        have hsp2 : (if (2 : UInt8) == 0 then 1 else (2 : UInt8).toNat) = 2 := by decide
        have hnotlt : ¬ (st1.vm.cu.toInt < ((Nat.max 1 2 : Nat) : Int)) := by
          have he : st1.vm.cu = st.vm.cu - Int64.ofInt (2 : Nat) := rfl
          rw [he, hm12, int64_sub_toInt (k := 2) (by omega)]; omega
        dsimp only [stepOpView, stepMacroOp, stepMacroFixed, stepMacroCond]
        rw [hdec, ite_eq_right hnotlt, ite_eq_right (show ¬ (Nat.max 1 2 ≤ 1) by decide), hsp2]
        have hcuEq : (st.vm.cu - 2) - Int64.ofInt (2 : Nat) = st.vm.cu - 4 := int64_sub_sub st.vm.cu 2 2 4 rfl
        have hi4 : Int32.ofUInt32 (-4 : Int32).toUInt32 = (-4 : Int32) := by decide
        have hr10' : st1.vm.getReg 10 = st.vm.getReg 10 + 4096 := hr10_1
        refine ⟨fun j => { st1.vm with cu := st1.vm.cu - Int64.ofInt j, pc := st1.vm.pc + j }, ?_⟩
        rw [hr10', hi4, h4092_32]
        dsimp only [st1, st2, PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
        rw [hcuEq]; rfl
      obtain ⟨sh, hsp⟩ := ha
      exact ⟨2, GPath.step (c := 2) (.inr ⟨sh, hsp, by decide⟩) (.refl _)⟩
  -- Step 3: callSyscall SYS_SOL_MEMCMP
  let vm2 := { vm1.setReg 4 (st.vm.getReg 10 + 4092) with cu := st.vm.cu - 5, mem := mem1, pc := t.toNat + 4 }
  have hcu3 : ¬ st2.vm.cu ≤ 0 := int64_sub_pos (k := 4) (by omega)
  have hst3 : stepPackedIr ir sys st2 = .cont (PackedIrState.clearWins (answer vm2 mem2)) := by
    rw [step_at (pc := t.toNat + 3) rfl hcu3 (by omega) rfl hs3]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
    have hcuEq : (st.vm.cu - 4) - 1 = st.vm.cu - 5 := int64_sub_sub st.vm.cu 4 1 5 rfl
    have evm2 : { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } = vm2 := by
      dsimp only [st2, vm2, PackedIrState.clearWins]; rw [hcuEq]
    rw [evm2, hsys]
  -- Step 4: load result word from [r10_callee - 4] = [r10_caller + 4092]
  let vm3 := answer vm2 mem2
  have hcu4 : ¬ (PackedIrState.clearWins vm3).vm.cu ≤ 0 := by
    show ¬ vm3.cu ≤ 0
    have e : vm3.cu = st.vm.cu - Int64.ofInt 15 := int64_sub_sub st.vm.cu 5 10 15 rfl
    rw [e]; exact int64_sub_pos (k := 15) (by omega)
  have hr10_3 : vm3.getReg 10 = st.vm.getReg 10 + 4096 := by
    show (vm2.setReg 0 0).getReg 10 = _
    rw [getReg_setReg_ne _ 0 10 _ (by decide)]
    show (vm1.setReg 4 _).getReg 10 = _
    rw [getReg_setReg_ne _ 4 10 _ (by decide)]
    exact hr10_1
  let st4 : PackedIrState := PackedIrState.clearWins
    { vm3.setReg 0 res.toUInt32.toUInt64 with cu := st.vm.cu - 16, pc := t.toNat + 5 }
  have hst4 : stepPackedIr ir sys (PackedIrState.clearWins vm3) = .cont st4 := by
    have hcuEq : vm3.cu - 1 = st.vm.cu - 16 :=
      (congrArg (· - 1) (int64_sub_sub st.vm.cu 5 10 15 rfl)).trans (int64_sub_sub st.vm.cu 15 1 16 rfl)
    have hr10' : ({ vm3 with cu := st.vm.cu - 16 }).getReg 10 = st.vm.getReg 10 + 4096 := hr10_3
    have hload3 : vm3.mem.loadWithCfg ir.cfg .b4 (st.vm.getReg 10 + 4092) = some res.toUInt32.toUInt64 := hload
    rcases hs4 with h | h
    · rw [step_at (pc := t.toNat + 4) rfl hcu4 (by omega) rfl h]
      dsimp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, st4, PackedIrState.setReg, PackedIrState.invalidateWin]
      rw [hcuEq, hr10', h4092, hload3]; rfl
    · rw [step_at (pc := t.toNat + 4) rfl hcu4 (by omega) rfl h]
      dsimp only [stepOpView, IrOpView.slotSpan, PackedIrState.clearWins, st4, PackedIrState.setReg, PackedIrState.invalidateWin]
      rw [hcuEq, hr10', h4092, hload3]; rfl
  -- Step 5: sign-extend r0 (either lsh+arsh or sextShift64 macro)
  let vm5 := { vm3.setReg 0 (sext32To64 res) with cu := st.vm.cu - 18, pc := t.toNat + 7 }
  let st5 : PackedIrState := PackedIrState.clearWins vm5
  have hsz3 : 11 ≤ vm3.regs.size := by simp [vm3, answer, vm2, setReg_size]; exact hsz1
  have hp56 : ∃ n56, GPath ir sys n56 st4 st5 := by
    have hcu5a : ¬ st4.vm.cu ≤ 0 := int64_sub_pos (k := 16) (by omega)
    have hr0_4 : st4.vm.getReg 0 = res.toUInt32.toUInt64 := getReg_setReg_self vm3 0 _ hsz3 (by decide)
    have hss : ∀ v1 v2, ((vm3.setReg 0 v1).setReg 0 v2).regs = (vm3.setReg 0 v2).regs := by
      intro v1 v2
      refine regs_ext_of_getReg (by simp [setReg_size]) (fun r => ?_)
        (fun i hi => by simp only [VmState.setReg, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; repeat rw [Array.getElem?_setIfInBounds_ne (by simp; omega)])
      rcases r with ⟨r, hr⟩
      by_cases h0 : r = 0
      · subst h0; show ((vm3.setReg 0 v1).setReg 0 v2).getReg 0 = (vm3.setReg 0 v2).getReg 0
        rw [getReg_setReg_self _ 0 _ (by rw [setReg_size]; exact hsz3) (by decide),
          getReg_setReg_self _ 0 _ hsz3 (by decide)]
      · have hne : (0 : UInt8) ≠ r.toUInt8 := fun e => h0 (by
          have := congrArg UInt8.toNat e; rw [toUInt8_toNat_lt (by omega)] at this; exact this.symm)
        rw [getReg_setReg_ne _ 0 _ _ hne, getReg_setReg_ne _ 0 _ _ hne, getReg_setReg_ne _ 0 _ _ hne]
    rcases hs56 with ⟨h5, h6⟩ | hm
    · have h32 : sext32To64 (32 : Int32) = 32 := by decide
      have h32m : ((32 : UInt64) &&& 63) = 32 := by decide
      have ha : stepPackedIr ir sys st4 =
          .cont (PackedIrState.clearWins { vm3.setReg 0 (res.toUInt32.toUInt64 <<< 32) with cu := st.vm.cu - 17, pc := t.toNat + 6 }) := by
        rw [step_at (pc := t.toNat + 5) rfl hcu5a (by omega) rfl h5]
        have hcuEq : (st.vm.cu - 16) - 1 = st.vm.cu - 17 := int64_sub_sub st.vm.cu 16 1 17 rfl
        dsimp only [stepOpView, evalAlu64, IrOpView.slotSpan, st4, PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
        rw [hcuEq, h32, h32m]
        have hr0'' : ({ vm3.setReg 0 res.toUInt32.toUInt64 with cu := st.vm.cu - 17, pc := t.toNat + 5 }).getReg 0 = res.toUInt32.toUInt64 := hr0_4
        rw [hr0'']
        exact congrArg (fun v => PackedStepOutcome.cont (PackedIrState.clearWins v))
          (setReg2_vm_eq' vm3 0 _ _ (t.toNat + 5) (t.toNat + 6) (st.vm.cu - 17) (hss _ _))
      have hcu5b : ¬ (PackedIrState.clearWins { vm3.setReg 0 (res.toUInt32.toUInt64 <<< 32) with cu := st.vm.cu - 17, pc := t.toNat + 6 }).vm.cu ≤ 0 :=
        int64_sub_pos (k := 17) (by omega)
      have hb : stepPackedIr ir sys (PackedIrState.clearWins { vm3.setReg 0 (res.toUInt32.toUInt64 <<< 32) with cu := st.vm.cu - 17, pc := t.toNat + 6 }) =
          .cont st5 := by
        rw [step_at (pc := t.toNat + 6) rfl hcu5b (by omega) rfl h6]
        have hcuEq : (st.vm.cu - 17) - 1 = st.vm.cu - 18 := int64_sub_sub st.vm.cu 17 1 18 rfl
        have hr0' : ({ vm3.setReg 0 (res.toUInt32.toUInt64 <<< 32) with cu := st.vm.cu - 18, pc := t.toNat + 6 }).getReg 0 = res.toUInt32.toUInt64 <<< 32 :=
          getReg_setReg_self vm3 0 _ hsz3 (by decide)
        dsimp only [stepOpView, evalAlu64, IrOpView.slotSpan, st5, PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
        rw [hcuEq, hr0', h32, arsh64_sext32]
        exact congrArg (fun v => PackedStepOutcome.cont (PackedIrState.clearWins v))
          (setReg2_vm_eq' vm3 0 _ _ (t.toNat + 6) (t.toNat + 7) (st.vm.cu - 18) (hss _ _))
      exact ⟨2, .step (gpath_of_step ha) (.step (gpath_of_step hb) (.refl _))⟩
    · have ha : ∃ sh, stepPackedIr ir sys st4 = .contSpan 1 st5 sh := by
        rw [step_at (pc := t.toNat + 5) rfl hcu5a (by omega) rfl hm]
        have hdec : decodeMacroCu 2 = 2 := rfl
        have hm12 : Nat.max 1 2 = 2 := rfl
        have hsp2 : (if (2 : UInt8) == 0 then 1 else (2 : UInt8).toNat) = 2 := by decide
        have hnotlt : ¬ (st4.vm.cu.toInt < ((Nat.max 1 2 : Nat) : Int)) := by
          have he : st4.vm.cu = st.vm.cu - Int64.ofInt (16 : Nat) := rfl
          rw [he, hm12, int64_sub_toInt (k := 16) (by omega)]; omega
        dsimp only [stepOpView, stepMacroOp, stepMacroFixed, stepMacroCond]
        rw [hdec, ite_eq_right hnotlt, ite_eq_right (show ¬ (Nat.max 1 2 ≤ 1) by decide), hsp2]
        refine ⟨fun j => { st4.vm with cu := st4.vm.cu - Int64.ofInt j, pc := st4.vm.pc + j }, ?_⟩
        have hcuEq : (st.vm.cu - 16) - Int64.ofInt (2 : Nat) = st.vm.cu - 18 := int64_sub_sub st.vm.cu 16 2 18 rfl
        have hsh32 : UInt64.ofNat (64 - (32 : UInt32).toNat) = 32 := by decide
        rw [hr0_4, hsh32, arsh64_sext32]
        dsimp only [st4, st5, PackedIrState.clearWins, PackedIrState.setReg, PackedIrState.invalidateWin]
        rw [hcuEq]
        exact congrArg (fun v => PackedStepOutcome.contSpan 1 (PackedIrState.clearWins v) _)
          (setReg2_vm_eq' vm3 0 _ _ (t.toNat + 5) (t.toNat + 7) (st.vm.cu - 18) (hss _ _))
      obtain ⟨sh, hsp⟩ := ha
      exact ⟨2, GPath.step (c := 2) (.inr ⟨sh, hsp, by decide⟩) (.refl _)⟩
  -- Step 6: exit
  have hcu6 : ¬ vm5.cu ≤ 0 := int64_sub_pos (k := 18) (by omega)
  have hst6 : stepPackedIr ir sys st5 =
      .cont (PackedIrState.clearWins
        { (st.vm.setReg 4 (st.vm.getReg 10 + 4092)).setReg 0 (sext32To64 res) with
          cu := st.vm.cu - 19, mem := mem2, pc := st.vm.pc + 1 }) := by
    change stepPackedIr ir sys (PackedIrState.clearWins vm5) = _
    rw [exit_step_eq (vm := vm5) (pc := t.toNat + 7) (f := guestFrame st) (fs := st.vm.frames) rfl rfl hcu6 (by omega) hs7]
    refine congrArg (fun v => PackedStepOutcome.cont (PackedIrState.clearWins v)) ?_
    have hsz5 : 11 ≤ ({ vm5 with cu := vm5.cu - 1 }).regs.size := by simp [vm5, setReg_size]; exact hsz3
    have hget5 : ∀ k, ({ vm5 with cu := vm5.cu - 1 }).getReg k = (vm3.setReg 0 (sext32To64 res)).getReg k := fun _ => rfl
    have hget3 : ∀ k, vm3.getReg k = (vm2.setReg 0 0).getReg k := fun _ => rfl
    have hget2 : ∀ k, vm2.getReg k = (vm1.setReg 4 (st.vm.getReg 10 + 4092)).getReg k := fun _ => rfl
    have hrest := restore_caller_regs { vm5 with cu := vm5.cu - 1 } st
      (sext32To64 res) (st.vm.getReg 2) (st.vm.getReg 10 + 4092) hsz5
      (by rw [hget5, getReg_setReg_ne _ 0 1 _ (by decide), hget3, getReg_setReg_ne _ 0 1 _ (by decide), hget2, getReg_setReg_ne _ 4 1 _ (by decide)]; exact getReg_setReg_ne st.vm 10 1 _ (by decide))
      (by rw [hget5, getReg_setReg_ne _ 0 2 _ (by decide), hget3, getReg_setReg_ne _ 0 2 _ (by decide), hget2, getReg_setReg_ne _ 4 2 _ (by decide)]; exact getReg_setReg_ne st.vm 10 2 _ (by decide))
      (by rw [hget5, getReg_setReg_ne _ 0 3 _ (by decide), hget3, getReg_setReg_ne _ 0 3 _ (by decide), hget2, getReg_setReg_ne _ 4 3 _ (by decide)]; exact getReg_setReg_ne st.vm 10 3 _ (by decide))
      (by rw [hget5, getReg_setReg_ne _ 0 4 _ (by decide), hget3, getReg_setReg_ne _ 0 4 _ (by decide), hget2]; exact getReg_setReg_self vm1 4 _ hsz1 (by decide))
      (by rw [hget5, getReg_setReg_ne _ 0 5 _ (by decide), hget3, getReg_setReg_ne _ 0 5 _ (by decide), hget2, getReg_setReg_ne _ 4 5 _ (by decide)]; exact getReg_setReg_ne st.vm 10 5 _ (by decide))
      (by rw [hget5]; exact getReg_setReg_self vm3 0 _ hsz3 (by decide))
    have hregs : ({ vm5 with cu := vm5.cu - 1 }.setReg 6 (guestFrame st).savedR6 |>.setReg 7 (guestFrame st).savedR7
        |>.setReg 8 (guestFrame st).savedR8 |>.setReg 9 (guestFrame st).savedR9 |>.setReg 10 (guestFrame st).savedR10).regs =
        ((st.vm.setReg 4 (st.vm.getReg 10 + 4092)).setReg 0 (sext32To64 res)).regs := by
      refine regs_ext_of_getReg (by simp [vm5, vm3, answer, vm2, vm1, calledVm, setReg_size]) (fun r => ?_)
        (fun i hi => by simp only [vm5, vm3, answer, vm2, vm1, calledVm, VmState.setReg, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; repeat rw [Array.getElem?_setIfInBounds_ne (by simp; omega)])
      rw [hrest r]
      rcases r with ⟨r, hr⟩
      by_cases h0 : r = 0
      · simp only [h0, ↓reduceIte]
        exact (getReg_setReg_self _ 0 _ (by rw [setReg_size]; exact hsz) (by decide)).symm
      · simp only [h0, ↓reduceIte]
        have hne0 : (0 : UInt8) ≠ r.toUInt8 := fun e => h0 (by
          have := congrArg UInt8.toNat e; rw [toUInt8_toNat_lt (by omega)] at this; exact this.symm)
        rw [getReg_setReg_ne _ 0 r.toUInt8 _ hne0]
        by_cases h2 : r = 2
        · simp only [h2, ↓reduceIte]
          exact (getReg_setReg_ne st.vm 4 2 _ (by decide)).symm
        · simp only [h2, ↓reduceIte]
          by_cases h4 : r = 4
          · simp only [h4, ↓reduceIte]
            exact (getReg_setReg_self st.vm 4 _ hsz (by decide)).symm
          · simp only [h4, ↓reduceIte]
            have hne4 : (4 : UInt8) ≠ r.toUInt8 := fun e => h4 (by
              have := congrArg UInt8.toNat e; rw [toUInt8_toNat_lt (by omega)] at this; exact this.symm)
            exact (getReg_setReg_ne st.vm 4 r.toUInt8 _ hne4).symm
    have hcuEq : vm5.cu - 1 = st.vm.cu - 19 := int64_sub_sub st.vm.cu 18 1 19 rfl
    exact restore_vm_eq vm5 ((st.vm.setReg 4 (st.vm.getReg 10 + 4092)).setReg 0 (sext32To64 res))
      (guestFrame st) st.vm.frames (st.vm.cu - 19) mem2 (st.vm.pc + 1) hregs rfl hcuEq rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨n12, gp12⟩ := hp12
  obtain ⟨n56, gp56⟩ := hp56
  exact ⟨_, .step (gpath_of_step hst0) (.step (gpath_of_step hst1)
    (gpath_trans gp12 (.step (gpath_of_step hst3) (.step (gpath_of_step hst4)
      (gpath_trans gp56 (.step (gpath_of_step hst6) (.refl _)))))))⟩

#trjitt_verify_axioms valsHold_start
#trjitt_verify_axioms valuesAt_step
#trjitt_verify_axioms sideOf_frame_bounds
#trjitt_verify_axioms disjoint_sound
#trjitt_verify_axioms after_sound
#trjitt_verify_axioms valsHold_step
#trjitt_verify_axioms wrapper_copy_goes
#trjitt_verify_axioms wrapper_set_goes
#trjitt_verify_axioms wrapper_cmp_goes

end Trjitt.Backend.X64MemCall
