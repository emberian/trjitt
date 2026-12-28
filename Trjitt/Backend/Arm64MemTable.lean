-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64WinCheck

/-!
# A slice inside a table entry

`entry_win`: when the low half of an address and the length stay below the limit of its band's entry, the entry's base plus the
address is the host address of a slice of that region (`WinPtr`).
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.BitVecBridges Trjitt.Backend.X64EmitOps
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.X64OpSimMem (WinPtr)

set_option autoImplicit false

/-! ## Bit fields -/

theorem high32 (x : BitVec 64) : (evalUbfx64 (.ofBitVec x) 32 32).toBitVec = BitVec.ofNat 64 (x.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  show ((x >>> (32#64 % 64)) &&& ((1#64 <<< (32#64 % 64)) - 1#64)).toNat = _
  rw [show (1#64 <<< (32#64 % 64)) - 1#64 = BitVec.ofNat 64 (2 ^ 32 - 1) by decide, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (32#64 % 64 : BitVec 64) = 32#64 by decide, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt (show 2 ^ 32 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem low_bits (x : BitVec 64) {w : Nat} (hw : w < 64) (hw' : ∀ h : w < 64, (((1 : UInt64) <<< UInt64.ofNat w) - 1).toNat = 2 ^ w - 1) :
    (evalUbfx64 (.ofBitVec x) 0 w).toBitVec = BitVec.ofNat 64 (x.toNat % 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  show (((UInt64.ofBitVec x) >>> UInt64.ofNat 0) &&& (((1 : UInt64) <<< UInt64.ofNat w) - 1)).toNat = _
  rw [UInt64.toNat_and, hw' hw, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have h0 : ((UInt64.ofBitVec x) >>> UInt64.ofNat 0).toNat = x.toNat := by
    rw [UInt64.toNat_shiftRight]; rfl
  rw [h0, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]

theorem low32 (x : BitVec 64) : (evalUbfx64 (.ofBitVec x) 0 32).toBitVec = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := low_bits x (by decide) (by decide)
theorem low8 (x : BitVec 64) : (evalUbfx64 (.ofBitVec x) 0 8).toBitVec = BitVec.ofNat 64 (x.toNat % 2 ^ 8) := low_bits x (by decide) (by decide)
theorem low2 (x : BitVec 64) : (evalUbfx64 (.ofBitVec x) 0 2).toBitVec = BitVec.ofNat 64 (x.toNat % 2 ^ 2) := low_bits x (by decide) (by decide)

/-! ## The tables -/

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}

/-- An activation whose regions are where `L` has them. -/
def arenaFor (a : NativeArena) (L : HostLayout) : NativeArena :=
  { a with rodataPtr := L.flatPtr .rodata, stackPtr := L.flatPtr .stack, heapPtr := L.flatPtr .heap, inputPtr := L.flatPtr .input }

theorem arenaFor_ptr (a : NativeArena) (L : HostLayout) (rid : MemRegionId) : L.flatPtr rid = (arenaFor a L).regionPtr rid := by cases rid <;> rfl

theorem canon_nat {tag : Nat} (h : tag < 5) : (canonicalTagVaddr tag).toNat = tag * 2 ^ 32 := by
  have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A slice inside a table entry is a slice of that region.** `adj` and `lim` are the entry of the band of `va`, which may stop short of the
    region. -/
theorem entry_win {wr : Bool} {cfg : AgaveConfig} {a : NativeArena} (hp : ∀ rid, L.flatPtr rid = a.regionPtr rid) {va n : Nat} (ht : va / 2 ^ 32 < 5) (hn : 0 < n)
    {adj lim : BitVec 64} (h1 : (mkRegionTableEntry ver cfg a m wr (va / 2 ^ 32)).effLen ≠ 0 → adj = (mkRegionTableEntry ver cfg a m wr (va / 2 ^ 32)).adjBase)
    (h2 : lim.toNat ≤ (mkRegionTableEntry ver cfg a m wr (va / 2 ^ 32)).effLen.toBitVec.toNat) (hl : va % 2 ^ 32 + n ≤ lim.toNat) :
    WinPtr L m va n wr (adj + BitVec.ofNat 64 va) := by
  have hne : (mkRegionTableEntry ver cfg a m wr (va / 2 ^ 32)).effLen ≠ 0 := by
    intro h; rw [h] at h2; have : (0 : UInt64).toBitVec.toNat = 0 := rfl; omega
  rw [h1 hne]
  replace hl := Nat.le_trans hl h2
  clear h1 h2
  unfold mkRegionTableEntry at hl ⊢
  cases hr : tagToRegion? ver (va / 2 ^ 32) with
  | none => rw [hr] at hl; have : (0 : UInt64).toBitVec.toNat = 0 := rfl; dsimp only at hl; omega
  | some rid =>
    rw [hr] at hl
    dsimp only at hl ⊢
    split at hl
    · next h =>
      rw [ite_eq_left h]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨w, -⟩, b⟩, z⟩ := h
      have hc := canon_nat ht
      have hb : (getRegion m rid).vaddr.toNat = va / 2 ^ 32 * 2 ^ 32 := by rw [b]; exact hc
      have hz : (UInt64.ofNat (getRegion m rid).data.size).toBitVec.toNat = (getRegion m rid).data.size := by
        show (UInt64.ofNat _).toNat = _
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      rw [hz] at hl
      refine .flat rid (by omega) (by omega) (fun hw => ?_) ?_
      · rcases w with w | w
        · rw [hw] at w; cases w
        · exact w.1
      · rw [hp]
        have e : BitVec.ofNat 64 va = (canonicalTagVaddr (va / 2 ^ 32)).toBitVec + BitVec.ofNat 64 (va - (getRegion m rid).vaddr.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (canonicalTagVaddr (va / 2 ^ 32)).toBitVec.toNat = _ from hc, hb]
          omega
        rw [e, ← BitVec.add_assoc, BitVec.sub_add_cancel]
        rfl
    · have : (0 : UInt64).toBitVec.toNat = 0 := rfl
      dsimp only at hl; omega

/-- A four-byte write can end exactly at the limit of the heap entry. -/
theorem heap_entry_last_word :
    let L : HostLayout := ⟨fun _ => 0x8000, fun _ => 8, fun _ => 0, 0, 0,
      fun _ => ⟨0, 0, 0, 0⟩, fun _ => .table⟩
    let mem := { (default : GuestMem) with heap := ⟨0x300000000, ⟨#[0,1,2,3,4,5,6,7]⟩, true⟩ }
    WinPtr L mem 0x300000004 4 true 0x8004#64 := by
  intro L mem
  exact entry_win (ver := .v3) (cfg := {}) (m := mem) (va := 0x300000004) (n := 4)
    (wr := true) (adj := 0x8000#64 - 0x300000000#64) (lim := 8#64)
    (arenaFor_ptr default L) (by decide) (by decide) (fun _ => rfl) (by decide) (by decide)

#trjitt_verify_axioms entry_win
#trjitt_verify_axioms high32
#trjitt_verify_axioms low32

end Trjitt.Backend.Arm64MemRoutine
