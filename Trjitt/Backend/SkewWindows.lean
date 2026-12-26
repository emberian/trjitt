-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewHost
import Trjitt.Backend.X64OpSimWinGuard
import Trjitt.Backend.Arm64LoadLazy
import Trjitt.Backend.X64LoadHelperProofs

/-! Windows across an in-place materialization. Keeping flat pointers alone
does not preserve a cached account pointer across arbitrary table replacement.
The row-opening transition preserves every prior pointer, including writable
ones. The read lemmas below also apply to a freshly acquired window after a
callback that moved the account. -/

namespace Trjitt.Backend.X64OpSimMem
open Sbpf Emit.MemAndCallSim X64HostOracle X64StoreFault
open ZellicX86 (Addr State Features)
open Trjitt.Tactics.ZellicX86Sim

instance (C : Capacity) : X64OpSimWinGuard.WindowBounds (SkewTableOk C) where
  bound h := h.logical.opened

instance (C : Capacity) : X64OpSimWinGuard.WindowBounds (X64ServingHost.LazyReader.ReadMap C) where
  bound h := h.skew.logical.opened

variable {P : HostLayout → GuestMem → Prop} [ReadableTable P] {L : HostLayout}
  {m : GuestMem} {va n δ : Nat} {wr : Bool} {p : Addr} {w : MemWidth}
  {a : UInt64} {ver : Version}

theorem WinPtr.openRow (h : WinPtr L m va n wr p) (C : Capacity) (c : Nat) :
    WinPtr (L.openRow C c) m va n wr p := by
  cases h with
  | flat r lo hi perm ptr => exact .flat r lo hi perm ptr
  | ext k hk lo stop perm ptr =>
    refine .ext k hk lo ?_ perm ptr
    apply Nat.le_trans stop
    simp only [HostLayout.openRow]
    split
    · exact (L.ext k).len_le C
    · exact Nat.le_refl _

theorem WinPtr.translate {env : HostEnv} {cfg : AgaveConfig} {feat : Features} {s : State}
    (h : WinPtr L m va n wr p) (hm : GuestMapped ver feat env L m s P)
    (hg : cfg.enableStackFrameGaps = false) (fit : δ + w.bytes.toNat ≤ n)
    (ha : a.toNat = va + δ) :
    LoadTranslated ver feat cfg env L m w a (Addr.add p δ) s P := by
  have sub : WinPtr L m a.toNat w.bytes.toNat false (Addr.add p δ) := by
    rw [ha]; exact h.sub fit (by simp) rfl
  cases sub with
  | flat rid lo stop _ ptr => rw [ptr]; exact loadTranslated_flat hm hg ⟨lo, stop⟩
  | ext k hk lo stop _ ptr =>
    have val := loadTranslated_ext (w := w) hm hg hk lo stop
    rw [toBitVec_sub_eq lo] at val
    rw [ptr]; exact val

/-- Two loads using the same window, with a host opening a row between them.
The second translation reads its bytes under the new layout. -/
theorem WinPtr.pair {env : HostEnv} {cfg : AgaveConfig} {feat : Features} {s t : State}
    {C : Capacity} {k : Nat} {b : UInt64}
    (h : WinPtr L m va n wr p)
    (hs : GuestMapped ver feat env L m s P)
    (ht : GuestMapped ver feat env (L.openRow C k) m t P)
    (hg : cfg.enableStackFrameGaps = false) (fit : δ + 16 ≤ n)
    (ha : a.toNat = va + δ) (hb : b.toNat = va + (δ + 8)) :
    LoadTranslated ver feat cfg env L m .b8 a (Addr.add p δ) s P ∧
    LoadTranslated ver feat cfg env (L.openRow C k) m .b8 b (p.add (δ + 8)) t P :=
  ⟨h.translate hs hg (by change δ + 8 ≤ n; omega) ha,
   (h.openRow C k).translate ht hg (by change δ + 8 + 8 ≤ n; omega) hb⟩

open Arm64SlowMem in
theorem WinPtr.read_arm {env : Arm64HostOracle.HostEnv} {s : ArmState}
    (h : WinPtr L m va n wr p) (hm : Arm64HostOracle.GuestMapped ver env L m s P)
    (fit : δ + w.bytes.toNat ≤ n) (ha : a.toNat = va + δ) :
    ∃ v, m.load w a = some v ∧
      (read_mem_bytes w.bytes.toNat (Addr.add p δ) s).setWidth 64 = v.toBitVec := by
  have sub : WinPtr L m a.toNat w.bytes.toNat false (Addr.add p δ) := by
    rw [ha]; exact h.sub fit (by simp) rfl
  have hit : (∃ r, X64StoreFaultGuest.Within (getRegion m r) a w.bytes.toNat ∧
      Addr.add p δ = L.flatPtr r + BitVec.ofNat 64 (a.toNat - (getRegion m r).vaddr.toNat)) ∨
      ∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ a.toNat ∧
        a.toNat - (L.ext i).vmAddr.toNat + w.bytes.toNat ≤ (L.ext i).len.toNat ∧
        Addr.add p δ = (L.ext i).hostPtr + (a.toBitVec - (L.ext i).vmAddr) := by
    cases sub with
    | flat r lo stop _ ptr => exact .inl ⟨r, ⟨lo, stop⟩, ptr⟩
    | ext k hk lo stop _ ptr => exact .inr ⟨k, hk, lo, stop, by rw [toBitVec_sub_eq lo]; exact ptr⟩
  have ne := armLoadOut_ne_zero hm (X64StoreFaultGuest.memWidth_bytes_pos w) hit
  have out : ArmLoadOut L m a w.bytes.toNat (Addr.add p δ) := hit.imp_right Or.inl
  rcases armLoadOut_settled hm w a (fun _ => ne) out with ⟨z, _⟩ | ⟨_, q, hq, bound, load, ptr⟩
  · exact absurd z ne
  refine ⟨_, load, ?_⟩
  rw [ptr]
  refine lnsym_read_mem_bytes_eq_readRegionBytes s q.2 q.1 w _ (fun j hj => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact placed_synced hm q hq _ (by have := bound.2; omega)

#trjitt_verify_axioms WinPtr.pair
#trjitt_verify_axioms WinPtr.read_arm
end Trjitt.Backend.X64OpSimMem

namespace Trjitt.Backend.X64HostOracle.LazyWitness
open Sbpf Emit.MemAndCallSim GrowWitness X64OpSimMem

/-- A host may move account 0 while opening its first four bytes. -/
def moved : HostLayout :=
  { partialTable 4 with
    acct := fun i => if i = 0 then 0x7f0000700000 else layout.acct i
    ext := fun k => match k with
      | 2 => { (partialTable 4).ext 2 with hostPtr := 0x7f0000700000 }
      | 3 => { (partialTable 4).ext 3 with hostPtr := 0x7f0000700080 }
      | _ => (partialTable 4).ext k }

/-- Both tables pass, the requested bytes open, and the flat pointers do not
move. The previously valid account window still needs a fresh lookup. -/
theorem stale_window :
    SkewTableOk cap (partialTable 0) mem ∧ SkewTableOk cap moved mem ∧
    moved.flatPtr = (partialTable 0).flatPtr ∧
    ¬ (partialTable 0).LoadHit mem 0x400000060 4 ∧ moved.LoadHit mem 0x400000060 4 ∧
    WinPtr (partialTable 0) mem 0x4000000e0 4 false 0x7f0000400080 ∧
    ¬ WinPtr moved mem 0x4000000e0 4 false 0x7f0000400080 := by
  refine ⟨starts_shut.1, (skewTableB_sound shape_of (by decide +kernel)).1, rfl,
    starts_shut.2.2, .inr ⟨2, ⟨by decide, by decide, ?_⟩, by decide⟩,
    .ext 3 (by decide) (by decide) (by decide) (by simp) (by decide), ?_⟩
  · intro j hj hc
    change j < 6 at hc
    have : j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro ptr
    cases ptr with
    | flat rid lo hi _ _ => cases rid <;> simp [mem, getRegion, zeroByteArray_size] at lo hi
    | ext k hk lo stop _ eq =>
      change k < 6 at hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd eq (by decide)

#trjitt_verify_axioms stale_window
end Trjitt.Backend.X64HostOracle.LazyWitness
