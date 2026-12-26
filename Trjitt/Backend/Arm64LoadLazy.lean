-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64StoreCall
import Trjitt.Backend.X64OpSimMem

/-!
# The ARM64 load helper with `TRJITT_EXT_REGION_LAZY_READ` (`FAULT_LOAD_AV`) callbacks

`lazyLoadHelperWords` are the words `emitSlowMemHelperToBuf` emits for `isStore = false`:
6-register save (`storeEnterWords`), 64-bit wrap guard (`guardWords 67`), the four flat load probes
(`stack`, `input`, `heap`, `rodata`), binary search over `ext_regions_ptr[0..count)` locating the
last entry at or below `vaddr`, and when that candidate entry does not cover `[vaddr, vaddr + width)`
and carries `TRJITT_EXT_REGION_LAZY_READ` (`flags & 8 != 0`), one `FAULT_LOAD_AV` (`1`) host callback
followed by `[roTbl, wrTbl]` refresh (`tableFillWords`) and retry.

* `lazyLoadHelper` / `lazyLoadHelperAt`: full specification on `oracleMachine H` for any load width
  `1 ≤ width < 2 ^ 32` (covering both `1..8`-byte `ldx` / cold-stepper / pubkey loads and
  `1..2749`-byte `Arm64MemRoutine` slice lookups).
* `lazyLoadHelperAt_quiet` / `slowLoadLazy_hit`: under `GuestMapped`, any `1..8`-byte load with
  `m.load w v = some x` is already covered by a flat region or `TableOk.covers`, so it never enters
  the lazy-read callback and completes in pure ISA steps (`StepN arm64HostMachine`), touching only
  the 64 bytes below `sp` and `Hint`.
* `slowLoadLazy_miss`: when `m.load w v = none`, the slow load runs on `oracleMachine H` (consulting
  the host once if the candidate entry carries `TRJITT_EXT_REGION_LAZY_READ`) and branches to the
  fault stub `F` with `xTmp3 = v`.
* `unopened_lazy_account_needsHost`, `openLazyFlags`, `openLazyEntry_loadHit`, and
  `clearedLazy_result`: mechanized upgrade theorems proving that opening an unopened `ro_len = 0`
  `TRJITT_EXT_REGION_LAZY_READ` entry to its full length and clearing bit 3 satisfies
  `LoadFaultResult` and `AapcsReturn` with `exitCode = 0`.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.GuestStore
open Trjitt.Backend.X64HostOracle (HostLayout HostSide Candidate ExtEntry Owner Apart span TableOk
  flatPtrOff flatLenOff)
open Trjitt.Backend.X64StoreFaultGuest (Within)
open Trjitt.Backend.X64OpSimMem (WinPtr)

/-! ## 1. Words of the lazy-read load helper -/

/-- Load `ext_regions` `(ptr, count)`; an empty table refuses the load (`50 + 25 = 75`). -/
def loadTableWords : List (BitVec 32) :=
  [encodeLdp64Signed xCallDepth xFrameTop xCtx 33#7, encodeCbz64 xFrameTop 25#19]

/-- Words 12..25 of the load helper's table part (`61..74` of the helper): bounds test on the
    candidate entry, hit (`-> 82`), or `TRJITT_EXT_REGION_LAZY_READ` (`flags & 8`) dispatch (`-> 86`
    or `-> 75`). -/
def loadEntryWords : List (BitVec 32) :=
  [encodeLdp64Signed xTmp2 xTmp3 xCallDepth 0#7, encodeSubsReg64 xTmp1 xWin0 xTmp2,
   encodeBcond Cond.cc 12#19, encodeSubsReg64 xTmp3 xTmp3 xTmp1, encodeBcond Cond.cc 6#19,
   encodeCmpReg64 xTmp3 xWin1, encodeBcond Cond.cc 4#19,
   encodeLdr64 xTmp2 xCallDepth 2#12, encodeAddReg64 xTmp1 xTmp2 xTmp1, encodeB 12#26,
   encodeLdr32 xTmp3 xCallDepth 6#12, encodeUbfx64 xTmp3 xTmp3 3 1, encodeCbz64 xTmp3 2#19,
   encodeB 12#26]

/-- Words 9..74 of the load helper without stack-frame gaps. -/
def loadLookupWords (ver : Version) : List (BitVec 32) :=
  probeWords 2#16 15#7 63 ++ (probeWords 4#16 19#7 53 ++ (probeWords 3#16 17#7 43 ++
    (rodataWords ver 13#7 33 ++ (loadTableWords ++ (storeSearchWords ++ loadEntryWords)))))

/-- Count the attempt, publish `FAULT_LOAD_AV` (`1`), and spill `x0, x30, x1..x11` (`112` B). -/
def loadSaveWords : List (BitVec 32) :=
  [encodeAddImm64 21#5 21#5 1#12, encodeMovReg64 xCallDepth xWin0, encodeMovReg64 xFrameTop xWin1,
   encodeStr64 xCu xCtx 11#12, encodeStr64 xCallDepth xCtx 31#12, encodeStr32 xFrameTop xCtx 64#12,
   encodeMovz64 xTmp1 (BitVec.ofNat 16 faultKindLoadAv.toNat) 0#2, encodeStr32 xTmp1 xCtx 65#12,
   encodeStr32 31#5 xCtx 24#12, encodeStp64Pre xCtx 30#5 31#5 (BitVec.ofInt 7 (-14)),
   encodeStp64Signed (gprOf 0) (gprOf 1) 31#5 2#7, encodeStp64Signed (gprOf 2) (gprOf 3) 31#5 4#7,
   encodeStp64Signed (gprOf 4) (gprOf 5) 31#5 6#7, encodeStp64Signed (gprOf 6) (gprOf 7) 31#5 8#7,
   encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 10#7, encodeStr64 (gprOf 10) 31#5 12#12]

/-- Restore `(vaddr, width)` into `(xWin0, xWin1)` after `[roTbl, wrTbl]` refresh and jump back to word 9. -/
def loadTailWords (n : Nat) : List (BitVec 32) :=
  [encodeMovReg64 xWin0 xCallDepth, encodeMovReg64 xWin1 xFrameTop,
   encodeB (BitVec.ofInt 26 (-(111 + n : Nat)))]

/-- Words 86..end of the load helper: bounded `FAULT_LOAD_AV` callback + table rebuild + retry. -/
def lazyWords (ver : Version) : List (BitVec 32) :=
  cowHeadWords ++ (loadSaveWords ++ ([encodeBlr xTmp2] ++ (restoreWords ++
    ([encodeCbnz64 xTmp1 (BitVec.ofInt 19 (-42))] ++
      (tableFillWords ver ++ loadTailWords (tableFillWords ver).length)))))

/-- Complete word list emitted by `emitSlowMemHelperToBuf` for `isStore = false` without stack-frame gaps. -/
def lazyLoadHelperWords (ver : Version) : List (BitVec 32) :=
  storeEnterWords ++ (guardWords 67 ++ (loadLookupWords ver ++ (missWords ++ (storeLeaveWords ++
    (storeLeaveWords ++ lazyWords ver)))))

/-! ## 2. Entry dispatch & binary-search load lookup -/

/-- What the load helper does with a `n`-byte load at `v` on the candidate entry `e`. -/
def StoreEntry.loadFind (e : StoreEntry) (v n : BitVec 64) : Found :=
  if v.toNat < e.vm.toNat then .refuse
  else if InRegion e.vm e.len v n then .hit (e.host + (v - e.vm))
  else if e.flags &&& 8 = 0 then .refuse else .cow

/-- `UBFX` of bit 3 (`TRJITT_EXT_REGION_LAZY_READ = 0x8`). -/
theorem ubfx_lazy (f : BitVec 32) :
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.setWidth 64 f)) 3 1).toBitVec = 0#64 ↔ f &&& 8 = 0 := by
  have hf := f.isLt
  have e1 : ((BitVecBridges.evalUbfx64 (UInt64.ofBitVec (BitVec.setWidth 64 f)) 3 1).toBitVec).toNat =
      f.toNat / 8 % 2 := by
    simp only [BitVecBridges.evalUbfx64]
    simp
    have hmod : f.toNat % 18446744073709551616 = f.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.shiftRight_eq_div_pow]
  have e2 : (f &&& 8).toNat = 8 * (f.toNat / 8 % 2) := by
    have h8 : (f &&& 8).toNat = f.toNat &&& 8 := BitVec.toNat_and ..
    have hle : f.toNat &&& 8 ≤ 8 := Nat.and_le_right
    have hm : (f.toNat &&& 8) % 2 ^ 4 = (f.toNat % 2 ^ 4) &&& 8 := Nat.and_mod_two_pow
    have hr : ∀ r : Fin 16, r.val &&& 8 = 8 * (r.val / 8 % 2) := by decide
    have hq := hr ⟨f.toNat % 16, by omega⟩
    dsimp only at hq
    rw [h8]
    have : (f.toNat % 2 ^ 4) = f.toNat % 16 := rfl
    rw [this, hq] at hm
    omega
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    rw [e1] at h
    apply BitVec.eq_of_toNat_eq
    rw [e2]
    have h : f.toNat / 8 % 2 = 0 := h
    rw [h]; rfl
  · intro h
    have h0 : 8 * (f.toNat / 8 % 2) = 0 := by rw [← e2, h]; rfl
    apply BitVec.eq_of_toNat_eq
    rw [e1]
    show f.toNat / 8 % 2 = 0
    omega

/-- Where `loadEntryWords` at word `i` (= 61) leaves control: `i + 21` (= 82, `ok`), `i + 25` (= 86, `lazy`),
    or `i + 14` (= 75, `failAv`). -/
def LoadEntryDone (base : BitVec 64) (m : UInt32) (i : Nat) (s : ArmState) : Found → Prop
  | .hit h => ∃ t, Cur base m s (i + 21) t ∧ r (.GPR xTmp1) t = h
  | .cow => ∃ t, Cur base m s (i + 25) t
  | .refuse => ∃ t, Cur base m s (i + 14) t

theorem loadEntry (base : BitVec 64) (i : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None) (hw : HasWords base i s loadEntryWords) {e : StoreEntry}
    (he : StoreEntryIs s (r (.GPR xCallDepth) s) e.vm e.len e.host e.flags) :
    LoadEntryDone base probeMask i s (e.loadFind (r (.GPR xWin0) s) (r (.GPR xWin1) s)) := by
  obtain ⟨⟨vm, len, host⟩, fl⟩ := e
  dsimp only at he
  generalize hv : r (.GPR xWin0) s = v
  generalize hn : r (.GPR xWin1) s = n
  have rd : ∀ {m : UInt32} {j : Nat} {t : ArmState}, Cur base m s j t → ∀ (k : Nat) (a : BitVec 64),
      k < 2 ^ 64 → read_mem_bytes k a t = read_mem_bytes k a s := fun c k a hk =>
    read_congr hk (fun _ _ => congrFun c.frame.mem_eq_of_pure _)
  have x19 : ∀ {m : UInt32} {j : Nat} {t : ArmState}, Cur base m s j t → ((m &&& probeMask) == m) = true →
      r (.GPR xCallDepth) t = r (.GPR xCallDepth) s := fun c hm => (c.widen hm).frame.gpr _ (by decide)
  obtain ⟨s3, c3, _, _, d3, l3⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldp64Signed _ (wordAddr base i) xTmp2 xTmp3 xCallDepth 0#7 (by decide) (by decide) (by decide))
    ⟨hpc, hw 0 (by decide), fun h => absurd h (by decide)⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.signExtend 64 0#7 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero, he.pair] at d3 l3
  have d3' : r (.GPR xTmp2) s3 = vm := d3.trans (pair_lo len vm)
  have l3' : r (.GPR xTmp3) s3 = len := l3.trans (pair_hi len vm)
  obtain ⟨s4, c4, g4, _, e4, _, f4⟩ := c3.step (j := i + 2)
    (stepSpec_subsReg64 _ (wordAddr base (i + 1)) xTmp1 xWin0 xTmp2 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c3.frame.gpr xWin0 (by decide), d3', hv] at e4 f4
  have b4 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 2)) Cond.cc 12#19
  have cc4 : ConditionHolds Cond.cc s4 = !decide (vm.toNat ≤ v.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f4]
  by_cases h1 : vm.toNat ≤ v.toNat
  case neg =>
    obtain ⟨s5, c5, _⟩ := c4.step (j := i + 14) b4 ⟨c4.pc, c4.fetch (hw 2 (by decide))⟩ (fun u hu => by
      rw [hu, cc4, decide_eq_false h1]; exact branch19 base (i + 2) 12 (by decide))
    unfold StoreEntry.loadFind
    rw [ite_eq_left (Nat.not_le.mp h1)]
    exact ⟨s5, c5.widen (by decide)⟩
  have h1' : ¬ v.toNat < vm.toNat := Nat.not_lt.mpr h1
  obtain ⟨s5, c5, g5, _⟩ := c4.step (j := i + 3) b4 ⟨c4.pc, c4.fetch (hw 2 (by decide))⟩ (fun u hu => by
    rw [hu, cc4, decide_eq_true h1]; exact wordAddr_succ _ _)
  have t5 : r (.GPR xTmp1) s5 = v - vm := (g5.gpr _ (by decide)).trans e4
  have l5 : r (.GPR xTmp3) s5 = len := (g5.gpr _ (by decide)).trans ((g4.gpr _ (by decide)).trans l3')
  have past : ∀ {m : UInt32} {t : ArmState}, Cur base m s (i + 10) t → ((m &&& probeMask) == m) = true →
      ¬ InRegion vm len v n → LoadEntryDone base probeMask i s (StoreEntry.loadFind ⟨⟨vm, len, host⟩, fl⟩ v n) := by
    intro m t c hm hout
    unfold StoreEntry.loadFind
    rw [ite_eq_right h1', ite_eq_right hout]
    have hx := x19 c hm
    obtain ⟨u1, k1, _, _, a1⟩ := c.step (j := i + 11)
      (stepSpec_ldr32 _ (wordAddr base (i + 10)) xTmp3 xCallDepth 6#12 (by decide) (by decide))
      ⟨c.pc, c.fetch (hw 10 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [hx, rd c _ _ (by decide), show (BitVec.zeroExtend 64 6#12 <<< 2 : BitVec 64) = 24#64 by decide, he.flags] at a1
    obtain ⟨u2, k2, _, _, a2⟩ := k1.step (j := i + 12)
      (stepSpec_ubfx64 _ (wordAddr base (i + 11)) xTmp3 xTmp3 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨k1.pc, k1.fetch (hw 11 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [a1] at a2
    have hm' := mask_or (mask_or hm (b := regBit xTmp3.toNat) (by decide)) (b := regBit xTmp3.toNat) (by decide)
    have k2 := k2.widen hm'
    have b12 := stepSpec_cbz64 defaultZoneMap (wordAddr base (i + 12)) xTmp3 2#19 (by decide)
    by_cases hz : fl &&& 8 = 0
    · rw [ite_eq_left hz]
      obtain ⟨u3, k3, _⟩ := k2.step (j := i + 14) b12 ⟨k2.pc, k2.fetch (hw 12 (by decide))⟩ (fun u hu => by
        rw [hu, a2, ite_eq_left ((ubfx_lazy fl).mpr hz)]; exact branch19 base (i + 12) 2 (by decide))
      exact ⟨u3, k3.widen (by decide)⟩
    rw [ite_eq_right hz]
    obtain ⟨u3, k3, _⟩ := k2.step (j := i + 13) b12 ⟨k2.pc, k2.fetch (hw 12 (by decide))⟩ (fun u hu => by
      rw [hu, a2, ite_eq_right (fun h => hz ((ubfx_lazy fl).mp h))]; exact wordAddr_succ _ _)
    obtain ⟨u4, k4, _⟩ := k3.step (j := i + 25) (stepSpec_b _ (wordAddr base (i + 13)) 12#26)
      ⟨k3.pc, k3.fetch (hw 13 (by decide))⟩ (fun u hu => hu.trans (branch26 base (i + 13) 12 (by decide)))
    exact ⟨u4, k4.widen (by decide)⟩
  obtain ⟨s6, c6, g6, _, e6, _, f6⟩ := c5.step (j := i + 4)
    (stepSpec_subsReg64 _ (wordAddr base (i + 3)) xTmp3 xTmp3 xTmp1 (by decide) (by decide) (by decide))
    ⟨c5.pc, c5.fetch (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [l5, t5] at e6 f6
  have b6 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 4)) Cond.cc 6#19
  have cc6 : ConditionHolds Cond.cc s6 = !decide ((v - vm).toNat ≤ len.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f6]
  by_cases h2 : (v - vm).toNat ≤ len.toNat
  case neg =>
    obtain ⟨s7, c7, _⟩ := c6.step (j := i + 10) b6 ⟨c6.pc, c6.fetch (hw 4 (by decide))⟩ (fun u hu => by
      rw [hu, cc6, decide_eq_false h2]; exact branch19 base (i + 4) 6 (by decide))
    exact past c7 (by decide) (fun h => h2 h.2.1)
  obtain ⟨s7, c7, g7, _⟩ := c6.step (j := i + 5) b6 ⟨c6.pc, c6.fetch (hw 4 (by decide))⟩ (fun u hu => by
    rw [hu, cc6, decide_eq_true h2]; exact wordAddr_succ _ _)
  obtain ⟨s8, c8, g8, _, q8⟩ := c7.step (j := i + 6)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 5)) xTmp3 xWin1 (by decide) (by decide))
    ⟨c7.pc, c7.fetch (hw 5 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have cc8 : ConditionHolds Cond.cc s8 = decide ((len - (v - vm)).toNat < n.toNat) := by
    have h := q8 .lt (by decide)
    rw [g7.gpr _ (by decide), e6, c7.frame.gpr xWin1 (by decide), hn] at h
    exact h
  have b8 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 6)) Cond.cc 4#19
  by_cases h3 : n.toNat ≤ (len - (v - vm)).toNat
  case neg =>
    obtain ⟨s9, c9, _⟩ := c8.step (j := i + 10) b8 ⟨c8.pc, c8.fetch (hw 6 (by decide))⟩ (fun u hu => by
      rw [hu, cc8, decide_eq_true (Nat.not_le.mp h3)]; exact branch19 base (i + 6) 4 (by decide))
    exact past c9 (by decide) (fun h => h3 h.2.2)
  obtain ⟨s9, c9, g9, _⟩ := c8.step (j := i + 7) b8 ⟨c8.pc, c8.fetch (hw 6 (by decide))⟩ (fun u hu => by
    rw [hu, cc8, decide_eq_false (Nat.not_lt.mpr h3)]; exact wordAddr_succ _ _)
  have t9 : r (.GPR xTmp1) s9 = v - vm := ((g6.trans (g7.trans (g8.trans g9))).gpr _ (by decide)).trans t5
  unfold StoreEntry.loadFind
  rw [ite_eq_right h1', ite_eq_left ⟨h1, h2, h3⟩]
  obtain ⟨u4, k4, j4, _, a4⟩ := c9.step (j := i + 8)
    (stepSpec_ldr64 _ (wordAddr base (i + 7)) xTmp2 xCallDepth 2#12 (by decide) (by decide))
    ⟨c9.pc, c9.fetch (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [x19 c9 (by decide), rd c9 _ _ (by decide),
    show (BitVec.zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide, he.host] at a4
  obtain ⟨u5, k5, _, _, a5⟩ := k4.step (j := i + 9)
    (stepSpec_addReg64 _ (wordAddr base (i + 8)) xTmp1 xTmp2 xTmp1 (by decide) (by decide) (by decide))
    ⟨k4.pc, k4.fetch (hw 8 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [a4, j4.gpr xTmp1 (by decide), t9] at a5
  obtain ⟨u6, k6, j6, _⟩ := k5.step (j := i + 21) (stepSpec_b _ (wordAddr base (i + 9)) 12#26)
    ⟨k5.pc, k5.fetch (hw 9 (by decide))⟩ (fun u hu => hu.trans (branch26 base (i + 9) 12 (by decide)))
  exact ⟨u6, k6.widen (by decide), (j6.gpr _ (by decide)).trans a5⟩

/-- Result of a load of `n` bytes at `v` on a sorted `StoreEntry` table. -/
def loadFind (v n : BitVec 64) (es : List StoreEntry) : Found :=
  match lastBelow v es with
  | some e => e.loadFind v n
  | none => .refuse

theorem loadFind_at {v n : BitVec 64} {es : List StoreEntry} {k : Nat} (hk : k < es.length)
    (h1 : k = 0 ∨ es[k].vm.toNat ≤ v.toNat) (h2 : ∀ j (hj : j < es.length), k < j → v.toNat < es[j].vm.toNat) :
    loadFind v n es = es[k].loadFind v n := by
  unfold loadFind
  by_cases h : es[k].vm.toNat ≤ v.toNat
  · rw [lastBelow_some hk h h2]
  · have h0 : k = 0 := h1.resolve_right h
    subst h0
    rw [lastBelow_none fun x hx => ?_]
    · unfold StoreEntry.loadFind; rw [ite_eq_left (Nat.not_le.mp h)]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact Nat.not_le.mp h
      · exact h2 j hj h0

/-- What the load lookup reads: flat load views (`stack`, `input`, `heap`, `rodata`) and the sorted
    ext-region table with flags. -/
structure LoadTables (ver : Version) (s : ArmState) (stack input heap rodata : Entry) (tab : BitVec 64)
    (es : List StoreEntry) : Prop where
  stack_vm  : stack.vm = 0x200000000#64
  input_vm  : input.vm = 0x400000000#64
  heap_vm   : heap.vm = 0x300000000#64
  rodata_vm : if ver.lowerRodataVaddr then rodata.vm = 0#64
              else read_mem_bytes 8 (r (.GPR xCtx) s + 0xA8#64) s = rodata.vm
  stack_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0x78#64) s = (stack.len ++ stack.host).cast (by decide)
  input_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0x98#64) s = (input.len ++ input.host).cast (by decide)
  heap_at   : read_mem_bytes 16 (r (.GPR xCtx) s + 0x88#64) s = (heap.len ++ heap.host).cast (by decide)
  rodata_at : read_mem_bytes 16 (r (.GPR xCtx) s + 0x68#64) s = (rodata.len ++ rodata.host).cast (by decide)
  table_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0x108#64) s =
                (BitVec.ofNat 64 es.length ++ tab).cast (by decide)
  table_len : tab.toNat + 32 * es.length < 2 ^ 64
  sorted    : ∀ j k (hj : j < es.length) (hk : k < es.length), j ≤ k → es[j].vm.toNat ≤ es[k].vm.toNat
  entries   : ∀ k (hk : k < es.length), StoreEntryIs s (tab + BitVec.ofNat 64 (32 * k))
                es[k].vm es[k].len es[k].host es[k].flags

theorem LoadTables.keep {ver : Version} {s t : ArmState} {st inp hp ro : Entry} {tab : BitVec 64}
    {es : List StoreEntry} (h : LoadTables ver s st inp hp ro tab es) (hm : t.mem = s.mem)
    (hx : r (.GPR xCtx) t = r (.GPR xCtx) s) : LoadTables ver t st inp hp ro tab es := by
  have rd : ∀ n a, n < 2 ^ 64 → read_mem_bytes n a t = read_mem_bytes n a s :=
    fun n a hn => read_congr hn (fun k _ => congrFun hm _)
  refine ⟨h.stack_vm, h.input_vm, h.heap_vm, ?_, ?_, ?_, ?_, ?_, ?_, h.table_len, h.sorted, fun k hk =>
    ⟨⟨(rd _ _ (by decide)).trans (h.entries k hk).pair, (rd _ _ (by decide)).trans (h.entries k hk).host⟩,
      (rd _ _ (by decide)).trans (h.entries k hk).flags⟩⟩
  · have h0 := h.rodata_vm
    split at h0 <;> rename_i hv <;> simp only [hv, ↓reduceIte, Bool.false_eq_true]
    · exact h0
    · rw [hx, rd _ _ (by decide)]; exact h0
  all_goals rw [hx, rd _ _ (by decide)]
  · exact h.stack_at
  · exact h.input_at
  · exact h.heap_at
  · exact h.rodata_at
  · exact h.table_at

/-- Flat load views first, then binary search over `ext_regions`. -/
def loadAll (l : List Entry) (es : List StoreEntry) (v n : BitVec 64) : Found :=
  match serve l v n with
  | some e => .hit (e.host + (v - e.vm))
  | none => loadFind v n es

/-- Where `loadLookupWords` from word `j` (= 9) ends: `j + 73` (= 82, `ok`), `j + 77` (= 86, `lazy`),
    or `j + 66` (= 75, `failAv`). -/
def LoadEnded (base : BitVec 64) (j : Nat) (s : ArmState) : Found → Prop
  | .hit h => ∃ t, Cur base restMask s (j + 73) t ∧ r (.GPR xTmp1) t = h
  | .cow => ∃ t, Cur base restMask s (j + 77) t
  | .refuse => ∃ t, Cur base restMask s (j + 66) t

theorem LoadEnded.after {base : BitVec 64} {i j : Nat} {s t : ArmState} {f : Found}
    (c : Cur base restMask s i t) (h : LoadEnded base j t f) : LoadEnded base j s f := by
  cases f with
  | hit h0 => obtain ⟨u, cu, hu⟩ := h; exact ⟨u, c.then cu, hu⟩
  | cow => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then cu⟩
  | refuse => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then cu⟩

theorem LoadEnded.probe {base : BitVec 64} {i j d : Nat} {s : ArmState} {e : Entry} {l : List Entry}
    {es : List StoreEntry} {v n : BitVec 64} (hj : i + 10 + d = j + 73)
    (hp : (InRegion e.vm e.len v n → ∃ t, Cur base probeMask s (i + 10 + d) t ∧
        r (.GPR xTmp1) t = e.host + (v - e.vm)) ∧
      (¬ InRegion e.vm e.len v n → ∃ t, Cur base probeMask s (i + 10) t))
    (rest : ∀ t, Cur base restMask s (i + 10) t → LoadEnded base j t (loadAll l es v n)) :
    LoadEnded base j s (loadAll (e :: l) es v n) := by
  unfold loadAll serve
  by_cases hin : InRegion e.vm e.len v n
  · obtain ⟨t, c, ht⟩ := hp.1 hin
    simp only [List.find?_cons, hin, decide_true]
    exact ⟨t, hj ▸ c.widen (by decide), ht⟩
  · obtain ⟨t, c⟩ := hp.2 hin
    simp only [List.find?_cons, hin, decide_false]
    have c' : Cur base restMask s (i + 10) t := c.widen (by decide)
    exact (rest t c').after c'

theorem loadTable (base : BitVec 64) (i : Nat) (es : List StoreEntry) (tab : BitVec 64) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hws : HasWords base i s (loadTableWords ++ (storeSearchWords ++ loadEntryWords)))
    (hlen : tab.toNat + 32 * es.length < 2 ^ 64)
    (hb : read_mem_bytes 16 (r (.GPR xCtx) s + 0x108#64) s =
      (BitVec.ofNat 64 es.length ++ tab).cast (by decide))
    (hsort : ∀ j k (hj : j < es.length) (hk : k < es.length), j ≤ k → es[j].vm.toNat ≤ es[k].vm.toNat)
    (hes : ∀ k (hk : k < es.length), StoreEntryIs s (tab + BitVec.ofNat 64 (32 * k))
      es[k].vm es[k].len es[k].host es[k].flags) :
    LoadEntryDone base restMask (i + 12) s (loadFind (r (.GPR xWin0) s) (r (.GPR xWin1) s) es) := by
  obtain ⟨hw, hl⟩ := hws.append
  obtain ⟨hl, he⟩ := hl.append
  obtain ⟨s1, c1, _, _, p1, l1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldp64Signed _ (wordAddr base i) xCallDepth xFrameTop xCtx 33#7 (by decide) (by decide) (by decide))
    ⟨hpc, hw 0 (by decide), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.signExtend 64 33#7 <<< 3 : BitVec 64) = 0x108#64 by decide, hb] at p1 l1
  have p1' : r (.GPR xCallDepth) s1 = tab := p1.trans (pair_lo _ tab)
  have l1' : r (.GPR xFrameTop) s1 = BitVec.ofNat 64 es.length := l1.trans (pair_hi _ tab)
  have b1 := stepSpec_cbz64 defaultZoneMap (wordAddr base (i + 1)) xFrameTop 25#19 (by decide)
  by_cases hz : BitVec.ofNat 64 es.length = 0#64
  · have : es = [] := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    obtain ⟨s2, c2, _⟩ := c1.step (j := i + 12 + 14) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, l1', ite_eq_left hz]; exact branch19 base (i + 1) 25 (by decide))
    exact ⟨s2, c2.widen (by decide)⟩
  have h0 : 0 < es.length := Nat.pos_of_ne_zero fun h => hz (by rw [h])
  obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
    rw [hu, l1', ite_eq_right hz]; exact wordAddr_succ _ _)
  have c2 : Cur base restMask s (i + 2) s2 := c2.widen (by decide)
  let key : Nat → BitVec 64 := fun k => if h : k < es.length then es[k].vm else 0#64
  have hkey : ∀ k (h : k < es.length), key k = es[k].vm := fun k h => dite_eq_left h
  have keys : Keys s tab es.length key :=
    ⟨fun k hk => (read16_split' (hes k hk).pair).trans (hkey k hk).symm, fun j k hjk hk => by
      rw [hkey j (by omega), hkey k hk]; exact hsort j k (by omega) hk hjk, by omega⟩
  obtain ⟨t, k, ct, ⟨hk, e1, e2⟩, xt⟩ := storeSearch base (i + 2) c2.pc c2.frame.err (hl.keep c2)
    (keys.keep c2.frame.mem_eq_of_pure) h0 ((g2.gpr _ (by decide)).trans p1') ((g2.gpr _ (by decide)).trans l1')
  have ct : Cur base restMask s (i + 12) t := c2.then ct
  have mt : t.mem = s.mem := ct.frame.mem_eq_of_pure
  rw [c2.frame.gpr xWin0 (by decide)] at e1 e2
  rw [hkey k hk] at e1
  have h := loadEntry base (i + 12) t ct.pc ct.frame.err (HasWords.keep he ct) (e := es[k]) (by
    rw [xt]
    exact ⟨⟨(read_congr (by decide) (fun j _ => congrFun mt _)).trans (hes k hk).pair,
      (read_congr (by decide) (fun j _ => congrFun mt _)).trans (hes k hk).host⟩,
      (read_congr (by decide) (fun j _ => congrFun mt _)).trans (hes k hk).flags⟩)
  rw [ct.frame.gpr xWin0 (by decide), ct.frame.gpr xWin1 (by decide)] at h
  rw [loadFind_at hk e1 fun j hj hkj => by have := e2 j hkj hj; rwa [hkey j hj] at this]
  revert h
  cases es[k].loadFind (r (.GPR xWin0) s) (r (.GPR xWin1) s) with
  | hit h0 => rintro ⟨u, cu, hu⟩; exact ⟨u, ct.then (cu.widen (by decide)), hu⟩
  | cow => rintro ⟨u, cu⟩; exact ⟨u, ct.then (cu.widen (by decide))⟩
  | refuse => rintro ⟨u, cu⟩; exact ⟨u, ct.then (cu.widen (by decide))⟩

theorem loadLookup (ver : Version) (base : BitVec 64) (j : Nat) (s : ArmState)
    (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hw : HasWords base j s (loadLookupWords ver)) {st inp hp ro : Entry} {tab : BitVec 64}
    {es : List StoreEntry} (ht : LoadTables ver s st inp hp ro tab es) :
    LoadEnded base j s (loadAll [st, inp, hp, ro] es (r (.GPR xWin0) s) (r (.GPR xWin1) s)) := by
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, w5⟩ := hw.append
  have at0 : ∀ {i : Nat} {t : ArmState}, Cur base restMask s i t →
      r (.GPR xWin0) t = r (.GPR xWin0) s ∧ r (.GPR xWin1) t = r (.GPR xWin1) s ∧
        LoadTables ver t st inp hp ro tab es :=
    fun c => ⟨c.frame.gpr _ (by decide), c.frame.gpr _ (by decide),
      ht.keep c.frame.mem_eq_of_pure (c.frame.gpr _ (by decide))⟩
  refine LoadEnded.probe (i := j) (d := 63) (by omega) ?_ fun t1 k1 => ?_
  · exact probe base j 2#16 15#7 63 (by decide) s hpc herr w1
      (b := st.vm) (by rw [ht.stack_vm]; decide)
      (by rw [show (BitVec.signExtend 64 15#7 <<< 3 : BitVec 64) = 0x78#64 by decide]; exact ht.stack_at)
  obtain ⟨v1, n1, h1⟩ := at0 k1
  refine LoadEnded.probe (i := j + 10) (d := 53) (by omega) ?_ fun t2 k2 => ?_
  · have h := probe base (j + 10) 4#16 19#7 53 (by decide) t1 k1.pc k1.frame.err (w2.keep k1)
      (b := inp.vm) (by rw [h1.input_vm]; decide)
      (by rw [show (BitVec.signExtend 64 19#7 <<< 3 : BitVec 64) = 0x98#64 by decide]; exact h1.input_at)
    dsimp only at h
    rwa [v1, n1] at h
  have k2 := k1.then k2
  obtain ⟨v2, n2, h2⟩ := at0 k2
  refine LoadEnded.probe (i := j + 20) (d := 43) (by omega) ?_ fun t3 k3 => ?_
  · have h := probe base (j + 20) 3#16 17#7 43 (by decide) t2 k2.pc k2.frame.err (w3.keep k2)
      (b := hp.vm) (by rw [h2.heap_vm]; decide)
      (by rw [show (BitVec.signExtend 64 17#7 <<< 3 : BitVec 64) = 0x88#64 by decide]; exact h2.heap_at)
    dsimp only at h
    rwa [v2, n2] at h
  have k3 := k2.then k3
  obtain ⟨v3, n3, h3⟩ := at0 k3
  refine LoadEnded.probe (i := j + 30) (d := 33) (by omega) ?_ fun t4 k4 => ?_
  · have h := probe_rodata ver base (j + 30) 13#7 33 (by decide) t3 k3.pc k3.frame.err
      (fun k hk => (w4.keep k3) k (by simpa [rodataWords, tailWords] using hk))
      (b := ro.vm) h3.rodata_vm
      (by rw [show (BitVec.signExtend 64 13#7 <<< 3 : BitVec 64) = 0x68#64 by decide]; exact h3.rodata_at)
    dsimp only at h
    rwa [v3, n3] at h
  have k4 := k3.then k4
  obtain ⟨v4, n4, h4⟩ := at0 k4
  have h := loadTable base (j + 40) es tab t4 k4.pc k4.frame.err (w5.keep k4) h4.table_len h4.table_at h4.sorted h4.entries
  rw [v4, n4] at h
  exact h

/-! ## 3. Guest-memory connection for `loadAll` -/

def loadViewOf (L : HostLayout) (m : GuestMem) (rid : MemRegionId) : Entry :=
  entryOf (getRegion m rid, L.flatPtr rid)

theorem loadTables_of_mapped {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hm : GuestMapped ver env L m s) (hx : r (.GPR xCtx) s = env.ctx) :
    LoadTables ver s (loadViewOf L m .stack) (loadViewOf L m .input) (loadViewOf L m .heap)
      (loadViewOf L m .rodata) L.extPtr (rawTable L L.count) := by
  have pair : ∀ off, read_mem_bytes 16 (r (.GPR xCtx) s + BitVec.ofNat 64 off) s =
      (env.field64 s (off + 8) ++ env.field64 s off).cast (by decide) := fun off => by rw [hx]; exact ctx_pair s off
  have hlen : (rawTable L L.count).length = L.count := rawTable_length
  have flat : ∀ rid,
      read_mem_bytes 16 (r (.GPR xCtx) s + BitVec.ofNat 64 (flatPtrOff rid)) s =
        ((loadViewOf L m rid).len ++ (loadViewOf L m rid).host).cast (by decide) := by
    intro rid
    rw [pair, hm.flat_ptr rid, show flatPtrOff rid + 8 = flatLenOff rid by cases rid <;> rfl,
      hm.flat_len rid]
    rfl
  refine
    { stack_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .stack (by decide))
      input_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .input (by decide))
      heap_vm := congrArg UInt64.toBitVec (hm.flat_vaddr .heap (by decide))
      rodata_vm := ?_
      stack_at := flat .stack
      input_at := flat .input
      heap_at := flat .heap
      rodata_at := flat .rodata
      table_at := ?_
      table_len := ?_
      sorted := fun j k hj hk hjk => by
        rw [rawTable_get hj, rawTable_get hk]; exact raw_sorted hm hjk (by rwa [hlen] at hk)
      entries := fun k hk => ?_ }
  · have h0 := hm.rodata_vaddr
    split at h0 <;> rename_i hv <;> simp only [hv, ↓reduceIte, Bool.false_eq_true]
    · exact congrArg UInt64.toBitVec h0
    · rw [hx]; exact h0
  · refine (pair 0x108).trans ?_
    rw [hm.ext_ptr, hm.ext_count, hlen]
  · have h := hm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    rw [hlen]; omega
  · have hk' : k < L.count := by omega
    obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at k hk'
    have he : (rawTable L L.count)[k] = rawEntry L k := rawTable_get hk
    rw [he]
    refine ⟨⟨?_, h3⟩, h4⟩
    rw [read16_split, h1, h2]
    rfl

/-- What `loadAll` means in terms of `HostLayout` and `GuestMem` for any `1 ≤ width < 2 ^ 32`. -/
def ArmLoadOut (L : HostLayout) (m : GuestMem) (v : UInt64) (width : Nat) (res : BitVec 64) : Prop :=
  (∃ rid, Within (getRegion m rid) v width ∧
    res = L.flatPtr rid + BitVec.ofNat 64 (v.toNat - (getRegion m rid).vaddr.toNat)) ∨
  (∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ v.toNat ∧
    v.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
    res = (L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr)) ∨
  (res = 0#64 ∧ (∀ rid, ¬ Within (getRegion m rid) v width) ∧
    ∀ i, Candidate L v i → ¬ v.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat)

/-- When a load reaches the `FAULT_LOAD_AV` host callback. -/
def ArmLoadNeedsHost (L : HostLayout) (m : GuestMem) (v : UInt64) (width : Nat) : Prop :=
  v.toNat + (width - 1) < 2 ^ 64 ∧
  (∀ rid, ¬ Within (getRegion m rid) v width) ∧
  ∃ c, Candidate L v c ∧
    ¬ (v.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat) ∧
    (L.ext c).flags &&& 8 ≠ 0

theorem not_armLoadNeedsHost_of_loadHit {L : HostLayout} {m : GuestMem} {v : UInt64} {width : Nat}
    (h : ArmLoadHit L m v width) : ¬ ArmLoadNeedsHost L m v width := by
  rintro ⟨_, hflat, c, hc, hnotb, _⟩
  rcases h with ⟨rid, h1, h2⟩ | ⟨k, hk, hb⟩
  · exact hflat rid ⟨h1, h2⟩
  · have := hk.unique hc
    subst this
    exact hnotb hb

theorem not_armLoadNeedsHost_of_cleared {L : HostLayout} {m : GuestMem} {v : UInt64} {width : Nat}
    (h : ∀ c, Candidate L v c → (L.ext c).flags &&& 8 = 0) :
    ¬ ArmLoadNeedsHost L m v width := by
  rintro ⟨_, _, c, hc, _, hfl⟩
  exact hfl (h c hc)

theorem winPtr_of_armLoadOut {L : HostLayout} {m : GuestMem} {v : UInt64} {width : Nat}
    {res : BitVec 64} (h : ArmLoadOut L m v width res) (hne : res ≠ 0#64) :
    WinPtr L m v.toNat width false res := by
  rcases h with ⟨rid, hin, rfl⟩ | ⟨i, hi, hle, hb, rfl⟩ | ⟨rfl, _, _⟩
  · exact .flat rid hin.1 hin.2 (fun h => by cases h) rfl
  · have he : v.toBitVec - (L.ext i).vmAddr = BitVec.ofNat 64 (v.toNat - (L.ext i).vmAddr.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have hv := v.toBitVec.isLt
      have e2 : v.toBitVec.toNat = v.toNat := rfl
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2]
      omega
    rw [he]
    exact .ext i hi hle hb (fun h => by cases h) rfl
  · exact absurd rfl hne

theorem armLoadOut_ne_zero {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hm : GuestMapped ver env L m s) {v : UInt64} {width : Nat} (hw : 1 ≤ width)
    {res : BitVec 64} (h : (∃ rid, Within (getRegion m rid) v width ∧
        res = L.flatPtr rid + BitVec.ofNat 64 (v.toNat - (getRegion m rid).vaddr.toNat)) ∨
      (∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ v.toNat ∧
        v.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
        res = (L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr))) :
    res ≠ 0#64 := by
  rcases h with ⟨rid, hin, rfl⟩ | ⟨i, hi, hle, hb, rfl⟩
  · have hp : (getRegion m rid, L.flatPtr rid) ∈ placed L m := by
      cases rid <;> simp [placed, getRegion]
    exact host_ne_zero hm hp hw hin
  · have he : v.toBitVec - (L.ext i).vmAddr = BitVec.ofNat 64 (v.toNat - (L.ext i).vmAddr.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have hv := v.toBitVec.isLt
      have e2 : v.toBitVec.toNat = v.toNat := rfl
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2]
      omega
    rw [he]
    have hp : (pieceRegion L m i, (L.ext i).hostPtr) ∈ placed L m := by
      simp only [placed, List.mem_cons, List.mem_map, List.mem_range]
      exact .inr (.inr (.inr (.inr ⟨i, hi, rfl⟩)))
    have hin : Within (pieceRegion L m i) v width := by
      refine ⟨hle, ?_⟩
      rw [piece_size hm hi]
      exact hb
    exact host_ne_zero hm hp hw hin

theorem flat_regions_disjoint {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hm : GuestMapped ver env L m s) {v : UInt64} {width : Nat} (hw : 1 ≤ width)
    {r1 r2 : MemRegionId} (hne : r1 ≠ r2) (h1 : Within (getRegion m r1) v width) :
    ¬ Within (getRegion m r2) v width := by
  rintro ⟨b1, b2⟩
  obtain ⟨a1, a2⟩ := h1
  have bound : ∀ r : MemRegionId, r ≠ .rodata →
      (X64HostOracle.flatBase r).toNat ≤ (getRegion m r).vaddr.toNat ∧
      (getRegion m r).vaddr.toNat + (getRegion m r).data.size ≤ (X64HostOracle.flatBase r).toNat + 2 ^ 32 := by
    intro r hr; rw [hm.flat_vaddr r hr]; exact ⟨Nat.le_refl _, Nat.add_le_add_left (hm.flat_size r hr) _⟩
  have hS := bound .stack (by decide)
  have hI := bound .input (by decide)
  have hH := bound .heap (by decide)
  have hro := hm.rodata_low
  have c2 : (0x200000000 : UInt64).toNat = 2 * 2 ^ 32 := rfl
  have c3 : (0x300000000 : UInt64).toNat = 3 * 2 ^ 32 := rfl
  have c4 : (0x400000000 : UInt64).toNat = 4 * 2 ^ 32 := rfl
  cases r1 <;> cases r2 <;> first
    | exact absurd rfl hne
    | (simp only [X64HostOracle.flatBase, getRegion] at a1 a2 b1 b2 hS hI hH hro; omega)

theorem lastBelow_rawTable {L : HostLayout} {v : UInt64} {n : Nat} (hn : n ≤ L.count) :
    (lastBelow v.toBitVec (rawTable L n) = none ∧ ∀ k, k < n → v.toNat < (L.ext k).vmAddr.toNat) ∨
    ∃ c, c < n ∧ (L.ext c).vmAddr.toNat ≤ v.toNat ∧
      (∀ j, c < j → j < n → v.toNat < (L.ext j).vmAddr.toNat) ∧
      lastBelow v.toBitVec (rawTable L n) = some (rawEntry L c) := by
  induction n with
  | zero => exact .inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have rawTable_succ : rawTable L (n + 1) = rawTable L n ++ [rawEntry L n] := by
      simp [rawTable, List.range_succ]
    rw [rawTable_succ]
    have hlast :
        lastBelow v.toBitVec (rawTable L n ++ [rawEntry L n]) =
          if (L.ext n).vmAddr.toNat ≤ v.toNat then some (rawEntry L n)
          else lastBelow v.toBitVec (rawTable L n) := by
      induction (rawTable L n) with
      | nil =>
        simp only [List.nil_append, lastBelow, Option.none_or]
        rfl
      | cons e es ihl =>
        simp only [List.cons_append, lastBelow]
        rw [ihl]
        by_cases h : (L.ext n).vmAddr.toNat ≤ v.toNat <;> simp [h]
    rw [hlast]
    by_cases h : (L.ext n).vmAddr.toNat ≤ v.toNat
    · rw [ite_eq_left h]
      exact .inr ⟨n, Nat.lt_succ_self n, h, fun j h1 h2 => absurd h2 (by omega), rfl⟩
    · rw [ite_eq_right h]
      rcases ih (by omega) with ⟨h0, hall⟩ | ⟨c, hc, hle, hab, heq⟩
      · refine .inl ⟨h0, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hall k hk
        · exact Nat.lt_of_not_le h
      · refine .inr ⟨c, Nat.lt_succ_of_lt hc, hle, fun j h1 h2 => ?_, heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        · exact hab j h1 h2
        · exact Nat.lt_of_not_le h

theorem find_some_in {α : Type} {p : α → Bool} {l : List α} {x : α} (h : l.find? p = some x) :
    x ∈ l ∧ p x = true := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [List.find?_cons] at h
    split at h
    · injection h with h; subst h; exact ⟨List.mem_cons_self, ‹_›⟩
    · obtain ⟨h1, h2⟩ := ih h; exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem loadAll_found {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hm : GuestMapped ver env L m s) (v : UInt64) {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32)
    (hnowrap : v.toNat + (width - 1) < 2 ^ 64) :
    match loadAll [loadViewOf L m .stack, loadViewOf L m .input, loadViewOf L m .heap, loadViewOf L m .rodata]
        (rawTable L L.count) v.toBitVec (BitVec.ofNat 64 width) with
    | .hit h => ArmLoadOut L m v width h ∧ h ≠ 0#64 ∧ ¬ ArmLoadNeedsHost L m v width
    | .refuse => ArmLoadOut L m v width 0#64 ∧ ¬ ArmLoadNeedsHost L m v width
    | .cow => ArmLoadNeedsHost L m v width := by
  have hsz := placed_sized hm
  have fSized : ∀ rid, Sized (getRegion m rid) := fun rid =>
    hsz (getRegion m rid, L.flatPtr rid) (by cases rid <;> simp [placed, getRegion])
  have fIff : ∀ rid, InRegion (loadViewOf L m rid).vm (loadViewOf L m rid).len v.toBitVec (BitVec.ofNat 64 width) ↔
      Within (getRegion m rid) v width := fun rid =>
    inRegion_iff (p := (getRegion m rid, L.flatPtr rid)) (fSized rid) v (by omega)
  have fHost : ∀ rid, Within (getRegion m rid) v width →
      (loadViewOf L m rid).host + (v.toBitVec - (loadViewOf L m rid).vm) =
        L.flatPtr rid + BitVec.ofNat 64 (v.toNat - (getRegion m rid).vaddr.toNat) := by
    intro rid hin
    show L.flatPtr rid + _ = L.flatPtr rid + _
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hv := v.toBitVec.isLt
    have hb := (getRegion m rid).vaddr.toBitVec.isLt
    have h1 := hin.1
    have e1 : (getRegion m rid).vaddr.toBitVec.toNat = (getRegion m rid).vaddr.toNat := rfl
    have e2 : v.toBitVec.toNat = v.toNat := rfl
    simp only [loadViewOf, entryOf, BitVec.toNat_sub, BitVec.toNat_ofNat, e1, e2]
    omega
  unfold loadAll
  cases hflat : serve [loadViewOf L m .stack, loadViewOf L m .input, loadViewOf L m .heap, loadViewOf L m .rodata]
      v.toBitVec (BitVec.ofNat 64 width) with
  | some e =>
    dsimp only
    obtain ⟨hin_mem, hdec⟩ := find_some_in hflat
    have hdec := of_decide_eq_true hdec
    have hrid : ∃ rid, e = loadViewOf L m rid := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hin_mem
      rcases hin_mem with rfl | rfl | rfl | rfl
      · exact ⟨.stack, rfl⟩
      · exact ⟨.input, rfl⟩
      · exact ⟨.heap, rfl⟩
      · exact ⟨.rodata, rfl⟩
    obtain ⟨rid, rfl⟩ := hrid
    have hin := (fIff rid).mp hdec
    have hh := fHost rid hin
    refine ⟨.inl ⟨rid, hin, hh⟩, ?_, fun ⟨_, hno, _⟩ => hno rid hin⟩
    exact armLoadOut_ne_zero hm hw1 (.inl ⟨rid, hin, hh⟩)
  | none =>
    dsimp only
    have noFlat : ∀ rid, ¬ Within (getRegion m rid) v width := by
      intro rid hin
      unfold serve at hflat
      rw [List.find?_eq_none] at hflat
      have hmem : loadViewOf L m rid ∈
          [loadViewOf L m .stack, loadViewOf L m .input, loadViewOf L m .heap, loadViewOf L m .rodata] := by
        cases rid <;> simp
      exact hflat _ hmem (decide_eq_true ((fIff rid).mpr hin))
    unfold loadFind
    rcases lastBelow_rawTable (L := L) (v := v) (Nat.le_refl L.count) with ⟨h0, hall⟩ | ⟨c, hc, hle, hab, heq⟩
    · rw [h0]
      dsimp only
      refine ⟨.inr (.inr ⟨rfl, noFlat, fun i hi => absurd hi.le (Nat.not_le_of_lt (hall i hi.lt))⟩), ?_⟩
      rintro ⟨_, _, i, hi, _⟩
      exact absurd hi.le (Nat.not_le_of_lt (hall i hi.lt))
    · rw [heq]
      dsimp only
      have hcand : Candidate L v c := ⟨hc, hle, hab⟩
      have heSz : Sized (pieceRegion L m c) := by
        refine hsz (pieceRegion L m c, (L.ext c).hostPtr) ?_
        simp only [placed, List.mem_cons, List.mem_map, List.mem_range]
        exact .inr (.inr (.inr (.inr ⟨c, hc, rfl⟩)))
      have eIn : InRegion (rawEntry L c).vm (rawEntry L c).len v.toBitVec (BitVec.ofNat 64 width) ↔
          v.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat := by
        have iff := inRegion_iff (p := (pieceRegion L m c, (L.ext c).hostPtr)) (n := width) heSz v (by omega)
        have hvm : (entryOf (pieceRegion L m c, (L.ext c).hostPtr)).vm = (rawEntry L c).vm := by
          simp [entryOf, pieceRegion, rawEntry]
        have hln : (entryOf (pieceRegion L m c, (L.ext c).hostPtr)).len = (rawEntry L c).len := by
          simp only [entryOf, rawEntry]
          rw [piece_size hm hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [← hvm, ← hln, iff]
        unfold Within
        rw [piece_size hm hc]
        show ((L.ext c).vmAddr.toNat ≤ v.toNat ∧ _) ↔ _
        exact ⟨fun h => h.2, fun h => ⟨hle, h⟩⟩
      unfold StoreEntry.loadFind
      have hnotlt : ¬ v.toBitVec.toNat < (rawEntry L c).vm.toNat := Nat.not_lt.mpr hle
      rw [ite_eq_right hnotlt]
      by_cases hin : InRegion (rawEntry L c).vm (rawEntry L c).len v.toBitVec (BitVec.ofNat 64 width)
      · rw [ite_eq_left hin]
        dsimp only
        have hb := eIn.mp hin
        refine ⟨.inr (.inl ⟨c, hc, hle, hb, rfl⟩), ?_, ?_⟩
        · exact armLoadOut_ne_zero hm hw1 (.inr ⟨c, hc, hle, hb, rfl⟩)
        · rintro ⟨_, _, c', hc', hnotb, _⟩
          have := hcand.unique hc'
          subst this
          exact hnotb hb
      · rw [ite_eq_right hin]
        have hnotb : ¬ (v.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat) :=
          fun hb => hin (eIn.mpr hb)
        by_cases hfl : (rawEntry L c).flags &&& 8 = 0
        · rw [ite_eq_left hfl]
          dsimp only
          refine ⟨.inr (.inr ⟨rfl, noFlat, fun i hi => by rw [hi.unique hcand]; exact hnotb⟩), ?_⟩
          rintro ⟨_, _, c', hc', _, hfl'⟩
          have := hcand.unique hc'
          subst this
          exact hfl' hfl
        · rw [ite_eq_right hfl]
          exact ⟨hnowrap, noFlat, c, hcand, hnotb, hfl⟩

/-- Agreement between `ArmLoadOut` and `m.load w v` for `w : MemWidth` (`1..8` bytes). -/
theorem armLoadOut_memWidth {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hm : GuestMapped ver env L m s) (w : MemWidth) (v : UInt64) {res : BitVec 64}
    (hout : ArmLoadOut L m v w.bytes.toNat res) :
    (res = 0#64 ∧ m.load w v = none) ∨
    (res ≠ 0#64 ∧ ∃ p ∈ placed L m, Within p.1 v w.bytes.toNat ∧
      m.load w v = some (readRegionBytes p.1 w (v.toNat - p.1.vaddr.toNat)) ∧
      res = p.2 + BitVec.ofNat 64 (v.toNat - p.1.vaddr.toNat)) := by
  have pos := (memWidth_bytes_pos w).1
  have hle8 := X64StoreFaultGuest.memWidth_bytes_le w
  have hR := GuestMapped.regions hm
  have flat_load : ∀ rid, Within (getRegion m rid) v w.bytes.toNat →
      m.load w v = some (readRegionBytes (getRegion m rid) w (v.toNat - (getRegion m rid).vaddr.toNat)) := by
    intro rid hin
    rw [GuestSearch.load_eq_first]
    have hhit : (getRegion m rid).offsetOf v w.bytes = some (v.toNat - (getRegion m rid).vaddr.toNat) :=
      X64StoreFaultGuest.offsetOf_eq_some_iff.mpr ⟨hin, rfl⟩
    have hmiss : ∀ r2, r2 ≠ rid → (getRegion m r2).offsetOf v w.bytes = none := fun r2 hne =>
      X64StoreFaultGuest.offsetOf_eq_none_iff.mpr (flat_regions_disjoint hm pos (Ne.symm hne) hin)
    cases rid with
    | stack =>
      simp only [GuestSearch.firstLoad, show m.stack = getRegion m .stack from rfl, hhit]
    | input =>
      simp only [GuestSearch.firstLoad,
        show m.stack.offsetOf v w.bytes = none from hmiss .stack (by decide),
        show m.input = getRegion m .input from rfl, hhit]
    | heap =>
      simp only [GuestSearch.firstLoad,
        show m.stack.offsetOf v w.bytes = none from hmiss .stack (by decide),
        show m.input.offsetOf v w.bytes = none from hmiss .input (by decide),
        show m.heap = getRegion m .heap from rfl, hhit]
    | rodata =>
      simp only [GuestSearch.firstLoad,
        show m.stack.offsetOf v w.bytes = none from hmiss .stack (by decide),
        show m.input.offsetOf v w.bytes = none from hmiss .input (by decide),
        show m.heap.offsetOf v w.bytes = none from hmiss .heap (by decide),
        show m.rodata = getRegion m .rodata from rfl, hhit]
  rcases hout with ⟨rid, hin, rfl⟩ | ⟨i, hi, hle, hb, rfl⟩ | ⟨rfl, noFlat, noCand⟩
  · have hp : (getRegion m rid, L.flatPtr rid) ∈ placed L m := by
      cases rid <;> simp [placed, getRegion]
    exact .inr ⟨host_ne_zero hm hp pos hin, (getRegion m rid, L.flatPtr rid), hp, hin, flat_load rid hin, rfl⟩
  · have he : v.toBitVec - (L.ext i).vmAddr = BitVec.ofNat 64 (v.toNat - (L.ext i).vmAddr.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have hv := v.toBitVec.isLt
      have e2 : v.toBitVec.toNat = v.toNat := rfl
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e2]
      omega
    rw [he]
    have hp : (pieceRegion L m i, (L.ext i).hostPtr) ∈ placed L m := by
      simp only [placed, List.mem_cons, List.mem_map, List.mem_range]
      exact .inr (.inr (.inr (.inr ⟨i, hi, rfl⟩)))
    have hinP : Within (pieceRegion L m i) v w.bytes.toNat := by
      refine ⟨hle, ?_⟩
      rw [piece_size hm hi]
      exact hb
    refine .inr ⟨host_ne_zero hm hp pos hinP, (pieceRegion L m i, (L.ext i).hostPtr), hp, hinP, ?_, rfl⟩
    have ppiece := hm.ext_ok.piece i hi
    have hhome := hm.ext_ok.home i hi
    have hpv : (pieceRegion L m i).vaddr.toNat = (L.ext i).vmAddr.toNat := rfl
    have hinHome : Within (X64HostOracle.regionOf m (L.home i)) v w.bytes.toNat := by
      have := ppiece.lo; have := ppiece.hi
      exact ⟨by omega, by omega⟩
    cases e : L.home i with
    | table => exact absurd e hhome.2.1
    | flat rid =>
      rw [e] at hinHome
      dsimp only [X64HostOracle.regionOf] at hinHome
      rw [flat_load rid hinHome]
      refine congrArg some (readRegionBytes_congr w fun j hj => ?_)
      have hplo := ppiece.lo
      rw [piece_get hm hi (by rw [hpv]; omega), e]
      rw [e] at hplo
      dsimp only [X64HostOracle.regionOf] at hplo ⊢
      congr 1; rw [hpv]; omega
    | ext idx =>
      rw [GuestSearch.load_eq_first]
      rw [e] at hinHome hhome
      dsimp only [X64HostOracle.regionOf] at hinHome
      have hmiss : ∀ r2 : MemRegionId, (getRegion m r2).offsetOf v w.bytes = none := by
        intro r2
        apply X64StoreFaultGuest.offsetOf_eq_none_iff.mpr
        rintro ⟨b1, b2⟩
        have hdj := hm.ext_flat_disj idx hhome.1 r2
        unfold X64HostOracle.guestDisjoint at hdj
        obtain ⟨a1, a2⟩ := hinHome
        omega
      simp only [GuestSearch.firstLoad,
        show m.stack.offsetOf v w.bytes = none from hmiss .stack,
        show m.input.offsetOf v w.bytes = none from hmiss .input,
        show m.heap.offsetOf v w.bytes = none from hmiss .heap,
        show m.rodata.offsetOf v w.bytes = none from hmiss .rodata]
      rw [firstLoad_ext hR hhome.1 hinHome]
      refine congrArg some (readRegionBytes_congr w fun j hj => ?_)
      have hplo := ppiece.lo
      rw [piece_get hm hi (by rw [hpv]; omega), e]
      rw [e] at hplo
      dsimp only [X64HostOracle.regionOf] at hplo ⊢
      congr 1; rw [hpv]; omega
  · refine .inl ⟨rfl, ?_⟩
    rw [GuestSearch.load_eq_first]
    have hmiss : ∀ r2 : MemRegionId, (getRegion m r2).offsetOf v w.bytes = none := fun r2 =>
      X64StoreFaultGuest.offsetOf_eq_none_iff.mpr (noFlat r2)
    simp only [GuestSearch.firstLoad,
      show m.stack.offsetOf v w.bytes = none from hmiss .stack,
      show m.input.offsetOf v w.bytes = none from hmiss .input,
      show m.heap.offsetOf v w.bytes = none from hmiss .heap,
      show m.rodata.offsetOf v w.bytes = none from hmiss .rodata]
    refine firstLoad_none fun r hr hin => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    have hidx' : idx < m.extRegions.size := by simpa using hidx
    have er : m.extRegions.toList[idx] = m.extRegions[idx]! := by rw [getElem!_pos m.extRegions idx hidx']; simp
    rw [er] at hin
    obtain ⟨k, hc, -, he⟩ := hm.ext_ok.covers idx hidx' v w.bytes.toNat pos hle8 hin.1 (by have := hin.2; omega)
    exact noCand k hc (by have := hc.le; omega)

theorem load_wrap_none {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hm : GuestMapped ver env L m s) {v : UInt64} {width : Nat} (hw1 : 1 ≤ width)
    (hov : 2 ^ 64 ≤ v.toNat + (width - 1)) : ArmLoadOut L m v width 0#64 := by
  have hsz := placed_sized hm
  refine .inr (.inr ⟨rfl, fun rid ⟨h1, h2⟩ => ?_, fun k hk hb => ?_⟩)
  · have hz : Sized (getRegion m rid) :=
      hsz (getRegion m rid, L.flatPtr rid) (by cases rid <;> simp [placed, getRegion])
    have := hz.1; omega
  · have hz : Sized (pieceRegion L m k) := by
      refine hsz (pieceRegion L m k, (L.ext k).hostPtr) ?_
      simp only [placed, List.mem_cons, List.mem_map, List.mem_range]
      exact .inr (.inr (.inr (.inr ⟨k, hk.lt, rfl⟩)))
    have h1 := hz.1
    rw [piece_size hm hk.lt] at h1
    show False
    have : (L.ext k).vmAddr.toNat + (L.ext k).len.toNat ≤ 2 ^ 64 := h1
    have := hk.le
    omega

theorem not_armLoadNeedsHost_of_load_some {ver : Version} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : ArmState} (hm : GuestMapped ver env L m s) {w : MemWidth} {v x : UInt64}
    (hl : m.load w v = some x) : ¬ ArmLoadNeedsHost L m v w.bytes.toNat := by
  rintro ⟨_, hflat, c, hc, hnotb, _⟩
  rw [GuestSearch.load_eq_first] at hl
  have hmiss : ∀ r2 : MemRegionId, (getRegion m r2).offsetOf v w.bytes = none := fun r2 =>
    X64StoreFaultGuest.offsetOf_eq_none_iff.mpr (hflat r2)
  simp only [GuestSearch.firstLoad,
    show m.stack.offsetOf v w.bytes = none from hmiss .stack,
    show m.input.offsetOf v w.bytes = none from hmiss .input,
    show m.heap.offsetOf v w.bytes = none from hmiss .heap,
    show m.rodata.offsetOf v w.bytes = none from hmiss .rodata] at hl
  have hnone : GuestSearch.firstLoad w v m.extRegions.toList = none := by
    refine firstLoad_none fun r hr hin => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    have hidx' : idx < m.extRegions.size := by simpa using hidx
    have er : m.extRegions.toList[idx] = m.extRegions[idx]! := by rw [getElem!_pos m.extRegions idx hidx']; simp
    rw [er] at hin
    obtain ⟨k, hk, -, he⟩ := hm.ext_ok.covers idx hidx' v w.bytes.toNat (memWidth_bytes_pos w).1
      (X64StoreFaultGuest.memWidth_bytes_le w) hin.1 (by have := hin.2; omega)
    have := hk.unique hc
    subst this
    exact hnotb (by have := hk.le; omega)
  rw [hnone] at hl
  cases hl

/-! ## 4. Save, host `FAULT_LOAD_AV` callback, restore, and `lazyBlock` -/

def savedLoadCells (s : ArmState) (C S : Nat) : List Cell :=
  [⟨BitVec.ofNat 64 (S - 16), S - 16, 8, r (.GPR (gprOf 10)) s⟩,
   ⟨BitVec.ofNat 64 (S - 32), S - 32, 16, pairOf s (gprOf 8) (gprOf 9)⟩,
   ⟨BitVec.ofNat 64 (S - 48), S - 48, 16, pairOf s (gprOf 6) (gprOf 7)⟩,
   ⟨BitVec.ofNat 64 (S - 64), S - 64, 16, pairOf s (gprOf 4) (gprOf 5)⟩,
   ⟨BitVec.ofNat 64 (S - 80), S - 80, 16, pairOf s (gprOf 2) (gprOf 3)⟩,
   ⟨BitVec.ofNat 64 (S - 96), S - 96, 16, pairOf s (gprOf 0) (gprOf 1)⟩,
   ⟨BitVec.ofNat 64 (S - 112), S - 112, 16, pairOf s xCtx 30#5⟩,
   ⟨BitVec.ofNat 64 (C + 0x60), C + 0x60, 4, 0#32⟩,
   ⟨BitVec.ofNat 64 (C + 0x104), C + 0x104, 4, 1#32⟩,
   ⟨BitVec.ofNat 64 (C + 0x100), C + 0x100, 4, BitVec.setWidth 32 (r (.GPR xWin1) s)⟩,
   ⟨BitVec.ofNat 64 (C + 0xF8), C + 0xF8, 8, r (.GPR xWin0) s⟩,
   ⟨BitVec.ofNat 64 (C + 0x58), C + 0x58, 8, r (.GPR xCu) s⟩]

def headLoadCells (s : ArmState) (C S : Nat) : List Cell := (savedLoadCells s C S).drop 6

theorem loadSaveHead (base : BitVec 64) (i : Nat) (s : ArmState) (C S : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s loadSaveWords)
    (hsp : CheckSPAlignment s) (hC : (r (.GPR xCtx) s).toNat = C) (hS : (r (.GPR 31#5) s).toNat = S)
    (hroom : 112 ≤ S) (hCfit : C + 0x118 ≤ 2 ^ 64) (hsep : C + 0x118 ≤ S - 112 ∨ S ≤ C) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Mid base i 10 s C S (headLoadCells s C S) t := by
  have hSlt := (r (.GPR 31#5) s).isLt
  have hCb : r (.GPR xCtx) s = BitVec.ofNat 64 C := by rw [← hC, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hSb : r (.GPR 31#5) s = BitVec.ofNat 64 S := by rw [← hS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨s1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_addImm64 _ (wordAddr base i) 21#5 21#5 1#12 (by decide))
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨s2, c2, g2, _, e2⟩ := c1.step (j := i + 2)
    (stepSpec_movReg64 _ (wordAddr base (i + 1)) xCallDepth xWin0 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨s3, c3, g3, _, e3⟩ := c2.step (j := i + 3)
    (stepSpec_movReg64 _ (wordAddr base (i + 2)) xFrameTop xWin1 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have v3 : r (.GPR xCallDepth) s3 = r (.GPR xWin0) s :=
    (g3.gpr _ (by decide)).trans (e2.trans (g1.gpr _ (by decide)))
  have n3 : r (.GPR xFrameTop) s3 = r (.GPR xWin1) s :=
    e3.trans ((g2.gpr _ (by decide)).trans (g1.gpr _ (by decide)))
  have k3 : r (.GPR 21#5) s3 = r (.GPR 21#5) s + 1#64 :=
    (g3.gpr _ (by decide)).trans ((g2.gpr _ (by decide)).trans e1)
  have x3 : r (.GPR xCtx) s3 = BitVec.ofNat 64 C := (c3.frame.gpr _ (by decide)).trans hCb
  have m3 : ∀ x : BitVec 64, ¬ SaveArea C S x.toNat → s3.mem x = s.mem x :=
    fun x _ => congrFun c3.frame.mem_eq_of_pure x
  obtain ⟨s4, w4⟩ := str64 11#12 (by decide) (by decide) c3.pc c3.frame.err (c3.fetch (hw 3 (by decide)))
  have p4 := w4.program.trans c3.frame.prog
  obtain ⟨l4, m4⟩ := Track.store (Cells.nil s3) m3 w4.mem (C + 0x58)
    (by rw [x3, show (BitVec.zeroExtend 64 11#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x58 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp) (fun x h1 h2 => .inl (by omega))
  obtain ⟨s5, w5⟩ := str64 31#12 (by decide) (by decide) w4.pc w4.err (fetch_prog p4 (hw 4 (by decide)))
  have p5 := w5.program.trans p4
  obtain ⟨l5, m5⟩ := Track.store l4 m4 w5.mem (C + 0xF8)
    (by rw [w4.gpr, x3, show (BitVec.zeroExtend 64 31#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0xF8 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inl (by omega)))
  obtain ⟨s6, w6⟩ := str32 64#12 (by decide) (by decide) w5.pc w5.err (fetch_prog p5 (hw 5 (by decide)))
  have p6 := w6.program.trans p5
  obtain ⟨l6, m6⟩ := Track.store l5 m5 w6.mem (C + 0x100)
    (by rw [w5.gpr, w4.gpr, x3, show (BitVec.zeroExtend 64 64#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x100 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inl (by omega)))
  obtain ⟨s7, c7, g7, _, e7⟩ := (Cur.start w6.pc w6.err).step (j := i + 7)
    (stepSpec_movz64 _ (wordAddr base (i + 6)) xTmp1 _ 0#2 (by decide))
    ⟨w6.pc, fetch_prog p6 (hw 6 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have p7 := g7.prog.trans p6
  have mm7 : s7.mem = s6.mem := g7.mem_eq_of_pure
  have t7 : r (.GPR xTmp1) s7 = 1#64 := e7.trans (by decide)
  have r7 : ∀ rn, rn ≠ xTmp1 → r (.GPR rn) s7 = r (.GPR rn) s3 := fun rn hn =>
    (g7.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm hn))).trans
      ((w6.gpr rn).trans ((w5.gpr rn).trans (w4.gpr rn)))
  obtain ⟨s8, w8⟩ := str32 65#12 (by decide) (by decide) c7.pc g7.err (fetch_prog p7 (hw 7 (by decide)))
  have p8 := w8.program.trans p7
  obtain ⟨l8, m8⟩ := Track.store (l6.keep mm7) (fun x hx => (congrFun mm7 x).trans (m6 x hx)) w8.mem (C + 0x104)
    (by rw [r7 _ (by decide), x3, show (BitVec.zeroExtend 64 65#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x104 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inl (by omega)))
  obtain ⟨s9, w9⟩ := str32zr 24#12 (by decide) w8.pc w8.err (fetch_prog p8 (hw 8 (by decide)))
  have p9 := w9.program.trans p8
  obtain ⟨l9, m9⟩ := Track.store l8 m8 w9.mem (C + 0x60)
    (by rw [w8.gpr, r7 _ (by decide), x3, show (BitVec.zeroExtend 64 24#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x60 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  have r9 : ∀ rn, rn ≠ xTmp1 → r (.GPR rn) s9 = r (.GPR rn) s3 := fun rn hn =>
    (w9.gpr rn).trans ((w8.gpr rn).trans (r7 rn hn))
  have old : ∀ rn, rn ≠ xCallDepth → rn ≠ xFrameTop → rn ≠ 21#5 → r (.GPR rn) s3 = r (.GPR rn) s :=
    fun rn h1 h2 h3 => (g3.gpr rn (regBit_disj_of_ne (a := xFrameTop) (b := rn) (Ne.symm h2))).trans
      ((g2.gpr rn (regBit_disj_of_ne (a := xCallDepth) (b := rn) (Ne.symm h1))).trans
        (g1.gpr rn (regBit_disj_of_ne (a := 21#5) (b := rn) (Ne.symm h3))))
  have sp9 : r (.GPR 31#5) s9 = r (.GPR 31#5) s := (r9 _ (by decide)).trans (old _ (by decide) (by decide) (by decide))
  have eS : r (.GPR 31#5) s9 + (BitVec.signExtend 64 (BitVec.ofInt 7 (-14)) <<< 3) = BitVec.ofNat 64 (S - 112) := by
    rw [sp9, hSb, show (BitVec.signExtend 64 (BitVec.ofInt 7 (-14)) <<< 3 : BitVec 64) = -112#64 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨s10, st10, pc10, er10, pg10, sp10, g10, mm10⟩ := stpPre (a := xCtx) (b := 30#5) (BitVec.ofInt 7 (-14))
    (by decide) (by decide) (CheckSPAlignment_of_r_sp_eq sp9 hsp) w9.pc w9.err (fetch_prog p9 (hw 9 (by decide))) eS
  have p10 := pg10.trans p9
  have r10 : ∀ rn, rn ≠ 31#5 → rn ≠ xTmp1 → r (.GPR rn) s10 = r (.GPR rn) s3 := fun rn h1 h2 => (g10 rn h1).trans (r9 rn h2)
  have orig : ∀ rn, rn ≠ xCallDepth → rn ≠ xFrameTop → rn ≠ 21#5 → rn ≠ xTmp1 → r (.GPR rn) s9 = r (.GPR rn) s :=
    fun rn h1 h2 h3 h4 => (r9 rn h4).trans (old rn h1 h2 h3)
  rw [orig 30#5 (by decide) (by decide) (by decide) (by decide),
    orig xCtx (by decide) (by decide) (by decide) (by decide)] at mm10
  obtain ⟨l10, m10⟩ := Track.store l9 m9 mm10 (S - 112) rfl
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inr (by omega)))
  have al10 : CheckSPAlignment s10 := aligned_sub s hsp s10 (-7) (by
    rw [sp10, ← eS, sp9]; congr 1)
  have cv : r (.GPR xCallDepth) s4 = r (.GPR xWin0) s := (w4.gpr _).trans v3
  have cn : r (.GPR xFrameTop) s5 = r (.GPR xWin1) s := (w5.gpr _).trans ((w4.gpr _).trans n3)
  have ccu : r (.GPR xCu) s3 = r (.GPR xCu) s := old _ (by decide) (by decide) (by decide)
  have ck : BitVec.setWidth 32 (r (.GPR xTmp1) s7) = 1#32 := by rw [t7]; rfl
  rw [cv, cn, ccu, ck] at l10
  obtain ⟨ka, ra⟩ := c3.run
  obtain ⟨kb, rb⟩ := c7.run
  exact ⟨_, s10, ((ra.trans (.succ w4.step (.succ w5.step (.succ w6.step (.zero _))))).trans rb).trans
      (.succ w8.step (.succ w9.step (.succ st10 (.zero _)))),
    ⟨pc10, er10, p10, l10, m10, sp10, al10, (r10 _ (by decide) (by decide)).trans v3,
      (r10 _ (by decide) (by decide)).trans n3, (r10 _ (by decide) (by decide)).trans k3,
      fun rn h0 h1 h2 h3 h4 => (r10 rn h0 h4).trans (old rn h1 h2 h3)⟩⟩

theorem loadSave (base : BitVec 64) (i : Nat) (s : ArmState) (C S : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s loadSaveWords)
    (hsp : CheckSPAlignment s) (hC : (r (.GPR xCtx) s).toNat = C) (hS : (r (.GPR 31#5) s).toNat = S)
    (hroom : 112 ≤ S) (hCfit : C + 0x118 ≤ 2 ^ 64) (hsep : C + 0x118 ≤ S - 112 ∨ S ≤ C) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Mid base i 16 s C S (savedLoadCells s C S) t := by
  obtain ⟨k1, u, r1, h1⟩ := loadSaveHead base i s C S hpc herr hw hsp hC hS hroom hCfit hsep
  have hSlt : S < 2 ^ 64 := by rw [← hS]; exact (r (.GPR 31#5) s).isLt
  have e1 : S - 16 = S - 112 + 96 := by omega
  have e2 : S - 32 = S - 112 + 80 := by omega
  have e3 : S - 48 = S - 112 + 64 := by omega
  have e4 : S - 64 = S - 112 + 48 := by omega
  have e5 : S - 80 = S - 112 + 32 := by omega
  have e6 : S - 96 = S - 112 + 16 := by omega
  unfold savedLoadCells
  rw [e1, e2, e3, e4, e5, e6]
  have h : Mid base i 10 s C S
      [⟨BitVec.ofNat 64 (S - 112), S - 112, 16, pairOf s xCtx 30#5⟩,
       ⟨BitVec.ofNat 64 (C + 0x60), C + 0x60, 4, 0#32⟩, ⟨BitVec.ofNat 64 (C + 0x104), C + 0x104, 4, 1#32⟩,
       ⟨BitVec.ofNat 64 (C + 0x100), C + 0x100, 4, BitVec.setWidth 32 (r (.GPR xWin1) s)⟩,
       ⟨BitVec.ofNat 64 (C + 0xF8), C + 0xF8, 8, r (.GPR xWin0) s⟩,
       ⟨BitVec.ofNat 64 (C + 0x58), C + 0x58, 8, r (.GPR xCu) s⟩] u := h1
  obtain ⟨u1, t1, h⟩ := h.spill (gprOf 0) (gprOf 1) 2#7 16 hSlt hroom (by decide) (by decide) (hw 10 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u2, t2, h⟩ := h.spill (gprOf 2) (gprOf 3) 4#7 32 hSlt hroom (by decide) (by decide) (hw 11 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u3, t3, h⟩ := h.spill (gprOf 4) (gprOf 5) 6#7 48 hSlt hroom (by decide) (by decide) (hw 12 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u4, t4, h⟩ := h.spill (gprOf 6) (gprOf 7) 8#7 64 hSlt hroom (by decide) (by decide) (hw 13 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u5, t5, h⟩ := h.spill (gprOf 8) (gprOf 9) 10#7 80 hSlt hroom (by decide) (by decide) (hw 14 (by decide))
    (by decide) (by omega) (by simp <;> omega)
  obtain ⟨u6, w6⟩ := str64sp (rt := gprOf 10) 12#12 (by decide) h.align h.pc h.err (fetch_prog h.prog (hw 15 (by decide)))
  have hm := w6.mem
  rw [h.gpr (gprOf 10) (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
  obtain ⟨l6, m6⟩ := Track.store h.cells h.mem hm (S - 112 + 96)
    (by rw [h.sp, show (BitVec.zeroExtend 64 12#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 96 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (.inr (by omega)))
  exact ⟨_, u6, r1.trans (.succ t1 (.succ t2 (.succ t3 (.succ t4 (.succ t5 (.succ w6.step (.zero _))))))),
    ⟨w6.pc, w6.err, w6.program.trans h.prog, l6, m6, (w6.gpr _).trans h.sp,
      CheckSPAlignment_of_r_sp_eq (w6.gpr 31#5) h.align, (w6.gpr _).trans h.addr, (w6.gpr _).trans h.width,
      (w6.gpr _).trans h.count, fun rn h0 h1 h2 h3 h4 => (w6.gpr rn).trans (h.gpr rn h0 h1 h2 h3 h4)⟩⟩

/-- State after the `FAULT_LOAD_AV` callback returned. -/
structure LoadBack (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (base : BitVec 64) (i : Nat)
    (s : ArmState) (v : UInt64) (width : Nat) (S : Nat) (t : ArmState) : Prop where
  pc      : r .PC t = wordAddr base (i + 17)
  err     : r .ERR t = .None
  prog    : t.program = s.program
  sp      : r (.GPR 31#5) t = BitVec.ofNat 64 (S - 112)
  align   : CheckSPAlignment t
  addr    : r (.GPR xCallDepth) t = v.toBitVec
  len     : r (.GPR xFrameTop) t = BitVec.ofNat 64 width
  count   : r (.GPR 21#5) t = r (.GPR 21#5) s + 1#64
  saved   : ∀ rn : BitVec 5, 22 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t = r (.GPR rn) s
  spilled : Cells t ((savedCells s env.ctx.toNat S).take 7)
  above   : ∀ x : BitVec 64, S ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x
  held    : RegsHeld env s t
  result  : ∃ q, LoadFaultResult ver env L m v width (r (.GPR xCu) s) q t
  ready   : HostReady env t

theorem hostLoadFault {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    (H : HostCallContract ver env sys) (base : BitVec 64) (i : Nat) (s : ArmState) (g : HostSide)
    (S : Nat) (v : UInt64) (width : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s loadSaveWords)
    (hblr : fetch_inst (wordAddr base (i + 16)) s = some (encodeBlr xTmp2))
    (hsp : CheckSPAlignment s) (hx : r (.GPR xCtx) s = env.ctx) (hS : (r (.GPR 31#5) s).toNat = S)
    (hlo : env.stack.base.toNat + 112 ≤ S) (hhi : S ≤ env.stack.base.toNat + env.stack.len)
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s)
    (ht2 : r (.GPR xTmp2) s = env.tramp s) (hwd : 1 ≤ width ∧ width < 2 ^ 32)
    (hv : r (.GPR xWin0) s = v.toBitVec) (hn : r (.GPR xWin1) s = BitVec.ofNat 64 width) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ LoadBack ver env L m base i s v width S t := by
  have hcs := hwf.ctx_stack
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  dsimp only at hcs hcc
  obtain ⟨k1, u, r1, h1⟩ := loadSave base i s env.ctx.toNat S hpc herr hw hsp (by rw [hx]) hS (by omega) (by omega) (by omega)
  have x1 : r (.GPR xCtx) u = env.ctx := (h1.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx
  have ctxAt : ∀ d, d ≤ 0x118 → env.ctx + BitVec.ofNat 64 d = BitVec.ofNat 64 (env.ctx.toNat + d) := by
    intro d hd
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have tr1 : env.tramp u = env.tramp s := by
    unfold HostEnv.tramp HostEnv.field64
    refine read_congr (by decide) (fun k hk => h1.mem _ ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]
    unfold SaveArea
    omega
  have t2u : r (.GPR xTmp2) u = env.tramp u :=
    (h1.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ht2.trans tr1.symm)
  generalize hq : w .PC (r (.GPR xTmp2) u) (w (.GPR 30#5) (r .PC u + 4#64) u) = q
  have qm : q.mem = u.mem := by rw [← hq]; simp only [ArmState.mem_w_eq_mem]
  have qr : ∀ rn : BitVec 5, rn ≠ 30#5 → r (.GPR rn) q = r (.GPR rn) u := by
    intro rn h; rw [← hq, r_of_w_different (by simp), r_of_w_different (by simp [h])]
  have qerr : r .ERR q = .None := by
    rw [← hq, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h1.err
  have qprog : q.program = u.program := by rw [← hq]; simp only [w_program]
  have rdq : ∀ (n : Nat) (a : BitVec 64), n < 2 ^ 64 → read_mem_bytes n a q = read_mem_bytes n a u :=
    fun n a hn => read_congr hn (fun _ _ => congrFun qm _)
  have trq : HostReady env q := htr.congr hwf (fun x hx => (congrFun qm x).trans (h1.mem x (by
    have := hwf.ready_apart hx
    unfold SaveArea; omega)))
  have cell : ∀ (d n : Nat) (val : BitVec (n * 8)), d ≤ 0x118 → n < 2 ^ 64 →
      (⟨BitVec.ofNat 64 (env.ctx.toNat + d), env.ctx.toNat + d, n, val⟩ : Cell) ∈ savedLoadCells s env.ctx.toNat S →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) q = val := by
    intro d n val hd hn hc
    rw [rdq n _ hn, ctxAt d hd]
    exact h1.cells.get hc
  have spq : r (.GPR 31#5) q = BitVec.ofNat 64 (S - 112) := (qr _ (by decide)).trans h1.sp
  have spn : (BitVec.ofNat 64 (S - 112)).toNat = S - 112 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have entry : LoadFaultEntry ver env L m v width (r (.GPR xCu) s) q := by
    refine ⟨⟨(qr _ (by decide)).trans x1, ?_, by rw [spq, spn]; omega, qerr⟩, ?_, ?_, ?_, hwd.1, hwd.2, ?_, ?_, ?_⟩
    · have ha : Aligned (r (.GPR 31#5) u) 4 := by
        simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using h1.align
      rw [spq, ← h1.sp]
      exact aligned4_mod ha
    · exact cell 0x104 4 1#32 (by omega) (by decide) (by simp [savedLoadCells])
    · exact (cell 0xF8 8 (r (.GPR xWin0) s) (by omega) (by decide) (by simp [savedLoadCells])).trans hv
    · refine (cell 0x100 4 (BitVec.setWidth 32 (r (.GPR xWin1) s)) (by omega) (by decide) (by simp [savedLoadCells])).trans ?_
      rw [hn]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · exact cell 0x60 4 0#32 (by omega) (by decide) (by simp [savedLoadCells])
    · exact cell 0x58 8 (r (.GPR xCu) s) (by omega) (by decide) (by simp [savedLoadCells])
    · exact mapped_saveArea hm hwf hlo hhi (fun x hx => (congrFun qm x).trans (h1.mem x hx))
  obtain ⟨t, g', hc⟩ := H.returns (g := g) (.inl (.inr ⟨L, m, v, width, _, entry⟩))
  obtain ⟨hres, hg⟩ := H.load_sound hc entry
  subst hg
  have ab := H.aapcs hc
  have hf16 : fetch_inst (r .PC u) u = some (encodeBlr xTmp2) := by
    rw [h1.pc]; exact fetch_prog h1.prog hblr
  obtain ⟨st, pc⟩ := blr_call H h1.err (by decide) hf16 x1 t2u (by rw [tr1]; exact htr.outside) (t := t) (g' := g')
    (by rw [hq]; exact hc)
  have high : ∀ x : BitVec 64, S - 112 ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = u.mem x :=
    fun x h1' h2' => (ab.frames x (by rw [spq, spn]; exact h1') h2').trans (congrFun qm x)
  have keep : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t = r (.GPR rn) u := by
    intro rn h1' h2'
    exact (ab.saved rn h1' h2').trans (qr rn (by rintro rfl; revert h2'; decide))
  have takeEq : (savedLoadCells s env.ctx.toNat S).take 7 = (savedCells s env.ctx.toNat S).take 7 := rfl
  refine ⟨_, t, (stepN_oracle H g' r1).trans st, ?_, ab.err, ab.program.trans (qprog.trans h1.prog),
    ab.sp.trans spq, CheckSPAlignment_of_r_sp_eq (ab.sp.trans (qr _ (by decide))) h1.align,
    (keep _ (by decide) (by decide)).trans (h1.addr.trans hv), (keep _ (by decide) (by decide)).trans (h1.width.trans hn),
    (keep _ (by decide) (by decide)).trans h1.count, fun rn h2 h3 => (keep rn (by omega) h3).trans (h1.gpr rn ?_ ?_ ?_ ?_ ?_),
    ?_, fun x h2 h3 => (high x (by omega) h3).trans (h1.mem x ?_),
    fun x h2 h3 => (hres.regs x h2 h3).trans ((congrFun qm x).trans (h1.mem x ?_)), ⟨_, hres⟩,
    ab.ready trq⟩
  · rw [pc, h1.pc, wordAddr_succ]
  all_goals first
    | (rintro rfl; revert h2 h3; decide)
    | skip
  · rw [← takeEq]
    intro c hc'
    have hin := h1.cells c (List.mem_of_mem_take hc')
    refine ⟨hin.1, hin.2.1, (read_congr (by have := hin.2.1.2; omega) (fun k hk => high _ ?_ ?_)).trans hin.2.2⟩ <;>
      rw [add_toNat (by have := hin.2.1.1; omega), hin.1] <;>
      simp only [savedLoadCells, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hk ⊢ <;> omega
  all_goals (unfold SaveArea; omega)

theorem restoreLoad {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {base : BitVec 64}
    {i S width : Nat} {s t : ArmState} {v : UInt64} (h : LoadBack ver env L m base i s v width S t)
    (hx : r (.GPR xCtx) s = env.ctx) (hroom : 112 ≤ S) (hSlt : S < 2 ^ 64)
    (hw : HasWords base (i + 17) s restoreWords) :
    ∃ k u, StepN arm64HostMachine k t u ∧ Restored env base (i + 27) s t v S u := by
  have ft : ∀ {j : Nat} {op : BitVec 32}, fetch_inst (wordAddr base j) s = some op →
      fetch_inst (wordAddr base j) t = some op := fun hf => fetch_prog h.prog hf
  obtain ⟨u1, st1, p1, er1, pg1, m1, v1, o1⟩ := ldr64sp (rt := gprOf 10) 12#12 (by decide) h.align h.pc h.err (ft (hw 0 (by decide)))
  have e1 : r (.GPR (gprOf 10)) u1 = r (.GPR (gprOf 10)) s := by
    rw [v1, h.sp, show (BitVec.zeroExtend 64 12#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 96 by decide,
      ← BitVec.ofNat_add, show S - 112 + 96 = S - 16 by omega]
    exact h.spilled.get (lo := S - 16) (by simp [savedCells])
  have q1 : Rest base (i + 17 + 1) s t [gprOf 10] u1 := by
    refine ⟨⟨1, .succ st1 (.zero _)⟩, p1, er1, pg1, m1, fun rn hrn => ?_, fun rn hrn => .inl (o1 rn ?_)⟩
    · rw [List.mem_singleton.mp hrn]; exact e1
    · rintro rfl; revert hrn; decide
  obtain ⟨u2, q2⟩ := q1.pair (gprOf 8) (gprOf 9) 10#7 80 h.sp h.align h.spilled
    (by rw [show S - 112 + 80 = S - 32 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 1 (by decide))) (by decide)
  obtain ⟨u3, q3⟩ := q2.pair (gprOf 6) (gprOf 7) 8#7 64 h.sp h.align h.spilled
    (by rw [show S - 112 + 64 = S - 48 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 2 (by decide))) (by decide)
  obtain ⟨u4, q4⟩ := q3.pair (gprOf 4) (gprOf 5) 6#7 48 h.sp h.align h.spilled
    (by rw [show S - 112 + 48 = S - 64 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 3 (by decide))) (by decide)
  obtain ⟨u5, q5⟩ := q4.pair (gprOf 2) (gprOf 3) 4#7 32 h.sp h.align h.spilled
    (by rw [show S - 112 + 32 = S - 80 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 4 (by decide))) (by decide)
  obtain ⟨u6, q6⟩ := q5.pair (gprOf 0) (gprOf 1) 2#7 16 h.sp h.align h.spilled
    (by rw [show S - 112 + 16 = S - 96 by omega]; simp [savedCells]) (by decide) (by decide) (by decide) (ft (hw 5 (by decide))) (by decide)
  have sp6 : r (.GPR 31#5) u6 = r (.GPR 31#5) t := (q6.kept 31#5 (by decide)).resolve_right (by decide)
  obtain ⟨u7, st7, p7, er7, pg7, sp7, a7, b7, o7, m7⟩ := ldpPost (a := xCtx) (b := 30#5) 14#7 (by decide) (by decide) (by decide)
    q6.pc q6.err (CheckSPAlignment_of_r_sp_eq sp6 h.align) (fetch_prog q6.prog (ft (hw 6 (by decide))))
    (x := r (.GPR xCtx) s) (y := r (.GPR 30#5) s) (by
      rw [sp6, h.sp]
      exact (read_congr (by decide) (fun _ _ => congrFun q6.mem _)).trans (h.spilled.get (lo := S - 112) (v := pairOf s xCtx 30#5) (by simp [savedCells])))
  have sp7' : r (.GPR 31#5) u7 = BitVec.ofNat 64 S := by
    rw [sp7, sp6, h.sp, show (BitVec.signExtend 64 14#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 112 by decide,
      ← BitVec.ofNat_add, show S - 112 + 112 = S by omega]
  have g7 : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) u7 = r (.GPR (sbpfGpr k.val)) s := by
    intro k
    have hne : ∀ k : Fin 11, sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ xCtx ∧ sbpfGpr k.val ≠ 30#5 := by decide
    have hmem : ∀ k : Fin 11, sbpfGpr k.val ∈ ([gprOf 0, gprOf 1, gprOf 2, gprOf 3, gprOf 4, gprOf 5, gprOf 6,
        gprOf 7, gprOf 8, gprOf 9, gprOf 10] : List (BitVec 5)) := by decide
    exact (o7 _ (hne k).1 (hne k).2.1 (hne k).2.2).trans (q6.got _ (hmem k))
  have k7 : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) u7 = r (.GPR rn) t := by
    intro rn h1 h2
    have n30 : rn ≠ 30#5 := by rintro rfl; revert h2; decide
    refine (o7 rn ?_ ?_ n30).trans ((q6.kept rn h1).resolve_right n30)
    · rintro rfl; revert h2; decide
    · rintro rfl; revert h1; decide
  have mt : u7.mem = t.mem := m7.trans q6.mem
  have rdt : ∀ n a, n < 2 ^ 64 → read_mem_bytes n a u7 = read_mem_bytes n a t :=
    fun n a hn => read_congr hn (fun _ _ => congrFun mt _)
  have pt : u7.program = s.program := pg7.trans (q6.prog.trans h.prog)
  obtain ⟨u8, c8, g8, _, e8⟩ := (Cur.start p7 er7).step (j := i + 17 + 8)
    (stepSpec_ldr64 _ (wordAddr base (i + 17 + 7)) xCu xCtx 11#12 (by decide) (by decide))
    ⟨p7, fetch_prog pt (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [a7, hx, show (BitVec.zeroExtend 64 11#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x58 by decide, rdt _ _ (by decide)] at e8
  have e8 : r (.GPR xCu) u8 = r (.GPR xCu) s := e8.trans h.result.choose_spec.cu
  obtain ⟨u9, c9, g9, _, e9⟩ := c8.step (j := i + 17 + 9)
    (stepSpec_ldr32 _ (wordAddr base (i + 17 + 8)) xTmp1 xCtx 24#12 (by decide) (by decide))
    ⟨c8.pc, c8.fetch (fetch_prog pt (hw 8 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [g8.gpr xCtx (by decide), a7, hx, show (BitVec.zeroExtend 64 24#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x60 by decide,
    read_congr (s := t) (by decide) (fun _ _ => (congrFun c8.frame.mem_eq_of_pure _).trans (congrFun mt _))] at e9
  obtain ⟨u10, c10, g10, _, e10⟩ := c9.step (j := i + 17 + 10)
    (stepSpec_movReg64 _ (wordAddr base (i + 17 + 9)) xWin0 xCallDepth (by decide) (by decide))
    ⟨c9.pc, c9.fetch (fetch_prog pt (hw 9 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have f := c10.frame
  obtain ⟨ka, ra⟩ := q6.run
  obtain ⟨kb, rb⟩ := c10.run
  refine ⟨_, u10, (ra.trans (.succ st7 (.zero _))).trans rb, c10.pc, f.err, f.prog.trans pt,
    f.mem_eq_of_pure.trans mt, f.sp.trans sp7', fun k => ?_, (f.gpr _ (by decide)).trans a7,
    (f.gpr _ (by decide)).trans b7, (g10.gpr _ (by decide)).trans ((g9.gpr _ (by decide)).trans e8),
    (g10.gpr _ (by decide)).trans e9, ?_, fun rn h1 h2 => ?_⟩
  · have key : ∀ k : Fin 11, (((0 ||| regBit xCu.toNat ||| regBit xTmp1.toNat ||| regBit xWin0.toNat) &&&
        regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
    exact (f.gpr _ (key k)).trans (g7 k)
  · rw [e10, g9.gpr _ (by decide), g8.gpr _ (by decide), k7 _ (by decide) (by decide)]
    exact h.addr
  · have key : ∀ x : Fin 32, 19 ≤ x.val → (((0 ||| regBit xCu.toNat ||| regBit xTmp1.toNat ||| regBit xWin0.toNat) &&&
        regBit x.val) == 0) = true := by decide
    exact (f.gpr rn (key rn.toFin h1)).trans (k7 rn h1 h2)

theorem goBackLoad (ver : Version) (env : HostEnv) (base : BitVec 64) (i : Nat) (hi : 109 ≤ i) (u : ArmState) (F : Nat)
    (hpc : r .PC u = wordAddr base i) (herr : r .ERR u = .None)
    (hw : HasWords base i u (tableFillWords ver ++ loadTailWords (tableFillWords ver).length))
    (hx : r (.GPR xCtx) u = env.ctx) (hF : (r (.GPR 29#5) u).toNat = F) (hFfit : F + 160 ≤ 2 ^ 64)
    (hC : env.ctx.toNat + 0x118 ≤ 2 ^ 64) (hsep : env.ctx.toNat + 0x118 ≤ F ∨ F + 160 ≤ env.ctx.toNat) :
    ∃ k t, StepN arm64HostMachine k u t ∧ r .PC t = wordAddr base (i - 109) ∧ WentBack ver env F u t := by
  obtain ⟨w5, w6⟩ := hw.append
  obtain ⟨t5, h5⟩ := rebuild ver base i u F env.ctx.toNat (fun o => env.field64 u o) hpc herr w5 hF (by rw [hx]) hFfit hC hsep
    (fun o _ => by rw [hx]; rfl)
  obtain ⟨t6, c6, g6, _, e6⟩ := (Cur.start h5.pc h5.err).step (j := i + (tableFillWords ver).length + 1)
    (stepSpec_movReg64 _ _ xWin0 xCallDepth (by decide) (by decide))
    ⟨h5.pc, fetch_prog h5.prog (w6 0 (by simp [loadTailWords]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨t7, c7, g7, _, e7⟩ := c6.step (j := i + (tableFillWords ver).length + 2)
    (stepSpec_movReg64 _ (wordAddr base (i + (tableFillWords ver).length + 1)) xWin1 xFrameTop (by decide) (by decide))
    ⟨c6.pc, c6.fetch (fetch_prog h5.prog (w6 1 (by simp [loadTailWords])))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have hT : (tableFillWords ver).length ≤ 100 := by cases ver <;> decide
  obtain ⟨t8, c8, g8, _⟩ := c7.step (j := i - 109)
    (stepSpec_b _ (wordAddr base (i + (tableFillWords ver).length + 2)) _)
    ⟨c7.pc, c7.fetch (fetch_prog h5.prog (w6 2 (by simp [loadTailWords])))⟩ (fun u hu => by
      rw [hu]
      have := back26 base (i + (tableFillWords ver).length + 2) (111 + (tableFillWords ver).length) (by omega) (by omega)
      rwa [show i + (tableFillWords ver).length + 2 - (111 + (tableFillWords ver).length) = i - 109 by omega] at this)
  have m8 : t8.mem = t5.mem := c8.frame.mem_eq_of_pure
  obtain ⟨n5, rr5⟩ := h5.run
  obtain ⟨n8, rr8⟩ := c8.run
  refine ⟨_, t8, rr5.trans rr8, c8.pc, c8.frame.err, c8.frame.prog.trans h5.prog, c8.frame.sp.trans h5.sp,
    fun rn h => (c8.frame.gpr rn (mask_mono h (by decide))).trans (h5.gpr rn (mask_mono h (by decide))), ?_, ?_,
    fun a ha => (congrFun m8 a).trans (h5.mem a ha), h5.cells.keep m8⟩
  · rw [g8.gpr _ (by decide), g7.gpr _ (by decide), e6]; exact h5.gpr _ (by decide)
  · rw [g8.gpr _ (by decide), e7, g6.gpr _ (by decide)]; exact h5.gpr _ (by decide)

inductive LazyResult (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (base : BitVec 64) (i : Nat)
    (s : ArmState) (S F : Nat) (v : UInt64) (width : Nat) (t : ArmState) : Prop
  | refused (kept : CowKept env s S F v t) (pc : r .PC t = wordAddr base (i - 11))
      (code : env.exitCode t ≠ 0)
      (mapped : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ L'.opened = L.opened ∧
        L'.count = L.count ∧ L'.ext = L.ext ∧ GuestMapped ver env L' m t)
      (tables : ∀ x : BitVec 64, F ≤ x.toNat → x.toNat < F + 160 → t.mem x = s.mem x)
  | served (kept : CowKept env s S F v t) (pc : r .PC t = wordAddr base (i - 77))
      (len : r (.GPR xWin1) t = BitVec.ofNat 64 width)
      (count : r (.GPR 21#5) t = r (.GPR 21#5) s + 1#64)
      (mapped : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver env L' m t ∧
        (ArmLoadHit L' m v width ∨ ∀ c, Candidate L' v c → (L'.ext c).flags &&& 8 = 0))
      (tables : ∃ W : Nat → BitVec 64, (∀ o, o + 8 ≤ 0x118 → env.field64 t o = W o) ∧
        Cells t ((tableItems ver).map (Item.cell W F)).reverse)

theorem lazyBlock {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    (H : HostCallContract ver env sys) (base : BitVec 64) (i : Nat) (hi : 77 ≤ i) (s : ArmState) (g : HostSide)
    (S F : Nat) (v : UInt64) (width : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s (lazyWords ver))
    (hsp : CheckSPAlignment s) (hx : r (.GPR xCtx) s = env.ctx) (hS : (r (.GPR 31#5) s).toNat = S)
    (hF : (r (.GPR 29#5) s).toNat = F) (hlo : env.stack.base.toNat + 112 ≤ S) (hSF : S ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s) (hk : (r (.GPR 21#5) s).toNat < 2)
    (hwd : 1 ≤ width ∧ width < 2 ^ 32)
    (hv : r (.GPR xWin0) s = v.toBitVec) (hn : r (.GPR xWin1) s = BitVec.ofNat 64 width) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ LazyResult ver env L m base i s S F v width t := by
  obtain ⟨w0, hw⟩ := hw.append
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, hw⟩ := hw.append
  obtain ⟨s1, c1, t1⟩ := cowHead base i s hpc herr w0 hx hk htr
  have m1 : s1.mem = s.mem := c1.frame.mem_eq_of_pure
  have f1 : ∀ rn : BitVec 5, ((probeMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) s1 = r (.GPR rn) s :=
    fun rn h => c1.frame.gpr rn h
  have tr1 : env.tramp s1 = env.tramp s := read_congr (by decide) (fun _ _ => congrFun m1 _)
  have hm1 : GuestMapped ver env L m s1 := hm.frame (fun _ _ a _ _ => congrFun m1 a) (fun _ _ => congrFun m1 _)
  obtain ⟨k2, t2, r2, back⟩ := hostLoadFault H base (i + 4) s1 g S v width c1.pc c1.frame.err (w1.keep c1)
    ((w2.keep c1) 0 (by decide)) (CheckSPAlignment_of_r_sp_eq c1.frame.sp hsp) ((f1 _ (by decide)).trans hx)
    (by rw [c1.frame.sp]; exact hS) hlo (by omega) hwf hm1 (htr.congr hwf (fun x _ => congrFun m1 x))
    (by rw [t1, tr1]) hwd ((f1 _ (by decide)).trans hv) ((f1 _ (by decide)).trans hn)
  have hSlt : S < 2 ^ 64 := by rw [← hS]; exact (r (.GPR 31#5) s).isLt
  obtain ⟨k3, u, r3, rs⟩ := restoreLoad back ((f1 _ (by decide)).trans hx) (by omega) hSlt (w3.keep c1)
  have pu : u.program = s.program := rs.prog.trans c1.frame.prog
  have xu : r (.GPR xCtx) u = env.ctx := rs.ctx.trans ((f1 _ (by decide)).trans hx)
  obtain ⟨u1, c4, g4, _⟩ := (Cur.start rs.pc rs.err).step
    (j := if env.exitCode t2 = 0 then i + 4 + 27 + 1 else i - 11)
    (stepSpec_cbnz64 _ (wordAddr base (i + 4 + 27)) xTmp1 _ (by decide))
    ⟨rs.pc, fetch_prog pu (w4 0 (by decide))⟩ (fun x hx => by
      rw [hx, rs.code]
      by_cases h0 : env.exitCode t2 = 0
      · rw [ite_eq_left h0, ite_eq_right (fun h => h (zext32_eq_zero.mpr h0))]
        exact wordAddr_succ _ _
      · rw [ite_eq_right h0, ite_eq_left (fun h => h0 (zext32_eq_zero.mp h))]
        have := back19 base (i + 4 + 27) 42 (by omega) (by decide)
        rwa [show i + 4 + 27 - 42 = i - 11 by omega] at this)
  have mu1 : u1.mem = t2.mem := g4.mem_eq_of_pure.trans rs.mem
  have gu1 : ∀ rn, r (.GPR rn) u1 = r (.GPR rn) u := fun rn => g4.gpr rn (by simp)
  have kept1 : ∀ {x : ArmState}, r .ERR x = .None → x.program = u1.program →
      (∀ rn : BitVec 5, ((backMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) x = r (.GPR rn) u1) →
      r (.GPR 31#5) x = r (.GPR 31#5) u1 → r (.GPR xWin0) x = v.toBitVec →
      (∀ a : BitVec 64, a.toNat < F ∨ F + 160 ≤ a.toNat → x.mem a = u1.mem a) → CowKept env s S F v x := by
    intro x hxe hxp hxg hxs hxw hxm
    have old : ∀ rn : BitVec 5, ((backMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) s1 = r (.GPR rn) s :=
      fun rn h => f1 rn (mask_mono h (by decide))
    have guestMask : ∀ k : Fin 11, ((backMask &&& regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
    have highMask : ∀ y : Fin 32, 22 ≤ y.val → y.val ≤ 29 → ((backMask &&& regBit y.val) == 0) = true := by decide
    refine ⟨hxe, hxp.trans (g4.prog.trans pu), ?_, fun k => ?_, ?_, ?_, ?_, fun rn h1 h2 => ?_, hxw,
      back.ready.congr hwf (fun a ha => (hxm a (by have := hwf.ready_apart ha; omega)).trans (congrFun mu1 a)),
      fun a h1 h2 h3 => ?_,
      fun a h1 h2 => (hxm a (by have := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at this; dsimp only at this; omega)).trans
        ((congrFun mu1 a).trans ((back.held a h1 h2).trans (congrFun m1 a)))⟩
    · rw [hxs, g4.sp, rs.sp, ← hS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact (hxg _ (guestMask k)).trans ((gu1 _).trans ((rs.regs k).trans (old _ (guestMask k))))
    · exact (hxg _ (by decide)).trans ((gu1 _).trans xu)
    · exact (hxg _ (by decide)).trans ((gu1 _).trans (rs.link.trans (old _ (by decide))))
    · exact (hxg _ (by decide)).trans ((gu1 _).trans (rs.cu.trans (old _ (by decide))))
    · have hmk := highMask rn.toFin h1 h2
      exact (hxg rn hmk).trans ((gu1 rn).trans ((rs.high rn (by omega) h2).trans ((back.saved rn h1 h2).trans (old rn hmk))))
    · exact (hxm a h3).trans ((congrFun mu1 a).trans ((back.above a h1 h2).trans (congrFun m1 a)))
  obtain ⟨_, hres⟩ := back.result
  obtain ⟨L', hfp, hmap, hser, hshut⟩ := hres.remap
  have hmu1 : GuestMapped ver env L' m u1 := hmap.frame (fun _ _ a _ _ => congrFun mu1 a) (fun _ _ => congrFun mu1 _)
  have w0u : r (.GPR xWin0) u1 = v.toBitVec := (gu1 _).trans rs.addr
  obtain ⟨n1, rr1⟩ := c1.run
  obtain ⟨n4, rr4⟩ := c4.run
  have runU := (((stepN_oracle H g rr1).trans r2).trans (stepN_oracle H g r3)).trans (stepN_oracle H g rr4)
  by_cases h0 : env.exitCode t2 = 0
  · have pc1 : r .PC u1 = wordAddr base (i + 4 + 27 + 1) := by rw [c4.pc, ite_eq_left h0]
    obtain ⟨hit, _⟩ := hser h0
    have hcc := hwf.ctx_canon
    have hsc := hwf.stack_canon
    have hcs := hwf.ctx_stack
    unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
    unfold HostSpan.canonicalLa48 la48UserLimit at hsc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
    dsimp only at hcc hcs
    have xu1 : r (.GPR xCtx) u1 = env.ctx := (gu1 _).trans xu
    have fu1 : (r (.GPR 29#5) u1).toNat = F := by
      rw [gu1, rs.high _ (by decide) (by decide), back.saved _ (by decide) (by decide), f1 _ (by decide)]; exact hF
    obtain ⟨n8, t8, rr8, pc8, wb⟩ := goBackLoad ver env base (i + 4 + 27 + 1) (by omega) u1 F pc1 g4.err
      (fun k hk => fetch_prog (g4.prog.trans pu) (hw k hk)) xu1 fu1 (by omega) (by omega) (by omega)
    have pc8 : r .PC t8 = wordAddr base (i - 77) := by rw [pc8, show i + 4 + 27 + 1 - 109 = i - 77 by omega]
    have hd : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) u1 = r (.GPR rn) t2 :=
      fun rn h1 h2 => (gu1 rn).trans (rs.high rn h1 h2)
    have v8 : r (.GPR xWin0) t8 = v.toBitVec := by rw [wb.addr, hd _ (by decide) (by decide)]; exact back.addr
    have n8' : r (.GPR xWin1) t8 = BitVec.ofNat 64 width := by rw [wb.len, hd _ (by decide) (by decide)]; exact back.len
    have hm8 : GuestMapped ver env L' m t8 := by
      refine hmu1.frame (fun sp hsp' a h1 h2 => wb.mem a ?_) (fun j hj => wb.mem _ ?_)
      · have hdj := (hmu1.owned_sep sp hsp').2
        unfold HostSpan.disjoint at hdj
        omega
      · rw [hwf.ctx_add (by omega)]; omega
    refine ⟨_, t8, runU.trans (stepN_oracle H g rr8),
      .served (kept1 wb.err wb.prog wb.gpr wb.sp v8 wb.mem) pc8 n8' ?_ ⟨L', hfp, hm8, hit⟩
        ⟨fun o => env.field64 u1 o, fun o ho => ?_, wb.cells⟩⟩
    · rw [wb.gpr _ (by decide), hd _ (by decide) (by decide), back.count, f1 _ (by decide)]
    · refine read_congr (by decide) (fun k hk => wb.mem _ ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]
      omega
  · have pc1 : r .PC u1 = wordAddr base (i - 11) := by rw [c4.pc, ite_eq_right h0]
    obtain ⟨hop, hcnt, hext⟩ := hshut h0
    refine ⟨_, u1, runU, .refused (kept1 g4.err rfl (fun _ _ => rfl) rfl w0u (fun _ _ => rfl)) pc1 ?_
      ⟨L', hfp, hop, hcnt, hext, hmu1⟩ (fun x h1 h2 => ?_)⟩
    · have : env.exitCode u1 = env.exitCode t2 := read_congr (by decide) (fun _ _ => congrFun mu1 _)
      rw [this]; exact h0
    · exact (congrFun mu1 x).trans ((back.above x (by omega) (by omega)).trans (congrFun m1 x))

/-! ## 5. Full `lazyLoadHelper` & `lazyLoadHelperAt` (quiet pure-ISA and oracleMachine) -/

/-- Bytes in the 64 bytes below `sp` (`16` caller push + `48` `storeEnterWords`). -/
def Below64 (sp a : BitVec 64) : Prop := sp.toNat - 64 ≤ a.toNat ∧ a.toNat < sp.toNat

theorem mapped_below64 {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hm : GuestMapped ver env L m s) (hwf : EnvWf env) {sp : BitVec 64}
    (room : env.stack.base.toNat + 64 ≤ sp.toNat ∧ sp.toNat ≤ env.stack.base.toNat + env.stack.len)
    {t : ArmState} (hmem : ∀ a, ¬ Below64 sp a → ¬ Hint env.ctx a → t.mem a = s.mem a) :
    GuestMapped ver env L m t := by
  refine hm.frame (fun sp' hsp' a h1 h2 => hmem a ?_ ?_) (fun j hj => hmem _ ?_ ?_)
  · have hdj := (hm.owned_sep sp' hsp').2
    unfold HostSpan.disjoint at hdj; unfold Below64; omega
  · have hdj := (hm.owned_sep sp' hsp').1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hdj; dsimp only at hdj; unfold Hint; omega
  · have hdj := hwf.ctx_stack
    unfold HostSpan.disjoint HostEnv.ctxSpan at hdj; dsimp only at hdj
    unfold Below64; rw [hwf.ctx_add (by omega)]; omega
  · unfold Hint; rw [hwf.ctx_add (by omega)]; omega

/-- Quiet call return of `lazyLoadHelperWords` (when `¬ ArmLoadNeedsHost`): pure ISA, `x18` preserved,
    memory changed only in `Below48 sp` (`48` B of `storeEnterWords`) or `Hint`. -/
structure QuietLoadReturned (s t : ArmState) : Prop where
  pc      : r .PC t = r (.GPR 30#5) s
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → r (.GPR rn) t = r (.GPR rn) s
  mem     : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → ¬ Hint (r (.GPR xCtx) s) a → t.mem a = s.mem a

/-- What `lazyLoadHelper` returns on `oracleMachine H` for any `1 ≤ width < 2 ^ 32`. -/
structure LazyLoadOut (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (F : Nat)
    (v : UInt64) (width : Nat) (s t : ArmState) : Prop where
  ret    : StoreReturned env F s t
  ready  : HostReady env t
  addr   : r (.GPR xTmp1) t = 0#64 → r (.GPR xTmp3) t = v.toBitVec
  mapped : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver env L' m t ∧
             RegionTables ver L' m F t ∧ ArmLoadOut L' m v width (r (.GPR xTmp1) t)

/-- `storeEnter` together with `x18` preservation. -/
theorem storeEnter_x18 {env : HostEnv} (base : BitVec 64) (j F : Nat) (s : ArmState)
    (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (hw : HasWords base j s storeEnterWords) (room : 48 ≤ (r (.GPR 31#5) s).toNat)
    (off : ∀ x : BitVec 64, env.ctx.toNat ≤ x.toNat → x.toNat < env.ctx.toNat + 0x58 →
      ¬ Below48 (r (.GPR 31#5) s) x) :
    ∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base (j + 4) ∧ InStore env F s t ∧
      r (.GPR 21#5) t = 0#64 ∧ r (.GPR 18#5) t = r (.GPR 18#5) s ∧
      r (.GPR xTmp1) t = r (.GPR xTmp1) s ∧ r (.GPR xTmp2) t = r (.GPR xTmp2) s ∧
      ∀ x : BitVec 64, ¬ Below48 (r (.GPR 31#5) s) x → t.mem x = s.mem x := by
  have hlt := (r (.GPR 31#5) s).isLt
  have n16 := sp_sub (s := s) 16 (by omega)
  have n32 := sp_sub (s := s) 32 (by omega)
  have n48 := sp_sub (s := s) 48 (by omega)
  have down : ∀ x : BitVec 64, x - 16#64 - 16#64 = x - 32#64 ∧ x - 32#64 - 16#64 = x - 48#64 := by
    intro x; constructor <;> rw [BitVec.sub_sub] <;> rfl
  obtain ⟨t1, r1, p1, e1, g1, s1, o1, m1⟩ := push base j xWin0 xWin1 (by decide) (by decide) s hpc herr
    hsp (hw 0 (by decide))
  obtain ⟨t2, r2, p2, e2, g2, s2, o2, m2⟩ := push base (j + 1) xCallDepth xFrameTop (by decide) (by decide)
    t1 p1 e1 (aligned_sub s hsp t1 (-1) (s1.trans (sub_ofInt 1 (by decide)))) (fetch_prog g1 (hw 1 (by decide)))
  rw [s1, (down _).1] at s2 m2
  obtain ⟨t3, r3, p3, e3, g3, s3, o3, m3⟩ := push base (j + 2) 21#5 22#5 (by decide) (by decide)
    t2 p2 e2 (aligned_sub s hsp t2 (-2) (s2.trans (sub_ofInt 2 (by decide))))
    (fetch_prog (g2.trans g1) (hw 2 (by decide)))
  rw [s2, (down _).2] at s3 m3
  have pr3 : t3.program = s.program := g3.trans (g2.trans g1)
  obtain ⟨t4, c4, g4, _, v4⟩ := (Cur.start p3 e3).step (j := j + 4)
    (stepSpec_movz64 _ (wordAddr base (j + 3)) 21#5 0#16 0#2 (by decide))
    ⟨p3, fetch_prog pr3 (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [o1 _ (by decide), o1 _ (by decide)] at m2
  rw [o2 _ (by decide), o2 _ (by decide), o1 _ (by decide), o1 _ (by decide)] at m3
  have m4 : t4.mem = t3.mem := g4.mem_eq_of_pure
  have old : ∀ rn, rn ≠ 31#5 → rn ≠ 21#5 → r (.GPR rn) t4 = r (.GPR rn) s := fun rn h1 h2 =>
    (g4.gpr rn (regBit_disj_of_ne (a := 21#5) (b := rn) (Ne.symm h2))).trans
      ((o3 rn h1).trans ((o2 rn h1).trans (o1 rn h1)))
  have out : ∀ x : BitVec 64, x.toNat < (r (.GPR 31#5) s).toNat - 48 ∨ (r (.GPR 31#5) s).toNat ≤ x.toNat →
      t4.mem x = s.mem x := fun x hx =>
    (congrFun m4 x).trans ((congrFun m3 x).trans ((mem_write16_other _ _ _ _ (by rw [n48]; omega) (by rw [n48]; omega)).trans
      ((congrFun m2 x).trans ((mem_write16_other _ _ _ _ (by rw [n32]; omega) (by rw [n32]; omega)).trans
        ((congrFun m1 x).trans (mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)))))))
  have a16 : ∀ k, k < 16 → (r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 k).toNat = (r (.GPR 31#5) s).toNat - 16 + k :=
    fun k hk => (add_toNat (by rw [n16]; omega)).trans (by rw [n16])
  have a32 : ∀ k, k < 16 → (r (.GPR 31#5) s - 32#64 + BitVec.ofNat 64 k).toNat = (r (.GPR 31#5) s).toNat - 32 + k :=
    fun k hk => (add_toNat (by rw [n32]; omega)).trans (by rw [n32])
  have gm : ∀ k : Fin 11, sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ 21#5 := by decide
  obtain ⟨kc, rc⟩ := c4.run
  refine ⟨_, t4, (StepN.succ r1 (.succ r2 (.succ r3 (.zero _)))).trans rc, c4.pc,
    ⟨c4.frame.err, c4.frame.prog.trans pr3, c4.frame.sp.trans s3, fun k => old _ (gm k).1 (gm k).2,
      old _ (by decide) (by decide), old _ (by decide) (by decide), old _ (by decide) (by decide),
      fun rn h1 h2 => old rn (by rintro rfl; revert h2; decide) (by rintro rfl; revert h1; decide), ?_, ?_, ?_,
      fun x h1 _ _ => out x (.inr h1), fun _ x h1 h2 => out x (by have := off x h1 h2; unfold Below48 at this; omega)⟩,
    v4.trans (by decide), old _ (by decide) (by decide), old _ (by decide) (by decide), old _ (by decide) (by decide),
    fun x hx => out x (by unfold Below48 at hx; omega)⟩
  · rw [read_congr (by decide) (fun k _ => (congrFun m4 _).trans (congrFun m3 _))]
    exact read16_write16_same _ _ _ (by rw [n48]; omega)
  · rw [read_congr (s := t2) (by decide) (fun k hk => (congrFun m4 _).trans ((congrFun m3 _).trans
        (mem_write16_other _ _ _ _ (by rw [n48]; omega) (by rw [n48, a32 k hk]; omega)))),
      read_congr (by decide) (fun k _ => congrFun m2 _)]
    exact read16_write16_same _ _ _ (by rw [n32]; omega)
  · rw [read_congr (s := t2) (by decide) (fun k hk => (congrFun m4 _).trans ((congrFun m3 _).trans
        (mem_write16_other _ _ _ _ (by rw [n48]; omega) (by rw [n48, a16 k hk]; omega)))),
      read_congr (s := t1) (by decide) (fun k hk => (congrFun m2 _).trans
        (mem_write16_other _ _ _ _ (by rw [n32]; omega) (by rw [n32, a16 k hk]; omega))),
      read_congr (by decide) (fun k _ => congrFun m1 _)]
    exact read16_write16_same _ _ _ (by rw [n16]; omega)

theorem storeLeave_quiet {env : HostEnv} (base : BitVec 64) (i F : Nat) {s u : ArmState}
    (h : InStore env F s u) (hpc : r .PC u = wordAddr base i) (hsp : CheckSPAlignment s)
    (hw : HasWords base i s storeLeaveWords) (hx18 : r (.GPR 18#5) u = r (.GPR 18#5) s)
    (hmem : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → u.mem a = s.mem a) :
    ∃ k t, StepN arm64HostMachine k u t ∧ QuietLoadReturned s t ∧
      r (.GPR xTmp1) t = r (.GPR xTmp1) u ∧ r (.GPR xTmp3) t = r (.GPR xTmp3) u := by
  have up : ∀ x : BitVec 64, x - 48#64 + 16#64 = x - 32#64 ∧ x - 32#64 + 16#64 = x - 16#64 ∧ x - 16#64 + 16#64 = x := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
  obtain ⟨t1, r1, p1, e1, g1, s1, a1, b1, o1, m1⟩ := pop base i 21#5 22#5 (by decide) (by decide) (by decide) u hpc
    h.err (aligned_sub s hsp u (-3) (h.sp.trans (sub_ofInt 3 (by decide)))) (fetch_prog h.program (hw 0 (by decide)))
    (by rw [h.sp]; exact h.low)
  rw [h.sp, (up _).1] at s1
  obtain ⟨t2, r2, p2, e2, g2, s2, a2, b2, o2, m2⟩ := pop base (i + 1) xCallDepth xFrameTop (by decide) (by decide)
    (by decide) t1 p1 e1 (aligned_sub s hsp t1 (-2) (s1.trans (sub_ofInt 2 (by decide))))
    (fetch_prog (g1.trans h.program) (hw 1 (by decide)))
    (by rw [s1, read_congr (by decide) (fun k _ => congrFun m1 _)]; exact h.mid)
  rw [s1, (up _).2.1] at s2
  obtain ⟨t3, r3, p3, e3, g3, s3, a3, b3, o3, m3⟩ := pop base (i + 2) xWin0 xWin1 (by decide) (by decide)
    (by decide) t2 p2 e2 (aligned_sub s hsp t2 (-1) (s2.trans (sub_ofInt 1 (by decide))))
    (fetch_prog (g2.trans (g1.trans h.program)) (hw 2 (by decide)))
    (by rw [s2, read_congr (by decide) (fun k _ => (congrFun m2 _).trans (congrFun m1 _))]; exact h.top)
  rw [s2, (up _).2.2] at s3
  have pr3 : t3.program = s.program := g3.trans (g2.trans (g1.trans h.program))
  obtain ⟨hf, pc⟩ := (stepSpec_ret defaultZoneMap _ 30#5).sound t3 e3 ⟨p3, fetch_prog pr3 (hw 3 (by decide))⟩
  have all : ∀ rn, r (.GPR rn) (runSteps stepi_arm64_ext 1 t3) = r (.GPR rn) t3 := fun rn => hf.gpr rn (by simp)
  have keep : ∀ rn, rn ∉ ([31#5, 21#5, 22#5, xCallDepth, xFrameTop, xWin0, xWin1] : List (BitVec 5)) →
      r (.GPR rn) t3 = r (.GPR rn) u := by
    intro rn hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
    obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := hn
    exact (o3 rn n0 n5 n6).trans ((o2 rn n0 n3 n4).trans (o1 rn n0 n1 n2))
  have hm_eq : (runSteps stepi_arm64_ext 1 t3).mem = u.mem := hf.mem_eq_of_pure.trans (m3.trans (m2.trans m1))
  refine ⟨4, runSteps stepi_arm64_ext 1 t3, .succ r1 (.succ r2 (.succ r3 (.succ rfl (.zero _)))),
    ⟨by rw [pc, keep _ (by decide)]; exact h.link, hf.err, hf.prog.trans pr3, fun rn n1 n2 n3 => ?_,
      fun a ha _ => (congrFun hm_eq a).trans (hmem a ha)⟩,
    (all _).trans (keep _ (by decide)), (all _).trans (keep _ (by decide))⟩
  by_cases n4 : rn = 18#5
  · subst n4; rw [all, keep _ (by decide), hx18]
  · rw [all]
    have key : ∀ f : Fin 32, BitVec.ofFin f ∈ ([xTmp1, xTmp2, xTmp3, 18#5] : List (BitVec 5)) ∨
        BitVec.ofFin f ∈ ([31#5, 21#5, 22#5, xCallDepth, xFrameTop, xWin0, xWin1] : List (BitVec 5)) ∨
        BitVec.ofFin f ∈ ([xCtx, xCu, 30#5] : List (BitVec 5)) ∨ (∃ k : Fin 11, BitVec.ofFin f = sbpfGpr k.val) ∨
        (22 ≤ f.val ∧ f.val ≤ 29) := by decide
    by_cases hin : rn ∈ ([31#5, 21#5, 22#5, xCallDepth, xFrameTop, xWin0, xWin1] : List (BitVec 5))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact s3
      · exact (o3 _ (by decide) (by decide) (by decide)).trans ((o2 _ (by decide) (by decide) (by decide)).trans a1)
      · exact (o3 _ (by decide) (by decide) (by decide)).trans ((o2 _ (by decide) (by decide) (by decide)).trans b1)
      · exact (o3 _ (by decide) (by decide) (by decide)).trans a2
      · exact (o3 _ (by decide) (by decide) (by decide)).trans b2
      · exact a3
      · exact b3
    · rw [keep rn hin]
      rcases key rn.toFin with hc | hc | hc | ⟨k, hc⟩ | hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc | hc
        · exact absurd hc n1
        · exact absurd hc n2
        · exact absurd hc n3
        · exact absurd hc n4
      · exact absurd hc hin
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc | hc
        · have hc : rn = xCtx := hc; rw [hc]; exact h.ctx
        · have hc : rn = xCu := hc; rw [hc]; exact h.cu
        · have hc : rn = 30#5 := hc; rw [hc]; exact h.link
      · have hc : rn = sbpfGpr k.val := hc; rw [hc]; exact h.regs k
      · exact h.high rn hc.1 hc.2

/-- **Quiet pure-ISA `lazyLoadHelper` (when `¬ ArmLoadNeedsHost`).** Needs only `48` B of stack room! -/
theorem lazyLoadHelper_quiet {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    (base : BitVec 64) (j : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base j)
    (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (hw : HasWords base j s (lazyLoadHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 48 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32)
    (hv : r (.GPR xTmp1) s = v.toBitVec) (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 width)
    (hquiet : ¬ ArmLoadNeedsHost L m v width) :
    ∃ k t, StepN arm64HostMachine k s t ∧ QuietLoadReturned s t ∧
      (r (.GPR xTmp1) t = 0#64 → r (.GPR xTmp3) t = v.toBitVec) ∧
      ArmLoadOut L m v width (r (.GPR xTmp1) t) := by
  have hw' : HasWords base j s (storeEnterWords ++ (guardWords 67 ++ (loadLookupWords ver ++
      ((missWords ++ storeLeaveWords) ++ (storeLeaveWords ++ lazyWords ver))))) := by
    simpa only [lazyLoadHelperWords, List.append_assoc] using hw
  obtain ⟨we, hw'⟩ := hw'.append
  obtain ⟨wg, hw'⟩ := hw'.append
  obtain ⟨wl, hw'⟩ := hw'.append
  obtain ⟨wmiss, hw'⟩ := hw'.append
  obtain ⟨whit, _⟩ := hw'.append
  have wl : HasWords base (j + 9) s (loadLookupWords ver) := wl
  have wmiss : HasWords base (j + 75) s (missWords ++ storeLeaveWords) := wmiss
  have whit : HasWords base (j + 82) s storeLeaveWords := whit
  obtain ⟨k0, t0, r0, p0, in0, _, x18_0, a0, b0, mem0⟩ := storeEnter_x18 (env := env) base j 0 s hpc herr hsp we
    (by omega) (fun x h1 h2 => by
      have := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at this; dsimp only at this
      unfold Below48; omega)
  have hm0 : GuestMapped ver env L m t0 := mapped_below48 hm hwf room (fun a h _ => mem0 a h)
  obtain ⟨t1, c1, v1, n1⟩ := guard base (j + 4) 67 (by decide) t0 p0 in0.err
    (fun k hk => fetch_prog in0.program (wg k hk))
  rw [a0, hv] at v1
  rw [b0, hn] at n1
  have hwSub : (BitVec.ofNat 64 width - 1#64).toNat = width - 1 := by
    have hmod : (BitVec.ofNat 64 width).toNat = width := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ _; rw [hmod]; exact hw1), hmod]
    rfl
  rw [a0, b0, hv, hn, hwSub] at c1
  have m1 : t1.mem = t0.mem := c1.frame.mem_eq_of_pure
  have x18_1 : r (.GPR 18#5) t1 = r (.GPR 18#5) s :=
    ((c1.widen (m' := allMask) (by decide)).frame.gpr 18#5 (by decide)).trans x18_0
  have mem1 : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → t1.mem a = s.mem a :=
    fun a ha => (congrFun m1 a).trans (mem0 a ha)
  have in1 := in0.run c1 (by decide)
  obtain ⟨kg, rg⟩ := c1.run
  have finishMiss : ∀ {u : ArmState}, InStore env 0 s u → r .PC u = wordAddr base (j + 75) →
      r (.GPR xWin0) u = v.toBitVec → r (.GPR 18#5) u = r (.GPR 18#5) s →
      (∀ a, ¬ Below48 (r (.GPR 31#5) s) a → u.mem a = s.mem a) →
      ArmLoadOut L m v width 0#64 →
      ∃ k t, StepN arm64HostMachine k u t ∧ QuietLoadReturned s t ∧
        (r (.GPR xTmp1) t = 0#64 → r (.GPR xTmp3) t = v.toBitVec) ∧
        ArmLoadOut L m v width (r (.GPR xTmp1) t) := by
    intro u inu hpcu hvu hx18u hmemu hout
    obtain ⟨wm, wlv⟩ := wmiss.append
    have wm' : HasWords base (j + 75) u missWords := fun k hk => fetch_prog inu.program (wm k hk)
    obtain ⟨u1, d1, _, _, _⟩ := (Cur.start hpcu inu.err).step (j := j + 76)
      (stepSpec_movz64 _ (wordAddr base (j + 75)) xTmp2 _ 0#2 (by decide))
      ⟨hpcu, wm' 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u2, d2, _, _, z2⟩ := d1.step (j := j + 77)
      (stepSpec_movz64 _ (wordAddr base (j + 76)) xTmp1 0#16 0#2 (by decide))
      ⟨d1.pc, d1.fetch (wm' 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u3, d3, g3, _, a3⟩ := d2.step (j := j + 78)
      (stepSpec_movReg64 _ (wordAddr base (j + 77)) xTmp3 xWin0 (by decide) (by decide))
      ⟨d2.pc, d2.fetch (wm' 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have in3 := inu.run d3 (by decide)
    have x18_3 : r (.GPR 18#5) u3 = r (.GPR 18#5) s :=
      ((d3.widen (m' := allMask) (by decide)).frame.gpr 18#5 (by decide)).trans hx18u
    have mem3 : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → u3.mem a = s.mem a :=
      fun a ha => (congrFun (d3.widen (m' := allMask) (by decide)).frame.mem_eq_of_pure a).trans (hmemu a ha)
    obtain ⟨km, hkm⟩ := d3.run
    obtain ⟨kl, t, hkl, ret, ans1, ans3⟩ := storeLeave_quiet base (j + 78) 0 in3 d3.pc hsp wlv x18_3 mem3
    have hz : r (.GPR xTmp1) t = 0#64 := by
      rw [ans1, g3.gpr _ (by decide), z2]
      exact (show BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 by decide)
    have ha3 : r (.GPR xTmp3) t = v.toBitVec := by
      rw [ans3, a3, d2.frame.gpr _ (by decide)]; exact hvu
    exact ⟨_, t, hkm.trans hkl, ret, fun _ => ha3, by rw [hz]; exact hout⟩
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  by_cases hov : 2 ^ 64 ≤ v.toBitVec.toNat + (width - 1)
  · obtain ⟨k, t, hk, ret, ha, hout⟩ := finishMiss in1 (c1.pc.trans (by rw [ite_eq_left hov])) v1 x18_1 mem1
      (load_wrap_none hm hw1 (by rw [← e2]; exact hov))
    exact ⟨_, t, (r0.trans rg).trans hk, ret, ha, hout⟩
  have p1 : r .PC t1 = wordAddr base (j + 9) := c1.pc.trans (by rw [ite_eq_right hov])
  have hm1 : GuestMapped ver env L m t1 :=
    hm0.frame (fun _ _ a _ _ => congrFun m1 a) (fun _ _ => congrFun m1 _)
  have hfound := loadAll_found hm1 v hw1 hw2 (by rw [← e2]; omega)
  have hlk := loadLookup ver base (j + 9) t1 p1 in1.err (fun k hk => fetch_prog in1.program (wl k hk))
    (loadTables_of_mapped hm1 (in1.ctx.trans hx))
  rw [v1, n1] at hlk
  revert hlk hfound
  cases loadAll [loadViewOf L m .stack, loadViewOf L m .input, loadViewOf L m .heap, loadViewOf L m .rodata]
      (rawTable L L.count) v.toBitVec (BitVec.ofNat 64 width) with
  | hit h0 =>
    rintro ⟨hout, hne, _⟩ ⟨u, cu, hu⟩
    have inu := in1.run cu (by decide)
    have x18u : r (.GPR 18#5) u = r (.GPR 18#5) s :=
      ((cu.widen (m' := allMask) (by decide)).frame.gpr 18#5 (by decide)).trans x18_1
    have memu : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → u.mem a = s.mem a :=
      fun a ha => (congrFun cu.frame.mem_eq_of_pure a).trans (mem1 a ha)
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨k, t, hk, ret, ans1, _⟩ := storeLeave_quiet base (j + 82) 0 inu cu.pc hsp whit x18u memu
    have ht1 : r (.GPR xTmp1) t = h0 := ans1.trans hu
    exact ⟨_, t, ((r0.trans rg).trans rl).trans hk, ret, fun hz => absurd (hz.symm.trans ht1) hne.symm,
      by rw [ht1]; exact hout⟩
  | refuse =>
    rintro ⟨hout, _⟩ ⟨u, cu⟩
    have inu := in1.run cu (by decide)
    have x18u : r (.GPR 18#5) u = r (.GPR 18#5) s :=
      ((cu.widen (m' := allMask) (by decide)).frame.gpr 18#5 (by decide)).trans x18_1
    have memu : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → u.mem a = s.mem a :=
      fun a ha => (congrFun cu.frame.mem_eq_of_pure a).trans (mem1 a ha)
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨k, t, hk, ret, ha, hout'⟩ := finishMiss inu cu.pc ((cu.frame.gpr _ (by decide)).trans v1) x18u memu hout
    exact ⟨_, t, ((r0.trans rg).trans rl).trans hk, ret, ha, hout'⟩
  | cow =>
    intro hneed _
    exact absurd hneed hquiet

/-- **Quiet pure-ISA `lazyLoadHelperAt` (including `emitArm64ExtFast false` prefix).** -/
theorem lazyLoadHelperAt_quiet {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    (base : BitVec 64) (j : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base j)
    (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (hw : HelperAt false base j s (lazyLoadHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 48 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32)
    (hv : r (.GPR xTmp1) s = v.toBitVec) (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 width)
    (hquiet : ¬ ArmLoadNeedsHost L m v width) :
    ∃ k t, StepN arm64HostMachine k s t ∧ QuietLoadReturned s t ∧
      (r (.GPR xTmp1) t = 0#64 → r (.GPR xTmp3) t = v.toBitVec) ∧
      ArmLoadOut L m v width (r (.GPR xTmp1) t) := by
  have room32 : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len := ⟨by omega, room.2⟩
  rcases hw.enter hpc herr hsp hm hwf hx room32 with ⟨k0, u, J, r0, p, wu, h⟩ | ⟨k, t, i, hk, p, hi, hin, _, h⟩
  · have sp : r (.GPR 31#5) u = r (.GPR 31#5) s := h.gpr _ (by decide) (by decide)
    have x0u : r (.GPR xCtx) u = r (.GPR xCtx) s := h.gpr _ (by decide) (by decide)
    obtain ⟨k1, t, r1, ret, ha, hout⟩ := lazyLoadHelper_quiet base J u p h.err
      (CheckSPAlignment_of_r_sp_eq sp hsp) wu hwf (mapped_quieted hm hwf room32 (hx ▸ h.mem))
      (x0u.trans hx) (by rw [sp]; exact room) v hw1 hw2 (h.addr.trans hv)
      ((h.gpr _ (by decide) (by decide)).trans hn) hquiet
    refine ⟨_, t, r0.trans r1, ⟨ret.pc.trans (h.gpr _ (by decide) (by decide)), ret.err,
      ret.program.trans h.program, fun rn n1 n2 n3 => (ret.gpr rn n1 n2 n3).trans (h.gpr rn n1 n3),
      fun a ha48 hh => ?_⟩, ha, hout⟩
    have ha32 : ¬ Below (r (.GPR 31#5) s) a := by unfold Below Below48 at *; omega
    exact (ret.mem a (by rw [sp]; exact ha48) (by rw [x0u]; exact hh)).trans (h.mem a ha32 hh)
  · rw [hv, hn] at hin
    rw [hv] at h
    obtain ⟨hle, hb⟩ := inRegion_nat.mp hin
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    have hout : ArmLoadOut L m v width ((L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr)) :=
      .inr (.inl ⟨i, hi, hle, hb, rfl⟩)
    have hne : (L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr) ≠ 0#64 :=
      armLoadOut_ne_zero hm hw1 (.inr ⟨i, hi, hle, hb, rfl⟩)
    refine ⟨k, t, hk, ⟨p, h.err, h.program, fun rn n1 _ n3 => h.gpr rn n1 n3, fun a ha48 hh => ?_⟩,
      fun hz => absurd (hz.symm.trans h.addr) hne.symm, by rw [h.addr]; exact hout⟩
    have ha32 : ¬ Below (r (.GPR 31#5) s) a := by unfold Below Below48 at *; omega
    exact h.mem a ha32 hh

/-- **Full `lazyLoadHelper` on `oracleMachine H` for any `1 ≤ width < 2 ^ 32`.** -/
theorem lazyLoadHelper {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    (H : HostCallContract ver env sys) (base : BitVec 64) (j F : Nat)
    (s : ArmState) (g : HostSide) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hw : HasWords base j s (lazyLoadHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s)
    (htab : RegionTables ver L m F s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 160 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32)
    (hv : r (.GPR xTmp1) s = v.toBitVec) (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 width) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ LazyLoadOut ver env L m F v width s t := by
  have hw' : HasWords base j s (storeEnterWords ++ (guardWords 67 ++ (loadLookupWords ver ++
      ((missWords ++ storeLeaveWords) ++ (storeLeaveWords ++ lazyWords ver))))) := by
    simpa only [lazyLoadHelperWords, List.append_assoc] using hw
  obtain ⟨we, hw'⟩ := hw'.append
  obtain ⟨wg, hw'⟩ := hw'.append
  obtain ⟨wl, hw'⟩ := hw'.append
  obtain ⟨wmiss, hw'⟩ := hw'.append
  obtain ⟨whit, wlazy⟩ := hw'.append
  have wl : HasWords base (j + 9) s (loadLookupWords ver) := wl
  have wmiss : HasWords base (j + 75) s (missWords ++ storeLeaveWords) := wmiss
  have whit : HasWords base (j + 82) s storeLeaveWords := whit
  have wlazy : HasWords base (j + 86) s (lazyWords ver) := wlazy
  have hlt := (r (.GPR 31#5) s).isLt
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have exitLoadHit : ∀ {L' : HostLayout} {u : ArmState}, Live ver env L L' m F v s u →
      r .PC u = wordAddr base (j + 82) → ArmLoadOut L' m v width (r (.GPR xTmp1) u) →
      r (.GPR xTmp1) u ≠ 0#64 →
      ∃ k t, StepN arm64HostMachine k u t ∧ LazyLoadOut ver env L m F v width s t := by
    intro L' u h hpcu hout hne
    obtain ⟨k, t, hk, ret, hmem, a1, _⟩ := storeLeave base (j + 82) F h.inside hpcu hsp whit
    refine ⟨k, t, hk, ret, h.ready.congr hwf (fun x _ => congrFun hmem x),
      fun hz => absurd (hz.symm.trans a1) hne.symm, L', h.flat,
      h.mapped.frame (fun _ _ a _ _ => congrFun hmem a) (fun _ _ => congrFun hmem _),
      h.tables.congr (fun x _ _ => congrFun hmem x), by rw [a1]; exact hout⟩
  have exitLoadMiss : ∀ {L' : HostLayout} {u : ArmState}, Live ver env L L' m F v s u →
      r .PC u = wordAddr base (j + 75) → ArmLoadOut L' m v width 0#64 →
      ∃ k t, StepN arm64HostMachine k u t ∧ LazyLoadOut ver env L m F v width s t := by
    intro L' u h hpcu hout
    obtain ⟨wm, wlv⟩ := wmiss.append
    have wm' : HasWords base (j + 75) u missWords := fun k hk => fetch_prog h.inside.program (wm k hk)
    obtain ⟨u1, d1, _, _, _⟩ := (Cur.start hpcu h.inside.err).step (j := j + 76)
      (stepSpec_movz64 _ (wordAddr base (j + 75)) xTmp2 _ 0#2 (by decide))
      ⟨hpcu, wm' 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u2, d2, _, _, z2⟩ := d1.step (j := j + 77)
      (stepSpec_movz64 _ (wordAddr base (j + 76)) xTmp1 0#16 0#2 (by decide))
      ⟨d1.pc, d1.fetch (wm' 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨u3, d3, g3, _, a3⟩ := d2.step (j := j + 78)
      (stepSpec_movReg64 _ (wordAddr base (j + 77)) xTmp3 xWin0 (by decide) (by decide))
      ⟨d2.pc, d2.fetch (wm' 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have h3 := h.run hwf d3 (by decide)
    obtain ⟨k, t, hk, ret, hmem, a1, a5⟩ := storeLeave base (j + 78) F h3.inside d3.pc hsp wlv
    obtain ⟨km, hkm⟩ := d3.run
    have hz : r (.GPR xTmp1) t = 0#64 := by
      rw [a1, g3.gpr _ (by decide), z2]
      exact (show BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 0#16 0#64 = 0#64 by decide)
    have ha3 : r (.GPR xTmp3) t = v.toBitVec := by
      rw [a5, a3, d2.frame.gpr _ (by decide)]; exact h.addr
    exact ⟨_, t, hkm.trans hk, ret, h3.ready.congr hwf (fun x _ => congrFun hmem x), fun _ => ha3,
      L', h.flat, h3.mapped.frame (fun _ _ a _ _ => congrFun hmem a) (fun _ _ => congrFun hmem _),
      h3.tables.congr (fun x _ _ => congrFun hmem x), by rw [hz]; exact hout⟩
  obtain ⟨k0, t0, r0, p0, in0, z0, a0, b0, mem0⟩ := storeEnter (env := env) base j F s hpc herr hsp we (by omega)
    (fun x h1 h2 => by
      have := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at this; dsimp only at this
      unfold Below48; omega)
  have hm0 : GuestMapped ver env L m t0 := mapped_below48 hm hwf ⟨by omega, by omega⟩ (fun a h _ => mem0 a h)
  have off0 : ∀ x : BitVec 64, x.toNat < env.stack.base.toNat ∨ (r (.GPR 31#5) s).toNat ≤ x.toNat →
      t0.mem x = s.mem x := fun x hx => mem0 x (by unfold Below48; omega)
  obtain ⟨t1, c1, v1, n1⟩ := guard base (j + 4) 67 (by decide) t0 p0 in0.err
    (fun k hk => fetch_prog in0.program (wg k hk))
  rw [a0, hv] at v1
  rw [b0, hn] at n1
  have hwSub : (BitVec.ofNat 64 width - 1#64).toNat = width - 1 := by
    have hmod : (BitVec.ofNat 64 width).toNat = width := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ _; rw [hmod]; exact hw1), hmod]
    rfl
  rw [a0, b0, hv, hn, hwSub] at c1
  have m1 : t1.mem = t0.mem := c1.frame.mem_eq_of_pure
  have live1 : Live ver env L L m F v s t1 :=
    ⟨in0.run c1 (by decide), rfl, hm0.frame (fun _ _ a _ _ => congrFun m1 a) (fun _ _ => congrFun m1 _),
      (htab.congr (fun x h1 _ => off0 x (.inr (by omega)))).congr (fun x _ _ => congrFun m1 x),
      htr.congr hwf (fun x hx => (congrFun m1 x).trans (mem0 x (by have := hwf.ready_apart hx; unfold Below48; omega))), v1⟩
  obtain ⟨kg, rg⟩ := c1.run
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  by_cases hov : 2 ^ 64 ≤ v.toBitVec.toNat + (width - 1)
  · obtain ⟨k, t, hk, out⟩ := exitLoadMiss live1 (c1.pc.trans (by rw [ite_eq_left hov]))
      (load_wrap_none hm hw1 (by rw [← e2]; exact hov))
    exact ⟨_, t, stepN_oracle H g ((r0.trans rg).trans hk), out⟩
  have p1 : r .PC t1 = wordAddr base (j + 9) := c1.pc.trans (by rw [ite_eq_right hov])
  have hnow : v.toNat + (width - 1) < 2 ^ 64 := by rw [← e2]; omega
  have search : ∀ {L' : HostLayout} {u : ArmState}, Live ver env L L' m F v s u → r .PC u = wordAddr base (j + 9) →
      r (.GPR xWin1) u = BitVec.ofNat 64 width →
      LoadEnded base (j + 9) u (loadAll [loadViewOf L' m .stack, loadViewOf L' m .input,
        loadViewOf L' m .heap, loadViewOf L' m .rodata] (rawTable L' L'.count) v.toBitVec (BitVec.ofNat 64 width)) := by
    intro L' u h hp hnu
    have h1 := loadLookup ver base (j + 9) u hp h.inside.err (fun k hk => fetch_prog h.inside.program (wl k hk))
      (loadTables_of_mapped h.mapped (h.inside.ctx.trans hx))
    rwa [h.addr, hnu] at h1
  have found1 := loadAll_found live1.mapped v hw1 hw2 hnow
  have h1 := search live1 p1 n1
  have run1 := r0.trans rg
  revert h1 found1
  cases loadAll [loadViewOf L m .stack, loadViewOf L m .input, loadViewOf L m .heap, loadViewOf L m .rodata]
      (rawTable L L.count) v.toBitVec (BitVec.ofNat 64 width) with
  | hit h0 =>
    rintro ⟨hout, hne, _⟩ ⟨u, cu, hu⟩
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨k, t, hk, out⟩ := exitLoadHit (live1.run hwf cu (by decide)) cu.pc (by rw [hu]; exact hout)
      (by rw [hu]; exact hne)
    exact ⟨_, t, stepN_oracle H g ((run1.trans rl).trans hk), out⟩
  | refuse =>
    rintro ⟨hout, _⟩ ⟨u, cu⟩
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨k, t, hk, out⟩ := exitLoadMiss (live1.run hwf cu (by decide)) cu.pc hout
    exact ⟨_, t, stepN_oracle H g ((run1.trans rl).trans hk), out⟩
  | cow =>
    rintro hneed ⟨u, cu⟩
    have lu := live1.run hwf cu (by decide)
    have spu : (r (.GPR 31#5) u).toNat = (r (.GPR 31#5) s).toNat - 48 := by
      rw [lu.inside.sp]; exact sp_sub 48 (by omega)
    have cnt : r (.GPR 21#5) u = 0#64 :=
      (cu.frame.gpr _ (by decide)).trans ((c1.frame.gpr _ (by decide)).trans z0)
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨kc, t, rc, res⟩ := lazyBlock H base (j + 86) (by omega) u g ((r (.GPR 31#5) s).toNat - 48) F v width
      cu.pc lu.inside.err (fun k hk => fetch_prog lu.inside.program (wlazy k hk))
      (aligned_sub s hsp u (-3) (lu.inside.sp.trans (sub_ofInt 3 (by decide)))) (lu.inside.ctx.trans hx) spu
      ((congrArg BitVec.toNat (lu.inside.high _ (by decide) (by decide))).trans hF) (by omega) (by omega) hhi hwf
      lu.mapped lu.ready (by rw [cnt]; decide) ⟨hw1, hw2⟩ lu.addr ((cu.frame.gpr _ (by decide)).trans n1)
    have run2 := (stepN_oracle H g (run1.trans rl)).trans rc
    have flatEq : ∀ rid, (getRegion m rid).vaddr = (getRegion m rid).vaddr ∧
        (getRegion m rid).data.size = (getRegion m rid).data.size ∧
        (getRegion m rid).writable = (getRegion m rid).writable := fun _ => ⟨rfl, rfl, rfl⟩
    cases res with
    | refused kept pc code mapped tables =>
      obtain ⟨L2, hp2, ho2, hcnt2, hext2, hm2⟩ := mapped
      rw [show j + 86 - 11 = j + 75 by omega] at pc
      have l2 : Live ver env L L2 m F v s t :=
        ⟨lu.inside.cow rfl (by omega) hSF hhi hx kept, hp2, hm2,
          (lu.tables.congr tables).relayout hp2 ho2 flatEq, kept.ready, kept.addr⟩
      obtain ⟨_, noFlat, c, hc, hnotb, _⟩ := hneed
      have hout2 : ArmLoadOut L2 m v width 0#64 := by
        refine .inr (.inr ⟨rfl, noFlat, fun i hi => ?_⟩)
        have hiL : Candidate L v i :=
          ⟨by rw [← hcnt2]; exact hi.lt, by rw [← hext2]; exact hi.le,
           fun q hq hqn => by rw [← hext2]; exact hi.last q hq (by rw [hcnt2]; exact hqn)⟩
        rw [hiL.unique hc, hext2]
        exact hnotb
      obtain ⟨k, t', hk, out⟩ := exitLoadMiss l2 pc hout2
      exact ⟨_, t', run2.trans (stepN_oracle H g hk), out⟩
    | served kept pc len count mapped tables =>
      obtain ⟨L2, hp2, hm2, hpost⟩ := mapped
      obtain ⟨W, hW, cells⟩ := tables
      rw [show j + 86 - 77 = j + 9 by omega] at pc
      have l2 : Live ver env L L2 m F v s t :=
        ⟨lu.inside.cow rfl (by omega) hSF hhi hx kept, hp2, hm2,
          regionTables_of_fields hm2 hW cells, kept.ready, kept.addr⟩
      have hquiet2 : ¬ ArmLoadNeedsHost L2 m v width :=
        hpost.elim not_armLoadNeedsHost_of_loadHit not_armLoadNeedsHost_of_cleared
      have found2 := loadAll_found l2.mapped v hw1 hw2 hnow
      have h2 := search l2 pc len
      revert h2 found2
      cases loadAll [loadViewOf L2 m .stack, loadViewOf L2 m .input, loadViewOf L2 m .heap, loadViewOf L2 m .rodata]
          (rawTable L2 L2.count) v.toBitVec (BitVec.ofNat 64 width) with
      | hit h0 =>
        rintro ⟨hout, hne, _⟩ ⟨u3, c3, hu3⟩
        obtain ⟨kl3, rl3⟩ := c3.run
        obtain ⟨k, t', hk, out⟩ := exitLoadHit (l2.run hwf c3 (by decide)) c3.pc (by rw [hu3]; exact hout)
          (by rw [hu3]; exact hne)
        exact ⟨_, t', run2.trans (stepN_oracle H g (rl3.trans hk)), out⟩
      | refuse =>
        rintro ⟨hout, _⟩ ⟨u3, c3⟩
        obtain ⟨kl3, rl3⟩ := c3.run
        obtain ⟨k, t', hk, out⟩ := exitLoadMiss (l2.run hwf c3 (by decide)) c3.pc hout
        exact ⟨_, t', run2.trans (stepN_oracle H g (rl3.trans hk)), out⟩
      | cow =>
        intro hneed2 _
        exact absurd hneed2 hquiet2

/-- **Full `lazyLoadHelperAt` (including `emitArm64ExtFast false` prefix) on `oracleMachine H`.** -/
theorem lazyLoadHelperAt {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    (H : HostCallContract ver env sys) (base : BitVec 64) (j F : Nat)
    (s : ArmState) (g : HostSide) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hw : HelperAt false base j s (lazyLoadHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s)
    (htab : RegionTables ver L m F s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 160 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32)
    (hv : r (.GPR xTmp1) s = v.toBitVec) (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 width) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ LazyLoadOut ver env L m F v width s t := by
  have hlt := (r (.GPR 31#5) s).isLt
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  have hcs := hwf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hsc hcs
  have room : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len := ⟨by omega, by omega⟩
  have ready' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → HostReady env t := fun h =>
    htr.congr hwf (fun x hb => by
      have := hwf.ready_apart hb
      exact h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega))
  have tables' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → RegionTables ver L m F t := fun h =>
    htab.congr (fun x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega))
  have above' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → ∀ x : BitVec 64,
      (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x :=
    fun h x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega)
  have held' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → RegsHeld env s t :=
    fun h x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega)
  rcases hw.enter hpc herr hsp hm hwf hx room with ⟨k0, u, J, r0, p, wu, h⟩ | ⟨k, t, i, hk, p, hi, hin, _, h⟩
  · have sp : r (.GPR 31#5) u = r (.GPR 31#5) s := h.gpr _ (by decide) (by decide)
    obtain ⟨k, t, hk, out⟩ := lazyLoadHelper H base J F u g p h.err (CheckSPAlignment_of_r_sp_eq sp hsp) wu hwf
      (mapped_quieted hm hwf room (hx ▸ h.mem)) (ready' h.mem) (tables' h.mem)
      ((h.gpr _ (by decide) (by decide)).trans hx) ((congrArg BitVec.toNat (h.gpr 29#5 (by decide) (by decide))).trans hF)
      (by rw [sp]; exact hlo) (by rw [sp]; exact hSF) hhi v hw1 hw2 (h.addr.trans hv)
      ((h.gpr _ (by decide) (by decide)).trans hn)
    exact ⟨_, t, (stepN_oracle H g r0).trans hk, ⟨⟨out.ret.pc.trans (h.gpr _ (by decide) (by decide)), out.ret.err,
      out.ret.program.trans h.program, fun rn h1 h2 h3 h4 => (out.ret.gpr rn h1 h2 h3 h4).trans (h.gpr rn h1 h3),
      fun x h1 h2 h3 => (out.ret.above x (by rw [sp]; exact h1) h2 h3).trans (above' h.mem x h1 h2),
      fun _ x h1 h2 => (out.ret.held ((h.gpr _ (by decide) (by decide)).trans hx) x h1 h2).trans (held' h.mem x h1 h2)⟩,
      out.ready, out.addr, out.mapped⟩⟩
  · rw [hv, hn] at hin
    rw [hv] at h
    have hm' := mapped_quieted hm hwf room (hx ▸ h.mem)
    obtain ⟨hle, hb⟩ := inRegion_nat.mp hin
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    have hout : ArmLoadOut L m v width ((L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr)) :=
      .inr (.inl ⟨i, hi, hle, hb, rfl⟩)
    have hne : (L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr) ≠ 0#64 :=
      armLoadOut_ne_zero hm hw1 (.inr ⟨i, hi, hle, hb, rfl⟩)
    exact ⟨k, t, stepN_oracle H g hk,
      ⟨p, h.err, h.program, fun rn h1 _ h3 _ => h.gpr rn h1 h3,
       fun x h1 h2 _ => above' h.mem x h1 h2, fun _ x h1 h2 => held' h.mem x h1 h2⟩,
      ready' h.mem, fun hz => absurd (hz.symm.trans h.addr) hne.symm,
      L, rfl, hm', tables' h.mem, by rw [h.addr]; exact hout⟩

/-! ## 6. Slow-load call sites (`slowLoadLazy_hit` & `slowLoadLazy_miss`) -/

/-- State after a pure-ISA slow load hit: only scratch registers, `dst`, 64 bytes below `sp`, and
    the guess table changed (`x18` preserved). -/
structure Kept64 (s t : ArmState) (dst : Option (BitVec 5)) : Prop where
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → some rn ≠ dst → r (.GPR rn) t = r (.GPR rn) s
  mem     : ∀ a, ¬ Below64 (r (.GPR 31#5) s) a → ¬ Hint (r (.GPR xCtx) s) a → t.mem a = s.mem a

/-- **Pure-ISA slow load on guest hit (`m.load w v = some x`).** Needs only `64` B stack room! -/
theorem slowLoadLazy_hit {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (base : BitVec 64) (i J F : Nat) (w : MemWidth) (dst : BitVec 5) (hd : dst ≠ 31#5)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (w0 : fetch_inst (wordAddr base i) s =
      some (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2))
    (w1 : fetch_inst (wordAddr base (i + 1)) s =
      some (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))))
    (w2 : fetch_inst (wordAddr base (i + 2)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeBl 0#26)) fixupBl26 (4 * (i + 2)) (4 * J)).toBitVec)
    (w3 : fetch_inst (wordAddr base (i + 3)) s = some (encodeLdp64Post 30#5 xTmp3 31#5 2#7))
    (w4 : fetch_inst (wordAddr base (i + 4)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeCbz64 xTmp1 0#19)) fixupCbz64 (4 * (i + 4)) (4 * F)).toBitVec)
    (w5 : fetch_inst (wordAddr base (i + 5)) s = some (encodeLoadWidth w dst xTmp1 0#12))
    (hJ : -(2 ^ 25 : Int) ≤ (J : Int) - (i + 2 : Nat) ∧ (J : Int) - (i + 2 : Nat) < 2 ^ 25)
    (hF : -(2 ^ 18 : Int) ≤ (F : Int) - (i + 4 : Nat) ∧ (F : Int) - (i + 4 : Nat) < 2 ^ 18)
    (hw : HelperAt false base J s (lazyLoadHelperWords ver))
    (hm : GuestMapped ver env L m s) (hwf : EnvWf env) (hx : r (.GPR xCtx) s = env.ctx)
    (room : env.stack.base.toNat + 64 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len)
    (v x : UInt64) (hv : r (.GPR xTmp1) s = v.toBitVec) (hl : m.load w v = some x) :
    ∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base (i + 6) ∧
      Kept64 s t (some dst) ∧ r (.GPR dst) t = x.toBitVec := by
  have fetch_of : ∀ {t : ArmState}, t.program = s.program → ∀ {q : Nat} {op : BitVec 32},
      fetch_inst (wordAddr base q) s = some op → fetch_inst (wordAddr base q) t = some op :=
    fun {_} hp {_} {_} hf => fetch_prog hp hf
  have hlt := (r (.GPR 31#5) s).isLt
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_movz64 _ (wordAddr base i) xTmp2 _ 0#2 (by decide)) ⟨hpc, w0⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have n1 : r (.GPR xTmp2) t1 = BitVec.ofNat 64 w.bytes.toNat := e1.trans (by cases w <;> decide)
  have sp1 : r (.GPR 31#5) t1 = r (.GPR 31#5) s := g1.sp
  obtain ⟨t2, r2, p2, er2, g2, sp2, o2, m2⟩ := push base (i + 1) 30#5 xTmp1 (by decide) (by decide) t1
    c1.pc c1.frame.err (CheckSPAlignment_of_r_sp_eq sp1 hsp) (c1.fetch w1)
  have pr2 : t2.program = s.program := g2.trans c1.frame.prog
  rw [sp1, g1.gpr 30#5 (by decide), g1.gpr xTmp1 (by decide), hv] at m2
  rw [sp1] at sp2
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have mem2 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      t2.mem a = s.mem a := fun a ha =>
    (congrFun m2 a).trans ((mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)).trans
      (congrFun c1.frame.mem_eq_of_pure a))
  obtain ⟨f3, p3, lr3⟩ := (stepSpec_bl_patched defaultZoneMap base _ (i + 2) J hJ.1 hJ.2).sound t2 er2
    ⟨p2, fetch_of pr2 w2⟩
  generalize ht3 : runSteps stepi_arm64_ext 1 t2 = t3 at f3 p3 lr3
  have r3 : StepN arm64HostMachine 1 t2 t3 := ht3 ▸ stepN_arm64HostMachine_of_runSteps 1 t2
  have pr3 : t3.program = s.program := f3.prog.trans pr2
  have m3 : t3.mem = t2.mem := f3.mem_eq_of_pure
  have sp3 : r (.GPR 31#5) t3 = r (.GPR 31#5) s - 16#64 := f3.sp.trans sp2
  have k3 : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t3 = r (.GPR rn) t1 := fun rn h1 h2 =>
    (f3.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm h2))).trans (o2 rn h1)
  have hm3 : GuestMapped ver env L m t3 := by
    refine hm.frame (fun sp hsp' a h1 h2 => (congrFun m3 a).trans (mem2 a ?_))
      (fun q hq => (congrFun m3 _).trans (mem2 _ ?_))
    · have hdj := (hm.owned_sep sp hsp').2; unfold HostSpan.disjoint at hdj; omega
    · have hdj := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at hdj; dsimp only at hdj
      rw [hwf.ctx_add (by omega)]; omega
  have x3 : r (.GPR xCtx) t3 = env.ctx := (k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hx)
  have v3 : r (.GPR xTmp1) t3 = v.toBitVec := (k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hv)
  have a3 : CheckSPAlignment t3 := aligned_sub s hsp t3 (-1) (sp3.trans (sub_ofInt 1 (by decide)))
  obtain ⟨kh, t4, r4, ret, _, hout⟩ := lazyLoadHelperAt_quiet base J t3 p3 f3.err a3 (hw.of_program pr3) hwf hm3 x3
    (by rw [sp3, n16]; omega) v (memWidth_bytes_pos w).1 (by cases w <;> decide) v3
    ((k3 xTmp2 (by decide) (by decide)).trans n1) (not_armLoadNeedsHost_of_load_some hm3 hl)
  have pr4 : t4.program = s.program := ret.program.trans pr3
  have sp4 : r (.GPR 31#5) t4 = r (.GPR 31#5) s - 16#64 := (ret.gpr _ (by decide) (by decide) (by decide)).trans sp3
  have saved : read_mem_bytes 16 (r (.GPR 31#5) t4) t4 = (v.toBitVec ++ r (.GPR 30#5) s).cast (by decide) := by
    rw [sp4, read_congr (s := t2) (by decide) (fun k hk => (ret.mem _ (by
        unfold Below48; rw [sp3, add_toNat (by rw [n16]; omega), n16]; omega) (by
        have hdj := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at hdj; dsimp only at hdj
        unfold Hint; rw [x3, add_toNat (by rw [n16]; omega), n16]; omega)).trans (congrFun m3 _)),
      read_congr (by decide) (fun k _ => congrFun m2 _)]
    exact read16_write16_same _ _ _ (by rw [n16]; omega)
  obtain ⟨t5, r5, p5, er5, g5, sp5, a5, _, o5, m5⟩ := pop base (i + 3) 30#5 xTmp3 (by decide) (by decide)
    (by decide) t4 (ret.pc.trans lr3) ret.err (aligned_sub s hsp t4 (-1) (sp4.trans (sub_ofInt 1 (by decide))))
    (fetch_of pr4 w3) saved
  have pr5 : t5.program = s.program := g5.trans pr4
  have sp5' : r (.GPR 31#5) t5 = r (.GPR 31#5) s := by rw [sp5, sp4, BitVec.sub_add_cancel]
  have ans5 := o5 xTmp1 (by decide) (by decide) (by decide)
  have kept5 : Kept64 s t5 none := by
    refine ⟨er5, pr5, fun rn h1 h2 h3 _ => ?_, fun a ha hh => ?_⟩
    · by_cases q0 : rn = 31#5
      · subst q0; exact sp5'
      by_cases q1 : rn = 30#5
      · subst q1; exact a5
      exact (o5 rn q0 q1 h3).trans ((ret.gpr rn h1 h2 h3).trans ((k3 rn q0 q1).trans
        (g1.gpr rn (regBit_disj_of_ne (a := xTmp2) (b := rn) (Ne.symm h2)))))
    · unfold Below64 at ha
      refine (congrFun m5 a).trans ((ret.mem a ?_ (by rw [x3, ← hx]; exact hh)).trans ((congrFun m3 a).trans (mem2 a (by omega))))
      unfold Below48; rw [sp3, n16]; omega
  obtain ⟨k1, run1⟩ := c1.run
  have run5 := (((run1.trans (.succ r2 (.zero _))).trans r3).trans r4).trans (.succ r5 (.zero _))
  obtain ⟨f6, p6⟩ := (stepSpec_cbz64_patched defaultZoneMap base xTmp1 (by decide) (i + 4) F hF.1 hF.2).sound
    t5 er5 ⟨p5, fetch_of pr5 w4⟩
  generalize ht6 : runSteps stepi_arm64_ext 1 t5 = t6 at f6 p6
  have r6 : StepN arm64HostMachine 1 t5 t6 := ht6 ▸ stepN_arm64HostMachine_of_runSteps 1 t5
  have all6 : ∀ rn, r (.GPR rn) t6 = r (.GPR rn) t5 := fun rn => f6.gpr rn (by simp)
  have kept6 : Kept64 s t6 none := ⟨f6.err, f6.prog.trans pr5,
    fun rn h1 h2 h3 h4 => (all6 rn).trans (kept5.gpr rn h1 h2 h3 h4),
    fun a ha hh => (congrFun f6.mem_eq_of_pure a).trans (kept5.mem a ha hh)⟩
  rcases armLoadOut_memWidth hm3 w v hout with ⟨_, hnone⟩ | ⟨hne, p, hp, hin, hl', hhost⟩
  · rw [hl] at hnone; cases hnone
  · rw [hl] at hl'
    injection hl' with hxeq
    have hne5 : r (.GPR xTmp1) t5 ≠ 0#64 := by rw [ans5]; exact hne
    rw [ite_eq_right hne5] at p6
    obtain ⟨f7, p7, d7⟩ := (stepSpec_loadWidth0 defaultZoneMap (wordAddr base (i + 5)) w dst xTmp1 hd
      (by decide)).sound t6 f6.err ⟨p6, fetch_of (f6.prog.trans pr5) w5⟩
    generalize ht7 : runSteps stepi_arm64_ext 1 t6 = t7 at f7 p7 d7
    have r7 : StepN arm64HostMachine 1 t6 t7 := ht7 ▸ stepN_arm64HostMachine_of_runSteps 1 t6
    refine ⟨_, t7, (run5.trans r6).trans r7, p7.trans (wordAddr_succ _ _),
      ⟨f7.err, f7.prog.trans kept6.program, fun rn h1 h2 h3 h4 =>
        (f7.gpr rn (regBit_disj_of_ne (a := dst) (b := rn) (fun he => h4 (by rw [he])))).trans
          (kept6.gpr rn h1 h2 h3 (by simp)),
        fun a ha hh => (congrFun f7.mem_eq_of_pure a).trans (kept6.mem a ha hh)⟩, ?_⟩
    have hm6 := mapped_below64 hm hwf room (hx ▸ kept6.mem)
    have a6 : r (.GPR xTmp1) t6 = p.2 + BitVec.ofNat 64 (v.toNat - p.1.vaddr.toNat) :=
      (all6 _).trans (ans5.trans hhost)
    rw [d7, a6, hxeq]
    refine lnsym_read_mem_bytes_eq_readRegionBytes t6 p.2 p.1 w _ (fun k hk => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact placed_synced hm6 p hp _ (by have := hin.2; omega)

/-- **`oracleMachine H` slow load on guest miss (`m.load w v = none`).** Consults the host once if the
    candidate entry carries `TRJITT_EXT_REGION_LAZY_READ` and branches to fault stub `F`. -/
theorem slowLoadLazy_miss {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    (H : HostCallContract ver env sys) (base : BitVec 64) (i J F T : Nat) (w : MemWidth)
    {s : ArmState} (g : HostSide) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s)
    (w0 : fetch_inst (wordAddr base i) s =
      some (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2))
    (w1 : fetch_inst (wordAddr base (i + 1)) s =
      some (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))))
    (w2 : fetch_inst (wordAddr base (i + 2)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeBl 0#26)) fixupBl26 (4 * (i + 2)) (4 * J)).toBitVec)
    (w3 : fetch_inst (wordAddr base (i + 3)) s = some (encodeLdp64Post 30#5 xTmp3 31#5 2#7))
    (w4 : fetch_inst (wordAddr base (i + 4)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeCbz64 xTmp1 0#19)) fixupCbz64 (4 * (i + 4)) (4 * F)).toBitVec)
    (hJ : -(2 ^ 25 : Int) ≤ (J : Int) - (i + 2 : Nat) ∧ (J : Int) - (i + 2 : Nat) < 2 ^ 25)
    (hF : -(2 ^ 18 : Int) ≤ (F : Int) - (i + 4 : Nat) ∧ (F : Int) - (i + 4 : Nat) < 2 ^ 18)
    (hw : HelperAt false base J s (lazyLoadHelperWords ver)) (hwf : EnvWf env) (hm : HostMem ver env L m T s)
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat) (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) (hv : r (.GPR xTmp1) s = v.toBitVec) (hl : m.load w v = none) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ r .PC t = wordAddr base F ∧
      StoreKept env T s t ∧ r (.GPR xTmp3) t = v.toBitVec ∧
      ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ HostMem ver env L' m T t := by
  have hlt := (r (.GPR 31#5) s).isLt
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs; dsimp only at hcs
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_movz64 _ (wordAddr base i) xTmp2 _ 0#2 (by decide)) ⟨hpc, w0⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have n1 : r (.GPR xTmp2) t1 = BitVec.ofNat 64 w.bytes.toNat := e1.trans (by cases w <;> decide)
  have sp1 : r (.GPR 31#5) t1 = r (.GPR 31#5) s := g1.sp
  obtain ⟨t2, r2, p2, er2, g2, sp2, o2, m2⟩ := push base (i + 1) 30#5 xTmp1 (by decide) (by decide) t1
    c1.pc c1.frame.err (CheckSPAlignment_of_r_sp_eq sp1 hsp) (c1.fetch w1)
  have pr2 : t2.program = s.program := g2.trans c1.frame.prog
  rw [sp1, g1.gpr 30#5 (by decide), g1.gpr xTmp1 (by decide), hv] at m2
  rw [sp1] at sp2
  have n16 := sp_sub (s := s) 16 (by omega)
  have mem2 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      t2.mem a = s.mem a := fun a ha =>
    (congrFun m2 a).trans ((mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)).trans
      (congrFun c1.frame.mem_eq_of_pure a))
  obtain ⟨f3, p3, lr3⟩ := (stepSpec_bl_patched defaultZoneMap base _ (i + 2) J hJ.1 hJ.2).sound t2 er2
    ⟨p2, fetch_prog pr2 w2⟩
  generalize ht3 : runSteps stepi_arm64_ext 1 t2 = t3 at f3 p3 lr3
  have r3 : StepN arm64HostMachine 1 t2 t3 := ht3 ▸ stepN_arm64HostMachine_of_runSteps 1 t2
  have pr3 : t3.program = s.program := f3.prog.trans pr2
  have m3 : t3.mem = t2.mem := f3.mem_eq_of_pure
  have mem3 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      t3.mem a = s.mem a := fun a ha => (congrFun m3 a).trans (mem2 a ha)
  have sp3 : r (.GPR 31#5) t3 = r (.GPR 31#5) s - 16#64 := f3.sp.trans sp2
  have k3 : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t3 = r (.GPR rn) t1 := fun rn h1 h2 =>
    (f3.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm h2))).trans (o2 rn h1)
  have hm3 : GuestMapped ver env L m t3 :=
    mapped_below48 (sp := r (.GPR 31#5) s) hm.mapped hwf ⟨by omega, by omega⟩ (fun a ha _ => mem3 a (by unfold Below48 at ha; omega))
  have a3 : CheckSPAlignment t3 := aligned_sub s hsp t3 (-1) (sp3.trans (sub_ofInt 1 (by decide)))
  obtain ⟨kh, t4, r4, out⟩ := lazyLoadHelperAt H base J T t3 g p3 f3.err a3
    (hw.of_program pr3) hwf hm3
    (hm.ready.congr hwf (fun x hx => mem3 x (by have := hwf.ready_apart hx; omega)))
    (hm.tables.congr (fun x h1 h2 => mem3 x (.inr (by omega))))
    ((k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hx))
    ((congrArg BitVec.toNat ((k3 _ (by decide) (by decide)).trans (g1.gpr _ (by decide)))).trans hT)
    (by rw [sp3, n16]; omega) (by rw [sp3, n16]; omega) hhi v (memWidth_bytes_pos w).1 (by cases w <;> decide)
    ((k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hv))
    ((k3 _ (by decide) (by decide)).trans n1)
  obtain ⟨ret, ready4, _, L', hp', hm4, tab4, ans⟩ := out
  have pr4 : t4.program = s.program := ret.program.trans pr3
  have sp4 : r (.GPR 31#5) t4 = r (.GPR 31#5) s - 16#64 :=
    (ret.gpr _ (by decide) (by decide) (by decide) (by decide)).trans sp3
  have saved : read_mem_bytes 16 (r (.GPR 31#5) t4) t4 =
      (v.toBitVec ++ r (.GPR 30#5) s).cast (by decide) := by
    have a16 : ∀ k, k < 16 → (r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 k).toNat = (r (.GPR 31#5) s).toNat - 16 + k :=
      fun k hk => (add_toNat (by rw [n16]; omega)).trans (by rw [n16])
    rw [sp4, read_congr (s := t2) (by decide) (fun k hk => (ret.above _ (by rw [sp3, a16 k hk, n16]; omega)
        (by rw [a16 k hk]; omega) (by rw [a16 k hk]; omega)).trans (congrFun m3 _)),
      read_congr (by decide) (fun k _ => congrFun m2 _)]
    exact read16_write16_same _ _ _ (by rw [n16]; omega)
  obtain ⟨t5, r5, p5, er5, g5, sp5, a5, b5, o5, m5⟩ := pop base (i + 3) 30#5 xTmp3 (by decide) (by decide)
    (by decide) t4 (ret.pc.trans lr3) ret.err (aligned_sub s hsp t4 (-1) (sp4.trans (sub_ofInt 1 (by decide))))
    (fetch_prog pr4 w3) saved
  have pr5 : t5.program = s.program := g5.trans pr4
  have sp5' : r (.GPR 31#5) t5 = r (.GPR 31#5) s := by rw [sp5, sp4, BitVec.sub_add_cancel]
  have kept5 : StoreKept env T s t5 := by
    refine ⟨er5, pr5, fun rn h1 h2 h3 h4 => ?_, fun a ha1 ha2 ha3 => ?_⟩
    · by_cases q0 : rn = 31#5
      · subst q0; exact sp5'
      by_cases q1 : rn = 30#5
      · subst q1; exact a5
      exact (o5 rn q0 q1 h3).trans ((ret.gpr rn h1 h2 h3 h4).trans ((k3 rn q0 q1).trans
        (g1.gpr rn (regBit_disj_of_ne (a := xTmp2) (b := rn) (Ne.symm h2)))))
    · exact (congrFun m5 a).trans ((ret.above a (by rw [sp3, n16]; omega) ha2 ha3).trans (mem3 a (.inr ha1)))
  have host5 : HostMem ver env L' m T t5 := HostMem.congr ⟨hm4, tab4, ready4⟩ hwf m5
  have x5 : r (.GPR xTmp1) t5 = r (.GPR xTmp1) t4 := o5 xTmp1 (by decide) (by decide) (by decide)
  obtain ⟨f6, p6⟩ := (stepSpec_cbz64_patched defaultZoneMap base xTmp1 (by decide) (i + 4) F hF.1 hF.2).sound
    t5 er5 ⟨p5, fetch_prog pr5 w4⟩
  generalize ht6 : runSteps stepi_arm64_ext 1 t5 = t6 at f6 p6
  have r6 : StepN arm64HostMachine 1 t5 t6 := ht6 ▸ stepN_arm64HostMachine_of_runSteps 1 t5
  have all6 : ∀ rn, r (.GPR rn) t6 = r (.GPR rn) t5 := fun rn => f6.gpr rn (by simp)
  obtain ⟨k1, run1⟩ := c1.run
  have run6 := ((stepN_oracle H g ((run1.trans (.succ r2 (.zero _))).trans r3)).trans r4).trans
    (stepN_oracle H g ((StepN.succ r5 (.zero _)).trans r6))
  rcases armLoadOut_memWidth hm4 w v ans with ⟨hz4, _⟩ | ⟨_, _, _, _, hsome, _⟩
  · refine ⟨_, t6, run6, ?_,
      ⟨f6.err, f6.prog.trans pr5, fun rn h1 h2 h3 h4 => (all6 rn).trans (kept5.gpr rn h1 h2 h3 h4),
        fun a h1 h2 h3 => (congrFun f6.mem_eq_of_pure a).trans (kept5.above a h1 h2 h3)⟩,
      (all6 _).trans b5, L', hp', host5.congr hwf f6.mem_eq_of_pure⟩
    rw [p6, ite_eq_left (by rw [x5]; exact hz4)]
  · rw [hl] at hsome; cases hsome

/-! ## 7. Mechanized unopened `ro_len = 0` `TRJITT_EXT_REGION_LAZY_READ` upgrade theorems -/

/-- Clear `TRJITT_EXT_REGION_LAZY_READ` (`0x8`) while preserving `WRITABLE`/`COW` (`0x3`) and
    `GROWABLE` (`0x4`). -/
def openLazyFlags (f : BitVec 32) : BitVec 32 := f &&& ~~~8#32

theorem openLazyFlags_clears_lazy (f : BitVec 32) : openLazyFlags f &&& 8 = 0 := by
  unfold openLazyFlags
  rw [BitVec.and_assoc, show (~~~8#32 &&& (8 : BitVec 32)) = 0#32 by decide, BitVec.and_zero]
  rfl

theorem openLazyFlags_preserves_perm (f : BitVec 32) : openLazyFlags f &&& 3 = f &&& 3 := by
  unfold openLazyFlags
  rw [BitVec.and_assoc, show (~~~8#32 &&& (3 : BitVec 32)) = 3#32 by decide]
  rfl

theorem openLazyFlags_preserves_grow (f : BitVec 32) : openLazyFlags f &&& 4 = f &&& 4 := by
  unfold openLazyFlags
  rw [BitVec.and_assoc, show (~~~8#32 &&& (4 : BitVec 32)) = 4#32 by decide]
  rfl

/-- An unopened `ro_len = 0` account entry carrying `TRJITT_EXT_REGION_LAZY_READ` (`0x8`)
    triggers `ArmLoadNeedsHost` on every positive-width load inside its guest region. -/
theorem unopened_lazy_account_needsHost {L : HostLayout} {m : GuestMem} {c : Nat}
    {v : UInt64} {width : Nat}
    (hw : 1 ≤ width) (hnowrap : v.toNat + (width - 1) < 2 ^ 64)
    (hflat : ∀ rid, ¬ Within (getRegion m rid) v width)
    (hcand : Candidate L v c)
    (hlen0 : (L.ext c).len = 0)
    (hlazy : (L.ext c).flags &&& 8 ≠ 0) :
    ArmLoadNeedsHost L m v width :=
  have h0 : (L.ext c).len.toNat = 0 := by rw [hlen0]; rfl
  ⟨hnowrap, hflat, c, hcand, by omega, hlazy⟩

/-- Opening an unopened `ro_len = 0` entry `c` to its backing length `fullLen` and clearing
    `TRJITT_EXT_REGION_LAZY_READ` satisfies `ArmLoadHit` for every load in `[vmAddr, vmAddr + fullLen)`. -/
theorem openLazyEntry_loadHit {L L' : HostLayout} {m : GuestMem} {c fullLen : Nat}
    {v : UInt64} {width : Nat}
    (hcand' : Candidate L' v c)
    (hvm : (L'.ext c).vmAddr = (L.ext c).vmAddr)
    (hlen' : (L'.ext c).len.toNat = fullLen)
    (hin : v.toNat - (L.ext c).vmAddr.toNat + width ≤ fullLen) :
    ArmLoadHit L' m v width :=
  .inr ⟨c, hcand', by rw [hvm, hlen']; exact hin⟩

/-- Concrete ARM64 host state transition clearing `TRJITT_EXT_REGION_LAZY_READ` (`flags &= ~8`) on
    candidate entry `c`, clearing `fault_vaddr/len/kind`, and returning to `x30` with `exit_code = 0`. -/
def clearedLazyState (env : HostEnv) (tab : BitVec 64) (c : Nat) (f : BitVec 32) (s : ArmState) : ArmState :=
  w .PC (r (.GPR 30#5) s)
    (write_mem_bytes 4 (BitVec.ofNat 64 (tab.toNat + 32 * c + 24)) (openLazyFlags f)
      (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32
        (write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32
          (write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s))))

def clearedLazyLayout (L : HostLayout) (c : Nat) : HostLayout :=
  { L with ext := fun i => if i = c then { L.ext c with flags := openLazyFlags (L.ext c).flags } else L.ext i }

theorem clearedLazy_table {L : HostLayout} {m : GuestMem} {c : Nat} (T : TableOk L m) :
    TableOk (clearedLazyLayout L c) m := by
  have o : ∀ i, ((clearedLazyLayout L c).ext i).vmAddr = (L.ext i).vmAddr ∧
      ((clearedLazyLayout L c).ext i).len = (L.ext i).len ∧
      ((clearedLazyLayout L c).ext i).hostPtr = (L.ext i).hostPtr ∧
      ((clearedLazyLayout L c).ext i).flags = if i = c then openLazyFlags (L.ext i).flags else (L.ext i).flags := by
    intro i; unfold clearedLazyLayout; by_cases h : i = c <;> simp [h]
  refine ⟨T.home, fun k hk => ?_, fun j k h1 h2 => by rw [(o j).1, (o k).1]; exact T.mono j k h1 h2,
    fun i hi a n h1 h2 h3 h4 => ?_, T.seen, T.order,
    fun k hk => by rw [(o k).2.1]; exact T.full k hk, T.opened, fun rid hr hw h a n h1 h2 h3 h4 => ?_⟩
  rotate_right
  · obtain ⟨k, hc, h5, h6⟩ := T.shut rid hr hw h a n h1 h2 h3 h4
    exact ⟨k, ⟨hc.lt, by rw [(o k).1]; exact hc.le, fun x h7 h8 => by rw [(o x).1]; exact hc.last x h7 h8⟩,
      h5, by rw [(o k).1, (o k).2.1]; exact h6⟩
  · have p := T.piece k hk
    refine ⟨by rw [(o k).1]; exact p.lo, by rw [(o k).1, (o k).2.1]; exact p.hi,
      by rw [(o k).1, (o k).2.2.1]; exact p.host, ?_⟩
    rw [(o k).2.2.2]
    by_cases hc : k = c
    · subst hc; rw [ite_eq_left rfl, openLazyFlags_preserves_perm]; exact p.writable_iff
    · rw [ite_eq_right hc]; exact p.writable_iff
  · obtain ⟨k, hc, h5, h6⟩ := T.covers i hi a n h1 h2 h3 h4
    exact ⟨k, ⟨hc.lt, by rw [(o k).1]; exact hc.le, fun x h7 h8 => by rw [(o x).1]; exact hc.last x h7 h8⟩,
      h5, by rw [(o k).1, (o k).2.1]; exact h6⟩

/-- **Serving a `FAULT_LOAD_AV` callback is sound and returns `exit_code = 0`.** -/
theorem clearedLazy_result {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    (hwf : EnvWf env) {v : UInt64} {width c : Nat} {cu : BitVec 64}
    (he : LoadFaultEntry ver env L m v width cu s) (hcand : Candidate L v c) :
    LoadFaultResult ver env L m v width cu s (clearedLazyState env L.extPtr c (L.ext c).flags s) ∧
      AapcsReturn env s (clearedLazyState env L.extPtr c (L.ext c).flags s) ∧
      env.exitCode (clearedLazyState env L.extPtr c (L.ext c).flags s) = 0 := by
  have hm := he.mapped
  have hcc := hwf.ctx_canon
  have hcs := hwf.ctx_stack
  have htc := hm.owned_canon _ .table
  obtain ⟨hts, htk⟩ := hm.owned_sep _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at hcc htc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hts hcs
  unfold HostSpan.disjoint at htk
  unfold HostEnv.ctxSpan at hcc
  dsimp only at hcc htc hts hcs htk
  have hlt := hcand.lt
  have hsp := he.abi.sp_in
  let Area := fun (C T c a : Nat) => (C + 0xF8 ≤ a ∧ a < C + 0x108) ∨ (T + 32 * c + 24 ≤ a ∧ a < T + 32 * c + 28)
  obtain ⟨l1, m1⟩ := Track.store (P := Area env.ctx.toNat L.extPtr.toNat c) (Cells.nil s) (fun _ _ => rfl)
    (t := write_mem_bytes 8 (BitVec.ofNat 64 (env.ctx.toNat + 0xF8)) 0#64 s) rfl (env.ctx.toNat + 0xF8) rfl
    (by omega) (by simp) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l2, m2⟩ := Track.store l1 m1 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x100)) 0#32 _) rfl
    (env.ctx.toNat + 0x100) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l3, m3⟩ := Track.store l2 m2 (t := write_mem_bytes 4 (BitVec.ofNat 64 (env.ctx.toNat + 0x104)) 0#32 _) rfl
    (env.ctx.toNat + 0x104) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨l4, m4⟩ := Track.store l3 m3
    (t := write_mem_bytes 4 (BitVec.ofNat 64 (L.extPtr.toNat + 32 * c + 24)) (openLazyFlags (L.ext c).flags) _) rfl
    (L.extPtr.toNat + 32 * c + 24) rfl (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (by omega))
  have em : (clearedLazyState env L.extPtr c (L.ext c).flags s).mem = _ := ArmState.mem_w_eq_mem _ _ _
  have cells := l4.keep em
  have mem : ∀ x : BitVec 64, ¬ Area env.ctx.toNat L.extPtr.toNat c x.toNat →
      (clearedLazyState env L.extPtr c (L.ext c).flags s).mem x = s.mem x :=
    fun x hx => (congrFun em x).trans (m4 x hx)
  have aapcs : AapcsReturn env s (clearedLazyState env L.extPtr c (L.ext c).flags s) := by
    refine ⟨?_, ?_, fun i _ _ => ?_, ?_, ?_, fun a h1 h2 => mem a (by dsimp only [Area]; omega),
      fun h => h.congr hwf (fun x hx => mem x (by
        have h1 := hwf.ready_apart hx
        have h2 := hm.ready_apart hx .table
        dsimp only [Area] at h2 ⊢; omega))⟩
    · unfold clearedLazyState; rw [r_of_w_same]
    · unfold clearedLazyState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]
    · unfold clearedLazyState; rw [r_of_w_different (by simp)]; simp only [r_of_write_mem_bytes]
    · unfold clearedLazyState; rw [r_of_w_different (by decide)]; simp only [r_of_write_mem_bytes]; exact he.abi.err
    · unfold clearedLazyState; simp only [w_program, write_mem_bytes_program]
  generalize clearedLazyState env L.extPtr c (L.ext c).flags s = t at cells mem aapcs ⊢
  have ctxAt : ∀ d, env.ctx + BitVec.ofNat 64 d = BitVec.ofNat 64 (env.ctx.toNat + d) := fun d => by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ctxMem : ∀ d, d < 0xF8 ∨ (0x108 ≤ d ∧ d < 0x118) →
      t.mem (env.ctx + BitVec.ofNat 64 d) = s.mem (env.ctx + BitVec.ofNat 64 d) :=
    fun d hd => mem _ (by dsimp only [Area]; rw [hwf.ctx_add (by omega)]; omega)
  have field : ∀ (n off : Nat), off + n ≤ 0xF8 ∨ (0x108 ≤ off ∧ off + n ≤ 0x118) →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) t = read_mem_bytes n (env.ctx + BitVec.ofNat 64 off) s :=
    fun n off h => read_congr (by omega) (fun k hk => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctxMem _ (by omega))
  have tabMem : ∀ d, d < 32 * L.count → ¬ (32 * c + 24 ≤ d ∧ d < 32 * c + 28) →
      t.mem (L.extPtr + BitVec.ofNat 64 d) = s.mem (L.extPtr + BitVec.ofNat 64 d) := fun d h1 h2 =>
    mem _ (by dsimp only [Area]; rw [add_toNat (by omega)]; omega)
  have tabRead : ∀ i j n, i < L.count → j + n ≤ 32 → (i ≠ c ∨ j + n ≤ 24) →
      read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t =
        read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
    intro i j n hi hj hne
    refine read_congr (by omega) (fun k hk => ?_)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact tabMem _ (by omega) (by omega)
  have data : ∀ o : Owner, o.Valid m → o ≠ .table → ∀ k, k < (span L m o).len →
      t.mem ((span L m o).base + BitVec.ofNat 64 k) = s.mem ((span L m o).base + BitVec.ofNat 64 k) := by
    intro o ho hne k hk
    have hd := hm.apart o .table ho trivial hne
    have hs := (hm.owned_sep _ (X64HostOracle.owns_of_valid ho)).1
    have hc := hm.owned_canon _ (X64HostOracle.owns_of_valid ho)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hs
    unfold HostSpan.disjoint at hd
    dsimp only at hs
    have ht1 : (span L m .table).base = L.extPtr := rfl
    have ht2 : (span L m .table).len = 32 * L.count := rfl
    rw [ht1, ht2] at hd
    exact mem _ (by dsimp only [Area]; rw [add_toNat (by omega)]; omega)
  have oext : ∀ i, ((clearedLazyLayout L c).ext i).vmAddr = (L.ext i).vmAddr ∧
      ((clearedLazyLayout L c).ext i).len = (L.ext i).len ∧
      ((clearedLazyLayout L c).ext i).hostPtr = (L.ext i).hostPtr ∧
      ((clearedLazyLayout L c).ext i).flags = if i = c then openLazyFlags (L.ext i).flags else (L.ext i).flags := by
    intro i; unfold clearedLazyLayout; by_cases h : i = c <;> simp [h]
  have cowns : ∀ {sp : HostSpan}, (clearedLazyLayout L c).Owns m sp → L.Owns m sp := by
    intro sp h; cases h with
    | flat rid => exact .flat rid
    | table => exact .table
    | ext i hi => exact .ext i hi
  have hmap : GuestMapped ver env (clearedLazyLayout L c) m t := by
    refine
      { hm with
        rodata_vaddr := ?_
        leave := fun e => hm.leave ((field 8 0xC0 (by decide)).symm.trans e)
        flat_ptr := fun rid => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
        flat_len := fun rid => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_len rid)
        flat_wptr := fun rid hr => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
        flat_wlen := fun rid hr => (field 8 _ (by cases rid <;> decide)).trans (hm.flat_wlen rid hr)
        flat_sync := fun rid k hk => (data (.flat rid) trivial (by intro h; cases h) k hk).trans (hm.flat_sync rid k hk)
        ext_count := (field 8 0x110 (by decide)).trans hm.ext_count
        ext_ptr := (field 8 0x108 (by decide)).trans hm.ext_ptr
        ext_at := fun i hi => ?_
        ext_ok := clearedLazy_table hm.ext_ok
        ext_sync := fun i k hi hk => (data (.ext i) hi (by intro h; cases h) k hk).trans (hm.ext_sync i k hi hk)
        owned_canon := fun sp h => hm.owned_canon sp (cowns h)
        owned_sep := fun sp h => hm.owned_sep sp (cowns h)
        owned_code := fun sp h => hm.owned_code sp (cowns h)
        owned_nonnull := fun sp h => hm.owned_nonnull sp (cowns h)
        apart := fun o o' h1 h2 h3 => by
          have hs : ∀ o, span (clearedLazyLayout L c) m o = span L m o := fun o => by cases o <;> rfl
          rw [hs, hs]; exact hm.apart o o' h1 h2 h3 }
    · have h0 := hm.rodata_vaddr
      split
      · rename_i hv; simpa [hv] using h0
      · rename_i hv; rw [show env.field64 t 0xA8 = env.field64 s 0xA8 from field 8 0xA8 (by decide)]; simpa [hv] using h0
    · obtain ⟨a1, a2, a3, a4⟩ := hm.ext_at i hi
      obtain ⟨o1, o2, o3, o4⟩ := oext i
      have h0 := tabRead i 0 8 hi (by omega) (.inr (by omega))
      simp only [BitVec.add_zero] at h0
      refine ⟨by rw [o1]; exact h0.trans a1, by rw [o2]; exact (tabRead i 8 8 hi (by omega) (.inr (by omega))).trans a2,
        by rw [o3]; exact (tabRead i 16 8 hi (by omega) (.inr (by omega))).trans a3, ?_⟩
      rw [o4]
      by_cases hc : i = c
      · subst hc
        rw [ite_eq_left rfl]
        have hread := cells.get (lo := L.extPtr.toNat + 32 * i + 24) (List.mem_cons_self ..)
        have ea : L.extPtr + BitVec.ofNat 64 (32 * i) + 24#64 = BitVec.ofNat 64 (L.extPtr.toNat + 32 * i + 24) := by
          rw [show 24#64 = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        show read_mem_bytes 4 (L.extPtr + BitVec.ofNat 64 (32 * i) + 24#64) t = _
        rw [ea]; exact hread
      · rw [ite_eq_right hc]; exact (tabRead i 24 4 hi (by omega) (.inl hc)).trans a4
  have hec : env.exitCode t = 0 := (field 4 0x60 (by decide)).trans he.exit0
  refine ⟨⟨(field 8 0x58 (by decide)).trans he.cu, fun x h1 h2 => mem x (by dsimp only [Area]; omega),
    clearedLazyLayout L c, rfl, hmap, fun _ => ⟨.inr fun k hk => ?_, ?_, ?_, ?_⟩, fun h => absurd hec h⟩,
    aapcs, hec⟩
  · have hkL : Candidate L v k :=
      ⟨hk.lt, by rw [← (oext k).1]; exact hk.le, fun q hq hqn => by rw [← (oext q).1]; exact hk.last q hq hqn⟩
    rw [hkL.unique hcand, (oext c).2.2.2, ite_eq_left rfl]
    exact openLazyFlags_clears_lazy _
  · show read_mem_bytes 8 _ t = _; rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0xF8) (by simp)
  · show read_mem_bytes 4 _ t = _; rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x100) (by simp)
  · show read_mem_bytes 4 _ t = _; rw [ctxAt]; exact cells.get (lo := env.ctx.toNat + 0x104) (by simp)

#trjitt_verify_axioms ubfx_lazy
#trjitt_verify_axioms loadEntry
#trjitt_verify_axioms loadTable
#trjitt_verify_axioms loadLookup
#trjitt_verify_axioms loadAll_found
#trjitt_verify_axioms armLoadOut_memWidth
#trjitt_verify_axioms not_armLoadNeedsHost_of_load_some
#trjitt_verify_axioms hostLoadFault
#trjitt_verify_axioms lazyBlock
#trjitt_verify_axioms lazyLoadHelper_quiet
#trjitt_verify_axioms lazyLoadHelperAt_quiet
#trjitt_verify_axioms lazyLoadHelper
#trjitt_verify_axioms lazyLoadHelperAt
#trjitt_verify_axioms slowLoadLazy_hit
#trjitt_verify_axioms slowLoadLazy_miss
#trjitt_verify_axioms openLazyFlags_clears_lazy
#trjitt_verify_axioms openLazyFlags_preserves_perm
#trjitt_verify_axioms openLazyFlags_preserves_grow
#trjitt_verify_axioms unopened_lazy_account_needsHost
#trjitt_verify_axioms openLazyEntry_loadHit
#trjitt_verify_axioms clearedLazy_result

end Trjitt.Backend.Arm64SlowMem
