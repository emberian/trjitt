import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.BitVecBridges

/-!
# Unboxed `PackedIr` Operational Semantics, Direct Verifier, & `Sbpf` Lift (`Trjitt.Ir.PackedSem`)

Defines the authoritative operational semantics `stepPackedIr` / `packedSemantics` shared by all
verified optimizer passes and target backends (`X64Target`, `Arm64Target`), covering:
- All 30 `IrOpView` tags and all 19 `MacroKind`s under the shared `(r0, r1, r2, r3, arg0, arg1)` ABI.
- Exact sub-slot out-of-compute and short-fuel `shortVm` reporting.
- Cold mid-block `callx` landing (`coldMidBlock = true`) stepping `rawText` until the next leader.
- Zero-boxing direct raw verifier `verifyRawToPacked` (`0` `Array (Option Insn)` allocation).
- `liftVerifiedProgram`, `liftVerifiedProgram_wf`, `liftVerifiedProgram_wf_of_bounds`, and
  `runPackedIrFuel_lift_eq_sbpf`.

Zero `sorry`, zero `bv_decide`, zero `native_decide`, zero custom axioms.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. Window Capabilities & `PackedIrState` Preservation Lemmas -/

/-- Slot span width of an `IrOpView` (`2` for `lddw` / `fusedCmpBranch`, `spanSlots` for `macroOp`, else `1`). -/
@[inline] def IrOpView.slotSpan : IrOpView → Nat
  | .lddw _ _                         => 2
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => 2
  | .macroOp _ span _ _ _ _ _ _ _ _   => if span == 0 then 1 else span.toNat
  | _                                 => 1

/-- Decode 4-bit CU cost (`0` encodes `16` for 16-slot branchless 32B `pubkeyEqBranch`). -/
@[inline] def decodeMacroCu (raw : UInt8) : Nat :=
  if raw == 0 then 16 else raw.toNat

/-- Establish a verified `LiveWindow` capability for `[baseVal + minOff, baseVal + minOff + span)`
    in canonical Solana priority order (`stack → input → heap → rodata`). -/
def checkWindow (m : GuestMem) (baseReg : Reg) (baseVal : UInt64)
    (minOff : Int) (span : Nat) (writable : Bool) : Option LiveWindow :=
  if span < UInt64.size then
    let winStart := baseVal + sextInt64 minOff
    if noWrap64 winStart span then
      let spanU64 := UInt64.ofNat span
      match m.stack.offsetOf winStart spanU64 with
      | some hostOff =>
        if !writable || m.stack.writable then
          some { region := .stack, baseReg, baseVal, minOff, span, hostOff, writable }
        else none
      | none =>
        if regionDisjoint m.stack winStart span then
          match m.input.offsetOf winStart spanU64 with
          | some hostOff =>
            if !writable || m.input.writable then
              some { region := .input, baseReg, baseVal, minOff, span, hostOff, writable }
            else none
          | none =>
            if regionDisjoint m.input winStart span then
              match m.heap.offsetOf winStart spanU64 with
              | some hostOff =>
                if !writable || m.heap.writable then
                  some { region := .heap, baseReg, baseVal, minOff, span, hostOff, writable }
                else none
              | none =>
                if !writable && regionDisjoint m.heap winStart span then
                  match m.rodata.offsetOf winStart spanU64 with
                  | some hostOff =>
                    some { region := .rodata, baseReg, baseVal, minOff, span, hostOff, writable := false }
                  | none => none
                else none
            else none
        else none
    else none
  else none

theorem checkWindow_valid (vm : VmState) (baseReg : Reg) (minOff : Int) (span : Nat)
    (writable : Bool) (lw : LiveWindow)
    (h : checkWindow vm.mem baseReg (vm.getReg baseReg) minOff span writable = some lw) :
    WinValid vm lw := by
  dsimp only [checkWindow] at h
  split at h
  · rename_i hspan
    split at h
    · rename_i hnw
      have hnw' : (vm.getReg baseReg + sextInt64 minOff).toNat + span < UInt64.size := by
        unfold noWrap64 at hnw; simpa using hnw
      cases hs : vm.mem.stack.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
      | some off =>
        rw [hs] at h; dsimp only at h
        split at h
        · rename_i hwr
          injection h with h; subst h
          refine ⟨rfl, hspan, hnw', hs, ?_, trivial⟩
          intro hw; dsimp only at hw ⊢; simp [hw] at hwr; exact ⟨hwr, by decide⟩
        · cases h
      | none =>
        rw [hs] at h; dsimp only at h
        split at h
        · rename_i hdS
          cases hi : vm.mem.input.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
          | some off =>
            rw [hi] at h; dsimp only at h
            split at h
            · rename_i hwr
              injection h with h; subst h
              refine ⟨rfl, hspan, hnw', hi, ?_, hdS⟩
              intro hw; dsimp only at hw ⊢; simp [hw] at hwr; exact ⟨hwr, by decide⟩
            · cases h
          | none =>
            rw [hi] at h; dsimp only at h
            split at h
            · rename_i hdI
              cases hh : vm.mem.heap.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
              | some off =>
                rw [hh] at h; dsimp only at h
                split at h
                · rename_i hwr
                  injection h with h; subst h
                  refine ⟨rfl, hspan, hnw', hh, ?_, ⟨hdS, hdI⟩⟩
                  intro hw; dsimp only at hw ⊢; simp [hw] at hwr; exact ⟨hwr, by decide⟩
                · cases h
              | none =>
                rw [hh] at h; dsimp only at h
                split at h
                · rename_i hro
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hro
                  cases hr : vm.mem.rodata.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
                  | some off =>
                    rw [hr] at h; dsimp only at h
                    injection h with h; subst h
                    refine ⟨rfl, hspan, hnw', hr, ?_, ⟨hdS, hdI, hro.2⟩⟩
                    intro hw; cases hw
                  | none => rw [hr] at h; cases h
                · cases h
            · cases h
        · cases h
    · cases h
  · cases h

private theorem memRegion_offsetOf_congr {r1 r2 : MemRegion} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.offsetOf vaddr len = r2.offsetOf vaddr len := by
  unfold MemRegion.offsetOf; rw [hv, hsz]

private theorem regionDisjoint_congr {r1 r2 : MemRegion} {winStart : UInt64} {span : Nat}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    regionDisjoint r1 winStart span = regionDisjoint r2 winStart span := by
  unfold regionDisjoint; rw [hv, hsz]

theorem winValid_of_memLayoutEq {vm1 vm2 : VmState} {lw : LiveWindow}
    (hv : WinValid vm1 lw)
    (hreg : vm2.getReg lw.baseReg = vm1.getReg lw.baseReg)
    (hlay : MemLayoutEq vm1.mem vm2.mem) :
    WinValid vm2 lw := by
  unfold WinValid at hv ⊢
  rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hlay with ⟨s1, s2, s3, i1, i2, i3, p1, p2, p3, r1, r2, r3⟩
  refine ⟨h1.trans hreg.symm, h2, h3, ?_, ?_, ?_⟩
  · cases hr : lw.region
    · rw [hr] at h4; exact (memRegion_offsetOf_congr s1 s2).symm.trans h4
    · rw [hr] at h4; exact (memRegion_offsetOf_congr i1 i2).symm.trans h4
    · rw [hr] at h4; exact (memRegion_offsetOf_congr p1 p2).symm.trans h4
    · rw [hr] at h4; exact (memRegion_offsetOf_congr r1 r2).symm.trans h4
  · intro hw
    obtain ⟨hw1, hw2⟩ := h5 hw
    refine ⟨?_, hw2⟩
    cases hr : lw.region
    · rw [hr] at hw1; exact s3.symm.trans hw1
    · rw [hr] at hw1; exact i3.symm.trans hw1
    · rw [hr] at hw1; exact p3.symm.trans hw1
    · rw [hr] at hw1; exact r3.symm.trans hw1
  · cases hr : lw.region
    · trivial
    · rw [hr] at h6; exact (regionDisjoint_congr s1 s2).symm.trans h6
    · rw [hr] at h6
      exact ⟨(regionDisjoint_congr s1 s2).symm.trans h6.1,
             (regionDisjoint_congr i1 i2).symm.trans h6.2⟩
    · rw [hr] at h6
      exact ⟨(regionDisjoint_congr s1 s2).symm.trans h6.1,
             (regionDisjoint_congr i1 i2).symm.trans h6.2.1,
             (regionDisjoint_congr p1 p2).symm.trans h6.2.2⟩

/-- Fast windowed load using cached `LiveWindow` when matching, falling back to `GuestMem.load`. -/
@[inline] def execFastWinLoad (vm : VmState) (win : Option LiveWindow)
    (w : MemWidth) (base : Reg) (origOff : Int16) (delta : UInt16) : Option UInt64 :=
  match win with
  | some lw =>
    if lw.baseReg == base && lw.baseVal == vm.getReg base &&
       decide (lw.minOff + (delta.toNat : Int) = origOff.toInt) &&
       decide (delta.toNat + w.bytes.toNat ≤ lw.span) then
      some (readRegionBytes (getRegion vm.mem lw.region) w (lw.hostOff + delta.toNat))
    else
      vm.mem.load w (vm.getReg base + sextInt64 origOff.toInt)
  | none =>
    vm.mem.load w (vm.getReg base + sextInt64 origOff.toInt)

/-- Fast windowed store using cached `LiveWindow` when matching, falling back to `GuestMem.store`. -/
@[inline] def execFastWinStore (vm : VmState) (win : Option LiveWindow)
    (w : MemWidth) (base : Reg) (origOff : Int16) (delta : UInt16) (val : UInt64) : Option GuestMem :=
  match win with
  | some lw =>
    if lw.writable && lw.baseReg == base && lw.baseVal == vm.getReg base &&
       decide (lw.minOff + (delta.toNat : Int) = origOff.toInt) &&
       decide (delta.toNat + w.bytes.toNat ≤ lw.span) then
      some (writeRegionBytes vm.mem lw.region (lw.hostOff + delta.toNat) w val)
    else
      vm.mem.store w (vm.getReg base + sextInt64 origOff.toInt) val
  | none =>
    vm.mem.store w (vm.getReg base + sextInt64 origOff.toInt) val

theorem execFastWinLoad_eq_load (vm : VmState) (win : Option LiveWindow)
    (hv : ∀ lw, win = some lw → WinValid vm lw)
    (w : MemWidth) (base : Reg) (origOff : Int16) (delta : UInt16) :
    execFastWinLoad vm win w base origOff delta =
      vm.mem.load w (vm.getReg base + sextInt64 origOff.toInt) := by
  cases win with
  | none => rfl
  | some lw =>
    dsimp only [execFastWinLoad]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hbr, hbv⟩, hmin⟩, hle⟩ := hcond
      subst hbr
      obtain ⟨_, hspan, hnw, hoff, _, hdisj⟩ := hv lw rfl
      have hlo : lw.minOff ≤ origOff.toInt := by omega
      have hhi : origOff.toInt + (w.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int) := by omega
      have hd : (origOff.toInt - lw.minOff).toNat = delta.toNat := by omega
      have hsub := memRegion_window_subsumes (getRegion vm.mem lw.region) lw.baseVal
        lw.minOff origOff.toInt lw.span w lw.hostOff hspan hnw hoff hlo hhi
      rw [hd] at hsub
      rw [← hbv]
      cases hreg : lw.region with
      | stack =>
        rw [hreg] at hsub; simp only [getRegion] at hsub
        unfold GuestMem.load; simp only [hsub, readRegionBytes, getRegion]; cases w <;> rfl
      | input =>
        rw [hreg] at hsub hdisj; simp only [getRegion] at hsub
        have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj hlo hhi
        unfold GuestMem.load; simp only [hns, hsub, readRegionBytes, getRegion]; cases w <;> rfl
      | heap =>
        rw [hreg] at hsub hdisj; simp only [getRegion] at hsub
        have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj.1 hlo hhi
        have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj.2 hlo hhi
        unfold GuestMem.load; simp only [hns, hni, hsub, readRegionBytes, getRegion]; cases w <;> rfl
      | rodata =>
        rw [hreg] at hsub hdisj; simp only [getRegion] at hsub
        have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj.1 hlo hhi
        have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj.2.1 hlo hhi
        have hnh := memRegion_disjoint_offsetOf_none vm.mem.heap lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj.2.2 hlo hhi
        unfold GuestMem.load; simp only [hns, hni, hnh, hsub, readRegionBytes, getRegion]; cases w <;> rfl
    · rfl

theorem execFastWinStore_eq_store (vm : VmState) (win : Option LiveWindow)
    (hv : ∀ lw, win = some lw → WinValid vm lw)
    (w : MemWidth) (base : Reg) (origOff : Int16) (delta : UInt16) (val : UInt64) :
    execFastWinStore vm win w base origOff delta val =
      vm.mem.store w (vm.getReg base + sextInt64 origOff.toInt) val := by
  cases win with
  | none => rfl
  | some lw =>
    dsimp only [execFastWinStore]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨hwr, hbr⟩, hbv⟩, hmin⟩, hle⟩ := hcond
      subst hbr
      obtain ⟨_, hspan, hnw, hoff, hwrV, hdisj⟩ := hv lw rfl
      obtain ⟨hrw, hnero⟩ := hwrV hwr
      have hlo : lw.minOff ≤ origOff.toInt := by omega
      have hhi : origOff.toInt + (w.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int) := by omega
      have hd : (origOff.toInt - lw.minOff).toNat = delta.toNat := by omega
      have hsub := memRegion_window_subsumes (getRegion vm.mem lw.region) lw.baseVal
        lw.minOff origOff.toInt lw.span w lw.hostOff hspan hnw hoff hlo hhi
      rw [hd] at hsub
      rw [← hbv]
      cases hreg : lw.region with
      | stack =>
        rw [hreg] at hsub hrw; simp only [getRegion] at hsub hrw
        unfold GuestMem.store; simp [hsub, hrw, writeRegionBytes]
      | input =>
        rw [hreg] at hsub hrw hdisj; simp only [getRegion] at hsub hrw
        have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj hlo hhi
        unfold GuestMem.store; simp [hns, hsub, hrw, writeRegionBytes]
      | heap =>
        rw [hreg] at hsub hrw hdisj; simp only [getRegion] at hsub hrw
        have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj.1 hlo hhi
        have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal
          lw.minOff origOff.toInt lw.span w hnw hdisj.2 hlo hhi
        unfold GuestMem.store; simp [hns, hni, hsub, hrw, writeRegionBytes]
      | rodata => exact absurd hreg hnero
    · rfl

namespace PackedIrState

@[inline] def clearWins (vm : VmState) (cold : Bool := false) : PackedIrState :=
  { vm := vm, win0 := none, win1 := none, coldMidBlock := cold }

@[inline] def invalidateWin (w : Option LiveWindow) (dst : Reg) : Option LiveWindow :=
  match w with
  | some lw => if lw.baseReg == dst then none else some lw
  | none    => none

@[inline] def getWin (st : PackedIrState) (ws : UInt8) : Option LiveWindow :=
  if ws == 0 then st.win0 else st.win1

@[inline] def setWin (st : PackedIrState) (ws : UInt8) (w : Option LiveWindow) : PackedIrState :=
  if ws == 0 then { st with win0 := w } else { st with win1 := w }

@[inline] def setReg (st : PackedIrState) (dst : Reg) (v : UInt64) (nextPc : Nat) : PackedIrState :=
  { vm           := { st.vm.setReg dst v with pc := nextPc }
    win0         := invalidateWin st.win0 dst
    win1         := invalidateWin st.win1 dst
    coldMidBlock := st.coldMidBlock }

@[inline] def setReg2 (st : PackedIrState) (d1 : Reg) (v1 : UInt64) (d2 : Reg) (v2 : UInt64)
    (nextPc : Nat) : PackedIrState :=
  { vm           := { (st.vm.setReg d1 v1).setReg d2 v2 with pc := nextPc }
    win0         := invalidateWin (invalidateWin st.win0 d1) d2
    win1         := invalidateWin (invalidateWin st.win1 d1) d2
    coldMidBlock := st.coldMidBlock }

theorem valid_clearWins (vm : VmState) (cold : Bool := false) :
    PackedIrStateValid (clearWins vm cold) :=
  And.intro (fun _ h => by cases h) (fun _ h => by cases h)

theorem valid_of_vm_update {st : PackedIrState} {vm' : VmState} {cold : Bool}
    (hv : PackedIrStateValid st)
    (hregs : vm'.regs = st.vm.regs)
    (hlay : MemLayoutEq st.vm.mem vm'.mem) :
    PackedIrStateValid { st with vm := vm', coldMidBlock := cold } := by
  have hget : ∀ r, vm'.getReg r = st.vm.getReg r := fun r => by
    unfold VmState.getReg; rw [hregs]
  exact ⟨fun lw h => winValid_of_memLayoutEq (hv.1 lw h) (hget _) hlay,
         fun lw h => winValid_of_memLayoutEq (hv.2 lw h) (hget _) hlay⟩

private theorem invalidateWin_valid {vm : VmState} {w : Option LiveWindow} {dst : Reg} {v : UInt64}
    {nextPc : Nat} (hv : ∀ lw, w = some lw → WinValid vm lw) :
    ∀ lw, invalidateWin w dst = some lw → WinValid { vm.setReg dst v with pc := nextPc } lw := by
  intro lw h
  cases w with
  | none => cases h
  | some lw0 =>
    dsimp only [invalidateWin] at h
    split at h
    · cases h
    · rename_i hne
      injection h with h; subst h
      have hne' : lw0.baseReg ≠ dst := by simpa using hne
      exact winValid_of_memLayoutEq (hv lw0 rfl)
        (vmState_getReg_setReg_ne vm dst lw0.baseReg v hne') (memLayoutEq_refl vm.mem)

theorem valid_setReg {st : PackedIrState} (hv : PackedIrStateValid st)
    (dst : Reg) (v : UInt64) (nextPc : Nat) :
    PackedIrStateValid (st.setReg dst v nextPc) :=
  ⟨invalidateWin_valid hv.1, invalidateWin_valid hv.2⟩

theorem valid_setReg2 {st : PackedIrState} (hv : PackedIrStateValid st)
    (d1 : Reg) (v1 : UInt64) (d2 : Reg) (v2 : UInt64) (nextPc : Nat) :
    PackedIrStateValid (st.setReg2 d1 v1 d2 v2 nextPc) :=
  valid_setReg (valid_setReg hv d1 v1 nextPc) d2 v2 nextPc

theorem valid_setWin {st : PackedIrState} (hv : PackedIrStateValid st)
    (ws : UInt8) (w : Option LiveWindow) (hw : ∀ lw, w = some lw → WinValid st.vm lw) :
    PackedIrStateValid (st.setWin ws w) := by
  dsimp only [setWin]; split
  · exact ⟨hw, hv.2⟩
  · exact ⟨hv.1, hw⟩

end PackedIrState

/-! ## 2. All 19 `MacroKind`s & `stepPackedIr` Operational Semantics -/

@[inline] def loadFaultVm (cfg : AgaveConfig) (vm1 : VmState) (w : MemWidth) (addr : UInt64) : VmState :=
  let fk := if vm1.mem.stack.isStackGapFault cfg addr w.bytes then FAULT_STACK_GAP_AV else FAULT_LOAD_AV
  { vm1 with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }

@[inline] def storeFaultVm (cfg : AgaveConfig) (vm1 : VmState) (w : MemWidth) (addr : UInt64) : VmState :=
  let fk := if vm1.mem.stack.isStackGapFault cfg addr w.bytes then FAULT_STACK_GAP_AV else FAULT_STORE_AV
  { vm1 with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }

theorem memLayoutEq_guestMem_storeWithCfg {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth}
    {vaddr val : UInt64} (h : m.storeWithCfg cfg w vaddr val = some m') :
    MemLayoutEq m m' :=
  (extMemLayoutEq_guestMem_storeWithCfg h).1

/-- Step a pure/conditional multi-slot macro (`cost ≥ 1`, no memory writes) with exact sub-slot
    out-of-compute (`haltSpan`) and `shortVm` fuel truncation reporting. -/
@[inline] def stepMacroCond (st : PackedIrState) (cost : Nat) (oocPc : Nat → Nat)
    (nextSt : PackedIrState) : PackedStepOutcome :=
  let c := Nat.max 1 cost
  if st.vm.cu.toInt < (c : Int) then
    let k := st.vm.cu.toInt.toNat
    let finalVm := { st.vm with cu := 0, pc := oocPc k }
    if k ≤ 1 then
      .halt .outOfCompute finalVm
    else
      .haltSpan (k - 1) .outOfCompute finalVm
        (fun j => { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := oocPc j })
  else if c ≤ 1 then
    .cont nextSt
  else
    .contSpan (c - 1) nextSt
      (fun j => { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := oocPc j })

@[inline] def stepMacroFixed (st : PackedIrState) (cost : Nat) (nextSt : PackedIrState) :
    PackedStepOutcome :=
  stepMacroCond st cost (fun k => st.vm.pc + k) nextSt

/-- Step to a mid-macro fault occurring at 0-based slot index `slotIdx` (step `slotIdx + 1`),
    checking out-of-compute first and reporting exact `haltSpan` fuel truncation. -/
@[inline] def stepMacroFaultAt (st : PackedIrState) (slotIdx : Nat) (code : ExitCode)
    (faultVm : VmState) (memAt : Nat → GuestMem := fun _ => st.vm.mem) : PackedStepOutcome :=
  if st.vm.cu.toInt < ((slotIdx + 1 : Nat) : Int) then
    let k := st.vm.cu.toInt.toNat
    let oocVm := { st.vm with cu := 0, pc := st.vm.pc + k, mem := memAt k }
    if k ≤ 1 then
      .halt .outOfCompute oocVm
    else
      .haltSpan (k - 1) .outOfCompute oocVm
        (fun j => { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := st.vm.pc + j, mem := memAt j })
  else if slotIdx == 0 then
    .halt code faultVm
  else
    .haltSpan slotIdx code faultVm
      (fun j => { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := st.vm.pc + j, mem := memAt j })

/-- Cold fallback for `winStorePair64` when the cached window is absent, gapped, or narrower than `delta + 16`. -/
def stepWinStorePairCold (prog : PackedIrProg) (st : PackedIrState) (r1 r2 : UInt8)
    (nextPc : Nat) : PackedStepOutcome :=
  match prog.getSlot (st.vm.pc + 1) with
  | .fastWinStoreReg _ .b8 base _ origOff2 _ =>
    let addr1 := st.vm.getReg base + sextInt64 (origOff2.toInt - 8)
    let addr2 := st.vm.getReg base + sextInt64 origOff2.toInt
    match st.vm.mem.storeWithCfg prog.cfg .b8 addr1 (st.vm.getReg r1) with
    | none => .halt .accessViolation (storeFaultVm prog.cfg { st.vm with cu := st.vm.cu - 1 } .b8 addr1)
    | some mem1 =>
      if st.vm.cu.toInt < 2 then
        .halt .outOfCompute { st.vm with cu := 0, pc := st.vm.pc + 1, mem := mem1 }
      else
        match mem1.storeWithCfg prog.cfg .b8 addr2 (st.vm.getReg r2) with
        | none =>
          stepMacroFaultAt st 1 .accessViolation
            (storeFaultVm prog.cfg { st.vm with cu := st.vm.cu - 2, pc := st.vm.pc + 1, mem := mem1 } .b8 addr2)
            (fun _ => mem1)
        | some mem2 =>
          .contSpan 1 { st with vm := { st.vm with cu := st.vm.cu - 2, pc := nextPc, mem := mem2 } }
            (fun _ => { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1, mem := mem1 })
  | _ => .halt .accessViolation { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_STORE_AV }

/-- Step a single `.macroOp` covering all 19 `MacroKind`s under the locked shared operand ABI:
    - `rot64Imm`/`rot32Imm`: `(dst, src, 0, 0, rotLeftAmt, 0)`
    - `csel64`: `(dst, cmpLhs, trueReg, falseReg, condU8 | (isImmCmp<<8) | (cmpRhsReg<<16), cmpImmU32)`
    - `boolCset64`: `(dst, cmpLhs, cmpRhsReg, 0, condU8 | (isImmCmp<<8) | (invert<<16), cmpImmU32)`
    - `satSub64`/`uMin64`/`uMax64`: `(dst, lhs, rhs, 0, 0, 0)`
    - `zextShift64`/`sextShift64`: `(dst, src, 0, 0, widthBits_8_16_32, 0)`
    - `ubfx64`: `(dst, src, 0, 0, lsb, width)`
    - `shiftAdd64`: `(dst, base, idx, 0, shAmt, 0)`
    - `leaImm64`: `(dst, src, 0, 0, disp32_u32, 0)`
    - `u128Add`/`u128Sub`: `(loDst, hiDst, loSrc, hiSrc, 0, 0)`
    - `constUdiv64`/`constUdiv32`: `(dst, 0, 0, 0, isModU32, divisorU32)`
    - `pubkeyEqBranch`: `(winSlotA, winSlotB, isNe, 0, deltaA | (deltaB<<16), branchOffI16_sextU32)`
    - `winLoadPair64`: `(winSlot, dst1, dst2, 0, deltaU16, 0)`
    - `winStorePair64`: `(winSlot, src1, src2, 0, deltaU16, 0)` -/
def stepMacroOp (prog : PackedIrProg) (st : PackedIrState) (kind : MacroKind)
    (spanSlots cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32) : PackedStepOutcome :=
  let span := if spanSlots == 0 then 1 else spanSlots.toNat
  let ct := decodeMacroCu cuTaken
  let ca := decodeMacroCu cuAlt
  let nextPc := st.vm.pc + span
  match kind with
  | .rot64Imm =>
    let val := evalRotl64 (st.vm.getReg r1) arg0.toNat
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
    stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .rot32Imm =>
    let val := evalRotl32 (st.vm.getReg r1) arg0.toNat
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
    stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .csel64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
    let cmpRhsReg := ((arg0 >>> 16) &&& 0xFF).toUInt8
    let rhsVal := if isImmCmp then sext32To64 (Int32.ofUInt32 arg1) else st.vm.getReg cmpRhsReg
    let taken := evalJcc64 cond (st.vm.getReg r1) rhsVal
    let val := if taken then st.vm.getReg r2 else st.vm.getReg r3
    let cost := if taken then ct else ca
    let oocPc (k : Nat) : Nat := if span == 4 && taken then st.vm.pc + 3 else st.vm.pc + k
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost }
    stepMacroCond st cost oocPc ({ st with vm := vm' }.setReg r0 val nextPc)
  | .boolCset64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
    let invert := ((arg0 >>> 16) &&& 1) == 1
    let rhsVal := if isImmCmp then sext32To64 (Int32.ofUInt32 arg1) else st.vm.getReg r2
    let taken := evalJcc64 cond (st.vm.getReg r1) rhsVal
    let val : UInt64 := if taken != invert then 1 else 0
    let cost := if taken then ct else ca
    let oocPc (k : Nat) : Nat := if span == 4 && taken then st.vm.pc + 3 else st.vm.pc + k
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost }
    stepMacroCond st cost oocPc ({ st with vm := vm' }.setReg r0 val nextPc)
  | .satSub64 =>
    let a := st.vm.getReg r1
    let b := st.vm.getReg r2
    let ge := a ≥ b
    let val := evalSatSub64 a b
    let cost := if ge then ct else ca
    let oocPc (k : Nat) : Nat := if span == 4 && ct == 2 && ge then st.vm.pc + 3 else st.vm.pc + k
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost }
    stepMacroCond st cost oocPc ({ st with vm := vm' }.setReg r0 val nextPc)
  | .uMin64 =>
    let a := st.vm.getReg r1
    let b := st.vm.getReg r2
    let lt := a < b
    let val := if lt then a else b
    let cost := if lt then ct else ca
    let oocPc (k : Nat) : Nat := if span == 4 && lt then st.vm.pc + 3 else st.vm.pc + k
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost }
    stepMacroCond st cost oocPc ({ st with vm := vm' }.setReg r0 val nextPc)
  | .uMax64 =>
    let a := st.vm.getReg r1
    let b := st.vm.getReg r2
    let gt := a > b
    let val := if gt then a else b
    let cost := if gt then ct else ca
    let oocPc (k : Nat) : Nat := if span == 4 && gt then st.vm.pc + 3 else st.vm.pc + k
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost }
    stepMacroCond st cost oocPc ({ st with vm := vm' }.setReg r0 val nextPc)
  | .zextShift64 =>
    let x := st.vm.getReg r1
    let val := match arg0 with
      | 8  => x &&& 0xFF
      | 16 => x &&& 0xFFFF
      | _  => zext32 x
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
    stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .sextShift64 =>
    let x := st.vm.getReg r1
    let sh : UInt64 := UInt64.ofNat (64 - arg0.toNat)
    let val := arsh64 (x <<< sh) sh
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
    stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .ubfx64 =>
    let val := evalUbfx64 (st.vm.getReg r1) arg0.toNat arg1.toNat
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
    stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .shiftAdd64 =>
    let val := evalShiftAdd64 (st.vm.getReg r1) (st.vm.getReg r2) arg0.toNat
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
    stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .leaImm64 =>
    let val := st.vm.getReg r1 + sext32To64 (Int32.ofUInt32 arg0)
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
    stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .u128Add =>
    let aLo := st.vm.getReg r0
    let bLo := st.vm.getReg r2
    let newLo := aLo + bLo
    let noCarry := newLo ≥ bLo
    let newHi := st.vm.getReg r1 + st.vm.getReg r3 + (if noCarry then 0 else 1)
    let cost := if noCarry then ct else ca
    let isForm1 : Bool := match prog.getSlot (st.vm.pc + 1) with
      | .jcc64Reg _ _ _ _ => true
      | _ => false
    let oocPc (k : Nat) : Nat :=
      if isForm1 && noCarry && k == 2 then st.vm.pc + 3 else st.vm.pc + k
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost }
    stepMacroCond st cost oocPc ({ st with vm := vm' }.setReg2 r0 newLo r1 newHi nextPc)
  | .u128Sub =>
    let aLo := st.vm.getReg r0
    let bLo := st.vm.getReg r2
    let noBorrow : Bool := decide (aLo ≥ bLo)
    let newLo := aLo - bLo
    let newHi := st.vm.getReg r1 - st.vm.getReg r3 - (if noBorrow then 0 else 1)
    let cost := if noBorrow then ct else ca
    let isForm1 : Bool := match prog.getSlot (st.vm.pc + 1) with
      | .jcc64Reg _ _ _ _ => true
      | _ => false
    let oocPc (k : Nat) : Nat :=
      match noBorrow, isForm1 with
      | true, true  => if k == 2 then st.vm.pc + 3 else st.vm.pc + k
      | true, false => if k == 1 then st.vm.pc + 2 else if k == 2 then st.vm.pc + 3 else st.vm.pc + k
      | false, _    => st.vm.pc + k
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost }
    stepMacroCond st cost oocPc ({ st with vm := vm' }.setReg2 r0 newLo r1 newHi nextPc)
  | .constUdiv64 =>
    let isMod := (arg0 &&& 1) == 1
    let zextImm := ((arg0 >>> 1) &&& 1) == 1
    let d : UInt64 := if zextImm then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
    if d == 0 then
      .halt .divByZeroOrOverflow { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO }
    else
      let a := st.vm.getReg r0
      let val := if isMod then a % d else a / d
      let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
      stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .constUdiv32 =>
    let isMod := (arg0 &&& 1) == 1
    if arg1 == 0 then
      .halt .divByZeroOrOverflow { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_DIV_BY_ZERO }
    else
      let a32 := (st.vm.getReg r0).toUInt32
      let val := (if isMod then a32 % arg1 else a32 / arg1).toUInt64
      let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt ct }
      stepMacroFixed st ct ({ st with vm := vm' }.setReg r0 val nextPc)
  | .pubkeyEqBranch =>
    let deltaA := (arg0 &&& 0xFFFF).toNat
    let deltaB := (arg0 >>> 16).toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    let isNe := r2 != 0
    let targetPc := ((st.vm.pc : Int) + (span : Int) + off.toInt).toNat
    let winA? := if prog.cfg.enableStackFrameGaps then none else st.getWin r0
    let winB? := if prog.cfg.enableStackFrameGaps then none else st.getWin r1
    match winA?, winB? with
    | some lwA, some lwB =>
      if deltaA + 32 ≤ lwA.span && deltaB + 32 ≤ lwB.span then
        let regA := getRegion st.vm.mem lwA.region
        let regB := getRegion st.vm.mem lwB.region
        let a0 := readRegionBytes regA .b8 (lwA.hostOff + deltaA)
        let a1 := readRegionBytes regA .b8 (lwA.hostOff + deltaA + 8)
        let a2 := readRegionBytes regA .b8 (lwA.hostOff + deltaA + 16)
        let a3 := readRegionBytes regA .b8 (lwA.hostOff + deltaA + 24)
        let b0 := readRegionBytes regB .b8 (lwB.hostOff + deltaB)
        let b1 := readRegionBytes regB .b8 (lwB.hostOff + deltaB + 8)
        let b2 := readRegionBytes regB .b8 (lwB.hostOff + deltaB + 16)
        let b3 := readRegionBytes regB .b8 (lwB.hostOff + deltaB + 24)
        let allEq := (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
        let taken := if isNe then !allEq else allEq
        let cost := if taken then ct else ca
        let destPc := if taken then targetPc else nextPc
        let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost, pc := destPc }
        stepMacroCond st cost (fun k => st.vm.pc + k) (PackedIrState.clearWins vm')
      else
        .halt .accessViolation { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_LOAD_AV }
    | _, _ =>
      match prog.getSlot (st.vm.pc + 3), prog.getSlot (st.vm.pc + 1) with
      | .fastWinLoad _ .b8 _ baseA offA1 _, .fastWinLoad _ .b8 _ baseB offB0 _ =>
        let baseAddrA := st.vm.getReg baseA + sextInt64 (offA1.toInt - 8)
        let baseAddrB := st.vm.getReg baseB + sextInt64 offB0.toInt
        let loadWord (base : UInt64) (k : Nat) :=
          st.vm.mem.loadWithCfg prog.cfg .b8 (base + UInt64.ofNat (8 * k))
        let avAt (slotIdx : Nat) (addr : UInt64) :=
          stepMacroFaultAt st slotIdx .accessViolation
            (loadFaultVm prog.cfg
              { st.vm with cu := st.vm.cu - Int64.ofInt (slotIdx + 1 : Nat), pc := st.vm.pc + slotIdx } .b8 addr)
        match loadWord baseAddrA 0, loadWord baseAddrB 0,
              loadWord baseAddrA 1, loadWord baseAddrB 1,
              loadWord baseAddrA 2, loadWord baseAddrB 2,
              loadWord baseAddrA 3, loadWord baseAddrB 3 with
        | some a0, some b0, some a1, some b1, some a2, some b2, some a3, some b3 =>
          let allEq := (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
          let taken := if isNe then !allEq else allEq
          let cost := if taken then ct else ca
          let destPc := if taken then targetPc else nextPc
          let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost, pc := destPc }
          stepMacroCond st cost (fun k => st.vm.pc + k) (PackedIrState.clearWins vm')
        | none, _, _, _, _, _, _, _                      => avAt 0  baseAddrA
        | some _, none, _, _, _, _, _, _                 => avAt 1  baseAddrB
        | some _, some _, none, _, _, _, _, _            => avAt 3  (baseAddrA + 8)
        | some _, some _, some _, none, _, _, _, _       => avAt 4  (baseAddrB + 8)
        | some _, some _, some _, some _, none, _, _, _  => avAt 7  (baseAddrA + 16)
        | some _, some _, some _, some _, some _, none, _, _ => avAt 8  (baseAddrB + 16)
        | some _, some _, some _, some _, some _, some _, none, _ => avAt 11 (baseAddrA + 24)
        | some _, some _, some _, some _, some _, some _, some _, none => avAt 12 (baseAddrB + 24)
      | _, _ => .halt .accessViolation { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_LOAD_AV }
  | .winLoadPair64 =>
    let delta := arg0.toNat
    let win? := if prog.cfg.enableStackFrameGaps then none else st.getWin r0
    let (v1?, v2?, addr1, addr2) : Option UInt64 × Option UInt64 × UInt64 × UInt64 :=
      match win? with
      | some lw =>
        if delta + 16 ≤ lw.span then
          let rgn := getRegion st.vm.mem lw.region
          (some (readRegionBytes rgn .b8 (lw.hostOff + delta)),
           some (readRegionBytes rgn .b8 (lw.hostOff + delta + 8)), 0, 0)
        else
          match prog.getSlot (st.vm.pc + 1) with
          | .fastWinLoad _ .b8 _ base origOff2 _ =>
            let a1 := st.vm.getReg base + sextInt64 (origOff2.toInt - 8)
            let a2 := st.vm.getReg base + sextInt64 origOff2.toInt
            (st.vm.mem.loadWithCfg prog.cfg .b8 a1, st.vm.mem.loadWithCfg prog.cfg .b8 a2, a1, a2)
          | _ => (none, none, 0, 0)
      | none =>
        match prog.getSlot (st.vm.pc + 1) with
        | .fastWinLoad _ .b8 _ base origOff2 _ =>
          let a1 := st.vm.getReg base + sextInt64 (origOff2.toInt - 8)
          let a2 := st.vm.getReg base + sextInt64 origOff2.toInt
          (st.vm.mem.loadWithCfg prog.cfg .b8 a1, st.vm.mem.loadWithCfg prog.cfg .b8 a2, a1, a2)
        | _ => (none, none, 0, 0)
    match v1? with
    | none => .halt .accessViolation (loadFaultVm prog.cfg { st.vm with cu := st.vm.cu - 1 } .b8 addr1)
    | some v1 =>
      if st.vm.cu.toInt < 2 then
        .halt .outOfCompute { st.vm.setReg r1 v1 with cu := 0, pc := st.vm.pc + 1 }
      else
        match v2? with
        | none =>
          stepMacroFaultAt st 1 .accessViolation
            (loadFaultVm prog.cfg { st.vm.setReg r1 v1 with cu := st.vm.cu - 2, pc := st.vm.pc + 1 } .b8 addr2)
        | some v2 =>
          let vm' := { st.vm with cu := st.vm.cu - 2 }
          .contSpan 1 ({ st with vm := vm' }.setReg2 r1 v1 r2 v2 nextPc)
            (fun _ => { st.vm.setReg r1 v1 with cu := st.vm.cu - 1, pc := st.vm.pc + 1 })
  | .winStorePair64 =>
    let delta := arg0.toNat
    let win? := if prog.cfg.enableStackFrameGaps then none else st.getWin r0
    match win? with
    | some lw =>
      if lw.writable && delta + 16 ≤ lw.span then
        let mem1 := writeRegionBytes st.vm.mem lw.region (lw.hostOff + delta) .b8 (st.vm.getReg r1)
        if st.vm.cu.toInt < 2 then
          .halt .outOfCompute { st.vm with cu := 0, pc := st.vm.pc + 1, mem := mem1 }
        else
          let mem2 := writeRegionBytes mem1 lw.region (lw.hostOff + delta + 8) .b8 (st.vm.getReg r2)
          .contSpan 1 { st with vm := { st.vm with cu := st.vm.cu - 2, pc := nextPc, mem := mem2 } }
            (fun _ => { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1, mem := mem1 })
      else stepWinStorePairCold prog st r1 r2 nextPc
    | none => stepWinStorePairCold prog st r1 r2 nextPc

/-- Execute one decoded `IrOpView` at `st.vm.pc` (assuming `¬ st.vm.cu ≤ 0` and `st.vm.pc < prog.numSlots`). -/
def stepOpView (prog : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (st : PackedIrState) (coldNext : Bool := false) : PackedStepOutcome :=
  let vm1 := { st.vm with cu := st.vm.cu - 1 }
  let st1 : PackedIrState := { st with vm := vm1, coldMidBlock := coldNext }
  let nextPc := st.vm.pc + op.slotSpan
  let finCold (pc' : Nat) : Bool := coldNext && !prog.isLeader pc'
  match op with
  | .empty => .halt .invalidCallTarget { vm1 with faultKind := FAULT_UNSUPPORTED_INSN }
  | .alu64Imm aop dst imm =>
    let b := sext32To64 imm
    match evalAlu64 prog.version aop true (vm1.getReg dst) b with
    | none   => .halt .divByZeroOrOverflow { vm1 with faultKind := divFaultKind64 aop (vm1.getReg dst) b }
    | some v => .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst v nextPc)
  | .alu64Reg aop dst src =>
    match evalAlu64 prog.version aop false (vm1.getReg dst) (vm1.getReg src) with
    | none   => .halt .divByZeroOrOverflow { vm1 with faultKind := divFaultKind64 aop (vm1.getReg dst) (vm1.getReg src) }
    | some v => .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst v nextPc)
  | .alu32Imm aop dst imm =>
    let b := sext32To64 imm
    match evalAlu32 prog.version aop true (vm1.getReg dst) b with
    | none   => .halt .divByZeroOrOverflow { vm1 with faultKind := divFaultKind32 aop (vm1.getReg dst) b }
    | some v => .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst v nextPc)
  | .alu32Reg aop dst src =>
    match evalAlu32 prog.version aop false (vm1.getReg dst) (vm1.getReg src) with
    | none   => .halt .divByZeroOrOverflow { vm1 with faultKind := divFaultKind32 aop (vm1.getReg dst) (vm1.getReg src) }
    | some v => .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst v nextPc)
  | .endian k dst =>
    .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst (evalEndian k (vm1.getReg dst)) nextPc)
  | .lddw dst imm64 =>
    .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst imm64 nextPc)
  | .ldx w dst src off =>
    let addr := vm1.getReg src + sextInt64 off.toInt
    match vm1.mem.loadWithCfg prog.cfg w addr with
    | none   => .halt .accessViolation (loadFaultVm prog.cfg vm1 w addr)
    | some v => .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst v nextPc)
  | .stx w dst src off =>
    let addr := vm1.getReg dst + sextInt64 off.toInt
    match vm1.mem.storeWithCfg prog.cfg w addr (vm1.getReg src) with
    | none      => .halt .accessViolation (storeFaultVm prog.cfg vm1 w addr)
    | some mem' => .cont { st1 with vm := { vm1 with mem := mem', pc := nextPc }, coldMidBlock := finCold nextPc }
  | .stImm w dst off imm =>
    let addr := vm1.getReg dst + sextInt64 off.toInt
    match vm1.mem.storeWithCfg prog.cfg w addr (sext32To64 imm) with
    | none      => .halt .accessViolation (storeFaultVm prog.cfg vm1 w addr)
    | some mem' => .cont { st1 with vm := { vm1 with mem := mem', pc := nextPc }, coldMidBlock := finCold nextPc }
  | .ja off =>
    let tgt := jumpTargetPc st.vm.pc off
    .cont (PackedIrState.clearWins { vm1 with pc := tgt } (finCold tgt))
  | .jcc64Imm cond dst off imm =>
    let tgt := if evalJcc64 cond (vm1.getReg dst) (sext32To64 imm) then jumpTargetPc st.vm.pc off else nextPc
    .cont (PackedIrState.clearWins { vm1 with pc := tgt } (finCold tgt))
  | .jcc64Reg cond dst src off =>
    let tgt := if evalJcc64 cond (vm1.getReg dst) (vm1.getReg src) then jumpTargetPc st.vm.pc off else nextPc
    .cont (PackedIrState.clearWins { vm1 with pc := tgt } (finCold tgt))
  | .jcc32Imm cond dst off imm =>
    let tgt := if evalJcc32 cond (vm1.getReg dst) (sext32To64 imm) then jumpTargetPc st.vm.pc off else nextPc
    .cont (PackedIrState.clearWins { vm1 with pc := tgt } (finCold tgt))
  | .jcc32Reg cond dst src off =>
    let tgt := if evalJcc32 cond (vm1.getReg dst) (vm1.getReg src) then jumpTargetPc st.vm.pc off else nextPc
    .cont (PackedIrState.clearWins { vm1 with pc := tgt } (finCold tgt))
  | .callImm tgtU32 =>
    let tgt := tgtU32.toNat
    if tgt ≥ prog.numSlots || prog.getSlot tgt == .empty then
      .halt .invalidCallTarget { vm1 with faultKind := FAULT_UNSUPPORTED_INSN }
    else if vm1.frames.size + 1 ≥ prog.cfg.maxCallDepth then
      .halt .callDepthExceeded vm1
    else
      let frame : CallFrame := {
        savedR6 := vm1.getReg 6, savedR7 := vm1.getReg 7, savedR8 := vm1.getReg 8,
        savedR9 := vm1.getReg 9, savedR10 := vm1.getReg 10, returnPc := nextPc
      }
      let bump := callFrameBump prog.version prog.cfg
      let vm' := { vm1.setReg 10 (vm1.getReg 10 + bump) with frames := vm1.frames.push frame, pc := tgt }
      .cont (PackedIrState.clearWins vm' (finCold tgt))
  | .callSyscall hash =>
    match sys hash { vm1 with pc := nextPc } with
    | .cont vm'   => .cont (PackedIrState.clearWins vm' (finCold vm'.pc))
    | .halt c vm' => .halt c { vm' with pc := st.vm.pc }
  | .callReg r =>
    if vm1.frames.size + 1 ≥ prog.cfg.maxCallDepth then
      .halt .callDepthExceeded vm1
    else
      let vaddr := vm1.getReg r
      if vaddr < prog.cfg.textVaddr then .halt .invalidCallTarget vm1
      else
        let tgt := (vaddr - prog.cfg.textVaddr).toNat / 8
        if tgt ≥ prog.numSlots then
          .halt .invalidCallTarget vm1
        else
          let frame : CallFrame := {
            savedR6 := vm1.getReg 6, savedR7 := vm1.getReg 7, savedR8 := vm1.getReg 8,
            savedR9 := vm1.getReg 9, savedR10 := vm1.getReg 10, returnPc := nextPc
          }
          let bump := callFrameBump prog.version prog.cfg
          let vm' := { vm1.setReg 10 (vm1.getReg 10 + bump) with frames := vm1.frames.push frame, pc := tgt }
          .cont (PackedIrState.clearWins vm' (!prog.isLeader tgt))
  | .exit =>
    if vm1.frames.size > 0 then
      let frame := vm1.frames.back!
      let vm' := vm1.setReg 6 frame.savedR6
        |>.setReg 7 frame.savedR7
        |>.setReg 8 frame.savedR8
        |>.setReg 9 frame.savedR9
        |>.setReg 10 frame.savedR10
      .cont (PackedIrState.clearWins { vm' with frames := vm1.frames.pop, pc := frame.returnPc }
        (finCold frame.returnPc))
    else
      .halt .ok vm1
  | .nop cuCost =>
    let c := Nat.max 1 cuCost.toNat
    stepMacroFixed st c { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt c, pc := nextPc },
                                  coldMidBlock := finCold nextPc }
  | .frameBump delta =>
    .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg 10 (vm1.getReg 10 + sext32To64 delta) nextPc)
  | .fastFrameLoad w dst off =>
    let addr := vm1.getReg 10 + sextInt64 off.toInt
    match vm1.mem.loadWithCfg prog.cfg w addr with
    | none   => .halt .accessViolation (loadFaultVm prog.cfg vm1 w addr)
    | some v => .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst v nextPc)
  | .fastFrameStoreReg w src off =>
    let addr := vm1.getReg 10 + sextInt64 off.toInt
    match vm1.mem.storeWithCfg prog.cfg w addr (vm1.getReg src) with
    | none      => .halt .accessViolation (storeFaultVm prog.cfg vm1 w addr)
    | some mem' => .cont { st1 with vm := { vm1 with mem := mem', pc := nextPc }, coldMidBlock := finCold nextPc }
  | .fastFrameStoreImm w off imm =>
    let addr := vm1.getReg 10 + sextInt64 off.toInt
    match vm1.mem.storeWithCfg prog.cfg w addr (sext32To64 imm) with
    | none      => .halt .accessViolation (storeFaultVm prog.cfg vm1 w addr)
    | some mem' => .cont { st1 with vm := { vm1 with mem := mem', pc := nextPc }, coldMidBlock := finCold nextPc }
  | .checkedWindow ws wr base minOff span =>
    let lw? := if prog.cfg.enableStackFrameGaps then none
               else checkWindow vm1.mem base (vm1.getReg base) minOff.toInt span.toNat wr
    let st2 : PackedIrState := { st1 with vm := { vm1 with pc := nextPc }, coldMidBlock := finCold nextPc }
    .cont (st2.setWin ws lw?)
  | .fastWinLoad ws w dst base origOff delta =>
    let addr := vm1.getReg base + sextInt64 origOff.toInt
    let res? := if prog.cfg.enableStackFrameGaps then vm1.mem.loadWithCfg prog.cfg w addr
                else execFastWinLoad vm1 (st.getWin ws) w base origOff delta
    match res? with
    | none   => .halt .accessViolation (loadFaultVm prog.cfg vm1 w addr)
    | some v => .cont ({ st1 with coldMidBlock := finCold nextPc }.setReg dst v nextPc)
  | .fastWinStoreReg ws w base src origOff delta =>
    let addr := vm1.getReg base + sextInt64 origOff.toInt
    let res? := if prog.cfg.enableStackFrameGaps then vm1.mem.storeWithCfg prog.cfg w addr (vm1.getReg src)
                else execFastWinStore vm1 (st.getWin ws) w base origOff delta (vm1.getReg src)
    match res? with
    | none      => .halt .accessViolation (storeFaultVm prog.cfg vm1 w addr)
    | some mem' => .cont { st1 with vm := { vm1 with mem := mem', pc := nextPc }, coldMidBlock := finCold nextPc }
  | .fastWinStoreImm ws w base origOff delta imm =>
    let addr := vm1.getReg base + sextInt64 origOff.toInt
    let res? := if prog.cfg.enableStackFrameGaps then vm1.mem.storeWithCfg prog.cfg w addr (sext32To64 imm)
                else execFastWinStore vm1 (st.getWin ws) w base origOff delta (sext32To64 imm)
    match res? with
    | none      => .halt .accessViolation (storeFaultVm prog.cfg vm1 w addr)
    | some mem' => .cont { st1 with vm := { vm1 with mem := mem', pc := nextPc }, coldMidBlock := finCold nextPc }
  | .fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm =>
    let a := vm1.getReg dst
    let b := if isImm then sext32To64 aluImm else vm1.getReg src
    let res? := if is32 then evalAlu32 prog.version aluOp isImm a b
                else evalAlu64 prog.version aluOp isImm a b
    match res? with
    | none =>
      let fk := if is32 then divFaultKind32 aluOp a b else divFaultKind64 aluOp a b
      .halt .divByZeroOrOverflow { vm1 with faultKind := fk }
    | some v =>
      if vm1.cu ≤ 0 then
        .halt .outOfCompute { vm1 with pc := st.vm.pc + 1 }
      else
        let cmpB := sext32To64 cmpImm
        let taken := if is32 then evalJcc32 cond v cmpB else evalJcc64 cond v cmpB
        let tgt := if taken then jumpTargetPc (st.vm.pc + 1) brOff else nextPc
        .contSpan 1 (PackedIrState.clearWins { vm1 with cu := vm1.cu - 1, pc := tgt })
          (fun _ => { vm1 with pc := st.vm.pc + 1 })
  | .macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    stepMacroOp prog st kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1

/-- Single-step operational semantics of `PackedIrProg` covering all 30 `IrOpView` tags,
    all 19 `MacroKind`s, and cold mid-block `callx` landings via `rawText`. -/
def stepPackedIr (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) : PackedStepOutcome :=
  if st.vm.cu ≤ 0 then
    .halt .outOfCompute st.vm
  else if st.vm.pc ≥ prog.numSlots then
    .halt .executionOverrun { st.vm with cu := st.vm.cu - 1 }
  else if st.coldMidBlock && !prog.isLeader st.vm.pc then
    if prog.getSlot st.vm.pc == .empty then
      .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }
    else
      match decodeAtWithMode prog.version prog.rawText st.vm.pc prog.version.staticSyscalls with
      | .ok insn   => stepOpView prog sys (IrOpView.ofInsn insn) st true
      | .error _   => .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }
  else
    stepOpView prog sys (prog.getSlot st.vm.pc) { st with coldMidBlock := false } false

/-- Authoritative `PackedSemantics` instance shared across optimizer passes and target backends. -/
def packedSemantics : PackedSemantics where
  step := stepPackedIr

/-! ## 3. Core `stepPackedIr` Properties (`cu ≤ 0` & `PackedIrStateValid`) -/

theorem stepPackedIr_cu_le_zero (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hle : st.vm.cu ≤ 0) :
    stepPackedIr prog sys st = .halt .outOfCompute st.vm := by
  unfold stepPackedIr; simp [hle]

theorem runState_cu_le_zero (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hle : st.vm.cu ≤ 0) (fuel : Nat) :
    packedSemantics.runState prog sys (fuel + 1) st = .halt .outOfCompute st.vm := by
  simp [PackedSemantics.runState, packedSemantics, stepPackedIr_cu_le_zero prog sys st hle]

private theorem int64_sub_pos_not_le_zero (cu : Int64) (k c : Nat)
    (hge : ¬ cu.toInt < (c : Int)) (hk1 : 1 ≤ k) (hk2 : k ≤ c - 1) :
    ¬ (cu - Int64.ofInt (k : Int)) ≤ 0 := by
  have hc_lt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  have htoInt : (cu - Int64.ofInt (k : Int)).toInt = cu.toInt - (k : Int) := by
    change (cu.toBitVec - BitVec.ofInt 64 (k : Int)).toInt = cu.toInt - (k : Int)
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_toInt (x := cu.toBitVec),
        ← BitVec.ofInt_neg, ← BitVec.ofInt_add, BitVec.toInt_ofInt, Int.bmod_def]
    have hdiv : ((2 ^ 64 : Nat) + 1 : Int) / 2 = 2 ^ 63 := by decide
    have hcv : cu.toBitVec.toInt = cu.toInt := rfl
    rw [hdiv, hcv]
    have hnonneg : 0 ≤ cu.toInt + -(k : Int) := by omega
    have hm : (cu.toInt + -(k : Int)) % (2 ^ 64 : Nat) = cu.toInt + -(k : Int) :=
      Int.emod_eq_of_lt hnonneg (by omega)
    rw [hm]; simp; omega
  intro hle
  have hleInt : (cu - Int64.ofInt (k : Int)).toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
  omega

private abbrev StepValidProp (out : PackedStepOutcome) (st' : PackedIrState) : Prop :=
  (out = .cont st' → PackedIrStateValid st') ∧
  (∀ extra shortVm, out = .contSpan extra st' shortVm →
    PackedIrStateValid st' ∧ ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0) ∧
  (∀ extra code vm' shortVm, out = .haltSpan extra code vm' shortVm →
    ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0)

private theorem halt_valid {code : ExitCode} {vm' : VmState} {st' : PackedIrState} :
    StepValidProp (.halt code vm') st' :=
  ⟨(fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩

private theorem cont_valid {nextSt st' : PackedIrState} (hvNext : PackedIrStateValid nextSt) :
    StepValidProp (.cont nextSt) st' :=
  ⟨(fun h => by injection h with h; subst h; exact hvNext),
   (fun _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩

private theorem stepMacroCond_valid {st st' nextSt : PackedIrState} {cost : Nat}
    {oocPc : Nat → Nat} (hvNext : PackedIrStateValid nextSt) :
    StepValidProp (stepMacroCond st cost oocPc nextSt) st' := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; dsimp only [stepMacroCond] at h
    split at h; · split at h <;> cases h
    split at h; · injection h with h; subst h; exact hvNext
    cases h
  · intro extra shortVm h; dsimp only [stepMacroCond] at h
    split at h; · split at h <;> cases h
    rename_i hge
    split at h; · cases h
    injection h with he hst hs; subst he; subst hst; subst hs
    exact ⟨hvNext, fun k hk1 hk2 => int64_sub_pos_not_le_zero st.vm.cu k (Nat.max 1 cost) hge hk1 hk2⟩
  · intro extra code vm' shortVm h; dsimp only [stepMacroCond] at h
    split at h
    · split at h; · cases h
      rename_i hkgt
      injection h with he hc hvm hs; subst he; subst hc; subst hvm; subst hs
      intro j hj1 hj2
      have hge : ¬ st.vm.cu.toInt < (st.vm.cu.toInt.toNat : Int) := by omega
      exact int64_sub_pos_not_le_zero st.vm.cu j st.vm.cu.toInt.toNat hge hj1 hj2
    · split at h <;> cases h

private theorem stepMacroFaultAt_valid {st st' : PackedIrState} {slotIdx : Nat} {code : ExitCode}
    {faultVm : VmState} {memAt : Nat → GuestMem} :
    StepValidProp (stepMacroFaultAt st slotIdx code faultVm memAt) st' := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; dsimp only [stepMacroFaultAt] at h
    split at h; · split at h <;> cases h
    split at h <;> cases h
  · intro extra shortVm h; dsimp only [stepMacroFaultAt] at h
    split at h; · split at h <;> cases h
    split at h <;> cases h
  · intro extra c vm' shortVm h; dsimp only [stepMacroFaultAt] at h
    split at h
    · split at h; · cases h
      rename_i hkgt
      injection h with he hc hvm hs; subst he; subst hc; subst hvm; subst hs
      intro j hj1 hj2
      have hge : ¬ st.vm.cu.toInt < (st.vm.cu.toInt.toNat : Int) := by omega
      exact int64_sub_pos_not_le_zero st.vm.cu j st.vm.cu.toInt.toNat hge hj1 hj2
    · rename_i hge
      split at h; · cases h
      injection h with he hc hvm hs; subst he; subst hc; subst hvm; subst hs
      intro j hj1 hj2
      exact int64_sub_pos_not_le_zero st.vm.cu j (slotIdx + 1) hge hj1 (by omega)

private theorem stepWinStorePairCold_valid (prog : PackedIrProg) {st st' : PackedIrState}
    (hv : PackedIrStateValid st) (r1 r2 : UInt8) (nextPc : Nat) :
    StepValidProp (stepWinStorePairCold prog st r1 r2 nextPc) st' := by
  unfold stepWinStorePairCold
  cases prog.getSlot (st.vm.pc + 1) with
  | fastWinStoreReg ws w base src origOff2 delta =>
    cases w with
    | b8 =>
      dsimp only
      cases hm1 : st.vm.mem.storeWithCfg prog.cfg .b8 (st.vm.getReg base + sextInt64 (origOff2.toInt - 8)) (st.vm.getReg r1) with
      | none => exact halt_valid
      | some mem1 =>
        dsimp only
        split
        · exact halt_valid
        · rename_i hge
          cases hm2 : mem1.storeWithCfg prog.cfg .b8 (st.vm.getReg base + sextInt64 origOff2.toInt) (st.vm.getReg r2) with
          | none => exact stepMacroFaultAt_valid
          | some mem2 =>
            refine ⟨(fun h => by cases h), (fun extra shortVm h => ?_), (fun _ _ _ _ h => by cases h)⟩
            injection h with he hst hs; subst he; subst hst; subst hs
            have hlay := memLayoutEq_trans (memLayoutEq_guestMem_storeWithCfg hm1) (memLayoutEq_guestMem_storeWithCfg hm2)
            exact ⟨PackedIrState.valid_of_vm_update hv rfl hlay,
                   fun k hk1 hk2 => int64_sub_pos_not_le_zero st.vm.cu 1 2 hge (by omega) (by omega)⟩
    | b1 | b2 | b4 => exact halt_valid
  | _ => exact halt_valid

private theorem stepMacroOp_preserves_valid (prog : PackedIrProg) {st st' : PackedIrState}
    (hv : PackedIrStateValid st) (kind : MacroKind) (spanSlots cuTaken cuAlt r0 r1 r2 r3 : UInt8)
    (arg0 arg1 : UInt32) :
    StepValidProp (stepMacroOp prog st kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1) st' := by
  have hvmUp : ∀ c, PackedIrStateValid { st with vm := { st.vm with cu := st.vm.cu - c } } :=
    fun _ => PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_refl st.vm.mem)
  cases kind with
  | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
    unfold stepMacroOp stepMacroFixed; dsimp only
    exact stepMacroCond_valid (PackedIrState.valid_setReg (hvmUp _) _ _ _)
  | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
    unfold stepMacroOp; dsimp only
    exact stepMacroCond_valid (PackedIrState.valid_setReg (hvmUp _) _ _ _)
  | u128Add | u128Sub =>
    unfold stepMacroOp; dsimp only
    exact stepMacroCond_valid (PackedIrState.valid_setReg2 (hvmUp _) _ _ _ _ _)
  | constUdiv64 =>
    unfold stepMacroOp stepMacroFixed; dsimp only
    by_cases hz : ((if ((arg0 >>> 1) &&& 1) == 1 then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)) == 0) = true
    · simp only [hz, ↓reduceIte]; exact halt_valid
    · simp only [hz]; exact stepMacroCond_valid (PackedIrState.valid_setReg (hvmUp _) _ _ _)
  | constUdiv32 =>
    unfold stepMacroOp stepMacroFixed; dsimp only
    split
    · exact halt_valid
    · exact stepMacroCond_valid (PackedIrState.valid_setReg (hvmUp _) _ _ _)
  | pubkeyEqBranch =>
    unfold stepMacroOp; dsimp only
    cases (if prog.cfg.enableStackFrameGaps = true then none else st.getWin r0) <;>
    cases (if prog.cfg.enableStackFrameGaps = true then none else st.getWin r1) <;>
    dsimp only
    all_goals first
      | (split
         · exact stepMacroCond_valid (PackedIrState.valid_clearWins _)
         · exact halt_valid)
      | (split
         · split
           · exact stepMacroCond_valid (PackedIrState.valid_clearWins _)
           all_goals exact stepMacroFaultAt_valid
         · exact halt_valid)
  | winLoadPair64 =>
    unfold stepMacroOp; dsimp only
    split
    · exact halt_valid
    · split
      · exact halt_valid
      · rename_i hge
        split
        · exact stepMacroFaultAt_valid
        · refine ⟨(fun h => by cases h), (fun extra shortVm h => ?_), (fun _ _ _ _ h => by cases h)⟩
          injection h with he hst hs; subst he; subst hst; subst hs
          refine ⟨PackedIrState.valid_setReg2 (hvmUp _) _ _ _ _ _, fun k hk1 hk2 => ?_⟩
          exact int64_sub_pos_not_le_zero st.vm.cu 1 2 hge (by omega) (by omega)
  | winStorePair64 =>
    unfold stepMacroOp; dsimp only
    cases (if prog.cfg.enableStackFrameGaps = true then none else st.getWin r0) with
    | none => exact stepWinStorePairCold_valid prog hv r1 r2 _
    | some lw =>
      dsimp only
      split
      · split
        · exact halt_valid
        · rename_i hge
          refine ⟨(fun h => by cases h), (fun extra shortVm h => ?_), (fun _ _ _ _ h => by cases h)⟩
          injection h with he hst hs; subst he; subst hst; subst hs
          have hlay := memLayoutEq_trans
            (memLayoutEq_writeRegionBytes st.vm.mem lw.region (lw.hostOff + arg0.toNat) .b8 (st.vm.getReg r1))
            (memLayoutEq_writeRegionBytes (writeRegionBytes st.vm.mem lw.region (lw.hostOff + arg0.toNat) .b8 (st.vm.getReg r1))
              lw.region (lw.hostOff + arg0.toNat + 8) .b8 (st.vm.getReg r2))
          exact ⟨PackedIrState.valid_of_vm_update hv rfl hlay,
                 fun k hk1 hk2 => int64_sub_pos_not_le_zero st.vm.cu 1 2 hge (by omega) (by omega)⟩
      · exact stepWinStorePairCold_valid prog hv r1 r2 _

private theorem stepOpView_preserves_valid (prog : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) {st st' : PackedIrState} (coldNext : Bool)
    (hv : PackedIrStateValid st) :
    StepValidProp (stepOpView prog sys op st coldNext) st' := by
  have hv1 : ∀ c, PackedIrStateValid { st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := c } :=
    fun _ => PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_refl st.vm.mem)
  cases op with
  | empty => exact halt_valid
  | alu64Imm aop dst imm | alu64Reg aop dst src | alu32Imm aop dst imm | alu32Reg aop dst src =>
    unfold stepOpView; dsimp only
    split
    · exact halt_valid
    · exact cont_valid (PackedIrState.valid_setReg (hv1 _) _ _ _)
  | endian k dst | lddw dst imm64 | frameBump delta =>
    unfold stepOpView; dsimp only
    exact cont_valid (PackedIrState.valid_setReg (hv1 _) _ _ _)
  | ldx w dst src off | fastFrameLoad w dst off | fastWinLoad ws w dst base origOff delta =>
    unfold stepOpView; dsimp only
    split
    · exact halt_valid
    · exact cont_valid (PackedIrState.valid_setReg (hv1 _) _ _ _)
  | stx w dst src off | stImm w dst off imm | fastFrameStoreReg w src off | fastFrameStoreImm w off imm =>
    unfold stepOpView; dsimp only
    split
    · exact halt_valid
    · rename_i mem' hm
      exact cont_valid (PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_guestMem_storeWithCfg hm))
  | fastWinStoreReg ws w base src origOff delta | fastWinStoreImm ws w base origOff delta imm =>
    unfold stepOpView; dsimp only
    by_cases hgap : prog.cfg.enableStackFrameGaps = true
    · simp only [hgap, ↓reduceIte]
      split
      · exact halt_valid
      · rename_i mem' hm
        exact cont_valid (PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_guestMem_storeWithCfg hm))
    · simp only [hgap, Bool.false_eq_true, ↓reduceIte]
      cases hm : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base origOff delta _ with
      | none => exact halt_valid
      | some mem' =>
        have hvw : ∀ lw, st.getWin ws = some lw → WinValid { st.vm with cu := st.vm.cu - 1 } lw := by
          intro lw hlw
          have hv0 : WinValid st.vm lw := by
            dsimp only [PackedIrState.getWin] at hlw; split at hlw
            · exact hv.1 lw hlw
            · exact hv.2 lw hlw
          exact winValid_of_memLayoutEq hv0 rfl (memLayoutEq_refl st.vm.mem)
        rw [execFastWinStore_eq_store _ _ hvw] at hm
        exact cont_valid (PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_guestMem_store hm))
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    unfold stepOpView; dsimp only
    exact cont_valid (PackedIrState.valid_clearWins _ _)
  | callImm _ =>
    unfold stepOpView; dsimp only
    split; · exact halt_valid
    split; · exact halt_valid
    exact cont_valid (PackedIrState.valid_clearWins _ _)
  | exit =>
    unfold stepOpView; dsimp only
    split
    · exact cont_valid (PackedIrState.valid_clearWins _ _)
    · exact halt_valid
  | callSyscall _ =>
    unfold stepOpView; dsimp only
    split
    · exact cont_valid (PackedIrState.valid_clearWins _ _)
    · exact halt_valid
  | callReg _ =>
    unfold stepOpView; dsimp only
    split; · exact halt_valid
    split; · exact halt_valid
    split; · exact halt_valid
    exact cont_valid (PackedIrState.valid_clearWins _ _)
  | nop cuCost =>
    unfold stepOpView stepMacroFixed; dsimp only
    exact stepMacroCond_valid (PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_refl st.vm.mem))
  | checkedWindow ws wr base minOff span =>
    unfold stepOpView; dsimp only
    have hv2 : PackedIrStateValid { st with vm := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 },
                                            coldMidBlock := coldNext && !prog.isLeader (st.vm.pc + 1) } :=
      PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_refl st.vm.mem)
    exact cont_valid (PackedIrState.valid_setWin hv2 ws _ (fun lw hcw => by
      split at hcw
      · cases hcw
      · exact checkWindow_valid { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } base minOff.toInt span.toNat wr lw hcw))
  | fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm =>
    unfold stepOpView; dsimp only
    split
    · exact halt_valid
    · split
      · exact halt_valid
      · rename_i hcu1
        refine ⟨(fun h => by cases h), (fun extra shortVm h => ?_), (fun _ _ _ _ h => by cases h)⟩
        injection h with he hst hs; subst he; subst hst; subst hs
        exact ⟨PackedIrState.valid_clearWins _, fun _ _ _ => hcu1⟩
  | macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    unfold stepOpView; dsimp only
    exact stepMacroOp_preserves_valid prog hv kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1

/-- Universal validity preservation of `stepPackedIr` (plugs directly into `PackedSegmentSimSpec.step_valid`). -/
theorem stepPackedIr_preserves_valid (prog : PackedIrProg) (sys : SyscallHandler)
    {st st' : PackedIrState} (hv : PackedIrStateValid st) :
    (stepPackedIr prog sys st = .cont st' → PackedIrStateValid st') ∧
    (∀ extra shortVm, stepPackedIr prog sys st = .contSpan extra st' shortVm →
      PackedIrStateValid st' ∧ ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0) ∧
    (∀ extra code vm' shortVm, stepPackedIr prog sys st = .haltSpan extra code vm' shortVm →
      ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0) := by
  unfold stepPackedIr; dsimp only
  split; · exact halt_valid
  split; · exact halt_valid
  split
  · split; · exact halt_valid
    split
    · exact stepOpView_preserves_valid prog sys _ true hv
    · exact halt_valid
  · exact stepOpView_preserves_valid prog sys _ false
      (PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_refl st.vm.mem))

/-! ## 4. Generic Relational Simulation Lifter (Zero Per-Pass Fuel Induction) -/

/-- Observable equality of two `VmState`s at fuel exhaustion (`pc`, `cu`, `frames`, `mem`). -/
def VmObsEq (v1 v2 : VmState) : Prop :=
  v1.pc = v2.pc ∧ v1.cu = v2.cu ∧ v1.frames = v2.frames ∧ v1.mem = v2.mem

/-- Single-step / multi-step (`contSpan`/`haltSpan`) relational simulation diagram for
    `VerifiedPackedPass` proofs: eliminates all per-pass fuel induction boilerplate! -/
def PackedStepSim (p2 p1 : PackedIrProg) (sys : SyscallHandler)
    (R : PackedIrState → PackedIrState → Prop) (s2 s1 : PackedIrState) : Prop :=
  match stepPackedIr p2 sys s2 with
  | .halt c2 vm2 =>
    ∀ n, OutcomeObsEq (.halt c2 vm2) (packedSemantics.runState p1 sys (n + 1) s1)
  | .haltSpan extra c2 vm2 shortVm =>
    ∀ n,
      if extra ≤ n then
        OutcomeObsEq (.halt c2 vm2) (packedSemantics.runState p1 sys (n + 1) s1)
      else
        OutcomeObsEq (.halt .outOfCompute (shortVm (n + 1)))
          (packedSemantics.runState p1 sys (n + 1) s1)
  | .cont s2' =>
    ∃ s1', stepPackedIr p1 sys s1 = .cont s1' ∧ R s2' s1'
  | .contSpan extra s2' shortVm =>
    ∀ n,
      if extra ≤ n then
        ∃ s1', R s2' s1' ∧
          packedSemantics.runState p1 sys (n + 1) s1 =
            packedSemantics.runState p1 sys (n - extra) s1'
      else
        OutcomeObsEq (.halt .outOfCompute (shortVm (n + 1)))
          (packedSemantics.runState p1 sys (n + 1) s1)

private theorem packedRunState_succ (p : PackedIrProg) (sys : SyscallHandler) (n : Nat)
    (st : PackedIrState) :
    packedSemantics.runState p sys (n + 1) st =
      match stepPackedIr p sys st with
      | .halt c vm' => .halt c vm'
      | .cont st' => packedSemantics.runState p sys n st'
      | .contSpan extra st' sv =>
        if extra ≤ n then packedSemantics.runState p sys (n - extra) st'
        else .halt .outOfCompute (sv (n + 1))
      | .haltSpan extra c vm' sv =>
        if extra ≤ n then .halt c vm' else .halt .outOfCompute (sv (n + 1)) := by
  rw [PackedSemantics.runState]; rfl

/-- Lock-step 1-to-1 helper for non-fusing passes (`affineOriginsPass`, `spillForwardPass`,
    `frameAndWindowRcePass`) and untouched slots in fusion passes. -/
theorem packedStepSim_of_lockstep {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop} {s2 s1 : PackedIrState}
    (h1 : match stepPackedIr p2 sys s2, stepPackedIr p1 sys s1 with
          | .halt c2 vm2, .halt c1 vm1 => OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1)
          | .haltSpan e2 c2 vm2 sv2, .haltSpan e1 c1 vm1 sv1 =>
            e2 = e1 ∧ OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1) ∧
            ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
          | .cont s2', .cont s1' => R s2' s1'
          | .contSpan e2 s2' sv2, .contSpan e1 s1' sv1 =>
            e2 = e1 ∧ R s2' s1' ∧
            ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
          | _, _ => False) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  unfold PackedStepSim
  cases hs2 : stepPackedIr p2 sys s2 with
  | cont s2' =>
    cases hs1 : stepPackedIr p1 sys s1 with
    | cont s1' => rw [hs2, hs1] at h1; dsimp only at h1; exact ⟨s1', rfl, h1⟩
    | _ => rw [hs2, hs1] at h1; exact False.elim h1
  | contSpan e2 s2' sv2 =>
    cases hs1 : stepPackedIr p1 sys s1 with
    | contSpan e1 s1' sv1 =>
      rw [hs2, hs1] at h1; dsimp only at h1
      obtain ⟨he, hR, hsv⟩ := h1; subst he
      intro n; split
      · rename_i hle
        exact ⟨s1', hR, by rw [packedRunState_succ, hs1]; simp only [hle, ↓reduceIte]⟩
      · rename_i hlt
        rw [packedRunState_succ, hs1]; simp only [hlt, ↓reduceIte]
        exact hsv (n + 1) (by omega) (by omega)
    | _ => rw [hs2, hs1] at h1; exact False.elim h1
  | halt c2 vm2 =>
    cases hs1 : stepPackedIr p1 sys s1 with
    | halt c1 vm1 =>
      rw [hs2, hs1] at h1; dsimp only at h1
      intro n; rw [packedRunState_succ, hs1]; exact h1
    | _ => rw [hs2, hs1] at h1; exact False.elim h1
  | haltSpan e2 c2 vm2 sv2 =>
    cases hs1 : stepPackedIr p1 sys s1 with
    | haltSpan e1 c1 vm1 sv1 =>
      rw [hs2, hs1] at h1; dsimp only at h1
      obtain ⟨he, hh, hsv⟩ := h1; subst he
      intro n; split
      · rename_i hle
        rw [packedRunState_succ, hs1]; simp only [hle, ↓reduceIte]; exact hh
      · rename_i hlt
        rw [packedRunState_succ, hs1]; simp only [hlt, ↓reduceIte]
        exact hsv (n + 1) (by omega) (by omega)
    | _ => rw [hs2, hs1] at h1; exact False.elim h1

/-- **Universal Fuel-Simulation Theorem (`packedStepSim_runState`):**
    Lifts any `PackedStepSim` relation `R` directly to `OutcomeObsEq` across all `fuel : Nat`. -/
theorem packedStepSim_runState {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    (R : PackedIrState → PackedIrState → Prop)
    (hobs : ∀ s2 s1, R s2 s1 → VmObsEq s2.vm s1.vm)
    (hstep : ∀ s2 s1, R s2 s1 → PackedStepSim p2 p1 sys R s2 s1) :
    ∀ fuel s2 s1, R s2 s1 →
      OutcomeObsEq (packedSemantics.runState p2 sys fuel s2)
        (packedSemantics.runState p1 sys fuel s1) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s2 s1 hR
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState, OutcomeObsEq]
      obtain ⟨hpc, hcu, hfr, hmem⟩ := hobs s2 s1 hR
      exact ⟨trivial, hpc, hcu, hfr, hmem, (fun h => by cases h)⟩
    | succ n =>
      have hs := hstep s2 s1 hR
      unfold PackedStepSim at hs
      rw [packedRunState_succ p2]
      cases hs2 : stepPackedIr p2 sys s2 with
      | halt c2 vm2 =>
        rw [hs2] at hs; exact hs n
      | haltSpan extra c2 vm2 shortVm =>
        rw [hs2] at hs
        have hsn := hs n
        by_cases hle : extra ≤ n
        · simp only [hle, ↓reduceIte] at hsn ⊢; exact hsn
        · simp only [hle, ↓reduceIte] at hsn ⊢; exact hsn
      | cont s2' =>
        rw [hs2] at hs
        obtain ⟨s1', hs1, hR'⟩ := hs
        have hr1 : packedSemantics.runState p1 sys (n + 1) s1 = packedSemantics.runState p1 sys n s1' := by
          rw [packedRunState_succ p1, hs1]
        rw [hr1]
        exact ih n (Nat.lt_succ_self n) s2' s1' hR'
      | contSpan extra s2' shortVm =>
        rw [hs2] at hs
        have hsn := hs n
        by_cases hle : extra ≤ n
        · simp only [hle, ↓reduceIte] at hsn ⊢
          obtain ⟨s1', hR', hr1⟩ := hsn
          rw [hr1]
          exact ih (n - extra) (by omega) s2' s1' hR'
        · simp only [hle, ↓reduceIte] at hsn ⊢; exact hsn

/-! ## 5. Zero-Boxing Direct Verifier (`verifyRawToPacked`) -/

/-- Pass 1 of `verifyRawToPacked`: decode `.text` straight into the 16B/slot `ByteArray` slab. -/
def verifyRawDecodeLoop (ver : Version) (text : ByteArray) (numSlots : Nat)
    (pc : Nat) (slots : ByteArray) (permissive : Bool := false) : Except VerifyError ByteArray :=
  if h : pc < numSlots then
    match decodeAtWithMode ver text pc permissive with
    | .error e => .error e
    | .ok insn =>
      match readRawWord text pc with
      | none => .error (.invalidOpcode pc 0)
      | some w =>
        match checkRegistersRaw ver pc w insn with
        | .error e => .error e
        | .ok () =>
          match checkInsnStaticWithMode ver pc numSlots insn permissive with
          | .error e => .error e
          | .ok () =>
            let (lo, hi) := (IrOpView.ofInsn insn).encodeSlot
            let base := 16 * pc
            let slots' := writeU64LE (writeU64LE slots base lo) (base + 8) hi
            have : numSlots - (pc + insn.slots) < numSlots - pc := by
              have := insn.slots_pos; omega
            verifyRawDecodeLoop ver text numSlots (pc + insn.slots) slots' permissive
  else
    .ok slots
termination_by numSlots - pc

theorem verifyRawDecodeLoop_size (ver : Version) (text : ByteArray) (numSlots : Nat)
    (pc : Nat) (slots slots' : ByteArray) (permissive : Bool := false)
    (h : verifyRawDecodeLoop ver text numSlots pc slots permissive = .ok slots') :
    slots'.size = slots.size := by
  suffices hall : ∀ rem pc slots, numSlots - pc = rem →
      verifyRawDecodeLoop ver text numSlots pc slots permissive = .ok slots' →
      slots'.size = slots.size from hall (numSlots - pc) pc slots rfl h
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc slots hrem hloop
    rw [verifyRawDecodeLoop] at hloop
    split at hloop
    · rename_i hlt
      cases hdec : decodeAtWithMode ver text pc permissive with
      | error _ => rw [hdec] at hloop; cases hloop
      | ok insn =>
        rw [hdec] at hloop; dsimp only at hloop
        cases hr : readRawWord text pc with
        | none => rw [hr] at hloop; cases hloop
        | some w =>
          rw [hr] at hloop; dsimp only at hloop
          cases hreg : checkRegistersRaw ver pc w insn with
          | error _ => rw [hreg] at hloop; cases hloop
          | ok _ =>
            rw [hreg] at hloop; dsimp only at hloop
            cases hchk : checkInsnStaticWithMode ver pc numSlots insn permissive with
            | error _ => rw [hchk] at hloop; cases hloop
            | ok _ =>
              rw [hchk] at hloop; dsimp only at hloop
              have hpos := insn.slots_pos
              have hsz := ih (numSlots - (pc + insn.slots)) (by omega) (pc + insn.slots) _ rfl hloop
              simpa [writeU64LE_size] using hsz
    · injection hloop with heq; subst heq; rfl

private def rawSlotEmpty (slots : ByteArray) (tgt : Nat) : Bool :=
  let b := 16 * tgt
  if b + 16 ≤ slots.size then IrOpView.byte0 (readU64LE slots b) == 0 else true

private def rawCheckTgt (numSlots : Nat) (slots : ByteArray) (i tgt : Nat) : Except VerifyError Unit :=
  if tgt ≥ numSlots then .error (.jumpOutOfBounds i tgt)
  else if rawSlotEmpty slots tgt then .error (.jumpIntoLddwMiddle i tgt)
  else .ok ()

private def verifyRawMarkLeadersOp (numSlots : Nat) (slots : ByteArray) (permissive : Bool)
    (i : Nat) (bs : BitSet) (op : IrOpView) : Except VerifyError BitSet :=
  let markNext (l : BitSet) : BitSet := if i + 1 < numSlots then l.set (i + 1) else l
  match op with
  | .empty => .ok bs
  | .ja off
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    let tgt := jumpTargetPc i off
    match rawCheckTgt numSlots slots i tgt with
    | .error e => .error e
    | .ok () => .ok (markNext (bs.set tgt))
  | .callImm tgtU32 =>
    let tgt := tgtU32.toNat
    if permissive && (tgt ≥ numSlots || rawSlotEmpty slots tgt) then
      .ok (markNext bs)
    else
      match rawCheckTgt numSlots slots i tgt with
      | .error e => .error e
      | .ok () => .ok (markNext (bs.set tgt))
  | .callSyscall _ | .callReg _ | .exit =>
    .ok (markNext bs)
  | _ => .ok bs

/-- Single-slot step of Pass 2 (`verifyRawMarkLeadersLoop`). -/
def verifyRawMarkLeadersStep (numSlots : Nat) (slots : ByteArray) (permissive : Bool)
    (i : Nat) (bs : BitSet) : Except VerifyError BitSet :=
  let base := 16 * i
  let op := if base + 16 ≤ slots.size then
              IrOpView.decodeSlot (readU64LE slots base) (readU64LE slots (base + 8))
            else .empty
  verifyRawMarkLeadersOp numSlots slots permissive i bs op

private theorem verifyRawMarkLeadersOp_mono (numSlots : Nat) (slots : ByteArray)
    (permissive : Bool) (i : Nat) (bs bs' : BitSet) (op : IrOpView) (idx : Nat)
    (h : verifyRawMarkLeadersOp numSlots slots permissive i bs op = .ok bs')
    (ht : bs.test idx = true) : bs'.test idx = true := by
  have hmk : ∀ b : BitSet, b.test idx = true →
      (if i + 1 < numSlots then b.set (i + 1) else b).test idx = true := fun b hb => by
    split; · exact BitSet.test_set_mono b (i + 1) idx hb
    · exact hb
  unfold verifyRawMarkLeadersOp at h
  cases op with
  | ja off | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    dsimp only at h
    cases hc : rawCheckTgt numSlots slots i (jumpTargetPc i off) with
    | error _ => rw [hc] at h; cases h
    | ok _ => rw [hc] at h; injection h with h; subst h; exact hmk _ (BitSet.test_set_mono bs _ idx ht)
  | callImm tgtU32 =>
    dsimp only at h
    split at h
    · injection h with h; subst h; exact hmk bs ht
    · cases hc : rawCheckTgt numSlots slots i tgtU32.toNat with
      | error _ => rw [hc] at h; cases h
      | ok _ => rw [hc] at h; injection h with h; subst h; exact hmk _ (BitSet.test_set_mono bs _ idx ht)
  | callSyscall _ | callReg _ | exit =>
    injection h with h; subst h; exact hmk bs ht
  | _ => injection h with h; subst h; exact ht

private theorem verifyRawMarkLeadersStep_mono (numSlots : Nat) (slots : ByteArray)
    (permissive : Bool) (i : Nat) (bs bs' : BitSet) (idx : Nat)
    (h : verifyRawMarkLeadersStep numSlots slots permissive i bs = .ok bs')
    (ht : bs.test idx = true) : bs'.test idx = true :=
  verifyRawMarkLeadersOp_mono numSlots slots permissive i bs bs' _ idx h ht

/-- Pass 2 of `verifyRawToPacked`: validate branch/call targets against `.empty` (LDDW slot 2)
    and mark all static basic-block leaders directly in the unboxed `BitSet`. -/
def verifyRawMarkLeadersLoop (numSlots : Nat) (slots : ByteArray) (permissive : Bool := false) :
    Nat → Nat → BitSet → Except VerifyError BitSet
  | 0, _, bs => .ok bs
  | rem + 1, i, bs =>
    match verifyRawMarkLeadersStep numSlots slots permissive i bs with
    | .error e => .error e
    | .ok bs'  => verifyRawMarkLeadersLoop numSlots slots permissive rem (i + 1) bs'

theorem verifyRawMarkLeadersLoop_mono (numSlots : Nat) (slots : ByteArray) (permissive : Bool) :
    ∀ rem i bs bs' idx,
      verifyRawMarkLeadersLoop numSlots slots permissive rem i bs = .ok bs' →
      bs.test idx = true → bs'.test idx = true
  | 0, _, bs, bs', _, h, ht => by injection h with h; subst h; exact ht
  | rem + 1, i, bs, bs', idx, h, ht => by
    dsimp only [verifyRawMarkLeadersLoop] at h
    cases hs : verifyRawMarkLeadersStep numSlots slots permissive i bs with
    | error e => rw [hs] at h; cases h
    | ok bs1  =>
      rw [hs] at h
      exact verifyRawMarkLeadersLoop_mono numSlots slots permissive rem (i + 1) bs1 bs' idx h
        (verifyRawMarkLeadersStep_mono numSlots slots permissive i bs bs1 idx hs ht)

/-- **Direct Zero-Boxing sBPF Verifier (`verifyRawToPacked`):**
    Verifies raw `.text` bytes directly into a 16B/slot `PackedIrProg` slab + unboxed `BitSet`,
    matching Agave 4.x `verifyProgramWithConfig` semantics. -/
def verifyRawToPacked (ver : Version) (cfg : AgaveConfig) (text : ByteArray) (entryPc : Nat := 0) :
    Except VerifyError PackedIrProg := do
  if text.size == 0 then throw .emptyProgram
  if text.size % 8 != 0 then throw .unalignedText
  let numSlots := text.size / 8
  if entryPc ≥ numSlots then throw (.callOutOfBounds 0 entryPc)
  let permissive := ver.staticSyscalls
  let slots ← verifyRawDecodeLoop ver text numSlots 0 (zeroByteArray (16 * numSlots)) permissive
  let bs0 := ((BitSet.empty numSlots).set 0).set entryPc
  let leaders ← verifyRawMarkLeadersLoop numSlots slots permissive numSlots 0 bs0
  return { version := ver, cfg, entryPc, numSlots, slots, leaders, rawText := text }

theorem verifyRawToPacked_wf (ver : Version) (cfg : AgaveConfig) (text : ByteArray)
    (entryPc : Nat) (p : PackedIrProg)
    (h : verifyRawToPacked ver cfg text entryPc = .ok p) :
    PackedIrWf p := by
  dsimp only [verifyRawToPacked, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  rename_i hne0 hmod
  split at h; · cases h
  rename_i hent
  cases hdec : verifyRawDecodeLoop ver text (text.size / 8) 0 (zeroByteArray (16 * (text.size / 8))) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok slots =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyRawMarkLeadersLoop (text.size / 8) slots ver.staticSyscalls (text.size / 8) 0
        (((BitSet.empty (text.size / 8)).set 0).set entryPc) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      have hsz := verifyRawDecodeLoop_size _ _ _ _ _ _ _ hdec
      rw [zeroByteArray_size] at hsz
      have hdiv8 : text.size % 8 = 0 := by simpa using hmod
      have hraw : text.size = 8 * (text.size / 8) := by omega
      have hentLt : entryPc < text.size / 8 := by omega
      have hbit : (((BitSet.empty (text.size / 8)).set 0).set entryPc).test entryPc = true := by
        apply BitSet.test_set_self
        simp only [BitSet.size_set, BitSet.size_empty]
        omega
      exact {
        slotsSize := hsz
        rawSize   := hraw
        entryLt   := hentLt
        entryLead := verifyRawMarkLeadersLoop_mono _ _ _ _ _ _ _ entryPc hmk hbit
      }

/-! ## 6. `liftVerifiedProgram`, `liftVerifiedProgramWithRaw`, & `Sbpf.runFuel` Equivalence -/

def liftSlotsLoop (prog : VerifiedProgram) : Nat → Nat → ByteArray → BitSet → ByteArray × BitSet
  | 0, _, slots, bs => (slots, bs)
  | rem + 1, i, slots, bs =>
    let op := match prog.insns[i]! with
      | none      => IrOpView.empty
      | some insn => IrOpView.ofInsn insn
    let (lo, hi) := op.encodeSlot
    let base := 16 * i
    let slots' := writeU64LE (writeU64LE slots base lo) (base + 8) hi
    let bs' := if prog.isLeader[i]! then bs.set i else bs
    liftSlotsLoop prog rem (i + 1) slots' bs'

theorem liftSlotsLoop_size (prog : VerifiedProgram) :
    ∀ rem i slots bs,
      (liftSlotsLoop prog rem i slots bs).1.size = slots.size ∧
      (liftSlotsLoop prog rem i slots bs).2.bytes.size = bs.bytes.size
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | rem + 1, i, slots, bs => by
    dsimp only [liftSlotsLoop]
    let op := match prog.insns[i]! with | none => IrOpView.empty | some insn => IrOpView.ofInsn insn
    let slots' := writeU64LE (writeU64LE slots (16 * i) op.encodeSlot.1) (16 * i + 8) op.encodeSlot.2
    let bs' := if prog.isLeader[i]! then bs.set i else bs
    have ih := liftSlotsLoop_size prog rem (i + 1) slots' bs'
    refine ⟨?_, ?_⟩
    · rw [ih.1]; simp [slots', writeU64LE_size]
    · rw [ih.2]; dsimp only [bs']; split <;> simp [BitSet.size_set]

theorem liftSlotsLoop_raw_other (prog : VerifiedProgram) :
    ∀ rem i slots bs pc, pc < i →
      readU64LE (liftSlotsLoop prog rem i slots bs).1 (16 * pc) = readU64LE slots (16 * pc) ∧
      readU64LE (liftSlotsLoop prog rem i slots bs).1 (16 * pc + 8) = readU64LE slots (16 * pc + 8)
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | rem + 1, i, slots, bs, pc, hlt => by
    dsimp only [liftSlotsLoop]
    let op := match prog.insns[i]! with | none => IrOpView.empty | some insn => IrOpView.ofInsn insn
    let slots' := writeU64LE (writeU64LE slots (16 * i) op.encodeSlot.1) (16 * i + 8) op.encodeSlot.2
    let bs' := if prog.isLeader[i]! then bs.set i else bs
    have ih := liftSlotsLoop_raw_other prog rem (i + 1) slots' bs' pc (by omega)
    rw [ih.1, ih.2]
    exact ⟨by dsimp only [slots']
              rw [readU64LE_writeU64LE_disjoint _ (16 * i + 8) (16 * pc) _ (Or.inr (by omega)),
                  readU64LE_writeU64LE_disjoint _ (16 * i) (16 * pc) _ (Or.inr (by omega))],
           by dsimp only [slots']
              rw [readU64LE_writeU64LE_disjoint _ (16 * i + 8) (16 * pc + 8) _ (Or.inr (by omega)),
                  readU64LE_writeU64LE_disjoint _ (16 * i) (16 * pc + 8) _ (Or.inr (by omega))]⟩

theorem liftSlotsLoop_getSlot (prog : VerifiedProgram) :
    ∀ rem i slots bs pc,
      i ≤ pc → pc < i + rem → 16 * pc + 16 ≤ slots.size →
      let out := (liftSlotsLoop prog rem i slots bs).1
      IrOpView.decodeSlot (readU64LE out (16 * pc)) (readU64LE out (16 * pc + 8)) =
        match prog.insns[pc]! with
        | none => .empty
        | some insn => IrOpView.ofInsn insn
  | 0, _, _, _, _, hle, hlt, _ => by omega
  | rem + 1, i, slots, bs, pc, hle, hlt, hsz => by
    dsimp only [liftSlotsLoop]
    let op := match prog.insns[i]! with | none => IrOpView.empty | some insn => IrOpView.ofInsn insn
    let slots' := writeU64LE (writeU64LE slots (16 * i) op.encodeSlot.1) (16 * i + 8) op.encodeSlot.2
    let bs' := if prog.isLeader[i]! then bs.set i else bs
    by_cases heq : pc = i
    · subst heq
      have hoth := liftSlotsLoop_raw_other prog rem (pc + 1) slots' bs' pc (by omega)
      rw [hoth.1, hoth.2]
      have h1 : 16 * pc + 8 ≤ slots.size := by omega
      have h2 : 16 * pc + 8 + 8 ≤ (writeU64LE slots (16 * pc) op.encodeSlot.1).size := by
        rw [writeU64LE_size]; omega
      dsimp only [slots']
      rw [readU64LE_writeU64LE_disjoint _ (16 * pc + 8) (16 * pc) _ (Or.inr (by omega)),
          readU64LE_writeU64LE_self _ (16 * pc) _ h1,
          readU64LE_writeU64LE_self _ (16 * pc + 8) _ h2]
      dsimp only [op]
      cases hopt : prog.insns[pc]! with
      | none => rfl
      | some insn => exact IrOpView.decodeSlot_encodeSlot (IrOpView.ofInsn insn) (IrOpView.ofInsn_wf insn)
    · have hsz' : 16 * pc + 16 ≤ slots'.size := by
        dsimp only [slots']; rw [writeU64LE_size, writeU64LE_size]; exact hsz
      exact liftSlotsLoop_getSlot prog rem (i + 1) slots' bs' pc (by omega) (by omega) hsz'

theorem liftSlotsLoop_leader_mono (prog : VerifiedProgram) :
    ∀ rem i slots bs pc,
      bs.test pc = true → (liftSlotsLoop prog rem i slots bs).2.test pc = true
  | 0, _, _, _, _, ht => ht
  | rem + 1, i, slots, bs, pc, ht => by
    dsimp only [liftSlotsLoop]
    apply liftSlotsLoop_leader_mono
    split
    · exact BitSet.test_set_mono bs i pc ht
    · exact ht

theorem liftSlotsLoop_leader_set (prog : VerifiedProgram) :
    ∀ rem i slots bs pc,
      i ≤ pc → pc < i + rem → pc / 8 < bs.bytes.size → prog.isLeader[pc]! = true →
      (liftSlotsLoop prog rem i slots bs).2.test pc = true
  | 0, _, _, _, _, hle, hlt, _, _ => by omega
  | rem + 1, i, slots, bs, pc, hle, hlt, hsz, hl => by
    dsimp only [liftSlotsLoop]
    by_cases heq : pc = i
    · subst heq
      simp only [hl, ↓reduceIte]
      exact liftSlotsLoop_leader_mono prog rem (pc + 1) _ _ pc (BitSet.test_set_self bs pc hsz)
    · apply liftSlotsLoop_leader_set prog rem (i + 1) _ _ pc (by omega) (by omega) _ hl
      split <;> simp [BitSet.size_set, hsz]

/-- Lift a `VerifiedProgram` into a canonical `PackedIrProg` while preserving the original
    verified `.text` bytes directly as `rawText` (zero re-encoding overhead). -/
def liftVerifiedProgramWithRaw (prog : VerifiedProgram) (rawText : ByteArray) : PackedIrProg :=
  let (slots, leaders) :=
    liftSlotsLoop prog prog.numSlots 0 (zeroByteArray (16 * prog.numSlots)) (BitSet.empty prog.numSlots)
  { version  := prog.version
    cfg      := prog.cfg
    entryPc  := prog.entryPc
    numSlots := prog.numSlots
    slots    := slots
    leaders  := leaders
    rawText  := rawText }

/-- Lift a `VerifiedProgram` into a canonical `PackedIrProg` (16B/slot slab + `BitSet` + encoded `rawText`). -/
def liftVerifiedProgram (prog : VerifiedProgram) : PackedIrProg :=
  liftVerifiedProgramWithRaw prog (encodeRawTextLoop prog prog.numSlots 0 (zeroByteArray (8 * prog.numSlots)))

theorem liftVerifiedProgramWithRaw_getSlot (prog : VerifiedProgram) (rawText : ByteArray)
    (pc : Nat) (hlt : pc < prog.numSlots) :
    (liftVerifiedProgramWithRaw prog rawText).getSlot pc =
      match prog.insns[pc]! with
      | none => .empty
      | some insn => IrOpView.ofInsn insn := by
  dsimp only [liftVerifiedProgramWithRaw, PackedIrProg.getSlot, PackedIrProg.getSlotRaw]
  have hsz := (liftSlotsLoop_size prog prog.numSlots 0 (zeroByteArray (16 * prog.numSlots))
    (BitSet.empty prog.numSlots)).1
  rw [zeroByteArray_size] at hsz
  have h16 : 16 * pc + 16 ≤ (liftSlotsLoop prog prog.numSlots 0
      (zeroByteArray (16 * prog.numSlots)) (BitSet.empty prog.numSlots)).1.size := by omega
  simp only [h16, ↓reduceIte]
  exact liftSlotsLoop_getSlot prog prog.numSlots 0 _ _ pc (Nat.zero_le _) (by omega) (by rw [zeroByteArray_size]; omega)

theorem liftVerifiedProgram_getSlot (prog : VerifiedProgram) (pc : Nat) (hlt : pc < prog.numSlots) :
    (liftVerifiedProgram prog).getSlot pc =
      match prog.insns[pc]! with
      | none => .empty
      | some insn => IrOpView.ofInsn insn :=
  liftVerifiedProgramWithRaw_getSlot prog _ pc hlt

theorem liftVerifiedProgramWithRaw_wf_of_bounds (prog : VerifiedProgram) (rawText : ByteArray)
    (hraw : rawText.size = 8 * prog.numSlots)
    (hent : prog.entryPc < prog.numSlots)
    (hlead : prog.isLeader[prog.entryPc]! = true) :
    PackedIrWf (liftVerifiedProgramWithRaw prog rawText) := by
  have hsz := liftSlotsLoop_size prog prog.numSlots 0
    (zeroByteArray (16 * prog.numSlots)) (BitSet.empty prog.numSlots)
  refine {
    slotsSize := by dsimp only [liftVerifiedProgramWithRaw]; rw [hsz.1, zeroByteArray_size]
    rawSize   := hraw
    entryLt   := hent
    entryLead := ?_
  }
  dsimp only [liftVerifiedProgramWithRaw, PackedIrProg.isLeader]
  exact liftSlotsLoop_leader_set prog prog.numSlots 0 _ _ prog.entryPc (Nat.zero_le _) (by omega)
    (by simp; omega) hlead

/-- Structural `PackedIrWf` from entry bounds (directly usable by LCNF lowering). -/
theorem liftVerifiedProgram_wf_of_bounds (prog : VerifiedProgram)
    (hent : prog.entryPc < prog.numSlots)
    (hlead : prog.isLeader[prog.entryPc]! = true) :
    PackedIrWf (liftVerifiedProgram prog) :=
  liftVerifiedProgramWithRaw_wf_of_bounds prog _
    (by rw [encodeRawTextLoop_size, zeroByteArray_size]) hent hlead

private theorem verifyMarkLeadersLoopWithMode_true_mono (numSlots : Nat) (prog : VerifiedProgram)
    (perm : Bool) :
    ∀ rem i arr arr' idx,
      verifyMarkLeadersLoopWithMode numSlots prog.insns perm rem i arr = .ok arr' →
      idx < arr.size → arr[idx]! = true → idx < arr'.size ∧ arr'[idx]! = true
  | 0, _, arr, arr', _, h, hlt, ht => by injection h with h; subst h; exact ⟨hlt, ht⟩
  | rem + 1, i, arr, arr', idx, h, hlt, ht => by
    dsimp only [verifyMarkLeadersLoopWithMode] at h
    cases hs : verifyMarkLeadersStepWithMode numSlots prog.insns i arr perm with
    | error e => rw [hs] at h; cases h
    | ok l' =>
      rw [hs] at h
      have hset : ∀ (a : Array Bool) (k : Nat), idx < a.size → a[idx]! = true →
          idx < (a.set! k true).size ∧ (a.set! k true)[idx]! = true := fun a k hk ha => by
        refine ⟨by rw [array_set_bang_size]; exact hk, ?_⟩
        by_cases he : k = idx
        · subst he; exact getElem_bang_set_bang_self a k true hk
        · rw [getElem_bang_set_bang_ne a k idx true he]; exact ha
      have hstep : idx < l'.size ∧ l'[idx]! = true := by
        dsimp only [verifyMarkLeadersStepWithMode] at hs
        cases hopt : prog.insns[i]! with
        | none => rw [hopt] at hs; injection hs with hs; subst hs; exact ⟨hlt, ht⟩
        | some insn =>
          rw [hopt] at hs
          cases insn with
          | ja off | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
            dsimp only at hs
            split at hs; · cases hs
            injection hs with hs; subst hs
            have h1 := hset arr (jumpTargetPc i off) hlt ht
            split
            · exact hset _ (i + 1) h1.1 h1.2
            · exact h1
          | callImm tgt =>
            dsimp only at hs
            split at hs
            · injection hs with hs; subst hs
              split; · exact hset arr (i + 1) hlt ht
              · exact ⟨hlt, ht⟩
            · split at hs; · cases hs
              injection hs with hs; subst hs
              have h1 := hset arr tgt hlt ht
              split
              · exact hset _ (i + 1) h1.1 h1.2
              · exact h1
          | callSyscall _ | callReg _ | exit =>
            injection hs with hs; subst hs
            split
            · exact hset arr _ hlt ht
            · exact ⟨hlt, ht⟩
          | _ => injection hs with hs; subst hs; exact ⟨hlt, ht⟩
      exact verifyMarkLeadersLoopWithMode_true_mono numSlots prog perm rem (i + 1) l' arr' idx h hstep.1 hstep.2

/-- Structural well-formedness of `liftVerifiedProgramWithRaw prog text` for `verifyProgramWithConfig`. -/
theorem verifyProgramWithConfig_liftWithRaw_wf (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    PackedIrWf (liftVerifiedProgramWithRaw prog text) := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hmod
  split at h; · cases h
  rename_i hent
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      have hdiv8 : text.size % 8 = 0 := by simpa using hmod
      have hraw : text.size = 8 * (text.size / 8) := by omega
      have hentLt : entryPc < text.size / 8 := by omega
      have hinitT : (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true)[entryPc]! = true := by
        apply getElem_bang_set_bang_self
        simp [hentLt]
      let p0 : VerifiedProgram :=
        { version := ver, cfg := cfg, entryPc := entryPc, numSlots := text.size / 8,
          insns := insns, isLeader := leaders, blocks := #[], pcToBlock := #[] }
      have hl := (verifyMarkLeadersLoopWithMode_true_mono _ p0 ver.staticSyscalls _ _ _ _ entryPc hmk
        (by simp; omega) hinitT).2
      exact liftVerifiedProgramWithRaw_wf_of_bounds _ text hraw hentLt hl

/-- Structural well-formedness of `liftVerifiedProgramWithRaw prog text` for `verifyProgram`. -/
theorem verifyProgram_liftWithRaw_wf (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (h : verifyProgram ver text entryPc = .ok prog) :
    PackedIrWf (liftVerifiedProgramWithRaw prog text) := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hmod
  split at h; · cases h
  rename_i hent
  cases hdec : verifyDecodeLoop ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    split at h; · cases h
    cases hmk : verifyMarkLeadersLoop (text.size / 8) insns (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      have hdiv8 : text.size % 8 = 0 := by simpa using hmod
      have hraw : text.size = 8 * (text.size / 8) := by omega
      have hentLt : entryPc < text.size / 8 := by omega
      have hinitT : (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true)[entryPc]! = true := by
        apply getElem_bang_set_bang_self
        simp [hentLt]
      let p0 : VerifiedProgram :=
        { version := ver, entryPc := entryPc, numSlots := text.size / 8,
          insns := insns, isLeader := leaders, blocks := #[], pcToBlock := #[] }
      have hl := (verifyMarkLeadersLoopWithMode_true_mono _ p0 false _ _ _ _ entryPc hmk
        (by simp; omega) hinitT).2
      exact liftVerifiedProgramWithRaw_wf_of_bounds _ text hraw hentLt hl

/-- Structural well-formedness of `liftVerifiedProgram prog` for every verified program. -/
theorem liftVerifiedProgram_wf (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (h : verifyProgram ver text entryPc = .ok prog) :
    PackedIrWf (liftVerifiedProgram prog) := by
  have hwf := verifyProgram_liftWithRaw_wf ver text entryPc prog h
  exact {
    slotsSize := hwf.slotsSize
    rawSize   := by dsimp only [liftVerifiedProgram, liftVerifiedProgramWithRaw]; rw [encodeRawTextLoop_size, zeroByteArray_size]
    entryLt   := hwf.entryLt
    entryLead := hwf.entryLead
  }

/-- Compatibility hypothesis ensuring `callImm` targets fit in `UInt32` and `rawText` decodes matching `insns`. -/
structure LiftExactRaw (prog : VerifiedProgram) (rawText : ByteArray) : Prop where
  callImmFits : ∀ pc tgt, pc < prog.numSlots → prog.insns[pc]! = some (.callImm tgt) → tgt < 2 ^ 32
  rawMatches  : ∀ pc insn, pc < prog.numSlots → prog.insns[pc]! = some insn →
    decodeAtWithMode prog.version rawText pc prog.version.staticSyscalls = .ok insn

abbrev LiftExact (prog : VerifiedProgram) : Prop :=
  LiftExactRaw prog (liftVerifiedProgram prog).rawText

private theorem decodeAtWithMode_mono_permissive (ver : Version) (text : ByteArray) (pc : Nat)
    (insn : Insn) (h : decodeAtWithMode ver text pc false = .ok insn) :
    decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn := by
  cases hss : ver.staticSyscalls
  · exact h
  · unfold decodeAtWithMode at h ⊢
    cases hr : readRawWord text pc with
    | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
    | some w =>
      simp only [hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h ⊢
      split at h <;> try exact h
      simp only [hss, ↓reduceIte, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      by_cases h1 : w.src = 1
      · simp only [h1, ↓reduceIte] at h ⊢
        split at h
        · cases h
        · rename_i hok
          simp only [hok, ↓reduceIte]
          exact h
      · simp only [h1, ↓reduceIte] at h ⊢
        by_cases h0 : w.src = 0
        · simp only [h0, ↓reduceIte] at h ⊢; exact h
        · simp only [h0, ↓reduceIte] at h; cases h

private theorem stepOpView_ofInsn_eq_stepInsn (prog : VerifiedProgram) (rawText : ByteArray)
    (hcallImm : ∀ pc tgt, pc < prog.numSlots → prog.insns[pc]! = some (.callImm tgt) → tgt < 2 ^ 32)
    (sys : SyscallHandler) (insn : Insn) (st : PackedIrState) (coldNext : Bool)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : ¬ st.vm.pc ≥ prog.numSlots)
    (hslot : prog.insns[st.vm.pc]! = some insn) :
    match stepOpView (liftVerifiedProgramWithRaw prog rawText) sys (IrOpView.ofInsn insn) st coldNext,
          Sbpf.stepInsn prog sys st.vm with
    | .cont st', .cont vm' => st'.vm = vm' ∧ (coldNext = false → (∀ r, insn ≠ .callReg r) → st'.coldMidBlock = false)
    | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
    | _, _ => False := by
  unfold Sbpf.stepInsn
  simp only [hcu, hpc, hslot, ↓reduceIte]
  cases insn with
  | alu64Imm op dst imm =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, VmState.getReg]
    cases evalAlu64 prog.version op true st.vm.regs[dst.toNat]! (sext32To64 imm) with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact ⟨rfl, fun hcn _ => by simp [PackedIrState.setReg, hcn]⟩
  | alu64Reg op dst src =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, VmState.getReg]
    cases evalAlu64 prog.version op false st.vm.regs[dst.toNat]! st.vm.regs[src.toNat]! with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact ⟨rfl, fun hcn _ => by simp [PackedIrState.setReg, hcn]⟩
  | alu32Imm op dst imm =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, VmState.getReg]
    cases evalAlu32 prog.version op true st.vm.regs[dst.toNat]! (sext32To64 imm) with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact ⟨rfl, fun hcn _ => by simp [PackedIrState.setReg, hcn]⟩
  | alu32Reg op dst src =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, VmState.getReg]
    cases evalAlu32 prog.version op false st.vm.regs[dst.toNat]! st.vm.regs[src.toNat]! with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact ⟨rfl, fun hcn _ => by simp [PackedIrState.setReg, hcn]⟩
  | endian k dst =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots]
    exact ⟨rfl, fun hcn _ => by simp [PackedIrState.setReg, hcn]⟩
  | lddw dst imm64 =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots]
    exact ⟨rfl, fun hcn _ => by simp [PackedIrState.setReg, hcn]⟩
  | ldx w dst src off =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, sextInt64, loadFaultVm, VmState.getReg]
    cases st.vm.mem.loadWithCfg prog.cfg w (st.vm.regs[src.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact ⟨rfl, fun hcn _ => by simp [PackedIrState.setReg, hcn]⟩
  | stx w dst src off =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, sextInt64, storeFaultVm, VmState.getReg]
    cases st.vm.mem.storeWithCfg prog.cfg w (st.vm.regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) st.vm.regs[src.toNat]! with
    | none => exact ⟨rfl, rfl⟩
    | some mem' => exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
  | stImm w dst off imm =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, sextInt64, storeFaultVm, VmState.getReg]
    cases st.vm.mem.storeWithCfg prog.cfg w (st.vm.regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) (sext32To64 imm) with
    | none => exact ⟨rfl, rfl⟩
    | some mem' => exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
  | ja off =>
    dsimp only [IrOpView.ofInsn, stepOpView, liftVerifiedProgramWithRaw, PackedIrState.clearWins]
    exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
  | jcc64Imm c dst off imm =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, PackedIrState.clearWins]
    exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
  | jcc64Reg c dst src off =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, PackedIrState.clearWins]
    exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
  | jcc32Imm c dst off imm =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, PackedIrState.clearWins]
    exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
  | jcc32Reg c dst src off =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, PackedIrState.clearWins]
    exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
  | callImm tgt =>
    have htgt : tgt.toUInt32.toNat = tgt := by
      have hlt := hcallImm st.vm.pc tgt (by omega) hslot
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    have hempty : ∀ t, t < prog.numSlots →
        ((liftVerifiedProgramWithRaw prog rawText).getSlot t == .empty) = prog.insns[t]!.isNone := by
      intro t ht
      rw [liftVerifiedProgramWithRaw_getSlot prog rawText t ht]
      cases prog.insns[t]! with
      | none => rfl
      | some i => cases i <;> rfl
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, Insn.slots]
    have hns : (liftVerifiedProgramWithRaw prog rawText).numSlots = prog.numSlots := rfl
    have hcf : (liftVerifiedProgramWithRaw prog rawText).cfg = prog.cfg := rfl
    have hvr : (liftVerifiedProgramWithRaw prog rawText).version = prog.version := rfl
    simp only [htgt, hns, hcf, hvr]
    by_cases hge : tgt ≥ prog.numSlots
    · simp [hge]
    · have hlt : tgt < prog.numSlots := by omega
      simp only [hge, hempty tgt hlt, decide_false, Bool.false_or]
      by_cases hnone : prog.insns[tgt]!.isNone = true
      · simp [hnone]
      · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
        by_cases hdep : st.vm.frames.size + 1 ≥ prog.cfg.maxCallDepth
        · simp [hdep]
        · simp only [hdep, ↓reduceIte, PackedIrState.clearWins]
          exact ⟨trivial, fun hcn _ => by simp [hcn]⟩
  | callSyscall hash =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots]
    cases sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | cont vm' => dsimp only [PackedIrState.clearWins]; exact ⟨rfl, fun hcn _ => by simp [hcn]⟩
    | halt c vm' => exact ⟨rfl, rfl⟩
  | callReg r =>
    dsimp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, liftVerifiedProgramWithRaw, Insn.slots, VmState.getReg]
    by_cases hdep : st.vm.frames.size + 1 ≥ prog.cfg.maxCallDepth
    · simp [hdep]
    · simp only [hdep, ↓reduceIte]
      by_cases hlo : st.vm.regs[r.toNat]! < prog.cfg.textVaddr
      · simp [hlo]
      · simp only [hlo, ↓reduceIte]
        by_cases hhi : (st.vm.regs[r.toNat]! - prog.cfg.textVaddr).toNat / 8 ≥ prog.numSlots
        · simp [hhi]
        · simp only [hhi, ↓reduceIte, PackedIrState.clearWins]
          exact ⟨trivial, fun _ hne => absurd rfl (hne r)⟩
  | exit =>
    dsimp only [IrOpView.ofInsn, stepOpView, liftVerifiedProgramWithRaw]
    by_cases hfr : st.vm.frames.size > 0
    · simp only [hfr, ↓reduceIte, PackedIrState.clearWins]
      exact ⟨trivial, fun hcn _ => by simp [hcn]⟩
    · simp [hfr]

/-- **Exact Operational Semantics Equivalence for `liftVerifiedProgramWithRaw`:**
    Executing `liftVerifiedProgramWithRaw prog rawText` matches `Sbpf.runFuel prog` identically. -/
theorem runPackedIrFuel_liftWithRaw_eq_sbpf (prog : VerifiedProgram) (rawText : ByteArray)
    (hcomp : LiftExactRaw prog rawText) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    packedSemantics.runFuel (liftVerifiedProgramWithRaw prog rawText) sys fuel vm =
      Sbpf.runFuel prog sys fuel vm := by
  suffices hst : ∀ (fuel : Nat) (st : PackedIrState),
      packedSemantics.runState (liftVerifiedProgramWithRaw prog rawText) sys fuel st =
        Sbpf.runFuel prog sys fuel st.vm from
    hst fuel { vm := vm }
  intro fuel
  induction fuel with
  | zero => intro st; simp [PackedSemantics.runState, Sbpf.runFuel]
  | succ n ih =>
    intro st
    rw [packedRunState_succ, Sbpf.runFuel]
    dsimp only [stepPackedIr]
    by_cases hcu : st.vm.cu ≤ 0
    · simp [hcu, Sbpf.stepInsn]
    · simp only [hcu, ↓reduceIte]
      by_cases hpc : st.vm.pc ≥ prog.numSlots
      · have hpc' : st.vm.pc ≥ (liftVerifiedProgramWithRaw prog rawText).numSlots := hpc
        simp [hpc, hpc', Sbpf.stepInsn, hcu]
      · have hpc' : ¬ st.vm.pc ≥ (liftVerifiedProgramWithRaw prog rawText).numSlots := hpc
        simp only [hpc', ↓reduceIte]
        have hlt : st.vm.pc < prog.numSlots := by omega
        by_cases hcold : (st.coldMidBlock && !(liftVerifiedProgramWithRaw prog rawText).isLeader st.vm.pc) = true
        · simp only [hcold, ↓reduceIte]
          rw [liftVerifiedProgramWithRaw_getSlot prog rawText st.vm.pc hlt]
          cases hslot : prog.insns[st.vm.pc]! with
          | none =>
            have hbe : (IrOpView.empty == IrOpView.empty) = true := rfl
            simp [hbe, Sbpf.stepInsn, hcu, hpc, hslot]
          | some insn =>
            have hne : (IrOpView.ofInsn insn == .empty) = false := by cases insn <;> rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hd : decodeAtWithMode (liftVerifiedProgramWithRaw prog rawText).version
                (liftVerifiedProgramWithRaw prog rawText).rawText st.vm.pc
                (liftVerifiedProgramWithRaw prog rawText).version.staticSyscalls = .ok insn :=
              hcomp.rawMatches st.vm.pc insn hlt hslot
            rw [hd]; dsimp only
            have hstep := stepOpView_ofInsn_eq_stepInsn prog rawText hcomp.callImmFits sys insn st true hcu hpc hslot
            cases hs1 : stepOpView (liftVerifiedProgramWithRaw prog rawText) sys (IrOpView.ofInsn insn) st true with
            | cont st' =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm with
              | cont vm' => rw [hs1, hs2] at hstep; dsimp only at hstep ⊢; rw [ih st', hstep.1]
              | halt _ _ => rw [hs1, hs2] at hstep; exact False.elim hstep
            | halt c1 vm1 =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm with
              | halt c2 vm2 => rw [hs1, hs2] at hstep; dsimp only at hstep ⊢; rw [hstep.1, hstep.2]
              | cont _ => rw [hs1, hs2] at hstep; exact False.elim hstep
            | contSpan _ _ _ =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm <;> (rw [hs1, hs2] at hstep; exact False.elim hstep)
            | haltSpan _ _ _ _ =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm <;> (rw [hs1, hs2] at hstep; exact False.elim hstep)
        · simp only [hcold, Bool.false_eq_true, ↓reduceIte]
          rw [liftVerifiedProgramWithRaw_getSlot prog rawText st.vm.pc hlt]
          cases hslot : prog.insns[st.vm.pc]! with
          | none => simp [stepOpView, Sbpf.stepInsn, hcu, hpc, hslot]
          | some insn =>
            have hstep := stepOpView_ofInsn_eq_stepInsn prog rawText hcomp.callImmFits sys insn
              { st with coldMidBlock := false } false hcu hpc hslot
            cases hs1 : stepOpView (liftVerifiedProgramWithRaw prog rawText) sys (IrOpView.ofInsn insn)
                { st with coldMidBlock := false } false with
            | cont st' =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm with
              | cont vm' => rw [hs1, hs2] at hstep; dsimp only at hstep ⊢; rw [ih st', hstep.1]
              | halt _ _ => rw [hs1, hs2] at hstep; exact False.elim hstep
            | halt c1 vm1 =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm with
              | halt c2 vm2 => rw [hs1, hs2] at hstep; dsimp only at hstep ⊢; rw [hstep.1, hstep.2]
              | cont _ => rw [hs1, hs2] at hstep; exact False.elim hstep
            | contSpan _ _ _ =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm <;> (rw [hs1, hs2] at hstep; exact False.elim hstep)
            | haltSpan _ _ _ _ =>
              cases hs2 : Sbpf.stepInsn prog sys st.vm <;> (rw [hs1, hs2] at hstep; exact False.elim hstep)

/-- **Exact Operational Semantics Equivalence (`runPackedIrFuel_lift_eq_sbpf`):**
    Executing `liftVerifiedProgram prog` under `packedSemantics.runFuel` matches `Sbpf.runFuel prog`
    identically for every `sys`, `fuel`, and `vm`. -/
theorem runPackedIrFuel_lift_eq_sbpf (prog : VerifiedProgram) (hcomp : LiftExact prog)
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    packedSemantics.runFuel (liftVerifiedProgram prog) sys fuel vm =
      Sbpf.runFuel prog sys fuel vm :=
  runPackedIrFuel_liftWithRaw_eq_sbpf prog _ hcomp sys fuel vm

/-- **Zero-`rawText` Operational Equivalence for Callx-Free Programs (`runPackedIrFuel_lift_eq_sbpf_noCallReg`):**
    Directly usable by LCNF lowering (`numSlots ≤ 32767`, zero `callReg`) without `rawMatches`! -/
theorem runPackedIrFuel_lift_eq_sbpf_noCallReg (prog : VerifiedProgram)
    (hcallImm : ∀ pc tgt, pc < prog.numSlots → prog.insns[pc]! = some (.callImm tgt) → tgt < 2 ^ 32)
    (hnoCallReg : ∀ pc r, pc < prog.numSlots → prog.insns[pc]! ≠ some (.callReg r))
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    packedSemantics.runFuel (liftVerifiedProgram prog) sys fuel vm =
      Sbpf.runFuel prog sys fuel vm := by
  suffices hst : ∀ (fuel : Nat) (st : PackedIrState), st.coldMidBlock = false →
      packedSemantics.runState (liftVerifiedProgram prog) sys fuel st =
        Sbpf.runFuel prog sys fuel st.vm from
    hst fuel { vm := vm } rfl
  intro fuel
  induction fuel with
  | zero => intro st _; simp [PackedSemantics.runState, Sbpf.runFuel]
  | succ n ih =>
    intro st hcold
    rw [packedRunState_succ, Sbpf.runFuel]
    dsimp only [stepPackedIr]
    by_cases hcu : st.vm.cu ≤ 0
    · simp [hcu, Sbpf.stepInsn]
    · simp only [hcu, ↓reduceIte]
      by_cases hpc : st.vm.pc ≥ prog.numSlots
      · have hpc' : st.vm.pc ≥ (liftVerifiedProgram prog).numSlots := hpc
        simp [hpc, hpc', Sbpf.stepInsn, hcu]
      · have hpc' : ¬ st.vm.pc ≥ (liftVerifiedProgram prog).numSlots := hpc
        have hlt : st.vm.pc < prog.numSlots := by omega
        simp only [hpc', hcold, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [liftVerifiedProgram_getSlot prog st.vm.pc hlt]
        cases hslot : prog.insns[st.vm.pc]! with
        | none => simp [stepOpView, Sbpf.stepInsn, hcu, hpc, hslot]
        | some insn =>
          have hstep := stepOpView_ofInsn_eq_stepInsn prog
            (encodeRawTextLoop prog prog.numSlots 0 (zeroByteArray (8 * prog.numSlots))) hcallImm sys insn
            { st with coldMidBlock := false } false hcu hpc hslot
          change match stepOpView (liftVerifiedProgram prog) sys (IrOpView.ofInsn insn)
              { st with coldMidBlock := false } false, Sbpf.stepInsn prog sys st.vm with
            | .cont st', .cont vm' => st'.vm = vm' ∧ (false = false → (∀ r, insn ≠ .callReg r) → st'.coldMidBlock = false)
            | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
            | _, _ => False at hstep
          have hneCR : ∀ r, insn ≠ .callReg r := fun r heq =>
            hnoCallReg st.vm.pc r hlt (hslot.trans (congrArg some heq))
          cases hs1 : stepOpView (liftVerifiedProgram prog) sys (IrOpView.ofInsn insn)
              { st with coldMidBlock := false } false with
          | cont st' =>
            cases hs2 : Sbpf.stepInsn prog sys st.vm with
            | cont vm' =>
              rw [hs1, hs2] at hstep; dsimp only at hstep ⊢
              rw [ih st' (hstep.2 rfl hneCR), hstep.1]
            | halt _ _ => rw [hs1, hs2] at hstep; exact False.elim hstep
          | halt c1 vm1 =>
            cases hs2 : Sbpf.stepInsn prog sys st.vm with
            | halt c2 vm2 => rw [hs1, hs2] at hstep; dsimp only at hstep ⊢; rw [hstep.1, hstep.2]
            | cont _ => rw [hs1, hs2] at hstep; exact False.elim hstep
          | contSpan _ _ _ =>
            cases hs2 : Sbpf.stepInsn prog sys st.vm <;> (rw [hs1, hs2] at hstep; exact False.elim hstep)
          | haltSpan _ _ _ _ =>
            cases hs2 : Sbpf.stepInsn prog sys st.vm <;> (rw [hs1, hs2] at hstep; exact False.elim hstep)

private theorem decodeAtWithMode_callImm_le (ver : Version) (text : ByteArray) (pc tgt : Nat)
    (perm : Bool) (h : decodeAtWithMode ver text pc perm = .ok (.callImm tgt)) :
    tgt ≤ text.size / 8 := by
  unfold decodeAtWithMode at h
  cases hr : readRawWord text pc with
  | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
  | some w =>
    simp only [hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases h85 : w.opc = 0x85
    · simp only [h85] at h
      split at h
      · split at h
        · split at h
          · split at h
            · injection h with h; injection h with h; omega
            · cases h
          · rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
            injection h with h; injection h with h; omega
        · split at h; · injection h with h; cases h
          split at h
          · injection h with h; injection h with h; omega
          · cases h
      · split at h
        · split at h; · cases h
          rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
          injection h with h; injection h with h; omega
        · injection h with h; cases h
    · split at h
      all_goals (try contradiction)
      all_goals (try cases h)
      all_goals (try (injection h with h; cases h))
      all_goals (try (split at h <;> (try cases h) <;> (try (injection h with h; cases h)) <;>
                      (try (split at h <;> (try cases h) <;> (try (injection h with h; cases h)) <;>
                            (try (split at h <;> (try cases h) <;> (try (injection h with h; cases h))))))))

private theorem verifyDecodeLoopWithMode_inv_exact (ver : Version) (text : ByteArray)
    (perm : Bool) (hperm : perm = false ∨ perm = ver.staticSyscalls) :
    ∀ rem pc insns insns',
      text.size / 8 - pc = rem →
      insns.size = text.size / 8 →
      (∀ q, pc ≤ q → insns[q]! = none) →
      (∀ q insn, q < pc → insns[q]! = some insn →
        decodeAtWithMode ver text q ver.staticSyscalls = .ok insn ∧
        (∀ tgt, insn = .callImm tgt → tgt ≤ text.size / 8)) →
      verifyDecodeLoopWithMode ver text (text.size / 8) pc insns perm = .ok insns' →
      ∀ q insn, q < text.size / 8 → insns'[q]! = some insn →
        decodeAtWithMode ver text q ver.staticSyscalls = .ok insn ∧
        (∀ tgt, insn = .callImm tgt → tgt ≤ text.size / 8) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc insns insns' hrem hsz hnone hprev hloop
    rw [verifyDecodeLoopWithMode] at hloop
    split at hloop
    · rename_i hlt
      cases hdec : decodeAtWithMode ver text pc perm with
      | error _ => rw [hdec] at hloop; cases hloop
      | ok insn =>
        rw [hdec] at hloop; dsimp only at hloop
        cases hraw : readRawWord text pc with
        | none => rw [hraw] at hloop; cases hloop
        | some w =>
          rw [hraw] at hloop; dsimp only at hloop
          cases hreg : checkRegistersRaw ver pc w insn with
          | error _ => rw [hreg] at hloop; cases hloop
          | ok _ =>
            rw [hreg] at hloop; dsimp only at hloop
            cases hchk : checkInsnStaticWithMode ver pc (text.size / 8) insn perm with
            | error _ => rw [hchk] at hloop; cases hloop
            | ok _ =>
              rw [hchk] at hloop; dsimp only at hloop
              have hpos := insn.slots_pos
              have hdecV : decodeAtWithMode ver text pc ver.staticSyscalls = .ok insn := by
                rcases hperm with rfl | rfl
                · exact decodeAtWithMode_mono_permissive ver text pc insn hdec
                · exact hdec
              have hcallLe : ∀ tgt, insn = .callImm tgt → tgt ≤ text.size / 8 := fun tgt heq => by
                subst heq; exact decodeAtWithMode_callImm_le ver text pc tgt perm hdec
              exact ih (text.size / 8 - (pc + insn.slots)) (by omega)
                (pc + insn.slots) (insns.set! pc (some insn)) insns' rfl
                (by rw [array_set_bang_size]; exact hsz)
                (fun q hq => by
                  rw [getElem_bang_set_bang_ne _ pc q (some insn) (by omega)]
                  exact hnone q (by omega))
                (fun q insn2 hq hget => by
                  by_cases hqp : q = pc
                  · subst hqp
                    rw [getElem_bang_set_bang_self _ q (some insn) (by omega)] at hget
                    injection hget with heq; subst heq
                    exact ⟨hdecV, hcallLe⟩
                  · rw [getElem_bang_set_bang_ne _ pc q (some insn) (Ne.symm hqp)] at hget
                    by_cases hqlt : q < pc
                    · exact hprev q insn2 hqlt hget
                    · rw [hnone q (by omega)] at hget; cases hget)
                hloop
    · rename_i hge
      injection hloop with heq; subst heq
      intro q insn hq hget
      exact hprev q insn (by omega) hget

/-- **Zero-Extra-Hypothesis `LiftExactRaw` for `verifyProgramWithConfig` (`numSlots < 2^32 - 1`):** -/
theorem verifyProgramWithConfig_liftExactRaw (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32) :
    LiftExactRaw prog text := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      have hinv := verifyDecodeLoopWithMode_inv_exact ver text ver.staticSyscalls (Or.inr rfl)
        (text.size / 8) 0 (Array.replicate (text.size / 8) none) insns (by omega) (by simp)
        (fun q _ => by
          by_cases hq : q < text.size / 8
          · simp [getElem!_pos, hq]
          · simp [getElem!_neg, hq]; rfl)
        (fun _ _ hlt => by omega) hdec
      exact {
        callImmFits := fun pc tgt hlt hslot => by
          have hle := (hinv pc (.callImm tgt) hlt hslot).2 tgt rfl; omega
        rawMatches  := fun pc insn hlt hslot => (hinv pc insn hlt hslot).1
      }

/-- **Zero-Extra-Hypothesis `LiftExactRaw` for `verifyProgram` (`numSlots < 2^32 - 1`):** -/
theorem verifyProgram_liftExactRaw (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (h : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32) :
    LiftExactRaw prog text := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoop ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    split at h; · cases h
    cases hmk : verifyMarkLeadersLoop (text.size / 8) insns (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      have hinv := verifyDecodeLoopWithMode_inv_exact ver text false (Or.inl rfl)
        (text.size / 8) 0 (Array.replicate (text.size / 8) none) insns (by omega) (by simp)
        (fun q _ => by
          by_cases hq : q < text.size / 8
          · simp [getElem!_pos, hq]
          · simp [getElem!_neg, hq]; rfl)
        (fun _ _ hlt => by omega) hdec
      exact {
        callImmFits := fun pc tgt hlt hslot => by
          have hle := (hinv pc (.callImm tgt) hlt hslot).2 tgt rfl; omega
        rawMatches  := fun pc insn hlt hslot => (hinv pc insn hlt hslot).1
      }

/-- **Direct End-to-End Lift Equivalence for `verifyProgram` (zero extra decode hypotheses):** -/
theorem verifyProgram_liftWithRaw_eq_sbpf (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (h : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm =
      Sbpf.runFuel prog sys fuel vm :=
  runPackedIrFuel_liftWithRaw_eq_sbpf prog text
    (verifyProgram_liftExactRaw ver text entryPc prog h hslots) sys fuel vm

/-- **Direct End-to-End Lift Equivalence for `verifyProgramWithConfig` (zero extra decode hypotheses):** -/
theorem verifyProgramWithConfig_liftWithRaw_eq_sbpf (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm =
      Sbpf.runFuel prog sys fuel vm :=
  runPackedIrFuel_liftWithRaw_eq_sbpf prog text
    (verifyProgramWithConfig_liftExactRaw ver text entryPc cfg prog h hslots) sys fuel vm

#trjitt_verify_axioms checkWindow_valid
#trjitt_verify_axioms execFastWinLoad_eq_load
#trjitt_verify_axioms execFastWinStore_eq_store
#trjitt_verify_axioms stepPackedIr_cu_le_zero
#trjitt_verify_axioms stepPackedIr_preserves_valid
#trjitt_verify_axioms packedStepSim_of_lockstep
#trjitt_verify_axioms packedStepSim_runState
#trjitt_verify_axioms verifyRawToPacked_wf
#trjitt_verify_axioms liftVerifiedProgram_wf_of_bounds
#trjitt_verify_axioms liftVerifiedProgram_wf
#trjitt_verify_axioms verifyProgram_liftWithRaw_wf
#trjitt_verify_axioms verifyProgramWithConfig_liftWithRaw_wf
#trjitt_verify_axioms runPackedIrFuel_lift_eq_sbpf
#trjitt_verify_axioms runPackedIrFuel_lift_eq_sbpf_noCallReg
#trjitt_verify_axioms verifyProgram_liftWithRaw_eq_sbpf
#trjitt_verify_axioms verifyProgramWithConfig_liftWithRaw_eq_sbpf

end Trjitt.Ir
