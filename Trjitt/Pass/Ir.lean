/-
  Trjitt.Pass.Ir
  Meter-exact sBPF v0..v3 Optimization IR, Canonical Lifting, Live Memory/Stack Window
  Capabilities, Universal 64-bit Window Subsumption, and Observational Equivalence.

  Every instruction preserves exact sBPF PC slots and Solana consensus CU metering.
  Zero external dependencies, zero `sorry`, zero `bv_decide`, zero `native_decide`.
-/

import Trjitt.SbpfSem

namespace Trjitt.Pass.Ir

open Trjitt.Sbpf

/-! ### 1. Exact 64-bit Offset & Window Arithmetic -/

/-- Sign-extend an arbitrary integer offset to `UInt64` (two's-complement wrap mod `2^64`).
    Matches `SbpfSem.lean`'s `Int64.toUInt64 (Int64.ofInt off.toInt)` definitionally. -/
@[inline] def sextInt64 (x : Int) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt x)

/-- Check that `[start, start + span)` does not wrap around 64-bit unsigned address space. -/
@[inline] def noWrap64 (start : UInt64) (span : Nat) : Bool :=
  decide (start.toNat + span < UInt64.size)

/-- Check that virtual interval `[winStart, winStart + span)` is completely disjoint from
    region `[r.vaddr, r.vaddr + r.data.size)`. -/
@[inline] def regionDisjoint (r : MemRegion) (winStart : UInt64) (span : Nat) : Bool :=
  decide (winStart.toNat + span ≤ r.vaddr.toNat ∨ r.vaddr.toNat + r.data.size ≤ winStart.toNat)

/-- Modular 64-bit homomorphism: shifting a signed offset by a non-negative `delta`
    is identical to unsigned `UInt64` addition by `UInt64.ofNat delta`. -/
theorem sextInt64_add_nat (x : Int) (d : Nat) :
    sextInt64 (x + (d : Int)) = sextInt64 x + UInt64.ofNat d := by
  apply UInt64.eq_of_toBitVec_eq
  change (BitVec.ofInt 64 (x + (d : Int))) = BitVec.ofInt 64 x + BitVec.ofNat 64 d
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast]

/-- Re-associating `baseVal + sextInt64 off` relative to window base `baseVal + sextInt64 minOff`. -/
theorem add_sextInt64_eq_winStart_add (baseVal : UInt64) (minOff off : Int) (hlo : minOff ≤ off) :
    baseVal + sextInt64 off = (baseVal + sextInt64 minOff) + UInt64.ofNat (off - minOff).toNat := by
  have hdecomp : off = minOff + ((off - minOff).toNat : Int) := by omega
  calc baseVal + sextInt64 off
      = baseVal + sextInt64 (minOff + ((off - minOff).toNat : Int)) := by rw [← hdecomp]
    _ = baseVal + (sextInt64 minOff + UInt64.ofNat (off - minOff).toNat) := by rw [sextInt64_add_nat]
    _ = (baseVal + sextInt64 minOff) + UInt64.ofNat (off - minOff).toNat := by rw [UInt64.add_assoc]

/-- Width in bytes of every `MemWidth` is in `[1, 8]`. -/
theorem memWidth_bytes_pos (w : MemWidth) : 1 ≤ w.bytes.toNat ∧ w.bytes.toNat ≤ 8 := by
  cases w <;> decide

/-- Exact `toNat` for non-wrapping `UInt64` addition. -/
theorem uint64_add_toNat_of_lt (a : UInt64) (d : Nat) (hlt : a.toNat + d < UInt64.size) :
    (a + UInt64.ofNat d).toNat = a.toNat + d := by
  have hd : d < UInt64.size := by omega
  have hof : (UInt64.ofNat d).toNat = d := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hd]
  rw [UInt64.toNat_add, hof]
  exact Nat.mod_eq_of_lt hlt

/-- Exact `toNat` for `UInt64` subtraction when `b ≤ a`. -/
theorem uint64_sub_toNat_of_le {a b : UInt64} (hle : b ≤ a) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub_of_le a b hle]

/-- **Universal 64-bit Window Subsumption Theorem (`memRegion_window_subsumes`):**
    If `[baseVal + minOff, baseVal + minOff + span)` does not wrap around 64 bits and
    translates to `some baseHostOff` in region `r`, then EVERY inner access
    `[off, off + w.bytes) ⊆ [minOff, minOff + span)` translates to
    `some (baseHostOff + (off - minOff).toNat)` with zero 64-bit wraparound hazards! -/
theorem memRegion_window_subsumes (r : MemRegion) (baseVal : UInt64)
    (minOff off : Int) (span : Nat) (w : MemWidth) (baseHostOff : Nat)
    (hspan : span < UInt64.size)
    (hnowrap : (baseVal + sextInt64 minOff).toNat + span < UInt64.size)
    (hwin : r.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) = some baseHostOff)
    (hlo : minOff ≤ off)
    (hhi : off + (w.bytes.toNat : Int) ≤ minOff + (span : Int)) :
    r.offsetOf (baseVal + sextInt64 off) w.bytes =
      some (baseHostOff + (off - minOff).toNat) := by
  let winStart := baseVal + sextInt64 minOff
  let delta := (off - minOff).toNat
  have hdelta_w : delta + w.bytes.toNat ≤ span := by omega
  have haddr_eq : baseVal + sextInt64 off = winStart + UInt64.ofNat delta :=
    add_sextInt64_eq_winStart_add baseVal minOff off hlo
  rw [haddr_eq]
  have haddr_toNat : ((baseVal + sextInt64 minOff) + UInt64.ofNat delta).toNat =
      (baseVal + sextInt64 minOff).toNat + delta :=
    uint64_add_toNat_of_lt (baseVal + sextInt64 minOff) delta (by omega)
  unfold MemRegion.offsetOf at hwin ⊢
  by_cases hge : (baseVal + sextInt64 minOff) ≥ r.vaddr
  · simp only [hge, ↓reduceIte] at hwin
    have hge_nat : r.vaddr.toNat ≤ (baseVal + sextInt64 minOff).toNat := UInt64.le_iff_toNat_le.mp hge
    have hsub_win : ((baseVal + sextInt64 minOff) - r.vaddr).toNat =
        (baseVal + sextInt64 minOff).toNat - r.vaddr.toNat :=
      uint64_sub_toNat_of_le hge
    have hspan_toNat : (UInt64.ofNat span).toNat = span := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hspan]
    rw [hspan_toNat] at hwin
    split at hwin
    · rename_i hbounds
      injection hwin with hbase
      have hge' : (baseVal + sextInt64 minOff) + UInt64.ofNat delta ≥ r.vaddr :=
        UInt64.le_iff_toNat_le.mpr (by omega)
      have hsub' : (((baseVal + sextInt64 minOff) + UInt64.ofNat delta) - r.vaddr).toNat = baseHostOff + delta := by
        rw [uint64_sub_toNat_of_le hge', haddr_toNat, ← hbase, hsub_win]
        omega
      dsimp only [winStart]
      simp only [hge', ↓reduceIte, hsub']
      have hbounds' : baseHostOff + delta + w.bytes.toNat ≤ r.data.size := by omega
      simp only [hbounds', ↓reduceIte]
      rfl
    · cases hwin
  · simp [hge] at hwin

/-- **Universal Window Disjointness Theorem:**
    If `[baseVal + minOff, baseVal + minOff + span)` does not wrap around 64 bits and is
    disjoint from region `r`, then EVERY inner access `[off, off + w.bytes) ⊆ [minOff, minOff + span)`
    misses `r` (`r.offsetOf ... = none`). -/
theorem memRegion_disjoint_offsetOf_none (r : MemRegion) (baseVal : UInt64)
    (minOff off : Int) (span : Nat) (w : MemWidth)
    (hnowrap : (baseVal + sextInt64 minOff).toNat + span < UInt64.size)
    (hdisj : regionDisjoint r (baseVal + sextInt64 minOff) span = true)
    (hlo : minOff ≤ off)
    (hhi : off + (w.bytes.toNat : Int) ≤ minOff + (span : Int)) :
    r.offsetOf (baseVal + sextInt64 off) w.bytes = none := by
  let delta := (off - minOff).toNat
  have hwpos := (memWidth_bytes_pos w).1
  have hdelta_w : delta + w.bytes.toNat ≤ span := by omega
  have haddr_eq : baseVal + sextInt64 off = (baseVal + sextInt64 minOff) + UInt64.ofNat delta :=
    add_sextInt64_eq_winStart_add baseVal minOff off hlo
  rw [haddr_eq]
  have haddr_toNat : ((baseVal + sextInt64 minOff) + UInt64.ofNat delta).toNat =
      (baseVal + sextInt64 minOff).toNat + delta :=
    uint64_add_toNat_of_lt (baseVal + sextInt64 minOff) delta (by omega)
  unfold regionDisjoint at hdisj
  simp only [decide_eq_true_eq] at hdisj
  unfold MemRegion.offsetOf
  by_cases hge : (baseVal + sextInt64 minOff) + UInt64.ofNat delta ≥ r.vaddr
  · have hge_nat : r.vaddr.toNat ≤ ((baseVal + sextInt64 minOff) + UInt64.ofNat delta).toNat :=
      UInt64.le_iff_toNat_le.mp hge
    have hsub : (((baseVal + sextInt64 minOff) + UInt64.ofNat delta) - r.vaddr).toNat =
        (baseVal + sextInt64 minOff).toNat + delta - r.vaddr.toNat := by
      rw [uint64_sub_toNat_of_le hge, haddr_toNat]
    simp only [hge, ↓reduceIte, hsub]
    have hnot : ¬ ((baseVal + sextInt64 minOff).toNat + delta - r.vaddr.toNat + w.bytes.toNat ≤ r.data.size) := by
      rcases hdisj with hleft | hright <;> omega
    simp only [hnot, ↓reduceIte]
  · simp [hge]

/-! ### 2. Direct Region Access & Verified Live Window Capabilities -/

/-- Identifier for the 4 Solana VM memory regions in exact priority order. -/
inductive MemRegionId where
  | stack | input | heap | rodata
  deriving Repr, BEq, DecidableEq, Inhabited

@[inline] def getRegion (m : GuestMem) : MemRegionId → MemRegion
  | .stack  => m.stack
  | .input  => m.input
  | .heap   => m.heap
  | .rodata => m.rodata

@[inline] def readRegionBytes (r : MemRegion) (w : MemWidth) (off : Nat) : UInt64 :=
  match w with
  | .b1 => (r.data.get! off).toUInt64
  | .b2 => (readU16LE r.data off).toUInt64
  | .b4 => (readU32LE r.data off).toUInt64
  | .b8 => readU64LE r.data off

@[inline] def writeRegionBytes (m : GuestMem) (rid : MemRegionId) (off : Nat)
    (w : MemWidth) (val : UInt64) : GuestMem :=
  match rid with
  | .stack  => { m with stack  := { m.stack  with data := writeBytesLE m.stack.data  off w val } }
  | .input  => { m with input  := { m.input  with data := writeBytesLE m.input.data  off w val } }
  | .heap   => { m with heap   := { m.heap   with data := writeBytesLE m.heap.data   off w val } }
  | .rodata => m

theorem writeBytesLE_size (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64) :
    (writeBytesLE b off w val).size = b.size := by
  cases w <;> simp [writeBytesLE, ByteArray.size_set!]

/-- Metadata equality of `GuestMem` (vaddr, data.size, writable) — invariant across all stores! -/
def MemLayoutEq (m1 m2 : GuestMem) : Prop :=
  m1.stack.vaddr = m2.stack.vaddr ∧ m1.stack.data.size = m2.stack.data.size ∧ m1.stack.writable = m2.stack.writable ∧
  m1.input.vaddr = m2.input.vaddr ∧ m1.input.data.size = m2.input.data.size ∧ m1.input.writable = m2.input.writable ∧
  m1.heap.vaddr = m2.heap.vaddr ∧ m1.heap.data.size = m2.heap.data.size ∧ m1.heap.writable = m2.heap.writable ∧
  m1.rodata.vaddr = m2.rodata.vaddr ∧ m1.rodata.data.size = m2.rodata.data.size ∧ m1.rodata.writable = m2.rodata.writable

theorem memLayoutEq_writeRegionBytes (m : GuestMem) (rid : MemRegionId) (off : Nat)
    (w : MemWidth) (val : UInt64) :
    MemLayoutEq m (writeRegionBytes m rid off w val) := by
  cases rid <;> simp [MemLayoutEq, writeRegionBytes, writeBytesLE_size]

theorem memLayoutEq_guestMem_store {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (h : m.store w vaddr val = some m') :
    MemLayoutEq m m' := by
  unfold GuestMem.store at h
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at h
    split at h
    · injection h with h; subst h; simp [MemLayoutEq, writeBytesLE_size]
    · cases h
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at h
      split at h
      · injection h with h; subst h; simp [MemLayoutEq, writeBytesLE_size]
      · cases h
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at h
        split at h
        · injection h with h; subst h; simp [MemLayoutEq, writeBytesLE_size]
        · cases h
      | none => simp [h3] at h

/-- A verified live memory window capability (in native JIT: cached host base pointer
    covering `[baseVal + minOff, baseVal + minOff + span)` without wraparound). -/
structure LiveWindow where
  region   : MemRegionId
  baseReg  : Reg
  baseVal  : UInt64
  minOff   : Int
  span     : Nat
  hostOff  : Nat
  writable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A verified live stack-frame window capability for sBPF v1/v2 dynamic `r10` frames. -/
structure LiveStackWindow where
  r10Val   : UInt64
  minOff   : Int
  span     : Nat
  hostOff  : Nat
  writable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Runtime range check establishing a `LiveWindow` capability.
    Never faults early: returns `none` on edge-of-buffer, wraparound, or overlap so the
    subsequent `fastMemLoad`/`fastMemStore*` cleanly falls back to `GuestMem.load`/`store`. -/
def checkWindow (m : GuestMem) (baseReg : Reg) (baseVal : UInt64)
    (minOff : Int) (span : Nat) (writable : Bool) : Option LiveWindow :=
  let winStart := baseVal + sextInt64 minOff
  if decide (span < UInt64.size) && noWrap64 winStart span then
    let spanU := UInt64.ofNat span
    match m.stack.offsetOf winStart spanU with
    | some off =>
      if !writable || m.stack.writable then
        some { region := .stack, baseReg, baseVal, minOff, span, hostOff := off, writable }
      else none
    | none =>
      if regionDisjoint m.stack winStart span then
        match m.input.offsetOf winStart spanU with
        | some off =>
          if !writable || m.input.writable then
            some { region := .input, baseReg, baseVal, minOff, span, hostOff := off, writable }
          else none
        | none =>
          if regionDisjoint m.input winStart span then
            match m.heap.offsetOf winStart spanU with
            | some off =>
              if !writable || m.heap.writable then
                some { region := .heap, baseReg, baseVal, minOff, span, hostOff := off, writable }
              else none
            | none =>
              if !writable && regionDisjoint m.heap winStart span then
                match m.rodata.offsetOf winStart spanU with
                | some off =>
                  some { region := .rodata, baseReg, baseVal, minOff, span, hostOff := off, writable := false }
                | none => none
              else none
          else none
      else none
  else none

/-- Runtime range check establishing a `LiveStackWindow` for `r10`.
    Since `stack` is the highest-priority region in `GuestMem`, zero disjointness checks are needed! -/
def checkStackWindow (m : GuestMem) (r10Val : UInt64)
    (minOff : Int) (span : Nat) (writable : Bool) : Option LiveStackWindow :=
  let winStart := r10Val + sextInt64 minOff
  if decide (span < UInt64.size) && noWrap64 winStart span then
    if !writable || m.stack.writable then
      match m.stack.offsetOf winStart (UInt64.ofNat span) with
      | some off => some { r10Val, minOff, span, hostOff := off, writable }
      | none => none
    else none
  else none

/-- Semantic soundness invariant of a `LiveWindow` against the current `VmState`. -/
def WinValid (vm : VmState) (w : LiveWindow) : Prop :=
  w.baseVal = vm.getReg w.baseReg ∧
  w.span < UInt64.size ∧
  (w.baseVal + sextInt64 w.minOff).toNat + w.span < UInt64.size ∧
  (getRegion vm.mem w.region).offsetOf (w.baseVal + sextInt64 w.minOff) (UInt64.ofNat w.span) = some w.hostOff ∧
  (w.writable = true → (getRegion vm.mem w.region).writable = true ∧ w.region ≠ .rodata) ∧
  (match w.region with
   | .stack  => True
   | .input  => regionDisjoint vm.mem.stack (w.baseVal + sextInt64 w.minOff) w.span = true
   | .heap   => regionDisjoint vm.mem.stack (w.baseVal + sextInt64 w.minOff) w.span = true ∧
                regionDisjoint vm.mem.input (w.baseVal + sextInt64 w.minOff) w.span = true
   | .rodata => regionDisjoint vm.mem.stack (w.baseVal + sextInt64 w.minOff) w.span = true ∧
                regionDisjoint vm.mem.input (w.baseVal + sextInt64 w.minOff) w.span = true ∧
                regionDisjoint vm.mem.heap  (w.baseVal + sextInt64 w.minOff) w.span = true)

/-- Semantic soundness invariant of a `LiveStackWindow` against the current `VmState`. -/
def StackWinValid (vm : VmState) (sw : LiveStackWindow) : Prop :=
  sw.r10Val = vm.getReg 10 ∧
  sw.span < UInt64.size ∧
  (sw.r10Val + sextInt64 sw.minOff).toNat + sw.span < UInt64.size ∧
  vm.mem.stack.offsetOf (sw.r10Val + sextInt64 sw.minOff) (UInt64.ofNat sw.span) = some sw.hostOff ∧
  (sw.writable = true → vm.mem.stack.writable = true)

theorem checkWindow_valid (vm : VmState) (baseReg : Reg) (minOff : Int) (span : Nat)
    (writable : Bool) {w : LiveWindow}
    (h : checkWindow vm.mem baseReg (vm.getReg baseReg) minOff span writable = some w) :
    WinValid vm w := by
  unfold checkWindow at h
  dsimp only at h
  by_cases hcond : (decide (span < UInt64.size) && noWrap64 (vm.getReg baseReg + sextInt64 minOff) span) = true
  · simp only [hcond, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, noWrap64] at hcond
    obtain ⟨hspan, hnowrap⟩ := hcond
    cases hst : vm.mem.stack.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
    | some off =>
      simp only [hst] at h
      split at h
      · rename_i hw; injection h with h; subst h
        refine ⟨rfl, hspan, hnowrap, hst, ?_, trivial⟩
        intro hwt
        simp only at hwt
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hw
        rcases hw with hf | hw
        · rw [hwt] at hf; cases hf
        · exact ⟨hw, fun hc => nomatch hc⟩
      · cases h
    | none =>
      simp only [hst] at h
      split at h
      · rename_i hd1
        cases hin : vm.mem.input.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
        | some off =>
          simp only [hin] at h
          split at h
          · rename_i hw; injection h with h; subst h
            refine ⟨rfl, hspan, hnowrap, hin, ?_, hd1⟩
            intro hwt
            simp only at hwt
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hw
            rcases hw with hf | hw
            · rw [hwt] at hf; cases hf
            · exact ⟨hw, fun hc => nomatch hc⟩
          · cases h
        | none =>
          simp only [hin] at h
          split at h
          · rename_i hd2
            cases hhp : vm.mem.heap.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
            | some off =>
              simp only [hhp] at h
              split at h
              · rename_i hw; injection h with h; subst h
                refine ⟨rfl, hspan, hnowrap, hhp, ?_, ⟨hd1, hd2⟩⟩
                intro hwt
                simp only at hwt
                simp only [Bool.or_eq_true, Bool.not_eq_true'] at hw
                rcases hw with hf | hw
                · rw [hwt] at hf; cases hf
                · exact ⟨hw, fun hc => nomatch hc⟩
              · cases h
            | none =>
              simp only [hhp] at h
              split at h
              · rename_i hro_cond
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hro_cond
                cases hro : vm.mem.rodata.offsetOf (vm.getReg baseReg + sextInt64 minOff) (UInt64.ofNat span) with
                | some off =>
                  simp only [hro] at h; injection h with h; subst h
                  refine ⟨rfl, hspan, hnowrap, hro, ?_, ⟨hd1, hd2, hro_cond.2⟩⟩
                  intro hf; cases hf
                | none => simp [hro] at h
              · cases h
          · cases h
      · cases h
  · simp [hcond] at h

theorem checkStackWindow_valid (vm : VmState) (minOff : Int) (span : Nat)
    (writable : Bool) {sw : LiveStackWindow}
    (h : checkStackWindow vm.mem (vm.getReg 10) minOff span writable = some sw) :
    StackWinValid vm sw := by
  unfold checkStackWindow at h
  dsimp only at h
  by_cases hcond : (decide (span < UInt64.size) && noWrap64 (vm.getReg 10 + sextInt64 minOff) span) = true
  · simp only [hcond, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, noWrap64] at hcond
    obtain ⟨hspan, hnowrap⟩ := hcond
    split at h
    · rename_i hw
      cases hst : vm.mem.stack.offsetOf (vm.getReg 10 + sextInt64 minOff) (UInt64.ofNat span) with
      | some off =>
        simp only [hst] at h; injection h with h; subst h
        refine ⟨rfl, hspan, hnowrap, hst, ?_⟩
        intro hwt
        simp only at hwt
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hw
        rcases hw with hf | hw
        · rw [hwt] at hf; cases hf
        · exact hw
      | none => simp [hst] at h
    · cases h
  · simp [hcond] at h

theorem memRegion_offsetOf_of_layout {r1 r2 : MemRegion} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.offsetOf vaddr len = r2.offsetOf vaddr len := by
  simp [MemRegion.offsetOf, hv, hsz]

theorem regionDisjoint_of_layout {r1 r2 : MemRegion} {ws : UInt64} {span : Nat}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    regionDisjoint r1 ws span = regionDisjoint r2 ws span := by
  simp [regionDisjoint, hv, hsz]

theorem winValid_of_memLayout {vm1 vm2 : VmState} {w : LiveWindow}
    (hreg : vm1.getReg w.baseReg = vm2.getReg w.baseReg)
    (hlay : MemLayoutEq vm1.mem vm2.mem)
    (hv : WinValid vm1 w) : WinValid vm2 w := by
  obtain ⟨hb, hsp, hnw, hoff, hw, hdisj⟩ := hv
  obtain ⟨hs1, hs2, hs3, hi1, hi2, hi3, hh1, hh2, hh3, hr1, hr2, hr3⟩ := hlay
  refine ⟨hb.trans hreg, hsp, hnw, ?_, ?_, ?_⟩
  · cases hrid : w.region <;> simp only [hrid, getRegion] at hoff ⊢
    · rw [← memRegion_offsetOf_of_layout hs1 hs2]; exact hoff
    · rw [← memRegion_offsetOf_of_layout hi1 hi2]; exact hoff
    · rw [← memRegion_offsetOf_of_layout hh1 hh2]; exact hoff
    · rw [← memRegion_offsetOf_of_layout hr1 hr2]; exact hoff
  · intro hwt
    obtain ⟨hw', hne⟩ := hw hwt
    refine ⟨?_, hne⟩
    cases hrid : w.region <;> simp only [hrid, getRegion] at hw' ⊢
    · rw [← hs3]; exact hw'
    · rw [← hi3]; exact hw'
    · rw [← hh3]; exact hw'
    · rw [← hr3]; exact hw'
  · cases hrid : w.region
    · trivial
    · simp only [hrid] at hdisj ⊢
      rw [← regionDisjoint_of_layout hs1 hs2]; exact hdisj
    · simp only [hrid] at hdisj ⊢
      exact ⟨by rw [← regionDisjoint_of_layout hs1 hs2]; exact hdisj.1,
             by rw [← regionDisjoint_of_layout hi1 hi2]; exact hdisj.2⟩
    · simp only [hrid] at hdisj ⊢
      exact ⟨by rw [← regionDisjoint_of_layout hs1 hs2]; exact hdisj.1,
             by rw [← regionDisjoint_of_layout hi1 hi2]; exact hdisj.2.1,
             by rw [← regionDisjoint_of_layout hh1 hh2]; exact hdisj.2.2⟩

theorem stackWinValid_of_memLayout {vm1 vm2 : VmState} {sw : LiveStackWindow}
    (hreg : vm1.getReg 10 = vm2.getReg 10)
    (hlay : MemLayoutEq vm1.mem vm2.mem)
    (hv : StackWinValid vm1 sw) : StackWinValid vm2 sw := by
  obtain ⟨hb, hsp, hnw, hoff, hw⟩ := hv
  obtain ⟨hs1, hs2, hs3, _⟩ := hlay
  refine ⟨hb.trans hreg, hsp, hnw, ?_, ?_⟩
  · rw [← memRegion_offsetOf_of_layout hs1 hs2]; exact hoff
  · intro hwt; rw [← hs3]; exact hw hwt

/-! ### 3. Fast Windowed Memory Execution & Semantic Transparency Theorems -/

/-- Execute a fast load using an active `LiveWindow` when covered, else exact slow-path `GuestMem.load`. -/
def execFastMemLoad (vm : VmState) (win : Option LiveWindow)
    (w : MemWidth) (base : Reg) (off : Int16) : Option UInt64 :=
  match win with
  | some lw =>
    if lw.baseReg == base &&
       decide (lw.minOff ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int)) then
      let hostOff := lw.hostOff + (off.toInt - lw.minOff).toNat
      some (readRegionBytes (getRegion vm.mem lw.region) w hostOff)
    else
      vm.mem.load w (vm.getReg base + sextInt64 off.toInt)
  | none =>
    vm.mem.load w (vm.getReg base + sextInt64 off.toInt)

/-- Execute a fast store using an active `LiveWindow` when covered and writable, else slow-path `GuestMem.store`. -/
def execFastMemStore (vm : VmState) (win : Option LiveWindow)
    (w : MemWidth) (base : Reg) (off : Int16) (val : UInt64) : Option GuestMem :=
  match win with
  | some lw =>
    if lw.baseReg == base && lw.writable &&
       decide (lw.minOff ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int)) then
      let hostOff := lw.hostOff + (off.toInt - lw.minOff).toNat
      some (writeRegionBytes vm.mem lw.region hostOff w val)
    else
      vm.mem.store w (vm.getReg base + sextInt64 off.toInt) val
  | none =>
    vm.mem.store w (vm.getReg base + sextInt64 off.toInt) val

/-- Execute a fast direct stack load `[r10 + off]` using `LiveStackWindow`, else slow-path `GuestMem.load`. -/
def execFastStackLoad (vm : VmState) (swin : Option LiveStackWindow)
    (w : MemWidth) (off : Int16) : Option UInt64 :=
  match swin with
  | some sw =>
    if decide (sw.minOff ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ sw.minOff + (sw.span : Int)) then
      let hostOff := sw.hostOff + (off.toInt - sw.minOff).toNat
      some (readRegionBytes vm.mem.stack w hostOff)
    else
      vm.mem.load w (vm.getReg 10 + sextInt64 off.toInt)
  | none =>
    vm.mem.load w (vm.getReg 10 + sextInt64 off.toInt)

/-- Execute a fast direct stack store `[r10 + off]` using `LiveStackWindow`, else slow-path `GuestMem.store`. -/
def execFastStackStore (vm : VmState) (swin : Option LiveStackWindow)
    (w : MemWidth) (off : Int16) (val : UInt64) : Option GuestMem :=
  match swin with
  | some sw =>
    if sw.writable &&
       decide (sw.minOff ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ sw.minOff + (sw.span : Int)) then
      let hostOff := sw.hostOff + (off.toInt - sw.minOff).toNat
      some (writeRegionBytes vm.mem .stack hostOff w val)
    else
      vm.mem.store w (vm.getReg 10 + sextInt64 off.toInt) val
  | none =>
    vm.mem.store w (vm.getReg 10 + sextInt64 off.toInt) val

/-- Helper: `GuestMem.load` in terms of `readRegionBytes`. -/
private theorem guestMem_load_eq (m : GuestMem) (w : MemWidth) (vaddr : UInt64) :
    m.load w vaddr =
      match m.stack.offsetOf vaddr w.bytes with
      | some off => some (readRegionBytes m.stack w off)
      | none =>
        match m.input.offsetOf vaddr w.bytes with
        | some off => some (readRegionBytes m.input w off)
        | none =>
          match m.heap.offsetOf vaddr w.bytes with
          | some off => some (readRegionBytes m.heap w off)
          | none =>
            match m.rodata.offsetOf vaddr w.bytes with
            | some off => some (readRegionBytes m.rodata w off)
            | none => none := by
  unfold GuestMem.load
  dsimp only
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off => cases w <;> rfl
  | none =>
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off => cases w <;> rfl
    | none =>
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off => cases w <;> rfl
      | none =>
        cases h4 : m.rodata.offsetOf vaddr w.bytes with
        | some off => cases w <;> rfl
        | none => rfl

/-- Semantic transparency: under `WinValid`, `execFastMemLoad` ALWAYS produces the exact same
    result as slow-path `GuestMem.load` (including edge-of-buffer fallback!). -/
theorem fastMemLoad_eq_slow (vm : VmState) (win : Option LiveWindow)
    (hv : ∀ lw, win = some lw → WinValid vm lw)
    (w : MemWidth) (base : Reg) (off : Int16) :
    execFastMemLoad vm win w base off =
      vm.mem.load w (vm.getReg base + sextInt64 off.toInt) := by
  unfold execFastMemLoad
  cases win with
  | none => rfl
  | some lw =>
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨hbr, hlo, hhi⟩ := hcond
      obtain ⟨hbval, hsp, hnw, hoff, _, hdisj⟩ := hv lw rfl
      subst hbr
      rw [← hbval]
      have hsub := memRegion_window_subsumes (getRegion vm.mem lw.region) lw.baseVal
        lw.minOff off.toInt lw.span w lw.hostOff hsp hnw hoff hlo hhi
      rw [guestMem_load_eq]
      cases hrid : lw.region
      · rw [hrid] at hsub; simp only [getRegion] at hsub ⊢; rw [hsub]
      · rw [hrid] at hsub hdisj; simp only [getRegion] at hsub ⊢
        have hd1 := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj hlo hhi
        rw [hd1, hsub]
      · rw [hrid] at hsub hdisj; simp only [getRegion] at hsub ⊢
        have hd1 := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj.1 hlo hhi
        have hd2 := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj.2 hlo hhi
        rw [hd1, hd2, hsub]
      · rw [hrid] at hsub hdisj; simp only [getRegion] at hsub ⊢
        have hd1 := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj.1 hlo hhi
        have hd2 := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj.2.1 hlo hhi
        have hd3 := memRegion_disjoint_offsetOf_none vm.mem.heap lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj.2.2 hlo hhi
        rw [hd1, hd2, hd3, hsub]
    · rfl

/-- Semantic transparency: under `WinValid`, `execFastMemStore` ALWAYS produces the exact same
    result as slow-path `GuestMem.store`. -/
theorem fastMemStore_eq_slow (vm : VmState) (win : Option LiveWindow)
    (hv : ∀ lw, win = some lw → WinValid vm lw)
    (w : MemWidth) (base : Reg) (off : Int16) (val : UInt64) :
    execFastMemStore vm win w base off val =
      vm.mem.store w (vm.getReg base + sextInt64 off.toInt) val := by
  unfold execFastMemStore
  cases win with
  | none => rfl
  | some lw =>
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨hbr, hwt⟩, hlo, hhi⟩ := hcond
      obtain ⟨hbval, hsp, hnw, hoff, hwr, hdisj⟩ := hv lw rfl
      obtain ⟨hregW, hnotRo⟩ := hwr hwt
      subst hbr
      rw [← hbval]
      have hsub := memRegion_window_subsumes (getRegion vm.mem lw.region) lw.baseVal
        lw.minOff off.toInt lw.span w lw.hostOff hsp hnw hoff hlo hhi
      unfold GuestMem.store
      dsimp only
      cases hrid : lw.region
      · rw [hrid] at hsub hregW; simp only [getRegion] at hsub hregW
        rw [hsub]; simp only [hregW, ↓reduceIte, writeRegionBytes]
      · rw [hrid] at hsub hregW hdisj; simp only [getRegion] at hsub hregW
        have hd1 := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj hlo hhi
        rw [hd1, hsub]; simp only [hregW, ↓reduceIte, writeRegionBytes]
      · rw [hrid] at hsub hregW hdisj; simp only [getRegion] at hsub hregW
        have hd1 := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj.1 hlo hhi
        have hd2 := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal
          lw.minOff off.toInt lw.span w hnw hdisj.2 hlo hhi
        rw [hd1, hd2, hsub]; simp only [hregW, ↓reduceIte, writeRegionBytes]
      · exact absurd hrid hnotRo
    · rfl

/-- Semantic transparency: under `StackWinValid`, `execFastStackLoad` ALWAYS produces the exact
    same result as slow-path `GuestMem.load` off `r10`. -/
theorem fastStackLoad_eq_slow (vm : VmState) (swin : Option LiveStackWindow)
    (hv : ∀ sw, swin = some sw → StackWinValid vm sw)
    (w : MemWidth) (off : Int16) :
    execFastStackLoad vm swin w off =
      vm.mem.load w (vm.getReg 10 + sextInt64 off.toInt) := by
  unfold execFastStackLoad
  cases swin with
  | none => rfl
  | some sw =>
    dsimp only
    split
    · rename_i hcond
      simp only [decide_eq_true_eq] at hcond
      obtain ⟨hlo, hhi⟩ := hcond
      obtain ⟨hr10, hsp, hnw, hoff, _⟩ := hv sw rfl
      rw [← hr10]
      have hsub := memRegion_window_subsumes vm.mem.stack sw.r10Val
        sw.minOff off.toInt sw.span w sw.hostOff hsp hnw hoff hlo hhi
      rw [guestMem_load_eq, hsub]
    · rfl

/-- Semantic transparency: under `StackWinValid`, `execFastStackStore` ALWAYS produces the exact
    same result as slow-path `GuestMem.store` off `r10`. -/
theorem fastStackStore_eq_slow (vm : VmState) (swin : Option LiveStackWindow)
    (hv : ∀ sw, swin = some sw → StackWinValid vm sw)
    (w : MemWidth) (off : Int16) (val : UInt64) :
    execFastStackStore vm swin w off val =
      vm.mem.store w (vm.getReg 10 + sextInt64 off.toInt) val := by
  unfold execFastStackStore
  cases swin with
  | none => rfl
  | some sw =>
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hwt, hlo, hhi⟩ := hcond
      obtain ⟨hr10, hsp, hnw, hoff, hwr⟩ := hv sw rfl
      have hregW := hwr hwt
      rw [← hr10]
      have hsub := memRegion_window_subsumes vm.mem.stack sw.r10Val
        sw.minOff off.toInt sw.span w sw.hostOff hsp hnw hoff hlo hhi
      unfold GuestMem.store
      dsimp only
      rw [hsub]; simp only [hregW, ↓reduceIte, writeRegionBytes]
    · rfl

/-! ### 4. Meter-Exact sBPF Optimization IR (`IrOp`, `IrProg`, `stepIr`, `runIrFuel`) -/

/-- Whether a 64-bit `AluOp` is total (never faults with `divByZeroOrOverflow`). -/
def isTotalAlu64 : AluOp → Bool
  | .div | .mod | .sdiv | .smod => false
  | _                           => true

theorem evalAlu64_total (ver : Version) (op : AluOp) (isImm : Bool) (a b : UInt64)
    (htot : isTotalAlu64 op = true) :
    ∃ v, evalAlu64 ver op isImm a b = some v := by
  cases op <;> simp [isTotalAlu64] at htot <;> simp [evalAlu64]
  · split <;> exact ⟨_, rfl⟩

/-- Fused dead-temp compare-and-branch forms replacing `[mov/alu dst ..., jcc dst ...]`. -/
inductive FusedBranch where
  | movJcc64Imm    (cond : JmpCond) (src : Reg) (target fallthrough : Nat) (imm : Int32)
  | movJcc64Reg    (cond : JmpCond) (lhs rhs : Reg) (target fallthrough : Nat)
  | movJcc32Imm    (cond : JmpCond) (src : Reg) (target fallthrough : Nat) (imm : Int32)
  | movJcc32Reg    (cond : JmpCond) (lhs rhs : Reg) (target fallthrough : Nat)
  | aluImmJcc64Imm (op : AluOp) (lhs : Reg) (aluImm : Int32) (cond : JmpCond)
                   (target fallthrough : Nat) (cmpImm : Int32)
  | aluRegJcc64Imm (op : AluOp) (lhs rhs : Reg) (cond : JmpCond)
                   (target fallthrough : Nat) (cmpImm : Int32)
  | aluImmJcc64Reg (op : AluOp) (lhs : Reg) (aluImm : Int32) (cond : JmpCond)
                   (rhs : Reg) (target fallthrough : Nat)
  | aluRegJcc64Reg (op : AluOp) (lhs rhs1 : Reg) (cond : JmpCond)
                   (rhs2 : Reg) (target fallthrough : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Memory op executed immediately after a `checkedWindow` guard. -/
inductive FastMemOp where
  | load     (w : MemWidth) (dst base : Reg) (off : Int16)
  | storeReg (w : MemWidth) (base src : Reg) (off : Int16)
  | storeImm (w : MemWidth) (base : Reg) (off : Int16) (imm : Int32)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Meter-exact sBPF v0..v3 Optimization IR instruction (slot-preserving). -/
inductive IrOp where
  /-- Canonical sBPF v0..v3 instruction (`cuCost = 1`). -/
  | sbpf (insn : Insn)
  /-- Zero-mutation CU-charging no-op (replaces identity ALU ops; default `cuCost = 1`). -/
  | nop (cuCost : Nat := 1)
  /-- Fused dead-temp compare-and-branch (`cuCost = 2`). -/
  | fusedCmpBranch (fb : FusedBranch) (cuCost : Nat := 2)
  /-- Coalesced window range check fused with its leading memory op (`cuCost = 1`). -/
  | checkedWindow (base : Reg) (minOff : Int) (span : Nat) (writable : Bool) (body : FastMemOp)
  /-- Fast load under active `LiveWindow` with exact slow-path fallback (`cuCost = 1`). -/
  | fastMemLoad (w : MemWidth) (dst base : Reg) (off : Int16)
  /-- Fast register store under active `LiveWindow` with exact slow-path fallback (`cuCost = 1`). -/
  | fastMemStoreReg (w : MemWidth) (base src : Reg) (off : Int16)
  /-- Fast immediate store under active `LiveWindow` with exact slow-path fallback (`cuCost = 1`). -/
  | fastMemStoreImm (w : MemWidth) (base : Reg) (off : Int16) (imm : Int32)
  /-- sBPF v1/v2 dynamic `r10` stack-frame bump + coalesced stack-window guard (`cuCost = 1`). -/
  | frameBump (delta : Int32) (minOff : Int) (span : Nat) (writable : Bool)
  /-- Fast direct stack-region load `[r10 + off]` under `LiveStackWindow` (`cuCost = 1`). -/
  | fastStackLoad (w : MemWidth) (dst : Reg) (off : Int16)
  /-- Fast direct stack-region register store `[r10 + off]` (`cuCost = 1`). -/
  | fastStackStoreReg (w : MemWidth) (src : Reg) (off : Int16)
  /-- Fast direct stack-region immediate store `[r10 + off]` (`cuCost = 1`). -/
  | fastStackStoreImm (w : MemWidth) (off : Int16) (imm : Int32)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Canonical CU cost of an `IrOp`. -/
def IrOp.cuCost : IrOp → Nat
  | .nop c              => c
  | .fusedCmpBranch _ c => c
  | _                   => 1

/-- Slot-preserving sBPF Optimization IR program. -/
structure IrProg where
  version  : Version
  entryPc  : Nat
  numSlots : Nat
  ops      : Array (Option IrOp)
  isLeader : Array Bool
  deriving Repr, Inhabited

/-- Canonical lifting of a `VerifiedProgram` into `IrProg` (1-to-1 slots, 1 CU per insn). -/
def liftSbpf (prog : VerifiedProgram) : IrProg where
  version  := prog.version
  entryPc  := prog.entryPc
  numSlots := prog.numSlots
  ops      := prog.insns.map (Option.map IrOp.sbpf)
  isLeader := prog.isLeader

/-- Internal IR machine state extending `VmState` with verified live window capabilities. -/
structure IrState where
  vm       : VmState
  win      : Option LiveWindow := none
  stackWin : Option LiveStackWindow := none
  deriving Inhabited

/-- Validity invariant on `IrState` maintained inductively across every `stepIr`. -/
def IrStateValid (st : IrState) : Prop :=
  (∀ lw, st.win = some lw → WinValid st.vm lw) ∧
  (∀ sw, st.stackWin = some sw → StackWinValid st.vm sw)

theorem irStateValid_init (vm : VmState) : IrStateValid { vm := vm } :=
  And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- Update register `dst` in `IrState`, invalidating any cached window pinned to `dst`. -/
@[inline] def IrState.setReg (st : IrState) (dst : Reg) (v : UInt64) (nextPc : Nat) : IrState :=
  let vm' := { st.vm.setReg dst v with pc := nextPc }
  let win' := match st.win with
    | some lw => if lw.baseReg == dst then none else some lw
    | none => none
  let swin' := if dst == 10 then none else st.stackWin
  { vm := vm', win := win', stackWin := swin' }

/-- Clear both window capabilities (at control-flow / call / syscall boundaries). -/
@[inline] def IrState.clearWins (vm : VmState) : IrState :=
  { vm := vm, win := none, stackWin := none }

/-- Evaluate a `FusedBranch` predicate against `vm`, returning `none` only if a non-total
    ALU op faults with `divByZeroOrOverflow` (never happens for total ops emitted by `peephole`). -/
def evalFusedBranch (ver : Version) (fb : FusedBranch) (vm : VmState) : Option Nat :=
  match fb with
  | .movJcc64Imm cond src tgt ft imm =>
    some (if evalJcc64 cond (vm.getReg src) (sext32To64 imm) then tgt else ft)
  | .movJcc64Reg cond lhs rhs tgt ft =>
    some (if evalJcc64 cond (vm.getReg lhs) (vm.getReg rhs) then tgt else ft)
  | .movJcc32Imm cond src tgt ft imm =>
    some (if evalJcc32 cond (vm.getReg src) (sext32To64 imm) then tgt else ft)
  | .movJcc32Reg cond lhs rhs tgt ft =>
    some (if evalJcc32 cond (vm.getReg lhs) (vm.getReg rhs) then tgt else ft)
  | .aluImmJcc64Imm op lhs aluImm cond tgt ft cmpImm =>
    match evalAlu64 ver op true (vm.getReg lhs) (sext32To64 aluImm) with
    | none => none
    | some v => some (if evalJcc64 cond v (sext32To64 cmpImm) then tgt else ft)
  | .aluRegJcc64Imm op lhs rhs cond tgt ft cmpImm =>
    match evalAlu64 ver op false (vm.getReg lhs) (vm.getReg rhs) with
    | none => none
    | some v => some (if evalJcc64 cond v (sext32To64 cmpImm) then tgt else ft)
  | .aluImmJcc64Reg op lhs aluImm cond rhs tgt ft =>
    match evalAlu64 ver op true (vm.getReg lhs) (sext32To64 aluImm) with
    | none => none
    | some v => some (if evalJcc64 cond v (vm.getReg rhs) then tgt else ft)
  | .aluRegJcc64Reg op lhs rhs1 cond rhs2 tgt ft =>
    match evalAlu64 ver op false (vm.getReg lhs) (vm.getReg rhs1) with
    | none => none
    | some v => some (if evalJcc64 cond v (vm.getReg rhs2) then tgt else ft)

/-- Single-step execution result for `stepIr`. -/
inductive IrStepOutcome where
  | cont (st : IrState)
  | contFused2 (st : IrState)  -- consumed 2 canonical sBPF instructions (2 CU, 2 fuel)
  | halt (code : ExitCode) (vm : VmState)
  deriving Inhabited

/-- Execute a `FastMemOp` under the current `st.win` (deducting 1 CU already done by caller). -/
def stepFastMemOp (body : FastMemOp) (st : IrState) (nextPc : Nat) : IrStepOutcome :=
  match body with
  | .load w dst base off =>
    match execFastMemLoad st.vm st.win w base off with
    | none => .halt .accessViolation st.vm
    | some v => .cont (st.setReg dst v nextPc)
  | .storeReg w base src off =>
    match execFastMemStore st.vm st.win w base off (st.vm.getReg src) with
    | none => .halt .accessViolation st.vm
    | some mem' => .cont { st with vm := { st.vm with mem := mem', pc := nextPc } }
  | .storeImm w base off imm =>
    match execFastMemStore st.vm st.win w base off (sext32To64 imm) with
    | none => .halt .accessViolation st.vm
    | some mem' => .cont { st with vm := { st.vm with mem := mem', pc := nextPc } }

/-- Execute one canonical lifted `Sbpf.Insn` (preserving `st.win` / `st.stackWin` across
    non-interfering ops and clearing them on control-flow / call / syscall). -/
def stepSbpfIr (prog : IrProg) (sys : SyscallHandler) (insn : Insn) (st : IrState) : IrStepOutcome :=
  let vm := { st.vm with cu := st.vm.cu - 1 }
  let st := { st with vm := vm }
  let nextPc := vm.pc + insn.slots
  match insn with
  | .alu64Imm op dst imm =>
    let b := sext32To64 imm
    match evalAlu64 prog.version op true (vm.getReg dst) b with
    | none => .halt .divByZeroOrOverflow vm
    | some v => .cont (st.setReg dst v nextPc)
  | .alu64Reg op dst src =>
    match evalAlu64 prog.version op false (vm.getReg dst) (vm.getReg src) with
    | none => .halt .divByZeroOrOverflow vm
    | some v => .cont (st.setReg dst v nextPc)
  | .alu32Imm op dst imm =>
    let b := sext32To64 imm
    match evalAlu32 prog.version op true (vm.getReg dst) b with
    | none => .halt .divByZeroOrOverflow vm
    | some v => .cont (st.setReg dst v nextPc)
  | .alu32Reg op dst src =>
    match evalAlu32 prog.version op false (vm.getReg dst) (vm.getReg src) with
    | none => .halt .divByZeroOrOverflow vm
    | some v => .cont (st.setReg dst v nextPc)
  | .endian k dst =>
    .cont (st.setReg dst (evalEndian k (vm.getReg dst)) nextPc)
  | .lddw dst imm =>
    .cont (st.setReg dst imm nextPc)
  | .ldx w dst src off =>
    let addr := vm.getReg src + sextInt64 off.toInt
    match vm.mem.load w addr with
    | none => .halt .accessViolation vm
    | some v => .cont (st.setReg dst v nextPc)
  | .stx w dst src off =>
    let addr := vm.getReg dst + sextInt64 off.toInt
    match vm.mem.store w addr (vm.getReg src) with
    | none => .halt .accessViolation vm
    | some mem' => .cont { st with vm := { vm with mem := mem', pc := nextPc } }
  | .stImm w dst off imm =>
    let addr := vm.getReg dst + sextInt64 off.toInt
    match vm.mem.store w addr (sext32To64 imm) with
    | none => .halt .accessViolation vm
    | some mem' => .cont { st with vm := { vm with mem := mem', pc := nextPc } }
  | .ja off =>
    .cont (IrState.clearWins { vm with pc := jumpTargetPc vm.pc off })
  | .jcc64Imm cond dst off imm =>
    let taken := evalJcc64 cond (vm.getReg dst) (sext32To64 imm)
    .cont (IrState.clearWins { vm with pc := if taken then jumpTargetPc vm.pc off else nextPc })
  | .jcc64Reg cond dst src off =>
    let taken := evalJcc64 cond (vm.getReg dst) (vm.getReg src)
    .cont (IrState.clearWins { vm with pc := if taken then jumpTargetPc vm.pc off else nextPc })
  | .jcc32Imm cond dst off imm =>
    let taken := evalJcc32 cond (vm.getReg dst) (sext32To64 imm)
    .cont (IrState.clearWins { vm with pc := if taken then jumpTargetPc vm.pc off else nextPc })
  | .jcc32Reg cond dst src off =>
    let taken := evalJcc32 cond (vm.getReg dst) (vm.getReg src)
    .cont (IrState.clearWins { vm with pc := if taken then jumpTargetPc vm.pc off else nextPc })
  | .callImm tgt =>
    if vm.frames.size + 1 ≥ 64 then
      .halt .callDepthExceeded vm
    else
      let frame : CallFrame := {
        savedR6 := vm.getReg 6
        savedR7 := vm.getReg 7
        savedR8 := vm.getReg 8
        savedR9 := vm.getReg 9
        savedR10 := vm.getReg 10
        returnPc := nextPc
      }
      let bump : UInt64 :=
        if prog.version.manualStackFrameBump then 0
        else if prog.version.stackFrameGaps then 8192
        else 4096
      let vm' := { vm.setReg 10 (vm.getReg 10 + bump) with
                   frames := vm.frames.push frame, pc := tgt }
      .cont (IrState.clearWins vm')
  | .callSyscall hash =>
    match sys hash { vm with pc := nextPc } with
    | .cont vm' => .cont (IrState.clearWins vm')
    | .halt c vm' => .halt c { vm' with pc := vm.pc }
  | .callReg r =>
    let vaddr := vm.getReg r
    if vaddr < 0x100000000 then .halt .invalidCallTarget vm
    else
      let off := vaddr - 0x100000000
      if off.toNat % 8 != 0 then .halt .invalidCallTarget vm
      else
        let tgt := off.toNat / 8
        if tgt ≥ prog.numSlots || prog.ops[tgt]!.isNone then
          .halt .invalidCallTarget vm
        else if vm.frames.size + 1 ≥ 64 then
          .halt .callDepthExceeded vm
        else
          let frame : CallFrame := {
            savedR6 := vm.getReg 6
            savedR7 := vm.getReg 7
            savedR8 := vm.getReg 8
            savedR9 := vm.getReg 9
            savedR10 := vm.getReg 10
            returnPc := nextPc
          }
          let bump : UInt64 :=
            if prog.version.manualStackFrameBump then 0
            else if prog.version.stackFrameGaps then 8192
            else 4096
          let vm' := { vm.setReg 10 (vm.getReg 10 + bump) with
                       frames := vm.frames.push frame, pc := tgt }
          .cont (IrState.clearWins vm')
  | .exit =>
    if vm.frames.size > 0 then
      let frame := vm.frames.back!
      let vm' := vm.setReg 6 frame.savedR6
        |>.setReg 7 frame.savedR7
        |>.setReg 8 frame.savedR8
        |>.setReg 9 frame.savedR9
        |>.setReg 10 frame.savedR10
      .cont (IrState.clearWins { vm' with frames := vm.frames.pop, pc := frame.returnPc })
    else
      .halt .ok vm

/-- Execute one IR instruction at `st.vm.pc`. -/
def stepIr (prog : IrProg) (sys : SyscallHandler) (st : IrState) : IrStepOutcome :=
  if st.vm.cu ≤ 0 then
    .halt .outOfCompute st.vm
  else if st.vm.pc ≥ prog.numSlots then
    .halt .executionOverrun { st.vm with cu := st.vm.cu - 1 }
  else
    match prog.ops[st.vm.pc]! with
    | none => .halt .invalidCallTarget st.vm
    | some op =>
      let nextPc := st.vm.pc + 1
      match op with
      | .sbpf insn => stepSbpfIr prog sys insn st
      | .nop cost =>
        let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost, pc := nextPc }
        .cont { st with vm := vm' }
      | .fusedCmpBranch fb _ =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        match evalFusedBranch prog.version fb vm1 with
        | none => .halt .divByZeroOrOverflow vm1
        | some tgtPc =>
          if vm1.cu ≤ 0 then
            .halt .outOfCompute { vm1 with pc := nextPc }
          else
            let vm2 := { vm1 with cu := vm1.cu - 1, pc := tgtPc }
            .contFused2 (IrState.clearWins vm2)
      | .checkedWindow base minOff span writable body =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        let win' := checkWindow vm1.mem base (vm1.getReg base) minOff span writable
        stepFastMemOp body { st with vm := vm1, win := win' } nextPc
      | .fastMemLoad w dst base off =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        stepFastMemOp (.load w dst base off) { st with vm := vm1 } nextPc
      | .fastMemStoreReg w base src off =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        stepFastMemOp (.storeReg w base src off) { st with vm := vm1 } nextPc
      | .fastMemStoreImm w base off imm =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        stepFastMemOp (.storeImm w base off imm) { st with vm := vm1 } nextPc
      | .frameBump delta minOff span writable =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        let newR10 := vm1.getReg 10 + sext32To64 delta
        let st1 := ({ st with vm := vm1 }).setReg 10 newR10 nextPc
        let sw' := checkStackWindow st1.vm.mem (st1.vm.getReg 10) minOff span writable
        .cont { st1 with stackWin := sw' }
      | .fastStackLoad w dst off =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        match execFastStackLoad vm1 st.stackWin w off with
        | none => .halt .accessViolation vm1
        | some v => .cont ({ st with vm := vm1 }.setReg dst v nextPc)
      | .fastStackStoreReg w src off =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        match execFastStackStore vm1 st.stackWin w off (vm1.getReg src) with
        | none => .halt .accessViolation vm1
        | some mem' => .cont { st with vm := { vm1 with mem := mem', pc := nextPc } }
      | .fastStackStoreImm w off imm =>
        let vm1 := { st.vm with cu := st.vm.cu - 1 }
        match execFastStackStore vm1 st.stackWin w off (sext32To64 imm) with
        | none => .halt .accessViolation vm1
        | some mem' => .cont { st with vm := { vm1 with mem := mem', pc := nextPc } }

/-- Structurally recursive fuel-bounded IR execution (zero `partial`).
    A 2-CU fused branch consumes 2 canonical instruction fuel units, matching `Sbpf.runFuel`
    at EVERY fuel boundary (including `fuel = 0` and `fuel = 1`). -/
def runIrState (prog : IrProg) (sys : SyscallHandler) : Nat → IrState → StepOutcome
  | 0, st => .halt .outOfCompute st.vm
  | n + 1, st =>
    match stepIr prog sys st with
    | .halt c vm' => .halt c vm'
    | .cont st'   => runIrState prog sys n st'
    | .contFused2 st' =>
      match n with
      | 0     => .halt .outOfCompute { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }
      | m + 1 => runIrState prog sys m st'

/-- Top-level IR execution starting from clean architectural `VmState` (no cached windows). -/
def runIrFuel (prog : IrProg) (sys : SyscallHandler) (fuel : Nat) (st : VmState) : StepOutcome :=
  runIrState prog sys fuel { vm := st }

/-! ### 5. Register & Array Update Helpers -/

theorem getElem_bang_set_bang_ne {α : Type} [Inhabited α] (arr : Array α) (i j : Nat) (v : α)
    (hne : j ≠ i) :
    (arr.set! i v)[j]! = arr[j]! := by
  by_cases hi : i < arr.size
  · have hset : arr.set! i v = arr.set i v hi := by
      simp [Array.set!, Array.setIfInBounds, hi]
    rw [hset]
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set i v hi).size := by rw [Array.size_set]; exact hj
      simp only [getElem!_pos, hj, hj']
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
    · have hj' : ¬ j < (arr.set i v hi).size := by rw [Array.size_set]; exact hj
      simp [getElem!_neg, hj]
  · have hset : arr.set! i v = arr := by
      simp [Array.set!, Array.setIfInBounds, hi]
    rw [hset]

theorem getElem_bang_set_bang_self {α : Type} [Inhabited α] (arr : Array α) (i : Nat) (v : α)
    (hi : i < arr.size) :
    (arr.set! i v)[i]! = v := by
  have hset : arr.set! i v = arr.set i v hi := by
    simp [Array.set!, Array.setIfInBounds, hi]
  rw [hset]
  have hi' : i < (arr.set i v hi).size := by rw [Array.size_set]; exact hi
  simp only [getElem!_pos, hi', Array.getElem_set_self]

theorem array_set_bang_size {α : Type} (arr : Array α) (i : Nat) (v : α) :
    (arr.set! i v).size = arr.size := by
  simp [Array.set!, Array.size_setIfInBounds]

theorem array_set_bang_get_bang_self {α : Type} [Inhabited α] (arr : Array α) (i : Nat) :
    arr.set! i arr[i]! = arr := by
  by_cases hi : i < arr.size
  · have hset : arr.set! i arr[i]! = arr.set i arr[i]! hi := by
      simp [Array.set!, Array.setIfInBounds, hi]
    rw [hset]
    apply Array.ext
    · simp
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [Array.getElem_set_self, getElem!_pos arr j hi]
      · rw [Array.getElem_set_ne hi hj2 (Ne.symm hji)]
  · simp [Array.set!, Array.setIfInBounds, hi]

theorem vmState_getReg_setReg_ne (vm : VmState) (dst r : Reg) (v : UInt64) (hne : r ≠ dst) :
    (vm.setReg dst v).getReg r = vm.getReg r := by
  unfold VmState.getReg VmState.setReg
  have hneNat : r.toNat ≠ dst.toNat := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  exact getElem_bang_set_bang_ne vm.regs dst.toNat r.toNat v hneNat

theorem vmState_setReg_getReg_self (vm : VmState) (r : Reg) :
    vm.setReg r (vm.getReg r) = vm := by
  cases vm with
  | mk regs pc cu frames mem =>
    simp only [VmState.setReg, VmState.getReg, array_set_bang_get_bang_self]

theorem irState_setReg_valid {st : IrState} (hv : IrStateValid st)
    (dst : Reg) (v : UInt64) (nextPc : Nat) :
    IrStateValid (st.setReg dst v nextPc) := by
  obtain ⟨hwin, hswin⟩ := hv
  refine ⟨?_, ?_⟩
  · intro lw hlw
    simp only [IrState.setReg] at hlw
    cases hw0 : st.win with
    | none => simp [hw0] at hlw
    | some lw0 =>
      simp only [hw0] at hlw
      split at hlw
      · cases hlw
      · rename_i hne
        injection hlw with hlw; subst hlw
        have hne' : lw0.baseReg ≠ dst := fun heq => hne (beq_iff_eq.mpr heq)
        have hreg : st.vm.getReg lw0.baseReg = ({ st.vm.setReg dst v with pc := nextPc } : VmState).getReg lw0.baseReg := by
          change st.vm.getReg lw0.baseReg = (st.vm.setReg dst v).getReg lw0.baseReg
          exact (vmState_getReg_setReg_ne st.vm dst lw0.baseReg v hne').symm
        exact winValid_of_memLayout hreg ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hwin lw0 hw0)
  · intro sw hsw
    simp only [IrState.setReg] at hsw
    split at hsw
    · cases hsw
    · rename_i hne
      have hne' : (10 : Reg) ≠ dst := fun heq => hne (beq_iff_eq.mpr heq.symm)
      have hreg : st.vm.getReg 10 = ({ st.vm.setReg dst v with pc := nextPc } : VmState).getReg 10 := by
        change st.vm.getReg 10 = (st.vm.setReg dst v).getReg 10
        exact (vmState_getReg_setReg_ne st.vm dst 10 v hne').symm
      exact stackWinValid_of_memLayout hreg ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hswin sw hsw)

theorem irStateValid_with_cu_pc {st : IrState} (hv : IrStateValid st) (cu' : Int64) (pc' : Nat) :
    IrStateValid { st with vm := { st.vm with cu := cu', pc := pc' } } := by
  obtain ⟨hwin, hswin⟩ := hv
  refine ⟨fun lw hlw => winValid_of_memLayout (vm1 := st.vm) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hwin lw hlw),
          fun sw hsw => stackWinValid_of_memLayout (vm1 := st.vm) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hswin sw hsw)⟩

theorem irStateValid_with_mem {st : IrState} (hv : IrStateValid st) {mem' : GuestMem} (pc' : Nat)
    (hlay : MemLayoutEq st.vm.mem mem') :
    IrStateValid { st with vm := { st.vm with mem := mem', pc := pc' } } := by
  obtain ⟨hwin, hswin⟩ := hv
  refine ⟨fun lw hlw => winValid_of_memLayout (vm1 := st.vm) rfl hlay (hwin lw hlw),
          fun sw hsw => stackWinValid_of_memLayout (vm1 := st.vm) rfl hlay (hswin sw hsw)⟩

theorem stepFastMemOp_preserves_valid {body : FastMemOp} {st st' : IrState} {nextPc : Nat}
    (hv : IrStateValid st) (hstep : stepFastMemOp body st nextPc = .cont st') :
    IrStateValid st' := by
  cases body with
  | load w dst base off =>
    simp only [stepFastMemOp] at hstep
    cases hl : execFastMemLoad st.vm st.win w base off with
    | none => simp [hl] at hstep
    | some v =>
      simp only [hl, IrStepOutcome.cont.injEq] at hstep; subst hstep
      exact irState_setReg_valid hv dst v nextPc
  | storeReg w base src off =>
    simp only [stepFastMemOp] at hstep
    cases hs : execFastMemStore st.vm st.win w base off (st.vm.getReg src) with
    | none => simp [hs] at hstep
    | some mem' =>
      simp only [hs, IrStepOutcome.cont.injEq] at hstep; subst hstep
      rw [fastMemStore_eq_slow st.vm st.win hv.1] at hs
      exact irStateValid_with_mem hv nextPc (memLayoutEq_guestMem_store hs)
  | storeImm w base off imm =>
    simp only [stepFastMemOp] at hstep
    cases hs : execFastMemStore st.vm st.win w base off (sext32To64 imm) with
    | none => simp [hs] at hstep
    | some mem' =>
      simp only [hs, IrStepOutcome.cont.injEq] at hstep; subst hstep
      rw [fastMemStore_eq_slow st.vm st.win hv.1] at hs
      exact irStateValid_with_mem hv nextPc (memLayoutEq_guestMem_store hs)

/-- Inductive preservation of `IrStateValid` across EVERY `stepIr` transition! -/
theorem stepIr_preserves_valid (prog : IrProg) (sys : SyscallHandler) {st st' : IrState}
    (hv : IrStateValid st) :
    (stepIr prog sys st = .cont st' → IrStateValid st') ∧
    (stepIr prog sys st = .contFused2 st' → IrStateValid st') := by
  have hclear : ∀ vm : VmState, IrStateValid (IrState.clearWins vm) := fun vm => irStateValid_init vm
  have hv1 : IrStateValid { st with vm := { st.vm with cu := st.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc
  constructor
  · intro hstep
    unfold stepIr at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hop : prog.ops[st.vm.pc]! with
        | none => simp [hop] at hstep
        | some op =>
          simp only [hop] at hstep
          cases op with
          | sbpf insn =>
            unfold stepSbpfIr at hstep
            cases insn with
            | alu64Imm op dst imm | alu64Reg op dst src | alu32Imm op dst imm | alu32Reg op dst src =>
              simp only at hstep
              split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact irState_setReg_valid hv1 _ _ _
            | endian k dst | lddw dst imm =>
              simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
              exact irState_setReg_valid hv1 _ _ _
            | ldx w dst src off =>
              simp only at hstep
              split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact irState_setReg_valid hv1 _ _ _
            | stx w dst src off | stImm w dst off imm =>
              simp only at hstep
              split at hstep
              · cases hstep
              · rename_i mem' hs
                simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
                exact irStateValid_with_mem hv1 _ (memLayoutEq_guestMem_store hs)
            | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
              simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hclear _
            | callImm _ =>
              simp only at hstep; split at hstep
              · cases hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hclear _
            | callSyscall hash =>
              simp only at hstep
              split at hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hclear _
              · cases hstep
            | callReg r =>
              simp only at hstep
              split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · split at hstep
                  · cases hstep
                  · split at hstep
                    · cases hstep
                    · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hclear _
            | exit =>
              simp only at hstep; split at hstep
              · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep; exact hclear _
              · cases hstep
          | nop cost =>
            simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
            exact irStateValid_with_cu_pc hv _ _
          | fusedCmpBranch fb c =>
            simp only at hstep
            split at hstep
            · cases hstep
            · split at hstep <;> cases hstep
          | checkedWindow base minOff span writable body =>
            let stW : IrState := {
              vm := { st.vm with cu := st.vm.cu - 1 }
              win := checkWindow st.vm.mem base (st.vm.getReg base) minOff span writable
              stackWin := st.stackWin
            }
            have hvw : IrStateValid stW :=
              ⟨fun lw hlw => checkWindow_valid { st.vm with cu := st.vm.cu - 1 } base minOff span writable hlw,
               hv1.2⟩
            exact stepFastMemOp_preserves_valid hvw hstep
          | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
            exact stepFastMemOp_preserves_valid hv1 hstep
          | frameBump delta minOff span writable =>
            simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
            have hv2 := irState_setReg_valid hv1 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)
            refine ⟨hv2.1, fun sw hsw => checkStackWindow_valid _ minOff span writable hsw⟩
          | fastStackLoad w dst off =>
            simp only at hstep
            split at hstep
            · cases hstep
            · simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
              exact irState_setReg_valid hv1 dst _ (st.vm.pc + 1)
          | fastStackStoreReg w src off =>
            simp only at hstep
            split at hstep
            · cases hstep
            · rename_i mem' hs
              simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
              rw [fastStackStore_eq_slow _ st.stackWin hv1.2] at hs
              exact irStateValid_with_mem hv1 (st.vm.pc + 1) (memLayoutEq_guestMem_store hs)
          | fastStackStoreImm w off imm =>
            simp only at hstep
            split at hstep
            · cases hstep
            · rename_i mem' hs
              simp only [IrStepOutcome.cont.injEq] at hstep; subst hstep
              rw [fastStackStore_eq_slow _ st.stackWin hv1.2] at hs
              exact irStateValid_with_mem hv1 (st.vm.pc + 1) (memLayoutEq_guestMem_store hs)
  · intro hstep
    unfold stepIr at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hop : prog.ops[st.vm.pc]! with
        | none => simp [hop] at hstep
        | some op =>
          simp only [hop] at hstep
          cases op with
          | fusedCmpBranch fb c =>
            simp only at hstep
            split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · simp only [IrStepOutcome.contFused2.injEq] at hstep; subst hstep
                exact hclear _
          | sbpf insn =>
            unfold stepSbpfIr at hstep
            cases insn <;> simp only at hstep
            all_goals try cases hstep
            all_goals try (split at hstep <;> cases hstep)
            · split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · split at hstep
                  · cases hstep
                  · split at hstep <;> cases hstep
          | checkedWindow _ _ _ _ body =>
            cases body <;> simp only [stepFastMemOp] at hstep <;> (split at hstep <;> cases hstep)
          | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
            simp only [stepFastMemOp] at hstep; split at hstep <;> cases hstep
          | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
            simp only at hstep; split at hstep <;> cases hstep
          | nop _ | frameBump _ _ _ _ => cases hstep

/-! ### 6. Universal Canonical Lifting Equivalence (`liftSbpf_exact`) -/

private theorem array_map_get_bang_option {α β : Type} (arr : Array (Option α)) (f : α → β) (i : Nat) :
    (arr.map (Option.map f))[i]! = Option.map f (arr[i]!) := by
  by_cases hi : i < arr.size
  · have hi' : i < (arr.map (Option.map f)).size := by simp [hi]
    rw [getElem!_pos _ i hi', getElem!_pos _ i hi, Array.getElem_map]
  · have hi' : ¬ i < (arr.map (Option.map f)).size := by simp [hi]
    rw [getElem!_neg _ i hi', getElem!_neg _ i hi]
    rfl

private theorem liftSbpf_step_exact (prog : VerifiedProgram) (sys : SyscallHandler) (st : IrState) :
    match stepIr (liftSbpf prog) sys st, stepInsn prog sys st.vm with
    | .halt c1 vm1, .halt c2 vm2 => c1 = c2 ∧ vm1 = vm2
    | .cont st',    .cont vm'    => st'.vm = vm'
    | _,            _            => False := by
  unfold stepIr stepInsn
  by_cases hcu : st.vm.cu ≤ 0
  · simp [hcu]
  · simp only [hcu, ↓reduceIte]
    by_cases hpc : st.vm.pc ≥ prog.numSlots
    · simp [liftSbpf, hpc]
    · simp only [liftSbpf, hpc, ↓reduceIte, array_map_get_bang_option]
      cases hins : prog.insns[st.vm.pc]! with
      | none => simp
      | some insn =>
        simp only [Option.map_some, stepSbpfIr]
        dsimp only [VmState.getReg, Insn.slots]
        cases insn with
        | alu64Imm op dst imm =>
          cases h : evalAlu64 prog.version op true st.vm.regs[dst.toNat]! (sext32To64 imm) <;>
            simp [h, IrState.setReg]
        | alu64Reg op dst src =>
          cases h : evalAlu64 prog.version op false st.vm.regs[dst.toNat]! st.vm.regs[src.toNat]! <;>
            simp [h, IrState.setReg]
        | alu32Imm op dst imm =>
          cases h : evalAlu32 prog.version op true st.vm.regs[dst.toNat]! (sext32To64 imm) <;>
            simp [h, IrState.setReg]
        | alu32Reg op dst src =>
          cases h : evalAlu32 prog.version op false st.vm.regs[dst.toNat]! st.vm.regs[src.toNat]! <;>
            simp [h, IrState.setReg]
        | endian k dst => simp [IrState.setReg]
        | lddw dst imm => simp [IrState.setReg]
        | ldx w dst src off =>
          simp only [sextInt64]
          cases st.vm.mem.load w (st.vm.regs[src.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) <;>
            simp [IrState.setReg]
        | stx w dst src off =>
          simp only [sextInt64]
          cases st.vm.mem.store w (st.vm.regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) st.vm.regs[src.toNat]! <;>
            simp
        | stImm w dst off imm =>
          simp only [sextInt64]
          cases st.vm.mem.store w (st.vm.regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) (sext32To64 imm) <;>
            simp
        | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
          simp [IrState.clearWins]
        | callImm _ =>
          by_cases hfr : st.vm.frames.size + 1 ≥ 64 <;> simp [hfr, IrState.clearWins]
        | callSyscall hash =>
          cases h : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } <;>
            simp [h, IrState.clearWins]
        | callReg r =>
          simp only [array_map_get_bang_option, Option.isNone_map]
          by_cases h1 : st.vm.regs[r.toNat]! < 0x100000000
          · simp [h1]
          · by_cases h2 : ((st.vm.regs[r.toNat]! - 0x100000000).toNat % 8 != 0) = true
            · simp [h1, h2]
            · by_cases h3 : ((st.vm.regs[r.toNat]! - 0x100000000).toNat / 8 ≥ prog.numSlots ||
                  prog.insns[(st.vm.regs[r.toNat]! - 0x100000000).toNat / 8]!.isNone) = true
              · simp [h1, h2, h3]
              · by_cases h4 : st.vm.frames.size + 1 ≥ 64
                · simp [h1, h2, h3, h4]
                · simp [h1, h2, h3, h4, IrState.clearWins]
        | exit =>
          by_cases hf : st.vm.frames.size > 0
          · simp [hf, IrState.clearWins]
          · simp [hf]

theorem liftSbpf_runIrState_exact (prog : VerifiedProgram) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (st : IrState),
      runIrState (liftSbpf prog) sys fuel st = Sbpf.runFuel prog sys fuel st.vm
  | 0, _ => rfl
  | n + 1, st => by
    simp only [runIrState, Sbpf.runFuel]
    have hstep := liftSbpf_step_exact prog sys st
    cases h1 : stepIr (liftSbpf prog) sys st with
    | cont st' =>
      cases h2 : stepInsn prog sys st.vm with
      | cont vm' =>
        simp only [h1, h2] at hstep
        dsimp only
        rw [liftSbpf_runIrState_exact prog sys n, hstep]
      | halt c vm' => simp only [h1, h2] at hstep
    | contFused2 st' =>
      cases h2 : stepInsn prog sys st.vm <;> simp only [h1, h2] at hstep
    | halt c1 vm1 =>
      cases h2 : stepInsn prog sys st.vm with
      | cont vm' => simp only [h1, h2] at hstep
      | halt c2 vm2 =>
        simp only [h1, h2] at hstep
        dsimp only
        rcases hstep with ⟨rfl, rfl⟩; rfl

/-- **Universal Lifting Equivalence (`liftSbpf_exact`):**
    For ALL sBPF programs `prog`, syscall handlers `sys`, fuel `fuel`, and states `st`,
    IR execution of `liftSbpf prog` is bit-for-bit identical to `Sbpf.runFuel prog`! -/
theorem liftSbpf_exact (prog : VerifiedProgram) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runIrFuel (liftSbpf prog) sys fuel st = Sbpf.runFuel prog sys fuel st :=
  liftSbpf_runIrState_exact prog sys fuel { vm := st }

/-! ### 7. Observational Equivalence (`EqExcept` & `OutcomeObsEq`) -/

/-- Two `VmState`s agree on `pc`, `cu`, `frames`, `mem`, `regs.size`, and every register
    not marked dead by `dead : Reg → Bool`. -/
def EqExcept (dead : Reg → Bool) (s1 s2 : VmState) : Prop :=
  s1.pc = s2.pc ∧
  s1.cu = s2.cu ∧
  s1.frames = s2.frames ∧
  s1.mem = s2.mem ∧
  s1.regs.size = s2.regs.size ∧
  ∀ i : Nat, i < s1.regs.size → (i < 256 → dead (UInt8.ofNat i) = false) →
    s1.regs[i]! = s2.regs[i]!

theorem EqExcept.refl (dead : Reg → Bool) (s : VmState) : EqExcept dead s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem EqExcept.of_eq {dead : Reg → Bool} {s1 s2 : VmState} (h : s1 = s2) :
    EqExcept dead s1 s2 := by
  subst h; exact EqExcept.refl dead s1

theorem EqExcept.symm {dead : Reg → Bool} {s1 s2 : VmState} (h : EqExcept dead s1 s2) :
    EqExcept dead s2 s1 := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := h
  exact ⟨hpc.symm, hcu.symm, hfr.symm, hmem.symm, hsz.symm,
    fun i hi hd => (hreg i (hsz ▸ hi) hd).symm⟩

theorem EqExcept.getReg_eq {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (r : Reg) (hlive : dead r = false) :
    s1.getReg r = s2.getReg r := by
  obtain ⟨_, _, _, _, hsz, hreg⟩ := h
  unfold VmState.getReg
  by_cases hi : r.toNat < s1.regs.size
  · have hlt256 : r.toNat < 256 := r.toBitVec.isLt
    have hof : UInt8.ofNat r.toNat = r := by
      apply UInt8.eq_of_toBitVec_eq; simp
    exact hreg r.toNat hi (fun _ => by rw [hof]; exact hlive)
  · have hi2 : ¬ r.toNat < s2.regs.size := by omega
    simp [getElem!_neg, hi, hi2]

theorem EqExcept.setReg_same {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (dst : Reg) (v : UInt64) :
    EqExcept dead (s1.setReg dst v) (s2.setReg dst v) := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := h
  refine ⟨hpc, hcu, hfr, hmem, by simp [VmState.setReg, hsz], ?_⟩
  intro i hi hd
  simp only [VmState.setReg, array_set_bang_size] at hi ⊢
  by_cases heq : i = dst.toNat
  · subst heq
    rw [getElem_bang_set_bang_self s1.regs dst.toNat v hi,
        getElem_bang_set_bang_self s2.regs dst.toNat v (hsz ▸ hi)]
  · rw [getElem_bang_set_bang_ne s1.regs dst.toNat i v heq,
        getElem_bang_set_bang_ne s2.regs dst.toNat i v heq]
    exact hreg i hi hd

/-- Overwriting the unique dead register `d` with the same value `v` restores EXACT `VmState` equality! -/
theorem EqExcept.setReg_kill {d : Reg} {s1 s2 : VmState}
    (h : EqExcept (· == d) s1 s2) (v : UInt64) :
    s1.setReg d v = s2.setReg d v := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := h
  cases s1 with | mk r1 pc1 cu1 fr1 m1 =>
  cases s2 with | mk r2 pc2 cu2 fr2 m2 =>
  simp only at hpc hcu hfr hmem hsz hreg
  subst hpc hcu hfr hmem
  simp only [VmState.setReg, VmState.mk.injEq, and_true]
  apply Array.ext
  · simp [hsz]
  · intro i hi1 hi2
    have hi1' : i < r1.size := by simpa [array_set_bang_size] using hi1
    have hi2' : i < r2.size := by simpa [array_set_bang_size] using hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    by_cases heq : i = d.toNat
    · subst heq
      rw [getElem_bang_set_bang_self r1 d.toNat v hi1',
          getElem_bang_set_bang_self r2 d.toNat v hi2']
    · rw [getElem_bang_set_bang_ne r1 d.toNat i v heq,
          getElem_bang_set_bang_ne r2 d.toNat i v heq]
      apply hreg i hi1'
      intro hlt256
      have hne : UInt8.ofNat i ≠ d := by
        intro hEq
        have : (UInt8.ofNat i).toNat = d.toNat := congrArg UInt8.toNat hEq
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256] at this
        exact heq this
      exact beq_eq_false_iff_ne.mpr hne

theorem EqExcept.setReg_kill_pc {d : Reg} {s1 s2 : VmState}
    (h : EqExcept (· == d) s1 s2) (v : UInt64) (pc' : Nat) :
    { s1.setReg d v with pc := pc' } = { s2.setReg d v with pc := pc' } := by
  rw [h.setReg_kill v]

theorem EqExcept.with_cu {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (cu' : Int64) :
    EqExcept dead { s1 with cu := cu' } { s2 with cu := cu' } := by
  obtain ⟨hpc, _, hfr, hmem, hsz, hreg⟩ := h
  exact ⟨hpc, rfl, hfr, hmem, hsz, hreg⟩

theorem EqExcept.with_pc {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (pc' : Nat) :
    EqExcept dead { s1 with pc := pc' } { s2 with pc := pc' } := by
  obtain ⟨_, hcu, hfr, hmem, hsz, hreg⟩ := h
  exact ⟨rfl, hcu, hfr, hmem, hsz, hreg⟩

theorem EqExcept.with_mem_pc {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (mem' : GuestMem) (pc' : Nat) :
    EqExcept dead { s1 with mem := mem', pc := pc' } { s2 with mem := mem', pc := pc' } := by
  obtain ⟨_, hcu, hfr, _, hsz, hreg⟩ := h
  exact ⟨rfl, hcu, hfr, rfl, hsz, hreg⟩

/-- Modifying register `d` on only one side yields `EqExcept (· == d)`. -/
theorem EqExcept.setReg_right_dead (s : VmState) (d : Reg) (v : UInt64) :
    EqExcept (· == d) (s.setReg d v) s := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [VmState.setReg], ?_⟩
  intro i hi hd
  simp only [VmState.setReg, array_set_bang_size] at hi ⊢
  have hne : i ≠ d.toNat := by
    intro heq; subst heq
    have hlt : d.toNat < 256 := d.toBitVec.isLt
    have hof : UInt8.ofNat d.toNat = d := by
      apply UInt8.eq_of_toBitVec_eq; simp
    have hf := hd hlt
    rw [hof] at hf
    simp at hf
  exact getElem_bang_set_bang_ne s.regs d.toNat i v hne

/-- Transitive observable execution equivalence on `StepOutcome`:
    - Identical halt/cont tag and exact `ExitCode`,
    - Identical remaining compute units `cu` (exact Solana consensus CU metering),
    - Identical guest memory `mem`, call stack `frames`, and `pc`,
    - On clean return (`.halt .ok`), identical return register `r0`! -/
def OutcomeObsEq : StepOutcome → StepOutcome → Prop
  | .halt c1 s1, .halt c2 s2 =>
    c1 = c2 ∧ s1.pc = s2.pc ∧ s1.cu = s2.cu ∧ s1.frames = s2.frames ∧
    s1.mem = s2.mem ∧ (c1 = .ok → s1.getReg 0 = s2.getReg 0)
  | .cont s1, .cont s2 =>
    s1.pc = s2.pc ∧ s1.cu = s2.cu ∧ s1.frames = s2.frames ∧
    s1.mem = s2.mem
  | _, _ => False

theorem OutcomeObsEq.refl (o : StepOutcome) : OutcomeObsEq o o := by
  cases o with
  | cont _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | halt _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem OutcomeObsEq.of_eq {o1 o2 : StepOutcome} (h : o1 = o2) : OutcomeObsEq o1 o2 := by
  subst h; exact OutcomeObsEq.refl o1

theorem OutcomeObsEq.symm {o1 o2 : StepOutcome} (h : OutcomeObsEq o1 o2) : OutcomeObsEq o2 o1 := by
  cases o1 with
  | cont _ =>
    cases o2 with
    | cont _ => exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    | halt _ _ => exact False.elim h
  | halt c1 _ =>
    cases o2 with
    | cont _ => exact False.elim h
    | halt c2 _ =>
      obtain ⟨hc, hpc, hcu, hfr, hmem, hr0⟩ := h
      exact ⟨hc.symm, hpc.symm, hcu.symm, hfr.symm, hmem.symm, fun hok => (hr0 (hc.trans hok)).symm⟩

theorem OutcomeObsEq.trans {o1 o2 o3 : StepOutcome}
    (h12 : OutcomeObsEq o1 o2) (h23 : OutcomeObsEq o2 o3) : OutcomeObsEq o1 o3 := by
  cases o1 with
  | cont _ =>
    cases o2 with
    | halt _ _ => exact False.elim h12
    | cont _ =>
      cases o3 with
      | halt _ _ => exact False.elim h23
      | cont _ =>
        exact ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
               h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩
  | halt c1 _ =>
    cases o2 with
    | cont _ => exact False.elim h12
    | halt c2 _ =>
      cases o3 with
      | cont _ => exact False.elim h23
      | halt c3 _ =>
        obtain ⟨hc12, hpc12, hcu12, hfr12, hmem12, hr012⟩ := h12
        obtain ⟨hc23, hpc23, hcu23, hfr23, hmem23, hr023⟩ := h23
        exact ⟨hc12.trans hc23, hpc12.trans hpc23, hcu12.trans hcu23,
               hfr12.trans hfr23, hmem12.trans hmem23,
               fun hok => (hr012 hok).trans (hr023 (hc12.symm.trans hok))⟩

theorem OutcomeObsEq.of_halt_ne_ok {dead : Reg → Bool} {c : ExitCode} {s1 s2 : VmState}
    (hne : c ≠ .ok) (h : EqExcept dead s1 s2) :
    OutcomeObsEq (.halt c s1) (.halt c s2) := by
  obtain ⟨hpc, hcu, hfr, hmem, _, _⟩ := h
  exact ⟨rfl, hpc, hcu, hfr, hmem, fun hok => absurd hok hne⟩

theorem OutcomeObsEq.of_halt_ok {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (hr0 : dead 0 = false) :
    OutcomeObsEq (.halt .ok s1) (.halt .ok s2) := by
  have hr := EqExcept.getReg_eq h 0 hr0
  obtain ⟨hpc, hcu, hfr, hmem, _, _⟩ := h
  exact ⟨rfl, hpc, hcu, hfr, hmem, fun _ => hr⟩

end Trjitt.Pass.Ir
