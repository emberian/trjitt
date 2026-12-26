import Trjitt.AxiomGate
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.PassBase
import Trjitt.Ir.OperandWf
import Trjitt.Ir.FrameOps
import Trjitt.SvmSyscalls

/-!
# Compile-Time `.rodata` Constant Load Folding (`Trjitt.Ir.RodataFold`)

When an ELF's immutable `.rodata` section (`ro : MemRegion`) is known at compile time and
unshadowed by `stack` / `input` / `heap` (`RodataPinned`), constant-address loads
(`lddw r, va; ...; ldx w d, [r + off]`, including intra-block affine pointer offsets
`add64 r, imm` / `sub64 r, imm`, register copies `mov64 r2, r1`, and chained `.rodata` pointer
loads) fold in place in 1 slot to `.alu64Imm .mov d imm32` or `.alu32Imm .mov d imm32`.

Proves:
- `foldRodata_hdr`: `ProgHeaderEq (foldRodata ro p) p` (`numSlots`, `leaders`, `version`, `cfg`,
  `entryPc`, and `rawText` preserved identically).
- `foldRodata_wf`: `PackedIrWf p → PackedIrWf (foldRodata ro p)`.
- `foldRodata_operandWf`: `OperandWf p → OperandWf (foldRodata ro p)`.
- `foldRodata_frameOps`: `FrameOpOk` preserved at every slot.
- `foldRodata_sound`: under `RodataPinned p.cfg ro vm.mem`, `RegsWf vm`, `SyscallPcWf sys`, and
  `SyscallKeepsRodata p.cfg ro sys`, `packedSemantics.runFuel (foldRodata ro p) sys fuel vm`
  is `OutcomeObsEq` to `packedSemantics.runFuel p sys fuel vm`.
- `solanaBuiltinSyscallHandler_keepsRodata`: the Solana built-in handler, whose calls go on, is a
  `SyscallKeepsRodata` handler, and `foldRodata_sound_solanaBuiltin` is `foldRodata_sound` for it
  with no premise about the handler left.
- `witness_rodata_fold`: kernel-checked non-vacuity theorem over 32-bit and affine-offset 8-bit
  `.rodata` loads.
- `witness_builtin_cont_keepsRodata`: a `sol_memset_` that continues, changes the heap and keeps
  the pin.
-/

set_option autoImplicit false

namespace Trjitt.Ir.RodataFold

open Trjitt.Sbpf
open Trjitt.Ir

/-! ## 1. Compile-Time `.rodata` Pinning Invariant & Store Preservation -/

/-- Immutable `.rodata` region `ro` is active in `m` and unshadowed by `stack`, `input`, or `heap`
    on every in-bounds `.rodata` load address. -/
structure RodataPinned (cfg : AgaveConfig) (ro : MemRegion) (m : GuestMem) : Prop where
  rodata_eq : m.rodata = ro
  no_shadow : ∀ (w : MemWidth) (vaddr : UInt64), (ro.offsetOf vaddr w.bytes).isSome = true →
    m.stack.offsetOf vaddr w.bytes = none ∧
    m.stack.offsetOfGapped cfg.stackFrameSize vaddr w.bytes = none ∧
    m.stack.isStackGapFault cfg vaddr w.bytes = false ∧
    m.input.offsetOf vaddr w.bytes = none ∧
    m.heap.offsetOf vaddr w.bytes = none

/-- Syscall handler preserves `RodataPinned` on continuation states. -/
def SyscallKeepsRodata (cfg : AgaveConfig) (ro : MemRegion) (sys : SyscallHandler) : Prop :=
  ∀ (hash : UInt32) (vm vm' : VmState),
    RodataPinned cfg ro vm.mem → sys hash vm = .cont vm' → RodataPinned cfg ro vm'.mem

/-- `defaultSyscallHandler` halts on every call, so it has no state to go on from. -/
theorem defaultSyscallHandler_never_continues (hash : UInt32) (vm vm' : VmState) :
    defaultSyscallHandler hash vm ≠ .cont vm' :=
  fun h => nomatch h

/-- The instance for the handler that only aborts. It holds because `defaultSyscallHandler` never
    continues (`defaultSyscallHandler_never_continues`), and says nothing about a handler that does:
    for one, see `solanaBuiltinSyscallHandler_keepsRodata`. -/
theorem defaultSyscallHandler_keepsRodata_abortOnly (cfg : AgaveConfig) (ro : MemRegion) :
    SyscallKeepsRodata cfg ro defaultSyscallHandler :=
  fun hash vm vm' _ h => absurd h (defaultSyscallHandler_never_continues hash vm vm')

/-- Read `w` little-endian bytes from compile-time `.rodata` region `ro` at guest address `vaddr`. -/
def readRodataVal (ro : MemRegion) (w : MemWidth) (vaddr : UInt64) : Option UInt64 :=
  match ro.offsetOf vaddr w.bytes with
  | none => none
  | some off =>
    match w with
    | .b1 => some (ro.data.get! off).toUInt64
    | .b2 => some (readU16LE ro.data off).toUInt64
    | .b4 => some (readU32LE ro.data off).toUInt64
    | .b8 => some (readU64LE ro.data off)

theorem loadWithCfg_eq_of_rodataPinned {cfg : AgaveConfig} {ro : MemRegion} {m : GuestMem}
    {w : MemWidth} {vaddr val : UInt64}
    (hpin : RodataPinned cfg ro m) (hr : readRodataVal ro w vaddr = some val) :
    m.loadWithCfg cfg w vaddr = some val := by
  unfold readRodataVal at hr
  cases hoff : ro.offsetOf vaddr w.bytes with
  | none => rw [hoff] at hr; cases hr
  | some off =>
    rw [hoff] at hr
    obtain ⟨hs1, hs2, hs3, hi, hh⟩ := hpin.no_shadow w vaddr (by simp [hoff])
    unfold GuestMem.loadWithCfg
    cases hg : cfg.enableStackFrameGaps with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      unfold GuestMem.load
      simp only [hs1, hi, hh, hpin.rodata_eq, hoff]
      cases w <;> simpa using hr
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs2, hs3, hi, hh,
        hpin.rodata_eq, hoff]
      cases w <;> simpa using hr

private theorem offsetOf_congr {r1 r2 : MemRegion} (hv : r1.vaddr = r2.vaddr)
    (hsz : r1.data.size = r2.data.size) (va len : UInt64) :
    r1.offsetOf va len = r2.offsetOf va len := by
  unfold MemRegion.offsetOf; rw [hv, hsz]

private theorem offsetOfGapped_congr {r1 r2 : MemRegion} (hv : r1.vaddr = r2.vaddr)
    (hsz : r1.data.size = r2.data.size) (fsz : Nat) (va len : UInt64) :
    r1.offsetOfGapped fsz va len = r2.offsetOfGapped fsz va len := by
  unfold MemRegion.offsetOfGapped; rw [offsetOf_congr hv hsz, hv, hsz]

private theorem isStackGapFault_congr {r1 r2 : MemRegion} (hv : r1.vaddr = r2.vaddr)
    (hsz : r1.data.size = r2.data.size) (cfg : AgaveConfig) (va len : UInt64) :
    r1.isStackGapFault cfg va len = r2.isStackGapFault cfg va len := by
  unfold MemRegion.isStackGapFault; rw [hv, hsz]

theorem rodataPinned_of_memLayoutEq {cfg : AgaveConfig} {ro : MemRegion} {m1 m2 : GuestMem}
    (hpin : RodataPinned cfg ro m1) (hlay : MemLayoutEq m1 m2) (hro : m2.rodata = m1.rodata) :
    RodataPinned cfg ro m2 where
  rodata_eq := hro.trans hpin.rodata_eq
  no_shadow := fun w va hs => by
    rcases hlay with ⟨s1, s2, _, i1, i2, _, p1, p2, _, _, _, _⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hpin.no_shadow w va hs
    exact ⟨(offsetOf_congr s1 s2 va w.bytes).symm.trans a1,
           (offsetOfGapped_congr s1 s2 cfg.stackFrameSize va w.bytes).symm.trans a2,
           (isStackGapFault_congr s1 s2 cfg va w.bytes).symm.trans a3,
           (offsetOf_congr i1 i2 va w.bytes).symm.trans a4,
           (offsetOf_congr p1 p2 va w.bytes).symm.trans a5⟩

/-- **The Solana built-in handler keeps the pin.** Its calls do go on (`sol_log_`, `sol_memcpy_`,
    `sol_memset_`, the sysvar getters, ...), and a write of theirs lands in the stack, the input, the
    heap or a further input region, never in the read-only image (`solanaBuiltin_invariants`). -/
theorem solanaBuiltinSyscallHandler_keepsRodata (c : Trjitt.SvmSyscalls.SyscallCfg)
    (cfg : AgaveConfig) (ro : MemRegion) :
    SyscallKeepsRodata cfg ro (Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler c) :=
  fun hash vm vm' hpin h =>
    have hinv := Trjitt.SvmSyscalls.solanaBuiltin_invariants c hash vm vm' h
    rodataPinned_of_memLayoutEq hpin hinv.1 hinv.2.1

private theorem storeWithCfg_rodata_eq {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth}
    {va val : UInt64} (h : m.storeWithCfg cfg w va val = some m') : m'.rodata = m.rodata := by
  unfold GuestMem.storeWithCfg at h
  split at h
  · exact guestMem_store_preserves_rodata_all h
  · dsimp only at h
    cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize va w.bytes with
    | some _ =>
      rw [h1] at h; dsimp only at h; split at h
      · injection h with h; subst h; rfl
      · cases h
    | none =>
      rw [h1] at h; dsimp only at h
      split at h; · cases h
      cases h2 : m.input.offsetOf va w.bytes with
      | some _ =>
        rw [h2] at h; dsimp only at h; split at h
        · injection h with h; subst h; rfl
        · cases h
      | none =>
        rw [h2] at h; dsimp only at h
        cases h3 : m.heap.offsetOf va w.bytes with
        | some _ =>
          rw [h3] at h; dsimp only at h; split at h
          · injection h with h; subst h; rfl
          · cases h
        | none =>
          rw [h3] at h; dsimp only at h
          split at h; · cases h
          cases h4 : m.rodata.offsetOf va w.bytes with
          | some _ => rw [h4] at h; cases h
          | none =>
            rw [h4] at h; dsimp only at h
            cases h5 : storeExtRegions m.extRegions w va val with
            | none => rw [h5] at h; cases h
            | some _ => rw [h5] at h; injection h with h; subst h; rfl

private theorem storeWithCfg_preserves_rodataPinned {cfg : AgaveConfig} {ro : MemRegion}
    {m m' : GuestMem} {w : MemWidth} {va val : UInt64}
    (hpin : RodataPinned cfg ro m) (hst : m.storeWithCfg cfg w va val = some m') :
    RodataPinned cfg ro m' :=
  rodataPinned_of_memLayoutEq hpin (memLayoutEq_guestMem_storeWithCfg hst) (storeWithCfg_rodata_eq hst)

private theorem writeRegionBytes_rodata_eq (m : GuestMem) (r : MemRegionId) (off : Nat)
    (w : MemWidth) (val : UInt64) (hnero : r ≠ .rodata) :
    (writeRegionBytes m r off w val).rodata = m.rodata := by
  cases r <;> first | rfl | exact absurd rfl hnero

private theorem execFastWinStore_preserves_rodata {cfg : AgaveConfig} {ro : MemRegion}
    {vm : VmState} {win : Option LiveWindow} {w : MemWidth} {base : Reg}
    {origOff : Int16} {delta : UInt16} {val : UInt64} {m' : GuestMem}
    (hv : ∀ lw, win = some lw → WinValid vm lw)
    (hpin : RodataPinned cfg ro vm.mem)
    (hst : execFastWinStore vm win w base origOff delta val = some m') :
    RodataPinned cfg ro m' := by
  rw [execFastWinStore_eq_store vm win hv w base origOff delta val] at hst
  exact rodataPinned_of_memLayoutEq hpin (memLayoutEq_guestMem_store hst)
    (guestMem_store_preserves_rodata_all hst)

/-! ## 2. Immediate Constant Materialization (`foldConstLoadOp`) -/

/-- Encode a loaded 64-bit constant into a 1-slot immediate move when representable. -/
def foldConstLoadOp (dst : Reg) (val : UInt64) : Option IrOpView :=
  if dst.toNat < 10 then
    let imm := Int32.ofUInt32 val.toUInt32
    if sext32To64 imm == val then
      some (.alu64Imm .mov dst imm)
    else if (sext32To64 imm).toUInt32.toUInt64 == val then
      some (.alu32Imm .mov dst imm)
    else none
  else none

theorem foldConstLoadOp_eval (ver : Version) (dst : Reg) (val a : UInt64) (op' : IrOpView)
    (h : foldConstLoadOp dst val = some op') :
    dst.toNat < 10 ∧ op'.WellFormed ∧
    ((∃ imm, op' = .alu64Imm .mov dst imm ∧ evalAlu64 ver .mov true a (sext32To64 imm) = some val) ∨
     (∃ imm, op' = .alu32Imm .mov dst imm ∧ evalAlu32 ver .mov true a (sext32To64 imm) = some val)) := by
  unfold foldConstLoadOp at h
  by_cases hd : dst.toNat < 10
  · rw [ite_eq_left hd] at h
    dsimp only at h
    split at h
    · rename_i heq
      injection h with h; subst h
      refine ⟨hd, trivial, .inl ⟨_, rfl, ?_⟩⟩
      simp [evalAlu64, beq_iff_eq.mp heq]
    · split at h
      · rename_i heq32
        injection h with h; subst h
        refine ⟨hd, trivial, .inr ⟨_, rfl, ?_⟩⟩
        simp [evalAlu32, beq_iff_eq.mp heq32]
      · cases h
  · rw [ite_eq_right hd] at h; cases h

theorem foldConstLoadOp_operandOk (ver : Version) (numSlots pc : Nat)
    (dst : Reg) (val : UInt64) (op' : IrOpView)
    (h : foldConstLoadOp dst val = some op') :
    op'.operandOk ver numSlots pc = true := by
  obtain ⟨hd, _, hcases⟩ := foldConstLoadOp_eval ver dst val 0 op' h
  have hw : wregOk dst = true := decide_eq_true hd
  rcases hcases with ⟨imm, rfl, _⟩ | ⟨imm, rfl, _⟩
  · simp [IrOpView.operandOk, hw]
  · simp [IrOpView.operandOk, hw, alu32OpOk]

theorem foldConstLoadOp_frameOpOk (ver : Version) (cfg : AgaveConfig)
    (dst : Reg) (val : UInt64) (op' : IrOpView)
    (h : foldConstLoadOp dst val = some op') :
    FrameOpOk ver cfg op' := by
  obtain ⟨_, _, hcases⟩ := foldConstLoadOp_eval ver dst val 0 op' h
  rcases hcases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> trivial

/-! ## 3. Unboxed 10-Register Constant Lattice (`ConstEnv`) -/

/-- Unboxed abstract constant environment for writable guest registers `r0..r9`. -/
structure ConstEnv where
  mask : UInt16 := 0
  r0 : UInt64 := 0
  r1 : UInt64 := 0
  r2 : UInt64 := 0
  r3 : UInt64 := 0
  r4 : UInt64 := 0
  r5 : UInt64 := 0
  r6 : UInt64 := 0
  r7 : UInt64 := 0
  r8 : UInt64 := 0
  r9 : UInt64 := 0
  deriving DecidableEq, Inhabited

def ConstEnv.top : ConstEnv := {}

@[inline] private def regBit10 : UInt8 → UInt16
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | _ => 0

@[inline] private def rawVal (e : ConstEnv) : UInt8 → UInt64
  | 0 => e.r0 | 1 => e.r1 | 2 => e.r2 | 3 => e.r3 | 4 => e.r4
  | 5 => e.r5 | 6 => e.r6 | 7 => e.r7 | 8 => e.r8 | 9 => e.r9
  | _ => 0

@[inline] private def writeRawVal (e : ConstEnv) (m : UInt16) (r : UInt8) (v : UInt64) : ConstEnv :=
  match r with
  | 0 => { e with mask := m, r0 := v }
  | 1 => { e with mask := m, r1 := v }
  | 2 => { e with mask := m, r2 := v }
  | 3 => { e with mask := m, r3 := v }
  | 4 => { e with mask := m, r4 := v }
  | 5 => { e with mask := m, r5 := v }
  | 6 => { e with mask := m, r6 := v }
  | 7 => { e with mask := m, r7 := v }
  | 8 => { e with mask := m, r8 := v }
  | _ => { e with mask := m, r9 := v }

@[inline] def ConstEnv.get? (e : ConstEnv) (r : Reg) : Option UInt64 :=
  if r.toNat < 10 && (e.mask &&& regBit10 r) != 0 then
    some (rawVal e r)
  else none

@[inline] def ConstEnv.kill (e : ConstEnv) (d : Reg) : ConstEnv :=
  if d.toNat < 10 then { e with mask := e.mask &&& ~~~(regBit10 d) } else e

@[inline] def ConstEnv.set (e : ConstEnv) (d : Reg) (v : UInt64) : ConstEnv :=
  if d.toNat < 10 then writeRawVal e (e.mask ||| regBit10 d) d v else e

/-- Semantic validity of `e : ConstEnv` against concrete `vm : VmState`. -/
def ConstEnv.Holds (e : ConstEnv) (vm : VmState) : Prop :=
  ∀ (r : Reg) (v : UInt64), e.get? r = some v → vm.getReg r = v

theorem ConstEnv.holds_top (vm : VmState) : ConstEnv.top.Holds vm := by
  intro r v h
  unfold ConstEnv.get? ConstEnv.top at h
  have hz : ((0 : UInt16) &&& regBit10 r) = 0 := by
    apply UInt16.eq_of_toBitVec_eq; simp [UInt16.toBitVec_and]
  rw [hz] at h
  simp at h

theorem ConstEnv.holds_of_regs_eq {e : ConstEnv} {vm1 vm2 : VmState}
    (hregs : vm2.regs = vm1.regs) (he : e.Holds vm1) : e.Holds vm2 := by
  intro r v hr
  unfold VmState.getReg
  rw [hregs]
  exact he r v hr

private theorem u16_and_assoc (a b c : UInt16) : (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt16.eq_of_toBitVec_eq; simp [UInt16.toBitVec_and, BitVec.and_assoc]

private theorem u16_or_and_right (a b c : UInt16) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [UInt16.toBitVec_and, UInt16.toBitVec_or, Bool.and_or_distrib_right]

private theorem u16_and_or_self (a b : UInt16) : (a &&& b) ||| b = b := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [UInt16.toBitVec_or, BitVec.getLsbD_or, UInt16.toBitVec_and, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem u16_or_zero (a : UInt16) : a ||| 0 = a := by
  apply UInt16.eq_of_toBitVec_eq; simp [UInt16.toBitVec_or]

private theorem u16_and_zero (a : UInt16) : a &&& 0 = 0 := by
  apply UInt16.eq_of_toBitVec_eq; simp [UInt16.toBitVec_and]

private theorem regBit10_fin_facts :
    ∀ (d r : Fin 10),
      (d = r →
        regBit10 (UInt8.ofNat d.val) &&& regBit10 (UInt8.ofNat r.val) = regBit10 (UInt8.ofNat r.val) ∧
        (regBit10 (UInt8.ofNat r.val) != 0) = true ∧
        ~~~(regBit10 (UInt8.ofNat d.val)) &&& regBit10 (UInt8.ofNat r.val) = 0) ∧
      (d ≠ r →
        regBit10 (UInt8.ofNat d.val) &&& regBit10 (UInt8.ofNat r.val) = 0 ∧
        ~~~(regBit10 (UInt8.ofNat d.val)) &&& regBit10 (UInt8.ofNat r.val) = regBit10 (UInt8.ofNat r.val)) := by
  decide

private theorem writeRawVal_mask (e : ConstEnv) (m : UInt16) (d : UInt8) (v : UInt64) :
    (writeRawVal e m d v).mask = m := by
  unfold writeRawVal
  split <;> rfl

private theorem rawVal_mask_update (e : ConstEnv) (m : UInt16) (r : UInt8) :
    rawVal { e with mask := m } r = rawVal e r := by
  unfold rawVal; split <;> rfl

private theorem rawVal_writeRawVal_fin :
    ∀ (d r : Fin 10) (e : ConstEnv) (m : UInt16) (v : UInt64),
      (d = r → rawVal (writeRawVal e m (UInt8.ofNat d.val) v) (UInt8.ofNat r.val) = v) ∧
      (d ≠ r → rawVal (writeRawVal e m (UInt8.ofNat d.val) v) (UInt8.ofNat r.val) =
        rawVal e (UInt8.ofNat r.val)) := by
  intro ⟨d, hd⟩ ⟨r, hr⟩ e m v
  have h1 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  have h2 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first | rfl | (exfalso; apply h; rfl) | cases h

private theorem fin10_ne_of_u8_ne {d r : UInt8} (hd : d.toNat < 10) (hr : r.toNat < 10)
    (hne : d ≠ r) : (⟨d.toNat, hd⟩ : Fin 10) ≠ ⟨r.toNat, hr⟩ :=
  fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Fin.mk.inj h)))

private theorem rawVal_writeRawVal_self (e : ConstEnv) (m : UInt16) {d : UInt8} (hd : d.toNat < 10)
    (v : UInt64) : rawVal (writeRawVal e m d v) d = v := by
  have hdf : UInt8.ofNat d.toNat = d := UInt8.ofNat_toNat
  simpa [hdf] using (rawVal_writeRawVal_fin ⟨d.toNat, hd⟩ ⟨d.toNat, hd⟩ e m v).1 rfl

private theorem rawVal_writeRawVal_ne (e : ConstEnv) (m : UInt16) {d r : UInt8}
    (hd : d.toNat < 10) (hr : r.toNat < 10) (hne : r ≠ d) (v : UInt64) :
    rawVal (writeRawVal e m d v) r = rawVal e r := by
  have hdf : UInt8.ofNat d.toNat = d := UInt8.ofNat_toNat
  have hrf : UInt8.ofNat r.toNat = r := UInt8.ofNat_toNat
  simpa [hdf, hrf] using
    (rawVal_writeRawVal_fin ⟨d.toNat, hd⟩ ⟨r.toNat, hr⟩ e m v).2 (fin10_ne_of_u8_ne hd hr (Ne.symm hne))

theorem ConstEnv.holds_kill {e : ConstEnv} {vm : VmState} (d : Reg) (val : UInt64)
    (he : e.Holds vm) : (e.kill d).Holds (vm.setReg d val) := by
  intro r v hget
  unfold ConstEnv.kill at hget
  by_cases hd : d.toNat < 10
  · rw [ite_eq_left hd] at hget
    unfold ConstEnv.get? at hget
    by_cases hr : r.toNat < 10
    · have hdf : UInt8.ofNat d.toNat = d := UInt8.ofNat_toNat
      have hrf : UInt8.ofNat r.toNat = r := UInt8.ofNat_toNat
      have hfacts := regBit10_fin_facts ⟨d.toNat, hd⟩ ⟨r.toNat, hr⟩
      by_cases heq : d = r
      · subst heq
        have hzero : ~~~(regBit10 d) &&& regBit10 d = 0 := by
          have h0 := (hfacts.1 rfl).2.2; simp only [hdf] at h0; exact h0
        rw [u16_and_assoc, hzero, u16_and_zero] at hget
        simp at hget
      · have hpres : ~~~(regBit10 d) &&& regBit10 r = regBit10 r := by
          simpa [hdf, hrf] using (hfacts.2 (fin10_ne_of_u8_ne hd hr heq)).2
        rw [u16_and_assoc, hpres, rawVal_mask_update] at hget
        rw [vmState_getReg_setReg_ne vm d r val (Ne.symm heq)]
        exact he r v hget
    · simp [hr] at hget
  · rw [ite_eq_right hd] at hget
    have hr : r.toNat < 10 := by
      unfold ConstEnv.get? at hget
      by_cases hlt : r.toNat < 10
      · exact hlt
      · simp [hlt] at hget
    have hne : r ≠ d := fun h => by subst h; exact hd hr
    rw [vmState_getReg_setReg_ne vm d r val hne]
    exact he r v hget

theorem ConstEnv.holds_set {e : ConstEnv} {vm : VmState} (d : Reg) (val : UInt64)
    (hwf : RegsWf vm) (he : e.Holds vm) : (e.set d val).Holds (vm.setReg d val) := by
  intro r v hget
  unfold ConstEnv.set at hget
  by_cases hd : d.toNat < 10
  · rw [ite_eq_left hd] at hget
    unfold ConstEnv.get? at hget
    rw [writeRawVal_mask] at hget
    by_cases hr : r.toNat < 10
    · have hdf : UInt8.ofNat d.toNat = d := UInt8.ofNat_toNat
      have hrf : UInt8.ofNat r.toNat = r := UInt8.ofNat_toNat
      have hfacts := regBit10_fin_facts ⟨d.toNat, hd⟩ ⟨r.toNat, hr⟩
      by_cases heq : d = r
      · subst heq
        have hselfAnd : regBit10 d &&& regBit10 d = regBit10 d := by
          have h0 := (hfacts.1 rfl).1; simp only [hdf] at h0; exact h0
        have hnz : (regBit10 d != 0) = true := by
          have h0 := (hfacts.1 rfl).2.1; simp only [hdf] at h0; exact h0
        rw [u16_or_and_right, hselfAnd, u16_and_or_self, rawVal_writeRawVal_self e _ hd val] at hget
        simp only [hd, decide_true, hnz, Bool.true_and, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact vmState_getReg_setReg_self vm d val (Nat.lt_of_lt_of_le hd (Nat.le_trans (by decide) hwf))
      · have hdisj : regBit10 d &&& regBit10 r = 0 := by
          simpa [hdf, hrf] using (hfacts.2 (fin10_ne_of_u8_ne hd hr heq)).1
        rw [u16_or_and_right, hdisj, u16_or_zero,
            rawVal_writeRawVal_ne e _ hd hr (Ne.symm heq) val] at hget
        rw [vmState_getReg_setReg_ne vm d r val (Ne.symm heq)]
        exact he r v hget
    · simp [hr] at hget
  · rw [ite_eq_right hd] at hget
    have hr : r.toNat < 10 := by
      unfold ConstEnv.get? at hget
      by_cases hlt : r.toNat < 10
      · exact hlt
      · simp [hlt] at hget
    have hne : r ≠ d := fun h => by subst h; exact hd hr
    rw [vmState_getReg_setReg_ne vm d r val hne]
    exact he r v hget

/-! ## 4. Single-Pass Forward `.rodata` Load Folder (`foldRodata`) -/

/-- Single-slot transfer & optional `.ldx` rewrite.
    Returns `(rewrittenOp?, fallthroughKind, outEnv)` where `fallthroughKind` is:
    - `0`: non-fallthrough or multi-slot barrier (`outEnv` unused)
    - `1`: 1-slot straight-line op scheduling `outEnv` at `pc + 1`
    - `2`: 2-slot `.lddw` scheduling `outEnv` at `pc + 2` -/
def stepFoldOp (ro : MemRegion) (ver : Version) (cur : ConstEnv) (op : IrOpView) :
    Option IrOpView × UInt8 × ConstEnv :=
  match op with
  | .lddw dst imm64 =>
    (none, 2, cur.set dst imm64)
  | .alu64Imm .mov dst imm =>
    (none, 1, cur.set dst (sext32To64 imm))
  | .alu32Imm .mov dst imm =>
    (none, 1, cur.set dst (sext32To64 imm).toUInt32.toUInt64)
  | .alu64Reg .mov dst src =>
    match cur.get? src with
    | some c => (none, 1, cur.set dst c)
    | none   => (none, 1, cur.kill dst)
  | .alu64Imm .add dst imm =>
    match cur.get? dst with
    | some c => (none, 1, cur.set dst (c + sext32To64 imm))
    | none   => (none, 1, cur.kill dst)
  | .alu64Imm .sub dst imm =>
    match cur.get? dst with
    | some c =>
      let v := if ver.swapSubImm then sext32To64 imm - c else c - sext32To64 imm
      (none, 1, cur.set dst v)
    | none => (none, 1, cur.kill dst)
  | .ldx w dst src off =>
    match cur.get? src with
    | some c =>
      match readRodataVal ro w (c + sextInt64 off.toInt) with
      | some val => (foldConstLoadOp dst val, 1, cur.set dst val)
      | none     => (none, 1, cur.kill dst)
    | none => (none, 1, cur.kill dst)
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    (none, 1, cur.kill dst)
  | .stx _ _ _ _ | .stImm _ _ _ _ | .frameBump _
  | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .checkedWindow _ _ _ _ _ | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .nop _ =>
    (none, 1, cur)
  | _ =>
    (none, 0, ConstEnv.top)

def foldRodataLoop (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow) :
    Nat → Nat → ConstEnv → ConstEnv → PackedIrProg → PackedIrProg
  | 0, _, _, _, acc => acc
  | rem + 1, pc, e0, e1, acc =>
    let cur := if !p.isLeader pc && flow.inDegOf pc == 1 then e0 else ConstEnv.top
    let (rew?, kind, outEnv) := stepFoldOp ro p.version cur (p.getSlot pc)
    let acc' := match rew? with
      | some op' => acc.setSlot pc op'
      | none     => acc
    let nextE0 := if kind == 1 then outEnv else e1
    let nextE1 := if kind == 2 then outEnv else ConstEnv.top
    foldRodataLoop ro p flow rem (pc + 1) nextE0 nextE1 acc'

/-- Fold constant-address `.rodata` loads across `p` in one linear `O(N)` pass. -/
def foldRodata (ro : MemRegion) (p : PackedIrProg) : PackedIrProg :=
  if p.slots.size == 16 * p.numSlots then
    let flow := buildExactFlow p default
    foldRodataLoop ro p flow p.numSlots 0 ConstEnv.top ConstEnv.top p
  else p

/-! ## 5. Structural Invariants (`ProgHeaderEq`, `PackedIrWf`, `OperandWf`, `FrameOpOk`) -/

private theorem foldRodataLoop_hdr (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow) :
    ∀ rem pc e0 e1 acc, ProgHeaderEq acc p →
      ProgHeaderEq (foldRodataLoop ro p flow rem pc e0 e1 acc) p
  | 0, _, _, _, _, hhdr => hhdr
  | rem + 1, pc, e0, e1, acc, hhdr => by
    unfold foldRodataLoop
    apply foldRodataLoop_hdr ro p flow rem (pc + 1)
    dsimp only
    split
    · exact hhdr.setSlot pc _
    · exact hhdr

theorem foldRodata_hdr (ro : MemRegion) (p : PackedIrProg) :
    ProgHeaderEq (foldRodata ro p) p := by
  unfold foldRodata
  split
  · exact foldRodataLoop_hdr ro p _ p.numSlots 0 _ _ p (ProgHeaderEq.refl p)
  · exact ProgHeaderEq.refl p

theorem foldRodata_wf (ro : MemRegion) (p : PackedIrProg) (hwf : PackedIrWf p) :
    PackedIrWf (foldRodata ro p) :=
  (foldRodata_hdr ro p).wf hwf

/-- Ghost trace of `(e0, e1)` entering slot `pc` in `foldRodataLoop`. -/
private def foldStateAt (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow) :
    Nat → ConstEnv × ConstEnv
  | 0 => (ConstEnv.top, ConstEnv.top)
  | pc + 1 =>
    let (e0, e1) := foldStateAt ro p flow pc
    let cur := if !p.isLeader pc && flow.inDegOf pc == 1 then e0 else ConstEnv.top
    let (_, kind, outEnv) := stepFoldOp ro p.version cur (p.getSlot pc)
    (if kind == 1 then outEnv else e1, if kind == 2 then outEnv else ConstEnv.top)

private def foldCurEnv (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow) (pc : Nat) : ConstEnv :=
  if !p.isLeader pc && flow.inDegOf pc == 1 then (foldStateAt ro p flow pc).1 else ConstEnv.top

private theorem stepFoldOp_rewrite_spec (ro : MemRegion) (ver : Version) (cur : ConstEnv)
    (op op' : IrOpView) (h : (stepFoldOp ro ver cur op).1 = some op') :
    ∃ w dst src off c val,
      op = .ldx w dst src off ∧
      cur.get? src = some c ∧
      readRodataVal ro w (c + sextInt64 off.toInt) = some val ∧
      foldConstLoadOp dst val = some op' := by
  cases op with
  | ldx w dst src off =>
    simp only [stepFoldOp] at h
    cases hc : cur.get? src with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h; dsimp only at h
      cases hr : readRodataVal ro w (c + sextInt64 off.toInt) with
      | none => rw [hr] at h; cases h
      | some val =>
        rw [hr] at h; dsimp only at h
        exact ⟨w, dst, src, off, c, val, rfl, hc, hr, h⟩
  | alu64Imm aop _ _ =>
    cases aop <;> simp only [stepFoldOp] at h <;> (try split at h) <;> cases h
  | alu64Reg aop _ _ =>
    cases aop <;> simp only [stepFoldOp] at h <;> (try split at h) <;> cases h
  | alu32Imm aop _ _ =>
    cases aop <;> simp only [stepFoldOp] at h <;> cases h
  | _ =>
    simp only [stepFoldOp] at h; cases h

private theorem foldRodataLoop_getSlot (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow)
    (hsz : p.slots.size = 16 * p.numSlots) :
    ∀ rem pc e0 e1 acc (q : Nat),
      pc + rem ≤ p.numSlots →
      acc.slots.size = p.slots.size →
      (e0, e1) = foldStateAt ro p flow pc →
      (foldRodataLoop ro p flow rem pc e0 e1 acc).getSlot q =
        if pc ≤ q ∧ q < pc + rem then
          match (stepFoldOp ro p.version (foldCurEnv ro p flow q) (p.getSlot q)).1 with
          | some op' => op'
          | none     => acc.getSlot q
        else acc.getSlot q
  | 0, pc, _, _, acc, q, _, _, _ => by
    unfold foldRodataLoop
    rw [ite_eq_right (by omega : ¬ (pc ≤ q ∧ q < pc + 0))]
  | rem + 1, pc, e0, e1, acc, q, hle, haccSz, hst => by
    unfold foldRodataLoop
    have he0 : e0 = (foldStateAt ro p flow pc).1 := (Prod.mk.inj hst).1
    have he1 : e1 = (foldStateAt ro p flow pc).2 := (Prod.mk.inj hst).2
    have hcur : (if !p.isLeader pc && flow.inDegOf pc == 1 then e0 else ConstEnv.top) =
        foldCurEnv ro p flow pc := by
      unfold foldCurEnv; rw [he0]
    let step := stepFoldOp ro p.version (foldCurEnv ro p flow pc) (p.getSlot pc)
    let acc' := match step.1 with | some op' => acc.setSlot pc op' | none => acc
    have haccSz' : acc'.slots.size = p.slots.size := by
      dsimp only [acc']; split <;> simp [haccSz]
    have hst' : (if step.2.1 == 1 then step.2.2 else e1,
                 if step.2.1 == 2 then step.2.2 else ConstEnv.top) =
        foldStateAt ro p flow (pc + 1) := by
      unfold foldStateAt
      rw [← hst]
      dsimp only [step]
      simp only [← hcur]
    simp only [hcur]
    rw [foldRodataLoop_getSlot ro p flow hsz rem (pc + 1) _ _ acc' q (by omega) haccSz' hst']
    by_cases hqpc : q = pc
    · subst hqpc
      have hin1 : ¬ (q + 1 ≤ q ∧ q < q + 1 + rem) := by omega
      have hin0 : q ≤ q ∧ q < q + (rem + 1) := by omega
      rw [ite_eq_right hin1, ite_eq_left hin0]
      dsimp only [acc', step]
      cases hs : (stepFoldOp ro p.version (foldCurEnv ro p flow q) (p.getSlot q)).1 with
      | none => rfl
      | some op' =>
        dsimp only
        obtain ⟨_, dst, _, _, _, val, _, _, _, hfold⟩ := stepFoldOp_rewrite_spec _ _ _ _ _ hs
        have hwfOp : op'.WellFormed := (foldConstLoadOp_eval p.version dst val 0 op' hfold).2.1
        exact PackedIrProg.getSlot_setSlot_self acc q op' (by omega) hwfOp
    · have heqRange : (pc + 1 ≤ q ∧ q < pc + 1 + rem) ↔ (pc ≤ q ∧ q < pc + (rem + 1)) := by omega
      have haccEq : acc'.getSlot q = acc.getSlot q := by
        dsimp only [acc']; split
        · exact PackedIrProg.getSlot_setSlot_ne acc pc q _ (Ne.symm hqpc)
        · rfl
      rw [haccEq]
      by_cases hr : pc + 1 ≤ q ∧ q < pc + 1 + rem
      · have hr' : pc ≤ q ∧ q < pc + (rem + 1) := heqRange.mp hr
        rw [ite_eq_left hr, ite_eq_left hr']
      · have hr' : ¬ (pc ≤ q ∧ q < pc + (rem + 1)) := fun h => hr (heqRange.mpr h)
        rw [ite_eq_right hr, ite_eq_right hr']

private theorem foldRodata_getSlot_cases (ro : MemRegion) (p : PackedIrProg) (q : Nat) :
    (foldRodata ro p).getSlot q = p.getSlot q ∨
    (p.slots.size = 16 * p.numSlots ∧ q < p.numSlots ∧
      ∃ w dst src off c val op',
        p.getSlot q = .ldx w dst src off ∧
        (foldCurEnv ro p (buildExactFlow p default) q).get? src = some c ∧
        readRodataVal ro w (c + sextInt64 off.toInt) = some val ∧
        foldConstLoadOp dst val = some op' ∧
        (foldRodata ro p).getSlot q = op') := by
  unfold foldRodata
  by_cases hsz : (p.slots.size == 16 * p.numSlots) = true
  · rw [ite_eq_left hsz]
    have hsz' : p.slots.size = 16 * p.numSlots := beq_iff_eq.mp hsz
    dsimp only
    rw [foldRodataLoop_getSlot ro p (buildExactFlow p default) hsz' p.numSlots 0
          ConstEnv.top ConstEnv.top p q (by omega) rfl rfl]
    by_cases hq : 0 ≤ q ∧ q < 0 + p.numSlots
    · rw [ite_eq_left hq]
      cases hs : (stepFoldOp ro p.version (foldCurEnv ro p (buildExactFlow p default) q) (p.getSlot q)).1 with
      | none => exact Or.inl rfl
      | some op' =>
        obtain ⟨w, dst, src, off, c, val, hop, hc, hr, hf⟩ := stepFoldOp_rewrite_spec _ _ _ _ _ hs
        exact Or.inr ⟨hsz', by omega, w, dst, src, off, c, val, op', hop, hc, hr, hf, rfl⟩
    · rw [ite_eq_right hq]; exact Or.inl rfl
  · rw [ite_eq_right hsz]; exact Or.inl rfl

theorem foldRodata_operandWf (ro : MemRegion) (p : PackedIrProg) (hwf : OperandWf p) :
    OperandWf (foldRodata ro p) := by
  have hhdr := foldRodata_hdr ro p
  intro pc hpc
  rw [hhdr.version_eq, hhdr.numSlots_eq]
  have hpc0 : pc < p.numSlots := hhdr.numSlots_eq ▸ hpc
  rcases foldRodata_getSlot_cases ro p pc with heq | ⟨_, _, _, dst, _, _, _, val, op', _, _, _, hf, hget⟩
  · rw [heq]; exact hwf pc hpc0
  · rw [hget]; exact foldConstLoadOp_operandOk p.version p.numSlots pc dst val op' hf

theorem foldRodata_frameOps (ro : MemRegion) (p : PackedIrProg) (pc : Nat)
    (h : FrameOpOk p.version p.cfg (p.getSlot pc)) :
    FrameOpOk (foldRodata ro p).version (foldRodata ro p).cfg ((foldRodata ro p).getSlot pc) := by
  have hhdr := foldRodata_hdr ro p
  rw [hhdr.version_eq, hhdr.cfg_eq]
  rcases foldRodata_getSlot_cases ro p pc with heq | ⟨_, _, _, dst, _, _, _, val, op', _, _, _, hf, hget⟩
  · rwa [heq]
  · rw [hget]; exact foldConstLoadOp_frameOpOk p.version p.cfg dst val op' hf

/-! ## 6. Operational Semantics Soundness (`foldRodata_sound`) -/

private def TransferSound (ro : MemRegion) (p : PackedIrProg) (cur : ConstEnv)
    (q : Nat) (outEnv : ConstEnv) : Prop :=
  ∀ (sys : SyscallHandler) (st st' : PackedIrState),
    cur.Holds st.vm → RegsWf st.vm → RodataPinned p.cfg ro st.vm.mem →
    (stepOpView p sys (p.getSlot q) { st with coldMidBlock := false } false = .cont st' →
      outEnv.Holds st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot q) { st with coldMidBlock := false } false = .contSpan e st' sv →
      outEnv.Holds st'.vm)

private theorem uint8_ne_ten_of_lt {r : Reg} (hr : r.toNat < 10) : r ≠ 10 :=
  fun h => by subst h; exact absurd hr (by decide)

private theorem holds_frameBump {cur : ConstEnv} {vm : VmState} (delta : Int32)
    (hcur : cur.Holds vm) : cur.Holds (vm.setReg 10 (vm.getReg 10 + sext32To64 delta)) := by
  intro r v hr
  have hlt : r.toNat < 10 := by
    unfold ConstEnv.get? at hr
    by_cases h : r.toNat < 10
    · exact h
    · simp [h] at hr
  rw [vmState_getReg_setReg_ne vm 10 r _ (uint8_ne_ten_of_lt hlt)]
  exact hcur r v hr

private theorem triple_snd {α β γ : Type} {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (h : (a1, b1, c1) = (a2, b2, c2)) : b1 = b2 :=
  (Prod.mk.inj (Prod.mk.inj h).2).1

private theorem triple_thd {α β γ : Type} {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (h : (a1, b1, c1) = (a2, b2, c2)) : c2 = c1 :=
  (Prod.mk.inj (Prod.mk.inj h).2).2.symm

private theorem stepFoldOp_kind1_sound (ro : MemRegion) (p : PackedIrProg) (cur : ConstEnv)
    (q : Nat) (rew? : Option IrOpView) (outEnv : ConstEnv)
    (hs : stepFoldOp ro p.version cur (p.getSlot q) = (rew?, 1, outEnv)) :
    HasFlowEdge p q (q + 1) ∧ TransferSound ro p cur q outEnv := by
  have noSpan : ∀ {env : ConstEnv} {code : ExitCode} {vm' : VmState} {st' : PackedIrState},
      (PackedStepOutcome.halt code vm' = .cont st' → env.Holds st'.vm) ∧
      (∀ e sv, PackedStepOutcome.halt code vm' = .contSpan e st' sv → env.Holds st'.vm) :=
    ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
  generalize hop : p.getSlot q = op at hs
  cases op with
  | empty | lddw _ _ | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
  | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | callImm _ | callSyscall _ | callReg _ | exit
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ | macroOp _ _ _ _ _ _ _ _ _ _ =>
    simp only [stepFoldOp] at hs; exact absurd (triple_snd hs) (by decide)
  | alu64Imm aop dst imm =>
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur hwf _ => ?_⟩
    rw [hop]
    cases aop with
    | mov =>
      simp only [stepFoldOp] at hs; rw [triple_thd hs]
      simp only [stepOpView, evalAlu64]
      refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h
      exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst (sext32To64 imm)) rfl
        (ConstEnv.holds_set dst _ hwf hcur)
    | add =>
      simp only [stepFoldOp] at hs
      cases hc : cur.get? dst with
      | some c =>
        rw [hc] at hs; rw [triple_thd hs]
        have hval : ({ st.vm with cu := st.vm.cu - 1 }).getReg dst = c := hcur dst c hc
        simp only [stepOpView, evalAlu64, hval]
        refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst (c + sext32To64 imm)) rfl
          (ConstEnv.holds_set dst _ hwf hcur)
      | none =>
        rw [hc] at hs; rw [triple_thd hs]
        simp only [stepOpView, evalAlu64]
        refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
          (ConstEnv.holds_kill dst _ hcur)
    | sub =>
      simp only [stepFoldOp] at hs
      cases hc : cur.get? dst with
      | some c =>
        rw [hc] at hs; rw [triple_thd hs]
        have hval : ({ st.vm with cu := st.vm.cu - 1 }).getReg dst = c := hcur dst c hc
        simp only [stepOpView, evalAlu64, Bool.true_and, hval]
        cases p.version.swapSubImm <;>
          (refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩;
           injection h with h; subst h;
           exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
             (ConstEnv.holds_set dst _ hwf hcur))
      | none =>
        rw [hc] at hs; rw [triple_thd hs]
        simp only [stepOpView, evalAlu64, Bool.true_and]
        cases p.version.swapSubImm <;>
          (refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩;
           injection h with h; subst h;
           exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
             (ConstEnv.holds_kill dst _ hcur))
    | _ =>
      simp only [stepFoldOp] at hs; rw [triple_thd hs]
      simp only [stepOpView]; split
      · exact noSpan
      · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
          (ConstEnv.holds_kill dst _ hcur)
  | alu64Reg aop dst src =>
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur hwf _ => ?_⟩
    rw [hop]
    cases aop with
    | mov =>
      simp only [stepFoldOp] at hs
      cases hc : cur.get? src with
      | some c =>
        rw [hc] at hs; rw [triple_thd hs]
        have hval : ({ st.vm with cu := st.vm.cu - 1 }).getReg src = c := hcur src c hc
        simp only [stepOpView, evalAlu64, hval]
        refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst c) rfl
          (ConstEnv.holds_set dst _ hwf hcur)
      | none =>
        rw [hc] at hs; rw [triple_thd hs]
        simp only [stepOpView, evalAlu64]
        refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
          (ConstEnv.holds_kill dst _ hcur)
    | _ =>
      simp only [stepFoldOp] at hs; rw [triple_thd hs]
      simp only [stepOpView]; split
      · exact noSpan
      · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
          (ConstEnv.holds_kill dst _ hcur)
  | alu32Imm aop dst imm =>
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur hwf _ => ?_⟩
    rw [hop]
    cases aop with
    | mov =>
      simp only [stepFoldOp] at hs; rw [triple_thd hs]
      simp only [stepOpView, evalAlu32, Bool.not_true, Bool.false_and, ↓reduceIte]
      refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h
      exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
        (ConstEnv.holds_set dst _ hwf hcur)
    | _ =>
      simp only [stepFoldOp] at hs; rw [triple_thd hs]
      simp only [stepOpView]; split
      · exact noSpan
      · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
          (ConstEnv.holds_kill dst _ hcur)
  | alu32Reg _ dst _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepFoldOp] at hs; rw [triple_thd hs]
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur _ _ => ?_⟩
    rw [hop]; simp only [stepOpView]; split
    · exact noSpan
    · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h
      exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
        (ConstEnv.holds_kill dst _ hcur)
  | endian _ dst =>
    simp only [stepFoldOp] at hs; rw [triple_thd hs]
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur _ _ => ?_⟩
    rw [hop]; simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h
    exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
      (ConstEnv.holds_kill dst _ hcur)
  | ldx w dst src off =>
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur hwf hpin => ?_⟩
    rw [hop]
    simp only [stepFoldOp] at hs
    cases hc : cur.get? src with
    | some c =>
      rw [hc] at hs; dsimp only at hs
      cases hr : readRodataVal ro w (c + sextInt64 off.toInt) with
      | some val =>
        rw [hr] at hs; rw [triple_thd hs]
        have hsrc : ({ st.vm with cu := st.vm.cu - 1 }).getReg src = c := hcur src c hc
        have hld : st.vm.mem.loadWithCfg p.cfg w (c + sextInt64 off.toInt) = some val :=
          loadWithCfg_eq_of_rodataPinned hpin hr
        simp only [stepOpView, hsrc, hld]
        refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst val) rfl
          (ConstEnv.holds_set dst val hwf hcur)
      | none =>
        rw [hr] at hs; rw [triple_thd hs]
        simp only [stepOpView]; split
        · exact noSpan
        · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
          injection h with h; subst h
          exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
            (ConstEnv.holds_kill dst _ hcur)
    | none =>
      rw [hc] at hs; rw [triple_thd hs]
      simp only [stepOpView]; split
      · exact noSpan
      · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst _) rfl
          (ConstEnv.holds_kill dst _ hcur)
  | frameBump delta =>
    simp only [stepFoldOp] at hs; rw [triple_thd hs]
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur _ _ => ?_⟩
    rw [hop]; simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h
    exact ConstEnv.holds_of_regs_eq
      (vm1 := ({ st.vm with cu := st.vm.cu - 1 }).setReg 10 (({ st.vm with cu := st.vm.cu - 1 }).getReg 10 + sext32To64 delta))
      rfl (holds_frameBump delta hcur)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepFoldOp] at hs; rw [triple_thd hs]
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur _ _ => ?_⟩
    rw [hop]; simp only [stepOpView]; split
    · exact noSpan
    · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h
      exact ConstEnv.holds_of_regs_eq rfl hcur
  | checkedWindow _ _ _ _ _ =>
    simp only [stepFoldOp] at hs; rw [triple_thd hs]
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur _ _ => ?_⟩
    rw [hop]; simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact ConstEnv.holds_of_regs_eq rfl hcur
  | nop _ =>
    simp only [stepFoldOp] at hs; rw [triple_thd hs]
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur _ _ => ?_⟩
    rw [hop]; simp only [stepOpView, stepMacroFixed, stepMacroCond]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact ConstEnv.holds_of_regs_eq rfl hcur
      cases h
    · split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact ConstEnv.holds_of_regs_eq rfl hcur

private theorem stepFoldOp_kind2_sound (ro : MemRegion) (p : PackedIrProg) (cur : ConstEnv)
    (q : Nat) (rew? : Option IrOpView) (outEnv : ConstEnv)
    (hs : stepFoldOp ro p.version cur (p.getSlot q) = (rew?, 2, outEnv)) :
    HasFlowEdge p q (q + 2) ∧ TransferSound ro p cur q outEnv := by
  generalize hop : p.getSlot q = op at hs
  cases op with
  | lddw dst imm64 =>
    simp only [stepFoldOp] at hs; rw [triple_thd hs]
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan], fun sys st st' hcur hwf _ => ?_⟩
    rw [hop]; simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h
    exact ConstEnv.holds_of_regs_eq (vm1 := { st.vm with cu := st.vm.cu - 1 }.setReg dst imm64) rfl
      (ConstEnv.holds_set dst imm64 hwf hcur)
  | alu64Imm aop _ _ =>
    cases aop <;> simp only [stepFoldOp] at hs <;> (try split at hs) <;> exact absurd (triple_snd hs) (by decide)
  | alu64Reg aop _ _ =>
    cases aop <;> simp only [stepFoldOp] at hs <;> (try split at hs) <;> exact absurd (triple_snd hs) (by decide)
  | alu32Imm aop _ _ =>
    cases aop <;> simp only [stepFoldOp] at hs <;> exact absurd (triple_snd hs) (by decide)
  | ldx _ _ _ _ =>
    simp only [stepFoldOp] at hs
    split at hs
    · split at hs <;> exact absurd (triple_snd hs) (by decide)
    · exact absurd (triple_snd hs) (by decide)
  | _ =>
    simp only [stepFoldOp] at hs; exact absurd (triple_snd hs) (by decide)

private theorem foldStateAt_sound (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow) :
    ∀ pc,
      let (e0, e1) := foldStateAt ro p flow pc
      (e0 = ConstEnv.top ∨ ∃ q < pc, HasFlowEdge p q pc ∧ TransferSound ro p (foldCurEnv ro p flow q) q e0) ∧
      (e1 = ConstEnv.top ∨ ∃ q < pc, HasFlowEdge p q (pc + 1) ∧ TransferSound ro p (foldCurEnv ro p flow q) q e1)
  | 0 => ⟨Or.inl rfl, Or.inl rfl⟩
  | pc + 1 => by
    have ⟨ih0, ih1⟩ := foldStateAt_sound ro p flow pc
    unfold foldStateAt
    cases hfs : foldStateAt ro p flow pc with
    | mk e0 e1 =>
      rw [hfs] at ih0 ih1
      dsimp only at ih0 ih1 ⊢
      have hcurEq : (if !p.isLeader pc && flow.inDegOf pc == 1 then e0 else ConstEnv.top) =
          foldCurEnv ro p flow pc := by
        unfold foldCurEnv; rw [hfs]
      rw [hcurEq]
      cases hs : stepFoldOp ro p.version (foldCurEnv ro p flow pc) (p.getSlot pc) with
      | mk rew rest =>
        cases rest with
        | mk kind outEnv =>
          dsimp only
          refine ⟨?_, ?_⟩
          · by_cases hk1 : (kind == 1) = true
            · rw [ite_eq_left hk1]
              have hk1' : kind = 1 := beq_iff_eq.mp hk1
              subst hk1'
              exact Or.inr ⟨pc, Nat.lt_succ_self pc, stepFoldOp_kind1_sound ro p _ pc rew outEnv hs⟩
            · rw [ite_eq_right hk1]
              rcases ih1 with htop | ⟨q, hq, hedge, htr⟩
              · exact Or.inl htop
              · exact Or.inr ⟨q, Nat.lt_succ_of_lt hq, hedge, htr⟩
          · by_cases hk2 : (kind == 2) = true
            · rw [ite_eq_left hk2]
              have hk2' : kind = 2 := beq_iff_eq.mp hk2
              subst hk2'
              exact Or.inr ⟨pc, Nat.lt_succ_self pc, stepFoldOp_kind2_sound ro p _ pc rew outEnv hs⟩
            · rw [ite_eq_right hk2]
              exact Or.inl rfl

private theorem foldCurEnv_sound (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow) (tgt : Nat) :
    foldCurEnv ro p flow tgt = ConstEnv.top ∨
    (p.isLeader tgt = false ∧ flow.inDegOf tgt = 1 ∧
      ∃ q < tgt, HasFlowEdge p q tgt ∧
        TransferSound ro p (foldCurEnv ro p flow q) q (foldCurEnv ro p flow tgt)) := by
  unfold foldCurEnv
  by_cases hc : (!p.isLeader tgt && flow.inDegOf tgt == 1) = true
  · rw [ite_eq_left hc]
    have hc' := (Bool.and_eq_true _ _).mp hc
    have hlead : p.isLeader tgt = false := by
      cases hl : p.isLeader tgt
      · rfl
      · rw [hl] at hc'; cases hc'.1
    have hdeg : flow.inDegOf tgt = 1 := beq_iff_eq.mp hc'.2
    rcases (foldStateAt_sound ro p flow tgt).1 with htop | ⟨q, hq, hedge, htr⟩
    · exact Or.inl htop
    · exact Or.inr ⟨hlead, hdeg, q, hq, hedge, htr⟩
  · rw [ite_eq_right hc]
    exact Or.inl rfl

private theorem stepOpView_preserves_rodataPinned (prog : PackedIrProg) (sys : SyscallHandler)
    (ro : MemRegion) (hsysRo : SyscallKeepsRodata prog.cfg ro sys)
    (op : IrOpView) {st st' : PackedIrState} (coldNext : Bool)
    (hv : PackedIrStateValid st) (hpin : RodataPinned prog.cfg ro st.vm.mem) :
    (stepOpView prog sys op st coldNext = .cont st' → RodataPinned prog.cfg ro st'.vm.mem) ∧
    (∀ e sv, stepOpView prog sys op st coldNext = .contSpan e st' sv → RodataPinned prog.cfg ro st'.vm.mem) := by
  have noCont : ∀ {code : ExitCode} {vm' : VmState},
      (PackedStepOutcome.halt code vm' = .cont st' → RodataPinned prog.cfg ro st'.vm.mem) ∧
      (∀ e sv, PackedStepOutcome.halt code vm' = .contSpan e st' sv → RodataPinned prog.cfg ro st'.vm.mem) :=
    ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
      RodataPinned prog.cfg ro nextSt.vm.mem →
      (stepMacroCond st cost oocPc nextSt = .cont st' → RodataPinned prog.cfg ro st'.vm.mem) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → RodataPinned prog.cfg ro st'.vm.mem) := by
    intro cost oocPc nextSt hp
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact hp
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact hp
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code fvm memAt = .cont st' → RodataPinned prog.cfg ro st'.vm.mem) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code fvm memAt = .contSpan e st' sv → RodataPinned prog.cfg ro st'.vm.mem) := by
    intro _ _ _ _
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  cases op with
  | empty => exact noCont
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact noCont
    · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h; exact hpin
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h; exact hpin
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _ =>
    simp only [stepOpView]; split
    · exact noCont
    · rename_i mem' hm
      refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h
      exact storeWithCfg_preserves_rodataPinned hpin hm
  | fastWinStoreReg ws w base src origOff delta | fastWinStoreImm ws w base origOff delta _ =>
    simp only [stepOpView]
    by_cases hgap : prog.cfg.enableStackFrameGaps = true
    · simp only [hgap, ↓reduceIte]; split
      · exact noCont
      · rename_i mem' hm
        refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact storeWithCfg_preserves_rodataPinned hpin hm
    · simp only [hgap, Bool.false_eq_true, ↓reduceIte]
      cases hm : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base origOff delta _ with
      | none => exact noCont
      | some mem' =>
        have hvw : ∀ lw, st.getWin ws = some lw → WinValid { st.vm with cu := st.vm.cu - 1 } lw := by
          intro lw hlw
          have hv0 : WinValid st.vm lw := by
            dsimp only [PackedIrState.getWin] at hlw; split at hlw
            · exact hv.1 lw hlw
            · exact hv.2 lw hlw
          exact winValid_of_memLayoutEq hv0 rfl (memLayoutEq_refl st.vm.mem)
        refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
        injection h with h; subst h
        exact execFastWinStore_preserves_rodata hvw hpin hm
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h; exact hpin
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact hpin
  | callImm _ =>
    simp only [stepOpView]; split; · exact noCont
    split; · exact noCont
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h; exact hpin
  | callSyscall hash =>
    simp only [stepOpView]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + (IrOpView.callSyscall hash).slotSpan } with
    | halt _ _ => exact noCont
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h
      exact hsysRo hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + (IrOpView.callSyscall hash).slotSpan } vm' hpin hs
  | callReg _ =>
    simp only [stepOpView]; split; · exact noCont
    split; · exact noCont
    split; · exact noCont
    refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
    injection h with h; subst h; exact hpin
  | exit =>
    simp only [stepOpView]; split
    · refine ⟨fun h => ?_, fun _ _ h => nomatch h⟩
      injection h with h; subst h; exact hpin
    · exact noCont
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]; exact hmc hpin
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]; split; · exact noCont
    split; · exact noCont
    refine ⟨fun h => (nomatch h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h; exact hpin
  | macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc hpin
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepMacroOp]; exact hmc hpin
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split; · exact noCont
        exact hmc hpin
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split; · exact noCont
        exact hmc hpin
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split; · exact noCont
      exact hmc hpin
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split; · exact hmc hpin
        exact noCont
      · split
        · split
          · exact hmc hpin
          all_goals exact hmf
        · exact noCont
    | winLoadPair64 =>
      simp only [stepMacroOp]; split; · exact noCont
      split; · exact noCont
      split; · exact hmf
      refine ⟨fun h => (nomatch h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; exact hpin
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat),
          (stepWinStorePairCold prog st ra rb npc = .cont st' → RodataPinned prog.cfg ro st'.vm.mem) ∧
          (∀ e sv, stepWinStorePairCold prog st ra rb npc = .contSpan e st' sv → RodataPinned prog.cfg ro st'.vm.mem) := by
        intro ra rb npc; unfold stepWinStorePairCold
        cases prog.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact noCont
            rename_i mem1 hm1
            have hp1 := storeWithCfg_preserves_rodataPinned hpin hm1
            split; · exact noCont
            split; · exact hmf
            rename_i mem2 hm2
            refine ⟨fun h => (nomatch h), fun _ _ h => ?_⟩
            injection h with _ h _; subst h
            exact storeWithCfg_preserves_rodataPinned hp1 hm2
          | _ => exact noCont
        | _ => exact noCont
      simp only [stepMacroOp]
      by_cases hgap : prog.cfg.enableStackFrameGaps = true
      · simp only [hgap, ↓reduceIte]; exact hcw _ _ _
      · simp only [hgap, Bool.false_eq_true, ↓reduceIte]
        cases hwin : st.getWin r0 with
        | none => simp only [hwin]; exact hcw _ _ _
        | some lw =>
          simp only [hwin]
          split
          · rename_i hwrCond
            have hwr : lw.writable = true := ((Bool.and_eq_true _ _).mp hwrCond).1
            have hvw : WinValid st.vm lw := by
              dsimp only [PackedIrState.getWin] at hwin
              split at hwin
              · exact hv.1 lw hwin
              · exact hv.2 lw hwin
            have hnero : lw.region ≠ .rodata := (hvw.2.2.2.2.1 hwr).2
            let m1 := writeRegionBytes st.vm.mem lw.region (lw.hostOff + arg0.toNat) .b8 (st.vm.getReg r1)
            have hp1 : RodataPinned prog.cfg ro m1 :=
              rodataPinned_of_memLayoutEq hpin
                (memLayoutEq_writeRegionBytes st.vm.mem lw.region (lw.hostOff + arg0.toNat) .b8 (st.vm.getReg r1))
                (writeRegionBytes_rodata_eq st.vm.mem lw.region (lw.hostOff + arg0.toNat) .b8 (st.vm.getReg r1) hnero)
            split; · exact noCont
            refine ⟨fun h => (nomatch h), fun _ _ h => ?_⟩
            injection h with _ h _; subst h
            exact rodataPinned_of_memLayoutEq hp1
              (memLayoutEq_writeRegionBytes m1 lw.region (lw.hostOff + arg0.toNat + 8) .b8 (st.vm.getReg r2))
              (writeRegionBytes_rodata_eq m1 lw.region (lw.hostOff + arg0.toNat + 8) .b8 (st.vm.getReg r2) hnero)
          · exact hcw _ _ _

private theorem foldRodata_emptyEq (ro : MemRegion) (p : PackedIrProg) (q : Nat) :
    ((foldRodata ro p).getSlot q == .empty) = (p.getSlot q == .empty) := by
  rcases foldRodata_getSlot_cases ro p q with heq | ⟨_, _, _, dst, _, _, _, val, op', hop, _, _, hf, hget⟩
  · rw [heq]
  · rw [hget, hop]
    obtain ⟨_, _, hcases⟩ := foldConstLoadOp_eval p.version dst val 0 op' hf
    rcases hcases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl

private theorem foldRodata_stepOpView_congr (ro : MemRegion) (p : PackedIrProg)
    (sys : SyscallHandler) (op : IrOpView) (st : PackedIrState) (coldNext : Bool) :
    stepOpView (foldRodata ro p) sys op st coldNext = stepOpView p sys op st coldNext := by
  have hhdr := foldRodata_hdr ro p
  cases op with
  | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    have hwinSt : ∀ ra rb npc,
        stepWinStorePairCold (foldRodata ro p) st ra rb npc = stepWinStorePairCold p st ra rb npc := fun ra rb npc => by
      unfold stepWinStorePairCold
      rw [hhdr.cfg_eq]
      rcases foldRodata_getSlot_cases ro p (st.vm.pc + 1) with heq | ⟨_, _, _, dst, _, _, _, val, op', hop, _, _, hf, hget⟩
      · rw [heq]
      · rw [hget, hop]
        obtain ⟨_, _, hcases⟩ := foldConstLoadOp_eval p.version dst val 0 op' hf
        rcases hcases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
    unfold stepOpView stepMacroOp
    cases kind with
    | u128Add | u128Sub | winLoadPair64 =>
      simp only [hhdr.cfg_eq]
      rcases foldRodata_getSlot_cases ro p (st.vm.pc + 1) with heq | ⟨_, _, _, dst, _, _, _, val, op', hop, _, _, hf, hget⟩
      · rw [heq]
      · rw [hget, hop]
        obtain ⟨_, _, hcases⟩ := foldConstLoadOp_eval p.version dst val 0 op' hf
        rcases hcases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
    | winStorePair64 =>
      simp only [hhdr.cfg_eq, hwinSt]
    | pubkeyEqBranch =>
      simp only [hhdr.cfg_eq]
      rcases foldRodata_getSlot_cases ro p (st.vm.pc + 3) with heq3 | ⟨_, _, _, d3, _, _, _, v3, op3, hop3, _, _, hf3, hget3⟩
      · rw [heq3]
        rcases foldRodata_getSlot_cases ro p (st.vm.pc + 1) with heq1 | ⟨_, _, _, d1, _, _, _, v1, op1, hop1, _, _, hf1, hget1⟩
        · rw [heq1]
        · rw [hget1, hop1]
          obtain ⟨_, _, hc1⟩ := foldConstLoadOp_eval p.version d1 v1 0 op1 hf1
          rcases hc1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
            (cases p.getSlot (st.vm.pc + 3) with
             | fastWinLoad _ w _ _ _ _ => cases w <;> rfl
             | _ => rfl)
      · rw [hget3, hop3]
        obtain ⟨_, _, hc3⟩ := foldConstLoadOp_eval p.version d3 v3 0 op3 hf3
        rcases hc3 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
    | _ =>
      simp only [hhdr.cfg_eq]
  | _ =>
    exact stepOpView_congr_prog (foldRodata ro p) p sys _ st coldNext hhdr (foldRodata_emptyEq ro p)
      (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => nomatch h)

private theorem decodeAtWithMode_call_rawOpcode_rf (ver : Version) (raw : ByteArray) (pc : Nat)
    (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver raw pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    let off := 8 * pc
    off < raw.size ∧ (raw.get! off = 0x85 ∨ raw.get! off = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord raw pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < raw.size := by omega
      have hopc : raw.get! (8 * pc) = w.opc := by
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

private theorem stepOpView_ofInsn_cold_step_rf (p : PackedIrProg) (sys : SyscallHandler)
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
    · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | endian _ _ | lddw _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | ldx _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
      injection h with h; subst h; exact ⟨by simp, Or.inl rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], Or.inl rfl⟩
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    split; · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
    injection h with h; subst h
    exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inl ⟨tgt, rfl⟩, _, rfl, rfl⟩)⟩
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
      injection h with h; subst h
      have hfr := (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).2.2
      exact ⟨by simp [PackedIrState.clearWins], Or.inl hfr⟩
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    split; · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    split; · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
    injection h with h; subst h
    exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inr ⟨r, rfl⟩, _, rfl, rfl⟩)⟩
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · rename_i hpos
      refine ⟨fun h => ?_, fun _ _ h => (nomatch h)⟩
      injection h with h; subst h
      exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inl ⟨hpos, rfl⟩)⟩
    · exact ⟨fun h => (nomatch h), fun _ _ h => (nomatch h)⟩

private theorem array_push_get!_lt_rf {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]

private theorem array_push_get!_eq_rf {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem array_pop_get!_rf {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) :
    a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

private theorem array_back!_rf {α : Type} [Inhabited α] (a : Array α) (h : 0 < a.size) :
    a.back! = a[a.size - 1]! := by
  simp [Array.back!]

private theorem foldCurEnv_eq_top_of_ge3 (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow)
    (pc : Nat) (h3 : flow.inDegOf pc ≥ 3) :
    foldCurEnv ro p flow pc = ConstEnv.top := by
  unfold foldCurEnv
  have hne1 : (flow.inDegOf pc == 1) = false := by
    cases hb : (flow.inDegOf pc == 1) with
    | false => rfl
    | true => have := beq_iff_eq.mp hb; rw [this] at h3; exact absurd h3 (by decide)
  simp [hne1]

private theorem foldCurEnv_eq_top_of_leader (ro : MemRegion) (p : PackedIrProg) (flow : ExactFlow)
    (pc : Nat) (hl : p.isLeader pc = true) :
    foldCurEnv ro p flow pc = ConstEnv.top := by
  unfold foldCurEnv; simp [hl]

/-- **Main Soundness Theorem (`foldRodata_sound`):**
    Under `RodataPinned p.cfg ro vm.mem`, `RegsWf vm`, `SyscallPcWf sys`, and
    `SyscallKeepsRodata p.cfg ro sys`, `foldRodata ro p` is `OutcomeObsEq` to `p` across all fuel. -/
theorem foldRodata_sound (ro : MemRegion) (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (hsysRo : SyscallKeepsRodata p.cfg ro sys)
    (fuel : Nat) (vm : VmState) (hwf : RegsWf vm) (hpin : RodataPinned p.cfg ro vm.mem)
    (hentry : (vm.pc < p.numSlots → vm.pc = p.entryPc ∨ p.isLeader vm.pc = true) ∧ vm.frames = #[]) :
    OutcomeObsEq (packedSemantics.runFuel (foldRodata ro p) sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
  let p' := foldRodata ro p
  let flow := buildExactFlow p default
  have hflow : ExactFlowSound p default flow := buildExactFlow_sound p default
  have hhdr : ProgHeaderEq p' p := foldRodata_hdr ro p
  let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
    st1 = st2 ∧
    PackedIrStateValid st2 ∧
    RegsWf st2.vm ∧
    RodataPinned p.cfg ro st2.vm.mem ∧
    (st2.coldMidBlock = false → st2.vm.pc < p.numSlots →
      (foldCurEnv ro p flow st2.vm.pc).Holds st2.vm) ∧
    (∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots →
      flow.inDegOf st2.vm.frames[i]!.returnPc ≥ 3)
  apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
  · intro st st2 ⟨hstEq, hv, hregs, hpinSt, hholds, hframes⟩
    subst hstEq
    have hvalidStep := fun st' => stepPackedIr_preserves_valid p sys (st := st) (st' := st') hv
    unfold stepPackedIr
    rw [hhdr.numSlots_eq, hhdr.isLeader_eq, foldRodata_emptyEq ro p,
        hhdr.version_eq, hhdr.rawText_eq]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · rename_i hcu hpcGe
        have hpcLt : st.vm.pc < p.numSlots := by omega
        split
        · split
          · exact ⟨rfl, rfl⟩
          · cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
            | error _ => exact ⟨rfl, rfl⟩
            | ok insn =>
              dsimp only
              rw [foldRodata_stepOpView_congr ro p sys (IrOpView.ofInsn insn) st true]
              cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                exact False.elim ((stepOpView_ofInsn_cold_step_rf p sys hsys insn (st := st) (st' := st') hregs).2 e sv hres)
              | cont st' =>
                have hcoldStep := (stepOpView_ofInsn_cold_step_rf p sys hsys insn (st := st) (st' := st') hregs).1 hres
                have hreg' := (stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) (st := st) (st' := st') true hregs).1 hres
                have hpin' := (stepOpView_preserves_rodataPinned p sys ro hsysRo (IrOpView.ofInsn insn) (st := st) (st' := st') true hv hpinSt).1 hres
                have hv' : PackedIrStateValid st' := by
                  apply (hvalidStep st').1
                  unfold stepPackedIr
                  simp only [hcu, hpcGe, ↓reduceIte]
                  rename_i hcoldCond hnotEmp
                  simp only [hcoldCond, hnotEmp, Bool.false_eq_true, ↓reduceIte, hdec, hres]
                refine ⟨rfl, hv', hreg', hpin', fun hcF _ => ?_, fun i hi hretLt => ?_⟩
                · have hlead : p.isLeader st'.vm.pc = true := by
                    have hc' := hcoldStep.1; rw [hcF] at hc'
                    cases hl : p.isLeader st'.vm.pc
                    · rw [hl] at hc'; cases hc'
                    · rfl
                  rw [foldCurEnv_eq_top_of_leader ro p flow st'.vm.pc hlead]
                  exact ConstEnv.holds_top st'.vm
                · rcases hcoldStep.2 with hfeq | ⟨_, hfpop⟩ | ⟨hcall, f, hfret, hfpush⟩
                  · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                  · rw [hfpop, Array.size_pop] at hi
                    rw [hfpop, array_pop_get!_rf _ i hi] at hretLt ⊢
                    exact hframes i (by omega) hretLt
                  · rw [hfpush, Array.size_push] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · rw [hfpush, array_push_get!_lt_rf _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      rw [hfpush, array_push_get!_eq_rf, hfret] at hretLt ⊢
                      have hraw := decodeAtWithMode_call_rawOpcode_rf p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                      have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                        unfold rawTextIsCallOpcode
                        simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; exact hraw.2
                      exact hflow.rawCallBarr st.vm.pc hpcLt hrawB hretLt
        · rename_i hnotCold
          let st0 : PackedIrState := { st with coldMidBlock := false }
          have hv0 : PackedIrStateValid st0 := PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_refl _)
          have hholds0 : (foldCurEnv ro p flow st.vm.pc).Holds st.vm := by
            cases hc : st.coldMidBlock with
            | false => exact hholds hc hpcLt
            | true =>
              have hlead : p.isLeader st.vm.pc = true := by
                cases hl : p.isLeader st.vm.pc
                · exfalso; apply hnotCold; simp [hc, hl]
                · rfl
              rw [foldCurEnv_eq_top_of_leader ro p flow st.vm.pc hlead]
              exact ConstEnv.holds_top st.vm
          have hstepEq : stepOpView p' sys (p'.getSlot st.vm.pc) st0 false =
              stepOpView p sys (p.getSlot st.vm.pc) st0 false := by
            rcases foldRodata_getSlot_cases ro p st.vm.pc with heq | ⟨_, _, w, dst, src, off, c, val, op', hop, hc, hr, hf, hget⟩
            · rw [heq]; exact foldRodata_stepOpView_congr ro p sys (p.getSlot st.vm.pc) st0 false
            · change stepOpView (foldRodata ro p) sys ((foldRodata ro p).getSlot st.vm.pc) st0 false = _
              rw [hget, hop]
              have hsrc : ({ st0.vm with cu := st0.vm.cu - 1 }).getReg src = c := hholds0 src c hc
              have hld : st0.vm.mem.loadWithCfg p.cfg w (c + sextInt64 off.toInt) = some val :=
                loadWithCfg_eq_of_rodataPinned hpinSt hr
              obtain ⟨_, _, hcases⟩ := foldConstLoadOp_eval p.version dst val
                (({ st0.vm with cu := st0.vm.cu - 1 }).getReg dst) op' hf
              rcases hcases with ⟨imm, rfl, hev⟩ | ⟨imm, rfl, hev⟩
              · simp only [stepOpView, (foldRodata_hdr ro p).version_eq, IrOpView.slotSpan,
                  Bool.false_and, hev, hsrc, hld]
              · simp only [stepOpView, (foldRodata_hdr ro p).version_eq, IrOpView.slotSpan,
                  Bool.false_and, hev, hsrc, hld]
          change StepOutcomeRel R (stepOpView p' sys (p'.getSlot st.vm.pc) st0 false)
            (stepOpView p sys (p.getSlot st.vm.pc) st0 false)
          rw [hstepEq]
          have hregStep := fun st' => stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) (st := st0) (st' := st') false hregs
          have hpinStep := fun st' => stepOpView_preserves_rodataPinned p sys ro hsysRo (p.getSlot st.vm.pc) (st := st0) (st' := st') false hv0 hpinSt
          have hvStep : ∀ st',
              (stepOpView p sys (p.getSlot st.vm.pc) st0 false = .cont st' → PackedIrStateValid st') ∧
              (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st0 false = .contSpan e st' sv → PackedIrStateValid st') := by
            intro st'
            refine ⟨fun h => (hvalidStep st').1 ?_, fun e sv h => ((hvalidStep st').2.1 e sv ?_).1⟩
            · unfold stepPackedIr; simp only [hcu, hpcGe, hnotCold, ↓reduceIte]; exact h
            · unfold stepPackedIr; simp only [hcu, hpcGe, hnotCold, ↓reduceIte]; exact h
          cases hop : p.getSlot st.vm.pc with
          | callImm tgt =>
            cases hres : stepOpView p sys (.callImm tgt) st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv =>
              simp only [stepOpView] at hres; split at hres; · cases hres
              split at hres; · cases hres
              cases hres
            | cont st' =>
              have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st0 false = .cont st' := by rw [hop]; exact hres
              have hci := hflow.callImmBarr st.vm.pc hpcLt tgt hop
              simp only [stepOpView, IrOpView.slotSpan] at hres
              dsimp only [st0] at hres
              split at hres; · cases hres
              split at hres; · cases hres
              injection hres with hst'; subst hst'
              refine ⟨rfl, (hvStep _).1 hres0, (hregStep _).1 hres0, (hpinStep _).1 hres0, fun _ hlt' => ?_, fun i hi hretLt => ?_⟩
              · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                rw [foldCurEnv_eq_top_of_ge3 ro p flow tgt.toNat (hci.1 hlt')]
                exact ConstEnv.holds_top _
              · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                rw [Array.size_push] at hi
                by_cases hilt : i < st.vm.frames.size
                · rw [array_push_get!_lt_rf _ _ i hilt] at hretLt ⊢
                  exact hframes i hilt hretLt
                · have hieq : i = st.vm.frames.size := by omega
                  subst hieq
                  rw [array_push_get!_eq_rf] at hretLt ⊢
                  exact hci.2 hretLt
          | callSyscall hash =>
            cases hres : stepOpView p sys (.callSyscall hash) st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv =>
              simp only [stepOpView] at hres; split at hres <;> cases hres
            | cont st' =>
              have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st0 false = .cont st' := by rw [hop]; exact hres
              have hcs := hflow.callSysBarr st.vm.pc hpcLt hash hop
              simp only [stepOpView, IrOpView.slotSpan] at hres
              dsimp only [st0] at hres
              cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
              | halt _ _ => rw [hs] at hres; cases hres
              | cont vm' =>
                rw [hs] at hres; injection hres with hst'; subst hst'
                have ⟨_, hpcSys, hfrSys⟩ := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                refine ⟨rfl, (hvStep _).1 hres0, (hregStep _).1 hres0, (hpinStep _).1 hres0, fun _ hlt' => ?_, fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  rw [hpcSys] at hlt' ⊢
                  rw [foldCurEnv_eq_top_of_ge3 ro p flow (st.vm.pc + 1) (hcs hlt')]
                  exact ConstEnv.holds_top _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [hfrSys] at hi hretLt ⊢
                  exact hframes i hi hretLt
          | callReg r =>
            cases hres : stepOpView p sys (.callReg r) st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv =>
              simp only [stepOpView] at hres
              split at hres; · cases hres
              split at hres; · cases hres
              split at hres; · cases hres
              cases hres
            | cont st' =>
              have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st0 false = .cont st' := by rw [hop]; exact hres
              have hcr := hflow.callRegBarr st.vm.pc hpcLt r hop
              simp only [stepOpView, IrOpView.slotSpan] at hres
              dsimp only [st0] at hres
              split at hres; · cases hres
              split at hres; · cases hres
              split at hres; · cases hres
              injection hres with hst'; subst hst'
              refine ⟨rfl, (hvStep _).1 hres0, (hregStep _).1 hres0, (hpinStep _).1 hres0, fun hcF _ => ?_, fun i hi hretLt => ?_⟩
              · dsimp only [PackedIrState.clearWins] at hcF ⊢
                let tgt := (({ st.vm with cu := st.vm.cu - 1 }).getReg r - p.cfg.textVaddr).toNat / 8
                have hlead : p.isLeader tgt = true := by
                  cases hl : p.isLeader tgt
                  · rw [hl] at hcF; cases hcF
                  · rfl
                rw [foldCurEnv_eq_top_of_leader ro p flow tgt hlead]
                exact ConstEnv.holds_top _
              · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                rw [Array.size_push] at hi
                by_cases hilt : i < st.vm.frames.size
                · rw [array_push_get!_lt_rf _ _ i hilt] at hretLt ⊢
                  exact hframes i hilt hretLt
                · have hieq : i = st.vm.frames.size := by omega
                  subst hieq
                  rw [array_push_get!_eq_rf] at hretLt ⊢
                  exact hcr hretLt
          | exit =>
            cases hres : stepOpView p sys .exit st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv =>
              simp only [stepOpView] at hres; split at hres <;> cases hres
            | cont st' =>
              have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st0 false = .cont st' := by rw [hop]; exact hres
              simp only [stepOpView] at hres
              dsimp only [st0] at hres
              split at hres
              · rename_i hpos
                injection hres with hst'; subst hst'
                refine ⟨rfl, (hvStep _).1 hres0, (hregStep _).1 hres0, (hpinStep _).1 hres0, fun _ hlt' => ?_, fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                  rw [array_back!_rf st.vm.frames hpos] at hlt' ⊢
                  have hge3 := hframes (st.vm.frames.size - 1) (by omega) hlt'
                  rw [foldCurEnv_eq_top_of_ge3 ro p flow _ hge3]
                  exact ConstEnv.holds_top _
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_pop] at hi
                  rw [array_pop_get!_rf _ i hi] at hretLt ⊢
                  exact hframes i (by omega) hretLt
              · cases hres
          | _ =>
            have hni : ∀ t, p.getSlot st.vm.pc ≠ .callImm t := fun _ h => by rw [hop] at h; cases h
            have hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h := fun _ h => by rw [hop] at h; cases h
            have hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r := fun _ h => by rw [hop] at h; cases h
            have hnx : p.getSlot st.vm.pc ≠ .exit := fun h => by rw [hop] at h; cases h
            have hpost : ∀ (st' : PackedIrState),
                HasFlowEdge p st.vm.pc st'.vm.pc →
                st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames →
                ((∀ q < st'.vm.pc, HasFlowEdge p q st'.vm.pc →
                    TransferSound ro p (foldCurEnv ro p flow q) q (foldCurEnv ro p flow st'.vm.pc) →
                    q = st.vm.pc → (foldCurEnv ro p flow st'.vm.pc).Holds st'.vm)) →
                (st'.coldMidBlock = false → st'.vm.pc < p.numSlots →
                  (foldCurEnv ro p flow st'.vm.pc).Holds st'.vm) ∧
                (∀ i, i < st'.vm.frames.size → st'.vm.frames[i]!.returnPc < p.numSlots →
                  flow.inDegOf st'.vm.frames[i]!.returnPc ≥ 3) := by
              intro st' hedge ⟨_, hfrEq⟩ htrImp
              refine ⟨fun _ hlt' => ?_, fun i hi hretLt => ?_⟩
              · rcases foldCurEnv_sound ro p flow st'.vm.pc with htop | ⟨_, hdeg1, q, hq, hedgeQ, htr⟩
                · rw [htop]; exact ConstEnv.holds_top st'.vm
                · have hqEq : q = st.vm.pc :=
                    hflow.edgeUnique q (Nat.lt_trans hq hlt') st.vm.pc hpcLt st'.vm.pc hlt' hedgeQ hedge hdeg1
                  exact htrImp q hq hedgeQ htr hqEq
              · rw [hfrEq] at hi hretLt ⊢; exact hframes i hi hretLt
            rw [← hop]
            cases hres : stepOpView p sys (p.getSlot st.vm.pc) st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | cont st' =>
              have hedge := (stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl hni hns hnr hnx).1 hres
              have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).1 hres
              have hp := hpost st' hedge hfc (fun q _ _ htr hqEq => by
                subst hqEq; exact (htr sys st0 st' hholds0 hregs hpinSt).1 hres)
              exact ⟨rfl, (hvStep st').1 hres, (hregStep st').1 hres, (hpinStep st').1 hres, hp.1, hp.2⟩
            | contSpan e st' sv =>
              have hedge := (stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl hni hns hnr hnx).2 e sv hres
              have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) rfl hni hns hnr hnx).2 e sv hres
              have hp := hpost st' hedge hfc (fun q _ _ htr hqEq => by
                subst hqEq; exact (htr sys st0 st' hholds0 hregs hpinSt).2 e sv hres)
              exact ⟨rfl, ⟨rfl, (hvStep st').2 e sv hres, (hregStep st').2 e sv hres, (hpinStep st').2 e sv hres, hp.1, hp.2⟩, fun _ => rfl⟩
  · refine ⟨rfl, ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, hwf, hpin, fun _ hlt => ?_, fun i hi => ?_⟩
    · rcases hentry.1 hlt with heq | hlead
      · rw [heq] at hlt ⊢
        rw [foldCurEnv_eq_top_of_ge3 ro p flow p.entryPc (hflow.entryBarr hlt)]
        exact ConstEnv.holds_top vm
      · rw [foldCurEnv_eq_top_of_leader ro p flow vm.pc hlead]
        exact ConstEnv.holds_top vm
    · rw [hentry.2] at hi; exact absurd hi (Nat.not_lt_zero _)

/-- **`foldRodata_sound` for the Solana built-in handler.** Both premises about the handler are
    theorems of it, so only the entry state is asked for. -/
theorem foldRodata_sound_solanaBuiltin (ro : MemRegion) (p : PackedIrProg)
    (c : Trjitt.SvmSyscalls.SyscallCfg)
    (fuel : Nat) (vm : VmState) (hwf : RegsWf vm) (hpin : RodataPinned p.cfg ro vm.mem)
    (hentry : (vm.pc < p.numSlots → vm.pc = p.entryPc ∨ p.isLeader vm.pc = true) ∧ vm.frames = #[]) :
    OutcomeObsEq
      (packedSemantics.runFuel (foldRodata ro p) (Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler c) fuel vm)
      (packedSemantics.runFuel p (Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler c) fuel vm) :=
  foldRodata_sound ro p _ (Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler_pcWf c)
    (solanaBuiltinSyscallHandler_keepsRodata c p.cfg ro) fuel vm hwf hpin hentry

/-! ## 7. Non-Vacuity Witness (`witness_rodata_fold`) -/

private def sampleRodata : MemRegion where
  vaddr    := 0x100000000
  data     := ByteArray.mk #[0xEF, 0xBE, 0xAD, 0xDE, 0x2A, 0x00, 0x00, 0x00]
  writable := false

private def sampleProg : PackedIrProg :=
  let base : PackedIrProg := {
    version  := Version.v3
    cfg      := {}
    entryPc  := 0
    numSlots := 6
    slots    := zeroByteArray (16 * 6)
    leaders  := (BitSet.empty 6).set 0
    rawText  := zeroByteArray (8 * 6)
  }
  base.setSlot 0 (.lddw 1 0x100000000)
    |>.setSlot 1 .empty
    |>.setSlot 2 (.ldx .b4 0 1 0)
    |>.setSlot 3 (.alu64Imm .add 1 4)
    |>.setSlot 4 (.ldx .b1 2 1 0)
    |>.setSlot 5 .exit

set_option maxRecDepth 8192 in
theorem witness_rodata_fold :
    (foldRodata sampleRodata sampleProg).getSlot 2 =
      .alu32Imm .mov 0 (Int32.ofUInt32 0xDEADBEEF) ∧
    (foldRodata sampleRodata sampleProg).getSlot 4 =
      .alu64Imm .mov 2 42 := by
  decide

/-- A guest about to call `sol_memset_(0x300000000, 0xAB, 4)`: `sampleRodata` as its read-only
    image, a heap of 16 zero bytes, 1000 units. -/
private def sampleContVm : VmState where
  regs   := #[0, 0x300000000, 0xAB, 4, 0, 0, 0, 0, 0, 0, 0]
  pc     := 0
  cu     := 1000
  frames := #[]
  mem    := {
    rodata := sampleRodata
    stack  := { vaddr := 0x200000000, data := ByteArray.empty, writable := true }
    heap   := { vaddr := 0x300000000, data := zeroByteArray 16, writable := true }
    input  := { vaddr := 0x400000000, data := ByteArray.empty, writable := true } }

private theorem sampleContVm_pinned : RodataPinned {} sampleRodata sampleContVm.mem where
  rodata_eq := rfl
  no_shadow := fun w va hs => by
    have hlt : va.toNat < 0x200000000 := by
      unfold MemRegion.offsetOf at hs
      split at hs
      · rename_i hge
        dsimp only at hs
        split at hs
        · rename_i hfit
          have h1 : (va - sampleRodata.vaddr).toNat = va.toNat - 0x100000000 := by
            rw [UInt64.toNat_sub_of_le _ _ hge]; rfl
          have h2 : sampleRodata.data.size = 8 := rfl
          have h3 : (0x100000000 : Nat) ≤ va.toNat := UInt64.le_iff_toNat_le.mp hge
          rw [h1, h2] at hfit
          omega
        · cases hs
      · cases hs
    have hno : ∀ b : UInt64, 0x200000000 ≤ b.toNat → ¬ b ≤ va := fun b hb h => by
      have := UInt64.le_iff_toNat_le.mp h; omega
    refine ⟨?_, ?_, rfl, ?_, ?_⟩
    · unfold MemRegion.offsetOf
      split
      · rename_i h; exact absurd h (hno _ (by decide))
      · rfl
    · unfold MemRegion.offsetOfGapped
      split
      · rename_i h; exact absurd h (by decide)
      · split
        · rename_i h; exact absurd h (hno _ (by decide))
        · rfl
    · unfold MemRegion.offsetOf
      split
      · rename_i h; exact absurd h (hno _ (by decide))
      · rfl
    · unfold MemRegion.offsetOf
      split
      · rename_i h; exact absurd h (hno _ (by decide))
      · rfl

/-- **A call that goes on, writes, and keeps the pin.** On a pinned state the built-in handler's
    `sol_memset_` continues, the first heap byte goes from 0 to `0xAB`, and the state it continues
    in is pinned to the same read-only image: the premise of `SyscallKeepsRodata` is met by a real
    call that changes memory. -/
theorem witness_builtin_cont_keepsRodata :
    RodataPinned {} sampleRodata sampleContVm.mem ∧
    ∃ vm', Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler { vm := {} }
        Trjitt.SvmSyscalls.SYS_SOL_MEMSET sampleContVm = .cont vm' ∧
      sampleContVm.mem.heap.data.data[0]! = 0 ∧ vm'.mem.heap.data.data[0]! = 0xAB ∧
      RodataPinned {} sampleRodata vm'.mem := by
  have hc : (match Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler { vm := {} }
        Trjitt.SvmSyscalls.SYS_SOL_MEMSET sampleContVm with
      | .cont vm' => vm'.mem.heap.data.data[0]! == 0xAB
      | .halt _ _ => false) = true := by decide +kernel
  refine ⟨sampleContVm_pinned, ?_⟩
  cases h : Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler { vm := {} }
      Trjitt.SvmSyscalls.SYS_SOL_MEMSET sampleContVm with
  | cont vm' =>
    rw [h] at hc
    exact ⟨vm', rfl, by decide +kernel, beq_iff_eq.mp hc,
      solanaBuiltinSyscallHandler_keepsRodata _ _ _ _ _ _ sampleContVm_pinned h⟩
  | halt c v => rw [h] at hc; cases hc

#trjitt_verify_axioms loadWithCfg_eq_of_rodataPinned
#trjitt_verify_axioms defaultSyscallHandler_never_continues
#trjitt_verify_axioms defaultSyscallHandler_keepsRodata_abortOnly
#trjitt_verify_axioms solanaBuiltinSyscallHandler_keepsRodata
#trjitt_verify_axioms foldRodata_sound_solanaBuiltin
#trjitt_verify_axioms witness_builtin_cont_keepsRodata
#trjitt_verify_axioms foldRodata_hdr
#trjitt_verify_axioms foldRodata_wf
#trjitt_verify_axioms foldRodata_operandWf
#trjitt_verify_axioms foldRodata_frameOps
#trjitt_verify_axioms foldRodata_sound
#trjitt_verify_axioms witness_rodata_fold

end Trjitt.Ir.RodataFold
