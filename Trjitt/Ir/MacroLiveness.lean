import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Backend.BitVecBridges

/-!
# Verified Backward Slot Liveness, `LiveRel`, & Multi-Step Macro Lifters (`Trjitt.Ir.MacroLiveness`)

Foundational verification engine for `Trjitt.Ir.MacroRules` (`0 sorry`, `0` runtime validators,
`0` `Array (Option ...)`, strictly standard Lean kernel axioms):

1. **Zero-Validator Well-Founded Backward Slot-Liveness Fixpoint (`computeVerifiedLiveness`):**
   - Computes exact per-slot `UInt16` live-before bitmasks (`2 * numSlots` bytes via `zeroByteArray`)
     via monotone backward sweeps with strictly decreasing potential `11 * numSlots - totalPop11`.
   - Separates `hasIntCalls` (`callImm` / `callReg`) from `callSyscall` (`exitMask = 0x0001` on
     call-free & syscall-only programs; callee-return-refined `exitMask` on `callImm` programs).
   - Terminates with `changed = false` **by construction**, proving `∀ pc < numSlots`,
     `slotLiveStep ⊆ getLive live pc` with ZERO runtime validator!
2. **Universal Liveness Congruence (`LiveRel`, `liveStep_congr`):**
   - Proves that any untouched op at `pc` preserves `LiveRel` across `stepPackedIr`, including
     `coldMidBlock = true` `rawText` execution, `callSyscall` (`SyscallPcWf`), `callImm` frames,
     and `fastWin*` window independence via `execFastWinLoad_eq_load` / `execFastWinStore_eq_store`.
3. **Generic Multi-Step Macro Lifter (`sim_stepMacroCond`, `StepChain`):**
   - Reduces all 17 pure/branching `MacroKind`s (`rot64Imm`, `rot32Imm`, `csel64`, `boolCset64`,
     `satSub64`, `uMin64`, `uMax64`, `zextShift64`, `sextShift64`, `ubfx64`, `shiftAdd64`,
     `leaImm64`, `u128Add`, `u128Sub`, `constUdiv64`, `constUdiv32`, `pubkeyEqBranch`) to straight-line
     step chains with zero duplicated fuel / `haltSpan` / `contSpan` induction!
4. **Intra-Block Dominating Window Spec (`WinSpec` & `WinSpecValid`):**
   - Guarantees `winLoadPair64`, `winStorePair64`, and `pubkeyEqBranch` fast-path window accesses
     match `GuestMem.loadWithCfg` / `storeWithCfg` unconditionally for all `PackedIrProg`s.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. `UInt16` Flat `ByteArray` Read/Write Laws & Bitmask Subset Algebra -/

theorem readU16LE_writeU16LE_self (buf : ByteArray) (off : Nat) (v : UInt16)
    (h : off + 2 ≤ buf.size) :
    readU16LE (writeU16LE buf off v) off = v := by
  unfold readU16LE writeU16LE writeBytesLE
  dsimp only
  have h0 : off < buf.size := by omega
  have h1 : off + 1 < (buf.set! off (v.toUInt64 &&& 0xFF).toUInt8).size := by simp [ByteArray.size_set!]; omega
  have hg0 : ((buf.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8).get! off =
      (v.toUInt64 &&& 0xFF).toUInt8 := by
    change ((buf.data.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8)[off]! = _
    rw [getElem_bang_set_bang_ne _ (off + 1) off _ (by omega), getElem_bang_set_bang_self _ off _ h0]
  have hg1 : ((buf.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8).get! (off + 1) =
      ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8 := by
    change ((buf.data.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8)[off + 1]! = _
    exact getElem_bang_set_bang_self _ (off + 1) _ h1
  rw [hg0, hg1]
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((BitVec.setWidth 16 (BitVec.setWidth 8 (BitVec.setWidth 64 v.toBitVec &&& 255#64))) |||
          ((BitVec.setWidth 16 (BitVec.setWidth 8 ((BitVec.setWidth 64 v.toBitVec >>> 8) &&& 255#64))) <<< 8)).getLsbD i =
         v.toBitVec.getLsbD i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have h255 : ∀ k : Nat, k < 8 → (255#64 : BitVec 64).getLsbD k = true := fun k hk => by
    have : ∀ x : Fin 8, (255#64 : BitVec 64).getLsbD x.val = true := by decide
    exact this ⟨k, hk⟩
  by_cases hlt : i < 8
  · simp [hlt, show i < 64 by omega, h255 i hlt]
  · have hsub : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hlt, hsub, hadd, hi, show i - 8 < 16 by omega, show i < 64 by omega, h255 (i - 8) hsub]

theorem readU16LE_writeU16LE_disjoint (buf : ByteArray) (off1 off2 : Nat) (v : UInt16)
    (hdisj : off1 + 2 ≤ off2 ∨ off2 + 2 ≤ off1) :
    readU16LE (writeU16LE buf off1 v) off2 = readU16LE buf off2 := by
  unfold readU16LE writeU16LE writeBytesLE
  dsimp only
  have hg : ∀ j, j ≠ off1 → j ≠ off1 + 1 →
      ((buf.set! off1 (v.toUInt64 &&& 0xFF).toUInt8).set! (off1 + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8).get! j = buf.get! j := by
    intro j h0 h1
    change ((buf.data.set! off1 (v.toUInt64 &&& 0xFF).toUInt8).set! (off1 + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8)[j]! = buf.data[j]!
    rw [getElem_bang_set_bang_ne _ (off1 + 1) j _ (Ne.symm h1),
        getElem_bang_set_bang_ne _ off1 j _ (Ne.symm h0)]
  rw [hg off2 (by omega) (by omega), hg (off2 + 1) (by omega) (by omega)]

/-- Bitwise subset on 11-bit register masks (`a ⊆ b` iff `a &&& b = a`). -/
@[inline] def maskSub (a b : UInt16) : Prop :=
  (a &&& b) = a

theorem maskSub_refl (a : UInt16) : maskSub a a := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp

theorem maskSub_trans {a b c : UInt16} (h1 : maskSub a b) (h2 : maskSub b c) : maskSub a c := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h1
  have h2i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h2
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at h1i h2i ⊢
  cases ha : a.toBitVec.getLsbD i <;> simp [ha] at h1i ⊢
  rw [h1i] at h2i; simpa using h2i

theorem maskSub_or_left (a b : UInt16) : maskSub a (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> simp

theorem maskSub_or_right (a b : UInt16) : maskSub b (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases b.toBitVec.getLsbD i <;> simp

theorem maskSub_or_iff {a b c : UInt16} :
    maskSub (a ||| b) c ↔ maskSub a c ∧ maskSub b c := by
  constructor
  · intro h; exact ⟨maskSub_trans (maskSub_or_left a b) h, maskSub_trans (maskSub_or_right a b) h⟩
  · intro ⟨ha, hb⟩
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hai := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) ha
    have hbi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) hb
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hai hbi ⊢
    cases ha' : a.toBitVec.getLsbD i <;> cases hb' : b.toBitVec.getLsbD i <;> cases hc' : c.toBitVec.getLsbD i <;>
      simp [ha', hb', hc'] at hai hbi ⊢

theorem maskSub_of_or_eq {a b : UInt16} (h : (b ||| a) = b) : maskSub a b := by
  rw [← h]; exact maskSub_or_right b a

theorem maskSub_and_allRegs (a : UInt16) : maskSub (a &&& allRegsMask) allRegsMask := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases allRegsMask.toBitVec.getLsbD i <;> rfl

theorem regBit_and_allRegs (r : Reg) : (regBit r &&& allRegsMask) = regBit r := by
  unfold regBit IrOpView.regBit allRegsMask
  split
  · rename_i hlt
    have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨ r.toNat = 5 ∨
           r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;>
    · have hr : r = UInt8.ofNat r.toNat := (UInt8.ofNat_toNat).symm
      rw [hr, h]; decide
  · decide

theorem regBit_ne_zero_iff (r : Reg) (m : UInt16) (hr : r.toNat < 11) :
    (m &&& regBit r) ≠ 0 ↔ m.toBitVec.getLsbD r.toNat = true := by
  have h1 : ∀ (k : Reg), k.toNat < 11 → (regBit k).toBitVec.getLsbD k.toNat = true ∧
      ∀ i, i < 16 → i ≠ k.toNat → (regBit k).toBitVec.getLsbD i = false := by
    intro k hk
    unfold regBit IrOpView.regBit; simp only [hk, ↓reduceIte]
    have hsh : ∀ j, ((1 : UInt16) <<< k.toUInt16).toBitVec.getLsbD j =
        (1#16 <<< (k.toUInt16.toBitVec.toNat % 16)).getLsbD j := fun _ => rfl
    have hkMod : k.toUInt16.toBitVec.toNat % 16 = k.toNat := by
      change k.toNat % 16 = k.toNat; exact Nat.mod_eq_of_lt (by omega)
    constructor
    · rw [hsh, BitVec.getLsbD_shiftLeft, hkMod]
      simp [show k.toNat < 16 by omega]
    · intro i hi hne
      rw [hsh, BitVec.getLsbD_shiftLeft, hkMod]
      by_cases hge : k.toNat ≤ i
      · have hpos : i - k.toNat ≠ 0 := by omega
        have hb : (1#16 : BitVec 16).getLsbD (i - k.toNat) = false := by
          have : ∀ x : Fin 16, x.val ≠ 0 → (1#16 : BitVec 16).getLsbD x.val = false := by decide
          exact this ⟨i - k.toNat, by omega⟩ hpos
        simp [hb]
      · simp [hge]
  obtain ⟨htrue, hfalse⟩ := h1 r hr
  constructor
  · intro hne
    cases hb : m.toBitVec.getLsbD r.toNat with
    | true => rfl
    | false =>
      exfalso; apply hne
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
      by_cases hri : i = r.toNat
      · subst hri; simp [hb]
      · simp [hfalse i hi hri]
  · intro ht h0
    have hi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD r.toNat) h0
    simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, ht, htrue, Bool.true_and] at hi
    have hz : (0 : UInt16).toBitVec.getLsbD r.toNat = false := by simp
    rw [hz] at hi; cases hi

theorem regBit_live_of_maskSub {a b : UInt16} {r : Reg} (hr : r.toNat < 11)
    (hsub : maskSub a b) (ha : (a &&& regBit r) ≠ 0) :
    (b &&& regBit r) ≠ 0 := by
  rw [regBit_ne_zero_iff r a hr] at ha
  rw [regBit_ne_zero_iff r b hr]
  have hi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD r.toNat) hsub
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, ha] at hi
  simpa using hi

theorem regBit_test_or (a b : UInt16) (r : Reg) (hr : r.toNat < 11) :
    ((a ||| b) &&& regBit r) ≠ 0 ↔ (a &&& regBit r) ≠ 0 ∨ (b &&& regBit r) ≠ 0 := by
  simp only [regBit_ne_zero_iff r _ hr, UInt16.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true]

theorem regBit_test_and_not_def (m d : Reg) (mask : UInt16) (hr : m.toNat < 11) (hne : m ≠ d) :
    ((mask &&& ~~~(regBit d)) &&& regBit m) ≠ 0 ↔ (mask &&& regBit m) ≠ 0 := by
  simp only [regBit_ne_zero_iff m _ hr, UInt16.toBitVec_and, UInt16.toBitVec_not,
             BitVec.getLsbD_and, BitVec.getLsbD_not, show m.toNat < 16 by omega, decide_true, Bool.true_and]
  have hbit : (regBit d).toBitVec.getLsbD m.toNat = false := by
    by_cases hd : d.toNat < 11
    · have hneNat : m.toNat ≠ d.toNat := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      unfold regBit IrOpView.regBit; simp only [hd, ↓reduceIte]
      have hsh : ((1 : UInt16) <<< d.toUInt16).toBitVec.getLsbD m.toNat =
          (1#16 <<< (d.toUInt16.toBitVec.toNat % 16)).getLsbD m.toNat := rfl
      rw [hsh, BitVec.getLsbD_shiftLeft]
      have hdMod : d.toUInt16.toBitVec.toNat % 16 = d.toNat := by
        change d.toNat % 16 = d.toNat; exact Nat.mod_eq_of_lt (by omega)
      rw [hdMod]
      by_cases hge : d.toNat ≤ m.toNat
      · have hpos : m.toNat - d.toNat ≠ 0 := by omega
        have h1 : (1#16 : BitVec 16).getLsbD (m.toNat - d.toNat) = false := by
          have : ∀ k : Fin 16, k.val ≠ 0 → (1#16 : BitVec 16).getLsbD k.val = false := by decide
          exact this ⟨m.toNat - d.toNat, by omega⟩ hpos
        simp [h1]
      · simp [hge]
    · unfold regBit IrOpView.regBit; simp [hd]
  simp [hbit]

/-! ## 2. Program Call/Macro Flag Scanner -/

/-- Exact flags scanned once over `p.slots` (`0 .. p.numSlots - 1`). -/
structure ProgFlags where
  hasCallImm  : Bool := false
  hasCallReg  : Bool := false
  hasMacroOp  : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

@[inline] def ProgFlags.hasIntCalls (f : ProgFlags) : Bool :=
  f.hasCallImm || f.hasCallReg

def scanProgFlagsLoop (p : PackedIrProg) : Nat → Nat → ProgFlags → ProgFlags
  | 0, _, fl => fl
  | rem + 1, i, fl =>
    let fl' := match p.getSlot i with
      | .callImm _ => { fl with hasCallImm := true }
      | .callReg _ => { fl with hasCallReg := true }
      | .macroOp _ _ _ _ _ _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => { fl with hasMacroOp := true }
      | _ => fl
    scanProgFlagsLoop p rem (i + 1) fl'

def scanProgFlags (p : PackedIrProg) : ProgFlags :=
  scanProgFlagsLoop p p.numSlots 0 {}

private theorem scanProgFlagsLoop_mono (p : PackedIrProg) :
    ∀ rem i fl,
      (fl.hasCallImm = true → (scanProgFlagsLoop p rem i fl).hasCallImm = true) ∧
      (fl.hasCallReg = true → (scanProgFlagsLoop p rem i fl).hasCallReg = true) ∧
      (fl.hasMacroOp = true → (scanProgFlagsLoop p rem i fl).hasMacroOp = true)
  | 0, _, _ => ⟨id, id, id⟩
  | rem + 1, i, fl => by
    dsimp only [scanProgFlagsLoop]
    let fl' := match p.getSlot i with
      | .callImm _ => { fl with hasCallImm := true }
      | .callReg _ => { fl with hasCallReg := true }
      | .macroOp _ _ _ _ _ _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => { fl with hasMacroOp := true }
      | _ => fl
    have ih := scanProgFlagsLoop_mono p rem (i + 1) fl'
    refine ⟨fun h => ih.1 (by dsimp only [fl']; cases p.getSlot i <;> simp [h]),
            fun h => ih.2.1 (by dsimp only [fl']; cases p.getSlot i <;> simp [h]),
            fun h => ih.2.2 (by dsimp only [fl']; cases p.getSlot i <;> simp [h])⟩

private theorem scanProgFlagsLoop_spec (p : PackedIrProg) :
    ∀ rem i fl pc, i ≤ pc → pc < i + rem →
      let out := scanProgFlagsLoop p rem i fl
      (∀ tgt, p.getSlot pc = .callImm tgt → out.hasCallImm = true) ∧
      (∀ r, p.getSlot pc = .callReg r → out.hasCallReg = true) ∧
      (∀ k s ct ca r0 r1 r2 r3 a0 a1, p.getSlot pc = .macroOp k s ct ca r0 r1 r2 r3 a0 a1 → out.hasMacroOp = true) ∧
      (∀ b1 b2 op c d s o i1 i2, p.getSlot pc = .fusedCmpBranch b1 b2 op c d s o i1 i2 → out.hasMacroOp = true)
  | 0, _, _, _, hle, hlt => by omega
  | rem + 1, i, fl, pc, hle, hlt => by
    dsimp only [scanProgFlagsLoop]
    let fl' := match p.getSlot i with
      | .callImm _ => { fl with hasCallImm := true }
      | .callReg _ => { fl with hasCallReg := true }
      | .macroOp _ _ _ _ _ _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => { fl with hasMacroOp := true }
      | _ => fl
    by_cases heq : pc = i
    · subst heq
      have hm := scanProgFlagsLoop_mono p rem (pc + 1) fl'
      refine ⟨fun tgt h => hm.1 (by dsimp only [fl']; rw [h]),
              fun r h => hm.2.1 (by dsimp only [fl']; rw [h]),
              fun k s ct ca r0 r1 r2 r3 a0 a1 h => hm.2.2 (by dsimp only [fl']; rw [h]),
              fun b1 b2 op c d s o i1 i2 h => hm.2.2 (by dsimp only [fl']; rw [h])⟩
    · exact scanProgFlagsLoop_spec p rem (i + 1) fl' pc (by omega) (by omega)

theorem scanProgFlags_noCallImm {p : PackedIrProg} (h : (scanProgFlags p).hasCallImm = false)
    {pc : Nat} (hlt : pc < p.numSlots) (tgt : UInt32) : p.getSlot pc ≠ .callImm tgt := by
  intro heq
  have hs := (scanProgFlagsLoop_spec p p.numSlots 0 {} pc (Nat.zero_le _) (by omega)).1 tgt heq
  change (scanProgFlags p).hasCallImm = true at hs
  rw [hs] at h; cases h

theorem scanProgFlags_noCallReg {p : PackedIrProg} (h : (scanProgFlags p).hasCallReg = false)
    {pc : Nat} (hlt : pc < p.numSlots) (r : Reg) : p.getSlot pc ≠ .callReg r := by
  intro heq
  have hs := (scanProgFlagsLoop_spec p p.numSlots 0 {} pc (Nat.zero_le _) (by omega)).2.1 r heq
  change (scanProgFlags p).hasCallReg = true at hs
  rw [hs] at h; cases h

theorem scanProgFlags_noMacroOp {p : PackedIrProg} (h : (scanProgFlags p).hasMacroOp = false)
    {pc : Nat} (hlt : pc < p.numSlots) :
    (∀ k s ct ca r0 r1 r2 r3 a0 a1, p.getSlot pc ≠ .macroOp k s ct ca r0 r1 r2 r3 a0 a1) ∧
    (∀ b1 b2 op c d s o i1 i2, p.getSlot pc ≠ .fusedCmpBranch b1 b2 op c d s o i1 i2) := by
  have hs := scanProgFlagsLoop_spec p p.numSlots 0 {} pc (Nat.zero_le _) (by omega)
  refine ⟨fun k s ct ca r0 r1 r2 r3 a0 a1 heq => ?_,
          fun b1 b2 op c d s o i1 i2 heq => ?_⟩
  · have h1 : (scanProgFlags p).hasMacroOp = true := hs.2.2.1 k s ct ca r0 r1 r2 r3 a0 a1 heq
    rw [h1] at h; cases h
  · have h2 : (scanProgFlags p).hasMacroOp = true := hs.2.2.2 b1 b2 op c d s o i1 i2 heq
    rw [h2] at h; cases h

/-! ## 3. Zero-Validator Well-Founded Backward Slot-Liveness Fixpoint -/

/-- Exact `(useMask, defMask)` of a single slot op under universal `SyscallPcWf` + `OutcomeObsEq`. -/
@[inline] def liveSlotUseDef (exitMask : UInt16) (op : IrOpView) : UInt16 × UInt16 :=
  match op with
  | .empty => (0, allRegsMask)
  | .nop _ | .ja _ => (0, 0)
  | .alu64Imm aop dst _ | .alu32Imm aop dst _ =>
    let db := regBit dst
    if aop == .mov then (0, db) else (db, db)
  | .alu64Reg aop dst src | .alu32Reg aop dst src =>
    let db := regBit dst
    let sb := regBit src
    if aop == .mov then (sb, db)
    else if aop == .neg then (db, db)
    else (db ||| sb, db)
  | .endian _ dst => (regBit dst, regBit dst)
  | .lddw dst _ => (0, regBit dst)
  | .ldx _ dst src _ | .fastWinLoad _ _ dst src _ _ => (regBit src, regBit dst)
  | .fastFrameLoad _ dst _ => (regBit 10, regBit dst)
  | .stx _ dst src _ | .fastWinStoreReg _ _ dst src _ _ => (regBit dst ||| regBit src, 0)
  | .stImm _ dst _ _ | .fastWinStoreImm _ _ dst _ _ _ => (regBit dst, 0)
  | .fastFrameStoreReg _ src _ => (regBit 10 ||| regBit src, 0)
  | .fastFrameStoreImm _ _ _ => (regBit 10, 0)
  | .frameBump _ => (regBit 10, regBit 10)
  | .checkedWindow _ _ base _ _ => (regBit base, 0)
  | .jcc64Imm _ dst _ _ | .jcc32Imm _ dst _ _ => (regBit dst, 0)
  | .jcc64Reg _ dst src _ | .jcc32Reg _ dst src _ => (regBit dst ||| regBit src, 0)
  | .exit => (exitMask, allRegsMask)
  | .callImm _ => (calleeSavedMask, 0)
  | .callSyscall _ | .callReg _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ =>
    (allRegsMask, 0)

/-- Read `live[pc]` from the flat `2 * numSlots`-byte table (`0` if OOB, since OOB halts `executionOverrun`). -/
@[inline] def getSlotLive (live : ByteArray) (numSlots pc : Nat) : UInt16 :=
  if pc < numSlots && 2 * pc + 2 ≤ live.size then
    readU16LE live (2 * pc) &&& allRegsMask
  else
    0

/-- One-slot backward liveness requirement from `live` at slot `pc`. -/
@[inline] def slotLiveReq (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray) (pc : Nat) : UInt16 :=
  let op := p.getSlot pc
  let (u, d) := liveSlotUseDef exitMask op
  let outM : UInt16 := match op with
    | .empty | .exit => 0
    | .ja off => getSlotLive live p.numSlots (jumpTargetPc pc off)
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
      getSlotLive live p.numSlots (jumpTargetPc pc off) ||| getSlotLive live p.numSlots (pc + 1)
    | .callImm tgt =>
      getSlotLive live p.numSlots tgt.toNat
    | .callSyscall _ | .callReg _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ =>
      allRegsMask
    | _ =>
      getSlotLive live p.numSlots (pc + op.slotSpan)
  (u ||| (outM &&& ~~~d)) &&& allRegsMask

/-- Exact 11-bit popcount (`0..11`) of `m &&& 0x07FF` (well-founded termination measure). -/
def pop11 (m : UInt16) : Nat :=
  let b (k : UInt16) : Nat := if ((m >>> k) &&& 1) == 1 then 1 else 0
  b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8 + b 9 + b 10

theorem pop11_le_11 (m : UInt16) : pop11 m ≤ 11 := by
  unfold pop11; dsimp only
  have hb : ∀ k : UInt16, (if ((m >>> k) &&& 1) == 1 then 1 else 0) ≤ 1 := fun k => by split <;> omega
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have h6 := hb 6; have h7 := hb 7; have h8 := hb 8; have h9 := hb 9; have h10 := hb 10
  omega

theorem pop11_and_allRegs (m : UInt16) : pop11 (m &&& allRegsMask) = pop11 m := by
  unfold pop11; dsimp only
  have hbit : ∀ k : UInt16, k.toNat < 11 →
      (((m &&& allRegsMask) >>> k) &&& 1) = ((m >>> k) &&& 1) := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨
             k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 ∨ k.toNat = 9 ∨ k.toNat = 10 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))))
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [allRegsMask]
      · have h1 : (1#16 : BitVec 16).getLsbD i = false := by
          have : ∀ x : Fin 16, x.val ≠ 0 → (1#16 : BitVec 16).getLsbD x.val = false := by decide
          exact this ⟨i, hi⟩ hi0
        simp [UInt16.toBitVec_and, BitVec.getLsbD_and, h1]
  simp only [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
             hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide), hbit 7 (by decide),
             hbit 8 (by decide), hbit 9 (by decide), hbit 10 (by decide)]

private theorem pop11_bit_eq (m : UInt16) (k : UInt16) (hk : k.toNat < 11) :
    (((m >>> k) &&& 1) == 1) = m.toBitVec.getLsbD k.toNat := by
  have hsh : ∀ j, (m >>> k).toBitVec.getLsbD j = m.toBitVec.getLsbD (k.toNat + j) := by
    intro j
    change (m.toBitVec >>> (k.toBitVec.toNat % 16)).getLsbD j = _
    rw [BitVec.getLsbD_ushiftRight]
    have hmod : k.toBitVec.toNat % 16 = k.toNat := by
      change k.toNat % 16 = k.toNat; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have h1 : (((m >>> k) &&& 1) == 1) = true ↔ m.toBitVec.getLsbD k.toNat = true := by
    constructor
    · intro h
      have heq : ((m >>> k) &&& 1) = 1 := beq_iff_eq.mp h
      have h0 := congrArg (fun u : UInt16 => u.toBitVec.getLsbD 0) heq
      rw [UInt16.toBitVec_and, BitVec.getLsbD_and, hsh 0, Nat.add_zero] at h0
      have h1b : (1 : UInt16).toBitVec.getLsbD 0 = true := by decide
      rw [h1b, Bool.and_true] at h0
      exact h0
    · intro h
      apply beq_iff_eq.mpr
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [UInt16.toBitVec_and, BitVec.getLsbD_and, hsh i]
      by_cases hi0 : i = 0
      · subst hi0
        have h1b : (1 : UInt16).toBitVec.getLsbD 0 = true := by decide
        rw [Nat.add_zero, h, h1b]; rfl
      · have h1b : (1 : UInt16).toBitVec.getLsbD i = false := by
          have : ∀ x : Fin 16, x.val ≠ 0 → (1#16 : BitVec 16).getLsbD x.val = false := by decide
          exact this ⟨i, hi⟩ hi0
        rw [h1b, Bool.and_false]
  cases hb : m.toBitVec.getLsbD k.toNat
  · cases h2 : (((m >>> k) &&& 1) == 1) with
    | false => rfl
    | true => rw [h1] at h2; rw [hb] at h2; cases h2
  · exact h1.mpr hb

theorem pop11_strict_of_or_ne (old req : UInt16)
    (_hold : (old &&& allRegsMask) = old) (hreq : (req &&& allRegsMask) = req)
    (hne : (old ||| req) ≠ old) :
    pop11 old < pop11 (old ||| req) := by
  have hbit_le : ∀ k : UInt16, k.toNat < 11 →
      (if ((old >>> k) &&& 1) == 1 then 1 else 0) ≤
      (if (((old ||| req) >>> k) &&& 1) == 1 then 1 else 0) := by
    intro k hk
    rw [pop11_bit_eq old k hk, pop11_bit_eq (old ||| req) k hk]
    simp only [UInt16.toBitVec_or, BitVec.getLsbD_or]
    cases old.toBitVec.getLsbD k.toNat <;> simp
  have hex : ∃ k : Nat, k < 11 ∧ old.toBitVec.getLsbD k = false ∧ req.toBitVec.getLsbD k = true := by
    apply Classical.byContradiction
    intro hno
    apply hne
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt16.toBitVec_or, BitVec.getLsbD_or]
    by_cases hi11 : i < 11
    · cases ho : old.toBitVec.getLsbD i
      · cases hr : req.toBitVec.getLsbD i
        · rfl
        · exact absurd ⟨i, hi11, ho, hr⟩ hno
      · simp
    · have hzero : (allRegsMask : UInt16).toBitVec.getLsbD i = false := by
        have : ∀ x : Fin 16, ¬ x.val < 11 → (allRegsMask : UInt16).toBitVec.getLsbD x.val = false := by decide
        exact this ⟨i, hi⟩ hi11
      have hri := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) hreq
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, hzero, Bool.and_false] at hri
      rw [← hri]; simp
  obtain ⟨k, hk11, hko, hkr⟩ := hex
  have hstrict : (if ((old >>> UInt16.ofNat k) &&& 1) == 1 then 1 else 0) <
      (if (((old ||| req) >>> UInt16.ofNat k) &&& 1) == 1 then 1 else 0) := by
    have hkN : (UInt16.ofNat k).toNat = k := by
      simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 16 by omega)]
    rw [pop11_bit_eq old (UInt16.ofNat k) (by omega),
        pop11_bit_eq (old ||| req) (UInt16.ofNat k) (by omega), hkN]
    simp [UInt16.toBitVec_or, BitVec.getLsbD_or, hko, hkr]
  unfold pop11; dsimp only
  have h0 := hbit_le 0 (by decide); have h1 := hbit_le 1 (by decide); have h2 := hbit_le 2 (by decide)
  have h3 := hbit_le 3 (by decide); have h4 := hbit_le 4 (by decide); have h5 := hbit_le 5 (by decide)
  have h6 := hbit_le 6 (by decide); have h7 := hbit_le 7 (by decide); have h8 := hbit_le 8 (by decide)
  have h9 := hbit_le 9 (by decide); have h10 := hbit_le 10 (by decide)
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (if ((old >>> 0) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 0) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 1) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 1) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 2) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 2) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 3) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 3) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 4) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 4) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 5) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 5) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 6) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 6) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 7) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 7) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 8) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 8) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 9) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 9) &&& 1) == 1 then 1 else 0) at hstrict; omega
  · change (if ((old >>> 10) &&& 1) == 1 then 1 else 0) < (if (((old ||| req) >>> 10) &&& 1) == 1 then 1 else 0) at hstrict; omega

/-- Total 11-bit popcount across slots `0 .. n - 1` of `live` (bounded by `11 * n`). -/
def totalPop11 (live : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => totalPop11 live n + pop11 (readU16LE live (2 * n))

theorem totalPop11_le (live : ByteArray) : ∀ n, totalPop11 live n ≤ 11 * n
  | 0 => by simp [totalPop11]
  | n + 1 => by
    unfold totalPop11
    have ih := totalPop11_le live n
    have hp := pop11_le_11 (readU16LE live (2 * n))
    omega

theorem totalPop11_writeU16LE (live : ByteArray) (idx : Nat) (v : UInt16)
    (hsz : 2 * idx + 2 ≤ live.size) :
    ∀ n,
      (n ≤ idx → totalPop11 (writeU16LE live (2 * idx) v) n = totalPop11 live n) ∧
      (idx < n → totalPop11 (writeU16LE live (2 * idx) v) n + pop11 (readU16LE live (2 * idx)) =
        totalPop11 live n + pop11 v)
  | 0 => ⟨fun _ => rfl, fun h => by omega⟩
  | n + 1 => by
    have ih := totalPop11_writeU16LE live idx v hsz n
    constructor
    · intro hle
      unfold totalPop11
      rw [ih.1 (by omega), readU16LE_writeU16LE_disjoint live (2 * idx) (2 * n) v (Or.inr (by omega))]
    · intro hlt
      unfold totalPop11
      by_cases heq : idx = n
      · subst heq
        rw [ih.1 (Nat.le_refl _), readU16LE_writeU16LE_self live (2 * idx) v hsz]
        omega
      · rw [readU16LE_writeU16LE_disjoint live (2 * idx) (2 * n) v (Or.inl (by omega))]
        have := ih.2 (by omega)
        omega

/-- One backward linear sweep over slots `rem - 1` down to `0` updating `live` monotonically. -/
def sweepLiveBack (p : PackedIrProg) (exitMask : UInt16) :
    Nat → ByteArray → Bool → ByteArray × Bool
  | 0, live, changed => (live, changed)
  | i + 1, live, changed =>
    let old := readU16LE live (2 * i) &&& allRegsMask
    let req := slotLiveReq p exitMask live i
    let nxt := old ||| req
    if nxt != old then
      sweepLiveBack p exitMask i (writeU16LE live (2 * i) nxt) true
    else
      sweepLiveBack p exitMask i live changed

private theorem sweepLiveBack_props (p : PackedIrProg) (exitMask : UInt16) :
    ∀ n live changed, live.size = 2 * p.numSlots → n ≤ p.numSlots →
      let (live', ch') := sweepLiveBack p exitMask n live changed
      live'.size = 2 * p.numSlots ∧
      (changed = true → ch' = true) ∧
      (ch' = false → live' = live ∧ ∀ pc, pc < n → maskSub (slotLiveReq p exitMask live pc) (getSlotLive live p.numSlots pc)) ∧
      totalPop11 live p.numSlots ≤ totalPop11 live' p.numSlots ∧
      (changed = false → ch' = true → totalPop11 live p.numSlots < totalPop11 live' p.numSlots)
  | 0, live, changed, hsz, _ =>
    ⟨hsz, id, fun _ => ⟨rfl, fun _ h => by omega⟩, Nat.le_refl _, fun hc h' => by rw [hc] at h'; cases h'⟩
  | i + 1, live, changed, hsz, hle => by
    unfold sweepLiveBack
    dsimp only
    by_cases hne : (((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i) !=
                    (readU16LE live (2 * i) &&& allRegsMask)) = true
    · simp only [hne, ↓reduceIte]
      let old := readU16LE live (2 * i) &&& allRegsMask
      let req := slotLiveReq p exitMask live i
      let nxt := old ||| req
      have hszW : (writeU16LE live (2 * i) nxt).size = 2 * p.numSlots := by rw [writeU16LE_size]; exact hsz
      have ih := sweepLiveBack_props p exitMask i (writeU16LE live (2 * i) nxt) true hszW (by omega)
      have hpopEq := (totalPop11_writeU16LE live i nxt (by omega) p.numSlots).2 (by omega)
      have holdM : (old &&& allRegsMask) = old := by
        dsimp only [old]; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]; cases allRegsMask.toBitVec.getLsbD k <;> simp
      have hreqM : (req &&& allRegsMask) = req := by
        dsimp only [req, slotLiveReq]; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]; cases allRegsMask.toBitVec.getLsbD k <;> simp
      have hne' : nxt ≠ old := bne_iff_ne.mp hne
      have hltPop : pop11 (readU16LE live (2 * i)) < pop11 nxt := by
        rw [← pop11_and_allRegs (readU16LE live (2 * i))]
        exact pop11_strict_of_or_ne old req holdM hreqM hne'
      have hlePop : totalPop11 live p.numSlots ≤ totalPop11 (sweepLiveBack p exitMask i (writeU16LE live (2 * i) nxt) true).1 p.numSlots := by
        have := ih.2.2.2.1; omega
      have hltPopAll : totalPop11 live p.numSlots < totalPop11 (sweepLiveBack p exitMask i (writeU16LE live (2 * i) nxt) true).1 p.numSlots := by
        have := ih.2.2.2.1; omega
      exact ⟨ih.1, fun _ => ih.2.1 rfl, (fun hf => by rw [ih.2.1 rfl] at hf; cases hf),
             hlePop, fun _ _ => hltPopAll⟩
    · simp only [hne]
      let old := readU16LE live (2 * i) &&& allRegsMask
      let req := slotLiveReq p exitMask live i
      let nxt := old ||| req
      have ih := sweepLiveBack_props p exitMask i live changed hsz (by omega)
      have heq : (old ||| req) = old := by
        have : (nxt == old) = true := by
          cases hbeq : (nxt == old)
          · exfalso; apply hne; change (nxt != old) = true; simp [bne, hbeq]
          · rfl
        exact beq_iff_eq.mp this
      refine ⟨ih.1, ih.2.1, fun hf => ?_, ih.2.2.2.1, ih.2.2.2.2⟩
      obtain ⟨hlEq, hall⟩ := ih.2.2.1 hf
      refine ⟨hlEq, fun pc hpc => ?_⟩
      by_cases hpci : pc = i
      · subst hpci
        have hget : getSlotLive live p.numSlots pc = old := by
          unfold getSlotLive; simp [show pc < p.numSlots by omega, show 2 * pc + 2 ≤ live.size by omega, old]
        rw [hget]
        exact maskSub_of_or_eq heq
      · exact hall pc (by omega)

/-- **Zero-Validator Well-Founded Backward Liveness Fixpoint (`livenessFixpoint`):**
    Terminates strictly via `11 * p.numSlots - totalPop11 live p.numSlots`, returning a `2 * numSlots`
    flat `ByteArray` that satisfies the full backward dataflow inequality by construction! -/
def livenessFixpoint (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray)
    (hsz : live.size = 2 * p.numSlots) : ByteArray :=
  let res := sweepLiveBack p exitMask p.numSlots live false
  if hch : res.2 = true then
    have hprops := sweepLiveBack_props p exitMask p.numSlots live false hsz (Nat.le_refl _)
    have hlt : totalPop11 live p.numSlots < totalPop11 res.1 p.numSlots := hprops.2.2.2.2 rfl hch
    have hle : totalPop11 res.1 p.numSlots ≤ 11 * p.numSlots := totalPop11_le res.1 p.numSlots
    have : 11 * p.numSlots - totalPop11 res.1 p.numSlots < 11 * p.numSlots - totalPop11 live p.numSlots := by omega
    livenessFixpoint p exitMask res.1 hprops.1
  else
    res.1
termination_by 11 * p.numSlots - totalPop11 live p.numSlots

private theorem livenessFixpoint_spec_aux (p : PackedIrProg) (exitMask : UInt16) :
    ∀ k (live : ByteArray) (hsz : live.size = 2 * p.numSlots),
      11 * p.numSlots - totalPop11 live p.numSlots ≤ k →
      let out := livenessFixpoint p exitMask live hsz
      out.size = 2 * p.numSlots ∧
      ∀ pc, pc < p.numSlots → maskSub (slotLiveReq p exitMask out pc) (getSlotLive out p.numSlots pc) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro live hsz hle
    rw [livenessFixpoint]
    dsimp only
    have hprops := sweepLiveBack_props p exitMask p.numSlots live false hsz (Nat.le_refl _)
    split
    · rename_i hch
      have hlt : totalPop11 live p.numSlots < totalPop11 (sweepLiveBack p exitMask p.numSlots live false).1 p.numSlots :=
        hprops.2.2.2.2 rfl hch
      have hle' : totalPop11 (sweepLiveBack p exitMask p.numSlots live false).1 p.numSlots ≤ 11 * p.numSlots :=
        totalPop11_le _ p.numSlots
      have hdec : 11 * p.numSlots - totalPop11 (sweepLiveBack p exitMask p.numSlots live false).1 p.numSlots < k := by omega
      exact ih (11 * p.numSlots - totalPop11 (sweepLiveBack p exitMask p.numSlots live false).1 p.numSlots) hdec _ hprops.1 (Nat.le_refl _)
    · rename_i hch
      have hfalse : (sweepLiveBack p exitMask p.numSlots live false).2 = false := by
        cases hb : (sweepLiveBack p exitMask p.numSlots live false).2
        · rfl
        · exact absurd hb hch
      obtain ⟨hlEq, hall⟩ := hprops.2.2.1 hfalse
      refine ⟨hprops.1, fun pc hpc => ?_⟩
      rw [hlEq]
      exact hall pc hpc

theorem livenessFixpoint_size (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray)
    (hsz : live.size = 2 * p.numSlots) :
    (livenessFixpoint p exitMask live hsz).size = 2 * p.numSlots :=
  (livenessFixpoint_spec_aux p exitMask _ live hsz (Nat.le_refl _)).1

theorem livenessFixpoint_sound (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray)
    (hsz : live.size = 2 * p.numSlots) :
    let out := livenessFixpoint p exitMask live hsz
    ∀ pc, pc < p.numSlots → maskSub (slotLiveReq p exitMask out pc) (getSlotLive out p.numSlots pc) :=
  (livenessFixpoint_spec_aux p exitMask _ live hsz (Nat.le_refl _)).2

/-- Compute canonical `exitMask` (`0x0001` when `!hasIntCalls`, `0x003F` when `hasIntCalls`)
    and run the verified zero-validator backward slot-liveness fixpoint. -/
def computeVerifiedLiveness (p : PackedIrProg) (fl : ProgFlags) : UInt16 × ByteArray :=
  let exitMask : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
  let init := zeroByteArray (2 * p.numSlots)
  (exitMask, livenessFixpoint p exitMask init (zeroByteArray_size (2 * p.numSlots)))

theorem computeVerifiedLiveness_sound (p : PackedIrProg) (fl : ProgFlags) :
    let (exitMask, live) := computeVerifiedLiveness p fl
    live.size = 2 * p.numSlots ∧
    (fl.hasIntCalls = false → exitMask = exitUseMask) ∧
    (fl.hasIntCalls = true → exitMask = 0x003F) ∧
    ∀ pc, pc < p.numSlots → maskSub (slotLiveReq p exitMask live pc) (getSlotLive live p.numSlots pc) := by
  dsimp only [computeVerifiedLiveness]
  refine ⟨livenessFixpoint_size _ _ _ _,
          fun h => by simp [h],
          fun h => by simp [h],
          livenessFixpoint_sound _ _ _ _⟩

/-! ## 4. Liveness Relation `LiveRel`, Dominating Window Spec, & Untouched-Op Congruence -/

/-- Two `VmState`s agree on all architectural registers `r < 11` whose bit is set in `mask`. -/
def RegAgreeOn (mask : UInt16) (v1 v2 : VmState) : Prop :=
  ∀ r : Reg, r.toNat < 11 → (mask &&& regBit r) ≠ 0 → v1.getReg r = v2.getReg r

theorem regAgreeOn_mono {m1 m2 : UInt16} {v1 v2 : VmState}
    (hsub : maskSub m1 m2) (h : RegAgreeOn m2 v1 v2) : RegAgreeOn m1 v1 v2 :=
  fun r hr hbit => h r hr (regBit_live_of_maskSub hr hsub hbit)

theorem regAgreeOn_getReg {m : UInt16} {v1 v2 : VmState} {r : Reg}
    (h : RegAgreeOn m v1 v2) (hr : r.toNat < 11) (hsub : maskSub (regBit r) m) :
    v1.getReg r = v2.getReg r := by
  apply h r hr
  apply regBit_live_of_maskSub hr hsub
  rw [regBit_ne_zero_iff r (regBit r) hr]
  unfold regBit IrOpView.regBit; simp only [hr, ↓reduceIte]
  have hsh : ((1 : UInt16) <<< r.toUInt16).toBitVec.getLsbD r.toNat =
      (1#16 <<< (r.toUInt16.toBitVec.toNat % 16)).getLsbD r.toNat := rfl
  rw [hsh, BitVec.getLsbD_shiftLeft]
  have hrMod : r.toUInt16.toBitVec.toNat % 16 = r.toNat := by
    change r.toNat % 16 = r.toNat; exact Nat.mod_eq_of_lt (by omega)
  rw [hrMod]; simp [show r.toNat < 16 by omega]

theorem regAgreeOn_setReg {m : UInt16} {v1 v2 : VmState} (dst : Reg) (val1 val2 : UInt64)
    (hwf1 : RegsWf v1) (hwf2 : RegsWf v2)
    (hval : (m &&& regBit dst) ≠ 0 → val1 = val2)
    (hrest : RegAgreeOn (m &&& ~~~(regBit dst)) v1 v2) :
    RegAgreeOn m (v1.setReg dst val1) (v2.setReg dst val2) := by
  intro r hr hbit
  by_cases heq : r = dst
  · subst heq
    rw [vmState_getReg_setReg_self v1 r val1 (by unfold RegsWf at hwf1; omega),
        vmState_getReg_setReg_self v2 r val2 (by unfold RegsWf at hwf2; omega)]
    exact hval hbit
  · rw [vmState_getReg_setReg_ne v1 dst r val1 heq,
        vmState_getReg_setReg_ne v2 dst r val2 heq]
    exact hrest r hr ((regBit_test_and_not_def r dst m hr heq).mpr hbit)

theorem regAgreeOn_allRegs_eq {v1 v2 : VmState} (h : RegAgreeOn allRegsMask v1 v2) :
    ∀ r : Reg, r.toNat < 11 → v1.getReg r = v2.getReg r := fun r hr =>
  regAgreeOn_getReg h hr (regBit_and_allRegs r)

/-- Dominating intra-block checked-window fact at a slot `pc`. -/
structure WinFact where
  baseReg  : Reg
  minOff   : Int32
  span     : UInt32
  writable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Three-state dominating window expectation at a slot `pc`:
    - `.any`: no window guarantee needed
    - `.empty`: runtime window slot MUST be `none` (used on untouched macro tail slots!)
    - `.exact wf`: if runtime window slot is `some lw`, then `lw` matches `wf` -/
inductive WinExpect where
  | any
  | empty
  | exact (wf : WinFact)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Runtime validity of a `WinExpect` relative to `st.getWin ws`. -/
def WinExpectHolds (st : PackedIrState) (ws : UInt8) : WinExpect → Prop
  | .any      => True
  | .empty    => st.getWin ws = none
  | .exact wf =>
    ∀ lw, st.getWin ws = some lw →
      lw.baseReg = wf.baseReg ∧ lw.minOff = wf.minOff.toInt ∧
      lw.span = wf.span.toNat ∧ lw.writable = wf.writable

/-- Ordering `.empty ≤ .exact wf ≤ .any` on window expectations. -/
def WinExpect.le : WinExpect → WinExpect → Prop
  | _, .any             => True
  | .empty, _           => True
  | .exact w1, .exact w2 => w1 = w2
  | _, _                => False

/-- Update a `WinExpect` across a register write `setReg r`. -/
@[inline] def WinExpect.afterWrite (r : Reg) : WinExpect → WinExpect
  | .any      => .any
  | .empty    => .empty
  | .exact wf => if wf.baseReg == r then .empty else .exact wf

theorem winExpectHolds_of_none {st : PackedIrState} {ws : UInt8}
    (h : st.getWin ws = none) : ∀ e, WinExpectHolds st ws e
  | .any     => trivial
  | .empty   => h
  | .exact _ => fun _ hlw => by rw [h] at hlw; cases hlw

theorem winExpectHolds_mono {st : PackedIrState} {ws : UInt8} {e1 e2 : WinExpect}
    (hle : e1.le e2) (h : WinExpectHolds st ws e1) : WinExpectHolds st ws e2 := by
  cases e1 with
  | any =>
    cases e2 with
    | any => trivial
    | empty => exact False.elim hle
    | exact _ => exact False.elim hle
  | empty => exact winExpectHolds_of_none h e2
  | exact w1 =>
    cases e2 with
    | any => trivial
    | empty => exact False.elim hle
    | exact w2 =>
      have heq : w1 = w2 := hle
      subst heq; exact h

theorem winExpectHolds_setReg {st : PackedIrState} {ws : UInt8} {e : WinExpect}
    (dst : Reg) (v : UInt64) (npc : Nat) (h : WinExpectHolds st ws e) :
    WinExpectHolds (st.setReg dst v npc) ws (e.afterWrite dst) := by
  have hbind : (st.setReg dst v npc).getWin ws =
      PackedIrState.invalidateWin (st.getWin ws) dst := by
    by_cases h0 : ws == 0
    · simp [PackedIrState.setReg, PackedIrState.getWin, h0]
    · simp [PackedIrState.setReg, PackedIrState.getWin, h0]
  cases e with
  | any => trivial
  | empty =>
    change (st.setReg dst v npc).getWin ws = none
    rw [hbind, h]; rfl
  | exact wf =>
    unfold WinExpect.afterWrite
    by_cases hbr : wf.baseReg == dst
    · simp only [hbr, ↓reduceIte]
      change (st.setReg dst v npc).getWin ws = none
      rw [hbind]
      cases hw : st.getWin ws with
      | none => rfl
      | some lw =>
        have hm := h lw hw
        have heq : (lw.baseReg == dst) = true := by rw [hm.1]; exact hbr
        simp [PackedIrState.invalidateWin, heq]
    · simp only [hbr]
      intro lw hlw
      rw [hbind] at hlw
      cases hw : st.getWin ws with
      | none => rw [hw] at hlw; cases hlw
      | some lw0 =>
        rw [hw] at hlw; dsimp only [PackedIrState.invalidateWin] at hlw
        split at hlw
        · cases hlw
        · injection hlw with hlwEq; subst hlwEq
          exact h lw0 hw

/-- Per-slot dominating window expectations tracked across `p2`. -/
abbrev WinSpecFn := Nat → WinExpect × WinExpect

def WinSpecHolds (wsSpec : WinSpecFn) (st : PackedIrState) : Prop :=
  st.coldMidBlock = false →
    WinExpectHolds st 0 (wsSpec st.vm.pc).1 ∧
    WinExpectHolds st 1 (wsSpec st.vm.pc).2

theorem winSpecHolds_of_wins_none {wsSpec : WinSpecFn} {st : PackedIrState}
    (h0 : st.win0 = none) (h1 : st.win1 = none) : WinSpecHolds wsSpec st := by
  intro _
  exact ⟨winExpectHolds_of_none (by unfold PackedIrState.getWin; simp [h0]) _,
         winExpectHolds_of_none (by unfold PackedIrState.getWin; simp [h1]) _⟩

theorem winSpecHolds_clearWins (wsSpec : WinSpecFn) (vm : VmState) (cold : Bool) :
    WinSpecHolds wsSpec (PackedIrState.clearWins vm cold) :=
  winSpecHolds_of_wins_none rfl rfl

/-- Single-step window-expectation compatibility at slot `pc` for an untouched non-macro op. -/
def WinStepOk (wsSpec : WinSpecFn) (pc : Nat) (op : IrOpView) : Prop :=
  let cur := wsSpec pc
  let nxt := wsSpec (pc + op.slotSpan)
  match op with
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    (cur.1.afterWrite dst).le nxt.1 ∧ (cur.2.afterWrite dst).le nxt.2
  | .frameBump _ =>
    (cur.1.afterWrite 10).le nxt.1 ∧ (cur.2.afterWrite 10).le nxt.2
  | .nop _ | .stx _ _ _ _ | .stImm _ _ _ _
  | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _ =>
    cur.1.le nxt.1 ∧ cur.2.le nxt.2
  | .checkedWindow ws wr base minOff span =>
    let wf : WinFact := ⟨base, minOff, span, wr⟩
    if ws == 0 then (WinExpect.exact wf).le nxt.1 ∧ cur.2.le nxt.2
    else cur.1.le nxt.1 ∧ (WinExpect.exact wf).le nxt.2
  | _ => True

/-- Program header equality preserved by macro/branch fusion passes.
    When `hasCallReg = true`, `leaders` is preserved identically so `coldMidBlock`
    landing checks match verbatim; when `hasCallReg = false`, `coldMidBlock` is
    never entered (`LiveRel.noCold`), so clearing interior diamond leader bits on
    fused spans is semantics-preserving while keeping `CfgSummary` blocks whole. -/
structure MacroHeaderEq (p2 p1 : PackedIrProg) (hasCallReg : Bool) : Prop where
  versionEq  : p2.version = p1.version
  cfgEq      : p2.cfg = p1.cfg
  numSlotsEq : p2.numSlots = p1.numSlots
  entryPcEq  : p2.entryPc = p1.entryPc
  rawTextEq  : p2.rawText = p1.rawText
  leadersEq  : hasCallReg = true → p2.leaders = p1.leaders

theorem MacroHeaderEq.isLeader_eq {p2 p1 : PackedIrProg} {hasCallReg : Bool}
    (h : MacroHeaderEq p2 p1 hasCallReg) (hcr : hasCallReg = true) (pc : Nat) :
    p2.isLeader pc = p1.isLeader pc := by
  unfold PackedIrProg.isLeader; rw [h.leadersEq hcr]

/-- **Core Simulation Relation for `macroAndBranchFusionPass` (`LiveRel`):**
    Tracks observable state equality, exact fault/tail-reg agreement (yielding literal
    `s2.vm = s1.vm` whenever `allRegsMask` is live), liveness-guarded register agreement
    (full 11-reg agreement in `coldMidBlock = true`), `RegsWf`, `PackedIrStateValid`,
    frame emptiness on call-free programs, `coldWinsNone`, and intra-block `WinSpecHolds`. -/
structure LiveRel (p : PackedIrProg) (fl : ProgFlags) (live : ByteArray) (wsSpec : WinSpecFn)
    (s2 s1 : PackedIrState) : Prop where
  pcEq              : s2.vm.pc = s1.vm.pc
  cuEq              : s2.vm.cu = s1.vm.cu
  framesEq          : s2.vm.frames = s1.vm.frames
  memEq             : s2.vm.mem = s1.vm.mem
  faultVaddrEq      : s2.vm.faultVaddr = s1.vm.faultVaddr
  faultLenEq        : s2.vm.faultLen = s1.vm.faultLen
  faultKindEq       : s2.vm.faultKind = s1.vm.faultKind
  returnDataEq      : s2.vm.returnData = s1.vm.returnData
  returnProgramIdEq : s2.vm.returnProgramId = s1.vm.returnProgramId
  regsSizeEq        : s2.vm.regs.size = s1.vm.regs.size
  regsHiEq          : ∀ i, 11 ≤ i → i < s1.vm.regs.size → s2.vm.regs[i]! = s1.vm.regs[i]!
  coldEq            : s2.coldMidBlock = s1.coldMidBlock
  coldWinsNone      : s2.coldMidBlock = true → s2.win0 = none ∧ s2.win1 = none
  wf2               : RegsWf s2.vm
  wf1               : RegsWf s1.vm
  valid2            : PackedIrStateValid s2
  valid1            : PackedIrStateValid s1
  noFrames          : fl.hasIntCalls = false → s1.vm.frames = #[]
  noCold            : fl.hasCallReg = false → s1.coldMidBlock = false
  regsLive          : RegAgreeOn (if s1.coldMidBlock then allRegsMask else getSlotLive live p.numSlots s1.vm.pc) s2.vm s1.vm
  winSpec2          : WinSpecHolds wsSpec s2

theorem liveRel_vmObsEq {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray} {wsSpec : WinSpecFn}
    {s2 s1 : PackedIrState} (h : LiveRel p fl live wsSpec s2 s1) : VmObsEq s2.vm s1.vm :=
  ⟨h.pcEq, h.cuEq, h.framesEq, h.memEq⟩

theorem liveRel_init (p : PackedIrProg) (fl : ProgFlags) (live : ByteArray) (wsSpec : WinSpecFn)
    (st : VmState) (he : EntryState p st) :
    LiveRel p fl live wsSpec { vm := st } { vm := st } where
  pcEq              := rfl
  cuEq              := rfl
  framesEq          := rfl
  memEq             := rfl
  faultVaddrEq      := rfl
  faultLenEq        := rfl
  faultKindEq       := rfl
  returnDataEq      := rfl
  returnProgramIdEq := rfl
  regsSizeEq        := rfl
  regsHiEq          := fun _ _ _ => rfl
  coldEq            := rfl
  coldWinsNone      := fun h => by cases h
  wf2               := he.regsWf
  wf1               := he.regsWf
  valid2            := packedIrStateValid_init st
  valid1            := packedIrStateValid_init st
  noFrames          := fun _ => he.frames
  noCold            := fun _ => rfl
  regsLive          := fun _ _ _ => rfl
  winSpec2          := winSpecHolds_of_wins_none rfl rfl

theorem liveRel_getReg_any {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray} {wsSpec : WinSpecFn}
    {s2 s1 : PackedIrState} (h : LiveRel p fl live wsSpec s2 s1)
    {m : UInt16} (hm : RegAgreeOn m s2.vm s1.vm) (r : Reg)
    (hsub : r.toNat < 11 → maskSub (regBit r) m) :
    s2.vm.getReg r = s1.vm.getReg r := by
  by_cases hr : r.toNat < 11
  · exact regAgreeOn_getReg hm hr (hsub hr)
  · unfold VmState.getReg
    by_cases hlt : r.toNat < s1.vm.regs.size
    · exact h.regsHiEq r.toNat (by omega) hlt
    · have h1 : s1.vm.regs[r.toNat]! = 0 := getElem!_neg _ _ (by omega)
      have h2 : s2.vm.regs[r.toNat]! = 0 := getElem!_neg _ _ (by rw [h.regsSizeEq]; omega)
      rw [h1, h2]

theorem liveRel_vm_eq_of_allRegs {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray} {wsSpec : WinSpecFn}
    {s2 s1 : PackedIrState} (h : LiveRel p fl live wsSpec s2 s1)
    (hall : RegAgreeOn allRegsMask s2.vm s1.vm) :
    s2.vm = s1.vm := by
  have hregs : s2.vm.regs = s1.vm.regs := by
    apply Array.ext
    · exact h.regsSizeEq
    · intro i hi2 hi1
      have h2 : s2.vm.regs[i] = s2.vm.regs[i]! := (getElem!_pos (c := s2.vm.regs) i hi2).symm
      have h1 : s1.vm.regs[i] = s1.vm.regs[i]! := (getElem!_pos (c := s1.vm.regs) i hi1).symm
      rw [h2, h1]
      by_cases hi11 : i < 11
      · have hr : (UInt8.ofNat i).toNat = i := by
          simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 256 by omega)]
        have hg := regAgreeOn_allRegs_eq hall (UInt8.ofNat i) (by omega)
        unfold VmState.getReg at hg
        rwa [hr] at hg
      · exact h.regsHiEq i (by omega) hi1
  cases v2 : s2.vm
  cases v1 : s1.vm
  have hpc := h.pcEq; have hcu := h.cuEq; have hfr := h.framesEq; have hmem := h.memEq
  have hfv := h.faultVaddrEq; have hfl' := h.faultLenEq; have hfk := h.faultKindEq
  have hrd := h.returnDataEq; have hrp := h.returnProgramIdEq
  rw [v2, v1] at hregs hpc hcu hfr hmem hfv hfl' hfk hrd hrp
  dsimp only at hregs hpc hcu hfr hmem hfv hfl' hfk hrd hrp
  subst hregs; subst hpc; subst hcu; subst hfr; subst hmem; subst hfv; subst hfl'; subst hfk; subst hrd; subst hrp
  rfl

theorem regsHiEq_setReg {v2 v1 : VmState} (hsz : v2.regs.size = v1.regs.size)
    (hhi : ∀ i, 11 ≤ i → i < v1.regs.size → v2.regs[i]! = v1.regs[i]!)
    (dst : Reg) (val2 val1 : UInt64) (hgeVal : 11 ≤ dst.toNat → val2 = val1) :
    ∀ i, 11 ≤ i → i < (v1.setReg dst val1).regs.size →
      (v2.setReg dst val2).regs[i]! = (v1.setReg dst val1).regs[i]! := by
  intro i hi hlt
  unfold VmState.setReg at hlt ⊢
  rw [array_set_bang_size] at hlt
  by_cases heq : dst.toNat = i
  · subst heq
    rw [getElem_bang_set_bang_self _ _ _ (by rw [hsz]; exact hlt),
        getElem_bang_set_bang_self _ _ _ hlt, hgeVal hi]
  · rw [getElem_bang_set_bang_ne _ _ _ _ heq,
        getElem_bang_set_bang_ne _ _ _ _ heq]
    exact hhi i hi hlt

theorem regAgreeOn_setReg_any {m : UInt16} {v2 v1 : VmState} (dst : Reg) (val2 val1 : UInt64)
    (hwf2 : RegsWf v2) (hwf1 : RegsWf v1)
    (hval : dst.toNat < 11 → (m &&& regBit dst) ≠ 0 → val2 = val1)
    (hrest : RegAgreeOn (m &&& ~~~(regBit dst)) v2 v1) :
    RegAgreeOn m (v2.setReg dst val2) (v1.setReg dst val1) := by
  intro r hr hbit
  by_cases heq : r = dst
  · subst heq
    rw [vmState_getReg_setReg_self v2 r val2 (by unfold RegsWf at hwf2; omega),
        vmState_getReg_setReg_self v1 r val1 (by unfold RegsWf at hwf1; omega)]
    exact hval hr hbit
  · rw [vmState_getReg_setReg_ne v2 dst r val2 heq,
        vmState_getReg_setReg_ne v1 dst r val1 heq]
    exact hrest r hr ((regBit_test_and_not_def r dst m hr heq).mpr hbit)

/-! ## 5. Window Fast-Path Equivalence Under `WinFactMatches` + `WinValid` -/

theorem winFact_load_eq_loadWithCfg {vm : VmState} {lw : LiveWindow} {wf : WinFact}
    (hgap : cfg.enableStackFrameGaps = false)
    (hvalid : WinValid vm lw)
    (hmatch : lw.baseReg = wf.baseReg ∧ lw.minOff = wf.minOff.toInt ∧ lw.span = wf.span.toNat)
    (delta : Nat) (origOff : Int)
    (hoff : wf.minOff.toInt + (delta : Int) = origOff)
    (hbound : delta + 8 ≤ lw.span) :
    some (readRegionBytes (getRegion vm.mem lw.region) .b8 (lw.hostOff + delta)) =
      vm.mem.loadWithCfg cfg .b8 (vm.getReg wf.baseReg + sextInt64 origOff) := by
  unfold GuestMem.loadWithCfg
  simp only [hgap, Bool.not_false, ↓reduceIte]
  obtain ⟨hbr, hmin, hsp⟩ := hmatch
  obtain ⟨hbv, hspanLt, hnw, hoffR, _, hdisj⟩ := hvalid
  have hlo : lw.minOff ≤ origOff := by omega
  have hhi : origOff + ((MemWidth.b8).bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int) := by
    have : (MemWidth.b8).bytes.toNat = 8 := rfl; omega
  have hd : (origOff - lw.minOff).toNat = delta := by omega
  have hsub := memRegion_window_subsumes (getRegion vm.mem lw.region) lw.baseVal
    lw.minOff origOff lw.span .b8 lw.hostOff hspanLt hnw hoffR hlo hhi
  rw [hd] at hsub
  rw [← hbr, ← hbv]
  cases hreg : lw.region with
  | stack =>
    rw [hreg] at hsub; simp only [getRegion] at hsub
    unfold GuestMem.load; simp only [hsub, readRegionBytes, getRegion]
  | input =>
    rw [hreg] at hsub hdisj; simp only [getRegion] at hsub
    have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj hlo hhi
    unfold GuestMem.load; simp only [hns, hsub, readRegionBytes, getRegion]
  | heap =>
    rw [hreg] at hsub hdisj; simp only [getRegion] at hsub
    have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj.1 hlo hhi
    have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj.2 hlo hhi
    unfold GuestMem.load; simp only [hns, hni, hsub, readRegionBytes, getRegion]
  | rodata =>
    rw [hreg] at hsub hdisj; simp only [getRegion] at hsub
    have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj.1 hlo hhi
    have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj.2.1 hlo hhi
    have hnh := memRegion_disjoint_offsetOf_none vm.mem.heap lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj.2.2 hlo hhi
    unfold GuestMem.load; simp only [hns, hni, hnh, hsub, readRegionBytes, getRegion]

theorem winFact_store_eq_storeWithCfg {vm : VmState} {lw : LiveWindow} {wf : WinFact}
    (hgap : cfg.enableStackFrameGaps = false)
    (hvalid : WinValid vm lw)
    (hmatch : lw.baseReg = wf.baseReg ∧ lw.minOff = wf.minOff.toInt ∧ lw.span = wf.span.toNat)
    (hwr : lw.writable = true)
    (delta : Nat) (origOff : Int) (val : UInt64)
    (hoff : wf.minOff.toInt + (delta : Int) = origOff)
    (hbound : delta + 8 ≤ lw.span) :
    some (writeRegionBytes vm.mem lw.region (lw.hostOff + delta) .b8 val) =
      vm.mem.storeWithCfg cfg .b8 (vm.getReg wf.baseReg + sextInt64 origOff) val := by
  unfold GuestMem.storeWithCfg
  simp only [hgap, Bool.not_false, ↓reduceIte]
  obtain ⟨hbr, hmin, hsp⟩ := hmatch
  obtain ⟨hbv, hspanLt, hnw, hoffR, hwrV, hdisj⟩ := hvalid
  obtain ⟨hrw, hnero⟩ := hwrV hwr
  have hlo : lw.minOff ≤ origOff := by omega
  have hhi : origOff + ((MemWidth.b8).bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int) := by
    have : (MemWidth.b8).bytes.toNat = 8 := rfl; omega
  have hd : (origOff - lw.minOff).toNat = delta := by omega
  have hsub := memRegion_window_subsumes (getRegion vm.mem lw.region) lw.baseVal
    lw.minOff origOff lw.span .b8 lw.hostOff hspanLt hnw hoffR hlo hhi
  rw [hd] at hsub
  rw [← hbr, ← hbv]
  cases hreg : lw.region with
  | stack =>
    rw [hreg] at hsub hrw; simp only [getRegion] at hsub hrw
    unfold GuestMem.store; simp [hsub, hrw, writeRegionBytes]
  | input =>
    rw [hreg] at hsub hrw hdisj; simp only [getRegion] at hsub hrw
    have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj hlo hhi
    unfold GuestMem.store; simp [hns, hsub, hrw, writeRegionBytes]
  | heap =>
    rw [hreg] at hsub hrw hdisj; simp only [getRegion] at hsub hrw
    have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj.1 hlo hhi
    have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal lw.minOff origOff lw.span .b8 hnw hdisj.2 hlo hhi
    unfold GuestMem.store; simp [hns, hni, hsub, hrw, writeRegionBytes]
  | rodata => exact absurd hreg hnero

/-! ## 6. Generic Multi-Step Pure/Branching Macro Lifter (`sim_stepMacroCond`) -/

private theorem int64_sub_toInt_exact (cu : Int64) (j : Nat) (hj : (j : Int) ≤ cu.toInt) :
    (cu - Int64.ofInt (j : Int)).toInt = cu.toInt - (j : Int) := by
  have hc_lt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  change (cu.toBitVec - BitVec.ofInt 64 (j : Int)).toInt = cu.toInt - (j : Int)
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_toInt (x := cu.toBitVec),
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add, BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 64 : Nat) + 1 : Int) / 2 = 2 ^ 63 := by decide
  have hcv : cu.toBitVec.toInt = cu.toInt := rfl
  rw [hdiv, hcv]
  have hnonneg : 0 ≤ cu.toInt + -(j : Int) := by omega
  have hm : (cu.toInt + -(j : Int)) % (2 ^ 64 : Nat) = cu.toInt + -(j : Int) :=
    Int.emod_eq_of_lt hnonneg (by omega)
  rw [hm]; simp; omega

private theorem int64_eq_of_toBitVec {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with | ofUInt64 x => cases b with | ofUInt64 y => exact congrArg Int64.ofUInt64 (UInt64.eq_of_toBitVec_eq h)

theorem int64_sub_zero_of_eq (cu : Int64) (k : Nat) (heq : cu.toInt = (k : Int)) :
    cu - Int64.ofInt (k : Int) = 0 := by
  apply int64_eq_of_toBitVec
  apply BitVec.eq_of_toInt_eq
  have h := int64_sub_toInt_exact cu k (by omega)
  change (cu - Int64.ofInt (k : Int)).toInt = (0 : Int64).toInt
  have hz : (0 : Int64).toInt = 0 := rfl
  rw [h, heq, hz]; omega

theorem int64_sub_succ (cu : Int64) (j : Nat) :
    cu - Int64.ofInt (j : Int) - 1 = cu - Int64.ofInt ((j + 1 : Nat) : Int) := by
  apply int64_eq_of_toBitVec
  change cu.toBitVec - BitVec.ofInt 64 (j : Int) - 1#64 = cu.toBitVec - BitVec.ofInt 64 ((j + 1 : Nat) : Int)
  have h1 : BitVec.ofInt 64 ((j + 1 : Nat) : Int) = BitVec.ofInt 64 (j : Int) + 1#64 := by
    have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
    rw [this, BitVec.ofInt_add]; rfl
  rw [h1, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem packedRunState_zero (p : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState) :
    packedSemantics.runState p sys 0 s = .halt .outOfCompute s.vm := by
  rw [PackedSemantics.runState]

private theorem packedRunState_succ_cont (p : PackedIrProg) (sys : SyscallHandler) (m : Nat)
    {s s' : PackedIrState} (h : stepPackedIr p sys s = .cont s') :
    packedSemantics.runState p sys (m + 1) s = packedSemantics.runState p sys m s' := by
  rw [PackedSemantics.runState]
  have hst : packedSemantics.step p sys s = .cont s' := h
  rw [hst]

/-- Inductive chain of `k` pure `.cont` steps in `p1` (preserving `frames` and `mem`,
    decrementing `cu` by 1 each step, advancing `pc` according to `oocPc`). -/
inductive StepChain (p1 : PackedIrProg) (sys : SyscallHandler) (oocPc : Nat → Nat) (baseVm : VmState) :
    Nat → Nat → PackedIrState → PackedIrState → Prop where
  | nil (j : Nat) (s : PackedIrState) : StepChain p1 sys oocPc baseVm j 0 s s
  | cons {j rem : Nat} {s s' sFin : PackedIrState} :
      stepPackedIr p1 sys s = .cont s' →
      s'.vm.pc = oocPc (j + 1) →
      s'.vm.cu = baseVm.cu - Int64.ofInt ((j + 1 : Nat) : Int) →
      s'.vm.frames = baseVm.frames →
      s'.vm.mem = baseVm.mem →
      StepChain p1 sys oocPc baseVm (j + 1) rem s' sFin →
      StepChain p1 sys oocPc baseVm j (rem + 1) s sFin

theorem stepChain_runState_ge {p1 : PackedIrProg} {sys : SyscallHandler} {oocPc : Nat → Nat}
    {baseVm : VmState} :
    ∀ {j rem : Nat} {s sFin : PackedIrState},
      StepChain p1 sys oocPc baseVm j rem s sFin →
      ∀ n, rem ≤ n →
        packedSemantics.runState p1 sys n s = packedSemantics.runState p1 sys (n - rem) sFin
  | _, 0, _, _, .nil _ _, n, _ => by simp
  | _, rem + 1, s, sFin, .cons hstep _ _ _ _ hrest, n, hle => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [packedRunState_succ_cont p1 sys m hstep]
    have ih := stepChain_runState_ge hrest m (by omega)
    have hsub : m + 1 - (rem + 1) = m - rem := by omega
    rw [hsub]; exact ih

theorem stepChain_runState_lt {p1 : PackedIrProg} {sys : SyscallHandler} {oocPc : Nat → Nat}
    {baseVm : VmState} :
    ∀ {j rem : Nat} {s sFin : PackedIrState},
      StepChain p1 sys oocPc baseVm j rem s sFin →
      ∀ n, 1 ≤ n → n ≤ rem →
        ∃ sn : PackedIrState, packedSemantics.runState p1 sys n s = .halt .outOfCompute sn.vm ∧
          sn.vm.pc = oocPc (j + n) ∧
          sn.vm.cu = baseVm.cu - Int64.ofInt ((j + n : Nat) : Int) ∧
          sn.vm.frames = baseVm.frames ∧
          sn.vm.mem = baseVm.mem
  | _, 0, _, _, .nil _ _, n, h1, hle => by omega
  | j, rem + 1, s, sFin, .cons hstep hpc hcu hfr hmem hrest, n, h1, hle => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [packedRunState_succ_cont p1 sys m hstep]
    cases m with
    | zero =>
      rw [packedRunState_zero]
      exact ⟨_, rfl, hpc, hcu, hfr, hmem⟩
    | succ m' =>
      obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ := stepChain_runState_lt hrest (m' + 1) (by omega) (by omega)
      refine ⟨sn, hrun, ?_, ?_, hfr', hmem'⟩
      · have : j + 1 + (m' + 1) = j + (m' + 1 + 1) := by omega
        rwa [this] at hpc'
      · have : j + 1 + (m' + 1) = j + (m' + 1 + 1) := by omega
        rwa [this] at hcu'

/-- **Universal `stepMacroCond` → `PackedStepSim` Lifter (`sim_stepMacroCond`):**
    Given a `StepChain` in `p1` of length `min (cu.toNat) (max 1 cost)` matching `oocPc`,
    immediately closes `PackedStepSim` for ALL `fuel : Nat`, BOTH `cu < cost` (`.halt`/`.haltSpan`)
    AND `cu ≥ cost` (`.cont`/`.contSpan`)! -/
theorem sim_stepMacroCond {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 nextSt : PackedIrState} {cost : Nat} {oocPc : Nat → Nat}
    (hcuPos : ¬ s1.vm.cu ≤ 0)
    (hobs : VmObsEq s2.vm s1.vm)
    (hstep2 : stepPackedIr p2 sys s2 = stepMacroCond s2 cost oocPc nextSt)
    (hshort : s1.vm.cu.toInt < (Nat.max 1 cost : Int) →
      ∃ sEnd, StepChain p1 sys oocPc s1.vm 0 s1.vm.cu.toInt.toNat s1 sEnd ∧
              sEnd.vm.pc = oocPc s1.vm.cu.toInt.toNat ∧
              sEnd.vm.cu = 0 ∧
              sEnd.vm.frames = s1.vm.frames ∧
              sEnd.vm.mem = s1.vm.mem)
    (hfull : ¬ s1.vm.cu.toInt < (Nat.max 1 cost : Int) →
      ∃ sFin, StepChain p1 sys oocPc s1.vm 0 (Nat.max 1 cost) s1 sFin ∧ R nextSt sFin) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  obtain ⟨hpcEq, hcuEq, hfrEq, hmemEq⟩ := hobs
  have hcuGt : 0 < s1.vm.cu.toInt := by
    have : ¬ s1.vm.cu.toInt ≤ 0 := fun h => hcuPos (Int64.le_iff_toInt_le.mpr h)
    omega
  unfold PackedStepSim
  rw [hstep2]
  dsimp only [stepMacroCond]
  rw [hcuEq]
  by_cases hlt : s1.vm.cu.toInt < (Nat.max 1 cost : Int)
  · simp only [hlt, ↓reduceIte]
    obtain ⟨sEnd, hchain, hpcE, hcuE, hfrE, hmemE⟩ := hshort hlt
    have hkPos : 1 ≤ s1.vm.cu.toInt.toNat := by omega
    by_cases hk1 : s1.vm.cu.toInt.toNat ≤ 1
    · simp only [hk1, ↓reduceIte]
      have hkEq : s1.vm.cu.toInt.toNat = 1 := by omega
      intro n
      have hge := stepChain_runState_ge hchain (n + 1) (by omega)
      rw [hge]
      cases n with
      | zero =>
        simp only [hkEq, Nat.sub_self]
        rw [packedRunState_zero]
        exact ⟨rfl, by rw [← hkEq]; exact hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemEq.trans hmemE.symm, fun h => by cases h⟩
      | succ m =>
        have hrem : m + 1 + 1 - s1.vm.cu.toInt.toNat = (m + 1 - 1) + 1 := by omega
        rw [hrem, runState_cu_le_zero p1 sys sEnd (by rw [hcuE]; decide)]
        exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemEq.trans hmemE.symm, fun h => by cases h⟩
    · simp only [hk1, ↓reduceIte]
      intro n
      by_cases hle : s1.vm.cu.toInt.toNat - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        have hge := stepChain_runState_ge hchain (n + 1) (by omega)
        rw [hge]
        by_cases heq : n + 1 = s1.vm.cu.toInt.toNat
        · rw [heq, Nat.sub_self, packedRunState_zero]
          exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemEq.trans hmemE.symm, fun h => by cases h⟩
        · have hpos : n + 1 - s1.vm.cu.toInt.toNat = (n - s1.vm.cu.toInt.toNat) + 1 := by omega
          rw [hpos, runState_cu_le_zero p1 sys sEnd (by rw [hcuE]; decide)]
          exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemEq.trans hmemE.symm, fun h => by cases h⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ := stepChain_runState_lt hchain (n + 1) (by omega) (by omega)
        rw [hrun]
        exact ⟨rfl, by simpa using hpc'.symm, by simpa using hcu'.symm,
               hfrEq.trans hfr'.symm, hmemEq.trans hmem'.symm, fun h => by cases h⟩
  · simp only [hlt, ↓reduceIte]
    obtain ⟨sFin, hchain, hR⟩ := hfull hlt
    by_cases hc1 : Nat.max 1 cost ≤ 1
    · simp only [hc1, ↓reduceIte]
      have hcEq : Nat.max 1 cost = 1 := by
        have : 1 ≤ Nat.max 1 cost := Nat.le_max_left 1 cost
        omega
      rw [hcEq] at hchain
      cases hchain with
      | cons hst1 _ _ _ _ hnil =>
        cases hnil
        exact ⟨sFin, hst1, hR⟩
    · simp only [hc1, ↓reduceIte]
      intro n
      by_cases hle : Nat.max 1 cost - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        have hge := stepChain_runState_ge hchain (n + 1) (by omega)
        refine ⟨sFin, hR, ?_⟩
        rw [hge]; congr 1; omega
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ := stepChain_runState_lt hchain (n + 1) (by omega) (by omega)
        rw [hrun]
        exact ⟨rfl, by simpa using hpc'.symm, by simpa using hcu'.symm,
               hfrEq.trans hfr'.symm, hmemEq.trans hmem'.symm, fun h => by cases h⟩

/-! ## 7. Pure-Kernel `BitVec` Helpers for Macro Idioms -/

theorem u128Add_carry_iff (a b : UInt64) :
    decide (a + b ≥ b) = decide (a.toNat + b.toNat < 2 ^ 64) := by
  simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; simp [h]
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      have hge : 2 ^ 64 ≤ a.toNat + b.toNat := by omega
      have hsub : a.toNat + b.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    rw [hmod]; simp [h, show ¬ (b.toNat ≤ a.toNat + b.toNat - 2 ^ 64) by omega]

theorem zextShift64_32 (x : UInt64) :
    (x <<< (sext32To64 32 &&& 63)) >>> (sext32To64 32 &&& 63) = zext32 x := by
  rw [sbpf_zext32_eq_shl32_shr32]
  unfold zext32
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, UInt64.toBitVec_and,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have hm : (4294967295#64 : BitVec 64).getLsbD i = true := by
      have : ∀ k : Fin 32, (4294967295#64 : BitVec 64).getLsbD k.val = true := by decide
      exact this ⟨i, h32⟩
    simp [h32, hm]
  · have hm : (4294967295#64 : BitVec 64).getLsbD i = false := by
      have : ∀ k : Fin 64, ¬ k.val < 32 → (4294967295#64 : BitVec 64).getLsbD k.val = false := by decide
      exact this ⟨i, hi⟩ h32
    simp [h32, hm]

theorem zextShift64_16 (x : UInt64) :
    (x <<< (sext32To64 48 &&& 63)) >>> (sext32To64 48 &&& 63) = x &&& 0xFFFF := by
  have hm : sext32To64 0xFFFF = (0xFFFF : UInt64) := by decide
  rw [← hm]; exact sbpf_zext16_eq_shl48_shr48 x

theorem zextShift64_8 (x : UInt64) :
    (x <<< (sext32To64 56 &&& 63)) >>> (sext32To64 56 &&& 63) = x &&& 0xFF := by
  have hm : sext32To64 0xFF = (0xFF : UInt64) := by decide
  rw [← hm]; exact sbpf_zext8_eq_shl56_shr56 x

theorem sextShift64_eq (x : UInt64) (k : Nat) (hk : k = 32 ∨ k = 48 ∨ k = 56) :
    arsh64 (x <<< (sext32To64 (Int32.ofNat k) &&& 63)) (sext32To64 (Int32.ofNat k)) =
      arsh64 (x <<< UInt64.ofNat k) (UInt64.ofNat k) := by
  rcases hk with rfl | rfl | rfl
  · have h1 : (sext32To64 (Int32.ofNat 32) &&& 63) = UInt64.ofNat 32 := by decide
    have h2 : sext32To64 (Int32.ofNat 32) = UInt64.ofNat 32 := by decide
    rw [h1, h2]
  · have h1 : (sext32To64 (Int32.ofNat 48) &&& 63) = UInt64.ofNat 48 := by decide
    have h2 : sext32To64 (Int32.ofNat 48) = UInt64.ofNat 48 := by decide
    rw [h1, h2]
  · have h1 : (sext32To64 (Int32.ofNat 56) &&& 63) = UInt64.ofNat 56 := by decide
    have h2 : sext32To64 (Int32.ofNat 56) = UInt64.ofNat 56 := by decide
    rw [h1, h2]

theorem udiv64_pos_imm_sext (imm : Int32) (hpos : 0 < imm.toInt) :
    sext32To64 imm = imm.toUInt32.toUInt64 ∧ imm.toUInt32.toUInt64 ≠ 0 := by
  have hlt : imm.toInt < 2 ^ 31 := imm.toBitVec.toInt_lt
  have hbv : imm.toUInt32.toNat = imm.toInt.toNat := by
    change imm.toBitVec.toNat = imm.toBitVec.toInt.toNat
    have hlt32 : 2 * imm.toBitVec.toNat < 2 ^ 32 := by
      apply Classical.byContradiction
      intro hge
      have hneg : imm.toBitVec.toInt < 0 := by
        unfold BitVec.toInt; simp [hge]; have hltBV : imm.toBitVec.toNat < 2 ^ 32 := imm.toBitVec.isLt; omega
      have heqInt : imm.toBitVec.toInt = imm.toInt := rfl
      omega
    have hti : imm.toBitVec.toInt = (imm.toBitVec.toNat : Int) := by
      unfold BitVec.toInt; simp [hlt32]
    rw [hti]; simp
  constructor
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 imm.toInt).toNat = imm.toUInt32.toUInt64.toNat
    rw [BitVec.toNat_ofInt, UInt32.toNat_toUInt64, hbv]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  · intro h0
    have := congrArg UInt64.toNat h0
    rw [UInt32.toNat_toUInt64, hbv] at this
    change imm.toInt.toNat = 0 at this
    omega

theorem jmpCond_invert_evalJcc64 (c : JmpCond) (a b : UInt64) :
    match c with
    | .eq  => evalJcc64 .ne  a b = !evalJcc64 .eq  a b
    | .ne  => evalJcc64 .eq  a b = !evalJcc64 .ne  a b
    | .lt  => evalJcc64 .ge  a b = !evalJcc64 .lt  a b
    | .ge  => evalJcc64 .lt  a b = !evalJcc64 .ge  a b
    | .le  => evalJcc64 .gt  a b = !evalJcc64 .le  a b
    | .gt  => evalJcc64 .le  a b = !evalJcc64 .gt  a b
    | .slt => evalJcc64 .sge a b = !evalJcc64 .slt a b
    | .sge => evalJcc64 .slt a b = !evalJcc64 .sge a b
    | .sle => evalJcc64 .sgt a b = !evalJcc64 .sle a b
    | .sgt => evalJcc64 .sle a b = !evalJcc64 .sgt a b
    | .set => True := by
  cases c with
  | eq => simp [evalJcc64, bne]
  | ne => simp [evalJcc64, bne]
  | lt =>
    simp only [evalJcc64, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    by_cases h : a.toNat < b.toNat <;> simp [h, show (b.toNat ≤ a.toNat) ↔ ¬ (a.toNat < b.toNat) by omega]
  | ge =>
    simp only [evalJcc64, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    by_cases h : b.toNat ≤ a.toNat <;> simp [h, show (a.toNat < b.toNat) ↔ ¬ (b.toNat ≤ a.toNat) by omega]
  | le =>
    simp only [evalJcc64, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    by_cases h : a.toNat ≤ b.toNat <;> simp [h, show (b.toNat < a.toNat) ↔ ¬ (a.toNat ≤ b.toNat) by omega]
  | gt =>
    simp only [evalJcc64, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    by_cases h : b.toNat < a.toNat <;> simp [h, show (a.toNat ≤ b.toNat) ↔ ¬ (b.toNat < a.toNat) by omega]
  | slt =>
    simp only [evalJcc64, ge_iff_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
    by_cases h : (Int64.ofUInt64 a).toInt < (Int64.ofUInt64 b).toInt <;>
      simp [h, show ((Int64.ofUInt64 b).toInt ≤ (Int64.ofUInt64 a).toInt) ↔ ¬ ((Int64.ofUInt64 a).toInt < (Int64.ofUInt64 b).toInt) by omega]
  | sge =>
    simp only [evalJcc64, ge_iff_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
    by_cases h : (Int64.ofUInt64 b).toInt ≤ (Int64.ofUInt64 a).toInt <;>
      simp [h, show ((Int64.ofUInt64 a).toInt < (Int64.ofUInt64 b).toInt) ↔ ¬ ((Int64.ofUInt64 b).toInt ≤ (Int64.ofUInt64 a).toInt) by omega]
  | sle =>
    simp only [evalJcc64, gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
    by_cases h : (Int64.ofUInt64 a).toInt ≤ (Int64.ofUInt64 b).toInt <;>
      simp [h, show ((Int64.ofUInt64 b).toInt < (Int64.ofUInt64 a).toInt) ↔ ¬ ((Int64.ofUInt64 a).toInt ≤ (Int64.ofUInt64 b).toInt) by omega]
  | sgt =>
    simp only [evalJcc64, gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
    by_cases h : (Int64.ofUInt64 b).toInt < (Int64.ofUInt64 a).toInt <;>
      simp [h, show ((Int64.ofUInt64 a).toInt ≤ (Int64.ofUInt64 b).toInt) ↔ ¬ ((Int64.ofUInt64 b).toInt < (Int64.ofUInt64 a).toInt) by omega]
  | set => trivial

/-! ## 8. Universal Untouched-Op Congruence Under `LiveRel` (`liveStep_congr`) -/

private theorem maskSub_slotReq_use {u d outM cur : UInt16}
    (h : maskSub ((u ||| (outM &&& ~~~d)) &&& allRegsMask) cur)
    (hu : (u &&& allRegsMask) = u) :
    maskSub u cur := by
  have h1 : maskSub u ((u ||| (outM &&& ~~~d)) &&& allRegsMask) := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hui := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hu
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hui ⊢
    cases hu' : u.toBitVec.getLsbD i <;> cases hm' : allRegsMask.toBitVec.getLsbD i
    · rfl
    · rfl
    · rw [hu', hm'] at hui; cases hui
    · rfl
  exact maskSub_trans h1 h

private theorem maskSub_slotReq_out {u d outM cur : UInt16}
    (h : maskSub ((u ||| (outM &&& ~~~d)) &&& allRegsMask) cur)
    (hout : (outM &&& allRegsMask) = outM) :
    maskSub (outM &&& ~~~d) cur := by
  have h1 : maskSub (outM &&& ~~~d) ((u ||| (outM &&& ~~~d)) &&& allRegsMask) := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hoi := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hout
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, UInt16.toBitVec_not,
               BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hoi ⊢
    cases ho' : outM.toBitVec.getLsbD i <;> cases hm' : allRegsMask.toBitVec.getLsbD i <;>
      cases hd' : d.toBitVec.getLsbD i
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [ho', hm'] at hoi; cases hoi
    · rw [ho', hm'] at hoi; cases hoi
    · simp
    · simp
  exact maskSub_trans h1 h

private theorem getSlotLive_and_allRegs (live : ByteArray) (n pc : Nat) :
    (getSlotLive live n pc &&& allRegsMask) = getSlotLive live n pc := by
  unfold getSlotLive
  split
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
    cases allRegsMask.toBitVec.getLsbD i <;> simp
  · decide

private theorem maskSub_and_not_zero (a : UInt16) : (a &&& ~~~(0 : UInt16)) = a := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem liveRel_setReg_cont {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} {s2 s1 : PackedIrState}
    (hR : LiveRel p fl live wsSpec s2 s1) (hcold : s1.coldMidBlock = false)
    (dst : Reg) (val : UInt64) (span : Nat)
    (hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + span) &&& ~~~(regBit dst))
      (getSlotLive live p.numSlots s1.vm.pc))
    (hwin : ((wsSpec s1.vm.pc).1.afterWrite dst).le (wsSpec (s1.vm.pc + span)).1 ∧
            ((wsSpec s1.vm.pc).2.afterWrite dst).le (wsSpec (s1.vm.pc + span)).2) :
    let vm2' := { s2.vm with cu := s2.vm.cu - 1 }
    let vm1' := { s1.vm with cu := s1.vm.cu - 1 }
    LiveRel p fl live wsSpec
      ({ s2 with vm := vm2', coldMidBlock := false }.setReg dst val (s2.vm.pc + span))
      ({ s1 with vm := vm1', coldMidBlock := false }.setReg dst val (s1.vm.pc + span)) := by
  have hcold2 : s2.coldMidBlock = false := hR.coldEq.trans hcold
  have hw2 := hR.winSpec2 hcold2
  have hrl : RegAgreeOn (getSlotLive live p.numSlots s1.vm.pc) s2.vm s1.vm := by
    simpa [hcold] using hR.regsLive
  have hvf2 : PackedIrStateValid { s2 with vm := { s2.vm with cu := s2.vm.cu - 1 }, coldMidBlock := false } :=
    PackedIrState.valid_of_vm_update hR.valid2 rfl (memLayoutEq_refl _)
  have hvf1 : PackedIrStateValid { s1 with vm := { s1.vm with cu := s1.vm.cu - 1 }, coldMidBlock := false } :=
    PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_refl _)
  refine
    { pcEq := by simp [PackedIrState.setReg, hR.pcEq]
      cuEq := by simp [PackedIrState.setReg, VmState.setReg, hR.cuEq]
      framesEq := by simp [PackedIrState.setReg, VmState.setReg, hR.framesEq]
      memEq := by simp [PackedIrState.setReg, VmState.setReg, hR.memEq]
      faultVaddrEq := by simp [PackedIrState.setReg, VmState.setReg, hR.faultVaddrEq]
      faultLenEq := by simp [PackedIrState.setReg, VmState.setReg, hR.faultLenEq]
      faultKindEq := by simp [PackedIrState.setReg, VmState.setReg, hR.faultKindEq]
      returnDataEq := by simp [PackedIrState.setReg, VmState.setReg, hR.returnDataEq]
      returnProgramIdEq := by simp [PackedIrState.setReg, VmState.setReg, hR.returnProgramIdEq]
      regsSizeEq := by simp [PackedIrState.setReg, VmState.setReg, hR.regsSizeEq]
      regsHiEq := regsHiEq_setReg hR.regsSizeEq hR.regsHiEq dst val val (fun _ => rfl)
      coldEq := rfl
      coldWinsNone := fun h => by cases h
      wf2 := by unfold RegsWf PackedIrState.setReg VmState.setReg; rw [array_set_bang_size]; exact hR.wf2
      wf1 := by unfold RegsWf PackedIrState.setReg VmState.setReg; rw [array_set_bang_size]; exact hR.wf1
      valid2 := PackedIrState.valid_setReg hvf2 dst val (s2.vm.pc + span)
      valid1 := PackedIrState.valid_setReg hvf1 dst val (s1.vm.pc + span)
      noFrames := fun hf => by simpa [PackedIrState.setReg, VmState.setReg] using hR.noFrames hf
      noCold := fun _ => rfl
      regsLive := by
        simp only [PackedIrState.setReg, Bool.false_eq_true, ↓reduceIte]
        have hreg : RegAgreeOn (getSlotLive live p.numSlots (s1.vm.pc + span))
            ({ s2.vm with cu := s2.vm.cu - 1 }.setReg dst val)
            ({ s1.vm with cu := s1.vm.cu - 1 }.setReg dst val) :=
          regAgreeOn_setReg_any dst val val hR.wf2 hR.wf1 (fun _ _ => rfl) (regAgreeOn_mono hsub hrl)
        exact fun r hr hb => hreg r hr hb
      winSpec2 := fun _ => by
        have hpc2 := hR.pcEq
        have h0 : WinExpectHolds ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 }, coldMidBlock := false }) 0 (wsSpec s1.vm.pc).1 := by
          rw [← hpc2]; exact hw2.1
        have h1 : WinExpectHolds ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 }, coldMidBlock := false }) 1 (wsSpec s1.vm.pc).2 := by
          rw [← hpc2]; exact hw2.2
        have hnp : s2.vm.pc + span = s1.vm.pc + span := by rw [hpc2]
        simp only [PackedIrState.setReg, hnp]
        exact ⟨winExpectHolds_mono hwin.1 (winExpectHolds_setReg dst val (s1.vm.pc + span) h0),
               winExpectHolds_mono hwin.2 (winExpectHolds_setReg dst val (s1.vm.pc + span) h1)⟩ }

private theorem liveRel_store_cont {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} {s2 s1 : PackedIrState}
    (hR : LiveRel p fl live wsSpec s2 s1) (hcold : s1.coldMidBlock = false)
    (w : MemWidth) (addr val : UInt64) (mem' : GuestMem) (span : Nat)
    (hstore : s1.vm.mem.storeWithCfg p.cfg w addr val = some mem')
    (hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + span)) (getSlotLive live p.numSlots s1.vm.pc))
    (hwin : (wsSpec s1.vm.pc).1.le (wsSpec (s1.vm.pc + span)).1 ∧
            (wsSpec s1.vm.pc).2.le (wsSpec (s1.vm.pc + span)).2) :
    LiveRel p fl live wsSpec
      { s2 with vm := { s2.vm with cu := s2.vm.cu - 1, mem := mem', pc := s2.vm.pc + span }, coldMidBlock := false }
      { s1 with vm := { s1.vm with cu := s1.vm.cu - 1, mem := mem', pc := s1.vm.pc + span }, coldMidBlock := false } := by
  have hcold2 : s2.coldMidBlock = false := hR.coldEq.trans hcold
  have hw2 := hR.winSpec2 hcold2
  have hrl : RegAgreeOn (getSlotLive live p.numSlots s1.vm.pc) s2.vm s1.vm := by
    simpa [hcold] using hR.regsLive
  have hml1 : MemLayoutEq s1.vm.mem mem' := memLayoutEq_guestMem_storeWithCfg hstore
  have hml2 : MemLayoutEq s2.vm.mem mem' := by rw [hR.memEq]; exact hml1
  refine
    { pcEq := by simp [hR.pcEq]
      cuEq := by simp [hR.cuEq]
      framesEq := hR.framesEq
      memEq := rfl
      faultVaddrEq := hR.faultVaddrEq
      faultLenEq := hR.faultLenEq
      faultKindEq := hR.faultKindEq
      returnDataEq := hR.returnDataEq
      returnProgramIdEq := hR.returnProgramIdEq
      regsSizeEq := hR.regsSizeEq
      regsHiEq := hR.regsHiEq
      coldEq := rfl
      coldWinsNone := fun h => by cases h
      wf2 := hR.wf2
      wf1 := hR.wf1
      valid2 := PackedIrState.valid_of_vm_update hR.valid2 rfl hml2
      valid1 := PackedIrState.valid_of_vm_update hR.valid1 rfl hml1
      noFrames := hR.noFrames
      noCold := fun _ => rfl
      regsLive := fun r hr hb => regAgreeOn_mono hsub hrl r hr hb
      winSpec2 := fun _ => by
        have hpc2 := hR.pcEq
        have hnp : s2.vm.pc + span = s1.vm.pc + span := by rw [hpc2]
        simp only [hnp]
        exact ⟨winExpectHolds_mono hwin.1 (by rw [← hpc2]; exact hw2.1),
               winExpectHolds_mono hwin.2 (by rw [← hpc2]; exact hw2.2)⟩ }

private theorem liveRel_branch_cont {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} {s2 s1 : PackedIrState}
    (hR : LiveRel p fl live wsSpec s2 s1) (hcold : s1.coldMidBlock = false) (tgt : Nat)
    (hsub : maskSub (getSlotLive live p.numSlots tgt) (getSlotLive live p.numSlots s1.vm.pc)) :
    LiveRel p fl live wsSpec
      (PackedIrState.clearWins { s2.vm with cu := s2.vm.cu - 1, pc := tgt } false)
      (PackedIrState.clearWins { s1.vm with cu := s1.vm.cu - 1, pc := tgt } false) := by
  have hrl : RegAgreeOn (getSlotLive live p.numSlots s1.vm.pc) s2.vm s1.vm := by
    simpa [hcold] using hR.regsLive
  refine
    { pcEq := rfl
      cuEq := by simp [PackedIrState.clearWins, hR.cuEq]
      framesEq := hR.framesEq
      memEq := hR.memEq
      faultVaddrEq := hR.faultVaddrEq
      faultLenEq := hR.faultLenEq
      faultKindEq := hR.faultKindEq
      returnDataEq := hR.returnDataEq
      returnProgramIdEq := hR.returnProgramIdEq
      regsSizeEq := hR.regsSizeEq
      regsHiEq := hR.regsHiEq
      coldEq := rfl
      coldWinsNone := fun h => by cases h
      wf2 := hR.wf2
      wf1 := hR.wf1
      valid2 := PackedIrState.valid_clearWins _ _
      valid1 := PackedIrState.valid_clearWins _ _
      noFrames := hR.noFrames
      noCold := fun _ => rfl
      regsLive := fun r hr hb => regAgreeOn_mono hsub hrl r hr hb
      winSpec2 := winSpecHolds_clearWins wsSpec _ _ }

private theorem liveRel_of_vm_eq_cold {p1 : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} {st2' st1' : PackedIrState}
    (hnoColdFalse : fl.hasCallReg = true)
    (hnoIntTrue : fl.hasIntCalls = true)
    (hv : st2'.vm = st1'.vm) (hce : st2'.coldMidBlock = st1'.coldMidBlock)
    (hw0 : st2'.win0 = none) (hw1 : st2'.win1 = none)
    (hwf1 : RegsWf st1'.vm) (hval1 : PackedIrStateValid st1') :
    LiveRel p1 fl live wsSpec st2' st1' where
  pcEq              := by rw [hv]
  cuEq              := by rw [hv]
  framesEq          := by rw [hv]
  memEq             := by rw [hv]
  faultVaddrEq      := by rw [hv]
  faultLenEq        := by rw [hv]
  faultKindEq       := by rw [hv]
  returnDataEq      := by rw [hv]
  returnProgramIdEq := by rw [hv]
  regsSizeEq        := by rw [hv]
  regsHiEq          := fun _ _ _ => by rw [hv]
  coldEq            := hce
  coldWinsNone      := fun _ => ⟨hw0, hw1⟩
  wf2               := by rw [hv]; exact hwf1
  wf1               := hwf1
  valid2            := And.intro (fun _ h => by rw [hw0] at h; cases h) (fun _ h => by rw [hw1] at h; cases h)
  valid1            := hval1
  noFrames          := fun hf => by rw [hnoIntTrue] at hf; cases hf
  noCold            := fun hf => by rw [hnoColdFalse] at hf; cases hf
  regsLive          := fun _ _ _ => by rw [hv]
  winSpec2          := winSpecHolds_of_wins_none hw0 hw1

private theorem hwf_setReg_aux (vm : VmState) (r : Reg) (v : UInt64) (hwf : RegsWf vm) :
    RegsWf (vm.setReg r v) := by
  unfold RegsWf VmState.setReg; rw [array_set_bang_size]; exact hwf

private theorem aluOp_beq_false_of_ne {a b : AluOp} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

private theorem stepOpView_ofInsn_cold_sim {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {live : ByteArray} {wsSpec : WinSpecFn}
    {s2 s1 : PackedIrState} (insn : Insn)
    (hhdr : MacroHeaderEq p2 p1 fl.hasCallReg)
    (hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty))
    (hsys : SyscallPcWf sys)
    (hR : LiveRel p1 fl live wsSpec s2 s1)
    (hcold : s1.coldMidBlock = true) :
    match stepOpView p2 sys (IrOpView.ofInsn insn) s2 true,
          stepOpView p1 sys (IrOpView.ofInsn insn) s1 true with
    | .halt c2 vm2, .halt c1 vm1 => OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1)
    | .haltSpan e2 c2 vm2 sv2, .haltSpan e1 c1 vm1 sv1 =>
      e2 = e1 ∧ OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1) ∧
      ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
    | .cont s2', .cont s1' => LiveRel p1 fl live wsSpec s2' s1'
    | .contSpan e2 s2' sv2, .contSpan e1 s1' sv1 =>
      e2 = e1 ∧ LiveRel p1 fl live wsSpec s2' s1' ∧
      ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
    | _, _ => False := by
  have hvmEq : s2.vm = s1.vm :=
    liveRel_vm_eq_of_allRegs hR (by simpa [hcold] using hR.regsLive)
  have hcold2 : s2.coldMidBlock = true := hR.coldEq.trans hcold
  have hwn2 := hR.coldWinsNone hcold2
  have hnoColdFalse : fl.hasCallReg = true := by
    cases hcr : fl.hasCallReg
    · have := hR.noCold hcr; rw [hcold] at this; cases this
    · rfl
  have hnoIntTrue : fl.hasIntCalls = true := by unfold ProgFlags.hasIntCalls; simp [hnoColdFalse]
  have hL : ∀ pc, p2.isLeader pc = p1.isLeader pc := hhdr.isLeader_eq hnoColdFalse
  have hval1_cu : PackedIrStateValid { s1 with vm := { s1.vm with cu := s1.vm.cu - 1 }, coldMidBlock := true } :=
    PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_refl _)
  have hsrWin0 : ∀ (vm : VmState) (r : Reg) (v : UInt64) (npc : Nat) (cb : Bool),
      ({ vm := vm, win0 := s2.win0, win1 := s2.win1, coldMidBlock := cb : PackedIrState }.setReg r v npc).win0 = none := by
    intro vm r v npc cb; simp [PackedIrState.setReg, PackedIrState.invalidateWin, hwn2.1]
  have hsrWin1 : ∀ (vm : VmState) (r : Reg) (v : UInt64) (npc : Nat) (cb : Bool),
      ({ vm := vm, win0 := s2.win0, win1 := s2.win1, coldMidBlock := cb : PackedIrState }.setReg r v npc).win1 = none := by
    intro vm r v npc cb; simp [PackedIrState.setReg, PackedIrState.invalidateWin, hwn2.2]
  cases insn with
  | alu64Imm aop dst imm =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.versionEq, hL]
    cases evalAlu64 p1.version aop true (({ s1.vm with cu := s1.vm.cu - 1 }).getReg dst) (sext32To64 imm) with
    | none => exact OutcomeObsEq.refl _
    | some v =>
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl (hsrWin0 _ _ _ _ _) (hsrWin1 _ _ _ _ _)
        (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_setReg hval1_cu _ _ _)
  | alu64Reg aop dst src =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.versionEq, hL]
    cases evalAlu64 p1.version aop false (({ s1.vm with cu := s1.vm.cu - 1 }).getReg dst)
        (({ s1.vm with cu := s1.vm.cu - 1 }).getReg src) with
    | none => exact OutcomeObsEq.refl _
    | some v =>
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl (hsrWin0 _ _ _ _ _) (hsrWin1 _ _ _ _ _)
        (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_setReg hval1_cu _ _ _)
  | alu32Imm aop dst imm =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.versionEq, hL]
    cases evalAlu32 p1.version aop true (({ s1.vm with cu := s1.vm.cu - 1 }).getReg dst) (sext32To64 imm) with
    | none => exact OutcomeObsEq.refl _
    | some v =>
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl (hsrWin0 _ _ _ _ _) (hsrWin1 _ _ _ _ _)
        (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_setReg hval1_cu _ _ _)
  | alu32Reg aop dst src =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.versionEq, hL]
    cases evalAlu32 p1.version aop false (({ s1.vm with cu := s1.vm.cu - 1 }).getReg dst)
        (({ s1.vm with cu := s1.vm.cu - 1 }).getReg src) with
    | none => exact OutcomeObsEq.refl _
    | some v =>
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl (hsrWin0 _ _ _ _ _) (hsrWin1 _ _ _ _ _)
        (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_setReg hval1_cu _ _ _)
  | endian k dst =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl (hsrWin0 _ _ _ _ _) (hsrWin1 _ _ _ _ _)
      (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_setReg hval1_cu _ _ _)
  | lddw dst imm64 =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl (hsrWin0 _ _ _ _ _) (hsrWin1 _ _ _ _ _)
      (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_setReg hval1_cu _ _ _)
  | ldx w dst src off =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.cfgEq, hL]
    cases ({ s1.vm with cu := s1.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
        (({ s1.vm with cu := s1.vm.cu - 1 }).getReg src + sextInt64 off.toInt) with
    | none => exact OutcomeObsEq.refl _
    | some v =>
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl (hsrWin0 _ _ _ _ _) (hsrWin1 _ _ _ _ _)
        (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_setReg hval1_cu _ _ _)
  | stx w dst src off =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.cfgEq, hL]
    cases hs : ({ s1.vm with cu := s1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ s1.vm with cu := s1.vm.cu - 1 }).getReg dst + sextInt64 off.toInt)
        (({ s1.vm with cu := s1.vm.cu - 1 }).getReg src) with
    | none => exact OutcomeObsEq.refl _
    | some mem' =>
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl hwn2.1 hwn2.2 hR.wf1
        (PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_guestMem_storeWithCfg hs))
  | stImm w dst off imm =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.cfgEq, hL]
    cases hs : ({ s1.vm with cu := s1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ s1.vm with cu := s1.vm.cu - 1 }).getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact OutcomeObsEq.refl _
    | some mem' =>
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl hwn2.1 hwn2.2 hR.wf1
        (PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_guestMem_storeWithCfg hs))
  | ja off =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl hR.wf1 (PackedIrState.valid_clearWins _ _)
  | jcc64Imm c d o i =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl hR.wf1 (PackedIrState.valid_clearWins _ _)
  | jcc64Reg c d s o =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl hR.wf1 (PackedIrState.valid_clearWins _ _)
  | jcc32Imm c d o i =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl hR.wf1 (PackedIrState.valid_clearWins _ _)
  | jcc32Reg c d s o =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl hR.wf1 (PackedIrState.valid_clearWins _ _)
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.numSlotsEq, hhdr.cfgEq, hhdr.versionEq,
               hL, hemp]
    by_cases h1 : (tgt.toUInt32.toNat ≥ p1.numSlots || p1.getSlot tgt.toUInt32.toNat == .empty) = true
    · simp only [h1, ↓reduceIte]; exact OutcomeObsEq.refl _
    · simp only [h1]
      by_cases h2 : s1.vm.frames.size + 1 ≥ p1.cfg.maxCallDepth
      · simp only [h2, ↓reduceIte]; exact OutcomeObsEq.refl _
      · simp only [h2, ↓reduceIte]
        exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl
          (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_clearWins _ _)
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan, hvmEq, hL]
    cases hs : sys hash { s1.vm with cu := s1.vm.cu - 1, pc := s1.vm.pc + 1 } with
    | halt c vm' => exact OutcomeObsEq.refl _
    | cont vm' =>
      have hwf' := (hsys hash { s1.vm with cu := s1.vm.cu - 1, pc := s1.vm.pc + 1 } vm' hR.wf1 hs).1
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl hwf' (PackedIrState.valid_clearWins _ _)
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hhdr.numSlotsEq, hhdr.cfgEq, hhdr.versionEq,
               hL]
    by_cases h1 : s1.vm.frames.size + 1 ≥ p1.cfg.maxCallDepth
    · simp only [h1, ↓reduceIte]; exact OutcomeObsEq.refl _
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ({ s1.vm with cu := s1.vm.cu - 1 }).getReg r < p1.cfg.textVaddr
      · simp only [h2, ↓reduceIte]; exact OutcomeObsEq.refl _
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (({ s1.vm with cu := s1.vm.cu - 1 }).getReg r - p1.cfg.textVaddr).toNat / 8 ≥ p1.numSlots
        · simp only [h3, ↓reduceIte]; exact OutcomeObsEq.refl _
        · simp only [h3, ↓reduceIte]
          exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl
            (hwf_setReg_aux _ _ _ hR.wf1) (PackedIrState.valid_clearWins _ _)
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView, hvmEq, hL]
    by_cases h1 : s1.vm.frames.size > 0
    · simp only [h1, ↓reduceIte]
      exact liveRel_of_vm_eq_cold hnoColdFalse hnoIntTrue rfl rfl rfl rfl
        (hwf_setReg_aux _ _ _ (hwf_setReg_aux _ _ _ (hwf_setReg_aux _ _ _ (hwf_setReg_aux _ _ _ (hwf_setReg_aux _ _ _ hR.wf1)))))
        (PackedIrState.valid_clearWins _ _)
    · simp only [h1, ↓reduceIte]; exact OutcomeObsEq.refl _

theorem liveRel_clearCold {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} {s2 s1 : PackedIrState}
    (hR : LiveRel p fl live wsSpec s2 s1) :
    LiveRel p fl live wsSpec { s2 with coldMidBlock := false } { s1 with coldMidBlock := false } where
  pcEq              := hR.pcEq
  cuEq              := hR.cuEq
  framesEq          := hR.framesEq
  memEq             := hR.memEq
  faultVaddrEq      := hR.faultVaddrEq
  faultLenEq        := hR.faultLenEq
  faultKindEq       := hR.faultKindEq
  returnDataEq      := hR.returnDataEq
  returnProgramIdEq := hR.returnProgramIdEq
  regsSizeEq        := hR.regsSizeEq
  regsHiEq          := hR.regsHiEq
  coldEq            := rfl
  coldWinsNone      := fun h => by cases h
  wf2               := hR.wf2
  wf1               := hR.wf1
  valid2            := hR.valid2
  valid1            := hR.valid1
  noFrames          := hR.noFrames
  noCold            := fun _ => rfl
  regsLive          := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc : s1.coldMidBlock with
    | false => simpa [hc] using hR.regsLive
    | true =>
      have hall : RegAgreeOn allRegsMask s2.vm s1.vm := by simpa [hc] using hR.regsLive
      exact regAgreeOn_mono (getSlotLive_and_allRegs live p.numSlots s1.vm.pc) hall
  winSpec2          := by
    cases hc : s1.coldMidBlock with
    | false =>
      have hc2 : s2.coldMidBlock = false := hR.coldEq.trans hc
      exact fun _ => hR.winSpec2 hc2
    | true =>
      have hc2 : s2.coldMidBlock = true := hR.coldEq.trans hc
      have hwn := hR.coldWinsNone hc2
      exact winSpecHolds_of_wins_none hwn.1 hwn.2

private theorem stepPackedIr_normal (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < prog.numSlots)
    (hcold : ¬ (st.coldMidBlock && !prog.isLeader st.vm.pc) = true) :
    stepPackedIr prog sys st =
      stepOpView prog sys (prog.getSlot st.vm.pc) { st with coldMidBlock := false } false := by
  unfold stepPackedIr
  have hcf : (st.coldMidBlock && !prog.isLeader st.vm.pc) = false := by
    cases hb : (st.coldMidBlock && !prog.isLeader st.vm.pc)
    · rfl
    · exact absurd hb hcold
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hcf, Bool.false_eq_true, ↓reduceIte]

private theorem stepPackedIr_cold (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < prog.numSlots)
    (hcold : (st.coldMidBlock && !prog.isLeader st.vm.pc) = true) :
    stepPackedIr prog sys st =
      if prog.getSlot st.vm.pc == .empty then
        .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }
      else
        match decodeAtWithMode prog.version prog.rawText st.vm.pc prog.version.staticSyscalls with
        | .ok insn => stepOpView prog sys (IrOpView.ofInsn insn) st true
        | .error _ => .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } := by
  unfold stepPackedIr
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hcold, ↓reduceIte]
  rfl

/-- Handles `cu ≤ 0`, `pc ≥ numSlots`, and `coldMidBlock && !isLeader` uniformly for BOTH
    untouched and fused slots (zero `p2.getSlot pc = p1.getSlot pc` assumption needed!). -/
theorem liveStep_boundary_or_cold {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {live : ByteArray} {wsSpec : WinSpecFn}
    {s2 s1 : PackedIrState}
    (hhdr : MacroHeaderEq p2 p1 fl.hasCallReg)
    (hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty))
    (hsys : SyscallPcWf sys)
    (hR : LiveRel p1 fl live wsSpec s2 s1)
    (hcase : s1.vm.cu ≤ 0 ∨ s1.vm.pc ≥ p1.numSlots ∨ (s1.coldMidBlock && !p1.isLeader s1.vm.pc) = true) :
    PackedStepSim p2 p1 sys (LiveRel p1 fl live wsSpec) s2 s1 := by
  apply packedStepSim_of_lockstep
  by_cases hcu : s1.vm.cu ≤ 0
  · have hcu2 : s2.vm.cu ≤ 0 := hR.cuEq.symm ▸ hcu
    rw [stepPackedIr_cu_le_zero p2 sys s2 hcu2, stepPackedIr_cu_le_zero p1 sys s1 hcu]
    exact ⟨rfl, hR.pcEq, hR.cuEq, hR.framesEq, hR.memEq, fun h => by cases h⟩
  · have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR.cuEq ▸ h)
    by_cases hpc : s1.vm.pc ≥ p1.numSlots
    · have hpc2 : s2.vm.pc ≥ p2.numSlots := by rw [hR.pcEq, hhdr.numSlotsEq]; exact hpc
      have hs2 : stepPackedIr p2 sys s2 = .halt .executionOverrun { s2.vm with cu := s2.vm.cu - 1 } := by
        unfold stepPackedIr; simp only [hcu2, hpc2, ↓reduceIte]
      have hs1 : stepPackedIr p1 sys s1 = .halt .executionOverrun { s1.vm with cu := s1.vm.cu - 1 } := by
        unfold stepPackedIr; simp only [hcu, hpc, ↓reduceIte]
      rw [hs2, hs1]
      exact ⟨rfl, hR.pcEq, by simp [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
    · have hpcLt : s1.vm.pc < p1.numSlots := by omega
      have hpcLt2 : s2.vm.pc < p2.numSlots := by rw [hR.pcEq, hhdr.numSlotsEq]; exact hpcLt
      have hcb : (s1.coldMidBlock && !p1.isLeader s1.vm.pc) = true := by
        rcases hcase with h | h | h
        · exact absurd h hcu
        · exact absurd h hpc
        · exact h
      have hcold1 : s1.coldMidBlock = true := (Bool.and_eq_true _ _).mp hcb |>.1
      have hcrTrue : fl.hasCallReg = true := by
        cases hcr : fl.hasCallReg
        · have := hR.noCold hcr; rw [hcold1] at this; cases this
        · rfl
      have hcb2 : (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
        rw [hR.coldEq, hR.pcEq, hhdr.isLeader_eq hcrTrue]; exact hcb
      rw [stepPackedIr_cold p2 sys s2 hcu2 hpcLt2 hcb2, stepPackedIr_cold p1 sys s1 hcu hpcLt hcb]
      have hempEq : (p2.getSlot s2.vm.pc == .empty) = (p1.getSlot s1.vm.pc == .empty) := by
        rw [hR.pcEq]; exact hemp s1.vm.pc
      rw [hempEq]
      by_cases hem : (p1.getSlot s1.vm.pc == .empty) = true
      · simp only [hem, ↓reduceIte]
        exact ⟨rfl, hR.pcEq, by simp [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
      · have hemF : (p1.getSlot s1.vm.pc == .empty) = false := by
          cases hb : (p1.getSlot s1.vm.pc == .empty)
          · rfl
          · exact absurd hb hem
        simp only [hemF, Bool.false_eq_true, ↓reduceIte]
        have hdecEq : decodeAtWithMode p2.version p2.rawText s2.vm.pc p2.version.staticSyscalls =
                      decodeAtWithMode p1.version p1.rawText s1.vm.pc p1.version.staticSyscalls := by
          rw [hhdr.versionEq, hhdr.rawTextEq, hR.pcEq]
        rw [hdecEq]
        cases decodeAtWithMode p1.version p1.rawText s1.vm.pc p1.version.staticSyscalls with
        | error _ =>
          exact ⟨rfl, hR.pcEq, by simp [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
        | ok insn =>
          dsimp only
          exact stepOpView_ofInsn_cold_sim insn hhdr hemp hsys hR hcold1

private theorem maskSub_and_allRegs_or {a b : UInt16}
    (ha : (a &&& allRegsMask) = a) (hb : (b &&& allRegsMask) = b) :
    ((a ||| b) &&& allRegsMask) = (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have hai := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) ha
  have hbi := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hb
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hai hbi ⊢
  cases ha' : a.toBitVec.getLsbD i <;> cases hb' : b.toBitVec.getLsbD i <;>
    cases hm' : allRegsMask.toBitVec.getLsbD i
  · rfl
  · rfl
  · rw [hb', hm'] at hbi; cases hbi
  · rfl
  · rw [ha', hm'] at hai; cases hai
  · rfl
  · rw [ha', hm'] at hai; cases hai
  · rfl

private theorem regBit_subset_or_left (a b : UInt16) : maskSub a (a ||| b) := maskSub_or_left a b
private theorem regBit_subset_or_right (a b : UInt16) : maskSub b (a ||| b) := maskSub_or_right a b

private theorem liveStep_stepMacroFixed_nop {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} {s2 s1 : PackedIrState}
    (hR : LiveRel p fl live wsSpec s2 s1) (hcold : s1.coldMidBlock = false) (c : Nat) (nextPc : Nat)
    (hsub : maskSub (getSlotLive live p.numSlots nextPc) (getSlotLive live p.numSlots s1.vm.pc))
    (hwin : (wsSpec s1.vm.pc).1.le (wsSpec nextPc).1 ∧ (wsSpec s1.vm.pc).2.le (wsSpec nextPc).2) :
    let st2' : PackedIrState := { s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt c, pc := nextPc }, coldMidBlock := false }
    let st1' : PackedIrState := { s1 with vm := { s1.vm with cu := s1.vm.cu - Int64.ofInt c, pc := nextPc }, coldMidBlock := false }
    match stepMacroFixed s2 c st2', stepMacroFixed s1 c st1' with
    | .halt c2 vm2, .halt c1 vm1 => OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1)
    | .haltSpan e2 c2 vm2 sv2, .haltSpan e1 c1 vm1 sv1 =>
      e2 = e1 ∧ OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1) ∧
      ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
    | .cont a, .cont b => LiveRel p fl live wsSpec a b
    | .contSpan e2 a sv2, .contSpan e1 b sv1 =>
      e2 = e1 ∧ LiveRel p fl live wsSpec a b ∧
      ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
    | _, _ => False := by
  have hcold2 : s2.coldMidBlock = false := hR.coldEq.trans hcold
  have hw2 := hR.winSpec2 hcold2
  have hrl : RegAgreeOn (getSlotLive live p.numSlots s1.vm.pc) s2.vm s1.vm := by
    simpa [hcold] using hR.regsLive
  have hrel' : LiveRel p fl live wsSpec
      { s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt c, pc := nextPc }, coldMidBlock := false }
      { s1 with vm := { s1.vm with cu := s1.vm.cu - Int64.ofInt c, pc := nextPc }, coldMidBlock := false } :=
    { pcEq := rfl
      cuEq := by simp [hR.cuEq]
      framesEq := hR.framesEq
      memEq := hR.memEq
      faultVaddrEq := hR.faultVaddrEq
      faultLenEq := hR.faultLenEq
      faultKindEq := hR.faultKindEq
      returnDataEq := hR.returnDataEq
      returnProgramIdEq := hR.returnProgramIdEq
      regsSizeEq := hR.regsSizeEq
      regsHiEq := hR.regsHiEq
      coldEq := rfl
      coldWinsNone := fun h => by cases h
      wf2 := hR.wf2
      wf1 := hR.wf1
      valid2 := PackedIrState.valid_of_vm_update hR.valid2 rfl (memLayoutEq_refl _)
      valid1 := PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_refl _)
      noFrames := hR.noFrames
      noCold := fun _ => rfl
      regsLive := fun r hr hb => regAgreeOn_mono hsub hrl r hr hb
      winSpec2 := fun _ => by
        have hpc2 := hR.pcEq
        exact ⟨winExpectHolds_mono hwin.1 (by rw [← hpc2]; exact hw2.1),
               winExpectHolds_mono hwin.2 (by rw [← hpc2]; exact hw2.2)⟩ }
  have hcond : (s2.vm.cu.toInt < (Nat.max 1 c : Int)) ↔ (s1.vm.cu.toInt < (Nat.max 1 c : Int)) := by
    rw [hR.cuEq]
  have hkEq : s2.vm.cu.toInt.toNat = s1.vm.cu.toInt.toNat := by rw [hR.cuEq]
  unfold stepMacroFixed stepMacroCond
  by_cases hlt : s1.vm.cu.toInt < (Nat.max 1 c : Int)
  · have hlt2 : s2.vm.cu.toInt < (Nat.max 1 c : Int) := hcond.mpr hlt
    simp only [hlt, hlt2, ↓reduceIte]
    by_cases hk : s1.vm.cu.toInt.toNat ≤ 1
    · have hk2 : s2.vm.cu.toInt.toNat ≤ 1 := by omega
      simp only [hk, hk2, ↓reduceIte]
      exact ⟨rfl, by simp [hR.pcEq, hkEq], rfl, hR.framesEq, hR.memEq, fun h => by cases h⟩
    · have hk2 : ¬ s2.vm.cu.toInt.toNat ≤ 1 := by omega
      simp only [hk, hk2, ↓reduceIte]
      refine ⟨by omega, ⟨rfl, by simp [hR.pcEq, hkEq], rfl, hR.framesEq, hR.memEq, fun h => by cases h⟩,
              fun k _ _ => ⟨rfl, by simp [hR.pcEq], by simp [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩⟩
  · have hlt2 : ¬ s2.vm.cu.toInt < (Nat.max 1 c : Int) := fun h => hlt (hcond.mp h)
    simp only [hlt, hlt2, ↓reduceIte]
    by_cases hc1 : Nat.max 1 c ≤ 1
    · simp only [hc1, ↓reduceIte]; exact hrel'
    · simp only [hc1, ↓reduceIte]
      refine ⟨trivial, hrel',
              fun k _ _ => ⟨rfl, by simp [hR.pcEq], by simp [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩⟩

private abbrev LockstepRel (R : PackedIrState → PackedIrState → Prop)
    (o2 o1 : PackedStepOutcome) : Prop :=
  match o2, o1 with
  | .halt c2 vm2, .halt c1 vm1 => OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1)
  | .haltSpan e2 c2 vm2 sv2, .haltSpan e1 c1 vm1 sv1 =>
    e2 = e1 ∧ OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1) ∧
    ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
  | .cont s2', .cont s1' => R s2' s1'
  | .contSpan e2 s2' sv2, .contSpan e1 s1' sv1 =>
    e2 = e1 ∧ R s2' s1' ∧
    ∀ k, 1 ≤ k → k ≤ e2 → OutcomeObsEq (.halt .outOfCompute (sv2 k)) (.halt .outOfCompute (sv1 k))
  | _, _ => False

private theorem liveStep_op_alu_mem {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {exitMask : UInt16} {live : ByteArray} {wsSpec : WinSpecFn}
    {st2 st1 : PackedIrState} (op : IrOpView)
    (hhdr : MacroHeaderEq p2 p1 fl.hasCallReg)
    (hR : LiveRel p1 fl live wsSpec st2 st1)
    (hcold1 : st1.coldMidBlock = false)
    (hop : p1.getSlot st1.vm.pc = op)
    (hlive : maskSub (slotLiveReq p1 exitMask live st1.vm.pc) (getSlotLive live p1.numSlots st1.vm.pc))
    (hwin : WinStepOk wsSpec st1.vm.pc op)
    (hkind : match op with
      | .empty | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
      | .endian _ _ | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ => True
      | _ => False) :
    LockstepRel (LiveRel p1 fl live wsSpec)
      (stepOpView p2 sys op st2 false) (stepOpView p1 sys op st1 false) := by
  have hrl : RegAgreeOn (getSlotLive live p1.numSlots st1.vm.pc) st2.vm st1.vm := by
    simpa [hcold1] using hR.regsLive
  have hgetReg : ∀ (r : Reg), (r.toNat < 11 → maskSub (regBit r) (getSlotLive live p1.numSlots st1.vm.pc)) →
      st2.vm.getReg r = st1.vm.getReg r := fun r hs => liveRel_getReg_any hR hrl r hs
  cases op with
  | empty =>
    simp only [stepOpView, LockstepRel, OutcomeObsEq]
    exact ⟨trivial, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
  | alu64Imm aop dst imm =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [stepOpView, IrOpView.slotSpan, hhdr.versionEq, Bool.false_and]
    by_cases hmov : aop = .mov
    · subst hmov
      simp only [IrOpView.slotSpan] at hlive
      have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      simp only [evalAlu64]
      exact liveRel_setReg_cont hR hcold1 dst (sext32To64 imm) 1 hliveOut hwin
    · have hbeq : (aop == .mov) = false := aluOp_beq_false_of_ne hmov
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hlive
      have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst =
                    ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
        hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
      rw [hdstEq]
      cases evalAlu64 p1.version aop true (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst) (sext32To64 imm) with
      | none => exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
      | some v => exact liveRel_setReg_cont hR hcold1 dst v 1 hliveOut hwin
  | alu64Reg aop dst src =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [stepOpView, IrOpView.slotSpan, hhdr.versionEq, Bool.false_and]
    by_cases hmov : aop = .mov
    · subst hmov
      simp only [IrOpView.slotSpan] at hlive
      have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      have hsrcEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src =
                    ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
        hgetReg src (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs src))
      simp only [evalAlu64]; rw [hsrcEq]
      exact liveRel_setReg_cont hR hcold1 dst _ 1 hliveOut hwin
    · by_cases hneg : aop = .neg
      · subst hneg
        have hmF : (AluOp.neg == .mov) = false := by decide
        simp only [hmF, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hlive
        have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
        have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst =
                      ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
          hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
        simp only [evalAlu64]; rw [hdstEq]
        exact liveRel_setReg_cont hR hcold1 dst _ 1 hliveOut hwin
      · have hmF : (aop == .mov) = false := aluOp_beq_false_of_ne hmov
        have hnF : (aop == .neg) = false := aluOp_beq_false_of_ne hneg
        simp only [hmF, hnF, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hlive
        have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
        have huse := maskSub_slotReq_use hlive
          (maskSub_and_allRegs_or (regBit_and_allRegs dst) (regBit_and_allRegs src))
        have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst =
                      ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
          hgetReg dst (fun _ => maskSub_trans (regBit_subset_or_left _ _) huse)
        have hsrcEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src =
                      ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
          hgetReg src (fun _ => maskSub_trans (regBit_subset_or_right _ _) huse)
        rw [hdstEq, hsrcEq]
        cases evalAlu64 p1.version aop false (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst)
            (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) with
        | none => exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
        | some v => exact liveRel_setReg_cont hR hcold1 dst v 1 hliveOut hwin
  | alu32Imm aop dst imm =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [stepOpView, IrOpView.slotSpan, hhdr.versionEq, Bool.false_and]
    by_cases hmov : aop = .mov
    · subst hmov
      simp only [IrOpView.slotSpan] at hlive
      have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      simp only [evalAlu32, Bool.not_true, Bool.false_and]
      exact liveRel_setReg_cont hR hcold1 dst (sext32To64 imm).toUInt32.toUInt64 1 hliveOut hwin
    · have hbeq : (aop == .mov) = false := aluOp_beq_false_of_ne hmov
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hlive
      have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst =
                    ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
        hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
      rw [hdstEq]
      cases evalAlu32 p1.version aop true (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst) (sext32To64 imm) with
      | none => exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
      | some v => exact liveRel_setReg_cont hR hcold1 dst v 1 hliveOut hwin
  | alu32Reg aop dst src =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [stepOpView, IrOpView.slotSpan, hhdr.versionEq, Bool.false_and]
    by_cases hmov : aop = .mov
    · subst hmov
      simp only [IrOpView.slotSpan] at hlive
      have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      have hsrcEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src =
                    ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
        hgetReg src (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs src))
      simp only [evalAlu32, Bool.not_false, Bool.true_and]; rw [hsrcEq]
      by_cases hex : p1.version.explicitSignExt = true
      · simp only [hex, ↓reduceIte]; exact liveRel_setReg_cont hR hcold1 dst _ 1 hliveOut hwin
      · simp only [hex]; exact liveRel_setReg_cont hR hcold1 dst _ 1 hliveOut hwin
    · by_cases hneg : aop = .neg
      · subst hneg
        have hmF : (AluOp.neg == .mov) = false := by decide
        simp only [hmF, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hlive
        have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
        have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst =
                      ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
          hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
        simp only [evalAlu32]; rw [hdstEq]
        exact liveRel_setReg_cont hR hcold1 dst _ 1 hliveOut hwin
      · have hmF : (aop == .mov) = false := aluOp_beq_false_of_ne hmov
        have hnF : (aop == .neg) = false := aluOp_beq_false_of_ne hneg
        simp only [hmF, hnF, Bool.false_eq_true, ↓reduceIte, IrOpView.slotSpan] at hlive
        have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
        have huse := maskSub_slotReq_use hlive
          (maskSub_and_allRegs_or (regBit_and_allRegs dst) (regBit_and_allRegs src))
        have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst =
                      ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
          hgetReg dst (fun _ => maskSub_trans (regBit_subset_or_left _ _) huse)
        have hsrcEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src =
                      ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
          hgetReg src (fun _ => maskSub_trans (regBit_subset_or_right _ _) huse)
        rw [hdstEq, hsrcEq]
        cases evalAlu32 p1.version aop false (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst)
            (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) with
        | none => exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
        | some v => exact liveRel_setReg_cont hR hcold1 dst v 1 hliveOut hwin
  | endian k dst =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
    have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst =
                  ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
      hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]; rw [hdstEq]
    exact liveRel_setReg_cont hR hcold1 dst _ 1 hliveOut hwin
  | lddw dst imm64 =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
    exact liveRel_setReg_cont hR hcold1 dst imm64 2 hliveOut hwin
  | ldx w dst src off =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
    have hsrcEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src =
                  ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
      hgetReg src (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs src))
    have hldEq : ({ st2.vm with cu := st2.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg src + sextInt64 off.toInt) =
                 ({ st1.vm with cu := st1.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src + sextInt64 off.toInt) := by
      rw [hsrcEq]; change st2.vm.mem.loadWithCfg _ _ _ = st1.vm.mem.loadWithCfg _ _ _; rw [hR.memEq]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [hldEq]
    cases ({ st1.vm with cu := st1.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src + sextInt64 off.toInt) with
    | none =>
      exact ⟨rfl, by simp [loadFaultVm, hR.pcEq], by simp [loadFaultVm, hR.cuEq],
             by simp [loadFaultVm, hR.framesEq], by simp [loadFaultVm, hR.memEq], fun h => by cases h⟩
    | some v => exact liveRel_setReg_cont hR hcold1 dst v 1 hliveOut hwin
  | stx w dst src off =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have huse := maskSub_slotReq_use hlive
      (maskSub_and_allRegs_or (regBit_and_allRegs dst) (regBit_and_allRegs src))
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
      hgetReg dst (fun _ => maskSub_trans (regBit_subset_or_left _ _) huse)
    have h2 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
      hgetReg src (fun _ => maskSub_trans (regBit_subset_or_right _ _) huse)
    have hstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst + sextInt64 off.toInt)
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg src) =
                 ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst + sextInt64 off.toInt)
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) := by
      rw [h1, h2]; change st2.vm.mem.storeWithCfg _ _ _ _ = st1.vm.mem.storeWithCfg _ _ _ _; rw [hR.memEq]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [hstEq]
    cases hs : ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst + sextInt64 off.toInt)
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) with
    | none =>
      exact ⟨rfl, by simp [storeFaultVm, hR.pcEq], by simp [storeFaultVm, hR.cuEq],
             by simp [storeFaultVm, hR.framesEq], by simp [storeFaultVm, hR.memEq], fun h => by cases h⟩
    | some mem' => exact liveRel_store_cont hR hcold1 w _ _ mem' 1 hs hliveOut hwin
  | stImm w dst off imm =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
      hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
    have hstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst + sextInt64 off.toInt) (sext32To64 imm) =
                 ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst + sextInt64 off.toInt) (sext32To64 imm) := by
      rw [h1]; change st2.vm.mem.storeWithCfg _ _ _ _ = st1.vm.mem.storeWithCfg _ _ _ _; rw [hR.memEq]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [hstEq]
    cases hs : ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
    | none =>
      exact ⟨rfl, by simp [storeFaultVm, hR.pcEq], by simp [storeFaultVm, hR.cuEq],
             by simp [storeFaultVm, hR.framesEq], by simp [storeFaultVm, hR.memEq], fun h => by cases h⟩
    | some mem' => exact liveRel_store_cont hR hcold1 w _ _ mem' 1 hs hliveOut hwin
  | _ => exact False.elim hkind

private theorem exit_restore_allRegs_agree {v2 v1 : VmState} (fr : CallFrame)
    (hwf2 : RegsWf v2) (hwf1 : RegsWf v1) (h05 : RegAgreeOn 0x003F v2 v1) :
    RegAgreeOn allRegsMask
      (v2.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8
        |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10)
      (v1.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8
        |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10) := by
  have hsz2 : 11 ≤ v2.regs.size := hwf2
  have hsz1 : 11 ≤ v1.regs.size := hwf1
  intro r hr _
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
                r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
    have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨ r.toNat = 5 ∨
           r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · repeat (rw [vmState_getReg_setReg_ne _ _ _ _ (by decide)])
    exact h05 0 (by decide) (by decide)
  · repeat (rw [vmState_getReg_setReg_ne _ _ _ _ (by decide)])
    exact h05 1 (by decide) (by decide)
  · repeat (rw [vmState_getReg_setReg_ne _ _ _ _ (by decide)])
    exact h05 2 (by decide) (by decide)
  · repeat (rw [vmState_getReg_setReg_ne _ _ _ _ (by decide)])
    exact h05 3 (by decide) (by decide)
  · repeat (rw [vmState_getReg_setReg_ne _ _ _ _ (by decide)])
    exact h05 4 (by decide) (by decide)
  · repeat (rw [vmState_getReg_setReg_ne _ _ _ _ (by decide)])
    exact h05 5 (by decide) (by decide)
  · rw [vmState_getReg_setReg_ne _ 10 6 _ (by decide), vmState_getReg_setReg_ne _ 9 6 _ (by decide),
        vmState_getReg_setReg_ne _ 8 6 _ (by decide), vmState_getReg_setReg_ne _ 7 6 _ (by decide),
        vmState_getReg_setReg_self _ 6 _ (by change 6 < v2.regs.size; omega),
        vmState_getReg_setReg_ne _ 10 6 _ (by decide), vmState_getReg_setReg_ne _ 9 6 _ (by decide),
        vmState_getReg_setReg_ne _ 8 6 _ (by decide), vmState_getReg_setReg_ne _ 7 6 _ (by decide),
        vmState_getReg_setReg_self _ 6 _ (by change 6 < v1.regs.size; omega)]
  · rw [vmState_getReg_setReg_ne _ 10 7 _ (by decide), vmState_getReg_setReg_ne _ 9 7 _ (by decide),
        vmState_getReg_setReg_ne _ 8 7 _ (by decide),
        vmState_getReg_setReg_self _ 7 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_ne _ 10 7 _ (by decide), vmState_getReg_setReg_ne _ 9 7 _ (by decide),
        vmState_getReg_setReg_ne _ 8 7 _ (by decide),
        vmState_getReg_setReg_self _ 7 _ (by simp [VmState.setReg]; omega)]
  · rw [vmState_getReg_setReg_ne _ 10 8 _ (by decide), vmState_getReg_setReg_ne _ 9 8 _ (by decide),
        vmState_getReg_setReg_self _ 8 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_ne _ 10 8 _ (by decide), vmState_getReg_setReg_ne _ 9 8 _ (by decide),
        vmState_getReg_setReg_self _ 8 _ (by simp [VmState.setReg]; omega)]
  · rw [vmState_getReg_setReg_ne _ 10 9 _ (by decide),
        vmState_getReg_setReg_self _ 9 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_ne _ 10 9 _ (by decide),
        vmState_getReg_setReg_self _ 9 _ (by simp [VmState.setReg]; omega)]
  · rw [vmState_getReg_setReg_self _ 10 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_self _ 10 _ (by simp [VmState.setReg]; omega)]

private theorem exit_restore_hi_agree {v2 v1 : VmState} (fr : CallFrame)
    (hsz : v2.regs.size = v1.regs.size)
    (hhi : ∀ i, 11 ≤ i → i < v1.regs.size → v2.regs[i]! = v1.regs[i]!) :
    ∀ i, 11 ≤ i →
      i < (v1.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8
            |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10).regs.size →
      (v2.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8
        |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10).regs[i]! =
      (v1.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8
        |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10).regs[i]! := by
  have h6 := regsHiEq_setReg hsz hhi 6 fr.savedR6 fr.savedR6 (fun _ => rfl)
  have hsz6 : (v2.setReg 6 fr.savedR6).regs.size = (v1.setReg 6 fr.savedR6).regs.size := by simp [VmState.setReg, hsz]
  have h7 := regsHiEq_setReg hsz6 h6 7 fr.savedR7 fr.savedR7 (fun _ => rfl)
  have hsz7 : (v2.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7).regs.size = (v1.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7).regs.size := by simp [VmState.setReg, hsz]
  have h8 := regsHiEq_setReg hsz7 h7 8 fr.savedR8 fr.savedR8 (fun _ => rfl)
  have hsz8 : (v2.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8).regs.size = (v1.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8).regs.size := by simp [VmState.setReg, hsz]
  have h9 := regsHiEq_setReg hsz8 h8 9 fr.savedR9 fr.savedR9 (fun _ => rfl)
  have hsz9 : (v2.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8 |>.setReg 9 fr.savedR9).regs.size = (v1.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8 |>.setReg 9 fr.savedR9).regs.size := by simp [VmState.setReg, hsz]
  exact regsHiEq_setReg hsz9 h9 10 fr.savedR10 fr.savedR10 (fun _ => rfl)

private theorem checkWindow_fields (m : GuestMem) (base : Reg) (baseVal : UInt64)
    (minOff : Int) (span : Nat) (wr : Bool) (lw : LiveWindow)
    (hlw : checkWindow m base baseVal minOff span wr = some lw) :
    lw.baseReg = base ∧ lw.minOff = minOff ∧ lw.span = span ∧ lw.writable = wr := by
  dsimp only [checkWindow] at hlw
  split at hlw
  · split at hlw
    · cases hst : m.stack.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
      | some hostOff =>
        rw [hst] at hlw; dsimp only at hlw
        split at hlw
        · injection hlw with hEq; rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
        · cases hlw
      | none =>
        rw [hst] at hlw; dsimp only at hlw
        split at hlw
        · cases hin : m.input.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
          | some hostOff =>
            rw [hin] at hlw; dsimp only at hlw
            split at hlw
            · injection hlw with hEq; rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
            · cases hlw
          | none =>
            rw [hin] at hlw; dsimp only at hlw
            split at hlw
            · cases hhp : m.heap.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
              | some hostOff =>
                rw [hhp] at hlw; dsimp only at hlw
                split at hlw
                · injection hlw with hEq; rw [← hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
                · cases hlw
              | none =>
                rw [hhp] at hlw; dsimp only at hlw
                split at hlw
                · rename_i hroCond
                  have hwrF : wr = false := by
                    have hnot : (!wr) = true := (Bool.and_eq_true _ _).mp hroCond |>.1
                    cases wr <;> simp at hnot ⊢
                  cases hro : m.rodata.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) with
                  | some hostOff =>
                    rw [hro] at hlw; dsimp only at hlw
                    injection hlw with hEq; rw [← hEq, hwrF]; exact ⟨rfl, rfl, rfl, rfl⟩
                  | none => rw [hro] at hlw; cases hlw
                · cases hlw
            · cases hlw
        · cases hlw
    · cases hlw
  · cases hlw

private theorem exit_mkLiveRel {p1 : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} (vm2' vm1' : VmState) (frs : Array CallFrame) (retPc : Nat)
    (hintTrue : fl.hasIntCalls = true)
    (hcu : vm2'.cu = vm1'.cu) (hmem : vm2'.mem = vm1'.mem)
    (hfv : vm2'.faultVaddr = vm1'.faultVaddr) (hfl : vm2'.faultLen = vm1'.faultLen)
    (hfk : vm2'.faultKind = vm1'.faultKind) (hrd : vm2'.returnData = vm1'.returnData)
    (hrp : vm2'.returnProgramId = vm1'.returnProgramId)
    (hsz : vm2'.regs.size = vm1'.regs.size)
    (hhi : ∀ i, 11 ≤ i → i < vm1'.regs.size → vm2'.regs[i]! = vm1'.regs[i]!)
    (hwf2 : RegsWf vm2') (hwf1 : RegsWf vm1')
    (hall : RegAgreeOn allRegsMask vm2' vm1') :
    LiveRel p1 fl live wsSpec
      (PackedIrState.clearWins { vm2' with frames := frs, pc := retPc } false)
      (PackedIrState.clearWins { vm1' with frames := frs, pc := retPc } false) where
  pcEq              := rfl
  cuEq              := hcu
  framesEq          := rfl
  memEq             := hmem
  faultVaddrEq      := hfv
  faultLenEq        := hfl
  faultKindEq       := hfk
  returnDataEq      := hrd
  returnProgramIdEq := hrp
  regsSizeEq        := hsz
  regsHiEq          := hhi
  coldEq            := rfl
  coldWinsNone      := fun h => by cases h
  wf2               := hwf2
  wf1               := hwf1
  valid2            := PackedIrState.valid_clearWins _ _
  valid1            := PackedIrState.valid_clearWins _ _
  noFrames          := fun hf => by rw [hintTrue] at hf; cases hf
  noCold            := fun _ => rfl
  regsLive          := fun r hr hb => regAgreeOn_mono (getSlotLive_and_allRegs _ _ _) hall r hr hb
  winSpec2          := winSpecHolds_clearWins wsSpec _ _

private theorem liveStep_op_exit {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {exitMask : UInt16} {live : ByteArray} {wsSpec : WinSpecFn}
    {st2 st1 : PackedIrState}
    (hexit : (fl.hasIntCalls = false → exitMask = exitUseMask) ∧
             (fl.hasIntCalls = true → exitMask = 0x003F))
    (hR : LiveRel p1 fl live wsSpec st2 st1)
    (hcold1 : st1.coldMidBlock = false)
    (hop : p1.getSlot st1.vm.pc = .exit)
    (hlive : maskSub (slotLiveReq p1 exitMask live st1.vm.pc) (getSlotLive live p1.numSlots st1.vm.pc)) :
    LockstepRel (LiveRel p1 fl live wsSpec)
      (stepOpView p2 sys .exit st2 false) (stepOpView p1 sys .exit st1 false) := by
  have hrl : RegAgreeOn (getSlotLive live p1.numSlots st1.vm.pc) st2.vm st1.vm := by
    simpa [hcold1] using hR.regsLive
  have hgetReg : ∀ (r : Reg), (r.toNat < 11 → maskSub (regBit r) (getSlotLive live p1.numSlots st1.vm.pc)) →
      st2.vm.getReg r = st1.vm.getReg r := fun r hs => liveRel_getReg_any hR hrl r hs
  unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
  simp only [stepOpView, Bool.false_and]
  have hszEq : st2.vm.frames.size = st1.vm.frames.size := by rw [hR.framesEq]
  by_cases hpos : st1.vm.frames.size > 0
  · simp only [hpos, ↓reduceIte, hR.framesEq]
    have hintTrue : fl.hasIntCalls = true := by
      cases hi : fl.hasIntCalls
      · have hf := hR.noFrames hi; rw [hf] at hpos; simp at hpos
      · rfl
    have hemEq : exitMask = 0x003F := hexit.2 hintTrue
    rw [hemEq] at hlive
    have h05 : maskSub 0x003F (getSlotLive live p1.numSlots st1.vm.pc) :=
      maskSub_slotReq_use hlive (by decide)
    have h05Agree : RegAgreeOn 0x003F st2.vm st1.vm := regAgreeOn_mono h05 hrl
    let fr := st1.vm.frames.back!
    let vm2' := { st2.vm with cu := st2.vm.cu - 1 }.setReg 6 fr.savedR6
      |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8 |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10
    let vm1' := { st1.vm with cu := st1.vm.cu - 1 }.setReg 6 fr.savedR6
      |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8 |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10
    exact exit_mkLiveRel vm2' vm1' st1.vm.frames.pop fr.returnPc hintTrue
      (by dsimp only [vm2', vm1', VmState.setReg]; exact congrArg (· - 1) hR.cuEq)
      (by dsimp only [vm2', vm1', VmState.setReg]; exact hR.memEq)
      (by dsimp only [vm2', vm1', VmState.setReg]; exact hR.faultVaddrEq)
      (by dsimp only [vm2', vm1', VmState.setReg]; exact hR.faultLenEq)
      (by dsimp only [vm2', vm1', VmState.setReg]; exact hR.faultKindEq)
      (by dsimp only [vm2', vm1', VmState.setReg]; exact hR.returnDataEq)
      (by dsimp only [vm2', vm1', VmState.setReg]; exact hR.returnProgramIdEq)
      (by
        have hs : ∀ (v : VmState) (r : Reg) (x : UInt64), (v.setReg r x).regs.size = v.regs.size :=
          fun v r x => array_set_bang_size v.regs r.toNat x
        dsimp only [vm2', vm1']; simp only [hs]; exact hR.regsSizeEq)
      (exit_restore_hi_agree fr (v2 := { st2.vm with cu := st2.vm.cu - 1 })
        (v1 := { st1.vm with cu := st1.vm.cu - 1 }) hR.regsSizeEq hR.regsHiEq)
      (hwf_setReg_aux _ 10 fr.savedR10 (hwf_setReg_aux _ 9 fr.savedR9
        (hwf_setReg_aux _ 8 fr.savedR8 (hwf_setReg_aux _ 7 fr.savedR7 (hwf_setReg_aux _ 6 fr.savedR6 hR.wf2)))))
      (hwf_setReg_aux _ 10 fr.savedR10 (hwf_setReg_aux _ 9 fr.savedR9
        (hwf_setReg_aux _ 8 fr.savedR8 (hwf_setReg_aux _ 7 fr.savedR7 (hwf_setReg_aux _ 6 fr.savedR6 hR.wf1)))))
      (exit_restore_allRegs_agree fr (v2 := { st2.vm with cu := st2.vm.cu - 1 })
        (v1 := { st1.vm with cu := st1.vm.cu - 1 }) hR.wf2 hR.wf1 h05Agree)
  · have hpos2 : ¬ st2.vm.frames.size > 0 := by omega
    simp only [hpos, hpos2, ↓reduceIte]
    have hr0 : st2.vm.getReg 0 = st1.vm.getReg 0 := by
      cases hi : fl.hasIntCalls
      · rw [hexit.1 hi] at hlive
        exact hgetReg 0 (fun _ => maskSub_slotReq_use hlive (by decide))
      · rw [hexit.2 hi] at hlive
        have h05 : maskSub 0x003F (getSlotLive live p1.numSlots st1.vm.pc) :=
          maskSub_slotReq_use hlive (by decide)
        exact hgetReg 0 (fun _ => maskSub_trans (by unfold maskSub; decide) h05)
    exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun _ => hr0⟩

private theorem liveStep_op_ctrl {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {exitMask : UInt16} {live : ByteArray} {wsSpec : WinSpecFn}
    {st2 st1 : PackedIrState} (op : IrOpView)
    (hhdr : MacroHeaderEq p2 p1 fl.hasCallReg)
    (hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty))
    (hsys : SyscallPcWf sys)
    (hfl : fl = scanProgFlags p1)
    (hexit : (fl.hasIntCalls = false → exitMask = exitUseMask) ∧
             (fl.hasIntCalls = true → exitMask = 0x003F))
    (hpc : st1.vm.pc < p1.numSlots)
    (hR : LiveRel p1 fl live wsSpec st2 st1)
    (hcold1 : st1.coldMidBlock = false)
    (hop : p1.getSlot st1.vm.pc = op)
    (hlive : maskSub (slotLiveReq p1 exitMask live st1.vm.pc) (getSlotLive live p1.numSlots st1.vm.pc))
    (hkind : match op with
      | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
      | .callImm _ | .callSyscall _ | .callReg _ | .exit => True
      | _ => False) :
    LockstepRel (LiveRel p1 fl live wsSpec)
      (stepOpView p2 sys op st2 false) (stepOpView p1 sys op st1 false) := by
  have hrl : RegAgreeOn (getSlotLive live p1.numSlots st1.vm.pc) st2.vm st1.vm := by
    simpa [hcold1] using hR.regsLive
  have hgetReg : ∀ (r : Reg), (r.toNat < 11 → maskSub (regBit r) (getSlotLive live p1.numSlots st1.vm.pc)) →
      st2.vm.getReg r = st1.vm.getReg r := fun r hs => liveRel_getReg_any hR hrl r hs
  cases op with
  | ja off =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (jumpTargetPc st1.vm.pc off))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have hjt : jumpTargetPc st2.vm.pc off = jumpTargetPc st1.vm.pc off := by rw [hR.pcEq]
    simp only [stepOpView, Bool.false_and, hjt]
    exact liveRel_branch_cont hR hcold1 (jumpTargetPc st1.vm.pc off) hliveOut
  | jcc64Imm cond dst off imm =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have hdstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
      hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
    have hliveOut := maskSub_slotReq_out hlive
      (maskSub_and_allRegs_or (getSlotLive_and_allRegs _ _ _) (getSlotLive_and_allRegs _ _ _))
    rw [maskSub_and_not_zero] at hliveOut
    have hjt : jumpTargetPc st2.vm.pc off = jumpTargetPc st1.vm.pc off := by rw [hR.pcEq]
    have hnp : st2.vm.pc + 1 = st1.vm.pc + 1 := by rw [hR.pcEq]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hjt, hnp, hdstEq]
    split
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_left _ _) hliveOut)
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_right _ _) hliveOut)
  | jcc64Reg cond dst src off =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have huse := maskSub_slotReq_use hlive
      (maskSub_and_allRegs_or (regBit_and_allRegs dst) (regBit_and_allRegs src))
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
      hgetReg dst (fun _ => maskSub_trans (regBit_subset_or_left _ _) huse)
    have h2 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
      hgetReg src (fun _ => maskSub_trans (regBit_subset_or_right _ _) huse)
    have hliveOut := maskSub_slotReq_out hlive
      (maskSub_and_allRegs_or (getSlotLive_and_allRegs _ _ _) (getSlotLive_and_allRegs _ _ _))
    rw [maskSub_and_not_zero] at hliveOut
    have hjt : jumpTargetPc st2.vm.pc off = jumpTargetPc st1.vm.pc off := by rw [hR.pcEq]
    have hnp : st2.vm.pc + 1 = st1.vm.pc + 1 := by rw [hR.pcEq]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hjt, hnp, h1, h2]
    split
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_left _ _) hliveOut)
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_right _ _) hliveOut)
  | jcc32Imm cond dst off imm =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
      hgetReg dst (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs dst))
    have hliveOut := maskSub_slotReq_out hlive
      (maskSub_and_allRegs_or (getSlotLive_and_allRegs _ _ _) (getSlotLive_and_allRegs _ _ _))
    rw [maskSub_and_not_zero] at hliveOut
    have hjt : jumpTargetPc st2.vm.pc off = jumpTargetPc st1.vm.pc off := by rw [hR.pcEq]
    have hnp : st2.vm.pc + 1 = st1.vm.pc + 1 := by rw [hR.pcEq]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hjt, hnp, h1]
    split
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_left _ _) hliveOut)
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_right _ _) hliveOut)
  | jcc32Reg cond dst src off =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have huse := maskSub_slotReq_use hlive
      (maskSub_and_allRegs_or (regBit_and_allRegs dst) (regBit_and_allRegs src))
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg dst = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg dst :=
      hgetReg dst (fun _ => maskSub_trans (regBit_subset_or_left _ _) huse)
    have h2 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
      hgetReg src (fun _ => maskSub_trans (regBit_subset_or_right _ _) huse)
    have hliveOut := maskSub_slotReq_out hlive
      (maskSub_and_allRegs_or (getSlotLive_and_allRegs _ _ _) (getSlotLive_and_allRegs _ _ _))
    rw [maskSub_and_not_zero] at hliveOut
    have hjt : jumpTargetPc st2.vm.pc off = jumpTargetPc st1.vm.pc off := by rw [hR.pcEq]
    have hnp : st2.vm.pc + 1 = st1.vm.pc + 1 := by rw [hR.pcEq]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hjt, hnp, h1, h2]
    split
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_left _ _) hliveOut)
    · exact liveRel_branch_cont hR hcold1 _ (maskSub_trans (regBit_subset_or_right _ _) hliveOut)
  | callImm tgtU32 =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have hciTrue : fl.hasCallImm = true := by
      cases hci : fl.hasCallImm
      · exact absurd hop (scanProgFlags_noCallImm (hfl ▸ hci) hpc tgtU32)
      · rfl
    have hintTrue : fl.hasIntCalls = true := by unfold ProgFlags.hasIntCalls; simp [hciTrue]
    have hcsSub : maskSub calleeSavedMask (getSlotLive live p1.numSlots st1.vm.pc) :=
      maskSub_slotReq_use hlive (by decide)
    have hliveTgt : maskSub (getSlotLive live p1.numSlots tgtU32.toNat)
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have hr6 : st2.vm.getReg 6 = st1.vm.getReg 6 := hgetReg 6 (fun _ => maskSub_trans (by unfold maskSub; decide) hcsSub)
    have hr7 : st2.vm.getReg 7 = st1.vm.getReg 7 := hgetReg 7 (fun _ => maskSub_trans (by unfold maskSub; decide) hcsSub)
    have hr8 : st2.vm.getReg 8 = st1.vm.getReg 8 := hgetReg 8 (fun _ => maskSub_trans (by unfold maskSub; decide) hcsSub)
    have hr9 : st2.vm.getReg 9 = st1.vm.getReg 9 := hgetReg 9 (fun _ => maskSub_trans (by unfold maskSub; decide) hcsSub)
    have hr10 : st2.vm.getReg 10 = st1.vm.getReg 10 := hgetReg 10 (fun _ => maskSub_trans (by unfold maskSub; decide) hcsSub)
    simp only [stepOpView, IrOpView.slotSpan, hhdr.numSlotsEq, hhdr.cfgEq, hhdr.versionEq,
               Bool.false_and, hemp]
    by_cases h1 : (tgtU32.toNat ≥ p1.numSlots || p1.getSlot tgtU32.toNat == .empty) = true
    · simp only [h1, ↓reduceIte]
      exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
    · simp only [h1]
      have hszEq : st2.vm.frames.size = st1.vm.frames.size := by rw [hR.framesEq]
      by_cases h2 : st1.vm.frames.size + 1 ≥ p1.cfg.maxCallDepth
      · have h2' : st2.vm.frames.size + 1 ≥ p1.cfg.maxCallDepth := by omega
        simp only [h2, h2', ↓reduceIte]
        exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
      · have h2' : ¬ st2.vm.frames.size + 1 ≥ p1.cfg.maxCallDepth := by omega
        simp only [h2, h2', ↓reduceIte]
        have hfrEq : ({ savedR6 := st2.vm.getReg 6, savedR7 := st2.vm.getReg 7, savedR8 := st2.vm.getReg 8,
                         savedR9 := st2.vm.getReg 9, savedR10 := st2.vm.getReg 10, returnPc := st2.vm.pc + 1 } : CallFrame) =
                       { savedR6 := st1.vm.getReg 6, savedR7 := st1.vm.getReg 7, savedR8 := st1.vm.getReg 8,
                         savedR9 := st1.vm.getReg 9, savedR10 := st1.vm.getReg 10, returnPc := st1.vm.pc + 1 } := by
          rw [hr6, hr7, hr8, hr9, hr10, hR.pcEq]
        refine
          { pcEq := rfl
            cuEq := by simp [PackedIrState.clearWins, VmState.setReg, hR.cuEq]
            framesEq := by
              show st2.vm.frames.push _ = st1.vm.frames.push _
              rw [hR.framesEq]; exact congrArg (st1.vm.frames.push) hfrEq
            memEq := hR.memEq
            faultVaddrEq := hR.faultVaddrEq
            faultLenEq := hR.faultLenEq
            faultKindEq := hR.faultKindEq
            returnDataEq := hR.returnDataEq
            returnProgramIdEq := hR.returnProgramIdEq
            regsSizeEq := by simp [PackedIrState.clearWins, VmState.setReg, hR.regsSizeEq]
            regsHiEq := fun i hi hlt =>
              regsHiEq_setReg hR.regsSizeEq hR.regsHiEq 10
                (st2.vm.getReg 10 + callFrameBump p1.version p1.cfg)
                (st1.vm.getReg 10 + callFrameBump p1.version p1.cfg)
                (fun h => by exfalso; exact absurd h (by decide)) i hi hlt
            coldEq := rfl, coldWinsNone := fun h => by cases h
            wf2 := hwf_setReg_aux _ _ _ hR.wf2, wf1 := hwf_setReg_aux _ _ _ hR.wf1
            valid2 := PackedIrState.valid_clearWins _ _, valid1 := PackedIrState.valid_clearWins _ _
            noFrames := fun hf => by rw [hintTrue] at hf; cases hf
            noCold := fun _ => rfl
            regsLive := by
              simp only [PackedIrState.clearWins, Bool.false_eq_true, ↓reduceIte]
              have hreg := regAgreeOn_setReg_any (m := getSlotLive live p1.numSlots tgtU32.toNat)
                10 (st2.vm.getReg 10 + callFrameBump p1.version p1.cfg)
                (st1.vm.getReg 10 + callFrameBump p1.version p1.cfg) hR.wf2 hR.wf1
                (fun _ _ => by rw [hr10])
                (regAgreeOn_mono (maskSub_trans (by
                  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
                  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
                  cases (getSlotLive live p1.numSlots tgtU32.toNat).toBitVec.getLsbD i <;>
                    cases (~~~regBit 10).toBitVec.getLsbD i <;> simp) hliveTgt) hrl)
              exact fun r hr hb => hreg r hr hb
            winSpec2 := winSpecHolds_clearWins wsSpec _ _ }
  | callSyscall hash =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have hall : RegAgreeOn allRegsMask st2.vm st1.vm :=
      regAgreeOn_mono (maskSub_slotReq_use hlive (by decide)) hrl
    have hvmEq : st2.vm = st1.vm := liveRel_vm_eq_of_allRegs hR hall
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hvmEq]
    cases hs : sys hash { st1.vm with cu := st1.vm.cu - 1, pc := st1.vm.pc + 1 } with
    | halt c vm' => exact OutcomeObsEq.refl _
    | cont vm' =>
      have hsc := hsys hash { st1.vm with cu := st1.vm.cu - 1, pc := st1.vm.pc + 1 } vm' hR.wf1 hs
      refine
        { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl
          faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl
          returnDataEq := rfl, returnProgramIdEq := rfl
          regsSizeEq := rfl, regsHiEq := fun _ _ _ => rfl
          coldEq := rfl, coldWinsNone := fun h => by cases h
          wf2 := hsc.1, wf1 := hsc.1
          valid2 := PackedIrState.valid_clearWins _ _, valid1 := PackedIrState.valid_clearWins _ _
          noFrames := fun hf => hsc.2.2.trans (hR.noFrames hf)
          noCold := fun _ => rfl
          regsLive := fun _ _ _ => rfl
          winSpec2 := winSpecHolds_clearWins wsSpec _ _ }
  | callReg r =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    have hcrTrue : fl.hasCallReg = true := by
      cases hcr : fl.hasCallReg
      · exact absurd hop (scanProgFlags_noCallReg (hfl ▸ hcr) hpc r)
      · rfl
    have hintTrue : fl.hasIntCalls = true := by unfold ProgFlags.hasIntCalls; simp [hcrTrue]
    have hall : RegAgreeOn allRegsMask st2.vm st1.vm :=
      regAgreeOn_mono (maskSub_slotReq_use hlive (by decide)) hrl
    have hvmEq : st2.vm = st1.vm := liveRel_vm_eq_of_allRegs hR hall
    simp only [stepOpView, IrOpView.slotSpan, hhdr.numSlotsEq, hhdr.cfgEq, hhdr.versionEq,
               hhdr.isLeader_eq hcrTrue, hvmEq]
    by_cases h1 : st1.vm.frames.size + 1 ≥ p1.cfg.maxCallDepth
    · simp only [h1, ↓reduceIte]; exact OutcomeObsEq.refl _
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ({ st1.vm with cu := st1.vm.cu - 1 }).getReg r < p1.cfg.textVaddr
      · simp only [h2, ↓reduceIte]; exact OutcomeObsEq.refl _
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (({ st1.vm with cu := st1.vm.cu - 1 }).getReg r - p1.cfg.textVaddr).toNat / 8 ≥ p1.numSlots
        · simp only [h3, ↓reduceIte]; exact OutcomeObsEq.refl _
        · simp only [h3, ↓reduceIte]
          refine
            { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl
              faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl
              returnDataEq := rfl, returnProgramIdEq := rfl
              regsSizeEq := rfl, regsHiEq := fun _ _ _ => rfl
              coldEq := rfl, coldWinsNone := fun _ => ⟨rfl, rfl⟩
              wf2 := hwf_setReg_aux _ _ _ hR.wf1, wf1 := hwf_setReg_aux _ _ _ hR.wf1
              valid2 := PackedIrState.valid_clearWins _ _, valid1 := PackedIrState.valid_clearWins _ _
              noFrames := fun hf => by rw [hintTrue] at hf; cases hf
              noCold := fun hf => by rw [hcrTrue] at hf; cases hf
              regsLive := fun _ _ _ => rfl
              winSpec2 := winSpecHolds_clearWins wsSpec _ _ }
  | exit => exact liveStep_op_exit hexit hR hcold1 hop hlive
  | _ => exact False.elim hkind

private theorem liveStep_op_fast {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {exitMask : UInt16} {live : ByteArray} {wsSpec : WinSpecFn}
    {st2 st1 : PackedIrState} (op : IrOpView)
    (hhdr : MacroHeaderEq p2 p1 fl.hasCallReg)
    (hR : LiveRel p1 fl live wsSpec st2 st1)
    (hcold1 : st1.coldMidBlock = false)
    (hop : p1.getSlot st1.vm.pc = op)
    (hlive : maskSub (slotLiveReq p1 exitMask live st1.vm.pc) (getSlotLive live p1.numSlots st1.vm.pc))
    (hwin : WinStepOk wsSpec st1.vm.pc op)
    (hkind : match op with
      | .nop _ | .frameBump _ | .fastFrameLoad _ _ _ | .fastFrameStoreReg _ _ _
      | .fastFrameStoreImm _ _ _ | .checkedWindow _ _ _ _ _
      | .fastWinLoad _ _ _ _ _ _ | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _ => True
      | _ => False) :
    LockstepRel (LiveRel p1 fl live wsSpec)
      (stepOpView p2 sys op st2 false) (stepOpView p1 sys op st1 false) := by
  have hrl : RegAgreeOn (getSlotLive live p1.numSlots st1.vm.pc) st2.vm st1.vm := by
    simpa [hcold1] using hR.regsLive
  have hgetReg : ∀ (r : Reg), (r.toNat < 11 → maskSub (regBit r) (getSlotLive live p1.numSlots st1.vm.pc)) →
      st2.vm.getReg r = st1.vm.getReg r := fun r hs => liveRel_getReg_any hR hrl r hs
  have hv_win : ∀ (st : PackedIrState) (ws : UInt8), PackedIrStateValid st →
      ∀ lw, st.getWin ws = some lw → WinValid { st.vm with cu := st.vm.cu - 1 } lw := by
    intro st ws hv lw hlw
    have hvw := PackedIrState.valid_of_vm_update (cold := false) hv rfl (memLayoutEq_refl _)
    unfold PackedIrState.getWin at hlw
    split at hlw
    · exact hvw.1 lw hlw
    · exact hvw.2 lw hlw
  cases op with
  | nop cuCost =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have hnp : st2.vm.pc + 1 = st1.vm.pc + 1 := by rw [hR.pcEq]
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hnp]
    exact liveStep_stepMacroFixed_nop hR hcold1 (Nat.max 1 cuCost.toNat) (st1.vm.pc + 1) hliveOut hwin
  | frameBump delta =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
    have h10 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg 10 = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 :=
      hgetReg 10 (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs 10))
    simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]; rw [h10]
    exact liveRel_setReg_cont hR hcold1 10 _ 1 hliveOut hwin
  | fastFrameLoad w dst off =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
    have h10 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg 10 = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 :=
      hgetReg 10 (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs 10))
    have hldEq : ({ st2.vm with cu := st2.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt) =
                 ({ st1.vm with cu := st1.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt) := by
      rw [h10]; change st2.vm.mem.loadWithCfg _ _ _ = st1.vm.mem.loadWithCfg _ _ _; rw [hR.memEq]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [hldEq]
    cases ({ st1.vm with cu := st1.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt) with
    | none =>
      exact ⟨rfl, by simp [loadFaultVm, hR.pcEq], by simp [loadFaultVm, hR.cuEq],
             by simp [loadFaultVm, hR.framesEq], by simp [loadFaultVm, hR.memEq], fun h => by cases h⟩
    | some v => exact liveRel_setReg_cont hR hcold1 dst v 1 hliveOut hwin
  | fastFrameStoreReg w src off =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have huse := maskSub_slotReq_use hlive
      (maskSub_and_allRegs_or (regBit_and_allRegs 10) (regBit_and_allRegs src))
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg 10 = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 :=
      hgetReg 10 (fun _ => maskSub_trans (regBit_subset_or_left _ _) huse)
    have h2 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
      hgetReg src (fun _ => maskSub_trans (regBit_subset_or_right _ _) huse)
    have hstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt)
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg src) =
                 ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt)
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) := by
      rw [h1, h2]; change st2.vm.mem.storeWithCfg _ _ _ _ = st1.vm.mem.storeWithCfg _ _ _ _; rw [hR.memEq]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [hstEq]
    cases hs : ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt)
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) with
    | none =>
      exact ⟨rfl, by simp [storeFaultVm, hR.pcEq], by simp [storeFaultVm, hR.cuEq],
             by simp [storeFaultVm, hR.framesEq], by simp [storeFaultVm, hR.memEq], fun h => by cases h⟩
    | some mem' => exact liveRel_store_cont hR hcold1 w _ _ mem' 1 hs hliveOut hwin
  | fastFrameStoreImm w off imm =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg 10 = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 :=
      hgetReg 10 (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs 10))
    have hstEq : ({ st2.vm with cu := st2.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st2.vm with cu := st2.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) =
                 ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                   (({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) := by
      rw [h1]; change st2.vm.mem.storeWithCfg _ _ _ _ = st1.vm.mem.storeWithCfg _ _ _ _; rw [hR.memEq]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [hstEq]
    cases hs : ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
    | none =>
      exact ⟨rfl, by simp [storeFaultVm, hR.pcEq], by simp [storeFaultVm, hR.cuEq],
             by simp [storeFaultVm, hR.framesEq], by simp [storeFaultVm, hR.memEq], fun h => by cases h⟩
    | some mem' => exact liveRel_store_cont hR hcold1 w _ _ mem' 1 hs hliveOut hwin
  | checkedWindow ws wr base minOff span =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have hnp : st2.vm.pc + 1 = st1.vm.pc + 1 := by rw [hR.pcEq]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and, hnp]
    have hcwValid : ∀ (st : PackedIrState), PackedIrStateValid st →
        PackedIrStateValid (({ st with vm := { st.vm with cu := st.vm.cu - 1, pc := st1.vm.pc + 1 }, coldMidBlock := false }).setWin ws
          (if p1.cfg.enableStackFrameGaps then none
           else checkWindow st.vm.mem base (st.vm.getReg base) minOff.toInt span.toNat wr)) := by
      intro st hv
      have hup : PackedIrStateValid { st with vm := { st.vm with cu := st.vm.cu - 1, pc := st1.vm.pc + 1 }, coldMidBlock := false } :=
        PackedIrState.valid_of_vm_update hv rfl (memLayoutEq_refl _)
      exact PackedIrState.valid_setWin hup ws _ (fun lw hlw => by
        split at hlw
        · cases hlw
        · exact checkWindow_valid { st.vm with cu := st.vm.cu - 1, pc := st1.vm.pc + 1 } base minOff.toInt span.toNat wr lw hlw)
    have hcwExact : ∀ (lw : LiveWindow),
        (if p1.cfg.enableStackFrameGaps then none
         else checkWindow st2.vm.mem base (st2.vm.getReg base) minOff.toInt span.toNat wr) = some lw →
        lw.baseReg = base ∧ lw.minOff = minOff.toInt ∧ lw.span = span.toNat ∧ lw.writable = wr := by
      intro lw hlw
      split at hlw
      · cases hlw
      · exact checkWindow_fields st2.vm.mem base (st2.vm.getReg base) minOff.toInt span.toNat wr lw hlw
    have hw2 := hR.winSpec2 (hR.coldEq.trans hcold1)
    dsimp only [WinStepOk, IrOpView.slotSpan] at hwin
    by_cases h0 : ws == 0
    · simp only [h0, ↓reduceIte] at hwin
      have hv2' := hcwValid st2 hR.valid2; simp only [PackedIrState.setWin, h0, ↓reduceIte] at hv2'
      have hv1' := hcwValid st1 hR.valid1; simp only [PackedIrState.setWin, h0, ↓reduceIte] at hv1'
      simp only [LockstepRel, PackedIrState.setWin, h0, ↓reduceIte]
      refine
        { pcEq := rfl, cuEq := by simp [hR.cuEq], framesEq := hR.framesEq, memEq := hR.memEq
          faultVaddrEq := hR.faultVaddrEq, faultLenEq := hR.faultLenEq, faultKindEq := hR.faultKindEq
          returnDataEq := hR.returnDataEq, returnProgramIdEq := hR.returnProgramIdEq
          regsSizeEq := hR.regsSizeEq, regsHiEq := hR.regsHiEq
          coldEq := rfl, coldWinsNone := fun h => by cases h
          wf2 := hR.wf2, wf1 := hR.wf1, valid2 := hv2', valid1 := hv1'
          noFrames := hR.noFrames, noCold := fun _ => rfl
          regsLive := fun r hr hb => regAgreeOn_mono hliveOut hrl r hr hb
          winSpec2 := fun _ => ⟨winExpectHolds_mono hwin.1 (fun lw hlw => hcwExact lw hlw),
                                winExpectHolds_mono hwin.2 (by
                                  have h10 : ((1 : UInt8) == 0) = false := by decide
                                  have : WinExpectHolds st2 1 (wsSpec st1.vm.pc).2 := by rw [← hR.pcEq]; exact hw2.2
                                  cases he : (wsSpec st1.vm.pc).2 <;>
                                    simp only [he, WinExpectHolds, PackedIrState.getWin, h10, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;>
                                    exact this)⟩ }
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hwin
      have hv2' := hcwValid st2 hR.valid2; simp only [PackedIrState.setWin, h0, Bool.false_eq_true, ↓reduceIte] at hv2'
      have hv1' := hcwValid st1 hR.valid1; simp only [PackedIrState.setWin, h0, Bool.false_eq_true, ↓reduceIte] at hv1'
      simp only [LockstepRel, PackedIrState.setWin, h0, Bool.false_eq_true, ↓reduceIte]
      refine
        { pcEq := rfl, cuEq := by simp [hR.cuEq], framesEq := hR.framesEq, memEq := hR.memEq
          faultVaddrEq := hR.faultVaddrEq, faultLenEq := hR.faultLenEq, faultKindEq := hR.faultKindEq
          returnDataEq := hR.returnDataEq, returnProgramIdEq := hR.returnProgramIdEq
          regsSizeEq := hR.regsSizeEq, regsHiEq := hR.regsHiEq
          coldEq := rfl, coldWinsNone := fun h => by cases h
          wf2 := hR.wf2, wf1 := hR.wf1, valid2 := hv2', valid1 := hv1'
          noFrames := hR.noFrames, noCold := fun _ => rfl
          regsLive := fun r hr hb => regAgreeOn_mono hliveOut hrl r hr hb
          winSpec2 := fun _ => ⟨winExpectHolds_mono hwin.1 (by
                                  have h00 : ((0 : UInt8) == 0) = true := by decide
                                  have : WinExpectHolds st2 0 (wsSpec st1.vm.pc).1 := by rw [← hR.pcEq]; exact hw2.1
                                  cases he : (wsSpec st1.vm.pc).1 <;>
                                    simp only [he, WinExpectHolds, PackedIrState.getWin, h00, ↓reduceIte] at this ⊢ <;>
                                    exact this),
                                winExpectHolds_mono hwin.2 (fun lw hlw => hcwExact lw hlw)⟩ }
  | fastWinLoad ws w dst base origOff delta =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg base = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg base :=
      hgetReg base (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs base))
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [execFastWinLoad_eq_load _ _ (hv_win st2 ws hR.valid2) w base origOff delta,
        execFastWinLoad_eq_load _ _ (hv_win st1 ws hR.valid1) w base origOff delta]
    have hldEq : (if p1.cfg.enableStackFrameGaps then
                    ({ st2.vm with cu := st2.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
                      (({ st2.vm with cu := st2.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                  else
                    ({ st2.vm with cu := st2.vm.cu - 1 }).mem.load w
                      (({ st2.vm with cu := st2.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)) =
                 (if p1.cfg.enableStackFrameGaps then
                    ({ st1.vm with cu := st1.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
                      (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                  else
                    ({ st1.vm with cu := st1.vm.cu - 1 }).mem.load w
                      (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)) := by
      rw [h1]; change (if _ then st2.vm.mem.loadWithCfg _ _ _ else st2.vm.mem.load _ _) = _; rw [hR.memEq]
    rw [hldEq]
    cases (if p1.cfg.enableStackFrameGaps then
             ({ st1.vm with cu := st1.vm.cu - 1 }).mem.loadWithCfg p1.cfg w
               (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
           else
             ({ st1.vm with cu := st1.vm.cu - 1 }).mem.load w
               (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)) with
    | none =>
      exact ⟨rfl, by simp [loadFaultVm, hR.pcEq], by simp [loadFaultVm, hR.cuEq],
             by simp [loadFaultVm, hR.framesEq], by simp [loadFaultVm, hR.memEq], fun h => by cases h⟩
    | some v => exact liveRel_setReg_cont hR hcold1 dst v 1 hliveOut hwin
  | fastWinStoreReg ws w base src origOff delta =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have huse := maskSub_slotReq_use hlive
      (maskSub_and_allRegs_or (regBit_and_allRegs base) (regBit_and_allRegs src))
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg base = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg base :=
      hgetReg base (fun _ => maskSub_trans (regBit_subset_or_left _ _) huse)
    have h2 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg src = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg src :=
      hgetReg src (fun _ => maskSub_trans (regBit_subset_or_right _ _) huse)
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [execFastWinStore_eq_store _ _ (hv_win st2 ws hR.valid2) w base origOff delta _,
        execFastWinStore_eq_store _ _ (hv_win st1 ws hR.valid1) w base origOff delta _]
    have hstoEq2 : (if p1.cfg.enableStackFrameGaps then
                      ({ st2.vm with cu := st2.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                        (({ st2.vm with cu := st2.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                        (({ st2.vm with cu := st2.vm.cu - 1 }).getReg src)
                    else
                      ({ st2.vm with cu := st2.vm.cu - 1 }).mem.store w
                        (({ st2.vm with cu := st2.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                        (({ st2.vm with cu := st2.vm.cu - 1 }).getReg src)) =
                   ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                     (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                     (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) := by
      rw [h1, h2]; change (if _ then st2.vm.mem.storeWithCfg _ _ _ _ else st2.vm.mem.store _ _ _) = st1.vm.mem.storeWithCfg _ _ _ _
      rw [hR.memEq]; unfold GuestMem.storeWithCfg; split <;> simp_all
    have hstoEq1 : (if p1.cfg.enableStackFrameGaps then
                      ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src)
                    else
                      ({ st1.vm with cu := st1.vm.cu - 1 }).mem.store w
                        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src)) =
                   ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                     (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
                     (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) := by
      unfold GuestMem.storeWithCfg; split <;> simp_all
    rw [hstoEq2, hstoEq1]
    cases hs : ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg src) with
    | none =>
      exact ⟨rfl, by simp [storeFaultVm, hR.pcEq], by simp [storeFaultVm, hR.cuEq],
             by simp [storeFaultVm, hR.framesEq], by simp [storeFaultVm, hR.memEq], fun h => by cases h⟩
    | some mem' => exact liveRel_store_cont hR hcold1 w _ _ mem' 1 hs hliveOut hwin
  | fastWinStoreImm ws w base origOff delta imm =>
    unfold slotLiveReq liveSlotUseDef at hlive; rw [hop] at hlive
    simp only [IrOpView.slotSpan] at hlive
    have hliveOut : maskSub (getSlotLive live p1.numSlots (st1.vm.pc + 1))
        (getSlotLive live p1.numSlots st1.vm.pc) := by
      have h := maskSub_slotReq_out hlive (getSlotLive_and_allRegs _ _ _)
      rwa [maskSub_and_not_zero] at h
    have h1 : ({ st2.vm with cu := st2.vm.cu - 1 }).getReg base = ({ st1.vm with cu := st1.vm.cu - 1 }).getReg base :=
      hgetReg base (fun _ => maskSub_slotReq_use hlive (regBit_and_allRegs base))
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfgEq, Bool.false_and]
    rw [execFastWinStore_eq_store _ _ (hv_win st2 ws hR.valid2) w base origOff delta _,
        execFastWinStore_eq_store _ _ (hv_win st1 ws hR.valid1) w base origOff delta _]
    have hstoEq2 : (if p1.cfg.enableStackFrameGaps then
                      ({ st2.vm with cu := st2.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                        (({ st2.vm with cu := st2.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) (sext32To64 imm)
                    else
                      ({ st2.vm with cu := st2.vm.cu - 1 }).mem.store w
                        (({ st2.vm with cu := st2.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) (sext32To64 imm)) =
                   ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                     (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) (sext32To64 imm) := by
      rw [h1]; change (if _ then st2.vm.mem.storeWithCfg _ _ _ _ else st2.vm.mem.store _ _ _) = st1.vm.mem.storeWithCfg _ _ _ _
      rw [hR.memEq]; unfold GuestMem.storeWithCfg; split <;> simp_all
    have hstoEq1 : (if p1.cfg.enableStackFrameGaps then
                      ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) (sext32To64 imm)
                    else
                      ({ st1.vm with cu := st1.vm.cu - 1 }).mem.store w
                        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) (sext32To64 imm)) =
                   ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
                     (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) (sext32To64 imm) := by
      unfold GuestMem.storeWithCfg; split <;> simp_all
    rw [hstoEq2, hstoEq1]
    cases hs : ({ st1.vm with cu := st1.vm.cu - 1 }).mem.storeWithCfg p1.cfg w
        (({ st1.vm with cu := st1.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) (sext32To64 imm) with
    | none =>
      exact ⟨rfl, by simp [storeFaultVm, hR.pcEq], by simp [storeFaultVm, hR.cuEq],
             by simp [storeFaultVm, hR.framesEq], by simp [storeFaultVm, hR.memEq], fun h => by cases h⟩
    | some mem' => exact liveRel_store_cont hR hcold1 w _ _ mem' 1 hs hliveOut hwin
  | _ => exact False.elim hkind

/-- **Universal Untouched-Op Congruence (`liveStep_untouched_op`):**
    For any active non-cold slot `pc < p1.numSlots` where `p2.getSlot pc = p1.getSlot pc`
    (not `.macroOp`/`.fusedCmpBranch`), `stepPackedIr` preserves `LiveRel` in lockstep! -/
theorem liveStep_untouched_op {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {exitMask : UInt16} {live : ByteArray} {wsSpec : WinSpecFn}
    {s2 s1 : PackedIrState}
    (hhdr : MacroHeaderEq p2 p1 fl.hasCallReg)
    (hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty))
    (hsys : SyscallPcWf sys)
    (hfl : fl = scanProgFlags p1)
    (hnoMacro : fl.hasMacroOp = false)
    (hexit : (fl.hasIntCalls = false → exitMask = exitUseMask) ∧
             (fl.hasIntCalls = true → exitMask = 0x003F))
    (hcu : ¬ s1.vm.cu ≤ 0)
    (hpc : s1.vm.pc < p1.numSlots)
    (hcold : ¬ (s1.coldMidBlock && !p1.isLeader s1.vm.pc) = true)
    (hlive : maskSub (slotLiveReq p1 exitMask live s1.vm.pc) (getSlotLive live p1.numSlots s1.vm.pc))
    (hR0 : LiveRel p1 fl live wsSpec s2 s1)
    (hsame : p2.getSlot s1.vm.pc = p1.getSlot s1.vm.pc)
    (hwin : WinStepOk wsSpec s1.vm.pc (p1.getSlot s1.vm.pc)) :
    PackedStepSim p2 p1 sys (LiveRel p1 fl live wsSpec) s2 s1 := by
  apply packedStepSim_of_lockstep
  have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR0.cuEq ▸ h)
  have hpc2 : s2.vm.pc < p2.numSlots := by rw [hR0.pcEq, hhdr.numSlotsEq]; exact hpc
  have hcold2 : ¬ (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
    cases hcr : fl.hasCallReg with
    | false =>
      have hc1 : s1.coldMidBlock = false := hR0.noCold hcr
      rw [hR0.coldEq, hc1]; simp
    | true =>
      rw [hR0.coldEq, hR0.pcEq, hhdr.isLeader_eq hcr]; exact hcold
  rw [stepPackedIr_normal p2 sys s2 hcu2 hpc2 hcold2,
      stepPackedIr_normal p1 sys s1 hcu hpc hcold]
  have hslot2 : p2.getSlot s2.vm.pc = p1.getSlot s1.vm.pc := by rw [hR0.pcEq]; exact hsame
  rw [hslot2]
  have hR := liveRel_clearCold hR0
  have hnoM := scanProgFlags_noMacroOp (hfl ▸ hnoMacro) hpc
  cases hop : p1.getSlot s1.vm.pc with
  | empty | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | endian _ _ | lddw _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
    exact liveStep_op_alu_mem (sys := sys) _ hhdr hR rfl hop hlive (hop ▸ hwin) trivial
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | callImm _ | callSyscall _ | callReg _ | exit =>
    exact liveStep_op_ctrl (st2 := { s2 with coldMidBlock := false }) (st1 := { s1 with coldMidBlock := false })
      _ hhdr hemp hsys hfl hexit hpc hR rfl hop hlive trivial
  | nop _ | frameBump _ | fastFrameLoad _ _ _ | fastFrameStoreReg _ _ _
  | fastFrameStoreImm _ _ _ | checkedWindow _ _ _ _ _
  | fastWinLoad _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    exact liveStep_op_fast (sys := sys) _ hhdr hR rfl hop hlive (hop ▸ hwin) trivial
  | fusedCmpBranch b1 b2 op c d s o i1 i2 =>
    exact absurd hop (hnoM.2 b1 b2 op c d s o i1 i2)
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    exact absurd hop (hnoM.1 k sp ct ca r0 r1 r2 r3 a0 a1)

#trjitt_verify_axioms liveRel_clearCold
#trjitt_verify_axioms liveStep_boundary_or_cold
#trjitt_verify_axioms liveStep_untouched_op
#trjitt_verify_axioms readU16LE_writeU16LE_self
#trjitt_verify_axioms readU16LE_writeU16LE_disjoint
#trjitt_verify_axioms computeVerifiedLiveness_sound
#trjitt_verify_axioms winFact_load_eq_loadWithCfg
#trjitt_verify_axioms winFact_store_eq_storeWithCfg
#trjitt_verify_axioms sim_stepMacroCond
#trjitt_verify_axioms udiv64_pos_imm_sext
#trjitt_verify_axioms jmpCond_invert_evalJcc64

end Trjitt.Ir
