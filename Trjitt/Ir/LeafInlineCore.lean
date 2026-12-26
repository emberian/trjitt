-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.OpMeta
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.OperandWf
import Trjitt.Ir.FrameOps
import Trjitt.Ir.TailsWf
import Trjitt.Ir.RodataFold

/-!
# Interprocedural Acyclic Caller-Frame Provenance & Leaf Summary Pass (`Trjitt.Ir.LeafInlineCore`)

Target-independent `O(N)` unboxed interprocedural stack-provenance, pointer spill-reload, and
acyclic leaf-helper summary pass (`leafInlinePass : VerifiedPackedPass packedSemantics.runFuel`),
factored with zero backend or `ExportsProved` imports so `Trjitt.Ir.FusedPipeline` can run it
ahead of `optimizePackedForwardWin`.

1. **Unified Algebraic Coordinate Shift (`r10_callee = r10_caller + callFrameBump`):**
   - Tracks caller-frame pointers `r = r10 + δ`, 64-bit constants `Const c`, register copies
     `Copy src`, and an unboxed 8-entry `r10`-relative `.b8` stack-slot table (`Frame δ`,
     `Const c`, `Reg src`).
   - Across `.callImm tgt`, shifts caller `Frame δ` and `[r10 + disp]` facts into the callee's
     coordinate frame by `-callFrameBumpInt` (`enterCalleeEnv`), tracks pointer spill-reloads
     inside the callee (`stx .b8 [r10 + sOff], r_arg; ...; ldx .b8 r_tmp, [r10 + sOff]`), and
     transfers acyclic leaf-helper summaries (`LeafSummary` / `exitReturnEnv`) back to `callPc + 1`.
2. **Total Linear Certificate Checker (`planCallerFrame`, `checkCallerFrame`, `checkedCallerFrame`):**
   - Verifies reachability closure, intra-procedural `transferEnv` entailment, interprocedural
     `enterCalleeEnv` and `LeafSummary` / `exitReturnEnv` entailment, and `.callReg`-freedom in
     `O(numSlots)` time, falling back cleanly to `CallerFramePlan.empty` (`checkCallerFrame = true`).
3. **In-Place 1-Slot Rewrites (`LeafSlotRel`):**
   - Forwards known `[r10 + newOff] = Reg r_src` `.b8` loads directly to `.alu64Reg .mov dst r_src`
     (`0` memory loads), folds known `[r10 + newOff] = Const c` `.b8` loads via `foldConstLoadOp`,
     and rebases `Frame δ` `.ldx` / `.stx` / `.stImm` accesses directly to base register `r10`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.LeafInline

open Trjitt.Sbpf
open Trjitt.Ir

/-! ## 0. Total Range & Macro-Tail Combinators -/

@[inline] def forRangeGo {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | rem + 1, i, acc => forRangeGo f rem (i + 1) (f i acc)

@[inline] def forRange {α : Type} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  forRangeGo f n 0 init

@[inline] def forRangeFrom {α : Type} (start stop : Nat) (init : α) (f : Nat → α → α) : α :=
  forRangeGo f (stop - start) start init

theorem forRangeGo_all_true (P : Nat → Bool) :
    ∀ (rem start : Nat) (acc : Bool),
      forRangeGo (fun i b => b && P i) rem start acc = true →
      acc = true ∧ ∀ k, start ≤ k → k < start + rem → P k = true
  | 0, _, acc, h => ⟨h, fun _ h1 h2 => by omega⟩
  | rem + 1, start, acc, h => by
    unfold forRangeGo at h
    obtain ⟨hacc1, hrest⟩ := forRangeGo_all_true P rem (start + 1) (acc && P start) h
    simp only [Bool.and_eq_true] at hacc1
    refine ⟨hacc1.1, fun k hk1 hk2 => ?_⟩
    by_cases he : k = start
    · subst he; exact hacc1.2
    · exact hrest k (by omega) (by omega)

theorem forRange_all_true (n : Nat) (P : Nat → Bool)
    (h : forRange n true (fun i b => b && P i) = true) :
    ∀ k < n, P k = true := by
  intro k hk
  exact (forRangeGo_all_true P n 0 true h).2 k (Nat.zero_le k) (by omega)

/-- Whether slot `q` lies inside `[pc + 1, pc + (p.getSlot pc).tailLen)` of a tail-reading macro. -/
def inMacroTail (p : PackedIrProg) (q : Nat) : Bool :=
  forRange 15 false fun i acc =>
    let d := i + 1
    acc || (decide (d ≤ q) && decide (d < (p.getSlot (q - d)).tailLen))

theorem inMacroTail_true_of_tail {p : PackedIrProg} {pc k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k < (p.getSlot pc).tailLen) :
    inMacroTail p (pc + k) = true := by
  have hmax : (p.getSlot pc).tailLen ≤ 16 := by
    unfold IrOpView.tailLen
    generalize p.getSlot pc = op0
    cases op0 <;> try simp
    rename_i kind _ _ _ _ _ _ _ _ _
    cases kind <;> simp
  have hk15 : k - 1 < 15 := by omega
  unfold inMacroTail
  suffices ∀ rem start acc,
      start ≤ k - 1 → k - 1 < start + rem →
      forRangeGo (fun i a =>
        let d := i + 1
        a || (decide (d ≤ pc + k) && decide (d < (p.getSlot (pc + k - d)).tailLen)))
        rem start acc = true from
    this 15 0 false (Nat.zero_le _) hk15
  intro rem
  induction rem with
  | zero => intro start _ h1 h2; omega
  | succ r ih =>
    intro start acc h1 h2
    unfold forRangeGo
    by_cases he : start = k - 1
    · subst he
      have hd : k - 1 + 1 = k := by omega
      have hsub : pc + k - k = pc := by omega
      have hle : k ≤ pc + k := by omega
      have htrue : (acc || (decide (k - 1 + 1 ≤ pc + k) &&
          decide (k - 1 + 1 < (p.getSlot (pc + k - (k - 1 + 1))).tailLen))) = true := by
        rw [hd, hsub]; simp [hle, hk2]
      rw [htrue]
      suffices ∀ m s,
          forRangeGo (fun i a =>
            let d := i + 1
            a || (decide (d ≤ pc + k) && decide (d < (p.getSlot (pc + k - d)).tailLen)))
            m s true = true from this r (k - 1 + 1)
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m' ihm => intro s; unfold forRangeGo; simp [ihm (s + 1)]
    · exact ih (start + 1) _ (by omega) (by omega)

private theorem aluOp_eq_of_beq {a b : AluOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem memWidth_eq_of_beq {a b : MemWidth} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-! ## 1. Pure-Kernel `sextInt64`, `Int16`, `Int32`, & `callFrameBumpInt` Algebra -/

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

theorem sextInt64_natCast (n : Nat) : sextInt64 (n : Int) = n.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n
  rw [BitVec.ofInt_natCast]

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

@[inline] def fitsI16 (x : Int) : Bool :=
  decide (-32768 ≤ x) && decide (x ≤ 32767)

@[inline] def fitsI32 (x : Int) : Bool :=
  decide (-2147483648 ≤ x) && decide (x ≤ 2147483647)

theorem fitsI16_toInt {x : Int} (h : fitsI16 x = true) : (Int16.ofInt x).toInt = x := by
  simp only [fitsI16, Bool.and_eq_true, decide_eq_true_eq] at h
  exact int16_toInt_ofInt h.1 h.2

theorem fitsI32_toInt {x : Int} (h : fitsI32 x = true) : (Int32.ofInt x).toInt = x := by
  simp only [fitsI32, Bool.and_eq_true, decide_eq_true_eq] at h
  exact int32_toInt_ofInt h.1 h.2

/-- Signed integer frame-pointer bump corresponding identically to `callFrameBump ver cfg`. -/
@[inline] def callFrameBumpInt (ver : Version) (cfg : AgaveConfig) : Int :=
  if ver.manualStackFrameBump then 0
  else if cfg.enableStackFrameGaps then ((2 * cfg.stackFrameSize : Nat) : Int)
  else (cfg.stackFrameSize : Int)

theorem sextInt64_callFrameBumpInt (ver : Version) (cfg : AgaveConfig) :
    sextInt64 (callFrameBumpInt ver cfg) = callFrameBump ver cfg := by
  unfold callFrameBumpInt callFrameBump
  split
  · rfl
  · split
    · exact sextInt64_natCast (2 * cfg.stackFrameSize)
    · exact sextInt64_natCast cfg.stackFrameSize

/-! ## 2. Unboxed Abstract State (`RegFact`, `RegBank`, `SlotFact`, `SlotTable`, `SlotEnv`) -/

/-- Unboxed abstract fact for one register (`0` = Top, `1` = `r10 + off`, `2` = `Const cst`,
    `3` = `Copy reg` with `reg < 10`). -/
structure RegFact where
  tag : UInt8  := 0
  reg : UInt8  := 0
  off : Int32  := 0
  cst : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited

instance : BEq RegFact := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq RegFact where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace RegFact

@[inline] def top : RegFact := {}
@[inline] def frame (off : Int32) : RegFact := { tag := 1, off := off }
@[inline] def const (c : UInt64) : RegFact := { tag := 2, cst := c }
@[inline] def copy (r : UInt8) : RegFact := { tag := 3, reg := r }

@[inline] def wf (f : RegFact) : Bool :=
  f.tag == 0 || f.tag == 1 || f.tag == 2 || (f.tag == 3 && decide (f.reg.toNat < 10))

def Holds (vm : VmState) (val : UInt64) (f : RegFact) : Prop :=
  if f.tag == 0 then True
  else if f.tag == 1 then val = vm.getReg 10 + sextInt64 f.off.toInt
  else if f.tag == 2 then val = f.cst
  else if f.tag == 3 then f.reg.toNat < 10 ∧ val = vm.getReg f.reg
  else False

theorem holds_top (vm : VmState) (val : UInt64) : Holds vm val {} := trivial

theorem holds_of_frame {vm : VmState} {val : UInt64} {off : Int32}
    (h : val = vm.getReg 10 + sextInt64 off.toInt) : Holds vm val (frame off) := by
  unfold Holds frame; simpa using h

theorem holds_of_const {vm : VmState} {val c : UInt64}
    (h : val = c) : Holds vm val (const c) := by
  unfold Holds const; simpa using h

theorem holds_of_copy {vm : VmState} {val : UInt64} {r : UInt8}
    (hr : r.toNat < 10) (h : val = vm.getReg r) : Holds vm val (copy r) := by
  unfold Holds copy; simpa using ⟨hr, h⟩

theorem elim_tag1 {vm : VmState} {val : UInt64} {f : RegFact}
    (ht : (f.tag == 1) = true) (h : Holds vm val f) :
    val = vm.getReg 10 + sextInt64 f.off.toInt := by
  have he : f.tag = 1 := beq_iff_eq.mp ht
  unfold Holds at h; rw [he] at h; simpa using h

theorem elim_tag2 {vm : VmState} {val : UInt64} {f : RegFact}
    (ht : (f.tag == 2) = true) (h : Holds vm val f) : val = f.cst := by
  have he : f.tag = 2 := beq_iff_eq.mp ht
  unfold Holds at h; rw [he] at h; simpa using h

theorem elim_tag3 {vm : VmState} {val : UInt64} {f : RegFact}
    (ht : (f.tag == 3) = true) (h : Holds vm val f) :
    f.reg.toNat < 10 ∧ val = vm.getReg f.reg := by
  have he : f.tag = 3 := beq_iff_eq.mp ht
  unfold Holds at h; rw [he] at h; simpa using h

theorem holds_frame0 (vm : VmState) : Holds vm (vm.getReg 10) (frame 0) :=
  holds_of_frame (by change vm.getReg 10 = vm.getReg 10 + sextInt64 0; rw [sextInt64_zero, UInt64.add_zero])

theorem holds_congr_regs {vm1 vm2 : VmState} {val : UInt64} {f : RegFact}
    (h : Holds vm1 val f) (hregs : vm2.regs = vm1.regs) : Holds vm2 val f := by
  unfold Holds VmState.getReg at h ⊢
  rwa [hregs]

end RegFact

/-- Flat 10-register bank (`r0..r9`) with zero inner heap array allocation. -/
structure RegBank where
  r0 : RegFact := {}
  r1 : RegFact := {}
  r2 : RegFact := {}
  r3 : RegFact := {}
  r4 : RegFact := {}
  r5 : RegFact := {}
  r6 : RegFact := {}
  r7 : RegFact := {}
  r8 : RegFact := {}
  r9 : RegFact := {}
  deriving Repr, DecidableEq, Inhabited

namespace RegBank

@[inline] def get (b : RegBank) : Reg → RegFact
  | 0 => b.r0 | 1 => b.r1 | 2 => b.r2 | 3 => b.r3 | 4 => b.r4
  | 5 => b.r5 | 6 => b.r6 | 7 => b.r7 | 8 => b.r8 | 9 => b.r9
  | _ => {}

@[inline] def set (b : RegBank) (r : Reg) (f : RegFact) : RegBank :=
  match r with
  | 0 => { b with r0 := f } | 1 => { b with r1 := f }
  | 2 => { b with r2 := f } | 3 => { b with r3 := f }
  | 4 => { b with r4 := f } | 5 => { b with r5 := f }
  | 6 => { b with r6 := f } | 7 => { b with r7 := f }
  | 8 => { b with r8 := f } | 9 => { b with r9 := f }
  | _ => b

@[inline] def map (fn : Reg → RegFact → RegFact) (b : RegBank) : RegBank where
  r0 := fn 0 b.r0
  r1 := fn 1 b.r1
  r2 := fn 2 b.r2
  r3 := fn 3 b.r3
  r4 := fn 4 b.r4
  r5 := fn 5 b.r5
  r6 := fn 6 b.r6
  r7 := fn 7 b.r7
  r8 := fn 8 b.r8
  r9 := fn 9 b.r9

private theorem reg_lt10_cases (r : Reg) (h : r.toNat < 10) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
  have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨
         r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 := by omega
  rcases this with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact .inl (UInt8.toNat_inj.mp h0)
  · exact .inr (.inl (UInt8.toNat_inj.mp h1))
  · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h2)))
  · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h3))))
  · exact .inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h4)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h5))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h6)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h7))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h8)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (UInt8.toNat_inj.mp h9)))))))))

theorem get_empty (r : Reg) : ({} : RegBank).get r = {} := by
  by_cases h : r.toNat < 10
  · rcases reg_lt10_cases r h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · unfold get
    split <;> rfl

theorem get_set_self (b : RegBank) (r : Reg) (f : RegFact) (hr : r.toNat < 10) :
    (b.set r f).get r = f := by
  rcases reg_lt10_cases r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem get_set_ne (b : RegBank) (d r : Reg) (f : RegFact) (hne : r ≠ d) :
    (b.set d f).get r = b.get r := by
  by_cases hd : d.toNat < 10
  · by_cases hr : r.toNat < 10
    · rcases reg_lt10_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases reg_lt10_cases r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd rfl hne
    · rcases reg_lt10_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold set get; split <;> first | rfl | (exfalso; apply hr; decide))
  · have hset : b.set d f = b := by
      unfold set; split <;> first | rfl | (exfalso; apply hd; decide)
    rw [hset]

theorem get_map (fn : Reg → RegFact → RegFact) (b : RegBank) (r : Reg) (hr : r.toNat < 10) :
    (b.map fn).get r = fn r (b.get r) := by
  rcases reg_lt10_cases r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end RegBank

/-- Unboxed 8-byte `r10`-relative stack-slot fact (`[r10 + off]`):
    `tag = 0` (Empty), `tag = 1` (`Frame fOff`), `tag = 2` (`Const cst`), `tag = 3` (`Reg reg`). -/
structure SlotFact where
  tag  : UInt8  := 0
  reg  : UInt8  := 0
  off  : Int16  := 0
  fOff : Int32  := 0
  cst  : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited

instance : BEq SlotFact := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq SlotFact where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace SlotFact

@[inline] def empty : SlotFact := {}

@[inline] def wf (sf : SlotFact) : Bool :=
  sf.tag == 0 || sf.tag == 1 || sf.tag == 2 || (sf.tag == 3 && decide (sf.reg.toNat < 10))

def Holds (cfg : AgaveConfig) (vm : VmState) (sf : SlotFact) : Prop :=
  let addr := vm.getReg 10 + sextInt64 sf.off.toInt
  if sf.tag == 0 then True
  else if sf.tag == 1 then
    vm.mem.loadWithCfg cfg .b8 addr = some (vm.getReg 10 + sextInt64 sf.fOff.toInt)
  else if sf.tag == 2 then
    vm.mem.loadWithCfg cfg .b8 addr = some sf.cst
  else if sf.tag == 3 then
    sf.reg.toNat < 10 ∧ vm.mem.loadWithCfg cfg .b8 addr = some (vm.getReg sf.reg)
  else False

theorem holds_empty (cfg : AgaveConfig) (vm : VmState) : Holds cfg vm {} := trivial

theorem holds_of_frame {cfg : AgaveConfig} {vm : VmState} {off : Int16} {fOff : Int32}
    (h : vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) =
         some (vm.getReg 10 + sextInt64 fOff.toInt)) :
    Holds cfg vm { tag := 1, off := off, fOff := fOff } := by
  unfold Holds; simpa using h

theorem holds_of_const {cfg : AgaveConfig} {vm : VmState} {off : Int16} {c : UInt64}
    (h : vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) = some c) :
    Holds cfg vm { tag := 2, off := off, cst := c } := by
  unfold Holds; simpa using h

theorem holds_of_reg {cfg : AgaveConfig} {vm : VmState} {off : Int16} {r : UInt8}
    (hr : r.toNat < 10)
    (h : vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) = some (vm.getReg r)) :
    Holds cfg vm { tag := 3, off := off, reg := r } := by
  unfold Holds; simpa using ⟨hr, h⟩

theorem elim_tag1 {cfg : AgaveConfig} {vm : VmState} {sf : SlotFact}
    (ht : (sf.tag == 1) = true) (h : Holds cfg vm sf) :
    vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 sf.off.toInt) =
      some (vm.getReg 10 + sextInt64 sf.fOff.toInt) := by
  have he : sf.tag = 1 := beq_iff_eq.mp ht
  unfold Holds at h; rw [he] at h; simpa using h

theorem elim_tag2 {cfg : AgaveConfig} {vm : VmState} {sf : SlotFact}
    (ht : (sf.tag == 2) = true) (h : Holds cfg vm sf) :
    vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 sf.off.toInt) = some sf.cst := by
  have he : sf.tag = 2 := beq_iff_eq.mp ht
  unfold Holds at h; rw [he] at h; simpa using h

theorem elim_tag3 {cfg : AgaveConfig} {vm : VmState} {sf : SlotFact}
    (ht : (sf.tag == 3) = true) (h : Holds cfg vm sf) :
    sf.reg.toNat < 10 ∧
    vm.mem.loadWithCfg cfg .b8 (vm.getReg 10 + sextInt64 sf.off.toInt) = some (vm.getReg sf.reg) := by
  have he : sf.tag = 3 := beq_iff_eq.mp ht
  unfold Holds at h; rw [he] at h; simpa using h

theorem holds_congr {cfg : AgaveConfig} {vm1 vm2 : VmState} {sf : SlotFact}
    (h : Holds cfg vm1 sf) (hregs : vm2.regs = vm1.regs) (hmem : vm2.mem = vm1.mem) :
    Holds cfg vm2 sf := by
  unfold Holds VmState.getReg at h ⊢
  rwa [hregs, hmem]

end SlotFact

/-- Unboxed 8-entry `r10`-relative `.b8` stack-slot table (`0` `Array (Option ...)`!). -/
structure SlotTable where
  s0 : SlotFact := {}
  s1 : SlotFact := {}
  s2 : SlotFact := {}
  s3 : SlotFact := {}
  s4 : SlotFact := {}
  s5 : SlotFact := {}
  s6 : SlotFact := {}
  s7 : SlotFact := {}
  deriving Repr, DecidableEq, Inhabited

namespace SlotTable

@[inline] def get (t : SlotTable) : UInt8 → SlotFact
  | 0 => t.s0 | 1 => t.s1 | 2 => t.s2 | 3 => t.s3
  | 4 => t.s4 | 5 => t.s5 | 6 => t.s6 | 7 => t.s7
  | _ => {}

@[inline] def set (t : SlotTable) (idx : UInt8) (sf : SlotFact) : SlotTable :=
  match idx with
  | 0 => { t with s0 := sf } | 1 => { t with s1 := sf }
  | 2 => { t with s2 := sf } | 3 => { t with s3 := sf }
  | 4 => { t with s4 := sf } | 5 => { t with s5 := sf }
  | 6 => { t with s6 := sf } | 7 => { t with s7 := sf }
  | _ => t

@[inline] def map (fn : SlotFact → SlotFact) (t : SlotTable) : SlotTable where
  s0 := fn t.s0
  s1 := fn t.s1
  s2 := fn t.s2
  s3 := fn t.s3
  s4 := fn t.s4
  s5 := fn t.s5
  s6 := fn t.s6
  s7 := fn t.s7

private theorem idx_lt8_cases (i : UInt8) (h : i.toNat < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
         i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
  rcases this with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact .inl (UInt8.toNat_inj.mp h0)
  · exact .inr (.inl (UInt8.toNat_inj.mp h1))
  · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h2)))
  · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h3))))
  · exact .inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h4)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h5))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h6)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (UInt8.toNat_inj.mp h7)))))))

theorem get_empty (i : UInt8) : ({} : SlotTable).get i = {} := by
  by_cases h : i.toNat < 8
  · rcases idx_lt8_cases i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · unfold get; split <;> rfl

theorem get_set_self (t : SlotTable) (i : UInt8) (sf : SlotFact) (hi : i.toNat < 8) :
    (t.set i sf).get i = sf := by
  rcases idx_lt8_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem get_set_ne (t : SlotTable) (d i : UInt8) (sf : SlotFact) (hne : i ≠ d) :
    (t.set d sf).get i = t.get i := by
  by_cases hd : d.toNat < 8
  · by_cases hi : i.toNat < 8
    · rcases idx_lt8_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases idx_lt8_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd rfl hne
    · rcases idx_lt8_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold set get; split <;> first | rfl | (exfalso; apply hi; decide))
  · have hset : t.set d sf = t := by
      unfold set; split <;> first | rfl | (exfalso; apply hd; decide)
    rw [hset]

theorem get_map (fn : SlotFact → SlotFact) (t : SlotTable) (i : UInt8) (hi : i.toNat < 8) :
    (t.map fn).get i = fn (t.get i) := by
  rcases idx_lt8_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Find the first active `SlotFact` at `r10 + off` (`{}` if none). -/
def findOff (t : SlotTable) (off : Int16) : SlotFact :=
  forRange 8 ({} : SlotFact) fun k acc =>
    if acc.tag != 0 then acc
    else
      let sf := t.get k.toUInt8
      if sf.tag != 0 && sf.off == off then sf else {}

theorem findOff_sound {cfg : AgaveConfig} {vm : VmState} (t : SlotTable) (off : Int16)
    (ht : ∀ i : UInt8, i.toNat < 8 → SlotFact.Holds cfg vm (t.get i)) :
    (t.findOff off).tag = 0 ∨
    ((t.findOff off).off = off ∧ SlotFact.Holds cfg vm (t.findOff off)) := by
  unfold findOff forRange
  suffices ∀ rem start (acc : SlotFact),
      start + rem ≤ 8 →
      (acc.tag = 0 ∨ (acc.off = off ∧ SlotFact.Holds cfg vm acc)) →
      let res := forRangeGo (fun k a =>
        if a.tag != 0 then a
        else
          let sf := t.get k.toUInt8
          if sf.tag != 0 && sf.off == off then sf else {}) rem start acc
      res.tag = 0 ∨ (res.off = off ∧ SlotFact.Holds cfg vm res) from
    this 8 0 {} (by decide) (.inl rfl)
  intro rem
  induction rem with
  | zero => intro _ acc _ hacc; exact hacc
  | succ r ih =>
    intro start acc hle hacc
    unfold forRangeGo
    refine ih (start + 1) _ (by omega) ?_
    by_cases ha : (acc.tag != 0) = true
    · simp only [ha, ↓reduceIte]
      rcases hacc with h0 | hok
      · rw [h0] at ha; cases ha
      · exact .inr hok
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hhit
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hhit
        have h256 : start < 256 := by omega
        have hlt8 : start.toUInt8.toNat < 8 := by
          rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
          omega
        exact .inr ⟨hhit.2, ht start.toUInt8 hlt8⟩
      · exact .inl rfl

/-- Choose a free slot index `0..7` (or `0` if full) for inserting a new `.b8` slot fact. -/
def chooseInsertIdx (t : SlotTable) : UInt8 :=
  let found := forRange 8 (8 : Nat) fun k acc =>
    if acc < 8 then acc
    else if (t.get k.toUInt8).tag == 0 then k else 8
  if found < 8 then found.toUInt8 else 0

theorem chooseInsertIdx_lt (t : SlotTable) : (t.chooseInsertIdx).toNat < 8 := by
  unfold chooseInsertIdx
  generalize (forRange 8 (8 : Nat) fun k acc =>
    if acc < 8 then acc
    else if (t.get k.toUInt8).tag == 0 then k else 8) = found
  dsimp only
  split
  · rename_i hlt
    have h256 : found < 256 := by omega
    rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
    exact hlt
  · decide

@[inline] def insertFact (t : SlotTable) (sf : SlotFact) : SlotTable :=
  if sf.tag == 0 then t else t.set t.chooseInsertIdx sf

theorem insertFact_holds {cfg : AgaveConfig} {vm : VmState} (t : SlotTable) (sf : SlotFact)
    (ht : ∀ i : UInt8, i.toNat < 8 → SlotFact.Holds cfg vm (t.get i))
    (hsf : SlotFact.Holds cfg vm sf) :
    ∀ i : UInt8, i.toNat < 8 → SlotFact.Holds cfg vm ((t.insertFact sf).get i) := by
  intro i hi
  unfold insertFact
  split
  · exact ht i hi
  · by_cases he : i = t.chooseInsertIdx
    · subst he; rw [get_set_self _ _ _ t.chooseInsertIdx_lt]; exact hsf
    · rw [get_set_ne _ _ _ _ he]; exact ht i hi

end SlotTable

/-- Per-slot abstract caller-frame & pointer spill-reload environment. -/
structure SlotEnv where
  regs  : RegBank   := {}
  slots : SlotTable := {}
  deriving Repr, DecidableEq, Inhabited

instance : BEq SlotEnv := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq SlotEnv where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace SlotEnv

@[inline] def top : SlotEnv := {}

/-- Read register fact for `r` (`r10` is canonically `Frame 0`). -/
@[inline] def getReg (env : SlotEnv) (r : Reg) : RegFact :=
  if r == 10 then RegFact.frame 0 else env.regs.get r

def Holds (cfg : AgaveConfig) (vm : VmState) (env : SlotEnv) : Prop :=
  (∀ r : Reg, r.toNat < 10 → RegFact.Holds vm (vm.getReg r) (env.regs.get r)) ∧
  (∀ i : UInt8, i.toNat < 8 → SlotFact.Holds cfg vm (env.slots.get i))

theorem holds_top (cfg : AgaveConfig) (vm : VmState) : top.Holds cfg vm :=
  ⟨fun r _ => by dsimp only [top]; rw [RegBank.get_empty]; trivial,
   fun i _ => by dsimp only [top]; rw [SlotTable.get_empty]; trivial⟩

theorem holds_congr {cfg : AgaveConfig} {vm1 vm2 : VmState} {env : SlotEnv}
    (h : env.Holds cfg vm1) (hregs : vm2.regs = vm1.regs) (hmem : vm2.mem = vm1.mem) :
    env.Holds cfg vm2 := by
  have hget : ∀ r, vm2.getReg r = vm1.getReg r := fun r => by unfold VmState.getReg; rw [hregs]
  exact ⟨fun r hr => by rw [hget r]; exact RegFact.holds_congr_regs (h.1 r hr) hregs,
         fun i hi => SlotFact.holds_congr (h.2 i hi) hregs hmem⟩

theorem getReg_holds {cfg : AgaveConfig} {vm : VmState} {env : SlotEnv}
    (h : env.Holds cfg vm) (r : Reg) : RegFact.Holds vm (vm.getReg r) (env.getReg r) := by
  unfold getReg
  by_cases h10 : (r == 10) = true
  · simp only [h10, ↓reduceIte]
    rw [beq_iff_eq.mp h10]
    exact RegFact.holds_frame0 vm
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : r.toNat < 10
    · exact h.1 r hlt
    · have hemp : env.regs.get r = {} := by
        unfold RegBank.get; split <;> first | rfl | (exfalso; apply hlt; decide)
      rw [hemp]; trivial

end SlotEnv

/-! ## 3. Entailment, Lattice Meet, & Intra-Procedural Transfer (`transferEnv`) -/

@[inline] def regFactEntails (src dst : RegFact) : Bool :=
  dst.tag == 0 || (dst.wf && src == dst)

theorem regFactEntails_sound {vm : VmState} {val : UInt64} {src dst : RegFact}
    (hent : regFactEntails src dst = true) (hsrc : RegFact.Holds vm val src) :
    RegFact.Holds vm val dst := by
  unfold regFactEntails at hent
  rcases Bool.or_eq_true_iff.mp hent with h0 | hboth
  · unfold RegFact.Holds; simp [h0]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hboth
    rw [← hboth.2]; exact hsrc

@[inline] def slotTableHas (t : SlotTable) (df : SlotFact) : Bool :=
  df.tag == 0 ||
    (df.wf && forRange 8 false fun k found => found || (t.get k.toUInt8 == df))

theorem slotTableHas_sound {cfg : AgaveConfig} {vm : VmState} {t : SlotTable} {df : SlotFact}
    (hhas : slotTableHas t df = true)
    (ht : ∀ i : UInt8, i.toNat < 8 → SlotFact.Holds cfg vm (t.get i)) :
    SlotFact.Holds cfg vm df := by
  unfold slotTableHas at hhas
  rcases Bool.or_eq_true_iff.mp hhas with h0 | hboth
  · unfold SlotFact.Holds; simp [h0]
  · simp only [Bool.and_eq_true] at hboth
    have hex : ∀ rem start acc,
        start + rem ≤ 8 →
        forRangeGo (fun k f => f || (t.get k.toUInt8 == df)) rem start acc = true →
        acc = true ∨ ∃ i : UInt8, i.toNat < 8 ∧ t.get i = df := by
      intro rem
      induction rem with
      | zero => intro _ acc _ h; exact .inl h
      | succ r ih =>
        intro start acc hle h
        unfold forRangeGo at h
        rcases ih (start + 1) _ (by omega) h with ha | hex'
        · rcases Bool.or_eq_true_iff.mp ha with h1 | h2
          · exact .inl h1
          · have h256 : start < 256 := by omega
            refine .inr ⟨start.toUInt8, ?_, beq_iff_eq.mp h2⟩
            rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
            omega
        · exact .inr hex'
    rcases hex 8 0 false (by decide) hboth.2 with hf | ⟨i, hi, heq⟩
    · cases hf
    · rw [← heq]; exact ht i hi

/-- Decidable `O(1)` environment entailment `envEntails src dst`. -/
def envEntails (src dst : SlotEnv) : Bool :=
  forRange 10 true (fun r ok =>
    ok && regFactEntails (src.regs.get r.toUInt8) (dst.regs.get r.toUInt8)) &&
  forRange 8 true (fun i ok =>
    ok && slotTableHas src.slots (dst.slots.get i.toUInt8))

theorem envEntails_sound {cfg : AgaveConfig} {vm : VmState} {src dst : SlotEnv}
    (hent : envEntails src dst = true) (hsrc : src.Holds cfg vm) : dst.Holds cfg vm := by
  unfold envEntails at hent
  simp only [Bool.and_eq_true] at hent
  have hregs := forRange_all_true 10 _ hent.1
  have hslots := forRange_all_true 8 _ hent.2
  refine ⟨fun r hr => ?_, fun i hi => ?_⟩
  · have h256 : r.toNat < 256 := by omega
    have hu : r.toNat.toUInt8 = r := by
      apply UInt8.toNat_inj.mp
      rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
    have h1 := hregs r.toNat hr
    rw [hu] at h1
    exact regFactEntails_sound h1 (hsrc.1 r hr)
  · have h256 : i.toNat < 256 := by omega
    have hu : i.toNat.toUInt8 = i := by
      apply UInt8.toNat_inj.mp
      rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
    have h2 := hslots i.toNat hi
    rw [hu] at h2
    exact slotTableHas_sound h2 hsrc.2

theorem envEntails_top (src : SlotEnv) : envEntails src SlotEnv.top = true := by
  unfold envEntails forRange forRangeGo regFactEntails slotTableHas SlotEnv.top
    RegBank.get SlotTable.get
  rfl

/-- Lattice meet of two `SlotEnv`s for planner join points. -/
def meetEnv (a b : SlotEnv) : SlotEnv :=
  let regs := a.regs.map fun r fa =>
    let fb := b.regs.get r
    if fa.wf && fa == fb then fa else {}
  let slots := a.slots.map fun sfa =>
    if sfa.tag != 0 && slotTableHas b.slots sfa then sfa else {}
  { regs := regs, slots := slots }

/-- Kill register `d` (clearing `regs[d]`, any `Copy d`, and any stack slot holding `Reg d`;
    returns `SlotEnv.top` if `d ≥ 10` so `r10` modifications invalidate everything cleanly). -/
def killReg (env : SlotEnv) (d : Reg) : SlotEnv :=
  if d.toNat < 10 then
    let regs' := env.regs.map fun r rf =>
      if r == d || (rf.tag == 3 && rf.reg == d) then {} else rf
    let slots' := env.slots.map fun sf =>
      if sf.tag == 3 && sf.reg == d then {} else sf
    { regs := regs', slots := slots' }
  else
    SlotEnv.top

theorem killReg_sound {cfg : AgaveConfig} {vm : VmState} (env : SlotEnv) (d : Reg) (newVal : UInt64)
    (henv : env.Holds cfg vm) : (killReg env d).Holds cfg (vm.setReg d newVal) := by
  unfold killReg
  by_cases hd : d.toNat < 10
  · simp only [hd, ↓reduceIte]
    have hd10 : (10 : Reg) ≠ d := fun h => by rw [← h] at hd; exact absurd hd (by decide)
    have hr10 : (vm.setReg d newVal).getReg 10 = vm.getReg 10 :=
      vmState_getReg_setReg_ne vm d 10 newVal hd10
    refine ⟨fun r hr => ?_, fun i hi => ?_⟩
    · rw [RegBank.get_map _ _ r hr]
      by_cases hclr : (r == d || ((env.regs.get r).tag == 3 && (env.regs.get r).reg == d)) = true
      · simp only [hclr, ↓reduceIte]; trivial
      · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hclr
        have hrf := henv.1 r hr
        have hgetR : (vm.setReg d newVal).getReg r = vm.getReg r :=
          vmState_getReg_setReg_ne vm d r newVal hclr.1
        unfold RegFact.Holds at hrf ⊢
        by_cases ht0 : (env.regs.get r).tag == 0
        · simp [ht0]
        · by_cases ht1 : (env.regs.get r).tag == 1
          · simp only [ht0, Bool.false_eq_true, ht1, ↓reduceIte] at hrf ⊢
            rw [hgetR, hr10]; exact hrf
          · by_cases ht2 : (env.regs.get r).tag == 2
            · simp only [ht0, ht1, Bool.false_eq_true, ht2, ↓reduceIte] at hrf ⊢
              rw [hgetR]; exact hrf
            · by_cases ht3 : (env.regs.get r).tag == 3
              · simp only [ht0, ht1, ht2, Bool.false_eq_true, ht3, ↓reduceIte] at hrf ⊢
                have hneReg : (env.regs.get r).reg ≠ d := hclr.2 (beq_iff_eq.mp ht3)
                rw [hgetR, vmState_getReg_setReg_ne vm d (env.regs.get r).reg newVal hneReg]
                exact hrf
              · simp [ht0, ht1, ht2, ht3] at hrf
    · rw [SlotTable.get_map _ _ i hi]
      by_cases hclr : ((env.slots.get i).tag == 3 && (env.slots.get i).reg == d) = true
      · simp only [hclr, ↓reduceIte]; trivial
      · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hclr
        have hsf := henv.2 i hi
        have hmem : (vm.setReg d newVal).mem = vm.mem := rfl
        unfold SlotFact.Holds at hsf ⊢
        dsimp only
        rw [hmem, hr10]
        by_cases ht0 : (env.slots.get i).tag == 0
        · simp [ht0]
        · by_cases ht1 : (env.slots.get i).tag == 1
          · simp only [ht0, Bool.false_eq_true, ht1, ↓reduceIte] at hsf ⊢; exact hsf
          · by_cases ht2 : (env.slots.get i).tag == 2
            · simp only [ht0, ht1, Bool.false_eq_true, ht2, ↓reduceIte] at hsf ⊢; exact hsf
            · by_cases ht3 : (env.slots.get i).tag == 3
              · simp only [ht0, ht1, ht2, Bool.false_eq_true, ht3, ↓reduceIte] at hsf ⊢
                have hneReg : (env.slots.get i).reg ≠ d := hclr (beq_iff_eq.mp ht3)
                rw [vmState_getReg_setReg_ne vm d (env.slots.get i).reg newVal hneReg]
                exact hsf
              · simp [ht0, ht1, ht2, ht3] at hsf
  · simp only [hd, ↓reduceIte]
    exact SlotEnv.holds_top cfg _

/-- Update `d` with `fact` after killing `d` (suppressing self-copies `Copy d`). -/
def assignReg (env : SlotEnv) (d : Reg) (fact : RegFact) : SlotEnv :=
  let env1 := killReg env d
  if d.toNat < 10 then
    let cleanFact := if fact.tag == 3 && fact.reg == d then {} else fact
    { env1 with regs := env1.regs.set d cleanFact }
  else
    env1

theorem assignReg_sound {cfg : AgaveConfig} {vm : VmState} (env : SlotEnv) (d : Reg)
    (newVal : UInt64) (fact : RegFact)
    (hwf : RegsWf vm) (henv : env.Holds cfg vm) (hfact : RegFact.Holds vm newVal fact) :
    (assignReg env d fact).Holds cfg (vm.setReg d newVal) := by
  have hk := killReg_sound env d newVal henv
  unfold assignReg
  by_cases hd : d.toNat < 10
  · simp only [hd, ↓reduceIte]
    refine ⟨fun r hr => ?_, hk.2⟩
    by_cases hrd : r = d
    · subst hrd
      rw [RegBank.get_set_self _ r _ hd]
      have hself : (vm.setReg r newVal).getReg r = newVal :=
        vmState_getReg_setReg_self vm r newVal (by unfold RegsWf at hwf; omega)
      rw [hself]
      by_cases hsc : (fact.tag == 3 && fact.reg == r) = true
      · simp only [hsc, ↓reduceIte]; trivial
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hsc
        have hd10 : (10 : Reg) ≠ r := fun h => by rw [← h] at hd; exact absurd hd (by decide)
        have hr10 : (vm.setReg r newVal).getReg 10 = vm.getReg 10 :=
          vmState_getReg_setReg_ne vm r 10 newVal hd10
        unfold RegFact.Holds at hfact ⊢
        by_cases ht0 : fact.tag == 0
        · simp [ht0]
        · by_cases ht1 : fact.tag == 1
          · simp only [ht0, Bool.false_eq_true, ht1, ↓reduceIte] at hfact ⊢
            rw [hr10]; exact hfact
          · by_cases ht2 : fact.tag == 2
            · simp only [ht0, ht1, Bool.false_eq_true, ht2, ↓reduceIte] at hfact ⊢
              exact hfact
            · by_cases ht3 : fact.tag == 3
              · simp only [ht0, ht1, ht2, Bool.false_eq_true, ht3, ↓reduceIte] at hfact ⊢
                have hne : fact.reg ≠ r := hsc (beq_iff_eq.mp ht3)
                rw [vmState_getReg_setReg_ne vm r fact.reg newVal hne]
                exact hfact
              · simp [ht0, ht1, ht2, ht3] at hfact
    · rw [RegBank.get_set_ne _ d r _ hrd]
      exact hk.1 r hr
  · simp only [hd, ↓reduceIte]; exact hk

/-- Clear all stack-slot facts on an unknown-address memory store. -/
@[inline] def killAllSlots (env : SlotEnv) : SlotEnv :=
  { env with slots := {} }

theorem killAllSlots_sound {cfg : AgaveConfig} {vm : VmState} (env : SlotEnv) (mem' : GuestMem)
    (henv : env.Holds cfg vm) : (killAllSlots env).Holds cfg { vm with mem := mem' } :=
  ⟨fun r hr => henv.1 r hr, fun i _ => by dsimp only [killAllSlots]; rw [SlotTable.get_empty]; trivial⟩

/-- Clear any `.b8` stack-slot entries overlapping `[off2, off2 + w.bytes)`. -/
def killOverlappingSlots (env : SlotEnv) (off2 : Int16) (w : MemWidth) : SlotEnv :=
  let slots' := env.slots.map fun sf =>
    if sf.tag == 0 then {}
    else if decide (sf.off.toInt + 8 ≤ off2.toInt ∨
                    off2.toInt + (w.bytes.toNat : Int) ≤ sf.off.toInt) then sf
    else {}
  { env with slots := slots' }

theorem killOverlappingSlots_sound {cfg : AgaveConfig} {vm : VmState} {mem' : GuestMem}
    (env : SlotEnv) (off2 : Int16) (w : MemWidth) (val : UInt64)
    (henv : env.Holds cfg vm)
    (hstore : vm.mem.storeWithCfg cfg w (vm.getReg 10 + sextInt64 off2.toInt) val = some mem') :
    (killOverlappingSlots env off2 w).Holds cfg { vm with mem := mem' } := by
  refine ⟨fun r hr => henv.1 r hr, fun i hi => ?_⟩
  dsimp only [killOverlappingSlots]
  rw [SlotTable.get_map _ _ i hi]
  by_cases ht0 : (env.slots.get i).tag == 0
  · simp only [ht0, ↓reduceIte]; trivial
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hdisjB
      have hdisj := of_decide_eq_true hdisjB
      have hsf := henv.2 i hi
      unfold SlotFact.Holds at hsf ⊢
      dsimp only [VmState.getReg] at hsf ⊢
      by_cases ht1 : (env.slots.get i).tag == 1
      · simp only [ht0, Bool.false_eq_true, ht1, ↓reduceIte] at hsf ⊢
        exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg vm.mem mem'
          (vm.getReg 10) (env.slots.get i).off off2 w val _ hsf hstore hdisj
      · by_cases ht2 : (env.slots.get i).tag == 2
        · simp only [ht0, ht1, Bool.false_eq_true, ht2, ↓reduceIte] at hsf ⊢
          exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg vm.mem mem'
            (vm.getReg 10) (env.slots.get i).off off2 w val _ hsf hstore hdisj
        · by_cases ht3 : (env.slots.get i).tag == 3
          · simp only [ht0, ht1, ht2, Bool.false_eq_true, ht3, ↓reduceIte] at hsf ⊢
            exact ⟨hsf.1, guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg vm.mem mem'
              (vm.getReg 10) (env.slots.get i).off off2 w val _ hsf.2 hstore hdisj⟩
          · simp [ht0, ht1, ht2, ht3] at hsf
    · trivial

/-- Intra-procedural abstract transfer function for non-call / non-exit operations. -/
def transferEnv (p : PackedIrProg) (env : SlotEnv) (op : IrOpView) : SlotEnv :=
  match op with
  | .empty => env
  | .alu64Imm aop dst imm =>
    if dst.toNat < 10 then
      if aop == .mov then
        assignReg env dst (RegFact.const (sext32To64 imm))
      else if aop == .add then
        let rf := env.regs.get dst
        if rf.tag == 1 && fitsI32 (rf.off.toInt + imm.toInt) then
          assignReg env dst (RegFact.frame (Int32.ofInt (rf.off.toInt + imm.toInt)))
        else if rf.tag == 2 then
          assignReg env dst (RegFact.const (rf.cst + sext32To64 imm))
        else killReg env dst
      else if aop == .sub && !p.version.swapSubImm then
        let rf := env.regs.get dst
        if rf.tag == 1 && fitsI32 (rf.off.toInt - imm.toInt) then
          assignReg env dst (RegFact.frame (Int32.ofInt (rf.off.toInt - imm.toInt)))
        else if rf.tag == 2 then
          assignReg env dst (RegFact.const (rf.cst - sext32To64 imm))
        else killReg env dst
      else killReg env dst
    else SlotEnv.top
  | .alu64Reg aop dst src =>
    if dst.toNat < 10 then
      if aop == .mov then
        if src == dst then env
        else if src == 10 then assignReg env dst (RegFact.frame 0)
        else if src.toNat < 10 then
          let sf := env.regs.get src
          if sf.tag == 1 then assignReg env dst (RegFact.frame sf.off)
          else if sf.tag == 2 then assignReg env dst (RegFact.const sf.cst)
          else if sf.tag == 3 && decide (sf.reg.toNat < 10) then
            assignReg env dst (RegFact.copy sf.reg)
          else assignReg env dst (RegFact.copy src)
        else killReg env dst
      else killReg env dst
    else SlotEnv.top
  | .alu32Imm aop dst imm =>
    if dst.toNat < 10 && aop == .mov then
      assignReg env dst (RegFact.const (sext32To64 imm).toUInt32.toUInt64)
    else killReg env dst
  | .alu32Reg _ dst _ | .endian _ dst | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    killReg env dst
  | .lddw dst imm64 =>
    if dst.toNat < 10 then assignReg env dst (RegFact.const imm64) else SlotEnv.top
  | .ldx w dst src off =>
    if dst.toNat < 10 && w == .b8 then
      let srf := env.getReg src
      if srf.tag == 1 && fitsI16 (srf.off.toInt + off.toInt) then
        let slotOff := Int16.ofInt (srf.off.toInt + off.toInt)
        let sf := env.slots.findOff slotOff
        if sf.tag == 1 then
          assignReg env dst (RegFact.frame sf.fOff)
        else if sf.tag == 2 then
          assignReg env dst (RegFact.const sf.cst)
        else if sf.tag == 3 && decide (sf.reg.toNat < 10) then
          assignReg env dst (RegFact.copy sf.reg)
        else killReg env dst
      else killReg env dst
    else killReg env dst
  | .stx w dst src off =>
    let drf := env.getReg dst
    if drf.tag == 1 && fitsI16 (drf.off.toInt + off.toInt) then
      let slotOff := Int16.ofInt (drf.off.toInt + off.toInt)
      let env1 := killOverlappingSlots env slotOff w
      if w == .b8 then
        let newFact : SlotFact :=
          if src == 10 then { tag := 1, off := slotOff, fOff := 0 }
          else if src.toNat < 10 then
            let srf := env.regs.get src
            if srf.tag == 1 then { tag := 1, off := slotOff, fOff := srf.off }
            else if srf.tag == 2 then { tag := 2, off := slotOff, cst := srf.cst }
            else if srf.tag == 3 && decide (srf.reg.toNat < 10) then
              { tag := 3, off := slotOff, reg := srf.reg }
            else { tag := 3, off := slotOff, reg := src }
          else {}
        { env1 with slots := env1.slots.insertFact newFact }
      else env1
    else killAllSlots env
  | .stImm w dst off imm =>
    let drf := env.getReg dst
    if drf.tag == 1 && fitsI16 (drf.off.toInt + off.toInt) then
      let slotOff := Int16.ofInt (drf.off.toInt + off.toInt)
      let env1 := killOverlappingSlots env slotOff w
      if w == .b8 then
        { env1 with slots := env1.slots.insertFact { tag := 2, off := slotOff, cst := sext32To64 imm } }
      else env1
    else killAllSlots env
  | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
    killOverlappingSlots env off w
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _ =>
    killAllSlots env
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ =>
    env
  | .frameBump _ =>
    SlotEnv.top
  | .fusedCmpBranch _ _ aluOp _ dst _ _ _ _ =>
    if fusedWritesDst aluOp then killReg env dst else env
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .u128Add | .u128Sub => killReg (killReg env r0) r1
    | .winLoadPair64 => killReg (killReg env r1) r2
    | .winStorePair64 => killAllSlots env
    | .pubkeyEqBranch => env
    | _ => killReg env r0
  | .callImm _ | .callSyscall _ | .callReg _ | .exit =>
    SlotEnv.top

private theorem setReg_getReg_self_regs (vm : VmState) (r : Reg) :
    (vm.setReg r (vm.getReg r)).regs = vm.regs := by
  dsimp only [VmState.setReg, VmState.getReg]
  apply Array.ext
  · exact array_set_bang_size vm.regs r.toNat vm.regs[r.toNat]!
  · intro i hi1 hi2
    have h1 : (vm.regs.set! r.toNat vm.regs[r.toNat]!)[i] =
        (vm.regs.set! r.toNat vm.regs[r.toNat]!)[i]! :=
      (getElem!_pos (vm.regs.set! r.toNat vm.regs[r.toNat]!) i hi1).symm
    have h2 : vm.regs[i] = vm.regs[i]! := (getElem!_pos vm.regs i hi2).symm
    rw [h1, h2]
    by_cases he : r.toNat = i
    · subst he; exact getElem_bang_set_bang_self vm.regs _ _ hi2
    · exact getElem_bang_set_bang_ne vm.regs r.toNat i _ he

private theorem stepMacroCond_holds {cfg : AgaveConfig} {st st' nextSt : PackedIrState}
    {cost : Nat} {oocPc : Nat → Nat} {env' : SlotEnv}
    (hnext : env'.Holds cfg nextSt.vm) :
    (stepMacroCond st cost oocPc nextSt = .cont st' → env'.Holds cfg st'.vm) ∧
    (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → env'.Holds cfg st'.vm) := by
  refine ⟨fun h => ?_, fun _ _ h => ?_⟩
  · dsimp only [stepMacroCond] at h
    split at h; · split at h <;> cases h
    split at h; · injection h with h; subst h; exact hnext
    cases h
  · dsimp only [stepMacroCond] at h
    split at h; · split at h <;> cases h
    split at h; · cases h
    injection h with _ h _; subst h; exact hnext

private theorem stepMacroFaultAt_noCont_holds {cfg : AgaveConfig} {st st' : PackedIrState}
    {slotIdx : Nat} {code : ExitCode} {faultVm : VmState} {memAt : Nat → GuestMem} {env' : SlotEnv} :
    (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → env'.Holds cfg st'.vm) ∧
    (∀ e sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan e st' sv → env'.Holds cfg st'.vm) := by
  refine ⟨fun h => ?_, fun _ _ h => ?_⟩
  · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)

private theorem transferEnv_stImm_sound (p : PackedIrProg) (sys : SyscallHandler)
    (env : SlotEnv) (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32)
    (st st' : PackedIrState) (henv : env.Holds p.cfg st.vm) :
    (stepOpView p sys (.stImm w dst off imm) st false = .cont st' →
      (transferEnv p env (.stImm w dst off imm)).Holds p.cfg st'.vm) ∧
    (∀ e sv, stepOpView p sys (.stImm w dst off imm) st false = .contSpan e st' sv →
      (transferEnv p env (.stImm w dst off imm)).Holds p.cfg st'.vm) := by
  let vm1 : VmState := { st.vm with cu := st.vm.cu - 1 }
  have henv1 : env.Holds p.cfg vm1 := SlotEnv.holds_congr henv rfl rfl
  simp only [stepOpView, transferEnv]
  split
  · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  · rename_i mem' hst
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    apply SlotEnv.holds_congr (vm1 := { vm1 with mem := mem' }) _ rfl rfl
    by_cases hs : ((env.getReg dst).tag == 1 && fitsI16 ((env.getReg dst).off.toInt + off.toInt)) = true
    · simp only [hs, ↓reduceIte]
      simp only [Bool.and_eq_true] at hs
      have hdrf := RegFact.elim_tag1 hs.1 (SlotEnv.getReg_holds henv1 dst)
      let slotOff := Int16.ofInt ((env.getReg dst).off.toInt + off.toInt)
      have haddr : vm1.getReg dst + sextInt64 off.toInt =
          vm1.getReg 10 + sextInt64 slotOff.toInt := by
        rw [hdrf, uint64_add_sextInt64, ← fitsI16_toInt hs.2]
      have hst1 : vm1.mem.storeWithCfg p.cfg w (vm1.getReg 10 + sextInt64 slotOff.toInt) (sext32To64 imm) = some mem' := by
        rw [← haddr]; exact hst
      have hov := killOverlappingSlots_sound env slotOff w (sext32To64 imm) henv1 hst1
      by_cases hw : (w == .b8) = true
      · simp only [hw, ↓reduceIte]
        have hwb := memWidth_eq_of_beq hw; subst hwb
        have hraw := guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg vm1.mem mem' _ _ hst1
        have hsf : SlotFact.Holds p.cfg { vm1 with mem := mem' }
            { tag := 2, off := slotOff, cst := sext32To64 imm } :=
          SlotFact.holds_of_const (vm := { vm1 with mem := mem' }) hraw
        change ({ (killOverlappingSlots env slotOff .b8) with
          slots := (killOverlappingSlots env slotOff .b8).slots.insertFact
            { tag := 2, off := slotOff, cst := sext32To64 imm } }).Holds p.cfg { vm1 with mem := mem' }
        generalize killOverlappingSlots env slotOff .b8 = env1 at hov ⊢
        generalize ({ tag := 2, off := slotOff, cst := sext32To64 imm } : SlotFact) = sf at hsf ⊢
        exact ⟨hov.1, SlotTable.insertFact_holds env1.slots sf hov.2 hsf⟩
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact hov
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact killAllSlots_sound env mem' henv1

set_option maxHeartbeats 4000000 in
/-- **Soundness of Intra-Procedural Transfer (`transferEnv_sound`):**
    For every non-call / non-exit op, stepping `stepOpView` preserves `SlotEnv.Holds` into `transferEnv`. -/
theorem transferEnv_sound (p : PackedIrProg) (sys : SyscallHandler) (env : SlotEnv) (op : IrOpView)
    (st st' : PackedIrState)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit)
    (hwf : RegsWf st.vm) (henv : env.Holds p.cfg st.vm) :
    (stepOpView p sys op st false = .cont st' → (transferEnv p env op).Holds p.cfg st'.vm) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv →
      (transferEnv p env op).Holds p.cfg st'.vm) := by
  let vm1 : VmState := { st.vm with cu := st.vm.cu - 1 }
  have hwf1 : RegsWf vm1 := hwf
  have henv1 : env.Holds p.cfg vm1 := SlotEnv.holds_congr henv rfl rfl
  have hsetPc : ∀ {env' : SlotEnv} {vm2 : VmState} {npc : Nat},
      env'.Holds p.cfg vm2 → env'.Holds p.cfg { vm2 with pc := npc } :=
    fun h => SlotEnv.holds_congr h rfl rfl
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm t => exact absurd rfl (hni t)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | alu64Imm aop dst imm =>
    simp only [stepOpView, transferEnv]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i v hev
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      apply hsetPc
      by_cases hd : dst.toNat < 10
      · simp only [hd, ↓reduceIte]
        by_cases hmov : (aop == .mov) = true
        · simp only [hmov, ↓reduceIte]
          have hm := aluOp_eq_of_beq hmov; subst hm
          simp only [evalAlu64, Option.some.injEq] at hev; subst hev
          exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_const rfl)
        · simp only [hmov, Bool.false_eq_true, ↓reduceIte]
          by_cases hadd : (aop == .add) = true
          · simp only [hadd, ↓reduceIte]
            have ha := aluOp_eq_of_beq hadd; subst ha
            simp only [evalAlu64, Option.some.injEq] at hev; subst hev
            have hrf := henv1.1 dst hd
            by_cases hf1 : ((env.regs.get dst).tag == 1 && fitsI32 ((env.regs.get dst).off.toInt + imm.toInt)) = true
            · simp only [hf1, ↓reduceIte]
              simp only [Bool.and_eq_true] at hf1
              have he1 := RegFact.elim_tag1 hf1.1 hrf
              apply assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_frame ?_)
              rw [he1, sext32To64_eq_sextInt64, uint64_add_sextInt64, fitsI32_toInt hf1.2]
            · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
              by_cases hf2 : ((env.regs.get dst).tag == 2) = true
              · simp only [hf2, ↓reduceIte]
                have he2 := RegFact.elim_tag2 hf2 hrf
                apply assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_const ?_)
                rw [he2]
              · simp only [hf2, Bool.false_eq_true, ↓reduceIte]
                exact killReg_sound env dst _ henv1
          · simp only [hadd, Bool.false_eq_true, ↓reduceIte]
            by_cases hsub : (aop == .sub && !p.version.swapSubImm) = true
            · simp only [hsub, ↓reduceIte]
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsub
              have hsOp := aluOp_eq_of_beq hsub.1; subst hsOp
              simp only [evalAlu64, hsub.2, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hev
              subst hev
              have hrf := henv1.1 dst hd
              by_cases hf1 : ((env.regs.get dst).tag == 1 && fitsI32 ((env.regs.get dst).off.toInt - imm.toInt)) = true
              · simp only [hf1, ↓reduceIte]
                simp only [Bool.and_eq_true] at hf1
                have he1 := RegFact.elim_tag1 hf1.1 hrf
                apply assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_frame ?_)
                rw [he1, sext32To64_eq_sextInt64, uint64_sub_sextInt64, fitsI32_toInt hf1.2]
              · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
                by_cases hf2 : ((env.regs.get dst).tag == 2) = true
                · simp only [hf2, ↓reduceIte]
                  have he2 := RegFact.elim_tag2 hf2 hrf
                  apply assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_const ?_)
                  rw [he2]
                · simp only [hf2, Bool.false_eq_true, ↓reduceIte]
                  exact killReg_sound env dst _ henv1
            · simp only [hsub, Bool.false_eq_true, ↓reduceIte]
              exact killReg_sound env dst _ henv1
      · simp only [hd, ↓reduceIte]; exact SlotEnv.holds_top p.cfg _
  | alu64Reg aop dst src =>
    simp only [stepOpView, transferEnv]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i v hev
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      apply hsetPc
      by_cases hd : dst.toNat < 10
      · simp only [hd, ↓reduceIte]
        by_cases hmov : (aop == .mov) = true
        · simp only [hmov, ↓reduceIte]
          have hm := aluOp_eq_of_beq hmov; subst hm
          simp only [evalAlu64, Option.some.injEq] at hev; subst hev
          by_cases hsame : (src == dst) = true
          · simp only [hsame, ↓reduceIte]
            have hsd := beq_iff_eq.mp hsame; subst hsd
            exact SlotEnv.holds_congr henv1 (setReg_getReg_self_regs vm1 src) rfl
          · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
            by_cases h10 : (src == 10) = true
            · simp only [h10, ↓reduceIte]
              rw [beq_iff_eq.mp h10]
              exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_frame0 vm1)
            · simp only [h10, Bool.false_eq_true, ↓reduceIte]
              by_cases hsrc : src.toNat < 10
              · simp only [hsrc, ↓reduceIte]
                have hsf := henv1.1 src hsrc
                by_cases ht1 : ((env.regs.get src).tag == 1) = true
                · simp only [ht1, ↓reduceIte]
                  exact assignReg_sound env dst _ _ hwf1 henv1
                    (RegFact.holds_of_frame (RegFact.elim_tag1 ht1 hsf))
                · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
                  by_cases ht2 : ((env.regs.get src).tag == 2) = true
                  · simp only [ht2, ↓reduceIte]
                    exact assignReg_sound env dst _ _ hwf1 henv1
                      (RegFact.holds_of_const (RegFact.elim_tag2 ht2 hsf))
                  · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
                    by_cases ht3 : ((env.regs.get src).tag == 3 && decide ((env.regs.get src).reg.toNat < 10)) = true
                    · simp only [ht3, ↓reduceIte]
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht3
                      have he3 := RegFact.elim_tag3 ht3.1 hsf
                      exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_copy ht3.2 he3.2)
                    · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
                      exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_copy hsrc rfl)
              · simp only [hsrc, ↓reduceIte]; exact killReg_sound env dst _ henv1
        · simp only [hmov, Bool.false_eq_true, ↓reduceIte]
          exact killReg_sound env dst _ henv1
      · simp only [hd, ↓reduceIte]; exact SlotEnv.holds_top p.cfg _
  | alu32Imm aop dst imm =>
    simp only [stepOpView, transferEnv]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i v hev
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      apply hsetPc
      by_cases hd : dst.toNat < 10
      · by_cases hm : (aop == .mov) = true
        · have hmEq := aluOp_eq_of_beq hm; subst hmEq
          simp only [hd, show (AluOp.mov == AluOp.mov) = true from rfl]
          simp only [evalAlu32, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hev
          subst hev
          exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_const rfl)
        · simp only [hd, hm]
          exact killReg_sound env dst _ henv1
      · simp only [hd]
        exact killReg_sound env dst _ henv1
  | alu32Reg _ dst _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, transferEnv]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact hsetPc (killReg_sound env dst _ henv1)
  | endian _ dst =>
    simp only [stepOpView, transferEnv]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact hsetPc (killReg_sound env dst _ henv1)
  | lddw dst imm64 =>
    simp only [stepOpView, transferEnv]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; apply hsetPc
    by_cases hd : dst.toNat < 10
    · simp only [hd, ↓reduceIte]; exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_const rfl)
    · simp only [hd, ↓reduceIte]; exact SlotEnv.holds_top p.cfg _
  | ldx w dst src off =>
    simp only [stepOpView, transferEnv]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i v hld
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; apply hsetPc
      by_cases hd : dst.toNat < 10
      · by_cases hwb : (w == .b8) = true
        · have hw := memWidth_eq_of_beq hwb; subst hw
          simp only [hd, show (MemWidth.b8 == MemWidth.b8) = true from rfl]
          by_cases hs : ((env.getReg src).tag == 1 && fitsI16 ((env.getReg src).off.toInt + off.toInt)) = true
          · simp only [hs, ↓reduceIte]
            simp only [Bool.and_eq_true] at hs
            have hsrf := RegFact.elim_tag1 hs.1 (SlotEnv.getReg_holds henv1 src)
            let slotOff := Int16.ofInt ((env.getReg src).off.toInt + off.toInt)
            have haddr : vm1.getReg src + sextInt64 off.toInt =
                vm1.getReg 10 + sextInt64 slotOff.toInt := by
              rw [hsrf, uint64_add_sextInt64, ← fitsI16_toInt hs.2]
            rw [haddr] at hld
            have hfo := SlotTable.findOff_sound env.slots slotOff henv1.2
            generalize hsfEq : env.slots.findOff slotOff = sf at hfo ⊢
            rcases hfo with h0 | ⟨hoffEq, hsfH⟩
            · simp [h0]; exact killReg_sound env dst _ henv1
            · by_cases ht1 : (sf.tag == 1) = true
              · simp only [ht1, ↓reduceIte]
                have he1 := SlotFact.elim_tag1 ht1 hsfH
                rw [hoffEq, hld] at he1
                exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_frame (Option.some.inj he1))
              · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
                by_cases ht2 : (sf.tag == 2) = true
                · simp only [ht2, ↓reduceIte]
                  have he2 := SlotFact.elim_tag2 ht2 hsfH
                  rw [hoffEq, hld] at he2
                  exact assignReg_sound env dst _ _ hwf1 henv1 (RegFact.holds_of_const (Option.some.inj he2))
                · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
                  by_cases ht3 : (sf.tag == 3 && decide (sf.reg.toNat < 10)) = true
                  · simp only [ht3, ↓reduceIte]
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht3
                    have he3 := SlotFact.elim_tag3 ht3.1 hsfH
                    rw [hoffEq, hld] at he3
                    exact assignReg_sound env dst _ _ hwf1 henv1
                      (RegFact.holds_of_copy ht3.2 (Option.some.inj he3.2))
                  · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
                    exact killReg_sound env dst _ henv1
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact killReg_sound env dst _ henv1
        · simp only [hd, hwb]
          exact killReg_sound env dst _ henv1
      · simp only [hd]
        exact killReg_sound env dst _ henv1
  | stx w dst src off =>
    simp only [stepOpView, transferEnv]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i mem' hst
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      apply SlotEnv.holds_congr (vm1 := { vm1 with mem := mem' }) _ rfl rfl
      by_cases hs : ((env.getReg dst).tag == 1 && fitsI16 ((env.getReg dst).off.toInt + off.toInt)) = true
      · simp only [hs, ↓reduceIte]
        simp only [Bool.and_eq_true] at hs
        have hdrf := RegFact.elim_tag1 hs.1 (SlotEnv.getReg_holds henv1 dst)
        let slotOff := Int16.ofInt ((env.getReg dst).off.toInt + off.toInt)
        have haddr : vm1.getReg dst + sextInt64 off.toInt =
            vm1.getReg 10 + sextInt64 slotOff.toInt := by
          rw [hdrf, uint64_add_sextInt64, ← fitsI16_toInt hs.2]
        have hst1 : vm1.mem.storeWithCfg p.cfg w (vm1.getReg 10 + sextInt64 slotOff.toInt) (vm1.getReg src) = some mem' := by
          rw [← haddr]; exact hst
        have hov := killOverlappingSlots_sound env slotOff w (vm1.getReg src) henv1 hst1
        by_cases hw : (w == .b8) = true
        · simp only [hw, ↓reduceIte]
          have hwb := memWidth_eq_of_beq hw; subst hwb
          have hraw := guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg vm1.mem mem' _ _ hst1
          refine ⟨hov.1, SlotTable.insertFact_holds (killOverlappingSlots env slotOff .b8).slots _ hov.2 ?_⟩
          by_cases h10 : (src == 10) = true
          · simp only [h10, ↓reduceIte]
            rw [beq_iff_eq.mp h10] at hraw
            apply SlotFact.holds_of_frame
            dsimp only [VmState.getReg, vm1] at hraw ⊢
            rw [show (0 : Int32).toInt = 0 from rfl, sextInt64_zero, UInt64.add_zero]
            exact hraw
          · simp only [h10, Bool.false_eq_true, ↓reduceIte]
            by_cases hsrc : src.toNat < 10
            · simp only [hsrc, ↓reduceIte]
              have hsrf := henv1.1 src hsrc
              by_cases ht1 : ((env.regs.get src).tag == 1) = true
              · simp only [ht1, ↓reduceIte]
                have he1 := RegFact.elim_tag1 ht1 hsrf
                rw [he1] at hraw; exact SlotFact.holds_of_frame hraw
              · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
                by_cases ht2 : ((env.regs.get src).tag == 2) = true
                · simp only [ht2, ↓reduceIte]
                  have he2 := RegFact.elim_tag2 ht2 hsrf
                  rw [he2] at hraw; exact SlotFact.holds_of_const hraw
                · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
                  by_cases ht3 : ((env.regs.get src).tag == 3 && decide ((env.regs.get src).reg.toNat < 10)) = true
                  · simp only [ht3, ↓reduceIte]
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht3
                    have he3 := RegFact.elim_tag3 ht3.1 hsrf
                    rw [he3.2] at hraw; exact SlotFact.holds_of_reg ht3.2 hraw
                  · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
                    exact SlotFact.holds_of_reg hsrc hraw
            · simp only [hsrc, ↓reduceIte]; trivial
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]; exact hov
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact killAllSlots_sound env mem' henv1
  | stImm w dst off imm =>
    exact transferEnv_stImm_sound p sys env w dst off imm st st' henv
  | fastFrameStoreReg w src off | fastFrameStoreImm w off src =>
    simp only [stepOpView, transferEnv]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i mem' hst
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact SlotEnv.holds_congr (killOverlappingSlots_sound env off w _ henv1 hst) rfl rfl
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, transferEnv]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i mem' _
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact SlotEnv.holds_congr (killAllSlots_sound env mem' henv1) rfl rfl
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, transferEnv]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact SlotEnv.holds_congr henv rfl rfl
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, transferEnv]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact SlotEnv.holds_congr henv rfl rfl
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, transferEnv]
    exact stepMacroCond_holds (SlotEnv.holds_congr henv rfl rfl)
  | frameBump _ =>
    simp only [stepOpView, transferEnv]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact SlotEnv.holds_top p.cfg _
  | fusedCmpBranch _ _ aluOp _ dst _ _ _ _ =>
    simp only [stepOpView, transferEnv]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    rename_i v _ _
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    dsimp only [PackedIrState.clearWins]
    by_cases hw : fusedWritesDst aluOp = true
    · simp only [hw, ↓reduceIte]
      exact SlotEnv.holds_congr (killReg_sound env dst v henv1) rfl rfl
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      exact SlotEnv.holds_congr henv1 rfl rfl
  | macroOp kind _ _ _ r0 r1 r2 _ arg0 _ =>
    simp only [stepOpView, transferEnv]
    have hcu : ∀ c, env.Holds p.cfg { st.vm with cu := st.vm.cu - c } :=
      fun _ => SlotEnv.holds_congr henv rfl rfl
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]
      exact stepMacroCond_holds (hsetPc (killReg_sound env r0 _ (hcu _)))
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
      simp only [stepMacroOp]
      exact stepMacroCond_holds (hsetPc (killReg_sound env r0 _ (hcu _)))
    | u128Add | u128Sub =>
      simp only [stepMacroOp]
      exact stepMacroCond_holds (hsetPc (killReg_sound _ r1 _ (killReg_sound env r0 _ (hcu _))))
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact stepMacroCond_holds (hsetPc (killReg_sound env r0 _ (hcu _)))
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact stepMacroCond_holds (hsetPc (killReg_sound env r0 _ (hcu _)))
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact stepMacroCond_holds (hsetPc (killReg_sound env r0 _ (hcu _)))
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact stepMacroCond_holds (SlotEnv.holds_congr henv rfl rfl)
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · exact stepMacroCond_holds (SlotEnv.holds_congr henv rfl rfl)
          all_goals exact stepMacroFaultAt_noCont_holds
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact stepMacroFaultAt_noCont_holds
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h
      exact hsetPc (killReg_sound _ r2 _ (killReg_sound env r1 _ (hcu _)))
    | winStorePair64 =>
      have hcold : ∀ (ra rb : UInt8) (npc : Nat),
          (stepWinStorePairCold p st ra rb npc = .cont st' → (killAllSlots env).Holds p.cfg st'.vm) ∧
          (∀ e sv, stepWinStorePairCold p st ra rb npc = .contSpan e st' sv →
            (killAllSlots env).Holds p.cfg st'.vm) := by
        intro ra rb npc; unfold stepWinStorePairCold
        generalize p.getSlot (st.vm.pc + 1) = op1
        cases op1 with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact stepMacroFaultAt_noCont_holds
            refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
            injection h with _ h _; subst h
            exact SlotEnv.holds_congr (killAllSlots_sound env _ henv) rfl rfl
          | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
          injection h with _ h _; subst h
          exact SlotEnv.holds_congr (killAllSlots_sound env _ henv) rfl rfl
        · exact hcold _ _ _
      · exact hcold _ _ _

/-! ## 4. Interprocedural Coordinate Shift (`enterCalleeEnv`) & Acyclic Leaf Summaries -/

/-- Shift caller `SlotEnv` into callee coordinates (`r10_callee = r10_caller + bumpInt`). -/
def enterCalleeEnv (p : PackedIrProg) (callerEnv : SlotEnv) : SlotEnv :=
  let bumpInt := callFrameBumpInt p.version p.cfg
  let regs' := callerEnv.regs.map fun _ rf =>
    if rf.tag == 1 then
      let newOff := rf.off.toInt - bumpInt
      if fitsI32 newOff then RegFact.frame (Int32.ofInt newOff) else {}
    else if rf.tag == 2 then rf
    else if rf.tag == 3 && decide (rf.reg.toNat < 10) then rf
    else {}
  let slots' := callerEnv.slots.map fun sf =>
    if sf.tag == 0 then {}
    else
      let newOff := sf.off.toInt - bumpInt
      if fitsI16 newOff then
        let off16 := Int16.ofInt newOff
        if sf.tag == 1 then
          let newFOff := sf.fOff.toInt - bumpInt
          if fitsI32 newFOff then { tag := 1, off := off16, fOff := Int32.ofInt newFOff } else {}
        else if sf.tag == 2 then { tag := 2, off := off16, cst := sf.cst }
        else if sf.tag == 3 && decide (sf.reg.toNat < 10) then { tag := 3, off := off16, reg := sf.reg }
        else {}
      else {}
  { regs := regs', slots := slots' }

theorem enterCalleeEnv_sound (p : PackedIrProg) (callerEnv : SlotEnv) (vm : VmState)
    (frame : CallFrame) (tgt : Nat)
    (hwf : RegsWf vm) (henv : callerEnv.Holds p.cfg vm) :
    let bump := callFrameBump p.version p.cfg
    let vm1 := { vm with cu := vm.cu - 1 }
    let vm' := { vm1.setReg 10 (vm1.getReg 10 + bump) with frames := vm1.frames.push frame, pc := tgt }
    (enterCalleeEnv p callerEnv).Holds p.cfg vm' := by
  intro bump vm1 vm'
  have h10lt : (10 : Reg).toNat < vm1.regs.size := by
    change 10 < vm.regs.size; unfold RegsWf at hwf; omega
  have hr10 : vm'.getReg 10 = vm.getReg 10 + sextInt64 (callFrameBumpInt p.version p.cfg) := by
    change (vm1.setReg 10 (vm1.getReg 10 + bump)).getReg 10 = _
    rw [vmState_getReg_setReg_self vm1 10 _ h10lt]
    change vm.getReg 10 + callFrameBump p.version p.cfg = _
    rw [← sextInt64_callFrameBumpInt p.version p.cfg]
  have hrNe : ∀ r : Reg, r.toNat < 10 → vm'.getReg r = vm.getReg r := fun r hr => by
    have hne : r ≠ 10 := fun h => by subst h; exact absurd hr (by decide)
    exact vmState_getReg_setReg_ne vm1 10 r _ hne
  have hmem : vm'.mem = vm.mem := rfl
  refine ⟨fun r hr => ?_, fun i hi => ?_⟩
  · dsimp only [enterCalleeEnv]
    rw [RegBank.get_map _ _ r hr]
    have hrf := henv.1 r hr
    by_cases ht1 : ((callerEnv.regs.get r).tag == 1) = true
    · simp only [ht1, ↓reduceIte]
      by_cases hf : fitsI32 ((callerEnv.regs.get r).off.toInt - callFrameBumpInt p.version p.cfg) = true
      · simp only [hf, ↓reduceIte]
        have he1 := RegFact.elim_tag1 ht1 hrf
        apply RegFact.holds_of_frame
        rw [hrNe r hr, he1, hr10, uint64_add_sextInt64, fitsI32_toInt hf]
        have hsum : callFrameBumpInt p.version p.cfg +
            ((callerEnv.regs.get r).off.toInt - callFrameBumpInt p.version p.cfg) =
            (callerEnv.regs.get r).off.toInt := by omega
        rw [hsum]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]; trivial
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
      by_cases ht2 : ((callerEnv.regs.get r).tag == 2) = true
      · simp only [ht2, ↓reduceIte]
        have he2 := RegFact.elim_tag2 ht2 hrf
        unfold RegFact.Holds
        simp only [show (callerEnv.regs.get r).tag = 2 from beq_iff_eq.mp ht2]
        simpa [hrNe r hr] using he2
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
        by_cases ht3 : ((callerEnv.regs.get r).tag == 3 &&
            decide ((callerEnv.regs.get r).reg.toNat < 10)) = true
        · simp only [ht3, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht3
          have he3 := RegFact.elim_tag3 ht3.1 hrf
          unfold RegFact.Holds
          simp only [show (callerEnv.regs.get r).tag = 3 from beq_iff_eq.mp ht3.1]
          simpa [hrNe r hr, hrNe _ ht3.2] using he3
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte]; trivial
  · dsimp only [enterCalleeEnv]
    rw [SlotTable.get_map _ _ i hi]
    have hsf := henv.2 i hi
    by_cases ht0 : ((callerEnv.slots.get i).tag == 0) = true
    · simp only [ht0, ↓reduceIte]; trivial
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
      by_cases hf16 : fitsI16 ((callerEnv.slots.get i).off.toInt - callFrameBumpInt p.version p.cfg) = true
      · simp only [hf16, ↓reduceIte]
        let off16 := Int16.ofInt ((callerEnv.slots.get i).off.toInt - callFrameBumpInt p.version p.cfg)
        have haddr : vm'.getReg 10 + sextInt64 off16.toInt =
            vm.getReg 10 + sextInt64 (callerEnv.slots.get i).off.toInt := by
          rw [hr10, uint64_add_sextInt64, fitsI16_toInt hf16]
          have hsum : callFrameBumpInt p.version p.cfg +
              ((callerEnv.slots.get i).off.toInt - callFrameBumpInt p.version p.cfg) =
              (callerEnv.slots.get i).off.toInt := by omega
          rw [hsum]
        by_cases ht1 : ((callerEnv.slots.get i).tag == 1) = true
        · simp only [ht1, ↓reduceIte]
          by_cases hf32 : fitsI32 ((callerEnv.slots.get i).fOff.toInt - callFrameBumpInt p.version p.cfg) = true
          · simp only [hf32, ↓reduceIte]
            have he1 := SlotFact.elim_tag1 ht1 hsf
            apply SlotFact.holds_of_frame
            rw [hmem, haddr, he1, hr10, uint64_add_sextInt64, fitsI32_toInt hf32]
            have hsum : callFrameBumpInt p.version p.cfg +
                ((callerEnv.slots.get i).fOff.toInt - callFrameBumpInt p.version p.cfg) =
                (callerEnv.slots.get i).fOff.toInt := by omega
            rw [hsum]
          · simp only [hf32, Bool.false_eq_true, ↓reduceIte]; trivial
        · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
          by_cases ht2 : ((callerEnv.slots.get i).tag == 2) = true
          · simp only [ht2, ↓reduceIte]
            have he2 := SlotFact.elim_tag2 ht2 hsf
            apply SlotFact.holds_of_const
            rw [hmem, haddr]; exact he2
          · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
            by_cases ht3 : ((callerEnv.slots.get i).tag == 3 &&
                decide ((callerEnv.slots.get i).reg.toNat < 10)) = true
            · simp only [ht3, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht3
              have he3 := SlotFact.elim_tag3 ht3.1 hsf
              apply SlotFact.holds_of_reg ht3.2
              rw [hmem, haddr, hrNe _ ht3.2]; exact he3.2
            · simp only [ht3, Bool.false_eq_true, ↓reduceIte]; trivial
      · simp only [hf16, Bool.false_eq_true, ↓reduceIte]; trivial

/-- Certified bounded leaf-helper summary over contiguous range `[startPc, endPc)` (`≤ 64` slots). -/
structure LeafSummary where
  active     : Bool   := false
  startPc    : Nat    := 0
  endPc      : Nat    := 0
  keepMask   : UInt16 := 0
  safeAllMem : Bool   := false
  clobberLo  : Int32  := 0
  clobberHi  : Int32  := -1
  deriving Repr, DecidableEq, Inhabited

/-- Unboxed caller-frame certificate & planner output (`0` `Array (Option ...)`!). -/
structure CallerFramePlan where
  active    : Bool              := false
  reachable : BitSet            := BitSet.empty 0
  envs      : Array SlotEnv     := #[]
  summaries : Array LeafSummary := #[]
  deriving Inhabited

namespace CallerFramePlan

@[inline] def empty : CallerFramePlan := {}

@[inline] def envAt (plan : CallerFramePlan) (pc : Nat) : SlotEnv :=
  if plan.active && pc < plan.envs.size then plan.envs[pc]! else SlotEnv.top

end CallerFramePlan

@[inline] def inKeepMask (keepMask : UInt16) (r : Reg) : Bool :=
  decide (r.toNat < 10) && (((keepMask >>> r.toUInt16) &&& 1) == 1)

@[inline] def regRestoredOrKept (keepMask : UInt16) (r : Reg) : Bool :=
  (decide (6 ≤ r.toNat) && decide (r.toNat < 10)) ||
  (decide (r.toNat < 6) && inKeepMask keepMask r)

@[inline] def regSameAtExit (keepMask : UInt16) (r : Reg) : Bool :=
  decide (r.toNat < 6) || inKeepMask keepMask r

@[inline] def disjointFromClobber (lo hi : Int32) (cOff : Int) : Bool :=
  decide (hi.toInt ≤ lo.toInt ∨ cOff + 8 ≤ lo.toInt ∨ hi.toInt ≤ cOff)

/-- Transfer `(callerEnv, exitEnv)` across `.exit` of a certified leaf `sum` back to `callPc + 1`. -/
def exitReturnEnv (p : PackedIrProg) (callerEnv exitEnv : SlotEnv) (sum : LeafSummary) : SlotEnv :=
  let bumpInt := callFrameBumpInt p.version p.cfg
  let rf0 := exitEnv.regs.get 0
  let retR0 : RegFact :=
    if rf0.tag == 1 then
      let newOff := rf0.off.toInt + bumpInt
      if fitsI32 newOff then RegFact.frame (Int32.ofInt newOff) else {}
    else if rf0.tag == 2 then RegFact.const rf0.cst
    else if rf0.tag == 3 && regSameAtExit sum.keepMask rf0.reg then RegFact.copy rf0.reg
    else {}
  let regs1 := callerEnv.regs.map fun r crf =>
    if r == 0 then retR0
    else if regRestoredOrKept sum.keepMask r then
      if crf.tag == 1 || crf.tag == 2 then crf
      else if crf.tag == 3 && regRestoredOrKept sum.keepMask crf.reg then crf
      else {}
    else {}
  let baseSlots : SlotTable :=
    if sum.safeAllMem then
      callerEnv.slots.map fun csf =>
        if csf.tag == 0 then {}
        else
          let cOff := csf.off.toInt - bumpInt
          if fitsI16 cOff && disjointFromClobber sum.clobberLo sum.clobberHi (Int16.ofInt cOff).toInt then
            if csf.tag == 1 || csf.tag == 2 then csf
            else if csf.tag == 3 && regRestoredOrKept sum.keepMask csf.reg then csf
            else {}
          else {}
    else {}
  let slotsFin := forRange 8 baseSlots fun k tbl =>
    let esf := exitEnv.slots.get k.toUInt8
    if esf.tag == 0 then tbl
    else
      let newOff := esf.off.toInt + bumpInt
      if fitsI16 newOff then
        let off16 := Int16.ofInt newOff
        let mapped : SlotFact :=
          if esf.tag == 1 then
            let newFOff := esf.fOff.toInt + bumpInt
            if fitsI32 newFOff then { tag := 1, off := off16, fOff := Int32.ofInt newFOff } else {}
          else if esf.tag == 2 then { tag := 2, off := off16, cst := esf.cst }
          else if esf.tag == 3 && regSameAtExit sum.keepMask esf.reg then
            { tag := 3, off := off16, reg := esf.reg }
          else {}
        tbl.insertFact mapped
      else tbl
  { regs := regs1, slots := slotsFin }

/-! ## 5. Total Linear Certificate Checker (`checkLeafSummary`, `checkCallerFrame`) -/

@[inline] private def singleDstOk (keepMask : UInt16) (dst : Reg) : Bool :=
  decide (dst.toNat < 10) && (((keepMask >>> dst.toUInt16) &&& 1) == 0)

def opLeafRegOk (keepMask : UInt16) : IrOpView → Bool
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _
  | .fastWinLoad _ _ dst _ _ _ =>
    singleDstOk keepMask dst
  | .fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    !fusedWritesDst aop || singleDstOk keepMask dst
  | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ =>
    true
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .u128Add | .u128Sub => singleDstOk keepMask r0 && singleDstOk keepMask r1
    | .winLoadPair64 => singleDstOk keepMask r1 && singleDstOk keepMask r2
    | .pubkeyEqBranch | .winStorePair64 => true
    | _ => singleDstOk keepMask r0
  | _ => false

def opEdgesInRange (startPc endPc q : Nat) (op : IrOpView) : Bool :=
  let inR (t : Nat) : Bool := decide (startPc ≤ t) && decide (t < endPc)
  match op with
  | .empty | .exit | .callImm _ | .callSyscall _ | .callReg _ => false
  | .ja off => inR (jumpTargetPc q off)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    inR (jumpTargetPc q off) && inR (q + 1)
  | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    inR (jumpTargetPc (q + 1) brOff) && inR (q + 2)
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    let stride := if span == 0 then 1 else span.toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    inR (((q : Int) + (stride : Int) + off.toInt).toNat) && inR (q + stride)
  | op => inR (q + op.slotSpan)

def opStoreInBounds (env : SlotEnv) (lo hi : Int32) : IrOpView → Bool
  | .stx w base _ off | .stImm w base off _ =>
    let rf := env.getReg base
    let sOff := rf.off.toInt + off.toInt
    rf.tag == 1 && fitsI16 sOff &&
      decide (lo.toInt ≤ (Int16.ofInt sOff).toInt) &&
      decide ((Int16.ofInt sOff).toInt + (w.bytes.toNat : Int) ≤ hi.toInt)
  | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
    decide (lo.toInt ≤ off.toInt) && decide (off.toInt + (w.bytes.toNat : Int) ≤ hi.toInt)
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .macroOp .winStorePair64 _ _ _ _ _ _ _ _ _ =>
    false
  | _ => true

def checkLeafSlot (p : PackedIrProg) (plan : CallerFramePlan) (sum : LeafSummary) (q : Nat) : Bool :=
  let op := p.getSlot q
  match op with
  | .exit => true
  | .empty | .callImm _ | .callSyscall _ | .callReg _ | .frameBump _ => false
  | _ =>
    opLeafRegOk sum.keepMask op &&
    opEdgesInRange sum.startPc sum.endPc q op &&
    (!sum.safeAllMem || opStoreInBounds (plan.envAt q) sum.clobberLo sum.clobberHi op)

def checkLeafSummary (p : PackedIrProg) (plan : CallerFramePlan) (sum : LeafSummary) : Bool :=
  sum.active &&
  decide (sum.startPc < sum.endPc) &&
  decide (sum.endPc - sum.startPc ≤ 64) &&
  decide (sum.endPc ≤ p.numSlots) &&
  forRange (sum.endPc - sum.startPc) true fun k ok =>
    ok && checkLeafSlot p plan sum (sum.startPc + k)

def checkCallReturnViaSummary (p : PackedIrProg) (plan : CallerFramePlan) (callPc : Nat)
    (tgt : Nat) : Bool :=
  forRange plan.summaries.size false fun idx found =>
    found || (
      let sum := plan.summaries[idx]!
      sum.startPc == tgt &&
      checkLeafSummary p plan sum &&
      forRange (sum.endPc - sum.startPc) true fun k ok =>
        let q := sum.startPc + k
        ok && (p.getSlot q != .exit ||
               envEntails (exitReturnEnv p (plan.envAt callPc) (plan.envAt q) sum)
                          (plan.envAt (callPc + 1))))

@[inline] private def checkFlowTarget (p : PackedIrProg) (plan : CallerFramePlan)
    (post : SlotEnv) (tgt : Nat) : Bool :=
  if tgt < p.numSlots then
    plan.reachable.test tgt && envEntails post (plan.envAt tgt)
  else true

def checkSlotCert (p : PackedIrProg) (plan : CallerFramePlan) (pc : Nat) : Bool :=
  let op := p.getSlot pc
  match op with
  | .callReg _ => false
  | _ =>
    if !plan.reachable.test pc then true
    else
      match op with
      | .empty | .exit => true
      | .callSyscall _ =>
        if pc + 1 < p.numSlots then
          plan.reachable.test (pc + 1) && (plan.envAt (pc + 1) == SlotEnv.top)
        else true
      | .callImm tgtU32 =>
        let tgt := tgtU32.toNat
        let okCallee :=
          if tgt < p.numSlots && p.getSlot tgt != .empty then
            plan.reachable.test tgt &&
              envEntails (enterCalleeEnv p (plan.envAt pc)) (plan.envAt tgt)
          else true
        let okCont :=
          if pc + 1 < p.numSlots then
            plan.reachable.test (pc + 1) &&
              ((plan.envAt (pc + 1) == SlotEnv.top) ||
               checkCallReturnViaSummary p plan pc tgt)
          else true
        okCallee && okCont
      | .ja off =>
        checkFlowTarget p plan (transferEnv p (plan.envAt pc) op) (jumpTargetPc pc off)
      | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
        let post := transferEnv p (plan.envAt pc) op
        checkFlowTarget p plan post (jumpTargetPc pc off) && checkFlowTarget p plan post (pc + 1)
      | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
        let post := transferEnv p (plan.envAt pc) op
        checkFlowTarget p plan post (jumpTargetPc (pc + 1) brOff) &&
          checkFlowTarget p plan post (pc + 2)
      | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
        let stride := if span == 0 then 1 else span.toNat
        let off := Int16.ofUInt16 arg1.toUInt16
        let post := transferEnv p (plan.envAt pc) op
        checkFlowTarget p plan post (((pc : Int) + (stride : Int) + off.toInt).toNat) &&
          checkFlowTarget p plan post (pc + stride)
      | _ =>
        checkFlowTarget p plan (transferEnv p (plan.envAt pc) op) (pc + op.slotSpan)

/-- **Total Linear Certificate Checker (`checkCallerFrame`):** -/
def checkCallerFrame (p : PackedIrProg) (plan : CallerFramePlan) : Bool :=
  if !plan.active then true
  else
    !p.version.manualStackFrameBump &&
    (plan.envs.size == p.numSlots) &&
    (if p.entryPc < p.numSlots then
       plan.reachable.test p.entryPc && (plan.envAt p.entryPc == SlotEnv.top)
     else true) &&
    forRange p.numSlots true fun pc ok => ok && checkSlotCert p plan pc

theorem checkCallerFrame_empty (p : PackedIrProg) :
    checkCallerFrame p CallerFramePlan.empty = true := rfl

/-! ## 6. Fast `O(N)` Two-Sweep Interprocedural Planner (`planCallerFrame`, `checkedCallerFrame`) -/

private def opWrittenMaskConservative : IrOpView → Option UInt16
  | .exit => some 0
  | .empty | .callImm _ | .callSyscall _ | .callReg _ | .frameBump _ => none
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _
  | .fastWinLoad _ _ dst _ _ _ =>
    if dst.toNat < 10 then some ((1 : UInt16) <<< dst.toUInt16) else none
  | .fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    if !fusedWritesDst aop then some 0
    else if dst.toNat < 10 then some ((1 : UInt16) <<< dst.toUInt16) else none
  | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ =>
    some 0
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .u128Add | .u128Sub =>
      if r0.toNat < 10 && r1.toNat < 10 then
        some (((1 : UInt16) <<< r0.toUInt16) ||| ((1 : UInt16) <<< r1.toUInt16))
      else none
    | .winLoadPair64 =>
      if r1.toNat < 10 && r2.toNat < 10 then
        some (((1 : UInt16) <<< r1.toUInt16) ||| ((1 : UInt16) <<< r2.toUInt16))
      else none
    | .pubkeyEqBranch | .winStorePair64 => some 0
    | _ =>
      if r0.toNat < 10 then some ((1 : UInt16) <<< r0.toUInt16) else none

/-- Discover whether `tgt` begins a self-contained `≤ 64`-slot acyclic leaf helper `[tgt, endPc)`. -/
private def discoverLeafAt (p : PackedIrProg) (tgt : Nat) : LeafSummary :=
  let limit := Nat.min p.numSlots (tgt + 64)
  if tgt >= limit then {}
  else
    let (done, ok, endPc, _maxReach, wMask) :=
      forRangeFrom tgt limit (false, true, tgt, tgt, (0 : UInt16))
        fun q (done, ok, endPc, maxR, wm) =>
          if done || !ok then (done, ok, endPc, maxR, wm)
          else
            let op := p.getSlot q
            match opWrittenMaskConservative op with
            | none => (false, false, endPc, maxR, wm)
            | some m =>
              let wm' := wm ||| m
              match op with
              | .exit =>
                if q ≥ maxR then (true, true, q + 1, maxR, wm')
                else (false, true, endPc, maxR, wm')
              | .ja off =>
                let t := jumpTargetPc q off
                if tgt ≤ t && t < limit then (false, true, endPc, Nat.max maxR t, wm')
                else (false, false, endPc, maxR, wm')
              | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
                let t1 := jumpTargetPc q off
                let t2 := q + 1
                if tgt ≤ t1 && t1 < limit && t2 < limit then
                  (false, true, endPc, Nat.max maxR (Nat.max t1 t2), wm')
                else (false, false, endPc, maxR, wm')
              | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
                let t1 := jumpTargetPc (q + 1) brOff
                let t2 := q + 2
                if tgt ≤ t1 && t1 < limit && t2 < limit then
                  (false, true, endPc, Nat.max maxR (Nat.max t1 t2), wm')
                else (false, false, endPc, maxR, wm')
              | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
                let stride := if span == 0 then 1 else span.toNat
                let off := Int16.ofUInt16 arg1.toUInt16
                let t1 := ((q : Int) + (stride : Int) + off.toInt).toNat
                let t2 := q + stride
                if tgt ≤ t1 && t1 < limit && t2 < limit then
                  (false, true, endPc, Nat.max maxR (Nat.max t1 t2), wm')
                else (false, false, endPc, maxR, wm')
              | _ =>
                let t := q + op.slotSpan
                if t < limit then (false, true, endPc, Nat.max maxR t, wm')
                else (false, false, endPc, maxR, wm')
    if done && ok && tgt < endPc then
      { active := true
        startPc := tgt
        endPc := endPc
        keepMask := (0x03FF : UInt16) &&& ~~~wMask
        safeAllMem := false
        clobberLo := 0
        clobberHi := -1 }
    else {}

@[inline] private def mergeIntoSlot (p : PackedIrProg) (pinnedTop : BitSet)
    (reach initBs : BitSet) (envs : Array SlotEnv) (tgt : Nat) (incoming : SlotEnv) :
    BitSet × BitSet × Array SlotEnv :=
  if tgt < p.numSlots then
    let reach' := reach.set tgt
    if pinnedTop.test tgt then
      (reach', initBs.set tgt, envs.set! tgt SlotEnv.top)
    else if initBs.test tgt then
      (reach', initBs, envs.set! tgt (meetEnv envs[tgt]! incoming))
    else
      (reach', initBs.set tgt, envs.set! tgt incoming)
  else (reach, initBs, envs)

private def propagateFlowOp (p : PackedIrProg) (pinnedTop : BitSet)
    (pc : Nat) (op : IrOpView) (post : SlotEnv)
    (reach initBs : BitSet) (envs : Array SlotEnv) : BitSet × BitSet × Array SlotEnv :=
  match op with
  | .ja off => mergeIntoSlot p pinnedTop reach initBs envs (jumpTargetPc pc off) post
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    let (r1, i1, e1) := mergeIntoSlot p pinnedTop reach initBs envs (jumpTargetPc pc off) post
    mergeIntoSlot p pinnedTop r1 i1 e1 (pc + 1) post
  | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    let (r1, i1, e1) := mergeIntoSlot p pinnedTop reach initBs envs (jumpTargetPc (pc + 1) brOff) post
    mergeIntoSlot p pinnedTop r1 i1 e1 (pc + 2) post
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    let stride := if span == 0 then 1 else span.toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    let t1 := ((pc : Int) + (stride : Int) + off.toInt).toNat
    let (r1, i1, e1) := mergeIntoSlot p pinnedTop reach initBs envs t1 post
    mergeIntoSlot p pinnedTop r1 i1 e1 (pc + stride) post
  | _ => mergeIntoSlot p pinnedTop reach initBs envs (pc + op.slotSpan) post

/-- Sweep a discovered leaf `[sum.startPc, sum.endPc)` and refine its `safeAllMem`/`clobberLo`/`clobberHi`. -/
private def sweepAndSummarizeLeaf (p : PackedIrProg) (pinnedTop : BitSet) (sum : LeafSummary)
    (reach initBs : BitSet) (envs : Array SlotEnv) :
    LeafSummary × BitSet × BitSet × Array SlotEnv :=
  let (reach1, init1, envs1, safeMem, lo, hi) :=
    forRange (sum.endPc - sum.startPc) (reach, initBs, envs, true, (0 : Int32), (-1 : Int32))
      fun k (r, ib, ev, sm, cLo, cHi) =>
        let q := sum.startPc + k
        if !r.test q then (r, ib, ev, sm, cLo, cHi)
        else
          let envQ := ev[q]!
          let op := p.getSlot q
          let (sm', cLo', cHi') : Bool × Int32 × Int32 :=
            match op with
            | .stx w base _ off | .stImm w base off _ =>
              let rf := envQ.getReg base
              let sOff := rf.off.toInt + off.toInt
              if sm && rf.tag == 1 && fitsI16 sOff then
                let a := (Int16.ofInt sOff).toInt
                let b := a + (w.bytes.toNat : Int)
                if fitsI32 a && fitsI32 b then
                  let a32 := Int32.ofInt a
                  let b32 := Int32.ofInt b
                  if cHi < cLo then (true, a32, b32)
                  else (true, if a32 < cLo then a32 else cLo, if cHi < b32 then b32 else cHi)
                else (false, 0, -1)
              else (false, 0, -1)
            | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
              let a := off.toInt
              let b := a + (w.bytes.toNat : Int)
              if sm && fitsI32 a && fitsI32 b then
                let a32 := Int32.ofInt a
                let b32 := Int32.ofInt b
                if cHi < cLo then (true, a32, b32)
                else (true, if a32 < cLo then a32 else cLo, if cHi < b32 then b32 else cHi)
              else (false, 0, -1)
            | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
            | .macroOp .winStorePair64 _ _ _ _ _ _ _ _ _ =>
              (false, 0, -1)
            | _ => (sm, cLo, cHi)
          match op with
          | .empty | .exit | .callImm _ | .callSyscall _ | .callReg _ =>
            (r, ib, ev, sm', cLo', cHi')
          | _ =>
            let post := transferEnv p envQ op
            let (r', ib', ev') := propagateFlowOp p pinnedTop q op post r ib ev
            (r', ib', ev', sm', cLo', cHi')
  ({ sum with safeAllMem := safeMem, clobberLo := lo, clobberHi := hi }, reach1, init1, envs1)

private def findSummaryIdx (summaries : Array LeafSummary) (tgt : Nat) : Nat :=
  forRange summaries.size summaries.size fun idx found =>
    if found < summaries.size then found
    else if summaries[idx]!.active && summaries[idx]!.startPc == tgt then idx
    else summaries.size

private def runOnePlannerSweep (p : PackedIrProg) (pinnedTop : BitSet)
    (initEnvs : Array SlotEnv) (initReach initSet : BitSet) (summaries : Array LeafSummary) :
    BitSet × Array SlotEnv × Array LeafSummary :=
  let (reachF, _, envsF, sumsF) :=
    forRange p.numSlots (initReach, initSet, initEnvs, summaries)
      fun pc (reach, initBs, envs, sums) =>
        if !reach.test pc then (reach, initBs, envs, sums)
        else
          let envPc := envs[pc]!
          let op := p.getSlot pc
          match op with
          | .empty | .exit | .callReg _ => (reach, initBs, envs, sums)
          | .callSyscall _ =>
            let (r1, i1, e1) := mergeIntoSlot p pinnedTop reach initBs envs (pc + 1) SlotEnv.top
            (r1, i1, e1, sums)
          | .callImm tgtU32 =>
            let tgt := tgtU32.toNat
            let (r1, i1, e1) :=
              if tgt < p.numSlots && p.getSlot tgt != .empty then
                mergeIntoSlot p pinnedTop reach initBs envs tgt (enterCalleeEnv p envPc)
              else (reach, initBs, envs)
            let sIdx := findSummaryIdx sums tgt
            if sIdx < sums.size then
              let (sum', r2, i2, e2) := sweepAndSummarizeLeaf p pinnedTop sums[sIdx]! r1 i1 e1
              let sums' := sums.set! sIdx sum'
              let (hasExit, retEnv) :=
                forRange (sum'.endPc - sum'.startPc) (false, SlotEnv.top) fun k (he, acc) =>
                  let q := sum'.startPc + k
                  if r2.test q && p.getSlot q == .exit then
                    let re := exitReturnEnv p envPc e2[q]! sum'
                    if he then (true, meetEnv acc re) else (true, re)
                  else (he, acc)
              let postCont := if hasExit then retEnv else SlotEnv.top
              let (r3, i3, e3) := mergeIntoSlot p pinnedTop r2 i2 e2 (pc + 1) postCont
              (r3, i3, e3, sums')
            else
              let (r2, i2, e2) := mergeIntoSlot p pinnedTop r1 i1 e1 (pc + 1) SlotEnv.top
              (r2, i2, e2, sums)
          | _ =>
            let post := transferEnv p envPc op
            let (r1, i1, e1) := propagateFlowOp p pinnedTop pc op post reach initBs envs
            (r1, i1, e1, sums)
  (reachF, envsF, sumsF)

/-- **Fast `O(N)` Two-Sweep Interprocedural Caller-Frame Planner (`planCallerFrame`):** -/
def planCallerFrame (p : PackedIrProg) : CallerFramePlan :=
  let n := p.numSlots
  if p.slots.size != 16 * n || n == 0 || !(decide (n < 2 ^ 23)) ||
     p.version.manualStackFrameBump then
    CallerFramePlan.empty
  else
    let (hasCallReg, pinnedTop, _seenTargets, summaries0) :=
      forRange n (false, (BitSet.empty n).set p.entryPc, BitSet.empty n, (#[] : Array LeafSummary))
        fun pc (hcr, pin, seen, sums) =>
          let op := p.getSlot pc
          match op with
          | .callReg _ => (true, pin, seen, sums)
          | .callSyscall _ => (hcr, pin.set (pc + 1), seen, sums)
          | .callImm tgtU32 =>
            let tgt := tgtU32.toNat
            if tgt < n && !seen.test tgt then
              let sum := discoverLeafAt p tgt
              let sums' := if sum.active then sums.push sum else sums
              (hcr, pin, seen.set tgt, sums')
            else (hcr, pin, seen, sums)
          | .ja off =>
            let t := jumpTargetPc pc off
            (hcr, if t ≤ pc then pin.set t else pin, seen, sums)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            let t := jumpTargetPc pc off
            (hcr, if t ≤ pc then pin.set t else pin, seen, sums)
          | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
            let t := jumpTargetPc (pc + 1) brOff
            (hcr, if t ≤ pc then pin.set t else pin, seen, sums)
          | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
            let stride := if span == 0 then 1 else span.toNat
            let off := Int16.ofUInt16 arg1.toUInt16
            let t := ((pc : Int) + (stride : Int) + off.toInt).toNat
            (hcr, if t ≤ pc then pin.set t else pin, seen, sums)
          | _ => (hcr, pin, seen, sums)
    if hasCallReg then CallerFramePlan.empty
    else
      let baseEnvs := Array.replicate n SlotEnv.top
      let baseReach := if p.entryPc < n then (BitSet.empty n).set p.entryPc else BitSet.empty n
      let (_, envs1, sums1) := runOnePlannerSweep p pinnedTop baseEnvs baseReach baseReach summaries0
      let calleeSeedSet :=
        forRange sums1.size baseReach fun idx bs =>
          let s := sums1[idx]!
          if s.active && s.startPc < n then bs.set s.startPc else bs
      let seedEnvs2 :=
        forRange sums1.size baseEnvs fun idx ev =>
          let s := sums1[idx]!
          if s.active && s.startPc < n then ev.set! s.startPc envs1[s.startPc]! else ev
      let (reach2, envs2, sums2) :=
        runOnePlannerSweep p pinnedTop seedEnvs2 baseReach calleeSeedSet sums1
      { active := true, reachable := reach2, envs := envs2, summaries := sums2 }

/-- **Certified Caller-Frame Plan (`checkedCallerFrame`):**
    Runs `planCallerFrame p`, validates via `checkCallerFrame`, and falls back to
    `CallerFramePlan.empty` if any certificate obligation fails. -/
def checkedCallerFrame (p : PackedIrProg) : CallerFramePlan :=
  let cand := planCallerFrame p
  if checkCallerFrame p cand then cand else CallerFramePlan.empty

theorem checkedCallerFrame_valid (p : PackedIrProg) :
    checkCallerFrame p (checkedCallerFrame p) = true := by
  unfold checkedCallerFrame
  dsimp only
  split
  · assumption
  · exact checkCallerFrame_empty p

/-! ## 7. Call-Stack & Leaf-Execution Invariant (`checkCallerFrame` Operational Soundness) -/

private theorem opLeafRegOk_preserves (p : PackedIrProg) (sys : SyscallHandler)
    (keepMask : UInt16) (op : IrOpView) (st st' : PackedIrState)
    (hok : opLeafRegOk keepMask op = true) :
    (stepOpView p sys op st false = .cont st' →
      st'.vm.getReg 10 = st.vm.getReg 10 ∧
      ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv →
      st'.vm.getReg 10 = st.vm.getReg 10 ∧
      ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) := by
  have h1 : ∀ {d : Reg} {v : UInt64} {vm0 : VmState} {npc : Nat},
      singleDstOk keepMask d = true →
      vm0.regs = st.vm.regs →
      ({ vm0.setReg d v with pc := npc } : VmState).getReg 10 = st.vm.getReg 10 ∧
      ∀ r : Reg, inKeepMask keepMask r = true →
        ({ vm0.setReg d v with pc := npc } : VmState).getReg r = st.vm.getReg r := by
    intro d v vm0 npc hd hregs
    simp only [singleDstOk, Bool.and_eq_true, decide_eq_true_eq] at hd
    have hget0 : ∀ x, vm0.getReg x = st.vm.getReg x := fun x => by unfold VmState.getReg; rw [hregs]
    have hd10 : (10 : Reg) ≠ d := fun h => by rw [← h] at hd; exact absurd hd.1 (by decide)
    refine ⟨(vmState_getReg_setReg_ne vm0 d 10 v hd10).trans (hget0 10), fun r hr => ?_⟩
    simp only [inKeepMask, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hne : r ≠ d := fun he => by
      subst he
      have h0 := beq_iff_eq.mp hd.2
      have h1' := beq_iff_eq.mp hr.2
      rw [h0] at h1'; cases h1'
    exact (vmState_getReg_setReg_ne vm0 d r v hne).trans (hget0 r)
  have h2 : ∀ {d1 d2 : Reg} {v1 v2 : UInt64} {vm0 : VmState} {npc : Nat},
      singleDstOk keepMask d1 = true → singleDstOk keepMask d2 = true →
      vm0.regs = st.vm.regs →
      ({ (vm0.setReg d1 v1).setReg d2 v2 with pc := npc } : VmState).getReg 10 = st.vm.getReg 10 ∧
      ∀ r : Reg, inKeepMask keepMask r = true →
        ({ (vm0.setReg d1 v1).setReg d2 v2 with pc := npc } : VmState).getReg r = st.vm.getReg r := by
    intro d1 d2 v1 v2 vm0 npc hd1 hd2 hregs
    simp only [singleDstOk, Bool.and_eq_true, decide_eq_true_eq] at hd1 hd2
    have hget0 : ∀ x, vm0.getReg x = st.vm.getReg x := fun x => by unfold VmState.getReg; rw [hregs]
    have h10_1 : (10 : Reg) ≠ d1 := fun h => by rw [← h] at hd1; exact absurd hd1.1 (by decide)
    have h10_2 : (10 : Reg) ≠ d2 := fun h => by rw [← h] at hd2; exact absurd hd2.1 (by decide)
    refine ⟨(vmState_getReg_setReg_ne _ d2 10 v2 h10_2).trans
              ((vmState_getReg_setReg_ne vm0 d1 10 v1 h10_1).trans (hget0 10)), fun r hr => ?_⟩
    simp only [inKeepMask, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hne1 : r ≠ d1 := fun he => by
      subst he; have h0 := beq_iff_eq.mp hd1.2; have h1' := beq_iff_eq.mp hr.2
      rw [h0] at h1'; cases h1'
    have hne2 : r ≠ d2 := fun he => by
      subst he; have h0 := beq_iff_eq.mp hd2.2; have h1' := beq_iff_eq.mp hr.2
      rw [h0] at h1'; cases h1'
    exact (vmState_getReg_setReg_ne _ d2 r v2 hne2).trans
      ((vmState_getReg_setReg_ne vm0 d1 r v1 hne1).trans (hget0 r))
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
      (nextSt.vm.getReg 10 = st.vm.getReg 10 ∧
       ∀ r : Reg, inKeepMask keepMask r = true → nextSt.vm.getReg r = st.vm.getReg r) →
      (stepMacroCond st cost oocPc nextSt = .cont st' →
        st'.vm.getReg 10 = st.vm.getReg 10 ∧
        ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv →
        st'.vm.getReg 10 = st.vm.getReg 10 ∧
        ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) := by
    intro cost oocPc nextSt hn
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact hn
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact hn
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code fvm memAt = .cont st' →
        st'.vm.getReg 10 = st.vm.getReg 10 ∧
        ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code fvm memAt = .contSpan e st' sv →
        st'.vm.getReg 10 = st.vm.getReg 10 ∧
        ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) := by
    intro _ _ _ _
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  cases op with
  | empty | callImm _ | callSyscall _ | callReg _ | exit | frameBump _ => cases hok
  | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _
  | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [opLeafRegOk] at hok
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact h1 hok rfl
  | endian _ dst | lddw dst _ =>
    simp only [opLeafRegOk] at hok
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact h1 hok rfl
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨rfl, fun _ _ => rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨rfl, fun _ _ => rfl⟩
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact ⟨rfl, fun _ _ => rfl⟩
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]; exact hmc ⟨rfl, fun _ _ => rfl⟩
  | fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    simp only [opLeafRegOk, Bool.or_eq_true, Bool.not_eq_true'] at hok
    simp only [stepOpView]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    dsimp only [PackedIrState.clearWins]
    rcases hok with hnw | hd
    · simp only [hnw, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
    · split
      · exact h1 (npc := 0) hd rfl
      · exact ⟨rfl, fun _ _ => rfl⟩
  | macroOp kind _ _ _ r0 r1 r2 _ arg0 _ =>
    simp only [opLeafRegOk] at hok
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc (h1 hok rfl)
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
      simp only [stepMacroOp]; exact hmc (h1 hok rfl)
    | u128Add | u128Sub =>
      simp only [Bool.and_eq_true] at hok
      simp only [stepMacroOp]; exact hmc (h2 hok.1 hok.2 rfl)
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc (h1 hok rfl)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc (h1 hok rfl)
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc (h1 hok rfl)
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact hmc ⟨rfl, fun _ _ => rfl⟩
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · exact hmc ⟨rfl, fun _ _ => rfl⟩
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      simp only [Bool.and_eq_true] at hok
      simp only [stepMacroOp]
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; exact h2 hok.1 hok.2 rfl
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat),
          (stepWinStorePairCold p st ra rb npc = .cont st' →
            st'.vm.getReg 10 = st.vm.getReg 10 ∧
            ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) ∧
          (∀ e sv, stepWinStorePairCold p st ra rb npc = .contSpan e st' sv →
            st'.vm.getReg 10 = st.vm.getReg 10 ∧
            ∀ r : Reg, inKeepMask keepMask r = true → st'.vm.getReg r = st.vm.getReg r) := by
        intro ra rb npc; unfold stepWinStorePairCold
        generalize p.getSlot (st.vm.pc + 1) = op1
        cases op1 with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact hmf
            refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
            injection h with _ h _; subst h; exact ⟨rfl, fun _ _ => rfl⟩
          | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
          injection h with _ h _; subst h; exact ⟨rfl, fun _ _ => rfl⟩
        · exact hcw _ _ _
      · exact hcw _ _ _

private theorem opEdgesInRange_sound {p : PackedIrProg} {startPc endPc q t : Nat}
    (hok : opEdgesInRange startPc endPc q (p.getSlot q) = true)
    (he : HasFlowEdge p q t) : startPc ≤ t ∧ t < endPc := by
  unfold opEdgesInRange at hok
  unfold HasFlowEdge at he
  generalize p.getSlot q = op at hok he
  revert hok he
  cases op with
  | empty | exit | callImm _ | callSyscall _ | callReg _ => intro _ h; exact False.elim h
  | ja off =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro h ht; subst ht; exact h
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨h1, h2⟩ (rfl | rfl)
    · exact h1
    · exact h2
  | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨h1, h2⟩ (rfl | rfl)
    · exact h1
    · exact h2
  | macroOp kind span _ _ _ _ _ _ _ arg1 =>
    cases kind with
    | pubkeyEqBranch =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨h1, h2⟩ (rfl | rfl)
      · exact h1
      · exact h2
    | _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro h ht; subst ht; exact h
  | _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro h ht; subst ht; exact h

private theorem opStoreInBounds_preserves (p : PackedIrProg) (sys : SyscallHandler)
    (env : SlotEnv) (lo hi : Int32) (op : IrOpView) (st st' : PackedIrState)
    (hni : ∀ t, op ≠ .callImm t) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit)
    (henv : env.Holds p.cfg st.vm)
    (hok : opStoreInBounds env lo hi op = true) :
    (stepOpView p sys op st false = .cont st' →
      ∀ (cOff : Int16) (v : UInt64),
        disjointFromClobber lo hi cOff.toInt = true →
        st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v →
        st'.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv →
      ∀ (cOff : Int16) (v : UInt64),
        disjointFromClobber lo hi cOff.toInt = true →
        st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v →
        st'.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v) := by
  have hmc : ∀ (cost : Nat) (oocPc : Nat → Nat) (nextSt : PackedIrState),
      nextSt.vm.mem = st.vm.mem →
      (stepMacroCond st cost oocPc nextSt = .cont st' →
        ∀ (cOff : Int16) (v : UInt64),
          disjointFromClobber lo hi cOff.toInt = true →
          st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v →
          st'.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv →
        ∀ (cOff : Int16) (v : UInt64),
          disjointFromClobber lo hi cOff.toInt = true →
          st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v →
          st'.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 cOff.toInt) = some v) := by
    intro cost oocPc nextSt hm
    refine ⟨fun h _ _ _ hld => ?_, fun _ _ h _ _ _ hld => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; rw [hm]; exact hld
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; rw [hm]; exact hld
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} {P : Prop},
      (stepMacroFaultAt st slotIdx code fvm memAt = .cont st' → P) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code fvm memAt = .contSpan e st' sv → P) := by
    intro _ _ _ _ _
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm t => exact absurd rfl (hni t)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ => cases hok
  | stx w base src off | stImm w base off src =>
    simp only [opStoreInBounds, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨ht1, hf16⟩, hlo⟩, hhi⟩
    have hrf := RegFact.elim_tag1 ht1 (SlotEnv.getReg_holds henv base)
    have haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt =
        st.vm.getReg 10 + sextInt64 (Int16.ofInt ((env.getReg base).off.toInt + off.toInt)).toInt := by
      change st.vm.getReg base + sextInt64 off.toInt = _
      rw [hrf, uint64_add_sextInt64, fitsI16_toInt hf16]
    simp only [stepOpView, haddr]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i mem' hst
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      intro cOff v hdisj hld
      simp only [disjointFromClobber, decide_eq_true_eq] at hdisj
      have hwpos := (memWidth_bytes_pos w).1
      exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg st.vm.mem mem'
        (st.vm.getReg 10) cOff (Int16.ofInt ((env.getReg base).off.toInt + off.toInt)) w _ v hld hst
        (by omega)
  | fastFrameStoreReg w src off | fastFrameStoreImm w off src =>
    simp only [opStoreInBounds, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i mem' hst
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      intro cOff v hdisj hld
      simp only [disjointFromClobber, decide_eq_true_eq] at hdisj
      have hwpos := (memWidth_bytes_pos w).1
      exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg st.vm.mem mem'
        (st.vm.getReg 10) cOff off w _ v hld hst (by omega)
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact fun _ _ _ hld => hld
  | endian _ _ | lddw _ _ | frameBump _ | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
  | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact fun _ _ _ hld => hld
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact fun _ _ _ hld => hld
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]
    exact hmc _ _ _ rfl
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h; exact fun _ _ _ hld => hld
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    cases kind with
    | winStorePair64 => cases hok
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepOpView, stepMacroOp, stepMacroFixed]
      exact hmc _ _ _ rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepOpView, stepMacroOp]
      exact hmc _ _ _ rfl
    | constUdiv64 =>
      simp only [stepOpView, stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc _ _ _ rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc _ _ _ rfl
    | constUdiv32 =>
      simp only [stepOpView, stepMacroOp, stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc _ _ _ rfl
    | pubkeyEqBranch =>
      simp only [stepOpView, stepMacroOp]; split
      · split
        · exact hmc _ _ _ rfl
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · exact hmc _ _ _ rfl
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      simp only [stepOpView, stepMacroOp]
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; exact fun _ _ _ hld => hld

/-- Relational invariant linking caller state `vmC` (at `callPc`) and live leaf state `vmL`. -/
structure LeafRunInv (p : PackedIrProg) (plan : CallerFramePlan) (sum : LeafSummary)
    (callPc : Nat) (vmC vmL : VmState) : Prop where
  callLt      : callPc + 1 < p.numSlots
  contReach   : plan.reachable.test (callPc + 1) = true
  callerWf    : RegsWf vmC
  callerHolds : (plan.envAt callPc).Holds p.cfg vmC
  sumOk       : checkLeafSummary p plan sum = true
  exitsOk     : ∀ q, sum.startPc ≤ q → q < sum.endPc → p.getSlot q = .exit →
    envEntails (exitReturnEnv p (plan.envAt callPc) (plan.envAt q) sum)
               (plan.envAt (callPc + 1)) = true
  pcInLeaf    : sum.startPc ≤ vmL.pc ∧ vmL.pc < sum.endPc
  r10Shift    : vmL.getReg 10 = vmC.getReg 10 + sextInt64 (callFrameBumpInt p.version p.cfg)
  keptRegs    : ∀ r : Reg, inKeepMask sum.keepMask r = true → vmL.getReg r = vmC.getReg r
  memKept     : sum.safeAllMem = true →
    ∀ (cOff : Int16) (v : UInt64),
      disjointFromClobber sum.clobberLo sum.clobberHi cOff.toInt = true →
      vmC.mem.loadWithCfg p.cfg .b8 (vmL.getReg 10 + sextInt64 cOff.toInt) = some v →
      vmL.mem.loadWithCfg p.cfg .b8 (vmL.getReg 10 + sextInt64 cOff.toInt) = some v
  framesEq    : vmL.frames = vmC.frames.push {
    savedR6 := vmC.getReg 6, savedR7 := vmC.getReg 7,
    savedR8 := vmC.getReg 8, savedR9 := vmC.getReg 9,
    savedR10 := vmC.getReg 10, returnPc := callPc + 1 }

private theorem array_push_back! {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v).back! = v := by
  have hlt : a.size < (a.push v).size := by rw [Array.size_push]; omega
  simp only [Array.back!]
  rw [Array.size_push, Nat.add_sub_cancel, getElem!_pos _ a.size hlt, Array.getElem_push_eq]

private theorem array_push_pop {α : Type} (a : Array α) (v : α) : (a.push v).pop = a := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_pop, Array.getElem_push_lt hi2]

set_option maxHeartbeats 1200000 in
/-- **Soundness of `exitReturnEnv` across `.exit` from a `LeafRunInv` state:** -/
private theorem exitReturnEnv_sound (p : PackedIrProg) (plan : CallerFramePlan)
    (sum : LeafSummary) (callPc : Nat) (vmC vmL : VmState)
    (hwfL : RegsWf vmL) (henvL : (plan.envAt vmL.pc).Holds p.cfg vmL)
    (hrun : LeafRunInv p plan sum callPc vmC vmL) :
    let vm1 := { vmL with cu := vmL.cu - 1 }
    let frame := vm1.frames.back!
    let vm' := vm1.setReg 6 frame.savedR6
      |>.setReg 7 frame.savedR7
      |>.setReg 8 frame.savedR8
      |>.setReg 9 frame.savedR9
      |>.setReg 10 frame.savedR10
    let vmRet := { vm' with frames := vm1.frames.pop, pc := frame.returnPc }
    (exitReturnEnv p (plan.envAt callPc) (plan.envAt vmL.pc) sum).Holds p.cfg vmRet := by
  intro vm1 frame vm' vmRet
  have hfr : frame = {
      savedR6 := vmC.getReg 6, savedR7 := vmC.getReg 7,
      savedR8 := vmC.getReg 8, savedR9 := vmC.getReg 9,
      savedR10 := vmC.getReg 10, returnPc := callPc + 1 } := by
    dsimp only [frame, vm1]; rw [hrun.framesEq, array_push_back!]
  have hwf6 : RegsWf (vm1.setReg 6 frame.savedR6) := setReg_preserves_regsWf _ _ _ hwfL
  have hwf7 : RegsWf ((vm1.setReg 6 frame.savedR6).setReg 7 frame.savedR7) := setReg_preserves_regsWf _ _ _ hwf6
  have hwf8 : RegsWf (((vm1.setReg 6 frame.savedR6).setReg 7 frame.savedR7).setReg 8 frame.savedR8) :=
    setReg_preserves_regsWf _ _ _ hwf7
  have hwf9 : RegsWf ((((vm1.setReg 6 frame.savedR6).setReg 7 frame.savedR7).setReg 8 frame.savedR8).setReg 9 frame.savedR9) :=
    setReg_preserves_regsWf _ _ _ hwf8
  have hlt10 : (10 : Reg).toNat <
      ((((vm1.setReg 6 frame.savedR6).setReg 7 frame.savedR7).setReg 8 frame.savedR8).setReg 9 frame.savedR9).regs.size := by
    change 10 < _; unfold RegsWf at hwf9; omega
  have hr10 : vmRet.getReg 10 = vmC.getReg 10 := by
    change vm'.getReg 10 = _
    rw [vmState_getReg_setReg_self _ 10 _ hlt10, hfr]
  have hrLow : ∀ r : Reg, r.toNat < 6 → vmRet.getReg r = vmL.getReg r := fun r hr => by
    have ne10 : r ≠ 10 := fun h => by subst h; exact absurd hr (by decide)
    have ne9  : r ≠ 9  := fun h => by subst h; exact absurd hr (by decide)
    have ne8  : r ≠ 8  := fun h => by subst h; exact absurd hr (by decide)
    have ne7  : r ≠ 7  := fun h => by subst h; exact absurd hr (by decide)
    have ne6  : r ≠ 6  := fun h => by subst h; exact absurd hr (by decide)
    change vm'.getReg r = vmL.getReg r
    rw [vmState_getReg_setReg_ne _ 10 r _ ne10, vmState_getReg_setReg_ne _ 9 r _ ne9,
        vmState_getReg_setReg_ne _ 8 r _ ne8, vmState_getReg_setReg_ne _ 7 r _ ne7,
        vmState_getReg_setReg_ne _ 6 r _ ne6]
    rfl
  have hrSaved : ∀ r : Reg, 6 ≤ r.toNat → r.toNat < 10 → vmRet.getReg r = vmC.getReg r := by
    intro r hlo hhi
    have hcases : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
      have : r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 := by omega
      rcases this with h6 | h7 | h8 | h9
      · exact .inl (UInt8.toNat_inj.mp h6)
      · exact .inr (.inl (UInt8.toNat_inj.mp h7))
      · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h8)))
      · exact .inr (.inr (.inr (UInt8.toNat_inj.mp h9)))
    change vm'.getReg r = vmC.getReg r
    rcases hcases with rfl | rfl | rfl | rfl
    · have hlt6 : (6 : Reg).toNat < vm1.regs.size := by change 6 < vmL.regs.size; unfold RegsWf at hwfL; omega
      rw [vmState_getReg_setReg_ne _ 10 6 _ (by decide),
          vmState_getReg_setReg_ne _ 9 6 _ (by decide),
          vmState_getReg_setReg_ne _ 8 6 _ (by decide),
          vmState_getReg_setReg_ne _ 7 6 _ (by decide),
          vmState_getReg_setReg_self _ 6 _ hlt6, hfr]
    · have hlt7 : (7 : Reg).toNat < (vm1.setReg 6 frame.savedR6).regs.size := by
        change 7 < _; unfold RegsWf at hwf6; omega
      rw [vmState_getReg_setReg_ne _ 10 7 _ (by decide),
          vmState_getReg_setReg_ne _ 9 7 _ (by decide),
          vmState_getReg_setReg_ne _ 8 7 _ (by decide),
          vmState_getReg_setReg_self _ 7 _ hlt7, hfr]
    · have hlt8 : (8 : Reg).toNat < ((vm1.setReg 6 frame.savedR6).setReg 7 frame.savedR7).regs.size := by
        change 8 < _; unfold RegsWf at hwf7; omega
      rw [vmState_getReg_setReg_ne _ 10 8 _ (by decide),
          vmState_getReg_setReg_ne _ 9 8 _ (by decide),
          vmState_getReg_setReg_self _ 8 _ hlt8, hfr]
    · have hlt9 : (9 : Reg).toNat < (((vm1.setReg 6 frame.savedR6).setReg 7 frame.savedR7).setReg 8 frame.savedR8).regs.size := by
        change 9 < _; unfold RegsWf at hwf8; omega
      rw [vmState_getReg_setReg_ne _ 10 9 _ (by decide),
          vmState_getReg_setReg_self _ 9 _ hlt9, hfr]
  have hRestoredEq : ∀ r : Reg, regRestoredOrKept sum.keepMask r = true →
      r.toNat < 10 ∧ vmRet.getReg r = vmC.getReg r := by
    intro r hrk
    simp only [regRestoredOrKept, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrk
    rcases hrk with ⟨h6, h10⟩ | ⟨h6, hkm⟩
    · exact ⟨h10, hrSaved r h6 h10⟩
    · exact ⟨by omega, (hrLow r h6).trans (hrun.keptRegs r hkm)⟩
  have hSameExitEq : ∀ r : Reg, regSameAtExit sum.keepMask r = true →
      r.toNat < 10 ∧ vmRet.getReg r = vmL.getReg r := by
    intro r hse
    simp only [regSameAtExit, Bool.or_eq_true, decide_eq_true_eq] at hse
    rcases hse with h6 | hkm
    · exact ⟨by omega, hrLow r h6⟩
    · have hk0 := hkm
      simp only [inKeepMask, Bool.and_eq_true, decide_eq_true_eq] at hk0
      by_cases h6 : r.toNat < 6
      · exact ⟨hk0.1, hrLow r h6⟩
      · exact ⟨hk0.1, (hrSaved r (by omega) hk0.1).trans (hrun.keptRegs r hkm).symm⟩
  have hmemRet : vmRet.mem = vmL.mem := rfl
  have hr10Shift := hrun.r10Shift
  dsimp only [exitReturnEnv]
  generalize callFrameBumpInt p.version p.cfg = bumpInt at hr10Shift ⊢
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [RegBank.get_map _ _ r hr]
    by_cases hr0 : (r == 0) = true
    · simp only [hr0, ↓reduceIte]
      have rfl0 := beq_iff_eq.mp hr0; subst rfl0
      have hrf0 := henvL.1 0 (by decide)
      have hget0 : vmRet.getReg 0 = vmL.getReg 0 := hrLow 0 (by decide)
      by_cases ht1 : (((plan.envAt vmL.pc).regs.get 0).tag == 1) = true
      · simp only [ht1, ↓reduceIte]
        by_cases hf32 : fitsI32 (((plan.envAt vmL.pc).regs.get 0).off.toInt + bumpInt) = true
        · simp only [hf32, ↓reduceIte]
          have he1 := RegFact.elim_tag1 ht1 hrf0
          apply RegFact.holds_of_frame
          rw [hget0, he1, hr10Shift, hr10, uint64_add_sextInt64, fitsI32_toInt hf32,
              Int.add_comm]
        · simp only [hf32, Bool.false_eq_true, ↓reduceIte]; trivial
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
        by_cases ht2 : (((plan.envAt vmL.pc).regs.get 0).tag == 2) = true
        · simp only [ht2, ↓reduceIte]
          have he2 := RegFact.elim_tag2 ht2 hrf0
          apply RegFact.holds_of_const; rw [hget0]; exact he2
        · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
          by_cases ht3 : (((plan.envAt vmL.pc).regs.get 0).tag == 3 &&
              regSameAtExit sum.keepMask ((plan.envAt vmL.pc).regs.get 0).reg) = true
          · simp only [ht3, ↓reduceIte]
            simp only [Bool.and_eq_true] at ht3
            have he3 := RegFact.elim_tag3 ht3.1 hrf0
            obtain ⟨hregLt, hregEq⟩ := hSameExitEq _ ht3.2
            apply RegFact.holds_of_copy hregLt
            rw [hget0, hregEq]; exact he3.2
          · simp only [ht3, Bool.false_eq_true, ↓reduceIte]; trivial
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
      by_cases hrk : regRestoredOrKept sum.keepMask r = true
      · simp only [hrk, ↓reduceIte]
        have hcrf := hrun.callerHolds.1 r hr
        have hgetR := (hRestoredEq r hrk).2
        by_cases ht12 : (((plan.envAt callPc).regs.get r).tag == 1 ||
            ((plan.envAt callPc).regs.get r).tag == 2) = true
        · simp only [ht12, ↓reduceIte]
          rcases Bool.or_eq_true_iff.mp ht12 with ht1 | ht2
          · have he1 := RegFact.elim_tag1 ht1 hcrf
            unfold RegFact.Holds
            simp only [show ((plan.envAt callPc).regs.get r).tag = 1 from beq_iff_eq.mp ht1]
            simpa [hgetR, hr10] using he1
          · have he2 := RegFact.elim_tag2 ht2 hcrf
            unfold RegFact.Holds
            simp only [show ((plan.envAt callPc).regs.get r).tag = 2 from beq_iff_eq.mp ht2]
            simpa [hgetR] using he2
        · simp only [ht12, Bool.false_eq_true, ↓reduceIte]
          by_cases ht3 : (((plan.envAt callPc).regs.get r).tag == 3 &&
              regRestoredOrKept sum.keepMask ((plan.envAt callPc).regs.get r).reg) = true
          · simp only [ht3, ↓reduceIte]
            simp only [Bool.and_eq_true] at ht3
            have he3 := RegFact.elim_tag3 ht3.1 hcrf
            unfold RegFact.Holds
            simp only [show ((plan.envAt callPc).regs.get r).tag = 3 from beq_iff_eq.mp ht3.1]
            simpa [hgetR, (hRestoredEq _ ht3.2).2] using he3
          · simp only [ht3, Bool.false_eq_true, ↓reduceIte]; trivial
      · simp only [hrk, Bool.false_eq_true, ↓reduceIte]; trivial
  · have hbase : ∀ i : UInt8, i.toNat < 8 →
        SlotFact.Holds p.cfg vmRet
          ((if sum.safeAllMem then
              (plan.envAt callPc).slots.map fun csf =>
                if csf.tag == 0 then {}
                else
                  let cOff := csf.off.toInt - bumpInt
                  if fitsI16 cOff && disjointFromClobber sum.clobberLo sum.clobberHi (Int16.ofInt cOff).toInt then
                    if csf.tag == 1 || csf.tag == 2 then csf
                    else if csf.tag == 3 && regRestoredOrKept sum.keepMask csf.reg then csf
                    else {}
                  else {}
            else {}).get i) := by
      intro i hi
      by_cases hsm : sum.safeAllMem = true
      · simp only [hsm, ↓reduceIte, SlotTable.get_map _ _ i hi]
        have hcsf := hrun.callerHolds.2 i hi
        generalize (plan.envAt callPc).slots.get i = csf at hcsf ⊢
        by_cases ht0 : (csf.tag == 0) = true
        · simp only [ht0, ↓reduceIte]; trivial
        · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : (fitsI16 (csf.off.toInt - bumpInt) &&
              disjointFromClobber sum.clobberLo sum.clobberHi
                (Int16.ofInt (csf.off.toInt - bumpInt)).toInt) = true
          · simp only [hc, ↓reduceIte]
            simp only [Bool.and_eq_true] at hc
            let cOff16 := Int16.ofInt (csf.off.toInt - bumpInt)
            have haddr : vmRet.getReg 10 + sextInt64 csf.off.toInt =
                vmL.getReg 10 + sextInt64 cOff16.toInt := by
              rw [hr10, hr10Shift, uint64_add_sextInt64, fitsI16_toInt hc.1]
              have hsum : bumpInt + (csf.off.toInt - bumpInt) = csf.off.toInt := by omega
              rw [hsum]
            have haddrC : vmC.getReg 10 + sextInt64 csf.off.toInt =
                vmL.getReg 10 + sextInt64 cOff16.toInt := by
              rw [← hr10]; exact haddr
            by_cases ht12 : (csf.tag == 1 || csf.tag == 2) = true
            · simp only [ht12, ↓reduceIte]
              rcases Bool.or_eq_true_iff.mp ht12 with ht1 | ht2
              · have he1 := SlotFact.elim_tag1 ht1 hcsf
                rw [haddrC] at he1
                have hm1 := hrun.memKept hsm cOff16 _ hc.2 he1
                unfold SlotFact.Holds
                simp only [show csf.tag = 1 from beq_iff_eq.mp ht1]
                rw [hmemRet, haddr, hr10]; exact hm1
              · have he2 := SlotFact.elim_tag2 ht2 hcsf
                rw [haddrC] at he2
                have hm2 := hrun.memKept hsm cOff16 _ hc.2 he2
                unfold SlotFact.Holds
                simp only [show csf.tag = 2 from beq_iff_eq.mp ht2]
                simpa [hmemRet, haddr] using hm2
            · simp only [ht12, Bool.false_eq_true, ↓reduceIte]
              by_cases ht3 : (csf.tag == 3 && regRestoredOrKept sum.keepMask csf.reg) = true
              · simp only [ht3, ↓reduceIte]
                simp only [Bool.and_eq_true] at ht3
                have he3 := SlotFact.elim_tag3 ht3.1 hcsf
                rw [haddrC] at he3
                have hm3 := hrun.memKept hsm cOff16 _ hc.2 he3.2
                unfold SlotFact.Holds
                simp only [show csf.tag = 3 from beq_iff_eq.mp ht3.1]
                simpa [hmemRet, haddr, (hRestoredEq _ ht3.2).2, he3.1] using hm3
              · simp only [ht3, Bool.false_eq_true, ↓reduceIte]; trivial
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; trivial
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte, SlotTable.get_empty]; trivial
    dsimp only [exitReturnEnv, forRange]
    suffices ∀ rem start (tbl : SlotTable),
        start + rem ≤ 8 →
        (∀ i : UInt8, i.toNat < 8 → SlotFact.Holds p.cfg vmRet (tbl.get i)) →
        ∀ i : UInt8, i.toNat < 8 →
          SlotFact.Holds p.cfg vmRet
            ((forRangeGo (fun k (t : SlotTable) =>
              let esf := (plan.envAt vmL.pc).slots.get k.toUInt8
              if esf.tag == 0 then t
              else
                let newOff := esf.off.toInt + bumpInt
                if fitsI16 newOff then
                  let off16 := Int16.ofInt newOff
                  let mapped : SlotFact :=
                    if esf.tag == 1 then
                      let newFOff := esf.fOff.toInt + bumpInt
                      if fitsI32 newFOff then { tag := 1, off := off16, fOff := Int32.ofInt newFOff }
                      else {}
                    else if esf.tag == 2 then { tag := 2, off := off16, cst := esf.cst }
                    else if esf.tag == 3 && regSameAtExit sum.keepMask esf.reg then
                      { tag := 3, off := off16, reg := esf.reg }
                    else {}
                  t.insertFact mapped
                else t) rem start tbl).get i) from
      this 8 0 _ (by decide) hbase
    intro rem
    induction rem with
    | zero => intro _ _ _ htbl; exact htbl
    | succ r ih =>
      intro start tbl hle htbl
      unfold forRangeGo
      refine ih (start + 1) _ (by omega) ?_
      have h256 : start < 256 := by omega
      have hk8 : start.toUInt8.toNat < 8 := by
        rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
        omega
      have hesf := henvL.2 start.toUInt8 hk8
      generalize (plan.envAt vmL.pc).slots.get start.toUInt8 = esf at hesf ⊢
      by_cases ht0 : (esf.tag == 0) = true
      · simp only [ht0, ↓reduceIte]; exact htbl
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
        by_cases hf16 : fitsI16 (esf.off.toInt + bumpInt) = true
        · simp only [hf16, ↓reduceIte]
          apply SlotTable.insertFact_holds _ _ htbl
          let off16 := Int16.ofInt (esf.off.toInt + bumpInt)
          have haddr : vmRet.getReg 10 + sextInt64 off16.toInt =
              vmL.getReg 10 + sextInt64 esf.off.toInt := by
            rw [hr10, hr10Shift, uint64_add_sextInt64, fitsI16_toInt hf16, Int.add_comm]
          by_cases ht1 : (esf.tag == 1) = true
          · simp only [ht1, ↓reduceIte]
            by_cases hf32 : fitsI32 (esf.fOff.toInt + bumpInt) = true
            · simp only [hf32, ↓reduceIte]
              have he1 := SlotFact.elim_tag1 ht1 hesf
              apply SlotFact.holds_of_frame
              rw [hmemRet, haddr, he1, hr10Shift, hr10, uint64_add_sextInt64,
                  fitsI32_toInt hf32, Int.add_comm]
            · simp only [hf32, Bool.false_eq_true, ↓reduceIte]; trivial
          · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
            by_cases ht2 : (esf.tag == 2) = true
            · simp only [ht2, ↓reduceIte]
              have he2 := SlotFact.elim_tag2 ht2 hesf
              apply SlotFact.holds_of_const
              rw [hmemRet, haddr]; exact he2
            · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
              by_cases ht3 : (esf.tag == 3 && regSameAtExit sum.keepMask esf.reg) = true
              · simp only [ht3, ↓reduceIte]
                simp only [Bool.and_eq_true] at ht3
                have he3 := SlotFact.elim_tag3 ht3.1 hesf
                obtain ⟨hregLt, hregEq⟩ := hSameExitEq _ ht3.2
                apply SlotFact.holds_of_reg hregLt
                rw [hmemRet, haddr, hregEq]; exact he3.2
              · simp only [ht3, Bool.false_eq_true, ↓reduceIte]; trivial
        · simp only [hf16, Bool.false_eq_true, ↓reduceIte]; exact htbl

/-! ## 8. In-Place Slot Rewriting (`LeafSlotRel`, `chooseLeafRewrite`, `leafInlinePass`) -/

/-- Single-slot rewrite relation of `leafInlinePass`: every rewrite preserves `slotStride = 1`,
    non-terminator, non-call, non-frame-op, non-macro, and `OperandWf`. -/
inductive LeafSlotRel (ver : Version) : IrOpView → IrOpView → Prop
  | refl (op : IrOpView) : LeafSlotRel ver op op
  | ldxToMovReg (dst src rSrc : Reg) (off : Int16)
      (hdst : dst.toNat < 10) (hr : rSrc.toNat < 11) :
      LeafSlotRel ver (.alu64Reg .mov dst rSrc) (.ldx .b8 dst src off)
  | ldxToConst (dst src : Reg) (off : Int16) (val : UInt64) (op' : IrOpView)
      (hfold : RodataFold.foldConstLoadOp dst val = some op') :
      LeafSlotRel ver op' (.ldx .b8 dst src off)
  | ldxRebase (w : MemWidth) (dst src : Reg) (off newOff : Int16) :
      LeafSlotRel ver (.ldx w dst 10 newOff) (.ldx w dst src off)
  | stxRebase (w : MemWidth) (dst src : Reg) (off newOff : Int16) :
      LeafSlotRel ver (.stx w 10 src newOff) (.stx w dst src off)
  | stImmRebase (w : MemWidth) (dst : Reg) (off newOff : Int16) (imm : Int32) :
      LeafSlotRel ver (.stImm w 10 newOff imm) (.stImm w dst off imm)

namespace LeafSlotRel

theorem slotStride_eq {ver : Version} {op' op : IrOpView} (h : LeafSlotRel ver op' op) :
    op'.slotStride = op.slotStride := by
  cases h with
  | refl => rfl
  | ldxToConst dst _ _ val op' hf =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  | _ => rfl

theorem beq_empty_eq {ver : Version} {op' op : IrOpView} (h : LeafSlotRel ver op' op) :
    (op' == .empty) = (op == .empty) := by
  cases h with
  | refl => rfl
  | ldxToConst dst _ _ val op' hf =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  | _ => rfl

theorem isBlockTerminator_eq {ver : Version} {op' op : IrOpView} (h : LeafSlotRel ver op' op) :
    op'.isBlockTerminator = op.isBlockTerminator := by
  cases h with
  | refl => rfl
  | ldxToConst dst _ _ val op' hf =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  | _ => rfl

theorem isJcc64Reg_eq {ver : Version} {op' op : IrOpView} (h : LeafSlotRel ver op' op) :
    (match op' with | .jcc64Reg _ _ _ _ => true | _ => false) =
    (match op with | .jcc64Reg _ _ _ _ => true | _ => false) := by
  cases h with
  | refl => cases op' <;> rfl
  | ldxToConst dst _ _ val op' hf =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op' hf).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  | _ => rfl

theorem operandOk {ver : Version} {op' op : IrOpView} (h : LeafSlotRel ver op' op)
    (n pc : Nat) (hok : op.operandOk ver n pc = true) :
    op'.operandOk ver n pc = true := by
  cases h with
  | refl => exact hok
  | ldxToMovReg dst _ rSrc _ hdst hr =>
    simp [IrOpView.operandOk, wregOk, rregOk, alu64RegOpOk, hdst, hr]
  | ldxToConst dst _ _ val op' hf =>
    exact RodataFold.foldConstLoadOp_operandOk ver n pc dst val op' hf
  | ldxRebase _ _ _ _ _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨hok.1, by decide⟩
  | stxRebase _ _ _ _ _ =>
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hok ⊢
    exact ⟨by decide, hok.2⟩
  | stImmRebase _ _ _ _ _ =>
    rfl

theorem frameOpOk {ver : Version} {cfg : AgaveConfig} {op' op : IrOpView}
    (h : LeafSlotRel ver op' op) (hf : FrameOpOk ver cfg op) : FrameOpOk ver cfg op' := by
  cases h with
  | refl => exact hf
  | ldxToConst dst _ _ val op' hfold =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op' hfold).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> trivial
  | _ => trivial

theorem freshOp {ver : Version} {op' op : IrOpView} (h : LeafSlotRel ver op' op)
    (hf : op.readsTail = false ∧ op.fits = true) :
    op'.readsTail = false ∧ op'.fits = true := by
  cases h with
  | refl => exact hf
  | ldxToConst dst _ _ val op' hfold =>
    rcases (RodataFold.foldConstLoadOp_eval ver dst val 0 op' hfold).2.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
      exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

end LeafSlotRel

/-- Helper for `.ldx .b8` rewrite selection with `sf : SlotFact` abstracted so proofs never unfold `SlotTable.findOff`. -/
private def chooseLdxB8Rewrite (ver : Version) (dst src : Reg) (off newOff : Int16) (sf : SlotFact) :
    Option { op' : IrOpView // op'.WellFormed ∧ LeafSlotRel ver op' (.ldx .b8 dst src off) } :=
  if hr : (sf.tag == 3 && decide (dst.toNat < 10) && decide (sf.reg.toNat < 11)) = true then
    have hdLt : dst.toNat < 10 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1.2
    have hrLt : sf.reg.toNat < 11 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.2
    some ⟨.alu64Reg .mov dst sf.reg, trivial,
      LeafSlotRel.ldxToMovReg dst src sf.reg off hdLt hrLt⟩
  else if hf0 : (sf.tag == 1 && sf.fOff == 0 && decide (dst.toNat < 10)) = true then
    have hdLt : dst.toNat < 10 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf0; exact hf0.2
    some ⟨.alu64Reg .mov dst 10, trivial,
      LeafSlotRel.ldxToMovReg dst src 10 off hdLt (by decide)⟩
  else if (sf.tag == 2) = true then
    match hfc : RodataFold.foldConstLoadOp dst sf.cst with
    | some op' =>
      have hwf' := (RodataFold.foldConstLoadOp_eval ver dst sf.cst 0 op' hfc).2.1
      some ⟨op', hwf', LeafSlotRel.ldxToConst dst src off sf.cst op' hfc⟩
    | none =>
      if src != 10 then
        some ⟨.ldx .b8 dst 10 newOff, trivial,
          LeafSlotRel.ldxRebase .b8 dst src off newOff⟩
      else none
  else if src != 10 then
    some ⟨.ldx .b8 dst 10 newOff, trivial,
      LeafSlotRel.ldxRebase .b8 dst src off newOff⟩
  else none

/-- Choose the certified 1-slot rewrite at `(env, op)` (`none` if no profitable rewrite applies). -/
def chooseLeafRewrite (ver : Version) (env : SlotEnv) (op : IrOpView) :
    Option { op' : IrOpView // op'.WellFormed ∧ LeafSlotRel ver op' op } :=
  match op with
  | .ldx w dst src off =>
    let srf := env.getReg src
    if (srf.tag == 1 && fitsI16 (srf.off.toInt + off.toInt)) = true then
      let newOff := Int16.ofInt (srf.off.toInt + off.toInt)
      match w with
      | .b8 => chooseLdxB8Rewrite ver dst src off newOff (env.slots.findOff newOff)
      | .b1 =>
        if src != 10 then some ⟨.ldx .b1 dst 10 newOff, trivial, LeafSlotRel.ldxRebase .b1 dst src off newOff⟩ else none
      | .b2 =>
        if src != 10 then some ⟨.ldx .b2 dst 10 newOff, trivial, LeafSlotRel.ldxRebase .b2 dst src off newOff⟩ else none
      | .b4 =>
        if src != 10 then some ⟨.ldx .b4 dst 10 newOff, trivial, LeafSlotRel.ldxRebase .b4 dst src off newOff⟩ else none
    else none
  | .stx w dst src off =>
    let drf := env.getReg dst
    if dst != 10 && drf.tag == 1 && fitsI16 (drf.off.toInt + off.toInt) then
      let newOff := Int16.ofInt (drf.off.toInt + off.toInt)
      some ⟨.stx w 10 src newOff, trivial, LeafSlotRel.stxRebase w dst src off newOff⟩
    else none
  | .stImm w dst off imm =>
    let drf := env.getReg dst
    if dst != 10 && drf.tag == 1 && fitsI16 (drf.off.toInt + off.toInt) then
      let newOff := Int16.ofInt (drf.off.toInt + off.toInt)
      some ⟨.stImm w 10 newOff imm, trivial, LeafSlotRel.stImmRebase w dst off newOff imm⟩
    else none
  | _ => none

private theorem chooseLdxB8Rewrite_stepOpView_eq (p : PackedIrProg) (sys : SyscallHandler)
    (dst src : Reg) (off newOff : Int16) (sf : SlotFact) (st : PackedIrState)
    (haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt =
      ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 newOff.toInt)
    (hfo : sf.tag = 0 ∨ (sf.off = newOff ∧ sf.Holds p.cfg { st.vm with cu := st.vm.cu - 1 }))
    {r : { op' : IrOpView // op'.WellFormed ∧ LeafSlotRel p.version op' (.ldx .b8 dst src off) }}
    (hc : chooseLdxB8Rewrite p.version dst src off newOff sf = some r) :
    stepOpView p sys r.1 st false = stepOpView p sys (.ldx .b8 dst src off) st false := by
  let vm1 := { st.vm with cu := st.vm.cu - 1 }
  unfold chooseLdxB8Rewrite at hc
  split at hc
  · rename_i hr
    injection hc with hrEq; subst hrEq
    simp only [Bool.and_eq_true] at hr
    rcases hfo with h0 | ⟨hoffEq, hsfH⟩
    · rw [beq_iff_eq.mp hr.1.1] at h0; cases h0
    · have he3 := SlotFact.elim_tag3 hr.1.1 hsfH
      rw [hoffEq] at he3
      have hld : vm1.mem.loadWithCfg p.cfg .b8 (vm1.getReg src + sextInt64 off.toInt) =
          some (vm1.getReg sf.reg) := by rw [haddr]; exact he3.2
      dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64]
      rw [hld]
  · split at hc
    · rename_i hf0
      injection hc with hrEq; subst hrEq
      simp only [Bool.and_eq_true] at hf0
      rcases hfo with h0 | ⟨hoffEq, hsfH⟩
      · rw [beq_iff_eq.mp hf0.1.1] at h0; cases h0
      · have he1 := SlotFact.elim_tag1 hf0.1.1 hsfH
        rw [hoffEq, beq_iff_eq.mp hf0.1.2] at he1
        have hr10_0 : vm1.getReg 10 + sextInt64 (0 : Int32).toInt = vm1.getReg 10 := by
          change vm1.getReg 10 + sextInt64 0 = _; rw [sextInt64_zero, UInt64.add_zero]
        rw [hr10_0] at he1
        have hld : vm1.mem.loadWithCfg p.cfg .b8 (vm1.getReg src + sextInt64 off.toInt) =
            some (vm1.getReg 10) := by rw [haddr]; exact he1
        dsimp only [stepOpView, IrOpView.slotSpan, evalAlu64]
        rw [hld]
    · split at hc
      · rename_i htag2
        split at hc
        · rename_i op' hfc
          injection hc with hrEq; subst hrEq
          rcases hfo with h0 | ⟨hoffEq, hsfH⟩
          · rw [beq_iff_eq.mp htag2] at h0; cases h0
          · have he2 := SlotFact.elim_tag2 htag2 hsfH
            rw [hoffEq] at he2
            have hld : vm1.mem.loadWithCfg p.cfg .b8 (vm1.getReg src + sextInt64 off.toInt) =
                some sf.cst := by rw [haddr]; exact he2
            rcases (RodataFold.foldConstLoadOp_eval p.version dst _ (vm1.getReg dst) op' hfc).2.2 with
              ⟨imm, rfl, hev⟩ | ⟨imm, rfl, hev⟩
            · dsimp only [vm1] at hev hld
              simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hev, hld]
            · dsimp only [vm1] at hev hld
              simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hev, hld]
        · split at hc
          · injection hc with hrEq; subst hrEq
            simp only [stepOpView, IrOpView.slotSpan, haddr]
          · cases hc
      · split at hc
        · injection hc with hrEq; subst hrEq
          simp only [stepOpView, IrOpView.slotSpan, haddr]
        · cases hc

private theorem chooseLeafRewrite_stepOpView_eq (p : PackedIrProg) (sys : SyscallHandler)
    (env : SlotEnv) (op : IrOpView) (st : PackedIrState)
    (henv : env.Holds p.cfg st.vm)
    {r : { op' : IrOpView // op'.WellFormed ∧ LeafSlotRel p.version op' op }}
    (hc : chooseLeafRewrite p.version env op = some r) :
    stepOpView p sys r.1 st false = stepOpView p sys op st false := by
  let vm1 := { st.vm with cu := st.vm.cu - 1 }
  have henv1 : env.Holds p.cfg vm1 := SlotEnv.holds_congr henv rfl rfl
  cases op with
  | ldx w dst src off =>
    unfold chooseLeafRewrite at hc
    dsimp only at hc
    split at hc
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      have hsrf := RegFact.elim_tag1 hs.1 (SlotEnv.getReg_holds henv1 src)
      let newOff := Int16.ofInt ((env.getReg src).off.toInt + off.toInt)
      have haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt =
          ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 newOff.toInt := by
        change vm1.getReg src + sextInt64 off.toInt = vm1.getReg 10 + sextInt64 newOff.toInt
        rw [hsrf, uint64_add_sextInt64, fitsI16_toInt hs.2]
      cases w with
      | b1 | b2 | b4 =>
        dsimp only at hc
        split at hc
        · injection hc with hrEq; subst hrEq
          simp only [stepOpView, IrOpView.slotSpan, haddr]; rfl
        · cases hc
      | b8 =>
        exact chooseLdxB8Rewrite_stepOpView_eq p sys dst src off newOff
          (env.slots.findOff newOff) st haddr (SlotTable.findOff_sound env.slots newOff henv1.2) hc
    · cases hc
  | stx w dst src off =>
    unfold chooseLeafRewrite at hc
    dsimp only at hc
    split at hc
    · rename_i hs
      injection hc with hrEq; subst hrEq
      simp only [Bool.and_eq_true] at hs
      have hdrf := RegFact.elim_tag1 hs.1.2 (SlotEnv.getReg_holds henv1 dst)
      have haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
          ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 (Int16.ofInt ((env.getReg dst).off.toInt + off.toInt)).toInt := by
        change vm1.getReg dst + sextInt64 off.toInt = _
        rw [hdrf, uint64_add_sextInt64, fitsI16_toInt hs.2]
      simp only [stepOpView, IrOpView.slotSpan, haddr]
    · cases hc
  | stImm w dst off imm =>
    unfold chooseLeafRewrite at hc
    dsimp only at hc
    split at hc
    · rename_i hs
      injection hc with hrEq; subst hrEq
      simp only [Bool.and_eq_true] at hs
      have hdrf := RegFact.elim_tag1 hs.1.2 (SlotEnv.getReg_holds henv1 dst)
      have haddr : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt =
          ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg 10 + sextInt64 (Int16.ofInt ((env.getReg dst).off.toInt + off.toInt)).toInt := by
        change vm1.getReg dst + sextInt64 off.toInt = _
        rw [hdrf, uint64_add_sextInt64, fitsI16_toInt hs.2]
      simp only [stepOpView, IrOpView.slotSpan, haddr]
    · cases hc
  | _ => cases hc

private structure LeafRewriteAcc (p : PackedIrProg) (plan : CallerFramePlan) where
  prog      : PackedIrProg
  hdr       : ProgHeaderEq prog p
  slotRel   : ∀ q, LeafSlotRel p.version (prog.getSlot q) (p.getSlot q)
  keepTails : ∀ q, inMacroTail p q = true → prog.getSlot q = p.getSlot q
  keepUnrch : ∀ q, plan.reachable.test q = false → prog.getSlot q = p.getSlot q
  slotEval  : ∀ q, q < p.numSlots → plan.reachable.test q = true →
    ∀ (sys : SyscallHandler) (st : PackedIrState),
      (plan.envAt q).Holds p.cfg st.vm →
      stepOpView p sys (prog.getSlot q) st false = stepOpView p sys (p.getSlot q) st false

private def leafAccWrite {p : PackedIrProg} {plan : CallerFramePlan}
    (acc : LeafRewriteAcc p plan) (pc : Nat) (op' : IrOpView)
    (hsz : 16 * pc + 16 ≤ p.slots.size)
    (hnt : inMacroTail p pc = false)
    (hrch : plan.reachable.test pc = true)
    (hwf : op'.WellFormed)
    (hrel : LeafSlotRel p.version op' (p.getSlot pc))
    (heval : ∀ (sys : SyscallHandler) (st : PackedIrState),
      (plan.envAt pc).Holds p.cfg st.vm →
      stepOpView p sys op' st false = stepOpView p sys (p.getSlot pc) st false) :
    LeafRewriteAcc p plan :=
  have hlt' : 16 * pc + 16 ≤ acc.prog.slots.size := by rw [acc.hdr.slotsSz_eq]; exact hsz
  have hself : (acc.prog.setSlot pc op').getSlot pc = op' :=
    PackedIrProg.getSlot_setSlot_self acc.prog pc op' hlt' hwf
  { prog := acc.prog.setSlot pc op'
    hdr := acc.hdr.setSlot pc op'
    slotRel := fun q => by
      by_cases he : q = pc
      · subst he; rw [hself]; exact hrel
      · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op' (Ne.symm he)]
        exact acc.slotRel q
    keepTails := fun q hq => by
      have hne : q ≠ pc := fun he => by subst he; rw [hnt] at hq; cases hq
      rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op' (Ne.symm hne)]
      exact acc.keepTails q hq
    keepUnrch := fun q hq => by
      have hne : q ≠ pc := fun he => by subst he; rw [hrch] at hq; cases hq
      rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op' (Ne.symm hne)]
      exact acc.keepUnrch q hq
    slotEval := fun q hqLt hqR sys st henv => by
      by_cases he : q = pc
      · subst he; rw [hself]; exact heval sys st henv
      · rw [PackedIrProg.getSlot_setSlot_ne acc.prog pc q op' (Ne.symm he)]
        exact acc.slotEval q hqLt hqR sys st henv }

private def applyLeafLoop (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots)
    (plan : CallerFramePlan) : Nat → Nat → LeafRewriteAcc p plan → LeafRewriteAcc p plan
  | 0, _, acc => acc
  | rem + 1, pc, acc =>
    let acc' :=
      if hpc : pc < p.numSlots then
        if hrch : plan.reachable.test pc = true then
          if hnt : inMacroTail p pc = false then
            match hc : chooseLeafRewrite p.version (plan.envAt pc) (p.getSlot pc) with
            | some r =>
              have hslot : 16 * pc + 16 ≤ p.slots.size := by rw [hsz]; omega
              leafAccWrite acc pc r.1 hslot hnt hrch r.2.1 r.2.2
                (fun sys st henv => chooseLeafRewrite_stepOpView_eq p sys (plan.envAt pc) (p.getSlot pc) st henv hc)
            | none => acc
          else acc
        else acc
      else acc
    applyLeafLoop p hsz plan rem (pc + 1) acc'

private def runLeafInlineAcc (p : PackedIrProg) :
    Σ (plan : CallerFramePlan), { _acc : LeafRewriteAcc p plan // checkCallerFrame p plan = true } :=
  let plan := checkedCallerFrame p
  let hchk := checkedCallerFrame_valid p
  let init : LeafRewriteAcc p plan :=
    { prog := p
      hdr := ProgHeaderEq.refl p
      slotRel := fun q => LeafSlotRel.refl (p.getSlot q)
      keepTails := fun _ _ => rfl
      keepUnrch := fun _ _ => rfl
      slotEval := fun _ _ _ _ _ _ => rfl }
  ⟨plan,
    if h : plan.active = true ∧ p.slots.size = 16 * p.numSlots then
      ⟨applyLeafLoop p h.2 plan p.numSlots 0 init, hchk⟩
    else
      ⟨init, hchk⟩⟩

private theorem leafAcc_stepOpView_congr {p : PackedIrProg} {plan : CallerFramePlan}
    (acc : LeafRewriteAcc p plan) (sys : SyscallHandler) (op : IrOpView)
    (st : PackedIrState)
    (hop : op = acc.prog.getSlot st.vm.pc ∨ (∀ k s ct ca r0 r1 r2 r3 a0 a1, op ≠ .macroOp k s ct ca r0 r1 r2 r3 a0 a1)) :
    stepOpView acc.prog sys op st false = stepOpView p sys op st false := by
  have hL : ∀ x, acc.prog.isLeader x = p.isLeader x := acc.hdr.isLeader_eq
  have hemp : ∀ q, (acc.prog.getSlot q == .empty) = (p.getSlot q == .empty) :=
    fun q => (acc.slotRel q).beq_empty_eq
  cases op with
  | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    rcases hop with hget | hnot
    · have hpGet : p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 := by
        have hsr := acc.slotRel st.vm.pc
        rw [← hget] at hsr
        generalize p.getSlot st.vm.pc = pOp at hsr ⊢
        cases hsr with
        | refl => rfl
        | ldxToConst =>
          rename_i hf
          rcases (RodataFold.foldConstLoadOp_eval p.version _ _ 0
              (.macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) hf).2.2 with
            ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
      unfold stepOpView stepMacroOp
      cases kind with
      | u128Add | u128Sub =>
        have hsr1 := acc.slotRel (st.vm.pc + 1)
        generalize acc.prog.getSlot (st.vm.pc + 1) = x1 at hsr1 ⊢
        generalize p.getSlot (st.vm.pc + 1) = y1 at hsr1 ⊢
        cases hsr1 with
        | refl => rfl
        | ldxToConst =>
          rename_i hf
          rcases (RodataFold.foldConstLoadOp_eval p.version _ _ 0 x1 hf).2.2 with
            ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
        | _ => rfl
      | winLoadPair64 =>
        have ht1 : acc.prog.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) :=
          acc.keepTails (st.vm.pc + 1)
            (inMacroTail_true_of_tail (Nat.le_refl 1) (by rw [hpGet]; simp [IrOpView.tailLen]))
        simp only [acc.hdr.cfg_eq, ht1]
      | winStorePair64 =>
        have ht1 : acc.prog.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) :=
          acc.keepTails (st.vm.pc + 1)
            (inMacroTail_true_of_tail (Nat.le_refl 1) (by rw [hpGet]; simp [IrOpView.tailLen]))
        simp only [acc.hdr.cfg_eq, stepWinStorePairCold, ht1]
      | pubkeyEqBranch =>
        have ht1 : acc.prog.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) :=
          acc.keepTails (st.vm.pc + 1)
            (inMacroTail_true_of_tail (Nat.le_refl 1) (by rw [hpGet]; simp [IrOpView.tailLen]))
        have ht3 : acc.prog.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3) :=
          acc.keepTails (st.vm.pc + 3)
            (inMacroTail_true_of_tail (by decide) (by rw [hpGet]; simp [IrOpView.tailLen]))
        simp only [acc.hdr.cfg_eq, ht1, ht3]
      | _ => rfl
    · exact absurd rfl (hnot kind sp ct ca r0 r1 r2 r3 a0 a1)
  | _ =>
    unfold stepOpView
    simp only [acc.hdr.version_eq, acc.hdr.cfg_eq, acc.hdr.numSlots_eq, hL, hemp]

/-- Call-stack mode during certified execution: either every frame returns to `SlotEnv.top`,
    or the top frame is an active `LeafSummary` execution (`LeafRunInv`) over Kind-A caller frames. -/
private inductive ExecMode (p : PackedIrProg) (plan : CallerFramePlan) (vm : VmState) : Prop
  | normal
      (allTop : ∀ i, i < vm.frames.size → vm.frames[i]!.returnPc < p.numSlots →
        plan.reachable.test vm.frames[i]!.returnPc = true ∧
        plan.envAt vm.frames[i]!.returnPc = SlotEnv.top)
  | inLeaf (sum : LeafSummary) (callPc : Nat) (vmC : VmState)
      (belowTop : ∀ i, i < vmC.frames.size → vmC.frames[i]!.returnPc < p.numSlots →
        plan.reachable.test vmC.frames[i]!.returnPc = true ∧
        plan.envAt vmC.frames[i]!.returnPc = SlotEnv.top)
      (run : LeafRunInv p plan sum callPc vmC vm)

private theorem checkFlowTarget_extract {p : PackedIrProg} {plan : CallerFramePlan}
    {post : SlotEnv} {tgt : Nat} (hok : checkFlowTarget p plan post tgt = true)
    (hlt : tgt < p.numSlots) :
    plan.reachable.test tgt = true ∧ envEntails post (plan.envAt tgt) = true := by
  unfold checkFlowTarget at hok
  simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hok
  exact hok

private theorem checkSlotCert_flow_extract {p : PackedIrProg} {plan : CallerFramePlan}
    {pc tgt : Nat} (hcert : checkSlotCert p plan pc = true)
    (hrch : plan.reachable.test pc = true)
    (hedge : HasFlowEdge p pc tgt) (htgt : tgt < p.numSlots) :
    plan.reachable.test tgt = true ∧
    envEntails (transferEnv p (plan.envAt pc) (p.getSlot pc)) (plan.envAt tgt) = true := by
  unfold checkSlotCert at hcert
  unfold HasFlowEdge at hedge
  generalize p.getSlot pc = op at hcert hedge ⊢
  revert hcert hedge
  cases op with
  | callReg _ => intro hc; cases hc
  | empty | exit | callImm _ | callSyscall _ => intro _ he; exact False.elim he
  | ja off =>
    simp only [hrch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    intro hc he; subst he; exact checkFlowTarget_extract hc htgt
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    simp only [hrch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    rintro ⟨h1, h2⟩ (rfl | rfl)
    · exact checkFlowTarget_extract h1 htgt
    · exact checkFlowTarget_extract h2 htgt
  | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    simp only [hrch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    rintro ⟨h1, h2⟩ (rfl | rfl)
    · exact checkFlowTarget_extract h1 htgt
    · exact checkFlowTarget_extract h2 htgt
  | macroOp kind span _ _ _ _ _ _ _ arg1 =>
    cases kind with
    | pubkeyEqBranch =>
      simp only [hrch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      rintro ⟨h1, h2⟩ (rfl | rfl)
      · exact checkFlowTarget_extract h1 htgt
      · exact checkFlowTarget_extract h2 htgt
    | _ =>
      simp only [hrch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      intro hc he; subst he; exact checkFlowTarget_extract hc htgt
  | _ =>
    simp only [hrch, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    intro hc he; subst he; exact checkFlowTarget_extract hc htgt

private theorem checkCallReturnViaSummary_extract {p : PackedIrProg} {plan : CallerFramePlan}
    {callPc tgt : Nat} (h : checkCallReturnViaSummary p plan callPc tgt = true) :
    ∃ sum : LeafSummary,
      sum.startPc = tgt ∧
      checkLeafSummary p plan sum = true ∧
      ∀ q, sum.startPc ≤ q → q < sum.endPc → p.getSlot q = .exit →
        envEntails (exitReturnEnv p (plan.envAt callPc) (plan.envAt q) sum)
                   (plan.envAt (callPc + 1)) = true := by
  unfold checkCallReturnViaSummary forRange at h
  have hex : ∀ rem start acc,
      start + rem ≤ plan.summaries.size →
      forRangeGo (fun idx found =>
        found || (
          let sum := plan.summaries[idx]!
          sum.startPc == tgt &&
          checkLeafSummary p plan sum &&
          forRange (sum.endPc - sum.startPc) true fun k ok =>
            let q := sum.startPc + k
            ok && (p.getSlot q != .exit ||
                   envEntails (exitReturnEnv p (plan.envAt callPc) (plan.envAt q) sum)
                              (plan.envAt (callPc + 1))))) rem start acc = true →
      acc = true ∨ ∃ idx < plan.summaries.size,
        let sum := plan.summaries[idx]!
        sum.startPc = tgt ∧
        checkLeafSummary p plan sum = true ∧
        (forRange (sum.endPc - sum.startPc) true fun k ok =>
          let q := sum.startPc + k
          ok && (p.getSlot q != .exit ||
                 envEntails (exitReturnEnv p (plan.envAt callPc) (plan.envAt q) sum)
                            (plan.envAt (callPc + 1)))) = true := by
    intro rem
    induction rem with
    | zero => intro _ acc _ ha; exact .inl ha
    | succ r ih =>
      intro start acc hle ha
      unfold forRangeGo at ha
      rcases ih (start + 1) _ (by omega) ha with h1 | h2
      · rcases Bool.or_eq_true_iff.mp h1 with hacc | hcur
        · exact .inl hacc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcur
          exact .inr ⟨start, by omega, hcur.1.1, hcur.1.2, hcur.2⟩
      · exact .inr h2
  rcases hex plan.summaries.size 0 false (by omega) h with hf | ⟨idx, _, hst, hsum, hall⟩
  · cases hf
  · refine ⟨plan.summaries[idx]!, hst, hsum, fun q hlo hhi hexit => ?_⟩
    have hk := forRange_all_true _ _ hall (q - (plan.summaries[idx]!).startPc) (by omega)
    have hq : (plan.summaries[idx]!).startPc + (q - (plan.summaries[idx]!).startPc) = q := by omega
    rw [hq, hexit] at hk
    have hne : (IrOpView.exit != IrOpView.exit) = false := rfl
    simp only [hne, Bool.false_or] at hk
    exact hk

private theorem checkLeafSummary_slot_extract {p : PackedIrProg} {plan : CallerFramePlan}
    {sum : LeafSummary} {q : Nat}
    (hsum : checkLeafSummary p plan sum = true)
    (hlo : sum.startPc ≤ q) (hhi : q < sum.endPc) :
    q < p.numSlots ∧ checkLeafSlot p plan sum q = true := by
  unfold checkLeafSummary at hsum
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsum
  rcases hsum with ⟨⟨⟨⟨_, _⟩, _⟩, hendLe⟩, hall⟩
  have hk := forRange_all_true _ _ hall (q - sum.startPc) (by omega)
  have hq : sum.startPc + (q - sum.startPc) = q := by omega
  rw [hq] at hk
  exact ⟨by omega, hk⟩

/-- **End-to-End Operational Soundness of `runLeafInlineAcc`:** -/
private theorem leafInlineAcc_sound (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState) (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel (runLeafInlineAcc p).2.1.prog sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
  let bundle := runLeafInlineAcc p
  let plan := bundle.1
  let acc := bundle.2.1
  let hchk : checkCallerFrame p plan = true := bundle.2.2
  by_cases hact : plan.active = true
  · unfold checkCallerFrame at hchk
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hnoManual, henvsSz⟩, hentryCert⟩, hallSlots⟩
    have hslotCert : ∀ pc < p.numSlots, checkSlotCert p plan pc = true :=
      forRange_all_true p.numSlots _ hallSlots
    have hnoCallReg : ∀ pc < p.numSlots, ∀ r, p.getSlot pc ≠ .callReg r := by
      intro pc hpc r heq
      have hc := hslotCert pc hpc
      unfold checkSlotCert at hc; rw [heq] at hc; cases hc
    let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
      st1 = st2 ∧
      RegsWf st2.vm ∧
      st2.coldMidBlock = false ∧
      (st2.vm.pc < p.numSlots →
        plan.reachable.test st2.vm.pc = true ∧ (plan.envAt st2.vm.pc).Holds p.cfg st2.vm) ∧
      ExecMode p plan st2.vm
    apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
    · intro st1 st ⟨hstEq, hregs, hcold, hpcInv, hmode⟩
      subst st1
      unfold stepPackedIr
      rw [acc.hdr.numSlots_eq, hcold]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl⟩
        · rename_i hcu hpcGe
          have hpcLt : st.vm.pc < p.numSlots := by omega
          obtain ⟨hrch, hholds⟩ := hpcInv hpcLt
          have hst0 : { st with coldMidBlock := false } = st := by
            cases st; dsimp only at hcold; subst hcold; rfl
          rw [hst0]
          have hstepEq : stepOpView acc.prog sys (acc.prog.getSlot st.vm.pc) st false =
              stepOpView p sys (p.getSlot st.vm.pc) st false := by
            rw [leafAcc_stepOpView_congr acc sys (acc.prog.getSlot st.vm.pc) st (.inl rfl)]
            exact acc.slotEval st.vm.pc hpcLt hrch sys st hholds
          change StepOutcomeRel R
            (stepOpView acc.prog sys (acc.prog.getSlot st.vm.pc) st false)
            (stepOpView p sys (p.getSlot st.vm.pc) st false)
          rw [hstepEq]
          have hregStep := fun st' =>
            stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) (st := st) (st' := st') false hregs
          have hcertPc := hslotCert st.vm.pc hpcLt
          cases hmode with
          | normal hallTop =>
            generalize hop : p.getSlot st.vm.pc = opPc
            cases opPc with
            | callReg r => exact absurd hop (hnoCallReg st.vm.pc hpcLt r)
            | callSyscall hash =>
              cases hres : stepOpView p sys (.callSyscall hash) st false with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' := by rw [hop]; exact hres
                simp only [stepOpView, IrOpView.slotSpan] at hres
                cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
                | halt _ _ => rw [hs] at hres; cases hres
                | cont vm' =>
                  rw [hs] at hres; injection hres with hst'; subst hst'
                  obtain ⟨_, hpcSys, hfrSys⟩ :=
                    hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                  refine ⟨rfl, (hregStep _).1 hres0, rfl, fun hlt' => ?_, .normal fun i hi hretLt => ?_⟩
                  · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                    rw [hpcSys] at hlt' ⊢
                    unfold checkSlotCert at hcertPc
                    simp only [hop, hrch, Bool.not_true, Bool.false_eq_true, hlt', ↓reduceIte,
                      Bool.and_eq_true, beq_iff_eq] at hcertPc
                    rw [hcertPc.2]; exact ⟨hcertPc.1, SlotEnv.holds_top p.cfg vm'⟩
                  · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                    rw [hfrSys] at hi hretLt ⊢
                    exact hallTop i hi hretLt
            | callImm tgtU32 =>
              cases hres : stepOpView p sys (.callImm tgtU32) st false with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                simp only [stepOpView] at hres
                split at hres; · cases hres
                split at hres; · cases hres
                cases hres
              | cont st' =>
                have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' := by rw [hop]; exact hres
                simp only [stepOpView, IrOpView.slotSpan] at hres
                split at hres; · cases hres
                rename_i hvalidTgt
                split at hres; · cases hres
                injection hres with hst'; subst hst'
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hvalidTgt
                have htgtLt : tgtU32.toNat < p.numSlots := by omega
                have htgtNe : (p.getSlot tgtU32.toNat != .empty) = true := by
                  simp only [bne, Bool.not_eq_true']
                  exact Bool.eq_false_iff.mpr hvalidTgt.2
                unfold checkSlotCert at hcertPc
                simp only [hop, hrch, Bool.not_true, Bool.false_eq_true, htgtLt, decide_true, htgtNe,
                  Bool.true_and, ↓reduceIte, Bool.and_eq_true] at hcertPc
                obtain ⟨⟨htgtRch, htgtEnt⟩, hcontOk⟩ := hcertPc
                let newFrame : CallFrame := {
                  savedR6 := st.vm.getReg 6, savedR7 := st.vm.getReg 7,
                  savedR8 := st.vm.getReg 8, savedR9 := st.vm.getReg 9,
                  savedR10 := st.vm.getReg 10, returnPc := st.vm.pc + 1 }
                have htgtHolds : (plan.envAt tgtU32.toNat).Holds p.cfg
                    (PackedIrState.clearWins
                      { ({ st.vm with cu := st.vm.cu - 1 }).setReg 10
                          (st.vm.getReg 10 + callFrameBump p.version p.cfg) with
                        frames := st.vm.frames.push newFrame, pc := tgtU32.toNat } false).vm :=
                  envEntails_sound htgtEnt
                    (enterCalleeEnv_sound p (plan.envAt st.vm.pc) st.vm newFrame tgtU32.toNat hregs hholds)
                refine ⟨rfl, (hregStep _).1 hres0, rfl,
                  fun _ => ⟨htgtRch, htgtHolds⟩, ?_⟩
                by_cases hcontTop : st.vm.pc + 1 < p.numSlots ∧
                    plan.envAt (st.vm.pc + 1) ≠ SlotEnv.top
                · simp only [hcontTop.1, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                    beq_iff_eq] at hcontOk
                  have hsumOk : checkCallReturnViaSummary p plan st.vm.pc tgtU32.toNat = true :=
                    hcontOk.2.resolve_left hcontTop.2
                  obtain ⟨sum, hstartEq, hsumCert, hexits⟩ :=
                    checkCallReturnViaSummary_extract hsumOk
                  have hsumBounds : sum.startPc < sum.endPc := by
                    unfold checkLeafSummary at hsumCert
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsumCert
                    exact hsumCert.1.1.1.2
                  refine .inLeaf sum st.vm.pc st.vm hallTop ?_
                  refine {
                    callLt := hcontTop.1
                    contReach := hcontOk.1
                    callerWf := hregs
                    callerHolds := hholds
                    sumOk := hsumCert
                    exitsOk := hexits
                    pcInLeaf := ⟨by dsimp [PackedIrState.clearWins]; omega,
                                 by dsimp [PackedIrState.clearWins]; omega⟩
                    r10Shift := by
                      have h10lt : (10 : Reg).toNat < ({ st.vm with cu := st.vm.cu - 1 } : VmState).regs.size := by
                        change 10 < st.vm.regs.size; unfold RegsWf at hregs; omega
                      change (({ st.vm with cu := st.vm.cu - 1 } : VmState).setReg 10 _).getReg 10 = _
                      rw [vmState_getReg_setReg_self { st.vm with cu := st.vm.cu - 1 } 10 _ h10lt]
                      change st.vm.getReg 10 + callFrameBump p.version p.cfg = _
                      rw [← sextInt64_callFrameBumpInt p.version p.cfg]
                    keptRegs := fun r hr => by
                      have hrLt : r.toNat < 10 := by
                        simp only [inKeepMask, Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
                      have hne10 : r ≠ 10 := fun h => by subst h; exact absurd hrLt (by decide)
                      exact vmState_getReg_setReg_ne _ 10 r _ hne10
                    memKept := fun _ _ _ _ hld => hld
                    framesEq := rfl
                  }
                · refine .normal fun i hi hretLt => ?_
                  dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [Array.size_push] at hi
                  by_cases hilt : i < st.vm.frames.size
                  · have hpushLt : (st.vm.frames.push newFrame)[i]! = st.vm.frames[i]! := by
                      rw [getElem!_pos _ i (by rw [Array.size_push]; omega),
                          Array.getElem_push_lt hilt, getElem!_pos _ i hilt]
                    change (st.vm.frames.push newFrame)[i]!.returnPc < p.numSlots at hretLt
                    change plan.reachable.test (st.vm.frames.push newFrame)[i]!.returnPc = true ∧
                      plan.envAt (st.vm.frames.push newFrame)[i]!.returnPc = SlotEnv.top
                    rw [hpushLt] at hretLt ⊢
                    exact hallTop i hilt hretLt
                  · have hieq : i = st.vm.frames.size := by omega
                    subst hieq
                    have hpushEq : (st.vm.frames.push newFrame)[st.vm.frames.size]! = newFrame := by
                      rw [getElem!_pos _ st.vm.frames.size (by rw [Array.size_push]; omega),
                          Array.getElem_push_eq]
                    change (st.vm.frames.push newFrame)[st.vm.frames.size]!.returnPc < p.numSlots at hretLt
                    change plan.reachable.test (st.vm.frames.push newFrame)[st.vm.frames.size]!.returnPc = true ∧
                      plan.envAt (st.vm.frames.push newFrame)[st.vm.frames.size]!.returnPc = SlotEnv.top
                    rw [hpushEq] at hretLt ⊢
                    dsimp only [newFrame] at hretLt ⊢
                    simp only [hretLt, ↓reduceIte, Bool.and_eq_true] at hcontOk
                    have htop : plan.envAt (st.vm.pc + 1) = SlotEnv.top :=
                      Classical.byContradiction fun hne => hcontTop ⟨hretLt, hne⟩
                    exact ⟨hcontOk.1, htop⟩
            | exit =>
              cases hres : stepOpView p sys .exit st false with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' := by rw [hop]; exact hres
                simp only [stepOpView] at hres
                split at hres
                · rename_i hpos
                  injection hres with hst'; subst hst'
                  have hback : st.vm.frames.back! = st.vm.frames[st.vm.frames.size - 1]! := by
                    simp [Array.back!]
                  refine ⟨rfl, (hregStep _).1 hres0, rfl, fun hlt' => ?_, .normal fun i hi hretLt => ?_⟩
                  · dsimp only [PackedIrState.clearWins] at hlt' ⊢
                    rw [hback] at hlt' ⊢
                    obtain ⟨hrRet, htopRet⟩ := hallTop (st.vm.frames.size - 1) (by omega) hlt'
                    rw [htopRet]; exact ⟨hrRet, SlotEnv.holds_top p.cfg _⟩
                  · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                    rw [Array.size_pop] at hi
                    have hpop : st.vm.frames.pop[i]! = st.vm.frames[i]! := by
                      rw [getElem!_pos _ i (by rw [Array.size_pop]; exact hi),
                          Array.getElem_pop, getElem!_pos _ i (by omega)]
                    rw [hpop] at hretLt ⊢
                    exact hallTop i (by omega) hretLt
                · cases hres
            | _ =>
              have hni : ∀ t, p.getSlot st.vm.pc ≠ .callImm t := fun _ h => by rw [hop] at h; cases h
              have hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h := fun _ h => by rw [hop] at h; cases h
              have hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r := hnoCallReg st.vm.pc hpcLt
              have hnx : p.getSlot st.vm.pc ≠ .exit := fun h => by rw [hop] at h; cases h
              rw [← hop]
              cases hres : stepOpView p sys (p.getSlot st.vm.pc) st false with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | cont st' =>
                have hedge := (stepOpView_hasFlowEdge p sys st st' st.vm.pc rfl hni hns hnr hnx).1 hres
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) hcold hni hns hnr hnx).1 hres
                have htr := (transferEnv_sound p sys (plan.envAt st.vm.pc) (p.getSlot st.vm.pc) st st' hni hns hnr hnx hregs hholds).1 hres
                refine ⟨rfl, (hregStep st').1 hres, hfc.1, fun hlt' => ?_, .normal fun i hi hretLt => ?_⟩
                · obtain ⟨hr', hent'⟩ := checkSlotCert_flow_extract hcertPc hrch hedge hlt'
                  exact ⟨hr', envEntails_sound hent' htr⟩
                · rw [hfc.2] at hi hretLt ⊢; exact hallTop i hi hretLt
              | contSpan e st' sv =>
                have hedge := (stepOpView_hasFlowEdge p sys st st' st.vm.pc rfl hni hns hnr hnx).2 e sv hres
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) hcold hni hns hnr hnx).2 e sv hres
                have htr := (transferEnv_sound p sys (plan.envAt st.vm.pc) (p.getSlot st.vm.pc) st st' hni hns hnr hnx hregs hholds).2 e sv hres
                refine ⟨rfl, ⟨rfl, (hregStep st').2 e sv hres, hfc.1, fun hlt' => ?_, .normal fun i hi hretLt => ?_⟩, fun _ => rfl⟩
                · obtain ⟨hr', hent'⟩ := checkSlotCert_flow_extract hcertPc hrch hedge hlt'
                  exact ⟨hr', envEntails_sound hent' htr⟩
                · rw [hfc.2] at hi hretLt ⊢; exact hallTop i hi hretLt
          | inLeaf sum callPc vmC hbelow hrun =>
            obtain ⟨_, hleafSlot⟩ :=
              checkLeafSummary_slot_extract hrun.sumOk hrun.pcInLeaf.1 hrun.pcInLeaf.2
            generalize hop : p.getSlot st.vm.pc = opPc
            cases opPc with
            | empty | callImm _ | callSyscall _ | callReg _ | frameBump _ =>
              unfold checkLeafSlot at hleafSlot; rw [hop] at hleafSlot; cases hleafSlot
            | exit =>
              cases hres : stepOpView p sys .exit st false with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                simp only [stepOpView] at hres; split at hres <;> cases hres
              | cont st' =>
                have hres0 : stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' := by rw [hop]; exact hres
                have hpos : st.vm.frames.size > 0 := by
                  rw [hrun.framesEq, Array.size_push]; omega
                simp only [stepOpView, hpos, ↓reduceIte] at hres
                injection hres with hst'; subst hst'
                have hretPc : (st.vm.frames.back!).returnPc = callPc + 1 := by
                  rw [hrun.framesEq, array_push_back!]
                have hpopEq : st.vm.frames.pop = vmC.frames := by
                  rw [hrun.framesEq, array_push_pop]
                have hexitHolds := exitReturnEnv_sound p plan sum callPc vmC st.vm hregs hholds hrun
                have hentRet := hrun.exitsOk st.vm.pc hrun.pcInLeaf.1 hrun.pcInLeaf.2 hop
                have hcontHolds := envEntails_sound hentRet hexitHolds
                refine ⟨rfl, (hregStep _).1 hres0, rfl, fun _ => ?_, .normal fun i hi hretLt => ?_⟩
                · dsimp only [PackedIrState.clearWins]
                  rw [hretPc]
                  exact ⟨hrun.contReach, by simpa only [hretPc, hpopEq] using hcontHolds⟩
                · dsimp only [PackedIrState.clearWins] at hi hretLt ⊢
                  rw [hpopEq] at hi hretLt ⊢
                  exact hbelow i hi hretLt
            | _ =>
              have hni : ∀ t, p.getSlot st.vm.pc ≠ .callImm t := fun _ h => by rw [hop] at h; cases h
              have hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h := fun _ h => by rw [hop] at h; cases h
              have hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r := fun _ h => by rw [hop] at h; cases h
              have hnx : p.getSlot st.vm.pc ≠ .exit := fun h => by rw [hop] at h; cases h
              unfold checkLeafSlot at hleafSlot
              rw [hop] at hleafSlot
              dsimp only at hleafSlot
              rw [← hop] at hleafSlot
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hleafSlot
              rcases hleafSlot with ⟨⟨hregOk, hedgesOk⟩, hmemOk⟩
              rw [← hop]
              cases hres : stepOpView p sys (p.getSlot st.vm.pc) st false with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | cont st' =>
                have hedge := (stepOpView_hasFlowEdge p sys st st' st.vm.pc rfl hni hns hnr hnx).1 hres
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) hcold hni hns hnr hnx).1 hres
                have htr := (transferEnv_sound p sys (plan.envAt st.vm.pc) (p.getSlot st.vm.pc) st st' hni hns hnr hnx hregs hholds).1 hres
                have hregPr := (opLeafRegOk_preserves p sys sum.keepMask (p.getSlot st.vm.pc) st st' hregOk).1 hres
                have hinRange := opEdgesInRange_sound hedgesOk hedge
                refine ⟨rfl, (hregStep st').1 hres, hfc.1, fun hlt' => ?_,
                  .inLeaf sum callPc vmC hbelow ?_⟩
                · obtain ⟨hr', hent'⟩ := checkSlotCert_flow_extract hcertPc hrch hedge hlt'
                  exact ⟨hr', envEntails_sound hent' htr⟩
                · exact {
                    callLt := hrun.callLt
                    contReach := hrun.contReach
                    callerWf := hrun.callerWf
                    callerHolds := hrun.callerHolds
                    sumOk := hrun.sumOk
                    exitsOk := hrun.exitsOk
                    pcInLeaf := hinRange
                    r10Shift := hregPr.1.trans hrun.r10Shift
                    keptRegs := fun r hr => (hregPr.2 r hr).trans (hrun.keptRegs r hr)
                    memKept := fun hsm cOff v hdisj hld => by
                      have hsb := hmemOk.resolve_left (by simp [hsm])
                      rw [hregPr.1] at hld ⊢
                      exact (opStoreInBounds_preserves p sys (plan.envAt st.vm.pc) sum.clobberLo sum.clobberHi
                        (p.getSlot st.vm.pc) st st' hni hns hnr hnx hholds hsb).1 hres cOff v hdisj
                        (hrun.memKept hsm cOff v hdisj hld)
                    framesEq := hfc.2.trans hrun.framesEq
                  }
              | contSpan e st' sv =>
                have hedge := (stepOpView_hasFlowEdge p sys st st' st.vm.pc rfl hni hns hnr hnx).2 e sv hres
                have hfc := (stepOpView_nonCall_preserves_frames_and_cold p sys (p.getSlot st.vm.pc) hcold hni hns hnr hnx).2 e sv hres
                have htr := (transferEnv_sound p sys (plan.envAt st.vm.pc) (p.getSlot st.vm.pc) st st' hni hns hnr hnx hregs hholds).2 e sv hres
                have hregPr := (opLeafRegOk_preserves p sys sum.keepMask (p.getSlot st.vm.pc) st st' hregOk).2 e sv hres
                have hinRange := opEdgesInRange_sound hedgesOk hedge
                refine ⟨rfl, ⟨rfl, (hregStep st').2 e sv hres, hfc.1, fun hlt' => ?_,
                  .inLeaf sum callPc vmC hbelow ?_⟩, fun _ => rfl⟩
                · obtain ⟨hr', hent'⟩ := checkSlotCert_flow_extract hcertPc hrch hedge hlt'
                  exact ⟨hr', envEntails_sound hent' htr⟩
                · exact {
                    callLt := hrun.callLt
                    contReach := hrun.contReach
                    callerWf := hrun.callerWf
                    callerHolds := hrun.callerHolds
                    sumOk := hrun.sumOk
                    exitsOk := hrun.exitsOk
                    pcInLeaf := hinRange
                    r10Shift := hregPr.1.trans hrun.r10Shift
                    keptRegs := fun r hr => (hregPr.2 r hr).trans (hrun.keptRegs r hr)
                    memKept := fun hsm cOff v hdisj hld => by
                      have hsb := hmemOk.resolve_left (by simp [hsm])
                      rw [hregPr.1] at hld ⊢
                      exact (opStoreInBounds_preserves p sys (plan.envAt st.vm.pc) sum.clobberLo sum.clobberHi
                        (p.getSlot st.vm.pc) st st' hni hns hnr hnx hholds hsb).2 e sv hres cOff v hdisj
                        (hrun.memKept hsm cOff v hdisj hld)
                    framesEq := hfc.2.trans hrun.framesEq
                  }
    · refine ⟨rfl, hentry.regsWf, rfl, fun hlt => ?_, .normal fun i hi => ?_⟩
      · rw [hentry.pc] at hlt ⊢
        simp only [hlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hentryCert
        rw [hentryCert.2]
        exact ⟨hentryCert.1, SlotEnv.holds_top p.cfg vm⟩
      · rw [hentry.frames] at hi; exact absurd hi (Nat.not_lt_zero _)
  · have hprogEq : acc.prog = p := by
      dsimp only [plan, bundle, runLeafInlineAcc] at hact
      dsimp only [acc, bundle, runLeafInlineAcc]
      rw [dite_eq_right (fun h => absurd h.1 hact)]
    rw [hprogEq]
    exact OutcomeObsEq.refl _

/-- **Verified Interprocedural Caller-Frame & Leaf-Summary Pass (`leafInlinePass`):** -/
def leafInlinePass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "leafInline"
  run p      := (runLeafInlineAcc p).2.1.prog
  entryPc_eq := fun p => (runLeafInlineAcc p).2.1.hdr.entryPc_eq
  wf         := fun p hwf => (runLeafInlineAcc p).2.1.hdr.wf hwf
  sound      := leafInlineAcc_sound

theorem leafInlinePass_hdr (p : PackedIrProg) : ProgHeaderEq (leafInlinePass.run p) p :=
  (runLeafInlineAcc p).2.1.hdr

theorem leafInlinePass_numSlots_eq (p : PackedIrProg) :
    (leafInlinePass.run p).numSlots = p.numSlots :=
  (leafInlinePass_hdr p).numSlots_eq

theorem leafInlinePass_slotRel (p : PackedIrProg) (q : Nat) :
    LeafSlotRel p.version ((leafInlinePass.run p).getSlot q) (p.getSlot q) :=
  (runLeafInlineAcc p).2.1.slotRel q

theorem leafInlinePass_keepTails (p : PackedIrProg) (q : Nat)
    (hq : inMacroTail p q = true) :
    (leafInlinePass.run p).getSlot q = p.getSlot q :=
  (runLeafInlineAcc p).2.1.keepTails q hq

theorem leafInlinePass_operandWf (p : PackedIrProg) (h : OperandWf p) :
    OperandWf (leafInlinePass.run p) := by
  intro pc hpc
  have hdr := leafInlinePass_hdr p
  rw [hdr.version_eq, hdr.numSlots_eq]
  rw [hdr.numSlots_eq] at hpc
  exact (leafInlinePass_slotRel p pc).operandOk p.numSlots pc (h pc hpc)

theorem leafInlinePass_frameOps (p : PackedIrProg) (q : Nat) (_hq : q < p.numSlots)
    (hf : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((leafInlinePass.run p).getSlot q) :=
  (leafInlinePass_slotRel p q).frameOpOk hf

theorem leafInlinePass_fresh (p : PackedIrProg) (h : Fresh p) :
    Fresh (leafInlinePass.run p) := by
  intro q hq
  rw [leafInlinePass_numSlots_eq p] at hq
  exact (leafInlinePass_slotRel p q).freshOp (h q hq)

/-! ## 9. Concrete Non-Vacuity Witness (`witness_leafInlinePass_fires`) -/

private def pushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  (((((((buf.push (v &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 8) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 16) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 24) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 32) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 40) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 48) &&& (0xFF : UInt64)).toUInt8)
    |>.push ((v >>> 56) &&& (0xFF : UInt64)).toUInt8

private def packSlots (ops : List IrOpView) : ByteArray :=
  ops.foldl (fun buf op =>
    let (lo, hi) := op.encodeSlot
    pushU64LE (pushU64LE buf lo) hi) ByteArray.empty

/-- 15-slot interprocedural caller + leaf-helper witness (`Version.v3`, `stackFrameSize = 4096`):
    - **Caller (`pc 0..6`):**
      * `pc 0`: `stx .b8 [r10 - 88], r7` (spills callee-saved `r7`),
      * `pc 1..2`: `r1 := r10 - 96`,
      * `pc 3`: `callImm 7` (`helper`),
      * `pc 4`: `ldx .b8 r5, [r0 + 0]` -> folds via leaf summary to `.alu64Imm .mov 5 42`!
      * `pc 5`: `ldx .b8 r2, [r0 + 8]` -> rebases via leaf return provenance to `.ldx .b8 2 10 (-72)`!
      * `pc 6`: `exit`.
    - **Helper (`pc 7..14`):**
      * `pc 7`: `stx .b8 [r10 - 8], r1` (spills caller-frame pointer `r1` into local stack),
      * `pc 8`: `mov64 r1, 0` (clobbers `r1`),
      * `pc 9`: `ldx .b8 r3, [r10 - 8]` (reloads caller-frame pointer into `r3`),
      * `pc 10`: `ldx .b8 r4, [r3 + 8]` -> forwards across call + spill-reload to `.alu64Reg .mov 4 7`!
      * `pc 11`: `stImm .b8 [r3 + 16], 42` -> rebases to `.stImm .b8 10 (-4176) 42`!
      * `pc 12..13`: `r0 := r3 + 16`,
      * `pc 14`: `exit`. -/
def witnessLeafProg : PackedIrProg :=
  let ops : List IrOpView := [
    .stx .b8 10 7 (-88),
    .alu64Reg .mov 1 10,
    .alu64Imm .add 1 (-96),
    .callImm 7,
    .ldx .b8 5 0 0,
    .ldx .b8 2 0 8,
    .exit,
    .stx .b8 10 1 (-8),
    .alu64Imm .mov 1 0,
    .ldx .b8 3 10 (-8),
    .ldx .b8 4 3 8,
    .stImm .b8 3 16 42,
    .alu64Reg .mov 0 3,
    .alu64Imm .add 0 16,
    .exit
  ]
  { version  := .v3
    cfg      := .forVersion .v3
    entryPc  := 0
    numSlots := 15
    slots    := packSlots ops
    leaders  := (((BitSet.empty 15).set 0).set 4).set 7
    rawText  := zeroByteArray (8 * 15) }

private def applyLeafSlotsRaw (p : PackedIrProg) (plan : CallerFramePlan) :
    Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, cur => cur
  | rem + 1, pc, cur =>
    let cur' :=
      if pc < p.numSlots && plan.reachable.test pc && !inMacroTail p pc then
        match chooseLeafRewrite p.version (plan.envAt pc) (p.getSlot pc) with
        | some r => cur.setSlot pc r.1
        | none => cur
      else cur
    applyLeafSlotsRaw p plan rem (pc + 1) cur'

private theorem applyLeafLoop_prog_eq (p : PackedIrProg) (hsz : p.slots.size = 16 * p.numSlots)
    (plan : CallerFramePlan) :
    ∀ rem pc (acc : LeafRewriteAcc p plan),
      (applyLeafLoop p hsz plan rem pc acc).prog = applyLeafSlotsRaw p plan rem pc acc.prog
  | 0, _, _ => rfl
  | rem + 1, pc, acc => by
    unfold applyLeafLoop applyLeafSlotsRaw
    by_cases hpc : pc < p.numSlots
    · by_cases hrch : plan.reachable.test pc = true
      · by_cases hnt : inMacroTail p pc = false
        · simp only [hpc, hrch, hnt, Bool.not_false, ↓reduceDIte, decide_true, Bool.and_self, ↓reduceIte]
          split
          · rename_i r hc
            simp only [hc]
            exact applyLeafLoop_prog_eq p hsz plan rem (pc + 1) _
          · rename_i hc
            simp only [hc]
            exact applyLeafLoop_prog_eq p hsz plan rem (pc + 1) acc
        · simp only [hpc, hrch, hnt, Bool.not_true, ↓reduceDIte, decide_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          exact applyLeafLoop_prog_eq p hsz plan rem (pc + 1) acc
      · simp only [hpc, hrch, ↓reduceDIte, decide_true, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        exact applyLeafLoop_prog_eq p hsz plan rem (pc + 1) acc
    · simp only [hpc, ↓reduceDIte, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact applyLeafLoop_prog_eq p hsz plan rem (pc + 1) acc

private theorem leafInlinePass_run_eq_raw (p : PackedIrProg)
    (hchk : checkCallerFrame p (planCallerFrame p) = true)
    (hact : (planCallerFrame p).active = true)
    (hsz : p.slots.size = 16 * p.numSlots) :
    leafInlinePass.run p = applyLeafSlotsRaw p (planCallerFrame p) p.numSlots 0 p := by
  unfold leafInlinePass runLeafInlineAcc
  dsimp only
  have hcf : checkedCallerFrame p = planCallerFrame p := by
    unfold checkedCallerFrame; rw [ite_eq_left hchk]
  have hcond : (checkedCallerFrame p).active = true ∧ p.slots.size = 16 * p.numSlots := by
    rw [hcf]; exact ⟨hact, hsz⟩
  rw [dite_eq_left hcond]
  dsimp only
  rw [applyLeafLoop_prog_eq]
  dsimp only
  rw [hcf]

set_option maxRecDepth 16384 in
private theorem witnessLeaf_chk :
    checkCallerFrame witnessLeafProg (planCallerFrame witnessLeafProg) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem witnessLeaf_act : (planCallerFrame witnessLeafProg).active = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem witnessLeaf_sz :
    witnessLeafProg.slots.size = 16 * witnessLeafProg.numSlots := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem witnessLeaf_slot10 :
    (applyLeafSlotsRaw witnessLeafProg (planCallerFrame witnessLeafProg) 15 0 witnessLeafProg).getSlot 10 =
      .alu64Reg .mov 4 7 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem witnessLeaf_slot11 :
    (applyLeafSlotsRaw witnessLeafProg (planCallerFrame witnessLeafProg) 15 0 witnessLeafProg).getSlot 11 =
      .stImm .b8 10 (-4176) 42 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem witnessLeaf_slot4 :
    (applyLeafSlotsRaw witnessLeafProg (planCallerFrame witnessLeafProg) 15 0 witnessLeafProg).getSlot 4 =
      .alu64Imm .mov 5 42 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem witnessLeaf_slot5 :
    (applyLeafSlotsRaw witnessLeafProg (planCallerFrame witnessLeafProg) 15 0 witnessLeafProg).getSlot 5 =
      .ldx .b8 2 10 (-72) := by
  decide +kernel

/-- **Concrete Non-Vacuity Theorem (`witness_leafInlinePass_fires`):** -/
theorem witness_leafInlinePass_fires :
    checkCallerFrame witnessLeafProg (planCallerFrame witnessLeafProg) = true ∧
    (leafInlinePass.run witnessLeafProg).getSlot 10 = .alu64Reg .mov 4 7 ∧
    (leafInlinePass.run witnessLeafProg).getSlot 11 = .stImm .b8 10 (-4176) 42 ∧
    (leafInlinePass.run witnessLeafProg).getSlot 4 = .alu64Imm .mov 5 42 ∧
    (leafInlinePass.run witnessLeafProg).getSlot 5 = .ldx .b8 2 10 (-72) := by
  rw [leafInlinePass_run_eq_raw witnessLeafProg witnessLeaf_chk witnessLeaf_act witnessLeaf_sz]
  exact ⟨witnessLeaf_chk, witnessLeaf_slot10, witnessLeaf_slot11, witnessLeaf_slot4, witnessLeaf_slot5⟩

#trjitt_verify_axioms sextInt64_callFrameBumpInt
#trjitt_verify_axioms envEntails_sound
#trjitt_verify_axioms transferEnv_sound
#trjitt_verify_axioms enterCalleeEnv_sound
#trjitt_verify_axioms checkCallerFrame_empty
#trjitt_verify_axioms checkedCallerFrame_valid
#trjitt_verify_axioms leafInlinePass
#trjitt_verify_axioms leafInlinePass_hdr
#trjitt_verify_axioms leafInlinePass_numSlots_eq
#trjitt_verify_axioms leafInlinePass_operandWf
#trjitt_verify_axioms leafInlinePass_frameOps
#trjitt_verify_axioms leafInlinePass_fresh
#trjitt_verify_axioms witness_leafInlinePass_fires

end Trjitt.Ir.LeafInline
