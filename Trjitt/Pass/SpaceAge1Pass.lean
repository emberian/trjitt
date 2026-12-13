/-
  Trjitt.Pass.SpaceAge1Pass
  Single-Pass Universally Verified (`∀ prog`) Optimizations for Solana sBPF v0..v3:

  1. **Affine Pointer-Origin Normalization & Derived-Pointer RCE Coalescing**
     (`normalizeAffineMemOrigins`):
     A strictly `O(N)` single-pass forward abstract-origin rewriter tracking
     `Origin(r) = (rootReg, constDelta)` across `mov64`, `add64Imm`, and `sub64Imm`
     within basic blocks. Rewrites derived loads/stores `[r_derived + off]` directly
     to `[rootReg + Int16.ofInt (delta + off)]` via pure 64-bit modular associativity
     (requiring ZERO pointer-no-wrap hypotheses), enabling downstream `windowedRce`
     and 128-bit pair fusion (`LDP`/`STP`) to coalesce all derived accesses under a
     single `checkedWindow` guard.

  2. **`u128` Branch-Emulated Carry-Chain Recovery to Branchless Hardware `ADDS+ADC` /
     `SUBS+SBC` (ARMv8-A `LNSym`) and `ADD+ADC` / `SUB+SBB` (x86-64 `ZellicX86`)**
     (`u128CarryPass`):
     Recognizes LLVM's 4-instruction branching 128-bit addition/subtraction carry
     diamonds in a single `O(N)` pass, proves exact 128-bit arithmetic and exact
     data-dependent Solana consensus CU metering (`3 + carry` / `3 + borrow`), and
     certifies branchless native machine-code sequences with bit-exact data-dependent
     CU updates directly against BOTH vendored `LNSym` and vendored `ZellicX86`.

  Zero runtime translation validation, zero `sorry`, zero `bv_decide`, zero `native_decide`,
  strictly `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.Ir
import Trjitt.Pass.Peephole
import Trjitt.Pass.WindowedRce
import Trjitt.Pass.Pipeline
import Trjitt.Pass.Contract
import Trjitt.Tactics.PassSim
import Trjitt.Tactics.LnsymSim
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.X64Step

namespace Trjitt.Pass.SpaceAge1Pass

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.WindowedRce
open Trjitt.Pass.Pipeline
open Trjitt.Pass.Contract
open Trjitt.Tactics.PassSim

/-! ## Section 1: 1-Pass Verified Affine Pointer-Origin Normalization (`normalizeAffineMemOrigins`) -/

section AffineOriginRce

/-! ### 1.1 Pure-Kernel 64-Bit Modular Offset Associativity (Zero Wraparound Hypotheses) -/

/-- Sign-extending `0` yields `0 : UInt64`. -/
theorem sextInt64_zero : sextInt64 0 = 0 := by decide

/-- Sign-extension is an additive homomorphism into modular `UInt64` (`BitVec 64`). -/
theorem sextInt64_add (a b : Int) :
    sextInt64 (a + b) = sextInt64 a + sextInt64 b := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (a + b) = BitVec.ofInt 64 a + BitVec.ofInt 64 b
  exact BitVec.ofInt_add a b

/-- Sign-extension commutes with unary negation in modular `UInt64`. -/
theorem sextInt64_neg (a : Int) :
    sextInt64 (-a) = -sextInt64 a := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (-a) = -(BitVec.ofInt 64 a)
  exact BitVec.ofInt_neg

/-- Sign-extending `a - b` equals modular subtraction `sextInt64 a - sextInt64 b`. -/
theorem sextInt64_sub (a b : Int) :
    sextInt64 (a - b) = sextInt64 a - sextInt64 b := by
  rw [Int.sub_eq_add_neg, sextInt64_add, sextInt64_neg]
  apply UInt64.eq_of_toBitVec_eq
  exact (BitVec.sub_eq_add_neg ..).symm

/-- `sext32To64 imm` equals `sextInt64 imm.toInt` definitionally. -/
theorem sext32To64_eq_sextInt64 (imm : Int32) :
    sext32To64 imm = sextInt64 imm.toInt := rfl

/-- Exact round-trip: for any integer `x ∈ [-32768, 32767]`, `(Int16.ofInt x).toInt = x`. -/
theorem int16_ofInt_toInt_eq (x : Int) (hlo : -32768 ≤ x) (hhi : x ≤ 32767) :
    (Int16.ofInt x).toInt = x := by
  change (BitVec.ofInt 16 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 16 : Nat) + 1 : Int) / 2 = 32768 := by decide
  rw [hdiv]
  by_cases hnonneg : 0 ≤ x
  · have hm : x % (2 ^ 16 : Nat) = x := Int.emod_eq_of_lt hnonneg (by omega)
    rw [hm]
    have hlt : x < 32768 := by omega
    simp [hlt]
  · have hm : x % (2 ^ 16 : Nat) = x + (2 ^ 16 : Nat) := by
      have h1 : (x + (2 ^ 16 : Nat)) % (2 ^ 16 : Nat) = x + (2 ^ 16 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hm]
    have hnot : ¬ (x + (2 ^ 16 : Nat) < 32768) := by omega
    simp only [hnot, ↓reduceIte]
    omega

/-- **Zero-Wraparound Modular Virtual-Address Equivalence:**
    If `baseVal = rootVal + sextInt64 d` and `d + off.toInt ∈ [-32768, 32767]`, then
    `baseVal + sextInt64 off.toInt = rootVal + sextInt64 (Int16.ofInt (d + off.toInt)).toInt`
    unconditionally in `UInt64` (NO pointer-no-wrap hypothesis needed!). -/
theorem affine_mem_vaddr_eq (baseVal rootVal : UInt64) (d : Int) (off : Int16)
    (horig : baseVal = rootVal + sextInt64 d)
    (hlo : -32768 ≤ d + off.toInt) (hhi : d + off.toInt ≤ 32767) :
    baseVal + sextInt64 off.toInt =
      rootVal + sextInt64 (Int16.ofInt (d + off.toInt)).toInt := by
  rw [int16_ofInt_toInt_eq (d + off.toInt) hlo hhi, horig, UInt64.add_assoc, ← sextInt64_add]

/-! ### 1.2 11-Entry Flat Affine-Origin Abstract Domain (`OriginTable`) -/

/-- Flat 11-entry abstract origin table mapping each sBPF register `r ∈ 0..10`
    to `some (root, delta)` representing `vm.getReg r = vm.getReg root + sextInt64 delta`. -/
abbrev OriginTable := Array (Option (Reg × Int))

/-- Maximum absolute accumulated affine delta tracked (`±16384`), ensuring wide headroom
    for combining with `Int16` memory offsets (`[-32768, 32767]`). -/
abbrev maxAffineDelta : Int := 16384

/-- Identity origin table at basic-block leaders: `r ↦ some (r, 0)` for `r ∈ 0..10`. -/
def initOrigins : OriginTable :=
  #[ some (0, 0), some (1, 0), some (2, 0), some (3, 0), some (4, 0),
     some (5, 0), some (6, 0), some (7, 0), some (8, 0), some (9, 0), some (10, 0) ]

/-- Invalidate every entry in `tbl` whose tracked root is `dst` (pure `O(1)` 11-slot map). -/
@[inline] def invalidateRoot (tbl : OriginTable) (dst : Reg) : OriginTable :=
  tbl.map fun entry =>
    match entry with
    | some (root, d) => if root == dst then none else some (root, d)
    | none           => none

/-- Overwrite `dst` with an unknown value: invalidate all entries rooted at `dst` and
    re-anchor `dst` itself to `some (dst, 0)` (when `dst < 11`). -/
@[inline] def killOrigin (tbl : OriginTable) (dst : Reg) : OriginTable :=
  if dst.toNat < 11 then
    (invalidateRoot tbl dst).set! dst.toNat (some (dst, 0))
  else
    tbl

/-- Transfer `tbl` across `mov64Reg dst src` (`dst ≠ src`, `dst < 11`):
    1. Invalidate any entry rooted at `dst` (so `src`'s origin cannot still point to `dst`).
    2. Propagate `src`'s remaining origin `(root, d)` (now guaranteed `root ≠ dst`), or if
       `src` was invalidated / `none`, anchor `dst` directly to `some (src, 0)` when `src < 11`! -/
@[inline] def transferMov64 (tbl : OriginTable) (dst src : Reg) : OriginTable :=
  if dst == src then tbl
  else if dst.toNat < 11 then
    let tbl1 := invalidateRoot tbl dst
    let newEntry : Option (Reg × Int) :=
      if src.toNat < 11 then
        match tbl1[src.toNat]! with
        | some (root, d) => some (root, d)
        | none           => some (src, 0)
      else
        some (dst, 0)
    tbl1.set! dst.toNat newEntry
  else
    tbl

/-- Transfer `tbl` across `add64Imm dst imm` or `sub64Imm dst imm` (`!swapSubImm`) with
    signed step `delta ∈ {+imm.toInt, -imm.toInt}`:
    when `tbl[dst] = some (root, d)` with `root ≠ dst` and `|d + delta| ≤ 16384`,
    advances `dst` to `some (root, d + delta)` while invalidating every entry rooted at `dst`! -/
@[inline] def transferAddSubImm64 (tbl : OriginTable) (dst : Reg) (delta : Int) : OriginTable :=
  if dst.toNat < 11 then
    let prev := tbl[dst.toNat]!
    let tbl1 := invalidateRoot tbl dst
    let newEntry : Option (Reg × Int) :=
      match prev with
      | some (root, d) =>
        let d' := d + delta
        if root != dst && decide (-maxAffineDelta ≤ d' ∧ d' ≤ maxAffineDelta) then
          some (root, d')
        else
          some (dst, 0)
      | none => some (dst, 0)
    tbl1.set! dst.toNat newEntry
  else
    tbl

/-- Single-instruction forward transfer function for `OriginTable` across any `IrOp`. -/
def transferOriginsOp (ver : Version) (op : IrOp) (tbl : OriginTable) : OriginTable :=
  match op with
  | .sbpf insn =>
    match insn with
    | .alu64Reg .mov dst src => transferMov64 tbl dst src
    | .alu64Imm .add dst imm => transferAddSubImm64 tbl dst imm.toInt
    | .alu64Imm .sub dst imm =>
      if !ver.swapSubImm then transferAddSubImm64 tbl dst (-imm.toInt)
      else killOrigin tbl dst
    | .alu64Imm _ dst _ | .alu64Reg _ dst _
    | .alu32Imm _ dst _ | .alu32Reg _ dst _
    | .endian _ dst     | .lddw dst _
    | .ldx _ dst _ _ => killOrigin tbl dst
    | .stx _ _ _ _ | .stImm _ _ _ _ => tbl
    | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _
    | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
    | .callImm _ | .callSyscall _ | .callReg _ | .exit => initOrigins
  | .nop _ => tbl
  | .fusedCmpBranch _ _ => initOrigins
  | .checkedWindow _ _ _ _ (.load _ dst _ _) => killOrigin tbl dst
  | .checkedWindow _ _ _ _ (.storeReg _ _ _ _) => tbl
  | .checkedWindow _ _ _ _ (.storeImm _ _ _ _) => tbl
  | .fastMemLoad _ dst _ _ => killOrigin tbl dst
  | .fastMemStoreReg _ _ _ _ | .fastMemStoreImm _ _ _ _ => tbl
  | .frameBump _ _ _ _ => killOrigin tbl 10
  | .fastStackLoad _ dst _ => killOrigin tbl dst
  | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ => tbl

/-- Transfer across an `Option IrOp` slot (`none` resets to `initOrigins`). -/
@[inline] def transferOrigins (ver : Version) (slot : Option IrOp) (tbl : OriginTable) : OriginTable :=
  match slot with
  | some op => transferOriginsOp ver op tbl
  | none    => initOrigins

/-- Try to normalize a memory `(base, off)` pair using `tbl`:
    when `base < 11`, `tbl[base] = some (root, d)`, `root ≠ base ∨ d ≠ 0`, and
    `d + off.toInt ∈ [-32768, 32767]`, returns `some (root, Int16.ofInt (d + off.toInt))`. -/
@[inline] def lookupAffineBase (tbl : OriginTable) (base : Reg) (off : Int16) :
    Option (Reg × Int16) :=
  if base.toNat < 11 then
    match tbl[base.toNat]! with
    | some (root, d) =>
      let comb := d + off.toInt
      if (root != base || d != 0) && decide (-32768 ≤ comb ∧ comb ≤ 32767) then
        some (root, Int16.ofInt comb)
      else
        none
    | none => none
  else
    none

/-- Rewrite a single `IrOp`'s memory addressing operand `[base + off]` to its canonical root
    `[root + (d + off)]` whenever covered by `tbl`. -/
def rewriteAffineOp (tbl : OriginTable) (op : IrOp) : IrOp :=
  match op with
  | .sbpf (.ldx w dst base off) =>
    match lookupAffineBase tbl base off with
    | some (root, off') => .sbpf (.ldx w dst root off')
    | none              => op
  | .sbpf (.stx w base src off) =>
    match lookupAffineBase tbl base off with
    | some (root, off') => .sbpf (.stx w root src off')
    | none              => op
  | .sbpf (.stImm w base off imm) =>
    match lookupAffineBase tbl base off with
    | some (root, off') => .sbpf (.stImm w root off' imm)
    | none              => op
  | _ => op

/-! ### 1.3 Strictly `O(N)` Sound Leader Detection & Single-Pass Forward Rewriter -/

/-- Check in `O(N)` whether `prog` contains any indirect `callReg` instruction
    (which in sBPF can dynamically jump to any non-`none` instruction slot). -/
def progHasCallReg (prog : IrProg) : Bool :=
  prog.ops.any fun slot =>
    match slot with
    | some (.sbpf (.callReg _)) => true
    | _                         => false

/-- Mark `idx` as a block leader when in bounds (`O(1)` in-place `Array.set!`). -/
@[inline] def markLeader (leaders : Array Bool) (idx : Nat) : Array Bool :=
  if idx < leaders.size then leaders.set! idx true else leaders

/-- Mark a list of successor PCs as block leaders. -/
def markLeadersList (leaders : Array Bool) : List Nat → Array Bool
  | []      => leaders
  | x :: xs => markLeadersList (markLeader leaders x) xs

/-- Flat 1-level static block-entry leader targets for canonical `Sbpf.Insn`. -/
def insnLeaderTargets (pc : Nat) : Insn → List Nat
  | .ja off => [jumpTargetPc pc off, pc + 1]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => [jumpTargetPc pc off, pc + 1]
  | .callImm tgt => [tgt, pc + 1]
  | .callSyscall _ | .callReg _ | .exit => [pc + 1]
  | .lddw _ _ => [pc + 1, pc + 2]
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ => []

/-- Flat 1-level static block-entry leader targets for `IrOp`. -/
def irOpLeaderTargets (pc : Nat) : IrOp → List Nat
  | .sbpf insn => insnLeaderTargets pc insn
  | .fusedCmpBranch fb _ => (pc + 1) :: fusedBranchSuccs fb
  | .nop _ | .checkedWindow _ _ _ _ _ | .fastMemLoad _ _ _ _ | .fastMemStoreReg _ _ _ _
  | .fastMemStoreImm _ _ _ _ | .frameBump _ _ _ _ | .fastStackLoad _ _ _
  | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ => []

/-- Static block-entry leader targets induced by slot `pc`. -/
def opLeaderTargets (pc : Nat) : Option IrOp → List Nat
  | none    => [pc, pc + 1]
  | some op => irOpLeaderTargets pc op

/-- Mark all sound basic-block entry targets produced by slot `pc`. -/
@[inline] def markOpLeaders (leaders : Array Bool) (pc : Nat) (slot : Option IrOp) : Array Bool :=
  markLeadersList leaders (opLeaderTargets pc slot)

/-- Single `O(N)` loop computing sound block-entry leader flags for `prog`. -/
def computeAffineLeadersAux (ops : Array (Option IrOp)) :
    Nat → Nat → Array Bool → Array Bool
  | 0, _, leaders => leaders
  | rem + 1, pc, leaders =>
    computeAffineLeadersAux ops rem (pc + 1) (markOpLeaders leaders pc ops[pc]!)

/-- Compute sound block-entry leader flags in strictly `O(N)` time (without trusting
    unverified `prog.isLeader`). Always marks `0`, `prog.entryPc`, every static jump/call/
    fused-branch target, and every post-terminator / post-`lddw` slot. -/
def computeAffineLeaders (prog : IrProg) : Array Bool :=
  let init0 := Array.replicate prog.ops.size false
  let init1 := markLeader (markLeader init0 0) prog.entryPc
  computeAffineLeadersAux prog.ops prog.ops.size 0 init1

/-- Strictly `O(N)` single-pass forward loop rewriting derived memory accesses using `Array.push`. -/
def normalizeAffineLoop (ver : Version) (ops : Array (Option IrOp)) (leaders : Array Bool) :
    Nat → Nat → OriginTable → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, _, acc => acc
  | rem + 1, pc, curTbl, acc =>
    let tbl := if leaders[pc]! then initOrigins else curTbl
    let slot := ops[pc]!
    let slot' := slot.map (rewriteAffineOp tbl)
    let nextTbl := transferOrigins ver slot tbl
    normalizeAffineLoop ver ops leaders rem (pc + 1) nextTbl (acc.push slot')

/-- **Space-Age Pass 1 (`normalizeAffineMemOrigins`):**
    Strictly `O(N)` single-pass affine pointer-origin normalization pass (`IrProg → IrProg`).
    Rewrites derived loads/stores `[base + off]` to `[root + (d + off)]` so downstream
    `windowedRce` and `SuperInsn` 128-bit `LDP`/`STP` pair fusion automatically coalesce
    all derived-pointer accesses under a single `checkedWindow`!
    Returns `prog` unchanged if `prog` contains dynamic indirect `callReg`. -/
def normalizeAffineMemOrigins (prog : IrProg) : IrProg :=
  if progHasCallReg prog then
    prog
  else
    let leaders := computeAffineLeaders prog
    let ops' := normalizeAffineLoop prog.version prog.ops leaders prog.ops.size 0
                  initOrigins (Array.emptyWithCapacity prog.ops.size)
    { prog with ops := ops' }

/-- Count how many memory instructions were rewritten to a different `(base, off)` by
    `normalizeAffineMemOrigins`. -/
def countAffineRewrites (orig norm : IrProg) : Nat :=
  let n := min orig.ops.size norm.ops.size
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      let inc := if orig.ops[i]! != norm.ops[i]! then 1 else 0
      go rem (i + 1) (acc + inc)
  go n 0 0

/-! ### 1.4 Universal (`∀ prog`) Exact Step-for-Step Soundness Proof -/

/-- Semantic soundness invariant of an 11-entry `OriginTable` against `vm : VmState`:
    every populated entry `tbl[r] = some (root, d)` has `root < 11` and satisfies
    exact 64-bit modular equality `vm.getReg r = vm.getReg root + sextInt64 d`. -/
def OriginsHold (vm : VmState) (tbl : OriginTable) : Prop :=
  tbl.size = 11 ∧
  ∀ (r : Reg), r.toNat < 11 → ∀ (root : Reg) (d : Int),
    tbl[r.toNat]! = some (root, d) →
    root.toNat < 11 ∧ vm.getReg r = vm.getReg root + sextInt64 d

private theorem reg_ofNat_toNat {i : Nat} (hi : i < 256) :
    (UInt8.ofNat i).toNat = i := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hi]

private theorem reg_eq_of_toNat_eq {a b : Reg} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_add_zero_sext (x : UInt64) : x + sextInt64 0 = x := by
  rw [sextInt64_zero]
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem initOrigins_get (r : Reg) (hr : r.toNat < 11) :
    initOrigins[r.toNat]! = some (r, 0) := by
  rcases r with ⟨⟨v, hv⟩⟩
  change v < 11 at hr
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | n + 11 => omega

theorem originsHold_init (vm : VmState) : OriginsHold vm initOrigins := by
  refine ⟨rfl, fun r hr root d hent => ?_⟩
  rw [initOrigins_get r hr, Option.some.injEq, Prod.mk.injEq] at hent
  obtain ⟨h1, h2⟩ := hent
  subst h1; subst h2
  exact ⟨hr, (u64_add_zero_sext _).symm⟩

private theorem invalidateRoot_size (tbl : OriginTable) (dst : Reg) :
    (invalidateRoot tbl dst).size = tbl.size := by
  simp [invalidateRoot]

private theorem invalidateRoot_get_some {tbl : OriginTable} {dst : Reg} {i : Nat}
    {root : Reg} {d : Int} (hi : i < tbl.size)
    (h : (invalidateRoot tbl dst)[i]! = some (root, d)) :
    tbl[i]! = some (root, d) ∧ root ≠ dst := by
  unfold invalidateRoot at h
  have hi' : i < (tbl.map fun entry =>
      match entry with
      | some (root, d) => if root == dst then none else some (root, d)
      | none           => none).size := by simp [hi]
  rw [getElem!_pos _ i hi', Array.getElem_map] at h
  rw [getElem!_pos tbl i hi]
  cases hcur : tbl[i] with
  | none => simp [hcur] at h
  | some p =>
    rcases p with ⟨r0, d0⟩
    simp only [hcur] at h
    split at h
    · cases h
    · rename_i hne
      injection h with hp
      injection hp with hr hd
      subst hr; subst hd
      exact ⟨rfl, fun heq => hne (beq_iff_eq.mpr heq)⟩

theorem originsHold_with_cu_pc_mem {vm : VmState} {tbl : OriginTable}
    (h : OriginsHold vm tbl) (cu' : Int64) (pc' : Nat) (mem' : GuestMem) :
    OriginsHold { vm with cu := cu', pc := pc', mem := mem' } tbl := h

theorem originsHold_killOrigin {vm : VmState} {tbl : OriginTable}
    (h : OriginsHold vm tbl) (_hwf : RegsWf vm) (dst : Reg) (v : UInt64) :
    OriginsHold (vm.setReg dst v) (killOrigin tbl dst) := by
  obtain ⟨hsz, hall⟩ := h
  unfold killOrigin
  by_cases hdst : dst.toNat < 11
  · simp only [hdst, ↓reduceIte]
    refine ⟨by simp [invalidateRoot_size, hsz], fun r hr root d hent => ?_⟩
    by_cases heq : r.toNat = dst.toNat
    · have hrd : r = dst := reg_eq_of_toNat_eq heq
      subst hrd
      rw [getElem_bang_set_bang_self _ r.toNat _ (by rw [invalidateRoot_size, hsz]; exact hr)] at hent
      injection hent with hp; injection hp with hroot hd; subst hroot; subst hd
      exact ⟨hr, (u64_add_zero_sext _).symm⟩
    · have hne : r ≠ dst := fun hEq => heq (congrArg UInt8.toNat hEq)
      rw [getElem_bang_set_bang_ne _ dst.toNat r.toNat _ heq] at hent
      obtain ⟨hprev, hroot_ne⟩ := invalidateRoot_get_some (by omega) hent
      obtain ⟨hroot_lt, hval⟩ := hall r hr root d hprev
      refine ⟨hroot_lt, ?_⟩
      rw [vmState_getReg_setReg_ne vm dst r v hne,
          vmState_getReg_setReg_ne vm dst root v hroot_ne]
      exact hval
  · simp only [hdst, ↓reduceIte]
    refine ⟨hsz, fun r hr root d hent => ?_⟩
    obtain ⟨hroot_lt, hval⟩ := hall r hr root d hent
    have hne1 : r ≠ dst := fun hEq => hdst (by rw [← hEq]; exact hr)
    have hne2 : root ≠ dst := fun hEq => hdst (by rw [← hEq]; exact hroot_lt)
    refine ⟨hroot_lt, ?_⟩
    rw [vmState_getReg_setReg_ne vm dst r v hne1,
        vmState_getReg_setReg_ne vm dst root v hne2]
    exact hval

theorem originsHold_transferMov64 {vm : VmState} {tbl : OriginTable}
    (h : OriginsHold vm tbl) (hwf : RegsWf vm) (dst src : Reg) :
    OriginsHold (vm.setReg dst (vm.getReg src)) (transferMov64 tbl dst src) := by
  obtain ⟨hsz, hall⟩ := h
  unfold transferMov64
  by_cases hsame : (dst == src) = true
  · have heq : dst = src := beq_iff_eq.mp hsame
    subst heq
    simp only [beq_self_eq_true, ↓reduceIte, vmState_setReg_getReg_self]
    exact ⟨hsz, hall⟩
  · have hne_ds : dst ≠ src := fun hEq => hsame (beq_iff_eq.mpr hEq)
    simp only [hsame, Bool.false_eq_true, ↓reduceIte]
    by_cases hdst : dst.toNat < 11
    · simp only [hdst, ↓reduceIte]
      have hdst_regs : dst.toNat < vm.regs.size := by unfold RegsWf at hwf; omega
      refine ⟨by simp [invalidateRoot_size, hsz], fun r hr root d hent => ?_⟩
      by_cases heq : r.toNat = dst.toNat
      · have hrd : r = dst := reg_eq_of_toNat_eq heq
        subst hrd
        rw [getElem_bang_set_bang_self _ r.toNat _ (by rw [invalidateRoot_size, hsz]; exact hr)] at hent
        by_cases hsrc : src.toNat < 11
        · simp only [hsrc, ↓reduceIte] at hent
          cases hinv : (invalidateRoot tbl r)[src.toNat]! with
          | none =>
            simp only [hinv, Option.some.injEq, Prod.mk.injEq] at hent
            obtain ⟨rfl, rfl⟩ := hent
            refine ⟨hsrc, ?_⟩
            rw [vmState_getReg_setReg_self vm r _ hdst_regs,
                vmState_getReg_setReg_ne vm r src _ hne_ds.symm,
                u64_add_zero_sext]
          | some p =>
            rcases p with ⟨r0, d0⟩
            simp only [hinv, Option.some.injEq, Prod.mk.injEq] at hent
            obtain ⟨hreq, hdeq⟩ := hent
            subst hreq; subst hdeq
            obtain ⟨hprev, hroot_ne⟩ := invalidateRoot_get_some (by omega) hinv
            obtain ⟨hroot_lt, hval⟩ := hall src hsrc r0 d0 hprev
            refine ⟨hroot_lt, ?_⟩
            rw [vmState_getReg_setReg_self vm r _ hdst_regs,
                vmState_getReg_setReg_ne vm r r0 _ hroot_ne]
            exact hval
        · simp only [hsrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hent
          obtain ⟨rfl, rfl⟩ := hent
          exact ⟨hr, (u64_add_zero_sext _).symm⟩
      · have hne : r ≠ dst := fun hEq => heq (congrArg UInt8.toNat hEq)
        rw [getElem_bang_set_bang_ne _ dst.toNat r.toNat _ heq] at hent
        obtain ⟨hprev, hroot_ne⟩ := invalidateRoot_get_some (by omega) hent
        obtain ⟨hroot_lt, hval⟩ := hall r hr root d hprev
        refine ⟨hroot_lt, ?_⟩
        rw [vmState_getReg_setReg_ne vm dst r _ hne,
            vmState_getReg_setReg_ne vm dst root _ hroot_ne]
        exact hval
    · simp only [hdst, ↓reduceIte]
      refine ⟨hsz, fun r hr root d hent => ?_⟩
      obtain ⟨hroot_lt, hval⟩ := hall r hr root d hent
      have hne1 : r ≠ dst := fun hEq => hdst (by rw [← hEq]; exact hr)
      have hne2 : root ≠ dst := fun hEq => hdst (by rw [← hEq]; exact hroot_lt)
      refine ⟨hroot_lt, ?_⟩
      rw [vmState_getReg_setReg_ne vm dst r _ hne1,
          vmState_getReg_setReg_ne vm dst root _ hne2]
      exact hval

theorem originsHold_transferAddSubImm64 {vm : VmState} {tbl : OriginTable}
    (h : OriginsHold vm tbl) (hwf : RegsWf vm) (dst : Reg) (delta : Int) :
    OriginsHold (vm.setReg dst (vm.getReg dst + sextInt64 delta)) (transferAddSubImm64 tbl dst delta) := by
  obtain ⟨hsz, hall⟩ := h
  unfold transferAddSubImm64
  by_cases hdst : dst.toNat < 11
  · simp only [hdst, ↓reduceIte]
    have hdst_regs : dst.toNat < vm.regs.size := by unfold RegsWf at hwf; omega
    refine ⟨by simp [invalidateRoot_size, hsz], fun r hr root d hent => ?_⟩
    by_cases heq : r.toNat = dst.toNat
    · have hrd : r = dst := reg_eq_of_toNat_eq heq
      subst hrd
      rw [getElem_bang_set_bang_self _ r.toNat _ (by rw [invalidateRoot_size, hsz]; exact hr)] at hent
      cases hprev : tbl[r.toNat]! with
      | none =>
        simp only [hprev, Option.some.injEq, Prod.mk.injEq] at hent
        obtain ⟨rfl, rfl⟩ := hent
        exact ⟨hr, (u64_add_zero_sext _).symm⟩
      | some p =>
        rcases p with ⟨r0, d0⟩
        simp only [hprev] at hent
        split at hent
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hent
          obtain ⟨hreq, hdeq⟩ := hent
          subst hreq; subst hdeq
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
          obtain ⟨hroot_ne, _⟩ := hcond
          obtain ⟨hroot_lt, hval⟩ := hall r hr r0 d0 hprev
          refine ⟨hroot_lt, ?_⟩
          rw [vmState_getReg_setReg_self vm r _ hdst_regs,
              vmState_getReg_setReg_ne vm r r0 _ hroot_ne,
              hval, UInt64.add_assoc, ← sextInt64_add]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hent
          obtain ⟨rfl, rfl⟩ := hent
          exact ⟨hr, (u64_add_zero_sext _).symm⟩
    · have hne : r ≠ dst := fun hEq => heq (congrArg UInt8.toNat hEq)
      rw [getElem_bang_set_bang_ne _ dst.toNat r.toNat _ heq] at hent
      obtain ⟨hprev, hroot_ne⟩ := invalidateRoot_get_some (by omega) hent
      obtain ⟨hroot_lt, hval⟩ := hall r hr root d hprev
      refine ⟨hroot_lt, ?_⟩
      rw [vmState_getReg_setReg_ne vm dst r _ hne,
          vmState_getReg_setReg_ne vm dst root _ hroot_ne]
      exact hval
  · simp only [hdst, ↓reduceIte]
    refine ⟨hsz, fun r hr root d hent => ?_⟩
    obtain ⟨hroot_lt, hval⟩ := hall r hr root d hent
    have hne1 : r ≠ dst := fun hEq => hdst (by rw [← hEq]; exact hr)
    have hne2 : root ≠ dst := fun hEq => hdst (by rw [← hEq]; exact hroot_lt)
    refine ⟨hroot_lt, ?_⟩
    rw [vmState_getReg_setReg_ne vm dst r _ hne1,
        vmState_getReg_setReg_ne vm dst root _ hne2]
    exact hval

/-- Helper: `lookupAffineBase` returns a `(root, off')` computing the EXACT same 64-bit
    modular virtual address as `(base, off)`! -/
theorem lookupAffineBase_vaddr_eq {vm : VmState} {tbl : OriginTable}
    (h : OriginsHold vm tbl) {base root : Reg} {off off' : Int16}
    (hlook : lookupAffineBase tbl base off = some (root, off')) :
    vm.getReg root + sextInt64 off'.toInt = vm.getReg base + sextInt64 off.toInt := by
  unfold lookupAffineBase at hlook
  split at hlook
  · rename_i hbase
    cases hent : tbl[base.toNat]! with
    | none => simp [hent] at hlook
    | some p =>
      rcases p with ⟨r0, d0⟩
      simp only [hent] at hlook
      split at hlook
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at hlook
        obtain ⟨hreq, hoeq⟩ := hlook
        subst hreq; subst hoeq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨_, hlo, hhi⟩ := hcond
        obtain ⟨_, hval⟩ := h.2 base hbase r0 d0 hent
        exact (affine_mem_vaddr_eq (vm.getReg base) (vm.getReg r0) d0 off hval hlo hhi).symm
      · cases hlook
  · cases hlook

/-- Ghost functional specification of the origin table at slot `pc` along the single-pass sweep. -/
def affineTableAt (ver : Version) (ops : Array (Option IrOp)) (leaders : Array Bool) : Nat → OriginTable
  | 0      => initOrigins
  | pc + 1 =>
    if leaders[pc + 1]! then initOrigins
    else transferOrigins ver ops[pc]! (affineTableAt ver ops leaders pc)

private theorem affineTableAt_leader (ver : Version) (ops : Array (Option IrOp))
    (leaders : Array Bool) (pc : Nat) (hl : leaders[pc]! = true) :
    affineTableAt ver ops leaders pc = initOrigins := by
  cases pc with
  | zero => rfl
  | succ k => simp [affineTableAt, hl]

private theorem normalizeAffineLoop_spec (ver : Version) (ops : Array (Option IrOp))
    (leaders : Array Bool) :
    ∀ (rem pc : Nat) (curTbl : OriginTable) (acc : Array (Option IrOp)),
      pc + rem = ops.size →
      acc.size = pc →
      ((pc = 0 ∧ curTbl = initOrigins) ∨
        (0 < pc ∧ curTbl = transferOrigins ver ops[pc - 1]! (affineTableAt ver ops leaders (pc - 1)))) →
      (∀ i : Nat, i < pc → acc[i]! = (ops[i]!).map (rewriteAffineOp (affineTableAt ver ops leaders i))) →
      (normalizeAffineLoop ver ops leaders rem pc curTbl acc).size = ops.size ∧
      (∀ i : Nat, i < ops.size →
        (normalizeAffineLoop ver ops leaders rem pc curTbl acc)[i]! =
          (ops[i]!).map (rewriteAffineOp (affineTableAt ver ops leaders i)))
  | 0, pc, _, acc, hsum, haccSz, _, hprev => by
    have hpc : pc = ops.size := by omega
    subst hpc
    exact ⟨haccSz, hprev⟩
  | rem + 1, pc, curTbl, acc, hsum, haccSz, hcur, hprev => by
    unfold normalizeAffineLoop
    have htbl_eq : (if leaders[pc]! then initOrigins else curTbl) = affineTableAt ver ops leaders pc := by
      cases pc with
      | zero =>
        rcases hcur with ⟨_, rfl⟩ | ⟨hpos, _⟩
        · simp [affineTableAt]
        · omega
      | succ k =>
        rcases hcur with ⟨h0, _⟩ | ⟨_, hcurEq⟩
        · cases h0
        · simp only [Nat.add_sub_cancel] at hcurEq
          simp only [affineTableAt, hcurEq]
    rw [htbl_eq]
    let slot' := Option.map (rewriteAffineOp (affineTableAt ver ops leaders pc)) ops[pc]!
    apply normalizeAffineLoop_spec ver ops leaders rem (pc + 1) _ (acc.push slot') (by omega) (by simp [haccSz])
      (Or.inr ⟨Nat.succ_pos _, rfl⟩)
    intro i hi
    by_cases hlt : i < pc
    · have hi1 : i < acc.size := by omega
      have hi2 : i < (acc.push slot').size := by simp; omega
      rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos acc i hi1]
      exact hprev i hlt
    · have heq : i = pc := by omega
      subst heq
      have hpush : (acc.push slot')[acc.size]! = slot' := by
        rw [getElem!_pos _ acc.size (by simp), Array.getElem_push_eq]
      rw [haccSz] at hpush
      exact hpush

/-! #### Monotonicity & Completeness of `computeAffineLeaders` -/

private theorem markLeader_size (leaders : Array Bool) (idx : Nat) :
    (markLeader leaders idx).size = leaders.size := by
  unfold markLeader; split <;> simp

private theorem markLeader_self (leaders : Array Bool) (idx : Nat) (h : idx < leaders.size) :
    (markLeader leaders idx)[idx]! = true := by
  unfold markLeader
  simp only [h, ↓reduceIte, getElem_bang_set_bang_self leaders idx true h]

private theorem markLeader_mono (leaders : Array Bool) (idx j : Nat)
    (hj : leaders[j]! = true) :
    (markLeader leaders idx)[j]! = true := by
  unfold markLeader
  split
  · by_cases heq : j = idx
    · subst heq; exact getElem_bang_set_bang_self leaders j true ‹_›
    · rw [getElem_bang_set_bang_ne leaders idx j true heq]; exact hj
  · exact hj

private theorem markLeadersList_size (leaders : Array Bool) :
    ∀ xs : List Nat, (markLeadersList leaders xs).size = leaders.size
  | [] => rfl
  | x :: xs => (markLeadersList_size _ xs).trans (markLeader_size leaders x)

private theorem markLeadersList_mono (leaders : Array Bool) (j : Nat) :
    ∀ xs : List Nat, leaders[j]! = true → (markLeadersList leaders xs)[j]! = true
  | [], hj => hj
  | x :: xs, hj => markLeadersList_mono (markLeader leaders x) j xs (markLeader_mono leaders x j hj)

private theorem markLeadersList_mem (leaders : Array Bool) :
    ∀ (xs : List Nat) {x : Nat}, x ∈ xs → x < leaders.size →
      (markLeadersList leaders xs)[x]! = true
  | [], _, h, _ => nomatch h
  | y :: ys, x, hmem, hx => by
    simp only [markLeadersList]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact markLeadersList_mono (markLeader leaders x) x ys (markLeader_self leaders x hx)
    · exact markLeadersList_mem (markLeader leaders y) ys htail (by rw [markLeader_size]; exact hx)

private theorem markOpLeaders_size (leaders : Array Bool) (pc : Nat) (slot : Option IrOp) :
    (markOpLeaders leaders pc slot).size = leaders.size :=
  markLeadersList_size leaders (opLeaderTargets pc slot)

private theorem markOpLeaders_mono (leaders : Array Bool) (pc : Nat) (slot : Option IrOp) (j : Nat)
    (hj : leaders[j]! = true) :
    (markOpLeaders leaders pc slot)[j]! = true :=
  markLeadersList_mono leaders j (opLeaderTargets pc slot) hj

private theorem markOpLeaders_mem (leaders : Array Bool) (pc : Nat) (slot : Option IrOp)
    {j : Nat} (hmem : j ∈ opLeaderTargets pc slot) (hj : j < leaders.size) :
    (markOpLeaders leaders pc slot)[j]! = true :=
  markLeadersList_mem leaders (opLeaderTargets pc slot) hmem hj

private theorem computeAffineLeadersAux_spec (ops : Array (Option IrOp)) :
    ∀ (rem pc : Nat) (leaders : Array Bool),
      pc + rem = ops.size →
      leaders.size = ops.size →
      (computeAffineLeadersAux ops rem pc leaders).size = ops.size ∧
      (∀ j : Nat, leaders[j]! = true → (computeAffineLeadersAux ops rem pc leaders)[j]! = true) ∧
      (∀ k : Nat, pc ≤ k → k < ops.size →
        ∀ j : Nat, j ∈ opLeaderTargets k ops[k]! → j < ops.size →
          (computeAffineLeadersAux ops rem pc leaders)[j]! = true)
  | 0, pc, leaders, hsum, hsz =>
    ⟨hsz, fun _ hj => hj, fun k hge hlt => absurd hlt (by omega)⟩
  | rem + 1, pc, leaders, hsum, hsz => by
    unfold computeAffineLeadersAux
    let l1 := markOpLeaders leaders pc ops[pc]!
    have hl1_sz : l1.size = ops.size := (markOpLeaders_size leaders pc ops[pc]!).trans hsz
    obtain ⟨hsz', hmono', hstep'⟩ := computeAffineLeadersAux_spec ops rem (pc + 1) l1 (by omega) hl1_sz
    refine ⟨hsz', fun j hj => hmono' j (markOpLeaders_mono leaders pc ops[pc]! j hj), ?_⟩
    intro k hk1 hk2 j hmem hj
    by_cases heq : k = pc
    · subst heq
      exact hmono' j (markOpLeaders_mem leaders k ops[k]! hmem (by omega))
    · exact hstep' k (by omega) hk2 j hmem hj

private theorem computeAffineLeaders_size (prog : IrProg) :
    (computeAffineLeaders prog).size = prog.ops.size := by
  unfold computeAffineLeaders
  have hsz : (markLeader (markLeader (Array.replicate prog.ops.size false) 0) prog.entryPc).size = prog.ops.size := by
    rw [markLeader_size, markLeader_size, Array.size_replicate]
  exact (computeAffineLeadersAux_spec prog.ops prog.ops.size 0 _ (by omega) hsz).1

private theorem computeAffineLeaders_zero (prog : IrProg) (h : 0 < prog.ops.size) :
    (computeAffineLeaders prog)[0]! = true := by
  unfold computeAffineLeaders
  have hsz : (markLeader (markLeader (Array.replicate prog.ops.size false) 0) prog.entryPc).size = prog.ops.size := by
    rw [markLeader_size, markLeader_size, Array.size_replicate]
  apply (computeAffineLeadersAux_spec prog.ops prog.ops.size 0 _ (by omega) hsz).2.1
  exact markLeader_mono _ _ 0 (markLeader_self _ 0 (by rw [Array.size_replicate]; exact h))

private theorem computeAffineLeaders_entry (prog : IrProg) (h : prog.entryPc < prog.ops.size) :
    (computeAffineLeaders prog)[prog.entryPc]! = true := by
  unfold computeAffineLeaders
  have hsz : (markLeader (markLeader (Array.replicate prog.ops.size false) 0) prog.entryPc).size = prog.ops.size := by
    rw [markLeader_size, markLeader_size, Array.size_replicate]
  apply (computeAffineLeadersAux_spec prog.ops prog.ops.size 0 _ (by omega) hsz).2.1
  exact markLeader_self _ prog.entryPc (by rw [markLeader_size, Array.size_replicate]; exact h)

private theorem computeAffineLeaders_target (prog : IrProg) (pc j : Nat)
    (hpc : pc < prog.ops.size) (hmem : j ∈ opLeaderTargets pc prog.ops[pc]!)
    (hj : j < prog.ops.size) :
    (computeAffineLeaders prog)[j]! = true := by
  unfold computeAffineLeaders
  have hsz : (markLeader (markLeader (Array.replicate prog.ops.size false) 0) prog.entryPc).size = prog.ops.size := by
    rw [markLeader_size, markLeader_size, Array.size_replicate]
  exact (computeAffineLeadersAux_spec prog.ops prog.ops.size 0 _ (by omega) hsz).2.2
    pc (Nat.zero_le _) hpc j hmem hj

private theorem progHasCallReg_false_slot {prog : IrProg} (hno : progHasCallReg prog = false)
    (pc : Nat) (r : Reg) : prog.ops[pc]! ≠ some (.sbpf (.callReg r)) := by
  intro heq
  by_cases hlt : pc < prog.ops.size
  · unfold progHasCallReg at hno
    rw [Array.any_eq_false] at hno
    have hpc := hno pc hlt
    rw [getElem!_pos prog.ops pc hlt] at heq
    rw [heq] at hpc
    simp at hpc
  · rw [getElem!_neg prog.ops pc hlt] at heq
    cases heq

private theorem rewriteAffineOp_isNone_eq (prog : IrProg) (pc : Nat) :
    (normalizeAffineMemOrigins prog).ops[pc]!.isNone = prog.ops[pc]!.isNone := by
  unfold normalizeAffineMemOrigins
  split
  · rfl
  · dsimp only
    let leaders := computeAffineLeaders prog
    have hspec := normalizeAffineLoop_spec prog.version prog.ops leaders prog.ops.size 0
      initOrigins (Array.emptyWithCapacity prog.ops.size) (by omega) (by simp) (Or.inl ⟨rfl, rfl⟩)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    by_cases hlt : pc < prog.ops.size
    · rw [hspec.2 pc hlt]
      cases prog.ops[pc]! <;> rfl
    · have hlt' : ¬ pc < (normalizeAffineLoop prog.version prog.ops leaders prog.ops.size 0
          initOrigins (Array.emptyWithCapacity prog.ops.size)).size := by omega
      rw [getElem!_neg _ pc hlt', getElem!_neg prog.ops pc hlt]

/-- Global simulation invariant for `normalizeAffineMemOrigins`:
    1. Both states have identical `VmState` and satisfy `IrStateValid` and `RegsWf`.
    2. `OriginsHold` holds for `affineTableAt` at the current `pc`.
    3. Every saved `CallFrame.returnPc` on the call stack is marked as a leader. -/
private def AffineSimInv (prog : IrProg) (st1 st2 : IrState) : Prop :=
  IrStateValid st1 ∧
  IrStateValid st2 ∧
  st1.vm = st2.vm ∧
  RegsWf st2.vm ∧
  (st2.vm.pc < prog.ops.size →
    OriginsHold st2.vm (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc)) ∧
  (∀ f ∈ st2.vm.frames, f.returnPc < prog.ops.size →
    (computeAffineLeaders prog)[f.returnPc]! = true)

private theorem array_push_mem_frames (frames : Array CallFrame) (f0 f : CallFrame)
    (h : f ∈ frames.push f0) : f ∈ frames ∨ f = f0 := by
  have hl : f ∈ (frames.push f0).toList := Array.mem_def.mp h
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hl
  rcases hl with h1 | h2
  · exact Or.inl (Array.mem_def.mpr h1)
  · exact Or.inr h2

private theorem array_pop_mem_frames (frames : Array CallFrame) (f : CallFrame)
    (h : f ∈ frames.pop) : f ∈ frames := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp h
  have hi' : i < frames.size := by simp at hi; omega
  rw [Array.getElem_pop]
  exact Array.getElem_mem hi'

private theorem array_back_bang_mem_frames (frames : Array CallFrame) (hpos : frames.size > 0) :
    frames.back! ∈ frames := by
  have h1 : frames.back! = frames[frames.size - 1]'(by omega) := by
    simp [Array.back!, getElem!_pos, show frames.size - 1 < frames.size by omega]
  rw [h1]
  exact Array.getElem_mem (by omega)

private theorem originsHold_at_next (prog : IrProg) (vm' : VmState) (pc : Nat)
    (htr : OriginsHold vm' (transferOrigins prog.version prog.ops[pc]!
      (affineTableAt prog.version prog.ops (computeAffineLeaders prog) pc))) :
    pc + 1 < prog.ops.size →
    OriginsHold vm' (affineTableAt prog.version prog.ops (computeAffineLeaders prog) (pc + 1)) := by
  intro _
  simp only [affineTableAt]
  split
  · exact originsHold_init vm'
  · exact htr

private theorem originsHold_at_leader (prog : IrProg) (vm' : VmState) (tgt : Nat)
    (hl : tgt < prog.ops.size → (computeAffineLeaders prog)[tgt]! = true) :
    tgt < prog.ops.size →
    OriginsHold vm' (affineTableAt prog.version prog.ops (computeAffineLeaders prog) tgt) := by
  intro hlt
  rw [affineTableAt_leader prog.version prog.ops (computeAffineLeaders prog) tgt (hl hlt)]
  exact originsHold_init vm'

private theorem step_affine_sim (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (hno : progHasCallReg prog = false)
    {st1 st2 : IrState} (hinv : AffineSimInv prog st1 st2) :
    match stepIr (normalizeAffineMemOrigins prog) sys st1, stepIr prog sys st2 with
    | .halt c1 vm1,     .halt c2 vm2     => c1 = c2 ∧ vm1 = vm2
    | .cont st1',       .cont st2'       => AffineSimInv prog st1' st2'
    | .contFused2 st1', .contFused2 st2' => AffineSimInv prog st1' st2'
    | _,                _                => False := by
  obtain ⟨hv1, hv2, hvm, hwf, horig, hframes⟩ := hinv
  let norm := normalizeAffineMemOrigins prog
  change match stepIr norm sys st1, stepIr prog sys st2 with
    | .halt c1 vm1,     .halt c2 vm2     => c1 = c2 ∧ vm1 = vm2
    | .cont st1',       .cont st2'       => AffineSimInv prog st1' st2'
    | .contFused2 st1', .contFused2 st2' => AffineSimInv prog st1' st2'
    | _,                _                => False
  have hnorm_eq : norm = { prog with
      ops := normalizeAffineLoop prog.version prog.ops (computeAffineLeaders prog) prog.ops.size 0
               initOrigins (Array.emptyWithCapacity prog.ops.size) } := by
    simp [norm, normalizeAffineMemOrigins, hno]
  have hloop := normalizeAffineLoop_spec prog.version prog.ops (computeAffineLeaders prog) prog.ops.size 0
    initOrigins (Array.emptyWithCapacity prog.ops.size) (by omega) (by simp) (Or.inl ⟨rfl, rfl⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  have hnone : ∀ p : Nat, norm.ops[p]!.isNone = prog.ops[p]!.isNone :=
    rewriteAffineOp_isNone_eq prog
  have hver : norm.version = prog.version := by rw [hnorm_eq]
  have hslots : norm.numSlots = prog.numSlots := by rw [hnorm_eq]
  by_cases hcu : st2.vm.cu ≤ 0
  · simp [stepIr, hcu, hvm]
  · by_cases hpc_ge : st2.vm.pc ≥ prog.numSlots
    · have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
      have hpc1 : st1.vm.pc ≥ norm.numSlots := by rw [hvm, hslots]; exact hpc_ge
      unfold stepIr
      simp only [hcu, hcu1, hpc_ge, hpc1, ↓reduceIte]
      simp [hvm]
    · by_cases hpc_ops : st2.vm.pc < prog.ops.size
      · have horig_pc : OriginsHold st2.vm (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc) :=
          horig hpc_ops
        have hslot_norm : norm.ops[st2.vm.pc]! =
            (prog.ops[st2.vm.pc]!).map (rewriteAffineOp (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc)) := by
          rw [hnorm_eq]; exact hloop.2 st2.vm.pc hpc_ops
        -- First establish step-level `VmState` agreement (`hstep_eq`)
        have hstep_eq :
            match stepIr norm sys st1, stepIr prog sys st2 with
            | .halt c1 vm1,     .halt c2 vm2     => c1 = c2 ∧ vm1 = vm2
            | .cont st1',       .cont st2'       => st1'.vm = st2'.vm
            | .contFused2 st1', .contFused2 st2' => st1'.vm = st2'.vm
            | _,                _                => False := by
          cases hop : prog.ops[st2.vm.pc]! with
          | none =>
            have hnorm_none : norm.ops[st1.vm.pc]! = none := by rw [hvm, hslot_norm, hop]; rfl
            exact stepIr_same_op_eq sys hver hslots hnone hv1 hv2 hvm (by rw [hnorm_none, hop])
          | some op =>
            have hnorm_some : norm.ops[st1.vm.pc]! = some (rewriteAffineOp (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc) op) := by
              rw [hvm, hslot_norm, hop]; rfl
            cases op with
            | sbpf insn =>
              cases insn with
              | ldx w dst base off =>
                simp only [rewriteAffineOp] at hnorm_some
                cases hlk : lookupAffineBase (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc) base off with
                | none =>
                  simp only [hlk] at hnorm_some
                  exact stepIr_same_op_eq sys hver hslots hnone hv1 hv2 hvm (by rw [hnorm_some, hop])
                | some pair =>
                  rcases pair with ⟨root, off'⟩
                  simp only [hlk] at hnorm_some
                  have hvaddr := lookupAffineBase_vaddr_eq horig_pc hlk
                  cases st1 with | mk vm1 w1 sw1 =>
                  cases st2 with | mk vm2 w2 sw2 =>
                  simp only at hvm hnorm_some hop hvaddr hcu hpc_ge
                  subst hvm
                  have hpc1' : ¬ (vm1.pc ≥ norm.numSlots) := by rw [hslots]; exact hpc_ge
                  simp only [stepIr, hcu, hpc_ge, hpc1', ↓reduceIte, hnorm_some, hop, stepSbpfIr, Insn.slots]
                  have hvaddr' : ({ vm1 with cu := vm1.cu - 1 } : VmState).getReg root + sextInt64 off'.toInt =
                      ({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base + sextInt64 off.toInt := hvaddr
                  rw [hvaddr']
                  cases vm1.mem.load w (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) <;>
                    simp [IrState.setReg]
              | stx w base src off =>
                simp only [rewriteAffineOp] at hnorm_some
                cases hlk : lookupAffineBase (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc) base off with
                | none =>
                  simp only [hlk] at hnorm_some
                  exact stepIr_same_op_eq sys hver hslots hnone hv1 hv2 hvm (by rw [hnorm_some, hop])
                | some pair =>
                  rcases pair with ⟨root, off'⟩
                  simp only [hlk] at hnorm_some
                  have hvaddr := lookupAffineBase_vaddr_eq horig_pc hlk
                  cases st1 with | mk vm1 w1 sw1 =>
                  cases st2 with | mk vm2 w2 sw2 =>
                  simp only at hvm hnorm_some hop hvaddr hcu hpc_ge
                  subst hvm
                  have hpc1' : ¬ (vm1.pc ≥ norm.numSlots) := by rw [hslots]; exact hpc_ge
                  simp only [stepIr, hcu, hpc_ge, hpc1', ↓reduceIte, hnorm_some, hop, stepSbpfIr, Insn.slots]
                  have hvaddr' : ({ vm1 with cu := vm1.cu - 1 } : VmState).getReg root + sextInt64 off'.toInt =
                      ({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base + sextInt64 off.toInt := hvaddr
                  rw [hvaddr']
                  cases vm1.mem.store w (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                      (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg src) <;> simp
              | stImm w base off imm =>
                simp only [rewriteAffineOp] at hnorm_some
                cases hlk : lookupAffineBase (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc) base off with
                | none =>
                  simp only [hlk] at hnorm_some
                  exact stepIr_same_op_eq sys hver hslots hnone hv1 hv2 hvm (by rw [hnorm_some, hop])
                | some pair =>
                  rcases pair with ⟨root, off'⟩
                  simp only [hlk] at hnorm_some
                  have hvaddr := lookupAffineBase_vaddr_eq horig_pc hlk
                  cases st1 with | mk vm1 w1 sw1 =>
                  cases st2 with | mk vm2 w2 sw2 =>
                  simp only at hvm hnorm_some hop hvaddr hcu hpc_ge
                  subst hvm
                  have hpc1' : ¬ (vm1.pc ≥ norm.numSlots) := by rw [hslots]; exact hpc_ge
                  simp only [stepIr, hcu, hpc_ge, hpc1', ↓reduceIte, hnorm_some, hop, stepSbpfIr, Insn.slots]
                  have hvaddr' : ({ vm1 with cu := vm1.cu - 1 } : VmState).getReg root + sextInt64 off'.toInt =
                      ({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base + sextInt64 off.toInt := hvaddr
                  rw [hvaddr']
                  cases vm1.mem.store w (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                      (sext32To64 imm) <;> simp
              | _ =>
                simp only [rewriteAffineOp] at hnorm_some
                exact stepIr_same_op_eq sys hver hslots hnone hv1 hv2 hvm (by rw [hnorm_some, hop])
            | _ =>
              simp only [rewriteAffineOp] at hnorm_some
              exact stepIr_same_op_eq sys hver hslots hnone hv1 hv2 hvm (by rw [hnorm_some, hop])
        -- Now prove `AffineSimInv` preservation on `st2` for `.cont` / `.contFused2`!
        have hpres_st2 :
            (∀ st2', stepIr prog sys st2 = .cont st2' →
              (st2'.vm.pc < prog.ops.size →
                OriginsHold st2'.vm (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2'.vm.pc)) ∧
              (∀ f ∈ st2'.vm.frames, f.returnPc < prog.ops.size → (computeAffineLeaders prog)[f.returnPc]! = true)) ∧
            (∀ st2', stepIr prog sys st2 = .contFused2 st2' →
              (st2'.vm.pc < prog.ops.size →
                OriginsHold st2'.vm (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2'.vm.pc)) ∧
              (∀ f ∈ st2'.vm.frames, f.returnPc < prog.ops.size → (computeAffineLeaders prog)[f.returnPc]! = true)) := by
          have horig1 : OriginsHold { st2.vm with cu := st2.vm.cu - 1 }
              (affineTableAt prog.version prog.ops (computeAffineLeaders prog) st2.vm.pc) := horig_pc
          have hwf1 : RegsWf { st2.vm with cu := st2.vm.cu - 1 } := hwf
          constructor
          · intro st2' hst2
            unfold stepIr at hst2
            simp only [hcu, hpc_ge, ↓reduceIte] at hst2
            cases hop : prog.ops[st2.vm.pc]! with
            | none => simp [hop] at hst2
            | some op =>
              simp only [hop] at hst2
              cases op with
              | sbpf insn =>
                unfold stepSbpfIr at hst2
                cases insn with
                | alu64Imm aop dst imm =>
                  simp only [Insn.slots] at hst2
                  cases hev : evalAlu64 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
                  | none => simp [hev] at hst2
                  | some v =>
                    simp only [hev, IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                    cases aop with
                    | add =>
                      simp only [evalAlu64, Option.some.injEq] at hev; subst hev
                      exact originsHold_transferAddSubImm64 horig1 hwf1 dst imm.toInt
                    | sub =>
                      by_cases hsw : prog.version.swapSubImm = true
                      · simp only [hsw, Bool.not_true]
                        exact originsHold_killOrigin horig1 hwf1 dst v
                      · have hswf : prog.version.swapSubImm = false := Bool.eq_false_iff.mpr hsw
                        simp only [hswf, Bool.not_false, ↓reduceIte]
                        simp only [evalAlu64, hswf, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                          Option.some.injEq] at hev; subst hev
                        have hsubEq : ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) - sext32To64 imm =
                            ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) + sextInt64 (-imm.toInt) := by
                          rw [sextInt64_neg, sext32To64_eq_sextInt64]
                          apply UInt64.eq_of_toBitVec_eq; exact BitVec.sub_eq_add_neg _ _
                        rw [hsubEq]
                        exact originsHold_transferAddSubImm64 horig1 hwf1 dst (-imm.toInt)
                    | _ => exact originsHold_killOrigin horig1 hwf1 dst v
                | alu64Reg aop dst src =>
                  simp only [Insn.slots] at hst2
                  cases hev : evalAlu64 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
                  | none => simp [hev] at hst2
                  | some v =>
                    simp only [hev, IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                    cases aop with
                    | mov =>
                      simp only [evalAlu64, Option.some.injEq] at hev; subst hev
                      exact originsHold_transferMov64 horig1 hwf1 dst src
                    | _ => exact originsHold_killOrigin horig1 hwf1 dst v
                | alu32Imm aop dst imm =>
                  simp only [Insn.slots] at hst2
                  cases hev : evalAlu32 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
                  | none => simp [hev] at hst2
                  | some v =>
                    simp only [hev, IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                    exact originsHold_killOrigin horig1 hwf1 dst v
                | alu32Reg aop dst src =>
                  simp only [Insn.slots] at hst2
                  cases hev : evalAlu32 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
                  | none => simp [hev] at hst2
                  | some v =>
                    simp only [hev, IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                    exact originsHold_killOrigin horig1 hwf1 dst v
                | endian k dst =>
                  simp only [Insn.slots, IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                  simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                  exact originsHold_killOrigin horig1 hwf1 dst _
                | lddw dst imm =>
                  simp only [Insn.slots, IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_leader prog _ (st2.vm.pc + 2) (fun hlt => ?_), hframes⟩
                  have hm : st2.vm.pc + 2 ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                    rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                  exact computeAffineLeaders_target prog st2.vm.pc (st2.vm.pc + 2) hpc_ops hm hlt
                | ldx w dst src off =>
                  simp only [Insn.slots] at hst2
                  split at hst2
                  · cases hst2
                  · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                    exact originsHold_killOrigin horig1 hwf1 dst _
                | stx w dst src off | stImm w dst off imm =>
                  simp only [Insn.slots] at hst2
                  split at hst2
                  · cases hst2
                  · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp]
                    exact horig1
                | ja off =>
                  simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_leader prog _ (jumpTargetPc st2.vm.pc off) (fun hlt => ?_), hframes⟩
                  have hm : jumpTargetPc st2.vm.pc off ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                    rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                  exact computeAffineLeaders_target prog st2.vm.pc (jumpTargetPc st2.vm.pc off) hpc_ops hm hlt
                | jcc64Imm cond dst off imm =>
                  simp only [Insn.slots, IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_leader prog _ _ (fun hlt => ?_), hframes⟩
                  cases htak : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
                  | true =>
                    simp only [htak, ↓reduceIte] at hlt ⊢
                    have hm : jumpTargetPc st2.vm.pc off ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (jumpTargetPc st2.vm.pc off) hpc_ops hm hlt
                  | false =>
                    simp only [htak, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
                    have hm : st2.vm.pc + 1 ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (st2.vm.pc + 1) hpc_ops hm hlt
                | jcc64Reg cond dst src off =>
                  simp only [Insn.slots, IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_leader prog _ _ (fun hlt => ?_), hframes⟩
                  cases htak : evalJcc64 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
                  | true =>
                    simp only [htak, ↓reduceIte] at hlt ⊢
                    have hm : jumpTargetPc st2.vm.pc off ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (jumpTargetPc st2.vm.pc off) hpc_ops hm hlt
                  | false =>
                    simp only [htak, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
                    have hm : st2.vm.pc + 1 ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (st2.vm.pc + 1) hpc_ops hm hlt
                | jcc32Imm cond dst off imm =>
                  simp only [Insn.slots, IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_leader prog _ _ (fun hlt => ?_), hframes⟩
                  cases htak : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
                  | true =>
                    simp only [htak, ↓reduceIte] at hlt ⊢
                    have hm : jumpTargetPc st2.vm.pc off ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (jumpTargetPc st2.vm.pc off) hpc_ops hm hlt
                  | false =>
                    simp only [htak, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
                    have hm : st2.vm.pc + 1 ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (st2.vm.pc + 1) hpc_ops hm hlt
                | jcc32Reg cond dst src off =>
                  simp only [Insn.slots, IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_leader prog _ _ (fun hlt => ?_), hframes⟩
                  cases htak : evalJcc32 cond ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
                  | true =>
                    simp only [htak, ↓reduceIte] at hlt ⊢
                    have hm : jumpTargetPc st2.vm.pc off ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (jumpTargetPc st2.vm.pc off) hpc_ops hm hlt
                  | false =>
                    simp only [htak, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
                    have hm : st2.vm.pc + 1 ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                    exact computeAffineLeaders_target prog st2.vm.pc (st2.vm.pc + 1) hpc_ops hm hlt
                | callImm tgt =>
                  simp only [Insn.slots] at hst2
                  split at hst2
                  · cases hst2
                  · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_leader prog _ tgt (fun hlt => ?_), fun f hf hflt => ?_⟩
                    · have hm : tgt ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                        rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                      exact computeAffineLeaders_target prog st2.vm.pc tgt hpc_ops hm hlt
                    · rcases array_push_mem_frames _ _ f hf with hold | rfl
                      · exact hframes f hold hflt
                      · have hm : st2.vm.pc + 1 ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                          rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                        exact computeAffineLeaders_target prog st2.vm.pc (st2.vm.pc + 1) hpc_ops hm hflt
                | callSyscall hash =>
                  simp only [Insn.slots] at hst2
                  cases hsc : sys hash { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } with
                  | halt _ _ => simp [hsc] at hst2
                  | cont vm' =>
                    simp only [hsc, IrStepOutcome.cont.injEq] at hst2; subst hst2
                    have hwf_sc : RegsWf { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } := hwf
                    obtain ⟨_, hpc_sc, hfr_sc⟩ := hsys hash _ vm' hwf_sc hsc
                    dsimp only [IrState.clearWins]
                    refine ⟨originsHold_at_leader prog vm' vm'.pc (fun hlt => ?_), fun f hf hflt => ?_⟩
                    · rw [hpc_sc] at hlt ⊢
                      have hm : st2.vm.pc + 1 ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                        rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, insnLeaderTargets]
                      exact computeAffineLeaders_target prog st2.vm.pc (st2.vm.pc + 1) hpc_ops hm hlt
                    · rw [hfr_sc] at hf; exact hframes f hf hflt
                | callReg r => exact absurd hop (progHasCallReg_false_slot hno st2.vm.pc r)
                | exit =>
                  simp only at hst2
                  split at hst2
                  · rename_i hpos
                    simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_leader prog _ st2.vm.frames.back!.returnPc (fun hlt => ?_),
                            fun f hf hflt => hframes f (array_pop_mem_frames _ f hf) hflt⟩
                    exact hframes st2.vm.frames.back! (array_back_bang_mem_frames _ hpos) hlt
                  · cases hst2
              | nop cost =>
                simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                simp only [hop, transferOrigins, transferOriginsOp]; exact horig_pc
              | fusedCmpBranch fb _ =>
                simp only at hst2; split at hst2
                · cases hst2
                · split at hst2 <;> cases hst2
              | checkedWindow base minOff span wr body =>
                cases body with
                | load w dst b off =>
                  simp only [stepFastMemOp] at hst2
                  split at hst2
                  · cases hst2
                  · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                    exact originsHold_killOrigin horig1 hwf1 dst _
                | storeReg w b src off | storeImm w b off imm =>
                  simp only [stepFastMemOp] at hst2
                  split at hst2
                  · cases hst2
                  · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                    refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                    simp only [hop, transferOrigins, transferOriginsOp]; exact horig1
              | fastMemLoad w dst base off =>
                simp only [stepFastMemOp] at hst2
                split at hst2
                · cases hst2
                · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                  simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                  exact originsHold_killOrigin horig1 hwf1 dst _
              | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
                simp only [stepFastMemOp] at hst2
                split at hst2
                · cases hst2
                · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                  simp only [hop, transferOrigins, transferOriginsOp]; exact horig1
              | frameBump delta minOff span wr =>
                simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                exact originsHold_killOrigin horig1 hwf1 10 _
              | fastStackLoad w dst off =>
                simp only at hst2
                split at hst2
                · cases hst2
                · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                  simp only [hop, transferOrigins, transferOriginsOp, IrState.setReg]
                  exact originsHold_killOrigin horig1 hwf1 dst _
              | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
                simp only at hst2
                split at hst2
                · cases hst2
                · simp only [IrStepOutcome.cont.injEq] at hst2; subst hst2
                  refine ⟨originsHold_at_next prog _ st2.vm.pc ?_, hframes⟩
                  simp only [hop, transferOrigins, transferOriginsOp]; exact horig1
          · intro st2' hst2
            unfold stepIr at hst2
            simp only [hcu, hpc_ge, ↓reduceIte] at hst2
            cases hop : prog.ops[st2.vm.pc]! with
            | none => simp [hop] at hst2
            | some op =>
              simp only [hop] at hst2
              cases op with
              | fusedCmpBranch fb _ =>
                simp only at hst2
                cases hfb : evalFusedBranch prog.version fb { st2.vm with cu := st2.vm.cu - 1 } with
                | none => simp [hfb] at hst2
                | some tgtPc =>
                  simp only [hfb] at hst2
                  split at hst2
                  · cases hst2
                  · simp only [IrStepOutcome.contFused2.injEq] at hst2; subst hst2
                    have hmem : tgtPc ∈ fusedBranchSuccs fb := by
                      cases fb with
                      | movJcc64Imm _ _ _ _ _ | movJcc64Reg _ _ _ _ _
                      | movJcc32Imm _ _ _ _ _ | movJcc32Reg _ _ _ _ _ =>
                        simp only [evalFusedBranch, Option.some.injEq] at hfb; subst hfb
                        simp only [fusedBranchSuccs]; split <;> simp
                      | aluImmJcc64Imm _ _ _ _ _ _ _ | aluRegJcc64Imm _ _ _ _ _ _ _
                      | aluImmJcc64Reg _ _ _ _ _ _ _ | aluRegJcc64Reg _ _ _ _ _ _ _ =>
                        simp only [evalFusedBranch] at hfb
                        split at hfb
                        · cases hfb
                        · simp only [Option.some.injEq] at hfb; subst hfb
                          simp only [fusedBranchSuccs]; split <;> simp
                    refine ⟨originsHold_at_leader prog _ tgtPc (fun hlt => ?_), hframes⟩
                    have hm : tgtPc ∈ opLeaderTargets st2.vm.pc prog.ops[st2.vm.pc]! := by
                      rw [hop]; simp [opLeaderTargets, irOpLeaderTargets, hmem]
                    exact computeAffineLeaders_target prog st2.vm.pc tgtPc hpc_ops hm hlt
              | sbpf insn =>
                unfold stepSbpfIr at hst2
                cases insn <;> simp only at hst2
                all_goals try cases hst2
                all_goals try (split at hst2 <;> cases hst2)
                · exact absurd hop (progHasCallReg_false_slot hno st2.vm.pc _)
              | checkedWindow _ _ _ _ body =>
                cases body <;> simp only [stepFastMemOp] at hst2 <;> (split at hst2 <;> cases hst2)
              | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ =>
                simp only [stepFastMemOp] at hst2; split at hst2 <;> cases hst2
              | fastStackLoad _ _ _ | fastStackStoreReg _ _ _ | fastStackStoreImm _ _ _ =>
                simp only at hst2; split at hst2 <;> cases hst2
              | nop _ | frameBump _ _ _ _ => cases hst2
        -- Combine `hstep_eq` + `hpres_st2` + validity/RegsWf preservation
        cases h1 : stepIr norm sys st1 with
        | halt c1 vm1 =>
          cases h2 : stepIr prog sys st2 with
          | halt c2 vm2 => simpa [h1, h2] using hstep_eq
          | cont _ | contFused2 _ => simp [h1, h2] at hstep_eq
        | cont st1' =>
          cases h2 : stepIr prog sys st2 with
          | cont st2' =>
            simp only [h1, h2] at hstep_eq
            obtain ⟨ho', hfr'⟩ := hpres_st2.1 st2' h2
            exact ⟨(stepIr_preserves_valid norm sys hv1).1 h1,
                   (stepIr_preserves_valid prog sys hv2).1 h2,
                   hstep_eq,
                   (stepIr_preserves_regsWf prog hsys.toSyscallWf hwf).1 h2,
                   ho', hfr'⟩
          | halt _ _ | contFused2 _ => simp [h1, h2] at hstep_eq
        | contFused2 st1' =>
          cases h2 : stepIr prog sys st2 with
          | contFused2 st2' =>
            simp only [h1, h2] at hstep_eq
            obtain ⟨ho', hfr'⟩ := hpres_st2.2 st2' h2
            exact ⟨(stepIr_preserves_valid norm sys hv1).2 h1,
                   (stepIr_preserves_valid prog sys hv2).2 h2,
                   hstep_eq,
                   (stepIr_preserves_regsWf prog hsys.toSyscallWf hwf).2 h2,
                   ho', hfr'⟩
          | halt _ _ | cont _ => simp [h1, h2] at hstep_eq
      · -- `st2.vm.pc ≥ prog.ops.size`: both `ops[pc]! = none`, halting `.invalidCallTarget`
        have hnsz : norm.ops.size = prog.ops.size := by rw [hnorm_eq]; exact hloop.1
        have h1 : norm.ops[st1.vm.pc]! = none := by
          rw [hvm, getElem!_neg norm.ops st2.vm.pc (by omega)]; rfl
        have h2 : prog.ops[st2.vm.pc]! = none := getElem!_neg prog.ops st2.vm.pc hpc_ops
        have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
        have hpc1 : ¬ (st1.vm.pc ≥ norm.numSlots) := by rw [hvm, hslots]; exact hpc_ge
        unfold stepIr
        simp only [hcu, hcu1, hpc_ge, hpc1, ↓reduceIte, h1, h2]
        simp [hvm]

private theorem runIrState_affine_eq (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (hno : progHasCallReg prog = false) :
    ∀ (bound fuel : Nat) (st1 st2 : IrState),
      fuel ≤ bound → AffineSimInv prog st1 st2 →
      runIrState (normalizeAffineMemOrigins prog) sys fuel st1 = runIrState prog sys fuel st2
  | 0, fuel, st1, st2, hle, hinv => by
    have h0 : fuel = 0 := by omega
    subst h0; simp [runIrState, hinv.2.2.1]
  | b + 1, fuel, st1, st2, hle, hinv => by
    cases fuel with
    | zero => simp [runIrState, hinv.2.2.1]
    | succ n =>
      simp only [runIrState]
      have hstep := step_affine_sim prog hsys hno hinv
      cases h1 : stepIr (normalizeAffineMemOrigins prog) sys st1 with
      | halt c1 vm1 =>
        cases h2 : stepIr prog sys st2 with
        | halt c2 vm2 =>
          simp only [h1, h2] at hstep; rcases hstep with ⟨rfl, rfl⟩; rfl
        | cont _ | contFused2 _ => simp [h1, h2] at hstep
      | cont st1' =>
        cases h2 : stepIr prog sys st2 with
        | cont st2' =>
          simp only [h1, h2] at hstep
          exact runIrState_affine_eq prog hsys hno b n st1' st2' (by omega) hstep
        | halt _ _ | contFused2 _ => simp [h1, h2] at hstep
      | contFused2 st1' =>
        cases h2 : stepIr prog sys st2 with
        | contFused2 st2' =>
          simp only [h1, h2] at hstep
          cases n with
          | zero => simp [hinv.2.2.1]
          | succ m =>
            exact runIrState_affine_eq prog hsys hno b m st1' st2' (by omega) hstep
        | halt _ _ | cont _ => simp [h1, h2] at hstep

/-- **General Entry-Leader Soundness Theorem (`normalizeAffineMemOrigins_sound_at`):**
    For ALL IR programs `prog`, ALL PC-preserving syscall handlers `sys`, ALL fuel `fuel`,
    and ALL states `st` starting at a leader with leader-returning call frames,
    `normalizeAffineMemOrigins prog` executes 100% identically (`=`) to `prog`! -/
theorem normalizeAffineMemOrigins_sound_at (prog : IrProg) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hstart : st.pc < prog.ops.size → (computeAffineLeaders prog)[st.pc]! = true)
    (hfr : ∀ f ∈ st.frames, f.returnPc < prog.ops.size →
      (computeAffineLeaders prog)[f.returnPc]! = true) :
    runIrFuel (normalizeAffineMemOrigins prog) sys fuel st = runIrFuel prog sys fuel st := by
  by_cases hcall : progHasCallReg prog = true
  · simp [normalizeAffineMemOrigins, hcall]
  · have hno : progHasCallReg prog = false := Bool.eq_false_iff.mpr hcall
    apply runIrState_affine_eq prog hsys hno fuel fuel { vm := st } { vm := st } (Nat.le_refl _)
    refine ⟨irStateValid_init st, irStateValid_init st, rfl, hwf, ?_, hfr⟩
    intro hlt
    rw [affineTableAt_leader prog.version prog.ops (computeAffineLeaders prog) st.pc (hstart hlt)]
    exact originsHold_init st

/-- **Universal Pass Soundness Theorem (`normalizeAffineMemOrigins_sound`):**
    For ALL IR programs `prog`, ALL PC-preserving syscall handlers `sys`, ALL fuel `fuel`,
    and ALL well-formed initial VM states `st` starting at `prog.entryPc` with empty call stack
    `st.frames = #[]`, `normalizeAffineMemOrigins prog` executes bit-for-bit identically (`=`)
    to `prog` — with ZERO pointer-no-wrap hypotheses! -/
theorem normalizeAffineMemOrigins_sound (prog : IrProg) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    runIrFuel (normalizeAffineMemOrigins prog) sys fuel st = runIrFuel prog sys fuel st := by
  apply normalizeAffineMemOrigins_sound_at prog hsys fuel st hwf
  · intro hlt; rw [hentry]; exact computeAffineLeaders_entry prog (by rw [← hentry]; exact hlt)
  · intro f hf; rw [hframes] at hf; simp at hf

/-- **Composed Pre-Pass + Coalesced Windowed RCE Theorem (`affineThenWindowedRce_sound`):**
    Running `normalizeAffineMemOrigins` right before `windowedRce` preserves exact bit-for-bit
    execution semantics (`=`) while coalescing all derived-pointer memory accesses under a
    single `checkedWindow`! -/
theorem affineThenWindowedRce_sound (prog : IrProg) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    runIrFuel (windowedRce (normalizeAffineMemOrigins prog)) sys fuel st =
      runIrFuel prog sys fuel st := by
  rw [windowedRce_sound, normalizeAffineMemOrigins_sound prog hsys fuel st hwf hentry hframes]

end AffineOriginRce

/-! ## Section 2: Universal 128-Bit Carry & Borrow Arithmetic Algebra (`0 bv_decide`) -/

section U128Arithmetic

/-- Exact unsigned carry-out equivalence: `(lo + s_lo) < lo` iff `lo.toNat + s_lo.toNat ≥ 2^64`. -/
theorem u64_add_lt_left_iff (lo s_lo : UInt64) :
    (lo + s_lo < lo) ↔ 2 ^ 64 ≤ lo.toNat + s_lo.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hslo : s_lo.toNat < 2 ^ 64 := s_lo.toBitVec.isLt
  by_cases h : lo.toNat + s_lo.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hm : (lo.toNat + s_lo.toNat) % 2 ^ 64 = lo.toNat + s_lo.toNat - 2 ^ 64 := by
      let r := lo.toNat + s_lo.toNat - 2 ^ 64
      have h1 : lo.toNat + s_lo.toNat = r + 2 ^ 64 := by omega
      have h2 : (r + 2 ^ 64) % 2 ^ 64 = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      exact (Nat.add_sub_cancel r (2 ^ 64)).symm
    rw [hm]; omega

/-- Symmetric carry-out equivalence: `(lo + s_lo) < s_lo` iff `lo.toNat + s_lo.toNat ≥ 2^64`. -/
theorem u64_add_lt_right_iff (lo s_lo : UInt64) :
    (lo + s_lo < s_lo) ↔ 2 ^ 64 ≤ lo.toNat + s_lo.toNat := by
  rw [UInt64.add_comm, u64_add_lt_left_iff, Nat.add_comm]

/-- Both carry predicates `(lo + s_lo) < lo` and `(lo + s_lo) < s_lo` are identical! -/
theorem u64_add_lt_left_iff_right (lo s_lo : UInt64) :
    (lo + s_lo < lo) ↔ (lo + s_lo < s_lo) :=
  (u64_add_lt_left_iff lo s_lo).trans (u64_add_lt_right_iff lo s_lo).symm

/-- sBPF branch condition `evalJcc64 .ge (lo + s_lo) s_lo` is `false` iff unsigned carry = 1! -/
theorem evalJcc64_ge_add_eq_not_carry (lo s_lo : UInt64) :
    evalJcc64 .ge (lo + s_lo) s_lo = !decide (2 ^ 64 ≤ lo.toNat + s_lo.toNat) := by
  simp only [evalJcc64]
  have hiff := u64_add_lt_right_iff lo s_lo
  by_cases h : 2 ^ 64 ≤ lo.toNat + s_lo.toNat
  · have hlt : lo + s_lo < s_lo := hiff.mpr h
    have hnge : ¬ (lo + s_lo ≥ s_lo) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]
      have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    simp [h, hnge]
  · have hnlt : ¬ (lo + s_lo < s_lo) := fun hlt => h (hiff.mp hlt)
    have hge : lo + s_lo ≥ s_lo := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]
      rw [UInt64.lt_iff_toNat_lt] at hnlt; omega
    simp [h, hge]

/-- sBPF branch condition `evalJcc64 .ge lo s_lo` is `false` iff unsigned borrow = 1 (`lo < s_lo`)! -/
theorem evalJcc64_ge_eq_not_borrow (lo s_lo : UInt64) :
    evalJcc64 .ge lo s_lo = !decide (lo.toNat < s_lo.toNat) := by
  simp only [evalJcc64]
  by_cases h : lo.toNat < s_lo.toNat
  · have hnge : ¬ (lo ≥ s_lo) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; omega
    simp [h, hnge]
  · have hge : lo ≥ s_lo := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; omega
    simp [h, hge]

/-- Pure-kernel helper: `a <<< k ||| b = a * 2^k + b` whenever `b < 2^k`. -/
theorem nat_shiftLeft_or_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      have hk : k - i = (k - i - 1) + 1 := by omega
      conv => lhs; rw [hk, Nat.pow_succ, Nat.mul_comm]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a * (2 * 2 ^ (k - i - 1)) + b / 2 ^ i := by
      rw [hpow, hpow2, ← Nat.mul_assoc, Nat.mul_right_comm a (2 ^ i), Nat.mul_comm _ (2 ^ i),
          Nat.mul_add_div (Nat.two_pow_pos i)]
    rw [hdiv]
    have hmod : (a * (2 * 2 ^ (k - i - 1)) + b / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
      rw [show a * (2 * 2 ^ (k - i - 1)) = 2 * (a * 2 ^ (k - i - 1)) by
            rw [Nat.mul_left_comm], Nat.mul_add_mod]
    rw [hmod]
  · have hge : k ≤ i := by omega
    have hb0 : b.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.div_eq_of_lt hlt]; rfl
    simp only [hge, decide_true, Bool.true_and, hb0, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ k),
        Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero]

/-- Concatenation of two 64-bit values `hi ++ lo` has exact `toNat = lo + 2^64 * hi`. -/
theorem bv128_append_toNat (hi lo : UInt64) :
    (hi.toBitVec ++ lo.toBitVec).toNat = lo.toNat + 2 ^ 64 * hi.toNat := by
  rw [BitVec.toNat_append, nat_shiftLeft_or_eq_add lo.toBitVec.isLt]
  change hi.toNat * 2 ^ 64 + lo.toNat = lo.toNat + 2 ^ 64 * hi.toNat
  rw [Nat.mul_comm, Nat.add_comm]

/-- **Universal 128-Bit Carry-Chain Addition Identity (`u128_branch_carry_eq_adc`):**
    The 2-limb carry-emulated result `((lo + s_lo) mod 2^64, (hi + s_hi + carry) mod 2^64)`
    equals exact 128-bit unsigned addition `(lo + 2^64 * hi + s_lo + 2^64 * s_hi) mod 2^128`! -/
theorem u128_branch_carry_eq_adc (lo hi s_lo s_hi : UInt64) :
    ((lo.toNat + s_lo.toNat) % 2 ^ 64) +
      2 ^ 64 * ((hi.toNat + s_hi.toNat + (if (lo + s_lo) < lo then 1 else 0)) % 2 ^ 64) =
    (lo.toNat + 2 ^ 64 * hi.toNat + (s_lo.toNat + 2 ^ 64 * s_hi.toNat)) % 2 ^ 128 := by
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
  have hslo : s_lo.toNat < 2 ^ 64 := s_lo.toBitVec.isLt
  have hshi : s_hi.toNat < 2 ^ 64 := s_hi.toBitVec.isLt
  have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  have hiff := u64_add_lt_left_iff lo s_lo
  have hmod_pair : ∀ (x y : Nat), x < 2 ^ 64 → y < 2 * 2 ^ 64 →
      x + 2 ^ 64 * (y % 2 ^ 64) = (x + 2 ^ 64 * y) % (2 ^ 64 * 2 ^ 64) := by
    intro x y hx hy
    by_cases hlt : y < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt]
      have h1 : y ≤ 2 ^ 64 - 1 := by omega
      have h2 := Nat.mul_le_mul_left (2 ^ 64) h1
      have h3 : 2 ^ 64 + 2 ^ 64 * (2 ^ 64 - 1) = 2 ^ 64 * 2 ^ 64 := by decide
      omega
    · let r := y - 2 ^ 64
      have hy_eq : y = r + 2 ^ 64 := by omega
      have hr_lt : r < 2 ^ 64 := by omega
      rw [hy_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt, Nat.mul_add, ← Nat.add_assoc,
          Nat.add_mod_right, Nat.mod_eq_of_lt]
      have h1 : r ≤ 2 ^ 64 - 1 := by omega
      have h2 := Nat.mul_le_mul_left (2 ^ 64) h1
      have h3 : 2 ^ 64 + 2 ^ 64 * (2 ^ 64 - 1) = 2 ^ 64 * 2 ^ 64 := by decide
      omega
  by_cases hc : lo + s_lo < lo
  · have hge : 2 ^ 64 ≤ lo.toNat + s_lo.toNat := hiff.mp hc
    simp only [hc, ↓reduceIte]
    let rlo := lo.toNat + s_lo.toNat - 2 ^ 64
    have hlo_eq : lo.toNat + s_lo.toNat = rlo + 2 ^ 64 := by omega
    have hlo_mod : (lo.toNat + s_lo.toNat) % 2 ^ 64 = rlo := by
      rw [hlo_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hlo_mod, h128]
    have hsum : lo.toNat + 2 ^ 64 * hi.toNat + (s_lo.toNat + 2 ^ 64 * s_hi.toNat) =
        rlo + 2 ^ 64 * (hi.toNat + s_hi.toNat + 1) := by omega
    rw [hsum]
    exact hmod_pair rlo (hi.toNat + s_hi.toNat + 1) (by omega) (by omega)
  · have hlt : lo.toNat + s_lo.toNat < 2 ^ 64 := by
      have : ¬ (2 ^ 64 ≤ lo.toNat + s_lo.toNat) := fun h => hc (hiff.mpr h)
      omega
    simp only [hc, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt hlt, h128]
    have hsum : lo.toNat + 2 ^ 64 * hi.toNat + (s_lo.toNat + 2 ^ 64 * s_hi.toNat) =
        (lo.toNat + s_lo.toNat) + 2 ^ 64 * (hi.toNat + s_hi.toNat) := by omega
    rw [hsum]
    exact hmod_pair (lo.toNat + s_lo.toNat) (hi.toNat + s_hi.toNat) hlt (by omega)

/-- **Universal 128-Bit BitVec Addition Identity (`u128_branch_carry_bv128`):**
    Concatenating `(hi', lo')` from carry-chain addition equals exact 128-bit `BitVec.add`. -/
theorem u128_branch_carry_bv128 (lo hi s_lo s_hi : UInt64) :
    let lo' : UInt64 := lo + s_lo
    let c   : UInt64 := if lo' < lo then 1 else 0
    let hi' : UInt64 := hi + s_hi + c
    (hi'.toBitVec ++ lo'.toBitVec) =
      (hi.toBitVec ++ lo.toBitVec) + (s_hi.toBitVec ++ s_lo.toBitVec) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv128_append_toNat, bv128_append_toNat, bv128_append_toNat]
  change (lo + s_lo).toNat + 2 ^ 64 * (hi + s_hi + if lo + s_lo < lo then 1 else 0).toNat =
      (lo.toNat + 2 ^ 64 * hi.toNat + (s_lo.toNat + 2 ^ 64 * s_hi.toNat)) % 2 ^ 128
  rw [← u128_branch_carry_eq_adc lo hi s_lo s_hi]
  have hlo' : (lo + s_lo).toNat = (lo.toNat + s_lo.toNat) % 2 ^ 64 := UInt64.toNat_add lo s_lo
  have hhi' : (hi + s_hi + (if lo + s_lo < lo then (1 : UInt64) else 0)).toNat =
      (hi.toNat + s_hi.toNat + (if lo + s_lo < lo then 1 else 0)) % 2 ^ 64 := by
    by_cases h : lo + s_lo < lo
    · simp only [h, ↓reduceIte, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
                 Nat.mod_add_mod]
    · simp only [h, ↓reduceIte, UInt64.toNat_add, show (0 : UInt64).toNat = 0 from rfl,
                 Nat.add_zero, Nat.mod_mod]
  rw [hlo', hhi']

/-- **Universal 128-Bit Borrow-Chain Subtraction Identity (`u128_branch_borrow_eq_sbc`):**
    The 2-limb borrow-emulated result `(lo - s_lo, hi - s_hi - borrow)` equals exact
    128-bit unsigned modular subtraction `(a - b) mod 2^128`! -/
theorem u128_branch_borrow_eq_sbc (lo hi s_lo s_hi : UInt64) :
    (lo - s_lo).toNat +
      2 ^ 64 * (hi - s_hi - (if lo < s_lo then (1 : UInt64) else 0)).toNat =
    (lo.toNat + 2 ^ 64 * hi.toNat + (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat))) % 2 ^ 128 := by
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
  have hslo : s_lo.toNat < 2 ^ 64 := s_lo.toBitVec.isLt
  have hshi : s_hi.toNat < 2 ^ 64 := s_hi.toBitVec.isLt
  have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  have hsub_u64 : ∀ (x y : UInt64),
      (x - y).toNat = if y.toNat ≤ x.toNat then x.toNat - y.toNat else 2 ^ 64 + x.toNat - y.toNat := by
    intro x y
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
    rw [UInt64.toNat_sub]
    split
    · let r := x.toNat - y.toNat
      have h1 : 2 ^ 64 - y.toNat + x.toNat = r + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h1 : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 + x.toNat - y.toNat := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hsub_one : ∀ (z : UInt64),
      (z - 1).toNat = if 1 ≤ z.toNat then z.toNat - 1 else 2 ^ 64 - 1 := by
    intro z
    rw [hsub_u64 z 1]
    change (if 1 ≤ z.toNat then z.toNat - 1 else 2 ^ 64 + z.toNat - 1) =
           (if 1 ≤ z.toNat then z.toNat - 1 else 2 ^ 64 - 1)
    split
    · rfl
    · omega
  have hbound_pair : ∀ (x y : Nat), x < 2 ^ 64 → y < 2 ^ 64 → x + 2 ^ 64 * y < 2 ^ 128 := by
    intro x y hx hy
    rw [h128]
    have h1 : y ≤ 2 ^ 64 - 1 := by omega
    have h2 := Nat.mul_le_mul_left (2 ^ 64) h1
    have h3 : 2 ^ 64 + 2 ^ 64 * (2 ^ 64 - 1) = 2 ^ 64 * 2 ^ 64 := by decide
    omega
  have hslo_bound : s_lo.toNat + 2 ^ 64 * s_hi.toNat < 2 ^ 128 :=
    hbound_pair s_lo.toNat s_hi.toNat hslo hshi
  by_cases hb : lo < s_lo
  · have hlt : lo.toNat < s_lo.toNat := UInt64.lt_iff_toNat_lt.mp hb
    simp only [hb, ↓reduceIte]
    have hlo_sub : (lo - s_lo).toNat = 2 ^ 64 + lo.toNat - s_lo.toNat := by
      rw [hsub_u64]; simp [show ¬ (s_lo.toNat ≤ lo.toNat) by omega]
    rw [hlo_sub, hsub_one, hsub_u64 hi s_hi]
    by_cases hhi_gt : s_hi.toNat < hi.toNat
    · have hle : s_hi.toNat ≤ hi.toNat := by omega
      have hge1 : 1 ≤ hi.toNat - s_hi.toNat := by omega
      simp only [hle, hge1, ↓reduceIte]
      have hrew : lo.toNat + 2 ^ 64 * hi.toNat + (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat)) =
          ((2 ^ 64 + lo.toNat - s_lo.toNat) + 2 ^ 64 * (hi.toNat - s_hi.toNat - 1)) + 2 ^ 128 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one]; omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (hbound_pair _ _ (by omega) (by omega))]
    · by_cases hhi_eq : s_hi.toNat = hi.toNat
      · simp only [show s_hi.toNat ≤ hi.toNat by omega, ↓reduceIte,
                   show hi.toNat - s_hi.toNat = 0 by omega, show ¬ (1 ≤ 0) by omega]
        have hrew : lo.toNat + 2 ^ 64 * hi.toNat + (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat)) =
            (2 ^ 64 + lo.toNat - s_lo.toNat) + 2 ^ 64 * (2 ^ 64 - 1) := by
          rw [hhi_eq, Nat.mul_sub_left_distrib, Nat.mul_one, ← h128]; omega
        rw [hrew, Nat.mod_eq_of_lt (hbound_pair _ _ (by omega) (by omega))]
      · have hnle : ¬ (s_hi.toNat ≤ hi.toNat) := by omega
        have hge1 : 1 ≤ 2 ^ 64 + hi.toNat - s_hi.toNat := by omega
        simp only [hnle, hge1, ↓reduceIte]
        have hrew : lo.toNat + 2 ^ 64 * hi.toNat + (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat)) =
            (2 ^ 64 + lo.toNat - s_lo.toNat) + 2 ^ 64 * (2 ^ 64 + hi.toNat - s_hi.toNat - 1) := by
          have h1 : 2 ^ 64 * (2 ^ 64 + hi.toNat - s_hi.toNat - 1) =
              2 ^ 128 + 2 ^ 64 * hi.toNat - 2 ^ 64 * s_hi.toNat - 2 ^ 64 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one, ← h128]
          rw [h1]; omega
        rw [hrew, Nat.mod_eq_of_lt (hbound_pair _ _ (by omega) (by omega))]
  · have hge : s_lo.toNat ≤ lo.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hb; omega
    simp only [hb, ↓reduceIte, show ∀ z : UInt64, z - 0 = z by intro z; apply UInt64.eq_of_toBitVec_eq; simp]
    have hlo_sub : (lo - s_lo).toNat = lo.toNat - s_lo.toNat := by
      rw [hsub_u64]; simp [hge]
    rw [hlo_sub, hsub_u64 hi s_hi]
    by_cases hhi_le : s_hi.toNat ≤ hi.toNat
    · simp only [hhi_le, ↓reduceIte]
      have hrew : lo.toNat + 2 ^ 64 * hi.toNat + (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat)) =
          ((lo.toNat - s_lo.toNat) + 2 ^ 64 * (hi.toNat - s_hi.toNat)) + 2 ^ 128 := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (hbound_pair _ _ (by omega) (by omega))]
    · simp only [hhi_le, ↓reduceIte]
      have hrew : lo.toNat + 2 ^ 64 * hi.toNat + (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat)) =
          (lo.toNat - s_lo.toNat) + 2 ^ 64 * (2 ^ 64 + hi.toNat - s_hi.toNat) := by
        have h1 : 2 ^ 64 * (2 ^ 64 + hi.toNat - s_hi.toNat) =
            2 ^ 128 + 2 ^ 64 * hi.toNat - 2 ^ 64 * s_hi.toNat := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← h128]
        rw [h1]; omega
      rw [hrew, Nat.mod_eq_of_lt (hbound_pair _ _ (by omega) (by omega))]

/-- **Universal 128-Bit BitVec Subtraction Identity (`u128_branch_borrow_bv128`):**
    Concatenating `(hi', lo')` from borrow-chain subtraction equals exact 128-bit `BitVec.sub`. -/
theorem u128_branch_borrow_bv128 (lo hi s_lo s_hi : UInt64) :
    let lo' : UInt64 := lo - s_lo
    let b   : UInt64 := if lo < s_lo then 1 else 0
    let hi' : UInt64 := hi - s_hi - b
    (hi'.toBitVec ++ lo'.toBitVec) =
      (hi.toBitVec ++ lo.toBitVec) - (s_hi.toBitVec ++ s_lo.toBitVec) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv128_append_toNat, bv128_append_toNat, bv128_append_toNat]
  change (lo - s_lo).toNat + 2 ^ 64 * (hi - s_hi - if lo < s_lo then 1 else 0).toNat =
      (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat) + (lo.toNat + 2 ^ 64 * hi.toNat)) % 2 ^ 128
  rw [Nat.add_comm (2 ^ 128 - (s_lo.toNat + 2 ^ 64 * s_hi.toNat))]
  exact u128_branch_borrow_eq_sbc lo hi s_lo s_hi

end U128Arithmetic

/-! ## Section 3: 1-Pass Verified `u128` Branch-Emulated Carry-Chain Recovery (`u128CarryPass`) -/

section U128CarryPass

/-- Exact 4-instruction sBPF carry-chain pattern shape (recording exact mid-idiom
    `outOfCompute` / short-fuel PCs as well as exact `3 + carry/borrow` CU cost). -/
inductive U128CarryShape where
  /-- `add64 lo, s_lo; jge lo, s_lo, +1; add64 hi, 1; add64 hi, s_hi` (`3 + carry` CU). -/
  | addCarryBeforeHi
  /-- `add64 lo, s_lo; add64 hi, s_hi; jge lo, s_lo, +1; add64 hi, 1` (`3 + carry` CU). -/
  | addHiBeforeCarry
  /-- `jge lo, s_lo, +1; sub/add(-1) hi, 1; sub64 lo, s_lo; sub64 hi, s_hi` (`3 + borrow` CU). -/
  | subTestFirst
  /-- `sub64 hi, s_hi; jge lo, s_lo, +1; sub/add(-1) hi, 1; sub64 lo, s_lo` (`3 + borrow` CU). -/
  | subHiFirst
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Hardware-realizable 128-bit carry-chain operation (`ADDS+ADC` / `SUBS+SBC` on ARMv8-A,
    `ADD+ADC` / `SUB+SBB` on x86-64) with exact data-dependent `3 + carry/borrow` CU metering. -/
inductive U128CarryOp where
  | u128AddReg (lo hi s_lo s_hi : Reg) (shape : U128CarryShape)
  | u128SubReg (lo hi s_lo s_hi : Reg) (shape : U128CarryShape)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Slot-preserving IR extended with recovered branchless `u128` carry-chain superinstructions. -/
inductive CarryIrOp where
  | base      (op : IrOp)
  | u128Carry (cop : U128CarryOp)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Slot-preserving carry-chain optimized program. -/
structure CarryProg where
  version  : Version
  entryPc  : Nat
  numSlots : Nat
  ops      : Array (Option CarryIrOp)
  isLeader : Array Bool
  deriving Repr, Inhabited

/-- Multi-step execution outcome for `CarryProg` supporting exact fuel & data-dependent CU bounds. -/
inductive CarryStepOutcome where
  | halt      (code : ExitCode) (vm : VmState)
  | haltAfter (preSteps : Nat) (code : ExitCode) (vmHalt : VmState) (shortVm : Nat → VmState)
  | cont      (extraSteps : Nat) (st : IrState) (shortVm : Nat → VmState)
  deriving Inhabited

/-- Lift an `IrStepOutcome` into `CarryStepOutcome`. -/
@[inline] def ofIrOutcomeCarry (st : IrState) : IrStepOutcome → CarryStepOutcome
  | .halt c vm      => .halt c vm
  | .cont st'       => .cont 0 st' (fun _ => st.vm)
  | .contFused2 st' => .cont 1 st' (fun _ => { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 })

/-- Execute a base `IrOp` inside `CarryProg` (identical to `stepIr`, including `callReg`). -/
def stepCarryBaseOp (prog : CarryProg) (sys : SyscallHandler) (op : IrOp) (st : IrState) :
    CarryStepOutcome :=
  let nextPc := st.vm.pc + 1
  match op with
  | .sbpf (.callReg r) =>
    let vm := { st.vm with cu := st.vm.cu - 1 }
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
          .cont 0 (IrState.clearWins vm') (fun _ => st.vm)
  | .sbpf insn =>
    let dummy : IrProg := ⟨prog.version, prog.entryPc, prog.numSlots, #[], #[]⟩
    ofIrOutcomeCarry st (stepSbpfIr dummy sys insn st)
  | .nop cost =>
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost, pc := nextPc }
    .cont 0 { st with vm := vm' } (fun _ => st.vm)
  | .fusedCmpBranch fb _ =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match evalFusedBranch prog.version fb vm1 with
    | none => .halt .divByZeroOrOverflow vm1
    | some tgtPc =>
      if vm1.cu ≤ 0 then
        .halt .outOfCompute { vm1 with pc := nextPc }
      else
        let vm2 := { vm1 with cu := vm1.cu - 1, pc := tgtPc }
        .cont 1 (IrState.clearWins vm2) (fun _ => { st.vm with cu := st.vm.cu - 1, pc := nextPc })
  | .checkedWindow base minOff span writable body =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    let win' := checkWindow vm1.mem base (vm1.getReg base) minOff span writable
    ofIrOutcomeCarry st (stepFastMemOp body { st with vm := vm1, win := win' } nextPc)
  | .fastMemLoad w dst base off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ofIrOutcomeCarry st (stepFastMemOp (.load w dst base off) { st with vm := vm1 } nextPc)
  | .fastMemStoreReg w base src off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ofIrOutcomeCarry st (stepFastMemOp (.storeReg w base src off) { st with vm := vm1 } nextPc)
  | .fastMemStoreImm w base off imm =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ofIrOutcomeCarry st (stepFastMemOp (.storeImm w base off imm) { st with vm := vm1 } nextPc)
  | .frameBump delta minOff span writable =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    let newR10 := vm1.getReg 10 + sext32To64 delta
    let st1 := ({ st with vm := vm1 }).setReg 10 newR10 nextPc
    let sw' := checkStackWindow st1.vm.mem (st1.vm.getReg 10) minOff span writable
    .cont 0 { st1 with stackWin := sw' } (fun _ => st.vm)
  | .fastStackLoad w dst off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match execFastStackLoad vm1 st.stackWin w off with
    | none => .halt .accessViolation vm1
    | some v => .cont 0 ({ st with vm := vm1 }.setReg dst v nextPc) (fun _ => st.vm)
  | .fastStackStoreReg w src off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match execFastStackStore vm1 st.stackWin w off (vm1.getReg src) with
    | none => .halt .accessViolation vm1
    | some mem' => .cont 0 { st with vm := { vm1 with mem := mem', pc := nextPc } } (fun _ => st.vm)
  | .fastStackStoreImm w off imm =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match execFastStackStore vm1 st.stackWin w off (sext32To64 imm) with
    | none => .halt .accessViolation vm1
    | some mem' => .cont 0 { st with vm := { vm1 with mem := mem', pc := nextPc } } (fun _ => st.vm)

/-- Execute a branchless `U128CarryOp` with exact data-dependent Solana consensus CU metering
    (`cost = 3 + carry` for `u128AddReg`, `cost = 3 + borrow` for `u128SubReg`) and exact
    mid-idiom `outOfCompute` / short-fuel PC preservation! -/
def stepU128CarryOp (cop : U128CarryOp) (st : IrState) : CarryStepOutcome :=
  let pc := st.vm.pc
  match cop with
  | .u128AddReg lo hi s_lo s_hi shape =>
    let lo0 := st.vm.getReg lo
    let slo := st.vm.getReg s_lo
    let hi0 := st.vm.getReg hi
    let shi := st.vm.getReg s_hi
    let lo' := lo0 + slo
    let carry : Bool := decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
    let hi' := hi0 + shi + (if carry then (1 : UInt64) else 0)
    let cost : Nat := if carry then 4 else 3
    let shortPc : Nat → Nat := fun j =>
      match shape with
      | .addCarryBeforeHi =>
        if j == 1 then pc + 1
        else if j == 2 then (if carry then pc + 2 else pc + 3)
        else pc + 3
      | _ => pc + j
    let shortVm : Nat → VmState := fun j =>
      { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := shortPc j }
    if st.vm.cu.toInt < (cost : Int) then
      let done := st.vm.cu.toInt.toNat
      .haltAfter done .outOfCompute (shortVm done) shortVm
    else
      let vm' := { (st.vm.setReg lo lo').setReg hi hi' with
                   cu := st.vm.cu - Int64.ofInt cost, pc := pc + 4 }
      .cont (cost - 1) (IrState.clearWins vm') shortVm
  | .u128SubReg lo hi s_lo s_hi shape =>
    let lo0 := st.vm.getReg lo
    let slo := st.vm.getReg s_lo
    let hi0 := st.vm.getReg hi
    let shi := st.vm.getReg s_hi
    let lo' := lo0 - slo
    let borrow : Bool := decide (lo0.toNat < slo.toNat)
    let hi' := hi0 - shi - (if borrow then (1 : UInt64) else 0)
    let cost : Nat := if borrow then 4 else 3
    let shortPc : Nat → Nat := fun j =>
      match shape with
      | .subTestFirst =>
        if j == 1 then (if borrow then pc + 1 else pc + 2)
        else if j == 2 then (if borrow then pc + 2 else pc + 3)
        else pc + 3
      | _ =>
        if j == 1 then pc + 1
        else if j == 2 then (if borrow then pc + 2 else pc + 3)
        else pc + 3
    let shortVm : Nat → VmState := fun j =>
      { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := shortPc j }
    if st.vm.cu.toInt < (cost : Int) then
      let done := st.vm.cu.toInt.toNat
      .haltAfter done .outOfCompute (shortVm done) shortVm
    else
      let vm' := { (st.vm.setReg lo lo').setReg hi hi' with
                   cu := st.vm.cu - Int64.ofInt cost, pc := pc + 4 }
      .cont (cost - 1) (IrState.clearWins vm') shortVm

/-- Execute one `CarryProg` step at `st.vm.pc`. -/
def stepCarry (prog : CarryProg) (sys : SyscallHandler) (st : IrState) : CarryStepOutcome :=
  if st.vm.cu ≤ 0 then
    .halt .outOfCompute st.vm
  else if st.vm.pc ≥ prog.numSlots then
    .halt .executionOverrun { st.vm with cu := st.vm.cu - 1 }
  else
    match prog.ops[st.vm.pc]! with
    | none => .halt .invalidCallTarget st.vm
    | some (.base op) => stepCarryBaseOp prog sys op st
    | some (.u128Carry cop) => stepU128CarryOp cop st

/-- Fuel-bounded execution of `CarryProg` matching `runIrState` at every fuel & CU boundary. -/
def runCarryState (prog : CarryProg) (sys : SyscallHandler) : Nat → IrState → StepOutcome
  | 0, st => .halt .outOfCompute st.vm
  | n + 1, st =>
    match stepCarry prog sys st with
    | .halt c vm' => .halt c vm'
    | .haltAfter pre c vmHalt shortVm =>
      if pre ≤ n then .halt c vmHalt
      else .halt .outOfCompute (shortVm (n + 1))
    | .cont extra st' shortVm =>
      if extra ≤ n then runCarryState prog sys (n - extra) st'
      else .halt .outOfCompute (shortVm (n + 1))

/-- Top-level execution of `CarryProg` from clean architectural `VmState`. -/
def runCarryFuel (prog : CarryProg) (sys : SyscallHandler) (fuel : Nat) (st : VmState) :
    StepOutcome :=
  runCarryState prog sys fuel { vm := st }

/-! ### 3.1 Strictly `O(N)` Jump-Target In-Degree Counter & 1-Pass Carry-Chain Recognizer -/

/-- Static explicit jump/call targets of an `Insn` (excluding sequential fallthrough `pc + 1`). -/
def insnJumpTargets (pc : Nat) : Insn → List Nat
  | .ja off => [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => [jumpTargetPc pc off]
  | .callImm tgt => [tgt]
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _
  | .callSyscall _ | .callReg _ | .exit => []

/-- Static explicit jump/call targets of an `Option IrOp`. -/
def slotJumpTargets (pc : Nat) : Option IrOp → List Nat
  | some (.sbpf insn)           => insnJumpTargets pc insn
  | some (.fusedCmpBranch fb _) => fusedBranchSuccs fb
  | _                           => []

/-- Increment `inDeg[idx]` when in bounds (`O(1)` in-place). -/
@[inline] def bumpInDeg (inDeg : Array Nat) (idx : Nat) : Array Nat :=
  if idx < inDeg.size then inDeg.set! idx (inDeg[idx]! + 1) else inDeg

def bumpInDegList (inDeg : Array Nat) : List Nat → Array Nat
  | []      => inDeg
  | x :: xs => bumpInDegList (bumpInDeg inDeg x) xs

/-- Single `O(N)` loop computing explicit jump/call in-degree for every slot. -/
def computeInDegreeAux (ops : Array (Option IrOp)) : Nat → Nat → Array Nat → Array Nat
  | 0, _, inDeg => inDeg
  | rem + 1, pc, inDeg =>
    computeInDegreeAux ops rem (pc + 1) (bumpInDegList inDeg (slotJumpTargets pc ops[pc]!))

/-- Compute explicit jump/call in-degree array in `O(N)`. -/
def computeInDegree (prog : IrProg) : Array Nat :=
  computeInDegreeAux prog.ops prog.ops.size 0 (Array.replicate prog.ops.size 0)

/-- Check if `op` is a canonical `+1` increment on register `hi` (`add64 hi, 1` or `sub64 hi, -1`). -/
@[inline] def isIncOneOp (ver : Version) (hi : Reg) : IrOp → Bool
  | .sbpf (.alu64Imm .add r imm) => r == hi && imm == 1
  | .sbpf (.alu64Imm .sub r imm) => !ver.swapSubImm && r == hi && imm == (-1 : Int32)
  | _                            => false

/-- Check if `op` is a canonical `-1` decrement on register `hi` (`sub64 hi, 1` or `add64 hi, -1`). -/
@[inline] def isDecOneOp (ver : Version) (hi : Reg) : IrOp → Bool
  | .sbpf (.alu64Imm .sub r imm) => !ver.swapSubImm && r == hi && imm == 1
  | .sbpf (.alu64Imm .add r imm) => r == hi && imm == (-1 : Int32)
  | _                            => false

/-- Match any of the 4 LLVM sBPF `u128` carry/borrow diamonds starting at `idx`, verifying:
    - Bounds `idx + 4 ≤ numSlots ∧ idx + 4 ≤ ops.size`,
    - Zero external jump targets (and `≠ entryPc`) into interior slots `idx+1..idx+3`,
    - Architectural registers (`< 11`) and exact register non-aliasing constraints! -/
def tryMatchU128Carry (prog : IrProg) (inDeg : Array Nat) (idx : Nat) : Option U128CarryOp :=
  if idx + 4 ≤ prog.numSlots && idx + 4 ≤ prog.ops.size &&
     idx + 1 != prog.entryPc && idx + 2 != prog.entryPc && idx + 3 != prog.entryPc then
    match prog.ops[idx]!, prog.ops[idx + 1]!, prog.ops[idx + 2]!, prog.ops[idx + 3]! with
    -- Form 1 (`addCarryBeforeHi`):
    --   add64 lo, s_lo; jge lo, s_lo, +1; inc1 hi; add64 hi, s_hi
    | some (.sbpf (.alu64Reg .add lo s_lo)),
      some (.sbpf (.jcc64Reg .ge jlo jslo off)),
      some op2,
      some (.sbpf (.alu64Reg .add hi s_hi)) =>
      if off == 1 && jlo == lo && jslo == s_lo &&
         isIncOneOp prog.version hi op2 &&
         lo < 11 && hi < 11 && s_lo < 11 && s_hi < 11 &&
         lo != s_lo && lo != hi && lo != s_hi && hi != s_hi &&
         inDeg[idx + 1]! == 0 && inDeg[idx + 2]! == 0 && inDeg[idx + 3]! ≤ 1 then
        some (.u128AddReg lo hi s_lo s_hi .addCarryBeforeHi)
      else none
    -- Form 2 (`addHiBeforeCarry`):
    --   add64 lo, s_lo; add64 hi, s_hi; jge lo, s_lo, +1; inc1 hi
    | some (.sbpf (.alu64Reg .add lo s_lo)),
      some (.sbpf (.alu64Reg .add hi s_hi)),
      some (.sbpf (.jcc64Reg .ge jlo jslo off)),
      some op3 =>
      if off == 1 && jlo == lo && jslo == s_lo &&
         isIncOneOp prog.version hi op3 &&
         lo < 11 && hi < 11 && s_lo < 11 && s_hi < 11 &&
         lo != s_lo && lo != hi && lo != s_hi && hi != s_lo &&
         inDeg[idx + 1]! == 0 && inDeg[idx + 2]! == 0 && inDeg[idx + 3]! == 0 then
        some (.u128AddReg lo hi s_lo s_hi .addHiBeforeCarry)
      else none
    -- Form 3 (`subTestFirst`):
    --   jge lo, s_lo, +1; dec1 hi; sub64 lo, s_lo; sub64 hi, s_hi
    | some (.sbpf (.jcc64Reg .ge jlo jslo off)),
      some op1,
      some (.sbpf (.alu64Reg .sub lo s_lo)),
      some (.sbpf (.alu64Reg .sub hi s_hi)) =>
      if off == 1 && jlo == lo && jslo == s_lo &&
         isDecOneOp prog.version hi op1 &&
         lo < 11 && hi < 11 && s_lo < 11 && s_hi < 11 &&
         hi != lo && hi != s_lo && hi != s_hi && lo != s_hi &&
         inDeg[idx + 1]! == 0 && inDeg[idx + 2]! ≤ 1 && inDeg[idx + 3]! == 0 then
        some (.u128SubReg lo hi s_lo s_hi .subTestFirst)
      else none
    -- Form 4 (`subHiFirst`):
    --   sub64 hi, s_hi; jge lo, s_lo, +1; dec1 hi; sub64 lo, s_lo
    | some (.sbpf (.alu64Reg .sub hi s_hi)),
      some (.sbpf (.jcc64Reg .ge jlo jslo off)),
      some op2,
      some (.sbpf (.alu64Reg .sub lo s_lo)) =>
      if off == 1 && jlo == lo && jslo == s_lo &&
         isDecOneOp prog.version hi op2 &&
         lo < 11 && hi < 11 && s_lo < 11 && s_hi < 11 &&
         hi != lo && hi != s_lo && lo != s_hi &&
         inDeg[idx + 1]! == 0 && inDeg[idx + 2]! == 0 && inDeg[idx + 3]! ≤ 1 then
        some (.u128SubReg lo hi s_lo s_hi .subHiFirst)
      else none
    | _, _, _, _ => none
  else none

/-- Strictly `O(N)` single-pass forward loop building `CarryProg.ops` via `Array.push`
    (zero `List ++`, keeping slots `pc+1..pc+3` intact as `.base` for unconditional soundness). -/
def u128CarryPassLoop (prog : IrProg) (inDeg : Array Nat) :
    Nat → Nat → Array (Option CarryIrOp) → Array (Option CarryIrOp)
  | 0, _, acc => acc
  | rem + 1, pc, acc =>
    match tryMatchU128Carry prog inDeg pc with
    | some cop =>
      let acc1 := acc.push (some (.u128Carry cop))
      if h3 : 3 ≤ rem then
        let acc2 := acc1.push (prog.ops[pc + 1]!.map CarryIrOp.base)
        let acc3 := acc2.push (prog.ops[pc + 2]!.map CarryIrOp.base)
        let acc4 := acc3.push (prog.ops[pc + 3]!.map CarryIrOp.base)
        u128CarryPassLoop prog inDeg (rem - 3) (pc + 4) acc4
      else
        u128CarryPassLoop prog inDeg rem (pc + 1) acc1
    | none =>
      u128CarryPassLoop prog inDeg rem (pc + 1) (acc.push (prog.ops[pc]!.map CarryIrOp.base))

/-- **Space-Age Pass 2 (`u128CarryPass`):**
    Strictly `O(N)` single-pass `u128` branch-emulated carry-chain recovery pass. -/
def u128CarryPass (prog : IrProg) : CarryProg :=
  let inDeg := computeInDegree prog
  let ops' := u128CarryPassLoop prog inDeg prog.ops.size 0 (Array.emptyWithCapacity prog.ops.size)
  { version  := prog.version
    entryPc  := prog.entryPc
    numSlots := prog.numSlots
    ops      := ops'
    isLeader := prog.isLeader }

/-- Count `(u128AddCount, u128SubCount)` recovered by `u128CarryPass` (structural `O(N)`). -/
def countU128CarryOps (prog : CarryProg) : Nat × Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat × Nat
    | 0, _, a, s => (a, s)
    | rem + 1, i, a, s =>
      match prog.ops[i]! with
      | some (.u128Carry (.u128AddReg _ _ _ _ _)) => go rem (i + 1) (a + 1) s
      | some (.u128Carry (.u128SubReg _ _ _ _ _)) => go rem (i + 1) a (s + 1)
      | _ => go rem (i + 1) a s
  go prog.ops.size 0 0 0

/-! ### 3.2 Pure-Kernel `Int64` CU-Metering & `UInt64` Helper Lemmas -/

private theorem int64_sub_step (c : Int64) (k : Nat) :
    (c - Int64.ofInt k) - 1 = c - Int64.ofInt (k + 1) := by
  cases c with | ofUInt64 u =>
  change Int64.ofUInt64 ((u - (Int64.ofInt k).toUInt64) - 1) =
    Int64.ofUInt64 (u - (Int64.ofInt (k + 1)).toUInt64)
  congr 1; apply UInt64.eq_of_toBitVec_eq
  change (u.toBitVec - BitVec.ofInt 64 k) - 1#64 = u.toBitVec - BitVec.ofInt 64 ((k + 1 : Nat) : Int)
  have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [hcast, BitVec.ofInt_add]
  change (u.toBitVec - BitVec.ofInt 64 k) - 1#64 = u.toBitVec - (BitVec.ofInt 64 k + 1#64)
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem int64_sub1 (c : Int64) : c - 1 = c - Int64.ofInt ((1 : Nat) : Int) := rfl
private theorem int64_sub2 (c : Int64) : (c - 1) - 1 = c - Int64.ofInt ((2 : Nat) : Int) := int64_sub_step c 1
private theorem int64_sub3 (c : Int64) : ((c - 1) - 1) - 1 = c - Int64.ofInt ((3 : Nat) : Int) := by
  rw [int64_sub2 c]; exact int64_sub_step c 2
private theorem int64_sub4 (c : Int64) : (((c - 1) - 1) - 1) - 1 = c - Int64.ofInt ((4 : Nat) : Int) := by
  rw [int64_sub3 c]; exact int64_sub_step c 3

private theorem int64_le_zero_iff' (c : Int64) : (c ≤ 0) ↔ c.toInt ≤ 0 := by
  rw [Int64.le_iff_toInt_le]; rfl

private theorem int64_sub_ofInt_toInt' {c : Int64} {k : Nat} (hlo : (k : Int) ≤ c.toInt) (hk : k ≤ 8) :
    (c - Int64.ofInt k).toInt = c.toInt - k := by
  have hc_hi : c.toInt < 2 ^ 63 := BitVec.toInt_lt (x := c.toBitVec)
  have hof : (Int64.ofInt k).toInt = (k : Int) := by
    change (BitVec.ofInt 64 (k : Int)).toInt = (k : Int)
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    have h1 : (k : Int) % (2 ^ 64 : Nat) = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; split <;> omega
  simp only [Int64.toInt, Int64.toBitVec_sub, BitVec.toInt_sub]
  change (c.toInt - (Int64.ofInt k).toInt).bmod (2 ^ 64) = c.toInt - k
  rw [hof, Int.bmod_def]
  have h1 : (c.toInt - k) % (2 ^ 64 : Nat) = c.toInt - k :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]; split <;> omega

private theorem int64_sub_ofInt_le_zero_iff' {c : Int64} {k : Nat} (hlo : (k : Int) ≤ c.toInt) (hk : k ≤ 8) :
    (c - Int64.ofInt k ≤ 0) ↔ c.toInt ≤ k := by
  rw [int64_le_zero_iff', int64_sub_ofInt_toInt' hlo hk]; omega

private theorem u64_add_one_add_comm (a b : UInt64) : (a + 1) + b = a + b + 1 := by
  rw [UInt64.add_assoc, UInt64.add_comm 1 b, ← UInt64.add_assoc]

private theorem u64_sub_one_sub_comm (a b : UInt64) : (a - 1) - b = a - b - 1 := by
  apply UInt64.eq_of_toBitVec_eq
  change (a.toBitVec - 1#64) - b.toBitVec = (a.toBitVec - b.toBitVec) - 1#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_comm (-1#64) (-b.toBitVec), ← BitVec.add_assoc]

private theorem u64_add_sext_neg_one (a : UInt64) : a + sext32To64 (-1 : Int32) = a - 1 := by
  have h : sext32To64 (-1 : Int32) = (0xFFFFFFFFFFFFFFFF : UInt64) := by decide
  rw [h]
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec + (-1#64) = a.toBitVec - 1#64
  exact (BitVec.sub_eq_add_neg _ _).symm

private theorem u64_sub_sext_neg_one (a : UInt64) : a - sext32To64 (-1 : Int32) = a + 1 := by
  have h : sext32To64 (-1 : Int32) = (0xFFFFFFFFFFFFFFFF : UInt64) := by decide
  rw [h]
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec - (-1#64) = a.toBitVec + 1#64
  rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]

private theorem sext32To64_one' : sext32To64 (1 : Int32) = 1 := by decide

private theorem jumpTargetPc_one (pc : Nat) : jumpTargetPc pc 1 = pc + 2 := by
  have h1 : (1 : Int16).toInt = 1 := by decide
  unfold jumpTargetPc
  rw [h1]
  omega

private theorem vmState_setReg_comm (vm : VmState) {r1 r2 : Reg} (hne : r1 ≠ r2) (v1 v2 : UInt64) :
    (vm.setReg r1 v1).setReg r2 v2 = (vm.setReg r2 v2).setReg r1 v1 := by
  cases vm with | mk regs pc cu frames mem =>
  simp only [VmState.setReg, VmState.mk.injEq, and_true]
  have hneNat : r1.toNat ≠ r2.toNat := fun h => hne (reg_eq_of_toNat_eq h)
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < regs.size := by simpa [array_set_bang_size] using hi1
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    by_cases h1 : i = r1.toNat
    · subst h1
      rw [getElem_bang_set_bang_ne _ r2.toNat r1.toNat v2 hneNat,
          getElem_bang_set_bang_self regs r1.toNat v1 hi,
          getElem_bang_set_bang_self _ r1.toNat v1 (by simp [hi])]
    · by_cases h2 : i = r2.toNat
      · subst h2
        rw [getElem_bang_set_bang_self _ r2.toNat v2 (by simp [hi]),
            getElem_bang_set_bang_ne _ r1.toNat r2.toNat v1 (Ne.symm hneNat),
            getElem_bang_set_bang_self regs r2.toNat v2 hi]
      · rw [getElem_bang_set_bang_ne _ r2.toNat i v2 h2,
            getElem_bang_set_bang_ne regs r1.toNat i v1 h1,
            getElem_bang_set_bang_ne _ r1.toNat i v1 h1,
            getElem_bang_set_bang_ne regs r2.toNat i v2 h2]

private theorem vmState_setReg_setReg_self (vm : VmState) (r : Reg) (v1 v2 : UInt64) :
    (vm.setReg r v1).setReg r v2 = vm.setReg r v2 := by
  cases vm with | mk regs pc cu frames mem =>
  simp only [VmState.setReg, VmState.mk.injEq, and_true]
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < regs.size := by simpa [array_set_bang_size] using hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    by_cases h1 : i = r.toNat
    · subst h1
      rw [getElem_bang_set_bang_self _ r.toNat v2 (by simp [hi]),
          getElem_bang_set_bang_self regs r.toNat v2 hi]
    · rw [getElem_bang_set_bang_ne _ r.toNat i v2 h1,
          getElem_bang_set_bang_ne regs r.toNat i v1 h1,
          getElem_bang_set_bang_ne regs r.toNat i v2 h1]

private theorem stepIr_incOneOp (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (hi : Reg) (op : IrOp) (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : ¬ (st.vm.pc ≥ prog.numSlots))
    (hop : prog.ops[st.vm.pc]! = some op) (hinc : isIncOneOp prog.version hi op = true) :
    stepIr prog sys st =
      .cont ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg hi (st.vm.getReg hi + 1) (st.vm.pc + 1)) := by
  unfold isIncOneOp at hinc
  split at hinc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    unfold stepIr
    simp only [hcu, hpc, hop, ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, sext32To64_one']
    rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hinc
    obtain ⟨⟨hns, rfl⟩, rfl⟩ := hinc
    unfold stepIr
    simp only [hcu, hpc, hop, ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, hns,
               Bool.and_false, Bool.false_eq_true, u64_sub_sext_neg_one]
    rfl
  · cases hinc

private theorem stepIr_decOneOp (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (hi : Reg) (op : IrOp) (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : ¬ (st.vm.pc ≥ prog.numSlots))
    (hop : prog.ops[st.vm.pc]! = some op) (hdec : isDecOneOp prog.version hi op = true) :
    stepIr prog sys st =
      .cont ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg hi (st.vm.getReg hi - 1) (st.vm.pc + 1)) := by
  unfold isDecOneOp at hdec
  split at hdec
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hdec
    obtain ⟨⟨hns, rfl⟩, rfl⟩ := hdec
    unfold stepIr
    simp only [hcu, hpc, hop, ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, hns,
               Bool.and_false, Bool.false_eq_true, sext32To64_one']
    rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at hdec
    obtain ⟨rfl, rfl⟩ := hdec
    unfold stepIr
    simp only [hcu, hpc, hop, ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, u64_add_sext_neg_one]
    rfl
  · cases hdec

/-! ### 3.3 Universal (`∀ prog`) Soundness of `u128CarryPass` -/

private theorem u128CarryPassLoop_spec (prog : IrProg) (inDeg : Array Nat) :
    ∀ (rem pc : Nat) (acc : Array (Option CarryIrOp)),
      pc + rem = prog.ops.size →
      acc.size = pc →
      (∀ i : Nat, i < pc →
        acc[i]! = (prog.ops[i]!).map CarryIrOp.base ∨
        ∃ cop, tryMatchU128Carry prog inDeg i = some cop ∧ acc[i]! = some (.u128Carry cop)) →
      let out := u128CarryPassLoop prog inDeg rem pc acc
      out.size = prog.ops.size ∧
      (∀ i : Nat, i < prog.ops.size →
        out[i]! = (prog.ops[i]!).map CarryIrOp.base ∨
        ∃ cop, tryMatchU128Carry prog inDeg i = some cop ∧ out[i]! = some (.u128Carry cop))
  | 0, pc, acc, hsum, hsz, hprev => by
    have hpc : pc = prog.ops.size := by omega
    subst hpc; simp only [u128CarryPassLoop]; exact ⟨hsz, hprev⟩
  | rem + 1, pc, acc, hsum, hsz, hprev => by
    dsimp only
    unfold u128CarryPassLoop
    cases hm : tryMatchU128Carry prog inDeg pc with
    | none =>
      let v := (prog.ops[pc]!).map CarryIrOp.base
      apply u128CarryPassLoop_spec prog inDeg rem (pc + 1) (acc.push v) (by omega) (by simp [hsz])
      intro i hi
      by_cases hlt : i < pc
      · have hi1 : i < acc.size := by omega
        have hi2 : i < (acc.push v).size := by simp; omega
        rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos acc i hi1]
        exact hprev i hlt
      · have heq : i = pc := by omega
        subst heq
        have hp : (acc.push v)[acc.size]! = v := by
          rw [getElem!_pos _ acc.size (by simp), Array.getElem_push_eq]
        rw [hsz] at hp
        exact Or.inl hp
    | some cop =>
      let acc1 := acc.push (some (.u128Carry cop))
      have hacc1_sz : acc1.size = pc + 1 := by simp [acc1, hsz]
      have hacc1_spec : ∀ i : Nat, i < pc + 1 →
          acc1[i]! = (prog.ops[i]!).map CarryIrOp.base ∨
          ∃ c, tryMatchU128Carry prog inDeg i = some c ∧ acc1[i]! = some (.u128Carry c) := by
        intro i hi
        by_cases hlt : i < pc
        · have hi1 : i < acc.size := by omega
          have hi2 : i < acc1.size := by omega
          rw [getElem!_pos acc1 i hi2]
          simp only [acc1, Array.getElem_push_lt hi1, ← getElem!_pos acc i hi1]
          exact hprev i hlt
        · have heq : i = pc := by omega
          subst heq
          have hp : acc1[acc.size]! = some (.u128Carry cop) := by
            rw [getElem!_pos acc1 acc.size (by omega)]
            simp [acc1]
          rw [hsz] at hp
          exact Or.inr ⟨cop, hm, hp⟩
      by_cases h3 : 3 ≤ rem
      · simp only [h3, ↓reduceDIte]
        let v1 := prog.ops[pc + 1]!.map CarryIrOp.base
        let v2 := prog.ops[pc + 2]!.map CarryIrOp.base
        let v3 := prog.ops[pc + 3]!.map CarryIrOp.base
        let acc2 := acc1.push v1
        let acc3 := acc2.push v2
        let acc4 := acc3.push v3
        have hpush_ext : ∀ (a : Array (Option CarryIrOp)) (k : Nat) (v : Option CarryIrOp),
            a.size = k →
            (∀ i : Nat, i < k →
              a[i]! = (prog.ops[i]!).map CarryIrOp.base ∨
              ∃ c, tryMatchU128Carry prog inDeg i = some c ∧ a[i]! = some (.u128Carry c)) →
            v = (prog.ops[k]!).map CarryIrOp.base →
            (a.push v).size = k + 1 ∧
            (∀ i : Nat, i < k + 1 →
              (a.push v)[i]! = (prog.ops[i]!).map CarryIrOp.base ∨
              ∃ c, tryMatchU128Carry prog inDeg i = some c ∧ (a.push v)[i]! = some (.u128Carry c)) := by
          intro a k v ha hsp hv
          refine ⟨by simp [ha], fun i hi => ?_⟩
          by_cases hlt : i < k
          · have hi1 : i < a.size := by omega
            have hi2 : i < (a.push v).size := by simp; omega
            rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos a i hi1]
            exact hsp i hlt
          · have heq : i = k := by omega
            subst heq
            have hp : (a.push v)[a.size]! = v := by
              rw [getElem!_pos _ a.size (by simp), Array.getElem_push_eq]
            rw [ha] at hp
            exact Or.inl (hp.trans hv)
        obtain ⟨h2sz, h2sp⟩ := hpush_ext acc1 (pc + 1) v1 hacc1_sz hacc1_spec rfl
        obtain ⟨h3sz, h3sp⟩ := hpush_ext acc2 (pc + 2) v2 h2sz h2sp rfl
        obtain ⟨h4sz, h4sp⟩ := hpush_ext acc3 (pc + 3) v3 h3sz h3sp rfl
        exact u128CarryPassLoop_spec prog inDeg (rem - 3) (pc + 4) acc4 (by omega) h4sz h4sp
      · simp only [h3, ↓reduceDIte]
        exact u128CarryPassLoop_spec prog inDeg rem (pc + 1) acc1 (by omega) hacc1_sz hacc1_spec

private theorem u128CarryPass_slot_spec (prog : IrProg) (pc : Nat) :
    (u128CarryPass prog).ops[pc]! = (prog.ops[pc]!).map CarryIrOp.base ∨
    ∃ cop, tryMatchU128Carry prog (computeInDegree prog) pc = some cop ∧
           (u128CarryPass prog).ops[pc]! = some (.u128Carry cop) := by
  have hsp := u128CarryPassLoop_spec prog (computeInDegree prog) prog.ops.size 0
    (Array.emptyWithCapacity prog.ops.size) (by omega) (by simp)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  by_cases hlt : pc < prog.ops.size
  · exact hsp.2 pc hlt
  · left
    have hlt' : ¬ pc < (u128CarryPass prog).ops.size := by
      simp only [u128CarryPass]; rw [hsp.1]; exact hlt
    rw [getElem!_neg _ pc hlt', getElem!_neg prog.ops pc hlt]; rfl

private theorem u128CarryPass_isNone_eq (prog : IrProg) (pc : Nat) :
    (u128CarryPass prog).ops[pc]!.isNone = prog.ops[pc]!.isNone := by
  rcases u128CarryPass_slot_spec prog pc with hbase | ⟨cop, hm, hcop⟩
  · rw [hbase]; cases prog.ops[pc]! <;> rfl
  · rw [hcop]
    unfold tryMatchU128Carry at hm
    split at hm
    · cases h0 : prog.ops[pc]! with
      | none => simp [h0] at hm
      | some _ => rfl
    · cases hm

private theorem stepCarryBaseOp_eq_stepIr (cprog : CarryProg) (prog : IrProg) (sys : SyscallHandler)
    (hver : cprog.version = prog.version) (hslots : cprog.numSlots = prog.numSlots)
    (hnone : ∀ p : Nat, cprog.ops[p]!.isNone = prog.ops[p]!.isNone)
    (op : IrOp) (st : IrState)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : ¬ (st.vm.pc ≥ prog.numSlots))
    (hop : prog.ops[st.vm.pc]! = some op) :
    stepCarryBaseOp cprog sys op st = ofIrOutcomeCarry st (stepIr prog sys st) := by
  unfold stepIr
  simp only [hcu, hpc, hop, ↓reduceIte]
  cases op with
  | sbpf insn =>
    cases insn with
    | callReg r =>
      simp only [stepCarryBaseOp, stepSbpfIr, hver, hslots, Insn.slots]
      have hnm := hnone (({ st.vm with cu := st.vm.cu - 1 }.getReg r - 0x100000000).toNat / 8)
      simp only [hnm]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> rfl
    | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | endian _ _ | lddw _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
    | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
    | callImm _ | callSyscall _ | exit =>
      simp only [stepCarryBaseOp, stepSbpfIr, hver]
  | nop _ => rfl
  | fusedCmpBranch fb _ =>
    simp only [stepCarryBaseOp, hver]
    cases evalFusedBranch prog.version fb { st.vm with cu := st.vm.cu - 1 } with
    | none => rfl
    | some tgtPc =>
      by_cases hcu1 : st.vm.cu - 1 ≤ 0 <;> simp [hcu1, ofIrOutcomeCarry]
  | checkedWindow _ _ _ _ _ | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _ | fastMemStoreImm _ _ _ _ => rfl
  | frameBump _ _ _ _ => rfl
  | fastStackLoad w _ off =>
    simp only [stepCarryBaseOp]
    cases execFastStackLoad { st.vm with cu := st.vm.cu - 1 } st.stackWin w off <;> rfl
  | fastStackStoreReg w src off =>
    simp only [stepCarryBaseOp]
    cases execFastStackStore { st.vm with cu := st.vm.cu - 1 } st.stackWin w off ({ st.vm with cu := st.vm.cu - 1 }.getReg src) <;> rfl
  | fastStackStoreImm w off imm =>
    simp only [stepCarryBaseOp]
    cases execFastStackStore { st.vm with cu := st.vm.cu - 1 } st.stackWin w off (sext32To64 imm) <;> rfl

/-- Core 3-or-4-step simulation combinator for all 4 `u128` carry/borrow shapes:
    given the exact 3 (no-carry/no-borrow) or 4 (carry/borrow) canonical `stepIr` transitions
    of `prog`, proves `OutcomeObsEq (runCarryState (u128CarryPass prog) sys (n + 1) st)
    (runIrState prog sys (n + 1) st)` across EVERY fuel `n` and EVERY CU value `st.vm.cu`! -/
private theorem carry_3or4_sim (prog : IrProg) (sys : SyscallHandler) (n : Nat) (st : IrState)
    (_cop : U128CarryOp) (carryOrBorrow : Bool) (lo hi : Reg) (lo' hi' : UInt64)
    (shortPc : Nat → Nat)
    (hcu : ¬ (st.vm.cu ≤ 0))
    (hwf : RegsWf st.vm)
    (hstepC : stepCarry (u128CarryPass prog) sys st =
      let cost : Nat := if carryOrBorrow then 4 else 3
      let shortVm : Nat → VmState := fun j =>
        { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := shortPc j }
      if st.vm.cu.toInt < (cost : Int) then
        let done := st.vm.cu.toInt.toNat
        .haltAfter done .outOfCompute (shortVm done) shortVm
      else
        let vm' := { (st.vm.setReg lo lo').setReg hi hi' with
                     cu := st.vm.cu - Int64.ofInt cost, pc := st.vm.pc + 4 }
        .cont (cost - 1) (IrState.clearWins vm') shortVm)
    -- Step 1: `st → st1` with `cu - 1`, `pc = shortPc 1`, same `frames` & `mem`
    (st1 : IrState)
    (hstep1 : stepIr prog sys st = .cont st1)
    (h1_pc : st1.vm.pc = shortPc 1)
    (h1_cu : st1.vm.cu = st.vm.cu - 1)
    (h1_fr : st1.vm.frames = st.vm.frames)
    (h1_mem : st1.vm.mem = st.vm.mem)
    -- Step 2 (when `¬ st1.vm.cu ≤ 0`): `st1 → st2` with `cu - 2`, `pc = shortPc 2`, same `frames` & `mem`
    (st2 : IrState)
    (hstep2 : ¬ (st1.vm.cu ≤ 0) → stepIr prog sys st1 = .cont st2)
    (h2_pc : st2.vm.pc = shortPc 2)
    (h2_cu : st2.vm.cu = st.vm.cu - Int64.ofInt ((2 : Nat) : Int))
    (h2_fr : st2.vm.frames = st.vm.frames)
    (h2_mem : st2.vm.mem = st.vm.mem)
    -- Case `carryOrBorrow = false`: Step 3 lands directly at final `vmFinal`!
    (hfalse_step3 : carryOrBorrow = false → ¬ (st2.vm.cu ≤ 0) →
      ∃ st3, stepIr prog sys st2 = .cont st3 ∧ IrStateValid st3 ∧
        st3.vm = { (st.vm.setReg lo lo').setReg hi hi' with
                   cu := st.vm.cu - Int64.ofInt ((3 : Nat) : Int), pc := st.vm.pc + 4 })
    -- Case `carryOrBorrow = true`: Step 3 lands at `st3` (`pc = shortPc 3`, `cu - 3`) and Step 4 lands at `vmFinal`!
    (htrue_step34 : carryOrBorrow = true → ¬ (st2.vm.cu ≤ 0) →
      ∃ st3, stepIr prog sys st2 = .cont st3 ∧
        st3.vm.pc = shortPc 3 ∧
        st3.vm.cu = st.vm.cu - Int64.ofInt ((3 : Nat) : Int) ∧
        st3.vm.frames = st.vm.frames ∧
        st3.vm.mem = st.vm.mem ∧
        (¬ (st3.vm.cu ≤ 0) →
          ∃ st4, stepIr prog sys st3 = .cont st4 ∧ IrStateValid st4 ∧
            st4.vm = { (st.vm.setReg lo lo').setReg hi hi' with
                       cu := st.vm.cu - Int64.ofInt ((4 : Nat) : Int), pc := st.vm.pc + 4 }))
    (hih : ∀ (m : Nat) (st1' st2' : IrState), m ≤ n → IrStateValid st1' → IrStateValid st2' →
      st1'.vm = st2'.vm → RegsWf st2'.vm →
      OutcomeObsEq (runCarryState (u128CarryPass prog) sys m st1') (runIrState prog sys m st2')) :
    OutcomeObsEq (runCarryState (u128CarryPass prog) sys (n + 1) st)
                 (runIrState prog sys (n + 1) st) := by
  have hcu_pos : 1 ≤ st.vm.cu.toInt := by
    have : ¬ (st.vm.cu.toInt ≤ 0) := fun h => hcu ((int64_le_zero_iff' st.vm.cu).mpr h)
    omega
  have hwf_final : ∀ (c : Int64) (p : Nat),
      RegsWf { (st.vm.setReg lo lo').setReg hi hi' with cu := c, pc := p } := by
    intro c p; simpa [RegsWf, VmState.setReg, array_set_bang_size] using hwf
  have hcu1_iff : (st1.vm.cu ≤ 0) ↔ st.vm.cu.toInt ≤ 1 := by
    rw [h1_cu, int64_sub1]; exact int64_sub_ofInt_le_zero_iff' (by omega) (by omega)
  have hcu2_iff : (2 : Int) ≤ st.vm.cu.toInt → ((st2.vm.cu ≤ 0) ↔ st.vm.cu.toInt ≤ 2) := by
    intro h2; rw [h2_cu]; exact int64_sub_ofInt_le_zero_iff' h2 (by omega)
  unfold runCarryState runIrState
  rw [hstepC, hstep1]
  dsimp only
  cases hcb : carryOrBorrow with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt3 : st.vm.cu.toInt < ((3 : Nat) : Int)
    · simp only [hlt3, ↓reduceIte]
      have hcu_12 : st.vm.cu.toInt = 1 ∨ st.vm.cu.toInt = 2 := by omega
      rcases hcu_12 with h1 | h2
      · have hdone : st.vm.cu.toInt.toNat = 1 := by omega
        rw [hdone]
        cases n with
        | zero =>
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, OutcomeObsEq]
          exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
        | succ m =>
          have h1le : st1.vm.cu ≤ 0 := hcu1_iff.mpr (by omega)
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState, stepIr, h1le, OutcomeObsEq]
          exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
      · have hdone : st.vm.cu.toInt.toNat = 2 := by omega
        rw [hdone]
        have h1gt : ¬ (st1.vm.cu ≤ 0) := fun h => by have := hcu1_iff.mp h; omega
        cases n with
        | zero =>
          simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, runIrState, OutcomeObsEq]
          exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
        | succ m =>
          cases m with
          | zero =>
            simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, runIrState, hstep2 h1gt, OutcomeObsEq]
            exact ⟨trivial, h2_pc.symm, h2_cu.symm, h2_fr.symm, h2_mem.symm, fun hc => nomatch hc⟩
          | succ m2 =>
            have h2le : st2.vm.cu ≤ 0 := (hcu2_iff (by omega)).mpr (by omega)
            simp only [show 2 ≤ m2 + 2 by omega, ↓reduceIte]
            rw [runIrState, hstep2 h1gt]; dsimp only; rw [runIrState]
            simp only [stepIr, h2le, ↓reduceIte, OutcomeObsEq]
            exact ⟨trivial, h2_pc.symm, h2_cu.symm, h2_fr.symm, h2_mem.symm, fun hc => nomatch hc⟩
    · simp only [hlt3, ↓reduceIte]
      have h1gt : ¬ (st1.vm.cu ≤ 0) := fun h => by have := hcu1_iff.mp h; omega
      have h2gt : ¬ (st2.vm.cu ≤ 0) := fun h => by have := (hcu2_iff (by omega)).mp h; omega
      obtain ⟨st3, hstep3, hv3, hvm3⟩ := hfalse_step3 hcb h2gt
      cases n with
      | zero =>
        simp only [show ¬ (3 - 1 ≤ 0) by omega, ↓reduceIte, runIrState, OutcomeObsEq]
        exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
      | succ m =>
        cases m with
        | zero =>
          simp only [show ¬ (3 - 1 ≤ 1) by omega, ↓reduceIte, runIrState, hstep2 h1gt, OutcomeObsEq]
          exact ⟨trivial, h2_pc.symm, h2_cu.symm, h2_fr.symm, h2_mem.symm, fun hc => nomatch hc⟩
        | succ m2 =>
          simp only [show 3 - 1 ≤ m2 + 2 by omega, ↓reduceIte, show m2 + 2 - (3 - 1) = m2 by omega]
          rw [runIrState, hstep2 h1gt]; dsimp only; rw [runIrState, hstep3]; dsimp only
          exact hih m2 _ st3 (by omega) (irStateValid_init _) hv3 hvm3.symm (by rw [hvm3]; exact hwf_final _ _)
  | true =>
    simp only [↓reduceIte]
    by_cases hlt4 : st.vm.cu.toInt < ((4 : Nat) : Int)
    · simp only [hlt4, ↓reduceIte]
      have hcu_123 : st.vm.cu.toInt = 1 ∨ st.vm.cu.toInt = 2 ∨ st.vm.cu.toInt = 3 := by omega
      rcases hcu_123 with h1 | h2 | h3
      · have hdone : st.vm.cu.toInt.toNat = 1 := by omega
        rw [hdone]
        cases n with
        | zero =>
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, OutcomeObsEq]
          exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
        | succ m =>
          have h1le : st1.vm.cu ≤ 0 := hcu1_iff.mpr (by omega)
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState, stepIr, h1le, OutcomeObsEq]
          exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
      · have hdone : st.vm.cu.toInt.toNat = 2 := by omega
        rw [hdone]
        have h1gt : ¬ (st1.vm.cu ≤ 0) := fun h => by have := hcu1_iff.mp h; omega
        cases n with
        | zero =>
          simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, runIrState, OutcomeObsEq]
          exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
        | succ m =>
          cases m with
          | zero =>
            simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, runIrState, hstep2 h1gt, OutcomeObsEq]
            exact ⟨trivial, h2_pc.symm, h2_cu.symm, h2_fr.symm, h2_mem.symm, fun hc => nomatch hc⟩
          | succ m2 =>
            have h2le : st2.vm.cu ≤ 0 := (hcu2_iff (by omega)).mpr (by omega)
            simp only [show 2 ≤ m2 + 2 by omega, ↓reduceIte]
            rw [runIrState, hstep2 h1gt]; dsimp only; rw [runIrState]
            simp only [stepIr, h2le, ↓reduceIte, OutcomeObsEq]
            exact ⟨trivial, h2_pc.symm, h2_cu.symm, h2_fr.symm, h2_mem.symm, fun hc => nomatch hc⟩
      · have hdone : st.vm.cu.toInt.toNat = 3 := by omega
        rw [hdone]
        have h1gt : ¬ (st1.vm.cu ≤ 0) := fun h => by have := hcu1_iff.mp h; omega
        have h2gt : ¬ (st2.vm.cu ≤ 0) := fun h => by have := (hcu2_iff (by omega)).mp h; omega
        obtain ⟨st3, hstep3, h3_pc, h3_cu, h3_fr, h3_mem, _⟩ := htrue_step34 hcb h2gt
        have h3le : st3.vm.cu ≤ 0 := by
          rw [h3_cu]; exact (int64_sub_ofInt_le_zero_iff' (by omega) (by omega)).mpr (by omega)
        cases n with
        | zero =>
          simp only [show ¬ (3 ≤ 0) by omega, ↓reduceIte, runIrState, OutcomeObsEq]
          exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
        | succ m =>
          cases m with
          | zero =>
            simp only [show ¬ (3 ≤ 1) by omega, ↓reduceIte, runIrState, hstep2 h1gt, OutcomeObsEq]
            exact ⟨trivial, h2_pc.symm, h2_cu.symm, h2_fr.symm, h2_mem.symm, fun hc => nomatch hc⟩
          | succ m2 =>
            cases m2 with
            | zero =>
              simp only [show ¬ (3 ≤ 2) by omega, ↓reduceIte]
              rw [runIrState, hstep2 h1gt]; dsimp only; rw [runIrState, hstep3]; dsimp only; rw [runIrState]
              simp only [OutcomeObsEq]
              exact ⟨trivial, h3_pc.symm, h3_cu.symm, h3_fr.symm, h3_mem.symm, fun hc => nomatch hc⟩
            | succ m3 =>
              simp only [show 3 ≤ m3 + 3 by omega, ↓reduceIte]
              rw [runIrState, hstep2 h1gt]; dsimp only; rw [runIrState, hstep3]; dsimp only; rw [runIrState]
              simp only [stepIr, h3le, ↓reduceIte, OutcomeObsEq]
              exact ⟨trivial, h3_pc.symm, h3_cu.symm, h3_fr.symm, h3_mem.symm, fun hc => nomatch hc⟩
    · simp only [hlt4, ↓reduceIte]
      have h1gt : ¬ (st1.vm.cu ≤ 0) := fun h => by have := hcu1_iff.mp h; omega
      have h2gt : ¬ (st2.vm.cu ≤ 0) := fun h => by have := (hcu2_iff (by omega)).mp h; omega
      obtain ⟨st3, hstep3, h3_pc, h3_cu, h3_fr, h3_mem, hstep4_fn⟩ := htrue_step34 hcb h2gt
      have h3gt : ¬ (st3.vm.cu ≤ 0) := by
        rw [h3_cu]; intro h; have := (int64_sub_ofInt_le_zero_iff' (by omega) (by omega)).mp h; omega
      obtain ⟨st4, hstep4, hv4, hvm4⟩ := hstep4_fn h3gt
      cases n with
      | zero =>
        simp only [show ¬ (4 - 1 ≤ 0) by omega, ↓reduceIte, runIrState, OutcomeObsEq]
        exact ⟨trivial, h1_pc.symm, by simp [h1_cu, int64_sub1], h1_fr.symm, h1_mem.symm, fun hc => nomatch hc⟩
      | succ m =>
        cases m with
        | zero =>
          simp only [show ¬ (4 - 1 ≤ 1) by omega, ↓reduceIte, runIrState, hstep2 h1gt, OutcomeObsEq]
          exact ⟨trivial, h2_pc.symm, h2_cu.symm, h2_fr.symm, h2_mem.symm, fun hc => nomatch hc⟩
        | succ m2 =>
          cases m2 with
          | zero =>
            simp only [show ¬ (4 - 1 ≤ 2) by omega, ↓reduceIte]
            rw [runIrState, hstep2 h1gt]; dsimp only; rw [runIrState, hstep3]; dsimp only; rw [runIrState]
            simp only [OutcomeObsEq]
            exact ⟨trivial, h3_pc.symm, h3_cu.symm, h3_fr.symm, h3_mem.symm, fun hc => nomatch hc⟩
          | succ m3 =>
            simp only [show 4 - 1 ≤ m3 + 3 by omega, ↓reduceIte, show m3 + 3 - (4 - 1) = m3 by omega]
            rw [runIrState, hstep2 h1gt]; dsimp only; rw [runIrState, hstep3]; dsimp only; rw [runIrState, hstep4]; dsimp only
            exact hih m3 _ st4 (by omega) (irStateValid_init _) hv4 hvm4.symm (by rw [hvm4]; exact hwf_final _ _)

private theorem array_set_bang_comm {α : Type} [Inhabited α] (a : Array α) {i j : Nat}
    (hne : i ≠ j) (v1 v2 : α) :
    (a.set! i v1).set! j v2 = (a.set! j v2).set! i v1 := by
  apply Array.ext
  · simp
  · intro k hk1 hk2
    have hk : k < a.size := by simpa using hk1
    rw [← getElem!_pos _ k hk1, ← getElem!_pos _ k hk2]
    by_cases h1 : k = i
    · subst h1
      rw [getElem_bang_set_bang_ne _ j k v2 hne,
          getElem_bang_set_bang_self a k v1 hk,
          getElem_bang_set_bang_self _ k v1 (by simp [hk])]
    · by_cases h2 : k = j
      · subst h2
        rw [getElem_bang_set_bang_self _ k v2 (by simp [hk]),
            getElem_bang_set_bang_ne _ i k v1 (Ne.symm hne),
            getElem_bang_set_bang_self a k v2 hk]
      · rw [getElem_bang_set_bang_ne _ j k v2 h2,
            getElem_bang_set_bang_ne a i k v1 h1,
            getElem_bang_set_bang_ne _ i k v1 h1,
            getElem_bang_set_bang_ne a j k v2 h2]

private theorem array_set_bang_self {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v1 v2 : α) :
    (a.set! i v1).set! i v2 = a.set! i v2 := by
  apply Array.ext
  · simp
  · intro k hk1 hk2
    have hk : k < a.size := by simpa using hk2
    rw [← getElem!_pos _ k hk1, ← getElem!_pos _ k hk2]
    by_cases h1 : k = i
    · subst h1
      rw [getElem_bang_set_bang_self _ k v2 (by simp [hk]),
          getElem_bang_set_bang_self a k v2 hk]
    · rw [getElem_bang_set_bang_ne _ i k v2 h1,
          getElem_bang_set_bang_ne a i k v1 h1,
          getElem_bang_set_bang_ne a i k v2 h1]

private theorem tryMatchU128Carry_sim (prog : IrProg) (sys : SyscallHandler) (n : Nat)
    (st1 st2 : IrState) (cop : U128CarryOp)
    (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hvm : st1.vm = st2.vm) (hwf : RegsWf st2.vm)
    (hcu : ¬ (st2.vm.cu ≤ 0))
    (hm : tryMatchU128Carry prog (computeInDegree prog) st2.vm.pc = some cop)
    (hslot : (u128CarryPass prog).ops[st2.vm.pc]! = some (.u128Carry cop))
    (hih : ∀ (m : Nat) (s1 s2 : IrState), m ≤ n → IrStateValid s1 → IrStateValid s2 →
      s1.vm = s2.vm → RegsWf s2.vm →
      OutcomeObsEq (runCarryState (u128CarryPass prog) sys m s1) (runIrState prog sys m s2)) :
    OutcomeObsEq (runCarryState (u128CarryPass prog) sys (n + 1) st1)
                 (runIrState prog sys (n + 1) st2) := by
  have hpc_lt : st2.vm.pc < prog.numSlots := by
    unfold tryMatchU128Carry at hm; split at hm
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; omega
    · cases hm
  have hpc2 : ¬ (st2.vm.pc ≥ (u128CarryPass prog).numSlots) := by
    simp only [u128CarryPass]; omega
  have hstepC_eq : stepCarry (u128CarryPass prog) sys st1 = stepU128CarryOp cop st2 := by
    unfold stepCarry
    simp only [hvm, hcu, hpc2, ↓reduceIte, hslot]
    rcases st1 with ⟨vm1, w1, sw1⟩; rcases st2 with ⟨vm2, w2, sw2⟩
    dsimp only at hvm; subst hvm; cases cop <;> rfl
  have hstepC_st2 : stepCarry (u128CarryPass prog) sys st2 = stepU128CarryOp cop st2 := by
    unfold stepCarry
    simp only [hcu, hpc2, ↓reduceIte, hslot]
  have hrun_eq : runCarryState (u128CarryPass prog) sys (n + 1) st1 =
      runCarryState (u128CarryPass prog) sys (n + 1) st2 := by
    unfold runCarryState; rw [hstepC_eq, hstepC_st2]
  rw [hrun_eq]
  have hlt_regs : ∀ r : Reg, r < 11 → r.toNat < st2.vm.regs.size := by
    intro r hr; have : r.toNat < 11 := hr; unfold RegsWf at hwf; omega
  have hreg_ne : ∀ {r1 r2 : Reg}, r1 ≠ r2 → r1.toNat ≠ r2.toNat :=
    fun h hEq => h (reg_eq_of_toNat_eq hEq)
  unfold tryMatchU128Carry at hm
  split at hm
  case isFalse => cases hm
  case isTrue hbounds =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hbounds
  obtain ⟨⟨⟨⟨hslots4, _⟩, _⟩, _⟩, _⟩ := hbounds
  have hpc0 : ¬ (st2.vm.pc ≥ prog.numSlots) := by omega
  have hpc1 : ¬ (st2.vm.pc + 1 ≥ prog.numSlots) := by omega
  have hpc2' : ¬ (st2.vm.pc + 2 ≥ prog.numSlots) := by omega
  have hpc3 : ¬ (st2.vm.pc + 3 ≥ prog.numSlots) := by omega
  split at hm
  · -- Form 1: `addCarryBeforeHi` (`add lo, s_lo; jge lo, s_lo, +1; inc1 hi; add hi, s_hi`)
    rename_i lo s_lo jlo jslo off op2 hi s_hi h0 h1 h2 h3
    split at hm
    case isFalse => cases hm
    case isTrue hc =>
    simp only [Option.some.injEq] at hm; subst hm
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hoff1, hjlo⟩, hjslo⟩, hinc2⟩, hlo11⟩, hhi11⟩, hslo11⟩, hshi11⟩,
                   hne_lo_slo⟩, hne_lo_hi⟩, hne_lo_shi⟩, hne_hi_shi⟩, _⟩, _⟩, _⟩ := hc
    subst off jlo jslo
    let lo0 := st2.vm.getReg lo; let slo := st2.vm.getReg s_lo
    let hi0 := st2.vm.getReg hi; let shi := st2.vm.getReg s_hi
    let lo' := lo0 + slo
    let carry : Bool := decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
    let hi' := hi0 + shi + (if carry then (1 : UInt64) else 0)
    let shortPc : Nat → Nat := fun j =>
      if j == 1 then st2.vm.pc + 1
      else if j == 2 then (if carry then st2.vm.pc + 2 else st2.vm.pc + 3)
      else st2.vm.pc + 3
    let stA := ({ st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } }).setReg lo lo' (st2.vm.pc + 1)
    let stB := IrState.clearWins { stA.vm with cu := stA.vm.cu - 1, pc := if carry then st2.vm.pc + 2 else st2.vm.pc + 3 }
    have hstepA : stepIr prog sys st2 = .cont stA := by
      unfold stepIr; simp only [hcu, hpc0, h0, ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64]
      rfl
    have hstepB : ¬ (stA.vm.cu ≤ 0) → stepIr prog sys stA = .cont stB := by
      intro hcuA
      have hgetLo : stA.vm.regs[lo.toNat]! = lo' :=
        getElem_bang_set_bang_self st2.vm.regs lo.toNat lo' (hlt_regs lo hlo11)
      have hgetSlo : stA.vm.regs[s_lo.toNat]! = slo :=
        getElem_bang_set_bang_ne st2.vm.regs lo.toNat s_lo.toNat lo' (hreg_ne hne_lo_slo.symm)
      unfold stepIr
      simp only [hcuA, show ¬ (stA.vm.pc ≥ prog.numSlots) from hpc1,
                 show prog.ops[stA.vm.pc]! = some (.sbpf (.jcc64Reg .ge lo s_lo 1)) from h1,
                 ↓reduceIte, stepSbpfIr, Insn.slots, VmState.getReg, hgetLo, hgetSlo, lo',
                 evalJcc64_ge_add_eq_not_carry, jumpTargetPc_one]
      cases hcar : decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
      · simp only [Bool.not_false, ↓reduceIte, stB, carry, hcar, Bool.false_eq_true, show stA.vm.pc = st2.vm.pc + 1 from rfl, Nat.add_assoc]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stB, carry, hcar, show stA.vm.pc = st2.vm.pc + 1 from rfl, Nat.add_assoc]
    apply carry_3or4_sim prog sys n st2 (.u128AddReg lo hi s_lo s_hi .addCarryBeforeHi)
      carry lo hi lo' hi' shortPc hcu hwf hstepC_st2
      stA hstepA rfl rfl rfl rfl
      stB hstepB (by simp [stB, shortPc, IrState.clearWins])
      (by simp [stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub2]) rfl rfl
    · intro hcf hcuB
      refine ⟨({ stB with vm := { stB.vm with cu := stB.vm.cu - 1 } }).setReg hi (hi0 + shi) (st2.vm.pc + 4),
              ?_, irState_setReg_valid (irStateValid_with_cu_pc (irStateValid_init _) _ _) _ _ _, ?_⟩
      · have hgetHi : stB.vm.regs[hi.toNat]! = hi0 :=
          getElem_bang_set_bang_ne st2.vm.regs lo.toNat hi.toNat lo' (hreg_ne hne_lo_hi.symm)
        have hgetShi : stB.vm.regs[s_hi.toNat]! = shi :=
          getElem_bang_set_bang_ne st2.vm.regs lo.toNat s_hi.toNat lo' (hreg_ne hne_lo_shi.symm)
        have hpcB : stB.vm.pc = st2.vm.pc + 3 := by simp [stB, IrState.clearWins, hcf]
        unfold stepIr
        simp only [hcuB, show ¬ (stB.vm.pc ≥ prog.numSlots) by rw [hpcB]; exact hpc3,
                   show prog.ops[stB.vm.pc]! = some (.sbpf (.alu64Reg .add hi s_hi)) by rw [hpcB]; exact h3,
                   ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetHi, hgetShi]
        rw [hpcB]
      · simp only [IrState.setReg, stB, stA, IrState.clearWins, VmState.setReg, int64_sub3, hi', hcf,
                   Bool.false_eq_true, ↓reduceIte,
                   show ∀ z : UInt64, z + 0 = z by intro z; apply UInt64.eq_of_toBitVec_eq; simp]
    · intro hct hcuB
      let stC := ({ stB with vm := { stB.vm with cu := stB.vm.cu - 1 } }).setReg hi (hi0 + 1) (st2.vm.pc + 3)
      have hstepC2 : stepIr prog sys stB = .cont stC := by
        have hgetHi : stB.vm.getReg hi = hi0 :=
          vmState_getReg_setReg_ne _ lo hi lo' hne_lo_hi.symm
        have hpcB : stB.vm.pc = st2.vm.pc + 2 := by simp [stB, IrState.clearWins, hct]
        have hinc := stepIr_incOneOp prog sys stB hi op2 hcuB (by rw [hpcB]; exact hpc2') (by rw [hpcB]; exact h2) hinc2
        rw [hinc, hgetHi]
        simp only [stC, IrState.setReg, hpcB, Nat.add_assoc]
      refine ⟨stC, hstepC2, rfl, by simp [stC, stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub3], rfl, rfl, ?_⟩
      intro hcuC
      refine ⟨({ stC with vm := { stC.vm with cu := stC.vm.cu - 1 } }).setReg hi ((hi0 + 1) + shi) (st2.vm.pc + 4),
              ?_, irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (irStateValid_with_cu_pc (irStateValid_init _) _ _) _ _ _) _ _) _ _ _, ?_⟩
      · have hgetHi : stC.vm.regs[hi.toNat]! = hi0 + 1 :=
          getElem_bang_set_bang_self _ hi.toNat (hi0 + 1) (by simpa [stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg] using hlt_regs hi hhi11)
        have hgetShi : stC.vm.regs[s_hi.toNat]! = shi := by
          change ((st2.vm.regs.set! lo.toNat lo').set! hi.toNat (hi0 + 1))[s_hi.toNat]! = shi
          rw [getElem_bang_set_bang_ne _ hi.toNat s_hi.toNat _ (hreg_ne hne_hi_shi.symm),
              getElem_bang_set_bang_ne _ lo.toNat s_hi.toNat _ (hreg_ne hne_lo_shi.symm)]
          rfl
        unfold stepIr
        simp only [hcuC, show ¬ (stC.vm.pc ≥ prog.numSlots) from hpc3,
                   show prog.ops[stC.vm.pc]! = some (.sbpf (.alu64Reg .add hi s_hi)) from h3,
                   ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetHi, hgetShi]
        rfl
      · simp only [IrState.setReg, stC, stB, stA, IrState.clearWins, VmState.setReg, int64_sub4,
                   array_set_bang_self, u64_add_one_add_comm, hi', hct, ↓reduceIte]
    · exact hih
  · -- Form 2: `addHiBeforeCarry` (`add lo, s_lo; add hi, s_hi; jge lo, s_lo, +1; inc1 hi`)
    rename_i lo s_lo hi s_hi jlo jslo off op3 h0 h1 h2 h3
    split at hm
    case isFalse => cases hm
    case isTrue hc =>
    simp only [Option.some.injEq] at hm; subst hm
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hoff2, hjlo⟩, hjslo⟩, hinc3⟩, hlo11⟩, hhi11⟩, hslo11⟩, hshi11⟩,
                   hne_lo_slo⟩, hne_lo_hi⟩, hne_lo_shi⟩, hne_hi_slo⟩, _⟩, _⟩, _⟩ := hc
    subst off jlo jslo
    let lo0 := st2.vm.getReg lo; let slo := st2.vm.getReg s_lo
    let hi0 := st2.vm.getReg hi; let shi := st2.vm.getReg s_hi
    let lo' := lo0 + slo
    let carry : Bool := decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
    let hi' := hi0 + shi + (if carry then (1 : UInt64) else 0)
    let shortPc : Nat → Nat := fun j => st2.vm.pc + j
    let stA := ({ st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } }).setReg lo lo' (st2.vm.pc + 1)
    let stB := ({ stA with vm := { stA.vm with cu := stA.vm.cu - 1 } }).setReg hi (hi0 + shi) (st2.vm.pc + 2)
    have hstepA : stepIr prog sys st2 = .cont stA := by
      unfold stepIr; simp only [hcu, hpc0, h0, ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64]; rfl
    have hstepB : ¬ (stA.vm.cu ≤ 0) → stepIr prog sys stA = .cont stB := by
      intro hcuA
      have hgetHi : stA.vm.regs[hi.toNat]! = hi0 :=
        getElem_bang_set_bang_ne st2.vm.regs lo.toNat hi.toNat lo' (hreg_ne hne_lo_hi.symm)
      have hgetShi : stA.vm.regs[s_hi.toNat]! = shi :=
        getElem_bang_set_bang_ne st2.vm.regs lo.toNat s_hi.toNat lo' (hreg_ne hne_lo_shi.symm)
      unfold stepIr
      simp only [hcuA, show ¬ (stA.vm.pc ≥ prog.numSlots) from hpc1,
                 show prog.ops[stA.vm.pc]! = some (.sbpf (.alu64Reg .add hi s_hi)) from h1,
                 ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetHi, hgetShi]
      rfl
    have hstepC_gen : ¬ (stB.vm.cu ≤ 0) →
        stepIr prog sys stB =
          .cont (IrState.clearWins { stB.vm with cu := stB.vm.cu - 1, pc := if carry then st2.vm.pc + 3 else st2.vm.pc + 4 }) := by
      intro hcuB
      have hgetLo : stB.vm.regs[lo.toNat]! = lo' := by
        change ((st2.vm.regs.set! lo.toNat lo').set! hi.toNat (hi0 + shi))[lo.toNat]! = lo'
        rw [getElem_bang_set_bang_ne _ hi.toNat lo.toNat _ (hreg_ne hne_lo_hi),
            getElem_bang_set_bang_self st2.vm.regs lo.toNat lo' (hlt_regs lo hlo11)]
      have hgetSlo : stB.vm.regs[s_lo.toNat]! = slo := by
        change ((st2.vm.regs.set! lo.toNat lo').set! hi.toNat (hi0 + shi))[s_lo.toNat]! = slo
        rw [getElem_bang_set_bang_ne _ hi.toNat s_lo.toNat _ (hreg_ne hne_hi_slo.symm),
            getElem_bang_set_bang_ne _ lo.toNat s_lo.toNat _ (hreg_ne hne_lo_slo.symm)]
        rfl
      unfold stepIr
      simp only [hcuB, show ¬ (stB.vm.pc ≥ prog.numSlots) from hpc2',
                 show prog.ops[stB.vm.pc]! = some (.sbpf (.jcc64Reg .ge lo s_lo 1)) from h2,
                 ↓reduceIte, stepSbpfIr, Insn.slots, VmState.getReg, hgetLo, hgetSlo, lo',
                 evalJcc64_ge_add_eq_not_carry, jumpTargetPc_one]
      cases hcar : decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
      · simp only [Bool.not_false, ↓reduceIte, carry, hcar, Bool.false_eq_true, show stB.vm.pc = st2.vm.pc + 2 from rfl, Nat.add_assoc]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, carry, hcar, show stB.vm.pc = st2.vm.pc + 2 from rfl, Nat.add_assoc]
    apply carry_3or4_sim prog sys n st2 (.u128AddReg lo hi s_lo s_hi .addHiBeforeCarry)
      carry lo hi lo' hi' shortPc hcu hwf hstepC_st2
      stA hstepA rfl rfl rfl rfl
      stB hstepB rfl (by simp [stB, stA, IrState.setReg, VmState.setReg, int64_sub2]) rfl rfl
    · intro hcf hcuB
      refine ⟨IrState.clearWins { stB.vm with cu := stB.vm.cu - 1, pc := st2.vm.pc + 4 },
              by simpa [hcf] using hstepC_gen hcuB, irStateValid_init _, ?_⟩
      simp only [IrState.clearWins, stB, stA, IrState.setReg, VmState.setReg, int64_sub3, hi', hcf,
                 Bool.false_eq_true, ↓reduceIte,
                 show ∀ z : UInt64, z + 0 = z by intro z; apply UInt64.eq_of_toBitVec_eq; simp]
    · intro hct hcuB
      let stC := IrState.clearWins { stB.vm with cu := stB.vm.cu - 1, pc := st2.vm.pc + 3 }
      refine ⟨stC, by simpa [hct] using hstepC_gen hcuB, rfl,
              by simp [stC, stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub3], rfl, rfl, ?_⟩
      intro hcuC
      have hgetHi : stC.vm.getReg hi = hi0 + shi :=
        vmState_getReg_setReg_self _ hi (hi0 + shi) (by simpa [stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg] using hlt_regs hi hhi11)
      have hinc := stepIr_incOneOp prog sys stC hi op3 hcuC hpc3 h3 hinc3
      refine ⟨({ stC with vm := { stC.vm with cu := stC.vm.cu - 1 } }).setReg hi (hi0 + shi + 1) (st2.vm.pc + 4),
              ?_, irState_setReg_valid (irStateValid_with_cu_pc (irStateValid_init _) _ _) _ _ _, ?_⟩
      · rw [hinc, hgetHi]; simp only [IrState.setReg, stC, IrState.clearWins, Nat.add_assoc]
      · simp only [IrState.setReg, stC, stB, stA, IrState.clearWins, VmState.setReg, int64_sub4,
                   array_set_bang_self, hi', hct, ↓reduceIte]
    · exact hih
  · -- Form 3: `subTestFirst` (`jge lo, s_lo, +1; dec1 hi; sub lo, s_lo; sub hi, s_hi`)
    rename_i jlo jslo off op1 lo s_lo hi s_hi h0 h1 h2 h3
    split at hm
    case isFalse => cases hm
    case isTrue hc =>
    simp only [Option.some.injEq] at hm; subst hm
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hoff0, hjlo⟩, hjslo⟩, hdec1⟩, hlo11⟩, hhi11⟩, hslo11⟩, hshi11⟩,
                   hne_hi_lo⟩, hne_hi_slo⟩, hne_hi_shi⟩, hne_lo_shi⟩, _⟩, _⟩, _⟩ := hc
    subst off jlo jslo
    let lo0 := st2.vm.getReg lo; let slo := st2.vm.getReg s_lo
    let hi0 := st2.vm.getReg hi; let shi := st2.vm.getReg s_hi
    let lo' := lo0 - slo
    let borrow : Bool := decide (lo0.toNat < slo.toNat)
    let hi' := hi0 - shi - (if borrow then (1 : UInt64) else 0)
    let shortPc : Nat → Nat := fun j =>
      if j == 1 then (if borrow then st2.vm.pc + 1 else st2.vm.pc + 2)
      else if j == 2 then (if borrow then st2.vm.pc + 2 else st2.vm.pc + 3)
      else st2.vm.pc + 3
    let stA := IrState.clearWins { st2.vm with cu := st2.vm.cu - 1, pc := if borrow then st2.vm.pc + 1 else st2.vm.pc + 2 }
    have hstepA : stepIr prog sys st2 = .cont stA := by
      have hgetLo : st2.vm.regs[lo.toNat]! = lo0 := rfl
      have hgetSlo : st2.vm.regs[s_lo.toNat]! = slo := rfl
      unfold stepIr
      simp only [hcu, hpc0, h0, ↓reduceIte, stepSbpfIr, Insn.slots, VmState.getReg, hgetLo, hgetSlo,
                 evalJcc64_ge_eq_not_borrow, jumpTargetPc_one]
      cases hbr : decide (lo0.toNat < slo.toNat)
      · simp only [Bool.not_false, ↓reduceIte, stA, borrow, hbr, Bool.false_eq_true]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stA, borrow, hbr]
    cases hbr : borrow with
    | false =>
      have hbr' : decide ((st2.vm.getReg lo).toNat < (st2.vm.getReg s_lo).toNat) = false := hbr
      let stB := ({ stA with vm := { stA.vm with cu := stA.vm.cu - 1 } }).setReg lo lo' (st2.vm.pc + 3)
      have hstepB : ¬ (stA.vm.cu ≤ 0) → stepIr prog sys stA = .cont stB := by
        intro hcuA
        have hpcA : stA.vm.pc = st2.vm.pc + 2 := by simp [stA, IrState.clearWins, hbr]
        unfold stepIr
        simp only [hcuA, show ¬ (stA.vm.pc ≥ prog.numSlots) by rw [hpcA]; exact hpc2',
                   show prog.ops[stA.vm.pc]! = some (.sbpf (.alu64Reg .sub lo s_lo)) by rw [hpcA]; exact h2,
                   ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64]
        rw [hpcA]; rfl
      have hstepC_f : stepCarry (u128CarryPass prog) sys st2 =
          let cost : Nat := if false then 4 else 3
          let shortVm : Nat → VmState := fun j =>
            { st2.vm with cu := st2.vm.cu - Int64.ofInt j, pc := shortPc j }
          if st2.vm.cu.toInt < (cost : Int) then
            let done := st2.vm.cu.toInt.toNat
            .haltAfter done .outOfCompute (shortVm done) shortVm
          else
            let vm' := { (st2.vm.setReg lo lo').setReg hi hi' with
                         cu := st2.vm.cu - Int64.ofInt cost, pc := st2.vm.pc + 4 }
            .cont (cost - 1) (IrState.clearWins vm') shortVm := by
        rw [hstepC_st2]; dsimp only [stepU128CarryOp]
        simp only [hbr', borrow, shortPc, hi', lo', lo0, slo, hi0, shi]
      apply carry_3or4_sim prog sys n st2 (.u128SubReg lo hi s_lo s_hi .subTestFirst)
        false lo hi lo' hi' shortPc hcu hwf hstepC_f
        stA hstepA (by simp [stA, shortPc, IrState.clearWins, hbr]) rfl rfl rfl
        stB hstepB (by simp [stB, shortPc, IrState.setReg, VmState.setReg, hbr])
        (by simp [stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub2]) rfl rfl
      · intro _ hcuB
        refine ⟨({ stB with vm := { stB.vm with cu := stB.vm.cu - 1 } }).setReg hi (hi0 - shi) (st2.vm.pc + 4),
                ?_, irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (irStateValid_with_cu_pc (irStateValid_init _) _ _) _ _ _) _ _) _ _ _, ?_⟩
        · have hgetHi : stB.vm.regs[hi.toNat]! = hi0 :=
            getElem_bang_set_bang_ne st2.vm.regs lo.toNat hi.toNat lo' (hreg_ne hne_hi_lo)
          have hgetShi : stB.vm.regs[s_hi.toNat]! = shi :=
            getElem_bang_set_bang_ne st2.vm.regs lo.toNat s_hi.toNat lo' (hreg_ne hne_lo_shi.symm)
          unfold stepIr
          simp only [hcuB, show ¬ (stB.vm.pc ≥ prog.numSlots) from hpc3,
                     show prog.ops[stB.vm.pc]! = some (.sbpf (.alu64Reg .sub hi s_hi)) from h3,
                     ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetHi, hgetShi]
          rfl
        · simp only [IrState.setReg, stB, stA, IrState.clearWins, VmState.setReg, int64_sub3, hi', hbr,
                     Bool.false_eq_true, ↓reduceIte,
                     show ∀ z : UInt64, z - 0 = z by intro z; apply UInt64.eq_of_toBitVec_eq; simp]
      · intro hc; cases hc
      · exact hih
    | true =>
      have hbr' : decide ((st2.vm.getReg lo).toNat < (st2.vm.getReg s_lo).toNat) = true := hbr
      let stB := ({ stA with vm := { stA.vm with cu := stA.vm.cu - 1 } }).setReg hi (hi0 - 1) (st2.vm.pc + 2)
      have hstepB : ¬ (stA.vm.cu ≤ 0) → stepIr prog sys stA = .cont stB := by
        intro hcuA
        have hpcA : stA.vm.pc = st2.vm.pc + 1 := by simp [stA, IrState.clearWins, hbr]
        have hdec := stepIr_decOneOp prog sys stA hi op1 hcuA (by rw [hpcA]; exact hpc1) (by rw [hpcA]; exact h1) hdec1
        rw [hdec]; simp only [stB, IrState.setReg, hpcA, Nat.add_assoc]; rfl
      have hstepC_t : stepCarry (u128CarryPass prog) sys st2 =
          let cost : Nat := if true then 4 else 3
          let shortVm : Nat → VmState := fun j =>
            { st2.vm with cu := st2.vm.cu - Int64.ofInt j, pc := shortPc j }
          if st2.vm.cu.toInt < (cost : Int) then
            let done := st2.vm.cu.toInt.toNat
            .haltAfter done .outOfCompute (shortVm done) shortVm
          else
            let vm' := { (st2.vm.setReg lo lo').setReg hi hi' with
                         cu := st2.vm.cu - Int64.ofInt cost, pc := st2.vm.pc + 4 }
            .cont (cost - 1) (IrState.clearWins vm') shortVm := by
        rw [hstepC_st2]; dsimp only [stepU128CarryOp]
        simp only [hbr', borrow, shortPc, hi', lo', lo0, slo, hi0, shi]
      apply carry_3or4_sim prog sys n st2 (.u128SubReg lo hi s_lo s_hi .subTestFirst)
        true lo hi lo' hi' shortPc hcu hwf hstepC_t
        stA hstepA (by simp [stA, shortPc, IrState.clearWins, hbr]) rfl rfl rfl
        stB hstepB (by simp [stB, shortPc, IrState.setReg, VmState.setReg, hbr])
        (by simp [stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub2]) rfl rfl
      · intro hc; cases hc
      · intro _ hcuB
        let stC := ({ stB with vm := { stB.vm with cu := stB.vm.cu - 1 } }).setReg lo lo' (st2.vm.pc + 3)
        have hstepC2 : stepIr prog sys stB = .cont stC := by
          have hgetLo : stB.vm.regs[lo.toNat]! = lo0 :=
            getElem_bang_set_bang_ne st2.vm.regs hi.toNat lo.toNat _ (hreg_ne hne_hi_lo.symm)
          have hgetSlo : stB.vm.regs[s_lo.toNat]! = slo :=
            getElem_bang_set_bang_ne st2.vm.regs hi.toNat s_lo.toNat _ (hreg_ne hne_hi_slo.symm)
          unfold stepIr
          simp only [hcuB, show ¬ (stB.vm.pc ≥ prog.numSlots) from hpc2',
                     show prog.ops[stB.vm.pc]! = some (.sbpf (.alu64Reg .sub lo s_lo)) from h2,
                     ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetLo, hgetSlo]
          rfl
        refine ⟨stC, hstepC2, rfl, by simp [stC, stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub3], rfl, rfl, ?_⟩
        intro hcuC
        refine ⟨({ stC with vm := { stC.vm with cu := stC.vm.cu - 1 } }).setReg hi ((hi0 - 1) - shi) (st2.vm.pc + 4),
                ?_, irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (irStateValid_with_cu_pc (irStateValid_init _) _ _) _ _ _) _ _) _ _ _) _ _) _ _ _, ?_⟩
        · have hgetHi : stC.vm.regs[hi.toNat]! = hi0 - 1 := by
            change ((st2.vm.regs.set! hi.toNat (hi0 - 1)).set! lo.toNat lo')[hi.toNat]! = hi0 - 1
            rw [getElem_bang_set_bang_ne _ lo.toNat hi.toNat _ (hreg_ne hne_hi_lo),
                getElem_bang_set_bang_self st2.vm.regs hi.toNat _ (hlt_regs hi hhi11)]
          have hgetShi : stC.vm.regs[s_hi.toNat]! = shi := by
            change ((st2.vm.regs.set! hi.toNat (hi0 - 1)).set! lo.toNat lo')[s_hi.toNat]! = shi
            rw [getElem_bang_set_bang_ne _ lo.toNat s_hi.toNat _ (hreg_ne hne_lo_shi.symm),
                getElem_bang_set_bang_ne _ hi.toNat s_hi.toNat _ (hreg_ne hne_hi_shi.symm)]
            rfl
          unfold stepIr
          simp only [hcuC, show ¬ (stC.vm.pc ≥ prog.numSlots) from hpc3,
                     show prog.ops[stC.vm.pc]! = some (.sbpf (.alu64Reg .sub hi s_hi)) from h3,
                     ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetHi, hgetShi]
          rfl
        · simp only [IrState.setReg, stC, stB, stA, IrState.clearWins, VmState.setReg, int64_sub4,
                     u64_sub_one_sub_comm, hi', hbr, ↓reduceIte]
          congr 1
          rw [array_set_bang_comm st2.vm.regs (hreg_ne hne_hi_lo) (hi0 - 1) lo', array_set_bang_self]
      · exact hih
  · -- Form 4: `subHiFirst` (`sub hi, s_hi; jge lo, s_lo, +1; dec1 hi; sub lo, s_lo`)
    rename_i hi s_hi jlo jslo off op2 lo s_lo h0 h1 h2 h3
    split at hm
    case isFalse => cases hm
    case isTrue hc =>
    simp only [Option.some.injEq] at hm; subst hm
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hoff1, hjlo⟩, hjslo⟩, hdec2⟩, hlo11⟩, hhi11⟩, hslo11⟩, hshi11⟩,
                   hne_hi_lo⟩, hne_hi_slo⟩, hne_lo_shi⟩, _⟩, _⟩, _⟩ := hc
    subst off jlo jslo
    let lo0 := st2.vm.getReg lo; let slo := st2.vm.getReg s_lo
    let hi0 := st2.vm.getReg hi; let shi := st2.vm.getReg s_hi
    let lo' := lo0 - slo
    let borrow : Bool := decide (lo0.toNat < slo.toNat)
    let hi' := hi0 - shi - (if borrow then (1 : UInt64) else 0)
    let shortPc : Nat → Nat := fun j =>
      if j == 1 then st2.vm.pc + 1
      else if j == 2 then (if borrow then st2.vm.pc + 2 else st2.vm.pc + 3)
      else st2.vm.pc + 3
    let stA := ({ st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } }).setReg hi (hi0 - shi) (st2.vm.pc + 1)
    let stB := IrState.clearWins { stA.vm with cu := stA.vm.cu - 1, pc := if borrow then st2.vm.pc + 2 else st2.vm.pc + 3 }
    have hstepA : stepIr prog sys st2 = .cont stA := by
      unfold stepIr; simp only [hcu, hpc0, h0, ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64]; rfl
    have hstepB : ¬ (stA.vm.cu ≤ 0) → stepIr prog sys stA = .cont stB := by
      intro hcuA
      have hgetLo : stA.vm.regs[lo.toNat]! = lo0 :=
        getElem_bang_set_bang_ne st2.vm.regs hi.toNat lo.toNat _ (hreg_ne hne_hi_lo.symm)
      have hgetSlo : stA.vm.regs[s_lo.toNat]! = slo :=
        getElem_bang_set_bang_ne st2.vm.regs hi.toNat s_lo.toNat _ (hreg_ne hne_hi_slo.symm)
      unfold stepIr
      simp only [hcuA, show ¬ (stA.vm.pc ≥ prog.numSlots) from hpc1,
                 show prog.ops[stA.vm.pc]! = some (.sbpf (.jcc64Reg .ge lo s_lo 1)) from h1,
                 ↓reduceIte, stepSbpfIr, Insn.slots, VmState.getReg, hgetLo, hgetSlo,
                 evalJcc64_ge_eq_not_borrow, jumpTargetPc_one]
      cases hbr : decide (lo0.toNat < slo.toNat)
      · simp only [Bool.not_false, ↓reduceIte, stB, borrow, hbr, Bool.false_eq_true, show stA.vm.pc = st2.vm.pc + 1 from rfl, Nat.add_assoc]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stB, borrow, hbr, show stA.vm.pc = st2.vm.pc + 1 from rfl, Nat.add_assoc]
    apply carry_3or4_sim prog sys n st2 (.u128SubReg lo hi s_lo s_hi .subHiFirst)
      borrow lo hi lo' hi' shortPc hcu hwf hstepC_st2
      stA hstepA rfl rfl rfl rfl
      stB hstepB (by simp [stB, shortPc, IrState.clearWins])
      (by simp [stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub2]) rfl rfl
    · intro hbf hcuB
      refine ⟨({ stB with vm := { stB.vm with cu := stB.vm.cu - 1 } }).setReg lo lo' (st2.vm.pc + 4),
              ?_, irState_setReg_valid (irStateValid_with_cu_pc (irStateValid_init _) _ _) _ _ _, ?_⟩
      · have hgetLo : stB.vm.regs[lo.toNat]! = lo0 :=
          getElem_bang_set_bang_ne st2.vm.regs hi.toNat lo.toNat _ (hreg_ne hne_hi_lo.symm)
        have hgetSlo : stB.vm.regs[s_lo.toNat]! = slo :=
          getElem_bang_set_bang_ne st2.vm.regs hi.toNat s_lo.toNat _ (hreg_ne hne_hi_slo.symm)
        have hpcB : stB.vm.pc = st2.vm.pc + 3 := by simp [stB, IrState.clearWins, hbf]
        unfold stepIr
        simp only [hcuB, show ¬ (stB.vm.pc ≥ prog.numSlots) by rw [hpcB]; exact hpc3,
                   show prog.ops[stB.vm.pc]! = some (.sbpf (.alu64Reg .sub lo s_lo)) by rw [hpcB]; exact h3,
                   ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetLo, hgetSlo]
        simp only [IrState.setReg, hpcB, Nat.add_assoc]; rfl
      · simp only [IrState.setReg, stB, stA, IrState.clearWins, VmState.setReg, int64_sub3, hi', hbf,
                   Bool.false_eq_true, ↓reduceIte,
                   show ∀ z : UInt64, z - 0 = z by intro z; apply UInt64.eq_of_toBitVec_eq; simp]
        congr 1
        exact array_set_bang_comm st2.vm.regs (hreg_ne hne_hi_lo) (hi0 - shi) lo'
    · intro hbt hcuB
      let stC := ({ stB with vm := { stB.vm with cu := stB.vm.cu - 1 } }).setReg hi (hi0 - shi - 1) (st2.vm.pc + 3)
      have hstepC2 : stepIr prog sys stB = .cont stC := by
        have hgetHi : stB.vm.getReg hi = hi0 - shi :=
          vmState_getReg_setReg_self _ hi (hi0 - shi) (hlt_regs hi hhi11)
        have hpcB : stB.vm.pc = st2.vm.pc + 2 := by simp [stB, IrState.clearWins, hbt]
        have hdec := stepIr_decOneOp prog sys stB hi op2 hcuB (by rw [hpcB]; exact hpc2') (by rw [hpcB]; exact h2) hdec2
        rw [hdec, hgetHi]
        simp only [stC, IrState.setReg, hpcB, Nat.add_assoc]
      refine ⟨stC, hstepC2, rfl, by simp [stC, stB, stA, IrState.setReg, IrState.clearWins, VmState.setReg, int64_sub3], rfl, rfl, ?_⟩
      intro hcuC
      refine ⟨({ stC with vm := { stC.vm with cu := stC.vm.cu - 1 } }).setReg lo lo' (st2.vm.pc + 4),
              ?_, irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (irStateValid_with_cu_pc (irStateValid_init _) _ _) _ _ _) _ _) _ _ _, ?_⟩
      · have hgetLo : stC.vm.regs[lo.toNat]! = lo0 := by
          change ((st2.vm.regs.set! hi.toNat (hi0 - shi)).set! hi.toNat (hi0 - shi - 1))[lo.toNat]! = lo0
          rw [array_set_bang_self, getElem_bang_set_bang_ne _ hi.toNat lo.toNat _ (hreg_ne hne_hi_lo.symm)]
          rfl
        have hgetSlo : stC.vm.regs[s_lo.toNat]! = slo := by
          change ((st2.vm.regs.set! hi.toNat (hi0 - shi)).set! hi.toNat (hi0 - shi - 1))[s_lo.toNat]! = slo
          rw [array_set_bang_self, getElem_bang_set_bang_ne _ hi.toNat s_lo.toNat _ (hreg_ne hne_hi_slo.symm)]
          rfl
        unfold stepIr
        simp only [hcuC, show ¬ (stC.vm.pc ≥ prog.numSlots) from hpc3,
                   show prog.ops[stC.vm.pc]! = some (.sbpf (.alu64Reg .sub lo s_lo)) from h3,
                   ↓reduceIte, stepSbpfIr, Insn.slots, evalAlu64, VmState.getReg, hgetLo, hgetSlo]
        rfl
      · simp only [IrState.setReg, stC, stB, stA, IrState.clearWins, VmState.setReg, int64_sub4,
                   array_set_bang_self, hi', hbt, ↓reduceIte]
        congr 1
        exact array_set_bang_comm st2.vm.regs (hreg_ne hne_hi_lo) (hi0 - shi - 1) lo'
    · exact hih
  · cases hm

/-- **Universal `u128CarryPass` Soundness Theorem (`u128CarryPass_sound`):**
    For ALL IR programs `prog`, ALL well-formed syscall handlers `sys`, ALL fuel `fuel`,
    and ALL architectural VM states `st` (`RegsWf st`), executing `u128CarryPass prog`
    produces the EXACT same observable outcome (`ExitCode`, `pc`, remaining Solana consensus
    `cu`, `frames`, `mem`, and `r0` on `.ok`) as `runIrFuel prog`! -/
theorem u128CarryPass_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runCarryFuel (u128CarryPass prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  suffices hstrong : ∀ (bound fuel : Nat) (st1 st2 : IrState),
      fuel ≤ bound → IrStateValid st1 → IrStateValid st2 → st1.vm = st2.vm → RegsWf st2.vm →
      OutcomeObsEq (runCarryState (u128CarryPass prog) sys fuel st1) (runIrState prog sys fuel st2) from
    hstrong fuel fuel { vm := st } { vm := st } (Nat.le_refl _) (irStateValid_init st) (irStateValid_init st) rfl hwf
  intro bound
  induction bound with
  | zero =>
    intro fuel st1 st2 hle _ _ hvm _
    have h0 : fuel = 0 := by omega
    subst h0; simp [runCarryState, runIrState, hvm]; exact OutcomeObsEq.refl _
  | succ b ih =>
    intro fuel st1 st2 hle hv1 hv2 hvm hwf
    cases fuel with
    | zero => simp [runCarryState, runIrState, hvm]; exact OutcomeObsEq.refl _
    | succ n =>
      have hih : ∀ (m : Nat) (s1 s2 : IrState), m ≤ n → IrStateValid s1 → IrStateValid s2 →
          s1.vm = s2.vm → RegsWf s2.vm →
          OutcomeObsEq (runCarryState (u128CarryPass prog) sys m s1) (runIrState prog sys m s2) :=
        fun m s1 s2 hm hs1 hs2 hvms hwfs => ih m s1 s2 (by omega) hs1 hs2 hvms hwfs
      by_cases hcu : st2.vm.cu ≤ 0
      · simp [runCarryState, runIrState, stepCarry, stepIr, hvm, hcu]
        exact OutcomeObsEq.refl _
      · by_cases hpc : st2.vm.pc ≥ prog.numSlots
        · have hpc' : st2.vm.pc ≥ (u128CarryPass prog).numSlots := by
            simp only [u128CarryPass]; exact hpc
          simp [runCarryState, runIrState, stepCarry, stepIr, hvm, hcu, hpc, hpc']
          exact OutcomeObsEq.refl _
        · rcases u128CarryPass_slot_spec prog st2.vm.pc with hbase | ⟨cop, hm, hcop⟩
          · cases hop : prog.ops[st2.vm.pc]! with
            | none =>
              have hpc' : ¬ (st2.vm.pc ≥ (u128CarryPass prog).numSlots) := by
                simp only [u128CarryPass]; exact hpc
              have hnone' : (u128CarryPass prog).ops[st2.vm.pc]! = none := by
                rw [hbase, hop]; rfl
              simp [runCarryState, runIrState, stepCarry, stepIr, hvm, hcu, hpc, hpc', hop, hnone']
              exact OutcomeObsEq.refl _
            | some op =>
              have hcu1 : ¬ (st1.vm.cu ≤ 0) := by rw [hvm]; exact hcu
              have hpc1 : ¬ (st1.vm.pc ≥ (u128CarryPass prog).numSlots) := by
                simp only [u128CarryPass]; rw [hvm]; exact hpc
              have hbase1 : (u128CarryPass prog).ops[st1.vm.pc]! = some (.base op) := by
                rw [hvm, hbase, hop]; rfl
              have hstep_base : stepCarry (u128CarryPass prog) sys st1 =
                  ofIrOutcomeCarry st1 (stepIr prog sys st1) := by
                have hpc_s1 : ¬ (st1.vm.pc ≥ prog.numSlots) := by rw [hvm]; exact hpc
                have hop_s1 : prog.ops[st1.vm.pc]! = some op := by rw [hvm]; exact hop
                unfold stepCarry
                simp only [hcu1, hpc1, hbase1, ↓reduceIte]
                exact stepCarryBaseOp_eq_stepIr (u128CarryPass prog) prog sys rfl rfl
                  (u128CarryPass_isNone_eq prog) op st1 hcu1 hpc_s1 hop_s1
              have hsame := stepIr_same_op_eq (prog1 := prog) (prog2 := prog) sys rfl rfl
                (fun _ => rfl) hv1 hv2 hvm (by rw [hvm])
              unfold runCarryState runIrState
              rw [hstep_base]
              cases h1 : stepIr prog sys st1 with
              | halt c1 vm1 =>
                cases h2 : stepIr prog sys st2 with
                | halt c2 vm2 =>
                  simp only [h1, h2] at hsame; rcases hsame with ⟨rfl, rfl⟩
                  exact OutcomeObsEq.refl _
                | cont _ | contFused2 _ => simp only [h1, h2] at hsame
              | cont st1' =>
                cases h2 : stepIr prog sys st2 with
                | cont st2' =>
                  simp only [h1, h2] at hsame
                  simp only [ofIrOutcomeCarry, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
                  exact hih n st1' st2' (Nat.le_refl _)
                    ((stepIr_preserves_valid prog sys hv1).1 h1)
                    ((stepIr_preserves_valid prog sys hv2).1 h2)
                    hsame ((stepIr_preserves_regsWf prog hsys hwf).1 h2)
                | halt _ _ | contFused2 _ => simp only [h1, h2] at hsame
              | contFused2 st1' =>
                cases h2 : stepIr prog sys st2 with
                | contFused2 st2' =>
                  simp only [h1, h2] at hsame
                  simp only [ofIrOutcomeCarry]
                  cases n with
                  | zero => simp [hvm]; exact OutcomeObsEq.refl _
                  | succ m =>
                    simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega]
                    exact hih m st1' st2' (by omega)
                      ((stepIr_preserves_valid prog sys hv1).2 h1)
                      ((stepIr_preserves_valid prog sys hv2).2 h2)
                      hsame ((stepIr_preserves_regsWf prog hsys hwf).2 h2)
                | halt _ _ | cont _ => simp only [h1, h2] at hsame
          · exact tryMatchU128Carry_sim prog sys n st1 st2 cop hv1 hv2 hvm hwf hcu hm hcop hih

/-- **Composed Space-Age 1-Pass Optimizer (`spaceAgeOptimize`):**
    `liftSbpf >>> normalizeAffineMemOrigins >>> peephole >>> windowedRce >>> dynamicFrame >>> u128CarryPass`! -/
def spaceAgeOptimize (prog : VerifiedProgram) : CarryProg :=
  u128CarryPass (optimizeIr (normalizeAffineMemOrigins (liftSbpf prog)))

/-- **Crown Composed Soundness Theorem (`spaceAgeOptimize_sound`):**
    For ALL sBPF v0..v3 programs `prog`, ALL PC-preserving syscall handlers `sys`, ALL fuel
    `fuel`, and ALL initial VM states `st` at `prog.entryPc` with empty call stack,
    `spaceAgeOptimize prog` produces the EXACT same `ExitCode`, Solana consensus `cu`,
    `GuestMem`, `frames`, `pc`, and return value `r0` (`OutcomeObsEq`) as `Sbpf.runFuel prog`! -/
theorem spaceAgeOptimize_sound (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallPcWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    (hentry : st.pc = prog.entryPc) (hframes : st.frames = #[]) :
    OutcomeObsEq (runCarryFuel (spaceAgeOptimize prog) sys fuel st)
                 (Sbpf.runFuel prog sys fuel st) := by
  unfold spaceAgeOptimize
  have h1 := u128CarryPass_sound (optimizeIr (normalizeAffineMemOrigins (liftSbpf prog)))
    hsys.toSyscallWf fuel st hwf
  have h2 := optimizeIr_sound (normalizeAffineMemOrigins (liftSbpf prog))
    hsys.toSyscallWf fuel st hwf
  have h3 := normalizeAffineMemOrigins_sound (liftSbpf prog) hsys fuel st hwf hentry hframes
  rw [liftSbpf_exact] at h3
  rw [h3] at h2
  exact h1.trans h2

end U128CarryPass

/-! ## Section 4: ARMv8-A Hardware Realization Over Vendored `LNSym` (`ADDS+ADC` / `SUBS+SBC` + Branchless Exact CU) -/

section Arm64U128Hardware

open BitVec
open Trjitt.Tactics.LnsymSim

/-! ### 4.1 Certified 32-Bit ARMv8-A Word Encoders (`ADDS`, `SUBS`, `ADC`, `SBC`, `SUB`) -/

/-- `ADDS Xd, Xn, Xm` (`sf=1, op=0, S=1, shift=LSL #0`, `0xAB000000`). -/
def encodeAdds64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xab000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUBS Xd, Xn, Xm` (`sf=1, op=1, S=1, shift=LSL #0`, `0xEB000000`). -/
def encodeSubs64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xeb000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADC Xd, Xn, Xm` (`sf=1, op=0, S=0`, `0x9A000000`, preserves `PSTATE.C`!). -/
def encodeAdc64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9a000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SBC Xd, Xn, Xm` (`sf=1, op=1, S=0`, `0xDA000000`, preserves `PSTATE.C`!). -/
def encodeSbc64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xda000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUB Xd, Xn, Xm` (`sf=1, op=1, S=0, shift=LSL #0`, `0xCB000000`, preserves `PSTATE.C`!). -/
def encodeSubReg64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xcb000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SUB Xd, Xn, #imm12` (`sf=1, op=1, S=0, sh=0`, `0xD1000000`, preserves `PSTATE.C`!). -/
def encodeSubImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  0xd1000000#32 ||| (imm12.setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- Universal `LNSym.decode_raw_inst` certification for `ADDS Xd, Xn, Xm`. -/
theorem decode_encodeAdds64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeAdds64 rd rn rm) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 0#1, S := 1#1, shift := 0#2, Rm := rm, imm6 := 0#6, Rn := rn, Rd := rd })) := by
  unfold encodeAdds64
  trjitt_lnsym_decode

/-- Universal `LNSym.decode_raw_inst` certification for `SUBS Xd, Xn, Xm`. -/
theorem decode_encodeSubs64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSubs64 rd rn rm) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 1#1, shift := 0#2, Rm := rm, imm6 := 0#6, Rn := rn, Rd := rd })) := by
  unfold encodeSubs64
  trjitt_lnsym_decode

/-- Universal `LNSym.decode_raw_inst` certification for `ADC Xd, Xn, Xm` (`0x9A000000`). -/
theorem decode_encodeAdc64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeAdc64 rd rn rm) =
      some (.DPR (.Add_sub_carry
        { sf := 1#1, op := 0#1, S := 0#1, Rm := rm, Rn := rn, Rd := rd })) := by
  unfold encodeAdc64
  trjitt_lnsym_decode

/-- Universal `LNSym.decode_raw_inst` certification for `SBC Xd, Xn, Xm` (`0xDA000000`). -/
theorem decode_encodeSbc64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSbc64 rd rn rm) =
      some (.DPR (.Add_sub_carry
        { sf := 1#1, op := 1#1, S := 0#1, Rm := rm, Rn := rn, Rd := rd })) := by
  unfold encodeSbc64
  trjitt_lnsym_decode

/-- Universal `LNSym.decode_raw_inst` certification for `SUB Xd, Xn, Xm`. -/
theorem decode_encodeSubReg64 (rd rn rm : BitVec 5) :
    decode_raw_inst (encodeSubReg64 rd rn rm) =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 0#1, shift := 0#2, Rm := rm, imm6 := 0#6, Rn := rn, Rd := rd })) := by
  unfold encodeSubReg64
  trjitt_lnsym_decode

/-- Universal `LNSym.decode_raw_inst` certification for `SUB Xd, Xn, #imm12`. -/
theorem decode_encodeSubImm64 (rd rn : BitVec 5) (imm12 : BitVec 12) :
    decode_raw_inst (encodeSubImm64 rd rn imm12) =
      some (.DPI (.Add_sub_imm
        { sf := 1#1, op := 1#1, S := 0#1, sh := 0#1, imm12 := imm12, Rn := rn, Rd := rd })) := by
  unfold encodeSubImm64
  trjitt_lnsym_decode

/-! ### 4.2 Pure-Kernel `AddWithCarry` Carry/Borrow Identities (Zero `bv_decide`) -/

private theorem bv1_cases (c : BitVec 1) : c = 0#1 ∨ c = 1#1 := by
  have hlt : c.toNat < 2 := c.isLt
  rcases (show c.toNat = 0 ∨ c.toNat = 1 by omega) with h | h
  · left; exact BitVec.eq_of_toNat_eq (by simp [h])
  · right; exact BitVec.eq_of_toNat_eq (by simp [h])

/-- Pure-kernel carry-out characterization of ARMv8-A `ADDS` (`AddWithCarry x y 0#1`):
    `PSTATE.C = 1#1` iff `2^n ≤ x.toNat + y.toNat` (unsigned carry out). -/
theorem addWithCarry_add_c_eq {n : Nat} (x y : BitVec n) :
    (AddWithCarry x y 0#1).snd.c = if decide (2 ^ n ≤ x.toNat + y.toNat) then 1#1 else 0#1 := by
  unfold AddWithCarry make_pstate
  dsimp only
  have hx : x.toNat < 2 ^ n := x.isLt
  have hy : y.toNat < 2 ^ n := y.isLt
  have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have h0 : (BitVec.zeroExtend (n + 1) 0#1).toNat = 0 := by simp
  have hxm : (BitVec.zeroExtend (n + 1) x).toNat = x.toNat := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hym : (BitVec.zeroExtend (n + 1) y).toNat = y.toNat := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hus : (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y +
      BitVec.zeroExtend (n + 1) 0#1).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hxm, hym, h0, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hres : (BitVec.zeroExtend (n + 1) (BitVec.zeroExtend n
      (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y +
        BitVec.zeroExtend (n + 1) 0#1))).toNat = (x.toNat + y.toNat) % 2 ^ n := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hus]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (x.toNat + y.toNat) (Nat.two_pow_pos n); omega)
  have heq_iff :
      (BitVec.zeroExtend (n + 1) (BitVec.zeroExtend n
        (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y +
          BitVec.zeroExtend (n + 1) 0#1)) =
        BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y +
          BitVec.zeroExtend (n + 1) 0#1) ↔
      x.toNat + y.toNat < 2 ^ n := by
    rw [← BitVec.toNat_inj, hres, hus]
    constructor
    · intro h
      have hlt := Nat.mod_lt (x.toNat + y.toNat) (Nat.two_pow_pos n)
      omega
    · intro h; exact Nat.mod_eq_of_lt h
  by_cases hcar : 2 ^ n ≤ x.toNat + y.toNat
  · have hneq : ¬ (BitVec.zeroExtend (n + 1) (BitVec.zeroExtend n
        (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y +
          BitVec.zeroExtend (n + 1) 0#1)) =
        BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y +
          BitVec.zeroExtend (n + 1) 0#1) := fun h => by have := heq_iff.mp h; omega
    simp only [hneq, hcar, ↓reduceIte, decide_true]
  · have heq := heq_iff.mpr (by omega)
    simp only [heq, hcar, ↓reduceIte, decide_false, Bool.false_eq_true]

/-- Pure-kernel borrow-out characterization of ARMv8-A `SUBS` (`AddWithCarry x (~~~y) 1#1`):
    `PSTATE.C = 0#1` iff `x.toNat < y.toNat` (unsigned borrow), `1#1` otherwise (`¬ borrow`). -/
theorem addWithCarry_sub_c_eq {n : Nat} (x y : BitVec n) :
    (AddWithCarry x (~~~y) 1#1).snd.c = if decide (x.toNat < y.toNat) then 0#1 else 1#1 := by
  have hc := addWithCarry_sub_c_iff x y
  rcases bv1_cases (AddWithCarry x (~~~y) 1#1).snd.c with h0 | h1
  · rw [h0]
    have hnotle : ¬ (y ≤ x) := fun hle => by have := hc.mpr hle; rw [h0] at this; exact absurd this (by decide)
    have hlt : x.toNat < y.toNat := by rw [BitVec.le_def] at hnotle; omega
    simp [hlt]
  · rw [h1]
    have hle : y ≤ x := hc.mp h1
    have hnotlt : ¬ (x.toNat < y.toNat) := by rw [BitVec.le_def] at hle; omega
    simp [hnotlt]

/-- Pure-kernel `ADC` arithmetic value (`AddWithCarry x y c`). -/
theorem fst_addWithCarry_adc {n : Nat} (x y : BitVec n) (c : BitVec 1) :
    (AddWithCarry x y c).fst = x + y + (if c = 1#1 then 1#n else 0#n) := by
  rcases bv1_cases c with rfl | rfl
  · simp [fst_AddWithCarry_eq_add]
  · simp only [↓reduceIte, AddWithCarry]
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ n := x.isLt
    have hy : y.toNat < 2 ^ n := y.isLt
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : (BitVec.zeroExtend (n + 1) 1#1).toNat = 1 := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : 1 % 2 ^ 1 = 1 := by decide
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hxm : (BitVec.zeroExtend (n + 1) x).toNat = x.toNat := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have hym : (BitVec.zeroExtend (n + 1) y).toNat = y.toNat := by
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y +
        BitVec.zeroExtend (n + 1) 1#1).toNat = x.toNat + y.toNat + 1 := by
      have hxy : (BitVec.zeroExtend (n + 1) x + BitVec.zeroExtend (n + 1) y).toNat = x.toNat + y.toNat := by
        rw [BitVec.toNat_add, hxm, hym]; exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add, hxy, h1]; exact Nat.mod_eq_of_lt (by omega)
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hsum,
               BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

/-- Pure-kernel `SBC` arithmetic value (`AddWithCarry x (~~~y) c`). -/
theorem fst_addWithCarry_sbc {n : Nat} (x y : BitVec n) (c : BitVec 1) :
    (AddWithCarry x (~~~y) c).fst = x - y - (if c = 0#1 then 1#n else 0#n) := by
  rcases bv1_cases c with rfl | rfl
  · simp only [↓reduceIte, fst_AddWithCarry_eq_add]
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ n := x.isLt
    have hy : y.toNat < 2 ^ n := y.isLt
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    by_cases hn0 : n = 0
    · subst hn0; simp [Nat.mod_one]
    · have h2 : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n); simpa using this
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ n), Nat.add_mod_mod]
      have heq : 2 ^ n - 1 + (2 ^ n - y.toNat + x.toNat) = 2 ^ n + (x.toNat + (2 ^ n - 1 - y.toNat)) := by omega
      rw [heq, Nat.add_mod_left]
  · simp only [show ¬ ((1#1 : BitVec 1) = 0#1) by decide, ↓reduceIte, BitVec.sub_zero,
               fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-! ### 4.3 Unmodified `LNSym.stepi` Lemmas (`ADDS`, `SUBS`, `ADC`, `SBC`, `SUB`) -/

private theorem r_flag_c_write_pstate (ps : PState) (s : ArmState) :
    r (.FLAG .C) (write_pstate ps s) = ps.c := by
  simp [write_pstate, r_of_w_same, r_of_w_different]

private theorem r_gpr_write_pstate (reg : BitVec 5) (ps : PState) (s : ArmState) :
    r (.GPR reg) (write_pstate ps s) = r (.GPR reg) s := by
  simp [write_pstate, r_of_w_different]

private theorem r_pc_write_pstate (ps : PState) (s : ArmState) :
    r .PC (write_pstate ps s) = r .PC s := by
  simp [write_pstate, r_of_w_different]

private theorem r_err_write_pstate (ps : PState) (s : ArmState) :
    r .ERR (write_pstate ps s) = r .ERR s := by
  simp [write_pstate, r_of_w_different]

private theorem fetch_inst_write_pstate (addr : BitVec 64) (ps : PState) (s : ArmState) :
    fetch_inst addr (write_pstate ps s) = fetch_inst addr s := by
  simp [write_pstate, fetch_inst_of_w]

private theorem r_flag_c_w_gpr (reg : BitVec 5) (v : BitVec 64) (s : ArmState) :
    r (.FLAG .C) (w (.GPR reg) v s) = r (.FLAG .C) s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_flag_c_w_pc (v : BitVec 64) (s : ArmState) :
    r (.FLAG .C) (w .PC v s) = r (.FLAG .C) s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_gpr_w_pc (reg : BitVec 5) (v : BitVec 64) (s : ArmState) :
    r (.GPR reg) (w .PC v s) = r (.GPR reg) s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_pc_w_gpr (reg : BitVec 5) (v : BitVec 64) (s : ArmState) :
    r .PC (w (.GPR reg) v s) = r .PC s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_err_w_gpr (reg : BitVec 5) (v : BitVec 64) (s : ArmState) :
    r .ERR (w (.GPR reg) v s) = r .ERR s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_err_w_pc (v : BitVec 64) (s : ArmState) :
    r .ERR (w .PC v s) = r .ERR s :=
  r_of_w_different (fun h => StateField.noConfusion h)

private theorem r_gpr_w_gpr_ne {r1 r2 : BitVec 5} (hne : r1 ≠ r2) (v : BitVec 64) (s : ArmState) :
    r (.GPR r1) (w (.GPR r2) v s) = r (.GPR r1) s :=
  r_of_w_different (fun h => hne (StateField.GPR.inj h))

private theorem bv64_add_4_add (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 k) + 4#64 = base + BitVec.ofNat 64 (k + 4) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Single-step `LNSym.stepi` semantics of `ADDS Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeAdds64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeAdds64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + r (.GPR rm) s)
        (write_pstate (AddWithCarry (r (.GPR rn) s) (r (.GPR rm) s) 0#1).snd
          (w .PC (addr + 4#64) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeAdds64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have hrn' : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rn s = r (.GPR rn) s := by
    show read_gpr_zr 64 rn s = r (.GPR rn) s; simp [read_gpr_zr, read_gpr, hrn]
  have hrm' : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rm s = r (.GPR rm) s := by
    show read_gpr_zr 64 rm s = r (.GPR rm) s; simp [read_gpr_zr, read_gpr, hrm]
  have hwr : ∀ (v : BitVec (32 <<< (1#1 : BitVec 1).toNat)) (st : ArmState),
      write_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st
    simp [write_gpr_zr, write_gpr, hrd]
  simp only [show ¬ ((0#2 : BitVec 2) = 0b11#2) by decide,
             show ¬ ((1#1 : BitVec 1) = 0#1) by decide,
             show ¬ ((0#1 : BitVec 1) = 1#1) by decide,
             false_and, ↓reduceIte, hrn', hrm', hwr,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             show (0 : BitVec 1) = 0#1 from rfl,
             fst_AddWithCarry_eq_add, write_pc, read_pc, hpc]

/-- Single-step `LNSym.stepi` semantics of `SUBS Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`). -/
theorem stepi_encodeSubs64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeSubs64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - r (.GPR rm) s)
        (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~r (.GPR rm) s) 1#1).snd
          (w .PC (addr + 4#64) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeSubs64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have hrn' : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rn s = r (.GPR rn) s := by
    show read_gpr_zr 64 rn s = r (.GPR rn) s; simp [read_gpr_zr, read_gpr, hrn]
  have hrm' : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rm s = r (.GPR rm) s := by
    show read_gpr_zr 64 rm s = r (.GPR rm) s; simp [read_gpr_zr, read_gpr, hrm]
  have hwr : ∀ (v : BitVec (32 <<< (1#1 : BitVec 1).toNat)) (st : ArmState),
      write_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st
    simp [write_gpr_zr, write_gpr, hrd]
  simp only [show ¬ ((0#2 : BitVec 2) = 0b11#2) by decide,
             show ¬ ((1#1 : BitVec 1) = 0) by decide,
             false_and, ↓reduceIte, hrn', hrm', hwr,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             show (1 : BitVec 1) = 1#1 from rfl,
             fst_AddWithCarry_eq_sub_neg, BitVec.not_not, write_pc, read_pc, hpc]

/-- Single-step `LNSym.stepi` semantics of `ADC Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`, preserves `PSTATE.C`!). -/
theorem stepi_encodeAdc64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeAdc64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s + r (.GPR rm) s + if r (.FLAG .C) s = 1#1 then 1#64 else 0#64)
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeAdc64 rd rn rm)]
  show write_gpr_zr 64 rd
      (AddWithCarry (read_gpr_zr 64 rn s) (read_gpr_zr 64 rm s) (read_flag PFlag.C s)).fst
      (write_pc (read_pc s + 4#64) s) = _
  simp only [read_gpr_zr, read_gpr, write_gpr_zr, write_gpr, ne_eq, hrd, hrn, hrm,
             not_false_eq_true, ↓reduceIte, read_flag, read_pc, write_pc, hpc,
             fst_addWithCarry_adc, BitVec.setWidth_eq]

/-- Single-step `LNSym.stepi` semantics of `ADC Xd, XZR, XZR` (`rd ≠ 31#5`):
    extracts `PSTATE.C ∈ {0, 1}` into `Xd` in 1 instruction with ZERO branches and preserving flags! -/
theorem stepi_encodeAdc64_xzr (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (hrd : rd ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeAdc64 rd 31#5 31#5)) :
    stepi s =
      w (.GPR rd) (if r (.FLAG .C) s = 1#1 then 1#64 else 0#64) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeAdc64 rd 31#5 31#5)]
  show write_gpr_zr 64 rd
      (AddWithCarry (read_gpr_zr 64 31#5 s) (read_gpr_zr 64 31#5 s) (read_flag PFlag.C s)).fst
      (write_pc (read_pc s + 4#64) s) = _
  simp only [read_gpr_zr, write_gpr_zr, write_gpr, ne_eq, hrd, not_false_eq_true,
             not_true_eq_false, ↓reduceIte, read_flag, read_pc, write_pc, hpc,
             fst_addWithCarry_adc, BitVec.zero_add, BitVec.setWidth_eq]

/-- Single-step `LNSym.stepi` semantics of `SBC Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`, preserves `PSTATE.C`!). -/
theorem stepi_encodeSbc64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeSbc64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - r (.GPR rm) s - if r (.FLAG .C) s = 0#1 then 1#64 else 0#64)
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeSbc64 rd rn rm)]
  show write_gpr_zr 64 rd
      (AddWithCarry (read_gpr_zr 64 rn s) (~~~(read_gpr_zr 64 rm s)) (read_flag PFlag.C s)).fst
      (write_pc (read_pc s + 4#64) s) = _
  simp only [read_gpr_zr, read_gpr, write_gpr_zr, write_gpr, ne_eq, hrd, hrn, hrm,
             not_false_eq_true, ↓reduceIte, read_flag, read_pc, write_pc, hpc,
             fst_addWithCarry_sbc, BitVec.setWidth_eq]

/-- Single-step `LNSym.stepi` semantics of `SBC Xd, Xn, XZR` (`rd, rn ≠ 31#5`):
    zero-scratch branchless borrow subtraction `Xd := Xn - (if C = 0 then 1 else 0)`! -/
theorem stepi_encodeSbc64_xzr (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeSbc64 rd rn 31#5)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - if r (.FLAG .C) s = 0#1 then 1#64 else 0#64)
        (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeSbc64 rd rn 31#5)]
  show write_gpr_zr 64 rd
      (AddWithCarry (read_gpr_zr 64 rn s) (~~~(read_gpr_zr 64 31#5 s)) (read_flag PFlag.C s)).fst
      (write_pc (read_pc s + 4#64) s) = _
  simp only [read_gpr_zr, read_gpr, write_gpr_zr, write_gpr, ne_eq, hrd, hrn, not_false_eq_true,
             not_true_eq_false, ↓reduceIte, read_flag, read_pc, write_pc, hpc,
             fst_addWithCarry_sbc, BitVec.sub_zero, BitVec.setWidth_eq]

/-- Single-step `LNSym.stepi` semantics of `SUB Xd, Xn, Xm` (`rd, rn, rm ≠ 31#5`, preserves `PSTATE.C`!). -/
theorem stepi_encodeSubReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeSubReg64 rd rn rm)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeSubReg64 rd rn rm)]
  dsimp only [exec_inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg]
  have hrn' : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rn s = r (.GPR rn) s := by
    show read_gpr_zr 64 rn s = r (.GPR rn) s; simp [read_gpr_zr, read_gpr, hrn]
  have hrm' : read_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rm s = r (.GPR rm) s := by
    show read_gpr_zr 64 rm s = r (.GPR rm) s; simp [read_gpr_zr, read_gpr, hrm]
  have hwr : ∀ (v : BitVec (32 <<< (1#1 : BitVec 1).toNat)) (st : ArmState),
      write_gpr_zr (32 <<< (1#1 : BitVec 1).toNat) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st
    simp [write_gpr_zr, write_gpr, hrd]
  simp only [show ¬ ((0#2 : BitVec 2) = 0b11#2) by decide,
             show ¬ ((1#1 : BitVec 1) = 0) by decide,
             show ¬ ((0#1 : BitVec 1) = 1#1) by decide,
             false_and, ↓reduceIte, hrn', hrm', hwr,
             BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero,
             show (1 : BitVec 1) = 1#1 from rfl,
             fst_AddWithCarry_eq_sub_neg, BitVec.not_not, write_pc, read_pc, hpc]

/-- Single-step `LNSym.stepi` semantics of `SUB Xd, Xn, #imm12` (`rd ≠ 31#5`, preserves `PSTATE.C`!).
    No `rn ≠ 31#5` side condition: the immediate form reads `Xn` via `read_gpr` (register 31 is
    `SP`, not `XZR`), which is exactly `r (.GPR rn) s` for every `rn`. -/
theorem stepi_encodeSubImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (hrd : rd ≠ 31#5)
    (herr : r .ERR s = .None) (hpc : r .PC s = addr)
    (hfetch : fetch_inst addr s = some (encodeSubImm64 rd rn imm12)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - (0#52 ++ imm12)) (w .PC (addr + 4#64) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hfetch (decode_encodeSubImm64 rd rn imm12)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  simp only [show ¬ ((0#1 : BitVec 1) = 1#1) by decide, hrd, false_and, ↓reduceIte]
  show write_gpr_zr 64 rd
      (AddWithCarry (read_gpr 64 rn s) (BitVec.zeroExtend 64 (~~~(0#52 ++ imm12))) 1#1).fst
      (write_pc (read_pc s + 4#64) s) = _
  simp only [read_gpr, write_gpr_zr, write_gpr, ne_eq, hrd, not_false_eq_true, ↓reduceIte,
             read_pc, write_pc, hpc, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq,
             fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-! ### 4.4 Certified Multi-Step ARMv8-A Branchless `u128` + Exact Solana CU Sequences (`LNSym.run`) -/

/-- 2-instruction branchless ARMv8-A `u128` addition: `ADDS X_lo, X_lo, X_slo; ADC X_hi, X_hi, X_shi`. -/
def arm64U128AddWords (rLo rHi rSlo rShi : BitVec 5) : List (BitVec 32) :=
  [encodeAdds64 rLo rLo rSlo, encodeAdc64 rHi rHi rShi]

/-- 5-instruction 100%-branchless ARMv8-A `u128` addition WITH bit-exact data-dependent
    Solana consensus CU metering (`cu' = cu - (3 + carry)`):
    `ADDS X_lo, X_lo, X_slo; ADC X_hi, X_hi, X_shi; SUB X_cu, X_cu, #3; ADC X_tmp, XZR, XZR; SUB X_cu, X_cu, X_tmp`. -/
def arm64U128AddExactCuWords (rLo rHi rSlo rShi rCu rTmp : BitVec 5) : List (BitVec 32) :=
  [ encodeAdds64 rLo rLo rSlo,
    encodeAdc64 rHi rHi rShi,
    encodeSubImm64 rCu rCu 3#12,
    encodeAdc64 rTmp 31#5 31#5,
    encodeSubReg64 rCu rCu rTmp ]

/-- 2-instruction branchless ARMv8-A `u128` subtraction: `SUBS X_lo, X_lo, X_slo; SBC X_hi, X_hi, X_shi`. -/
def arm64U128SubWords (rLo rHi rSlo rShi : BitVec 5) : List (BitVec 32) :=
  [encodeSubs64 rLo rLo rSlo, encodeSbc64 rHi rHi rShi]

/-- 4-instruction ZERO-SCRATCH 100%-branchless ARMv8-A `u128` subtraction WITH bit-exact
    data-dependent Solana consensus CU metering (`cu' = cu - (3 + borrow)`):
    `SUBS X_lo, X_lo, X_slo; SBC X_hi, X_hi, X_shi; SUB X_cu, X_cu, #3; SBC X_cu, X_cu, XZR`! -/
def arm64U128SubExactCuWords (rLo rHi rSlo rShi rCu : BitVec 5) : List (BitVec 32) :=
  [ encodeSubs64 rLo rLo rSlo,
    encodeSbc64 rHi rHi rShi,
    encodeSubImm64 rCu rCu 3#12,
    encodeSbc64 rCu rCu 31#5 ]

/-- 3-instruction block-batched ZERO-SCRATCH ARMv8-A `u128` subtraction (after static block `-3` CU):
    `SUBS X_lo, X_lo, X_slo; SBC X_hi, X_hi, X_shi; SBC X_cu, X_cu, XZR` (`cu' = cu - borrow`)! -/
def arm64U128SubBatchedCuWords (rLo rHi rSlo rShi rCu : BitVec 5) : List (BitVec 32) :=
  [ encodeSubs64 rLo rLo rSlo,
    encodeSbc64 rHi rHi rShi,
    encodeSbc64 rCu rCu 31#5 ]

/-- **ARMv8-A `LNSym` `ADDS+ADC` Soundness (`run2_arm64_u128Add_sound`):**
    Executing `ADDS X_lo, X_lo, X_slo; ADC X_hi, X_hi, X_shi` over unmodified `LNSym.run 2 s`
    computes the exact 2-limb 128-bit sum `(lo', hi')` of the 4-instruction sBPF carry diamond
    AND preserves `PSTATE.C = carry` with ZERO branches! -/
theorem run2_arm64_u128Add_sound (s : ArmState) (base : BitVec 64)
    (rLo rHi rSlo rShi : BitVec 5)
    (hLo : rLo ≠ 31#5) (hHi : rHi ≠ 31#5) (hSlo : rSlo ≠ 31#5) (hShi : rShi ≠ 31#5)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (herr : r .ERR s = .None) (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (arm64U128AddWords rLo rHi rSlo rShi)) :
    let s' := run 2 s
    let lo0 := r (.GPR rLo) s
    let hi0 := r (.GPR rHi) s
    let slo := r (.GPR rSlo) s
    let shi := r (.GPR rShi) s
    let carry := decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
    r .ERR s' = .None ∧
    r .PC s' = base + 8#64 ∧
    r (.GPR rLo) s' = lo0 + slo ∧
    r (.GPR rHi) s' = hi0 + shi + (if carry then 1#64 else 0#64) ∧
    r (.FLAG .C) s' = (if carry then 1#1 else 0#1) ∧
    (∀ rx : BitVec 5, rx ≠ rLo → rx ≠ rHi → r (.GPR rx) s' = r (.GPR rx) s) ∧
    s'.mem = s.mem := by
  have hf0 : fetch_inst base s = some (encodeAdds64 rLo rLo rSlo) := by
    simpa [arm64U128AddWords] using hprog.fetch_at 0 (by simp [arm64U128AddWords])
  have hf1 : fetch_inst (base + 4#64) s = some (encodeAdc64 rHi rHi rShi) := by
    simpa [arm64U128AddWords] using hprog.fetch_at 1 (by simp [arm64U128AddWords])
  have hs1 : stepi s = w (.GPR rLo) (r (.GPR rLo) s + r (.GPR rSlo) s)
      (write_pstate (AddWithCarry (r (.GPR rLo) s) (r (.GPR rSlo) s) 0#1).snd
        (w .PC (base + 4#64) s)) :=
    stepi_encodeAdds64 s base rLo rLo rSlo hLo hLo hSlo herr hpc hf0
  let s1 := stepi s
  replace hs1 : s1 = _ := hs1
  have hs1_err : r .ERR s1 = .None := by
    rw [hs1, r_err_w_gpr, r_err_write_pstate, r_err_w_pc, herr]
  have hs1_pc : r .PC s1 = base + 4#64 := by
    rw [hs1, r_pc_w_gpr, r_pc_write_pstate, r_of_w_same]
  have hs1_f1 : fetch_inst (base + 4#64) s1 = some (encodeAdc64 rHi rHi rShi) := by
    rw [hs1, fetch_inst_of_w, fetch_inst_write_pstate, fetch_inst_of_w, hf1]
  have hs1_hi : r (.GPR rHi) s1 = r (.GPR rHi) s := by
    rw [hs1, r_gpr_w_gpr_ne hneLoHi.symm, r_gpr_write_pstate, r_gpr_w_pc]
  have hs1_shi : r (.GPR rShi) s1 = r (.GPR rShi) s := by
    rw [hs1, r_gpr_w_gpr_ne hneLoShi.symm, r_gpr_write_pstate, r_gpr_w_pc]
  have hs1_c : r (.FLAG .C) s1 = if decide (2 ^ 64 ≤ (r (.GPR rLo) s).toNat + (r (.GPR rSlo) s).toNat) then 1#1 else 0#1 := by
    rw [hs1, r_flag_c_w_gpr, r_flag_c_write_pstate, addWithCarry_add_c_eq]
  have hs2 : stepi s1 = w (.GPR rHi)
      (r (.GPR rHi) s + r (.GPR rShi) s + if r (.FLAG .C) s1 = 1#1 then 1#64 else 0#64)
      (w .PC (base + 8#64) s1) := by
    rw [stepi_encodeAdc64 s1 (base + 4#64) rHi rHi rShi hHi hHi hShi hs1_err hs1_pc hs1_f1,
        hs1_hi, hs1_shi, show base + 4#64 + 4#64 = base + 8#64 from bv64_add_4_add base 4]
  have hrun2 : run 2 s = stepi s1 := rfl
  have hc_ite : (if r (.FLAG .C) s1 = 1#1 then (1#64 : BitVec 64) else 0#64) =
      if decide (2 ^ 64 ≤ (r (.GPR rLo) s).toNat + (r (.GPR rSlo) s).toNat) then 1#64 else 0#64 := by
    rw [hs1_c]; cases decide (2 ^ 64 ≤ (r (.GPR rLo) s).toNat + (r (.GPR rSlo) s).toNat) <;> simp
  dsimp only
  rw [hrun2, hs2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_err_w_gpr, r_err_w_pc, hs1_err]
  · rw [r_pc_w_gpr, r_of_w_same]
  · rw [r_gpr_w_gpr_ne hneLoHi, r_gpr_w_pc, hs1, r_of_w_same]
  · rw [r_of_w_same, hc_ite]
  · rw [r_flag_c_w_gpr, r_flag_c_w_pc, hs1_c]
  · intro rx hxLo hxHi
    rw [r_gpr_w_gpr_ne hxHi, r_gpr_w_pc, hs1, r_gpr_w_gpr_ne hxLo, r_gpr_write_pstate, r_gpr_w_pc]
  · simp [hs1, write_pstate, w, write_base_gpr, write_base_pc, write_base_flag]

/-- **ARMv8-A `LNSym` Branchless Exact-CU `u128` Addition (`run5_arm64_u128Add_exact_cu_sound`):**
    Executing the 5-instruction 100%-branchless sequence
    `ADDS X_lo, X_lo, X_slo; ADC X_hi, X_hi, X_shi; SUB X_cu, X_cu, #3; ADC X_tmp, XZR, XZR; SUB X_cu, X_cu, X_tmp`
    over unmodified `LNSym.run 5 s` computes the exact 128-bit sum `(lo', hi')` AND exact
    data-dependent Solana consensus CU metering `X_cu' = X_cu - (if carry then 4 else 3)`! -/
theorem run5_arm64_u128Add_exact_cu_sound (s : ArmState) (base : BitVec 64)
    (rLo rHi rSlo rShi rCu rTmp : BitVec 5)
    (hLo : rLo ≠ 31#5) (hHi : rHi ≠ 31#5) (hSlo : rSlo ≠ 31#5) (hShi : rShi ≠ 31#5)
    (hCu : rCu ≠ 31#5) (hTmp : rTmp ≠ 31#5)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (hneCuLo : rCu ≠ rLo) (hneCuHi : rCu ≠ rHi)
    (hneTmpLo : rTmp ≠ rLo) (hneTmpHi : rTmp ≠ rHi) (hneTmpCu : rTmp ≠ rCu)
    (herr : r .ERR s = .None) (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (arm64U128AddExactCuWords rLo rHi rSlo rShi rCu rTmp)) :
    let s' := run 5 s
    let lo0 := r (.GPR rLo) s
    let hi0 := r (.GPR rHi) s
    let slo := r (.GPR rSlo) s
    let shi := r (.GPR rShi) s
    let cu0 := r (.GPR rCu) s
    let carry := decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
    r .ERR s' = .None ∧
    r .PC s' = base + 20#64 ∧
    r (.GPR rLo) s' = lo0 + slo ∧
    r (.GPR rHi) s' = hi0 + shi + (if carry then 1#64 else 0#64) ∧
    r (.GPR rCu) s' = cu0 - (if carry then 4#64 else 3#64) ∧
    (∀ rx : BitVec 5, rx ≠ rLo → rx ≠ rHi → rx ≠ rCu → rx ≠ rTmp → r (.GPR rx) s' = r (.GPR rx) s) ∧
    s'.mem = s.mem := by
  have hprog01 : ProgramLoadedAt s base (arm64U128AddWords rLo rHi rSlo rShi) := by
    have hsplit : arm64U128AddExactCuWords rLo rHi rSlo rShi rCu rTmp =
        arm64U128AddWords rLo rHi rSlo rShi ++
        [encodeSubImm64 rCu rCu 3#12, encodeAdc64 rTmp 31#5 31#5, encodeSubReg64 rCu rCu rTmp] := rfl
    rw [hsplit] at hprog; exact hprog.append_left
  have hf2 : fetch_inst (base + 8#64) s = some (encodeSubImm64 rCu rCu 3#12) := by
    simpa [arm64U128AddExactCuWords] using hprog.fetch_at 2 (by simp [arm64U128AddExactCuWords])
  have hf3 : fetch_inst (base + 12#64) s = some (encodeAdc64 rTmp 31#5 31#5) := by
    simpa [arm64U128AddExactCuWords] using hprog.fetch_at 3 (by simp [arm64U128AddExactCuWords])
  have hf4 : fetch_inst (base + 16#64) s = some (encodeSubReg64 rCu rCu rTmp) := by
    simpa [arm64U128AddExactCuWords] using hprog.fetch_at 4 (by simp [arm64U128AddExactCuWords])
  obtain ⟨hs2_err, hs2_pc, hs2_lo, hs2_hi, hs2_c, hs2_oth, hs2_mem⟩ :=
    run2_arm64_u128Add_sound s base rLo rHi rSlo rShi hLo hHi hSlo hShi hneLoHi hneLoShi herr hpc hprog01
  let s2 := run 2 s
  replace hs2_mem : s2.mem = s.mem := hs2_mem
  have hprog_s2 : s2.program = s.program := by
    have hs1 : stepi s = w (.GPR rLo) (r (.GPR rLo) s + r (.GPR rSlo) s)
        (write_pstate (AddWithCarry (r (.GPR rLo) s) (r (.GPR rSlo) s) 0#1).snd
          (w .PC (base + 4#64) s)) :=
      stepi_encodeAdds64 s base rLo rLo rSlo hLo hLo hSlo herr hpc (by simpa [arm64U128AddWords] using hprog01.fetch_at 0 (by simp [arm64U128AddWords]))
    have hs1_p : (stepi s).program = s.program := by rw [hs1]; simp [write_pstate, w_program]
    have hs1_err : r .ERR (stepi s) = .None := by rw [hs1, r_err_w_gpr, r_err_write_pstate, r_err_w_pc, herr]
    have hs1_pc : r .PC (stepi s) = base + 4#64 := by rw [hs1, r_pc_w_gpr, r_pc_write_pstate, r_of_w_same]
    have hs1_f : fetch_inst (base + 4#64) (stepi s) = some (encodeAdc64 rHi rHi rShi) := by
      rw [fetch_inst_from_program, hs1_p, ← fetch_inst_from_program]
      simpa [arm64U128AddWords] using hprog01.fetch_at 1 (by simp [arm64U128AddWords])
    have hs2_eq := stepi_encodeAdc64 (stepi s) (base + 4#64) rHi rHi rShi hHi hHi hShi hs1_err hs1_pc hs1_f
    change (stepi (stepi s)).program = s.program
    rw [hs2_eq, w_program, w_program, hs1_p]
  have hs2_f2 : fetch_inst (base + 8#64) s2 = some (encodeSubImm64 rCu rCu 3#12) := by
    rw [fetch_inst_from_program, hprog_s2, ← fetch_inst_from_program, hf2]
  have hs2_f3 : fetch_inst (base + 12#64) s2 = some (encodeAdc64 rTmp 31#5 31#5) := by
    rw [fetch_inst_from_program, hprog_s2, ← fetch_inst_from_program, hf3]
  have hs2_f4 : fetch_inst (base + 16#64) s2 = some (encodeSubReg64 rCu rCu rTmp) := by
    rw [fetch_inst_from_program, hprog_s2, ← fetch_inst_from_program, hf4]
  have hs2_cu : r (.GPR rCu) s2 = r (.GPR rCu) s := hs2_oth rCu hneCuLo hneCuHi
  -- Step 3: `SUB X_cu, X_cu, #3`
  have hs3 : stepi s2 = w (.GPR rCu) (r (.GPR rCu) s - 3#64) (w .PC (base + 12#64) s2) := by
    rw [stepi_encodeSubImm64 s2 (base + 8#64) rCu rCu 3#12 hCu hs2_err hs2_pc hs2_f2,
        hs2_cu, show (0#52 ++ 3#12 : BitVec 64) = 3#64 by decide, bv64_add_4_add base 8]
  let s3 := stepi s2
  replace hs3 : s3 = _ := hs3
  have hs3_err : r .ERR s3 = .None := by rw [hs3, r_err_w_gpr, r_err_w_pc, hs2_err]
  have hs3_pc : r .PC s3 = base + 12#64 := by rw [hs3, r_pc_w_gpr, r_of_w_same]
  have hs3_c : r (.FLAG .C) s3 = r (.FLAG .C) s2 := by rw [hs3, r_flag_c_w_gpr, r_flag_c_w_pc]
  have hs3_f3 : fetch_inst (base + 12#64) s3 = some (encodeAdc64 rTmp 31#5 31#5) := by
    rw [hs3, fetch_inst_of_w, fetch_inst_of_w, hs2_f3]
  -- Step 4: `ADC X_tmp, XZR, XZR` (`X_tmp := if carry then 1 else 0`)
  have hs4 : stepi s3 = w (.GPR rTmp) (if r (.FLAG .C) s2 = 1#1 then 1#64 else 0#64) (w .PC (base + 16#64) s3) := by
    rw [stepi_encodeAdc64_xzr s3 (base + 12#64) rTmp hTmp hs3_err hs3_pc hs3_f3,
        hs3_c, bv64_add_4_add base 12]
  let s4 := stepi s3
  replace hs4 : s4 = _ := hs4
  have hs4_err : r .ERR s4 = .None := by rw [hs4, r_err_w_gpr, r_err_w_pc, hs3_err]
  have hs4_pc : r .PC s4 = base + 16#64 := by rw [hs4, r_pc_w_gpr, r_of_w_same]
  have hs4_f4 : fetch_inst (base + 16#64) s4 = some (encodeSubReg64 rCu rCu rTmp) := by
    rw [hs4, fetch_inst_of_w, fetch_inst_of_w, hs3, fetch_inst_of_w, fetch_inst_of_w, hs2_f4]
  have hs4_cu : r (.GPR rCu) s4 = r (.GPR rCu) s - 3#64 := by
    rw [hs4, r_gpr_w_gpr_ne hneTmpCu.symm, r_gpr_w_pc, hs3, r_of_w_same]
  have hs4_tmp : r (.GPR rTmp) s4 = if r (.FLAG .C) s2 = 1#1 then 1#64 else 0#64 := by
    rw [hs4, r_of_w_same]
  -- Step 5: `SUB X_cu, X_cu, X_tmp` (`X_cu := (cu0 - 3) - carry = cu0 - (3 + carry)`)
  have hs5 : stepi s4 =
      w (.GPR rCu) ((r (.GPR rCu) s - 3#64) - (if r (.FLAG .C) s2 = 1#1 then 1#64 else 0#64))
        (w .PC (base + 20#64) s4) := by
    rw [stepi_encodeSubReg64 s4 (base + 16#64) rCu rCu rTmp hCu hCu hTmp hs4_err hs4_pc hs4_f4,
        hs4_cu, hs4_tmp, bv64_add_4_add base 16]
  have hrun5 : run 5 s = stepi s4 := by
    have h1 : run 5 s = run 3 s2 := by
      have := run_plus 2 3 s; simpa [s2] using this
    rw [h1]; rfl
  have hcu_eq :
      (r (.GPR rCu) s - 3#64) - (if r (.FLAG .C) s2 = 1#1 then 1#64 else 0#64) =
      r (.GPR rCu) s - (if decide (2 ^ 64 ≤ (r (.GPR rLo) s).toNat + (r (.GPR rSlo) s).toNat) then 4#64 else 3#64) := by
    rw [hs2_c]
    cases decide (2 ^ 64 ≤ (r (.GPR rLo) s).toNat + (r (.GPR rSlo) s).toNat) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, show ¬ ((0#1 : BitVec 1) = 1#1) by decide, BitVec.sub_zero]
    | true =>
      simp only [↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt := (r (.GPR rCu) s).isLt
      omega
  dsimp only
  rw [hrun5, hs5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_err_w_gpr, r_err_w_pc, hs4_err]
  · rw [r_pc_w_gpr, r_of_w_same]
  · rw [r_gpr_w_gpr_ne hneCuLo.symm, r_gpr_w_pc, hs4, r_gpr_w_gpr_ne hneTmpLo.symm, r_gpr_w_pc,
        hs3, r_gpr_w_gpr_ne hneCuLo.symm, r_gpr_w_pc, hs2_lo]
  · rw [r_gpr_w_gpr_ne hneCuHi.symm, r_gpr_w_pc, hs4, r_gpr_w_gpr_ne hneTmpHi.symm, r_gpr_w_pc,
        hs3, r_gpr_w_gpr_ne hneCuHi.symm, r_gpr_w_pc, hs2_hi]
  · rw [r_of_w_same, hcu_eq]
  · intro rx hxLo hxHi hxCu hxTmp
    rw [r_gpr_w_gpr_ne hxCu, r_gpr_w_pc, hs4, r_gpr_w_gpr_ne hxTmp, r_gpr_w_pc,
        hs3, r_gpr_w_gpr_ne hxCu, r_gpr_w_pc, hs2_oth rx hxLo hxHi]
  · simp [hs4, hs3, w, write_base_gpr, write_base_pc, hs2_mem]

/-- **ARMv8-A `LNSym` `SUBS+SBC` Soundness (`run2_arm64_u128Sub_sound`):**
    Executing `SUBS X_lo, X_lo, X_slo; SBC X_hi, X_hi, X_shi` over unmodified `LNSym.run 2 s`
    computes the exact 2-limb 128-bit difference `(lo', hi')` AND preserves `PSTATE.C = !borrow`! -/
theorem run2_arm64_u128Sub_sound (s : ArmState) (base : BitVec 64)
    (rLo rHi rSlo rShi : BitVec 5)
    (hLo : rLo ≠ 31#5) (hHi : rHi ≠ 31#5) (hSlo : rSlo ≠ 31#5) (hShi : rShi ≠ 31#5)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (herr : r .ERR s = .None) (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (arm64U128SubWords rLo rHi rSlo rShi)) :
    let s' := run 2 s
    let lo0 := r (.GPR rLo) s
    let hi0 := r (.GPR rHi) s
    let slo := r (.GPR rSlo) s
    let shi := r (.GPR rShi) s
    let borrow := decide (lo0.toNat < slo.toNat)
    r .ERR s' = .None ∧
    r .PC s' = base + 8#64 ∧
    r (.GPR rLo) s' = lo0 - slo ∧
    r (.GPR rHi) s' = hi0 - shi - (if borrow then 1#64 else 0#64) ∧
    r (.FLAG .C) s' = (if borrow then 0#1 else 1#1) ∧
    (∀ rx : BitVec 5, rx ≠ rLo → rx ≠ rHi → r (.GPR rx) s' = r (.GPR rx) s) ∧
    s'.mem = s.mem := by
  have hf0 : fetch_inst base s = some (encodeSubs64 rLo rLo rSlo) := by
    simpa [arm64U128SubWords] using hprog.fetch_at 0 (by simp [arm64U128SubWords])
  have hf1 : fetch_inst (base + 4#64) s = some (encodeSbc64 rHi rHi rShi) := by
    simpa [arm64U128SubWords] using hprog.fetch_at 1 (by simp [arm64U128SubWords])
  have hs1 : stepi s = w (.GPR rLo) (r (.GPR rLo) s - r (.GPR rSlo) s)
      (write_pstate (AddWithCarry (r (.GPR rLo) s) (~~~r (.GPR rSlo) s) 1#1).snd
        (w .PC (base + 4#64) s)) :=
    stepi_encodeSubs64 s base rLo rLo rSlo hLo hLo hSlo herr hpc hf0
  let s1 := stepi s
  replace hs1 : s1 = _ := hs1
  have hs1_err : r .ERR s1 = .None := by
    rw [hs1, r_err_w_gpr, r_err_write_pstate, r_err_w_pc, herr]
  have hs1_pc : r .PC s1 = base + 4#64 := by
    rw [hs1, r_pc_w_gpr, r_pc_write_pstate, r_of_w_same]
  have hs1_f1 : fetch_inst (base + 4#64) s1 = some (encodeSbc64 rHi rHi rShi) := by
    rw [hs1, fetch_inst_of_w, fetch_inst_write_pstate, fetch_inst_of_w, hf1]
  have hs1_hi : r (.GPR rHi) s1 = r (.GPR rHi) s := by
    rw [hs1, r_gpr_w_gpr_ne hneLoHi.symm, r_gpr_write_pstate, r_gpr_w_pc]
  have hs1_shi : r (.GPR rShi) s1 = r (.GPR rShi) s := by
    rw [hs1, r_gpr_w_gpr_ne hneLoShi.symm, r_gpr_write_pstate, r_gpr_w_pc]
  have hs1_c : r (.FLAG .C) s1 = if decide ((r (.GPR rLo) s).toNat < (r (.GPR rSlo) s).toNat) then 0#1 else 1#1 := by
    rw [hs1, r_flag_c_w_gpr, r_flag_c_write_pstate, addWithCarry_sub_c_eq]
  have hs2 : stepi s1 = w (.GPR rHi)
      (r (.GPR rHi) s - r (.GPR rShi) s - if r (.FLAG .C) s1 = 0#1 then 1#64 else 0#64)
      (w .PC (base + 8#64) s1) := by
    rw [stepi_encodeSbc64 s1 (base + 4#64) rHi rHi rShi hHi hHi hShi hs1_err hs1_pc hs1_f1,
        hs1_hi, hs1_shi, show base + 4#64 + 4#64 = base + 8#64 from bv64_add_4_add base 4]
  have hrun2 : run 2 s = stepi s1 := rfl
  have hc_ite : (if r (.FLAG .C) s1 = 0#1 then (1#64 : BitVec 64) else 0#64) =
      if decide ((r (.GPR rLo) s).toNat < (r (.GPR rSlo) s).toNat) then 1#64 else 0#64 := by
    rw [hs1_c]; cases decide ((r (.GPR rLo) s).toNat < (r (.GPR rSlo) s).toNat) <;> simp
  dsimp only
  rw [hrun2, hs2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_err_w_gpr, r_err_w_pc, hs1_err]
  · rw [r_pc_w_gpr, r_of_w_same]
  · rw [r_gpr_w_gpr_ne hneLoHi, r_gpr_w_pc, hs1, r_of_w_same]
  · rw [r_of_w_same, hc_ite]
  · rw [r_flag_c_w_gpr, r_flag_c_w_pc, hs1_c]
  · intro rx hxLo hxHi
    rw [r_gpr_w_gpr_ne hxHi, r_gpr_w_pc, hs1, r_gpr_w_gpr_ne hxLo, r_gpr_write_pstate, r_gpr_w_pc]
  · simp [hs1, write_pstate, w, write_base_gpr, write_base_pc, write_base_flag]

/-- **ARMv8-A `LNSym` ZERO-SCRATCH Branchless Exact-CU `u128` Subtraction (`run4_arm64_u128Sub_exact_cu_sound`):**
    Executing the 4-instruction ZERO-SCRATCH 100%-branchless sequence
    `SUBS X_lo, X_lo, X_slo; SBC X_hi, X_hi, X_shi; SUB X_cu, X_cu, #3; SBC X_cu, X_cu, XZR`
    over unmodified `LNSym.run 4 s` computes the exact 128-bit difference `(lo', hi')` AND
    exact data-dependent Solana consensus CU metering `X_cu' = X_cu - (if borrow then 4 else 3)`! -/
theorem run4_arm64_u128Sub_exact_cu_sound (s : ArmState) (base : BitVec 64)
    (rLo rHi rSlo rShi rCu : BitVec 5)
    (hLo : rLo ≠ 31#5) (hHi : rHi ≠ 31#5) (hSlo : rSlo ≠ 31#5) (hShi : rShi ≠ 31#5)
    (hCu : rCu ≠ 31#5)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (hneCuLo : rCu ≠ rLo) (hneCuHi : rCu ≠ rHi)
    (herr : r .ERR s = .None) (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (arm64U128SubExactCuWords rLo rHi rSlo rShi rCu)) :
    let s' := run 4 s
    let lo0 := r (.GPR rLo) s
    let hi0 := r (.GPR rHi) s
    let slo := r (.GPR rSlo) s
    let shi := r (.GPR rShi) s
    let cu0 := r (.GPR rCu) s
    let borrow := decide (lo0.toNat < slo.toNat)
    r .ERR s' = .None ∧
    r .PC s' = base + 16#64 ∧
    r (.GPR rLo) s' = lo0 - slo ∧
    r (.GPR rHi) s' = hi0 - shi - (if borrow then 1#64 else 0#64) ∧
    r (.GPR rCu) s' = cu0 - (if borrow then 4#64 else 3#64) ∧
    (∀ rx : BitVec 5, rx ≠ rLo → rx ≠ rHi → rx ≠ rCu → r (.GPR rx) s' = r (.GPR rx) s) ∧
    s'.mem = s.mem := by
  have hprog01 : ProgramLoadedAt s base (arm64U128SubWords rLo rHi rSlo rShi) := by
    have hsplit : arm64U128SubExactCuWords rLo rHi rSlo rShi rCu =
        arm64U128SubWords rLo rHi rSlo rShi ++
        [encodeSubImm64 rCu rCu 3#12, encodeSbc64 rCu rCu 31#5] := rfl
    rw [hsplit] at hprog; exact hprog.append_left
  have hf2 : fetch_inst (base + 8#64) s = some (encodeSubImm64 rCu rCu 3#12) := by
    simpa [arm64U128SubExactCuWords] using hprog.fetch_at 2 (by simp [arm64U128SubExactCuWords])
  have hf3 : fetch_inst (base + 12#64) s = some (encodeSbc64 rCu rCu 31#5) := by
    simpa [arm64U128SubExactCuWords] using hprog.fetch_at 3 (by simp [arm64U128SubExactCuWords])
  obtain ⟨hs2_err, hs2_pc, hs2_lo, hs2_hi, hs2_c, hs2_oth, hs2_mem⟩ :=
    run2_arm64_u128Sub_sound s base rLo rHi rSlo rShi hLo hHi hSlo hShi hneLoHi hneLoShi herr hpc hprog01
  let s2 := run 2 s
  replace hs2_mem : s2.mem = s.mem := hs2_mem
  have hprog_s2 : s2.program = s.program := by
    have hs1 := stepi_encodeSubs64 s base rLo rLo rSlo hLo hLo hSlo herr hpc
      (by simpa [arm64U128SubWords] using hprog01.fetch_at 0 (by simp [arm64U128SubWords]))
    have hs1_p : (stepi s).program = s.program := by rw [hs1]; simp [write_pstate, w_program]
    have hs1_err : r .ERR (stepi s) = .None := by rw [hs1, r_err_w_gpr, r_err_write_pstate, r_err_w_pc, herr]
    have hs1_pc : r .PC (stepi s) = base + 4#64 := by rw [hs1, r_pc_w_gpr, r_pc_write_pstate, r_of_w_same]
    have hs1_f : fetch_inst (base + 4#64) (stepi s) = some (encodeSbc64 rHi rHi rShi) := by
      rw [fetch_inst_from_program, hs1_p, ← fetch_inst_from_program]
      simpa [arm64U128SubWords] using hprog01.fetch_at 1 (by simp [arm64U128SubWords])
    have hs2_eq := stepi_encodeSbc64 (stepi s) (base + 4#64) rHi rHi rShi hHi hHi hShi hs1_err hs1_pc hs1_f
    change (stepi (stepi s)).program = s.program
    rw [hs2_eq, w_program, w_program, hs1_p]
  have hs2_f2 : fetch_inst (base + 8#64) s2 = some (encodeSubImm64 rCu rCu 3#12) := by
    rw [fetch_inst_from_program, hprog_s2, ← fetch_inst_from_program, hf2]
  have hs2_f3 : fetch_inst (base + 12#64) s2 = some (encodeSbc64 rCu rCu 31#5) := by
    rw [fetch_inst_from_program, hprog_s2, ← fetch_inst_from_program, hf3]
  have hs2_cu : r (.GPR rCu) s2 = r (.GPR rCu) s := hs2_oth rCu hneCuLo hneCuHi
  -- Step 3: `SUB X_cu, X_cu, #3`
  have hs3 : stepi s2 = w (.GPR rCu) (r (.GPR rCu) s - 3#64) (w .PC (base + 12#64) s2) := by
    rw [stepi_encodeSubImm64 s2 (base + 8#64) rCu rCu 3#12 hCu hs2_err hs2_pc hs2_f2,
        hs2_cu, show (0#52 ++ 3#12 : BitVec 64) = 3#64 by decide, bv64_add_4_add base 8]
  let s3 := stepi s2
  replace hs3 : s3 = _ := hs3
  have hs3_err : r .ERR s3 = .None := by rw [hs3, r_err_w_gpr, r_err_w_pc, hs2_err]
  have hs3_pc : r .PC s3 = base + 12#64 := by rw [hs3, r_pc_w_gpr, r_of_w_same]
  have hs3_c : r (.FLAG .C) s3 = r (.FLAG .C) s2 := by rw [hs3, r_flag_c_w_gpr, r_flag_c_w_pc]
  have hs3_f3 : fetch_inst (base + 12#64) s3 = some (encodeSbc64 rCu rCu 31#5) := by
    rw [hs3, fetch_inst_of_w, fetch_inst_of_w, hs2_f3]
  have hs3_cu : r (.GPR rCu) s3 = r (.GPR rCu) s - 3#64 := by rw [hs3, r_of_w_same]
  -- Step 4: `SBC X_cu, X_cu, XZR` (`X_cu := (cu0 - 3) - borrow = cu0 - (3 + borrow)`)
  have hs4 : stepi s3 =
      w (.GPR rCu) ((r (.GPR rCu) s - 3#64) - (if r (.FLAG .C) s2 = 0#1 then 1#64 else 0#64))
        (w .PC (base + 16#64) s3) := by
    rw [stepi_encodeSbc64_xzr s3 (base + 12#64) rCu rCu hCu hCu hs3_err hs3_pc hs3_f3,
        hs3_cu, hs3_c, bv64_add_4_add base 12]
  have hrun4 : run 4 s = stepi s3 := by
    have h1 : run 4 s = run 2 s2 := by have := run_plus 2 2 s; simpa [s2] using this
    rw [h1]; rfl
  have hcu_eq :
      (r (.GPR rCu) s - 3#64) - (if r (.FLAG .C) s2 = 0#1 then 1#64 else 0#64) =
      r (.GPR rCu) s - (if decide ((r (.GPR rLo) s).toNat < (r (.GPR rSlo) s).toNat) then 4#64 else 3#64) := by
    rw [hs2_c]
    cases decide ((r (.GPR rLo) s).toNat < (r (.GPR rSlo) s).toNat) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, show ¬ ((1#1 : BitVec 1) = 0#1) by decide, BitVec.sub_zero]
    | true =>
      simp only [↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt := (r (.GPR rCu) s).isLt
      omega
  dsimp only
  rw [hrun4, hs4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_err_w_gpr, r_err_w_pc, hs3_err]
  · rw [r_pc_w_gpr, r_of_w_same]
  · rw [r_gpr_w_gpr_ne hneCuLo.symm, r_gpr_w_pc, hs3, r_gpr_w_gpr_ne hneCuLo.symm, r_gpr_w_pc, hs2_lo]
  · rw [r_gpr_w_gpr_ne hneCuHi.symm, r_gpr_w_pc, hs3, r_gpr_w_gpr_ne hneCuHi.symm, r_gpr_w_pc, hs2_hi]
  · rw [r_of_w_same, hcu_eq]
  · intro rx hxLo hxHi hxCu
    rw [r_gpr_w_gpr_ne hxCu, r_gpr_w_pc, hs3, r_gpr_w_gpr_ne hxCu, r_gpr_w_pc, hs2_oth rx hxLo hxHi]
  · simp [hs3, w, write_base_gpr, write_base_pc, hs2_mem]

/-- **ARMv8-A `LNSym` 3-Instruction Block-Batched ZERO-SCRATCH `u128` Subtraction (`run3_arm64_u128Sub_batched_cu_sound`):**
    When the enclosing basic block has already pre-deducted the static minimum `3` CUs,
    3 instructions (`SUBS; SBC; SBC X_cu, X_cu, XZR`) execute the entire 128-bit subtraction
    AND deduct the exact extra `1` CU iff borrow occurred — ZERO branches, ZERO scratch regs! -/
theorem run3_arm64_u128Sub_batched_cu_sound (s : ArmState) (base : BitVec 64)
    (rLo rHi rSlo rShi rCu : BitVec 5)
    (hLo : rLo ≠ 31#5) (hHi : rHi ≠ 31#5) (hSlo : rSlo ≠ 31#5) (hShi : rShi ≠ 31#5)
    (hCu : rCu ≠ 31#5)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (hneCuLo : rCu ≠ rLo) (hneCuHi : rCu ≠ rHi)
    (herr : r .ERR s = .None) (hpc : r .PC s = base)
    (hprog : ProgramLoadedAt s base (arm64U128SubBatchedCuWords rLo rHi rSlo rShi rCu)) :
    let s' := run 3 s
    let lo0 := r (.GPR rLo) s
    let hi0 := r (.GPR rHi) s
    let slo := r (.GPR rSlo) s
    let shi := r (.GPR rShi) s
    let cu0 := r (.GPR rCu) s
    let borrow := decide (lo0.toNat < slo.toNat)
    r .ERR s' = .None ∧
    r .PC s' = base + 12#64 ∧
    r (.GPR rLo) s' = lo0 - slo ∧
    r (.GPR rHi) s' = hi0 - shi - (if borrow then 1#64 else 0#64) ∧
    r (.GPR rCu) s' = cu0 - (if borrow then 1#64 else 0#64) ∧
    (∀ rx : BitVec 5, rx ≠ rLo → rx ≠ rHi → rx ≠ rCu → r (.GPR rx) s' = r (.GPR rx) s) ∧
    s'.mem = s.mem := by
  have hprog01 : ProgramLoadedAt s base (arm64U128SubWords rLo rHi rSlo rShi) := by
    have hsplit : arm64U128SubBatchedCuWords rLo rHi rSlo rShi rCu =
        arm64U128SubWords rLo rHi rSlo rShi ++ [encodeSbc64 rCu rCu 31#5] := rfl
    rw [hsplit] at hprog; exact hprog.append_left
  have hf2 : fetch_inst (base + 8#64) s = some (encodeSbc64 rCu rCu 31#5) := by
    simpa [arm64U128SubBatchedCuWords] using hprog.fetch_at 2 (by simp [arm64U128SubBatchedCuWords])
  obtain ⟨hs2_err, hs2_pc, hs2_lo, hs2_hi, hs2_c, hs2_oth, hs2_mem⟩ :=
    run2_arm64_u128Sub_sound s base rLo rHi rSlo rShi hLo hHi hSlo hShi hneLoHi hneLoShi herr hpc hprog01
  let s2 := run 2 s
  replace hs2_mem : s2.mem = s.mem := hs2_mem
  have hprog_s2 : s2.program = s.program := by
    have hs1 := stepi_encodeSubs64 s base rLo rLo rSlo hLo hLo hSlo herr hpc
      (by simpa [arm64U128SubWords] using hprog01.fetch_at 0 (by simp [arm64U128SubWords]))
    have hs1_p : (stepi s).program = s.program := by rw [hs1]; simp [write_pstate, w_program]
    have hs1_err : r .ERR (stepi s) = .None := by rw [hs1, r_err_w_gpr, r_err_write_pstate, r_err_w_pc, herr]
    have hs1_pc : r .PC (stepi s) = base + 4#64 := by rw [hs1, r_pc_w_gpr, r_pc_write_pstate, r_of_w_same]
    have hs1_f : fetch_inst (base + 4#64) (stepi s) = some (encodeSbc64 rHi rHi rShi) := by
      rw [fetch_inst_from_program, hs1_p, ← fetch_inst_from_program]
      simpa [arm64U128SubWords] using hprog01.fetch_at 1 (by simp [arm64U128SubWords])
    have hs2_eq := stepi_encodeSbc64 (stepi s) (base + 4#64) rHi rHi rShi hHi hHi hShi hs1_err hs1_pc hs1_f
    change (stepi (stepi s)).program = s.program
    rw [hs2_eq, w_program, w_program, hs1_p]
  have hs2_f2 : fetch_inst (base + 8#64) s2 = some (encodeSbc64 rCu rCu 31#5) := by
    rw [fetch_inst_from_program, hprog_s2, ← fetch_inst_from_program, hf2]
  have hs2_cu : r (.GPR rCu) s2 = r (.GPR rCu) s := hs2_oth rCu hneCuLo hneCuHi
  have hs3 : stepi s2 =
      w (.GPR rCu) (r (.GPR rCu) s - if r (.FLAG .C) s2 = 0#1 then 1#64 else 0#64)
        (w .PC (base + 12#64) s2) := by
    rw [stepi_encodeSbc64_xzr s2 (base + 8#64) rCu rCu hCu hCu hs2_err hs2_pc hs2_f2,
        hs2_cu, bv64_add_4_add base 8]
  have hrun3 : run 3 s = stepi s2 := by
    have h1 : run 3 s = run 1 s2 := by have := run_plus 2 1 s; simpa [s2] using this
    rw [h1]; rfl
  have hcu_ite : (if r (.FLAG .C) s2 = 0#1 then (1#64 : BitVec 64) else 0#64) =
      if decide ((r (.GPR rLo) s).toNat < (r (.GPR rSlo) s).toNat) then 1#64 else 0#64 := by
    rw [hs2_c]; cases decide ((r (.GPR rLo) s).toNat < (r (.GPR rSlo) s).toNat) <;> simp
  dsimp only
  rw [hrun3, hs3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_err_w_gpr, r_err_w_pc, hs2_err]
  · rw [r_pc_w_gpr, r_of_w_same]
  · rw [r_gpr_w_gpr_ne hneCuLo.symm, r_gpr_w_pc, hs2_lo]
  · rw [r_gpr_w_gpr_ne hneCuHi.symm, r_gpr_w_pc, hs2_hi]
  · rw [r_of_w_same, hcu_ite]
  · intro rx hxLo hxHi hxCu
    rw [r_gpr_w_gpr_ne hxCu, r_gpr_w_pc, hs2_oth rx hxLo hxHi]
  · simp [w, write_base_gpr, write_base_pc, hs2_mem]

end Arm64U128Hardware

/-! ## Section 5: x86-64 Hardware Realization Over Vendored `ZellicX86` (`ADD+ADC` / `SUB+SBB` + Branchless `CMOVB` Exact CU) -/

section X64U128Hardware

open ZellicX86 ZellicX86.Decode
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step

/-! ### 5.1 Certified x86-64 `ADC`, `SBB`, and `CMOVB` Byte Encoders (`ZellicX86.Decode.decode`) -/

/-- `ADC r64, r64` (`REX.W 0x11 /r`: `dst := dst + src + CF`). -/
def adc64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), 0x11#8, modrmByte 3 src.val dst.val]

/-- `SBB r64, r64` (`REX.W 0x19 /r`: `dst := dst - src - CF`). -/
def sbb64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), 0x19#8, modrmByte 3 src.val dst.val]

/-- `CMOVB r64, r64` (`REX.W 0x0F 0x42 /r`: `if CF then dst := src`, preserves `RFLAGS`!). -/
def cmovb64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0x42#8, modrmByte 3 dst.val src.val]

/-- Universal prefix-free streaming decode certification for `ADC r64, r64`. -/
theorem decode_adc64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (adc64rr dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.adc, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [adc64rr]); have hb1 := hf 1 (by simp [adc64rr]); have hb2 := hf 2 (by simp [adc64rr])
  simp only [adc64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal prefix-free streaming decode certification for `SBB r64, r64`. -/
theorem decode_sbb64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (sbb64rr dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.sbb, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [sbb64rr]); have hb1 := hf 1 (by simp [sbb64rr]); have hb2 := hf 2 (by simp [sbb64rr])
  simp only [sbb64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal prefix-free streaming decode certification for `CMOVB r64, r64` (`0x0F 0x42`). -/
theorem decode_cmovb64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (cmovb64rr dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.cmovcc 0x2, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [cmovb64rr]); have hb1 := hf 1 (by simp [cmovb64rr])
  have hb2 := hf 2 (by simp [cmovb64rr]); have hb3 := hf 3 (by simp [cmovb64rr])
  simp only [cmovb64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-! ### 5.2 Single-Step `ZellicX86.step` Theorems Exposing Exact `RFLAGS.CF` -/

private theorem ofBool_setWidth64 (b : Bool) :
    (BitVec.ofBool b).setWidth 64 = if b then 1#64 else 0#64 := by
  cases b <;> decide

/-- `ADD r64, r64` exposing exact `RFLAGS.CF = decide (2^64 ≤ x.toNat + y.toNat)`. -/
theorem step_add64rr_cf (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .add dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst + s.cpu.gpr.get src))
        (fun f' => f'.cf = decide (2 ^ 64 ≤ (s.cpu.gpr.get dst).toNat + (s.cpu.gpr.get src).toNat))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .add dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_⟩, ?_⟩⟩
  · simp
  · simp [Rflags.arith, carryAdd, Bool.toNat]

/-- `SUB r64, r64` exposing exact `RFLAGS.CF = decide (x.toNat < y.toNat)`. -/
theorem step_sub64rr_cf (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .sub dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - s.cpu.gpr.get src))
        (fun f' => f'.cf = decide ((s.cpu.gpr.get dst).toNat < (s.cpu.gpr.get src).toNat))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .sub dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_⟩, ?_⟩⟩
  · simp
  · simp [Rflags.arith, borrowSub, Bool.toNat]

/-- `ADC r64, r64` (`dst := dst + src + CF`) universal over ALL `QuietOracle`s. -/
theorem step_adc64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (adc64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst + s.cpu.gpr.get src +
          if s.cpu.rflags.cf then 1#64 else 0#64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_adc64rr prof.feat f dst src) ?_
  dsimp only [exec, Sem.adc]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_⟩⟩
  simp [ofBool_setWidth64]

/-- `SBB r64, r64` (`dst := dst - src - CF`) universal over ALL `QuietOracle`s. -/
theorem step_sbb64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (sbb64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - s.cpu.gpr.get src -
          if s.cpu.rflags.cf then 1#64 else 0#64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_sbb64rr prof.feat f dst src) ?_
  dsimp only [exec, Sem.sbb]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_⟩⟩
  simp [ofBool_setWidth64]

/-- `CMOVB r64, r64` (`if CF then dst := src`, preserving `RFLAGS.CF` untouched!) universal over ALL `QuietOracle`s. -/
theorem step_cmovb64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (cmovb64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 4)
        (if s.cpu.rflags.cf then s.cpu.gpr.set dst (s.cpu.gpr.get src) else s.cpu.gpr)
        (fun f' => f'.cf = s.cpu.rflags.cf)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_cmovb64rr prof.feat f dst src) ?_
  dsimp only [exec, Sem.cmovcc]
  cases hcf : s.cpu.rflags.cf with
  | false =>
    simp only [Prog.readFlags, Prog.bind, Bind.bind, Pure.pure,
               Rflags.cond, hcf, Bool.false_eq_true, ↓reduceIte, done, State.modCpu]
    exact ReqAll.pure ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, rfl⟩, rfl⟩⟩
  | true =>
    simp only [Prog.readFlags, Prog.bind, Bind.bind, Pure.pure,
               Rflags.cond, hcf, ↓reduceIte, done, State.modCpu]
    refine ReqAll.pure ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_⟩, rfl⟩⟩
    simp [State.modCpu, regOf_val]

/-! ### 5.3 Certified Multi-Step x86-64 Branchless `u128` + Exact Solana CU Sequences (`ExecSteps`) -/

/-- 2-instruction (6-byte) branchless x86-64 `u128` addition: `ADD r_lo, r_slo; ADC r_hi, r_shi`. -/
def x64U128AddBytes (rLo rHi rSlo rShi : X64Reg) : List Byte :=
  alu64rr .add rLo rSlo ++ adc64rr rHi rShi

/-- 2-instruction (6-byte) branchless x86-64 `u128` subtraction: `SUB r_lo, r_slo; SBB r_hi, r_shi`. -/
def x64U128SubBytes (rLo rHi rSlo rShi : X64Reg) : List Byte :=
  alu64rr .sub rLo rSlo ++ sbb64rr rHi rShi

/-- 6-instruction (21-byte) 100%-branchless x86-64 `u128` addition WITH exact data-dependent
    Solana consensus CU metering (`r_cu' = r_cu - (3 + carry)`):
    `MOV r_tmp, r_cu; SUB r_tmp, 4; SUB r_cu, 3; ADD r_lo, r_slo; CMOVB r_cu, r_tmp; ADC r_hi, r_shi`!
    Because `CMOVB` does not modify `RFLAGS`, `CF` flows cleanly from `ADD` into BOTH `CMOVB` and `ADC`! -/
def x64U128AddExactCuBytes (rLo rHi rSlo rShi rCu rTmp : X64Reg) : List Byte :=
  mov64rr rTmp rCu ++
  alu64ri32 .sub rTmp (4 : Int32) ++
  alu64ri32 .sub rCu (3 : Int32) ++
  alu64rr .add rLo rSlo ++
  cmovb64rr rCu rTmp ++
  adc64rr rHi rShi

/-- 6-instruction (21-byte) 100%-branchless x86-64 `u128` subtraction WITH exact data-dependent
    Solana consensus CU metering (`r_cu' = r_cu - (3 + borrow)`):
    `MOV r_tmp, r_cu; SUB r_tmp, 4; SUB r_cu, 3; SUB r_lo, r_slo; CMOVB r_cu, r_tmp; SBB r_hi, r_shi`! -/
def x64U128SubExactCuBytes (rLo rHi rSlo rShi rCu rTmp : X64Reg) : List Byte :=
  mov64rr rTmp rCu ++
  alu64ri32 .sub rTmp (4 : Int32) ++
  alu64ri32 .sub rCu (3 : Int32) ++
  alu64rr .sub rLo rSlo ++
  cmovb64rr rCu rTmp ++
  sbb64rr rHi rShi

/-- **x86-64 `ZellicX86` `ADD+ADC` Soundness (`exec2_x64_u128Add_sound`):**
    Executing `ADD r_lo, r_slo; ADC r_hi, r_shi` over `ZellicX86` (`ExecSteps prof 2`)
    across ALL `QuietOracle`s computes the exact 2-limb 128-bit sum `(lo', hi')`! -/
theorem exec2_x64_u128Add_sound (prof : Profile) (s : State)
    (rLo rHi rSlo rShi : X64Reg)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (x64U128AddBytes rLo rHi rSlo rShi)) :
    ExecSteps prof 2 s (fun s' =>
      let lo0 := s.cpu.gpr.get rLo
      let hi0 := s.cpu.gpr.get rHi
      let slo := s.cpu.gpr.get rSlo
      let shi := s.cpu.gpr.get rShi
      let carry := decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
      StateAt s s' (s.cpu.rip.add 6)
        ((s.cpu.gpr.set rLo (lo0 + slo)).set rHi (hi0 + shi + if carry then 1#64 else 0#64))) := by
  have h1 := step_add64rr_cf prof s rLo rSlo htf hcode.append_left
  refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 (fun s1 hs1 => ?_)
  have hcode1 : BytesAt prof.feat s1 s1.cpu.rip (adc64rr rHi rShi) := by
    rw [hs1.base.rip_eq]
    exact hs1.base.bytesAt (by simpa [x64U128AddBytes, alu64rr] using hcode.append_right)
  have h2 := step_adc64rr prof s1 rHi rShi hs1.base.tf_false hcode1
  refine h2.mono (fun s2 hs2 => ?_)
  have hst := hs1.base.trans hs2
  have hrip : (s.cpu.rip.add 3).add 3 = s.cpu.rip.add 6 := addr_add_add s.cpu.rip 3 3
  have hhi1 : s1.cpu.gpr.get rHi = s.cpu.gpr.get rHi := by
    rw [hs1.base.gprs_eq, gprs_get_set_ne _ hneLoHi]
  have hshi1 : s1.cpu.gpr.get rShi = s.cpu.gpr.get rShi := by
    rw [hs1.base.gprs_eq, gprs_get_set_ne _ hneLoShi]
  rw [hhi1, hshi1, hs1.flags, hs1.base.rip_eq, hrip, hs1.base.gprs_eq] at hst
  exact hst

/-- **x86-64 `ZellicX86` `SUB+SBB` Soundness (`exec2_x64_u128Sub_sound`):**
    Executing `SUB r_lo, r_slo; SBB r_hi, r_shi` over `ZellicX86` (`ExecSteps prof 2`)
    across ALL `QuietOracle`s computes the exact 2-limb 128-bit difference `(lo', hi')`! -/
theorem exec2_x64_u128Sub_sound (prof : Profile) (s : State)
    (rLo rHi rSlo rShi : X64Reg)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (x64U128SubBytes rLo rHi rSlo rShi)) :
    ExecSteps prof 2 s (fun s' =>
      let lo0 := s.cpu.gpr.get rLo
      let hi0 := s.cpu.gpr.get rHi
      let slo := s.cpu.gpr.get rSlo
      let shi := s.cpu.gpr.get rShi
      let borrow := decide (lo0.toNat < slo.toNat)
      StateAt s s' (s.cpu.rip.add 6)
        ((s.cpu.gpr.set rLo (lo0 - slo)).set rHi (hi0 - shi - if borrow then 1#64 else 0#64))) := by
  have h1 := step_sub64rr_cf prof s rLo rSlo htf hcode.append_left
  refine ExecSteps.trans (n1 := 1) (n2 := 1) h1 (fun s1 hs1 => ?_)
  have hcode1 : BytesAt prof.feat s1 s1.cpu.rip (sbb64rr rHi rShi) := by
    rw [hs1.base.rip_eq]
    exact hs1.base.bytesAt (by simpa [x64U128SubBytes, alu64rr] using hcode.append_right)
  have h2 := step_sbb64rr prof s1 rHi rShi hs1.base.tf_false hcode1
  refine h2.mono (fun s2 hs2 => ?_)
  have hst := hs1.base.trans hs2
  have hrip : (s.cpu.rip.add 3).add 3 = s.cpu.rip.add 6 := addr_add_add s.cpu.rip 3 3
  have hhi1 : s1.cpu.gpr.get rHi = s.cpu.gpr.get rHi := by
    rw [hs1.base.gprs_eq, gprs_get_set_ne _ hneLoHi]
  have hshi1 : s1.cpu.gpr.get rShi = s.cpu.gpr.get rShi := by
    rw [hs1.base.gprs_eq, gprs_get_set_ne _ hneLoShi]
  rw [hhi1, hshi1, hs1.flags, hs1.base.rip_eq, hrip, hs1.base.gprs_eq] at hst
  exact hst

private theorem sext_int32_4 : ((4 : Int32).toBitVec.signExtend 64) = 4#64 := by decide
private theorem sext_int32_3 : ((3 : Int32).toBitVec.signExtend 64) = 3#64 := by decide
private theorem len_sub64ri_4 (r : X64Reg) : (alu64ri32 .sub r (4 : Int32)).length = 4 := by
  simp [alu64ri32, fitsInt8]
private theorem len_sub64ri_3 (r : X64Reg) : (alu64ri32 .sub r (3 : Int32)).length = 4 := by
  simp [alu64ri32, fitsInt8]

/-- **x86-64 `ZellicX86` Branchless Exact-CU `u128` Addition (`exec6_x64_u128Add_exact_cu_sound`):**
    Executing the 6-instruction (21-byte) 100%-branchless sequence
    `MOV r_tmp, r_cu; SUB r_tmp, 4; SUB r_cu, 3; ADD r_lo, r_slo; CMOVB r_cu, r_tmp; ADC r_hi, r_shi`
    over `ZellicX86` (`ExecSteps prof 6`) across ALL `QuietOracle`s computes the exact 128-bit
    sum `(lo', hi')` AND exact data-dependent Solana consensus CU `r_cu' = r_cu - (3 + carry)`! -/
theorem exec6_x64_u128Add_exact_cu_sound (prof : Profile) (s : State)
    (rLo rHi rSlo rShi rCu rTmp : X64Reg)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (hneCuLo : rCu ≠ rLo) (hneCuHi : rCu ≠ rHi) (hneCuSlo : rCu ≠ rSlo) (hneCuShi : rCu ≠ rShi)
    (hneTmpLo : rTmp ≠ rLo) (hneTmpHi : rTmp ≠ rHi) (hneTmpSlo : rTmp ≠ rSlo)
    (hneTmpShi : rTmp ≠ rShi) (hneTmpCu : rTmp ≠ rCu)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (x64U128AddExactCuBytes rLo rHi rSlo rShi rCu rTmp)) :
    ExecSteps prof 6 s (fun s' =>
      let lo0 := s.cpu.gpr.get rLo
      let hi0 := s.cpu.gpr.get rHi
      let slo := s.cpu.gpr.get rSlo
      let shi := s.cpu.gpr.get rShi
      let cu0 := s.cpu.gpr.get rCu
      let carry := decide (2 ^ 64 ≤ lo0.toNat + slo.toNat)
      StateAt s s' (s.cpu.rip.add 21)
        ((((s.cpu.gpr.set rTmp (cu0 - 4#64)).set rCu (cu0 - if carry then 4#64 else 3#64)).set rLo (lo0 + slo)).set rHi
          (hi0 + shi + if carry then 1#64 else 0#64))) := by
  have hcode' : BytesAt prof.feat s s.cpu.rip
      (mov64rr rTmp rCu ++
        (alu64ri32 .sub rTmp (4 : Int32) ++
          (alu64ri32 .sub rCu (3 : Int32) ++
            (alu64rr .add rLo rSlo ++
              (cmovb64rr rCu rTmp ++ adc64rr rHi rShi))))) := by
    simpa [x64U128AddExactCuBytes, List.append_assoc] using hcode
  -- Slice code footprints at exact offsets 0, 3, 7, 11, 14, 18 (total 21 bytes):
  have hc0 : BytesAt prof.feat s s.cpu.rip (mov64rr rTmp rCu) := hcode'.append_left
  have hr1 := hcode'.append_right
  have hc1 : BytesAt prof.feat s (s.cpu.rip.add 3) (alu64ri32 .sub rTmp (4 : Int32)) := by
    simpa [mov64rr] using hr1.append_left
  have hr2 := hr1.append_right
  have hc2 : BytesAt prof.feat s (s.cpu.rip.add 7) (alu64ri32 .sub rCu (3 : Int32)) := by
    simpa [mov64rr, len_sub64ri_4, addr_add_add] using hr2.append_left
  have hr3 := hr2.append_right
  have hc3 : BytesAt prof.feat s (s.cpu.rip.add 11) (alu64rr .add rLo rSlo) := by
    simpa [mov64rr, len_sub64ri_4, len_sub64ri_3, addr_add_add] using hr3.append_left
  have hr4 := hr3.append_right
  have hc4 : BytesAt prof.feat s (s.cpu.rip.add 14) (cmovb64rr rCu rTmp) := by
    simpa [mov64rr, len_sub64ri_4, len_sub64ri_3, alu64rr, addr_add_add] using hr4.append_left
  have hr5 := hr4.append_right
  have hc5 : BytesAt prof.feat s (s.cpu.rip.add 18) (adc64rr rHi rShi) := by
    simpa [mov64rr, len_sub64ri_4, len_sub64ri_3, alu64rr, cmovb64rr, addr_add_add] using hr5
  -- Step 1: `MOV r_tmp, r_cu`
  refine ExecSteps.trans (n1 := 1) (n2 := 5) (step_mov64rr prof s rTmp rCu htf hc0) (fun s1 hs1 => ?_)
  -- Step 2: `SUB r_tmp, 4`
  have hs2_step := step_alu64ri32 prof s1 .sub (by decide) rTmp (4 : Int32) hs1.tf_false
    (by rw [hs1.rip_eq]; exact hs1.bytesAt hc1)
  refine ExecSteps.trans (n1 := 1) (n2 := 4) hs2_step (fun s2 hs2 => ?_)
  have hs02 : StateAt s s2 (s.cpu.rip.add 7) (s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)) := by
    have ht := hs1.trans hs2
    rw [hs1.rip_eq, len_sub64ri_4, addr_add_add, hs1.gprs_eq, evalX64Alu,
        gprs_get_set_self, sext_int32_4, gprs_set_set_self] at ht
    exact ht
  -- Step 3: `SUB r_cu, 3`
  have hs3_step := step_alu64ri32 prof s2 .sub (by decide) rCu (3 : Int32) hs02.tf_false
    (by rw [hs02.rip_eq]; exact hs02.bytesAt hc2)
  refine ExecSteps.trans (n1 := 1) (n2 := 3) hs3_step (fun s3 hs3 => ?_)
  have hs03 : StateAt s s3 (s.cpu.rip.add 11)
      ((s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)).set rCu (s.cpu.gpr.get rCu - 3#64)) := by
    have ht := hs02.trans hs3
    rw [hs02.rip_eq, len_sub64ri_3, addr_add_add, hs02.gprs_eq, evalX64Alu,
        gprs_get_set_ne _ hneTmpCu, sext_int32_3] at ht
    exact ht
  -- Step 4: `ADD r_lo, r_slo` (sets `CF = carry`)
  have hs4_step := step_add64rr_cf prof s3 rLo rSlo hs03.tf_false
    (by rw [hs03.rip_eq]; exact hs03.bytesAt hc3)
  refine ExecSteps.trans (n1 := 1) (n2 := 2) hs4_step (fun s4 hs4 => ?_)
  have hlo3 : s3.cpu.gpr.get rLo = s.cpu.gpr.get rLo := by
    rw [hs03.gprs_eq, gprs_get_set_ne _ hneCuLo, gprs_get_set_ne _ hneTmpLo]
  have hslo3 : s3.cpu.gpr.get rSlo = s.cpu.gpr.get rSlo := by
    rw [hs03.gprs_eq, gprs_get_set_ne _ hneCuSlo, gprs_get_set_ne _ hneTmpSlo]
  have hs04 : StateAt s s4 (s.cpu.rip.add 14)
      (((s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)).set rCu (s.cpu.gpr.get rCu - 3#64)).set rLo
        (s.cpu.gpr.get rLo + s.cpu.gpr.get rSlo)) := by
    have ht := hs03.trans hs4.base
    rw [hlo3, hslo3, hs03.rip_eq, addr_add_add, hs03.gprs_eq] at ht
    exact ht
  have hcf4 : s4.cpu.rflags.cf = decide (2 ^ 64 ≤ (s.cpu.gpr.get rLo).toNat + (s.cpu.gpr.get rSlo).toNat) := by
    rw [hs4.flags, hlo3, hslo3]
  -- Step 5: `CMOVB r_cu, r_tmp` (updates `r_cu := cu0 - (if carry then 4 else 3)`, preserves `CF`!)
  have hs5_step := step_cmovb64rr prof s4 rCu rTmp hs04.tf_false
    (by rw [hs04.rip_eq]; exact hs04.bytesAt hc4)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs5_step (fun s5 hs5 => ?_)
  have htmp4 : s4.cpu.gpr.get rTmp = s.cpu.gpr.get rCu - 4#64 := by
    rw [hs04.gprs_eq, gprs_get_set_ne _ hneTmpLo.symm, gprs_get_set_ne _ hneTmpCu.symm, gprs_get_set_self]
  have hs05 : StateAt s s5 (s.cpu.rip.add 18)
      (((s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)).set rCu
          (s.cpu.gpr.get rCu - if decide (2 ^ 64 ≤ (s.cpu.gpr.get rLo).toNat + (s.cpu.gpr.get rSlo).toNat) then 4#64 else 3#64)).set rLo
        (s.cpu.gpr.get rLo + s.cpu.gpr.get rSlo)) := by
    have ht := hs04.trans hs5.base
    rw [hs04.rip_eq, addr_add_add, hcf4, htmp4, hs04.gprs_eq] at ht
    generalize decide (2 ^ 64 ≤ (s.cpu.gpr.get rLo).toNat + (s.cpu.gpr.get rSlo).toNat) = d at ht ⊢
    cases d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      exact ht
    | true =>
      simp only [↓reduceIte] at ht ⊢
      rw [gprs_set_set_comm _ hneCuLo.symm, gprs_set_set_self] at ht
      exact ht
  have hcf5 : s5.cpu.rflags.cf = decide (2 ^ 64 ≤ (s.cpu.gpr.get rLo).toNat + (s.cpu.gpr.get rSlo).toNat) := by
    rw [hs5.flags, hcf4]
  -- Step 6: `ADC r_hi, r_shi`
  have hs6_step := step_adc64rr prof s5 rHi rShi hs05.tf_false
    (by rw [hs05.rip_eq]; exact hs05.bytesAt hc5)
  refine hs6_step.mono (fun s6 hs6 => ?_)
  have hhi5 : s5.cpu.gpr.get rHi = s.cpu.gpr.get rHi := by
    rw [hs05.gprs_eq, gprs_get_set_ne _ hneLoHi, gprs_get_set_ne _ hneCuHi, gprs_get_set_ne _ hneTmpHi]
  have hshi5 : s5.cpu.gpr.get rShi = s.cpu.gpr.get rShi := by
    rw [hs05.gprs_eq, gprs_get_set_ne _ hneLoShi, gprs_get_set_ne _ hneCuShi, gprs_get_set_ne _ hneTmpShi]
  have ht := hs05.trans hs6
  rw [hhi5, hshi5, hcf5, hs05.rip_eq, addr_add_add, hs05.gprs_eq] at ht
  exact ht

/-- **x86-64 `ZellicX86` Branchless Exact-CU `u128` Subtraction (`exec6_x64_u128Sub_exact_cu_sound`):**
    Executing the 6-instruction (21-byte) 100%-branchless sequence
    `MOV r_tmp, r_cu; SUB r_tmp, 4; SUB r_cu, 3; SUB r_lo, r_slo; CMOVB r_cu, r_tmp; SBB r_hi, r_shi`
    over `ZellicX86` (`ExecSteps prof 6`) across ALL `QuietOracle`s computes the exact 128-bit
    difference `(lo', hi')` AND exact data-dependent Solana consensus CU `r_cu' = r_cu - (3 + borrow)`! -/
theorem exec6_x64_u128Sub_exact_cu_sound (prof : Profile) (s : State)
    (rLo rHi rSlo rShi rCu rTmp : X64Reg)
    (hneLoHi : rLo ≠ rHi) (hneLoShi : rLo ≠ rShi)
    (hneCuLo : rCu ≠ rLo) (hneCuHi : rCu ≠ rHi) (hneCuSlo : rCu ≠ rSlo) (hneCuShi : rCu ≠ rShi)
    (hneTmpLo : rTmp ≠ rLo) (hneTmpHi : rTmp ≠ rHi) (hneTmpSlo : rTmp ≠ rSlo)
    (hneTmpShi : rTmp ≠ rShi) (hneTmpCu : rTmp ≠ rCu)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (x64U128SubExactCuBytes rLo rHi rSlo rShi rCu rTmp)) :
    ExecSteps prof 6 s (fun s' =>
      let lo0 := s.cpu.gpr.get rLo
      let hi0 := s.cpu.gpr.get rHi
      let slo := s.cpu.gpr.get rSlo
      let shi := s.cpu.gpr.get rShi
      let cu0 := s.cpu.gpr.get rCu
      let borrow := decide (lo0.toNat < slo.toNat)
      StateAt s s' (s.cpu.rip.add 21)
        ((((s.cpu.gpr.set rTmp (cu0 - 4#64)).set rCu (cu0 - if borrow then 4#64 else 3#64)).set rLo (lo0 - slo)).set rHi
          (hi0 - shi - if borrow then 1#64 else 0#64))) := by
  have hcode' : BytesAt prof.feat s s.cpu.rip
      (mov64rr rTmp rCu ++
        (alu64ri32 .sub rTmp (4 : Int32) ++
          (alu64ri32 .sub rCu (3 : Int32) ++
            (alu64rr .sub rLo rSlo ++
              (cmovb64rr rCu rTmp ++ sbb64rr rHi rShi))))) := by
    simpa [x64U128SubExactCuBytes, List.append_assoc] using hcode
  have hc0 : BytesAt prof.feat s s.cpu.rip (mov64rr rTmp rCu) := hcode'.append_left
  have hr1 := hcode'.append_right
  have hc1 : BytesAt prof.feat s (s.cpu.rip.add 3) (alu64ri32 .sub rTmp (4 : Int32)) := by
    simpa [mov64rr] using hr1.append_left
  have hr2 := hr1.append_right
  have hc2 : BytesAt prof.feat s (s.cpu.rip.add 7) (alu64ri32 .sub rCu (3 : Int32)) := by
    simpa [mov64rr, len_sub64ri_4, addr_add_add] using hr2.append_left
  have hr3 := hr2.append_right
  have hc3 : BytesAt prof.feat s (s.cpu.rip.add 11) (alu64rr .sub rLo rSlo) := by
    simpa [mov64rr, len_sub64ri_4, len_sub64ri_3, addr_add_add] using hr3.append_left
  have hr4 := hr3.append_right
  have hc4 : BytesAt prof.feat s (s.cpu.rip.add 14) (cmovb64rr rCu rTmp) := by
    simpa [mov64rr, len_sub64ri_4, len_sub64ri_3, alu64rr, addr_add_add] using hr4.append_left
  have hr5 := hr4.append_right
  have hc5 : BytesAt prof.feat s (s.cpu.rip.add 18) (sbb64rr rHi rShi) := by
    simpa [mov64rr, len_sub64ri_4, len_sub64ri_3, alu64rr, cmovb64rr, addr_add_add] using hr5
  refine ExecSteps.trans (n1 := 1) (n2 := 5) (step_mov64rr prof s rTmp rCu htf hc0) (fun s1 hs1 => ?_)
  have hs2_step := step_alu64ri32 prof s1 .sub (by decide) rTmp (4 : Int32) hs1.tf_false
    (by rw [hs1.rip_eq]; exact hs1.bytesAt hc1)
  refine ExecSteps.trans (n1 := 1) (n2 := 4) hs2_step (fun s2 hs2 => ?_)
  have hs02 : StateAt s s2 (s.cpu.rip.add 7) (s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)) := by
    have ht := hs1.trans hs2
    rw [hs1.rip_eq, len_sub64ri_4, addr_add_add, hs1.gprs_eq, evalX64Alu,
        gprs_get_set_self, sext_int32_4, gprs_set_set_self] at ht
    exact ht
  have hs3_step := step_alu64ri32 prof s2 .sub (by decide) rCu (3 : Int32) hs02.tf_false
    (by rw [hs02.rip_eq]; exact hs02.bytesAt hc2)
  refine ExecSteps.trans (n1 := 1) (n2 := 3) hs3_step (fun s3 hs3 => ?_)
  have hs03 : StateAt s s3 (s.cpu.rip.add 11)
      ((s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)).set rCu (s.cpu.gpr.get rCu - 3#64)) := by
    have ht := hs02.trans hs3
    rw [hs02.rip_eq, len_sub64ri_3, addr_add_add, hs02.gprs_eq, evalX64Alu,
        gprs_get_set_ne _ hneTmpCu, sext_int32_3] at ht
    exact ht
  have hs4_step := step_sub64rr_cf prof s3 rLo rSlo hs03.tf_false
    (by rw [hs03.rip_eq]; exact hs03.bytesAt hc3)
  refine ExecSteps.trans (n1 := 1) (n2 := 2) hs4_step (fun s4 hs4 => ?_)
  have hlo3 : s3.cpu.gpr.get rLo = s.cpu.gpr.get rLo := by
    rw [hs03.gprs_eq, gprs_get_set_ne _ hneCuLo, gprs_get_set_ne _ hneTmpLo]
  have hslo3 : s3.cpu.gpr.get rSlo = s.cpu.gpr.get rSlo := by
    rw [hs03.gprs_eq, gprs_get_set_ne _ hneCuSlo, gprs_get_set_ne _ hneTmpSlo]
  have hs04 : StateAt s s4 (s.cpu.rip.add 14)
      (((s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)).set rCu (s.cpu.gpr.get rCu - 3#64)).set rLo
        (s.cpu.gpr.get rLo - s.cpu.gpr.get rSlo)) := by
    have ht := hs03.trans hs4.base
    rw [hlo3, hslo3, hs03.rip_eq, addr_add_add, hs03.gprs_eq] at ht
    exact ht
  have hcf4 : s4.cpu.rflags.cf = decide ((s.cpu.gpr.get rLo).toNat < (s.cpu.gpr.get rSlo).toNat) := by
    rw [hs4.flags, hlo3, hslo3]
  have hs5_step := step_cmovb64rr prof s4 rCu rTmp hs04.tf_false
    (by rw [hs04.rip_eq]; exact hs04.bytesAt hc4)
  refine ExecSteps.trans (n1 := 1) (n2 := 1) hs5_step (fun s5 hs5 => ?_)
  have htmp4 : s4.cpu.gpr.get rTmp = s.cpu.gpr.get rCu - 4#64 := by
    rw [hs04.gprs_eq, gprs_get_set_ne _ hneTmpLo.symm, gprs_get_set_ne _ hneTmpCu.symm, gprs_get_set_self]
  have hs05 : StateAt s s5 (s.cpu.rip.add 18)
      (((s.cpu.gpr.set rTmp (s.cpu.gpr.get rCu - 4#64)).set rCu
          (s.cpu.gpr.get rCu - if decide ((s.cpu.gpr.get rLo).toNat < (s.cpu.gpr.get rSlo).toNat) then 4#64 else 3#64)).set rLo
        (s.cpu.gpr.get rLo - s.cpu.gpr.get rSlo)) := by
    have ht := hs04.trans hs5.base
    rw [hs04.rip_eq, addr_add_add, hcf4, htmp4, hs04.gprs_eq] at ht
    generalize decide ((s.cpu.gpr.get rLo).toNat < (s.cpu.gpr.get rSlo).toNat) = d at ht ⊢
    cases d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      exact ht
    | true =>
      simp only [↓reduceIte] at ht ⊢
      rw [gprs_set_set_comm _ hneCuLo.symm, gprs_set_set_self] at ht
      exact ht
  have hcf5 : s5.cpu.rflags.cf = decide ((s.cpu.gpr.get rLo).toNat < (s.cpu.gpr.get rSlo).toNat) := by
    rw [hs5.flags, hcf4]
  have hs6_step := step_sbb64rr prof s5 rHi rShi hs05.tf_false
    (by rw [hs05.rip_eq]; exact hs05.bytesAt hc5)
  refine hs6_step.mono (fun s6 hs6 => ?_)
  have hhi5 : s5.cpu.gpr.get rHi = s.cpu.gpr.get rHi := by
    rw [hs05.gprs_eq, gprs_get_set_ne _ hneLoHi, gprs_get_set_ne _ hneCuHi, gprs_get_set_ne _ hneTmpHi]
  have hshi5 : s5.cpu.gpr.get rShi = s.cpu.gpr.get rShi := by
    rw [hs05.gprs_eq, gprs_get_set_ne _ hneLoShi, gprs_get_set_ne _ hneCuShi, gprs_get_set_ne _ hneTmpShi]
  have ht := hs05.trans hs6
  rw [hhi5, hshi5, hcf5, hs05.rip_eq, addr_add_add, hs05.gprs_eq] at ht
  exact ht

end X64U128Hardware

/-! ## Section 6: Concrete Non-Vacuity Witnesses (Pinocchio/Anchor & Orca/SPL) & Full Axiom Gate -/

section ConcreteWitnesses

/-- Count `(checkedWindowCount, fastMemOpCount)` produced by `windowedRce` (structural `O(N)`). -/
def countRceOps (prog : IrProg) : Nat × Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat × Nat
    | 0, _, cw, fm => (cw, fm)
    | rem + 1, i, cw, fm =>
      match prog.ops[i]! with
      | some (.checkedWindow _ _ _ _ _) => go rem (i + 1) (cw + 1) fm
      | some (.fastMemLoad _ _ _ _)
      | some (.fastMemStoreReg _ _ _ _)
      | some (.fastMemStoreImm _ _ _ _) => go rem (i + 1) cw (fm + 1)
      | _ => go rem (i + 1) cw fm
  go prog.ops.size 0 0 0

/-- Concrete Pinocchio/Anchor derived-pointer account deserialization kernel:
    ```
    0: r6 = r1               -- copy input buffer pointer
    1: load r2, [r6 + 0]     -- read account discriminator / header
    2: r7 = r6               -- derive second pointer
    3: add64 r7, 88          -- advance to account data payload
    4: load r3, [r7 + 0]     -- load balance field
    5: store [r7 + 8], r3    -- store updated field
    6: exit
    ``` -/
def pinocchioDerivedPtrIr : IrProg :=
  { version  := .v0
    entryPc  := 0
    numSlots := 7
    ops      := #[
      some (.sbpf (.alu64Reg .mov 6 1)),
      some (.sbpf (.ldx .b8 2 6 0)),
      some (.sbpf (.alu64Reg .mov 7 6)),
      some (.sbpf (.alu64Imm .add 7 88)),
      some (.sbpf (.ldx .b8 3 7 0)),
      some (.sbpf (.stx .b8 7 3 8)),
      some (.sbpf .exit)
    ]
    isLeader := #[true, false, false, false, false, false, false] }

/-- **Non-Vacuity Witness 1a:** Without `normalizeAffineMemOrigins`, `windowedRce` only
    coalesces the `r7`-based pair (`[r7+0]`, `[r7+8]`) into one window plus one `fastMem` op
    (`(1, 1)`): because `r1` was copied into `r6` and offset into `r7`, the `[r6+0]` access sits
    on a different base register and stays on the fully checked slow path. -/
theorem pinocchio_without_affine_partial_rce :
    countRceOps (windowedRce pinocchioDerivedPtrIr) = (1, 1) := by decide +kernel

/-- **Non-Vacuity Witness 1b:** `normalizeAffineMemOrigins` rewrites all 3 derived memory
    accesses (`[r6+0] → [r1+0]`, `[r7+0] → [r1+88]`, `[r7+8] → [r1+96]`)! -/
theorem pinocchio_affine_rewrites_all_three :
    countAffineRewrites pinocchioDerivedPtrIr (normalizeAffineMemOrigins pinocchioDerivedPtrIr) = 3 := by
  decide +kernel

/-- **Non-Vacuity Witness 1c:** Feeding `normalizeAffineMemOrigins` directly into `windowedRce`
    coalesces ALL 3 derived-pointer accesses into ONE single `checkedWindow` on `r1` (`[0, 104)`)
    plus 2 `fastMem` ops (`(1, 2)`)! -/
theorem pinocchio_with_affine_single_window :
    countRceOps (windowedRce (normalizeAffineMemOrigins pinocchioDerivedPtrIr)) = (1, 2) := by
  decide +kernel

/-- Concrete Orca/SPL `u128` addition carry-diamond (`(r3:r2) += (r5:r4)`):
    ```
    0: add64 r2, r4
    1: jge64 r2, r4, +1
    2: add64 r3, 1
    3: add64 r3, r5
    4: exit
    ``` -/
def orcaU128AddIr : IrProg :=
  { version  := .v0
    entryPc  := 0
    numSlots := 5
    ops      := #[
      some (.sbpf (.alu64Reg .add 2 4)),
      some (.sbpf (.jcc64Reg .ge 2 4 1)),
      some (.sbpf (.alu64Imm .add 3 1)),
      some (.sbpf (.alu64Reg .add 3 5)),
      some (.sbpf .exit)
    ]
    isLeader := #[true, false, true, true, false] }

/-- Concrete Orca/SPL `u128` subtraction borrow-diamond (`(r3:r2) -= (r5:r4)`):
    ```
    0: jge64 r2, r4, +1
    1: sub64 r3, 1
    2: sub64 r2, r4
    3: sub64 r3, r5
    4: exit
    ``` -/
def orcaU128SubIr : IrProg :=
  { version  := .v0
    entryPc  := 0
    numSlots := 5
    ops      := #[
      some (.sbpf (.jcc64Reg .ge 2 4 1)),
      some (.sbpf (.alu64Imm .sub 3 1)),
      some (.sbpf (.alu64Reg .sub 2 4)),
      some (.sbpf (.alu64Reg .sub 3 5)),
      some (.sbpf .exit)
    ]
    isLeader := #[true, false, true, false, false] }

/-- **Non-Vacuity Witness 2a:** `u128CarryPass` recovers the Orca/SPL `u128` addition diamond
    even when `isLeader[2] = isLeader[3] = true` (as produced by `verifyProgram`)! -/
theorem orca_u128Add_recovered :
    countU128CarryOps (u128CarryPass orcaU128AddIr) = (1, 0) := by decide +kernel

/-- **Non-Vacuity Witness 2b:** `u128CarryPass` recovers the Orca/SPL `u128` subtraction diamond! -/
theorem orca_u128Sub_recovered :
    countU128CarryOps (u128CarryPass orcaU128SubIr) = (0, 1) := by decide +kernel

/-- **Non-Vacuity Witness 2c:** Concrete execution confirms exact data-dependent Solana CU
    metering: `carry = 0` consumes `3 + 1(exit) = 4` CUs while `carry = 1` consumes `4 + 1(exit) = 5` CUs! -/
theorem orca_u128Add_concrete_cu_exact :
    let stNoCarry : VmState :=
      { regs := #[0, 0, 10, 5, 20, 7, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := default }
    let stCarry : VmState :=
      { regs := #[0, 0, 0xFFFFFFFFFFFFFFFF, 5, 1, 7, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := default }
    let out0 := runCarryFuel (u128CarryPass orcaU128AddIr) defaultSyscallHandler 10 stNoCarry
    let out1 := runCarryFuel (u128CarryPass orcaU128AddIr) defaultSyscallHandler 10 stCarry
    (match out0 with | .halt .ok vm => (vm.getReg 2, vm.getReg 3, vm.cu) | _ => (0, 0, 0)) = (30, 12, 96) ∧
    (match out1 with | .halt .ok vm => (vm.getReg 2, vm.getReg 3, vm.cu) | _ => (0, 0, 0)) = (0, 13, 95) := by
  dsimp only
  exact ⟨by decide +kernel, by decide +kernel⟩

end ConcreteWitnesses

/-! ## Compile-Time 3-Axiom Verification Gate (`#trjitt_verify_axioms`) -/

-- Section 1: Affine Pointer-Origin Normalization & Derived-Pointer RCE
#trjitt_verify_axioms normalizeAffineMemOrigins_sound
#trjitt_verify_axioms affineThenWindowedRce_sound

-- Section 2: Universal 128-Bit Carry/Borrow Arithmetic Algebra
#trjitt_verify_axioms u128_branch_carry_eq_adc
#trjitt_verify_axioms u128_branch_carry_bv128
#trjitt_verify_axioms u128_branch_borrow_eq_sbc
#trjitt_verify_axioms u128_branch_borrow_bv128

-- Section 3: 1-Pass `u128CarryPass` & Composed `spaceAgeOptimize` Soundness
#trjitt_verify_axioms u128CarryPass_sound
#trjitt_verify_axioms spaceAgeOptimize_sound

-- Section 4: ARMv8-A `LNSym` Machine-Code & Branchless Exact-CU Certifications
#trjitt_verify_axioms decode_encodeAdds64
#trjitt_verify_axioms decode_encodeSubs64
#trjitt_verify_axioms decode_encodeAdc64
#trjitt_verify_axioms decode_encodeSbc64
#trjitt_verify_axioms decode_encodeSubReg64
#trjitt_verify_axioms decode_encodeSubImm64
#trjitt_verify_axioms stepi_encodeAdds64
#trjitt_verify_axioms stepi_encodeSubs64
#trjitt_verify_axioms stepi_encodeAdc64
#trjitt_verify_axioms stepi_encodeAdc64_xzr
#trjitt_verify_axioms stepi_encodeSbc64
#trjitt_verify_axioms stepi_encodeSbc64_xzr
#trjitt_verify_axioms run2_arm64_u128Add_sound
#trjitt_verify_axioms run5_arm64_u128Add_exact_cu_sound
#trjitt_verify_axioms run2_arm64_u128Sub_sound
#trjitt_verify_axioms run4_arm64_u128Sub_exact_cu_sound
#trjitt_verify_axioms run3_arm64_u128Sub_batched_cu_sound

-- Section 5: x86-64 `ZellicX86` Machine-Code & Branchless Exact-CU Certifications
#trjitt_verify_axioms decode_adc64rr
#trjitt_verify_axioms decode_sbb64rr
#trjitt_verify_axioms decode_cmovb64rr
#trjitt_verify_axioms step_add64rr_cf
#trjitt_verify_axioms step_sub64rr_cf
#trjitt_verify_axioms step_adc64rr
#trjitt_verify_axioms step_sbb64rr
#trjitt_verify_axioms step_cmovb64rr
#trjitt_verify_axioms exec2_x64_u128Add_sound
#trjitt_verify_axioms exec2_x64_u128Sub_sound
#trjitt_verify_axioms exec6_x64_u128Add_exact_cu_sound
#trjitt_verify_axioms exec6_x64_u128Sub_exact_cu_sound

-- Section 6: Concrete Non-Vacuity Witnesses
#trjitt_verify_axioms pinocchio_without_affine_partial_rce
#trjitt_verify_axioms pinocchio_affine_rewrites_all_three
#trjitt_verify_axioms pinocchio_with_affine_single_window
#trjitt_verify_axioms orca_u128Add_recovered
#trjitt_verify_axioms orca_u128Sub_recovered
#trjitt_verify_axioms orca_u128Add_concrete_cu_exact

/-! ## Verified pass instance -/

theorem normalizeAffineMemOrigins_entryPc (prog : IrProg) :
    (normalizeAffineMemOrigins prog).entryPc = prog.entryPc := by
  unfold normalizeAffineMemOrigins
  split <;> rfl

/-- Affine memory-origin normalization (control-flow sensitive: sound from entry states). -/
def _root_.Trjitt.Pass.Contract.VerifiedIrPass.normalizeAffineMemOrigins : VerifiedIrPass where
  name       := "normalizeAffineMemOrigins"
  run        := Trjitt.Pass.SpaceAge1Pass.normalizeAffineMemOrigins
  entryPc_eq := normalizeAffineMemOrigins_entryPc
  sound      := fun prog _ hsys fuel st hst => OutcomeObsEq.of_eq
    (normalizeAffineMemOrigins_sound prog hsys fuel st hst.regsWf hst.pc hst.frames)

#trjitt_verify_axioms normalizeAffineMemOrigins_entryPc

end Trjitt.Pass.SpaceAge1Pass
