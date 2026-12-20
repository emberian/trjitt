import Trjitt.AxiomGate
import Trjitt.SvmSyscalls
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.MachPlan
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.Arm64ProofBase
import Trjitt.Backend.X64Emit
import Trjitt.Backend.X64ProofBase
import Trjitt.Backend.TargetCfgSim

/-!
# Persistent Code-Ownership Logic, Hoare Emitter Combinators, & Hot/Cold Trace Split (`Trjitt.Backend.CodeSep`)

Shared, target-independent + dual-ISA (`LNSym` ARMv8-A & `ZellicX86` Zen 5) foundation separating
**Phase A (Linker / Layout establishing persistent code ownership `CodeSliceAt` / `Arm64WordsAt` /
`X64BytesAt` over the finalized `ByteArray`)** from **Phase B (Operational Hoare stepping with zero
mention of `CodeBuf`, `fixups`, or `2^32`)**:

1. **Zero-`ForInStep` Hoare-Typed Combinators (`foldRange`, `foldArray`):**
   - Tail-recursive ascending `foldRange` and `foldArray` with `@[simp]` step equations,
     indexed/relational invariants (`foldRange_inv`, `foldArray_inv`, `foldRange_rel`, `foldArray_rel`),
     monotone preorder accumulation (`foldRange_mono`, `foldArray_mono`), mid-loop extraction
     (`foldRange_at_step`, `foldArray_at_elem`), and 1-line bridges from `forIn` loops
     (`stdRange_forIn_eq_foldRange`, `array_forIn_eq_foldArray`).
2. **Intuitionistic / Persistent Relocatable Code-Ownership Predicates (`CodeSliceAt`):**
   - `codeSliceAt_nil`, `codeSliceAt_singleton`, `codeSliceAt_append_iff`, `codeSliceAt_cons_iff`,
     `codeSliceAt_mono`, and `codeSliceAt_subslice` decompose arbitrary multi-instruction blocks
     in a single `rw [codeSliceAt_append_iff]`.
3. **ARMv8-A `LNSym` Bridge (`Arm64WordsAt`):**
   - `arm64WordsAt_append_iff`, `programLoadedAt_of_arm64WordsAt`, `fetch_inst_of_arm64WordsAt_head`,
     and 1-line `applyArm64Fixups` bridges (`arm64WordsAt_of_pure_span`, `arm64WordsAt_of_patched_b`,
     `arm64WordsAt_of_patched_bl`, `arm64WordsAt_of_patched_bcond`, `arm64WordsAt_of_patched_cbz`,
     `arm64WordsAt_of_patched_cbnz`, `arm64WordsAt_of_patched_adr`).
4. **Zen 5 `ZellicX86` Bridge (`X64BytesAt`), Production `finalizeX64CodeBuf` Relaxation Proofs,
   & Unified `rel8`/`rel32` Steppers:**
   - `x64BytesAt_append_iff`, `zellic_bytesAt_of_x64BytesAt`, `applyX64Rel32Fixups_*`, and complete
     linker theorems directly on production `X64Emit.finalizeX64CodeBuf`:
     `finalizeX64CodeBuf_pure_x64BytesAt`, `finalizeX64CodeBuf_relaxJmp_x64BytesAt`,
     `finalizeX64CodeBuf_relaxJcc_x64BytesAt`, `finalizeX64CodeBuf_fixedRel32_x64BytesAt`, and
     `finalizeX64CodeBuf_pcTable_x64BytesAt`, paired with unified `jmp_either_rel8_or_rel32_spec`
     and `jcc_either_rel8_or_rel32_spec`.
5. **Pettis–Hansen / LuaJIT Hot-vs-Cold Basic-Block Trace Partitioner (`partitionHotColdBlocks`):**
   - Classifies unconditional abort/fault, out-of-bounds overrun, abort/panic syscall trap, and
     nonzero error-return blocks (out-degree 0) as cold while pinning `entryBlockId` at position `0`,
     returning unboxed `(order : Array UInt32, invPos : Array UInt32)` with proved bijection
     (`partitionHotColdBlocks_perm`, `partitionHotColdBlocks_inv_right`), entry-front preservation
     (`partitionHotColdBlocks_entry_first`), and strict hot-before-cold ordering
     (`partitionHotColdBlocks_hot_before_cold`).

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO `Array (Option ...)`.
-/

namespace Trjitt.Backend.CodeSep

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.SvmSyscalls
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Backend
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim

/-! ### Internal Array & `UInt32` Utilities -/

private theorem toUInt32_toNat_exact {n : Nat} (hn : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem arr_get!_push_lt {α : Type u} [Inhabited α] (a : Array α) (x : α) {i : Nat}
    (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), getElem!_pos _ i hi, Array.getElem_push_lt hi]

private theorem arr_get!_push_eq {α : Type u} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem arr_get!_set!_self {α : Type u} [Inhabited α] (a : Array α) {i : Nat} (x : α)
    (hi : i < a.size) : (a.set! i x)[i]! = x := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ i (by simp [hi]), Array.getElem_setIfInBounds_self]

private theorem arr_get!_set!_ne {α : Type u} [Inhabited α] (a : Array α) {i j : Nat} (x : α)
    (hj : j < a.size) (hne : i ≠ j) : (a.set! i x)[j]! = a[j]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by simp [hj]),
      Array.getElem_setIfInBounds_ne hj hne, ← getElem!_pos a j hj]

/-! ## Part 1: Zero-`ForInStep` Hoare-Typed Combinators (`foldRange`, `foldArray`) -/

section HoareFolds

/-- Tail-recursive ascending fold over `[i, i + rem)` with zero `ForInStep` / `Id.run` overhead. -/
@[inline] def foldRangeFrom {α : Type u} (i rem : Nat) (acc : α) (f : Nat → α → α) : α :=
  match rem with
  | 0 => acc
  | k + 1 => foldRangeFrom (i + 1) k (f i acc) f

/-- Tail-recursive ascending fold over `0, 1, ..., n - 1` (`0` allocations, `0` `ForInStep`). -/
@[inline] def foldRange {α : Type u} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  foldRangeFrom 0 n init f

@[simp] theorem foldRangeFrom_zero {α : Type u} (i : Nat) (acc : α) (f : Nat → α → α) :
    foldRangeFrom i 0 acc f = acc := rfl

theorem foldRangeFrom_succ_right {α : Type u} (i n : Nat) (acc : α) (f : Nat → α → α) :
    foldRangeFrom i (n + 1) acc f = f (i + n) (foldRangeFrom i n acc f) := by
  induction n generalizing i acc with
  | zero => rfl
  | succ k ih =>
    conv => lhs; unfold foldRangeFrom
    conv => rhs; arg 2; unfold foldRangeFrom
    rw [ih (i + 1) (f i acc)]
    have hadd : i + 1 + k = i + (k + 1) := by omega
    rw [hadd]

theorem foldRangeFrom_add {α : Type u} (i a b : Nat) (acc : α) (f : Nat → α → α) :
    foldRangeFrom i (a + b) acc f = foldRangeFrom (i + a) b (foldRangeFrom i a acc f) f := by
  induction a generalizing i acc with
  | zero => simp [foldRangeFrom]
  | succ k ih =>
    rw [Nat.succ_add]
    conv => lhs; unfold foldRangeFrom
    conv => rhs; arg 3; unfold foldRangeFrom
    rw [ih (i + 1) (f i acc)]
    have hadd : i + 1 + k = i + (k + 1) := by omega
    rw [hadd]

@[simp] theorem foldRange_zero {α : Type u} (init : α) (f : Nat → α → α) :
    foldRange 0 init f = init := rfl

@[simp] theorem foldRange_succ {α : Type u} (n : Nat) (init : α) (f : Nat → α → α) :
    foldRange (n + 1) init f = f n (foldRange n init f) := by
  simpa [foldRange] using foldRangeFrom_succ_right 0 n init f

theorem foldRange_add {α : Type u} (a b : Nat) (init : α) (f : Nat → α → α) :
    foldRange (a + b) init f = foldRangeFrom a b (foldRange a init f) f := by
  simpa [foldRange] using foldRangeFrom_add 0 a b init f

/-- Indexed Hoare invariant rule for `foldRangeFrom`. -/
theorem foldRangeFrom_inv {α : Type u} {P : Nat → α → Prop} {i n : Nat} {init : α}
    {f : Nat → α → α} (h0 : P i init)
    (hstep : ∀ k a, i ≤ k → k < i + n → P k a → P (k + 1) (f k a)) :
    P (i + n) (foldRangeFrom i n init f) := by
  induction n generalizing i init with
  | zero => simpa using h0
  | succ m ih =>
    have h1 : P (i + 1) (f i init) := hstep i init (Nat.le_refl _) (by omega) h0
    have h2 := ih h1 (fun k a hlo hhi hp => hstep k a (by omega) (by omega) hp)
    have hadd : i + 1 + m = i + (m + 1) := by omega
    rwa [hadd] at h2

/-- Indexed Hoare invariant rule for `foldRange`: proves `P n (foldRange n init f)` in 1 call. -/
theorem foldRange_inv {α : Type u} {P : Nat → α → Prop} {n : Nat} {init : α}
    {f : Nat → α → α} (h0 : P 0 init)
    (hstep : ∀ i a, i < n → P i a → P (i + 1) (f i a)) :
    P n (foldRange n init f) := by
  simpa [foldRange] using
    foldRangeFrom_inv (i := 0) h0 (fun k a _ hlt hp => hstep k a (by omega) hp)

/-- Index-free Hoare invariant rule for `foldRange`. -/
theorem foldRange_inv_simple {α : Type u} {P : α → Prop} {n : Nat} {init : α}
    {f : Nat → α → α} (h0 : P init)
    (hstep : ∀ i a, i < n → P a → P (f i a)) :
    P (foldRange n init f) :=
  foldRange_inv (P := fun _ a => P a) h0 hstep

/-- Monotone preorder accumulation across `foldRangeFrom` (e.g., `CodeBuf.IsPrefix`, `CodeBufExtends`). -/
theorem foldRangeFrom_mono {α : Type u} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {i n : Nat} {init : α} {f : Nat → α → α}
    (hstep : ∀ k a, i ≤ k → k < i + n → R a (f k a)) :
    R init (foldRangeFrom i n init f) :=
  foldRangeFrom_inv (P := fun _ a => R init a) (hrefl init)
    (fun k a hlo hhi hr => htrans hr (hstep k a hlo hhi))

/-- Monotone preorder accumulation across `foldRange`. -/
theorem foldRange_mono {α : Type u} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {n : Nat} {init : α} {f : Nat → α → α}
    (hstep : ∀ i a, i < n → R a (f i a)) :
    R init (foldRange n init f) :=
  foldRangeFrom_mono hrefl htrans (fun k a _ hlt => hstep k a (by omega))

/-- Coupled invariant + monotone preorder accumulation across `foldRangeFrom`. -/
theorem foldRangeFrom_mono_with_inv {α : Type u} {P : Nat → α → Prop} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {i n : Nat} {init : α} {f : Nat → α → α} (h0 : P i init)
    (hstep : ∀ k a, i ≤ k → k < i + n → P k a → P (k + 1) (f k a) ∧ R a (f k a)) :
    P (i + n) (foldRangeFrom i n init f) ∧ R init (foldRangeFrom i n init f) :=
  foldRangeFrom_inv (P := fun k a => P k a ∧ R init a) ⟨h0, hrefl init⟩
    (fun k a hlo hhi ⟨hp, hr⟩ =>
      let ⟨hp', hr'⟩ := hstep k a hlo hhi hp
      ⟨hp', htrans hr hr'⟩)

/-- Coupled invariant + monotone preorder accumulation across `foldRange`. -/
theorem foldRange_mono_with_inv {α : Type u} {P : Nat → α → Prop} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {n : Nat} {init : α} {f : Nat → α → α} (h0 : P 0 init)
    (hstep : ∀ i a, i < n → P i a → P (i + 1) (f i a) ∧ R a (f i a)) :
    P n (foldRange n init f) ∧ R init (foldRange n init f) := by
  simpa [foldRange] using
    foldRangeFrom_mono_with_inv hrefl htrans (i := 0) h0 (fun k a _ hlt hp => hstep k a (by omega) hp)

/-- Lockstep relational invariant rule for comparing two `foldRange` phases. -/
theorem foldRange_rel {α : Type u} {β : Type v} {R : Nat → α → β → Prop}
    {n : Nat} {init₁ : α} {init₂ : β} {f : Nat → α → α} {g : Nat → β → β}
    (h0 : R 0 init₁ init₂)
    (hstep : ∀ i a b, i < n → R i a b → R (i + 1) (f i a) (g i b)) :
    R n (foldRange n init₁ f) (foldRange n init₂ g) := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    simp only [foldRange_succ]
    exact hstep k _ _ (Nat.lt_succ_self k) (ih (fun i a b hi hr => hstep i a b (by omega) hr))

/-- **Mid-Loop Step Extraction (`foldRange_at_step`):**
    Decomposes `foldRange n init f` around any index `k < n` into `mid := foldRange k init f`
    and `after := f k mid`, yielding `P k mid`, `P (k + 1) after`, `R init mid`,
    `R after (foldRange n init f)`, and `P n (foldRange n init f)` in a single call! -/
theorem foldRange_at_step {α : Type u} {P : Nat → α → Prop} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {n k : Nat} {init : α} {f : Nat → α → α} (hk : k < n) (h0 : P 0 init)
    (hstep : ∀ i a, i < n → P i a → P (i + 1) (f i a) ∧ R a (f i a)) :
    let mid := foldRange k init f
    let after := f k mid
    P k mid ∧ P (k + 1) after ∧ R init mid ∧ R after (foldRange n init f) ∧
      P n (foldRange n init f) := by
  have hpre := foldRange_mono_with_inv hrefl htrans h0
    (fun i a hi hp => hstep i a (by omega) hp) (n := k)
  have hat := hstep k (foldRange k init f) hk hpre.1
  have hsplit : foldRange n init f = foldRangeFrom (k + 1) (n - (k + 1)) (f k (foldRange k init f)) f := by
    have heq : n = (k + 1) + (n - (k + 1)) := by omega
    conv => lhs; rw [heq, foldRange_add, foldRange_succ]
  have hsuf := foldRangeFrom_mono_with_inv hrefl htrans (i := k + 1) (n := n - (k + 1)) hat.1
    (fun j a hlo hhi hp => hstep j a (by omega) hp)
  have hend : k + 1 + (n - (k + 1)) = n := by omega
  rw [hend] at hsuf
  rw [← hsplit] at hsuf
  exact ⟨hpre.1, hat.1, hpre.2, hsuf.2, hsuf.1⟩

/-- Bridge from `forIn (List.range' i rem 1)` in `Id` to `foldRangeFrom`. -/
theorem forIn_list_range'_eq_foldRangeFrom {α : Type u} (i rem : Nat) (acc : α) (f : Nat → α → α) :
    (forIn (m := Id) (List.range' i rem 1) acc (fun j s => pure (ForInStep.yield (f j s)))).run =
      foldRangeFrom i rem acc f := by
  induction rem generalizing i acc with
  | zero => rfl
  | succ k ih =>
    simp only [List.range'_succ, List.forIn_cons]
    exact ih (i + 1) (f i acc)

/-- **Zero-Metaprogramming `Std.Legacy.Range` Bridge (`stdRange_forIn_eq_foldRange`):**
    Rewrites any pure `for i in [:n] do` loop in `Id` directly into `foldRange n init f`! -/
theorem stdRange_forIn_eq_foldRange {α : Type u} (n : Nat) (init : α) (f : Nat → α → α) :
    (forIn (m := Id) [:n] init (fun i s => pure (ForInStep.yield (f i s)))).run =
      foldRange n init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : ([:n] : Std.Legacy.Range).start = 0 ∧
            ([:n] : Std.Legacy.Range).size = n ∧
            ([:n] : Std.Legacy.Range).step = 1 :=
    ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
  rw [hr.1, hr.2.1, hr.2.2]
  exact forIn_list_range'_eq_foldRangeFrom 0 n init f

/-- Ascending fold over an `Array β` with zero `ForInStep` overhead and no `Inhabited β` constraint. -/
@[inline] def foldArray {α : Type u} {β : Type v} (xs : Array β) (init : α) (f : β → α → α) : α :=
  xs.foldl (fun acc x => f x acc) init

@[simp] theorem foldArray_empty {α : Type u} {β : Type v} (init : α) (f : β → α → α) :
    foldArray (#[] : Array β) init f = init := rfl

theorem foldArray_toList {α : Type u} {β : Type v} (xs : Array β) (init : α) (f : β → α → α) :
    foldArray xs init f = xs.toList.foldl (fun acc x => f x acc) init := by
  unfold foldArray; rw [← Array.foldl_toList]

@[simp] theorem foldArray_push {α : Type u} {β : Type v} (xs : Array β) (x : β) (init : α)
    (f : β → α → α) :
    foldArray (xs.push x) init f = f x (foldArray xs init f) := by
  rw [foldArray_toList, foldArray_toList, Array.toList_push, List.foldl_append]; rfl

theorem foldArray_append {α : Type u} {β : Type v} (xs ys : Array β) (init : α) (f : β → α → α) :
    foldArray (xs ++ ys) init f = foldArray ys (foldArray xs init f) f := by
  rw [foldArray_toList, foldArray_toList, foldArray_toList, Array.toList_append, List.foldl_append]

/-- Equivalence between `foldArray` and `foldRange` for any `[Inhabited β]`. -/
theorem foldArray_eq_foldRange {α : Type u} {β : Type v} [Inhabited β]
    (xs : Array β) (init : α) (f : β → α → α) :
    foldArray xs init f = foldRange xs.size init (fun i acc => f xs[i]! acc) := by
  have haux : ∀ (n : Nat), n ≤ xs.size →
      (xs.toList.take n).foldl (fun acc x => f x acc) init =
        foldRange n init (fun i acc => f xs[i]! acc) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : k < xs.size := by omega
      have htake : xs.toList.take (k + 1) = xs.toList.take k ++ [xs[k]!] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
        congr 2; rw [Array.getElem_toList, getElem!_pos xs k hlt]
      rw [htake, List.foldl_append, ih (by omega), foldRange_succ]; rfl
  rw [foldArray_toList]
  have hfull := haux xs.size (Nat.le_refl _)
  have htakeAll : xs.toList.take xs.size = xs.toList := by
    rw [← Array.length_toList]; exact List.take_length
  rwa [htakeAll] at hfull

/-- Hoare invariant rule for `foldArray`. -/
theorem foldArray_inv {α : Type u} {β : Type v} {P : α → Prop}
    {xs : Array β} {init : α} {f : β → α → α} (h0 : P init)
    (hstep : ∀ x a, x ∈ xs.toList → P a → P (f x a)) :
    P (foldArray xs init f) := by
  rw [foldArray_toList]
  suffices ∀ (l : List β) (acc : α), P acc → (∀ x a, x ∈ l → P a → P (f x a)) →
      P (l.foldl (fun a x => f x a) acc) from this xs.toList init h0 hstep
  intro l
  induction l with
  | nil => intro acc hp _; exact hp
  | cons x rest ih =>
    intro acc hp hs
    exact ih (f x acc) (hs x acc (List.mem_cons_self ..) hp)
      (fun y a hy ha => hs y a (List.mem_cons_of_mem _ hy) ha)

/-- Indexed Hoare invariant rule for `foldArray`. -/
theorem foldArray_inv_indexed {α : Type u} {β : Type v} [Inhabited β]
    {P : Nat → α → Prop} {xs : Array β} {init : α} {f : β → α → α} (h0 : P 0 init)
    (hstep : ∀ i a, i < xs.size → P i a → P (i + 1) (f xs[i]! a)) :
    P xs.size (foldArray xs init f) := by
  rw [foldArray_eq_foldRange]; exact foldRange_inv h0 hstep

/-- Monotone preorder accumulation across `foldArray`. -/
theorem foldArray_mono {α : Type u} {β : Type v} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {xs : Array β} {init : α} {f : β → α → α}
    (hstep : ∀ x a, x ∈ xs.toList → R a (f x a)) :
    R init (foldArray xs init f) :=
  foldArray_inv (P := fun a => R init a) (hrefl init)
    (fun x a hx hr => htrans hr (hstep x a hx))

/-- Coupled invariant + monotone preorder accumulation across `foldArray`. -/
theorem foldArray_mono_with_inv {α : Type u} {β : Type v} {P : α → Prop} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {xs : Array β} {init : α} {f : β → α → α} (h0 : P init)
    (hstep : ∀ x a, x ∈ xs.toList → P a → P (f x a) ∧ R a (f x a)) :
    P (foldArray xs init f) ∧ R init (foldArray xs init f) :=
  foldArray_inv (P := fun a => P a ∧ R init a) ⟨h0, hrefl init⟩
    (fun x a hx ⟨hp, hr⟩ =>
      let ⟨hp', hr'⟩ := hstep x a hx hp
      ⟨hp', htrans hr hr'⟩)

/-- Lockstep relational invariant rule for `foldArray`. -/
theorem foldArray_rel {α₁ : Type u} {α₂ : Type v} {β : Type w} {R : α₁ → α₂ → Prop}
    {xs : Array β} {init₁ : α₁} {init₂ : α₂} {f : β → α₁ → α₁} {g : β → α₂ → α₂}
    (h0 : R init₁ init₂)
    (hstep : ∀ x a b, x ∈ xs.toList → R a b → R (f x a) (g x b)) :
    R (foldArray xs init₁ f) (foldArray xs init₂ g) := by
  rw [foldArray_toList, foldArray_toList]
  suffices ∀ (l : List β) (a : α₁) (b : α₂), R a b →
      (∀ x a' b', x ∈ l → R a' b' → R (f x a') (g x b')) →
      R (l.foldl (fun acc x => f x acc) a) (l.foldl (fun acc x => g x acc) b) from
    this xs.toList init₁ init₂ h0 hstep
  intro l
  induction l with
  | nil => intro a b hr _; exact hr
  | cons x rest ih =>
    intro a b hr hs
    exact ih (f x a) (g x b) (hs x a b (List.mem_cons_self ..) hr)
      (fun y a' b' hy hr' => hs y a' b' (List.mem_cons_of_mem _ hy) hr')

/-- Mid-array element decomposition for `foldArray`. -/
theorem foldArray_at_elem {α : Type u} {β : Type v} [Inhabited β]
    {P : Nat → α → Prop} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {xs : Array β} {k : Nat} {init : α} {f : β → α → α} (hk : k < xs.size) (h0 : P 0 init)
    (hstep : ∀ i a, i < xs.size → P i a → P (i + 1) (f xs[i]! a) ∧ R a (f xs[i]! a)) :
    let mid := foldRange k init (fun i acc => f xs[i]! acc)
    let after := f xs[k]! mid
    P k mid ∧ P (k + 1) after ∧ R init mid ∧ R after (foldArray xs init f) ∧
      P xs.size (foldArray xs init f) := by
  rw [foldArray_eq_foldRange]
  exact foldRange_at_step hrefl htrans hk h0 hstep

/-- Bridge from `for x in xs do` over `Id` directly into `foldArray`. -/
theorem array_forIn_eq_foldArray {α : Type u} {β : Type v} (xs : Array β) (init : α)
    (f : β → α → α) :
    (forIn (m := Id) xs init (fun x s => pure (ForInStep.yield (f x s)))).run =
      foldArray xs init f := by
  rw [← Array.forIn_toList, foldArray_toList]
  suffices ∀ (l : List β) (acc : α),
      (forIn (m := Id) l acc (fun x s => pure (ForInStep.yield (f x s)))).run =
        l.foldl (fun a x => f x a) acc from this xs.toList init
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons x rest ih =>
    intro acc
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (f x acc)

end HoareFolds

/-! ## Part 2: Intuitionistic / Persistent Relocatable Code-Ownership Predicates (`CodeSliceAt`) -/

section CodeSliceLogic

/-- Persistent relocatable byte-slice ownership predicate:
    `bytes` sits verbatim at byte offset `off` inside finalized code image `code`. -/
abbrev CodeSliceAt (code : ByteArray) (off : Nat) (bytes : List UInt8) : Prop :=
  CodeBuf.SliceAt code off bytes

@[simp] theorem codeSliceAt_nil (code : ByteArray) (off : Nat) :
    CodeSliceAt code off [] ↔ off ≤ code.size :=
  ⟨fun h => by simpa using h.1, fun h => ⟨by simpa using h, fun _ hi => nomatch hi⟩⟩

@[simp] theorem codeSliceAt_singleton (code : ByteArray) (off : Nat) (b : UInt8) :
    CodeSliceAt code off [b] ↔ off < code.size ∧ code.get! off = b := by
  constructor
  · intro h; exact ⟨by have := h.1; simp at this; omega, by simpa using h.2 0 (by simp)⟩
  · rintro ⟨hlt, hget⟩
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using hget

/-- **1-Line Separating Decomposition (`codeSliceAt_append_iff`):**
    Decomposes or composes any contiguous multi-instruction byte slice in one `rw`. -/
@[simp] theorem codeSliceAt_append_iff (code : ByteArray) (off : Nat) (xs ys : List UInt8) :
    CodeSliceAt code off (xs ++ ys) ↔
      CodeSliceAt code off xs ∧ CodeSliceAt code (off + xs.length) ys :=
  ⟨fun h => ⟨CodeBuf.SliceAt.append_left h, CodeBuf.SliceAt.append_right h⟩,
   fun ⟨hx, hy⟩ => TargetCfgSim.sliceAt_append hx hy⟩

@[simp] theorem codeSliceAt_cons_iff (code : ByteArray) (off : Nat) (b : UInt8) (bs : List UInt8) :
    CodeSliceAt code off (b :: bs) ↔
      (off < code.size ∧ code.get! off = b) ∧ CodeSliceAt code (off + 1) bs := by
  have h : b :: bs = [b] ++ bs := rfl
  rw [h, codeSliceAt_append_iff, codeSliceAt_singleton]; rfl

theorem codeSliceAt_persistent {code : ByteArray} {off : Nat} {bs : List UInt8}
    (h : CodeSliceAt code off bs) : CodeSliceAt code off bs ∧ CodeSliceAt code off bs := ⟨h, h⟩

theorem codeSliceAt_mono {code₁ code₂ : ByteArray} {off : Nat} {bs : List UInt8}
    (hpre : CodeBuf.IsPrefix code₁ code₂) (h : CodeSliceAt code₁ off bs) :
    CodeSliceAt code₂ off bs := CodeBuf.sliceAt_mono hpre h

theorem codeSliceAt_bound {code : ByteArray} {off : Nat} {bs : List UInt8}
    (h : CodeSliceAt code off bs) : off + bs.length ≤ code.size := h.1

theorem codeSliceAt_get! {code : ByteArray} {off i : Nat} {bs : List UInt8}
    (h : CodeSliceAt code off bs) (hi : i < bs.length) :
    code.get! (off + i) = bs[i] := h.2 i hi

theorem codeSliceAt_subslice {code : ByteArray} {off k len : Nat} {bs : List UInt8}
    (h : CodeSliceAt code off bs) (hle : k + len ≤ bs.length) :
    CodeSliceAt code (off + k) ((bs.drop k).take len) := by
  have hlen : ((bs.drop k).take len).length = len := by simp [List.length_take, List.length_drop]; omega
  refine ⟨by have := h.1; rw [hlen]; omega, fun i hi => ?_⟩
  rw [hlen] at hi; rw [List.getElem_take, List.getElem_drop]
  have hadd : off + k + i = off + (k + i) := by omega
  rw [hadd]; exact h.2 (k + i) (by omega)

theorem codeSliceAt_u32LEBytes_readU32LE {code : ByteArray} {off : Nat} {w : UInt32}
    (h : CodeSliceAt code off (CodeBuf.u32LEBytes w)) : Sbpf.readU32LE code off = w :=
  CodeBuf.readU32LE_of_sliceAt h

theorem codeSliceAt_i32LEBytes_readI32LE {code : ByteArray} {off : Nat} {d : Int32}
    (h : CodeSliceAt code off (CodeBuf.i32LEBytes d)) : CodeBuf.readI32LE code off = d := by
  unfold CodeBuf.readI32LE; rw [CodeBuf.readU32LE_of_sliceAt h]

end CodeSliceLogic

/-! ## Part 3: ARMv8-A `LNSym` Bridge (`Arm64WordsAt`) & 1-Line `applyArm64Fixups` Collapsers -/

section Arm64CodeSep

/-- Word-aligned persistent ARMv8-A instruction-sequence ownership at word offset `wOff`
    (`byte offset = 4 * wOff`) inside finalized code image `code`. -/
def Arm64WordsAt (code : ByteArray) (wOff : Nat) (words : List (BitVec 32)) : Prop :=
  CodeSliceAt code (4 * wOff) (CodeBuf.wordsToLEBytes words)

theorem wordsToLEBytes_append (u v : List (BitVec 32)) :
    CodeBuf.wordsToLEBytes (u ++ v) = CodeBuf.wordsToLEBytes u ++ CodeBuf.wordsToLEBytes v := by
  induction u with
  | nil => rfl
  | cons w rest ih => simp only [List.cons_append, CodeBuf.wordsToLEBytes, ih, List.append_assoc]

@[simp] theorem arm64WordsAt_nil (code : ByteArray) (wOff : Nat) :
    Arm64WordsAt code wOff [] ↔ 4 * wOff ≤ code.size := by
  simp [Arm64WordsAt, CodeBuf.wordsToLEBytes]

@[simp] theorem arm64WordsAt_singleton (code : ByteArray) (wOff : Nat) (w : BitVec 32) :
    Arm64WordsAt code wOff [w] ↔
      CodeSliceAt code (4 * wOff) (CodeBuf.u32LEBytes (UInt32.ofBitVec w)) := by
  simp [Arm64WordsAt, CodeBuf.wordsToLEBytes]

/-- **1-Line ARMv8-A Word-Sequence Splitting (`arm64WordsAt_append_iff`).** -/
@[simp] theorem arm64WordsAt_append_iff (code : ByteArray) (wOff : Nat)
    (u v : List (BitVec 32)) :
    Arm64WordsAt code wOff (u ++ v) ↔
      Arm64WordsAt code wOff u ∧ Arm64WordsAt code (wOff + u.length) v := by
  unfold Arm64WordsAt
  rw [wordsToLEBytes_append, codeSliceAt_append_iff, CodeBuf.wordsToLEBytes_length]
  have hmul : 4 * wOff + 4 * u.length = 4 * (wOff + u.length) := by omega
  rw [hmul]

@[simp] theorem arm64WordsAt_cons_iff (code : ByteArray) (wOff : Nat)
    (w : BitVec 32) (rest : List (BitVec 32)) :
    Arm64WordsAt code wOff (w :: rest) ↔
      Arm64WordsAt code wOff [w] ∧ Arm64WordsAt code (wOff + 1) rest := by
  have h : w :: rest = [w] ++ rest := rfl
  rw [h, arm64WordsAt_append_iff]; rfl

theorem arm64WordsAt_mono {code₁ code₂ : ByteArray} {wOff : Nat} {words : List (BitVec 32)}
    (hpre : CodeBuf.IsPrefix code₁ code₂) (h : Arm64WordsAt code₁ wOff words) :
    Arm64WordsAt code₂ wOff words := codeSliceAt_mono hpre h

/-- Direct bridge from `Arm64WordsAt` to `LnsymSim.ProgramLoadedAt`. -/
theorem programLoadedAt_of_arm64WordsAt {s : ArmState} {base : BitVec 64} {code : ByteArray}
    {wOff : Nat} {words : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base code) (h : Arm64WordsAt code wOff words) :
    ProgramLoadedAt s (wordAddr base wOff) words :=
  CodeBuf.sliceAt_to_programLoadedAt hload h

/-- Direct bridge from `Arm64WordsAt` head word to `LNSym.fetch_inst`. -/
theorem fetch_inst_of_arm64WordsAt_head {s : ArmState} {base : BitVec 64} {code : ByteArray}
    {wOff : Nat} {w : BitVec 32} {rest : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base code) (h : Arm64WordsAt code wOff (w :: rest)) :
    fetch_inst (wordAddr base wOff) s = some w := by
  have h0 := (programLoadedAt_of_arm64WordsAt hload h) 0 (by simp)
  simpa only [wordAddr_add, Nat.add_zero, List.getElem_cons_zero] using h0

/-- Direct indexed word fetch from `Arm64WordsAt`. -/
theorem fetch_inst_of_arm64WordsAt_nth {s : ArmState} {base : BitVec 64} {code : ByteArray}
    {wOff i : Nat} {words : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base code) (h : Arm64WordsAt code wOff words)
    (hi : i < words.length) :
    fetch_inst (wordAddr base (wOff + i)) s = some words[i] := by
  have hfetch := (programLoadedAt_of_arm64WordsAt hload h) i hi
  rwa [wordAddr_add] at hfetch

private theorem emitArm64Words_fixups (b : CodeBuf) (words : List (BitVec 32)) :
    (b.emitArm64Words words).fixups = b.fixups := by
  induction words generalizing b with
  | nil => rfl
  | cons w ws ih => exact ih (b.emitArm64Word w)

/-- **1-Line ARMv8-A Pure-Span Linker Theorem (`arm64WordsAt_of_pure_span`).** -/
theorem arm64WordsAt_of_pure_span {b₀ b₁ cb : CodeBuf} {offs : Array UInt32}
    {wOff : Nat} {words : List (BitVec 32)}
    (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hs : Arm64WordsAt b₁.bytes wOff words) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff words :=
  applyArm64Fixups_sliceAt_of_pure_span offs hwf0 hfix hext (by omega) hs

theorem arm64WordsAt_of_emitArm64Words {b₀ cb : CodeBuf} {offs : Array UInt32}
    {wOff : Nat} {words : List (BitVec 32)}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (b₀.emitArm64Words words) cb)
    (hsz0 : b₀.bytes.size = 4 * wOff) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff words :=
  arm64WordsAt_of_pure_span hwf0 (emitArm64Words_fixups b₀ words) hext hsz0
    (by unfold Arm64WordsAt; rw [← hsz0]; exact CodeBuf.sliceAt_emitArm64Words b₀ words)

theorem arm64WordsAt_of_emitArm64Word {b₀ cb : CodeBuf} {offs : Array UInt32}
    {wOff : Nat} {w : BitVec 32}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (b₀.emitArm64Word w) cb)
    (hsz0 : b₀.bytes.size = 4 * wOff) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff [w] :=
  arm64WordsAt_of_emitArm64Words hwf0 hext hsz0

/-- Generic single-word patched-fixup recovery for `Arm64Emit.emitFixupWord`. -/
theorem arm64WordsAt_of_patched_fixup {b₀ cb : CodeBuf} {offs : Array UInt32}
    {placeholder : BitVec 32} {targetId : UInt32} {kind : UInt8} {wOff : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitFixupWord b₀ placeholder targetId kind) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [(Arm64Emit.patchArm64Word (UInt32.ofBitVec placeholder) kind (4 * wOff)
          offs[targetId.toNat]!.toNat).toBitVec] := by
  let b₁ := Arm64Emit.emitFixupWord b₀ placeholder targetId kind
  have hmemCb : (b₀.bytes.size.toUInt32, targetId, kind) ∈ cb.fixups.toList :=
    hext.mem_fixups (by simp [Arm64Emit.emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have hpo : b₀.bytes.size.toUInt32.toNat = 4 * wOff := by rw [toUInt32_toNat_exact hsz32, hsz0]
  have hread1 : Sbpf.readU32LE b₁.bytes (4 * wOff) = UInt32.ofBitVec placeholder :=
    CodeBuf.readU32LE_of_sliceAt (by rw [← hsz0]; exact CodeBuf.sliceAt_emitU32LE _ (UInt32.ofBitVec placeholder))
  have hbound1 : 4 * wOff + 4 ≤ b₁.bytes.size := by
    have hsz1 : b₁.bytes.size = b₀.bytes.size + 4 := Arm64Emit.emitFixupWord_size b₀ placeholder targetId kind
    omega
  have hreadCb : Sbpf.readU32LE cb.bytes (4 * wOff) = UInt32.ofBitVec placeholder := by
    rw [hext.readU32LE_eq hbound1, hread1]
  have hhit := applyArm64Fixups_sliceAt_hit (offs := offs) hwfCb hmemCb htgt
  rw [hpo, hreadCb] at hhit
  rw [arm64WordsAt_singleton]; simpa using hhit

/-- **1-Line Patched `B imm26` Linker Theorem (`arm64WordsAt_of_patched_b`).** -/
theorem arm64WordsAt_of_patched_b {b₀ cb : CodeBuf} {offs : Array UInt32}
    {targetId : UInt32} {wOff tgtW : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitBToTarget b₀ targetId) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [encodeB (BitVec.ofInt 26 ((tgtW : Int) - (wOff : Int)))] := by
  have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 hsz32 htgt
  rwa [htgtOff, patchArm64Word_B_eq] at h

/-- **1-Line Patched `BL imm26` Linker Theorem (`arm64WordsAt_of_patched_bl`).** -/
theorem arm64WordsAt_of_patched_bl {b₀ cb : CodeBuf} {offs : Array UInt32}
    {targetId : UInt32} {wOff tgtW : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitBlToTarget b₀ targetId) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [encodeBl (BitVec.ofInt 26 ((tgtW : Int) - (wOff : Int)))] := by
  have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 hsz32 htgt
  rwa [htgtOff, patchArm64Word_Bl_eq] at h

private theorem arm64WordsAt_of_far_cond_b {b₀ cb : CodeBuf} {offs : Array UInt32}
    {skipWord : BitVec 32} {targetId : UInt32} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitBToTarget (b₀.emitArm64Word skipWord) targetId) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [skipWord, encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))] := by
  let b₁ := b₀.emitArm64Word skipWord
  have hsz1 : b₁.bytes.size = 4 * (wOff + 1) := by
    simp [b₁, Arm64Emit.emitArm64Word_size, hsz0]; omega
  have hsz1_32 : b₁.bytes.size < 2 ^ 32 := by rw [hsz1]; omega
  have hext1 : CodeBufExtends b₁ cb :=
    (CodeBufExtends.emitFixupWord b₁ _ targetId fixupB26 hsz1_32).trans hext
  exact (arm64WordsAt_cons_iff ..).mpr
    ⟨arm64WordsAt_of_emitArm64Word (offs := offs) hwf0 hext1 hsz0,
     arm64WordsAt_of_patched_b hext hwfCb hsz1 hsz1_32 htgt htgtOff⟩

/-- **1-Line Patched `B.cond` Linker Theorem (`arm64WordsAt_of_patched_bcond`):**
    Handles BOTH `near = true` (`1`-word `B.cond`) and `near = false` (`2`-word `B.!cond +2; B`)! -/
theorem arm64WordsAt_of_patched_bcond {b₀ cb : CodeBuf} {offs : Array UInt32}
    {cond : BitVec 4} {targetId : UInt32} {near : Bool} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitBcondToTarget b₀ cond targetId near) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      (if near then
        [encodeBcond cond (BitVec.ofInt 19 ((tgtW : Int) - (wOff : Int)))]
      else
        [encodeBcond (cond ^^^ 1#4) 2#19,
         encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))]) := by
  cases near with
  | true =>
    simp only [Arm64Emit.emitBcondToTarget, ↓reduceIte] at hext ⊢
    have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 (by omega) htgt
    rwa [htgtOff, patchArm64Word_Bcond_eq] at h
  | false =>
    simp only [Arm64Emit.emitBcondToTarget, Bool.false_eq_true, ↓reduceIte] at hext ⊢
    exact arm64WordsAt_of_far_cond_b hwf0 hext hwfCb hsz0 hsz32 htgt htgtOff

/-- **1-Line Patched `CBZ` Linker Theorem (`arm64WordsAt_of_patched_cbz`):**
    Handles BOTH `near = true` (`1`-word `CBZ`) and `near = false` (`2`-word `CBNZ +2; B`)! -/
theorem arm64WordsAt_of_patched_cbz {b₀ cb : CodeBuf} {offs : Array UInt32}
    {rt : BitVec 5} {targetId : UInt32} {near : Bool} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitCbzToTarget b₀ rt targetId near) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      (if near then
        [encodeCbz64 rt (BitVec.ofInt 19 ((tgtW : Int) - (wOff : Int)))]
      else
        [encodeCbnz64 rt 2#19,
         encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))]) := by
  cases near with
  | true =>
    simp only [Arm64Emit.emitCbzToTarget, ↓reduceIte] at hext ⊢
    have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 (by omega) htgt
    rwa [htgtOff, patchArm64Word_Cbz64_eq] at h
  | false =>
    simp only [Arm64Emit.emitCbzToTarget, Bool.false_eq_true, ↓reduceIte] at hext ⊢
    exact arm64WordsAt_of_far_cond_b hwf0 hext hwfCb hsz0 hsz32 htgt htgtOff

/-- **1-Line Patched `CBNZ` Linker Theorem (`arm64WordsAt_of_patched_cbnz`):**
    Handles BOTH `near = true` (`1`-word `CBNZ`) and `near = false` (`2`-word `CBZ +2; B`)! -/
theorem arm64WordsAt_of_patched_cbnz {b₀ cb : CodeBuf} {offs : Array UInt32}
    {rt : BitVec 5} {targetId : UInt32} {near : Bool} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitCbnzToTarget b₀ rt targetId near) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      (if near then
        [encodeCbnz64 rt (BitVec.ofInt 19 ((tgtW : Int) - (wOff : Int)))]
      else
        [encodeCbz64 rt 2#19,
         encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))]) := by
  cases near with
  | true =>
    simp only [Arm64Emit.emitCbnzToTarget, ↓reduceIte] at hext ⊢
    have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 (by omega) htgt
    rwa [htgtOff, patchArm64Word_Cbnz64_eq] at h
  | false =>
    simp only [Arm64Emit.emitCbnzToTarget, Bool.false_eq_true, ↓reduceIte] at hext ⊢
    exact arm64WordsAt_of_far_cond_b hwf0 hext hwfCb hsz0 hsz32 htgt htgtOff

/-- **1-Line Patched `ADR Xd, #simm21` Linker Theorem (`arm64WordsAt_of_patched_adr`).** -/
theorem arm64WordsAt_of_patched_adr {b₀ cb : CodeBuf} {offs : Array UInt32}
    {rd : BitVec 5} {targetId : UInt32} {wOff : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitFixupWord b₀ (Arm64Emit.encodeAdr rd 0#21) targetId fixupAdr21) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [Arm64Emit.encodeAdr rd (BitVec.ofInt 21 ((offs[targetId.toNat]!.toNat : Int) - ((4 * wOff : Nat) : Int)))] := by
  have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 hsz32 htgt
  rwa [patchArm64Word_Adr_eq] at h

end Arm64CodeSep

/-! ## Part 4: Zen 5 `ZellicX86` Bridge (`X64BytesAt`), `finalizeX64CodeBuf` Relaxation Proofs, & Unified Steppers -/

section X64CodeSep

/-- Persistent byte-slice ownership for Zen 5 x86-64 code images. -/
abbrev X64BytesAt (code : ByteArray) (bOff : Nat) (bs : List UInt8) : Prop :=
  CodeSliceAt code bOff bs

@[simp] theorem x64BytesAt_nil (code : ByteArray) (bOff : Nat) :
    X64BytesAt code bOff [] ↔ bOff ≤ code.size := codeSliceAt_nil code bOff

@[simp] theorem x64BytesAt_singleton (code : ByteArray) (bOff : Nat) (b : UInt8) :
    X64BytesAt code bOff [b] ↔ bOff < code.size ∧ code.get! bOff = b :=
  codeSliceAt_singleton code bOff b

/-- **1-Line Zen 5 Byte-Slice Splitting (`x64BytesAt_append_iff`).** -/
@[simp] theorem x64BytesAt_append_iff (code : ByteArray) (bOff : Nat) (u v : List UInt8) :
    X64BytesAt code bOff (u ++ v) ↔
      X64BytesAt code bOff u ∧ X64BytesAt code (bOff + u.length) v :=
  codeSliceAt_append_iff code bOff u v

@[simp] theorem x64BytesAt_cons_iff (code : ByteArray) (bOff : Nat) (b : UInt8) (bs : List UInt8) :
    X64BytesAt code bOff (b :: bs) ↔
      (bOff < code.size ∧ code.get! bOff = b) ∧ X64BytesAt code (bOff + 1) bs :=
  codeSliceAt_cons_iff code bOff b bs

theorem x64BytesAt_mono {code₁ code₂ : ByteArray} {bOff : Nat} {bs : List UInt8}
    (hpre : CodeBuf.IsPrefix code₁ code₂) (h : X64BytesAt code₁ bOff bs) :
    X64BytesAt code₂ bOff bs := codeSliceAt_mono hpre h

/-- Direct bridge from `X64BytesAt` to `Trjitt.Tactics.ZellicX86Sim.BytesAt`. -/
theorem zellic_bytesAt_of_x64BytesAt {feat : ZellicX86.Features} {s : ZellicX86.State}
    {base : ZellicX86.Addr} {code : ByteArray} {bOff : Nat} {bs : List UInt8}
    (hload : CodeBuf.LoadedX64 feat s base code) (h : X64BytesAt code bOff bs) :
    BytesAt feat s (base.add bOff) (bs.map UInt8.toBitVec) :=
  CodeBuf.sliceAt_to_bytesAt hload h

/-- Direct bridge for `X64Encoder` byte lists (`List ZellicX86.Byte`). -/
theorem zellic_bytesAt_of_x64BytesAt_enc {feat : ZellicX86.Features} {s : ZellicX86.State}
    {base : ZellicX86.Addr} {code : ByteArray} {bOff : Nat} {bs : List ZellicX86.Byte}
    (hload : CodeBuf.LoadedX64 feat s base code)
    (h : X64BytesAt code bOff (bs.map byteToU8)) :
    BytesAt feat s (base.add bOff) bs :=
  X64CodeBuf.bytesAt_of_sliceAt_x64 hload h

/-! ### 4.1 Direct Bridges from Non-Shrinking `X64Emit.applyX64Rel32Fixups` -/

theorem applyX64Rel32Fixups_pure_x64BytesAt {b₀ b₁ cb : CodeBuf}
    {targetOffs : Array UInt32} {pcTableTargetId : UInt32} {off : Nat} {bs : List UInt8}
    (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb) (hlo : b₀.bytes.size ≤ off)
    (hs : X64BytesAt b₁.bytes off bs) :
    X64BytesAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) off bs :=
  applyX64Rel32Fixups_sliceAt_of_pure_span targetOffs pcTableTargetId hwf0 hfix hext hlo hs

theorem applyX64Rel32Fixups_fixedRel32_x64BytesAt {b₀ b₁ cb : CodeBuf}
    {targetOffs : Array UInt32} {pcTableTargetId tgtId : UInt32} {kind : UInt8}
    {opcBytes : List UInt8}
    (hwf0 : CodeBufFixupsWf b₀) (hfix1 : b₁.fixups = b₀.fixups)
    (hsz1 : b₁.bytes.size = b₀.bytes.size + opcBytes.length)
    (hsOpc : X64BytesAt b₁.bytes b₀.bytes.size opcBytes)
    (hsize1 : b₁.bytes.size < 2 ^ 32)
    (hext2 : CodeBufExtends (b₁.emitRel32Fixup tgtId kind) cb)
    (hwfCb : CodeBufFixupsWf cb) (hkind : kind ≠ X64Emit.fixupKindPcTableEntry)
    (htgt : tgtId.toNat < targetOffs.size) :
    X64BytesAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) b₀.bytes.size
      (opcBytes ++ CodeBuf.i32LEBytes
        (Int32.ofInt ((targetOffs[tgtId.toNat]!.toNat : Int) - ((b₁.bytes.size + 4 : Nat) : Int)))) :=
  applyX64Rel32Fixups_sliceAt_opcode_plus_rel32 hwf0 hfix1 hsz1 hsOpc hsize1 hext2 hwfCb hkind htgt

/-! ### 4.2 Production `X64Emit.finalizeX64CodeBuf` (`rel8`/`rel32` Relaxation) Linker Algebra -/

/-- Start byte offset of a fixup's rewrite span in `cb.bytes` (`patchOff - 1` for relaxable `JMP`,
    `patchOff - 2` for relaxable `Jcc`, `patchOff` for fixed 4-byte fixups). -/
@[inline] def x64FixupSpanStart (f : Fixup) : Nat :=
  if f.2.2 == X64Emit.fixupKindJmpRelax then f.1.toNat - 1
  else if f.2.2 == X64Emit.fixupKindJccRelax then f.1.toNat - 2
  else f.1.toNat

/-- Well-formedness of a Zen 5 Pass-1 `CodeBuf` for 2-pass monotonic `finalizeX64CodeBuf`. -/
structure X64RelaxFixupsWf (cb : CodeBuf) : Prop where
  sizeLt   : cb.bytes.size < 2 ^ 32
  inBounds : ∀ i (hi : i < cb.fixups.size),
    let f := cb.fixups[i]
    f.1.toNat + 4 ≤ cb.bytes.size ∧
    (f.2.2 = X64Emit.fixupKindJmpRelax → 1 ≤ f.1.toNat) ∧
    (f.2.2 = X64Emit.fixupKindJccRelax → 2 ≤ f.1.toNat)
  ordered  : ∀ i, i + 1 < cb.fixups.size →
    cb.fixups[i]!.1.toNat + 4 ≤ x64FixupSpanStart cb.fixups[i + 1]!

theorem x64FixupSpanStart_le (f : Fixup) : x64FixupSpanStart f ≤ f.1.toNat := by
  unfold x64FixupSpanStart
  split
  · omega
  · split <;> omega

theorem X64RelaxFixupsWf.ordered_lt {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    {i j : Nat} (hij : i < j) (hj : j < cb.fixups.size) :
    cb.fixups[i]!.1.toNat + 4 ≤ x64FixupSpanStart cb.fixups[j]! := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hstep := hwf.ordered m hj
    by_cases heq : i = m
    · subst heq; exact hstep
    · have hprev := ih (by omega) (by omega)
      have hle := x64FixupSpanStart_le cb.fixups[m]!
      omega

theorem X64RelaxFixupsWf.end_strict_mono {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    {i j : Nat} (hij : i < j) (hj : j < cb.fixups.size) :
    cb.fixups[i]!.1.toNat + 4 < cb.fixups[j]!.1.toNat + 4 := by
  have ho := hwf.ordered_lt hij hj
  have hle := x64FixupSpanStart_le cb.fixups[j]!
  omega

theorem X64RelaxFixupsWf.toCodeBufFixupsWf {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb) :
    CodeBufFixupsWf cb where
  inBounds := fun f hf => by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hf
    have hi' : i < cb.fixups.size := by simpa using hi
    have hb := (hwf.inBounds i hi').1
    have hgi : cb.fixups.toList[i] = cb.fixups[i] := Array.getElem_toList hi
    rw [hgi] at heq; subst heq; exact hb
  sorted := by
    unfold FixupListSorted
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < cb.fixups.size := by simpa using hi
    have hj' : j < cb.fixups.size := by simpa using hj
    have ho := hwf.ordered_lt hij hj'
    have hle := x64FixupSpanStart_le cb.fixups[j]!
    have hgi : cb.fixups.toList[i] = cb.fixups[i]! := by
      rw [Array.getElem_toList, getElem!_pos _ i hi']
    have hgj : cb.fixups.toList[j] = cb.fixups[j]! := by
      rw [Array.getElem_toList, getElem!_pos _ j hj']
    rw [hgi, hgj]; omega

/-- A Pass-1 byte offset `off` sits on an instruction boundary (outside every fixup's rewrite span). -/
def ValidX64TargetOff (cb : CodeBuf) (off : Nat) : Prop :=
  off ≤ cb.bytes.size ∧
  ∀ i, i < cb.fixups.size →
    cb.fixups[i]!.1.toNat + 4 ≤ off ∨ off ≤ x64FixupSpanStart cb.fixups[i]!

/-- Whether fixup `f` qualifies for Pass-2A `rel8` shrinkage under `targetOffs`. -/
@[inline] def x64FixupShrinks (targetOffs : Array UInt32) (f : Fixup) : Bool :=
  let (patchOff, tgtId, kind) := f
  if kind == X64Emit.fixupKindJmpRelax || kind == X64Emit.fixupKindJccRelax then
    let tgtOff : Int :=
      if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
    let delta : Int := tgtOff - ((patchOff.toNat + 4 : Nat) : Int)
    decide (-128 ≤ delta) && decide (delta ≤ 127)
  else false

/-- Bytes saved by fixup `f` during Pass-2A (`3` for shrunk `JMP`, `4` for shrunk `Jcc`, `0` otherwise). -/
@[inline] def x64FixupSaved (targetOffs : Array UInt32) (f : Fixup) : Nat :=
  if x64FixupShrinks targetOffs f then
    if f.2.2 == X64Emit.fixupKindJmpRelax then 3 else 4
  else 0

/-- Cumulative bytes saved by fixups `0 .. k - 1`. -/
def x64SavedBefore (cb : CodeBuf) (targetOffs : Array UInt32) (k : Nat) : Nat :=
  foldRange k 0 (fun i acc => acc + x64FixupSaved targetOffs cb.fixups[i]!)

private theorem x64SavedBefore_succ (cb : CodeBuf) (targetOffs : Array UInt32) (k : Nat) :
    x64SavedBefore cb targetOffs (k + 1) =
      x64SavedBefore cb targetOffs k + x64FixupSaved targetOffs cb.fixups[k]! := by
  unfold x64SavedBefore; rw [foldRange_succ]

/-- Number of fixups whose Pass-1 end offset `patchOff + 4` is `≤ oldOff`. -/
def x64Cutoff (cb : CodeBuf) (oldOff : Nat) : Nat :=
  foldRange cb.fixups.size 0 (fun i acc =>
    if cb.fixups[i]!.1.toNat + 4 ≤ oldOff then i + 1 else acc)

/-- Cumulative bytes saved by all fixups whose Pass-1 end offset `patchOff + 4` is `≤ oldOff`. -/
def x64SavedUpTo (cb : CodeBuf) (targetOffs : Array UInt32) (oldOff : Nat) : Nat :=
  foldRange cb.fixups.size 0 (fun i acc =>
    if cb.fixups[i]!.1.toNat + 4 ≤ oldOff then acc + x64FixupSaved targetOffs cb.fixups[i]! else acc)

/-- Closed-form remapped byte offset after `finalizeX64CodeBuf` (uniform on shrunk & unshrunk paths). -/
def x64RemapOff (cb : CodeBuf) (targetOffs : Array UInt32) (oldOff : Nat) : Nat :=
  oldOff - x64SavedUpTo cb targetOffs oldOff

private theorem x64FixupSaved_le_span {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    {i : Nat} (hi : i < cb.fixups.size) (targetOffs : Array UInt32) :
    x64FixupSaved targetOffs cb.fixups[i]! ≤ cb.fixups[i]!.1.toNat + 4 - x64FixupSpanStart cb.fixups[i]! := by
  have hb := hwf.inBounds i hi
  rw [getElem!_pos _ i hi]
  unfold x64FixupSaved x64FixupSpanStart
  by_cases h2 : cb.fixups[i].2.2 = X64Emit.fixupKindJmpRelax
  · have hb1 := hb.2.1 h2
    simp only [h2, beq_self_eq_true, ↓reduceIte]
    split <;> omega
  · by_cases h3 : cb.fixups[i].2.2 = X64Emit.fixupKindJccRelax
    · have hb2 := hb.2.2 h3
      rw [h3]
      simp only [show (X64Emit.fixupKindJccRelax == X64Emit.fixupKindJmpRelax) = false by decide,
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    · have hne2 : (cb.fixups[i].2.2 == X64Emit.fixupKindJmpRelax) = false := beq_eq_false_iff_ne.mpr h2
      have hne3 : (cb.fixups[i].2.2 == X64Emit.fixupKindJccRelax) = false := beq_eq_false_iff_ne.mpr h3
      have hsh : x64FixupShrinks targetOffs cb.fixups[i] = false := by
        unfold x64FixupShrinks; dsimp only; simp only [hne2, hne3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      simp only [hsh, Bool.false_eq_true, ↓reduceIte]; omega

private theorem x64SavedBefore_mono (cb : CodeBuf) (targetOffs : Array UInt32)
    {a b : Nat} (hab : a ≤ b) :
    x64SavedBefore cb targetOffs a ≤ x64SavedBefore cb targetOffs b := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ m ih =>
    by_cases heq : a = m + 1
    · subst heq; exact Nat.le_refl _
    · have h1 := ih (by omega)
      simp only [x64SavedBefore, foldRange_succ] at h1 ⊢; omega

private theorem x64SavedBefore_diff_le {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) {a b : Nat} (hab : a < b) (hb : b ≤ cb.fixups.size) :
    x64SavedBefore cb targetOffs b - x64SavedBefore cb targetOffs a ≤
      cb.fixups[b - 1]!.1.toNat + 4 - x64FixupSpanStart cb.fixups[a]! := by
  induction b with
  | zero => omega
  | succ m ih =>
    have hsp := x64FixupSaved_le_span hwf (by omega : m < cb.fixups.size) targetOffs
    have hmono := x64SavedBefore_mono cb targetOffs (a := a) (b := m) (by omega)
    have hstep : x64SavedBefore cb targetOffs (m + 1) =
        x64SavedBefore cb targetOffs m + x64FixupSaved targetOffs cb.fixups[m]! := by
      simp [x64SavedBefore]
    have hsub : m + 1 - 1 = m := by omega
    rw [hstep, hsub]
    by_cases heq : a = m
    · subst heq; omega
    · have hprev := ih (by omega) (by omega)
      have hord := hwf.ordered_lt (i := m - 1) (j := m) (by omega) (by omega)
      have hord0 : x64FixupSpanStart cb.fixups[a]! ≤ cb.fixups[m - 1]!.1.toNat + 4 := by
        have hle := x64FixupSpanStart_le cb.fixups[a]!
        by_cases h1 : a = m - 1
        · rw [h1] at hle ⊢; omega
        · have := hwf.ordered_lt (i := a) (j := m - 1) (by omega) (by omega)
          have hle2 := x64FixupSpanStart_le cb.fixups[m - 1]!
          omega
      have hle_m := x64FixupSpanStart_le cb.fixups[m]!
      omega

private theorem x64Cutoff_spec {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb) (oldOff : Nat) :
    x64Cutoff cb oldOff ≤ cb.fixups.size ∧
    (∀ i, i < x64Cutoff cb oldOff → cb.fixups[i]!.1.toNat + 4 ≤ oldOff) ∧
    (∀ i, x64Cutoff cb oldOff ≤ i → i < cb.fixups.size → oldOff < cb.fixups[i]!.1.toNat + 4) := by
  unfold x64Cutoff
  apply foldRange_inv (P := fun m k =>
    k ≤ m ∧
    (∀ i, i < k → cb.fixups[i]!.1.toNat + 4 ≤ oldOff) ∧
    (∀ i, k ≤ i → i < m → oldOff < cb.fixups[i]!.1.toNat + 4))
  · exact ⟨Nat.le_refl _, fun _ h => by omega, fun _ _ h => by omega⟩
  · intro m k hm ⟨hkm, hlt, hge⟩
    by_cases hc : cb.fixups[m]!.1.toNat + 4 ≤ oldOff
    · simp only [hc, ↓reduceIte]
      refine ⟨by omega, fun i hi => ?_, fun _ _ _ => by omega⟩
      by_cases him : i = m
      · subst him; exact hc
      · have := hwf.end_strict_mono (i := i) (j := m) (by omega) hm; omega
    · simp only [hc, ↓reduceIte]
      refine ⟨by omega, hlt, fun i hlo hhi => ?_⟩
      by_cases him : i = m
      · subst him; omega
      · exact hge i hlo (by omega)

private theorem x64Cutoff_eq_of_spec {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (oldOff k : Nat) (hk : k ≤ cb.fixups.size)
    (hlt : ∀ i, i < k → cb.fixups[i]!.1.toNat + 4 ≤ oldOff)
    (hge : ∀ i, k ≤ i → i < cb.fixups.size → oldOff < cb.fixups[i]!.1.toNat + 4) :
    x64Cutoff cb oldOff = k := by
  have ⟨hcLe, hcLt, hcGe⟩ := x64Cutoff_spec hwf oldOff
  by_cases h1 : x64Cutoff cb oldOff < k
  · have := hcGe (x64Cutoff cb oldOff) (Nat.le_refl _) (by omega)
    have := hlt (x64Cutoff cb oldOff) h1; omega
  · by_cases h2 : k < x64Cutoff cb oldOff
    · have := hcLt k h2; have := hge k (Nat.le_refl _) (by omega); omega
    · omega

private theorem x64SavedUpTo_eq_savedBefore {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) (oldOff : Nat) :
    x64SavedUpTo cb targetOffs oldOff = x64SavedBefore cb targetOffs (x64Cutoff cb oldOff) := by
  have ⟨hkLe, hkLt, hkGe⟩ := x64Cutoff_spec hwf oldOff
  let k := x64Cutoff cb oldOff
  suffices ∀ m, m ≤ cb.fixups.size →
      foldRange m 0 (fun i acc =>
        if cb.fixups[i]!.1.toNat + 4 ≤ oldOff then acc + x64FixupSaved targetOffs cb.fixups[i]! else acc) =
      x64SavedBefore cb targetOffs (min m k) by
    have h := this cb.fixups.size (Nat.le_refl _)
    have hmin : min cb.fixups.size k = k := Nat.min_eq_right hkLe
    simpa [x64SavedUpTo, hmin] using h
  intro m
  induction m with
  | zero => intro _; simp [x64SavedBefore]
  | succ r ih =>
    intro hr
    rw [foldRange_succ, ih (by omega)]
    by_cases hrk : r < k
    · have hle : cb.fixups[r]!.1.toNat + 4 ≤ oldOff := hkLt r hrk
      have hmin1 : min r k = r := Nat.min_eq_left (by omega)
      have hmin2 : min (r + 1) k = r + 1 := Nat.min_eq_left (by omega)
      simp only [hle, ↓reduceIte, hmin1, hmin2, x64SavedBefore, foldRange_succ]
    · have hgt : oldOff < cb.fixups[r]!.1.toNat + 4 := hkGe r (by omega) (by omega)
      have hnot : ¬ (cb.fixups[r]!.1.toNat + 4 ≤ oldOff) := by omega
      have hmin1 : min r k = k := Nat.min_eq_right (by omega)
      have hmin2 : min (r + 1) k = k := Nat.min_eq_right (by omega)
      simp only [hnot, ↓reduceIte, hmin1, hmin2]

private theorem x64Saved_interval_bound {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) {lo hi : Nat} (hle : lo ≤ hi)
    (hloValid : ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ lo ∨ lo ≤ x64FixupSpanStart cb.fixups[i]!) :
    x64SavedUpTo cb targetOffs lo ≤ x64SavedUpTo cb targetOffs hi ∧
    x64SavedUpTo cb targetOffs hi - x64SavedUpTo cb targetOffs lo ≤ hi - lo := by
  rw [x64SavedUpTo_eq_savedBefore hwf, x64SavedUpTo_eq_savedBefore hwf]
  have ⟨haLe, haLt, haGe⟩ := x64Cutoff_spec hwf lo
  have ⟨hbLe, hbLt, hbGe⟩ := x64Cutoff_spec hwf hi
  have hab : x64Cutoff cb lo ≤ x64Cutoff cb hi := by
    by_cases hgt : x64Cutoff cb hi < x64Cutoff cb lo
    · have h1 := haLt (x64Cutoff cb hi) hgt
      have h2 := hbGe (x64Cutoff cb hi) (Nat.le_refl _) (by omega); omega
    · omega
  refine ⟨x64SavedBefore_mono cb targetOffs hab, ?_⟩
  by_cases heq : x64Cutoff cb lo = x64Cutoff cb hi
  · rw [heq]; omega
  · have hdiff := x64SavedBefore_diff_le hwf targetOffs (by omega : x64Cutoff cb lo < x64Cutoff cb hi) hbLe
    have hloA : lo ≤ x64FixupSpanStart cb.fixups[x64Cutoff cb lo]! := by
      rcases hloValid (x64Cutoff cb lo) (by omega) with hbad | hok
      · have := haGe (x64Cutoff cb lo) (Nat.le_refl _) (by omega); omega
      · exact hok
    have hhiB : cb.fixups[x64Cutoff cb hi - 1]!.1.toNat + 4 ≤ hi := hbLt (x64Cutoff cb hi - 1) (by omega)
    omega

private theorem x64SavedUpTo_le_self {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) (off : Nat) :
    x64SavedUpTo cb targetOffs off ≤ off := by
  have h := (x64Saved_interval_bound hwf targetOffs (lo := 0) (hi := off) (Nat.zero_le _)
    (fun _ _ => Or.inr (Nat.zero_le _))).2
  have h0 : x64SavedUpTo cb targetOffs 0 = 0 := by
    rw [x64SavedUpTo_eq_savedBefore hwf,
        x64Cutoff_eq_of_spec hwf 0 0 (Nat.zero_le _) (fun _ h => by omega) (fun _ _ _ => by omega)]
    rfl
  rw [h0] at h; omega

theorem x64RemapOff_le_self (cb : CodeBuf) (targetOffs : Array UInt32) (off : Nat) :
    x64RemapOff cb targetOffs off ≤ off := Nat.sub_le _ _

/-- Pure span `[off, off + len)` disjoint from all fixup spans shifts rigidly by `- x64SavedUpTo off`. -/
theorem x64RemapOff_pure_span_add {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) {off len : Nat}
    (hdisj : ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ off ∨ off + len ≤ x64FixupSpanStart cb.fixups[i]!) :
    x64RemapOff cb targetOffs (off + len) = x64RemapOff cb targetOffs off + len := by
  unfold x64RemapOff
  have hcut : x64Cutoff cb (off + len) = x64Cutoff cb off := by
    have ⟨hkLe, hkLt, hkGe⟩ := x64Cutoff_spec hwf off
    apply x64Cutoff_eq_of_spec hwf (off + len) (x64Cutoff cb off) hkLe
    · intro i hi; have := hkLt i hi; omega
    · intro i hlo hhi
      rcases hdisj i hhi with hbad | hok
      · have := hkGe i hlo hhi; omega
      · have hle := x64FixupSpanStart_le cb.fixups[i]!; omega
  rw [x64SavedUpTo_eq_savedBefore hwf, x64SavedUpTo_eq_savedBefore hwf, hcut]
  have hle : x64SavedBefore cb targetOffs (x64Cutoff cb off) ≤ off := by
    rw [← x64SavedUpTo_eq_savedBefore hwf]; exact x64SavedUpTo_le_self hwf targetOffs off
  omega

/-- **Monotonic `rel8` Contraction Theorem (`x64RemapOff_rel8_contraction`):**
    If Pass-1 displacement fits in `[-128, 127]` and `tgtOff` is on an instruction boundary,
    then post-shrink displacement `x64RemapOff tgtOff - x64RemapOff (patchOff + 4)` ALSO lies in `[-128, 127]`! -/
theorem x64RemapOff_rel8_contraction {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) {i : Nat} (hi : i < cb.fixups.size)
    {tgtOff : Nat} (htgtValid : ValidX64TargetOff cb tgtOff)
    (hlo : -128 ≤ (tgtOff : Int) - ((cb.fixups[i]!.1.toNat + 4 : Nat) : Int))
    (hhi : (tgtOff : Int) - ((cb.fixups[i]!.1.toNat + 4 : Nat) : Int) ≤ 127) :
    -128 ≤ (x64RemapOff cb targetOffs tgtOff : Int) -
      (x64RemapOff cb targetOffs (cb.fixups[i]!.1.toNat + 4) : Int) ∧
    (x64RemapOff cb targetOffs tgtOff : Int) -
      (x64RemapOff cb targetOffs (cb.fixups[i]!.1.toNat + 4) : Int) ≤ 127 := by
  let oldEnd := cb.fixups[i]!.1.toNat + 4
  have hEndValid : ∀ j, j < cb.fixups.size →
      cb.fixups[j]!.1.toNat + 4 ≤ oldEnd ∨ oldEnd ≤ x64FixupSpanStart cb.fixups[j]! := by
    intro j hj
    by_cases hji : j ≤ i
    · by_cases heq : j = i
      · subst heq; exact Or.inl (Nat.le_refl _)
      · have := hwf.end_strict_mono (i := j) (j := i) (by omega) hi; exact Or.inl (by omega)
    · exact Or.inr (hwf.ordered_lt (i := i) (j := j) (by omega) hj)
  have hLeTgt := x64SavedUpTo_le_self hwf targetOffs tgtOff
  have hLeEnd := x64SavedUpTo_le_self hwf targetOffs oldEnd
  unfold x64RemapOff
  by_cases hdir : oldEnd ≤ tgtOff
  · have ⟨hsLe, hsDiff⟩ := x64Saved_interval_bound hwf targetOffs hdir hEndValid
    dsimp only [oldEnd] at hLeEnd hdir hsLe hsDiff; omega
  · have ⟨hsLe, hsDiff⟩ := x64Saved_interval_bound hwf targetOffs (by omega : tgtOff ≤ oldEnd) htgtValid.2
    dsimp only [oldEnd] at hLeEnd hdir hsLe hsDiff; omega

/-! #### Pass-2A & `remapShrunkOffset` Exact Verification -/

private def pass2AStep (cb : CodeBuf) (targetOffs : Array UInt32) (i : Nat)
    (st : Array Bool × Array (UInt32 × UInt32) × Nat) :
    Array Bool × Array (UInt32 × UInt32) × Nat :=
  let (flags, ckpts, saved) := st
  let f := cb.fixups[i]!
  if x64FixupShrinks targetOffs f then
    let saved' := saved + x64FixupSaved targetOffs f
    (flags.set! i true, ckpts.push (f.1 + 4, saved'.toUInt32), saved')
  else (flags, ckpts, saved)

private def pass2ARun (cb : CodeBuf) (targetOffs : Array UInt32) :
    Array Bool × Array (UInt32 × UInt32) × Nat :=
  foldRange cb.fixups.size
    (Array.replicate cb.fixups.size false, Array.emptyWithCapacity (cb.fixups.size / 2 + 1), 0)
    (pass2AStep cb targetOffs)

private theorem pass2A_saved_le_end {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) {k : Nat} (hk : k ≤ cb.fixups.size) :
    x64SavedBefore cb targetOffs k ≤ cb.bytes.size := by
  have h1 := x64SavedBefore_mono cb targetOffs hk
  have h2 : x64SavedBefore cb targetOffs cb.fixups.size = x64SavedUpTo cb targetOffs cb.bytes.size := by
    rw [x64SavedUpTo_eq_savedBefore hwf,
        x64Cutoff_eq_of_spec hwf cb.bytes.size cb.fixups.size (Nat.le_refl _)
          (fun i hi => by rw [getElem!_pos _ i hi]; exact (hwf.inBounds i hi).1)
          (fun _ hlo hhi => by omega)]
  have h3 := x64SavedUpTo_le_self hwf targetOffs cb.bytes.size
  omega

private def x64SavedUpToK (cb : CodeBuf) (targetOffs : Array UInt32) (k oldOff : Nat) : Nat :=
  foldRange k 0 (fun i acc =>
    if cb.fixups[i]!.1.toNat + 4 ≤ oldOff then acc + x64FixupSaved targetOffs cb.fixups[i]! else acc)

private theorem pass2A_inv {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb) (targetOffs : Array UInt32) :
    let r := pass2ARun cb targetOffs
    r.1.size = cb.fixups.size ∧
    (∀ j, j < cb.fixups.size → r.1[j]! = x64FixupShrinks targetOffs cb.fixups[j]!) ∧
    r.2.2 = x64SavedBefore cb targetOffs cb.fixups.size ∧
    (∀ i, i + 1 < r.2.1.size → r.2.1[i]!.1.toNat < r.2.1[i + 1]!.1.toNat) ∧
    (∀ oldOff,
      ((∀ i, i < r.2.1.size → oldOff < r.2.1[i]!.1.toNat) → x64SavedUpTo cb targetOffs oldOff = 0) ∧
      (∀ i, i < r.2.1.size → r.2.1[i]!.1.toNat ≤ oldOff →
        (i + 1 = r.2.1.size ∨ oldOff < r.2.1[i + 1]!.1.toNat) →
        r.2.1[i]!.2.toNat = x64SavedUpTo cb targetOffs oldOff)) := by
  have hmain := foldRange_inv
    (n := cb.fixups.size)
    (init := (Array.replicate cb.fixups.size false, Array.emptyWithCapacity (cb.fixups.size / 2 + 1), 0))
    (f := pass2AStep cb targetOffs)
    (P := fun k st =>
      st.1.size = cb.fixups.size ∧
      (∀ j, j < k → st.1[j]! = x64FixupShrinks targetOffs cb.fixups[j]!) ∧
      (∀ j, k ≤ j → j < cb.fixups.size → st.1[j]! = false) ∧
      st.2.2 = x64SavedBefore cb targetOffs k ∧
      (∀ r, r + 1 < st.2.1.size → st.2.1[r]!.1.toNat < st.2.1[r + 1]!.1.toNat) ∧
      (∀ r, r < st.2.1.size → ∀ j, k ≤ j → j < cb.fixups.size →
        st.2.1[r]!.1.toNat < cb.fixups[j]!.1.toNat + 4) ∧
      (∀ oldOff,
        ((∀ r, r < st.2.1.size → oldOff < st.2.1[r]!.1.toNat) → x64SavedUpToK cb targetOffs k oldOff = 0) ∧
        (∀ r, r < st.2.1.size → st.2.1[r]!.1.toNat ≤ oldOff →
          (r + 1 = st.2.1.size ∨ oldOff < st.2.1[r + 1]!.1.toNat) →
          st.2.1[r]!.2.toNat = x64SavedUpToK cb targetOffs k oldOff)))
    (by
      refine ⟨by simp, fun _ h => by omega, fun j _ hj => ?_, rfl,
              fun _ h => by simp at h, fun _ h => by simp at h,
              fun _ => ⟨fun _ => rfl, fun _ h => by simp at h⟩⟩
      rw [getElem!_pos _ j (by simp [hj]), Array.getElem_replicate])
    (fun k ⟨flags, ckpts, saved⟩ hk ⟨hfsz, hflt, hfge, hsav, hinc, hltNext, hlook⟩ => by
      dsimp only at hfsz hflt hfge hsav hinc hltNext hlook
      dsimp only [pass2AStep]
      by_cases hsh : x64FixupShrinks targetOffs cb.fixups[k]! = true
      · simp only [hsh, ↓reduceIte]
        have hpoBound : cb.fixups[k]!.1.toNat + 4 ≤ cb.bytes.size := by
          rw [getElem!_pos _ k hk]; exact (hwf.inBounds k hk).1
        have hpoAdd : (cb.fixups[k]!.1 + 4).toNat = cb.fixups[k]!.1.toNat + 4 := by
          have h4 : (4 : UInt32).toNat = 4 := rfl
          rw [UInt32.toNat_add, h4, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpoBound hwf.sizeLt)]
        have hsav' : saved + x64FixupSaved targetOffs cb.fixups[k]! = x64SavedBefore cb targetOffs (k + 1) := by
          rw [x64SavedBefore_succ, hsav]
        have hsavU32 : (saved + x64FixupSaved targetOffs cb.fixups[k]!).toUInt32.toNat =
            x64SavedBefore cb targetOffs (k + 1) := by
          rw [toUInt32_toNat_exact (by rw [hsav']; exact Nat.lt_of_le_of_lt (pass2A_saved_le_end hwf targetOffs (by omega)) hwf.sizeLt), hsav']
        refine ⟨by simp [hfsz], ?_, ?_, hsav', ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rw [arr_get!_set!_self _ true (by omega), hsh]
          · rw [arr_get!_set!_ne _ true (by omega) (by omega)]; exact hflt j (by omega)
        · intro j hlo hhi
          rw [arr_get!_set!_ne _ true (by omega) (by omega)]; exact hfge j (by omega) hhi
        · intro r hr; rw [Array.size_push] at hr
          by_cases hrl : r + 1 < ckpts.size
          · rw [arr_get!_push_lt _ _ (by omega), arr_get!_push_lt _ _ hrl]; exact hinc r hrl
          · have hrEq : r + 1 = ckpts.size := by omega
            rw [arr_get!_push_lt _ _ (by omega), hrEq, arr_get!_push_eq, hpoAdd]
            exact hltNext r (by omega) k (Nat.le_refl _) hk
        · intro r hr j hlo hhi; rw [Array.size_push] at hr
          by_cases hrl : r < ckpts.size
          · rw [arr_get!_push_lt _ _ hrl]; exact hltNext r hrl j (by omega) hhi
          · have hrEq : r = ckpts.size := by omega
            rw [hrEq, arr_get!_push_eq, hpoAdd]
            exact hwf.end_strict_mono (i := k) (j := j) (by omega) hhi
        · intro oldOff
          constructor
          · intro hall
            have hlast := hall ckpts.size (by rw [Array.size_push]; omega)
            rw [arr_get!_push_eq, hpoAdd] at hlast
            unfold x64SavedUpToK; rw [foldRange_succ]
            simp only [show ¬ (cb.fixups[k]!.1.toNat + 4 ≤ oldOff) by omega, ↓reduceIte]
            exact (hlook oldOff).1 (fun r hr => by
              have hr' := hall r (by rw [Array.size_push]; omega)
              rwa [arr_get!_push_lt _ _ hr] at hr')
          · intro r hr hle hnext; rw [Array.size_push] at hr hnext
            by_cases hrl : r < ckpts.size
            · rw [arr_get!_push_lt _ _ hrl] at hle ⊢
              have hgtEnd : oldOff < cb.fixups[k]!.1.toNat + 4 := by
                rcases hnext with hbad | hgt
                · omega
                · by_cases hrLast : r + 1 = ckpts.size
                  · rw [hrLast, arr_get!_push_eq, hpoAdd] at hgt; exact hgt
                  · rw [arr_get!_push_lt _ _ (by omega)] at hgt
                    have := hltNext (r + 1) (by omega) k (Nat.le_refl _) hk; omega
              unfold x64SavedUpToK; rw [foldRange_succ]
              simp only [show ¬ (cb.fixups[k]!.1.toNat + 4 ≤ oldOff) by omega, ↓reduceIte]
              apply (hlook oldOff).2 r hrl hle
              by_cases hrLast : r + 1 = ckpts.size
              · exact Or.inl hrLast
              · rcases hnext with hbad | hgt
                · omega
                · rw [arr_get!_push_lt _ _ (by omega)] at hgt; exact Or.inr hgt
            · have hrEq : r = ckpts.size := by omega
              rw [hrEq, arr_get!_push_eq, hpoAdd] at hle
              rw [hrEq, arr_get!_push_eq, hsavU32]
              suffices ∀ m, m ≤ k + 1 →
                  x64SavedUpToK cb targetOffs m oldOff = x64SavedBefore cb targetOffs m from
                (this (k + 1) (Nat.le_refl _)).symm
              intro m
              induction m with
              | zero => intro _; rfl
              | succ t iht =>
                intro ht
                have hstep1 : x64SavedUpToK cb targetOffs (t + 1) oldOff =
                    if cb.fixups[t]!.1.toNat + 4 ≤ oldOff then
                      x64SavedUpToK cb targetOffs t oldOff + x64FixupSaved targetOffs cb.fixups[t]!
                    else x64SavedUpToK cb targetOffs t oldOff := by
                  unfold x64SavedUpToK; rw [foldRange_succ]
                have hstep2 : x64SavedBefore cb targetOffs (t + 1) =
                    x64SavedBefore cb targetOffs t + x64FixupSaved targetOffs cb.fixups[t]! := by
                  unfold x64SavedBefore; rw [foldRange_succ]
                rw [hstep1, hstep2, iht (by omega)]
                have hleT : cb.fixups[t]!.1.toNat + 4 ≤ oldOff := by
                  by_cases htk : t = k
                  · subst htk; exact hle
                  · have := hwf.end_strict_mono (i := t) (j := k) (by omega) hk; omega
                simp only [hleT, ↓reduceIte]
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        have hs0 : x64FixupSaved targetOffs cb.fixups[k]! = 0 := by
          unfold x64FixupSaved; simp [hsh]
        refine ⟨hfsz, ?_, ?_, ?_, hinc, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rw [hfge j (Nat.le_refl _) hk]; exact (Bool.eq_false_iff.mpr hsh).symm
          · exact hflt j (by omega)
        · intro j hlo hhi; exact hfge j (by omega) hhi
        · rw [x64SavedBefore, foldRange_succ, hs0, Nat.add_zero]; exact hsav
        · intro r hr j hlo hhi; exact hltNext r hr j (by omega) hhi
        · intro oldOff
          have hstepK : x64SavedUpToK cb targetOffs (k + 1) oldOff = x64SavedUpToK cb targetOffs k oldOff := by
            unfold x64SavedUpToK; rw [foldRange_succ, hs0]; split <;> omega
          rw [hstepK]; exact hlook oldOff)
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.2⟩

private theorem bsearch_spec (ckpts : Array (UInt32 × UInt32)) (oldOff : Nat)
    (hinc : ∀ r, r + 1 < ckpts.size → ckpts[r]!.1.toNat < ckpts[r + 1]!.1.toNat) :
    ∀ (d lo hi : Nat), hi - lo = d → lo ≤ hi → hi ≤ ckpts.size →
      (∀ r, r < lo → ckpts[r]!.1.toNat ≤ oldOff) →
      (∀ r, hi ≤ r → r < ckpts.size → oldOff < ckpts[r]!.1.toNat) →
      let idx := X64Emit.remapShrunkOffset.bsearch ckpts oldOff lo hi
      idx ≤ ckpts.size ∧
      (∀ r, r < idx → ckpts[r]!.1.toNat ≤ oldOff) ∧
      (∀ r, idx ≤ r → r < ckpts.size → oldOff < ckpts[r]!.1.toNat) := by
  have hmono : ∀ a b, a ≤ b → b < ckpts.size → ckpts[a]!.1.toNat ≤ ckpts[b]!.1.toNat := by
    intro a b hab hb
    induction b with
    | zero =>
      have h0 : a = 0 := by omega
      subst h0; exact Nat.le_refl _
    | succ m ih =>
      by_cases heq : a = m + 1
      · subst heq; exact Nat.le_refl _
      · have h1 := ih (by omega) (by omega); have h2 := hinc m hb; omega
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hle hhi hloP hhiP
    dsimp only
    rw [X64Emit.remapShrunkOffset.bsearch_step]
    by_cases hge : lo ≥ hi
    · simp only [hge, ↓reduceIte]
      have heq : lo = hi := by omega
      subst heq; exact ⟨hhi, hloP, hhiP⟩
    · simp only [hge, ↓reduceIte]
      by_cases hc : ckpts[(lo + hi) / 2]!.1.toNat ≤ oldOff
      · simp only [hc, ↓reduceIte]
        exact ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl (by omega) hhi
          (fun r hr => Nat.le_trans (hmono r ((lo + hi) / 2) (by omega) (by omega)) hc) hhiP
      · simp only [hc, ↓reduceIte]
        exact ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl (by omega) (by omega) hloP
          (fun r hr hrSz => by have := hmono ((lo + hi) / 2) r hr hrSz; omega)

private theorem remapShrunkOffset_pass2A_eq {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) (oldOff : Nat) :
    X64Emit.remapShrunkOffset (pass2ARun cb targetOffs).2.1 oldOff =
      x64RemapOff cb targetOffs oldOff := by
  have ⟨_, _, _, hinc, hlook⟩ := pass2A_inv hwf targetOffs
  generalize (pass2ARun cb targetOffs).2.1 = ckpts at hinc hlook ⊢
  unfold X64Emit.remapShrunkOffset x64RemapOff
  by_cases hemp : ckpts.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hsz0 : ckpts.size = 0 := by rw [Array.isEmpty_iff.mp hemp]; rfl
    rw [(hlook oldOff).1 (fun r hr => by omega), Nat.sub_zero]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have ⟨hidxLe, hidxLt, hidxGe⟩ := bsearch_spec ckpts oldOff hinc ckpts.size 0 ckpts.size
      (Nat.sub_zero _) (Nat.zero_le _) (Nat.le_refl _) (fun _ h => by omega) (fun _ _ _ => by omega)
    generalize X64Emit.remapShrunkOffset.bsearch ckpts oldOff 0 ckpts.size = idx at hidxLe hidxLt hidxGe ⊢
    by_cases hidx0 : idx = 0
    · simp only [hidx0, beq_self_eq_true, ↓reduceIte]
      rw [(hlook oldOff).1 (fun r hr => hidxGe r (by omega) hr), Nat.sub_zero]
    · have hbeq : (idx == 0) = false := beq_eq_false_iff_ne.mpr hidx0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hval := (hlook oldOff).2 (idx - 1) (by omega) (hidxLt (idx - 1) (by omega))
        (by
          by_cases hlast : idx = ckpts.size
          · exact Or.inl (by omega)
          · right
            have hsub : idx - 1 + 1 = idx := by omega
            rw [hsub]; exact hidxGe idx (Nat.le_refl _) (by omega))
      rw [hval]

/-! #### `X64Emit.appendByteSlice` Prefix & Verbatim Copy Lemmas -/

private theorem appendByteSlice_data (out src : ByteArray) (cursor limit : Nat)
    (hle : cursor ≤ limit) (hsrc : limit ≤ src.size) :
    (X64Emit.appendByteSlice out src cursor limit).data =
      out.data ++ src.data.extract cursor limit := by
  unfold X64Emit.appendByteSlice
  by_cases hlt : cursor < limit
  · simp only [hlt, hsrc, ↓reduceIte]
    unfold ByteArray.copySlice; dsimp only
    have hadd : cursor + (limit - cursor) = limit := by omega
    have hleft : out.data.extract 0 out.data.size = out.data := by
      apply Array.ext
      · simp only [Array.size_extract]; omega
      · intro i hi _; rw [Array.getElem_extract]; simp
    have hright : ∀ k, out.data.extract (out.data.size + k) = #[] := fun k => by
      apply Array.ext
      · simp only [Array.size_extract, Array.size_empty]; omega
      · intro i hi _; simp only [Array.size_extract] at hi; omega
    change out.data.extract 0 out.data.size ++ src.data.extract cursor (cursor + (limit - cursor)) ++
        out.data.extract (out.data.size + min (limit - cursor) (src.data.size - cursor)) = _
    rw [hleft, hadd, hright, Array.append_empty]
  · have heq : cursor = limit := by omega
    subst heq
    simp only [hlt, ↓reduceIte]
    have hemp : src.data.extract cursor cursor = #[] := by
      apply Array.ext
      · simp only [Array.size_extract, Array.size_empty]; omega
      · intro i hi _; simp only [Array.size_extract] at hi; omega
    rw [hemp, Array.append_empty]

private theorem appendByteSlice_size (out src : ByteArray) (cursor limit : Nat)
    (hle : cursor ≤ limit) (hsrc : limit ≤ src.size) :
    (X64Emit.appendByteSlice out src cursor limit).size = out.size + (limit - cursor) := by
  change (X64Emit.appendByteSlice out src cursor limit).data.size = out.data.size + (limit - cursor)
  rw [appendByteSlice_data out src cursor limit hle hsrc, Array.size_append, Array.size_extract]
  have : limit ≤ src.data.size := hsrc; omega

private theorem appendByteSlice_isPrefix (out src : ByteArray) (cursor limit : Nat)
    (hle : cursor ≤ limit) (hsrc : limit ≤ src.size) :
    CodeBuf.IsPrefix out (X64Emit.appendByteSlice out src cursor limit) := by
  have hsz := appendByteSlice_size out src cursor limit hle hsrc
  refine ⟨by omega, fun i hi => ?_⟩
  change (X64Emit.appendByteSlice out src cursor limit).data[i]! = out.data[i]!
  rw [getElem!_pos _ i (by change i < (X64Emit.appendByteSlice out src cursor limit).size; omega),
      getElem!_pos _ i hi]
  simp only [appendByteSlice_data out src cursor limit hle hsrc, Array.getElem_append_left hi]

private theorem appendByteSlice_get!_copied (out src : ByteArray) (cursor limit k : Nat)
    (hle : cursor ≤ limit) (hsrc : limit ≤ src.size) (hk : k < limit - cursor) :
    (X64Emit.appendByteSlice out src cursor limit).get! (out.size + k) = src.get! (cursor + k) := by
  have hsz := appendByteSlice_size out src cursor limit hle hsrc
  change (X64Emit.appendByteSlice out src cursor limit).data[out.data.size + k]! = src.data[cursor + k]!
  rw [getElem!_pos _ (out.data.size + k) (by change out.size + k < (X64Emit.appendByteSlice out src cursor limit).size; omega),
      getElem!_pos src.data (cursor + k) (by change cursor + k < src.size; omega)]
  simp only [appendByteSlice_data out src cursor limit hle hsrc]
  rw [Array.getElem_append_right (Nat.le_add_right out.data.size k)]
  have hsub : out.data.size + k - out.data.size = k := Nat.add_sub_cancel_left _ _
  simp only [hsub, Array.getElem_extract]

private theorem appendByteSlice_x64BytesAt (out src : ByteArray) (cursor limit off : Nat)
    (bs : List UInt8) (hle : cursor ≤ limit) (hsrc : limit ≤ src.size)
    (hoffLo : cursor ≤ off) (hoffHi : off + bs.length ≤ limit)
    (hs : X64BytesAt src off bs) :
    X64BytesAt (X64Emit.appendByteSlice out src cursor limit) (out.size + (off - cursor)) bs := by
  have hsz := appendByteSlice_size out src cursor limit hle hsrc
  refine ⟨by omega, fun i hi => ?_⟩
  have hadd : out.size + (off - cursor) + i = out.size + ((off - cursor) + i) := by omega
  rw [hadd, appendByteSlice_get!_copied out src cursor limit ((off - cursor) + i) hle hsrc (by omega)]
  have hsrcIdx : cursor + ((off - cursor) + i) = off + i := by omega
  rw [hsrcIdx]; exact hs.2 i hi

/-! #### Pass-2B Streaming Invariant, Shared Decomposition Helpers, & Production `finalizeX64CodeBuf` Theorems -/

private def pass2BStep (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32)
    (newPcTableOff : Int) (i : Nat) (st : ByteArray × Nat) : ByteArray × Nat :=
  let (out, cursor) := st
  match cb.fixups[i]! with
  | (patchOffU, tgtId, kind) =>
    let patchOff := patchOffU.toNat
    let tgtNew : Int :=
      if tgtId.toNat < newTargets.size then (newTargets[tgtId.toNat]!.toNat : Int) else 0
    if shrinkFlags[i]! then
      if kind == X64Emit.fixupKindJmpRelax then
        let opcOff := patchOff - 1
        let out := X64Emit.appendByteSlice out cb.bytes cursor opcOff
        let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
        ((out.push 0xEB).push (Int8.ofInt rel8Off).toUInt8, patchOff + 4)
      else
        let opcOff := patchOff - 2
        let out := X64Emit.appendByteSlice out cb.bytes cursor opcOff
        let ccByte := cb.bytes.get! (patchOff - 1) - 0x10
        let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
        ((out.push ccByte).push (Int8.ofInt rel8Off).toUInt8, patchOff + 4)
    else
      let out := X64Emit.appendByteSlice out cb.bytes cursor patchOff
      let disp : Int32 :=
        if kind == X64Emit.fixupKindPcTableEntry then Int32.ofInt (tgtNew - newPcTableOff)
        else Int32.ofInt (tgtNew - ((out.size + 4 : Nat) : Int))
      let u := disp.toUInt32
      ((((out.push u.toUInt8).push (u >>> 8).toUInt8).push (u >>> 16).toUInt8).push (u >>> 24).toUInt8,
       patchOff + 4)

private def Pass2BInv (cb : CodeBuf) (targetOffs : Array UInt32) (k : Nat) (st : ByteArray × Nat) : Prop :=
  st.2 = (if k = 0 then 0 else cb.fixups[k - 1]!.1.toNat + 4) ∧
  st.2 ≤ cb.bytes.size ∧
  x64SavedBefore cb targetOffs k ≤ st.2 ∧
  st.1.size = st.2 - x64SavedBefore cb targetOffs k

private theorem x64FixupShrinks_kind_or {targetOffs : Array UInt32} {f : Fixup}
    (hsh : x64FixupShrinks targetOffs f = true) :
    f.2.2 = X64Emit.fixupKindJmpRelax ∨ f.2.2 = X64Emit.fixupKindJccRelax := by
  unfold x64FixupShrinks at hsh
  rcases f with ⟨po, ti, kd⟩
  by_cases h2 : kd = X64Emit.fixupKindJmpRelax
  · exact Or.inl h2
  · by_cases h3 : kd = X64Emit.fixupKindJccRelax
    · exact Or.inr h3
    · have hne2 : (kd == X64Emit.fixupKindJmpRelax) = false := beq_eq_false_iff_ne.mpr h2
      have hne3 : (kd == X64Emit.fixupKindJccRelax) = false := beq_eq_false_iff_ne.mpr h3
      simp [hne2, hne3] at hsh

private theorem pass2B_step_inv {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) (newTargets : Array UInt32) (newPcTableOff : Int)
    {shrinkFlags : Array Bool}
    (hflags : ∀ j, j < cb.fixups.size → shrinkFlags[j]! = x64FixupShrinks targetOffs cb.fixups[j]!)
    {k : Nat} (hk : k < cb.fixups.size) {st : ByteArray × Nat}
    (hinv : Pass2BInv cb targetOffs k st) :
    Pass2BInv cb targetOffs (k + 1) (pass2BStep cb shrinkFlags newTargets newPcTableOff k st) ∧
    CodeBuf.IsPrefix st.1 (pass2BStep cb shrinkFlags newTargets newPcTableOff k st).1 := by
  rcases st with ⟨out, cursor⟩
  rcases hinv with ⟨hcur, hcurLe, hsavLe, houtSz⟩
  dsimp only at hcur hcurLe hsavLe houtSz
  have hcurSpan : cursor ≤ x64FixupSpanStart cb.fixups[k]! := by
    rw [hcur]; split
    · exact Nat.zero_le _
    · exact hwf.ordered_lt (i := k - 1) (j := k) (by omega) hk
  have hb := hwf.inBounds k hk
  rw [← getElem!_pos _ k hk] at hb
  dsimp only [pass2BStep]
  rw [hflags k hk]
  rcases hfEq : cb.fixups[k]! with ⟨patchOffU, tgtId, kind⟩
  rw [hfEq] at hb hcurSpan
  dsimp only at hb
  by_cases hsh : x64FixupShrinks targetOffs (patchOffU, tgtId, kind) = true
  · simp only [hsh, ↓reduceIte]
    have hkindOr := x64FixupShrinks_kind_or hsh
    by_cases h2 : kind = X64Emit.fixupKindJmpRelax
    · have hb1 := hb.2.1 h2
      have hcurOpc : cursor ≤ patchOffU.toNat - 1 := by
        unfold x64FixupSpanStart at hcurSpan; simp only [h2, beq_self_eq_true, ↓reduceIte] at hcurSpan; exact hcurSpan
      have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k + 3 := by
        rw [x64SavedBefore_succ]; unfold x64FixupSaved; rw [hfEq, hsh, h2]; rfl
      simp only [h2, beq_self_eq_true, ↓reduceIte]
      have hpre := appendByteSlice_isPrefix out cb.bytes cursor (patchOffU.toNat - 1) hcurOpc (by omega)
      have hszA := appendByteSlice_size out cb.bytes cursor (patchOffU.toNat - 1) hcurOpc (by omega)
      refine ⟨⟨by simp [hfEq], hb.1, by omega, ?_⟩,
              (hpre.trans (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)⟩
      simp only [ByteArray.size_push, hszA, houtSz, hsavStep]; omega
    · have h3 : kind = X64Emit.fixupKindJccRelax := hkindOr.resolve_left h2
      have hb2 := hb.2.2 h3
      have hne2 : (kind == X64Emit.fixupKindJmpRelax) = false := beq_eq_false_iff_ne.mpr h2
      have hcurOpc : cursor ≤ patchOffU.toNat - 2 := by
        rw [h3] at hcurSpan; exact hcurSpan
      have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k + 4 := by
        rw [x64SavedBefore_succ]; unfold x64FixupSaved; rw [hfEq, hsh, h3]; rfl
      simp only [hne2, Bool.false_eq_true, ↓reduceIte]
      have hpre := appendByteSlice_isPrefix out cb.bytes cursor (patchOffU.toNat - 2) hcurOpc (by omega)
      have hszA := appendByteSlice_size out cb.bytes cursor (patchOffU.toNat - 2) hcurOpc (by omega)
      refine ⟨⟨by simp [hfEq], hb.1, by omega, ?_⟩,
              (hpre.trans (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)⟩
      simp only [ByteArray.size_push, hszA, houtSz, hsavStep]; omega
  · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
    have hcurPo : cursor ≤ patchOffU.toNat := Nat.le_trans hcurSpan (x64FixupSpanStart_le _)
    have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k := by
      rw [x64SavedBefore_succ]; unfold x64FixupSaved; rw [hfEq]
      simp only [hsh, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hpre := appendByteSlice_isPrefix out cb.bytes cursor patchOffU.toNat hcurPo (by omega)
    have hszA := appendByteSlice_size out cb.bytes cursor patchOffU.toNat hcurPo (by omega)
    refine ⟨⟨by simp [hfEq], hb.1, by omega, ?_⟩,
            (((hpre.trans (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)).trans
              (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)⟩
    simp only [ByteArray.size_push, hszA, houtSz, hsavStep]; omega

private theorem shrinkPass_eq (cb : CodeBuf) (targetOffs : Array UInt32) :
      (forIn (m := Id) [:cb.fixups.size]
        (Array.replicate cb.fixups.size false, Array.emptyWithCapacity (cb.fixups.size / 2 + 1), 0)
        fun i __s =>
          if (cb.fixups[i]!.2.2 == fixupKindJmpRelax || cb.fixups[i]!.2.2 == fixupKindJccRelax) = true then
            if (decide (-128 ≤ (if cb.fixups[i]!.2.1.toNat < targetOffs.size then
                    (targetOffs[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                  ((cb.fixups[i]!.1.toNat + 4 : Nat) : Int)) &&
                decide ((if cb.fixups[i]!.2.1.toNat < targetOffs.size then
                    (targetOffs[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                  ((cb.fixups[i]!.1.toNat + 4 : Nat) : Int) ≤ 127)) = true then
              ForInStep.yield
                (__s.1.set! i true,
                 __s.2.1.push (cb.fixups[i]!.1 + 4,
                   (__s.2.2 + if (cb.fixups[i]!.2.2 == fixupKindJmpRelax) = true then 3 else 4).toUInt32),
                 __s.2.2 + if (cb.fixups[i]!.2.2 == fixupKindJmpRelax) = true then 3 else 4)
            else ForInStep.yield (__s.1, __s.2.1, __s.2.2)
          else ForInStep.yield (__s.1, __s.2.1, __s.2.2)) =
      pass2ARun cb targetOffs := by
    unfold pass2ARun
    rw [← stdRange_forIn_eq_foldRange]
    change (forIn (m := Id) [:cb.fixups.size] _ _) = (forIn (m := Id) [:cb.fixups.size] _ _)
    apply congrArg (forIn (m := Id) [:cb.fixups.size] _)
    funext i ⟨fl, ck, sv⟩
    dsimp only [pass2AStep, x64FixupSaved, x64FixupShrinks, Pure.pure]
    cases cb.fixups[i]! with | mk po rest =>
    cases rest with | mk ti kd =>
    dsimp only
    by_cases hk : (kd == fixupKindJmpRelax || kd == fixupKindJccRelax) = true
    · simp only [hk, ↓reduceIte]
      let tgtOff : Int := if ti.toNat < targetOffs.size then (targetOffs[ti.toNat]!.toNat : Int) else 0
      let delta : Int := tgtOff - ((po.toNat + 4 : Nat) : Int)
      by_cases hd : (decide (-128 ≤ delta) && decide (delta ≤ 127)) = true
      · dsimp only [tgtOff, delta] at hd; simp only [hd, ↓reduceIte]
      · dsimp only [tgtOff, delta] at hd; simp only [hd, Bool.false_eq_true, ↓reduceIte]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]

#trjitt_verify_axioms shrinkPass_eq

private theorem finalizeX64CodeBuf_fst_eq (cb : CodeBuf) (targetOffs : Array UInt32)
    (pcTableTargetId : UInt32) :
    (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1 =
      let p2a := pass2ARun cb targetOffs
      if p2a.2.1.isEmpty then
        X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId
      else
        let newTargets := targetOffs.map fun off => (X64Emit.remapShrunkOffset p2a.2.1 off.toNat).toUInt32
        let newPcTableOff : Int :=
          if pcTableTargetId.toNat < newTargets.size then (newTargets[pcTableTargetId.toNat]!.toNat : Int) else 0
        let initOut := ByteArray.emptyWithCapacity (cb.bytes.size - p2a.2.1[p2a.2.1.size - 1]!.2.toNat)
        let res := foldRange cb.fixups.size (initOut, 0) (pass2BStep cb p2a.1 newTargets newPcTableOff)
        X64Emit.appendByteSlice res.1 cb.bytes res.2 cb.bytes.size := by
  unfold X64Emit.finalizeX64CodeBuf CodeBuf.fixupCount CodeBuf.fixupAt
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [shrinkPass_eq]
  split
  · rfl
  · let p2a := pass2ARun cb targetOffs
    let newTargets := targetOffs.map fun off => (X64Emit.remapShrunkOffset p2a.2.1 off.toNat).toUInt32
    let newPcTableOff : Int :=
      if pcTableTargetId.toNat < newTargets.size then (newTargets[pcTableTargetId.toNat]!.toNat : Int) else 0
    let initOut := ByteArray.emptyWithCapacity (cb.bytes.size - p2a.2.1[p2a.2.1.size - 1]!.2.toNat)
    have h2b_eq :
        (forIn (m := Id) [:cb.fixups.size] (initOut, 0)
          fun i __s =>
            if p2a.1[i]! = true then
              if (cb.fixups[i]!.2.2 == fixupKindJmpRelax) = true then
                ForInStep.yield
                  (((appendByteSlice __s.1 cb.bytes __s.2 (cb.fixups[i]!.1.toNat - 1)).push 235).push
                    (Int8.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                        (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                      (((appendByteSlice __s.1 cb.bytes __s.2 (cb.fixups[i]!.1.toNat - 1)).size + 2 : Nat) : Int))).toUInt8,
                   cb.fixups[i]!.1.toNat + 4)
              else
                ForInStep.yield
                  (((appendByteSlice __s.1 cb.bytes __s.2 (cb.fixups[i]!.1.toNat - 2)).push
                      (cb.bytes.get! (cb.fixups[i]!.1.toNat - 1) - 16)).push
                    (Int8.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                        (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                      (((appendByteSlice __s.1 cb.bytes __s.2 (cb.fixups[i]!.1.toNat - 2)).size + 2 : Nat) : Int))).toUInt8,
                   cb.fixups[i]!.1.toNat + 4)
            else
              ForInStep.yield
                (((((appendByteSlice __s.1 cb.bytes __s.2 cb.fixups[i]!.1.toNat).push
                    ((if (cb.fixups[i]!.2.2 == fixupKindPcTableEntry) = true then
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) - newPcTableOff)
                      else
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                          (((appendByteSlice __s.1 cb.bytes __s.2 cb.fixups[i]!.1.toNat).size + 4 : Nat) : Int))).toUInt32).toUInt8).push
                  (((if (cb.fixups[i]!.2.2 == fixupKindPcTableEntry) = true then
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) - newPcTableOff)
                      else
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                          (((appendByteSlice __s.1 cb.bytes __s.2 cb.fixups[i]!.1.toNat).size + 4 : Nat) : Int))).toUInt32 >>> 8).toUInt8)).push
                  (((if (cb.fixups[i]!.2.2 == fixupKindPcTableEntry) = true then
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) - newPcTableOff)
                      else
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                          (((appendByteSlice __s.1 cb.bytes __s.2 cb.fixups[i]!.1.toNat).size + 4 : Nat) : Int))).toUInt32 >>> 16).toUInt8)).push
                  (((if (cb.fixups[i]!.2.2 == fixupKindPcTableEntry) = true then
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) - newPcTableOff)
                      else
                        Int32.ofInt ((if cb.fixups[i]!.2.1.toNat < newTargets.size then
                            (newTargets[cb.fixups[i]!.2.1.toNat]!.toNat : Int) else 0) -
                          (((appendByteSlice __s.1 cb.bytes __s.2 cb.fixups[i]!.1.toNat).size + 4 : Nat) : Int))).toUInt32 >>> 24).toUInt8),
                 cb.fixups[i]!.1.toNat + 4)) =
        foldRange cb.fixups.size (initOut, 0) (pass2BStep cb p2a.1 newTargets newPcTableOff) := by
      rw [← stdRange_forIn_eq_foldRange]
      change (forIn (m := Id) [:cb.fixups.size] (initOut, 0) _) = (forIn (m := Id) [:cb.fixups.size] (initOut, 0) _)
      apply congrArg (forIn (m := Id) [:cb.fixups.size] (initOut, 0))
      funext i ⟨out, cur⟩
      dsimp only [pass2BStep, Pure.pure]
      cases cb.fixups[i]! with | mk po rest =>
      cases rest with | mk ti kd =>
      dsimp only
      split
      · split <;> rfl
      · rfl
    dsimp only [p2a, newTargets, newPcTableOff, initOut] at h2b_eq
    rw [h2b_eq]

private theorem finalizeX64CodeBuf_of_empty_ckpts {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId : UInt32} (hwf : X64RelaxFixupsWf cb)
    (hemp : (pass2ARun cb targetOffs).2.1.isEmpty = true) :
    (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1 =
      X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId ∧
    (∀ off, x64RemapOff cb targetOffs off = off) := by
  have ⟨_, _, _, _, hlook⟩ := pass2A_inv hwf targetOffs
  have hsz0 : (pass2ARun cb targetOffs).2.1.size = 0 := by rw [Array.isEmpty_iff.mp hemp]; rfl
  refine ⟨by rw [finalizeX64CodeBuf_fst_eq]; simp [hemp], fun off => ?_⟩
  unfold x64RemapOff; rw [(hlook off).1 (fun r hr => by omega), Nat.sub_zero]

/-- Every published PC offset uses the very same remapping as the
    displacements in the rewritten code, also when no site shrinks. -/
theorem finalizeX64CodeBuf_pcOffs_eq {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (offs : Array UInt32) (tid : UInt32) :
    (X64Emit.finalizeX64CodeBuf cb offs tid).2 =
      cb.pcOffs.map (fun off => (x64RemapOff cb offs off.toNat).toUInt32) := by
  unfold X64Emit.finalizeX64CodeBuf CodeBuf.fixupCount CodeBuf.fixupAt
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [shrinkPass_eq]
  split
  · rename_i h
    have eq := (finalizeX64CodeBuf_of_empty_ckpts (pcTableTargetId := tid) hwf h).2
    simp [eq]
  · simp only [remapShrunkOffset_pass2A_eq hwf]

#trjitt_verify_axioms finalizeX64CodeBuf_pcOffs_eq

private def pass2BNewTargets (cb : CodeBuf) (targetOffs : Array UInt32) : Array UInt32 :=
  targetOffs.map fun off => (X64Emit.remapShrunkOffset (pass2ARun cb targetOffs).2.1 off.toNat).toUInt32

private def pass2BNewPcTableOff (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32) : Int :=
  let nt := pass2BNewTargets cb targetOffs
  if pcTableTargetId.toNat < nt.size then (nt[pcTableTargetId.toNat]!.toNat : Int) else 0

private def pass2BMid (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32) (k : Nat) :
    ByteArray × Nat :=
  let p2a := pass2ARun cb targetOffs
  let initOut := ByteArray.emptyWithCapacity (cb.bytes.size - p2a.2.1[p2a.2.1.size - 1]!.2.toNat)
  foldRange k (initOut, 0)
    (pass2BStep cb p2a.1 (pass2BNewTargets cb targetOffs) (pass2BNewPcTableOff cb targetOffs pcTableTargetId))

private theorem finalizeX64CodeBuf_pass2B_at {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId : UInt32} {k : Nat}
    (hwf : X64RelaxFixupsWf cb) (hk : k < cb.fixups.size)
    (hne : (pass2ARun cb targetOffs).2.1.isEmpty = false) :
    let mid := pass2BMid cb targetOffs pcTableTargetId k
    let after := pass2BStep cb (pass2ARun cb targetOffs).1
      (pass2BNewTargets cb targetOffs) (pass2BNewPcTableOff cb targetOffs pcTableTargetId) k mid
    Pass2BInv cb targetOffs k mid ∧
    CodeBuf.IsPrefix after.1 (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1 := by
  have ⟨_, hflags, _, _, _⟩ := pass2A_inv hwf targetOffs
  dsimp only [pass2BMid, pass2BNewTargets, pass2BNewPcTableOff]
  let p2a := pass2ARun cb targetOffs
  let newTargets := targetOffs.map fun off => (X64Emit.remapShrunkOffset p2a.2.1 off.toNat).toUInt32
  let newPcTableOff : Int :=
    if pcTableTargetId.toNat < newTargets.size then (newTargets[pcTableTargetId.toNat]!.toNat : Int) else 0
  let initOut := ByteArray.emptyWithCapacity (cb.bytes.size - p2a.2.1[p2a.2.1.size - 1]!.2.toNat)
  have hinitInv : Pass2BInv cb targetOffs 0 (initOut, 0) := ⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩
  have ⟨hmidInv, _, _, hpreAfter, hfinInv⟩ :=
    foldRange_at_step
      (P := Pass2BInv cb targetOffs) (R := fun s₁ s₂ => CodeBuf.IsPrefix s₁.1 s₂.1)
      (fun _ => CodeBuf.IsPrefix.refl _) (fun h1 h2 => h1.trans h2) hk hinitInv
      (fun j s hj hsj => pass2B_step_inv hwf targetOffs newTargets newPcTableOff hflags hj hsj)
  refine ⟨hmidInv, ?_⟩
  rw [finalizeX64CodeBuf_fst_eq]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact hpreAfter.trans (appendByteSlice_isPrefix _ cb.bytes _ cb.bytes.size hfinInv.2.1 (Nat.le_refl _))

private theorem newTargets_get!_eq {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    (targetOffs : Array UInt32) {tgtId : UInt32}
    (htgt : tgtId.toNat < targetOffs.size) (htgtBound : targetOffs[tgtId.toNat]!.toNat ≤ cb.bytes.size) :
    tgtId.toNat < (pass2BNewTargets cb targetOffs).size ∧
    (pass2BNewTargets cb targetOffs)[tgtId.toNat]!.toNat =
      x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat := by
  unfold pass2BNewTargets
  have hsz : (targetOffs.map fun off => (X64Emit.remapShrunkOffset (pass2ARun cb targetOffs).2.1 off.toNat).toUInt32).size =
      targetOffs.size := Array.size_map
  refine ⟨by rw [hsz]; exact htgt, ?_⟩
  rw [getElem!_pos _ tgtId.toNat (by rw [hsz]; exact htgt),
      Array.getElem_map, ← getElem!_pos targetOffs tgtId.toNat htgt,
      remapShrunkOffset_pass2A_eq hwf targetOffs]
  exact toUInt32_toNat_exact (Nat.lt_of_le_of_lt (Nat.le_trans (x64RemapOff_le_self cb targetOffs _) htgtBound) hwf.sizeLt)

/-- **Production `finalizeX64CodeBuf` Pure-Span Preservation (`finalizeX64CodeBuf_pure_x64BytesAt`):**
    Every pure byte span `[off, off + bs.length)` inside `cb.bytes` disjoint from all fixup spans
    survives `X64Emit.finalizeX64CodeBuf` verbatim at `x64RemapOff cb targetOffs off`! -/
theorem finalizeX64CodeBuf_pure_x64BytesAt {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId : UInt32} {off : Nat} {bs : List UInt8}
    (hwf : X64RelaxFixupsWf cb) (hs : X64BytesAt cb.bytes off bs)
    (hdisj : ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ off ∨ off + bs.length ≤ x64FixupSpanStart cb.fixups[i]!) :
    X64BytesAt (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1
      (x64RemapOff cb targetOffs off) bs := by
  cases hemp : (pass2ARun cb targetOffs).2.1.isEmpty with
  | true =>
    have ⟨hEq, hrem⟩ := finalizeX64CodeBuf_of_empty_ckpts (pcTableTargetId := pcTableTargetId) hwf hemp
    rw [hEq, hrem]
    refine applyX64Rel32Fixups_sliceAt_disjoint cb targetOffs pcTableTargetId off bs hs fun f hf => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have hi' : i < cb.fixups.size := by simpa using hi
    have hgi : cb.fixups.toList[i] = cb.fixups[i]! := by rw [Array.getElem_toList, getElem!_pos _ i hi']
    rw [hgi]
    rcases hdisj i hi' with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (Nat.le_trans h2 (x64FixupSpanStart_le _))
  | false =>
    have ⟨_, hflags, _, _, _⟩ := pass2A_inv hwf targetOffs
    have ⟨hkLe, hkLt, hkGe⟩ := x64Cutoff_spec hwf off
    let k := x64Cutoff cb off
    have hremEq : x64RemapOff cb targetOffs off = off - x64SavedBefore cb targetOffs k := by
      unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf]
    by_cases hkLtN : k < cb.fixups.size
    · let mid := pass2BMid cb targetOffs pcTableTargetId k
      have ⟨hmidInv, hpreTotal⟩ := finalizeX64CodeBuf_pass2B_at (pcTableTargetId := pcTableTargetId) hwf hkLtN hemp
      change Pass2BInv cb targetOffs k mid at hmidInv
      apply x64BytesAt_mono hpreTotal
      have hcurLeOff : mid.2 ≤ off := by
        rw [hmidInv.1]; split
        · exact Nat.zero_le _
        · exact hkLt (k - 1) (by omega)
      have hoffHiSpan : off + bs.length ≤ x64FixupSpanStart cb.fixups[k]! := by
        rcases hdisj k hkLtN with hbad | hok
        · have := hkGe k (Nat.le_refl _) hkLtN; omega
        · exact hok
      have hmidOffEq : mid.1.size + (off - mid.2) = x64RemapOff cb targetOffs off := by
        rw [hremEq, hmidInv.2.2.2]; have := hmidInv.2.2.1; omega
      rw [← hmidOffEq]
      dsimp only [pass2BStep]
      rw [hflags k hkLtN]
      have hb := hwf.inBounds k hkLtN; rw [← getElem!_pos _ k hkLtN] at hb
      rcases hfEq : cb.fixups[k]! with ⟨patchOffU, tgtId, kind⟩
      rw [hfEq] at hb hoffHiSpan
      dsimp only at hb
      by_cases hsh : x64FixupShrinks targetOffs (patchOffU, tgtId, kind) = true
      · simp only [hsh, ↓reduceIte]
        have hkindOr := x64FixupShrinks_kind_or hsh
        by_cases h2 : kind = X64Emit.fixupKindJmpRelax
        · simp only [h2, beq_self_eq_true, ↓reduceIte]
          have hlim : off + bs.length ≤ patchOffU.toNat - 1 := by
            rw [h2] at hoffHiSpan; exact hoffHiSpan
          exact x64BytesAt_mono ((CodeBuf.isPrefix_push _ _).trans (CodeBuf.isPrefix_push _ _))
            (appendByteSlice_x64BytesAt mid.1 cb.bytes mid.2 (patchOffU.toNat - 1) off bs (by omega) (by omega) hcurLeOff hlim hs)
        · have h3 : kind = X64Emit.fixupKindJccRelax := hkindOr.resolve_left h2
          have hne2 : (kind == X64Emit.fixupKindJmpRelax) = false := beq_eq_false_iff_ne.mpr h2
          simp only [hne2, Bool.false_eq_true, ↓reduceIte]
          have hlim : off + bs.length ≤ patchOffU.toNat - 2 := by
            rw [h3] at hoffHiSpan; exact hoffHiSpan
          exact x64BytesAt_mono ((CodeBuf.isPrefix_push _ _).trans (CodeBuf.isPrefix_push _ _))
            (appendByteSlice_x64BytesAt mid.1 cb.bytes mid.2 (patchOffU.toNat - 2) off bs (by omega) (by omega) hcurLeOff hlim hs)
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        have hlim : off + bs.length ≤ patchOffU.toNat := Nat.le_trans hoffHiSpan (x64FixupSpanStart_le _)
        exact x64BytesAt_mono
          ((((CodeBuf.isPrefix_push _ _).trans (CodeBuf.isPrefix_push _ _)).trans
            (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _))
          (appendByteSlice_x64BytesAt mid.1 cb.bytes mid.2 patchOffU.toNat off bs (by omega) (by omega) hcurLeOff hlim hs)
    · have hkEq : k = cb.fixups.size := by omega
      rw [finalizeX64CodeBuf_fst_eq]; simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      let res := pass2BMid cb targetOffs pcTableTargetId cb.fixups.size
      have hfinInv : Pass2BInv cb targetOffs cb.fixups.size res := by
        unfold res pass2BMid
        exact (foldRange_mono_with_inv
          (P := Pass2BInv cb targetOffs) (R := fun s₁ s₂ => CodeBuf.IsPrefix s₁.1 s₂.1)
          (fun _ => CodeBuf.IsPrefix.refl _) (fun h1 h2 => h1.trans h2)
          (⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩ : Pass2BInv cb targetOffs 0 _)
          (fun j s hj hsj => pass2B_step_inv hwf targetOffs _ _ hflags hj hsj)).1
      have hcurLeOff : res.2 ≤ off := by
        rw [hfinInv.1]; split
        · exact Nat.zero_le _
        · exact hkLt (cb.fixups.size - 1) (by omega)
      have hfinOffEq : res.1.size + (off - res.2) = x64RemapOff cb targetOffs off := by
        rw [hremEq, hkEq, hfinInv.2.2.2]; have := hfinInv.2.2.1; omega
      rw [← hfinOffEq]
      exact appendByteSlice_x64BytesAt res.1 cb.bytes res.2 cb.bytes.size off bs hfinInv.2.1 (Nat.le_refl _) hcurLeOff hs.1 hs

/-- Unified relaxed-`JMP` ownership: EITHER 2-byte `JMP rel8` (with proved `disp ∈ [-128, 127]`)
    OR 5-byte `JMP rel32`, with exact fallthrough `fallOff`. -/
def X64RelaxedJmpAt (code : ByteArray) (srcOff fallOff tgtOff : Nat) : Prop :=
  (fallOff = srcOff + 2 ∧
    -128 ≤ (tgtOff : Int) - (fallOff : Int) ∧ (tgtOff : Int) - (fallOff : Int) ≤ 127 ∧
    X64BytesAt code srcOff ((Trjitt.Emit.X64Encoder.jmpRel8 (Int8.ofInt ((tgtOff : Int) - (fallOff : Int)))).map byteToU8)) ∨
  (fallOff = srcOff + 5 ∧
    X64BytesAt code srcOff ((Trjitt.Emit.X64Encoder.jmpRel32 (Int32.ofInt ((tgtOff : Int) - (fallOff : Int)))).map byteToU8))

/-- Unified relaxed-`Jcc` ownership: EITHER 2-byte `Jcc rel8` (with proved `disp ∈ [-128, 127]`)
    OR 6-byte `Jcc rel32`, with exact fallthrough `fallOff`. -/
def X64RelaxedJccAt (code : ByteArray) (cc : X64Cond) (srcOff fallOff tgtOff : Nat) : Prop :=
  (fallOff = srcOff + 2 ∧
    -128 ≤ (tgtOff : Int) - (fallOff : Int) ∧ (tgtOff : Int) - (fallOff : Int) ≤ 127 ∧
    X64BytesAt code srcOff ((Trjitt.Emit.X64Encoder.jccRel8 cc (Int8.ofInt ((tgtOff : Int) - (fallOff : Int)))).map byteToU8)) ∨
  (fallOff = srcOff + 6 ∧
    X64BytesAt code srcOff ((Trjitt.Emit.X64Encoder.jccRel32 cc (Int32.ofInt ((tgtOff : Int) - (fallOff : Int)))).map byteToU8))

private theorem byteToU8_ofNat_u8_eq (b : UInt8) : byteToU8 (BitVec.ofNat 8 b.toNat) = b := by
  unfold byteToU8; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 b.toNat).toNat = b.toNat
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt b.toBitVec.isLt

private theorem byteToU8_int8 (d : Int8) : byteToU8 d.toBitVec = d.toUInt8 := rfl

private theorem le32i_map_byteToU8_eq (d : Int32) :
    (Trjitt.Emit.X64Encoder.le32i d).map byteToU8 = CodeBuf.i32LEBytes d := by
  unfold Trjitt.Emit.X64Encoder.le32i Trjitt.Emit.X64Encoder.le32 CodeBuf.i32LEBytes CodeBuf.u32LEBytes
  simp only [List.map_cons, List.map_nil]
  have hb : ∀ k : Nat, k < 32 → byteToU8 (BitVec.ofNat 8 (d.toUInt32.toNat >>> k)) =
      (d.toUInt32 >>> k.toUInt32).toUInt8 := by
    intro k hk; unfold byteToU8; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 8 (d.toUInt32.toNat >>> k)).toNat = (d.toUInt32 >>> k.toUInt32).toUInt8.toNat
    simp only [BitVec.toNat_ofNat, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
               toUInt32_toNat_exact (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk]
  have h0 : byteToU8 (BitVec.ofNat 8 d.toUInt32.toNat) = d.toUInt32.toUInt8 := by
    simpa using hb 0 (by omega)
  rw [h0, hb 8 (by omega), hb 16 (by omega), hb 24 (by omega)]; rfl

private theorem x64Cond_opc_sub_16 (cc : X64Cond) :
    byteToU8 (BitVec.ofNat 8 (0x80 + cc.code)) - (0x10 : UInt8) =
      byteToU8 (BitVec.ofNat 8 (0x70 + cc.code)) := by cases cc <;> rfl

private theorem x64BytesAt_push2 (out : ByteArray) (b0 b1 : UInt8) :
    X64BytesAt ((out.push b0).push b1) out.size [b0, b1] := by
  simpa [CodeBuf.pushBytes] using CodeBuf.sliceAt_pushBytes out [b0, b1]

private theorem x64BytesAt_push4_u32 (out : ByteArray) (u : UInt32) :
    X64BytesAt ((((out.push u.toUInt8).push (u >>> 8).toUInt8).push (u >>> 16).toUInt8).push (u >>> 24).toUInt8)
      out.size (CodeBuf.u32LEBytes u) := by
  simpa [CodeBuf.pushBytes, CodeBuf.u32LEBytes] using CodeBuf.sliceAt_pushBytes out (CodeBuf.u32LEBytes u)

private theorem x64Cutoff_at_fixup_span {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb)
    {k : Nat} (hk : k < cb.fixups.size) :
    x64Cutoff cb (x64FixupSpanStart cb.fixups[k]!) = k ∧
    x64Cutoff cb (cb.fixups[k]!.1.toNat + 4) = k + 1 := by
  have hle := x64FixupSpanStart_le cb.fixups[k]!
  refine ⟨x64Cutoff_eq_of_spec hwf _ k (by omega) (fun j hj => hwf.ordered_lt hj hk)
            (fun j hlo hhi => by
              by_cases hjk : j = k
              · subst hjk; omega
              · have := hwf.end_strict_mono (i := k) (j := j) (by omega) hhi; omega),
          x64Cutoff_eq_of_spec hwf _ (k + 1) (by omega)
            (fun j hj => by
              by_cases hjk : j = k
              · subst hjk; exact Nat.le_refl _
              · have := hwf.end_strict_mono (i := j) (j := k) (by omega) hk; omega)
            (fun j hlo hhi => hwf.end_strict_mono (i := k) (j := j) (by omega) hhi)⟩

/-- **Production `finalizeX64CodeBuf` Relaxable `JMP` Theorem (`finalizeX64CodeBuf_relaxJmp_x64BytesAt`):**
    Yields `X64RelaxedJmpAt` (EITHER 2-byte `0xEB disp8` with `disp8 ∈ [-128, 127]` OR
    5-byte `0xE9 disp32`) at `x64RemapOff (patchOff - 1)` falling through to `x64RemapOff (patchOff + 4)`! -/
theorem finalizeX64CodeBuf_relaxJmp_x64BytesAt {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId : UInt32} {k : Nat} {patchOff tgtId : UInt32}
    (hwf : X64RelaxFixupsWf cb) (hk : k < cb.fixups.size)
    (hfix : cb.fixups[k]! = (patchOff, tgtId, X64Emit.fixupKindJmpRelax))
    (hopc : cb.bytes.get! (patchOff.toNat - 1) = 0xE9)
    (htgt : tgtId.toNat < targetOffs.size)
    (htgtValid : ValidX64TargetOff cb targetOffs[tgtId.toNat]!.toNat) :
    X64RelaxedJmpAt (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1
      (x64RemapOff cb targetOffs (patchOff.toNat - 1))
      (x64RemapOff cb targetOffs (patchOff.toNat + 4))
      (x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat) := by
  have hb := hwf.inBounds k hk; rw [← getElem!_pos _ k hk, hfix] at hb
  dsimp only at hb
  have hb1 : 1 ≤ patchOff.toNat := hb.2.1 rfl
  have ⟨hcutOpc, hcutEnd⟩ := x64Cutoff_at_fixup_span hwf hk
  have hspanEq : x64FixupSpanStart cb.fixups[k]! = patchOff.toNat - 1 := by
    unfold x64FixupSpanStart; rw [hfix]; rfl
  rw [hspanEq] at hcutOpc; rw [hfix] at hcutEnd
  have hremOpc : x64RemapOff cb targetOffs (patchOff.toNat - 1) =
      (patchOff.toNat - 1) - x64SavedBefore cb targetOffs k := by
    unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutOpc]
  have hremEnd : x64RemapOff cb targetOffs (patchOff.toNat + 4) =
      (patchOff.toNat + 4) - x64SavedBefore cb targetOffs (k + 1) := by
    unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutEnd]
  have hsavLeOpc : x64SavedBefore cb targetOffs k ≤ patchOff.toNat - 1 := by
    rw [← hcutOpc, ← x64SavedUpTo_eq_savedBefore hwf]; exact x64SavedUpTo_le_self hwf targetOffs _
  have hopcSlice : X64BytesAt cb.bytes (patchOff.toNat - 1) [0xE9] :=
    (x64BytesAt_singleton ..).mpr ⟨by omega, hopc⟩
  cases hemp : (pass2ARun cb targetOffs).2.1.isEmpty with
  | true =>
    right
    have ⟨hEq, hremAll⟩ := finalizeX64CodeBuf_of_empty_ckpts (pcTableTargetId := pcTableTargetId) hwf hemp
    rw [hEq, hremAll, hremAll, hremAll]
    refine ⟨by omega, ?_⟩
    have hopcOnly : X64BytesAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) (patchOff.toNat - 1) [0xE9] := by
      refine applyX64Rel32Fixups_sliceAt_disjoint cb targetOffs pcTableTargetId _ [0xE9] hopcSlice fun f hf => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have hi' : i < cb.fixups.size := by simpa using hi
      have hgi : cb.fixups.toList[i] = cb.fixups[i]! := by rw [Array.getElem_toList, getElem!_pos _ i hi']
      rw [hgi]
      by_cases hik : i < k
      · have ho := hwf.ordered_lt hik hk; rw [hspanEq] at ho; exact Or.inr ho
      · by_cases heq : i = k
        · subst heq; rw [hfix]; exact Or.inl (by simp; omega)
        · have ho := hwf.ordered_lt (i := k) (j := i) (by omega) hi'; rw [hfix] at ho; dsimp only at ho
          have := x64FixupSpanStart_le cb.fixups[i]!; exact Or.inl (by simp; omega)
    have hmem : (patchOff, tgtId, X64Emit.fixupKindJmpRelax) ∈ cb.fixups.toList := by
      rw [← hfix, getElem!_pos _ k hk]; exact Array.getElem_mem_toList hk
    have hhit := applyX64Rel32Fixups_sliceAt_hit (targetOffs := targetOffs)
      (pcTableTargetId := pcTableTargetId) hwf.toCodeBufFixupsWf hmem
    simp only [x64Rel32Disp, htgt, show (X64Emit.fixupKindJmpRelax == X64Emit.fixupKindPcTableEntry) = false by decide,
               ↓reduceIte, Bool.false_eq_true] at hhit
    have henc : ∀ d, (Trjitt.Emit.X64Encoder.jmpRel32 d).map byteToU8 = [0xE9] ++ CodeBuf.i32LEBytes d := fun d => by
      simp [Trjitt.Emit.X64Encoder.jmpRel32, le32i_map_byteToU8_eq, byteToU8]
    rw [henc, x64BytesAt_append_iff]
    exact ⟨hopcOnly, by simpa [show patchOff.toNat - 1 + 1 = patchOff.toNat by omega] using hhit⟩
  | false =>
    have ⟨_, hflags, _, _, _⟩ := pass2A_inv hwf targetOffs
    let mid := pass2BMid cb targetOffs pcTableTargetId k
    have ⟨hmidInv, hpreTotal⟩ := finalizeX64CodeBuf_pass2B_at (pcTableTargetId := pcTableTargetId) hwf hk hemp
    change Pass2BInv cb targetOffs k mid at hmidInv
    have hcurOpc : mid.2 ≤ patchOff.toNat - 1 := by
      rw [hmidInv.1]; split
      · exact Nat.zero_le _
      · have ho := hwf.ordered_lt (i := k - 1) (j := k) (by omega) hk; rwa [hspanEq] at ho
    have ⟨htgtNewLt, htgtNewEq⟩ := newTargets_get!_eq hwf targetOffs htgt htgtValid.1
    by_cases hsh : x64FixupShrinks targetOffs cb.fixups[k]! = true
    · left
      have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k + 3 := by
        rw [x64SavedBefore_succ]; unfold x64FixupSaved; rw [hsh, hfix]; rfl
      have hfall2 : x64RemapOff cb targetOffs (patchOff.toNat + 4) =
          x64RemapOff cb targetOffs (patchOff.toNat - 1) + 2 := by rw [hremEnd, hremOpc, hsavStep]; omega
      have hdelta : -128 ≤ (targetOffs[tgtId.toNat]!.toNat : Int) - ((patchOff.toNat + 4 : Nat) : Int) ∧
          (targetOffs[tgtId.toNat]!.toNat : Int) - ((patchOff.toNat + 4 : Nat) : Int) ≤ 127 := by
        unfold x64FixupShrinks at hsh; rw [hfix] at hsh
        simpa [htgt] using hsh
      have hcontr := x64RemapOff_rel8_contraction hwf targetOffs hk htgtValid
        (by rw [hfix]; exact hdelta.1) (by rw [hfix]; exact hdelta.2)
      rw [hfix] at hcontr
      refine ⟨hfall2, hcontr.1, hcontr.2, ?_⟩
      apply x64BytesAt_mono hpreTotal
      dsimp only [pass2BStep]; rw [hflags k hk, hsh, hfix]
      simp only [htgtNewLt, ↓reduceIte, beq_self_eq_true]
      have hszOut : (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 (patchOff.toNat - 1)).size =
          x64RemapOff cb targetOffs (patchOff.toNat - 1) := by
        rw [appendByteSlice_size mid.1 cb.bytes mid.2 (patchOff.toNat - 1) hcurOpc (by omega),
            hmidInv.2.2.2, hremOpc]; have := hmidInv.2.2.1; omega
      have hdispEq : ((pass2BNewTargets cb targetOffs)[tgtId.toNat]!.toNat : Int) -
          (((X64Emit.appendByteSlice mid.1 cb.bytes mid.2 (patchOff.toNat - 1)).size + 2 : Nat) : Int) =
          (x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat : Int) -
          (x64RemapOff cb targetOffs (patchOff.toNat + 4) : Int) := by rw [htgtNewEq, hszOut, ← hfall2]
      have henc : ∀ d, (Trjitt.Emit.X64Encoder.jmpRel8 d).map byteToU8 = [0xEB, d.toUInt8] := fun d => by
        simp [Trjitt.Emit.X64Encoder.jmpRel8, byteToU8]
      rw [hdispEq, henc, ← hszOut]; exact x64BytesAt_push2 _ _ _
    · right
      have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k := by
        rw [x64SavedBefore_succ]; unfold x64FixupSaved
        simp only [hsh, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hfall5 : x64RemapOff cb targetOffs (patchOff.toNat + 4) =
          x64RemapOff cb targetOffs (patchOff.toNat - 1) + 5 := by rw [hremEnd, hremOpc, hsavStep]; omega
      refine ⟨hfall5, ?_⟩
      apply x64BytesAt_mono hpreTotal
      dsimp only [pass2BStep]; rw [hflags k hk, hfix]; rw [hfix] at hsh
      simp only [hsh, Bool.false_eq_true, ↓reduceIte, htgtNewLt,
                 show (X64Emit.fixupKindJmpRelax == X64Emit.fixupKindPcTableEntry) = false by decide]
      have hszPre : (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat).size =
          x64RemapOff cb targetOffs (patchOff.toNat - 1) + 1 := by
        rw [appendByteSlice_size mid.1 cb.bytes mid.2 patchOff.toNat (by omega) (by omega),
            hmidInv.2.2.2, hremOpc]; have := hmidInv.2.2.1; omega
      have hopcInPre : X64BytesAt (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat)
          (x64RemapOff cb targetOffs (patchOff.toNat - 1)) [0xE9] := by
        have hpos : mid.1.size + ((patchOff.toNat - 1) - mid.2) =
            x64RemapOff cb targetOffs (patchOff.toNat - 1) := by
          rw [hmidInv.2.2.2, hremOpc]; have := hmidInv.2.2.1; omega
        rw [← hpos]
        exact appendByteSlice_x64BytesAt mid.1 cb.bytes mid.2 patchOff.toNat (patchOff.toNat - 1) [0xE9]
          (by omega) (by omega) hcurOpc (by simp; omega) hopcSlice
      have hdispEq : ((pass2BNewTargets cb targetOffs)[tgtId.toNat]!.toNat : Int) -
          (((X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat).size + 4 : Nat) : Int) =
          (x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat : Int) -
          (x64RemapOff cb targetOffs (patchOff.toNat + 4) : Int) := by rw [htgtNewEq, hszPre, hfall5]
      have henc : ∀ d, (Trjitt.Emit.X64Encoder.jmpRel32 d).map byteToU8 = [0xE9] ++ CodeBuf.i32LEBytes d := fun d => by
        simp [Trjitt.Emit.X64Encoder.jmpRel32, le32i_map_byteToU8_eq, byteToU8]
      rw [hdispEq, henc, x64BytesAt_append_iff]
      refine ⟨x64BytesAt_mono
        ((((CodeBuf.isPrefix_push _ _).trans (CodeBuf.isPrefix_push _ _)).trans
          (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)) hopcInPre, ?_⟩
      rw [List.length_singleton, ← hszPre]
      exact x64BytesAt_push4_u32 _ _

/-- **Production `finalizeX64CodeBuf` Relaxable `Jcc` Theorem (`finalizeX64CodeBuf_relaxJcc_x64BytesAt`):**
    Yields `X64RelaxedJccAt` (EITHER 2-byte `(0x70+cc) disp8` with `disp8 ∈ [-128, 127]` OR
    6-byte `0x0F (0x80+cc) disp32`) at `x64RemapOff (patchOff - 2)` falling through to
    `x64RemapOff (patchOff + 4)`! -/
theorem finalizeX64CodeBuf_relaxJcc_x64BytesAt {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId : UInt32} {k : Nat} {cc : X64Cond} {patchOff tgtId : UInt32}
    (hwf : X64RelaxFixupsWf cb) (hk : k < cb.fixups.size)
    (hfix : cb.fixups[k]! = (patchOff, tgtId, X64Emit.fixupKindJccRelax))
    (hopc0 : cb.bytes.get! (patchOff.toNat - 2) = 0x0F)
    (hopc1 : cb.bytes.get! (patchOff.toNat - 1) = byteToU8 (BitVec.ofNat 8 (0x80 + cc.code)))
    (htgt : tgtId.toNat < targetOffs.size)
    (htgtValid : ValidX64TargetOff cb targetOffs[tgtId.toNat]!.toNat) :
    X64RelaxedJccAt (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1 cc
      (x64RemapOff cb targetOffs (patchOff.toNat - 2))
      (x64RemapOff cb targetOffs (patchOff.toNat + 4))
      (x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat) := by
  have hb := hwf.inBounds k hk; rw [← getElem!_pos _ k hk, hfix] at hb
  dsimp only at hb
  have hb2 : 2 ≤ patchOff.toNat := hb.2.2 rfl
  have hne2 : (X64Emit.fixupKindJccRelax == X64Emit.fixupKindJmpRelax) = false := by decide
  have ⟨hcutOpc, hcutEnd⟩ := x64Cutoff_at_fixup_span hwf hk
  have hspanEq : x64FixupSpanStart cb.fixups[k]! = patchOff.toNat - 2 := by
    unfold x64FixupSpanStart; rw [hfix, hne2]; rfl
  rw [hspanEq] at hcutOpc; rw [hfix] at hcutEnd
  have hremOpc : x64RemapOff cb targetOffs (patchOff.toNat - 2) =
      (patchOff.toNat - 2) - x64SavedBefore cb targetOffs k := by
    unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutOpc]
  have hremEnd : x64RemapOff cb targetOffs (patchOff.toNat + 4) =
      (patchOff.toNat + 4) - x64SavedBefore cb targetOffs (k + 1) := by
    unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutEnd]
  have hsavLeOpc : x64SavedBefore cb targetOffs k ≤ patchOff.toNat - 2 := by
    rw [← hcutOpc, ← x64SavedUpTo_eq_savedBefore hwf]; exact x64SavedUpTo_le_self hwf targetOffs _
  have hopcSlice : X64BytesAt cb.bytes (patchOff.toNat - 2) [0x0F, byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))] := by
    rw [x64BytesAt_cons_iff, x64BytesAt_singleton]
    exact ⟨⟨by omega, hopc0⟩, ⟨by omega, by simpa [show patchOff.toNat - 2 + 1 = patchOff.toNat - 1 by omega] using hopc1⟩⟩
  cases hemp : (pass2ARun cb targetOffs).2.1.isEmpty with
  | true =>
    right
    have ⟨hEq, hremAll⟩ := finalizeX64CodeBuf_of_empty_ckpts (pcTableTargetId := pcTableTargetId) hwf hemp
    rw [hEq, hremAll, hremAll, hremAll]
    refine ⟨by omega, ?_⟩
    have hopcOnly : X64BytesAt (X64Emit.applyX64Rel32Fixups cb targetOffs pcTableTargetId) (patchOff.toNat - 2)
        [0x0F, byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))] := by
      refine applyX64Rel32Fixups_sliceAt_disjoint cb targetOffs pcTableTargetId _ _ hopcSlice fun f hf => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have hi' : i < cb.fixups.size := by simpa using hi
      have hgi : cb.fixups.toList[i] = cb.fixups[i]! := by rw [Array.getElem_toList, getElem!_pos _ i hi']
      rw [hgi]
      by_cases hik : i < k
      · have ho := hwf.ordered_lt hik hk; rw [hspanEq] at ho; exact Or.inr ho
      · by_cases heq : i = k
        · subst heq; rw [hfix]; exact Or.inl (by simp; omega)
        · have ho := hwf.ordered_lt (i := k) (j := i) (by omega) hi'; rw [hfix] at ho; dsimp only at ho
          have := x64FixupSpanStart_le cb.fixups[i]!; exact Or.inl (by simp; omega)
    have hmem : (patchOff, tgtId, X64Emit.fixupKindJccRelax) ∈ cb.fixups.toList := by
      rw [← hfix, getElem!_pos _ k hk]; exact Array.getElem_mem_toList hk
    have hhit := applyX64Rel32Fixups_sliceAt_hit (targetOffs := targetOffs)
      (pcTableTargetId := pcTableTargetId) hwf.toCodeBufFixupsWf hmem
    simp only [x64Rel32Disp, htgt, show (X64Emit.fixupKindJccRelax == X64Emit.fixupKindPcTableEntry) = false by decide,
               ↓reduceIte, Bool.false_eq_true] at hhit
    have henc : ∀ d, (Trjitt.Emit.X64Encoder.jccRel32 cc d).map byteToU8 =
        [0x0F, byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))] ++ CodeBuf.i32LEBytes d := fun d => by
      simp [Trjitt.Emit.X64Encoder.jccRel32, le32i_map_byteToU8_eq, byteToU8]
    rw [henc, x64BytesAt_append_iff]
    exact ⟨hopcOnly, by simpa [show patchOff.toNat - 2 + 2 = patchOff.toNat by omega] using hhit⟩
  | false =>
    have ⟨_, hflags, _, _, _⟩ := pass2A_inv hwf targetOffs
    let mid := pass2BMid cb targetOffs pcTableTargetId k
    have ⟨hmidInv, hpreTotal⟩ := finalizeX64CodeBuf_pass2B_at (pcTableTargetId := pcTableTargetId) hwf hk hemp
    change Pass2BInv cb targetOffs k mid at hmidInv
    have hcurOpc : mid.2 ≤ patchOff.toNat - 2 := by
      rw [hmidInv.1]; split
      · exact Nat.zero_le _
      · have ho := hwf.ordered_lt (i := k - 1) (j := k) (by omega) hk; rwa [hspanEq] at ho
    have ⟨htgtNewLt, htgtNewEq⟩ := newTargets_get!_eq hwf targetOffs htgt htgtValid.1
    by_cases hsh : x64FixupShrinks targetOffs cb.fixups[k]! = true
    · left
      have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k + 4 := by
        rw [x64SavedBefore_succ]; unfold x64FixupSaved; rw [hsh, hfix]; rfl
      have hfall2 : x64RemapOff cb targetOffs (patchOff.toNat + 4) =
          x64RemapOff cb targetOffs (patchOff.toNat - 2) + 2 := by rw [hremEnd, hremOpc, hsavStep]; omega
      have hdelta : -128 ≤ (targetOffs[tgtId.toNat]!.toNat : Int) - ((patchOff.toNat + 4 : Nat) : Int) ∧
          (targetOffs[tgtId.toNat]!.toNat : Int) - ((patchOff.toNat + 4 : Nat) : Int) ≤ 127 := by
        unfold x64FixupShrinks at hsh; rw [hfix] at hsh
        simpa [hne2, htgt] using hsh
      have hcontr := x64RemapOff_rel8_contraction hwf targetOffs hk htgtValid
        (by rw [hfix]; exact hdelta.1) (by rw [hfix]; exact hdelta.2)
      rw [hfix] at hcontr
      refine ⟨hfall2, hcontr.1, hcontr.2, ?_⟩
      apply x64BytesAt_mono hpreTotal
      dsimp only [pass2BStep]; rw [hflags k hk, hsh, hfix]
      simp only [htgtNewLt, hne2, Bool.false_eq_true, ↓reduceIte, hopc1, x64Cond_opc_sub_16]
      have hszOut : (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 (patchOff.toNat - 2)).size =
          x64RemapOff cb targetOffs (patchOff.toNat - 2) := by
        rw [appendByteSlice_size mid.1 cb.bytes mid.2 (patchOff.toNat - 2) hcurOpc (by omega),
            hmidInv.2.2.2, hremOpc]; have := hmidInv.2.2.1; omega
      have hdispEq : ((pass2BNewTargets cb targetOffs)[tgtId.toNat]!.toNat : Int) -
          (((X64Emit.appendByteSlice mid.1 cb.bytes mid.2 (patchOff.toNat - 2)).size + 2 : Nat) : Int) =
          (x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat : Int) -
          (x64RemapOff cb targetOffs (patchOff.toNat + 4) : Int) := by rw [htgtNewEq, hszOut, ← hfall2]
      have henc : ∀ d, (Trjitt.Emit.X64Encoder.jccRel8 cc d).map byteToU8 =
          [byteToU8 (BitVec.ofNat 8 (0x70 + cc.code)), d.toUInt8] := fun d => by
        simp [Trjitt.Emit.X64Encoder.jccRel8, byteToU8_int8]
      rw [hdispEq, henc, ← hszOut]; exact x64BytesAt_push2 _ _ _
    · right
      have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k := by
        rw [x64SavedBefore_succ]; unfold x64FixupSaved
        simp only [hsh, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hfall6 : x64RemapOff cb targetOffs (patchOff.toNat + 4) =
          x64RemapOff cb targetOffs (patchOff.toNat - 2) + 6 := by rw [hremEnd, hremOpc, hsavStep]; omega
      refine ⟨hfall6, ?_⟩
      apply x64BytesAt_mono hpreTotal
      dsimp only [pass2BStep]; rw [hflags k hk, hfix]; rw [hfix] at hsh
      simp only [hsh, Bool.false_eq_true, ↓reduceIte, htgtNewLt,
                 show (X64Emit.fixupKindJccRelax == X64Emit.fixupKindPcTableEntry) = false by decide]
      have hszPre : (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat).size =
          x64RemapOff cb targetOffs (patchOff.toNat - 2) + 2 := by
        rw [appendByteSlice_size mid.1 cb.bytes mid.2 patchOff.toNat (by omega) (by omega),
            hmidInv.2.2.2, hremOpc]; have := hmidInv.2.2.1; omega
      have hopcInPre : X64BytesAt (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat)
          (x64RemapOff cb targetOffs (patchOff.toNat - 2))
          [0x0F, byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))] := by
        have hpos : mid.1.size + ((patchOff.toNat - 2) - mid.2) =
            x64RemapOff cb targetOffs (patchOff.toNat - 2) := by
          rw [hmidInv.2.2.2, hremOpc]; have := hmidInv.2.2.1; omega
        rw [← hpos]
        exact appendByteSlice_x64BytesAt mid.1 cb.bytes mid.2 patchOff.toNat (patchOff.toNat - 2) _
          (by omega) (by omega) hcurOpc (by simp; omega) hopcSlice
      have hdispEq : ((pass2BNewTargets cb targetOffs)[tgtId.toNat]!.toNat : Int) -
          (((X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat).size + 4 : Nat) : Int) =
          (x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat : Int) -
          (x64RemapOff cb targetOffs (patchOff.toNat + 4) : Int) := by rw [htgtNewEq, hszPre, hfall6]
      have henc : ∀ d, (Trjitt.Emit.X64Encoder.jccRel32 cc d).map byteToU8 =
          [0x0F, byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))] ++ CodeBuf.i32LEBytes d := fun d => by
        simp [Trjitt.Emit.X64Encoder.jccRel32, le32i_map_byteToU8_eq, byteToU8]
      rw [hdispEq, henc, x64BytesAt_append_iff]
      refine ⟨x64BytesAt_mono
        ((((CodeBuf.isPrefix_push _ _).trans (CodeBuf.isPrefix_push _ _)).trans
          (CodeBuf.isPrefix_push _ _)).trans (CodeBuf.isPrefix_push _ _)) hopcInPre, ?_⟩
      rw [List.length_cons, List.length_cons, List.length_nil, ← hszPre]
      exact x64BytesAt_push4_u32 _ _

/-- **Production `finalizeX64CodeBuf` Fixed-`rel32` Theorem (`finalizeX64CodeBuf_fixedRel32_x64BytesAt`):**
    Covers `CALL rel32`, `LEA [rip + disp32]`, and non-relaxable `JMP`/`Jcc rel32`! -/
theorem finalizeX64CodeBuf_fixedRel32_x64BytesAt {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId : UInt32} {k : Nat} {patchOff tgtId : UInt32} {kind : UInt8}
    {opcBytes : List UInt8}
    (hwf : X64RelaxFixupsWf cb) (hk : k < cb.fixups.size)
    (hfix : cb.fixups[k]! = (patchOff, tgtId, kind))
    (hnoJmp : kind ≠ X64Emit.fixupKindJmpRelax) (hnoJcc : kind ≠ X64Emit.fixupKindJccRelax)
    (hnoPct : kind ≠ X64Emit.fixupKindPcTableEntry)
    (hopcLen : opcBytes.length ≤ patchOff.toNat)
    (hopcSlice : X64BytesAt cb.bytes (patchOff.toNat - opcBytes.length) opcBytes)
    (hopcDisj : ∀ i, i < cb.fixups.size →
      cb.fixups[i]!.1.toNat + 4 ≤ patchOff.toNat - opcBytes.length ∨
      patchOff.toNat ≤ x64FixupSpanStart cb.fixups[i]!)
    (htgt : tgtId.toNat < targetOffs.size)
    (htgtBound : targetOffs[tgtId.toNat]!.toNat ≤ cb.bytes.size) :
    let srcOff := x64RemapOff cb targetOffs (patchOff.toNat - opcBytes.length)
    let fallOff := x64RemapOff cb targetOffs (patchOff.toNat + 4)
    let tgtNew := x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat
    fallOff = srcOff + opcBytes.length + 4 ∧
    X64BytesAt (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1 srcOff
      (opcBytes ++ CodeBuf.i32LEBytes (Int32.ofInt ((tgtNew : Int) - (fallOff : Int)))) := by
  have hb := hwf.inBounds k hk; rw [← getElem!_pos _ k hk, hfix] at hb
  dsimp only at hb
  have hne2 : (kind == X64Emit.fixupKindJmpRelax) = false := beq_eq_false_iff_ne.mpr hnoJmp
  have hne3 : (kind == X64Emit.fixupKindJccRelax) = false := beq_eq_false_iff_ne.mpr hnoJcc
  have hne4 : (kind == X64Emit.fixupKindPcTableEntry) = false := beq_eq_false_iff_ne.mpr hnoPct
  have hshFalse : x64FixupShrinks targetOffs cb.fixups[k]! = false := by
    unfold x64FixupShrinks; rw [hfix]; dsimp only
    simp only [hne2, hne3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hspanEq : x64FixupSpanStart cb.fixups[k]! = patchOff.toNat := by
    unfold x64FixupSpanStart; rw [hfix]; dsimp only
    simp only [hne2, hne3, Bool.false_eq_true, ↓reduceIte]
  have ⟨hcutPo, hcutEnd⟩ := x64Cutoff_at_fixup_span hwf hk
  rw [hspanEq] at hcutPo; rw [hfix] at hcutEnd
  have hadd : patchOff.toNat - opcBytes.length + opcBytes.length = patchOff.toNat := by omega
  have hpoShift : x64RemapOff cb targetOffs patchOff.toNat =
      x64RemapOff cb targetOffs (patchOff.toNat - opcBytes.length) + opcBytes.length := by
    have h := x64RemapOff_pure_span_add hwf targetOffs (off := patchOff.toNat - opcBytes.length) (len := opcBytes.length)
      (fun i hi => by rw [hadd]; exact hopcDisj i hi)
    rwa [hadd] at h
  have hfallEq : x64RemapOff cb targetOffs (patchOff.toNat + 4) =
      x64RemapOff cb targetOffs (patchOff.toNat - opcBytes.length) + opcBytes.length + 4 := by
    have hsavStep : x64SavedBefore cb targetOffs (k + 1) = x64SavedBefore cb targetOffs k := by
      unfold x64SavedBefore; rw [foldRange_succ]
      simp only [x64FixupSaved, hshFalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have h1 : x64RemapOff cb targetOffs patchOff.toNat = patchOff.toNat - x64SavedBefore cb targetOffs k := by
      unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutPo]
    have h2 : x64RemapOff cb targetOffs (patchOff.toNat + 4) = (patchOff.toNat + 4) - x64SavedBefore cb targetOffs k := by
      unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutEnd, hsavStep]
    have hle : x64SavedBefore cb targetOffs k ≤ patchOff.toNat := by
      rw [← hcutPo, ← x64SavedUpTo_eq_savedBefore hwf]; exact x64SavedUpTo_le_self hwf targetOffs _
    omega
  refine ⟨hfallEq, ?_⟩
  rw [x64BytesAt_append_iff]
  refine ⟨finalizeX64CodeBuf_pure_x64BytesAt hwf hopcSlice (fun i hi => by rw [hadd]; exact hopcDisj i hi), ?_⟩
  rw [← hpoShift]
  cases hemp : (pass2ARun cb targetOffs).2.1.isEmpty with
  | true =>
    have ⟨hEq, hremAll⟩ := finalizeX64CodeBuf_of_empty_ckpts (pcTableTargetId := pcTableTargetId) hwf hemp
    rw [hEq, hremAll, hremAll, hremAll]
    have hmem : (patchOff, tgtId, kind) ∈ cb.fixups.toList := by
      rw [← hfix, getElem!_pos _ k hk]; exact Array.getElem_mem_toList hk
    have hhit := applyX64Rel32Fixups_sliceAt_hit (targetOffs := targetOffs)
      (pcTableTargetId := pcTableTargetId) hwf.toCodeBufFixupsWf hmem
    simpa [x64Rel32Disp, htgt, hne4] using hhit
  | false =>
    have ⟨_, hflags, _, _, _⟩ := pass2A_inv hwf targetOffs
    let mid := pass2BMid cb targetOffs pcTableTargetId k
    have ⟨hmidInv, hpreTotal⟩ := finalizeX64CodeBuf_pass2B_at (pcTableTargetId := pcTableTargetId) hwf hk hemp
    change Pass2BInv cb targetOffs k mid at hmidInv
    apply x64BytesAt_mono hpreTotal
    dsimp only [pass2BStep]; rw [hflags k hk, hshFalse, hfix]
    have ⟨htgtNewLt, htgtNewEq⟩ := newTargets_get!_eq hwf targetOffs htgt htgtBound
    simp only [Bool.false_eq_true, ↓reduceIte, htgtNewLt, hne4]
    have hcurPo : mid.2 ≤ patchOff.toNat := by
      rw [hmidInv.1]; split
      · exact Nat.zero_le _
      · have ho := hwf.ordered_lt (i := k - 1) (j := k) (by omega) hk; rwa [hspanEq] at ho
    have hszPre : (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat).size =
        x64RemapOff cb targetOffs patchOff.toNat := by
      rw [appendByteSlice_size mid.1 cb.bytes mid.2 patchOff.toNat hcurPo (by omega), hmidInv.2.2.2]
      unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutPo]; have := hmidInv.2.2.1; omega
    have hdispEq : ((pass2BNewTargets cb targetOffs)[tgtId.toNat]!.toNat : Int) -
        (((X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat).size + 4 : Nat) : Int) =
        (x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat : Int) -
        (x64RemapOff cb targetOffs (patchOff.toNat + 4) : Int) := by rw [htgtNewEq, hszPre, hfallEq, hpoShift]
    rw [hdispEq, ← hszPre]; exact x64BytesAt_push4_u32 _ _

/-- **Production `finalizeX64CodeBuf` `.pc_table` Entry Theorem (`finalizeX64CodeBuf_pcTable_x64BytesAt`).** -/
theorem finalizeX64CodeBuf_pcTable_x64BytesAt {cb : CodeBuf} {targetOffs : Array UInt32}
    {pcTableTargetId : UInt32} {k : Nat} {patchOff tgtId : UInt32}
    (hwf : X64RelaxFixupsWf cb) (hk : k < cb.fixups.size)
    (hfix : cb.fixups[k]! = (patchOff, tgtId, X64Emit.fixupKindPcTableEntry))
    (htgt : tgtId.toNat < targetOffs.size) (htgtBound : targetOffs[tgtId.toNat]!.toNat ≤ cb.bytes.size)
    (hpct : pcTableTargetId.toNat < targetOffs.size) (hpctBound : targetOffs[pcTableTargetId.toNat]!.toNat ≤ cb.bytes.size) :
    let tgtNew := x64RemapOff cb targetOffs targetOffs[tgtId.toNat]!.toNat
    let pctNew := x64RemapOff cb targetOffs targetOffs[pcTableTargetId.toNat]!.toNat
    X64BytesAt (X64Emit.finalizeX64CodeBuf cb targetOffs pcTableTargetId).1
      (x64RemapOff cb targetOffs patchOff.toNat)
      (CodeBuf.i32LEBytes (Int32.ofInt ((tgtNew : Int) - (pctNew : Int)))) := by
  have hb := hwf.inBounds k hk; rw [← getElem!_pos _ k hk, hfix] at hb
  dsimp only at hb
  have hshFalse : x64FixupShrinks targetOffs cb.fixups[k]! = false := by
    unfold x64FixupShrinks; rw [hfix]; rfl
  have hspanEq : x64FixupSpanStart cb.fixups[k]! = patchOff.toNat := by
    unfold x64FixupSpanStart; rw [hfix]; rfl
  have ⟨hcutPo, _⟩ := x64Cutoff_at_fixup_span hwf hk; rw [hspanEq] at hcutPo
  cases hemp : (pass2ARun cb targetOffs).2.1.isEmpty with
  | true =>
    have ⟨hEq, hremAll⟩ := finalizeX64CodeBuf_of_empty_ckpts (pcTableTargetId := pcTableTargetId) hwf hemp
    rw [hEq, hremAll, hremAll, hremAll]
    have hmem : (patchOff, tgtId, X64Emit.fixupKindPcTableEntry) ∈ cb.fixups.toList := by
      rw [← hfix, getElem!_pos _ k hk]; exact Array.getElem_mem_toList hk
    have hhit := applyX64Rel32Fixups_sliceAt_hit (targetOffs := targetOffs)
      (pcTableTargetId := pcTableTargetId) hwf.toCodeBufFixupsWf hmem
    simpa [x64Rel32Disp, htgt, hpct] using hhit
  | false =>
    have ⟨_, hflags, _, _, _⟩ := pass2A_inv hwf targetOffs
    let mid := pass2BMid cb targetOffs pcTableTargetId k
    have ⟨hmidInv, hpreTotal⟩ := finalizeX64CodeBuf_pass2B_at (pcTableTargetId := pcTableTargetId) hwf hk hemp
    change Pass2BInv cb targetOffs k mid at hmidInv
    apply x64BytesAt_mono hpreTotal
    dsimp only [pass2BStep]; rw [hflags k hk, hshFalse, hfix]
    have ⟨htgtNewLt, htgtNewEq⟩ := newTargets_get!_eq hwf targetOffs htgt htgtBound
    have ⟨hpctNewLt, hpctNewEq⟩ := newTargets_get!_eq hwf targetOffs hpct hpctBound
    simp only [Bool.false_eq_true, ↓reduceIte, htgtNewLt, beq_self_eq_true]
    have hcurPo : mid.2 ≤ patchOff.toNat := by
      rw [hmidInv.1]; split
      · exact Nat.zero_le _
      · have ho := hwf.ordered_lt (i := k - 1) (j := k) (by omega) hk; rwa [hspanEq] at ho
    have hszPre : (X64Emit.appendByteSlice mid.1 cb.bytes mid.2 patchOff.toNat).size =
        x64RemapOff cb targetOffs patchOff.toNat := by
      rw [appendByteSlice_size mid.1 cb.bytes mid.2 patchOff.toNat hcurPo (by omega), hmidInv.2.2.2]
      unfold x64RemapOff; rw [x64SavedUpTo_eq_savedBefore hwf, hcutPo]; have := hmidInv.2.2.1; omega
    unfold pass2BNewPcTableOff
    simp only [hpctNewLt, ↓reduceIte, htgtNewEq, hpctNewEq]
    rw [← hszPre]; exact x64BytesAt_push4_u32 _ _

/-! ### 4.3 Unified `ZellicX86` Steppers for Relaxed `rel8` / `rel32` Branches -/

/-- **10-Line Unified `ZellicX86` `JMP rel8`/`rel32` Stepper (`jmp_either_rel8_or_rel32_spec`).** -/
theorem jmp_either_rel8_or_rel32_spec (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (base : ZellicX86.Addr) (code : ByteArray) (srcOff fallOff tgtOff : Nat)
    (hload : CodeBuf.LoadedX64 prof.feat s base code)
    (hrip : s.cpu.rip = base.add srcOff) (htf : s.cpu.rflags.tf = false)
    (hcan : ZellicX86.Addr.canonical prof.feat.la57 (base.add tgtOff) = true)
    (hfall : fallOff < 2 ^ 31) (htgt : tgtOff < 2 ^ 31)
    (hjmp : X64RelaxedJmpAt code srcOff fallOff tgtOff) :
    ExecSteps prof 1 s (fun s' => StateAt s s' (base.add tgtOff) s.cpu.gpr) := by
  rcases hjmp with ⟨h2, hlo, hhi, hbytes⟩ | ⟨h5, hbytes⟩
  · have hcode : BytesAt prof.feat s s.cpu.rip _ := hrip ▸ zellic_bytesAt_of_x64BytesAt_enc hload hbytes
    have hdst : (s.cpu.rip.add 2) + (Int8.ofInt ((tgtOff : Int) - (fallOff : Int))).toBitVec.signExtend 64 = base.add tgtOff := by
      rw [hrip, addr_add_add, ← h2]; exact rel8_target_exact base fallOff tgtOff hlo hhi
    have hstep := step_jmpRel8 prof s _ htf (by rwa [hdst]) hcode
    rwa [hdst] at hstep
  · have hcode : BytesAt prof.feat s s.cpu.rip _ := hrip ▸ zellic_bytesAt_of_x64BytesAt_enc hload hbytes
    have hdst : (s.cpu.rip.add 5) + (Int32.ofInt ((tgtOff : Int) - (fallOff : Int))).toBitVec.signExtend 64 = base.add tgtOff := by
      rw [hrip, addr_add_add, ← h5]; exact rel32_target_exact base fallOff tgtOff hfall htgt
    have hstep := step_jmpRel32 prof s _ htf (by rwa [hdst]) hcode
    rwa [hdst] at hstep

/-- **10-Line Unified `ZellicX86` `Jcc rel8`/`rel32` Stepper (`jcc_either_rel8_or_rel32_spec`).** -/
theorem jcc_either_rel8_or_rel32_spec (prof : ZellicX86.Profile) (s : ZellicX86.State)
    (base : ZellicX86.Addr) (code : ByteArray) (cc : X64Cond) (srcOff fallOff tgtOff : Nat)
    (hload : CodeBuf.LoadedX64 prof.feat s base code)
    (hrip : s.cpu.rip = base.add srcOff) (htf : s.cpu.rflags.tf = false)
    (hcan : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      ZellicX86.Addr.canonical prof.feat.la57 (base.add tgtOff) = true)
    (hfall : fallOff < 2 ^ 31) (htgt : tgtOff < 2 ^ 31)
    (hjcc : X64RelaxedJccAt code cc srcOff fallOff tgtOff) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      StateAt s s' (if taken then base.add tgtOff else base.add fallOff) s.cpu.gpr) := by
  rcases hjcc with ⟨h2, hlo, hhi, hbytes⟩ | ⟨h6, hbytes⟩
  · have hcode : BytesAt prof.feat s s.cpu.rip _ := hrip ▸ zellic_bytesAt_of_x64BytesAt_enc hload hbytes
    have hfallRip : s.cpu.rip.add 2 = base.add fallOff := by rw [hrip, addr_add_add, ← h2]
    have hdst : (s.cpu.rip.add 2) + (Int8.ofInt ((tgtOff : Int) - (fallOff : Int))).toBitVec.signExtend 64 = base.add tgtOff := by
      rw [hfallRip]; exact rel8_target_exact base fallOff tgtOff hlo hhi
    have hstep := step_jccRel8 prof s cc _ htf (fun hc => by rw [hdst]; exact hcan hc) hcode
    rwa [hdst, hfallRip] at hstep
  · have hcode : BytesAt prof.feat s s.cpu.rip _ := hrip ▸ zellic_bytesAt_of_x64BytesAt_enc hload hbytes
    have hfallRip : s.cpu.rip.add 6 = base.add fallOff := by rw [hrip, addr_add_add, ← h6]
    have hdst : (s.cpu.rip.add 6) + (Int32.ofInt ((tgtOff : Int) - (fallOff : Int))).toBitVec.signExtend 64 = base.add tgtOff := by
      rw [hfallRip]; exact rel32_target_exact base fallOff tgtOff hfall htgt
    have hstep := step_jccRel32 prof s cc _ htf (fun hc => by rw [hdst]; exact hcan hc) hcode
    rwa [hdst, hfallRip] at hstep

end X64CodeSep

/-! ## Part 5: Pettis–Hansen / LuaJIT Hot-vs-Cold Basic-Block Trace Partitioner -/

section HotColdTraceSplit

/-- Whether `op` is an unconditional abort/panic syscall trap or immediate divide-by-zero fault. -/
@[inline] def isUnconditionalAbortOp (op : IrOpView) : Bool :=
  match op with
  | .callSyscall sysHash => sysHash == SvmSyscalls.SYS_ABORT || sysHash == SvmSyscalls.SYS_SOL_PANIC
  | .alu64Imm aop _ imm | .alu32Imm aop _ imm =>
    (aop == .div || aop == .mod || aop == .sdiv || aop == .smod) && imm == 0
  | .fusedCmpBranch _ true aop _ _ _ _ aluImm _ =>
    (aop == .div || aop == .mod || aop == .sdiv || aop == .smod) && aluImm == 0
  | _ => false

/-- Track whether `op` sets guest `r0` to a nonzero constant (Anchor/Rust `Err(ProgramError)` return). -/
@[inline] def trackR0NonZeroConst (prev : Bool) (op : IrOpView) : Bool :=
  match op with
  | .alu64Imm .mov dst imm | .alu32Imm .mov dst imm => if dst == 0 then imm != 0 else prev
  | .lddw dst imm64 => if dst == 0 then imm64 != 0 else prev
  | _ => if (op.defRegMask &&& (1 : UInt16)) != 0 then false else prev

/-- Scan `blk`'s slots `[startPc, endPc)` in `ir`, returning `(hasAbortOp, r0NonZero, lastPc, lastOp)`. -/
def scanMachBlockTail (ir : PackedIrProg) (blk : MachBlock) : Bool × Bool × Nat × IrOpView :=
  let sPc := blk.startPc.toNat
  let ePc := blk.endPc.toNat
  let rec go (pc : Nat) (fuel : Nat) (hasAbort r0Nz : Bool) (lastPc : Nat) (lastOp : IrOpView) :
      Bool × Bool × Nat × IrOpView :=
    match fuel with
    | 0 => (hasAbort, r0Nz, lastPc, lastOp)
    | fuel' + 1 =>
      if pc ≥ ePc then (hasAbort, r0Nz, lastPc, lastOp)
      else
        let op := ir.getSlot pc
        go (pc + op.slotStride) fuel' (hasAbort || isUnconditionalAbortOp op)
          (trackR0NonZeroConst r0Nz op) pc op
  go sPc (ePc - sPc + 1) false false sPc .empty

/-- **Pettis–Hansen / LuaJIT Cold-Block Classifier (`isColdMachBlock`):**
    Classifies a `MachBlock` as cold iff it is NOT `entryBlockId` AND ends in an unconditional
    abort/fault, cold abort/panic syscall trap, out-of-bounds overrun, or nonzero error-return `.exit`
    with out-degree `0`! -/
def isColdMachBlock (ir : PackedIrProg) (plan : MachPlan) (bid : Nat) (blk : MachBlock) : Bool :=
  if bid == plan.entryBlockId.toNat then false
  else
    let (hasAbort, r0Nz, lastPc, lastOp) := scanMachBlockTail ir blk
    if hasAbort then true
    else
      match lastOp with
      | .exit => r0Nz
      | .ja off =>
        let tgt : Int := (lastPc : Int) + 1 + off.toInt
        decide (tgt < 0) || decide (ir.numSlots ≤ tgt.toNat)
      | .callSyscall sysHash =>
        sysHash == SvmSyscalls.SYS_ABORT || sysHash == SvmSyscalls.SYS_SOL_PANIC ||
        decide (ir.numSlots ≤ blk.endPc.toNat)
      | .empty => true
      | _ => !lastOp.isBlockTerminator && decide (ir.numSlots ≤ blk.endPc.toNat)

/-- Shared single-pass unboxed append-and-invert helper used for both hot and cold phases. -/
@[inline] private def partAppendLoop (n : Nat) (keep : Nat → Bool)
    (init : Array UInt32 × Array UInt32) : Array UInt32 × Array UInt32 :=
  foldRange n init fun bid (ord, inv) =>
    if keep bid then (ord.push bid.toUInt32, inv.set! bid ord.size.toUInt32) else (ord, inv)

/-- **Pettis–Hansen / LuaJIT Hot-vs-Cold Basic-Block Trace Partitioner (`partitionHotColdBlocks`):**
    Places `entryBlockId` first (never separating entry from the front!), followed contiguously by
    all remaining hot RPO blocks in order, followed contiguously by all cold abort/fault blocks. -/
def partitionHotColdBlocks (ir : PackedIrProg) (plan : MachPlan) : Array UInt32 × Array UInt32 :=
  let n := plan.blocks.size
  let entryIdx := plan.entryBlockId.toNat
  let isCold (bid : Nat) : Bool :=
    if h : bid < plan.blocks.size then isColdMachBlock ir plan bid plan.blocks[bid] else true
  let initPair : Array UInt32 × Array UInt32 :=
    if entryIdx < n then
      (#[entryIdx.toUInt32], (Array.replicate n (0 : UInt32)).set! entryIdx 0)
    else (#[(0 : UInt32)].pop, Array.replicate n (0 : UInt32))
  let afterHot := partAppendLoop n (fun bid => bid != entryIdx && !isCold bid) initPair
  partAppendLoop n (fun bid => bid != entryIdx && isCold bid) afterHot

/-- Number of hot blocks placed contiguously at the front of `partitionHotColdBlocks`. -/
def partitionHotCount (ir : PackedIrProg) (plan : MachPlan) : Nat :=
  let n := plan.blocks.size
  let entryIdx := plan.entryBlockId.toNat
  let isCold (bid : Nat) : Bool :=
    if h : bid < plan.blocks.size then isColdMachBlock ir plan bid plan.blocks[bid] else true
  foldRange n (if entryIdx < n then 1 else 0) fun bid cnt =>
    if bid != entryIdx && !isCold bid then cnt + 1 else cnt

private structure PartPermInv (n : Nat) (seen : Nat → Prop) (ord inv : Array UInt32) : Prop where
  invSz    : inv.size = n
  ordLe    : ord.size ≤ n
  ordMem   : ∀ p, p < ord.size → ord[p]!.toNat < n ∧ seen ord[p]!.toNat
  invLeft  : ∀ b, b < n → seen b → inv[b]!.toNat < ord.size ∧ ord[inv[b]!.toNat]!.toNat = b
  invRight : ∀ p, p < ord.size → inv[ord[p]!.toNat]!.toNat = p

private theorem partPermInv_push {n : Nat} {seen : Nat → Prop} {ord inv : Array UInt32}
    (hn32 : n < 2 ^ 32) (hinv : PartPermInv n seen ord inv)
    {b : Nat} (hb : b < n) (hnew : ¬ seen b) (hszLt : ord.size < n) :
    PartPermInv n (fun x => seen x ∨ x = b)
      (ord.push b.toUInt32) (inv.set! b ord.size.toUInt32) := by
  have hb32 : b.toUInt32.toNat = b := toUInt32_toNat_exact (by omega)
  have hpos32 : ord.size.toUInt32.toNat = ord.size := toUInt32_toNat_exact (by omega)
  have hneOld : ∀ p, p < ord.size → ord[p]!.toNat ≠ b := fun p hp heq =>
    hnew (heq ▸ (hinv.ordMem p hp).2)
  refine ⟨by simp [hinv.invSz], by rw [Array.size_push]; omega, ?_, ?_, ?_⟩
  · intro p hp; rw [Array.size_push] at hp
    by_cases hlt : p < ord.size
    · rw [arr_get!_push_lt _ _ hlt]; exact ⟨(hinv.ordMem p hlt).1, Or.inl (hinv.ordMem p hlt).2⟩
    · have hpEq : p = ord.size := by omega
      rw [hpEq, arr_get!_push_eq, hb32]; exact ⟨hb, Or.inr rfl⟩
  · intro x hx hseen
    rcases hseen with hfold | rfl
    · have hxb : x ≠ b := fun heq => hnew (heq ▸ hfold)
      obtain ⟨hlt, heq⟩ := hinv.invLeft x hx hfold
      rw [arr_get!_set!_ne _ _ (by rw [hinv.invSz]; exact hx) (by omega),
          arr_get!_push_lt _ _ hlt, Array.size_push]
      exact ⟨by omega, heq⟩
    · rw [arr_get!_set!_self _ _ (by rw [hinv.invSz]; exact hb), hpos32,
          arr_get!_push_eq, hb32, Array.size_push]
      exact ⟨by omega, rfl⟩
  · intro p hp; rw [Array.size_push] at hp
    by_cases hlt : p < ord.size
    · rw [arr_get!_push_lt _ _ hlt,
          arr_get!_set!_ne _ _ (by rw [hinv.invSz]; exact (hinv.ordMem p hlt).1) (by have := hneOld p hlt; omega)]
      exact hinv.invRight p hlt
    · have hpEq : p = ord.size := by omega
      rw [hpEq, arr_get!_push_eq, hb32, arr_get!_set!_self _ _ (by rw [hinv.invSz]; exact hb), hpos32]

private theorem partPermInv_congr {n : Nat} {s₁ s₂ : Nat → Prop} {ord inv : Array UInt32}
    (h : ∀ b, s₁ b ↔ s₂ b) (hp : PartPermInv n s₁ ord inv) : PartPermInv n s₂ ord inv :=
  ⟨hp.invSz, hp.ordLe,
   fun p hlt => ⟨(hp.ordMem p hlt).1, (h _).mp (hp.ordMem p hlt).2⟩,
   fun b hb hs => hp.invLeft b hb ((h b).mpr hs), hp.invRight⟩

private def countPred (p : Nat → Bool) (k : Nat) : Nat :=
  foldRange k 0 (fun i acc => if p i then acc + 1 else acc)

private theorem countPred_mono (p : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    countPred p a ≤ countPred p b := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ m ih =>
    by_cases heq : a = m + 1
    · subst heq; exact Nat.le_refl _
    · have h1 := ih (by omega); unfold countPred at h1 ⊢; rw [foldRange_succ]; split <;> omega

private theorem countPred_hot_cold_sum (entryIdx : Nat) (isCold : Nat → Bool) (k : Nat) :
    (if entryIdx < k then 1 else 0) +
    countPred (fun b => b != entryIdx && !isCold b) k +
    countPred (fun b => b != entryIdx && isCold b) k = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hs1 : countPred (fun b => b != entryIdx && !isCold b) (m + 1) =
        countPred (fun b => b != entryIdx && !isCold b) m + (if m != entryIdx && !isCold m then 1 else 0) := by
      unfold countPred; rw [foldRange_succ]; split <;> omega
    have hs2 : countPred (fun b => b != entryIdx && isCold b) (m + 1) =
        countPred (fun b => b != entryIdx && isCold b) m + (if m != entryIdx && isCold m then 1 else 0) := by
      unfold countPred; rw [foldRange_succ]; split <;> omega
    rw [hs1, hs2]
    by_cases hme : m = entryIdx
    · subst hme
      simp only [Nat.lt_succ_self, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
      simp only [Nat.lt_irrefl, ↓reduceIte] at ih; omega
    · have hne : (m != entryIdx) = true := bne_iff_ne.mpr hme
      have hltIff : (entryIdx < m + 1) ↔ (entryIdx < m) := by omega
      cases isCold m <;>
        simp only [hne, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true,
                   ↓reduceIte, hltIff] <;> omega

/-- Unified single-phase invariant for `partAppendLoop`: lifts ANY `PartPermInv` across a disjoint
    predicate `keep` while preserving all earlier `inv` entries and recording `ord0.size ≤ inv[b]`
    for every newly appended `b`! -/
private theorem partAppendLoop_inv {n : Nat} {seen0 : Nat → Prop} {keep : Nat → Bool}
    {ord0 inv0 : Array UInt32}
    (hn32 : n < 2 ^ 32)
    (hinv0 : PartPermInv n seen0 ord0 inv0)
    (hdisj : ∀ b, b < n → keep b = true → ¬ seen0 b)
    (hcap : ord0.size + countPred keep n ≤ n) :
    let res := partAppendLoop n keep (ord0, inv0)
    PartPermInv n (fun b => seen0 b ∨ (b < n ∧ keep b = true)) res.1 res.2 ∧
    res.1.size = ord0.size + countPred keep n ∧
    (∀ p, p < ord0.size → res.1[p]! = ord0[p]!) ∧
    (∀ b, b < n → keep b = false → res.2[b]! = inv0[b]!) ∧
    (∀ b, b < n → keep b = true → ord0.size ≤ res.2[b]!.toNat) := by
  unfold partAppendLoop
  dsimp only
  have hmain := foldRange_inv
    (n := n) (init := (ord0, inv0))
    (f := fun bid (p : Array UInt32 × Array UInt32) =>
      if keep bid then (p.1.push bid.toUInt32, p.2.set! bid p.1.size.toUInt32) else p)
    (P := fun k p =>
      PartPermInv n (fun b => seen0 b ∨ (b < k ∧ keep b = true)) p.1 p.2 ∧
      p.1.size = ord0.size + countPred keep k ∧
      (∀ idx, idx < ord0.size → p.1[idx]! = ord0[idx]!) ∧
      (∀ b, b < n → (keep b = false ∨ k ≤ b) → p.2[b]! = inv0[b]!) ∧
      (∀ b, b < k → keep b = true → ord0.size ≤ p.2[b]!.toNat))
    (by
      refine ⟨partPermInv_congr (fun b => by simp) hinv0,
              by simp [countPred], fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => by omega⟩)
    (fun k ⟨ord, inv⟩ hk ⟨hp, hsz, hpre, hkeepInv, hnewGe⟩ => by
      dsimp only at hp hsz hpre hkeepInv hnewGe
      by_cases hcond : keep k = true
      · simp only [hcond, ↓reduceIte]
        have hnew : ¬ (seen0 k ∨ (k < k ∧ keep k = true)) := by
          rintro (h1 | ⟨h2, _⟩)
          · exact hdisj k hk hcond h1
          · omega
        have hszNext : ord.size + 1 = ord0.size + countPred keep (k + 1) := by
          unfold countPred at hsz ⊢; rw [foldRange_succ, hcond]; simp only [↓reduceIte]; omega
        have hszLt : ord.size < n := by
          have := countPred_mono keep (a := k + 1) (b := n) (by omega)
          omega
        have hp' := partPermInv_push hn32 hp hk hnew hszLt
        have hpos32 : ord.size.toUInt32.toNat = ord.size := toUInt32_toNat_exact (by omega)
        refine ⟨?_, by rw [Array.size_push]; exact hszNext, ?_, ?_, ?_⟩
        · refine partPermInv_congr (fun b => ?_) hp'
          constructor
          · rintro ((h1 | ⟨hlt, h2⟩) | rfl)
            · exact Or.inl h1
            · exact Or.inr ⟨by omega, h2⟩
            · exact Or.inr ⟨by omega, hcond⟩
          · rintro (h1 | ⟨hlt, h2⟩)
            · exact Or.inl (Or.inl h1)
            · by_cases hbk : b = k
              · exact Or.inr hbk
              · exact Or.inl (Or.inr ⟨by omega, h2⟩)
        · intro idx hidx
          rw [arr_get!_push_lt _ _ (by omega)]; exact hpre idx hidx
        · intro b hb hstay
          have hbk : b ≠ k := by
            intro heq; subst heq
            rcases hstay with h1 | h2
            · rw [hcond] at h1; cases h1
            · omega
          rw [arr_get!_set!_ne _ _ (by rw [hp.invSz]; exact hb) (by omega)]
          exact hkeepInv b hb (hstay.imp id (by omega))
        · intro b hlt hkb
          by_cases hbk : b = k
          · subst hbk
            rw [arr_get!_set!_self _ _ (by rw [hp.invSz]; exact hk), hpos32]; omega
          · rw [arr_get!_set!_ne _ _ (by rw [hp.invSz]; omega) (by omega)]
            exact hnewGe b (by omega) hkb
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hcf : keep k = false := Bool.eq_false_iff.mpr hcond
        have hszNext : ord.size = ord0.size + countPred keep (k + 1) := by
          unfold countPred at hsz ⊢; rw [foldRange_succ, hcf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hsz
        refine ⟨?_, hszNext, hpre, ?_, ?_⟩
        · refine partPermInv_congr (fun b => ?_) hp
          constructor
          · rintro (h1 | ⟨hlt, h2⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨by omega, h2⟩
          · rintro (h1 | ⟨hlt, h2⟩)
            · exact Or.inl h1
            · by_cases hbk : b = k
              · subst hbk; exact absurd h2 hcond
              · exact Or.inr ⟨by omega, h2⟩
        · intro b hb hstay; exact hkeepInv b hb (hstay.imp id (by omega))
        · intro b hlt hkb
          by_cases hbk : b = k
          · subst hbk; exact absurd hkb hcond
          · exact hnewGe b (by omega) hkb)
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun b hb hf => hmain.2.2.2.1 b hb (Or.inl hf), hmain.2.2.2.2⟩

private theorem partitionHotColdBlocks_master (ir : PackedIrProg) (plan : MachPlan)
    (hn32 : plan.blocks.size < 2 ^ 32) :
    let order := (partitionHotColdBlocks ir plan).1
    let invPos := (partitionHotColdBlocks ir plan).2
    let n := plan.blocks.size
    let entryIdx := plan.entryBlockId.toNat
    let hotCnt := partitionHotCount ir plan
    order.size = n ∧
    invPos.size = n ∧
    (∀ bid, bid < n → invPos[bid]!.toNat < order.size ∧ order[invPos[bid]!.toNat]!.toNat = bid) ∧
    (∀ pos, pos < order.size → order[pos]!.toNat < n ∧ invPos[order[pos]!.toNat]!.toNat = pos) ∧
    (entryIdx < n → 0 < order.size ∧ order[0]! = plan.entryBlockId ∧ invPos[entryIdx]! = 0) ∧
    (∀ bid, bid < n →
      (if h : bid < plan.blocks.size then isColdMachBlock ir plan bid plan.blocks[bid] else true) = false →
      invPos[bid]!.toNat < hotCnt) ∧
    (∀ bid, bid < n →
      (if h : bid < plan.blocks.size then isColdMachBlock ir plan bid plan.blocks[bid] else true) = true →
      hotCnt ≤ invPos[bid]!.toNat) := by
  let isCold : Nat → Bool := fun bid =>
    if h : bid < plan.blocks.size then isColdMachBlock ir plan bid plan.blocks[bid] else true
  let initPair : Array UInt32 × Array UInt32 :=
    if plan.entryBlockId.toNat < plan.blocks.size then
      (#[plan.entryBlockId.toNat.toUInt32],
       (Array.replicate plan.blocks.size (0 : UInt32)).set! plan.entryBlockId.toNat 0)
    else (#[(0 : UInt32)].pop, Array.replicate plan.blocks.size (0 : UInt32))
  have hsumAll := countPred_hot_cold_sum plan.entryBlockId.toNat isCold plan.blocks.size
  -- Phase 0 invariant:
  have hinit :
      PartPermInv plan.blocks.size
        (fun b => b = plan.entryBlockId.toNat ∧ plan.entryBlockId.toNat < plan.blocks.size)
        initPair.1 initPair.2 ∧
      initPair.1.size = (if plan.entryBlockId.toNat < plan.blocks.size then 1 else 0) ∧
      (plan.entryBlockId.toNat < plan.blocks.size →
        0 < initPair.1.size ∧ initPair.1[0]! = plan.entryBlockId ∧ initPair.2[plan.entryBlockId.toNat]! = 0) := by
    dsimp only [initPair]
    by_cases hent : plan.entryBlockId.toNat < plan.blocks.size
    · simp only [hent, ↓reduceIte]
      have heNat : plan.entryBlockId.toNat.toUInt32.toNat = plan.entryBlockId.toNat :=
        toUInt32_toNat_exact (by omega)
      have he32 : plan.entryBlockId.toNat.toUInt32 = plan.entryBlockId := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heNat
      refine ⟨⟨by simp, by simp; omega, ?_, ?_, ?_⟩, rfl,
              fun _ => ⟨by simp, by simp [he32], arr_get!_set!_self _ 0 (by simp [hent])⟩⟩
      · intro p hp
        have hp0 : p = 0 := by simp at hp; omega
        subst hp0; simp [hent]
      · intro b hb ⟨rfl, _⟩
        rw [arr_get!_set!_self _ 0 (by rw [Array.size_replicate]; exact hb)]
        refine ⟨by simp, ?_⟩
        rw [UInt32.toNat_zero, getElem!_pos #[b.toUInt32] 0 (by simp),
            Array.getElem_singleton, toUInt32_toNat_exact (by omega)]
      · intro p hp
        have hp0 : p = 0 := by simp at hp; omega
        subst hp0
        rw [getElem!_pos #[plan.entryBlockId.toNat.toUInt32] 0 (by simp),
            Array.getElem_singleton, heNat, arr_get!_set!_self _ 0 (by simp [hent])]; rfl
    · simp only [hent, ↓reduceIte]
      have hemp : (#[(0 : UInt32)].pop).size = 0 := by decide
      refine ⟨⟨by simp, by rw [hemp]; exact Nat.zero_le _,
               fun _ hp => by omega, fun _ _ ⟨_, h⟩ => False.elim h, fun _ hp => by omega⟩,
              hemp, fun h => False.elim h⟩
  -- Phase 1 (hot blocks):
  have hhot := partAppendLoop_inv hn32 hinit.1
    (keep := fun bid => bid != plan.entryBlockId.toNat && !isCold bid)
    (fun b _ hkeep ⟨heq, _⟩ => by subst heq; simp at hkeep)
    (by rw [hinit.2.1]; omega)
  -- Phase 2 (cold blocks):
  have hcold := partAppendLoop_inv hn32 hhot.1
    (keep := fun bid => bid != plan.entryBlockId.toNat && isCold bid)
    (fun b _ hkeep hseen => by
      have ⟨hneB, hcB⟩ := (Bool.and_eq_true _ _).mp hkeep
      rcases hseen with ⟨heq, _⟩ | ⟨_, hkh⟩
      · exact (bne_iff_ne.mp hneB) heq
      · have ⟨_, hncB⟩ := (Bool.and_eq_true _ _).mp hkh
        rw [hcB] at hncB; cases hncB)
    (by rw [hhot.2.1, hinit.2.1]; omega)
  have hhotCntEq :
      (partAppendLoop plan.blocks.size (fun bid => bid != plan.entryBlockId.toNat && !isCold bid) initPair).1.size =
        partitionHotCount ir plan := by
    rw [hhot.2.1, hinit.2.1]
    unfold partitionHotCount
    change (if plan.entryBlockId.toNat < plan.blocks.size then 1 else 0) +
        countPred (fun b => b != plan.entryBlockId.toNat && !isCold b) plan.blocks.size =
      foldRange plan.blocks.size (if plan.entryBlockId.toNat < plan.blocks.size then 1 else 0)
        (fun bid cnt => if bid != plan.entryBlockId.toNat && !isCold bid then cnt + 1 else cnt)
    suffices ∀ m, (if plan.entryBlockId.toNat < plan.blocks.size then 1 else 0) +
        countPred (fun b => b != plan.entryBlockId.toNat && !isCold b) m =
        foldRange m (if plan.entryBlockId.toNat < plan.blocks.size then 1 else 0)
          (fun bid cnt => if bid != plan.entryBlockId.toNat && !isCold bid then cnt + 1 else cnt) from
      this plan.blocks.size
    intro m; induction m with
    | zero => simp [countPred]
    | succ t iht =>
      unfold countPred at iht ⊢
      rw [foldRange_succ, foldRange_succ, ← iht]
      by_cases hc : (t != plan.entryBlockId.toNat && !isCold t) = true
      · simp only [hc, ↓reduceIte]; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have hordSz :
      (partAppendLoop plan.blocks.size (fun bid => bid != plan.entryBlockId.toNat && isCold bid)
        (partAppendLoop plan.blocks.size (fun bid => bid != plan.entryBlockId.toNat && !isCold bid) initPair)).1.size =
        plan.blocks.size := by
    rw [hcold.2.1, hhot.2.1, hinit.2.1]; omega
  dsimp only [partitionHotColdBlocks]
  refine ⟨hordSz, hcold.1.invSz, ?_,
          fun pos hpos => ⟨(hcold.1.ordMem pos hpos).1, hcold.1.invRight pos hpos⟩,
          ?_, ?_, ?_⟩
  · intro bid hbid
    have hseen :
        ((bid = plan.entryBlockId.toNat ∧ plan.entryBlockId.toNat < plan.blocks.size) ∨
          (bid < plan.blocks.size ∧ (bid != plan.entryBlockId.toNat && !isCold bid) = true)) ∨
        (bid < plan.blocks.size ∧ (bid != plan.entryBlockId.toNat && isCold bid) = true) := by
      by_cases hbe : bid = plan.entryBlockId.toNat
      · exact Or.inl (Or.inl ⟨hbe, hbe ▸ hbid⟩)
      · have hne : (bid != plan.entryBlockId.toNat) = true := bne_iff_ne.mpr hbe
        cases isCold bid
        · exact Or.inl (Or.inr ⟨hbid, by simp [hne]⟩)
        · exact Or.inr ⟨hbid, by simp [hne]⟩
    exact hcold.1.invLeft bid hbid hseen
  · intro hent
    obtain ⟨hpos0, h0, he0⟩ := hinit.2.2 hent
    refine ⟨by rw [hordSz]; omega, ?_, ?_⟩
    · rw [hcold.2.2.1 0 (by rw [hhot.2.1]; omega), hhot.2.2.1 0 hpos0, h0]
    · rw [hcold.2.2.2.1 plan.entryBlockId.toNat hent (by simp),
          hhot.2.2.2.1 plan.entryBlockId.toNat hent (by simp), he0]
  · intro bid hbid hnc
    have hnc' : isCold bid = false := hnc
    rw [← hhotCntEq, hcold.2.2.2.1 bid hbid (by simp [hnc'])]
    have hseen :
        (bid = plan.entryBlockId.toNat ∧ plan.entryBlockId.toNat < plan.blocks.size) ∨
        (bid < plan.blocks.size ∧ (bid != plan.entryBlockId.toNat && !isCold bid) = true) := by
      by_cases hbe : bid = plan.entryBlockId.toNat
      · exact Or.inl ⟨hbe, hbe ▸ hbid⟩
      · exact Or.inr ⟨hbid, by simp [bne_iff_ne.mpr hbe, hnc']⟩
    exact (hhot.1.invLeft bid hbid hseen).1
  · intro bid hbid hc
    have hc' : isCold bid = true := hc
    have hbne : bid ≠ plan.entryBlockId.toNat := by
      intro heq; subst heq
      have hfalse : isCold plan.entryBlockId.toNat = false := by
        dsimp only [isCold]; simp [hbid, isColdMachBlock]
      rw [hfalse] at hc'; cases hc'
    rw [← hhotCntEq]
    exact hcold.2.2.2.2 bid hbid (by simp [bne_iff_ne.mpr hbne, hc'])

/-- Exact array sizes of `partitionHotColdBlocks`. -/
theorem partitionHotColdBlocks_sizes (ir : PackedIrProg) (plan : MachPlan)
    (hn32 : plan.blocks.size < 2 ^ 32) :
    let order := (partitionHotColdBlocks ir plan).1
    let invPos := (partitionHotColdBlocks ir plan).2
    order.size = plan.blocks.size ∧ invPos.size = plan.blocks.size :=
  let h := partitionHotColdBlocks_master ir plan hn32; ⟨h.1, h.2.1⟩

/-- **Main Bijection / Permutation Theorem (`partitionHotColdBlocks_perm`):**
    `∀ bid < plan.blocks.size, invPos[bid] < order.size ∧ order[invPos[bid]] = bid`. -/
theorem partitionHotColdBlocks_perm (ir : PackedIrProg) (plan : MachPlan)
    (hn32 : plan.blocks.size < 2 ^ 32) :
    let order := (partitionHotColdBlocks ir plan).1
    let invPos := (partitionHotColdBlocks ir plan).2
    ∀ bid, bid < plan.blocks.size →
      invPos[bid]!.toNat < order.size ∧ order[invPos[bid]!.toNat]!.toNat = bid :=
  (partitionHotColdBlocks_master ir plan hn32).2.2.1

/-- Dependent-indexing form of `partitionHotColdBlocks_perm`. -/
theorem partitionHotColdBlocks_perm_getElem (ir : PackedIrProg) (plan : MachPlan)
    (hn32 : plan.blocks.size < 2 ^ 32) :
    let order := (partitionHotColdBlocks ir plan).1
    let invPos := (partitionHotColdBlocks ir plan).2
    ∀ (bid : Nat) (hbid : bid < plan.blocks.size),
      ∃ hpos : (invPos[bid]'(by rw [(partitionHotColdBlocks_sizes ir plan hn32).2]; exact hbid)).toNat < order.size,
        order[(invPos[bid]'(by rw [(partitionHotColdBlocks_sizes ir plan hn32).2]; exact hbid)).toNat]'hpos =
          bid.toUInt32 := by
  dsimp only
  intro bid hbid
  have hsz := partitionHotColdBlocks_sizes ir plan hn32
  have ⟨hlt, heq⟩ := partitionHotColdBlocks_perm ir plan hn32 bid hbid
  have hgi : (partitionHotColdBlocks ir plan).2[bid]! =
      (partitionHotColdBlocks ir plan).2[bid]'(by rw [hsz.2]; exact hbid) :=
    getElem!_pos _ bid (by rw [hsz.2]; exact hbid)
  rw [hgi] at hlt heq
  refine ⟨hlt, ?_⟩
  rw [getElem!_pos (partitionHotColdBlocks ir plan).1 _ hlt] at heq
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  exact heq.trans (toUInt32_toNat_exact (by omega)).symm

/-- Right-inverse bijection: every position `pos < order.size` maps back cleanly via `invPos`. -/
theorem partitionHotColdBlocks_inv_right (ir : PackedIrProg) (plan : MachPlan)
    (hn32 : plan.blocks.size < 2 ^ 32) :
    let order := (partitionHotColdBlocks ir plan).1
    let invPos := (partitionHotColdBlocks ir plan).2
    ∀ pos, pos < order.size →
      order[pos]!.toNat < plan.blocks.size ∧ invPos[order[pos]!.toNat]!.toNat = pos :=
  (partitionHotColdBlocks_master ir plan hn32).2.2.2.1

/-- **Entry-Block Front Pin (`partitionHotColdBlocks_entry_first`):**
    Never separates `plan.entryBlockId` from position `0`! -/
theorem partitionHotColdBlocks_entry_first (ir : PackedIrProg) (plan : MachPlan)
    (hn32 : plan.blocks.size < 2 ^ 32) (hent : plan.entryBlockId.toNat < plan.blocks.size) :
    let order := (partitionHotColdBlocks ir plan).1
    let invPos := (partitionHotColdBlocks ir plan).2
    0 < order.size ∧ order[0]! = plan.entryBlockId ∧ invPos[plan.entryBlockId.toNat]! = 0 :=
  (partitionHotColdBlocks_master ir plan hn32).2.2.2.2.1 hent

/-- **Strict Hot-Before-Cold Trace Separation (`partitionHotColdBlocks_hot_before_cold`).** -/
theorem partitionHotColdBlocks_hot_before_cold (ir : PackedIrProg) (plan : MachPlan)
    (hn32 : plan.blocks.size < 2 ^ 32) :
    let invPos := (partitionHotColdBlocks ir plan).2
    ∀ (hotBid coldBid : Nat) (hh : hotBid < plan.blocks.size) (hc : coldBid < plan.blocks.size),
      isColdMachBlock ir plan hotBid plan.blocks[hotBid] = false →
      isColdMachBlock ir plan coldBid plan.blocks[coldBid] = true →
      invPos[hotBid]!.toNat < invPos[coldBid]!.toNat := by
  dsimp only
  intro hotBid coldBid hh hc hHot hCold
  have hm := partitionHotColdBlocks_master ir plan hn32
  have h1 := hm.2.2.2.2.2.1 hotBid hh (by simp [hh, hHot])
  have h2 := hm.2.2.2.2.2.2 coldBid hc (by simp [hc, hCold])
  omega

end HotColdTraceSplit

/-! ## Part 6: `#trjitt_verify_axioms` Gate (Zero Custom Axioms, Zero `sorry`) -/

#trjitt_verify_axioms foldRange_zero
#trjitt_verify_axioms foldRange_succ
#trjitt_verify_axioms foldRange_add
#trjitt_verify_axioms foldRange_inv
#trjitt_verify_axioms foldRange_inv_simple
#trjitt_verify_axioms foldRange_mono
#trjitt_verify_axioms foldRange_mono_with_inv
#trjitt_verify_axioms foldRange_rel
#trjitt_verify_axioms foldRange_at_step
#trjitt_verify_axioms stdRange_forIn_eq_foldRange
#trjitt_verify_axioms foldArray_empty
#trjitt_verify_axioms foldArray_push
#trjitt_verify_axioms foldArray_append
#trjitt_verify_axioms foldArray_eq_foldRange
#trjitt_verify_axioms foldArray_inv
#trjitt_verify_axioms foldArray_inv_indexed
#trjitt_verify_axioms foldArray_mono
#trjitt_verify_axioms foldArray_mono_with_inv
#trjitt_verify_axioms foldArray_rel
#trjitt_verify_axioms foldArray_at_elem
#trjitt_verify_axioms array_forIn_eq_foldArray

#trjitt_verify_axioms codeSliceAt_nil
#trjitt_verify_axioms codeSliceAt_singleton
#trjitt_verify_axioms codeSliceAt_append_iff
#trjitt_verify_axioms codeSliceAt_cons_iff
#trjitt_verify_axioms codeSliceAt_persistent
#trjitt_verify_axioms codeSliceAt_mono
#trjitt_verify_axioms codeSliceAt_subslice
#trjitt_verify_axioms codeSliceAt_u32LEBytes_readU32LE
#trjitt_verify_axioms codeSliceAt_i32LEBytes_readI32LE

#trjitt_verify_axioms arm64WordsAt_nil
#trjitt_verify_axioms arm64WordsAt_singleton
#trjitt_verify_axioms arm64WordsAt_append_iff
#trjitt_verify_axioms arm64WordsAt_cons_iff
#trjitt_verify_axioms programLoadedAt_of_arm64WordsAt
#trjitt_verify_axioms fetch_inst_of_arm64WordsAt_head
#trjitt_verify_axioms fetch_inst_of_arm64WordsAt_nth
#trjitt_verify_axioms arm64WordsAt_of_pure_span
#trjitt_verify_axioms arm64WordsAt_of_emitArm64Words
#trjitt_verify_axioms arm64WordsAt_of_emitArm64Word
#trjitt_verify_axioms arm64WordsAt_of_patched_fixup
#trjitt_verify_axioms arm64WordsAt_of_patched_b
#trjitt_verify_axioms arm64WordsAt_of_patched_bl
#trjitt_verify_axioms arm64WordsAt_of_patched_bcond
#trjitt_verify_axioms arm64WordsAt_of_patched_cbz
#trjitt_verify_axioms arm64WordsAt_of_patched_cbnz
#trjitt_verify_axioms arm64WordsAt_of_patched_adr

#trjitt_verify_axioms x64BytesAt_nil
#trjitt_verify_axioms x64BytesAt_singleton
#trjitt_verify_axioms x64BytesAt_append_iff
#trjitt_verify_axioms zellic_bytesAt_of_x64BytesAt
#trjitt_verify_axioms zellic_bytesAt_of_x64BytesAt_enc
#trjitt_verify_axioms applyX64Rel32Fixups_pure_x64BytesAt
#trjitt_verify_axioms applyX64Rel32Fixups_fixedRel32_x64BytesAt
#trjitt_verify_axioms X64RelaxFixupsWf.toCodeBufFixupsWf
#trjitt_verify_axioms x64RemapOff_pure_span_add
#trjitt_verify_axioms x64RemapOff_rel8_contraction
#trjitt_verify_axioms finalizeX64CodeBuf_pure_x64BytesAt
#trjitt_verify_axioms finalizeX64CodeBuf_relaxJmp_x64BytesAt
#trjitt_verify_axioms finalizeX64CodeBuf_relaxJcc_x64BytesAt
#trjitt_verify_axioms finalizeX64CodeBuf_fixedRel32_x64BytesAt
#trjitt_verify_axioms finalizeX64CodeBuf_pcTable_x64BytesAt
#trjitt_verify_axioms jmp_either_rel8_or_rel32_spec
#trjitt_verify_axioms jcc_either_rel8_or_rel32_spec

#trjitt_verify_axioms partitionHotColdBlocks_sizes
#trjitt_verify_axioms partitionHotColdBlocks_perm
#trjitt_verify_axioms partitionHotColdBlocks_perm_getElem
#trjitt_verify_axioms partitionHotColdBlocks_inv_right
#trjitt_verify_axioms partitionHotColdBlocks_entry_first
#trjitt_verify_axioms partitionHotColdBlocks_hot_before_cold

end Trjitt.Backend.CodeSep
