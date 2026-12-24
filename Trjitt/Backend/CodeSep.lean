import Trjitt.AxiomGate
import Trjitt.SvmSyscalls
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.MachPlan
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
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend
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



#trjitt_verify_axioms partitionHotColdBlocks_sizes
#trjitt_verify_axioms partitionHotColdBlocks_perm
#trjitt_verify_axioms partitionHotColdBlocks_perm_getElem
#trjitt_verify_axioms partitionHotColdBlocks_inv_right
#trjitt_verify_axioms partitionHotColdBlocks_entry_first
#trjitt_verify_axioms partitionHotColdBlocks_hot_before_cold

end Trjitt.Backend.CodeSep
