-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCall
import Trjitt.Decompile.KindHost

/-!
# Calls into other programs

The runtime's own system calls keep to what `builtinSpec` says of them (`builtin_obeys`). What a called program does nobody proves: a host promises that it is a function
of the caller's memory and units, and that it changes nothing but the caller's input and accounts, whether or not the caller may write them, and no length of
a region (`Obeys inner innerSpec`).
`with_calls_obeys`: with both, the host keeps to the whole of `runtimeSpec`.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- One handler for the calls in `calls`, another one for the rest. -/
def withInner (sys inner : SyscallHandler) (calls : List UInt32) : SyscallHandler := fun h st => if calls.contains h then inner h st else sys h st

theorem with_calls_obeys {sys inner : SyscallHandler} {C : CallSpec} (h₁ : Obeys sys C) {W : Changes} (h₂ : Obeys inner (innerSpec W)) (hn : ∀ {h}, C.veil h = false) (calls : List UInt32) : Obeys (withInner sys inner calls) (withCalls C calls W) where
  same h := by
    unfold withInner withCalls
    cases hc : calls.contains h with
    | true => simpa only [innerSpec, hc, ↓reduceIte] using h₂.same h
    | false => simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h₁.same h
  units h := by
    unfold withInner
    cases hc : calls.contains h with
    | true => simpa only [hc, ↓reduceIte] using h₂.units h
    | false => simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h₁.units h
  halts h := by
    unfold withInner withCalls
    cases hc : calls.contains h with
    | true => simpa only [innerSpec, hc, ↓reduceIte] using h₂.halts h
    | false => simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h₁.halts h
  fixed h hr hv := by
    unfold withCalls at hr hv
    unfold withInner
    cases hc : calls.contains h with
    | true => exact absurd (hv.symm.trans hc) (by decide)
    | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at hr ⊢; exact h₁.fixed h hr hn
  direct h f hf := by
    unfold withCalls at hf
    unfold withInner
    cases hc : calls.contains h with
    | true => simp only [hc, ↓reduceIte] at hf; cases hf
    | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact h₁.direct h f hf

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.with_calls_obeys
