-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCode
import Trjitt.Decompile.KindHost

/-!
# What the host has to know of a system call, in one word

While a kind runs the host asks before every system call what it may write, whether it leaves something outside of the guest's memory, and whether it is a call into another
program. `callEffect` answers with one word, so that asking costs no more than a call of a C function. It is no table of its own: `callEffect_writes` says that the word
means what `runtimeSpec` says, for every call.

The bits: 0: it is known what the call writes; 1: it leaves nothing outside of the guest's memory (`quiet`); 2: it is a call into another program. From 4 and from 16 on, 12 bits
for a range that it writes: the register with the address (0: no range), then 1 if the length is in a register, then that register or the length.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- A call that the host has to be told of, or that ends the program: it prints, sets return data or stops. -/
@[inline] def loud (h : UInt32) : Bool :=
  h == SYS_ABORT || h == SYS_SOL_PANIC || h == SYS_SOL_LOG || h == SYS_SOL_LOG_64 || h == SYS_SOL_LOG_COMPUTE_UNITS || h == SYS_SOL_LOG_PUBKEY || h == SYS_SOL_LOG_DATA ||
    h == SYS_SOL_SET_RETURN_DATA

/-- `n` bytes at the address in `r`; as many as `l` says. -/
@[inline] def rangeFixed (r n : UInt64) : UInt64 := r ||| (n <<< (4 : UInt64))
@[inline] def rangeUpTo (r l : UInt64) : UInt64 := r ||| (8 : UInt64) ||| (l <<< (4 : UInt64))
/-- A quiet call that writes these ranges. -/
@[inline] def writesTwo (a b : UInt64) : UInt64 := (3 : UInt64) ||| (a <<< (4 : UInt64)) ||| (b <<< (16 : UInt64))

set_option compiler.extract_closed false in
@[export trjitt_kind_call_effect]
def callEffect (h : UInt32) : UInt64 :=
  if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE || h == SYS_SOL_MEMSET then writesTwo (rangeUpTo 1 3) 0
  else if h == SYS_SOL_MEMCMP then writesTwo (rangeFixed 4 4) 0
  else if h == SYS_SOL_SHA256 then writesTwo (rangeFixed 3 32) 0
  else if h == SYS_SOL_CREATE_PROGRAM_ADDRESS then writesTwo (rangeFixed 4 32) 0
  else if h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then writesTwo (rangeFixed 4 32) (rangeFixed 5 1)
  else if h == SYS_SOL_GET_CLOCK_SYSVAR then writesTwo (rangeFixed 1 40) 0
  else if h == SYS_SOL_GET_RENT_SYSVAR then writesTwo (rangeFixed 1 24) 0
  else if h == SYS_SOL_GET_SYSVAR then writesTwo (rangeUpTo 2 4) 0
  else if h == SYS_SOL_GET_RETURN_DATA then writesTwo (rangeUpTo 1 2) (rangeFixed 3 32)
  else if h == SYS_SOL_GET_STACK_HEIGHT then 3
  else if h == 0xa22b9c85 || h == 0xd7449092 then 4
  else if loud h then 1
  else 0

/-! ## What the word means -/

/-- One range as the host reads it. -/
def rangePart (x : UInt64) : List Part :=
  if x &&& 7 = 0 then [] else if x &&& 8 = 0 then [.fixed (x &&& 7).toUInt8 (x >>> 4 &&& 255).toNat] else [.upTo (x &&& 7).toUInt8 (x >>> 4 &&& 255).toUInt8]

/-- The ranges; `none`: it may write anything. -/
def effectWrites (e : UInt64) : Option (List Part) := if e &&& 1 = 0 then none else some (rangePart (e >>> 4 &&& 4095) ++ rangePart (e >>> 16 &&& 4095))

/-- All calls that are known here. -/
def knownCalls : List UInt32 :=
  [SYS_ABORT, SYS_SOL_PANIC, SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS, SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_GET_CLOCK_SYSVAR,
   SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR, SYS_SOL_SHA256, SYS_SOL_SET_RETURN_DATA, SYS_SOL_GET_RETURN_DATA, SYS_SOL_LOG_PUBKEY, SYS_SOL_LOG_DATA, SYS_SOL_GET_STACK_HEIGHT,
   SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS, 0xa22b9c85, 0xd7449092]

theorem unknown_call {h : UInt32} (hn : h ∉ knownCalls) : callEffect h = 0 ∧ builtinWrites h = none ∧ loud h = false ∧ invokes.contains h = false := by
  have k : ∀ x ∈ knownCalls, (h == x) = false := fun x hx => beq_eq_false_iff_ne.mpr fun e => hn (e ▸ hx)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [callEffect, builtinWrites, loud, invokes, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    k SYS_ABORT (by decide), k SYS_SOL_PANIC (by decide), k SYS_SOL_LOG (by decide), k SYS_SOL_LOG_64 (by decide), k SYS_SOL_LOG_COMPUTE_UNITS (by decide), k SYS_SOL_MEMCPY (by decide), k SYS_SOL_MEMMOVE (by decide), k SYS_SOL_MEMSET (by decide), k SYS_SOL_MEMCMP (by decide), k SYS_SOL_GET_CLOCK_SYSVAR (by decide), k SYS_SOL_GET_RENT_SYSVAR (by decide), k SYS_SOL_GET_SYSVAR (by decide), k SYS_SOL_SHA256 (by decide), k SYS_SOL_SET_RETURN_DATA (by decide), k SYS_SOL_GET_RETURN_DATA (by decide), k SYS_SOL_LOG_PUBKEY (by decide), k SYS_SOL_LOG_DATA (by decide), k SYS_SOL_GET_STACK_HEIGHT (by decide), k SYS_SOL_CREATE_PROGRAM_ADDRESS (by decide), k SYS_SOL_TRY_FIND_PROGRAM_ADDRESS (by decide), k 0xa22b9c85 (by decide), k 0xd7449092 (by decide)]

/-- **The word says what the call writes**: what `runtimeSpec` says, which `builtin_obeys` proves of the runtime's calls. What a call into another program writes
is not on the caller's stack or heap by what a host promises, but the host does not count on that: the word says that it may be anything. -/
theorem callEffect_writes (W : Changes) (h : UInt32) : effectWrites (callEffect h) = if invokes.contains h then none else (runtimeSpec W).writes h := by
  have own : (if invokes.contains h then none else (runtimeSpec W).writes h) = if invokes.contains h then none else builtinWrites h := by
    cases hc : invokes.contains h <;> simp only [runtimeSpec, withCalls, builtinSpec, hc, Bool.false_eq_true, ↓reduceIte]
  rw [own]
  by_cases hk : h ∈ knownCalls
  · have : (knownCalls.all fun h => decide (effectWrites (callEffect h) = if invokes.contains h then none else builtinWrites h)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp this h hk)
  · obtain ⟨a, b, -, d⟩ := unknown_call hk
    rw [a, d, b]
    rfl

/-- **And whether it is quiet**: it is known what it writes, and it does not print, set return data, stop the program or call another one. -/
theorem callEffect_quiet (h : UInt32) : (callEffect h &&& 2 != 0) = ((builtinWrites h).isSome && !loud h) := by
  by_cases hk : h ∈ knownCalls
  · have : (knownCalls.all fun h => decide ((callEffect h &&& 2 != 0) = ((builtinWrites h).isSome && !loud h))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp this h hk)
  · obtain ⟨a, b, -, -⟩ := unknown_call hk
    rw [a, b]; rfl

/-- And whether it is a call into another program. -/
theorem callEffect_invokes (h : UInt32) : (callEffect h &&& 4 != 0) = invokes.contains h := by
  by_cases hk : h ∈ knownCalls
  · have : (knownCalls.all fun h => decide ((callEffect h &&& 4 != 0) = invokes.contains h)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp this h hk)
  · obtain ⟨a, -, -, d⟩ := unknown_call hk
    rw [a, d]; rfl

/-- What a call writes does not depend on the memory. -/
theorem writes_plain (W : Changes) (h : UInt32) (ps : List Part) (hw : (runtimeSpec W).writes h = some ps) : ps.all Part.plain = true := by
  simp only [runtimeSpec, withCalls, builtinSpec] at hw
  split at hw
  · cases hw
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hq
    rfl
  by_cases hk : h ∈ knownCalls
  · have : (knownCalls.all fun h => ((builtinWrites h).getD []).all Part.plain) = true := by decide +kernel
    have := List.all_eq_true.mp this h hk
    rw [hw] at this; exact this
  · obtain ⟨-, b, -, -⟩ := unknown_call hk
    rw [b] at hw; cases hw

/-! ## Quiet calls -/

/-- The return data and who set it are as before. -/
def DataSame (s : VmState) : StepOutcome → Prop
  | .cont z | .halt _ z => z.returnData = s.returnData ∧ z.returnProgramId = s.returnProgramId

theorem consume_data {s t : VmState} {k : UInt64} (h : consumeCu s k = some t) : t.returnData = s.returnData ∧ t.returnProgramId = s.returnProgramId := by
  unfold consumeCu at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem sysvarWrite_data (c : SyscallCfg) (s : VmState) (v : UInt64) (d : ByteArray) (r : UInt64) : DataSame s (sysvarWrite c s v d r) := by
  unfold sysvarWrite; split <;> exact ⟨rfl, rfl⟩

theorem DataSame.after {s t : VmState} (h : t.returnData = s.returnData ∧ t.returnProgramId = s.returnProgramId) : ∀ {o : StepOutcome}, DataSame t o → DataSame s o
  | .cont _, k => ⟨k.1.trans h.1, k.2.trans h.2⟩
  | .halt .., k => ⟨k.1.trans h.1, k.2.trans h.2⟩

/-- Every way through a handler ends with the state that came in or with one that has paid. -/
macro "same_data " s:ident : tactic => `(tactic| (repeat' split) <;> first
  | exact ⟨rfl, rfl⟩
  | (have h := consume_data ‹consumeCu $s _ = some _›; exact ⟨h.1, h.2⟩)
  | (have h := consume_data ‹consumeCu $s _ = some _›; have k := consume_data ‹consumeCu _ _ = some _›; exact ⟨k.1.trans h.1, k.2.trans h.2⟩)
  | (have h := consume_data ‹consumeCu $s _ = some _›; refine DataSame.after ?_ (sysvarWrite_data ..); exact ⟨h.1, h.2⟩))

theorem DataSame.ite {s : VmState} {p : Prop} [Decidable p] {x y : StepOutcome} (h : p → DataSame s x) (k : ¬ p → DataSame s y) : DataSame s (if p then x else y) := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact h hp
  · rw [ite_eq_right hp]; exact k hp

theorem feed_data (g : AgaveConfig) (b : ByteArray) (o : Nat) : ∀ (n i : Nat) (s : VmState) (a : Sha256State), match sha256FeedSlices g b o n i s a with
    | .ok (t, _) | .error (_, t) => t.returnData = s.returnData ∧ t.returnProgramId = s.returnProgramId
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, i, s, a => by
    unfold sha256FeedSlices
    dsimp only
    split
    · rename_i x _ _ e
      split at e
      · cases e
      · rename_i u hc
        have h := consume_data hc
        have k := feed_data g b o n (i + 1) u
        split at e
        · have k := k a; rw [e] at k; exact ⟨k.1.trans h.1, k.2.trans h.2⟩
        split at e
        · cases e
        · rename_i sb so _; have k := k (sha256UpdateSlice a sb so (readU64LE b (o + i * 16 + 8)).toNat); rw [e] at k; exact ⟨k.1.trans h.1, k.2.trans h.2⟩
    · rename_i x _ _ e
      split at e
      · cases e; exact ⟨rfl, rfl⟩
      · rename_i u hc
        have h := consume_data hc
        have k := feed_data g b o n (i + 1) u
        split at e
        · have k := k a; rw [e] at k; exact ⟨k.1.trans h.1, k.2.trans h.2⟩
        split at e
        · cases e; exact h
        · rename_i sb so _; have k := k (sha256UpdateSlice a sb so (readU64LE b (o + i * 16 + 8)).toNat); rw [e] at k; exact ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem typedSysvar_data (c : SyscallCfg) (id : ByteArray) (size n : Nat) (k : UInt64) (s : VmState) : DataSame s (typedSysvar c id size n k s) := by
  unfold typedSysvar
  cases hc : consumeCu s k with
  | none => exact ⟨rfl, rfl⟩
  | some t =>
    have h := consume_data hc
    dsimp only
    refine .ite (fun _ => h) fun _ => ?_
    cases c.sysvars.find id with
    | none => exact h
    | some d => exact .ite (fun _ => h) fun _ => .after h (sysvarWrite_data ..)

theorem getSysvar_data (c : SyscallCfg) (s : VmState) : DataSame s (getSysvar c s) := by
  unfold getSysvar
  dsimp only
  cases hc : consumeCu s (100 + memOpCuCost (s.getReg 4)) with
  | none => exact ⟨rfl, rfl⟩
  | some t =>
    have h := consume_data hc
    dsimp only
    refine .ite (fun _ => h) fun _ => .ite (fun _ => h) fun _ => ?_
    split
    · exact h
    refine .ite (fun _ => h) fun _ => ?_
    split
    · exact .after h (sysvarWrite_data ..)
    · exact .ite (fun _ => .after h (sysvarWrite_data ..)) fun _ => .after h (sysvarWrite_data ..)

theorem pda_data (c : SyscallCfg) (h : UInt32) (s : VmState) : DataSame s (handlePdaSyscall c h s) := by
  unfold handlePdaSyscall
  dsimp only
  same_data s
theorem mainnet_data (c : SyscallCfg) {h : UInt32} (hq : (h == SYS_SOL_SET_RETURN_DATA) = false) (s : VmState) : DataSame s (handleMainnetSyscall c h s) := by
  unfold handleMainnetSyscall
  dsimp only
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun e => by rw [hq] at e; cases e) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => ?_) fun _ => ?_
  · split
    · exact ⟨rfl, rfl⟩
    split
    · exact ⟨rfl, rfl⟩
    rename_i t ht
    have h1 := consume_data ht
    split
    · exact h1
    split
    · exact h1
    split
    · exact h1
    rename_i b o _ _
    have k := feed_data c.vm b o (s.getReg 2).toNat 0 t sha256Init
    split
    · rename_i e; rw [e] at k; exact ⟨k.1.trans h1.1, k.2.trans h1.2⟩
    · rename_i e; rw [e] at k
      split <;> exact ⟨k.1.trans h1.1, k.2.trans h1.2⟩
  · unfold handleSysvarSyscall
    split; · exact typedSysvar_data ..
    split; · exact typedSysvar_data ..
    split; · exact getSysvar_data ..
    exact pda_data ..

/-- **A quiet call leaves the return data alone**, whether it goes on or stops. That it prints nothing is `callEffect_quiet`. -/
theorem quiet_data (c : SyscallCfg) {h : UInt32} (hq : (callEffect h &&& 2 != 0) = true) (s : VmState) : DataSame s (solanaBuiltinSyscallHandler c h s) := by
  have hl : loud h = false := by
    rw [callEffect_quiet, Bool.and_eq_true] at hq; simpa using hq.2
  have hn : (h == SYS_SOL_SET_RETURN_DATA) = false := by
    unfold loud at hl; rw [Bool.or_eq_false_iff] at hl; exact hl.2
  unfold solanaBuiltinSyscallHandler
  dsimp only
  refine .ite (fun _ => ⟨rfl, rfl⟩) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  refine .ite (fun _ => by same_data s) fun _ => ?_
  exact mainnet_data c hn s

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.callEffect_writes
#trjitt_verify_axioms Trjitt.Decompile.Kind.callEffect_quiet
#trjitt_verify_axioms Trjitt.Decompile.Kind.callEffect_invokes
#trjitt_verify_axioms Trjitt.Decompile.Kind.quiet_data
