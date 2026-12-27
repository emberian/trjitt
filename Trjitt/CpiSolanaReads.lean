-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CpiSolana
import Trjitt.CallReads
import Trjitt.InnerReads
import Trjitt.Decompile.FissionTapeProgram
import Trjitt.Decompile.ChunkReadsSound

/-!
# What Solana's runtime reads of a program that calls another

`RuntimeLike` (`InnerReads.lean`) for the runtime of `CpiSolana.lean`, with marks as fine as what is looked at. `solanaCallView` lists them, for `sol_invoke_signed_rust` and `sol_invoke_signed_c`:

| | |
|---|---|
| `askReads` | To start: the slices that `parseCall` asks for (instruction, list of accounts, account records, the pointers and lengths behind them, seeds), the instruction's data, and how long the accounts are. For a call of the System program also the lamports, owners and lengths that its instruction looks at. |
| `source` | A byte of the called program's input that shows an account comes from the byte of the caller's input that shows the same byte of the same account. **It counts as read only if the called program, or one that it calls, reads it.** |
| `backReads` | To finish: how long the accounts were. |
| `answerWrites`, `backWrites` | What is stored in the caller: the bytes that the called program stored to, zeros behind the new end of an account, and the lengths in the account records. |

* `cpiSolana_runtimeLike`: the runtime keeps the promise. The invocations of the two runs are the same but for their accounts, which may differ in every byte (`Same`). What is asked of an invocation is that
  its input shows its accounts whole (`Whole`), and `layOut` makes no other inputs (`whole_layOut`, `started`).
* `cpiSolana_chunk_commit_sound`: `chunk_commit_vm_run_sound` for it, from the masks of accounts to the block, with nothing left to promise of the runtime.

`Quest` is how the reads of `parseCall` are had without writing it again: it runs on questions, and `parseCall_is` says that their answers give the call. The padding in account records is in the slices and so counts as read.
`CpiSolanaReadsWitness.lean` has two programs for which all premises hold.
-/

namespace Trjitt.CpiSolanaReads
open Sbpf SvmSyscalls RunReads CpiSolana
open Cpi (Runtime Left Ask cpi enough)
open Decompile.FissionCert hiding Look Ended Result

set_option autoImplicit false

/-! ## 1. The questions of a call -/

/-- **What a computation asks of the caller**: slices of its memory, and how long accounts are. -/
inductive Quest (α : Type) where
  | done (a : α)
  | fail
  | slice (v l : UInt64) (k : ByteArray → Quest α)
  | len (t : Nat) (k : Nat → Quest α)

namespace Quest
variable {α β : Type}

def bind : Quest α → (α → Quest β) → Quest β
  | .done a, f => f a
  | .fail, _ => .fail
  | .slice v l k, f => .slice v l fun b => (k b).bind f
  | .len t k, f => .len t fun n => (k n).bind f

instance : Monad Quest where
  pure := .done
  bind := bind

variable (rd : UInt64 → UInt64 → Option ByteArray) (ln : Nat → Nat)

/-- The outcome, with the answers of `rd` and `ln`. -/
def run : Quest α → Option α
  | .done a => some a
  | .fail => none
  | .slice v l k => (rd v l).bind fun b => (k b).run
  | .len t k => (k (ln t)).run

/-- The slices that were asked for. -/
def slices : Quest α → List (UInt64 × UInt64)
  | .done _ | .fail => []
  | .slice v l k => (v, l) :: match rd v l with
    | some b => (k b).slices
    | none => []
  | .len t k => (k (ln t)).slices

/-- The accounts whose lengths were. -/
def lens : Quest α → List Nat
  | .done _ | .fail => []
  | .slice v l k => match rd v l with
    | some b => (k b).lens
    | none => []
  | .len t k => t :: (k (ln t)).lens

variable {rd ln}

theorem run_slice (v l : UInt64) (k : ByteArray → Quest α) : (slice v l k).run rd ln = (rd v l).bind fun b => (k b).run rd ln := rfl

/-- With the same answers to what was asked the outcome is the same. -/
theorem run_same {rd' : UInt64 → UInt64 → Option ByteArray} {ln' : Nat → Nat} : ∀ (x : Quest α), (∀ q ∈ x.slices rd ln, rd' q.1 q.2 = rd q.1 q.2) → (∀ t ∈ x.lens rd ln, ln' t = ln t) → x.run rd' ln' = x.run rd ln
  | .done _, _, _ | .fail, _, _ => rfl
  | .slice v l k, h1, h2 => by
    have e : rd' v l = rd v l := h1 (v, l) (by unfold slices; exact List.mem_cons_self ..)
    rw [run_slice, run_slice, e]
    cases hb : rd v l with
    | none => rfl
    | some b =>
      exact run_same (k b) (fun q hq => h1 q (by unfold slices; rw [hb]; exact List.mem_cons_of_mem _ hq)) fun t ht => h2 t (by unfold lens; rw [hb]; exact ht)
  | .len t k, h1, h2 => by
    have e : ln' t = ln t := h2 t (by unfold lens; exact List.mem_cons_self ..)
    show (k (ln' t)).run rd' ln' = (k (ln t)).run rd ln
    rw [e]
    exact run_same (k (ln t)) (fun q hq => h1 q (by unfold slices; exact hq)) fun u hu => h2 u (by unfold lens; exact List.mem_cons_of_mem _ hu)

theorem trace_same {rd : UInt64 → UInt64 → Option ByteArray} {ln ln' : Nat → Nat} : ∀ (x : Quest α), (∀ t ∈ x.lens rd ln, ln' t = ln t) → x.slices rd ln' = x.slices rd ln ∧ x.lens rd ln' = x.lens rd ln
  | .done _, _ | .fail, _ => ⟨rfl, rfl⟩
  | .slice v l k, h => by
    unfold slices lens
    unfold lens at h
    cases hb : rd v l with
    | none => exact ⟨rfl, rfl⟩
    | some b => rw [hb] at h; exact ⟨congrArg _ (trace_same (k b) h).1, (trace_same (k b) h).2⟩
  | .len t k, h => by
    unfold lens at h
    unfold slices lens
    rw [h t (List.mem_cons_self ..)]
    have g := trace_same (k (ln t)) fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨g.1, congrArg _ g.2⟩

theorem run_bind (f : α → Quest β) : ∀ x : Quest α, (x.bind f).run rd ln = (x.run rd ln).bind fun a => (f a).run rd ln
  | .done _ | .fail => rfl
  | .slice v l k => by
    show ((rd v l).bind fun b => ((k b).bind f).run rd ln) = ((rd v l).bind fun b => (k b).run rd ln).bind _
    cases rd v l with
    | none => rfl
    | some b => exact run_bind f (k b)
  | .len t k => run_bind f (k (ln t))

theorem lens_slice (v l : UInt64) (k : ByteArray → Quest α) : (slice v l k).lens rd ln = match rd v l with | some b => (k b).lens rd ln | none => [] := by rw [lens]
theorem lens_len (t : Nat) (k : Nat → Quest α) : (len t k).lens rd ln = t :: (k (ln t)).lens rd ln := by rw [lens]

theorem lens_bind (f : α → Quest β) {u : Nat} : ∀ x : Quest α, u ∈ (x.bind f).lens rd ln → u ∈ x.lens rd ln ∨ ∃ a, x.run rd ln = some a ∧ u ∈ (f a).lens rd ln
  | .done a, h => .inr ⟨a, rfl, h⟩
  | .fail, h => by cases h
  | .slice v l k, h => by
    rw [show (slice v l k).bind f = slice v l fun b => (k b).bind f from rfl, lens_slice] at h
    rw [lens_slice, run_slice]
    cases hb : rd v l with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; exact lens_bind f (k b) h
  | .len t k, h => by
    rw [show (len t k).bind f = len t fun n => (k n).bind f from rfl, lens_len] at h
    rw [lens_len]
    rcases List.mem_cons.mp h with h | h
    · exact .inl (h ▸ List.mem_cons_self ..)
    · exact (lens_bind f (k (ln t)) h).imp_left (List.mem_cons_of_mem _)

/-- It asks for no length. -/
def Quiet : Quest α → Prop
  | .done _ | .fail => True
  | .slice _ _ k => ∀ b, (k b).Quiet
  | .len _ _ => False

theorem Quiet.bind {f : α → Quest β} (hf : ∀ a, (f a).Quiet) : ∀ {x : Quest α}, x.Quiet → (x.bind f).Quiet
  | .done a, _ => hf a
  | .fail, _ => trivial
  | .slice _ _ _, h => fun b => Quiet.bind hf (h b)
  | .len _ _, h => h.elim

theorem Quiet.lens {u : Nat} : ∀ {x : Quest α}, x.Quiet → u ∉ x.lens rd ln
  | .done _, _, h | .fail, _, h => by cases h
  | .slice v l k, hq, h => by
    unfold Quest.lens at h
    cases hb : rd v l with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; exact Quiet.lens (hq b) h
  | .len _ _, hq, _ => hq

end Quest

/-! The seeds, as `signersOf` reads them. -/

def seedsQ (D : ByteArray) : Nat → Nat → ByteArray → Quest ByteArray
  | 0, _, acc => .done acc
  | k + 1, i, acc => if u64 D (i * 16 + 8) ≤ 32 then .slice (u64 D (i * 16)) (u64 D (i * 16 + 8)) fun b => seedsQ D k (i + 1) (acc ++ b) else .fail

def signerQ (self D : ByteArray) (i : Nat) : Quest ByteArray :=
  if u64 D (i * 16 + 8) ≤ 16 then
    .slice (u64 D (i * 16)) (u64 D (i * 16 + 8) * 16) fun S => (seedsQ S (u64 D (i * 16 + 8)).toNat 0 .empty).bind fun sd =>
      match signerOf sd self with
      | some h => .done h
      | none => .fail
  else .fail

def signersQ (self D : ByteArray) : Nat → Nat → Quest (List ByteArray)
  | 0, _ => .done []
  | k + 1, i => (signerQ self D i).bind fun h => (signersQ self D k (i + 1)).bind fun l => .done (h :: l)

section
variable {rd : UInt64 → UInt64 → Option ByteArray} {ln : Nat → Nat}

theorem seedsQ_run (D : ByteArray) : ∀ (k i : Nat) (acc : ByteArray), (seedsQ D k i acc).run rd ln = seedBytes rd D k i acc
  | 0, _, _ => rfl
  | k + 1, i, acc => by
    unfold seedsQ seedBytes
    split
    · rw [Quest.run_slice]
      cases rd (u64 D (i * 16)) (u64 D (i * 16 + 8)) with
      | none => rfl
      | some b => exact seedsQ_run D k (i + 1) (acc ++ b)
    · rfl

theorem signerQ_run (self D : ByteArray) (i : Nat) : (signerQ self D i).run rd ln = signerAt rd self D i := by
  unfold signerQ signerAt
  split
  · rw [Quest.run_slice]
    refine congrArg _ (funext fun S => ?_)
    rw [Quest.run_bind, seedsQ_run]
    refine congrArg _ (funext fun sd => ?_)
    generalize signerOf sd self = o
    cases o <;> rfl
  · rfl

theorem signersQ_run (self D : ByteArray) : ∀ (k i : Nat), (signersQ self D k i).run rd ln = signersOf rd self D k i
  | 0, _ => rfl
  | k + 1, i => by
    unfold signersQ signersOf
    rw [Quest.run_bind, signerQ_run]
    refine congrArg _ (funext fun h => ?_)
    rw [Quest.run_bind, signersQ_run self D k (i + 1)]
    cases signersOf rd self D k (i + 1) <;> rfl

end

theorem seedsQ_quiet (D : ByteArray) : ∀ (k i : Nat) (acc : ByteArray), (seedsQ D k i acc).Quiet
  | 0, _, _ => trivial
  | k + 1, i, acc => by
    unfold seedsQ
    split
    · exact fun b => seedsQ_quiet D k (i + 1) (acc ++ b)
    · trivial

theorem signersQ_quiet (self D : ByteArray) : ∀ (k i : Nat), (signersQ self D k i).Quiet
  | 0, _ => trivial
  | k + 1, i => by
    unfold signersQ
    refine .bind (fun h => .bind (fun _ => by trivial) (signersQ_quiet self D k (i + 1))) ?_
    unfold signerQ
    split
    · refine fun S => .bind (fun sd => ?_) (seedsQ_quiet ..)
      generalize signerOf sd self = o
      cases o <;> trivial
    · trivial

/-- The account has a place of its own in the input. -/
def Slotted (L : Lay) (t : Nat) : Prop := ∃ s ∈ L.slots.toList, s.dup = none ∧ s.use.t = t

def slotted (L : Lay) (t : Nat) : Bool := L.slots.toList.any fun s => s.dup.isNone && s.use.t = t

theorem slotted_iff {L : Lay} {t : Nat} : slotted L t = true ↔ Slotted L t := by
  simp only [slotted, Slotted, List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq]

/-- `machineLook`, as questions. -/
def questLook (T : Shape) (K : Mem) (L : Lay) : Decompile.FissionCert.Look Quest where
  slice p n := .slice p n .done
  records sz keep p n := .slice p n fun b => .done (dropPad sz keep b)
  acct p := .slice p 32 fun b => match findKey T K (L.slots.toList.map (·.use.t)) b with
    | some t => .done t
    | none => .fail
  signers self S n := (signersQ self S n 0).bind fun _ => .done ()
  signed self S n t := (signersQ self S n 0).bind fun l => .done (l.any fun b => (List.range 32).all fun j => keyOf T K t j = b.get! j)
  len t := if slotted L t then .len t .done else .fail
  no _ := .fail

/-- `x` comes to `y`, what it comes to is as `φ` says, and it asks only for the lengths of accounts that `L` has. -/
structure Is {α : Type} (L : Lay) (rd : UInt64 → UInt64 → Option ByteArray) (ln : Nat → Nat) (φ : α → Prop) (x : Quest α) (y : Option α) : Prop where
  run : x.run rd ln = y
  post : ∀ a, y = some a → φ a
  asks : ∀ u ∈ x.lens rd ln, Slotted L u

section
variable {α β : Type} {L : Lay} {rd : UInt64 → UInt64 → Option ByteArray} {ln : Nat → Nat} {φ : α → Prop} {ψ : β → Prop}

theorem Is.pure {a : α} (h : φ a) : Is L rd ln φ (Pure.pure a) (Pure.pure a) := ⟨rfl, fun _ e => (by cases e; exact h), fun _ h => (by cases h)⟩
theorem Is.no : Is L rd ln φ .fail none := ⟨rfl, fun _ e => (by cases e), fun _ h => (by cases h)⟩
theorem Is.bind {x : Quest α} {y : Option α} {f : α → Quest β} {g : α → Option β} (h : Is L rd ln φ x y) (k : ∀ a, φ a → Is L rd ln ψ (f a) (g a)) : Is L rd ln ψ (x >>= f) (y >>= g) := by
  have e : (x >>= f).run rd ln = (x.run rd ln).bind fun a => (f a).run rd ln := Quest.run_bind f x
  obtain ⟨h1, h2, h3⟩ := h
  have ask : ∀ u ∈ (x >>= f).lens rd ln, Slotted L u := fun u hu => by
    rcases Quest.lens_bind f x hu with g | ⟨a, ha, g⟩
    · exact h3 u g
    · exact (k a (h2 a (h1.symm.trans ha))).asks u g
  rw [h1] at e
  cases y with
  | none => exact ⟨e, fun _ e => (by cases e), ask⟩
  | some a => exact ⟨e.trans (k a (h2 a rfl)).run, (k a (h2 a rfl)).post, ask⟩
theorem Is.ite {c : Prop} [Decidable c] {x y : Quest α} {x' y' : Option α} (h : Is L rd ln φ x x') (k : Is L rd ln φ y y') : Is L rd ln φ (if c then x else y) (if c then x' else y') := by
  split
  · exact h
  · exact k
theorem Is.any {x : Quest α} {y : Option α} (hq : x.Quiet) (h : x.run rd ln = y) : Is L rd ln (fun _ => True) x y := ⟨h, fun _ _ => trivial, fun _ g => (hq.lens g).elim⟩
end

section
variable {T : Shape} {K M : Mem} {L : Lay} {cfg : AgaveConfig} {g : GuestMem}

local notation "Q" => questLook T K L
local notation "R" => machineLook T K L cfg M g
local notation "Eq'" => Is L (readGuestSlice cfg g) (lenOf M)

theorem slice_is (p n : UInt64) : Eq' (fun _ => True) ((Q).slice p n) ((R).slice p n) := by
  refine .any (fun _ => by trivial) ?_
  show ((readGuestSlice cfg g p n).bind fun b => some b) = readGuestSlice cfg g p n
  cases readGuestSlice cfg g p n <;> rfl

theorem records_is (sz keep : Nat) (p n : UInt64) : Eq' (fun _ => True) ((Q).records sz keep p n) ((R).records sz keep p n) := by
  refine .any (fun _ => by trivial) ?_
  show ((readGuestSlice cfg g p n).bind fun b => some (dropPad sz keep b)) = (readGuestSlice cfg g p n).map (dropPad sz keep)
  cases readGuestSlice cfg g p n <;> rfl

theorem acct_is (p : UInt64) : Eq' (fun _ => True) ((Q).acct p) ((R).acct p) := by
  refine .any (fun b => ?_) ?_
  · dsimp only
    generalize findKey T K (L.slots.toList.map (·.use.t)) b = o
    cases o <;> trivial
  refine (Quest.run_slice _ _ _).trans (congrArg _ (funext fun b => ?_))
  generalize findKey T K (L.slots.toList.map (·.use.t)) b = o
  cases o <;> rfl

theorem signers_is (self S : ByteArray) (n : Nat) : Eq' (fun _ => True) ((Q).signers self S n) ((R).signers self S n) := by
  refine .any (.bind (fun _ => by trivial) (signersQ_quiet ..)) ?_
  show Quest.run _ _ ((signersQ self S n 0).bind fun _ => .done ()) = (signersOf (readGuestSlice cfg g) self S n 0).map fun _ => ()
  rw [Quest.run_bind, signersQ_run]
  cases signersOf (readGuestSlice cfg g) self S n 0 <;> rfl

theorem signed_is (self S : ByteArray) (n t : Nat) : Eq' (fun _ => True) ((Q).signed self S n t) ((R).signed self S n t) := by
  refine .any (.bind (fun _ => by trivial) (signersQ_quiet ..)) ?_
  show Quest.run _ _ ((signersQ self S n 0).bind fun l => .done (l.any fun b => (List.range 32).all fun j => keyOf T K t j = b.get! j)) = (signersOf (readGuestSlice cfg g) self S n 0).map _
  rw [Quest.run_bind, signersQ_run]
  cases signersOf (readGuestSlice cfg g) self S n 0 <;> rfl

theorem len_is {t : Nat} (h : Slotted L t) : Eq' (fun _ => True) ((Q).len t) ((R).len t) := by
  have e : (Q).len t = .len t .done := ite_eq_left (slotted_iff.mpr h)
  rw [e]
  exact ⟨rfl, fun _ _ => trivial, fun u hu => by rw [List.mem_singleton.mp hu]; exact h⟩

theorem req_is (p : Bool) (w : String) : Eq' (fun _ => True) (req (Q) p w) (req (R) p w) := .ite (.pure trivial) .no

theorem infoOf_is (rust : Bool) (I : ByteArray) (at' a dlen : UInt64) : ∀ (k i : Nat), Eq' (fun _ => True) (infoOf (Q) rust I at' a dlen k i) (infoOf (R) rust I at' a dlen k i)
  | 0, _ => .no
  | k + 1, i => by
    unfold infoOf
    dsimp only
    refine .ite (infoOf_is rust I at' a dlen k (i + 1)) (.ite ?_ ?_)
    · exact .bind (slice_is _ _) fun _ _ => .bind (slice_is _ _) fun _ _ => .bind (req_is _ _) fun _ _ => .pure trivial
    · exact .bind (req_is _ _) fun _ _ => .pure trivial

theorem metasOf_is (rust : Bool) (I : ByteArray) (nI : Nat) (iAt mAt : UInt64) (self S : ByteArray) (nS : Nat) : ∀ (k i : Nat) (acc : List (Use × UInt64 × Nat)), (∀ x ∈ acc, Slotted L x.1.t) →
    Eq' (fun l => ∀ x ∈ l, Slotted L x.1.t) (metasOf (Q) L rust I nI iAt mAt self S nS k i acc) (metasOf (R) L rust I nI iAt mAt self S nS k i acc)
  | 0, _, _, h => .pure h
  | k + 1, i, acc, h => by
    unfold metasOf
    dsimp only
    refine .bind (φ := fun _ => True) (.ite (.bind (slice_is _ _) fun _ _ => .pure trivial) (.bind (slice_is _ _) fun _ _ => .pure trivial)) fun q _ => ?_
    obtain ⟨kp, sg, wr⟩ := q
    dsimp only
    refine .bind (req_is _ _) fun _ _ => .bind (acct_is _) fun t _ => ?_
    cases hs : (L.slots.toList.filter fun s => decide (s.use.t = t)).find? (fun s => s.dup.isNone) with
    | none => exact .no
    | some s =>
      have st : Slotted L t := by
        have h1 := List.find?_some hs
        have h2 := List.mem_filter.mp (List.mem_of_find?_eq_some hs)
        exact ⟨s, h2.1, Option.isNone_iff_eq_none.mp h1, by simpa using h2.2⟩
      have more : ∀ (b : UInt64) (dl : Nat), ∀ x ∈ acc ++ [((⟨t, sg = 1, wr = 1⟩ : Use), b, dl)], Slotted L x.1.t := fun b dl x hx => by
        rcases List.mem_append.mp hx with g | g
        · exact h x g
        · rw [List.mem_singleton.mp g]; exact st
      dsimp only
      exact .bind (req_is _ _) fun _ _ => .ite
        (.bind (φ := fun _ => True) (.pure trivial) fun _ _ => .bind (req_is _ _) fun _ _ => .bind (len_is st) fun _ _ => .bind (infoOf_is _ _ _ _ _ _ _) fun _ _ => metasOf_is rust I nI iAt mAt self S nS k (i + 1) _ (more _ _))
        (.bind (signed_is _ _ _ _) fun _ _ => .bind (req_is _ _) fun _ _ => .bind (len_is st) fun _ _ => .bind (infoOf_is _ _ _ _ _ _ _) fun _ _ => metasOf_is rust I nI iAt mAt self S nS k (i + 1) _ (more _ _))

/-- What is so of every call that `parseCall` gives: its accounts have a place in the caller's input, and lengths go back for accounts of the call. -/
def Placed (L : Lay) (k : Call) : Prop := (∀ u ∈ k.uses, Slotted L u.t) ∧ ∀ q ∈ k.back, ∃ u ∈ k.uses, u.t = q.1

theorem parseCall_is (rust : Bool) (r1 r2 r3 r4 r5 : UInt64) : Eq' (Placed L) (parseCall (Q) T L rust r1 r2 r3 r4 r5) (parseCall (R) T L rust r1 r2 r3 r4 r5) := by
  unfold parseCall
  refine .bind (req_is _ _) fun _ _ => ?_
  cases (T.acct L.pid).key with
  | none => exact .no
  | some self =>
    refine .bind (slice_is _ _) fun S _ => .bind (signers_is _ _ _) fun _ _ => .bind (slice_is _ _) fun hd _ => ?_
    dsimp only
    refine .bind (req_is _ _) fun _ _ => .bind (records_is _ _ _ _) fun I _ => .bind (acct_is _) fun pid _ => .bind (req_is _ _) fun _ _ =>
      .bind (metasOf_is _ _ _ _ _ _ _ _ _ _ _ (fun _ h => by cases h)) fun l hl => .pure ⟨fun u hu => ?_, fun q hq => ?_⟩
    · dsimp only [merge] at hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact hl x hx
    · obtain ⟨⟨x, u⟩, h1, h2⟩ := List.mem_filterMap.mp hq
      dsimp only at h2
      split at h2
      · cases h2; exact ⟨u, (List.of_mem_zip h1).2, rfl⟩
      · cases h2

end

/-! ## 2. Where an account's bytes are in the caller -/

theorem readM_same {A B : Mem} {a : Nat} (h : ∀ i, i < 8 → A (a + i) = B (a + i)) : readM A a .b8 = readM B a .b8 := by
  unfold readM
  rw [show A a = B a from h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem len_same {A B : Mem} {t : Nat} (h : ∀ i, i < 8 → A (metaAt t + 32 + i) = B (metaAt t + 32 + i)) : lenOf A t = lenOf B t := congrArg UInt64.toNat (readM_same h)

/-- An input shows each byte of the accounts in one place. -/
theorem lay_pos {f : Frame} (hf : f.Ok) {a j : Nat} (h : f.lay j = some a) : f.pos a = some j := by
  cases hp : f.pos a with
  | none => exact absurd h (pos_none hp j)
  | some i =>
    obtain ⟨s, hs, h1, h2, h3⟩ := lay_span h
    obtain ⟨r, hr, g1, g2, g3⟩ := lay_span (pos_lay hf hp)
    by_cases e : s = r
    · subst e; congr 1; omega
    · have := List.Pairwise.forall_of_forall_of_flip (R := fun s r : Span => s = r ∨ s.at' + s.len ≤ r.at' ∨ r.at' + r.len ≤ s.at') (fun _ _ => .inl rfl)
        (hf.2.1.imp fun h => .inr h.2) (hf.2.1.imp fun h => .inr h.2.symm) hs hr
      rcases this with h | h | h <;> first | exact absurd h e | omega

theorem lay_bound {f : Frame} (hf : f.Ok) {a j : Nat} (h : f.lay j = some a) : j < f.base.size := by
  obtain ⟨s, hs, h1, h2, -⟩ := lay_span h
  have := hf.1 s hs
  omega

theorem pos_of_span {f : Frame} {s : Span} (hs : s ∈ f.spans.toList) {a : Nat} (h1 : s.at' ≤ a) (h2 : a < s.at' + s.len) : ∃ j, f.pos a = some j := by
  unfold Frame.pos
  cases hf : f.spans.find? fun s => s.at' ≤ a ∧ a < s.at' + s.len with
  | none =>
    rw [← Array.find?_toList, List.find?_eq_none] at hf
    exact absurd (by simpa using ⟨h1, h2⟩) (hf s hs)
  | some r => exact ⟨_, rfl⟩

/-- Byte `a` belongs to an account that the input `L` has: its address, owner, length, lamports or data. -/
def Shown (T : Shape) (L : Lay) (a : Nat) : Prop := ∃ t, Slotted L t ∧
  ((T.acct t).key = none ∧ keyAt t ≤ a ∧ a < keyAt t + 32 ∨ metaAt t ≤ a ∧ a < metaAt t + 40 ∨ t * 2 ^ 24 ≤ a ∧ a < t * 2 ^ 24 + 8 + L.roomOf t)

variable {t : Transaction}

/-- **The input of an invocation shows its accounts whole.** So it is for every program that the runtime starts (`whole_layOut`). -/
structure Whole (c : Invocation t) : Prop where
  ok : c.frame.Ok
  shows : ∀ a, Shown t.shape c.lay a → ∃ j, c.frame.pos a = some j

/-- **What an invocation of the turn is to one of the early run**: the same program, input and callers. The accounts may differ in every byte. -/
def Same (c e : Invocation t) : Prop := Whole c ∧ ∃ A, e = { c with accounts := A }

/-- The bytes `[a, a + n)` of the accounts, where the caller has them. -/
def Held (c : Invocation t) (a n : Nat) (p : Spot) : Prop := ∃ k j, k < n ∧ c.frame.pos (a + k) = some j ∧ p = .flat .input j

section
variable {c : Invocation t} {A : Mem} {m n : GuestMem}

theorem left_at {a j : Nat} (h : c.frame.pos a = some j) (b : ByteArray) : c.left b a = b.get! j := by
  show (match c.frame.pos a with | some j => b.get! j | none => c.accounts a) = _
  rw [h]

theorem left_same {a j : Nat} (h : c.frame.pos a = some j) (e : byteAt m (.flat .input j) = byteAt n (.flat .input j)) :
    c.left m.input.data a = Invocation.left { c with accounts := A } n.input.data a := by
  rw [left_at h, left_at (c := { c with accounts := A }) h]; exact e

/-- What is held and the same in both callers is the same in the accounts as they left them. -/
theorem held_same {a k : Nat} (hs : ∀ i, i < k → ∃ j, c.frame.pos (a + i) = some j) (h : ∀ p, Held c a k p → byteAt m p = byteAt n p) {i : Nat} (hi : i < k) :
    c.left m.input.data (a + i) = Invocation.left { c with accounts := A } n.input.data (a + i) := by
  obtain ⟨j, hj⟩ := hs i hi
  exact left_same hj (h _ ⟨i, j, hi, hj, rfl⟩)

theorem Whole.owner (h : Whole c) {u : Nat} (hu : Slotted c.lay u) {i : Nat} (hi : i < 32) : ∃ j, c.frame.pos (metaAt u + i) = some j := h.shows _ ⟨u, hu, .inr (.inl ⟨by omega, by omega⟩)⟩
theorem Whole.len (h : Whole c) {u : Nat} (hu : Slotted c.lay u) {i : Nat} (hi : i < 8) : ∃ j, c.frame.pos (metaAt u + 32 + i) = some j := h.shows _ ⟨u, hu, .inr (.inl ⟨by omega, by omega⟩)⟩
theorem Whole.lam (h : Whole c) {u : Nat} (hu : Slotted c.lay u) {i : Nat} (hi : i < 8) : ∃ j, c.frame.pos (u * 2 ^ 24 + i) = some j := h.shows _ ⟨u, hu, .inr (.inr ⟨by omega, by omega⟩)⟩

theorem lenOf_same (hw : Whole c) {u : Nat} (hu : Slotted c.lay u) (h : ∀ p, Held c (metaAt u + 32) 8 p → byteAt m p = byteAt n p) :
    lenOf (c.left m.input.data) u = lenOf (Invocation.left { c with accounts := A } n.input.data) u := len_same fun _ hi => held_same (fun _ g => hw.len hu g) h hi

end

/-! ### The input of a program that is called -/

/-- Every use has a place of its own or repeats one that has. -/
theorem placed_uses (len : Nat → Nat) : ∀ (us : List Use) (o : Nat) (d : List Slot), (∀ s ∈ d, ∃ r ∈ d, r.dup = none ∧ r.use.t = s.use.t) →
    (∀ s ∈ (placeUses len us o d).1, s ∈ d ∨ s.use ∈ us) ∧ (∀ s ∈ d, s ∈ (placeUses len us o d).1) ∧ ∀ u ∈ us, ∃ r ∈ (placeUses len us o d).1, r.dup = none ∧ r.use.t = u.t
  | [], _, _, _ => ⟨fun _ h => .inl h, fun _ h => h, fun _ h => by cases h⟩
  | u :: us, o, d, hd => by
    have step : ∀ (o' : Nat) (x : Slot), x.use = u → (x.dup = none ∨ ∃ r ∈ d, r.use.t = u.t) → let q := placeUses len us o' (d ++ [x])
        (∀ s ∈ q.1, s ∈ d ∨ s.use ∈ u :: us) ∧ (∀ s ∈ d, s ∈ q.1) ∧ ∀ v ∈ u :: us, ∃ r ∈ q.1, r.dup = none ∧ r.use.t = v.t := by
      intro o' x hx hf q
      have own : ∃ r ∈ d ++ [x], r.dup = none ∧ r.use.t = u.t := by
        rcases hf with h | ⟨r, hr, h⟩
        · exact ⟨x, List.mem_append_right _ (List.mem_singleton_self x), h, by rw [hx]⟩
        · obtain ⟨r', h1, h2, h3⟩ := hd r hr
          exact ⟨r', List.mem_append_left _ h1, h2, h3.trans h⟩
      obtain ⟨g1, g2, g3⟩ := placed_uses len us o' (d ++ [x]) fun s hs => by
        rcases List.mem_append.mp hs with h | h
        · obtain ⟨r, h1, h2⟩ := hd s h; exact ⟨r, List.mem_append_left _ h1, h2⟩
        · rw [List.mem_singleton.mp h, hx]; exact own
      refine ⟨fun s hs => ?_, fun s hs => g2 s (List.mem_append_left _ hs), fun v hv => ?_⟩
      · rcases g1 s hs with h | h
        · rcases List.mem_append.mp h with h | h
          · exact .inl h
          · rw [List.mem_singleton.mp h, hx]; exact .inr (List.mem_cons_self ..)
        · exact .inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hv with rfl | h
        · obtain ⟨r, h1, h2⟩ := own; exact ⟨r, g2 r h1, h2⟩
        · exact g3 v h
    unfold placeUses
    split
    · rename_i i hi
      obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      exact step _ _ rfl (.inr ⟨d[i], List.getElem_mem h1, by simpa using h2⟩)
    · exact step _ _ rfl (.inl rfl)

section
variable {T : Shape} {ln lim : Nat → Nat} {uses : List Use} {pid prog : Nat} {v : Version} {n : Nat}

local notation "LL" => layOut T ln lim uses pid prog v n

theorem layOut_slots : (LL).slots.toList = (placeUses ln uses 8 []).1 := rfl
theorem layOut_spans : (LL).frame.spans.toList = (placeUses ln uses 8 []).1.flatMap (spansOf T lim) := rfl

theorem layOut_slotted {u : Nat} : Slotted (LL) u ↔ ∃ x ∈ uses, x.t = u := by
  obtain ⟨h1, -, h3⟩ := placed_uses ln uses 8 [] (fun _ h => by cases h)
  unfold Slotted
  rw [layOut_slots]
  constructor
  · rintro ⟨s, hs, -, rfl⟩
    exact ⟨s.use, (h1 s hs).resolve_left (fun h => by cases h), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact h3 x hx

/-- What the input shows are bytes of the accounts of the call, and of an account's data no more than the caller has room for. -/
theorem layOut_from {s : Span} (hs : s ∈ (LL).frame.spans.toList) {a : Nat} (h1 : s.at' ≤ a) (h2 : a < s.at' + s.len) : ∃ x ∈ uses,
    ((T.acct x.t).key = none ∧ keyAt x.t ≤ a ∧ a < keyAt x.t + 32 ∨ metaAt x.t ≤ a ∧ a < metaAt x.t + 40 ∨ x.t * 2 ^ 24 ≤ a ∧ a < x.t * 2 ^ 24 + 8 + lim x.t) := by
  rw [layOut_spans] at hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  have hu := ((placed_uses ln uses 8 [] (fun _ h => by cases h)).1 r hr).resolve_left (fun h => by cases h)
  refine ⟨r.use, hu, ?_⟩
  unfold spansOf at hs
  split at hs
  · cases hs
  dsimp only at hs
  rcases List.mem_append.mp hs with h | h
  · split at h
    · cases h
    · rename_i hk
      rw [List.mem_singleton.mp h] at h1 h2
      exact .inl ⟨by simpa using hk, h1, h2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2
    · exact .inr (.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (by decide) _)⟩)
    · exact .inr (.inr ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.le_add_right ..)⟩)
    · exact .inr (.inl ⟨Nat.le_trans (Nat.le_add_right ..) h1, h2⟩)
    · exact .inr (.inr ⟨Nat.le_trans (Nat.le_add_right ..) h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (Nat.min_le_right ..) _)⟩)

/-- **An input that `layOut` makes shows its accounts whole**, also with more spans, such as those of the data of a transaction's own instruction. -/
theorem layOut_shows {f : Frame} (hf : ∀ s ∈ (LL).frame.spans.toList, s ∈ f.spans.toList) (a : Nat) (h : Shown T (LL) a) : ∃ j, f.pos a = some j := by
  obtain ⟨u, ⟨s, hs, hd, rfl⟩, h⟩ := h
  have mem : ∀ r ∈ spansOf T lim s, r ∈ f.spans.toList := fun r hr => hf r (by rw [layOut_spans]; exact List.mem_flatMap.mpr ⟨s, hs, hr⟩)
  have hn : s.dup.isSome = false := by rw [hd]; rfl
  unfold spansOf at mem
  rw [hn] at mem
  simp only [Bool.false_eq_true, ↓reduceIte] at mem
  have tail := fun r hr => mem r (List.mem_append_right _ hr)
  rcases h with ⟨hk, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pos_of_span (mem ⟨s.off + 8, 32, keyAt s.use.t⟩ (List.mem_append_left _ (by rw [hk]; exact List.mem_singleton_self _))) h1 h2
  · by_cases g : a < metaAt s.use.t + 32
    · have q := tail ⟨s.off + 40, 32, metaAt s.use.t⟩ (.head _)
      exact pos_of_span q h1 g
    · have q := tail ⟨s.off + 80, 8, metaAt s.use.t + 32⟩ (.tail _ (.tail _ (.head _)))
      exact pos_of_span q (Nat.le_of_not_lt g) (by show a < metaAt s.use.t + 32 + 8; omega)
  · by_cases g : a < s.use.t * 2 ^ 24 + 8
    · have q := tail ⟨s.off + 72, 8, s.use.t * 2 ^ 24⟩ (.tail _ (.head _))
      exact pos_of_span q h1 g
    · unfold Lay.roomOf at h2
      split at h2
      · cases hq : (LL).frame.spans.find? fun q => q.at' = s.use.t * 2 ^ 24 + 8 with
        | none => rw [hq] at h2; dsimp only [Option.elim] at h2; omega
        | some q =>
          rw [hq] at h2
          dsimp only [Option.elim] at h2
          rw [← Array.find?_toList] at hq
          have e := List.find?_some hq
          simp only [decide_eq_true_eq] at e
          exact pos_of_span (hf q (List.mem_of_find?_eq_some hq)) (by omega) (by omega)
      · omega

end

/-! ## 3. What goes back into the caller -/

/-- `give` on two callers: the input takes the bytes `W` of the accounts, which are the same in `N` and `N'`, and keeps the rest, and the lengths go where the caller has them. -/
theorem give_follow {F : Frame} {cfg : AgaveConfig} {m n : GuestMem} (hl : SameLayout m n) {N N' : Mem} {W : Nat → Prop} {back : List (Nat × UInt64)}
    (stored : ∀ a, W a → N a = N' a) (kept : ∀ j a, F.lay j = some a → ¬ W a → N a = m.input.data.get! j ∧ N' a = n.input.data.get! j)
    (lens : ∀ q ∈ back, lenOf N' q.1 = lenOf N q.1) :
    (give F cfg N back m = none ∧ give F cfg N' back n = none) ∨ ∃ g g', give F cfg N back m = some g ∧ give F cfg N' back n = some g' ∧
      Follow (fun p => (∃ j a, p = .flat .input j ∧ j < m.input.data.size ∧ F.lay j = some a ∧ W a) ∨ ∃ q ∈ back, RunReads.Slice cfg m q.2 8 p) m n g g' := by
  have hi := hl.flat .input
  simp only [getRegion] at hi
  unfold give
  rw [← hi.size, ← hi.writable]
  split
  case isFalse => exact .inl ⟨rfl, rfl⟩
  unfold giveBack
  dsimp only
  have fold : ∀ (l : List (Nat × UInt64)) {m' n' : GuestMem}, (∀ q ∈ l, lenOf N' q.1 = lenOf N q.1) → SameLayout m m' → SameLayout m' n' →
      (l.foldlM (fun g q => writeGuestSlice cfg g q.2 (put64 (zeroByteArray 8) 0 (lenOf N q.1).toUInt64)) m' = none ∧
        l.foldlM (fun g q => writeGuestSlice cfg g q.2 (put64 (zeroByteArray 8) 0 (lenOf N' q.1).toUInt64)) n' = none) ∨
      ∃ g g', l.foldlM (fun g q => writeGuestSlice cfg g q.2 (put64 (zeroByteArray 8) 0 (lenOf N q.1).toUInt64)) m' = some g ∧
        l.foldlM (fun g q => writeGuestSlice cfg g q.2 (put64 (zeroByteArray 8) 0 (lenOf N' q.1).toUInt64)) n' = some g' ∧ Follow (fun p => ∃ q ∈ l, RunReads.Slice cfg m q.2 8 p) m' n' g g' := by
    intro l
    induction l with
    | nil => exact fun {m' n'} _ _ h => .inr ⟨m', n', rfl, rfl, still_empty h fun p => by rintro ⟨q, hq, -⟩; cases hq⟩
    | cons q l ih =>
      intro m' n' hq hm hn
      rw [List.foldlM_cons, List.foldlM_cons, hq q (List.mem_cons_self ..)]
      have hz : (put64 (zeroByteArray 8) 0 (lenOf N q.1).toUInt64).size = 8 := by unfold put64; rw [writeBytesLE_size, zeroByteArray_size]
      rcases write_pair (cfg := cfg) hn q.2 (put64 (zeroByteArray 8) 0 (lenOf N q.1).toUInt64) with ⟨h1, h2⟩ | ⟨m₂, n₂, h1, h2, h3⟩
      · rw [h1, h2]; exact .inl ⟨rfl, rfl⟩
      · rw [h1, h2]
        rw [hz, Slice.moved hm] at h3
        have hm' := write_layout h1
        have hm₂ : SameLayout m m₂ := ⟨fun r => ⟨(hm.flat r).vaddr.trans (hm'.flat r).vaddr, (hm.flat r).size.trans (hm'.flat r).size, (hm.flat r).writable.trans (hm'.flat r).writable⟩,
          extRegionsLayoutEq_trans hm.ext hm'.ext⟩
        rcases ih (fun r hr => hq r (List.mem_cons_of_mem _ hr)) hm₂ h3.layout with ⟨g1, g2⟩ | ⟨g, g', g1, g2, g3⟩
        · exact .inl ⟨g1, g2⟩
        · refine .inr ⟨g, g', g1, g2, (h3.trans g3).congr fun p => ?_⟩
          constructor
          · rintro (h | ⟨r, hr, h⟩)
            · exact ⟨q, List.mem_cons_self .., h⟩
            · exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
          · rintro ⟨r, hr, h⟩
            rcases List.mem_cons.mp hr with rfl | hr
            · exact .inl h
            · exact .inr ⟨r, hr, h⟩
  have get : ∀ (M : Mem) (d : ByteArray) (z j : Nat), (⟨Array.ofFn (n := z) fun j => match F.lay j.val with | some a => M a | none => d.get! j.val⟩ : ByteArray).get! j =
      if j < z then (match F.lay j with | some a => M a | none => d.get! j) else 0 := fun M d z j => by
    show (Array.ofFn (n := z) fun j => match F.lay j.val with | some a => M a | none => d.get! j.val)[j]! = _
    split
    · rename_i h; rw [getElem!_pos _ j (by simpa using h)]; simp
    · rename_i h; rw [getElem!_neg _ j (by simpa using h)]; rfl
  have first : Follow (fun p => ∃ j a, p = .flat .input j ∧ j < m.input.data.size ∧ F.lay j = some a ∧ W a) m n
      { m with input := { m.input with data := ⟨Array.ofFn (n := m.input.data.size) fun j => match F.lay j.val with | some a => N a | none => m.input.data.get! j.val⟩ } }
      { n with input := { n.input with data := ⟨Array.ofFn (n := n.input.data.size) fun j => match F.lay j.val with | some a => N' a | none => n.input.data.get! j.val⟩ } } := by
    refine ⟨⟨fun r => ?_, hl.ext⟩, ?_, fun p hp => ?_⟩
    · have := hl.flat r
      cases r <;> first | exact this | exact ⟨this.vaddr, Array.size_ofFn.trans (hi.size.trans Array.size_ofFn.symm), this.writable⟩
    · rintro p ⟨j, a, rfl, hj, ha, hW⟩
      refine (get N _ _ j).trans (Eq.trans ?_ (get N' _ _ j).symm)
      rw [ite_eq_left hj, ite_eq_left (hi.size ▸ hj), ha]
      exact stored a hW
    · cases p with
      | ext i o => exact ⟨rfl, rfl⟩
      | flat r j =>
        cases r <;> first | exact ⟨rfl, rfl⟩ | skip
        have key : (if j < m.input.data.size then (match F.lay j with | some a => N a | none => m.input.data.get! j) else 0) = m.input.data.get! j ∧
            (if j < n.input.data.size then (match F.lay j with | some a => N' a | none => n.input.data.get! j) else 0) = n.input.data.get! j := by
          by_cases hj : j < m.input.data.size
          · rw [ite_eq_left hj, ite_eq_left (hi.size ▸ hj)]
            cases ha : F.lay j with
            | none => exact ⟨rfl, rfl⟩
            | some a => exact kept j a ha fun hW => hp ⟨j, a, rfl, hj, ha, hW⟩
          · rw [ite_eq_right hj, ite_eq_right fun h => hj (hi.size ▸ h)]
            exact ⟨(getElem!_neg m.input.data.data j hj).symm, (getElem!_neg n.input.data.data j (fun h => hj (hi.size ▸ h))).symm⟩
        exact ⟨(get N _ _ j).trans key.1, (get N' _ _ j).trans key.2⟩
  have still : SameLayout m { m with input := { m.input with data := ⟨Array.ofFn (n := m.input.data.size) fun j => match F.lay j.val with | some a => N a | none => m.input.data.get! j.val⟩ } } := by
    refine ⟨fun r => ?_, extRegionsLayoutEq_refl _⟩
    cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, Array.size_ofFn.symm, rfl⟩
  rcases fold back lens still first.layout with ⟨g1, g2⟩ | ⟨g, g', g1, g2, g3⟩
  · exact .inl ⟨g1, g2⟩
  · exact .inr ⟨g, g', g1, g2, first.trans g3⟩

/-! ## 4. The programs that the runtime runs itself -/

/-- Byte `a` is in one of the ranges `(from, length)`. -/
def Within (l : List (Nat × Nat)) (a : Nat) : Prop := ∃ r ∈ l, r.1 ≤ a ∧ a < r.1 + r.2

def readsTransfer (a b : Nat) : List (Nat × Nat) := [(metaAt a + 32, 8), (metaAt a, 32), (a * 2 ^ 24, 8), (b * 2 ^ 24, 8)]
def readsAllocate (u : Nat) : List (Nat × Nat) := [(metaAt u + 32, 8), (metaAt u, 32)]

/-- **What the System program reads of the accounts**, by its instruction: create, assign, transfer, allocate. -/
def systemReads (uses : List Use) (d : Nat → UInt8) : List (Nat × Nat) :=
  match (readM d 0 .b4).toNat, uses with
  | 0, u :: v :: _ => readsTransfer u.t v.t ++ readsAllocate v.t
  | 1, u :: _ => [(metaAt u.t, 32)]
  | 2, u :: v :: _ => readsTransfer u.t v.t
  | 8, u :: _ => readsAllocate u.t
  | _, _ => []

/-- And what it stores to. -/
def systemWrites (uses : List Use) (d : Nat → UInt8) : List (Nat × Nat) :=
  match (readM d 0 .b4).toNat, uses with
  | 0, u :: v :: _ => [(u.t * 2 ^ 24, 8), (v.t * 2 ^ 24, 8), (v.t * 2 ^ 24 + 8, (readM d 12 .b8).toNat), (metaAt v.t + 32, 8), (metaAt v.t, 32)]
  | 1, u :: _ => [(metaAt u.t, 32)]
  | 2, u :: v :: _ => [(u.t * 2 ^ 24, 8), (v.t * 2 ^ 24, 8)]
  | 8, u :: _ => [(u.t * 2 ^ 24 + 8, (readM d 4 .b8).toNat), (metaAt u.t + 32, 8)]
  | _, _ => []

/-- From the accounts `M`, `M'` to `N`, `N'`: the same at `W`, and every other byte as it was. -/
structure Moves (W : Nat → Prop) (M M' N N' : Mem) : Prop where
  stored : ∀ a, W a → N a = N' a
  kept : ∀ a, ¬ W a → N a = M a ∧ N' a = M' a

/-- Both fail, or both go on so. -/
def Both (W : Nat → Prop) (M M' : Mem) (x y : Option Mem) : Prop := (x = none ∧ y = none) ∨ ∃ N N', x = some N ∧ y = some N' ∧ Moves W M M' N N'

section
variable {W V : Nat → Prop} {M M' N N' : Mem}

theorem Moves.same (h : Moves W M M' N N') {a : Nat} (e : M a = M' a) : N a = N' a := by
  by_cases hw : W a
  · exact h.stored a hw
  · obtain ⟨h1, h2⟩ := h.kept a hw; rw [h1, h2, e]

theorem Both.bind {x y : Option Mem} {f g : Mem → Option Mem} (h : Both W M M' x y) (k : ∀ N N', Moves W M M' N N' → Both V N N' (f N) (g N')) : Both (fun a => W a ∨ V a) M M' (x.bind f) (y.bind g) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨N, N', rfl, rfl, h⟩
  · exact .inl ⟨rfl, rfl⟩
  rcases k N N' h with ⟨h1, h2⟩ | ⟨P, P', h1, h2, h3⟩
  · exact .inl ⟨h1, h2⟩
  refine .inr ⟨P, P', h1, h2, fun a ha => ?_, fun a ha => ?_⟩
  · by_cases hv : V a
    · exact h3.stored a hv
    · obtain ⟨g1, g2⟩ := h3.kept a hv; rw [g1, g2]; exact h.stored a (ha.resolve_right hv)
  · obtain ⟨g1, g2⟩ := h3.kept a fun x => ha (.inr x)
    obtain ⟨k1, k2⟩ := h.kept a fun x => ha (.inl x)
    exact ⟨g1.trans k1, g2.trans k2⟩

theorem Both.congr {x y : Option Mem} (h : Both W M M' x y) (e : ∀ a, W a ↔ V a) : Both V M M' x y := by
  have : W = V := funext fun a => propext (e a)
  rwa [← this]

theorem Moves.write {a : Nat} {v : UInt64} (h : Moves W M M' N N') : Moves (fun x => W x ∨ a ≤ x ∧ x < a + 8) M M' (writeM N a .b8 v) (writeM N' a .b8 v) where
  stored x hx := by
    show (if a ≤ x ∧ x < a + 8 then _ else _) = (if a ≤ x ∧ x < a + 8 then _ else _)
    split
    · rfl
    · rename_i g; exact h.stored x (hx.resolve_right g)
  kept x hx := by
    show (if a ≤ x ∧ x < a + 8 then _ else _) = _ ∧ (if a ≤ x ∧ x < a + 8 then _ else _) = _
    rw [ite_eq_right (fun g => hx (.inr g)), ite_eq_right (fun g => hx (.inr g))]
    exact h.kept x fun g => hx (.inl g)

theorem Moves.refl : Moves (fun _ => False) M M' M M' := ⟨fun _ h => h.elim, fun _ _ => ⟨rfl, rfl⟩⟩

theorem owned_same {u : Nat} (h : ∀ i, i < 32 → M (metaAt u + i) = M' (metaAt u + i)) : systemOwned M' u = systemOwned M u := by
  unfold systemOwned
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun g i hi => (h i hi).trans (g i hi), fun g i hi => (h i hi).symm.trans (g i hi)⟩

/-- The same at every byte of the ranges. -/
def Agree (l : List (Nat × Nat)) (M M' : Mem) : Prop := ∀ r ∈ l, ∀ i, i < r.2 → M (r.1 + i) = M' (r.1 + i)

theorem transfer_both {a b : Nat} {k : UInt64} (h : Agree (readsTransfer a b) M M') : Both (Within [(a * 2 ^ 24, 8), (b * 2 ^ 24, 8)]) M M' (transfer M a b k) (transfer M' a b k) := by
  have e1 : lenOf M' a = lenOf M a := (len_same (h _ (.head _))).symm
  have e2 : systemOwned M' a = systemOwned M a := owned_same (h _ (.tail _ (.head _)))
  have e3 : lamOf M' a = lamOf M a := (readM_same (h _ (.tail _ (.tail _ (.head _))))).symm
  have e4 : lamOf M' b = lamOf M b := (readM_same (h _ (.tail _ (.tail _ (.tail _ (.head _)))))).symm
  have g3 := h _ (.tail _ (.tail _ (.head _)))
  dsimp only at g3
  unfold transfer
  rw [e1, e2, e3, e4]
  split
  · split
    · rename_i hab
      subst hab
      refine .inr ⟨M, M', rfl, rfl, ⟨fun x hx => ?_, fun _ _ => ⟨rfl, rfl⟩⟩⟩
      have : a * 2 ^ 24 ≤ x ∧ x < a * 2 ^ 24 + 8 := by
        obtain ⟨r, hr, h1⟩ := hx
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h1
        · rw [List.mem_singleton.mp hr] at h1; exact h1
      have := g3 (x - a * 2 ^ 24) (by omega)
      rwa [show a * 2 ^ 24 + (x - a * 2 ^ 24) = x by omega] at this
    · exact (Both.congr (.inr ⟨_, _, rfl, rfl, Moves.refl.write.write⟩) fun x => by simp only [Within, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, false_or])
  · exact .inl ⟨rfl, rfl⟩

theorem allocate_both {u : Nat} {k : UInt64} (h : Agree (readsAllocate u) M M') : Both (Within [(u * 2 ^ 24 + 8, k.toNat), (metaAt u + 32, 8)]) M M' (allocate M u k) (allocate M' u k) := by
  have e1 : lenOf M' u = lenOf M u := (len_same (h _ (.head _))).symm
  have e2 : systemOwned M' u = systemOwned M u := owned_same (h _ (.tail _ (.head _)))
  unfold allocate
  rw [e1, e2]
  split
  · have z : Moves (fun x => u * 2 ^ 24 + 8 ≤ x ∧ x < u * 2 ^ 24 + 8 + k.toNat) M M' (fun a => if u * 2 ^ 24 + 8 ≤ a ∧ a < u * 2 ^ 24 + 8 + k.toNat then 0 else M a)
        (fun a => if u * 2 ^ 24 + 8 ≤ a ∧ a < u * 2 ^ 24 + 8 + k.toNat then 0 else M' a) :=
      ⟨fun x hx => by rw [ite_eq_left hx, ite_eq_left hx], fun x hx => ⟨ite_eq_right hx, ite_eq_right hx⟩⟩
    exact (Both.congr (.inr ⟨_, _, rfl, rfl, z.write⟩) fun x => by simp only [Within, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left])
  · exact .inl ⟨rfl, rfl⟩

theorem assign_both {u : Nat} {o : Nat → UInt8} (h : Agree [(metaAt u, 32)] M M') : Both (Within [(metaAt u, 32)]) M M' (assign M u o) (assign M' u o) := by
  have e2 : systemOwned M' u = systemOwned M u := owned_same (h _ (.head _))
  unfold assign
  rw [e2]
  split
  · refine (Both.congr (W := fun x => metaAt u ≤ x ∧ x < metaAt u + 32) (.inr ⟨_, _, rfl, rfl, fun x hx => ?_, fun x hx => ?_⟩) fun x => by simp only [Within, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left])
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx]; exact ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem within_append {l l' : List (Nat × Nat)} {a : Nat} : Within (l ++ l') a ↔ Within l a ∨ Within l' a := by
  simp only [Within, List.mem_append, or_and_right, exists_or]

theorem Agree.moved {l : List (Nat × Nat)} (h : Agree l M M') (g : Moves W M M' N N') : Agree l N N' := fun r hr i hi => g.same (h r hr i hi)

theorem Both.guard {p : Prop} [Decidable p] {x y : Unit → Option Mem} (h : Both W M M' (x ()) (y ())) : Both W M M' (guard p >>= x) (guard p >>= y) := by
  by_cases hp : p
  · rw [show (_root_.guard p : Option Unit) = some () from ite_eq_left hp]; exact h
  · rw [show (_root_.guard p : Option Unit) = none from ite_eq_right hp]; exact .inl ⟨rfl, rfl⟩

theorem system_both {uses : List Use} {d : Nat → UInt8} {n : Nat} (h : Agree (systemReads uses d) M M') : Both (Within (systemWrites uses d)) M M' (system uses d n M) (system uses d n M') := by
  unfold system
  unfold systemReads at h
  unfold systemWrites
  cases uses with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons u us =>
    show Both _ M M' (guard _ >>= _) (guard _ >>= _)
    refine .guard ?_
    dsimp only
    generalize (readM d 0 .b4).toNat = tag at h ⊢
    match tag, us with
    | 0, [] => exact .inl ⟨rfl, rfl⟩
    | 0, v :: vs =>
      have h1 : Agree (readsTransfer u.t v.t) M M' := fun r hr => h r (List.mem_append_left _ hr)
      have h2 : Agree (readsAllocate v.t) M M' := fun r hr => h r (List.mem_append_right _ hr)
      have e4 : lamOf M' v.t = lamOf M v.t := (readM_same (h1 _ (.tail _ (.tail _ (.tail _ (.head _)))))).symm
      show Both _ M M' (guard _ >>= _) (guard _ >>= _)
      rw [e4]
      refine .guard ?_
      refine (Both.bind (transfer_both h1) fun N N' g => Both.bind (allocate_both (h2.moved g)) fun P P' g' => assign_both fun r hr => ?_).congr fun a => ?_
      · rw [List.mem_singleton.mp hr]
        exact fun i hi => g'.same (g.same (h2 _ (.tail _ (.head _)) i hi))
      · rw [← within_append, ← within_append]; rfl
    | 1, _ => exact .guard (assign_both h)
    | 2, [] => exact .inl ⟨rfl, rfl⟩
    | 2, v :: vs => exact .guard (transfer_both h)
    | 8, _ => exact .guard (allocate_both h)
    | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact .inl ⟨rfl, rfl⟩
    | k + 9, _ => exact .inl ⟨rfl, rfl⟩

end

/-! ## 5. The marks -/

/-- What the runtime knows of a call before it runs anything. -/
def asked (c : Invocation t) (h : UInt32) (vm : VmState) : Quest Call :=
  parseCall (questLook t.shape t.keys c.lay) t.shape c.lay (h = INVOKE_RUST) (vm.getReg 1) (vm.getReg 2) (vm.getReg 3) (vm.getReg 4) (vm.getReg 5)

/-- The call, read in the caller's memory. -/
def callOf (c : Invocation t) (h : UInt32) (vm : VmState) : Option Call :=
  parseCall (machineLook t.shape t.keys c.lay c.cfg (c.left vm.mem.input.data) vm.mem) t.shape c.lay (h = INVOKE_RUST) (vm.getReg 1) (vm.getReg 2) (vm.getReg 3) (vm.getReg 4) (vm.getReg 5)

/-- What a program that the runtime runs itself reads of the accounts. The compute budget program reads nothing. -/
def nativeReads (T : Shape) (pid : Nat) (uses : List Use) (d : ByteArray) : List (Nat × Nat) :=
  if (T.acct pid).prog.isNone ∧ (T.acct pid).key ≠ some BUDGET ∧ (T.acct pid).key = some SYSTEM then systemReads uses d.get! else []

def nativeWrites (T : Shape) (pid : Nat) (uses : List Use) (d : ByteArray) : List (Nat × Nat) :=
  if (T.acct pid).key ≠ some BUDGET ∧ (T.acct pid).key = some SYSTEM then systemWrites uses d.get! else []

/-- **What the runtime reads of the caller to start a call**: every slice that it asks for (the instruction, its list of accounts, the account records with the pointers in them, the seeds), the
lengths of the accounts, the instruction's data, and what a program that it runs itself reads. An account's data is not among it. -/
def askReads (c : Invocation t) (h : UInt32) (vm : VmState) (p : Spot) : Prop :=
  (∃ q ∈ (asked c h vm).slices (readGuestSlice c.cfg vm.mem) (lenOf (c.left vm.mem.input.data)), RunReads.Slice c.cfg vm.mem q.1 q.2 p) ∨
  (∃ u ∈ (asked c h vm).lens (readGuestSlice c.cfg vm.mem) (lenOf (c.left vm.mem.input.data)), Held c (metaAt u + 32) 8 p) ∨
  ∃ k, callOf c h vm = some k ∧ ((∃ u ∈ k.uses, Held c (metaAt u.t + 32) 8 p) ∨ RunReads.Slice c.cfg vm.mem k.data k.dataLen p ∨
    ∃ d, readGuestSlice c.cfg vm.mem k.data k.dataLen = some d ∧ ∃ r ∈ nativeReads t.shape k.pid k.uses d, Held c r.1 r.2 p)

/-- What it stores in the caller when it does the work itself. -/
def answerWrites (c : Invocation t) (h : UInt32) (vm : VmState) (p : Spot) : Prop :=
  ∃ k d, callOf c h vm = some k ∧ readGuestSlice c.cfg vm.mem k.data k.dataLen = some d ∧
    ((∃ j a, p = .flat .input j ∧ j < vm.mem.input.data.size ∧ c.frame.lay j = some a ∧ Within (nativeWrites t.shape k.pid k.uses d) a) ∨ ∃ q ∈ k.back, RunReads.Slice c.cfg vm.mem q.2 8 p)

/-- **Where a byte of the called program comes from**: the byte of the caller's input that shows the same byte of the same account. The rest of its memory is the runtime's own. -/
def source (c : Invocation t) (h : UInt32) (vm : VmState) (p' p : Spot) : Prop :=
  ∃ c' v j' j a, CpiSolana.ask c h vm = .run c' v ∧ p' = .flat .input j' ∧ c'.frame.lay j' = some a ∧ c.frame.pos a = some j ∧ p = .flat .input j

/-- What it reads when the program is done: how long the accounts were. -/
def backReads (c : Invocation t) (h : UInt32) (vm : VmState) (p : Spot) : Prop :=
  ∃ c' v u, CpiSolana.ask c h vm = .run c' v ∧ Slotted c'.lay u ∧ Held c (metaAt u + 32) 8 p

/-- `settle` clears byte `a`: it lies behind the end of an account. -/
def cleared (L : Lay) (M : Mem) (a : Nat) : Bool := L.slots.any fun s => s.dup.isNone && s.use.t * 2 ^ 24 + 8 + lenOf M s.use.t ≤ a && a < s.use.t * 2 ^ 24 + 8 + L.roomOf s.use.t

/-- **Where the caller's bytes change at the end**: where it shows a byte that the called program stored to or that lies behind the new end of an account, and where it keeps the lengths. -/
def backWrites (c : Invocation t) (_ : UInt32) (vm : VmState) (c' : Invocation t) (l : Left) (W : Spot → Prop) (p : Spot) : Prop :=
  (∃ j a, p = .flat .input j ∧ j < vm.mem.input.data.size ∧ c.frame.lay j = some a ∧ (cleared c'.lay (c'.left l.input) a = true ∨ ∃ j', c'.frame.pos a = some j' ∧ W (.flat .input j'))) ∨
    ∃ q ∈ c'.back, RunReads.Slice c.cfg vm.mem q.2 8 p

/-- The configuration of the built-in calls of an invocation. -/
abbrev sysOf (c : Invocation t) : SyscallCfg := { t.sys with vm := c.cfg, stackHeight := c.callers.length + 1 }

/-- **What Solana's runtime reads and stores in a caller.** -/
def solanaCallView (t : Transaction) : CallView (Invocation t) where
  base _ c := builtinView (sysOf c)
  ask := askReads
  put := answerWrites
  src := source
  back := backReads
  wr := backWrites

/-! ## 6. The promise -/

section
variable {c : Invocation t} {A : Mem} {h : UInt32} {s : VmState} {n : GuestMem}

theorem own_like (hcr : t.sys.crypto.Sized) (c : Invocation t) (A : Mem) : SysLike (builtinView (sysOf c)) (own c) (own { c with accounts := A }) := by
  intro h s u ha hr
  have g := builtin_like (sysOf c) hcr h s u ha hr
  show Goes _ _ _ (own c h s) (own c h u)
  unfold own
  revert g
  cases solanaBuiltinSyscallHandler (sysOf c) h s with
  | halt e x => cases solanaBuiltinSyscallHandler (sysOf c) h u <;> exact id
  | cont x =>
    cases solanaBuiltinSyscallHandler (sysOf c) h u with
    | halt => exact id
    | cont y =>
      rintro ⟨g1, g2⟩
      dsimp only
      split
      · exact ⟨by rw [g1]; rfl, g2⟩
      · exact ⟨g1, g2⟩

theorem callOf_is (c : Invocation t) (h : UInt32) (vm : VmState) : Is c.lay (readGuestSlice c.cfg vm.mem) (lenOf (c.left vm.mem.input.data)) (Placed c.lay) (asked c h vm) (callOf c h vm) := parseCall_is ..

/-- **The call is the same** if what was asked is. -/
theorem callOf_same (hw : Whole c) (hl : SameLayout s.mem n) (hr : ∀ p, askReads c h s p → byteAt s.mem p = byteAt n p) :
    callOf { c with accounts := A } h (withMem s n) = callOf c h s := by
  rw [← (callOf_is c h s).run, ← (callOf_is { c with accounts := A } h (withMem s n)).run]
  show (asked c h s).run _ _ = _
  exact Quest.run_same _ (fun q hq => read_pair (cfg := c.cfg) hl q.1 q.2 fun p hp => hr p (.inl ⟨q, hq, hp⟩)) fun u hu => (lenOf_same hw ((callOf_is c h s).asks u hu) fun p hp => hr p (.inr (.inl ⟨u, hu, hp⟩))).symm

/-- What `ask` does with a call and its data. -/
def answer (c : Invocation t) (vm : VmState) (k : Call) (d : ByteArray) : Ask (Invocation t) :=
  let M := c.left vm.mem.input.data
  if vm.cu.toInt < k.cost then .refuse 0
  else if c.callers.contains k.pid && k.pid != c.lay.pid then .refuse vm.cu
  else
    match (t.shape.acct k.pid).prog with
    | none =>
      if vm.cu.toInt < k.cost + 150 then .refuse 0 else
      match (builtin t.shape k.pid k.uses d M).bind fun M => give c.frame c.cfg M k.back vm.mem with
      | none => .refuse vm.cu
      | some g => .answer { vm with regs := vm.regs.set! 0 0, cu := units (vm.cu.toInt - k.cost - 150), mem := g, returnData := .empty, returnProgramId := .empty }
    | some i =>
      if hi : i < t.programs.size then
        let L := layOut t.shape (lenOf M) c.lay.roomOf k.uses k.pid i t.programs[i].code.p.version d.size
        if (L.withData d).Ok then
          .run ⟨⟨i, hi⟩, L, L.withData d, M, c.lay.pid :: c.callers, k.back⟩ ((L.withData d).entry t.programs[i].code M (units (vm.cu.toInt - k.cost)))
        else .refuse vm.cu
      else .refuse vm.cu

theorem ask_eq (c : Invocation t) (h : UInt32) (vm : VmState) : CpiSolana.ask c h vm = match callOf c h vm with
    | none => .refuse vm.cu
    | some k => match readGuestSlice c.cfg vm.mem k.data k.dataLen with
      | none => .refuse vm.cu
      | some d => answer c vm k d := rfl

/-- What is so of a program that invocation `c` calls. -/
structure Started (c c' : Invocation t) : Prop where
  whole : Whole c'
  /-- All that it is shown of the accounts its caller has in its own input. -/
  seen : ∀ a j', c'.frame.lay j' = some a → ∃ j, c.frame.pos a = some j
  slots : ∀ u, Slotted c'.lay u → Slotted c.lay u
  back : ∀ q ∈ c'.back, Slotted c'.lay q.1

theorem started (hw : Whole c) {k : Call} (hk : Placed c.lay k) {i : Fin t.programs.size} {ln : Nat → Nat} {v : Version} {z : Nat} {d : ByteArray} {B : Mem} {l : List Nat}
    (hF : ((layOut t.shape ln c.lay.roomOf k.uses k.pid i v z).withData d).Ok) :
    Started c ⟨i, layOut t.shape ln c.lay.roomOf k.uses k.pid i v z, (layOut t.shape ln c.lay.roomOf k.uses k.pid i v z).withData d, B, l, k.back⟩ where
  whole := ⟨hF, layOut_shows (f := (layOut t.shape ln c.lay.roomOf k.uses k.pid i v z).withData d) fun _ h => h⟩
  seen a j' h := by
    obtain ⟨r, hr, h1, h2, h3⟩ := lay_span h
    obtain ⟨x, hx, g⟩ := layOut_from (ln := ln) (lim := c.lay.roomOf) (v := v) (n := z) (pid := k.pid) (prog := i) hr (a := a) (by omega) (by omega)
    exact hw.shows a ⟨x.t, hk.1 x hx, g⟩
  slots u h := by
    obtain ⟨x, hx, rfl⟩ := layOut_slotted.mp h
    exact hk.1 x hx
  back q hq := by
    obtain ⟨x, hx, e⟩ := hk.2 q hq
    exact layOut_slotted.mpr ⟨x, hx, e⟩

/-- What a call that runs a program came from. -/
theorem ask_run (hw : Whole c) {c' : Invocation t} {v : VmState} (e : CpiSolana.ask c h s = .run c' v) :
    Started c c' ∧ c'.accounts = c.left s.mem.input.data ∧ ∃ cu, v = c'.frame.entry c'.program.code (c.left s.mem.input.data) cu := by
  rw [ask_eq] at e
  cases hk : callOf c h s with
  | none => rw [hk] at e; cases e
  | some k =>
    rw [hk] at e
    dsimp only at e
    cases hd : readGuestSlice c.cfg s.mem k.data k.dataLen with
    | none => rw [hd] at e; cases e
    | some d =>
      rw [hd] at e
      dsimp only [answer] at e
      split at e
      · cases e
      split at e
      · cases e
      split at e
      · split at e
        · cases e
        · split at e <;> cases e
      · split at e
        · split at e
          · rename_i hF
            cases e
            exact ⟨started hw ((callOf_is c h s).post k hk) hF, rfl, _, rfl⟩
          · cases e
        · cases e

theorem system_ranges {uses : List Use} {d : Nat → UInt8} {r : Nat × Nat} (hr : r ∈ systemReads uses d) : ∃ x ∈ uses, r = (metaAt x.t + 32, 8) ∨ r = (metaAt x.t, 32) ∨ r = (x.t * 2 ^ 24, 8) := by
  have tr : ∀ {u v : Use}, u ∈ uses → v ∈ uses → r ∈ readsTransfer u.t v.t → ∃ x ∈ uses, r = (metaAt x.t + 32, 8) ∨ r = (metaAt x.t, 32) ∨ r = (x.t * 2 ^ 24, 8) := fun {u v} hu hv h => by
    simp only [readsTransfer, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact ⟨u, hu, .inl h⟩
    · exact ⟨u, hu, .inr (.inl h)⟩
    · exact ⟨u, hu, .inr (.inr h)⟩
    · exact ⟨v, hv, .inr (.inr h)⟩
  have al : ∀ {u : Use}, u ∈ uses → r ∈ readsAllocate u.t → ∃ x ∈ uses, r = (metaAt x.t + 32, 8) ∨ r = (metaAt x.t, 32) ∨ r = (x.t * 2 ^ 24, 8) := fun {u} hu h => by
    simp only [readsAllocate, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ⟨u, hu, .inl h⟩
    · exact ⟨u, hu, .inr (.inl h)⟩
  unfold systemReads at hr
  split at hr
  · rcases List.mem_append.mp hr with h | h
    · exact tr (.head _) (.tail _ (.head _)) h
    · exact al (.tail _ (.head _)) h
  · exact ⟨_, .head _, .inr (.inl (List.mem_singleton.mp hr))⟩
  · exact tr (.head _) (.tail _ (.head _)) hr
  · exact al (.head _) hr
  · cases hr

theorem builtin_both {M M' : Mem} {pid : Nat} {uses : List Use} {d : ByteArray} (hp : (t.shape.acct pid).prog = none) (hr : Agree (nativeReads t.shape pid uses d) M M') :
    Both (Within (nativeWrites t.shape pid uses d)) M M' (builtin t.shape pid uses d M) (builtin t.shape pid uses d M') := by
  unfold builtin
  unfold nativeReads at hr
  unfold nativeWrites
  have none' : ∀ a, ¬ Within [] a := fun a h => by obtain ⟨r, h, -⟩ := h; cases h
  by_cases h1 : (t.shape.acct pid).key = some BUDGET
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right fun h => h.1 h1]
    exact .inr ⟨M, M', rfl, rfl, fun a h => (none' a h).elim, fun _ _ => ⟨rfl, rfl⟩⟩
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (t.shape.acct pid).key = some SYSTEM
  · rw [ite_eq_left ⟨by rw [hp]; rfl, h1, h2⟩] at hr
    rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    exact system_both hr
  · rw [ite_eq_right h2, ite_eq_right h2]; exact .inl ⟨rfl, rfl⟩

theorem entry_byte {f : Frame} {P : Prog} {M : Mem} {cu : Int64} {j : Nat} : byteAt (f.entry P M cu).mem (.flat .input j) = if j < f.base.size then (match f.lay j with | some a => M a | none => f.base.get! j) else 0 := by
  show (f.image M).get! j = _
  split
  · rename_i h; exact image_get h
  · rename_i h; exact getElem!_neg _ j (by simpa [Frame.image] using h)

/-- **Start.** -/
theorem ask_like (hw : Whole c) (hl : SameLayout s.mem n) (hr : ∀ p, askReads c h s p → byteAt s.mem p = byteAt n p) :
    match CpiSolana.ask c h s, CpiSolana.ask { c with accounts := A } h (withMem s n) with
    | .refuse a, .refuse b => a = b
    | .answer x, .answer y => y = withMem x y.mem ∧ Follow (answerWrites c h s) s.mem n x.mem y.mem
    | .run c₁ v, .run c₂ w => Same c₁ c₂ ∧ RunReads.Alike v w ∧ ∀ p', (∀ p, source c h s p' p → byteAt s.mem p = byteAt n p) → byteAt v.mem p' = byteAt w.mem p'
    | _, _ => False := by
  have hsrc : source c h s = fun p' p => ∃ c' v j' j a, CpiSolana.ask c h s = .run c' v ∧ p' = .flat .input j' ∧ c'.frame.lay j' = some a ∧ c.frame.pos a = some j ∧ p = .flat .input j := rfl
  revert hsrc
  generalize source c h s = src
  rw [ask_eq, ask_eq, callOf_same hw hl hr]
  cases hk : callOf c h s with
  | none => exact fun _ => rfl
  | some k =>
    have hP : Placed c.lay k := (callOf_is c h s).post k hk
    dsimp only
    have hd' : readGuestSlice (Invocation.cfg { c with accounts := A }) (withMem s n).mem k.data k.dataLen = readGuestSlice c.cfg s.mem k.data k.dataLen := read_pair hl _ _ fun p hp => hr p (.inr (.inr ⟨k, hk, .inr (.inl hp)⟩))
    rw [hd']
    cases hd : readGuestSlice c.cfg s.mem k.data k.dataLen with
    | none => exact fun _ => rfl
    | some d =>
      dsimp only
      have hlen : ∀ x ∈ k.uses, lenOf (Invocation.left { c with accounts := A } n.input.data) x.t = lenOf (c.left s.mem.input.data) x.t := fun x hx =>
        (lenOf_same hw (hP.1 x hx) fun p hp => hr p (.inr (.inr ⟨k, hk, .inl ⟨x, hx, hp⟩⟩))).symm
      unfold answer
      dsimp only [withMem]
      by_cases h1 : s.cu.toInt < k.cost
      · simp only [h1, ↓reduceIte]; exact fun _ => trivial
      simp only [h1, ↓reduceIte]
      by_cases h2 : (c.callers.contains k.pid && k.pid != c.lay.pid) = true
      · simp only [h2, ↓reduceIte]; exact fun _ => trivial
      simp only [h2]
      cases hp : (t.shape.acct k.pid).prog with
      | none =>
        dsimp only
        by_cases h3 : s.cu.toInt < k.cost + 150
        · simp only [h3, ↓reduceIte]; exact fun _ => rfl
        simp only [h3, ↓reduceIte]
        have ag : Agree (nativeReads t.shape k.pid k.uses d) (c.left s.mem.input.data) (Invocation.left { c with accounts := A } n.input.data) := fun r hr' i hi => by
          refine held_same (k := r.2) (fun i hi => ?_) (fun p hp => hr p (.inr (.inr ⟨k, hk, .inr (.inr ⟨d, hd, r, hr', hp⟩)⟩))) hi
          unfold nativeReads at hr'
          split at hr'
          · obtain ⟨x, hx, g⟩ := system_ranges hr'
            rcases g with rfl | rfl | rfl
            · exact hw.len (hP.1 x hx) hi
            · exact hw.owner (hP.1 x hx) hi
            · exact hw.lam (hP.1 x hx) hi
          · cases hr'
        rcases builtin_both hp ag with ⟨e1, e2⟩ | ⟨N, N', e1, e2, mv⟩
        · rw [e1, e2]; exact fun _ => rfl
        rw [e1, e2]
        dsimp only [Option.bind_some]
        rcases give_follow (F := c.frame) (cfg := c.cfg) (back := k.back) hl mv.stored (fun j a ha hW => by
            obtain ⟨g1, g2⟩ := mv.kept a hW
            have hpos := lay_pos hw.ok ha
            exact ⟨g1.trans (left_at hpos _), g2.trans (left_at (c := { c with accounts := A }) hpos _)⟩) (fun q hq => by
            obtain ⟨x, hx, e⟩ := hP.2 q hq
            rw [← e]
            refine (len_same fun i hi => mv.same ?_).symm
            exact held_same (fun i hi => hw.len (hP.1 x hx) hi) (fun p hp => hr p (.inr (.inr ⟨k, hk, .inl ⟨x, hx, hp⟩⟩))) hi) with ⟨f1, f2⟩ | ⟨g, g', f1, f2, f3⟩
        · rw [f1, f2]; exact fun _ => rfl
        · rw [f1, f2]
          refine fun _ => ⟨rfl, f3.congr fun p => ⟨fun hp => ⟨k, d, hk, hd, hp⟩, ?_⟩⟩
          rintro ⟨k', d', g1, g2, g3⟩
          rw [hk] at g1; cases g1
          rw [hd] at g2; cases g2
          exact g3
      | some i =>
        dsimp only
        by_cases hi : i < t.programs.size
        case neg => simp only [hi, ↓reduceDIte]; exact fun _ => rfl
        simp only [hi, ↓reduceDIte]
        rw [layOut_congr hlen]
        generalize hLd : layOut t.shape (lenOf (c.left s.mem.input.data)) c.lay.roomOf k.uses k.pid i t.programs[i].code.p.version d.size = L
        by_cases hF : (L.withData d).Ok
        case neg => simp only [hF, ↓reduceIte]; exact fun _ => rfl
        simp only [hF, ↓reduceIte]
        intro hsrc
        have st : Started c ⟨⟨i, hi⟩, L, L.withData d, c.left s.mem.input.data, c.lay.pid :: c.callers, k.back⟩ := by
          subst hLd; exact started (i := ⟨i, hi⟩) hw hP hF
        refine ⟨⟨st.whole, _, rfl⟩, ⟨rfl, ⟨fun r => ?_, extRegionsLayoutEq_refl _⟩⟩, fun p' hp' => ?_⟩
        · cases r <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, Array.size_ofFn.trans Array.size_ofFn.symm, rfl⟩
        · cases p' with
          | ext i o => rfl
          | flat r j' =>
            cases r <;> first | rfl | skip
            rw [entry_byte, entry_byte]
            split
            · cases ha : (L.withData d).lay j' with
              | none => rfl
              | some a =>
                obtain ⟨j, hj⟩ := st.seen a j' ha
                exact left_same hj (hp' _ (by rw [hsrc]; exact ⟨_, _, j', j, a, rfl, rfl, ha, hj, rfl⟩))
            · rfl

theorem cleared_same {L : Lay} {N N' : Mem} (h : ∀ u, Slotted L u → lenOf N' u = lenOf N u) (a : Nat) : cleared L N' a = cleared L N a := by
  unfold cleared
  rw [← Array.any_toList, ← Array.any_toList, Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, ⟨h1, h2⟩, h3⟩; exact ⟨r, hr, ⟨h1, by rw [← h _ ⟨r, hr, h1, rfl⟩]; exact h2⟩, h3⟩
  · rintro ⟨r, hr, ⟨h1, h2⟩, h3⟩; exact ⟨r, hr, ⟨h1, by rw [h _ ⟨r, hr, h1, rfl⟩]; exact h2⟩, h3⟩

/-- No account has outgrown its room. -/
def fits (L : Lay) (M : Mem) : Bool := L.slots.all fun s => s.dup.isSome || lenOf M s.use.t ≤ L.roomOf s.use.t

theorem fits_same {L : Lay} {N N' : Mem} (h : ∀ u, Slotted L u → lenOf N' u = lenOf N u) : fits L N' = fits L N := by
  unfold fits
  rw [← Array.all_toList, ← Array.all_toList, Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have one : ∀ r ∈ L.slots.toList, r.dup.isSome = true ∨ lenOf N' r.use.t = lenOf N r.use.t := fun r hr => by
    cases hd : r.dup with
    | none => exact .inr (h _ ⟨r, hr, hd, rfl⟩)
    | some i => exact .inl rfl
  exact ⟨fun g r hr => (one r hr).elim .inl fun e => e ▸ g r hr, fun g r hr => (one r hr).elim .inl fun e => e ▸ g r hr⟩

theorem settle_eq (L : Lay) (M : Mem) : settle L M = if fits L M = true then some fun a => if cleared L M a = true then 0 else M a else none := rfl

/-- **End.** -/
theorem back_like (hw : Whole c) (hl : SameLayout s.mem n) {c₁ c₂ : Invocation t} {v w x y : VmState} {W : Spot → Prop} (h1 : CpiSolana.ask c h s = .run c₁ v)
    (h2 : CpiSolana.ask { c with accounts := A } h (withMem s n) = .run c₂ w) (hc : Same c₁ c₂) (hy : y = withMem x y.mem) (hf : Follow W v.mem w.mem x.mem y.mem)
    (hr : ∀ p, backReads c h s p → byteAt s.mem p = byteAt n p) :
    match CpiSolana.back c h s c₁ (.of x), CpiSolana.back { c with accounts := A } h (withMem s n) c₂ (.of y) with
    | some a, some b => b = withMem a b.mem ∧ Follow (backWrites c h s c₁ (.of x) W) s.mem n a.mem b.mem
    | none, none => True
    | _, _ => False := by
  obtain ⟨-, B, rfl⟩ := hc
  obtain ⟨st, a1, cu, rfl⟩ := ask_run hw h1
  obtain ⟨-, a2, cu', rfl⟩ := ask_run (c := { c with accounts := A }) (s := withMem s n) ⟨hw.ok, hw.shows⟩ h2
  have a2 : B = Invocation.left { c with accounts := A } n.input.data := a2
  have hcu : y.cu = x.cu := by rw [hy]; rfl
  have hrd : (y.returnData, y.returnProgramId) = (x.returnData, x.returnProgramId) := by rw [hy]; rfl
  -- a byte of the accounts as the two programs left them
  have out : ∀ {j' a}, c₁.frame.pos a = some j' → ¬ W (.flat .input j') → x.mem.input.data.get! j' = c.left s.mem.input.data a ∧ y.mem.input.data.get! j' = B a := by
    intro j' a hp hW
    obtain ⟨k1, k2⟩ := hf.kept _ hW
    have la := pos_lay st.whole.ok hp
    have hb := lay_bound st.whole.ok la
    rw [entry_byte, ite_eq_left hb, la] at k1
    have k2 : byteAt y.mem (.flat .input j') = byteAt (c₁.frame.entry c₁.program.code (Invocation.left { c with accounts := A } n.input.data) cu').mem (.flat .input j') := k2
    rw [entry_byte, ite_eq_left hb, la] at k2
    exact ⟨k1, k2.trans (congrFun a2 a).symm⟩
  have lens : ∀ u, Slotted c₁.lay u → ∀ i, i < 8 → c₁.left x.mem.input.data (metaAt u + 32 + i) =
      Invocation.left { c₁ with accounts := B } y.mem.input.data (metaAt u + 32 + i) := by
    intro u hu i hi
    obtain ⟨j', hj'⟩ := st.whole.len hu hi
    rw [left_at hj', left_at (c := { c₁ with accounts := B }) hj']
    by_cases hW : W (.flat .input j')
    · exact hf.stored _ hW
    · obtain ⟨g1, g2⟩ := out hj' hW
      rw [g1, g2, a2]
      exact held_same (fun i hi => hw.len (st.slots u hu) hi) (fun p hp => hr p ⟨c₁, _, u, h1, hu, hp⟩) hi
  have len' : ∀ u, Slotted c₁.lay u → lenOf (Invocation.left { c₁ with accounts := B } y.mem.input.data) u = lenOf (c₁.left x.mem.input.data) u :=
    fun u hu => (len_same (lens u hu)).symm
  unfold CpiSolana.back
  dsimp only [Left.of]
  rw [settle_eq, settle_eq, fits_same len']
  by_cases hft : fits c₁.lay (c₁.left x.mem.input.data) = true
  case neg => rw [ite_eq_right hft, ite_eq_right hft]; trivial
  rw [ite_eq_left hft, ite_eq_left hft]
  dsimp only [Option.bind_some]
  generalize hN : c₁.left x.mem.input.data = N at *
  generalize hN' : Invocation.left { c₁ with accounts := B } y.mem.input.data = N' at *
  have clr := cleared_same len'
  rcases give_follow (F := c.frame) (cfg := c.cfg) (m := s.mem) (n := n) (N := fun a => if cleared c₁.lay N a = true then 0 else N a) (N' := fun a => if cleared c₁.lay N' a = true then 0 else N' a)
      (W := fun a => cleared c₁.lay N a = true ∨ ∃ j', c₁.frame.pos a = some j' ∧ W (.flat .input j')) (back := c₁.back) hl
      (fun a ha => by
        rw [clr]
        split
        · rfl
        · rename_i g
          obtain ⟨j', hj', hW⟩ := ha.resolve_left g
          rw [← hN, ← hN', left_at hj', left_at (c := { c₁ with accounts := B }) hj']
          exact hf.stored _ hW)
      (fun j a ha hW => by
        rw [clr, ite_eq_right fun g => hW (.inl g), ite_eq_right fun g => hW (.inl g)]
        have hj := lay_pos hw.ok ha
        rw [← left_at hj s.mem.input.data, ← left_at (c := { c with accounts := A }) hj n.input.data, ← a2, ← hN, ← hN']
        cases hp : c₁.frame.pos a with
        | some j' =>
          rw [left_at hp, left_at (c := { c₁ with accounts := B }) hp]
          exact out hp fun g => hW (.inr ⟨j', hp, g⟩)
        | none =>
          constructor
          · show (match c₁.frame.pos a with | some j => _ | none => c₁.accounts a) = _
            rw [hp, a1]
          · show (match c₁.frame.pos a with | some j => _ | none => B a) = _
            rw [hp])
      (fun q hq => len_same fun i hi => by
        rw [clr, lens q.1 (st.back q hq) i hi]) with ⟨g1, g2⟩ | ⟨g, g', g1, g2, g3⟩
  · have g2 : give c.frame c.cfg (fun a => if cleared c₁.lay N' a = true then 0 else N' a) c₁.back n = none := g2
    simp only [withMem, g1]
    rw [g2]; trivial
  · simp only [withMem, g1]
    rw [g2]
    refine ⟨?_, ?_⟩
    · simp only [Prod.mk.injEq] at hrd
      simp only [hcu, hrd.1, hrd.2]
    · subst hN; exact g3

end

/-- **Solana's runtime keeps the promise**, with what `solanaCallView` says that it reads and stores: a byte of an account counts as read in the caller if the called program, or one that it calls,
reads it, and not because it was handed on. The accounts of the two runs may differ in all that was not read. -/
theorem cpiSolana_runtimeLike (t : Transaction) (hcr : t.sys.crypto.Sized) :
    RuntimeLike (solanaCallView t) (CpiNative.progs fun c : Invocation t => c.program.program) Same (runtime t) (runtime t) where
  program he := by obtain ⟨-, A, rfl⟩ := he; rfl
  calls _ := rfl
  base _ _ _ he := by obtain ⟨-, A, rfl⟩ := he; exact own_like hcr _ A
  ask {c _} h s u he ha hr := by
    obtain ⟨hw, A, rfl⟩ := he
    obtain ⟨e, hl⟩ := ha
    generalize u.mem = n at e hl hr ⊢
    subst e
    have g := ask_like (A := A) hw hl hr
    revert g
    rw [show (runtime t).ask = CpiSolana.ask from rfl]
    cases CpiSolana.ask c h s <;> cases CpiSolana.ask { c with accounts := A } h (withMem s n) <;> exact id
  back h s u c₁ c₂ v w x y W he ha h1 h2 hc hy hf hr := by
    obtain ⟨hw, A, rfl⟩ := he
    obtain ⟨e, hl⟩ := ha
    generalize u.mem = n at e hl hr ⊢
    subst e
    exact back_like hw hl h1 h2 hc hy hf hr

/-- An invocation whose input `layOut` made may be the first one, with more spans for its instruction's data as well. -/
theorem whole_layOut {ln lim : Nat → Nat} {uses : List Use} {pid prog z : Nat} {v : Version} {c : Invocation t} (hL : c.lay = layOut t.shape ln lim uses pid prog v z) (hF : c.frame.Ok)
    (hs : ∀ s ∈ (layOut t.shape ln lim uses pid prog v z).frame.spans.toList, s ∈ c.frame.spans.toList) : Whole c := ⟨hF, by rw [hL]; exact layOut_shows hs⟩

open Decompile.ChunkReads Decompile.EarlyKernel Decompile.PathWindow in
/-- **From the masks of the accounts to the block, for Solana programs that call each other.** The early run began in `s`, as invocation `c`, and the turn finds `u` and `e`. If every account passes `accountTier` and
`chunkMergeOk`, the run at the turn ends as the early one did, and the merged image decodes to its full account state. Read marks are owed for what `solanaCallView` lists, `d` calls deep. -/
theorem cpiSolana_chunk_commit_sound (t : Transaction) (hcr : t.sys.crypto.Sized) {M : SpotAccountMap} {w : Nat → Words} {A B P : Bank} {x y : Nat → Bool} (d : Nat) {c e : Invocation t} (he : Same c e) (fuel : Nat)
    {s u s' : VmState} {code : ExitCode} (ha : RunReads.Alike s u) (hl : SameLayout s.mem s'.mem)
    (h : HostOwes M w (runReads c.program.program.text.prog (viewOf (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) (solanaCallView t) d c)
      (cpi (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) d c) fuel s) s.mem u.mem A B x y)
    (hw : MarksWrites M w (runWrites c.program.program.text.prog (viewOf (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) (solanaCallView t) d c)
      (cpi (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) d c) fuel s))
    (hok : ∀ a, a < M.numAccts → (w a).tier (B a).lam ≠ 0 ∧ ((w a).sameVer = true ∨ chunkMergeOk (w a).writtenChunks 0 (w a).dirtyChunks = true))
    (hrun : runFuel c.program.program.text.prog (cpi (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) d c) fuel s = .halt code s') (hP : Leaves M s'.mem A P) :
    ∃ u', SameEnd (runWrites c.program.program.text.prog (viewOf (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) (solanaCallView t) d c)
        (cpi (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) d c) fuel s) s u code s'
        (runFuel e.program.program.text.prog (cpi (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) d e) fuel u) u' ∧
      Committed M w (runWrites c.program.program.text.prog (viewOf (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) (solanaCallView t) d c)
        (cpi (CpiNative.progs fun c : Invocation t => c.program.program) (runtime t) d c) fuel s) s'.mem u.mem u'.mem P B := by
  have k := chunk_commit_vm_run_sound (cpiSolana_runtimeLike t hcr) d he fuel ha hl h hw hok hrun hP
  obtain ⟨-, A, rfl⟩ := he
  exact k

#trjitt_verify_axioms cpiSolana_runtimeLike
#trjitt_verify_axioms whole_layOut
#trjitt_verify_axioms cpiSolana_chunk_commit_sound

end Trjitt.CpiSolanaReads
