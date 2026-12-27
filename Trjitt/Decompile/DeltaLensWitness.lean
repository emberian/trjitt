-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.DeltaLensExtract

/-!
# Two transactions for which all of this holds

A mint with a supply of 1000 at byte 36, and a directory of 256 bytes. One transaction burns 5 and fills the slot at byte 128 of the directory, the other mints 7 and fills the slot at byte 192.
Both write both accounts. Both ran early, on the same bank.
-/

set_option autoImplicit false

namespace Trjitt.Decompile.DeltaLens
open Sbpf FissionCert PathWindow EarlyRun EarlyKernel

namespace Witness

deriving instance DecidableEq for Footprint

/-- `tieStep` with the words that move given by a predicate. -/
def tieStepP (t : FissionTape) (p : Nat → Bool) (h : TieSt) : FissionOp → TieSt
  | .load w a => h.push (if w = .b8 ∧ p a = true then .moves a else .same)
  | o => tieStep t {} h o

theorem tieStep_eq (t : FissionTape) (ws : Std.HashSet Nat) (h : TieSt) (o : FissionOp) : tieStep t ws h o = tieStepP t (fun a => ws.contains a) h o := by cases o <;> rfl

theorem blamed_nil {t : FissionTape} {h : TieSt} (hb : h.bad = []) : blamed t h = [] := by
  unfold blamed
  dsimp only
  rw [hb, List.foldl_nil]
  suffices ∀ k (hk : k ≤ t.ops.size), (k.foldRev (init := (({}, []) : Std.HashSet Nat × List Nat)) fun i (hi : i < k) S =>
      if S.1.contains (t.consts.size + i) then
        let more (l : List Nat) := (l.foldl (fun s a => if h.tie a = .same then s else s.insert a) S.1, S.2)
        match t.ops[i]! with
        | .load _ a => (S.1, a :: S.2)
        | .bin _ a b => more [a, b]
        | .un _ a => more [a]
        | _ => S
      else S) = ({}, []) from congrArg Prod.snd (this _ (Nat.le_refl _))
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Nat.foldRev_succ]
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

/-- The footprint of a tape with one word of eight bytes, which moves. -/
theorem footprint_one {t : FissionTape} {a : Nat} {h : TieSt}
    (hs : t.ops.foldl (fun s o => match o with | .load .b8 a => if a / 2 ^ 24 < 126 ∧ (a % 2 ^ 24 = 0 ∨ 8 ≤ a % 2 ^ 24) then s.insert a else s | _ => s) ({} : Std.HashSet Nat) = ({} : Std.HashSet Nat).insert a)
    (hp : t.ops.toList.foldl (tieStepP t fun x => a == x) (.start t) = h) (hb : h.bad = []) (hw : windowsIn t = true) :
    footprint t = some {
      reads := (t.ops.toList.filterMap fun o => match o with
        | .load w x => if w = .b8 ∧ (a == x) = true then none else some (x, w.bytes.toNat)
        | _ => none) ++ (windowDeps t).filterMap Sum.getRight?
      whole := (windowDeps t).filterMap Sum.getLeft?
      moves := [a], needs := h.needs, marks := h.marks } := by
  have hc : ∀ x, (({} : Std.HashSet Nat).insert a).contains x = (a == x) := fun x => by rw [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false]
  have ht : tiePass t (({} : Std.HashSet Nat).insert a) = h := by
    unfold tiePass
    rw [← Array.foldl_toList, ← hp]
    congr 1
    funext h o
    rw [tieStep_eq]
    congr 1
    funext x; exact hc x
  have hm : movers t 16 (({} : Std.HashSet Nat).insert a) = ({} : Std.HashSet Nat).insert a := by
    unfold movers
    rw [ht, blamed_nil hb]
  have hl : (({} : Std.HashSet Nat).insert a).toList = [a] := by
    have := Std.HashSet.toList_insert_perm (m := ({} : Std.HashSet Nat)) (k := a)
    simpa using this
  unfold footprint
  dsimp only
  generalize hg : Array.foldl _ _ _ = ws
  obtain rfl : ws = ({} : Std.HashSet Nat).insert a := hg.symm.trans hs
  rw [hm, ht, hw, hb, hl]
  simp only [hc]
  rfl

/-- The supply, and the slot at `o` of the directory, in the memory of a tape. -/
def supplyAt : Nat := 8 + 36
def slotAt (o : Nat) : Nat := 2 ^ 24 + 8 + o

/-- Is the mint made? `sum` is what becomes of the supply, by `n`. Is the slot free? Then `v` is stored to it. -/
def tape (n v : UInt64) (o : Nat) (sum : Array FissionOp) : FissionTape where
  consts := #[n, 1, v]
  ops := #[.load .b1 (8 + 45), .guard 3 true, .load .b8 supplyAt] ++ sum ++ #[.load .b4 (slotAt o), .guard 10 false, .store .b8 2 (slotAt o), .out 1 0]
  calls := #[]
  ros := #[]

/-- There must be 5, and they are taken. -/
def burn : FissionTape := tape 5 77 128 #[.bin .ltu 5 0, .guard 6 false, .bin .sub 5 0, .store .b8 8 supplyAt]
/-- 7 are added, and the sum is not less than 7. -/
def mint : FissionTape := tape 7 88 192 #[.bin .add 5 0, .bin .ltu 6 0, .guard 7 false, .store .b8 6 supplyAt]

def footBurn : Footprint := { reads := [(53, 1), (slotAt 128, 4)], whole := [], moves := [supplyAt], needs := [.side 5 (some 0) supplyAt], marks := [none, some supplyAt] }
def footMint : Footprint := { reads := [(53, 1), (slotAt 192, 4)], whole := [], moves := [supplyAt], needs := [.side 6 (some 0) supplyAt], marks := [none, some supplyAt] }

theorem burn_foot : footprint burn = some footBurn := by
  rw [footprint_one (a := supplyAt) (t := burn) rfl rfl (by decide +kernel) (by decide +kernel)]
  decide +kernel
theorem mint_foot : footprint mint = some footMint := by
  rw [footprint_one (a := supplyAt) (t := mint) rfl rfl (by decide +kernel) (by decide +kernel)]
  decide +kernel

def acctOf (n : Nat) : Acct := { key := none, owner := .empty, dlen := n, exec := false, signer := false, writable := true, rent := 0, prog := none }
def member (t : FissionTape) : Member where
  Ps := #[]
  cert := { tape := t, shape := { accts := #[acctOf 82, acctOf 256], ixs := #[], heap := 0, rentVar := .empty }, wins := #[], limit := 0, code := 0 }
  acct s := s
  own _ := 0
  fee := 0
  base _ _ := default

/-- The mint: 1000 at byte 36, six decimals, made. -/
def mintAcct : AcctSt := ⟨1461600, fun _ => 0, 82, fun o => if o = 36 then 0xE8 else if o = 37 then 3 else if o = 44 then 6 else if o = 45 then 1 else 0⟩
def directory : AcctSt := ⟨2672640, fun _ => 0, 256, fun o => if o = 0 then 9 else 0⟩
def early : Bank := fun g => if g = 0 then mintAcct else if g = 1 then directory else .gone

def final (t : FissionTape) (B : Bank) : TSt := (trun #[] t ((member t).view B) t.ops.toList { vals := t.consts }).getD { vals := #[] }
/-- The bank after the tape has run on `B`, in order. -/
def after (t : FissionTape) (B : Bank) : Bank := fun g => match evalTape #[] t ((member t).view B) with
  | some (M, _) => readAcct M ((member t).view B) g
  | none => .gone
def lens (t : FissionTape) (F : Footprint) (s : Nat) : AcctLens := lensOf 6 ((member t).view early) F (final t early) s
/-- What the host stores of account `s` when it takes the early result of `t` and finds the bank `B`. -/
def taken (t : FissionTape) (F : Footprint) (B : Bank) (s : Nat) : AcctSt := hostTake (lens t F s) 6 (early s) (after t early s) (B s)

theorem some_getD {α : Type} {o : Option α} (h : o.isSome = true) (d : α) : o = some (o.getD d) := by cases o <;> first | rfl | cases h

/-- The pieces of 64 bytes that the other transaction changed: of the mint the first, of the directory the one of its slot. -/
def dirtyBy (o : Nat) (s : Nat) : UInt64 := if s = 0 then chunkBit 36 6 else chunkBit o.toUInt64 6

/-- **Both orders, and both by early results.** The supply of the mint at byte 36 moves, and the pieces of the directory are apart. Each result of the common bank is taken after the other transaction: it passes
(the mint because everything but the supply is the same, the directory because the pieces are apart, with nothing compared), the run in order gives what the host stores, and in both orders the supply is 1002 and
both slots are filled. With a supply that is less than what is burnt the result does not pass. -/
theorem witness_mint_supply_off36_and_disjoint_lens_commute :
    (lens burn footBurn 0).rooms = [(36, 6, none_)] ∧ (lens mint footMint 0).rooms = [(36, 1, none_ - 7)] ∧
    (∃ M, evalTape #[] burn ((member burn).view (after mint early)) = some (M, 1) ∧ ∀ s, s < 2 → readAcct M ((member burn).view (after mint early)) s = taken burn footBurn (after mint early) s) ∧
    (∃ M, evalTape #[] mint ((member mint).view (after burn early)) = some (M, 1) ∧ ∀ s, s < 2 → readAcct M ((member mint).view (after burn early)) s = taken mint footMint (after burn early) s) ∧
    (∀ s, s < 2 → ∀ o, o < 256 → (taken burn footBurn (after mint early) s).data o = (taken mint footMint (after burn early) s).data o) ∧
    dataWord (taken burn footBurn (after mint early) 0) 36 = 1002 ∧
    dataWord (taken burn footBurn (after mint early) 1) 128 = 77 ∧ dataWord (taken burn footBurn (after mint early) 1) 192 = 88 ∧
    (lens burn footBurn 1).ok (after mint early 1) (dirtyBy 192 1) false = true ∧
    (lens burn footBurn 0).ok (writeDataWord (after mint early 0) 36 4) (dirtyBy 192 0) true = false := by
  have fits : (member burn).fits early = true ∧ (member mint).fits early = true ∧ (member burn).fits (after mint early) = true ∧ (member mint).fits (after burn early) = true := by decide +kernel
  have two : ∀ {P : Nat → Prop}, P 0 → P 1 → ∀ s, s < 2 → P s := fun h0 h1 s hs => by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> assumption
  have past : ∀ {t : FissionTape} {s o : Nat}, s < 2 → (after t early s).len ≤ 256 → 256 ≤ o → (after t early s).data o = 0 := fun {t s o} _ hl ho => by
    unfold after at hl ⊢
    split at hl
    · unfold readAcct at hl ⊢
      split at hl <;> rename_i g
      · rw [ite_eq_left g]; rfl
      · rw [ite_eq_right g]; dsimp only at hl ⊢; exact ite_eq_right (by omega)
    · rfl
  have pastE : ∀ {s o : Nat}, s < 2 → 256 ≤ o → (early s).data o = 0 := fun {s o} hs ho => by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · show (if o = 36 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · show (if o = 0 then _ else _) = _
      rw [ite_eq_right (by omega)]
  have cmp : ∀ {t u : FissionTape} {F : Footprint} {o s : Nat}, s < 2 → (after u early s).len ≤ 256 →
      (∀ k, k < 256 → (after u early s).data k ≠ (early s).data k → (dirtyBy o s &&& chunkBit k.toUInt64 6) ≠ 0) →
      (s = 0 → ∀ k, k < 256 → windowOf (lens t F s) k = none → (after u early s).data k = (early s).data k) →
      Compared (lens t F s) 6 (early s) (after u early s) (dirtyBy o s) (s == 0) := fun {t u F o s} hs hl h1 h2 =>
    { dirty := fun k hk => by
        rcases Nat.lt_or_ge k 256 with g | g
        · exact h1 k g hk
        · exact absurd (by rw [past hs hl g, pastE hs g]) hk
      rest := fun h k hk => by
        rcases Nat.lt_or_ge k 256 with g | g
        · exact h2 (by simpa using h) k g hk
        · rw [past hs hl g, pastE hs g] }
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact extractDeltaLens_tape (m := member burn) (A := early) (B := after mint early) (F := footBurn) (fin := final burn early) (shift := fun _ => 6) (L := lens burn footBurn) (dirty := dirtyBy 192) (rest := fun s => s == 0)
      (image := after burn early) (by decide) burn_foot (some_getD (by decide +kernel) _) fits.1 fits.2.2.1 (by decide +kernel) (by unfold extractDeltaLens; rw [ite_eq_left (by decide +kernel)]; rfl)
      (two (cmp (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (cmp (by decide) (by decide +kernel) (by decide +kernel) (by decide))) (by decide +kernel)
      (fun s _ => rfl) (by decide +kernel)
  · exact extractDeltaLens_tape (m := member mint) (A := early) (B := after burn early) (F := footMint) (fin := final mint early) (shift := fun _ => 6) (L := lens mint footMint) (dirty := dirtyBy 128) (rest := fun s => s == 0)
      (image := after mint early) (by decide) mint_foot (some_getD (by decide +kernel) _) fits.2.1 fits.2.2.2 (by decide +kernel) (by unfold extractDeltaLens; rw [ite_eq_left (by decide +kernel)]; rfl)
      (two (cmp (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (cmp (by decide) (by decide +kernel) (by decide +kernel) (by decide))) (by decide +kernel)
      (fun s _ => rfl) (by decide +kernel)

/-- This hand-built footprint lists the supply word twice. Both entries
    survive in the in-memory room list. The tape extractor builds its moves
    from a set, and this example does not exercise serialization.
    The adjacent word fits. A one-byte overlap fails, even for a plain store. -/
theorem move_boundaries :
    let f : Footprint := ⟨[], [], [52, supplyAt, supplyAt], [], []⟩
    let check := validFootprintFast 1 (fun _ => 82)
    (extractLensesFast 1 (fun _ => 82) (fun _ => 6) (fun _ => 0) f { vals := #[] }).map
      (fun get => (get 0).rooms.map Prod.fst) = some [44, 36, 36] ∧
    check { f with moves := [51, supplyAt] } [] = false ∧
    check { f with moves := [supplyAt], marks := [none] } [(51, .b1, 1)] = false ∧
    check { f with moves := [supplyAt], marks := [none] } [(52, .b1, 1)] = true := by
  rw [← extractDeltaLens_eq_fast, ← clean_eq_fast]
  decide +kernel

/-- Window starts use the tape's modular displacements. Only a read starting at
    byte zero may touch lamports. The span limit includes the last load's width. -/
theorem window_boundaries :
    windowDep (slotAt 72) 8 (some (0 - 8, 24)) = .inr (slotAt 64, 32) ∧
    windowDep (slotAt 0) 8 (some (16, 4088)) = .inr (slotAt 16, 4096) ∧
    windowDep (slotAt 0) 8 (some (16, 4089)) = .inl 1 ∧
    windowDep 0 4 (some (0, 4)) = .inr (0, 8) ∧
    windowDep 0 1 (some (1, 0)) = .inl 0 ∧
    windowDep 0 8 (some (0, 1)) = .inl 0 ∧
    windowsIn { consts := #[], ops := #[.loadx .b8 8 0], calls := #[], ros := #[] } = false ∧
    windowIn (2 ^ 24 - 8) 8 (some (0, 1)) = false := by
  decide +kernel

end Witness

#trjitt_verify_axioms Witness.window_boundaries

#trjitt_verify_axioms Witness.move_boundaries

#trjitt_verify_axioms Witness.witness_mint_supply_off36_and_disjoint_lens_commute

end Trjitt.Decompile.DeltaLens
