-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.PathTakeSound

/-!
# The indexed bytes of one successful run

The recorder may allow a displacement to range over most of an account. A receipt
for a particular run can compare just the word it loaded. The address must come
from that run's values, and the dependencies of the index must still be checked.
The static check, word adjustments and room conditions are those of PathTake.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-- The addresses are tape addresses, including the eight-byte lamport prefix.
    A host must still enforce its structural account and version checks. -/
def exactFootprint (t : FissionTape) (F : Footprint) (T : Array UInt64) : Footprint :=
  { F with
    reads := t.ops.toList.filterMap fun o => match o with
      | .load w a => if w = .b8 ∧ F.moves.contains a = true then none else some (a, w.bytes.toNat)
      | .loadx w a b => some (atx a (T.getD b 0), w.bytes.toNat)
      | _ => none
    whole := [] }

/-- The index is already defined at the load. The selected word stays in the
    designated slot and its recorded result is the value at this exact address. -/
theorem recorded_loadx {Ps : Array Prog} {t : FissionTape} {M : Mem} {fin : TSt}
    (hr : trun Ps t M t.ops.toList { vals := t.consts } = some fin)
    (hw : windowsIn t = true) {i a b : Nat} {w : MemWidth} (hi : i < t.ops.size)
    (ho : t.ops[i]! = .loadx w a b) :
    let p := atx a (fin.vals.getD b 0)
    b < t.consts.size + i ∧ a / 2 ^ 24 * 2 ^ 24 ≤ p ∧
      p + w.bytes.toNat ≤ a / 2 ^ 24 * 2 ^ 24 + 2 ^ 24 ∧
      fin.vals.getD (t.consts.size + i) 0 = readM M p w := by
  obtain ⟨s, s', h, h', step⟩ := before hr hi
  have hin := List.all_eq_true.mp hw i (List.mem_range.mpr hi)
  rw [ho] at step hin
  dsimp only at hin
  cases hR : rangeOf t i b with
  | none => rw [hR] at hin; cases hin
  | some r =>
    obtain ⟨lo, n⟩ := r
    rw [hR] at hin
    have hb := (rangeOf_some hR).2.1
    have hv := rangeOf_value hr (Nat.le_of_lt hi) h hR
    rw [h.v hb] at hv
    obtain ⟨l, u⟩ := windowIn_atx hin hv
    refine ⟨hb, l, u, defined h' h ?_⟩
    cases step
    rw [← h.v hb]
    rfl

/-- Byte agreement for one run suffices for the same adjusted stores and units.
    The index in the second run is forced by the tie check inside `tiePass_tied`.
    It is not supplied as an agreement hypothesis. -/
theorem take_exact_sound {Ps : Array Prog} {t : FissionTape} {F : Footprint} {M N : Mem} {fin : TSt}
    (hF : footprint t = some F)
    (hr : trun Ps t M t.ops.toList { vals := t.consts } = some fin)
    (hA : Agrees (exactFootprint t F fin.vals) fin.vals M N) :
    evalTape Ps t N = some (applyStores N (adjust M N F.marks fin.stores), fin.units) := by
  unfold footprint at hF
  dsimp only at hF
  generalize movers t 16 _ = ws at hF
  split at hF
  · rename_i hw
    rw [Bool.and_eq_true, List.isEmpty_iff] at hw
    cases hF
    obtain ⟨reads, _, needs⟩ := hA
    simp only [exactFootprint, Std.HashSet.contains_toList] at reads
    obtain ⟨_, run, tied⟩ := tiePass_tied (N := N) hr hw.2 needs fun i hi s hs => by
      have hm : t.ops[i]! ∈ t.ops.toList := by rw [getElem!_pos t.ops i hi]; simp
      generalize ho : t.ops[i]! = o at hm
      cases o with
      | load w a =>
        exact fun g => readM_congr fun k hk =>
          reads (a, w.bytes.toNat) (List.mem_filterMap.mpr ⟨_, hm, by simp only [ite_eq_right g]⟩) k hk
      | loadx w a b =>
        have hb := (recorded_loadx hr hw.1 hi ho).1
        refine readM_congr fun k hk => ?_
        rw [hs.v hb]
        exact reads (atx a (fin.vals.getD b 0), w.bytes.toNat)
          (List.mem_filterMap.mpr ⟨_, hm, rfl⟩) k hk
      | _ => trivial
    unfold evalTape
    rw [run, Option.map_some, tied.units, tied.stores]
  · cases hF

/-- The same refinement for an accepted certificate and the reference programs. -/
theorem certified_take_exact {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w = 1) :
    ∃ c, parse w = .ok c ∧ ∀ (F : Footprint), footprint c.tape = some F →
      ∀ (base : Handlers) (M N : Mem) (fin : TSt),
      trun Ps c.tape M c.tape.ops.toList { vals := c.tape.consts } = some fin →
      Agrees (exactFootprint c.tape F fin.vals) fin.vals M N →
      (∀ P ∈ Ps, ∀ n, BaseOk c.shape N P (base P n)) → Distinct c.shape N →
      ∀ L fuel, (readM N limitAt .b8).toNat = L → L < 2 ^ 40 → L ≤ fuel →
        fin.units.toNat ≤ L ∧ Promise base Ps fuel { c with limit := L } N
          (applyStores N (adjust M N F.marks fin.stores)) fin.units := by
  obtain ⟨c, hc, H⟩ := certifyWords_sound h
  refine ⟨c, hc, ?_⟩
  intro F hF base M N fin hr hA hB hD
  exact H base N _ _ hB hD (take_exact_sound hF hr hA)

#trjitt_verify_axioms recorded_loadx
#trjitt_verify_axioms take_exact_sound
#trjitt_verify_axioms certified_take_exact

namespace ExactWitness

/-- The two 516,088-byte windows in a 516,128-byte data region. The first
    four data bytes supply the displacement. Both loaded words affect a store
    and the reported units. All addresses here include the lamport prefix. -/
def slab : FissionTape where
  consts := #[0, 516080]
  ops := #[.load .b4 8, .range 2 0 1, .loadx .b8 40 3, .loadx .b8 48 3,
           .bin .add 4 5, .store .b8 6 24, .out 6 0]
  calls := #[]
  ros := #[]

def plan : Footprint :=
  { reads := [(8, 4)], whole := [0, 0], moves := [], needs := [], marks := [none] }

def initial : Mem := fun j =>
  if j = 9 then 64 else if j = 16424 then 17 else if j = 16432 then 25 else 0

def changed : Mem := fun j => if j = 72 then 1 else initial j

def result : TSt :=
  { vals := #[0, 516080, 16384, 16384, 17, 25, 42, 0, 0], stores := [(24, .b8, 42)], units := 42 }

private theorem noMovers (t : FissionTape) (k : Nat) : movers t k ∅ = ∅ := by
  have clear : ∀ xs : List Nat, xs.foldl (fun (s : Std.HashSet Nat) a => s.erase a) (∅ : Std.HashSet Nat) = ∅ := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons, Std.HashSet.erase_empty, ih]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [movers]
    split
    · rfl
    · rw [clear, ih]

theorem planned : footprint slab = some plan := by
  unfold footprint
  dsimp only
  generalize hg : Array.foldl _ _ _ = ws
  have e : ws = (∅ : Std.HashSet Nat) := hg.symm.trans (by rfl)
  have hw : windowsIn slab = true := by decide +kernel
  have hd : windowDeps slab = [.inl 0, .inl 0] := by decide +kernel
  have ht : (tiePass slab ∅).bad = [] ∧ (tiePass slab ∅).needs = [] ∧
      (tiePass slab ∅).marks = [none] := by
    unfold tiePass
    rw [← Array.foldl_toList]
    decide +kernel
  rw [e, noMovers, Std.HashSet.toList_empty, hw, hd, ht.1, ht.2.1, ht.2.2]
  simp only [Std.HashSet.contains_empty]
  rfl

theorem ran : trun #[] slab initial slab.ops.toList { vals := slab.consts } = some result := by
  rfl

theorem accepted : Agrees (exactFootprint slab plan result.vals) result.vals initial changed := by
  constructor
  · intro r hr i hi
    change r ∈ ([(8, 4), (16424, 8), (16432, 8)] : List (Nat × Nat)) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have ne : r.1 + i ≠ 72 := by
      rcases hr with rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> omega
    exact ite_eq_right ne
  · intro u hu
    cases hu
  · intro n hn
    cases hn

/-- A real change inside both static windows. The exact receipt uses 20 bytes,
    the original whole-account check fails, and the adjusted run stores 42. -/
theorem changed_inside_windows :
    (exactFootprint slab plan result.vals).reads = [(8, 4), (16424, 8), (16432, 8)] ∧
    ¬ Agrees plan result.vals initial changed ∧
    evalTape #[] slab changed = some (writeM changed 24 .b8 42, 42) := by
  refine ⟨rfl, ?_, take_exact_sound planned ran accepted⟩
  intro h
  exact absurd (h.whole 0 (by decide) 72 (by decide)) (by decide +kernel)

/-- Keeping just the old indexed words and dropping the index source is unsound.
    Resetting the displacement to zero leaves both old words alone but changes the
    units and the store from 42 to zero. -/
theorem index_source_matters :
    let other : Mem := fun j => if j = 9 then 0 else initial j
    readM other 16424 .b8 = readM initial 16424 .b8 ∧
    readM other 16432 .b8 = readM initial 16432 .b8 ∧
    evalTape #[] slab other = some (writeM other 24 .b8 0, 0) ∧
    evalTape #[] slab other ≠ some (writeM other 24 .b8 42, 42) := by
  dsimp only
  have hz : evalTape #[] slab (fun j => if j = 9 then 0 else initial j) =
      some (writeM (fun j => if j = 9 then 0 else initial j) 24 .b8 0, 0) := by rfl
  refine ⟨rfl, rfl, hz, ?_⟩
  intro h
  have bad : (0 : UInt64) = 42 := congrArg Prod.snd (Option.some.inj (hz.symm.trans h))
  exact absurd bad (by decide)

end ExactWitness

#trjitt_verify_axioms ExactWitness.changed_inside_windows
#trjitt_verify_axioms ExactWitness.index_source_matters

end Trjitt.Decompile.FissionCert
