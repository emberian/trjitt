-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.ShiftTapeSound

/-!
# A tape cut in three

`fx_build_shape` (`sim/pool_fission.c`) cuts the tape of a recorded transaction by what an operation needs. What depends on
the transaction's own bytes alone goes to the pre tape. What depends on accounts it shares with others, and what decides
whether the recording holds, goes to the reduce tape. The bytes it leaves in its own accounts go to the post tape.

Here a cut is a label for every operation, 0, 1 or 2 (`Labels`). `spass` runs the operations of one label and takes the values
of the earlier passes as given. `cutOk` is a check on the labels, which may come from anywhere:

* an operation uses values of its own pass and of earlier ones;
* a load from a shared account, and a store to one, are in pass 1, and every other load and store is not;
* what can end a run, a guard, a call or a table lookup, is in pass 0 or 1, and pass 2 gives the compute units;
* a sum, and a call with its results, stay in one pass;
* a window (LOADX, STOREX) stays in one account, by the bounds of the RANGE that it is entered through. The batch engine has no windows, but the recordings that are certified do.

`cut_sound`: if the passes run, pass 0 and 2 on a memory that is right for the transaction's own accounts and pass 1 on one
that is right for the shared ones, then the tape runs on the whole memory, and leaves in each part what the passes of
that part store. `post_total`: pass 2 always runs.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf
set_option linter.deprecated false

/-! ## What an operation does -/

/-- What one operation adds to the state. -/
structure Eff where
  val : UInt64
  acc : Option (Nat × Nat) := none
  call : Option (Array UInt64 × Nat) := none
  store : Option (Nat × MemWidth × UInt64) := none
  unit : Option UInt64 := none

def TSt.add (s : TSt) (e : Eff) : TSt :=
  { vals := s.vals.push e.val
    acca := (e.acc.map (·.1)).getD s.acca
    accb := (e.acc.map (·.2)).getD s.accb
    outs := (e.call.map (·.1)).getD s.outs
    steps := (e.call.map (·.2)).getD s.steps
    stores := match e.store with | some q => q :: s.stores | none => s.stores
    units := e.unit.getD s.units }

/-- `tstep` as a function of the values it looks at: `v`, the sums, and the last call's results. -/
def eff (Ps : Array Prog) (t : FissionTape) (M : Mem) (v : Nat → UInt64) (acc : Nat × Nat) (outs : Array UInt64 × Nat) : FissionOp → Option Eff
  | .nop => some { val := 0 }
  | .load w a => some { val := readM M a w }
  | .bin op a b => some { val := op.eval (v a) (v b) }
  | .un op a => some { val := op.eval (v a) }
  | .call i =>
    match t.calls[i]? with
    | none => none
    | some c =>
      match c.eval Ps (c.regs.map v) (c.ins.map fun q => v q.2.2) with
      | none => none
      | some (k, r0, o) => some { val := r0, call := some (o, k) }
  | .callout k i => some { val := if k < (t.calls.getD i default).outs.size then outs.1.getD k 0 else outs.2.toUInt64 }
  | .accz => some { val := 0, acc := some (0, 0) }
  | .acca a => some { val := 0, acc := some ((acc.1 + (v a).toNat) % 2 ^ 128, acc.2) }
  | .accb a => some { val := 0, acc := some (acc.1, (acc.2 + (v a).toNat) % 2 ^ 128) }
  | .acceq => some { val := bit (acc.1 == acc.2) }
  | .guard a pol => if (v a != 0) = pol then some { val := 0 } else none
  | .store w a at' => some { val := 0, store := some (at', w, v a) }
  | .out a slot => some { val := 0, unit := if slot = 0 then some (v a) else none }
  | .roload w a p =>
    match Ps[t.ros.getD p 0]? with
    | none => none
    | some P =>
      let base := if P.p.version = .v3 then 0 else P.roVaddr
      if base ≤ v a ∧ (v a - base).toNat + w.bytes.toNat ≤ P.ro.size then some { val := readInput P.ro w (v a - base).toNat } else none
  | .range a b c => if v a - v b ≤ v c then some { val := v a } else none
  | .loadx w at' b => some { val := readM M (atx at' (v b)) w }
  | .storex w a b at' => some { val := 0, store := some (atx at' (v b), w, v a) }

theorem tstep_eff (Ps : Array Prog) (t : FissionTape) (M : Mem) (s : TSt) (o : FissionOp) :
    tstep Ps t M s o = (eff Ps t M s.v (s.acca, s.accb) (s.outs, s.steps) o).map s.add := by
  cases o with
  | call i =>
    simp only [tstep, eff]
    cases t.calls[i]? with
    | none => rfl
    | some c =>
      dsimp only
      cases c.eval Ps (c.regs.map s.v) (c.ins.map fun q => s.v q.2.2) with
      | none => rfl
      | some r => rfl
  | guard a pol => simp only [tstep, eff]; split <;> rfl
  | out a slot => simp only [tstep, eff]; split <;> rfl
  | roload w a p =>
    simp only [tstep, eff]
    cases Ps[t.ros.getD p 0]? with
    | none => rfl
    | some P =>
      dsimp only
      generalize (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = base
      by_cases h : base ≤ s.v a ∧ (s.v a - base).toNat + w.bytes.toNat ≤ P.ro.size
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl
  | range a b c => simp only [tstep, eff]; split <;> rfl
  | _ => rfl

/-- The values an operation reads, with those of a call. -/
def FissionTape.uses (t : FissionTape) : FissionOp → List Nat
  | .call i => match t.calls[i]? with
    | some c => c.regs.toList ++ c.ins.toList.map (·.2.2)
    | none => []
  | o => o.refs

/-- It reads the running sums, or changes them; or the results of the last call. -/
def FissionOp.sums : FissionOp → Bool
  | .acca _ | .accb _ | .acceq => true
  | _ => false
def FissionOp.results : FissionOp → Bool
  | .callout .. => true
  | _ => false

theorem map_congr {α : Type} {xs : Array α} {f g : α → UInt64} (h : ∀ x ∈ xs.toList, f x = g x) : xs.map f = xs.map g := by
  apply Array.toList_inj.mp
  rw [Array.toList_map, Array.toList_map]
  exact List.map_congr_left h

/-- An operation does the same where what it looks at is the same. -/
theorem eff_congr {Ps : Array Prog} {t : FissionTape} {M N : Mem} {v v' : Nat → UInt64} {a a' : Nat × Nat} {r r' : Array UInt64 × Nat} {o : FissionOp}
    (hv : ∀ x ∈ t.uses o, v x = v' x) (hl : ∀ w c, o = .load w c → readM M c w = readM N c w) (hx : ∀ w c b, o = .loadx w c b → readM M (atx c (v' b)) w = readM N (atx c (v' b)) w)
    (ha : o.sums = true → a = a') (hr : o.results = true → r = r') : eff Ps t M v a r o = eff Ps t N v' a' r' o := by
  cases o with
  | nop | accz => rfl
  | load w c => simp only [eff]; rw [hl w c rfl]
  | bin op x y | range x y z | storex w x y c =>
    simp only [FissionTape.uses, FissionOp.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
    simp only [eff, hv]
  | un op x | guard x p | store w x c | out x c | roload w x c =>
    simp only [FissionTape.uses, FissionOp.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hv
    simp only [eff, hv]
  | acca x | accb x =>
    simp only [FissionTape.uses, FissionOp.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hv
    simp only [eff, hv, ha rfl]
  | acceq => simp only [eff, ha rfl]
  | callout k i => simp only [eff, hr rfl]
  | loadx w c b =>
    simp only [FissionTape.uses, FissionOp.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hv
    simp only [eff]; rw [hv, hx w c b rfl]
  | call i =>
    simp only [eff]
    simp only [FissionTape.uses] at hv
    cases hc : t.calls[i]? with
    | none => rfl
    | some c =>
      rw [hc] at hv
      simp only [List.mem_append, List.mem_map] at hv
      dsimp only
      rw [map_congr (xs := c.regs) fun x hx => hv x (.inl hx), map_congr (xs := c.ins) fun q hq => hv q.2.2 (.inr ⟨q, hq, rfl⟩)]

/-! ## Labels -/

/-- A pass for each operation. -/
abbrev Labels := Array Nat

/-- The pass that value `a` is from. A constant is there from the start. -/
def labOf (t : FissionTape) (lab : Labels) (a : Nat) : Nat := if a < t.consts.size then 0 else lab.getD (a - t.consts.size) 0

/-- Bytes `[a, a + w)` lie in one slot. -/
def inSlot (a : Nat) (w : MemWidth) : Bool := a % 2 ^ 24 + w.bytes.toNat ≤ 2 ^ 24

/-- The bounds of a value that a RANGE between constants let through: its lower end and its span. -/
def boundsOf (t : FissionTape) (b : Nat) : Option (UInt64 × UInt64) :=
  if t.consts.size ≤ b then
    match t.ops[b - t.consts.size]! with
    | .range _ l n => match constAt t l, constAt t n with
      | some lo, some span => some (lo, span)
      | _, _ => none
    | _ => none
  else none

/-- The window at `at'` that is entered through value `b` lies in one slot, that of `at'`. -/
def winIn (t : FissionTape) (at' : Nat) (w : MemWidth) (b : Nat) : Bool :=
  windowApart (at' / 2 ^ 24 * 2 ^ 24 + 2 ^ 24) (at' / 2 ^ 24 * 2 ^ 24 + 2 ^ 64) at' w.bytes.toNat (boundsOf t b)

theorem winIn_at {t : FissionTape} {at' b : Nat} {w : MemWidth} {v : UInt64} (h : winIn t at' w b = true) (hv : ∀ lo span, boundsOf t b = some (lo, span) → v - lo ≤ span) :
    slotOf (atx at' v) = slotOf at' ∧ inSlot (atx at' v) w = true := by
  unfold winIn at h
  cases hr : boundsOf t b with
  | none => rw [hr] at h; cases h
  | some r =>
    obtain ⟨lo, span⟩ := r
    rw [hr] at h
    have hx := ((at' % 2 ^ 24).toUInt64 + v).toNat_lt
    have hw : 1 ≤ w.bytes.toNat := by cases w <;> decide
    rcases windowApart_atx h (hv lo span hr) with g | g
    · unfold slotOf inSlot; rw [decide_eq_true_eq]
      unfold atx at g ⊢
      constructor <;> omega
    · unfold atx at g; omega

/-- Operation `i` may be in pass `k`. `hot`: the slots of shared accounts. `sum`, `res`: the passes of the last ACCZ and of the last call. -/
def opCut (t : FissionTape) (lab : Labels) (hot : Nat → Bool) (i k : Nat) (sum res : Option Nat) (o : FissionOp) : Bool :=
  decide (k < 3) && ((t.uses o).all fun a => decide (a < t.consts.size + i) && decide (labOf t lab a ≤ k)) &&
    match o with
    | .load w a => inSlot a w && (if hot (slotOf a) then k == 1 else k != 1)
    | .store w _ a => inSlot a w && (if hot (slotOf a) then k == 1 else k == 2)
    | .guard .. | .call _ | .roload .. | .range .. => decide (k < 2)
    | .out .. => k == 2
    | .acca _ | .accb _ | .acceq => sum == some k
    | .callout .. => res == some k
    | .loadx w a b => winIn t a w b && (if hot (slotOf a) then k == 1 else k != 1)
    | .storex w _ b a => winIn t a w b && (if hot (slotOf a) then k == 1 else k == 2)
    | _ => true

def nextSum (k : Nat) (sum : Option Nat) : FissionOp → Option Nat
  | .accz => some k
  | _ => sum
def nextRes (k : Nat) (res : Option Nat) : FissionOp → Option Nat
  | .call _ => some k
  | _ => res

def cutFrom (t : FissionTape) (lab : Labels) (hot : Nat → Bool) : List FissionOp → Nat → Option Nat → Option Nat → Bool
  | [], _, _, _ => true
  | o :: l, i, sum, res =>
    let k := lab.getD i 0
    opCut t lab hot i k sum res o && cutFrom t lab hot l (i + 1) (nextSum k sum o) (nextRes k res o)

/-- **The check of a cut.** -/
def cutOk (t : FissionTape) (lab : Labels) (hot : Nat → Bool) : Bool := cutFrom t lab hot t.ops.toList 0 none none

/-- Pass `k` over the operations from the `i`-th on. `prev`: the values of the passes before. -/
def spass (Ps : Array Prog) (t : FissionTape) (lab : Labels) (k : Nat) (M : Mem) (prev : Nat → UInt64) : Nat → List FissionOp → TSt → Option TSt
  | _, [], s => some s
  | i, o :: l, s =>
    if lab.getD i 0 = k then (tstep Ps t M s o).bind (spass Ps t lab k M prev (i + 1) l)
    else spass Ps t lab k M prev (i + 1) l (s.push (prev s.vals.size))

/-! ## The passes together -/

theorem add_v {s : TSt} {e : Eff} {a : Nat} : (s.add e).v a = if a = s.vals.size then e.val else s.v a := getD_push _ _ _ _
theorem push_v {s : TSt} {x : UInt64} {a : Nat} : (s.push x).v a = if a = s.vals.size then x else s.v a := getD_push _ _ _ _

theorem spass_v {Ps : Array Prog} {t : FissionTape} {lab : Labels} {k : Nat} {M : Mem} {prev : Nat → UInt64} : ∀ (l : List FissionOp) (i : Nat) (s r : TSt),
    spass Ps t lab k M prev i l s = some r → ∀ a, a < s.vals.size → r.v a = s.v a := by
  intro l
  induction l with
  | nil => intro i s r h a _; cases h; rfl
  | cons o l ih =>
    intro i s r h a ha
    unfold spass at h
    split at h
    · rw [tstep_eff, Option.bind_map, Option.bind_eq_some_iff] at h
      obtain ⟨e, -, h⟩ := h
      rw [ih _ _ _ h a (by simp [TSt.add]; omega), add_v, if_neg (by omega)]
    · rw [ih _ _ _ h a (by simp [TSt.push]; omega), push_v, if_neg (by omega)]

/-- A pass beside the whole run. -/
structure Beside (t : FissionTape) (lab : Labels) (hot : Nat → Bool) (k : Nat) (sum res : Option Nat) (s w : TSt) : Prop where
  size : s.vals.size = w.vals.size
  vals : ∀ a, a < w.vals.size → labOf t lab a ≤ k → s.v a = w.v a
  sums : sum = some k → (s.acca, s.accb) = (w.acca, w.accb)
  results : res = some k → (s.outs, s.steps) = (w.outs, w.steps)
  stores : s.stores = w.stores.filter fun q => if hot (slotOf q.1) then k == 1 else k == 2
  units : k = 2 → s.units = w.units
  slots : ∀ q ∈ w.stores, inSlot q.1 q.2.1 = true

section
variable {Ps : Array Prog} {t : FissionTape} {lab : Labels} {hot : Nat → Bool} {i k k' : Nat} {sum res : Option Nat} {o : FissionOp} {s w : TSt}

theorem opCut_lt (h : opCut t lab hot i k sum res o = true) : k < 3 := by
  unfold opCut at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

theorem opCut_uses (h : opCut t lab hot i k sum res o = true) : ∀ a ∈ t.uses o, a < t.consts.size + i ∧ labOf t lab a ≤ k := by
  unfold opCut at h; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h; exact h.1.2

/-- The values that a RANGE let through are within its bounds. -/
def Ranged (t : FissionTape) (i : Nat) (v : Nat → UInt64) : Prop := ∀ b, b < t.consts.size + i → ∀ lo span, boundsOf t b = some (lo, span) → v b - lo ≤ span

/-- An operation of the pass itself does in the whole run what it does in the pass. -/
theorem Beside.own {M N : Mem} (H : Beside t lab hot k sum res s w) (hc : opCut t lab hot i k sum res o = true) (hw : w.vals.size = t.consts.size + i)
    (hl : ∀ v a, o = .load v a → readM M a v = readM N a v) (hlx : ∀ v a b, o = .loadx v a b → readM M (atx a (w.v b)) v = readM N (atx a (w.v b)) v) {e : Eff} (h : eff Ps t M s.v (s.acca, s.accb) (s.outs, s.steps) o = some e) :
    eff Ps t N w.v (w.acca, w.accb) (w.outs, w.steps) o = some e := by
  rw [← h]
  symm
  refine eff_congr (fun a ha => ?_) hl hlx (fun hs => ?_) fun hr => ?_
  · obtain ⟨h1, h2⟩ := opCut_uses hc a ha; exact H.vals a (by omega) h2
  · refine H.sums ?_; unfold opCut at hc; cases o <;> simp_all [FissionOp.sums]
  · refine H.results ?_; unfold opCut at hc; cases o <;> simp_all [FissionOp.results]

/-- What an operation of pass `k` adds, seen from that pass. -/
theorem eff_kinds {M : Mem} {v : Nat → UInt64} {a : Nat × Nat} {r : Array UInt64 × Nat} (hc : opCut t lab hot i k sum res o = true) (hg : Ranged t i v) {e : Eff} (h : eff Ps t M v a r o = some e) :
    (∀ q, e.store = some q → (if hot (slotOf q.1) then k = 1 else k = 2) ∧ inSlot q.1 q.2.1 = true) ∧ (e.unit ≠ none → k = 2) ∧
      ((∃ x, e.acc = some x) → nextSum k sum o = some k) ∧ (e.acc = none → nextSum k sum o = sum) ∧
      ((∃ x, e.call = some x) → nextRes k res o = some k) ∧ (e.call = none → nextRes k res o = res) := by
  have hu := opCut_uses hc
  unfold opCut at hc
  cases o with
  | call j =>
    simp only [eff] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [nextSum, nextRes]
  | guard x p => simp only [eff] at h; split at h <;> cases h; simp [nextSum, nextRes]
  | range x y z => simp only [eff] at h; split at h <;> cases h; simp [nextSum, nextRes]
  | roload wd x p =>
    simp only [eff] at h
    split at h
    · cases h
    · rename_i P _
      generalize (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = base at h
      by_cases g : base ≤ v x ∧ (v x - base).toNat + wd.bytes.toNat ≤ P.ro.size
      · rw [if_pos g] at h; cases h; simp [nextSum, nextRes]
      · rw [if_neg g] at h; cases h
  | store wd x c =>
    cases h
    simp only [Bool.and_eq_true] at hc
    refine ⟨fun q hq => ?_, by simp, by simp, by simp [nextSum], by simp, by simp [nextRes]⟩
    cases hq
    refine ⟨?_, hc.2.1⟩
    have := hc.2.2
    split at this <;> rename_i g <;> simp only [g, if_true, if_false, Bool.false_eq_true] <;> simpa using this
  | out x c =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨by simp, fun _ => hc.2, by simp, by simp [nextSum], by simp, by simp [nextRes]⟩
  | acca x | accb x =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨by simp, by simp, fun _ => hc.2, by simp, by simp, by simp [nextRes]⟩
  | storex wd x b c =>
    cases h
    simp only [Bool.and_eq_true] at hc
    refine ⟨fun q hq => ?_, by simp, by simp, by simp [nextSum], by simp, by simp [nextRes]⟩
    cases hq
    obtain ⟨g1, g2⟩ := winIn_at (v := v b) hc.2.1 (hg b (hu b (by simp [FissionTape.uses, FissionOp.refs])).1)
    refine ⟨?_, g2⟩
    dsimp only
    rw [g1]
    have := hc.2.2
    split at this <;> rename_i g <;> simp only [g, if_true, if_false, Bool.false_eq_true] <;> simpa using this
  | _ => cases h; simp [nextSum, nextRes]

theorem Beside.kept (H : Beside t lab hot k sum res s w) {e : Eff} {k' : Nat} (h : ∀ q, e.store = some q → (if hot (slotOf q.1) then k' = 1 else k' = 2) ∧ inSlot q.1 q.2.1 = true) :
    ∀ q ∈ (w.add e).stores, inSlot q.1 q.2.1 = true := by
  intro q hq
  cases hs : e.store with
  | none => simp only [TSt.add, hs] at hq; exact H.slots q hq
  | some x =>
    simp only [TSt.add, hs, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact (h _ hs).2
    · exact H.slots q hq

/-- The pass goes on beside the whole run, over an operation of its own. -/
theorem Beside.step (H : Beside t lab hot k sum res s w) (hc : opCut t lab hot i k sum res o = true)
    {M : Mem} {v : Nat → UInt64} (hg : Ranged t i v) {a : Nat × Nat} {r : Array UInt64 × Nat} {e : Eff} (h : eff Ps t M v a r o = some e) :
    Beside t lab hot k (nextSum k sum o) (nextRes k res o) (s.add e) (w.add e) := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := eff_kinds hc hg h
  refine ⟨by simp [TSt.add, H.size], fun x hx hl => ?_, fun g => ?_, fun g => ?_, ?_, fun g => ?_, H.kept k1⟩
  · rw [add_v, add_v, H.size]
    split
    · rfl
    · exact H.vals x (by simp [TSt.add] at hx; omega) hl
  · cases ha : e.acc with
    | some x => simp [TSt.add, ha]
    | none => have := H.sums (by rw [← k4 ha]; exact g); simpa [TSt.add, ha] using this
  · cases ha : e.call with
    | some x => simp [TSt.add, ha]
    | none => have := H.results (by rw [← k6 ha]; exact g); simpa [TSt.add, ha] using this
  · cases hs : e.store with
    | none => simp only [TSt.add, hs]; exact H.stores
    | some q =>
      have := (k1 q hs).1
      simp only [TSt.add, hs, List.filter_cons]
      rw [if_pos (by split at this <;> rename_i g <;> simp [g, this]), ← H.stores]
  · simp only [TSt.add, H.units g]

/-- ... and over an operation of another pass, whose value it is given. -/
theorem Beside.skip (H : Beside t lab hot k sum res s w) (hk : lab.getD i 0 = k') (hne : k' ≠ k) (hc : opCut t lab hot i k' sum res o = true) (hw : w.vals.size = t.consts.size + i)
    {M : Mem} {v : Nat → UInt64} (hg : Ranged t i v) {a : Nat × Nat} {r : Array UInt64 × Nat} {e : Eff} (h : eff Ps t M v a r o = some e) {x : UInt64} (hx : k' < k → x = e.val) :
    Beside t lab hot k (nextSum k' sum o) (nextRes k' res o) (s.push x) (w.add e) := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := eff_kinds hc hg h
  have hlab : labOf t lab w.vals.size = k' := by unfold labOf; rw [if_neg (by omega), hw, Nat.add_sub_cancel_left, hk]
  refine ⟨by simp [TSt.add, TSt.push, H.size], fun y hy hl => ?_, fun g => ?_, fun g => ?_, ?_, fun g => ?_, H.kept k1⟩
  · rw [add_v, push_v, H.size]
    split
    · rename_i hy'; exact hx (by rw [hy', hlab] at hl; omega)
    · exact H.vals y (by simp [TSt.add] at hy; omega) hl
  · cases ha : e.acc with
    | some y => rw [k3 ⟨y, ha⟩] at g; cases g; exact absurd rfl hne
    | none => have := H.sums (by rw [← k4 ha]; exact g); simpa [TSt.add, TSt.push, ha] using this
  · cases ha : e.call with
    | some y => rw [k5 ⟨y, ha⟩] at g; cases g; exact absurd rfl hne
    | none => have := H.results (by rw [← k6 ha]; exact g); simpa [TSt.add, TSt.push, ha] using this
  · cases hs : e.store with
    | none => simp only [TSt.add, TSt.push, hs]; exact H.stores
    | some q =>
      have := (k1 q hs).1
      simp only [TSt.add, TSt.push, hs, List.filter_cons]
      rw [if_neg (by split at this <;> rename_i g <;> simp [g] <;> omega)]
      exact H.stores
  · have hu : e.unit = none := by
      cases hu : e.unit with
      | none => rfl
      | some _ => exact absurd ((k2 (by simp [hu])).trans g.symm) hne
    simp only [TSt.add, TSt.push, hu, Option.getD_none]; exact H.units g

end

/-- The memories the passes run on are right where the passes look. -/
structure Parts (hot : Nat → Bool) (M M0 M1 : Mem) : Prop where
  own : ∀ j, hot (slotOf j) = false → M0 j = M j
  shared : ∀ j, hot (slotOf j) = true → M1 j = M j

theorem read_slot {M N : Mem} {a : Nat} {v : MemWidth} (h : inSlot a v = true) (e : ∀ j, slotOf j = slotOf a → M j = N j) : readM M a v = readM N a v := by
  unfold inSlot at h
  rw [decide_eq_true_eq] at h
  refine readM_congr fun j hj => e _ ?_
  unfold slotOf; omega

section
variable {Ps : Array Prog} {t : FissionTape} {lab : Labels} {hot : Nat → Bool} {M M0 M1 : Mem}

theorem constAt_lt {a : Nat} {x : UInt64} (h : constAt t a = some x) : a < t.consts.size ∧ x = t.consts.getD a 0 := by
  unfold constAt at h
  by_cases ha : a < t.consts.size
  · rw [if_pos ha] at h; exact ⟨ha, (Option.some.inj h).symm⟩
  · rw [if_neg ha] at h; cases h

/-- A RANGE that goes through leaves a value within its bounds. -/
theorem Ranged.next {i : Nat} {o : FissionOp} {w : TSt} {e : Eff} {a : Nat × Nat} {r : Array UInt64 × Nat} (h : Ranged t i w.v) (ho : t.ops[i]! = o) (hw : w.vals.size = t.consts.size + i)
    (hk : ∀ a, a < t.consts.size → w.v a = t.consts.getD a 0) (he : eff Ps t M w.v a r o = some e) : Ranged t (i + 1) (w.add e).v := by
  intro b hb lo span hr
  rw [add_v]
  split
  · rename_i e1
    unfold boundsOf at hr
    rw [if_pos (by omega), show b - t.consts.size = i by omega, ho] at hr
    cases o with
    | range x l n =>
      dsimp only at hr
      cases hl : constAt t l with
      | none => rw [hl] at hr; cases hr
      | some lo' =>
        cases hn : constAt t n with
        | none => rw [hl, hn] at hr; cases hr
        | some span' =>
          rw [hl, hn] at hr
          cases hr
          obtain ⟨l1, l2⟩ := constAt_lt hl
          obtain ⟨n1, n2⟩ := constAt_lt hn
          simp only [eff] at he
          split at he
          · rename_i g; cases he; rwa [hk l l1, hk n n1, ← l2, ← n2] at g
          · cases he
    | _ => cases hr
  · exact h b (by omega) lo span hr

theorem cut_run (hM : Parts hot M M0 M1) {P R Q : TSt} : ∀ (l : List FissionOp) (i : Nat) (sum res : Option Nat) (p r q w : TSt),
    l = t.ops.toList.drop i → Ranged t i w.v → (∀ a, a < t.consts.size → w.v a = t.consts.getD a 0) → cutFrom t lab hot l i sum res = true → w.vals.size = t.consts.size + i →
    Beside t lab hot 0 sum res p w → Beside t lab hot 1 sum res r w → Beside t lab hot 2 sum res q w →
    spass Ps t lab 0 M0 (fun _ => 0) i l p = some P → spass Ps t lab 1 M1 P.v i l r = some R → spass Ps t lab 2 M0 R.v i l q = some Q →
      ∃ W, trun Ps t M l w = some W ∧ (∃ s1 s2, Beside t lab hot 1 s1 s2 R W) ∧ ∃ s1 s2, Beside t lab hot 2 s1 s2 Q W := by
  intro l
  induction l with
  | nil => intro i sum res p r q w _ _ _ _ _ _ H1 H2 hP hR hQ; cases hP; cases hR; cases hQ; exact ⟨w, rfl, ⟨_, _, H1⟩, _, _, H2⟩
  | cons o l ih =>
    intro i sum res p r q w hdrop hrng hcon hc hw H0 H1 H2 hP hR hQ
    have hi : i < t.ops.toList.length := by
      rcases Nat.lt_or_ge i t.ops.toList.length with g | g
      · exact g
      · rw [List.drop_eq_nil_of_le g] at hdrop; cases hdrop
    rw [List.drop_eq_getElem_cons hi] at hdrop
    obtain ⟨ho, hdrop⟩ := List.cons.inj hdrop
    have ho : t.ops[i]! = o := by rw [getElem!_pos t.ops i (by simpa using hi), ho, Array.getElem_toList]
    unfold cutFrom at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hc, hrest⟩ := hc
    have h3 := opCut_lt hc
    have load : ∀ {k : Nat} {N : Mem}, lab.getD i 0 = k → N = (if k = 1 then M1 else M0) → ∀ v a, o = .load v a → readM N a v = readM M a v := fun {k N} hk hN v a e => by
      subst e
      rw [hk] at hc
      unfold opCut at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨-, h1, h2⟩ := hc
      refine read_slot h1 fun j hj => ?_
      subst hN
      split at h2 <;> rename_i g
      · rw [if_pos (by simpa using h2)]; exact hM.shared j (by rw [hj]; exact g)
      · rw [if_neg (by simpa using h2)]; exact hM.own j (by rw [hj]; simpa using g)
    have loadx : ∀ {k : Nat} {N : Mem}, lab.getD i 0 = k → N = (if k = 1 then M1 else M0) → ∀ v a b, o = .loadx v a b → readM N (atx a (w.v b)) v = readM M (atx a (w.v b)) v := fun {k N} hk hN v a b e => by
      subst e
      rw [hk] at hc
      have hu := (opCut_uses hc b (by simp [FissionTape.uses, FissionOp.refs])).1
      unfold opCut at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨-, h1, h2⟩ := hc
      obtain ⟨g1, g2⟩ := winIn_at (v := w.v b) h1 (hrng b hu)
      refine read_slot g2 fun j hj => ?_
      rw [g1] at hj
      subst hN
      split at h2 <;> rename_i g
      · rw [if_pos (by simpa using h2)]; exact hM.shared j (by rw [hj]; exact g)
      · rw [if_neg (by simpa using h2)]; exact hM.own j (by rw [hj]; simpa using g)
    simp only [spass, H0.size, H1.size, H2.size] at hP hR hQ
    simp only [trun]
    generalize hk : lab.getD i 0 = k at hc hrest hP hR hQ
    have size : ∀ e : Eff, (w.add e).vals.size = t.consts.size + (i + 1) := fun e => by simp [TSt.add, hw]; omega
    have hcon' : ∀ e : Eff, ∀ a, a < t.consts.size → (w.add e).v a = t.consts.getD a 0 := fun e a ha => by rw [add_v, if_neg (by omega)]; exact hcon a ha
    match k, h3 with
    | 0, _ =>
      simp only [if_true, Nat.zero_ne_one, if_false, show ¬ (0 = 2) by decide] at hP hR hQ
      rw [tstep_eff, Option.bind_map, Option.bind_eq_some_iff] at hP
      obtain ⟨e, he, hP⟩ := hP
      have hw' := H0.own hc hw (load hk rfl) (loadx hk rfl) he
      have eP : P.v w.vals.size = e.val := by rw [spass_v _ _ _ _ hP _ (by simp [TSt.add, H0.size]), add_v, if_pos H0.size.symm]
      have eR : R.v w.vals.size = e.val := by rw [spass_v _ _ _ _ hR _ (by simp [TSt.push, H1.size]), push_v, if_pos H1.size.symm, eP]
      rw [tstep_eff, hw']
      exact ih _ _ _ _ _ _ _ hdrop (hrng.next ho hw hcon hw') (hcon' e) hrest (size e) (H0.step hc hrng hw') (H1.skip hk (by decide) hc hw hrng hw' fun _ => eP) (H2.skip hk (by decide) hc hw hrng hw' fun _ => eR) hP hR hQ
    | 1, _ =>
      simp only [if_true, if_false, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide] at hP hR hQ
      rw [tstep_eff, Option.bind_map, Option.bind_eq_some_iff] at hR
      obtain ⟨e, he, hR⟩ := hR
      have hw' := H1.own hc hw (load hk rfl) (loadx hk rfl) he
      have eR : R.v w.vals.size = e.val := by rw [spass_v _ _ _ _ hR _ (by simp [TSt.add, H1.size]), add_v, if_pos H1.size.symm]
      rw [tstep_eff, hw']
      exact ih _ _ _ _ _ _ _ hdrop (hrng.next ho hw hcon hw') (hcon' e) hrest (size e) (H0.skip hk (by decide) hc hw hrng hw' fun h => absurd h (by decide)) (H1.step hc hrng hw') (H2.skip hk (by decide) hc hw hrng hw' fun _ => eR) hP hR hQ
    | 2, _ =>
      simp only [if_true, if_false, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide] at hP hR hQ
      rw [tstep_eff, Option.bind_map, Option.bind_eq_some_iff] at hQ
      obtain ⟨e, he, hQ⟩ := hQ
      have hw' := H2.own hc hw (load hk rfl) (loadx hk rfl) he
      rw [tstep_eff, hw']
      exact ih _ _ _ _ _ _ _ hdrop (hrng.next ho hw hcon hw') (hcon' e) hrest (size e) (H0.skip hk (by decide) hc hw hrng hw' fun h => absurd h (by decide)) (H1.skip hk (by decide) hc hw hrng hw' fun h => absurd h (by decide)) (H2.step hc hrng hw') hP hR hQ

/-- Stores to other slots do nothing to byte `j`. -/
theorem applyStores_part {N N' : Mem} {j : Nat} (hN : N j = N' j) {f : Nat × MemWidth × UInt64 → Bool} : ∀ l : List (Nat × MemWidth × UInt64),
    (∀ q ∈ l, inSlot q.1 q.2.1 = true) → (∀ q ∈ l, slotOf q.1 = slotOf j → f q = true) → applyStores N l j = applyStores N' (l.filter f) j
  | [], _, _ => hN
  | q :: l, h, hf => by
    have ih := applyStores_part hN l (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have hq := h q (List.mem_cons_self ..)
    unfold inSlot at hq
    rw [decide_eq_true_eq] at hq
    show writeM (applyStores N l) q.1 q.2.1 q.2.2 j = _
    rw [List.filter_cons]
    by_cases hc : q.1 ≤ j ∧ j < q.1 + q.2.1.bytes.toNat
    · rw [if_pos (hf q (List.mem_cons_self ..) (by unfold slotOf; omega))]
      show _ = writeM (applyStores N' (l.filter f)) q.1 q.2.1 q.2.2 j
      unfold writeM; rw [if_pos hc, if_pos hc]
    · have e : writeM (applyStores N l) q.1 q.2.1 q.2.2 j = applyStores N l j := by unfold writeM; rw [if_neg hc]
      rw [e, ih]
      split
      · show _ = writeM (applyStores N' (l.filter f)) q.1 q.2.1 q.2.2 j
        unfold writeM; rw [if_neg hc]
      · rfl

theorem Beside.start (k : Nat) : Beside t lab hot k none none { vals := t.consts } { vals := t.consts } :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp, rfl, fun _ => rfl, by simp⟩

/-- **The passes of a cut are the tape.** `M0` is right for what is the transaction's own, `M1` for what it shares. -/
theorem cut_sound (hc : cutOk t lab hot = true) (hM : Parts hot M M0 M1) {P R Q : TSt}
    (hP : spass Ps t lab 0 M0 (fun _ => 0) 0 t.ops.toList { vals := t.consts } = some P)
    (hR : spass Ps t lab 1 M1 P.v 0 t.ops.toList { vals := t.consts } = some R)
    (hQ : spass Ps t lab 2 M0 R.v 0 t.ops.toList { vals := t.consts } = some Q) :
    ∃ M', evalTape Ps t M = some (M', Q.units) ∧ (∀ j, hot (slotOf j) = true → M' j = applyStores M1 R.stores j) ∧
      ∀ j, hot (slotOf j) = false → M' j = applyStores M0 Q.stores j := by
  obtain ⟨W, h1, ⟨_, _, HR⟩, _, _, HQ⟩ := cut_run hM t.ops.toList 0 none none _ _ _ _ List.drop_zero.symm (fun b hb lo span h => by unfold boundsOf at h; rw [if_neg (by omega)] at h; cases h) (fun _ _ => rfl) hc rfl (.start 0) (.start 1) (.start 2) hP hR hQ
  refine ⟨applyStores M W.stores, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · unfold evalTape; rw [h1, Option.map_some, HQ.units rfl]
  · rw [HR.stores]
    exact applyStores_part (hM.shared j hj).symm _ HR.slots fun q _ e => by rw [e, hj]; rfl
  · rw [HQ.stores]
    exact applyStores_part (hM.own j hj).symm _ HR.slots fun q _ e => by rw [e, hj]; rfl

/-- **The last pass always runs.** -/
theorem post_total {prev : Nat → UInt64} : ∀ (l : List FissionOp) (i : Nat) (sum res : Option Nat) (s : TSt), cutFrom t lab hot l i sum res = true →
    ∃ Q, spass Ps t lab 2 M0 prev i l s = some Q := by
  intro l
  induction l with
  | nil => intro i _ _ s _; exact ⟨s, rfl⟩
  | cons o l ih =>
    intro i sum res s hc
    unfold cutFrom at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hc, hrest⟩ := hc
    unfold spass
    split
    · rename_i hk
      rw [hk] at hc
      have : ∃ e, eff Ps t M0 s.v (s.acca, s.accb) (s.outs, s.steps) o = some e := by
        unfold opCut at hc
        cases o <;> first | exact ⟨_, rfl⟩ | simp at hc
      obtain ⟨e, he⟩ := this
      rw [tstep_eff, he]
      exact ih _ _ _ _ hrest
    · exact ih _ _ _ _ hrest

/-! ## Labels for a tape

What the engine does (`fx_build_shape`): a value is hot when it comes from a shared byte. Pass 1 takes the hot guards, the stores to
shared bytes, and of the hot values those that these need; and all loads of shared bytes. A hot value that only the transaction's own
bytes need is left to pass 2. Nothing here is trusted: `cutOk` looks at the result. -/

/-- From the front: is value `i` hot? A sum, and a call with its results, are hot together. -/
def hotVals (t : FissionTape) (hot : Nat → Bool) : Array Bool := Id.run do
  let n := t.consts.size
  let mut h : Array Bool := Array.replicate n false
  -- the sums first: they are hot when one of their terms is
  let mut call := false
  let mut sumAt := 0
  let mut sum := false
  for i in [0:t.ops.size] do
    let o := t.ops[i]!
    let mut b := (t.uses o).any fun a => h.getD a false
    match o with
    | .load _ a => b := hot (slotOf a)
    | .loadx _ a _ => b := b || hot (slotOf a)
    | .call _ => call := b
    | .callout .. => b := call
    | .accz => sumAt := i; sum := false
    | .acca _ | .accb _ => sum := sum || b
    | .acceq =>
      b := sum
      if sum then for j in [sumAt:i] do h := h.set! (n + j) true
    | _ => pure ()
    h := h.push b
  return h

/-- From the back: what pass 1 needs. -/
def labels (t : FissionTape) (hot : Nat → Bool) : Labels := Id.run do
  let n := t.consts.size
  let h := hotVals t hot
  let mut need : Array Bool := Array.replicate (n + t.ops.size) false
  let mut lab : Labels := Array.replicate t.ops.size 0
  let mut sum := false
  for k in [0:t.ops.size] do
    let i := t.ops.size - 1 - k
    let o := t.ops[i]!
    let b := h.getD (n + i) false
    let l := match o with
      | .store _ _ a | .storex _ _ _ a => if hot (slotOf a) then 1 else 2
      | .loadx _ a _ => if hot (slotOf a) then 1 else if b then 2 else 0
      | .out .. => 2
      | .load .. | .guard .. | .roload .. | .range .. | .call _ | .callout .. => if b then 1 else 0
      | .accz | .acca _ | .accb _ | .acceq => if b then 1 else 0
      | _ => if b then (if need.getD (n + i) false then 1 else 2) else 0
    lab := lab.set! i l
    if l = 1 then for a in t.uses o do need := need.set! a true
  return lab

end

end Trjitt.Decompile.FissionCert
