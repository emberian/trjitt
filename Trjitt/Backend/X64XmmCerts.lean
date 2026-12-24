import Trjitt.Backend.X64Xmm
import Trjitt.Backend.MachPlanSliceProofs

/-!
# The certificates of the vector plan

The planner's two passes as functions of the list of everything the forward pass meets (`Item`): `need`, what is needed in front of the list; `tellAt`,
what its marks say at a slot; `certsOf`, what is needed in front of a slot. `plan_hint`: the plan is what they say. `Live.avail`: what is needed is
always something that is there (`need_sub`). `block_view`: what this says of one block, whatever the order the blocks are laid out in.
-/

namespace Trjitt.Backend.X64Xmm

open Trjitt.Ir Trjitt.Sbpf Trjitt.Backend.X64BlockRun Trjitt.Backend.Reach

/-! ## 1. The two passes over a list -/

/-- What the forward pass meets, in order. -/
inductive Item
  | cut
  | door (pc : Nat) (e start : UInt32) (pro : Bool := false)
  | head (blk : MachBlock) (sl : MachSlice)
  | slot (pc : Nat) (op : IrOpView)
  | done (sl : MachSlice)

def Item.step (ir : PackedIrProg) (L : Live) : Item → Live × Option Mark
  | .cut => ({ L with wins := [], copies := [] }, none)
  | .door pc e start pro => (L.door (L.falls ir e start (fun _ => pro)), some (.door pc))
  | .head blk sl => L.head ir blk sl
  | .slot pc op => L.slot pc op
  | .done sl => ({ L with slice := L.slice + 1 }, if sl.kind == .plain then none else some (.done sl.startPc.toNat))

/-- The slot an item stands in front of. -/
def Item.at? : Item → Option Nat
  | .cut | .done _ => none
  | .door pc _ _ _ | .slot pc _ => some pc
  | .head _ sl => some sl.startPc.toNat

/-- The slot its mark speaks of. -/
def Item.pc? : Item → Option Nat
  | .cut => none
  | .door pc _ _ _ | .slot pc _ => some pc
  | .head _ sl | .done sl => some sl.startPc.toNat

def needOf (cs : List Cert) : Option Mark → List Cert
  | some m => m.need cs
  | none => cs

def tellOf (cs : List Cert) (k : Nat) (h : Hint) : Option Mark → Hint
  | some m => if m.pc = k ∧ (cs.isEmpty && m.idle) = false then m.tell cs h else h
  | none => h

section
variable (ir : PackedIrProg)

def after (its : List Item) (L : Live) : Live := its.foldl (fun L it => (it.step ir L).1) L

/-- What is needed in front of `its`, if `D` is needed behind. -/
def need : List Item → Live → List Cert → List Cert
  | [], _, D => D
  | it :: r, L, D => needOf (need r (it.step ir L).1 D) (it.step ir L).2

/-- What the marks of `its` say at slot `k`, over `h`. -/
def tellAt (k : Nat) : List Item → Live → List Cert → Hint → Hint
  | [], _, _, h => h
  | it :: r, L, D, h => tellOf (need ir r (it.step ir L).1 D) k (tellAt k r (it.step ir L).1 D h) (it.step ir L).2

/-- What is needed in front of slot `k`. -/
def certsOf (k : Nat) : List Item → Live → List Cert → List Cert
  | [], _, _ => []
  | it :: r, L, D => if it.at? = some k then need ir (it :: r) L D else certsOf k r (it.step ir L).1 D

theorem after_append (a b : List Item) (L : Live) : after ir (a ++ b) L = after ir b (after ir a L) := List.foldl_append ..

theorem need_append : ∀ (a b : List Item) (L : Live) (D : List Cert), need ir (a ++ b) L D = need ir a L (need ir b (after ir a L) D)
  | [], _, _, _ => rfl
  | it :: a, b, L, D => by
    show needOf (need ir (a ++ b) _ D) _ = needOf (need ir a _ _) _
    rw [need_append a b]; rfl

theorem tellAt_append (k : Nat) : ∀ (a b : List Item) (L : Live) (D : List Cert) (h : Hint),
    tellAt ir k (a ++ b) L D h = tellAt ir k a L (need ir b (after ir a L) D) (tellAt ir k b (after ir a L) D h)
  | [], _, _, _, _ => rfl
  | it :: a, b, L, D, h => by
    show tellOf (need ir (a ++ b) _ D) k (tellAt ir k (a ++ b) _ D h) _ = tellOf (need ir a _ _) k (tellAt ir k a _ _ _) _
    rw [tellAt_append k a b, need_append]; rfl

theorem certsOf_append (k : Nat) : ∀ (a b : List Item) (L : Live) (D : List Cert),
    certsOf ir k (a ++ b) L D = if ∃ it ∈ a, it.at? = some k then certsOf ir k a L (need ir b (after ir a L) D) else certsOf ir k b (after ir a L) D
  | [], _, _, _ => by rw [ite_eq_right (by simp)]; rfl
  | it :: a, b, L, D => by
    show (if it.at? = some k then need ir ((it :: a) ++ b) L D else certsOf ir k (a ++ b) _ D) = _
    by_cases h : it.at? = some k
    · rw [ite_eq_left h, ite_eq_left ⟨it, List.mem_cons_self, h⟩, need_append]
      show _ = if it.at? = some k then _ else _
      rw [ite_eq_left h]
    · rw [ite_eq_right h, certsOf_append k a b]
      by_cases h' : ∃ it ∈ a, it.at? = some k
      · rw [ite_eq_left h', ite_eq_left (by obtain ⟨x, h1, h2⟩ := h'; exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩)]
        show _ = if it.at? = some k then _ else _
        rw [ite_eq_right h]; rfl
      · rw [ite_eq_right h', ite_eq_right (by
          rintro ⟨x, h1, h2⟩
          rcases List.mem_cons.mp h1 with rfl | h1
          · exact h h2
          · exact h' ⟨x, h1, h2⟩)]; rfl

end

variable {ir : PackedIrProg}

/-- Marks speak of the slot of their item. -/
theorem step_pc {L : Live} {it : Item} {m : Mark} (h : (it.step ir L).2 = some m) : it.pc? = some m.pc := by
  cases it with
  | cut => cases h
  | door => cases h; rfl
  | head blk sl =>
    simp only [Item.step, Live.head] at h
    cases hk : sl.kind with
    | plain => rw [hk] at h; cases h
    | guarded1 g =>
      rw [hk] at h; cases h
      unfold Live.head1; split <;> rfl
    | guarded2 a b =>
      rw [hk] at h; cases h
      unfold Live.head2; repeat' split
      all_goals rfl
  | slot pc op =>
    simp only [Item.step, Live.slot] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; rfl)
  | done sl =>
    simp only [Item.step] at h
    split at h <;> cases h; rfl

theorem tellAt_none {k : Nat} : ∀ {its : List Item}, (∀ it ∈ its, it.pc? ≠ some k) → ∀ (L : Live) (D : List Cert) (h : Hint), tellAt ir k its L D h = h
  | [], _, _, _, _ => rfl
  | it :: r, hn, L, D, h => by
    show tellOf _ k (tellAt ir k r _ D h) _ = h
    rw [tellAt_none (fun x hx => hn x (List.mem_cons_of_mem _ hx))]
    cases hm : (it.step ir L).2 with
    | none => rfl
    | some m =>
      show (if _ then _ else _) = _
      rw [ite_eq_right fun h => hn it List.mem_cons_self (by rw [step_pc hm, h.1])]

theorem certsOf_none {k : Nat} : ∀ {its : List Item}, (∀ it ∈ its, it.at? ≠ some k) → ∀ (L : Live) (D : List Cert), certsOf ir k its L D = []
  | [], _, _, _ => rfl
  | it :: r, hn, L, D => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (hn it List.mem_cons_self)]
    exact certsOf_none (fun x hx => hn x (List.mem_cons_of_mem _ hx)) _ _

theorem certsOf_here {k : Nat} {it : Item} (h : it.at? = some k) (r : List Item) (L : Live) (D : List Cert) :
    certsOf ir k (it :: r) L D = need ir (it :: r) L D := by
  show (if _ then _ else _) = _
  rw [ite_eq_left h]

theorem certsOf_skip {k : Nat} {it : Item} (h : it.at? ≠ some k) (r : List Item) (L : Live) (D : List Cert) :
    certsOf ir k (it :: r) L D = certsOf ir k r (it.step ir L).1 D := by
  show (if _ then _ else _) = _
  rw [ite_eq_right h]

theorem tellAt_skip {k : Nat} {it : Item} (h : it.pc? ≠ some k) (r : List Item) (L : Live) (D : List Cert) (h0 : Hint) :
    tellAt ir k (it :: r) L D h0 = tellAt ir k r (it.step ir L).1 D h0 := by
  show tellOf _ k _ _ = _
  cases hm : (it.step ir L).2 with
  | none => rfl
  | some m =>
    show (if _ then _ else _) = _
    rw [ite_eq_right fun h' => h (by rw [step_pc hm, h'.1])]

/-- Behind the last item in front of slot `k` nothing counts. -/
theorem certsOf_left {k : Nat} (a : List Item) {b : List Item} (h : ∀ it ∈ b, it.at? ≠ some k) (L : Live) (D : List Cert) :
    certsOf ir k (a ++ b) L D = certsOf ir k a L (need ir b (after ir a L) D) := by
  rw [certsOf_append]
  split
  · rfl
  · rename_i h'
    rw [certsOf_none h, certsOf_none fun it hi e => h' ⟨it, hi, e⟩]

theorem certsOf_right {k : Nat} {a : List Item} (b : List Item) (h : ∀ it ∈ a, it.at? ≠ some k) (L : Live) (D : List Cert) :
    certsOf ir k (a ++ b) L D = certsOf ir k b (after ir a L) D := by
  rw [certsOf_append, ite_eq_right fun ⟨it, hi, e⟩ => h it hi e]

/-! ## 2. The planner runs them -/

def runs (ir : PackedIrProg) (r : Live × List Mark) (its : List Item) : Live × List Mark := its.foldl (fun r it => emit (it.step ir r.1) r.2) r

theorem runs_append (r : Live × List Mark) (a b : List Item) : runs ir r (a ++ b) = runs ir (runs ir r a) b := List.foldl_append ..

theorem emit_fst (r : Live × Option Mark) (ms : List Mark) : (emit r ms).1 = r.1 := by
  obtain ⟨L, _ | m⟩ := r <;> rfl

theorem runs_fst : ∀ (its : List Item) (r : Live × List Mark), (runs ir r its).1 = after ir its r.1
  | [], _ => rfl
  | it :: its, r => by
    show (runs ir (emit _ _) its).1 = after ir its _
    rw [runs_fst its, emit_fst]

theorem hint_modify (p : Plan) (j k : Nat) (f : Hint → Hint) : hint (p.modify j f) k = if j = k ∧ k < p.size then f (hint p k) else hint p k := by
  unfold hint
  by_cases hk : k < p.size
  · have hk' : k < (p.modify j f).size := by rw [Array.size_modify]; exact hk
    rw [dif_pos hk', dif_pos hk, Array.getElem_modify]
    by_cases e : j = k
    · rw [ite_eq_left e, ite_eq_left ⟨e, hk⟩]
    · rw [ite_eq_right e, ite_eq_right fun h => e h.1]
  · have hk' : ¬ k < (p.modify j f).size := by rw [Array.size_modify]; exact hk
    rw [dif_neg hk', dif_neg hk, ite_eq_right fun h => hk h.2]

theorem idle_need {m : Mark} (h : m.idle = true) : m.need [] = [] := by
  cases m with
  | head pc first second =>
    simp only [Mark.idle, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | load => cases h
  | _ => rfl

theorem back_runs : ∀ (its : List Item) (L : Live) (ms : List Mark) (D : List Cert) (P : Plan), ∃ P' : Plan, P'.size = P.size ∧
    (∀ k, k < P.size → hint P' k = tellAt ir k its L D (hint P k)) ∧
    (runs ir (L, ms) its).2.foldl back (D, P) = ms.foldl back (need ir its L D, P')
  | [], _, _, _, P => ⟨P, rfl, fun _ _ => rfl, rfl⟩
  | it :: its, L, ms, D, P => by
    show ∃ P' : Plan, _ ∧ _ ∧ (runs ir (emit (it.step ir L) ms) its).2.foldl back (D, P) = ms.foldl back (needOf _ (it.step ir L).2, P')
    generalize hs : it.step ir L = r
    obtain ⟨M, m⟩ := r
    cases m with
    | none =>
      obtain ⟨P', h1, h2, h3⟩ := back_runs its M ms D P
      refine ⟨P', h1, fun k hk => ?_, h3⟩
      show _ = tellOf _ k _ (it.step ir L).2
      rw [hs]; exact h2 k hk
    | some m =>
      obtain ⟨P', h1, h2, h3⟩ := back_runs its M (m :: ms) D P
      change (runs ir (M, m :: ms) its).2.foldl back (D, P) = ms.foldl back (back (need ir its M D, P') m) at h3
      by_cases hi : ((need ir its M D).isEmpty && m.idle) = true
      · refine ⟨P', h1, fun k hk => ?_, ?_⟩
        · show _ = tellOf _ k _ (it.step ir L).2
          rw [hs]
          show _ = if _ then _ else _
          rw [ite_eq_right (by rw [hi]; rintro ⟨-, h⟩; cases h)]; exact h2 k hk
        · show (runs ir (M, m :: ms) its).2.foldl back (D, P) = _
          rw [h3]
          unfold back
          rw [ite_eq_left hi]
          rw [Bool.and_eq_true, List.isEmpty_iff] at hi
          have e : needOf (need ir its M D) (some m) = need ir its M D := by
            rw [hi.1]; exact idle_need hi.2
          rw [e]
      · refine ⟨P'.modify m.pc fun h => m.tell (need ir its M D) h, by rw [Array.size_modify, h1], fun k hk => ?_, ?_⟩
        · show _ = tellOf _ k _ (it.step ir L).2
          rw [hs, hint_modify, h1, ← h2 k hk]
          show _ = if _ then _ else _
          by_cases e : m.pc = k
          · rw [ite_eq_left ⟨e, hk⟩, ite_eq_left ⟨e, Bool.not_eq_true _ ▸ hi⟩]
          · rw [ite_eq_right fun h => e h.1, ite_eq_right fun h => e h.1]
        · show (runs ir (M, m :: ms) its).2.foldl back (D, P) = _
          rw [h3]
          show ms.foldl back (if _ then _ else _) = _
          rw [ite_eq_right hi]; rfl

/-! ### The items of a program -/

/-- The slots from `pc` to `stop`. -/
def slotItems (ir : PackedIrProg) (stop : Nat) : Nat → Nat → List Item
  | 0, _ => []
  | k + 1, pc => if stop ≤ pc then [] else .slot pc (ir.getSlot pc) :: slotItems ir stop k (pc + (ir.getSlot pc).slotStride)

def sliceItems (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) : List Item :=
  .head blk sl :: (slotItems ir sl.endPc.toNat (sl.endPc.toNat - sl.startPc.toNat) sl.startPc.toNat ++ [.done sl])

/-- Block `i`, behind a block that ends at `e`. -/
def blockItems (ir : PackedIrProg) (edges : Array WindowEdges.Entry) (i : Nat) (blk : MachBlock) (e : UInt32)
    (hasPro : Nat → Bool := fun _ => false) : List Item :=
  if apart edges i then [.cut]
  else .door blk.startPc.toNat e blk.startPc (hasPro blk.startPc.toNat) :: (slicesOf blk).flatMap (sliceItems ir blk)

/-- Where the block in front of block `i` ends. -/
def endBefore (getBlock : Nat → MachBlock) : Nat → UInt32
  | 0 => 0xffffffff
  | i + 1 => (getBlock i).endPc

def itemsFrom (ir : PackedIrProg) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hasPro : Nat → Bool := fun _ => false) : Nat → Nat → List Item
  | 0, _ => []
  | k + 1, i => blockItems ir edges i (getBlock i) (endBefore getBlock i) hasPro ++ itemsFrom ir getBlock edges hasPro k (i + 1)

theorem walkSlots_eq (stop : Nat) : ∀ (k pc : Nat) (L : Live) (ms : List Mark), walkSlots ir stop k pc L ms = runs ir (L, ms) (slotItems ir stop k pc)
  | 0, _, _, _ => rfl
  | k + 1, pc, L, ms => by
    unfold walkSlots slotItems
    split
    · rfl
    · show _ = runs ir (emit (L.slot pc (ir.getSlot pc)) ms) _
      dsimp only
      generalize L.slot pc (ir.getSlot pc) = r
      obtain ⟨M, _ | m⟩ := r
      · exact walkSlots_eq stop k _ M ms
      · exact walkSlots_eq stop k _ M (m :: ms)

theorem walkSlice_eq (blk : MachBlock) (r : Live × List Mark) (sl : MachSlice) : walkSlice ir blk r sl = runs ir r (sliceItems ir blk sl) := by
  unfold walkSlice
  dsimp only
  rw [walkSlots_eq]
  show _ = runs ir (emit (r.1.head ir blk sl) r.2) (_ ++ [.done sl])
  rw [runs_append]
  generalize runs ir (emit (r.1.head ir blk sl) r.2) _ = q
  show _ = emit (_, if _ then _ else _) q.2
  split <;> rfl

theorem walkBlock_eq (edges : Array WindowEdges.Entry) (i : Nat) (blk : MachBlock) (e : UInt32) (r : Live × List Mark)
    (hasPro : Nat → Bool := fun _ => false) :
    walkBlock ir edges i blk e r hasPro = runs ir r (blockItems ir edges i blk e hasPro) := by
  unfold walkBlock blockItems
  split
  · rfl
  · show _ = runs ir (r.1.door _, _) _
    have hf : r.1.falls ir e blk.startPc hasPro = r.1.falls ir e blk.startPc (fun _ => hasPro blk.startPc.toNat) := rfl
    rw [hf]
    generalize (r.1.door (r.1.falls ir e blk.startPc (fun _ => hasPro blk.startPc.toNat)), Mark.door blk.startPc.toNat :: r.2) = q
    induction slicesOf blk generalizing q with
    | nil => rfl
    | cons sl l ih => rw [List.foldl_cons, ih, walkSlice_eq, List.flatMap_cons, runs_append]

theorem walk_eq (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hasPro : Nat → Bool := fun _ => false) : ∀ (k i : Nat) (r : Live × List Mark),
    walk ir getBlock edges hasPro k i (endBefore getBlock i) r = runs ir r (itemsFrom ir getBlock edges hasPro k i)
  | 0, _, _ => rfl
  | k + 1, i, r => by
    show walk ir getBlock edges hasPro k (i + 1) (endBefore getBlock (i + 1)) _ = runs ir r (_ ++ _)
    rw [walk_eq getBlock edges hasPro k, walkBlock_eq (hasPro := hasPro), runs_append]

/-- What is needed in front of slot `k`, of what is kept in vector registers. -/
def certs (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry) (k : Nat)
    (hasPro : Nat → Bool := fun _ => false) : List Cert :=
  certsOf ir k (itemsFrom ir getBlock edges hasPro n 0) {} []

theorem hint_empty (n k : Nat) : hint (Array.replicate n {}) k = {} := by
  unfold hint
  split
  · rw [Array.getElem_replicate]
  · rfl

theorem hint_out {p : Plan} {k : Nat} (h : p.size ≤ k) : hint p k = {} := by unfold hint; rw [dif_neg (by omega)]

/-- **The plan is what the marks say.** -/
theorem plan_hint (n : Nat) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hasPro : Nat → Bool := fun _ => false) :
    (∀ k, k < ir.numSlots → hint (plan ir n getBlock edges hasPro) k = tellAt ir k (itemsFrom ir getBlock edges hasPro n 0) {} [] {}) ∧
      ∀ k, ir.numSlots ≤ k → hint (plan ir n getBlock edges hasPro) k = {} := by
  obtain ⟨P', h1, h2, h3⟩ := back_runs (ir := ir) (itemsFrom ir getBlock edges hasPro n 0) {} [] [] (Array.replicate ir.numSlots {})
  have e : plan ir n getBlock edges hasPro = P' := by
    unfold plan
    rw [show (0xffffffff : UInt32) = endBefore getBlock 0 from rfl, walk_eq (hasPro := hasPro), h3]; rfl
  rw [Array.size_replicate] at h1 h2
  rw [e]
  exact ⟨fun k hk => by rw [h2 k hk, hint_empty], fun k hk => hint_out (by omega)⟩

/-! ## 3. What there is -/

/-- The copies of the forward pass, as certificates. -/
def Live.avail (L : Live) : List Cert := L.wins.map Window.cert ++ L.copies.map Copy.cert

theorem mem_avail {L : Live} {c : Cert} : c ∈ L.avail ↔ (∃ w ∈ L.wins, w.cert = c) ∨ ∃ f ∈ L.copies, f.cert = c := by
  unfold Live.avail; rw [List.mem_append, List.mem_map, List.mem_map]

/-- Every register is held once, windows and frame slots in their own. `P`: the frame slots a store has written. -/
structure Ok (P : Int16 → Prop) (L : Live) : Prop where
  wins   : ∀ w ∈ L.wins, 7 ≤ w.x.toNat ∧ w.x.toNat ≤ 12
  copies : ∀ f ∈ L.copies, (13 ≤ f.x.toNat ∧ f.x.toNat ≤ 15) ∧ P f.off
  one    : L.wins.Pairwise fun a b => a.x ≠ b.x
  one'   : L.copies.Pairwise fun a b => a.x ≠ b.x
  cursor : 7 ≤ L.cursor.toNat ∧ L.cursor.toNat ≤ 12
  fx     : 13 ≤ L.fx.toNat ∧ L.fx.toNat ≤ 15

variable {P : Int16 → Prop}

theorem ok_init : Ok P {} := ⟨fun _ h => (by cases h), fun _ h => (by cases h), .nil, .nil, by decide, by decide⟩

theorem pairwise_eq {α : Type} {f : α → UInt8} : ∀ {l : List α}, (l.Pairwise fun a b => f a ≠ f b) → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | x :: l, hp, a, b, ha, hb, e => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
    · rw [ea, eb]
    · rw [ea] at e; exact absurd e (h1 b hb')
    · rw [eb] at e; exact absurd e.symm (h1 a ha')
    · exact pairwise_eq h2 ha' hb' e

/-- A register names its certificate. -/
theorem Ok.inj {L : Live} (h : Ok P L) {c d : Cert} (hc : c ∈ L.avail) (hd : d ∈ L.avail) (e : c.reg = d.reg) : c = d := by
  rcases mem_avail.mp hc with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> rcases mem_avail.mp hd with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · rw [pairwise_eq h.one hw hv e]
  · have h1 := h.wins w hw; have h2 := (h.copies v hv).1
    rw [show w.x = v.x from e] at h1; omega
  · have h1 := (h.copies w hw).1; have h2 := h.wins v hv
    rw [show w.x = v.x from e] at h1; omega
  · rw [pairwise_eq h.one' hw hv e]

/-- The registers in use. -/
theorem Ok.range {L : Live} (h : Ok P L) {c : Cert} (hc : c ∈ L.avail) : 7 ≤ c.reg.toNat ∧ c.reg.toNat ≤ 15 := by
  rcases mem_avail.mp hc with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · have := h.wins w hw; exact ⟨this.1, by show w.x.toNat ≤ _; omega⟩
  · have := (h.copies w hw).1; exact ⟨by show _ ≤ w.x.toNat; omega, this.2⟩

theorem Ok.ne_zero {L : Live} (h : Ok P L) {c : Cert} (hc : c ∈ L.avail) : c.reg ≠ 0 := fun e => by
  have := h.range hc; rw [e] at this; exact absurd this.1 (by decide)

theorem Ok.sub {L M : Live} (h : Ok P L) (h1 : M.wins.Sublist L.wins) (h2 : M.copies.Sublist L.copies) (h3 : M.cursor = L.cursor) (h4 : M.fx = L.fx) : Ok P M :=
  ⟨fun w hw => h.wins w (h1.subset hw), fun w hw => h.copies w (h2.subset hw), h.one.sublist h1, h.one'.sublist h2, by rw [h3]; exact h.cursor, by rw [h4]; exact h.fx⟩

theorem bump_window {x : UInt8} (h : 7 ≤ x.toNat ∧ x.toNat ≤ 12) : 7 ≤ (if x == 12 then 7 else x + 1).toNat ∧ (if x == 12 then 7 else x + 1).toNat ≤ 12 := by
  split
  · decide
  · rename_i hne
    have h1 : x.toNat ≠ 12 := fun e => hne (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
    rw [UInt8.toNat_add]
    change 7 ≤ (x.toNat + 1) % 256 ∧ (x.toNat + 1) % 256 ≤ 12
    omega

theorem bump_frame {x : UInt8} (h : 13 ≤ x.toNat ∧ x.toNat ≤ 15) : 13 ≤ (if x == 15 then 13 else x + 1).toNat ∧ (if x == 15 then 13 else x + 1).toNat ≤ 15 := by
  split
  · decide
  · rename_i hne
    have h1 : x.toNat ≠ 15 := fun e => hne (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
    rw [UInt8.toNat_add]
    change 13 ≤ (x.toNat + 1) % 256 ∧ (x.toNat + 1) % 256 ≤ 15
    omega

/-! ### An operation -/

theorem all_filter {α : Type} {p : α → Bool} {l : List α} : (if l.all p then l else l.filter p) = l.filter p := by
  split
  · rename_i h; exact (List.filter_eq_self.mpr (List.all_eq_true.mp h)).symm
  · rfl

/-- What operation `op` leaves of the copies. -/
def Live.over (op : IrOpView) (L : Live) : Live :=
  if carries op then { L with wins := L.wins.filter (·.cert.keptBy op), copies := L.copies.filter (·.cert.keptBy op) } else { L with wins := [], copies := [] }

/-- The copy a store makes. -/
def Live.made (off : Int16) (L : Live) : Live :=
  { L with copies := ⟨L.fx, off, L.slice⟩ :: L.copies.filter (·.x != L.fx), fx := if L.fx == 15 then 13 else L.fx + 1 }

/-- The ways over an operation. -/
inductive Over (pc : Nat) (op : IrOpView) (L : Live) : Live × Option Mark → Prop
  | store {src : Reg} {off : Int16} (e : op = .fastFrameStoreReg .b8 src off) (hs : src < 10) : Over pc op L ((L.over op).made off, some (.store pc L.fx))
  | load {dst : Reg} {off : Int16} (e : op = .fastFrameLoad .b8 dst off) (hd : dst < 10) {c : Copy} (hc : c ∈ (L.over op).copies) (ho : c.off = off) :
      Over pc op L (L.over op, some (.load pc c.cert))
  | none : Over pc op L (L.over op, Option.none)

theorem winsKept_all (op : IrOpView) : ∀ ws : List Window, winsKept op.defRegMask ws = ws.all (·.cert.keptBy op)
  | [] => rfl
  | w :: ws => by rw [winsKept, winsKept_all op ws]; rfl

theorem copiesKept_all (op : IrOpView) : ∀ cs : List Copy, copiesKept op cs = cs.all (·.cert.keptBy op)
  | [] => rfl
  | c :: cs => by rw [copiesKept, copiesKept_all op cs]; rfl

theorem drop_over {op : IrOpView} (h : carries op = true) (L : Live) : L.drop op = L.over op := by
  unfold Live.drop Live.over
  rw [ite_eq_left h, winsKept_all, copiesKept_all]
  split
  · rename_i ha
    rw [Bool.and_eq_true] at ha
    have hw := all_filter (p := fun w : Window => w.cert.keptBy op) (l := L.wins)
    have hc := all_filter (p := fun c : Copy => c.cert.keptBy op) (l := L.copies)
    rw [ite_eq_left ha.1] at hw; rw [ite_eq_left ha.2] at hc
    rw [← hw, ← hc]
  · rfl

theorem slot_over (pc : Nat) (op : IrOpView) (L : Live) : Over pc op L (L.slot pc op) := by
  unfold Live.slot
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    have e0 : L.over op = L := by
      unfold Live.over; rw [h.1, h.2]
      obtain ⟨w, c, x, f, n, k⟩ := L
      obtain ⟨rfl, rfl⟩ := h
      split <;> rfl
    split
    · split
      · rename_i src off hs
        have := Over.store (pc := pc) (L := L) (op := .fastFrameStoreReg .b8 src off) rfl hs
        rw [e0] at this
        unfold Live.made at this
        rw [h.2] at this; exact this
      · rename_i src off _
        have := Over.none (pc := pc) (op := .fastFrameStoreReg .b8 src off) (L := L); rwa [e0] at this
    · have := Over.none (pc := pc) (op := op) (L := L); rwa [e0] at this
  split
  · rename_i h
    have : L.over op = { L with wins := [], copies := [] } := by unfold Live.over; rw [ite_eq_right (by simpa using h)]
    rw [← this]; exact .none
  · rename_i h
    rw [drop_over (by simpa using h)]
    dsimp only
    split
    · split
      · rename_i hs; exact .store rfl hs
      · exact .none
    · split
      · rename_i hd
        split
        · rename_i c hc
          have h1 := List.find?_some hc
          rw [Bool.and_eq_true, beq_iff_eq] at h1
          exact .load rfl hd (List.mem_of_find?_eq_some hc) h1.1
        · exact .none
      · exact .none
    · exact .none

theorem over_sub (op : IrOpView) (L : Live) : (L.over op).wins.Sublist L.wins ∧ (L.over op).copies.Sublist L.copies ∧ (L.over op).cursor = L.cursor ∧ (L.over op).fx = L.fx := by
  unfold Live.over
  split
  · exact ⟨List.filter_sublist, List.filter_sublist, rfl, rfl⟩
  · exact ⟨List.nil_sublist _, List.nil_sublist _, rfl, rfl⟩

/-- What is left behind an operation was in front of it, is kept by it, and the operation is one that carries copies. -/
theorem over_mem {op : IrOpView} {L : Live} {c : Cert} (h : c ∈ (L.over op).avail) : c ∈ L.avail ∧ c.keptBy op = true ∧ carries op = true := by
  unfold Live.over at h
  split at h
  · rename_i hc
    rcases mem_avail.mp h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨mem_avail.mpr (.inl ⟨w, (List.mem_filter.mp hw).1, rfl⟩), (List.mem_filter.mp hw).2, hc⟩
    · exact ⟨mem_avail.mpr (.inr ⟨w, (List.mem_filter.mp hw).1, rfl⟩), (List.mem_filter.mp hw).2, hc⟩
  · rcases mem_avail.mp h with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ <;> cases hw

theorem Ok.over {L : Live} (h : Ok P L) (op : IrOpView) : Ok P (L.over op) := by
  obtain ⟨a, b, c, d⟩ := over_sub op L; exact h.sub a b c d

theorem Ok.made {L : Live} (h : Ok P L) {off : Int16} (ho : P off) : Ok P (L.made off) :=
  ⟨h.wins, fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨h.fx, ho⟩
      · exact h.copies f (List.mem_filter.mp hf).1, h.one,
    List.pairwise_cons.mpr ⟨fun f hf => Ne.symm (bne_iff_ne.mp (List.mem_filter.mp hf).2), h.one'.sublist List.filter_sublist⟩, h.cursor, bump_frame h.fx⟩

theorem made_mem {L : Live} (h : Ok P L) {off : Int16} {c : Cert} (hc : c ∈ (L.made off).avail) : c = .slot L.fx off ∨ (c ∈ L.avail ∧ c.reg ≠ L.fx) := by
  rcases mem_avail.mp hc with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · refine .inr ⟨mem_avail.mpr (.inl ⟨w, hw, rfl⟩), fun e => ?_⟩
    have h1 := h.wins w hw; have h2 := h.fx
    rw [show w.x = L.fx from e] at h1; omega
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl rfl
    · exact .inr ⟨mem_avail.mpr (.inr ⟨w, (List.mem_filter.mp hw).1, rfl⟩), bne_iff_ne.mp (List.mem_filter.mp hw).2⟩

/-- The register the emitter is told for the slot. -/
def frameOf (D : List Cert) : Option Mark → UInt8
  | some (.store _ x) => wanted x D
  | some (.load _ c) => c.reg
  | _ => 0

/-- **The rule of an ordinary slot**: how the certificates `N` in front of slot `pc` become those behind it, `D`. `x` is the register it is told. -/
structure SlotRule (P : Int16 → Prop) (op : IrOpView) (x : UInt8) (N D : List Cert) : Prop where
  carried : D = [] ∨ carries op = true
  range   : ∀ c ∈ D, 7 ≤ c.reg.toNat ∧ c.reg.toNat ≤ 15
  /-- A copy is made by a store that is told a register, or was there, is kept, and is in another. -/
  pass    : ∀ c ∈ D, (c ∈ N ∧ c.keptBy op = true ∧ (x ≠ 0 → ∀ src off, op = .fastFrameStoreReg .b8 src off → c.reg ≠ x)) ∨
    (x ≠ 0 ∧ ∃ src off, op = .fastFrameStoreReg .b8 src off ∧ c = .slot x off)
  use     : x = 0 ∨ (7 ≤ x.toNat ∧ x.toNat ≤ 15) ∧ ((∃ src off, op = .fastFrameStoreReg .b8 src off ∧ src < 10) ∨
    ∃ dst off, op = .fastFrameLoad .b8 dst off ∧ dst < 10 ∧ .slot x off ∈ N)

theorem wanted_eq {x : UInt8} {D : List Cert} : (wanted x D = x ∧ ∃ c ∈ D, c.reg = x) ∨ (wanted x D = 0 ∧ ∀ c ∈ D, c.reg ≠ x) := by
  unfold wanted
  split
  · rename_i h
    obtain ⟨c, h1, h2⟩ := List.any_eq_true.mp h
    exact .inl ⟨rfl, c, h1, beq_iff_eq.mp h2⟩
  · rename_i h
    exact .inr ⟨rfl, fun c hc e => h (List.any_eq_true.mpr ⟨c, hc, beq_iff_eq.mpr e⟩)⟩

theorem mem_add {c d : Cert} {D : List Cert} : c ∈ (if D.contains d then D else d :: D) ↔ c = d ∨ c ∈ D := by
  split
  · rename_i h
    exact ⟨.inr, fun h' => h'.elim (fun e => by rw [e]; exact List.contains_iff_mem.mp h) id⟩
  · exact List.mem_cons

theorem slot_rule {L : Live} (h : Ok P L) {pc : Nat} {op : IrOpView} {r : Live × Option Mark} (hr : Over pc op L r) {D : List Cert}
    (hD : ∀ c ∈ D, c ∈ r.1.avail) (hP : ∀ src off, op = .fastFrameStoreReg .b8 src off → P off) :
    Ok P r.1 ∧ (∀ c ∈ needOf D r.2, c ∈ L.avail) ∧ SlotRule P op (frameOf D r.2) (needOf D r.2) D := by
  have ho := h.over op
  cases hr with
  | none =>
    refine ⟨ho, fun c hc => (over_mem (hD c hc)).1, ?_, fun c hc => ho.range (hD c hc), fun c hc => .inl ⟨hc, (over_mem (hD c hc)).2.1, fun h => absurd rfl h⟩, .inl rfl⟩
    cases hd : D with
    | nil => exact .inl rfl
    | cons c l => exact .inr (over_mem (hD c (by rw [hd]; exact List.mem_cons_self))).2.2
  | store e hs =>
    rename_i src off
    have hm := ho.made (hP _ _ e)
    have efx : (L.over op).fx = L.fx := (over_sub op L).2.2.2
    have key : ∀ c ∈ D, c = .slot L.fx off ∨ (c ∈ (L.over op).avail ∧ c.reg ≠ L.fx) := fun c hc => by
      have := made_mem ho (hD c hc); rwa [efx] at this
    refine ⟨hm, fun c hc => ?_, .inr (by rw [e]; rfl), fun c hc => hm.range (hD c hc), fun c hc => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
      rcases key c h1 with rfl | h3
      · exact absurd rfl (bne_iff_ne.mp h2)
      · exact (over_mem h3.1).1
    · show _ ∨ (wanted L.fx D ≠ 0 ∧ _)
      rcases key c hc with rfl | ⟨h1, h2⟩
      · right
        rcases wanted_eq (x := L.fx) (D := D) with ⟨h3, -⟩ | ⟨-, h3⟩
        · refine ⟨?_, src, off, e, by show _ = Cert.slot (wanted L.fx D) off; rw [h3]⟩
          rw [h3]; exact h.over op |>.ne_zero (c := .slot L.fx off) |> fun _ => fun h0 => by have := h.fx; rw [h0] at this; exact absurd this.1 (by decide)
        · exact absurd rfl (h3 _ hc)
      · refine .inl ⟨List.mem_filter.mpr ⟨hc, bne_iff_ne.mpr h2⟩, (over_mem h1).2.1, fun h3 _ _ _ => ?_⟩
        show _ ≠ wanted L.fx D
        rcases wanted_eq (x := L.fx) (D := D) with ⟨h4, -⟩ | ⟨h4, -⟩
        · rw [h4]; exact h2
        · exact absurd h4 h3
    · show wanted L.fx D = 0 ∨ _
      rcases wanted_eq (x := L.fx) (D := D) with ⟨h4, -⟩ | ⟨h4, -⟩
      · right
        show (7 ≤ (wanted L.fx D).toNat ∧ (wanted L.fx D).toNat ≤ 15) ∧ _
        rw [h4]
        have := h.fx
        exact ⟨by omega, .inl ⟨src, off, e, hs⟩⟩
      · exact .inl h4
  | load e hd hc hoff =>
    rename_i dst off c
    have hc' : c.cert ∈ (L.over op).avail := mem_avail.mpr (.inr ⟨c, hc, rfl⟩)
    refine ⟨ho, fun d hd' => ?_, .inr (by rw [e]; rfl), fun d hd' => ho.range (hD d hd'), fun d hd' => ?_, .inr ⟨ho.range hc', .inr ⟨dst, off, e, hd, ?_⟩⟩⟩
    · rcases mem_add.mp hd' with rfl | h1
      · exact (over_mem hc').1
      · exact (over_mem (hD d h1)).1
    · refine .inl ⟨mem_add.mpr (.inr hd'), (over_mem (hD d hd')).2.1, fun _ s o e' => ?_⟩
      rw [e] at e'; cases e'
    · refine mem_add.mpr (.inl ?_)
      show Cert.slot c.x off = Cert.slot c.x c.off
      rw [hoff]

/-! ### The guards of a slice -/

/-- **What `covers` certifies.** The producer `a` and the consumer `b` guard the same base
    register with the same access right, the consumer's byte range
    `[b.minOff, b.minOff + b.span)` lies inside the producer's, and the pointer adjustment
    `b.minOff - a.minOff` is the exact difference of the two offsets (no 32-bit wrap). -/
theorem covers_spec {a b : WindowGuardPlan} (h : covers a b = true) :
    a.baseReg = b.baseReg ∧ a.writable = b.writable ∧ 0 < b.span.toNat ∧
    a.minOff.toInt ≤ b.minOff.toInt ∧
    b.minOff.toInt + b.span.toNat ≤ a.minOff.toInt + a.span.toNat ∧
    a.span.toNat < 2 ^ 31 ∧
    (b.minOff - a.minOff).toInt = b.minOff.toInt - a.minOff.toInt := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hw⟩, hpos⟩, hle⟩, hlt⟩, hmin⟩, hd⟩ := h
  have hpos' : 0 < b.span.toNat := UInt32.lt_iff_toNat_lt.mp hpos
  have hle' : b.span.toNat ≤ a.span.toNat := UInt32.le_iff_toNat_le.mp hle
  have hlt' : a.span.toNat < 2147483648 := UInt32.lt_iff_toNat_lt.mp hlt
  have hmin' : a.minOff.toInt ≤ b.minOff.toInt := Int32.le_iff_toInt_le.mp hmin
  have hd' := UInt32.le_iff_toNat_le.mp hd
  rw [UInt32.toNat_sub_of_le _ _ hle, UInt32.toNat_sub] at hd'
  have ha := BitVec.toInt_eq_toNat_cond a.minOff.toBitVec
  have hb' := BitVec.toInt_eq_toNat_cond b.minOff.toBitVec
  have hau : a.minOff.toBitVec.toNat < 4294967296 := a.minOff.toBitVec.isLt
  have hbu : b.minOff.toBitVec.toNat < 4294967296 := b.minOff.toBitVec.isLt
  have ha2 : a.minOff.toUInt32.toNat = a.minOff.toBitVec.toNat := rfl
  have hb2 : b.minOff.toUInt32.toNat = b.minOff.toBitVec.toNat := rfl
  have ha3 : a.minOff.toInt = a.minOff.toBitVec.toInt := rfl
  have hb3 : b.minOff.toInt = b.minOff.toBitVec.toInt := rfl
  have hsz : (Int32.size : Int) = 4294967296 := rfl
  rw [ha2, hb2] at hd'
  rw [ha3, hb3] at hmin' ⊢
  have hlo := Int32.le_toInt a.minOff
  have hhi := Int32.toInt_lt b.minOff
  refine ⟨hb, hw, hpos', hmin', ?_, hlt', ?_⟩
  · split at ha <;> split at hb' <;> omega
  · rw [Int32.toInt_sub, ha3, hb3, Int.bmod_eq_of_le (by split at ha <;> split at hb' <;> omega)
      (by split at ha <;> split at hb' <;> omega)]


/-- `ws` of the window registers, or the other. -/
def Fits (g : WindowGuardPlan) : Prop := g.winSlot = 0 ∨ g.winSlot = 1

/-- A guard `g` of the slice, the register `u` its check is told, and the certificates `N` in front of the slice. -/
def Told (N : List Cert) (u : Use) (g : WindowGuardPlan) : Prop :=
  u.xmm = 0 ∨ ∃ w : Window, w.cert ∈ N ∧ covers w.g g = true ∧ u = ⟨w.x, g.minOff - w.g.minOff⟩

/-- What a slice's guards do to the copies: `news` are the pointers they make, for the slots `save0` and `save1`. -/
structure Guards (L M : Live) (gs : List WindowGuardPlan) (u0 u1 : Option (Use × Cert)) (x0 x1 : UInt8) (news : List Window) : Prop where
  new    : ∀ w ∈ news, w.g ∈ gs ∧ Fits w.g ∧ (7 ≤ w.x.toNat ∧ w.x.toNat ≤ 12) ∧ w.x = if w.g.winSlot == 0 then x0 else x1
  save0  : x0 = 0 ∨ ∃ w ∈ news, w.x = x0 ∧ w.g.winSlot = 0
  save1  : x1 = 0 ∨ ∃ w ∈ news, w.x = x1 ∧ w.g.winSlot = 1
  apart  : x0 = 0 ∨ x0 ≠ x1
  wins   : ∀ w ∈ M.wins, w ∈ news ∨ (w ∈ L.wins ∧ ∀ v ∈ news, w.x ≠ v.x)
  copies : M.copies.Sublist L.copies
  one    : M.wins.Pairwise fun a b => a.x ≠ b.x
  cursor : 7 ≤ M.cursor.toNat ∧ M.cursor.toNat ≤ 12
  fx     : M.fx = L.fx
  use0   : ∀ u, u0 = some u → ∃ w ∈ L.wins, ∃ g, gs[0]? = some g ∧ covers w.g g = true ∧ u = w.use g
  use1   : ∀ u, u1 = some u → ∃ w ∈ L.wins, ∃ g, gs[1]? = some g ∧ covers w.g g = true ∧ u = w.use g

/-- **The rule of the guards of a slice**: `N` in front, `D` behind, `h` what the emitter is told. -/
structure HeadRule (gs : List WindowGuardPlan) (h : Hint) (N D : List Cert) : Prop where
  first  : ∀ g, gs[0]? = some g → Told N h.first g
  second : ∀ g, gs[1]? = some g → Told N h.second g
  save0  : h.save0 = 0 ∨ (7 ≤ h.save0.toNat ∧ h.save0.toNat ≤ 12) ∧ ∃ g ∈ gs, g.winSlot = 0
  save1  : h.save1 = 0 ∨ (7 ≤ h.save1.toNat ∧ h.save1.toNat ≤ 12) ∧ ∃ g ∈ gs, g.winSlot = 1
  apart  : h.save0 = 0 ∨ h.save0 ≠ h.save1
  pass   : ∀ c ∈ D, (c ∈ N ∧ c.reg ≠ h.save0 ∧ c.reg ≠ h.save1) ∨
    ∃ g ∈ gs, (if g.winSlot == 0 then h.save0 else h.save1) ≠ 0 ∧ c = .win (if g.winSlot == 0 then h.save0 else h.save1) g.baseReg g.minOff g.span g.writable

theorem find_spec {L : Live} {ws : List Window} {g : WindowGuardPlan} {w : Window} (h : L.find ws g = some w) : w ∈ ws ∧ covers w.g g = true := by
  have h1 := List.find?_some h
  rw [Bool.and_eq_true] at h1
  exact ⟨List.mem_of_find?_eq_some h, h1.2⟩

theorem mem_reads {c : Cert} {D : List Cert} {u : Option (Use × Cert)} : c ∈ reads D u ↔ (∃ v, u = some v ∧ c = v.2) ∨ c ∈ D := by
  cases u with
  | none => exact ⟨.inr, fun h => h.elim (fun ⟨_, h, _⟩ => by cases h) id⟩
  | some v => exact mem_add.trans (or_congr_left ⟨fun h => ⟨v, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩)

theorem guards_rule {L M : Live} (h : Ok P L) {gs : List WindowGuardPlan} {u0 u1 : Option (Use × Cert)} {x0 x1 : UInt8} {news : List Window}
    (G : Guards L M gs u0 u1 x0 x1 news) {D : List Cert} (hD : ∀ c ∈ D, c ∈ M.avail) (pc : Nat) (h0 : Hint) :
    Ok P M ∧ (∀ c ∈ (Mark.head pc u0 u1 x0 x1).need D, c ∈ L.avail) ∧
      HeadRule gs ((Mark.head pc u0 u1 x0 x1).tell D h0) ((Mark.head pc u0 u1 x0 x1).need D) D := by
  have hM : Ok P M := ⟨fun w hw => (G.wins w hw).elim (fun hw => (G.new w hw).2.2.1) fun hw => h.wins w hw.1, fun f hf => h.copies f (G.copies.subset hf), G.one,
    h.one'.sublist G.copies, G.cursor, by rw [G.fx]; exact h.fx⟩
  have nw : ∀ w ∈ news, w.x = x0 ∨ w.x = x1 := fun w hw => by
    have := (G.new w hw).2.2.2; split at this
    · exact .inl this
    · exact .inr this
  have r0 : x0 = 0 ∨ 7 ≤ x0.toNat ∧ x0.toNat ≤ 12 := G.save0.imp id fun ⟨w, hw, e, _⟩ => e ▸ (G.new w hw).2.2.1
  have r1 : x1 = 0 ∨ 7 ≤ x1.toNat ∧ x1.toNat ≤ 12 := G.save1.imp id fun ⟨w, hw, e, _⟩ => e ▸ (G.new w hw).2.2.1
  -- a certificate behind the guards is a new pointer, or was in front
  have key : ∀ c ∈ D, (∃ w ∈ news, c = w.cert) ∨ (c ∈ L.avail ∧ c.reg ≠ x0 ∧ c.reg ≠ x1) := fun c hc => by
    have ne : ∀ x : UInt8, (x = 0 ∨ 7 ≤ x.toNat ∧ x.toNat ≤ 12) → (7 ≤ x.toNat ∧ x.toNat ≤ 12 → c.reg ≠ x) → c.reg ≠ x := fun x hx h' =>
      hx.elim (fun e => by rw [e]; exact hM.ne_zero (hD c hc)) h'
    rcases mem_avail.mp (hD c hc) with ⟨w, hw, rfl⟩ | ⟨f, hf, rfl⟩
    · rcases G.wins w hw with hn | ⟨h1, h2⟩
      · exact .inl ⟨w, hn, rfl⟩
      · refine .inr ⟨mem_avail.mpr (.inl ⟨w, h1, rfl⟩), ne x0 r0 fun hx => ?_, ne x1 r1 fun hx => ?_⟩
        · obtain ⟨v, hv, e, -⟩ := G.save0.resolve_left fun e => by rw [e] at hx; exact absurd hx.1 (by decide)
          rw [← e]; exact h2 v hv
        · obtain ⟨v, hv, e, -⟩ := G.save1.resolve_left fun e => by rw [e] at hx; exact absurd hx.1 (by decide)
          rw [← e]; exact h2 v hv
    · have hr := (h.copies f (G.copies.subset hf)).1
      refine .inr ⟨mem_avail.mpr (.inr ⟨f, G.copies.subset hf, rfl⟩), ne x0 r0 fun hx e => ?_, ne x1 r1 fun hx e => ?_⟩
      · rw [show f.x = x0 from e] at hr; omega
      · rw [show f.x = x1 from e] at hr; omega
  have memN : ∀ {c}, c ∈ (Mark.head pc u0 u1 x0 x1).need D ↔ (∃ v, u1 = some v ∧ c = v.2) ∨ (∃ v, u0 = some v ∧ c = v.2) ∨ (c ∈ D ∧ c.reg ≠ x0 ∧ c.reg ≠ x1) := by
    intro c
    refine mem_reads.trans (or_congr_right (mem_reads.trans (or_congr_right ?_)))
    rw [List.mem_filter, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
  have told : ∀ (u : Option (Use × Cert)) (i : Nat), (∀ v, u = some v → ∃ w ∈ L.wins, ∃ g, gs[i]? = some g ∧ covers w.g g = true ∧ v = w.use g) →
      (∀ v, u = some v → v.2 ∈ (Mark.head pc u0 u1 x0 x1).need D) → ∀ g, gs[i]? = some g → Told ((Mark.head pc u0 u1 x0 x1).need D) (useOf u) g := fun u i hu hn g hg => by
    cases u with
    | none => exact .inl rfl
    | some v =>
      obtain ⟨w, hw, g', hg', hc, rfl⟩ := hu v rfl
      rw [hg] at hg'; cases hg'
      exact .inr ⟨w, hn _ rfl, hc, rfl⟩
  have saved : ∀ (x : UInt8) (ws : UInt8), (x = 0 ∨ ∃ w ∈ news, w.x = x ∧ w.g.winSlot = ws) → wanted x D = 0 ∨ (7 ≤ (wanted x D).toNat ∧ (wanted x D).toNat ≤ 12) ∧ ∃ g ∈ gs, g.winSlot = ws :=
    fun x ws hx => by
      rcases wanted_eq (x := x) (D := D) with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e]; exact hx.imp id fun ⟨w, hw, e1, e2⟩ => ⟨e1 ▸ (G.new w hw).2.2.1, w.g, (G.new w hw).1, e2⟩
      · exact .inl e
  have nz : ∀ {c}, c ∈ D → ∀ x, c.reg ≠ x → c.reg ≠ wanted x D := fun {c} hc x hx => by
    rcases wanted_eq (x := x) (D := D) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact hx
    · rw [e]; exact hM.ne_zero (hD c hc)
  refine ⟨hM, fun c hc => ?_, ⟨told u0 0 G.use0 fun v hv => memN.mpr (.inr (.inl ⟨v, hv, rfl⟩)), told u1 1 G.use1 fun v hv => memN.mpr (.inl ⟨v, hv, rfl⟩), saved x0 0 G.save0, saved x1 1 G.save1, ?_, fun c hc => ?_⟩⟩
  · rcases memN.mp hc with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨w, hw, g, -, -, rfl⟩ := G.use1 v hv
      exact mem_avail.mpr (.inl ⟨w, hw, rfl⟩)
    · obtain ⟨w, hw, g, -, -, rfl⟩ := G.use0 v hv
      exact mem_avail.mpr (.inl ⟨w, hw, rfl⟩)
    · rcases key c h1 with ⟨w, hw, rfl⟩ | h4
      · exact ((nw w hw).elim h2 h3).elim
      · exact h4.1
  · show wanted x0 D = 0 ∨ wanted x0 D ≠ wanted x1 D
    rcases wanted_eq (x := x0) (D := D) with ⟨e, c, hc, hr⟩ | ⟨e, -⟩
    · right
      rw [e]
      rcases wanted_eq (x := x1) (D := D) with ⟨e', -⟩ | ⟨e', -⟩
      · rw [e']; exact G.apart.resolve_left fun e0 => hM.ne_zero (hD c hc) (hr.trans e0)
      · rw [e']; exact fun e0 => hM.ne_zero (hD c hc) (hr.trans e0)
    · exact .inl e
  · rcases key c hc with ⟨w, hw, rfl⟩ | ⟨-, h2, h3⟩
    · right
      obtain ⟨n1, n2, n3, n4⟩ := G.new w hw
      have hz : w.x ≠ 0 := fun e => by rw [e] at n3; exact absurd n3.1 (by decide)
      refine ⟨w.g, n1, ?_⟩
      show (if w.g.winSlot == 0 then wanted x0 D else wanted x1 D) ≠ 0 ∧ _ = Cert.win (if w.g.winSlot == 0 then wanted x0 D else wanted x1 D) _ _ _ _
      have e : (if w.g.winSlot == 0 then wanted x0 D else wanted x1 D) = w.x := by
        have self : ∀ x, w.x = x → wanted x D = w.x := fun x e => by
          rcases wanted_eq (x := x) (D := D) with ⟨e', -⟩ | ⟨-, e'⟩
          · rw [e', e]
          · exact absurd e (e' _ hc)
        split at n4
        · rename_i hs; rw [ite_eq_left hs]; exact self x0 n4
        · rename_i hs; rw [ite_eq_right hs]; exact self x1 n4
      rw [e]; exact ⟨hz, rfl⟩
    · exact .inl ⟨memN.mpr (.inr (.inr ⟨hc, h2, h3⟩)), nz hc x0 h2, nz hc x1 h3⟩

theorem keep_one {L : Live} (h : L.wins.Pairwise fun a b => a.x ≠ b.x) (g : WindowGuardPlan) : (L.keep g).wins.Pairwise fun a b => a.x ≠ b.x :=
  List.pairwise_cons.mpr ⟨fun w hw => Ne.symm (bne_iff_ne.mp (List.mem_filter.mp hw).2), h.sublist List.filter_sublist⟩

theorem saves_eq {L : Live} {g : WindowGuardPlan} (hg : Fits g) : (g.winSlot = 0 ∧ L.saves g 0 = L.cursor ∧ L.saves g 1 = 0) ∨ (g.winSlot = 1 ∧ L.saves g 0 = 0 ∧ L.saves g 1 = L.cursor) := by
  unfold Live.saves
  rcases hg with e | e <;> rw [e]
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

theorem cursor_ne {L : Live} (h : Ok P L) : L.cursor ≠ 0 := fun e => by have := h.cursor; rw [e] at this; exact absurd this.1 (by decide)

/-- One guard that probes. -/
theorem guards_miss {L M : Live} (h : Ok P L) {gs : List WindowGuardPlan} {g : WindowGuardPlan} (hg : g ∈ gs) (hf : Fits g) {u0 u1 : Option (Use × Cert)}
    (h1 : M.wins.Sublist (L.keep g).wins) (h2 : M.copies.Sublist L.copies) (h3 : M.cursor = (L.keep g).cursor) (h4 : M.fx = L.fx)
    (use0 : ∀ u, u0 = some u → ∃ w ∈ L.wins, ∃ g, gs[0]? = some g ∧ covers w.g g = true ∧ u = w.use g)
    (use1 : ∀ u, u1 = some u → ∃ w ∈ L.wins, ∃ g, gs[1]? = some g ∧ covers w.g g = true ∧ u = w.use g) :
    Guards L M gs u0 u1 (L.saves g 0) (L.saves g 1) [⟨L.cursor, g, L.count⟩] := by
  refine ⟨fun w hw => ?_, ?_, ?_, ?_, fun w hw => ?_, h2, (keep_one h.one g).sublist h1, by rw [h3]; exact bump_window h.cursor, h4, use0, use1⟩
  · rw [List.mem_singleton.mp hw]
    refine ⟨hg, hf, h.cursor, ?_⟩
    rcases saves_eq (L := L) hf with ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩ <;> (dsimp only; rw [e, e1, e2]; rfl)
  · rcases saves_eq (L := L) hf with ⟨e, e1, -⟩ | ⟨e, e1, -⟩
    · exact .inr ⟨_, List.mem_singleton_self _, e1.symm, e⟩
    · exact .inl e1
  · rcases saves_eq (L := L) hf with ⟨e, -, e1⟩ | ⟨e, -, e1⟩
    · exact .inl e1
    · exact .inr ⟨_, List.mem_singleton_self _, e1.symm, e⟩
  · rcases saves_eq (L := L) hf with ⟨-, e1, e2⟩ | ⟨-, e1, -⟩
    · right; rw [e1, e2]; exact cursor_ne h
    · exact .inl e1
  · rcases List.mem_cons.mp (h1.subset hw) with rfl | hw
    · exact .inl (List.mem_singleton_self _)
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hw
      exact .inr ⟨h1, fun v hv => by rw [List.mem_singleton.mp hv]; exact bne_iff_ne.mp h2⟩

/-- No guard probes. -/
theorem guards_hit {L M : Live} (h : Ok P L) {gs : List WindowGuardPlan} {u0 u1 : Option (Use × Cert)}
    (h1 : M.wins = L.wins) (h2 : M.copies.Sublist L.copies) (h3 : M.cursor = L.cursor) (h4 : M.fx = L.fx)
    (use0 : ∀ u, u0 = some u → ∃ w ∈ L.wins, ∃ g, gs[0]? = some g ∧ covers w.g g = true ∧ u = w.use g)
    (use1 : ∀ u, u1 = some u → ∃ w ∈ L.wins, ∃ g, gs[1]? = some g ∧ covers w.g g = true ∧ u = w.use g) : Guards L M gs u0 u1 0 0 [] :=
  ⟨fun _ h => (by cases h), .inl rfl, .inl rfl, .inl rfl, fun w hw => .inr ⟨h1 ▸ hw, fun _ h => (by cases h)⟩, h2, by rw [h1]; exact h.one, by rw [h3]; exact h.cursor, h4, use0, use1⟩

/-- What `head1` does. -/
theorem head1_guards {L : Live} (h : Ok P L) {g : WindowGuardPlan} (hf : Fits g) (pc : Nat) (single one fits : Bool) :
    ∃ u0 x0 x1 news, (L.head1 g pc single one fits).2 = .head pc u0 none x0 x1 ∧ Guards L (L.head1 g pc single one fits).1 [g] u0 none x0 x1 news ∧
      -- a store that probes leaves no older pointer
      (u0 = none → g.writable = true → ∀ w ∈ (L.head1 g pc single one fits).1.wins, w ∈ news) ∧
      -- and an access replayed alone no copy of a frame slot
      (single = true → u0 ≠ none ∨ fits = false → (L.head1 g pc single one fits).1.copies = []) := by
  unfold Live.head1
  split
  · rename_i w hw
    obtain ⟨h1, h2⟩ := find_spec hw
    refine ⟨_, _, _, [], rfl, guards_hit h rfl ?_ rfl rfl (fun u hu => ⟨w, h1, g, rfl, h2, (Option.some.inj hu).symm⟩) (fun _ h => by cases h), (fun h => nomatch h), (fun hs _ => by rw [hs]; rfl)⟩
    dsimp only; split
    · exact List.nil_sublist _
    · exact .refl _
  · refine ⟨_, _, _, _, rfl, guards_miss h (List.mem_singleton_self g) hf ?_ ?_ rfl rfl (fun _ h => by cases h) (fun _ h => by cases h), fun _ hw w hm => ?_, fun hs hx => ?_⟩
    · dsimp only; split
      · exact List.take_sublist _ _
      · exact .refl _
    · dsimp only; split
      · exact List.nil_sublist _
      · exact .refl _
    · dsimp only at hm; rw [ite_eq_left hw] at hm; exact hm
    · rw [hs, hx.resolve_left (fun h => h rfl)]; rfl

theorem or_zero8 (x : UInt8) : x ||| 0 = x ∧ 0 ||| x = x := by
  constructor <;> (apply UInt8.toBitVec_inj.mp; simp)

/-- What `head2` does. -/
theorem head2_guards {L : Live} (h : Ok P L) {a b : WindowGuardPlan} (ha : Fits a) (hb : Fits b) (hne : a.winSlot ≠ b.winSlot) (pc : Nat) :
    ∃ u0 u1 x0 x1 news, (L.head2 a b pc).2 = .head pc u0 u1 x0 x1 ∧ Guards L (L.head2 a b pc).1 [a, b] u0 u1 x0 x1 news := by
  have no : ∀ i : Nat, ∀ u, (none : Option (Use × Cert)) = some u → ∃ w ∈ L.wins, ∃ g, [a, b][i]? = some g ∧ covers w.g g = true ∧ u = w.use g := fun _ _ h => by cases h
  unfold Live.head2
  split
  · rename_i w hw
    obtain ⟨h1, h2⟩ := find_spec hw
    have u0 : ∀ u, some (w.use a) = some u → ∃ w ∈ L.wins, ∃ g, [a, b][0]? = some g ∧ covers w.g g = true ∧ u = w.use g :=
      fun u hu => ⟨w, h1, a, rfl, h2, (Option.some.inj hu).symm⟩
    split
    · rename_i v hv
      obtain ⟨h3, h4⟩ := find_spec hv
      exact ⟨_, _, _, _, _, rfl, guards_hit h rfl (.refl _) rfl rfl u0 fun u hu => ⟨v, h3, b, rfl, h4, (Option.some.inj hu).symm⟩⟩
    · exact ⟨_, _, _, _, _, rfl, guards_miss h (List.mem_cons_of_mem _ List.mem_cons_self) hb (.refl _) (.refl _) rfl rfl u0 (no 1)⟩
  · dsimp only
    split
    · rename_i v hv
      obtain ⟨h3, h4⟩ := find_spec hv
      exact ⟨_, _, _, _, _, rfl, guards_miss h List.mem_cons_self ha (.refl _) (.refl _) rfl rfl (no 0)
        fun u hu => ⟨v, (List.mem_filter.mp h3).1, b, rfl, h4, (Option.some.inj hu).symm⟩⟩
    · -- both probe
      have hK : Ok P (L.keep a) := ⟨(guards_rule h (guards_miss h (gs := [a]) (u0 := none) (u1 := none) List.mem_cons_self ha (.refl _) (.refl _) rfl rfl (fun _ h => by cases h) (fun _ h => by cases h)) (D := []) (fun _ h => by cases h) pc {}).1.wins,
        h.copies, keep_one h.one a, h.one', bump_window h.cursor, h.fx⟩
      have hc : (L.keep a).cursor ≠ L.cursor := by
        show (if L.cursor == 12 then 7 else L.cursor + 1) ≠ L.cursor
        have := h.cursor
        split
        · rename_i e; rw [beq_iff_eq.mp e]; decide
        · intro e
          have := congrArg UInt8.toNat e
          rw [UInt8.toNat_add] at this
          change (L.cursor.toNat + 1) % 256 = _ at this
          omega
      have z := or_zero8
      have key : (L.saves a 0 ||| (L.keep a).saves b 0 = if a.winSlot == 0 then L.cursor else (L.keep a).cursor) ∧
          (L.saves a 1 ||| (L.keep a).saves b 1 = if a.winSlot == 0 then (L.keep a).cursor else L.cursor) ∧ (a.winSlot = 0 ∧ b.winSlot = 1 ∨ a.winSlot = 1 ∧ b.winSlot = 0) := by
        rcases saves_eq (L := L) ha with ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩ <;> rcases saves_eq (L := L.keep a) hb with ⟨e', e3, e4⟩ | ⟨e', e3, e4⟩
        · exact absurd (e.trans e'.symm) hne
        · rw [e1, e2, e3, e4, e]; exact ⟨(z _).1, (z _).2, .inl ⟨rfl, e'⟩⟩
        · rw [e1, e2, e3, e4, e]; exact ⟨(z _).2, (z _).1, .inr ⟨rfl, e'⟩⟩
        · exact absurd (e.trans e'.symm) hne
      obtain ⟨k0, k1, kw⟩ := key
      refine ⟨_, _, _, _, [⟨(L.keep a).cursor, b, L.count⟩, ⟨L.cursor, a, L.count⟩], rfl, ?_⟩
      rw [k0, k1]
      refine ⟨fun w hw => ?_, ?_, ?_, ?_, fun w hw => ?_, .refl _, keep_one hK.one b, bump_window hK.cursor, rfl, no 0, no 1⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, hb, hK.cursor, ?_⟩
          dsimp only
          rcases kw with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> rfl
        · rw [List.mem_singleton.mp hw]
          refine ⟨List.mem_cons_self, ha, h.cursor, ?_⟩
          dsimp only
          rcases kw with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] <;> rfl
      · right
        rcases kw with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e]
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, e⟩
        · exact ⟨_, List.mem_cons_self, rfl, e'⟩
      · right
        rcases kw with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e]
        · exact ⟨_, List.mem_cons_self, rfl, e'⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, e⟩
      · right
        rcases kw with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · exact hc.symm
        · exact hc
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl List.mem_cons_self
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp hw
          have h2 := bne_iff_ne.mp h2
          rcases List.mem_cons.mp h1 with rfl | h1
          · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
          · obtain ⟨h1, h3⟩ := List.mem_filter.mp h1
            refine .inr ⟨h1, fun v hv => ?_⟩
            rcases List.mem_cons.mp hv with rfl | hv
            · exact h2
            · rw [List.mem_singleton.mp hv]; exact bne_iff_ne.mp h3

/-! ## 4. One block -/

/-- The two hints agree, but for what a block clears at its label. -/
structure Same (a b : Hint) : Prop where
  first : a.first = b.first
  second : a.second = b.second
  save0 : a.save0 = b.save0
  save1 : a.save1 = b.save1
  invalidate : a.invalidate = b.invalidate
  repair : a.repair = b.repair
  frame : a.frame = b.frame

theorem mem_slots {stop : Nat} {it : Item} : ∀ {k pc : Nat}, it ∈ slotItems ir stop k pc → ∃ q, it = .slot q (ir.getSlot q) ∧ Strides ir pc q ∧ q < stop
  | 0, _, h => by cases h
  | k + 1, pc, h => by
    unfold slotItems at h
    split at h
    · cases h
    · rename_i hlt
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨pc, rfl, .refl _, by omega⟩
      · obtain ⟨q, h1, h2, h3⟩ := mem_slots h
        exact ⟨q, h1, .step h2, h3⟩

theorem slotItems_first {stop k pc : Nat} {L : Live} {D : List Cert} (h : pc < stop) (hk : 0 < k := by omega) :
    need ir (slotItems ir stop k pc) L D = certsOf ir pc (slotItems ir stop k pc) L D := by
  cases k with
  | zero => omega
  | succ k => unfold slotItems; rw [ite_eq_right (by omega), certsOf_here rfl]

/-- What a slot's mark says beside the frame register. -/
theorem tellAt_slots {stop k pc j : Nat} {L : Live} {D : List Cert} {h : Hint} :
    ∃ x, tellAt ir j (slotItems ir stop k pc) L D h = { h with frame := x } := by
  induction k generalizing pc L with
  | zero => exact ⟨h.frame, rfl⟩
  | succ k ih =>
    unfold slotItems
    split
    · exact ⟨h.frame, rfl⟩
    · obtain ⟨x, hx⟩ := ih (pc := pc + (ir.getSlot pc).slotStride) (L := (Item.step ir L (.slot pc (ir.getSlot pc))).1)
      show ∃ y, tellOf _ j (tellAt ir j _ _ D h) _ = _
      rw [hx]
      have ho := slot_over pc (ir.getSlot pc) L
      show ∃ y, tellOf _ j _ (L.slot pc (ir.getSlot pc)).2 = _
      generalize L.slot pc (ir.getSlot pc) = r at ho
      cases ho with
      | none => exact ⟨x, rfl⟩
      | store | load =>
        dsimp only [tellOf]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨x, rfl⟩

/-- What a slot is told. -/
theorem tell_frame {L : Live} {pc : Nat} {op : IrOpView} {D : List Cert} {h : Hint} (h0 : h.frame = 0) (hD : ∀ c ∈ D, c.reg ≠ 0) :
    (tellOf D pc h (L.slot pc op).2).frame = frameOf D (L.slot pc op).2 := by
  have ho := slot_over pc op L
  generalize L.slot pc op = r at ho
  cases ho with
  | none => exact h0
  | load e hd hc hoff => show (if _ then _ else _ : Hint).frame = _; rw [ite_eq_left ⟨rfl, Bool.and_false _⟩]; rfl
  | store e hs =>
    show (if _ then _ else _ : Hint).frame = wanted _ D
    split
    · rfl
    · rename_i h1
      have : D = [] := by
        cases D with
        | nil => rfl
        | cons c l => exact absurd ⟨rfl, rfl⟩ h1
      rw [this]; exact h0

/-- A pointer needed in front of a stretch of slots is needed behind it. -/
theorem need_win {stop : Nat} {x : UInt8} {b : Reg} {m : Int32} {sp : UInt32} {wr : Bool} : ∀ {k pc : Nat} {L : Live} {D : List Cert},
    .win x b m sp wr ∈ need ir (slotItems ir stop k pc) L D → .win x b m sp wr ∈ D
  | 0, _, _, _, h => h
  | k + 1, pc, L, D, h => by
    unfold slotItems at h
    split at h
    · exact h
    · change _ ∈ needOf (need ir (slotItems ir stop k _) (L.slot pc (ir.getSlot pc)).1 D) (L.slot pc (ir.getSlot pc)).2 at h
      refine need_win (stop := stop) (k := k) (pc := pc + (ir.getSlot pc).slotStride) (L := (L.slot pc (ir.getSlot pc)).1) ?_
      have ho := slot_over pc (ir.getSlot pc) L
      revert h
      generalize need ir (slotItems ir stop k _) (L.slot pc (ir.getSlot pc)).1 D = E
      generalize L.slot pc (ir.getSlot pc) = r at ho
      intro h
      cases ho with
      | none => exact h
      | store => exact (List.mem_filter.mp h).1
      | load => exact (mem_add.mp h).resolve_left fun e => nomatch e

/-- **The rule of the slots of a stretch.** `H` and `K` are the plan and the certificates of the program at its slots. -/
theorem slots_view {H : Nat → UInt8} {K : Nat → List Cert} {B : Nat → Hint} (hB : ∀ q, (B q).frame = 0) {stop : Nat} (hP : ∀ q src off, q < stop → ir.getSlot q = .fastFrameStoreReg .b8 src off → P off) :
    ∀ {k pc : Nat} {L : Live} {D : List Cert}, stop - pc ≤ k → Strides ir pc stop → Ok P L →
      (∀ c ∈ D, c ∈ (after ir (slotItems ir stop k pc) L).avail) →
      (∀ q, Strides ir pc q → q < stop → H q = (tellAt ir q (slotItems ir stop k pc) L D (B q)).frame ∧ K q = certsOf ir q (slotItems ir stop k pc) L D) →
      (∀ c ∈ K stop, c ∈ D) →
      Ok P (after ir (slotItems ir stop k pc) L) ∧ (∀ c ∈ need ir (slotItems ir stop k pc) L D, c ∈ L.avail) ∧ (pc < stop → K pc = need ir (slotItems ir stop k pc) L D) ∧
        ∀ q, Strides ir pc q → q < stop → ∃ D' : List Cert, SlotRule P (ir.getSlot q) (H q) (K q) D' ∧ (∀ c ∈ K (q + (ir.getSlot q).slotStride), c ∈ D') ∧
          ∀ x b m sp wr, .win x b m sp wr ∈ D' → .win x b m sp wr ∈ D
  | 0, pc, L, D, hk, hs, hL, hD, hat, hend =>
    ⟨hL, hD, fun h => by omega, fun q h1 h2 => by have := h1.le; omega⟩
  | k + 1, pc, L, D, hk, hs, hL, hD, hat, hend => by
    by_cases hlt : stop ≤ pc
    · have e : slotItems ir stop (k + 1) pc = [] := by unfold slotItems; rw [ite_eq_left hlt]
      rw [e] at hD ⊢
      exact ⟨hL, hD, fun h => by omega, fun q h1 h2 => by have := h1.le; omega⟩
    have hpos := (ir.getSlot pc).slotStride_pos
    have e : slotItems ir stop (k + 1) pc = .slot pc (ir.getSlot pc) :: slotItems ir stop k (pc + (ir.getSlot pc).slotStride) := by
      rw [slotItems, ite_eq_right hlt]
    rw [e] at hD hat ⊢
    have hs' : Strides ir (pc + (ir.getSlot pc).slotStride) stop := by
      cases hs with
      | refl => omega
      | step h => exact h
    have ho := slot_over pc (ir.getSlot pc) L
    have hPc : ∀ src off, ir.getSlot pc = .fastFrameStoreReg .b8 src off → P off := fun src off h => hP pc src off (by omega) h
    have okM : Ok P (L.slot pc (ir.getSlot pc)).1 := (slot_rule hL ho (D := []) (fun _ h => by cases h) hPc).1
    have away : ∀ q, pc + (ir.getSlot pc).slotStride ≤ q → pc ≠ q := fun q h => by omega
    obtain ⟨i1, i2, i3, i4⟩ := slots_view (H := H) (K := K) hB hP (k := k) (pc := pc + (ir.getSlot pc).slotStride) (L := (L.slot pc (ir.getSlot pc)).1) (D := D) (by omega) hs' okM hD (fun q h1 h2 => by
      obtain ⟨a1, a2⟩ := hat q (.step h1) h2
      have hne := away q h1.le
      exact ⟨a1.trans (congrArg Hint.frame (tellAt_skip (it := .slot pc (ir.getSlot pc)) (fun h => hne (Option.some.inj h)) _ _ _ _)), a2.trans (certsOf_skip (it := .slot pc (ir.getSlot pc)) (fun h => hne (Option.some.inj h)) _ _ _)⟩) hend
    obtain ⟨s1, s2, s3⟩ := slot_rule hL ho i2 hPc
    have hK : K pc = needOf (need ir (slotItems ir stop k (pc + (ir.getSlot pc).slotStride)) (L.slot pc (ir.getSlot pc)).1 D) (L.slot pc (ir.getSlot pc)).2 := by
      exact (hat pc (.refl _) (by omega)).2.trans (certsOf_here rfl _ _ _)
    refine ⟨i1, s2, fun _ => hK, fun q h1 h2 => ?_⟩
    cases h1 with
    | step h1 => exact i4 q h1 h2
    | refl =>
      refine ⟨need ir (slotItems ir stop k (pc + (ir.getSlot pc).slotStride)) (L.slot pc (ir.getSlot pc)).1 D, ?_, fun c hc => ?_, fun _ _ _ _ _ h => need_win h⟩
      · have h0 : (tellAt ir pc (slotItems ir stop k (pc + (ir.getSlot pc).slotStride)) (L.slot pc (ir.getSlot pc)).1 D (B pc)).frame = 0 := by
          rw [tellAt_none fun it hit => by
            obtain ⟨q, rfl, h1, -⟩ := mem_slots hit
            exact fun h => away q h1.le (Option.some.inj h).symm]
          exact hB pc
        rw [hK, (hat pc (.refl _) (by omega)).1]
        show SlotRule P _ (tellOf _ pc _ (L.slot pc (ir.getSlot pc)).2).frame _ _
        have e := tell_frame (L := L) (pc := pc) (op := ir.getSlot pc) h0 fun c hc => okM.ne_zero (i2 c hc)
        exact Eq.mpr (congrArg (fun x => SlotRule P (ir.getSlot pc) x _ _) e) s3
      · by_cases hq : pc + (ir.getSlot pc).slotStride < stop
        · rw [i3 hq] at hc; exact hc
        · have he : pc + (ir.getSlot pc).slotStride = stop := by have := hs'.le; omega
          rw [he] at hc
          have : slotItems ir stop k (pc + (ir.getSlot pc).slotStride) = [] := by
            cases k with
            | zero => rfl
            | succ => unfold slotItems; rw [ite_eq_left (by omega)]
          rw [this]; exact hend c hc

/-- The guards of a slice kind. -/
def guardList : SliceKind → List WindowGuardPlan
  | .plain => []
  | .guarded1 g => [g]
  | .guarded2 a b => [a, b]

/-- **The rule of a guarded slice** `sl`: of its guards, its slots, and the end of its replay. `D` is what is needed behind the guards and `E` behind the slice, `H` what
    the emitter is told, `K` what is needed in front of each slot. -/
structure SliceRule (ir : PackedIrProg) (P : Int16 → Prop) (blk : MachBlock) (sl : MachSlice) (H : Nat → Hint) (K : Nat → List Cert) (D E : List Cert) : Prop where
  guards : HeadRule (guardList sl.kind) (H sl.startPc.toNat) (K sl.startPc.toNat) D
  slots  : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → ∃ D' : List Cert,
    SlotRule P (ir.getSlot q) (H q).frame (if q = sl.startPc.toNat then D else K q) D' ∧ (∀ c ∈ K (q + (ir.getSlot q).slotStride), c ∈ D') ∧
      ∀ x b m sp wr, .win x b m sp wr ∈ D' → .win x b m sp wr ∈ E
  /-- A store that probes leaves only its own pointer. -/
  probe  : ∀ g, sl.kind = .guarded1 g → (H sl.startPc.toNat).first.xmm = 0 → g.writable = true → ∀ c ∈ D, (∃ x off, c = .slot x off) ∨
    c.reg = (H sl.startPc.toNat).save0 ∨ c.reg = (H sl.startPc.toNat).save1
  /-- No copy of a frame slot crosses an access that is replayed alone. -/
  single : ∀ g, sl.kind = .guarded1 g → singletonHead ir sl.startPc.toNat sl.endPc.toNat = true → (H sl.startPc.toNat).first.xmm ≠ 0 ∨ singletonHeadFits ir blk sl g = false →
    ∀ c ∈ D, ∀ x off, c ≠ .slot x off
  /-- Every certificate at the end is cleared by the replay or loaded again. -/
  last   : ∀ c ∈ K sl.endPc.toNat, c ∈ E
  clears : (H sl.startPc.toNat).invalidate = maskOf E
  loads  : (H sl.startPc.toNat).repair = framesOf E
  copies : ∀ x off, .slot x off ∈ E → P off ∧ 13 ≤ x.toNat ∧ x.toNat ≤ 15
  wins   : ∀ x b m s w, .win x b m s w ∈ E → 7 ≤ x.toNat ∧ x.toNat ≤ 12
  one    : ∀ c ∈ E, ∀ d ∈ E, c.reg = d.reg → c = d

/-- The guards of a slice are of the two windows, each at most once. -/
def KindFits : SliceKind → Prop
  | .plain => True
  | .guarded1 g => Fits g
  | .guarded2 a b => Fits a ∧ Fits b ∧ a.winSlot ≠ b.winSlot

/-- What the plan says of a slice. -/
def SliceView (ir : PackedIrProg) (P : Int16 → Prop) (blk : MachBlock) (sl : MachSlice) (H : Nat → Hint) (K : Nat → List Cert) : Prop :=
  if sl.kind = .plain then ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → ∃ D' : List Cert,
    SlotRule P (ir.getSlot q) (H q).frame (K q) D' ∧ ∀ c ∈ K (q + (ir.getSlot q).slotStride), c ∈ D'
  else ∃ D E, SliceRule ir P blk sl H K D E

theorem use_ne {L : Live} (h : Ok P L) {w : Window} (hw : w ∈ L.wins) (g : WindowGuardPlan) : (w.use g).1.xmm ≠ 0 := fun e => by
  have := h.wins w hw; rw [show w.x = 0 from e] at this; exact absurd this.1 (by decide)

/-- **One slice.** -/
theorem slice_view {H : Nat → Hint} {K : Nat → List Cert} {blk : MachBlock} {sl : MachSlice} (hP : ∀ q src off, q < sl.endPc.toNat → ir.getSlot q = .fastFrameStoreReg .b8 src off → P off)
    (hlt : sl.startPc.toNat < sl.endPc.toNat) (hs : Strides ir sl.startPc.toNat sl.endPc.toNat) (hk : KindFits sl.kind) {L : Live} (hL : Ok P L) {D : List Cert}
    (hD : ∀ c ∈ D, c ∈ (after ir (sliceItems ir blk sl) L).avail)
    (hat : ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → Same (H q) (tellAt ir q (sliceItems ir blk sl) L D {}) ∧ K q = certsOf ir q (sliceItems ir blk sl) L D)
    (hend : ∀ c ∈ K sl.endPc.toNat, c ∈ D) :
    Ok P (after ir (sliceItems ir blk sl) L) ∧ (∀ c ∈ need ir (sliceItems ir blk sl) L D, c ∈ L.avail) ∧ K sl.startPc.toNat = need ir (sliceItems ir blk sl) L D ∧
      SliceView ir P blk sl H K := by
  unfold sliceItems at hD hat ⊢
  generalize hS : slotItems ir sl.endPc.toNat (sl.endPc.toNat - sl.startPc.toNat) sl.startPc.toNat = S at hD hat ⊢
  have hSm : ∀ it ∈ S, ∃ q, it = .slot q (ir.getSlot q) ∧ Strides ir sl.startPc.toNat q ∧ q < sl.endPc.toNat := fun it hi => mem_slots (by rw [hS]; exact hi)
  have hKs : K sl.startPc.toNat = need ir (.head blk sl :: (S ++ [.done sl])) L D := (hat _ (.refl _) hlt).2.trans (certsOf_here rfl _ _ _)
  -- the pieces of the pass
  generalize hh : L.head ir blk sl = r at *
  have eN : need ir (.head blk sl :: (S ++ [.done sl])) L D = needOf (need ir S r.1 D) r.2 := by
    show needOf (need ir (S ++ [.done sl]) (L.head ir blk sl).1 D) (L.head ir blk sl).2 = _
    rw [hh, need_append]
    have : need ir [.done sl] (after ir S r.1) D = D := by
      show needOf D (if _ then _ else _) = D
      split <;> rfl
    rw [this]
  have eA : after ir (.head blk sl :: (S ++ [.done sl])) L = { after ir S r.1 with slice := (after ir S r.1).slice + 1 } := by
    show after ir (S ++ [.done sl]) (L.head ir blk sl).1 = _
    rw [hh, after_append]; rfl
  have eK : ∀ q, q ≠ sl.startPc.toNat → certsOf ir q (.head blk sl :: (S ++ [.done sl])) L D = certsOf ir q S r.1 D := fun q hq => by
    rw [certsOf_skip (it := .head blk sl) fun h => hq (Option.some.inj h).symm]
    show certsOf ir q (S ++ [.done sl]) (L.head ir blk sl).1 D = _
    rw [hh, certsOf_left S fun it hi => by rw [List.mem_singleton.mp hi]; exact fun h => nomatch h]
    have : need ir [.done sl] (after ir S r.1) D = D := by
      show needOf D (if _ then _ else _) = D
      split <;> rfl
    rw [this]
  have eDone : need ir [.done sl] (after ir S r.1) D = D := by
    show needOf D (if _ then _ else _) = D
    split <;> rfl
  -- what the marks say
  have eT : ∀ q, tellAt ir q (.head blk sl :: (S ++ [.done sl])) L D {} =
      tellOf (need ir S r.1 D) q (tellAt ir q S r.1 D (tellAt ir q [.done sl] (after ir S r.1) D {})) r.2 := fun q => by
    show tellOf (need ir (S ++ [.done sl]) (L.head ir blk sl).1 D) q (tellAt ir q (S ++ [.done sl]) (L.head ir blk sl).1 D {}) (L.head ir blk sl).2 = _
    rw [hh, need_append, tellAt_append, eDone]
  have hB : ∀ q, (tellAt ir q [.done sl] (after ir S r.1) D {}).frame = 0 := fun q => by
    show (tellOf D q {} (if _ then _ else _)).frame = 0
    split
    · rfl
    · show (if _ then _ else _ : Hint).frame = 0
      split <;> rfl
  rw [eA] at hD ⊢
  rw [eN] at hKs ⊢
  have hD' : ∀ c ∈ D, c ∈ (after ir S r.1).avail := hD
  -- from the guards on
  have rest : Ok P r.1 → (∀ q (h : Hint), (tellOf (need ir S r.1 D) q h r.2).frame = h.frame) →
      Ok P (after ir S r.1) ∧ (∀ c ∈ need ir S r.1 D, c ∈ r.1.avail) ∧ ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → ∃ D' : List Cert,
        SlotRule P (ir.getSlot q) (H q).frame (if q = sl.startPc.toNat then need ir S r.1 D else K q) D' ∧ (∀ c ∈ K (q + (ir.getSlot q).slotStride), c ∈ D') ∧
          ∀ x b m sp wr, .win x b m sp wr ∈ D' → .win x b m sp wr ∈ D := fun hM hf => by
    have V := slots_view (P := P) (H := fun q => (H q).frame) (K := fun q => if q = sl.startPc.toNat then need ir S r.1 D else K q)
      (B := fun q => tellAt ir q [.done sl] (after ir S r.1) D {}) hB hP (k := sl.endPc.toNat - sl.startPc.toNat) (pc := sl.startPc.toNat) (L := r.1) (D := D) (Nat.le_refl _) hs hM
      (by rw [hS]; exact hD') (fun q h1 h2 => by
        rw [hS]
        obtain ⟨a1, a2⟩ := hat q h1 h2
        refine ⟨by rw [a1.frame, eT, hf], ?_⟩
        split
        · rename_i e
          subst e
          rw [← hS, slotItems_first (by omega)]
        · rename_i e; rw [a2, eK q e]) (fun c hc => by
        rw [ite_eq_right (by omega)] at hc; exact hend c hc)
    rw [hS] at V
    obtain ⟨v1, v2, -, v4⟩ := V
    refine ⟨v1, v2, fun q h1 h2 => ?_⟩
    obtain ⟨D', w1, w2, w3⟩ := v4 q h1 h2
    refine ⟨D', w1, fun c hc => w2 c ?_, w3⟩
    have := (ir.getSlot q).slotStride_pos
    have := h1.le
    rw [ite_eq_right (by omega)]; exact hc
  by_cases hp : sl.kind = .plain
  · have er : r = (L, none) := by rw [← hh]; unfold Live.head; rw [hp]
    subst er
    obtain ⟨v1, v2, v3⟩ := rest hL fun _ _ => rfl
    refine ⟨⟨v1.wins, v1.copies, v1.one, v1.one', v1.cursor, v1.fx⟩, v2, hKs, ?_⟩
    unfold SliceView
    rw [ite_eq_left hp]
    intro q h1 h2
    obtain ⟨D', w1, w2, -⟩ := v3 q h1 h2
    refine ⟨D', ?_, w2⟩
    split at w1
    · rename_i e; rw [e, hKs]; rw [e] at w1; exact w1
    · exact w1
  · -- behind guards
    have G : ∃ (u0 u1 : Option (Use × Cert)) (x0 x1 : UInt8) (news : List Window), r.2 = some (.head sl.startPc.toNat u0 u1 x0 x1) ∧
        Guards L r.1 (guardList sl.kind) u0 u1 x0 x1 news ∧
        (∀ g, sl.kind = .guarded1 g → u0 = none → g.writable = true → ∀ w ∈ r.1.wins, w ∈ news) ∧
        (∀ g, sl.kind = .guarded1 g → singletonHead ir sl.startPc.toNat sl.endPc.toNat = true → u0 ≠ none ∨ singletonHeadFits ir blk sl g = false → r.1.copies = []) := by
      rw [← hh]
      unfold Live.head
      cases hk' : sl.kind with
      | plain => exact absurd hk' hp
      | guarded1 g =>
        rw [hk'] at hk
        obtain ⟨u0, x0, x1, news, h1, h2, h3, h4⟩ := head1_guards hL hk sl.startPc.toNat (singletonHead ir sl.startPc.toNat sl.endPc.toNat) (sl.startPc.toNat + 1 == sl.endPc.toNat) (singletonHeadFits ir blk sl g)
        exact ⟨u0, none, x0, x1, news, congrArg some h1, h2, fun g' e => by cases e; exact h3, fun g' e => by cases e; exact h4⟩
      | guarded2 a b =>
        rw [hk'] at hk
        obtain ⟨u0, u1, x0, x1, news, h1, h2⟩ := head2_guards hL hk.1 hk.2.1 hk.2.2 sl.startPc.toNat
        exact ⟨u0, u1, x0, x1, news, congrArg some h1, h2, (fun g' e => nomatch e), (fun g' e => nomatch e)⟩
    obtain ⟨u0, u1, x0, x1, news, hm, G, g3, g4⟩ := G
    have hf : ∀ q (h : Hint), (tellOf (need ir S r.1 D) q h r.2).frame = h.frame := fun q h => by
      rw [hm]; show (if _ then _ else _ : Hint).frame = _; split <;> rfl
    obtain ⟨v1, v2, v3⟩ := rest (guards_rule hL G (D := []) (fun _ h => by cases h) sl.startPc.toNat {}).1 hf
    obtain ⟨w1, w2, w3⟩ := guards_rule hL G v2 sl.startPc.toNat {}
    have eNeed : needOf (need ir S r.1 D) r.2 = (Mark.head sl.startPc.toNat u0 u1 x0 x1).need (need ir S r.1 D) := by rw [hm]; rfl
    -- what the emitter is told at the first slot
    have T := (hat _ (.refl _) hlt).1
    rw [eT] at T
    obtain ⟨xf, hxf⟩ := tellAt_slots (ir := ir) (stop := sl.endPc.toNat) (k := sl.endPc.toNat - sl.startPc.toNat) (pc := sl.startPc.toNat) (j := sl.startPc.toNat) (L := r.1) (D := D)
      (h := tellAt ir sl.startPc.toNat [.done sl] (after ir S r.1) D {})
    rw [hS] at hxf
    rw [hxf, hm] at T
    have hdone : tellAt ir sl.startPc.toNat [.done sl] (after ir S r.1) D {} = { invalidate := maskOf D, repair := framesOf D } := by
      show tellOf D _ {} (if (sl.kind == .plain) = true then _ else _) = _
      rw [ite_eq_right fun h => hp (MachPlanSliceProofs.kind_beq_plain h)]
      show (if _ then _ else _ : Hint) = _
      split
      · rfl
      · rename_i h
        have : D = [] := by
          cases D with
          | nil => rfl
          | cons c l => exact absurd ⟨rfl, rfl⟩ h
        rw [this]; rfl
    rw [hdone] at T
    have T2 : (H sl.startPc.toNat).first = useOf u0 ∧ (H sl.startPc.toNat).second = useOf u1 ∧ (H sl.startPc.toNat).save0 = wanted x0 (need ir S r.1 D) ∧
        (H sl.startPc.toNat).save1 = wanted x1 (need ir S r.1 D) ∧ (H sl.startPc.toNat).invalidate = maskOf D ∧ (H sl.startPc.toNat).repair = framesOf D := by
      by_cases hi : ((need ir S r.1 D).isEmpty && (Mark.head sl.startPc.toNat u0 u1 x0 x1).idle) = false
      · have e : tellOf (need ir S r.1 D) sl.startPc.toNat { ({ invalidate := maskOf D, repair := framesOf D } : Hint) with frame := xf } (some (.head sl.startPc.toNat u0 u1 x0 x1)) =
            (Mark.head sl.startPc.toNat u0 u1 x0 x1).tell (need ir S r.1 D) { ({ invalidate := maskOf D, repair := framesOf D } : Hint) with frame := xf } := by
          show (if _ then _ else _) = _; rw [ite_eq_left ⟨rfl, hi⟩]
        rw [e] at T
        exact ⟨T.first, T.second, T.save0, T.save1, T.invalidate, T.repair⟩
      · have e : tellOf (need ir S r.1 D) sl.startPc.toNat { ({ invalidate := maskOf D, repair := framesOf D } : Hint) with frame := xf } (some (.head sl.startPc.toNat u0 u1 x0 x1)) =
            { ({ invalidate := maskOf D, repair := framesOf D } : Hint) with frame := xf } := by
          show (if _ then _ else _) = _; rw [ite_eq_right fun h => hi h.2]
        rw [e] at T
        rw [Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff] at hi
        obtain ⟨hi, hj⟩ := hi
        simp only [Mark.idle, Bool.and_eq_true, Option.isNone_iff_eq_none] at hj
        rw [hi, hj.1, hj.2]
        exact ⟨T.first, T.second, T.save0, T.save1, T.invalidate, T.repair⟩
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := T2
    have w3 : HeadRule (guardList sl.kind) (H sl.startPc.toNat) (K sl.startPc.toNat) (need ir S r.1 D) := by
      rw [hKs, eNeed]
      exact ⟨by rw [t1]; exact w3.first, by rw [t2]; exact w3.second, by rw [t3]; exact w3.save0, by rw [t4]; exact w3.save1, by rw [t3, t4]; exact w3.apart, by rw [t3, t4]; exact w3.pass⟩
    refine ⟨⟨v1.wins, v1.copies, v1.one, v1.one', v1.cursor, v1.fx⟩, by rw [eNeed]; exact w2, hKs, ?_⟩
    unfold SliceView
    rw [ite_eq_right hp]
    refine ⟨_, D, w3, v3, fun g hg h0 hw c hc => ?_, fun g hg h1 h2 c hc x off e => ?_, hend, t5, t6, fun x off hc => ?_, fun x b m s w hc => ?_,
      fun c hc d hd => v1.inj (hD' c hc) (hD' d hd)⟩
    · rw [t1] at h0
      have hu : u0 = none := by
        cases hu : u0 with
        | none => rfl
        | some v =>
          obtain ⟨w, hw, g', -, -, rfl⟩ := G.use0 v hu
          rw [hu] at h0; exact absurd h0 (use_ne hL hw g')
      rcases mem_avail.mp (v2 c hc) with ⟨w, hw', rfl⟩ | ⟨f, -, rfl⟩
      · right
        have n4 := (G.new w (g3 g hg hu hw w hw')).2.2.2
        have self : ∀ x, w.x = x → wanted x (need ir S r.1 D) = w.x := fun x e => by
          rcases wanted_eq (x := x) (D := need ir S r.1 D) with ⟨e', -⟩ | ⟨-, e'⟩
          · rw [e', e]
          · exact absurd e (e' _ hc)
        rw [t3, t4]
        split at n4
        · exact .inl (self _ n4).symm
        · exact .inr (self _ n4).symm
      · exact .inl ⟨_, _, rfl⟩
    · have hc0 := g4 g hg h1 (h2.imp_left fun h2 hu => h2 (by rw [t1, hu]; rfl))
      rcases mem_avail.mp (v2 c hc) with ⟨w, -, e'⟩ | ⟨f, hf, -⟩
      · rw [e] at e'; cases e'
      · rw [hc0] at hf; cases hf
    · rcases mem_avail.mp (hD' _ hc) with ⟨w, -, e'⟩ | ⟨f, hf, e'⟩
      · cases e'
      · cases e'; exact ⟨(v1.copies f hf).2, (v1.copies f hf).1⟩
    · rcases mem_avail.mp (hD' _ hc) with ⟨w, hw, e'⟩ | ⟨f, -, e'⟩
      · cases e'; exact v1.wins w hw
      · cases e'

/-- Slices that follow one another over whole operations from slot `a` to slot `e`. -/
inductive Row (ir : PackedIrProg) : Nat → Nat → List MachSlice → Prop
  | nil (e : Nat) : Row ir e e []
  | cons {a e : Nat} {sl : MachSlice} {l : List MachSlice} (h1 : sl.startPc.toNat = a) (h2 : a < sl.endPc.toNat) (h3 : Strides ir a sl.endPc.toNat)
      (h4 : Row ir sl.endPc.toNat e l) : Row ir a e (sl :: l)

theorem Row.le {a e : Nat} {l : List MachSlice} (h : Row ir a e l) : a ≤ e := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ h2 _ _ ih => omega

theorem Row.first {a e : Nat} {l : List MachSlice} (h : Row ir a e l) (hlt : a < e) : ∃ sl l', l = sl :: l' ∧ sl.startPc.toNat = a := by
  cases h with
  | nil => exact absurd hlt (Nat.lt_irrefl _)
  | cons h1 => exact ⟨_, _, rfl, h1⟩

theorem slice_items {blk : MachBlock} {sl : MachSlice} (hlt : sl.startPc.toNat < sl.endPc.toNat) {it : Item} (hi : it ∈ sliceItems ir blk sl) {q : Nat}
    (h : it.pc? = some q ∨ it.at? = some q) : sl.startPc.toNat ≤ q ∧ q < sl.endPc.toNat := by
  rcases List.mem_cons.mp hi with rfl | hi
  · have : sl.startPc.toNat = q := h.elim Option.some.inj Option.some.inj
    omega
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨p, rfl, h1, h2⟩ := mem_slots hi
      have : p = q := h.elim Option.some.inj Option.some.inj
      rw [← this]; exact ⟨h1.le, h2⟩
    · rw [List.mem_singleton.mp hi] at h
      have : sl.startPc.toNat = q := h.elim Option.some.inj fun h => nomatch h
      omega

theorem row_items {blk : MachBlock} {a e : Nat} {l : List MachSlice} (R : Row ir a e l) {it : Item} (hi : it ∈ l.flatMap (sliceItems ir blk)) {q : Nat}
    (h : it.pc? = some q ∨ it.at? = some q) : a ≤ q ∧ q < e := by
  induction R with
  | nil => cases hi
  | cons h1 h2 h3 h4 ih =>
    rw [List.flatMap_cons] at hi
    have := h4.le
    rcases List.mem_append.mp hi with hi | hi
    · have := slice_items (by omega) hi h; omega
    · have := ih hi; omega

/-- **The slices of a block.** -/
theorem slices_view {H : Nat → Hint} {K : Nat → List Cert} {blk : MachBlock} {a e : Nat} {l : List MachSlice} (R : Row ir a e l) :
    (∀ q src off, q < e → ir.getSlot q = .fastFrameStoreReg .b8 src off → P off) → (∀ sl ∈ l, KindFits sl.kind) → ∀ {L : Live}, Ok P L → ∀ {D : List Cert},
    (∀ c ∈ D, c ∈ (after ir (l.flatMap (sliceItems ir blk)) L).avail) →
    (∀ q, Strides ir a q → q < e → Same (H q) (tellAt ir q (l.flatMap (sliceItems ir blk)) L D {}) ∧ K q = certsOf ir q (l.flatMap (sliceItems ir blk)) L D) →
    (∀ c ∈ K e, c ∈ D) →
    (∀ c ∈ need ir (l.flatMap (sliceItems ir blk)) L D, c ∈ L.avail) ∧ (∀ c ∈ K a, c ∈ need ir (l.flatMap (sliceItems ir blk)) L D) ∧ ∀ sl ∈ l, SliceView ir P blk sl H K := by
  induction R with
  | nil e => exact fun _ _ L _ D hD _ hend => ⟨hD, hend, fun _ h => by cases h⟩
  | @cons a e sl l h1 h2 h3 h4 ih =>
    intro hP hk L hL D hD hat hend
    subst h1
    have hle := h4.le
    have in1 : ∀ {it}, it ∈ sliceItems ir blk sl → ∀ {q}, (it.pc? = some q ∨ it.at? = some q) → q < sl.endPc.toNat := fun hi _ h => (slice_items h2 hi h).2
    have in2 : ∀ {it}, it ∈ l.flatMap (sliceItems ir blk) → ∀ {q}, (it.pc? = some q ∨ it.at? = some q) → sl.endPc.toNat ≤ q := fun hi _ h => (row_items h4 hi h).1
    rw [List.flatMap_cons] at hD hat ⊢
    rw [after_append] at hD
    -- the first slice, whatever is needed behind it
    have okM : Ok P (after ir (sliceItems ir blk sl) L) :=
      (slice_view (H := fun q => tellAt ir q (sliceItems ir blk sl) L [] {}) (K := fun q => certsOf ir q (sliceItems ir blk sl) L []) (D := []) (fun q s o hq => hP q s o (by omega)) h2 h3
        (hk sl List.mem_cons_self) hL (fun _ h => by cases h) (fun q _ _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩) (fun c hc => by
          rw [certsOf_none fun it hi e => absurd (in1 hi (.inr e)) (Nat.lt_irrefl _)] at hc; exact hc)).1
    obtain ⟨i1, i2, i3⟩ := ih hP (fun sl h => hk sl (List.mem_cons_of_mem _ h)) okM hD (fun q h5 h6 => by
      obtain ⟨a1, a2⟩ := hat q (h3.trans h5) h6
      have hq := h5.le
      rw [tellAt_append, tellAt_none fun it hi e => absurd (in1 hi (.inl e)) (Nat.not_lt_of_le hq)] at a1
      rw [certsOf_right _ fun it hi e => absurd (in1 hi (.inr e)) (Nat.not_lt_of_le hq)] at a2
      exact ⟨a1, a2⟩) hend
    obtain ⟨-, v2, v3, v4⟩ := slice_view (H := H) (K := K) (fun q s o hq => hP q s o (by omega)) h2 h3 (hk sl List.mem_cons_self) hL (D := need ir (l.flatMap (sliceItems ir blk)) (after ir (sliceItems ir blk sl) L) D) i1
      (fun q h5 h6 => by
        obtain ⟨a1, a2⟩ := hat q h5 (by omega)
        rw [tellAt_append, tellAt_none (its := l.flatMap (sliceItems ir blk)) fun it hi e => absurd (in2 hi (.inl e)) (Nat.not_le_of_lt h6)] at a1
        rw [certsOf_left _ fun it hi e => absurd (in2 hi (.inr e)) (Nat.not_le_of_lt h6)] at a2
        exact ⟨a1, a2⟩) i2
    rw [need_append]
    refine ⟨v2, fun c hc => by rw [← v3]; exact hc, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact v4
    · exact i3 x hx

/-! ## 5. The program -/

/-- An item with nothing in it the planner does not write. -/
def Item.Good (P : Int16 → Prop) : Item → Prop
  | .head _ sl => KindFits sl.kind
  | .slot _ op => ∀ src off, op = .fastFrameStoreReg .b8 src off → P off
  | _ => True

/-- What is needed is there, and stays so in front of the item. -/
theorem item_sub {L : Live} (h : Ok P L) {it : Item} (hg : it.Good P) : Ok P (it.step ir L).1 ∧ ∀ D : List Cert, (∀ c ∈ D, c ∈ (it.step ir L).1.avail) → ∀ c ∈ needOf D (it.step ir L).2, c ∈ L.avail := by
  cases it with
  | cut => exact ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h), .nil, .nil, h.cursor, h.fx⟩, fun D hD c hc => by have := hD c hc; cases this⟩
  | done sl => 
    refine ⟨⟨h.wins, h.copies, h.one, h.one', h.cursor, h.fx⟩, fun D hD c hc => hD c ?_⟩
    simp only [Item.step] at hc
    split at hc <;> exact hc
  | door pc e start =>
    refine ⟨⟨fun w hw => h.wins w ?_, fun _ h => (by cases h), ?_, .nil, h.cursor, (by decide : 13 ≤ (13 : UInt8).toNat ∧ (13 : UInt8).toNat ≤ 15)⟩, fun D hD c hc => ?_⟩
    · change w ∈ (if _ then _ else _) at hw
      split at hw
      · exact hw
      · cases hw
    · show List.Pairwise _ (if _ then _ else _)
      split
      · exact h.one
      · exact .nil
    · rcases mem_avail.mp (hD c hc) with ⟨w, hw, e⟩ | ⟨f, hf, -⟩
      · change w ∈ (if _ then _ else _) at hw
        split at hw
        · exact mem_avail.mpr (.inl ⟨w, hw, e⟩)
        · cases hw
      · cases hf
  | slot pc op =>
    have ho := slot_over pc op L
    exact ⟨(slot_rule h ho (D := []) (fun _ h => by cases h) hg).1, fun D hD => (slot_rule h ho hD hg).2.1⟩
  | head blk sl =>
    show Ok P (L.head ir blk sl).1 ∧ ∀ D : List Cert, (∀ c ∈ D, c ∈ (L.head ir blk sl).1.avail) → ∀ c ∈ needOf D (L.head ir blk sl).2, c ∈ L.avail
    unfold Live.head
    have hg : KindFits sl.kind := hg
    cases hk : sl.kind with
    | plain => exact ⟨h, fun _ hD => hD⟩
    | guarded1 g =>
      rw [hk] at hg
      obtain ⟨u0, x0, x1, news, h1, h2, -⟩ := head1_guards h hg sl.startPc.toNat (singletonHead ir sl.startPc.toNat sl.endPc.toNat) (sl.startPc.toNat + 1 == sl.endPc.toNat) (singletonHeadFits ir blk sl g)
      dsimp only
      rw [h1]
      exact ⟨(guards_rule h h2 (D := []) (fun _ h => by cases h) sl.startPc.toNat {}).1, fun D hD => (guards_rule h h2 hD sl.startPc.toNat {}).2.1⟩
    | guarded2 a b =>
      rw [hk] at hg
      obtain ⟨u0, u1, x0, x1, news, h1, h2⟩ := head2_guards h hg.1 hg.2.1 hg.2.2 sl.startPc.toNat
      dsimp only
      rw [h1]
      exact ⟨(guards_rule h h2 (D := []) (fun _ h => by cases h) sl.startPc.toNat {}).1, fun D hD => (guards_rule h h2 hD sl.startPc.toNat {}).2.1⟩

theorem need_sub : ∀ {its : List Item} {L : Live}, (∀ it ∈ its, it.Good P) → Ok P L → Ok P (after ir its L) ∧
    ∀ D : List Cert, (∀ c ∈ D, c ∈ (after ir its L).avail) → ∀ c ∈ need ir its L D, c ∈ L.avail
  | [], _, _, h => ⟨h, fun _ hD => hD⟩
  | it :: r, L, hg, h => by
    obtain ⟨h1, h2⟩ := item_sub (ir := ir) h (hg it List.mem_cons_self)
    obtain ⟨h3, h4⟩ := need_sub (its := r) (fun x hx => hg x (List.mem_cons_of_mem _ hx)) h1
    exact ⟨h3, fun D hD => h2 _ (h4 D hD)⟩

/-- **The blocks**, in the order they are laid out in: each a row of slices, no two over one another. -/
structure Laid (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) : Prop where
  row   : ∀ i, i < n → Row ir (getBlock i).startPc.toNat (getBlock i).endPc.toNat (slicesOf (getBlock i))
  lt    : ∀ i, i < n → (getBlock i).startPc.toNat < (getBlock i).endPc.toNat
  le    : ∀ i, i < n → (getBlock i).endPc.toNat ≤ ir.numSlots
  kinds : ∀ i, i < n → ∀ sl ∈ slicesOf (getBlock i), KindFits sl.kind
  apart : ∀ i j, i < n → j < n → i ≠ j → (getBlock i).endPc.toNat ≤ (getBlock j).startPc.toNat ∨ (getBlock j).endPc.toNat ≤ (getBlock i).startPc.toNat

theorem itemsFrom_add (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hasPro : Nat → Bool := fun _ => false) : ∀ (a b i : Nat),
    itemsFrom ir getBlock edges hasPro (a + b) i = itemsFrom ir getBlock edges hasPro a i ++ itemsFrom ir getBlock edges hasPro b (i + a)
  | 0, b, i => by rw [Nat.zero_add]; rfl
  | a + 1, b, i => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show _ ++ itemsFrom ir getBlock edges hasPro (a + b) (i + 1) = (_ ++ itemsFrom ir getBlock edges hasPro a (i + 1)) ++ _
    rw [itemsFrom_add getBlock edges hasPro a b (i + 1), List.append_assoc, show i + 1 + a = i + (a + 1) by omega]

theorem mem_itemsFrom {getBlock : Nat → MachBlock} {edges : Array WindowEdges.Entry}
    {hasPro : Nat → Bool} {it : Item} : ∀ {k i : Nat}, it ∈ itemsFrom ir getBlock edges hasPro k i →
    ∃ j, i ≤ j ∧ j < i + k ∧ it ∈ blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro
  | 0, _, h => by cases h
  | k + 1, i, h => by
    rcases List.mem_append.mp h with h | h
    · exact ⟨i, Nat.le_refl _, by omega, h⟩
    · obtain ⟨j, h1, h2, h3⟩ := mem_itemsFrom h
      exact ⟨j, by omega, by omega, h3⟩

/-- **What the plan says of the program**, for block `i`. `H` is the plan and `K` the certificates. -/
structure BlockView (ir : PackedIrProg) (P : Int16 → Prop) (edges : Array WindowEdges.Entry) (i : Nat) (blk : MachBlock) (H : Nat → Hint) (K : Nat → List Cert)
    (hasPro : Nat → Bool := fun _ => false) : Prop where
  /-- One with an entry of its own takes no part. -/
  out    : apart edges i = true → (∀ q, blk.startPc.toNat ≤ q → q < blk.endPc.toNat → H q = {} ∧ K q = []) ∧ K blk.endPc.toNat = []
  slices : apart edges i = false → ∀ sl ∈ slicesOf blk, SliceView ir P blk sl H K
  /-- At its label only pointers count, and it clears their registers. -/
  door   : ∃ D : List Cert, (∀ c ∈ K blk.startPc.toNat, c ∈ D) ∧ (H blk.startPc.toNat).incoming = maskOf D ∧
    ∀ c ∈ D, ∃ x b m s w, c = .win x b m s w ∧ 7 ≤ x.toNat ∧ x.toNat ≤ 12
  /-- None where a callee returns to. -/
  back   : returnsTo ir blk.startPc.toNat = true → K blk.startPc.toNat = []
  /-- Nothing comes in front of the first block. -/
  front  : i = 0 → (H blk.startPc.toNat).incoming = 0
  /-- Nothing falls into a block with a prologue in front of it. -/
  pro0   : hasPro blk.startPc.toNat = true → (H blk.startPc.toNat).incoming = 0

theorem tellAt_incoming {k : Nat} {h : Hint} : ∀ {its : List Item}, (∀ it ∈ its, ∀ e f p, it ≠ .door k e f p) → ∀ (L : Live) (D : List Cert), (tellAt ir k its L D h).incoming = h.incoming
  | [], _, _, _ => rfl
  | it :: r, hn, L, D => by
    show (tellOf _ k (tellAt ir k r _ D h) _).incoming = _
    rw [← tellAt_incoming (h := h) (fun x hx => hn x (List.mem_cons_of_mem _ hx)) (it.step ir L).1 D]
    cases hm : (it.step ir L).2 with
    | none => rfl
    | some m =>
      show (if _ then _ else _ : Hint).incoming = _
      split
      · rename_i hc
        have hp := step_pc hm
        rw [hc.1] at hp
        cases it with
        | cut => cases hp
        | door pc e f p => exact absurd (by rw [Option.some.inj hp]) (hn _ List.mem_cons_self e f p)
        | done sl =>
          simp only [Item.step] at hm
          split at hm <;> cases hm; rfl
        | slot pc op =>
          have ho := slot_over pc op L
          change (L.slot pc op).2 = _ at hm
          generalize L.slot pc op = r at ho hm
          cases ho <;> cases hm <;> rfl
        | head blk sl =>
          simp only [Item.step, Live.head] at hm
          cases hk : sl.kind with
          | plain => rw [hk] at hm; cases hm
          | guarded1 g => rw [hk] at hm; cases hm; unfold Live.head1; split <;> rfl
          | guarded2 a b =>
            rw [hk] at hm; cases hm; unfold Live.head2; repeat' split
            all_goals rfl
      · rfl

/-- **The vector plan of a program**, whatever the order of its blocks. -/
theorem plan_view {n : Nat} {getBlock : Nat → MachBlock} {edges : Array WindowEdges.Entry}
    {hasPro : Nat → Bool} (Y : Laid ir n getBlock)
    (hP : ∀ q src off, q < ir.numSlots → ir.getSlot q = .fastFrameStoreReg .b8 src off → P off) {i : Nat} (hi : i < n) :
    BlockView ir P edges i (getBlock i) (hint (plan ir n getBlock edges hasPro)) (certs ir n getBlock edges · hasPro) hasPro := by
  -- the items of a block speak of its slots
  have here : ∀ {j}, j < n → ∀ {it}, it ∈ blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro → ∀ {q}, (it.pc? = some q ∨ it.at? = some q) →
      (getBlock j).startPc.toNat ≤ q ∧ q < (getBlock j).endPc.toNat := fun {j} hj {it} hit {q} hq => by
    unfold blockItems at hit
    split at hit
    · rw [List.mem_singleton.mp hit] at hq; exact hq.elim (fun h => nomatch h) fun h => nomatch h
    · rcases List.mem_cons.mp hit with rfl | hit
      · have := Y.lt j hj
        have : (getBlock j).startPc.toNat = q := hq.elim Option.some.inj Option.some.inj
        omega
      · exact row_items (Y.row j hj) hit hq
  have good : ∀ {k j}, j + k ≤ n → ∀ it ∈ itemsFrom ir getBlock edges hasPro k j, it.Good P := fun {k j} hk it hit => by
    obtain ⟨m, h1, h2, h3⟩ := mem_itemsFrom hit
    have hm : m < n := by omega
    have hle := Y.le m hm
    unfold blockItems at h3
    split at h3
    · rw [List.mem_singleton.mp h3]; trivial
    · rcases List.mem_cons.mp h3 with rfl | h3
      · trivial
      · obtain ⟨sl, h4, h5⟩ := List.mem_flatMap.mp h3
        rcases List.mem_cons.mp h5 with rfl | h6
        · exact Y.kinds m hm sl h4
        · rcases List.mem_append.mp h6 with h6 | h6
          · obtain ⟨q, rfl, -, -⟩ := mem_slots h6
            exact fun src off e => hP q src off (by have := row_items (Y.row m hm) h3 (.inl rfl); omega) e
          · rw [List.mem_singleton.mp h6]; trivial
  -- the program around block `j`
  let Lj := fun j => after ir (itemsFrom ir getBlock edges hasPro j 0) {}
  let Dj := fun j => need ir (itemsFrom ir getBlock edges hasPro (n - j) j) (Lj j) []
  have okL : ∀ j, j ≤ n → Ok P (Lj j) := fun j hj => (need_sub (good (by omega)) ok_init).1
  have subD : ∀ j, j ≤ n → ∀ c ∈ Dj j, c ∈ (Lj j).avail := fun j hj => (need_sub (good (by omega)) (okL j hj)).2 [] fun _ h => by cases h
  have cut : ∀ j, j < n → itemsFrom ir getBlock edges hasPro n 0 = itemsFrom ir getBlock edges hasPro j 0 ++ (blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro ++ itemsFrom ir getBlock edges hasPro (n - (j + 1)) (j + 1)) := fun j hj => by
    have := itemsFrom_add (ir := ir) getBlock edges hasPro j ((n - (j + 1)) + 1) 0
    rw [show j + (n - (j + 1) + 1) = n by omega, Nat.zero_add] at this
    exact this
  have nextL : ∀ j, j < n → after ir (blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro) (Lj j) = Lj (j + 1) := fun j hj => by
    show _ = after ir (itemsFrom ir getBlock edges hasPro (j + 1) 0) {}
    rw [itemsFrom_add getBlock edges hasPro j 1 0, after_append, Nat.zero_add]
    show _ = after ir (blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro ++ []) _
    rw [List.append_nil]
  have stepD : ∀ j, j < n → Dj j = need ir (blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro) (Lj j) (Dj (j + 1)) := fun j hj => by
    show need ir (itemsFrom ir getBlock edges hasPro (n - j) j) (Lj j) [] = _
    rw [show n - j = (n - (j + 1)) + 1 by omega]
    show need ir (_ ++ itemsFrom ir getBlock edges hasPro (n - (j + 1)) (j + 1)) (Lj j) [] = _
    rw [need_append, nextL j hj]
  have other : ∀ {a b q : Nat}, a < n → b < n → a ≠ b → (getBlock a).startPc.toNat ≤ q → q < (getBlock a).endPc.toNat → (getBlock b).startPc.toNat ≤ q → ¬ q < (getBlock b).endPc.toNat :=
    fun ha hb hne h1 h2 h3 h4 => by have := Y.apart _ _ ha hb hne; omega
  have before : ∀ {j q}, j < n → (getBlock j).startPc.toNat ≤ q → q < (getBlock j).endPc.toNat → ∀ it ∈ itemsFrom ir getBlock edges hasPro j 0, ¬ (it.pc? = some q ∨ it.at? = some q) := fun {j q} hj h1 h2 it hit h => by
    obtain ⟨m, -, h3, h4⟩ := mem_itemsFrom hit
    have := here (by omega) h4 h
    exact other hj (by omega) (by omega) h1 h2 this.1 this.2
  have behind : ∀ {j q}, j < n → (getBlock j).startPc.toNat ≤ q → q < (getBlock j).endPc.toNat → ∀ it ∈ itemsFrom ir getBlock edges hasPro (n - (j + 1)) (j + 1), ¬ (it.pc? = some q ∨ it.at? = some q) := fun {j q} hj h1 h2 it hit h => by
    obtain ⟨m, h5, h3, h4⟩ := mem_itemsFrom hit
    have := here (by omega) h4 h
    exact other hj (by omega) (by omega) h1 h2 this.1 this.2
  -- the plan and the certificates at the slots of a block
  have atH : ∀ {j q}, j < n → (getBlock j).startPc.toNat ≤ q → q < (getBlock j).endPc.toNat →
      hint (plan ir n getBlock edges hasPro) q = tellAt ir q (blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro) (Lj j) (Dj (j + 1)) {} := fun {j q} hj h1 h2 => by
    rw [(plan_hint n getBlock edges hasPro).1 q (by have := Y.le j hj; omega), cut j hj, tellAt_append, tellAt_none fun it hi h => before hj h1 h2 it hi (.inl h), tellAt_append,
      tellAt_none (its := itemsFrom ir getBlock edges hasPro (n - (j + 1)) (j + 1)) fun it hi h => behind hj h1 h2 it hi (.inl h), nextL j hj]
  have atK : ∀ {j q}, j < n → (getBlock j).startPc.toNat ≤ q → q < (getBlock j).endPc.toNat →
      certs ir n getBlock edges q hasPro = certsOf ir q (blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro) (Lj j) (Dj (j + 1)) := fun {j q} hj h1 h2 => by
    unfold certs
    rw [cut j hj, certsOf_right _ fun it hi h => before hj h1 h2 it hi (.inr h), certsOf_left _ fun it hi h => behind hj h1 h2 it hi (.inr h), nextL j hj]
  -- a block nothing falls into asks for nothing
  have noFall : ∀ j, j < n → ¬ apart edges j = true → (Lj j).falls ir (endBefore getBlock j) (getBlock j).startPc hasPro = false → Dj j = [] := fun j hj ha hf => by
    have hb : blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro = .door (getBlock j).startPc.toNat (endBefore getBlock j) (getBlock j).startPc (hasPro (getBlock j).startPc.toNat) :: (slicesOf (getBlock j)).flatMap (sliceItems ir (getBlock j)) := by
      unfold blockItems; rw [ite_eq_right ha]
    refine List.eq_nil_iff_forall_not_mem.mpr fun c hc' => ?_
    rw [stepD j hj, hb] at hc'
    have G := good (k := n - j) (j := j) (by omega)
    rw [show n - j = (n - (j + 1)) + 1 by omega] at G
    have G1 : ∀ it ∈ (slicesOf (getBlock j)).flatMap (sliceItems ir (getBlock j)), it.Good P := fun it hit => G it (List.mem_append_left _ (by
      unfold blockItems; rw [ite_eq_right ha]; exact List.mem_cons_of_mem _ hit))
    obtain ⟨o1, -⟩ := item_sub (ir := ir) (okL j (by omega)) (it := .door (getBlock j).startPc.toNat (endBefore getBlock j) (getBlock j).startPc (hasPro (getBlock j).startPc.toNat)) trivial
    have s := (need_sub (ir := ir) G1 o1).2 (Dj (j + 1)) (by
      have := subD (j + 1) (by omega)
      rw [← nextL j hj, hb] at this; exact this) c hc'
    rcases mem_avail.mp s with ⟨w, hw, -⟩ | ⟨f, hx, -⟩
    · change w ∈ (if (Lj j).falls ir (endBefore getBlock j) (getBlock j).startPc (fun _ => hasPro (getBlock j).startPc.toNat) then _ else _) at hw
      have hf' : (Lj j).falls ir (endBefore getBlock j) (getBlock j).startPc (fun _ => hasPro (getBlock j).startPc.toNat) = false := hf
      rw [hf'] at hw; cases hw
    · cases hx
  -- behind a block, what is needed there
  have atEnd : ∀ c ∈ certs ir n getBlock edges (getBlock i).endPc.toNat hasPro, c ∈ Dj (i + 1) := fun c hc => by
    have hlti := Y.lt i hi
    by_cases hj : ∃ j, j < n ∧ (getBlock j).startPc.toNat = (getBlock i).endPc.toNat
    · obtain ⟨j, hj, e⟩ := hj
      have hltj := Y.lt j hj
      rw [← e, atK hj (Nat.le_refl _) hltj] at hc
      by_cases ha : apart edges j = true
      · unfold blockItems at hc
        rw [ite_eq_left ha] at hc
        rw [certsOf_none (by intro it hi h; rw [List.mem_singleton.mp hi] at h; cases h)] at hc; cases hc
      · have hb : blockItems ir edges j (getBlock j) (endBefore getBlock j) hasPro = .door (getBlock j).startPc.toNat (endBefore getBlock j) (getBlock j).startPc (hasPro (getBlock j).startPc.toNat) :: (slicesOf (getBlock j)).flatMap (sliceItems ir (getBlock j)) := by
          unfold blockItems; rw [ite_eq_right ha]
        have hc' : c ∈ Dj j := by
          rw [stepD j hj]
          rw [hb, certsOf_here rfl] at hc; rw [hb]; exact hc
        cases hf : (Lj j).falls ir (endBefore getBlock j) (getBlock j).startPc hasPro with
        | true =>
          have hf : (endBefore getBlock j == (getBlock j).startPc) = true := by
            unfold Live.falls at hf; simp only [Bool.and_eq_true] at hf; exact hf.2.1
          cases j with
          | zero =>
            have := congrArg UInt32.toNat (beq_iff_eq.mp hf)
            change 4294967295 = _ at this
            have := (getBlock 0).endPc.toNat_lt
            omega
          | succ m =>
            have he : (getBlock m).endPc.toNat = (getBlock i).endPc.toNat := (congrArg UInt32.toNat (beq_iff_eq.mp hf)).trans e
            have hltm := Y.lt m (by omega)
            by_cases hm : m = i
            · subst hm; exact hc'
            · have := Y.apart m i (by omega) hi hm; omega
        | false =>
          exact (List.not_mem_nil ((noFall j hj ha hf) ▸ hc')).elim
    · unfold certs at hc
      rw [certsOf_none fun it hit h => by
        obtain ⟨m, -, h1, h2⟩ := mem_itemsFrom hit
        have h3 := here (by omega) h2 (.inr h)
        by_cases hm : m = i
        · subst hm; omega
        · have := Y.apart m i (by omega) hi hm
          exact hj ⟨m, by omega, by omega⟩] at hc
      cases hc
  have hlti := Y.lt i hi
  by_cases ha : apart edges i = true
  · have hb : blockItems ir edges i (getBlock i) (endBefore getBlock i) hasPro = [.cut] := by unfold blockItems; rw [ite_eq_left ha]
    have h0 : ∀ q, (getBlock i).startPc.toNat ≤ q → q < (getBlock i).endPc.toNat → hint (plan ir n getBlock edges hasPro) q = {} ∧ certs ir n getBlock edges q hasPro = [] := fun q h1 h2 => by
      rw [atH hi h1 h2, atK hi h1 h2, hb]; exact ⟨rfl, rfl⟩
    refine ⟨fun _ => ⟨h0, ?_⟩, fun h => (by rw [ha] at h; cases h), ⟨[], fun c hc => ?_, ?_, fun _ h => by cases h⟩, fun _ => (h0 _ (Nat.le_refl _) hlti).2, fun _ => ?_, fun _ => ?_⟩
    · refine List.eq_nil_iff_forall_not_mem.mpr fun c hc => ?_
      have := subD (i + 1) (by omega) c (atEnd c hc)
      rw [← nextL i hi, hb] at this; cases this
    · rw [(h0 _ (Nat.le_refl _) hlti).2] at hc; exact hc
    · rw [(h0 _ (Nat.le_refl _) hlti).1]; rfl
    · rw [(h0 _ (Nat.le_refl _) hlti).1]
    · rw [(h0 _ (Nat.le_refl _) hlti).1]
  · have hb : blockItems ir edges i (getBlock i) (endBefore getBlock i) hasPro = .door (getBlock i).startPc.toNat (endBefore getBlock i) (getBlock i).startPc (hasPro (getBlock i).startPc.toNat) :: (slicesOf (getBlock i)).flatMap (sliceItems ir (getBlock i)) := by
      unfold blockItems; rw [ite_eq_right ha]
    obtain ⟨o1, -⟩ := item_sub (ir := ir) (okL i (by omega)) (it := .door (getBlock i).startPc.toNat (endBefore getBlock i) (getBlock i).startPc (hasPro (getBlock i).startPc.toNat)) trivial
    have R := Y.row i hi
    have noDoor : ∀ it ∈ (slicesOf (getBlock i)).flatMap (sliceItems ir (getBlock i)), ∀ x f p, it ≠ .door (getBlock i).startPc.toNat x f p := fun it hit x f p e => by
      obtain ⟨sl, -, h5⟩ := List.mem_flatMap.mp hit
      rcases List.mem_cons.mp h5 with h6 | h6
      · rw [e] at h6; cases h6
      · rcases List.mem_append.mp h6 with h6 | h6
        · obtain ⟨q, h7, -, -⟩ := mem_slots h6; rw [e] at h7; cases h7
        · rw [e] at h6; cases List.mem_singleton.mp h6
    obtain ⟨s1, s2, s3⟩ := slices_view (H := hint (plan ir n getBlock edges hasPro)) (K := fun q => certs ir n getBlock edges q hasPro) (P := P) (blk := getBlock i) R (fun q s o hq => hP q s o (by have := Y.le i hi; omega)) (Y.kinds i hi) o1
      (D := Dj (i + 1)) (by
        have := subD (i + 1) (by omega)
        rw [← nextL i hi, hb] at this; exact this)
      (fun q h1 h2 => by
        rw [atH hi h1.le h2, atK hi h1.le h2, hb]
        refine ⟨?_, ?_⟩
        · show Same (tellOf _ q _ (some (.door _))) _
          show Same (if _ then _ else _) _
          split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · by_cases e : (getBlock i).startPc.toNat = q
          · rw [certsOf_here (it := .door (getBlock i).startPc.toNat _ _ _) (congrArg some e)]
            show need ir _ _ _ = _
            obtain ⟨sl, l', el, e1⟩ := R.first hlti
            rw [el, List.flatMap_cons]
            exact (certsOf_here (it := .head (getBlock i) sl) (congrArg some (e1.trans e)) _ _ _).symm
          · exact certsOf_skip (it := .door (getBlock i).startPc.toNat _ _ _) (fun h => e (Option.some.inj h)) _ _ _) atEnd
    have hinc : (hint (plan ir n getBlock edges hasPro) (getBlock i).startPc.toNat).incoming =
        maskOf (need ir ((slicesOf (getBlock i)).flatMap (sliceItems ir (getBlock i))) ((Lj i).door ((Lj i).falls ir (endBefore getBlock i) (getBlock i).startPc hasPro)) (Dj (i + 1))) := by
      rw [atH hi (Nat.le_refl _) hlti, hb]
      show (if _ then _ else _ : Hint).incoming = _
      split
      · rfl
      · rename_i h
        rw [tellAt_incoming noDoor]
        have hfEq : (Lj i).falls ir (endBefore getBlock i) (getBlock i).startPc (fun _ => hasPro (getBlock i).startPc.toNat) =
            (Lj i).falls ir (endBefore getBlock i) (getBlock i).startPc hasPro := rfl
        have : need ir ((slicesOf (getBlock i)).flatMap (sliceItems ir (getBlock i))) ((Lj i).door ((Lj i).falls ir (endBefore getBlock i) (getBlock i).startPc hasPro)) (Dj (i + 1)) = [] := by
          generalize hd : need ir _ ((Lj i).door ((Lj i).falls ir (endBefore getBlock i) (getBlock i).startPc hasPro)) _ = D
          cases D with
          | nil => rfl
          | cons c l => exact absurd ⟨rfl, by show ((need ir _ ((Lj i).door _) _).isEmpty && _) = false; rw [hfEq, hd]; rfl⟩ h
        rw [this]; rfl
    refine ⟨fun h => absurd h ha, fun _ => s3, ⟨_, s2, hinc, fun c hc => ?_⟩, fun hr => ?_, fun h0 => ?_, fun hp => ?_⟩
    · rcases mem_avail.mp (s1 c hc) with ⟨w, hw, rfl⟩ | ⟨f, hf, -⟩
      · exact ⟨_, _, _, _, _, rfl, o1.wins w hw⟩
      · cases hf
    · have hf : (Lj i).falls ir (endBefore getBlock i) (getBlock i).startPc hasPro = false := by
        unfold Live.falls; rw [hr, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_false]
      refine List.eq_nil_iff_forall_not_mem.mpr fun c hc => ?_
      have := s2 c hc
      have e := noFall i hi ha hf
      rw [stepD i hi, hb] at e
      have this : c ∈ ([] : List Cert) := by rw [← e]; exact this
      cases this
    · subst h0
      rw [hinc]
      have e := noFall 0 hi ha rfl
      rw [stepD 0 hi, hb] at e
      exact (congrArg maskOf e : _)
    · rw [hinc]
      have hf : (Lj i).falls ir (endBefore getBlock i) (getBlock i).startPc hasPro = false := by
        unfold Live.falls; rw [hp, Bool.not_true, Bool.and_false, Bool.and_false, Bool.and_false]
      have e := noFall i hi ha hf
      rw [stepD i hi, hb] at e
      exact (congrArg maskOf e : _)

#trjitt_verify_axioms plan_hint
#trjitt_verify_axioms slot_rule
#trjitt_verify_axioms guards_rule
#trjitt_verify_axioms head1_guards
#trjitt_verify_axioms head2_guards
#trjitt_verify_axioms slots_view
#trjitt_verify_axioms slice_view
#trjitt_verify_axioms plan_view

/-- Behind the last slot nothing is needed. -/
theorem certs_out {n : Nat} {getBlock : Nat → MachBlock} {edges : Array WindowEdges.Entry}
    {hasPro : Nat → Bool} (Y : Laid ir n getBlock) {k : Nat} (hk : ir.numSlots ≤ k) :
    certs ir n getBlock edges k hasPro = [] := by
  unfold certs
  refine certsOf_none (fun it hit h => ?_) _ _
  obtain ⟨m, -, h1, h2⟩ := mem_itemsFrom hit
  have hm : m < n := by omega
  have hle := Y.le m hm
  have hlt := Y.lt m hm
  unfold blockItems at h2
  split at h2
  · rw [List.mem_singleton.mp h2] at h; cases h
  · rcases List.mem_cons.mp h2 with rfl | h2
    · have : (getBlock m).startPc.toNat = k := Option.some.inj h
      omega
    · have := (row_items (Y.row m hm) h2 (.inr h)).2; omega


end Trjitt.Backend.X64Xmm
