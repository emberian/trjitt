-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindSound
import Trjitt.Decompile.KindDirect

/-!
# Making a graph that needs no check

`weave` follows the program from what is known at a place and writes the tree as it goes. What to do at each instruction somebody else says (`Advice`): which
operation the graph should have, which sides of a branch to follow, what to ask, where to stop. Nobody trusts the advice. Where it does not fit, the tree
ends in a miss there, and only there.

`Woven`: a tree with the state it was made from, and the fact that it follows the program. The fact is a proof: it costs nothing when the program runs.
`knit` joins such trees to a graph: where a tree arrives at a node, the node must ask for no more than is known (`entails`), else that way is a miss.
`knit_follows`: **every graph made like this follows the program**, so `Follows.sound` holds for it. No graph is refused, and nobody walks along it a second time.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- A tree whose jumps still have the state they arrive with. -/
inductive BTree where
  | op (o : GOp) (k : BTree)
  | br (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : BTree)
  | edge (σ : KSt)
  | done (r0 units : Vl)
  | call (h : UInt32) (regs : Array Vl) (units : Vl) (σ : KSt)
  | miss
  deriving Inhabited

/-- Advice for one instruction. -/
inductive Advice where
  /-- The instruction, with these operations in the graph. -/
  | ops (os : List GOp)
  /-- A call that moves or compares bytes, done by the graph. -/
  | bytes (ps : List Piece) (last : List GOp)
  /-- The program's branch: which sides to follow. -/
  | branch (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : Bool)
  /-- A question the program does not ask. -/
  | ask (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : Bool)
  /-- A word that the program does not load. -/
  | peek (w : MemWidth) (a : Vl)
  /-- A word that the program has stored before. -/
  | pay (w : MemWidth) (a x : Vl)
  /-- Here another tree begins. `visit`: a name for this place on the way. -/
  | edge (visit : Nat)
  | done (r0 units : Vl)
  | cut (vs : List Vl) (units : Vl)
  | call (h : UInt32) (regs : Array Vl) (units : Vl) (visit : Nat)
  /-- Look at what would come from another state; the tree is a miss. -/
  | pretend (τ : KSt)
  | stop
  deriving Inhabited

/-- What `callOk` asks, but for the node behind the call. -/
def callFits (P : VerifiedProgram) (C : CallSpec) (σ : KSt) (h : UInt32) (regs : Array Vl) (u : Vl) : Bool :=
  decide (σ.pc < P.numSlots) && decide (P.insns[σ.pc]! = some (.callSyscall h)) && regs.size == 5 &&
    (List.range 5).all (fun i => decide (C.args h ≤ i) || σ.regs.getD (i + 1) none == some (regs.getD i (.k 0))) && some u == σ.units.map (·.plus (0 - 1)) && σ.readable (C.reads h)

def BTree.wrap (os : List GOp) (t : BTree) : BTree := os.foldr .op t

section
variable (P : VerifiedProgram) (L : Lims) (C : CallSpec) {α β : Type} (adv : KSt → β → α → Advice × (β × β) × α)

/-- **Follow the program** from `σ` and write the tree. What the adviser remembers: `β` along a way (where it parts: for the side where the condition holds, and
for the other), `α` all the time. -/
def weave : Nat → KSt → β → α → BTree × α
  | 0, _, _, g => (.miss, g)
  | n + 1, σ, b, g =>
    match adv σ b g with
    | (.ops os, b, g) =>
      match kstep P L σ (wrap os .miss) with
      | some (.one τ .miss) => let r := weave n τ b.1 g; (.wrap os r.1, r.2)
      | _ => (.miss, g)
    | (.bytes ps last, b, g) =>
      match direct P L C σ ps last with
      | some (τ, os) => if charge ≤ n + 1 then let r := weave (n + 1 - charge) τ b.1 g; (.wrap os r.1, r.2) else (.miss, g)
      | none => (.miss, g)
    | (.branch w32 c x z y m, b, g) =>
      match kstep P L σ (.br w32 c x z .miss .miss) with
      | some (.two σ₁ .miss σ₂ .miss) =>
        let r := if y then weave n σ₁ b.1 g else (.miss, g)
        let s := if m then weave n σ₂ b.2 r.2 else (.miss, r.2)
        (.br w32 c x z r.1 s.1, s.2)
      | _ => (.miss, g)
    | (.ask w32 c x z y m, b, g) =>
      if x.ok σ.n ∧ z.ok σ.n then
        let r := if y then weave n (σ.side w32 c x z true) b.1 g else (.miss, g)
        let s := if m then weave n (σ.side w32 c x z false) b.2 r.2 else (.miss, r.2)
        (.br w32 c x z r.1 s.1, s.2)
      else (.miss, g)
    | (.peek w a, b, g) => if a.ok σ.n && σ.fresh a w.bytes.toNat then let r := weave n (σ.peek w a) b.1 g; (.op (.load w a) r.1, r.2) else (.miss, g)
    | (.pay w a x, b, g) => if σ.owes L w a x then let r := weave n (σ.pay w a) b.1 g; (.op (.store w a x) r.1, r.2) else (.miss, g)
    | (.edge v, _, g) => (.edge { σ with visit := v }, g)
    | (.done r u, _, g) => (if cutExitOk L σ then match kstep P L σ (.done r u) with | some .halt => .done r u | _ => .miss else .miss, g)
    | (.cut vs u, _, g) =>
      (match L.cut with
       | some c => if cutVals L σ c == some vs && σ.units == some u then .wrap (cutStores c.hoBase vs) (.done (.k 0) u) else .miss
       | none => .miss, g)
    | (.call h regs u v, _, g) => (if callFits P C σ h regs u then .call h regs u { σ.after C h with visit := v } else .miss, g)
    | (.pretend τ, b, g) => (.miss, (weave n τ b.1 g).2)
    | (.stop, _, g) => (.miss, g)
termination_by n => n
decreasing_by all_goals simp_wf; try (simp only [charge]; omega)

end

/-- The jump of a way that arrives with `σ` at the node that `tgt` names, or a miss. -/
def arrive (A : Array KSt) (tgt : KSt → Nat × Array Vl) (σ : KSt) : Option (Nat × Array Vl) :=
  let q := tgt σ
  match A[q.1]? with
  | some τ => if entails σ τ q.2 then some q else none
  | none => none

/-- With the nodes known, the tree of the graph. -/
def BTree.link (A : Array KSt) (tgt : KSt → Nat × Array Vl) : BTree → GTree
  | .op o k => .op o (k.link A tgt)
  | .br w32 c a b y n => .br w32 c a b (y.link A tgt) (n.link A tgt)
  | .edge σ => match arrive A tgt σ with | some (j, args) => .jump j args | none => .miss
  | .done r u => .done r u
  | .call h regs u σ => match arrive A tgt σ with | some (j, args) => .call h regs u j args | none => .miss
  | .miss => .miss

section
variable {P : VerifiedProgram} {L : Lims} {C : CallSpec} {α β : Type} {adv : KSt → β → α → Advice × (β × β) × α}

theorem link_wrap (A : Array KSt) (tgt : KSt → Nat × Array Vl) (t : BTree) : ∀ os, (BTree.wrap os t).link A tgt = wrap os (t.link A tgt)
  | [] => rfl
  | o :: l => congrArg (GTree.op o) (link_wrap A tgt t l)

theorem arrive_ok {A : Array KSt} {tgt : KSt → Nat × Array Vl} {σ : KSt} {j : Nat} {args : Array Vl} (h : arrive A tgt σ = some (j, args)) :
    ∃ τ, A[j]? = some τ ∧ entails σ τ args = true := by
  unfold arrive at h
  dsimp only at h
  split at h
  · rename_i τ hτ
    split at h
    · rename_i he; simp only [Option.some.injEq] at h; rw [h] at hτ he; exact ⟨τ, hτ, he⟩
    · cases h
  · cases h

theorem branch_two {σ σ₁ σ₂ : KSt} {w32 : Bool} {c : JmpCond} {a b : Vl} {t₁ t₂ : GTree} (h : kstep P L σ (.br w32 c a b .miss .miss) = some (.two σ₁ t₁ σ₂ t₂)) (y n : GTree) :
    kstep P L σ (.br w32 c a b y n) = some (.two σ₁ y σ₂ n) := by
  have br : ∀ {w : Bool} {c' : JmpCond} {x z : Option Vl} {taken nx : Nat}, kstep.branch σ w c' x z taken nx (.br w32 c a b .miss .miss) = some (.two σ₁ t₁ σ₂ t₂) →
      kstep.branch σ w c' x z taken nx (.br w32 c a b y n) = some (.two σ₁ y σ₂ n) := by
    intro w c' x z taken nx h
    unfold kstep.branch at h ⊢
    split at h
    · cases h
    · dsimp only at h ⊢
      split at h
      · rename_i hc; cases h; rw [ite_eq_left hc]
      · cases h
    · cases h
  unfold kstep at h ⊢
  by_cases hlt : σ.pc ≥ P.numSlots
  · rw [ite_eq_left hlt] at h; cases h
  rw [ite_eq_right hlt] at h
  simp only [ite_eq_right hlt]
  cases hi : P.insns[σ.pc]! with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    dsimp only at h ⊢
    cases i with
    | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg => exact br h
    | _ =>
      exfalso
      dsimp only at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h)

/-- **What `weave` writes follows the program**, whatever the advice was and whatever the nodes are. -/
theorem weave_tracks (A : Array KSt) (tgt : KSt → Nat × Array Vl) : ∀ (n : Nat) (σ : KSt) (b : β) (g : α), Tracks P L C A n σ ((weave P L C adv n σ b g).1.link A tgt)
  | 0, _, _, _ => by unfold weave; exact .miss
  | n + 1, σ, b, g => by
    have side : ∀ (y : Bool) (τ : KSt) (b : β) (g : α), Tracks P L C A n τ ((if y then weave P L C adv n τ b g else (.miss, g)).1.link A tgt) := by
      intro y τ b g
      cases y
      · exact .miss
      · exact weave_tracks A tgt n τ b g
    unfold weave
    split
    · split
      · rename_i hs
        dsimp only
        rw [link_wrap]
        exact .ops hs (weave_tracks A tgt n _ _ _)
      · exact .miss
    · split
      · rename_i τ os hs
        split
        · rename_i hn
          dsimp only
          rw [link_wrap]
          have key : ∀ t, Tracks P L C A (n + 1 - charge) τ t → Tracks P L C A (n + 1) σ (wrap os t) := fun t h => by
            have := Tracks.bytes hs h
            rwa [Nat.sub_add_cancel hn] at this
          exact key _ (weave_tracks A tgt (n + 1 - charge) τ _ _)
        · exact .miss
      · exact .miss
    · split
      · rename_i hs
        exact .two (branch_two hs _ _) (side _ _ _ _) (side _ _ _ _)
      · exact .miss
    · split
      · rename_i ha
        exact .ask ha.1 ha.2 (side _ _ _ _) (side _ _ _ _)
      · exact .miss
    · split
      · rename_i ha
        rw [Bool.and_eq_true] at ha
        exact .peek ha.1 ha.2 (weave_tracks A tgt n _ _ _)
      · exact .miss
    · split
      · rename_i ha
        exact .pay ha (weave_tracks A tgt n _ _ _)
      · exact .miss
    · simp only [BTree.link]
      split
      · rename_i ha; obtain ⟨τ, h1, h2⟩ := arrive_ok ha; exact .jump h1 h2
      · exact .miss
    · dsimp only
      split
      · rename_i hcut
        split
        · rename_i hs; exact .halt hs hcut
        · exact .miss
      · exact .miss
    · dsimp only
      split
      · rename_i c hc
        split
        · rename_i h
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
          rw [link_wrap]
          exact .cut hc h.1 h.2
        · exact .miss
      · exact .miss
    · dsimp only
      split
      · rename_i hf
        simp only [BTree.link]
        split
        · rename_i ha
          obtain ⟨τ, h1, h2⟩ := arrive_ok ha
          refine .call ?_
          unfold callFits at hf
          unfold callOk
          dsimp only
          rw [h1]
          dsimp only
          rw [Bool.and_eq_true]
          exact ⟨hf, h2⟩
        · exact .miss
      · exact .miss
    · exact .miss
    · exact .miss
termination_by n => n
decreasing_by all_goals simp_wf; try (simp only [charge]; omega)

/-- **A tree with where it came from.** It follows the program, whatever graph it will be a part of. -/
structure Woven (P : VerifiedProgram) (L : Lims) (C : CallSpec) (n : Nat) where
  σ : KSt
  tree : BTree
  tracks : ∀ A tgt, Tracks P L C A n σ (tree.link A tgt)

/-- A tree from `σ`, and what the adviser remembers. -/
def Woven.make (P : VerifiedProgram) (L : Lims) (C : CallSpec) (adv : KSt → β → α → Advice × (β × β) × α) (n : Nat) (σ : KSt) (b : β) (g : α) : Woven P L C n × α :=
  let r := weave P L C adv n σ b g
  (⟨σ, r.1, fun A tgt => weave_tracks A tgt n σ b g⟩, r.2)

/-- The program's start is an edge like any other. -/
def Woven.start (P : VerifiedProgram) (L : Lims) (C : CallSpec) (n : Nat) : Woven P L C n :=
  ⟨startSt P L, .edge (startSt P L), fun A tgt => by
    simp only [BTree.link]
    split
    · rename_i ha; obtain ⟨τ, h1, h2⟩ := arrive_ok ha; exact .jump h1 h2
    · exact .miss⟩

instance {n : Nat} : Inhabited (Woven P L C n) := ⟨.start P L C n⟩

/-- A state that a node may have; a node that has none is where the program starts, and a miss. -/
def KSt.fit (L : Lims) (τ : KSt) : Bool := τ.wf L && τ.units.isSome

def Woven.state {n : Nat} (w : Woven P L C n) : KSt := if w.σ.fit L then w.σ else startSt P L
def Woven.node {n : Nat} (w : Woven P L C n) (A : Array KSt) (tgt : KSt → Nat × Array Vl) : GTree := if w.σ.fit L then w.tree.link A tgt else .miss

/-- **The graph** of some trees. Node 0 is the program's start, node `j + 1` the tree `j`; `tgt` names nodes like this. -/
def knit {n : Nat} (ws : Array (Woven P L C n)) (tgt : KSt → Nat × Array Vl) : Graph × Array KSt :=
  let ws := #[Woven.start P L C n] ++ ws
  let A := ws.map (·.state)
  (⟨ws.map (·.node A tgt)⟩, A)

theorem start_fit (P : VerifiedProgram) (L : Lims) : (startSt P L).fit L = true := by
  unfold startSt
  split
  · rename_i E _
    have bare : ∀ (l : List (UInt64 × MemWidth × UInt64)) (z : List (Nat × Nat)), ({ E.bare with cells := l.map fun w => ⟨.k w.1, w.2.1, .k w.2.2⟩, zero := z } : KSt).fit L = true := by
      intro l z
      simp only [KSt.fit, KSt.wf, Midway.bare, List.all_nil, Bool.and_true, Bool.true_and, Option.isSome_some, Bool.and_eq_true, List.all_map]
      refine ⟨⟨⟨by simp [E.reg_ok], E.kframes_ok⟩, decide_eq_true (by unfold Midway.n; omega)⟩, List.all_eq_true.mpr fun w _ => rfl⟩
    unfold Midway.state
    dsimp only
    split
    · exact bare E.words _
    · exact bare [] _
  · simp [KSt.fit, KSt.wf, startRegs, optOk, Vl.ok]

theorem start_entails (P : VerifiedProgram) (L : Lims) : entails (startSt P L) (startSt P L) (startArgs L) = true := by
  unfold startSt startArgs
  split
  · rename_i E _
    have hok : E.argsOf.all (·.ok E.n) = true := by
      rw [Array.all_eq_true]
      intro i hi
      simp only [Midway.argsOf, Array.getElem_ofFn, Vl.ok, decide_eq_true_eq]
      simp only [Midway.argsOf, Array.size_ofFn] at hi
      exact hi
    have hu : entReg E.argsOf (some (.v 11 0)) (some (.v 11 0)) = true := by
      simp [entReg, Vl.sub, E.argsOf_getD (r := 11) (by unfold Midway.n; omega), Vl.plus]
    have bare : ∀ (l : List Cell) (z : List (Nat × Nat)), (l.all fun c => KSt.find { E.bare with cells := l } (c.a.sub E.argsOf) c.w == some (c.x.sub E.argsOf)) = true →
        entails { E.bare with cells := l, zero := z } { E.bare with cells := l, zero := z } E.argsOf = true := by
      intro l z h
      simp only [entails, Midway.bare, Bool.and_eq_true, beq_self_eq_true, List.all_nil, and_true, true_and] at h ⊢
      refine ⟨⟨⟨⟨⟨⟨⟨by simp [Midway.argsOf], hok⟩, rfl⟩, ?_⟩, E.kframes_ent⟩, hu⟩, h⟩, List.all_eq_true.mpr fun s hs => List.any_eq_true.mpr ⟨s, hs, by simp⟩⟩
      rw [List.all_eq_true]
      intro r hr
      have hr := List.mem_range.mp hr
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => exact E.reg_ent (by omega)
      | n + 11, h => omega
    unfold Midway.state
    dsimp only
    split
    · rename_i h
      refine bare _ _ ?_
      rw [List.all_eq_true] at h ⊢
      intro c hc
      have := h c hc
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hc
      exact this
    · exact bare [] _ rfl
  simp only [entails, Bool.and_eq_true, beq_self_eq_true, List.all_nil, List.zip_nil_left, List.any_nil, and_true, true_and]
  refine ⟨⟨⟨⟨⟨rfl, by simp [Vl.ok]⟩, by decide⟩, by decide⟩, by decide⟩, ?_⟩
  rw [List.all_eq_true]
  exact fun s hs => List.any_eq_true.mpr ⟨s, hs, by simp⟩

theorem state_wf {n : Nat} (w : Woven P L C n) : w.state.wf L = true ∧ w.state.units.isSome = true := by
  have key : ∀ {τ : KSt}, τ.fit L = true → τ.wf L = true ∧ τ.units.isSome = true := fun h => by simpa [KSt.fit] using h
  unfold Woven.state
  split
  · rename_i h; exact key h
  · exact key (start_fit P L)

/-- **Every graph that is made like this follows the program.** -/
theorem knit_follows (hg : P.cfg.enableStackFrameGaps = false) {n : Nat} (ws : Array (Woven P L C n)) (tgt : KSt → Nat × Array Vl) :
    Follows P L C (knit ws tgt).1 (knit ws tgt).2 n := by
  refine ⟨hg, fun j τ hj => ?_, ⟨startSt P L, ?_, start_entails P L⟩, fun j τ hj => ?_⟩
  · simp only [knit, Array.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨w, -, rfl⟩ := hj
    exact state_wf w
  · simp only [knit, Array.getElem?_map, Array.getElem?_append_left (show 0 < #[Woven.start P L C n].size by simp)]
    simp [Woven.state, Woven.start]
  · simp only [knit, Array.getElem?_map, Option.map_eq_some_iff] at hj ⊢
    obtain ⟨w, hw, rfl⟩ := hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, hw, Option.map_some, Option.getD_some]
    unfold Woven.node Woven.state
    split
    · exact w.tracks _ _
    · exact .miss

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.knit_follows
