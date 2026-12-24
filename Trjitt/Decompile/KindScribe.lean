-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindScribeAt
import Trjitt.SbpfEncode

/-!
# Writing code that needs no check

`scribe` writes the sBPF code of a graph's tree, and with every instruction it writes it knows what the registers, the words on the stack and the journal
hold (`QSt`). Which instructions to write somebody else says (`Pen`), usually an allocator that looks at the same notes; nobody trusts it. Where an instruction does not fit
the code gives up there, and only there.

`Placed`: the instructions lie in a program, one behind the other, and jumps go where they should. That is all that is left to see when a program was put
together (`scribe_tracks`): what the code does is known from its making.
-/

namespace Trjitt.Decompile.Kind
open Sbpf Sbpf.Encode

/-- Code of a tree, before it has a place. The offsets of jumps mean nothing yet. -/
inductive CTree where
  | ins (i : Insn) (k : CTree)
  /-- The three instructions of a pair of the journal. -/
  | log (a b c : Insn) (k : CTree)
  /-- A conditional jump to `yes`; `no` lies behind it. -/
  | fork (i : Insn) (yes no : CTree)
  | call (h : UInt32) (k : CTree)
  /-- To node `j`, with the notes `s` here. -/
  | goto (j : Nat) (args : Array Vl) (s : QSt)
  | exit
  | miss
  deriving Inhabited

/-- What to write next. -/
inductive Pen where
  /-- An instruction that does not jump. -/
  | put (i : Insn)
  | log (a b c : Insn)
  /-- The graph's operation is left out. -/
  | skip
  /-- A conditional jump: the graph's branch, or else a jump to where the code gives up. -/
  | jump (i : Insn)
  | call
  | goto
  | exit
  deriving Inhabited

section
variable (ver : Version) (L : Lims) (C : CallSpec) (Y : Lay)

/-- One plain instruction of the code (`qstep`). -/
def qplain (s : QSt) (i : Insn) (t : GTree) : Option (QSt × GTree) :=
  if s.st.apartFrom Y t = false then none else
  match kplain ver L i s.st t with
  | none => none
  | some (σ, t) =>
    match storeOf s.st i with
    | none => some ({ s with st := σ.next 0 }, t)
    | some (w, some a, some x) => (s.store L Y (σ.next 0) w a x).map (·, t)
    | some _ => none

/-- One side of a jump. -/
def QSt.side (s : QSt) (w : Bool) (c : JmpCond) (a b : Vl) (yes : Bool) : QSt := { s with st := (s.st.side w c a b yes).next 0 }

variable {α β : Type} (adv : QSt → GTree → β → α → List Pen × (β × β) × α)

/-- **Write the code of a tree** from the notes `s`. What the one with the pen remembers: `β` along a way (behind a jump: for the side that goes on,
and for the other), `α` all the time. -/
def scribe : Nat → List Pen → QSt → GTree → β × β → α → CTree × α
  | 0, _, _, _, _, g => (.miss, g)
  | n + 1, [], s, t, b, g =>
    match t with
    | .miss => (.miss, g)
    | t => match adv s t b.1 g with
      | ([], _, g) => (.miss, g)
      | (pens, b, g) => scribe n pens s t b g
  | n + 1, .put i :: l, s, t, b, g => match qplain ver L Y s i t with
    | some (s', t') => let r := scribe n l s' t' b g; (.ins i r.1, r.2)
    | none => (.miss, g)
  | n + 1, .log i₀ i₁ i₂ :: l, s, t, b, g => match qpair L Y s i₀ i₁ i₂ with
    | some s' => let r := scribe n l s' t b g; (.log i₀ i₁ i₂ r.1, r.2)
    | none => (.miss, g)
  | n + 1, .skip :: l, s, t, b, g => match t with
    | .op o t => if idle L o then scribe n l { s with st := { s.st with n := s.st.n + 1 } } t b g else (.miss, g)
    | _ => (.miss, g)
  | n + 1, .jump i :: l, s, t, b, g => match jumpOf s.st i with
    | some (w, c, some a₁, some a₂, _) =>
      let own := match t with
        | .br w' c' a' b' y m => (asksIn w c a₁ a₂ w' c' a' b').map fun r => if r then (y, m) else (m, y)
        | _ => none
      match own with
      | some (y, m) =>
        let r := scribe n l (s.side w c a₁ a₂ false) m (b.1, b.1) g
        let q := scribe n l (s.side w c a₁ a₂ true) y (b.2, b.2) r.2
        (.fork i q.1 r.1, q.2)
      | none => let r := scribe n l (s.side w c a₁ a₂ false) t b g; (.fork i .miss r.1, r.2)
    | _ => (.miss, g)
  | n + 1, .call :: l, s, t, b, g => match t with
    | .call h regs u j args => if qfits L C Y s h regs u then let r := scribe n l (s.after Y C h) (.jump j args) b g; (.call h r.1, r.2) else (.miss, g)
    | _ => (.miss, g)
  | _ + 1, .goto :: _, s, t, _, g => match t with
    | .jump j args => (.goto j args s, g)
    | _ => (.miss, g)
  | _ + 1, .exit :: _, s, t, _, g => (if qends Y s t then .exit else .miss, g)

end

/-- The same jump, but for its offset, which is this. -/
def jumpLike : Insn → Insn → Option Int16
  | .jcc64Imm c d _ v, .jcc64Imm c' d' o v' => if c = c' ∧ d = d' ∧ v = v' then some o else none
  | .jcc64Reg c d s _, .jcc64Reg c' d' s' o => if c = c' ∧ d = d' ∧ s = s' then some o else none
  | .jcc32Imm c d _ v, .jcc32Imm c' d' o v' => if c = c' ∧ d = d' ∧ v = v' then some o else none
  | .jcc32Reg c d s _, .jcc32Reg c' d' s' o => if c = c' ∧ d = d' ∧ s = s' then some o else none
  | _, _ => none

/-- With the notes of all nodes known: a jump to a node that asks for more than is known here is none. And where an instruction is none of this version's the code
gives up. -/
def CTree.link (ver : Version) (Y : Lay) (E : Array QSt) : CTree → CTree
  | .ins i k => if writable ver i then .ins i (k.link ver Y E) else .miss
  | .log a b c k => if (writable ver a && a.slots == 1) && (writable ver b && b.slots == 1) && (writable ver c && c.slots == 1) then .log a b c (k.link ver Y E) else .miss
  | .fork i y n => if writable ver i && (jumpLike i i).isSome then .fork i (y.link ver Y E) (n.link ver Y E) else .miss
  | .call h k => .call h (k.link ver Y E)
  | .goto j args s => match E[j]? with
    | some r => if r.st.units.isNone && qentails Y (s.on 0) (r.on 0) args then .goto j args s else .miss
    | none => .miss
  | .exit => .exit
  | .miss => .miss

/-! ## In a program -/

section
variable (Q : VerifiedProgram)

def lies (p : Nat) (i : Insn) : Bool := decide (p < Q.numSlots) && decide (Q.insns[p]! = some i)

/-- Where the `ja` at `p` goes. -/
def leads (p : Nat) : Option Nat := if p < Q.numSlots then match Q.insns[p]! with | some (.ja o) => some (jumpTargetPc p o) | _ => none else none

/-- **The code lies at slot `p`** of the program; `at_`: where the nodes are. `mv`: there is an instruction in front of it, since the node. -/
def placed (at_ : Array Nat) : CTree → Bool → Nat → Bool
  | .ins i k, _, p => lies Q p i && placed at_ k true (p + i.slots)
  | .log a b c k, _, p => lies Q p a && lies Q (p + 1) b && lies Q (p + 2) c && placed at_ k true (p + 3)
  | .fork i y n, _, p => decide (p < Q.numSlots) && match (Q.insns[p]!).bind (jumpLike i) with
    | some o => placed at_ y true (jumpTargetPc p o) && placed at_ n true (p + 1)
    | none => false
  | .call h k, _, p => lies Q p (.callSyscall h) && placed at_ k true (p + 1)
  | .goto j _ _, mv, p => (mv && p == at_.getD j 0) || leads Q p == some (at_.getD j 0)
  | .exit, _, p => lies Q p .exit
  | .miss, _, p => missAt Q p

end

/-- The notes of the nodes, at their places. -/
def notesAt (E : Array QSt) (at_ : Array Nat) : Array QSt := E.mapIdx fun j r => r.on (at_.getD j 0)

section
variable {ver : Version} {L : Lims} {C : CallSpec} {Y : Lay} {Q : VerifiedProgram}

theorem lies_ok {p : Nat} {i : Insn} (h : lies Q p i = true) : p < Q.numSlots ∧ Q.insns[p]! = some i := by simpa [lies] using h

theorem storeOf_on (σ : KSt) (p : Nat) (i : Insn) : storeOf (σ.on p) i = storeOf σ i := by cases i <;> rfl

theorem store_on (s : QSt) (p q : Nat) (σ : KSt) (w : MemWidth) (a x : Vl) : (s.on p).store L Y (σ.on q) w a x = (s.store L Y σ w a x).map (·.on q) := by
  unfold QSt.store
  rw [show (s.on p).top = s.top from rfl, show (s.on p).st.find = s.st.find from rfl, show (s.on p).may L Y a = s.may L Y a from rfl, show (s.on p).room Y = s.room Y from rfl]
  split
  · rfl
  split
  · split
    · unfold QSt.pair
      rw [show (s.on p).top = s.top from rfl, show (s.on p).st.span = s.st.span from rfl, show (s.on p).clear Y x 8 = s.clear Y x 8 from rfl]
      split
      · split <;> rfl
      · rfl
    · rfl
  · split <;> rfl

theorem qplain_on (hv : Q.version = ver) {s s' : QSt} {i : Insn} {t t' : GTree} (h : qplain ver L Y s i t = some (s', t')) {p : Nat} (hl : lies Q p i = true) :
    qstep Q L Y (s.on p) t = some (.one (s'.on (p + i.slots)) t') := by
  obtain ⟨h1, h2⟩ := lies_ok hl
  unfold qplain at h
  split at h
  · cases h
  rename_i hap
  split at h
  · cases h
  rename_i σ u hk
  have e := kplain_on s.st p ver L i t
  rw [hk] at e
  have hs := kstep_plain (P := Q) (by rw [hv]; exact e) h1 h2
  unfold qstep
  rw [show (s.on p).st.apartFrom Y t = s.st.apartFrom Y t from rfl, ite_eq_right hap]
  rw [show kstep Q L (s.on p).st t = _ from hs]
  dsimp only
  rw [show (s.on p).st.pc = p from rfl, h2, Option.bind_some, show storeOf (s.on p).st i = storeOf s.st i from storeOf_on ..]
  split at h
  · rename_i hso; rw [hso]; cases h; rfl
  · rename_i w a x hso
    rw [hso]
    rw [Option.map_eq_some_iff] at h
    obtain ⟨r, hr, hq⟩ := h
    cases hq
    show Option.map _ ((s.on p).store L Y ((σ.next 0).on (p + i.slots)) w a x) = _
    rw [store_on, hr]; rfl
  · cases h

theorem qpair_on {s s' : QSt} {a b c : Insn} (h : qpair L Y s a b c = some s') {p : Nat} (h1 : lies Q p a = true) (h2 : lies Q (p + 1) b = true) (h3 : lies Q (p + 2) c = true) :
    qlog Q L Y (s.on p) = some (s'.on (p + 3)) := by
  obtain ⟨-, a2⟩ := lies_ok h1
  obtain ⟨-, b2⟩ := lies_ok h2
  obtain ⟨c1, c2⟩ := lies_ok h3
  unfold qlog
  rw [show (s.on p).st.pc = p from rfl, ite_eq_left c1, a2, b2, c2]
  dsimp only
  unfold qpair at h ⊢
  split at h
  · cases h
  rename_i hf
  rw [ite_eq_right hf]
  split at h
  · split at h
    · rename_i hb hsp
      rw [show (s.on p).st.reg = s.st.reg from rfl, show (s.on p).st.span = s.st.span from rfl, show (s.on p).top = s.top from rfl]
      dsimp only
      rw [hb, hsp]
      dsimp only
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        rw [Option.map_eq_some_iff] at h ⊢
        obtain ⟨r, hr, rfl⟩ := h
        refine ⟨r.on p, ?_, rfl⟩
        unfold QSt.pair at hr ⊢
        rw [show (s.on p).top = s.top from rfl, show (s.on p).st.span = s.st.span from rfl, show (s.on p).clear Y = s.clear Y from rfl]
        split at hr
        · split at hr
          · rename_i hc; cases hr; rw [ite_eq_left hc]; rfl
          · cases hr
        · cases hr
      · cases h
    · cases h
  · cases h

theorem side_on (σ : KSt) (p : Nat) (w : Bool) (c : JmpCond) (a b : Vl) (yes : Bool) : (σ.on p).side w c a b yes = (σ.side w c a b yes).on p := by
  have eq : (σ.on p).equal a b = (σ.equal a b).on p := by unfold KSt.equal; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  unfold KSt.side
  split
  · rfl
  split <;> first
    | exact eq
    | exact under_on ..
    | (split <;> first | rfl | exact signed_on .. | exact unlike_on ..)
    | rfl

theorem spoil_on (σ : KSt) (p : Nat) (ps : Option (List Part)) : (σ.on p).spoil ps = (σ.spoil ps).on p := by
  cases ps with
  | none => rfl
  | some ps =>
    have e1 : ∀ (l : List (Vl × Nat)) (τ : KSt), l.foldl (σ.on p).spoil0 (τ.on p) = (l.foldl σ.spoil0 τ).on p := by
      intro l; induction l with
      | nil => intro τ; rfl
      | cons s l ih => intro τ; exact ih (σ.spoil0 τ s)
    have e2 : ∀ (q : Part) (τ : KSt), (σ.on p).spoil1 (τ.on p) q = (σ.spoil1 τ q).on p := by
      intro q τ
      unfold KSt.spoil1
      rw [show (σ.on p).part q = σ.part q by cases q <;> rfl]
      split
      · exact e1 _ τ
      · rfl
    have e3 : ∀ (l : List Part) (τ : KSt), l.foldl (σ.on p).spoil1 (τ.on p) = (l.foldl σ.spoil1 τ).on p := by
      intro l; induction l with
      | nil => intro τ; rfl
      | cons q l ih => intro τ; simp only [List.foldl_cons]; rw [e2]; exact ih _
    exact e3 ps σ

theorem after_on (s : QSt) (p : Nat) (h : UInt32) : (s.on p).after Y C h = (s.after Y C h).on (p + 1) := by
  unfold QSt.after
  rw [show (s.on p).st.spoil (C.writes h) = (s.st.spoil (C.writes h)).on p from spoil_on ..]
  rfl

theorem part_on (σ : KSt) (p : Nat) : (σ.on p).part = σ.part := by funext q; cases q <;> rfl

theorem readable_on (σ : KSt) (p : Nat) (ps : Option (List Part)) : (σ.on p).readable ps = σ.readable ps := by
  unfold KSt.readable; rw [part_on]; rfl

theorem short_on (σ : KSt) (p : Nat) : (σ.on p).short = σ.short := by
  funext q; cases q <;> first | rfl | (unfold KSt.short; dsimp only; rw [part_on]; rfl)

theorem qfits_on (s : QSt) (p : Nat) (h : UInt32) (regs : Array Vl) (u : Vl) : qfits L C Y (s.on p) h regs u = qfits L C Y s h regs u := by
  unfold qfits
  dsimp only
  rw [show (s.on p).st.readable = s.st.readable from funext fun _ => readable_on .., show (s.on p).st.short = s.st.short from short_on .., show (s.on p).st.part = s.st.part from part_on ..]
  rfl

theorem qentails_on (s r : QSt) (args : Array Vl) (p : Nat) : qentails Y (s.on p) (r.on p) args = qentails Y (s.on 0) (r.on 0) args := by
  unfold qentails entails
  rw [show ((s.on p).st.pc == (r.on p).st.pc) = true from beq_self_eq_true p, show ((s.on 0).st.pc == (r.on 0).st.pc) = true from rfl]
  rfl

theorem jumpLike_on {i i' : Insn} {o : Int16} (h : jumpLike i i' = some o) (σ : KSt) (p : Nat) {w : Bool} {c : JmpCond} {a b : Option Vl} {q : Nat} (hj : jumpOf σ i = some (w, c, a, b, q)) :
    jumpOf (σ.on p) i' = some (w, c, a, b, jumpTargetPc p o) := by
  unfold jumpLike at h
  split at h <;> first
    | (split at h
       · rename_i hc
         obtain ⟨rfl, rfl, rfl⟩ := hc
         cases h
         simp only [jumpOf, Option.some.injEq, Prod.mk.injEq] at hj ⊢
         obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hj
         exact ⟨rfl, rfl, rfl, rfl, rfl⟩
       · cases h)
    | cases h

theorem leads_step {s : QSt} {p q : Nat} (h : leads Q p = some q) (t : GTree) (ha : s.st.apartFrom Y t = true) : qstep Q L Y (s.on p) t = some (.one ({ s with st := s.st.next 0 }.on q) t) := by
  unfold leads at h
  split at h
  · rename_i hlt
    split at h
    · rename_i o hi
      cases h
      have : kstep Q L (s.on p).st t = some (.one ((s.st.on p).next (jumpTargetPc p o)) t) := by
        unfold kstep
        rw [ite_eq_right (show ¬ (s.on p).st.pc ≥ Q.numSlots from by show ¬ p ≥ _; omega), show (s.on p).st.pc = p from rfl, hi]; rfl
      unfold qstep
      rw [show (s.on p).st.apartFrom Y t = s.st.apartFrom Y t from rfl, ha, ite_eq_right (by decide)]
      rw [this]
      dsimp only
      rw [show (s.on p).st.pc = p from rfl, hi]; rfl
    · cases h
  · cases h

variable {A : Array QSt}

theorem miss_tracks {at_ : Array Nat} {mv : Bool} {p : Nat} (h : placed Q at_ .miss mv p = true) (s : QSt) (hf : s.st.frames = []) (t : GTree) : QTracks Q L C Y A mv (s.on p) t :=
  .lost h (by rw [show (s.on p).st.frames = s.st.frames from rfl, hf]; rfl)

theorem side_frames (s : QSt) (w : Bool) (c : JmpCond) (a b : Vl) (yes : Bool) (hf : s.st.frames = []) : (s.side w c a b yes).st.frames = [] := by
  have b' : ∀ (σ : KSt) (a : Vl) (lo hi : UInt64), (σ.bound a lo hi).frames = σ.frames := fun σ a lo hi => by
    rw [bound_only]
  have u' : ∀ (x y : Vl) (d : Nat), (s.st.under x y d).frames = s.st.frames := fun x y d => by
    have e : ∀ (τ : KSt) (P : Prop) [Decidable P] (a : Vl) (lo hi : UInt64), τ.frames = s.st.frames → (if P then τ.bound a lo hi else τ).frames = s.st.frames := by
      intro τ P _ a lo hi h
      split
      · rw [b']; exact h
      · exact h
    unfold KSt.under
    dsimp only
    split
    · refine e _ _ _ _ _ ?_
      split
      · exact e _ _ _ _ _ rfl
      · rfl
    · split
      · exact e _ _ _ _ _ rfl
      · rfl
  have e : (s.st.equal a b).frames = [] := by
    unfold KSt.equal; split
    · simp [KSt.learn, hf]
    · split
      · simp [KSt.swap, hf]
      split
      · simp [KSt.swap, hf]
      · exact hf
    · exact hf
  show (s.st.side w c a b yes).frames = []
  unfold KSt.side
  split
  · exact hf
  split
  all_goals first
    | exact e
    | exact hf
    | (rw [u']; exact hf)
    | (split
       · first
         | (rw [unlike_only]; exact hf)
         | (unfold KSt.signed
            split
            · rw [b']; exact hf
            · exact hf)
       · exact hf)

/-- **The code that `scribe` writes follows the tree**, wherever it was placed and whoever held the pen. -/
theorem scribe_tracks {α β : Type} {adv : QSt → GTree → β → α → List Pen × (β × β) × α} (hv : Q.version = ver) (E : Array QSt) (at_ : Array Nat) :
    ∀ (n : Nat) (l : List Pen) (s : QSt) (t : GTree) (b : β × β) (g : α) (mv : Bool) (p : Nat), s.st.frames = [] → placed Q at_ ((scribe ver L C Y adv n l s t b g).1.link ver Y E) mv p = true →
      QTracks Q L C Y (notesAt E at_) mv (s.on p) t := by
  intro n
  induction n with
  | zero => intro l s t b g mv p hf h; exact miss_tracks h s hf t
  | succ n ih =>
    intro l s t b g mv p hf h
    cases l with
    | nil =>
      unfold scribe at h
      split at h
      · exact miss_tracks h s hf _
      · split at h
        · exact miss_tracks h s hf _
        · exact ih _ _ _ _ _ _ _ hf h
    | cons pen l =>
    cases pen with
    | put i => -- a plain instruction
      unfold scribe at h
      split at h
      · rename_i s' t' hq
        rw [CTree.link] at h
        split at h
        rotate_left
        · exact miss_tracks h s hf _
        simp only [placed, Bool.and_eq_true] at h
        have hf' : s'.st.frames = [] := by
          unfold qplain at hq
          split at hq
          · cases hq
          split at hq
          · cases hq
          rename_i σ u hk
          have fk := kplain_frames hk
          split at hq
          · cases hq; exact fk.trans hf
          · rw [Option.map_eq_some_iff] at hq
            obtain ⟨r, hr, he⟩ := hq
            cases he
            have : s'.st = σ.next 0 := by
              unfold QSt.store at hr
              split at hr
              · cases hr; rfl
              split at hr
              · split at hr
                · rw [Option.map_eq_some_iff] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl
                · cases hr
              · split at hr <;> cases hr; rfl
            rw [this]; exact fk.trans hf
          · cases hq
        exact .one (.inl (qplain_on hv hq h.1)) (ih _ _ _ _ _ _ _ hf' h.2)
      · exact miss_tracks h s hf _
    | log i₀ i₁ i₂ => -- a pair of the journal
      unfold scribe at h
      split at h
      · rename_i s' hq
        rw [CTree.link] at h
        split at h
        rotate_left
        · exact miss_tracks h s hf _
        simp only [placed, Bool.and_eq_true] at h
        have hf' : s'.st.frames = [] := by
          unfold qpair at hq
          split at hq
          · cases hq
          split at hq
          · split at hq
            · split at hq
              · rw [Option.map_eq_some_iff] at hq; obtain ⟨_, _, rfl⟩ := hq; exact hf
              · cases hq
            · cases hq
          · cases hq
        exact .log (qpair_on hq h.1.1.1 h.1.1.2 h.1.2) (ih _ _ _ _ _ _ _ hf' h.2)
      · exact miss_tracks h s hf _
    | skip => -- an operation that is left out
      unfold scribe at h
      split at h
      · split at h
        · rename_i hi; exact .idle hi (ih _ { s with st := { s.st with n := s.st.n + 1 } } _ _ _ _ _ hf h)
        · exact miss_tracks h s hf _
      · exact miss_tracks h s hf _
    | jump i => -- a jump
      unfold scribe at h
      split at h
      · rename_i w c a b q hj
        have hs : ∀ yes, (s.side w c a b yes).st.frames = [] := fun yes => side_frames s w c a b yes hf
        dsimp only at h
        -- the jump in the program
        have key : ∀ {y m : CTree}, placed Q at_ (.fork i y m) mv p = true → ∃ i' o, p < Q.numSlots ∧ Q.insns[p]! = some i' ∧ jumpOf (s.on p).st i' = some (w, c, some a, some b, jumpTargetPc p o) ∧
            placed Q at_ y true (jumpTargetPc p o) = true ∧ placed Q at_ m true (p + 1) = true := by
          intro y m h
          simp only [placed, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨h1, h2⟩ := h
          split at h2
          · rename_i o ho
            rw [Option.bind_eq_some_iff] at ho
            obtain ⟨i', hi, ho⟩ := ho
            rw [Bool.and_eq_true] at h2
            exact ⟨i', o, h1, hi, jumpLike_on ho s.st p hj, h2.1, h2.2⟩
          · cases h2
        have es : ∀ yes q, { (s.on p) with st := ((s.on p).st.side w c a b yes).next q } = (s.side w c a b yes).on q := fun yes q => by
          show { s with st := _ } = _
          rw [show (s.on p).st.side w c a b yes = (s.st.side w c a b yes).on p from side_on ..]; rfl
        split at h
        · -- the graph's branch
          rename_i y m ho
          rw [CTree.link] at h
          split at h
          rotate_left
          · exact miss_tracks h s hf _
          obtain ⟨i', o, h1, h2, h3, h4, h5⟩ := key h
          split at ho
          · rename_i w' c' a' b' y' m'
            rw [Option.map_eq_some_iff] at ho
            obtain ⟨r, hr, ho⟩ := ho
            have hq : qjump Q (s.on p) (.br w' c' a' b' y' m') = some (.two ((s.side w c a b true).on (jumpTargetPc p o)) y ((s.side w c a b false).on (p + 1)) m) := by
              unfold qjump
              rw [ite_eq_right (show ¬ (s.on p).st.pc ≥ Q.numSlots from by show ¬ p ≥ _; omega), show (s.on p).st.pc = p from rfl, h2, Option.bind_some, h3]
              dsimp only
              rw [hr]
              cases r <;> cases ho <;> dsimp only <;> rw [es, es]
            exact .two (.inr hq) (ih _ _ _ _ _ _ _ (hs true) h4) (ih _ _ _ _ _ _ _ (hs false) h5)
          · cases ho
        · -- the code gives up on one side
          rename_i ho
          rw [CTree.link] at h
          split at h
          rotate_left
          · exact miss_tracks h s hf _
          obtain ⟨i', o, h1, h2, h3, h4, h5⟩ := key h
          have hq : qjump Q (s.on p) t = some (.one ((s.side w c a b false).on (p + 1)) t) := by
            have one : qjump.one Q (s.on p) t (jumpTargetPc p o) (p + 1) (((s.on p).st.side w c a b true).next (jumpTargetPc p o)) (((s.on p).st.side w c a b false).next (p + 1)) =
                some (.one ((s.side w c a b false).on (p + 1)) t) := by
              unfold qjump.one
              rw [show (s.on p).st.frames = [] from hf, ite_eq_right (by simp), ite_eq_left (show missAt Q (jumpTargetPc p o) = true from h4), es]
            unfold qjump
            rw [ite_eq_right (show ¬ (s.on p).st.pc ≥ Q.numSlots from by show ¬ p ≥ _; omega), show (s.on p).st.pc = p from rfl, h2, Option.bind_some, h3]
            dsimp only
            cases t with
            | br w' c' a' b' y' m' =>
              dsimp only at ho ⊢
              rw [Option.map_eq_none_iff] at ho
              rw [ho]; exact one
            | _ => exact one
          exact .one (.inr hq) (ih _ _ _ _ _ _ _ (hs false) h5)
      · exact miss_tracks h s hf _
    | call => -- a system call
      unfold scribe at h
      split at h
      · rename_i x regs u j args
        split at h
        · rename_i hq
          simp only [CTree.link, placed, Bool.and_eq_true] at h
          have hr : qready Q L C Y (s.on p) x regs u = true := by
            unfold qready
            rw [qfits_on, hq, Bool.and_true]; exact h.1
          refine .call hr ?_
          rw [after_on]
          refine ih _ _ _ _ _ _ _ ?_ h.2
          have e3 : ∀ (l : List (Vl × Nat)) (τ : KSt), τ.frames = [] → (l.foldl s.st.spoil0 τ).frames = [] := by
            intro l; induction l with
            | nil => intro τ h; exact h
            | cons q l ih => intro τ h; exact ih _ h
          have e4 : ∀ (l : List Part) (τ : KSt), τ.frames = [] → (l.foldl s.st.spoil1 τ).frames = [] := by
            intro l; induction l with
            | nil => intro τ h; exact h
            | cons q l ih =>
              intro τ h
              refine ih _ ?_
              unfold KSt.spoil1; split
              · exact e3 _ _ h
              · exact h
          show (s.st.spoil (C.writes x)).frames = []
          unfold KSt.spoil; split
          · exact hf
          · exact e4 _ _ hf
        · exact miss_tracks h s hf _
      · exact miss_tracks h s hf _
    | goto => -- to a node
      unfold scribe at h
      split at h
      · rename_i j args
        simp only [CTree.link] at h
        split at h
        · rename_i r hr
          split at h
          · rename_i hq
            rw [Bool.and_eq_true] at hq
            obtain ⟨hu, hq⟩ := hq
            have hA : (notesAt E at_)[j]? = some (r.on (at_.getD j 0)) := by simp [notesAt, Array.getElem?_mapIdx, hr]
            simp only [placed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨h1, h2⟩ | h
            · subst h1; subst h2
              exact .arrive hA (by rw [qentails_on]; exact hq)
            · refine .one (.inl (leads_step h _ (by simp [KSt.apartFrom]))) (.arrive hA ?_)
              rw [qentails_on, ← hq]
              unfold qentails entails
              rw [show (r.on 0).st.units = none from Option.isNone_iff_eq_none.mp hu]
              rfl
          · exact miss_tracks h s hf _
        · exact miss_tracks h s hf _
      · exact miss_tracks h s hf _
    | exit => -- the end
      unfold scribe at h
      dsimp only at h
      split at h
      · rename_i hq
        simp only [CTree.link, placed] at h
        refine .done ?_
        unfold qdone
        rw [Bool.and_eq_true]
        refine ⟨h, ?_⟩
        rw [← hq]; unfold qends; rfl
      · exact miss_tracks h s hf _

end
end Trjitt.Decompile.Kind
