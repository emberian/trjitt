import Trjitt.Backend.CalleeSaves
import Trjitt.AxiomGate

/-!
# The bounds of `CalleeSaves` are closed

`closed`: the bound of a slot takes in what the slot writes and the bounds of the slots control goes to. `CalleeSavesRun`
draws the conclusion for a run.
-/

set_option autoImplicit false

namespace Trjitt.Backend.CalleeSaves

open Trjitt.Sbpf Trjitt.Ir

/-! ## 1. Sets of registers -/

/-- Every register of `a` is in `b`. -/
def Sub (a b : UInt8) : Prop := ∀ k, k < 5 → hit a k = true → hit b k = true

theorem hit_or (a b : UInt8) (k : Nat) : hit (a ||| b) k = (hit a k || hit b k) := by
  unfold hit; rw [UInt8.toBitVec_or, BitVec.getLsbD_or]

theorem Sub.refl (a : UInt8) : Sub a a := fun _ _ h => h
theorem Sub.trans {a b c : UInt8} (h : Sub a b) (h' : Sub b c) : Sub a c := fun k hk x => h' k hk (h k hk x)
theorem Sub.left (a b : UInt8) : Sub a (a ||| b) := fun k _ h => by rw [hit_or, h]; rfl
theorem Sub.right (a b : UInt8) : Sub b (a ||| b) := fun k _ h => by rw [hit_or, h, Bool.or_true]
theorem Sub.zero (a : UInt8) : Sub 0 a := fun k hk h => by
  have : ∀ k : Fin 5, hit 0 k.val = false := by decide
  rw [this ⟨k, hk⟩] at h; cases h
theorem hit_full {k : Nat} (hk : k < 5) : hit full k = true := (by decide : ∀ k : Fin 5, hit full k.val = true) ⟨k, hk⟩
theorem Sub.full (a : UInt8) : Sub a full := fun _ hk _ => hit_full hk
theorem Sub.of_or_eq {a b : UInt8} (h : a ||| b = a) : Sub b a := h ▸ Sub.right a b

/-! ## 2. The fixpoint -/

theorem get_set (m : Array UInt8) (i j : Nat) (v : UInt8) :
    (m.set! i v)[j]! = if i = j ∧ i < m.size then v else m[j]! := by
  by_cases h : i = j
  · subst h
    by_cases hi : i < m.size
    · rw [getElem_bang_set_bang_self _ _ _ hi, ite_eq_left ⟨rfl, hi⟩]
    · rw [ite_eq_right (fun x => hi x.2), Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
  · rw [getElem_bang_set_bang_ne _ _ _ _ h, ite_eq_right (fun x => h x.1)]

theorem set_size (m : Array UInt8) (i : Nat) (v : UInt8) : (m.set! i v).size = m.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- Joining more into one bound keeps what every bound had. -/
theorem sub_set {m : Array UInt8} {i : Nat} {v : UInt8} (h : Sub m[i]! v) (j : Nat) : Sub m[j]! (m.set! i v)[j]! := by
  rw [get_set]; split
  · rename_i e; rw [← e.1]; exact h
  · exact .refl _

/-- Bounds `m'` over `m`. -/
structure Grown (m m' : Array UInt8) : Prop where
  size : m'.size = m.size
  up   : ∀ j : Nat, Sub m[j]! m'[j]!

theorem Grown.refl (m : Array UInt8) : Grown m m := ⟨rfl, fun _ => .refl _⟩
theorem Grown.trans {a b c : Array UInt8} (h : Grown a b) (h' : Grown b c) : Grown a c :=
  ⟨h'.size.trans h.size, fun j => (h.up j).trans (h'.up j)⟩
theorem Grown.join (m : Array UInt8) (r : Nat) (b : UInt8) : Grown m (join m r b) := ⟨set_size _ _ _, sub_set (.left _ _)⟩

theorem sub_join {m : Array UInt8} {r : Nat} (h : r < m.size) (b : UInt8) : Sub b (join m r b)[r]! := by
  unfold CalleeSaves.join; rw [get_set, ite_eq_left ⟨rfl, h⟩]; exact .right _ _

theorem pass_spec (es : Array (UInt32 × UInt32)) : ∀ (k : Nat) (m : Array UInt8) (ch : Bool),
    Grown m (pass es k m ch).1 ∧ (ch = true → (pass es k m ch).2 = true) ∧
    ((pass es k m ch).2 = false → (pass es k m ch).1 = m ∧ ∀ j, j < k → Sub m[es[j]!.2.toNat]! m[es[j]!.1.toNat]!)
  | 0, m, ch => ⟨.refl m, id, fun _ => ⟨rfl, fun j h => by omega⟩⟩
  | k + 1, m, ch => by
    unfold pass; dsimp only
    split
    · rename_i h
      obtain ⟨h1, h2, h3⟩ := pass_spec es k m ch
      refine ⟨h1, h2, fun hf => ⟨(h3 hf).1, fun j hj => ?_⟩⟩
      by_cases e : j = k
      · subst e; exact .of_or_eq (eq_of_beq h)
      · exact (h3 hf).2 j (by omega)
    · obtain ⟨h1, h2, -⟩ := pass_spec es k (m.set! es[k]!.1.toNat (m[es[k]!.1.toNat]! ||| m[es[k]!.2.toNat]!)) true
      exact ⟨Grown.trans ⟨set_size _ _ _, sub_set (.left _ _)⟩ h1, fun _ => h2 rfl, fun hf => by rw [h2 rfl] at hf; cases hf⟩

theorem settle_spec (es : Array (UInt32 × UInt32)) : ∀ (n : Nat) (m : Array UInt8), (∀ e ∈ es, e.1.toNat < m.size) →
    Grown m (settle es n m) ∧ ∀ e ∈ es, Sub (settle es n m)[e.2.toNat]! (settle es n m)[e.1.toNat]!
  | 0, m, hE => by
    have at_ : ∀ {i}, i < m.size → (Array.replicate m.size full)[i]! = full := fun {i} hi => by simp [hi]
    unfold settle
    refine ⟨⟨Array.size_replicate .., fun j => ?_⟩, fun e he => by rw [at_ (hE e he)]; exact .full _⟩
    by_cases hj : j < m.size
    · rw [at_ hj]; exact .full _
    · rw [getElem!_neg m j hj]; exact .zero _
  | n + 1, m, hE => by
    obtain ⟨h1, -, h3⟩ := pass_spec es es.size m false
    unfold settle; dsimp only
    split
    · obtain ⟨g1, g2⟩ := settle_spec es n (pass es es.size m false).1 (fun e he => by rw [h1.size]; exact hE e he)
      exact ⟨h1.trans g1, g2⟩
    · rename_i hf
      obtain ⟨g1, g2⟩ := h3 (Bool.eq_false_iff.mpr hf)
      refine ⟨h1, fun e he => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp he
      have := g2 j hj
      rw [getElem!_pos es j hj] at this
      rw [g1]; exact this

/-! ## 3. The scan -/

theorem numberRegions_spec (marks : BitSet) : ∀ (n pc : Nat) (cur : UInt32) (regs : Array UInt32), pc + n < 2 ^ 32 → regs.size = pc →
    cur.toNat ≤ pc → (∀ i, i < pc → regs[i]!.toNat ≤ cur.toNat) → (0 < pc → regs[pc - 1]! = cur) →
    (numberRegions marks n pc cur regs).size = pc + n ∧
      ∀ i, i < pc + n → (numberRegions marks n pc cur regs)[i]!.toNat ≤ (numberRegions marks n pc cur regs)[pc + n - 1]!.toNat
  | 0, pc, cur, regs, _, hs, _, hle, hl => by
    unfold numberRegions
    exact ⟨hs, fun i hi => by rw [Nat.add_zero, hl (by omega)]; exact hle i hi⟩
  | n + 1, pc, cur, regs, hn, hs, hc, hle, hl => by
    unfold numberRegions; dsimp only
    have hc1 : (cur + 1).toNat = cur.toNat + 1 := by
      rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt32).toNat = 1 := rfl; omega)
    have key : ∀ cur' : UInt32, cur.toNat ≤ cur'.toNat → cur'.toNat ≤ pc + 1 → (∀ i, i < pc + 1 → (regs.push cur')[i]!.toNat ≤ cur'.toNat) ∧
        (regs.push cur')[pc + 1 - 1]! = cur' := fun cur' h1 _ => by
      have last : (regs.push cur')[pc]! = cur' := by rw [getElem!_pos _ _ (by simp [hs])]; simp [← hs]
      refine ⟨fun i hi => ?_, last⟩
      by_cases e : i = pc
      · rw [e, last]; exact Nat.le_refl _
      · have := hle i (by omega)
        rw [getElem!_pos regs i (by omega)] at this
        rw [getElem!_pos _ i (by simp [hs]; omega), Array.getElem_push_lt (by omega)]; omega
    have fin : ∀ cur' : UInt32, cur.toNat ≤ cur'.toNat → cur'.toNat ≤ pc + 1 → _ := fun cur' h1 h2 =>
      numberRegions_spec marks n (pc + 1) cur' (regs.push cur') (by omega) (by rw [Array.size_push, hs]) h2 (key cur' h1 h2).1 (fun _ => (key cur' h1 h2).2)
    have e : pc + (n + 1) = pc + 1 + n := by omega
    rw [e]
    split
    · exact fin _ (by omega) (by omega)
    · exact fin _ (Nat.le_refl _) (by omega)

/-- Region `a` is region `b`, or passes on to it. -/
def Linked (es : Array (UInt32 × UInt32)) (a b : UInt32) : Prop := a = b ∨ (a, b) ∈ es

theorem mem_link {a b : UInt32} {es : Array (UInt32 × UInt32)} {e : UInt32 × UInt32} (h : e ∈ link a b es) : e ∈ es ∨ e = (a, b) := by
  unfold link at h; split at h
  · exact .inl h
  · exact Array.mem_push.mp h

theorem link_mono {a b : UInt32} {es : Array (UInt32 × UInt32)} {e : UInt32 × UInt32} (h : e ∈ es) : e ∈ link a b es := by
  unfold link; split
  · exact h
  · exact Array.mem_push_of_mem _ h

theorem linked_link (a b : UInt32) (es : Array (UInt32 × UInt32)) : Linked (link a b es) a b := by
  unfold link; split
  · rename_i h; exact .inl (eq_of_beq h)
  · exact .inr Array.mem_push_self

theorem links_spec (n : Nat) (reg : Array UInt32) (a : UInt32) : ∀ (l : List Nat) (es : Array (UInt32 × UInt32)),
    (∀ e ∈ es, e ∈ links n reg a l es) ∧ (∀ e ∈ links n reg a l es, e ∈ es ∨ e.1 = a) ∧ ∀ i ∈ l, i < n → Linked (links n reg a l es) a reg[i]!
  | [], es => ⟨fun _ h => h, fun _ h => .inl h, fun _ h => nomatch h⟩
  | x :: l, es => by
    obtain ⟨h1, h2, h3⟩ := links_spec n reg a l (if x < n then link a reg[x]! es else es)
    refine ⟨fun e he => h1 e (by split <;> first | exact link_mono he | exact he), fun e he => ?_, fun i hi hn => ?_⟩
    · rcases h2 e he with h | h
      · split at h
        · exact (mem_link h).imp id fun h => by rw [h]
        · exact .inl h
      · exact .inr h
    · rcases List.mem_cons.mp hi with rfl | hi
      · rcases linked_link a reg[i]! es with h | h
        · exact .inl h
        · exact .inr (h1 _ (by rw [ite_eq_left hn]; exact h))
      · exact h3 i hi hn

/-- What the text in front of a return address asks of the bound of slot `t`. -/
def RawOk (p : PackedIrProg) (M : Nat → UInt8) (pc t : Nat) : Prop :=
  ∀ i, decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls = .ok i →
    (∀ u, IrOpView.ofInsn i = .callImm u → (u.toNat < p.numSlots → Sub (M u.toNat) (M t)) ∧ (p.isLeader u.toNat = false → Sub full (M t))) ∧
    (∀ r, IrOpView.ofInsn i = .callReg r → Sub full (M t))

/-- **Bounds that take in what a slot writes and where it leads.** -/
structure Closed (p : PackedIrProg) (M : Nat → UInt8) : Prop where
  own  : ∀ pc, pc < p.numSlots → Sub (touch (p.getSlot pc)) (M pc)
  flow : ∀ pc, pc < p.numSlots → ∀ i ∈ Reach.successors pc (p.getSlot pc), i < p.numSlots → Sub (M i) (M pc)
  raw  : ∀ pc, pc < p.numSlots → ∀ t, p.getSlot pc = .callImm t → RawOk p M pc t.toNat

/-- What the scan has recorded of slot `pc`. -/
structure Noted (p : PackedIrProg) (reg : Array UInt32) (m : Array UInt8) (es : Array (UInt32 × UInt32)) (pc : Nat) : Prop where
  own  : Sub (touch (p.getSlot pc)) m[reg[pc]!.toNat]!
  flow : ∀ i ∈ Reach.successors pc (p.getSlot pc), i < p.numSlots → Linked es reg[pc]! reg[i]!
  raw  : ∀ t, p.getSlot pc = .callImm t → ∀ i, decodeAtWithMode p.version p.rawText pc p.version.staticSyscalls = .ok i →
    (∀ u, IrOpView.ofInsn i = .callImm u → (p.isLeader u.toNat = true ∧ (u.toNat < p.numSlots → Linked es reg[t.toNat]! reg[u.toNat]!)) ∨
      Sub full m[reg[t.toNat]!.toNat]!) ∧
    (∀ r, IrOpView.ofInsn i = .callReg r → Sub full m[reg[t.toNat]!.toNat]!)

theorem Linked.mono {es es' : Array (UInt32 × UInt32)} (h : ∀ e ∈ es, e ∈ es') {a b : UInt32} (l : Linked es a b) : Linked es' a b := l.imp id (h _)

theorem Noted.mono {p : PackedIrProg} {reg : Array UInt32} {m m' : Array UInt8} {es es' : Array (UInt32 × UInt32)} {pc : Nat}
    (h : Noted p reg m es pc) (hm : Grown m m') (he : ∀ e ∈ es, e ∈ es') : Noted p reg m' es' pc where
  own := h.own.trans (hm.up _)
  flow := fun i hi hn => (h.flow i hi hn).mono he
  raw := fun t ht i hi => ⟨fun u hu => ((h.raw t ht i hi).1 u hu).imp (fun x => ⟨x.1, fun hn => (x.2 hn).mono he⟩) fun x => x.trans (hm.up _),
    fun r hr => ((h.raw t ht i hi).2 r hr).trans (hm.up _)⟩

theorem scan_spec (p : PackedIrProg) (reg : Array UInt32) {S : Nat} (hr : ∀ i : Nat, reg[i]!.toNat < S) : ∀ (k : Nat) (m : Array UInt8)
    (es : Array (UInt32 × UInt32)), m.size = S → (∀ e ∈ es, e.1.toNat < S) →
    Grown m (scan p reg k m es).1 ∧ (∀ e ∈ es, e ∈ (scan p reg k m es).2) ∧ (∀ e ∈ (scan p reg k m es).2, e.1.toNat < S) ∧
      ∀ pc, pc < k → Noted p reg (scan p reg k m es).1 (scan p reg k m es).2 pc
  | 0, m, es, _, he => ⟨.refl m, fun _ h => h, he, fun _ h => by omega⟩
  | k + 1, m, es, hm, he => by
    obtain ⟨l1, l2, l3⟩ := links_spec p.numSlots reg reg[k]! (Reach.successors k (p.getSlot k)) es
    have g1 := Grown.join m reg[k]!.toNat (touch (p.getSlot k))
    have o1 := sub_join (m := m) (r := reg[k]!.toNat) (by rw [hm]; exact hr k) (touch (p.getSlot k))
    have he1 : ∀ e ∈ links p.numSlots reg reg[k]! (Reach.successors k (p.getSlot k)) es, e.1.toNat < S := fun e h =>
      (l2 e h).elim (he e) fun h => by rw [h]; exact hr k
    -- the rest of the scan, from what this slot left
    have rest : ∀ m1 es1, Grown (join m reg[k]!.toNat (touch (p.getSlot k))) m1 →
        (∀ e ∈ links p.numSlots reg reg[k]! (Reach.successors k (p.getSlot k)) es, e ∈ es1) → (∀ e ∈ es1, e.1.toNat < S) →
        Noted p reg m1 es1 k → Grown m (scan p reg k m1 es1).1 ∧ (∀ e ∈ es, e ∈ (scan p reg k m1 es1).2) ∧
          (∀ e ∈ (scan p reg k m1 es1).2, e.1.toNat < S) ∧ ∀ pc, pc < k + 1 → Noted p reg (scan p reg k m1 es1).1 (scan p reg k m1 es1).2 pc :=
      fun m1 es1 a1 a2 a3 a4 => by
        obtain ⟨r1, r2, r3, r4⟩ := scan_spec p reg hr k m1 es1 ((g1.trans a1).size.trans hm) a3
        refine ⟨(g1.trans a1).trans r1, fun e h => r2 e (a2 e (l1 e h)), r3, fun pc hpc => ?_⟩
        by_cases e : pc = k
        · subst e; exact a4.mono r1 r2
        · exact r4 pc (by omega)
    generalize hj : join m reg[k]!.toNat (touch (p.getSlot k)) = mj at g1 o1 rest
    generalize hl : links p.numSlots reg reg[k]! (Reach.successors k (p.getSlot k)) es = el at l1 l2 l3 he1 rest
    have hS : mj.size = S := g1.size.trans hm
    unfold scan; dsimp only
    rw [hj, hl]
    split
    · rename_i t ht
      have base : ∀ m1 es1, Grown mj m1 → (∀ e ∈ el, e ∈ es1) → (∀ i, decodeAtWithMode p.version p.rawText k p.version.staticSyscalls = .ok i →
          (∀ u, IrOpView.ofInsn i = .callImm u → (p.isLeader u.toNat = true ∧ (u.toNat < p.numSlots → Linked es1 reg[t.toNat]! reg[u.toNat]!)) ∨
            Sub full m1[reg[t.toNat]!.toNat]!) ∧ (∀ r, IrOpView.ofInsn i = .callReg r → Sub full m1[reg[t.toNat]!.toNat]!)) → Noted p reg m1 es1 k :=
        fun m1 es1 a1 a2 a3 => ⟨o1.trans (a1.up _), fun i hi hn => (l3 i hi hn).mono a2, fun t' ht' => by
          rw [ht] at ht'; injection ht' with e; subst e; exact a3⟩
      have hf := sub_join (m := mj) (r := reg[t.toNat]!.toNat) (by rw [hS]; exact hr _) full
      unfold rawCall
      split
      · rename_i hd
        exact rest _ _ (.refl _) (fun _ h => h) he1 (base _ _ (.refl _) (fun _ h => h) fun i hi => by rw [hd] at hi; cases hi)
      · rename_i i hd
        split
        · rename_i u hu
          split
          · rename_i hlead
            obtain ⟨k1, k2, k3⟩ := links_spec p.numSlots reg reg[t.toNat]! [u.toNat] el
            refine rest _ _ (.refl _) k1 (fun e h => (k2 e h).elim (he1 e) fun h => by rw [h]; exact hr _) (base _ _ (.refl _) k1 fun i' hi' => ?_)
            rw [hd] at hi'; injection hi' with e; subst e
            exact ⟨fun u' hu' => (by rw [hu] at hu'; injection hu' with e; subst e; exact .inl ⟨hlead, k3 _ (List.mem_singleton.mpr rfl)⟩),
              fun r hr' => by rw [hu] at hr'; cases hr'⟩
          · exact rest _ _ (.join _ _ _) (fun _ h => h) he1 (base _ _ (.join _ _ _) (fun _ h => h) fun _ _ => ⟨fun _ _ => .inr hf, fun _ _ => hf⟩)
        · exact rest _ _ (.join _ _ _) (fun _ h => h) he1 (base _ _ (.join _ _ _) (fun _ h => h) fun _ _ => ⟨fun _ _ => .inr hf, fun _ _ => hf⟩)
        · rename_i n1 n2
          refine rest _ _ (.refl _) (fun _ h => h) he1 (base _ _ (.refl _) (fun _ h => h) fun i' hi' => ?_)
          rw [hd] at hi'; injection hi' with e; subst e
          exact ⟨fun u hu => absurd hu (n1 u), fun r hr' => absurd hr' (n2 r)⟩
    · rename_i ht
      exact rest _ _ (.refl _) (fun _ h => h) he1 ⟨o1, l3, fun t h => absurd h (ht t)⟩

/-- **The bounds of a program are closed.** -/
theorem closed (p : PackedIrProg) (hn : p.numSlots < 2 ^ 32) : Closed p (calleeSaves p).at := by
  have hsz := numberRegions_spec (markTargets p p.numSlots (.empty p.numSlots)) p.numSlots 0 0 (Array.mkEmpty p.numSlots) (by omega) rfl
    (Nat.le_refl _) (fun _ h => by omega) (fun h => by omega)
  rw [Nat.zero_add] at hsz
  show Closed p (Table.at ⟨_, _⟩)
  generalize numberRegions (markTargets p p.numSlots (.empty p.numSlots)) p.numSlots 0 0 (Array.mkEmpty p.numSlots) = reg at hsz ⊢
  have hr : ∀ i : Nat, reg[i]!.toNat < reg[p.numSlots - 1]!.toNat + 1 := fun i => by
    by_cases h : i < p.numSlots
    · exact Nat.lt_succ_of_le (hsz.2 i h)
    · rw [getElem!_neg reg i (by rw [hsz.1]; exact h)]; exact Nat.succ_pos _
  obtain ⟨-, -, s3, s4⟩ := scan_spec p reg hr p.numSlots (.replicate (reg[p.numSlots - 1]!.toNat + 1) 0) #[] (Array.size_replicate ..) (fun _ h => nomatch h)
  have s1 := (scan_spec p reg hr p.numSlots (.replicate (reg[p.numSlots - 1]!.toNat + 1) 0) #[] (Array.size_replicate ..) (fun _ h => nomatch h)).1.size
  rw [Array.size_replicate] at s1
  generalize scan p reg p.numSlots (.replicate (reg[p.numSlots - 1]!.toNat + 1) 0) #[] = r at s1 s3 s4 ⊢
  obtain ⟨t1, t2⟩ := settle_spec r.2 (8 * (reg[p.numSlots - 1]!.toNat + 1) + 1) r.1 (fun e he => by rw [s1]; exact s3 e he)
  generalize settle r.2 (8 * (reg[p.numSlots - 1]!.toNat + 1) + 1) r.1 = m at t1 t2 ⊢
  have via : ∀ {a b : UInt32}, Linked r.2 a b → Sub m[b.toNat]! m[a.toNat]! := fun h => by
    rcases h with rfl | h
    · exact .refl _
    · exact t2 _ h
  exact ⟨fun pc hpc => (s4 pc hpc).own.trans (t1.up _), fun pc hpc i hi hn => via ((s4 pc hpc).flow i hi hn), fun pc hpc t ht i hi =>
    ⟨fun u hu => ⟨fun hn => (((s4 pc hpc).raw t ht i hi).1 u hu).elim (fun x => via (x.2 hn)) fun x => (Sub.full _).trans (x.trans (t1.up _)),
      fun hl => (((s4 pc hpc).raw t ht i hi).1 u hu).elim (fun x => by rw [hl] at x; cases x.1) fun x => x.trans (t1.up _)⟩,
      fun q hq => (((s4 pc hpc).raw t ht i hi).2 q hq).trans (t1.up _)⟩⟩

#trjitt_verify_axioms closed

end Trjitt.Backend.CalleeSaves
