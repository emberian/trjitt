import Trjitt.Decompile.FissionTapeLook

/-!
# The call a program makes

`parseCall` on the checker's symbolic memory gives the call that it gives on the machine's.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- What the checker's computation gives, the reference's does. -/
def Ag (E : World) {α : Type} (x : TM α) (y : Option α) : Prop := Spec E x fun a => y = some a

theorem Ag.pure {E : World} {α : Type} (a : α) : Ag E (Pure.pure a) (Pure.pure a) := Spec.pure rfl
theorem Ag.bind {E : World} {α β : Type} {x : TM α} {y : Option α} {f : α → TM β} {g : α → Option β} (h : Ag E x y) (k : ∀ a, Ag E (f a) (g a)) :
    Ag E (x >>= f) (y >>= g) := Spec.bind h fun a ha => (k a).mono fun b hb => by rw [ha]; exact hb
theorem Ag.ite {E : World} {α : Type} {c : Prop} [Decidable c] {x y : TM α} {x' y' : Option α} (h : Ag E x x') (k : Ag E y y') :
    Ag E (if c then x else y) (if c then x' else y') := by split; exact h; exact k

structure LookOk (E : World) (C : Look TM) (R : Look Option) : Prop where
  slice : ∀ p n, Ag E (C.slice p n) (R.slice p n)
  records : ∀ sz keep p n, Ag E (C.records sz keep p n) (R.records sz keep p n)
  acct : ∀ p, Ag E (C.acct p) (R.acct p)
  signers : ∀ self S n, Ag E (C.signers self S n) (R.signers self S n)
  signed : ∀ self S n t, Ag E (C.signed self S n t) (R.signed self S n t)
  len : ∀ t, Ag E (C.len t) (R.len t)
  no : ∀ {α : Type} (e : String) (y : Option α), Ag E (C.no e) y

section parse
variable {E : World} {C : Look TM} {R : Look Option} (h : LookOk E C R)
include h

theorem req_ag (p : Bool) (w : String) : Ag E (req C p w) (req R p w) := by
  unfold req; exact Ag.ite (Ag.pure _) (h.no _ _)

theorem infoOf_ag (rust : Bool) (I : ByteArray) (at' a dlen : UInt64) : ∀ (k i : Nat), Ag E (infoOf C rust I at' a dlen k i) (infoOf R rust I at' a dlen k i) := by
  intro k
  induction k with
  | zero => intro i; exact h.no _ _
  | succ k ih =>
    intro i
    unfold infoOf
    dsimp only
    refine Ag.ite (ih _) (Ag.ite ?_ ?_)
    · exact Ag.bind (h.slice _ _) fun _ => Ag.bind (h.slice _ _) fun _ => Ag.bind (req_ag h _ _) fun _ => Ag.pure _
    · exact Ag.bind (req_ag h _ _) fun _ => Ag.pure _

theorem metasOf_ag (L : Lay) (rust : Bool) (I : ByteArray) (nI : Nat) (iAt mAt : UInt64) (self S : ByteArray) (nS : Nat) : ∀ (k i : Nat) (acc : List (Use × UInt64 × Nat)),
    Ag E (metasOf C L rust I nI iAt mAt self S nS k i acc) (metasOf R L rust I nI iAt mAt self S nS k i acc) := by
  intro k
  induction k with
  | zero => intro i acc; exact Ag.pure _
  | succ k ih =>
    intro i acc
    unfold metasOf
    dsimp only
    refine Ag.bind (Ag.ite (Ag.bind (h.slice _ _) fun _ => Ag.pure _) (Ag.bind (h.slice _ _) fun _ => Ag.pure _)) fun q => ?_
    obtain ⟨kp, sg, wr⟩ := q
    dsimp only
    refine Ag.bind (req_ag h _ _) fun _ => Ag.bind (h.acct _) fun t => ?_
    generalize (L.slots.toList.filter fun s => decide (s.use.t = t)).find? (fun s => s.dup.isNone) = fs
    cases fs with
    | none => exact h.no _ _
    | some s =>
      dsimp only
      exact Ag.bind (req_ag h _ _) fun _ => Ag.ite
        (Ag.bind (Ag.pure _) fun pda => Ag.bind (req_ag h _ _) fun _ => Ag.bind (h.len _) fun dl => Ag.bind (infoOf_ag h _ _ _ _ _ _ _) fun b => ih _ _)
        (Ag.bind (h.signed _ _ _ _) fun pda => Ag.bind (req_ag h _ _) fun _ => Ag.bind (h.len _) fun dl => Ag.bind (infoOf_ag h _ _ _ _ _ _ _) fun b => ih _ _)

theorem parseCall_ag (T : FissionCert.Shape) (L : Lay) (rust : Bool) (r1 r2 r3 r4 r5 : UInt64) :
    Ag E (parseCall C T L rust r1 r2 r3 r4 r5) (parseCall R T L rust r1 r2 r3 r4 r5) := by
  unfold parseCall
  refine Ag.bind (req_ag h _ _) fun _ => ?_
  generalize (T.acct L.pid).key = ky
  cases ky with
  | none => exact h.no _ _
  | some self =>
    refine Ag.bind (h.slice _ _) fun S => Ag.bind (h.signers _ _ _) fun _ => Ag.bind (h.slice _ _) fun hd => ?_
    dsimp only
    exact Ag.bind (req_ag h _ _) fun _ => Ag.bind (h.records _ _ _ _) fun I => Ag.bind (h.acct _) fun pid => Ag.bind (req_ag h _ _) fun _ =>
      Ag.bind (metasOf_ag h _ _ _ _ _ _ _ _ _ _ _ _) fun l => Ag.pure _

end parse

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {c0 : Int} {τ : XSt} {s : VmState}

theorem u64_is (b : ByteArray) (o : Nat) : WordIs (u64 b o) (fun i => b.get! (o + i)) 8 := readInput_is b .b8 o

theorem keyCells_good (X : XEnv) (t : Nat) : (keyCells X t).length = 32 ∧ ∀ i, (hi : i < (keyCells X t).length) → (keyCells X t)[i].Good E X.wins (keyOf X.T E.M t i) := by
  unfold keyCells keyOf
  cases hk : (X.T.acct t).key with
  | some k => exact ⟨by simp, fun i hi => by simp only [List.getElem_map, List.getElem_range]; exact ⟨rfl, trivial⟩⟩
  | none => exact ⟨by simp, fun i hi => by simp only [List.getElem_map, List.getElem_range]; exact ⟨rfl, trivial⟩⟩

theorem sameVal_spec {X : XEnv} (hX : XOk E X δ) (x y : Atom) : Spec E (sameVal X x y) fun r => r = true → x.val E = y.val E := by
  have eqOf : ∀ {a x y : Atom} {tb : Tab}, a.val E = (BinOp.eq).eval (x.val E) (y.val E) → Ok E tb → X.facts.decide tb a = some true → x.val E = y.val E := fun {a x y tb} ha ok hd => by
    have := Facts.decide_sound hX.facts ok hd
    rw [ha] at this
    by_cases g : x.val E = y.val E
    · exact g
    · simp [BinOp.eval, bit, g] at this
  unfold sameVal
  refine Spec.ite (fun e => Spec.pure fun _ => by rw [e]) fun _ => Spec.bind Spec.table fun t ok => Spec.ite (fun hv => Spec.pure fun _ => ?_) fun _ => ?_
  · obtain ⟨h1, h2⟩ := hv
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
    rw [hv] at h2
    exact (Facts.value_sound hX.facts ok hv).trans (Facts.value_sound hX.facts ok h2.symm).symm
  · refine Spec.bind (bin_spec _ _ _) fun a ha => Spec.bind Spec.table fun t ok => Spec.ite (fun hd => Spec.pure fun _ => eqOf ha ok hd) fun _ => ?_
    exact Spec.bind (bin_spec _ _ _) fun b hb => Spec.bind Spec.table fun t ok => Spec.pure fun hd => (eqOf hb ok (by simpa using hd)).symm

theorem sameCells_spec {X : XEnv} (hX : XOk E X δ) {a b : List Cell} {A B : Nat → UInt8} (la : a.length = 32) (lb : b.length = 32)
    (ha : ∀ i, (hi : i < a.length) → a[i].Good E X.wins (A i)) (hb : ∀ i, (hi : i < b.length) → b[i].Good E X.wins (B i)) :
    ∀ n, n ≤ 4 → Spec E (sameCells X a b n) fun r => r = true → ∀ j, j < 8 * n → A j = B j := by
  intro n
  induction n with
  | zero => intro _; exact Spec.pure fun _ j hj => absurd hj (by omega)
  | succ n ih =>
    intro hn
    have part : ∀ {c : List Cell} {C : Nat → UInt8}, c.length = 32 → (∀ i, (hi : i < c.length) → c[i].Good E X.wins (C i)) →
        Spec E (word (noFrame X) ((c.drop (8 * n)).take 8)) fun x => WordIs (x.val E) (fun j => C (8 * n + j)) 8 := fun {c C} lc hc => by
      have l8 : ((c.drop (8 * n)).take 8).length = 8 := by simp only [List.length_take, List.length_drop]; omega
      have := word_of hX (cs := (c.drop (8 * n)).take 8) (b := fun j => C (8 * n + j)) (by omega) fun i hi => by
        simp only [List.getElem_take, List.getElem_drop]
        exact hc _ _
      rwa [l8] at this
    unfold sameCells
    refine Spec.bind (part la ha) fun x hx => Spec.bind (part lb hb) fun y hy => Spec.bind (sameVal_spec hX x y) fun r hr => Spec.ite (fun e => ?_) fun _ => Spec.pure fun h => by cases h
    refine (ih (by omega)).mono fun r' hr' h j hj => ?_
    by_cases g : j < 8 * n
    · exact hr' h j g
    · have h1 := hx (j - 8 * n) (by omega)
      have h2 := hy (j - 8 * n) (by omega)
      rw [if_pos (by omega)] at h1 h2
      rw [hr e, h2] at h1
      dsimp only at h1
      rw [show 8 * n + (j - 8 * n) = j by omega] at h1
      exact h1.symm

theorem keyIs_spec {X : XEnv} (hX : XOk E X δ) (t : Nat) {cs : List Cell} {b : Nat → UInt8} (hb : ∀ i, (hi : i < cs.length) → cs[i].Good E X.wins (b i)) :
    Spec E (keyIs X t cs) fun r => r = true → ∀ j, j < 32 → keyOf X.T E.M t j = b j := by
  unfold keyIs
  exact Spec.ite (fun hl => sameCells_spec hX (keyCells_good (E := E) X t).1 hl (keyCells_good (E := E) X t).2 hb 4 (by omega)) fun _ => Spec.pure fun h => by cases h

theorem firstKey_spec {X : XEnv} (hX : XOk E X δ) {cs : List Cell} {b : Nat → UInt8} (hb : ∀ i, (hi : i < cs.length) → cs[i].Good E X.wins (b i)) :
    ∀ ts, Spec E (firstKey X cs ts) fun t => ∀ j, j < 32 → keyOf X.T E.M t j = b j := by
  intro ts
  induction ts with
  | nil => exact Spec.fail
  | cons t ts ih =>
    unfold firstKey
    exact Spec.bind (keyIs_spec hX t hb) fun r hr => Spec.ite (fun h => Spec.pure (hr h)) fun _ => ih

theorem findKey_of (hD : Distinct F.X.T E.M) {ts : List Nat} {t : Nat} (ht : t ∈ ts) (hn : t < F.X.T.accts.size) {b : ByteArray}
    (hb : ∀ j, j < 32 → keyOf F.X.T E.M t j = b.get! j) : findKey F.X.T E.M ts b = some t := by
  unfold findKey
  have hp : (t < F.X.T.accts.size && (List.range 32).all fun j => keyOf F.X.T E.M t j = b.get! j) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]; exact ⟨hn, hb⟩
  cases hf : ts.find? (fun t => t < F.X.T.accts.size && (List.range 32).all fun j => keyOf F.X.T E.M t j = b.get! j) with
  | none => exact absurd hp (by simpa using List.find?_eq_none.mp hf t ht)
  | some u =>
    have hu := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hu
    rw [hD u t hu.1 hn fun j hj => (hu.2 j hj).trans (hb j hj).symm]

/-- What `readGuestSlice` gives where the checker's region says the slice lies. -/
theorem slice_is (hF : FOk F) (h : Shaped F s.mem) (hn : s.regs.size = 11) {p n : UInt64} {r : Rgn} {o : Nat} (hr : Sym.readRegion F.cx p n = some (r, o)) (hz : n ≠ 0) :
    o + n.toNat ≤ Rgn.size F r ∧ ∃ b, readGuestSlice F.P.p.cfg s.mem p n = some b ∧ b.size = n.toNat ∧ ∀ i, i < n.toNat → b.get! i = (rgnData s.mem r).get! (o + i) := by
  obtain ⟨h1, h2⟩ := src_facts hF h hn hr hz
  have hsz := rgn_fit h (ne_zero_pos hz) h2
  refine ⟨h2, (rgnData s.mem r).extract o (o + n.toNat), ?_, by rw [ByteArray.size_extract]; omega, fun i hi => Sym.svExtract_get! hsz hi⟩
  unfold readGuestSlice
  rw [h1]
  simp [hz]

theorem knownRecords_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (sz keep : Nat) (p n : UInt64) :
    Spec E (knownRecords F τ sz keep p n) fun bs => (readGuestSlice F.P.p.cfg s.mem p n).map (dropPad sz keep) = some ⟨bs.toArray⟩ := by
  unfold knownRecords
  split
  · rename_i hz
    subst hz
    exact Spec.pure (by simp [readGuestSlice, resolveReadSlice, dropPad])
  · rename_i hz
    split
    · rename_i r o hr
      obtain ⟨hfit, b, hb, hs, hg⟩ := slice_is hF h.shape h.nregs hr hz
      obtain ⟨Mc, m⟩ := h.mem
      refine Spec.bind (Spec.except (P := fun cs => readCells F τ (.flat r o) 0 n.toNat = .ok cs) fun cs hcs => hcs) fun cs hcs => ?_
      obtain ⟨g1, g2⟩ := readCells_sound (len := n.toNat) (wr := false) hX m h.shape.roBytes (show PlaceAt F E n.toNat false r o (.flat r o) from ⟨rfl, rfl⟩) hfit _ 0 cs (by omega) hcs
      refine Spec.bind (concCells_spec hX (A := fun i => if i % sz < keep then b.get! i else 0) (n.toNat + 1) 0 _ fun i hi => ?_) fun ks hk => ?_
      · have hi' : i < cs.length := by simpa using hi
        simp only [List.getElem_mapIdx, Nat.zero_add]
        split
        · have := g2 i hi'
          rw [hg i (by omega)]
          simpa [bytesOf] using this
        · exact ⟨rfl, trivial⟩
      · split
        · rename_i bs hbs
          obtain ⟨b1, b2⟩ := constBytes_spec ks bs hbs
          have hl : ks.length = n.toNat := by rw [hk.1, List.length_mapIdx, g1]
          refine Spec.pure ?_
          rw [hb, Option.map_some]
          congr 1
          refine bytes_ext (by show ((Array.range b.size).map _).size = bs.toArray.size; simp [hs, b1, hl]) fun i hi => ?_
          have hi1 : i < b.size := by
            have : (dropPad sz keep b).size = b.size := by show ((Array.range b.size).map _).size = _; simp
            omega
          have hi2 : i < ks.length := by rw [hl, ← hs]; exact hi1
          have := (hk.2 i hi2).1
          rw [b2 i hi2] at this
          rw [list_get!, Contract.get!_eq]
          simpa [dropPad, hi1, Cell.Is] using this
        · exact Spec.fail
    · exact Spec.fail

theorem whoseKey_ag (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (hD : Distinct F.X.T E.M) (ts : List Nat) (p : UInt64) :
    Ag E (whoseKey F τ ts p) ((readGuestSlice F.P.p.cfg s.mem p 32).bind (findKey F.X.T E.M ts)) := by
  unfold whoseKey
  split
  · exact Spec.fail
  · rename_i r o hr
    obtain ⟨hfit, b, hb, -, hbg⟩ := slice_is hF h.shape h.nregs hr (by decide)
    rw [hb]
    refine Spec.bind (Spec.except (P := fun cs => readCells F τ (.flat r o) 0 32 = .ok cs) fun _ hc => hc) fun cs hcs => ?_
    dsimp only
    generalize srcAcct cs = t0
    refine Spec.bind (P := fun t => ∀ j, j < 32 → keyOf F.X.T E.M t j = b.get! j) (Spec.pick (fun hc => Spec.pure fun j hj => ?_) fun _ => ?_) fun t ht =>
      Spec.guard fun hin => Spec.pure (findKey_of hD hin.1 hin.2 ht)
    · have hc : t0 < F.X.T.accts.size ∧ (F.X.T.acct t0).key = none ∧ cs = (List.range 32).map fun j => .src (keyAt t0 + j) := by simpa using hc
      obtain ⟨Mc, m⟩ := h.mem
      obtain ⟨g1, g2⟩ := readCells_sound (len := 32) (wr := false) hX m h.shape.roBytes (show PlaceAt F E 32 false r o (.flat r o) from ⟨rfl, rfl⟩) hfit _ 0 cs (by omega) hcs
      have := (g2 j (by rw [g1]; exact hj)).1
      simp only [hc.2.2, List.getElem_map, List.getElem_range, Cell.Is, bytesOf, Nat.zero_add] at this
      rw [hbg j hj, this]
      unfold keyOf
      rw [hc.2.1]
    · obtain ⟨Mc, m⟩ := h.mem
      obtain ⟨g1, g2⟩ := readCells_sound (len := 32) (wr := false) hX m h.shape.roBytes (show PlaceAt F E 32 false r o (.flat r o) from ⟨rfl, rfl⟩) hfit _ 0 cs (by omega) hcs
      refine firstKey_spec hX (fun i hi => ?_) ts
      rw [hbg i (by rw [g1] at hi; exact hi)]
      simpa [bytesOf] using g2 i hi

/-- Cells that say the addresses `hs`. -/
def KeysAre (E : World) (X : XEnv) : List (List Cell) → List ByteArray → Prop
  | [], [] => True
  | c :: l, h :: hs => (∀ i, (hi : i < c.length) → c[i].Good E X.wins (h.get! i)) ∧ KeysAre E X l hs
  | _, _ => False

theorem someKey_true {X : XEnv} (hX : XOk E X δ) (t : Nat) : ∀ l hs, KeysAre E X l hs →
    Spec E (someKey X t l) fun r => r = true ∧ (hs.any fun b => (List.range 32).all fun j => keyOf X.T E.M t j = b.get! j) = true := by
  intro l
  induction l with
  | nil => intro hs _; exact Spec.fail
  | cons c l ih =>
    intro hs hk
    cases hs with
    | nil => exact hk.elim
    | cons b hs =>
      unfold someKey
      refine Spec.bind (keyIs_spec hX t hk.1) fun r hr => Spec.ite (fun h => Spec.pure ⟨rfl, ?_⟩) fun _ => (ih hs hk.2).mono fun a ha => ⟨ha.1, ?_⟩
      · have : ((List.range 32).all fun j => keyOf X.T E.M t j = b.get! j) = true := by
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]; exact hr h
        rw [List.any_cons, this]; rfl
      · rw [List.any_cons, ha.2, Bool.or_true]

/-- `pdaSeedBytes` for descriptors that were read. -/
theorem seedBytes_of {cfg : AgaveConfig} {g : GuestMem} {D : ByteArray} : ∀ (k i : Nat) (acc sd : ByteArray), pdaSeedBytes cfg g D 0 k i acc = some sd → seedBytes (readGuestSlice cfg g) D k i acc = some sd := by
  intro k
  induction k with
  | zero => intro i acc sd h; exact h
  | succ k ih =>
    intro i acc sd h
    rw [pdaSeedBytes] at h
    simp only [Nat.zero_add] at h
    unfold seedBytes u64
    split at h
    · cases h
    · rename_i hl
      rw [if_pos (UInt64.not_lt.mp hl)]
      cases hr : readGuestSlice cfg g (Sbpf.readU64LE D (i * 16)) (Sbpf.readU64LE D (i * 16 + 8)) with
      | none => rw [hr] at h; cases h
      | some b => rw [hr] at h; exact ih _ _ _ h

theorem signerOf_ok {sd self h : ByteArray} (h1 : addressHash sd self = h) (h2 : ed25519OnCurve h = false) : signerOf sd self = some h := by
  unfold signerOf
  unfold addressHash at h1
  dsimp only
  rw [h1, h2]
  rfl

theorem signerAt_of {rd : UInt64 → UInt64 → Option ByteArray} {self D S sd a : ByteArray} {i : Nat} (h1 : u64 D (i * 16 + 8) ≤ 16) (h2 : rd (u64 D (i * 16)) (u64 D (i * 16 + 8) * 16) = some S)
    (h3 : seedBytes rd S (u64 D (i * 16 + 8)).toNat 0 .empty = some sd) (h4 : signerOf sd self = some a) : signerAt rd self D i = some a := by
  unfold signerAt
  rw [if_pos h1, h2, Option.bind_some, h3, Option.bind_some, h4]

theorem signerCells_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (self D : ByteArray) (i : Nat) :
    Spec E (signerCells F τ self D i) fun c => ∃ a, signerAt (readGuestSlice F.P.p.cfg s.mem) self D i = some a ∧ ∀ q, (hq : q < c.length) → c[q].Good E F.X.wins (a.get! q) := by
  have sg := fun (sd : ByteArray) (a : ByteArray) => @signerOf_ok sd self a
  have at' := fun (S sd a : ByteArray) => @signerAt_of (readGuestSlice F.P.p.cfg s.mem) self D S sd a i
  unfold signerCells
  generalize signerOf = so at *
  generalize signerAt (readGuestSlice F.P.p.cfg s.mem) self D i = goal at *
  refine Spec.guard fun hn => Spec.bind (knownSlice_spec hX hF h _ _) fun S hS => ?_
  dsimp only
  refine Spec.guard fun hself => ?_
  have hD : ∀ j, j < (u64 D (i * 16 + 8)).toNat * 16 → (⟨S.toArray⟩ : ByteArray).get! (0 + j) = (⟨S.toArray⟩ : ByteArray).get! j := fun j _ => by rw [Nat.zero_add]
  refine Spec.bind (derived_spec hX hF h hD false hself (by simp) (fun q hq => by rw [Nat.zero_add]; exact const_cells 32 self.get! q hq)) fun r hr => ?_
  split
  · rename_i j
    obtain ⟨sd, k, a, hsd, ha⟩ := hr j rfl
    have his := ha.is
    rw [if_neg Bool.false_ne_true] at his
    exact (addrCells_spec hX ha).mono fun c hc => ⟨a, at' _ sd a hn hS.2 (seedBytes_of _ _ _ _ hsd) (sg sd a his.1 his.2), hc.2⟩
  · refine Spec.bind (knownSeeds_spec hX hF h hD _ 0 _ (by omega)) fun sd hsd => ?_
    split
    · exact Spec.fail
    · rename_i a hsg
      exact Spec.pure ⟨a, at' _ sd a hn hS.2 (seedBytes_of _ _ _ _ hsd) hsg, const_cells 32 a.get!⟩

theorem signersX_spec (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (self D : ByteArray) : ∀ (k i : Nat),
    Spec E (signersX F τ self D k i) fun l => ∃ hs, signersOf (readGuestSlice F.P.p.cfg s.mem) self D k i = some hs ∧ KeysAre E F.X l hs := by
  intro k
  induction k with
  | zero => intro i; exact Spec.pure ⟨[], rfl, trivial⟩
  | succ k ih =>
    intro i
    unfold signersX
    refine Spec.bind (signerCells_spec hX hF h self D i) fun c hc => Spec.bind (ih (i + 1)) fun l hl => Spec.pure ?_
    obtain ⟨a, ha, hac⟩ := hc
    obtain ⟨hs, hhs, hk⟩ := hl
    exact ⟨a :: hs, by unfold signersOf; rw [ha, hhs]; rfl, hac, hk⟩

theorem checkLook_ok (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (hD : Distinct F.X.T E.M) (L : Lay) {Mc : Mem} (hA : AcctRel E F.X τ.fixed τ.moved Mc) :
    LookOk E (checkLook F L τ) (machineLook F.X.T E.M L F.P.p.cfg Mc s.mem) where
  slice p n := Spec.bind (knownSlice_spec hX hF h p n) fun b hb => Spec.pure hb.2
  records sz keep p n := Spec.bind (knownRecords_spec hX hF h sz keep p n) fun b hb => Spec.pure hb
  acct p := whoseKey_ag hX hF h hD _ p
  signers self S n := Spec.bind (signersX_spec hX hF h self S n 0) fun l hl => Spec.pure (by obtain ⟨hs, e, -⟩ := hl; simp only [machineLook, e, Option.map_some])
  signed self S n t := Spec.bind (signersX_spec hX hF h self S n 0) fun l hl => by
    obtain ⟨hs, e, hk⟩ := hl
    exact (someKey_true hX t l hs hk).mono fun r hr => by simp only [machineLook, e, Option.map_some, hr.1, hr.2]
  len t := (knownLen_spec hX hA t).mono fun n hn => by rw [hn]; rfl
  no _ _ := Spec.fail

end

end Trjitt.Decompile.FissionCert
