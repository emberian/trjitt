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
  acct : ∀ p, Ag E (C.acct p) (R.acct p)
  anyKey : ∀ t l, Ag E (C.anyKey t l) (R.anyKey t l)
  len : ∀ t, Ag E (C.len t) (R.len t)
  no : ∀ {α : Type} (e : String) (y : Option α), Ag E (C.no e) y

theorem signersOf_succ {m : Type → Type} [Monad m] (K : Look m) (self D : ByteArray) (k i : Nat) : signersOf K self D (k + 1) i =
    (req K (u64 D (16 * i + 8) ≤ 16) "seeds" >>= fun _ => K.slice (u64 D (16 * i)) (u64 D (16 * i + 8) * 16) >>= fun S =>
      oneSigner K self S (u64 D (16 * i + 8)).toNat (signersOf K self D k (i + 1))) := rfl

section parse
variable {E : World} {C : Look TM} {R : Look Option} (h : LookOk E C R)
include h

theorem req_ag (p : Bool) (w : String) : Ag E (req C p w) (req R p w) := by
  unfold req; exact Ag.ite (Ag.pure _) (h.no _ _)

theorem seedBytes_ag (D : ByteArray) : ∀ (k i : Nat) (acc : ByteArray), Ag E (seedBytes C D k i acc) (seedBytes R D k i acc) := by
  intro k
  induction k with
  | zero => intro i acc; exact Ag.pure _
  | succ k ih => intro i acc; exact Ag.bind (req_ag h _ _) fun _ => Ag.bind (h.slice _ _) fun b => ih _ _

theorem oneSigner_ag (self S : ByteArray) (n : Nat) {x : TM (List ByteArray)} {y : Option (List ByteArray)} (hr : Ag E x y) :
    Ag E (oneSigner C self S n x) (oneSigner R self S n y) := by
  unfold oneSigner
  refine Ag.bind (seedBytes_ag h _ _ _ _) fun sd => ?_
  generalize signerOf sd self = o
  cases o with
  | none => exact h.no _ _
  | some a => exact Ag.bind hr fun l => Ag.pure _

theorem signersOf_ag (self D : ByteArray) : ∀ (k i : Nat), Ag E (signersOf C self D k i) (signersOf R self D k i) := by
  intro k
  induction k with
  | zero => intro i; exact Ag.pure _
  | succ k ih =>
    intro i
    rewrite [signersOf_succ, signersOf_succ]
    refine Ag.bind (req_ag h _ _) fun _ => ?_
    refine Ag.bind (h.slice _ _) fun S => ?_
    exact oneSigner_ag h _ _ _ (ih _)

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

theorem metasOf_ag (L : Lay) (rust : Bool) (I : ByteArray) (nI : Nat) (iAt mAt : UInt64) (sig : List ByteArray) : ∀ (k i : Nat) (acc : List (Use × UInt64 × Nat)),
    Ag E (metasOf C L rust I nI iAt mAt sig k i acc) (metasOf R L rust I nI iAt mAt sig k i acc) := by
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
        (Ag.bind (h.anyKey _ _) fun pda => Ag.bind (req_ag h _ _) fun _ => Ag.bind (h.len _) fun dl => Ag.bind (infoOf_ag h _ _ _ _ _ _ _) fun b => ih _ _)

theorem parseCall_ag (T : FissionCert.Shape) (L : Lay) (rust : Bool) (r1 r2 r3 r4 r5 : UInt64) :
    Ag E (parseCall C T L rust r1 r2 r3 r4 r5) (parseCall R T L rust r1 r2 r3 r4 r5) := by
  unfold parseCall
  refine Ag.bind (req_ag h _ _) fun _ => ?_
  generalize (T.acct L.pid).key = ky
  cases ky with
  | none => exact h.no _ _
  | some self =>
    refine Ag.bind (h.slice _ _) fun S => Ag.bind (signersOf_ag h _ _ _ _) fun sig => Ag.bind (h.slice _ _) fun hd => ?_
    dsimp only
    exact Ag.bind (req_ag h _ _) fun _ => Ag.bind (h.slice _ _) fun I => Ag.bind (h.acct _) fun pid => Ag.bind (req_ag h _ _) fun _ =>
      Ag.bind (metasOf_ag h _ _ _ _ _ _ _ _ _ _) fun l => Ag.pure _

end parse

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {c0 : Int} {τ : XSt} {s : VmState}

theorem u64_is (b : ByteArray) (o : Nat) : WordIs (u64 b o) (fun i => b.get! (o + i)) 8 := readInput_is b .b8 o

theorem keyIs_spec (hX : XOk E F.X δ) (t : Nat) (b : ByteArray) : Spec E (keyIs F.X t b) fun r => r = true → ∀ j, j < 32 → keyOf F.X.T E.M t j = b.get! j := by
  unfold keyIs keyOf
  cases hk : (F.X.T.acct t).key with
  | some k => exact Spec.pure fun h j hj => by simpa using all_range h j hj
  | none =>
    dsimp only
    have go : ∀ n, Spec E (keyIs.go F.X t b n) fun r => r = true → ∀ j, j < 8 * n → E.M (keyAt t + j) = b.get! j := by
      intro n
      induction n with
      | zero => exact Spec.pure fun _ j hj => absurd hj (by omega)
      | succ n ih =>
        unfold keyIs.go
        refine Spec.bind (word_of hX (b := fun j => E.M (keyAt t + 8 * n + j)) (by simp) fun i hi => ?_) fun x hx => Spec.bind Spec.table fun tb ok => Spec.ite (fun hv => ?_) fun _ => Spec.pure fun h => by cases h
        · simp only [List.getElem_map, List.getElem_range]; exact ⟨rfl, trivial⟩
        · have hv' := Facts.value_sound hX.facts ok hv
          rw [hv'] at hx
          refine ih.mono fun r hr h j hj => ?_
          by_cases g : j < 8 * n
          · exact hr h j g
          · have h1 := hx (j - 8 * n) (by omega)
            have h2 := u64_is b (8 * n) (j - 8 * n) (by omega)
            simp only [List.length_map, List.length_range] at h1
            rw [if_pos (by omega)] at h1 h2
            rw [h1] at h2
            dsimp only at h2
            rwa [show keyAt t + 8 * n + (j - 8 * n) = keyAt t + j by omega, show 8 * n + (j - 8 * n) = j by omega] at h2
    exact go 4

theorem firstKey_spec (hX : XOk E F.X δ) (b : ByteArray) : ∀ ts, Spec E (firstKey F.X b ts) fun t => ∀ j, j < 32 → keyOf F.X.T E.M t j = b.get! j := by
  intro ts
  induction ts with
  | nil => exact Spec.fail
  | cons t ts ih =>
    unfold firstKey
    exact Spec.bind (keyIs_spec hX t b) fun r hr => Spec.ite (fun h => Spec.pure (hr h)) fun _ => ih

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
    · refine Spec.bind (knownBytes_spec hX h hfit) fun bs hbs => (firstKey_spec hX _ ts).mono fun t ht j hj => ?_
      rw [ht j hj, list_get!, ← hbs.2 j hj, hbg j hj]

theorem someKey_true (hX : XOk E F.X δ) (t : Nat) : ∀ l, Spec E (someKey F.X t l) fun r => r = true ∧ (l.any fun b => (List.range 32).all fun j => keyOf F.X.T E.M t j = b.get! j) = true := by
  intro l
  induction l with
  | nil => exact Spec.fail
  | cons b l ih =>
    unfold someKey
    refine Spec.bind (keyIs_spec hX t b) fun r hr => Spec.ite (fun h => Spec.pure ⟨rfl, ?_⟩) fun _ => ih.mono fun a ha => ⟨ha.1, ?_⟩
    · have : ((List.range 32).all fun j => keyOf F.X.T E.M t j = b.get! j) = true := by
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]; exact hr h
      rw [List.any_cons, this]; rfl
    · rw [List.any_cons, ha.2, Bool.or_true]

theorem someKey_ag (hX : XOk E F.X δ) (t : Nat) (l : List ByteArray) :
    Ag E (someKey F.X t l) (some (l.any fun b => (List.range 32).all fun j => keyOf F.X.T E.M t j = b.get! j)) :=
  (someKey_true hX t l).mono fun r hr => by rw [hr.1, hr.2]

theorem checkLook_ok (hX : XOk E F.X δ) (hF : FOk F) (h : Sim F E c0 τ s) (hD : Distinct F.X.T E.M) (L : Lay) {Mc : Mem} (hA : AcctRel E F.X τ.fixed τ.moved Mc) :
    LookOk E (checkLook F L τ) (machineLook F.X.T E.M L F.P.p.cfg Mc s.mem) where
  slice p n := Spec.bind (knownSlice_spec hX hF h p n) fun b hb => Spec.pure hb.2
  acct p := whoseKey_ag hX hF h hD _ p
  anyKey t l := someKey_ag hX t l
  len t := (knownLen_spec hX hA t).mono fun n hn => by rw [hn]; rfl
  no _ _ := Spec.fail

end

end Trjitt.Decompile.FissionCert
