import Trjitt.Backend.X64OpEmit

/-!
# Emitted code with its own labels

The shared cold stepper allocates its branch targets and binds them while it emits. `L` is an item,
the binding of the `k`-th id the piece owns, or an allocation. `EmL n p q is` says the emission from
`p` to `q` (buffer and target table) is the list `is`; `LAt` is the same list in the relaxed image,
where a label is the fact that its id lands there. `EmL.link` goes from one to the other.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSimTrap

/-- Leave a closed computation to the kernel: the proof term is reflexivity on the right-hand side. -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq? | throwError "expected equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

/-- A piece of code that owns target ids, numbered from the size `n` of the table it starts with. -/
inductive L where
  | i (x : Item)
  | lab (k : Nat)
  | al

/-- The id of the `k`-th own label. -/
abbrev lid (n k : Nat) : UInt32 := (n + k).toUInt32

def code : List L → List Item
  | [] => []
  | .i x :: r => x :: code r
  | .lab _ :: r => code r
  | .al :: r => code r

/-- The target table after the piece, which starts at byte `p`. -/
def bind (n : Nat) : Nat → Array UInt32 → List L → Array UInt32
  | _, o, [] => o
  | p, o, .i x :: r => bind n (p + x.len) o r
  | p, o, .lab k :: r => bind n p (o.set! (lid n k).toNat p.toUInt32) r
  | p, o, .al :: r => bind n p (o.push 0) r

abbrev codeLen (is : List L) : Nat := itemsLen (code is)

theorem code_append (xs ys : List L) : code (xs ++ ys) = code xs ++ code ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [code, ih]

theorem code_items (is : List Item) : code (is.map .i) = is := by
  induction is with
  | nil => rfl
  | cons x xs ih => simp [code, ih]

theorem itemsLen_append (xs ys : List Item) : itemsLen (xs ++ ys) = itemsLen xs + itemsLen ys := by
  simp [itemsLen]

theorem codeLen_append (xs ys : List L) : codeLen (xs ++ ys) = codeLen xs + codeLen ys := by
  rw [codeLen, code_append, itemsLen_append]

theorem bind_append (n : Nat) (xs ys : List L) : ∀ (p : Nat) (o : Array UInt32),
    bind n p o (xs ++ ys) = bind n (p + codeLen xs) (bind n p o xs) ys := by
  induction xs with
  | nil => intro p o; simp [bind, codeLen, code, itemsLen]
  | cons x xs ih =>
    intro p o
    cases x with
    | i x =>
      simp only [List.cons_append, bind, ih, codeLen, code]
      rw [show itemsLen (x :: code xs) = x.len + itemsLen (code xs) by simp [itemsLen], Nat.add_assoc]
    | lab k => simp only [List.cons_append, bind, ih, codeLen, code]
    | al => simp only [List.cons_append, bind, ih, codeLen, code]

theorem bind_items (n p : Nat) (o : Array UInt32) (is : List Item) : bind n p o (is.map .i) = o := by
  induction is generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih _

/-! ## Emission -/

/-- The emission `p → q` is the piece `is`, whose own ids are numbered from `n`. -/
structure EmL (n : Nat) (p q : CodeBuf × Array UInt32) (is : List L) : Prop where
  bytes : Emits p.1 q.1 (code is)
  offs : q.2 = bind n p.1.bytes.size p.2 is

theorem EmL.refl (n : Nat) (p : CodeBuf × Array UInt32) : EmL n p p [] := ⟨Emits.refl _, rfl⟩

theorem EmL.trans {n : Nat} {p q r : CodeBuf × Array UInt32} {xs ys : List L}
    (h : EmL n p q xs) (h' : EmL n q r ys) : EmL n p r (xs ++ ys) := by
  refine ⟨by rw [code_append]; exact h.bytes.trans h'.bytes, ?_⟩
  rw [h'.offs, h.offs, bind_append, h.bytes.size]

theorem EmL.items {n : Nat} {p : CodeBuf × Array UInt32} {b b' : CodeBuf} {o : Array UInt32}
    {xs : List L} {ys : List Item} (h : EmL n p (b, o) xs) (e : Emits b b' ys) :
    EmL n p (b', o) (xs ++ ys.map .i) :=
  h.trans ⟨by rw [code_items]; exact e, by rw [bind_items]⟩

theorem EmL.mark {n : Nat} {p : CodeBuf × Array UInt32} {b : CodeBuf} {o : Array UInt32}
    {xs : List L} (h : EmL n p (b, o) xs) (k : Nat) :
    EmL n p (b.recordTarget o (lid n k)) (xs ++ [.lab k]) :=
  h.trans ⟨Emits.refl _, rfl⟩

theorem EmL.alloc {n : Nat} {p : CodeBuf × Array UInt32} {b : CodeBuf} {o : Array UInt32}
    {xs : List L} (h : EmL n p (b, o) xs) : EmL n p (b, o.push 0) (xs ++ [.al]) :=
  h.trans ⟨Emits.refl _, rfl⟩

/-! ## Every label bound once -/

/-- The label operations of a piece: `some k` binds, `none` allocates. -/
def labs : List L → List (Option Nat)
  | [] => []
  | .i _ :: r => labs r
  | .lab k :: r => some k :: labs r
  | .al :: r => none :: labs r

theorem labs_append (xs ys : List L) : labs (xs ++ ys) = labs xs ++ labs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [labs, ih]

theorem labs_items (is : List Item) : labs (is.map .i) = [] := by
  induction is with
  | nil => rfl
  | cons x xs ih => exact ih

/-- With `c` ids allocated and those of `seen` bound, every further label is allocated and new. -/
def chk : Nat → List Nat → List (Option Nat) → Bool
  | _, _, [] => true
  | c, seen, some k :: r => decide (k < c) && !seen.contains k && chk c (k :: seen) r
  | c, seen, none :: r => chk (c + 1) seen r

def allocs (l : List (Option Nat)) : Nat := (l.filter Option.isNone).length

theorem bind_size (n : Nat) (is : List L) : ∀ (p : Nat) (o : Array UInt32),
    (bind n p o is).size = o.size + allocs (labs is) := by
  induction is with
  | nil => intro p o; rfl
  | cons x xs ih =>
    intro p o
    cases x with
    | i x => exact ih _ _
    | lab k =>
      simp only [bind, ih, labs, allocs]
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; simp
    | al => simp only [bind, ih, labs, allocs, Array.size_push]; simp; omega

theorem set!_ne (o : Array UInt32) {i j : Nat} (v : UInt32) (h : i ≠ j) : (o.set! i v)[j]! = o[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < o.size
  · rw [getElem!_pos (o.setIfInBounds i v) j (by rw [Array.size_setIfInBounds]; exact hj),
      getElem!_pos o j hj, Array.getElem_setIfInBounds_ne hj h]
  · rw [getElem!_neg (o.setIfInBounds i v) j (by rw [Array.size_setIfInBounds]; exact hj),
      getElem!_neg o j hj]

theorem set!_self (o : Array UInt32) {i : Nat} (v : UInt32) (h : i < o.size) : (o.set! i v)[i]! = v := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (o.setIfInBounds i v) i (by rw [Array.size_setIfInBounds]; exact h),
    Array.getElem_setIfInBounds_self]

theorem lid_toNat {n k : Nat} (h : n + k < 2 ^ 32) : (lid n k).toNat = n + k := toUInt32_toNat_of_lt h

/-- An id already bound keeps its offset. -/
theorem bind_keep (n : Nat) (is : List L) : ∀ (c : Nat) (seen : List Nat) (p : Nat) (o : Array UInt32),
    chk c seen (labs is) = true → o.size = n + c → n + c + allocs (labs is) < 2 ^ 32 →
    ∀ j, j < o.size → (j < n ∨ ∃ k ∈ seen, j = n + k) → (bind n p o is)[j]! = o[j]! := by
  induction is with
  | nil => intros; rfl
  | cons x xs ih =>
    intro c seen p o hc hs h32 j hj hn
    cases x with
    | i x => exact ih c seen _ o hc hs h32 j hj hn
    | lab k =>
      simp only [labs, chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have hk : k ∉ seen := by simpa using h2
      have ha : allocs (labs (.lab k :: xs)) = allocs (labs xs) := by simp [labs, allocs]
      rw [ha] at h32
      have hsz : (o.set! (lid n k).toNat p.toUInt32).size = o.size := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      have hl : (lid n k).toNat = n + k := lid_toNat (by omega)
      rw [bind, ih c (k :: seen) p _ h3 (by rw [hsz]; exact hs) h32 j (by rw [hsz]; exact hj)
        (hn.imp id fun ⟨k', m, e⟩ => ⟨k', List.mem_cons_of_mem _ m, e⟩)]
      refine set!_ne o _ ?_
      rw [hl]
      rcases hn with hn | ⟨k', m, e⟩
      · omega
      · intro e'; exact hk (by rwa [show k = k' by omega])
    | al =>
      have ha : allocs (labs (.al :: xs)) = allocs (labs xs) + 1 := by simp [labs, allocs]
      rw [ha] at h32
      rw [bind, ih (c + 1) seen p _ hc (by rw [Array.size_push]; omega) (by omega) j
        (by rw [Array.size_push]; omega) hn]
      rw [getElem!_pos (o.push 0) j (by rw [Array.size_push]; omega), getElem!_pos o j hj, Array.getElem_push_lt]

/-- What the emission bound its labels to. -/
def Marked (n : Nat) (o : Array UInt32) : Nat → List L → Prop
  | _, [] => True
  | p, .i x :: r => Marked n o (p + x.len) r
  | p, .lab k :: r => (n + k < o.size ∧ o[n + k]! = p.toUInt32) ∧ Marked n o p r
  | p, .al :: r => Marked n o p r

theorem marked_bind (n : Nat) (is : List L) : ∀ (c : Nat) (seen : List Nat) (p : Nat) (o : Array UInt32),
    chk c seen (labs is) = true → o.size = n + c → n + c + allocs (labs is) < 2 ^ 32 →
    Marked n (bind n p o is) p is := by
  induction is with
  | nil => intros; trivial
  | cons x xs ih =>
    intro c seen p o hc hs h32
    cases x with
    | i x => exact ih c seen _ o hc hs h32
    | lab k =>
      have hc' := hc
      simp only [labs, chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have ha : allocs (labs (.lab k :: xs)) = allocs (labs xs) := by simp [labs, allocs]
      rw [ha] at h32
      have hsz : (o.set! (lid n k).toNat p.toUInt32).size = o.size := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      have hl : (lid n k).toNat = n + k := lid_toNat (by omega)
      refine ⟨⟨by rw [bind, bind_size, hsz]; omega, ?_⟩, ih c (k :: seen) p _ h3 (by rw [hsz]; exact hs) h32⟩
      rw [bind, bind_keep n xs c (k :: seen) p _ h3 (by rw [hsz]; exact hs) h32 (n + k)
        (by rw [hsz]; omega) (Or.inr ⟨k, List.mem_cons_self, rfl⟩), hl]
      exact set!_self o _ (by omega)
    | al =>
      have ha : allocs (labs (.al :: xs)) = allocs (labs xs) + 1 := by simp [labs, allocs]
      rw [ha] at h32
      exact ih (c + 1) seen p _ hc (by rw [Array.size_push]; omega) (by omega)

/-! ## In the image -/

/-- The piece sits in the image from offset `k` on, and its labels land where they stand. -/
def LAt (img : ByteArray) (off : UInt32 → Nat) (n : Nat) : Nat → List L → Prop
  | _, [] => True
  | k, .i x :: r => ItemsAt img off k [x] ∧ LAt img off n (k + x.len) r
  | k, .lab j :: r => off (lid n j) = k ∧ LAt img off n k r
  | k, .al :: r => LAt img off n k r

theorem lat_append {img : ByteArray} {off : UInt32 → Nat} {n : Nat} {xs ys : List L} : ∀ {k : Nat},
    LAt img off n k (xs ++ ys) ↔ LAt img off n k xs ∧ LAt img off n (k + codeLen xs) ys := by
  induction xs with
  | nil => intro k; simp [LAt, codeLen, code, itemsLen]
  | cons x xs ih =>
    intro k
    cases x with
    | i x =>
      simp only [List.cons_append, LAt, ih, codeLen, code, _root_.and_assoc]
      rw [show itemsLen (x :: code xs) = x.len + itemsLen (code xs) by simp [itemsLen], Nat.add_assoc]
    | lab j => simp only [List.cons_append, LAt, ih, codeLen, code, _root_.and_assoc]
    | al => simp only [List.cons_append, LAt, ih, codeLen, code]

theorem lat_items {img : ByteArray} {off : UInt32 → Nat} {n : Nat} {is : List Item} : ∀ {k : Nat},
    LAt img off n k (is.map .i) ↔ ItemsAt img off k is := by
  induction is with
  | nil => intro k; exact Iff.rfl
  | cons x xs ih =>
    intro k
    show ItemsAt img off k [x] ∧ LAt img off n (k + x.len) (xs.map .i) ↔ _
    rw [ih, show x :: xs = [x] ++ xs from rfl, itemsAt_append]
    rw [show itemsLen [x] = x.len by simp [itemsLen]]

/-- The erased items of a placed piece. -/
theorem LAt.items {img : ByteArray} {off : UInt32 → Nat} {n : Nat} {is : List L} : ∀ {k : Nat},
    LAt img off n k is → ItemsAt img off k (code is) := by
  induction is with
  | nil => intro k _; trivial
  | cons x xs ih =>
    intro k h
    cases x with
    | i x =>
      rw [show code (.i x :: xs) = [x] ++ code xs from rfl, itemsAt_append]
      rw [show itemsLen [x] = x.len by simp [itemsLen]]
      exact ⟨h.1, ih h.2⟩
    | lab j => exact ih h.2
    | al => exact ih h

/-- **Linking a piece with labels.** The final table agrees with the piece's own on the ids it owns. -/
theorem EmL.link {n : Nat} {p q : CodeBuf × Array UInt32} {is : List L} {cb : CodeBuf}
    (offs : Array UInt32) (ptid : UInt32) (h : EmL n p q is) (hn : p.2.size = n)
    (hc : chk 0 [] (labs is) = true) (h32 : q.2.size < 2 ^ 32)
    (hw : CodeBufFixupsWf p.1) (ext : X64Ext q.1 cb) (wf : X64RelaxFixupsWf cb)
    (htgt : ∀ opc t, Item.rel opc t ∈ code is → t.toNat < offs.size ∧ offs[t.toNat]!.toNat ≤ cb.bytes.size)
    (hkeep : ∀ j, n ≤ j → j < q.2.size → offs[j]! = q.2[j]!) :
    LAt (finalizeX64CodeBuf cb offs ptid).1 (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat) n
      (x64RemapOff cb offs p.1.bytes.size) is := by
  have hsz := h.bytes.size
  have hcb := ext.bytes.1
  have hcbs := wf.sizeLt
  have hq : q.2.size = n + allocs (labs is) := by rw [h.offs, bind_size, hn]
  have hm : Marked n q.2 p.1.bytes.size is := by
    rw [h.offs]; exact marked_bind n is 0 [] _ _ hc (by omega) (by omega)
  have hI := h.bytes.link offs ptid hw ext wf htgt
  have fs := h.bytes.fixedSpan (by omega)
  have aux : ∀ (post : List L) (d : Nat), d + codeLen post = codeLen is →
      Marked n q.2 (p.1.bytes.size + d) post →
      ItemsAt (finalizeX64CodeBuf cb offs ptid).1 (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat)
        (x64RemapOff cb offs p.1.bytes.size + d) (code post) →
      LAt (finalizeX64CodeBuf cb offs ptid).1 (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat) n
        (x64RemapOff cb offs p.1.bytes.size + d) post := by
    intro post
    induction post with
    | nil => intros; trivial
    | cons x r ih =>
      intro d hd hm hi
      cases x with
      | i x =>
        have e : codeLen (.i x :: r) = x.len + codeLen r := by simp [codeLen, code, itemsLen]
        rw [show code (.i x :: r) = [x] ++ code r from rfl, itemsAt_append] at hi
        rw [show itemsLen [x] = x.len by simp [itemsLen]] at hi
        refine ⟨hi.1, ?_⟩
        have := ih (d + x.len) (by omega) (by rw [← Nat.add_assoc]; exact hm)
          (by rw [← Nat.add_assoc]; exact hi.2)
        rwa [← Nat.add_assoc] at this
      | lab k =>
        refine ⟨?_, ih d hd hm.2 hi⟩
        obtain ⟨⟨m1, m2⟩, _⟩ := hm
        have hd' : d ≤ codeLen is := by omega
        show x64RemapOff cb offs offs[(lid n k).toNat]!.toNat = _
        rw [lid_toNat (by omega), hkeep _ (Nat.le_add_right _ _) m1, m2, toUInt32_toNat_of_lt (by
          show _ < 2 ^ 32
          have : codeLen is = itemsLen (code is) := rfl
          omega), fixedSpan_rigid offs hw fs ext wf (Nat.le_add_right _ _) (by
          have : codeLen is = itemsLen (code is) := rfl
          omega), Nat.add_sub_cancel_left]
      | al => exact ih d hd hm hi
  have := aux is 0 (Nat.zero_add _) (by simpa using hm) (by simpa using hI)
  simpa using this

#trjitt_verify_axioms EmL.link

end Trjitt.Backend.X64ColdSim
