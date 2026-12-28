import Trjitt.Backend.X64ColdIter

/-!
# The pieces of the placed stepper

`coreAt_of_lat` reads `CoreAt` off the linked listing, front to back.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Plain items in front of a list. -/
theorem seg {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {ys : List Item} {r : List L}
    (h : LAt img off n k (ys.map L.i ++ r)) : ItemsAt img off k ys ∧ LAt img off n (k + itemsLen ys) r := by
  obtain ⟨h1, h2⟩ := lat_append.mp h
  rw [codeLen_items] at h2
  exact ⟨lat_items.mp h1, h2⟩

/-- A label in front of a list. -/
theorem segl {img : ByteArray} {off : UInt32 → Nat} {n k j : Nat} {r : List L} (h : LAt img off n k (.lab j :: r)) :
    off (lid n j) = k ∧ LAt img off n (off (lid n j)) r := ⟨h.1, h.1.symm ▸ h.2⟩

/-- The listing from the front, as `seg` and `segl` read it. -/
theorem core_front (n : Nat) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat) :
    ∃ tail, coreL n pool tl ts epi mid dict bias = List.replicate 29 L.al ++ ((spillItems pool).map L.i ++
      ((entryItems n dict).map L.i ++ (.lab 0 :: ((fetchItems n).map L.i ++ (.lab 27 :: ((indexItems pool).map L.i ++
      (.lab 26 :: ((meterItems n mid.isSome).map L.i ++ (.lab 1 :: ((chargeItems n).map L.i ++ (.lab 2 ::
      ((deoptItems n).map L.i ++ (.lab 3 :: ((decodeItems n).map L.i ++ (.lab 4 ::
      ([Item.ins (movsxd r13 r14)].map L.i ++ (.lab 5 :: ([Item.ins (mov32rr rax r10), .ins (alu32ri32 .and rax 0x3F)].map L.i ++
      (alu64L n 29 (lid n 7) (lid n 11) (lid n 12) ++ (alu32L n 52 (lid n 6) (lid n 11) (lid n 12) ++
      (memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts ++
      ((match mid with
        | none => []
        | some mc => midL n 86 bias mc (lid n 18) (lid n 19) (lid n 20) (lid n 21) (lid n 22) (lid n 23) (lid n 24)
            (lid n 25)) ++ ([jm (lid n 10)].map L.i ++ (.lab 6 ::
      ([Item.ins (test32ri32 r10 0x40), jc .e (lid n 7), .ins (movsxd r12 r12)].map L.i ++ (.lab 7 ::
      ([Item.ins (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0), .ins (mov64mr rdx 0 r12)].map L.i ++ (.lab 8 ::
      ([Item.ins (alu64ri32 .add rsi 1)].map L.i ++ (.lab 28 ::
      (((if mid.isSome then [.ins (alu64ri32 .cmp r8 1), jc .e (lid n 17)] else []) ++ [jm (lid n 0)]).map L.i ++
      (haltL n (midEnd mid) bias epi ++ tail)))))))))))))))))))))))))))))))) := by
  cases mid with
  | none =>
    refine ⟨[], ?_⟩
    simp only [coreL, headL, nextL, Option.isSome, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte]
  | some mc =>
    refine ⟨jumpL n (midEnd (some mc) + 2) bias pool mc ++ dispatchL n (midEnd (some mc) + 4) epi mc ++ midHaltL bias epi, ?_⟩
    simp only [coreL, headL, nextL, Option.isSome, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil, List.map_cons, List.map_nil, ↓reduceIte]

/-- A list placed at `k` ends inside the image. A structure, so that nothing evaluates the size. -/
structure EndsIn (img : ByteArray) (k : Nat) (is : List L) : Prop where
  lt : k + codeLen is < img.size

/-- A label of a placed list stands inside it. -/
theorem lab_inside {img : ByteArray} {off : UInt32 → Nat} {n j : Nat} : ∀ {is : List L} {k : Nat},
    LAt img off n k is → some j ∈ labs is → off (lid n j) ≤ k + codeLen is := by
  intro is
  induction is with
  | nil => intro k _ hm; cases hm
  | cons x xs ih =>
    intro k h hm
    cases x with
    | i x =>
      have := ih h.2 hm
      have e : codeLen (.i x :: xs) = x.len + codeLen xs := by simp [codeLen, code, itemsLen]
      omega
    | lab m =>
      have e : codeLen (.lab m :: xs) = codeLen xs := rfl
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; rw [h.1]; exact Nat.le_add_right _ _
      · rw [e]; exact ih h.2 hm
    | al =>
      have e : codeLen (.al :: xs) = codeLen xs := rfl
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · rw [e]; exact ih h hm

/-- The labels outside the mid-block tails are in the front, the tail or the halt pieces. -/
theorem labs_front (n c bias : Nat) (pool epi : UInt32) (dict : Nat) (m : Bool) :
    ∀ j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28],
      some j ∈ labs (headL n pool dict m) ∨ some j ∈ labs (nextL n m) ∨ some j ∈ labs (haltL n c bias epi) := by
  have h1 : labs (headL n pool dict m) = List.replicate 29 none ++
      [some 0, some 27, some 26, some 1, some 2, some 3, some 4, some 5] := by cases m <;> kernel_rfl
  have h2 : labs (nextL n m) = [some 6, some 7, some 8, some 28] := by cases m <;> kernel_rfl
  have h3 : labs (haltL n c bias epi) = [some 9, some 10, some 11, some 12, some 13, none, some c, some 14, some 15,
      some 16, none, some (c + 1)] := by kernel_rfl
  rw [h1, h2, h3]
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem mem_l {o : Option Nat} {xs ys : List L} (h : o ∈ labs xs) : o ∈ labs (xs ++ ys) := by
  rw [labs_append]; exact List.mem_append_left _ h

theorem mem_r {o : Option Nat} {xs ys : List L} (h : o ∈ labs ys) : o ∈ labs (xs ++ ys) := by
  rw [labs_append]; exact List.mem_append_right _ h

/- From here on the unifier must not walk down the listing. -/
attribute [local irreducible] LAt

theorem lab_lt {img : ByteArray} {off : UInt32 → Nat} {n j k : Nat} {is : List L} (h : LAt img off n k is)
    (he : EndsIn img k is) (hm : some j ∈ labs is) : off (lid n j) < img.size :=
  Nat.lt_of_le_of_lt (lab_inside h hm) he.lt

theorem core_inside {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32}
    {mid : Option X64ColdMidConfig} {dict bias : Nat} (h : LAt img off n k (coreL n pool tl ts epi mid dict bias))
    (hend : EndsIn img k (coreL n pool tl ts epi mid dict bias)) :
    (∀ j, j < 29 → j ∉ [17, 18, 19, 20, 21, 22, 23, 24, 25] → off (lid n j) < img.size) ∧
      (mid.isSome = true → off (lid n 17) < img.size) := by
  refine ⟨fun j hj hn => lab_lt h hend ?_, fun hm => lab_lt h hend ?_⟩
  · have hj' : j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn ⊢; omega
    unfold coreL
    rcases labs_front n (midEnd mid) bias pool epi dict mid.isSome j hj' with h | h | h
    · exact mem_l (mem_l (mem_l (mem_l (mem_l (mem_l (mem_l h))))))
    · exact mem_l (mem_l (mem_r h))
    · exact mem_l (mem_r h)
  · cases mid with
    | none => cases hm
    | some mc =>
      have : some 17 ∈ labs (jumpL n (midEnd (some mc) + 2) bias pool mc) := by
        have e : labs (jumpL n (midEnd (some mc) + 2) bias pool mc) = [some 18, some 19, some 17, none, none,
          some (midEnd (some mc) + 2), some (midEnd (some mc) + 2 + 1)] := by kernel_rfl
        rw [e]; simp
      unfold coreL
      exact mem_r (mem_l (mem_l this))

/-- **The listed stepper, placed, is the stepper.** Data follows the code, so its end is inside. -/
theorem coreAt_of_lat {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32}
    {mid : Option X64ColdMidConfig} {dict bias : Nat} (h : LAt img off n k (coreL n pool tl ts epi mid dict bias))
    (hend : EndsIn img k (coreL n pool tl ts epi mid dict bias)) :
    ∃ kD, CoreAt img off n pool tl ts epi mid dict bias k kD := by
  obtain ⟨hins, h17⟩ := core_inside h hend
  obtain ⟨tail, e⟩ := core_front n pool tl ts epi mid dict bias
  rw [e] at h
  obtain ⟨-, h⟩ := lat_append.mp h
  rw [show codeLen (List.replicate 29 L.al) = 0 from rfl, Nat.add_zero] at h
  obtain ⟨s1, h⟩ := seg h
  obtain ⟨s2, h⟩ := seg h
  obtain ⟨p0, h⟩ := segl h
  obtain ⟨s3, h⟩ := seg h
  obtain ⟨p27, h⟩ := segl h
  obtain ⟨s4, h⟩ := seg h
  obtain ⟨p26, h⟩ := segl h
  obtain ⟨s5, h⟩ := seg h
  obtain ⟨p1, h⟩ := segl h
  obtain ⟨s6, h⟩ := seg h
  obtain ⟨p2, h⟩ := segl h
  obtain ⟨s7, h⟩ := seg h
  obtain ⟨p3, h⟩ := segl h
  obtain ⟨s8, h⟩ := seg h
  obtain ⟨p4, h⟩ := segl h
  obtain ⟨s9, h⟩ := seg h
  obtain ⟨p5, h⟩ := segl h
  obtain ⟨s10, h⟩ := seg h
  obtain ⟨a64, h⟩ := lat_append.mp h
  obtain ⟨a32, h⟩ := lat_append.mp h
  obtain ⟨am, h⟩ := lat_append.mp h
  obtain ⟨-, h⟩ := lat_append.mp h
  obtain ⟨-, h⟩ := seg h
  obtain ⟨p6, h⟩ := segl h
  obtain ⟨s11, h⟩ := seg h
  obtain ⟨p7, h⟩ := segl h
  obtain ⟨s12, h⟩ := seg h
  obtain ⟨p8, h⟩ := segl h
  obtain ⟨s13, h⟩ := seg h
  obtain ⟨p28, h⟩ := segl h
  obtain ⟨s14, h⟩ := seg h
  obtain ⟨hh, -⟩ := lat_append.mp h
  have p9 : off (lid n 9) = _ := (segl hh).1
  have h28 := hins 28 (by decide) (by decide)
  have e10 : itemsLen [Item.ins (mov32rr rax r10), .ins (alu32ri32 .and rax 0x3F)] =
      (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length := by simp [itemsLen, Item.len]
  have e11 : itemsLen [Item.ins (test32ri32 r10 0x40), jc .e (lid n 7), .ins (movsxd r12 r12)] =
      (test32ri32 r10 0x40).length + 6 + (movsxd r12 r12).length := by simp [itemsLen, Item.len]; omega
  have e12 : itemsLen [Item.ins (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0), .ins (mov64mr rdx 0 r12)] =
      (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0).length + (mov64mr rdx 0 r12).length := by simp [itemsLen, Item.len]
  have e13 : itemsLen [Item.ins (alu64ri32 .add rsi 1)] = (alu64ri32 .add rsi 1).length := by simp [itemsLen, Item.len]
  have e9 : itemsLen [Item.ins (movsxd r13 r14)] = (movsxd r13 r14).length := by simp [itemsLen, Item.len]
  rw [e10, ← Nat.add_assoc] at a64 a32 am p6
  have h6 := hins 6 (by decide) (by decide)
  refine ⟨off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length, {
    spill := s1
    entry := s2
    l0 := p0
    fetch := s3
    l27 := p27
    index := s4
    l26 := p26
    meter := ⟨s5, s6, s7, p3, hins 1 (by decide) (by decide), hins 2 (by decide) (by decide), hins 3 (by decide) (by decide),
      hins 9 (by decide) (by decide), hins 10 (by decide) (by decide), h17⟩
    decode := ⟨s8, p4, s9, by rw [p5, e9], s10, hins 4 (by decide) (by decide), hins 5 (by decide) (by decide)⟩
    start := rfl
    alu64 := a64
    alu32 := a32
    mem := am
    next := ⟨s11, by rw [p7, e11]; simp only [← Nat.add_assoc], s12, by rw [p8, e12, ← Nat.add_assoc], s13, by rw [p28, e13], s14,
      hins 0 (by decide) (by decide), hins 7 (by decide) (by decide), h17⟩
    room := by omega
    halt := ⟨midEnd mid, by rw [p9]; exact hh⟩
    inside := hins }⟩

#trjitt_verify_axioms coreAt_of_lat

end Trjitt.Backend.X64ColdSim
