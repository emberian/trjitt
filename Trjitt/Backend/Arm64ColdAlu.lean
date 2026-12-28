import Trjitt.Backend.Arm64ColdDecode

/-!
# Dispatch and arithmetic of the ARM64 cold stepper

`cases_run` takes the host from the head of a group of cases to the body of the case whose tag is in `x14`, or past the group.
`alu64_out` runs the case of a 64-bit operation: it ends at the store-back label with the guest's result in `x10`, or at a division
label exactly when `evalAlu64` has no value.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.X64ColdSim (tag64 tag32 Is32 AluFields aluEval)
open Trjitt.Backend.X64OpSimDivMacro (isZero isM1 isMin divVal divOp eval_div)
open Trjitt.Backend.Arm64OpSimDiv (sdiv_ofInt srem_ofInt urem_msub)
open Trjitt.Backend.Arm64OpSimAlu (mod64_eq)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {G : Regs} {M : Memory} {s t : ArmState}

/-! ## Dispatch -/

theorem tag_imm (b : UInt8) : (zeroExtend 64 (BitVec.ofNat 12 b.toNat) : BitVec 64) = byteR b := by
  apply BitVec.eq_of_toNat_eq
  have := b.toNat_lt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  omega

theorem byteR_inj {a b : UInt8} (h : byteR a = byteR b) : a = b := by
  apply UInt8.toNat_inj.mp
  have := congrArg BitVec.toNat h
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec] at this
  omega

theorem cases_run (tag : UInt8) (l : List Case) : ∀ {c k : Nat} {t : ArmState}, LAt base img T n k (casesL n c l) → On base img k ⟨G, noF, M⟩ t → G 14#5 = byteR tag →
    Go t (fun t' => match l.find? (fun x => x.tag == tag) with
      | some x => ∃ kb, On base img kb ⟨G, noF, M⟩ t' ∧ LAt base img T n kb (x.body ++ [bTo x.done])
      | none => On base img (k + len (casesL n c l)) ⟨G, noF, M⟩ t') := by
  induction l with
  | nil => intro c k t _ h _; exact .refl h
  | cons x l ih =>
    intro c k t C h hg
    have C' := C
    rw [casesL, lat_append] at C
    obtain ⟨C1, C2⟩ := C
    unfold caseL at C1
    rw [lat_append, show x.body ++ [bTo x.done, L.lab c] = (x.body ++ [bTo x.done]) ++ [.lab c] by simp, lat_append] at C1
    obtain ⟨⟨c0, c1, -⟩, c2, c3, -⟩ := C1
    have hl : len (caseL n c x.tag x.body x.done) = 2 + len (x.body ++ [bTo x.done]) := by
      unfold caseL
      rw [show x.body ++ [bTo x.done, L.lab c] = (x.body ++ [bTo x.done]) ++ [.lab c] by simp, len_append, len_append]
      show 2 + (_ + 0) = _; rw [Nat.add_zero]
    have e2 : k + len [.al, .w (cmpI 14#5 (BitVec.ofNat 12 x.tag.toNat)).op, bc Cond.ne (lid n c)] = k + 2 := rfl
    rw [e2] at c2 c3
    have hcmp : evalJcc64 .ne (.ofBitVec (G 14#5)) (.ofBitVec (zeroExtend 64 (BitVec.ofNat 12 x.tag.toNat))) = !decide (tag = x.tag) := by
      rw [jcc_ne, tag_imm]
      exact congrArg (! ·) (decide_eq_decide.mpr ⟨fun h => byteR_inj (hg.symm.trans h), fun h => by rw [← h]; exact hg⟩)
    refine Go.trans (h.run (T := T) (n := n) [cmpI 14#5 (BitVec.ofNat 12 x.tag.toNat)] ⟨c0, trivial⟩ ⟨trivial, trivial⟩) fun u hu => ?_
    rw [List.find?_cons]
    by_cases ht : tag = x.tag
    · rw [show (x.tag == tag) = true by simp [ht]]
      exact (hu.no c1 (congrArg some (hcmp.trans (by simp [ht])))).mono fun u2 hu2 => ⟨k + 2, hu2.forget, c2⟩
    · rw [show (x.tag == tag) = false by simp [Ne.symm ht]]
      refine Go.trans (hu.yes c1 (congrArg some (hcmp.trans (by simp [ht])))) fun u2 hu2 => ?_
      rw [c3, show k + 2 + len (x.body ++ [bTo x.done]) = k + len (caseL n c x.tag x.body x.done) by rw [hl]; omega] at hu2
      refine (ih C2 hu2.forget hg).mono fun u3 hu3 => ?_
      rw [casesL, len_append, ← Nat.add_assoc]
      exact hu3

/-- A case that only computes. -/
theorem straight (is : List I) {k : Nat} {done : UInt32} (h : On base img k ⟨G, noF, M⟩ t) (C : LAt base img T n k (ws is ++ [bTo done])) (hp : pre is ⟨G, noF, M⟩) :
    Go t (On base img (T done) ⟨(exec is ⟨G, noF, M⟩).G, noF, (exec is ⟨G, noF, M⟩).M⟩) := by
  obtain ⟨c1, c2⟩ := lat_append.mp C
  rw [ws_len] at c2
  exact Go.trans (h.run is c1 hp) fun u hu => (hu.b c2.1).mono fun u2 hu2 => hu2.forget

/-! ## Arithmetic -/

/-- What a case may change. -/
abbrev caseRegs : List (BitVec 5) := [10#5, 11#5, 13#5]

/-- The end of an arithmetic case: at `st` with a value in `x10` that the shared end turns into the result, or at a trap. -/
def OutC (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (st z v : UInt32) (G : Regs) (M : Memory) (fin : BitVec 64 → BitVec 64) (r : Option UInt64) (t : ArmState) : Prop :=
  match r with
  | some u => ∃ G', On base img (T st) ⟨G', noF, M⟩ t ∧ fin (G' 10#5) = u.toBitVec ∧ Same caseRegs G G'
  | none => ∃ G', (On base img (T z) ⟨G', noF, M⟩ t ∨ On base img (T v) ⟨G', noF, M⟩ t) ∧ Same caseRegs G G'

/-- What the decoder leaves for an arithmetic case. -/
structure AluIn (imm : Bool) (x y : UInt64) (G : Regs) : Prop where
  dst  : G 10#5 = x.toBitVec
  rhs  : G 11#5 = y.toBitVec
  zext : imm = true → G 9#5 = (zext32 y).toBitVec
  form : (evalUbfx64 (.ofBitVec (G 5#5)) 7 1).toBitVec = if imm then 0#64 else 1#64

theorem zero_iff (y : UInt64) : y.toBitVec = 0#64 ↔ y = 0 := ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => by rw [h]; rfl⟩

/-- An unsigned 64-bit division. -/
theorem udiv64_out (q : Bool) {k : Nat} {st z v : UInt32} {S : BitVec 5} {x y : UInt64} (hS : S = 11#5 ∨ S = 9#5) (hx : G 10#5 = x.toBitVec) (hy : G S = y.toBitVec)
    (h : On base img k ⟨G, noF, M⟩ t) (c1 : FixIs base img k (encodeCbz64 S 0#19) fixupCbz64 (T z))
    (c2 : LAt base img T n (k + 1) (ws (if q then [udivR 10#5 10#5 S (by rcases hS with rfl | rfl <;> decide)] else
      [udivR 13#5 10#5 S (by rcases hS with rfl | rfl <;> decide), msubR 10#5 13#5 S 10#5 (by rcases hS with rfl | rfl <;> decide)]) ++ [bTo st])) :
    Go t (OutC base img T st z v G M id (if y == 0 then none else some (if q then x / y else x % y))) := by
  have hS31 : S ≠ 31#5 := by rcases hS with rfl | rfl <;> decide
  by_cases h0 : y = 0
  · refine (h.zero c1 (hy.trans ((zero_iff y).mpr h0)) hS31).mono fun u hu => ?_
    subst h0
    exact ⟨_, .inl hu, .refl _ _⟩
  · have hne : y.toBitVec ≠ 0#64 := fun e => h0 ((zero_iff y).mp e)
    rw [show (y == 0) = false by simpa using h0]
    refine Go.trans (h.nonzero c1 (fun e => hne (hy.symm.trans e)) hS31) fun u hu => ?_
    cases q with
    | true =>
      refine (straight _ hu c2 ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨_, hu2, ?_, by same⟩
      show (if G S = 0#64 then 0#64 else G 10#5 / G S) = _
      rw [hx, hy, ite_eq_right hne]; rfl
    | false =>
      refine (straight _ hu c2 ⟨trivial, trivial, trivial⟩).mono fun u2 hu2 => ⟨_, hu2, ?_, by same⟩
      have e : up G 13#5 (if G S = 0#64 then 0#64 else G 10#5 / G S) S = y.toBitVec := by
        rw [up_ne _ _ (by rcases hS with rfl | rfl <;> decide)]; exact hy
      show G 10#5 - (if G S = 0#64 then 0#64 else G 10#5 / G S) * (up G 13#5 (if G S = 0#64 then 0#64 else G 10#5 / G S) S) = _
      rw [e, hx, hy, ite_eq_right hne]
      exact urem_msub _ _

/-- The guards of a signed 64-bit division: to the traps, or on to word `k + 6`. -/
theorem guard64 {k : Nat} {z v : UInt32} {x y : UInt64} (hx : G 10#5 = x.toBitVec) (hy : G 11#5 = y.toBitVec) (h : On base img k ⟨G, noF, M⟩ t)
    (C : LAt base img T n k (sdiv64L z v)) :
    Go t (fun t' => ∃ G', Same [13#5] G G' ∧ if y = 0 then On base img (T z) ⟨G', noF, M⟩ t' else
      if isMin false x && isM1 false y then On base img (T v) ⟨G', noF, M⟩ t' else On base img (k + 6) ⟨G', noF, M⟩ t') := by
  pieces [sdiv64L] at C
  obtain ⟨c1, c2, c3, c4, c5⟩ := C
  by_cases h0 : y = 0
  · refine (h.zero c1.1 (hy.trans ((zero_iff y).mpr h0))).mono fun u hu => ⟨_, .refl _ _, ?_⟩
    rw [ite_eq_left h0]; exact hu
  refine Go.trans (h.nonzero c1.1 (fun e => h0 ((zero_iff y).mp (hy.symm.trans e)))) fun u1 hu1 => ?_
  refine Go.trans (hu1.run _ c2 ⟨trivial, trivial⟩) fun u2 hu2 => ?_
  have hm : (y.toBitVec = -1#64) ↔ isM1 false y = true := by
    show _ ↔ (y == 0xFFFFFFFFFFFFFFFF) = true
    rw [beq_iff_eq]
    exact ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => by rw [h]; rfl⟩
  by_cases h1 : isM1 false y = true
  · have b1 : (!decide (G 11#5 = -1#64)) = false := by rw [hy, decide_eq_true (hm.mpr h1)]; rfl
    refine Go.trans (hu2.skip (n := 4) (by decide) c3.1 (congrArg some b1)) fun u3 hu3 => ?_
    refine Go.trans (hu3.run _ c4 ⟨trivial, trivial, trivial⟩) fun u4 hu4 => ?_
    have hn : (x.toBitVec = 0x8000000000000000#64) ↔ isMin false x = true := by
      show _ ↔ (x == 0x8000000000000000) = true
      rw [beq_iff_eq]
      exact ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => by rw [h]; rfl⟩
    have b2 : evalJcc64 .eq (.ofBitVec (G 10#5)) (.ofBitVec (BitVec.partInstall ((3#2 : BitVec 2) ++ 0b0000#4).toNat 16 0x8000#16 0#64)) = isMin false x := by
      rw [jcc_eq', hx, show BitVec.partInstall ((3#2 : BitVec 2) ++ 0b0000#4).toNat 16 0x8000#16 0#64 = 0x8000000000000000#64 by decide]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hn
    cases h2 : isMin false x with
    | true =>
      refine (hu4.yes c5.1 (congrArg some (b2.trans h2))).mono fun u5 hu5 => ⟨hu5.sy.G, by same, ?_⟩
      rw [ite_eq_right h0, h1]; exact hu5.forget
    | false =>
      refine (hu4.no c5.1 (congrArg some (b2.trans h2))).mono fun u5 hu5 => ⟨hu5.sy.G, by same, ?_⟩
      rw [ite_eq_right h0]; exact hu5.forget
  · have b1 : (!decide (G 11#5 = -1#64)) = true := by rw [hy, decide_eq_false (fun e => h1 (hm.mp e))]; rfl
    refine (hu2.skip (n := 4) (by decide) c3.1 (congrArg some b1)).mono fun u3 hu3 => ⟨hu3.sy.G, .refl _ _, ?_⟩
    rw [ite_eq_right h0, ite_eq_right (by simp [h1])]; exact hu3.forget

/-- A signed 64-bit division behind its guards. -/
theorem sdiv64_out (q : Bool) {k : Nat} {st z v : UInt32} {x y : UInt64} (hx : G 10#5 = x.toBitVec) (hy : G 11#5 = y.toBitVec) (h : On base img k ⟨G, noF, M⟩ t)
    (C : LAt base img T n k ((sdiv64L z v ++ ws (if q then [sdivR 10#5 10#5 11#5] else [sdivR 13#5 10#5 11#5, msubR 10#5 13#5 11#5 10#5])) ++ [bTo st])) :
    Go t (OutC base img T st z v G M id (if isZero false y || (true && isMin false x && isM1 false y) then none else some (divVal false true q x y))) := by
  rw [List.append_assoc] at C
  obtain ⟨c1, c2⟩ := lat_append.mp C
  refine Go.trans (guard64 hx hy h c1) fun u ⟨G1, hs, hu⟩ => ?_
  by_cases h0 : y = 0
  · rw [ite_eq_left h0] at hu
    rw [show (isZero false y || (true && isMin false x && isM1 false y)) = true by subst h0; rfl]
    exact .refl ⟨G1, .inl hu, hs.mono (by decide)⟩
  rw [ite_eq_right h0] at hu
  have hne : y.toBitVec ≠ 0#64 := fun e => h0 ((zero_iff y).mp e)
  rw [show isZero false y = false from by show (y == 0) = false; simpa using h0, Bool.false_or, Bool.true_and]
  cases h1 : isMin false x && isM1 false y with
  | true =>
    rw [h1] at hu
    exact .refl ⟨G1, .inr hu, hs.mono (by decide)⟩
  | false =>
    rw [h1] at hu
    have hx1 : G1 10#5 = x.toBitVec := (hs _ (by decide)).trans hx
    have hy1 : G1 11#5 = y.toBitVec := (hs _ (by decide)).trans hy
    have hs' := hs.mono (S' := caseRegs) (by decide)
    cases q with
    | true =>
      refine (straight _ hu c2 ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨_, hu2, ?_, hs'.trans (by same)⟩
      show (if G1 11#5 = 0#64 then 0#64 else BitVec.sdiv (G1 10#5) (G1 11#5)) = _
      rw [hx1, hy1, ite_eq_right hne]; exact sdiv_ofInt _ _
    | false =>
      refine (straight _ hu c2 ⟨trivial, trivial, trivial⟩).mono fun u2 hu2 => ⟨_, hu2, ?_, hs'.trans (by same)⟩
      show G1 10#5 - (if G1 11#5 = 0#64 then 0#64 else BitVec.sdiv (G1 10#5) (G1 11#5)) * G1 11#5 = _
      rw [hx1, hy1, ite_eq_right hne]; exact srem_ofInt _ _

/-- The words of a 64-bit operation that cannot trap. -/
def seq64 : AluOp → List I
  | .add => [addR 10#5 10#5 11#5] | .sub => [subR 10#5 10#5 11#5] | .mul => [mulR 10#5 10#5 11#5] | .or => [orrR 10#5 10#5 11#5]
  | .and => [andR 10#5 10#5 11#5] | .lsh => [lslR 10#5 10#5 11#5] | .rsh => [lsrR 10#5 10#5 11#5] | .neg => [negR 10#5 10#5]
  | .xor => [eorR 10#5 10#5 11#5] | .mov => [movR 10#5 11#5] | .arsh => [asrR 10#5 10#5 11#5] | .shmul => [smulhR 10#5 10#5 11#5]
  | .hor64 => [lslI 13#5 9#5 32, orrR 10#5 10#5 13#5]
  | .uhmul => [ubfx 13#5 5#5 7 1, cmpI 13#5 0#12, csel 11#5 9#5 11#5 Cond.eq, umulhR 10#5 10#5 11#5]
  | _ => []

/-- Operations with one word sequence and no trap. -/
def simple64 : AluOp → Bool
  | .div | .mod | .sdiv | .smod => false
  | _ => true

theorem seq64_val (ver : Version) (imm : Bool) {op : AluOp} (hop : simple64 op = true) (hh : op = .hor64 → imm = true) (hsub : op = .sub → (imm && ver.swapSubImm) = false)
    {x y : UInt64} (hA : AluIn imm x y G) : ∃ u, evalAlu64 ver op imm x y = some u ∧ (exec (seq64 op) ⟨G, noF, M⟩).G 10#5 = u.toBitVec := by
  obtain ⟨hx, hy, hz, hf⟩ := hA
  cases op <;> simp only [simple64, Bool.false_eq_true] at hop
  case add => exact ⟨_, rfl, by show G 10#5 + G 11#5 = _; rw [hx, hy]; rfl⟩
  case sub => exact ⟨x - y, by simp only [evalAlu64, hsub rfl]; rfl, by show G 10#5 - G 11#5 = _; rw [hx, hy]; rfl⟩
  case mul => exact ⟨_, rfl, by show G 10#5 * G 11#5 = _; rw [hx, hy]; rfl⟩
  case or => exact ⟨_, rfl, by show G 10#5 ||| G 11#5 = _; rw [hx, hy]; rfl⟩
  case and => exact ⟨_, rfl, by show G 10#5 &&& G 11#5 = _; rw [hx, hy]; rfl⟩
  case xor => exact ⟨_, rfl, by show G 10#5 ^^^ G 11#5 = _; rw [hx, hy]; rfl⟩
  case mov => exact ⟨_, rfl, hy⟩
  case neg => exact ⟨_, rfl, by show 0#64 - G 10#5 = _; rw [hx]; rfl⟩
  case lsh => exact ⟨_, rfl, by show G 10#5 <<< ((G 11#5).toNat % 64) = _; rw [hx, hy, uint64_shl_and63_toBitVec, mod64_eq]⟩
  case rsh => exact ⟨_, rfl, by show G 10#5 >>> ((G 11#5).toNat % 64) = _; rw [hx, hy, uint64_shr_and63_toBitVec, mod64_eq]⟩
  case arsh => exact ⟨_, rfl, by show BitVec.sshiftRight (G 10#5) ((G 11#5).toNat % 64) = _; rw [hx, hy, arsh64_toBitVec, mod64_eq]⟩
  case shmul => exact ⟨_, rfl, by show BitVec.ofInt 64 ((G 10#5).toInt * (G 11#5).toInt / (2 ^ 64 : Int)) = _; rw [hx, hy]; rfl⟩
  case hor64 => exact ⟨_, rfl, by show G 10#5 ||| (G 9#5 <<< 32) = _; rw [hx, hz (hh rfl)]; rfl⟩
  case uhmul =>
    have h1 : evalJcc64 .eq (.ofBitVec (evalUbfx64 (.ofBitVec (G 5#5)) 7 1).toBitVec) (.ofBitVec (zeroExtend 64 0#12)) = imm := by
      rw [jcc_eq', hf]; cases imm <;> decide
    refine ⟨_, rfl, ?_⟩
    show BitVec.ofNat 64 ((G 10#5).toNat * (if some (evalJcc64 .eq (.ofBitVec (evalUbfx64 (.ofBitVec (G 5#5)) 7 1).toBitVec) (.ofBitVec (zeroExtend 64 0#12))) = some true
      then G 9#5 else G 11#5).toNat / 2 ^ 64) = _
    rw [h1, hx]
    cases imm with
    | true => rw [ite_eq_left rfl, hz rfl]; rfl
    | false => rw [ite_eq_right (by decide), hy]; rfl

/-- **A 64-bit operation, from the head of its group.** -/
theorem alu64_out (ver : Version) (imm : Bool) (op : AluOp) (hh : op = .hor64 → imm = true) {k : Nat} {st z v : UInt32} {x y : UInt64} (hA : AluIn imm x y G)
    (h : On base img k ⟨G, noF, M⟩ t) (h14 : G 14#5 = byteR (tag64 ver imm op)) (C : LAt base img T n k (casesL n 28 (alu64 st z v))) :
    Go t (OutC base img T st z v G M id (evalAlu64 ver op imm x y)) := by
  refine Go.trans (cases_run _ _ C h h14) fun u hu => ?_
  have hx := hA.dst
  have hy := hA.rhs
  -- the straight cases
  have go : ∀ {is : List I}, is = seq64 op → simple64 op = true → (op = .sub → (imm && ver.swapSubImm) = false) → pre is ⟨G, noF, M⟩ → (exec is ⟨G, noF, M⟩).M = M →
      Same caseRegs G (exec is ⟨G, noF, M⟩).G → (∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (ws is ++ [bTo st])) →
      Go u (OutC base img T st z v G M id (evalAlu64 ver op imm x y)) := by
    rintro is rfl hs hsub hp hM hS ⟨kb, hu, C⟩
    obtain ⟨w, e, hv⟩ := seq64_val (M := M) ver imm hs hh hsub hA
    rw [e]
    refine (straight _ hu C hp).mono fun u2 hu2 => ⟨_, ?_, hv, hS⟩
    rwa [hM] at hu2
  cases op
  case add => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case mul => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case or => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case and => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case lsh => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case rsh => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case neg => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case xor => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case mov => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case arsh => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case hor64 => exact go rfl rfl (by simp) ⟨trivial, trivial, trivial⟩ rfl (by same) hu
  case uhmul => exact go rfl rfl (by simp) ⟨trivial, trivial, rfl, trivial, trivial⟩ rfl (by same) hu
  case shmul => exact go rfl rfl (by simp) ⟨trivial, trivial⟩ rfl (by same) hu
  case sub =>
    cases hsw : imm && ver.swapSubImm with
    | false =>
      simp only [tag64, hsw] at hu
      exact go rfl rfl (fun _ => hsw) ⟨trivial, trivial⟩ rfl (by same) hu
    | true =>
      simp only [tag64, hsw] at hu
      obtain ⟨kb, hu, C⟩ : ∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (ws [subR 10#5 11#5 10#5] ++ [bTo st]) := hu
      simp only [evalAlu64, hsw]
      exact (straight _ hu C ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨_, hu2, by show G 11#5 - G 10#5 = _; rw [hx, hy]; rfl, by same⟩
  case div =>
    cases hsw : imm && ver.enablePqr with
    | false =>
      simp only [tag64, hsw] at hu
      obtain ⟨kb, hu, C⟩ : ∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (cz 11#5 z :: (ws [udivR 10#5 10#5 11#5] ++ [bTo st])) := hu
      simp only [evalAlu64, hsw]
      exact udiv64_out true (.inl rfl) hx hy hu C.1 C.2
    | true =>
      simp only [tag64, hsw] at hu
      obtain ⟨kb, hu, C⟩ : ∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (cz 9#5 z :: (ws [udivR 10#5 10#5 9#5] ++ [bTo st])) := hu
      simp only [evalAlu64, hsw]
      exact udiv64_out true (.inr rfl) hx (hA.zext (by simp only [Bool.and_eq_true] at hsw; exact hsw.1)) hu C.1 C.2
  case mod =>
    cases hsw : imm && ver.enablePqr with
    | false =>
      simp only [tag64, hsw] at hu
      obtain ⟨kb, hu, C⟩ : ∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (cz 11#5 z :: (ws [udivR 13#5 10#5 11#5, msubR 10#5 13#5 11#5 10#5] ++ [bTo st])) := hu
      simp only [evalAlu64, hsw]
      exact udiv64_out false (.inl rfl) hx hy hu C.1 C.2
    | true =>
      simp only [tag64, hsw] at hu
      obtain ⟨kb, hu, C⟩ : ∃ kb, On base img kb ⟨G, noF, M⟩ u ∧ LAt base img T n kb (cz 9#5 z :: (ws [udivR 13#5 10#5 9#5, msubR 10#5 13#5 9#5 10#5] ++ [bTo st])) := hu
      simp only [evalAlu64, hsw]
      exact udiv64_out false (.inr rfl) hx (hA.zext (by simp only [Bool.and_eq_true] at hsw; exact hsw.1)) hu C.1 C.2
  case sdiv =>
    obtain ⟨kb, hu, C⟩ := hu
    have e := eval_div ver false true true imm x y (by simp)
    rw [show evalAlu64 ver .sdiv imm x y = _ from e]
    exact sdiv64_out true hx hy hu C
  case smod =>
    obtain ⟨kb, hu, C⟩ := hu
    have e := eval_div ver false true false imm x y (by simp)
    rw [show evalAlu64 ver .smod imm x y = _ from e]
    exact sdiv64_out false hx hy hu C

#trjitt_verify_axioms alu64_out

end

end Trjitt.Backend.Arm64Cold
