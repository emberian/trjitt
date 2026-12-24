-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeForms

/-!
# What the notes on the code of paths are worth

`isNd_sound`: what is accepted as the value of a node is its value. `testsCond_sound`, `tests_sound`: what a jump shows.
`farOk_sound`: a load from where the accounts or a program's data are mapped gives the value of its node.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

section
variable {Ps : Array Prog} {D : Dag} {M : Mem} {T : Nat → UInt64}

theorem isRef_sound (hV : Values Ps D M T) {a : Nat} {x : Sx} (h : isRef D a x = true) : x.eval M T = T a := by
  simp only [isRef, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨h1, rfl⟩
  · rfl
  · exact (hV.const a h1).symm

theorem refsTo_sound (hV : Values Ps D M T) {a : Nat} {x : Sx} (h : x ∈ refsTo D a) : x.eval M T = T a := by
  refine isRef_sound hV ?_
  unfold refsTo at h
  rcases List.mem_cons.mp h with rfl | h
  · simp [isRef]
  · split at h
    · rename_i hc
      rcases List.mem_cons.mp h with rfl | h
      · simp [isRef, hc]
      · cases h
    · cases h

theorem strip_eval (x : Sx) : x.strip.eval M T = x.eval M T := by
  induction x with
  | alu w imm op a b ha hb => simp only [Sx.strip, Sx.eval, ha, hb]; cases imm <;> cases w <;> cases op <;> rfl
  | endian e a ha => simp only [Sx.strip, Sx.eval, ha]
  | _ => rfl

theorem isOp1_sound (hV : Values Ps D M T) {o : FissionOp} {x : Sx} (h : isOp1 D o x = true) : x.eval M T = opVal M T o := by
  unfold isOp1 at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  · rename_i op a b w32 imm o x y
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, h | ⟨⟨hc, h1⟩, h2⟩⟩ := h
    · have e1 := isRef_sound hV h.1
      have e2 := isRef_sound hV h.2
      simp only [Sx.eval, opVal, e1, e2]
      cases op <;> simp only [aluOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h0 <;> obtain ⟨rfl, rfl⟩ := h0 <;> cases imm <;> rfl
    · have e1 := isRef_sound hV h1
      have e2 := isRef_sound hV h2
      simp only [Sx.eval, opVal, e1, e2]
      cases op <;> simp only [commutes, Bool.false_eq_true] at hc <;> simp only [aluOf, Option.some.injEq, Prod.mk.injEq] at h0 <;> obtain ⟨rfl, rfl⟩ := h0
      · exact UInt64.add_comm _ _
      · exact UInt64.mul_comm _ _
      · exact UInt64.or_comm _ _
      · exact UInt64.and_comm _ _
      · exact UInt64.xor_comm _ _
  · rename_i op a e x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Sx.eval, opVal, isRef_sound hV h.2]
    cases op <;> simp only [endianOf, reduceCtorEq, Option.some.injEq] at h <;> first | exact h.1.elim | (obtain ⟨rfl, -⟩ := h; rfl)
  · simp only [Sx.eval, opVal, isRef_sound hV h]; rfl
  · simp only [Sx.eval, opVal, isRef_sound hV h]; rfl
  · cases h

/-- `cmp8` compared with 0, as a comparison of the words. -/
theorem asWords_sound (hV : Values Ps D M T) {op : BinOp} {a b p q : Nat} (h : asWords D op a b = some (p, q)) : op.eval (T a) (T b) = op.eval (T p) (T q) := by
  unfold asWords at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    split at h
    · rename_i p' q' hn
      cases h
      have ha := hV.node _ h5
      rw [hn, show D.nc + (a - D.nc) = a by omega] at ha
      have hb : T b = 0 := by
        rw [hV.const b h2]
        have : b < D.consts.size := h2
        simpa [Array.getD_eq_getD_getElem?, this] using h3
      have ha : T a = cmp8From (T p) (T q) 0 8 := ha
      rw [ha, hb]
      have := cmp8_zero (T p) (T q)
      rcases h1 with rfl | rfl
      · simp only [BinOp.eval, this]
      · simp only [BinOp.eval, bne, this]
    · cases h
  · cases h

theorem isBoolOp_sound (hV : Values Ps D M T) {op : BinOp} {a b : Nat} {x : Sx} (h : isBoolOp D op a b x = true) : x.eval M T = op.eval (T a) (T b) := by
  unfold isBoolOp at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, hp, q, hq, h | ⟨rfl, rfl⟩⟩ := h
    · rw [boolOf_sound h, refsTo_sound hV hp, refsTo_sound hV hq]
    · rw [cmp8Of_eval, refsTo_sound hV hp, refsTo_sound hV hq]
  · split at h
    · rename_i p q hw
      simp only [List.any_eq_true, beq_iff_eq] at h
      obtain ⟨p', hp, q', hq, h⟩ := h
      rw [boolOf_sound h, refsTo_sound hV hp, refsTo_sound hV hq, asWords_sound hV hw]
    · cases h

theorem small_word {n : Nat} (h : n < 2 ^ 32) : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)

/-- What a derivation gives: a bump from 1 on, and 1500 units for every bump tried. -/
theorem derive_units {c : CallSpec} {n : Nat} {find : Bool} (hd : c.derive = some (find, n)) {r : Nat × UInt64 × Array UInt64} (h : callVal Ps T c = some r) :
    r.1.toUInt64 = if find then (256 - r.2.1) * 1500 else 1500 := by
  unfold callVal CallSpec.eval at h
  rw [hd] at h
  dsimp only at h
  unfold deriveWords at h
  cases find with
  | true =>
    simp only [ite_true] at h ⊢
    split at h
    · rename_i k d _
      split at h
      · rename_i hk
        cases h
        have h1 : SvmSyscalls.pdaUnits.toNat = 1500 := by decide
        dsimp only
        rw [h1]
        have e2 : (256 - (255 - k).toUInt64 : UInt64) = (k + 1).toUInt64 := by
          apply UInt64.toNat.inj
          rw [sub_nat, small_word (by omega), small_word (by omega), show (256 : UInt64).toNat = 256 from rfl]
          omega
        have e3 : (1500 : UInt64) = (1500 : Nat).toUInt64 := rfl
        rw [e2, e3, Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, ← UInt64.ofNat_mul, Nat.mul_comm]
      · cases h
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · cases h; rfl
    · cases h

/-- **The value of a node.** `hC`: the call that a derivation's units belong to was made. -/
theorem isNd_sound (hV : Values Ps D M T) {n : Nd} {x : Sx} (hC : ∀ k i, n = .res k i → (Fact.called i).Holds Ps D T) (h : isNd D n x = true) : x.eval M T = ndVal Ps D M T n := by
  unfold isNd at h
  split at h
  · rename_i o
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact isOp1_sound hV h
    · split at h
      · rw [← strip_eval, isBoolOp_sound hV h]; rfl
      · cases h
  · rename_i A B
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [← strip_eval, h.2, sameSum_eval hV.const h.1.1 h.1.2]; rfl
  · rename_i k i
    obtain ⟨c, r, h1, h2⟩ := hC k i rfl
    split at h
    · rename_i c' hc
      rw [h1] at hc; cases hc
      have hi : D.nc + i < D.nc + D.nds.size ∨ ¬ i < D.nds.size := by omega
      split at h
      · rename_i n' hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        have hu := derive_units (Ps := Ps) (T := T) hd h2
        rw [ite_eq_left rfl] at hu
        simp only [ndVal, h1, h2, Nat.lt_irrefl, ite_false, hu]
        rw [← strip_eval, h]
        have hb : T (D.nc + i) = r.2.1 := by
          have hi : i < D.nds.size := by
            rcases Nat.lt_or_ge i D.nds.size with h | h
            · exact h
            · rw [getElem!_neg D.nds i (by omega)] at h1; cases h1
          rw [hV.node i hi, h1]; simp only [ndVal, h2]
        show (256 - T (D.nc + i)) * 1500 = _
        rw [hb]
      · rename_i n' hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hu := derive_units (Ps := Ps) (T := T) hd h2
        simp only [Bool.false_eq_true, ite_false] at hu
        simp only [ndVal, h1, h2, Nat.lt_irrefl, ite_false, hu]; rfl
      · cases h
    · cases h
  · cases h

/-! ## Tests -/

theorem leaves_sound {op : BinOp} {pol : Bool} {c : JmpCond} {sw : Bool} (h : (c, sw) ∈ leaves op pol) (a b : UInt64) {t : Bool}
    (hn : evalJcc64 c (if sw then b else a) (if sw then a else b) = t) : (op.eval a b != 0) = (pol ^^ t) := by
  cases op <;> cases pol <;> cases sw <;> simp [leaves] at h <;> subst h <;> subst hn <;>
    simp only [BinOp.eval, bit_ne, evalJcc64, Bool.false_eq_true, ite_true, ite_false, Bool.false_xor, Bool.true_xor] <;>
    first
      | rfl
      | (simp only [← decide_not, ge_iff_le, gt_iff_lt, UInt64.not_lt, UInt64.not_le, Int64.not_lt, Int64.not_le]; done)
      | exact BEq.comm
      | exact (Bool.not_not _).symm
      | (rw [bne, Bool.not_not]; exact BEq.comm)
      | (rw [bne, bne]; exact congrArg _ BEq.comm)
      | (rw [bne]; exact congrArg _ BEq.comm)

/-- **The jump of a test**: taken when the value is not as it should be, and only then. -/
theorem testsCond_sound (hV : Values Ps D M T) {a : Nat} {pol : Bool} {c : JmpCond} {x y : Sx} (h : testsCond D a pol c x y = true) {t : Bool}
    (hn : evalJcc64 c (x.eval M T) (y.eval M T) = t) : (T a != 0) = (pol ^^ t) := by
  unfold testsCond at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, rfl⟩, rfl⟩ | ⟨h2, h3⟩
  · rw [isRef_sound hV h1] at hn
    subst hn
    cases pol <;> simp [evalJcc64, Sx.eval, bne]
  · have hd := hV.node _ h2.2
    rw [show D.nc + (a - D.nc) = a by omega] at hd
    split at h3
    · rename_i op p q e
      rw [e] at hd
      have hd : T a = op.eval (T p) (T q) := hd
      rw [hd]
      rw [List.any_eq_true] at h3
      obtain ⟨⟨c', sw⟩, hm, h4⟩ := h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨rfl, h5⟩ := h4
      have key : ∀ p' q' : Nat, op.eval (T p) (T q) = op.eval (T p') (T q') → (if sw then isRef D p' y && isRef D q' x else isRef D p' x && isRef D q' y) = true → (op.eval (T p) (T q) != 0) = (pol ^^ t) := fun p' q' e h5 => by
        rw [e]
        refine leaves_sound hm (T p') (T q') ?_
        cases sw <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.and_eq_true] at h5 ⊢ <;>
          rw [isRef_sound hV h5.1, isRef_sound hV h5.2] at hn <;> exact hn
      cases hw : asWords D op p q with
      | none => rw [hw] at h5; exact key p q rfl h5
      | some r => rw [hw] at h5; exact key r.1 r.2 (asWords_sound hV hw) h5
    · cases h3

theorem isLess_sound (hV : Values Ps D M T) {a : Nat} {b : UInt64} {x : Sx} (h : isLess D a b x = true) : x.eval M T = T a - b := by
  unfold isLess at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · rename_i imm p c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, rfl⟩ := h
      simp only [Sx.eval, isRef_sound hV h1]; cases imm <;> rfl
    · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [isRef_sound hV h.1, h.2]; simp

theorem dataOk_get {p : Nat} {P : Prog} (h : dataOk Ps p = true) (hP : Ps[p]? = some P) : p < 56 ∧ P.ro.size ≤ 2 ^ 24 ∧ (dataBase P).toNat ≤ 2 ^ 40 := by
  unfold dataOk at h
  rw [Bool.and_eq_true, hP] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

/-- **What going on behind a test shows.** -/
theorem tests_sound (hV : Values Ps D M T) {f : Fact} {c : JmpCond} {x y : Sx} (h : tests Ps D f c x y = true) (hn : evalJcc64 c (x.eval M T) (y.eval M T) = false) : f.Holds Ps D T := by
  unfold tests at h
  split at h
  · rename_i a pol
    have := testsCond_sound hV h hn
    simpa [Fact.Holds] using this
  · rename_i a b z
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hz⟩, h⟩ := h
    show T a - T b ≤ T z
    have hx : x.eval M T = T a - T b := by
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · rename_i imm p q
          rw [Bool.and_eq_true] at h
          simp only [Sx.eval, isRef_sound hV h.1, isRef_sound hV h.2]; cases imm <;> rfl
        · cases h
      · rw [Bool.and_eq_true] at h
        rw [isRef_sound hV h.1, ← isRef_sound hV h.2]; simp [Sx.eval]
    rw [hx, isRef_sound hV hz] at hn
    simpa [evalJcc64, UInt64.not_lt] using hn
  · rename_i i
    split at h
    · rename_i w a p e
      rw [Bool.and_eq_true] at h
      obtain ⟨hk, h⟩ := h
      split at h
      · rename_i P hP
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2, rfl⟩ := h
        rw [isLess_sound hV h1] at hn
        have hn : ¬ (T a - dataBase P > (P.ro.size - w.bytes.toNat).toUInt64) := of_decide_eq_false hn
        have hs := (dataOk_get hk hP).2
        have hle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hn)
        rw [small_word (by omega), sub_nat] at hle
        have h3 := (T a).toNat_lt
        have hb : dataBase P ≤ T a := UInt64.le_iff_toNat_le.mpr (by omega)
        refine ⟨w, a, p, P, readInput P.ro w (T a - dataBase P).toNat, e, hP, ?_⟩
        unfold dataAt
        dsimp only
        have : (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = dataBase P := rfl
        rw [this, ite_eq_left ⟨hb, by rw [UInt64.toNat_sub_of_le _ _ hb]; have := UInt64.le_iff_toNat_le.mp hb; omega⟩]
      · cases h
    · cases h
  · cases h


/-! ## Loads from outside of the stack -/

/-- The accounts' memory with the data of programs behind it. -/
def world (Ps : Array Prog) (M : Mem) : Mem := fun a =>
  if a < 200 * 2 ^ 24 then M a else match Ps[a / 2 ^ 24 - 200]? with | some P => P.ro.get! (a % 2 ^ 24) | none => 0

/-- What the machine reads from `accountsAt` on is that memory, wherever something is mapped. -/
def Mapped (cfg : AgaveConfig) (W : Mem) (m : GuestMem) : Prop :=
  ∀ w a v, a + w.bytes.toNat ≤ 2 ^ 32 → m.loadWithCfg cfg w (accountsAt + a.toUInt64) = some v → v = readM W a w

theorem sum_eval {x : Sx} (h : x.sum ≠ (none, 0)) : x.eval M T = (match x.sum.1 with | some k => T k | none => 0) + x.sum.2 := by
  generalize hx : x.sum = p at h ⊢
  unfold Sx.sum at hx
  split at hx <;> subst hx
  · simp [Sx.eval]
  · simp [Sx.eval]
  · rename_i imm k c; cases imm <;> rfl
  · rename_i imm c k; simp only [Sx.eval]; cases imm <;> exact UInt64.add_comm _ _
  · exact absurd rfl h

theorem staysIn_sound (hV : Values Ps D M T) {fs : List Fact} (hf : ∀ f ∈ fs, f.Holds Ps D T) {w : MemWidth} {a b : Nat} (h : staysIn D fs w a b = true) (_ha : a < 2 ^ 32) :
    a / 2 ^ 24 * 2 ^ 24 ≤ atx a (T b) ∧ atx a (T b) + w.bytes.toNat ≤ a / 2 ^ 24 * 2 ^ 24 + 2 ^ 24 ∧ (a.toUInt64 + T b) = (atx a (T b)).toUInt64 := by
  unfold staysIn at h
  rw [List.any_eq_true] at h
  obtain ⟨f, hm, h⟩ := h
  split at h
  · rename_i a' l s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1, h2⟩, h3⟩ := h
    have hw : T a' - T l ≤ T s := hf _ hm
    rw [hV.const l h1, hV.const s h2] at hw
    generalize D.consts.getD l 0 = L at *
    generalize D.consts.getD s 0 = S at *
    have hw := UInt64.le_iff_toNat_le.mp hw
    rw [sub_nat] at hw
    have e1 : ((a % 2 ^ 24).toUInt64).toNat = a % 2 ^ 24 := small_word (by omega)
    rw [UInt64.toNat_add, e1] at h3
    have t1 := (T a').toNat_lt; have t2 := L.toNat_lt
    have key : ((a % 2 ^ 24).toUInt64 + T a').toNat + w.bytes.toNat ≤ 2 ^ 24 := by rw [UInt64.toNat_add, e1]; omega
    unfold atx
    refine ⟨by omega, by omega, ?_⟩
    apply UInt64.toNat.inj
    have hp := width_pos w
    rw [UInt64.toNat_add, small_word _ha, small_word (by omega), UInt64.toNat_add, e1]
    rw [UInt64.toNat_add, e1] at key
    omega
  · cases h

theorem ndVal_ro {w : MemWidth} {a p : Nat} {P : Prog} (hP : Ps[p]? = some P) {v : UInt64} (h : dataAt P w (T a) = some v) : ndVal Ps D M T (.ro w a p) = v := by
  simp only [ndVal, hP, Option.bind_some, h]

/-- Loads by width: the last bytes of the space are not asked for. -/
theorem readAt {cfg : AgaveConfig} {W : Mem} {m : GuestMem} (hW : Mapped cfg W m) {w : MemWidth} {a : Nat} {v : UInt64} (hv : m.loadWithCfg cfg w (accountsAt + a.toUInt64) = some v)
    (ha : a + w.bytes.toNat ≤ 2 ^ 32) : v = readM W a w := hW w a v ha hv

/-- **A load by a note gives the value of its node.** `v`: what the machine loads from the address. -/
theorem farOk_sound (hV : Values Ps D M T) {fs : List Fact} (hf : ∀ f ∈ fs, f.Holds Ps D T) {cfg : AgaveConfig} {m : GuestMem} (hW : Mapped cfg (world Ps M) m) {i : Nat} (hi : i < D.nds.size)
    {w : MemWidth} {x : Option Nat × UInt64} (h : farOk Ps D fs i w x = true) :
    accountsAt ≤ (match x.1 with | some k => T k | none => 0) + x.2 ∧
      ∀ v, m.loadWithCfg cfg w ((match x.1 with | some k => T k | none => 0) + x.2) = some v → v = T (D.nc + i) := by
  have at_ : ∀ a : Nat, a < 2 ^ 32 → accountsAt ≤ accountsAt + a.toUInt64 := fun a ha => UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_add, small_word ha, show accountsAt.toNat = 0x400000000 from rfl]; omega)
  have hw8 := width_le w
  have hwp := width_pos w
  have low : ∀ a, a + w.bytes.toNat ≤ 200 * 2 ^ 24 → readM (world Ps M) a w = readM M a w := fun a ha =>
    WordIs.eq (WordIs.trans_bytes (readM_is _ a w) fun j hj => by unfold world; rw [ite_eq_left (by omega)]) (readM_is M a w)
  rw [hV.node i hi]
  unfold farOk at h
  split at h
  · rename_i w' a c hn
    rw [decide_eq_true_eq] at h
    obtain ⟨rfl, h1, rfl⟩ := h
    rw [hn]
    dsimp only
    rw [UInt64.zero_add]
    exact ⟨at_ a (by omega), fun v hv => by rw [hW w a v (by omega) hv, low a (by omega)]; rfl⟩
  · rename_i w' a b b' c hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl, h1, rfl⟩, h2⟩ := h
    obtain ⟨g1, g2, g3⟩ := staysIn_sound hV hf h2 (by omega)
    rw [hn]
    dsimp only
    have e : T b + (accountsAt + a.toUInt64) = accountsAt + (atx a (T b)).toUInt64 := by rw [← g3, UInt64.add_comm, UInt64.add_assoc]
    rw [e]
    exact ⟨at_ _ (by omega), fun v hv => by rw [hW w _ v (by omega) hv, low _ (by omega)]; rfl⟩
  · rename_i w' a p a' c hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩ := h
    split at h3
    · rename_i P hP
      rw [decide_eq_true_eq] at h3
      obtain ⟨w2, a2, p2, P2, v2, q1, q2, q3⟩ := hf _ (by simpa using h1)
      rw [hn] at q1; cases q1
      rw [hP] at q2; cases q2
      obtain ⟨k1, k2, k3⟩ := dataOk_get h2 hP
      unfold dataAt at q3
      dsimp only at q3
      rw [show (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = dataBase P from rfl] at q3
      split at q3
      · rename_i hc
        cases q3
        rw [hn]
        have q4 : dataAt P w (T a) = some (readInput P.ro w (T a - dataBase P).toNat) := by
          unfold dataAt; dsimp only
          rw [show (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = dataBase P from rfl, ite_eq_left hc]
        have e : T a + c = accountsAt + (dataSlot p + (T a - dataBase P).toNat).toUInt64 := by
          have : (dataSlot p + (T a - dataBase P).toNat).toUInt64 = (dataSlot p).toUInt64 + (T a - dataBase P) := by
            apply UInt64.toNat.inj
            have := (T a - dataBase P).toNat_lt
            unfold dataSlot at *
            rw [UInt64.toNat_add, small_word (by omega), small_word (by omega)]; omega
          rw [this, h3]
          apply UInt64.toBitVec_inj.mp
          simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
          generalize (T a).toBitVec = p1; generalize accountsAt.toBitVec = p2; generalize (dataSlot p).toUInt64.toBitVec = p3; generalize (dataBase P).toBitVec = p4
          simp only [BitVec.sub_eq_add_neg]
          ac_rfl
        dsimp only
        rw [e]
        have hd : dataSlot p + (T a - dataBase P).toNat + w.bytes.toNat ≤ dataSlot p + 2 ^ 24 := by omega
        have hs : dataSlot p + 2 ^ 24 ≤ 2 ^ 32 := by unfold dataSlot; omega
        generalize (T a - dataBase P).toNat = o at hc hd q4 ⊢
        have hr : readM (world Ps M) (dataSlot p + o) w = readInput P.ro w o :=
          WordIs.eq (WordIs.trans_bytes (readM_is _ _ w) fun j hj => by
            unfold world
            have h1 : ¬ dataSlot p + o + j < 200 * 2 ^ 24 := by unfold dataSlot; omega
            have h2 : (dataSlot p + o + j) / 2 ^ 24 - 200 = p := by unfold dataSlot; omega
            have h3 : (dataSlot p + o + j) % 2 ^ 24 = o + j := by unfold dataSlot; omega
            rw [ite_eq_right h1, h2, h3, hP]) (readInput_is P.ro w o)
        refine ⟨at_ _ (by omega), fun v hv => ?_⟩
        rw [ndVal_ro hP q4]
        have := readAt hW hv (by omega)
        rw [this, hr]
      · cases q3
    · cases h3
  · cases h
end
end Trjitt.Decompile.TapeCode
