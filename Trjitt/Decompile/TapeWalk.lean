import Trjitt.Decompile.TapeStep

/-!
# The code of a tape, checked

The allocator that writes a tape's code is not proved. It says beside the code, in a list of `Act`s, what each piece is for:
an instruction to follow (`step`), a register that now holds the value of an operation (`bind`), a jump out that tests a guard
(`test`), the end (`stop`). `walk` follows the instructions of the verified program and believes none of it. `walk_sound`: a run
of the program that ends well with `r0 = 1` has passed every guard `walk` saw tested, and ends in the state `walk` ends in.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-! ### The formulas -/

theorem bit_word (b : Bool) : bit b = if b then 1 else 0 := by cases b <;> rfl

/-- The top bit of a word. -/
def top (x : UInt64) : Bool := decide (2 ^ 63 ≤ x.toNat)

theorem top_shift (x : UInt64) : (x >>> (63 &&& 63) : UInt64) = bit (top x) := by
  apply UInt64.toNat.inj
  have h := x.toNat_lt
  rw [UInt64.toNat_shiftRight, show ((63 &&& 63 : UInt64).toNat % 64) = 63 from rfl, Nat.shiftRight_eq_div_pow, bit_word]
  unfold top
  by_cases g : 2 ^ 63 ≤ x.toNat
  · rw [decide_eq_true g]; show _ = 1; omega
  · rw [decide_eq_false g]; show _ = 0; omega

theorem top_msb (x : UInt64) : top x = x.toBitVec.msb := by
  rw [BitVec.msb_eq_decide]; rfl

theorem top_xor (x y : UInt64) : top (x ^^^ y) = (top x ^^ top y) := by simp only [top_msb, UInt64.toBitVec_xor, BitVec.msb_xor]
theorem top_and (x y : UInt64) : top (x &&& y) = (top x && top y) := by simp only [top_msb, UInt64.toBitVec_and, BitVec.msb_and]
theorem top_or (x y : UInt64) : top (x ||| y) = (top x || top y) := by simp only [top_msb, UInt64.toBitVec_or, BitVec.msb_or]

theorem sub_nat (a b : UInt64) : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
  rw [UInt64.toNat_sub]; congr 1; omega

theorem bne_dec (x y : UInt64) : (x != y) = decide (x.toNat ≠ y.toNat) := by
  by_cases h : x = y
  · subst h; simp
  · have g : x.toNat ≠ y.toNat := fun e => h (UInt64.toNat.inj e)
    rw [bne_iff_ne.mpr h, decide_eq_true g]

theorem neZero_val (x : UInt64) : ((x ||| (0 - x)) >>> (63 &&& 63) : UInt64) = bit (x != 0) := by
  rw [top_shift, top_or]
  congr 1
  have h := x.toNat_lt
  have h0 : (0 - x).toNat = (2 ^ 64 - x.toNat) % 2 ^ 64 := by rw [sub_nat]; simp
  rw [bne_dec]
  unfold top
  rw [← Bool.decide_or, decide_eq_decide, h0]
  show _ ↔ x.toNat ≠ 0
  omega

theorem lt_top (a b : UInt64) : decide (a < b) = ((top (a - b)) ^^ ((top a ^^ top b) && (top (a - b) ^^ top b))) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hs := sub_nat a b
  rw [show decide (a < b) = decide (a.toNat < b.toNat) from decide_eq_decide.mpr UInt64.lt_iff_toNat_lt]
  unfold top
  by_cases h1 : 2 ^ 63 ≤ a.toNat <;> by_cases h2 : 2 ^ 63 ≤ b.toNat <;> by_cases h3 : a.toNat < b.toNat <;> by_cases h4 : 2 ^ 63 ≤ (a - b).toNat <;>
    simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.xor_self, Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.and_self, Bool.true_and, Bool.false_and] <;> omega

theorem ltu_val (a b : UInt64) : (((a - b) ^^^ ((a ^^^ b) &&& ((a - b) ^^^ b))) >>> (63 &&& 63) : UInt64) = bit (a < b) := by
  rw [top_shift, top_xor, top_and, top_xor, top_xor, ← lt_top]

theorem lts_val (a b : UInt64) : (((a - b) ^^^ ((a ^^^ b) &&& ((a - b) ^^^ a))) >>> (63 &&& 63) : UInt64) = bit (evalJcc64 .slt a b) := by
  rw [top_shift, top_xor, top_and, top_xor, top_xor]
  congr 1
  have h : evalJcc64 .slt a b = a.toBitVec.slt b.toBitVec := rfl
  rw [h, BitVec.slt_eq_ult, ← top_msb, ← top_msb, show a.toBitVec.ult b.toBitVec = decide (a < b) from rfl, lt_top]
  cases top a <;> cases top b <;> cases top (a - b) <;> rfl

theorem flip_val (b : Bool) : (bit b ^^^ 1 : UInt64) = bit (!b) := by cases b <;> rfl

theorem xor_ne (p q : UInt64) : ((p ^^^ q : UInt64) != 0) = (p != q) := by
  by_cases h : p = q
  · subst h; simp
  · rw [bne_iff_ne.mpr h, bne_iff_ne]
    exact fun e => h (UInt64.xor_eq_zero_iff.mp e)

section
variable {t : FissionTape} {M : Mem} {T : Nat → UInt64}

theorem neZero_eval (x : Sx) : (neZero x).eval M T = bit (x.eval M T != 0) := neZero_val _

theorem flip_eval {x : Sx} {b : Bool} (h : x.eval M T = bit b) : (flip x).eval M T = bit (!b) := by
  show (x.eval M T ^^^ 1 : UInt64) = _
  rw [h, flip_val]

theorem boolOf_sound {op : BinOp} {a b x : Sx} (h : boolOf op a b = some x) : x.eval M T = op.eval (a.eval M T) (b.eval M T) := by
  have hd : ((if b = .lit 0 then a else .alu false false .xor a b : Sx).eval M T != 0) = (a.eval M T != b.eval M T) := by
    split
    · rename_i e; subst e; rfl
    · show ((a.eval M T ^^^ b.eval M T : UInt64) != 0) = _
      exact xor_ne _ _
  cases op <;> simp only [boolOf, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · rw [flip_eval (neZero_eval _), hd]; simp only [BinOp.eval, bne, Bool.not_not]
  · rw [neZero_eval, hd]; rfl
  · exact ltu_val _ _
  · rw [flip_eval (b := decide (b.eval M T < a.eval M T)) (ltu_val _ _)]
    simp only [BinOp.eval]
    congr 1
    generalize a.eval M T = p; generalize b.eval M T = q
    simp only [← decide_not, UInt64.not_lt]
  · exact lts_val _ _
  · rw [flip_eval (b := evalJcc64 .slt (b.eval M T) (a.eval M T)) (lts_val _ _)]
    simp only [BinOp.eval, evalJcc64]
    congr 1
    simp only [← decide_not, Int64.not_lt]
  · rw [neZero_eval]; rfl

theorem isRef_sound (hV : Values t M T) {a : Nat} {x : Sx} (h : isRef t a x = true) : x.eval M T = T a := by
  simp only [isRef, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨h1, rfl⟩
  · rfl
  · exact (hV.const a h1).symm

theorem isOp1_sound (hV : Values t M T) {o : FissionOp} {x : Sx} (h : isOp1 t o x = true) : x.eval M T = opVal M T o := by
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
  · exact isRef_sound hV h
  · cases h

theorem strip_eval (x : Sx) : x.strip.eval M T = x.eval M T := by
  induction x with
  | alu w imm op a b ha hb => simp only [Sx.strip, Sx.eval, ha, hb]; cases imm <;> cases w <;> cases op <;> rfl
  | endian e a ha => simp only [Sx.strip, Sx.eval, ha]
  | cond c a b ha hb => simp only [Sx.strip, Sx.eval, ha, hb]
  | _ => rfl

theorem refsTo_sound (hV : Values t M T) {a : Nat} {x : Sx} (h : x ∈ refsTo t a) : x.eval M T = T a := by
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

theorem isOp_sound (hV : Values t M T) {o : FissionOp} {x : Sx} (h : isOp t o x = true) : x.eval M T = opVal M T o := by
  unfold isOp at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact isOp1_sound hV h
  · split at h
    · rename_i op a b
      unfold isBoolOp at h
      rw [List.any_eq_true] at h
      obtain ⟨p, hp, h⟩ := h
      rw [List.any_eq_true] at h
      obtain ⟨q, hq, h⟩ := h
      have h := eq_of_beq h
      rw [← strip_eval, boolOf_sound h, refsTo_sound hV hp, refsTo_sound hV hq]
      rfl
    · cases h

theorem leaves_sound {op : BinOp} {pol : Bool} {c : JmpCond} {sw : Bool} (h : (c, sw) ∈ leaves op pol) (a b : UInt64)
    (hn : evalJcc64 c (if sw then b else a) (if sw then a else b) = false) : (op.eval a b != 0) = pol := by
  cases op <;> cases pol <;> cases sw <;> simp [leaves] at h <;> subst h <;>
    simp only [BinOp.eval, bit_ne, evalJcc64, Bool.false_eq_true, ite_true, ite_false] at hn ⊢ <;>
    first
      | exact hn
      | (simpa [UInt64.not_lt, UInt64.not_le, Int64.not_lt, Int64.not_le] using hn)
      | (simp at hn ⊢; exact hn.symm)
      | (simp at hn ⊢; exact fun e => hn e.symm)

theorem tests_sound (hV : Values t M T) {i : Nat} {c : JmpCond} {x y : Sx} (h : tests t i c x y = true)
    (hn : evalJcc64 c (x.eval M T) (y.eval M T) = false) : Passed T t.ops[i]! := by
  unfold tests at h
  split at h
  · rename_i a pol e0
    rw [e0]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    show (T a != 0) = pol
    rcases h with ⟨⟨h1, rfl⟩, rfl⟩ | ⟨⟨h1, h2⟩, h3⟩
    · rw [isRef_sound hV h1] at hn
      cases pol <;> simpa [evalJcc64, Sx.eval] using hn
    · have hd := hV.op _ h2
      rw [show t.consts.size + (a - t.consts.size) = a by omega] at hd
      split at h3
      · rename_i op p q e
        rw [e] at hd
        rw [hd]
        rw [List.any_eq_true] at h3
        obtain ⟨⟨c', sw⟩, hm, h4⟩ := h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        obtain ⟨rfl, h5⟩ := h4
        refine leaves_sound hm (T p) (T q) ?_
        cases sw <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.and_eq_true] at h5 ⊢ <;>
          rw [isRef_sound hV h5.1, isRef_sound hV h5.2] at hn <;> exact hn
      · cases h3
  · rename_i a b z e0
    rw [e0]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hz⟩, h⟩ := h
    show T a - T b ≤ T z
    have hx : x.eval M T = T a - T b := by
      have plain : ∀ x, isRef t a x = true → isRef t b (.lit 0) = true → x.eval M T = T a - T b := fun x h1 h2 => by
        rw [isRef_sound hV h1, ← isRef_sound hV h2]; simp [Sx.eval]
      split at h
      · rename_i imm p q
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · simp only [Sx.eval, isRef_sound hV h.1, isRef_sound hV h.2]; cases imm <;> rfl
        · exact plain _ h.1 h.2
      · simp only [Bool.and_eq_true] at h; exact plain _ h.1 h.2
    rw [hx, isRef_sound hV hz] at hn
    simpa [evalJcc64, UInt64.not_lt] using hn
  · cases h

end

/-! ## The walk -/

section
variable {prog : VerifiedProgram} {sys : SyscallHandler} {t : FissionTape} {M : Mem} {T : Nat → UInt64} {fail : Nat} {σ : SSt} {s : VmState}

/-- What a register holds, said another way. -/
theorem Holds.rename (h : Holds M T σ s) {r : Reg} (hr : r.toNat < 10) {x : Sx} (hx : s.getReg r = x.eval M T) : Holds M T (σ.set r (some x)) s where
  nregs := h.nregs
  sregs := by simp [SSt.set, h.sregs]
  regs := fun q y hy => by
    by_cases e : q = r
    · subst e
      simp only [SSt.reg, SSt.set, hr, ite_true, Array.getD_eq_getD_getElem?] at hy
      rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [h.sregs]; exact hr)] at hy
      simp only [Option.getD_some, Option.some.injEq] at hy
      rw [hx, hy]
    · have ne : r.toNat ≠ q.toNat := fun c => e (UInt8.toNat_inj.mp c.symm)
      exact h.regs q y (by simpa [SSt.reg, SSt.set, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne ne] using hy)
  r10 := h.r10
  frames := h.frames
  base := h.base
  size := h.size
  wr := h.wr
  frame := h.frame

/-- A run that ends well with 1 in `r0`. -/
def Wins (prog : VerifiedProgram) (sys : SyscallHandler) (n : Nat) (s sF : VmState) : Prop :=
  runFuel prog sys n s = .halt .ok sF ∧ sF.getReg 0 = 1

theorem Wins.goes {n : Nat} {s sF : VmState} (h : Wins prog sys n s sF) {P : VmState → Prop} (g : Goes prog sys s P) :
    ∃ m s', n = m + 1 ∧ P s' ∧ Wins prog sys m s' sF := by
  obtain ⟨h1, h2⟩ := h
  cases n with
  | zero => simp [runFuel] at h1
  | succ m =>
    rw [runFuel] at h1
    rcases g with ⟨c, s', e, hc⟩ | ⟨s', e, hp⟩
    · rw [e] at h1
      simp only [StepOutcome.halt.injEq] at h1
      exact absurd h1.1 hc
    · rw [e] at h1
      exact ⟨m, s', rfl, hp, h1, h2⟩

/-- `mov64 r0, v; exit` ends the run, with `v` in `r0` and the memory as it was. -/
theorem ends_run (hver : prog.version = .v0) (hgap : prog.cfg.enableStackFrameGaps = false) {n : Nat} {sF : VmState} {v : Int32}
    (h : Holds M T σ s) (he : endsWith prog s.pc v = true) (hw : Wins prog sys n s sF) :
    sext32To64 v = 1 ∧ Holds M T (σ.set 0 (some (.lit (sext32To64 v)))) sF := by
  simp only [endsWith, Bool.and_eq_true, decide_eq_true_eq] at he
  have g := sstep_sound (sys := sys) (σ' := σ.set 0 (some (.lit (sext32To64 v)))) hver hgap h he.1 (by simp [sstep])
  obtain ⟨m, s1, -, ⟨h1, h2⟩, w1⟩ := hw.goes g
  obtain ⟨w1, w2⟩ := w1
  cases m with
  | zero => simp [runFuel] at w1
  | succ m =>
    rw [runFuel] at w1
    unfold stepInsn at w1
    split at w1
    · rename_i s' hs
      split at hs
      · simp only [StepOutcome.halt.injEq] at hs w1; rw [← hs.1] at w1; cases w1.1
      split at hs
      · simp only [StepOutcome.halt.injEq] at hs w1; rw [← hs.1] at w1; cases w1.1
      rw [h2, show s.pc + (Insn.alu64Imm .mov 0 v).slots = s.pc + 1 from rfl, he.2] at hs
      simp only [h1.frames, List.size_toArray, List.length_nil, Nat.lt_irrefl, ite_false, StepOutcome.halt.injEq] at hs w1
      obtain ⟨-, rfl⟩ := hs
      obtain ⟨-, rfl⟩ := w1
      have hF : Holds M T (σ.set 0 (some (.lit (sext32To64 v)))) { s1 with pc := s.pc + 1, cu := s1.cu - 1, frames := #[] } := ⟨h1.1, h1.2, h1.3, h1.4, rfl, h1.6, h1.7, h1.8, h1.9⟩
      refine ⟨?_, hF⟩
      have h0 := hF.regs 0 (.lit (sext32To64 v)) (by simp [SSt.reg, SSt.set, Array.getD_eq_getD_getElem?, h.sregs])
      rw [w2] at h0
      exact h0.symm
    · rename_i s' hs
      split at hs
      · cases hs
      split at hs
      · cases hs
      rw [h2, show s.pc + (Insn.alu64Imm .mov 0 v).slots = s.pc + 1 from rfl, he.2] at hs
      simp [h1.frames] at hs

theorem jump_goes (h : Holds M T σ s) {q : Insn} (hi : prog.insns[s.pc]! = some q) {c : JmpCond} {x y : Sx} {to : Nat} (hj : jumpAt σ s.pc q = some (c, x, y, to)) :
    Goes prog sys s fun s' => Holds M T σ s' ∧ s'.pc = if evalJcc64 c (x.eval M T) (y.eval M T) then to else s.pc + 1 := by
  refine Goes.of_step hi fun h1 h2 => .inr ?_
  have keep : ∀ (pc : Nat) (cu : Int64), Holds M T σ { s with pc := pc, cu := cu } := fun pc cu => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩
  unfold stepInsn
  rw [ite_eq_right h1, ite_eq_right h2, hi]
  cases q <;> simp only [jumpAt, reduceCtorEq] at hj
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hj
    obtain ⟨x', hx, rfl, rfl, rfl, rfl⟩ := hj
    refine ⟨_, rfl, keep _ _, ?_⟩
    simp only [getReg_cu, h.regs _ _ hx, Sx.eval]; rfl
  · split at hj
    · rename_i x' y' hx hy
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hj
      refine ⟨_, rfl, keep _ _, ?_⟩
      simp only [getReg_cu, h.regs _ _ hx, h.regs _ _ hy]; rfl
    · cases hj

/-- **What the walk shows**: a run that ends well with `r0 = 1` has passed every guard on the list, and its last state is the
one the walk ends in. -/
theorem walk_sound (hver : prog.version = .v0) (hgap : prog.cfg.enableStackFrameGaps = false) (hV : Values t M T) (hf : endsWith prog fail 0 = true) :
    ∀ (as : List Act) (pc : Nat) (σ : SSt) (l : List Nat) (σF : SSt) (lF : List Nat), walk prog t fail as pc σ l = some (σF, lF) →
      ∀ (n : Nat) (s sF : VmState), s.pc = pc → Holds M T σ s → (∀ i ∈ l, Passed T t.ops[i]!) → Wins prog sys n s sF →
        (∀ i ∈ lF, Passed T t.ops[i]!) ∧ Holds M T (σF.set 0 (some (.lit 1))) sF := by
  intro as
  induction as with
  | nil => intro pc σ l σF lF h; cases h
  | cons a as ih =>
    intro pc σ l σF lF h n s sF hpc hs hl hw
    subst hpc
    cases a with
    | stop =>
      simp only [walk] at h
      split at h
      · rename_i he
        cases h
        obtain ⟨-, g⟩ := ends_run hver hgap hs he hw
        exact ⟨hl, g⟩
      · cases h
    | bind r i =>
      simp only [walk] at h
      split at h
      · rename_i x hx
        split at h
        · rename_i hc
          obtain ⟨h1, h2, h3⟩ := hc
          refine ih _ _ _ _ _ h n s sF rfl ?_ hl hw
          have e : x.eval M T = T (t.consts.size + i) := by rw [hV.op i h1]; exact isOp_sound hV h3
          exact hs.rename h2 ((hs.regs r x hx).trans e)
        · cases h
      · cases h
    | step =>
      simp only [walk] at h
      split at h
      · rename_i i hi
        split at h
        · rename_i σ' hσ
          obtain ⟨m, s1, -, ⟨h1, h2⟩, w⟩ := hw.goes (sstep_sound hver hgap hs hi hσ)
          exact ih _ _ _ _ _ h m s1 sF h2 h1 hl w
        · cases h
      · cases h
    | test i =>
      simp only [walk] at h
      split at h
      · rename_i q hq
        split at h
        · rename_i c x y to hj
          split at h
          · rename_i hc
            obtain ⟨rfl, ht⟩ := hc
            obtain ⟨m, s1, -, ⟨h1, h2⟩, w⟩ := hw.goes (jump_goes hs hq hj)
            cases hb : evalJcc64 c (x.eval M T) (y.eval M T) with
            | true =>
              rw [hb, ite_eq_left rfl] at h2
              obtain ⟨e, -⟩ := ends_run hver hgap h1 (by rw [h2]; exact hf) w
              exact absurd e (by decide)
            | false =>
              rw [hb] at h2
              refine ih _ _ _ _ _ h m s1 sF h2 h1 (fun j hj' => ?_) w
              rcases List.mem_cons.mp hj' with rfl | hj'
              · exact tests_sound hV ht hb
              · exact hl j hj'
          · cases h
        · cases h
      · cases h

end

#trjitt_verify_axioms walk_sound

end Trjitt.Decompile.TapeCode
