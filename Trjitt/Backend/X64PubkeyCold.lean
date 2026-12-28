import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64ColdPath
import Trjitt.Backend.X64PubkeySlowGuest
import Trjitt.Ir.MacroTails
import Trjitt.Ir.TargetIrWf

/-!
# A pubkey comparison on the cold path

The words of `pubkeyEqBranch` are the fifteen slots in front of its branch: eight loads, and arithmetic on temporaries. A guest that runs over
them cannot pay for the macro. `pubkey_sound`: it halts where the words do, out of compute or at the first load that faults.
-/

namespace Trjitt.Backend.X64ColdMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.ColdOp Trjitt.Backend.X64ColdSim Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64OpSimWinMacro (pkIdx pkAddr guest_pubkey guest_pubkey_fault)

set_option maxHeartbeats 1000000

/-! ## The tail, as a check -/

/-- What the check says: the keys are at `a + oa - 8` and `b + ob`. -/
structure PkTail (p : PackedIrProg) (pc : Nat) (a b : Reg) (oa ob : Int16) : Prop where
  first : ∃ ws t d, p.getSlot (pc + 3) = .fastWinLoad ws .b8 t a oa d
  second : ∃ ws t d x y, p.getSlot (pc + 1) = .fastWinLoad ws .b8 t b ob d ∧ p.getSlot (pc + 2) = .alu64Reg .xor x y ∧
    firstTemp x y t ≠ a ∧ firstTemp x y t ≠ b
  low   : -32760 ≤ oa.toInt
  slots : ∀ k, 1 ≤ k → k < 16 → pkSlotOk a b (oa.toInt - 8) ob.toInt k (p.getSlot (pc + k)) = true

theorem pkTailB_sound {p : PackedIrProg} {pc : Nat} (h : pkTailB p pc = true) : ∃ a b oa ob, PkTail p pc a b oa ob := by
  unfold pkTailB at h
  split at h
  · rename_i e1 e2 e3
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨_, _, _, _, ⟨_, _, _, e3⟩, ⟨_, _, _, _, _, e1, e2, h1, h2⟩, h3, fun k k1 k2 => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact h4 k (by omega)
  · cases h

theorem pkTailB_of_tail {p : PackedIrProg} {pc : Nat} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (h : TailOk p pc (.macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1)) : pkTailB p pc = true := by
  obtain ⟨-, a, b, tA, tB, x, y, tA', oa, ob, da, db, h1, h2, h3, h4, h5, ⟨h6, h7, -, -⟩, h8, h9⟩ := h
  have e : firstTemp x y tB = tA := by
    unfold firstTemp
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right (by simpa using Ne.symm h5)]
    · simp
  unfold pkTailB
  rw [h1, h2, h3]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, e]
  exact ⟨h6, h7, h8, fun k hk => h9 (k + 1) (by omega) (by omega)⟩

/-! ## The words -/

theorem wordsFrom_sound {p : PackedIrProg} : ∀ (n pc : Nat) {toks : List Token}, wordsFrom p pc n = some toks → WordsAt p pc toks ∧ toks.length = n
  | 0, _, _, h => by cases h; exact ⟨trivial, rfl⟩
  | n + 1, pc, toks, h => by
    unfold wordsFrom at h
    split at h
    · rename_i t e
      obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h2, h3⟩ := wordsFrom_sound n (pc + 1) h1
      refine ⟨⟨?_, e, h2⟩, by rw [List.length_cons, h3]⟩
      unfold decodeColdIrSlot at e
      split at e
      · cases e
      · omega
    · cases h

/-- Load `j` is word `k`. -/
theorem word_idx : ∀ k, k < 15 → ∀ r i, pkWord k = some (r, i) → 2 * i + r.toNat < 8 ∧ pkIdx (2 * i + r.toNat) = k ∧ i < 4 := by
  intro k hk r i h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  all_goals first | (cases h; done) | (cases h; decide)

theorem idx_word : ∀ j, j < 8 → pkIdx j < 13 ∧ pkWord (pkIdx j) = some (decide (j % 2 = 1), j / 2) := by decide

theorem idx_mono : ∀ i j, i < 8 → j < 8 → (i < j ↔ pkIdx i < pkIdx j) := by
  have : ∀ i : Fin 8, ∀ j : Fin 8, (i.val < j.val ↔ pkIdx i.val < pkIdx j.val) := by decide
  exact fun i j hi hj => this ⟨i, hi⟩ ⟨j, hj⟩

/-- What a slot of the comparison is to the stepper: a load of its word, or arithmetic that keeps both pointers. -/
inductive WordIs (p : PackedIrProg) (a b : Reg) (oa ob : Int) (k : Nat) (tok : Token) : Prop
  | load (t base : Reg) (off : Int16) (r : Bool) (i : Nat) (hw : pkWord k = some (r, i)) (ht : t.toNat < 11) (hb : base.toNat < 11) (h1 : t ≠ a)
      (h2 : t ≠ b) (hr : base = if r then b else a) (ho : off.toInt = (if r then ob else oa) + (8 * i : Nat))
      (he : encodeColdInsn p.version (.ldx .b8 t base off) = some tok)
  | alu (op : AluOp) (x y : Reg) (hw : pkWord k = none) (hop : op = .xor ∨ op = .or) (hx : x.toNat < 11) (hy : y.toNat < 11) (h1 : x ≠ a) (h2 : x ≠ b)
      (he : encodeColdInsn p.version (.alu64Reg op x y) = some tok)

section Words
variable {p : PackedIrProg} {pc : Nat} {a b : Reg} {oa ob : Int16}

/-- A slot behind the head. -/
theorem tail_is (hop : OperandWf p) (T : PkTail p pc a b oa ob) {k : Nat} (h1 : 1 ≤ k) (h2 : k < 15) {tok : Token} (lt : pc + k < p.numSlots)
    (dec : decodeColdIrSlot p (pc + k) false = .ok (1, some tok)) : WordIs p a b (oa.toInt - 8) ob.toInt k tok := by
  have hs := T.slots k h1 (by omega)
  have ho := hop _ lt
  unfold decodeColdIrSlot at dec
  rw [ite_eq_right (Nat.not_le.mpr lt)] at dec
  have ld : ∀ {t base : Reg} {off : Int16}, pkSlotOk a b (oa.toInt - 8) ob.toInt k (.ldx .b8 t base off) = true → t.toNat < 11 → base.toNat < 11 →
      encodeColdInsn p.version (.ldx .b8 t base off) = some tok → WordIs p a b (oa.toInt - 8) ob.toInt k tok := fun {t base off} h ht hb he => by
    unfold pkSlotOk at h
    dsimp only at h
    cases hw : pkWord k with
    | none => rw [hw] at h; cases h
    | some x =>
      obtain ⟨r, i⟩ := x
      rw [hw] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
      exact .load t base off r i hw ht hb h.1.1.1 h.1.1.2 h.1.2 h.2 he
  generalize p.getSlot (pc + k) = op at hs ho dec
  cases op with
  | fastWinLoad ws w t base off d =>
    cases w <;> first | (cases hs; done) | skip
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine ld (show pkSlotOk _ _ _ _ _ (.ldx .b8 t base off) = true from hs) (by omega) (by omega) ?_
    dsimp only at dec
    have e0 : Int16.ofInt off.toInt = off := Int16.ofInt_toInt _
    rw [e0, ite_eq_left (by simp)] at dec
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at dec
    exact dec.2
  | ldx w t base off =>
    cases w <;> first | (cases hs; done) | skip
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    refine ld hs (by omega) (by omega) ?_
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at dec
    exact dec.2
  | alu64Reg op x y =>
    simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at dec
    have key : op = .xor ∨ op = .or := by
      revert hs; cases op <;> first | exact fun _ => .inl rfl | exact fun _ => .inr rfl | (intro h; cases h)
    have hs' : (pkWord k).isNone = true ∧ x ≠ a ∧ x ≠ b := by
      rcases key with rfl | rfl <;> simp [pkSlotOk] at hs <;> simp [hs]
    exact .alu op x y (Option.isNone_iff_eq_none.mp hs'.1) key (by omega) (by omega) hs'.2.1 hs'.2.2 dec.2
  | jcc64Imm =>
    have : k = 15 := by simpa [pkSlotOk] using hs
    omega
  | _ => cases hs

theorem decode_pubkey (lt : pc < p.numSlots) {r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : p.getSlot pc = .macroOp .pubkeyEqBranch 16 0 0 r0 r1 r2 r3 a0 a1) : decodeColdIrSlot p pc false =
      match p.getSlot (pc + 1), p.getSlot (pc + 2), p.getSlot (pc + 3) with
      | .fastWinLoad _ .b8 other _ _ _, .alu64Reg .xor x y, .fastWinLoad _ .b8 _ base off _ =>
        let dst := if x == other then y else x
        let first := Int16.ofInt (off.toInt - 8)
        if first.toInt == off.toInt - 8 then .ok (1, encodeColdInsn p.version (.ldx .b8 dst base first))
        else .ok (16, none)
      | _, _, _ => .ok (16, none) := by
  unfold decodeColdIrSlot
  rw [ite_eq_right (by omega), hs]
  rfl

/-- The head's own word is its first load. -/
theorem head_is (hw : PackedIrWf p) (hop : OperandWf p) (T : PkTail p pc a b oa ob) {r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : p.getSlot pc = .macroOp .pubkeyEqBranch 16 0 0 r0 r1 r2 r3 a0 a1) (lt : pc < p.numSlots) {tok : Token}
    (dec : decodeColdIrSlot p pc false = .ok (1, some tok)) : WordIs p a b (oa.toInt - 8) ob.toInt 0 tok := by
  obtain ⟨ws, t, d, e3⟩ := T.first
  obtain ⟨ws', t', d', x, y, e1, e2, h1, h2⟩ := T.second
  have o2 := hop _ (slot_ne_lt hw (k := pc + 2) (by rw [e2]; simp))
  have o3 := hop _ (slot_ne_lt hw (k := pc + 3) (by rw [e3]; simp))
  rw [e2] at o2; rw [e3] at o3
  simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at o2 o3
  have low := T.low
  have hi := oa.toInt_lt
  have e0 : (Int16.ofInt (oa.toInt - 8)).toInt = oa.toInt - 8 := Int16.toInt_ofInt_of_le (by omega) (by omega)
  rw [decode_pubkey lt hs, e1, e2, e3] at dec
  dsimp only at dec
  rw [ite_eq_left (by rw [e0]; simp)] at dec
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at dec
  refine .load (firstTemp x y t') a (Int16.ofInt (oa.toInt - 8)) false 0 rfl ?_ (by omega) h1 h2 rfl (by rw [e0]; simp) dec
  unfold firstTemp; split <;> omega

/-! ## The run -/

/-- The run has gone over `n` words without a fault. -/
structure Over (p : PackedIrProg) (vm0 : VmState) (a b : Reg) (n : Nat) (s : PackedIrState) : Prop where
  mem  : s.vm.mem = vm0.mem
  regA : s.vm.getReg a = vm0.getReg a
  regB : s.vm.getReg b = vm0.getReg b
  cold : s.coldMidBlock = false
  pc   : s.vm.pc = vm0.pc + n
  cu   : s.vm.cu.toInt = vm0.cu.toInt - n

/-- The address of load `j`. -/
abbrev keyAddr (vm0 : VmState) (a b : Reg) (oa ob : Int) (j : Nat) : UInt64 := pkAddr (vm0.getReg a + sextInt64 oa) (vm0.getReg b + sextInt64 ob) j

/-- **One word**: over it, or a fault at its load. -/
theorem word_step (sys : SyscallHandler) {vm0 : VmState} {o1 o2 : Int} {k : Nat} (hk : k < 15) {tok : Token} (h : WordIs p a b o1 o2 k tok)
    {s : PackedIrState} (S : Over p vm0 a b k s) (hz : ¬ s.vm.cu ≤ 0) :
    ((∀ j, j < 8 → pkIdx j = k → vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 j) ≠ none) ∧
      ∃ s', stepToken p sys tok s false = .cont s' ∧ Over p vm0 a b (k + 1) s') ∨
    ∃ j, j < 8 ∧ pkIdx j = k ∧ vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 j) = none ∧
      ∃ vm, stepToken p sys tok s false = .halt .accessViolation vm ∧ vm.pc = vm0.pc + k ∧ vm.cu.toInt = vm0.cu.toInt - (k + 1 : Nat) := by
  obtain ⟨c1, c2⟩ := cu_step hz
  have cont : ∀ {d : Reg} {v : UInt64} {s' : PackedIrState}, d ≠ a → d ≠ b → s'.coldMidBlock = false →
      s'.vm = { s.vm.setReg d v with cu := s.vm.cu - 1, pc := s.vm.pc + 1 } → Over p vm0 a b (k + 1) s' := fun {d v s'} h1 h2 hc e => by
    refine ⟨by rw [e]; exact S.mem, ?_, ?_, hc, by rw [e]; show s.vm.pc + 1 = _; rw [S.pc]; omega, by rw [e]; show (s.vm.cu - 1).toInt = _; rw [c1, S.cu]; omega⟩
    · rw [e]; exact (vmState_getReg_setReg_ne s.vm d a v (Ne.symm h1)).trans S.regA
    · rw [e]; exact (vmState_getReg_setReg_ne s.vm d b v (Ne.symm h2)).trans S.regB
  cases h with
  | load t base off r i hw ht hb h1 h2 hr ho he =>
    obtain ⟨j8, jk, i4⟩ := word_idx k hk r i hw
    have ea : s.vm.getReg base + sextInt64 off.toInt = keyAddr vm0 a b o1 o2 (2 * i + r.toNat) := by
      rw [ho, sextInt64_add_nat, ← UInt64.add_assoc]
      unfold keyAddr pkAddr
      cases r with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
        rw [hr, S.regA, ite_eq_left (by simp), show (2 * i + false.toNat) / 2 = i by simp]
      | true =>
        simp only [↓reduceIte] at hr ⊢
        rw [hr, S.regB, ite_eq_right (by simp [Nat.add_mod]), show (2 * i + true.toNat) / 2 = i by simp; omega]
    have one : ∀ j, j < 8 → pkIdx j = k → j = 2 * i + r.toNat := fun j hj e => by
      have m1 := idx_mono j (2 * i + r.toNat) hj j8
      have m2 := idx_mono (2 * i + r.toNat) j j8 hj
      omega
    rw [ldx_word sys ht hb he S.cold hz, S.mem, ea]
    cases hl : vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 (2 * i + r.toNat)) with
    | none => exact .inr ⟨_, j8, jk, hl, _, rfl, S.pc, by show (s.vm.cu - 1).toInt = _; rw [c1, S.cu]; omega⟩
    | some v => exact .inl ⟨fun j hj e => by rw [one j hj e, hl]; simp, _, rfl, cont (d := t) (v := v) h1 h2 rfl rfl⟩
  | alu op x y hw hop hx hy h1 h2 he =>
    refine .inl ⟨fun j hj e => ?_, ?_⟩
    · have := (idx_word j hj).2
      rw [e, hw] at this; cases this
    · have hr : FitsNibbles (.alu64Reg op x y) := RegsIn.fits (i := .alu64Reg op x y) ⟨hx, hy⟩ he
      rw [token_step p sys tok S.cold hz, decode_encodeColdInsn _ _ hr he]
      rcases hop with rfl | rfl
      · exact ⟨_, rfl, cont (d := x) (v := s.vm.getReg x ^^^ s.vm.getReg y) h1 h2 rfl rfl⟩
      · exact ⟨_, rfl, cont (d := x) (v := s.vm.getReg x ||| s.vm.getReg y) h1 h2 rfl rfl⟩

/-- Where a guest that cannot pay for the comparison halts: at the first load that faults, or out of compute. -/
def Stops (p : PackedIrProg) (vm0 : VmState) (a b : Reg) (o1 o2 : Int) (code : ExitCode) (vm : VmState) : Prop :=
  (∃ j, j < 8 ∧ (pkIdx j : Int) < vm0.cu.toInt ∧ (∀ i, i < j → vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 i) ≠ none) ∧
    vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 j) = none ∧ code = .accessViolation ∧ vm.pc = vm0.pc + pkIdx j ∧
    vm.cu.toInt = vm0.cu.toInt - (pkIdx j + 1 : Nat)) ∨
  ((∀ j, j < 8 → (pkIdx j : Int) < vm0.cu.toInt → vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 j) ≠ none) ∧
    code = .outOfCompute ∧ vm.pc = vm0.pc + vm0.cu.toInt.toNat ∧ vm.cu.toInt = 0)

theorem run_stops (sys : SyscallHandler) {vm0 : VmState} {o1 o2 : Int}
    (hword : ∀ k, k < 15 → ∀ tok, decodeColdIrSlot p (vm0.pc + k) false = .ok (1, some tok) → WordIs p a b o1 o2 k tok) :
    ∀ (E : List Token) (k : Nat) (s : PackedIrState), WordsAt p (vm0.pc + k) E → k + E.length ≤ 15 → Over p vm0 a b k s → 0 ≤ s.vm.cu.toInt →
      s.vm.cu.toInt ≤ E.length → (∀ j, j < 8 → pkIdx j < k → vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 j) ≠ none) →
      ∀ {code : ExitCode} {vm : VmState}, replay p sys E s = .halt code vm → Stops p vm0 a b o1 o2 code vm := by
  have out : ∀ {k : Nat} {s : PackedIrState}, Over p vm0 a b k s → s.vm.cu.toInt = 0 →
      (∀ j, j < 8 → pkIdx j < k → vm0.mem.loadWithCfg p.cfg .b8 (keyAddr vm0 a b o1 o2 j) ≠ none) → Stops p vm0 a b o1 o2 .outOfCompute s.vm := fun S h0 hl => by
    have := S.cu
    exact .inr ⟨fun j hj h => hl j hj (by omega), rfl, by rw [S.pc]; omega, h0⟩
  intro E
  induction E with
  | nil => intro k s _ _ S h0 h1 hl code vm hr; cases hr; exact out S (by simp at h1; omega) hl
  | cons e E ih =>
    intro k s hw hlen S h0 h1 hl code vm hr
    rw [List.length_cons] at hlen h1
    obtain ⟨-, d, w⟩ := hw
    rw [replay] at hr
    by_cases hz : s.vm.cu ≤ 0
    · unfold stepToken at hr
      rw [ite_eq_left hz] at hr
      cases hr
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hz
      exact out S (by omega) hl
    · have hz' : 0 < s.vm.cu.toInt := (cu_step hz).2
      have hk : k < 15 := by omega
      have := S.cu
      rcases word_step sys hk (hword k hk e d) S hz with ⟨h2, s', e1, S'⟩ | ⟨j, hj, hjk, hbad, vm', e1, e2, e3⟩
      · rw [e1] at hr
        have := S'.cu
        refine ih (k + 1) s' w (by omega) S' (by omega) (by omega) (fun j hj h => ?_) hr
        by_cases h' : pkIdx j = k
        · exact h2 j hj h'
        · exact hl j hj (by omega)
      · rw [e1] at hr
        cases hr
        refine .inl ⟨j, hj, by omega, fun i hi => hl i (by omega) ?_, hbad, rfl, by rw [e2, hjk], by rw [e3, hjk]⟩
        have := (idx_mono i j (by omega) hj).mp hi
        omega

/-! ## The macro -/

theorem cu_minus : ∀ (n : Nat) {cu : Int64}, (n : Int) ≤ cu.toInt → (cu - Int64.ofInt (n : Int)).toInt = cu.toInt - n
  | 0, cu, _ => by simp
  | n + 1, cu, h => by
    have hz : ¬ cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ cu.toInt ≤ 0; omega
    have c := (cu_step hz).1
    rw [← sub_ofInt_succ, cu_minus n (by rw [c]; omega), c]; omega

/-- The macro step of such a guest. A guest with more units stops at a fault only. -/
theorem guest_stops (sys : SyscallHandler) (hg : p.cfg.enableStackFrameGaps = false) {t : PackedIrState} (T : PkTail p t.vm.pc a b oa ob)
    {r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (hs : p.getSlot t.vm.pc = .macroOp .pubkeyEqBranch 16 0 0 r0 r1 r2 r3 a0 a1) (lt : t.vm.pc < p.numSlots)
    (hc : t.coldMidBlock = false) (hz : ¬ t.vm.cu ≤ 0) (hwin : ∀ ws, t.getWin ws = none) {code : ExitCode} {vm : VmState} (h15 : code = .outOfCompute → t.vm.cu.toInt ≤ 15)
    (h : Stops p t.vm a b (oa.toInt - 8) ob.toInt code vm) : ∃ vm', HaltsAt p sys code vm' t ∧ Alike code vm vm' := by
  obtain ⟨ws, tA, dA, e3⟩ := T.first
  obtain ⟨ws', tB, dB, x, y, e1, -, -, -⟩ := T.second
  have hpos := (cu_step hz).2
  -- the loads in front of the first that faults
  have vals : ∀ n, (∀ i, i < n → t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt i) ≠ none) →
      ∃ v : Nat → UInt64, ∀ i, i < n → t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt i) = some (v i) := fun n h =>
    ⟨fun i => (t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt i)).getD 0, fun i hi => by
      cases e : t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt i) with
      | none => exact absurd e (h i hi)
      | some v => simp only [e, Option.getD_some]⟩
  have fault : ∀ {j : Nat}, j < 8 → (∀ i, i < j → t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt i) ≠ none) →
      t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt j) = none → stepPackedIr p sys t = stepMacroFaultAt { t with coldMidBlock := false } (pkIdx j) .accessViolation
        (loadFaultVm p.cfg { t.vm with cu := t.vm.cu - Int64.ofInt (pkIdx j + 1 : Nat), pc := t.vm.pc + pkIdx j } .b8
          (keyAddr t.vm a b (oa.toInt - 8) ob.toInt j)) := fun {j} hj ok bad => by
    obtain ⟨v, hv⟩ := vals j ok
    exact guest_pubkey_fault (sys := sys) hj hz lt hc hs e3 e1 hg (.inl (hwin _)) v hv bad
  rcases h with ⟨j, hj, hlt, ok, bad, rfl, h1, h2⟩ | ⟨ok, rfl, h1, h2⟩
  · have e := fault hj ok bad
    unfold stepMacroFaultAt at e
    rw [ite_eq_right (by show ¬ t.vm.cu.toInt < _; omega)] at e
    have H : ∃ vm', HaltsAt p sys .accessViolation vm' t ∧ vm'.pc = t.vm.pc + pkIdx j ∧ vm'.cu = t.vm.cu - Int64.ofInt (pkIdx j + 1 : Nat) := by
      split at e
      · exact ⟨_, .now e, rfl, rfl⟩
      · exact ⟨_, .span _ _ e, rfl, rfl⟩
    obtain ⟨vm', q1, q2, q3⟩ := H
    exact ⟨vm', q1, by rw [q2, h1], Int64.toInt_inj.mp (by rw [q3, h2]; exact cu_minus _ (by omega)), fun h => by cases h⟩
  · have h15 := h15 rfl
    have oom : ∀ {o : PackedStepOutcome}, stepPackedIr p sys t = o → (∃ (f : Nat → VmState), o = (if t.vm.cu.toInt.toNat ≤ 1 then
          .halt .outOfCompute { t.vm with cu := 0, pc := t.vm.pc + t.vm.cu.toInt.toNat }
        else .haltSpan (t.vm.cu.toInt.toNat - 1) .outOfCompute { t.vm with cu := 0, pc := t.vm.pc + t.vm.cu.toInt.toNat } f)) →
        ∃ vm', HaltsAt p sys .outOfCompute vm' t ∧ Alike .outOfCompute vm vm' := fun {o} e ⟨f, ho⟩ => by
      refine ⟨{ t.vm with cu := 0, pc := t.vm.pc + t.vm.cu.toInt.toNat }, ?_, h1.symm, Int64.toInt_inj.mp (by rw [h2]; rfl), fun h => by cases h⟩
      rw [ho] at e
      split at e
      · exact .now e
      · exact .span _ _ e
    by_cases all : ∀ j, j < 8 → t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt j) ≠ none
    · obtain ⟨v, hv⟩ := vals 8 all
      have e := guest_pubkey (sys := sys) (a := fun k => v (2 * k)) (b := fun k => v (2 * k + 1)) hz lt hc hs e3 e1 hg
        (fun k hk => by
          have := hv (2 * k) (by omega)
          unfold keyAddr pkAddr at this
          rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega] at this; exact this)
        (fun k hk => by
          have := hv (2 * k + 1) (by omega)
          unfold keyAddr pkAddr at this
          rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega] at this; exact this)
        (fun lw h => by rw [hwin] at h; cases h) (fun lw h => by rw [hwin] at h; cases h)
      refine oom e ⟨fun j => { t.vm with cu := t.vm.cu - Int64.ofInt j, pc := t.vm.pc + j }, ?_⟩
      rw [ite_self, show decodeMacroCu 0 = 16 from rfl]
      unfold stepMacroCond
      exact ite_eq_left (by show t.vm.cu.toInt < ((16 : Nat) : Int); omega)
    · -- the first load that faults lies behind the last unit
      have ex : ∃ j, j < 8 ∧ t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt j) = none :=
        Classical.byContradiction fun h => all fun j hj e => h ⟨j, hj, e⟩
      have least : ∀ n, (∃ j, j < n ∧ j < 8 ∧ t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt j) = none) →
          ∃ j, j < 8 ∧ t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt j) = none ∧
            ∀ i, i < j → t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt i) ≠ none := by
        intro n
        induction n with
        | zero => rintro ⟨j, h, -⟩; omega
        | succ n ih =>
          rintro ⟨j, h, h8, hb⟩
          by_cases hh : ∃ j, j < n ∧ j < 8 ∧ t.vm.mem.loadWithCfg p.cfg .b8 (keyAddr t.vm a b (oa.toInt - 8) ob.toInt j) = none
          · exact ih hh
          · obtain rfl : j = n := Classical.byContradiction fun hne => hh ⟨j, by omega, h8, hb⟩
            exact ⟨j, h8, hb, fun i hi e => hh ⟨i, hi, by omega, e⟩⟩
      obtain ⟨j, hj, hb⟩ := ex
      obtain ⟨j, hj, bad, ok'⟩ := least 8 ⟨j, hj, hj, hb⟩
      have e := fault hj ok' bad
      have hlt : ¬ (pkIdx j : Int) < t.vm.cu.toInt := fun h => ok j hj h bad
      refine oom e ⟨fun j => { t.vm with cu := t.vm.cu - Int64.ofInt j, pc := t.vm.pc + j }, ?_⟩
      unfold stepMacroFaultAt
      exact ite_eq_left (by show t.vm.cu.toInt < _; omega)

/-- **The words of a pubkey comparison are sound**, for a guest that cannot pay for it. -/
theorem pubkey_sound (hw : PackedIrWf p) (hop : OperandWf p) (hg : p.cfg.enableStackFrameGaps = false) (lt : pc < p.numSlots) {toks : List Token}
    (h : pubkeyToks p pc = some toks) : BranchAt p pc toks := by
  unfold pubkeyToks at h
  split at h
  case h_2 => cases h
  rename_i r0 r1 r2 r3 a0 a1 hs
  split at h
  case isFalse => cases h
  rename_i hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨a, b, oa, ob, T⟩ := pkTailB_sound hc.1
  have hn := windowlessB_sound hw hc.2
  obtain ⟨hwords, hlen⟩ := wordsFrom_sound 15 pc h
  have hword : ∀ k, k < 15 → ∀ tok, decodeColdIrSlot p (pc + k) false = .ok (1, some tok) → WordIs p a b (oa.toInt - 8) ob.toInt k tok := fun k hk tok d => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact head_is hw hop T hs lt d
    · refine tail_is hop T h0 hk ?_ d
      unfold decodeColdIrSlot at d
      split at d
      · cases d
      · omega
  have each : ∀ (l : List Token) (k : Nat), WordsAt p (pc + k) l → k + l.length ≤ 15 → ∀ t ∈ l, ColdTok p.version t := by
    intro l
    induction l with
    | nil => exact fun _ _ _ t ht => by cases ht
    | cons e l ih =>
      intro k hw hl t ht
      obtain ⟨-, d, w⟩ := hw
      rw [List.length_cons] at hl
      rcases List.mem_cons.mp ht with rfl | ht
      · cases hword k (by omega) _ d with
        | load t base off _ _ _ ht hb _ _ _ _ he => exact .insn (i := .ldx .b8 t base off) ⟨ht, hb⟩ he
        | alu op x y _ _ hx hy _ _ he => exact .insn (i := .alu64Reg op x y) ⟨hx, hy⟩ he
      · exact ih (k + 1) w (by omega) t ht
  refine ⟨by omega, hwords, each toks 0 hwords (by omega), fun st tok' d => ?_, fun sys {E r s t code vm} hE hsm hpc hsz hca hcu hr => ?_⟩
  · have h15 := T.slots 15 (by decide) (by decide)
    rw [hlen] at d
    unfold decodeColdIrSlot at d
    split at d
    · cases d
    revert h15 d
    cases p.getSlot (pc + 15) <;> intro h15 d <;> first
      | (simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at d; done)
      | (simp [pkSlotOk, pkWord] at h15; done)
      | (rename_i w _ _ _; cases w <;> simp [pkSlotOk, pkWord] at h15; done)
      | (rename_i w _ _ _ _; cases w <;> simp [pkSlotOk, pkWord] at h15; done)
      | (rename_i o _ _; cases o <;> simp [pkSlotOk, pkWord] at h15; done)
  · subst hpc
    obtain ⟨h1, h2, h3⟩ := hsm
    by_cases hz : t.vm.cu ≤ 0
    · exact broke_words sys hz h1 hr
    have hpos := (cu_step hz).2
    have hEl : E.length ≤ 15 := by rw [hE, List.length_append] at hlen; omega
    have cut : ∀ (l r : List Token) (q : Nat), WordsAt p q (l ++ r) → WordsAt p q l := by
      intro l
      induction l with
      | nil => exact fun _ _ _ => trivial
      | cons e l ih => exact fun r q ⟨a, b, c⟩ => ⟨a, b, ih r _ c⟩
    have R := run_stops sys (vm0 := t.vm) hword E 0 s (cut E r _ (hE ▸ hwords)) (by omega)
      ⟨by rw [h1], by rw [h1], by rw [h1], h2, by rw [h1]; rfl, by rw [h1]; simp⟩ (by rw [h1]; omega) (by rw [h1]; exact hcu)
      (fun j _ h => absurd h (Nat.not_lt_zero _)) hr
    exact guest_stops sys hg T hs lt h3 hz (fun ws => hca.getWin hn ws) (fun _ => by omega) R

/-- A backend compiles only programs that check no window. -/
theorem windowlessB_of_fits {ir : PackedIrProg} (wf : TargetIrWf ir) : windowlessB ir = true := by
  simp only [windowlessB, List.all_eq_true, List.mem_range]
  intro q hq
  have h := wf.fits q hq
  revert h
  cases ir.getSlot q <;> first | exact fun _ => rfl | exact fun h => by cases h

/-! ## Every comparison with its tail has words -/

theorem wordsFrom_some : ∀ (n pc : Nat), (∀ k, k < n → ∃ t, decodeColdIrSlot p (pc + k) false = .ok (1, some t)) → (wordsFrom p pc n).isSome = true
  | 0, _, _ => rfl
  | n + 1, pc, h => by
    obtain ⟨t, e⟩ := h 0 (by omega)
    rw [Nat.add_zero] at e
    unfold wordsFrom
    rw [e]
    show ((wordsFrom p (pc + 1) n).map (t :: ·)).isSome = true
    rw [Option.isSome_map]
    exact wordsFrom_some n (pc + 1) fun k hk => by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact h (k + 1) (by omega)

theorem tail_word_some (hw : PackedIrWf p) {oa ob : Int} {k q : Nat} (hk : k < 15) (h : pkSlotOk a b oa ob k (p.getSlot q) = true) :
    unitSlot (p.getSlot q) = true ∧ ∃ t, decodeColdIrSlot p q false = .ok (1, some t) := by
  have lt := slot_ne_lt hw (k := q) (fun e => by rw [e] at h; cases h)
  unfold decodeColdIrSlot
  rw [ite_eq_right (Nat.not_le.mpr lt)]
  generalize p.getSlot q = op at h
  cases op with
  | fastWinLoad ws w t base off d =>
    cases w <;> first | (cases h; done) | skip
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [show Int16.ofInt off.toInt = off from Int16.ofInt_toInt _, ite_eq_left (by simp)]
    exact ⟨_, rfl⟩
  | ldx w => cases w <;> first | (cases h; done) | exact ⟨rfl, _, rfl⟩
  | alu64Reg o => cases o <;> first | exact ⟨rfl, _, rfl⟩ | (cases h; done)
  | jcc64Imm =>
    have : k = 15 := by simpa [pkSlotOk] using h
    omega
  | _ => cases h

/-- **A comparison whose macro has its tail has its fifteen words**, and the slots behind it are instructions. -/
theorem pubkey_words (hw : PackedIrWf p) (hn : windowlessB p = true) {r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : p.getSlot pc = .macroOp .pubkeyEqBranch 16 0 0 r0 r1 r2 r3 a0 a1) (T : TailOk p pc (.macroOp .pubkeyEqBranch 16 0 0 r0 r1 r2 r3 a0 a1)) :
    (pubkeyToks p pc).isSome = true ∧ ∀ q, pc < q → q < pc + 16 → unitSlot (p.getSlot q) = true := by
  have hb := pkTailB_of_tail T
  obtain ⟨a, b, oa, ob, P⟩ := pkTailB_sound hb
  have lt := slot_ne_lt hw (k := pc) (by rw [hs]; simp)
  refine ⟨?_, fun q h1 h2 => ?_⟩
  · unfold pubkeyToks
    rw [hs]
    rw [hb, hn]
    show (wordsFrom p pc 15).isSome = true
    refine wordsFrom_some 15 pc fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · obtain ⟨ws, t, d, e3⟩ := P.first
      obtain ⟨ws', t', d', x, y, e1, e2, -, -⟩ := P.second
      have low := P.low
      have hi := oa.toInt_lt
      have e0 : (Int16.ofInt (oa.toInt - 8)).toInt = oa.toInt - 8 := Int16.toInt_ofInt_of_le (by omega) (by omega)
      rw [Nat.add_zero, decode_pubkey lt hs, e1, e2, e3]
      dsimp only
      rw [ite_eq_left (by rw [e0]; simp)]
      exact ⟨_, rfl⟩
    · exact (tail_word_some hw hk (P.slots k h0 (by omega))).2
  · obtain ⟨k, rfl⟩ : ∃ k, q = pc + k := ⟨q - pc, by omega⟩
    by_cases h15 : k = 15
    · subst h15
      have := P.slots 15 (by decide) (by decide)
      revert this
      cases p.getSlot (pc + 15) with
      | jcc64Imm => exact fun _ => rfl
      | fastWinLoad _ w => cases w <;> intro h <;> simp [pkSlotOk, pkWord] at h
      | ldx w => cases w <;> intro h <;> simp [pkSlotOk, pkWord] at h
      | alu64Reg o => cases o <;> intro h <;> simp [pkSlotOk, pkWord] at h
      | _ => intro h; cases h
    · exact (tail_word_some hw (by omega) (P.slots k (by omega) (by omega))).1

end Words

#trjitt_verify_axioms pubkey_sound
#trjitt_verify_axioms pubkey_words

end Trjitt.Backend.X64ColdMacro
