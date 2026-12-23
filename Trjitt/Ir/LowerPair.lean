import Trjitt.Ir.Lower
import Trjitt.Ir.OnPath

/-!
# Paired accesses, written out (`Trjitt.Ir.LowerPair`)

`step_lowered`: a program with memory operations written out (`Lowered`) steps as the original, or takes two steps for a pair.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

variable {q p : PackedIrProg}

/-! ## 3. A pair -/

theorem cu_sub_one {c : Int64} (h : ¬ c ≤ 0) : (c - 1).toInt = c.toInt - 1 := by
  have h1 : 0 < c.toInt := by
    have : ¬ c.toInt ≤ (0 : Int64).toInt := fun x => h (Int64.le_iff_toInt_le.mpr x)
    have e : (0 : Int64).toInt = 0 := rfl
    omega
  have h2 : c.toInt < 2 ^ 63 := c.toBitVec.toInt_lt
  change (c.toBitVec - BitVec.ofInt 64 1).toInt = c.toInt - 1
  rw [BitVec.toInt_sub]
  change (c.toInt - (BitVec.ofInt 64 1).toInt).bmod (2 ^ 64) = _
  rw [show (BitVec.ofInt 64 1).toInt = 1 by decide]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem cu_two {c : Int64} (h : ¬ c ≤ 0) : (c - 1 ≤ 0 ↔ c.toInt < 2) ∧ (c.toInt < 2 → c - 1 = 0) ∧ c - 1 - 1 = c - 2 := by
  have e := cu_sub_one h
  have h1 : 0 < c.toInt := by
    have : ¬ c.toInt ≤ (0 : Int64).toInt := fun x => h (Int64.le_iff_toInt_le.mpr x)
    have e : (0 : Int64).toInt = 0 := rfl
    omega
  have z : (0 : Int64).toInt = 0 := rfl
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x => ?_, ?_⟩
  · have := Int64.le_iff_toInt_le.mp x; omega
  · exact Int64.le_iff_toInt_le.mpr (by omega)
  · exact Int64.toInt_inj.mp (by omega)
  · rw [Int64.sub_sub]; rfl

theorem off_sub {off : Int16} (h : -32760 ≤ off.toInt) : (Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8 := by
  have := off.toInt_lt
  rw [Int16.toInt_ofInt_of_le (by omega) (by omega)]

/-- A step from a slot the program runs as its own operation. -/
theorem step_hot (r : PackedIrProg) (sys : SyscallHandler) {st : PackedIrState} (hc : ¬ st.vm.cu ≤ 0) (hp : st.vm.pc < r.numSlots)
    (hm : (st.coldMidBlock && !r.isLeader st.vm.pc) = false) :
    stepPackedIr r sys st = stepOpView r sys (r.getSlot st.vm.pc) { st with coldMidBlock := false } false := by
  unfold stepPackedIr
  rw [ite_eq_right hc, ite_eq_right (Nat.not_le.mpr hp), hm, ite_eq_right (by decide)]

/-- **`q` takes two steps where `p` takes one of two units**: it ends in the same state, or halts with the same outcome. -/
structure Twice (q p : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState) : Prop where
  ex : ∃ st1, stepPackedIr q sys st = .cont st1 ∧ NoWin st1 ∧
    ((∃ st2 sh, stepPackedIr q sys st1 = .cont st2 ∧ stepPackedIr p sys st = .contSpan 1 st2 sh) ∨
      ∃ c vm, stepPackedIr q sys st1 = .halt c vm ∧ (stepPackedIr p sys st = .halt c vm ∨ ∃ d sh, stepPackedIr p sys st = .haltSpan d c vm sh))

/-- Where the programs do not run their own operation, they step alike. -/
theorem step_cold (h : Lowered q p) (sys : SyscallHandler) {st : PackedIrState}
    (hc : st.vm.cu ≤ 0 ∨ p.numSlots ≤ st.vm.pc ∨ (st.coldMidBlock && !p.isLeader st.vm.pc) = true) : stepPackedIr q sys st = stepPackedIr p sys st := by
  have hl : ∀ x, q.isLeader x = p.isLeader x := fun x => by unfold PackedIrProg.isLeader; rw [h.leaders]
  unfold stepPackedIr
  rw [h.num, hl, h.empty, h.version, h.raw]
  by_cases h1 : st.vm.cu ≤ 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : st.vm.pc ≥ p.numSlots
  · rw [ite_eq_left h2, ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h2]
  have h3 := (hc.resolve_left h1).resolve_left h2
  rw [h3]
  simp only [↓reduceIte, stepOpView_insn h]

theorem getReg_other (vm : VmState) {d b : Reg} (h : d ≠ b) (v : UInt64) : (vm.setReg d v).getReg b = vm.getReg b := by
  unfold VmState.setReg VmState.getReg
  have : d.toNat ≠ b.toNat := fun e => h (UInt8.toNat_inj.mp e)
  simp [getElem!_def, this]

theorem NoWin.setReg {st : PackedIrState} (h : NoWin st) (d : Reg) (v : UInt64) (n : Nat) : NoWin (st.setReg d v n) := by
  unfold NoWin PackedIrState.setReg PackedIrState.invalidateWin
  rw [h.1, h.2]; exact ⟨rfl, rfl⟩

theorem step_loads (h : Lowered q p) (hg : p.cfg.enableStackFrameGaps = false) (sys : SyscallHandler) {st : PackedIrState} (hw : NoWin st)
    (hs : LoadsAt q p st.vm.pc) : stepPackedIr q sys st = stepPackedIr p sys st ∨ Twice q p sys st := by
  have hl : ∀ x, q.isLeader x = p.isLeader x := fun x => by unfold PackedIrProg.isLeader; rw [h.leaders]
  by_cases h1 : st.vm.cu ≤ 0
  · exact .inl (step_cold h sys (.inl h1))
  cases h3 : (st.coldMidBlock && !p.isLeader st.vm.pc) with
  | true => exact .inl (step_cold h sys (.inr (.inr h3)))
  | false =>
  obtain ⟨hlt, sp, ct, ca, ws, d1, d2, r3, a0, a1, ws', t, b, off, d, e1, rfl, e2, hb, ho, f1, f2⟩ := hs
  have P := step_hot p sys h1 (by omega) h3
  have Q := step_hot q sys h1 (by rw [h.num]; omega) (by rw [hl]; exact h3)
  obtain ⟨c1, c2, c3⟩ := cu_two h1
  obtain ⟨vm, w0, w1, cold⟩ := st
  obtain ⟨rfl, rfl⟩ : w0 = none ∧ w1 = none := hw
  dsimp only at *
  rw [e1] at P
  rw [f1] at Q
  simp only [stepOpView, stepMacroOp, hg, h.cfg, getWin_none (st := ⟨vm, none, none, false⟩) ⟨rfl, rfl⟩, e2, Bool.false_eq_true, ↓reduceIte] at P
  simp only [stepOpView, h.cfg, off_sub ho, Bool.false_and] at Q
  have g1 : ∀ c r, VmState.getReg { vm with cu := c } r = vm.getReg r := fun _ _ => rfl
  simp only [g1] at Q
  cases l1 : vm.mem.loadWithCfg p.cfg .b8 (vm.getReg b + sextInt64 (off.toInt - 8)) with
  | none =>
    rw [l1] at P Q
    exact .inl (Q.trans P.symm)
  | some v1 =>
    rw [l1] at P Q
    dsimp only at P Q
    have w : NoWin (PackedIrState.setReg ⟨{ vm with cu := vm.cu - 1 }, none, none, false⟩ d1 v1 (vm.pc + 1)) :=
      NoWin.setReg ⟨rfl, rfl⟩ _ _ _
    refine .inr ⟨_, Q, w, ?_⟩
    by_cases c : vm.cu.toInt < 2
    · rw [ite_eq_left c] at P
      refine .inr ⟨_, _, stepPackedIr_cu_le_zero q sys _ (c1.mpr c), .inl (P.trans ?_)⟩
      have z := c2 c
      simp only [PackedIrState.setReg, VmState.setReg, z]
      rfl
    · rw [ite_eq_right c] at P
      have Q2 := step_hot q sys (st := PackedIrState.setReg ⟨{ vm with cu := vm.cu - 1 }, none, none, false⟩ d1 v1 (vm.pc + 1))
        (fun x => c (c1.mp x)) (show vm.pc + 1 < q.numSlots by rw [h.num]; omega) rfl
      rw [show q.getSlot (PackedIrState.setReg ⟨{ vm with cu := vm.cu - 1 }, none, none, false⟩ d1 v1 (vm.pc + 1)).vm.pc = _ from f2] at Q2
      have Q2 : stepPackedIr q sys (PackedIrState.setReg ⟨{ vm with cu := vm.cu - 1 }, none, none, false⟩ d1 v1 (vm.pc + 1)) =
          match vm.mem.loadWithCfg p.cfg .b8 (vm.getReg b + sextInt64 off.toInt) with
          | none => .halt .accessViolation (loadFaultVm p.cfg { vm.setReg d1 v1 with cu := vm.cu - 2, pc := vm.pc + 1 } .b8 (vm.getReg b + sextInt64 off.toInt))
          | some v2 => .cont (PackedIrState.setReg2 ⟨{ vm with cu := vm.cu - 2 }, none, none, false⟩ d1 v1 d2 v2 (vm.pc + 2)) := by
        rw [Q2]
        simp only [stepOpView, h.cfg]
        rw [show ∀ (c : Int64), VmState.getReg { (PackedIrState.setReg ⟨{ vm with cu := vm.cu - 1 }, none, none, false⟩ d1 v1 (vm.pc + 1)).vm with cu := c } b =
          vm.getReg b from fun _ => getReg_other vm hb v1]
        simp only [PackedIrState.setReg, VmState.setReg, c3]
        rfl
      cases l2 : vm.mem.loadWithCfg p.cfg .b8 (vm.getReg b + sextInt64 off.toInt) with
      | none =>
        rw [l2] at P Q2
        unfold stepMacroFaultAt at P
        rw [ite_eq_right (show ¬ vm.cu.toInt < ((1 + 1 : Nat) : Int) from c)] at P
        exact .inr ⟨_, _, Q2, .inr ⟨_, _, P⟩⟩
      | some v2 =>
        rw [l2] at P Q2
        exact .inl ⟨_, _, Q2, P⟩

theorem step_stores (h : Lowered q p) (hg : p.cfg.enableStackFrameGaps = false) (sys : SyscallHandler) {st : PackedIrState} (hw : NoWin st)
    (hs : StoresAt q p st.vm.pc) : stepPackedIr q sys st = stepPackedIr p sys st ∨ Twice q p sys st := by
  have hl : ∀ x, q.isLeader x = p.isLeader x := fun x => by unfold PackedIrProg.isLeader; rw [h.leaders]
  by_cases h1 : st.vm.cu ≤ 0
  · exact .inl (step_cold h sys (.inl h1))
  cases h3 : (st.coldMidBlock && !p.isLeader st.vm.pc) with
  | true => exact .inl (step_cold h sys (.inr (.inr h3)))
  | false =>
  obtain ⟨hlt, sp, ct, ca, ws, s1, s2, r3, a0, a1, ws', b, t, off, d, e1, rfl, e2, ho, f1, f2⟩ := hs
  have P := step_hot p sys h1 (by omega) h3
  have Q := step_hot q sys h1 (by rw [h.num]; omega) (by rw [hl]; exact h3)
  obtain ⟨c1, c2, c3⟩ := cu_two h1
  obtain ⟨vm, w0, w1, cold⟩ := st
  obtain ⟨rfl, rfl⟩ : w0 = none ∧ w1 = none := hw
  dsimp only at *
  rw [e1] at P
  rw [f1] at Q
  simp only [stepOpView, stepMacroOp, stepWinStorePairCold, hg, h.cfg, getWin_none (st := ⟨vm, none, none, false⟩) ⟨rfl, rfl⟩, e2, Bool.false_eq_true, ↓reduceIte] at P
  simp only [stepOpView, h.cfg, off_sub ho, Bool.false_and] at Q
  have g1 : ∀ c r, VmState.getReg { vm with cu := c } r = vm.getReg r := fun _ _ => rfl
  simp only [g1] at Q
  cases l1 : vm.mem.storeWithCfg p.cfg .b8 (vm.getReg b + sextInt64 (off.toInt - 8)) (vm.getReg s1) with
  | none =>
    rw [l1] at P Q
    exact .inl (Q.trans P.symm)
  | some m1 =>
    rw [l1] at P Q
    dsimp only at P Q
    refine .inr ⟨⟨{ vm with cu := vm.cu - 1, pc := vm.pc + 1, mem := m1 }, none, none, false⟩, Q, ⟨rfl, rfl⟩, ?_⟩
    by_cases c : vm.cu.toInt < 2
    · rw [ite_eq_left c] at P
      refine .inr ⟨_, _, stepPackedIr_cu_le_zero q sys _ (c1.mpr c), .inl (P.trans ?_)⟩
      rw [c2 c]
    · rw [ite_eq_right c] at P
      have Q2 := step_hot q sys (st := ⟨{ vm with cu := vm.cu - 1, pc := vm.pc + 1, mem := m1 }, none, none, false⟩)
        (fun x => c (c1.mp x)) (show vm.pc + 1 < q.numSlots by rw [h.num]; omega) rfl
      dsimp only at Q2
      rw [f2] at Q2
      have g2 : ∀ c n m r, VmState.getReg { vm with cu := c, pc := n, mem := m } r = vm.getReg r := fun _ _ _ _ => rfl
      simp only [stepOpView, h.cfg, Bool.false_and, g2, c3] at Q2
      cases l2 : m1.storeWithCfg p.cfg .b8 (vm.getReg b + sextInt64 off.toInt) (vm.getReg s2) with
      | none =>
        rw [l2] at P Q2
        unfold stepMacroFaultAt at P
        rw [ite_eq_right (show ¬ vm.cu.toInt < ((1 + 1 : Nat) : Int) from c)] at P
        exact .inr ⟨_, _, Q2, .inr ⟨_, _, P⟩⟩
      | some m2 =>
        rw [l2] at P Q2
        exact .inl ⟨_, _, Q2, P⟩

/-- **A lowered program steps as the original, or takes two steps for a pair.** -/
theorem step_lowered (h : Lowered q p) (hg : p.cfg.enableStackFrameGaps = false) (F : Backend.Reach.HeadsWf p) (sys : SyscallHandler) {st : PackedIrState}
    (hw : NoWin st) (O : OnPath p st) : stepPackedIr q sys st = stepPackedIr p sys st ∨ Twice q p sys st := by
  by_cases h1 : p.numSlots ≤ st.vm.pc
  · exact .inl (step_cold h sys (.inr (.inl h1)))
  cases h2 : (st.coldMidBlock && !p.isLeader st.vm.pc) with
  | true => exact .inl (step_cold h sys (.inr (.inr h2)))
  | false =>
    have hs : Backend.Reach.Strides p 0 st.vm.pc := by
      cases hc : st.coldMidBlock with
      | false => exact O.hot hc (by omega)
      | true => rw [hc] at h2; exact F.leader (by omega) (by simpa using h2)
    rcases h.slots st.vm.pc (by omega) hs with hs | hs | hs
    · exact .inl (step_same h hg sys hw hs)
    · exact step_loads h hg sys hw hs
    · exact step_stores h hg sys hw hs

#trjitt_verify_axioms step_lowered

end Trjitt.Ir
