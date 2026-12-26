import Trjitt.Ir.PackedSem

/-!
# One step with other units

What an operation does depends on the units only where they run out. `step_poorer`: with `a` units left an operation takes the step it takes
with `b ≥ 256`, or runs out within it. A system call is excepted, because a handler may read the units.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-- The state with `c` units left. -/
def PackedIrState.atCu (st : PackedIrState) (c : Int64) : PackedIrState := { st with vm := { st.vm with cu := c } }

/-- The step runs out of units. What only a system call touches is as it was. -/
def Dry (vm : VmState) (o : PackedStepOutcome) : Prop :=
  ∃ vm', (o = .halt .outOfCompute vm' ∨ ∃ d sv, o = .haltSpan d .outOfCompute vm' sv) ∧ vm'.cu = 0 ∧
    vm'.returnData = vm.returnData ∧ vm'.returnProgramId = vm.returnProgramId

/-- `oa` is what a guest with `a` units does where one with `b` does the last argument. -/
def Poorer (vm : VmState) (a b : Int64) (oa : PackedStepOutcome) : PackedStepOutcome → Prop
  | .cont t => t.vm.cu = b - 1 ∧ oa = .cont (t.atCu (a - 1))
  | .contSpan d t _ => 1 ≤ d ∧ d < 255 ∧ t.vm.cu = b - Int64.ofInt ((d + 1 : Nat) : Int) ∧
      (((d + 1 : Nat) : Int) ≤ a.toInt → ∃ sv, oa = .contSpan d (t.atCu (a - Int64.ofInt ((d + 1 : Nat) : Int))) sv) ∧
      (a.toInt < ((d + 1 : Nat) : Int) → Dry vm oa)
  | .halt code t => t.cu = b - 1 ∧ oa = .halt code { t with cu := a - 1 }
  | .haltSpan d code t _ => d < 255 ∧ t.cu = b - Int64.ofInt ((d + 1 : Nat) : Int) ∧
      (((d + 1 : Nat) : Int) ≤ a.toInt → ∃ sv, oa = .haltSpan d code { t with cu := a - Int64.ofInt ((d + 1 : Nat) : Int) } sv) ∧
      (a.toInt < ((d + 1 : Nat) : Int) → Dry vm oa)

theorem int64_sub_one_one (c : Int64) : c - 1 - 1 = c - Int64.ofInt ((1 + 1 : Nat) : Int) := by
  apply Int64.toBitVec_inj.mp
  show c.toBitVec - 1#64 - 1#64 = c.toBitVec - 2#64
  bv_omega

theorem int64_pred_nonpos {c : Int64} (h : 0 < c.toInt) : c - 1 ≤ 0 ↔ c.toInt < 2 := by
  have hge : (1 : Int64) ≤ c := Int64.le_iff_toInt_le.mpr (by rw [show (1 : Int64).toInt = 1 by decide]; omega)
  rw [Int64.le_iff_toInt_le, Int64.toInt_sub_of_le _ _ (by decide) hge, show (1 : Int64).toInt = 1 by decide, Int64.toInt_zero]
  omega

theorem int64_eq_one {c : Int64} (h0 : 0 < c.toInt) (h2 : c.toInt < 2) : c - 1 = 0 := by
  have : c = 1 := Int64.toInt_inj.mp (by rw [show (1 : Int64).toInt = 1 by decide]; omega)
  subst this; decide

theorem decodeMacroCu_range (raw : UInt8) : 1 ≤ IrOpView.decodeMacroCu raw ∧ IrOpView.decodeMacroCu raw ≤ 255 := by
  have h := raw.toNat_lt
  unfold IrOpView.decodeMacroCu
  split
  · omega
  · rename_i hne
    have : raw.toNat ≠ 0 := fun e => hne (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
    omega

section
variable {a b : Int64} {s : PackedIrState}

theorem poorer_cond {cost : Nat} {pa pb : Nat → Nat} {na nb : PackedIrState} (ha : 0 < a.toInt) (hb : 256 ≤ b.toInt)
    (h1 : 1 ≤ cost) (h2 : cost ≤ 255) (hn : na = nb.atCu (a - Int64.ofInt (cost : Int))) (hcu : nb.vm.cu = b - Int64.ofInt (cost : Int)) :
    Poorer s.vm a b (stepMacroCond (s.atCu a) cost pa na) (stepMacroCond (s.atCu b) cost pb nb) := by
  have hm : Nat.max 1 cost = cost := Nat.max_eq_right h1
  have e1 : (Int64.ofInt ((1 : Nat) : Int)) = 1 := rfl
  unfold stepMacroCond
  dsimp only [PackedIrState.atCu]
  rw [hm]
  erw (transparency := .default) [if_neg (show ¬ b.toInt < (cost : Int) by omega)]
  by_cases hc : cost ≤ 1
  · obtain rfl : cost = 1 := by omega
    rw (transparency := .default) [if_neg (show ¬ a.toInt < ((1 : Nat) : Int) by omega), if_pos (Nat.le_refl 1), if_pos (Nat.le_refl 1)]
    exact ⟨hcu.trans (by rw [e1]), by rw [hn, e1]⟩
  · rw [if_neg hc, if_neg hc]
    have hd : cost - 1 + 1 = cost := by omega
    refine ⟨by omega, by omega, by rw [hd]; exact hcu, fun h => ?_, fun h => ?_⟩
    · rw [hd] at h ⊢
      rw (transparency := .default) [if_neg (show ¬ a.toInt < (cost : Int) by omega)]
      rw [hn]
      exact ⟨_, rfl⟩
    · rw [hd] at h
      rw (transparency := .default) [if_pos h]
      split
      · exact ⟨_, .inl rfl, rfl, rfl, rfl⟩
      · exact ⟨_, .inr ⟨_, _, rfl⟩, rfl, rfl, rfl⟩

theorem poorer_fault {i : Nat} {code : ExitCode} {va vb : VmState} {ma mb : Nat → GuestMem} (hlt : i < 255) (ha : 0 < a.toInt)
    (hb : ((i + 1 : Nat) : Int) ≤ b.toInt) (hn : va = { vb with cu := a - Int64.ofInt ((i + 1 : Nat) : Int) })
    (hcu : vb.cu = b - Int64.ofInt ((i + 1 : Nat) : Int)) :
    Poorer s.vm a b (stepMacroFaultAt (s.atCu a) i code va ma) (stepMacroFaultAt (s.atCu b) i code vb mb) := by
  unfold stepMacroFaultAt
  dsimp only [PackedIrState.atCu]
  rw (transparency := .default) [if_neg (show ¬ b.toInt < ((i + 1 : Nat) : Int) by omega)]
  by_cases hi : i = 0
  · subst hi
    rw (transparency := .default) [if_neg (show ¬ a.toInt < ((0 + 1 : Nat) : Int) by omega)]
    exact ⟨hcu, by rw [hn]; rfl⟩
  · have hb0 : ¬ ((i == 0) = true) := by simpa using hi
    rw [if_neg hb0, if_neg hb0]
    refine ⟨hlt, hcu, fun h => ?_, fun h => ?_⟩
    · rw (transparency := .default) [if_neg (show ¬ a.toInt < ((i + 1 : Nat) : Int) by omega)]; rw [hn]; exact ⟨_, rfl⟩
    · rw (transparency := .default) [if_pos h]
      split
      · exact ⟨_, .inl rfl, rfl, rfl, rfl⟩
      · exact ⟨_, .inr ⟨_, _, rfl⟩, rfl, rfl, rfl⟩

/-- Two units for two accesses. -/
theorem poorer_pair {oa : PackedStepOutcome} {t : PackedIrState} {sv : Nat → VmState} (hcu : t.vm.cu = b - 2)
    (hgo : ¬ a.toInt < 2 → ∃ sa, oa = .contSpan 1 (t.atCu (a - 2)) sa) (hdry : a.toInt < 2 → Dry s.vm oa) :
    Poorer s.vm a b oa (.contSpan 1 t sv) :=
  ⟨Nat.le_refl 1, by decide, hcu, fun h => hgo (by omega), fun h => hdry (by omega)⟩

theorem poorer_storePairCold (p : PackedIrProg) (ha : 0 < a.toInt) (hb : 256 ≤ b.toInt) (r1 r2 : UInt8) (nextPc : Nat) :
    Poorer s.vm a b (stepWinStorePairCold p (s.atCu a) r1 r2 nextPc) (stepWinStorePairCold p (s.atCu b) r1 r2 nextPc) := by
  unfold stepWinStorePairCold
  dsimp only [PackedIrState.atCu, VmState.getReg]
  split
  · split
    · exact ⟨rfl, rfl⟩
    · rename_i m1 _
      rw (transparency := .default) [if_neg (show ¬ b.toInt < 2 by omega)]
      by_cases h2 : a.toInt < 2
      · rw (transparency := .default) [if_pos h2]
        have dry : Dry s.vm (.halt .outOfCompute { s.vm with cu := 0, pc := s.vm.pc + 1, mem := m1 }) := ⟨_, .inl rfl, rfl, rfl, rfl⟩
        split
        · unfold stepMacroFaultAt
          rw (transparency := .default) [if_neg (show ¬ b.toInt < ((1 + 1 : Nat) : Int) by omega), if_neg (by decide)]
          exact ⟨by decide, rfl, fun h => absurd h (by omega), fun _ => dry⟩
        · exact poorer_pair rfl (fun h => absurd h2 h) fun _ => dry
      · rw (transparency := .default) [if_neg h2]
        split
        · exact poorer_fault (s := s) (by decide) ha (by omega) rfl rfl
        · exact poorer_pair rfl (fun _ => ⟨_, rfl⟩) fun h => absurd h h2
  · exact ⟨rfl, rfl⟩

/-- The units of a paired load, whatever the loads give. -/
theorem poorer_loadPair (p : PackedIrProg) (ha : 0 < a.toInt) (hb : 256 ≤ b.toInt) (r1 r2 : UInt8) (nextPc : Nat)
    (v : Option UInt64 × Option UInt64 × UInt64 × UInt64) :
    let out := fun st : PackedIrState => match v with
      | (v1?, v2?, addr1, addr2) => match v1? with
        | none => PackedStepOutcome.halt .accessViolation (loadFaultVm p.cfg { st.vm with cu := st.vm.cu - 1 } .b8 addr1)
        | some v1 =>
          if st.vm.cu.toInt < 2 then .halt .outOfCompute { st.vm.setReg r1 v1 with cu := 0, pc := st.vm.pc + 1 }
          else match v2? with
            | none => stepMacroFaultAt st 1 .accessViolation
                (loadFaultVm p.cfg { st.vm.setReg r1 v1 with cu := st.vm.cu - 2, pc := st.vm.pc + 1 } .b8 addr2)
            | some v2 => .contSpan 1 (({ st with vm := { st.vm with cu := st.vm.cu - 2 } } : PackedIrState).setReg2 r1 v1 r2 v2 nextPc)
                (fun _ => { st.vm.setReg r1 v1 with cu := st.vm.cu - 1, pc := st.vm.pc + 1 })
    Poorer s.vm a b (out (s.atCu a)) (out (s.atCu b)) := by
  obtain ⟨v1, v2, x1, x2⟩ := v
  dsimp only
  cases v1 with
  | none => exact ⟨rfl, rfl⟩
  | some v1 =>
    dsimp only
    rw (transparency := .default) [if_neg (show ¬ b.toInt < 2 by omega)]
    by_cases h : a.toInt < 2
    · rw (transparency := .default) [if_pos h]
      have dry : Dry s.vm (.halt .outOfCompute { s.vm.setReg r1 v1 with cu := 0, pc := s.vm.pc + 1 }) := ⟨_, .inl rfl, rfl, rfl, rfl⟩
      cases v2 with
      | none =>
        dsimp only
        unfold stepMacroFaultAt
        rw (transparency := .default) [if_neg (show ¬ b.toInt < ((1 + 1 : Nat) : Int) by omega)]
        rw [if_neg (by decide)]
        exact ⟨by decide, rfl, fun h' => absurd h' (by omega), fun _ => dry⟩
      | some v2 => exact poorer_pair rfl (fun h' => absurd h h') fun _ => dry
    · rw (transparency := .default) [if_neg h]
      cases v2 with
      | none => exact poorer_fault (s := s) (by decide) ha (by omega) rfl rfl
      | some v2 => exact poorer_pair rfl (fun _ => ⟨_, rfl⟩) fun h' => absurd h' h

theorem poorer_macro (p : PackedIrProg) (ha : 0 < a.toInt) (hb : 256 ≤ b.toInt) (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    Poorer s.vm a b (stepMacroOp p (s.atCu a) k sp ct ca r0 r1 r2 r3 a0 a1) (stepMacroOp p (s.atCu b) k sp ct ca r0 r1 r2 r3 a0 a1) := by
  have h1 := decodeMacroCu_range ct
  have h2 := decodeMacroCu_range ca
  have pick : ∀ (c : Prop) [Decidable c], 1 ≤ (if c then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) ∧
      (if c then IrOpView.decodeMacroCu ct else IrOpView.decodeMacroCu ca) ≤ 255 := fun c _ => by split <;> assumption
  cases k with
  | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 => exact poorer_cond ha hb h1.1 h1.2 rfl rfl
  | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub => exact poorer_cond ha hb (pick _).1 (pick _).2 rfl rfl
  | constUdiv64 | constUdiv32 =>
    unfold stepMacroOp
    dsimp only
    repeat' split
    all_goals first | contradiction | exact ⟨rfl, rfl⟩ | exact poorer_cond ha hb h1.1 h1.2 rfl rfl
  | winStorePair64 =>
    unfold stepMacroOp
    dsimp only [PackedIrState.getWin, PackedIrState.atCu, VmState.getReg]
    split
    · split
      · rw (transparency := .default) [if_neg (show ¬ b.toInt < 2 by omega)]
        refine poorer_pair rfl (fun h => ?_) fun h => ?_
        · rw (transparency := .default) [if_neg h]; exact ⟨_, rfl⟩
        · rw (transparency := .default) [if_pos h]; exact ⟨_, .inl rfl, rfl, rfl, rfl⟩
      · exact poorer_storePairCold p ha hb r1 r2 _
    · exact poorer_storePairCold p ha hb r1 r2 _
  | winLoadPair64 =>
    exact poorer_loadPair (s := s) p ha hb r1 r2 _ (_, _, _, _)
  | pubkeyEqBranch =>
    unfold stepMacroOp
    dsimp only [PackedIrState.getWin, PackedIrState.atCu, VmState.getReg]
    split
    · split
      · exact poorer_cond (s := s) ha hb (pick _).1 (pick _).2 rfl rfl
      · exact ⟨rfl, rfl⟩
    · split
      · split
        · exact poorer_cond (s := s) ha hb (pick _).1 (pick _).2 rfl rfl
        all_goals exact poorer_fault (s := s) (by decide) ha (by omega) rfl rfl
      · exact ⟨rfl, rfl⟩

private theorem execFastWinLoad_cu (vm : VmState) (c : Int64) (win : Option LiveWindow) (w : MemWidth) (base : Reg) (o : Int16) (d : UInt16) :
    execFastWinLoad { vm with cu := c } win w base o d = execFastWinLoad vm win w base o d := rfl

private theorem execFastWinStore_cu (vm : VmState) (c : Int64) (win : Option LiveWindow) (w : MemWidth) (base : Reg) (o : Int16) (d : UInt16)
    (v : UInt64) : execFastWinStore { vm with cu := c } win w base o d v = execFastWinStore vm win w base o d v := rfl

/-- **One operation with other units.** -/
theorem op_poorer (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) (cn : Bool) (hs : ∀ h, op ≠ .callSyscall h)
    (ha : 0 < a.toInt) (hb : 256 ≤ b.toInt) :
    Poorer s.vm a b (stepOpView p sys op (s.atCu a) cn) (stepOpView p sys op (s.atCu b) cn) := by
  cases op with
  | callSyscall h => exact absurd rfl (hs h)
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact poorer_macro p ha hb k sp ct ca r0 r1 r2 r3 a0 a1
  | nop c =>
    have := c.toNat_lt
    exact poorer_cond ha hb (Nat.le_max_left _ _) (Nat.max_le.mpr ⟨by decide, by omega⟩) rfl rfl
  | checkedWindow ws wr base mo span =>
    unfold stepOpView PackedIrState.setWin
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | fusedCmpBranch w32 isImm aop cond dst src off ai ci =>
    unfold stepOpView
    dsimp only [PackedIrState.atCu, VmState.getReg]
    split
    · exact ⟨rfl, rfl⟩
    · have hb1 : ¬ b - 1 ≤ 0 := fun h => by have := (int64_pred_nonpos (by omega)).mp h; omega
      rw [if_neg hb1]
      refine ⟨Nat.le_refl 1, by decide, int64_sub_one_one b, fun h => ?_, fun h => ?_⟩
      · rw [if_neg fun h' => by have := (int64_pred_nonpos ha).mp h'; omega]
        rw [← int64_sub_one_one a]
        exact ⟨_, rfl⟩
      · rw [if_pos ((int64_pred_nonpos ha).mpr (by omega))]
        exact ⟨_, .inl rfl, int64_eq_one ha (by omega), rfl, rfl⟩
  | _ =>
    unfold stepOpView
    dsimp only [PackedIrState.atCu, VmState.getReg, PackedIrState.getWin]
    try simp only [execFastWinLoad_cu, execFastWinStore_cu]
    repeat' split
    all_goals exact ⟨rfl, rfl⟩

/-- **One step with other units**, on the fast path. -/
theorem step_poorer {p : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} (hpc : st.vm.pc < p.numSlots) (hcold : st.coldMidBlock = false)
    (hs : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h) (ha : 0 < st.vm.cu.toInt) (hb : 256 ≤ b.toInt) :
    Poorer st.vm st.vm.cu b (stepPackedIr p sys st) (stepPackedIr p sys (st.atCu b)) := by
  have go : ∀ c : Int64, 0 < c.toInt → stepPackedIr p sys (st.atCu c) =
      stepOpView p sys (p.getSlot st.vm.pc) (PackedIrState.atCu { st with coldMidBlock := false } c) false := fun c hc => by
    have h0 : ¬ c ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    unfold stepPackedIr
    dsimp only [PackedIrState.atCu]
    rw (transparency := .default) [if_neg h0]
    rw (transparency := .default) [if_neg (show ¬ st.vm.pc ≥ p.numSlots from Nat.not_le.mpr hpc), hcold, Bool.false_and, if_neg (by decide)]
  have e : stepPackedIr p sys st = stepPackedIr p sys (st.atCu st.vm.cu) := rfl
  rw [e, go _ ha, go b (by omega)]
  exact op_poorer p sys _ false hs ha hb

end

#trjitt_verify_axioms step_poorer

end Trjitt.Ir
