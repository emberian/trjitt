import Trjitt.AxiomGate
import Trjitt.Ir.PassBase
import Trjitt.Ir.OpMeta

/-!
# Algebraic `stepOpView` Congruence, `LawfulBEq`, & Generic `(k, 1)` Stuttering Window Refinement (`Trjitt.Ir.WindowRefinement`)

Target-independent proof scaffolding for `PackedIr` optimization & macro-fusion passes (`0 sorry`,
`0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **`LawfulBEq` Instances:**
   - `AluOp`, `MemWidth`, `JmpCond`, `EndianKind`, `MacroKind`, and `IrOpView`, eliminating
     manual `irOpView_beq_refl` / `aluOp_beq_false_of_ne` boilerplate across all passes.
2. **Algebraic 1-Step `stepOpView` Congruence & Refinement Equations:**
   - Effective-vaddr congruence: `stepOpView_ldx_vaddr_eq`, `stepOpView_stx_vaddr_eq`,
     `stepOpView_stImm_vaddr_eq`.
   - Spill forwarding: `stepOpView_ldx_eq_mov_of_load`, `stepOpView_fastFrameLoad_eq_mov_of_load`.
   - Frame lowering (`r10`): `stepOpView_fastFrameLoad_eq_ldx`, `stepOpView_fastFrameStoreReg_eq_stx`,
     `stepOpView_fastFrameStoreImm_eq_stImm`, `stepOpView_frameBump_eq_add10`.
   - Windowed lowering (`WinValid`): `stepOpView_fastWinLoad_eq_ldx`,
     `stepOpView_fastWinStoreReg_eq_stx`, `stepOpView_fastWinStoreImm_eq_stImm`.
   - Semantic read-footprint agreement: `useMask`, `defMask`, `RegsAgreeOn`, and
     `stepOpView_congr_on_useMask` (covering all 30 `IrOpView` tags).
3. **Generic `(k, 1)` Stuttering Local-Window Refinement Combinator Modulo Live-Register Bisimulation:**
   - `StutterTrace` (`k`-step execution trace in `p1` with arbitrary `oocPc` & `memAt`),
     `stutter_stepMacroCond`, `stutter_stepMacroFixed`, `stutter_stepMacroFaultAt`,
     `stutter_contSpan1`, `stutter_halt_after_cont`, `stutter_halt0`.
   - `LiveQuotientRel` + `runFuel_obsEq_of_windowRefinement` + `mkWindowRefinementPass`:
     proves ONCE over `packedSemantics.runFuel` that replacing contiguous `k`-slot windows
     `[pc .. pc + span)` with single `macroOp` / `fusedCmpBranch` steps (matching the `k`-step
     window execution modulo dead scratch registers outside `liveAt dest` and preserving exact
     fault/OOC exits) induces full `OutcomeObsEq` across all `fuel : Nat`!
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## Part 1: `LawfulBEq` Instances for `AluOp`, `MemWidth`, `JmpCond`, `EndianKind`, `MacroKind`, `IrOpView` -/

section LawfulBEqInstances

instance instLawfulBEqAluOp : LawfulBEq AluOp where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

instance instLawfulBEqMemWidth : LawfulBEq MemWidth where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

instance instLawfulBEqJmpCond : LawfulBEq JmpCond where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

instance instLawfulBEqEndianKind : LawfulBEq EndianKind where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

instance instLawfulBEqMacroKind : LawfulBEq MacroKind where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private theorem int16_eq_of_beq {a b : Int16} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem int32_eq_of_beq {a b : Int32} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

instance instLawfulBEqIrOpView : LawfulBEq IrOpView where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      first
      | exact absurd h (by decide)
      | (change instBEqIrOpView.beq _ _ = true at h
         unfold instBEqIrOpView.beq at h
         simp only [Bool.and_eq_true, beq_iff_eq] at h
         rcases h with h | _
         all_goals first
           | rfl
           | (try subst_vars; rfl)
           | (repeat (match goal with | _ => rcases h with ⟨h, _⟩); try subst_vars; rfl))
  rfl {a} := by
    cases a <;>
      (change instBEqIrOpView.beq _ _ = true
       unfold instBEqIrOpView.beq
       simp)

end LawfulBEqInstances

/-! ## Part 2: Algebraic 1-Step `stepOpView` Congruence & Refinement Equations -/

section AlgebraicStepOpView

private theorem finCold_congr (p' p : PackedIrProg) (pc' : Nat) (coldNext : Bool)
    (hlead : coldNext = true → p'.isLeader pc' = p.isLeader pc') :
    (coldNext && !p'.isLeader pc') = (coldNext && !p.isLeader pc') := by
  cases coldNext with
  | false => rfl
  | true => simp [hlead rfl]

/-- Extract `WinValid st.vm lw` for either window slot from `PackedIrStateValid st`. -/
theorem packedIrStateValid_getWin {st : PackedIrState} (hv : PackedIrStateValid st) (ws : UInt8) :
    ∀ lw, st.getWin ws = some lw → WinValid st.vm lw := by
  intro lw hlw
  unfold PackedIrState.getWin at hlw
  split at hlw
  · exact hv.1 lw hlw
  · exact hv.2 lw hlw

/-- Algebraic effective-vaddr congruence for `.ldx` (insulates passes from `loadWithCfg` / `loadFaultVm`). -/
theorem stepOpView_ldx_vaddr_eq (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (dst src1 src2 : Reg) (off1 off2 : Int16)
    (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (haddr : st.vm.getReg src1 + sextInt64 off1.toInt = st.vm.getReg src2 + sextInt64 off2.toInt)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.ldx w dst src1 off1) st coldNext =
      stepOpView p sys (.ldx w dst src2 off2) st coldNext := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hgr, haddr, hfc]

/-- Algebraic effective-vaddr congruence for `.stx` (insulates passes from `storeWithCfg` / `storeFaultVm`). -/
theorem stepOpView_stx_vaddr_eq (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (dst1 dst2 src : Reg) (off1 off2 : Int16)
    (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (haddr : st.vm.getReg dst1 + sextInt64 off1.toInt = st.vm.getReg dst2 + sextInt64 off2.toInt)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.stx w dst1 src off1) st coldNext =
      stepOpView p sys (.stx w dst2 src off2) st coldNext := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hgr, haddr, hfc]

/-- Algebraic effective-vaddr congruence for `.stImm`. -/
theorem stepOpView_stImm_vaddr_eq (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (dst1 dst2 : Reg) (off1 off2 : Int16) (imm : Int32)
    (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (haddr : st.vm.getReg dst1 + sextInt64 off1.toInt = st.vm.getReg dst2 + sextInt64 off2.toInt)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.stImm w dst1 off1 imm) st coldNext =
      stepOpView p sys (.stImm w dst2 off2 imm) st coldNext := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hgr, haddr, hfc]

/-- Algebraic spill-forwarding equation: `.ldx w dst src off` refines to `.alu64Reg .mov dst cachedReg`
    whenever `loadWithCfg p.cfg w (getReg src + sextInt64 off) = some (getReg cachedReg)`. -/
theorem stepOpView_ldx_eq_mov_of_load (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (dst src cachedReg : Reg) (off : Int16)
    (st : PackedIrState) (coldNext : Bool)
    (hload : st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg src + sextInt64 off.toInt) =
             some (st.vm.getReg cachedReg))
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.alu64Reg .mov dst cachedReg) st coldNext =
      stepOpView p sys (.ldx w dst src off) st coldNext := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, evalAlu64, IrOpView.slotSpan, hgr, hfc]
  change _ = match st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg src + sextInt64 off.toInt) with
             | none => _ | some _ => _
  rw [hload]

/-- Algebraic spill-forwarding equation for `.fastFrameLoad` → `.alu64Reg .mov`. -/
theorem stepOpView_fastFrameLoad_eq_mov_of_load (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (dst cachedReg : Reg) (off : Int16)
    (st : PackedIrState) (coldNext : Bool)
    (hload : st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) =
             some (st.vm.getReg cachedReg))
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.alu64Reg .mov dst cachedReg) st coldNext =
      stepOpView p sys (.fastFrameLoad w dst off) st coldNext := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, evalAlu64, IrOpView.slotSpan, hgr, hfc]
  change _ = match st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) with
             | none => _ | some _ => _
  rw [hload]

/-- Algebraic frame-lowering identity: `.fastFrameLoad w dst off` = `.ldx w dst 10 off`. -/
theorem stepOpView_fastFrameLoad_eq_ldx (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (dst : Reg) (off : Int16) (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.fastFrameLoad w dst off) st coldNext =
      stepOpView p sys (.ldx w dst 10 off) st coldNext := by
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hfc]

/-- Algebraic frame-lowering identity: `.fastFrameStoreReg w src off` = `.stx w 10 src off`. -/
theorem stepOpView_fastFrameStoreReg_eq_stx (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (src : Reg) (off : Int16) (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.fastFrameStoreReg w src off) st coldNext =
      stepOpView p sys (.stx w 10 src off) st coldNext := by
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hfc]

/-- Algebraic frame-lowering identity: `.fastFrameStoreImm w off imm` = `.stImm w 10 off imm`. -/
theorem stepOpView_fastFrameStoreImm_eq_stImm (p' p : PackedIrProg) (sys : SyscallHandler)
    (w : MemWidth) (off : Int16) (imm : Int32) (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.fastFrameStoreImm w off imm) st coldNext =
      stepOpView p sys (.stImm w 10 off imm) st coldNext := by
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hfc]

/-- Algebraic frame-bump identity: `.frameBump delta` = `.alu64Imm .add 10 delta`. -/
theorem stepOpView_frameBump_eq_add10 (p' p : PackedIrProg) (sys : SyscallHandler)
    (delta : Int32) (st : PackedIrState) (coldNext : Bool)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.frameBump delta) st coldNext =
      stepOpView p sys (.alu64Imm .add 10 delta) st coldNext := by
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, evalAlu64, IrOpView.slotSpan, hfc]

private theorem winValid_cu_dec {vm : VmState} {lw : LiveWindow} (h : WinValid vm lw) :
    WinValid { vm with cu := vm.cu - 1 } lw :=
  winValid_of_memLayoutEq h rfl (memLayoutEq_refl vm.mem)

/-- Algebraic windowed-load identity: `.fastWinLoad` = `.ldx` under any valid `WinSlot`
    (for BOTH `enableStackFrameGaps = false` and `enableStackFrameGaps = true`). -/
theorem stepOpView_fastWinLoad_eq_ldx (p' p : PackedIrProg) (sys : SyscallHandler)
    (ws : UInt8) (w : MemWidth) (dst base : Reg) (origOff : Int16) (delta : UInt16)
    (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (hwin : ∀ lw, st.getWin ws = some lw → WinValid st.vm lw)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.fastWinLoad ws w dst base origOff delta) st coldNext =
      stepOpView p sys (.ldx w dst base origOff) st coldNext := by
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hfc]
  cases hgap : p.cfg.enableStackFrameGaps with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hld : execFastWinLoad { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base origOff delta =
        ({ st.vm with cu := st.vm.cu - 1 }).mem.loadWithCfg p.cfg w
          (({ st.vm with cu := st.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt) := by
      rw [execFastWinLoad_eq_load _ _ (fun lw hlw => winValid_cu_dec (hwin lw hlw))]
      unfold GuestMem.loadWithCfg; simp [hgap]
    rw [hld]

/-- Algebraic windowed-store-reg identity: `.fastWinStoreReg` = `.stx` under any valid `WinSlot`. -/
theorem stepOpView_fastWinStoreReg_eq_stx (p' p : PackedIrProg) (sys : SyscallHandler)
    (ws : UInt8) (w : MemWidth) (base src : Reg) (origOff : Int16) (delta : UInt16)
    (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (hwin : ∀ lw, st.getWin ws = some lw → WinValid st.vm lw)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.fastWinStoreReg ws w base src origOff delta) st coldNext =
      stepOpView p sys (.stx w base src origOff) st coldNext := by
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hfc]
  cases hgap : p.cfg.enableStackFrameGaps with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hst : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base origOff delta
          (({ st.vm with cu := st.vm.cu - 1 }).getReg src) =
        ({ st.vm with cu := st.vm.cu - 1 }).mem.storeWithCfg p.cfg w
          (({ st.vm with cu := st.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
          (({ st.vm with cu := st.vm.cu - 1 }).getReg src) := by
      rw [execFastWinStore_eq_store _ _ (fun lw hlw => winValid_cu_dec (hwin lw hlw))]
      unfold GuestMem.storeWithCfg; simp [hgap]
    rw [hst]

/-- Algebraic windowed-store-imm identity: `.fastWinStoreImm` = `.stImm` under any valid `WinSlot`. -/
theorem stepOpView_fastWinStoreImm_eq_stImm (p' p : PackedIrProg) (sys : SyscallHandler)
    (ws : UInt8) (w : MemWidth) (base : Reg) (origOff : Int16) (delta : UInt16) (imm : Int32)
    (st : PackedIrState) (coldNext : Bool)
    (hcfg : p'.cfg = p.cfg)
    (hwin : ∀ lw, st.getWin ws = some lw → WinValid st.vm lw)
    (hlead : coldNext = true → p'.isLeader (st.vm.pc + 1) = p.isLeader (st.vm.pc + 1) := by simp) :
    stepOpView p' sys (.fastWinStoreImm ws w base origOff delta imm) st coldNext =
      stepOpView p sys (.stImm w base origOff imm) st coldNext := by
  have hfc := finCold_congr p' p (st.vm.pc + 1) coldNext hlead
  simp only [stepOpView, IrOpView.slotSpan, hcfg, hfc]
  cases hgap : p.cfg.enableStackFrameGaps with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hst : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base origOff delta
          (sext32To64 imm) =
        ({ st.vm with cu := st.vm.cu - 1 }).mem.storeWithCfg p.cfg w
          (({ st.vm with cu := st.vm.cu - 1 }).getReg base + sextInt64 origOff.toInt)
          (sext32To64 imm) := by
      rw [execFastWinStore_eq_store _ _ (fun lw hlw => winValid_cu_dec (hwin lw hlw))]
      unfold GuestMem.storeWithCfg; simp [hgap]
    rw [hst]

end AlgebraicStepOpView

/-! ## Part 3: Live-Register Quotient (`RegsAgreeOn`), `useMask` / `defMask`, & `stepOpView_congr_on_useMask` -/

section UseMaskCongruence

/-- Two `VmState`s agree on all architectural sBPF registers `r ∈ 0..10` whose bit is set in `mask`. -/
def RegsAgreeOn (mask : UInt16) (v1 v2 : VmState) : Prop :=
  ∀ r : Reg, r.toNat < 11 → (mask &&& regBit r) ≠ 0 → v1.getReg r = v2.getReg r

/-- Bitwise subset relation on 11-bit register masks (`a ⊆ b` iff `a &&& b = a`). -/
@[inline] def regMaskSub (a b : UInt16) : Prop :=
  (a &&& b) = a

theorem regMaskSub_refl (a : UInt16) : regMaskSub a a := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp

theorem regMaskSub_trans {a b c : UInt16} (h1 : regMaskSub a b) (h2 : regMaskSub b c) :
    regMaskSub a c := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have h1i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h1
  have h2i := congrArg (fun u : UInt16 => u.toBitVec.getLsbD i) h2
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and] at h1i h2i ⊢
  cases ha : a.toBitVec.getLsbD i <;> simp [ha] at h1i ⊢
  rw [h1i] at h2i; simpa using h2i

theorem regMaskSub_or_left (a b : UInt16) : regMaskSub a (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> simp

theorem regMaskSub_or_right (a b : UInt16) : regMaskSub b (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases b.toBitVec.getLsbD i <;> simp

theorem regMaskSub_zero_left (b : UInt16) : regMaskSub 0 b := by
  unfold regMaskSub; decide

private theorem regBit16_getLsbD {r : Reg} (hr : r.toNat < 11) (i : Nat) (hi : i < 16) :
    (regBit r).toBitVec.getLsbD i = decide (i = r.toNat) := by
  unfold regBit IrOpView.regBit; simp only [hr, ↓reduceIte]
  have hsh : ((1 : UInt16) <<< r.toUInt16).toBitVec.getLsbD i =
      (1#16 <<< (r.toUInt16.toBitVec.toNat % 16)).getLsbD i := rfl
  have hmod : r.toUInt16.toBitVec.toNat % 16 = r.toNat := by
    change r.toNat % 16 = r.toNat; exact Nat.mod_eq_of_lt (by omega)
  rw [hsh, BitVec.getLsbD_shiftLeft, hmod]
  by_cases hlt : i < r.toNat
  · have hne : i ≠ r.toNat := by omega
    simp [hi, hlt, hne]
  · by_cases heq : i = r.toNat
    · subst heq; simp [hi]
    · have hpos : i - r.toNat ≠ 0 := by omega
      have hb : (1#16 : BitVec 16).getLsbD (i - r.toNat) = false := by
        have : ∀ k : Fin 16, k.val ≠ 0 → (1#16 : BitVec 16).getLsbD k.val = false := by decide
        exact this ⟨i - r.toNat, by omega⟩ hpos
      simp [hi, hlt, heq, hb]

theorem regBit16_ne_zero_iff (r : Reg) (m : UInt16) (hr : r.toNat < 11) :
    (m &&& regBit r) ≠ 0 ↔ m.toBitVec.getLsbD r.toNat = true := by
  constructor
  · intro hne
    cases hb : m.toBitVec.getLsbD r.toNat with
    | true => rfl
    | false =>
      exfalso; apply hne
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, regBit16_getLsbD hr i hi]
      by_cases he : i = r.toNat
      · subst he; simp [hb]
      · simp [he]
  · intro ht h0
    have hi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD r.toNat) h0
    simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, ht,
               regBit16_getLsbD hr r.toNat (by omega), decide_true, Bool.true_and] at hi
    have hz : (0 : UInt16).toBitVec.getLsbD r.toNat = false := by simp
    rw [hz] at hi; cases hi

theorem regBit16_live_of_sub {a b : UInt16} {r : Reg} (hr : r.toNat < 11)
    (hsub : regMaskSub a b) (ha : (a &&& regBit r) ≠ 0) :
    (b &&& regBit r) ≠ 0 := by
  rw [regBit16_ne_zero_iff r a hr] at ha
  rw [regBit16_ne_zero_iff r b hr]
  have hi := congrArg (fun u : UInt16 => u.toBitVec.getLsbD r.toNat) hsub
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, ha] at hi
  simpa using hi

theorem regsAgreeOn_refl (m : UInt16) (v : VmState) : RegsAgreeOn m v v :=
  fun _ _ _ => rfl

theorem regsAgreeOn_symm {m : UInt16} {v1 v2 : VmState} (h : RegsAgreeOn m v1 v2) :
    RegsAgreeOn m v2 v1 :=
  fun r hr hb => (h r hr hb).symm

theorem regsAgreeOn_trans {m : UInt16} {v1 v2 v3 : VmState}
    (h1 : RegsAgreeOn m v1 v2) (h2 : RegsAgreeOn m v2 v3) : RegsAgreeOn m v1 v3 :=
  fun r hr hb => (h1 r hr hb).trans (h2 r hr hb)

theorem regsAgreeOn_mono {m1 m2 : UInt16} {v1 v2 : VmState}
    (hsub : regMaskSub m1 m2) (h : RegsAgreeOn m2 v1 v2) : RegsAgreeOn m1 v1 v2 :=
  fun r hr hb => h r hr (regBit16_live_of_sub hr hsub hb)

theorem regsAgreeOn_getReg {m : UInt16} {v1 v2 : VmState} {r : Reg}
    (h : RegsAgreeOn m v1 v2) (hr : r.toNat < 11) (hsub : regMaskSub (regBit r) m) :
    v1.getReg r = v2.getReg r := by
  apply h r hr
  apply regBit16_live_of_sub hr hsub
  rw [regBit16_ne_zero_iff r (regBit r) hr, regBit16_getLsbD hr r.toNat (by omega)]
  simp

/-- Writing the same value to `dst` in both states establishes `RegsAgreeOn m` from
    `RegsAgreeOn (m &&& ~~~regBit dst)`. -/
theorem regsAgreeOn_setReg {m : UInt16} {v1 v2 : VmState} (dst : Reg) (val1 val2 : UInt64)
    (hwf1 : RegsWf v1) (hwf2 : RegsWf v2)
    (hval : dst.toNat < 11 → (m &&& regBit dst) ≠ 0 → val1 = val2)
    (hrest : RegsAgreeOn (m &&& ~~~regBit dst) v1 v2) :
    RegsAgreeOn m (v1.setReg dst val1) (v2.setReg dst val2) := by
  intro r hr hbit
  by_cases heq : r = dst
  · subst heq
    rw [vmState_getReg_setReg_self v1 r val1 (by unfold RegsWf at hwf1; omega),
        vmState_getReg_setReg_self v2 r val2 (by unfold RegsWf at hwf2; omega)]
    exact hval hr hbit
  · rw [vmState_getReg_setReg_ne v1 dst r val1 heq,
        vmState_getReg_setReg_ne v2 dst r val2 heq]
    apply hrest r hr
    rw [regBit16_ne_zero_iff r _ hr] at hbit ⊢
    have hneNat : r.toNat ≠ dst.toNat := fun h => heq (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hdFalse : (regBit dst).toBitVec.getLsbD r.toNat = false := by
      by_cases hd : dst.toNat < 11
      · rw [regBit16_getLsbD hd r.toNat (by omega)]; simp [hneNat]
      · unfold regBit IrOpView.regBit; simp [hd]
    simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not,
          show r.toNat < 16 by omega, hbit, hdFalse]

/-- Dead-scratch write on the right (`p1` writes dead temp `dst` outside `m`) preserves `RegsAgreeOn m`! -/
theorem regsAgreeOn_setReg_right_dead {m : UInt16} {v1 v2 : VmState} (dst : Reg) (val : UInt64)
    (hdead : (m &&& regBit dst) = 0)
    (h : RegsAgreeOn m v1 v2) :
    RegsAgreeOn m v1 (v2.setReg dst val) := by
  intro r hr hbit
  have hne : r ≠ dst := by
    intro heq; subst heq; exact hbit hdead
  rw [vmState_getReg_setReg_ne v2 dst r val hne]
  exact h r hr hbit

/-- Dead-scratch write on the left preserves `RegsAgreeOn m`! -/
theorem regsAgreeOn_setReg_left_dead {m : UInt16} {v1 v2 : VmState} (dst : Reg) (val : UInt64)
    (hdead : (m &&& regBit dst) = 0)
    (h : RegsAgreeOn m v1 v2) :
    RegsAgreeOn m (v1.setReg dst val) v2 :=
  regsAgreeOn_symm (regsAgreeOn_setReg_right_dead dst val hdead (regsAgreeOn_symm h))

/-- Exact architectural register read-footprint `useMask op` of `stepOpView` (for all 30 tags). -/
@[inline] def useMask (op : IrOpView) : UInt16 :=
  match op with
  | .empty | .nop _ | .ja _ | .lddw _ _ => 0
  | .alu64Imm aop dst _ | .alu32Imm aop dst _ =>
    if aop == .mov then 0 else regBit dst
  | .alu64Reg aop dst src | .alu32Reg aop dst src =>
    if aop == .mov then regBit src
    else if aop == .neg then regBit dst
    else regBit dst ||| regBit src
  | .endian _ dst => regBit dst
  | .ldx _ _ src _ | .fastWinLoad _ _ _ src _ _ => regBit src
  | .stx _ dst src _ | .fastWinStoreReg _ _ dst src _ _ => regBit dst ||| regBit src
  | .stImm _ dst _ _ | .fastWinStoreImm _ _ dst _ _ _ => regBit dst
  | .frameBump _ | .fastFrameLoad _ _ _ | .fastFrameStoreImm _ _ _ => regBit 10
  | .fastFrameStoreReg _ src _ => regBit 10 ||| regBit src
  | .checkedWindow _ _ base _ _ => regBit base
  | .jcc64Imm _ dst _ _ | .jcc32Imm _ dst _ _ => regBit dst
  | .jcc64Reg _ dst src _ | .jcc32Reg _ dst src _ => regBit dst ||| regBit src
  | .callImm _ => calleeSavedMask
  | .callSyscall _ | .callReg _ => allRegsMask
  | .exit => exitUseMask
  | .fusedCmpBranch _ isImm aop _ dst src _ _ _ =>
    (if aop == .mov then 0 else regBit dst) ||| (if isImm then 0 else regBit src)
  | .macroOp kind _ _ _ r0 r1 r2 r3 arg0 _ =>
    match kind with
    | .rot64Imm | .rot32Imm | .zextShift64 | .sextShift64 | .ubfx64 | .leaImm64 => regBit r1
    | .csel64 =>
      let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
      let cmpRhs := ((arg0 >>> 16) &&& 0xFF).toUInt8
      regBit r1 ||| regBit r2 ||| regBit r3 ||| (if isImmCmp then 0 else regBit cmpRhs)
    | .boolCset64 =>
      let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
      regBit r1 ||| (if isImmCmp then 0 else regBit r2)
    | .satSub64 | .uMin64 | .uMax64 | .shiftAdd64 => regBit r1 ||| regBit r2
    | .u128Add | .u128Sub => regBit r0 ||| regBit r1 ||| regBit r2 ||| regBit r3
    | .constUdiv64 | .constUdiv32 => regBit r0
    | .pubkeyEqBranch | .winLoadPair64 | .winStorePair64 => allRegsMask

/-- Exact architectural register kill-footprint `defMask op` (overwritten registers that do NOT need
    prior agreement for `outMask` to hold after `stepOpView`). -/
@[inline] def defMask (op : IrOpView) : UInt16 :=
  match op with
  | .exit => calleeSavedMask
  | .callImm _ => regBit 10
  | .callSyscall _ | .callReg _ => 0
  | _ => op.defRegMask

/-- Full VM + `PackedIrState` agreement modulo architectural registers outside `mask`. -/
structure StateAgreeOn (mask : UInt16) (s1 s2 : PackedIrState) : Prop where
  pcEq              : s1.vm.pc = s2.vm.pc
  cuEq              : s1.vm.cu = s2.vm.cu
  framesEq          : s1.vm.frames = s2.vm.frames
  memEq             : s1.vm.mem = s2.vm.mem
  faultVaddrEq      : s1.vm.faultVaddr = s2.vm.faultVaddr
  faultLenEq        : s1.vm.faultLen = s2.vm.faultLen
  faultKindEq       : s1.vm.faultKind = s2.vm.faultKind
  returnDataEq      : s1.vm.returnData = s2.vm.returnData
  returnProgramIdEq : s1.vm.returnProgramId = s2.vm.returnProgramId
  regsSizeEq        : s1.vm.regs.size = s2.vm.regs.size
  regsHiEq          : ∀ i, 11 ≤ i → i < s2.vm.regs.size → s1.vm.regs[i]! = s2.vm.regs[i]!
  coldEq            : s1.coldMidBlock = s2.coldMidBlock
  wf1               : RegsWf s1.vm
  wf2               : RegsWf s2.vm
  valid1            : PackedIrStateValid s1
  valid2            : PackedIrStateValid s2
  regsAgree         : RegsAgreeOn mask s1.vm s2.vm

theorem StateAgreeOn.vmObsEq {m : UInt16} {s1 s2 : PackedIrState} (h : StateAgreeOn m s1 s2) :
    VmObsEq s1.vm s2.vm :=
  ⟨h.pcEq, h.cuEq, h.framesEq, h.memEq⟩

theorem StateAgreeOn.mono {m1 m2 : UInt16} {s1 s2 : PackedIrState}
    (hsub : regMaskSub m1 m2) (h : StateAgreeOn m2 s1 s2) : StateAgreeOn m1 s1 s2 :=
  { h with regsAgree := regsAgreeOn_mono hsub h.regsAgree }

theorem StateAgreeOn.getReg_eq {m : UInt16} {s1 s2 : PackedIrState} (h : StateAgreeOn m s1 s2)
    (r : Reg) (hsub : r.toNat < 11 → regMaskSub (regBit r) m) :
    s1.vm.getReg r = s2.vm.getReg r := by
  by_cases hr : r.toNat < 11
  · exact regsAgreeOn_getReg h.regsAgree hr (hsub hr)
  · unfold VmState.getReg
    by_cases hlt : r.toNat < s2.vm.regs.size
    · exact h.regsHiEq r.toNat (by omega) hlt
    · rw [getElem!_neg _ _ (by rw [h.regsSizeEq]; omega), getElem!_neg _ _ hlt]

theorem StateAgreeOn.vm_eq_of_allRegs {s1 s2 : PackedIrState}
    (h : StateAgreeOn allRegsMask s1 s2) : s1.vm = s2.vm := by
  have hregs : s1.vm.regs = s2.vm.regs := by
    apply Array.ext
    · exact h.regsSizeEq
    · intro i hi1 hi2
      rw [← getElem!_pos (c := s1.vm.regs) i hi1, ← getElem!_pos (c := s2.vm.regs) i hi2]
      by_cases hi11 : i < 11
      · have hr : (UInt8.ofNat i).toNat = i := by
          simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show i < 256 by omega)]
        have hbit : regMaskSub (regBit (UInt8.ofNat i)) allRegsMask := by
          unfold regMaskSub regBit IrOpView.regBit allRegsMask
          simp only [hr, hi11, ↓reduceIte]
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
          have hsh : ((1 : UInt16) <<< (UInt8.ofNat i).toUInt16).toBitVec.getLsbD k =
              decide (k = i) := by
            have := regBit16_getLsbD (r := UInt8.ofNat i) (by omega) k hk
            unfold regBit IrOpView.regBit at this
            simpa [hr, hi11] using this
          rw [hsh]
          by_cases hki : k = i
          · subst hki
            have ha : ∀ x : Fin 11, (0x07FF : UInt16).toBitVec.getLsbD x.val = true := by decide
            simp [ha ⟨k, hi11⟩]
          · simp [hki]
        have hg := h.getReg_eq (UInt8.ofNat i) (fun _ => hbit)
        unfold VmState.getReg at hg
        rwa [hr] at hg
      · exact h.regsHiEq i (by omega) hi2
  cases v1 : s1.vm; cases v2 : s2.vm
  have hpc := h.pcEq; have hcu := h.cuEq; have hfr := h.framesEq; have hmem := h.memEq
  have hfv := h.faultVaddrEq; have hfl := h.faultLenEq; have hfk := h.faultKindEq
  have hrd := h.returnDataEq; have hrp := h.returnProgramIdEq
  rw [v1, v2] at hregs hpc hcu hfr hmem hfv hfl hfk hrd hrp
  dsimp only at hregs hpc hcu hfr hmem hfv hfl hfk hrd hrp
  subst hregs; subst hpc; subst hcu; subst hfr; subst hmem; subst hfv; subst hfl; subst hfk; subst hrd; subst hrp
  rfl

/-- Outcome-level relational agreement parameterized by a post-state relation `R`. -/
def StepOutcomeObsRel (R : PackedIrState → PackedIrState → Prop) :
    PackedStepOutcome → PackedStepOutcome → Prop
  | .halt c1 v1, .halt c2 v2 =>
    OutcomeObsEq (.halt c1 v1) (.halt c2 v2)
  | .haltSpan e1 c1 v1 sv1, .haltSpan e2 c2 v2 sv2 =>
    e1 = e2 ∧ OutcomeObsEq (.halt c1 v1) (.halt c2 v2) ∧
    ∀ k, 1 ≤ k → k ≤ e1 → OutcomeObsEq (.halt .outOfCompute (sv1 k)) (.halt .outOfCompute (sv2 k))
  | .cont st1, .cont st2 =>
    R st1 st2
  | .contSpan e1 st1 sv1, .contSpan e2 st2 sv2 =>
    e1 = e2 ∧ R st1 st2 ∧
    ∀ k, 1 ≤ k → k ≤ e1 → OutcomeObsEq (.halt .outOfCompute (sv1 k)) (.halt .outOfCompute (sv2 k))
  | _, _ => False

private theorem regsHiEq_setReg_wr {v1 v2 : VmState} (hsz : v1.regs.size = v2.regs.size)
    (hhi : ∀ i, 11 ≤ i → i < v2.regs.size → v1.regs[i]! = v2.regs[i]!)
    (dst : Reg) (val : UInt64) :
    ∀ i, 11 ≤ i → i < (v2.setReg dst val).regs.size →
      (v1.setReg dst val).regs[i]! = (v2.setReg dst val).regs[i]! := by
  intro i hi hlt
  unfold VmState.setReg at hlt ⊢
  rw [array_set_bang_size] at hlt
  by_cases heq : dst.toNat = i
  · subst heq
    rw [getElem_bang_set_bang_self _ _ _ (by rw [hsz]; exact hlt),
        getElem_bang_set_bang_self _ _ _ hlt]
  · rw [getElem_bang_set_bang_ne _ _ _ _ heq,
        getElem_bang_set_bang_ne _ _ _ _ heq]
    exact hhi i hi hlt

private theorem stateAgreeOn_setReg_step {inM outM : UInt16} {s1 s2 : PackedIrState}
    (h : StateAgreeOn inM s1 s2) (dst : Reg) (val : UInt64) (deltaCu : Int64) (nextPc : Nat)
    (cold' : Bool)
    (hout : regMaskSub (outM &&& ~~~regBit dst) inM) :
    StateAgreeOn outM
      ({ s1 with vm := { s1.vm with cu := s1.vm.cu - deltaCu }, coldMidBlock := cold' }.setReg dst val nextPc)
      ({ s2 with vm := { s2.vm with cu := s2.vm.cu - deltaCu }, coldMidBlock := cold' }.setReg dst val nextPc) where
  pcEq              := rfl
  cuEq              := by simp [PackedIrState.setReg, VmState.setReg, h.cuEq]
  framesEq          := by simp [PackedIrState.setReg, VmState.setReg, h.framesEq]
  memEq             := by simp [PackedIrState.setReg, VmState.setReg, h.memEq]
  faultVaddrEq      := by simp [PackedIrState.setReg, VmState.setReg, h.faultVaddrEq]
  faultLenEq        := by simp [PackedIrState.setReg, VmState.setReg, h.faultLenEq]
  faultKindEq       := by simp [PackedIrState.setReg, VmState.setReg, h.faultKindEq]
  returnDataEq      := by simp [PackedIrState.setReg, VmState.setReg, h.returnDataEq]
  returnProgramIdEq := by simp [PackedIrState.setReg, VmState.setReg, h.returnProgramIdEq]
  regsSizeEq        := by simp [PackedIrState.setReg, VmState.setReg, h.regsSizeEq]
  regsHiEq          := regsHiEq_setReg_wr h.regsSizeEq h.regsHiEq dst val
  coldEq            := rfl
  wf1               := setReg_preserves_regsWf _ _ _ h.wf1
  wf2               := setReg_preserves_regsWf _ _ _ h.wf2
  valid1            := PackedIrState.valid_setReg
                         (PackedIrState.valid_of_vm_update h.valid1 rfl (memLayoutEq_refl _)) dst val nextPc
  valid2            := PackedIrState.valid_setReg
                         (PackedIrState.valid_of_vm_update h.valid2 rfl (memLayoutEq_refl _)) dst val nextPc
  regsAgree         := regsAgreeOn_setReg dst val val h.wf1 h.wf2 (fun _ _ => rfl)
                         (regsAgreeOn_mono hout h.regsAgree)

private theorem stateAgreeOn_setReg2_step {inM outM : UInt16} {s1 s2 : PackedIrState}
    (h : StateAgreeOn inM s1 s2) (d1 : Reg) (v1 : UInt64) (d2 : Reg) (v2 : UInt64)
    (deltaCu : Int64) (nextPc : Nat)
    (hout : regMaskSub (outM &&& ~~~(regBit d1 ||| regBit d2)) inM) :
    StateAgreeOn outM
      ({ s1 with vm := { s1.vm with cu := s1.vm.cu - deltaCu } }.setReg2 d1 v1 d2 v2 nextPc)
      ({ s2 with vm := { s2.vm with cu := s2.vm.cu - deltaCu } }.setReg2 d1 v1 d2 v2 nextPc) := by
  have hsub2 : regMaskSub ((outM &&& ~~~regBit d2) &&& ~~~regBit d1) inM := by
    apply regMaskSub_trans _ hout
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, UInt16.toBitVec_not,
               BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases outM.toBitVec.getLsbD i <;> cases (regBit d1).toBitVec.getLsbD i <;>
      cases (regBit d2).toBitVec.getLsbD i <;> rfl
  have hstep1 := stateAgreeOn_setReg_step (outM := outM &&& ~~~regBit d2) h d1 v1 deltaCu nextPc s1.coldMidBlock hsub2
  refine
    { pcEq              := rfl
      cuEq              := by simp [PackedIrState.setReg2, VmState.setReg, h.cuEq]
      framesEq          := by simp [PackedIrState.setReg2, VmState.setReg, h.framesEq]
      memEq             := by simp [PackedIrState.setReg2, VmState.setReg, h.memEq]
      faultVaddrEq      := by simp [PackedIrState.setReg2, VmState.setReg, h.faultVaddrEq]
      faultLenEq        := by simp [PackedIrState.setReg2, VmState.setReg, h.faultLenEq]
      faultKindEq       := by simp [PackedIrState.setReg2, VmState.setReg, h.faultKindEq]
      returnDataEq      := by simp [PackedIrState.setReg2, VmState.setReg, h.returnDataEq]
      returnProgramIdEq := by simp [PackedIrState.setReg2, VmState.setReg, h.returnProgramIdEq]
      regsSizeEq        := by simp [PackedIrState.setReg2, VmState.setReg, h.regsSizeEq]
      regsHiEq          := regsHiEq_setReg_wr
                             (by simp [VmState.setReg, h.regsSizeEq])
                             (regsHiEq_setReg_wr h.regsSizeEq h.regsHiEq d1 v1) d2 v2
      coldEq            := h.coldEq
      wf1               := setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ h.wf1)
      wf2               := setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ h.wf2)
      valid1            := PackedIrState.valid_setReg2
                             (PackedIrState.valid_of_vm_update h.valid1 rfl (memLayoutEq_refl _)) d1 v1 d2 v2 nextPc
      valid2            := PackedIrState.valid_setReg2
                             (PackedIrState.valid_of_vm_update h.valid2 rfl (memLayoutEq_refl _)) d1 v1 d2 v2 nextPc
      regsAgree         := regsAgreeOn_setReg d2 v2 v2
                             (setReg_preserves_regsWf _ _ _ h.wf1)
                             (setReg_preserves_regsWf _ _ _ h.wf2)
                             (fun _ _ => rfl) hstep1.regsAgree }

private theorem stepMacroCond_congr_obs {R : PackedIrState → PackedIrState → Prop}
    {s1 s2 next1 next2 : PackedIrState} {cost : Nat} {oocPc : Nat → Nat}
    (hobs : VmObsEq s1.vm s2.vm) (hR : R next1 next2) :
    StepOutcomeObsRel R (stepMacroCond s1 cost oocPc next1) (stepMacroCond s2 cost oocPc next2) := by
  obtain ⟨hpc, hcu, hfr, hmem⟩ := hobs
  unfold stepMacroCond; dsimp only
  rw [hcu]
  by_cases hlt : s2.vm.cu.toInt < (Nat.max 1 cost : Int)
  · simp only [hlt, ↓reduceIte]
    by_cases hk : s2.vm.cu.toInt.toNat ≤ 1
    · simp only [hk, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, hfr, hmem, fun h => by cases h⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨rfl, ⟨rfl, rfl, rfl, hfr, hmem, fun h => by cases h⟩,
             fun _ _ _ => ⟨rfl, rfl, by rw [hcu], hfr, hmem, fun h => by cases h⟩⟩
  · simp only [hlt, ↓reduceIte]
    by_cases hc : Nat.max 1 cost ≤ 1
    · simp only [hc, ↓reduceIte]; exact hR
    · simp only [hc, ↓reduceIte]
      exact ⟨rfl, hR, fun _ _ _ => ⟨rfl, rfl, by rw [hcu], hfr, hmem, fun h => by cases h⟩⟩

private theorem maskSub_and_not_zero16 (a : UInt16) : (a &&& ~~~(0 : UInt16)) = a := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem stateAgreeOn_of_vm_eq_clearWins {outM : UInt16} {vm : VmState} (cold' : Bool)
    (hwf : RegsWf vm) :
    StateAgreeOn outM (PackedIrState.clearWins vm cold') (PackedIrState.clearWins vm cold') where
  pcEq := rfl; cuEq := rfl; framesEq := rfl; memEq := rfl
  faultVaddrEq := rfl; faultLenEq := rfl; faultKindEq := rfl
  returnDataEq := rfl; returnProgramIdEq := rfl
  regsSizeEq := rfl; regsHiEq := fun _ _ _ => rfl
  coldEq := rfl; wf1 := hwf; wf2 := hwf
  valid1 := PackedIrState.valid_clearWins _ _; valid2 := PackedIrState.valid_clearWins _ _
  regsAgree := regsAgreeOn_refl _ _

private theorem exit_restore_regsAgree {outM : UInt16} {v1 v2 : VmState} (fr : CallFrame)
    (hwf1 : RegsWf v1) (hwf2 : RegsWf v2)
    (h : RegsAgreeOn (outM &&& ~~~calleeSavedMask) v1 v2) :
    RegsAgreeOn outM
      (v1.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8
        |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10)
      (v2.setReg 6 fr.savedR6 |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8
        |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10) := by
  intro r hr hbit
  have h11 : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨ r.toNat = 5 ∨
             r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
  have hrEq : r = UInt8.ofNat r.toNat := (UInt8.ofNat_toNat).symm
  have hsz1 : 11 ≤ v1.regs.size := hwf1
  have hsz2 : 11 ≤ v2.regs.size := hwf2
  rcases h11 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 0 = _
    repeat rw [vmState_getReg_setReg_ne _ _ 0 _ (by decide)]
    apply h 0 (by decide)
    rw [regBit16_ne_zero_iff 0 _ (by decide)]; rw [hrEq, h0] at hbit
    have hb := (regBit16_ne_zero_iff 0 outM (by decide)).mp hbit
    simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, calleeSavedMask, hb]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 1 = _
    repeat rw [vmState_getReg_setReg_ne _ _ 1 _ (by decide)]
    apply h 1 (by decide)
    rw [regBit16_ne_zero_iff 1 _ (by decide)]; rw [hrEq, h0] at hbit
    have hb := (regBit16_ne_zero_iff 1 outM (by decide)).mp hbit
    simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, calleeSavedMask, hb]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 2 = _
    repeat rw [vmState_getReg_setReg_ne _ _ 2 _ (by decide)]
    apply h 2 (by decide)
    rw [regBit16_ne_zero_iff 2 _ (by decide)]; rw [hrEq, h0] at hbit
    have hb := (regBit16_ne_zero_iff 2 outM (by decide)).mp hbit
    simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, calleeSavedMask, hb]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 3 = _
    repeat rw [vmState_getReg_setReg_ne _ _ 3 _ (by decide)]
    apply h 3 (by decide)
    rw [regBit16_ne_zero_iff 3 _ (by decide)]; rw [hrEq, h0] at hbit
    have hb := (regBit16_ne_zero_iff 3 outM (by decide)).mp hbit
    simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, calleeSavedMask, hb]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 4 = _
    repeat rw [vmState_getReg_setReg_ne _ _ 4 _ (by decide)]
    apply h 4 (by decide)
    rw [regBit16_ne_zero_iff 4 _ (by decide)]; rw [hrEq, h0] at hbit
    have hb := (regBit16_ne_zero_iff 4 outM (by decide)).mp hbit
    simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, calleeSavedMask, hb]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 5 = _
    repeat rw [vmState_getReg_setReg_ne _ _ 5 _ (by decide)]
    apply h 5 (by decide)
    rw [regBit16_ne_zero_iff 5 _ (by decide)]; rw [hrEq, h0] at hbit
    have hb := (regBit16_ne_zero_iff 5 outM (by decide)).mp hbit
    simp [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, calleeSavedMask, hb]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 6 = _
    rw [vmState_getReg_setReg_ne _ 10 6 _ (by decide), vmState_getReg_setReg_ne _ 9 6 _ (by decide),
        vmState_getReg_setReg_ne _ 8 6 _ (by decide), vmState_getReg_setReg_ne _ 7 6 _ (by decide),
        vmState_getReg_setReg_self _ 6 _ (by omega),
        vmState_getReg_setReg_ne _ 10 6 _ (by decide), vmState_getReg_setReg_ne _ 9 6 _ (by decide),
        vmState_getReg_setReg_ne _ 8 6 _ (by decide), vmState_getReg_setReg_ne _ 7 6 _ (by decide),
        vmState_getReg_setReg_self _ 6 _ (by omega)]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 7 = _
    rw [vmState_getReg_setReg_ne _ 10 7 _ (by decide), vmState_getReg_setReg_ne _ 9 7 _ (by decide),
        vmState_getReg_setReg_ne _ 8 7 _ (by decide),
        vmState_getReg_setReg_self _ 7 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_ne _ 10 7 _ (by decide), vmState_getReg_setReg_ne _ 9 7 _ (by decide),
        vmState_getReg_setReg_ne _ 8 7 _ (by decide),
        vmState_getReg_setReg_self _ 7 _ (by simp [VmState.setReg]; omega)]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 8 = _
    rw [vmState_getReg_setReg_ne _ 10 8 _ (by decide), vmState_getReg_setReg_ne _ 9 8 _ (by decide),
        vmState_getReg_setReg_self _ 8 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_ne _ 10 8 _ (by decide), vmState_getReg_setReg_ne _ 9 8 _ (by decide),
        vmState_getReg_setReg_self _ 8 _ (by simp [VmState.setReg]; omega)]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 9 = _
    rw [vmState_getReg_setReg_ne _ 10 9 _ (by decide),
        vmState_getReg_setReg_self _ 9 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_ne _ 10 9 _ (by decide),
        vmState_getReg_setReg_self _ 9 _ (by simp [VmState.setReg]; omega)]
  · rw [hrEq, h0]; change (v1.setReg 6 _ |>.setReg 7 _ |>.setReg 8 _ |>.setReg 9 _ |>.setReg 10 _).getReg 10 = _
    rw [vmState_getReg_setReg_self _ 10 _ (by simp [VmState.setReg]; omega),
        vmState_getReg_setReg_self _ 10 _ (by simp [VmState.setReg]; omega)]

/-- **Semantic Read-Footprint Agreement (`stepOpView_congr_on_useMask`):**
    If two states `s1`, `s2` agree on `inMask` containing `useMask op ||| (outMask &&& ~~~defMask op)`
    (plus identical windows only for the 3 window-cached macros `pubkeyEqBranch`/`winLoadPair64`/`winStorePair64`),
    then stepping `op` in `p'` vs `p` yields observationally equivalent outcomes whose continuing
    states agree on `outMask`! -/
theorem stepOpView_congr_on_useMask (p' p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (op : IrOpView) (s1 s2 : PackedIrState) (coldNext : Bool)
    (inMask outMask : UInt16)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (htail : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (s2.vm.pc + 1) = p.getSlot (s2.vm.pc + 1) ∧
      p'.getSlot (s2.vm.pc + 3) = p.getSlot (s2.vm.pc + 3))
    (hwinMacro : (∃ sp ct ca r0 r1 r2 r3 a0 a1,
        op = .macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1 ∨
        op = .macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1 ∨
        op = .macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) →
      s1.win0 = s2.win0 ∧ s1.win1 = s2.win1)
    (huse : regMaskSub (useMask op) inMask)
    (hout : regMaskSub (outMask &&& ~~~defMask op) inMask)
    (hS : StateAgreeOn inMask s1 s2) :
    StepOutcomeObsRel (StateAgreeOn outMask)
      (stepOpView p' sys op s1 coldNext) (stepOpView p sys op s2 coldNext) := by
  have hL : ∀ x, p'.isLeader x = p.isLeader x := hhdr.isLeader_eq
  have hgr : ∀ (v : VmState) (r : Reg), ({ v with cu := v.cu - 1 }).getReg r = v.getReg r := fun _ _ => rfl
  have hpc : s1.vm.pc = s2.vm.pc := hS.pcEq
  have hcu : s1.vm.cu = s2.vm.cu := hS.cuEq
  have hfr : s1.vm.frames = s2.vm.frames := hS.framesEq
  have hmem : s1.vm.mem = s2.vm.mem := hS.memEq
  have hget : ∀ r : Reg, regMaskSub (regBit r) (useMask op) → s1.vm.getReg r = s2.vm.getReg r :=
    fun r hr => hS.getReg_eq r (fun _ => regMaskSub_trans hr huse)
  have hStoreCont : ∀ (mem' : GuestMem) (hml1 : MemLayoutEq s1.vm.mem mem') (hml2 : MemLayoutEq s2.vm.mem mem')
      (hsub : regMaskSub outM inMask → False → True), True := fun _ _ _ _ => trivial
  cases op with
  | empty =>
    simp only [stepOpView]
    exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
  | alu64Imm aop dst imm =>
    have hvalEq : evalAlu64 p.version aop true (s1.vm.getReg dst) (sext32To64 imm) =
                  evalAlu64 p.version aop true (s2.vm.getReg dst) (sext32To64 imm) := by
      cases aop with
      | mov => rfl
      | _ =>
        have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
        rw [hd]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.version_eq, hL, hpc, hgr, hvalEq]
    cases evalAlu64 p.version aop true (s2.vm.getReg dst) (sext32To64 imm) with
    | none => exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
    | some v => exact stateAgreeOn_setReg_step hS dst v 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | alu64Reg aop dst src =>
    have hvalEq : evalAlu64 p.version aop false (s1.vm.getReg dst) (s1.vm.getReg src) =
                  evalAlu64 p.version aop false (s2.vm.getReg dst) (s2.vm.getReg src) := by
      cases aop with
      | mov =>
        have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp [useMask, regMaskSub_refl])
        simp [evalAlu64, hs]
      | neg =>
        have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
        simp [evalAlu64, hd]
      | _ =>
        have hd : s1.vm.getReg dst = s2.vm.getReg dst :=
          hget dst (by simp only [useMask]; exact regMaskSub_or_left _ _)
        have hs : s1.vm.getReg src = s2.vm.getReg src :=
          hget src (by simp only [useMask]; exact regMaskSub_or_right _ _)
        rw [hd, hs]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.version_eq, hL, hpc, hgr, hvalEq]
    cases evalAlu64 p.version aop false (s2.vm.getReg dst) (s2.vm.getReg src) with
    | none => exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
    | some v => exact stateAgreeOn_setReg_step hS dst v 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | alu32Imm aop dst imm =>
    have hvalEq : evalAlu32 p.version aop true (s1.vm.getReg dst) (sext32To64 imm) =
                  evalAlu32 p.version aop true (s2.vm.getReg dst) (sext32To64 imm) := by
      cases aop with
      | mov => rfl
      | _ =>
        have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
        rw [hd]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.version_eq, hL, hpc, hgr, hvalEq]
    cases evalAlu32 p.version aop true (s2.vm.getReg dst) (sext32To64 imm) with
    | none => exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
    | some v => exact stateAgreeOn_setReg_step hS dst v 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | alu32Reg aop dst src =>
    have hvalEq : evalAlu32 p.version aop false (s1.vm.getReg dst) (s1.vm.getReg src) =
                  evalAlu32 p.version aop false (s2.vm.getReg dst) (s2.vm.getReg src) := by
      cases aop with
      | mov =>
        have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp [useMask, regMaskSub_refl])
        simp [evalAlu32, hs]
      | neg =>
        have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
        simp [evalAlu32, hd]
      | _ =>
        have hd : s1.vm.getReg dst = s2.vm.getReg dst :=
          hget dst (by simp only [useMask]; exact regMaskSub_or_left _ _)
        have hs : s1.vm.getReg src = s2.vm.getReg src :=
          hget src (by simp only [useMask]; exact regMaskSub_or_right _ _)
        rw [hd, hs]
    simp only [stepOpView, IrOpView.slotSpan, hhdr.version_eq, hL, hpc, hgr, hvalEq]
    cases evalAlu32 p.version aop false (s2.vm.getReg dst) (s2.vm.getReg src) with
    | none => exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
    | some v => exact stateAgreeOn_setReg_step hS dst v 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | endian k dst =>
    have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hd]
    exact stateAgreeOn_setReg_step hS dst _ 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | lddw dst imm64 =>
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc]
    exact stateAgreeOn_setReg_step hS dst imm64 1 (s2.vm.pc + 2) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | ldx w dst src off =>
    have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp [useMask, regMaskSub_refl])
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfg_eq, hL, hpc, hgr, hs]
    have hldEq : s1.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg src + sextInt64 off.toInt) =
                 s2.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg src + sextInt64 off.toInt) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.loadWithCfg p.cfg w _ with | none => _ | some _ => _)
                               (match s2.vm.mem.loadWithCfg p.cfg w _ with | none => _ | some _ => _)
    rw [hldEq]
    cases s2.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg src + sextInt64 off.toInt) with
    | none => exact ⟨rfl, by simp [loadFaultVm, hpc], by simp [loadFaultVm, hcu],
                     by simp [loadFaultVm, hfr], by simp [loadFaultVm, hmem], fun h => by cases h⟩
    | some v => exact stateAgreeOn_setReg_step hS dst v 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | stx w dst src off =>
    have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp only [useMask]; exact regMaskSub_or_left _ _)
    have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp only [useMask]; exact regMaskSub_or_right _ _)
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfg_eq, hL, hpc, hgr, hd, hs]
    have hstEq : s1.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg dst + sextInt64 off.toInt) (s2.vm.getReg src) =
                 s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg dst + sextInt64 off.toInt) (s2.vm.getReg src) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
                               (match s2.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
    rw [hstEq]
    cases hst : s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg dst + sextInt64 off.toInt) (s2.vm.getReg src) with
    | none => exact ⟨rfl, by simp [storeFaultVm, hpc], by simp [storeFaultVm, hcu],
                     by simp [storeFaultVm, hfr], by simp [storeFaultVm, hmem], fun h => by cases h⟩
    | some mem' =>
      have hml2 := memLayoutEq_guestMem_storeWithCfg hst
      exact { pcEq := rfl, cuEq := by simp [hcu], framesEq := hfr, memEq := rfl,
              faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
              returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
              regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
              wf1 := hS.wf1, wf2 := hS.wf2,
              valid1 := PackedIrState.valid_of_vm_update hS.valid1 rfl (by rw [hmem]; exact hml2),
              valid2 := PackedIrState.valid_of_vm_update hS.valid2 rfl hml2,
              regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | stImm w dst off imm =>
    have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfg_eq, hL, hpc, hgr, hd]
    have hstEq : s1.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg dst + sextInt64 off.toInt) (sext32To64 imm) =
                 s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg dst + sextInt64 off.toInt) (sext32To64 imm) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
                               (match s2.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
    rw [hstEq]
    cases hst : s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact ⟨rfl, by simp [storeFaultVm, hpc], by simp [storeFaultVm, hcu],
                     by simp [storeFaultVm, hfr], by simp [storeFaultVm, hmem], fun h => by cases h⟩
    | some mem' =>
      have hml2 := memLayoutEq_guestMem_storeWithCfg hst
      exact { pcEq := rfl, cuEq := by simp [hcu], framesEq := hfr, memEq := rfl,
              faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
              returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
              regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
              wf1 := hS.wf1, wf2 := hS.wf2,
              valid1 := PackedIrState.valid_of_vm_update hS.valid1 rfl (by rw [hmem]; exact hml2),
              valid2 := PackedIrState.valid_of_vm_update hS.valid2 rfl hml2,
              regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | ja off =>
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, hL, hpc]
    exact { pcEq := rfl, cuEq := by simp [PackedIrState.clearWins, hcu], framesEq := hfr, memEq := hmem,
            faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
            returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
            regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
            wf1 := hS.wf1, wf2 := hS.wf2,
            valid1 := PackedIrState.valid_clearWins _ _, valid2 := PackedIrState.valid_clearWins _ _,
            regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | jcc64Imm cond dst off imm =>
    have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hd]
    exact { pcEq := rfl, cuEq := by simp [PackedIrState.clearWins, hcu], framesEq := hfr, memEq := hmem,
            faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
            returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
            regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
            wf1 := hS.wf1, wf2 := hS.wf2,
            valid1 := PackedIrState.valid_clearWins _ _, valid2 := PackedIrState.valid_clearWins _ _,
            regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | jcc64Reg cond dst src off =>
    have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp only [useMask]; exact regMaskSub_or_left _ _)
    have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp only [useMask]; exact regMaskSub_or_right _ _)
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hd, hs]
    exact { pcEq := rfl, cuEq := by simp [PackedIrState.clearWins, hcu], framesEq := hfr, memEq := hmem,
            faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
            returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
            regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
            wf1 := hS.wf1, wf2 := hS.wf2,
            valid1 := PackedIrState.valid_clearWins _ _, valid2 := PackedIrState.valid_clearWins _ _,
            regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | jcc32Imm cond dst off imm =>
    have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp [useMask, regMaskSub_refl])
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hd]
    exact { pcEq := rfl, cuEq := by simp [PackedIrState.clearWins, hcu], framesEq := hfr, memEq := hmem,
            faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
            returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
            regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
            wf1 := hS.wf1, wf2 := hS.wf2,
            valid1 := PackedIrState.valid_clearWins _ _, valid2 := PackedIrState.valid_clearWins _ _,
            regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | jcc32Reg cond dst src off =>
    have hd : s1.vm.getReg dst = s2.vm.getReg dst := hget dst (by simp only [useMask]; exact regMaskSub_or_left _ _)
    have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp only [useMask]; exact regMaskSub_or_right _ _)
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hd, hs]
    exact { pcEq := rfl, cuEq := by simp [PackedIrState.clearWins, hcu], framesEq := hfr, memEq := hmem,
            faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
            returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
            regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
            wf1 := hS.wf1, wf2 := hS.wf2,
            valid1 := PackedIrState.valid_clearWins _ _, valid2 := PackedIrState.valid_clearWins _ _,
            regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | callImm tgtU32 =>
    have hr6 : s1.vm.getReg 6 = s2.vm.getReg 6 := hget 6 (by unfold useMask regMaskSub regBit IrOpView.regBit calleeSavedMask; decide)
    have hr7 : s1.vm.getReg 7 = s2.vm.getReg 7 := hget 7 (by unfold useMask regMaskSub regBit IrOpView.regBit calleeSavedMask; decide)
    have hr8 : s1.vm.getReg 8 = s2.vm.getReg 8 := hget 8 (by unfold useMask regMaskSub regBit IrOpView.regBit calleeSavedMask; decide)
    have hr9 : s1.vm.getReg 9 = s2.vm.getReg 9 := hget 9 (by unfold useMask regMaskSub regBit IrOpView.regBit calleeSavedMask; decide)
    have hr10 : s1.vm.getReg 10 = s2.vm.getReg 10 := hget 10 (by unfold useMask regMaskSub regBit IrOpView.regBit calleeSavedMask; decide)
    simp only [stepOpView, IrOpView.slotSpan, hhdr.numSlots_eq, hhdr.cfg_eq, hhdr.version_eq, hL, hemp]
    by_cases h1 : (tgtU32.toNat ≥ p.numSlots || p.getSlot tgtU32.toNat == .empty) = true
    · simp only [h1, ↓reduceIte]
      exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
    · simp only [h1]
      have hszEq : s1.vm.frames.size = s2.vm.frames.size := by rw [hfr]
      by_cases h2 : s2.vm.frames.size + 1 ≥ p.cfg.maxCallDepth
      · have h2' : s1.vm.frames.size + 1 ≥ p.cfg.maxCallDepth := by omega
        simp only [h2, h2', ↓reduceIte]
        exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
      · have h2' : ¬ s1.vm.frames.size + 1 ≥ p.cfg.maxCallDepth := by omega
        simp only [h2, h2', ↓reduceIte]
        have hfrEq : ({ savedR6 := s1.vm.getReg 6, savedR7 := s1.vm.getReg 7, savedR8 := s1.vm.getReg 8,
                         savedR9 := s1.vm.getReg 9, savedR10 := s1.vm.getReg 10, returnPc := s1.vm.pc + 1 } : CallFrame) =
                       { savedR6 := s2.vm.getReg 6, savedR7 := s2.vm.getReg 7, savedR8 := s2.vm.getReg 8,
                         savedR9 := s2.vm.getReg 9, savedR10 := s2.vm.getReg 10, returnPc := s2.vm.pc + 1 } := by
          rw [hr6, hr7, hr8, hr9, hr10, hpc]
        exact
          { pcEq := rfl
            cuEq := by simp [PackedIrState.clearWins, VmState.setReg, hcu]
            framesEq := by show s1.vm.frames.push _ = s2.vm.frames.push _; rw [hfr, hfrEq]
            memEq := hmem
            faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq
            returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq
            regsSizeEq := by simp [PackedIrState.clearWins, VmState.setReg, hS.regsSizeEq]
            regsHiEq := by
              rw [hr10]; exact regsHiEq_setReg_wr hS.regsSizeEq hS.regsHiEq 10 _
            coldEq := rfl
            wf1 := setReg_preserves_regsWf _ _ _ hS.wf1
            wf2 := setReg_preserves_regsWf _ _ _ hS.wf2
            valid1 := PackedIrState.valid_clearWins _ _
            valid2 := PackedIrState.valid_clearWins _ _
            regsAgree := by
              have hreg := regsAgreeOn_setReg (m := outMask) 10
                (s1.vm.getReg 10 + callFrameBump p.version p.cfg)
                (s2.vm.getReg 10 + callFrameBump p.version p.cfg)
                hS.wf1 hS.wf2 (fun _ _ => by rw [hr10])
                (regsAgreeOn_mono (by simpa [defMask] using hout) hS.regsAgree)
              exact fun r hr hb => hreg r hr hb }
  | callSyscall hash =>
    have hvmEq : s1.vm = s2.vm := (hS.mono huse).vm_eq_of_allRegs
    simp only [stepOpView, IrOpView.slotSpan, hL, hvmEq]
    cases hs : sys hash { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 } with
    | halt c vm' => exact OutcomeObsEq.refl _
    | cont vm' =>
      have hwf' := (hsys hash _ vm' hS.wf2 hs).1
      exact stateAgreeOn_of_vm_eq_clearWins _ hwf'
  | callReg r =>
    have hvmEq : s1.vm = s2.vm := (hS.mono huse).vm_eq_of_allRegs
    simp only [stepOpView, IrOpView.slotSpan, hhdr.numSlots_eq, hhdr.cfg_eq, hhdr.version_eq, hL, hvmEq]
    split; · exact OutcomeObsEq.refl _
    split; · exact OutcomeObsEq.refl _
    split; · exact OutcomeObsEq.refl _
    exact stateAgreeOn_of_vm_eq_clearWins _ (setReg_preserves_regsWf _ _ _ hS.wf2)
  | exit =>
    simp only [stepOpView, hL, hfr]
    by_cases hpos : s2.vm.frames.size > 0
    · simp only [hpos, ↓reduceIte]
      let fr := s2.vm.frames.back!
      have hwf1' : RegsWf ({ s1.vm with cu := s1.vm.cu - 1 }.setReg 6 fr.savedR6
          |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8 |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10) :=
        setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
          (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hS.wf1))))
      have hwf2' : RegsWf ({ s2.vm with cu := s2.vm.cu - 1 }.setReg 6 fr.savedR6
          |>.setReg 7 fr.savedR7 |>.setReg 8 fr.savedR8 |>.setReg 9 fr.savedR9 |>.setReg 10 fr.savedR10) :=
        setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
          (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hS.wf2))))
      exact
        { pcEq := rfl
          cuEq := by simp [PackedIrState.clearWins, VmState.setReg, hcu]
          framesEq := rfl, memEq := hmem
          faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq
          returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq
          regsSizeEq := by simp [PackedIrState.clearWins, VmState.setReg, hS.regsSizeEq]
          regsHiEq :=
            regsHiEq_setReg_wr (by simp [VmState.setReg, hS.regsSizeEq])
              (regsHiEq_setReg_wr (by simp [VmState.setReg, hS.regsSizeEq])
                (regsHiEq_setReg_wr (by simp [VmState.setReg, hS.regsSizeEq])
                  (regsHiEq_setReg_wr (by simp [VmState.setReg, hS.regsSizeEq])
                    (regsHiEq_setReg_wr hS.regsSizeEq hS.regsHiEq 6 fr.savedR6)
                    7 fr.savedR7) 8 fr.savedR8) 9 fr.savedR9) 10 fr.savedR10
          coldEq := rfl, wf1 := hwf1', wf2 := hwf2'
          valid1 := PackedIrState.valid_clearWins _ _
          valid2 := PackedIrState.valid_clearWins _ _
          regsAgree := exit_restore_regsAgree fr hS.wf1 hS.wf2
            (regsAgreeOn_mono (by simpa [defMask] using hout) hS.regsAgree) }
    · simp only [hpos, ↓reduceIte]
      have hr0 : s1.vm.getReg 0 = s2.vm.getReg 0 :=
        hget 0 (by unfold useMask regMaskSub regBit IrOpView.regBit exitUseMask; decide)
      exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun _ => hr0⟩
  | nop cuCost =>
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, stepMacroFixed, IrOpView.slotSpan, hL, hpc]
    exact stepMacroCond_congr_obs hS.vmObsEq
      { pcEq := rfl, cuEq := by simp [hcu], framesEq := hfr, memEq := hmem,
        faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
        returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
        regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
        wf1 := hS.wf1, wf2 := hS.wf2,
        valid1 := PackedIrState.valid_of_vm_update hS.valid1 rfl (memLayoutEq_refl _),
        valid2 := PackedIrState.valid_of_vm_update hS.valid2 rfl (memLayoutEq_refl _),
        regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | frameBump delta =>
    have h10 : s1.vm.getReg 10 = s2.vm.getReg 10 := hget 10 (by simp [useMask, regMaskSub_refl])
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, h10]
    exact stateAgreeOn_setReg_step hS 10 _ 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask, regBit, IrOpView.regBit] using hout)
  | fastFrameLoad w dst off =>
    have h10 : s1.vm.getReg 10 = s2.vm.getReg 10 := hget 10 (by simp [useMask, regMaskSub_refl])
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfg_eq, hL, hpc, hgr, h10]
    have hldEq : s1.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) =
                 s2.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.loadWithCfg p.cfg w _ with | none => _ | some _ => _)
                               (match s2.vm.mem.loadWithCfg p.cfg w _ with | none => _ | some _ => _)
    rw [hldEq]
    cases s2.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) with
    | none => exact ⟨rfl, by simp [loadFaultVm, hpc], by simp [loadFaultVm, hcu],
                     by simp [loadFaultVm, hfr], by simp [loadFaultVm, hmem], fun h => by cases h⟩
    | some v => exact stateAgreeOn_setReg_step hS dst v 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | fastFrameStoreReg w src off =>
    have h10 : s1.vm.getReg 10 = s2.vm.getReg 10 := hget 10 (by simp only [useMask]; exact regMaskSub_or_left _ _)
    have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp only [useMask]; exact regMaskSub_or_right _ _)
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfg_eq, hL, hpc, hgr, h10, hs]
    have hstEq : s1.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) (s2.vm.getReg src) =
                 s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) (s2.vm.getReg src) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
                               (match s2.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
    rw [hstEq]
    cases hst : s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) (s2.vm.getReg src) with
    | none => exact ⟨rfl, by simp [storeFaultVm, hpc], by simp [storeFaultVm, hcu],
                     by simp [storeFaultVm, hfr], by simp [storeFaultVm, hmem], fun h => by cases h⟩
    | some mem' =>
      have hml2 := memLayoutEq_guestMem_storeWithCfg hst
      exact { pcEq := rfl, cuEq := by simp [hcu], framesEq := hfr, memEq := rfl,
              faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
              returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
              regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
              wf1 := hS.wf1, wf2 := hS.wf2,
              valid1 := PackedIrState.valid_of_vm_update hS.valid1 rfl (by rw [hmem]; exact hml2),
              valid2 := PackedIrState.valid_of_vm_update hS.valid2 rfl hml2,
              regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | fastFrameStoreImm w off imm =>
    have h10 : s1.vm.getReg 10 = s2.vm.getReg 10 := hget 10 (by simp [useMask, regMaskSub_refl])
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfg_eq, hL, hpc, hgr, h10]
    have hstEq : s1.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) =
                 s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
                               (match s2.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
    rw [hstEq]
    cases hst : s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact ⟨rfl, by simp [storeFaultVm, hpc], by simp [storeFaultVm, hcu],
                     by simp [storeFaultVm, hfr], by simp [storeFaultVm, hmem], fun h => by cases h⟩
    | some mem' =>
      have hml2 := memLayoutEq_guestMem_storeWithCfg hst
      exact { pcEq := rfl, cuEq := by simp [hcu], framesEq := hfr, memEq := rfl,
              faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
              returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
              regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
              wf1 := hS.wf1, wf2 := hS.wf2,
              valid1 := PackedIrState.valid_of_vm_update hS.valid1 rfl (by rw [hmem]; exact hml2),
              valid2 := PackedIrState.valid_of_vm_update hS.valid2 rfl hml2,
              regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | checkedWindow ws wr base minOff span =>
    have hb : s1.vm.getReg base = s2.vm.getReg base := hget base (by simp [useMask, regMaskSub_refl])
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hhdr.cfg_eq, hL, hpc]
    have hcwValid : ∀ (st : PackedIrState), PackedIrStateValid st →
        PackedIrStateValid (({ st with vm := { st.vm with cu := st.vm.cu - 1, pc := s2.vm.pc + 1 },
                               coldMidBlock := coldNext && !p.isLeader (s2.vm.pc + 1) }).setWin ws
          (if p.cfg.enableStackFrameGaps then none
           else checkWindow st.vm.mem base (st.vm.getReg base) minOff.toInt span.toNat wr)) := by
      intro st hv
      have hup := PackedIrState.valid_of_vm_update (cold := coldNext && !p.isLeader (s2.vm.pc + 1)) hv rfl (memLayoutEq_refl _)
      exact PackedIrState.valid_setWin hup ws _ (fun lw hlw => by
        split at hlw; · cases hlw
        exact checkWindow_valid { st.vm with cu := st.vm.cu - 1, pc := s2.vm.pc + 1 } base minOff.toInt span.toNat wr lw hlw)
    have hsetVm : ∀ (st : PackedIrState) (w : Option LiveWindow), (st.setWin ws w).vm = st.vm := by
      intro st w; unfold PackedIrState.setWin; split <;> rfl
    have hsetCold : ∀ (st : PackedIrState) (w : Option LiveWindow), (st.setWin ws w).coldMidBlock = st.coldMidBlock := by
      intro st w; unfold PackedIrState.setWin; split <;> rfl
    exact { pcEq := by simp [hsetVm], cuEq := by simp [hsetVm, hcu], framesEq := by simp [hsetVm, hfr],
            memEq := by simp [hsetVm, hmem], faultVaddrEq := by simp [hsetVm, hS.faultVaddrEq],
            faultLenEq := by simp [hsetVm, hS.faultLenEq], faultKindEq := by simp [hsetVm, hS.faultKindEq],
            returnDataEq := by simp [hsetVm, hS.returnDataEq], returnProgramIdEq := by simp [hsetVm, hS.returnProgramIdEq],
            regsSizeEq := by simp [hsetVm, hS.regsSizeEq], regsHiEq := by simp [hsetVm]; exact hS.regsHiEq,
            coldEq := by simp [hsetCold], wf1 := by simp [hsetVm]; exact hS.wf1, wf2 := by simp [hsetVm]; exact hS.wf2,
            valid1 := hcwValid s1 hS.valid1, valid2 := hcwValid s2 hS.valid2,
            regsAgree := by simp only [hsetVm]; exact regsAgreeOn_mono hout' hS.regsAgree }
  | fastWinLoad ws w dst base origOff delta =>
    rw [stepOpView_fastWinLoad_eq_ldx p' p sys ws w dst base origOff delta s1 coldNext hhdr.cfg_eq
          (packedIrStateValid_getWin hS.valid1 ws) (fun _ => hL _),
        stepOpView_fastWinLoad_eq_ldx p p sys ws w dst base origOff delta s2 coldNext rfl
          (packedIrStateValid_getWin hS.valid2 ws) (fun _ => rfl)]
    have hb : s1.vm.getReg base = s2.vm.getReg base := hget base (by simp [useMask, regMaskSub_refl])
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hb]
    have hldEq : s1.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) =
                 s2.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.loadWithCfg p.cfg w _ with | none => _ | some _ => _)
                               (match s2.vm.mem.loadWithCfg p.cfg w _ with | none => _ | some _ => _)
    rw [hldEq]
    cases s2.vm.mem.loadWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) with
    | none => exact ⟨rfl, by simp [loadFaultVm, hpc], by simp [loadFaultVm, hcu],
                     by simp [loadFaultVm, hfr], by simp [loadFaultVm, hmem], fun h => by cases h⟩
    | some v => exact stateAgreeOn_setReg_step hS dst v 1 (s2.vm.pc + 1) _ (by simpa [defMask, IrOpView.defRegMask] using hout)
  | fastWinStoreReg ws w base src origOff delta =>
    rw [stepOpView_fastWinStoreReg_eq_stx p' p sys ws w base src origOff delta s1 coldNext hhdr.cfg_eq
          (packedIrStateValid_getWin hS.valid1 ws) (fun _ => hL _),
        stepOpView_fastWinStoreReg_eq_stx p p sys ws w base src origOff delta s2 coldNext rfl
          (packedIrStateValid_getWin hS.valid2 ws) (fun _ => rfl)]
    have hb : s1.vm.getReg base = s2.vm.getReg base := hget base (by simp only [useMask]; exact regMaskSub_or_left _ _)
    have hs : s1.vm.getReg src = s2.vm.getReg src := hget src (by simp only [useMask]; exact regMaskSub_or_right _ _)
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hb, hs]
    have hstEq : s1.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) (s2.vm.getReg src) =
                 s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) (s2.vm.getReg src) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
                               (match s2.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
    rw [hstEq]
    cases hst : s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) (s2.vm.getReg src) with
    | none => exact ⟨rfl, by simp [storeFaultVm, hpc], by simp [storeFaultVm, hcu],
                     by simp [storeFaultVm, hfr], by simp [storeFaultVm, hmem], fun h => by cases h⟩
    | some mem' =>
      have hml2 := memLayoutEq_guestMem_storeWithCfg hst
      exact { pcEq := rfl, cuEq := by simp [hcu], framesEq := hfr, memEq := rfl,
              faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
              returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
              regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
              wf1 := hS.wf1, wf2 := hS.wf2,
              valid1 := PackedIrState.valid_of_vm_update hS.valid1 rfl (by rw [hmem]; exact hml2),
              valid2 := PackedIrState.valid_of_vm_update hS.valid2 rfl hml2,
              regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | fastWinStoreImm ws w base origOff delta imm =>
    rw [stepOpView_fastWinStoreImm_eq_stImm p' p sys ws w base origOff delta imm s1 coldNext hhdr.cfg_eq
          (packedIrStateValid_getWin hS.valid1 ws) (fun _ => hL _),
        stepOpView_fastWinStoreImm_eq_stImm p p sys ws w base origOff delta imm s2 coldNext rfl
          (packedIrStateValid_getWin hS.valid2 ws) (fun _ => rfl)]
    have hb : s1.vm.getReg base = s2.vm.getReg base := hget base (by simp [useMask, regMaskSub_refl])
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hL, hpc, hgr, hb]
    have hstEq : s1.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) (sext32To64 imm) =
                 s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) (sext32To64 imm) := by rw [hmem]
    change StepOutcomeObsRel _ (match s1.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
                               (match s2.vm.mem.storeWithCfg p.cfg w _ _ with | none => _ | some _ => _)
    rw [hstEq]
    cases hst : s2.vm.mem.storeWithCfg p.cfg w (s2.vm.getReg base + sextInt64 origOff.toInt) (sext32To64 imm) with
    | none => exact ⟨rfl, by simp [storeFaultVm, hpc], by simp [storeFaultVm, hcu],
                     by simp [storeFaultVm, hfr], by simp [storeFaultVm, hmem], fun h => by cases h⟩
    | some mem' =>
      have hml2 := memLayoutEq_guestMem_storeWithCfg hst
      exact { pcEq := rfl, cuEq := by simp [hcu], framesEq := hfr, memEq := rfl,
              faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
              returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
              regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
              wf1 := hS.wf1, wf2 := hS.wf2,
              valid1 := PackedIrState.valid_of_vm_update hS.valid1 rfl (by rw [hmem]; exact hml2),
              valid2 := PackedIrState.valid_of_vm_update hS.valid2 rfl hml2,
              regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | fusedCmpBranch is32 isImm aop cond dst src brOff aluImm cmpImm =>
    have hresEq :
        (if is32 then evalAlu32 p.version aop isImm (s1.vm.getReg dst) (if isImm then sext32To64 aluImm else s1.vm.getReg src)
         else evalAlu64 p.version aop isImm (s1.vm.getReg dst) (if isImm then sext32To64 aluImm else s1.vm.getReg src)) =
        (if is32 then evalAlu32 p.version aop isImm (s2.vm.getReg dst) (if isImm then sext32To64 aluImm else s2.vm.getReg src)
         else evalAlu64 p.version aop isImm (s2.vm.getReg dst) (if isImm then sext32To64 aluImm else s2.vm.getReg src)) := by
      have hbEq : (if isImm then sext32To64 aluImm else s1.vm.getReg src) =
                  (if isImm then sext32To64 aluImm else s2.vm.getReg src) := by
        cases isImm with
        | true => rfl
        | false =>
          have hs : s1.vm.getReg src = s2.vm.getReg src :=
            hget src (by simp only [useMask, Bool.false_eq_true, ↓reduceIte]; exact regMaskSub_or_right _ _)
          simp [hs]
      rw [hbEq]
      cases aop with
      | mov => cases is32 <;> rfl
      | _ =>
        have hd : s1.vm.getReg dst = s2.vm.getReg dst :=
          hget dst (by simp only [useMask]; exact regMaskSub_or_left _ _)
        rw [hd]
    have hout' : regMaskSub outMask inMask := by simpa [defMask, IrOpView.defRegMask, maskSub_and_not_zero16] using hout
    simp only [stepOpView, IrOpView.slotSpan, hhdr.version_eq, hpc, hgr, hresEq]
    cases (if is32 then evalAlu32 p.version aop isImm (s2.vm.getReg dst) (if isImm then sext32To64 aluImm else s2.vm.getReg src)
           else evalAlu64 p.version aop isImm (s2.vm.getReg dst) (if isImm then sext32To64 aluImm else s2.vm.getReg src)) with
    | none => exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
    | some v =>
      rw [hcu]
      split
      · exact ⟨rfl, rfl, rfl, hfr, hmem, fun h => by cases h⟩
      · refine ⟨rfl, ?_, fun _ _ _ => ⟨rfl, rfl, rfl, hfr, hmem, fun h => by cases h⟩⟩
        exact { pcEq := rfl, cuEq := rfl, framesEq := hfr, memEq := hmem,
                faultVaddrEq := hS.faultVaddrEq, faultLenEq := hS.faultLenEq, faultKindEq := hS.faultKindEq,
                returnDataEq := hS.returnDataEq, returnProgramIdEq := hS.returnProgramIdEq,
                regsSizeEq := hS.regsSizeEq, regsHiEq := hS.regsHiEq, coldEq := rfl,
                wf1 := hS.wf1, wf2 := hS.wf2,
                valid1 := PackedIrState.valid_clearWins _ _, valid2 := PackedIrState.valid_clearWins _ _,
                regsAgree := regsAgreeOn_mono hout' hS.regsAgree }
  | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    have ⟨ht1, ht3⟩ := htail ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, rfl⟩
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | leaImm64 =>
      have h1 : s1.vm.getReg r1 = s2.vm.getReg r1 := hget r1 (by simp [useMask, regMaskSub_refl])
      simp only [stepOpView, stepMacroOp, stepMacroFixed, hpc, h1]
      exact stepMacroCond_congr_obs hS.vmObsEq
        (by have hstep := stateAgreeOn_setReg_step hS r0 _ (Int64.ofInt (decodeMacroCu ct))
              (s2.vm.pc + if sp == 0 then 1 else sp.toNat) s1.coldMidBlock
              (by simpa [defMask, IrOpView.defRegMask] using hout)
            simpa [hS.coldEq] using hstep)
    | satSub64 | uMin64 | uMax64 | shiftAdd64 =>
      have h1 : s1.vm.getReg r1 = s2.vm.getReg r1 := hget r1 (by simp only [useMask]; exact regMaskSub_or_left _ _)
      have h2 : s1.vm.getReg r2 = s2.vm.getReg r2 := hget r2 (by simp only [useMask]; exact regMaskSub_or_right _ _)
      simp only [stepOpView, stepMacroOp, stepMacroFixed, hpc, h1, h2]
      exact stepMacroCond_congr_obs hS.vmObsEq
        (by have hstep := stateAgreeOn_setReg_step hS r0 _ _ (s2.vm.pc + if sp == 0 then 1 else sp.toNat) s1.coldMidBlock
              (by simpa [defMask, IrOpView.defRegMask] using hout)
            simpa [hS.coldEq] using hstep)
    | csel64 =>
      have h1 : s1.vm.getReg r1 = s2.vm.getReg r1 :=
        hget r1 (by simp only [useMask]; exact regMaskSub_trans (regMaskSub_or_left _ _) (regMaskSub_trans (regMaskSub_or_left _ _) (regMaskSub_or_left _ _)))
      have h2 : s1.vm.getReg r2 = s2.vm.getReg r2 :=
        hget r2 (by simp only [useMask]; exact regMaskSub_trans (regMaskSub_or_right _ _) (regMaskSub_trans (regMaskSub_or_left _ _) (regMaskSub_or_left _ _)))
      have h3 : s1.vm.getReg r3 = s2.vm.getReg r3 :=
        hget r3 (by simp only [useMask]; exact regMaskSub_trans (regMaskSub_or_right _ _) (regMaskSub_or_left _ _))
      have hrhs : (if (((a0 >>> 8) &&& 1) == 1) = true then sext32To64 (Int32.ofUInt32 a1) else s1.vm.getReg ((a0 >>> 16) &&& 0xFF).toUInt8) =
                  (if (((a0 >>> 8) &&& 1) == 1) = true then sext32To64 (Int32.ofUInt32 a1) else s2.vm.getReg ((a0 >>> 16) &&& 0xFF).toUInt8) := by
        split
        · rfl
        · rename_i hni
          exact hget _ (by simp only [useMask, hni, ↓reduceIte]; exact regMaskSub_or_right _ _)
      simp only [stepOpView, stepMacroOp, hpc, h1, h2, h3, hrhs]
      exact stepMacroCond_congr_obs hS.vmObsEq
        (by have hstep := stateAgreeOn_setReg_step hS r0 _ _ (s2.vm.pc + if sp == 0 then 1 else sp.toNat) s1.coldMidBlock
              (by simpa [defMask, IrOpView.defRegMask] using hout)
            simpa [hS.coldEq] using hstep)
    | boolCset64 =>
      have h1 : s1.vm.getReg r1 = s2.vm.getReg r1 :=
        hget r1 (by simp only [useMask]; exact regMaskSub_or_left _ _)
      have hrhs : (if (((a0 >>> 8) &&& 1) == 1) = true then sext32To64 (Int32.ofUInt32 a1) else s1.vm.getReg r2) =
                  (if (((a0 >>> 8) &&& 1) == 1) = true then sext32To64 (Int32.ofUInt32 a1) else s2.vm.getReg r2) := by
        split
        · rfl
        · rename_i hni
          exact hget r2 (by simp only [useMask, hni, ↓reduceIte]; exact regMaskSub_or_right _ _)
      simp only [stepOpView, stepMacroOp, hpc, h1, hrhs]
      exact stepMacroCond_congr_obs hS.vmObsEq
        (by have hstep := stateAgreeOn_setReg_step hS r0 _ _ (s2.vm.pc + if sp == 0 then 1 else sp.toNat) s1.coldMidBlock
              (by simpa [defMask, IrOpView.defRegMask] using hout)
            simpa [hS.coldEq] using hstep)
    | u128Add | u128Sub =>
      have h0 : s1.vm.getReg r0 = s2.vm.getReg r0 :=
        hget r0 (by simp only [useMask]; exact regMaskSub_trans (regMaskSub_or_left _ _) (regMaskSub_trans (regMaskSub_or_left _ _) (regMaskSub_or_left _ _)))
      have h1 : s1.vm.getReg r1 = s2.vm.getReg r1 :=
        hget r1 (by simp only [useMask]; exact regMaskSub_trans (regMaskSub_or_right _ _) (regMaskSub_trans (regMaskSub_or_left _ _) (regMaskSub_or_left _ _)))
      have h2 : s1.vm.getReg r2 = s2.vm.getReg r2 :=
        hget r2 (by simp only [useMask]; exact regMaskSub_trans (regMaskSub_or_right _ _) (regMaskSub_or_left _ _))
      have h3 : s1.vm.getReg r3 = s2.vm.getReg r3 :=
        hget r3 (by simp only [useMask]; exact regMaskSub_or_right _ _)
      simp only [stepOpView, stepMacroOp, hpc, h0, h1, h2, h3, ht1]
      exact stepMacroCond_congr_obs hS.vmObsEq
        (stateAgreeOn_setReg2_step hS r0 _ r1 _ _ (s2.vm.pc + if sp == 0 then 1 else sp.toNat)
          (by simpa [defMask, IrOpView.defRegMask] using hout))
    | constUdiv64 | constUdiv32 =>
      have h0 : s1.vm.getReg r0 = s2.vm.getReg r0 := hget r0 (by simp [useMask, regMaskSub_refl])
      simp only [stepOpView, stepMacroOp, stepMacroFixed, hpc, h0]
      split
      · exact ⟨rfl, hpc, by rw [hcu], hfr, hmem, fun h => by cases h⟩
      · exact stepMacroCond_congr_obs hS.vmObsEq
          (by have hstep := stateAgreeOn_setReg_step hS r0 _ (Int64.ofInt (decodeMacroCu ct))
                (s2.vm.pc + if sp == 0 then 1 else sp.toNat) s1.coldMidBlock
                (by simpa [defMask, IrOpView.defRegMask] using hout)
              simpa [hS.coldEq] using hstep)
    | pubkeyEqBranch =>
      have hvmEq : s1.vm = s2.vm := (hS.mono huse).vm_eq_of_allRegs
      have ⟨hw0, hw1⟩ := hwinMacro ⟨sp, ct, ca, r0, r1, r2, r3, a0, a1, Or.inl rfl⟩
      have hstEq : s1 = s2 := by
        cases s1; cases s2; dsimp only at hvmEq hw0 hw1; have hce := hS.coldEq; dsimp only at hce
        subst hvmEq; subst hw0; subst hw1; subst hce; rfl
      subst hstEq
      have hstepEq : stepOpView p' sys (.macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext =
                     stepOpView p sys (.macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext := by
        simp only [stepOpView, stepMacroOp, hhdr.cfg_eq, ht1, ht3]
      rw [hstepEq]
      have hvp := stepOpView_preserves_valid p sys (.macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1) coldNext hS.valid1
      have hwf := stepOpView_preserves_regsWf p sys hsys (.macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1) coldNext hS.wf1
      cases hres : stepOpView p sys (.macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext with
      | halt c v => exact OutcomeObsEq.refl _
      | haltSpan e c v sv => exact ⟨rfl, OutcomeObsEq.refl _, fun _ _ _ => OutcomeObsEq.refl _⟩
      | cont st' =>
        exact { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl,
                faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl,
                returnDataEq := rfl, returnProgramIdEq := rfl, regsSizeEq := rfl,
                regsHiEq := fun _ _ _ => rfl, coldEq := rfl,
                wf1 := hwf.1 hres, wf2 := hwf.1 hres,
                valid1 := hvp.1 hres, valid2 := hvp.1 hres, regsAgree := regsAgreeOn_refl _ _ }
      | contSpan e st' sv =>
        exact ⟨rfl, { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl,
                      faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl,
                      returnDataEq := rfl, returnProgramIdEq := rfl, regsSizeEq := rfl,
                      regsHiEq := fun _ _ _ => rfl, coldEq := rfl,
                      wf1 := hwf.2 e sv hres, wf2 := hwf.2 e sv hres,
                      valid1 := (hvp.2.1 e sv hres).1, valid2 := (hvp.2.1 e sv hres).1,
                      regsAgree := regsAgreeOn_refl _ _ },
               fun _ _ _ => OutcomeObsEq.refl _⟩
    | winLoadPair64 =>
      have hvmEq : s1.vm = s2.vm := (hS.mono huse).vm_eq_of_allRegs
      have ⟨hw0, hw1⟩ := hwinMacro ⟨sp, ct, ca, r0, r1, r2, r3, a0, a1, Or.inr (Or.inl rfl)⟩
      have hstEq : s1 = s2 := by
        cases s1; cases s2; dsimp only at hvmEq hw0 hw1; have hce := hS.coldEq; dsimp only at hce
        subst hvmEq; subst hw0; subst hw1; subst hce; rfl
      subst hstEq
      have hstepEq : stepOpView p' sys (.macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext =
                     stepOpView p sys (.macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext := by
        simp only [stepOpView, stepMacroOp, hhdr.cfg_eq, ht1]
      rw [hstepEq]
      have hvp := stepOpView_preserves_valid p sys (.macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1) coldNext hS.valid1
      have hwf := stepOpView_preserves_regsWf p sys hsys (.macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1) coldNext hS.wf1
      cases hres : stepOpView p sys (.macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext with
      | halt c v => exact OutcomeObsEq.refl _
      | haltSpan e c v sv => exact ⟨rfl, OutcomeObsEq.refl _, fun _ _ _ => OutcomeObsEq.refl _⟩
      | cont st' =>
        exact { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl,
                faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl,
                returnDataEq := rfl, returnProgramIdEq := rfl, regsSizeEq := rfl,
                regsHiEq := fun _ _ _ => rfl, coldEq := rfl,
                wf1 := hwf.1 hres, wf2 := hwf.1 hres,
                valid1 := hvp.1 hres, valid2 := hvp.1 hres, regsAgree := regsAgreeOn_refl _ _ }
      | contSpan e st' sv =>
        exact ⟨rfl, { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl,
                      faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl,
                      returnDataEq := rfl, returnProgramIdEq := rfl, regsSizeEq := rfl,
                      regsHiEq := fun _ _ _ => rfl, coldEq := rfl,
                      wf1 := hwf.2 e sv hres, wf2 := hwf.2 e sv hres,
                      valid1 := (hvp.2.1 e sv hres).1, valid2 := (hvp.2.1 e sv hres).1,
                      regsAgree := regsAgreeOn_refl _ _ },
               fun _ _ _ => OutcomeObsEq.refl _⟩
    | winStorePair64 =>
      have hvmEq : s1.vm = s2.vm := (hS.mono huse).vm_eq_of_allRegs
      have ⟨hw0, hw1⟩ := hwinMacro ⟨sp, ct, ca, r0, r1, r2, r3, a0, a1, Or.inr (Or.inr rfl)⟩
      have hstEq : s1 = s2 := by
        cases s1; cases s2; dsimp only at hvmEq hw0 hw1; have hce := hS.coldEq; dsimp only at hce
        subst hvmEq; subst hw0; subst hw1; subst hce; rfl
      subst hstEq
      have hstepEq : stepOpView p' sys (.macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext =
                     stepOpView p sys (.macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext := by
        simp only [stepOpView, stepMacroOp, stepWinStorePairCold, hhdr.cfg_eq, ht1]
      rw [hstepEq]
      have hvp := stepOpView_preserves_valid p sys (.macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) coldNext hS.valid1
      have hwf := stepOpView_preserves_regsWf p sys hsys (.macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) coldNext hS.wf1
      cases hres : stepOpView p sys (.macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) s1 coldNext with
      | halt c v => exact OutcomeObsEq.refl _
      | haltSpan e c v sv => exact ⟨rfl, OutcomeObsEq.refl _, fun _ _ _ => OutcomeObsEq.refl _⟩
      | cont st' =>
        exact { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl,
                faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl,
                returnDataEq := rfl, returnProgramIdEq := rfl, regsSizeEq := rfl,
                regsHiEq := fun _ _ _ => rfl, coldEq := rfl,
                wf1 := hwf.1 hres, wf2 := hwf.1 hres,
                valid1 := hvp.1 hres, valid2 := hvp.1 hres, regsAgree := regsAgreeOn_refl _ _ }
      | contSpan e st' sv =>
        exact ⟨rfl, { pcEq := rfl, cuEq := rfl, framesEq := rfl, memEq := rfl,
                      faultVaddrEq := rfl, faultLenEq := rfl, faultKindEq := rfl,
                      returnDataEq := rfl, returnProgramIdEq := rfl, regsSizeEq := rfl,
                      regsHiEq := fun _ _ _ => rfl, coldEq := rfl,
                      wf1 := hwf.2 e sv hres, wf2 := hwf.2 e sv hres,
                      valid1 := (hvp.2.1 e sv hres).1, valid2 := (hvp.2.1 e sv hres).1,
                      regsAgree := regsAgreeOn_refl _ _ },
               fun _ _ _ => OutcomeObsEq.refl _⟩

end UseMaskCongruence

/-! ## Part 4: Generic `(k, 1)` Stuttering Local-Window Refinement Combinators -/

section StutteringWindowRefinement

private theorem runState_zero_wr (p : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState) :
    packedSemantics.runState p sys 0 s = .halt .outOfCompute s.vm := by
  rw [PackedSemantics.runState]

private theorem runState_succ_cont_wr (p : PackedIrProg) (sys : SyscallHandler) (m : Nat)
    {s s' : PackedIrState} (h : stepPackedIr p sys s = .cont s') :
    packedSemantics.runState p sys (m + 1) s = packedSemantics.runState p sys m s' := by
  rw [PackedSemantics.runState]
  have hst : packedSemantics.step p sys s = .cont s' := h
  rw [hst]

private theorem runState_succ_halt_wr (p : PackedIrProg) (sys : SyscallHandler) (m : Nat)
    {s : PackedIrState} {c : ExitCode} {vm' : VmState}
    (h : stepPackedIr p sys s = .halt c vm') :
    packedSemantics.runState p sys (m + 1) s = .halt c vm' := by
  rw [PackedSemantics.runState]
  have hst : packedSemantics.step p sys s = .halt c vm' := h
  rw [hst]

/-- General `len`-step `.cont` execution trace in `p1` (supports both pure macros AND memory-writing
    windows via `memAt : Nat → GuestMem`, and arbitrary non-sequential intermediate PCs via `oocPc`). -/
inductive StutterTrace (p1 : PackedIrProg) (sys : SyscallHandler)
    (oocPc : Nat → Nat) (memAt : Nat → GuestMem) (baseVm : VmState) :
    Nat → Nat → PackedIrState → PackedIrState → Prop where
  | nil (j : Nat) (s : PackedIrState) : StutterTrace p1 sys oocPc memAt baseVm j 0 s s
  | cons {j rem : Nat} {s s' sFin : PackedIrState} :
      stepPackedIr p1 sys s = .cont s' →
      s'.vm.pc = oocPc (j + 1) →
      s'.vm.cu = baseVm.cu - Int64.ofInt ((j + 1 : Nat) : Int) →
      s'.vm.frames = baseVm.frames →
      s'.vm.mem = memAt (j + 1) →
      StutterTrace p1 sys oocPc memAt baseVm (j + 1) rem s' sFin →
      StutterTrace p1 sys oocPc memAt baseVm j (rem + 1) s sFin

/-- Construct a 1-step `StutterTrace`. -/
theorem StutterTrace.single {p1 : PackedIrProg} {sys : SyscallHandler}
    {oocPc : Nat → Nat} {memAt : Nat → GuestMem} {baseVm : VmState} {j : Nat}
    {s s' : PackedIrState}
    (hstep : stepPackedIr p1 sys s = .cont s')
    (hpc : s'.vm.pc = oocPc (j + 1))
    (hcu : s'.vm.cu = baseVm.cu - Int64.ofInt ((j + 1 : Nat) : Int))
    (hfr : s'.vm.frames = baseVm.frames)
    (hmem : s'.vm.mem = memAt (j + 1)) :
    StutterTrace p1 sys oocPc memAt baseVm j 1 s s' :=
  .cons hstep hpc hcu hfr hmem (.nil (j + 1) s')

/-- Concatenate a `len₁`-step trace and a `len₂`-step trace into a `len₁ + len₂`-step trace. -/
theorem StutterTrace.trans {p1 : PackedIrProg} {sys : SyscallHandler}
    {oocPc : Nat → Nat} {memAt : Nat → GuestMem} {baseVm : VmState}
    {j len₁ len₂ : Nat} {s sMid sFin : PackedIrState}
    (h1 : StutterTrace p1 sys oocPc memAt baseVm j len₁ s sMid)
    (h2 : StutterTrace p1 sys oocPc memAt baseVm (j + len₁) len₂ sMid sFin) :
    StutterTrace p1 sys oocPc memAt baseVm j (len₁ + len₂) s sFin := by
  induction h1 with
  | nil _ _ => simpa using h2
  | @cons j rem s s' sMid hstep hpc hcu hfr hmem _ ih =>
    have hidx : j + (rem + 1) = j + 1 + rem := by omega
    rw [hidx] at h2
    have hres := StutterTrace.cons hstep hpc hcu hfr hmem (ih h2)
    have hadd : rem + 1 + len₂ = (rem + len₂) + 1 := by omega
    rw [hadd]; exact hres

theorem stutterTrace_runState_ge {p1 : PackedIrProg} {sys : SyscallHandler}
    {oocPc : Nat → Nat} {memAt : Nat → GuestMem} {baseVm : VmState} :
    ∀ {j rem : Nat} {s sFin : PackedIrState},
      StutterTrace p1 sys oocPc memAt baseVm j rem s sFin →
      ∀ n, rem ≤ n →
        packedSemantics.runState p1 sys n s = packedSemantics.runState p1 sys (n - rem) sFin
  | _, 0, _, _, .nil _ _, n, _ => by simp
  | _, rem + 1, s, sFin, .cons hstep _ _ _ _ hrest, n, hle => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [runState_succ_cont_wr p1 sys m hstep]
    have ih := stutterTrace_runState_ge hrest m (by omega)
    have hsub : m + 1 - (rem + 1) = m - rem := by omega
    rw [hsub]; exact ih

theorem stutterTrace_runState_lt {p1 : PackedIrProg} {sys : SyscallHandler}
    {oocPc : Nat → Nat} {memAt : Nat → GuestMem} {baseVm : VmState} :
    ∀ {j rem : Nat} {s sFin : PackedIrState},
      StutterTrace p1 sys oocPc memAt baseVm j rem s sFin →
      ∀ n, 1 ≤ n → n ≤ rem →
        ∃ sn : PackedIrState, packedSemantics.runState p1 sys n s = .halt .outOfCompute sn.vm ∧
          sn.vm.pc = oocPc (j + n) ∧
          sn.vm.cu = baseVm.cu - Int64.ofInt ((j + n : Nat) : Int) ∧
          sn.vm.frames = baseVm.frames ∧
          sn.vm.mem = memAt (j + n)
  | _, 0, _, _, .nil _ _, n, h1, hle => by omega
  | j, rem + 1, s, sFin, .cons hstep hpc hcu hfr hmem hrest, n, h1, hle => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [runState_succ_cont_wr p1 sys m hstep]
    cases m with
    | zero =>
      rw [runState_zero_wr]
      exact ⟨_, rfl, hpc, hcu, hfr, hmem⟩
    | succ m' =>
      obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ :=
        stutterTrace_runState_lt hrest (m' + 1) (by omega) (by omega)
      refine ⟨sn, hrun, ?_, ?_, hfr', ?_⟩
      · have : j + 1 + (m' + 1) = j + (m' + 1 + 1) := by omega
        rwa [this] at hpc'
      · have : j + 1 + (m' + 1) = j + (m' + 1 + 1) := by omega
        rwa [this] at hcu'
      · have : j + 1 + (m' + 1) = j + (m' + 1 + 1) := by omega
        rwa [this] at hmem'

/-- **Generic `(k, 1)` Combinator 1 (`stutter_stepMacroCond`):**
    Discharges `PackedStepSim` for ANY `stepMacroCond` macro (`cost ∈ [1..16]`) from a
    `StutterTrace` in `p1`, handling both `cu < cost` short-OOC and `cu ≥ cost` full execution! -/
theorem stutter_stepMacroCond {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 nextSt : PackedIrState} {cost : Nat} {oocPc : Nat → Nat}
    (hcuPos : ¬ s1.vm.cu ≤ 0)
    (hobs : VmObsEq s2.vm s1.vm)
    (hstep2 : stepPackedIr p2 sys s2 = stepMacroCond s2 cost oocPc nextSt)
    (hshort : s1.vm.cu.toInt < (Nat.max 1 cost : Int) →
      ∃ sEnd, StutterTrace p1 sys oocPc (fun _ => s1.vm.mem) s1.vm 0 s1.vm.cu.toInt.toNat s1 sEnd ∧
              sEnd.vm.pc = oocPc s1.vm.cu.toInt.toNat ∧
              sEnd.vm.cu = 0 ∧
              sEnd.vm.frames = s1.vm.frames ∧
              sEnd.vm.mem = s1.vm.mem)
    (hfull : ¬ s1.vm.cu.toInt < (Nat.max 1 cost : Int) →
      ∃ sFin, StutterTrace p1 sys oocPc (fun _ => s1.vm.mem) s1.vm 0 (Nat.max 1 cost) s1 sFin ∧
              R nextSt sFin) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  obtain ⟨hpcEq, hcuEq, hfrEq, hmemEq⟩ := hobs
  have hcuGt : 0 < s1.vm.cu.toInt := by
    have : ¬ s1.vm.cu.toInt ≤ 0 := fun h => hcuPos (Int64.le_iff_toInt_le.mpr h)
    omega
  unfold PackedStepSim
  rw [hstep2]
  dsimp only [stepMacroCond]
  rw [hcuEq]
  by_cases hlt : s1.vm.cu.toInt < (Nat.max 1 cost : Int)
  · simp only [hlt, ↓reduceIte]
    obtain ⟨sEnd, hchain, hpcE, hcuE, hfrE, hmemE⟩ := hshort hlt
    have hkPos : 1 ≤ s1.vm.cu.toInt.toNat := by omega
    by_cases hk1 : s1.vm.cu.toInt.toNat ≤ 1
    · simp only [hk1, ↓reduceIte]
      have hkEq : s1.vm.cu.toInt.toNat = 1 := by omega
      intro n
      rw [stutterTrace_runState_ge hchain (n + 1) (by omega)]
      cases n with
      | zero =>
        simp only [hkEq, Nat.sub_self, runState_zero_wr]
        exact ⟨rfl, by rw [← hkEq]; exact hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm,
               hmemEq.trans hmemE.symm, fun h => by cases h⟩
      | succ m =>
        have hrem : m + 1 + 1 - s1.vm.cu.toInt.toNat = (m + 1 - 1) + 1 := by omega
        rw [hrem, runState_cu_le_zero p1 sys sEnd (by rw [hcuE]; decide)]
        exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemEq.trans hmemE.symm, fun h => by cases h⟩
    · simp only [hk1, ↓reduceIte]
      intro n
      by_cases hle : s1.vm.cu.toInt.toNat - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        rw [stutterTrace_runState_ge hchain (n + 1) (by omega)]
        by_cases heq : n + 1 = s1.vm.cu.toInt.toNat
        · rw [heq, Nat.sub_self, runState_zero_wr]
          exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemEq.trans hmemE.symm, fun h => by cases h⟩
        · have hpos : n + 1 - s1.vm.cu.toInt.toNat = (n - s1.vm.cu.toInt.toNat) + 1 := by omega
          rw [hpos, runState_cu_le_zero p1 sys sEnd (by rw [hcuE]; decide)]
          exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemEq.trans hmemE.symm, fun h => by cases h⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ :=
          stutterTrace_runState_lt hchain (n + 1) (by omega) (by omega)
        rw [hrun]
        exact ⟨rfl, by simpa using hpc'.symm, by simpa using hcu'.symm,
               hfrEq.trans hfr'.symm, hmemEq.trans hmem'.symm, fun h => by cases h⟩
  · simp only [hlt, ↓reduceIte]
    obtain ⟨sFin, hchain, hR⟩ := hfull hlt
    by_cases hc1 : Nat.max 1 cost ≤ 1
    · simp only [hc1, ↓reduceIte]
      have hcEq : Nat.max 1 cost = 1 := by have := Nat.le_max_left 1 cost; omega
      rw [hcEq] at hchain
      cases hchain with
      | cons hst1 _ _ _ _ hnil =>
        cases hnil; exact ⟨sFin, hst1, hR⟩
    · simp only [hc1, ↓reduceIte]
      intro n
      by_cases hle : Nat.max 1 cost - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        refine ⟨sFin, hR, ?_⟩
        rw [stutterTrace_runState_ge hchain (n + 1) (by omega)]
        congr 1; omega
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ :=
          stutterTrace_runState_lt hchain (n + 1) (by omega) (by omega)
        rw [hrun]
        exact ⟨rfl, by simpa using hpc'.symm, by simpa using hcu'.symm,
               hfrEq.trans hfr'.symm, hmemEq.trans hmem'.symm, fun h => by cases h⟩

/-- **Generic `(k, 1)` Combinator 2 (`stutter_stepMacroFixed`):**
    Specialization of `stutter_stepMacroCond` for sequential fixed-cost macros (`oocPc k = pc + k`). -/
theorem stutter_stepMacroFixed {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 nextSt : PackedIrState} {cost : Nat}
    (hcuPos : ¬ s1.vm.cu ≤ 0)
    (hobs : VmObsEq s2.vm s1.vm)
    (hstep2 : stepPackedIr p2 sys s2 = stepMacroFixed s2 cost nextSt)
    (hshort : s1.vm.cu.toInt < (Nat.max 1 cost : Int) →
      ∃ sEnd, StutterTrace p1 sys (fun k => s1.vm.pc + k) (fun _ => s1.vm.mem) s1.vm 0 s1.vm.cu.toInt.toNat s1 sEnd ∧
              sEnd.vm.pc = s1.vm.pc + s1.vm.cu.toInt.toNat ∧
              sEnd.vm.cu = 0 ∧
              sEnd.vm.frames = s1.vm.frames ∧
              sEnd.vm.mem = s1.vm.mem)
    (hfull : ¬ s1.vm.cu.toInt < (Nat.max 1 cost : Int) →
      ∃ sFin, StutterTrace p1 sys (fun k => s1.vm.pc + k) (fun _ => s1.vm.mem) s1.vm 0 (Nat.max 1 cost) s1 sFin ∧
              R nextSt sFin) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  have hstep2' : stepPackedIr p2 sys s2 = stepMacroCond s2 cost (fun k => s1.vm.pc + k) nextSt := by
    unfold stepMacroFixed at hstep2; rw [hobs.1] at hstep2; exact hstep2
  exact stutter_stepMacroCond hcuPos hobs hstep2' hshort hfull

/-- **Generic `(k, 1)` Combinator 3 (`stutter_stepMacroFaultAt`):**
    Discharges `PackedStepSim` for ANY mid-window fault (`stepMacroFaultAt s2 slotIdx code faultVm2 memAt`),
    covering `pubkeyEqBranch` word 0..7 AVs, `winLoadPair64` 2nd-load AV, and `winStorePair64` 2nd-store AV! -/
theorem stutter_stepMacroFaultAt {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 : PackedIrState} {slotIdx : Nat} {code : ExitCode}
    {faultVm2 : VmState} {memAt : Nat → GuestMem}
    (hcuPos : ¬ s1.vm.cu ≤ 0)
    (hobs : VmObsEq s2.vm s1.vm)
    (hstep2 : stepPackedIr p2 sys s2 = stepMacroFaultAt s2 slotIdx code faultVm2 memAt)
    (hshort : s1.vm.cu.toInt < ((slotIdx + 1 : Nat) : Int) →
      ∃ sEnd, StutterTrace p1 sys (fun k => s1.vm.pc + k) memAt s1.vm 0 s1.vm.cu.toInt.toNat s1 sEnd ∧
              sEnd.vm.pc = s1.vm.pc + s1.vm.cu.toInt.toNat ∧
              sEnd.vm.cu = 0 ∧
              sEnd.vm.frames = s1.vm.frames ∧
              sEnd.vm.mem = memAt s1.vm.cu.toInt.toNat)
    (hfault : ¬ s1.vm.cu.toInt < ((slotIdx + 1 : Nat) : Int) →
      ∃ sMid faultVm1,
        StutterTrace p1 sys (fun k => s1.vm.pc + k) memAt s1.vm 0 slotIdx s1 sMid ∧
        stepPackedIr p1 sys sMid = .halt code faultVm1 ∧
        OutcomeObsEq (.halt code faultVm2) (.halt code faultVm1)) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  obtain ⟨hpcEq, hcuEq, hfrEq, hmemEq⟩ := hobs
  have hcuGt : 0 < s1.vm.cu.toInt := by
    have : ¬ s1.vm.cu.toInt ≤ 0 := fun h => hcuPos (Int64.le_iff_toInt_le.mpr h)
    omega
  unfold PackedStepSim
  rw [hstep2]
  dsimp only [stepMacroFaultAt]
  rw [hcuEq, hpcEq]
  by_cases hlt : s1.vm.cu.toInt < ((slotIdx + 1 : Nat) : Int)
  · simp only [hlt, ↓reduceIte]
    obtain ⟨sEnd, hchain, hpcE, hcuE, hfrE, hmemE⟩ := hshort hlt
    have hkPos : 1 ≤ s1.vm.cu.toInt.toNat := by omega
    by_cases hk1 : s1.vm.cu.toInt.toNat ≤ 1
    · simp only [hk1, ↓reduceIte]
      have hkEq : s1.vm.cu.toInt.toNat = 1 := by omega
      intro n
      rw [stutterTrace_runState_ge hchain (n + 1) (by omega)]
      cases n with
      | zero =>
        simp only [hkEq, Nat.sub_self, runState_zero_wr]
        exact ⟨rfl, by rw [← hkEq]; exact hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm,
               hmemE.symm, fun h => by cases h⟩
      | succ m =>
        have hrem : m + 1 + 1 - s1.vm.cu.toInt.toNat = (m + 1 - 1) + 1 := by omega
        rw [hrem, runState_cu_le_zero p1 sys sEnd (by rw [hcuE]; decide)]
        exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemE.symm, fun h => by cases h⟩
    · simp only [hk1, ↓reduceIte]
      intro n
      by_cases hle : s1.vm.cu.toInt.toNat - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        rw [stutterTrace_runState_ge hchain (n + 1) (by omega)]
        by_cases heq : n + 1 = s1.vm.cu.toInt.toNat
        · rw [heq, Nat.sub_self, runState_zero_wr]
          exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemE.symm, fun h => by cases h⟩
        · have hpos : n + 1 - s1.vm.cu.toInt.toNat = (n - s1.vm.cu.toInt.toNat) + 1 := by omega
          rw [hpos, runState_cu_le_zero p1 sys sEnd (by rw [hcuE]; decide)]
          exact ⟨rfl, hpcE.symm, hcuE.symm, hfrEq.trans hfrE.symm, hmemE.symm, fun h => by cases h⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ :=
          stutterTrace_runState_lt hchain (n + 1) (by omega) (by omega)
        rw [hrun]
        exact ⟨rfl, by simpa using hpc'.symm, by simpa using hcu'.symm,
               hfrEq.trans hfr'.symm, by simpa using hmem'.symm, fun h => by cases h⟩
  · simp only [hlt, ↓reduceIte]
    obtain ⟨sMid, faultVm1, hchain, hhalt1, hobsF⟩ := hfault hlt
    by_cases h0 : slotIdx = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hchain
      intro n
      rw [runState_succ_halt_wr p1 sys n hhalt1]
      exact hobsF
    · have h0F : (slotIdx == 0) = false := beq_false_of_ne h0
      simp only [h0F, Bool.false_eq_true, ↓reduceIte]
      intro n
      by_cases hle : slotIdx ≤ n
      · simp only [hle, ↓reduceIte]
        rw [stutterTrace_runState_ge hchain (n + 1) (by omega)]
        have hrem : n + 1 - slotIdx = (n - slotIdx) + 1 := by omega
        rw [hrem, runState_succ_halt_wr p1 sys (n - slotIdx) hhalt1]
        exact hobsF
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hpc', hcu', hfr', hmem'⟩ :=
          stutterTrace_runState_lt hchain (n + 1) (by omega) (by omega)
        rw [hrun]
        exact ⟨rfl, by simpa using hpc'.symm, by simpa using hcu'.symm,
               hfrEq.trans hfr'.symm, by simpa using hmem'.symm, fun h => by cases h⟩

/-- **Generic `(2, 1)` Combinator 4 (`stutter_contSpan1`):**
    Discharges `PackedStepSim` for ANY 2-step `.contSpan 1 next2 sv2` (`fusedCmpBranch`,
    `winLoadPair64`, `winStorePair64`) in 1 line from two `.cont` steps in `p1`! -/
theorem stutter_contSpan1 {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 next2 s1 s1Mid s1Fin : PackedIrState} {sv2 : Nat → VmState}
    (hstep2 : stepPackedIr p2 sys s2 = .contSpan 1 next2 sv2)
    (hs1 : stepPackedIr p1 sys s1 = .cont s1Mid)
    (hs2 : stepPackedIr p1 sys s1Mid = .cont s1Fin)
    (hmidObs : VmObsEq (sv2 1) s1Mid.vm)
    (hR : R next2 s1Fin) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  unfold PackedStepSim
  rw [hstep2]
  intro n
  cases n with
  | zero =>
    simp only [Nat.not_succ_le_zero, ↓reduceIte]
    rw [runState_succ_cont_wr p1 sys 0 hs1, runState_zero_wr]
    exact ⟨rfl, hmidObs.1, hmidObs.2.1, hmidObs.2.2.1, hmidObs.2.2.2, fun h => by cases h⟩
  | succ m =>
    have hle : 1 ≤ m + 1 := by omega
    simp only [hle, ↓reduceIte]
    refine ⟨s1Fin, hR, ?_⟩
    rw [runState_succ_cont_wr p1 sys (m + 1) hs1, runState_succ_cont_wr p1 sys m hs2]
    congr 1

/-- **Generic `(2, 1)` Combinator 5 (`stutter_halt_after_cont`):**
    Discharges `PackedStepSim` when `p2` halts `.outOfCompute vm2` in 1 step and `p1` takes
    1 `.cont` step to `s1Mid` with `s1Mid.vm.cu ≤ 0` (`fusedCmpBranch`, `winLoadPair64`, `winStorePair64` OOC)! -/
theorem stutter_halt_after_cont {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 s1Mid : PackedIrState} {vm2 : VmState}
    (hstep2 : stepPackedIr p2 sys s2 = .halt .outOfCompute vm2)
    (hs1 : stepPackedIr p1 sys s1 = .cont s1Mid)
    (hcuMid : s1Mid.vm.cu ≤ 0)
    (hobs : VmObsEq vm2 s1Mid.vm) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  unfold PackedStepSim
  rw [hstep2]
  intro n
  rw [runState_succ_cont_wr p1 sys n hs1]
  cases n with
  | zero =>
    rw [runState_zero_wr]
    exact ⟨rfl, hobs.1, hobs.2.1, hobs.2.2.1, hobs.2.2.2, fun h => by cases h⟩
  | succ m =>
    rw [runState_cu_le_zero p1 sys s1Mid hcuMid m]
    exact ⟨rfl, hobs.1, hobs.2.1, hobs.2.2.1, hobs.2.2.2, fun h => by cases h⟩

/-- **Generic `(1, 1)` Fault Combinator 6 (`stutter_halt0`):**
    Immediate 1-step halt agreement (`divByZeroOrOverflow`, 1st load/store AV). -/
theorem stutter_halt0 {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 : PackedIrState} {c2 c1 : ExitCode} {vm2 vm1 : VmState}
    (hstep2 : stepPackedIr p2 sys s2 = .halt c2 vm2)
    (hstep1 : stepPackedIr p1 sys s1 = .halt c1 vm1)
    (hobs : OutcomeObsEq (.halt c2 vm2) (.halt c1 vm1)) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  unfold PackedStepSim
  rw [hstep2]
  intro n
  rw [runState_succ_halt_wr p1 sys n hstep1]
  exact hobs

/-! ### 4.2 Whole-Program `(k, 1)` Local-Window Refinement Modulo `RegsAgreeOn (liveAt pc)` -/

/-- Simulation relation for local-window rewriting modulo live-register quotient `liveAt`:
    - In `coldMidBlock = true` (mid-block `callx` landing), requires full 11-register equality (`allRegsMask`).
    - In normal execution (`coldMidBlock = false`), requires `RegsAgreeOn (liveAt pc)` only! -/
def LiveQuotientRel (liveAt : Nat → UInt16) (s2 s1 : PackedIrState) : Prop :=
  StateAgreeOn (if s1.coldMidBlock then allRegsMask else liveAt s1.vm.pc) s2 s1

theorem liveQuotientRel_init (liveAt : Nat → UInt16) (st : VmState) (hwf : RegsWf st) :
    LiveQuotientRel liveAt { vm := st } { vm := st } where
  pcEq := rfl; cuEq := rfl; framesEq := rfl; memEq := rfl
  faultVaddrEq := rfl; faultLenEq := rfl; faultKindEq := rfl
  returnDataEq := rfl; returnProgramIdEq := rfl
  regsSizeEq := rfl; regsHiEq := fun _ _ _ => rfl
  coldEq := rfl; wf1 := hwf; wf2 := hwf
  valid1 := packedIrStateValid_init st; valid2 := packedIrStateValid_init st
  regsAgree := regsAgreeOn_refl _ _

/-- Successor live-after mask required for an untouched op at `pc` under `liveAt`. -/
def slotOutLiveMask (p : PackedIrProg) (liveAt : Nat → UInt16) (pc : Nat) (op : IrOpView) : UInt16 :=
  match op with
  | .empty => 0
  | .exit => allRegsMask
  | .ja off => liveAt (jumpTargetPc pc off)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    liveAt (jumpTargetPc pc off) ||| liveAt (pc + 1)
  | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    liveAt (jumpTargetPc (pc + 1) brOff) ||| liveAt (pc + 2)
  | .callImm tgt => liveAt tgt.toNat
  | .callSyscall _ | .callReg _ => allRegsMask
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    let stride := if span == 0 then 1 else span.toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    liveAt (((pc : Int) + (stride : Int) + off.toInt).toNat) ||| liveAt (pc + stride)
  | _ => liveAt (pc + op.slotSpan)

/-- Backward liveness soundness condition for a single untouched slot `pc` in `p1`:
    `useMask op ⊆ liveAt pc` and `slotOutLiveMask p1 liveAt pc op \ defMask op ⊆ liveAt pc`. -/
def SlotLiveSound (p1 : PackedIrProg) (liveAt : Nat → UInt16) (pc : Nat) : Prop :=
  let op := p1.getSlot pc
  regMaskSub (useMask op) (liveAt pc) ∧
  regMaskSub (slotOutLiveMask p1 liveAt pc op &&& ~~~defMask op) (liveAt pc)

private theorem liveQuotientRel_of_stepOpView_untouched {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {liveAt : Nat → UInt16} {s2 s1 : PackedIrState}
    (hhdr : ProgHeaderEq p2 p1)
    (hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty))
    (hsys : SyscallPcWf sys)
    (htail : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p1.getSlot s1.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p2.getSlot (s1.vm.pc + 1) = p1.getSlot (s1.vm.pc + 1) ∧
      p2.getSlot (s1.vm.pc + 3) = p1.getSlot (s1.vm.pc + 3))
    (hwinMacro : (∃ sp ct ca r0 r1 r2 r3 a0 a1,
        p1.getSlot s1.vm.pc = .macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1 ∨
        p1.getSlot s1.vm.pc = .macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1 ∨
        p1.getSlot s1.vm.pc = .macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) →
      s2.win0 = s1.win0 ∧ s2.win1 = s1.win1)
    (hlive : SlotLiveSound p1 liveAt s1.vm.pc)
    (hR : StateAgreeOn (liveAt s1.vm.pc) s2 s1)
    (hcold : s1.coldMidBlock = false) :
    StepOutcomeObsRel (LiveQuotientRel liveAt)
      (stepOpView p2 sys (p1.getSlot s1.vm.pc) s2 false)
      (stepOpView p1 sys (p1.getSlot s1.vm.pc) s1 false) := by
  have hcongr := stepOpView_congr_on_useMask p2 p1 sys hsys (p1.getSlot s1.vm.pc) s2 s1 false
    (liveAt s1.vm.pc) (slotOutLiveMask p1 liveAt s1.vm.pc (p1.getSlot s1.vm.pc))
    hhdr hemp htail hwinMacro hlive.1 hlive.2 hR
  have hlift : ∀ {st2' st1' : PackedIrState},
      StateAgreeOn (slotOutLiveMask p1 liveAt s1.vm.pc (p1.getSlot s1.vm.pc)) st2' st1' →
      st1'.coldMidBlock = false →
      regMaskSub (liveAt st1'.vm.pc) (slotOutLiveMask p1 liveAt s1.vm.pc (p1.getSlot s1.vm.pc)) →
      LiveQuotientRel liveAt st2' st1' := by
    intro st2' st1' hst hcf hsub
    unfold LiveQuotientRel; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    exact hst.mono hsub
  have hcoldNext : ∀ (op : IrOpView) (st' : PackedIrState),
      stepOpView p1 sys op s1 false = .cont st' →
      (op = .callReg (match op with | .callReg r => r | _ => 0) → st'.vm = st'.vm) ∧
      (∀ (r : Reg), op ≠ .callReg r → st'.coldMidBlock = false) := by
    intro op st' hst
    refine ⟨fun _ => rfl, fun r hne => ?_⟩
    cases op with
    | empty | nop _ | fusedCmpBranch _ _ _ _ _ _ _ _ _ | macroOp _ _ _ _ _ _ _ _ _ _ =>
      cases op with
      | empty => simp [stepOpView] at hst
      | nop _ =>
        simp only [stepOpView, stepMacroFixed, stepMacroCond] at hst
        split at hst; · split at hst <;> cases hst
        split at hst; · injection hst with h; subst h; rfl
        cases hst
      | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
        simp only [stepOpView] at hst; split at hst; · cases hst
        split at hst <;> cases hst
      | macroOp kind _ _ _ _ _ _ _ _ _ =>
        cases kind with
        | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64
        | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
          simp only [stepOpView, stepMacroOp, stepMacroFixed, stepMacroCond] at hst
          split at hst; · split at hst <;> cases hst
          split at hst; · injection hst with h; subst h; simpa [PackedIrState.setReg, PackedIrState.setReg2] using hcold
          cases hst
        | constUdiv64 =>
          simp only [stepOpView, stepMacroOp, stepMacroFixed, stepMacroCond] at hst
          split at hst; · cases hst
          split at hst; · split at hst <;> cases hst
          split at hst; · injection hst with h; subst h; simpa [PackedIrState.setReg] using hcold
          cases hst
        | constUdiv32 =>
          simp only [stepOpView, stepMacroOp, stepMacroFixed, stepMacroCond] at hst
          split at hst; · cases hst
          split at hst; · split at hst <;> cases hst
          split at hst; · injection hst with h; subst h; simpa [PackedIrState.setReg] using hcold
          cases hst
        | pubkeyEqBranch =>
          simp only [stepOpView, stepMacroOp, stepMacroCond] at hst
          split at hst
          · split at hst
            · split at hst; · split at hst <;> cases hst
              split at hst; · injection hst with h; subst h; rfl
              cases hst
            · cases hst
          · split at hst
            · split at hst
              · split at hst; · split at hst <;> cases hst
                split at hst; · injection hst with h; subst h; rfl
                cases hst
              all_goals (unfold stepMacroFaultAt at hst; split at hst <;> (split at hst <;> cases hst))
            · cases hst
        | winLoadPair64 =>
          simp only [stepOpView, stepMacroOp] at hst
          split at hst; · cases hst
          split at hst; · cases hst
          split at hst
          · unfold stepMacroFaultAt at hst; split at hst <;> (split at hst <;> cases hst)
          · cases hst
        | winStorePair64 =>
          simp only [stepOpView, stepMacroOp] at hst
          have hwc : ∀ ra rb npc, stepWinStorePairCold p1 s1 ra rb npc ≠ .cont st' := by
            intro ra rb npc h; unfold stepWinStorePairCold at h
            cases p1.getSlot (s1.vm.pc + 1) with
            | fastWinStoreReg _ w _ _ _ _ =>
              cases w with
              | b8 =>
                dsimp only at h; split at h; · cases h
                split at h; · cases h
                split at h
                · unfold stepMacroFaultAt at h; split at h <;> (split at h <;> cases h)
                · cases h
              | _ => cases h
            | _ => cases h
          split at hst
          · split at hst
            · split at hst <;> cases hst
            · exact absurd hst (hwc _ _ _)
          · exact absurd hst (hwc _ _ _)
    | callReg reg => exact absurd rfl (hne reg)
    | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ | fastFrameLoad _ _ _
    | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
    | fastWinLoad _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
      simp only [stepOpView, Bool.false_and] at hst; split at hst; · cases hst
      injection hst with h; subst h; rfl
    | endian _ _ | lddw _ _ | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
    | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | frameBump _ | checkedWindow _ _ _ _ _ =>
      simp only [stepOpView, Bool.false_and] at hst
      injection hst with h; subst h
      first | rfl | (unfold PackedIrState.setWin; split <;> rfl)
    | callImm _ =>
      simp only [stepOpView, Bool.false_and] at hst
      split at hst; · cases hst
      split at hst; · cases hst
      injection hst with h; subst h; rfl
    | callSyscall _ =>
      simp only [stepOpView, Bool.false_and] at hst
      split at hst; · injection hst with h; subst h; rfl
      cases hst
    | exit =>
      simp only [stepOpView, Bool.false_and] at hst
      split at hst; · injection hst with h; subst h; rfl
      cases hst
  -- Dispatch on the step outcome pair; for every `.cont` / `.contSpan` check target PC is in `slotOutLiveMask`.
  have hpcOut : ∀ (op : IrOpView) (st' : PackedIrState),
      (stepOpView p1 sys op s1 false = .cont st' ∨
       ∃ e sv, stepOpView p1 sys op s1 false = .contSpan e st' sv) →
      (op = .exit → st'.vm.frames.size = st'.vm.frames.size) →
      (∀ r, op ≠ .callReg r) → (∀ h, op ≠ .callSyscall h) → op ≠ .exit →
      regMaskSub (liveAt st'.vm.pc) (slotOutLiveMask p1 liveAt s1.vm.pc op) ∧ st'.coldMidBlock = false := by
    intro op st' hstep _ hncr hncs hnex
    cases op with
    | empty =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp [stepOpView] at h
    | callReg reg => exact absurd rfl (hncr reg)
    | callSyscall h => exact absurd rfl (hncs h)
    | exit => exact absurd rfl hnex
    | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ | fastFrameLoad _ _ _
    | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
    | fastWinLoad _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, Bool.false_and] at h
      · split at h; · cases h
        injection h with h; subst h; exact ⟨regMaskSub_refl _, rfl⟩
      · split at h <;> cases h
    | endian _ _ | lddw _ _ | frameBump _ =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, Bool.false_and] at h
      · injection h with h; subst h; exact ⟨regMaskSub_refl _, rfl⟩
      · cases h
    | checkedWindow _ _ _ _ _ =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, Bool.false_and] at h
      · injection h with h; subst h
        unfold PackedIrState.setWin; split <;> exact ⟨regMaskSub_refl _, rfl⟩
      · cases h
    | ja off =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, Bool.false_and] at h
      · injection h with h; subst h; exact ⟨regMaskSub_refl _, rfl⟩
      · cases h
    | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, Bool.false_and] at h
      · injection h with h; subst h
        dsimp only [slotOutLiveMask, PackedIrState.clearWins, IrOpView.slotSpan]
        split
        · exact ⟨regMaskSub_or_left _ _, rfl⟩
        · exact ⟨regMaskSub_or_right _ _, rfl⟩
      · cases h
    | callImm tgt =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, Bool.false_and] at h
      · split at h; · cases h
        split at h; · cases h
        injection h with h; subst h; exact ⟨regMaskSub_refl _, rfl⟩
      · split at h; · cases h
        split at h <;> cases h
    | nop _ =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, stepMacroFixed, stepMacroCond, Bool.false_and] at h
      · split at h; · split at h <;> cases h
        split at h; · injection h with h; subst h; exact ⟨regMaskSub_refl _, rfl⟩
        cases h
      · split at h; · split at h <;> cases h
        split at h; · cases h
        injection h with _ h _; subst h; exact ⟨regMaskSub_refl _, rfl⟩
    | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
      rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, Bool.false_and] at h
      · split at h; · cases h
        split at h <;> cases h
      · split at h; · cases h
        split at h; · cases h
        injection h with _ h _; subst h
        dsimp only [slotOutLiveMask, PackedIrState.clearWins, IrOpView.slotSpan]
        split
        · exact ⟨regMaskSub_or_left _ _, rfl⟩
        · exact ⟨regMaskSub_or_right _ _, rfl⟩
    | macroOp kind sp _ _ _ _ _ _ _ a1 =>
      cases kind with
      | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64
      | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
        rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, stepMacroOp, stepMacroFixed, stepMacroCond] at h
        · split at h; · split at h <;> cases h
          split at h; · injection h with h; subst h; exact ⟨regMaskSub_refl _, hcold⟩
          cases h
        · split at h; · split at h <;> cases h
          split at h; · cases h
          injection h with _ h _; subst h; exact ⟨regMaskSub_refl _, hcold⟩
      | constUdiv64 | constUdiv32 =>
        rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, stepMacroOp, stepMacroFixed, stepMacroCond] at h
        · split at h; · cases h
          split at h; · split at h <;> cases h
          split at h; · injection h with h; subst h; exact ⟨regMaskSub_refl _, hcold⟩
          cases h
        · split at h; · cases h
          split at h; · split at h <;> cases h
          split at h; · cases h
          injection h with _ h _; subst h; exact ⟨regMaskSub_refl _, hcold⟩
      | pubkeyEqBranch =>
        have hdest : ∀ (taken : Bool),
            regMaskSub (liveAt (if taken then ((s1.vm.pc : Int) + ((if sp == 0 then 1 else sp.toNat : Nat) : Int) + (Int16.ofUInt16 a1.toUInt16).toInt).toNat
                                else s1.vm.pc + if sp == 0 then 1 else sp.toNat))
              (slotOutLiveMask p1 liveAt s1.vm.pc (.macroOp .pubkeyEqBranch sp _ _ _ _ _ _ _ a1)) := by
          intro taken; cases taken <;> dsimp only [slotOutLiveMask]
          · exact regMaskSub_or_right _ _
          · exact regMaskSub_or_left _ _
        rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, stepMacroOp, stepMacroCond] at h
        · split at h
          · split at h
            · split at h; · split at h <;> cases h
              split at h; · injection h with h; subst h; exact ⟨hdest _, rfl⟩
              cases h
            · cases h
          · split at h
            · split at h
              · split at h; · split at h <;> cases h
                split at h; · injection h with h; subst h; exact ⟨hdest _, rfl⟩
                cases h
              all_goals (unfold stepMacroFaultAt at h; split at h <;> (split at h <;> cases h))
            · cases h
        · split at h
          · split at h
            · split at h; · split at h <;> cases h
              split at h; · cases h
              injection h with _ h _; subst h; exact ⟨hdest _, rfl⟩
            · cases h
          · split at h
            · split at h
              · split at h; · split at h <;> cases h
                split at h; · cases h
                injection h with _ h _; subst h; exact ⟨hdest _, rfl⟩
              all_goals (unfold stepMacroFaultAt at h; split at h <;> (split at h <;> cases h))
            · cases h
      | winLoadPair64 =>
        rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, stepMacroOp] at h
        · split at h; · cases h
          split at h; · cases h
          split at h
          · unfold stepMacroFaultAt at h; split at h <;> (split at h <;> cases h)
          · cases h
        · split at h; · cases h
          split at h; · cases h
          split at h
          · unfold stepMacroFaultAt at h; split at h <;> (split at h <;> cases h)
          · injection h with _ h _; subst h; exact ⟨regMaskSub_refl _, hcold⟩
      | winStorePair64 =>
        have hwc : ∀ ra rb npc,
            (stepWinStorePairCold p1 s1 ra rb npc = .cont st' → False) ∧
            (∀ e sv, stepWinStorePairCold p1 s1 ra rb npc = .contSpan e st' sv → st'.vm.pc = npc ∧ st'.coldMidBlock = hcold.symm ▸ s1.coldMidBlock) := by
          intro ra rb npc
          refine ⟨fun h => ?_, fun e sv h => ?_⟩
          · unfold stepWinStorePairCold at h
            cases p1.getSlot (s1.vm.pc + 1) with
            | fastWinStoreReg _ w _ _ _ _ =>
              cases w with
              | b8 =>
                dsimp only at h; split at h; · cases h
                split at h; · cases h
                split at h; · unfold stepMacroFaultAt at h; split at h <;> (split at h <;> cases h)
                cases h
              | _ => cases h
            | _ => cases h
          · unfold stepWinStorePairCold at h
            cases p1.getSlot (s1.vm.pc + 1) with
            | fastWinStoreReg _ w _ _ _ _ =>
              cases w with
              | b8 =>
                dsimp only at h; split at h; · cases h
                split at h; · cases h
                split at h; · unfold stepMacroFaultAt at h; split at h <;> (split at h <;> cases h)
                injection h with _ h _; subst h; exact ⟨rfl, rfl⟩
              | _ => cases h
            | _ => cases h
        rcases hstep with h | ⟨_, _, h⟩ <;> simp only [stepOpView, stepMacroOp] at h
        · split at h
          · split at h
            · split at h <;> cases h
            · exact False.elim ((hwc _ _ _).1 h)
          · exact False.elim ((hwc _ _ _).1 h)
        · split at h
          · split at h
            · split at h; · cases h
              injection h with _ h _; subst h; exact ⟨regMaskSub_refl _, hcold⟩
            · obtain ⟨hp', hc'⟩ := (hwc _ _ _).2 _ _ h
              dsimp only [slotOutLiveMask, IrOpView.slotSpan]
              rw [hp']; exact ⟨regMaskSub_refl _, by rw [hc', hcold]⟩
          · obtain ⟨hp', hc'⟩ := (hwc _ _ _).2 _ _ h
            dsimp only [slotOutLiveMask, IrOpView.slotSpan]
            rw [hp']; exact ⟨regMaskSub_refl _, by rw [hc', hcold]⟩
  -- Finally transport `StateAgreeOn (slotOutLiveMask ...)` to `LiveQuotientRel liveAt`!
  have hallSub : ∀ m : UInt16, regMaskSub (m &&& allRegsMask) allRegsMask := by
    intro m; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
    cases m.toBitVec.getLsbD i <;> cases allRegsMask.toBitVec.getLsbD i <;> rfl
  have hliveAll : ∀ pc, (liveAt pc &&& allRegsMask) = liveAt pc → regMaskSub (liveAt pc) allRegsMask := by
    intro pc h; rw [← h]; exact hallSub _
  cases ho2 : stepOpView p2 sys (p1.getSlot s1.vm.pc) s2 false <;>
  cases ho1 : stepOpView p1 sys (p1.getSlot s1.vm.pc) s1 false <;>
    rw [ho2, ho1] at hcongr
  case halt.halt => exact hcongr
  case haltSpan.haltSpan => exact hcongr
  case cont.cont =>
    rename_i st2' st1'
    by_cases hcr : ∃ r, p1.getSlot s1.vm.pc = .callReg r
    · rcases hcr with ⟨r, hr⟩
      rw [hr] at hcongr
      unfold LiveQuotientRel; split
      · exact hcongr
      · exact { hcongr with regsAgree := fun reg hrg _ =>
          hcongr.regsAgree reg hrg (by
            rw [regBit16_ne_zero_iff reg allRegsMask hrg]
            have : ∀ x : Fin 11, (0x07FF : UInt16).toBitVec.getLsbD x.val = true := by decide
            exact this ⟨reg.toNat, hrg⟩) }
    · by_cases hcs : ∃ h, p1.getSlot s1.vm.pc = .callSyscall h
      · rcases hcs with ⟨h, hh⟩
        rw [hh] at hcongr
        unfold LiveQuotientRel; split
        · exact hcongr
        · exact { hcongr with regsAgree := fun reg hrg _ =>
            hcongr.regsAgree reg hrg (by
              rw [regBit16_ne_zero_iff reg allRegsMask hrg]
              have : ∀ x : Fin 11, (0x07FF : UInt16).toBitVec.getLsbD x.val = true := by decide
              exact this ⟨reg.toNat, hrg⟩) }
      · by_cases hex : p1.getSlot s1.vm.pc = .exit
        · rw [hex] at hcongr
          unfold LiveQuotientRel; split
          · exact hcongr
          · exact { hcongr with regsAgree := fun reg hrg _ =>
              hcongr.regsAgree reg hrg (by
                rw [regBit16_ne_zero_iff reg allRegsMask hrg]
                have : ∀ x : Fin 11, (0x07FF : UInt16).toBitVec.getLsbD x.val = true := by decide
                exact this ⟨reg.toNat, hrg⟩) }
        · have ⟨hsub, hcf⟩ := hpcOut (p1.getSlot s1.vm.pc) st1' (Or.inl ho1) (fun _ => rfl)
            (fun r hr => hcr ⟨r, hr⟩) (fun h hh => hcs ⟨h, hh⟩) hex
          exact hlift hcongr hcf hsub
  case contSpan.contSpan =>
    rename_i e2 st2' sv2 e1 st1' sv1
    obtain ⟨he, hst, hsv⟩ := hcongr
    refine ⟨he, ?_, hsv⟩
    by_cases hcr : ∃ r, p1.getSlot s1.vm.pc = .callReg r
    · rcases hcr with ⟨r, hr⟩; rw [hr] at ho1; simp [stepOpView] at ho1
      split at ho1; · cases ho1
      split at ho1; · cases ho1
      split at ho1 <;> cases ho1
    · by_cases hcs : ∃ h, p1.getSlot s1.vm.pc = .callSyscall h
      · rcases hcs with ⟨h, hh⟩; rw [hh] at ho1; simp [stepOpView] at ho1; split at ho1 <;> cases ho1
      · by_cases hex : p1.getSlot s1.vm.pc = .exit
        · rw [hex] at ho1; simp [stepOpView] at ho1; split at ho1 <;> cases ho1
        · have ⟨hsub, hcf⟩ := hpcOut (p1.getSlot s1.vm.pc) st1' (Or.inr ⟨e1, sv1, ho1⟩) (fun _ => rfl)
            (fun r hr => hcr ⟨r, hr⟩) (fun h hh => hcs ⟨h, hh⟩) hex
          exact hlift hst hcf hsub
  all_goals exact False.elim hcongr

/-- **Universal Whole-Program `(k, 1)` Local-Window Refinement Combinator (`runFuel_obsEq_of_windowRefinement`):**
    Proves ONCE over `packedSemantics.runFuel` that replacing any set of contiguous `k`-slot windows
    `[pc .. pc + span)` (where `p2.getSlot pc ≠ p1.getSlot pc`) with fused `macroOp` / `fusedCmpBranch`
    steps — preserving `LiveQuotientRel liveAt` (exact observable state + `RegsAgreeOn (liveAt dest)`)
    at each rewritten window head while preserving headers, `.empty` slots, and untouched-op liveness —
    induces full `OutcomeObsEq` across ALL `fuel : Nat` (including cold mid-block `callx` landings!). -/
theorem runFuel_obsEq_of_windowRefinement {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    (liveAt : Nat → UInt16)
    (hhdr : ProgHeaderEq p2 p1)
    (hemp : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty))
    (hsys : SyscallPcWf sys)
    (hliveUntouched : ∀ pc < p1.numSlots, p2.getSlot pc = p1.getSlot pc → SlotLiveSound p1 liveAt pc)
    (htailUntouched : ∀ pc < p1.numSlots, p2.getSlot pc = p1.getSlot pc →
      (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p1.getSlot pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p2.getSlot (pc + 1) = p1.getSlot (pc + 1) ∧ p2.getSlot (pc + 3) = p1.getSlot (pc + 3))
    (hwinMacroUntouched : ∀ s2 s1, LiveQuotientRel liveAt s2 s1 →
      s1.vm.pc < p1.numSlots → p2.getSlot s1.vm.pc = p1.getSlot s1.vm.pc →
      (∃ sp ct ca r0 r1 r2 r3 a0 a1,
        p1.getSlot s1.vm.pc = .macroOp .pubkeyEqBranch sp ct ca r0 r1 r2 r3 a0 a1 ∨
        p1.getSlot s1.vm.pc = .macroOp .winLoadPair64 sp ct ca r0 r1 r2 r3 a0 a1 ∨
        p1.getSlot s1.vm.pc = .macroOp .winStorePair64 sp ct ca r0 r1 r2 r3 a0 a1) →
      s2.win0 = s1.win0 ∧ s2.win1 = s1.win1)
    (hwindow : ∀ s2 s1, LiveQuotientRel liveAt s2 s1 →
      ¬ s1.vm.cu ≤ 0 → s1.vm.pc < p1.numSlots →
      ¬ (s1.coldMidBlock && !p1.isLeader s1.vm.pc) = true →
      p2.getSlot s1.vm.pc ≠ p1.getSlot s1.vm.pc →
      PackedStepSim p2 p1 sys (LiveQuotientRel liveAt) s2 s1)
    (fuel : Nat) (vm : VmState) (hwf : RegsWf vm) :
    OutcomeObsEq (packedSemantics.runFuel p2 sys fuel vm)
                 (packedSemantics.runFuel p1 sys fuel vm) := by
  apply packedStepSim_runState (LiveQuotientRel liveAt) (fun _ _ h => h.vmObsEq) _ fuel
    { vm := vm } { vm := vm } (liveQuotientRel_init liveAt vm hwf)
  intro s2 s1 hR
  by_cases hcu : s1.vm.cu ≤ 0
  · apply packedStepSim_of_lockstep
    have hcu2 : s2.vm.cu ≤ 0 := hR.cuEq.symm ▸ hcu
    rw [stepPackedIr_cu_le_zero p2 sys s2 hcu2, stepPackedIr_cu_le_zero p1 sys s1 hcu]
    exact ⟨rfl, hR.pcEq, hR.cuEq, hR.framesEq, hR.memEq, fun h => by cases h⟩
  · by_cases hpc : s1.vm.pc ≥ p1.numSlots
    · apply packedStepSim_of_lockstep
      have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR.cuEq ▸ h)
      have hpc2 : s2.vm.pc ≥ p2.numSlots := by rw [hR.pcEq, hhdr.numSlots_eq]; exact hpc
      unfold stepPackedIr
      simp only [hcu, hcu2, hpc, hpc2, ↓reduceIte]
      exact ⟨rfl, hR.pcEq, by rw [hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
    · have hpcLt : s1.vm.pc < p1.numSlots := by omega
      have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR.cuEq ▸ h)
      have hpc2 : ¬ s2.vm.pc ≥ p2.numSlots := by rw [hR.pcEq, hhdr.numSlots_eq]; omega
      by_cases hcold : (s1.coldMidBlock && !p1.isLeader s1.vm.pc) = true
      · -- Cold mid-block `callx` landing: steps identical `rawText` on full 11-reg agreement!
        apply packedStepSim_of_lockstep
        have hcold1 : s1.coldMidBlock = true := (Bool.and_eq_true _ _).mp hcold |>.1
        have hcold2 : (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
          rw [hR.coldEq, hR.pcEq, hhdr.isLeader_eq]; exact hcold
        have hvmEq : s2.vm = s1.vm := by
          have hAll : StateAgreeOn allRegsMask s2 s1 := by
            unfold LiveQuotientRel at hR; simpa [hcold1] using hR
          exact hAll.vm_eq_of_allRegs
        unfold stepPackedIr
        simp only [hcu, hcu2, hpc, hpc2, hcold, hcold2, ↓reduceIte,
                   hhdr.version_eq, hhdr.rawText_eq, hvmEq, hemp]
        split
        · exact OutcomeObsEq.refl _
        · cases decodeAtWithMode p1.version p1.rawText s1.vm.pc p1.version.staticSyscalls with
          | error _ => exact OutcomeObsEq.refl _
          | ok insn =>
            have hcongr := stepOpView_congr_on_useMask p2 p1 sys hsys (IrOpView.ofInsn insn) s2 s1 true
              allRegsMask allRegsMask hhdr hemp
              (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases insn <;> cases h)
              (fun ⟨_, _, _, _, _, _, _, _, _, h⟩ => by
                rcases h with h | h | h <;> (cases insn <;> cases h))
              (by
                unfold regMaskSub; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
                have hall : ∀ k : Fin 11, (allRegsMask : UInt16).toBitVec.getLsbD k.val = true := by decide
                by_cases hi11 : i < 11
                · simp [hall ⟨i, hi11⟩]
                · have hu0 : (useMask (IrOpView.ofInsn insn)).toBitVec.getLsbD i = false := by
                    have hrb : ∀ r : Reg, (regBit r).toBitVec.getLsbD i = false := fun r => by
                      by_cases hr : r.toNat < 11
                      · rw [regBit16_getLsbD hr i hi]; simp [show i ≠ r.toNat by omega]
                      · unfold regBit IrOpView.regBit; simp [hr]
                    have h0 : (0 : UInt16).toBitVec.getLsbD i = false := by simp
                    have ha0 : (allRegsMask : UInt16).toBitVec.getLsbD i = false := by
                      have : ∀ x : Fin 16, ¬ x.val < 11 → (0x07FF : UInt16).toBitVec.getLsbD x.val = false := by decide
                      exact this ⟨i, hi⟩ hi11
                    have hcs0 : (calleeSavedMask : UInt16).toBitVec.getLsbD i = false := by
                      have : ∀ x : Fin 16, ¬ x.val < 11 → (0x07C0 : UInt16).toBitVec.getLsbD x.val = false := by decide
                      exact this ⟨i, hi⟩ hi11
                    have hex0 : (exitUseMask : UInt16).toBitVec.getLsbD i = false := by
                      have : ∀ x : Fin 16, ¬ x.val < 11 → (0x0001 : UInt16).toBitVec.getLsbD x.val = false := by decide
                      exact this ⟨i, hi⟩ hi11
                    cases insn <;> dsimp only [IrOpView.ofInsn, useMask]
                    all_goals try (split <;> try split)
                    all_goals simp [hrb, h0, ha0, hcs0, hex0, UInt16.toBitVec_or, BitVec.getLsbD_or]
                  simp [hu0])
              (by
                apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
                simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
                cases allRegsMask.toBitVec.getLsbD i <;> simp)
              (by unfold LiveQuotientRel at hR; simpa [hcold1] using hR)
            cases ho2 : stepOpView p2 sys (IrOpView.ofInsn insn) s2 true <;>
            cases ho1 : stepOpView p1 sys (IrOpView.ofInsn insn) s1 true <;>
              rw [ho2, ho1] at hcongr
            case halt.halt => exact hcongr
            case haltSpan.haltSpan => exact hcongr
            case cont.cont =>
              unfold LiveQuotientRel; split
              · exact hcongr
              · exact { hcongr with regsAgree := fun reg hrg _ =>
                  hcongr.regsAgree reg hrg (by
                    rw [regBit16_ne_zero_iff reg allRegsMask hrg]
                    have : ∀ x : Fin 11, (0x07FF : UInt16).toBitVec.getLsbD x.val = true := by decide
                    exact this ⟨reg.toNat, hrg⟩) }
            case contSpan.contSpan =>
              obtain ⟨he, hst, hsv⟩ := hcongr
              refine ⟨he, ?_, hsv⟩
              unfold LiveQuotientRel; split
              · exact hst
              · exact { hst with regsAgree := fun reg hrg _ =>
                  hst.regsAgree reg hrg (by
                    rw [regBit16_ne_zero_iff reg allRegsMask hrg]
                    have : ∀ x : Fin 11, (0x07FF : UInt16).toBitVec.getLsbD x.val = true := by decide
                    exact this ⟨reg.toNat, hrg⟩) }
            all_goals exact False.elim hcongr
      · -- Normal non-cold slot: either rewritten window head (`hwindow`) or untouched slot (`stepOpView_congr_on_useMask`)!
        by_cases hsame : p2.getSlot s1.vm.pc = p1.getSlot s1.vm.pc
        · apply packedStepSim_of_lockstep
          have hcold2 : ¬ (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
            rw [hR.coldEq, hR.pcEq, hhdr.isLeader_eq]; exact hcold
          unfold stepPackedIr
          simp only [hcu, hcu2, hpc, hpc2, hcold, hcold2, ↓reduceIte, hR.pcEq, hsame]
          have hRclear : StateAgreeOn (liveAt s1.vm.pc)
              { s2 with coldMidBlock := false } { s1 with coldMidBlock := false } := by
            have hreg : RegsAgreeOn (liveAt s1.vm.pc) s2.vm s1.vm := by
              unfold LiveQuotientRel at hR
              by_cases hc : s1.coldMidBlock = true
              · simp only [hc, ↓reduceIte] at hR
                exact fun r hr _ => hR.regsAgree r hr (by
                  rw [regBit16_ne_zero_iff r allRegsMask hr]
                  have : ∀ x : Fin 11, (0x07FF : UInt16).toBitVec.getLsbD x.val = true := by decide
                  exact this ⟨r.toNat, hr⟩)
              · simp only [hc, ↓reduceIte] at hR; exact hR.regsAgree
            exact { hR with coldEq := rfl, regsAgree := hreg }
          exact liveQuotientRel_of_stepOpView_untouched hhdr hemp hsys
            (htailUntouched s1.vm.pc hpcLt hsame)
            (fun hm => hwinMacroUntouched s2 s1 hR hpcLt hsame hm)
            (hliveUntouched s1.vm.pc hpcLt hsame)
            hRclear rfl
        · exact hwindow s2 s1 hR hcu hpcLt hcold hsame

end StutteringWindowRefinement

#trjitt_verify_axioms instLawfulBEqAluOp
#trjitt_verify_axioms instLawfulBEqMemWidth
#trjitt_verify_axioms instLawfulBEqJmpCond
#trjitt_verify_axioms instLawfulBEqEndianKind
#trjitt_verify_axioms instLawfulBEqMacroKind
#trjitt_verify_axioms instLawfulBEqIrOpView
#trjitt_verify_axioms packedIrStateValid_getWin
#trjitt_verify_axioms stepOpView_ldx_vaddr_eq
#trjitt_verify_axioms stepOpView_stx_vaddr_eq
#trjitt_verify_axioms stepOpView_stImm_vaddr_eq
#trjitt_verify_axioms stepOpView_ldx_eq_mov_of_load
#trjitt_verify_axioms stepOpView_fastFrameLoad_eq_mov_of_load
#trjitt_verify_axioms stepOpView_fastFrameLoad_eq_ldx
#trjitt_verify_axioms stepOpView_fastFrameStoreReg_eq_stx
#trjitt_verify_axioms stepOpView_fastFrameStoreImm_eq_stImm
#trjitt_verify_axioms stepOpView_frameBump_eq_add10
#trjitt_verify_axioms stepOpView_fastWinLoad_eq_ldx
#trjitt_verify_axioms stepOpView_fastWinStoreReg_eq_stx
#trjitt_verify_axioms stepOpView_fastWinStoreImm_eq_stImm
#trjitt_verify_axioms regsAgreeOn_mono
#trjitt_verify_axioms regsAgreeOn_getReg
#trjitt_verify_axioms regsAgreeOn_setReg
#trjitt_verify_axioms regsAgreeOn_setReg_right_dead
#trjitt_verify_axioms regsAgreeOn_setReg_left_dead
#trjitt_verify_axioms stepOpView_congr_on_useMask
#trjitt_verify_axioms StutterTrace.single
#trjitt_verify_axioms StutterTrace.trans
#trjitt_verify_axioms stutterTrace_runState_ge
#trjitt_verify_axioms stutterTrace_runState_lt
#trjitt_verify_axioms stutter_stepMacroCond
#trjitt_verify_axioms stutter_stepMacroFixed
#trjitt_verify_axioms stutter_stepMacroFaultAt
#trjitt_verify_axioms stutter_contSpan1
#trjitt_verify_axioms stutter_halt_after_cont
#trjitt_verify_axioms stutter_halt0
#trjitt_verify_axioms runFuel_obsEq_of_windowRefinement

end Trjitt.Ir
