import Trjitt.Backend.X64ProgramDefs
import Trjitt.Backend.X64UnitsAny

/-!
# From the first slot of a block to its way out

`body_run`: a guest that can pay for the block runs it slot by slot, and the host with it. It ends at the label of another block, at a trap, or in front of the
call, the system call or the `exit` that the block ends with (`Hand`).
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Backend.X64ProgramMem (HostReads)

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (sliceOp_macro)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless)
open Trjitt.Backend.X64MeterCheck Trjitt.Backend.X64Emit.Meter
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64ColdRepair (cleared)
open Trjitt.Backend.MachPlanSliceProofs

section Sim

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-! ## 1. Doors -/

/-- **From a block's label to its door.** -/
theorem Setting.to_door (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {n : Int} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hi : i < plan.blocks.size) (hpc : st.vm.pc = plan.blocks[i]!.startPc.toNat)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan plan.blocks[i]!.startPc.toNat) st n ms.1) :
    ∃ k mt, StepN arch.machine k ms mt ∧ LiveIn arch a ir plan vmE (doorAt ir plan i) st n mt.1 ∧ Certified arch a ir plan vmE st mt.1 := by
  obtain ⟨h1, h2, HL, hI⟩ := hL
  rw [(X.start_eq hi).1] at h2
  obtain ⟨k, mt, r1, ⟨q1, q2, q3⟩, hx⟩ := door_of_label (env := oracleEnv a) (cfg := ir.cfg) X.cov.fits X.starts
    (by rw [ofPlan_headers_size]; exact hi) X.cov.wf.noGaps (x64FrameBias_bound _ _) rfl (X.behind_door hi).walk ⟨hI, h1, h2⟩
  refine ⟨k, mt, r1, ⟨q2, q3, HL, q1⟩, HL, q1, fun c hc => ?_⟩
  rw [hpc, (X.start_eq hi).1] at hc
  obtain ⟨x, base, mo, span, wr, rfl, hr, hcl⟩ := (X.cov.blocks i hi).certs c hc
  exact ⟨hr, .inl (by rw [hx, ite_eq_left hcl])⟩

/-- **From the block in front**, over the clear. -/
theorem Setting.front_door (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {n : Int} {st : PackedIrState} {ms : X64Arch.MachineState}
    (hi : i < plan.blocks.size) (hpro : proIdAt ir (drvInp plan) i = none)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan (est ir (drvInp plan) i)) st n ms.1)
    (hK : Certified arch a ir plan vmE st ms.1) :
    ∃ k mt, StepN arch.machine k ms mt ∧ LiveIn arch a ir plan vmE (doorAt ir plan i) st n mt.1 ∧ Certified arch a ir plan vmE st mt.1 := by
  obtain ⟨h1, h2, -⟩ := hL
  obtain ⟨HL, hI, hA⟩ := hK
  obtain ⟨k, mt, r1, ⟨q1, q2, q3⟩, hx⟩ := door_of_front (env := oracleEnv a) (cfg := ir.cfg) X.cov.fits X.starts
    (by rw [ofPlan_headers_size]; exact hi) hpro (X.behind_door hi) ⟨hI, h1, h2⟩
  exact ⟨k, mt, r1, ⟨q2, q3, HL, q1⟩, HL, q1, fun c hc => (hA c hc).same (hx _)⟩

/-! ## 2. A slot -/

/-- The last slot of a block, met by the walk that decides whether the block ends in a transfer. -/
theorem go_last {ir : PackedIrProg} {e q : Nat} {fuel : Nat} :
    ∀ {s : Nat} (l : Nat), Strides ir s q → q < e → e ≤ q + (ir.getSlot q).slotSpan →
      (∀ p, Strides ir s p → p ≤ q → (ir.getSlot p).slotStride = (ir.getSlot p).slotSpan) → e - s < fuel →
      blockEndsUnconditional.go ir e s l fuel = q := by
  induction fuel with
  | zero => intro s l _ _ _ _ h; omega
  | succ f ih =>
    intro s l hs hq he hm hf
    have hle := hs.le
    have hp := slotSpan_pos (ir.getSlot s)
    rw [blockEndsUnconditional.go]
    simp only [ge_iff_le, Nat.not_le.mpr (show s < e by omega), ↓reduceIte, opSlotAdvance_eq_slotSpan]
    cases hs with
    | refl =>
      cases f with
      | zero => omega
      | succ f =>
        rw [blockEndsUnconditional.go]
        simp only [ge_iff_le, he, ↓reduceIte]
    | step hr =>
      rw [hm s (.refl _) hle] at hr
      refine ih _ hr hq he (fun p hp' hpq => hm p (.step (by rw [hm s (.refl _) hle]; exact hp')) hpq) (by omega)

/-- The slots that stay in the block or branch. -/
theorem slot_plain (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hi : i < plan.blocks.size) {s : EmitState} {pc cu c : Nat} {β : Int}
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hw1 : Walk (fixedIds ir (drvInp plan)) (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid
      false false pc cu s) (hot ir (drvInp plan) (i + 1)).1)
    (hok : SlotOk fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) pc (ir.getSlot pc)) (hloc : Local (ir.getSlot pc))
    (hne : ir.getSlot pc ≠ .empty) (hlt : pc < ir.numSlots) (hcuB : (meterAt ir plan i).paid.natAbs + cu + opCuMax (ir.getSlot pc) < 2 ^ 30)
    (hcost : opCuMax (ir.getSlot pc) ≤ c)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - cu + β) c pc st m.1.1) :
    SlotEnd H (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      fast ir.cfg.stackFrameSize (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1
      (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp plan)) ir
      (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s))
      ((meterAt ir plan i).paid - (cu + opCuMax (ir.getSlot pc)) + β) (c - opCuMax (ir.getSlot pc)) (pc + (ir.getSlot pc).slotSpan) pc β st
      m.1 m.2 := by
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hpc := C.pc
  have hfund := C.fund
  generalize hop : ir.getSlot pc = op at hok hloc hne hcost hcuB
  cases hok with
  | op hok =>
    rw [← hop] at hok hcost hcuB
    have := slot_step (g := m.2) (ms := m.1) (X.ctx vmE hi) X.image (placed_block X.cov.fits X.starts hi') w0 hw1 hok hlt hcost hcuB C
    rwa [hop] at this
  | regs hm =>
    have hcost' := hcost
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hm; cases hb with | jcc hj => cases hj
    have h1 := hm.meta.2.1
    have hn : (meterAt ir plan i).paid - cu + β = ((meterAt ir plan i).paid - (cu + opCuMax op) + β) + opCuMax op := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan))
      (meterAt ir plan i).paid false false pc cu s) := inferInstance
    have hext := P.ext_at (w0.trans ws) hw1
    subst hpc
    cases hm with
    | mk k sp ct ca r0 r1 r2 r3 a0 a1 o1 o2 =>
      have hle : RegMacro.price ct ca (RegMacro.verdict st.vm k r0 r1 r2 a0 a1) ≤ opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := RegMacro.price_le _ _ _
      have hs := RegMacro.macro_span arch a.codeBase o1 o2 (sys := sys) (tk := s.toEmitTasks) (b := s.cb) (ir := ir) (st := st) hop hcu hlt C.cold
        (srcOk_of hM (by decide)) (by omega) (by rw [hop]; exact hrel) (P.good_at w0 (ws.trans hw1)).wf (wf_compiled X.cov.fits) hext C.at_
      rw [hop] at hs
      obtain ⟨st', mt, k', r⟩ := cursor_of_span (H := H) (g := m.2) (c' := c - opCuMax (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1)) (by omega) C hs
      refine .inl ⟨_, st', mt, k', r.1, r.2.1, by rw [hop]; trivial, ?_, nb⟩
      unfold offAt slotOut; rw [hop]; exact r.2.2.1
  | nop n =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.nop n) = Nat.max 1 n.toNat := by
      show (if n == 0 then 1 else n.toNat) = _
      by_cases h0 : n = 0
      · subst h0; rfl
      · have : n.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
        simp only [beq_iff_eq, h0, ↓reduceIte]
        exact (Nat.max_eq_right (by omega)).symm
    rw [hc] at hcost ⊢
    have hm1 : 1 ≤ Nat.max 1 n.toNat := Nat.le_max_left _ _
    have hn : (meterAt ir plan i).paid - cu + β = ((meterAt ir plan i).paid - (cu + (Nat.max 1 n.toNat : Nat)) + β) + (Nat.max 1 n.toNat : Nat) := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    have h := X64OpSim.sim_nop arch a.codeBase (sys := sys) hcu (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact hop)
      (by omega) hrel C.at_
    obtain ⟨st', mt, k, r⟩ := cursor_of_span (H := H) (g := m.2) (c' := c - Nat.max 1 n.toNat) (by omega) C h
    have eO : slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s = s := by
      unfold slotOut; rw [hop]; rfl
    rw [eO]
    exact .inl ⟨_, st', mt, k, r.1, r.2.1, by rw [hop]; trivial, by rw [hpc] at r; exact r.2.2.1, nb⟩
  | window ws wr base mo span hws =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.checkedWindow ws wr base mo span) = 1 := rfl
    rw [hc] at hcost ⊢
    have hn : (meterAt ir plan i).paid - cu + β = ((meterAt ir plan i).paid - (cu + (1 : Nat)) + β) + (1 : Nat) := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    obtain ⟨st', mt, k, g1, g2, g3, -, g4, g5, g6, g7, ⟨gM, -, -, gR, -⟩, -⟩ := X64OpSimWinGuard.sim_checkedWindow (sys := sys) hws
      (by rw [hpc]; exact hop) hcu (by rw [hpc]; exact hlt) C.cold hM hrel C.at_
    have eO : slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s = s := by
      unfold slotOut; rw [hop]; rfl
    rw [eO]
    have e10 : st'.vm.getReg 10 = st.vm.getReg 10 := by simp only [VmState.getReg, gR]
    refine .inl ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, X64Arch.stepN_oracle_of_machine arch H m.2 g5, by rw [hop]; trivial,
      ⟨by rw [g2, hpc]; rfl, g4, ?_, g6, g7, ⟨HL, gM⟩, fun hq => framePos_of hM gM e10 (C.inv.frame hq)⟩, nb⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  | bump delta hf =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.frameBump delta) = 1 := rfl
    rw [hc] at hcost ⊢
    have hn : (meterAt ir plan i).paid - cu + β = ((meterAt ir plan i).paid - (cu + (1 : Nat)) + β) + (1 : Nat) := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan))
      (meterAt ir plan i).paid false false pc cu s) := inferInstance
    have eO : (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s).cb =
        X64OpSimMem.emitBump s.cb delta := by
      unfold slotOut; rw [hop]; unfold emitX64Op; dsimp only; rw [X64LayoutProofs.withCb_cb]; rfl
    have hext := P.ext_at (w0.trans ws) hw1
    rw [eO] at hext
    obtain ⟨st', mt, k, g1, g2, g3, -, g4, g5, g6, g7, gM, -⟩ := X64OpSimMem.sim_bump (sys := sys)
      (FrameGuest.guest_frameBump hcu (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact hop)) hM hrel (P.good_at w0 (ws.trans hw1)).wf
      (wf_compiled X.cov.fits) X.img hext C.at_
    refine .inl ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, X64Arch.stepN_oracle_of_machine arch H m.2 g5, by rw [hop]; trivial,
      ⟨by rw [g2, hpc]; rfl, g4, ?_, g6, by unfold offAt; rw [eO]; exact g7, ⟨HL, gM⟩, fun hq => by rw [hf] at hq; cases hq⟩, nb⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  | addFrame delta hf =>
    have nb : ∀ {P : Prop}, Branchy (ir.getSlot pc) → P := fun hb => by
      rw [hop] at hb; cases hb with | jcc hj => cases hj
    have hc : opCuMax (.alu64Imm .add 10 delta) = 1 := rfl
    rw [hc] at hcost ⊢
    have hn : (meterAt ir plan i).paid - cu + β = ((meterAt ir plan i).paid - (cu + (1 : Nat)) + β) + (1 : Nat) := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hrel := C.rel
    rw [hn] at hrel
    obtain ⟨HL, hM⟩ := C.inv.mem
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan))
      (meterAt ir plan i).paid false false pc cu s) := inferInstance
    have eO : (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s).cb =
        X64OpSimMem.emitBump s.cb delta := by
      have hv : ir.version.manualStackFrameBump = true := by
        have := X.cov.wf.operands pc hlt
        rw [hop] at this
        exact (by simpa [IrOpView.operandOk, wregOk] using this : _ ∧ _).2
      unfold slotOut; rw [hop]; unfold emitX64Op emitAluAt; dsimp only; rw [X64LayoutProofs.withCb_cb]
      simp only [Bool.false_eq_true, ↓reduceIte, emitX64Alu64ImmToBuf, emitX64Alu64Imm, hv]
      rfl
    have hext := P.ext_at (w0.trans ws) hw1
    rw [eO] at hext
    obtain ⟨st', mt, k, g1, g2, g3, -, g4, g5, g6, g7, gM, -⟩ := X64OpSimMem.sim_bump (sys := sys)
      (FrameGuest.guest_addFrame hcu (by rw [hpc]; exact hlt) C.cold (by rw [hpc]; exact hop)) hM hrel (P.good_at w0 (ws.trans hw1)).wf
      (wf_compiled X.cov.fits) X.img hext C.at_
    refine .inl ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, X64Arch.stepN_oracle_of_machine arch H m.2 g5, by rw [hop]; trivial,
      ⟨by rw [g2, hpc]; rfl, g4, ?_, g6, by unfold offAt; rw [eO]; exact g7, ⟨HL, gM⟩, fun hq => by rw [hf] at hq; cases hq⟩, nb⟩
    rw [g3, Arm64SliceSim.cu_pred_toInt (by omega)]; omega
  | empty => exact absurd rfl hne
  | call t => exact absurd rfl (hloc.1 t)
  | syscall h => exact absurd rfl (hloc.2.1 h)
  | exit => exact absurd rfl hloc.2.2.2
  | callReg r => exact absurd rfl (hloc.2.2.1 r)

/-- What a conditional branch leaves alone. -/
theorem branchy_leaves {c : Nat} {st st' : PackedIrState} (hop : Branchy (ir.getSlot st.vm.pc)) (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') (hm : st'.vm.mem = st.vm.mem) :
    Leaves1 ir.cfg (ir.getSlot st.vm.pc) st st' := by
  refine ⟨⟨by rw [hm]; exact extMemLayoutEq_refl _, fun r hr => ?_⟩, fun _ hk => frame_kept hcu hpc hcold h hk⟩
  unfold Took at h
  rw [Arm64SliceSim.stepPackedIr_hot hcu hpc hcold rfl] at h
  generalize ir.getSlot st.vm.pc = op at hop h hr
  cases hop with
  | jcc hj => cases hj <;> rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView] at h <;> cases h <;> rfl
  | fused w32 isImm op cond d src off a b =>
    cases hf : fusedWritesDst op with
    | false =>
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView, hf, Bool.false_eq_true, ↓reduceIte] at h <;> (repeat' split at h) <;>
        first
          | (cases h; done)
          | (injection h with _ e2 _; subst e2; simp only [hf, Bool.false_eq_true, ↓reduceIte]; rfl)
    | true =>
      simp only [IrOpView.defRegMask, hf, ↓reduceIte] at hr
      have hne := Ne.symm (regBit_ne ((by decide : ∀ d : Fin 10, (d.val.toUInt8 : Sbpf.Reg).toNat < 11) d) hr)
      rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView, hf, ↓reduceIte] at h <;> (repeat' split at h) <;>
        first
          | (cases h; done)
          | (injection h with _ e2 _; subst e2; simp only [hf, ↓reduceIte]
             exact vmState_getReg_setReg_ne { st.vm with cu := st.vm.cu - 1 } _ _ _ hne)

theorem branchy_made {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} (h : Branchy op) : madeAt xmm pc op = none := by
  cases h with
  | jcc hj => cases hj <;> rfl
  | fused => rfl

/-- **The slots that stay in the block or branch**, with the certificates. -/
theorem local_step (X : Setting arch a ir plan fast H) {vmE : VmState} {i : Nat} {st : PackedIrState}
    {m : X64Arch.MachineState × HostSide} (hi : i < plan.blocks.size) {s : EmitState} {pc cu c : Nat} {β : Int}
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (h1 : Walk (fixedIds ir (drvInp plan)) (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid
      false false pc cu s) (hot ir (drvInp plan) (i + 1)).1)
    (hok : SlotQ ir plan fast pc (ir.getSlot pc)) (hloc : Local (ir.getSlot pc))
    (hne : ir.getSlot pc ≠ .empty) (hlt : pc < ir.numSlots) (hcuB : (meterAt ir plan i).paid.natAbs + cu + opCuMax (ir.getSlot pc) < 2 ^ 30)
    (hcost : opCuMax (ir.getSlot pc) ≤ c) (hv : PackedIrStateValid st)
    (hca : Cacheless ir st)
    (C : Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - cu + β) c pc st m.1.1)
    (hK : Certified arch a ir plan vmE st m.1.1) :
    (∃ (u : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys u st st' ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ Falls (ir.getSlot pc) ∧
      Cur arch a ir plan fast vmE (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s))
        ((meterAt ir plan i).paid - (cu + opCuMax (ir.getSlot pc)) + β) (c - opCuMax (ir.getSlot pc)) (pc + (ir.getSlot pc).slotSpan) st' mt.1 ∧
      Certified arch a ir plan vmE st' mt.1) ∨
    (∃ (u tgt : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys u st st' ∧
      StepN (arch.oracleMachine H) k m (mt, m.2) ∧ BranchTo pc tgt (ir.getSlot pc) ∧
      Cur arch a ir plan fast vmE (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (compileX64CodeBuf ir plan).2[(resolveJumpTarget (drvTargets ir (drvInp plan)) tgt).toNat]!.toNat) ((meterAt ir plan i).paid - (cu + opCuMax (ir.getSlot pc)) + β)
        (c - opCuMax (ir.getSlot pc)) tgt st' mt.1) ∨
    RunHalt arch H ir.cfg (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      ir β st m.1 m.2 ∨
    RunLost arch H ir.cfg (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a)
      (hot ir (drvInp plan) (i + 1)).1 (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      ir β st m.1 m.2 := by
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hm1 := (SlotOk.meta hok.1).1
  have hm2 : 1 ≤ opCuMax (ir.getSlot pc) := (SlotOk.meta hok.1).2
  have hpc := C.pc
  have hfund := C.fund
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  have S := slot_plain X hi w0 h1 hok.1 hloc hne hlt hcuB hcost C
  rcases hok.2 with h0 | ⟨hg | hbr | ht, hp⟩
  · refine S.imp (fun ⟨c, st', mt, k, t1, t2, t3, C', _⟩ => ⟨c, st', mt, k, t1, t2, t3, C', ?_⟩) id
    exact .none ⟨C'.rel, C'.at_, C'.inv.mem⟩ (by rw [C'.pc, ← hm1]; exact h0)
  · -- an operation of the kind that also stands behind window guards
    left
    have P := placed_block X.cov.fits X.starts hi'
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid
      false false pc cu s) := inferInstance
    have G := P.good_at w0 (ws.trans h1)
    have hext := P.ext_at (w0.trans ws) h1
    obtain ⟨HL, hI, hA⟩ := hK
    have hrel := C.rel
    rw [show (meterAt ir plan i).paid - cu + β = (meterAt ir plan i).paid - (cu + opCuMax (ir.getSlot pc)) + β + opCuMax (ir.getSlot pc) by omega] at hrel
    subst hpc
    obtain ⟨c, st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := guarded_host (sys := sys) (plan := hotPlan (drvInp plan)) (gs := [])
      (paid := (meterAt ir plan i).paid) (cuB := cu) (tk := s.toEmitTasks) (b := s.cb) (w0 := false) (w1 := false) hg
      X.cov.wf.noGaps rfl (by
        have : s.targets = drvTargets ir (drvInp plan) := w0.targets.trans P.targets
        show s.targets.frameBias = _; rw [this]; rfl) (x64FrameBias_bound _ _) X.image.len hv hca C.cold hlt (by omega) hrel hI C.inv.frame
      (fun _ h => absurd h List.not_mem_nil) G.wf X.image.wf hext C.at_
    have hl := leaves_took (sys := sys) hg X.cov.wf.noGaps hv hcu hlt C.cold t1
    refine ⟨c, st', mt, k, t1, X64Arch.stepN_oracle_of_machine arch H m.2 t2, hg.meta.2.2, ⟨t3, t4, by omega, t6, t7, ⟨HL, t8⟩,
      fun hq => framePos_of hI t8 (stepPackedIr_r10 X.cov.wf.operands C.cold (guarded_r10 hg) (cont_of_took t1)) (C.inv.frame hq)⟩, HL, t8, ?_⟩
    rw [t3, ← hm1]
    exact hp.over (guarded_made hg) hA (fun c _ => t9.1 (xreg c.reg)) hl
  · refine S.imp (fun ⟨c, st', mt, k, t1, t2, t3, C', hc⟩ => ⟨c, st', mt, k, t1, t2, t3, C', ?_⟩) id
    obtain ⟨q1, q2, q3⟩ := hc hbr
    obtain ⟨HL, hI, hA⟩ := hK
    refine ⟨HL, q3 HL hI, ?_⟩
    rw [C'.pc, ← hm1]
    subst hpc
    exact hp.over (branchy_made hbr) hA (fun c _ => by unfold xmmLo; rw [q2]) (branchy_leaves hbr hcu hlt C.cold t1 q1)
  · -- an operation that can halt
    obtain ⟨HL, hI, hA⟩ := hK
    obtain ⟨m1, m2, m3, m4⟩ := ht.meta
    subst hpc
    have m3' : opCuMax (ir.getSlot st.vm.pc) = 1 := m3
    rw [m3'] at hcost hcuB
    rw [m2, m3']
    rcases trap_step (H := H) (g := m.2) (ms := m.1) (sys := sys) (X.ctx vmE hi) X.image (placed_block X.cov.fits X.starts hi') w0 h1 ht hlt hcuB
      C.cold (by omega) C.rel hI C.at_ with ⟨st', mt, k, t1, t2, t3, t4, t5, t6, t7, ⟨HL', hwid, t8⟩, t9⟩ | h
    · have hl := trap_leaves (sys := sys) ht hcu hlt C.cold t1
      refine .inl ⟨1, st', mt, k, t1, t2, m4, ⟨t3, t4, by omega, t6, t7, ⟨HL', t8⟩,
        fun hq => framePos_of hI t8 (stepPackedIr_r10 X.cov.wf.operands C.cold (ht.run (fast := fast) (F := 0)).r10 (cont_of_took t1)) (C.inv.frame hq)⟩, HL', t8, ?_⟩
      rw [t3, ← m1]
      exact hp.over (trap_made ht) (hA.wider hwid) (fun c _ => t9.1 (xreg c.reg)) hl
    · exact .inr (.inr (.inl h))

/-- Nothing is claimed behind a slot that is no operation of a slice and no conditional branch. -/
theorem SlotCert.last {pc : Nat} {op : IrOpView} (h : SlotCert ir plan fast pc op) (h1 : op.slotStride = 1)
    (hn : ∀ gs xm, ¬ GuardedOp ir fast ir.cfg.stackFrameSize xm gs pc op) (hb : ¬ Branchy op) (ht : ¬ TrapOp op) : certsAt ir plan (pc + 1) = [] := by
  rcases h with h | ⟨h | h | h, -⟩
  · rw [h1] at h; exact h
  · exact absurd h (hn _ _)
  · exact absurd h hb
  · exact absurd h ht

/-- An operation that ends its block and hands on to its end, there or out of a callee. -/
def Transfers (ir : PackedIrProg) : IrOpView → Prop
  | .callImm t => (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false
  | .callSyscall _ | .callReg _ => True
  | _ => False

theorem Transfers.stride {op : IrOpView} (h : Transfers ir op) : op.slotStride = 1 ∧ op.isBlockTerminator = true ∧ op ≠ .empty ∧ opCuMax op = 1 ∧ op.slotSpan = 1 := by
  cases op <;> first | exact h.elim | exact ⟨rfl, rfl, by simp, rfl, rfl⟩

theorem Transfers.not_guarded {op : IrOpView} (h : Transfers ir op) {gs : List WindowGuardPlan} {xm : X64Xmm.Plan} {pc : Nat} :
    ¬ GuardedOp ir fast ir.cfg.stackFrameSize xm gs pc op := by
  intro g
  cases g with
  | alu h' _ => cases h' <;> exact h
  | fusedOp h' => cases h' <;> exact h
  | fork h' | quot h' => cases h' <;> exact h
  | _ => exact h

theorem Transfers.not_trap {op : IrOpView} (h : Transfers ir op) : ¬ TrapOp op := by
  intro g
  cases g with
  | div h' _ => cases h' <;> exact h
  | load => exact h

/-- **No certificate waits behind a call or a syscall** of a covered block. -/
theorem simple_bare {q : Nat} (ht : Transfers ir (ir.getSlot q)) (hs : Simple ir plan fast (SlotQ ir plan fast) q) : certsAt ir plan (q + 1) = [] := by
  rcases hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact SlotCert.last h ht.stride.1 (fun _ _ => ht.not_guarded) (fun hb => by revert ht hb; cases ir.getSlot q <;> first | exact fun h => h.elim | (intro _ hb; cases hb with | jcc h => cases h)) ht.not_trap
  · generalize ir.getSlot q = op at h ht
    cases h <;> exact ht.elim

theorem slices_bare {l : List MachSlice} {i pc cu : Nat} (h : SlicesOk ir plan i fast (SlotQ ir plan fast) l pc cu) :
    ∀ q, Strides ir pc q → q < ((drvInp plan).block i).endPc.toNat → Transfers ir (ir.getSlot q) → certsAt ir plan (q + 1) = [] := by
  have simple : ∀ {q : Nat}, Transfers ir (ir.getSlot q) → Simple ir plan fast (SlotQ ir plan fast) q → certsAt ir plan (q + 1) = [] := simple_bare
  induction h with
  | nil => exact fun q hq hlt _ => by have := hq.le; omega
  | cons sl l h hlt hE hs hr ih =>
    intro q hq hqE ht
    by_cases hin : q < sl.endPc.toNat
    case neg => exact ih q (hs.tail hq (by omega)) hqE ht
    cases h with
    | plain _ hall => exact simple ht (hall q hq hin)
    | lone g hl hall =>
      cases hq with
      | refl =>
        obtain ⟨out, ho⟩ := hl.op
        generalize ir.getSlot sl.startPc.toNat = op at ho ht
        cases ho <;> exact ht.elim
      | step hq =>
        have h1 : (ir.getSlot sl.startPc.toNat).slotStride = 1 := by
          obtain ⟨out, ho⟩ := hl.op
          generalize ir.getSlot sl.startPc.toNat = op at ho
          cases ho <;> rfl
        rw [h1] at hq
        exact simple ht (hall q hq hin)
    | guarded g0 g1 hg hall =>
      by_cases hst : q < guardStop ir plan i g1 sl
      · rcases hg.ops q hq hst with (h | h) | h
        · exact absurd h ht.not_guarded
        · exact absurd h ht.not_trap
        · generalize ir.getSlot q = op at h ht
          cases h <;> exact ht.elim
      · exact simple ht (hall q (hg.lands.tail hq (by omega)) hin)
    | pubkey g0 g1 hp =>
      obtain ⟨r2, r3, a0, a1, hop, -⟩ := hp.op
      cases hq with
      | refl => rw [hop] at ht; exact ht.elim
      | step hq =>
        have := hq.le
        have hst := hp.stop
        rw [hop] at this
        have : sl.startPc.toNat + 16 ≤ q := this
        omega

theorem Setting.bare (X : Setting arch a ir plan fast H) {i q : Nat} (hi : i < plan.blocks.size) (hq : Strides ir plan.blocks[i]!.startPc.toNat q)
    (hE : q < plan.blocks[i]!.endPc.toNat) (ht : Transfers ir (ir.getSlot q)) : certsAt ir plan (q + 1) = [] := by
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
  rcases (X.cov.blocks i hi).body with ⟨-, h⟩ | ⟨-, h⟩
  · exact simple_bare ht (h q hq hE)
  · exact slices_bare h q (by rw [← eS]; exact hq) (by rw [← eE]; exact hE) ht

/-! ## 3. A block -/

/-- No call, no system call and no empty slot. -/
def Quietly (op : IrOpView) : Prop := (∀ t, op ≠ .callImm t) ∧ (∀ r, op ≠ .callReg r) ∧ (∀ x, op ≠ .callSyscall x) ∧ op ≠ .empty

theorem Local.quietly {op : IrOpView} (h : Local op) (he : op ≠ .empty) : Quietly op := ⟨h.1, h.2.2.1, h.2.1, he⟩

theorem item_quiet {gs : List WindowGuardPlan} {xm : X64Xmm.Plan} {pc : Nat} {op : IrOpView}
    (h : GuardedOp ir fast ir.cfg.stackFrameSize xm gs pc op ∨ TrapOp op) : Quietly op := by
  rcases h with g | g
  · cases g with
    | alu h' _ => cases h' <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | fusedOp h' => cases h' <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | fork h' | quot h' => cases h' <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | _ => exact ⟨by simp, by simp, by simp, by simp⟩
  · cases g with
    | div h' _ => cases h' <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | load => exact ⟨by simp, by simp, by simp, by simp⟩

/-- **Behind a window item** the guest goes on at the next slot, whatever its last operation was. -/
theorem item_end {i : Nat} {s s' : EmitState} {pc cu pc' cu' : Nat} (h : WinItem ir plan i fast s pc cu s' pc' cu') :
    ∃ q, Strides ir pc q ∧ q < pc' ∧ pc' = q + (ir.getSlot q).slotStride ∧ Falls (ir.getSlot q) ∧ Quietly (ir.getSlot q) := by
  cases h with
  | lone sl g h =>
    obtain ⟨out, ho⟩ := h.op
    obtain ⟨m1, m2, -, m4⟩ := lone_meta ho
    refine ⟨_, .refl _, by omega, by rw [m1], m4, ?_⟩
    generalize ir.getSlot sl.startPc.toNat = op at ho
    cases ho <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | guarded sl g0 g1 h =>
    obtain ⟨q, h1, h2, h3⟩ := last_of h.lands h.lt
    obtain ⟨_, k⟩ := slice_plain (h.ops q h1 h2)
    exact ⟨q, h1, h2, h3, (behind_meta k).2.2, item_quiet k⟩
  | pubkey sl g0 g1 h =>
    obtain ⟨_, _, _, _, e, -⟩ := h.op
    have hst := h.stop
    exact ⟨_, .refl _, by omega, by rw [e]; exact hst, by rw [e]; trivial, by rw [e]; exact ⟨by simp, by simp, by simp, by simp⟩⟩
  | mirror =>
    rename_i h hp
    obtain ⟨m1, m2, -, m4⟩ := h.meta
    refine ⟨_, .refl _, by omega, by rw [m1], m4, ?_⟩
    generalize ir.getSlot pc = op at h
    cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩

theorem endOf_quiet {op : IrOpView} {q e : Nat} (h : Falls op) (hq : Quietly op) : endOf op q e = .jump e ∨ ∃ t, endOf op q e = .cond t e :=
  endOf_falls h hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

/-- A walk has one last operation. -/
theorem last_unique {s q1 q2 e : Nat} (h1 : Strides ir s q1) (h2 : Strides ir s q2) (l1 : q1 < e) (l2 : q2 < e)
    (e1 : e = q1 + (ir.getSlot q1).slotStride) (e2 : e = q2 + (ir.getSlot q2).slotStride) : q1 = q2 := by
  have key : ∀ {a b : Nat}, Strides ir a b → a < b → a + (ir.getSlot a).slotStride ≤ b := fun h hl => by
    cases h with
    | refl => omega
    | step h => exact h.le
  rcases Nat.lt_trichotomy q1 q2 with h | h | h
  · have := key (h1.tail h2 (Nat.le_of_lt h)) h; omega
  · exact h
  · have := key (h2.tail h1 (Nat.le_of_lt h)) h; omega

/-- **The plan of the meter takes a block to end as its last operation does.** -/
theorem Setting.ends (X : Setting arch a ir plan fast H) {i q : Nat} (hi : i < plan.blocks.size)
    (hq : Strides ir ((drvInp plan).block i).startPc.toNat q) (hlt : q < ((drvInp plan).block i).endPc.toNat)
    (he : ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotStride) :
    (scanOf ir (drvInp plan).headers[i]!).1 = endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat := by
  obtain ⟨h1, h2, -⟩ := header_eq (plan := plan) hi
  obtain ⟨-, -, -, h3⟩ := X.layout hi
  obtain ⟨S, hs⟩ := X.strides hi
  unfold scanOf
  rw [h1, h2]
  obtain ⟨q', k1, k2, k3, k4⟩ := scan_last (ir := ir) (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1)
    ((drvInp plan).block i).startPc.toNat 0 none S h3 (Nat.lt_succ_self _) hs
  rw [k4, last_unique hq k1 hlt k2 he (by rw [hs q' k1 k2]; exact k3)]

/-- **In front of the operation that ends block `i`**: `exit`, a call to a slot that is there, or a system call. `s` is the emitter in front of it. -/
structure HandAt (ir : PackedIrProg) (plan : MachPlan) (i cu : Nat) (s : EmitState) (st : PackedIrState) : Prop where
  way    : Strides ir ((drvInp plan).block i).startPc.toNat st.vm.pc
  lt     : st.vm.pc < ((drvInp plan).block i).endPc.toNat
  last   : ((drvInp plan).block i).endPc.toNat = st.vm.pc + 1
  op     : ir.getSlot st.vm.pc = .exit ∨ Transfers ir (ir.getSlot st.vm.pc)
  paid   : (meterAt ir plan i).paid = (cu : Int) + 1
  walk   : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s
  rest   : Walk (fixedIds ir (drvInp plan)) (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s
    (some ((drvInp plan).block i).startPc.toNat)) (hot ir (drvInp plan) (i + 1)).1
  behind : Transfers ir (ir.getSlot st.vm.pc) → Behind ir plan i (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s
    (some ((drvInp plan).block i).startPc.toNat))
  vals   : X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat st.vm.pc st.vm
  cold   : st.coldMidBlock = false
  funds  : 1 ≤ st.vm.cu.toInt

/-- **The guest stands in front of the operation that ends the block**, and the host with it. -/
def Hand (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) (vm0 vmE : VmState) (β : Int) (st : PackedIrState)
    (m : X64Arch.MachineState × HostSide) : Prop :=
  ∃ (n k : Nat) (st' : PackedIrState) (m' : X64Arch.MachineState × HostSide) (s : EmitState) (cu : Nat), PPath ir sys n st st' ∧
    StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧ HandAt ir plan i cu s st' ∧
    LiveIn arch a ir plan vmE (offAt ir plan s) st' (β + 1) m'.1.1

variable {E : Nat → VmState → Int → PackedIrState → State → Prop}

theorem refund_small {p : Int} {cu : Nat} (h1 : p.natAbs ≤ 2 ^ 28) (h2 : cu ≤ 2 ^ 27) : (refundOf p cu).natAbs < 2 ^ 30 := by unfold refundOf; omega

/-- What a path leaves of the units. -/
theorem PPath.le {n : Nat} {s t : PackedIrState} (p : PPath ir sys n s t) : t.vm.cu.toInt ≤ s.vm.cu.toInt := by have := p.exact.1; omega

/-- No system call lies on a path, so the host's side is as it was. -/
theorem PPath.side {n : Nat} {s t : PackedIrState} (p : PPath ir sys n s t) : HostSide.of t.vm = .of s.vm := by
  induction p with
  | refl => rfl
  | step P _ t _ ih =>
    obtain ⟨h1, h2, -⟩ := Took.exact P t
    exact ih.trans (Took.side P (not_nonpos (by omega)) t)

/-- **Behind the last slot of a block**, on to the label of the block's end or to the door of the next block. -/
theorem behind_out (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {i : Nat} {β : Int} {st st' : PackedIrState} {n k q : Nat}
    {m m' : X64Arch.MachineState × HostSide} {e : EmitState} (hi : i < plan.blocks.size) (hn : 1 ≤ n) (p : PPath ir sys n st st')
    (hr : StepN (arch.oracleMachine H) k m m') (G : Guest ir plan fast sys vm0 vmE st' m'.2)
    (w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) e) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    (hq : Strides ir ((drvInp plan).block i).startPc.toNat q) (hlt : q < ((drvInp plan).block i).endPc.toNat)
    (he : ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotSpan) (hf : Falls (ir.getSlot q))
    (hw : endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .jump ((drvInp plan).block i).endPc.toNat ∨
      ∃ t, endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .cond t ((drvInp plan).block i).endPc.toNat)
    (C : Cur arch a ir plan fast vmE (offAt ir plan e) ((meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β) 0
      ((drvInp plan).block i).endPc.toNat st' m'.1.1) (hK : Certified arch a ir plan vmE st' m'.1.1) :
    Out arch a ir plan fast E H i vm0 vmE β st m := by
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have way := Exits.of_end hq hlt he hw
  have hfall : blockEndsUnconditional ir ((drvInp plan).block i) = false := falls_not_unconditional (by
    rw [go_last _ hq hlt (Nat.le_of_eq he) (fun p hp hle => (X.strides hi).2 p hp (by omega)) (Nat.lt_succ_self _)]
    exact hf)
  obtain ⟨mu, k', s1, hT⟩ := tail_front (fast := fast) (F := ir.cfg.stackFrameSize) X.cov.fits X.starts hi' hfall w0 ht ⟨C.rel, C.at_, C.inv⟩
  have r1 := hr.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 s1)
  rcases hT with C2 | ⟨rfl, ⟨hk, hs, hnp⟩, C2⟩
  · exact .goes _ n _ st' (mu, m'.2) hn p r1 G C.pc C.cold way ⟨C2.rel, C2.at_, C2.inv.mem⟩
  · have hk' : i + 1 < plan.blocks.size := by rwa [ofPlan_headers_size] at hk
    obtain ⟨k2, mt, s2, hD, hK'⟩ := X.front_door hk' hnp ⟨C2.rel, C2.at_, C2.inv.mem⟩ hK
    have e1 : plan.blocks[i + 1]!.startPc.toNat = ((drvInp plan).block i).endPc.toNat := by rw [(X.start_eq hk').1]; exact hs
    exact .next n _ st' (mt, m'.2) hk' hn p (r1.trans (X64Arch.stepN_oracle_of_machine arch H m'.2 s2)) G (C.pc.trans e1.symm) C.cold
      (by rw [e1]; exact way) hD hK'

/-- **A block, from a slot of it to its way out.** The guest came to the slot by `p`, and the block has not ended before. -/
theorem body_run (X : Setting arch a ir plan fast H) {i : Nat} (hride : Rides arch a ir plan fast E H i) (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int}
    (hβ : 0 ≤ β ∧ β < 2 ^ 62) {st0 : PackedIrState} {m0 : X64Arch.MachineState × HostSide} (h0 : st0.vm.cu.toInt < 2 ^ 62) {s e : EmitState} {pc cu pcE cuE : Nat}
    (hs : Chain ir plan i fast (SlotQ ir plan fast) s pc cu e pcE cuE (invertedPc ir plan i).isSome) (hpE : pcE = ((drvInp plan).block i).endPc.toNat)
    (hcE : cuE = ((drvInp plan).block i).blockMaxCu.toNat) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e) :
    ∀ {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {n k : Nat}, PPath ir sys n st0 st → StepN (arch.oracleMachine H) k m0 m → m.2 = m0.2 →
      Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s → Strides ir ((drvInp plan).block i).startPc.toNat pc →
      Guest ir plan fast sys vm0 vmE st m.2 →
      Cur arch a ir plan fast vmE (offAt ir plan s) ((meterAt ir plan i).paid - cu + β) (((drvInp plan).block i).blockMaxCu.toNat - cu) pc st m.1.1 →
      Certified arch a ir plan vmE st m.1.1 → X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat pc st.vm →
      (pc = ((drvInp plan).block i).endPc.toNat → 1 ≤ n ∧ ∃ q, Strides ir ((drvInp plan).block i).startPc.toNat q ∧ q < pc ∧
        pc = q + (ir.getSlot q).slotSpan ∧ Falls (ir.getSlot q) ∧ (endOf (ir.getSlot q) q pc = .jump pc ∨ ∃ t, endOf (ir.getSlot q) q pc = .cond t pc)) →
      Out arch a ir plan fast E H i vm0 vmE β st0 m0 ∨ Hand arch a ir plan fast H i vm0 vmE β st0 m0 := by
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  obtain ⟨-, hall⟩ := X.strides hi
  have hBd := X.bounds hi
  rw [eS, eE] at hBd
  have hsmall := X.small hi
  obtain ⟨-, c0, c27⟩ := X.cost_eq hi
  have hpd : (meterAt ir plan i).paid.natAbs ≤ 2 ^ 28 := by
    obtain ⟨h1, h2, -⟩ := hsmall
    show ((meterAt ir plan i).charge - (meterAt ir plan i).phi).natAbs ≤ 2 ^ 28
    omega
  have P := placed_block X.cov.fits X.starts hi'
  have wt : Walk (fixedIds ir (drvInp plan)) e (hot ir (drvInp plan) (i + 1)).1 := by rw [ht]; unfold blockFinish blockTail; infer_instance
  generalize hdir : (invertedPc ir plan i).isSome = dir at hs
  induction hs with
  | nil s pc cu =>
    intro st m n k p r hside w0 hd G C hK hV hlast
    subst hpE; subst hcE
    obtain ⟨hn, q, q1, q2, q3, q4, q5⟩ := hlast rfl
    rw [Nat.sub_self] at C
    unfold blockFinish at ht
    rw [hdir, ite_eq_right (by decide)] at ht
    exact .inl (behind_out X hi hn p r G w0 ht q1 q2 q3 q4 q5 C hK)
  | @inverted s pc cu sel hok hlt =>
    intro st m n k p r hside w0 hd G C _ _ _
    unfold blockFinish at ht
    rw [ite_eq_left hdir] at ht
    obtain ⟨dst, hcond, hqE, hend, hlabel⟩ := inverted_label X.cov.fits X.starts sel
    have hh : BlockOp fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) pc (ir.getSlot pc) := by
      have hs := hok.1
      generalize ir.getSlot pc = op at hs hcond ⊢
      cases hs with
      | op h => exact h
      | regs h => cases h; contradiction
      | _ => contradiction
    have hc := hh.cost_pos
    rw [show ((drvInp plan).block i).blockMaxCu.toNat - cu = opCuMax (ir.getSlot pc) by omega] at C
    have hf := C.fund
    have hp := C.pc
    have hloc := block_local hh
    have Pl : Plain ir st := ⟨hp ▸ hlt, C.cold, hp ▸ hloc.2.1⟩
    have hcu : ¬ st.vm.cu ≤ 0 := not_nonpos (by omega)
    have hle := p.le
    have S := inverted_step (paid := (meterAt ir plan i).paid) (g := m.2) (ms := m.1) (plan := hotPlan (drvInp plan))
      X.image P w0 ht hlabel hcond hend hh hlt (by omega) C
    rcases S with ⟨tgt, st', mt, k', t1, t2, way, C'⟩ | halt
    · have path := p.trans (.step Pl (hp ▸ hloc) t1 (.refl _))
      have G' := G.step hcu (hp ▸ hlt) C.cold (hp ▸ hloc) t1
      unfold X64Inverted.target at C'
      rw [jumpId_eq X.cov.fits rfl] at C'
      rw [opSlotAdvance_eq_slotSpan] at hend
      refine .inl (.goes tgt _ _ st' (mt, m.2) (by omega) path (r.trans t2) G' C'.pc C'.cold ?_ ?_)
      · rcases way with br | rfl
        · exact .of_branch hd hqE hend.symm br
        · apply Exits.of_end hd hqE hend.symm
          generalize ir.getSlot pc = op at hcond ⊢
          cases op <;> first | contradiction | exact .inr ⟨_, rfl⟩
      · rw [← hcE, Int.natCast_add]
        exact ⟨C'.rel, C'.at_, C'.inv.mem⟩
    · have live : LiveIn arch a ir plan vmE (offAt ir plan s) st ((meterAt ir plan i).paid - cu + β) m.1.1 :=
        ⟨C.rel, C.at_, C.inv.mem⟩
      exact .inl (Out.before p r hside (X.out_of_halt (hot_tasks_exit ir plan hi') Pl (hp ▸ hloc.2.2.2)
        (by omega) ⟨by omega, by omega⟩ live halt))
  | @item dir s s' e pc cu pc' cu' pcE cuE hE hit hr ih =>
    subst dir
    intro st m n k p r hside w0 hd G C hK hV hlast
    obtain ⟨p1, p2, p3, -, p5⟩ := hit.span
    have hr' : Rest ir plan fast i s' pc' cu' e := by rw [hpE, hcE] at hr; exact hr
    have hcle := hr.cu_le
    have hfund := C.fund
    have hle := p.le
    rcases hride vm0 vmE st m s s' e pc cu pc' cu' β hit hE w0 hr' ht hd G ⟨by omega, by omega, by omega⟩ C hK with
      ⟨n', st', k', m', n1, t1, t2, G', C', hK', hV'⟩ | hout
    · have hg : m'.2 = m0.2 := by rw [G'.side, t1.side, ← G.side, hside]
      refine ih hpE hcE ht wt rfl (p.trans t1) (r.trans t2) hg (w0.trans (hit.from w0)) (hd.trans p3) G' C' hK' (hV' hV) fun hend => ⟨by omega, ?_⟩
      obtain ⟨q, q1, q2, q3, q4, q5⟩ := item_end hit
      exact ⟨q, hd.trans q1, q2, by rw [← p5 q q1 q2]; exact q3, q4, endOf_quiet q4 q5⟩
    · exact .inl (Out.before p r hside hout)
  | @slot dir s e pc cu pcE cuE hqE hok hlt hr ih =>
    subst dir
    intro st m n k p r hside w0 hd G C hK hV hlast
    have hr' : Rest ir plan fast i (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s
        (some ((drvInp plan).block i).startPc.toNat)) (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc)) e := by
      rw [hpE, hcE] at hr; exact hr
    have hcle := hr'.cu_le
    have hle := p.le
    let ms := some ((drvInp plan).block i).startPc.toNat
    have ws : Walk (fixedIds ir (drvInp plan)) s (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s ms) := inferInstance
    have h1 := (hr'.walk (w0.trans ws)).trans wt
    have hmc := SlotOk.meta hok.1
    have hmc1 : 1 ≤ opCuMax (ir.getSlot pc) := hmc.2
    have hfund := C.fund
    have hpc := C.pc
    have hcu1 : 1 ≤ st.vm.cu.toInt := by omega
    have hcu : ¬ st.vm.cu ≤ 0 := not_nonpos (by omega)
    have hL : LiveIn arch a ir plan vmE (offAt ir plan s) st ((meterAt ir plan i).paid - cu + β) m.1.1 := ⟨C.rel, C.at_, C.inv.mem⟩
    have hwb := (P.good_at w0 (ws.trans h1)).wf
    have hext := P.ext_at (w0.trans ws) h1
    have hE1 : TasksLe (hot ir (drvInp plan) (i + 1)).1 (sExit ir (drvInp plan)) := hot_tasks_exit ir plan hi'
    have hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62 := ⟨by omega, by omega⟩
    -- an operation that ends a block ends this one
    have last1 : (ir.getSlot pc).isBlockTerminator = true →
        slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s ms = e ∧
        pc + (ir.getSlot pc).slotSpan = ((drvInp plan).block i).endPc.toNat ∧
        cu + opCuMax (ir.getSlot pc) = ((drvInp plan).block i).blockMaxCu.toNat := fun t1 => by
      have hen := hBd.ends X.heads X.cov.wf.operands hd hqE t1
      rw [hmc.1] at hen
      exact hr'.done (Nat.le_of_eq hen.symm)
    -- a slot that is one jump to its trap stub
    have trap : ∀ {vm' : VmState}, slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s =
          (s.allocFaultStub st.vm.pc.toUInt32 (refundOf (meterAt ir plan i).paid cu) .invalidCallTarget 0 faultKindUnsupported).1.withCb
            (fun b => emitJmpFixup b (s.allocFaultStub st.vm.pc.toUInt32
              (refundOf (meterAt ir plan i).paid cu) .invalidCallTarget 0 faultKindUnsupported).2) →
        slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s =
          slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false st.vm.pc cu s ms →
        (∀ x, ir.getSlot st.vm.pc ≠ .callSyscall x) → stepPackedIr ir sys st = .halt .invalidCallTarget vm' →
        vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1 →
        Out arch a ir plan fast E H i vm0 vmE β st0 m0 := fun {vm'} hout hout0 hq hg hvm => by
      subst hpc
      rw [← hout0] at hext h1
      obtain ⟨mt, k', r1, r2⟩ := trap_run (ms := m.1) X.cov.fits X.abi X.room X.img (refund_small hpd (by omega)) hv hcu1 hout hvm hlt hwb hext
        (h1.tasks.trans hE1) hL
      have e1 : vm'.cu.toInt = st.vm.cu.toInt - 1 := by rw [hvm.2.2, pred_toInt hcu1]
      have t : X64ColdSim.Told a β .invalidCallTarget vm' mt.1 := by
        unfold X64ColdSim.Told
        rw [e1]
        split at r2 <;> rename_i hx
        · rw [ite_eq_left hx]; exact r2
        · rw [ite_eq_right hx]; exact haltRel_of_regs r2 hvm.1 rfl rfl
      have r1 := X64Arch.stepN_oracle_of_machine arch H m.2 r1
      refine Out.before p r hside (.halts 0 k' st .invalidCallTarget vm' vm' (mt, m.2) (.refl _) ⟨hlt, C.cold, hq⟩ (.now hg) ⟨rfl, rfl, fun _ => rfl⟩
        (by decide) (by decide) ?_ r1 rfl t)
      split at r2 <;> exact live_steps X.abi X.room hL r1 r2
    -- the slots that stay in the activation
    have stays : Local (ir.getSlot pc) → ir.getSlot pc ≠ .empty → Out arch a ir plan fast E H i vm0 vmE β st0 m0 ∨ Hand arch a ir plan fast H i vm0 vmE β st0 m0 :=
        fun hloc hne => by
      have eMs : slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s ms =
          slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false pc cu s := slotOut_memStart_eq hloc.1
      have h1' : Walk (fixedIds ir (drvInp plan)) (slotOut ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid
          false false pc cu s) (hot ir (drvInp plan) (i + 1)).1 := eMs ▸ h1
      have Pl : Plain ir st := ⟨hpc ▸ hlt, C.cold, fun x => hpc ▸ hloc.2.1 x⟩
      have S := local_step X hi w0 h1' hok hloc hne hlt (by omega) (by omega) G.valid G.cacheless C hK
      have G' : ∀ {u : Nat} {st' : PackedIrState}, Took ir sys u st st' → Guest ir plan fast sys vm0 vmE st' m.2 :=
        fun t => G.step hcu (hpc ▸ hlt) C.cold (hpc ▸ hloc) t
      have path : ∀ {u : Nat} {st' : PackedIrState}, Took ir sys u st st' → PPath ir sys (0 + u + n) st0 st' := fun t => p.trans (.step Pl (hpc ▸ hloc) t (.refl _))
      have pos : ∀ {u : Nat} {st' : PackedIrState}, Took ir sys u st st' → 1 ≤ 0 + u + n := fun t => by have := (Took.exact Pl t).1; omega
      rcases S with ⟨u, st', mt, k', t1, t2, t3, C', hK'⟩ | ⟨u, tgt, st', mt, k', t1, t2, t3, C'⟩ | hh | hh
      · have hV' : X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat (pc + (ir.getSlot pc).slotSpan) st'.vm := by
          have := X64MemCall.valsHold_step (hpc ▸ hd) C.cold C.rel.1.2.1 (hpc ▸ hV) t1 (by rw [C'.pc, hpc, ← hmc.1])
          rwa [C'.pc] at this
        rw [← eMs] at C'
        refine ih hpE hcE ht wt rfl (path t1) (r.trans t2) hside (w0.trans ws) (by rw [← hmc.1]; exact hd.trans (.step (.refl _))) (G' t1) ?_ hK' hV'
          fun hend => ⟨pos t1, pc, hd, by have := slotSpan_pos (ir.getSlot pc); omega, rfl, t3, endOf_quiet t3 (hloc.quietly hne)⟩
        rw [show (((cu + opCuMax (ir.getSlot pc) : Nat)) : Int) = (cu : Int) + opCuMax (ir.getSlot pc) by omega, Nat.sub_add_eq]
        exact C'
      · rw [jumpId_eq X.cov.fits rfl] at C'
        have hb1 : (ir.getSlot pc).isBlockTerminator = true := by
          revert t3
          cases ir.getSlot pc <;> intro t3 <;> first | rfl | exact t3.elim
        obtain ⟨l1, l2, l3⟩ := last1 hb1
        refine .inl (.goes tgt _ _ st' (mt, m.2) (pos t1) (path t1) (r.trans t2) (G' t1) C'.pc C'.cold (.of_branch hd hqE l2.symm t3) ?_)
        rw [show (meterAt ir plan i).paid - ((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int) + β =
          (meterAt ir plan i).paid - ((cu : Int) + opCuMax (ir.getSlot pc)) + β by omega]
        exact ⟨C'.rel, C'.at_, C'.inv.mem⟩
      · exact .inl (Out.before p r hside (X.out_of_halt hE1 Pl (hpc ▸ hloc.2.2.2) hcu1 hv hL hh))
      · exact .inl (Out.before p r hside (X.out_of_lost hE1 Pl hv hL hh))
    -- the operation the block hands over with
    have hands : (ir.getSlot pc = .exit ∨ Transfers ir (ir.getSlot pc) ∧ Falls (ir.getSlot pc)) →
        Out arch a ir plan fast E H i vm0 vmE β st0 m0 ∨ Hand arch a ir plan fast H i vm0 vmE β st0 m0 := fun hop => by
      have hx : (ir.getSlot pc).isBlockTerminator = true ∧ opCuMax (ir.getSlot pc) = 1 ∧ (ir.getSlot pc).slotSpan = 1 := by
        rcases hop with hop | ⟨hop, -⟩
        · rw [hop]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨-, t2, -, t4, t5⟩ := hop.stride; exact ⟨t2, t4, t5⟩
      obtain ⟨t2, t4, t5⟩ := hx
      obtain ⟨l1, l2, l3⟩ := last1 t2
      rw [t5] at l2
      rw [t4] at l3
      have hen := X.ends hi hd hqE (by rw [hmc.1, t5]; exact l2.symm)
      have hpaid : (meterAt ir plan i).paid = (((drvInp plan).block i).blockMaxCu.toNat : Nat) := by
        have B := (X.meter.block i hi').end_ok
        dsimp only at B
        rw [hen, (header_eq hi).2.2] at B
        have : (meterAt ir plan i).phi - (meterAt ir plan i).charge + ((((drvInp plan).block i).blockMaxCu.toNat : Nat) : Int) = 0 := by
          revert B
          rcases hop with hop | ⟨hop, -⟩
          · rw [hop]; exact fun B => B.1
          · cases hg : ir.getSlot pc <;> rw [hg] at hop <;> first | exact hop.elim | exact fun B => B.2.1 | exact fun B => B.2.2.1 | exact fun B => B.1
        show (meterAt ir plan i).charge - (meterAt ir plan i).phi = _
        omega
      have hn := hr'.ordinary (by omega)
      unfold blockFinish at ht
      rw [hn, ite_eq_right (by decide)] at ht
      subst hpc
      refine .inr ⟨n, k, st, m, s, cu, p, r, G, ⟨hd, hqE, l2.symm, hop.imp_right (·.1), by omega, w0, h1, fun ht' => ?_, hV, C.cold, hcu1⟩, ?_⟩
      · refine ⟨hi', ?_, by rw [l1]; exact ht, falls_not_unconditional ?_⟩
        · exact w0.trans ws
        · rw [go_last _ hd hqE (Nat.le_of_eq (by rw [t5]; exact l2.symm)) (fun p hp hle => hall p hp (by omega)) (Nat.lt_succ_self _)]
          rcases hop with hop | ⟨-, hop⟩
          · rw [hop] at ht'; exact ht'.elim
          · exact hop
      · rw [show β + 1 = (meterAt ir plan i).paid - cu + β by omega]; exact hL
    obtain ⟨hok, hcert⟩ := hok
    generalize hop : ir.getSlot pc = op at hok hcert
    cases hok with
    | op hok => exact stays (hop ▸ block_local hok) (by rw [hop]; intro he; rw [he] at hok; cases hok with
        | run h _ => cases h with
          | alu h _ => cases h
          | div h _ => cases h
        | jcc h => cases h)
    | nop c => exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | window => exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | bump | addFrame => exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | regs h => cases h; exact stays (hop ▸ ⟨by simp, by simp, by simp, by simp⟩) (by rw [hop]; simp)
    | empty =>
      refine .inl (trap (vm' := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN })
        (by unfold slotOut; rw [hpc, hop]; rfl) (slotOut_memStart_eq (by rw [hpc, hop]; simp)).symm (by rw [hpc, hop]; simp) ?_ ⟨rfl, rfl, rfl⟩)
      exact (Arm64SliceSim.stepPackedIr_hot hcu (hpc ▸ hlt) C.cold (hpc ▸ hop)).trans rfl
    | call t =>
      by_cases hv : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = true
      · refine .inl (trap (vm' := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) ?_ ?_ (by rw [hpc, hop]; simp) ?_ ⟨rfl, rfl, rfl⟩)
        · unfold slotOut; rw [hpc, hop]; unfold emitX64Op; simp only [hv, Bool.true_or, ↓reduceIte]
        · unfold slotOut; rw [hpc, hop]; unfold emitX64Op; simp only [hv, Bool.true_or, ↓reduceIte]
        · rw [Arm64SliceSim.stepPackedIr_hot hcu (hpc ▸ hlt) C.cold (hpc ▸ hop)]
          simp only [stepOpView, hv, ↓reduceIte]
      · exact hands (.inr (by rw [hop]; exact ⟨Bool.eq_false_iff.mpr hv, trivial⟩))
    | syscall hash => exact hands (.inr (by rw [hop]; exact ⟨trivial, trivial⟩))
    | exit => exact hands (.inl hop)
    | callReg r => exact hands (.inr (by rw [hop]; exact ⟨trivial, trivial⟩))

#trjitt_verify_axioms body_run

end Sim

end Trjitt.Backend.X64ProgramSim
