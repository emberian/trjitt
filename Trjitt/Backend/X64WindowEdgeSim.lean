import Trjitt.Backend.X64GuardPlace
import Trjitt.Backend.X64ColdSliceGuest

/-!
# Window checks shared by two blocks

A block that ends in a conditional branch may hand its window checks to the block behind it. The host then has two ways into that
block: over its label, where it pays for the block and checks the windows, and from the block in front, which pays for it and jumps
behind the checks (`edge_moves`). `HeldMoves` is what the second way asks of the block. `guarded_tail` runs a guarded slice from
behind its checks, to the end of the slice or over such an edge.
-/

namespace Trjitt.Backend.X64ProgramSim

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
open Trjitt.Backend.X64OpSimMem (MemInv FramePos WinAt)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64OpSimWinGuard Trjitt.Backend.X64WinProbeSite
open Trjitt.Backend.X64ColdSlice Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64OpSimLatch

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

theorem guarded_local {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {pc : Nat} {op : IrOpView}
    (h : GuardedOp fast F xmm gs pc op) : Local op := by
  cases h with
  | alu h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | _ => exact ⟨by simp, by simp, by simp, by simp⟩

/-- **Over the operations of a slice** the guest keeps what the relation knows of it, and pays what they cost. -/
theorem Guest.slice (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {g : HostSide} {F s0 e : Nat} {xmm : X64Xmm.Plan}
    {gs : List WindowGuardPlan} (he : e ≤ ir.numSlots) (lands : Strides ir s0 e)
    (ops : ∀ q, Strides ir s0 q → q < e → GuardedOp fast F xmm gs q (ir.getSlot q)) {n : Nat} {st st' : PackedIrState}
    (h : GPath ir sys n st st') : ∀ p, st.vm.pc = p → Strides ir s0 p → p ≤ e → n = blockCuSum ir p e →
    st.coldMidBlock = false → (n : Int) ≤ st.vm.cu.toInt → Guest ir plan fast sys vm0 vmE st g →
    Guest ir plan fast sys vm0 vmE st' g ∧ st'.vm.cu.toInt = st.vm.cu.toInt - n := by
  induction h with
  | refl => exact fun _ _ _ _ _ _ _ G => ⟨G, by simp⟩
  | @step c n st st1 st2 t _ ih =>
    intro p hp hs hle hn hcold hfund G
    have hc : 1 ≤ c := by rcases t with ⟨-, rfl⟩ | ⟨_, -, h⟩ <;> omega
    have hlt : p < e := by
      refine Classical.byContradiction fun hge => ?_
      rw [blockCuSum_of_ge ir (Nat.le_of_not_lt hge)] at hn; omega
    subst hp
    have hop := ops _ hs hlt
    have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    obtain ⟨n1, n2, n3, n4⟩ := guarded_next hop X.cov.wf.noGaps hcu (by omega) hcold t
    have m1 := hop.meta.1
    have hs1 : Strides ir s0 (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) := by rw [← m1]; exact hs.snoc
    have hle1 : st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ≤ e := by
      rw [← m1]
      have := hs.tail lands hle
      cases this with
      | refl => omega
      | step h => exact h.le
    rw [blockCuSum_of_lt ir hlt] at hn
    have ec : opCuMax (ir.getSlot st.vm.pc) = (ir.getSlot st.vm.pc).maxCu := rfl
    have hcu1 : st1.vm.cu.toInt = st.vm.cu.toInt - c := by rw [n3]; exact int64_sub_nat_toInt_exact _ _ (by omega)
    obtain ⟨g1, g2⟩ := ih _ n1 hs1 hle1 (by rw [← m1]; omega) n4 (by omega)
      (G.step hcu (by omega) hcold (guarded_local hop) t)
    exact ⟨g1, by omega⟩

/-- What the host holds between the checks: the invariant under one layout of guest memory. -/
abbrev Inside (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (HL : HostLayout) (st : PackedIrState)
    (n k : Nat) (t : State) : Prop :=
  MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
    (ThunkAt ir plan a.codeBase)) (entryTop a) st t ∧ X64Boundary t st n ∧
  X64At arch.profile.feat a.codeBase (compileX64 ir plan).code k t

theorem image_eq (ir : PackedIrProg) (plan : MachPlan) :
    (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable).1 =
      (compileX64 ir plan).code := (compileX64_code ir plan).symm

/-! ## Behind the checks -/

/-- The window of guard `g` is in its register. -/
abbrev HasWin (HL : HostLayout) (st : PackedIrState) (s : State) (g : WindowGuardPlan) : Prop :=
  WinAt HL st s (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable

/-- A window serves a shorter one that starts where it does. -/
theorem WinPtr.short {HL : HostLayout} {m : GuestMem} {va n n' : Nat} {wr : Bool} {p : Addr} (h : X64OpSimMem.WinPtr HL m va n wr p)
    (hn : n' ≤ n) : X64OpSimMem.WinPtr HL m va n' wr p := by
  cases h with
  | flat rid lo hi hwr hp => exact .flat rid lo (by omega) hwr hp
  | ext i hi lo hb hwr hp => exact .ext i hi lo (by omega) hwr hp

/-- **At the private label of block `i`**, behind its checks, with its windows held and its debit paid, the guest's next steps are matched. -/
def HeldMoves (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (i : Nat) : Prop :=
  ∀ (vm0 vmE : VmState) (HL : HostLayout) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) (id : UInt32),
    i < plan.blocks.size → (hot ir (drvInp plan) i).2 = some id → ((drvInp plan).block i).slices.isEmpty = false →
    kindAt ir (drvInp plan) i ≠ .plain → (∀ g ∈ guardsOf (kindAt ir (drvInp plan) i), spills ir ((drvInp plan).block i).slices[0]! g = false) →
    Guest ir plan fast sys vm0 vmE st m.2 → st.vm.pc = ((drvInp plan).block i).startPc.toNat → st.coldMidBlock = false →
    (((drvInp plan).block i).blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt →
    Inside arch a ir plan vmE HL st ((drvInp plan).block i).blockMaxCu.toNat (finalAt ir plan id.toNat) m.1.1 →
    (∀ g ∈ guardsOf (kindAt ir (drvInp plan) i), HasWin HL st m.1.1 g) → Moves arch a ir plan fast H vm0 st m

/-! ## Over the edge -/

/-- What a block hands on: the next block's private label, cost and cold descriptor. -/
theorem route_parts {i : Nat} {sl : MachSlice} {body cu ooc : UInt32} (h : slRoute ir plan i sl = some (body, cu, ooc)) :
    i + 1 < (drvInp plan).headers.size ∧ (hot ir (drvInp plan) (i + 1)).2 = some body ∧
      cu = (drvInp plan).headers[i + 1]!.blockMaxCu ∧ ooc = (oocMap ir (drvInp plan))[i + 1]! := by
  unfold slRoute at h
  split at h
  · have hr : (hot ir (drvInp plan) (i + 1)).2 = (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1).map Prod.fst := rfl
    rw [hr, h]
    unfold routeAt at h
    split at h
    · rename_i hq
      cases h
      unfold routedAt at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact ⟨hq.1.2, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- **Over a shared edge.** The host is behind a slice that hands its windows on, in front of its own copy of the branch that ends the
    block. A taken branch goes to its label. Otherwise the host pays for the next block and is behind that block's checks, or at its
    cold descriptor. -/
theorem edge_moves (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hi : i < plan.blocks.size) (hh : HeldMoves arch a ir plan fast H (i + 1)) {sl : MachSlice} {gs : List WindowGuardPlan}
    (E : EdgeOk ir plan i sl gs) (hslot : ∀ g ∈ gs, g.winSlot = 0 ∨ g.winSlot = 1) {B : EmitState} {body cu ooc : UInt32}
    (hR : slRoute ir plan i sl = some (body, cu, ooc)) (wB : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) B) {S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) (blockS0 ir plan i) S1)
    (wA : Walk (fixedIds ir (drvInp plan)) (emitCoveredEdge ir (hotPlan (drvInp plan)) B sl.endPc.toNat (some (body, cu, ooc))) S1) (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.endPc.toNat)
    {vm0 vmE : VmState} {HL : HostLayout} {w0 w1 : Bool} {st : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (G : Guest ir plan fast sys vm0 vmE st m.2)
    (A : InGuard ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
      (ThunkAt ir plan a.codeBase)) (entryTop a) fast ir.cfg.stackFrameSize w0 w1 gs (compileX64 ir plan).code (offAt ir plan B) 1
      sl.endPc.toNat st m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have h := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨hk', hbody, rfl, hooc⟩ := route_parts hR
  have hk : i + 1 < plan.blocks.size := by rwa [ofPlan_headers_size] at hk'
  obtain ⟨kS, kE, kC⟩ := X.start_eq hk
  have hcu : (drvInp plan).headers[i + 1]!.blockMaxCu = ((drvInp plan).block (i + 1)).blockMaxCu := by
    rw [ofPlan_header plan (i + 1) hk, ofPlan_block plan (i + 1) hk]; rfl
  rw [hcu] at wA
  obtain ⟨-, c31, j, ⟨hj, hjd⟩, hoj⟩ := X.cost_pos hk
  rw [kC] at c31
  have hoo : ooc = oocId ir (drvInp plan) j := by
    unfold oocTgtAt at hoj
    split at hoj
    · cases hoj
    · rw [hooc, ← X.oocRaw hk]; exact Option.some.inj hoj
  have eimg := image_eq ir plan
  have I := X.image
  -- the emission
  let x := slotOut ir (hotPlan (drvInp plan)) 1 false false sl.endPc.toNat 0 B
  have wx : Walk (fixedIds ir (drvInp plan)) B x := inferInstance
  have eE : emitCoveredEdge ir (hotPlan (drvInp plan)) B sl.endPc.toNat (some (body, ((drvInp plan).block (i + 1)).blockMaxCu, ooc)) =
      x.withCb fun b => emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu
        (Int32.ofUInt32 ((drvInp plan).block (i + 1)).blockMaxCu)) .l ooc) body := rfl
  rw [eE] at wA
  let y := x.withCb fun b => emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 ((drvInp plan).block (i + 1)).blockMaxCu)) .l ooc
  have wxy : Walk (fixedIds ir (drvInp plan)) x y := inferInstance
  let z := y.withCb fun b => emitJmpRelaxFixup b body
  have wyz : Walk (fixedIds ir (drvInp plan)) y z := inferInstance
  have ez : (x.withCb fun b => emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu
        (Int32.ofUInt32 ((drvInp plan).block (i + 1)).blockMaxCu)) .l ooc) body) = z := rfl
  rw [ez] at wA
  have wzE := wyz.trans wA
  have wyE := wxy.trans wzE
  have h0x := wB.trans wx
  have h0y := h0x.trans wxy
  -- the branch
  have hlt : sl.endPc.toNat < ir.numSlots := by have := X.block_end hi; have := E.last; omega
  obtain ⟨off, hjc⟩ := E.jcc
  have hpc := A.pc
  have hfund := A.fund
  have hcu0 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  obtain ⟨cond, cmp, rho, tkn, hany, hrho⟩ := hjc.any st.vm
  have hs := jcc_emitX64Op arch a.codeBase (sys := sys) (ir := ir) (plan := hotPlan (drvInp plan)) (bmax := 1) (cuB := 0) (w0 := false)
    (w1 := false) (slow := false) (tk := B.toEmitTasks) (b := B.cb) (ptid := (mkFixedTargets ir.numSlots).pcTable) hany hcu0
    (by rw [hpc]; exact hlt) A.cold (by rw [hpc]) (srcOk_of A.mem hrho) (by decide) A.rel (P.good_at wB (wx.trans wyE)).wf I.wf P.buf
    (by rw [hpc]; exact P.ext_at h0x wyE) (P.target wB (wx.trans wyE) _) (by rw [hpc]; exact P.inside x h0x wyE) (by rw [eimg]; exact A.at_)
  obtain ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ := hs
  have hst := g1.symm.trans (hany.guest hcu0 (by rw [hpc]; exact hlt) A.cold (by rw [hpc]))
  have T : Took ir sys 1 st st' := .inl ⟨g1, rfl⟩
  have run1 := X64Arch.stepN_oracle_of_machine arch H m.2 g6
  have hloc : Local (ir.getSlot sl.endPc.toNat) := by
    generalize ir.getSlot sl.endPc.toNat = op at hjc
    cases hjc <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have G' : Guest ir plan fast sys vm0 vmE st' m.2 := G.step hcu0 (by rw [hpc]; exact hlt) A.cold (by rw [hpc]; exact hloc) T
  have hM' := memInv_quiet g9.quiet A.mem
  rw [eimg] at g8
  rw [hpc] at g2 g8
  have hT : B.toEmitTasks.targets = drvTargets ir (drvInp plan) := wB.targets.trans P.targets
  cases tkn with
  | true =>
    simp only [↓reduceIte] at g2 g7 g8
    rw [hT, jumpId_eq h rfl] at g8
    obtain ⟨eS, eEnd, -⟩ := X.start_eq hi
    have hBd := X.bounds hi
    rw [eS, eEnd] at hBd
    have hqE : sl.endPc.toNat < ((drvInp plan).block i).endPc.toNat := by have := E.last; omega
    have hb1 : (ir.getSlot sl.endPc.toNat).isBlockTerminator = true ∧ jumpTargetPc sl.endPc.toNat off ∈
        Reach.starts ir sl.endPc.toNat (ir.getSlot sl.endPc.toNat) ∧ jumpTargetPc sl.endPc.toNat off < ir.numSlots := by
      have hw := X.cov.wf.operands sl.endPc.toNat hlt
      generalize ir.getSlot sl.endPc.toNat = op at hjc hw ⊢
      cases hjc <;> exact ⟨rfl, List.mem_cons_self, by simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
    exact Moves.arrive X (m' := (mt, m.2)) T.goes run1 G' g2 (fun _ => g5)
      (.inr ⟨hb1.2.2, hBd.lands X.heads hd hqE hb1.1 hb1.2.1 hb1.2.2⟩) ⟨g7, g8, HL, hM'⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at g2 g7 g8
    refine Moves.before T.goes run1 ?_
    -- the debit of the next block
    have LO := compiled_ooc h (i := j) hj
    have extY := P.ext_at h0y wzE
    have eY : y.cb = emitJccRelaxFixup (emitAlu64ri32 x.cb .sub x64Cu (Int32.ofUInt32 ((drvInp plan).block (i + 1)).blockMaxCu)) .l ooc :=
      X64LayoutProofs.withCb_cb _ _
    rw [eY, hoo] at extY
    obtain ⟨m2, r2, b2, a2, f2⟩ := sim_header_emitted arch a.codeBase (ptid := (mkFixedTargets ir.numSlots).pcTable)
      ((drvInp plan).block (i + 1)).blockMaxCu c31 (P.good_at h0x wyE).wf I.wf extY P.buf LO.lt LO.valid (by rw [eimg]; exact LO.inside)
      (by rw [eimg]; exact h.image) g7 (by rw [eimg]; exact g8)
    have run2 := X64Arch.stepN_oracle_of_machine arch H m.2 r2
    have hM2 := memInv_quiet (st' := st') ⟨f2.1, rfl, rfl, rfl⟩ hM'
    have hstart : st'.vm.pc = ((drvInp plan).block (i + 1)).startPc.toNat := by rw [g2, E.next, ← E.last]
    have frame' : fast = true → FramePos ir.cfg.stackFrameSize st' := fun hq =>
      G'.framePos (off := offAt ir plan x) (n := 0) X ⟨g7, g8, HL, hM'⟩ (.inl hq)
    rw [eimg] at a2
    by_cases hu : st'.vm.cu.toInt < ((drvInp plan).block (i + 1)).blockMaxCu.toNat
    · rw [ite_eq_left hu] at a2
      rw [← kC] at hu b2
      obtain ⟨code, vm, hf, k3, t, run3, ho⟩ := hbroke (i + 1) hk vmE st' (m2, m.2)
        ⟨hk, by rw [kS]; exact hstart, g5, G'.valid, frame', j, hj, hjd, b2, a2, HL, hM2⟩ hu
      exact .inr ⟨code, vm, hf, 2 + k3, t, by omega, run2.trans run3, ho⟩
    · rw [ite_eq_right hu, ← hoo, ← eY] at a2
      -- the jump behind the checks
      have hid := (hot_ok ir (drvInp plan) (i + 1)).body body hbody (small_hot h hi')
      obtain ⟨q1, -, q3⟩ := compiled_dynIds h
      have hdy := (hot_to_fault ir plan (i := i + 1) hi').2
      obtain ⟨-, inB⟩ := q3 body.toNat hid.1 (Nat.lt_of_lt_of_le hid.2 hdy)
      have ltB : body.toNat < (compileX64CodeBuf ir plan).2.size := Nat.lt_of_lt_of_le hid.2 (Nat.le_trans hdy q1)
      have extZ := P.ext_at (h0y.trans wyz) wA
      rw [show z.cb = emitJmpRelaxFixup y.cb body from X64LayoutProofs.withCb_cb _ _] at extZ
      obtain ⟨m3, r3, v1, v2, v3, v4, -, -⟩ := Trjitt.Backend.X64ColdRepair.sim_jmpRelax (a := arch) (cfg := ir.cfg) (ptid := (mkFixedTargets ir.numSlots).pcTable)
        ⟨hM2, b2, by rw [eimg]; exact a2⟩ (P.good_at h0y wzE).wf I.wf P.buf extZ ltB (compiled_valid h _ ltB) (by rw [eimg]; exact inB)
      rw [eimg] at v3
      refine Moves.trans (m1 := (m3, m.2)) (run2.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r3))
        (hh vm0 vmE HL st' (m3, m.2) body hk hbody E.some E.kind E.light G' hstart g5 (by omega) ⟨v1, v2, v3⟩ fun g hg => ?_)
      obtain ⟨f, hf, e1, e2, e3, e4, e5⟩ := E.covers g hg
      have hW := (A.wins f hf).ptr
      have regs : st'.vm.regs = st.vm.regs := by cases hst; rfl
      have mem : st'.vm.mem = st.vm.mem := by cases hst; rfl
      have kr : mt.1.cpu.gpr.get (winHostReg f.winSlot) = m.1.1.cpu.gpr.get (winHostReg f.winSlot) := by
        rcases hslot f hf with e | e <;> rw [e]
        · exact g9.2.1 rfl
        · exact g9.2.2.1 rfl
      have kr2 : m2.1.cpu.gpr.get (winHostReg f.winSlot) = mt.1.cpu.gpr.get (winHostReg f.winSlot) :=
        f2.2 _ (by rcases hslot f hf with e | e <;> rw [e] <;> decide)
      have hW' := hW.keep (st' := st') (t := m3.1) (by rw [v4, kr2, kr]) (by simp only [VmState.getReg, regs])
        (by rw [mem]; exact extMemLayoutEq_refl _)
      rw [e1, e2, e3, e4] at hW'
      exact ⟨by have := hW'.1; omega, WinPtr.short hW'.2 e5⟩

/-! ## A slice from behind its checks -/

/-- **A guarded slice whose windows are held.** The host is behind the checks. It ends behind the slice with the guest behind the slice's
    operations, or it is over the edge to the next block. -/
theorem guarded_tail (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hi : i < plan.blocks.size) (hh : HeldMoves arch a ir plan fast H (i + 1)) {vm0 vmE : VmState}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {gs : List WindowGuardPlan}
    (h : GuardOk ir plan i fast sl gs) (hE : sl.endPc.toNat ≤ ((drvInp plan).block i).endPc.toNat)
    (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (emitSl ir plan i s sl) sl.endPc.toNat
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e) (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat)
    {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} {w0 w1 : Bool} (hgs : gs = g0 :: g1.toList)
    (hscan : ∀ g ∈ gs, ∀ q, Strides ir sl.startPc.toNat q → q < sl.endPc.toNat → scratches (ir.getSlot q) g = true → spillOf w0 w1 g = true)
    (hem : emitSl ir plan i s sl = ((edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt
        (replayOf ir plan i s sl g0 w0 w1)) (G : Guest ir plan fast sys vm0 vmE st m.2) (hpc : st.vm.pc = sl.startPc.toNat)
    (hcold : st.coldMidBlock = false)
    (hfund : ((((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat : Nat) : Int) ≤ st.vm.cu.toInt) {HL : HostLayout}
    (hin : Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
      (offAt ir plan (secondOut (fpEnd (armed s) g0 (spillOf w0 w1 g0)) g1 w0 w1 s.allocTarget.2)) m.1.1)
    (hH : ∀ g ∈ gs, Holds HL w0 w1 g st m.1.1) :
    (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan (edgeOut ir plan i s sl g0 g1 w0 w1)) (((drvInp plan).block i).blockMaxCu.toNat -
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) sl.endPc.toNat st' m'.1.1) ∨
    Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨-, -, -, -, -, -, hb⟩ := X.layout hi
  have hend := X.block_end hi
  have hcle := hr.cu_le
  obtain ⟨sp0, sp1⟩ := h.span g0 (by rw [hgs]; exact List.mem_cons_self)
  have wsT := walk_emitSl ir plan i hw0 sl
  have A := after_of_rest hr (hw0.trans wsT) ht
  have P := placed_block hF X.starts hi'
  have GS := P.good_at hw0 (wsT.trans A.walk)
  have gT := A.walk.cb
  have zT := A.tidy.size
  rw [hem] at gT zT
  rw [pushColdDeopt_cb, markTargetHere_cb] at gT
  have I := X.image
  have eimg := image_eq ir plan
  -- the emission from the checks on
  let q := secondOut (fpEnd (armed s) g0 (spillOf w0 w1 g0)) g1 w0 w1 s.allocTarget.2
  let r := bodyMark q (slBody ir plan i sl)
  have wq : Walk (fixedIds ir (drvInp plan)) s q := inferInstance
  have wr : Walk (fixedIds ir (drvInp plan)) q r := walk_bodyMark (hw0.trans wq) sl
  have eB : bodyOut ir plan i s sl g0 g1 w0 w1 = emitX64SliceBody ir (hotPlan (drvInp plan)) r sl.startPc.toNat sl.endPc.toNat
      ((drvInp plan).block i).blockMaxCu.toNat sl.cuConsumedBefore.toNat w0 w1 false (drvXmm ir (drvInp plan)) := by
    unfold bodyOut; rw [probesOut_eq sp0 sp1]
  have wB : Walk (fixedIds ir (drvInp plan)) r (bodyOut ir plan i s sl g0 g1 w0 w1) := by rw [eB]; infer_instance
  have wO : Walk (fixedIds ir (drvInp plan)) (bodyOut ir plan i s sl g0 g1 w0 w1) (edgeOut ir plan i s sl g0 g1 w0 w1) := by
    unfold edgeOut; infer_instance
  have w0r := (hw0.trans wq).trans wr
  have wsO := ((wq.trans wr).trans wB).trans wO
  have hSh : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot hF hi'
  have zO : (edgeOut ir plan i s sl g0 g1 w0 w1).targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have := mark_size (edgeOut ir plan i s sl g0 g1 w0 w1) s.allocTarget.1.allocTarget.2
    rcases hq : (edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    rw [hq] at this zT
    rw [← this]; exact zT
  have hSO : Small (edgeOut ir plan i s sl g0 g1 w0 w1) := ⟨Nat.lt_of_le_of_lt zO hSh.1, Nat.lt_of_le_of_lt gT.le hSh.2⟩
  have P' : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) (blockS0 ir plan i)
      (edgeOut ir plan i s sl g0 g1 w0 w1) :=
    ⟨P.good, P.targets, hSO, ext_compiled hF (wsO.good hSO GS).wf (gT.trans (grew_hot hF hi')), Nat.le_trans zO P.ids, P.buf, P.jump,
      fun x x0 x1 => inside_before hF (x0.good (x1.small hSO) P.good).wf
        (((x1.cb.trans gT).trans (hot_to_fault ir plan (i := i + 1) hi').1).trans (fault_to_ooc hF))⟩
  -- the operations
  let env : SliceEnv := ⟨hotPlan (drvInp plan), sl.endPc.toNat, ((drvInp plan).block i).blockMaxCu.toNat, w0, w1, false, drvXmm ir (drvInp plan)⟩
  let frag : Frag := fun _ env q op => GuardedOp fast ir.cfg.stackFrameSize env.xmm gs q op
  obtain ⟨len, hrun, -⟩ := run_of_covered (G := frag) (env := env) (by show sl.endPc.toNat ≤ _; omega)
    (fun _ _ h => ⟨h.meta.1, h.meta.2.1⟩) _ sl.startPc.toNat sl.cuConsumedBefore.toNat (Nat.le_refl _) h.lands h.ops
  have hsl := slots_of_run (G := frag) (env := env) (fun s pc cu hlt h => sliceOp_guarded s hlt rfl h) hrun (Nat.le_refl _)
    (sl.endPc.toNat - sl.startPc.toNat + 1) r (Nat.lt_succ_self _)
  have eg : goE ir env sl.startPc.toNat sl.cuConsumedBefore.toNat (sl.endPc.toNat - sl.startPc.toNat + 1) r.toEmitTasks r.cb =
      bodyOut ir plan i s sl g0 g1 w0 w1 := by rw [eB, emitX64SliceBody_eq]
  rw [eg] at hsl
  obtain ⟨hI, hR, hA⟩ := hin
  have eqr : offAt ir plan q = offAt ir plan r := by unfold offAt; rw [bodyMark_cb]
  have hA' : X64At arch.profile.feat a.codeBase (compileX64 ir plan).code (offAt ir plan r) m.1.1 := by rw [← eqr]; exact hA
  have hframe : fast = true → FramePos ir.cfg.stackFrameSize st := fun hq => G.framePos X (off := offAt ir plan q) ⟨hR, hA, HL, hI⟩ (.inl hq)
  have body : ∀ {ks : List WindowGuardPlan}, (∀ g ∈ ks, g ∈ gs) →
      (∀ x, Strides ir sl.startPc.toNat x → x < sl.endPc.toNat → ∀ g ∈ ks, (ir.getSlot x).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
      ∃ (c k : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState), Goes ir sys c st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
        Guest ir plan fast sys vm0 vmE st' m.2 ∧ InGuard ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg)
          (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) fast ir.cfg.stackFrameSize w0 w1 ks (compileX64 ir plan).code
          (offAt ir plan (bodyOut ir plan i s sl g0 g1 w0 w1)) (((drvInp plan).block i).blockMaxCu.toNat -
            (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat)) sl.endPc.toNat st' mt.1 := fun {ks} k1 k2 => by
    obtain ⟨c, n', st1, st', mt', k', t1, t2, t5, t3, t4⟩ := guarded_run (sys := sys) (HL := HL) (a := arch) (env := oracleEnv a) P'
      (X.ctx vmE hb) I.wf I.len h.slot hsl rfl hcle k1 w0r wO (fun x hx hlt g hg => hscan g hg x hx hlt)
      (fun x hx hlt g hg => h.bases g hg x hx hlt) k2 st m.1
      ⟨hpc, hcold, G.valid, hfund, hR, by rw [eimg]; exact hA', hI, hframe, hH⟩ h.lt
    rw [eimg] at t4
    have t5 : n' + c + sl.cuConsumedBefore.toNat = sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat := t5
    have path : GPath ir sys (blockCuSum ir sl.startPc.toNat sl.endPc.toNat) st st' := by
      rw [show blockCuSum ir sl.startPc.toNat sl.endPc.toNat = n' + c by omega]; exact .step t1 t2
    exact ⟨c, k', st', mt', ⟨st1, n', t1, t2⟩, X64Arch.stepN_oracle_of_machine arch H m.2 t3,
      (Guest.slice X (by omega) h.lands h.ops path _ hpc (.refl _) (Nat.le_of_lt h.lt) rfl hcold (by omega) G).1, t4⟩
  cases hR' : slRoute ir plan i sl with
  | none =>
    obtain ⟨c, k, st', mt, t1, t2, G', t4⟩ := body (ks := []) (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    have eO : edgeOut ir plan i s sl g0 g1 w0 w1 = bodyOut ir plan i s sl g0 g1 w0 w1 := by unfold edgeOut; rw [hR']; rfl
    rw [eO]
    exact .inl ⟨c, st', k, (mt, m.2), t1, t2, G', t4.pc, t4.cold, t4.fund, t4.rel, t4.at_, ⟨HL, t4.mem⟩, t4.frame⟩
  | some rt =>
    obtain ⟨body', cu, ooc⟩ := rt
    have E := h.edge (by rw [hR']; simp)
    obtain ⟨c, k, st', mt, t1, t2, G', t4⟩ := body (ks := gs) (fun _ h => h) (fun x hx hlt g hg => E.keeps g hg x hx hlt)
    rw [show ((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) = 1 by
      have := E.cost; omega] at t4
    have wA : Walk (fixedIds ir (drvInp plan)) (emitCoveredEdge ir (hotPlan (drvInp plan)) (bodyOut ir plan i s sl g0 g1 w0 w1)
        sl.endPc.toNat (some (body', cu, ooc))) (edgeOut ir plan i s sl g0 g1 w0 w1) := by unfold edgeOut; rw [hR']; exact .refl _ _
    exact .inr (Moves.before t1 t2 (edge_moves X hbroke hi hh E h.slot hR' (w0r.trans wB) P' wA (hd.trans h.lands) G' t4))

/-! ## In at the private label -/

/-- **The private label of a block lands behind the checks of its first slice.** -/
theorem body_lands (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size) {id : UInt32}
    (hb : (hot ir (drvInp plan) i).2 = some id) {ooc : UInt32} {sl : MachSlice} (hsl : sl.startPc = ((drvInp plan).block i).startPc)
    {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat} {e : EmitState}
    (hr : Chain ir plan i fast Q (emitSl ir plan i (blockDebit ir plan i ooc) sl) pc cu e pcE cuE)
    (hpc : ((drvInp plan).block i).startPc.toNat < pc) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e)
    {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} {w0 w1 : Bool} (h0 : 0 < g0.span.toNat) (h1 : g0.span.toNat < 2 ^ 31)
    (hem : emitSl ir plan i (blockDebit ir plan i ooc) sl = ((edgeOut ir plan i (blockDebit ir plan i ooc) sl g0 g1 w0 w1).markTargetHere
      (blockDebit ir plan i ooc).allocTarget.1.allocTarget.2).pushColdDeopt (replayOf ir plan i (blockDebit ir plan i ooc) sl g0 w0 w1)) :
    finalAt ir plan id.toNat = offAt ir plan (secondOut (fpEnd (armed (blockDebit ir plan i ooc)) g0 (spillOf w0 w1 g0)) g1 w0 w1
      (blockDebit ir plan i ooc).allocTarget.2) := by
  have hSb : slBody ir plan i sl = some id := by unfold slBody; rw [hsl, beq_self_eq_true, ite_eq_left rfl]; exact hb
  have wD : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (blockDebit ir plan i ooc) := inferInstance
  have wT := walk_emitSl ir plan i wD sl
  have A := after_of_rest hr (wD.trans wT) ht
  have hSh : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have P := placed_block h hs hi
  have GD := P.good_at wD (wT.trans A.walk)
  have hid := (hot_ok ir (drvInp plan) i).body id hb (small_hot h (Nat.le_of_lt hi))
  have wL : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (labelSt ir (drvInp plan) i) :=
    (walk_blockIn ir _ _ i _).trans (walk_blockHead _ _)
  have zD : (hot ir (drvInp plan) i).1.targetOffs.size ≤ (blockDebit ir plan i ooc).targetOffs.size := by
    have := wD.size; rw [mark_size] at this; exact Nat.le_trans wL.size this
  -- nothing waits for the label
  have tE : Tidy (hot ir (drvInp plan) i).1 (emitSl ir plan i (blockDebit ir plan i ooc) sl) := by
    have t1 : Tidy (hot ir (drvInp plan) i).1 (est ir (drvInp plan) i) := by
      unfold est blockIn; split
      · exact tidy_alloc _
      · exact .refl _
    have t2 : Tidy (est ir (drvInp plan) i) (doorSt ir (drvInp plan) i) := tidy_open _ _ _
    refine (t1.trans t2).trans ((inferInstance : Tidy _ (blockDebit ir plan i ooc)).trans ?_)
    rw [emitSl_eq]; exact tidy_slice ..
  have free : ¬ Pending (emitSl ir plan i (blockDebit ir plan i ooc) sl) id.toNat := fun hp => by
    cases i with
    | zero => cases hb
    | succ k =>
      have hk : k < (drvInp plan).headers.size := by omega
      obtain ⟨e1, e2⟩ := route_id h hk hb
      have t0 : Tidy (est ir (drvInp plan) k) (hot ir (drvInp plan) (k + 1)).1 := tidy_block (i := k) ..
      have Gk := good_hot h (Nat.le_of_lt hk)
      have t := t0.trans tE
      rcases t.pend (Nat.lt_of_le_of_lt A.tidy.size hSh.1) (by rw [e2, (allocTarget_facts _).2.1]; exact Gk.skip) _ hp with hp | hp
      · rw [e2] at hp
        have := pending_lt Gk ((pending_alloc _ _).mp hp); omega
      · rw [e2, alloc_size] at hp; omega
  generalize hD : blockDebit ir plan i ooc = s at *
  -- the state the label is bound in
  generalize hq : secondOut (fpEnd (armed s) g0 (spillOf w0 w1 g0)) g1 w0 w1 s.allocTarget.2 = q at *
  have wq : Walk (fixedIds ir (drvInp plan)) s q := by rw [← hq]; infer_instance
  have tq : Tidy (armed s).allocTarget.1.allocTarget.1 q := by rw [← hq]; infer_instance
  have eB : edgeOut ir plan i s sl g0 g1 w0 w1 = emitCoveredEdge ir (hotPlan (drvInp plan)) (emitX64SliceBody ir (hotPlan (drvInp plan))
      (q.markTargetHere id) sl.startPc.toNat sl.endPc.toNat ((drvInp plan).block i).blockMaxCu.toNat sl.cuConsumedBefore.toNat w0 w1 false
      (drvXmm ir (drvInp plan))) sl.endPc.toNat (slRoute ir plan i sl) := by
    unfold edgeOut bodyOut; rw [probesOut_eq h0 h1, hq, hSb]; rfl
  have gE : Grew q.cb (emitSl ir plan i s sl).cb := by
    rw [hem, pushColdDeopt_cb, markTargetHere_cb, eB]
    have : Grew q.cb (q.markTargetHere id).cb := by rw [markTargetHere_cb]; exact .refl _
    haveI := this
    exact this.trans (inferInstance : Walk 0 (q.markTargetHere id) (emitCoveredEdge ir (hotPlan (drvInp plan)) (emitX64SliceBody ir
      (hotPlan (drvInp plan)) (q.markTargetHere id) _ _ _ _ _ _ _ _) _ _)).cb
  have zE : q.targetOffs.size ≤ (emitSl ir plan i s sl).targetOffs.size := by
    have t : Tidy q ((edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2) := by rw [eB]; infer_instance
    refine Nat.le_trans t.size ?_
    rw [hem]
    rcases (edgeOut ir plan i s sl g0 g1 w0 w1).markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact Nat.le_refl _
  have zq := tq.size
  simp only [alloc_size] at zq
  have zH := Nat.lt_of_le_of_lt A.tidy.size hSh.1
  have rj : s.allocTarget.1.allocTarget.2.toNat = s.targetOffs.size + 1 := by
    rw [(allocTarget_facts _).2.2.1, (allocTarget_facts s).2.1, GD.skip, alloc_id (by rw [alloc_size]; omega), alloc_size]
  have hSq : Small q := ⟨by omega, Nat.lt_of_le_of_lt (gE.trans A.walk.cb).le hSh.2⟩
  have Gq := wq.good hSq GD
  exact (label_lands' h hs hi (x := q) (id := id) (L := [s.allocTarget.1.allocTarget.2.toNat]) (M := []) hid.1 (fun r hr' => by
      have := (route_id h hi hr').1; have := hid.2; omega) (by have := wq.size; have := hid.2; omega) Gq.skip Gq.wf
    (by rw [List.mem_singleton, rj]; have := hid.2; omega) List.not_mem_nil (by
      haveI : ∀ t, Binds [s.allocTarget.1.allocTarget.2.toNat] (q.markTargetHere id) t s.allocTarget.1.allocTarget.2 :=
        fun _ => ⟨fun _ _ => .inl (List.mem_singleton_self _)⟩
      rw [hem, eB]; infer_instance) gE free (leaves_behind hr ht hpc) A.tidy A.walk).2.1

#trjitt_verify_axioms edge_moves
#trjitt_verify_axioms guarded_tail
#trjitt_verify_axioms body_lands

end Trjitt.Backend.X64ProgramSim
