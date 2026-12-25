import Trjitt.Backend.X64GuardStages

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

/-! ## The guest over a slice -/

theorem guarded_local {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {pc : Nat} {op : IrOpView}
    (h : GuardedOp ir fast F xmm gs pc op) : Local op := by
  cases h with
  | alu h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | fusedOp h | fork h | quot h => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | _ => exact ⟨by simp, by simp, by simp, by simp⟩

theorem trap_local {op : IrOpView} (h : TrapOp op) : Local op := by
  cases h with
  | div h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | load => exact ⟨by simp, by simp, by simp, by simp⟩

/-- **Over the operations of a slice** the guest keeps what the relation knows of it. -/
theorem Guest.slice (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {g : HostSide} {F s0 e : Nat}
    {gs : List WindowGuardPlan} (he : e ≤ ir.numSlots) (ops : ∀ q, Strides ir s0 q → q < e → ∃ xm, Behind ir fast F xm gs q (ir.getSlot q))
    {st st' : PackedIrState} (h : Within ir sys e st st') : Strides ir s0 st.vm.pc → st.coldMidBlock = false → RegsWf st.vm →
    Guest ir plan fast sys vm0 vmE st g →
    Guest ir plan fast sys vm0 vmE st' g ∧ (∀ F', FramePos F' st → FramePos F' st') ∧
      ∀ blkStart, Strides ir blkStart s0 → X64MemCall.ValsHold ir blkStart st.vm.pc st.vm →
        X64MemCall.ValsHold ir blkStart st'.vm.pc st'.vm := by
  induction h with
  | stop => exact fun _ _ _ G => ⟨G, fun _ h => h, fun _ _ h => h⟩
  | @step c st st1 st2 hlt t _ ih =>
    intro hs hcold hreg G
    obtain ⟨xm, hop⟩ := ops _ hs hlt
    have hcu := took_funded t
    obtain ⟨n1, n4⟩ := behind_next hop X.cov.wf.noGaps hcu (by omega) hcold t
    have hs1 : Strides ir s0 st1.vm.pc := by rw [n1, ← (behind_meta hop).1]; exact hs.snoc
    have hreg1 : RegsWf st1.vm := by
      have hs0 := Arm64SliceSim.stepPackedIr_hot (ir := ir) (sys := sys) hcu (by omega) hcold rfl
      have hst := stepOpView_preserves_regsWf ir sys X.sysWf.pcWf (ir.getSlot st.vm.pc) (st := { st with coldMidBlock := false }) (st' := st1) false hreg
      rcases t with ⟨t, -⟩ | ⟨_, t, -⟩
      · rw [hs0] at t; exact hst.1 t
      · rw [hs0] at t; exact hst.2 _ _ t
    have hfr : ∀ F', FramePos F' st → FramePos F' st1 := fun F' hP => by
      obtain ⟨e1, e2, e3⟩ := X64OpSimMem.extLayout_flat (behind_spares hop X.cov.wf.noGaps G.valid hcu (by omega) hcold t).1 .stack
      have h10 := stepPackedIr_r10 (sys := sys) X.cov.wf.operands hcold (behind_r10 hop) (cont_of_took t)
      exact ⟨by rw [show st1.vm.mem.stack.writable = _ from e3]; exact hP.writable, by rw [h10]; exact hP.lo,
        by rw [h10, show st1.vm.mem.stack.data.size = _ from e2]; exact hP.hi⟩
    obtain ⟨g1, g3, g4⟩ := ih hs1 n4 hreg1 (G.step hcu (by omega) hcold (hop.elim guarded_local trap_local) t)
    exact ⟨g1, fun F' hP => g3 F' (hfr F' hP), fun blkStart hblk hV =>
      g4 blkStart hblk (X64MemCall.valsHold_step (hblk.trans hs) hcold hreg hV t (by rw [n1, ← (behind_meta hop).1]))⟩

/-- Over a slice that is not empty the guest takes a step. -/
theorem _root_.Trjitt.Backend.X64BlockRun.Within.goes {e : Nat} {st st' : PackedIrState} (h : Within ir sys e st st') (hlt : st.vm.pc < e) : ∃ c, Goes ir sys c st st' := by
  cases h with
  | stop h => omega
  | step _ t r => obtain ⟨n, p⟩ := r.path; exact ⟨_, _, n, t, p⟩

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
    {vm0 vmE : VmState} {HL : HostLayout} {w0 w1 : Bool} {cs : List Cert} {st : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (G : Guest ir plan fast sys vm0 vmE st m.2)
    (A : InGuard ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
      (ThunkAt ir plan a.codeBase)) (entryTop a) fast ir.cfg.stackFrameSize w0 w1 gs cs (compileX64 ir plan).code (offAt ir plan B) 1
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
      G'.framePos (off := offAt ir plan x) (n := 0) X ⟨g7, g8, HL, hM'⟩ hq
    rw [eimg] at a2
    by_cases hu : st'.vm.cu.toInt < ((drvInp plan).block (i + 1)).blockMaxCu.toNat
    · rw [ite_eq_left hu] at a2
      rw [← kC] at hu b2
      exact hbroke (i + 1) hk vm0 vmE st' (mt, m.2) (m2, m.2) 2 (by decide) run2 G'
        ⟨hk, by rw [kS]; exact hstart, g5, G'.valid, G'.cacheless, frame', j, hj, hjd, b2, a2, HL, hM2⟩ hu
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

/-- A slice another block jumps into, or that hands its checks on, is served by its guards to its end. -/
theorem stop_shared {sl : MachSlice} {g1 : Option WindowGuardPlan} (h : slRoute ir plan i sl ≠ none ∨ slBody ir plan i sl ≠ none) :
    headOnly ir plan i sl = false ∧ guardStop ir plan i g1 sl = sl.endPc.toNat := by
  have e : headOnly ir plan i sl = false := by
    unfold headOnly
    rcases h with h | h
    · rw [Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h)]; simp only [Bool.false_and]
    · rw [Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h)]; simp only [Bool.and_false, Bool.false_and]
  refine ⟨e, ?_⟩
  unfold guardStop; rw [e, Bool.and_false]; rfl

/-- Which windows such a slice copies does not depend on the shape of the slice. -/
theorem spill_shared {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} (h : GuardOk ir plan i fast sl g0 g1)
    (hb : slRoute ir plan i sl ≠ none ∨ slBody ir plan i sl ≠ none) : ∀ g ∈ guardPair g0 g1,
    spillOf (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g = spills ir sl g := by
  intro g hg
  obtain ⟨e1, e2⟩ := stop_shared (g1 := g1) hb
  have hs0 := h.slot g0 List.mem_cons_self
  unfold spillsOf
  rw [e1, e2]
  cases g1 with
  | none =>
    obtain rfl : g = g0 := by simpa [guardPair] using hg
    unfold spillPair spills
    simp only [Bool.not_false, Bool.true_and]
    rcases hs0 with e | e <;> simp [spillOf, e]
  | some g' =>
    have hd := h.differ g' rfl
    have hs1 := h.slot g' (List.mem_cons_of_mem _ List.mem_cons_self)
    unfold spillPair spills
    dsimp only
    rcases List.mem_cons.mp hg with rfl | hg
    · rcases hs0 with e | e <;> rcases hs1 with e' | e' <;> (try exact absurd (e.trans e'.symm) hd) <;> simp [spillOf, e, e']
    · obtain rfl : g = g' := by simpa using hg
      rcases hs0 with e | e <;> rcases hs1 with e' | e' <;> (try exact absurd (e.trans e'.symm) hd) <;> simp [spillOf, e, e']

/-- **What a guarded slice emits in front of its rejoin label lies in the final buffer**, from the start of the block on. -/
theorem placed_edge (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {s : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan}
    {g1 : Option WindowGuardPlan} (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (A : After ir plan i (guardOut ir plan i s sl g0 g1)) :
    Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) (blockS0 ir plan i) (edgePart ir plan i s sl g0 g1) := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have wsT := walk_guardOut hw0 sl g0 g1
  have P := placed_block hF X.starts hi'
  have GS := P.good_at hw0 (wsT.trans A.walk)
  have gT := A.walk.cb
  have zT := A.tidy.size
  unfold guardOut at gT zT
  rw [pushColdDeopt_cb, markTargetHere_cb] at gT
  have wsO : Walk (fixedIds ir (drvInp plan)) s (edgePart ir plan i s sl g0 g1) :=
    ((inferInstance : Walk _ s (guardsPart ir plan i s sl g0 g1)).trans (walk_bodyPart hw0 sl g0 g1)).trans (walk_edgePart s sl g0 g1)
  have hSh : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot hF hi'
  have zO : (edgePart ir plan i s sl g0 g1).targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have := mark_size (edgePart ir plan i s sl g0 g1) s.allocTarget.1.allocTarget.2
    rcases hq : (edgePart ir plan i s sl g0 g1).markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    rw [hq] at this zT
    rw [← this]; exact zT
  have hSO : Small (edgePart ir plan i s sl g0 g1) := ⟨Nat.lt_of_le_of_lt zO hSh.1, Nat.lt_of_le_of_lt gT.le hSh.2⟩
  exact ⟨P.good, P.targets, hSO, ext_compiled hF (wsO.good hSO GS).wf (gT.trans (grew_hot hF hi')), Nat.le_trans zO P.ids, P.buf, P.jump,
    fun x x0 x1 => inside_before hF (x0.good (x1.small hSO) P.good).wf
      (((x1.cb.trans gT).trans (hot_to_fault ir plan (i := i + 1) hi').1).trans (fault_to_ooc hF))⟩

/-- The rejoin label and the queued replay add no stub. -/
theorem tasks_edgePart {s : EmitState} {i : Nat} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} :
    TasksLe (edgePart ir plan i s sl g0 g1) (guardOut ir plan i s sl g0 g1) := by
  unfold guardOut
  generalize edgePart ir plan i s sl g0 g1 = r
  have mark : ∀ id, TasksLe r (r.markTargetHere id) := fun id => by
    obtain ⟨-, e1, e2, e3, e4, e5⟩ := mark_tasks r id
    exact .of_eq e1 e4 e2 e3 e5
  refine (mark s.allocTarget.1.allocTarget.2).trans ?_
  generalize r.markTargetHere s.allocTarget.1.allocTarget.2 = t
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  exact .of_eq rfl rfl rfl rfl

/-- **A guarded slice whose windows are held.** The host is behind the checks and the copies of their pointers. It ends behind the slots
    the guards serve with the guest behind their operations, or it is over the edge to the next block. -/
theorem guarded_tail (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hi : i < plan.blocks.size) (hh : HeldMoves arch a ir plan fast H (i + 1)) {vm0 vmE : VmState}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (h : GuardOk ir plan i fast sl g0 g1) (hE : guardStop ir plan i g1 sl ≤ ((drvInp plan).block i).endPc.toNat)
    (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (guardOut ir plan i s sl g0 g1) (guardStop ir plan i g1 sl)
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e) (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hpc : st.vm.pc = sl.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hfund : ((((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat : Nat) : Int) ≤ st.vm.cu.toInt) {HL : HostLayout}
    (hin : Inside arch a ir plan vmE HL st (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat)
      (offAt ir plan (guardsPart ir plan i s sl g0 g1)) m.1.1)
    (hH : ∀ g ∈ guardPair g0 g1, Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g st m.1.1)
    (hC : AllHold ir.cfg HL (innerCerts ir plan sl (guardPair g0 g1) sl.startPc.toNat) st m.1.1) :
    (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (m' : X64Arch.MachineState × HostSide), Goes ir sys c st st' ∧
      StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
      Cur arch a ir plan fast vmE (offAt ir plan (edgePart ir plan i s sl g0 g1)) (((drvInp plan).block i).blockMaxCu.toNat -
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl))) (guardStop ir plan i g1 sl) st' m'.1.1 ∧
      Certified arch a ir plan vmE st' m'.1.1 ∧
      (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat st.vm →
        X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat (guardStop ir plan i g1 sl) st'.vm)) ∨
    Moves arch a ir plan fast H vm0 st m := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hb := X.debit_lt hi
  have hend := X.block_end hi
  have hcle := hr.cu_le
  have wsT := walk_guardOut hw0 sl g0 g1
  have A := after_of_rest hr (hw0.trans wsT) ht
  have I := X.image
  have eimg := image_eq ir plan
  -- the emission from the checks on
  let r := bodyMark (guardsPart ir plan i s sl g0 g1) (slBody ir plan i sl)
  have wq : Walk (fixedIds ir (drvInp plan)) s (guardsPart ir plan i s sl g0 g1) := inferInstance
  have wr : Walk (fixedIds ir (drvInp plan)) (guardsPart ir plan i s sl g0 g1) r := walk_bodyMark (hw0.trans wq) sl
  have wB : Walk (fixedIds ir (drvInp plan)) r (bodyPart ir plan i s sl g0 g1) := by unfold bodyPart; infer_instance
  have wO : Walk (fixedIds ir (drvInp plan)) (bodyPart ir plan i s sl g0 g1) (edgePart ir plan i s sl g0 g1) := walk_edgePart s sl g0 g1
  have w0r := (hw0.trans wq).trans wr
  have P' := placed_edge X hi hw0 A
  -- the operations
  have hbd := body_of_go (plan := hotPlan (drvInp plan)) (bmax := ((drvInp plan).block i).blockMaxCu.toNat) (w0 := (spillsOf ir plan i sl g0 g1).1)
    (w1 := (spillsOf ir plan i sl g0 g1).2) (K := innerCerts ir plan sl (guardPair g0 g1)) (show guardStop ir plan i g1 sl ≤ ir.numSlots by omega)
    (guardStop ir plan i g1 sl - sl.startPc.toNat + 1) sl.startPc.toNat sl.cuConsumedBefore.toNat r (Nat.lt_succ_self _) h.lands h.ops
  have eB : goE ir ⟨hotPlan (drvInp plan), guardStop ir plan i g1 sl, ((drvInp plan).block i).blockMaxCu.toNat, (spillsOf ir plan i sl g0 g1).1,
      (spillsOf ir plan i sl g0 g1).2, false, drvXmm ir (drvInp plan), none⟩ sl.startPc.toNat sl.cuConsumedBefore.toNat
      (guardStop ir plan i g1 sl - sl.startPc.toNat + 1) r.toEmitTasks r.cb = bodyPart ir plan i s sl g0 g1 := by
    unfold bodyPart; rw [emitX64SliceBody_eq]
  rw [eB] at hbd
  obtain ⟨hI, hR, hA⟩ := hin
  have hframe : fast = true → FramePos ir.cfg.stackFrameSize st := fun hq => G.framePos X ⟨hR, hA, HL, hI⟩ hq
  have hA' : X64At arch.profile.feat a.codeBase (compileX64 ir plan).code (offAt ir plan r) m.1.1 := by
    have : offAt ir plan r = offAt ir plan (guardsPart ir plan i s sl g0 g1) := by unfold offAt; rw [bodyMark_cb]
    rw [this]; exact hA
  have body : ∀ {ks : List WindowGuardPlan}, (∀ g ∈ ks, g ∈ guardPair g0 g1) →
      (∀ x, Strides ir sl.startPc.toNat x → x < guardStop ir plan i g1 sl → ∀ g ∈ ks, (ir.getSlot x).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
      (∃ (c k : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState), Goes ir sys c st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
        Guest ir plan fast sys vm0 vmE st' m.2 ∧
        (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat st.vm →
          X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat (guardStop ir plan i g1 sl) st'.vm) ∧
        InGuard ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg)
          (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) fast ir.cfg.stackFrameSize (spillsOf ir plan i sl g0 g1).1
          (spillsOf ir plan i sl g0 g1).2 ks (certsAt ir plan (guardStop ir plan i g1 sl)) (compileX64 ir plan).code
          (offAt ir plan (bodyPart ir plan i s sl g0 g1)) (((drvInp plan).block i).blockMaxCu.toNat -
            (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl))) (guardStop ir plan i g1 sl) st' mt.1) ∨ Moves arch a ir plan fast H vm0 st m :=
      fun {ks} k1 k2 => by
    rcases body_run (sys := sys) (HL := HL) (a := arch) (env := oracleEnv a) (H := H) (g := m.2) P'
      (X.ctx vmE hb) I h.slot hbd hcle k1 w0r wO (fun x hx hlt g hg => guard_scratch h g hg x hx hlt)
      (fun x hx hlt g hg => h.bases g hg x hx hlt) k2 h.passes st m.1 G.cacheless
      ⟨hpc, hcold, G.valid, hfund, hR, by rw [eimg]; exact hA', hI, hframe, hH, hC⟩ h.lt with ⟨st', mt', k', t1, t3, t4⟩ | hs
    case inr =>
      -- the guest halts on the way
      obtain ⟨n, k, n', off', st1, mt, p, r, s1, s2, s3, s4, s5, s6⟩ := hs
      obtain ⟨code, vm', mu, k2, r1, r2, r3⟩ := runHalt_haltRel hF X.abi X.room X.img ((tasks_edgePart.trans A.walk.tasks).trans (hot_tasks_exit ir _ hi')) s6
      have hloc := trap_local s2
      have M : Moves arch a ir plan fast H vm0 st1 (mt, m.2) :=
        halts_of_run X r1 (fun e => absurd e (stepPackedIr_slot_not_ok s1 hloc.2.2.2 hloc.2.1 r1)) ⟨s3, by rw [eimg] at s4; exact s4, HL, s5⟩ r2 r3
      exact .inr (Moves.path p r M)
    left
    rw [eimg] at t4
    rw [show innerCerts ir plan sl (guardPair g0 g1) (guardStop ir plan i g1 sl) = certsAt ir plan (guardStop ir plan i g1 sl) from
      ite_eq_right (by have := h.lt; omega)] at t4
    obtain ⟨c, go⟩ := t1.goes (by rw [hpc]; exact h.lt)
    have hSl := Guest.slice X (by omega) (fun q h1 h2 => slice_plain (h.ops q h1 h2)) t1 (by rw [hpc]; exact .refl _) hcold hR.1.2.1 G
    exact ⟨c, k', st', mt', go, t3, hSl.1, fun hV => by
      have := hSl.2.2 ((drvInp plan).block i).startPc.toNat hd (hpc.symm ▸ hV)
      rwa [t4.pc] at this, t4⟩
  cases hR' : slRoute ir plan i sl with
  | none =>
    rcases body (ks := []) (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) with ⟨c, k, st', mt, t1, t2, G', hV', t4⟩ | hm
    case inr => exact .inr hm
    have eO : edgePart ir plan i s sl g0 g1 = bodyPart ir plan i s sl g0 g1 := by unfold edgePart; rw [hR']; rfl
    rw [eO]
    exact .inl ⟨c, st', k, (mt, m.2), t1, t2, G', ⟨t4.pc, t4.cold, t4.fund, t4.rel, t4.at_, ⟨HL, t4.mem⟩, t4.frame⟩, ⟨HL, t4.mem,
      by rw [t4.pc]; exact t4.certs⟩, hV'⟩
  | some rt =>
    obtain ⟨body', cu, ooc⟩ := rt
    have hne : slRoute ir plan i sl ≠ none := by rw [hR']; simp
    have E := h.edge hne
    obtain ⟨-, est⟩ := stop_shared (g1 := g1) (.inl hne)
    rcases body (ks := guardPair g0 g1) (fun _ h => h) (fun x hx hlt g hg => E.keeps g hg x hx (est ▸ hlt)) with ⟨c, k, st', mt, t1, t2, G', _, t4⟩ | hm
    case inr => exact .inr hm
    have hlands := h.lands
    rw [est] at t4 hlands
    rw [show ((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) = 1 by
      have := E.cost; omega] at t4
    have wA : Walk (fixedIds ir (drvInp plan)) (emitCoveredEdge ir (hotPlan (drvInp plan)) (bodyPart ir plan i s sl g0 g1)
        sl.endPc.toNat (some (body', cu, ooc))) (edgePart ir plan i s sl g0 g1) := by unfold edgePart; rw [hR']; exact .refl _ _
    exact .inr (Moves.before t1 t2 (edge_moves X hbroke hi hh E h.slot hR' (w0r.trans wB) P' wA (hd.trans hlands) G' t4))

/-! ## In at the private label -/

/-- **The private label of a block lands behind the checks of its first slice.** -/
theorem body_lands (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size) {id : UInt32}
    (hb : (hot ir (drvInp plan) i).2 = some id) {ooc : UInt32} {sl : MachSlice} (hsl : sl.startPc = ((drvInp plan).block i).startPc)
    {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat} {e : EmitState}
    {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} (hr : Chain ir plan i fast Q (guardOut ir plan i (blockDebit ir plan i ooc) sl g0 g1) pc cu e pcE cuE)
    (hpc : ((drvInp plan).block i).startPc.toNat < pc) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e) :
    finalAt ir plan id.toNat = offAt ir plan (guardsPart ir plan i (blockDebit ir plan i ooc) sl g0 g1) := by
  have hSb : slBody ir plan i sl = some id := by unfold slBody; rw [hsl, beq_self_eq_true, ite_eq_left rfl]; exact hb
  have wD : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (blockDebit ir plan i ooc) := inferInstance
  have wT := walk_guardOut wD sl g0 g1
  have A := after_of_rest hr (wD.trans wT) ht
  have hSh : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have P := placed_block h hs hi
  have GD := P.good_at wD (wT.trans A.walk)
  have hid := (hot_ok ir (drvInp plan) i).bodyPro id hb (small_hot h (Nat.le_of_lt hi))
  have wL : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (labelSt ir (drvInp plan) i) :=
    (walk_blockIn ir _ _ i _).trans (walk_labelSt ir _ i)
  have zD : (hot ir (drvInp plan) i).1.targetOffs.size ≤ (blockDebit ir plan i ooc).targetOffs.size := by
    have := wD.size; rw [mark_size] at this; exact Nat.le_trans wL.size this
  -- nothing waits for the label
  have tE : Tidy (hot ir (drvInp plan) i).1 (guardOut ir plan i (blockDebit ir plan i ooc) sl g0 g1) := by
    have t1 : Tidy (hot ir (drvInp plan) i).1 (est ir (drvInp plan) i) := by
      unfold est blockIn; split
      · exact tidy_alloc _
      · exact .refl _
    have t2 : Tidy (est ir (drvInp plan) i) (doorSt ir (drvInp plan) i) := tidy_open ir _ _ _ _ _
    refine (t1.trans t2).trans ((inferInstance : Tidy _ (blockDebit ir plan i ooc)).trans ?_)
    exact tidy_guardOut _ _ _ _
  have free : ¬ Pending (guardOut ir plan i (blockDebit ir plan i ooc) sl g0 g1) id.toNat := fun hp => by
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
  have wq : Walk (fixedIds ir (drvInp plan)) s (guardsPart ir plan i s sl g0 g1) := inferInstance
  have tq : Tidy (armed s) (guardsPart ir plan i s sl g0 g1) := by
    unfold guardsPart firstPart firstOut secondOut
    cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance
  have eG : guardOut ir plan i s sl g0 g1 = ((emitCoveredEdge ir (hotPlan (drvInp plan)) (emitX64SliceBody ir (hotPlan (drvInp plan))
      ((guardsPart ir plan i s sl g0 g1).markTargetHere id) sl.startPc.toNat (guardStop ir plan i g1 sl) ((drvInp plan).block i).blockMaxCu.toNat
      sl.cuConsumedBefore.toNat (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 false (drvXmm ir (drvInp plan)))
      sl.endPc.toNat (slRoute ir plan i sl)).markTargetHere s.allocTarget.1.allocTarget.2).pushColdDeopt (replayOf ir plan i s sl g1) := by
    unfold guardOut edgePart bodyPart; rw [hSb]; rfl
  generalize guardsPart ir plan i s sl g0 g1 = q at *
  generalize replayOf ir plan i s sl g1 = d at eG
  have gE : Grew q.cb (guardOut ir plan i s sl g0 g1).cb := by
    rw [eG, pushColdDeopt_cb, markTargetHere_cb]
    have : Grew q.cb (q.markTargetHere id).cb := by rw [markTargetHere_cb]; exact .refl _
    exact this.trans (inferInstance : Walk 0 (q.markTargetHere id) (emitCoveredEdge ir (hotPlan (drvInp plan)) (emitX64SliceBody ir
      (hotPlan (drvInp plan)) (q.markTargetHere id) _ _ _ _ _ _ _ _) _ _)).cb
  have zE : q.targetOffs.size ≤ (guardOut ir plan i s sl g0 g1).targetOffs.size := by
    rw [eG]
    generalize hx : (emitCoveredEdge ir (hotPlan (drvInp plan)) _ _ _).markTargetHere _ = x
    have t : Tidy q x := by rw [← hx]; infer_instance
    refine Nat.le_trans t.size ?_
    rcases x with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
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
      rw [eG]; infer_instance) gE free (leaves_behind hr ht hpc) A.tidy A.walk).2.1

/-- **A block entered behind its checks**, given the blocks behind it. -/
theorem held_step (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) {i : Nat}
    (hh : HeldMoves arch a ir plan fast H (i + 1)) : HeldMoves arch a ir plan fast H i := by
  intro vm0 vmE HL st m id hi hid hne hkind hlight G hpc hcold hfund hin hW
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, eC⟩ := X.start_eq hi
  obtain ⟨c0, -, j, -, hoj⟩ := X.cost_pos hi
  rw [eC] at c0
  have hn := X.block_end hi
  rcases (X.cov.blocks i hi).body with ⟨hp, -⟩ | ⟨-, hl⟩
  · rw [hne] at hp; cases hp
  generalize hL : ((drvInp plan).block i).slices.toList = l at hl
  generalize hP : ((drvInp plan).block i).startPc.toNat = p at hl
  generalize hC : 0 = cu at hl
  cases hl with
  | nil => have := (X.bounds hi).lt; rw [eS, eE, hP] at this; exact absurd this (Nat.lt_irrefl _)
  | cons sl l hs hlt hE hstr hr =>
    have hsl : sl.startPc = ((drvInp plan).block i).startPc := UInt32.toNat_inj.mp hP.symm
    have hk : slKind ir plan i sl = kindAt ir (drvInp plan) i := by unfold slKind; rw [hsl, beq_self_eq_true, ite_eq_left rfl]
    have hb : slBody ir plan i sl = some id := by unfold slBody; rw [hsl, beq_self_eq_true, ite_eq_left rfl]; exact hid
    have h0 : ((drvInp plan).block i).slices[0]! = sl := by
      have : ((drvInp plan).block i).slices.toList[0]? = some sl := by rw [hL]; rfl
      rw [Array.getElem?_toList] at this
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, this]; rfl
    rw [h0] at hlight
    cases hs with
    | plain hk' => exact absurd (hk.symm.trans hk') hkind
    | lone g h => rw [h.body] at hb; cases hb
    | pubkey g0 g1 h => rw [h.body] at hb; cases hb
    | guarded g0 g1 h hq =>
      have hsh : slRoute ir plan i sl ≠ none ∨ slBody ir plan i sl ≠ none := .inr (by rw [hb]; simp)
      obtain ⟨-, est⟩ := stop_shared (g1 := g1) hsh
      have hgs' : guardsOf (kindAt ir (drvInp plan) i) = guardPair g0 g1 := by
        rw [← hk, h.kind]; cases g1 <;> rfl
      rw [hgs'] at hW hlight
      -- the emission of the block
      have wD : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (blockDebit ir plan i (oocId ir (drvInp plan) j)) := inferInstance
      have hall : SlicesOk ir plan i fast (SlotQ ir plan fast)
          ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0 := by
        rw [hL, hP, hC]; exact .cons sl l (.guarded g0 g1 h hq) hlt hE hstr hr
      obtain ⟨-, ht⟩ := block_chain hn (fun _ => slotQ_emitted rfl rfl)
        (fun _ _ h => SlotOk.meta h.1) hoj hne c0 hall
      have eS : emitSl ir plan i (blockDebit ir plan i (oocId ir (drvInp plan) j)) sl =
          guardOut ir plan i (blockDebit ir plan i (oocId ir (drvInp plan) j)) sl g0 g1 := by
        rw [emitSl_guarded h, est, go_done ir _ _ _ _ _ _ (Nat.le_refl _)]
      rw [hL, List.foldl_cons, eS] at ht
      have hrest := slices_chain hn (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) hr
        (guardOut ir plan i (blockDebit ir plan i (oocId ir (drvInp plan) j)) sl g0 g1)
      have LB := body_lands hF X.starts hi' hid hsl hrest (by rw [hP]; exact hlt) ht
      rw [LB, show ((drvInp plan).block i).blockMaxCu.toNat = ((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat by omega] at hin
      have hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat := by rw [hP]; exact .refl _
      rw [← est] at hrest hE
      rcases guarded_tail X hbroke hi hh h hE wD hrest ht hd G (hpc.trans hP) hcold (by omega) hin
        (fun g hg => ⟨hW g hg, fun hq => by rw [spill_shared h hsh g hg, hlight g hg] at hq; cases hq⟩)
        (by rw [h.bare (by rw [hb]; simp)]; exact fun _ hc => absurd hc List.not_mem_nil) with ⟨c, st', k, m', t1, t2, G', C', hK', hV'⟩ | hm
      · refine item_moves X hi (.guarded _ sl g0 g1 h) wD hE hrest ht hd t1 t2 G' ?_ hK'
          (hV' (by rw [← hP]; exact X64MemCall.valsHold_start ir ((drvInp plan).block i).startPc.toNat st.vm))
        unfold guardOut; unfold offAt at C' ⊢; rw [pushColdDeopt_cb, markTargetHere_cb]; exact C'
      · exact hm

/-- **Every block a window check is handed to.** -/
theorem held_all (X : Setting arch a ir plan fast H) (hbroke : ∀ i, i < plan.blocks.size → Broke arch a ir plan fast H i) :
    ∀ i, HeldMoves arch a ir plan fast H i := by
  have key : ∀ d i, plan.blocks.size ≤ i + d → HeldMoves arch a ir plan fast H i := by
    intro d
    induction d with
    | zero => intro i hd vm0 vmE HL st m id hi; omega
    | succ d ih => intro i hd; exact held_step X hbroke (ih (i + 1) (by omega))
  exact fun i => key plan.blocks.size i (by omega)

#trjitt_verify_axioms held_all
#trjitt_verify_axioms edge_moves
#trjitt_verify_axioms guarded_tail
#trjitt_verify_axioms body_lands

end Trjitt.Backend.X64ProgramSim
