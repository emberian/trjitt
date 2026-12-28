import Trjitt.Backend.X64GuardStages
import Trjitt.Backend.X64BlockWalk

/-!
# Window checks shared by two blocks

A block that ends in a conditional branch may hand its window checks to the block behind it. The host then has two ways into that
block: over its label, where it pays for the block and checks the windows, and from the block in front, which pays for it and jumps
behind the checks (`edge_moves`). `HeldMoves` is what the second way asks of the block. `guarded_tail` runs a guarded slice from
behind its checks, to the end of the slice or over such an edge.
-/

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

/-- **Over the operations of a slice** the guest keeps what the relation knows of it. -/
theorem Guest.slice (X : Setting arch a ir plan fast H) {vm0 vmE : VmState} {g : HostSide} {F s0 e : Nat}
    {gs : List WindowGuardPlan} (he : e ≤ ir.numSlots) (ops : ∀ q, Strides ir s0 q → q < e → ∃ xm, Behind ir fast F xm gs q (ir.getSlot q))
    {st st' : PackedIrState} (h : Within ir sys e st st') : Strides ir s0 st.vm.pc → st.coldMidBlock = false → RegsWf st.vm →
    Guest ir plan fast sys vm0 vmE st g →
    (∃ n, PPath ir sys n st st' ∧ (st.vm.pc < e → 1 ≤ n)) ∧ Guest ir plan fast sys vm0 vmE st' g ∧ (∀ F', FramePos F' st → FramePos F' st') ∧
      ∀ blkStart, Strides ir blkStart s0 → X64MemCall.ValsHold ir blkStart st.vm.pc st.vm →
        X64MemCall.ValsHold ir blkStart st'.vm.pc st'.vm := by
  induction h with
  | stop h => exact fun _ _ _ G => ⟨⟨0, .refl _, fun h' => by omega⟩, G, fun _ h => h, fun _ _ h => h⟩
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
    have l : Local (ir.getSlot st.vm.pc) := hop.elim guarded_local trap_local
    have P : Plain ir st := ⟨by omega, hcold, l.2.1⟩
    obtain ⟨⟨n, g0, -⟩, g1, g3, g4⟩ := ih hs1 n4 hreg1 (G.step hcu (by omega) hcold (hop.elim guarded_local trap_local) t)
    exact ⟨⟨_, .step P l t g0, fun _ => by have := (Took.exact P t).1; omega⟩, g1, fun F' hP => g3 F' (hfr F' hP), fun blkStart hblk hV =>
      g4 blkStart hblk (X64MemCall.valsHold_step (hblk.trans hs) hcold hreg hV t (by rw [n1, ← (behind_meta hop).1]))⟩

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

/-! ## Over the edge -/

/-- What a block hands on: the next block's private label and its part of the meter. -/
theorem route_parts {i : Nat} {sl : MachSlice} {body : UInt32} {k : Meter.At} (h : slRoute ir plan i sl = some (body, k)) :
    i + 1 < (drvInp plan).headers.size ∧ (hot ir (drvInp plan) (i + 1)).2 = some body ∧ k = meterAt ir plan (i + 1) := by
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
      exact ⟨hq.2, rfl, rfl⟩
    · cases h
  · cases h

/-- **What a block has paid beyond its cost** is what the constant of the next block says, if it hands on to it. -/
theorem Setting.next_phi (X : Setting arch a ir plan fast H) {i q : Nat} (hi : i < plan.blocks.size) (hk : i + 1 < plan.blocks.size)
    (hq : Strides ir ((drvInp plan).block i).startPc.toNat q) (hlt : q < ((drvInp plan).block i).endPc.toNat)
    (he : ((drvInp plan).block i).endPc.toNat = q + (ir.getSlot q).slotStride)
    (hw : Meter.endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .jump ((drvInp plan).block i).endPc.toNat ∨
      ∃ t, Meter.endOf (ir.getSlot q) q ((drvInp plan).block i).endPc.toNat = .cond t ((drvInp plan).block i).endPc.toNat)
    (hn : ((drvInp plan).block (i + 1)).startPc.toNat = ((drvInp plan).block i).endPc.toNat) :
    (meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat = -(meterAt ir plan (i + 1)).phi := by
  have B := (X.meter.block i (by rw [ofPlan_headers_size]; exact hi)).end_ok
  obtain ⟨-, -, h3⟩ := header_eq (plan := plan) hi
  obtain ⟨k1, -, -⟩ := header_eq (plan := plan) hk
  dsimp only at B
  rw [X.ends hi hq hlt he] at B
  have key : ∀ {m : Meter.At} {b : Int} {n : Nat}, X64MeterCheck.EdgeOk (drvInp plan).headers (drvMeter ir (drvInp plan)) m b n ((drvInp plan).block i).endPc.toNat →
      (meterAt ir plan (i + 1)).phi = b := fun h =>
    (h.1 (i + 1) (by rw [ofPlan_headers_size]; exact hk) (by rw [k1]; exact hn)).1
  have e : (meterAt ir plan (i + 1)).phi = (meterAt ir plan i).phi - (meterAt ir plan i).charge + ((drvInp plan).headers[i]!).blockMaxCu.toNat := by
    rcases hw with h | ⟨t, h⟩ <;> rw [h] at B
    · exact key B
    · exact key B.2
  rw [e, h3]
  show (meterAt ir plan i).charge - (meterAt ir plan i).phi - _ = _
  omega

/-- The state behind the edge's own copy of the branch, in front of the meter's part for the next block. -/
abbrev edgeSt (ir : PackedIrProg) (plan : MachPlan) (sl : MachSlice) (B : EmitState) : EmitState :=
  slotOut ir (hotPlan (drvInp plan)) 1 false false sl.endPc.toNat 0 B

/-- **Over an edge out of block `i`**, for a guest at block `i + 1` with `β` units more than the meter: the host has the windows of that block's first
    slice, in front of the meter's part for the block. -/
def Edged (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (vmE : VmState) (β : Int) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ (HL : HostLayout) (x : EmitState) (body : UInt32), (hot ir (drvInp plan) (i + 1)).2 = some body ∧
    ((drvInp plan).block (i + 1)).slices.isEmpty = false ∧ kindAt ir (drvInp plan) (i + 1) ≠ .plain ∧
    (∀ g ∈ guardsOf (kindAt ir (drvInp plan) (i + 1)), spills ir ((drvInp plan).block (i + 1)).slices[0]! g = false) ∧
    LooksBack ir plan x (meterAt ir plan (i + 1)) ∧ CodeBufFixupsWf x.cb ∧ x.targets = drvTargets ir (drvInp plan) ∧
    CodeBufFixupsWf (Meter.emit x (meterAt ir plan (i + 1))).cb ∧
    X64Ext (emitJmpRelaxFixup (Meter.emit x (meterAt ir plan (i + 1))).cb body) (compileX64CodeBuf ir plan).1 ∧
    AtGuard arch a ir plan vmE HL st (-(meterAt ir plan (i + 1)).phi + β) (offAt ir plan x) s ∧
    ∀ g ∈ guardsOf (kindAt ir (drvInp plan) (i + 1)), HasWin HL st s g

/-- **Over a shared edge.** The host is behind a slice that hands its windows on, in front of its own copy of the branch that ends the
    block. A taken branch goes to its label. Otherwise the host is in front of the next block's part of the meter. -/
theorem edge_out (X : Setting arch a ir plan fast H) {i : Nat}
    (hi : i < plan.blocks.size) {sl : MachSlice} {gs : List WindowGuardPlan}
    (E : EdgeOk ir plan i sl gs) (hslot : ∀ g ∈ gs, g.winSlot = 0 ∨ g.winSlot = 1) {B : EmitState} {body : UInt32} {k : Meter.At}
    (hR : slRoute ir plan i sl = some (body, k)) (wB : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) B) {S1 : EmitState}
    (P : Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan) (blockS0 ir plan i) S1)
    (wA : Walk (fixedIds ir (drvInp plan)) (emitCoveredEdge ir (hotPlan (drvInp plan)) B sl.endPc.toNat (some (body, k))) S1)
    (look : LooksBack ir plan (edgeSt ir plan sl B) (meterAt ir plan (i + 1)))
    (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.endPc.toNat)
    {vm0 vmE : VmState} {HL : HostLayout} {w0 w1 : Bool} {cs : List Cert} {β : Int} {st : PackedIrState} {m : X64Arch.MachineState × HostSide}
    (G : Guest ir plan fast sys vm0 vmE st m.2)
    (A : InGuard ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
      (ThunkAt ir plan a.codeBase)) (entryTop a) fast ir.cfg.stackFrameSize w0 w1 gs cs (compileX64 ir plan).code (offAt ir plan B)
      ((meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β + 1) 1
      sl.endPc.toNat st m.1.1) : Out arch a ir plan fast (Edged arch a ir plan) H i vm0 vmE β st m := by
  have h := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨hk', hbody, rfl⟩ := route_parts hR
  have hk : i + 1 < plan.blocks.size := by rwa [ofPlan_headers_size] at hk'
  obtain ⟨kS, kE, kC⟩ := X.start_eq hk
  have eimg := image_eq ir plan
  have I := X.image
  -- the emission
  let x := edgeSt ir plan sl B
  have wx : Walk (fixedIds ir (drvInp plan)) B x := inferInstance
  have wxz : Walk (fixedIds ir (drvInp plan)) x (emitCoveredEdge ir (hotPlan (drvInp plan)) B sl.endPc.toNat (some (body, meterAt ir plan (i + 1)))) := by
    change Walk _ x ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body)
    infer_instance
  have h0x := wB.trans wx
  have wxE := wxz.trans wA
  -- the branch
  have hlt : sl.endPc.toNat < ir.numSlots := by have := X.block_end hi; have := E.last; omega
  obtain ⟨off, hjc⟩ := E.jcc
  have hpc := A.pc
  have hfund := A.fund
  have hcu0 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  obtain ⟨cond, cmp, rho, tkn, hany, hrho⟩ := hjc.any st.vm
  have hs := jcc_emitX64Op arch a.codeBase (sys := sys) (ir := ir) (plan := hotPlan (drvInp plan)) (paid := 1) (cuB := 0) (w0 := false)
    (w1 := false) (slow := false) (tk := B.toEmitTasks) (b := B.cb) (ptid := (mkFixedTargets ir.numSlots).pcTable) hany hcu0
    (by rw [hpc]; exact hlt) A.cold (by rw [hpc]) (srcOk_of A.mem hrho) A.rel (P.good_at wB (wx.trans wxE)).wf I.wf P.buf
    (by rw [hpc]; exact P.ext_at h0x wxE) (P.target wB (wx.trans wxE) _) (by rw [hpc]; exact P.inside x h0x wxE) (by rw [eimg]; exact A.at_)
  obtain ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ := hs
  have hst := g1.symm.trans (hany.guest hcu0 (by rw [hpc]; exact hlt) A.cold (by rw [hpc]))
  have T : Took ir sys 1 st st' := .inl ⟨g1, rfl⟩
  have run1 := X64Arch.stepN_oracle_of_machine arch H m.2 g6
  have hloc : Local (ir.getSlot sl.endPc.toNat) := by
    generalize ir.getSlot sl.endPc.toNat = op at hjc
    cases hjc <;> exact ⟨by simp, by simp, by simp, by simp⟩
  have P1 : Plain ir st := ⟨by rw [hpc]; exact hlt, A.cold, by rw [hpc]; exact hloc.2.1⟩
  have path : PPath ir sys (0 + 1) st st' := .step P1 (by rw [hpc]; exact hloc) T (.refl _)
  have G' : Guest ir plan fast sys vm0 vmE st' m.2 := G.step hcu0 (by rw [hpc]; exact hlt) A.cold (by rw [hpc]; exact hloc) T
  have hM' := memInv_quiet g9.quiet A.mem
  rw [eimg] at g8
  rw [hpc] at g2 g8
  have hT : B.toEmitTasks.targets = drvTargets ir (drvInp plan) := wB.targets.trans P.targets
  have hqE : sl.endPc.toNat < ((drvInp plan).block i).endPc.toNat := by have := E.last; omega
  have hsp : (ir.getSlot sl.endPc.toNat).slotSpan = 1 := by
    generalize ir.getSlot sl.endPc.toNat = op at hjc
    cases hjc <;> rfl
  have he : ((drvInp plan).block i).endPc.toNat = sl.endPc.toNat + (ir.getSlot sl.endPc.toNat).slotSpan := by rw [hsp]; exact E.last.symm
  cases tkn with
  | true =>
    simp only [↓reduceIte] at g2 g7 g8
    rw [hT, jumpId_eq h rfl] at g8
    refine .goes (jumpTargetPc sl.endPc.toNat off) _ k st' (mt, m.2) (Nat.le_refl 1) path run1 G' g2 g5
      (.of_branch hd hqE he (by generalize ir.getSlot sl.endPc.toNat = op at hjc; cases hjc <;> rfl)) ⟨g7, g8, HL, hM'⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at g2 g7 g8
    have hstart : st'.vm.pc = ((drvInp plan).block (i + 1)).startPc.toNat := by rw [g2, E.next, ← E.last]
    have hop : Quietly (ir.getSlot sl.endPc.toNat) := hloc.quietly (by
      generalize ir.getSlot sl.endPc.toNat = op at hjc; cases hjc <;> simp)
    have way : Exits ir plan i plan.blocks[i + 1]!.startPc.toNat := by
      rw [kS, E.next]
      refine .of_end hd hqE he (endOf_quiet ?_ hop)
      generalize ir.getSlot sl.endPc.toNat = op at hjc; cases hjc <;> trivial
    have regs : st'.vm.regs = st.vm.regs := by cases hst; rfl
    have mem : st'.vm.mem = st.vm.mem := by cases hst; rfl
    have hz := P.good_at (h0x.trans (inferInstance : Walk _ x (Meter.emit x (meterAt ir plan (i + 1)))))
      ((by change Walk _ _ ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body); infer_instance :
        Walk (fixedIds ir (drvInp plan)) (Meter.emit x (meterAt ir plan (i + 1)))
          (emitCoveredEdge ir (hotPlan (drvInp plan)) B sl.endPc.toNat (some (body, meterAt ir plan (i + 1))))).trans wA)
    refine .edge _ k st' (mt, m.2) hk (Nat.le_refl 1) path run1 G' (by rw [kS]; exact hstart) g5 way
      ⟨HL, x, body, hbody, E.some, E.kind, E.light, look, (P.good_at h0x wxE).wf, h0x.targets.trans P.targets, hz.wf, ?_, ⟨hM', ?_, g8⟩, fun g hg => ?_⟩
    · have := P.ext_at (h0x.trans wxz) wA
      rwa [show (emitCoveredEdge ir (hotPlan (drvInp plan)) B sl.endPc.toNat (some (body, meterAt ir plan (i + 1)))).cb =
        emitJmpRelaxFixup (Meter.emit x (meterAt ir plan (i + 1))).cb body from X64LayoutProofs.withCb_cb _ _] at this
    · rw [← X.next_phi hi hk hd hqE (by
        rw [he, hsp]; generalize ir.getSlot sl.endPc.toNat = op at hjc; cases hjc <;> rfl) (endOf_quiet (by
        generalize ir.getSlot sl.endPc.toNat = op at hjc; cases hjc <;> trivial) hop) E.next]
      exact g7
    · obtain ⟨f, hf, e1, e2, e3, e4, e5⟩ := E.covers g hg
      have hW := (A.wins f hf).ptr
      have kr : mt.1.cpu.gpr.get (winHostReg f.winSlot) = m.1.1.cpu.gpr.get (winHostReg f.winSlot) := by
        rcases hslot f hf with e | e <;> rw [e]
        · exact g9.2.1 rfl
        · exact g9.2.2.1 rfl
      have hW' := hW.keep (st' := st') (t := mt.1) kr (by simp only [VmState.getReg, regs])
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
      (((x1.cb.trans gT).trans (hot_to_fault ir plan (i := i + 1) hi').1).trans (fault_to_shared hF))⟩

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

/-- The head of the next block, where a slice of block `i` hands on to it, finds its second look. -/
theorem edge_looks (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {s : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan}
    {g1 : Option WindowGuardPlan} {body : UInt32} {k : Meter.At} (hR : slRoute ir plan i sl = some (body, k))
    (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s) (GS : Good (fixedIds ir (drvInp plan)) s)
    (A : After ir plan i (guardOut ir plan i s sl g0 g1)) : LooksBack ir plan (edgeSt ir plan sl (bodyPart ir plan i s sl g0 g1)) (meterAt ir plan (i + 1)) := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot hF hi'
  obtain ⟨-, -, rfl⟩ := route_parts hR
  obtain ⟨x, ex⟩ : ∃ x, x = edgeSt ir plan sl (bodyPart ir plan i s sl g0 g1) := ⟨_, rfl⟩
  have ey : edgePart ir plan i s sl g0 g1 = (Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body := by
    unfold edgePart; rw [hR, ex]; rfl
  rw [← ex]
  have w1 : Walk (fixedIds ir (drvInp plan)) s (bodyPart ir plan i s sl g0 g1) :=
    (inferInstance : Walk _ s (guardsPart ir plan i s sl g0 g1)).trans (walk_bodyPart hw0 sl g0 g1)
  have wx : Walk (fixedIds ir (drvInp plan)) s x := by rw [ex]; exact w1.trans inferInstance
  have zx := wx.size
  -- the labels of the slice
  obtain ⟨a1, a2, a3, -⟩ := allocTarget_facts s
  obtain ⟨-, -, b3, -⟩ := allocTarget_facts s.allocTarget.1
  have z1 : s.allocTarget.1.targetOffs.size = s.targetOffs.size + 1 := by rw [a1, Array.size_push]
  have tA : Tidy (armed s) x := by
    rw [ex]
    refine Tidy.trans ?_ (inferInstance : Tidy (bodyPart ir plan i s sl g0 g1) (edgeSt ir plan sl (bodyPart ir plan i s sl g0 g1)))
    unfold bodyPart bodyMark guardsPart firstPart firstOut secondOut
    cases slBody ir plan i sl <;> cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance
  have z2 : s.targetOffs.size + 2 ≤ x.targetOffs.size := by
    have := tA.size
    rwa [show (armed s).targetOffs.size = s.targetOffs.size + 2 by rw [(allocTarget_facts s.allocTarget.1).1, Array.size_push, z1]] at this
  have eO : guardOut ir plan i s sl g0 g1 = (((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body).markTargetHere
      s.allocTarget.1.allocTarget.2).pushColdDeopt (replayOf ir plan i s sl g1) := by
    unfold guardOut; rw [ey]
  have zO : x.targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    refine Nat.le_trans ?_ A.tidy.size
    rw [eO]
    have h1 : Tidy x ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body) := inferInstance
    have h2 := mark_size ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body) s.allocTarget.1.allocTarget.2
    rcases hq : ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body).markTargetHere s.allocTarget.1.allocTarget.2 with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    rw [hq] at h2
    exact Nat.le_trans h1.size (Nat.le_of_eq h2.symm)
  have small := hS1.1
  have n2 : s.allocTarget.1.allocTarget.2.toNat = s.targetOffs.size + 1 := by
    rw [b3, a2, GS.skip, alloc_id (by omega), z1]
  have hbase := GS.base
  have eS0 : (est ir (drvInp plan) i).targetOffs.size ≤ s.targetOffs.size := by
    have := hw0.size; exact Nat.le_trans (S0_facts ir plan i).1 this
  have bodyLt : ∀ b ∈ bodyIds ir plan i, b < s.targetOffs.size := fun b hb => by
    unfold bodyIds at hb
    cases hq : (hot ir (drvInp plan) i).2 with
    | none => rw [hq] at hb; simp at hb
    | some r =>
      rw [hq] at hb; simp at hb
      have z1 := ((hot_ok ir (drvInp plan) i).body r hq (small_hot hF (Nat.le_of_lt hi'))).2
      have z2 := (S0_facts ir plan i).2.1
      omega
  -- from the head on
  have zm0 : Tidy x (Meter.emit x (meterAt ir plan (i + 1))) := inferInstance
  have zm := zm0.size
  have zO' : (Meter.emit x (meterAt ir plan (i + 1))).targetOffs.size ≤ (guardOut ir plan i s sl g0 g1).targetOffs.size := by
    rw [eO]
    have h1 : Tidy (Meter.emit x (meterAt ir plan (i + 1))) ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body) := inferInstance
    have h2 := mark_size ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body) s.allocTarget.1.allocTarget.2
    rcases hq : ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body).markTargetHere s.allocTarget.1.allocTarget.2 with
      ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    rw [hq] at h2
    exact Nat.le_trans h1.size (Nat.le_of_eq h2.symm)
  have zE : ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body).targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size :=
    Nat.le_trans zO' A.tidy.size
  haveI : ∀ t, Walk (fixedIds ir (drvInp plan)) (Meter.emit x (meterAt ir plan (i + 1))) t →
      Walk (fixedIds ir (drvInp plan)) (Meter.emit x (meterAt ir plan (i + 1))) (t.markTargetHere s.allocTarget.1.allocTarget.2) := fun t ht => by
    haveI := ht
    haveI := (⟨fun _ _ => by unfold DynId; omega⟩ : DynAt (fixedIds ir (drvInp plan)) (Meter.emit x (meterAt ir plan (i + 1))) s.allocTarget.1.allocTarget.2).all
    infer_instance
  refine looksBack_in hF X.starts hi' (L := s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) (fun b hb => ?_) (hw0.trans wx) ?_ ?_ ?_ ?_
  · rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := bodyLt b hb; omega
  · refine Walk.trans ?_ A.walk
    rw [eO]
    haveI := this ((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body) inferInstance
    have a4 : s.allocTarget.2.toNat = s.targetOffs.size := by rw [a3, GS.skip, alloc_id (by omega)]
    haveI := (⟨fun _ _ => by unfold DynId; omega⟩ : DynAt (fixedIds ir (drvInp plan)) (Meter.emit x (meterAt ir plan (i + 1))) s.allocTarget.2).all
    haveI := (⟨fun _ _ => by unfold DynId; omega⟩ : DynAt (fixedIds ir (drvInp plan)) (Meter.emit x (meterAt ir plan (i + 1))) s.allocTarget.1.allocTarget.2).all
    unfold replayOf
    infer_instance
  · intro n hp
    have sk : (Meter.emit x (meterAt ir plan (i + 1))).targets.skip = 0 := by
      rw [zm0.targets, wx.targets]; exact GS.skip
    have e0 : (guardOut ir plan i s sl g0 g1).targets = (hot ir (drvInp plan) (i + 1)).1.targets := A.tidy.targets.symm
    have w3 := (walk_guardOut hw0 sl g0 g1).targets
    rcases A.tidy.pend hS1.1 (by rw [w3]; exact GS.skip) n hp with hp | hp
    · rw [eO] at hp
      rcases pending_push _ _ hp with hp | hp
      · have T : Tidy (Meter.emit x (meterAt ir plan (i + 1))) (((Meter.emit x (meterAt ir plan (i + 1))).withCb fun b => emitJmpRelaxFixup b body).markTargetHere
          s.allocTarget.1.allocTarget.2) := inferInstance
        exact (T.pend (by rw [mark_size]; exact Nat.lt_of_le_of_lt zE small) sk n hp).imp_right .inr
      · have : n = s.allocTarget.2.toNat := List.mem_singleton.mp hp
        rw [a3, GS.skip, alloc_id (by omega)] at this
        exact .inr (.inl (by omega))
    · exact .inr (.inr (Nat.le_trans zO' hp))
  · refine Leaves.trans ?_ (A.leaves.mono fun _ h => List.mem_cons_of_mem _ h)
    haveI : ∀ t, Binds (s.allocTarget.1.allocTarget.2.toNat :: bodyIds ir plan i) (Meter.emit x (meterAt ir plan (i + 1))) t s.allocTarget.1.allocTarget.2 :=
      fun _ => ⟨fun _ _ => .inl List.mem_cons_self⟩
    rw [eO]; infer_instance
  · refine Flags.trans ?_ A.flags
    rw [eO]; infer_instance

/-- **A guarded slice whose windows are held.** The host is behind the checks and the copies of their pointers. It ends behind the slots
    the guards serve with the guest behind their operations, or it is over the edge to the next block. -/
theorem guarded_tail (X : Setting arch a ir plan fast H) {i : Nat}
    (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s e : EmitState} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan}
    (h : GuardOk ir plan i fast sl g0 g1) (hE : guardStop ir plan i g1 sl ≤ ((drvInp plan).block i).endPc.toNat)
    (hw0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) s)
    (hr : Rest ir plan fast i (guardOut ir plan i s sl g0 g1) (guardStop ir plan i g1 sl)
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) e)
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e) (hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hpc : st.vm.pc = sl.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hm : Roomy β (((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat) st)
    (hfund : ((((drvInp plan).block i).blockMaxCu.toNat - sl.cuConsumedBefore.toNat : Nat) : Int) ≤ st.vm.cu.toInt) {HL : HostLayout}
    (hin : AtGuard arch a ir plan vmE HL st ((meterAt ir plan i).paid - sl.cuConsumedBefore.toNat + β)
      (offAt ir plan (guardsPart ir plan i s sl g0 g1)) m.1.1)
    (hH : ∀ g ∈ guardPair g0 g1, Holds HL (spillsOf ir plan i sl g0 g1).1 (spillsOf ir plan i sl g0 g1).2 g st m.1.1)
    (hC : AllHold ir.cfg HL (innerCerts ir plan sl (guardPair g0 g1) sl.startPc.toNat) st m.1.1) :
    Rode arch a ir plan fast (Edged arch a ir plan) H i vm0 vmE β (edgePart ir plan i s sl g0 g1) sl.startPc.toNat (guardStop ir plan i g1 sl)
      (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) st m := by
  obtain ⟨m1, m2, -⟩ := hm
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨-, -, hc27⟩ := X.cost_eq hi
  obtain ⟨hs1, hs2, -⟩ := X.small hi
  have hp29 : (meterAt ir plan i).paid.natAbs < 2 ^ 29 := by
    show ((meterAt ir plan i).charge - (meterAt ir plan i).phi).natAbs < 2 ^ 29; omega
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
  have hbd := body_of_go (plan := hotPlan (drvInp plan)) (paid := (meterAt ir plan i).paid) (w0 := (spillsOf ir plan i sl g0 g1).1)
    (w1 := (spillsOf ir plan i sl g0 g1).2) (K := innerCerts ir plan sl (guardPair g0 g1)) (show guardStop ir plan i g1 sl ≤ ir.numSlots by omega)
    (guardStop ir plan i g1 sl - sl.startPc.toNat + 1) sl.startPc.toNat sl.cuConsumedBefore.toNat r (Nat.lt_succ_self _) h.lands h.ops
  have eB : goE ir ⟨hotPlan (drvInp plan), guardStop ir plan i g1 sl, (meterAt ir plan i).paid, (spillsOf ir plan i sl g0 g1).1,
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
      (∃ (HL' : HostLayout) (n k : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState), 1 ≤ n ∧ PPath ir sys n st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
        Guest ir plan fast sys vm0 vmE st' m.2 ∧
        (X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat st.vm →
          X64MemCall.ValsHold ir ((drvInp plan).block i).startPc.toNat (guardStop ir plan i g1 sl) st'.vm) ∧
        InGuard ir.version ir.cfg arch.profile.feat (oracleEnv a) HL' (a.site vmE (x64FrameBias ir plan.cfg)
          (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) fast ir.cfg.stackFrameSize (spillsOf ir plan i sl g0 g1).1
          (spillsOf ir plan i sl g0 g1).2 ks (certsAt ir plan (guardStop ir plan i g1 sl)) (compileX64 ir plan).code
          (offAt ir plan (bodyPart ir plan i s sl g0 g1)) ((meterAt ir plan i).paid -
            (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl) : Nat) + β) (((drvInp plan).block i).blockMaxCu.toNat -
            (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl))) (guardStop ir plan i g1 sl) st' mt.1) ∨
      Out arch a ir plan fast (Edged arch a ir plan) H i vm0 vmE β st m :=
      fun {ks} k1 k2 => by
    rcases X64BlockRun.body_run (sys := sys) (HL := HL) (a := arch) (env := oracleEnv a) (H := H) (g := m.2) (β := β)
      (rest := st.vm.cu.toInt.toNat - blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl)) P'
      (X.ctx vmE hi) I h.slot hbd (by omega) k1 w0r wO (fun x hx hlt g hg => guard_scratch h g hg x hx hlt)
      (fun x hx hlt g hg => h.bases g hg x hx hlt) k2 h.passes st m.1 G.cacheless
      ⟨hpc, hcold, G.valid, by omega, hR, by rw [eimg]; exact hA', hI, hframe, hH, hC⟩ h.lt with ⟨HL', st', mt', k', -, t1, t3, t4⟩ | hs
    case inr =>
      -- the guest halts on the way
      obtain ⟨n, k, off', n', st1, mt, HL', p, r, s1, s0, s2, s3, s4, s5, s6⟩ := hs
      have P1 : Plain ir st1 := ⟨by obtain ⟨_, _, _, _, _, _, _, _, _, hx, _⟩ := s6; exact hx, s1, (trap_local s2).2.1⟩
      have hle := p.le
      exact .inr (Out.before p r rfl (X.out_of_halt ((tasks_edgePart.trans A.walk.tasks).trans (hot_tasks_exit ir _ hi')) P1 (trap_local s2).2.2.2 (by omega) ⟨by omega, by omega⟩
        ⟨s3, by rw [eimg] at s4; exact s4, HL', s5⟩ s6))
    left
    rw [eimg] at t4
    have t4 : InGuard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (((drvInp plan).block i).blockMaxCu.toNat -
        (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat (guardStop ir plan i g1 sl))) _ _ _ :=
      { t4 with fund := by have := t4.fund; omega }
    rw [show innerCerts ir plan sl (guardPair g0 g1) (guardStop ir plan i g1 sl) = certsAt ir plan (guardStop ir plan i g1 sl) from
      ite_eq_right (by have := h.lt; omega)] at t4
    obtain ⟨⟨n, p, hn⟩, G', -, hV⟩ := Guest.slice X (by omega) (fun q h1 h2 => slice_plain (h.ops q h1 h2)) t1 (by rw [hpc]; exact .refl _) hcold hR.1.2.1 G
    exact ⟨HL', n, k', st', mt', hn (by rw [hpc]; exact h.lt), p, t3, G', fun hv => by
      have := hV ((drvInp plan).block i).startPc.toNat hd (hpc.symm ▸ hv)
      rwa [t4.pc] at this, t4⟩
  cases hR' : slRoute ir plan i sl with
  | none =>
    rcases body (ks := []) (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) with ⟨HL', n, k, st', mt, hn, t1, t2, G', hV', t4⟩ | hm
    case inr => exact .inr hm
    have eO : edgePart ir plan i s sl g0 g1 = bodyPart ir plan i s sl g0 g1 := by unfold edgePart; rw [hR']; rfl
    rw [eO]
    exact .inl ⟨n, st', k, (mt, m.2), hn, t1, t2, G', ⟨t4.pc, t4.cold, t4.fund, t4.rel, t4.at_, ⟨HL', t4.mem⟩, t4.frame⟩, ⟨HL', t4.mem,
      by rw [t4.pc]; exact t4.certs⟩, hV'⟩
  | some rt =>
    obtain ⟨body', k0⟩ := rt
    have hne : slRoute ir plan i sl ≠ none := by rw [hR']; simp
    have E := h.edge hne
    obtain ⟨-, est⟩ := stop_shared (g1 := g1) (.inl hne)
    rcases body (ks := guardPair g0 g1) (fun _ h => h) (fun x hx hlt g hg => E.keeps g hg x hx (est ▸ hlt)) with ⟨HL', n, k, st', mt, hn, t1, t2, G', _, t4⟩ | hm
    case inr => exact .inr hm
    have hlands := h.lands
    rw [est] at t4 hlands
    rw [show ((drvInp plan).block i).blockMaxCu.toNat - (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) = 1 by
      have := E.cost; omega, show (meterAt ir plan i).paid - ((sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat : Nat) : Int) + β =
        (meterAt ir plan i).paid - ((drvInp plan).block i).blockMaxCu.toNat + β + 1 by have := E.cost; omega] at t4
    have wA : Walk (fixedIds ir (drvInp plan)) (emitCoveredEdge ir (hotPlan (drvInp plan)) (bodyPart ir plan i s sl g0 g1)
        sl.endPc.toNat (some (body', k0))) (edgePart ir plan i s sl g0 g1) := by unfold edgePart; rw [hR']; exact .refl _ _
    exact .inr (Out.before t1 t2 rfl (edge_out X hi E h.slot hR' (w0r.trans wB) P' wA
      (edge_looks X hi hR' hw0 (P'.good_at hw0 ((wq.trans wr).trans (wB.trans wO))) A) (hd.trans hlands) G' t4))

/-! ## In at the private label -/

/-- **The private label of a block lands behind the checks of its first slice.** -/
theorem body_lands (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size) {id : UInt32}
    (hb : (hot ir (drvInp plan) i).2 = some id) {sl : MachSlice} (hsl : sl.startPc = ((drvInp plan).block i).startPc)
    {Q : Nat → IrOpView → Prop} {pc cu pcE cuE : Nat} {e : EmitState}
    {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} (hr : Chain ir plan i fast Q (guardOut ir plan i (headSt ir plan i) sl g0 g1) pc cu e pcE cuE (invertedPc ir plan i).isSome)
    (hpc : ((drvInp plan).block i).startPc.toNat < pc) (ht : (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e) :
    finalAt ir plan id.toNat = offAt ir plan (guardsPart ir plan i (headSt ir plan i) sl g0 g1) := by
  have hSb : slBody ir plan i sl = some id := by unfold slBody; rw [hsl, beq_self_eq_true, ite_eq_left rfl]; exact hb
  have wD : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (headSt ir plan i) := inferInstance
  have wT := walk_guardOut wD sl g0 g1
  have A := after_of_rest hr (wD.trans wT) ht
  have hSh : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have P := placed_block h hs hi
  have GD := P.good_at wD (wT.trans A.walk)
  have hid := (hot_ok ir (drvInp plan) i).bodyPro id hb (small_hot h (Nat.le_of_lt hi))
  have wL : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (labelSt ir (drvInp plan) i) :=
    (walk_blockIn ir _ _ i _).trans (walk_labelSt ir _ i)
  have zD : (hot ir (drvInp plan) i).1.targetOffs.size ≤ (headSt ir plan i).targetOffs.size := by
    have := wD.size; rw [mark_size] at this; exact Nat.le_trans wL.size this
  -- nothing waits for the label
  have tE : Tidy (hot ir (drvInp plan) i).1 (guardOut ir plan i (headSt ir plan i) sl g0 g1) := by
    have t1 : Tidy (hot ir (drvInp plan) i).1 (est ir (drvInp plan) i) := by
      unfold est blockIn; split
      · exact tidy_alloc _
      · exact .refl _
    have t2 : Tidy (est ir (drvInp plan) i) (doorSt ir (drvInp plan) i) := tidy_open ir _ _ _ _ _
    refine (t1.trans t2).trans ((inferInstance : Tidy _ (headSt ir plan i)).trans ?_)
    exact tidy_guardOut _ _ _ _
  have free : ¬ Pending (guardOut ir plan i (headSt ir plan i) sl g0 g1) id.toNat := fun hp => by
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
  generalize hD : headSt ir plan i = s at *
  -- the state the label is bound in
  have wq : Walk (fixedIds ir (drvInp plan)) s (guardsPart ir plan i s sl g0 g1) := inferInstance
  have tq : Tidy (armed s) (guardsPart ir plan i s sl g0 g1) := by
    unfold guardsPart firstPart firstOut secondOut
    cases g1 <;> dsimp only <;> cases hx : ((hintAt ir plan sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> (try split) <;> infer_instance
  have eG : guardOut ir plan i s sl g0 g1 = ((emitCoveredEdge ir (hotPlan (drvInp plan)) (emitX64SliceBody ir (hotPlan (drvInp plan))
      ((guardsPart ir plan i s sl g0 g1).markTargetHere id) sl.startPc.toNat (guardStop ir plan i g1 sl) (meterAt ir plan i).paid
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
  have hdb : doorBound ir (drvInp plan) ≤ id.toNat := by
    cases i with
    | zero => cases hb
    | succ k =>
      rw [(route_id h (by omega) hb).1]
      exact (hot_ok ir (drvInp plan) k).doorBase
  exact (label_lands' h hs hi (x := q) (id := id) (L := [s.allocTarget.1.allocTarget.2.toNat]) (M := []) hdb (fun r hr' => by
      have := (route_id h hi hr').1; have := hid.2; omega) (by have := wq.size; have := hid.2; omega) Gq.skip Gq.wf
    (by rw [List.mem_singleton, rj]; have := hid.2; omega) List.not_mem_nil (by
      haveI : ∀ t, Binds [s.allocTarget.1.allocTarget.2.toNat] (q.markTargetHere id) t s.allocTarget.1.allocTarget.2 :=
        fun _ => ⟨fun _ _ => .inl (List.mem_singleton_self _)⟩
      rw [eG]; infer_instance) gE free (leaves_behind hr ht hpc) A.tidy A.walk).2.1

/-- **A block entered behind its checks**: the host stands at its private label, with the windows of its first slice held and its part of the meter done. -/
theorem held_run (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) {vm0 vmE : VmState} {β : Int} {HL : HostLayout}
    {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {id : UInt32} (hid : (hot ir (drvInp plan) i).2 = some id)
    (hne : ((drvInp plan).block i).slices.isEmpty = false) (hkind : kindAt ir (drvInp plan) i ≠ .plain)
    (hlight : ∀ g ∈ guardsOf (kindAt ir (drvInp plan) i), spills ir ((drvInp plan).block i).slices[0]! g = false)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (hpc : st.vm.pc = ((drvInp plan).block i).startPc.toNat) (hcold : st.coldMidBlock = false)
    (hm : Roomy β ((drvInp plan).block i).blockMaxCu.toNat st) (hfund : (((drvInp plan).block i).blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt)
    (hin : AtGuard arch a ir plan vmE HL st ((meterAt ir plan i).paid + β) (finalAt ir plan id.toNat) m.1.1)
    (hW : ∀ g ∈ guardsOf (kindAt ir (drvInp plan) i), HasWin HL st m.1.1 g) :
    (∃ n st' k m', 1 ≤ n ∧ PPath ir sys n st st' ∧ StepN (arch.oracleMachine H) k m m' ∧ Guest ir plan fast sys vm0 vmE st' m'.2 ∧
        Inside arch a ir plan fast i vmE β st' m'.1.1) ∨
      Out arch a ir plan fast (Edged arch a ir plan) H i vm0 vmE β st m := by
  have hF := X.cov.fits
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  obtain ⟨eS, eE, -⟩ := X.start_eq hi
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
      have wD : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (headSt ir plan i) := inferInstance
      obtain ⟨-, ht⟩ : _ ∧ (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i _ := block_chain hn (fun _ => slotQ_emitted rfl rfl)
        (fun _ _ h => SlotOk.meta h.1) hne (by
          rw [hL, hP, hC]; exact .cons sl l (.guarded g0 g1 h hq) hlt hE hstr hr)
      have eS : emitSl ir plan i (headSt ir plan i) sl = guardOut ir plan i (headSt ir plan i) sl g0 g1 := by
        rw [emitSl_guarded h, est, go_done ir _ _ _ _ _ _ (Nat.le_refl _)]
      rw [hL] at ht
      have hrest : ∃ e, Rest ir plan fast i (guardOut ir plan i (headSt ir plan i) sl g0 g1)
          sl.endPc.toNat (sl.cuConsumedBefore.toNat + blockCuSum ir sl.startPc.toNat sl.endPc.toNat) e ∧
          (hot ir (drvInp plan) (i + 1)).1 = blockFinish ir plan i e := by
        cases l with
        | nil =>
          have no : invertedPc ir plan i = none := by
            cases sel : invertedPc ir plan i with
            | none => rfl
            | some q =>
              have src := inverted_source sel
              dsimp only at src
              rw [hL, show [sl].getLast? = some sl from rfl] at src
              exact absurd (hk.symm.trans src.1) hkind
          unfold slicedOut at ht
          rw [no] at ht
          dsimp only [List.foldl] at ht
          rw [eS] at ht
          refine ⟨_, ?_, ht⟩
          unfold Rest
          rw [no]
          exact slices_chain hn (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) hr _
        | cons sl' l =>
          rw [slicedOut_cons, eS] at ht
          refine ⟨_, ?_, ht⟩
          exact sliced_chain hn (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) hr
            (by rw [hL]; rfl) (by simp) _
      obtain ⟨_, hrest, ht⟩ := hrest
      have LB := body_lands hF X.starts hi' hid hsl hrest (by rw [hP]; exact hlt) ht
      have hc0 : sl.cuConsumedBefore.toNat = 0 := hC.symm
      rw [LB, show (meterAt ir plan i).paid + β = (meterAt ir plan i).paid - sl.cuConsumedBefore.toNat + β by omega] at hin
      have hd : Strides ir ((drvInp plan).block i).startPc.toNat sl.startPc.toNat := by rw [hP]; exact .refl _
      rw [← est] at hrest hE
      rcases guarded_tail X hi h hE wD hrest ht hd G (hpc.trans hP) hcold (by rw [hc0, Nat.sub_zero]; exact hm) (by omega) hin
        (fun g hg => ⟨hW g hg, fun hq => by rw [spill_shared h hsh g hg, hlight g hg] at hq; cases hq⟩)
        (by rw [h.bare (by rw [hb]; simp)]; exact fun _ hc => absurd hc List.not_mem_nil) with ⟨n, st', k, m', hn1, t1, t2, G', C', hK', hV'⟩ | hm
      · refine .inl ⟨n, st', k, m', hn1, t1, t2, G', guardOut ir plan i (headSt ir plan i) sl g0 g1, _, _, _, wD.trans (walk_guardOut wD sl g0 g1), hrest, hE, ht,
          hd.trans h.lands, ?_, hK', hV' (by rw [← hP]; exact X64MemCall.valsHold_start ir ((drvInp plan).block i).startPc.toNat st.vm), ?_⟩
        · unfold guardOut; unfold offAt at C' ⊢; rw [pushColdDeopt_cb, markTargetHere_cb]; exact C'
        · intro _
          obtain ⟨q, a1, a2, a3, a4, a5⟩ := item_end (WinItem.guarded (headSt ir plan i) sl g0 g1 h : WinItem ir plan i fast _ _ _ _ _ _)
          have a0 := hd.trans a1
          exact ⟨q, a0, a2, by rw [← (X.strides hi).2 q a0 (by omega)]; exact a3, a4, endOf_quiet a4 a5⟩
      · exact .inr hm

/-- **The edges of a compiled program do what the simulation asks of them.** -/
theorem edgeLaws (X : Setting arch a ir plan fast H) : EdgeLaws arch a ir plan fast (Edged arch a ir plan) H where
  rebase := fun {i vmE β st s} c γ h hc => by
    obtain ⟨HL, x, body, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hI, hR, hA⟩, hW⟩ := h
    refine ⟨HL, x, body, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨?_, ⟨hR.1, ?_⟩, hA⟩, hW⟩
    · have hp := hI.inv.proc
      exact hI.sameMem (st' := st.atCu c) rfl rfl rfl rfl hp.ac hI.df hp.shstk rfl rfl rfl
    · have e : ∀ v : Int64, v.toBitVec = BitVec.ofInt 64 v.toInt := fun v => (BitVec.ofInt_toInt (x := v.toBitVec)).symm
      show s.cpu.gpr.get x64Cu = c.toBitVec - _
      rw [hR.2, e, e c, X64MeterSim.bitvec_ofInt_sub, X64MeterSim.bitvec_ofInt_sub]
      congr 1; omega
  live := fun {i vmE β st s} h => by
    obtain ⟨HL, x, body, -, -, -, -, -, -, -, -, -, ⟨hI, hR, hA⟩, -⟩ := h
    exact ⟨_, _, hR, hA, HL, hI⟩
  opens := fun {i vm0 vmE β st m} hk h hcold hpc G hm hfund => by
    obtain ⟨HL, x, body, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hI, hR, hA⟩, hW⟩ := h
    have hF := X.cov.fits
    have hk' : i + 1 < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hk
    have eimg := image_eq ir plan
    obtain ⟨m1, m2, m3⟩ := X.small hk
    obtain ⟨u1, u2, u3⟩ := hm
    obtain ⟨-, c1, c2⟩ := X.cost_eq hk
    have hp : (meterAt ir plan (i + 1)).paid = (meterAt ir plan (i + 1)).charge - (meterAt ir plan (i + 1)).phi := rfl
    have LO := compiled_oocPureShared hF
    have eid : x.targets.oocPureShared.toNat = ir.numSlots + 5 := by
      rw [h7]; exact toUInt32_toNat_of_lt (by have := fixedIds_lt hF; unfold fixedIds at this; omega)
    -- the jump to the private label is behind the head
    have hid := (hot_ok ir (drvInp plan) (i + 1)).bodyPro body h1 (small_hot hF (Nat.le_of_lt hk'))
    have hid2 := (hot_ok ir (drvInp plan) (i + 1)).body body h1 (small_hot hF (Nat.le_of_lt hk'))
    obtain ⟨q1, -, q3⟩ := compiled_dynIds hF
    have hdy := (hot_to_fault ir plan (i := i + 1) (Nat.le_of_lt hk')).2
    obtain ⟨-, inB⟩ := q3 body.toNat (by have := hid.1; unfold proBound at this; omega) (Nat.lt_of_lt_of_le hid2.2 hdy)
    have ltB : body.toNat < (compileX64CodeBuf ir plan).2.size := Nat.lt_of_lt_of_le hid2.2 (Nat.le_trans hdy q1)
    have gJ : Grew (Meter.emit x (meterAt ir plan (i + 1))).cb (emitJmpRelaxFixup (Meter.emit x (meterAt ir plan (i + 1))).cb body) := inferInstance
    have h32 := (wf_compiled hF).sizeLt
    have hbs := h9.bytes.1
    have extM := (gJ.ext (by omega) h8).1.trans h9
    obtain ⟨k, mt, r, hrel, hat, hf, hreg⟩ := X64MeterSim.sim_meter_emit arch a.codeBase (ptid := (mkFixedTargets ir.numSlots).pcTable) (st := st) (β := β)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h6 (wf_compiled hF) extM hF.bytes
      (by rw [eid]; exact LO.lt) (by rw [eid]; exact LO.valid) (by rw [eid, eimg]; exact LO.inside) (by rw [eimg]; exact hF.image) h5 hR (by rw [eimg]; exact hA)
    have hq : Quiet arch.profile.feat st m.1.1 st mt.1 := ⟨hf, rfl, rfl, rfl⟩
    have hI2 := memInv_quiet hq hI
    have run := X64Arch.stepN_oracle_of_machine arch H m.2 r
    rw [eid, eimg] at hat
    by_cases ht : (meterAt ir plan (i + 1)).test = true ∧ st.vm.cu.toInt - β < (meterAt ir plan (i + 1)).paid ∧ st.vm.cu.toInt - β < ((meterAt ir plan (i + 1)).sure : Int)
    · rw [ite_eq_left ht] at hat ⊢
      exact ⟨k, (mt, m.2), run, rfl, hrel, hat, HL, hI2⟩
    · rw [ite_eq_right ht] at hat ⊢
      obtain ⟨m3, r3, v1, v2, v3, v4, -, -⟩ := Trjitt.Backend.X64ColdRepair.sim_jmpRelax (a := arch) (cfg := ir.cfg) (ptid := (mkFixedTargets ir.numSlots).pcTable)
        ⟨hI2, hrel, by rw [eimg]; exact hat⟩ h8 (wf_compiled hF) hF.bytes h9 ltB (compiled_valid hF _ ltB) (by rw [eimg]; exact inB)
      rw [eimg] at v3
      have run2 := run.trans (X64Arch.stepN_oracle_of_machine arch H m.2 r3)
      rcases held_run X hk (m := (m3, m.2)) h1 h2 h3 h4 G (by rw [hpc, (X.start_eq hk).1]) hcold ⟨u1, u2, u3⟩ hfund ⟨v1, v2, v3⟩ (fun g hg => by
        have w : winHostReg g.winSlot ≠ x64Cu := by unfold winHostReg; cases (g.winSlot == 0) <;> cases (g.winSlot == 1) <;> decide
        exact (hW g hg).keep (by rw [v4]; exact hreg _ w) rfl (extMemLayoutEq_refl _)) with ⟨n, st', k', m', hn, t1, t2, G', I'⟩ | o
      · exact .inl ⟨n, st', _, m', hn, t1, run2.trans t2, G', I'⟩
      · exact .inr (Out.before (.refl _) run2 rfl o)

#trjitt_verify_axioms edgeLaws
#trjitt_verify_axioms edge_out
#trjitt_verify_axioms guarded_tail
#trjitt_verify_axioms body_lands

end Trjitt.Backend.X64ProgramSim
