import Trjitt.Backend.X64BlockEntry
import Trjitt.Backend.X64IdCount
import Trjitt.Backend.X64DriverInstance
import Trjitt.Backend.X64MeterScan

/-!
# `compiled_block_run` applies to a compiled program

The planner-side hypotheses of `compiled_block_run` hold for block 0 of the verified program of
`X64DriverInstance` (`mov64 r0, 7; add64 r0, r1; ja +1`), and `DriverFits.of_planned_code` gives its
`DriverFits`. What is left to the caller is the host side: `BlockCtx`, `ImageOk` and the entry state.
`coveredBlock_compiled` is the same block as a trace of the machine, and `trace` its instance.
-/

namespace Trjitt.Backend.X64DriverTotal

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64Proofs Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64BlockRun Trjitt.Backend.MachPlanSliceProofs

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The selector's walk ends at the unconditional jump of the trace. -/
theorem run_last_ja {ir : PackedIrProg} {env : SliceEnv} {frag : Frag} {pc cu pcJ cuJ len : Nat} {off : Int16}
    (hr : Run frag ir env pc cu pcJ cuJ len)
    (hop : ir.getSlot pcJ = .ja off) (hl : pcJ < env.endPc) (he : env.endPc ≤ pcJ + 1) :
    ∀ l f, env.endPc - pc < f → blockEndsUnconditional.go ir env.endPc pc l f = pcJ := by
  induction hr with
  | nil pc cu =>
    intro l f hf
    obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 := ⟨f - 2, by omega⟩
    rw [blockEndsUnconditional.go, ite_eq_right (Nat.not_le.mpr hl)]
    dsimp only
    rw [hop, show opSlotAdvance (.ja off) = 1 from rfl, blockEndsUnconditional.go]
    exact ite_eq_left he
  | @cons pc cu pcJ cuJ len hlt _ _ _ ih =>
    intro l f hf
    obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
    rw [blockEndsUnconditional.go, ite_eq_right (Nat.not_le.mpr hlt)]
    dsimp only
    rw [opSlotAdvance_eq_slotSpan]
    exact ih hop hl he _ _ (by have := slotSpan_pos (ir.getSlot pc); omega)

#trjitt_verify_axioms run_last_ja

/-- **A funded entry into a covered block of a planned program**, for a guest its meter does not send away: `coveredBlock_trace_compiled` at the
    driver's own state, kind, routes and target ids for block `i`. Control starts at the offset the final table binds to the block's pc, with the units
    the meter holds there, and ends at the one it binds to the jump's target. What remains are facts about the block (no vector state to clear, covered
    slots ending in `ja`) and the size of the program. -/
theorem coveredBlock_compiled (a : X64Arch) (base : Addr) (L : X64Site)
    (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir) (h : DriverFits ir (buildMachPlan ir cfg)) {i : Nat}
    (hi : i < (buildMachPlan ir cfg).blocks.size) (hm : MeterSmall (meterAt ir (buildMachPlan ir cfg) i)) {pcJ cuJ len : Nat} {off : Int16}
    (sys : SyscallHandler) {entry : PackedIrState → X64Arch.MachineState → Prop} {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    (hclear : clearAt ir (drvInp (buildMachPlan ir cfg)) i = 0)
    (hpro : proIdAt ir (drvInp (buildMachPlan ir cfg)) i = none)
    (hs : ((drvInp (buildMachPlan ir cfg)).block i).slices.isEmpty = true)
    (hrun : Run (coveredIn (buildMachPlan ir cfg)) ir
      (blockEnv (hotPlan (drvInp (buildMachPlan ir cfg)))
        ((drvInp (buildMachPlan ir cfg)).block i) (meterAt ir (buildMachPlan ir cfg) i).paid (drvXmm ir (drvInp (buildMachPlan ir cfg))))
      (buildMachPlan ir cfg).blocks[i]!.startPc.toNat 0 pcJ cuJ len)
    (hja : ir.getSlot pcJ = .ja off) (hpcJ : pcJ < (buildMachPlan ir cfg).blocks[i]!.endPc.toNat)
    (hend : (buildMachPlan ir cfg).blocks[i]!.endPc.toNat ≤ pcJ + 1)
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hpc : st.vm.pc = (buildMachPlan ir cfg).blocks[i]!.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hfund : ((len + 1 : Nat) : Int) ≤ st.vm.cu.toInt) (hsmall : st.vm.cu.toInt < 2 ^ 62)
    (hstay : ¬ ((meterAt ir (buildMachPlan ir cfg) i).test = true ∧ st.vm.cu.toInt < (meterAt ir (buildMachPlan ir cfg) i).paid ∧
      st.vm.cu.toInt < ((meterAt ir (buildMachPlan ir cfg) i).sure : Int)))
    (hrel : X64Boundary ms.1 st (-(meterAt ir (buildMachPlan ir cfg) i).phi))
    (hat : X64At a.profile.feat base (compileX64 ir (buildMachPlan ir cfg)).code
      (finalAt ir (buildMachPlan ir cfg) (buildMachPlan ir cfg).blocks[i]!.startPc.toNat) ms.1)
    (hI : Inv a.profile.feat L st ms.1)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState),
      st'.vm.pc = jumpTargetPc pcJ off → st'.coldMidBlock = false →
      X64Boundary mt.1 st' ((meterAt ir (buildMachPlan ir cfg) i).paid - ((len + 1 : Nat) : Int)) →
      X64At a.profile.feat base (compileX64 ir (buildMachPlan ir cfg)).code
        (finalAt ir (buildMachPlan ir cfg) (jumpId ir (jumpTargetPc pcJ off))) mt.1 →
      Inv a.profile.feat L st' mt.1 → entry st' mt) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      CfgTrace a.machine (BndOff ((meterAt ir (buildMachPlan ir cfg) i).paid - ((len + 1 : Nat) : Int))) ir (buildMachPlan ir cfg) sys entry halt
        (len + 1) st mt := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  have hsw := planned_starts ir cfg hir hn
  have hi' : i < (drvInp (buildMachPlan ir cfg)).headers.size := by
    rw [ofPlan_headers_size]; exact hi
  have hblk := ofPlan_block (buildMachPlan ir cfg) i hi
  have eS : ((drvInp (buildMachPlan ir cfg)).block i).startPc =
      (buildMachPlan ir cfg).blocks[i]!.startPc := by rw [hblk]; rfl
  have eE : ((drvInp (buildMachPlan ir cfg)).block i).endPc =
      (buildMachPlan ir cfg).blocks[i]!.endPc := by rw [hblk]; rfl
  have hcov := (buildMachPlan_wf ir cfg hir hn).blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hcov
  generalize buildMachPlan ir cfg = plan at *
  have LB := compiled_block h hsw hi'
  have LO := compiled_oocPureShared h
  have hl := labelSt_eq ir (drvInp plan) hclear hpro
  rw [hl] at LB
  have hTe : (est ir (drvInp plan) i).targets = drvTargets ir (drvInp plan) :=
    (walk_blockIn ir _ 0 i _).targets.trans (hot_ok ir _ i).targets
  have hT : ((est ir (drvInp plan) i).markTargetHere ((drvInp plan).block i).startPc).targets = drvTargets ir (drvInp plan) := by
    rw [markTargetHere_targets]; exact hTe
  have hJ := compiled_jump h (jumpTargetPc pcJ off)
  have hId := jumpId_eq h hTe (jumpTargetPc pcJ off)
  have hB := compiled_bound h hsw hi' (jumpTargetPc pcJ off)
  rw [hl] at hB
  have ed : doorSt ir (drvInp plan) i = ((est ir (drvInp plan) i).markTargetHere ((drvInp plan).block i).startPc).withCb
      fun b => b.markPc ((drvInp plan).block i).startPc.toNat := by
    unfold doorSt blockOpen
    dsimp only
    rw [show blockHead ir (hotPlan (drvInp plan)) (est ir (drvInp plan) i) (clearAt ir (drvInp plan) i)
      ((drvInp plan).block i).startPc (proIdAt ir (drvInp plan) i) =
      est ir (drvInp plan) i from hl, hclear]
    rfl
  have look := door_looksBack h hsw hi'
  rw [ed] at look
  have eid : (est ir (drvInp plan) i).targets.oocPureShared.toNat = ir.numSlots + 5 := by
    rw [hTe]; exact toUInt32_toNat_of_lt (by unfold fixedIds at hf; omega)
  obtain ⟨m1, m2, m3⟩ := hm
  have hp : (meterAt ir plan i).paid = (meterAt ir plan i).charge - (meterAt ir plan i).phi := rfl
  have hext : X64Ext (emitX64Block ir (hotPlan (drvInp plan)) (est ir (drvInp plan) i) i ((drvInp plan).block i)
      (nextPcAt ir (drvInp plan) i) (meterAt ir plan i)
      (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1)
      (drvXmm ir (drvInp plan))).cb (compileX64CodeBuf ir plan).1 := by
    have no : invertedPc ir plan i = none := by
      cases sel : invertedPc ir plan i with
      | none => rfl
      | some q =>
        have src := inverted_source sel
        dsimp only at src
        rw [Array.isEmpty_iff.mp hs] at src
        have e : q = blockEndsUnconditional.go ir ((drvInp plan).block i).endPc.toNat
            ((drvInp plan).block i).startPc.toNat ((drvInp plan).block i).startPc.toNat
            (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1) := src
        rw [← eS] at hrun
        rw [← eE] at hpcJ hend
        have endJ := run_last_ja hrun hja hpcJ hend ((drvInp plan).block i).startPc.toNat _ (Nat.lt_succ_self _)
        obtain ⟨_, -, -, -, -, -, -, ht⟩ := X64Inverted.invertAt_spec sel
        rw [e.trans endJ, hja] at ht
        contradiction
    rw [← hpro]
    have he := LB.ext
    change X64Ext (emitX64Block ir (hotPlan (drvInp plan)) (est ir (drvInp plan) i) i ((drvInp plan).block i)
      (nextPcAt ir (drvInp plan) i) (meterAt ir plan i)
      (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1)
      (drvXmm ir (drvInp plan)) (proIdAt ir (drvInp plan) i) true).cb _ at he
    unfold invertedPc at no
    unfold emitX64Block at he ⊢
    rw [no] at he
    exact he
  rw [← eS] at hrun hpc hat
  rw [← eE] at hpcJ hend
  refine coveredBlock_trace_compiled a base L ir (hotPlan (drvInp plan)) plan (est ir (drvInp plan) i) i
    ((drvInp plan).block i) (nextPcAt ir (drvInp plan) i) (meterAt ir plan i) (kindAt ir (drvInp plan) i)
    (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1)
    (drvXmm ir (drvInp plan)) sys hclear hs hrun hja hpcJ hend
    (by rw [eE] at hpcJ; omega) (by omega) (by omega) (by omega) (by omega) LB.wf (wf_compiled h) hext h.bytes h.image
    (by rw [eid]; exact LO.lt) (by rw [eid]; exact LO.valid) (by rw [eid]; exact LO.inside) ?_
    (by rw [hId]; exact hJ.1) (by rw [hId]; exact hJ.2.1) ?_ (by rw [hId]; exact hJ.2.2)
    hpc hcold hfund hstay (by omega) (by omega) (by omega) (by omega) hrel (by rw [← LB.offset]; exact hat) hI (by rw [hId]; exact hentry)
  · rw [compileX64_code ir plan]; exact look
  · have P := placed_block h hsw hi'
    have w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (headSt ir plan i) := inferInstance
    have es : meterState (est ir (drvInp plan) i) ((drvInp plan).block i) (meterAt ir plan i) = headSt ir plan i := by
      show Meter.emit _ _ = Meter.emit _ _
      rw [ed]
    rw [es, hTe, P.boundOffset_at w0 (walk_behind h hi')]
    exact (P.jump _).bound

#trjitt_verify_axioms coveredBlock_compiled

end Trjitt.Backend.X64DriverTotal

namespace Trjitt.Backend.X64DriverTotal.Covered

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64Rel Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Tactics.FrameSpec Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.MachPlanSliceProofs

theorem next0 : nextPcAt ir (drvInp plan) 0 ≠ some 3 := by decide +kernel

theorem strides0 : Strides ir 0 3 := by
  obtain ⟨_, _, _, _, _, _, _, h0, h1, h2⟩ := shape
  exact .one (by rw [h0]; rfl) (.one (by rw [h1]; rfl) (.one (by rw [h2]; rfl) (.refl 3)))

/-- Each slot of block 0 is one `slot_step` covers. -/
theorem covered0 {F : Nat} (xmm : X64Xmm.Plan) (q : Nat) (hq : q < 3) : BlockOp false F xmm q (ir.getSlot q) := by
  obtain ⟨_, _, _, _, _, _, _, h0, h1, h2⟩ := shape
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · rw [h0]
    exact .run (.alu (.imm64 .mov 0 7 trivial) (fun _ h => by cases h)) trivial
  · rw [h1]
    exact .run (.alu (.reg64 .add 0 1 trivial) (fun src h => by cases h; decide)) trivial
  · rw [h2]; exact .ja 1

/-- **Every planner-side hypothesis of `compiled_block_run` at once**, for block 0. -/
theorem ready0 :
    DriverFits ir plan ∧ clearAt ir (drvInp plan) 0 = 0 ∧
    ((drvInp plan).block 0).slices.isEmpty = true ∧
    (nextPcAt ir (drvInp plan) 0 = some plan.blocks[0]!.endPc.toNat → clearAt ir (drvInp plan) 1 = 0) ∧
    Strides ir plan.blocks[0]!.startPc.toNat plan.blocks[0]!.endPc.toNat ∧
    (∀ q, Strides ir plan.blocks[0]!.startPc.toNat q → q < plan.blocks[0]!.endPc.toNat →
      BlockOp false 0 (drvXmm ir (drvInp plan)) q (ir.getSlot q)) ∧
    plan.blocks[0]!.blockMaxCu.toNat = 3 ∧ MeterSmall (meterAt ir plan 0) := by
  obtain ⟨_, s0, e0, c0, _⟩ := shape
  obtain ⟨b1, _, b3, _⟩ := block0
  rw [s0, e0]
  have hpos : ∀ j, j < (drvInp plan).headers.size → 0 < (drvInp plan).headers[j]!.blockMaxCu.toNat := by decide +kernel
  have hM := X64MeterCheck.checked_ok ir (drvInp plan).headers (drvHasPro ir (drvInp plan)) hpos
  have h0 : 0 < (drvInp plan).headers.size := by decide +kernel
  have hle : (drvInp plan).headers[0]!.blockMaxCu.toNat ≤ 2 ^ 27 := by decide +kernel
  have hsur : (meterAt ir plan 0).sure ≤ (drvInp plan).headers[0]!.blockMaxCu.toNat := by
    have hs1 := X64MeterCheck.scan_sure_le (ir := ir) (endPc := (drvInp plan).headers[0]!.endPc.toNat)
      ((drvInp plan).headers[0]!.endPc.toNat - (drvInp plan).headers[0]!.startPc.toNat + 1)
      (drvInp plan).headers[0]!.startPc.toNat 0 (fun q _ hq => by
        have he0 : (drvInp plan).headers[0]!.endPc.toNat = 3 := by decide +kernel
        rw [he0] at hq
        obtain ⟨_, _, _, _, _, _, _, ho0, ho1, ho2⟩ := shape
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
        · rw [ho0]; rfl
        · rw [ho1]; rfl
        · rw [ho2]; rfl)
    have hlt0 : (drvInp plan).headers[0]!.startPc.toNat < (drvInp plan).headers[0]!.endPc.toNat := by decide +kernel
    have hcs : blockCuSum ir (drvInp plan).headers[0]!.startPc.toNat (drvInp plan).headers[0]!.endPc.toNat =
        (drvInp plan).headers[0]!.blockMaxCu.toNat := by decide +kernel
    have hs2 := hs1.resolve_right (by omega)
    rw [Nat.zero_add, hcs] at hs2
    exact (hM.block 0 h0).sure_eq ▸ hs2
  exact ⟨fits, b1, b3, fun h => absurd h next0, strides0,
    fun q _ hq => covered0 _ q hq, c0, X64MeterCheck.meterSmall_of (hM.block 0 h0) hle hsur⟩

#trjitt_verify_axioms ready0

/-- What the plan of the meter has for block 0: nothing to pay and no test. -/
theorem meter0 : (meterAt ir plan 0).phi = 0 ∧ (meterAt ir plan 0).charge = 0 ∧ (meterAt ir plan 0).test = false := by decide +kernel

open ZellicX86 in
/-- **`coveredBlock_compiled` applies to this program**: from a funded state at the image offset of pc 0, the machine runs block 0 to the image offset of
    pc 4. Block 0 has no meter instruction, so the meter holds three units too many there. No premise about the program, its plan or the driver is left;
    what remains is the state relation at entry and what the caller wants at the exit. -/
theorem trace (a : X64Arch) (base : Addr) (L : X64Site) (sys : SyscallHandler)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    {st : PackedIrState} {ms : X64Arch.MachineState} (hpc : st.vm.pc = 0)
    (hcold : st.coldMidBlock = false) (hfund : 3 ≤ st.vm.cu.toInt) (hsmall : st.vm.cu.toInt < 2 ^ 62)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (compileX64 ir plan).code (finalAt ir plan 0) ms.1)
    (hI : Inv a.profile.feat L st ms.1)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState),
      st'.vm.pc = 4 → st'.coldMidBlock = false → X64Boundary mt.1 st' (-3) →
      X64At a.profile.feat base (compileX64 ir plan).code (finalAt ir plan 4) mt.1 →
      Inv a.profile.feat L st' mt.1 → entry st' mt) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      CfgTraceSim.CfgTrace a.machine (X64LayoutProofs.BndOff (-3)) ir plan sys entry halt 3 st mt := by
  obtain ⟨s1, s2, s3, s4, s5, _, _, o0, o1, o2⟩ := shape
  obtain ⟨b1, b2, b3, e0, e1, e2⟩ := block0
  obtain ⟨m0, m1, m2⟩ := meter0
  have hp : (meterAt ir plan 0).paid = 0 := by show (meterAt ir plan 0).charge - (meterAt ir plan 0).phi = 0; omega
  have hid : jumpId ir 4 = 4 := by unfold jumpId; rw [s5]; rfl
  have run1 : Run (coveredIn plan) ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0)
      (meterAt ir plan 0).paid (drvXmm ir (drvInp plan))) 1 1 2 2 1 := by
    have h := Run.cons (frag := coveredIn plan) (ir := ir)
      (env := blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0) (meterAt ir plan 0).paid (drvXmm ir (drvInp plan)))
      (pc := 1) (cu := 1) (pcEnd := 2) (cuEnd := 2) (len := 0)
      (by change 1 < ((drvInp plan).block 0).endPc.toNat; rw [e2]; decide) (by rw [s5]; decide)
      ⟨by rw [o1]; exact .alu64Reg .add 0 1 trivial trivial, e1⟩
    rw [o1] at h
    exact h (.nil 2 2)
  have run0 : Run (coveredIn plan) ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0)
      (meterAt ir plan 0).paid (drvXmm ir (drvInp plan))) 0 0 2 2 2 := by
    have h := Run.cons (frag := coveredIn plan) (ir := ir)
      (env := blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block 0) (meterAt ir plan 0).paid (drvXmm ir (drvInp plan)))
      (pc := 0) (cu := 0) (pcEnd := 2) (cuEnd := 2) (len := 1)
      (by change 0 < ((drvInp plan).block 0).endPc.toNat; rw [e2]; decide) (by rw [s5]; decide)
      ⟨by rw [o0]; exact .mov64Imm 0 7, e0⟩
    rw [o0] at h
    exact h run1
  have h := coveredBlock_compiled a base L ir cfg wf fits (i := 0) (by
      change 0 < plan.blocks.size; rw [s1]; decide) ready0.2.2.2.2.2.2.2
    (pcJ := 2) (cuJ := 2) (len := 2) (off := 1) sys (entry := entry) (halt := halt) (st := st)
    (ms := ms) b1 b2 b3
    (by change Run _ _ _ plan.blocks[0]!.startPc.toNat 0 2 2 2; rw [s2]; exact run0) o2
    (by change 2 < plan.blocks[0]!.endPc.toNat; rw [s3]; decide)
    (by change plan.blocks[0]!.endPc.toNat ≤ 3; rw [s3]; decide)
    (by change _ = plan.blocks[0]!.startPc.toNat; rw [s2]; exact hpc) hcold hfund hsmall
    (by change ¬ ((meterAt ir plan 0).test = true ∧ _); rw [m2]; exact fun h => Bool.noConfusion h.1)
    (by change X64Boundary ms.1 st (-(meterAt ir plan 0).phi); rw [m0]; exact hrel)
    (by
      change X64At _ _ (compileX64 ir plan).code
        (finalAt ir plan plan.blocks[0]!.startPc.toNat) _
      rw [s2]; exact hat) hI
    (fun st' mt h1 h2 h3 h4 h5 => hentry st' mt h1 h2
      (by change X64Boundary mt.1 st' ((meterAt ir plan 0).paid - 3) at h3; rw [hp] at h3; exact h3)
      (by
        change X64At _ _ (compileX64 ir plan).code (finalAt ir plan (jumpId ir 4)) _ at h4
        rw [hid] at h4; exact h4) h5)
  change ∃ k mt, _ ∧ CfgTraceSim.CfgTrace _ (X64LayoutProofs.BndOff ((meterAt ir plan 0).paid - 3)) _ _ _ _ _ 3 _ _ at h
  rw [hp] at h
  exact h

#trjitt_verify_axioms trace

end Trjitt.Backend.X64DriverTotal.Covered
