import Trjitt.Backend.X64BlockHead

/-!
# A block of a compiled x86-64 program, from its label to the next one

`compiled_block_run` runs a planned block whose slots are covered by `slot_step`: from the block's
label, a guest that surely runs out of units goes to `oocPureShared`, and any other ends at the label of a branch target, at the label of
the block behind, or at a trap stub.
-/

namespace Trjitt.Backend.X64BlockRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimFused

/-- **The slots of a planned block**, one plain slice of any class `G` the slice loop hands to `emitX64Op`:
    they are laid out behind the block's head, charge exactly the block's cost, and `blockTail` closes the block. -/
theorem planned_layout {ir : PackedIrProg} {G : Frag} (cfgS : CfgSummary) (hir : PackedIrWf ir)
    (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat} (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hG : EmittedByOp G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (meterAt ir (buildMachPlan ir cfgS) i).paid (drvXmm ir (drvInp (buildMachPlan ir cfgS)))))
    (hmeta : ∀ q op, G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (meterAt ir (buildMachPlan ir cfgS) i).paid (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) q op →
      op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu)
    (hslots : ir.numSlots < 2 ^ 23)
    (hs : ((drvInp (buildMachPlan ir cfgS)).block i).slices.isEmpty = true)
    (hal : Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat)
    (hcov : ∀ q, Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat q → q < (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat →
      G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (meterAt ir (buildMachPlan ir cfgS) i).paid (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) q (ir.getSlot q)) :
    ∃ (e : EmitState) (len : Nat), 0 < len ∧
      Slots ir (hotPlan (drvInp (buildMachPlan ir cfgS))) (meterAt ir (buildMachPlan ir cfgS) i).paid false false
        (fun q op => q < ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat ∧ G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (meterAt ir (buildMachPlan ir cfgS) i).paid (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) q op)
        (headSt ir (buildMachPlan ir cfgS) i) ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat 0 e ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat len ∧
      (hot ir (drvInp (buildMachPlan ir cfgS)) (i + 1)).1 = blockTail ir (buildMachPlan ir cfgS) i e ∧ ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat < 2 ^ 31 := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  have hblk := ofPlan_block (buildMachPlan ir cfgS) i hi
  have hm := Array.getElem_mem_toList hi
  have hcv := (buildMachPlan_wf ir cfgS hir hn).blocks_cov _ hm
  obtain ⟨c1, c2⟩ := buildMachPlan_blockMaxCu_eq ir cfgS _ hm
  rw [← getElem!_pos _ i hi] at hcv c1 c2
  rw [c2] at c1
  have eS : (buildMachPlan ir cfgS).blocks[i]!.startPc = ((drvInp (buildMachPlan ir cfgS)).block i).startPc := by
    rw [hblk]; rfl
  have eE : (buildMachPlan ir cfgS).blocks[i]!.endPc = ((drvInp (buildMachPlan ir cfgS)).block i).endPc := by
    rw [hblk]; rfl
  have eC : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu = ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu := by
    rw [hblk]; rfl
  rw [eS, eE] at hal hcov hcv c1
  rw [eC] at c1
  obtain ⟨len, hr, hpos⟩ := run_of_covered (G := G)
    (env := blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (meterAt ir (buildMachPlan ir cfgS) i).paid
      (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) hcv.2.1
      hmeta _ _ 0 (Nat.le_refl _) hal hcov
  have hle := blockCuSum_le_255 ir ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat
    ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat
  replace hpos : 0 < blockCuSum ir ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat
      ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat ∧ 0 < len := hpos hcv.1
  obtain ⟨hp0, hl0⟩ := hpos
  have hcost : ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat = blockCuSum ir
      ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat := by
    rw [c1]; exact toUInt32_toNat_of_lt (by have h1 := hcv.2.1; omega)
  obtain ⟨e, hslots, htail⟩ := block_slots hG hs hr (Nat.le_refl _)
  rw [Nat.zero_add, ← hcost] at hslots
  exact ⟨e, len, hl0, hslots, htail, by have h1 := hcv.2.1; omega⟩

/-- **A block of a compiled program.** The host is at the label of a planned block and the guest at its
    first slot. `β` are the units of `st` beyond those of the guest that runs natively. If that one surely runs out in the block, the host goes to
    `oocPureShared`. Otherwise `st`, which can pay, runs, and either it is at a branch target or at the block's end with the host at the label
    bound to that pc, or it halts at one slot, or a store is refused, with the host at that slot's trap stub.

    `hcov`: every slot the walk from the block's start meets is one `slot_step` covers. `hal`: the walk
    lands on the block's end. `hnext`: the block behind does not clear vector state on entry when it
    follows without a jump. -/
theorem compiled_block_run {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys} {L : X64Site} {top F : Nat} {fast : Bool} {ir : PackedIrProg}
    (cfgS : CfgSummary) (hir : PackedIrWf ir) (hns : ir.numSlots < 2 ^ 23)
    (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat}
    (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hclear : clearAt ir (drvInp (buildMachPlan ir cfgS)) i = 0)
    (hs : ((drvInp (buildMachPlan ir cfgS)).block i).slices.isEmpty = true)
    (hnext : nextPcAt ir (drvInp (buildMachPlan ir cfgS)) i = some (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat →
      clearAt ir (drvInp (buildMachPlan ir cfgS)) (i + 1) = 0)
    (hal : Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat)
    (hcov : ∀ q, Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat q →
      q < (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat →
      BlockOp fast F (drvXmm ir (drvInp (buildMachPlan ir cfgS))) q (ir.getSlot q))
    (X : BlockCtx ver ir L (drvTargets ir (drvInp (buildMachPlan ir cfgS))) (meterAt ir (buildMachPlan ir cfgS) i).paid)
    (hsm : ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat ≤ 2 ^ 27) (hm : MeterSmall (meterAt ir (buildMachPlan ir cfgS) i))
    (I : ImageOk a H ir.cfg (compileX64CodeBuf ir (buildMachPlan ir cfgS)).1
      (compileX64CodeBuf ir (buildMachPlan ir cfgS)).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp (buildMachPlan ir cfgS))) (fixedIds ir (drvInp (buildMachPlan ir cfgS)))
      (dynEnd ir (buildMachPlan ir cfgS)))
    {st : PackedIrState} {ms : X64Arch.MachineState} {g : HostSide} {β : Int}
    (hv : -2 ^ 62 < st.vm.cu.toInt - β ∧ st.vm.cu.toInt - β < 2 ^ 62)
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir (buildMachPlan ir cfgS)).code
      (finalAt ir (buildMachPlan ir cfgS) (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat) (-(meterAt ir (buildMachPlan ir cfgS) i).phi + β)
      (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat st ms.1) :
    ((meterAt ir (buildMachPlan ir cfgS) i).test = true ∧ st.vm.cu.toInt - β < (meterAt ir (buildMachPlan ir cfgS) i).sure ∧
      ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
        HostAt ver ir.cfg a.profile.feat env L top fast F (compileX64 ir (buildMachPlan ir cfgS)).code
          (finalAt ir (buildMachPlan ir cfgS) (ir.numSlots + 5)) ((meterAt ir (buildMachPlan ir cfgS) i).paid + β) st mt.1) ∨
    ∃ (n : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), GPath ir sys n st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      ((∃ pc' c, ((∃ q, BranchTo q pc' (ir.getSlot q)) ∨ pc' = (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat) ∧
          Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir (buildMachPlan ir cfgS)).code
            (finalAt ir (buildMachPlan ir cfgS) (jumpId ir pc')) ((meterAt ir (buildMachPlan ir cfgS) i).paid - n + β) c pc' st' mt.1) ∨
        RunHalt a H ir.cfg L top (sExit ir (drvInp (buildMachPlan ir cfgS))) (compileX64CodeBuf ir (buildMachPlan ir cfgS)).1
          (compileX64CodeBuf ir (buildMachPlan ir cfgS)).2 (mkFixedTargets ir.numSlots).pcTable ir β st' mt g ∨
        RunLost a H ir.cfg L top (sExit ir (drvInp (buildMachPlan ir cfgS))) (compileX64CodeBuf ir (buildMachPlan ir cfgS)).1
          (compileX64CodeBuf ir (buildMachPlan ir cfgS)).2 (mkFixedTargets ir.numSlots).pcTable ir β st' mt g) := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  have hsw := planned_starts ir cfgS hir hn
  have hi' : i < (drvInp (buildMachPlan ir cfgS)).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hblk := ofPlan_block (buildMachPlan ir cfgS) i hi
  have eS : (buildMachPlan ir cfgS).blocks[i]!.startPc = ((drvInp (buildMachPlan ir cfgS)).block i).startPc := by rw [hblk]; rfl
  have eE : (buildMachPlan ir cfgS).blocks[i]!.endPc = ((drvInp (buildMachPlan ir cfgS)).block i).endPc := by rw [hblk]; rfl
  have eC : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu = ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu := by rw [hblk]; rfl
  obtain ⟨e, len, hl0, hslots, htail, -⟩ := planned_layout (G := blockFrag fast F) cfgS hir h hi
    (blockFrag_emitted rfl) (fun _ _ h => ⟨(BlockOp.meta h).1, (BlockOp.meta h).2.1⟩) hns hs hal hcov
  rw [eE] at hnext
  rw [eS, eC] at C
  rw [eE]
  have wt : Walk (fixedIds ir (drvInp (buildMachPlan ir cfgS))) e
      (hot ir (drvInp (buildMachPlan ir cfgS)) (i + 1)).1 := by rw [htail]; unfold blockTail; infer_instance
  rw [← door_label h hsw hi' hclear] at C
  have hc : (meterAt ir (buildMachPlan ir cfgS) i).paid.natAbs + ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat < 2 ^ 30 := by
    obtain ⟨m1, m2, -⟩ := hm
    have hp : (meterAt ir (buildMachPlan ir cfgS) i).paid = (meterAt ir (buildMachPlan ir cfgS) i).charge - (meterAt ir (buildMachPlan ir cfgS) i).phi := rfl
    omega
  obtain ⟨k0, m0, r0, -, C0⟩ := head_run h hsw hi' hm ((hslots.walk _).trans wt) hv C.host
  split at C0
  · rename_i hd
    exact .inl ⟨hd.1, hd.2.2, k0, m0, r0, C0⟩
  · obtain ⟨n, st', mt, k, p1, p2, p3⟩ := slots_run (g := g) h hsw hi' hnext X hc I hl0 hslots inferInstance htail
      ⟨C.pc, C.cold, C.fund, C0.rel, C0.at_, C0.inv⟩
    exact .inr ⟨n, st', mt, _, p1, (X64Arch.stepN_oracle_of_machine a H g r0).trans p2, p3⟩

#trjitt_verify_axioms planned_layout
#trjitt_verify_axioms compiled_block_run

end Trjitt.Backend.X64BlockRun
