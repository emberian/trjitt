import Trjitt.Backend.X64BlockFunded

/-!
# A block of a compiled x86-64 program, from its label to the next one

`compiled_block_run` runs a planned block whose slots are covered by `slot_step`: from the block's
label, an underfunded entry goes to the label of the block's cold descriptor, and a funded one ends at
the label of a branch target, at the label of the block behind, or at a trap stub with the guest halted.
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
    they are laid out behind the block's debit, charge exactly the block's cost, and `blockTail` closes the
    block. The debit goes to the cold descriptor `j` when the guest cannot pay. -/
theorem planned_layout {ir : PackedIrProg} {G : Frag} (cfgS : CfgSummary) (hir : PackedIrWf ir)
    (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat} (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hG : EmittedByOp G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (drvXmm ir (drvInp (buildMachPlan ir cfgS)))))
    (hmeta : ∀ q op, G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) q op →
      op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu ∧ op.maxCu ≤ op.slotSpan)
    (hclear : clearAt ir (drvInp (buildMachPlan ir cfgS)) i = 0)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfgS)).block i) (kindAt ir (drvInp (buildMachPlan ir cfgS)) i)
      (if childOocAt ir (drvInp (buildMachPlan ir cfgS)) i == 0xffffffff then none else childAt (drvInp (buildMachPlan ir cfgS)) i) = none)
    (hs : ((drvInp (buildMachPlan ir cfgS)).block i).slices.isEmpty = true)
    (hal : Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat)
    (hcov : ∀ q, Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat q → q < (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat →
      G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) q (ir.getSlot q)) :
    ∃ (j : Nat) (e : EmitState) (len : Nat), j < (buildMachPlan ir cfgS).coldOocDescs.size ∧
      (buildMachPlan ir cfgS).coldOocDescs[j]! = X64Stream.header (buildMachPlan ir cfgS).blocks[i]! ∧ 0 < len ∧
      Slots ir (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat false false
        (fun q op => q < ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat ∧ G ir (blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i) (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) q op)
        (blockDebit ir (buildMachPlan ir cfgS) i (oocId ir (drvInp (buildMachPlan ir cfgS)) j)) ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat 0 e ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat len ∧
      (hot ir (drvInp (buildMachPlan ir cfgS)) (i + 1)).1 = blockTail ir (buildMachPlan ir cfgS) i e ∧ ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat ≤ ir.numSlots := by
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
  have hooc := planned_ooc ir cfgS hir h hi
  rw [eS, eE] at hal hcov hcv c1
  rw [eC] at c1 hooc
  obtain ⟨len, hr, hle, hpos⟩ := run_of_covered (G := G)
    (env := blockEnv (hotPlan (drvInp (buildMachPlan ir cfgS))) ((drvInp (buildMachPlan ir cfgS)).block i)
      (drvXmm ir (drvInp (buildMachPlan ir cfgS)))) hcv.2.1
      hmeta _ _ 0 (Nat.le_refl _) hal hcov
  replace hle : blockCuSum ir ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat
      ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat + ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat ≤
      ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat := hle
  replace hpos : 0 < blockCuSum ir ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat
      ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat ∧ 0 < len := hpos hcv.1
  obtain ⟨hp0, hl0⟩ := hpos
  have hcost : ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat = blockCuSum ir
      ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat := by
    rw [c1]; exact toUInt32_toNat_of_lt (by have h1 := hcv.2.1; omega)
  obtain ⟨j, hj, hoj, hdesc⟩ := hooc (by omega)
  obtain ⟨e, hslots, htail⟩ := block_slots hG hclear hoj hord hs (by omega) hr (Nat.le_refl _)
  rw [Nat.zero_add, ← hcost] at hslots
  exact ⟨j, e, len, hj, hdesc, hl0, hslots, htail, by have h1 := hcv.2.1; omega⟩

/-- **A block of a compiled program.** The host is at the label of a planned block and the guest at its
    first slot. If the guest cannot pay for the whole block, the host takes the debit and goes to the
    label of the block's cold descriptor. Otherwise the guest runs, and either it is at a branch target or
    at the block's end with the host at the label bound to that pc and no debit held, or it halts at one
    slot with the host at that slot's trap stub.

    `hcov`: every slot the walk from the block's start meets is one `slot_step` covers. `hal`: the walk
    lands on the block's end. `hnext`: the block behind does not clear vector state on entry when it
    follows without a jump. -/
theorem compiled_block_run {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys} {L : X64Site} {top F : Nat} {fast : Bool} {ir : PackedIrProg}
    (cfgS : CfgSummary) (hir : PackedIrWf ir) (h : DriverFits ir (buildMachPlan ir cfgS)) {i : Nat}
    (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hclear : clearAt ir (drvInp (buildMachPlan ir cfgS)) i = 0)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfgS)).block i)
      (kindAt ir (drvInp (buildMachPlan ir cfgS)) i)
      (if childOocAt ir (drvInp (buildMachPlan ir cfgS)) i == 0xffffffff then none
        else childAt (drvInp (buildMachPlan ir cfgS)) i) = none)
    (hs : ((drvInp (buildMachPlan ir cfgS)).block i).slices.isEmpty = true)
    (hnext : nextPcAt (drvInp (buildMachPlan ir cfgS)) i = some (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat →
      clearAt ir (drvInp (buildMachPlan ir cfgS)) (i + 1) = 0)
    (hal : Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat)
    (hcov : ∀ q, Strides ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat q →
      q < (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat →
      BlockOp fast F (drvXmm ir (drvInp (buildMachPlan ir cfgS))) q (ir.getSlot q))
    (X : BlockCtx ver ir L (drvTargets ir (drvInp (buildMachPlan ir cfgS)))
      (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (I : ImageOk a H ir.cfg (compileX64CodeBuf ir (buildMachPlan ir cfgS)).1
      (compileX64CodeBuf ir (buildMachPlan ir cfgS)).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp (buildMachPlan ir cfgS))) (fixedIds ir (drvInp (buildMachPlan ir cfgS)))
      (dynEnd ir (buildMachPlan ir cfgS)))
    {st : PackedIrState} {ms : X64Arch.MachineState} {g : HostSide}
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir (buildMachPlan ir cfgS)).code
      (finalAt ir (buildMachPlan ir cfgS) (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat) 0
      (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat st ms.1) :
    (st.vm.cu.toInt < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat ∧
      ∃ (j : Nat) (mt : X64Arch.MachineState), j < (buildMachPlan ir cfgS).coldOocDescs.size ∧
        (buildMachPlan ir cfgS).coldOocDescs[j]! = X64Stream.header (buildMachPlan ir cfgS).blocks[i]! ∧
        StepN a.machine 2 ms mt ∧
        X64Boundary mt.1 st (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat ∧
        X64At a.profile.feat env.code.base (compileX64 ir (buildMachPlan ir cfgS)).code
          (finalAt ir (buildMachPlan ir cfgS) (oocId ir (drvInp (buildMachPlan ir cfgS)) j).toNat) mt.1 ∧
        RunInv ver ir.cfg a.profile.feat env L top fast F st mt.1) ∨
    ∃ (n : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), GPath ir sys n st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      ((∃ pc', ((∃ q, BranchTo q pc' (ir.getSlot q)) ∨ pc' = (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat) ∧
          Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir (buildMachPlan ir cfgS)).code
            (finalAt ir (buildMachPlan ir cfgS) (jumpId ir pc')) 0 pc' st' mt.1) ∨
        RunHalt a H ir.cfg L top (sExit ir (drvInp (buildMachPlan ir cfgS))) (compileX64CodeBuf ir (buildMachPlan ir cfgS)).1
          (compileX64CodeBuf ir (buildMachPlan ir cfgS)).2 (mkFixedTargets ir.numSlots).pcTable ir st' mt g) := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  have hsw := planned_starts ir cfgS hir hn
  have hi' : i < (drvInp (buildMachPlan ir cfgS)).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hblk := ofPlan_block (buildMachPlan ir cfgS) i hi
  have eS : (buildMachPlan ir cfgS).blocks[i]!.startPc = ((drvInp (buildMachPlan ir cfgS)).block i).startPc := by rw [hblk]; rfl
  have eE : (buildMachPlan ir cfgS).blocks[i]!.endPc = ((drvInp (buildMachPlan ir cfgS)).block i).endPc := by rw [hblk]; rfl
  have eC : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu = ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu := by rw [hblk]; rfl
  obtain ⟨j, e, len, hj, hdesc, hl0, hslots, htail, -⟩ := planned_layout (G := blockFrag fast F) cfgS hir h hi
    (blockFrag_emitted rfl) (fun _ _ h => BlockOp.meta h) hclear hord hs hal hcov
  rw [eE] at hnext
  rw [eS] at C
  rw [eC] at X
  rw [eC, eE]
  have wt : Walk (fixedIds ir (drvInp (buildMachPlan ir cfgS))) e
      (hot ir (drvInp (buildMachPlan ir cfgS)) (i + 1)).1 := by rw [htail]; unfold blockTail; infer_instance
  obtain ⟨m0, r0, hI, hd⟩ := debit_run h hsw hi' hj X.bmax ((hslots.walk _).trans wt) C
  rcases hd with ⟨hu, d1, d2⟩ | C0
  · exact .inl ⟨hu, j, m0, hj, hdesc, r0, d1, d2, hI⟩
  · obtain ⟨n, st', mt, k, p1, p2, p3⟩ := funded_run (g := g) h hsw hi' hnext X I hl0 hslots inferInstance htail C0
    exact .inr ⟨n, st', mt, _, p1, (X64Arch.stepN_oracle_of_machine a H g r0).trans p2, p3⟩

#trjitt_verify_axioms planned_layout
#trjitt_verify_axioms compiled_block_run

end Trjitt.Backend.X64BlockRun
