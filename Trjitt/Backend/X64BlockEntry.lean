import Trjitt.Backend.X64BlockChain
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
    (hnorm : invertedPc ir (buildMachPlan ir cfgS) i = none)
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
  obtain ⟨e, hslots, htail⟩ := block_slots hnorm hG hs hr (Nat.le_refl _)
  rw [Nat.zero_add, ← hcost] at hslots
  exact ⟨e, len, hl0, hslots, htail, by have h1 := hcv.2.1; omega⟩

theorem GPath.snoc {ir : PackedIrProg} {sys : SyscallHandler} {n u : Nat} {s t v : PackedIrState}
    (p : GPath ir sys n s t) (step : Took ir sys u t v) : GPath ir sys (n + u) s v := by
  induction p with
  | refl => exact .step step (.refl _)
  | step h _ ih =>
    rw [Nat.add_right_comm]
    exact .step h (ih step)

/-- Run the possibly empty ordinary prefix and then the single redirected
    slot. Both successor PCs are interpreted in the completed image. -/
theorem inverted_slots_run {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys} {L : X64Site} {top F : Nat} {fast : Bool} {ir : PackedIrProg}
    {p : MachPlan} (h : DriverFits ir p) (hsw : StartsWf ir (drvInp p)) {i : Nat}
    (hi : i < (drvInp p).headers.size)
    {q : Nat} (sel : invertedPc ir p i = some q) (empty : ((drvInp p).block i).slices.isEmpty = true)
    (hn : ((drvInp p).block i).endPc.toNat ≤ ir.numSlots)
    (hs : Strides ir ((drvInp p).block i).startPc.toNat ((drvInp p).block i).endPc.toNat)
    (cost : blockCuSum ir ((drvInp p).block i).startPc.toNat ((drvInp p).block i).endPc.toNat =
      ((drvInp p).block i).blockMaxCu.toNat)
    (cov : ∀ r, Strides ir ((drvInp p).block i).startPc.toNat r → r < ((drvInp p).block i).endPc.toNat →
      BlockOp fast F (drvXmm ir (drvInp p)) r (ir.getSlot r))
    (X : BlockCtx ver ir L (drvTargets ir (drvInp p)) (meterAt ir p i).paid)
    (hc : (meterAt ir p i).paid.natAbs + ((drvInp p).block i).blockMaxCu.toNat < 2 ^ 30)
    (I : ImageOk a H ir.cfg (compileX64CodeBuf ir p).1 (compileX64CodeBuf ir p).2
      (mkFixedTargets ir.numSlots).pcTable (drvTargets ir (drvInp p)) (fixedIds ir (drvInp p)) (dynEnd ir p))
    {st : PackedIrState} {ms : X64Arch.MachineState} {g : HostSide} {β : Int}
    (C : Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir p).code
      (x64RemapOff (compileX64CodeBuf ir p).1 (compileX64CodeBuf ir p).2 (headSt ir p i).cb.bytes.size)
      ((meterAt ir p i).paid + β) ((drvInp p).block i).blockMaxCu.toNat ((drvInp p).block i).startPc.toNat st ms.1) :
    ∃ (n : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), GPath ir sys n st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      ((∃ pc' c, ((∃ q, BranchTo q pc' (ir.getSlot q)) ∨ pc' = ((drvInp p).block i).endPc.toNat) ∧
          Cursor ver ir.cfg a.profile.feat env L top fast F (compileX64 ir p).code
            (finalAt ir p (jumpId ir pc')) ((meterAt ir p i).paid - n + β) c pc' st' mt.1) ∨
        RunHalt a H ir.cfg L top (sExit ir (drvInp p)) (compileX64CodeBuf ir p).1
          (compileX64CodeBuf ir p).2 (mkFixedTargets ir.numSlots).pcTable ir β st' mt g ∨
        RunLost a H ir.cfg L top (sExit ir (drvInp p)) (compileX64CodeBuf ir p).1
          (compileX64CodeBuf ir p).2 (mkFixedTargets ir.numSlots).pcTable ir β st' mt g) := by
  obtain ⟨dst, hcond, hq, hend, hlabel⟩ := inverted_label h hsw sel
  have src := inverted_source sel
  dsimp only at src
  rw [Array.isEmpty_iff.mp empty] at src
  have hlast : q = blockEndsUnconditional.go ir ((drvInp p).block i).endPc.toNat
      ((drvInp p).block i).startPc.toNat ((drvInp p).block i).startPc.toNat
      (((drvInp p).block i).endPc.toNat - ((drvInp p).block i).startPc.toNat + 1) := src
  have hstride : Strides ir ((drvInp p).block i).startPc.toNat q := by
    rcases selected_stride hq hs.le (Nat.lt_succ_self _) (fun r hr hl => (cov r hr hl).meta.1)
        hlast.symm with he | hr
    · rw [he]; exact .refl _
    · exact hr
  have op := cov q hstride hq
  have he := hend
  rw [opSlotAdvance_eq_slotSpan, ← op.meta.1] at he
  rw [blockCuSum_split hs hstride (Nat.le_of_lt hq), blockCuSum_of_lt ir hq, he,
    blockCuSum_of_ge ir (Nat.le_refl _), Nat.add_zero] at cost
  let cu := blockCuSum ir ((drvInp p).block i).startPc.toNat q
  have full : cu + opCuMax (ir.getSlot q) = ((drvInp p).block i).blockMaxCu.toNat := cost
  let envQ := loneEnv ir p i q
  obtain ⟨len, hr, -⟩ := run_of_covered (G := blockFrag fast F) (env := envQ)
    (Nat.le_trans (Nat.le_of_lt hq) hn)
    (fun _ _ h => ⟨(BlockOp.meta h).1, (BlockOp.meta h).2.1⟩) _ _ 0 (Nat.le_refl _) hstride
    (fun r hr hl => cov r hr (Nat.lt_trans hl hq))
  let e := goE ir envQ ((drvInp p).block i).startPc.toNat 0 (q - ((drvInp p).block i).startPc.toNat + 1)
    (headSt ir p i).toEmitTasks (headSt ir p i).cb
  have pre : Slots ir (hotPlan (drvInp p)) (meterAt ir p i).paid false false
      (InBlock fast F (drvXmm ir (drvInp p)) q) (headSt ir p i) ((drvInp p).block i).startPc.toNat 0 e q cu len := by
    rw [Nat.zero_add] at hr
    exact slots_of_run (env := envQ) (blockFrag_emitted rfl) hr (Nat.le_refl _) _ _ (Nat.lt_succ_self _)
  have out : (hot ir (drvInp p) (i + 1)).1 = invertedOut ir p i q cu e := by
    rw [hot_inverted sel, ← full, Nat.add_sub_cancel]
    have eq : q.toUInt32.toNat = q := toUInt32_toNat_of_lt (Nat.lt_trans hq (UInt32.toNat_lt _))
    unfold hotBody beforeCond emitOrdinaryBlock
    simp only [empty, ↓reduceIte, eq]
    rfl
  have P := placed_block h hsw hi
  have w0 : Walk (fixedIds ir (drvInp p)) (blockS0 ir p i) (headSt ir p i) := inferInstance
  have wt : Walk (fixedIds ir (drvInp p)) e (hot ir (drvInp p) (i + 1)).1 := by rw [out]; infer_instance
  obtain ⟨n, st', mt, k, p1, p2, p3⟩ := run_block (g := g) X I P pre (by omega) (Nat.le_refl _) w0 wt β
    (opCuMax (ir.getSlot q)) st ms (by rw [Nat.sub_zero, Nat.add_comm, full, Int.natCast_zero, Int.sub_zero]; exact C)
  rcases p3 with ⟨hn', C1, -⟩ | ⟨r, tgt, -, hbr, C1⟩ | hh | hl
  · rw [Nat.sub_zero] at hn'
    subst n
    have S := inverted_step (paid := (meterAt ir p i).paid) (g := g) (ms := mt) (plan := hotPlan (drvInp p)) I P
      (w0.trans (pre.walk _)) out hlabel hcond hend op (Nat.lt_of_lt_of_le hq hn) (by omega) C1
    rcases S with ⟨tgt, u, mu, k', t1, t2, way, C2⟩ | hh
    · refine ⟨_, u, mu, _, p1.snoc t1, p2.trans t2, .inl ⟨tgt, 0, way.imp_left (fun h => ⟨q, h⟩), ?_⟩⟩
      unfold X64Inverted.target at C2
      rw [jumpId_eq h rfl] at C2
      rw [Int.natCast_add]
      exact C2
    · exact ⟨_, st', mt, _, p1, p2, .inr (.inl (hh.mono (hot_tasks_exit ir p hi)))⟩
  · refine ⟨n, st', mt, _, p1, p2, .inl ⟨tgt, opCuMax (ir.getSlot q) + (cu - 0) - n, .inl ⟨r, hbr⟩, ?_⟩⟩
    rw [jumpId_eq h rfl, Int.natCast_zero, Int.zero_add] at C1
    exact C1
  · exact ⟨n, st', mt, _, p1, p2, .inr (.inl (hh.mono (hot_tasks_exit ir p hi)))⟩
  · exact ⟨n, st', mt, _, p1, p2, .inr (.inr (hl.mono (hot_tasks_exit ir p hi)))⟩

#trjitt_verify_axioms GPath.snoc
#trjitt_verify_axioms inverted_slots_run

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
  rw [eE] at hnext
  rw [eS, eC] at C
  rw [eE]
  rw [← door_label h hsw hi' hclear] at C
  have hc : (meterAt ir (buildMachPlan ir cfgS) i).paid.natAbs + ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat < 2 ^ 30 := by
    obtain ⟨m1, m2, -⟩ := hm
    have hp : (meterAt ir (buildMachPlan ir cfgS) i).paid = (meterAt ir (buildMachPlan ir cfgS) i).charge - (meterAt ir (buildMachPlan ir cfgS) i).phi := rfl
    omega
  obtain ⟨k0, m0, r0, -, C0⟩ := head_run h hsw hi' hm (walk_behind h hi') hv C.host
  split at C0
  · rename_i hd
    exact .inl ⟨hd.1, hd.2.2, k0, m0, r0, C0⟩
  · cases sel : invertedPc ir (buildMachPlan ir cfgS) i with
    | none =>
      obtain ⟨e, len, hl0, hslots, htail, -⟩ := planned_layout (G := blockFrag fast F) cfgS hir h hi sel
        (blockFrag_emitted rfl) (fun _ _ h => ⟨(BlockOp.meta h).1, (BlockOp.meta h).2.1⟩) hns hs hal hcov
      obtain ⟨n, st', mt, k, p1, p2, p3⟩ := slots_run (g := g) h hsw hi' hnext X hc I hl0 hslots inferInstance htail
          ⟨C.pc, C.cold, C.fund, C0.rel, C0.at_, C0.inv⟩
      exact .inr ⟨n, st', mt, _, p1, (X64Arch.stepN_oracle_of_machine a H g r0).trans p2, p3⟩
    | some q =>
      rw [eS, eE] at hal hcov
      have hm' := Array.getElem_mem_toList hi
      have hn' := (buildMachPlan_wf ir cfgS hir hn).blocks_cov _ hm'
      obtain ⟨c1, c2⟩ := buildMachPlan_blockMaxCu_eq ir cfgS _ hm'
      rw [← getElem!_pos _ i hi] at hn' c1 c2
      rw [c2] at c1
      rw [eS, eE] at hn' c1
      rw [eC] at c1
      have cost : blockCuSum ir ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat
          ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat = ((drvInp (buildMachPlan ir cfgS)).block i).blockMaxCu.toNat := by
        have := blockCuSum_le_255 ir ((drvInp (buildMachPlan ir cfgS)).block i).startPc.toNat
          ((drvInp (buildMachPlan ir cfgS)).block i).endPc.toNat
        rw [c1]; exact (toUInt32_toNat_of_lt (by have := hn'.2.1; omega)).symm
      obtain ⟨n, st', mt, k, p1, p2, p3⟩ := inverted_slots_run (g := g) h hsw hi' sel hs hn'.2.1 hal cost hcov X hc I
        (ms := m0) (β := β) ⟨C.pc, C.cold, C.fund, C0.rel, C0.at_, C0.inv⟩
      exact .inr ⟨n, st', mt, _, p1, (X64Arch.stepN_oracle_of_machine a H g r0).trans p2, p3⟩

#trjitt_verify_axioms planned_layout
#trjitt_verify_axioms compiled_block_run

end Trjitt.Backend.X64BlockRun
