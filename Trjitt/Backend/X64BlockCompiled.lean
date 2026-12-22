import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.X64DriverStubs
import Trjitt.Backend.X64ColdOocPlan

/-!
# A block of a compiled x86-64 program in the final buffer

`placed_block` puts the emission of block `i` in the final buffer of `compileX64`, and
`compiled_dynIds` bounds the ids blocks allocate. `run_of_covered` and `block_slots` lay out the slots
of a block. `X64BlockEntry` runs it.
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

/-! ## The run of a block's slots -/

theorem BlockOp.meta {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView}
    (h : BlockOp fast F xmm pc op) : op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu ∧ op.maxCu ≤ op.slotSpan := by
  cases h with
  | run h _ =>
    cases h with
    | alu h _ => cases h <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    | div h _ => cases h <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    | _ => exact ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  | jcc h => cases h <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  | fused => exact ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  | ja => exact ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- The walk over the slots of `[pc, e)`, when it lands on `e` and each slot it meets is covered, is a run
    that charges the block's sum. -/
theorem run_of_covered {G : Frag} {ir : PackedIrProg} {env : SliceEnv} (hnum : env.endPc ≤ ir.numSlots)
    (hmeta : ∀ q op, G ir env q op → op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu) :
    ∀ (n pc cu : Nat), env.endPc - pc ≤ n → Strides ir pc env.endPc →
      (∀ q, Strides ir pc q → q < env.endPc → G ir env q (ir.getSlot q)) →
      ∃ len, Run G ir env pc cu env.endPc (cu + blockCuSum ir pc env.endPc) len ∧
        (pc < env.endPc → 0 < blockCuSum ir pc env.endPc ∧ 0 < len) := by
  intro n
  induction n with
  | zero =>
    intro pc cu hn ha _
    have hle := ha.le
    have e : pc = env.endPc := by omega
    rw [blockCuSum_of_ge ir (by omega)]
    exact ⟨0, by rw [← e]; exact .nil _ _, fun h => by omega⟩
  | succ n ih =>
    intro pc cu hn ha hc
    by_cases hlt : pc < env.endPc
    · have h := hc pc (.refl _) hlt
      obtain ⟨h1, h2⟩ := hmeta _ _ h
      have hp := slotSpan_pos (ir.getSlot pc)
      have ha' : Strides ir (pc + (ir.getSlot pc).slotSpan) env.endPc := by
        rw [← h1]
        generalize env.endPc = e at ha hlt
        cases ha with
        | refl => omega
        | step h => exact h
      obtain ⟨len, r, _⟩ := ih (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc)) (by omega) ha'
        (fun q hq => hc q (.step (h1 ▸ hq)))
      rw [blockCuSum_of_lt ir hlt, h1]
      refine ⟨len + 1, .cons hlt (by omega) h ?_, fun _ => ⟨by omega, by omega⟩⟩
      have e : opCuMax (ir.getSlot pc) = (ir.getSlot pc).maxCu := rfl
      rw [← Nat.add_assoc, ← e]; exact r
    · have hle := ha.le
      have e : pc = env.endPc := by omega
      rw [blockCuSum_of_ge ir (by omega)]
      exact ⟨0, by rw [← e]; exact .nil _ _, fun h => by omega⟩

/-- The host's side of a `Cursor`: it stands at `off` with `n` units outstanding, whatever the meter holds. -/
structure HostAt (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site) (top : Nat)
    (fast : Bool) (F : Nat) (img : ByteArray) (off n : Nat) (st : PackedIrState) (s : State) : Prop where
  rel : X64Boundary s st n
  at_ : X64At feat env.code.base img off s
  inv : RunInv ver cfg feat env L top fast F st s

theorem Cursor.host {ver : Version} {cfg : AgaveConfig} {feat : Features} {env : HostEnv} {L : X64Site} {top F : Nat}
    {fast : Bool} {img : ByteArray} {off n pc : Nat} {st : PackedIrState} {s : State}
    (C : Cursor ver cfg feat env L top fast F img off n pc st s) : HostAt ver cfg feat env L top fast F img off n st s :=
  ⟨C.rel, C.at_, C.inv⟩

/-- A jump that is no guest slot moves the host alone. -/
theorem HostAt.jump {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site}
    {top F n : Nat} {fast : Bool} {b cb : CodeBuf} {offs : Array UInt32} {ptid id target : UInt32}
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (C : HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) n st ms.1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size < 2 ^ 31)
    (ext : X64Ext (emitLocalBranch b none id target) cb) (ht : X64CondBranch.TargetOk cb offs ptid id target) :
    ∃ mt, StepN a.machine 1 ms mt ∧
      HostAt ver cfg a.profile.feat env L top fast F (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs offs[id.toNat]!.toNat) n st mt.1 := by
  have site := jmpSite_local (ptid := ptid) hw wf ext ht.lt ht.valid (ht.bound _)
  have hle := ext.bytes.1
  have hrel := C.rel
  have hin := ht.inImg
  obtain ⟨mt, hstep, h2⟩ := a.of_execSteps
    (jmp_either_rel8_or_rel32_spec a.profile ms.1 env.code.base _ _ _ _ C.at_.2 C.at_.1 hrel.1.1 (C.at_.2 _ hin).1
      (Nat.lt_of_le_of_lt (x64RemapOff_le_self _ _ _) (by omega)) (by omega) site) ms.2
  have hfr : X64Frame a.profile.feat defaultZoneMap hotMask 0 ms.1 mt.1 :=
    quietFrame (zones := defaultZoneMap) (m := flagsBit)
      (x64Frame_of_stateAt_mask h2 (fun _ _ => rfl) (by decide)) (by decide)
  obtain ⟨HL, hM⟩ := C.inv.mem
  exact ⟨mt, hstep,
    ⟨⟨h2.tf_false, hrel.1.2.1, fun i => by rw [h2.gprs_eq]; exact hrel.1.2.2 i⟩, by rw [h2.gprs_eq]; exact hrel.2⟩,
    ⟨h2.rip_eq, loadedX64_of_same_mem_pkru C.at_.2 (by rw [h2.proc_eq]) h2.pkru_eq⟩,
    ⟨HL, memInv_quiet (st' := st) ⟨hfr, rfl, rfl, rfl⟩ hM⟩, C.inv.frame⟩

/-- A block whose last slot can fall through is not taken for one that ends in a transfer. -/
theorem falls_not_unconditional {ir : PackedIrProg} {blk : MachBlock}
    (h : Falls (ir.getSlot (blockEndsUnconditional.go ir blk.endPc.toNat blk.startPc.toNat blk.startPc.toNat
      (blk.endPc.toNat - blk.startPc.toNat + 1)))) : blockEndsUnconditional ir blk = false := by
  unfold blockEndsUnconditional
  dsimp only
  revert h
  generalize ir.getSlot (blockEndsUnconditional.go _ _ _ _ _) = op
  intro h
  cases op <;> first | exact h.elim | rfl

/-! ## Blocks in the final buffer -/

section Compiled
variable {ir : PackedIrProg} {plan : MachPlan}

/-- The table size when the trap stubs are out: every id a block allocates is below it. -/
abbrev dynEnd (ir : PackedIrProg) (plan : MachPlan) : Nat := (sFault ir (drvInp plan)).targetOffs.size

theorem dynEnd_le (h : DriverFits ir plan) :
    dynEnd ir plan ≤ (sOocPure ir (drvInp plan)).targetOffs.size := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans
    (r_overrun ir _ hf hk).tab.size (r_epilogue ir _ hf hk).tab.size)
    (r_faultShared ir _ hf hk).tab.size) (r_oocPure ir _ hf hk).tab.size

/-- **The ids blocks allocate**, as `ImageOk` asks for them: in the final table, and bound inside the
    image. -/
theorem compiled_dynIds (h : DriverFits ir plan) :
    dynEnd ir plan ≤ (compileX64CodeBuf ir plan).2.size ∧ dynEnd ir plan ≤ 2 ^ 32 ∧
    ∀ i, fixedIds ir (drvInp plan) ≤ i → i < dynEnd ir plan →
      (compileX64CodeBuf ir plan).2[i]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size ∧
      x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
        (compileX64CodeBuf ir plan).2[i]!.toNat < (compileX64 ir plan).code.size := by
  have h1 : dynEnd ir plan ≤ (compileX64CodeBuf ir plan).2.size := by
    rw [final_size]; exact (tail_all h).reach.tab.size
  have h2 := h.ids
  refine ⟨h1, by omega, fun i hlo hhi => ?_⟩
  exact ⟨(compiled_valid h i (by omega)).1,
    inside_early h (Nat.lt_of_lt_of_le hhi (dynEnd_le h)) (not_at_ge (by decide) (by unfold fixedIds at hlo; omega))⟩

/-- Everything emitted up to the trap stubs is in front of the shared code. -/
theorem hot_to_fault (ir : PackedIrProg) (plan : MachPlan) {i : Nat} (hi : i ≤ (drvInp plan).headers.size) :
    Grew (hot ir (drvInp plan) i).1.cb (sFault ir (drvInp plan)).cb ∧
      (hot ir (drvInp plan) i).1.targetOffs.size ≤ dynEnd ir plan := by
  have h4 := hotW ir (drvInp plan) i ((drvInp plan).headers.size - i)
  rw [Nat.add_sub_cancel' hi] at h4
  have h5 := oocW ir (drvInp plan) 0 (drvInp plan).info.coldOocDescs.size
  rw [Nat.zero_add] at h5
  have h6 := deoptW ir (drvInp plan)
  have h7 := restW ir (drvInp plan)
  exact ⟨((h4.cb.trans h6.cb).trans h5.cb).trans h7.cb,
    Nat.le_trans (Nat.le_trans (Nat.le_trans h4.size h6.size) h5.size) h7.size⟩

theorem fault_to_ooc (h : DriverFits ir plan) :
    Grew (sFault ir (drvInp plan)).cb (sOocPure ir (drvInp plan)).cb := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  exact (((r_overrun ir _ hf hk).tab.cb.trans (r_epilogue ir _ hf hk).tab.cb).trans
    (r_faultShared ir _ hf hk).tab.cb).trans (r_oocPure ir _ hf hk).tab.cb

/-- The state behind the label of block `i`. -/
abbrev blockS0 (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : EmitState :=
  (labelSt ir (drvInp plan) i).markTargetHere ((drvInp plan).block i).startPc

/-- **The emission of block `i` lies in the final buffer.** -/
theorem placed_block (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat}
    (hi : i < (drvInp plan).headers.size) :
    Placed (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
      (drvTargets ir (drvInp plan)) (fixedIds ir (drvInp plan)) (dynEnd ir plan)
      (blockS0 ir plan i) (hot ir (drvInp plan) (i + 1)).1 := by
  have hw1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (labelSt ir (drvInp plan) i) :=
    (walk_blockIn ir _ _ i _).trans (walk_blockHead _ _)
  have hw2 := walk_block ir (drvInp plan) i (hot_ok ir _ i)
  have hS := small_hot h (i := i + 1) hi
  have hSm := hw2.small hS
  have hG := (hw1.good (small_mark hSm) (good_hot h (Nat.le_of_lt hi))).mark (small_mark hSm).2
    ((drvInp plan).block i).startPc
  have hT : (blockS0 ir plan i).targets = drvTargets ir (drvInp plan) := by
    rw [blockS0, markTargetHere_targets, hw1.targets]; exact (hot_ok ir _ i).targets
  obtain ⟨g1, z1⟩ := hot_to_fault ir plan (i := i + 1) hi
  refine ⟨hG, hT, hS, ext_compiled h (hw2.good hS hG).wf (grew_hot h hi), z1, h.bytes, fun tgt => ?_,
    fun s h0 h1 => ?_⟩
  · have e := jumpId_eq h (T := drvTargets ir (drvInp plan)) rfl tgt
    obtain ⟨j1, j2, j3⟩ := compiled_jump h tgt
    refine ⟨?_, by rw [e]; exact j1, by rw [e]; exact j2, by rw [e]; exact j3, by
      rw [e]; exact compiled_bound h hs hi tgt⟩
    rw [e]; unfold jumpId fixedIds; split <;> omega
  · exact inside_before h (h0.good (h1.small hS) hG).wf ((h1.cb.trans g1).trans (fault_to_ooc h))

/-- The emitter state behind the debit of block `i`. -/
abbrev blockDebit (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (ooc : UInt32) : EmitState :=
  ((blockS0 ir plan i).withCb fun b => b.markPc ((drvInp plan).block i).startPc.toNat).withCb fun b =>
    emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 ((drvInp plan).block i).blockMaxCu)) .l ooc

/-- What follows the slots of block `i`: nothing, or a jump to the lexical successor. -/
def blockTail (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (e : EmitState) : EmitState :=
  if (nextPcAt (drvInp plan) i == some ((drvInp plan).block i).endPc.toNat ||
      blockEndsUnconditional ir ((drvInp plan).block i)) = true then e
  else e.withCb fun b => emitLocalBranch b none
    (resolveJumpTarget e.targets ((drvInp plan).block i).endPc.toNat)
    (boundOffset e (resolveJumpTarget e.targets ((drvInp plan).block i).endPc.toNat))

/-- **The slots of a block are laid out one after the other** behind its debit, and `blockTail` closes the
    block. `slices.isEmpty` holds for a block that is one plain slice, and the loop selection has to have
    passed the block over. -/
theorem block_slots {G : Frag} {i pcE cuE len : Nat} {ooc : UInt32}
    (hG : EmittedByOp G ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (drvXmm ir (drvInp plan))))
    (hclear : clearAt ir (drvInp plan) i = 0)
    (hooc : oocTgtAt ir (drvInp plan) i = some ooc)
    (hord : LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
      (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) = none)
    (hs : ((drvInp plan).block i).slices.isEmpty = true) (hcost : 0 < ((drvInp plan).block i).blockMaxCu.toNat)
    (hr : Run G ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (drvXmm ir (drvInp plan)))
      ((drvInp plan).block i).startPc.toNat 0 pcE cuE len)
    (hend : ((drvInp plan).block i).endPc.toNat ≤ pcE) :
    ∃ e, Slots ir (hotPlan (drvInp plan)) ((drvInp plan).block i).blockMaxCu.toNat false false
        (fun q op => q < ((drvInp plan).block i).endPc.toNat ∧
          G ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (drvXmm ir (drvInp plan))) q op)
        (blockDebit ir plan i ooc) ((drvInp plan).block i).startPc.toNat 0 e pcE cuE len ∧
      (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e := by
  refine ⟨_, slots_of_run (env := blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (drvXmm ir (drvInp plan)))
    hG hr hend (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1)
    (blockDebit ir plan i ooc) (Nat.lt_succ_self _), ?_⟩
  have hl := labelSt_eq ir (drvInp plan) hclear
  change (hotNext ir (drvInp plan) i (hot ir (drvInp plan) i)).1 = _
  unfold hotNext
  dsimp only
  rw [hooc, emitX64Block_ordinary ir _ _ _ _ _ _ _ _ _ _ _ _ hclear (fun _ _ _ => hord),
    emitOrdinaryBlock_empty ir _ _ _ _ _ _ _ _ hs hcost]
  unfold blockTail blockDebit blockS0
  rw [hl]
  simp only [withCb_cb, withCb_tasks]
  rfl

end Compiled

#trjitt_verify_axioms run_of_covered
#trjitt_verify_axioms compiled_dynIds
#trjitt_verify_axioms placed_block
#trjitt_verify_axioms block_slots

end Trjitt.Backend.X64BlockRun
