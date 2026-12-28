import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.X64DriverStubs
import Trjitt.Backend.MachPlanSliceProofs
import Trjitt.Backend.X64BlockDoor

/-!
# A block of a compiled x86-64 program in the final buffer

`placed_block` puts the emission of block `i` in the final buffer of `compileX64`, and
`compiled_dynIds` bounds the ids blocks allocate. `run_of_covered` and `block_slots` lay out the slots
of a block. `X64BlockEntry` runs it.
-/

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

/-- The host's side of a `Cursor`: it stands at `off` with the meter `n` units short of the guest's, whatever the guest has left. -/
structure HostAt (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site) (top : Nat)
    (fast : Bool) (F : Nat) (img : ByteArray) (off : Nat) (n : Int) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  rel : X64Boundary s st n
  at_ : X64At feat env.code.base img off s
  inv : RunInv ver cfg feat env L top fast F st s

theorem Cursor.host {ver : Version} {cfg : AgaveConfig} {feat : Features} {env : HostEnv} {L : X64Site} {top F : Nat}
    {fast : Bool} {img : ByteArray} {off c pc : Nat} {d : Int} {st : PackedIrState} {s : State}
    (C : Cursor ver cfg feat env L top fast F img off d c pc st s) : HostAt ver cfg feat env L top fast F img off d st s :=
  ⟨C.rel, C.at_, C.inv⟩

/-- A jump that is no guest slot moves the host alone. -/
theorem HostAt.jump {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {a : X64Arch} {L : X64Site}
    {top F : Nat} {n : Int} {fast : Bool} {b cb : CodeBuf} {offs : Array UInt32} {ptid id target : UInt32}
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
    dynEnd ir plan ≤ (sFaultShared ir (drvInp plan)).targetOffs.size := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
    (r_overrun ir _ hf hk).tab.size (r_tested ir _ hf hk).tab.size) (r_oocPure ir _ hf hk).tab.size)
    (r_epilogue ir _ hf hk).tab.size) (r_faultShared ir _ hf hk).tab.size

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
  have h6 := deoptW ir (drvInp plan)
  have h7 := restW ir (drvInp plan)
  exact ⟨(h4.cb.trans h6.cb).trans h7.cb, Nat.le_trans (Nat.le_trans h4.size h6.size) h7.size⟩

theorem fault_to_shared (h : DriverFits ir plan) :
    Grew (sFault ir (drvInp plan)).cb (sFaultShared ir (drvInp plan)).cb := by
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  exact ((((r_overrun ir _ hf hk).tab.cb.trans (r_tested ir _ hf hk).tab.cb).trans (r_oocPure ir _ hf hk).tab.cb).trans
    (r_epilogue ir _ hf hk).tab.cb).trans (r_faultShared ir _ hf hk).tab.cb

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
    (walk_blockIn ir _ _ i _).trans (walk_labelSt ir _ i)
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
  · exact inside_before h (h0.good (h1.small hS) hG).wf ((h1.cb.trans g1).trans (fault_to_shared h))

/-- What the meter has for block `i`. -/
abbrev meterAt (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Meter.At := (drvMeter ir (drvInp plan))[i]!

/-- The emitter state behind the meter's part of block `i`, in front of its first slot. -/
abbrev headSt (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : EmitState :=
  Meter.emit (doorSt ir (drvInp plan) i) (meterAt ir plan i)

instance walk_headSt (ir : PackedIrProg) (plan : MachPlan) (i : Nat) :
    Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (headSt ir plan i) := by
  haveI := walk_door ir (drvInp plan) i
  infer_instance

/-- What follows the slots of block `i`: nothing, or a jump to the lexical successor. -/
def blockTail (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (e : EmitState) : EmitState :=
  if (nextPcAt ir (drvInp plan) i == some ((drvInp plan).block i).endPc.toNat ||
      blockEndsUnconditional ir ((drvInp plan).block i)) = true then e
  else e.withCb fun b => emitLocalBranch b none
    (resolveJumpTarget e.targets ((drvInp plan).block i).endPc.toNat)
    (boundOffset e (resolveJumpTarget e.targets ((drvInp plan).block i).endPc.toNat))

/-- The start used by the selector really is the beginning of the last
    plain slice. The empty list stands for a single implicit plain slice. -/
theorem inverted_source {i q : Nat} (h : invertedPc ir plan i = some q) :
    let b := (drvInp plan).block i
    let last := fun s => blockEndsUnconditional.go ir b.endPc.toNat s s (b.endPc.toNat - s + 1)
    match b.slices.toList.getLast? with
    | none => q = last b.startPc.toNat
    | some sl => slKind ir plan i sl = .plain ∧ sl.endPc = b.endPc ∧ q = last sl.startPc.toNat := by
  dsimp only
  have back : ((drvInp plan).block i).slices.toList.getLast? = ((drvInp plan).block i).slices.back? := by
    rw [List.getLast?_eq_getElem?, Array.getElem?_toList, Array.length_toList, Array.back?_eq_getElem?]
  rw [back]
  unfold invertedPc invertAt at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · cases hb : ((drvInp plan).block i).slices.back? with
    | none =>
      rw [hb] at h
      dsimp only at h
      split at h
      · exact (Option.some.inj h).symm
      · contradiction
    | some sl =>
      rw [hb] at h
      dsimp only at h
      cases hk : slKind ir plan i sl <;> unfold slKind at hk <;> rw [hk] at h
      · by_cases he : sl.endPc = ((drvInp plan).block i).endPc
        · simp only [he, beq_self_eq_true, ↓reduceIte] at h
          split at h
          · exact ⟨hk, he, (Option.some.inj h).symm⟩
          · contradiction
        · simp [he] at h
      · contradiction
      · contradiction
  · contradiction

/-- Only an empty range can fall back to the supplied PC. Otherwise the selector
    finds a stride boundary whose instruction reaches or crosses the end. -/
theorem selected_stride {endPc q : Nat} :
    ∀ {s last fuel : Nat}, endPc - s < fuel →
      blockEndsUnconditional.go ir endPc s last fuel = q →
      (endPc ≤ s ∧ q = last) ∨
        (Strides ir s q ∧ q < endPc ∧ endPc ≤ q + (ir.getSlot q).slotStride) := by
  intro s last fuel
  induction fuel generalizing s last with
  | zero => intros; omega
  | succ f ih =>
    intro hf hg
    rw [blockEndsUnconditional.go] at hg
    split at hg
    · exact .inl ⟨by assumption, hg.symm⟩
    · have advance : opSlotAdvance (ir.getSlot s) = (ir.getSlot s).slotStride := by
        cases ir.getSlot s <;> rfl
      dsimp only at hg
      rw [advance] at hg
      have hp := (ir.getSlot s).slotStride_pos
      rcases ih (s := s + (ir.getSlot s).slotStride) (last := s) (by omega) hg with
        ⟨he, rfl⟩ | ⟨hr, hq, he⟩
      · exact .inr ⟨.refl _, by omega, he⟩
      · exact .inr ⟨.step hr, hq, he⟩

/-- The scan skips the continuation word of LDDW and selects the following jump. -/
theorem selected_stride_after_lddw :
    let p := { (default : PackedIrProg) with numSlots := 3, slots := ⟨Array.replicate 48 0⟩ }
    let prog := (p.setSlot 0 (.lddw 0 7)).setSlot 2 (.ja 0)
    blockEndsUnconditional.go prog 3 0 0 4 = 2 ∧ Strides prog 0 2 ∧ 2 ≠ (0 : Nat) := by
  intro p prog
  have result : blockEndsUnconditional.go prog 3 0 0 4 = 2 := by decide +kernel
  have terminal := selected_stride (ir := prog) (endPc := 3) (s := 0) (last := 0)
    (fuel := 4) (by decide) result
  exact ⟨result, (terminal.resolve_left (fun h => by omega)).1, by decide⟩

/-- The hot loop ends the inverted instruction exactly at the next block's
    public label. `compiled_block` includes preservation by all later phases. -/
theorem inverted_label {i pc : Nat} (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan))
    (hinv : invertedPc ir plan i = some pc) :
    ∃ dst, condTarget pc (ir.getSlot pc) = some dst ∧ pc < ((drvInp plan).block i).endPc.toNat ∧
      pc + opSlotAdvance (ir.getSlot pc) = ((drvInp plan).block i).endPc.toNat ∧
      (compileX64CodeBuf ir plan).2[(resolveJumpTarget (drvTargets ir (drvInp plan)) dst).toNat]!.toNat =
        (hot ir (drvInp plan) (i + 1)).1.cb.bytes.size := by
  obtain ⟨dst, hn, -, -, hclear, hlt, hend, hcond⟩ := X64Inverted.invertAt_spec hinv
  refine ⟨dst, hcond, hlt, hend, ?_⟩
  unfold nextPcAt at hn
  split at hn
  · rename_i hc
    obtain ⟨hi, hp⟩ := Bool.and_eq_true_iff.mp hc
    have hk := of_decide_eq_true hi
    have hk' : i + 1 < plan.blocks.size := by rwa [← ofPlan_headers_size]
    have eq : ((drvInp plan).block (i + 1)).startPc.toNat = dst := by
      rw [ofPlan_header _ _ hk'] at hn
      rw [ofPlan_block _ _ hk']
      exact Option.some.inj hn
    subst dst
    have L := compiled_block h hs hk
    rw [jumpId_eq h rfl, jumpId, ite_eq_left (hs.lt _ hk), L.offset,
      labelSt_eq _ _ hclear (Option.isNone_iff_eq_none.mp hp)]
    unfold est blockIn
    split
    · rw [allocTarget_cb]
    · rfl
  · contradiction

#trjitt_verify_axioms inverted_source
#trjitt_verify_axioms selected_stride
#trjitt_verify_axioms inverted_label

/-- **The slots of a block are laid out one after the other** behind its head, and `blockTail` closes the
    block. `slices.isEmpty` holds for a block that is one plain slice. -/
theorem block_slots {G : Frag} {i pcE cuE len : Nat}
    (hnorm : invertedPc ir plan i = none)
    (hG : EmittedByOp G ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (meterAt ir plan i).paid (drvXmm ir (drvInp plan))))
    (hs : ((drvInp plan).block i).slices.isEmpty = true)
    (hr : Run G ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (meterAt ir plan i).paid (drvXmm ir (drvInp plan)))
      ((drvInp plan).block i).startPc.toNat 0 pcE cuE len)
    (hend : ((drvInp plan).block i).endPc.toNat ≤ pcE) :
    ∃ e, Slots ir (hotPlan (drvInp plan)) (meterAt ir plan i).paid false false
        (fun q op => q < ((drvInp plan).block i).endPc.toNat ∧
          G ir (blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (meterAt ir plan i).paid (drvXmm ir (drvInp plan))) q op)
        (headSt ir plan i) ((drvInp plan).block i).startPc.toNat 0 e pcE cuE len ∧
      (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e := by
  refine ⟨_, slots_of_run (env := blockEnv (hotPlan (drvInp plan)) ((drvInp plan).block i) (meterAt ir plan i).paid (drvXmm ir (drvInp plan)))
    hG hr hend (((drvInp plan).block i).endPc.toNat - ((drvInp plan).block i).startPc.toNat + 1)
    (headSt ir plan i) (Nat.lt_succ_self _), ?_⟩
  rw [hot_door hnorm, emitOrdinaryBlock_empty ir _ _ _ _ _ _ _ _ hs]
  rfl

end Compiled

#trjitt_verify_axioms run_of_covered
#trjitt_verify_axioms compiled_dynIds
#trjitt_verify_axioms placed_block
#trjitt_verify_axioms block_slots

end Trjitt.Backend.X64BlockRun
