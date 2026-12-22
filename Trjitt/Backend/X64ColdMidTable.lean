import Trjitt.Backend.X64ColdMidCompiled
import Trjitt.Backend.X64ColdMidPool
import Trjitt.Backend.X64CompiledHelpers
import Trjitt.Backend.X64BlockCompiled

/-!
# The pc table of a compiled program, for the middle of its blocks

`compiled_midTable`: in the image of every program with indirect calls, the entry of a slot in the middle of a block leads to the word
of that slot's own instruction, and the entry of a block's first slot to the block's code. `TargetsOk` is what the planner's list of
call targets has to say about each slot; it is a computation on the plan.
-/

namespace Trjitt.Backend.X64ColdCompiled

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64ColdSim hiding sOoc
attribute [local irreducible] LAt
open Trjitt.Backend.X64ColdOoc (land land_fixed as_list l_alu32rr l_mov32ri jmp_as_list)

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The planner's call targets, slot by slot. -/
structure TargetsOk (ir : PackedIrProg) (plan : MachPlan) : Prop where
  size     : (drvInp plan).targets.size = ir.numSlots
  interior : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false →
    (drvInp plan).targets[pc]! = X64Stream.midBase + pc
  empty    : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = true → (drvInp plan).targets[pc]! = 0
  leader   : ∀ pc, pc < ir.numSlots → ir.isLeader pc = true → ∃ id, id < (drvInp plan).headers.size ∧
    (drvInp plan).targets[pc]! = id + 1 ∧ id + 1 < X64Stream.midBase ∧ ((drvInp plan).block id).startPc.toNat = pc ∧
    (drvInp plan).headers[id]!.startPc.toNat = pc

/-! ## Arithmetic of an entry -/

theorem tagged_toNat {i : UInt32} (h : i.toNat < 2 ^ 29) : (0x40000000 ||| i : UInt32).toNat = 2 ^ 30 + i.toNat := by
  rw [UInt32.toNat_or, show (0x40000000 : UInt32).toNat = 2 ^ 30 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- What the indirect call reads back from an entry with the marker bit. -/
theorem entry_index {v i : UInt32} (hv : v = 0x40000000 ||| i) (h : i.toNat < 2 ^ 29) {e : BitVec 32}
    (he : (fitsCell v = true ∧ e = v.toUInt16.toBitVec.setWidth 32) ∨ e = v.toBitVec) :
    e.msb = false ∧ (e &&& 0x3FFFFFFF#32).toNat = i.toNat := by
  have hn : v.toNat = 2 ^ 30 + i.toNat := by rw [hv]; exact tagged_toNat h
  have hm : (e &&& 0x3FFFFFFF#32).toNat = e.toNat % 2 ^ 30 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 30
  rcases he with ⟨h1, h2⟩ | h2
  · have h1' : v ≥ 0x40000000 ∧ v < 0x4000ff00 := by simpa [fitsCell] using h1
    have a2 : v.toNat < 0x4000ff00 := UInt32.lt_iff_toNat_lt.mp h1'.2
    have hen : e.toNat = i.toNat := by
      rw [h2, BitVec.toNat_setWidth]
      show v.toUInt16.toNat % 2 ^ 32 = _
      rw [UInt32.toNat_toUInt16, hn]
      omega
    exact ⟨by rw [BitVec.msb_eq_false_iff_two_mul_lt, hen]; omega, by rw [hm, hen]; omega⟩
  · have hen : e.toNat = 2 ^ 30 + i.toNat := by rw [h2]; exact hn
    exact ⟨by rw [BitVec.msb_eq_false_iff_two_mul_lt, hen]; omega, by rw [hm, hen]; omega⟩

section
variable {ir : PackedIrProg} {plan : MachPlan}

/-- The pool phase for the middle of blocks. -/
theorem mid_state (hcr : plan.hasCallReg = true) :
    (sMid ir (drvInp plan)).1.coldRawPool = ((sOoc ir (drvInp plan) plan.coldOocDescs.size).coldRawPool.addMidEntriesBy ir (drvInp plan).targets.size
      fun pc => decide ((drvInp plan).targets[pc]! ≥ X64Stream.midBase)).1 ∧
    (sMid ir (drvInp plan)).2 = ((sOoc ir (drvInp plan) plan.coldOocDescs.size).coldRawPool.addMidEntriesBy ir (drvInp plan).targets.size
      fun pc => decide ((drvInp plan).targets[pc]! ≥ X64Stream.midBase)).2 := by
  unfold sMid midPhase
  rw [ite_eq_left (show (drvInp plan).info.hasCallReg = true from hcr)]
  have es : sOoc ir (drvInp plan) plan.coldOocDescs.size = sOoc ir (drvInp plan) (drvInp plan).info.coldOocDescs.size := rfl
  rw [es]
  generalize sOoc ir (drvInp plan) (drvInp plan).info.coldOocDescs.size = s
  rcases s with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, _⟩
  exact ⟨rfl, rfl⟩

variable (h : DriverFits ir plan)
include h

theorem mid_pool : PoolLe (sMid ir (drvInp plan)).1.coldRawPool (endPool ir plan) := by
  have w2 : Walk 0 (sMid ir (drvInp plan)).1 (sStubs ir (drvInp plan)) := walk_sharedStubs _ ir _ _
  have w4 := pad_walk ir (drvInp plan) 0
  have w5 : Walk 0 (sShared ir (drvInp plan)) (sExit ir (drvInp plan)) := walk_exitPhase _ ir _ _
  have w6 : Walk 0 (sExit ir (drvInp plan)) (sFault ir (drvInp plan)) := walk_faultPhase _ ir _ _
  have p4 := w4.tasks.pool
  rw [pool_mark] at p4
  rw [show endPool ir plan = _ from (pool_tail ir (drvInp plan)).1]
  exact ((w2.tasks.pool.trans p4).trans w5.tasks.pool).trans w6.tasks.pool

/-- A block's code lies in front of the pc table. -/
theorem finalAt_lt_table (hcr : plan.hasCallReg = true) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size) :
    finalAt ir plan ((drvInp plan).block i).startPc.toNat < finalAt ir plan (ir.numSlots + 7) := by
  have L := compiled_block h hs hi
  have Q := compiled_pcTable h hcr (by have := hs.lt i hi; omega)
  have P := compiled_pool h
  have hw := words_pos h
  have hf := fixedIds_lt h
  have hk := skip_fault ir (drvInp plan)
  have wf := wf_compiled h
  have e1 : finalAt ir plan (ir.numSlots + 7) = finalAt ir plan (ir.numSlots + 17) + (endPool ir plan).words.size + (endPool ir plan).refs.size := by
    unfold finalAt
    rw [Q.offset, P.offset]
    have hx : (sPool ir (drvInp plan)).cb.fixups = (sFaultTable ir (drvInp plan)).cb.fixups := by
      rw [pool_cb]
      generalize (sFaultTable ir (drvInp plan)).cb = b
      rcases b with ⟨_, _, _⟩; rfl
    have E := (emittedAt_final (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable P.wf hx
      (r_pool ir _ hf hk).tab.cb.le P.ext wf).2
    rw [E, pool_cb, bytes_size, bytes_size]
    omega
  have e2 : finalAt ir plan ((drvInp plan).block i).startPc.toNat ≤ finalAt ir plan (ir.numSlots + 17) := by
    unfold finalAt
    rw [L.offset, P.offset]
    obtain ⟨g1, -⟩ := X64BlockRun.hot_to_fault ir plan (i := i + 1) hi
    have w2 := walk_block ir (drvInp plan) i (hot_ok ir _ i)
    have g0 : Grew (labelSt ir (drvInp plan) i).cb (hot ir (drvInp plan) (i + 1)).1.cb := by
      have := w2.cb; rwa [markTargetHere_cb] at this
    have g2 := X64BlockRun.fault_to_ooc h
    have g3 : Grew (sOocPure ir (drvInp plan)).cb (sFaultTable ir (drvInp plan)).cb :=
      (((((((r_refresh ir _ hf hk).tab.cb.trans (r_load ir _ hf hk).tab.cb).trans (r_store ir _ hf hk).tab.cb).trans
        (r_syscall ir _ hf hk).tab.cb).trans (r_extLoad ir _ hf hk).tab.cb).trans (r_extStore ir _ hf hk).tab.cb).trans
        ((r_runEntry ir _ hf hk).tab.cb.trans (r_midEntry ir _ hf hk).tab.cb)).trans
        ((r_core ir _ hf hk h.small).tab.cb.trans (r_faultTable ir _ hf hk).tab.cb)
    have V := L.valid
    rw [L.offset] at V
    exact remap_mono wf _ (((g0.trans g1).trans g2).trans g3).le V
  omega

/-- **The pc table and the pool of a compiled program.** -/
theorem compiled_midTable (hcr : plan.hasCallReg = true) (T : TargetsOk ir plan) (hs : StartsWf ir (drvInp plan)) (hn : ir.numSlots < 2 ^ 30)
    (base : Addr) : MidTable ir (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 17)) (finalAt ir plan (ir.numSlots + 7)) base
      (finalAt ir plan) := by
  obtain ⟨m1, m2⟩ := mid_state (ir := ir) hcr
  have hle := mid_pool h
  have hsmall := pool_small h
  have hf0 := (pool_front (ir := ir) (plan := plan) plan.coldOocDescs.size)
  have hmid : PoolLe (sOoc ir (drvInp plan) plan.coldOocDescs.size).coldRawPool (sMid ir (drvInp plan)).1.coldRawPool := by
    rw [m1]; exact poolLe_addMid _ _ _ _
  have hw := hle.words.1
  have D : Dict (sOoc ir (drvInp plan) plan.coldOocDescs.size).coldRawPool := hf0.dict (by have := hmid.words.1; omega) (dict_init _)
  obtain ⟨hO, hE, hZ⟩ := midEntries_spec ir (drvInp plan).targets.size (fun pc => decide ((drvInp plan).targets[pc]! ≥ X64Stream.midBase)) D
    (by omega) (by rw [← m1]; omega)
  rw [← m2] at hO hE hZ
  rw [← m1] at hO hZ
  rw [T.size] at hO
  constructor
  · intro pc hpc hl
    have hEntry := compiled_pcEntry h hcr hpc
    cases hem : ir.getSlot pc == .empty with
    | true =>
      have ht := T.empty pc hpc hl hem
      have ev : tableValue ir plan pc = 0x40000000 ||| (sMid ir (drvInp plan)).2.1 := by
        have en : (if pc < (drvInp plan).targets.size then (drvInp plan).targets[pc]! else 0) = 0 := by
          rw [ite_eq_left (by rw [T.size]; exact hpc), ht]
        unfold tableValue pcValue
        dsimp only
        rw [en]
        rfl
      obtain ⟨e, h1, h2⟩ := hEntry.1 (by rw [ev, ge_iff_le, UInt32.le_iff_toNat_le, tagged_toNat hE]; show 2 ^ 30 ≤ _; omega)
      obtain ⟨h3, h4⟩ := entry_index ev hE h2
      exact ⟨e, h1, h3, (fun i hi => by cases hi), fun _ => by
        rw [h4]; exact tokAt_of_slice ((pool_sits h).1.slice (slice_mono hZ hle.words))⟩
    | false =>
      have ht := T.interior pc hpc hl hem
      have hlt := hO.lt pc hpc
      have ev : tableValue ir plan pc = 0x40000000 ||| (sMid ir (drvInp plan)).2.2[pc]! := by
        unfold tableValue pcValue
        have e0 : ((X64Stream.midBase + pc == 0) = false) := beq_eq_false_iff_ne.mpr (by unfold X64Stream.midBase; omega)
        have en : (if pc < (drvInp plan).targets.size then (drvInp plan).targets[pc]! else 0) = X64Stream.midBase + pc := by
          rw [ite_eq_left (by rw [T.size]; exact hpc), ht]
        dsimp only
        rw [en, e0, ite_eq_right (by decide), ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left (by rw [hO.size]; exact hpc)]
      obtain ⟨e, h1, h2⟩ := hEntry.1 (by rw [ev, ge_iff_le, UInt32.le_iff_toNat_le, tagged_toNat hlt]; show 2 ^ 30 ≤ _; omega)
      obtain ⟨h3, h4⟩ := entry_index ev hlt h2
      refine ⟨e, h1, h3, fun i _ hi => ?_, fun hno => ?_⟩
      rotate_left
      · rw [h4]
        have hsl := hO.none pc hpc (decide_eq_true (by rw [ht]; omega)) (hno.resolve_left (by rw [hem]; exact Bool.false_ne_true))
        exact tokAt_of_slice ((pool_sits h).1.slice (slice_mono hsl hle.words))
      rw [h4]
      have hsl := hO.ok pc hpc (decide_eq_true (by rw [ht]; omega)) i hi
      exact tokAt_of_slice ((pool_sits h).1.slice (slice_mono hsl hle.words))
  · intro pc hpc hl
    obtain ⟨id, hid, ht, hb, hst, hhd⟩ := T.leader pc hpc hl
    have ev : (tableValue ir plan pc).toNat = pc := by
      unfold tableValue pcValue
      have e0 : ((id + 1 == 0) = false) := beq_eq_false_iff_ne.mpr (by omega)
      have en : (if pc < (drvInp plan).targets.size then (drvInp plan).targets[pc]! else 0) = id + 1 := by
        rw [ite_eq_left (by rw [T.size]; exact hpc), ht]
      dsimp only
      rw [en, e0, ite_eq_right (by decide), ite_eq_left hb, Nat.add_sub_cancel, ite_eq_left hid]
      exact hhd
    have L := compiled_block h hs hid
    rw [hst] at L
    have Q := compiled_pcTable h hcr (by omega)
    have hF := finalAt_lt_table h hcr hs hid
    rw [hst] at hF
    obtain ⟨e, h1, h2, h3⟩ := compiled_pcEntry_leader h hcr hpc (by rw [ge_iff_le, UInt32.le_iff_toNat_le, ev]; show ¬ 2 ^ 30 ≤ pc; omega)
      (by rw [ev]; exact hpc) (by rw [ev]; exact hF) base
    rw [ev] at h3
    exact ⟨e, h1, h2, L.inside, h3⟩

end

#trjitt_verify_axioms compiled_midTable

end Trjitt.Backend.X64ColdCompiled
