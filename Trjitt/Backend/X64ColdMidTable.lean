import Trjitt.Backend.X64ColdMidCompiled
import Trjitt.Backend.X64ColdMidPool
import Trjitt.Backend.X64CompiledHelpers
import Trjitt.Backend.X64BlockCompiled
import Trjitt.Backend.X64ColdDeoptLabel

/-!
# The pc table of a compiled program, for the middle of its blocks

`compiled_midTable`: in the image of every program with indirect calls, the entry of a slot in the middle of a block leads to the word
of that slot's own instruction, and the entry of a block's first slot to its door (or directly to the block when `phi = 0`). `TargetsOk`
is what the planner's list of call targets has to say about each slot; it is a computation on the plan.
-/

namespace Trjitt.Backend.X64ColdCompiled
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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
open Trjitt.Backend.X64ColdSim
attribute [local irreducible] LAt
open Trjitt.Backend.X64ColdOoc (as_list l_alu32rr l_mov32ri jmp_as_list)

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

private theorem countProIds_le (proMap : Array UInt32) (headers : Array X64Stream.Header) :
    ∀ k, X64DirectPro.countProIds proMap headers k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold X64DirectPro.countProIds
    have ih := countProIds_le proMap headers k
    split <;> omega

section
variable {ir : PackedIrProg} {plan : MachPlan}

/-- The pool phase for the middle of blocks. -/
theorem mid_state (hcr : plan.hasCallReg = true) :
    (sMid ir (drvInp plan)).1.coldRawPool = ((sDeopt ir (drvInp plan)).coldRawPool.addMidEntriesBy ir (drvInp plan).targets.size
      fun pc => decide ((drvInp plan).targets[pc]! ≥ X64Stream.midBase)).1 ∧
    (sMid ir (drvInp plan)).2 = ((sDeopt ir (drvInp plan)).coldRawPool.addMidEntriesBy ir (drvInp plan).targets.size
      fun pc => decide ((drvInp plan).targets[pc]! ≥ X64Stream.midBase)).2 := by
  unfold sMid midPhase
  rw [ite_eq_left (show (drvInp plan).info.hasCallReg = true from hcr)]
  generalize sDeopt ir (drvInp plan) = s
  rcases s with ⟨⟨_, _, _, _, _, _, _, crp, _, _⟩, _⟩
  exact ⟨rfl, rfl⟩

theorem walk_doorState_from (B : Nat) (inp : X64Stream.Input) (st : EmitState)
    (hB : B ≤ proBound ir inp) (hdb : doorBound ir inp ≤ st.targetOffs.size) :
    ∀ {a b}, a ≤ b → b ≤ inp.headers.size → Walk B (doorState ir inp st a).1 (doorState ir inp st b).1
  | a, 0, h, _ => by rw [Nat.le_zero.mp h]; exact .refl _ _
  | a, b + 1, h, hb => by
    by_cases he : a = b + 1
    · rw [he]; exact .refl _ _
    · haveI := walk_doorState_from B inp st hB hdb (show a ≤ b by omega) (by omega)
      change Walk B (doorState ir inp st a).1 (doorNext ir inp b (doorState ir inp st b)).1
      unfold doorNext
      split
      · exact this
      · have hdb_a : doorBound ir inp ≤ (doorState ir inp st a).1.targetOffs.size :=
          Nat.le_trans hdb (walk_doorState_from 0 inp st (Nat.zero_le _) hdb (Nat.zero_le a) (by omega)).size
        have hd : DynAt B (doorState ir inp st a).1 (proBound ir inp + b).toUInt32 := ⟨fun hS _ => by
          have h1 := hS.1
          have h2 : proBound ir inp + b < doorBound ir inp := by unfold doorBound; omega
          unfold DynId
          rw [toUInt32_toNat_of_lt (by omega)]
          exact ⟨by omega, by omega⟩⟩
        haveI := hd.all
        infer_instance

/-- What the doors of the first `k` blocks are, and what the pc table has for each. -/
theorem doorState_at (inp : X64Stream.Input) (st : EmitState) (hsk : st.targets.skip = 0)
    (hdb : doorBound ir inp ≤ st.targetOffs.size) :
    ∀ k, k ≤ inp.headers.size → Small (doorState ir inp st k).1 →
      (doorState ir inp st k).1.targetOffs.size = st.targetOffs.size ∧
      (doorState ir inp st k).2.size = k ∧
      ∀ j, j < k →
        ((drvMeter ir inp)[j]!.phi == 0) = true ∧ (doorState ir inp st k).2[j]! = inp.headers[j]!.startPc ∨
        ((drvMeter ir inp)[j]!.phi == 0) = false ∧
          let sj := (doorState ir inp st j).1
          let tid := (proBound ir inp + j).toUInt32
          (doorState ir inp st k).2[j]! = tid ∧
          tid.toNat = proBound ir inp + j ∧
          (doorState ir inp st k).1.targetOffs[tid.toNat]! = sj.cb.bytes.size.toUInt32
  | 0, _, _ => ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk, hSk1 => by
    have wStep : Walk 0 (doorState ir inp st k).1 (doorState ir inp st (k + 1)).1 :=
      walk_doorState_from 0 inp st (Nat.zero_le _) hdb (Nat.le_succ k) hk
    have hSk : Small (doorState ir inp st k).1 := wStep.small hSk1
    obtain ⟨hszT, hsz, ih⟩ := doorState_at inp st hsk hdb k (by omega) hSk
    have hsk_k : (doorState ir inp st k).1.targets.skip = 0 := by
      rw [(walk_doorState_from 0 inp st (Nat.zero_le _) hdb (Nat.zero_le k) (by omega)).targets]; exact hsk
    have hstep_eq : doorState ir inp st (k + 1) = doorNext ir inp k (doorState ir inp st k) := rfl
    rw [hstep_eq] at hSk1 ⊢
    unfold doorNext at hSk1 ⊢
    cases hphi : ((drvMeter ir inp)[k]!.phi == 0) with
    | true =>
      simp only [hphi, ↓reduceIte] at hSk1 ⊢
      refine ⟨hszT, by rw [Array.size_push, hsz], fun j hj => ?_⟩
      by_cases hjk : j < k
      · rcases ih j hjk with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4⟩
        · exact .inl ⟨p1, by rw [push_get!_lt (doorState ir inp st k).2 _ (by omega)]; exact p2⟩
        · exact .inr ⟨p1, by rw [push_get!_lt (doorState ir inp st k).2 _ (by omega)]; exact p2, p3, p4⟩
      · have e : j = k := by omega
        subst e
        have hpeq := push_get!_eq (doorState ir inp st j).2 inp.headers[j]!.startPc
        rw [hsz] at hpeq
        exact .inl ⟨hphi, hpeq⟩
    | false =>
      simp only [hphi, Bool.false_eq_true, ↓reduceIte] at hSk1 ⊢
      have hlt_db : proBound ir inp + k < doorBound ir inp := by unfold doorBound; omega
      have h32 : proBound ir inp + k < 2 ^ 32 := by have := hSk.1; omega
      have htid_nat : (proBound ir inp + k).toUInt32.toNat = proBound ir inp + k := toUInt32_toNat_of_lt h32
      refine ⟨by rw [withCb_tasks, mark_size, hszT], by rw [Array.size_push, hsz], fun j hj => ?_⟩
      by_cases hjk : j < k
      · rcases ih j hjk with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4⟩
        · exact .inl ⟨p1, by rw [push_get!_lt (doorState ir inp st k).2 _ (by omega)]; exact p2⟩
        · refine .inr ⟨p1, by rw [push_get!_lt (doorState ir inp st k).2 _ (by omega)]; exact p2, p3, ?_⟩
          rw [withCb_tasks, mark_offs _ _ hsk_k, set!_get!_ne _ (by rw [htid_nat, p3]; omega)]
          exact p4
      · have e : j = k := by omega
        subst e
        have hpeq := push_get!_eq (doorState ir inp st j).2 (proBound ir inp + j).toUInt32
        rw [hsz] at hpeq
        refine .inr ⟨hphi, hpeq, htid_nat, ?_⟩
        rw [withCb_tasks, mark_get hsk_k (by rw [htid_nat, hszT]; omega)]

variable (h : DriverFits ir plan)
include h

theorem mid_pool : PoolLe (sMid ir (drvInp plan)).1.coldRawPool (endPool ir plan) := by
  have w1 : Walk 0 (sMid ir (drvInp plan)).1 (sDoors ir (drvInp plan)).1 :=
    walk_doorsPhase 0 ir _ _ (Nat.zero_le _) (doorBound_le_sMid ir (drvInp plan))
  have w2 : Walk 0 (sDoors ir (drvInp plan)).1 (sStubs ir (drvInp plan)) := walk_sharedStubs _ ir _ _
  have w4 := pad_walk ir (drvInp plan) 0
  have w5 : Walk 0 (sShared ir (drvInp plan)) (sExit ir (drvInp plan)) := walk_exitPhase _ ir _ _
  have w6 : Walk 0 (sExit ir (drvInp plan)) (sFault ir (drvInp plan)) := walk_faultPhase _ ir _ _
  have p4 := w4.tasks.pool
  rw [pool_mark] at p4
  rw [show endPool ir plan = _ from (pool_tail ir (drvInp plan)).1]
  exact (((w1.tasks.pool.trans w2.tasks.pool).trans p4).trans w5.tasks.pool).trans w6.tasks.pool

private theorem finalAt_lt_table_of_fault (hcr : plan.hasCallReg = true) (h0 : 0 < ir.numSlots) {idx : Nat} {b b' : CodeBuf}
    (L : LabelAt ir plan idx b b') (gF : Grew b (sFault ir (drvInp plan)).cb) :
    finalAt ir plan idx < finalAt ir plan (ir.numSlots + 7) := by
  have Q := compiled_pcTable h hcr h0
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
  have e2 : finalAt ir plan idx ≤ finalAt ir plan (ir.numSlots + 17) := by
    unfold finalAt
    rw [L.offset, P.offset]
    have g2 := X64BlockRun.fault_to_shared h
    have g3 : Grew (sFaultShared ir (drvInp plan)).cb (sFaultTable ir (drvInp plan)).cb :=
      (((((((r_refresh ir _ hf hk).tab.cb.trans (r_load ir _ hf hk).tab.cb).trans (r_store ir _ hf hk).tab.cb).trans
        (r_syscall ir _ hf hk).tab.cb).trans (r_extLoad ir _ hf hk).tab.cb).trans (r_extStore ir _ hf hk).tab.cb).trans
        ((r_runEntry ir _ hf hk).tab.cb.trans (r_midEntry ir _ hf hk).tab.cb)).trans
        ((r_core ir _ hf hk h.small).tab.cb.trans (r_faultTable ir _ hf hk).tab.cb)
    have V := L.valid
    rw [L.offset] at V
    exact remap_mono wf _ ((gF.trans g2).trans g3).le V
  omega

/-- A block's code lies in front of the pc table. -/
theorem finalAt_lt_table (hcr : plan.hasCallReg = true) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size) :
    finalAt ir plan ((drvInp plan).block i).startPc.toNat < finalAt ir plan (ir.numSlots + 7) := by
  have L := compiled_block h hs hi
  obtain ⟨g1, -⟩ := X64BlockRun.hot_to_fault ir plan (i := i + 1) hi
  have w2 := walk_block ir (drvInp plan) i (hot_ok ir _ i)
  have g0 : Grew (labelSt ir (drvInp plan) i).cb (hot ir (drvInp plan) (i + 1)).1.cb := by
    have := w2.cb; rwa [markTargetHere_cb] at this
  exact finalAt_lt_table_of_fault h hcr (by have := hs.lt i hi; omega) L (g0.trans g1)

/-- **The door of a block with `phi ≠ 0`**: the pc table has its reserved id `proBound + id`, whose label lands in front of the door's code. -/
theorem door_label (hcr : plan.hasCallReg = true) {id : Nat} (hid : id < (drvInp plan).headers.size)
    (hphi : ((drvMeter ir (drvInp plan))[id]!.phi == 0) = false) :
    let sj := (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 id).1
    let tid := (proBound ir (drvInp plan) + id).toUInt32
    (sDoors ir (drvInp plan)).2[id]! = tid ∧ tid.toNat < doorBound ir (drvInp plan) ∧ fixedIds ir (drvInp plan) ≤ tid.toNat ∧
      LabelAt ir plan tid.toNat sj.cb sj.cb ∧ CodeBufFixupsWf sj.cb ∧ Grew sj.cb (sFault ir (drvInp plan)).cb ∧
      Grew (emitJmpRelaxFixup (emitAlu64ri32 sj.cb .add x64Cu (Int32.ofInt (drvMeter ir (drvInp plan))[id]!.phi)) (drvInp plan).headers[id]!.startPc)
        (sFault ir (drvInp plan)).cb := by
  have S := stub_stages h
  have hcr' : (drvInp plan).info.hasCallReg = true := hcr
  have hd_eq : sDoors ir (drvInp plan) = doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 (drvInp plan).headers.size := by
    unfold sDoors doorsPhase; exact ite_eq_left hcr'
  have hSdr : Small (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 (drvInp plan).headers.size).1 := by
    rw [← hd_eq]; exact S.sDoors
  have hdb := doorBound_le_sMid ir (drvInp plan)
  obtain ⟨hszD, -, hAt⟩ := doorState_at (ir := ir) (drvInp plan) (sMid ir (drvInp plan)).1 S.mid.skip hdb (drvInp plan).headers.size (Nat.le_refl _) hSdr
  have hAt := hAt id hid
  rw [← hd_eq] at hAt hszD
  obtain ⟨-, hv, htid, hoff⟩ := hAt.resolve_left (by rw [hphi]; exact fun h => absurd h.1 (by decide))
  let sj := (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 id).1
  let tid := (proBound ir (drvInp plan) + id).toUInt32
  have hB : fixedIds ir (drvInp plan) ≤ tid.toNat := by rw [htid]; unfold proBound; omega
  have hlt_db : tid.toNat < doorBound ir (drvInp plan) := by rw [htid]; unfold doorBound; omega
  have hltD : tid.toNat < (sDoors ir (drvInp plan)).1.targetOffs.size := by rw [hszD]; omega
  have hnoStub : ¬ StubId (sDoors ir (drvInp plan)).1 tid.toNat := by
    intro hst
    have hstM : StubId (sMid ir (drvInp plan)).1 tid.toNat := (doors_tasks ir (drvInp plan) (sMid ir (drvInp plan)).1).2.2.2 _ |>.mp hst
    have hstD : StubId (sDeopt ir (drvInp plan)) tid.toNat := (mid_tasks ir (drvInp plan) (sDeopt ir (drvInp plan))).2 _ |>.mp hstM
    have hgd := good_deopt_door h
    have hge : doorBound ir (drvInp plan) ≤ tid.toNat := by
      rcases hstD with ⟨f, hf, hfe⟩ | ⟨e, he, hee⟩ | ⟨k, v, hk, hve⟩
      · rw [← hfe]; exact (hgd.ids.fault f hf).1
      · rw [← hee]; exact (hgd.ids.exit e he).1
      · rw [← hve]; exact (hgd.ids.shared k v hk).1
    omega
  have H := shared_step ir (drvInp plan)
  have X := exit_step ir (drvInp plan)
  obtain ⟨_, zP, _, exP, faP, _⟩ := H.fold_facts (stubList (sDoors ir (drvInp plan)).1) (sDoors ir (drvInp plan)).1
  have k0 := H.fold_keep (i := tid.toNat) (stubList (sDoors ir (drvInp plan)).1) (sDoors ir (drvInp plan)).1 S.sStubs.1 S.doors.skip hltD
    fun b hb e => hnoStub (.inr (.inr ⟨b.1, b.2, mem_stubList.mp hb, e⟩))
  have hsh : (sShared ir (drvInp plan)).targetOffs = ((sStubs ir (drvInp plan)).markTargetHere
      (drvTargets ir (drvInp plan)).directDepthFault).targetOffs := by rw [shared_eq, withCb_tasks]
  obtain ⟨_, m2, m3, _⟩ := mark_tasks (sStubs ir (drvInp plan)) (drvTargets ir (drvInp plan)).directDepthFault
  have hexS : (sShared ir (drvInp plan)).exitStubs = (sDoors ir (drvInp plan)).1.exitStubs := by
    rw [shared_eq, withCb_tasks, m3]; exact exP
  have hfaS : (sShared ir (drvInp plan)).faultStubs = (sDoors ir (drvInp plan)).1.faultStubs := by
    rw [shared_eq, withCb_tasks, m2]; exact faP
  have hP : tid.toNat < (sStubs ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le hltD zP
  have iS : tid.toNat < (sShared ir (drvInp plan)).targetOffs.size := by rw [hsh, mark_size]; exact hP
  have hdf : (drvTargets ir (drvInp plan)).directDepthFault.toNat = ir.numSlots + 15 :=
    fixed_toNat ir (drvInp plan) (fixedIds_lt h) (k := 15) (by decide)
  have k1 : (sShared ir (drvInp plan)).targetOffs[tid.toNat]! = (sStubs ir (drvInp plan)).targetOffs[tid.toNat]! := by
    rw [hsh, mark_offs _ _ S.stubs.skip, set!_get!_ne _ (by rw [hdf]; unfold fixedIds at hB; omega)]
  have hEsz := S.sExit.1
  have hEf := exit_fold ir (drvInp plan)
  rw [hEf] at hEsz
  obtain ⟨_, zE, _, _, faE, _⟩ := X.fold_facts (sShared ir (drvInp plan)).exitStubs.toList (sShared ir (drvInp plan))
  have k2 := X.fold_keep (i := tid.toNat) _ _ hEsz S.shared.skip iS fun x hx e => hnoStub (.inr (.inl ⟨x, by
    rw [← hexS]; exact Array.mem_toList_iff.mp hx, e⟩))
  rw [← hEf] at zE faE k2
  have hltE : tid.toNat < (sExit ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le iS zE
  have hkeepF : (sFault ir (drvInp plan)).targetOffs[tid.toNat]! = sj.cb.bytes.size.toUInt32 := by
    rw [fault_keep h hltE fun f hf e => hnoStub (.inl ⟨f, by rw [← hfaS, ← faE]; exact hf, e⟩), k2, k1]; exact k0.trans hoff
  have wMidSj : Walk (fixedIds ir (drvInp plan)) (sMid ir (drvInp plan)).1 sj :=
    walk_doorState_from _ (drvInp plan) _ (by unfold proBound; omega) hdb (Nat.zero_le id) (Nat.le_of_lt hid)
  have wSjDr : Walk (fixedIds ir (drvInp plan)) sj (sDoors ir (drvInp plan)).1 := by
    rw [hd_eq]; exact walk_doorState_from _ (drvInp plan) _ (by unfold proBound; omega) hdb (Nat.le_of_lt hid) (Nat.le_refl _)
  have gSj : Good (fixedIds ir (drvInp plan)) sj := wMidSj.good (wSjDr.small S.sDoors) S.mid
  have gDrF : Grew (sDoors ir (drvInp plan)).1.cb (sFault ir (drvInp plan)).cb := by
    have w3 : Walk 0 (sDoors ir (drvInp plan)).1 (sStubs ir (drvInp plan)) := walk_sharedStubs _ ir _ _
    have w4 := pad_walk ir (drvInp plan) 0
    have w5 : Walk 0 (sShared ir (drvInp plan)) (sExit ir (drvInp plan)) := walk_exitPhase _ ir _ _
    have w6 : Walk 0 (sExit ir (drvInp plan)) (sFault ir (drvInp plan)) := walk_faultPhase _ ir _ _
    have g4 : Grew (sStubs ir (drvInp plan)).cb (sShared ir (drvInp plan)).cb := by
      have := w4.cb; rwa [markTargetHere_cb] at this
    exact ((w3.cb.trans g4).trans w5.cb).trans w6.cb
  have wFlt := walk_faultPhase 0 ir (drvInp plan) (sExit ir (drvInp plan))
  have hltF : tid.toNat < (sFault ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le hltE wFlt.size
  have L : LabelAt ir plan tid.toNat sj.cb sj.cb :=
    label_front h gSj.wf (Grew.refl sj.cb) (wSjDr.cb.trans gDrF) hltF (by unfold fixedIds at hB; omega) (dyn_not_tail hB) hkeepF
  refine ⟨hv, hlt_db, hB, L, gSj.wf, wSjDr.cb.trans gDrF, ?_⟩
  have wN : Walk 0 (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 (id + 1)).1 (sDoors ir (drvInp plan)).1 := by
    rw [hd_eq]; exact walk_doorState_from 0 (drvInp plan) _ (Nat.zero_le _) hdb hid (Nat.le_refl _)
  have eN : (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 (id + 1)).1.cb = emitJmpRelaxFixup (emitAlu64ri32 sj.cb .add x64Cu
      (Int32.ofInt (drvMeter ir (drvInp plan))[id]!.phi)) (drvInp plan).headers[id]!.startPc := by
    change (doorNext ir (drvInp plan) id (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 id)).1.cb = _
    unfold doorNext
    rw [hphi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [withCb_cb, markTargetHere_cb]
  rw [← eN]
  exact wN.cb.trans gDrF

/-- The pc-table target of block `id` (its label when `phi = 0`, else its reserved door `proBound + id`) lies in `[0, doorBound)` and in front of the pc table. -/
theorem door_lt_table (hcr : plan.hasCallReg = true) (hs : StartsWf ir (drvInp plan)) {id : Nat} (hid : id < (drvInp plan).headers.size)
    (hhd : (drvInp plan).headers[id]!.startPc.toNat = ((drvInp plan).block id).startPc.toNat) :
    let v := (sDoors ir (drvInp plan)).2[id]!
    v.toNat < (compileX64CodeBuf ir plan).2.size ∧
      v.toNat < doorBound ir (drvInp plan) ∧
      finalAt ir plan v.toNat < (compileX64 ir plan).code.size ∧
      finalAt ir plan v.toNat < finalAt ir plan (ir.numSlots + 7) := by
  have S := stub_stages h
  have hcr' : (drvInp plan).info.hasCallReg = true := hcr
  have hd_eq : sDoors ir (drvInp plan) = doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 (drvInp plan).headers.size := by
    unfold sDoors doorsPhase; exact ite_eq_left hcr'
  have hSdr : Small (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 (drvInp plan).headers.size).1 := by
    rw [← hd_eq]; exact S.sDoors
  have hdb := doorBound_le_sMid ir (drvInp plan)
  obtain ⟨hszD, -, hAt⟩ := doorState_at (ir := ir) (drvInp plan) (sMid ir (drvInp plan)).1 S.mid.skip hdb (drvInp plan).headers.size (Nat.le_refl _) hSdr
  have hAt := hAt id hid
  rw [← hd_eq] at hAt hszD
  rcases hAt with ⟨-, hv⟩ | ⟨hphi, hv, htid, hoff⟩
  · have L := compiled_block h hs hid
    have hlt_n := hs.lt id hid
    have hF := finalAt_lt_table h hcr hs hid
    dsimp only; rw [hv, hhd]
    exact ⟨L.lt, by unfold doorBound proBound fixedIds; omega, L.inside, hF⟩
  · obtain ⟨-, hlt_db, hB, L, -, g, -⟩ := door_label h hcr hid (by assumption)
    dsimp only; rw [hv]
    exact ⟨L.lt, hlt_db, L.inside, finalAt_lt_table_of_fault h hcr (by have := hs.lt id hid; omega) L g⟩

theorem doorBound_lt (hn : ir.numSlots + 2 * plan.blocks.size + 21 < 2 ^ 30) : doorBound ir (drvInp plan) < 2 ^ 30 := by
  have hhd_sz : (drvInp plan).headers.size = plan.blocks.size := MachPlanSliceProofs.ofPlan_headers_size plan
  have hpro_le : (drvPro ir (drvInp plan)).2 ≤ (drvInp plan).headers.size :=
    Nat.le_trans (X64DirectPro.buildDirectProMap_count_le ir (drvInp plan).headers (fixedIds ir (drvInp plan)) (by unfold fixedIds; omega))
      (countProIds_le _ _ _)
  unfold doorBound proBound fixedIds
  omega

/-- The table's word for a block is its label: labels have fewer than 30 bits, so the mask keeps them. -/
theorem tableValue_leader (hcr : plan.hasCallReg = true) (T : TargetsOk ir plan) (hs : StartsWf ir (drvInp plan))
    (hn : ir.numSlots + 2 * plan.blocks.size + 21 < 2 ^ 30) {id pc : Nat} (hid : id < (drvInp plan).headers.size) (hpc : pc < ir.numSlots)
    (ht : (drvInp plan).targets[pc]! = id + 1) (hb : id + 1 < X64Stream.midBase)
    (hhd : (drvInp plan).headers[id]!.startPc.toNat = ((drvInp plan).block id).startPc.toNat) :
    tableValue ir plan pc = (sDoors ir (drvInp plan)).2[id]! := by
  have hltD := (door_lt_table h hcr hs hid hhd).2.1
  have hD := doorBound_lt h hn
  have small : (sDoors ir (drvInp plan)).2[id]!.toNat < 2 ^ 30 := Nat.lt_trans hltD hD
  unfold tableValue pcValue
  have e0 : ((id + 1 == 0) = false) := beq_eq_false_iff_ne.mpr (by omega)
  have en : (if pc < (drvInp plan).targets.size then (drvInp plan).targets[pc]! else 0) = id + 1 := by
    rw [ite_eq_left (by rw [T.size]; exact hpc), ht]
  dsimp only
  rw [en, e0, ite_eq_right (by decide), ite_eq_left hb, Nat.add_sub_cancel, ite_eq_left hid]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, show (0x3fffffff : UInt32).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]

/-- **The pc table and the pool of a compiled program.** Each leader slot points to its reserved door (its own label when `phi = 0`),
    with every door id structurally `< 2 ^ 30` from `ir.numSlots + 2 * plan.blocks.size + 21 < 2 ^ 30`. -/
theorem compiled_midTable (hcr : plan.hasCallReg = true) (T : TargetsOk ir plan) (hs : StartsWf ir (drvInp plan))
    (hn : ir.numSlots + 2 * plan.blocks.size + 21 < 2 ^ 30) (base : Addr) :
    MidTable ir (compileX64 ir plan).code (finalAt ir plan (ir.numSlots + 17)) (finalAt ir plan (ir.numSlots + 7)) base
      (fun pc => finalAt ir plan (tableValue ir plan pc).toNat) := by
  have hhd_sz : (drvInp plan).headers.size = plan.blocks.size := MachPlanSliceProofs.ofPlan_headers_size plan
  have hdb_lt := doorBound_lt h hn
  obtain ⟨m1, m2⟩ := mid_state (ir := ir) hcr
  have hle := mid_pool h
  have hsmall := pool_small h
  have hf0 := (pool_front (ir := ir) (plan := plan))
  have hmid : PoolLe (sDeopt ir (drvInp plan)).coldRawPool (sMid ir (drvInp plan)).1.coldRawPool := by
    rw [m1]; exact poolLe_addMid _ _ _ _
  have hw := hle.words.1
  have D : Dict (sDeopt ir (drvInp plan)).coldRawPool := hf0.dict (by have := hmid.words.1; omega) (dict_init _)
  obtain ⟨hO, hE, hZ⟩ := midEntries_spec ir (drvInp plan).targets.size (fun pc => decide ((drvInp plan).targets[pc]! ≥ X64Stream.midBase)) D
    (by rw [← m1]; omega)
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
    obtain ⟨hsz, hltD, hins, hF⟩ := door_lt_table h hcr hs hid (hhd.trans hst.symm)
    have ev := tableValue_leader h hcr T hs hn hid hpc ht hb (hhd.trans hst.symm)
    have hv : ¬ tableValue ir plan pc ≥ 0x40000000 := by
      rw [ev, ge_iff_le, UInt32.le_iff_toNat_le]; show ¬ 2 ^ 30 ≤ _; omega
    have Q := compiled_pcTable h hcr (by omega)
    have hT : finalAt ir plan (ir.numSlots + 7) < 2 ^ 31 := Nat.lt_trans Q.inside h.image
    have hlt' : finalAt ir plan (tableValue ir plan pc).toNat < finalAt ir plan (ir.numSlots + 7) := by rw [ev]; exact hF
    refine ⟨_, (compiled_pcEntry h hcr hpc).2 hv (by rw [ev]; exact hsz), ?_, by rw [ev]; exact hins, ?_⟩
    · generalize finalAt ir plan (tableValue ir plan pc).toNat = K at hlt'
      generalize finalAt ir plan (ir.numSlots + 7) = Tt at hlt' hT
      rw [BitVec.msb_eq_toInt]
      show decide ((Int32.ofInt ((K : Int) - (Tt : Int))).toInt < 0) = true
      rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]
      exact decide_eq_true (by omega)
    · rw [BitVec.add_comm]
      exact Trjitt.Emit.X64Stepper.rel32_target_exact base _ _ hT (by omega)

end

#trjitt_verify_axioms door_lt_table
#trjitt_verify_axioms compiled_midTable

end Trjitt.Backend.X64ColdCompiled
