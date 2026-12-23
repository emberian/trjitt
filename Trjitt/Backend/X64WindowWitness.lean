import Trjitt.Backend.X64ColdFits
import Trjitt.Backend.X64ProgramWitness

/-!
# A compiled program whose blocks share a window check

      0: ldxb r2, [r1]     3: ldxb r4, [r1]       6: exit
      1: ldxb r3, [r1+1]   4: ldxb r5, [r1+2]
      2: jne r2, r3, 6     5: jne r4, r5, 6

After the full pipeline blocks `[0, 3)` and `[3, 6)` are guarded slices. The first checks three bytes at `r1`, one more than it reads,
and hands the window to the second (`shape`). `windowed_run`: the image runs as the guest does, for every meter and every value of the
registers, with nothing assumed. The shared stubs are kept in a hash map whose index is a machine word of unknown width, which the
kernel cannot compute. `hot_eq` looks the one stub up with the map's laws, and leaves the rest of the emission to the kernel, for any map.
-/

namespace Trjitt.Backend.X64WindowWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder Trjitt.Backend.X64EmitOps Trjitt.Backend.X64CodeBuf
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdOoc Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.ColdOp
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64ColdFits Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck

set_option maxRecDepth 8192

def text : ByteArray := ByteArray.mk #[
  0x71, 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 0: ldxb r2, [r1]
  0x71, 0x13, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: ldxb r3, [r1+1]
  0x5d, 0x32, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: jne r2, r3, 6
  0x71, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 3: ldxb r4, [r1]
  0x71, 0x15, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, -- 4: ldxb r5, [r1+2]
  0x5d, 0x54, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 5: jne r4, r5, 6
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 6: exit

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def ir : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw prog text)
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- The check the first block makes for both. -/
def guard : WindowGuardPlan := ⟨0, false, 1, 0, 3, false, 0⟩

abbrev inp : X64Stream.Input := drvInp plan

theorem shape : ir.numSlots = 7 ∧ plan.blocks.size = 3 ∧ plan.hasCallReg = false ∧ plan.hasSyscalls = false ∧ plan.coldOocDescs.size = 3 ∧
    ir.entryPc = 0 ∧ plan.hasInternalCalls = false := by decide +kernel

/-- **The first block hands its check to the second**, whose first slice has the private label. -/
theorem shares : routedAt ir inp 0 = true ∧ routedAt ir inp 1 = false ∧ guardsOf (kindAt ir inp 0) = [guard] := by decide +kernel

/-! ## The emission, with the stub looked up -/

/-- The first slice of a block and the other one. -/
def sl0 (i : Nat) : MachSlice := (inp.block i).slices[0]!
def sl1 (i : Nat) : MachSlice := (inp.block i).slices[1]!
def g (i : Nat) : WindowGuardPlan := (guardsOf (kindAt ir inp i))[0]!
def ooc (i : Nat) : UInt32 := oocId ir inp i

/-- Behind the debit of block `i`, emitted from `x`. -/
def debitOf (i : Nat) (x : EmitState) : EmitState :=
  (blockOpen (blockIn ir inp i x) (clearAt ir inp i) (inp.block i).startPc).withCb fun b =>
    emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 (inp.block i).blockMaxCu)) .l (ooc i)

/-- The state a guarded slice asks for its stub in. -/
def asking (D : EmitState) : EmitState := (armed D).allocTarget.1.allocTarget.1

/-- A guarded slice emitted from `D`, given what the table of stubs answers. -/
def sliceWith (i : Nat) (w1 : Bool) (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (D : EmitState)
    (p : EmitState × UInt32) : EmitState :=
  let m := (p.1.withCb fun b => emitX64DeadSiblingGuard b (g i) frameOffRoWinTbl (fpMiss (armed D))).markTargetHere (fpAfter (armed D))
  let B := emitX64SliceBody ir (hotPlan inp) (bodyMark m body) (sl0 i).startPc.toNat (sl0 i).endPc.toNat (inp.block i).blockMaxCu.toNat
    (sl0 i).cuConsumedBefore.toNat false w1 false (drvXmm ir inp)
  ((emitCoveredEdge ir (hotPlan inp) B (sl0 i).endPc.toNat route).markTargetHere D.allocTarget.1.allocTarget.2).pushColdDeopt
    { targetId := D.allocTarget.2, blockEndPc := (inp.block i).endPc, blockMaxCu := (inp.block i).blockMaxCu, startPc := (sl0 i).startPc,
      endPc := (sl0 i).endPc, cuConsumedBefore := (sl0 i).cuConsumedBefore, rejoinTgt := D.allocTarget.1.allocTarget.2,
      external := some (fpMiss (armed D), fpAfter (armed D), p.2) }

/-- The branch behind a guarded slice, and the end of the block. -/
def closing (i : Nat) (x : EmitState) : EmitState :=
  blockTail ir plan i (emitX64Slice ir (hotPlan inp) x (inp.block i) { sl1 i with kind := .plain } none none (drvXmm ir inp))

/-- The stub of both blocks. -/
def key : SharedStub := .external 0 false 3

/-- A state with the table `m` that has the stub. -/
def withStub (t : EmitState) (m : Std.HashMap SharedStub UInt32) : EmitState :=
  match t with
  | ⟨⟨a, b, c, d, e, f, _, p, _, s⟩, cb⟩ => ⟨⟨a, b, c, d, e, f, m, p, true, s⟩, cb⟩

def D0 : EmitState := debitOf 0 (hot ir inp 0).1
def id0 : UInt32 := (asking D0).allocTarget.2
def X1 (w1 : Bool) (m : Std.HashMap SharedStub UInt32) : EmitState :=
  closing 0 (sliceWith 0 w1 none (routeAt ir inp 0 (hot ir inp 0).1) D0 (withStub (asking D0).allocTarget.1 m, id0))
def D1 (w1 : Bool) (m : Std.HashMap SharedStub UInt32) : EmitState := debitOf 1 (X1 w1 m)
def X2 (w1 w2 : Bool) (m : Std.HashMap SharedStub UInt32) : EmitState :=
  closing 1 (sliceWith 1 w2 ((routeAt ir inp 0 (hot ir inp 0).1).map Prod.fst) none (D1 w1 m) (asking (D1 w1 m), id0))
/-- The state behind the last block. -/
def X3 (w1 w2 : Bool) (m : Std.HashMap SharedStub UInt32) : EmitState :=
  blockTail ir plan 2 (goE ir (blockEnv (hotPlan inp) (inp.block 2) (drvXmm ir inp)) (inp.block 2).startPc.toNat 0
    ((inp.block 2).endPc.toNat - (inp.block 2).startPc.toNat + 1) (debitOf 2 (X2 w1 w2 m)).toEmitTasks (debitOf 2 (X2 w1 w2 m)).cb)

/-- What the size of the image asks of the state behind the hot code. -/
def hotOk (s : EmitState) : Bool :=
  decide (s.cb.bytes.size ≤ 2 ^ 19) && (decide (s.exitStubs.size ≤ 2 ^ 16) && (decide (s.faultStubs.size ≤ 2 ^ 16) &&
    (decide (s.faultDescs.size ≤ 2 ^ 16) && (decide (s.coldRawPool.words.size ≤ 2 ^ 19) && (decide (s.coldRawPool.refs.size ≤ 2 ^ 19) &&
    (decide (s.coldDeopts.toList.length ≤ 2 ^ 10) && decide (taskSpan s.coldDeopts.toList ≤ 2 ^ 14)))))))

theorem wf : TargetIrWf ir :=
  optimizePackedFusedFull_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified
    (by decide +kernel)) (fresh_lifted _ _)

/-- A fresh stub. -/
theorem stub_new {t : EmitState} (h : t.sharedStubs = {}) :
    t.stubFor key = (withStub t.allocTarget.1 (({} : Std.HashMap SharedStub UInt32).insert key t.allocTarget.2), t.allocTarget.2) := by
  rcases t with ⟨⟨a, b, c, d, e, f, m, p, l, s⟩, cb⟩
  replace h : m = {} := h
  subst h
  unfold EmitState.stubFor
  simp only [Std.HashMap.getElem?_empty]
  unfold withStub key EmitState.allocTarget
  simp only [Bool.or_true, Bool.or_false]

/-- A known stub. -/
theorem stub_old {t : EmitState} {id : UInt32} (h : t.sharedStubs = ({} : Std.HashMap SharedStub UInt32).insert key id) :
    t.stubFor key = (t, id) := by
  unfold EmitState.stubFor
  rw [h, Std.HashMap.getElem?_insert_self]

/-- What block `i` asks of the vector registers. -/
def sliceFacts (i : Nat) : Bool :=
  !spills ir (sl0 i) (g i) && ((hintAt ir plan (sl0 i).startPc.toNat).first.xmm == 0 &&
    ((hintAt ir plan (sl0 i).startPc.toNat).save0 == 0 && (hintAt ir plan (sl0 i).startPc.toNat).save1 == 0))

/-- The slices of a covered block are covered. -/
theorem slices_mem {i : Nat} {Q : Nat → IrOpView → Prop} {fast : Bool} {l : List MachSlice} {pc cu : Nat} (h : SlicesOk ir plan i fast Q l pc cu) : ∀ sl ∈ l, SliceOk ir plan i fast Q sl := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons sl l h _ _ _ _ ih => exact fun x hx => (List.mem_cons.mp hx).elim (fun e => by rw [e]; exact h) (ih x)

/-- What the planner guarantees of the slices of block `i`. -/
theorem slices_ok {i : Nat} (hi : i < plan.blocks.size) (hne : (inp.block i).slices.isEmpty = false) :
    SlicesOk ir plan i (X64Safe.fastOf ir) (SlotQ ir plan (X64Safe.fastOf ir)) (inp.block i).slices.toList (inp.block i).startPc.toNat 0 :=
  ((X64PlannedCover.block_ok (cfg := FastFrontend.buildBlockBoundsCfg ir) wf (wf.heads (by decide +kernel)) hi).1.body.resolve_left fun h => by
    have h1 : (inp.block i).slices.isEmpty = true := h.1
    rw [hne] at h1; cases h1).2

/-- A guarded slice that shares its check. -/
theorem guard_ok {i : Nat} (hi : i < plan.blocks.size) (hne : (inp.block i).slices.isEmpty = false) (hm : sl0 i ∈ (inp.block i).slices.toList) (hk : slKind ir plan i (sl0 i) = .guarded1 (g i))
    (hsh : slRoute ir plan i (sl0 i) ≠ none ∨ slBody ir plan i (sl0 i) ≠ none) : GuardOk ir plan i (X64Safe.fastOf ir) (sl0 i) (g i) none := by
  have key := slices_mem (slices_ok hi hne) _ hm
  cases key with
  | plain h => rw [hk] at h; cases h
  | lone _ h => exact (hsh.elim (fun x => x h.route) fun x => x h.body).elim
  | pubkey _ _ h => have := h.kind; rw [hk] at this; cases this
  | guarded g0 g1 h =>
    have := h.kind
    rw [hk] at this
    cases g1 with
    | none => cases this; exact h
    | some => cases this

/-- A guarded slice that shares its check, with its stub singled out. -/
theorem slice_eq {i : Nat} (hi : i < plan.blocks.size) (hne : (inp.block i).slices.isEmpty = false) (hm : sl0 i ∈ (inp.block i).slices.toList) (h : sliceFacts i = true) (hk : slKind ir plan i (sl0 i) = .guarded1 (g i)) (h0 : (g i).winSlot = 0)
    (h1 : (g i).writable = false) (hsh : slRoute ir plan i (sl0 i) ≠ none ∨ slBody ir plan i (sl0 i) ≠ none) :
    ∃ w1, ∀ D, emitSl ir plan i D (sl0 i) = sliceWith i w1 (slBody ir plan i (sl0 i)) (slRoute ir plan i (sl0 i)) D
      ((asking D).stubFor (.external (g i).winSlot (g i).writable (g i).span)) := by
  simp only [sliceFacts, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨hs, x1, x2, x3⟩ := h
  have G := guard_ok hi hne hm hk hsh
  obtain ⟨-, est⟩ := stop_shared (g1 := none) hsh
  obtain ⟨sp0, sp1⟩ := G.span (g i) List.mem_cons_self
  have hsp := (spill_shared G hsh (g i) List.mem_cons_self).trans hs
  have e0 : (spillsOf ir plan i (sl0 i) (g i) none).1 = false := by unfold spillOf at hsp; rw [h0] at hsp; exact hsp
  refine ⟨(spillsOf ir plan i (sl0 i) (g i) none).2, fun D => ?_⟩
  have FP : firstPart ir plan i D (sl0 i) (g i) none = (fpEnd (armed D) (g i) false, some (fpMiss (armed D), fpAfter (armed D), (fpStub (armed D) (g i)).2)) := by
    unfold firstPart firstOut
    rw [x1, hsp, beq_self_eq_true, ite_eq_left rfl, firstProbe_parts _ _ _ _ sp0 sp1]
  rw [emitSl_guarded G, est, go_done ir _ _ _ _ _ _ (Nat.le_refl _)]
  unfold guardOut edgePart bodyPart guardsPart replayOf secondOut saveWindows
  rw [FP, est, e0, x2, x3]
  unfold fpEnd fpMark fpStub sliceWith asking
  simp only [Bool.false_eq_true, ↓reduceIte, h1, beq_self_eq_true, UInt32.ofNat_toNat, Bool.and_self]

theorem parts0 : sliceFacts 0 = true ∧ g 0 = guard ∧
    (sl0 0).startPc = (inp.block 0).startPc ∧ (sl1 0).startPc ≠ (inp.block 0).startPc := by decide +kernel
theorem parts1 : sliceFacts 1 = true ∧ g 1 = guard ∧
    (sl0 1).startPc = (inp.block 1).startPc ∧ (sl1 1).startPc ≠ (inp.block 1).startPc := by decide +kernel
theorem kind0 : slKind ir plan 0 (sl0 0) = .guarded1 (g 0) := by kernel_rfl
theorem kind1 : slKind ir plan 1 (sl0 1) = .guarded1 (g 1) := by kernel_rfl
theorem rest0 : (sl1 0).kind = .plain := by kernel_rfl
theorem rest1 : (sl1 1).kind = .plain := by kernel_rfl
theorem list0 : (inp.block 0).slices.toList = [sl0 0, sl1 0] := by kernel_rfl
theorem list1 : (inp.block 1).slices.toList = [sl0 1, sl1 1] := by kernel_rfl
theorem list2 : (inp.block 2).slices.isEmpty = true := by kernel_rfl

/-- What ties a block to its emission. -/
def blockFacts (i : Nat) : Bool :=
  decide ((inp.block i).endPc.toNat ≤ ir.numSlots) && (oocTgtAt ir inp i == some (ooc i) &&
    ((LoopSuperblock.select? ir (inp.block i) (kindAt ir inp i) (if childOocAt ir inp i == 0xffffffff then none else childAt inp i)).isNone &&
    (!(inp.block i).slices.isEmpty && decide (0 < (inp.block i).blockMaxCu.toNat))))

theorem facts : blockFacts 0 = true ∧ blockFacts 1 = true := by decide +kernel

theorem facts2 : 0 < (inp.block 2).blockMaxCu.toNat ∧ oocTgtAt ir inp 2 = some (ooc 2) ∧
    (LoopSuperblock.select? ir (inp.block 2) (kindAt ir inp 2) (if childOocAt ir inp 2 == 0xffffffff then none else childAt inp 2)).isNone = true := by
  decide +kernel

theorem block_eq {i : Nat} (hi : i < plan.blocks.size) (h : blockFacts i = true) : (hot ir inp (i + 1)).1 =
    blockTail ir plan i ((inp.block i).slices.toList.foldl (emitSl ir plan i) (debitOf i (hot ir inp i).1)) := by
  simp only [blockFacts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h3' : LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
      (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) = none := by simpa using h3
  exact (block_chain h1 (fun _ => slotQ_emitted rfl rfl) (fun _ _ h => SlotOk.meta h.1) h2 h3' h4 h5
    (slices_ok hi h4)).2

/-- A plain slice binds no label and goes nowhere of its own. -/
theorem plain_eq {i : Nat} {sl : MachSlice} (h : slKind ir plan i sl = .plain) (x : EmitState) : emitSl ir plan i x sl =
    emitX64Slice ir (hotPlan inp) x (inp.block i) { sl with kind := .plain } none none (drvXmm ir inp) := by
  rw [emitSl_eq, h]; rfl

theorem later_kind {i : Nat} {sl : MachSlice} (h : sl.startPc ≠ (inp.block i).startPc) (hk : sl.kind = .plain) : slKind ir plan i sl = .plain := by
  unfold slKind; rw [ite_eq_right (by simpa using h)]; exact hk

/-- The table with the one stub. -/
abbrev table : Std.HashMap SharedStub UInt32 := ({} : Std.HashMap SharedStub UInt32).insert key id0

theorem asks0 : (asking D0).sharedStubs = {} := by kernel_rfl
theorem asks1 : ∀ (w1 : Bool) (m : Std.HashMap SharedStub UInt32), (asking (D1 w1 m)).sharedStubs = m := fun w1 m => by cases w1 <;> kernel_rfl
theorem keeps : ∀ (w1 w2 : Bool) (m : Std.HashMap SharedStub UInt32), (X3 w1 w2 m).sharedStubs = m := fun w1 w2 m => by
  cases w1 <;> cases w2 <;> kernel_rfl

/-- **The hot code of the program**, with the stub looked up. -/
theorem hot_eq : ∃ w1 w2, sHot ir inp = X3 w1 w2 table := by
  obtain ⟨p1, p3, p5, p6⟩ := parts0
  obtain ⟨q1, q3, q5, q6⟩ := parts1
  obtain ⟨f0, f1⟩ := facts
  obtain ⟨c2, o2, d2⟩ := facts2
  obtain ⟨r0, r1, -⟩ := shares
  have n0 : 0 < plan.blocks.size := by rw [shape.2.1]; decide
  have n1 : 1 < plan.blocks.size := by rw [shape.2.1]; decide
  have key0 : SharedStub.external (g 0).winSlot (g 0).writable (g 0).span = key := by rw [p3]; rfl
  have key1 : SharedStub.external (g 1).winSlot (g 1).writable (g 1).span = key := by rw [q3]; rfl
  have b0 : slBody ir plan 0 (sl0 0) = none ∧ slRoute ir plan 0 (sl0 0) = routeAt ir inp 0 (hot ir inp 0).1 := by
    unfold slBody slRoute; rw [p5, beq_self_eq_true, ite_eq_left rfl, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
  have b1 : slBody ir plan 1 (sl0 1) = (routeAt ir inp 0 (hot ir inp 0).1).map Prod.fst ∧ slRoute ir plan 1 (sl0 1) = none := by
    unfold slBody slRoute; rw [q5, beq_self_eq_true, ite_eq_left rfl, ite_eq_left rfl]
    exact ⟨rfl, by unfold routeAt; rw [r1]; rfl⟩
  obtain ⟨w1, e0⟩ := slice_eq n0 (by rw [← Array.isEmpty_toList, list0]; rfl) (by rw [list0]; exact List.mem_cons_self) p1 kind0 (by rw [p3]; rfl) (by rw [p3]; rfl) (.inl (by rw [b0.2]; unfold routeAt; rw [r0]; simp))
  obtain ⟨w2, e1⟩ := slice_eq n1 (by rw [← Array.isEmpty_toList, list1]; rfl) (by rw [list1]; exact List.mem_cons_self) q1 kind1 (by rw [q3]; rfl) (by rw [q3]; rfl) (.inr (by rw [b1.1]; unfold routeAt; rw [r0]; simp))
  have h1 : (hot ir inp 1).1 = X1 w1 table := by
    rw [block_eq n0 f0, list0]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show debitOf 0 (hot ir inp 0).1 = D0 from rfl, e0, plain_eq (later_kind p6 rest0), b0.1, b0.2, key0, stub_new asks0]
    rfl
  have h2 : (hot ir inp 2).1 = X2 w1 w2 table := by
    rw [block_eq n1 f1, list1]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [h1, show debitOf 1 (X1 w1 table) = D1 w1 table from rfl, e1, plain_eq (later_kind q6 rest1), b1.1, b1.2, key1, stub_old (asks1 w1 table)]
    rfl
  refine ⟨w1, w2, ?_⟩
  have e : inp.headers.size = 3 := by rw [ofPlan_headers_size]; exact shape.2.1
  unfold sHot
  rw [e, hot_door (Option.isNone_iff_eq_none.mp d2), o2, emitOrdinaryBlock_empty ir _ _ _ _ _ _ _ _ list2 c2]
  unfold X3
  rw [← h2]
  rfl

/-! ## The image -/

/-- The replays the slices queue, and what the pool and the vector plan say of them. -/
def taskKey (t : ColdDeoptTask) : Nat × Nat × Bool := (t.startPc.toNat, t.endPc.toNat, t.loopOoc.isNone)

theorem tasks_eq (w1 w2 : Bool) (m : Std.HashMap SharedStub UInt32) :
    (X3 w1 w2 m).coldDeopts.toList.map taskKey = [(0, 2, true), (3, 5, true)] := by
  cases w1 <;> cases w2 <;> kernel_rfl

/-- `taskOk`, of what `taskKey` keeps. -/
def keyOk (k : Nat × Nat × Bool) : Bool :=
  k.2.2 && (linearDeoptEnd ir k.1 k.2.1 == k.2.1 && (runTakes ir k.1 k.2.1 0 &&
    ((X64Xmm.hint (drvXmm ir inp) k.1).invalidate == 0 && (X64Xmm.hint (drvXmm ir inp) k.1).repair.isEmpty)))

theorem keys_ok : [(0, 2, true), (3, 5, true)].all keyOk = true := by decide +kernel

theorem tasks_ok (w1 w2 : Bool) (m : Std.HashMap SharedStub UInt32) :
    ((X3 w1 w2 m).coldDeopts.toList.all fun t => taskOk ir inp t) = true := by
  have h := keys_ok
  rw [← tasks_eq w1 w2 m, List.all_map] at h
  exact h

theorem hot_all (w1 w2 : Bool) (m : Std.HashMap SharedStub UInt32) : hotOk (X3 w1 w2 m) = true := by
  cases w1 <;> cases w2 <;> kernel_rfl

theorem descs : (∀ j, j < 3 → descOk ir plan.coldOocDescs[j]! = true) ∧ descSpan plan.coldOocDescs plan.coldOocDescs.size ≤ 2 ^ 20 := by
  decide +kernel

theorem front : ColdFront ir plan := by
  obtain ⟨w1, w2, e⟩ := hot_eq
  obtain ⟨n, s, a, b, d, -, -⟩ := shape
  have h := hot_all w1 w2 table
  rw [← e] at h
  simp only [hotOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩ := h
  refine front_of_hot a b h1 ?_ ⟨h2, h3, h4⟩ ⟨h5, h6⟩ (by rw [e]; exact tasks_ok w1 w2 table) ⟨h8, h9⟩ (fun j hj => descs.1 j (by rw [← d]; exact hj)) descs.2 (by rw [d]; decide)
    (by rw [n, s, d]; decide)
  rw [e, keeps]
  refine Nat.le_trans Std.HashMap.size_insert_le ?_
  rw [Std.HashMap.size_empty]; decide

theorem fits : DriverFits ir plan := fits_of_cold front

/-- **The program is covered**, shared check included. -/
theorem covered : X64ProgramSim.Covered ir plan (X64Safe.fastOf ir) ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i :=
  X64PlannedCover.covered_of_planned wf (buildBlockBoundsCfg_callFlagsWf ir) (buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt).laid (by decide +kernel) fits

theorem image_small : (compileX64 ir plan).code.size < 2 ^ 31 - 4096 := by
  have h := size_of_cold front
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have h' := finalize_size_le (wf_compiled fits) (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
  omega

/-- **The compiled program runs as the guest does.** On every x86-64 machine of the model, for every meter and every value of `r0..r9`:
    `abiEntry` is a C call of the image, and it returns to the C caller with the exit code, meter, halt pc and result of the guest's
    run, or the guest's fuel ran out first. -/
theorem windowed_run (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : X64ProgramWitness.Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : X64ProgramWitness.Runs arch ir plan hsys vm code vmF pos :=
  X64ProgramWitness.checked_run covered image_small (by decide +kernel) arch hsys hwf fuel S pos hrun

/-! ## Three runs with nothing left to assume -/

/-- The state the program is entered in, with `cu` units and `x` in `r1`. -/
def entry (cu : Int64) (x : UInt64) : VmState where
  regs := #[0, x, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000 + ir.cfg.stackFrameSize.toUInt64]
  pc := 0
  cu := cu
  frames := #[]
  mem := canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize)

/-- The guest halts with this code, meter and halt pc. -/
def haltsAt (code : ExitCode) (cu : Int64) (pc : Nat) : StepOutcome → Bool
  | .halt c vm => decide (c = code) && (decide (vm.cu = cu) && decide (vm.pc = pc))
  | _ => false

/-- On every machine of the model, a C call of the image entered in `entry cu x` returns with the guest's outcome, which is this one. -/
def Returns (arch : X64Arch) (cu : Int64) (x : UInt64) (code : ExitCode) (cu' : Int64) (pc : Nat) : Prop :=
  ∃ vmF, vmF.cu = cu' ∧ vmF.pc = pc ∧ packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x) = .halt code vmF ∧
    ∀ pos : Nat, ∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
      StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth))
        defaultSyscallHandler_registerSyscalls)) k
        ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 (entry cu x), pos), .of (entry cu x)) m' ∧
      Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1

theorem returns_of {cu : Int64} {x : UInt64} {code : ExitCode} {cu' : Int64} {pc : Nat} (arch : X64Arch)
    (h : haltsAt code cu' pc (packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x)) = true)
    (hout : code = .outOfCompute → cu' ≤ 0) : Returns arch cu x code cu' pc := by
  cases hr : packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x) with
  | halt c vmF =>
    rw [hr] at h
    simp only [haltsAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h2, h3⟩ := h
    refine ⟨vmF, h2, h3, hr, fun pos => ?_⟩
    rcases windowed_run arch defaultSyscallHandler_registerSyscalls defaultSyscallHandler_targetWf 10 (vm := entry cu x) (vmF := vmF) (code := c)
      ⟨⟨by unfold RegsWf entry; simp, shape.2.2.2.2.2.1.symm, rfl⟩, rfl, rfl⟩ pos hr with h | ⟨h5, h6⟩
    · exact h
    · exact absurd (by rw [h2]; exact hout h5) h6
  | cont => rw [hr] at h; cases h

/-- On the zeroed stack both branches fall through: the second block is entered behind its check. -/
theorem over_the_edge (arch : X64Arch) : Returns arch 10 0x200000000 .ok 3 6 := returns_of arch (by decide +kernel) (by decide)

/-- Four units pay for the first block and one load of the second: the debit on the edge fails, and the shared stepper runs that load. -/
theorem short_on_the_edge (arch : X64Arch) : Returns arch 4 0x200000000 .outOfCompute 0 4 := returns_of arch (by decide +kernel) (by decide)

/-- No region holds address 0: the check fails for good, and the replay reports the first load. -/
theorem no_window (arch : X64Arch) : Returns arch 10 0 .accessViolation 9 0 := returns_of arch (by decide +kernel) (by decide)

#trjitt_verify_axioms hot_eq
#trjitt_verify_axioms covered
#trjitt_verify_axioms windowed_run
#trjitt_verify_axioms over_the_edge
#trjitt_verify_axioms short_on_the_edge
#trjitt_verify_axioms no_window

end Trjitt.Backend.X64WindowWitness
