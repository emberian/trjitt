import Trjitt.Backend.X64NativeRun
import Trjitt.Backend.X64PubkeyCold
import Trjitt.Backend.X64PubkeySlow

/-!
# A comparison of two keys, in the copy

The copy takes one unit in front of each of the sixteen slots of `pubkeyEqBranch` and loads the eight words at the slots that load them.
`go_key` is the emission, `key_run` the run: the guest is out of compute at a slot, or a load faults, or both reach one side of the branch.
-/

namespace Trjitt.Backend.X64Native

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide rd64)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64OpSimLatch
open Trjitt.Backend.X64SlowExec Trjitt.Backend.X64ScratchRun Trjitt.Backend.X64OpSimWinMacro
open Trjitt.Backend.X64StoreFault (Is St Keep)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike PkTail Stops guest_stops keyAddr idx_mono)

set_option autoImplicit false

/-! ## The emission -/

/-- One unit for slot `pc + i`, and a checked load of a word there. -/
def keyLoad (tl : UInt32) (s : EmitState) (pc i : Nat) (r : Sbpf.Reg) (o : Int32) : EmitState :=
  let v := (tick s (pc + i)).allocFaultStub (pc + i).toUInt32 0 .accessViolation 8 faultKindLoadAv
  v.1.withCb fun b => emitCheckedLoadPtr b .b8 r o tl v.2

/-- The units of the arithmetic behind round `k`. -/
def keyRest (s : EmitState) (pc : Nat) : Nat → EmitState
  | 0 => tick s (pc + 2)
  | k + 1 => tick (tick s (pc + (4 * k + 5))) (pc + (4 * k + 6))

def keyWords (tl : UInt32) (s : EmitState) (pc : Nat) (a b : Sbpf.Reg) (oa ob : Int16) (k : Nat) : EmitState :=
  (keyLoad tl ((keyLoad tl s pc (pkIdx (2 * k)) a (pkOffA oa k)).withCb pkLeft) pc (pkIdx (2 * k + 1)) b (pkOffB ob k)).withCb pkRight

/-- One round: the two words, and their difference. -/
def keyRound (tl : UInt32) (s : EmitState) (pc : Nat) (a b : Sbpf.Reg) (oa ob : Int16) (k : Nat) : EmitState :=
  keyRest (keyWords tl s pc a b oa ob k) pc k

/-- The first `k` rounds. -/
def keyRounds (tl : UInt32) (s : EmitState) (pc : Nat) (a b : Sbpf.Reg) (oa ob : Int16) : Nat → EmitState
  | 0 => s.withCb pkInit
  | k + 1 => keyRound tl (keyRounds tl s pc a b oa ob k) pc a b oa ob k

/-- `ZF` says whether the accumulated difference is zero. -/
def keyTest (b : CodeBuf) : CodeBuf := emitTest64rr (emitMovqGprFromXmm b rax 5) rax rax

/-- The whole comparison, with a branch to slot `tgt`. -/
def keyCopy (tl : UInt32) (s : EmitState) (pc : Nat) (a b : Sbpf.Reg) (oa ob : Int16) (ne : Bool) (tgt : Nat) : EmitState :=
  let t := tick (keyRounds tl s pc a b oa ob 4) (pc + 15)
  t.withCb fun b => emitJccFixup (keyTest b) (if ne then .ne else .e) (resolveJumpTarget t.targets tgt)

section Go

/-- The pieces as the emitter writes them. -/
theorem tick_fold (s : EmitState) (q : Nat) : s.tick q = tick s q := rfl

theorem left_fold (tl : UInt32) (s : EmitState) (pc i : Nat) (r : Sbpf.Reg) (o : Int32) :
    ((tick s (pc + i)).allocFaultStub (pc + i).toUInt32 0 .accessViolation 8 faultKindLoadAv).1.withCb (fun b => emitMovqXmmFromGpr (emitMov64rm
      (emitCheckedLoadPtr b .b8 r o tl ((tick s (pc + i)).allocFaultStub (pc + i).toUInt32 0 .accessViolation 8 faultKindLoadAv).2) rdx rax 0) 6 rdx) =
    (keyLoad tl s pc i r o).withCb pkLeft := by
  unfold keyLoad; dsimp only; rw [withCb_withCb]; rfl

theorem right_fold (tl : UInt32) (s : EmitState) (pc i : Nat) (r : Sbpf.Reg) (o : Int32) :
    ((tick s (pc + i)).allocFaultStub (pc + i).toUInt32 0 .accessViolation 8 faultKindLoadAv).1.withCb (fun b => emitMovqXmmFromGpr (emitAlu64rr
      (emitMovqGprFromXmm (emitAlu64rr (emitMov64rm (emitMovqGprFromXmm (emitCheckedLoadPtr b .b8 r o tl
        ((tick s (pc + i)).allocFaultStub (pc + i).toUInt32 0 .accessViolation 8 faultKindLoadAv).2) rcx 6) rax rax 0) .xor rcx rax) rdx 5) .or rcx rdx) 5 rcx) =
    (keyLoad tl s pc i r o).withCb pkRight := by
  unfold keyLoad; dsimp only; rw [withCb_withCb]; rfl

variable {ir : PackedIrProg} {p : MachPlan} {e pc fuel : Nat} {T : FixedTargets} (s : EmitState)

theorem go_key (h : pc < e) {ws ws' r2 r3 wa wb ta tb : UInt8} {a0 a1 : UInt32} {a b : Sbpf.Reg} {oa ob : Int16} {da db : UInt16}
    (hs : ir.getSlot pc = .macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1) (hA : ir.getSlot (pc + 3) = .fastWinLoad wa .b8 ta a oa da)
    (hB : ir.getSlot (pc + 1) = .fastWinLoad wb .b8 tb b ob db) :
    emitX64ColdOocDesc.go ir p e T pc (fuel + 1) s =
      emitX64ColdOocDesc.go ir p e T (pc + 16) fuel (keyCopy T.translateLoad s pc a b oa ob (r2 != 0) (pkTarget pc 16 a1)) := by
  rw [emitX64ColdOocDesc.go, ite_eq_right (Nat.not_le.mpr h)]
  have h2 : (IrOpView.macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1 == .empty) = false := rfl
  have h1 : ¬ opCuMax (.macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1) ≤ 1 := by show ¬ 16 ≤ 1; decide
  simp only [hs, h2, h1, hA, hB, Bool.false_eq_true, ↓reduceIte, show (MacroKind.pubkeyEqBranch == MacroKind.pubkeyEqBranch) = true from rfl]
  show emitX64ColdOocDesc.go ir p e T (pc + 16) fuel _ = _
  refine congrArg (emitX64ColdOocDesc.go ir p e T (pc + 16) fuel) ?_
  generalize hL : (Id.run _ : EmitState) = X
  have e := hL.symm.trans (loop4 _ (fun s k => keyRound T.translateLoad s pc a b oa ob k) _ (fun k s hk => by
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      (simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, tick_fold, left_fold, right_fold]; rfl)))
  have e : X = keyRounds T.translateLoad s pc a b oa ob 4 := e
  rw [e]
  unfold keyCopy
  generalize keyRounds T.translateLoad s pc a b oa ob 4 = R
  rfl

end Go

/-! ## The pieces are ordinary emission -/

section Pieces
variable {L : List Nat} {B : Nat} {s0 : EmitState} (s : EmitState) (tl : UInt32) (pc i k : Nat) (a b : Sbpf.Reg) (o : Int32) (oa ob : Int16)

theorem steps_keyLoad : Leaves L s (keyLoad tl s pc i a o) ∧ Tidy s (keyLoad tl s pc i a o) ∧ Walk B s (keyLoad tl s pc i a o) := by
  unfold keyLoad tick; dsimp only; exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem steps_cb (f : CodeBuf → CodeBuf) [hf : ∀ b, Grew b (f b)] : Leaves L s (s.withCb f) ∧ Tidy s (s.withCb f) ∧ Walk B s (s.withCb f) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem steps_keyWords : Leaves L s (keyWords tl s pc a b oa ob k) ∧ Tidy s (keyWords tl s pc a b oa ob k) ∧ Walk B s (keyWords tl s pc a b oa ob k) := by
  unfold keyWords keyLoad tick; dsimp only; exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem steps_keyRest : Leaves L s (keyRest s pc k) ∧ Tidy s (keyRest s pc k) ∧ Walk B s (keyRest s pc k) := by
  cases k <;> (unfold keyRest tick; dsimp only; exact ⟨inferInstance, inferInstance, inferInstance⟩)

theorem steps_keyRound : Leaves L s (keyRound tl s pc a b oa ob k) ∧ Tidy s (keyRound tl s pc a b oa ob k) ∧ Walk B s (keyRound tl s pc a b oa ob k) :=
  have h := steps_keyWords (L := L) (B := B) s tl pc k a b oa ob
  have r := steps_keyRest (L := L) (B := B) (keyWords tl s pc a b oa ob k) pc k
  ⟨h.1.trans r.1, h.2.1.trans r.2.1, h.2.2.trans r.2.2⟩

theorem steps_keyRounds : ∀ k, Leaves L s (keyRounds tl s pc a b oa ob k) ∧ Tidy s (keyRounds tl s pc a b oa ob k) ∧ Walk B s (keyRounds tl s pc a b oa ob k)
  | 0 => by unfold keyRounds; exact ⟨inferInstance, inferInstance, inferInstance⟩
  | k + 1 =>
    have h := steps_keyRounds k
    have r := steps_keyRound (L := L) (B := B) (keyRounds tl s pc a b oa ob k) tl pc k a b oa ob
    ⟨h.1.trans r.1, h.2.1.trans r.2.1, h.2.2.trans r.2.2⟩

theorem steps_keyEnd (t : EmitState) (cc : X64Cond) (id : UInt32) : Leaves L t (t.withCb fun b => emitJccFixup (keyTest b) cc id) ∧
    Tidy t (t.withCb fun b => emitJccFixup (keyTest b) cc id) ∧ Walk B t (t.withCb fun b => emitJccFixup (keyTest b) cc id) := by
  unfold keyTest; exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem steps_keyCopy (ne : Bool) (tgt : Nat) : Leaves L s (keyCopy tl s pc a b oa ob ne tgt) ∧ Tidy s (keyCopy tl s pc a b oa ob ne tgt) ∧
    Walk B s (keyCopy tl s pc a b oa ob ne tgt) :=
  have h := steps_keyRounds (L := L) (B := B) s tl pc a b oa ob 4
  have r := steps_tick (L := L) (B := B) (keyRounds tl s pc a b oa ob 4) (pc + 15)
  have e := steps_keyEnd (L := L) (B := B) (tick (keyRounds tl s pc a b oa ob 4) (pc + 15)) (if ne then .ne else .e)
    (resolveJumpTarget (tick (keyRounds tl s pc a b oa ob 4) (pc + 15)).targets tgt)
  ⟨(h.1.trans r.1).trans e.1, (h.2.1.trans r.2.1).trans e.2.1, (h.2.2.trans r.2.2).trans e.2.2⟩

end Pieces

/-! ## The slots of the words -/

/-- The slots of round `k` are behind the words of the rounds in front of it. -/
theorem idx_round : ∀ k, k < 4 → pkIdx (2 * k) = 4 * k - 1 ∧ pkIdx (2 * k + 1) = 4 * k - 1 + 1 := by decide

theorem idx_front : ∀ k, k < 4 → ∀ j, j < 8 → pkIdx j < 4 * k + 3 → j < 2 * k + 2 := by decide

theorem cu_less (cu : Int64) (k : Nat) : (cu - Int64.ofInt (k : Int)).toBitVec = cu.toBitVec - BitVec.ofNat 64 k := by
  show cu.toBitVec - BitVec.ofInt 64 (k : Int) = _
  rw [BitVec.ofInt_natCast]

theorem bv_sub_add (x : BitVec 64) (k : Nat) : x - BitVec.ofNat 64 k - BitVec.ofNat 64 1 = x - BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vm0 vmE : VmState} {j : Nat}
  {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s : EmitState}

/-- `st` with `k` units taken. -/
def less (st : PackedIrState) (k : Nat) : PackedIrState := { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (k : Int) } }

theorem less_host {off k n : Nat} {t : State} (C : Host arch a ir plan fast vmE off (k + n) st t) : Host arch a ir plan fast vmE off n (less st k) t :=
  recount C rfl rfl rfl (by
    show (st.vm.cu - Int64.ofInt (k : Int)).toBitVec - _ = _
    rw [cu_less]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega)

theorem host_less {off k n : Nat} {t : State} (C : Host arch a ir plan fast vmE off n (less st k) t) : Host arch a ir plan fast vmE off (k + n) st t :=
  recount C rfl rfl rfl (by
    show _ = (st.vm.cu - Int64.ofInt (k : Int)).toBitVec - _
    rw [cu_less]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega)

theorem spent_less {q k : Nat} {t : State} (h : Spent arch a ir plan fast vmE q 0 (less st k) t) : Spent arch a ir plan fast vmE q k st t :=
  h.recount rfl rfl rfl (by
    show _ = (st.vm.cu - Int64.ofInt (k : Int)).toBitVec - _
    rw [cu_less]; exact (BitVec.sub_zero _).symm)

/-- The guest can pay `k` units, or none are asked. -/
def Paid (st : PackedIrState) (k : Nat) : Prop := (k : Int) ≤ st.vm.cu.toInt ∨ k = 0

/-- `k` units are all the guest has. -/
def Dry (st : PackedIrState) (k : Nat) : Prop := st.vm.cu.toInt = k ∨ (k = 0 ∧ st.vm.cu ≤ 0)

/-- **One more unit**, with `k` taken so far. -/
theorem key_tick (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {q k : Nat} {ms : X64Arch.MachineState} (hk : Paid st k)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j [] (tick s q)) (C : Host arch a ir plan fast vmE (offAt ir plan s) k st ms.1) :
    ∃ (n : Nat) (mt : X64Arch.MachineState), StepN arch.machine n ms mt ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧
      ((Dry st k ∧ Spent arch a ir plan fast vmE q k st mt.1) ∨
        ((k : Int) < st.vm.cu.toInt ∧ Host arch a ir plan fast vmE (offAt ir plan (tick s q)) (k + 1) st mt.1)) := by
  obtain ⟨n, mt, r1, rv, r2⟩ := tick_run_vec X hj w U (less_host (k := k) (n := 0) C)
  have e : (less st k).vm.cu.toInt = st.vm.cu.toInt - k := by
    rcases hk with hk | rfl
    · exact X64ColdMacro.cu_minus k hk
    · show (st.vm.cu - Int64.ofInt ((0 : Nat) : Int)).toInt = _; simp
  refine ⟨n, mt, r1, rv, r2.imp (fun ⟨h0, S⟩ => ⟨?_, spent_less S⟩) fun ⟨h0, r2⟩ => ⟨?_, host_less r2⟩⟩
  · rw [Int64.le_iff_toInt_le, e, Int64.toInt_zero] at h0
    rcases hk with hk | rfl
    · exact .inl (by omega)
    · exact .inr ⟨rfl, by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega⟩
  · rw [Int64.le_iff_toInt_le, e, Int64.toInt_zero] at h0; omega

/-- What the proof knows of the comparison at `st`. -/
structure KeyAt (ir : PackedIrProg) (st : PackedIrState) (ra rb : Sbpf.Reg) (oa ob : Int16) (r2 : UInt8) (a1 : UInt32) : Prop where
  op   : ∃ ws ws' r3 a0, ir.getSlot st.vm.pc = .macroOp .pubkeyEqBranch 16 0 0 ws ws' r2 r3 a0 a1
  tail : PkTail ir st.vm.pc ra rb oa ob
  inA  : ∃ wa ta da, ir.getSlot (st.vm.pc + 3) = .fastWinLoad wa .b8 ta ra oa da
  inB  : ∃ wb tb db, ir.getSlot (st.vm.pc + 1) = .fastWinLoad wb .b8 tb rb ob db
  ltA  : ra.toNat < 11
  ltB  : rb.toNat < 11
  room : st.vm.pc + 16 ≤ ir.numSlots
  cold : st.coldMidBlock = false
  wins : ∀ ws, st.getWin ws = none

variable {ra rb : Sbpf.Reg} {oa ob : Int16} {r2 : UInt8} {a1 : UInt32}

/-- Word `i` of the two keys, in load order. -/
abbrev keyWord (ir : PackedIrProg) (st : PackedIrState) (ra rb : Sbpf.Reg) (oa ob : Int16) (i : Nat) : UInt64 :=
  pkWord st.vm.mem ir.cfg (st.vm.getReg ra + sextInt64 (oa.toInt - 8)) (st.vm.getReg rb + sextInt64 ob.toInt) i

/-- The first `n` words are there. -/
def KeyOk (ir : PackedIrProg) (st : PackedIrState) (ra rb : Sbpf.Reg) (oa ob : Int16) (n : Nat) : Prop :=
  ∀ i, i < n → st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm ra rb (oa.toInt - 8) ob.toInt i) = some (keyWord ir st ra rb oa ob i)

/-- **Out of compute at slot `k`** of the comparison, over the words in front of it. -/
theorem key_spent (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (K : KeyAt ir st ra rb oa ob r2 a1) {k n : Nat} (h15 : k ≤ 15)
    (hcu : Dry st k) (ok : KeyOk ir st ra rb oa ob n) (front : ∀ i, i < 8 → pkIdx i < k → i < n)
    (h : Spent arch a ir plan fast vmE (st.vm.pc + k) k st m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have hroom := K.room
  by_cases h0 : st.vm.cu ≤ 0
  · obtain rfl : k = 0 := by
      rcases hcu with hcu | ⟨h, -⟩
      · rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h0; omega
      · exact h
    exact spent_moves X (by omega) h (.now (stepPackedIr_cu_le_zero ir sys st h0)) rfl rfl (BitVec.sub_zero _)
  have hcu : st.vm.cu.toInt = k := hcu.resolve_right fun h => h0 h.2
  obtain ⟨mt, n', r1, r2⟩ := spent_halts (vm' := { st.vm with cu := 0, pc := st.vm.pc + k }) X (by omega) h rfl rfl (rung_zero hcu (by omega))
  obtain ⟨_, _, L⟩ := h.live
  obtain ⟨ws, ws', r3, a0, hop⟩ := K.op
  obtain ⟨vm', g1, g2⟩ := guest_stops sys X.cov.wf.noGaps K.tail hop (by omega) K.cold h0 K.wins (fun _ => by omega) (code := .outOfCompute)
    (vm := { st.vm with cu := 0, pc := st.vm.pc + k }) (.inr ⟨fun i hi h => by rw [ok i (front i hi (by omega))]; simp, rfl, by
      show st.vm.pc + k = _; rw [hcu]; rfl, rfl⟩)
  exact .inr (ends_of_run X (.now g1) g2 (by decide) L (m' := (mt, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 r1) r2)

/-- **Word `i` faults**, with the unit of its slot taken. -/
theorem key_fault (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (K : KeyAt ir st ra rb oa ob r2 a1) {i : Nat} (hi : i < 8)
    (hcu : (pkIdx i : Int) < st.vm.cu.toInt) (ok : KeyOk ir st ra rb oa ob i)
    (bad : st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm ra rb (oa.toInt - 8) ob.toInt i) = none) {u : EmitState}
    (hu : TasksLe (u.allocFaultStub (st.vm.pc + pkIdx i).toUInt32 0 .accessViolation 8 faultKindLoadAv).1 (copyS1 ir plan j))
    (C : Host arch a ir plan fast vmE (finalAt ir plan (u.allocFaultStub (st.vm.pc + pkIdx i).toUInt32 0 .accessViolation 8 faultKindLoadAv).2.toNat)
      (pkIdx i + 1) st m.1.1) : Moves arch a ir plan fast H vm0 st m := by
  have h12 := pkIdx_lt hi
  have hroom := K.room
  obtain ⟨ws, ws', r3, a0, hop⟩ := K.op
  obtain ⟨wa, ta, da, hA⟩ := K.inA
  obtain ⟨wb, tb, db, hB⟩ := K.inB
  have h0 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
  have guest := guest_pubkey_fault (sys := sys) hi h0 (by omega) K.cold hop hA hB X.cov.wf.noGaps (.inl (K.wins _)) _ ok bad
  obtain ⟨vm', hvm⟩ : ∃ vm', vm' = loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - Int64.ofInt (pkIdx i + 1 : Nat), pc := st.vm.pc + pkIdx i } .b8
      (keyAddr st.vm ra rb (oa.toInt - 8) ob.toInt i) := ⟨_, rfl⟩
  have g : HaltsAt ir sys .accessViolation vm' st := by
    unfold stepMacroFaultAt at guest
    rw [ite_eq_right (show ¬ st.vm.cu.toInt < ((pkIdx i + 1 : Nat) : Int) by omega)] at guest
    rw [hvm]
    split at guest
    · exact .now guest
    · exact .span _ _ guest
  have C1 := less_host (k := pkIdx i) (n := 1) C
  obtain ⟨HL, hI⟩ := C1.inv.mem
  obtain ⟨mu, n, t1, t2⟩ := X64MemBetween.trap_haltRel (st := less st (pkIdx i)) (vm' := vm') (refund := 0) (E := copyS1 ir plan j) (pc := st.vm.pc + pkIdx i)
    X.cov.fits X.abi X.room X.img (copy_tasks hj) ⟨u, 8, faultKindLoadAv, rfl, hu⟩ (by decide) (by decide) (by omega) (by rw [hvm]; rfl) (by rw [hvm]; rfl)
    (by
      rw [hvm]
      refine Int64.toBitVec_inj.mp ?_
      show (st.vm.cu - Int64.ofInt ((pkIdx i + 1 : Nat) : Int)).toBitVec = (st.vm.cu - Int64.ofInt ((pkIdx i : Nat) : Int)).toBitVec - 1#64
      rw [cu_less, cu_less]; exact (bv_sub_add _ _).symm) C1.rel C1.at_ hI
  exact .inr (ends_of_run X (.now g) (.refl _ _) (by decide) ⟨C.rel, C.at_, C.inv.mem⟩ (m' := (mu, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 t1) t2)

/-- **A unit and a word.** The guest halts in front of it or at it, or `rax` points at its bytes. -/
theorem key_load (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (K : KeyAt ir st ra rb oa ob r2 a1) {i : Nat} (hi : i < 8)
    {r : Sbpf.Reg} {o : Int32} (hr : r.toNat < 11) (ho : guestAddr st r o = keyAddr st.vm ra rb (oa.toInt - 8) ob.toInt i)
    (hcu : Paid st (pkIdx i)) (ok : KeyOk ir st ra rb oa ob i) (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (U : Upto ir plan j [] (keyLoad (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc (pkIdx i) r o))
    (C : Host arch a ir plan fast vmE (offAt ir plan s) (pkIdx i) st m.1.1) :
    Moves arch a ir plan fast H vm0 st m ∨
    ∃ (n : Nat) (mt : X64Arch.MachineState), StepN arch.machine n m.1 mt ∧ mt.1.cpu.vec = m.1.1.cpu.vec ∧ (pkIdx i : Int) < st.vm.cu.toInt ∧
      KeyOk ir st ra rb oa ob (i + 1) ∧
      Host arch a ir plan fast vmE (offAt ir plan (keyLoad (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc (pkIdx i) r o)) (pkIdx i + 1) st mt.1 ∧
      X86SpanPerm arch.profile.feat mt.1 ⟨mt.1.cpu.gpr.get rax, 8⟩ .read ∧
      rd64 mt.1.proc.mm.mem (mt.1.cpu.gpr.get rax) = (keyWord ir st ra rb oa ob i).toBitVec := by
  have h12 := pkIdx_lt hi
  obtain ⟨t, ht⟩ : ∃ t, t = tick s (st.vm.pc + pkIdx i) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = t.allocFaultStub (st.vm.pc + pkIdx i).toUInt32 0 .accessViolation 8 faultKindLoadAv := ⟨_, rfl⟩
  have eK : keyLoad (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc (pkIdx i) r o =
      v.1.withCb fun b => emitCheckedLoadPtr b .b8 r o (drvTargets ir (drvInp plan)).translateLoad v.2 := by rw [hv, ht]; rfl
  rw [eK] at U ⊢
  have Uv : Upto ir plan j [] v.1 := U.back inferInstance inferInstance inferInstance
  have Ut : Upto ir plan j [] t := Uv.back (by rw [hv]; infer_instance) (by rw [hv]; infer_instance) (by rw [hv]; infer_instance)
  have wt : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) t := w.trans (by rw [ht]; exact (steps_tick (L := []) s _).2.2)
  have wv : Walk (fixedIds ir (drvInp plan)) t v.1 := by rw [hv]; infer_instance
  obtain ⟨n1, m1, r1, rv, q⟩ := key_tick X hj hcu w (by rw [← ht]; exact Ut) C
  have run1 := X64Arch.stepN_oracle_of_machine arch H m.2 r1
  rcases q with ⟨h0, q⟩ | ⟨h0, q⟩
  · exact .inl (Moves.trans (m1 := (m1, m.2)) run1 (key_spent (m := (m1, m.2)) X hj K (by omega) h0 ok (fun x hx h => (idx_mono x i hx hi).mpr h) q))
  rw [← ht] at q
  -- the id of the stub
  have Gt := site_of X hj wt Ut
  have Gv := site_of X hj (wt.trans wv) Uv
  have zv := Uv.tidy.size
  obtain ⟨i1, i2⟩ := fault_id t (st.vm.pc + pkIdx i).toUInt32 0 .accessViolation 8 faultKindLoadAv Gt.good.skip (by rw [← hv]; exact Gv.small.1)
  rw [← hv] at i1 i2
  have hid := id_at X hj (id := v.2) (by rw [i1]; exact Gt.good.base) (by rw [i1]; omega)
  have I := X.image
  have ext := (site_of X hj ((wt.trans wv).trans inferInstance) U).ext
  rw [X64LayoutProofs.withCb_cb] at ext
  have ecb : v.1.cb = t.cb := by rw [hv]; exact X64DriverWalk.allocFaultStub_cb _ _ _ _ _ _
  rw [ecb] at ext
  obtain ⟨HL, hI⟩ := q.inv.mem
  have wres := word_load (a := arch) (H := H) (g := m.2) (ms := m1)
    (tid := (mkFixedTargets ir.numSlots).pcTable) hr hI q.rel Gt.good.wf I.wf ext
    ⟨I.loadId.1, I.loadId.2.1, hid.lt, hid.le, I.len, I.size, I.loadId.2.2, hid.inside⟩ q.at_ I.loads
  rw [ho] at wres
  rcases wres with ⟨n2, m2, x, t1, t2, t3, t4, -, hx, t5, t6, t7⟩ |
    ⟨n2, m2, HL', t1, -, t2, t3, hx, t5, -⟩
  · obtain ⟨e1, e2⟩ := pkWord_of hx
    refine .inr ⟨_, m2, r1.trans t1, t4.trans rv, h0, fun x hx' => ?_, ⟨t3, ?_, ⟨⟨HL, t2⟩, q.inv.frame⟩⟩, t6, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hx' with h | h
      · exact ok x h
      · rw [h]; exact e1
    · unfold offAt; rw [X64LayoutProofs.withCb_cb, ecb]; exact t5
    · rw [t7]; exact congrArg UInt64.toBitVec e2.symm
  · have run2 := run1.trans t1
    refine .inl (Moves.trans (m1 := (m2, m.2)) run2 (key_fault (vmE := vmE) (m := (m2, m.2)) X hj K hi h0 ok hx (u := t) ?_ ?_))
    · rw [← hv]; exact Uv.walk.tasks
    · rw [← hv]; exact ⟨t3, t5, ⟨⟨HL', t2⟩, q.inv.frame⟩⟩

/-- In front of round `k`. -/
structure KeyRound (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState) (st : PackedIrState)
    (ra rb : Sbpf.Reg) (oa ob : Int16) (s : EmitState) (k : Nat) (t : State) : Prop where
  host : Host arch a ir plan fast vmE (offAt ir plan s) (4 * k - 1) st t
  paid : Paid st (4 * k - 1)
  ok   : KeyOk ir st ra rb oa ob (2 * k)
  acc  : xmmLo t 5 = pkAcc (fun i => keyWord ir st ra rb oa ob (2 * i)) (fun i => keyWord ir st ra rb oa ob (2 * i + 1)) k

theorem lo_of {t u : State} (h : t.cpu.vec = u.cpu.vec) (x : Fin 16) : xmmLo t x = xmmLo u x := by unfold xmmLo; rw [h]

/-- The units behind a round. -/
theorem key_rest (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (K : KeyAt ir st ra rb oa ob r2 a1) {k : Nat} (hk : k < 4)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j [] (keyRest s st.vm.pc k)) (ok : KeyOk ir st ra rb oa ob (2 * k + 2))
    (hcu : ((4 * k - 1 + 2 : Nat) : Int) ≤ st.vm.cu.toInt) (C : Host arch a ir plan fast vmE (offAt ir plan s) (4 * k - 1 + 2) st m.1.1) :
    Moves arch a ir plan fast H vm0 st m ∨
    ∃ (n : Nat) (mt : X64Arch.MachineState), StepN arch.machine n m.1 mt ∧ mt.1.cpu.vec = m.1.1.cpu.vec ∧ ((4 * (k + 1) - 1 : Nat) : Int) ≤ st.vm.cu.toInt ∧
      Host arch a ir plan fast vmE (offAt ir plan (keyRest s st.vm.pc k)) (4 * (k + 1) - 1) st mt.1 := by
  have out : ∀ {q : Nat} {ms : X64Arch.MachineState} {n : Nat}, q < 4 * k + 3 → StepN arch.machine n m.1 ms → Dry st q →
      Spent arch a ir plan fast vmE (st.vm.pc + q) q st ms.1 → Moves arch a ir plan fast H vm0 st m := fun {q ms n} hq run h0 h =>
    Moves.trans (m1 := (ms, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 run)
      (key_spent (m := (ms, m.2)) X hj K (by omega) h0 ok (fun i hi h => idx_front k hk i hi (by omega)) h)
  cases k with
  | zero =>
    obtain ⟨n, mt, r1, rv, r2⟩ := key_tick X hj (.inl hcu) w U C
    rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
    · exact .inl (out (by decide) r1 h0 r2)
    · exact .inr ⟨n, mt, r1, rv, by omega, r2⟩
  | succ k =>
    have e1 : 4 * (k + 1) - 1 + 2 = 4 * k + 5 := by omega
    have e2 : 4 * (k + 1 + 1) - 1 = 4 * k + 5 + 1 + 1 := by omega
    rw [e1] at hcu C
    rw [e2]
    have o := steps_tick (L := []) (B := fixedIds ir (drvInp plan)) (tick s (st.vm.pc + (4 * k + 5))) (st.vm.pc + (4 * k + 6))
    have U1 := U.back o.1 o.2.1 o.2.2
    obtain ⟨n, mt, r1, rv, r2⟩ := key_tick X hj (.inl hcu) w U1 C
    rcases r2 with ⟨h0, r2⟩ | ⟨h0, r2⟩
    · exact .inl (out (by omega) r1 h0 r2)
    obtain ⟨n', mu, t1, tv, t2⟩ := key_tick (ms := mt) (q := st.vm.pc + (4 * k + 6)) X hj (k := 4 * k + 5 + 1) (.inl (by omega)) (w.trans (steps_tick (L := []) s _).2.2) U r2
    rcases t2 with ⟨h1, t2⟩ | ⟨h1, t2⟩
    · exact .inl (out (q := 4 * k + 5 + 1) (by omega) (r1.trans t1) h1 t2)
    · exact .inr ⟨_, mu, r1.trans t1, tv.trans rv, by omega, t2⟩

/-- **One round.** -/
theorem key_round (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (K : KeyAt ir st ra rb oa ob r2 a1) {k : Nat} (hk : k < 4)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j [] (keyRound (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob k))
    (R : KeyRound arch a ir plan fast vmE st ra rb oa ob s k m.1.1) :
    Moves arch a ir plan fast H vm0 st m ∨
    ∃ (n : Nat) (mt : X64Arch.MachineState), StepN arch.machine n m.1 mt ∧
      KeyRound arch a ir plan fast vmE st ra rb oa ob (keyRound (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob k) (k + 1) mt.1 := by
  obtain ⟨x1, x2⟩ := idx_round k hk
  obtain ⟨sA, hA⟩ : ∃ x, x = keyLoad (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc (pkIdx (2 * k)) ra (pkOffA oa k) := ⟨_, rfl⟩
  obtain ⟨sL, hL⟩ : ∃ x, x = sA.withCb pkLeft := ⟨_, rfl⟩
  obtain ⟨sB, hB⟩ : ∃ x, x = keyLoad (drvTargets ir (drvInp plan)).translateLoad sL st.vm.pc (pkIdx (2 * k + 1)) rb (pkOffB ob k) := ⟨_, rfl⟩
  obtain ⟨sR, hR⟩ : ∃ x, x = sB.withCb pkRight := ⟨_, rfl⟩
  have eR : keyRound (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob k = keyRest sR st.vm.pc k := by rw [hR, hB, hL, hA]; rfl
  rw [eR] at U ⊢
  have o4 := steps_keyRest (L := []) (B := fixedIds ir (drvInp plan)) sR st.vm.pc k
  have o3 := steps_cb (L := []) (B := fixedIds ir (drvInp plan)) sB pkRight
  have o2 := steps_keyLoad (L := []) (B := fixedIds ir (drvInp plan)) sL (drvTargets ir (drvInp plan)).translateLoad st.vm.pc (pkIdx (2 * k + 1)) rb (pkOffB ob k)
  have o1 := steps_cb (L := []) (B := fixedIds ir (drvInp plan)) sA pkLeft
  have o0 := steps_keyLoad (L := []) (B := fixedIds ir (drvInp plan)) s (drvTargets ir (drvInp plan)).translateLoad st.vm.pc (pkIdx (2 * k)) ra (pkOffA oa k)
  rw [← hA] at o0; rw [← hL] at o1; rw [← hB] at o2; rw [← hR] at o3
  have U4 := U.back o4.1 o4.2.1 o4.2.2
  have U3 := U4.back o3.1 o3.2.1 o3.2.2
  have U2 := U3.back o2.1 o2.2.1 o2.2.2
  have U1 := U2.back o1.1 o1.2.1 o1.2.2
  have wA := w.trans o0.2.2
  have wL := wA.trans o1.2.2
  have wB := wL.trans o2.2.2
  have wR := wB.trans o3.2.2
  have I := X.image
  have h1 := R.host
  have p1 := R.paid
  rw [← x1] at h1 p1
  -- the left word
  rcases key_load X hj K (i := 2 * k) (by omega) K.ltA (addr_offA st ra oa _ hk) p1 R.ok w (by rw [← hA]; exact U1) h1 with
    hm | ⟨n1, m1, r1, v1, c1, ok1, C1, q1, d1⟩
  · exact .inl hm
  rw [← hA] at C1
  obtain ⟨HL, hI⟩ := C1.inv.mem
  have SA := site_of X hj wA U1
  have SL := (site_of X hj wL U2).ext
  rw [hL, X64LayoutProofs.withCb_cb] at SL
  obtain ⟨n2, m2, r2', i2, b2, a2, -, u2, z2, -⟩ := left_run (a := arch) (ms := m1) (tid := (mkFixedTargets ir.numSlots).pcTable) hI C1.rel SA.good.wf I.wf SL C1.at_ q1 d1
  have C2 : Host arch a ir plan fast vmE (offAt ir plan sL) (pkIdx (2 * k + 1)) st m2.1 := by
    rw [show pkIdx (2 * k + 1) = pkIdx (2 * k) + 1 by omega]
    exact ⟨b2, by unfold offAt; rw [hL, X64LayoutProofs.withCb_cb]; exact a2, ⟨⟨HL, i2⟩, C1.inv.frame⟩⟩
  have run2 := X64Arch.stepN_oracle_of_machine arch H m.2 (r1.trans r2')
  -- the right word
  rcases key_load (m := (m2, m.2)) X hj K (i := 2 * k + 1) (by omega) K.ltB (addr_offB st rb ob _ hk) (.inl (by omega)) ok1 wL (by rw [← hB]; exact U3) C2 with
    hm | ⟨n3, m3, r3, v3, c3, ok3, C3, q3, d3⟩
  · exact .inl (Moves.trans (m1 := (m2, m.2)) run2 hm)
  rw [← hB] at C3
  obtain ⟨HL', hI'⟩ := C3.inv.mem
  have SB := site_of X hj wB U3
  have SR := (site_of X hj wR U4).ext
  rw [hR, X64LayoutProofs.withCb_cb] at SR
  obtain ⟨n4, m4, r4, i4, b4, a4, -, u4, -, -⟩ := right_run (a := arch) (ms := m3) (tid := (mkFixedTargets ir.numSlots).pcTable) hI' C3.rel SB.good.wf I.wf SR C3.at_ q3 d3
    ((lo_of v3 6).trans z2)
  have C4 : Host arch a ir plan fast vmE (offAt ir plan sR) (4 * k - 1 + 2) st m4.1 := by
    rw [show 4 * k - 1 + 2 = pkIdx (2 * k + 1) + 1 by omega]
    exact ⟨b4, by unfold offAt; rw [hR, X64LayoutProofs.withCb_cb]; exact a4, ⟨⟨HL', i4⟩, C3.inv.frame⟩⟩
  have run4 := (r1.trans r2').trans (r3.trans r4)
  rcases key_rest (m := (m4, m.2)) X hj K hk wR U ok3 (by omega) C4 with hm | ⟨n5, m5, r5, v5, c5, C5⟩
  · exact .inl (Moves.trans (m1 := (m4, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 run4) hm)
  refine .inr ⟨_, m5, run4.trans r5, C5, .inl c5, ok3, ?_⟩
  rw [lo_of v5, u4, lo_of v3, u2, lo_of v1, R.acc]
  rfl

theorem key_rounds (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (K : KeyAt ir st ra rb oa ob r2 a1)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st m.1.1) :
    ∀ k, k ≤ 4 → Upto ir plan j [] (keyRounds (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob k) →
    Moves arch a ir plan fast H vm0 st m ∨
    ∃ (n : Nat) (mt : X64Arch.MachineState), StepN arch.machine n m.1 mt ∧
      KeyRound arch a ir plan fast vmE st ra rb oa ob (keyRounds (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob k) k mt.1
  | 0, _, U => by
    unfold keyRounds at U ⊢
    have o := steps_cb (L := []) (B := fixedIds ir (drvInp plan)) s pkInit
    have S0 := site_of X hj w (U.back o.1 o.2.1 o.2.2)
    have ext := (site_of X hj (w.trans o.2.2) U).ext
    rw [X64LayoutProofs.withCb_cb] at ext
    obtain ⟨HL, hI⟩ := C.inv.mem
    obtain ⟨n, mt, r1, i1, b1, a1, -, u1, -, -⟩ := init_run (a := arch) (ms := m.1) (tid := (mkFixedTargets ir.numSlots).pcTable) hI C.rel S0.good.wf X.image.wf ext C.at_
    exact .inr ⟨n, mt, r1, ⟨b1, by unfold offAt; rw [X64LayoutProofs.withCb_cb]; exact a1, ⟨⟨HL, i1⟩, C.inv.frame⟩⟩, .inr rfl, fun i hi => absurd hi (Nat.not_lt_zero _), u1⟩
  | k + 1, hk, U => by
    have o := steps_keyRound (L := []) (B := fixedIds ir (drvInp plan)) (keyRounds (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob k)
      (drvTargets ir (drvInp plan)).translateLoad st.vm.pc k ra rb oa ob
    rcases key_rounds X hj K w C k (by omega) (U.back o.1 o.2.1 o.2.2) with hm | ⟨n, mt, r1, R⟩
    · exact .inl hm
    rcases key_round (m := (mt, m.2)) X hj K (by omega) (w.trans (steps_keyRounds (L := []) s _ _ ra rb oa ob k).2.2) U R with hm | ⟨n', mu, t1, t2⟩
    · exact .inl (Moves.trans (m1 := (mt, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 r1) hm)
    · exact .inr ⟨_, mu, r1.trans t1, t2⟩

/-- The verdict in the flags. -/
theorem test_run {ver : Version} {cfg : AgaveConfig} {env : X64HostOracle.HostEnv} {HL : HostLayout} {L : X64Site} {top n : Nat} {ms : X64Arch.MachineState} {b cb : CodeBuf}
    {offs : Array UInt32} {tid : UInt32} {acc : BitVec 64} (hI : MemInv ver cfg arch.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st n) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (keyTest b) cb)
    (hat : X64At arch.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) (hacc : xmmLo ms.1 5 = acc) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧ MemInv ver cfg arch.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      X64At arch.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs (keyTest b).bytes.size) mt.1 ∧
      mt.1.cpu.rflags.zf = (acc == 0) := by
  have hb : (keyTest b).bytes = CodeBuf.pushBytes b.bytes ((movqGprFromXmmBytes rax 5 ++ test64rr rax rax).map byteToU8) := by
    unfold keyTest
    rw [emitTest64rr_bytes, emitMovqGprFromXmm_bytes _ _ _ (by decide), List.map_append, CodeBuf.pushBytes_append]
    rfl
  obtain ⟨mt, hs, i1, i2, i3, -, -, -, -, i6⟩ := piece_run (k := 1 + 1) (Q := fun z => z = (acc == 0)) (G := ms.1.cpu.gpr.set rax acc) (vec := ms.1.cpu.vec)
    hI hrel hw wf ext hb rfl hat (fun r hr => gprs_get_set_ne _ (fun e => hr (by simp [← e])) _) (fun e o cf zf h hc => by
      refine ExecSteps.trans (X64StoreFault.K.movqGprFromXmm h rax 5 _ (hc _ rfl rfl).append_left rfl) fun t ht => ?_
      rw [show (ms.1.cpu.vec.zmm (xmmOf (5 : Fin 16).val)).setWidth 64 = acc from hacc] at ht
      refine (X64StoreFault.K.test64rr ht rax rax _ ((hc t ht.mem ht.pkru).next rfl) rfl).mono fun t' ht' => ?_
      rw [gprs_get_set_self, BitVec.and_self] at ht'
      exact ⟨_, _, rfl, ht'⟩)
  exact ⟨_, mt, hs, i1, i2, i3, i6⟩

/-- **The comparison in the copy**: the guest halts in it, or both stand behind its branch, at the door of the target or behind the last slot. -/
theorem key_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (K : KeyAt ir st ra rb oa ob r2 a1)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (U : Upto ir plan j [] (keyCopy (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob (r2 != 0) (pkTarget st.vm.pc 16 a1)))
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st m.1.1) :
    Moves arch a ir plan fast H vm0 st m ∨
    ∃ (tkn : Bool) (st' : PackedIrState) (n : Nat) (mt : X64Arch.MachineState), Took ir sys 16 st st' ∧ StepN arch.machine n m.1 mt ∧
      ¬ st.vm.cu ≤ 0 ∧ 0 ≤ st'.vm.cu.toInt ∧ st'.coldMidBlock = false ∧ st'.vm.pc = (if tkn then pkTarget st.vm.pc 16 a1 else st.vm.pc + 16) ∧
      Host arch a ir plan fast vmE (if tkn then finalAt ir plan (jumpId ir (pkTarget st.vm.pc 16 a1))
        else offAt ir plan (keyCopy (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob (r2 != 0) (pkTarget st.vm.pc 16 a1))) 0 st' mt.1 := by
  have hF := X.cov.fits
  have P := placed_ooc hF X.starts hj
  have I := X.image
  obtain ⟨x, hx⟩ : ∃ x, x = keyRounds (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob 4 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = tick x (st.vm.pc + 15) := ⟨_, rfl⟩
  have eC : keyCopy (drvTargets ir (drvInp plan)).translateLoad s st.vm.pc ra rb oa ob (r2 != 0) (pkTarget st.vm.pc 16 a1) =
      t.withCb fun b => emitJccFixup (keyTest b) (if r2 != 0 then .ne else .e) (resolveJumpTarget t.targets (pkTarget st.vm.pc 16 a1)) := by rw [ht, hx]; rfl
  rw [eC] at U ⊢
  have o2 := steps_keyEnd (L := []) (B := fixedIds ir (drvInp plan)) t (if r2 != 0 then .ne else .e) (resolveJumpTarget t.targets (pkTarget st.vm.pc 16 a1))
  have o1 := steps_tick (L := []) (B := fixedIds ir (drvInp plan)) x (st.vm.pc + 15)
  have oR := steps_keyRounds (L := []) (B := fixedIds ir (drvInp plan)) s (drvTargets ir (drvInp plan)).translateLoad st.vm.pc ra rb oa ob 4
  rw [← ht] at o1; rw [← hx] at oR
  have Ut := U.back o2.1 o2.2.1 o2.2.2
  have Ux := Ut.back o1.1 o1.2.1 o1.2.2
  have wx := w.trans oR.2.2
  have wt := wx.trans o1.2.2
  rcases key_rounds X hj K w C 4 (Nat.le_refl _) (by rw [← hx]; exact Ux) with hm | ⟨n1, m1, r1, R⟩
  · exact .inl hm
  rw [← hx] at R
  obtain ⟨n2, m2, r2', v2, q⟩ := key_tick (ms := m1) (q := st.vm.pc + 15) X hj (k := 15) R.paid wx (by rw [← ht]; exact Ut) R.host
  have run := r1.trans r2'
  rcases q with ⟨hc, q⟩ | ⟨hc, q⟩
  · exact .inl (Moves.trans (m1 := (m2, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 run)
      (key_spent (m := (m2, m.2)) X hj K (Nat.le_refl _) hc R.ok (fun i hi _ => hi) q))
  right
  rw [← ht] at q
  have hroom := K.room
  have hz : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
  -- the guest
  obtain ⟨ws, ws', r3, a0, hop⟩ := K.op
  obtain ⟨wa, ta, da, hA⟩ := K.inA
  obtain ⟨wb, tb, db, hB⟩ := K.inB
  let v := fun i => keyWord ir st ra rb oa ob (2 * i)
  let u := fun i => keyWord ir st ra rb oa ob (2 * i + 1)
  have guest := guest_pubkey (sys := sys) (a := v) (b := u) hz (by omega) K.cold hop hA hB X.cov.wf.noGaps
    (fun k hk => by have := R.ok (2 * k) (by omega); unfold keyAddr at this; rw [pkAddr_even] at this; exact this)
    (fun k hk => by have := R.ok (2 * k + 1) (by omega); unfold keyAddr at this; rw [pkAddr_odd] at this; exact this)
    (fun lw h => by rw [K.wins] at h; cases h) (fun lw h => by rw [K.wins] at h; cases h)
  have T := X64OpSimMacro.guest_cond_of_eq guest (by rw [ite_self]; decide) (by rw [ite_self]; show ((16 : Nat) : Int) ≤ st.vm.cu.toInt; omega)
  rw [show (if pkTaken (r2 != 0) v u then Ir.decodeMacroCu 0 else Ir.decodeMacroCu 0) = 16 from ite_self _] at T
  have hacc : xmmLo m2.1 5 = pkAcc v u 4 := (lo_of v2 5).trans R.acc
  -- the branch
  have ext := (site_of X hj (wt.trans o2.2.2) U).ext
  rw [X64LayoutProofs.withCb_cb] at ext
  have St := site_of X hj wt Ut
  obtain ⟨x1, -⟩ := X64RunKit.ext_of_jcc I.wf ext
  obtain ⟨HL, hI⟩ := q.inv.mem
  obtain ⟨n3, m3, t1, i3, b3, a3, z3⟩ := test_run (arch := arch) (ms := m2) (tid := (mkFixedTargets ir.numSlots).pcTable) hI q.rel St.good.wf I.wf x1 q.at_ hacc
  have C3 : Host arch a ir plan fast vmE (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (keyTest t.cb).bytes.size) 16 st m3.1 :=
    ⟨b3, a3, ⟨⟨HL, i3⟩, q.inv.frame⟩⟩
  have gT : Grew t.cb (keyTest t.cb) := by unfold keyTest; infer_instance
  have w3 : CodeBufFixupsWf (keyTest t.cb) := (gT.ext (by have := x1.bytes.1; have := I.buf; omega) St.good.wf).2
  have J := P.target wt (o2.2.2.trans U.walk) (pkTarget st.vm.pc 16 a1)
  rw [pkAcc_zero] at z3
  have r := jccFixup_run (prof := arch.profile) (s0 := m3.1) (cc := if r2 != 0 then .ne else .e) (taken := pkTaken (r2 != 0) v u) C3.rel.1.1 (by
      unfold pkTaken
      dsimp only
      generalize ((v 0 == u 0) && (v 1 == u 1) && (v 2 == u 2) && (v 3 == u 3)) = z at z3 ⊢
      cases (r2 != 0) <;> cases z <;> (simp only [Bool.false_eq_true, ↓reduceIte]; first | (show m3.1.cpu.rflags.zf = _; exact z3) | (show (!m3.1.cpu.rflags.zf) = _; rw [z3])))
    C3.at_.1 C3.at_.2 w3 I.wf ext I.buf J.lt J.valid.1 J.inImg
  obtain ⟨m4, t4, C4⟩ := host_of_run (n' := 16) C3 r (fun _ _ _ _ => rfl) C3.rel.2
  rw [show t.targets = drvTargets ir (drvInp plan) from wt.targets.trans P.targets, jumpId_eq hF rfl] at C4
  refine ⟨pkTaken (r2 != 0) v u, _, _, m4, T, (run.trans t1).trans t4, hz, ?_, rfl, rfl, ?_⟩
  · show 0 ≤ (st.vm.cu - Int64.ofInt _).toInt
    show 0 ≤ (st.vm.cu - Int64.ofInt ((16 : Nat) : Int)).toInt
    rw [X64ColdMacro.cu_minus 16 (by omega)]; omega
  · have C5 := recount (n' := 0) (st' := PackedIrState.clearWins { st.vm with
      cu := st.vm.cu - Int64.ofInt ((16 : Nat) : Int)
      pc := if pkTaken (r2 != 0) v u then pkTarget st.vm.pc 16 a1 else st.vm.pc + (if (16 : UInt8) == 0 then 1 else (16 : UInt8).toNat) }) C4 rfl rfl rfl (by
        show (st.vm.cu - Int64.ofInt ((16 : Nat) : Int)).toBitVec - BitVec.ofNat 64 0 = _
        rw [cu_less]; exact BitVec.sub_zero _)
    have e : offAt ir plan (t.withCb fun b => emitJccFixup (keyTest b) (if r2 != 0 then .ne else .e) (resolveJumpTarget t.targets (pkTarget st.vm.pc 16 a1))) =
        x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
          (emitJccFixup (keyTest t.cb) (if r2 != 0 then .ne else .e) (resolveJumpTarget t.targets (pkTarget st.vm.pc 16 a1))).bytes.size := by
      unfold offAt; rw [X64LayoutProofs.withCb_cb]
    rw [e, show t.targets = drvTargets ir (drvInp plan) from wt.targets.trans P.targets]
    exact C5

/-- A backend compiles only programs that check no window. -/
theorem windowless {ir : PackedIrProg} (h : TargetIrWf ir) : X64ColdMacro.Windowless ir := fun q a b c d e hq => by
  by_cases hlt : q < ir.numSlots
  · have := h.fits q hlt
    rw [hq] at this; cases this
  · rw [getSlot_out h.slotsSize (by omega)] at hq; cases hq

/-- A comparison control stands at has its tail. -/
theorem keyAt_of (wf : TargetIrWf ir) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hca : X64ColdMacro.Cacheless ir st)
    (hk : (ir.getSlot st.vm.pc).isKey = true) : ∃ ra rb oa ob r2 a1, KeyAt ir st ra rb oa ob r2 a1 := by
  have T := wf.tails _ hlt
  have O := wf.operands _ hlt
  generalize hop : ir.getSlot st.vm.pc = op at T O hk
  cases op with
  | macroOp k sp ct ca ws ws' r2 r3 a0 a1 =>
    cases k <;> first | (cases hk; done) | skip
    obtain ⟨rfl, rfl, rfl, -⟩ := T.1
    obtain ⟨ra, rb, oa, ob, P⟩ := X64ColdMacro.pkTailB_sound (X64ColdMacro.pkTailB_of_tail T)
    obtain ⟨wa, ta, da, hA⟩ := P.first
    obtain ⟨wb, tb, db, x, y, hB, -⟩ := P.second
    have base : ∀ {q : Nat} {ws : UInt8} {t b : Sbpf.Reg} {o : Int16} {d : UInt16}, ir.getSlot q = .fastWinLoad ws .b8 t b o d → b.toNat < 11 := fun {q ws t b o d} h => by
      have := wf.operands q (X64ColdMacro.slot_ne_lt wf.toPackedIrWf (by rw [h]; simp))
      rw [h] at this
      simp only [IrOpView.operandOk, Bool.and_eq_true] at this
      simpa [rregOk] using this.2
    have room : st.vm.pc + 16 ≤ ir.numSlots := by
      simp only [IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at O
      exact O.1.2
    exact ⟨ra, rb, oa, ob, r2, a1, ⟨_, _, _, _, hop⟩, P, ⟨_, _, _, hA⟩, ⟨_, _, _, hB⟩, base hA, base hB, room, hcold, hca.getWin (windowless wf)⟩
  | _ => cases hk

/-- **The comparison as a slot of the copy.** -/
theorem key_out (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {f : Nat} {T : FixedTargets}
    (hT : T.translateLoad = (drvTargets ir (drvInp plan)).translateLoad) (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (U : Upto ir plan j [] (emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s))
    (hd : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hE : st.vm.pc < plan.blocks[i]!.endPc.toNat) (hk : (ir.getSlot st.vm.pc).isKey = true)
    (hcold : st.coldMidBlock = false) (G : Guest ir plan fast sys vm0 vmE st m.2) (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st m.1.1) :
    ∃ s', emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T st.vm.pc (f + 1) s =
        emitX64ColdOocDesc.go ir (drvInp plan).info plan.blocks[i]!.endPc.toNat T (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) f s' ∧
      Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s' ∧ Goes1 H plan fast vm0 vmE s' (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st m := by
  have hBd := X.bounds hi
  have hlt : st.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hE hBd.le
  obtain ⟨ra, rb, oa, ob, r2, a1, K⟩ := keyAt_of X.cov.wf hlt hcold G.cacheless hk
  obtain ⟨ws, ws', r3, a0, hop⟩ := K.op
  obtain ⟨wa, ta, da, hA⟩ := K.inA
  obtain ⟨wb, tb, db, hB⟩ := K.inB
  have loc : Local (ir.getSlot st.vm.pc) := by rw [hop]; exact ⟨by simp, by simp, by simp, by simp⟩
  rw [show (ir.getSlot st.vm.pc).slotSpan = 16 by rw [hop]; rfl]
  rw [go_key s hE hop hA hB, hT] at U ⊢
  have o := steps_keyCopy (L := []) (B := fixedIds ir (drvInp plan)) s (drvTargets ir (drvInp plan)).translateLoad st.vm.pc ra rb oa ob (r2 != 0) (pkTarget st.vm.pc 16 a1)
  refine ⟨_, rfl, w.trans o.2.2, ?_⟩
  rcases key_run X hj K w (U.back (leaves_coldGo ir _ _ T f _ _ (.refl _ _)) (tidy_coldGo ir _ _ T f _ _ (.refl _)) (walk_coldOocGo ir _ _ T f _ _ (.refl _ _))) C with hm | ⟨tkn, st', k, mt, T1, run, h0, f1, c1, p1, C1⟩
  · exact .inr hm
  have run := X64Arch.stepN_oracle_of_machine arch H m.2 run
  have G1 := G.step h0 hlt hcold loc T1
  cases tkn with
  | false => exact .inl ⟨16, st', k, mt, T1, run, G1, p1, c1, f1, C1.rel, C1.at_, C1.inv⟩
  | true =>
    have ho := X.cov.wf.operands _ hlt
    rw [hop] at ho
    have htl : pkTarget st.vm.pc 16 a1 < ir.numSlots := by
      simp only [IrOpView.operandOk, macroArgsOk, jumpOk, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.2
    have hs1 : (ir.getSlot st.vm.pc).isBlockTerminator = true ∧ pkTarget st.vm.pc 16 a1 ∈ Reach.starts ir st.vm.pc (ir.getSlot st.vm.pc) := by
      rw [hop]; exact ⟨rfl, List.mem_cons_self⟩
    exact .inr (Moves.arrive X (m' := (mt, m.2)) T1.goes run G1 p1 (fun _ => c1)
      (.inr ⟨htl, hBd.lands X.heads hd hE hs1.1 hs1.2 htl⟩) ⟨C1.rel, C1.at_, C1.inv.mem⟩)

end Sim

#trjitt_verify_axioms go_key
#trjitt_verify_axioms key_spent
#trjitt_verify_axioms key_fault
#trjitt_verify_axioms key_round
#trjitt_verify_axioms key_run
#trjitt_verify_axioms key_out

end Trjitt.Backend.X64Native
