import Trjitt.Backend.X64NativePlace
import Trjitt.Backend.X64ProgramSim
import Trjitt.Backend.X64GuardPlace

/-!
# The meter code of the copy, in the compiled image

`tick_run`, `ladder_run` and `forked_run` take the host through the pieces of `X64NativeEmit` where the compiled image has them: to the
next piece, or to the stub of the pure blocks, which reports the slot at which the guest is out of compute (`Spent`). `spent_moves` goes from there to the C caller.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (udiv64Clob sliceOp_macro sim_emitX64Op_constUdiv64)
open Trjitt.Emit.ConstDiv (Udiv64Magic chooseUdiv64Magic)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless)
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64ColdRepair (cleared)
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64OpSimLatch
open Trjitt.Backend.X64ColdMacro (HaltsAt)

/-! ## The pieces are ordinary emission -/

section Pieces
variable {L : List Nat} {B : Nat} (s : EmitState) (pc k n : Nat)

theorem steps_tick : Leaves L s (tick s pc) ∧ Tidy s (tick s pc) ∧ Walk B s (tick s pc) := by
  unfold tick; exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem steps_enter : Leaves L s (enter s pc) ∧ Tidy s (enter s pc) ∧ Walk B s (enter s pc) := by
  unfold enter; exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem steps_rung : Leaves L s (rungAt s k pc) ∧ Tidy s (rungAt s k pc) ∧ Walk B s (rungAt s k pc) :=
  ⟨leaves_rungAt_self s k pc, tidy_rungAt_self s k pc, walk_rungAt_self s k pc⟩

theorem steps_rungs (f : Nat → Nat) (n : Nat) : Leaves L s (s.rungs f n) ∧ Tidy s (s.rungs f n) ∧ Walk B s (s.rungs f n) :=
  ⟨leaves_rungs_self s f n, tidy_rungs_self s f n, walk_rungs_self s f n⟩

theorem steps_ladder (f : Nat → Nat) (n : Nat) : Leaves L s (ladder s f n) ∧ Tidy s (ladder s f n) ∧ Walk B s (ladder s f n) :=
  ⟨leaves_ladder_self s f n, tidy_ladder_self s f n, walk_ladder_self s f n⟩

end Pieces

section Instances
variable {L : List Nat} {B : Nat} {s0 : EmitState} (s : EmitState) (f : Nat → Nat) (n : Nat)

theorem steps_forked (cmp : CodeBuf → CodeBuf) (hg : ∀ b, Grew b (cmp b)) (cc : X64Cond) (g : Bool → Nat → Nat) (ca ct : Nat) :
    Leaves [] s (forked s cmp cc g ca ct) ∧ Tidy s (forked s cmp cc g ca ct) ∧ Walk B s (forked s cmp cc g ca ct) := by
  haveI := hg
  unfold forked; dsimp only
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end Instances

/-- The meter balance at a rung. -/
theorem rung_zero {x : Int64} {i : Nat} (h : x.toInt = i) (hi : i < 2 ^ 31) : x.toBitVec - BitVec.ofNat 64 i = (0 : Int64).toBitVec := by
  have e : x.toBitVec = BitVec.ofNat 64 i := BitVec.eq_of_toInt_eq (by
    rw [BitVec.toInt_ofNat']; exact Eq.trans h (Int.bmod_eq_of_le (by omega) (by omega)).symm)
  rw [e, BitVec.sub_self]; rfl

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vm0 vmE : VmState} {j : Nat} {L : List Nat}
  {st : PackedIrState} {ms : X64Arch.MachineState} {s : EmitState}

/-- The host at offset `off` for the guest state `st` with `n` units outstanding. -/
abbrev Host (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState) (off n : Nat)
    (st : PackedIrState) (s : State) : Prop :=
  HostAt ir.version ir.cfg arch.profile.feat (oracleEnv a)
    (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) fast
    ir.cfg.stackFrameSize (compileX64 ir plan).code off n st s

/-- Only registers, memory, frames and the meter balance of the guest count. -/
theorem recount {off n n' : Nat} {st st' : PackedIrState} {t : State} (C : Host arch a ir plan fast vmE off n st t)
    (h1 : st'.vm.regs = st.vm.regs) (h2 : st'.vm.mem = st.vm.mem) (h3 : st'.vm.frames = st.vm.frames)
    (h4 : st'.vm.cu.toBitVec - BitVec.ofNat 64 n' = st.vm.cu.toBitVec - BitVec.ofNat 64 n) : Host arch a ir plan fast vmE off n' st' t := by
  obtain ⟨HL, hI⟩ := C.inv.mem
  have hp := hI.inv.proc
  have h10 : st'.vm.getReg 10 = st.vm.getReg 10 := by unfold VmState.getReg; rw [h1]
  have hM := hI.sameMem (st' := st') rfl rfl rfl rfl hp.ac hI.df hp.shstk h2 h3 h10
  exact ⟨⟨x64SimRel_of_regs C.rel.1 h1, by rw [C.rel.2, h4]⟩, C.at_, ⟨HL, hM⟩, fun hf => framePos_of hI hM h10 (C.inv.frame hf)⟩

/-- Where the stub says a guest stops that goes on from `p` with `c` units, and what it says is left. -/
def spentPc (p : Nat) (c : Int64) : Nat := if c ≤ 0 then p else p + c.toInt.toNat
def spentCu (c : Int64) : Int64 := if c ≤ 0 then c else 0

theorem spent_vm (vm : VmState) : oocVm vm = { vm with pc := spentPc vm.pc vm.cu, cu := spentCu vm.cu } := by
  unfold oocVm spentPc spentCu; split <;> rfl

/-- **The host stands at the stub of the pure blocks for a guest out of compute at `q`** with `n` units outstanding. -/
def Spent (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (vmE : VmState) (q n : Nat)
    (st : PackedIrState) (t : State) : Prop :=
  ∃ (p r : Nat) (c : Int64), Host arch a ir plan fast vmE (finalAt ir plan (spentTarget (drvTargets ir (drvInp plan)) p.toUInt32).toNat) r st t ∧
    ArgsIn p.toUInt32 t.cpu.gpr ∧ c.toBitVec = st.vm.cu.toBitVec - BitVec.ofNat 64 r ∧ spentPc p c = q ∧
    (spentCu c).toBitVec = st.vm.cu.toBitVec - BitVec.ofNat 64 n

theorem Spent.live {q n : Nat} {st : PackedIrState} {t : State} (h : Spent arch a ir plan fast vmE q n st t) :
    ∃ off r, LiveIn arch a ir plan vmE off st r t := by
  obtain ⟨p, r, c, C, -⟩ := h
  exact ⟨_, r, C.rel, C.at_, C.inv.mem⟩

/-- Only registers, memory, frames and the meter balance of the guest count. -/
theorem Spent.recount {q n n' : Nat} {st st' : PackedIrState} {t : State} (h : Spent arch a ir plan fast vmE q n st t)
    (h1 : st'.vm.regs = st.vm.regs) (h2 : st'.vm.mem = st.vm.mem) (h3 : st'.vm.frames = st.vm.frames)
    (h4 : st'.vm.cu.toBitVec - BitVec.ofNat 64 n' = st.vm.cu.toBitVec - BitVec.ofNat 64 n) : Spent arch a ir plan fast vmE q n' st' t := by
  obtain ⟨p, r, c, C, h5, h6, h7, h8⟩ := h
  have e : st'.vm.cu.toBitVec - BitVec.ofNat 64 (st'.vm.cu.toBitVec - c.toBitVec).toNat = c.toBitVec := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    generalize st'.vm.cu.toBitVec = x; generalize c.toBitVec = y; bv_omega
  exact ⟨p, _, c, X64Native.recount C h1 h2 h3 (e.trans h6), h5, e.symm, h7, h8.trans h4.symm⟩

/-- At the stub, with `n` units outstanding of which none is missing: the guest stops at `p`, or `i` slots on if `i` units are left. -/
theorem spent_none {p : Nat} {st : PackedIrState} {t : State} (h0 : st.vm.cu ≤ 0)
    (C : Host arch a ir plan fast vmE (finalAt ir plan (spentTarget (drvTargets ir (drvInp plan)) p.toUInt32).toNat) 0 st t)
    (h : ArgsIn p.toUInt32 t.cpu.gpr) : Spent arch a ir plan fast vmE p 0 st t :=
  ⟨p, 0, st.vm.cu, C, h, (BitVec.sub_zero _).symm, by unfold spentPc; rw [ite_eq_left h0], by unfold spentCu; rw [ite_eq_left h0]; exact (BitVec.sub_zero _).symm⟩

theorem spent_some {p i : Nat} {st : PackedIrState} {t : State} (h1 : 1 ≤ i) (hi : i < 2 ^ 31) (h0 : st.vm.cu.toInt = i)
    (C : Host arch a ir plan fast vmE (finalAt ir plan (spentTarget (drvTargets ir (drvInp plan)) p.toUInt32).toNat) 0 st t)
    (h : ArgsIn p.toUInt32 t.cpu.gpr) : Spent arch a ir plan fast vmE (p + i) i st t := by
  have hc : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  exact ⟨p, 0, st.vm.cu, C, h, (BitVec.sub_zero _).symm, by unfold spentPc; rw [ite_eq_right hc, h0]; rfl,
    by unfold spentCu; rw [ite_eq_right hc]; exact (rung_zero h0 hi).symm⟩

/-- At the stub with an empty meter. -/
theorem spent_empty {p i : Nat} {st : PackedIrState} {t : State} (hi : i < 2 ^ 31) (h0 : st.vm.cu.toInt = i)
    (C : Host arch a ir plan fast vmE (finalAt ir plan (spentTarget (drvTargets ir (drvInp plan)) p.toUInt32).toNat) i st t)
    (h : ArgsIn p.toUInt32 t.cpu.gpr) : Spent arch a ir plan fast vmE p i st t :=
  ⟨p, i, 0, C, h, (rung_zero h0 hi).symm, rfl, (rung_zero h0 hi).symm⟩

/-- The guest at `u` halts some steps on, and the host, live for `st`, reports it. -/
theorem ends_of_run (X : Setting arch a ir plan fast H) {vmE vm : VmState} {off n k : Nat} {st u : PackedIrState}
    {vm' : VmState} {code : ExitCode} {m m' : X64Arch.MachineState × HostSide} (hf : Fated ir sys code vm' u) (al : X64ColdMacro.Alike code vm vm') (hc : code ≠ .ok)
    (hL : LiveIn arch a ir plan vmE off st n m.1.1) (run : StepN (arch.oracleMachine H) k m m')
    (hh : HaltRel a code vm m'.1.1) : Ends arch a ir H u m := by
  obtain ⟨a1, a2, -⟩ := al
  have o := X64WholeSim.Observed.of_haltRel hh
  refine ⟨code, vm', hf, k, m', ?_, run,
    .failed hc ⟨o.clean, o.exit, o.abort, by rw [a2]; exact o.cu, by rw [a1]; exact o.haltPc, fun e => absurd e hc⟩⟩
  cases run with
  | zero => exact absurd hh (live_not_halted X.abi X.room hL)
  | succ _ _ => omega

/-- **From the stub to the C caller.** -/
theorem spent_halts (X : Setting arch a ir plan fast H) {q n : Nat} {ms : X64Arch.MachineState}
    {vm' : VmState} (hq : q ≤ ir.numSlots) (h : Spent arch a ir plan fast vmE q n st ms.1)
    (v1 : vm'.regs = st.vm.regs) (v2 : vm'.pc = q) (v3 : st.vm.cu.toBitVec - BitVec.ofNat 64 n = vm'.cu.toBitVec) :
    ∃ (mt : X64Arch.MachineState) (k : Nat), StepN arch.machine k ms mt ∧ HaltRel a .outOfCompute vm' mt.1 := by
  obtain ⟨p, r, c, C, h5, h6, h7, h8⟩ := h
  have C' := recount (st' := { st with vm := { st.vm with cu := c + 1 } }) (n' := 1) C rfl rfl rfl (by
    rw [← h6]
    show (c + 1).toBitVec - 1#64 = _
    rw [Int64.toBitVec_add]; exact BitVec.add_sub_cancel _ _)
  obtain ⟨HL, hI⟩ := C'.inv.mem
  obtain ⟨o, -, -, x⟩ := ((between_of_memInv (n := 0 + 1) X.abi hI C'.rel C'.at_).2).exitSite X.abi X.room X.img
  have hp : p ≤ q := by rw [← h7]; unfold spentPc; split <;> omega
  have hn : ir.numSlots < 2 ^ 32 := by have := fixedIds_lt X.cov.fits; unfold fixedIds at this; omega
  obtain ⟨k, t, s1, s2⟩ := spent_edge X.cov.fits (vm := { vm' with pc := p, cu := c }) (pc := p.toUInt32) X.abi
    (exitSite_congr x v1 (by show c = c + 1 - 1; rw [Int64.add_sub_cancel])) (by show p = _; exact (toUInt32_toNat_of_lt (by omega)).symm) C'.at_.1 h5.1 h5.2
  refine ⟨t, k, s1, ?_⟩
  have e : oocVm { vm' with pc := p, cu := c } = vm' := by
    rw [spent_vm]
    have e1 : spentCu c = vm'.cu := Int64.toBitVec_inj.mp (h8.trans v3)
    show ({ vm' with pc := spentPc p c, cu := spentCu c } : VmState) = vm'
    rw [h7, ← v2, e1]
  rwa [e] at s2

/-- So the guest that stands there is matched, and so is one at `u` that halts with the registers of `st`. -/
theorem spent_moves (X : Setting arch a ir plan fast H) {q n : Nat} {m : X64Arch.MachineState × HostSide}
    {vm' : VmState} {u : PackedIrState} (hq : q ≤ ir.numSlots) (h : Spent arch a ir plan fast vmE q n st m.1.1) (hg : HaltsAt ir sys .outOfCompute vm' u)
    (v1 : vm'.regs = st.vm.regs) (v2 : vm'.pc = q) (v3 : st.vm.cu.toBitVec - BitVec.ofNat 64 n = vm'.cu.toBitVec) :
    Moves arch a ir plan fast H vm0 u m := by
  obtain ⟨mt, k, r1, r2⟩ := spent_halts X hq h v1 v2 v3
  obtain ⟨_, _, L⟩ := h.live
  exact .inr (ends_of_run X (.now hg) (.refl _ _) (by decide) L (m' := (mt, m.2)) (X64Arch.stepN_oracle_of_machine arch H m.2 r1) r2)

/-! ## The site of a state -/

/-- What the pieces need of a state of the copy. -/
structure Site (ir : PackedIrProg) (plan : MachPlan) (s : EmitState) : Prop where
  good  : Good (fixedIds ir (drvInp plan)) s
  small : Small s
  ext   : X64Ext s.cb (compileX64CodeBuf ir plan).1

theorem site_of (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s)
    (U : Upto ir plan j L s) : Site ir plan s :=
  have P := placed_ooc X.cov.fits X.starts hj
  ⟨P.good_at w U.walk, U.walk.small P.small, P.ext_at w U.walk⟩

/-- An id allocated in the copy. -/
theorem id_at (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {id : UInt32} (h1 : fixedIds ir (drvInp plan) ≤ id.toNat)
    (h2 : id.toNat < (copyS1 ir plan j).targetOffs.size) :
    IdAt (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable id := by
  obtain ⟨d1, -, d3⟩ := compiled_dynIds X.cov.fits
  have h3 := Nat.lt_of_lt_of_le h2 (placed_ooc X.cov.fits X.starts hj).ids
  obtain ⟨q1, q2⟩ := d3 _ h1 h3
  exact ⟨Nat.lt_of_lt_of_le h3 d1, q1, q2⟩

/-- The stub's entries are in the image. -/
theorem spent_id (X : Setting arch a ir plan fast H) (pc : UInt32) :
    IdAt (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable (spentTarget (drvTargets ir (drvInp plan)) pc) := by
  have hf := fixedIds_lt X.cov.fits
  have L5 := compiled_oocPureShared X.cov.fits
  have L6 := compiled_oocPureWide X.cov.fits
  have e5 : (drvTargets ir (drvInp plan)).oocPureShared.toNat = ir.numSlots + 5 := fixed_toNat ir (drvInp plan) hf (by decide)
  have e6 : (drvTargets ir (drvInp plan)).oocPureWide.toNat = ir.numSlots + 6 := fixed_toNat ir (drvInp plan) hf (by decide)
  unfold spentTarget
  split
  · exact ⟨by rw [e5]; exact L5.lt, by rw [e5]; exact L5.valid.1, by rw [e5]; exact L5.inside⟩
  · exact ⟨by rw [e6]; exact L6.lt, by rw [e6]; exact L6.valid.1, by rw [e6]; exact L6.inside⟩

/-- Every state of the copy has the driver's targets. -/
theorem copy_targets (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) : s.targets = drvTargets ir (drvInp plan) := by
  rw [w.targets, markTargetHere_targets]; exact sOoc_targets ir (drvInp plan) j

/-! ## The runs -/

/-- **The door of a macro.** -/
theorem enter_run_vec (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {q : Nat}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (enter s q))
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧
      ((st.vm.cu ≤ 0 ∧ Spent arch a ir plan fast vmE q 0 st mt.1) ∨
        (¬ st.vm.cu ≤ 0 ∧ Host arch a ir plan fast vmE (offAt ir plan (enter s q)) 0 st mt.1)) := by
  obtain ⟨s1, s2, s3⟩ := steps_enter (L := L) (B := fixedIds ir (drvInp plan)) s q
  have G := site_of X hj w (U.back s1 s2 s3)
  have G' := site_of X hj (w.trans s3) U
  have ecb : (enter s q).cb = emitSpentGate s.cb (drvTargets ir (drvInp plan)) q.toUInt32 := by
    unfold enter; rw [withTargets_eq, X64LayoutProofs.withCb_cb, copy_targets w]
  have ext := G'.ext
  rw [ecb] at ext
  obtain ⟨k, mt, r1, rv, ra, r2⟩ := spentGate_host (a := arch) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
    (wf_compiled X.cov.fits) X.cov.fits.bytes G.good.wf (spent_id X _) ext C
  refine ⟨k, mt, r1, rv, ?_⟩
  by_cases h0 : st.vm.cu ≤ 0
  · rw [ite_eq_left h0] at r2
    exact .inl ⟨h0, spent_none h0 r2 ra⟩
  · rw [ite_eq_right h0] at r2
    exact .inr ⟨h0, by unfold offAt; rw [ecb]; exact r2⟩

theorem enter_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {q : Nat}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (enter s q))
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      ((st.vm.cu ≤ 0 ∧ Spent arch a ir plan fast vmE q 0 st mt.1) ∨
        (¬ st.vm.cu ≤ 0 ∧ Host arch a ir plan fast vmE (offAt ir plan (enter s q)) 0 st mt.1)) :=
  have ⟨k, mt, hs, _, C⟩ := enter_run_vec X hj w U C
  ⟨k, mt, hs, C⟩

/-- **One unit**: the guest is out of compute at `q`, or the host stands behind the debit. -/
theorem tick_run_vec (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {q : Nat}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (tick s q))
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧ mt.1.cpu.vec = ms.1.cpu.vec ∧
      ((st.vm.cu ≤ 0 ∧ Spent arch a ir plan fast vmE q 0 st mt.1) ∨
        (¬ st.vm.cu ≤ 0 ∧ Host arch a ir plan fast vmE (offAt ir plan (tick s q)) 1 st mt.1)) := by
  have et : tick s q = (enter s q).withCb fun b => pay b 1 := by
    rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  rw [et] at U ⊢
  have s3 : ∀ B, Walk B (enter s q) ((enter s q).withCb fun b => pay b 1) := fun B => inferInstance
  have U1 := U.back (s := enter s q) inferInstance inferInstance (s3 _)
  obtain ⟨k, mt, r1, rv, r2⟩ := enter_run_vec X hj w U1 C
  rcases r2 with r2 | ⟨h0, r2⟩
  · exact ⟨k, mt, r1, rv, .inl r2⟩
  have w1 := w.trans (steps_enter (L := L) s q).2.2
  have G := site_of X hj w1 U1
  have ext := (site_of X hj (w1.trans (s3 _)) U).ext
  rw [X64LayoutProofs.withCb_cb] at ext
  obtain ⟨k2, m2, t1, tv, t2⟩ := pay_host_vec (a := arch) (n := 1) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
    (wf_compiled X.cov.fits) G.good.wf (by decide) ext r2
  exact ⟨_, m2, r1.trans t1, tv.trans rv, .inr ⟨h0, by unfold offAt; rw [X64LayoutProofs.withCb_cb]; exact t2⟩⟩

theorem tick_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {q : Nat}
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (tick s q))
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      ((st.vm.cu ≤ 0 ∧ Spent arch a ir plan fast vmE q 0 st mt.1) ∨
        (¬ st.vm.cu ≤ 0 ∧ Host arch a ir plan fast vmE (offAt ir plan (tick s q)) 1 st mt.1)) :=
  have ⟨k, mt, hs, _, C⟩ := tick_run_vec X hj w U C
  ⟨k, mt, hs, C⟩

/-- **One rung**, with `k` units or more left. -/
theorem rung_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {q k : Nat} (hk : k < 2 ^ 31)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (rungAt s k q)) (hL : ∀ i ∈ L, i < s.targetOffs.size)
    (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (i : Nat) (mt : X64Arch.MachineState), StepN arch.machine i ms mt ∧
      ((st.vm.cu.toInt = k ∧ Spent arch a ir plan fast vmE q k st mt.1) ∨
        (st.vm.cu.toInt ≠ k ∧ Host arch a ir plan fast vmE (offAt ir plan (rungAt s k q)) 0 st mt.1)) := by
  obtain ⟨-, -, s3⟩ := steps_rung (L := L) (B := fixedIds ir (drvInp plan)) s q k
  have G := site_of X hj w (U.back (steps_rung (L := L) (B := 0) s q k).1 (steps_rung (L := L) (B := 0) s q k).2.1 s3)
  have G' := site_of X hj (w.trans s3) U
  -- the pieces of the rung
  obtain ⟨x, hx⟩ : ∃ x, x = s.allocTarget.1.withCb fun b => emitRung b (drvTargets ir (drvInp plan)) k q.toUInt32 s.allocTarget.2 := ⟨_, rfl⟩
  have eR : rungAt s k q = x.markTargetHere s.allocTarget.2 := by
    rw [hx, ← copy_targets (w.trans (inferInstance : Walk _ s s.allocTarget.1))]
    show (s.allocTarget.1.withTargets fun b t => emitRung b t k q.toUInt32 s.allocTarget.2).markTargetHere s.allocTarget.2 = _
    rw [withTargets_eq]
  have wx : ∀ B, Walk B s.allocTarget.1 x := fun B => by rw [hx]; infer_instance
  have tx : Tidy s.allocTarget.1 (x.markTargetHere s.allocTarget.2) := by rw [hx]; infer_instance
  rw [eR] at U G' ⊢
  have z' := G'.small.1
  have zU := U.tidy.size
  rw [mark_size] at z' zU
  have zx : s.targetOffs.size + 1 ≤ x.targetOffs.size := by have := tx.size; rwa [mark_size, alloc_size] at this
  have gx : Small x := by have := G'.small; unfold Small at this ⊢; rwa [mark_size, markTargetHere_cb] at this
  obtain ⟨n1, n2⟩ := fresh_stub G.good tx (by rw [mark_size]; exact z')
  have Gx := ((inferInstance : Walk (fixedIds ir (drvInp plan)) s s.allocTarget.1).trans (wx _)).good gx G.good
  have hB := G.good.base
  have ecb : x.cb = emitRung s.cb (drvTargets ir (drvInp plan)) k q.toUInt32 s.allocTarget.2 := by
    rw [hx, X64LayoutProofs.withCb_cb, X64DriverWalk.allocTarget_cb]
  have ext := G'.ext
  rw [markTargetHere_cb, ecb] at ext
  obtain ⟨i, mt, r1, r2⟩ := rung_host (a := arch) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
    (wf_compiled X.cov.fits) X.cov.fits.bytes G.good.wf hk (spent_id X _)
    (id_at X hj (by rw [n1]; omega) (by rw [n1]; omega)) ext C
  refine ⟨i, mt, r1, r2.imp (fun ⟨e, ra, r⟩ => ⟨e, spent_empty hk e r ra⟩) fun ⟨e, r⟩ => ⟨e, ?_⟩⟩
  have hl := U.label X.cov.fits hj (by rw [n1]; omega) (by rw [n1]; omega) (fun hm => by have := hL _ hm; omega) Gx.skip Gx.wf n2
  unfold offAt at hl ⊢
  rw [markTargetHere_cb, ← hl]; exact r

/-- **The rungs.** The guest runs out at one of the slots `f 1 .. f n`, or the host is behind them all. -/
theorem rungs_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {f : Nat → Nat} :
    ∀ (n : Nat), n < 2 ^ 31 → Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s → Upto ir plan j L (s.rungs f n) →
    (∀ i ∈ L, i < s.targetOffs.size) → 0 < st.vm.cu.toInt → Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1 →
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      ((∃ i, 1 ≤ i ∧ i ≤ n ∧ st.vm.cu.toInt = i ∧ Spent arch a ir plan fast vmE (f i) i st mt.1) ∨
        ((n : Int) < st.vm.cu.toInt ∧ Host arch a ir plan fast vmE (offAt ir plan (s.rungs f n)) 0 st mt.1))
  | 0, _, _, _, _, hcu, C => ⟨0, ms, .zero _, .inr ⟨hcu, C⟩⟩
  | n + 1, hn, w, U, hL, hcu, C => by
    have U1 := U.back (steps_rung (L := L) (B := 0) (s.rungs f n) (f (n + 1)) (n + 1)).1
      (steps_rung (L := L) (B := 0) (s.rungs f n) (f (n + 1)) (n + 1)).2.1 (steps_rung (L := L) (s.rungs f n) (f (n + 1)) (n + 1)).2.2
    obtain ⟨l1, -, l3⟩ := steps_rungs (L := L) (B := fixedIds ir (drvInp plan)) s f n
    obtain ⟨k, mt, r1, r2⟩ := rungs_run X hj n (by omega) w U1 hL hcu C
    rcases r2 with ⟨i, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · exact ⟨k, mt, r1, .inl ⟨i, h1, by omega, h3, h4⟩⟩
    obtain ⟨k', mu, t1, t2⟩ := rung_run X hj hn (w.trans l3) U (fun i hi => Nat.lt_of_lt_of_le (hL i hi) l1.size) h2
    refine ⟨_, mu, r1.trans t1, ?_⟩
    rcases t2 with ⟨e, t⟩ | ⟨e, t⟩
    · exact .inl ⟨n + 1, by omega, Nat.le_refl _, e, t⟩
    · exact .inr ⟨by omega, t⟩

theorem inRow_at {f : Nat → Nat} {n : Nat} (h : EmitState.inRow f n = true) : 0 < f 1 ∧ ∀ i, 1 ≤ i → i ≤ n → f i = f 1 - 1 + i := by
  unfold EmitState.inRow at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨-, h1, h2⟩ := h
  refine ⟨h1, fun i hi hn => ?_⟩
  have := h2 (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi] at this
  omega

/-- **The stops of a macro.** The guest runs out at one of the slots `f 1 .. f n`, or it has more than `n` units and the host is behind the check. -/
theorem ladder_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {f : Nat → Nat} (n : Nat) (hn : n + 1 < 2 ^ 31)
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j L (ladder s f n))
    (hL : ∀ i ∈ L, i < s.targetOffs.size) (hcu : 0 < st.vm.cu.toInt) (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      ((∃ i, 1 ≤ i ∧ i ≤ n ∧ st.vm.cu.toInt = i ∧ Spent arch a ir plan fast vmE (f i) i st mt.1) ∨
        ((n : Int) < st.vm.cu.toInt ∧ Host arch a ir plan fast vmE (offAt ir plan (ladder s f n)) 0 st mt.1)) := by
  obtain ⟨s1, s2, s3⟩ := steps_ladder (L := L) (B := fixedIds ir (drvInp plan)) s f n
  cases hr : EmitState.inRow f n with
  | false =>
    have e : ladder s f n = s.rungs f n := by unfold ladder EmitState.ladder; rw [hr]; rfl
    rw [e] at U ⊢
    exact rungs_run X hj n (by omega) w U hL hcu C
  | true =>
    obtain ⟨h1, h2⟩ := inRow_at hr
    have G := site_of X hj w (U.back s1 s2 s3)
    have G' := site_of X hj (w.trans s3) U
    have ecb : (ladder s f n).cb = emitShortGate s.cb (drvTargets ir (drvInp plan)) (f 1 - 1).toUInt32 (n + 1) := by
      unfold ladder EmitState.ladder
      rw [hr, ite_eq_left rfl, withTargets_eq, X64LayoutProofs.withCb_cb, copy_targets w]
    have ext := G'.ext
    rw [ecb] at ext
    obtain ⟨k, mt, r1, ra, r2⟩ := shortGate_host (a := arch) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
      hn (wf_compiled X.cov.fits) X.cov.fits.bytes G.good.wf (spent_id X _) ext C
    refine ⟨k, mt, r1, ?_⟩
    by_cases h0 : st.vm.cu.toInt < ((n + 1 : Nat) : Int)
    · rw [ite_eq_left h0] at r2
      obtain ⟨i, hi⟩ : ∃ i : Nat, st.vm.cu.toInt = i := ⟨st.vm.cu.toInt.toNat, by omega⟩
      refine .inl ⟨i, by omega, by omega, hi, ?_⟩
      rw [h2 i (by omega) (by omega)]
      exact spent_some (by omega) (by omega) hi r2 ra
    · rw [ite_eq_right h0] at r2
      exact .inr ⟨by omega, by unfold offAt; rw [ecb]; exact r2⟩

/-- **Both outcomes of a macro.** `tkn` is the verdict of its comparison. The guest runs out within the price of that outcome, or it can pay
    it and the host is behind the rungs. -/
theorem forked_run (X : Setting arch a ir plan fast H) (hj : j < plan.coldOocDescs.size) {f : Bool → Nat → Nat} {ca ct : Nat} {cmp : CodeBuf → CodeBuf} {cc : X64Cond} {tkn : Bool} (h1 : 1 ≤ ca) (h2 : 1 ≤ ct) (h3 : ca < 2 ^ 31) (h4 : ct < 2 ^ 31)
    (hc : Decides arch.profile st.vm s.cb (cmp s.cb) cc tkn) (hg : ∀ b, Grew b (cmp b))
    (w : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) s) (U : Upto ir plan j [] (forked s cmp cc f ca ct))
    (hcu : 0 < st.vm.cu.toInt) (C : Host arch a ir plan fast vmE (offAt ir plan s) 0 st ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      ((∃ i, 1 ≤ i ∧ i < (if tkn then ct else ca) ∧ st.vm.cu.toInt = i ∧ Spent arch a ir plan fast vmE (f tkn i) i st mt.1) ∨
        (((if tkn then ct else ca : Nat) : Int) ≤ st.vm.cu.toInt ∧ Host arch a ir plan fast vmE (offAt ir plan (forked s cmp cc f ca ct)) 0 st mt.1)) := by
  -- the states: both labels, the branch, the rungs of the failing outcome, the jump, the rungs of the other
  obtain ⟨t, ht⟩ : ∃ t, t = s.allocTarget := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = t.1.allocTarget := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x, x = r.1.withCb fun b => emitJccFixup (cmp b) cc t.2 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, x = ladder x0 (f false) (ca - 1) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = x1.withCb fun b => emitJmpFixup b r.2 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x, x = ladder (x2.markTargetHere t.2) (f true) (ct - 1) := ⟨_, rfl⟩
  have eF : forked s cmp cc f ca ct = x3.markTargetHere r.2 := by rw [hx3, hx2, hx1, hx0, hr, ht]; rfl
  rw [eF] at U ⊢
  haveI := hg
  have T3 : Tidy (x2.markTargetHere t.2) x3 := by rw [hx3]; exact (steps_ladder (L := []) (B := 0) _ _ _).2.1
  have T1 : Tidy x0 x1 := by rw [hx1]; exact (steps_ladder (L := []) (B := 0) _ _ _).2.1
  have W1 : ∀ B, Walk B x0 x1 := fun B => by rw [hx1]; exact (steps_ladder (L := []) _ _ _).2.2
  have W3 : ∀ B, Walk B (x2.markTargetHere t.2) x3 := fun B => by rw [hx3]; exact (steps_ladder (L := []) _ _ _).2.2
  have T2 : Tidy x1 x2 := by rw [hx2]; infer_instance
  have W2 : ∀ B, Walk B x1 x2 := fun B => by rw [hx2]; infer_instance
  have T0 : Tidy r.1 x0 := by rw [hx0]; infer_instance
  have W0 : ∀ B, Walk B r.1 x0 := fun B => by rw [hx0]; infer_instance
  have Wt : Walk (fixedIds ir (drvInp plan)) s t.1 := by rw [ht]; infer_instance
  have Wr : Walk (fixedIds ir (drvInp plan)) t.1 r.1 := by rw [hr]; infer_instance
  -- sizes and numbers
  have zE := U.tidy.size
  have small1 := (placed_ooc X.cov.fits X.starts hj).small
  have zE1 := small1.1
  rw [mark_size] at zE
  have q3 := T3.size
  rw [mark_size] at q3
  have q2 := T2.size; have q1 := T1.size; have q0 := T0.size
  have zt : t.1.targetOffs.size = s.targetOffs.size + 1 := by rw [ht]; exact alloc_size s
  have zr : r.1.targetOffs.size = s.targetOffs.size + 2 := by rw [hr, alloc_size, zt]
  have skS : s.targets.skip = 0 := (w.good ⟨by omega, by
    have g := ((((((Wt.cb.trans Wr.cb).trans (W0 0).cb).trans (W1 0).cb).trans (W2 0).cb)))
    have g3 := (W3 0).cb; rw [markTargetHere_cb] at g3
    have gE := U.walk.cb; rw [markTargetHere_cb] at gE
    exact Nat.lt_of_le_of_lt ((g.trans g3).trans gE).le small1.2⟩ (placed_ooc X.cov.fits X.starts hj).good).skip
  have n1 : t.2.toNat = s.targetOffs.size := by rw [ht, (allocTarget_facts s).2.2.1, skS, alloc_id (by omega)]
  have n2 : r.2.toNat = s.targetOffs.size + 1 := by
    rw [hr, (allocTarget_facts t.1).2.2.1, show t.1.targets.skip = 0 by rw [ht, (allocTarget_facts s).2.1]; exact skS, alloc_id (by omega), zt]
  -- what follows each state
  have hB := (placed_ooc X.cov.fits X.starts hj).good
  have sorted : fixedIds ir (drvInp plan) ≤ s.targetOffs.size := Nat.le_trans (by have := hB.base; exact this) w.size
  have U3 : Upto ir plan j [r.2.toNat] x3 := by
    haveI : ∀ u, Binds [r.2.toNat] x3 u r.2 := fun _ => ⟨fun _ _ => .inl List.mem_cons_self⟩
    haveI : Dyn (fixedIds ir (drvInp plan)) x3 x3 r.2 := ⟨fun _ _ => ⟨by omega, by omega⟩⟩
    exact (U.mono fun _ h => absurd h List.not_mem_nil).back inferInstance inferInstance inferInstance
  have L3 := steps_ladder (L := [r.2.toNat]) (B := fixedIds ir (drvInp plan)) (x2.markTargetHere t.2) (f true) (ct - 1)
  rw [← hx3] at L3
  have U2 : Upto ir plan j [r.2.toNat] (x2.markTargetHere t.2) := U3.back L3.1 L3.2.1 L3.2.2
  have U2' : Upto ir plan j [r.2.toNat, t.2.toNat] x2 := by
    haveI : ∀ u, Binds [r.2.toNat, t.2.toNat] x2 u t.2 := fun _ => ⟨fun _ _ => .inl (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    haveI : Dyn (fixedIds ir (drvInp plan)) x2 x2 t.2 := ⟨fun _ _ => ⟨by omega, by omega⟩⟩
    exact (U2.mono fun _ h => List.mem_cons.mpr (.inl (List.mem_singleton.mp h))).back inferInstance inferInstance inferInstance
  have U1 : Upto ir plan j [r.2.toNat, t.2.toNat] x1 := U2'.back (by rw [hx2]; infer_instance) T2 (W2 _)
  have L1 := steps_ladder (L := [r.2.toNat, t.2.toNat]) (B := fixedIds ir (drvInp plan)) x0 (f false) (ca - 1)
  rw [← hx1] at L1
  have U0 : Upto ir plan j [r.2.toNat, t.2.toNat] x0 := U1.back L1.1 L1.2.1 L1.2.2
  have wx0 := (w.trans Wt).trans (Wr.trans (W0 _))
  have wx1 := wx0.trans (W1 _)
  have wx2 := wx1.trans (W2 _)
  have wx2' : Walk (fixedIds ir (drvInp plan)) (copyS0 ir plan j) (x2.markTargetHere t.2) := by
    haveI := wx2
    haveI : Dyn (fixedIds ir (drvInp plan)) (copyS0 ir plan j) x2 t.2 := ⟨fun _ _ => ⟨by omega, by omega⟩⟩
    infer_instance
  have wx3 := wx2'.trans (W3 _)
  have G0 := site_of X hj wx0 U0
  have G1 := site_of X hj wx1 U1
  have G2 := site_of X hj wx2 U2'
  have G3 := site_of X hj wx3 U3
  have Gs : CodeBufFixupsWf s.cb := (w.good ((Wt.trans (Wr.trans (W0 _))).small G0.small) hB).wf
  -- the labels
  have stubT : ¬ StubId (x2.markTargetHere t.2) t.2.toNat := by
    have hu : Good (fixedIds ir (drvInp plan)) s := w.good ((Wt.trans (Wr.trans (W0 _))).small G0.small) hB
    have : Tidy s.allocTarget.1 (x2.markTargetHere t.2) := by
      rw [← ht]
      haveI : Tidy t.1 x2 := (by rw [hr]; infer_instance : Tidy t.1 r.1).trans (T0.trans (T1.trans T2))
      infer_instance
    have := (fresh_stub hu this (by rw [mark_size]; omega)).2
    rwa [← ht] at this
  have stubR : ¬ StubId (x3.markTargetHere r.2) r.2.toNat := by
    have hu : Good (fixedIds ir (drvInp plan)) t.1 := (w.trans Wt).good ((Wr.trans (W0 _)).small G0.small) hB
    have : Tidy t.1.allocTarget.1 (x3.markTargetHere r.2) := by
      rw [← hr]
      haveI : Tidy r.1 x2 := T0.trans (T1.trans T2)
      haveI : Tidy r.1 x3 := (inferInstance : Tidy r.1 (x2.markTargetHere t.2)).trans T3
      infer_instance
    have := (fresh_stub hu this (by rw [mark_size]; omega)).2
    rwa [← hr] at this
  have landT := U2.label X.cov.fits hj (by omega) (by omega) (by rw [List.mem_singleton]; omega) G2.good.skip G2.good.wf stubT
  have landR := U.label X.cov.fits hj (by omega) (by omega) List.not_mem_nil G3.good.skip G3.good.wf stubR
  have idT := id_at X hj (id := t.2) (by omega) (by omega)
  have idR := id_at X hj (id := r.2) (by omega) (by omega)
  have eE : offAt ir plan (x3.markTargetHere r.2) = offAt ir plan x3 := by unfold offAt; rw [markTargetHere_cb]
  rw [eE]
  -- the comparison
  have e0 : x0.cb = emitJccFixup (cmp s.cb) cc t.2 := by rw [hx0, X64LayoutProofs.withCb_cb, hr, X64DriverWalk.allocTarget_cb, ht, X64DriverWalk.allocTarget_cb]
  have ext0 := G0.ext
  rw [e0] at ext0
  obtain ⟨k0, m0, p1, p2⟩ := split_host (a := arch) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
    hc (wf_compiled X.cov.fits) X.cov.fits.bytes Gs idT ext0 C
  cases tkn with
  | true =>
    simp only [↓reduceIte] at p2 ⊢
    have p3 : Host arch a ir plan fast vmE (offAt ir plan (x2.markTargetHere t.2)) 0 st m0.1 := by
      have : offAt ir plan (x2.markTargetHere t.2) = offAt ir plan x2 := by unfold offAt; rw [markTargetHere_cb]
      rw [this, ← landT]; exact p2
    obtain ⟨k1, m1, q1, q2⟩ := ladder_run (f := f true) X hj (ct - 1) (by omega) wx2' (by rw [← hx3]; exact U3) (fun i hi => by
      rw [List.mem_singleton.mp hi, mark_size]; omega) hcu p3
    refine ⟨_, m1, p1.trans q1, q2.imp (fun ⟨i, a1, a2, a3⟩ => ⟨i, a1, by omega, a3⟩) fun ⟨a1, a2⟩ => ⟨by omega, by rw [hx3]; exact a2⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at p2 ⊢
    have p3 : Host arch a ir plan fast vmE (offAt ir plan x0) 0 st m0.1 := by unfold offAt; rw [e0]; exact p2
    obtain ⟨k1, m1, q1, q2⟩ := ladder_run (f := f false) X hj (ca - 1) (by omega) wx0 (by rw [← hx1]; exact U1) (fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · rw [List.mem_singleton.mp hi]; omega) hcu p3
    rcases q2 with ⟨i, a1, a2, a3⟩ | ⟨a1, a2⟩
    · exact ⟨_, m1, p1.trans q1, .inl ⟨i, a1, by omega, a3⟩⟩
    rw [← hx1] at a2
    have ext2 := G2.ext
    rw [hx2, X64LayoutProofs.withCb_cb] at ext2
    obtain ⟨m2, b1, b2⟩ := jump_host (a := arch) (offs := (compileX64CodeBuf ir plan).2) (tid := (mkFixedTargets ir.numSlots).pcTable)
      (wf_compiled X.cov.fits) X.cov.fits.bytes G1.good.wf idR ext2 a2
    exact ⟨_, m2, (p1.trans q1).trans b1, .inr ⟨by omega, by rw [← landR]; exact b2⟩⟩

end Sim

#trjitt_verify_axioms spent_moves
#trjitt_verify_axioms tick_run
#trjitt_verify_axioms ladder_run
#trjitt_verify_axioms forked_run

end Trjitt.Backend.X64Native
