import Trjitt.Backend.Arm64ColdImage
import Trjitt.Backend.Arm64ColdSys

/-!
# The stepper and compiled code of an ARM64 program

`InText` is the host in front of a word of the program's text. `Root` ties the stepper's frame to the invariant of compiled code, and
`Root.back` gives that invariant again once the guest is in its registers. `jumped_stands` is the way out to compiled code or to a halt,
`landed_text` the way in from an indirect call, `call_out` a call out of the text.
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64FaultPath (Caller entry_halt)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (TokAt regOf regOf_num)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}
  {O : ExitCode → VmState → ArmState × X64HostOracle.HostSide → Prop}

/-! ## Halts -/

theorem Setting.top (X : Setting ir plan H base fb) : fb.toNat + 192 < 2 ^ 64 := by
  have h := X.wf.stack_canon
  have := X.room
  unfold HostSpan.canonicalLa48 la48UserLimit at h
  omega

/-- A host whose stack pointer is still below the frame is not back in the C caller. -/
theorem below_not (X : Setting ir plan H base fb) {E : Memory} (C : Caller env.ctx sp ra fb E) {s : ArmState} (h : (r (.GPR 31#5) s).toNat ≤ fb.toNat) {code : ExitCode} {vm : VmState} :
    ¬ Observed env.ctx sp ra code vm s := fun o => by
  have := Setting.top X
  rw [o.sp, ← C.top, show (192#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl, add_toNat (by omega)] at h
  omega

theorem steps_pos (X : Setting ir plan H base fb) {E : Memory} (C : Caller env.ctx sp ra fb E) {k : Nat} {m t : ArmState × HostSide} (h : StepN (oracleMachine H) k m t)
    (hs : (r (.GPR 31#5) m.1).toNat ≤ fb.toNat) {code : ExitCode} {vm : VmState} (o : Observed env.ctx sp ra code vm t.1) : 1 ≤ k := by
  cases h with
  | zero => exact absurd o (below_not X C hs)
  | succ _ _ => omega

/-- **From an epilogue entry back to the C caller**, for any halt code. Memory away from the halt slots is kept. -/
theorem Setting.leave_ends (X : Setting ir plan H base fb) {code : ExitCode} {vm : VmState} {sps lr dep : BitVec 64} {E : Memory} {k : UInt32} (hp : Placed ir plan k (fun b => emitEpEntry (fid plan 14) b code))
    (C : Caller env.ctx sp ra fb E) (g : Ground env sps fb) {t : ArmState} (h : Leaving env sps fb lr dep base (image ir plan) vm E (Tf ir plan (fid plan k)) t) :
    Go t (fun u => Observed env.ctx sp ra code vm u ∧ Arm64FaultPath.EndKept env.ctx t.mem u) := by
  have F := X.cov.fits
  have g2 := g.le
  have g3 := g.hi
  obtain ⟨bC, E'⟩ := X.epilogue
  have hC : Caller env.ctx sp ra fb t.mem := Caller.congr C fun x a b => h.above x (by omega) (by omega) (.inr (by omega))
  obtain ⟨b, w, z, x⟩ := hp.word F
  have L : Arm64BranchHost.Link (fin ir plan).1 (fin ir plan).2 (fid plan 14) (fidWord ir plan k) 3 (fidWord ir plan 14) 25 := by
    have x' := x
    unfold emitEpEntry at x'
    refine relocOk_link (op := encodeB 0#26) (kind := fixupB26) (q := fidWord ir plan k + 2) X.cov.reloc x' rfl ?_ (by omega) (by omega) (by decide)
    simp only [emitArm64Word_size, z]; omega
  obtain ⟨n, u, run, hh, kept⟩ := Arm64FaultPath.entry_ends (vm := vm) E' ⟨h.rel.1, w, z, h.at'⟩ x L h.rel h.ctx h.base hC h.halt
  exact ⟨n, u, run, .of_haltRel hh, kept⟩

theorem Setting.leave (X : Setting ir plan H base fb) {code : ExitCode} {vm : VmState} {sps lr dep : BitVec 64} {E : Memory} {k : UInt32} (hp : Placed ir plan k (fun b => emitEpEntry (fid plan 14) b code))
    (C : Caller env.ctx sp ra fb E) (g : Ground env sps fb) {t : ArmState} (h : Leaving env sps fb lr dep base (image ir plan) vm E (Tf ir plan (fid plan k)) t) :
    Go t (Observed env.ctx sp ra code vm) :=
  (Setting.leave_ends X hp C g h).mono fun _ h => h.1

/-- **`exit` in the outermost activation, run by the stepper**: back in the C caller with the guest's memory as it was. -/
theorem Setting.text_exit (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) {vm : VmState} {sps lr dep : BitVec 64} {E : Memory} {HL : HostLayout} {m : GuestMem} {md rf rd : BitVec 64}
    (C : Caller env.ctx sp ra fb E) (g : Ground env sps fb) {t : ArmState}
    (h : Cold ir.version env sps fb lr dep E base (image ir plan) HL m (regOf vm) vm.pc md rf vm.cu.toBitVec rd (Tf ir plan (lid (coreN ir plan) 20)) t) :
    Go t (fun u => Observed env.ctx sp ra .ok vm u ∧ Arm64FaultPath.EndKept env.ctx t.mem u) := by
  refine Go.trans (midhalt_ok (Setting.mid X hcr) g h) fun u ⟨hu, hm⟩ => (Setting.leave_ends X X.cov.fits.epilogue.1 C g (k := 0) hu).mono fun v ⟨ho, kept⟩ => ⟨ho, fun a n ha hr => ?_⟩
  have hc := g.lines.ctx
  have e : (env.ctx + BitVec.ofNat 64 192).toNat = env.ctx.toNat + 192 := add_toNat (by omega)
  rw [kept a n ha hr, hm]
  exact Arm64Walk.read_apart ha (by omega) (by omega)

/-! ## The stepper's frame and the invariant of compiled code -/

/-- **What the stepper's frame rests on**: the invariant of compiled code held when the host came in, with the native stack `E`. -/
structure Root (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (HL : HostLayout) (frames : Array CallFrame) (sps lr dep : BitVec 64) (E : Memory) : Prop where
  inv    : ∃ (arena : NativeArena) (o : Nat → Bool) (st0 : PackedIrState) (v : ArmState),
    MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st0 v ∧ FramesOk ir plan o frames ∧ st0.vm.frames = frames ∧
    v.mem = E ∧ r (.GPR 31#5) v = sps ∧ r (.GPR 30#5) v = lr ∧ r (.GPR xCallDepth) v = dep ∧ arena.stackPtr = HL.flatPtr .stack
  caller : Caller env.ctx sp ra fb E

section
variable {HL : HostLayout} {frames : Array CallFrame} {sps lr dep : BitVec 64} {E : Memory} {st : PackedIrState}

theorem Root.ground (Rt : Root ir plan env base sp ra fb HL frames sps lr dep E) (X : Setting ir plan H base fb) : Ground env sps fb := by
  obtain ⟨arena, o, st0, v, I, -, -, -, rfl, -, -, -⟩ := Rt.inv
  have h1 := I.stackRoom
  have h2 := I.spAligned
  exact ⟨X.wf, by simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using h2, by omega, h1.2, X.room⟩

theorem Root.depth (Rt : Root ir plan env base sp ra fb HL frames sps lr dep E) (hic : plan.hasInternalCalls = true) : dep = BitVec.ofNat 64 frames.size := by
  obtain ⟨arena, o, st0, v, I, -, rfl, -, -, -, rfl, -⟩ := Rt.inv
  exact I.inv.depth hic

theorem Root.layout (Rt : Root ir plan env base sp ra fb HL frames sps lr dep E) {HL' : HostLayout} (h : HL'.flatPtr = HL.flatPtr) : Root ir plan env base sp ra fb HL' frames sps lr dep E := by
  obtain ⟨arena, o, st0, v, I, F, a, b, c, d, e, f⟩ := Rt.inv
  exact ⟨⟨arena, o, st0, v, I, F, a, b, c, d, e, by rw [h]; exact f⟩, Rt.caller⟩

/-- **The invariant of compiled code**, once the guest is back in its registers. -/
theorem Root.back (Rt : Root ir plan env base sp ra fb HL st.vm.frames sps lr dep E) {G : Regs} {u : ArmState} {j : Nat} {cu : BitVec 64} (on : On base (image ir plan) j ⟨G, noF, u.mem⟩ u)
    (o : Outside ir.version env sps fb lr dep E HL st.vm.mem (regOf st.vm) cu G u) (top : G 20#5 = topOf HL (fixedFrame4K plan.version plan.cfg) (regOf st.vm 10)) :
    ∃ arena o', MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o') st u ∧ FramesOk ir plan o' st.vm.frames ∧ arena.stackPtr = HL.flatPtr .stack := by
  obtain ⟨arena, o', st0, v, I, F, ef, rfl, rfl, rfl, rfl, es⟩ := Rt.inv
  refine ⟨arenaOf arena HL st.vm.mem, o', memInv_rehost (st' := st) I o.held.host es.symm ef.symm (fun x h1 h2 h3 => o.held.above x h1 h2 h3) ?_ ?_, F, rfl⟩
  · intro rn hrn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
    rcases hrn with rfl | rfl | rfl | rfl | rfl
    · exact (on.gpr _).trans (o.ctx.trans (I.inv.ctx.1.trans I.site.ctx).symm)
    · exact (on.gpr _).trans o.dep
    · exact (on.gpr _).trans (o.fb.trans I.inv.fp.symm)
    · exact (on.gpr _).trans o.lr
    · exact (on.gpr _).trans o.sp
  · exact (on.gpr _).trans top

theorem Outside.boundary {G : Regs} {u : ArmState} {j n : Nat} {cu : BitVec 64} (o : Outside ir.version env sps fb lr dep E HL st.vm.mem (regOf st.vm) cu G u)
    (on : On base (image ir plan) j ⟨G, noF, u.mem⟩ u) (hc : cu = st.vm.cu.toBitVec - BitVec.ofNat 64 n) : Boundary u st n :=
  ⟨on.err, (on.gpr _).trans (o.cu.trans hc), fun k => (on.gpr _).trans ((o.regs k.val k.isLt).trans (congrArg UInt64.toBitVec (regOf_num st.vm k.isLt).symm))⟩

theorem Root.callerAt (Rt : Root ir plan env base sp ra fb HL frames sps lr dep E) (X : Setting ir plan H base fb) {m : GuestMem} {R : Nat → UInt64} {HL' : HostLayout} {u : ArmState}
    (Hd : Held ir.version env sps fb lr HL' m R E u) : Caller env.ctx sp ra fb u.mem := by
  have g := Rt.ground X
  have := g.le
  have := g.hi
  exact Caller.congr Rt.caller fun x a b => Hd.above x (by omega) (by omega) (.inr (by omega))

end

/-! ## In the text -/

/-- **The host in front of the word of slot `st.vm.pc`** of the program's text, in the middle of a block. -/
structure InText (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (st : PackedIrState) (s : ArmState) : Prop where
  at'    : ∃ HL sps lr dep E rf rd q, Root ir plan env base sp ra fb HL st.vm.frames sps lr dep E ∧
    AtWordLabel ir.version env sps fb lr dep E base (image ir plan) HL st.vm.mem (regOf st.vm) st.vm.pc 2#64 rf st.vm.cu.toBitVec rd q (Tf ir plan (lid (coreN ir plan) 25)) s ∧
    TokAt (image ir plan) q (textTok ir st.vm.pc)
  callx  : CallxLive ir plan
  size   : 11 ≤ st.vm.regs.size
  inside : st.vm.pc < ir.numSlots
  middle : ir.isLeader st.vm.pc = false ∧ st.coldMidBlock = true

theorem calls_of (C : Covered ir plan) (hcr : CallxLive ir plan) : plan.hasInternalCalls = true := by
  obtain ⟨cfgS, F, rfl⟩ := C.plan_eq
  obtain ⟨pc, hpc, r, h⟩ := F.callReg_iff.mp hcr.1
  exact F.internalCalls_iff.mpr ⟨pc, hpc, .inr ⟨r, h⟩⟩

section
variable {HL : HostLayout} {sps lr dep : BitVec 64} {E : Memory} {rf rd : BitVec 64}

/-- The pieces of the stepper in the image. -/
theorem Setting.parts (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) :
    LAt base (image ir plan) (Tf ir plan) (coreN ir plan) (fidWord ir plan 25) (startL (lid (coreN ir plan)) (drvPar ir plan)) ∧
    Tf ir plan (lid (coreN ir plan) 0) = fidWord ir plan 25 + len (startL (lid (coreN ir plan)) (drvPar ir plan)) ∧
    CoreAt base (image ir plan) (Tf ir plan) (coreN ir plan) (drvPar ir plan) ∧ HaltAt base (image ir plan) (Tf ir plan) (coreN ir plan) (drvPar ir plan) := by
  obtain ⟨a, b, c, d, -⟩ := core_parts (Fits.stepper X.cov.fits X.cov.reloc (stepper_of hcr.1) base).1
  exact ⟨a, b, c, d⟩

/-- At a block's label with the invariant in place. -/
theorem atBlock_of (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) {st : PackedIrState} {u : ArmState} (hpc : st.vm.pc < ir.numSlots) (hl : ir.isLeader st.vm.pc = true) {j : Nat}
    (he : (entOf ir plan st.vm.pc).toNat = 4 * j) (hat : AtWord base (image ir plan) j u) (hb : Boundary u st 0) {arena : NativeArena} {o : Nat → Bool}
    (I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st u) (F : FramesOk ir plan o st.vm.frames)
    (C : Caller env.ctx sp ra fb u.mem) (hz : 11 ≤ st.vm.regs.size) (hcold : st.coldMidBlock = false) : ∃ i, AtBlock ir plan env base sp ra fb i st u := by
  obtain ⟨i, hi, hst, hw, -⟩ := Setting.leader X hcr hpc hl
  have ej : j = blockWord ir plan i := by omega
  subst ej
  exact ⟨i, hi, hst.symm, hb, hat, ⟨arena, o, I, F⟩, C, hz, hcold⟩

/-- **Where a jump of the stepper leaves the host.** -/
theorem jumped_stands (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcr : CallxLive ir plan) (TT : TableText ir plan) {st : PackedIrState} (Rt : Root ir plan env base sp ra fb HL st.vm.frames sps lr dep E)
    (hz : 11 ≤ st.vm.regs.size) (hcold : st.coldMidBlock = !ir.isLeader st.vm.pc) (hle : st.vm.pc ≤ ir.numSlots) {u : ArmState} (g : HostSide)
    (h : Jumped ir.version env sps fb lr dep E base (image ir plan) (Tf ir plan) (coreN ir plan) (drvPar ir plan) (theMc ir plan) (entOf ir plan) HL st.vm.mem (regOf st.vm) st.vm.pc rf st.vm.cu rd u) :
    Stands O ir plan H base sp ra fb (InText ir plan env base sp ra fb) st (u, g) := by
  have g0 := Rt.ground X
  cases h with
  | word hlt he h =>
    have hlt : st.vm.pc < ir.numSlots := hlt
    cases hl : ir.isLeader st.vm.pc with
    | true =>
      obtain ⟨i, _, _, _, hm⟩ := Setting.leader X hcr hlt hl
      rw [hm] at he; cases he
    | false =>
      exact .inl ⟨⟨HL, sps, lr, dep, E, rf, rd, _, Rt, h, (Setting.word X hcr TT hlt hl).2⟩, hcr, hz, hlt, hl, by rw [hcold, hl]; rfl⟩
  | hot G j hlt hm he on o top =>
    have hlt : st.vm.pc < ir.numSlots := hlt
    cases hl : ir.isLeader st.vm.pc with
    | false => rw [(Setting.word X hcr TT hlt hl).1] at hm; cases hm
    | true =>
      have hv := vers X
      obtain ⟨arena, o', I, F, -⟩ := Rt.back on o (by rw [top]; show topOf HL (fixedFrame4K ir.version plan.cfg) _ = _; rw [hv.1])
      exact .inr (.inl (atBlock_of X hcr hlt hl he on.at' (o.boundary on (BitVec.sub_zero _).symm) I F (Rt.callerAt X o.held) hz (by rw [hcold, hl]; rfl)))
  | past G hge hv on o =>
    have hpc : st.vm.pc = ir.numSlots := Nat.le_antisymm hle hge
    obtain ⟨code, vm, hs, k, t, hk, hh⟩ := overrun_at (sys := sys) X hpc (o.boundary on (BitVec.sub_zero _).symm) on.at' ((on.gpr _).trans o.ctx) ((on.gpr _).trans o.fb) (Rt.callerAt X o.held)
    have run := stepN_oracle H g hk
    exact .inr (.inr ⟨code, vm, .now (.now hs), k, (t, g), steps_pos X Rt.caller run (by show (r (.GPR 31#5) u).toNat ≤ _; rw [on.gpr, show Sy.G _ 31#5 = _ from o.sp]; exact g0.le) (.of_haltRel hh), run, hO.failed (past_not_ok (Nat.le_of_eq hpc.symm) hs) (.of_haltRel hh)⟩)
  | ooc hge hv h =>
    obtain ⟨-, -, -, halts⟩ := Setting.parts X hcr
    obtain ⟨k, t, hk, ho⟩ := Go.trans (halt_run halts g0 (code := .outOfCompute) (vm := st.vm) (.inl ⟨rfl, rfl⟩) (fun _ => by decide) (paid_other (by decide)).symm h) fun u hu => Setting.leave X X.cov.fits.epilogue.2.1 Rt.caller g0 (k := 1) hu
    have run := stepN_oracle H g hk
    obtain ⟨G, on, L, -⟩ := h
    refine .inr (.inr ⟨.outOfCompute, st.vm, .now (.now (stepPackedIr_cu_le_zero ir sys st hv)), k, (t, g), steps_pos X Rt.caller run ?_ ho, run, hO.failed (by decide) ho⟩)
    show (r (.GPR 31#5) u).toNat ≤ _
    have := g0.le
    rw [on.gpr, show Sy.G _ 31#5 = _ from L.sp, g0.lines.sp16]; omega

/-- **From the jump label on.** -/
theorem go_on (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcr : CallxLive ir plan) (TT : TableText ir plan) {st : PackedIrState} (Rt : Root ir plan env base sp ra fb HL st.vm.frames sps lr dep E)
    (hz : 11 ≤ st.vm.regs.size) (hcold : st.coldMidBlock = !ir.isLeader st.vm.pc) (hle : st.vm.pc ≤ ir.numSlots) {s : ArmState} (g : HostSide)
    (h : Cold ir.version env sps fb lr dep E base (image ir plan) HL st.vm.mem (regOf st.vm) st.vm.pc 2#64 rf st.vm.cu.toBitVec rd (Tf ir plan (lid (coreN ir plan) 15)) s) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Stands O ir plan H base sp ra fb (InText ir plan env base sp ra fb) st (t, g) := by
  have hs := TT.small
  obtain ⟨k, t, run, j⟩ := jump_run (H := H) (g := g) (Setting.mid X hcr) (Rt.ground X) (Setting.look X hcr) (by show ir.numSlots < _; omega) (by omega) (fun q hq hm => by
    cases hl : ir.isLeader q with
    | false => rw [(Setting.word X hcr TT hq hl).1] at hm; cases hm
    | true => obtain ⟨i, _, _, h, _⟩ := Setting.leader X hcr hq hl; exact ⟨_, h⟩) h
  exact ⟨k, t, run, jumped_stands X hO hcr TT Rt hz hcold hle g j⟩

/-! ## The way in -/

/-- **From the landing of an indirect call to the slot's word.** -/
theorem landed_text (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) (TT : TableText ir plan) {st : PackedIrState} {s : ArmState} (h : Landed ir plan env base sp ra fb st s) (g : HostSide) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ InText ir plan env base sp ra fb st t := by
  obtain ⟨arena, o, I, F⟩ := h.inv
  obtain ⟨em, tok⟩ := Setting.word X hcr TT h.inside h.middle.1
  obtain ⟨hpc, w17, w16⟩ := h.lands.2 em
  obtain ⟨HL, hp, hm⟩ := I.mapped
  have Rt : Root ir plan env base sp ra fb HL st.vm.frames (r (.GPR 31#5) s) (r (.GPR 30#5) s) (r (.GPR xCallDepth) s) s.mem :=
    ⟨⟨arena, o, st, s, I, F, rfl, rfl, rfl, rfl, rfl, (hp .stack).symm⟩, h.caller⟩
  have g0 := Rt.ground X
  obtain ⟨c1, c2⟩ := lat_append.mp (Setting.midEntry X hcr)
  obtain ⟨start, e0, -, -⟩ := Setting.parts X hcr
  have hsz := X.cov.fits.code
  obtain ⟨-, sw, -, -⟩ := Fits.stepper X.cov.fits X.cov.reloc (stepper_of hcr.1) base
  have hw : (thePool ir plan).words.size < 2 ^ 32 := by
    have := sw.1; rw [show (image ir plan).size = (fin ir plan).1.bytes.size from applyArm64Fixups_size _ _] at this; omega
  have go : Go s (fun t => InText ir plan env base sp ra fb st t) := by
    refine Go.trans ((On.start h.rel.1 ⟨h.code, hpc⟩).run _ c1 ⟨trivial, trivial, trivial, trivial, trivial⟩) fun u hu => Go.trans (hu.b c2.1) fun u1 hu1 => ?_
    have m1 : u1.mem = s.mem := hu1.mem
    have hm1 : HostMem ir.version env HL st.vm.mem fb.toNat u1 := hm.congr X.wf m1
    have hs : Same [13#5, 14#5, 15#5, 17#5] (here s).G hu.sy.G := by same
    have f13 : hu.sy.G 13#5 = r (.GPR 16#5) s := rfl
    have f14 : hu.sy.G 14#5 = r (.GPR 17#5) s := rfl
    have f15 : hu.sy.G 15#5 = 2#64 := by show BitVec.partInstall _ _ _ _ = _; decide
    have f17 : hu.sy.G 17#5 = 0#64 := by show BitVec.partInstall _ _ _ _ = _; decide
    have hu1 : On base (image ir plan) (Tf ir plan (fid plan 25)) ⟨hu.sy.G, noF, u1.mem⟩ u1 := hu1.weak (fun _ => rfl) hu1.mem.symm (fun _ _ h => (by cases h))
    revert hu1 hs f13 f14 f15 f17
    generalize hu.sy.G = G1
    intro hs f13 f14 f15 f17 hu1
    have old : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 17#5] : List (BitVec 5)) → G1 rn = r (.GPR rn) s := hs
    have key : ∀ i : Fin 11, sbpfGpr i.val ∉ ([13#5, 14#5, 15#5, 17#5] : List (BitVec 5)) := by decide
    have hoff : r (.GPR 16#5) s = BitVec.ofNat 64 (8 * (entOf ir plan st.vm.pc &&& 0x7FFFFFFF#32).toNat) := by
      have e : ∀ x : BitVec 32, (x.setWidth 64) <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := fun x => by
        apply BitVec.eq_of_toNat_eq
        have := x.isLt
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      exact w16.trans (e _)
    refine (start_run (HL := HL) (R := regOf st.vm) (off := 8 * (entOf ir plan st.vm.pc &&& 0x7FFFFFFF#32).toNat) (md := 2#64) (rf := 0#64) (cu := st.vm.cu.toBitVec) start e0 g0
      (by show (thePool ir plan).words.size < _; omega) hu1 ((old _ (by decide)).trans (I.inv.ctx.1.trans I.site.ctx)) (old _ (by decide)) (old _ (by decide))
      (fun i hi => (old _ (key ⟨i, hi⟩)).trans ((h.rel.2.2 ⟨i, hi⟩).trans (congrArg UInt64.toBitVec (regOf_num st.vm hi)))) hm1 (f13.trans hoff) (f14.trans w17) f15 f17
      ((old _ (by decide)).trans (h.rel.2.1.trans (BitVec.sub_zero _))) ((old _ (by decide)).trans I.inv.fp) (old _ (by decide))).mono fun t ht => ?_
    rw [ite_eq_left rfl, m1] at ht
    obtain ⟨rd, ht⟩ := ht
    exact ⟨⟨HL, _, _, _, _, _, rd, _, Rt, ht, tok⟩, hcr, h.size, h.inside, h.middle⟩
  obtain ⟨k, t, run, q⟩ := go
  exact ⟨k, t, stepN_oracle H g run, q⟩

end

#trjitt_verify_axioms Root.back
#trjitt_verify_axioms Setting.text_exit
#trjitt_verify_axioms go_on
#trjitt_verify_axioms landed_text

end Trjitt.Backend.Arm64Cold
