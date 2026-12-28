import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64GuardedSlots
import Trjitt.Backend.X64ColdRepair
import Trjitt.Backend.X64FrameKept

/-!
# What the vector registers hold between slots

The vector plan keeps window pointers in `xmm7..xmm12` and copies of eight-byte frame slots in `xmm13..xmm15`. A `Cert` names such
a register and what it holds. `Cert.Holds` is its meaning in a joint state: a window register is zero or the host pointer of the
window, a frame register is the guest's slot. `Cert.Holds.step`: a certificate survives an operation it is `keptBy`.
`Passes` is the rule by which certificates go from one slot to the next, and `mirror_host` simulates the two slots the plan emits
with a vector register: the frame store that makes a copy, and the frame load that reads one.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimWinGuard
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach Trjitt.Backend.X64FrameKept
open Trjitt.Backend.X64Xmm (keptOp)
open Trjitt.Backend.FrameGuest (stackBase frameFits load_stack store_stack)
open Trjitt.Backend.Arm64SliceSim (cu_pos_of_funded cu_pred_toInt stepPackedIr_hot wrote)
open Trjitt.Backend.X64StoreFault (Is Keep)

/-! ## Certificates -/

namespace Cert
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

/-- **The meaning of a certificate**, under the layout `HL` of guest memory. -/
def Holds (cfg : AgaveConfig) (HL : HostLayout) (st : PackedIrState) (s : State) : Cert → Prop
  | .win x base mo span wr => (7 ≤ x.toNat ∧ x.toNat < 16) ∧ (xmmLo s (xreg x) = 0 ∨
      ((st.vm.getReg base + sextInt64 mo.toInt).toNat + span.toNat ≤ 2 ^ 64 ∧
        WinPtr HL st.vm.mem (st.vm.getReg base + sextInt64 mo.toInt).toNat span.toNat wr (xmmLo s (xreg x))))
  | .slot x off => (7 ≤ x.toNat ∧ x.toNat < 16) ∧
      ∃ v, st.vm.mem.loadWithCfg cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) = some v ∧ xmmLo s (xreg x) = v.toBitVec

end Cert

/-- What an operation leaves alone: the regions, the registers it does not write, and the frame slots it is known to keep. -/
def Leaves1 (cfg : AgaveConfig) (op : IrOpView) (st st' : PackedIrState) : Prop :=
  Spares op st st' ∧ ∀ off, keptOp off op = true → FrameSlotKept cfg off st.vm st'.vm

theorem Cert.Holds.range {cfg : AgaveConfig} {HL : HostLayout} {st : PackedIrState} {s : State} {c : Cert}
    (h : c.Holds cfg HL st s) : 7 ≤ c.reg.toNat ∧ c.reg.toNat < 16 := by cases c <;> exact h.1

/-- **A certificate outlives an operation it is kept by.** -/
theorem Cert.Holds.step {cfg : AgaveConfig} {HL : HostLayout} {st st' : PackedIrState} {s t : State} {c : Cert} {op : IrOpView}
    (h : c.Holds cfg HL st s) (hk : c.keptBy op = true) (hv : xmmLo t (xreg c.reg) = xmmLo s (xreg c.reg))
    (hl : Leaves1 cfg op st st') : c.Holds cfg HL st' t := by
  cases c with
  | win x base mo span wr =>
    have hb := hl.1.2 base (beq_iff_eq.mp hk)
    refine ⟨h.1, ?_⟩
    rw [show xmmLo t (xreg x) = _ from hv, hb]
    exact h.2.imp id fun h => ⟨h.1, h.2.layout hl.1.1⟩
  | slot x off =>
    obtain ⟨v, h1, h2⟩ := h.2
    obtain ⟨k1, k2⟩ := hl.2 off hk
    exact ⟨h.1, v, by rw [k1]; exact k2 v h1, (show xmmLo t (xreg x) = _ from hv).trans h2⟩

/-- A certificate survives widening of the host layout. -/
theorem Cert.Holds.wider {cfg : AgaveConfig} {HL HL' : HostLayout} {st : PackedIrState} {s : State} {c : Cert}
    (h : c.Holds cfg HL st s) (hw : HL.Wider HL') : c.Holds cfg HL' st s := by
  cases c with
  | win x base mo span wr => exact ⟨h.1, h.2.imp id fun hh => ⟨hh.1, hh.2.wider hw⟩⟩
  | slot x off => exact h

/-- A host step that moves neither the guest nor the register. -/
theorem Cert.Holds.same {cfg : AgaveConfig} {HL : HostLayout} {st : PackedIrState} {s t : State} {c : Cert}
    (h : c.Holds cfg HL st s) (hv : xmmLo t (xreg c.reg) = xmmLo s (xreg c.reg)) : c.Holds cfg HL st t := by
  cases c with
  | win x base mo span wr => exact ⟨h.1, by rw [show xmmLo t (xreg x) = _ from hv]; exact h.2⟩
  | slot x off => exact ⟨h.1, h.2.imp fun v hh => ⟨hh.1, (show xmmLo t (xreg x) = _ from hv).trans hh.2⟩⟩

/-- A hot step keeps the frame slots its operation is known to keep. -/
theorem frame_kept {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat} (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') {off : Int16}
    (hk : keptOp off (ir.getSlot st.vm.pc) = true) : FrameSlotKept ir.cfg off st.vm st'.vm := by
  have k := keptOp_step ir sys off _ { st with coldMidBlock := false } rfl hk
  unfold Took at h
  rw [stepPackedIr_hot hcu hpc hcold rfl] at h
  rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> rw [h] at k <;> exact k.1

/-! ## From one slot to the next -/

/-- **How certificates `cs` in front of slot `pc` become `cs'` behind it**: kept by the operation, or made by it. -/
def Passes (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) (cs cs' : List Cert) : Prop :=
  ∀ c ∈ cs', (c ∈ cs ∧ c.keptBy op = true ∧ ∀ d, madeAt xmm pc op = some d → c.reg ≠ d.reg) ∨ madeAt xmm pc op = some c

/-- Every certificate of the list holds. -/
abbrev AllHold (cfg : AgaveConfig) (HL : HostLayout) (cs : List Cert) (st : PackedIrState) (s : State) : Prop :=
  ∀ c ∈ cs, c.Holds cfg HL st s

theorem AllHold.wider {cfg : AgaveConfig} {HL HL' : HostLayout} {cs : List Cert} {st : PackedIrState} {s : State}
    (h : AllHold cfg HL cs st s) (hw : HL.Wider HL') : AllHold cfg HL' cs st s :=
  fun c hc => (h c hc).wider hw

/-- Over a slot that makes none and leaves the vector registers alone. -/
theorem Passes.over {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} {cs cs' : List Cert} (h : Passes xmm pc op cs cs')
    (hm : madeAt xmm pc op = none) {cfg : AgaveConfig} {HL : HostLayout} {st st' : PackedIrState} {s t : State}
    (hc : AllHold cfg HL cs st s) (hv : ∀ c ∈ cs, xmmLo t (xreg c.reg) = xmmLo s (xreg c.reg)) (hl : Leaves1 cfg op st st') :
    AllHold cfg HL cs' st' t := fun c hx => by
  rcases h c hx with ⟨h1, h2, -⟩ | h1
  · exact (hc c h1).step h2 (hv c h1) hl
  · rw [hm] at h1; cases h1

/-! ## The slots that use a vector register -/

/-- A frame slot the vector plan emits with a register: the store that copies its value, or the load that reads a copy which is
    among the certificates `cs`. -/
inductive MirrorOp (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (cs : List Cert) (pc : Nat) : IrOpView → Prop
  | store (d : Fin 10) (off : Int16) (hf : fast = true) (hfit : frameFits F .b8 off = true)
      (hx : 7 ≤ (X64Xmm.hint xmm pc).frame.toNat ∧ (X64Xmm.hint xmm pc).frame.toNat < 16) :
      MirrorOp fast F xmm cs pc (.fastFrameStoreReg .b8 d.val.toUInt8 off)
  | load (d : Fin 10) (off : Int16) (hf : fast = true) (hfit : frameFits F .b8 off = true) (hx : (X64Xmm.hint xmm pc).frame ≠ 0)
      (hc : .slot (X64Xmm.hint xmm pc).frame off ∈ cs) : MirrorOp fast F xmm cs pc (.fastFrameLoad .b8 d.val.toUInt8 off)

/-- What the slice loop emits for it. -/
def mirrorOut (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) (s : EmitState) : EmitState :=
  s.withCb fun b => match op with
    | .fastFrameStoreReg _ r off =>
      emitMovqXmmFromGpr (emitX64FastFrameStoreReg b .b8 r (x64FrameDisp s.targets.frameBias off)) (X64Xmm.hint xmm pc).frame (hostRegOf r)
    | .fastFrameLoad _ d _ => emitMovqGprFromXmm b (hostRegOf d) (X64Xmm.hint xmm pc).frame
    | _ => b

section Mirror
variable {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {cs : List Cert} {pc : Nat} {op : IrOpView}

theorem MirrorOp.meta (h : MirrorOp fast F xmm cs pc op) : op.slotStride = 1 ∧ op.slotSpan = 1 ∧ op.maxCu = 1 ∧ Falls op := by
  cases h <;> exact ⟨rfl, rfl, rfl, trivial⟩

theorem sliceOp_mirror {ir : PackedIrProg} {env : SliceEnv} {cu : Nat} (s : EmitState) (hlt : pc < env.endPc)
    (hslow : env.forceSlowWin = false) (h : MirrorOp fast F env.xmm cs pc (ir.getSlot pc)) :
    sliceOp ir env pc cu s.toEmitTasks s.cb = mirrorOut env.xmm pc (ir.getSlot pc) s := by
  rcases s with ⟨tk, b⟩
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow]
  generalize ir.getSlot pc = op at h
  cases h with
  | store d off hf hfit hx =>
    have h0 : ((X64Xmm.hint env.xmm pc).frame == 0) = false := beq_eq_false_iff_ne.mpr fun e => by rw [e] at hx; exact absurd hx.1 (by decide)
    simp only [h0, Bool.false_eq_true, ↓reduceIte]; rfl
  | load d off hf hfit hx hc =>
    simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte]; rfl

instance walk_mirrorOut {B : Nat} {s0 : EmitState} (s : EmitState) [Walk B s0 s] : Walk B s0 (mirrorOut xmm pc op s) := by
  unfold mirrorOut; split <;> infer_instance

/-- To the guest it is an ordinary frame access. -/
theorem MirrorOp.plain {ir : PackedIrProg} (h : MirrorOp fast F xmm cs pc op) (gs : List WindowGuardPlan) : GuardedOp ir fast F #[] gs pc op := by
  cases h with
  | store d off hf hfit hx => exact .frameStoreReg .b8 _ off (by revert d; decide) hf hfit rfl
  | load d off hf hfit hx hc => exact .frameLoad .b8 d off hf hfit rfl

/-- A window stays held when its registers, its base register and the regions do. -/
theorem Holds.keep {HL : HostLayout} {w0 w1 : Bool} {g : WindowGuardPlan} {st st' : PackedIrState} {s t : State} (h : Holds HL w0 w1 g st s)
    (hr : t.cpu.gpr.get (winHostReg g.winSlot) = s.cpu.gpr.get (winHostReg g.winSlot))
    (hx : xmmLo t (mirror g.winSlot) = xmmLo s (mirror g.winSlot)) (hl : Spares op st st')
    (hb : op.defRegMask &&& IrOpView.regBit g.baseReg = 0) : Holds HL w0 w1 g st' t :=
  ⟨h.ptr.keep hr (hl.2 _ hb) hl.1, fun e => by rw [hr, hx]; exact h.home e⟩

variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler} {cb : CodeBuf} {offs : Array UInt32}
  {tid : UInt32} {L : X64Site} {top : Nat} {st : PackedIrState} {ms : X64Arch.MachineState}
  {ir : PackedIrProg} {n : Int} {HL : HostLayout}

/-- A mirror slot advances the guest, keeps the boundary and memory invariant and
    preserves `rdx` and `rcx`. For each vector register outside the copy destination
    the low 64 bits agree. Any produced copy satisfies its certificate. -/
theorem mirror_host {s : EmitState} (hop : MirrorOp fast F xmm cs st.vm.pc (ir.getSlot st.vm.pc))
    (hg : ir.cfg.enableStackFrameGaps = false) (hbias : s.targets.frameBias = L.bias)
    (hb : L.bias ≤ 3968) (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (hcold : st.coldMidBlock = false) (hpc : st.vm.pc < ir.numSlots) (hfund : 1 ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 1)) (hM : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hF : fast = true → FramePos F st)
    (hC : AllHold ir.cfg HL cs st ms.1) (hw : CodeBufFixupsWf s.cb) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (mirrorOut xmm st.vm.pc (ir.getSlot st.vm.pc) s).cb cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs s.cb.bytes.size) ms.1) :
    ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), stepPackedIr ir sys st = .cont st' ∧ StepN a.machine k ms mt ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - 1 ∧ X64Boundary mt.1 st' n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs
        (mirrorOut xmm st.vm.pc (ir.getSlot st.vm.pc) s).cb.bytes.size) mt.1 ∧
      MemInv ver ir.cfg a.profile.feat env HL L top st' mt.1 ∧
      (mt.1.cpu.gpr.get rdx = ms.1.cpu.gpr.get rdx ∧ mt.1.cpu.gpr.get rcx = ms.1.cpu.gpr.get rcx) ∧
      (∀ y, (∀ d, madeAt xmm st.vm.pc (ir.getSlot st.vm.pc) = some d → y ≠ xreg d.reg) → xmmLo mt.1 y = xmmLo ms.1 y) ∧
      ∀ d, madeAt xmm st.vm.pc (ir.getSlot st.vm.pc) = some d → d.Holds ir.cfg HL st' mt.1 := by
  have hcu : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
  have ho : (mirrorOut xmm st.vm.pc (ir.getSlot st.vm.pc) s).cb = _ := X64LayoutProofs.withCb_cb _ _
  generalize hopv : ir.getSlot st.vm.pc = op at hop ext ho ⊢
  rw [ho] at ext ⊢
  have nd : ∀ d : Fin 10, rdx ∉ [hostReg d] ∧ rcx ∉ [hostReg d] := by decide
  have ed : ∀ d : Fin 10, hostRegOf d.val.toUInt8 = hostReg d := by decide
  cases hop with
  | store d off hf hfit hx =>
    dsimp only at ext ⊢
    rw [hbias, ed] at ext ⊢
    generalize hc1 : emitX64FastFrameStoreReg s.cb .b8 d.val.toUInt8 (x64FrameDisp L.bias off) = c1 at ext ⊢
    generalize hxe : (X64Xmm.hint xmm st.vm.pc).frame = x at hx ext ⊢
    have g1 : X64DriverWalk.Grew s.cb c1 := by rw [← hc1]; infer_instance
    have g2 : X64DriverWalk.Grew c1 (emitMovqXmmFromGpr c1 x (hostReg d)) := inferInstance
    have hs := ext.bytes.1; have h32 := wf.sizeLt; have l2 := g2.le
    have w1 := (g1.ext (by omega) hw).2
    have y1 := (g2.ext (by omega) w1).1.trans ext
    have hd11 : (d.val.toUInt8 : Sbpf.Reg).toNat < 11 := (by decide : ∀ d : Fin 10, (d.val.toUInt8 : Sbpf.Reg).toNat < 11) d
    obtain ⟨st', m1, k1, q1, q2, q3, -, q4, q5, q6, q7, ⟨e1, e2, e3⟩⟩ := sim_fastFrameStoreReg (sys := sys) (n := n) hd11 hopv hg hfit hb (hF hf) hM hcu hpc
      hcold hrel hw wf hlen (by rw [hc1]; exact y1) hat
    rw [hc1] at q7
    obtain ⟨m2, r1, r2, r3, r4, r5, r6, -, -, -⟩ := X64ScratchRun.piece_run (Q := fun _ => True) e1 q6 w1 wf ext
      (emitMovqXmmFromGpr_bytes c1 x (hostReg d) hx.2) (by rcases c1 with ⟨_, _, _⟩; rfl) q7 (fun _ _ => rfl)
      (fun e o cf zf h hc => (X64StoreFault.K.movqXmmFromGpr h _ _ _ (hc _ rfl rfl) rfl).mono fun t ht => ⟨_, _, trivial, ht⟩)
    have hx2 : ∀ y, xmmLo m2.1 y = if y = xreg x then m1.1.cpu.gpr.get (hostReg d) else xmmLo m1.1 y := fun y => by
      unfold xmmLo
      rw [r6, xreg_of_lt hx.2]
      by_cases e : y = xreg x
      · rw [ite_eq_left e, e]; exact X64StoreFault.vecSetXmmLo_self _ _ _
      · rw [ite_eq_right e, X64StoreFault.vecSetXmmLo_ne _ e]
    have hx1 : ∀ y, xmmLo m1.1 y = xmmLo ms.1 y := fun y => by unfold xmmLo; rw [e3]
    have hm : madeAt xmm st.vm.pc (.fastFrameStoreReg .b8 d.val.toUInt8 off) = some (.slot x off) := by
      unfold madeAt
      dsimp only
      rw [hxe, ite_eq_right (by intro h0; rw [beq_iff_eq.mp h0] at hx; exact absurd hx.1 (by decide))]
    refine ⟨st', m2, _, q1, q5.trans r1, q2, q4, by rw [q3]; exact cu_pred_toInt (by omega), r3, r4, r2, ?_, fun y hy => ?_, fun c hc => ?_⟩
    · rw [r5]; exact ⟨e2 _ (by decide), e2 _ (by decide)⟩
    · rw [hx2, ite_eq_right (show y ≠ xreg x from hy _ hm), hx1]
    · rw [hm] at hc
      cases hc
      obtain ⟨o, ho', -, -⟩ := frame_access hM (hF hf) hb hfit
      have hg1 := FrameGuest.guest_frameStoreReg (sys := sys) hcu hpc hcold hopv hg (hF hf).writable ho'
      rw [q1] at hg1
      injection hg1 with hg1
      subst hg1
      refine ⟨⟨hx.1, hx.2⟩, st.vm.getReg d.val.toUInt8, ?_, ?_⟩
      · exact guestMem_loadWithCfg_storeWithCfg_b8_self ir.cfg st.vm.mem _ _ _ (store_stack hg (hF hf).writable ho')
      · rw [hx2, ite_eq_left rfl]
        have := boundaryReg q6 d
        exact this
  | load d off hf hfit hx hc =>
    dsimp only at ext ⊢
    rw [ed] at ext ⊢
    generalize hxe : (X64Xmm.hint xmm st.vm.pc).frame = x at hx hc ext ⊢
    obtain ⟨⟨-, hx16⟩, v, hv, hxv⟩ := hC _ hc
    obtain ⟨o, ho', -, -⟩ := frame_access hM (hF hf) hb hfit
    have hv' := load_stack (cfg := ir.cfg) (mw := .b8) hg ho'
    rw [hv] at hv'
    have hguest := FrameGuest.guest_frameLoad (sys := sys) hcu hpc hcold hopv hg ho'
    rw [← Option.some.inj hv'] at hguest
    have hp := hM.inv.proc
    have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
    rw [hat.1] at h0
    obtain ⟨hbs, hoff⟩ := lay_bytes offs tid hw wf (emitMovqGprFromXmm_bytes s.cb (hostReg d) x hx16) (by rcases s with ⟨_, ⟨_, _, _⟩⟩; rfl) ext
    obtain ⟨mt, hrun, hs⟩ := a.of_execSteps (X64StoreFault.K.movqGprFromXmm h0 _ _ _ (zellic_bytesAt_of_x64BytesAt_enc hat.2 hbs) rfl) ms.2
    have hval : (ms.1.cpu.vec.zmm (xmmOf (⟨x.toNat, hx16⟩ : Fin 16).val)).setWidth 64 = v.toBitVec := by
      rw [xreg_of_lt hx16]; exact hxv
    rw [hval] at hs
    have h10 : (wrote st d.val.toUInt8 v (st.vm.pc + 1)).vm.getReg 10 = st.vm.getReg 10 :=
      vmState_getReg_setReg_ne _ _ 10 v (fun h => fin10_ne10 d (by rw [← h]; rfl))
    have hd : (⟨d.val.toUInt8.toNat, fin10_lt10 d⟩ : Fin 10) = d := Fin.ext (fin10_toUInt8_toNat d)
    have hsim : X64SimRel (st.vm.setReg d.val.toUInt8 v) mt.1 :=
      x64SimRel_setReg hrel.1 (fin10_lt10 d) v hs.tf (by rw [hs.gpr, hd]; exact gprs_get_set_self _ _ _)
        (fun i hi => by rw [hs.gpr]; exact gprs_get_set_ne _ (hostReg_ne_of_ne (fun e => hi (by rw [fin10_toUInt8_toNat, e]))) _)
    refine ⟨_, mt, 1, hguest, hrun, rfl, rfl, cu_pred_toInt (by omega),
      boundary_wrote hrel hsim (by rw [hs.gpr]; exact gprs_get_set_ne _ (hostReg_ne_x64Cu d) _),
      ⟨by rw [hs.rip, hoff]; rfl, loadedX64_of_same_mem_pkru hat.2 hs.mem hs.pkru⟩, ?_, ?_, fun y _ => by unfold xmmLo; rw [hs.vec], fun c hc => ?_⟩
    · exact hM.sameMem hs.mem hs.pkru (by rw [hs.gpr]; exact gprs_get_set_ne _ (X64IsaLemmas.hostReg_ne_rsp d) _)
        (by rw [hs.gpr]; exact gprs_get_set_ne _ (X64IsaLemmas.hostReg_ne_rbp d) _) hs.ac (hs.df.trans hM.df) hs.shstk rfl rfl h10
    · rw [hs.gpr]
      exact ⟨gprs_get_set_ne _ (hostReg_ne_rdx d) _, gprs_get_set_ne _ (hostReg_ne_rcx d) _⟩
    · cases hc

end Mirror

#trjitt_verify_axioms Cert.Holds.step
#trjitt_verify_axioms Passes.over
#trjitt_verify_axioms sliceOp_mirror
#trjitt_verify_axioms mirror_host

end Trjitt.Backend.X64BlockRun
