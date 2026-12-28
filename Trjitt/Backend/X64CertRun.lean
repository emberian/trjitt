import Trjitt.Backend.X64Certs
import Trjitt.Backend.X64TrapSlots
import Trjitt.Backend.X64BlockCompiled
import Trjitt.Backend.X64ShortRun

/-!
# The body of a guarded slice, with certificates

`Body` is what the slice loop emits behind a slice's guards: operations, and the frame accesses the vector plan emits with a vector
register. `body_run`: the guest takes them all and the host is behind the last one, with the certificates the rule `Passes` gives, or the guest
halts at a load or a division on the way (`StopsIn`).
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
open Trjitt.Backend.FrameGuest (stackBase frameFits load_stack store_stack)
open Trjitt.Backend.Arm64SliceSim (cu_pos_of_funded cu_pred_toInt stepPackedIr_hot wrote)
open Trjitt.Backend.X64StoreFault (Is Keep)

/-- Between two operations behind the guards `gs`, with the certificates `cs`, at slot `pc` and image offset `off`, with `n` units outstanding and funded. -/
structure InGuard (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL : HostLayout) (L : X64Site)
    (top : Nat) (fast : Bool) (F : Nat) (w0 w1 : Bool) (gs : List WindowGuardPlan) (cs : List Cert) (img : ByteArray) (off : Nat) (d : Int) (c pc : Nat)
    (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  pc    : st.vm.pc = pc
  cold  : st.coldMidBlock = false
  valid : PackedIrStateValid st
  fund  : (c : Int) ≤ st.vm.cu.toInt
  rel   : X64Boundary s st d
  at_   : X64At feat env.code.base img off s
  mem   : MemInv ver cfg feat env HL L top st s
  frame : fast = true → FramePos F st
  wins  : ∀ g ∈ gs, Holds HL w0 w1 g st s
  certs : AllHold cfg HL cs st s

/-- The guest goes from slot to slot in front of `e`, up to `e`. -/
inductive Within (ir : PackedIrProg) (sys : SyscallHandler) (e : Nat) : PackedIrState → PackedIrState → Prop
  | stop {st : PackedIrState} (h : st.vm.pc = e) : Within ir sys e st st
  | step {c : Nat} {st st' st'' : PackedIrState} (h : st.vm.pc < e) (t : Took ir sys c st st') (r : Within ir sys e st' st'') : Within ir sys e st st''

theorem Within.pc {ir : PackedIrProg} {sys : SyscallHandler} {e : Nat} {st st' : PackedIrState} (h : Within ir sys e st st') : st'.vm.pc = e := by
  induction h with
  | stop h => exact h
  | step _ _ _ ih => exact ih

theorem Within.path {ir : PackedIrProg} {sys : SyscallHandler} {e : Nat} {st st' : PackedIrState} (h : Within ir sys e st st') : ∃ n, GPath ir sys n st st' := by
  induction h with
  | stop => exact ⟨0, .refl _⟩
  | step _ t _ ih => obtain ⟨n, p⟩ := ih; exact ⟨_, .step t p⟩

/-- A step is a step with units left. -/
theorem took_funded {ir : PackedIrProg} {sys : SyscallHandler} {c : Nat} {st st' : PackedIrState} (h : Took ir sys c st st') : ¬ st.vm.cu ≤ 0 := fun h0 => by
  rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> rw [stepPackedIr_cu_le_zero ir sys st h0] at h <;> cases h

/-- What the slice loop emits for `[pc, E)`, from state `s` with `cu` units used, to state `e` with `cuE` used. `K q` are the
    certificates in front of slot `q`. -/
inductive Body (ir : PackedIrProg) (plan : MachPlan) (paid : Int) (w0 w1 fast : Bool) (F : Nat) (xmm : X64Xmm.Plan)
    (gs : List WindowGuardPlan) (K : Nat → List Cert) (E : Nat) : EmitState → Nat → Nat → EmitState → Nat → Prop
  | nil (s : EmitState) (cu : Nat) : Body ir plan paid w0 w1 fast F xmm gs K E s E cu s cu
  | op {s e : EmitState} {pc cu cuE : Nat} (hE : pc < E) (h : GuardedOp ir fast F xmm gs pc (ir.getSlot pc)) (hlt : pc < ir.numSlots)
      (hr : Body ir plan paid w0 w1 fast F xmm gs K E (slotOut ir plan paid w0 w1 pc cu s) (pc + (ir.getSlot pc).slotSpan)
        (cu + opCuMax (ir.getSlot pc)) e cuE) : Body ir plan paid w0 w1 fast F xmm gs K E s pc cu e cuE
  | mirror {s e : EmitState} {pc cu cuE : Nat} (hE : pc < E) (h : MirrorOp fast F xmm (K pc) pc (ir.getSlot pc)) (hlt : pc < ir.numSlots)
      (hr : Body ir plan paid w0 w1 fast F xmm gs K E (mirrorOut xmm pc (ir.getSlot pc) s) (pc + 1) (cu + 1) e cuE) :
      Body ir plan paid w0 w1 fast F xmm gs K E s pc cu e cuE
  | trap {s e : EmitState} {pc cu cuE : Nat} (hE : pc < E) (h : TrapOp (ir.getSlot pc)) (hlt : pc < ir.numSlots)
      (hr : Body ir plan paid w0 w1 fast F xmm gs K E (slotOut ir plan paid w0 w1 pc cu s) (pc + 1) (cu + 1) e cuE) :
      Body ir plan paid w0 w1 fast F xmm gs K E s pc cu e cuE

/-- The guest gets from `st` to an operation it halts at, with more than `r` units, and the host to that operation's stub. -/
def StopsIn (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} (H : HostCallContract ver a.profile env sys)
    (L : X64Site) (top : Nat) (E : EmitState) (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (ir : PackedIrProg) (β : Int) (r : Nat) (st : PackedIrState)
    (ms : X64Arch.MachineState) (g : HostSide) : Prop :=
  ∃ (n k off' : Nat) (n' : Int) (st1 : PackedIrState) (mt : X64Arch.MachineState) (HL' : HostLayout), X64ProgramSim.PPath ir sys n st st1 ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    st1.coldMidBlock = false ∧ (r : Int) < st1.vm.cu.toInt ∧ TrapOp (ir.getSlot st1.vm.pc) ∧ X64Boundary mt.1 st1 n' ∧
    X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 off' mt.1 ∧ MemInv ver ir.cfg a.profile.feat env HL' L top st1 mt.1 ∧
    RunHalt a H ir.cfg L top E cb offs tid ir β st1 mt g

theorem StopsIn.before {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
    {L : X64Site} {top c k : Nat} {E : EmitState} {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {ir : PackedIrProg} {β : Int} {q : Nat}
    {st st' : PackedIrState} {ms mt : X64Arch.MachineState} {g : HostSide} (p : X64ProgramSim.Plain ir st) (l : X64ProgramSim.Local (ir.getSlot st.vm.pc)) (t : Took ir sys c st st') (r : StepN (a.oracleMachine H) k (ms, g) (mt, g))
    (h : StopsIn a H L top E cb offs tid ir β q st' mt g) : StopsIn a H L top E cb offs tid ir β q st ms g := by
  obtain ⟨n, k', off', n', st1, mu, HL', h1, h2, h3⟩ := h
  exact ⟨_, _, off', n', st1, mu, HL', .step p l t h1, r.trans h2, h3⟩

/-- Operations of a guarded slice stay in their activation and call no host. -/
theorem guarded_local {ir : PackedIrProg} {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {pc : Nat} {op : IrOpView}
    (h : GuardedOp ir fast F xmm gs pc op) : X64ProgramSim.Local op := by
  cases h with
  | alu h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | fusedOp h | fork h | quot h => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | _ => exact ⟨by simp, by simp, by simp, by simp⟩

theorem trap_local {op : IrOpView} (h : TrapOp op) : X64ProgramSim.Local op := by
  cases h with
  | div h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | load => exact ⟨by simp, by simp, by simp, by simp⟩

section Body
variable {ir : PackedIrProg} {plan : MachPlan} {paid : Int} {w0 w1 fast : Bool} {F : Nat} {xmm : X64Xmm.Plan}
  {gs : List WindowGuardPlan} {K : Nat → List Cert} {E : Nat}

theorem Body.walk (B : Nat) {s e : EmitState} {pc cu cuE : Nat} (h : Body ir plan paid w0 w1 fast F xmm gs K E s pc cu e cuE) :
    Walk B s e := by
  induction h with
  | nil => exact Walk.refl _ _
  | op _ _ _ _ ih => exact (inferInstance : Walk B _ (slotOut _ _ _ _ _ _ _ _)).trans ih
  | mirror _ _ _ _ ih => exact (inferInstance : Walk B _ (mirrorOut _ _ _ _)).trans ih
  | trap _ _ _ _ ih => exact (inferInstance : Walk B _ (slotOut _ _ _ _ _ _ _ _)).trans ih

theorem Body.cu_le {s e : EmitState} {pc cu cuE : Nat} (h : Body ir plan paid w0 w1 fast F xmm gs K E s pc cu e cuE) : cu ≤ cuE := by
  induction h with
  | nil => exact Nat.le_refl _
  | op _ _ _ _ ih => omega
  | mirror _ _ _ _ ih => omega
  | trap _ _ _ _ ih => omega

/-- **The slice loop emits a body**, when every slot it meets is one of the three kinds. -/
theorem body_of_go (hn : E ≤ ir.numSlots) : ∀ (fuel pc cu : Nat) (s : EmitState), E - pc < fuel → Strides ir pc E →
    (∀ q, Strides ir pc q → q < E → Behind ir fast F xmm gs q (ir.getSlot q) ∨ MirrorOp fast F xmm (K q) q (ir.getSlot q)) →
    Body ir plan paid w0 w1 fast F xmm gs K E s pc cu (goE ir ⟨plan, E, paid, w0, w1, false, xmm, none⟩ pc cu fuel s.toEmitTasks s.cb)
      (cu + blockCuSum ir pc E)
  | 0, _, _, _, h, _, _ => by omega
  | fuel + 1, pc, cu, s, hf, hs, hq => by
    by_cases hlt : pc < E
    · rw [go_succ ir _ _ _ _ _ _ hlt, blockCuSum_of_lt ir hlt, opSlotAdvance_eq_slotSpan, ← Nat.add_assoc]
      have hp := slotSpan_pos (ir.getSlot pc)
      have ec : opCuMax (ir.getSlot pc) = (ir.getSlot pc).maxCu := rfl
      have key : (ir.getSlot pc).slotStride = (ir.getSlot pc).slotSpan := by
        rcases hq pc (.refl _) hlt with h | h
        · exact (behind_meta h).1
        · rw [h.meta.1, h.meta.2.1]
      have hs' : Strides ir (pc + (ir.getSlot pc).slotSpan) E := by
        rw [← key]
        cases hs with
        | refl => omega
        | step h => exact h
      have ih := fun s' => body_of_go hn fuel (pc + (ir.getSlot pc).slotSpan) (cu + opCuMax (ir.getSlot pc)) s' (by omega) hs'
        fun q h => hq q (.step (key ▸ h))
      rw [key, ← ec]
      rcases hq pc (.refl _) hlt with (h | h) | h
      · rw [sliceOp_guarded s hlt rfl h]
        exact .op hlt h (by omega) (ih _)
      · rw [sliceOp_trap s hlt h]
        obtain ⟨-, m2, m3, -⟩ := h.meta
        have := ih (slotOut ir plan paid w0 w1 pc cu s)
        rw [m2, show opCuMax (ir.getSlot pc) = 1 from m3] at this ⊢
        exact .trap hlt h (by omega) this
      · rw [sliceOp_mirror s hlt rfl h]
        obtain ⟨-, m2, m3, -⟩ := h.meta
        have := ih (mirrorOut xmm pc (ir.getSlot pc) s)
        rw [m2, show opCuMax (ir.getSlot pc) = 1 from m3] at this ⊢
        exact .mirror hlt h (by omega) this
    · have := hs.le
      obtain rfl : pc = E := by omega
      rw [go_done ir _ _ _ _ _ _ (Nat.le_refl _), blockCuSum_of_ge ir (Nat.le_refl _)]
      exact .nil _ _

theorem guarded_made {pc : Nat} {op : IrOpView} (h : GuardedOp ir fast F xmm gs pc op) : madeAt xmm pc op = none := by
  cases h with
  | alu h _ => cases h <;> rfl
  | fusedOp h | fork h | quot h => cases h <;> rfl
  | frameStoreReg w r off _ _ _ hx => cases w <;> first | rfl | (unfold madeAt; dsimp only; rw [show (X64Xmm.hint xmm pc).frame = 0 from hx]; rfl)
  | _ => rfl

/-! ## The run -/

theorem xreg_inj {x y : UInt8} (hx : x.toNat < 16) (hy : y.toNat < 16) (h : xreg x = xreg y) : x = y := by
  have := congrArg Fin.val h
  exact UInt8.toNat_inj.mp (by simpa [xreg, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this)

theorem cont_of_took {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat} (h : Took ir sys c st st') :
    stepPackedIr ir sys st = .cont st' ∨ ∃ d sh, stepPackedIr ir sys st = .contSpan d st' sh :=
  h.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩

theorem valid_took {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat} (hv : PackedIrStateValid st) (h : Took ir sys c st st') :
    PackedIrStateValid st' := by
  have hp := stepPackedIr_preserves_valid ir sys (st' := st') hv
  rcases cont_of_took h with h | ⟨_, _, h⟩
  · exact hp.1 h
  · exact (hp.2.1 _ _ h).1

/-- What an operation of a slice leaves alone. -/
theorem leaves_took {sys : SyscallHandler} {xm : X64Xmm.Plan} {st st' : PackedIrState} {c : Nat}
    (hop : GuardedOp ir fast F xm gs st.vm.pc (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') :
    Leaves1 ir.cfg (ir.getSlot st.vm.pc) st st' :=
  ⟨guarded_spares (sys := sys) hop hg hv hcu hpc hcold (cont_of_took h), fun _ hk => frame_kept hcu hpc hcold h hk⟩

variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler} {cb : CodeBuf} {offs : Array UInt32}
  {tid : UInt32} {L : X64Site} {top : Nat} {HL : HostLayout} {H : HostCallContract ver a.profile env sys} {g : HostSide} {S1 : EmitState} {β : Int} {rest : Nat}

/-- One step in front of the rest of a body. -/
theorem step_on {img : ByteArray} {HL' : HostLayout} {st st' : PackedIrState} {ms mt : X64Arch.MachineState} {s1 e : EmitState} {pc span cu cuE c k : Nat}
    (hwid : HL.Wider HL')
    (hr : Body ir plan paid w0 w1 fast F xmm gs K E s1 (pc + span) cu e cuE)
    (hlt : st.vm.pc < E) (p : X64ProgramSim.Plain ir st) (l : X64ProgramSim.Local (ir.getSlot st.vm.pc)) (t1 : Took ir sys c st st') (t2 : StepN (a.oracleMachine H) k (ms, g) (mt, g)) {mask : UInt16}
    (B' : ∀ gs' : List WindowGuardPlan, (∀ g ∈ gs', g ∈ gs ∧ mask &&& IrOpView.regBit g.baseReg = 0) →
      InGuard ver ir.cfg a.profile.feat env HL' L top fast F w0 w1 gs' (K (pc + span)) img (x64RemapOff cb offs s1.cb.bytes.size)
        (paid - cu + β) (rest + (cuE - cu)) (pc + span) st' mt.1)
    (hbase : ∀ g ∈ gs, pc + span < E → mask &&& IrOpView.regBit g.baseReg = 0) {ks : List WindowGuardPlan}
    (hkeep : ∀ g ∈ ks, g ∈ gs ∧ mask &&& IrOpView.regBit g.baseReg = 0)
    (ih : InGuard ver ir.cfg a.profile.feat env HL' L top fast F w0 w1 gs (K (pc + span)) img (x64RemapOff cb offs s1.cb.bytes.size)
        (paid - cu + β) (rest + (cuE - cu)) (pc + span) st' mt.1 → pc + span < E →
      (∃ (HL'' : HostLayout) (st'' : PackedIrState) (mt' : X64Arch.MachineState) (k : Nat), HL'.Wider HL'' ∧ Within ir sys E st' st'' ∧
        StepN (a.oracleMachine H) k (mt, g) (mt', g) ∧ InGuard ver ir.cfg a.profile.feat env HL'' L top fast F w0 w1 ks (K E) img
          (x64RemapOff cb offs e.cb.bytes.size) (paid - cuE + β) rest E st'' mt'.1) ∨ StopsIn a H L top S1 cb offs tid ir β rest st' mt g) :
    (∃ (HL'' : HostLayout) (st'' : PackedIrState) (mt' : X64Arch.MachineState) (k : Nat), HL.Wider HL'' ∧ Within ir sys E st st'' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt', g) ∧ InGuard ver ir.cfg a.profile.feat env HL'' L top fast F w0 w1 ks (K E) img
        (x64RemapOff cb offs e.cb.bytes.size) (paid - cuE + β) rest E st'' mt'.1) ∨ StopsIn a H L top S1 cb offs tid ir β rest st ms g := by
  generalize hq : pc + span = q at *
  have fin : q < E → (∃ (HL'' : HostLayout) (st'' : PackedIrState) (mt' : X64Arch.MachineState) (k : Nat), HL.Wider HL'' ∧ Within ir sys E st st'' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt', g) ∧ InGuard ver ir.cfg a.profile.feat env HL'' L top fast F w0 w1 ks (K E) img
        (x64RemapOff cb offs e.cb.bytes.size) (paid - cuE + β) rest E st'' mt'.1) ∨ StopsIn a H L top S1 cb offs tid ir β rest st ms g := fun hq => by
    rcases ih (B' gs fun g hg => ⟨hg, hbase g hg hq⟩) hq with ⟨HL'', st'', mt', k', hw2, u1, u3, u4⟩ | u
    · exact .inl ⟨HL'', st'', mt', _, hwid.trans hw2, .step hlt t1 u1, t2.trans u3, u4⟩
    · exact .inr (u.before p l t1 t2)
  cases hr with
  | nil =>
    have B := B' ks hkeep
    rw [Nat.sub_self, Nat.add_zero] at B
    exact .inl ⟨HL', st', mt, k, hwid, .step hlt t1 (.stop B.pc), t2, B⟩
  | op h => exact fin h
  | mirror h => exact fin h
  | trap h => exact fin h

/-- **The body of a guarded slice.** From behind the guards the guest takes every operation of the slice and the host is behind
    the last one, or the guest halts at one and the host stands at its stub. Only that one may write a window's base register. The windows `ks` whose base no operation writes are still held. -/
theorem body_run {T : FixedTargets} {B N : Nat} {S0 : EmitState} (P : Placed cb offs tid T B N S0 S1)
    (X : BlockCtx ver ir L T paid) (I : ImageOk a H ir.cfg cb offs tid T B N)
    (hslot : ∀ g ∈ gs, g.winSlot = 0 ∨ g.winSlot = 1) {s e : EmitState} {pc cu cuE : Nat}
    (h : Body ir plan paid w0 w1 fast F xmm gs K E s pc cu e cuE) (hE : paid.natAbs + cuE < 2 ^ 30) {ks : List WindowGuardPlan} (hks : ∀ g ∈ ks, g ∈ gs) :
    Walk B S0 s → Walk B e S1 →
    (∀ q, Strides ir pc q → q < E → ∀ g ∈ gs, scratches (ir.getSlot q) g = true → spillOf w0 w1 g = true) →
    (∀ q, Strides ir pc q → q + (ir.getSlot q).slotStride < E → ∀ g ∈ gs,
      (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
    (∀ q, Strides ir pc q → q < E → ∀ g ∈ ks, (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
    (∀ q, Strides ir pc q → q < E → Passes xmm q (ir.getSlot q) (K q) (K (q + (ir.getSlot q).slotStride))) →
    ∀ {HL : HostLayout} (st : PackedIrState) (ms : X64Arch.MachineState), X64ColdMacro.Cacheless ir st →
    InGuard ver ir.cfg a.profile.feat env HL L top fast F w0 w1 gs (K pc) (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs s.cb.bytes.size) (paid - cu + β) (rest + (cuE - cu)) pc st ms.1 → pc < E →
    (∃ (HL' : HostLayout) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), HL.Wider HL' ∧ Within ir sys E st st' ∧
      StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧ InGuard ver ir.cfg a.profile.feat env HL' L top fast F w0 w1 ks (K E) (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs e.cb.bytes.size) (paid - cuE + β) rest E st' mt.1) ∨ StopsIn a H L top S1 cb offs tid ir β rest st ms g := by
  have wf := I.wf
  have hlen := I.len
  induction h with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ hlt; omega
  | @op s e pc cu cuE hqE hop hlt hr ih =>
    intro h0 h1 hsc hbase hkeep hpass HL st ms hca A _
    have hle := hr.cu_le
    have ws : Walk B s (slotOut ir plan paid w0 w1 pc cu s) := inferInstance
    have wr := (hr.walk B).trans h1
    have G := P.good_at h0 (ws.trans wr)
    have ext := P.ext_at (h0.trans ws) wr
    have hpc := A.pc
    subst hpc
    have hf := A.fund
    have hrel := A.rel
    have en : paid - (cu : Int) + β = (paid - ((cu + opCuMax (ir.getSlot st.vm.pc) : Nat) : Int) + β) + opCuMax (ir.getSlot st.vm.pc) := by omega
    rw [en] at hrel
    obtain ⟨c, st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := guarded_host (sys := sys) (plan := plan) (paid := paid) (cuB := cu)
      (tk := s.toEmitTasks) (b := s.cb) hop X.gaps X.ver (by
        have : s.targets = T := h0.targets.trans P.targets
        show s.targets.frameBias = _; rw [this]; exact X.bias) X.le hlen A.valid hca A.cold hlt (by omega) hrel A.mem A.frame A.wins G.wf wf ext A.at_
    obtain ⟨m1, m2, -⟩ := hop.meta
    have hcu0 : ¬ st.vm.cu ≤ 0 := by
      rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0
      have : 1 ≤ opCuMax (ir.getSlot st.vm.pc) := m2
      omega
    have hl := leaves_took (sys := sys) hop X.gaps A.valid hcu0 hlt A.cold t1
    have cert : AllHold ir.cfg HL (K (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan)) st' mt.1 := by
      rw [← m1]
      exact (hpass _ (.refl _) hqE).over (guarded_made hop) A.certs (fun c _ => t9.1 (xreg c.reg)) hl
    have B' : ∀ gs' : List WindowGuardPlan, (∀ g ∈ gs', g ∈ gs ∧ (ir.getSlot st.vm.pc).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
        InGuard ver ir.cfg a.profile.feat env HL L top fast F w0 w1 gs' (K (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan))
          (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs (slotOut ir plan paid w0 w1 st.vm.pc cu s).cb.bytes.size)
          (paid - ((cu + opCuMax (ir.getSlot st.vm.pc) : Nat) : Int) + β) (rest + (cuE - (cu + opCuMax (ir.getSlot st.vm.pc)))) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st' mt.1 := fun gs' h' =>
      ⟨t3, t4, valid_took A.valid t1, by omega, t6, t7, t8,
        fun hq => framePos_of A.mem t8 (stepPackedIr_r10 X.wf A.cold (guarded_r10 hop) (cont_of_took t1)) (A.frame hq),
        fun g hg => (A.wins g (h' g hg).1).step (hslot g (h' g hg).1) (hsc _ (.refl _) hqE g (h' g hg).1) t9 hl.1 (h' g hg).2, cert⟩
    have more : ∀ {q : Nat}, Strides ir (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) q → Strides ir st.vm.pc q := fun h =>
      .step (by rw [m1]; exact h)
    exact step_on (K := K) (HostLayout.Wider.refl HL) hr hqE ⟨hlt, A.cold, (guarded_local hop).2.1⟩ (guarded_local hop) t1 (X64Arch.stepN_oracle_of_machine a H g t2) B' (fun g hg hlt' => hbase _ (.refl _) (by rw [m1]; exact hlt') g hg)
      (fun g hg => ⟨hks g hg, hkeep _ (.refl _) hqE g hg⟩)
      (fun h => ih hE (h0.trans ws) h1 (fun q hq => hsc q (more hq)) (fun q hq => hbase q (more hq)) (fun q hq => hkeep q (more hq))
        (fun q hq => hpass q (more hq)) st' mt (hca.took t1) h)
  | @mirror s e pc cu cuE hqE hop hlt hr ih =>
    intro h0 h1 hsc hbase hkeep hpass HL st ms hca A _
    have hle := hr.cu_le
    have ws : Walk B s (mirrorOut xmm pc (ir.getSlot pc) s) := inferInstance
    have wr := (hr.walk B).trans h1
    have G := P.good_at h0 (ws.trans wr)
    have ext := P.ext_at (h0.trans ws) wr
    have hpc := A.pc
    subst hpc
    have hf := A.fund
    have hrel := A.rel
    rw [show paid - (cu : Int) + β = (paid - ((cu + 1 : Nat) : Int) + β) + 1 by omega] at hrel
    obtain ⟨st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, ⟨t9, t10⟩, t11, t12⟩ := mirror_host (sys := sys) hop X.gaps (by
        have : s.targets = T := h0.targets.trans P.targets
        rw [this]; exact X.bias) X.le hlen A.cold hlt (by omega) hrel A.mem A.frame A.certs G.wf wf ext A.at_
    obtain ⟨m1, m2, m3, -⟩ := hop.meta
    have hop' := hop.plain (ir := ir) gs
    have hcu0 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have T1 : Took ir sys 1 st st' := .inl ⟨t1, rfl⟩
    have hl := leaves_took (sys := sys) hop' X.gaps A.valid hcu0 hlt A.cold T1
    have cert : AllHold ir.cfg HL (K (st.vm.pc + 1)) st' mt.1 := fun c hc => by
      rcases hpass _ (.refl _) hqE c (by rw [m1]; exact hc) with ⟨p1, p2, p3⟩ | p
      · refine (A.certs c p1).step p2 (t11 _ fun d hd e => p3 d hd ?_) hl
        exact xreg_inj (A.certs c p1).range.2 (t12 d hd).range.2 e
      · exact t12 c p
    have xs : ∀ g ∈ gs, xmmLo mt.1 (mirror g.winSlot) = xmmLo ms.1 (mirror g.winSlot) := fun g hg => t11 _ fun d hd e => by
      have r := (t12 d hd).range
      have : (mirror g.winSlot).val < 7 := by rcases hslot g hg with h | h <;> rw [h] <;> decide
      rw [e] at this
      have e2 : (xreg d.reg).val = d.reg.toNat := Nat.mod_eq_of_lt r.2
      omega
    have B' : ∀ gs' : List WindowGuardPlan, (∀ g ∈ gs', g ∈ gs ∧ (ir.getSlot st.vm.pc).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
        InGuard ver ir.cfg a.profile.feat env HL L top fast F w0 w1 gs' (K (st.vm.pc + 1))
          (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs (mirrorOut xmm st.vm.pc (ir.getSlot st.vm.pc) s).cb.bytes.size)
          (paid - ((cu + 1 : Nat) : Int) + β) (rest + (cuE - (cu + 1))) (st.vm.pc + 1) st' mt.1 := fun gs' h' =>
      ⟨t3, t4, valid_took A.valid T1, by rw [t5]; omega, t6, t7, t8,
        fun hq => framePos_of A.mem t8 (stepPackedIr_r10 X.wf A.cold (guarded_r10 hop') (cont_of_took T1)) (A.frame hq),
        fun g hg => (A.wins g (h' g hg).1).keep (by rcases hslot g (h' g hg).1 with h | h <;> rw [h] <;> assumption) (xs g (h' g hg).1)
          hl.1 (h' g hg).2, cert⟩
    have more : ∀ {q : Nat}, Strides ir (st.vm.pc + 1) q → Strides ir st.vm.pc q := fun h => .step (by rw [m1]; exact h)
    exact step_on (K := K) (HostLayout.Wider.refl HL) hr hqE ⟨hlt, A.cold, (guarded_local hop').2.1⟩ (guarded_local hop') T1 (X64Arch.stepN_oracle_of_machine a H g t2) B' (fun g hg hlt' => hbase _ (.refl _) (by rw [m1]; exact hlt') g hg)
      (fun g hg => ⟨hks g hg, hkeep _ (.refl _) hqE g hg⟩)
      (fun h => ih hE (h0.trans ws) h1 (fun q hq => hsc q (more hq)) (fun q hq => hbase q (more hq)) (fun q hq => hkeep q (more hq))
        (fun q hq => hpass q (more hq)) st' mt (hca.took T1) h)
  | @trap s e pc cu cuE hqE hop hlt hr ih =>
    intro h0 h1 hsc hbase hkeep hpass HL st ms hca A _
    have hle := hr.cu_le
    have ws : Walk B s (slotOut ir plan paid w0 w1 pc cu s) := inferInstance
    have wr := (hr.walk B).trans h1
    have hpc := A.pc
    subst hpc
    obtain ⟨m1, m2, m3, -⟩ := hop.meta
    have hcu0 : ¬ st.vm.cu ≤ 0 := by have := A.fund; rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    rcases trap_step (H := H) (g := g) (sys := sys) X I P h0 wr hop hlt (by omega) A.cold (by have := A.fund; omega) A.rel A.mem A.at_ with
      ⟨st', mt, k, t1, t2, t3, t4, t5, t6, t7, ⟨HL', hwid, t8⟩, t9⟩ | h
    · have hl := trap_leaves (sys := sys) hop hcu0 hlt A.cold t1
      have cert : AllHold ir.cfg HL' (K (st.vm.pc + 1)) st' mt.1 := by
        rw [← m1]
        exact (hpass _ (.refl _) hqE).over (trap_made hop) (A.certs.wider hwid) (fun c _ => t9.1 (xreg c.reg)) hl
      have B' : ∀ gs' : List WindowGuardPlan, (∀ g ∈ gs', g ∈ gs ∧ (ir.getSlot st.vm.pc).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
          InGuard ver ir.cfg a.profile.feat env HL' L top fast F w0 w1 gs' (K (st.vm.pc + 1))
            (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs (slotOut ir plan paid w0 w1 st.vm.pc cu s).cb.bytes.size)
            (paid - ((cu + 1 : Nat) : Int) + β) (rest + (cuE - (cu + 1))) (st.vm.pc + 1) st' mt.1 := fun gs' h' =>
        ⟨t3, t4, valid_took A.valid t1, by have := A.fund; omega, t6, t7, t8,
          fun hq => framePos_of A.mem t8 (stepPackedIr_r10 X.wf A.cold (hop.run (fast := fast) (F := F)).r10 (cont_of_took t1)) (A.frame hq),
          fun g hg => ((A.wins g (h' g hg).1).wider hwid).step (hslot g (h' g hg).1) (hsc _ (.refl _) hqE g (h' g hg).1) t9 hl.1 (h' g hg).2, cert⟩
      have more : ∀ {q : Nat}, Strides ir (st.vm.pc + 1) q → Strides ir st.vm.pc q := fun h => .step (by rw [m1]; exact h)
      exact step_on (K := K) hwid hr hqE ⟨hlt, A.cold, (trap_local hop).2.1⟩ (trap_local hop) t1 t2 B' (fun g hg hlt' => hbase _ (.refl _) (by rw [m1]; exact hlt') g hg)
        (fun g hg => ⟨hks g hg, hkeep _ (.refl _) hqE g hg⟩)
        (fun h => ih hE (h0.trans ws) h1 (fun q hq => hsc q (more hq)) (fun q hq => hbase q (more hq)) (fun q hq => hkeep q (more hq))
          (fun q hq => hpass q (more hq)) st' mt (hca.took t1) h)
    · exact .inr ⟨0, 0, _, _, st, ms, HL, .refl _, .zero _, A.cold, by have := A.fund; omega, hop, A.rel, A.at_, A.mem, h⟩

end Body

#trjitt_verify_axioms body_of_go
#trjitt_verify_axioms body_run

end Trjitt.Backend.X64BlockRun
