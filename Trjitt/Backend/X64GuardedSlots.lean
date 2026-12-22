import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.X64OpSimWinGuard

/-!
# The operations behind a slice's window guards

Behind the guards every window register holds the host pointer of its window (`Holds`). `guarded_host` simulates one operation of
the slice: arithmetic, frame accesses and the accesses through the windows. The windows stay held, as long as the operation
does not write their base register. `guarded_run` is the whole slice. Nothing in it can halt.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64BlockRun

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
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach
open Trjitt.Backend.FrameGuest (stackBase frameFits)
open Trjitt.Backend.Arm64SliceSim (cu_pos_of_funded cu_pred_toInt stepPackedIr_hot wrote)

/-- An operation inside a guarded slice, given the slice's guards `gs`. -/
inductive GuardedOp (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Prop
  | alu {op : IrOpView} (h : AluSlot op) (hs : ∀ src, aluSrc op = some src → src.toNat < 11) :
      GuardedOp fast F xmm gs pc op
  | nop (c : UInt8) : GuardedOp fast F xmm gs pc (.nop c)
  | window (ws : UInt8) (wr : Bool) (base : Sbpf.Reg) (mo : Int32) (span : UInt32) (hws : ws = 0 ∨ ws = 1) :
      GuardedOp fast F xmm gs pc (.checkedWindow ws wr base mo span)
  | frameLoad (w : MemWidth) (d : Fin 10) (off : Int16) (hf : fast = true) (hfit : frameFits F w off = true)
      (hx : FrameHome xmm pc (.fastFrameLoad w d.val.toUInt8 off)) :
      GuardedOp fast F xmm gs pc (.fastFrameLoad w d.val.toUInt8 off)
  | frameStoreReg (w : MemWidth) (r : Sbpf.Reg) (off : Int16) (hr : r.toNat < 11) (hf : fast = true)
      (hfit : frameFits F w off = true) (hx : FrameHome xmm pc (.fastFrameStoreReg w r off)) :
      GuardedOp fast F xmm gs pc (.fastFrameStoreReg w r off)
  | frameStoreImm (w : MemWidth) (off : Int16) (imm : Int32) (hf : fast = true) (hfit : frameFits F w off = true) :
      GuardedOp fast F xmm gs pc (.fastFrameStoreImm w off imm)
  | load (g : WindowGuardPlan) (hg : g ∈ gs) (w : MemWidth) (d : Fin 10) (off : Int16) (delta : UInt16)
      (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt) (hs : delta.toNat + w.bytes.toNat ≤ g.span.toNat) :
      GuardedOp fast F xmm gs pc (.fastWinLoad g.winSlot w d.val.toUInt8 g.baseReg off delta)
  | storeReg (g : WindowGuardPlan) (hg : g ∈ gs) (w : MemWidth) (r : Sbpf.Reg) (hr : r.toNat < 11) (off : Int16)
      (delta : UInt16) (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt)
      (hs : delta.toNat + w.bytes.toNat ≤ g.span.toNat) (hw : g.writable = true) :
      GuardedOp fast F xmm gs pc (.fastWinStoreReg g.winSlot w g.baseReg r off delta)
  | storeImm (g : WindowGuardPlan) (hg : g ∈ gs) (w : MemWidth) (off : Int16) (delta : UInt16) (imm : Int32)
      (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt) (hs : delta.toNat + w.bytes.toNat ≤ g.span.toNat)
      (hw : g.writable = true) : GuardedOp fast F xmm gs pc (.fastWinStoreImm g.winSlot w g.baseReg off delta imm)

section Ops
variable {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {pc : Nat} {op : IrOpView}

theorem GuardedOp.meta (h : GuardedOp fast F xmm gs pc op) : op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu ∧ Falls op := by
  cases h with
  | alu h _ => cases h <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl, trivial⟩
  | nop c =>
    refine ⟨rfl, ?_, trivial⟩
    show 1 ≤ if c == 0 then 1 else c.toNat
    split
    · exact Nat.le_refl _
    · rename_i h
      have : c.toNat ≠ 0 := fun e => h (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      omega
  | _ => exact ⟨rfl, Nat.le_refl 1, trivial⟩

/-- Such an operation is emitted by `emitX64Op`, whichever arm of the slice loop it takes. -/
theorem sliceOp_guarded {ir : PackedIrProg} {env : SliceEnv} {pc cu : Nat} (s : EmitState) (hlt : pc < env.endPc)
    (hslow : env.forceSlowWin = false) (h : GuardedOp fast F env.xmm gs pc (ir.getSlot pc)) :
    sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc (ir.getSlot pc) env.blockMaxCu cu env.win0Spilled env.win1Spilled false none := by
  generalize hop : ir.getSlot pc = op at h
  have block : BlockOp fast F env.xmm pc op → sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc op env.blockMaxCu cu env.win0Spilled env.win1Spilled false none := fun hb => by
    rw [← hop] at hb ⊢; exact sliceOp_block (cu := cu) s hlt hslow hb
  cases h with
  | alu h hs => exact block (.run (.alu h hs) (by cases h <;> trivial))
  | frameLoad w d off hf hfit hx => exact block (.run (.frameLoad w d off hf hfit) hx)
  | frameStoreReg w r off hr hf hfit hx => exact block (.run (.frameStoreReg w r off hr hf hfit) hx)
  | frameStoreImm w off imm hf hfit => exact block (.run (.frameStoreImm w off imm hf hfit) trivial)
  | _ =>
    clear block
    rcases s with ⟨tk, b⟩
    unfold sliceOp
    rw [emitX64SliceBody.go]
    simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte, hslow, hop]
    rfl

/-! ## The guest -/

theorem regBit_ne {d r : Sbpf.Reg} (hd : d.toNat < 11) (h : IrOpView.regBit d &&& IrOpView.regBit r = 0) : d ≠ r := by
  rintro rfl
  rw [UInt16.and_self] at h
  have key : ∀ n : Fin 11, IrOpView.regBit n.val.toUInt8 ≠ 0 := by decide
  have e : d = (⟨d.toNat, hd⟩ : Fin 11).val.toUInt8 := UInt8.toNat_inj.mp (by simp)
  rw [e] at h
  exact key _ h

/-- What an operation of a guarded slice leaves alone: the regions, and every register it does not write. -/
def Spares (op : IrOpView) (st st' : PackedIrState) : Prop :=
  ExtMemLayoutEq st.vm.mem st'.vm.mem ∧
    ∀ r : Sbpf.Reg, op.defRegMask &&& IrOpView.regBit r = 0 → st'.vm.getReg r = st.vm.getReg r

theorem spares_wrote {st : PackedIrState} {d : Fin 10} {v : UInt64} {next : Nat} {c : Bool} {cu : Int64}
    (hm : op.defRegMask = IrOpView.regBit d.val.toUInt8) :
    Spares op st (PackedIrState.setReg { st with vm := { st.vm with cu := cu }, coldMidBlock := c } d.val.toUInt8 v next) := by
  refine ⟨extMemLayoutEq_refl _, fun r hr => ?_⟩
  rw [hm] at hr
  have hd : (d.val.toUInt8 : Sbpf.Reg).toNat < 11 := (by decide : ∀ d : Fin 10, (d.val.toUInt8 : Sbpf.Reg).toNat < 11) d
  exact vmState_getReg_setReg_ne { st.vm with cu := cu } _ _ v (Ne.symm (regBit_ne hd hr))

/-- **The guest's side of an operation.** -/
theorem guarded_spares {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}
    (hop : GuardedOp fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false)
    (hv : PackedIrStateValid st) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (h : stepPackedIr ir sys st = .cont st' ∨ ∃ d sh, stepPackedIr ir sys st = .contSpan d st' sh) :
    Spares (ir.getSlot st.vm.pc) st st' := by
  rw [stepPackedIr_hot hcu hpc hcold rfl] at h
  generalize ir.getSlot st.vm.pc = op at hop h ⊢
  have store : ∀ {m' : GuestMem} {cu : Int64} {next : Nat} {w0 w1 : Option LiveWindow} {c : Bool},
      ExtMemLayoutEq st.vm.mem m' → op.defRegMask = 0 →
      Spares op st ⟨{ st.vm with cu := cu, mem := m', pc := next }, w0, w1, c⟩ := fun h _ => ⟨h, fun _ _ => rfl⟩
  cases hop with
  | alu ha _ =>
    cases ha <;> rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;> (try split at h) <;>
      first
        | (cases h; exact spares_wrote rfl)
        | cases h
  | nop c =>
    simp only [stepOpView, stepMacroFixed, stepMacroCond] at h
    rcases h with h | ⟨_, _, h⟩ <;> (repeat' split at h) <;>
      first
        | (cases h; exact ⟨extMemLayoutEq_refl _, fun _ _ => rfl⟩)
        | cases h
  | window ws wr base mo span hws =>
    rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;> cases h
    rcases hws with rfl | rfl <;> exact ⟨extMemLayoutEq_refl _, fun _ _ => rfl⟩
  | frameLoad w d off =>
    rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;> split at h <;>
      first
        | (cases h; exact spares_wrote rfl)
        | cases h
  | frameStoreReg | frameStoreImm =>
    rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;> split at h <;>
      first
        | (rename_i m' hm; cases h; exact store (extMemLayoutEq_guestMem_storeWithCfg hm) rfl)
        | cases h
  | load g hg' w d off delta =>
    rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte] at h <;> split at h <;>
      first
        | (cases h; exact spares_wrote rfl)
        | cases h
  | storeReg g hg' w r hr off delta =>
    rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte] at h <;> split at h <;>
      first
        | (rename_i m' hm
           cases h
           exact store (extMemLayoutEq_guestMem_store ((execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin g.winSlot)
             (winValid_charged hv g.winSlot) w g.baseReg off delta _).symm.trans hm)) rfl)
        | cases h
  | storeImm g hg' w off delta imm =>
    rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte] at h <;> split at h <;>
      first
        | (rename_i m' hm
           cases h
           exact store (extMemLayoutEq_guestMem_store ((execFastWinStore_eq_store { st.vm with cu := st.vm.cu - 1 } (st.getWin g.winSlot)
             (winValid_charged hv g.winSlot) w g.baseReg off delta _).symm.trans hm)) rfl)
        | cases h

/-- Such an operation goes on to the slot behind it and charges its own cost. -/
theorem guarded_next {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat}
    (hop : GuardedOp fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') :
    st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧ c = opCuMax (ir.getSlot st.vm.pc) ∧
      st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧ st'.coldMidBlock = false := by
  unfold Took at h
  rw [stepPackedIr_hot hcu hpc hcold rfl] at h
  generalize ir.getSlot st.vm.pc = op at hop h ⊢
  cases hop with
  | alu ha _ =>
    cases ha <;> rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView] at h <;> (try split at h) <;>
      first
        | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
        | cases h
  | nop k =>
    have hc : opCuMax (.nop k) = Nat.max 1 k.toNat := by
      show (if k == 0 then 1 else k.toNat) = _
      by_cases h0 : k = 0
      · subst h0; rfl
      · have : k.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
        simp only [beq_iff_eq, h0, ↓reduceIte]
        exact (Nat.max_eq_right (by omega)).symm
    rw [hc]
    simp only [stepOpView, stepMacroFixed, stepMacroCond, X64OpSim.natMax1_idem] at h
    have h1 : 1 ≤ Nat.max 1 k.toNat := Nat.le_max_left _ _
    rcases h with ⟨h, rfl⟩ | ⟨_, h, hlt⟩ <;> (repeat' split at h) <;>
      first
        | (cases h; exact ⟨rfl, by omega, by rw [show Nat.max 1 k.toNat = 1 by omega], rfl⟩)
        | (injection h with e1 e2; subst e2; exact ⟨rfl, by omega, by rw [show Nat.max 1 k.toNat = c by omega], rfl⟩)
        | cases h
  | window ws wr base mo span hws =>
    rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView] at h <;> cases h
    rcases hws with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | load g hg' w d off delta | storeReg g hg' w r hr off delta | storeImm g hg' w off delta imm =>
    rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte] at h <;> split at h <;>
      first
        | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
        | cases h
  | _ =>
    rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView] at h <;> split at h <;>
      first
        | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
        | cases h

end Ops

/-! ## The host -/

/-- The register of window slot `ws` is also in its vector register. -/
def spillOf (w0 w1 : Bool) (g : WindowGuardPlan) : Bool := if g.winSlot == 0 then w0 else w1

/-- Whether the operation uses window slot `ws`'s register as scratch. -/
def scratches (op : IrOpView) (g : WindowGuardPlan) : Bool :=
  if g.winSlot == 0 then (opClobbersWinRegs op).1 else (opClobbersWinRegs op).2

/-- **The window of guard `g` is held**: its register is the host pointer of the window, and so is its vector register when the
    slice has scratch uses of the register. -/
structure Holds (HL : HostLayout) (w0 w1 : Bool) (g : WindowGuardPlan) (st : PackedIrState) (s : State) : Prop where
  ptr  : WinAt HL st s (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable
  home : spillOf w0 w1 g = true → s.cpu.gpr.get (winHostReg g.winSlot) = xmmLo s (mirror g.winSlot)

/-- What an operation does to the window registers. -/
def WinRegs (op : IrOpView) (w0 w1 : Bool) (s t : State) : Prop :=
  t.cpu.vec = s.cpu.vec ∧ ((opClobbersWinRegs op).1 = false → t.cpu.gpr.get rdx = s.cpu.gpr.get rdx) ∧
  ((opClobbersWinRegs op).2 = false → t.cpu.gpr.get rcx = s.cpu.gpr.get rcx) ∧
  (w0 = true → s.cpu.gpr.get rdx = xmmLo s 5 → t.cpu.gpr.get rdx = xmmLo t 5) ∧
  (w1 = true → s.cpu.gpr.get rcx = xmmLo s 6 → t.cpu.gpr.get rcx = xmmLo t 6)

theorem winRegs_keep {op : IrOpView} {w0 w1 : Bool} {s t : State} {rs : List X64Reg} (hv : t.cpu.vec = s.cpu.vec)
    (hk : X64StoreFault.Keep rs s.cpu.gpr t.cpu.gpr) (h1 : rdx ∉ rs) (h2 : rcx ∉ rs) : WinRegs op w0 w1 s t := by
  have hx : ∀ i, xmmLo t i = xmmLo s i := fun i => by unfold xmmLo; rw [hv]
  exact ⟨hv, fun _ => hk _ h1, fun _ => hk _ h2, fun _ h => by rw [hk _ h1, hx]; exact h, fun _ h => by rw [hk _ h2, hx]; exact h⟩

/-- A held window stays held over an operation that leaves its base register alone. -/
theorem Holds.step {HL : HostLayout} {w0 w1 : Bool} {g : WindowGuardPlan} {st st' : PackedIrState} {s t : State} {op : IrOpView}
    (h : Holds HL w0 w1 g st s) (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (hsc : scratches op g = true → spillOf w0 w1 g = true)
    (hr : WinRegs op w0 w1 s t) (hl : Spares op st st') (hb : op.defRegMask &&& IrOpView.regBit g.baseReg = 0) :
    Holds HL w0 w1 g st' t := by
  obtain ⟨hp, hh⟩ := h
  obtain ⟨rv, r0, r1, m0, m1⟩ := hr
  have hx : ∀ i, xmmLo t i = xmmLo s i := fun i => by unfold xmmLo; rw [rv]
  have key : t.cpu.gpr.get (winHostReg g.winSlot) = s.cpu.gpr.get (winHostReg g.winSlot) := by
    rcases hslot with e | e <;> simp only [scratches, spillOf, e, winHostReg, mirror] at hsc hh ⊢
    · by_cases hc : (opClobbersWinRegs op).1 = true
      · have hw := hsc hc
        exact ((m0 hw (hh hw)).trans (hx 5)).trans (hh hw).symm
      · exact r0 (Bool.eq_false_iff.mpr hc)
    · by_cases hc : (opClobbersWinRegs op).2 = true
      · have hw := hsc hc
        exact ((m1 hw (hh hw)).trans (hx 6)).trans (hh hw).symm
      · exact r1 (Bool.eq_false_iff.mpr hc)
  exact ⟨hp.keep key (hl.2 _ hb) hl.1, fun hs => by rw [key, hx]; exact hh hs⟩

/-- Between two operations behind the guards `gs`, at slot `pc` and image offset `off`, with `n` units outstanding and funded. -/
structure InGuard (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL : HostLayout) (L : X64Site)
    (top : Nat) (fast : Bool) (F : Nat) (w0 w1 : Bool) (gs : List WindowGuardPlan) (img : ByteArray) (off n pc : Nat)
    (st : PackedIrState) (s : State) : Prop where
  pc    : st.vm.pc = pc
  cold  : st.coldMidBlock = false
  valid : PackedIrStateValid st
  fund  : (n : Int) ≤ st.vm.cu.toInt
  rel   : X64Boundary s st n
  at_   : X64At feat env.code.base img off s
  mem   : MemInv ver cfg feat env HL L top st s
  frame : fast = true → FramePos F st
  wins  : ∀ g ∈ gs, Holds HL w0 w1 g st s

section Step
variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler} {cb : CodeBuf} {offs : Array UInt32}
  {tid : UInt32} {L : X64Site} {top F : Nat} {fast : Bool} {st : PackedIrState} {ms : X64Arch.MachineState}
  {ir : PackedIrProg} {plan : MachPlan} {bmax cuB n : Nat} {w0 w1 : Bool} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan}
  {HL : HostLayout}

theorem guarded_r10 {pc : Nat} {op : IrOpView} (h : GuardedOp fast F xmm gs pc op) : movesR10 op = false := by
  cases h with
  | alu h hs => exact (RunOp.alu (fast := fast) (F := F) h hs).r10
  | _ => rfl

/-- **One operation on the host.** It needs no host call and cannot fail: the windows were checked. -/
theorem guarded_host {tk : EmitTasks} {b : CodeBuf} (hop : GuardedOp fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc))
    (hg : ir.cfg.enableStackFrameGaps = false) (hver : ir.version = ver) (hbias : tk.targets.frameBias = L.bias)
    (hb : L.bias ≤ 3968) (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (hv : PackedIrStateValid st) (hcold : st.coldMidBlock = false) (hpc : st.vm.pc < ir.numSlots)
    (hfund : ((n + opCuMax (ir.getSlot st.vm.pc) : Nat) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + opCuMax (ir.getSlot st.vm.pc)))
    (hM : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hF : fast = true → FramePos F st)
    (hW : ∀ g ∈ gs, Holds HL w0 w1 g st ms.1) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 false none).cb cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ (c : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st' ∧ StepN a.machine k ms mt ∧
      st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧ st'.coldMidBlock = false ∧
      st'.vm.cu.toInt = st.vm.cu.toInt - opCuMax (ir.getSlot st.vm.pc) ∧ X64Boundary mt.1 st' n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) bmax cuB w0 w1 false none).cb.bytes.size) mt.1 ∧
      MemInv ver ir.cfg a.profile.feat env HL L top st' mt.1 ∧ WinRegs (ir.getSlot st.vm.pc) w0 w1 ms.1 mt.1 := by
  subst hver
  have hcost := hop.meta.2.1
  have hcu : ¬ st.vm.cu ≤ 0 := by
    rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0
    have : 1 ≤ opCuMax (ir.getSlot st.vm.pc) := hcost
    omega
  generalize hopv : ir.getSlot st.vm.pc = op at hop ext hfund hrel hcost ⊢
  -- a slot of one unit
  have one : ∀ {E : Effect} {off' : Nat}, opCuMax op = 1 → op.slotSpan = 1 ∨ op.slotSpan = op.slotSpan →
      SlotStep a E env.code.base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms n (st.vm.pc + op.slotSpan) off' →
      (∀ st' t, E st ms.1 st' t → MemInv ir.version ir.cfg a.profile.feat env HL L top st' t ∧ WinRegs op w0 w1 ms.1 t) →
      ∃ (c : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st' ∧ StepN a.machine k ms mt ∧
        st'.vm.pc = st.vm.pc + op.slotSpan ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - opCuMax op ∧
        X64Boundary mt.1 st' n ∧ X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 off' mt.1 ∧
        MemInv ir.version ir.cfg a.profile.feat env HL L top st' mt.1 ∧ WinRegs op w0 w1 ms.1 mt.1 := by
    rintro E off' h1 - ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ hE
    obtain ⟨e1, e2⟩ := hE _ _ g9
    refine ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, g6, g2, g5, ?_, g7, g8, e1, e2⟩
    rw [g3, h1]; exact cu_pred_toInt (by omega)
  have mem : ∀ {rs : List X64Reg}, rdx ∉ rs → rcx ∉ rs → ∀ st' t, MemEff ir.version ir.cfg a.profile.feat env HL L top rs st ms.1 st' t →
      MemInv ir.version ir.cfg a.profile.feat env HL L top st' t ∧ WinRegs op w0 w1 ms.1 t := fun h1 h2 st' t e =>
    ⟨e.1, winRegs_keep e.2.2 e.2.1 h1 h2⟩
  have nd : ∀ d : Fin 10, rdx ∉ [hostReg d] ∧ rcx ∉ [hostReg d] := by decide
  have na : rdx ∉ [rax] ∧ rcx ∉ [rax] := by decide
  cases hop with
  | alu h hs =>
    have h1 : opCuMax op = 1 := by cases h <;> rfl
    rw [h1] at hrel
    exact one h1 (.inr rfl) (alu_emitX64Op a env.code.base (sys := sys) h hcu hpc hcold hopv (fun src he => srcOk_of hM (hs src he))
      hrel hw wf ext hat) fun st' t e => ⟨memInv_quiet e.quiet hM, e.quiet.vec, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩
  | nop c =>
    have hc : opCuMax (.nop c) = Nat.max 1 c.toNat := by
      show (if c == 0 then 1 else c.toNat) = _
      by_cases h0 : c = 0
      · subst h0; rfl
      · have : c.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
        simp only [beq_iff_eq, h0, ↓reduceIte]
        exact (Nat.max_eq_right (by omega)).symm
    rw [hc] at hfund hrel ⊢
    have hstep := X64OpSim.stepMacroCond_funded { st with coldMidBlock := false } (Nat.max 1 c.toNat) (fun k => st.vm.pc + k)
      { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (Nat.max 1 c.toNat : Nat), pc := st.vm.pc + 1 },
                coldMidBlock := false } (by rw [X64OpSim.natMax1_idem]; show ((Nat.max 1 c.toNat : Nat) : Int) ≤ st.vm.cu.toInt; omega)
    rw [X64OpSim.natMax1_idem] at hstep
    have hguest : stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (Nat.max 1 c.toNat) (fun k => st.vm.pc + k)
        { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt (Nat.max 1 c.toNat : Nat), pc := st.vm.pc + 1 },
                  coldMidBlock := false } := by
      rw [stepPackedIr_hot hcu hpc hcold hopv]
      simp only [stepOpView, stepMacroFixed, IrOpView.slotSpan, Bool.false_and]
    rw [← hguest] at hstep
    have hp := hM.inv.proc
    refine ⟨_, _, ms, 0, hstep, .zero _, rfl, rfl, int64_sub_nat_toInt_exact _ _ (by omega), ⟨x64SimRel_of_regs hrel.1 rfl, ?_⟩, hat,
      hM.sameMem rfl rfl rfl rfl hp.ac hM.df hp.shstk rfl rfl rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h⟩
    rw [hrel.2]
    exact X64OpSim.cu_span_step st.vm.cu n (Nat.max 1 c.toNat)
  | window ws wr base mo span hws =>
    have h1 : opCuMax (.checkedWindow ws wr base mo span) = 1 := rfl
    rw [h1] at hrel
    exact one h1 (.inl rfl) (sim_checkedWindow (sys := sys) hws hopv hcu hpc hcold hM hrel hat) fun st' t e => by
      obtain ⟨⟨e1, rfl, -⟩, -⟩ := e
      exact ⟨e1, rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h⟩
  | frameLoad w d off hf hfit hx =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameLoad w d.val.toUInt8 off) bmax cuB w0 w1 false none).cb =
        emitX64FastFrameLoad b w d.val.toUInt8 (x64FrameDisp L.bias off) := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact one rfl (.inl rfl) (sim_fastFrameLoad hopv hg hfit hb (hF hf) hM hcu hpc hcold hrel hw wf ext hat) (mem (nd d).1 (nd d).2)
  | frameStoreReg w r off hr hf hfit hx =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameStoreReg w r off) bmax cuB w0 w1 false none).cb =
        emitX64FastFrameStoreReg b w r (x64FrameDisp L.bias off) := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact one rfl (.inl rfl) (sim_fastFrameStoreReg hr hopv hg hfit hb (hF hf) hM hcu hpc hcold hrel hw wf hlen ext hat) (mem na.1 na.2)
  | frameStoreImm w off imm hf hfit =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameStoreImm w off imm) bmax cuB w0 w1 false none).cb =
        emitX64FastFrameStoreImm b w (x64FrameDisp L.bias off) imm := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact one rfl (.inl rfl) (sim_fastFrameStoreImm hopv hg hfit hb (hF hf) hM hcu hpc hcold hrel hw wf hlen ext hat) (mem na.1 na.2)
  | load g hg' w d off delta ho hs =>
    exact one rfl (.inl rfl) (sim_fastWinLoad hopv hg hv (hW g hg').ptr ho hs hM hcu hpc hcold hrel hw wf ext hat) (mem (nd d).1 (nd d).2)
  | storeReg g hg' w r hr off delta ho hs hwr =>
    exact one rfl (.inl rfl) (sim_fastWinStoreReg hr hopv hg hv (hwr ▸ (hW g hg').ptr) ho hs hM hcu hpc hcold hrel hw wf hlen ext hat)
      (mem na.1 na.2)
  | storeImm g hg' w off delta imm ho hs hwr =>
    exact one rfl (.inl rfl) (sim_fastWinStoreImm hopv hg hv (hwr ▸ (hW g hg').ptr) ho hs hM hcu hpc hcold hrel hw wf hlen ext hat)
      (mem na.1 na.2)

/-- **The body of a guarded slice.** From behind the guards the guest takes every operation of the slice and the host is behind
    the last one. Only that one may write a window's base register. The windows `ks` whose base no operation writes are still held. -/
theorem guarded_run {T : FixedTargets} {B N : Nat} {S0 S1 : EmitState} (P : Placed cb offs tid T B N S0 S1)
    (X : BlockCtx ver ir L T bmax) (wf : X64RelaxFixupsWf cb) (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (hslot : ∀ g ∈ gs, g.winSlot = 0 ∨ g.winSlot = 1) {E : Nat} {s e : EmitState} {pc cu pcE cuE len : Nat}
    (h : Slots ir plan bmax w0 w1 (fun q op => q < E ∧ GuardedOp fast F xmm gs q op) s pc cu e pcE cuE len) (hp : pcE = E)
    (hE : cuE ≤ bmax) {ks : List WindowGuardPlan} (hks : ∀ g ∈ ks, g ∈ gs) :
    Walk B S0 s → Walk B e S1 →
    (∀ q, Strides ir pc q → q < E → ∀ g ∈ gs, scratches (ir.getSlot q) g = true → spillOf w0 w1 g = true) →
    (∀ q, Strides ir pc q → q + (ir.getSlot q).slotStride < E → ∀ g ∈ gs,
      (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
    (∀ q, Strides ir pc q → q < E → ∀ g ∈ ks, (ir.getSlot q).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
    ∀ (st : PackedIrState) (ms : X64Arch.MachineState),
    InGuard ver ir.cfg a.profile.feat env HL L top fast F w0 w1 gs (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs s.cb.bytes.size) (bmax - cu) pc st ms.1 → pc < E →
    ∃ (c m : Nat) (st1 st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st1 ∧ GPath ir sys m st1 st' ∧
      m + c + cu = cuE ∧
      StepN a.machine k ms mt ∧ InGuard ver ir.cfg a.profile.feat env HL L top fast F w0 w1 ks (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs e.cb.bytes.size) (bmax - cuE) E st' mt.1 := by
  induction h with
  | nil => subst hp; intro _ _ _ _ _ _ _ _ hlt; omega
  | @cons s e pc cu pcE cuE len hq hlt hr ih =>
    intro h0 h1 hsc hbase hkeep st ms A _
    obtain ⟨hqE, hop⟩ := hq
    obtain ⟨m1, m2, -⟩ := hop.meta
    have hle := hr.cu_le
    have hc : opCuMax (ir.getSlot pc) = (ir.getSlot pc).maxCu := rfl
    have ws : Walk B s (slotOut ir plan bmax w0 w1 pc cu s) := inferInstance
    have wr := (hr.walk B).trans h1
    have G := P.good_at h0 (ws.trans wr)
    have ext := P.ext_at (h0.trans ws) wr
    have hpc := A.pc
    subst hpc
    have hf := A.fund
    have hrel := A.rel
    have en : bmax - cu = bmax - (cu + opCuMax (ir.getSlot st.vm.pc)) + opCuMax (ir.getSlot st.vm.pc) := by omega
    rw [en] at hf hrel
    obtain ⟨c, st', mt, k, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := guarded_host (sys := sys) (plan := plan) (bmax := bmax) (cuB := cu)
      (tk := s.toEmitTasks) (b := s.cb) hop X.gaps X.ver (by
        have : s.targets = T := h0.targets.trans P.targets
        show s.targets.frameBias = _; rw [this]; exact X.bias) X.le hlen A.valid A.cold hlt hf hrel A.mem A.frame A.wins G.wf wf ext A.at_
    have hcu0 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega
    have hcost := (guarded_next hop X.gaps hcu0 hlt A.cold t1).2.1
    have hcont : stepPackedIr ir sys st = .cont st' ∨ ∃ d sh, stepPackedIr ir sys st = .contSpan d st' sh :=
      t1.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩
    have hl := guarded_spares (sys := sys) hop X.gaps A.valid (by
      rw [Int64.le_iff_toInt_le]; show ¬ st.vm.cu.toInt ≤ 0; omega) hlt A.cold hcont
    have hv : PackedIrStateValid st' := by
      have hp := stepPackedIr_preserves_valid ir sys (st' := st') A.valid
      rcases hcont with h | ⟨_, _, h⟩
      · exact hp.1 h
      · exact (hp.2.1 _ _ h).1
    have hF : fast = true → FramePos F st' := fun hq =>
      framePos_of A.mem t8 (stepPackedIr_r10 X.wf A.cold (guarded_r10 hop) hcont) (A.frame hq)
    have B' : ∀ gs' : List WindowGuardPlan, (∀ g ∈ gs', g ∈ gs ∧ (ir.getSlot st.vm.pc).defRegMask &&& IrOpView.regBit g.baseReg = 0) →
        InGuard ver ir.cfg a.profile.feat env HL L top fast F w0 w1 gs' (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs (slotOut ir plan bmax w0 w1 st.vm.pc cu s).cb.bytes.size)
          (bmax - (cu + opCuMax (ir.getSlot st.vm.pc))) (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) st' mt.1 := fun gs' h' =>
      ⟨t3, t4, hv, by rw [t5]; omega, t6, t7, t8, hF, fun g hg => (A.wins g (h' g hg).1).step (hslot g (h' g hg).1)
        (hsc _ (.refl _) hqE g (h' g hg).1) t9 hl (h' g hg).2⟩
    cases hr with
    | nil => subst hp; exact ⟨c, 0, st', st', mt, k, t1, .refl _, by omega, t2, B' ks fun g hg => ⟨hks g hg, hkeep _ (.refl _) hqE g hg⟩⟩
    | cons hq' hlt' hr' =>
      have hstep : ∀ {q : Nat}, Strides ir (st.vm.pc + (ir.getSlot st.vm.pc).slotSpan) q → Strides ir st.vm.pc q := fun h =>
        .step (m1 ▸ h)
      obtain ⟨c', m', st1, st'', mt', k', u1, u2, u5, u3, u4⟩ := ih hp hE (h0.trans ws) h1 (fun q hq => hsc q (hstep hq))
        (fun q hq => hbase q (hstep hq)) (fun q hq => hkeep q (hstep hq)) st' mt (B' gs fun g hg => ⟨hg, hbase _ (.refl _) (by rw [m1]; exact hq'.1) g hg⟩) hq'.1
      exact ⟨c, _, st', st'', mt', _, t1, .step u1 u2, by omega, t2.trans u3, u4⟩

end Step

#trjitt_verify_axioms sliceOp_guarded
#trjitt_verify_axioms guarded_spares
#trjitt_verify_axioms guarded_next
#trjitt_verify_axioms Holds.step
#trjitt_verify_axioms guarded_host
#trjitt_verify_axioms guarded_run

end Trjitt.Backend.X64BlockRun
