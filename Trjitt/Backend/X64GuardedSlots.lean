import Trjitt.Backend.X64OpSimRegMacro
import Trjitt.Backend.X64ForkSlots
import Trjitt.Backend.X64QuotSlot
import Trjitt.Backend.X64BlockRun
import Trjitt.Backend.X64OpSimWinGuard
import Trjitt.Backend.X64OpSimWinMacro
import Trjitt.Backend.X64WindowCache

/-!
# The operations behind a slice's window guards

Behind the guards every window register holds the host pointer of its window (`Holds`). `guarded_host` simulates one operation of
the slice: arithmetic, frame accesses and the accesses through the windows. The windows stay held, as long as the operation
does not write their base register. Nothing in it can halt. `body_run` (`X64CertRun`) is the whole slice.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64QuotSlot (QuotSlot quot_took quot_host)
open Trjitt.Backend.X64OpSimMacro (sliceOp_macro ForkSlot fork_took fork_emitX64Op)
open Trjitt.Backend.X64OpSimWinMacro (sim_winLoadPair sim_winStorePair)
open Trjitt.Backend.X64ColdMacro (Windowless Cacheless pair_took storePair_took)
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
inductive GuardedOp (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Prop
  | alu {op : IrOpView} (h : AluSlot op) (hs : ∀ src, aluSrc op = some src → src.toNat < 11) :
      GuardedOp ir fast F xmm gs pc op
  | nop (c : UInt8) : GuardedOp ir fast F xmm gs pc (.nop c)
  | fusedOp {op : IrOpView} (h : MacroSlot op) : GuardedOp ir fast F xmm gs pc op
  | fork {op : IrOpView} (h : ForkSlot op) : GuardedOp ir fast F xmm gs pc op
  | quot {op : IrOpView} (h : QuotSlot op) : GuardedOp ir fast F xmm gs pc op
  | window (ws : UInt8) (wr : Bool) (base : Sbpf.Reg) (mo : Int32) (span : UInt32) (hws : ws = 0 ∨ ws = 1) :
      GuardedOp ir fast F xmm gs pc (.checkedWindow ws wr base mo span)
  | frameLoad (w : MemWidth) (d : Fin 10) (off : Int16) (hf : fast = true) (hfit : frameFits F w off = true)
      (hx : FrameHome xmm pc (.fastFrameLoad w d.val.toUInt8 off)) :
      GuardedOp ir fast F xmm gs pc (.fastFrameLoad w d.val.toUInt8 off)
  | frameStoreReg (w : MemWidth) (r : Sbpf.Reg) (off : Int16) (hr : r.toNat < 11) (hf : fast = true)
      (hfit : frameFits F w off = true) (hx : FrameHome xmm pc (.fastFrameStoreReg w r off)) :
      GuardedOp ir fast F xmm gs pc (.fastFrameStoreReg w r off)
  | frameStoreImm (w : MemWidth) (off : Int16) (imm : Int32) (hf : fast = true) (hfit : frameFits F w off = true) :
      GuardedOp ir fast F xmm gs pc (.fastFrameStoreImm w off imm)
  | load (g : WindowGuardPlan) (hg : g ∈ gs) (w : MemWidth) (d : Fin 10) (off : Int16) (delta : UInt16)
      (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt) (hs : delta.toNat + w.bytes.toNat ≤ g.span.toNat) :
      GuardedOp ir fast F xmm gs pc (.fastWinLoad g.winSlot w d.val.toUInt8 g.baseReg off delta)
  | storeReg (g : WindowGuardPlan) (hg : g ∈ gs) (w : MemWidth) (r : Sbpf.Reg) (hr : r.toNat < 11) (off : Int16)
      (delta : UInt16) (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt)
      (hs : delta.toNat + w.bytes.toNat ≤ g.span.toNat) (hw : g.writable = true) :
      GuardedOp ir fast F xmm gs pc (.fastWinStoreReg g.winSlot w g.baseReg r off delta)
  | storeImm (g : WindowGuardPlan) (hg : g ∈ gs) (w : MemWidth) (off : Int16) (delta : UInt16) (imm : Int32)
      (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt) (hs : delta.toNat + w.bytes.toNat ≤ g.span.toNat)
      (hw : g.writable = true) : GuardedOp ir fast F xmm gs pc (.fastWinStoreImm g.winSlot w g.baseReg off delta imm)
  /-- Two loads of neighbouring words, in a program that caches no window: base and offset are in the slot behind. -/
  | pair (hn : Windowless ir) (g : WindowGuardPlan) (hg : g ∈ gs) (d1 d2 : Fin 10) (r3 ws t : UInt8) (a0 a1 : UInt32) (off : Int16)
      (delta : UInt16) (hin : ir.getSlot (pc + 1) = .fastWinLoad ws .b8 t g.baseReg off delta)
      (ho : g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) (hs : a0.toNat + 16 ≤ g.span.toNat) (hd : a0.toNat < 2 ^ 16) :
      GuardedOp ir fast F xmm gs pc (.macroOp .winLoadPair64 2 2 2 g.winSlot d1.val.toUInt8 d2.val.toUInt8 r3 a0 a1)
  /-- Two stores of neighbouring words, in such a program. -/
  | storePair (hn : Windowless ir) (g : WindowGuardPlan) (hg : g ∈ gs) (r1 r2 : Sbpf.Reg) (h1 : r1.toNat < 11) (h2 : r2.toNat < 11) (r3 ws t : UInt8)
      (a0 a1 : UInt32) (off : Int16) (delta : UInt16) (hin : ir.getSlot (pc + 1) = .fastWinStoreReg ws .b8 g.baseReg t off delta)
      (ho : g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) (hs : a0.toNat + 16 ≤ g.span.toNat) (hd : a0.toNat < 2 ^ 16)
      (hlow : (Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) (hw : g.writable = true) :
      GuardedOp ir fast F xmm gs pc (.macroOp .winStorePair64 2 2 2 g.winSlot r1 r2 r3 a0 a1)

/-- No pair, which an unguarded copy has to take apart. -/
def Pairless : IrOpView → Prop
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => False
  | _ => True

section Ops
variable {ir : PackedIrProg} {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {pc : Nat} {op : IrOpView}

theorem GuardedOp.meta (h : GuardedOp ir fast F xmm gs pc op) : op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu ∧ Falls op := by
  cases h with
  | alu h _ => cases h <;> exact ⟨rfl, Nat.le_of_ble_eq_true rfl, trivial⟩
  | fusedOp h => exact ⟨by cases h <;> rfl, macro_cost h, by cases h <;> trivial⟩
  | fork h | quot h => exact ⟨h.meta.1, h.meta.2, by cases h <;> trivial⟩
  | nop c =>
    refine ⟨rfl, ?_, trivial⟩
    show 1 ≤ if c == 0 then 1 else c.toNat
    split
    · exact Nat.le_refl _
    · rename_i h
      have : c.toNat ≠ 0 := fun e => h (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      omega
  | pair | storePair => exact ⟨rfl, Nat.le_of_ble_eq_true rfl, trivial⟩
  | _ => exact ⟨rfl, Nat.le_refl 1, trivial⟩

/-- Such an operation is emitted by `emitX64Op`, whichever arm of the slice loop it takes. -/
theorem sliceOp_guarded {env : SliceEnv} {pc cu : Nat} (s : EmitState) (hlt : pc < env.endPc)
    (hslow : env.forceSlowWin = false) (h : GuardedOp ir fast F env.xmm gs pc (ir.getSlot pc)) :
    sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc (ir.getSlot pc) env.paid cu env.win0Spilled env.win1Spilled false none := by
  generalize hop : ir.getSlot pc = op at h
  have block : BlockOp fast F env.xmm pc op → sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc op env.paid cu env.win0Spilled env.win1Spilled false none := fun hb => by
    rw [← hop] at hb ⊢; exact sliceOp_block (cu := cu) s hlt hslow hb
  cases h with
  | alu h hs => exact block (.run (.alu h hs) (by cases h <;> trivial))
  | frameLoad w d off hf hfit hx => exact block (.run (.frameLoad w d off hf hfit) hx)
  | frameStoreReg w r off hr hf hfit hx => exact block (.run (.frameStoreReg w r off hr hf hfit) hx)
  | frameStoreImm w off imm hf hfit => exact block (.run (.frameStoreImm w off imm hf hfit) trivial)
  | fusedOp h | fork h | quot h =>
    clear block
    rcases s with ⟨tk, b⟩
    cases h <;> rw [sliceOp_macro hlt hop, hslow]
  | pair | storePair =>
    clear block
    rcases s with ⟨tk, b⟩
    rw [sliceOp_macro hlt hop, hslow]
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

theorem or_and_zero {a b c : UInt16} (h : (a ||| b) &&& c = 0) : a &&& c = 0 ∧ b &&& c = 0 := by
  have h' : (a.toBitVec ||| b.toBitVec) &&& c.toBitVec = 0#16 := congrArg UInt16.toBitVec h
  constructor <;> apply UInt16.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have k := congrArg (fun x => x.getLsbD i) h' <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, UInt16.toBitVec_and] at k ⊢ <;>
    revert k <;> cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> simp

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
theorem guarded_spares {sys : SyscallHandler} {st st' : PackedIrState}
    (hop : GuardedOp ir fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false)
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
  | fusedOp hm =>
    obtain ⟨c, hc⟩ : ∃ c, (stepOpView ir sys op st false = .cont st' ∧ c = 1) ∨ ∃ sh, stepOpView ir sys op st false = .contSpan (c - 1) st' sh ∧ 1 < c := by
      have eq : ({ st with coldMidBlock := false } : PackedIrState) = st := by rw [← hcold]
      rw [eq] at h
      rcases h with h | ⟨d, sh, h⟩
      · exact ⟨1, .inl ⟨h, rfl⟩⟩
      · obtain ⟨d', v, -, h2⟩ := macro_guest hm ir sys st
        have hd : 1 ≤ d := by
          rw [h2] at h; unfold stepMacroFixed stepMacroCond at h; dsimp only at h
          (repeat' split at h) <;> first | (cases h; done) | (injection h with e1; omega)
        exact ⟨d + 1, .inr ⟨sh, by rw [Nat.add_sub_cancel]; exact h, by omega⟩⟩
    obtain ⟨-, d, v, h1, rfl⟩ := macro_took hm hc
    have := spares_wrote (st := st) (d := d) (v := v) (next := st.vm.pc + op.slotSpan) (c := st.coldMidBlock) (cu := st.vm.cu - Int64.ofInt (opCuMax op : Int)) h1
    exact this
  | fork hm =>
    obtain ⟨cu, d, v, h1, rfl⟩ := fork_took hm h
    exact spares_wrote h1
  | quot hm =>
    obtain ⟨cu, d, v, h1, rfl⟩ := quot_took hm h
    exact spares_wrote h1
  | pair hn g hg' d1 d2 r3 ws t a0 a1 off delta hin =>
    obtain ⟨v1, v2, rfl, -⟩ := pair_took h
    refine ⟨extMemLayoutEq_refl _, fun r hr => ?_⟩
    have hd := (by decide : ∀ d : Fin 10, (d.val.toUInt8 : Sbpf.Reg).toNat < 11)
    have h1 : IrOpView.regBit d1.val.toUInt8 &&& IrOpView.regBit r = 0 ∧ IrOpView.regBit d2.val.toUInt8 &&& IrOpView.regBit r = 0 := or_and_zero hr
    show (((st.vm.setReg _ v1).setReg _ v2)).getReg r = _
    rw [vmState_getReg_setReg_ne _ _ _ _ (Ne.symm (regBit_ne (hd d2) h1.2)), vmState_getReg_setReg_ne _ _ _ _ (Ne.symm (regBit_ne (hd d1) h1.1))]
  | storePair =>
    obtain ⟨m', hm, rfl, -⟩ := storePair_took h
    exact ⟨hm, fun _ _ => rfl⟩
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

/-- Such an operation goes on to the slot behind it. -/
theorem guarded_next {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat}
    (hop : GuardedOp ir fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') :
    st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧ st'.coldMidBlock = false := by
  unfold Took at h
  rw [stepPackedIr_hot hcu hpc hcold rfl] at h
  generalize ir.getSlot st.vm.pc = op at hop h ⊢
  cases hop with
  | alu ha _ =>
    cases ha <;> rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView] at h <;> (try split at h) <;>
      first
        | (cases h; exact ⟨rfl, rfl⟩)
        | cases h
  | fusedOp hm =>
    have eq : ({ st with coldMidBlock := false } : PackedIrState) = st := by rw [← hcold]
    rw [eq] at h
    obtain ⟨rfl, d, v, -, rfl⟩ := macro_took hm h
    exact ⟨rfl, hcold⟩
  | fork hm =>
    obtain ⟨cu, d, v, -, rfl⟩ := fork_took hm (h.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩)
    exact ⟨rfl, rfl⟩
  | quot hm =>
    obtain ⟨cu, d, v, -, rfl⟩ := quot_took hm (h.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩)
    exact ⟨rfl, rfl⟩
  | pair hn g hg' d1 d2 r3 ws t a0 a1 off delta hin =>
    obtain ⟨v1, v2, rfl, -⟩ := pair_took (h.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩)
    exact ⟨rfl, rfl⟩
  | storePair =>
    obtain ⟨m', -, rfl, -⟩ := storePair_took (h.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩)
    exact ⟨rfl, rfl⟩
  | nop k =>
    simp only [stepOpView, stepMacroFixed, stepMacroCond] at h
    rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> (repeat' split at h) <;>
      first
        | (injection h with e; subst e; exact ⟨rfl, rfl⟩)
        | (injection h with _ e; subst e; exact ⟨rfl, rfl⟩)
        | cases h
  | window ws wr base mo span hws =>
    rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView] at h <;> cases h
    rcases hws with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | load g hg' w d off delta | storeReg g hg' w r hr off delta | storeImm g hg' w off delta imm =>
    rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView, hg, Bool.false_eq_true, ↓reduceIte] at h <;> split at h <;>
      first
        | (cases h; exact ⟨rfl, rfl⟩)
        | cases h
  | _ =>
    rcases h with ⟨h, rfl⟩ | ⟨_, h, _⟩ <;> simp only [stepOpView] at h <;> split at h <;>
      first
        | (cases h; exact ⟨rfl, rfl⟩)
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
  (∀ i : Fin 16, xmmLo t i = xmmLo s i) ∧ ((opClobbersWinRegs op).1 = false → t.cpu.gpr.get rdx = s.cpu.gpr.get rdx) ∧
  ((opClobbersWinRegs op).2 = false → t.cpu.gpr.get rcx = s.cpu.gpr.get rcx) ∧
  (w0 = true → s.cpu.gpr.get rdx = xmmLo s 5 → t.cpu.gpr.get rdx = xmmLo t 5) ∧
  (w1 = true → s.cpu.gpr.get rcx = xmmLo s 6 → t.cpu.gpr.get rcx = xmmLo t 6)

theorem winRegs_keep {op : IrOpView} {w0 w1 : Bool} {s t : State} {rs : List X64Reg} (hv : t.cpu.vec = s.cpu.vec)
    (hk : X64StoreFault.Keep rs s.cpu.gpr t.cpu.gpr) (h1 : rdx ∉ rs) (h2 : rcx ∉ rs) : WinRegs op w0 w1 s t := by
  have hx : ∀ i, xmmLo t i = xmmLo s i := fun i => by unfold xmmLo; rw [hv]
  exact ⟨hx, fun _ => hk _ h1, fun _ => hk _ h2, fun _ h => by rw [hk _ h1, hx]; exact h, fun _ h => by rw [hk _ h2, hx]; exact h⟩

/-- A held window survives widening of the host layout. -/
theorem Holds.wider {HL HL' : HostLayout} {w0 w1 : Bool} {g : WindowGuardPlan} {st : PackedIrState} {s : State}
    (h : Holds HL w0 w1 g st s) (hw : HL.Wider HL') : Holds HL' w0 w1 g st s :=
  ⟨⟨h.ptr.1, h.ptr.2.wider hw⟩, h.home⟩

/-- A held window stays held over an operation that leaves its base register alone. -/
theorem Holds.step {HL : HostLayout} {w0 w1 : Bool} {g : WindowGuardPlan} {st st' : PackedIrState} {s t : State} {op : IrOpView}
    (h : Holds HL w0 w1 g st s) (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (hsc : scratches op g = true → spillOf w0 w1 g = true)
    (hr : WinRegs op w0 w1 s t) (hl : Spares op st st') (hb : op.defRegMask &&& IrOpView.regBit g.baseReg = 0) :
    Holds HL w0 w1 g st' t := by
  obtain ⟨hp, hh⟩ := h
  obtain ⟨hx, r0, r1, m0, m1⟩ := hr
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

section Step
variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler} {cb : CodeBuf} {offs : Array UInt32}
  {tid : UInt32} {L : X64Site} {top F : Nat} {fast : Bool} {st : PackedIrState} {ms : X64Arch.MachineState}
  {ir : PackedIrProg} {plan : MachPlan} {paid n : Int} {cuB : Nat} {w0 w1 : Bool} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan}
  {HL : HostLayout}

theorem guarded_r10 {pc : Nat} {op : IrOpView} (h : GuardedOp ir fast F xmm gs pc op) : movesR10 op = false := by
  cases h with
  | alu h hs => exact (RunOp.alu (fast := fast) (F := F) h hs).r10
  | fusedOp h | fork h | quot h => cases h <;> rfl
  | _ => rfl

/-- **One operation on the host.** It needs no host call and cannot fail: the windows were checked. The guest pays `opCuMax` units
    or, for a macro priced by its verdict, less. -/
theorem guarded_host {tk : EmitTasks} {b : CodeBuf} (hop : GuardedOp ir fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc))
    (hg : ir.cfg.enableStackFrameGaps = false) (hver : ir.version = ver) (hbias : tk.targets.frameBias = L.bias)
    (hb : L.bias ≤ 3968) (hlen : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len)
    (hv : PackedIrStateValid st) (hca : Cacheless ir st) (hcold : st.coldMidBlock = false) (hpc : st.vm.pc < ir.numSlots)
    (hfund : (opCuMax (ir.getSlot st.vm.pc) : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + opCuMax (ir.getSlot st.vm.pc)))
    (hM : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hF : fast = true → FramePos F st)
    (hW : ∀ g ∈ gs, Holds HL w0 w1 g st ms.1) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none).cb cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ (c : Nat) (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys c st st' ∧ StepN a.machine k ms mt ∧
      st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧ st'.coldMidBlock = false ∧
      st.vm.cu.toInt - opCuMax (ir.getSlot st.vm.pc) ≤ st'.vm.cu.toInt ∧ X64Boundary mt.1 st' n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none).cb.bytes.size) mt.1 ∧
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
        st'.vm.pc = st.vm.pc + op.slotSpan ∧ st'.coldMidBlock = false ∧ st.vm.cu.toInt - opCuMax op ≤ st'.vm.cu.toInt ∧
        X64Boundary mt.1 st' n ∧ X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 off' mt.1 ∧
        MemInv ir.version ir.cfg a.profile.feat env HL L top st' mt.1 ∧ WinRegs op w0 w1 ms.1 mt.1 := by
    rintro E off' h1 - ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ hE
    obtain ⟨e1, e2⟩ := hE _ _ g9
    refine ⟨1, st', mt, k, .inl ⟨g1, rfl⟩, g6, g2, g5, ?_, g7, g8, e1, e2⟩
    rw [g3, h1]; exact Int.le_of_eq (cu_pred_toInt (by omega)).symm
  have mem : ∀ {rs : List X64Reg}, rdx ∉ rs → rcx ∉ rs → ∀ st' t, MemEff ir.version ir.cfg a.profile.feat env HL L top rs policy st ms.1 st' t →
      MemInv ir.version ir.cfg a.profile.feat env HL L top st' t ∧ WinRegs op w0 w1 ms.1 t := fun h1 h2 st' t e =>
    ⟨e.1, winRegs_keep e.2.2 e.2.1 h1 h2⟩
  have nd : ∀ d : Fin 10, rdx ∉ [hostReg d] ∧ rcx ∉ [hostReg d] := by decide
  have na : rdx ∉ [rax] ∧ rcx ∉ [rax] := by decide
  cases hop with
  | alu h hs =>
    have h1 : opCuMax op = 1 := by cases h <;> rfl
    rw [h1] at hrel
    exact one h1 (.inr rfl) (alu_emitX64Op a env.code.base (sys := sys) h hcu hpc hcold hopv (fun src he => srcOk_of hM (hs src he))
      hrel hw wf ext hat) fun st' t e => ⟨memInv_quiet e.quiet hM, fun i => xmmLo_of_vec e.quiet.vec i, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩
  | fusedOp h =>
    rw [← hopv] at h ext hfund hrel
    obtain ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9, g10, g11⟩ := macro_emitX64Op a env.code.base (sys := sys) (b := b) (tk := tk) h hcu hpc hcold
      (srcOk_of hM (by decide)) (by omega) hrel hw wf ext hat
    rw [hopv] at g1 g2 g3 g8 hfund
    refine ⟨_, st', mt, k, g1, g6, g2, g5, ?_, g7, g8, memInv_quiet g9 hM, fun i => xmmLo_of_vec g9.vec i, fun _ => g10, fun _ => g11, fun _ h => ?_, fun _ h => ?_⟩
    · rw [g3]; exact Int.le_of_eq (int64_sub_nat_toInt_exact _ _ (by omega)).symm
    · rw [g10, h]; unfold xmmLo; rw [g9.vec]
    · rw [g11, h]; unfold xmmLo; rw [g9.vec]
  | fork h =>
    rw [← hopv] at h ext hfund hrel
    obtain ⟨c, hc, st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9, g10, g11⟩ := fork_emitX64Op a env.code.base (sys := sys) (b := b) (tk := tk) h hcu hpc
      hcold (by omega) hrel hw wf ext hat
    rw [hopv] at g2 g8 hfund hc
    refine ⟨c, st', mt, k, g1, g6, g2, g5, ?_, g7, g8, memInv_quiet g9 hM, fun i => xmmLo_of_vec g9.vec i, fun _ => g10, fun _ => g11, fun _ h => ?_, fun _ h => ?_⟩
    · rw [g3, int64_sub_nat_toInt_exact _ _ (by omega)]; omega
    · rw [g10, h]; unfold xmmLo; rw [g9.vec]
    · rw [g11, h]; unfold xmmLo; rw [g9.vec]
  | quot h =>
    rw [← hopv] at h ext hfund hrel
    obtain ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9, g10, g11⟩ := quot_host a env.code.base (sys := sys) (b := b) (tk := tk) h hcu hpc hcold
      (srcOk_of hM (by decide)) (by omega) hrel hw wf ext hat
    rw [hopv] at g1 g2 g3 g8 hfund h
    refine ⟨_, st', mt, k, g1, g6, g2, g5, ?_, g7, g8, memInv_quiet g9 hM, fun i => xmmLo_of_vec g9.vec i, fun hc => ?_, fun _ => g10, fun hw0 h => ?_, fun _ h => ?_⟩
    · rw [g3]; exact Int.le_of_eq (int64_sub_nat_toInt_exact _ _ (by omega)).symm
    · cases h <;> cases hc
    · have e : xmmLo mt.1 5 = xmmLo ms.1 5 := by unfold xmmLo; rw [g9.vec]
      rcases g11 hw0 with e1 | e1
      · rw [e1, h, e]
      · rw [e1, e]
    · rw [g10, h]; unfold xmmLo; rw [g9.vec]
  | pair hn g hg' d1 d2 r3 ws t a0 a1 off delta hin ho hs hd =>
    have hc : opCuMax (.macroOp .winLoadPair64 2 2 2 g.winSlot d1.val.toUInt8 d2.val.toUInt8 r3 a0 a1) = 2 := rfl
    rw [hc] at hfund hrel ⊢
    obtain ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ := sim_winLoadPair (sys := sys) (plan := plan) (tk := tk) (paid := paid) (cuB := cuB) (w0 := w0) (w1 := w1)
      (redirect := none) (a := a) (wf := ⟨g.baseReg, g.minOff, g.span, g.writable⟩) (wr := g.writable) hopv hin hg hv
      ⟨fun lw e => (by rw [hca.getWin hn] at e; cases e), (hW g hg').ptr⟩ ho hs hd hM hcu hpc hcold (by omega) hrel hw wf ext hat
    have k0 : ∀ d : Fin 10, rdx ≠ hostReg d ∧ rcx ≠ hostReg d := by decide
    have k1 : rdx ∉ [hostReg d1, hostReg d2] ∧ rcx ∉ [hostReg d1, hostReg d2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨(k0 d1).1, (k0 d2).1⟩, (k0 d1).2, (k0 d2).2⟩
    obtain ⟨m1, m2⟩ := mem k1.1 k1.2 _ _ g9
    refine ⟨_, st', mt, k, g1, g6, g2, g5, ?_, g7, g8, m1, m2⟩
    rw [g3]; exact Int.le_of_eq (int64_sub_nat_toInt_exact _ _ (by omega)).symm
  | storePair hn g hg' r1 r2 h1 h2 r3 ws t a0 a1 off delta hin ho hs hd hlow hwr =>
    have hc : opCuMax (.macroOp .winStorePair64 2 2 2 g.winSlot r1 r2 r3 a0 a1) = 2 := rfl
    rw [hc] at hfund hrel ⊢
    obtain ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ := sim_winStorePair (sys := sys) (plan := plan) (tk := tk) (paid := paid) (cuB := cuB) (w0 := w0) (w1 := w1)
      (redirect := none) (a := a) (wf := ⟨g.baseReg, g.minOff, g.span, g.writable⟩) (off1 := Int16.ofInt (off.toInt - 8)) h1 h2 hopv hin hg hv
      ⟨fun lw e => (by rw [hca.getWin hn] at e; cases e), hwr ▸ (hW g hg').ptr⟩ hwr (by rw [hlow]; omega) (by rw [hlow]; show g.minOff.toInt + _ = _; omega) hs hd hM hcu hpc hcold
      (by omega) hrel hw wf hlen ext hat
    obtain ⟨m1, m2⟩ := mem na.1 na.2 _ _ g9
    refine ⟨_, st', mt, k, g1, g6, g2, g5, ?_, g7, g8, m1, m2⟩
    rw [g3]; exact Int.le_of_eq (int64_sub_nat_toInt_exact _ _ (by omega)).symm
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
    refine ⟨_, _, ms, 0, hstep, .zero _, rfl, rfl, Int.le_of_eq (int64_sub_nat_toInt_exact _ _ (by omega)).symm, ⟨x64SimRel_of_regs hrel.1 rfl, ?_⟩, hat,
      hM.sameMem rfl rfl rfl rfl hp.ac hM.df hp.shstk rfl rfl rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h⟩
    rw [hrel.2]
    exact cu_debit_steps st.vm.cu n (Nat.max 1 c.toNat)
  | window ws wr base mo span hws =>
    have h1 : opCuMax (.checkedWindow ws wr base mo span) = 1 := rfl
    rw [h1] at hrel
    exact one h1 (.inl rfl) (sim_checkedWindow (sys := sys) hws hopv hcu hpc hcold hM hrel hat) fun st' t e => by
      obtain ⟨⟨e1, rfl, -⟩, -⟩ := e
      exact ⟨e1, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h⟩
  | frameLoad w d off hf hfit hx =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameLoad w d.val.toUInt8 off) paid cuB w0 w1 false none).cb =
        emitX64FastFrameLoad b w d.val.toUInt8 (x64FrameDisp L.bias off) := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact one rfl (.inl rfl) (sim_fastFrameLoad hopv hg hfit hb (hF hf) hM hcu hpc hcold hrel hw wf ext hat) (mem (nd d).1 (nd d).2)
  | frameStoreReg w r off hr hf hfit hx =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameStoreReg w r off) paid cuB w0 w1 false none).cb =
        emitX64FastFrameStoreReg b w r (x64FrameDisp L.bias off) := by rw [← hbias]; rfl
    rw [e] at ext ⊢
    exact one rfl (.inl rfl) (sim_fastFrameStoreReg hr hopv hg hfit hb (hF hf) hM hcu hpc hcold hrel hw wf hlen ext hat) (mem na.1 na.2)
  | frameStoreImm w off imm hf hfit =>
    have e : (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (.fastFrameStoreImm w off imm) paid cuB w0 w1 false none).cb =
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

end Step

#trjitt_verify_axioms sliceOp_guarded
#trjitt_verify_axioms guarded_spares
#trjitt_verify_axioms guarded_next
#trjitt_verify_axioms Holds.step
#trjitt_verify_axioms guarded_host

end Trjitt.Backend.X64BlockRun
