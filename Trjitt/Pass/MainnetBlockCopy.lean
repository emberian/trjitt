/-
  Trjitt.Pass.MainnetBlockCopy
  Dual-Window Coalesced Range-Check Elimination, Interleaved Single-Scratch 128-Bit
  `LDP`/`STP` Struct-Copy Fusion, 3-Operand `LEA`, and Branchless Rust `bool` `CSET`
  with data-dependent consensus CU metering — the three dominant bytecode idioms of
  deployed Solana mainnet programs.

  1. **Dual-window RCE (`dualWindowedRce`, `dualWindowedRce_sound`).** LLVM inlines
     `Pubkey` / struct copies as `ldxdw rT, [src + o]; stxdw [dst + o], rT; ...`. A single
     cached window ping-pongs between `src` and `dst` on every access; `DualIrProg` carries
     two independent verified `LiveWindow` slots so both base registers stay validated
     across the whole interleaved chain.
  2. **Interleaved single-scratch `LDP + STP` copy.** The 4-instruction sBPF chain
     `ldxdw rT,[s+o]; stxdw [d+o],rT; ldxdw rT,[s+o+8]; stxdw [d+o+8],rT` is realized by
     `LDP xTmp, xT, [xS, #o]; STP xTmp, xT, [xD, #o]` over unmodified `LNSym`, under the
     exact aliasing condition `[d, d+8) ∩ [s+8, s+16) = ∅`, both at the native memory level
     and at the 4-region sBPF `GuestMem` level.
  3. **`LEA` and `bool` materialization.** `mov64 rD, rS; add64 rD, imm` becomes one
     `ADD/SUB Xd, Xn, #imm12`; `mov64 rD, 1; jcc +1; mov64 rD, 0` becomes the branchless
     `CMP; CSINC Xd, XZR, XZR, ¬cond; CSINC xCu, xCu, xCu, ¬cond` with the exact
     `2`-vs-`3` CU charge selected without a branch.

  Every pass is a single `O(N)` sweep over `Array`s. Zero `sorry`, zero `bv_decide`,
  zero `native_decide`; every theorem is gated by `#trjitt_verify_axioms`.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.Ir
import Trjitt.Pass.WindowedRce
import Trjitt.Pass.Pipeline
import Trjitt.Tactics.PassSim
import Trjitt.Tactics.LnsymSim
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Emit.Arm64Encoder
import Trjitt.Emit.Arm64
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.X64Step

namespace Trjitt.Pass.MainnetBlockCopy

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.WindowedRce
open Trjitt.Tactics.PassSim
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step

/-! ## 1. Generic `RceSlotRel` Step Bisimulation

`RceSlotRel` relates a fast windowed op to the canonical sBPF op it replaces. Any two
programs related slot-wise by `RceSlotRel` step identically on `VmState`, regardless of how
the windowed ops were placed. -/

/-- Any two `IrProg`s with equal metadata whose op arrays are related slot-wise by
    `RceSlotRel` execute identically on `VmState` (`SameVmStep`). -/
theorem sameVmStep_of_rceSlotRel {prog1 prog2 : IrProg} (sys : SyscallHandler)
    (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    (hrel : ∀ i : Nat, RceSlotRel prog1.ops[i]! prog2.ops[i]!) :
    SameVmStep prog1 prog2 sys := by
  have hnone : ∀ pc : Nat, prog1.ops[pc]!.isNone = prog2.ops[pc]!.isNone :=
    fun pc => (hrel pc).isNone_eq
  intro st1 st2 hv1 hv2 hvm
  have hr : RceSlotRel prog1.ops[st1.vm.pc]! prog2.ops[st1.vm.pc]! := hrel st1.vm.pc
  generalize h1 : prog1.ops[st1.vm.pc]! = o1 at hr
  generalize h2 : prog2.ops[st1.vm.pc]! = o2 at hr
  cases hr with
  | refl _ =>
    exact stepIr_same_op_eq sys hver hslots hnone hv1 hv2 hvm (by rw [← hvm, h1, h2])
  | checkedLoad base' minOff span wr w dst base off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog2.numSlots
      · simp [hcu, hpc, hslots]
      · simp only [hcu, hpc, hslots, ↓reduceIte, h1, h2]
        have hvw : ∀ lw, checkWindow vm1.mem base' (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base') minOff span wr = some lw →
            WinValid { vm1 with cu := vm1.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base' minOff span wr hlw
        trjitt_ir_sim
  | checkedStoreReg base' minOff span wr w base src off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog2.numSlots
      · simp [hcu, hpc, hslots]
      · simp only [hcu, hpc, hslots, ↓reduceIte, h1, h2]
        have hvw : ∀ lw, checkWindow vm1.mem base' (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base') minOff span wr = some lw →
            WinValid { vm1 with cu := vm1.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base' minOff span wr hlw
        trjitt_ir_sim
  | checkedStoreImm base' minOff span wr w base off imm =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog2.numSlots
      · simp [hcu, hpc, hslots]
      · simp only [hcu, hpc, hslots, ↓reduceIte, h1, h2]
        have hvw : ∀ lw, checkWindow vm1.mem base' (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base') minOff span wr = some lw →
            WinValid { vm1 with cu := vm1.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base' minOff span wr hlw
        trjitt_ir_sim
  | fastLoad w dst base off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog2.numSlots
      · simp [hcu, hpc, hslots]
      · simp only [hcu, hpc, hslots, ↓reduceIte, h1, h2]
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        trjitt_ir_sim
  | fastStoreReg w base src off =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog2.numSlots
      · simp [hcu, hpc, hslots]
      · simp only [hcu, hpc, hslots, ↓reduceIte, h1, h2]
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        trjitt_ir_sim
  | fastStoreImm w base off imm =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog2.numSlots
      · simp [hcu, hpc, hslots]
      · simp only [hcu, hpc, hslots, ↓reduceIte, h1, h2]
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        trjitt_ir_sim

/-! ## 2. Dual-Window IR (`DualIrProg`, `DualIrState`, `stepDual`, `runDualFuel`)

The native realization caches two host base pointers. Each slot is a full `LiveWindow`
capability with exactly the invalidation discipline of the single-window IR: a slot dies
when its base register is overwritten or at any control-flow / call / syscall boundary.
Each pc carries a slot selector; windowed ops at that pc consult (and `checkedWindow`
re-establishes) the selected slot while the other slot is carried across. -/

/-- Dual-window IR program: an `IrProg` plus a per-pc window-slot selector
    (`false` = slot 0, `true` = slot 1). -/
structure DualIrProg where
  ir   : IrProg
  slot : Array Bool
  deriving Inhabited

/-- Dual-window IR machine state: two independent verified window capabilities. -/
structure DualIrState where
  vm       : VmState
  win0     : Option LiveWindow := none
  win1     : Option LiveWindow := none
  stackWin : Option LiveStackWindow := none
  deriving Inhabited

/-- Single-window view of a dual state through slot `k`. -/
@[inline] def DualIrState.view (st : DualIrState) (k : Bool) : IrState :=
  { vm := st.vm, win := if k then st.win1 else st.win0, stackWin := st.stackWin }

/-- The slot not selected by `k`. -/
@[inline] def DualIrState.other (st : DualIrState) (k : Bool) : Option LiveWindow :=
  if k then st.win0 else st.win1

/-- Re-assemble a dual state from a stepped single-window view and the carried other slot. -/
@[inline] def DualIrState.merge (k : Bool) (st' : IrState) (o : Option LiveWindow) : DualIrState :=
  if k then { vm := st'.vm, win0 := o, win1 := st'.win, stackWin := st'.stackWin }
  else { vm := st'.vm, win0 := st'.win, win1 := o, stackWin := st'.stackWin }

/-- Whether executing `op` provably preserves a window pinned to base register `r`
    (no write to `r`, no control-flow / call / syscall boundary). -/
def opKeepsWindow : IrOp → Reg → Bool
  | .sbpf (.alu64Imm _ dst _), r | .sbpf (.alu64Reg _ dst _), r
  | .sbpf (.alu32Imm _ dst _), r | .sbpf (.alu32Reg _ dst _), r
  | .sbpf (.endian _ dst), r | .sbpf (.lddw dst _), r
  | .sbpf (.ldx _ dst _ _), r => dst != r
  | .sbpf (.stx _ _ _ _), _ | .sbpf (.stImm _ _ _ _), _ => true
  | .nop _, _ => true
  | .checkedWindow _ _ _ _ (.load _ dst _ _), r => dst != r
  | .checkedWindow _ _ _ _ (.storeReg _ _ _ _), _ => true
  | .checkedWindow _ _ _ _ (.storeImm _ _ _ _), _ => true
  | .fastMemLoad _ dst _ _, r => dst != r
  | .fastMemStoreReg _ _ _ _, _ | .fastMemStoreImm _ _ _ _, _ => true
  | .fastStackLoad _ dst _, r => dst != r
  | .fastStackStoreReg _ _ _, _ | .fastStackStoreImm _ _ _, _ => true
  | .frameBump _ _ _ _, r => r != 10
  | _, _ => false

/-- Carry the non-selected window across the op at the current pc. -/
@[inline] def carryWin (op : Option IrOp) (w : Option LiveWindow) : Option LiveWindow :=
  match op, w with
  | some o, some lw => if opKeepsWindow o lw.baseReg then some lw else none
  | _, _ => none

/-- Single-step outcome of the dual-window IR. -/
inductive DualStepOutcome where
  | cont (st : DualIrState)
  | contFused2 (st : DualIrState)
  | halt (code : ExitCode) (vm : VmState)
  deriving Inhabited

/-- Execute one dual-window IR instruction. -/
def stepDual (prog : DualIrProg) (sys : SyscallHandler) (st : DualIrState) : DualStepOutcome :=
  let k := prog.slot[st.vm.pc]!
  match stepIr prog.ir sys (st.view k) with
  | .halt c vm => .halt c vm
  | .cont st' => .cont (DualIrState.merge k st' (carryWin prog.ir.ops[st.vm.pc]! (st.other k)))
  | .contFused2 st' => .contFused2 (DualIrState.merge k st' none)

/-- Fuel-bounded dual-window execution (2-CU fused branches consume 2 fuel, as `runIrState`). -/
def runDualState (prog : DualIrProg) (sys : SyscallHandler) : Nat → DualIrState → StepOutcome
  | 0, st => .halt .outOfCompute st.vm
  | n + 1, st =>
    match stepDual prog sys st with
    | .halt c vm' => .halt c vm'
    | .cont st' => runDualState prog sys n st'
    | .contFused2 st' =>
      match n with
      | 0     => .halt .outOfCompute { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }
      | m + 1 => runDualState prog sys m st'

/-- Top-level dual-window execution from a clean architectural `VmState`. -/
def runDualFuel (prog : DualIrProg) (sys : SyscallHandler) (fuel : Nat) (st : VmState) : StepOutcome :=
  runDualState prog sys fuel { vm := st }

/-- Validity of both window slots and the stack window against the current `VmState`. -/
def DualStateValid (st : DualIrState) : Prop :=
  (∀ lw, st.win0 = some lw → WinValid st.vm lw) ∧
  (∀ lw, st.win1 = some lw → WinValid st.vm lw) ∧
  (∀ sw, st.stackWin = some sw → StackWinValid st.vm sw)

theorem dualStateValid_init (vm : VmState) : DualStateValid { vm := vm } := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h

theorem DualStateValid.view {st : DualIrState} (hv : DualStateValid st) (k : Bool) :
    IrStateValid (st.view k) := by
  refine ⟨?_, hv.2.2⟩
  intro lw hlw
  cases k
  · exact hv.1 lw hlw
  · exact hv.2.1 lw hlw

theorem DualStateValid.other {st : DualIrState} (hv : DualStateValid st) (k : Bool) :
    ∀ lw, st.other k = some lw → WinValid st.vm lw := by
  intro lw hlw
  cases k
  · exact hv.2.1 lw hlw
  · exact hv.1 lw hlw

theorem dualStateValid_merge (k : Bool) {st' : IrState} {o : Option LiveWindow}
    (hv : IrStateValid st') (ho : ∀ lw, o = some lw → WinValid st'.vm lw) :
    DualStateValid (DualIrState.merge k st' o) := by
  cases k
  · exact ⟨hv.1, ho, hv.2⟩
  · exact ⟨ho, hv.1, hv.2⟩

theorem dualIrState_merge_vm (k : Bool) (st' : IrState) (o : Option LiveWindow) :
    (DualIrState.merge k st' o).vm = st'.vm := by
  cases k <;> rfl

/-! ### 2.1 Frame lemma: ops that keep a window preserve its base register and the layout -/

theorem memLayoutEq_refl (m : GuestMem) : MemLayoutEq m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fast stores (window hit or slow-path fallback) never change the memory layout. -/
theorem execFastMemStore_layout {vm : VmState} {win : Option LiveWindow} {w : MemWidth}
    {base : Reg} {off : Int16} {val : UInt64} {mem' : GuestMem}
    (h : execFastMemStore vm win w base off val = some mem') : MemLayoutEq vm.mem mem' := by
  unfold execFastMemStore at h
  split at h
  · split at h
    · injection h with h; subst h; exact memLayoutEq_writeRegionBytes _ _ _ _ _
    · exact memLayoutEq_guestMem_store h
  · exact memLayoutEq_guestMem_store h

/-- Fast stack stores never change the memory layout. -/
theorem execFastStackStore_layout {vm : VmState} {swin : Option LiveStackWindow} {w : MemWidth}
    {off : Int16} {val : UInt64} {mem' : GuestMem}
    (h : execFastStackStore vm swin w off val = some mem') : MemLayoutEq vm.mem mem' := by
  unfold execFastStackStore at h
  split at h
  · split at h
    · injection h with h; subst h; exact memLayoutEq_writeRegionBytes _ _ _ _ _
    · exact memLayoutEq_guestMem_store h
  · exact memLayoutEq_guestMem_store h

private theorem irState_setReg_frame (st : IrState) (dst r : Reg) (v : UInt64) (nextPc : Nat)
    (hne : (dst != r) = true) :
    (st.setReg dst v nextPc).vm.getReg r = st.vm.getReg r ∧
      MemLayoutEq st.vm.mem (st.setReg dst v nextPc).vm.mem := by
  refine ⟨?_, memLayoutEq_refl _⟩
  have hne' : r ≠ dst := fun h => by subst h; simp at hne
  show (st.vm.setReg dst v).getReg r = st.vm.getReg r
  exact vmState_getReg_setReg_ne st.vm dst r v hne'

private theorem stepFastMemOp_frame {body : FastMemOp} {st st' : IrState} {nextPc : Nat} {r : Reg}
    (hkeep : (match body with
              | .load _ dst _ _ => dst != r
              | _ => true) = true)
    (hstep : stepFastMemOp body st nextPc = .cont st') :
    st'.vm.getReg r = st.vm.getReg r ∧ MemLayoutEq st.vm.mem st'.vm.mem := by
  cases body with
  | load w dst base off =>
    simp only [stepFastMemOp] at hstep
    split at hstep
    · cases hstep
    · injection hstep with hstep; subst hstep
      exact irState_setReg_frame st dst r _ nextPc hkeep
  | storeReg w base src off =>
    simp only [stepFastMemOp] at hstep
    split at hstep
    · cases hstep
    · rename_i mem' hs
      injection hstep with hstep; subst hstep
      exact ⟨rfl, execFastMemStore_layout hs⟩
  | storeImm w base off imm =>
    simp only [stepFastMemOp] at hstep
    split at hstep
    · cases hstep
    · rename_i mem' hs
      injection hstep with hstep; subst hstep
      exact ⟨rfl, execFastMemStore_layout hs⟩

/-- **Window-carry frame lemma:** if `opKeepsWindow op r`, every continuing `stepIr`
    transition through `op` preserves register `r` and the guest memory layout. -/
theorem stepIr_cont_keeps (prog : IrProg) (sys : SyscallHandler) {st st' : IrState}
    {op : IrOp} {r : Reg}
    (hop : prog.ops[st.vm.pc]! = some op)
    (hkeep : opKeepsWindow op r = true)
    (hstep : stepIr prog sys st = .cont st') :
    st'.vm.getReg r = st.vm.getReg r ∧ MemLayoutEq st.vm.mem st'.vm.mem := by
  unfold stepIr at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · rw [hop] at hstep
      simp only at hstep
      let st1 : IrState := { st with vm := { st.vm with cu := st.vm.cu - 1 } }
      have hreg1 : st1.vm.getReg r = st.vm.getReg r := rfl
      have hlay1 : MemLayoutEq st.vm.mem st1.vm.mem := memLayoutEq_refl _
      cases op with
      | sbpf insn =>
        unfold stepSbpfIr at hstep
        cases insn with
        | alu64Imm aop dst imm | alu64Reg aop dst imm | alu32Imm aop dst imm | alu32Reg aop dst imm =>
          simp only at hstep
          split at hstep
          · cases hstep
          · injection hstep with hstep; subst hstep
            exact irState_setReg_frame st1 dst r _ _ hkeep
        | endian k dst | lddw dst imm =>
          injection hstep with hstep; subst hstep
          exact irState_setReg_frame st1 dst r _ _ hkeep
        | ldx w dst src off =>
          simp only at hstep
          split at hstep
          · cases hstep
          · injection hstep with hstep; subst hstep
            exact irState_setReg_frame st1 dst r _ _ hkeep
        | stx w dst src off | stImm w dst off imm =>
          simp only at hstep
          split at hstep
          · cases hstep
          · rename_i mem' hs
            injection hstep with hstep; subst hstep
            exact ⟨rfl, memLayoutEq_guestMem_store hs⟩
        | _ => simp [opKeepsWindow] at hkeep
      | nop cost =>
        injection hstep with hstep; subst hstep
        exact ⟨rfl, memLayoutEq_refl _⟩
      | checkedWindow base minOff span writable body =>
        exact stepFastMemOp_frame (st := { st1 with win := _ })
          (by cases body <;> first | rfl | simpa [opKeepsWindow] using hkeep) hstep
      | fastMemLoad w dst base off =>
        exact stepFastMemOp_frame (st := st1) (body := .load w dst base off) hkeep hstep
      | fastMemStoreReg w base src off =>
        exact stepFastMemOp_frame (st := st1) (body := .storeReg w base src off) rfl hstep
      | fastMemStoreImm w base off imm =>
        exact stepFastMemOp_frame (st := st1) (body := .storeImm w base off imm) rfl hstep
      | frameBump delta minOff span writable =>
        injection hstep with hstep; subst hstep
        exact irState_setReg_frame st1 10 r _ _ (by simpa [opKeepsWindow, bne_comm] using hkeep)
      | fastStackLoad w dst off =>
        simp only at hstep
        split at hstep
        · cases hstep
        · injection hstep with hstep; subst hstep
          exact irState_setReg_frame st1 dst r _ _ hkeep
      | fastStackStoreReg w src off | fastStackStoreImm w off imm =>
        simp only at hstep
        split at hstep
        · cases hstep
        · rename_i mem' hs
          injection hstep with hstep; subst hstep
          exact ⟨rfl, execFastStackStore_layout hs⟩
      | fusedCmpBranch fb c => simp [opKeepsWindow] at hkeep

theorem carryWin_valid (prog : IrProg) (sys : SyscallHandler) {st st' : IrState}
    {w : Option LiveWindow}
    (hw : ∀ lw, w = some lw → WinValid st.vm lw)
    (hstep : stepIr prog sys st = .cont st') :
    ∀ lw, carryWin prog.ops[st.vm.pc]! w = some lw → WinValid st'.vm lw := by
  intro lw hc
  cases hop : prog.ops[st.vm.pc]! with
  | none => simp [carryWin, hop] at hc
  | some o =>
    cases hw0 : w with
    | none => simp [carryWin, hop, hw0] at hc
    | some lw0 =>
      simp only [carryWin, hop, hw0] at hc
      split at hc
      · rename_i hkeep
        injection hc with hc; subst hc
        obtain ⟨hreg, hlay⟩ := stepIr_cont_keeps prog sys hop hkeep hstep
        exact winValid_of_memLayout hreg.symm hlay (hw _ hw0)
      · cases hc

/-! ### 2.2 Universal dual-window transparency: `runDualFuel prog = runIrFuel prog.ir` -/

/-- **Dual-window transparency (`runDualState_eq_runIrState`):** for ALL dual programs,
    every valid dual state executes exactly like the single-window IR on the same `VmState`. -/
theorem runDualState_eq_runIrState (prog : DualIrProg) (sys : SyscallHandler) :
    ∀ (fuel : Nat) (ds : DualIrState) (st : IrState),
      DualStateValid ds → IrStateValid st → ds.vm = st.vm →
      runDualState prog sys fuel ds = runIrState prog.ir sys fuel st := by
  intro fuel
  suffices hstrong : ∀ (bound fuel : Nat) (ds : DualIrState) (st : IrState),
      fuel ≤ bound → DualStateValid ds → IrStateValid st → ds.vm = st.vm →
      runDualState prog sys fuel ds = runIrState prog.ir sys fuel st from
    fun ds st hv1 hv2 hvm => hstrong fuel fuel ds st (Nat.le_refl _) hv1 hv2 hvm
  intro bound
  induction bound with
  | zero =>
    intro fuel ds st hle _ _ hvm
    have h0 : fuel = 0 := by omega
    subst h0; simp [runDualState, runIrState, hvm]
  | succ b ih =>
    intro fuel ds st hle hv1 hv2 hvm
    cases fuel with
    | zero => simp [runDualState, runIrState, hvm]
    | succ n =>
      simp only [runDualState, runIrState, stepDual]
      generalize hk : prog.slot[ds.vm.pc]! = k
      have hvk := hv1.view k
      have hsame := stepIr_same_op_eq (prog1 := prog.ir) (prog2 := prog.ir) sys rfl rfl
        (fun _ => rfl) hvk hv2 hvm (by rw [← hvm]; rfl)
      cases h1 : stepIr prog.ir sys (ds.view k) with
      | halt c1 vm1 =>
        cases h2 : stepIr prog.ir sys st with
        | halt c2 vm2 =>
          simp only [h1, h2] at hsame
          rcases hsame with ⟨rfl, rfl⟩; rfl
        | cont _ | contFused2 _ => simp only [h1, h2] at hsame
      | cont st1' =>
        cases h2 : stepIr prog.ir sys st with
        | cont st2' =>
          simp only [h1, h2] at hsame
          dsimp only
          have hv1' := (stepIr_preserves_valid prog.ir sys hvk).1 h1
          have hv2' := (stepIr_preserves_valid prog.ir sys hv2).1 h2
          have hcarry := carryWin_valid prog.ir sys (hv1.other k) h1
          exact ih n _ st2' (by omega) (dualStateValid_merge k hv1' hcarry) hv2'
            ((dualIrState_merge_vm k st1' _).trans hsame)
        | halt _ _ | contFused2 _ => simp only [h1, h2] at hsame
      | contFused2 st1' =>
        cases h2 : stepIr prog.ir sys st with
        | contFused2 st2' =>
          simp only [h1, h2] at hsame
          dsimp only
          cases n with
          | zero => simp [hvm]
          | succ m =>
            have hv1' := (stepIr_preserves_valid prog.ir sys hvk).2 h1
            have hv2' := (stepIr_preserves_valid prog.ir sys hv2).2 h2
            exact ih m _ st2' (by omega)
              (dualStateValid_merge k hv1' (fun _ h => nomatch h)) hv2'
              ((dualIrState_merge_vm k st1' none).trans hsame)
        | halt _ _ | cont _ => simp only [h1, h2] at hsame

/-- Top-level dual-window transparency from a clean architectural state. -/
theorem runDualFuel_eq_runIrFuel (prog : DualIrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runDualFuel prog sys fuel st = runIrFuel prog.ir sys fuel st :=
  runDualState_eq_runIrState prog sys fuel { vm := st } { vm := st }
    (dualStateValid_init st) (irStateValid_init st) rfl

/-! ## 3. Dual-Window Coalesced RCE Pass (`dualWindowedRce`)

The pass is split into an untrusted `O(N)` planner and a trusted, slot-local rewriter.
The planner (`planDualWindows`) walks straight-line runs keeping two open window groups
(LRU eviction) and emits a `PlanEntry` per pc. The rewriter (`applyPlan`) only ever
replaces a canonical `ldx`/`stx`/`stImm` by its own windowed form, so
`RceSlotRel (applyPlan o p) o` holds for EVERY slot and EVERY plan entry: soundness is
independent of the planner's heuristics. -/

/-- Per-pc dual-window rewrite directive. -/
inductive PlanEntry where
  | keep
  | lead (slot : Bool) (base : Reg) (minOff : Int) (span : Nat) (writable : Bool)
  | follow (slot : Bool)
  deriving Repr, BEq, Inhabited

/-- Window slot used at a pc (`false` = slot 0). -/
def PlanEntry.slotOf : PlanEntry → Bool
  | .keep => false
  | .lead k _ _ _ _ => k
  | .follow k => k

/-- Canonical sBPF memory instruction → its fast-memory body. -/
def sbpfMemFop : Insn → Option FastMemOp
  | .ldx w dst src off   => some (.load w dst src off)
  | .stx w dst src off   => some (.storeReg w dst src off)
  | .stImm w dst off imm => some (.storeImm w dst off imm)
  | _                    => none

theorem sbpfMemFop_spec {insn : Insn} {fop : FastMemOp} (h : sbpfMemFop insn = some fop) :
    insn = fastMemOpToSbpf fop := by
  cases insn <;> simp [sbpfMemFop] at h <;> subst h <;> rfl

/-- Trusted slot-local rewriter. -/
def applyPlan : Option IrOp → PlanEntry → Option IrOp
  | some (.sbpf insn), .lead _ b m s w =>
    match sbpfMemFop insn with
    | some fop => some (.checkedWindow b m s w fop)
    | none     => some (.sbpf insn)
  | some (.sbpf insn), .follow _ =>
    match sbpfMemFop insn with
    | some fop => some (fastMemOpToIrOp fop)
    | none     => some (.sbpf insn)
  | o, _ => o

/-- `applyPlan` is `RceSlotRel`-sound for every slot and every plan entry. -/
theorem applyPlan_rel (o : Option IrOp) (p : PlanEntry) : RceSlotRel (applyPlan o p) o := by
  match o, p with
  | some (.sbpf insn), .lead _ b m s w =>
    simp only [applyPlan]
    cases h : sbpfMemFop insn with
    | none => exact .refl _
    | some fop =>
      rw [sbpfMemFop_spec h]
      cases fop <;> constructor
  | some (.sbpf insn), .follow _ =>
    simp only [applyPlan]
    cases h : sbpfMemFop insn with
    | none => exact .refl _
    | some fop =>
      rw [sbpfMemFop_spec h]
      cases fop <;> constructor
  | none, p => cases p <;> exact .refl _
  | some (.sbpf _), .keep => exact .refl _
  | some (.nop _), p | some (.fusedCmpBranch _ _), p | some (.checkedWindow _ _ _ _ _), p
  | some (.fastMemLoad _ _ _ _), p | some (.fastMemStoreReg _ _ _ _), p
  | some (.fastMemStoreImm _ _ _ _), p | some (.frameBump _ _ _ _), p
  | some (.fastStackLoad _ _ _), p | some (.fastStackStoreReg _ _ _), p
  | some (.fastStackStoreImm _ _ _), p => cases p <;> exact .refl _

/-- An open coalesced window group in the planner. -/
structure WinGroup where
  base     : Reg
  leadPc   : Nat
  minOff   : Int
  maxEnd   : Int
  writable : Bool
  follow   : List Nat
  deriving Inhabited

/-- Close a group: emit its `lead`/`follow` directives if it covers ≥ 2 accesses.
    Each pc belongs to at most one group, so all flushes together cost `O(N)`. -/
def flushGroup (plan : Array PlanEntry) (k : Bool) : Option WinGroup → Array PlanEntry
  | none => plan
  | some g =>
    if g.follow.isEmpty then plan
    else
      let plan := plan.set! g.leadPc (.lead k g.base g.minOff (g.maxEnd - g.minOff).toNat g.writable)
      g.follow.foldl (fun p pc => p.set! pc (.follow k)) plan

/-- Planner state: plan array, two open groups, and the LRU victim slot. -/
structure PlanState where
  plan : Array PlanEntry
  g0   : Option WinGroup := none
  g1   : Option WinGroup := none
  lru  : Bool := false

@[inline] def PlanState.flushAll (s : PlanState) : PlanState :=
  { plan := flushGroup (flushGroup s.plan false s.g0) true s.g1, g0 := none, g1 := none, lru := false }

@[inline] def PlanState.getG (s : PlanState) (k : Bool) : Option WinGroup := if k then s.g1 else s.g0

@[inline] def PlanState.setG (s : PlanState) (k : Bool) (g : Option WinGroup) : PlanState :=
  if k then { s with g1 := g } else { s with g0 := g }

/-- Flush slot `k` if `op` clobbers its base register. -/
@[inline] def PlanState.killIfWritten (s : PlanState) (op : IrOp) (k : Bool) : PlanState :=
  match s.getG k with
  | some g => if opWritesReg op g.base then { (s.setG k none) with plan := flushGroup s.plan k (some g) } else s
  | none => s

/-- Extend group `g` with access `[off, off + width)` at `pc`, if the span stays ≤ 4096. -/
@[inline] def tryExtend (g : WinGroup) (pc : Nat) (off : Int) (width : Nat) (isWrite : Bool) :
    Option WinGroup :=
  let newMin := min off g.minOff
  let newMax := max (off + (width : Int)) g.maxEnd
  if newMax - newMin ≤ (maxWindowSpan : Int) then
    some { g with minOff := newMin, maxEnd := newMax, writable := g.writable || isWrite,
                  follow := pc :: g.follow }
  else none

/-- Open a new group led by the access at `pc` in slot `k` (after flushing the slot). -/
@[inline] def PlanState.openAt (s : PlanState) (op : IrOp) (k : Bool) (pc : Nat) (b : Reg)
    (off : Int) (width : Nat) (isWrite : Bool) : PlanState :=
  let s := { (s.setG k none) with plan := flushGroup s.plan k (s.getG k), lru := !k }
  if opWritesReg op b then s
  else s.setG k (some { base := b, leadPc := pc, minOff := off, maxEnd := off + (width : Int),
                        writable := isWrite, follow := [] })

/-- Process one memory access off base `b` at `pc`. -/
def PlanState.access (s : PlanState) (op : IrOp) (pc : Nat) (b : Reg) (off : Int) (width : Nat)
    (isWrite : Bool) : PlanState :=
  let hit (k : Bool) : Bool := match s.getG k with | some g => g.base == b | none => false
  let k? : Option Bool := if hit false then some false else if hit true then some true else none
  match k? with
  | some k =>
    match s.getG k with
    | some g =>
      match tryExtend g pc off width isWrite with
      | some g' => { (s.setG k (some g')) with lru := !k }
      | none => s.openAt op k pc b off width isWrite
    | none => s.openAt op k pc b off width isWrite
  | none =>
    let victim : Bool := if s.g0.isNone then false else if s.g1.isNone then true else s.lru
    s.openAt op victim pc b off width isWrite

/-- Single forward `O(N)` planner sweep (structural recursion on fuel, zero `partial`). -/
def planLoop (ops : Array (Option IrOp)) (isLeader : Array Bool) : Nat → Nat → PlanState → PlanState
  | 0, _, s => s.flushAll
  | fuel + 1, pc, s =>
    if pc ≥ ops.size then s.flushAll
    else
      let s := if isLeader[pc]! then s.flushAll else s
      match ops[pc]! with
      | none => planLoop ops isLeader fuel (pc + 1) s.flushAll
      | some op =>
        if opEndsStraightLine op then planLoop ops isLeader fuel (pc + 1) s.flushAll
        else
          let s := match extractMemAccess op with
            | some (b, off, width, isWrite, _) => s.access op pc b off width isWrite
            | none => s
          let s := (s.killIfWritten op false).killIfWritten op true
          planLoop ops isLeader fuel (pc + 1) s

/-- Compute the per-pc dual-window plan of an `IrProg`. -/
def planDualWindows (prog : IrProg) : Array PlanEntry :=
  (planLoop prog.ops prog.isLeader prog.ops.size 0
    { plan := Array.replicate prog.ops.size .keep }).plan

/-- **Pass (`dualWindowedRce`):** dual-window coalesced range-check elimination. -/
def dualWindowedRce (prog : IrProg) : DualIrProg :=
  let plan := planDualWindows prog
  { ir := { prog with ops := prog.ops.mapIdx (fun i o => applyPlan o plan[i]!) }
    slot := plan.map PlanEntry.slotOf }

private theorem getElem!_mapIdx_option {α β : Type} (a : Array (Option α))
    (f : Nat → Option α → Option β) (hf : ∀ i, i ≥ a.size → f i none = none) (i : Nat) :
    (a.mapIdx f)[i]! = f i a[i]! := by
  by_cases hi : i < a.size
  · rw [getElem!_pos (a.mapIdx f) i (by simpa using hi), getElem!_pos a i hi, Array.getElem_mapIdx]
  · rw [getElem!_neg (a.mapIdx f) i (by simpa using hi), getElem!_neg a i hi]
    exact (hf i (by omega)).symm

/-- Slot-wise `RceSlotRel` between `dualWindowedRce prog` and `prog`. -/
theorem dualWindowedRce_rel (prog : IrProg) (i : Nat) :
    RceSlotRel (dualWindowedRce prog).ir.ops[i]! prog.ops[i]! := by
  simp only [dualWindowedRce]
  rw [getElem!_mapIdx_option prog.ops _ (fun i _ => by cases (planDualWindows prog)[i]! <;> rfl) i]
  exact applyPlan_rel _ _

/-- **Universal dual-window RCE soundness (`dualWindowedRce_sound`):** for ALL IR programs,
    syscall handlers, fuel, and VM states (including partial-success edge-of-buffer
    accesses, 64-bit wraparound, RO writes, overlapping `src`/`dst` buffers, and arbitrary
    memory layouts), the dual-window program executes bit-for-bit identically to `prog`. -/
theorem dualWindowedRce_sound (prog : IrProg) (sys : SyscallHandler) (fuel : Nat) (st : VmState) :
    runDualFuel (dualWindowedRce prog) sys fuel st = runIrFuel prog sys fuel st := by
  rw [runDualFuel_eq_runIrFuel]
  exact runIrFuel_eq_of_sameVmStep
    (sameVmStep_of_rceSlotRel (prog1 := (dualWindowedRce prog).ir) (prog2 := prog) sys rfl rfl
      (dualWindowedRce_rel prog)) fuel st

/-- Observational form (`OutcomeObsEq`) of `dualWindowedRce_sound`. -/
theorem dualWindowedRce_obsEq (prog : IrProg) (sys : SyscallHandler) (fuel : Nat) (st : VmState) :
    OutcomeObsEq (runDualFuel (dualWindowedRce prog) sys fuel st) (runIrFuel prog sys fuel st) :=
  OutcomeObsEq.of_eq (dualWindowedRce_sound prog sys fuel st)

/-- End-to-end against raw sBPF consensus semantics (`Sbpf.runFuel`). -/
theorem dualWindowedRce_sbpf_sound (prog : VerifiedProgram) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runDualFuel (dualWindowedRce (liftSbpf prog)) sys fuel st = Sbpf.runFuel prog sys fuel st := by
  rw [dualWindowedRce_sound, liftSbpf_exact]

/-- Dual-window optimization pipeline:
    `liftSbpf >>> peephole >>> dualWindowedRce >>> dynamicFrame`. -/
def optimizeSbpfDual (prog : VerifiedProgram) : DualIrProg :=
  let d := dualWindowedRce (Peephole.peephole (liftSbpf prog))
  { d with ir := DynamicFrame.dynamicFrame d.ir }

/-- **Crown theorem for the dual-window pipeline (`optimizeSbpfDual_sound`):** exact
    `ExitCode`, CU, memory, frames, pc, and `r0` agreement with `Sbpf.runFuel` for ALL
    sBPF programs, well-formed syscall handlers, fuel, and VM states. -/
theorem optimizeSbpfDual_sound (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : Peephole.SyscallWf sys) (fuel : Nat) (st : VmState) (hwf : Peephole.RegsWf st) :
    OutcomeObsEq (runDualFuel (optimizeSbpfDual prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfDual
  rw [runDualFuel_eq_runIrFuel]
  dsimp only
  rw [DynamicFrame.dynamicFrame_sound, ← runDualFuel_eq_runIrFuel, dualWindowedRce_sound]
  have h := Peephole.peephole_sound (liftSbpf prog) hsys fuel st hwf
  rw [liftSbpf_exact] at h
  exact h

#trjitt_verify_axioms runDualFuel_eq_runIrFuel
#trjitt_verify_axioms dualWindowedRce_rel
#trjitt_verify_axioms dualWindowedRce_sound
#trjitt_verify_axioms dualWindowedRce_obsEq
#trjitt_verify_axioms dualWindowedRce_sbpf_sound
#trjitt_verify_axioms optimizeSbpfDual_sound

/-! ## 4. Interleaved Single-Scratch 128-Bit `LDP + STP` Struct-Copy Fusion (89,257 Sites)

LLVM lowers `Pubkey`/struct copies into the interleaved single-scratch sBPF chain
`ldxdw rT, [src + off]; stxdw [dst + off], rT; ldxdw rT, [src + off + 8]; stxdw [dst + off + 8], rT`
(`rT ∉ {src, dst}`), ping-ponging one scratch register between the two halves. This section
proves the exact semantic content of fusing that chain into a 16-byte pair read followed by a
16-byte pair write — the guest-level model of the native `LDP xTmp, xT, [xSrc, #off]` +
`STP xTmp, xT, [xDst, #off]` realization — under the single aliasing condition that the first
destination write does not disturb the second source read. -/

/-! ### 4.1 Byte-Level Disjointness Kernels -/

/-- Write a little-endian byte list starting at offset `o` (the byte spine of `writeBytesLE`). -/
private def setByteList : ByteArray → Nat → List UInt8 → ByteArray
  | b, _, []      => b
  | b, o, x :: xs => setByteList (b.set! o x) (o + 1) xs

/-- A single in-bounds-or-noop byte write leaves every other byte untouched (`ByteArray.get!`
    spelling, matching `readU32LE`/`readU64LE`). -/
private theorem byteArray_get_set_ne (b : ByteArray) (i j : Nat) (x : UInt8) (h : i ≠ j) :
    (b.set! i x).get! j = b.get! j := by
  cases b
  simp only [ByteArray.set!, ByteArray.get!]
  exact Array.getElem!_set!_ne _ i j x h

/-- Bytes outside the written range survive a `setByteList` write untouched. -/
private theorem setByteList_get (b : ByteArray) : ∀ (o j : Nat) (xs : List UInt8),
    (j < o ∨ o + xs.length ≤ j) → (setByteList b o xs).get! j = b.get! j := by
  intro o j xs
  induction xs generalizing o b with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    simp only [setByteList]
    rw [ih (b.set! o x) (o + 1) (by rcases h with h' | h' <;> omega),
        byteArray_get_set_ne b o j x (by rcases h with h' | h' <;> omega)]

/-- `writeBytesLE b o .b8 v` is exactly the 8-byte little-endian spine of `v` at `o`. -/
private theorem writeBytesLE_b8_eq (b : ByteArray) (o : Nat) (v : UInt64) :
    writeBytesLE b o .b8 v =
      setByteList b o
        [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8,
         ((v >>> 24) &&& 0xFF).toUInt8, ((v >>> 32) &&& 0xFF).toUInt8, ((v >>> 40) &&& 0xFF).toUInt8,
         ((v >>> 48) &&& 0xFF).toUInt8, ((v >>> 56) &&& 0xFF).toUInt8] := rfl

/-- **8-byte window disjointness kernel:** reading 8 little-endian bytes at `o2` is unaffected
    by an 8-byte write at `o1` whenever the two byte index windows are disjoint. -/
theorem readU64LE_writeBytesLE_b8_disjoint (b : ByteArray) (o1 o2 : Nat) (v : UInt64)
    (h : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    readU64LE (writeBytesLE b o1 .b8 v) o2 = readU64LE b o2 := by
  rw [writeBytesLE_b8_eq]
  have disj : ∀ i : Nat, o2 ≤ i → i < o2 + 8 →
      (setByteList b o1
        [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8,
         ((v >>> 24) &&& 0xFF).toUInt8, ((v >>> 32) &&& 0xFF).toUInt8, ((v >>> 40) &&& 0xFF).toUInt8,
         ((v >>> 48) &&& 0xFF).toUInt8, ((v >>> 56) &&& 0xFF).toUInt8]).get! i = b.get! i := by
    intro i hlo hhi
    apply setByteList_get
    show i < o1 ∨ o1 + 8 ≤ i
    rcases h with h' | h' <;> omega
  simp only [readU64LE, readU32LE]
  rw [disj o2 (Nat.le_refl _) (by omega),
      disj (o2 + 1) (by omega) (by omega),
      disj (o2 + 2) (by omega) (by omega),
      disj (o2 + 3) (by omega) (by omega),
      disj (o2 + 4) (by omega) (by omega),
      disj (o2 + 4 + 1) (by omega) (by omega),
      disj (o2 + 4 + 2) (by omega) (by omega),
      disj (o2 + 4 + 3) (by omega) (by omega)]

/-! ### 4.2 `GuestMem` Store/Load Disjointness -/

/-- Inversion for `MemRegion.offsetOf`: a successful translation pins the base inequality,
    the exact byte offset, and the end-of-region containment. -/
theorem memRegion_offsetOf_some {r : MemRegion} {a len : UInt64} {oa : Nat}
    (ha : r.offsetOf a len = some oa) :
    r.vaddr ≤ a ∧ (a - r.vaddr).toNat = oa ∧ oa + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at ha
  by_cases hge : a ≥ r.vaddr
  · rw [if_pos hge] at ha
    by_cases hsz : (a - r.vaddr).toNat + len.toNat ≤ r.data.size
    · rw [if_pos hsz] at ha
      simp only [Option.some.injEq] at ha
      rw [ha] at hsz
      exact ⟨hge, ha, hsz⟩
    · rw [if_neg hsz] at ha
      simp at ha
  · rw [if_neg hge] at ha
    simp at ha

/-- Two disjoint 8-byte vaddr windows resolving inside one region map to disjoint byte offsets
    (`offsetOf` is an order embedding on each region, with no unsigned wraparound). -/
theorem offsetOf_pair_disjoint {r : MemRegion} {a b : UInt64} {oa ob : Nat}
    (ha : r.offsetOf a 8 = some oa) (hb : r.offsetOf b 8 = some ob)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    oa + 8 ≤ ob ∨ ob + 8 ≤ oa := by
  obtain ⟨hva, hoa, hsa⟩ := memRegion_offsetOf_some ha
  obtain ⟨hvb, hob, hsb⟩ := memRegion_offsetOf_some hb
  have hva' : r.vaddr.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp hva
  have hvb' : r.vaddr.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp hvb
  have hu8 : (8 : UInt64).toNat = 8 := rfl
  have hta : a.toNat = r.vaddr.toNat + oa := by
    have h1 := uint64_sub_toNat_of_le hva
    omega
  have htb : b.toNat = r.vaddr.toNat + ob := by
    have h1 := uint64_sub_toNat_of_le hvb
    omega
  omega

/-- `GuestMem.load .b8` in exact 4-region probe form (stack → input → heap → rodata). -/
private theorem guestMem_load_b8_eq (m : GuestMem) (x : UInt64) :
    m.load .b8 x =
      match m.stack.offsetOf x 8 with
      | some off => some (readU64LE m.stack.data off)
      | none =>
        match m.input.offsetOf x 8 with
        | some off => some (readU64LE m.input.data off)
        | none =>
          match m.heap.offsetOf x 8 with
          | some off => some (readU64LE m.heap.data off)
          | none =>
            match m.rodata.offsetOf x 8 with
            | some off => some (readU64LE m.rodata.data off)
            | none => none := by
  unfold GuestMem.load
  simp only [MemWidth.bytes]
  cases h1 : m.stack.offsetOf x 8 with
  | some off => rfl
  | none =>
    cases h2 : m.input.offsetOf x 8 with
    | some off => rfl
    | none =>
      cases h3 : m.heap.offsetOf x 8 with
      | some off => rfl
      | none =>
        cases h4 : m.rodata.offsetOf x 8 with
        | some off => rfl
        | none => rfl

/-- A direct-region 8-byte write never disturbs an 8-byte load of a byte-disjoint window. -/
private theorem load_b8_after_region_write (m : GuestMem) (rid : MemRegionId) (o1 : Nat)
    (q : UInt64) (x : UInt64)
    (hdisj : ∀ o2, (getRegion m rid).offsetOf x 8 = some o2 → o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    (writeRegionBytes m rid o1 .b8 q).load .b8 x = m.load .b8 x := by
  rw [guestMem_load_b8_eq, guestMem_load_b8_eq]
  cases rid with
  | stack =>
    simp only [getRegion] at hdisj ⊢
    simp only [writeRegionBytes]
    have hsz : ({ m with stack := { m.stack with data := writeBytesLE m.stack.data o1 .b8 q } } :
        GuestMem).stack.offsetOf x 8 = m.stack.offsetOf x 8 := by
      simp [MemRegion.offsetOf, writeBytesLE_size]
    rw [hsz]
    cases hx : m.stack.offsetOf x 8 with
    | some o2 =>
      simp only [hx]
      rw [readU64LE_writeBytesLE_b8_disjoint m.stack.data o1 o2 q (hdisj o2 hx)]
    | none =>
      cases hx2 : m.input.offsetOf x 8 with
      | some o2 => simp only [hx, hx2]
      | none =>
        cases hx3 : m.heap.offsetOf x 8 with
        | some o2 => simp only [hx, hx2, hx3]
        | none =>
          cases hx4 : m.rodata.offsetOf x 8 with
          | some o2 => simp only [hx, hx2, hx3, hx4]
          | none => simp only [hx, hx2, hx3, hx4]
  | input =>
    simp only [getRegion] at hdisj ⊢
    simp only [writeRegionBytes]
    have hsz : ({ m with input := { m.input with data := writeBytesLE m.input.data o1 .b8 q } } :
        GuestMem).input.offsetOf x 8 = m.input.offsetOf x 8 := by
      simp [MemRegion.offsetOf, writeBytesLE_size]
    cases hx : m.stack.offsetOf x 8 with
    | some o2 => simp only [hx]
    | none =>
      rw [hsz]
      cases hx2 : m.input.offsetOf x 8 with
      | some o2 =>
        simp only [hx, hx2]
        rw [readU64LE_writeBytesLE_b8_disjoint m.input.data o1 o2 q (hdisj o2 hx2)]
      | none =>
        cases hx3 : m.heap.offsetOf x 8 with
        | some o2 => simp only [hx, hx2, hx3]
        | none =>
          cases hx4 : m.rodata.offsetOf x 8 with
          | some o2 => simp only [hx, hx2, hx3, hx4]
          | none => simp only [hx, hx2, hx3, hx4]
  | heap =>
    simp only [getRegion] at hdisj ⊢
    simp only [writeRegionBytes]
    have hsz : ({ m with heap := { m.heap with data := writeBytesLE m.heap.data o1 .b8 q } } :
        GuestMem).heap.offsetOf x 8 = m.heap.offsetOf x 8 := by
      simp [MemRegion.offsetOf, writeBytesLE_size]
    cases hx : m.stack.offsetOf x 8 with
    | some o2 => simp only [hx]
    | none =>
      cases hx2 : m.input.offsetOf x 8 with
      | some o2 => simp only [hx, hx2]
      | none =>
        rw [hsz]
        cases hx3 : m.heap.offsetOf x 8 with
        | some o2 =>
          simp only [hx, hx2, hx3]
          rw [readU64LE_writeBytesLE_b8_disjoint m.heap.data o1 o2 q (hdisj o2 hx3)]
        | none =>
          cases hx4 : m.rodata.offsetOf x 8 with
          | some o2 => simp only [hx, hx2, hx3, hx4]
          | none => simp only [hx, hx2, hx3, hx4]
  | rodata => rfl

/-- **`GuestMem` store/load disjointness:** a successful 8-byte store to `[d, d + 8)` never
    changes what a subsequent 8-byte load from a vaddr-disjoint window `[x, x + 8)` reads. -/
theorem guestMem_store_load_disjoint {m m' : GuestMem} {d x q : UInt64}
    (hst : m.store .b8 d q = some m')
    (hdisj : d.toNat + 8 ≤ x.toNat ∨ x.toNat + 8 ≤ d.toNat) :
    m'.load .b8 x = m.load .b8 x := by
  unfold GuestMem.store at hst
  simp only [MemWidth.bytes] at hst
  cases h1 : m.stack.offsetOf d 8 with
  | some o1 =>
    simp only [h1] at hst
    split at hst
    · injection hst with hst; subst hst
      exact load_b8_after_region_write m .stack o1 q x
        (fun o2 hx => offsetOf_pair_disjoint h1 hx hdisj)
    · cases hst
  | none =>
    simp only [h1] at hst
    cases h2 : m.input.offsetOf d 8 with
    | some o1 =>
      simp only [h2] at hst
      split at hst
      · injection hst with hst; subst hst
        exact load_b8_after_region_write m .input o1 q x
          (fun o2 hx => offsetOf_pair_disjoint h2 hx hdisj)
      · cases hst
    | none =>
      simp only [h2] at hst
      cases h3 : m.heap.offsetOf d 8 with
      | some o1 =>
        simp only [h3] at hst
        split at hst
        · injection hst with hst; subst hst
          exact load_b8_after_region_write m .heap o1 q x
            (fun o2 hx => offsetOf_pair_disjoint h3 hx hdisj)
        · cases hst
      | none => rw [h3] at hst; exact absurd hst (by simp)

/-! ### 4.3 Fused Pair Copy ≡ Interleaved Single-Scratch Copy -/

/-- The sBPF interleaved single-scratch copy chain as a pure `GuestMem` computation:
    `ldxdw rT, [s0]; stxdw [d0], rT; ldxdw rT, [s1]; stxdw [d1], rT` (`rT` is the conveyor). -/
def guestCopyPairInterleaved (m : GuestMem) (d0 s0 d1 s1 : UInt64) : Option GuestMem :=
  (m.load .b8 s0).bind fun q0 =>
  (m.store .b8 d0 q0).bind fun m1 =>
  (m1.load .b8 s1).bind fun q1 =>
  m1.store .b8 d1 q1

/-- The fused pair copy: BOTH loads observe the original memory (the `LDP` pair read),
    then both writes land (the `STP` pair write). -/
def guestCopyPairFused (m : GuestMem) (d0 s0 d1 s1 : UInt64) : Option GuestMem :=
  (m.load .b8 s0).bind fun q0 =>
  (m.load .b8 s1).bind fun q1 =>
  (m.store .b8 d0 q0).bind fun m1 =>
  m1.store .b8 d1 q1

/-- **Fusion theorem (`guestCopyPair_fused_eq_interleaved`):** the interleaved single-scratch
    chain equals the fused pair read + pair write whenever the first destination write
    `[d0, d0 + 8)` does not overlap the second source read `[s1, s1 + 8)`. -/
theorem guestCopyPair_fused_eq_interleaved (m : GuestMem) (d0 s0 d1 s1 : UInt64)
    (hdisj : d0.toNat + 8 ≤ s1.toNat ∨ s1.toNat + 8 ≤ d0.toNat) :
    guestCopyPairInterleaved m d0 s0 d1 s1 = guestCopyPairFused m d0 s0 d1 s1 := by
  simp only [guestCopyPairInterleaved, guestCopyPairFused]
  cases h0 : m.load .b8 s0 with
  | none => simp [h0]
  | some q0 =>
    simp only [h0, Option.bind_some]
    cases hst : m.store .b8 d0 q0 with
    | none => simp [hst]
    | some m1 =>
      simp only [hst, Option.bind_some]
      rw [guestMem_store_load_disjoint hst hdisj]

/-- The concrete mainnet idiom shape: contiguous 16-byte source and destination windows. -/
def guestCopy16Interleaved (m : GuestMem) (d s : UInt64) : Option GuestMem :=
  guestCopyPairInterleaved m d s (d + 8) (s + 8)

/-- Fused 16-byte pair copy for the contiguous mainnet shape. -/
def guestCopy16Fused (m : GuestMem) (d s : UInt64) : Option GuestMem :=
  guestCopyPairFused m d s (d + 8) (s + 8)

/-- **16-byte fusion theorem:** `guestCopy16Interleaved = guestCopy16Fused` whenever the
    first destination write `[d, d + 8)` does not overlap the second source read `[s + 8, s + 16)`. -/
theorem guestCopy16_fused_eq_interleaved (m : GuestMem) (d s : UInt64)
    (hdisj : d.toNat + 8 ≤ (s + 8).toNat ∨ (s + 8).toNat + 8 ≤ d.toNat) :
    guestCopy16Interleaved m d s = guestCopy16Fused m d s :=
  guestCopyPair_fused_eq_interleaved m d s (d + 8) (s + 8) hdisj

/-! ### 4.4 Canonical Straight-Line `VerifiedProgram` Constructor -/

/-- A canonical verified program whose slots `[pc0, pc0 + insns.length)` are exactly `insns`
    (preceded by unreachable `none` padding; `stepInsn` consults only `insns` and `numSlots`). -/
def straightLineProgram (ver : Version) (pc0 : Nat) (insns : List Insn) : VerifiedProgram where
  version := ver
  entryPc := pc0
  numSlots := pc0 + insns.length
  insns := (List.replicate pc0 none ++ insns.map some).toArray
  isLeader := Array.replicate (pc0 + insns.length) true
  blocks := #[]
  pcToBlock := #[]

theorem straightLineProgram_numSlots (ver : Version) (pc0 : Nat) (insns : List Insn) :
    (straightLineProgram ver pc0 insns).numSlots = pc0 + insns.length := rfl

theorem straightLineProgram_insns_get (ver : Version) (pc0 : Nat) (insns : List Insn) (j : Nat)
    (hj : j < insns.length) :
    (straightLineProgram ver pc0 insns).insns[pc0 + j]! = some insns[j] := by
  show ((List.replicate pc0 none ++ insns.map some).toArray)[pc0 + j]! = _
  rw [List.getElem!_toArray]
  have hlen : (List.replicate pc0 none ++ insns.map some).length = pc0 + insns.length := by simp
  have hlt : pc0 + j < (List.replicate pc0 none ++ insns.map some).length := by omega
  rw [getElem!_pos (List.replicate pc0 (none : Option Insn) ++ insns.map some) (pc0 + j) hlt]
  have hge : (List.replicate pc0 (none : Option Insn)).length ≤ pc0 + j := by simp
  rw [List.getElem_append_right hge]
  simp

/-! ### 4.5 Int64 CU Bookkeeping Helpers -/

private theorem int64_toInt_lt_twoPow63 (cu : Int64) : cu.toInt < 2 ^ 63 := by
  have h : cu.toBitVec.toInt = cu.toInt := rfl
  rw [← h]
  have := BitVec.toInt_lt (x := cu.toBitVec)
  simpa using this

/-- `Int.bmod (2 ^ 64)` is the identity on `[0, 2 ^ 63)`. -/
private theorem int_bmod_eq_self_of_lt {a : Int} (h0 : (0 : Int) ≤ a)
    (h1 : a < 9223372036854775808) :
    a.bmod 18446744073709551616 = a := by
  rw [Int.bmod_def]
  have hdiv : (((18446744073709551616 : Nat) : Int) + 1) / 2 = 9223372036854775808 := by decide
  rw [hdiv]
  have hmod : a % (18446744073709551616 : Nat) = a := by
    have hlt : (9223372036854775808 : Int) ≤ ((18446744073709551616 : Nat) : Int) := by decide
    exact Int.emod_eq_of_lt h0 (by omega)
  rw [hmod]
  simp [h1]

/-- `(cu - b).toInt = cu.toInt - k` for a small literal `b` with `k ≤ cu.toInt`. -/
private theorem int64_sub_toInt_of_le {cu b : Int64} {k : Int} (hb : b.toBitVec.toInt = k)
    (hk : 0 ≤ k) (hle : k ≤ cu.toInt) : (cu - b).toInt = cu.toInt - k := by
  have h5 : cu.toBitVec.toInt = cu.toInt := rfl
  have hcu_hi := int64_toInt_lt_twoPow63 cu
  have hsub : (cu - b).toInt = (cu.toBitVec.toInt - b.toBitVec.toInt).bmod (2 ^ 64) := by
    have ht : (cu - b).toInt = (cu.toBitVec - b.toBitVec).toInt := rfl
    rw [ht]
    exact BitVec.toInt_sub
  rw [hsub, h5, hb]
  show (cu.toInt - k).bmod 18446744073709551616 = cu.toInt - k
  exact int_bmod_eq_self_of_lt (by omega) (by omega)

private theorem int64_le0_eq_false_of_pos {cu : Int64} (h : 0 < cu.toInt) : (cu ≤ 0) = false := by
  rw [show (cu ≤ 0) = decide (cu.toInt ≤ (0 : Int64).toInt) from rfl,
      show (0 : Int64).toInt = 0 from rfl, Bool.false_eq_true]
  simp only [decide_eq_true_iff]
  exact propext ⟨fun hp => absurd hp (by omega), fun hf => hf.elim⟩

/-- A literal-decrementing `Int64` stays strictly positive when the original is large enough. -/
private theorem int64_sub_le0_eq_false {cu b : Int64} {k : Int} (hb : b.toBitVec.toInt = k)
    (hk : 0 < k) (hlt : k < cu.toInt) : (cu - b ≤ 0) = false := by
  rw [show (cu - b ≤ 0) = decide ((cu - b).toInt ≤ (0 : Int64).toInt) from rfl,
      show (0 : Int64).toInt = 0 from rfl,
      int64_sub_toInt_of_le hb (Int.le_of_lt hk) (Int.le_of_lt hlt),
      Bool.false_eq_true]
  simp only [decide_eq_true_iff]
  exact propext ⟨fun hp => absurd hp (by omega), fun hf => hf.elim⟩

private theorem int64_not_le0 {cu : Int64} (h : 0 < cu.toInt) : ¬ (cu ≤ 0) := fun hp => by
  rw [int64_le0_eq_false_of_pos h] at hp
  exact Bool.noConfusion hp

private theorem int64_sub1_not_le0 {cu : Int64} (h : 1 < cu.toInt) :
    ¬ (cu - (1 : Int64) ≤ 0) := fun hp => by
  rw [int64_sub_le0_eq_false (k := 1) (b := 1) (by decide) (by omega) (by omega)] at hp
  exact Bool.noConfusion hp

private theorem int64_sub1_toInt (cu : Int64) (h : 1 ≤ cu.toInt) :
    (cu - (1 : Int64)).toInt = cu.toInt - 1 :=
  int64_sub_toInt_of_le (by decide) (by omega) (by omega)

private theorem int64_sub2_not_le0 {cu : Int64} (h : 2 < cu.toInt) :
    ¬ ((cu - (1 : Int64)) - (1 : Int64) ≤ 0) := fun hp => by
  have h1 : (cu - (1 : Int64)).toInt = cu.toInt - 1 := int64_sub1_toInt cu (by omega)
  rw [int64_sub_le0_eq_false (cu := cu - (1 : Int64)) (k := 1) (b := 1) (by decide)
      (by omega) (by omega)] at hp
  exact Bool.noConfusion hp

private theorem int64_sub3_not_le0 {cu : Int64} (h : 3 < cu.toInt) :
    ¬ (((cu - (1 : Int64)) - (1 : Int64)) - (1 : Int64) ≤ 0) := fun hp => by
  have h1 : (cu - (1 : Int64)).toInt = cu.toInt - 1 := int64_sub1_toInt cu (by omega)
  have h2 : ((cu - (1 : Int64)) - (1 : Int64)).toInt = cu.toInt - 2 := by
    rw [int64_sub1_toInt (cu - (1 : Int64)) (by omega)]
    omega
  rw [int64_sub_le0_eq_false (cu := (cu - (1 : Int64)) - (1 : Int64)) (k := 1) (b := 1)
      (by decide) (by omega) (by omega)] at hp
  exact Bool.noConfusion hp

private theorem bv_sub_sub {n : Nat} (x a b : BitVec n) : (x - a) - b = x - (a + b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, ← BitVec.sub_eq_add_neg, ← BitVec.neg_add]

private theorem int64_ext {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b
  simp only [Int64.toBitVec] at h
  exact congrArg Int64.ofUInt64 (congrArg UInt64.ofBitVec h)

/-- Four successive `-1` CU deductions equal a single `-4` deduction. -/
private theorem int64_sub_quad (cu : Int64) :
    (((cu - (1 : Int64)) - (1 : Int64)) - (1 : Int64)) - (1 : Int64) = cu - 4 := by
  apply int64_ext
  show (((cu.toBitVec - (1 : Int64).toBitVec) - (1 : Int64).toBitVec) - (1 : Int64).toBitVec) - (1 : Int64).toBitVec = cu.toBitVec - (4 : Int64).toBitVec
  rw [bv_sub_sub, bv_sub_sub, bv_sub_sub,
      show (1 : Int64).toBitVec + ((1 : Int64).toBitVec + ((1 : Int64).toBitVec + (1 : Int64).toBitVec)) = (4 : Int64).toBitVec from by decide]

private theorem int64_sub_pair (cu : Int64) : (cu - (1 : Int64)) - (1 : Int64) = cu - 2 := by
  apply int64_ext
  show (cu.toBitVec - (1 : Int64).toBitVec) - (1 : Int64).toBitVec = cu.toBitVec - (2 : Int64).toBitVec
  rw [bv_sub_sub, show (1 : Int64).toBitVec + (1 : Int64).toBitVec = (2 : Int64).toBitVec from by decide]

private theorem int64_sub_triple (cu : Int64) :
    ((cu - (1 : Int64)) - (1 : Int64)) - (1 : Int64) = cu - 3 := by
  apply int64_ext
  show ((cu.toBitVec - (1 : Int64).toBitVec) - (1 : Int64).toBitVec) - (1 : Int64).toBitVec = cu.toBitVec - (3 : Int64).toBitVec
  rw [bv_sub_sub, bv_sub_sub,
      show (1 : Int64).toBitVec + ((1 : Int64).toBitVec + (1 : Int64).toBitVec) = (3 : Int64).toBitVec from by decide]

/-! ### 4.6 Exact `Sbpf.runFuel` Semantics of the 4-Op Chain -/

/-- The interleaved single-scratch 16-byte copy program at slot `pc0`. -/
def copy16Program (ver : Version) (pc0 : Nat) (rT rSrc rDst : Reg) (off0 off1 : Int16) :
    VerifiedProgram :=
  straightLineProgram ver pc0
    [.ldx .b8 rT rSrc off0, .stx .b8 rDst rT off0,
     .ldx .b8 rT rSrc off1, .stx .b8 rDst rT off1]

/-- **Exact consensus semantics of the interleaved chain (`copy16Interleaved_runFuel`):**
    executing the 4-op sBPF chain under `Sbpf.runFuel` (raw Agave-style consensus semantics)
    is EXACTLY the interleaved `GuestMem` computation, with precise per-fault `pc`/`cu`
    bookkeeping and the final state `{ rT := q1, mem := m2, pc := +4, cu := -4 }`. -/
theorem copy16Interleaved_runFuel (ver : Version) (sys : SyscallHandler) (st : VmState)
    (rT rSrc rDst : Reg) (off0 off1 : Int16)
    (hneS : rT ≠ rSrc) (hneD : rT ≠ rDst) (hcu : (4 : Int) ≤ st.cu.toInt)
    (hregT : rT.toNat < st.regs.size) :
    Sbpf.runFuel (copy16Program ver st.pc rT rSrc rDst off0 off1) sys 4 st =
      match st.mem.load .b8 (st.getReg rSrc + sextInt64 off0.toInt) with
      | none => .halt .accessViolation { st with cu := st.cu - 1 }
      | some q0 =>
        match st.mem.store .b8 (st.getReg rDst + sextInt64 off0.toInt) q0 with
        | none => .halt .accessViolation { st.setReg rT q0 with cu := st.cu - 2, pc := st.pc + 1 }
        | some m1 =>
          match m1.load .b8 (st.getReg rSrc + sextInt64 off1.toInt) with
          | none => .halt .accessViolation { st.setReg rT q0 with mem := m1, cu := st.cu - 3, pc := st.pc + 2 }
          | some q1 =>
            match m1.store .b8 (st.getReg rDst + sextInt64 off1.toInt) q1 with
            | none => .halt .accessViolation { st with regs := (st.regs.set! rT.toNat q0).set! rT.toNat q1, mem := m1, cu := st.cu - 4, pc := st.pc + 3 }
            | some m2 =>
              .halt .outOfCompute { st with regs := (st.regs.set! rT.toNat q0).set! rT.toNat q1, mem := m2, pc := st.pc + 4, cu := st.cu - 4 } := by
  -- Static program facts
  have hns : (copy16Program ver st.pc rT rSrc rDst off0 off1).numSlots = st.pc + 4 := rfl
  have hpc0 : ¬ (st.pc ≥ (copy16Program ver st.pc rT rSrc rDst off0 off1).numSlots) := by omega
  have hpc1 : ¬ (st.pc + 1 ≥ (copy16Program ver st.pc rT rSrc rDst off0 off1).numSlots) := by omega
  have hpc2 : ¬ (st.pc + 1 + 1 ≥ (copy16Program ver st.pc rT rSrc rDst off0 off1).numSlots) := by omega
  have hpc3 : ¬ (st.pc + 1 + 1 + 1 ≥ (copy16Program ver st.pc rT rSrc rDst off0 off1).numSlots) := by omega
  have i0 : (copy16Program ver st.pc rT rSrc rDst off0 off1).insns[st.pc]! =
      some (Insn.ldx .b8 rT rSrc off0) :=
    straightLineProgram_insns_get ver st.pc _ 0 (by simp)
  have i1 : (copy16Program ver st.pc rT rSrc rDst off0 off1).insns[st.pc + 1]! =
      some (Insn.stx .b8 rDst rT off0) :=
    straightLineProgram_insns_get ver st.pc _ 1 (by simp)
  have i2 : (copy16Program ver st.pc rT rSrc rDst off0 off1).insns[st.pc + 1 + 1]! =
      some (Insn.ldx .b8 rT rSrc off1) :=
    straightLineProgram_insns_get ver st.pc _ 2 (by simp)
  have i3 : (copy16Program ver st.pc rT rSrc rDst off0 off1).insns[st.pc + 1 + 1 + 1]! =
      some (Insn.stx .b8 rDst rT off1) :=
    straightLineProgram_insns_get ver st.pc _ 3 (by simp)
  -- CU guards
  have hc0 : ¬ (st.cu ≤ 0) := int64_not_le0 (by omega)
  have hc1 : ¬ (st.cu - (1 : Int64) ≤ 0) := int64_sub1_not_le0 (by omega)
  have hc2 : ¬ ((st.cu - (1 : Int64)) - (1 : Int64) ≤ 0) := int64_sub2_not_le0 (by omega)
  have hc3 : ¬ (((st.cu - (1 : Int64)) - (1 : Int64)) - (1 : Int64) ≤ 0) :=
    int64_sub3_not_le0 (by omega)
  -- Register non-interference (single scratch rT leaves both bases intact)
  have hneS' : rT.toNat ≠ rSrc.toNat := fun h =>
    hneS (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  have hneD' : rT.toNat ≠ rDst.toNat := fun h =>
    hneD (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  -- The four memory operations (registers normalized to array-index form first)
  simp only [sextInt64, VmState.getReg]
  simp only [Sbpf.runFuel, stepInsn, hc0, hpc0, i0, ite_false, Insn.slots, VmState.getReg,
    VmState.setReg]
  cases hL0 : st.mem.load .b8 (st.regs[rSrc.toNat]! + Int64.toUInt64 (Int64.ofInt off0.toInt)) with
  | none => simp only [hL0]
  | some q0 =>
    have gS : (st.regs.set! rT.toNat q0)[rSrc.toNat]! = st.regs[rSrc.toNat]! :=
      getElem_bang_set_bang_ne st.regs rT.toNat rSrc.toNat q0 (Ne.symm hneS')
    have gD : (st.regs.set! rT.toNat q0)[rDst.toNat]! = st.regs[rDst.toNat]! :=
      getElem_bang_set_bang_ne st.regs rT.toNat rDst.toNat q0 (Ne.symm hneD')
    have gT1 : (st.regs.set! rT.toNat q0)[rT.toNat]! = q0 :=
      Array.getElem!_set!_self st.regs rT.toNat q0 hregT
    simp only [hL0, hc1, hpc1, i1, ite_false, Insn.slots, VmState.getReg, VmState.setReg,
      gT1, gD, Nat.add_assoc]
    cases hS0 : st.mem.store .b8 (st.regs[rDst.toNat]! + Int64.toUInt64 (Int64.ofInt off0.toInt)) q0 with
    | none => simp only [hS0, int64_sub_pair, Nat.reduceAdd]
    | some m1 =>
      simp only [hS0]
      cases hL1 : m1.load .b8 (st.regs[rSrc.toNat]! + Int64.toUInt64 (Int64.ofInt off1.toInt)) with
      | none => simp only [hL1, hc2, hpc2, i2, ite_false, Insn.slots, gS, int64_sub_triple, Nat.reduceAdd]
      | some q1 =>
        have gD2 : ((st.regs.set! rT.toNat q0).set! rT.toNat q1)[rDst.toNat]! = st.regs[rDst.toNat]! := by
          rw [getElem_bang_set_bang_ne _ rT.toNat rDst.toNat q1 (Ne.symm hneD')]
          exact gD
        have gT2 : ((st.regs.set! rT.toNat q0).set! rT.toNat q1)[rT.toNat]! = q1 :=
          Array.getElem!_set!_self (st.regs.set! rT.toNat q0) rT.toNat q1
            (by rw [Array.size_set!]; exact hregT)
        simp only [hL1, hc2, hpc2, i2, ite_false, Insn.slots, gS, gD2, gT2, gT1]
        cases hS1 : m1.store .b8 (st.regs[rDst.toNat]! + Int64.toUInt64 (Int64.ofInt off1.toInt)) q1 with
        | none => simp only [hS1, hc3, hpc3, i3, ite_false, Insn.slots, gD2, gT2, int64_sub_quad, Nat.reduceAdd, Nat.add_assoc]
        | some m2 =>
          simp only [hS1, hc3, hpc3, i3, ite_false, Insn.slots, gD2, gT2, int64_sub_quad, Nat.reduceAdd, Nat.add_assoc]

/-- **Fused-form corollary (`copy16Fused_runFuel`):** under the non-aliasing condition
    `[dst + off0, dst + off0 + 8) ∩ [src + off1, src + off1 + 8) = ∅`, the 4-op mainnet chain
    executes EXACTLY the fused 16-byte pair read + pair write (the `LDP`/`STP` semantics). -/
theorem copy16Fused_runFuel (ver : Version) (sys : SyscallHandler) (st : VmState)
    (rT rSrc rDst : Reg) (off0 off1 : Int16)
    (hneS : rT ≠ rSrc) (hneD : rT ≠ rDst)
    (hcu : (4 : Int) ≤ st.cu.toInt) (hregT : rT.toNat < st.regs.size)
    (hdisj : (st.getReg rDst + sextInt64 off0.toInt).toNat + 8 ≤ (st.getReg rSrc + sextInt64 off1.toInt).toNat ∨
             (st.getReg rSrc + sextInt64 off1.toInt).toNat + 8 ≤ (st.getReg rDst + sextInt64 off0.toInt).toNat) :
    Sbpf.runFuel (copy16Program ver st.pc rT rSrc rDst off0 off1) sys 4 st =
      match st.mem.load .b8 (st.getReg rSrc + sextInt64 off0.toInt) with
      | none => .halt .accessViolation { st with cu := st.cu - 1 }
      | some q0 =>
        match st.mem.store .b8 (st.getReg rDst + sextInt64 off0.toInt) q0 with
        | none => .halt .accessViolation { st.setReg rT q0 with cu := st.cu - 2, pc := st.pc + 1 }
        | some m1 =>
          match st.mem.load .b8 (st.getReg rSrc + sextInt64 off1.toInt) with
          | none => .halt .accessViolation { st.setReg rT q0 with mem := m1, cu := st.cu - 3, pc := st.pc + 2 }
          | some q1 =>
            match m1.store .b8 (st.getReg rDst + sextInt64 off1.toInt) q1 with
            | none => .halt .accessViolation { st with regs := (st.regs.set! rT.toNat q0).set! rT.toNat q1, mem := m1, cu := st.cu - 4, pc := st.pc + 3 }
            | some m2 =>
              .halt .outOfCompute { st with regs := (st.regs.set! rT.toNat q0).set! rT.toNat q1, mem := m2, pc := st.pc + 4, cu := st.cu - 4 } := by
  rw [copy16Interleaved_runFuel ver sys st rT rSrc rDst off0 off1 hneS hneD hcu hregT]
  cases hL0 : st.mem.load .b8 (st.getReg rSrc + sextInt64 off0.toInt) with
  | none => rfl
  | some q0 =>
    dsimp only
    cases hS0 : st.mem.store .b8 (st.getReg rDst + sextInt64 off0.toInt) q0 with
    | none => rfl
    | some m1 =>
      dsimp only
      rw [guestMem_store_load_disjoint hS0 hdisj]

/-! ### 4.7 Unmodified-`LNSym` Machine-Level Realization: `LDP` + `STP` vs 4× `LDR`/`STR` -/

/-- A single-byte write never disturbs a read at a different address (`Memory` is a
    plain byte store, so this is function-update non-interference). -/
private theorem memory_read_write_ne (m : Memory) (a1 a2 : BitVec 64) (v : BitVec 8)
    (h : a1 ≠ a2) : (m.write a2 v).read a1 = m.read a1 := by
  show read_store a1 (write_store a2 v m) = read_store a1 m
  simp only [read_store, write_store]
  rw [if_neg h]

/-- `wa + (j + 1)` in `BitVec 64` splits as `(wa + 1) + j` (modular associativity). -/
private theorem bv64_succ_add (wa : BitVec 64) (j : Nat) :
    (wa + 1#64) + BitVec.ofNat 64 j = wa + BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Reading one byte at `ra` through a little-endian `wn`-byte write at `[wa, wa + wn)`:
    untouched whenever `ra` misses every written byte address. -/
private theorem memory_read_write_bytes_ne : ∀ (wn : Nat) (m : Memory)
    (val : BitVec (wn * 8)) (ra wa : BitVec 64),
    (∀ j, j < wn → ra ≠ wa + BitVec.ofNat 64 j) →
    (m.write_bytes wn wa val).read ra = m.read ra := by
  intro wn
  induction wn with
  | zero => intro m val ra wa _; rfl
  | succ wn ih =>
    intro m val ra wa h
    rw [Memory.write_bytes_succ]
    have hshift : ∀ j, j < wn → ra ≠ (wa + 1#64) + BitVec.ofNat 64 j := by
      intro j hj
      have h1 := h (j + 1) (by omega)
      rwa [← bv64_succ_add wa j] at h1
    rw [ih (m.write wa (BitVec.extractLsb' 0 8 val))
      (BitVec.setWidth (wn * 8) (val >>> 8)) ra (wa + 1#64) hshift]
    exact memory_read_write_ne m ra wa (BitVec.extractLsb' 0 8 val)
      (fun heq => h 0 (by omega) (by rw [heq, BitVec.add_zero]))

/-- **Exact `LNSym` byte-address disjointness:** the 8-byte windows `[ra, ra + 8)` and
    `[wa, wa + 8)` share no byte address (stated over `BitVec 64` addition, covering
    wraparound exactly). -/
def bv64Win8Disjoint (ra wa : BitVec 64) : Prop :=
  ∀ i j : Nat, i < 8 → j < 8 → ra + BitVec.ofNat 64 i ≠ wa + BitVec.ofNat 64 j

/-- An 8-byte read at `ra` is unaffected by an 8-byte write at a byte-disjoint `wa`. -/
theorem memory_read_bytes_write_bytes_disjoint (m : Memory) (v : BitVec 64) (ra wa : BitVec 64)
    (h : bv64Win8Disjoint ra wa) :
    m.read_bytes 8 ra = (m.write_bytes 8 wa v).read_bytes 8 ra := by
  have key : ∀ (n : Nat) (m : Memory) (v : BitVec 64) (ra wa : BitVec 64),
      (∀ i j, i < n → j < 8 → ra + BitVec.ofNat 64 i ≠ wa + BitVec.ofNat 64 j) →
      m.read_bytes n ra = (m.write_bytes 8 wa v).read_bytes n ra := by
    intro n
    induction n with
    | zero => intro m v ra wa _; rfl
    | succ n ih =>
      intro m v ra wa h
      have hshift : ∀ i j, i < n → j < 8 →
          (ra + 1#64) + BitVec.ofNat 64 i ≠ wa + BitVec.ofNat 64 j := by
        intro i j hi hj
        have h1 := h (i + 1) j (by omega) hj
        rwa [← bv64_succ_add ra i] at h1
      rw [show m.read_bytes (n + 1) ra =
            BitVec.cast (by omega) (m.read_bytes n (ra + 1#64) ++ m.read ra) from rfl,
          show (m.write_bytes 8 wa v).read_bytes (n + 1) ra =
            BitVec.cast (by omega) ((m.write_bytes 8 wa v).read_bytes n (ra + 1#64) ++
              (m.write_bytes 8 wa v).read ra) from rfl,
          ih m v (ra + 1#64) wa hshift,
          memory_read_write_bytes_ne 8 m v ra wa
            (fun j hj heq => h 0 j (by omega) hj (by rw [BitVec.add_zero]; exact heq))]
  exact key 8 m v ra wa (fun i j hi hj => h i j hi hj)

/-- Literal address arithmetic: four `+4` PC steps equal one `+16` step. -/
private theorem bv64_add4x4 (a : BitVec 64) : a + 4#64 + 4#64 + 4#64 + 4#64 = a + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Literal address arithmetic: two `+4` PC steps equal one `+8` step. -/
private theorem bv64_add4x2 (a : BitVec 64) : a + 4#64 + 4#64 = a + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `signExtend` of a 7-bit nonnegative offset equals `zeroExtend` of its 12-bit spelling. -/
private theorem signExtend_imm7_eq_zeroExtend_imm12 (k : Nat) (hk : k < 64) :
    BitVec.signExtend 64 (BitVec.ofNat 7 k) = BitVec.zeroExtend 64 (BitVec.ofNat 12 k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hmsb : (BitVec.ofNat 7 k).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_ofNat, show (6 : Nat) < 7 by decide, decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow (by omega)
  by_cases h7 : i < 7
  · simp [h7, show i < 12 by omega]
  · simp only [h7, decide_false, ↓reduceIte, hmsb]
    by_cases h12 : i < 12
    · simp only [h12, decide_true, Bool.true_and]
      have hpow : k < 2 ^ i :=
        Nat.lt_of_lt_of_le (by omega : k < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_lt_two_pow hpow).symm
    · simp [h12]

/-- `base + #(k * 8) + 8 = base + #((k + 1) * 8)` for 12-bit offset spellings. -/
private theorem offset_add_8_eq (base : BitVec 64) (k : Nat) (hk : k < 64) :
    base + (BitVec.zeroExtend 64 (BitVec.ofNat 12 k) <<< 3) + 8#64 =
    base + (BitVec.zeroExtend 64 (BitVec.ofNat 12 (k + 1)) <<< 3) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
             BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **Crown Part-2 `LNSym` theorem (`ldpStp_eq_ldrStr_interleaved`):**
    Over 100% unmodified `LNSym` (`run`), executing the 2-instruction fused pair
      `LDP xTmp, xT, [xSrc, #(ko * 8)]`
      `STP xTmp, xT, [xDst, #(kd * 8)]`
    produces the EXACT same guest-visible registers and memory as the 4-instruction
    interleaved single-scratch chain
      `LDR xT, [xSrc, #(ko * 8)];  STR xT, [xDst, #(kd * 8)];`
      `LDR xT, [xSrc, #((ko + 1) * 8)];  STR xT, [xDst, #((kd + 1) * 8)]`
    whenever the first destination write `[xDst + kd*8, +8)` is byte-disjoint from the second
    source read `[xSrc + (ko+1)*8, +8)` — with `xTmp` (the fused side's extra load target)
    the only register on which the two sequences may differ! -/
theorem ldpStp_eq_ldrStr_interleaved (s1 s2 : ArmState) (addr1 addr2 : BitVec 64)
    (xTmp xT xSrc xDst : BitVec 5) (ko kd : Nat) (hko : ko < 64) (hkd : kd < 64)
    (h_ne : xTmp ≠ xT) (h_t_src : xT ≠ xSrc) (h_t_dst : xT ≠ xDst) (h_tmp_dst : xTmp ≠ xDst)
    (h_tmp : xTmp ≠ 31#5) (h_t : xT ≠ 31#5) (h_src : xSrc ≠ 31#5) (h_dst : xDst ≠ 31#5)
    (h_mem : s1.mem = s2.mem)
    (h_gprs : ∀ reg : BitVec 5, r (.GPR reg) s1 = r (.GPR reg) s2)
    (hdisj : bv64Win8Disjoint
      (r (.GPR xDst) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3))
      (r (.GPR xSrc) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3) + 8#64))
    (h_err1 : r .ERR s1 = .None) (h_pc1 : r .PC s1 = addr1)
    (h_prog1 : ProgramLoadedAt s1 addr1
      [encodeLdp64Signed xTmp xT xSrc (BitVec.ofNat 7 ko),
       encodeStp64Signed xTmp xT xDst (BitVec.ofNat 7 kd)])
    (h_err2 : r .ERR s2 = .None) (h_pc2 : r .PC s2 = addr2)
    (h_prog2 : ProgramLoadedAt s2 addr2
      [encodeLdr64 xT xSrc (BitVec.ofNat 12 ko), encodeStr64 xT xDst (BitVec.ofNat 12 kd),
       encodeLdr64 xT xSrc (BitVec.ofNat 12 (ko + 1)), encodeStr64 xT xDst (BitVec.ofNat 12 (kd + 1))]) :
    let sPair := _root_.run 2 s1
    let sQuad := _root_.run 4 s2
    r .ERR sPair = .None ∧ r .ERR sQuad = .None ∧
    r .PC sPair = addr1 + 8#64 ∧ r .PC sQuad = addr2 + 16#64 ∧
    (∀ reg : BitVec 5, reg ≠ xTmp → r (.GPR reg) sPair = r (.GPR reg) sQuad) ∧
    sPair.mem = sQuad.mem := by
  -- ===== Offset bridges =====
  have hse_ko := signExtend_imm7_eq_zeroExtend_imm12 ko hko
  have hse_kd := signExtend_imm7_eq_zeroExtend_imm12 kd hkd
  have hgPC : ∀ {g : BitVec 5}, StateField.GPR g ≠ StateField.PC :=
    fun h => StateField.noConfusion h
  have hgERR : ∀ {g : BitVec 5}, StateField.ERR ≠ StateField.GPR g :=
    fun h => StateField.noConfusion h
  have hr_err_mem : ∀ (st : ArmState) (m : Memory), r .ERR { st with mem := m } = r .ERR st := by
    intro st m; simp [r, read_base_error]
  have hr_gpr_mem : ∀ (st : ArmState) (m : Memory) (reg : BitVec 5),
      r (.GPR reg) { st with mem := m } = r (.GPR reg) st := by
    intro st m reg; simp [r, read_base_gpr]
  -- ===== 2-insn side: LDP; STP =====
  have hf1 : fetch_inst addr1 s1 = some (encodeLdp64Signed xTmp xT xSrc (BitVec.ofNat 7 ko)) :=
    h_prog1.fetch_zero
  have hldp := stepi_encodeLdp64Signed s1 addr1 xTmp xT xSrc (BitVec.ofNat 7 ko)
    h_ne h_tmp h_t h_src h_err1 h_pc1 hf1
  have sa_err : r .ERR (stepi s1) = .None := by
    show r .ERR (stepi s1) = .None
    rw [hldp, r_of_w_different (by decide), r_of_w_different hgERR, r_of_w_different hgERR]
    exact h_err1
  have sa_pc : r .PC (stepi s1) = addr1 + 4#64 := by
    show r .PC (stepi s1) = _
    rw [hldp, r_of_w_same]
  have sa_prog : (stepi s1).program = s1.program := by
    show (stepi s1).program = _
    rw [hldp]; simp [w_program]
  have sa_mem : (stepi s1).mem = s1.mem := by
    show (stepi s1).mem = _
    rw [hldp]; simp [w, write_base_pc, write_base_gpr]
  have sa_xTmp : r (.GPR xTmp) (stepi s1) =
      s1.mem.read_bytes 8 (r (.GPR xSrc) s1 + (BitVec.signExtend 64 (BitVec.ofNat 7 ko) <<< 3)) := by
    show r (.GPR xTmp) (stepi s1) = _
    rw [hldp, r_of_w_different hgPC, r_of_w_different (fun h => h_ne (StateField.GPR.inj h)),
      r_of_w_same]
  have sa_xT : r (.GPR xT) (stepi s1) =
      s1.mem.read_bytes 8 (r (.GPR xSrc) s1 + (BitVec.signExtend 64 (BitVec.ofNat 7 ko) <<< 3) + 8#64) := by
    show r (.GPR xT) (stepi s1) = _
    rw [hldp, r_of_w_different hgPC, r_of_w_same]
  have sa_gpr : ∀ g : BitVec 5, g ≠ xTmp → g ≠ xT → r (.GPR g) (stepi s1) = r (.GPR g) s1 := by
    intro g h1 h2
    show r (.GPR g) (stepi s1) = _
    rw [hldp, r_of_w_different hgPC,
      r_of_w_different (fun h => h2 (StateField.GPR.inj h)),
      r_of_w_different (fun h => h1 (StateField.GPR.inj h))]
  have hf1a : fetch_inst (addr1 + 4#64) (stepi s1) =
      some (encodeStp64Signed xTmp xT xDst (BitVec.ofNat 7 kd)) := by
    show fetch_inst (addr1 + 4#64) (stepi s1) = _
    rw [fetch_inst_from_program, sa_prog, ← fetch_inst_from_program]
    exact (ProgramLoadedAt.tail h_prog1).fetch_zero
  have hstp := stepi_encodeStp64Signed (stepi s1) (addr1 + 4#64) xTmp xT xDst
    (BitVec.ofNat 7 kd) h_tmp h_t h_dst sa_err sa_pc hf1a
  have sb_err : r .ERR (stepi (stepi s1)) = .None := by
    show r .ERR (stepi (stepi s1)) = .None
    rw [hstp, r_of_w_different (by decide), hr_err_mem]
    exact sa_err
  have sb_pc : r .PC (stepi (stepi s1)) = addr1 + 4#64 + 4#64 := by
    show r .PC (stepi (stepi s1)) = _
    rw [hstp, r_of_w_same]
  have sb_gpr : ∀ g : BitVec 5, r (.GPR g) (stepi (stepi s1)) = r (.GPR g) (stepi s1) := by
    intro g
    show r (.GPR g) (stepi (stepi s1)) = _
    rw [hstp, r_of_w_different hgPC, hr_gpr_mem]
  -- ===== 4-insn side: LDR; STR; LDR; STR =====
  have hg1 : fetch_inst addr2 s2 = some (encodeLdr64 xT xSrc (BitVec.ofNat 12 ko)) :=
    h_prog2.fetch_zero
  have hldr1 := stepi_encodeLdr64 s2 addr2 xT xSrc (BitVec.ofNat 12 ko) h_t h_src h_err2 h_pc2 hg1
  have t1_err : r .ERR (stepi s2) = .None := by
    show r .ERR (stepi s2) = .None
    rw [hldr1, r_of_w_different (by decide), r_of_w_different hgERR]
    exact h_err2
  have t1_pc : r .PC (stepi s2) = addr2 + 4#64 := by
    show r .PC (stepi s2) = _
    rw [hldr1, r_of_w_same]
  have t1_prog : (stepi s2).program = s2.program := by
    show (stepi s2).program = _
    rw [hldr1]; simp [w_program]
  have t1_mem : (stepi s2).mem = s2.mem := by
    show (stepi s2).mem = _
    rw [hldr1]; simp [w, write_base_pc, write_base_gpr]
  have t1_xT : r (.GPR xT) (stepi s2) =
      s2.mem.read_bytes 8 (r (.GPR xSrc) s2 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3)) := by
    show r (.GPR xT) (stepi s2) = _
    rw [hldr1, r_of_w_different hgPC, r_of_w_same]
  have t1_gpr : ∀ g : BitVec 5, g ≠ xT → r (.GPR g) (stepi s2) = r (.GPR g) s2 := by
    intro g h2
    show r (.GPR g) (stepi s2) = _
    rw [hldr1, r_of_w_different hgPC, r_of_w_different (fun h => h2 (StateField.GPR.inj h))]
  have hg2 : fetch_inst (addr2 + 4#64) (stepi s2) =
      some (encodeStr64 xT xDst (BitVec.ofNat 12 kd)) := by
    show fetch_inst (addr2 + 4#64) (stepi s2) = _
    rw [fetch_inst_from_program, t1_prog, ← fetch_inst_from_program]
    exact (ProgramLoadedAt.tail h_prog2).fetch_zero
  have hstr1 := stepi_encodeStr64 (stepi s2) (addr2 + 4#64) xT xDst (BitVec.ofNat 12 kd) h_t h_dst
    t1_err t1_pc hg2
  have t2_err : r .ERR (stepi (stepi s2)) = .None := by
    show r .ERR (stepi (stepi s2)) = .None
    rw [hstr1, r_of_w_different (by decide), hr_err_mem]
    exact t1_err
  have t2_pc : r .PC (stepi (stepi s2)) = addr2 + 4#64 + 4#64 := by
    show r .PC (stepi (stepi s2)) = _
    rw [hstr1, r_of_w_same]
  have t2_prog : (stepi (stepi s2)).program = s2.program := by
    show (stepi (stepi s2)).program = _
    rw [hstr1]; simp only [w_program]; exact t1_prog
  have t2_gpr : ∀ g : BitVec 5, r (.GPR g) (stepi (stepi s2)) = r (.GPR g) (stepi s2) := by
    intro g
    show r (.GPR g) (stepi (stepi s2)) = _
    rw [hstr1, r_of_w_different hgPC, hr_gpr_mem]
  have hg3 : fetch_inst (addr2 + 4#64 + 4#64) (stepi (stepi s2)) =
      some (encodeLdr64 xT xSrc (BitVec.ofNat 12 (ko + 1))) := by
    show fetch_inst (addr2 + 4#64 + 4#64) (stepi (stepi s2)) = _
    rw [fetch_inst_from_program, t2_prog, ← fetch_inst_from_program]
    exact (ProgramLoadedAt.tail (ProgramLoadedAt.tail h_prog2)).fetch_zero
  have hldr2 := stepi_encodeLdr64 (stepi (stepi s2)) (addr2 + 4#64 + 4#64) xT xSrc
    (BitVec.ofNat 12 (ko + 1)) h_t h_src t2_err t2_pc hg3
  have t3_err : r .ERR (stepi (stepi (stepi s2))) = .None := by
    show r .ERR (stepi (stepi (stepi s2))) = .None
    rw [hldr2, r_of_w_different (by decide), r_of_w_different hgERR]
    exact t2_err
  have t3_pc : r .PC (stepi (stepi (stepi s2))) = addr2 + 4#64 + 4#64 + 4#64 := by
    show r .PC (stepi (stepi (stepi s2))) = _
    rw [hldr2, r_of_w_same]
  have t3_prog : (stepi (stepi (stepi s2))).program = s2.program := by
    show (stepi (stepi (stepi s2))).program = _
    rw [hldr2]; simp only [w_program]; exact t2_prog
  have t3_gpr : ∀ g : BitVec 5, g ≠ xT →
      r (.GPR g) (stepi (stepi (stepi s2))) = r (.GPR g) (stepi (stepi s2)) := by
    intro g h2
    show r (.GPR g) (stepi (stepi (stepi s2))) = _
    rw [hldr2, r_of_w_different hgPC, r_of_w_different (fun h => h2 (StateField.GPR.inj h))]
  have t3_mem : (stepi (stepi (stepi s2))).mem = (stepi (stepi s2)).mem := by
    show (stepi (stepi (stepi s2))).mem = _
    rw [hldr2]; simp [w, write_base_pc, write_base_gpr]
  have hg4 : fetch_inst (addr2 + 4#64 + 4#64 + 4#64) (stepi (stepi (stepi s2))) =
      some (encodeStr64 xT xDst (BitVec.ofNat 12 (kd + 1))) := by
    show fetch_inst (addr2 + 4#64 + 4#64 + 4#64) (stepi (stepi (stepi s2))) = _
    rw [fetch_inst_from_program, t3_prog, ← fetch_inst_from_program]
    exact (ProgramLoadedAt.tail (ProgramLoadedAt.tail (ProgramLoadedAt.tail h_prog2))).fetch_zero
  have hstr2 := stepi_encodeStr64 (stepi (stepi (stepi s2))) (addr2 + 4#64 + 4#64 + 4#64) xT xDst
    (BitVec.ofNat 12 (kd + 1)) h_t h_dst t3_err t3_pc hg4
  have t4_err : r .ERR (stepi (stepi (stepi (stepi s2)))) = .None := by
    show r .ERR (stepi (stepi (stepi (stepi s2)))) = .None
    rw [hstr2, r_of_w_different (by decide), hr_err_mem]
    exact t3_err
  have t4_pc : r .PC (stepi (stepi (stepi (stepi s2)))) =
      addr2 + 4#64 + 4#64 + 4#64 + 4#64 := by
    show r .PC (stepi (stepi (stepi (stepi s2)))) = _
    rw [hstr2, r_of_w_same]
  have t4_gpr : ∀ g : BitVec 5,
      r (.GPR g) (stepi (stepi (stepi (stepi s2)))) = r (.GPR g) (stepi (stepi (stepi s2))) := by
    intro g
    show r (.GPR g) (stepi (stepi (stepi (stepi s2)))) = _
    rw [hstr2, r_of_w_different hgPC, hr_gpr_mem]
  -- ===== Memory agreement =====
  have hsrc : r (.GPR xSrc) s2 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3) =
      r (.GPR xSrc) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3) := by
    rw [h_gprs xSrc]
  have hdst : r (.GPR xDst) s2 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3) =
      r (.GPR xDst) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3) := by
    rw [h_gprs xDst]
  -- t2 memory: the first STR stores the first LDR's value at the canonical dstA
  have t2_mem : (stepi (stepi s2)).mem =
      s2.mem.write_bytes 8 (r (.GPR xDst) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3))
        (s2.mem.read_bytes 8 (r (.GPR xSrc) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3))) := by
    show (stepi (stepi s2)).mem = _
    rw [hstr1, ArmState.mem_w_eq_mem]
    show (stepi s2).mem.write_bytes 8
        (r (.GPR xDst) (stepi s2) + BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3)
        (r (.GPR xT) (stepi s2)) = _
    rw [t1_mem, t1_gpr xDst (Ne.symm h_t_dst), hdst, t1_xT, hsrc]
  -- second LDR reads through the first STR: the disjointness bridge
  have t3_val : r (.GPR xT) (stepi (stepi (stepi s2))) =
      s2.mem.read_bytes 8
        (r (.GPR xSrc) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3) + 8#64) := by
    show r (.GPR xT) (stepi (stepi (stepi s2))) = _
    rw [hldr2, r_of_w_different hgPC, r_of_w_same]
    show (stepi (stepi s2)).mem.read_bytes 8
        (r (.GPR xSrc) (stepi (stepi s2)) + BitVec.zeroExtend 64 (BitVec.ofNat 12 (ko + 1)) <<< 3) = _
    rw [t2_gpr xSrc, t1_gpr xSrc (Ne.symm h_t_src),
      ← offset_add_8_eq (r (.GPR xSrc) s2) ko hko, hsrc, t2_mem]
    exact (memory_read_bytes_write_bytes_disjoint s2.mem _
      (r (.GPR xSrc) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3) + 8#64)
      (r (.GPR xDst) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3))
      (fun i j hi hj heq => hdisj j i hj hi heq.symm)).symm
  -- t4 memory: both stores at dstA and dstA + 8
  have t4_mem : (stepi (stepi (stepi (stepi s2)))).mem =
      (s2.mem.write_bytes 8 (r (.GPR xDst) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3))
        (s2.mem.read_bytes 8 (r (.GPR xSrc) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3)))).write_bytes 8
        (r (.GPR xDst) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 kd) <<< 3) + 8#64)
        (s2.mem.read_bytes 8 (r (.GPR xSrc) s1 + (BitVec.zeroExtend 64 (BitVec.ofNat 12 ko) <<< 3) + 8#64)) := by
    show (stepi (stepi (stepi (stepi s2)))).mem = _
    rw [hstr2, ArmState.mem_w_eq_mem]
    dsimp only
    rw [t3_gpr xDst (Ne.symm h_t_dst), t2_gpr xDst, t1_gpr xDst (Ne.symm h_t_dst),
      ← offset_add_8_eq (r (.GPR xDst) s2) kd hkd, hdst, t3_val, t3_mem, t2_mem]
  -- LDP;STP memory: both stores at dstA' and dstA' + 8 (signExtend spelling)
  have sb_mem : (stepi (stepi s1)).mem =
      (s1.mem.write_bytes 8 (r (.GPR xDst) s1 + (BitVec.signExtend 64 (BitVec.ofNat 7 kd) <<< 3))
        (s1.mem.read_bytes 8 (r (.GPR xSrc) s1 + (BitVec.signExtend 64 (BitVec.ofNat 7 ko) <<< 3)))).write_bytes 8
        (r (.GPR xDst) s1 + (BitVec.signExtend 64 (BitVec.ofNat 7 kd) <<< 3) + 8#64)
        (s1.mem.read_bytes 8 (r (.GPR xSrc) s1 + (BitVec.signExtend 64 (BitVec.ofNat 7 ko) <<< 3) + 8#64)) := by
    show (stepi (stepi s1)).mem = _
    rw [hstp, ArmState.mem_w_eq_mem]
    dsimp only
    rw [sa_mem, sa_gpr xDst (Ne.symm h_tmp_dst) (Ne.symm h_t_dst), sa_xTmp, sa_xT]
  -- ===== Conclude =====
  have hrun2 : _root_.run 2 s1 = stepi (stepi s1) := rfl
  have hrun4 : _root_.run 4 s2 = stepi (stepi (stepi (stepi s2))) := rfl
  dsimp only
  rw [hrun2, hrun4]
  refine ⟨sb_err, t4_err, ?_, ?_, ?_, ?_⟩
  · rw [sb_pc]; exact bv64_add4x2 addr1
  · rw [t4_pc]; exact bv64_add4x4 addr2
  · intro reg hreg
    rw [sb_gpr reg]
    by_cases hxT : reg = xT
    · subst hxT
      rw [sa_xT, t4_gpr reg, t3_val, hse_ko, h_mem]
    · rw [sa_gpr reg hreg hxT, h_gprs reg, ← t1_gpr reg hxT, ← t2_gpr reg, ← t3_gpr reg hxT,
        ← t4_gpr reg]
  · rw [sb_mem, hse_ko, hse_kd, h_mem, t4_mem]

#trjitt_verify_axioms readU64LE_writeBytesLE_b8_disjoint
#trjitt_verify_axioms memRegion_offsetOf_some
#trjitt_verify_axioms offsetOf_pair_disjoint
#trjitt_verify_axioms guestMem_store_load_disjoint
#trjitt_verify_axioms guestCopyPair_fused_eq_interleaved
#trjitt_verify_axioms guestCopy16_fused_eq_interleaved
#trjitt_verify_axioms straightLineProgram_numSlots
#trjitt_verify_axioms straightLineProgram_insns_get
#trjitt_verify_axioms copy16Interleaved_runFuel
#trjitt_verify_axioms copy16Fused_runFuel
#trjitt_verify_axioms memory_read_bytes_write_bytes_disjoint
#trjitt_verify_axioms ldpStp_eq_ldrStr_interleaved

/-! ## 5. 3-Operand `LEA` Fusion (66,853 Sites)

`mov64 rD, rS; add64_i rD, imm` (with `rD ≠ rS`, the shape LLVM emits for address
materialization) computes `rS + sext32 imm` in `rD` across 2 slots / 2 CU. All three
backends realize it as ONE instruction: ARMv8-A `ADD/SUB Xd, Xn, #imm12` (the `MOV` half
degenerates to the register operand) and x86-64 `LEA rD, [rS + disp]`. -/

/-- **Guest-level `LEA` (`lea2op_runFuel`):** the 2-op sBPF chain computes exactly
    `rS + sext32 imm` in `rD` with `pc := +2`, `cu := -2`, everything else untouched. -/
theorem lea2op_runFuel (ver : Version) (sys : SyscallHandler) (st : VmState)
    (rD rS : Reg) (imm : Int32)
    (hcu : (2 : Int) ≤ st.cu.toInt) :
    Sbpf.runFuel (straightLineProgram ver st.pc
        [Insn.alu64Reg .mov rD rS, Insn.alu64Imm .add rD imm]) sys 2 st =
      .halt .outOfCompute
        { st with
          regs := st.regs.set! rD.toNat (st.regs[rS.toNat]! + sext32To64 imm)
          pc := st.pc + 2
          cu := st.cu - 2 } := by
  have hns : (straightLineProgram ver st.pc
      [Insn.alu64Reg .mov rD rS, Insn.alu64Imm .add rD imm]).numSlots = st.pc + 2 := rfl
  have hpc0 : ¬ (st.pc ≥ (straightLineProgram ver st.pc
      [Insn.alu64Reg .mov rD rS, Insn.alu64Imm .add rD imm]).numSlots) := by omega
  have hpc1 : ¬ (st.pc + 1 ≥ (straightLineProgram ver st.pc
      [Insn.alu64Reg .mov rD rS, Insn.alu64Imm .add rD imm]).numSlots) := by omega
  have i0 : (straightLineProgram ver st.pc
      [Insn.alu64Reg .mov rD rS, Insn.alu64Imm .add rD imm]).insns[st.pc]! =
      some (Insn.alu64Reg .mov rD rS) := straightLineProgram_insns_get ver st.pc _ 0 (by simp)
  have i1 : (straightLineProgram ver st.pc
      [Insn.alu64Reg .mov rD rS, Insn.alu64Imm .add rD imm]).insns[st.pc + 1]! =
      some (Insn.alu64Imm .add rD imm) := straightLineProgram_insns_get ver st.pc _ 1 (by simp)
  have hc0 : ¬ (st.cu ≤ 0) := int64_not_le0 (by omega)
  have hc1 : ¬ (st.cu - (1 : Int64) ≤ 0) := int64_sub1_not_le0 (by omega)
  have hm : (st.regs.set! rD.toNat (st.regs[rS.toNat]!)).set! rD.toNat
      ((st.regs.set! rD.toNat (st.regs[rS.toNat]!))[rD.toNat]! + sext32To64 imm) =
      st.regs.set! rD.toNat (st.regs[rS.toNat]! + sext32To64 imm) := by
    by_cases hb : rD.toNat < st.regs.size
    · rw [Array.getElem!_set!_self _ _ _ hb]
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
    · have hle : st.regs.size ≤ rD.toNat := by omega
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le hle]
  simp only [Sbpf.runFuel, stepInsn, hc0, hpc0, i0, hc1, hpc1, i1, ite_false, Insn.slots,
    VmState.getReg, VmState.setReg, evalAlu64, hm, int64_sub_pair, Nat.add_assoc,
    Nat.reduceAdd]

/-- **ARMv8-A `LEA` fusion, ADD form (`armLea2op_add_eq`):** the single instruction
    `ADD Xd, Xn, #k` (`k < 4096`; `MOV Xd, Xn` is the `ADD Xd, Xn, #0` alias) produces the
    exact same registers and memory as the 2-instruction `ADD Xd, Xn, #0; ADD Xd, Xd, #k`,
    in 4 vs 8 bytes of code. -/
theorem armLea2op_add_eq (s1 s2 : ArmState) (addr1 addr2 : BitVec 64) (xd xs : BitVec 5)
    (k : Nat) (hk : k < 4096)
    (h_xd : xd ≠ 31#5) (h_xs : xs ≠ 31#5)
    (h_mem : s1.mem = s2.mem)
    (h_gprs : ∀ reg : BitVec 5, r (.GPR reg) s1 = r (.GPR reg) s2)
    (h_err1 : r .ERR s1 = .None) (h_pc1 : r .PC s1 = addr1)
    (h_prog1 : ProgramLoadedAt s1 addr1 [encodeAddImm64 xd xs (BitVec.ofNat 12 k) 0#1])
    (h_err2 : r .ERR s2 = .None) (h_pc2 : r .PC s2 = addr2)
    (h_prog2 : ProgramLoadedAt s2 addr2
      [encodeAddImm64 xd xs 0#12 0#1, encodeAddImm64 xd xd (BitVec.ofNat 12 k) 0#1]) :
    let s1' := _root_.run 1 s1
    let s2' := _root_.run 2 s2
    r .ERR s1' = .None ∧ r .ERR s2' = .None ∧
    r .PC s1' = addr1 + 4#64 ∧ r .PC s2' = addr2 + 8#64 ∧
    (∀ reg : BitVec 5, r (.GPR reg) s1' = r (.GPR reg) s2') ∧
    s1'.mem = s2'.mem := by
  have hgPC : ∀ {g : BitVec 5}, StateField.GPR g ≠ StateField.PC :=
    fun h => StateField.noConfusion h
  have hgERR : ∀ {g : BitVec 5}, StateField.ERR ≠ StateField.GPR g :=
    fun h => StateField.noConfusion h
  have hz12 : BitVec.zeroExtend 64 (0#12) = 0#64 := by decide
  -- 1-insn side
  have hadd1 := stepi_encodeAddImm64 s1 addr1 xd xs (BitVec.ofNat 12 k)
    h_xd h_err1 h_pc1 h_prog1.fetch_zero
  -- 2-insn side: MOV (ADD #0) then ADD #k
  have hadd2a := stepi_encodeAddImm64 s2 addr2 xd xs 0#12 h_xd h_err2 h_pc2 h_prog2.fetch_zero
  have s2a_err : r .ERR (stepi s2) = .None := by
    show r .ERR (stepi s2) = .None
    rw [hadd2a, r_of_w_different hgERR, r_of_w_different (by decide)]
    exact h_err2
  have s2a_pc : r .PC (stepi s2) = addr2 + 4#64 := by
    show r .PC (stepi s2) = _
    rw [hadd2a, r_of_w_different (Ne.symm hgPC), r_of_w_same]
  have s2a_prog : (stepi s2).program = s2.program := by
    show (stepi s2).program = _
    rw [hadd2a]; simp only [w_program]
  have hf2b : fetch_inst (addr2 + 4#64) (stepi s2) =
      some (encodeAddImm64 xd xd (BitVec.ofNat 12 k) 0#1) := by
    show fetch_inst (addr2 + 4#64) (stepi s2) = _
    rw [fetch_inst_from_program, s2a_prog, ← fetch_inst_from_program]
    exact (ProgramLoadedAt.tail h_prog2).fetch_zero
  have hadd2b := stepi_encodeAddImm64 (stepi s2) (addr2 + 4#64) xd xd (BitVec.ofNat 12 k)
    h_xd s2a_err s2a_pc hf2b
  have s1a_err : r .ERR (stepi s1) = .None := by
    show r .ERR (stepi s1) = .None
    rw [hadd1, r_of_w_different hgERR, r_of_w_different (by decide)]
    exact h_err1
  have s1a_pc : r .PC (stepi s1) = addr1 + 4#64 := by
    show r .PC (stepi s1) = _
    rw [hadd1, r_of_w_different (Ne.symm hgPC), r_of_w_same]
  have s1a_xd : r (.GPR xd) (stepi s1) =
      r (.GPR xs) s1 + BitVec.zeroExtend 64 (BitVec.ofNat 12 k) := by
    show r (.GPR xd) (stepi s1) = _
    rw [hadd1, r_of_w_same]
  have s2b_err : r .ERR (stepi (stepi s2)) = .None := by
    show r .ERR (stepi (stepi s2)) = .None
    rw [hadd2b, r_of_w_different hgERR, r_of_w_different (by decide)]
    exact s2a_err
  have s2b_pc : r .PC (stepi (stepi s2)) = addr2 + 4#64 + 4#64 := by
    show r .PC (stepi (stepi s2)) = _
    rw [hadd2b, r_of_w_different (Ne.symm hgPC), r_of_w_same]
  have s2b_xd : r (.GPR xd) (stepi (stepi s2)) =
      r (.GPR xs) s2 + BitVec.zeroExtend 64 (BitVec.ofNat 12 k) := by
    show r (.GPR xd) (stepi (stepi s2)) = _
    rw [hadd2b, r_of_w_same, hadd2a, r_of_w_same,
      hz12, BitVec.add_zero]
  have s1a_gpr : ∀ g : BitVec 5, g ≠ xd → r (.GPR g) (stepi s1) = r (.GPR g) s1 := by
    intro g hg
    show r (.GPR g) (stepi s1) = _
    rw [hadd1, r_of_w_different (show StateField.GPR g ≠ StateField.GPR xd from fun h => hg (StateField.GPR.inj h)), r_of_w_different hgPC]
  have s2b_gpr : ∀ g : BitVec 5, g ≠ xd → r (.GPR g) (stepi (stepi s2)) = r (.GPR g) s2 := by
    intro g hg
    show r (.GPR g) (stepi (stepi s2)) = _
    rw [hadd2b, r_of_w_different (show StateField.GPR g ≠ StateField.GPR xd from fun h => hg (StateField.GPR.inj h)), r_of_w_different hgPC,
      hadd2a, r_of_w_different (show StateField.GPR g ≠ StateField.GPR xd from fun h => hg (StateField.GPR.inj h)), r_of_w_different hgPC]
  have s1a_mem : (stepi s1).mem = s1.mem := by
    show (stepi s1).mem = _
    rw [hadd1]; simp [w, write_base_pc, write_base_gpr]
  have s2b_mem : (stepi (stepi s2)).mem = s2.mem := by
    show (stepi (stepi s2)).mem = _
    rw [hadd2b]; simp only [w, write_base_pc, write_base_gpr]
    rw [hadd2a]; simp [w, write_base_pc, write_base_gpr]
  have hrun1 : _root_.run 1 s1 = stepi s1 := rfl
  have hrun2 : _root_.run 2 s2 = stepi (stepi s2) := rfl
  dsimp only
  rw [hrun1, hrun2]
  refine ⟨s1a_err, s2b_err, s1a_pc, ?_, ?_, ?_⟩
  · rw [s2b_pc]; exact bv64_add4x2 addr2
  · intro reg
    by_cases hx : reg = xd
    · subst hx
      rw [s1a_xd, s2b_xd, h_gprs xs]
    · rw [s1a_gpr reg hx, s2b_gpr reg hx, h_gprs reg]
  · rw [s1a_mem, s2b_mem, h_mem]

/-! ### 3.1 Static window-hit telemetry

`staticWindowHits` replays the exact window invalidation discipline of the IR semantics
(`opKeepsWindow`, `checkedWindow` re-establishing its slot, reset at every leader) and
counts fast windowed ops whose selected slot is pinned to their base register, i.e. the
fast ops that hit the cached host pointer whenever the window check succeeded. For a
single-window `IrProg` every pc selects slot 0. -/

/-- Base register and selected slot of a windowed op. -/
def windowedBase : IrOp → Option Reg
  | .checkedWindow b _ _ _ _ => some b
  | .fastMemLoad _ _ b _ | .fastMemStoreReg _ b _ _ | .fastMemStoreImm _ b _ _ => some b
  | _ => none

@[inline] private def keepBase (op : IrOp) : Option Reg → Option Reg
  | some r => if opKeepsWindow op r then some r else none
  | none => none

/-- `(checkedWindows, fastOps, fastHits)` of a dual program under its slot selector. -/
def staticWindowHits (ops : Array (Option IrOp)) (isLeader : Array Bool) (slot : Array Bool) :
    Nat × Nat × Nat := Id.run do
  let mut w0 : Option Reg := none
  let mut w1 : Option Reg := none
  let mut cws := 0
  let mut fast := 0
  let mut hits := 0
  for i in [0:ops.size] do
    if isLeader[i]! then
      w0 := none; w1 := none
    match ops[i]! with
    | none => w0 := none; w1 := none
    | some op =>
      let k := slot[i]!
      match op with
      | .checkedWindow b _ _ _ _ =>
        cws := cws + 1
        if k then w1 := some b else w0 := some b
      | .fastMemLoad _ _ b _ | .fastMemStoreReg _ b _ _ | .fastMemStoreImm _ b _ _ =>
        fast := fast + 1
        if (if k then w1 else w0) == some b then hits := hits + 1
      | _ => pure ()
      w0 := keepBase op w0
      w1 := keepBase op w1
  return (cws, fast, hits)

/-- Telemetry of the dual-window pass. -/
def dualWindowStats (d : DualIrProg) : Nat × Nat × Nat :=
  staticWindowHits d.ir.ops d.ir.isLeader d.slot

/-- Telemetry of the single-window `windowedRce` pass (every pc selects slot 0). -/
def singleWindowStats (p : IrProg) : Nat × Nat × Nat :=
  staticWindowHits p.ops p.isLeader (Array.replicate p.ops.size false)

#trjitt_verify_axioms lea2op_runFuel
#trjitt_verify_axioms armLea2op_add_eq

end Trjitt.Pass.MainnetBlockCopy
