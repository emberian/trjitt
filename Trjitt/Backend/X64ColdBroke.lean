import Trjitt.Backend.X64ProgramSim
import Trjitt.Backend.X64ColdBlockRun

/-!
# Blocks the cold stepper finishes

`broke_cold` is the `Broke` clause of the whole-program simulation for blocks of one-unit instructions with loads, stores,
divisions and `lddw`: when the guest cannot pay for the block, the host runs it word by word up to the guest's halt.
`coldTakes` is the check that the pool takes the block; it is a computation on the program.
-/

namespace Trjitt.Backend.X64ColdBroke

open ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.ColdOp
open Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64MemBetween Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64WholeSim (Observed)
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.MachPlanSliceProofs

set_option maxHeartbeats 1000000

/-- The pool takes the instructions of `[s, e)` as the run of a block that charges `cost`. -/
def coldTakes (ir : PackedIrProg) (s e cost : Nat) : Bool := ((ColdPool.init 0).appendRun ir s e cost).2

theorem go_takes (ir : PackedIrProg) (e cost : Nat) : ∀ (fuel : Nat) (p q : ColdPool) (pc count : Nat),
    (ColdPool.appendRun.go ir e cost p pc count fuel).2 = (ColdPool.appendRun.go ir e cost q pc count fuel).2 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro p q pc count
    rw [ColdPool.appendRun.go, ColdPool.appendRun.go]
    split
    · split <;> rfl
    · simp only [inline]
      cases decodeColdIrSlot ir pc false with
      | error => rfl
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · split <;> rfl
        · cases pair with
          | none => rfl
          | some t => obtain ⟨w, lit⟩ := t; exact ih _ _ _ _

/-- What the pool holds has no say in whether it takes a run. -/
theorem takes_any (p : ColdPool) {ir : PackedIrProg} {s e cost : Nat} (h : coldTakes ir s e cost = true) :
    (p.appendRun ir s e cost).2 = true := (go_takes ir e cost _ p (ColdPool.init 0) s 0).trans h

section

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- **A guest that runs over words it cannot pay for halts**, where the run over the words does. A slot that reads the window
    cache needs a cache that is right. -/
theorem fated_of_replay (hop : OperandWf ir) (hgap : ir.cfg.enableStackFrameGaps = false) {pc : Nat} {toks : List Token}
    (hl : ColdPath ir pc toks) : ∀ {s t : PackedIrState} {code : ExitCode} {vm : VmState}, SameVm s t → s.vm.pc = pc →
    s.vm.cu.toInt ≤ toks.length → ((∀ q, readsWin (ir.getSlot q) = false) ∨ PackedIrStateValid t) →
    replay ir sys toks s = .halt code vm → Fated ir sys code vm t := by
  induction hl with
  | stop pc =>
    intro s t code vm hsm hpc hcu _ hr
    cases hr
    rw [hsm.1] at hcu ⊢
    exact .now (stepPackedIr_cu_le_zero ir sys t (by rw [Int64.le_iff_toInt_le]; simpa using hcu))
  | @next pc stride tok rest lt dec hu _ ih =>
    intro s t code vm hsm hpc hcu hv hr
    have hw : readsWin (ir.getSlot pc) = true → PackedIrStateValid t := fun hq =>
      hv.resolve_left fun hn => by rw [hn pc] at hq; cases hq
    have hsame := slot_same sys hop hgap lt hu dec hsm (by rw [← hsm.1]; exact hpc) hw
    have hm := slot_moved sys hop lt hu dec hpc hsm.2.1
    have hval := fun (t' : PackedIrState) (hx : PackedIrStateValid t) => (stepPackedIr_preserves_valid ir sys (st' := t') hx).1
    rw [replay] at hr
    revert hsame hm hr
    cases stepToken ir sys tok s false with
    | cont s1 =>
      cases ht : stepPackedIr ir sys t with
      | cont t1 =>
        intro hr hs1 hm
        obtain ⟨hpos, h2, h3⟩ : ¬ s.vm.cu ≤ 0 ∧ s1.vm.pc = pc + stride ∧ s1.vm.cu = s.vm.cu - 1 := hm
        have hge : (1 : Int64) ≤ s.vm.cu := Int64.le_iff_toInt_le.mpr (by
          rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hpos
          rw [show (1 : Int64).toInt = 1 by decide]; omega)
        refine .later (.inl ⟨ht, rfl⟩) (ih hs1 h2 ?_ (hv.imp id fun hx => hval t1 hx ht) hr)
        rw [h3, Int64.toInt_sub_of_le _ _ (by decide) hge, show (1 : Int64).toInt = 1 by decide]
        rw [List.length_cons] at hcu
        omega
      | halt => intro _ hs1; exact hs1.elim
      | contSpan => intro _ hs1; exact hs1.elim
      | haltSpan => intro _ hs1; exact hs1.elim
    | halt c v =>
      cases ht : stepPackedIr ir sys t with
      | halt c' v' =>
        intro hr hs1 _
        obtain ⟨rfl, rfl⟩ : c = c' ∧ v = v' := hs1
        cases hr
        exact .now ht
      | cont => intro _ hs1; exact hs1.elim
      | contSpan => intro _ hs1; exact hs1.elim
      | haltSpan => intro _ hs1; exact hs1.elim
    | contSpan => intro _ _ hm; exact hm.elim
    | haltSpan => intro _ _ hm; exact hm.elim

/-- A step that only computes in registers keeps the joint state. -/
theorem live_of_frame {vmE : VmState} {bias k k' n n' : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {img : ByteArray}
    {ver : Version} {cfg : AgaveConfig} {st : PackedIrState} {s t : State}
    (h : Live arch.profile a img ver cfg vmE bias ret thunk k st n s)
    (hf : X64Frame arch.profile.feat defaultZoneMap hotMask 0 s t) (hb : X64Boundary t st n')
    (hat : X64At arch.profile.feat a.codeBase img k' t) : Live arch.profile a img ver cfg vmE bias ret thunk k' st n' t := by
  obtain ⟨-, -, HL, hI⟩ := h
  exact ⟨hb, hat, HL, X64RunSlots.memInv_quiet ⟨hf, rfl, rfl, rfl⟩ hI⟩

/-- **An underfunded entry into a block of one-unit slots.** The guest halts where the run over the block's words does, and the
    host reports that halt to the C caller. The program need not be covered; a block with window accesses needs a guest whose
    window cache is right. -/
theorem cold_block_ooc (cfgS : CfgSummary) (hir : PackedIrWf ir) (h : DriverFits ir (buildMachPlan ir cfgS))
    (hserv : X64StoreFault.ServesFaults H) (hgap : ir.cfg.enableStackFrameGaps = false) (hop : OperandWf ir) (hwf : AbiWf a)
    (himg : (compileX64 ir (buildMachPlan ir cfgS)).code.size ≤ a.codeLen) (hcfg : (buildMachPlan ir cfgS).cfg = ir.cfg)
    {i : Nat} (hi : i < (buildMachPlan ir cfgS).blocks.size)
    (hclear : clearAt ir (drvInp (buildMachPlan ir cfgS)) i = 0)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfgS)).block i) (kindAt ir (drvInp (buildMachPlan ir cfgS)) i)
      (if childOocAt ir (drvInp (buildMachPlan ir cfgS)) i == 0xffffffff then none
        else childAt (drvInp (buildMachPlan ir cfgS)) i) = none)
    (hnp : ¬ PureDesc ir (X64Stream.header (buildMachPlan ir cfgS).blocks[i]!))
    (hunit : ∀ pc, (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat ≤ pc → pc < (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat →
      unitSlot (ir.getSlot pc) = true)
    (htake : coldTakes ir (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat (buildMachPlan ir cfgS).blocks[i]!.endPc.toNat
      (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat = true)
    (hc31 : (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat < 2 ^ 31) {vmE : VmState} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} {st : PackedIrState} (m : X64Arch.MachineState × HostSide)
    (hpc : st.vm.pc = (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat) (hcold : st.coldMidBlock = false)
    (hv : (∀ q, readsWin (ir.getSlot q) = false) ∨ PackedIrStateValid st)
    (hu : st.vm.cu.toInt < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat)
    (hL : Live arch.profile a (compileX64 ir (buildMachPlan ir cfgS)).code ir.version ir.cfg vmE
      (x64FrameBias ir (buildMachPlan ir cfgS).cfg) ret thunk
      (finalAt ir (buildMachPlan ir cfgS) (buildMachPlan ir cfgS).blocks[i]!.startPc.toNat) st 0 m.1.1) :
    ∃ code vm, Fated ir sys code vm st ∧ ∃ k t, 1 ≤ k ∧ StepN (arch.oracleMachine H) k m t ∧ Observed a code vm t.1.1 := by
  have hpos : 0 < (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat := by
    rcases Nat.eq_zero_or_pos (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat with h0 | h0
    · exact absurd (Or.inl (by show (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat ≤ 1; omega)) hnp
    · exact h0
  obtain ⟨j, mt, hj, eD, hsteps, hfr, hbd, hat⟩ := ooc_debit cfgS hir h hi hclear hord hpos hc31 hu (hL.between hwf)
  obtain ⟨toks, hlin, hlen, hrun⟩ := compiled_ooc_run (j := j) h hserv hcfg hgap hop hwf himg hj (by rw [eD]; exact hnp)
    (takes_any _ (by rw [eD]; exact htake)) (by rw [eD]; exact hunit) (by rw [eD]; exact hpc)
    (by rw [eD]; exact live_of_frame hL hfr hbd hat)
  rw [eD] at hlin hlen
  have hlen' : toks.length + 1 = (buildMachPlan ir cfgS).blocks[i]!.blockMaxCu.toNat := hlen
  obtain ⟨k, t, hk, ⟨code, vm, hr, hh⟩, -⟩ := hrun m.2 mt.2
  exact ⟨code, vm, fated_of_replay hop hgap hlin ⟨rfl, hcold, hcold⟩ hpc (by omega) hv hr, 2 + k, t, by omega,
    (X64Arch.stepN_oracle_of_machine arch H m.2 hsteps).trans hk, Observed.of_haltRel hh⟩

/-- **A block of a covered program that needs the cold stepper**: loads, stores, divisions and `lddw` in any order. -/
theorem broke_cold (X : Setting arch a ir plan fast H) {i : Nat} (hi : i < plan.blocks.size)
    (hnp : ¬ PureDesc ir (X64Stream.header plan.blocks[i]!))
    (hunit : ∀ pc, plan.blocks[i]!.startPc.toNat ≤ pc → pc < plan.blocks[i]!.endPc.toNat → unitSlot (ir.getSlot pc) = true)
    (hnowin : ∀ q, readsWin (ir.getSlot q) = false)
    (htake : coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true) :
    Broke arch a ir plan fast H i := by
  intro vmE st m A hu
  have B := X.cov.blocks i hi
  have hslots := X.cov.wf.slots_lt
  obtain ⟨-, -, -, -, -, -, -, hle⟩ := X.layout hi
  rw [← (X.start_eq hi).2.2] at hle
  have hcfg := X.planWf.cfg_eq
  have h := X.cov.fits
  have himg := X.img
  have hpc := A.pc
  have hL := A.live
  obtain ⟨cfgS, rfl⟩ := X.cov.canon
  exact cold_block_ooc cfgS X.cov.wf.toPackedIrWf h X.serves X.cov.wf.noGaps X.cov.wf.operands X.abi himg hcfg hi B.clear B.loop hnp
    hunit htake (by omega) m hpc A.cold (.inl hnowin) hu hL

#trjitt_verify_axioms takes_any
#trjitt_verify_axioms fated_of_replay
#trjitt_verify_axioms cold_block_ooc
#trjitt_verify_axioms broke_cold

end

end Trjitt.Backend.X64ColdBroke
