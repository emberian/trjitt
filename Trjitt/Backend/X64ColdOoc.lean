import Trjitt.Backend.SlotSimSpec
import Trjitt.Backend.CfgTraceSim
import Trjitt.Backend.X64Emit
import Trjitt.Backend.Arm64SliceSim

/-!
# Underfunded blocks on the guest side

`Doomed ir sys st vm`: from `st` every step continues until the program halts out of compute in
`vm`. A native stub that reports such a halt without running the slots in between is a correct
host for all of them: a continuing step takes zero host steps (`Doomed.cont`), and the halt takes
the stub (`Doomed.halt`).

`pure_doomed` shows it for the blocks `compileX64` sends to its pure out-of-compute stub
(`isPureFixedSlotOocBlock`): entered with less than the block's charge, the guest halts `cu` slots
into the block with an empty meter. The stub reports exactly that pc and meter.

One op of that class can fault: `fastFrameLoad`. A frame load that faults inside the funded
prefix is an access violation in the guest and out-of-compute natively, so the theorem asks that
the block's frame loads succeed (`FrameSafe`). They do when the current frame lies in the stack
region, which the hot code relies on as well.
-/

namespace Trjitt.Backend.X64ColdOoc

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Emit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## Doomed states -/

/-- The run from `st` continues slot by slot and halts out of compute in `vm`. -/
inductive Doomed (ir : PackedIrProg) (sys : SyscallHandler) : PackedIrState → VmState → Prop where
  | now {st : PackedIrState} {vm : VmState} :
      stepPackedIr ir sys st = .halt .outOfCompute vm → Doomed ir sys st vm
  | later {st st' : PackedIrState} {vm : VmState} :
      stepPackedIr ir sys st = .cont st' → Doomed ir sys st' vm → Doomed ir sys st vm

section

variable {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {vm vm' : VmState}

/-- A continuing step keeps the fate: the host may stay where it is. -/
theorem Doomed.cont (h : Doomed ir sys st vm) (hs : stepPackedIr ir sys st = .cont st') :
    Doomed ir sys st' vm := by
  cases h with
  | now h => rw [h] at hs; cases hs
  | later h h' => rw [h] at hs; cases hs; exact h'

/-- A halt is the announced one. -/
theorem Doomed.halt {code : ExitCode} (h : Doomed ir sys st vm)
    (hs : stepPackedIr ir sys st = .halt code vm') : code = .outOfCompute ∧ vm' = vm := by
  cases h with
  | now h => rw [h] at hs; cases hs; exact ⟨rfl, rfl⟩
  | later h _ => rw [h] at hs; cases hs

/-- No multi-slot step occurs on the way. -/
theorem Doomed.noSpan (h : Doomed ir sys st vm) {d : Nat} {short : Nat → VmState} :
    stepPackedIr ir sys st ≠ .contSpan d st' short ∧
    ∀ code, stepPackedIr ir sys st ≠ .haltSpan d code vm' short := by
  cases h with
  | now h => rw [h]; exact ⟨(fun h => by cases h), fun _ h => by cases h⟩
  | later h _ => rw [h]; exact ⟨(fun h => by cases h), fun _ h => by cases h⟩

/-- The run of a doomed state, for any fuel that reaches the halt. -/
theorem Doomed.run (h : Doomed ir sys st vm) :
    ∃ n, ∀ fuel, n < fuel → packedSemantics.runState ir sys fuel st = .halt .outOfCompute vm := by
  induction h with
  | now h =>
    refine ⟨0, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [PackedSemantics.runState]
    simp only [packedSemantics, h]
  | later h _ ih =>
    obtain ⟨n, ih⟩ := ih
    refine ⟨n + 1, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [PackedSemantics.runState]
    simp only [packedSemantics, h]
    exact ih f (by omega)

end

/-! ## One slot of a pure block -/

/-- `st'` is `st` one unit and one slot later, on the fast path, with the same memory. -/
structure Advanced (st st' : PackedIrState) : Prop where
  pc   : st'.vm.pc = st.vm.pc + 1
  cu   : st'.vm.cu = st.vm.cu - 1
  cold : st'.coldMidBlock = false
  mem  : st'.vm.mem = st.vm.mem

/-- The ops of `isPureFixedSlotOocBlock` that fall through to the next slot. The three 32-bit
    ALU forms left out are ones no verified program lifts to (`OperandWf`). -/
def Inner : IrOpView → Prop
  | .nop c => c ≤ 1
  | .endian .. | .checkedWindow .. | .frameBump .. | .fastFrameLoad .. => True
  | .alu64Imm aop .. | .alu64Reg aop .. => aop ≠ .div ∧ aop ≠ .mod ∧ aop ≠ .sdiv ∧ aop ≠ .smod
  | .alu32Imm aop .. | .alu32Reg aop .. =>
    (aop ≠ .div ∧ aop ≠ .mod ∧ aop ≠ .sdiv ∧ aop ≠ .smod) ∧
      aop ≠ .uhmul ∧ aop ≠ .shmul ∧ aop ≠ .hor64
  | _ => False

/-- The register a pure op writes, if any. -/
def written : IrOpView → Option Reg
  | .endian _ d | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _
  | .fastFrameLoad _ d _ => some d
  | .frameBump _ => some 10
  | _ => none

/-- A frame load of `op` succeeds in `vm`. -/
def LoadOk (ir : PackedIrProg) (vm : VmState) (op : IrOpView) : Prop :=
  ∀ w dst off, op = .fastFrameLoad w dst off →
    (vm.mem.loadWithCfg ir.cfg w (vm.getReg 10 + sextInt64 off.toInt)).isSome = true

/-- The slots `[s, e)` have no frame load, or they leave the frame pointer alone and every frame
    load among them succeeds from the frame at entry. -/
def FrameSafe (ir : PackedIrProg) (vm : VmState) (s e : Nat) : Prop :=
  (∀ pc, s ≤ pc → pc < e → ∀ w dst off, ir.getSlot pc ≠ .fastFrameLoad w dst off) ∨
  (∀ pc, s ≤ pc → pc < e → written (ir.getSlot pc) ≠ some 10 ∧ LoadOk ir vm (ir.getSlot pc))

theorem evalAlu64_some (ver : Version) (aop : AluOp) (imm : Bool) (a b : UInt64)
    (h : aop ≠ .div ∧ aop ≠ .mod ∧ aop ≠ .sdiv ∧ aop ≠ .smod) :
    ∃ v, evalAlu64 ver aop imm a b = some v := by
  cases aop <;> first
    | exact ⟨_, rfl⟩
    | (simp at h; done)
    | (simp only [evalAlu64]; (repeat' split) <;> exact ⟨_, rfl⟩)

theorem evalAlu32_some (ver : Version) (aop : AluOp) (imm : Bool) (a b : UInt64)
    (h : (aop ≠ .div ∧ aop ≠ .mod ∧ aop ≠ .sdiv ∧ aop ≠ .smod) ∧
      aop ≠ .uhmul ∧ aop ≠ .shmul ∧ aop ≠ .hor64) :
    ∃ v, evalAlu32 ver aop imm a b = some v := by
  cases aop <;> first
    | exact ⟨_, rfl⟩
    | (simp at h; done)
    | (simp only [evalAlu32]; (repeat' split) <;> exact ⟨_, rfl⟩)

theorem getReg_setReg_ne (vm : VmState) {d r : Reg} (v : UInt64) (h : d ≠ r) :
    (vm.setReg d v).getReg r = vm.getReg r := by
  have h' : d.toNat ≠ r.toNat := fun e => h (UInt8.toNat_inj.mp e)
  simp [VmState.setReg, VmState.getReg, Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h']

theorem inner_step {ir : PackedIrProg} (sys : SyscallHandler) {st : PackedIrState}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hin : Inner (ir.getSlot st.vm.pc)) (hl : LoadOk ir st.vm (ir.getSlot st.vm.pc)) :
    ∃ st', stepPackedIr ir sys st = .cont st' ∧ Advanced st st' ∧
      (written (ir.getSlot st.vm.pc) ≠ some 10 → st'.vm.getReg 10 = st.vm.getReg 10) := by
  rw [stepPackedIr_hot hcu hpc hcold rfl]
  generalize ir.getSlot st.vm.pc = op at hin hl
  cases op with
  | nop c =>
    have hc : Nat.max 1 c.toNat = 1 := by
      have : c.toNat ≤ 1 := hin
      exact Nat.max_eq_left this
    have h1 : ¬ st.vm.cu.toInt < ((1 : Nat) : Int) := by
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hcu
      omega
    simp only [stepOpView, stepMacroFixed, stepMacroCond, hc, show Nat.max 1 1 = 1 from rfl, h1,
      ↓reduceIte, Nat.le_refl]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  | endian k d => exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun hw => getReg_setReg_ne _ _ (by simpa [written] using hw)⟩
  | frameBump d => exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun hw => absurd rfl hw⟩
  | checkedWindow ws wr base mo sp =>
    refine ⟨_, rfl, ?_, fun _ => ?_⟩
    · unfold PackedIrState.setWin; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · unfold PackedIrState.setWin; split <;> rfl
  | alu64Imm aop d imm =>
    obtain ⟨v, hv⟩ := evalAlu64_some ir.version aop true (st.vm.getReg d) (sext32To64 imm) hin
    simp only [stepOpView]
    erw [hv]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun hw => getReg_setReg_ne _ _ (by simpa [written] using hw)⟩
  | alu64Reg aop d r =>
    obtain ⟨v, hv⟩ := evalAlu64_some ir.version aop false (st.vm.getReg d) (st.vm.getReg r) hin
    simp only [stepOpView]
    erw [hv]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun hw => getReg_setReg_ne _ _ (by simpa [written] using hw)⟩
  | alu32Imm aop d imm =>
    obtain ⟨v, hv⟩ := evalAlu32_some ir.version aop true (st.vm.getReg d) (sext32To64 imm) hin
    simp only [stepOpView]
    erw [hv]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun hw => getReg_setReg_ne _ _ (by simpa [written] using hw)⟩
  | alu32Reg aop d r =>
    obtain ⟨v, hv⟩ := evalAlu32_some ir.version aop false (st.vm.getReg d) (st.vm.getReg r) hin
    simp only [stepOpView]
    erw [hv]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun hw => getReg_setReg_ne _ _ (by simpa [written] using hw)⟩
  | fastFrameLoad w d off =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hl w d off rfl)
    simp only [stepOpView]
    erw [hv]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun hw => getReg_setReg_ne _ _ (by simpa [written] using hw)⟩
  | _ => exact hin.elim

/-- Where an underfunded block halts: `cu` slots in with the meter used up, or at once with the
    meter it came with. -/
def oocVm (vm : VmState) : VmState :=
  if vm.cu ≤ 0 then vm else { vm with pc := vm.pc + vm.cu.toInt.toNat, cu := 0 }

/-- **An underfunded pure block.** Entered at slot `s` with fewer units than its `e - s` slots
    cost, the guest runs without a fault, call or jump and halts out of compute, with the pc and
    meter of `oocVm`. The guest's registers may differ from those at entry. Only the last slot is
    allowed to transfer control: a short run never executes it. -/
theorem pure_doomed {ir : PackedIrProg} (sys : SyscallHandler) {e : Nat} (hnum : e ≤ ir.numSlots) :
    ∀ (n : Nat) (st : PackedIrState), st.vm.cu.toInt.toNat = n → st.coldMidBlock = false →
      st.vm.pc + n < e →
      (∀ pc, st.vm.pc ≤ pc → pc + 1 < e → Inner (ir.getSlot pc)) →
      FrameSafe ir st.vm st.vm.pc (e - 1) →
      ∃ vm, Doomed ir sys st vm ∧ vm.pc = (oocVm st.vm).pc ∧ vm.cu = (oocVm st.vm).cu := by
  intro n
  induction n with
  | zero =>
    intro st hn _ _ _ _
    have hle : st.vm.cu ≤ 0 := by
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    exact ⟨st.vm, .now (stepPackedIr_cu_le_zero ir sys st hle), by simp [oocVm, hle],
      by simp [oocVm, hle]⟩
  | succ n ih =>
    intro st hn hcold hlt hin hfs
    have hpos : ¬ st.vm.cu ≤ 0 := by
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    have hload : LoadOk ir st.vm (ir.getSlot st.vm.pc) := by
      rcases hfs with h | h
      · exact fun w d off he => absurd he (h _ (Nat.le_refl _) (by omega) w d off)
      · exact (h _ (Nat.le_refl _) (by omega)).2
    obtain ⟨st', hstep, adv, h10⟩ := inner_step sys hpos (by omega) hcold
      (hin _ (Nat.le_refl _) (by omega)) hload
    have hcu1 : st'.vm.cu.toInt = st.vm.cu.toInt - 1 := by
      have h1 : (1 : Int64) ≤ st.vm.cu := Int64.le_iff_toInt_le.mpr (by
        change (1 : Int) ≤ st.vm.cu.toInt; omega)
      rw [adv.cu, Int64.toInt_sub_of_le _ _ (by decide) h1]; rfl
    obtain ⟨vm, hd, hp, hc⟩ := ih st' (by omega) adv.cold (by rw [adv.pc]; omega)
      (fun pc h1 h2 => hin pc (by rw [adv.pc] at h1; omega) h2) (by
        rcases hfs with h | h
        · exact Or.inl fun pc h1 h2 => h pc (by rw [adv.pc] at h1; omega) h2
        · refine Or.inr fun pc h1 h2 => ?_
          obtain ⟨a, b⟩ := h pc (by rw [adv.pc] at h1; omega) h2
          refine ⟨a, fun w d off he => ?_⟩
          rw [adv.mem, h10 (h _ (Nat.le_refl _) (by omega)).1]
          exact b w d off he)
    refine ⟨vm, .later hstep hd, ?_, ?_⟩
    · rw [hp]
      unfold oocVm
      rw [ite_eq_right hpos]
      split
      · rename_i hz
        rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hz
        change st'.vm.pc = st.vm.pc + st.vm.cu.toInt.toNat
        rw [adv.pc]; omega
      · change st'.vm.pc + st'.vm.cu.toInt.toNat = st.vm.pc + st.vm.cu.toInt.toNat
        rw [adv.pc]; omega
    · rw [hc]
      unfold oocVm
      rw [ite_eq_right hpos]
      split
      · rename_i hz
        rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hz
        apply Int64.toInt_inj.mp
        change st'.vm.cu.toInt = 0
        omega
      · rfl

#trjitt_verify_axioms Doomed.cont
#trjitt_verify_axioms Doomed.halt
#trjitt_verify_axioms Doomed.noSpan
#trjitt_verify_axioms Doomed.run
#trjitt_verify_axioms inner_step
#trjitt_verify_axioms pure_doomed

end Trjitt.Backend.X64ColdOoc
