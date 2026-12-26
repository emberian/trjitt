import Trjitt.Backend.X64ProgramWitness

/-!
# A program with indirect calls and slots in the middle of a block

`callx r2; exit; mov64 r0, 1; ja +0; add64 r0, 2; div64 r0, r1; exit`: slots 3, 5 and 6 are in the middle of a block, and the last of
them is an `exit`. `midOk`: the check `midB` accepts it, so what the simulation asks of a program with indirect calls can be had.
The program is written slot by slot: the kernel does not evaluate the front end's leader set of a
program with indirect calls.
-/

namespace Trjitt.Backend.X64ColdMidWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64CoverCheck
open Trjitt.Backend.X64BlockRun (certsAt Cert)
open Trjitt.Backend.X64ReturnSites (backB wordB)

set_option maxRecDepth 8192

/-- The planner's call target of slot `pc`, and what the slot asks of the text (`MidOk`). -/
def midSlotB (ir : PackedIrProg) (plan : MachPlan) (K : Nat → List Cert) (tg : Array Nat) (pc : Nat) : Bool :=
  let inp := drvInp plan
  let t := tg[pc]!
  (match ir.getSlot pc with
    | .callImm _ | .callReg _ => backB ir K (pc + 1)
    | _ => true) &&
  if ir.isLeader pc then
    decide (1 ≤ t) && (decide (t - 1 < inp.headers.size) && (decide (t < X64Stream.midBase) &&
      ((inp.block (t - 1)).startPc.toNat == pc && inp.headers[t - 1]!.startPc.toNat == pc)))
  else if ir.getSlot pc == .empty then t == 0
  else t == X64Stream.midBase + pc && match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .ok i => wordB ir plan K pc i
    | .error _ => true

/-- `MidOk`, for a program with indirect calls the planner's walk met. -/
def midB (ir : PackedIrProg) (plan : MachPlan) (K : Nat → List Cert) : Bool :=
  !(plan.hasCallReg && (Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir)).isNone) || (decide (ir.numSlots + 2 * plan.blocks.size + 21 < 2 ^ 30) && ((drvInp plan).targets.size == ir.numSlots &&
    (List.range ir.numSlots).all (midSlotB ir plan K (drvInp plan).targets)))

theorem midB_sound {ir : PackedIrProg} {plan : MachPlan} (h : midB ir plan (certsAt ir plan) = true) (hcr : CallxLive ir plan) : MidOk ir plan := by
  simp only [midB, hcr.1, hcr.2, Option.isNone_none, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ pc, pc < ir.numSlots → _ := fun pc hpc => Bool.and_eq_true_iff.mp (h3 pc hpc)
  refine ⟨⟨h2, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_, fun pc hpc hl => ?_⟩, h1, fun pc hpc hc => ?_, fun pc hpc hl he i hi => ?_⟩
  · have k := (key pc hpc).2
    simp only [hl, he, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at k
    exact k.1
  · have k := (key pc hpc).2
    simp only [hl, he, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at k
    exact k
  · have k := (key pc hpc).2
    simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
    obtain ⟨k1, k2, k3, k4, k5⟩ := k
    exact ⟨_, k2, by omega, by omega, k4, k5⟩
  · have k := (key pc hpc).1
    rcases hc with ⟨t, hc⟩ | ⟨r, hc⟩ <;> (rw [hc] at k; exact k)
  · have k := (key pc hpc).2
    simp only [hl, he, hi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at k
    exact k.2

/-- `callx r2; exit; mov64 r0, 1; ja +0; add64 r0, 2; div64 r0, r1; exit`, as the program's text. -/
def text : ByteArray := ByteArray.mk #[
  0x8d, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, -- 0: callx r2
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: exit
  0xb7, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, -- 2: mov64 r0, 1
  0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 3: ja +0
  0x07, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, -- 4: add64 r0, 2
  0x3f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 5: div64 r0, r1
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 6: exit

abbrev acfg : AgaveConfig := { AgaveConfig.forVersion .v0 with enableStackFrameGaps := false }

def slotBytes (o : IrOpView) : List UInt8 :=
  let r := o.encodeSlot
  (List.range 8).map (fun i => (r.1 >>> (8 * i.toUInt64)).toUInt8) ++ (List.range 8).map (fun i => (r.2 >>> (8 * i.toUInt64)).toUInt8)

/-- Blocks at 0, 1, 2 and 4: slots 3, 5 and 6 are in the middle of a block. -/
def ir : PackedIrProg :=
  { (default : PackedIrProg) with
    version := .v0, cfg := acfg, entryPc := 0, numSlots := 7, rawText := text
    slots := ByteArray.mk (([IrOpView.callReg 2, .exit, .alu64Imm .mov 0 1, .ja 0, .alu64Imm .add 0 2, .alu64Reg .div 0 1, .exit].flatMap slotBytes).toArray)
    leaders := ⟨7, ByteArray.mk #[0x17]⟩ }

def plan : MachPlan := buildMachPlan ir { (default : CfgSummary) with hasCallReg := true }

theorem shape : ir.numSlots = 7 ∧ plan.hasCallReg = true ∧ (drvInp plan).targets.size = 7 ∧ (drvInp plan).headers.size = 4 ∧
    (List.range 7).map ir.isLeader = [true, true, true, false, true, false, false] ∧
    (List.range 7).map (fun k => (drvInp plan).targets[k]!) =
      [1, 2, 3, X64Stream.midBase + 3, 4, X64Stream.midBase + 5, X64Stream.midBase + 6] ∧
    (List.range 7).map (fun k => ir.getSlot k == .empty) = [false, false, false, false, false, false, false] ∧
    (List.range 4).map (fun i => (((drvInp plan).block i).startPc.toNat, (drvInp plan).headers[i]!.startPc.toNat)) =
      [(0, 0), (1, 1), (2, 2), (4, 4)] := by decide +kernel

theorem checkedMid : midB ir plan (certsAt ir plan) = true := by decide +kernel

/-- **What indirect calls ask of a program** holds of a planned one. -/
theorem midOk : MidOk ir plan := midB_sound checkedMid ⟨shape.2.1, by decide +kernel⟩

#trjitt_verify_axioms midOk

end Trjitt.Backend.X64ColdMidWitness
