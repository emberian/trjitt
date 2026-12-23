import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64ReturnSites
import Trjitt.Backend.X64CertRun
import Trjitt.Backend.X64TrapSlots

/-!
# The certificates of a program

`certTable` walks the blocks of a plan in layout order and notes for every slot which vector registers hold what in front of it
(`certsAt`). Nothing is proved about the walk. The rules a covered program has to satisfy (`SlotCert`, `LoneOk.certs`,
`GuardOk.passes`, `EntryCert`) are checked against the table, and the simulation carries its entries along.
-/

namespace Trjitt.Backend.X64BlockRun

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64SingletonSim Trjitt.Backend.X64SingletonExit
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64RunSlots Trjitt.Backend.FrameGuest Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ColdStepper Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64ColdRepair

/-! ## The emitter's own tests -/

/-- The vector plan's hint at slot `pc`. -/
abbrev hintAt (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : X64Xmm.Hint := X64Xmm.hint (drvXmm ir (drvInp plan)) pc

/-! ## The walk -/

/-- The certificates in front of slot `pc`. -/
def certsAt (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : List Cert := (certTable ir plan).getD pc []

/-! ## The rules -/

/-- **At an ordinary slot**: nothing is claimed behind it, or it is one the certificates pass. -/
def SlotCert (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (pc : Nat) (op : IrOpView) : Prop :=
  certsAt ir plan (pc + op.slotStride) = [] ∨
    ((GuardedOp ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) [] pc op ∨ Branchy op ∨ TrapOp op) ∧
      Passes (drvXmm ir (drvInp plan)) pc op (certsAt ir plan pc) (certsAt ir plan (pc + op.slotStride)))

/-- **At the door of a block**: every certificate is about a window register the block clears behind its label. -/
def EntryCert (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Prop :=
  ∀ c ∈ certsAt ir plan ((drvInp plan).block i).startPc.toNat, ∃ x base mo span wr, c = .win x base mo span wr ∧
    (7 ≤ x.toNat ∧ x.toNat < 16) ∧ cleared (clearAt ir (drvInp plan) i) [7, 8, 9, 10, 11, 12] (xreg x) = true

/-- **A guard served from a vector register**: one of the certificates `cs` covers it. -/
def Serves (cs : List Cert) (u : X64Xmm.Use) (g : WindowGuardPlan) : Prop :=
  u.nullable = true ∧ ∃ mo span wr, Cert.win u.xmm g.baseReg mo span wr ∈ cs ∧ (g.writable = true → wr = true) ∧
    ∃ δ : Nat, mo.toInt + δ = g.minOff.toInt ∧ u.delta.toInt = δ ∧ δ + g.span.toNat ≤ span.toNat

end Trjitt.Backend.X64BlockRun
