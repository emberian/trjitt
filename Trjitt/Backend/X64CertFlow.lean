import Trjitt.Backend.X64ReturnSites
import Trjitt.Backend.X64CertRun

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

open Lean Elab Term in
/-- A constant `X64Emit` keeps private. -/
elab "emit_const% " n:ident : term =>
  return mkConst (mkPrivateNameCore `Trjitt.Backend.X64Emit (`Trjitt.Backend.X64Emit ++ n.getId))

/-- Whether slice `[s, e)` starts with its only window access. -/
abbrev loneHead : PackedIrProg → Nat → Nat → Bool := emit_const% singletonHead

/-- The vector plan's hint at slot `pc`. -/
abbrev hintAt (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : X64Xmm.Hint := X64Xmm.hint (drvXmm ir (drvInp plan)) pc

/-- The register a slice copies the pointer of guard `g` to, or 0. -/
def saveOf (h : X64Xmm.Hint) (g : WindowGuardPlan) : UInt8 := if g.winSlot == 0 then h.save0 else h.save1

/-- The certificate of that copy. -/
def savedCert (h : X64Xmm.Hint) (g : WindowGuardPlan) : List Cert :=
  if saveOf h g == 0 then [] else [.win (saveOf h g) g.baseReg g.minOff g.span g.writable]

/-- The certificates behind the guards `gs` of a slice. -/
def behindGuards (h : X64Xmm.Hint) (gs : List WindowGuardPlan) (cs : List Cert) : List Cert :=
  cs.filter (fun c => c.reg != h.save0 && c.reg != h.save1) ++ gs.flatMap (savedCert h)

/-- What `repairReplay` leaves of a certificate: a cleared window, or a frame slot it reloads. -/
def mended (h : X64Xmm.Hint) : Cert → Bool
  | .win x .. => cleared h.invalidate [7, 8, 9, 10, 11, 12] (xreg x) && h.repair.all fun f => xreg f.xmm != xreg x
  | .slot x off => h.repair.foldl (fun v f => if xreg x = xreg f.xmm then some f.off else v) none == some off

/-! ## The walk -/

/-- The certificates behind slot `pc`. A slot that can go elsewhere or call out ends them all. -/
def flowOp (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) (cs : List Cert) : List Cert :=
  match op with
  | .alu64Imm a .. | .alu64Reg a .. | .alu32Imm a .. | .alu32Reg a .. => if trapsOnDiv a then [] else cs.filter (·.keptBy op)
  | .fastFrameStoreReg .. => match madeAt xmm pc op with
    | some d => cs.filter (fun c => c.keptBy op && c.reg != d.reg) ++ [d]
    | none => cs.filter (·.keptBy op)
  | .endian .. | .lddw .. | .nop _ | .checkedWindow .. | .fastFrameLoad .. | .fastFrameStoreImm .. | .fastWinLoad .. | .fastWinStoreReg ..
  | .macroOp .leaImm64 .. | .macroOp .zextShift64 .. | .macroOp .sextShift64 .. | .macroOp .ubfx64 .. | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 ..
  | .fastWinStoreImm .. | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. => cs.filter (·.keptBy op)
  | _ => []

/-- Over the slots `[pc, e)`. -/
def flowTo (ir : PackedIrProg) (xmm : X64Xmm.Plan) (e : Nat) : Nat → Nat → List Cert × Array (List Cert) → List Cert × Array (List Cert)
  | 0, _, t => t
  | n + 1, pc, (cs, t) => if e ≤ pc then (cs, t) else
      flowTo ir xmm e n (pc + (ir.getSlot pc).slotStride) (flowOp xmm pc (ir.getSlot pc) cs, t.set! pc cs)

/-- Over one slice of a block. -/
def flowSlice (ir : PackedIrProg) (xmm : X64Xmm.Plan) (blk : MachBlock) (sl : MachSlice) (r : List Cert × Array (List Cert)) :
    List Cert × Array (List Cert) :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let h := X64Xmm.hint xmm s
  let op := ir.getSlot s
  let guarded := fun (gs : List WindowGuardPlan) (stop : Nat) =>
    let (cs, t) := flowTo ir xmm stop (stop - s) (s + op.slotStride) (flowOp xmm s op (behindGuards h gs r.1), r.2.set! s r.1)
    flowTo ir xmm e (e - stop + 1) stop (cs.filter (mended h), t)
  match sl.kind with
  | .plain => flowTo ir xmm e (e - s + 1) s r
  | .guarded1 g =>
    let single := h.repair.isEmpty && loneHead ir s e
    if h.first.xmm == 0 && ((single || s + 1 == e) && X64Xmm.singletonHeadFits ir blk sl g) then
      flowTo ir xmm e (e - s) (s + 1) (if g.writable then [] else (behindGuards h [g] r.1).filter (·.keptBy op), r.2.set! s r.1)
    else guarded [g] (if single then s + 1 else e)
  | .guarded2 g g' => guarded [g, g'] e

/-- Over block `i`, entered at its door. `r.2.1` is where the walk stands. -/
def flowBlock (ir : PackedIrProg) (inp : X64Stream.Input) (xmm : X64Xmm.Plan) (edges : Array WindowEdges.Entry)
    (r : List Cert × Nat × Array (List Cert)) (i : Nat) : List Cert × Nat × Array (List Cert) :=
  let blk := inp.block i
  let s := blk.startPc.toNat
  let e := blk.endPc.toNat
  let m := (X64Xmm.hint xmm s).incoming
  let cs := if r.2.1 == s then r.1.filter (fun c => match c with
    | .win x .. => cleared m [7, 8, 9, 10, 11, 12] (xreg x)
    | .slot .. => false) else []
  let kind := if edges[i]!.reuseNext then edges[i]!.kind else WindowEdges.firstKind blk
  let (cs, t) := if blk.slices.isEmpty then flowTo ir xmm e (e - s + 1) s (cs, r.2.2)
    else blk.slices.foldl (fun r sl => flowSlice ir xmm blk (if sl.startPc == blk.startPc then { sl with kind } else sl) r) (cs, r.2.2)
  (cs, e, t)

/-- **The certificates in front of every slot.** Empty when the vector plan keeps nothing. -/
def certTable (ir : PackedIrProg) (plan : MachPlan) : Array (List Cert) :=
  let xmm := drvXmm ir (drvInp plan)
  if xmm.all fun h => h.save0 == 0 && h.save1 == 0 && h.frame == 0 then #[] else
  ((List.range (drvInp plan).headers.size).foldl (flowBlock ir (drvInp plan) xmm (drvEdges ir (drvInp plan)))
    ([], ir.numSlots, Array.replicate ir.numSlots [])).2.2

/-- The certificates in front of slot `pc`. -/
def certsAt (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : List Cert := (certTable ir plan).getD pc []

/-! ## The rules -/

/-- **At an ordinary slot**: nothing is claimed behind it, or it is one the certificates pass. -/
def SlotCert (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) (pc : Nat) (op : IrOpView) : Prop :=
  certsAt ir plan (pc + op.slotStride) = [] ∨
    ((GuardedOp ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) [] pc op ∨ Branchy op) ∧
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
