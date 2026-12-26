import Trjitt.Backend.PlanDefs
import Trjitt.Backend.X64Emit
import Trjitt.Backend.X64XmmCerts

/-!
# What the x86-64 check computes with

The planner's tables as the driver reads them, the certificates of the vector plan, and the words of macros. The definitions keep the names of the proof
modules that speak of them, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.ColdOp


namespace Trjitt.Backend.X64XmmProofs

open Trjitt.Backend.TargetCfgSim

/-- The XMM register a planner slot byte names. -/
def xreg (x : UInt8) : Fin 16 := ⟨x.toNat % 16, Nat.mod_lt _ (by decide)⟩

/-- Whether `clearWindows mask` zeroes XMM slot `i`. -/
def clearSlot (mask : UInt16) (i : Nat) : Bool := mask &&& (1 <<< i.toUInt16) != 0

end Trjitt.Backend.X64XmmProofs

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs

variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-- The ids of the prologues of direct callees, and their number. -/
def drvPro : Array UInt32 × Nat :=
  X64DirectPro.buildDirectProMap ir inp.headers (ir.numSlots + 20 + inp.info.coldOocDescs.size)

def drvTargets : FixedTargets :=
  { mkFixedTargets ir.numSlots with
    frameBias := x64FrameBias ir inp.info.cfg
    directProMap := (drvPro ir inp).1
    frameCodes := FrameSaves.frameSaves ir }

/-- Inline callee prologue target id of block `i`, if block `i` is a direct-call target. -/
def proIdAt (i : Nat) : Option UInt32 :=
  X64DirectPro.proIdAt (drvPro ir inp).1 inp.headers i

/-- Whether slot `pc` has a prologue in front of it. -/
def drvHasPro : Nat → Bool := fun pc => (drvTargets ir inp).directProFor pc != 0xFFFFFFFF

/-- The out-of-compute target of each block id, `0xFFFFFFFF` when it has no descriptor. -/
def oocMap : Array UInt32 := Id.run do
  let mut arr := Array.replicate inp.headers.size (0xFFFFFFFF : UInt32)
  for i in [:inp.info.coldOocDescs.size] do
    let d := inp.info.coldOocDescs[i]!
    if d.blockId.toNat < arr.size then
      arr := arr.set! d.blockId.toNat ((drvTargets ir inp).coldOocBase + i.toUInt32)
  return arr

abbrev drvEdges := streamEdges ir inp.headers inp.block

abbrev drvXmm : X64Xmm.Plan := X64Xmm.plan ir inp.headers.size inp.block (drvEdges ir inp) (drvHasPro ir inp)

/-- Block `i` hands a private body label to block `i + 1`. -/
def routedAt (i : Nat) : Bool :=
  (drvEdges ir inp)[i]!.reuseNext && i + 1 < inp.headers.size &&
    (oocMap ir inp)[i + 1]! != 0xFFFFFFFF

def kindAt (i : Nat) : SliceKind :=
  if (drvEdges ir inp)[i]!.reuseNext then (drvEdges ir inp)[i]!.kind
  else WindowEdges.firstKind (inp.block i)


variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-- The vector state block `i` clears on entry. -/
def clearAt (i : Nat) : UInt16 := (X64Xmm.hint (drvXmm ir inp) (inp.block i).startPc.toNat).incoming


variable (ir : PackedIrProg) (plan : MachPlan)

abbrev drvInp : X64Stream.Input := X64Stream.ofPlan plan

end Trjitt.Backend.X64DriverTotal




namespace Trjitt.Backend.X64ColdRepair

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro

/-- A vector register the invalidation mask names. -/
def cleared (mask : UInt16) (l : List Nat) (y : Fin 16) : Bool := l.any fun i => clearSlot mask i && xreg i.toUInt8 == y

end Trjitt.Backend.X64ColdRepair

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64BlockRun.Cert

/-- The copy a frame store makes. -/
def madeAt (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Option Cert
  | .fastFrameStoreReg .b8 _ off => if (X64Xmm.hint xmm pc).frame == 0 then none else some (.slot (X64Xmm.hint xmm pc).frame off)
  | _ => none


/-- Whether slice `[s, e)` starts with its only window access. -/
abbrev loneHead : PackedIrProg → Nat → Nat → Bool := X64Xmm.singletonHead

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

/-- The certificates in front of slot `pc`: what of the vector registers is read further on. -/
def certsAt (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : List Cert :=
  X64Xmm.certs ir (drvInp plan).headers.size (drvInp plan).block (drvEdges ir (drvInp plan)) pc
    (drvHasPro ir (drvInp plan))

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.X64ReturnSites

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert

/-- The slot `q` behind a call: no register is counted on when the callee returns there. `K` are the certificates. -/
def backB (ir : PackedIrProg) (K : Nat → List Cert) (q : Nat) : Bool := afterB ir q && (K q).isEmpty

/-- An instruction of the program's text the stepper simulation covers, at slot `pc`. -/
def wordB (ir : PackedIrProg) (plan : MachPlan) (K : Nat → List Cert) (pc : Nat) (i : Insn) : Bool :=
  (IrOpView.ofInsn i).operandOk ir.version ir.numSlots pc &&
  match i with
  | .ja d | .jcc64Imm _ _ d _ | .jcc64Reg _ _ _ d | .jcc32Imm _ _ d _ | .jcc32Reg _ _ _ d => decide (0 ≤ (pc : Int) + 1 + d.toInt)
  | .exit => true
  | .callImm t => decide (t < 2 ^ 32) && backB ir K (pc + 1)
  | .callReg _ => backB ir K (pc + 1)
  | .callSyscall _ => plan.hasSyscalls && afterB ir (pc + 1)
  | i => (encodeColdInsn ir.version i).isSome

end Trjitt.Backend.X64ReturnSites

namespace Trjitt.Backend.X64ColdBroke

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites

/-- The emitter's test. -/
def runTakes (ir : PackedIrProg) (s e cost : Nat) : Bool := X64ColdMacro.replays ir s e && coldTakes ir s e cost

end Trjitt.Backend.X64ColdBroke

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke

variable (ir : PackedIrProg) (plan : MachPlan) (i : Nat)

/-- The kind slice `sl` of block `i` is emitted with. -/
def slKind (sl : MachSlice) : SliceKind :=
  if sl.startPc == ((drvInp plan).block i).startPc then kindAt ir (drvInp plan) i else sl.kind

/-- Whether the emitter keeps the window of guard `g` in a vector register over the slice `sl`. -/
def spills (sl : MachSlice) (g : WindowGuardPlan) : Bool :=
  g.clobbersHostReg || (if g.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1
    else (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2)

end Trjitt.Backend.X64BlockRun


namespace Trjitt.Backend.X64ProgramSim

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro

end Trjitt.Backend.X64ProgramSim


