import Trjitt.Ir.LowerMem
import Trjitt.Ir.TargetIrWf
import Trjitt.Ir.FastFrontend
import Trjitt.Backend.ColdStepperProofs
import Trjitt.Backend.X64Emit

/-!
# What the x86-64 check computes with

The planner's tables as the driver reads them, the certificates of the vector plan, and the words of macros. The definitions keep the names of the proof
modules that speak of them, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.ColdOp

namespace Trjitt.Backend.TargetCfgSim

/-- Canonical 4-byte fixup record stored in `CodeBuf.fixups`: `(patchByteOff, targetId, kind)`. -/
abbrev Fixup := UInt32 × UInt32 × UInt8

end Trjitt.Backend.TargetCfgSim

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

def drvTargets : FixedTargets :=
  { mkFixedTargets ir.numSlots with frameBias := x64FrameBias ir inp.info.cfg }

/-- The out-of-compute target of each block id, `0xFFFFFFFF` when it has no descriptor. -/
def oocMap : Array UInt32 := Id.run do
  let mut arr := Array.replicate inp.headers.size (0xFFFFFFFF : UInt32)
  for i in [:inp.info.coldOocDescs.size] do
    let d := inp.info.coldOocDescs[i]!
    if d.blockId.toNat < arr.size then
      arr := arr.set! d.blockId.toNat ((drvTargets ir inp).coldOocBase + i.toUInt32)
  return arr

abbrev drvEdges := streamEdges ir inp.headers inp.block

abbrev drvXmm : X64Xmm.Plan := X64Xmm.planFor ir inp.headers.size inp.block (drvEdges ir inp)

/-- The planned successor block handed to loop selection. -/
def childAt (i : Nat) : Option MachBlock :=
  if i + 1 < inp.headers.size then some (inp.block (i + 1)) else none

/-- Block `i` hands a private body label to block `i + 1`. -/
def routedAt (i : Nat) : Bool :=
  (drvEdges ir inp)[i]!.reuseNext && i + 1 < inp.headers.size &&
    (oocMap ir inp)[i + 1]! != 0xFFFFFFFF

def childOocAt (i : Nat) : UInt32 :=
  if i + 1 < (oocMap ir inp).size then (oocMap ir inp)[i + 1]! else 0xffffffff

def kindAt (i : Nat) : SliceKind :=
  if (drvEdges ir inp)[i]!.reuseNext then (drvEdges ir inp)[i]!.kind
  else WindowEdges.firstKind (inp.block i)


variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-- The vector state block `i` clears on entry. -/
def clearAt (i : Nat) : UInt16 := (X64Xmm.hint (drvXmm ir inp) (inp.block i).startPc.toNat).incoming


variable (ir : PackedIrProg) (plan : MachPlan)

abbrev drvInp : X64Stream.Input := X64Stream.ofPlan plan

end Trjitt.Backend.X64DriverTotal

namespace Trjitt.Backend

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal

/-- **An indirect call can run**: the program has one, and the planner's walk from the entry met it. When all are dead code the planner
    prunes, and the call table has no entry for the blocks it drops. -/
def CallxLive (ir : PackedIrProg) (plan : MachPlan) : Prop :=
  plan.hasCallReg = true ∧ Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir) = none

instance (ir : PackedIrProg) (plan : MachPlan) : Decidable (CallxLive ir plan) := inferInstanceAs (Decidable (_ ∧ _))

end Trjitt.Backend

namespace Trjitt.Backend.FrameGuest

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal

/-- The access at displacement `off` of width `mw` lies in the frame below `r10`. This is the
    condition under which the optimizer selects a fast-frame op on versions with fixed frames. -/
def frameFits (F : Nat) (mw : MemWidth) (off : Int16) : Bool :=
  decide (-(F : Int) ≤ off.toInt) && decide (off.toInt + mw.bytes.toNat ≤ 0)

end Trjitt.Backend.FrameGuest

namespace Trjitt.Backend.X64ColdMacro

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest

/-- `Windowless`. -/
def windowlessB (p : PackedIrProg) : Bool :=
  (List.range p.numSlots).all fun q => match p.getSlot q with
    | .checkedWindow .. => false
    | _ => true


/-- The two loads of a `winLoadPair64` in a program that caches no window. The first must not write the base of the second. -/
def pairInsns (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winLoadPair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 t base off _ =>
      if t == r2 && (r1 != base && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && windowlessB p)) then
        some (.ldx .b8 r1 base (Int16.ofInt (off.toInt - 8)), .ldx .b8 r2 base off) else none
    | _ => none
  | _ => none

/-- Their words. -/
def pairToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match pairInsns p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

/-- The two stores of a `winStorePair64` in a program that caches no window. -/
def storePairInsns (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winStorePair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base t off _ =>
      if t == r2 && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && windowlessB p) then
        some (.stx .b8 base r1 (Int16.ofInt (off.toInt - 8)), .stx .b8 base r2 off) else none
    | _ => none
  | _ => none

/-- Their words. -/
def storePairToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match storePairInsns p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

/-- Whether slot `pc` is such a pair. -/
def pairAtB (p : PackedIrProg) (pc : Nat) : Bool := (pairInsns p pc).isSome || (storePairInsns p pc).isSome

/-- The words of a macro. -/
def macroToks (p : PackedIrProg) (pc : Nat) : Option (List Token) := (fixedToks p pc).or ((pairToks p pc).or (storePairToks p pc))

end Trjitt.Backend.X64ColdMacro

namespace Trjitt.Backend.X64ColdRepair

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro

/-- A vector register the invalidation mask names. -/
def cleared (mask : UInt16) (l : List Nat) (y : Fin 16) : Bool := l.any fun i => clearSlot mask i && xreg i.toUInt8 == y

end Trjitt.Backend.X64ColdRepair

namespace Trjitt.Backend.X64XmmPlanProofs

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair

/-- The operations a mirror of the 8-byte slot `r10 + off` survives in `X64Xmm.block`. -/
def keptOp (off : Int16) (op : IrOpView) : Bool :=
  LoopSuperblock.written op &&& IrOpView.regBit 10 == 0 &&
  match op with
  | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. => false
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. => false
  | .fastFrameStoreImm w off' _ => X64Xmm.disjoint off' w ⟨off, 0, 0, 0⟩
  | .fastFrameStoreReg w _ off' => X64Xmm.disjoint off' w ⟨off, 0, 0, 0⟩
  | _ => true

end Trjitt.Backend.X64XmmPlanProofs

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs

/-- What the vector plan keeps in register `x`: the pointer of the window of `span` bytes at `r[base] + minOff`, or the eight bytes
    of the frame slot `r10 + off`. -/
inductive Cert
  | win (x : UInt8) (base : Sbpf.Reg) (minOff : Int32) (span : UInt32) (wr : Bool)
  | slot (x : UInt8) (off : Int16)
  deriving DecidableEq, Inhabited, Repr

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.X64BlockRun.Cert

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs

/-- The vector register. -/
def reg : Cert → UInt8
  | .win x .. | .slot x _ => x

/-- An operation that leaves the certificate good. -/
def keptBy (op : IrOpView) : Cert → Bool
  | .win _ base .. => op.defRegMask &&& IrOpView.regBit base == 0
  | .slot _ off => keptOp off op

end Trjitt.Backend.X64BlockRun.Cert

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun.Cert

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

/-- An unsigned division by a constant other than zero, which cannot trap. -/
def udivOk (a : AluOp) (imm : Int32) : Bool := (a == .div || a == .mod) && imm != 0

/-- The certificates behind slot `pc`. A slot that can go elsewhere or call out ends them all. -/
def flowOp (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) (cs : List Cert) : List Cert :=
  match op with
  | .fastFrameStoreReg .. => match madeAt xmm pc op with
    | some d => cs.filter (fun c => c.keptBy op && c.reg != d.reg) ++ [d]
    | none => cs.filter (·.keptBy op)
  | .alu64Imm .. | .alu32Imm .. | .alu64Reg .. | .alu32Reg .. | .ldx .. | .endian .. | .lddw .. | .nop _ | .checkedWindow .. | .fastFrameLoad .. | .fastFrameStoreImm .. | .fastWinLoad .. | .fastWinStoreReg ..
  | .macroOp .leaImm64 .. | .macroOp .zextShift64 .. | .macroOp .sextShift64 .. | .macroOp .ubfx64 .. | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 ..
  | .macroOp .rot64Imm .. | .macroOp .shiftAdd64 .. | .macroOp .constUdiv64 .. | .macroOp .constUdiv32 ..
  | .macroOp .csel64 .. | .macroOp .boolCset64 .. | .macroOp .uMin64 .. | .macroOp .uMax64 ..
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
      flowTo ir xmm e (e - s) (s + 1) ((behindGuards h [g] (if g.writable then [] else r.1)).filter (·.keptBy op), r.2.set! s r.1)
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

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.X64ReturnSites

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert

/-- The slot `q` behind a call: no register is counted on when the callee returns there. `K` is the table of certificates. -/
def backB (ir : PackedIrProg) (K : Array (List Cert)) (q : Nat) : Bool := afterB ir q && (K.getD q []).isEmpty

/-- An instruction of the program's text the stepper simulation covers, at slot `pc`. -/
def wordB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (pc : Nat) (i : Insn) : Bool :=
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

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites

/-- The pool takes the instructions of `[s, e)` as the run of a block that charges `cost`. -/
def coldTakes (ir : PackedIrProg) (s e cost : Nat) : Bool := ((ColdPool.init 0).appendRun ir s e cost).2

/-- The emitter's test. -/
def runTakes (ir : PackedIrProg) (s e cost : Nat) : Bool := X64ColdMacro.replays ir s e && coldTakes ir s e cost

end Trjitt.Backend.X64ColdBroke

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke

variable (ir : PackedIrProg) (plan : MachPlan) (i : Nat)

/-- The kind slice `sl` of block `i` is emitted with. -/
def slKind (sl : MachSlice) : SliceKind :=
  if sl.startPc == ((drvInp plan).block i).startPc then kindAt ir (drvInp plan) i else sl.kind

/-- The guards of a slice kind. -/
def guardsOf : SliceKind → List WindowGuardPlan
  | .plain => []
  | .guarded1 g => [g]
  | .guarded2 g h => [g, h]

/-- Whether the emitter keeps the window of guard `g` in a vector register over the slice `sl`. -/
def spills (sl : MachSlice) (g : WindowGuardPlan) : Bool :=
  g.clobbersHostReg || (if g.winSlot == 0 then (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).1
    else (sliceClobbersWinRegs ir sl.startPc.toNat sl.endPc.toNat).2)

/-- The guards of a slice. -/
abbrev guardPair (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) : List WindowGuardPlan := g0 :: g1.toList

end Trjitt.Backend.X64BlockRun

namespace Trjitt.Backend.RegMacro

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke

/-- What the code of a macro asks of its constants. -/
def constOk (k : MacroKind) (a0 a1 : UInt32) : Bool := match k with
  | .rot64Imm => decide (1 ≤ a0.toNat) && decide (a0.toNat < 64)
  | .rot32Imm => decide (1 ≤ a0.toNat) && decide (a0.toNat < 32)
  | .sextShift64 => a0 == 8 || a0 == 16 || a0 == 32
  | .ubfx64 => decide (a0.toNat < 64) && (decide (0 < a1.toNat) && decide (a1.toNat < 64))
  | .shiftAdd64 => decide (a0.toNat < 64)
  | .constUdiv64 | .constUdiv32 => a1 != 0
  | .pubkeyEqBranch | .winLoadPair64 | .winStorePair64 => false
  | _ => true

end Trjitt.Backend.RegMacro

namespace Trjitt.Backend.X64ProgramSim

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro

/-- The block's loop, if the emitter selects one. -/
abbrev loopOf (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Option LoopSuperblock.Plan :=
  LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
    (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i)

end Trjitt.Backend.X64ProgramSim

namespace Trjitt.Backend.X64ColdMacro

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro Trjitt.Backend.X64ProgramSim

/-- The register slot 0 of a comparison loads: of the two that slot 2 names, the one slot 1 does not load. -/
abbrev firstTemp (x y tB : Reg) : Reg := if x == tB then y else x

/-- `TailOk` of a pubkey comparison at `pc`. -/
def pkTailB (p : PackedIrProg) (pc : Nat) : Bool :=
  match p.getSlot (pc + 1), p.getSlot (pc + 2), p.getSlot (pc + 3) with
  | .fastWinLoad _ .b8 tB b ob _, .alu64Reg .xor x y, .fastWinLoad _ .b8 _ a oa _ =>
    firstTemp x y tB != a && (firstTemp x y tB != b && (decide (-32760 ≤ oa.toInt) &&
      (List.range 15).all fun k => pkSlotOk a b (oa.toInt - 8) ob.toInt (k + 1) (p.getSlot (pc + (k + 1)))))
  | _, _, _ => false

/-- The words of the `n` slots from `pc` on, if each has one. -/
def wordsFrom (p : PackedIrProg) : Nat → Nat → Option (List Token)
  | _, 0 => some []
  | pc, n + 1 => match decodeColdIrSlot p pc false with
    | .ok (1, some t) => (wordsFrom p (pc + 1) n).map (t :: ·)
    | _ => none

/-- The words of a pubkey comparison in a program that caches no window. -/
def pubkeyToks (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match p.getSlot pc with
  | .macroOp .pubkeyEqBranch 16 0 0 _ _ _ _ _ _ => if pkTailB p pc && windowlessB p then wordsFrom p pc 15 else none
  | _ => none

end Trjitt.Backend.X64ColdMacro

namespace Trjitt.Backend.X64PlannerCover

/-- The plan of the production compiler. -/
abbrev planOf (ir : PackedIrProg) : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- The same plan with the blocks that start at the slots `order` first. `order` is a hint from a profile of what ran, or empty. -/
abbrev planIn (order : Array UInt32) (ir : PackedIrProg) : MachPlan :=
  buildMachPlan ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }

theorem planIn_empty (ir : PackedIrProg) : planIn #[] ir = planOf ir := rfl

end Trjitt.Backend.X64PlannerCover
