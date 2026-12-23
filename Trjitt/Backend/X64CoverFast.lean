import Trjitt.Backend.X64Cover
import Trjitt.Backend.FastFinalize

/-!
# The coverage check, with its tables computed once

`coverB` names the vector plan, the window edges and the out-of-compute map of the whole program at every slot, and looks for cached windows in the whole
program at every pair. `Tables` holds them. Each `...T` below is
its `...B` of `X64Cover` with the tables in their place (`...W`: with the answer of `windowlessB`), and `coverB_eq_fast` lets the compiler run these.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64CoverCheck

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.ColdOp
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ProgramSim

structure Tables where
  plan   : MachPlan
  inp    : X64Stream.Input
  xmm    : X64Xmm.Plan
  edges  : Array WindowEdges.Entry
  ooc    : Array UInt32
  /-- No slot caches a window. -/
  wl     : Bool

def routedT (t : Tables) (i : Nat) : Bool := t.edges[i]!.reuseNext && i + 1 < t.inp.headers.size && t.ooc[i + 1]! != 0xFFFFFFFF
def kindT (t : Tables) (i : Nat) : SliceKind := if t.edges[i]!.reuseNext then t.edges[i]!.kind else WindowEdges.firstKind (t.inp.block i)
def childOocT (t : Tables) (i : Nat) : UInt32 := if i + 1 < t.ooc.size then t.ooc[i + 1]! else 0xffffffff
def clearT (t : Tables) (i : Nat) : UInt16 := (X64Xmm.hint t.xmm (t.inp.block i).startPc.toNat).incoming
def slKindT (t : Tables) (i : Nat) (sl : MachSlice) : SliceKind := if sl.startPc == (t.inp.block i).startPc then kindT t i else sl.kind

def pairInsnsW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winLoadPair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 t base off _ =>
      if t == r2 && (r1 != base && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && w)) then
        some (.ldx .b8 r1 base (Int16.ofInt (off.toInt - 8)), .ldx .b8 r2 base off) else none
    | _ => none
  | _ => none

def pairToksW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match pairInsnsW w p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

def storePairInsnsW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (Insn × Insn) :=
  match p.getSlot pc with
  | .macroOp .winStorePair64 2 2 2 _ r1 r2 _ _ _ => match p.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base t off _ =>
      if t == r2 && (decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8) && w) then
        some (.stx .b8 base r1 (Int16.ofInt (off.toInt - 8)), .stx .b8 base r2 off) else none
    | _ => none
  | _ => none

def storePairToksW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match storePairInsnsW w p pc with
  | some (i, j) => [i, j].mapM (encodeColdInsn p.version)
  | none => none

def pairAtBW (w : Bool) (p : PackedIrProg) (pc : Nat) : Bool := (pairInsnsW w p pc).isSome || (storePairInsnsW w p pc).isSome

def macroToksW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (List Token) := (fixedToks p pc).or ((pairToksW w p pc).or (storePairToksW w p pc))

def pubkeyToksW (w : Bool) (p : PackedIrProg) (pc : Nat) : Option (List Token) :=
  match p.getSlot pc with
  | .macroOp .pubkeyEqBranch 16 0 0 _ _ _ _ _ _ => if pkTailB p pc && w then wordsFrom p pc 15 else none
  | _ => none

def wholeBW (w : Bool) (ir : PackedIrProg) (e q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || match macroToksW w ir q with
    | some toks => decide (q + toks.length ≤ e)
    | none => false

def wholeAllW (w : Bool) (ir : PackedIrProg) (e : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => wholeBW w ir e pc && wholeAllW w ir e n (pc + 1)

def coldBW (w : Bool) (ir : PackedIrProg) (q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || ((macroToksW w ir q).isSome || (fusedTok ir q).isSome)

def coldKeyAllW (w : Bool) (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => (coldBW w ir pc || (pubkeyToksW w ir pc).isSome) && coldKeyAllW w ir n (pc + 1)

def pairBW (w : Bool) (ir : PackedIrProg) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .macroOp .winLoadPair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 _ base off _ => decide (a0.toNat < 2 ^ 16) && ((gs.any fun g => g.winSlot == ws && (g.baseReg == base &&
        (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat)))) && w)
    | _ => false
  | .macroOp .winStorePair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base _ off _ => (decide (a0.toNat < 2 ^ 16) && decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8)) &&
        ((gs.any fun g => g.winSlot == ws && (g.baseReg == base && (g.writable &&
          (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat))))) && w)
    | _ => false
  | _ => false

def guardOpBW (w : Bool) (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d imm => wregOk d && (!trapsOnDiv op || udivOk op imm)
  | .alu32Imm op _ imm => !trapsOnDiv op || udivOk op imm
  | .alu64Reg op _ _ | .alu32Reg op _ _ => !trapsOnDiv op
  | .endian .. | .lddw .. | .nop _ | .checkedWindow .. => true
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | .fastWinLoad ws w d base off delta => wregOk d && gs.any fun g => throughB g ws w base off delta false
  | .fastWinStoreReg ws w base src off delta => rregOk src && gs.any fun g => throughB g ws w base off delta true
  | .fastWinStoreImm ws w base off delta _ => gs.any fun g => throughB g ws w base off delta true
  | op => fixedB op || (forkB op || (quotB op || pairBW w ir gs pc op))

def slotCertBW (w : Bool) (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (pc : Nat) (op : IrOpView) : Bool :=
  (K.getD (pc + op.slotStride) []).isEmpty ||
    ((guardOpBW w ir fast F xmm [] pc op || (branchyB op || trapB op)) && passesB xmm pc op (K.getD pc []) (K.getD (pc + op.slotStride) []))

def guardSlotBW (w : Bool) (ir : PackedIrProg) (fast : Bool) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (h : X64Xmm.Hint) (gs : List WindowGuardPlan)
    (s e pc : Nat) (op : IrOpView) : Bool :=
  ((guardOpBW w ir fast ir.cfg.stackFrameSize xmm gs pc op || trapB op) || mirrorB fast ir.cfg.stackFrameSize xmm (innerB K h s gs pc) pc op) &&
    ((decide (e ≤ pc + op.slotStride) || gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) &&
    (((!(opClobbersWinRegs op).1 || (sliceClobbersWinRegs ir s e).1) && (!(opClobbersWinRegs op).2 || (sliceClobbersWinRegs ir s e).2)) &&
      passesB xmm pc op (innerB K h s gs pc) (innerB K h s gs (pc + op.slotStride))))

def simpleBW (w : Bool) (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (pc : Nat) (op : IrOpView) : Bool :=
  (slotB fast F xmm pc op && slotCertBW w ir fast F xmm K pc op) ||
    (mirrorB fast F xmm (K.getD pc []) pc op && passesB xmm pc op (K.getD pc []) (K.getD (pc + 1) []))

def replayBW (w : Bool) (ir : PackedIrProg) (s e : Nat) : Bool :=
  if runTakes ir s e 0 then wholeAllW w ir e (e - s) s
  else walkAll ir (fun q op => match op with | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => pairAtBW w ir q | _ => true) e (e - s + 1) s

def loopOfT (t : Tables) (ir : PackedIrProg) (i : Nat) : Option LoopSuperblock.Plan :=
  LoopSuperblock.select? ir (t.inp.block i) (kindT t i)
    (if childOocT t i == 0xffffffff then none else childAt t.inp i)

def takesT (t : Tables) (ir : PackedIrProg) (i : Nat) : Bool := i != 0 && routedT t (i - 1)

def opensT (t : Tables) (i : Nat) (sl : MachSlice) : Bool := sl.startPc == (t.inp.block i).startPc

def edgeT (t : Tables) (ir : PackedIrProg) (i : Nat) (sl : MachSlice) (gs : List WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let b := t.inp.block i
  let c := t.inp.block (i + 1)
  let k := kindT t (i + 1)
  WindowEdges.isConditional (ir.getSlot e) && (e + 1 == b.endPc.toNat &&
    (sl.cuConsumedBefore.toNat + costTo ir e (e - s + 1) s + 1 == b.blockMaxCu.toNat &&
    (walkAll ir (fun _ op => gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) e (e - s + 1) s &&
    (c.startPc.toNat == b.endPc.toNat && (!c.slices.isEmpty && (!(guardsOf k).isEmpty &&
    (guardsOf k).all fun g => gs.any (fun f => coversB f g) && !spills ir c.slices[0]! g))))))

def headT (t : Tables) (ir : PackedIrProg) (i : Nat) (sl : MachSlice) : Bool :=
  !(opensT t i sl && routedT t i) && (!(opensT t i sl && takesT t ir i) &&
    ((X64Xmm.hint (t.xmm) sl.startPc.toNat).repair.isEmpty && loneHead ir sl.startPc.toNat sl.endPc.toNat))

def stopT (t : Tables) (ir : PackedIrProg) (i : Nat) (g1 : Option WindowGuardPlan) (sl : MachSlice) : Nat :=
  if g1.isNone && headT t ir i sl then sl.startPc.toNat + 1 else sl.endPc.toNat

def checksT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let h := X64Xmm.hint (t.xmm) s
  let gs := guardPair g0 g1
  g1.all (fun g => g0.winSlot != g.winSlot) && ((h.first.xmm == 0 || servesB (K.getD s []) h.first g0) &&
    (g1.all (fun g => h.second.xmm == 0 || servesB (K.getD s []) h.second g) && (saveB h.save0 0 gs && (saveB h.save1 1 gs &&
    ((h.save0 == 0 || h.save0 != h.save1) &&
    gs.all (fun g => (g.winSlot == 0 || g.winSlot == 1) && rregOk g.baseReg && decide (0 < g.span.toNat) && decide (g.span.toNat < 2 ^ 31)))))))

def guardT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let h := X64Xmm.hint (t.xmm) s
  let e := stopT t ir i g1 sl
  let gs := guardPair g0 g1
  let hands := opensT t i sl && routedT t i
  let takes := opensT t i sl && takesT t ir i
  checksT t ir K sl g0 g1 && ((!(g1.isNone && headT t ir i sl) || (ir.getSlot s).maxCu == 1) &&
    ((hands || (takes || !(g1.isNone && (h.first.xmm == 0 && (e == s + 1 && X64Xmm.singletonHeadFits ir (t.inp.block i) sl g0))))) &&
    (decide (s < e) && (decide (e ≤ sl.endPc.toNat) &&
    (walkTo ir (guardSlotBW t.wl ir fast (t.xmm) K h gs s e) e (e - s + 1) s &&
    ((K.getD e []).all (fun c => mended h c && (decide (7 ≤ c.reg.toNat) && decide (c.reg.toNat < 16))) &&
    (h.repair.all (fun f => fast && (decide (f.xmm.toNat < 16) && frameFits ir.cfg.stackFrameSize .b8 f.off)) &&
    (linearDeoptEnd ir s e == e && (replayBW t.wl ir s e &&
    ((!hands || (decide (sl.endPc.toNat < ir.numSlots) && edgeT t ir i sl gs)) &&
    (!takes || (innerB K h s gs s).isEmpty)))))))))))

def pubkeyT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) (g0 g1 : WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  (match ir.getSlot s, ir.getSlot (s + 3), ir.getSlot (s + 1) with
    | .macroOp .pubkeyEqBranch 16 0 0 wa wb _ _ a0 _, .fastWinLoad _ .b8 _ a oa _, .fastWinLoad _ .b8 _ b ob _ =>
      (wa == g0.winSlot && wb == g1.winSlot) && ((a == g0.baseReg && decide (g0.minOff.toInt + ((a0 &&& 0xFFFF).toNat : Int) + 8 = oa.toInt)) &&
        ((b == g1.baseReg && decide (g1.minOff.toInt + ((a0 >>> 16).toNat : Int) = ob.toInt)) &&
          (decide ((a0 &&& 0xFFFF).toNat + 32 ≤ g0.span.toNat) && decide ((a0 >>> 16).toNat + 32 ≤ g1.span.toNat))))
    | _, _, _ => false) &&
  (checksT t ir K sl g0 (some g1) && (!(opensT t i sl && (takesT t ir i || routedT t i)) && (e == s + 16 &&
    (e == (t.inp.block i).endPc.toNat && (t.wl && ((K.getD e []).isEmpty &&
      (X64Xmm.hint (t.xmm) s).repair.all (fun f => fast && (decide (f.xmm.toNat < 16) && frameFits ir.cfg.stackFrameSize .b8 f.off))))))))

def sliceT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let h := X64Xmm.hint (t.xmm) s
  let P := simpleBW t.wl ir fast ir.cfg.stackFrameSize (t.xmm) K
  match slKindT t i sl with
  | .plain => walkAll ir P e (e - s + 1) s
  | .guarded1 g => (!(opensT t i sl && (takesT t ir i || routedT t i)) && (h.first.xmm == 0 && (decide (h.save0.toNat < 16) && (h.save1 == 0 &&
      (((h.repair.isEmpty && loneHead ir s e) || s + 1 == e) &&
        (X64Xmm.singletonHeadFits ir (t.inp.block i) sl g && (loneOpB g (ir.getSlot s) &&
          ((K.getD (s + 1) []).all (fun c => c.keptBy (ir.getSlot s) && (decide (7 ≤ c.reg.toNat) &&
            (behindGuards h [g] (if g.writable then [] else K.getD s [])).contains c)) && walkAll ir P e (e - s + 1) (s + 1))))))))) ||
      (guardT t ir K fast i sl g none && walkAll ir P e (e - stopT t ir i none sl + 1) (stopT t ir i none sl))
  | .guarded2 g g' => guardT t ir K fast i sl g (some g') || pubkeyT t ir K fast i sl g g'

def slicesT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (fast : Bool) (i : Nat) : List MachSlice → Nat → Nat → Bool
  | [], pc, cu => pc == (t.inp.block i).endPc.toNat && cu == (t.inp.block i).blockMaxCu.toNat
  | sl :: l, pc, cu =>
    let s := sl.startPc.toNat
    let e := sl.endPc.toNat
    pc == s && (cu == sl.cuConsumedBefore.toNat && (decide (s < e) && (decide (e ≤ (t.inp.block i).endPc.toNat) &&
      (walkTo ir (fun _ _ => true) e (e - s + 1) s && (sliceT t ir K fast i sl &&
        slicesT t ir K fast i l e (cu + costTo ir e (e - s + 1) s))))))

def spinT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (fast : Bool) (i : Nat) : Bool :=
  let s := t.plan.blocks[i]!.startPc.toNat
  let e := t.plan.blocks[i]!.endPc.toNat
  (match kindT t i with | .plain => true | _ => false) && (!takesT t ir i && (!routedT t i &&
    ((K.getD s []).isEmpty && ((K.getD e []).isEmpty &&
      walkAll ir (slotB fast ir.cfg.stackFrameSize (t.xmm)) e (e - s + 1) s))))

def blockT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (fast : Bool) (i : Nat) : Bool :=
  let s := t.plan.blocks[i]!.startPc.toNat
  let e := t.plan.blocks[i]!.endPc.toNat
  let c := t.plan.blocks[i]!.blockMaxCu.toNat
  ((loopOfT t ir i).isNone || spinT t ir K fast i) &&
  (if (t.inp.block i).slices.isEmpty then
      walkAll ir (simpleBW t.wl ir fast ir.cfg.stackFrameSize (t.xmm) K) e (e - s + 1) s
    else slicesT t ir K fast i (t.inp.block i).slices.toList (t.inp.block i).startPc.toNat 0) &&
  entryB (clearT t i) (K.getD s []) &&
  walkAll ir (fun _ => opB fast) e (e - s + 1) s &&
  (decide (c ≤ 1) || isPureFixedSlotOocBlock ir s e || (coldKeyAllW t.wl ir (e - s) s && runTakes ir s e c) ||
    (!runTakes ir s e c && walkTo ir (fun q op => nativeB op || (closesB op || (pairAtBW t.wl ir q || op.isKey))) e (e - s + 1) s))

def midSlotT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) (tg : Array Nat) (pc : Nat) : Bool :=
  let inp := t.inp
  let u := tg[pc]!
  (match ir.getSlot pc with
    | .callImm _ | .callReg _ => backB ir K (pc + 1)
    | _ => true) &&
  if ir.isLeader pc then
    decide (1 ≤ u) && (decide (u - 1 < inp.headers.size) && (decide (u < X64Stream.midBase) &&
      ((inp.block (u - 1)).startPc.toNat == pc && inp.headers[u - 1]!.startPc.toNat == pc)))
  else if ir.getSlot pc == .empty then u == 0
  else u == X64Stream.midBase + pc && match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .ok i => wordB ir t.plan K pc i
    | .error _ => true

def midT (t : Tables) (ir : PackedIrProg) (K : Array (List Cert)) : Bool :=
  !(t.plan.hasCallReg && (Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir)).isNone) || (decide (ir.numSlots < 2 ^ 30) && (t.inp.targets.size == ir.numSlots &&
    (List.range ir.numSlots).all (midSlotT t ir K t.inp.targets)))

/-- `oocMap`, with the first identifier computed once. -/
def oocFast (ir : PackedIrProg) (inp : X64Stream.Input) : Array UInt32 :=
  let base := (mkFixedTargets ir.numSlots).coldOocBase
  Id.run do
    let mut arr := Array.replicate inp.headers.size (0xFFFFFFFF : UInt32)
    for i in [:inp.info.coldOocDescs.size] do
      let d := inp.info.coldOocDescs[i]!
      if d.blockId.toNat < arr.size then arr := arr.set! d.blockId.toNat (base + i.toUInt32)
    return arr

theorem oocFast_eq : @oocFast = @oocMap := rfl

def tables (ir : PackedIrProg) (plan : MachPlan) : Tables :=
  let inp := drvInp plan
  let edges := streamEdges ir inp.headers inp.block
  ⟨plan, inp, X64Xmm.planFor ir inp.headers.size inp.block edges, edges, oocFast ir inp, windowlessB ir⟩

/-- `certTable`, from the tables. -/
def certsT (t : Tables) (ir : PackedIrProg) : Array (List Cert) :=
  if t.xmm.all fun h => h.save0 == 0 && h.save1 == 0 && h.frame == 0 then #[] else
  ((List.range t.inp.headers.size).foldl (flowBlock ir t.inp t.xmm t.edges) ([], ir.numSlots, Array.replicate ir.numSlots [])).2.2

def coverT (t : Tables) (ir : PackedIrProg) (fast : Bool) : Bool :=
  let K := certsT t ir
  !(ir.getSlot ir.entryPc == .empty) && (clearT t 0 == 0 && ((List.range t.plan.blocks.size).all (blockT t ir K fast) && midT t ir K))

def coverFast (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) : Bool := coverT (tables ir plan) ir fast

/-! ## They are the same -/

section
variable (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool)

theorem wholeAllW_eq (e : Nat) : ∀ n pc, wholeAllW (windowlessB ir) ir e n pc = wholeAll ir e n pc
  | 0, _ => rfl
  | n + 1, pc => by unfold wholeAllW wholeAll; rw [wholeAllW_eq e n]; rfl

theorem coldKeyAllW_eq : ∀ n pc, coldKeyAllW (windowlessB ir) ir n pc = coldKeyAll ir n pc
  | 0, _ => rfl
  | n + 1, pc => by unfold coldKeyAllW coldKeyAll; rw [coldKeyAllW_eq n]; rfl

theorem replayW_eq (s e : Nat) : replayBW (windowlessB ir) ir s e = replayB ir s e := by
  unfold replayBW replayB; rw [wholeAllW_eq]; rfl

theorem guardT_eq (i : Nat) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) :
    guardT (tables ir plan) ir K fast i sl g0 g1 = guardB ir plan K fast i sl g0 g1 := by
  unfold guardT guardB
  simp only [show (tables ir plan).wl = windowlessB ir from rfl, replayW_eq]
  rfl

theorem sliceT_eq (i : Nat) (sl : MachSlice) : sliceT (tables ir plan) ir K fast i sl = sliceB ir plan K fast i sl := by
  unfold sliceT sliceB; simp only [guardT_eq]; rfl

theorem slicesT_eq (i : Nat) : ∀ l pc cu, slicesT (tables ir plan) ir K fast i l pc cu = slicesB ir plan K fast i l pc cu
  | [], _, _ => rfl
  | sl :: l, pc, cu => by unfold slicesT slicesB; simp only [slicesT_eq i l, sliceT_eq]; rfl

theorem blockT_eq (i : Nat) : blockT (tables ir plan) ir K fast i = blockB ir plan K fast i := by
  unfold blockT blockB; simp only [slicesT_eq, show (tables ir plan).wl = windowlessB ir from rfl, coldKeyAllW_eq]; rfl

theorem coverB_eq_fast : @coverB = @coverFast := by
  funext ir plan fast
  unfold coverFast coverT coverB
  simp only [funext (blockT_eq ir plan _ fast)]
  rfl

end

#trjitt_verify_axioms coverB_eq_fast

end Trjitt.Backend.X64CoverCheck

namespace Trjitt.Backend.X64Safe

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.X64Emit Trjitt.Backend.X64CoverCheck
open Trjitt.Backend.X64PlannerCover (planIn)

/-- The blocks the check rejects. -/
def rejectedBlocks (t : Tables) (ir : PackedIrProg) : List Nat :=
  let K := certsT t ir
  (List.range t.plan.blocks.size).filter fun i => !blockT t ir K (fastOf ir) i

/-- One round: nothing if the program is accepted, else the program with the rejected blocks written out. -/
def roundFast (ir : PackedIrProg) (plan : MachPlan) : Option PackedIrProg :=
  if ir.getSlot ir.entryPc == .empty then none else
  let t := tables ir plan
  if coverT t ir (fastOf ir) then none else
  let bad := rejectedBlocks t ir
  some (lowerIr ir true fun pc => bad.any fun i => decide (plan.blocks[i]!.startPc.toNat ≤ pc) && decide (pc < plan.blocks[i]!.endPc.toNat))

def writeOutFast (order : Array UInt32) : Nat → PackedIrProg → PackedIrProg
  | 0, ir => lowerIr ir true fun _ => true
  | n + 1, ir => match roundFast ir (planIn order ir) with
    | none => ir
    | some ir' => writeOutFast order n ir'

/-- `safeIr` if the program is not accepted, else nothing. -/
def rewriteFast (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : Option PackedIrProg := (roundFast ir plan).map (writeOutFast order 4)

theorem roundFast_eq (ir : PackedIrProg) (plan : MachPlan) :
    roundFast ir plan = if accepts ir plan then none else some (lowerIr ir true (rejected ir plan)) := by
  have h : (accepts ir plan : Bool) = ((ir.getSlot ir.entryPc == .empty) || coverT (tables ir plan) ir (fastOf ir)) := by
    unfold accepts; rw [coverB_eq_fast]; rfl
  unfold roundFast
  cases he : (ir.getSlot ir.entryPc == .empty) with
  | true => rw [he] at h; rw [h]; rfl
  | false =>
    rw [he, Bool.false_or] at h
    rw [h]
    cases hc : coverT (tables ir plan) ir (fastOf ir) with
    | true => simp only [hc, Bool.false_eq_true, ↓reduceIte]
    | false =>
      have hr : rejected ir plan = fun pc => (rejectedBlocks (tables ir plan) ir).any fun i =>
          decide (plan.blocks[i]!.startPc.toNat ≤ pc) && decide (pc < plan.blocks[i]!.endPc.toNat) := by
        unfold rejected rejectedBlocks
        simp only [funext (blockT_eq ir plan _ (fastOf ir))]
        rfl
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hr]

theorem writeOutFast_eq (order : Array UInt32) : ∀ n ir, writeOutFast order n ir = writeOut order n ir
  | 0, _ => rfl
  | n + 1, ir => by
    unfold writeOutFast writeOut
    rw [roundFast_eq]
    cases accepts ir (planIn order ir) with
    | true => rfl
    | false => exact writeOutFast_eq order n _

theorem rewriteFast_eq (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) :
    rewriteFast order ir plan = if accepts ir plan then none else some (safeIr order ir plan) := by
  unfold rewriteFast safeIr
  rw [roundFast_eq]
  cases accepts ir plan with
  | true => rfl
  | false => exact congrArg some (writeOutFast_eq order 4 _)

#trjitt_verify_axioms rewriteFast_eq

end Trjitt.Backend.X64Safe
