import Trjitt.Backend.X64PlanDefs

/-!
# The x86-64 compiler and the check it runs

`compileSafe` is the compiler the C interface calls and the target theorem is about (`X64Safe.target` in `Trjitt/Backend/X64Inst.lean`). `coverB` decides whether
the simulation covers a program as it is. The definitions keep the names of the proof modules that speak of them, and nothing here depends on a proof.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.ColdOp

namespace Trjitt.Backend.X64CoverCheck

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro Trjitt.Backend.X64ProgramSim

/-- An eight-byte frame access the vector plan leaves in memory. -/
def frameHomeB (xmm : X64Xmm.Plan) (pc : Nat) : MemWidth → Bool
  | .b8 => (X64Xmm.hint xmm pc).frame == 0
  | _ => true

/-- `MacroSlot`. -/
def fixedB : IrOpView → Bool
  | .macroOp .leaImm64 _ ct ca d s _ _ _ _ => wregOk d && (rregOk s && decide (decodeMacroCu ca ≤ decodeMacroCu ct))
  | .macroOp .zextShift64 _ ct ca d s _ _ a _ | .macroOp .sextShift64 _ ct ca d s _ _ a _ =>
    wregOk d && (wregOk s && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && ((a == 8 || a == 16) || a == 32)))
  | .macroOp .ubfx64 _ ct ca d s _ _ a w =>
    wregOk d && (wregOk s && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && (decide (a.toNat < 64) && (decide (0 < w.toNat) && decide (w.toNat < 64)))))
  | .macroOp .rot64Imm _ ct ca d s _ _ _ _ => wregOk d && (wregOk s && decide (decodeMacroCu ca ≤ decodeMacroCu ct))
  | .macroOp .shiftAdd64 _ ct ca d s i _ a _ =>
    wregOk d && (wregOk s && (wregOk i && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && decide (a.toNat < 64))))
  | _ => false

/-- A division by a constant (`QuotSlot`). -/
def quotB : IrOpView → Bool
  | .macroOp .constUdiv64 _ ct ca d _ _ _ _ a1 | .macroOp .constUdiv32 _ ct ca d _ _ _ _ a1 =>
    wregOk d && (decide (decodeMacroCu ca ≤ decodeMacroCu ct) && a1 != 0)
  | _ => false

/-- A macro whose price depends on a comparison (`ForkSlot`). -/
def forkB : IrOpView → Bool
  | .macroOp .csel64 _ _ _ d l t f a0 _ => wregOk d && (wregOk l && (wregOk t && (wregOk f &&
      (((a0 >>> 8) &&& 1) == 1 || decide ((a0 >>> 16).toUInt8.toNat < 10)))))
  | .macroOp .boolCset64 _ _ _ d l r _ _ _ | .macroOp .uMin64 _ _ _ d l r _ _ _ | .macroOp .uMax64 _ _ _ d l r _ _ _ =>
    wregOk d && (wregOk l && wregOk r)
  | _ => false

/-- `RegMacro.Ok`: a macro that computes in registers. -/
def macroB : IrOpView → Bool
  | .macroOp k _ ct ca r0 r1 r2 r3 a0 a1 => macroOperandOk k ct ca r0 r1 r2 r3 a0 && RegMacro.constOk k a0 a1
  | _ => false

/-- `SlotOk`, given that the operands are admissible. -/
def slotB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d _ => wregOk d || (!fast && (op == .add && d == 10))
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja ..
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. | .nop _ | .checkedWindow ..
  | .empty | .callImm _ | .callSyscall _ | .callReg _ | .exit => true
  | .frameBump _ => !fast
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | op => macroB op

/-- Every slot the walk from `pc` meets in front of `e` passes `P`. -/
def walkAll (ir : PackedIrProg) (P : Nat → IrOpView → Bool) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => if e ≤ pc then true else P pc (ir.getSlot pc) && walkAll ir P e n (pc + (ir.getSlot pc).slotStride)

/-- The slots `[pc, pc + n)` pass `P`. -/
def rangeAll (ir : PackedIrProg) (P : IrOpView → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => P (ir.getSlot pc) && rangeAll ir P n (pc + 1)

/-- `MacroIn`: slot `q` is one instruction, or a macro that is its words and ends in front of `e`. -/
def wholeB (ir : PackedIrProg) (e q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || match X64ColdMacro.macroToks ir q with
    | some toks => decide (q + toks.length ≤ e)
    | none => false

def wholeAll (ir : PackedIrProg) (e : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => wholeB ir e pc && wholeAll ir e n (pc + 1)

/-- `ColdSlot`: a slot the cold path of a block goes over. -/
def coldB (ir : PackedIrProg) (q : Nat) : Bool :=
  unitSlot (ir.getSlot q) || ((X64ColdMacro.macroToks ir q).isSome || (X64ColdMacro.fusedTok ir q).isSome)

def coldAll (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => coldB ir pc && coldAll ir n (pc + 1)

/-- The same with comparisons of two keys, which the x86-64 stepper goes over too. -/
def coldKeyAll (ir : PackedIrProg) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => (coldB ir pc || (X64ColdMacro.pubkeyToks ir pc).isSome) && coldKeyAll ir n (pc + 1)

/-- The walk from `pc` lands on `e`, and every slot it meets passes `P`. -/
def walkTo (ir : PackedIrProg) (P : Nat → IrOpView → Bool) (e : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc => if pc = e then true else decide (pc < e) && (P pc (ir.getSlot pc) && walkTo ir P e n (pc + (ir.getSlot pc).slotStride))

/-- A slot that ends the copy: an empty one or a call. -/
def closesB : IrOpView → Bool
  | .empty | .callImm _ | .callSyscall _ | .callReg _ => true
  | _ => false

/-- `NativeSlot`, given that the operands are admissible. -/
def nativeB : IrOpView → Bool
  | .alu64Imm op d _ => wregOk d || (op == .add && d == 10)
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .stx .. | .stImm .. | .ja .. | .exit
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm ..
  | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. | .frameBump _ | .checkedWindow .. | .fusedCmpBranch .. => true
  | .nop c => decide (c.toNat ≤ 1)
  | op => macroB op && decide (op.maxCu ≤ op.slotSpan)

/-- What the slots of the walk from `pc` to `e` cost. -/
def costTo (ir : PackedIrProg) (e : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, pc => if pc < e then (ir.getSlot pc).maxCu + costTo ir e n (pc + (ir.getSlot pc).slotStride) else 0

/-- The access of a lone slice behind guard `g`. -/
def loneOpB (g : WindowGuardPlan) : IrOpView → Bool
  | .fastWinLoad ws w d base off delta =>
    ws == 0 && delta == 0 && wregOk d && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && !g.writable
  | .fastWinStoreReg ws w base src off delta =>
    ws == 0 && delta == 0 && rregOk src && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | .fastWinStoreImm ws w base off delta _ =>
    ws == 0 && delta == 0 && rregOk base && g.baseReg == base && g.minOff == Int32.ofInt off.toInt &&
      g.span == w.bytes.toUInt32 && g.writable
  | _ => false

/-- An access through guard `g`: slot, base, offset, bytes and permission. -/
def throughB (g : WindowGuardPlan) (ws : UInt8) (w : MemWidth) (base : Sbpf.Reg) (off : Int16) (delta : UInt16) (wr : Bool) : Bool :=
  g.winSlot == ws && g.baseReg == base && decide (g.minOff.toInt + (delta.toNat : Int) = off.toInt) &&
    decide (delta.toNat + w.bytes.toNat ≤ g.span.toNat) && (!wr || g.writable)

/-- A paired access through one of the guards `gs`. -/
def pairB (ir : PackedIrProg) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .macroOp .winLoadPair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinLoad _ .b8 _ base off _ => decide (a0.toNat < 2 ^ 16) && ((gs.any fun g => g.winSlot == ws && (g.baseReg == base &&
        (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat)))) && X64ColdMacro.windowlessB ir)
    | _ => false
  | .macroOp .winStorePair64 2 2 2 ws _ _ _ a0 _ => match ir.getSlot (pc + 1) with
    | .fastWinStoreReg _ .b8 base _ off _ => (decide (a0.toNat < 2 ^ 16) && decide ((Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8)) &&
        ((gs.any fun g => g.winSlot == ws && (g.baseReg == base && (g.writable &&
          (decide (g.minOff.toInt + (a0.toNat : Int) + 8 = off.toInt) && decide (a0.toNat + 16 ≤ g.span.toNat))))) && X64ColdMacro.windowlessB ir)
    | _ => false
  | _ => false

/-- An operation of a slice behind the guards `gs`, given that its operands are admissible. -/
def guardOpB (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) : IrOpView → Bool
  | .alu64Imm op d imm => wregOk d && (!trapsOnDiv op || udivOk op imm)
  | .alu32Imm op _ imm => !trapsOnDiv op || udivOk op imm
  | .alu64Reg op _ _ | .alu32Reg op _ _ => !trapsOnDiv op
  | .endian .. | .lddw .. | .nop _ | .checkedWindow .. => true
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off => fast && frameFits F w off && frameHomeB xmm pc w
  | .fastFrameStoreImm w off _ => fast && frameFits F w off
  | .fastWinLoad ws w d base off delta => wregOk d && gs.any fun g => throughB g ws w base off delta false
  | .fastWinStoreReg ws w base src off delta => rregOk src && gs.any fun g => throughB g ws w base off delta true
  | .fastWinStoreImm ws w base off delta _ => gs.any fun g => throughB g ws w base off delta true
  | op => fixedB op || (forkB op || (quotB op || pairB ir gs pc op))

/-- `Passes`. -/
def passesB (xmm : X64Xmm.Plan) (pc : Nat) (op : IrOpView) (cs cs' : List Cert) : Bool :=
  cs'.all fun c => (cs.contains c && (c.keptBy op && (madeAt xmm pc op).all fun d => c.reg != d.reg)) || madeAt xmm pc op == some c

/-- A slot that falls through as it branches. -/
def branchyB : IrOpView → Bool
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. => true
  | _ => false

/-- An operation that can halt and never calls the host (`TrapOp`), given that its operands are admissible. -/
def trapB : IrOpView → Bool
  | .ldx _ d .. => wregOk d
  | .alu64Imm op d _ => wregOk d && trapsOnDiv op
  | .alu32Imm op .. | .alu64Reg op .. | .alu32Reg op .. => trapsOnDiv op
  | _ => false

/-- `SlotCert`, over the table `K`. -/
def slotCertB (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (pc : Nat) (op : IrOpView) : Bool :=
  (K.getD (pc + op.slotStride) []).isEmpty ||
    ((guardOpB ir fast F xmm [] pc op || (branchyB op || trapB op)) && passesB xmm pc op (K.getD pc []) (K.getD (pc + op.slotStride) []))

/-- `MirrorOp`. -/
def mirrorB (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (cs : List Cert) (pc : Nat) : IrOpView → Bool
  | .fastFrameStoreReg .b8 r off => fast && (frameFits F .b8 off && (wregOk r && (decide (7 ≤ (X64Xmm.hint xmm pc).frame.toNat) &&
      decide ((X64Xmm.hint xmm pc).frame.toNat < 16))))
  | .fastFrameLoad .b8 d off => fast && (frameFits F .b8 off && (wregOk d && ((X64Xmm.hint xmm pc).frame != 0 &&
      cs.contains (.slot (X64Xmm.hint xmm pc).frame off))))
  | _ => false

/-- An ordinary slot of a covered block, or a frame access with a vector register (`Simple`). -/
def simpleB (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (pc : Nat) (op : IrOpView) : Bool :=
  (slotB fast F xmm pc op && slotCertB ir fast F xmm K pc op) ||
    (mirrorB fast F xmm (K.getD pc []) pc op && passesB xmm pc op (K.getD pc []) (K.getD (pc + 1) []))

/-- `Serves`. -/
def servesB (cs : List Cert) (u : X64Xmm.Use) (g : WindowGuardPlan) : Bool :=
  cs.any fun c => match c with
    | .win x base mo span wr => x == u.xmm && (base == g.baseReg && ((!g.writable || wr) && (decide (mo.toInt ≤ g.minOff.toInt) &&
        (decide (u.delta.toInt = g.minOff.toInt - mo.toInt) && decide ((g.minOff.toInt - mo.toInt).toNat + g.span.toNat ≤ span.toNat)))))
    | .slot .. => false

/-- A copy of a pointer goes to a register of its own, and one of the guards has the window. -/
def saveB (x : UInt8) (ws : UInt8) (gs : List WindowGuardPlan) : Bool :=
  x == 0 || (decide (7 ≤ x.toNat) && (decide (x.toNat < 16) && gs.any fun g => g.winSlot == ws))

/-- `innerCerts`, over the table `K`. -/
def innerB (K : Array (List Cert)) (h : X64Xmm.Hint) (s : Nat) (gs : List WindowGuardPlan) (q : Nat) : List Cert :=
  if q = s then behindGuards h gs (K.getD q []) else K.getD q []

/-- What the walk over a guarded slice `[s, stop)` checks at one slot: the operation, that only the last one writes a window's base,
    that the emitter's scan saw its scratch registers, and what it does to the certificates. -/
def guardSlotB (ir : PackedIrProg) (fast : Bool) (xmm : X64Xmm.Plan) (K : Array (List Cert)) (h : X64Xmm.Hint) (gs : List WindowGuardPlan)
    (s e pc : Nat) (op : IrOpView) : Bool :=
  ((guardOpB ir fast ir.cfg.stackFrameSize xmm gs pc op || trapB op) || mirrorB fast ir.cfg.stackFrameSize xmm (innerB K h s gs pc) pc op) &&
    ((decide (e ≤ pc + op.slotStride) || gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) &&
    (((!(opClobbersWinRegs op).1 || (sliceClobbersWinRegs ir s e).1) && (!(opClobbersWinRegs op).2 || (sliceClobbersWinRegs ir s e).2)) &&
      passesB xmm pc op (innerB K h s gs pc) (innerB K h s gs (pc + op.slotStride))))

/-- The replay of the slots `[s, e)`: on the shared stepper if it takes them, else as an unguarded copy. -/
def replayB (ir : PackedIrProg) (s e : Nat) : Bool :=
  if runTakes ir s e 0 then wholeAll ir e (e - s) s
  else walkAll ir (fun q op => match op with | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => X64ColdMacro.pairAtB ir q | _ => true) e (e - s + 1) s

/-- Block `i` takes window checks from the block in front of it. -/
def takesB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool := i != 0 && routedAt ir (drvInp plan) (i - 1)

/-- Slice `sl` opens block `i`. -/
def opensB (plan : MachPlan) (i : Nat) (sl : MachSlice) : Bool := sl.startPc == ((drvInp plan).block i).startPc

/-- Guard `f` covers what guard `g` asks for, from the same address. -/
def coversB (f g : WindowGuardPlan) : Bool :=
  f.winSlot == g.winSlot && (f.baseReg == g.baseReg && (f.minOff == g.minOff && (f.writable == g.writable &&
    decide (g.span.toNat ≤ f.span.toNat))))

/-- Slice `sl` of block `i` may hand the windows of `gs` to block `i + 1`. -/
def edgeB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (sl : MachSlice) (gs : List WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let b := (drvInp plan).block i
  let c := (drvInp plan).block (i + 1)
  let k := kindAt ir (drvInp plan) (i + 1)
  WindowEdges.isConditional (ir.getSlot e) && (e + 1 == b.endPc.toNat &&
    (sl.cuConsumedBefore.toNat + costTo ir e (e - s + 1) s + 1 == b.blockMaxCu.toNat &&
    (walkAll ir (fun _ op => gs.all fun g => op.defRegMask &&& IrOpView.regBit g.baseReg == 0) e (e - s + 1) s &&
    (c.startPc.toNat == b.endPc.toNat && (!c.slices.isEmpty && (!(guardsOf k).isEmpty &&
    (guardsOf k).all fun g => gs.any (fun f => coversB f g) && !spills ir c.slices[0]! g))))))

/-- `headOnly`. -/
def headB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (sl : MachSlice) : Bool :=
  !(opensB plan i sl && routedAt ir (drvInp plan) i) && (!(opensB plan i sl && takesB ir plan i) &&
    ((X64Xmm.hint (drvXmm ir (drvInp plan)) sl.startPc.toNat).repair.isEmpty && loneHead ir sl.startPc.toNat sl.endPc.toNat))

/-- `guardStop`. -/
def stopB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (g1 : Option WindowGuardPlan) (sl : MachSlice) : Nat :=
  if g1.isNone && headB ir plan i sl then sl.startPc.toNat + 1 else sl.endPc.toNat

/-- `HeadOk`, but for the kind of the slice: the guards `g0` and `g1`, over the table `K`. -/
def checksB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (sl : MachSlice) (g0 : WindowGuardPlan) (g1 : Option WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let h := X64Xmm.hint (drvXmm ir (drvInp plan)) s
  let gs := guardPair g0 g1
  g1.all (fun g => g0.winSlot != g.winSlot) && ((h.first.xmm == 0 || servesB (K.getD s []) h.first g0) &&
    (g1.all (fun g => h.second.xmm == 0 || servesB (K.getD s []) h.second g) && (saveB h.save0 0 gs && (saveB h.save1 1 gs &&
    ((h.save0 == 0 || h.save0 != h.save1) &&
    gs.all (fun g => (g.winSlot == 0 || g.winSlot == 1) && rregOk g.baseReg && decide (0 < g.span.toNat) && decide (g.span.toNat < 2 ^ 31)))))))

/-- A guarded slice of block `i` behind the guards `g0` and `g1`. -/
def guardB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) (g0 : WindowGuardPlan)
    (g1 : Option WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let h := X64Xmm.hint (drvXmm ir (drvInp plan)) s
  let e := stopB ir plan i g1 sl
  let gs := guardPair g0 g1
  let hands := opensB plan i sl && routedAt ir (drvInp plan) i
  let takes := opensB plan i sl && takesB ir plan i
  checksB ir plan K sl g0 g1 && ((!(g1.isNone && headB ir plan i sl) || (ir.getSlot s).maxCu == 1) &&
    ((hands || (takes || !(g1.isNone && (h.first.xmm == 0 && (e == s + 1 && X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g0))))) &&
    (decide (s < e) && (decide (e ≤ sl.endPc.toNat) &&
    (walkTo ir (guardSlotB ir fast (drvXmm ir (drvInp plan)) K h gs s e) e (e - s + 1) s &&
    ((K.getD e []).all (fun c => mended h c && (decide (7 ≤ c.reg.toNat) && decide (c.reg.toNat < 16))) &&
    (h.repair.all (fun f => fast && (decide (f.xmm.toNat < 16) && frameFits ir.cfg.stackFrameSize .b8 f.off)) &&
    (linearDeoptEnd ir s e == e && (replayB ir s e &&
    ((!hands || (decide (sl.endPc.toNat < ir.numSlots) && edgeB ir plan i sl gs)) &&
    (!takes || (innerB K h s gs s).isEmpty)))))))))))

/-- `PubkeyOk`, but for the kind of the slice. -/
def pubkeyB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) (g0 g1 : WindowGuardPlan) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  (match ir.getSlot s, ir.getSlot (s + 3), ir.getSlot (s + 1) with
    | .macroOp .pubkeyEqBranch 16 0 0 wa wb _ _ a0 _, .fastWinLoad _ .b8 _ a oa _, .fastWinLoad _ .b8 _ b ob _ =>
      (wa == g0.winSlot && wb == g1.winSlot) && ((a == g0.baseReg && decide (g0.minOff.toInt + ((a0 &&& 0xFFFF).toNat : Int) + 8 = oa.toInt)) &&
        ((b == g1.baseReg && decide (g1.minOff.toInt + ((a0 >>> 16).toNat : Int) = ob.toInt)) &&
          (decide ((a0 &&& 0xFFFF).toNat + 32 ≤ g0.span.toNat) && decide ((a0 >>> 16).toNat + 32 ≤ g1.span.toNat))))
    | _, _, _ => false) &&
  (checksB ir plan K sl g0 (some g1) && (!(opensB plan i sl && (takesB ir plan i || routedAt ir (drvInp plan) i)) && (e == s + 16 &&
    (e == ((drvInp plan).block i).endPc.toNat && (X64ColdMacro.windowlessB ir && ((K.getD e []).isEmpty &&
      (X64Xmm.hint (drvXmm ir (drvInp plan)) s).repair.all (fun f => fast && (decide (f.xmm.toNat < 16) && frameFits ir.cfg.stackFrameSize .b8 f.off))))))))

/-- One slice of a covered block. -/
def sliceB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) (sl : MachSlice) : Bool :=
  let s := sl.startPc.toNat
  let e := sl.endPc.toNat
  let h := X64Xmm.hint (drvXmm ir (drvInp plan)) s
  let P := simpleB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) K
  match slKind ir plan i sl with
  | .plain => walkAll ir P e (e - s + 1) s
  | .guarded1 g => (!(opensB plan i sl && (takesB ir plan i || routedAt ir (drvInp plan) i)) && (h.first.xmm == 0 && (decide (h.save0.toNat < 16) && (h.save1 == 0 &&
      (((h.repair.isEmpty && loneHead ir s e) || s + 1 == e) &&
        (X64Xmm.singletonHeadFits ir ((drvInp plan).block i) sl g && (loneOpB g (ir.getSlot s) &&
          ((K.getD (s + 1) []).all (fun c => c.keptBy (ir.getSlot s) && (decide (7 ≤ c.reg.toNat) &&
            (behindGuards h [g] (if g.writable then [] else K.getD s [])).contains c)) && walkAll ir P e (e - s + 1) (s + 1))))))))) ||
      (guardB ir plan K fast i sl g none && walkAll ir P e (e - stopB ir plan i none sl + 1) (stopB ir plan i none sl))
  | .guarded2 g g' => guardB ir plan K fast i sl g (some g') || pubkeyB ir plan K fast i sl g g'

/-- The slices `l` follow one another from slot `pc` with `cu` units used to the end of the block. -/
def slicesB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) : List MachSlice → Nat → Nat → Bool
  | [], pc, cu => pc == ((drvInp plan).block i).endPc.toNat && cu == ((drvInp plan).block i).blockMaxCu.toNat
  | sl :: l, pc, cu =>
    let s := sl.startPc.toNat
    let e := sl.endPc.toNat
    pc == s && (cu == sl.cuConsumedBefore.toNat && (decide (s < e) && (decide (e ≤ ((drvInp plan).block i).endPc.toNat) &&
      (walkTo ir (fun _ _ => true) e (e - s + 1) s && (sliceB ir plan K fast i sl &&
        slicesB ir plan K fast i l e (cu + costTo ir e (e - s + 1) s))))))

/-- A slot the emitter and the planner walk alike; an unchecked frame load needs fixed frames. -/
def opB (fast : Bool) (op : IrOpView) : Bool :=
  op.slotStride == op.slotSpan && (fast || match op with | .fastFrameLoad .. => false | _ => true)

/-- `EntryCert`: `mask` names the registers the block clears. -/
def entryB (mask : UInt16) (cs : List Cert) : Bool :=
  cs.all fun c => match c with
    | .win x .. => decide (7 ≤ x.toNat) && (decide (x.toNat < 16) && X64ColdRepair.cleared mask [7, 8, 9, 10, 11, 12] (X64XmmProofs.xreg x))
    | .slot .. => false

/-- `SpinOk`: a block the emitter may unroll. -/
def spinB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  (match kindAt ir (drvInp plan) i with | .plain => true | _ => false) && (!takesB ir plan i && (!routedAt ir (drvInp plan) i &&
    ((K.getD s []).isEmpty && ((K.getD e []).isEmpty &&
      walkAll ir (slotB fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan))) e (e - s + 1) s))))

/-- One block of a covered program. -/
def blockB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (fast : Bool) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  ((loopOf ir plan i).isNone || spinB ir plan K fast i) &&
  (if ((drvInp plan).block i).slices.isEmpty then
      walkAll ir (simpleB ir fast ir.cfg.stackFrameSize (drvXmm ir (drvInp plan)) K) e (e - s + 1) s
    else slicesB ir plan K fast i ((drvInp plan).block i).slices.toList ((drvInp plan).block i).startPc.toNat 0) &&
  entryB (clearAt ir (drvInp plan) i) (K.getD s []) &&
  walkAll ir (fun _ => opB fast) e (e - s + 1) s &&
  (decide (c ≤ 1) || isPureFixedSlotOocBlock ir s e || (coldKeyAll ir (e - s) s && runTakes ir s e c) ||
    (!runTakes ir s e c && walkTo ir (fun q op => nativeB op || (closesB op || (X64ColdMacro.pairAtB ir q || op.isKey))) e (e - s + 1) s))

/-- The planner's call target of slot `pc`, and what the slot asks of the text (`MidOk`). -/
def midSlotB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) (tg : Array Nat) (pc : Nat) : Bool :=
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
def midB (ir : PackedIrProg) (plan : MachPlan) (K : Array (List Cert)) : Bool :=
  !(plan.hasCallReg && (Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir)).isNone) || (decide (ir.numSlots < 2 ^ 30) && ((drvInp plan).targets.size == ir.numSlots &&
    (List.range ir.numSlots).all (midSlotB ir plan K (drvInp plan).targets)))

/-- **The check.** -/
def coverB (ir : PackedIrProg) (plan : MachPlan) (fast : Bool) : Bool :=
  let K := certTable ir plan
  !(ir.getSlot ir.entryPc == .empty) && (clearAt ir (drvInp plan) 0 == 0 &&
    ((List.range plan.blocks.size).all (blockB ir plan K fast) && midB ir plan K))

end Trjitt.Backend.X64CoverCheck

namespace Trjitt.Backend.X64Safe

open Trjitt.Backend.X64PlannerCover (planIn)

open Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64DriverTotal Trjitt.Backend.FrameGuest Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdRepair Trjitt.Backend.X64XmmPlanProofs Trjitt.Backend.X64BlockRun Trjitt.Backend.X64BlockRun.Cert Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64ColdBroke Trjitt.Backend.RegMacro Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64PlannerCover

/-- Unchecked frame accesses are for programs with fixed frames. -/
abbrev fastOf (ir : PackedIrProg) : Bool := !ir.version.manualStackFrameBump

/-- The simulation covers this image, or the program is entered at an empty slot. -/
def accepts (ir : PackedIrProg) (plan : MachPlan) : Bool := (ir.getSlot ir.entryPc == .empty) || coverB ir plan (fastOf ir)

/-- Slots of blocks the check rejects. -/
def rejected (ir : PackedIrProg) (plan : MachPlan) : Nat → Bool :=
  let K := Trjitt.Backend.X64BlockRun.certTable ir plan
  let bad := (List.range plan.blocks.size).filter fun i => !blockB ir plan K (fastOf ir) i
  fun pc => bad.any fun i => decide (plan.blocks[i]!.startPc.toNat ≤ pc) && decide (pc < plan.blocks[i]!.endPc.toNat)

/-- `ir` with the memory operations of rejected blocks written out until all blocks are covered, at most `n` times, else with all.
    On mainnet's programs the first round is enough, but for one that takes two. -/
def writeOut (order : Array UInt32) : Nat → PackedIrProg → PackedIrProg
  | 0, ir => lowerIr ir true fun _ => true
  | n + 1, ir => if accepts ir (planIn order ir) then ir else writeOut order n (lowerIr ir true (rejected ir (planIn order ir)))

/-- The program the emitter gets when `ir` is not covered. -/
def safeIr (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : PackedIrProg := writeOut order 4 (lowerIr ir true (rejected ir plan))

/-- `plan`, or the plan in the order of the hint if there is one. -/
def laid (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : MachPlan := if order.isEmpty then plan else planIn order ir

theorem laid_eq (order : Array UInt32) (ir : PackedIrProg) : laid order ir (X64PlannerCover.planOf ir) = planIn order ir := by
  unfold laid
  split
  · rename_i h; rw [Array.isEmpty_iff.mp h]; rfl
  · rfl

/-- **The compiler**: a covered program as it is, any other with some of its memory operations written out. `order` says which blocks to place first.
    Nothing is asked of it. -/
def compileSafe (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  let plan := laid order ir plan
  if accepts ir plan then compileX64 ir plan else compileX64 (safeIr order ir plan) (planIn order (safeIr order ir plan))

end Trjitt.Backend.X64Safe
