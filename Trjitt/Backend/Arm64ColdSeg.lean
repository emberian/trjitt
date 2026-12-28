import Trjitt.Backend.Arm64ColdMidEq

/-!
# The whole cold stepper, listed: segments

`coreL` lists `emitArm64ColdStepperCore` with and without the mid-block part. `Arm64ColdCore` says the emitter writes it.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas

open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMidCases
  Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush from Trjitt.Backend.Arm64ColdStepper

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-! ## Segments -/

/-- What the stepper is given: the pool, the lookup helpers, its exits and the size of the dictionary. -/
structure Par where
  pool : UInt32
  tl : UInt32
  ts : UInt32
  ooc : UInt32
  div : UInt32
  av : UInt32
  mid : Option Arm64ColdMidConfig
  dict : Nat
  fixed : Bool

variable (l : Nat → UInt32) (P : Par)

/-- Spill the guest, set up the stepper's registers. -/
def startL : List L :=
  ws spill ++ [adrTo 1#5 P.pool] ++ ws [addR 1#5 1#5 13#5, movR 2#5 14#5, movR 3#5 15#5, movR 4#5 17#5, movR 15#5 1#5, cmpI 3#5 2#12] ++
    [bc Cond.eq (l 25), .mv 13#5 P.dict.toUInt64] ++ ws [addR 1#5 1#5 13#5]

/-- Read a reference, find its word. -/
def fetchL : List L :=
  [.lab 0] ++ ws [ldr 13#5 1#5 .b2 0#12, addI 1#5 1#5 2#12, movz 14#5 65535#16 0#2, cmpR 13#5 14#5] ++ [bc Cond.ne (l 26)] ++
    ws [ldr 13#5 1#5 .b4 0#12, addI 1#5 1#5 4#12] ++ [.lab 26, adrTo 15#5 P.pool] ++ ws [addLsl 15#5 15#5 13#5 3#6]

/-- The meter and the end mark. -/
def meterL : List L :=
  [.lab 25] ++ ws [ldr 5#5 15#5 .b1 0#12, cmpI 3#5 1#12] ++ [bc Cond.eq (l 2)] ++ ws [cmpI 12#5 0#12] ++ [bc Cond.le (l 10), cnz 5#5 (l 1)] ++
    (if P.mid.isSome then [cz 3#5 (l 9), bTo (l 15)] else [bTo (l 9)]) ++ [.lab 1] ++ ws [subI 12#5 12#5 1#12] ++ [bTo (l 3), .lab 2, cz 5#5 (l 9)] ++ ws [subI 4#5 4#5 1#12]

/-- The word's fields and operands. -/
def decodeL : List L :=
  [.lab 3] ++ ws [ldr 13#5 15#5 .b1 1#12, ubfx 6#5 13#5 0 4, ubfx 7#5 13#5 4 4, ldr 8#5 15#5 .b2 1#12, sxthR 8#5 8#5, ldr 9#5 15#5 .b4 1#12, addLsl 13#5 0#5 6#5 3#6,
    ldr 10#5 13#5 .b8 0#12, ubfx 13#5 5#5 7 1] ++ [cz 13#5 (l 4)] ++ ws [addLsl 13#5 0#5 7#5 3#6, ldr 11#5 13#5 .b8 0#12] ++ [bTo (l 5), .lab 4] ++ ws [sxtwR 11#5 9#5] ++
    [.lab 5] ++ ws [ubfx 14#5 5#5 0 6]

/-- Behind the cases: extend, store back, next word. -/
def nextL : List L :=
  [bTo (l 10), .lab 6] ++ ws [ubfx 13#5 5#5 6 1] ++ [.w (encodeCbz64 13#5 2#19)] ++ ws [sxtwR 10#5 10#5] ++ [.lab 7] ++ ws [addLsl 13#5 0#5 6#5 3#6, str64I 10#5 13#5 0#12] ++
    [.lab 8] ++ ws [addI 2#5 2#5 1#12] ++ [.lab 27] ++ (if P.mid.isSome then ws [cmpI 3#5 2#12] ++ [bc Cond.eq (l 15)] else []) ++ [bTo (l 0)]

/-- The return of a slice's replay. -/
def backL : List L := [.lab 9] ++ ws (popZ 30#5 :: reload) ++ refresh P.fixed ++ [.w (encodeRet 30#5)]

def oocL : List L := [.lab 10] ++ ws ([popZ 30#5, str64I 2#5 0#5 24#12] ++ reload) ++ [bTo P.ooc]

/-- The refund of a slice's replay that traps. -/
def refundL : List L := ws [popZ 30#5, cmpI 3#5 1#12] ++ [.w (encodeBcond Cond.ne 2#19)] ++ ws [addR 12#5 12#5 4#5]

def divL : List L :=
  [.lab 11] ++ ws [movz 14#5 (BitVec.ofNat 16 faultKindDivByZero.toNat) 0#2] ++ [bTo (l 13), .lab 12] ++ ws [movz 14#5 (BitVec.ofNat 16 faultKindDivOverflow.toNat) 0#2] ++
    [.lab 13] ++ refundL ++ ws ([str64I 2#5 0#5 24#12, str32I 14#5 0#5 65#12] ++ reload) ++ [bTo P.div]

def avL : List L :=
  [.lab 14] ++ refundL ++ ws ([str64I 2#5 0#5 24#12, str64I 15#5 0#5 31#12, str32I 9#5 0#5 64#12, str32I 14#5 0#5 65#12] ++ reload) ++ [bTo P.av]

variable (mc : Arm64ColdMidConfig) (e : Nat)

/-- Where a branch goes. -/
def takenL : List L := [.lab 16] ++ ws [addI 2#5 2#5 1#12, addR 2#5 2#5 8#5] ++ [bTo (l 15), .lab 17] ++ ws [addI 2#5 2#5 1#12] ++ [.lab 15]

/-- To slot `x2`: past the program, to its word, or to compiled code. -/
def jumpL : List L :=
  [.al, .al, .mv 13#5 (UInt64.ofNat mc.numSlots)] ++ ws [cmpR 2#5 13#5] ++ [bc Cond.cc (l e)] ++ ws [cmpI 12#5 0#12] ++ [bc Cond.le (l 10)] ++ ws (popZ 30#5 :: reload) ++
    [bTo mc.epOverrun, .lab e] ++ ws [movR 13#5 2#5] ++ [blTo mc.helperResolvePc, cz 14#5 (l (e + 1)), adrTo 15#5 P.pool] ++ ws [addR 15#5 15#5 16#5] ++
    [bTo (l 25), .lab (e + 1)] ++ ws (popZ 30#5 :: reload) ++ refresh P.fixed ++ [.w (encodeBr 13#5)]

/-- Call slot `x17`, return to slot `x16`. -/
def callA : List L := [.lab 18] ++ ws [push' 30#5 16#5 (BitVec.ofInt 7 (-2)), movR 13#5 17#5] ++ [blTo mc.helperResolvePc]
def callB : List L := [.w (encodeBlr 13#5)] ++ ws [popZ 30#5, pop' 30#5 13#5 2#7] ++ [.lab 19]
def callL : List L := callA mc ++ (callPushL mc.ver mc.cfg ++ callB)

/-- To slot `x13`, with the guest in its registers. -/
def dispL : List L :=
  [.al, .al, .mv 14#5 (UInt64.ofNat mc.numSlots)] ++ ws [cmpR 13#5 14#5] ++ [bc Cond.cc (l e)] ++ ws [cmpI 12#5 0#12] ++ [bc Cond.le (l (e + 1))] ++
    [bTo mc.epOverrun, .lab (e + 1)] ++ ws [str64I 13#5 0#5 24#12] ++ [bTo P.ooc, .lab e] ++
    ws [push' 30#5 13#5 (BitVec.ofInt 7 (-2))] ++ [blTo mc.helperResolvePc] ++ ws [popZ 30#5] ++ [.w (encodeBr 13#5)]

def haltsL : List L :=
  [.lab 20] ++ ws ([popZ 30#5, str64I 2#5 0#5 24#12] ++ reload) ++ [bTo mc.epOk, .lab 21] ++ ws [str64I 14#5 0#5 24#12] ++ [bTo mc.epSyscallAbort, .lab 22] ++
    ws ([popZ 30#5, str64I 2#5 0#5 24#12, movz 14#5 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2, str32I 14#5 0#5 65#12] ++ reload) ++ [bTo mc.epInvalidCall, .lab 23] ++
    ws ([popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12] ++ reload) ++ [bTo mc.epCallDepth, .lab 24] ++
    ws ([popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12] ++ reload) ++ [bTo mc.epInvalidCall]

def headL : List L := List.replicate 28 .al ++ (startL l P ++ (fetchL l P ++ (meterL l P ++ decodeL l)))

def tailL : List L := nextL l P ++ (backL P ++ (oocL P ++ (divL l P ++ avL P)))

/-- The stepper's list; `n` is the size of the target table in front of it. -/
def coreL (n : Nat) (P : Par) : List L :=
  headL (lid n) P ++ (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12)) ++ (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12)) ++
    (casesL n 65 (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts) ++
  match P.mid with
  | none => tailL (lid n) P
  | some mc => midL n 81 mc (lid n) ++ (tailL (lid n) P ++ (takenL (lid n) ++ (jumpL (lid n) P mc (81 + midCount mc (lid n)) ++
      (callL mc ++ (dispL (lid n) P mc (81 + midCount mc (lid n) + 2) ++ haltsL mc))))))))

/-! ## Emission with given ids -/

def L.runS (l : Nat → UInt32) (p : Out) : L → Out
  | .w op => (p.1.emitArm64Word op, p.2)
  | .fx op tgt kind => (emitFixupWord p.1 op tgt kind, p.2)
  | .mv rd u => (emitMovImm64ToBuf p.1 rd u, p.2)
  | .lab k => (p.1, p.2.set! (l k).toNat p.1.bytes.size.toUInt32)
  | .al => (p.1, p.2.push 0)

def emitS (l : Nat → UInt32) (is : List L) (p : Out) : Out := is.foldl (L.runS l) p

theorem emitS_lid (n : Nat) (is : List L) (p : Out) : emitS (lid n) is p = emitL n is p := by
  unfold emitS emitL
  congr 1

def pushN (o : Array UInt32) : Nat → Array UInt32
  | 0 => o
  | k + 1 => (pushN o k).push 0

theorem pushN_size (o : Array UInt32) (k : Nat) : (pushN o k).size = o.size + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pushN, Array.size_push, ih]; omega

/-- Two more ids. -/
def with2 (l : Nat → UInt32) (a b : UInt32) : Nat → UInt32 := fun k => if k = 28 then a else if k = 29 then b else l k

/-- Everything behind the memory cases. -/
def tailS (l : Nat → UInt32) (P : Par) (q : Out) : Out :=
  match P.mid with
  | none => emitS l (tailL l P) q
  | some mc =>
    let q1 := emitS l (tailL l P ++ takenL l) (emitArm64ColdMidCases q mc (l 16) (l 17) (l 18) (l 19) (l 20) (l 21) (l 22) (l 23) (l 24))
    let l1 := with2 l q1.2.size.toUInt32 (q1.2.push 0).size.toUInt32
    let q := emitS l1 (jumpL l1 P mc 28 ++ callA mc) q1
    let q2 := emitS l1 callB (emitArm64MidCallPush q.1 mc.ver mc.cfg, q.2)
    let l2 := with2 l q2.2.size.toUInt32 (q2.2.push 0).size.toUInt32
    emitS l2 (dispL l2 P mc 28 ++ haltsL mc) q2

def coreS (l : Nat → UInt32) (P : Par) (p : Out) : Out :=
  tailS l P (emitArm64ColdMemAndEndianCases (emitArm64ColdAlu32Cases (emitArm64ColdAlu64Cases (emitS l (headL l P) p) (l 7) (l 11) (l 12)) (l 6) (l 11) (l 12))
    (l 27) (l 7) (l 8) (l 14) P.tl P.ts)

theorem callPush_plain (ver : Version) (cfg : AgaveConfig) : plain (callPushL ver cfg) = true := by
  unfold callPushL
  dsimp only
  generalize (if ver.manualStackFrameBump then 0 else if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) = bump
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem callPush_code (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) : emitArm64MidCallPush b ver cfg = codeOf (callPushL ver cfg) b := by
  unfold emitArm64MidCallPush callPushL
  dsimp only
  generalize (if ver.manualStackFrameBump then 0 else if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) = bump
  split
  · rfl
  split
  · rfl
  split <;> rfl

#trjitt_verify_axioms callPush_code

end Trjitt.Backend.Arm64Cold
