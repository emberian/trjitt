import Trjitt.Backend.Arm64ColdList

/-!
# The words that end a block, listed

Branches, calls, syscalls and `exit` have cases of their own in the cold stepper, for a guest that an indirect call left in the
middle of a block. `mid_eq` lists them.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas

open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdCase Trjitt.Backend.Arm64ColdStepper.emitArm64ReloadGuestRegs
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64RefreshFrameTop
  Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush Trjitt.Backend.Arm64ColdStepper.emitArm64ColdJccDispatch
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMidCases from Trjitt.Backend.Arm64ColdStepper

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-! ### The words that end a block -/

/-- A conditional branch: `x13` is the condition's code. -/
def jccArms (is32 : Bool) (n : Nat) (taken past : UInt32) : Nat → List (UInt8 × BitVec 4) → List L
  | _, [] => []
  | c, (code, cc) :: r =>
    [.al, .w (cmpI 13#5 (BitVec.ofNat 12 code.toNat)).op, bc Cond.ne (lid n c), .w (if is32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5),
     bc cc taken, bTo past, .lab c] ++ jccArms is32 n taken past (c + 1) r

def jccConds : List (UInt8 × BitVec 4) :=
  [(0, Cond.eq), (1, Cond.hi), (2, Cond.cs), (4, Cond.ne), (5, Cond.gt), (6, Cond.ge), (7, Cond.cc), (8, Cond.ls), (9, Cond.lt), (10, Cond.le)]

def jccHead : List I := [ubfx 14#5 5#5 7 1, cmpI 14#5 0#12, csel 13#5 9#5 7#5 Cond.ne]

/-- The body of a conditional branch; `c` numbers its first label. -/
def jccL (is32 : Bool) (n : Nat) (taken past : UInt32) (c : Nat) : List L :=
  ws jccHead ++ ([.al, .w (cmpI 13#5 3#12).op, bc Cond.ne (lid n c), .w (if is32 then encodeTstReg32 10#5 11#5 else encodeTstReg64 10#5 11#5),
    bc Cond.ne taken, bTo past, .lab c] ++ (jccArms is32 n taken past (c + 1) jccConds ++ [bTo past]))

theorem arms_eq (is32 : Bool) (n : Nat) (taken past : UInt32) (l : List (UInt8 × BitVec 4)) : ∀ {c : Nat} {q : Out}, q.2.size = n + c →
    l.foldl (fun (q : Out) (x : UInt8 × BitVec 4) =>
      let b5 := emitBToTarget (emitBcondToTarget ((emitBcondToTarget (q.1.emitArm64Word (cmpI 13#5 (BitVec.ofNat 12 x.1.toNat)).op) Cond.ne q.2.size.toUInt32 true).emitArm64Word
        (if is32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5)) x.2 taken true) past
      (b5, (q.2.push 0).set! q.2.size.toUInt32.toNat b5.bytes.size.toUInt32)) q = emitL n (jccArms is32 n taken past c l) q ∧
    (emitL n (jccArms is32 n taken past c l) q).2.size = n + (c + l.length) := by
  induction l with
  | nil => intro c q h; exact ⟨rfl, h⟩
  | cons x l ih =>
    intro c q h
    obtain ⟨code, cc⟩ := x
    obtain ⟨b, o⟩ := q
    dsimp only at h
    rw [List.foldl_cons]
    dsimp only
    rw [jccArms, emitL_append, h]
    have e : emitL n [.al, .w (cmpI 13#5 (BitVec.ofNat 12 code.toNat)).op, bc Cond.ne (lid n c), .w (if is32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5),
        bc cc taken, bTo past, .lab c] (b, o) = ((emitBToTarget (emitBcondToTarget ((emitBcondToTarget (b.emitArm64Word (cmpI 13#5 (BitVec.ofNat 12 code.toNat)).op) Cond.ne (lid n c) true).emitArm64Word
        (if is32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5)) cc taken true) past), (o.push 0).set! (lid n c).toNat
        (emitBToTarget (emitBcondToTarget ((emitBcondToTarget (b.emitArm64Word (cmpI 13#5 (BitVec.ofNat 12 code.toNat)).op) Cond.ne (lid n c) true).emitArm64Word
        (if is32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5)) cc taken true) past).bytes.size.toUInt32) := rfl
    rw [e]
    obtain ⟨e1, e2⟩ := ih (c := c + 1) (q := (_, (o.push 0).set! (lid n c).toNat
        (emitBToTarget (emitBcondToTarget ((emitBcondToTarget (b.emitArm64Word (cmpI 13#5 (BitVec.ofNat 12 code.toNat)).op) Cond.ne (lid n c) true).emitArm64Word
        (if is32 then encodeCmpReg32 10#5 11#5 else encodeCmpReg64 10#5 11#5)) cc taken true) past).bytes.size.toUInt32)) (by dsimp only; rw [set!_size, Array.size_push, h]; omega)
    exact ⟨e1, by rw [e2, List.length_cons]; omega⟩

theorem jcc_eq (is32 : Bool) {n c : Nat} (taken past : UInt32) {q : Out} (h : q.2.size = n + c) :
    emitArm64ColdJccDispatch q is32 taken past = emitL n (jccL is32 n taken past c) q ∧ (emitL n (jccL is32 n taken past c) q).2.size = n + (c + 11) := by
  obtain ⟨b, o⟩ := q
  dsimp only at h
  unfold jccL
  rw [emitL_append, emitL_append, emitL_append]
  have e0 : emitL n (ws jccHead) (b, o) = (codeOf (ws jccHead) b, o) := codeOf_eq rfl n b o
  rw [e0]
  generalize hq : emitL n [.al, .w (cmpI 13#5 3#12).op, bc Cond.ne (lid n c), .w (if is32 then encodeTstReg32 10#5 11#5 else encodeTstReg64 10#5 11#5),
    bc Cond.ne taken, bTo past, .lab c] (codeOf (ws jccHead) b, o) = q1
  have hs : q1.2.size = n + (c + 1) := by
    rw [← hq, emitL_offs_size]; show o.size + 1 = _; omega
  obtain ⟨e1, e2⟩ := arms_eq is32 n taken past jccConds hs
  refine ⟨?_, by rw [show ∀ q : Out, (emitL n [bTo past] q).2 = q.2 from fun q => rfl, e2]; rfl⟩
  rw [← e1, ← hq]
  unfold emitArm64ColdJccDispatch
  dsimp only
  rw [h]
  cases is32 <;> rfl

/-- Push the return address and what the callee saves, bump depth, frame pointer and pinned frame. -/
def callPushL (ver : Version) (cfg : AgaveConfig) : List L :=
  let bump := if ver.manualStackFrameBump then 0 else if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize
  [.w (encodeStp64Pre 7#5 8#5 31#5 (BitVec.ofInt 7 (-8))), .w (encodeStp64Signed 9#5 10#5 31#5 2#7), .w (encodeStp64Signed 11#5 20#5 31#5 4#7),
   .w (encodeStp64Signed 30#5 31#5 31#5 6#7), .w (encodeAddImm64 19#5 19#5 1#12)] ++
  (if bump == 0 then []
  else if bump < 4096 then ws [addI 11#5 11#5 (BitVec.ofNat 12 bump), addI 20#5 20#5 (BitVec.ofNat 12 bump)]
  else if bump % 4096 == 0 && bump / 4096 < 4096 then
    [.w (encodeAddImm64 11#5 11#5 (BitVec.ofNat 12 (bump / 4096)) 1#1), .w (encodeAddImm64 20#5 20#5 (BitVec.ofNat 12 (bump / 4096)) 1#1)]
  else .mv 14#5 (UInt64.ofNat bump) :: ws [addR 11#5 11#5 14#5, addR 20#5 20#5 14#5])

/-- The call-depth check. -/
def depthL (cfg : AgaveConfig) (trap : UInt32) : List L :=
  let maxDepth := if cfg.maxCallDepth == 0 then 0 else cfg.maxCallDepth - 1
  (if maxDepth < 4096 then ws [cmpI 19#5 (BitVec.ofNat 12 maxDepth)] else .mv 13#5 (UInt64.ofNat maxDepth) :: ws [cmpR 19#5 13#5]) ++ [bc Cond.cs trap]

def callImmL (mc : Arm64ColdMidConfig) (empty depth : UInt32) : List L :=
  .mv 13#5 (UInt64.ofNat mc.numSlots) :: (ws [cmpR 9#5 13#5] ++ ([bc Cond.cs empty] ++ (depthL mc.cfg depth ++ (ws ([addI 16#5 2#5 1#12, movR 17#5 9#5, popZ 30#5] ++ reload) ++
    refresh (fixedFrame4K mc.ver mc.cfg)))))

def callSysL (helper abort : UInt32) : List L :=
  ws ([popZ 30#5, push' 30#5 2#5 (BitVec.ofInt 7 (-2)), movR 13#5 9#5] ++ reload) ++ ([blTo helper] ++ (ws [pop' 30#5 14#5 2#7] ++ ([cnz 13#5 abort] ++ ws [addI 13#5 14#5 1#12])))

def callRegL (mc : Arm64ColdMidConfig) (depth inv : UInt32) : List L :=
  depthL mc.cfg depth ++ (.mv 13#5 mc.cfg.textVaddr :: ([.w (encodeSubsReg64 13#5 10#5 13#5), bc Cond.cc inv] ++ (ws [lsrI 13#5 13#5 3#6] ++
    (.mv 14#5 (UInt64.ofNat mc.numSlots) :: (ws [cmpR 13#5 14#5] ++ ([bc Cond.cs inv] ++ (ws ([addI 16#5 2#5 1#12, movR 17#5 13#5, popZ 30#5] ++ reload) ++
    refresh (fixedFrame4K mc.ver mc.cfg))))))))

/-- `exit`: the top level's own, or the return helper. -/
def exitL (n c : Nat) (top ret : UInt32) : List L :=
  [.al, .w (cmpI 14#5 (BitVec.ofNat 12 coldOpcExit.toNat)).op, bc Cond.ne (lid n c), cz 19#5 top] ++ (ws (popZ 30#5 :: reload) ++ [bTo ret, .lab c])

def jccCaseL (n c : Nat) (tag : UInt8) (is32 : Bool) (taken past : UInt32) : List L :=
  [.al, .w (cmpI 14#5 (BitVec.ofNat 12 tag.toNat)).op, bc Cond.ne (lid n c)] ++ (jccL is32 n taken past (c + 1) ++ [.lab c])

/-- The words that end a block, from label `c` on. -/
def midA (empty taken : UInt32) : List Case := [⟨coldOpcEmpty, [], empty⟩, ⟨coldOpcJa, [], taken⟩]
def midB (mc : Arm64ColdMidConfig) (l : Nat → UInt32) : List Case :=
  [⟨coldOpcCallImm, callImmL mc (l 22) (l 23), l 18⟩] ++ ((if mc.hasSyscalls then [⟨coldOpcCallSys, callSysL mc.helperSyscall (l 21), l 19⟩] else []) ++
    [⟨coldOpcCallReg, callRegL mc (l 23) (l 24), l 18⟩])

def midL (n c : Nat) (mc : Arm64ColdMidConfig) (l : Nat → UInt32) : List L :=
  casesL n c (midA (l 22) (l 16)) ++ (jccCaseL n (c + 2) coldOpcJcc64 false (l 16) (l 17) ++ (jccCaseL n (c + 14) coldOpcJcc32 true (l 16) (l 17) ++
    (casesL n (c + 26) (midB mc l) ++ exitL n (c + 26 + (midB mc l).length) (l 20) mc.helperCalleeRet)))

theorem jccCase_eq (is32 : Bool) (tag : UInt8) {n c : Nat} (taken past : UInt32) {q : Out} (h : q.2.size = n + c) :
    (let r := emitArm64ColdJccDispatch (emitBcondToTarget (q.1.emitArm64Word (cmpI 14#5 (BitVec.ofNat 12 tag.toNat)).op) Cond.ne q.2.size.toUInt32 true, q.2.push 0) is32 taken past
     (r.1, r.2.set! q.2.size.toUInt32.toNat r.1.bytes.size.toUInt32)) = emitL n (jccCaseL n c tag is32 taken past) q ∧
    (emitL n (jccCaseL n c tag is32 taken past) q).2.size = n + (c + 12) := by
  obtain ⟨b, o⟩ := q
  dsimp only at h ⊢
  unfold jccCaseL
  rw [emitL_append, emitL_append, h]
  have e : emitL n [.al, .w (cmpI 14#5 (BitVec.ofNat 12 tag.toNat)).op, bc Cond.ne (lid n c)] (b, o) =
    (emitBcondToTarget (b.emitArm64Word (cmpI 14#5 (BitVec.ofNat 12 tag.toNat)).op) Cond.ne (lid n c) true, o.push 0) := rfl
  rw [e]
  obtain ⟨e1, e2⟩ := jcc_eq is32 taken past (n := n) (c := c + 1) (q := (emitBcondToTarget (b.emitArm64Word (cmpI 14#5 (BitVec.ofNat 12 tag.toNat)).op) Cond.ne (lid n c) true, o.push 0))
    (by dsimp only; rw [Array.size_push, h]; omega)
  rw [e1]
  generalize emitL n (jccL is32 n taken past (c + 1)) _ = r at e2 ⊢
  refine ⟨rfl, ?_⟩
  show (Array.set! _ _ _).size = _
  rw [set!_size, e2]

/-! ### All of them -/

def jccS (is32 : Bool) (tag : UInt8) (taken past : UInt32) (q : Out) : Out :=
  let r := emitArm64ColdJccDispatch (emitBcondToTarget (q.1.emitArm64Word (cmpI 14#5 (BitVec.ofNat 12 tag.toNat)).op) Cond.ne q.2.size.toUInt32 true, q.2.push 0) is32 taken past
  (r.1, r.2.set! q.2.size.toUInt32.toNat r.1.bytes.size.toUInt32)

def exitS (top ret : UInt32) (q : Out) : Out :=
  let b := emitCbzToTarget (emitBcondToTarget (q.1.emitArm64Word (cmpI 14#5 (BitVec.ofNat 12 coldOpcExit.toNat)).op) Cond.ne q.2.size.toUInt32 true) 19#5 top true
  let b := emitBToTarget (emitArm64ReloadGuestRegs (b.emitArm64Word (popZ 30#5).op)) ret
  (b, (q.2.push 0).set! q.2.size.toUInt32.toNat b.bytes.size.toUInt32)

theorem exit_eq {n c : Nat} (top ret : UInt32) {q : Out} (h : q.2.size = n + c) :
    exitS top ret q = emitL n (exitL n c top ret) q ∧ (emitL n (exitL n c top ret) q).2.size = n + (c + 1) := by
  obtain ⟨b, o⟩ := q
  dsimp only at h
  refine ⟨?_, by rw [emitL_offs_size]; show o.size + 1 = _; omega⟩
  unfold exitS
  dsimp only
  rw [h]
  rfl

def depthS (cfg : AgaveConfig) (trap : UInt32) (b : CodeBuf) : CodeBuf :=
  let maxDepth := if cfg.maxCallDepth == 0 then 0 else cfg.maxCallDepth - 1
  let b1 := if maxDepth < 4096 then b.emitArm64Word (cmpI 19#5 (BitVec.ofNat 12 maxDepth)).op
    else (emitMovImm64ToBuf b xTmp1 (UInt64.ofNat maxDepth)).emitArm64Word (encodeCmpReg64 xCallDepth xTmp1)
  emitBcondToTarget b1 Cond.cs trap true

theorem codeOf_append {l l' : List L} (h : plain l = true) (h' : plain l' = true) (b : CodeBuf) : codeOf (l ++ l') b = codeOf l' (codeOf l b) := by
  show (emitL 0 (l ++ l') (b, #[])).1 = _
  rw [emitL_append, codeOf_eq h 0 b #[]]
  rfl

theorem plain_append {l l' : List L} (h : plain l = true) (h' : plain l' = true) : plain (l ++ l') = true := by
  induction l with
  | nil => exact h'
  | cons x l ih => cases x <;> simp only [plain, Bool.false_eq_true, List.cons_append] at h ⊢ <;> exact ih h

theorem depth_plain (cfg : AgaveConfig) (t : UInt32) : plain (depthL cfg t) = true := by
  unfold depthL; dsimp only; split <;> split <;> rfl

theorem depth_code (cfg : AgaveConfig) (t : UInt32) (b : CodeBuf) : depthS cfg t b = codeOf (depthL cfg t) b := by
  unfold depthS depthL; dsimp only; split <;> split <;> rfl

theorem refresh_plain (f : Bool) : plain (refresh f) = true := by cases f <;> rfl
theorem refresh_code (f : Bool) (b : CodeBuf) : emitArm64RefreshFrameTop f b = codeOf (refresh f) b := by cases f <;> rfl

theorem callImm_plain (mc : Arm64ColdMidConfig) (e d : UInt32) : plain (callImmL mc e d) = true :=
  plain_append (l := [_, _, _]) rfl (plain_append (depth_plain _ _) (plain_append rfl (refresh_plain _)))

theorem callReg_plain (mc : Arm64ColdMidConfig) (d i : UInt32) : plain (callRegL mc d i) = true :=
  plain_append (depth_plain _ _) (plain_append (l := _ :: _ :: _ :: _ :: _ :: _ :: _ :: (ws ([addI 16#5 2#5 1#12, movR 17#5 13#5, popZ 30#5] ++ reload))) rfl (refresh_plain _))

theorem callImm_code (mc : Arm64ColdMidConfig) (e d : UInt32) (b : CodeBuf) :
    emitArm64RefreshFrameTop (fixedFrame4K mc.ver mc.cfg) (codeOf (ws ([addI 16#5 2#5 1#12, movR 17#5 9#5, popZ 30#5] ++ reload))
      (depthS mc.cfg d (codeOf [.mv 13#5 (UInt64.ofNat mc.numSlots), .w (cmpR 9#5 13#5).op, bc Cond.cs e] b))) = codeOf (callImmL mc e d) b := by
  rw [show callImmL mc e d = [.mv 13#5 (UInt64.ofNat mc.numSlots), .w (cmpR 9#5 13#5).op, bc Cond.cs e] ++ (depthL mc.cfg d ++
    (ws ([addI 16#5 2#5 1#12, movR 17#5 9#5, popZ 30#5] ++ reload) ++ refresh (fixedFrame4K mc.ver mc.cfg))) from rfl,
    codeOf_append rfl (plain_append (depth_plain _ _) (plain_append rfl (refresh_plain _))), codeOf_append (depth_plain _ _) (plain_append rfl (refresh_plain _)),
    codeOf_append rfl (refresh_plain _), refresh_code, depth_code]

theorem callReg_code (mc : Arm64ColdMidConfig) (d i : UInt32) (b : CodeBuf) :
    emitArm64RefreshFrameTop (fixedFrame4K mc.ver mc.cfg) (codeOf ([.mv 13#5 mc.cfg.textVaddr, .w (encodeSubsReg64 13#5 10#5 13#5), bc Cond.cc i, .w (lsrI 13#5 13#5 3#6).op,
      .mv 14#5 (UInt64.ofNat mc.numSlots), .w (cmpR 13#5 14#5).op, bc Cond.cs i] ++ ws ([addI 16#5 2#5 1#12, movR 17#5 13#5, popZ 30#5] ++ reload))
      (depthS mc.cfg d b)) = codeOf (callRegL mc d i) b := by
  rw [show callRegL mc d i = depthL mc.cfg d ++ (([.mv 13#5 mc.cfg.textVaddr, .w (encodeSubsReg64 13#5 10#5 13#5), bc Cond.cc i, .w (lsrI 13#5 13#5 3#6).op,
      .mv 14#5 (UInt64.ofNat mc.numSlots), .w (cmpR 13#5 14#5).op, bc Cond.cs i] ++ ws ([addI 16#5 2#5 1#12, movR 17#5 13#5, popZ 30#5] ++ reload)) ++ refresh (fixedFrame4K mc.ver mc.cfg)) from rfl,
    codeOf_append (depth_plain _ _) (plain_append rfl (refresh_plain _)), codeOf_append rfl (refresh_plain _), refresh_code, depth_code]

#trjitt_verify_axioms jccCase_eq
#trjitt_verify_axioms exit_eq
#trjitt_verify_axioms callImm_code
#trjitt_verify_axioms callReg_code

end Trjitt.Backend.Arm64Cold
