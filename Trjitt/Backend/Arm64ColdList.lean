import Trjitt.Backend.Arm64ColdSym
import Trjitt.Backend.Arm64PureOoc

/-!
# The shared cold stepper as a list

`coreL` lists `emitArm64ColdStepperCore`; `core_eq` says the emitter writes it. Own labels 0 to 27 are the stepper's
fixed ones, in the order it allocates them; every dispatch case owns the next one.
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

/-! ## Items -/

abbrev bTo (t : UInt32) : L := .fx (encodeB 0#26) t fixupB26
abbrev blTo (t : UInt32) : L := .fx (encodeBl 0#26) t fixupBl26
abbrev bc (c : BitVec 4) (t : UInt32) : L := .fx (encodeBcond c 0#19) t fixupBcond19
abbrev cz (r : BitVec 5) (t : UInt32) : L := .fx (encodeCbz64 r 0#19) t fixupCbz64
abbrev cnz (r : BitVec 5) (t : UInt32) : L := .fx (encodeCbnz64 r 0#19) t fixupCbnz64
abbrev adrTo (r : BitVec 5) (t : UInt32) : L := .fx (Arm64Emit.encodeAdr r 0#21) t fixupAdr21

/-! ## Straight parts -/

def spill : List I := [stp 1#5 0#5 2#5 0#7, stp 3#5 0#5 4#5 2#7, stp 5#5 0#5 6#5 4#7, stp 7#5 0#5 8#5 6#7, stp 9#5 0#5 10#5 8#7, str64I 11#5 0#5 10#12, pushZ 30#5]
def reload : List I := [ldp 1#5 0#5 2#5 0#7, ldp 3#5 0#5 4#5 2#7, ldp 5#5 0#5 6#5 4#7, ldp 7#5 0#5 8#5 6#7, ldp 9#5 0#5 10#5 8#7, ldr 11#5 0#5 .b8 10#12]

/-- `SUB xFrameTop, xFrameTop, #4096` -/
def bias (fixed : Bool) : List L := if fixed then [.w (encodeSubImm64 xFrameTop xFrameTop 1#12 1#1)] else []

def topI : List I := [ldr 14#5 0#5 .b8 15#12, movz 15#5 2#16 2#2, subR 15#5 11#5 15#5, addR 20#5 14#5 15#5]
def refresh (fixed : Bool) : List L := ws topI ++ bias fixed

/-! ## Cases -/

/-- A dispatch case: compare the tag, skip or run the body, go to `done`. `c` numbers its label. -/
def caseL (n c : Nat) (tag : UInt8) (body : List L) (done : UInt32) : List L :=
  [.al, .w (cmpI 14#5 (BitVec.ofNat 12 tag.toNat)).op, bc Cond.ne (lid n c)] ++ (body ++ [bTo done, .lab c])

structure Case where
  tag  : UInt8
  body : List L
  done : UInt32

def casesL (n : Nat) : Nat → List Case → List L
  | _, [] => []
  | c, x :: r => caseL n c x.tag x.body x.done ++ casesL n (c + 1) r

/-- Code only: no label, no allocation. -/
def plain : List L → Bool
  | [] => true
  | .lab _ :: _ | .al :: _ => false
  | _ :: r => plain r

theorem plain_ops {l : List L} (h : plain l = true) : ops l = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp only [plain, Bool.false_eq_true] at h <;> exact ih h

theorem plain_offs {n : Nat} {l : List L} (h : plain l = true) : ∀ p : Out, (emitL n l p).2 = p.2 := by
  induction l with
  | nil => intro p; rfl
  | cons x l ih => intro p; cases x <;> simp only [plain, Bool.false_eq_true] at h <;> exact ih h _

theorem allocs_ops (l : List L) : allocs l = ((ops l).filter Option.isNone).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [allocs, ops, ih]

/-- What plain code does to a buffer. -/
def codeOf (l : List L) (b : CodeBuf) : CodeBuf := (emitL 0 l (b, #[])).1

theorem codeOf_eq {l : List L} (h : plain l = true) (n : Nat) : ∀ (b : CodeBuf) (o : Array UInt32), emitL n l (b, o) = (codeOf l b, o) := by
  induction l with
  | nil => intro b o; rfl
  | cons x l ih =>
    intro b o
    cases x with
    | w op => exact ih h (b.emitArm64Word op) o
    | fx op t k => exact ih h (emitFixupWord b op t k) o
    | mv rd u => exact ih h (emitMovImm64ToBuf b rd u) o
    | _ => simp only [plain, Bool.false_eq_true] at h

theorem case_eq {n c : Nat} {q : Out} (hs : q.2.size = n + c) (x : Case) (hp : plain x.body = true) :
    emitArm64ColdCase q x.tag (codeOf x.body) x.done = emitL n (caseL n c x.tag x.body x.done) q := by
  obtain ⟨b, o⟩ := q
  dsimp only at hs
  unfold emitArm64ColdCase caseL
  dsimp only
  rw [emitL_append, emitL_append, hs]
  rw [show emitL n [.al, .w (cmpI 14#5 (BitVec.ofNat 12 x.tag.toNat)).op, bc Cond.ne (lid n c)] (b, o) =
    (emitFixupWord (b.emitArm64Word (cmpI 14#5 (BitVec.ofNat 12 x.tag.toNat)).op) (encodeBcond Cond.ne 0#19) (lid n c) fixupBcond19, o.push 0) from rfl, codeOf_eq hp]
  rfl

theorem case_size {n c : Nat} {q : Out} (hs : q.2.size = n + c) (x : Case) (hp : plain x.body = true) :
    (emitL n (caseL n c x.tag x.body x.done) q).2.size = n + (c + 1) := by
  rw [emitL_offs_size, hs, allocs_ops]
  unfold caseL
  rw [ops_append, ops_append, plain_ops hp]
  rfl

/-- Cases emitted one behind the other. -/
def runCases (q : Out) (l : List Case) : Out := l.foldl (fun q x => emitArm64ColdCase q x.tag (codeOf x.body) x.done) q

theorem cases_eq {n : Nat} (l : List Case) : ∀ {c : Nat} {q : Out}, q.2.size = n + c → (∀ x ∈ l, plain x.body = true) →
    runCases q l = emitL n (casesL n c l) q ∧ (runCases q l).2.size = n + (c + l.length) := by
  induction l with
  | nil => intro c q h _; exact ⟨rfl, h⟩
  | cons x l ih =>
    intro c q h hp
    have hx := hp x List.mem_cons_self
    obtain ⟨e1, e2⟩ := ih (c := c + 1) (q := emitL n (caseL n c x.tag x.body x.done) q) (case_size h x hx) fun y hy => hp y (List.mem_cons_of_mem _ hy)
    unfold runCases at e1 e2 ⊢
    rw [List.foldl_cons, case_eq h x hx]
    exact ⟨by rw [e1, casesL, emitL_append], by rw [e2, List.length_cons]; omega⟩

/-! ### The arithmetic groups -/

def sdiv64L (z v : UInt32) : List L :=
  [cz 11#5 z] ++ ws [cmn 11#5] ++ [.w (encodeBcond Cond.ne 4#19)] ++ ws [movz 13#5 0x8000#16 3#2, cmpR 10#5 13#5] ++ [bc Cond.eq v]

def sdiv32L (z v : UInt32) : List L :=
  ws [movW 13#5 11#5] ++ [cz 13#5 z] ++ ws [cmnW 11#5] ++ [.w (encodeBcond Cond.ne 4#19)] ++ ws [movzW 13#5, cmpW 10#5 13#5] ++ [bc Cond.eq v]

def alu64 (st z v : UInt32) : List Case :=
  [⟨coldOpcAdd64, ws [addR 10#5 10#5 11#5], st⟩, ⟨coldOpcSub64, ws [subR 10#5 10#5 11#5], st⟩, ⟨coldOpcSub64Rev, ws [subR 10#5 11#5 10#5], st⟩,
   ⟨coldOpcMul64, ws [mulR 10#5 10#5 11#5], st⟩, ⟨coldOpcDiv64, cz 11#5 z :: ws [udivR 10#5 10#5 11#5], st⟩,
   ⟨coldOpcDiv64Zext, cz 9#5 z :: ws [udivR 10#5 10#5 9#5], st⟩, ⟨coldOpcOr64, ws [orrR 10#5 10#5 11#5], st⟩, ⟨coldOpcAnd64, ws [andR 10#5 10#5 11#5], st⟩,
   ⟨coldOpcLsh64, ws [lslR 10#5 10#5 11#5], st⟩, ⟨coldOpcRsh64, ws [lsrR 10#5 10#5 11#5], st⟩, ⟨coldOpcNeg64, ws [negR 10#5 10#5], st⟩,
   ⟨coldOpcMod64, cz 11#5 z :: ws [udivR 13#5 10#5 11#5, msubR 10#5 13#5 11#5 10#5], st⟩,
   ⟨coldOpcMod64Zext, cz 9#5 z :: ws [udivR 13#5 10#5 9#5, msubR 10#5 13#5 9#5 10#5], st⟩, ⟨coldOpcXor64, ws [eorR 10#5 10#5 11#5], st⟩,
   ⟨coldOpcMov64, ws [movR 10#5 11#5], st⟩, ⟨coldOpcArsh64, ws [asrR 10#5 10#5 11#5], st⟩, ⟨coldOpcSdiv64, sdiv64L z v ++ ws [sdivR 10#5 10#5 11#5], st⟩,
   ⟨coldOpcSmod64, sdiv64L z v ++ ws [sdivR 13#5 10#5 11#5, msubR 10#5 13#5 11#5 10#5], st⟩,
   ⟨coldOpcHor64, ws [lslI 13#5 9#5 32, orrR 10#5 10#5 13#5], st⟩,
   ⟨coldOpcUhmul64, ws [ubfx 13#5 5#5 7 1, cmpI 13#5 0#12, csel 11#5 9#5 11#5 Cond.eq, umulhR 10#5 10#5 11#5], st⟩,
   ⟨coldOpcShmul64, ws [smulhR 10#5 10#5 11#5], st⟩]

def alu32 (st z v : UInt32) : List Case :=
  [⟨coldOpcAdd32, ws [addW 10#5 10#5 11#5], st⟩, ⟨coldOpcSub32, ws [subW 10#5 10#5 11#5], st⟩, ⟨coldOpcSub32Rev, ws [subW 10#5 11#5 10#5], st⟩,
   ⟨coldOpcMul32, ws [mulW 10#5 10#5 11#5], st⟩, ⟨coldOpcDiv32, ws [movW 13#5 11#5] ++ (cz 13#5 z :: ws [udivW 10#5 10#5 11#5]), st⟩,
   ⟨coldOpcOr32, ws [orrW 10#5 10#5 11#5], st⟩, ⟨coldOpcAnd32, ws [andW 10#5 10#5 11#5], st⟩,
   ⟨coldOpcLsh32, ws [lslW 10#5 10#5 11#5], st⟩, ⟨coldOpcRsh32, ws [lsrW 10#5 10#5 11#5], st⟩, ⟨coldOpcNeg32, ws [negW 10#5 10#5], st⟩,
   ⟨coldOpcMod32, ws [movW 13#5 11#5] ++ (cz 13#5 z :: ws [udivW 13#5 10#5 11#5, msubW 10#5 13#5 11#5 10#5]), st⟩, ⟨coldOpcXor32, ws [eorW 10#5 10#5 11#5], st⟩,
   ⟨coldOpcMov32, ws [movW 10#5 11#5], st⟩, ⟨coldOpcArsh32, ws [asrW 10#5 10#5 11#5], st⟩, ⟨coldOpcSdiv32, sdiv32L z v ++ ws [sdivW 10#5 10#5 11#5], st⟩,
   ⟨coldOpcSmod32, sdiv32L z v ++ ws [sdivW 13#5 10#5 11#5, msubW 10#5 13#5 11#5 10#5], st⟩]

/-! ### Memory and byte order -/

/-- The address, the widths and the call of a lookup helper. -/
def ldL (w : MemWidth) (av tl : UInt32) : List L :=
  ws [addLsl 13#5 0#5 7#5 3#6, ldr 13#5 13#5 .b8 0#12, addR 13#5 13#5 8#5, movz 14#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2, movz 9#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2] ++
    [blTo tl, cz 13#5 av, .w (encodeLoadWidth w 10#5 13#5 0#12)]

def stL (w : MemWidth) (av tl : UInt32) : List L :=
  ws [addR 13#5 10#5 8#5, movz 14#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2, movz 9#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2] ++
    [blTo tl, cz 13#5 av, .w (encodeStoreWidth w 11#5 13#5 0#12)]

def lddwI : List I := [ldr 10#5 15#5 .b8 1#12, addLsl 13#5 0#5 6#5 3#6, str64I 10#5 13#5 0#12, addI 2#5 2#5 2#12]

def memL (nx st nx1 av tl ts : UInt32) : List Case :=
  [⟨coldOpcNop, [], nx1⟩, ⟨coldOpcLddw, ws lddwI, nx⟩, ⟨coldOpcLe16, ws [uxthR 10#5 10#5], st⟩, ⟨coldOpcLe32, ws [movW 10#5 10#5], st⟩, ⟨coldOpcLe64, [], nx1⟩,
   ⟨coldOpcBe16, ws [rev16 10#5 10#5, uxthR 10#5 10#5], st⟩, ⟨coldOpcBe32, ws [rev32 10#5 10#5], st⟩, ⟨coldOpcBe64, ws [rev64 10#5 10#5], st⟩,
   ⟨coldOpcLdx1, ldL .b1 av tl, st⟩, ⟨coldOpcLdx2, ldL .b2 av tl, st⟩, ⟨coldOpcLdx4, ldL .b4 av tl, st⟩, ⟨coldOpcLdx8, ldL .b8 av tl, st⟩,
   ⟨coldOpcSt1, stL .b1 av ts, nx1⟩, ⟨coldOpcSt2, stL .b2 av ts, nx1⟩, ⟨coldOpcSt4, stL .b4 av ts, nx1⟩, ⟨coldOpcSt8, stL .b8 av ts, nx1⟩]

theorem alu64_run (p : Out) (st z v : UInt32) : emitArm64ColdAlu64Cases p st z v = runCases p (alu64 st z v) := rfl
theorem alu32_run (p : Out) (st z v : UInt32) : emitArm64ColdAlu32Cases p st z v = runCases p (alu32 st z v) := rfl
theorem mem_run (p : Out) (nx st nx1 av tl ts : UInt32) : emitArm64ColdMemAndEndianCases p nx st nx1 av tl ts = runCases p (memL nx st nx1 av tl ts) := rfl

theorem alu64_plain (st z v : UInt32) : ∀ x ∈ alu64 st z v, plain x.body = true := List.all_eq_true.mp (show (alu64 st z v).all (fun x => plain x.body) = true from rfl)
theorem alu32_plain (st z v : UInt32) : ∀ x ∈ alu32 st z v, plain x.body = true := List.all_eq_true.mp (show (alu32 st z v).all (fun x => plain x.body) = true from rfl)
theorem mem_plain (nx st nx1 av tl ts : UInt32) : ∀ x ∈ memL nx st nx1 av tl ts, plain x.body = true := List.all_eq_true.mp (show (memL nx st nx1 av tl ts).all (fun x => plain x.body) = true from rfl)

#trjitt_verify_axioms cases_eq
#trjitt_verify_axioms alu64_run
#trjitt_verify_axioms alu32_run
#trjitt_verify_axioms mem_run

end Trjitt.Backend.Arm64Cold
