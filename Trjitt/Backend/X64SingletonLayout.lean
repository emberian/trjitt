import Trjitt.Backend.X64SingletonRun

/-!
# Where the instructions of the lone-access stub stand

`emitSingleton_cb`: what `emitSingleton` appends. `loneCode_final`: in the relaxed image every
instruction of the stub is where `LoneCode` says, and the fault path is a run of items.
-/

namespace Trjitt.Backend.X64SingletonLayout
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64RunKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.CodeSep Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64WinProbeLayout
open Trjitt.Backend.X64StoreFault (LoneCode askHead askTail lowItems askItems doneItems askItems_end tryItems tryEnd tryItems_len tryItems_no_rel)

instance em_movqXmm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitMovqXmmFromGpr b1 6 r) (xs ++ [.ins (movqXmmFromGprBytes 6 r)]) :=
  ⟨h.out.ins (emitMovqXmmFromGpr_bytes b1 6 r (by decide)) rfl⟩

instance em_movqGpr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitMovqGprFromXmm b1 r 6) (xs ++ [.ins (movqGprFromXmmBytes r 6)]) :=
  ⟨h.out.ins (emitMovqGprFromXmm_bytes b1 r 6 (by decide)) rfl⟩

/-- The fault path: drop the return address, fill in the fault fields, and leave through the epilogue. -/
def faultItems (wr : Bool) (span epi : UInt32) : List Item :=
  [.ins (alu64ri32 .add rsp 8), .ins (Trjitt.Emit.X64Encoder.mov64rm rax rsp frameOffCtx),
   .ins (Trjitt.Emit.X64Encoder.mov64mr rax ctxOffFaultVaddr rdx),
   .ins (Trjitt.Emit.X64Encoder.mov32mi rax ctxOffFaultLen span),
   .ins (Trjitt.Emit.X64Encoder.mov32mi rax ctxOffFaultKind (if wr then 2 else 1)),
   .ins (alu32ri32 .and rcx 0x3fffff),
   .ins (Trjitt.Emit.X64Encoder.mov32ri rax ExitCode.accessViolation.toUInt32), .rel [0xE9#8] epi]

section Parts

variable (b : CodeBuf) (low span id : UInt32)

/-- `sub r15, low` or `add r15, low`, left out when `low` is 0. -/
def lowPart (op : X64AluOp) : CodeBuf := if low == 0 then b else emitAlu64ri32 b op x64Cu (Int32.ofUInt32 low)

def askPart : CodeBuf :=
  emitTest64rr (emitMovqGprFromXmm (emitCallFixup (emitMov32ri (emitMov64rr (lowPart (emitAlu64rr (emitShift32imm
    (emitMovqXmmFromGpr (emitPop64 b rcx) 6 rcx) .shr rcx 22) .add x64Cu rcx) low .sub) rax rdx) rcx span) id) rcx 6)
    rax rax

def donePart : CodeBuf :=
  emitRet (lowPart (emitAlu64rr (emitShift32imm (emitMov64rr b rdx rax) .shr rcx 22) .sub x64Cu rcx) low .add)

def faultPart (wr : Bool) : CodeBuf :=
  emitJmpFixup (emitMov32ri (emitAlu32ri32 (emitMov32mi (emitMov32mi (emitMov64mr (emitMov64rm
    (emitAlu64ri32 b .add rsp 8) rax rsp frameOffCtx) rax ctxOffFaultVaddr rdx) rax ctxOffFaultLen span)
    rax ctxOffFaultKind (if wr then 2 else 1)) .and rcx 0x3fffff) rax ExitCode.accessViolation.toUInt32) id

theorem askPart_emits : Emits b (askPart b low span id) (askItems low span id) := by
  unfold askPart lowPart askItems askHead askTail lowItems
  exact Emits.via (by simp only [List.append_assoc, List.cons_append, List.nil_append])

theorem donePart_emits : Emits b (donePart b low) (doneItems low) := by
  unfold donePart lowPart doneItems lowItems
  exact Emits.via (by simp only [List.append_assoc, List.cons_append, List.nil_append])

theorem faultPart_emits (wr : Bool) : Emits b (faultPart b span id wr) (faultItems wr span id) := by
  unfold faultPart faultItems; exact Emits.via rfl

end Parts

/-- The stub up to the return of a table hit. -/
def loneHit (b : CodeBuf) (wr : Bool) (span miss : UInt32) : CodeBuf :=
  emitRet (probeLookStub b rdx rcx (tblOf wr) span miss)

/-- The stub up to the return with a translated pointer. -/
def loneBack (b : CodeBuf) (wr : Bool) (low span miss fault helper : UInt32) : CodeBuf :=
  donePart (emitJccRelaxFixup (askPart (emitGuessTry (loneHit b wr span miss) wr span rdx rcx) low span helper) .e fault) low

/-- The whole stub: `miss` is bound at the end of `loneHit`, `fault` at the end of `loneBack`. -/
def loneStub (b : CodeBuf) (wr : Bool) (low span miss fault helper epi : UInt32) : CodeBuf :=
  faultPart (loneBack b wr low span miss fault helper) span epi wr

/-- The translation helper of the access. -/
def loneHelper (t : FixedTargets) (wr : Bool) : UInt32 := if wr then t.translateStore else t.translateLoad

theorem emitSingleton_cb (es : EmitState) (wr : Bool) (span epi low : UInt32) :
    (emitSingleton es wr span epi low).cb = loneStub es.cb wr low span es.allocTarget.2 es.allocTarget.1.allocTarget.2
      (loneHelper es.targets wr) epi := by
  have h1 : es.allocTarget.1.cb = es.cb := by rcases es with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, b⟩; rfl
  have h2 : es.allocTarget.1.allocTarget.1.cb = es.cb := by rcases es with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, b⟩; rfl
  have h3 : es.allocTarget.1.allocTarget.1.targets = es.targets := by
    rcases es with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, b⟩; rfl
  unfold emitSingleton
  generalize hq : es.allocTarget.1.allocTarget = q at h2 h3 ⊢
  generalize hp : es.allocTarget = p at hq ⊢
  obtain ⟨p1, miss⟩ := p
  obtain ⟨q1, fault⟩ := q
  dsimp only at hq h2 h3 ⊢
  rw [hq]
  dsimp only
  rw [withCb_cb, markTargetHere_cb, withCb_cb, markTargetHere_cb, withCb_cb, h2, h3]
  unfold loneStub faultPart loneBack donePart askPart lowPart loneHit probeLookStub foundPart probeCmpTblPart probeLoShlPart tagPart loneHelper tblOf
  rfl

instance grew_low {b₀ : CodeBuf} (b : CodeBuf) (low : UInt32) (op : X64AluOp) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (lowPart b low op) := by unfold lowPart; split <;> infer_instance
instance grew_ask {b₀ : CodeBuf} (b : CodeBuf) (low span id : UInt32) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (askPart b low span id) := by unfold askPart; infer_instance
instance grew_done {b₀ : CodeBuf} (b : CodeBuf) (low : UInt32) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (donePart b low) := by unfold donePart; infer_instance
instance grew_fault {b₀ : CodeBuf} (b : CodeBuf) (span id : UInt32) (wr : Bool) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (faultPart b span id wr) := by unfold faultPart; infer_instance
instance grew_hit {b₀ : CodeBuf} (b : CodeBuf) (wr : Bool) (span miss : UInt32) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (loneHit b wr span miss) := by
  unfold loneHit probeLookStub foundPart probeCmpTblPart probeLoShlPart tagPart; infer_instance
instance grew_back {b₀ : CodeBuf} (b : CodeBuf) (wr : Bool) (low span miss fault helper : UInt32)
    [X64DriverWalk.Grew b₀ b] : X64DriverWalk.Grew b₀ (loneBack b wr low span miss fault helper) := by
  unfold loneBack; infer_instance

/-- **The stub in the relaxed image.** -/
theorem loneCode_final {b cb : CodeBuf} {offs : Array UInt32} {ptid : UInt32} {wr : Bool}
    {low span miss fault helper epi : UInt32}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (loneStub b wr low span miss fault helper epi) cb)
    (hid : miss.toNat < offs.size) (hmiss : offs[miss.toNat]!.toNat = (loneHit b wr span miss).bytes.size)
    (hfd : fault.toNat < offs.size)
    (hfault : offs[fault.toNat]!.toNat = (loneBack b wr low span miss fault helper).bytes.size)
    (hh : helper.toNat < offs.size) (hhB : offs[helper.toNat]!.toNat ≤ cb.bytes.size)
    (he : epi.toNat < offs.size) (heB : offs[epi.toNat]!.toNat ≤ cb.bytes.size) :
    (∃ B D F J, LoneCode (finalizeX64CodeBuf cb offs ptid).1
      (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat) (tblOf wr) wr low span helper
      (x64RemapOff cb offs b.bytes.size) B D F (x64RemapOff cb offs offs[miss.toNat]!.toNat) J
      (x64RemapOff cb offs offs[fault.toNat]!.toNat)) ∧
    ItemsAt (finalizeX64CodeBuf cb offs ptid).1 (fun t => x64RemapOff cb offs offs[t.toNat]!.toNat)
      (x64RemapOff cb offs offs[fault.toNat]!.toNat) (faultItems wr span epi) := by
  have small : ∀ x, x64RemapOff cb offs x ≤ x := fun x => x64RemapOff_le_self _ _ _
  have hsz := ext.bytes.1
  unfold loneStub loneBack loneHit at *
  generalize hb1 : probeLookStub b rdx rcx (tblOf wr) span miss = b1 at *
  generalize hb2 : emitRet b1 = b2 at *
  generalize hbt : emitGuessTry b2 wr span rdx rcx = bt at *
  generalize hb3 : askPart bt low span helper = b3 at *
  generalize hb4 : emitJccRelaxFixup b3 .e fault = b4 at *
  generalize hb5 : donePart b4 low = b5 at *
  have g1 : X64DriverWalk.Grew b b1 := by rw [← hb1]; unfold probeLookStub foundPart probeCmpTblPart probeLoShlPart tagPart; infer_instance
  have g2 : X64DriverWalk.Grew b1 b2 := by rw [← hb2]; infer_instance
  have gt : X64DriverWalk.Grew b2 bt := by rw [← hbt]; infer_instance
  have g3 : X64DriverWalk.Grew bt b3 := by rw [← hb3]; infer_instance
  have g4 : X64DriverWalk.Grew b3 b4 := by rw [← hb4]; infer_instance
  have g5 : X64DriverWalk.Grew b4 b5 := by rw [← hb5]; infer_instance
  have g6 : X64DriverWalk.Grew b5 (faultPart b5 span epi wr) := inferInstance
  have l1 := g1.le; have l2 := g2.le; have lt := gt.le; have l3 := g3.le; have l4 := g4.le; have l5 := g5.le; have l6 := g6.le
  obtain ⟨x1, w1⟩ := g1.ext (by omega) hw
  obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
  obtain ⟨xt, wt⟩ := gt.ext (by omega) w2
  obtain ⟨x3, w3⟩ := g3.ext (by omega) wt
  obtain ⟨x4, w4⟩ := g4.ext (by omega) w3
  obtain ⟨x5, w5⟩ := g5.ext (by omega) w4
  obtain ⟨x6, -⟩ := g6.ext (by omega) w5
  have y5 := x6.trans ext
  have y4 := x5.trans y5
  have y3 := x4.trans y4
  have yt := x3.trans y3
  have y2 := xt.trans yt
  have y1 := x2.trans y2
  have hv : ValidX64TargetOff cb offs[miss.toNat]!.toNat := by rw [hmiss]; exact valid_of_cursor w2 y2
  have hvf : ValidX64TargetOff cb offs[fault.toNat]!.toNat := by rw [hfault]; exact valid_of_cursor w5 y5
  obtain ⟨B, D, F, L, hF⟩ := probeLookCode_final (offs := offs) (ptid := ptid) hw wf hsize (by rw [hb1]; exact y1) hid hv
  rw [hb1] at hF
  have e2 : Emits b1 b2 [.ins Trjitt.Emit.X64Encoder.ret] := by rw [← hb2]; exact Emits.via rfl
  obtain ⟨i2, -⟩ := seg (offs := offs) (ptid := ptid) e2 w1 wf y2 (fun opc t h => by simp at h)
  have et := tryPart_emits b2 rdx rcx span (Or.inl ⟨rfl, rfl⟩) wr
  rw [hbt] at et
  obtain ⟨it, ot⟩ := seg (offs := offs) (ptid := ptid) et w2 wf yt (fun opc t h =>
    absurd h (tryItems_no_rel wr span rdx rcx opc t))
  rw [tryItems_len wr span (Or.inl ⟨rfl, rfl⟩)] at ot
  have e3 := askPart_emits bt low span helper
  rw [hb3] at e3
  obtain ⟨i3, o3⟩ := seg (offs := offs) (ptid := ptid) e3 wt wf y3 (fun opc t h => by
    unfold askItems askHead askTail lowItems X64CallKit.optIns at h
    split at h <;>
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Item.rel.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨hh, hhB⟩)
  have j4 := jccSite (offs := offs) (ptid := ptid) .e w3 wf (by rw [hb4]; exact y4) hfd hvf
  rw [hb4, o3] at j4
  have e5 := donePart_emits b4 low
  rw [hb5] at e5
  obtain ⟨i5, -⟩ := seg (offs := offs) (ptid := ptid) e5 w4 wf y5 (fun opc t h => by
    unfold doneItems lowItems X64CallKit.optIns at h
    split at h <;> simp at h)
  obtain ⟨i6, -⟩ := seg (offs := offs) (ptid := ptid) (faultPart_emits b5 span epi wr) w5 wf ext (fun opc t h => by
    simp only [faultItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Item.rel.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨he, heB⟩)
  rw [hF] at i2
  rw [ot] at i3 j4
  rw [← hmiss] at it i3 j4
  rw [← hfault] at i6
  have s4 := small b4.bytes.size
  have sf := small offs[fault.toNat]!.toNat
  have z4 := y4.bytes.1
  have zf := hvf.1
  exact ⟨⟨B, D, F, _, L, i2.1, it, i3, jccP_of_relaxed j4 (by omega) (by omega), i5, i6.1⟩, i6⟩

#trjitt_verify_axioms emitSingleton_cb
#trjitt_verify_axioms loneCode_final

end Trjitt.Backend.X64SingletonLayout
