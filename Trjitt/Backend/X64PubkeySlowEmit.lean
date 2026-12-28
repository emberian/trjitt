import Trjitt.Backend.X64PubkeySlowPieces
import Trjitt.Backend.X64PubkeySlowGuest
import Trjitt.Backend.X64OpEmitArms

/-!
# What `emitX64Op` writes for `pubkeyEqBranch` outside a guarded slice

`emit_slowPubkey` identifies the emitted code buffer, including references to
the fault labels. See `emit_slowPubkey_state` for the allocations in the emitter
state and the PC and refund associated with each load.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64OpSimWinMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64SlowSite Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64OpSimRaw Trjitt.Backend.X64ScratchRun
open Trjitt.Backend.X64StoreFault (Is St Keep)
open Trjitt.Backend.X64OpSimCall (withCb_cb allocFaultStub_cb)
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

/-- The path of equal keys, up to its jump. -/
def pkEqArm (c : CodeBuf) (isNe : Bool) (alt taken : Nat) (cont tgt target : UInt32) : CodeBuf :=
  if isNe then emitJmpFixup (addMeter c alt) cont
  else emitBranchWithOptionalRefund c none tgt taken target

/-- The path of different keys. -/
def pkDiffArm (c : CodeBuf) (isNe : Bool) (alt taken : Nat) (tgt target : UInt32) : CodeBuf :=
  if isNe then emitBranchWithOptionalRefund c none tgt taken target else addMeter c alt

/-- The replay before the path of different keys. -/
def slowPubkeyHead (b : CodeBuf) (bA bB : Sbpf.Reg) (oA oB : Nat → Int32) (tl : UInt32)
    (av : Nat → UInt32) (diff : UInt32) (isNe : Bool) (alt taken : Nat) (cont tgt target : UInt32) :
    CodeBuf :=
  pkEqArm (emitJccFixup (pkRounds b bA bB oA oB tl av 4) .ne diff) isNe alt taken cont tgt target

def slowPubkeyBuf (b : CodeBuf) (bA bB : Sbpf.Reg) (oA oB : Nat → Int32) (tl : UInt32)
    (av : Nat → UInt32) (diff : UInt32) (isNe : Bool) (alt taken : Nat) (cont tgt target : UInt32) :
    CodeBuf :=
  pkDiffArm (slowPubkeyHead b bA bB oA oB tl av diff isNe alt taken cont tgt target) isNe alt taken
    tgt target

/-- The displacement of the left word of round `k` from its base register. -/
def pkOffA (off : Int16) (k : Nat) : Int32 := Int32.ofInt (off.toInt - 8 + ((8 * k : Nat) : Int))

/-- The displacement of the right word of round `k`. -/
def pkOffB (off : Int16) (k : Nat) : Int32 := Int32.ofInt (off.toInt + ((8 * k : Nat) : Int))

/-- The refund of the fault at word `j`. -/
def pkRefund (paid : Int) (cuB j : Nat) : Int := paid - (cuB + pkIdx j + 1)

/-- Word `j`'s fault stub, allocated from `s`. -/
def pkStub (s : EmitState) (pc : Nat) (paid : Int) (cuB j : Nat) : EmitState × UInt32 :=
  s.allocFaultStub (pc + pkIdx j).toUInt32 (pkRefund paid cuB j) .accessViolation 8 faultKindLoadAv

/-- The emitter's tasks after the stubs of the first `j` words. -/
def pkTasks (s : EmitState) (pc : Nat) (paid : Int) (cuB : Nat) : Nat → EmitState
  | 0 => s
  | j + 1 => (pkStub (pkTasks s pc paid cuB j) pc paid cuB j).1

/-- The id of word `j`'s fault stub. -/
def pkAv (s : EmitState) (pc : Nat) (paid : Int) (cuB j : Nat) : UInt32 :=
  (pkStub (pkTasks s pc paid cuB j) pc paid cuB j).2

section Emit

variable {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf} {pc : Nat} {paid : Int} {cuB : Nat}
  {w0 w1 : Bool} {redirect : Option (UInt32 × Bool)}

theorem stub_swap (s : EmitState) (f : CodeBuf → CodeBuf) (h : UInt32) (r : Int) (c : ExitCode)
    (l k : UInt8) : (s.withCb f).allocFaultStub h r c l k =
      ((s.allocFaultStub h r c l k).1.withCb f, (s.allocFaultStub h r c l k).2) := by
  rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem withCb_withCb (s : EmitState) (f g : CodeBuf → CodeBuf) :
    (s.withCb f).withCb g = s.withCb fun b => g (f b) := by
  rcases s with ⟨_, _⟩; rfl

/-- A loop over `[0 : 4]` without an early exit. -/
theorem loop4 {σ : Type} (g : Nat → σ → Id (ForInStep σ)) (h : σ → Nat → σ) (s : σ)
    (hg : ∀ k s, k < 4 → g k s = pure (.yield (h s k))) :
    Id.run (do let r ← forIn [:4] s g; pure r) = h (h (h (h s 0) 1) 2) 3 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  show Id.run (do let r ← forIn (m := Id) [0, 1, 2, 3] s g; pure r) = _
  simp only [List.forIn_cons, List.forIn_nil, hg 0 _ (by decide), hg 1 _ (by decide),
    hg 2 _ (by decide), hg 3 _ (by decide), pure_bind]
  rfl

/-- One iteration of the emitter's loop. -/
def pkRoundSt (tl : UInt32) (bA bB : Sbpf.Reg) (offA offB : Int16) (pc : Nat) (paid : Int) (cuB : Nat) (s : EmitState)
    (k : Nat) : EmitState :=
  let sA := pkStub s pc paid cuB (2 * k)
  let sB := pkStub sA.1 pc paid cuB (2 * k + 1)
  sB.1.withCb fun b => pkRight (emitCheckedLoadPtr (pkLeft (emitCheckedLoadPtr b .b8 bA (pkOffA offA k)
    tl sA.2)) .b8 bB (pkOffB offB k) tl sB.2)

theorem roundSt_eq (tl : UInt32) (bA bB : Sbpf.Reg) (offA offB : Int16) (s : EmitState) (k : Nat) :
    pkRoundSt tl bA bB offA offB pc paid cuB ((pkTasks s pc paid cuB (2 * k)).withCb fun b =>
        pkRounds b bA bB (pkOffA offA) (pkOffB offB) tl (pkAv s pc paid cuB) k) k =
      (pkTasks s pc paid cuB (2 * (k + 1))).withCb fun b =>
        pkRounds b bA bB (pkOffA offA) (pkOffB offB) tl (pkAv s pc paid cuB) (k + 1) := by
  unfold pkRoundSt
  simp only [pkStub, stub_swap, withCb_withCb]
  rfl

/-- The state in which the label of the path of different keys is bound. -/
def pkHeadSt (s : EmitState) (bA bB : Sbpf.Reg) (offA offB : Int16) (pc : Nat) (paid : Int) (cuB : Nat) (isNe : Bool) (alt taken : Nat)
    (cont tgt target : UInt32) : EmitState :=
  (pkTasks s.allocTarget.1 pc paid cuB 8).withCb fun b => slowPubkeyHead b bA bB (pkOffA offA) (pkOffB offB) s.targets.translateLoad
    (pkAv s.allocTarget.1 pc paid cuB) s.allocTarget.2 isNe alt taken cont tgt target

theorem pkTasks_cb (s : EmitState) (pc : Nat) (paid : Int) (cuB : Nat) : ∀ j, (pkTasks s pc paid cuB j).cb = s.cb
  | 0 => rfl
  | j + 1 => by unfold pkTasks pkStub; rw [allocFaultStub_cb]; exact pkTasks_cb s pc paid cuB j

/-- **What the emitter does for a comparison with checked loads**: eight stubs, the loads, and a label of its own for different keys. -/
theorem emit_slowPubkey_state {span cuT cuA wsA wsB r2 r3 wa wb ta tb : UInt8} {a0 a1 : UInt32}
    {offA offB : Int16} {dA dB : UInt16} {bA bB : Sbpf.Reg}
    (hsp : (span == 0) = false)
    (hinA : ir.getSlot (pc + 3) = .fastWinLoad wa .b8 ta bA offA dA)
    (hinB : ir.getSlot (pc + 1) = .fastWinLoad wb .b8 tb bB offB dB) :
    let s : EmitState := ⟨tk, b⟩
    let mx := max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)
    let tgt := resolveJumpTarget tk.targets (pkTarget pc span a1)
    let taken := mx - Ir.decodeMacroCu cuT
    emitX64Op ir plan s pc (.macroOp .pubkeyEqBranch span cuT cuA wsA wsB r2 r3 a0 a1) paid cuB w0 w1 true redirect =
      ((pkHeadSt s bA bB offA offB pc paid cuB (r2 != 0) (mx - Ir.decodeMacroCu cuA) taken
        (resolveJumpTarget tk.targets (pc + span.toNat)) tgt (boundOffset s tgt)).markTargetHere s.allocTarget.2).withCb fun b =>
          pkDiffArm b (r2 != 0) (mx - Ir.decodeMacroCu cuA) taken tgt (boundOffset s tgt) := by
  have ht : pkTarget pc span a1 =
      ((pc : Int) + span.toNat + (Int16.ofUInt16 a1.toUInt16).toInt).toNat := by
    unfold pkTarget; rw [hsp]; rfl
  dsimp only
  rw [ht]
  have hq : ∀ s : EmitState, pkRoundSt tk.targets.translateLoad bA bB offA offB pc paid cuB
      (pkRoundSt tk.targets.translateLoad bA bB offA offB pc paid cuB
        (pkRoundSt tk.targets.translateLoad bA bB offA offB pc paid cuB
          (pkRoundSt tk.targets.translateLoad bA bB offA offB pc paid cuB (s.withCb pkInit) 0) 1) 2) 3 =
      (pkTasks s pc paid cuB 8).withCb fun b =>
        pkRounds b bA bB (pkOffA offA) (pkOffB offB) tk.targets.translateLoad (pkAv s pc paid cuB) 4 := by
    intro s
    have r0 := roundSt_eq (pc := pc) (paid := paid) (cuB := cuB) tk.targets.translateLoad bA bB offA offB s 0
    have r1 := roundSt_eq (pc := pc) (paid := paid) (cuB := cuB) tk.targets.translateLoad bA bB offA offB s 1
    have r2 := roundSt_eq (pc := pc) (paid := paid) (cuB := cuB) tk.targets.translateLoad bA bB offA offB s 2
    have r3 := roundSt_eq (pc := pc) (paid := paid) (cuB := cuB) tk.targets.translateLoad bA bB offA offB s 3
    have e0 : s.withCb pkInit = (pkTasks s pc paid cuB (2 * 0)).withCb fun b =>
        pkRounds b bA bB (pkOffA offA) (pkOffB offB) tk.targets.translateLoad (pkAv s pc paid cuB) 0 := rfl
    rw [e0, r0, r1, r2, r3]
  unfold pkHeadSt slowPubkeyHead
  unfold emitX64Op
  simp only [hinA, hinB]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left trivial]
  generalize hL : (Id.run _ : EmitState) = X
  have e := hL.symm.trans (loop4 _
    (pkRoundSt tk.targets.translateLoad bA bB offA offB pc paid cuB) _ (fun k s hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> rfl))
  rw [show (EmitState.mk tk b).allocTarget.1.withCb (fun b => emitMovqXmmFromGpr (emitAlu32rr b .xor rax rax) 5 rax) =
    (EmitState.mk tk b).allocTarget.1.withCb pkInit from rfl, hq] at e
  rw [e, withCb_withCb, withCb_withCb]
  rfl

theorem emit_slowPubkey {span cuT cuA wsA wsB r2 r3 wa wb ta tb : UInt8} {a0 a1 : UInt32}
    {offA offB : Int16} {dA dB : UInt16} {bA bB : Sbpf.Reg}
    (hsp : (span == 0) = false)
    (hinA : ir.getSlot (pc + 3) = .fastWinLoad wa .b8 ta bA offA dA)
    (hinB : ir.getSlot (pc + 1) = .fastWinLoad wb .b8 tb bB offB dB) :
    let s1 := (EmitState.mk tk b).allocTarget
    let mx := max (Ir.decodeMacroCu cuT) (Ir.decodeMacroCu cuA)
    let tgt := resolveJumpTarget tk.targets (pkTarget pc span a1)
    (emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp .pubkeyEqBranch span cuT cuA wsA wsB r2 r3 a0 a1) paid cuB
      w0 w1 true redirect).cb =
      slowPubkeyBuf b bA bB (pkOffA offA) (pkOffB offB) tk.targets.translateLoad
        (pkAv s1.1 pc paid cuB) s1.2 (r2 != 0) (mx - Ir.decodeMacroCu cuA)
        (mx - Ir.decodeMacroCu cuT)
        (resolveJumpTarget tk.targets (pc + span.toNat)) tgt (boundOffset ⟨tk, b⟩ tgt) := by
  dsimp only
  rw [emit_slowPubkey_state hsp hinA hinB]
  unfold pkHeadSt slowPubkeyBuf
  rw [withCb_cb, X64LayoutProofs.markTargetHere_cb, withCb_cb, pkTasks_cb, show (EmitState.mk tk b).allocTarget.1.cb = b by
    rcases tk with ⟨_, _, _, _, _, _, _, _, _, _⟩; rfl]

end Emit

#trjitt_verify_axioms emit_slowPubkey_state
#trjitt_verify_axioms emit_slowPubkey

end Trjitt.Backend.X64OpSimWinMacro
