import Trjitt.Backend.X64OpEmit
import Trjitt.Backend.X64XmmProofs

/-!
# The call and return arms of `emitX64Op`

`emitX64Op` itself, at its `callImm`, `callReg`, `callSyscall` and `exit` arms, appends the item
lists the call theorems run. `Emits.link` puts them in the relaxed image.
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64XmmProofs

/-! ## Emission states -/

theorem withCb_cb (st : EmitState) (f : CodeBuf → CodeBuf) : (st.withCb f).cb = f st.cb := by
  rcases st with ⟨tk, b⟩; rfl

theorem allocFaultStub_cb (st : EmitState) (h : UInt32) (r : Int) (c : ExitCode) (l k : UInt8) :
    (st.allocFaultStub h r c l k).1.cb = st.cb := by
  rcases st with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b⟩; rfl

theorem allocExitStub_cb (st : EmitState) (h : UInt32) (r : Int) :
    (st.allocExitStub h r).1.cb = st.cb := by
  rcases st with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b⟩; rfl

theorem stubFor_cb (st : EmitState) (k : SharedStub) : (st.stubFor k).1.cb = st.cb := by
  unfold EmitState.stubFor
  split
  · rfl
  · rcases st with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b⟩; rfl

/-- `movq` reloads of the window registers after a call out of the block. -/
def reloadItems (r0 r1 : Bool) : List Item :=
  (if r0 then [.ins (movqGprFromXmmBytes x64Win0 ⟨5, by decide⟩)] else []) ++
    (if r1 then [.ins (movqGprFromXmmBytes x64Win1 ⟨6, by decide⟩)] else [])

theorem reload_emits (b : CodeBuf) (w0 w1 : Bool) :
    Emits b (reloadWindows b true true w0 w1) (reloadItems w0 w1) := by
  have h5 := fun c : CodeBuf => (Emits.refl c).ins
    (emitMovqGprFromXmm_bytes c x64Win0 5 (by decide)) rfl
  have h6 := fun c : CodeBuf => (Emits.refl c).ins
    (emitMovqGprFromXmm_bytes c x64Win1 6 (by decide)) rfl
  unfold reloadWindows reloadItems
  cases w0 <;> cases w1 <;>
    simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  · exact Emits.refl b
  · exact h6 b
  · exact h5 b
  · exact (h5 b).trans (h6 _)

/-- The block debit outstanding after a slot, as `emitX64Op` computes it. -/
abbrev refundOf (paid : Int) (cuB : Nat) : Int := paid - (cuB + 1)

section Arms

variable {ir : PackedIrProg} {plan : MachPlan} {st : EmitState} {pc : Nat} {paid : Int} {cuB : Nat} {w0 w1 slow : Bool}
  {redirect : Option (UInt32 × Bool)}

/-- **The `callImm` arm.** -/
theorem callImm_emits {t : UInt32}
    (hvalid : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty || st.targets.directProFor t.toNat == 0xFFFFFFFF) = false) :
    Emits st.cb (emitX64Op ir plan st pc (.callImm t) paid cuB w0 w1 slow redirect).cb
      (callSiteItems pc.toUInt32 (refundOf paid cuB) (st.targets.directProFor t.toNat) ++
        callBackItems (refundOf paid cuB)) := by
  let R := refundOf paid cuB
  let site : CodeBuf → CodeBuf := fun b =>
    emitCallFixup (if R == 0 then emitMov32ri b rcx pc.toUInt32
      else emitAlu64ri32 (emitMov32ri b rcx pc.toUInt32) .add x64Cu (Int32.ofInt R)) (st.targets.directProFor t.toNat)
  have e : emitX64Op ir plan st pc (.callImm t) paid cuB w0 w1 slow redirect =
      st.withCb fun b =>
        if R == 0 then site b else emitAlu64ri32 (site b) .sub x64Cu (Int32.ofInt R) := by
    show (if (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty || st.targets.directProFor t.toNat == 0xFFFFFFFF) = true then _
      else _) = _
    simp only [hvalid, Option.bind_none, Bool.false_eq_true, ↓reduceIte]
    split <;> (rename_i h; simp only [R, refundOf, site, h, Bool.false_eq_true, ↓reduceIte])
    rfl
  rw [e, withCb_cb]
  exact (callSite_emits st.cb pc.toUInt32 _ R).trans (callBack_emits _ R)

/-- **The `callImm` arm at an invalid target**: one jump to a fault stub. -/
theorem callImm_invalid_emits {t : UInt32}
    (hbad : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = true) :
    Emits st.cb (emitX64Op ir plan st pc (.callImm t) paid cuB w0 w1 slow redirect).cb
      [.rel [0xE9#8] (st.allocFaultStub pc.toUInt32 (refundOf paid cuB) .invalidCallTarget 0
        faultKindUnsupported).2] := by
  let s1 := st.allocFaultStub pc.toUInt32 (refundOf paid cuB) .invalidCallTarget 0
    faultKindUnsupported
  have e : emitX64Op ir plan st pc (.callImm t) paid cuB w0 w1 slow redirect =
      s1.1.withCb fun b => emitJmpFixup b s1.2 := by
    show (if (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty || st.targets.directProFor t.toNat == 0xFFFFFFFF) = true then _
      else _) = _
    rw [hbad]
    rfl
  rw [e, withCb_cb, allocFaultStub_cb]
  apply Emits.via
  eitems

/-- The key of the stub all indirect calls of an image share. -/
def callxKey (ir : PackedIrProg) (plan : MachPlan) : SharedStub :=
  .callx (x64CallFrameStep ir.version plan.cfg) (Int32.ofInt ((plan.cfg.maxCallDepth - 1 : Nat) : Int)) plan.cfg.textVaddr
    plan.numSlots.toUInt64

theorem callReg_eq {r : Sbpf.Reg} : emitX64Op ir plan st pc (.callReg r) paid cuB w0 w1 slow redirect =
    (st.stubFor (callxKey ir plan)).1.withCb fun b =>
      let b := emitLoadGuestReg b rdx r
      let b := emitMov32ri b rcx pc.toUInt32
      let b := if refundOf paid cuB == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt (refundOf paid cuB))
      let b := emitCallFixup b (st.stubFor (callxKey ir plan)).2
      let b := if refundOf paid cuB == 0 then b else emitAlu64ri32 b .sub x64Cu (Int32.ofInt (refundOf paid cuB))
      reloadWindows b true true w0 w1 := by
  have hmax : ((plan.cfg.maxCallDepth - 1 : Nat) : Int) = if plan.cfg.maxCallDepth > 0 then (plan.cfg.maxCallDepth : Int) - 1 else 0 := by
    split <;> omega
  unfold callxKey
  rw [hmax]
  rfl

/-- **The `callReg` arm.** -/
theorem callReg_emits {r : Sbpf.Reg} :
    Emits st.cb (emitX64Op ir plan st pc (.callReg r) paid cuB w0 w1 slow redirect).cb
      (callxSite r pc.toUInt32 (refundOf paid cuB) (st.stubFor (callxKey ir plan)).2 ++
        (callBackItems (refundOf paid cuB) ++ reloadItems w0 w1)) := by
  rw [callReg_eq, withCb_cb, stubFor_cb]
  have h := ((callxSite_emits st.cb r pc.toUInt32 (st.stubFor (callxKey ir plan)).2 (refundOf paid cuB)).trans
    (callBack_emits _ (refundOf paid cuB))).trans (reload_emits _ w0 w1)
  simpa only [List.append_assoc] using h

/-- **The `callSyscall` arm.** -/
theorem callSyscall_emits {hash : UInt32} :
    Emits st.cb (emitX64Op ir plan st pc (.callSyscall hash) paid cuB w0 w1 slow redirect).cb
      (sysSiteItems hash pc.toUInt32 (refundOf paid cuB) st.targets.syscallTramp ++
        (callBackItems (refundOf paid cuB) ++ reloadItems w0 w1)) := by
  let R := refundOf paid cuB
  let site : CodeBuf → CodeBuf := fun b =>
    emitCallFixup (emitMov32ri (emitMov32ri (if R == 0 then b
      else emitAlu64ri32 b .add x64Cu (Int32.ofInt R)) rax hash) rcx pc.toUInt32)
        st.targets.syscallTramp
  have e : emitX64Op ir plan st pc (.callSyscall hash) paid cuB w0 w1 slow redirect =
      st.withCb fun b =>
        let b := site b
        let b := if R == 0 then b else emitAlu64ri32 b .sub x64Cu (Int32.ofInt R)
        reloadWindows b true true w0 w1 := rfl
  rw [e, withCb_cb]
  dsimp only
  have h1 : Emits st.cb (site st.cb) (sysSiteItems hash pc.toUInt32 R st.targets.syscallTramp) := by
    show Emits st.cb (emitCallFixup _ _) _
    apply Emits.via
    unfold sysSiteItems
    eitems
  have h2 := (h1.trans (callBack_emits _ R)).trans (reload_emits _ w0 w1)
  rw [List.append_assoc] at h2
  exact h2

/-- **The `exit` arm** of a program with internal calls. -/
theorem exit_emits (hcalls : plan.hasInternalCalls = true) :
    Emits st.cb (emitX64Op ir plan st pc .exit paid cuB w0 w1 slow redirect).cb
      (exitItems (FrameSaves.outer (FrameSaves.codeAt st.targets.frameCodes pc)) (FrameSaves.count (FrameSaves.codeAt st.targets.frameCodes pc))
        (x64CallFrameStep ir.version plan.cfg) (refundOf paid cuB) (st.allocExitStub pc.toUInt32 (refundOf paid cuB)).2) := by
  let R := refundOf paid cuB
  let sx := st.allocExitStub pc.toUInt32 R
  let n := FrameSaves.count (FrameSaves.codeAt st.targets.frameCodes pc)
  let step := x64CallFrameStep ir.version plan.cfg
  have e : emitX64Op ir plan st pc .exit paid cuB w0 w1 slow redirect =
      if FrameSaves.outer (FrameSaves.codeAt st.targets.frameCodes pc) then sx.1.withCb fun b =>
        emitX64ExitPopRet n step (if R == 0
          then emitJccFixup (emitTest64rr (emitMov64rm b rax rsp frameOffCallDepth) rax rax) .e sx.2
          else emitAlu64ri32 (emitJccFixup (emitTest64rr (emitMov64rm b rax rsp frameOffCallDepth)
            rax rax) .e sx.2) .add x64Cu (Int32.ofInt R))
      else st.withCb fun b => emitX64ExitPopRet n step (if R == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt R)) := by
    show (if (!plan.hasInternalCalls) = true then _ else _) = _
    rw [hcalls]
    rfl
  rw [e]
  unfold exitItems
  cases FrameSaves.outer (FrameSaves.codeAt st.targets.frameCodes pc) with
  | true =>
    simp only [↓reduceIte]
    rw [withCb_cb, allocExitStub_cb]
    exact exitNested_emits _ _ _ _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [withCb_cb]
    exact exitInner_emits _ _ _ _

end Arms

/-- The reload sequence preserves `Between` at the advanced offset and satisfies
    the stated write bound. The postcondition leaves the reloaded window values implicit. -/
theorem Between.reload {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version}
    {cfg : AgaveConfig} {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} {k : Nat} {n : Int} {st : PackedIrState} {s : State}
    {off : UInt32 → Nat} {r0 r1 : Bool} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (hcode : ItemsAt img off k (reloadItems r0 r1)) :
    ExecReach prof s (fun s' =>
      Between prof a img ver cfg vmE bias ret thunk (k + itemsLen (reloadItems r0 r1)) st n s' ∧
        Wrote (Zone a 0 0 false) s s') := by
  have z : RunIn prof a img 0 s := ⟨hwf, h.env himg, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z h.rip (fun _ hf => nomatch hf)
  have one : ∀ {k : Nat} {g : Gprs} {s1 : State} (r : X64Reg) (x : Fin 16),
      CS a 0 0 false s k g [] s1 →
      CodeBuf.SliceAt img k ((movqGprFromXmmBytes r x).map byteToU8) →
      ExecSteps prof 1 s1 (fun s2 => ∃ v, CS a 0 0 false s (k + 5) (g.set r v) [] s2) := by
    intro k g s1 r x hc hb
    have hb' := hc.code z hb
    obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := hc
    exact (K.movqGprFromXmm is r x _ hb' rfl).mono fun _ h' => ⟨_, mem, _, _, _, h', fr, hF⟩
  have fin : ∀ {k' : Nat} {g : Gprs} {s' : State}, CS a 0 0 false s k' g [] s' →
      (∀ r : X64Reg, r ≠ rcx → r ≠ rdx → g.get r = s.cpu.gpr.get r) →
      Between prof a img ver cfg vmE bias ret thunk k' st n s' ∧ Wrote (Zone a 0 0 false) s s' :=
    fun hc hg => ⟨h.moved hwf hroom hpl himg hc (fun r _ h2 h3 _ => hg r h2 h3)
      ((hg _ (by decide) (by decide)).trans h.rel.1.2), hc.wrote⟩
  have l5 : ∀ r x, (movqGprFromXmmBytes r x).length = 5 := fun _ _ => rfl
  unfold reloadItems at hcode ⊢
  cases r0 <;> cases r1 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, List.cons_append, ItemsAt, and_true] at hcode ⊢
  · exact ExecReach.refl (fin h0 fun _ _ _ => rfl)
  · refine ExecReach.step (one _ _ h0 hcode) fun s1 ⟨v, h1⟩ => ExecReach.refl (fin h1 ?_)
    exact fun r h2 _ => gprs_get_set_ne _ (Ne.symm h2) _
  · refine ExecReach.step (one _ _ h0 hcode) fun s1 ⟨v, h1⟩ => ExecReach.refl (fin h1 ?_)
    exact fun r _ h3 => gprs_get_set_ne _ (Ne.symm h3) _
  · obtain ⟨c1, c2⟩ := hcode
    refine ExecReach.step (one _ _ h0 c1) fun s1 ⟨v, h1⟩ => ?_
    refine ExecReach.step (one _ _ h1 c2) fun s2 ⟨w, h2⟩ => ExecReach.refl (fin (h2.cast rfl rfl
      (fun _ hf => hf)) ?_)
    exact fun r h3 h4 => (gprs_get_set_ne _ (Ne.symm h3) _).trans (gprs_get_set_ne _ (Ne.symm h4) _)

#trjitt_verify_axioms callImm_emits
#trjitt_verify_axioms callImm_invalid_emits
#trjitt_verify_axioms callReg_emits
#trjitt_verify_axioms callSyscall_emits
#trjitt_verify_axioms exit_emits
#trjitt_verify_axioms Between.reload

end Trjitt.Backend.X64OpSimCall
