import Trjitt.Backend.X64CallSaves

/-!
# Direct internal calls of the x86-64 backend

`Between` is the state between two slots with everything a call or a return needs: the
block-boundary relation (whose `FramesMapped` is the host call stack), the loaded image, the C
caller's saved registers, the window tables, and a bound on the guest call depth. A direct call
goes through its site and the callee's prologue (`callImm_called`).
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

/-! ## The guest side of a call -/

/-- The call record the guest pushes at `st`. -/
def guestFrame (st : PackedIrState) : CallFrame where
  savedR6 := st.vm.getReg 6
  savedR7 := st.vm.getReg 7
  savedR8 := st.vm.getReg 8
  savedR9 := st.vm.getReg 9
  savedR10 := st.vm.getReg 10
  returnPc := st.vm.pc + 1

/-- The guest state at the first slot `tgt` of a callee. -/
def calledVm (ir : PackedIrProg) (st : PackedIrState) (tgt : Nat) : VmState :=
  { st.vm.setReg 10 (st.vm.getReg 10 + callFrameBump ir.version ir.cfg) with
    cu := st.vm.cu - 1, frames := st.vm.frames.push (guestFrame st), pc := tgt }

theorem guest_callImm {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {t : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth) :
    stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, htgt, Bool.false_eq_true, ↓reduceIte, hdepth, IrOpView.slotSpan,
    Bool.false_and]
  rfl

theorem guest_callImm_depth {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {t : UInt32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (hdepth : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth) :
    stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, htgt, Bool.false_eq_true, ↓reduceIte, hdepth]

/-! ## Emitted code of a direct call -/

/-- A direct call site up to its `call`: return pc for the fault path, refund, call. -/
def callSiteItems (pc32 : UInt32) (refund : Int) (stub : UInt32) : List Item :=
  .ins (mov32ri rcx pc32) ::
    (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++ [.rel [0xE8#8] stub])

/-- What the call site does once the callee returned: take the block's debit again. -/
def callBackItems (refund : Int) : List Item :=
  optIns (refund == 0) (alu64ri32 .sub x64Cu (Int32.ofInt refund))

/-- The prologue before its pushes: call depth against the limit. -/
def thunkGuard (maxD : Int32) (fault : UInt32) : List Item :=
  [.ins (mov64rm rax rsp 48), .ins (alu64ri32 .cmp rax maxD), .rel [0x0F#8, 0x83#8] fault]

/-- The saves of a call, as items. -/
def pushItems (n : Nat) : List Item := (heldRegs n).map fun r => .ins (Trjitt.Emit.X64Encoder.push64 r)

/-- The callee's header: room for it, then `ctx`, `entry`, `depth + 1` and `r10` from the caller's. -/
def proHead (n : Nat) : List Item :=
  [.ins (alu64ri32 .sub rsp (frameGap n)),
   .ins (mov64rm rcx rsp (112 + frameOffCtx)), .ins (mov64mr rsp frameOffCtx rcx),
   .ins (mov64rm rcx rsp (112 + frameOffEntryRsp)), .ins (mov64mr rsp frameOffEntryRsp rcx),
   .ins (alu64ri32 .add rax 1), .ins (mov64mr rsp frameOffCallDepth rax),
   .ins (mov64rm rcx rsp (112 + frameOffGuestR10))]

/-- The prologue of a direct callee: `emitX64CalleePrologue`. -/
def proItems (n : Nat) (maxD step : Int32) (fault : UInt32) : List Item :=
  thunkGuard maxD fault ++ (pushItems n ++ (proHead n ++ (optIns (step == 0) (alu64ri32 .add rcx step) ++
    (.ins (mov64mr rsp frameOffGuestR10 rcx) :: optIns (step == 0) (alu64ri32 .add rbp step)))))

/-- The part of it behind the depth check: `emitX64CalleeFrame`. -/
def calleeItems (n : Nat) (step : Int32) : List Item :=
  pushItems n ++ (proHead n ++ (optIns (step == 0) (alu64ri32 .add rcx step) ++
    (.ins (mov64mr rsp frameOffGuestR10 rcx) :: optIns (step == 0) (alu64ri32 .add rbp step))))

theorem optRefund_zero (refund : Int) (h : (refund == 0) = true) :
    (Int32.ofInt refund).toBitVec.signExtend 64 = 0#64 := by
  have h0 : refund = 0 := by simpa using h
  subst h0; decide +kernel

theorem optStep_zero (step : Int32) (h : (step == 0) = true) :
    step.toBitVec.signExtend 64 = 0#64 := by
  have h0 : step = 0 := by simpa using h
  subst h0; decide +kernel

/-- The registers at the callee's first instruction. -/
def calleeGprs (a : X64Abi) (g : Gprs) (q : Nat) (depth r10 step refund : BitVec 64) : Gprs :=
  { g with
    rax := depth + 1#64
    rcx := r10 + step
    rbp := g.rbp + step
    r15 := g.r15 + refund
    rsp := a.stackBase.add q }

/-- What a direct call leaves at the callee's `rsp = stackBase + q`, below the saved registers. -/
def directHead (a : X64Abi) (q kSite : Nat) (ctx depth r10 entry step : BitVec 64) :
    List Fact :=
  [.w64 (.stk (q + 8)) ctx, .w64 (.stk (q + 32)) (r10 + step),
   .w64 (.stk (q + 40)) (depth + 1#64), .w64 (.stk (q + 48)) entry,
   .w64 (.stk (q + 104)) (a.codeBase.add kSite)]

/-- And the registers of the caller it holds, from `[q+96]` down. -/
def directFrame (n : Nat) (a : X64Abi) (g : Gprs) (q kSite : Nat) (ctx depth r10 entry step : BitVec 64) :
    List Fact :=
  directHead a q kSite ctx depth r10 entry step ++ savedFacts g.get (q + 104) (heldRegs n)

/-- The caller's header at `rsp = stackBase + p`. -/
def callerHeader (p : Nat) (ctx depth r10 entry : BitVec 64) : List Fact :=
  [.w64 (.stk (p + 8)) ctx, .w64 (.stk (p + 32)) r10, .w64 (.stk (p + 40)) depth,
   .w64 (.stk (p + 48)) entry]

/-- `kclear` in front of a list whose words are all known to lie higher. -/
macro "kclearP " h:term : tactic =>
  `(tactic| (repeat (first | refine clear_ss ?_ ?_ | exact $h _ (by omega))
             all_goals omega))

theorem heldRegs_length_le (n : Nat) : (heldRegs n).length ≤ 5 := Nat.le_trans (Nat.le_of_eq (heldRegs_length n)) (Nat.min_le_right _ _)

theorem frameGap_sext : ∀ n : Nat, (frameGap n).toBitVec.signExtend 64 = BitVec.ofNat 64 (104 - 8 * (heldRegs n).length)
  | 0 | 1 | 2 | 3 | 4 => by decide +kernel
  | _ + 5 => show (frameGap 5).toBitVec.signExtend 64 = BitVec.ofNat 64 (104 - 8 * (heldRegs 5).length) by decide +kernel

theorem held_of {n : Nat} {r : X64Reg} (h : r ∈ heldRegs n) : r ∈ heldRegs 5 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  have h1 := (List.getElem?_eq_some_iff.mp hi).1
  rw [heldRegs_length] at h1
  rw [heldRegs_get n i (by omega)] at hi
  exact List.mem_of_getElem? hi

theorem savedFacts_congr {v v' : X64Reg → BitVec 64} : ∀ (l : List X64Reg) (o : Nat), (∀ r ∈ l, v r = v' r) → savedFacts v o l = savedFacts v' o l
  | [], _, _ => rfl
  | x :: l, o, h => by
    unfold savedFacts
    rw [h x List.mem_cons_self, savedFacts_congr l _ fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-- The frame depends on the registers it can hold. -/
theorem directFrame_congr (n : Nat) (a : X64Abi) {g g' : Gprs} (h : ∀ r ∈ heldRegs 5, g.get r = g'.get r) (q kR : Nat)
    (ctx depth r10 entry step : BitVec 64) : directFrame n a g q kR ctx depth r10 entry step = directFrame n a g' q kR ctx depth r10 entry step := by
  unfold directFrame
  rw [savedFacts_congr _ _ fun r hr => h r (held_of hr)]

/-- **The frame of a callee**, from behind its `call`, with the return address at `[q+104]` and the caller's depth in `rax`. -/
theorem calleeFrame_run {prof : Profile} {a : X64Abi} {img : ByteArray} {lo k : Nat} {c : Bool} {s0 s : State}
    {g : Gprs} {off : UInt32 → Nat} {n q kR : Nat}
    (z : RunIn prof a img (q + 112) s0) {step : Int32} {ctx depth r10v entry : BitVec 64} (hlo : lo ≤ q)
    (h : CS a lo (q + 112) c s0 k g (.w64 (.stk (q + 104)) (a.codeBase.add kR) :: callerHeader (q + 112) ctx depth r10v entry) s)
    (hrax : g.rax = depth) (hsp : g.rsp = a.stackBase.add (q + 104)) (hcode : ItemsAt img off k (calleeItems n step)) :
    ExecReach prof s (CS a lo (q + 112) c s0 (k + itemsLen (calleeItems n step))
      { g with
        rax := depth + 1#64, rcx := r10v + step.toBitVec.signExtend 64
        rbp := g.rbp + step.toBitVec.signExtend 64, rsp := a.stackBase.add q }
      (directFrame n a g q kR ctx depth r10v entry (step.toBitVec.signExtend 64))) := by
  have hz := z.hi
  have h5 := heldRegs_length_le n
  obtain ⟨hpush, htail⟩ := itemsAt_append.mp hcode
  obtain ⟨hhead, htail⟩ := itemsAt_append.mp htail
  obtain ⟨hstep1, d17, hstep2⟩ := itemsAt_append.mp htail
  simp only [proHead, ItemsAt] at hhead
  obtain ⟨t9, t10, t11, t12, t13, t14, t15, t16, -⟩ := hhead
  unfold callerHeader at h
  unfold pushItems at hpush
  kruns pushes_run z g.get (heldRegs n) (q + 104) _ _ _ _ h (fun r hr => ⟨fun e => rsp_not_held n (e ▸ hr), rfl⟩)
    hsp (by omega) (by omega) (fun x hx => by kclear) hpush => s8 h8
  have hP : ∀ x, x + 8 ≤ q + 64 → Clear 8 (.stk x) (savedFacts g.get (q + 104) (heldRegs n)) := fun x hx =>
    savedFacts_clear _ _ _ (by omega)
  generalize hPe : savedFacts g.get (q + 104) (heldRegs n) = P at h8 hP
  replace h8 := h8.cast rfl rfl (F' := .w64 (.stk (q + 104)) (a.codeBase.add kR) :: .w64 (.stk (q + 120)) ctx ::
      .w64 (.stk (q + 144)) r10v :: .w64 (.stk (q + 152)) depth :: .w64 (.stk (q + 160)) entry :: P) (by
    intro f hf
    simp only [List.mem_cons, List.mem_append] at hf ⊢
    rcases hf with h | h | h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inl h)
  krun h8.subri z rsp (frameGap n) t9 => s11 h11
  have esp : a.stackBase.add (q + 104 - 8 * (heldRegs n).length) - (frameGap n).toBitVec.signExtend 64 = a.stackBase.add q := by
    rw [frameGap_sext, addr_add_sub _ _ _ (by omega)]
    exact congrArg _ (by omega)
  rw [esp] at h11
  krun h11.load z rcx rsp (112 + frameOffCtx) (.stk (q + 120)) ctx (by kmem) (eas 120) t10 => s12 h12
  krun h12.store z rsp frameOffCtx rcx (.stk (q + 8)) (show q + 8 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 8) t11 => s13 h13
  krun h13.load z rcx rsp (112 + frameOffEntryRsp) (.stk (q + 160)) entry (by kmem) (eas 160) t12 => s14 h14
  krun h14.store z rsp frameOffEntryRsp rcx (.stk (q + 48)) (show q + 48 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 48) t13 => s15 h15
  krun h15.addri z rax 1 t14 => s16 h16
  krun h16.store z rsp frameOffCallDepth rax (.stk (q + 40)) (show q + 40 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 40) t15 => s17 h17
  krun h17.load z rcx rsp (112 + frameOffGuestR10) (.stk (q + 144)) r10v (by kmem) (eas 144) t16 => s18 h18
  replace h18 := h18.cast (k' := k + itemsLen (pushItems n) + itemsLen (proHead n)) (by unfold proHead pushItems; klen) rfl (fun _ hf => hf)
  kruns h18.optAdd z _ rcx step (optStep_zero step) hstep1 => s19 h19
  krun h19.store z rsp frameOffGuestR10 rcx (.stk (q + 32)) (show q + 32 + 8 ≤ _ by omega) ⟨by omega, by omega⟩ (by kclearP hP) (eas 32) d17 => s20 h20
  kruns h20.optAdd z _ rbp step (optStep_zero step) hstep2 => s21 h21
  have e1 : (1 : Int32).toBitVec.signExtend 64 = 1#64 := by decide +kernel
  rw [e1, hrax] at h21
  refine ExecReach.refl (h21.cast (by unfold calleeItems; klen) rfl fun f hf => ?_)
  unfold directFrame directHead at hf
  rw [hPe] at hf
  rcases List.mem_append.mp hf with hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> kmem
  · iterate 9 apply List.mem_cons_of_mem
    exact hf

/-- **A direct call runs through the callee's prologue** and stands behind it, at the callee's first block. -/
theorem callDirect_run {prof : Profile} {a : X64Abi} {img : ByteArray} {n q : Nat} {s0 : State}
    {off : UInt32 → Nat} {kS : Nat} {pc32 stub fault : UInt32} {refund : Int}
    {maxD step : Int32} {ctx depth r10v entry : BitVec 64}
    (z : RunIn prof a img (q + 112) s0) (hrip : s0.cpu.rip = a.codeBase.add kS)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 112))
    (hH : Held a s0.proc.mm.mem (callerHeader (q + 112) ctx depth r10v entry))
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n maxD step fault))
    (hstub : off stub < img.size) (hfault : off fault < img.size)
    (hd : depth.toNat < (maxD.toBitVec.signExtend 64).toNat) :
    ExecReach prof s0 (CS a q (q + 112) false s0 (off stub + itemsLen (proItems n maxD step fault))
      (calleeGprs a s0.cpu.gpr q depth r10v (step.toBitVec.signExtend 64)
        ((Int32.ofInt refund).toBitVec.signExtend 64))
      (directFrame n a s0.cpu.gpr q
        (kS + itemsLen (callSiteItems pc32 refund stub)) ctx depth r10v entry
        (step.toBitVec.signExtend 64))) := by
  unfold callerHeader at hH
  have h0 := CS.start (lo := q) (c := false) z hrip hH
  obtain ⟨c1, hsite⟩ := hsite
  obtain ⟨c2, c3⟩ := itemsAt_append.mp hsite
  obtain ⟨c3, -⟩ := c3
  obtain ⟨hguard, hframe⟩ := itemsAt_append.mp hpro
  simp only [thunkGuard, ItemsAt] at hguard
  obtain ⟨t1, t2, t3, -⟩ := hguard
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add (q + 112) := hsp
  krun h0.mov32ri z rcx pc32 c1 => s1 h1
  kruns h1.optAdd z _ x64Cu _ (optRefund_zero refund) c2 => s2 h2
  krun h2.call z (off stub) (q + 104) hsp' (by omega) (by omega) (by kclear) hstub c3 => s3 h3
  krun h3.load z rax rsp 48 (.stk (q + 152)) depth (by kmem) (eas 48) t1 => s4 h4
  kruns ExecReach.of_steps (h4.cmpJae_f z rax maxD (off fault) hfault t2 t3 hd) => s5 h5
  have k1 : kS + (mov32ri rcx pc32).length + itemsLen (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund))) + 5 =
      kS + itemsLen (callSiteItems pc32 refund stub) := by unfold callSiteItems; klen
  rw [k1] at h5
  replace h5 := h5.cast (k' := off stub + itemsLen (thunkGuard maxD fault)) (by unfold thunkGuard; klen) rfl (fun _ hf => hf)
  refine (calleeFrame_run z (Nat.le_refl _) h5 rfl rfl hframe).mono fun s h => h.cast ?_ rfl (fun _ hf => ?_)
  · show _ = off stub + itemsLen (thunkGuard maxD fault ++ calleeItems n step)
    rw [itemsLen_append, Nat.add_assoc]
  · rw [directFrame_congr n a (g' := s0.cpu.gpr) fun r hr => ?_]
    · exact hf
    · simp only [heldRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## The state between two slots, with everything a call or a return needs -/

/-- Host stack for `maxCallDepth` activations: the saved registers and entry frame, 112 bytes per
    call, and room below the innermost frame for the runtime helpers and the host callback of the
    store helper. -/
def StackRoom (a : X64Abi) (cfg : AgaveConfig) : Prop :=
  264 + 112 * cfg.maxCallDepth + 304 ≤ a.stackDepth

/-- **Between two slots.** The host stands at image offset `k` in the block-boundary relation
    with `n` units of the block's debit outstanding, the image is loaded, the saved registers of
    the C caller and the window tables are in the entry frame, and the guest's call depth is one
    the guest can reach. `vmE` fixes the host's view of the guest regions. -/
structure Between (prof : Profile) (a : X64Abi) (img : ByteArray) (ver : Version)
    (cfg : AgaveConfig) (vmE : VmState) (bias : Nat) (ret : Nat → Addr → Prop)
    (thunk : CallKind → Addr → Prop) (k : Nat) (st : PackedIrState) (n : Int) (s : State) :
    Prop where
  rel    : X64Rel prof.feat (a.site vmE bias ret thunk) s st n
  rip    : s.cpu.rip = a.codeBase.add k
  loaded : CodeBuf.LoadedX64 prof.feat s a.codeBase img
  saved  : SavedFrame a s.proc.mm.mem
  tables : WinTables a ver cfg s.proc.mm.mem
  depth  : st.vm.frames.size ≤ cfg.maxCallDepth
  /-- The direction flag is clear, as the System V ABI asks at every host call. -/
  df     : s.cpu.rflags.df = false
  /-- The image is readable as data: fault descriptors and the pc table live in it. -/
  codeR  : X86SpanPerm prof.feat s a.codeSpan .read
  /-- The rodata region is where `vmE` has it. -/
  rodata : st.vm.mem.rodata.vaddr = vmE.mem.rodata.vaddr

section Between

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {k : Nat} {n : Int} {st : PackedIrState} {s : State}

/-- **The host does not see how the meter's sum is split**: the guest may have other units, with as many more or fewer outstanding. -/
theorem Between.recu {cu' : Int64} {n' : Int} (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (hc : cu'.toBitVec - BitVec.ofInt 64 n' = st.vm.cu.toBitVec - BitVec.ofInt 64 n) :
    Between prof a img ver cfg vmE bias ret thunk k { st with vm := { st.vm with cu := cu' } } n' s :=
  ⟨⟨boundary_shift h.rel.1 rfl hc, h.rel.2⟩, h.rip, h.loaded, h.saved, h.tables, h.depth, h.df, h.codeR, h.rodata⟩

/-- The meter with the block's refund on it, at a slot the guest pays one unit for. -/
theorem Between.paid {refund : Int} (h : Between prof a img ver cfg vmE bias ret thunk k st (refund + 1) s)
    (hrefund : refund.natAbs < 2 ^ 31) :
    s.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 = (st.vm.cu - 1).toBitVec := by
  rw [show s.cpu.gpr.r15 = _ from h.rel.1.2, sext_ofInt refund hrefund, cu_debit_step st.vm.cu refund, BitVec.sub_add_cancel]

theorem Between.env (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (himg : img.size ≤ a.codeLen) : HostEnv prof a img s :=
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s := h.rel.2
  { imgFits := himg
    loaded := h.loaded
    noAlias := hi.proc.noAlias
    ctxR := hi.perms.ctxR
    ctxW := hi.perms.ctxW
    stackR := hi.perms.stackR
    stackW := hi.perms.stackW
    tf := h.rel.1.1.1
    ac := hi.proc.ac
    shstk := hi.proc.shstk }

/-- `rsp` as an offset into the host stack, and the header it points at. -/
theorem Between.sp (hroom : StackRoom a cfg)
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s) :
    ∃ p, s.cpu.gpr.get rsp = a.stackBase.add p ∧ p + 264 ≤ a.stackDepth ∧
      a.stackDepth ≤ p + 264 + 112 * st.vm.frames.size ∧
      Held a s.proc.mm.mem (callerHeader p a.ctx (BitVec.ofNat 64 st.vm.frames.size)
        (st.vm.getReg 10).toBitVec a.frameBase) := by
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s := h.rel.2
  have hd := h.depth
  unfold StackRoom at hroom
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd
  obtain ⟨o, ho, he⟩ := hi.frames.offset
  have hsp : s.cpu.gpr.get rsp = a.stackBase.add (a.stackDepth - 264 - o) :=
    he.trans (addr_add_sub _ _ _ (by omega))
  have hh := hi.header
  rw [hsp] at hh
  refine ⟨_, hsp, by omega, by omega, ?_⟩
  have w : ∀ (d : Nat) (v : BitVec 64), d ≤ 48 →
      load64 s.proc.mm.mem ((a.stackBase.add (a.stackDepth - 264 - o)).add d) = v →
      (Fact.w64 (.stk (a.stackDepth - 264 - o + d)) v).loc.Fits a 8 ∧
        (Fact.w64 (.stk (a.stackDepth - 264 - o + d)) v).Holds a s.proc.mm.mem := by
    intro d v hd' hv
    rw [addr_add_add] at hv
    exact ⟨show _ + 8 ≤ _ by omega, hv⟩
  intro f hf
  simp only [callerHeader, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact w 8 _ (by omega) hh.ctx
  · exact w 32 _ (by omega) hh.r10
  · exact w 40 _ (by omega) hh.depth
  · exact w 48 _ (by omega) hh.entry

/-- No byte of a guest region lies in a stack-only zone. -/
theorem region_outside_zone (hpl : Placed a (.ofMem vmE.mem)) {lo hi : Nat}
    (hhi : hi ≤ a.stackDepth + 8) (rid : MemRegionId) (i : Nat)
    (hi' : i < ((a.arena vmE.mem).regionSpan rid).len) :
    ¬ Zone a lo hi false (Addr.add ((a.arena vmE.mem).regionSpan rid).base i) := by
  rintro (hx | hx)
  · have key : ∀ (p : Addr) (len : Nat), i < len → HostSpan.canonicalLa48 ⟨p, len⟩ →
        a.stackSpan.disjoint ⟨p, len⟩ →
        ¬ (a.stackBase.toNat + lo ≤ (p.add i).toNat ∧ (p.add i).toNat < a.stackBase.toNat + hi) := by
      intro p len h1 hc hd h2
      dsimp only [X64Abi.stackSpan, HostSpan.disjoint, HostSpan.canonicalLa48, la48UserLimit] at hd hc
      rw [addr_add_toNat _ _ (by omega)] at h2
      omega
    cases rid
    · exact key a.stackPtr _ hi' (hpl.canon 4) (hpl.disj 2 4 (by decide)) hx
    · exact key a.inputPtr _ hi' (hpl.canon 6) (hpl.disj 2 6 (by decide)) hx
    · exact key a.heapPtr _ hi' (hpl.canon 5) (hpl.disj 2 5 (by decide)) hx
    · exact key a.rodataPtr _ hi' (hpl.canon 3) (hpl.disj 2 3 (by decide)) hx
  · exact absurd hx.1 (by decide)

/-- A stack-only zone below the entry frame leaves alone everything at or above `hi`. -/
theorem zone_load {lo hi o : Nat} {s' : State} (hwf : AbiWf a) (hw : Wrote (Zone a lo hi false) s s')
    (h1 : hi ≤ o) (h2 : o + 8 ≤ a.stackDepth + 8) :
    load64 s'.proc.mm.mem (a.stackBase.add o) = load64 s.proc.mm.mem (a.stackBase.add o) := by
  have := hwf.stack_lt
  refine hw.load64 fun i hi' hx => ?_
  rcases hx with hx | hx
  · rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hx; omega
  · exact absurd hx.1 (by decide)

theorem ctx_load {lo hi o : Nat} {s' : State} (hwf : AbiWf a) (hhi : hi ≤ a.stackDepth + 8)
    (hw : Wrote (Zone a lo hi false) s s') (h2 : o + 8 ≤ 2328) :
    load64 s'.proc.mm.mem (a.ctx.add o) = load64 s.proc.mm.mem (a.ctx.add o) := by
  have h3 := hwf.ctx_lt
  have h4 := hwf.stack_lt
  have hd := hwf.ctx_stack_nat
  refine hw.load64 fun i hi' hx => ?_
  rcases hx with hx | hx
  · rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hx; omega
  · exact absurd hx.1 (by decide)

/-- The parts of the host invariant outside the call stack survive writes below `hi`. -/
theorem hostParts_of_wrote {lo hi : Nat} {s' : State} {frames : Array CallFrame} {r10 : UInt64}
    {mem : GuestMem} (hwf : AbiWf a)
    (hpl : Placed a (.ofMem vmE.mem)) (hhi : hi ≤ a.stackDepth + 8)
    (h : X64HostInv prof.feat (a.site vmE bias ret thunk) mem frames r10 s)
    (hw : Wrote (Zone a lo hi false) s s') :
    X86GuestMemMapped (a.arena vmE.mem) mem s'.proc.mm.mem ∧ X64CtxMeta (a.arena vmE.mem) s' ∧
      X64Perms prof.feat (a.arena vmE.mem) s' := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h.gmem
    have r : ∀ rid i, i < ((a.arena vmE.mem).regionSpan rid).len → _ := fun rid i hi' =>
      hw.frame.read _ (region_outside_zone (lo := lo) hpl hhi rid i hi')
    exact ⟨g1, g2, fun i hi' => (r .rodata i (Nat.lt_of_lt_of_eq hi' g1)).trans (g3 i hi'), g4, g5,
      fun i hi' => (r .stack i (Nat.lt_of_lt_of_eq hi' g4)).trans (g6 i hi'), g7, g8,
      fun i hi' => (r .heap i (Nat.lt_of_lt_of_eq hi' g7)).trans (g9 i hi'), g10, g11,
      fun i hi' => (r .input i (Nat.lt_of_lt_of_eq hi' g10)).trans (g12 i hi')⟩
  · have c := h.ctx
    have w : ∀ o, o + 8 ≤ 2328 → _ := fun o ho => ctx_load (o := o) hwf hhi hw ho
    exact ⟨(w _ (by decide)).trans c.rodataPtr, (w _ (by decide)).trans c.rodataLen,
      (w _ (by decide)).trans c.stackPtr, (w _ (by decide)).trans c.stackLen,
      (w _ (by decide)).trans c.heapPtr, (w _ (by decide)).trans c.heapLen,
      (w _ (by decide)).trans c.inputPtr, (w _ (by decide)).trans c.inputLen,
      (w _ (by decide)).trans c.stackWptr, (w _ (by decide)).trans c.heapWptr, (w _ (by decide)).trans c.inputWptr⟩
  · exact ⟨fun rid => hw.perm (h.perms.regionR rid), fun rid hr => hw.perm (h.perms.regionW rid hr),
      hw.perm h.perms.stackR, hw.perm h.perms.stackW, hw.perm h.perms.ctxR, hw.perm h.perms.ctxW⟩

/-- **The window tables stay those of the context** over writes below them and in the scratch fields of the context. -/
theorem winTables_of_zone {lo hi : Nat} {c : Bool} {s0 : State} (hwf : AbiWf a) (hhi : hi + 208 ≤ a.stackDepth) (hw : Wrote (Zone a lo hi c) s0 s)
    (h : WinTables a ver cfg s0.proc.mm.mem) : WinTables a ver cfg s.proc.mm.mem := by
  have hD := hwf.stackRoom
  have h1 := hwf.stack_lt
  have h2 := hwf.ctx_lt
  have hd := hwf.ctx_stack_nat
  refine h.congr (fun o h3 h4 => hw.load64 fun i hi' hx => ?_) (fun k hk => hw.load64 fun i hi' hx => ?_)
  · have e : a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) := addr_add_add _ _ _
    unfold Zone at hx
    rw [e, addr_add_add, addr_add_toNat _ _ (by omega)] at hx
    omega
  · unfold RegionWord at hk
    unfold Zone at hx
    rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hx
    omega

/-- The saved registers and the window tables survive writes below the entry frame's tables. -/
theorem entryFrame_of_wrote {lo hi : Nat} {s' : State} (hwf : AbiWf a)
    (hhi : hi + 208 ≤ a.stackDepth) (hw : Wrote (Zone a lo hi false) s s')
    (h1 : SavedFrame a s.proc.mm.mem) (h2 : WinTables a ver cfg s.proc.mm.mem) :
    SavedFrame a s'.proc.mm.mem ∧ WinTables a ver cfg s'.proc.mm.mem := by
  have hD := hwf.stackRoom
  have w : ∀ o, hi ≤ o → o + 8 ≤ a.stackDepth + 8 → _ := fun o => zone_load (o := o) hwf hw
  refine ⟨⟨(w _ (by omega) (by omega)).trans h1.r15, (w _ (by omega) (by omega)).trans h1.r14,
    (w _ (by omega) (by omega)).trans h1.r13, (w _ (by omega) (by omega)).trans h1.r12,
    (w _ (by omega) (by omega)).trans h1.rbp, (w _ (by omega) (by omega)).trans h1.rbx,
    (w _ (by omega) (by omega)).trans h1.ret⟩, winTables_of_zone hwf hhi hw h2⟩

/-! ## Entering a callee -/

theorem getReg_setReg10 (vm : VmState) (v : UInt64) (i : Fin 10) :
    (vm.setReg 10 v).getReg i.val.toUInt8 = vm.getReg i.val.toUInt8 := by
  have hi : i.val.toUInt8.toNat = i.val := by
    show i.val % 256 = i.val
    omega
  have h10 : (10 : UInt8).toNat = 10 := rfl
  unfold VmState.getReg VmState.setReg
  dsimp only
  rw [hi, h10, Array.set!_eq_setIfInBounds]
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_setIfInBounds_ne (by omega)]

theorem getReg10_setReg10 (vm : VmState) (v : UInt64) (h : 11 ≤ vm.regs.size) :
    (vm.setReg 10 v).getReg 10 = v := by
  have h10 : (10 : UInt8).toNat = 10 := rfl
  unfold VmState.getReg VmState.setReg
  dsimp only
  rw [h10, Array.set!_eq_setIfInBounds]
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_setIfInBounds_self_of_lt (by omega)]
  rfl

/-- The pinned frame pointer moves with `r10`. -/
theorem hostFrameTop_add (A : NativeArena) (bias : Nat) (r10 d : UInt64) :
    x64HostFrameTop A bias (r10 + d) = x64HostFrameTop A bias r10 + d.toBitVec := by
  unfold x64HostFrameTop
  rw [UInt64.toBitVec_add]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

/-- **The callee is entered.** A run from a call slot that wrote only the new frame, left guest
    `r0..r9` alone, gave the refund back and moved `rbp` with `r10`, and whose frame is a header
    and a call record, stands between slots at the callee's first slot, one frame deeper. -/
theorem Between.called {ir : PackedIrProg} {kd : CallKind} {lo q kS kT tgt : Nat} {refund : Int} {s0 : State}
    {g : Gprs} {F : List Fact} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + kd.bytes))
    (hq : q + kd.bytes + 264 ≤ a.stackDepth)
    (hdepth : st.vm.frames.size + 1 < cfg.maxCallDepth)
    (hc : CS a lo (q + kd.bytes) false s0 kT g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.get x64Cu = s0.cpu.gpr.get x64Cu + BitVec.ofInt 64 refund)
    (hrbp : g.get x64FrameTop =
      s0.cpu.gpr.get x64FrameTop + (callFrameBump ir.version ir.cfg).toBitVec)
    (hrsp : g.get rsp = a.stackBase.add q)
    (hhead : X64Header s.proc.mm.mem (a.stackBase.add q) a.ctx
      (st.vm.getReg 10 + callFrameBump ir.version ir.cfg) (st.vm.frames.size + 1) a.frameBase)
    (hrec : X64Saved (a.site vmE bias ret thunk) s.proc.mm.mem kd (a.stackBase.add q)
      (guestFrame st)) :
    Between prof a img ver cfg vmE bias ret thunk kT { vm := calledVm ir st tgt } 0 s := by
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have z : RunIn prof a img (q + kd.bytes) s0 := ⟨hwf, h.env himg, by omega⟩
  have he := hc.env z
  have hw := hc.wrote
  have hD := hwf.stack_lt
  have hfb := X64Abi.frameBase_toNat hwf
  obtain ⟨p1, p2, p3⟩ := hostParts_of_wrote hwf hpl (by omega) hi hw
  obtain ⟨e1, e2⟩ := entryFrame_of_wrote (ver := ver) (cfg := cfg) hwf (by omega) hw
    h.saved h.tables
  have hr11 : 11 ≤ st.vm.regs.size := h.rel.1.1.2.1
  have h10 : (calledVm ir st tgt).getReg 10 = st.vm.getReg 10 + callFrameBump ir.version ir.cfg :=
    getReg10_setReg10 _ _ hr11
  have hpq : a.stackBase.add (q + kd.bytes) - BitVec.ofNat 64 kd.bytes = a.stackBase.add q := by
    rw [addr_add_sub _ _ _ (by omega)]
    exact congrArg _ (by omega)
  have hd0 := h.depth
  unfold StackRoom at hroom
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd0
  have hcaller : FramesMapped (a.site vmE bias ret thunk) s.proc.mm.mem st.vm.frames
      (a.stackBase.add (q + kd.bytes)) (st.vm.getReg 10) := by
    have hf := hi.frames
    rw [hsp] at hf
    refine hf.congr (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
      (show a.frameBase.toNat + 56 ≤ 2 ^ 64 by omega) fun x h1 h2 => hw.frame.read x ?_
    rw [addr_add_toNat _ _ (by omega)] at h1
    rintro (hx | hx)
    · omega
    · exact absurd hx.1 (by decide)
  have hg := hc.gpr
  refine ⟨⟨⟨⟨he.tf, setReg_preserves_regsWf _ _ _ hr11, fun i => ?_⟩, ?_⟩, ?_⟩, hc.rip, he.loaded,
    e1, e2, ?_, hc.df.trans h.df, hw.perm h.codeR, h.rodata⟩
  · rw [hg, hregs i, h.rel.1.1.2.2 i]
    exact (congrArg UInt64.toBitVec (getReg_setReg10 st.vm _ i)).symm
  · rw [hg, hcu, h.rel.1.2]
    show st.vm.cu.toBitVec - BitVec.ofInt 64 (refund + 1) + BitVec.ofInt 64 refund =
      (st.vm.cu - 1).toBitVec - BitVec.ofInt 64 0
    rw [cu_debit_step st.vm.cu refund]
    simp [BitVec.sub_add_cancel]
  · show X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem
      (st.vm.frames.push (guestFrame st)) ((calledVm ir st tgt).getReg 10) s
    rw [h10]
    refine ⟨?_, ?_, p1, p2, p3, he.ac, he.shstk, he.noAlias⟩
    · rw [hg, hrbp, hi.top, hostFrameTop_add]
    · rw [hg, hrsp, ← hpq]
      exact .push kd hcaller (by rw [hpq]; exact hhead) (by rw [hpq]; exact hrec)
  · show (st.vm.frames.push (guestFrame st)).size ≤ _
    rw [Array.size_push]; omega

/-- `x64CallFrameStep` is the guest's frame bump, as a 32-bit immediate. -/
theorem callStep_sext (ver : Version) (cfg : AgaveConfig) (h : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31) :
    (x64CallFrameStep ver cfg).toBitVec.signExtend 64 = (callFrameBump ver cfg).toBitVec := by
  unfold x64CallFrameStep callFrameBump
  split
  · decide +kernel
  · split
    · rename_i hg; rw [ite_eq_left hg] at h; exact sext_ofInt_nat _ h
    · rename_i hg; rw [ite_eq_right hg] at h; exact sext_ofInt_nat _ h

/-! ## Direct calls -/

theorem maxDepth_sext (d : Nat) (h : d < 2 ^ 31) :
    ((Int32.ofInt ((d - 1 : Nat) : Int)).toBitVec.signExtend 64).toNat = d - 1 := by
  rw [sext_ofInt_nat _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ofNat_succ64 (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add]

/-- A saved register holds what the guest's call record says, or the pinned frame pointer. -/
theorem savedVal_guest (h : Between prof a img ver cfg vmE bias ret thunk k st n s) {r : X64Reg} (hr : r ∈ heldRegs 5) :
    s.cpu.gpr.get r = savedVal (a.site vmE bias ret thunk) (guestFrame st) r := by
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames (st.vm.getReg 10) s := h.rel.2
  have hg := h.rel.1.1.2.2
  simp only [heldRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact hg ⟨6, by decide⟩
  · exact hg ⟨7, by decide⟩
  · exact hg ⟨8, by decide⟩
  · exact hg ⟨9, by decide⟩
  · exact hi.top

/-- Run the supplied direct call site and prologue within the depth limit.
    At the end of the prologue, `Between` holds for `calledVm ir st tgt` one frame
    deeper. Placement alone does not link `tgt` to the stub. The slot proof
    `callImm_slot` supplies the guest target and `X64HandOver` handles the transfer. -/
theorem callImm_called {ir : PackedIrProg} {off : UInt32 → Nat} {n kS tgt : Nat} {refund : Int} {s0 : State}
    {pc32 stub fault : UInt32} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund.natAbs < 2 ^ 31)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
    (hstub : off stub < img.size) (hfault : off fault < img.size)
    (hret : ret (st.vm.pc + 1)
      (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hth : thunk (.direct n (st.vm.pc + 1))
      (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub)))) :
    ExecReach prof s0 (fun s =>
      Between prof a img ver cfg vmE bias ret thunk (off stub + itemsLen (proItems n
        (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault)) { vm := calledVm ir st tgt } 0 s ∧
      ∃ p, s0.cpu.gpr.get rsp = a.stackBase.add p ∧ p + 264 ≤ a.stackDepth ∧ Wrote (Zone a 0 p false) s0 s) := by
  obtain ⟨p, hsp, hp1, hp2, hH⟩ := h.sp hroom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * (st.vm.frames.size + 1) ≤ 112 * cfg.maxCallDepth :=
    Nat.mul_le_mul_left _ (by omega)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 112 := ⟨p - 112, by omega⟩
  have z : RunIn prof a img (q + 112) s0 := ⟨hwf, h.env himg, by omega⟩
  have hsize : st.vm.frames.size < 2 ^ 64 := by omega
  refine ExecReach.mono (callDirect_run z h.rip hsp hH hsite hpro hstub hfault (by
    rw [maxDepth_sext _ hmax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]; omega)) fun s hc => ?_
  rw [callStep_sext ver cfg hfs, sext_ofInt refund hrefund] at hc
  have hF : ∀ o v, Fact.w64 (.stk o) v ∈ directFrame n a s0.cpu.gpr q _ a.ctx
      (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase
      (callFrameBump ver cfg).toBitVec → load64 s.proc.mm.mem (a.stackBase.add o) = v :=
    fun o v hm => (hc.held _ hm).2
  have hF' : ∀ d v, Fact.w64 (.stk (q + d)) v ∈ directFrame n a s0.cpu.gpr q _ a.ctx
      (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase
      (callFrameBump ver cfg).toBitVec →
      load64 s.proc.mm.mem ((a.stackBase.add q).add d) = v := fun d v hm => by
    rw [addr_add_add]; exact hF _ _ hm
  have head : ∀ {y f}, f ∈ directHead a q y a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase
      (callFrameBump ver cfg).toBitVec → f ∈ directFrame n a s0.cpu.gpr q y a.ctx (BitVec.ofNat 64 st.vm.frames.size)
        (st.vm.getReg 10).toBitVec a.frameBase (callFrameBump ver cfg).toBitVec := fun h => List.mem_append_left _ h
  unfold directHead at head
  refine ⟨h.called (kd := .direct n (st.vm.pc + 1)) (q := q) (refund := refund) hwf hroom hpl himg hsp
    (by show q + 112 + 264 ≤ _; omega) (by omega) hc (fun i => ?_) rfl ?_ rfl ?_ ?_, q + 112, hsp, hp1,
    hc.wrote.mono fun x hx => ?_⟩
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · rw [hcfg, hver]; rfl
  · rw [hcfg, hver]
    exact ⟨hF' 8 _ (head (by kmem)), (hF' 32 _ (head (by kmem))).trans UInt64.toBitVec_add.symm,
      (hF' 40 _ (head (by kmem))).trans (ofNat_succ64 _), hF' 48 _ (head (by kmem))⟩
  · have h104 : load64 s.proc.mm.mem ((a.stackBase.add q).add 104) = _ := hF' 104 _ (head (by kmem))
    refine ⟨by rw [h104]; exact hth, fun i r hi' => ?_, fun _ => ?_, fun hx => (by cases hx), fun m q e => by injection e with _ e; exact e.symm⟩
    · have hlt := (List.getElem?_eq_some_iff.mp hi').1
      have hm' := savedFacts_mem s0.cpu.gpr.get (heldRegs n) (q + 104) i r hi'
      show load64 s.proc.mm.mem ((a.stackBase.add q).add (104 - 8 * (i + 1))) = _
      rw [addr_add_add, show q + (104 - 8 * (i + 1)) = q + 104 - 8 * (i + 1) by have h5 := heldRegs_length_le n; have hlt : i < (heldRegs n).length := hlt; omega, hF _ _ (List.mem_append_right _ hm')]
      exact savedVal_guest h (List.mem_of_getElem? ((heldRegs_get n i (by
        have : i < (heldRegs n).length := hlt
        rw [heldRegs_length] at this; omega)).symm.trans hi'))
    · show ret _ (load64 s.proc.mm.mem ((a.stackBase.add q).add 104))
      rw [h104]; exact hret
  · rcases hx with hx | hx
    · exact Or.inl ⟨by omega, hx.2⟩
    · exact Or.inr hx

end Between

#trjitt_verify_axioms calleeFrame_run
#trjitt_verify_axioms callDirect_run
#trjitt_verify_axioms Between.sp
#trjitt_verify_axioms hostParts_of_wrote
#trjitt_verify_axioms entryFrame_of_wrote
#trjitt_verify_axioms Between.called
#trjitt_verify_axioms callStep_sext
#trjitt_verify_axioms guest_callImm
#trjitt_verify_axioms guest_callImm_depth
#trjitt_verify_axioms callImm_called

end Trjitt.Backend.X64OpSimCall
