import Trjitt.Backend.FrameSavesRun
import Trjitt.Backend.X64CallDirect

/-!
# `exit` out of an internal call

`exit_returns`: the host returns through the record its call left, whichever sequence pushed it.
`Between.debit`: the call site takes its block's outstanding debit again.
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

/-! ## `exit` out of an internal call -/

/-- The guest state after `exit` popped the call record `cf`. -/
def returnedVm (st : PackedIrState) (cf : CallFrame) : VmState :=
  { ((((st.vm.setReg 6 cf.savedR6).setReg 7 cf.savedR7).setReg 8 cf.savedR8).setReg 9
      cf.savedR9).setReg 10 cf.savedR10 with
    cu := st.vm.cu - 1, frames := st.vm.frames.pop, pc := cf.returnPc }

theorem guest_exit_nested {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hfr : st.vm.frames.size > 0) :
    stepPackedIr ir sys st =
      .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hfr, ↓reduceIte, Bool.false_and]
  rfl

/-- Reading the registers after the five restores. -/
theorem restored_regs (vm : VmState) (v6 v7 v8 v9 v10 : UInt64) (h : 11 ≤ vm.regs.size) (r : Sbpf.Reg)
    (hr : r.toNat < 11) :
    (((((vm.setReg 6 v6).setReg 7 v7).setReg 8 v8).setReg 9 v9).setReg 10 v10).getReg r =
      if r = 10 then v10 else if r = 9 then v9 else if r = 8 then v8 else if r = 7 then v7
      else if r = 6 then v6 else vm.getReg r := by
  have h6 := setReg_preserves_regsWf vm 6 v6 h
  have h7 := setReg_preserves_regsWf _ 7 v7 h6
  have h8 := setReg_preserves_regsWf _ 8 v8 h7
  have h9 := setReg_preserves_regsWf _ 9 v9 h8
  have one : ∀ (vm : VmState) (k : Sbpf.Reg) (v : UInt64), 11 ≤ vm.regs.size →
      (vm.setReg k v).getReg r = if r = k then v else vm.getReg r := by
    intro vm k v hw
    by_cases he : r = k
    · subst he
      rw [ite_eq_left rfl]
      exact vmState_getReg_setReg_self vm r v (by omega)
    · rw [ite_eq_right he]
      exact vmState_getReg_setReg_ne vm k r v he
  rw [one _ 10 _ h9, one _ 9 _ h8, one _ 8 _ h7, one _ 7 _ h6, one _ 6 _ h]

theorem returnedVm_getReg (st : PackedIrState) (cf : CallFrame) (h : 11 ≤ st.vm.regs.size)
    (r : Sbpf.Reg) (hr : r.toNat < 11) :
    (returnedVm st cf).getReg r =
      if r = 10 then cf.savedR10 else if r = 9 then cf.savedR9 else if r = 8 then cf.savedR8
      else if r = 7 then cf.savedR7 else if r = 6 then cf.savedR6 else st.vm.getReg r :=
  (show (returnedVm st cf).getReg r = _ from congrArg (fun a : Array UInt64 => a[r.toNat]!) rfl).trans
    (restored_regs st.vm cf.savedR6 cf.savedR7 cf.savedR8 cf.savedR9 cf.savedR10 h r hr)

theorem returnedVm_size (st : PackedIrState) (cf : CallFrame) (h : 11 ≤ st.vm.regs.size) :
    11 ≤ (returnedVm st cf).regs.size :=
  setReg_preserves_regsWf _ 10 _ (setReg_preserves_regsWf _ 9 _ (setReg_preserves_regsWf _ 8 _
    (setReg_preserves_regsWf _ 7 _ (setReg_preserves_regsWf _ 6 _ h))))

/-- The innermost call record. -/
theorem framesMapped_top {L : X64Site} {m : ZellicX86.Memory} {fs : Array CallFrame} {p : Addr}
    {r10 : UInt64} (h : FramesMapped L m fs p r10) (hne : fs.size > 0) :
    ∃ (kd : CallKind) (p' : Addr), p = p' - BitVec.ofNat 64 kd.bytes ∧
      FramesMapped L m fs.pop p' fs.back!.savedR10 ∧ X64Saved L m kd p fs.back! := by
  cases h with
  | entry _ => exact absurd hne (by decide)
  | @push fs p' cf _ kd caller h saved =>
    have e : (fs.push cf).back! = cf := by simp [Array.back!]
    rw [Array.pop_push, e]
    exact ⟨kd, p', rfl, caller, saved⟩

/-- What takes the frame of a call off: the frame pointer goes back if the frame does not hold it, the callee's header goes, and the
    held registers and the return address come off the stack. -/
def exitPopRetItems (n : Nat) (step : Int32) : List Item :=
  optIns (backStep n step == 0) (alu64ri32 .sub rbp (backStep n step)) ++
    (.ins (alu64ri32 .add rsp (frameGap n)) :: ((heldRegs n).reverse.map (fun r => .ins (Trjitt.Emit.X64Encoder.pop64 r)) ++
      [.ins Trjitt.Emit.X64Encoder.ret]))

/-- The same for a frame that holds all five, spelled out: what the shared stepper runs, which no frame may give less to. -/
def exitFullItems : List Item :=
  [.ins (alu64ri32 .add rsp (calleeHeaderBytes + 16)),
   .ins (Trjitt.Emit.X64Encoder.pop64 rbp), .ins (Trjitt.Emit.X64Encoder.pop64 r14),
   .ins (Trjitt.Emit.X64Encoder.pop64 r13), .ins (Trjitt.Emit.X64Encoder.pop64 r12),
   .ins (Trjitt.Emit.X64Encoder.pop64 r11), .ins Trjitt.Emit.X64Encoder.ret]

theorem exitPopRetItems_five (step : Int32) : exitPopRetItems 5 step = exitFullItems := by
  unfold exitPopRetItems
  rw [(backStep_at step).2.2.2.2.2, (by rfl : frameGap 5 = calleeHeaderBytes + 16), heldRegs_at.2.2.2.2.2]
  rfl

/-- `exit` where the call stack is not empty: refund, and the frame comes off. -/
def exitInnerItems (n : Nat) (step : Int32) (refund : Int) : List Item :=
  optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++ exitPopRetItems n step

/-- Is this the outermost frame? -/
def exitTest (exitTop : UInt32) : List Item :=
  [.ins (mov64rm rax rsp 40), .ins (test64rr rax rax), .rel [0x0F#8, 0x84#8] exitTop]

/-- `exit` where it may be. -/
def exitNestedItems (n : Nat) (step : Int32) (refund : Int) (exitTop : UInt32) : List Item :=
  exitTest exitTop ++ exitInnerItems n step refund

/-- `exit`, with the test (`last`) or without. -/
def exitItems (last : Bool) (n : Nat) (step : Int32) (refund : Int) (exitTop : UInt32) : List Item :=
  if last then exitNestedItems n step refund exitTop else exitInnerItems n step refund

theorem exitInner_rel {n : Nat} {step : Int32} {refund : Int} {opc : List Byte} {t : UInt32} : Item.rel opc t ∉ exitInnerItems n step refund := by
  unfold exitInnerItems exitPopRetItems optIns
  intro h
  simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, and_false, exists_false, List.not_mem_nil, or_false, false_or] at h
  rcases h with h | h <;> split at h <;> simp at h

theorem exitItems_rel {last : Bool} {n : Nat} {step : Int32} {refund : Int} {tid t : UInt32} {opc : List Byte}
    (h : Item.rel opc t ∈ exitItems last n step refund tid) : last = true ∧ t = tid := by
  unfold exitItems at h
  cases last with
  | false => exact absurd h exitInner_rel
  | true =>
    refine ⟨rfl, ?_⟩
    simp only [↓reduceIte, exitNestedItems, List.mem_append] at h
    have h := h.resolve_right exitInner_rel
    simp only [exitTest, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or, Item.rel.injEq] at h
    exact h.2

/-- The pop tail as items. -/
def popItems (kd : CallKind) : List Item := (popTail kd).map .ins

/-- What the layout knows about the return addresses of an image: a thunk address is a pop tail
    of its kind, and a return address is an image offset. -/
structure RetSites (a : X64Abi) (img : ByteArray) (off : UInt32 → Nat) (ret : Nat → Addr → Prop)
    (thunk : CallKind → Addr → Prop) : Prop where
  tail : ∀ kd x, thunk kd x → ∃ kT, x = a.codeBase.add kT ∧ kT < img.size ∧
    ItemsAt img off kT (popItems kd)
  site : ∀ pc x, ret pc x → ∃ kR, x = a.codeBase.add kR ∧ kR < img.size

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {k : Nat} {n : Int} {st : PackedIrState} {s : State}

/-- The words a return reads: `n` registers from `[q+96]` down and the return address at `[q+104]`. -/
def recordFacts (n : Nat) (a : X64Abi) (q kR : Nat) (v : X64Reg → BitVec 64) : List Fact :=
  savedFacts v (q + 104) (heldRegs n) ++ [.w64 (.stk (q + 104)) (a.codeBase.add kR)]

theorem reverse_get {α : Type} {l : List α} {i : Nat} {r : α} (h : l.reverse[i]? = some r) : i < l.length ∧ l[l.length - 1 - i]? = some r := by
  have h1 : i < l.length := by have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  exact ⟨h1, by rw [← h, List.getElem?_reverse h1]⟩

theorem backStep_zero (n : Nat) (step : Int32) (h : (backStep n step == 0) = true) : (backStep n step).toBitVec.signExtend 64 = 0#64 := by
  have h0 : backStep n step = 0 := by simpa using h
  rw [h0]; decide +kernel

/-- **The frame of a call comes off, host side.** The registers it holds get their values back, the frame pointer moves back if it is
    not among them, and `rsp` is the caller's. -/
theorem ret_run {off : UInt32 → Nat} {n q kX kR : Nat} {step : Int32} {s0 : State} {v : X64Reg → BitVec 64}
    (z : RunIn prof a img 0 s0) (hrip : s0.cpu.rip = a.codeBase.add kX)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add q)
    (hF : Held a s0.proc.mm.mem (recordFacts n a q kR v))
    (hcode : ItemsAt img off kX (exitPopRetItems n step)) (hkR : kR < img.size) :
    ExecReach prof s0 (fun s => ∃ g', CS a 0 0 false s0 kR g' [] s ∧ g'.get rsp = a.stackBase.add (q + 112) ∧
      ∀ r, r ≠ rsp → g'.get r = if r ∈ heldRegs n then v r else
        if r = rbp then s0.cpu.gpr.get rbp - (backStep n step).toBitVec.signExtend 64 else s0.cpu.gpr.get r) := by
  have hl := heldRegs_length_le n
  have h3 := CS.start (lo := 0) (c := false) z hrip hF
  have pops : ∀ i r, (heldRegs n).reverse[i]? = some r →
      Fact.w64 (.stk (q + (104 - 8 * (heldRegs n).length) + 8 * i)) (v r) ∈ recordFacts n a q kR v := fun i r h => by
    obtain ⟨h1, h2⟩ := reverse_get h
    have := savedFacts_mem v (heldRegs n) (q + 104) _ r h2
    rw [show q + 104 - 8 * ((heldRegs n).length - 1 - i + 1) = q + (104 - 8 * (heldRegs n).length) + 8 * i by omega] at this
    exact List.mem_append_left _ this
  have h1 : Fact.w64 (.stk (q + 104)) (a.codeBase.add kR) ∈ recordFacts n a q kR v :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨c0, d1, c2⟩ := itemsAt_append.mp hcode
  obtain ⟨c2, d3, -⟩ := itemsAt_append.mp c2
  refine ExecReach.trans (h3.optSub z _ rbp _ (backStep_zero n step) c0) fun s1 h4 => ?_
  have esp : (s0.cpu.gpr.set rbp (s0.cpu.gpr.get rbp - (backStep n step).toBitVec.signExtend 64)).get rsp = a.stackBase.add q :=
    (gprs_get_set_ne _ (by decide) _).trans hsp
  generalize hg1 : s0.cpu.gpr.set rbp (s0.cpu.gpr.get rbp - (backStep n step).toBitVec.signExtend 64) = g1 at h4 esp
  refine ExecReach.step (h4.addri z rsp (frameGap n) d1) fun s2 h5 => ?_
  rw [frameGap_sext, esp, show a.stackBase.add q + BitVec.ofNat 64 (104 - 8 * (heldRegs n).length) =
    a.stackBase.add (q + (104 - 8 * (heldRegs n).length)) from addr_add_add _ _ _] at h5
  refine ExecReach.trans (pops_run z v (heldRegs n).reverse _ _ _ _ h5 (fun h => rsp_not_held n (List.mem_reverse.mp h)) (gprs_get_set_self _ _ _) pops c2)
    fun s6 ⟨g6, h6, e1, e2⟩ => ?_
  have e104 : q + (104 - 8 * (heldRegs n).length) + 8 * (heldRegs n).reverse.length = q + 104 := by
    rw [List.length_reverse]; omega
  rw [e104] at e1
  refine ExecReach.step (h6.ret z (q + 104) kR h1 e1 hkR d3) fun s7 h7 =>
    ExecReach.refl ⟨_, h7.cast rfl rfl (fun _ hf => nomatch hf), ?_, fun r hr => ?_⟩
  · rw [gprs_get_set_self]
  · rw [gprs_get_set_ne _ (Ne.symm hr), e2 r hr]
    simp only [List.mem_reverse]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    rw [gprs_get_set_ne _ (Ne.symm hr), ← hg1]
    by_cases hb : r = rbp
    · rw [hb, gprs_get_set_self, ite_eq_left rfl]
    · rw [gprs_get_set_ne _ (Ne.symm hb), ite_eq_right hb]

/-- **Where a return leaves the host**: at a return address of the record's return pc, or, when the call came out of the middle of
    a block, behind the stepper's own pop tail with the return pc in the caller's frame. -/
def Back (a : X64Abi) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (pc kR : Nat) (s : State) : Prop :=
  ret pc (a.codeBase.add kR) ∨
  ∃ kT, thunk .mid (a.codeBase.add kT) ∧ kR = kT + (popTail .mid).flatten.length ∧
    load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 pc

/-- A run that wrote only below the frame and moved only scratch registers and the meter stands between the
    same slots, at its own offset and with its own debit. -/
theorem Between.below {k' p u : Nat} {m : Int} {s' : State} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (hp : s.cpu.gpr.get rsp = a.stackBase.add p) (hpD : p + 264 ≤ a.stackDepth) (hu : u ≤ p) (hc : CS a 0 u false s k' g F s')
    (hg : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ r15 → g.get r = s.cpu.gpr.get r)
    (hcu : g.get x64Cu = st.vm.cu.toBitVec - BitVec.ofInt 64 m) :
    Between prof a img ver cfg vmE bias ret thunk k' st m s' := by
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s := h.rel.2
  have z : RunIn prof a img u s := ⟨hwf, h.env himg, by omega⟩
  have hw := hc.wrote
  have he := hc.env z
  have hD := hwf.stackRoom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
  have hst := hwf.stack_lt
  obtain ⟨p1, p2, p3⟩ := hostParts_of_wrote hwf hpl (by omega) hi hw
  obtain ⟨e1, e2⟩ := entryFrame_of_wrote (ver := ver) (cfg := cfg) hwf (by omega) hw
    h.saved h.tables
  have ne : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ r15 →
      s'.cpu.gpr.get r = s.cpu.gpr.get r := fun r h1 h2 h3 h4 => by rw [hc.gpr]; exact hg r h1 h2 h3 h4
  refine ⟨⟨⟨⟨he.tf, h.rel.1.1.2.1, fun i => ?_⟩, by rw [hc.gpr]; exact hcu⟩, ?_⟩, hc.rip, he.loaded, e1,
    e2, h.depth, hc.df.trans h.df, hw.perm h.codeR, h.rodata⟩
  · rw [ne _ (hostReg_ne_rax i) (hostReg_ne_rcx i) (hostReg_ne_rdx i) (hostReg_ne_r15 i)]
    exact h.rel.1.1.2.2 i
  · refine ⟨(ne _ (by decide) (by decide) (by decide) (by decide)).trans hi.top, ?_, p1, p2, p3, he.ac,
      he.shstk, he.noAlias⟩
    rw [ne _ (by decide) (by decide) (by decide) (by decide)]
    refine hi.frames.congr (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by
      rw [X64Abi.frameBase_toNat hwf]; omega)
      (show a.frameBase.toNat + 56 ≤ 2 ^ 64 by rw [X64Abi.frameBase_toNat hwf]; omega)
      fun x hx1 _ => hw.frame.read x ?_
    rw [hp, addr_add_toNat _ _ (by omega)] at hx1
    rintro (hx | hx)
    · omega
    · exact absurd hx.1 (by decide)

/-- `Between.below` for a run that wrote nothing. -/
theorem Between.moved {k' : Nat} {m : Int} {s' : State} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (hc : CS a 0 0 false s k' g F s')
    (hg : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ r15 → g.get r = s.cpu.gpr.get r)
    (hcu : g.get x64Cu = st.vm.cu.toBitVec - BitVec.ofInt 64 m) :
    Between prof a img ver cfg vmE bias ret thunk k' st m s' :=
  have ⟨_, hp, hpD, _⟩ := h.sp hwf hroom
  h.below hwf hroom hpl himg hp hpD (Nat.zero_le _) hc hg hcu

/-- **What a return may count on that takes `n` registers from the frame**: the frame holds as many, and the others are as the caller
    left them. `FrameSaves.kept_of_nearly` has it for a run. -/
structure LeftAlone (thunk : CallKind → Addr → Prop) (bump : UInt64) (vm : VmState) (n : Nat) : Prop where
  holds : ∀ m x, thunk (.direct m vm.frames.back!.returnPc) x → n ≤ m
  kept  : ∀ k, k < 5 → n ≤ k → FrameSaves.savedOf vm.frames.back! k = FrameSaves.valOf bump vm k

/-- The host registers in the order frames hold them, and the guest values they stand for. -/
theorem savedVal_of {L : X64Site} {cf : CallFrame} {i : Nat} {r : X64Reg} (h : (heldRegs 5)[i]? = some r) :
    r ≠ rsp ∧ r ∈ heldRegs 5 ∧ ((i = 4 ∧ r = rbp) ∨ (i < 4 ∧ r ≠ rbp ∧ ∃ j : Fin 10, j.val = i + 6 ∧ r = hostReg j ∧
      savedVal L cf r = (FrameSaves.savedOf cf i).toBitVec)) := by
  match i, h with
  | 0, h => injection h with h; subst h; exact ⟨by decide, by decide, .inr ⟨by decide, by decide, ⟨6, by decide⟩, rfl, rfl, rfl⟩⟩
  | 1, h => injection h with h; subst h; exact ⟨by decide, by decide, .inr ⟨by decide, by decide, ⟨7, by decide⟩, rfl, rfl, rfl⟩⟩
  | 2, h => injection h with h; subst h; exact ⟨by decide, by decide, .inr ⟨by decide, by decide, ⟨8, by decide⟩, rfl, rfl, rfl⟩⟩
  | 3, h => injection h with h; subst h; exact ⟨by decide, by decide, .inr ⟨by decide, by decide, ⟨9, by decide⟩, rfl, rfl, rfl⟩⟩
  | 4, h => injection h with h; subst h; exact ⟨by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  | _ + 5, h => exact nomatch h

theorem backStep_lt : ∀ {n : Nat} (step : Int32), n < 5 → backStep n step = step
  | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl
  | _ + 5, _, h => by omega

/-- **The unwind + `ret` of a callee.** From between slots at the code that takes the frame off, with the unit of the `exit` paid and the guest call stack not empty,
    the host takes the frame off, has the caller's `r6..r9` and pinned frame pointer again, and returns directly to
    where the caller goes on, one guest frame shallower, with nothing of a block debit outstanding. Nothing is written. -/
theorem ret_returns {off : UInt32 → Nat} {n kX : Nat} {step : Int32} {s0 : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hsites : RetSites a img off ret thunk)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st 1 s0) (hfr : st.vm.frames.size > 0)
    (hstep : n < 5 → step.toBitVec.signExtend 64 = (callFrameBump ver cfg).toBitVec)
    (hleft : LeftAlone thunk (callFrameBump ver cfg) st.vm n) (hcode : ItemsAt img off kX (exitPopRetItems n step)) :
    ExecReach prof s0 (fun s => ∃ kR, Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
      Between prof a img ver cfg vmE bias ret thunk kR
        { vm := returnedVm st st.vm.frames.back! } 0 s ∧
      Wrote (Zone a 0 0 false) s0 s) := by
  obtain ⟨q, hsp, hq1, hq2, hH⟩ := h.sp hwf hroom
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have hD := hwf.stack_lt
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hd0 := h.depth
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd0
  obtain ⟨kd, p', hp', hcaller, hrec⟩ := framesMapped_top hi.frames hfr
  rw [hsp] at hp' hrec
  have hkb : kd.bytes = 112 := by cases kd <;> rfl
  have hp : p' = a.stackBase.add (q + 112) := by
    have e : a.stackBase.add (q + 112) = a.stackBase.add q + BitVec.ofNat 64 112 :=
      (addr_add_add _ _ _).symm
    rw [hkb] at hp'
    rw [e, hp', BitVec.sub_add_cancel]
  -- the caller's `rsp` is still below the entry frame
  have hq' : q + 112 + 264 ≤ a.stackDepth := by
    have hc := hcaller.offset_nat (show 112 * st.vm.frames.pop.size ≤ a.frameBase.toNat by
      rw [Array.size_pop, X64Abi.frameBase_toNat hwf]; omega)
    have h1 : p'.toNat ≤ a.frameBase.toNat := hc.1
    rw [hp, addr_add_toNat _ _ (by omega), X64Abi.frameBase_toNat hwf] at h1
    omega
  obtain ⟨hl1, hl2⟩ := hleft
  generalize st.vm.frames.back! = cf at hcaller hrec hl1 hl2 ⊢
  obtain ⟨kR, hR, hRlt⟩ : ∃ kR, load64 s0.proc.mm.mem ((a.stackBase.add q).add 104) = a.codeBase.add kR ∧ kR < img.size := by
    by_cases hk : kd = .mid
    · subst hk
      obtain ⟨kT, h1, h2, -⟩ := hsites.tail .mid _ hrec.thunk
      exact ⟨kT, h1, h2⟩
    · obtain ⟨kR, h1, h2⟩ := hsites.site _ _ (hrec.site hk)
      exact ⟨kR, h1, h2⟩
  have z : RunIn prof a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
  have hF : Held a s0.proc.mm.mem (recordFacts n a q kR (savedVal (a.site vmE bias ret thunk) cf)) := by
    have words : ∀ (l : List X64Reg) (o : Nat), o ≤ q + 104 →
        (∀ i r, l[i]? = some r → load64 s0.proc.mm.mem (a.stackBase.add (o - 8 * (i + 1))) = savedVal (a.site vmE bias ret thunk) cf r) →
        Held a s0.proc.mm.mem (savedFacts (savedVal (a.site vmE bias ret thunk) cf) o l) := by
      intro l
      induction l with
      | nil => exact fun _ _ _ _ hf => nomatch hf
      | cons x l ih =>
        intro o ho hl f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨show o - 8 + 8 ≤ _ by omega, hl 0 x rfl⟩
        · refine ih (o - 8) (by omega) (fun i r hi => ?_) f hf
          rw [show o - 8 - 8 * (i + 1) = o - 8 * (i + 1 + 1) by omega]
          exact hl (i + 1) r (by simpa using hi)
    intro f hf
    unfold recordFacts at hf
    rcases List.mem_append.mp hf with hf | hf
    · refine words _ _ (Nat.le_refl _) (fun i r hi => ?_) f hf
      have h1 := (List.getElem?_eq_some_iff.mp hi).1
      have h2 := heldRegs_length_le n
      have h3 : i < n := by rw [heldRegs_length] at h1; omega
      have hks : kd.saves[i]? = some r ∧ kd.top = 104 := by
        refine ⟨?_, by cases kd <;> rfl⟩
        rw [heldRegs_get n i h3] at hi
        cases kd with
        | direct m b =>
          have e := hrec.back m b rfl
          subst e
          have := hl1 m _ hrec.thunk
          exact (heldRegs_get m i (by omega)).trans hi
        | indirect => exact hi
        | mid => exact hi
      have := hrec.regs i r hks.1
      rw [hks.2] at this
      rwa [addr_add_add, show q + (104 - 8 * (i + 1)) = q + 104 - 8 * (i + 1) by omega] at this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      rw [addr_add_add] at hR
      exact ⟨show q + 104 + 8 ≤ _ by omega, hR⟩
  refine ExecReach.mono (ret_run z h.rip hsp hF hcode hRlt)
    fun s ⟨g', hc, hgsp, hgr⟩ => ⟨kR, ?_, ?_, hc.wrote⟩
  · by_cases hk : kd = .mid
    · subst hk
      refine .inr ⟨kR, hR ▸ hrec.thunk, by rfl, ?_⟩
      have e : s.cpu.gpr.get rsp = a.stackBase.add (q + 112) := by rw [hc.gpr]; exact hgsp
      rw [e, addr_add_add, show q + 112 + 16 = q + 128 by omega, zone_load hwf hc.wrote (Nat.zero_le _) (by omega)]
      have := hrec.mid rfl
      rwa [addr_add_add] at this
    · exact .inl (hR ▸ hrec.site hk)
  have hw := hc.wrote
  have he := hc.env z
  have hg := hc.gpr
  obtain ⟨p1, p2, p3⟩ := hostParts_of_wrote hwf hpl (by omega) hi hw
  obtain ⟨e1, e2⟩ := entryFrame_of_wrote (ver := ver) (cfg := cfg) hwf (by omega) hw
    h.saved h.tables
  have h11 := h.rel.1.1.2.1
  have r11 := returnedVm_size st cf h11
  have rg := returnedVm_getReg st cf h11
  have r10' : (returnedVm st cf).getReg 10 = cf.savedR10 := rg 10 (by decide)
  have hr := h.rel.1.1.2.2
  have back : ∀ (r : X64Reg), r ≠ rsp → r ∈ heldRegs 5 → g'.get r = savedVal (a.site vmE bias ret thunk) cf r := fun r h1 h2 => by
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp h2
    rw [hgr r h1]
    by_cases hin : i < n
    · rw [ite_eq_left (List.mem_of_getElem? ((heldRegs_get n i hin).trans hget))]
    · obtain ⟨-, -, hcase⟩ := savedVal_of (L := a.site vmE bias ret thunk) (cf := cf) hget
      have hi5 : i < 5 := (List.getElem?_eq_some_iff.mp hget).1
      have hnot : r ∉ heldRegs n := fun hm => by
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        have hjn := (List.getElem?_eq_some_iff.mp hj).1
        rw [heldRegs_length] at hjn
        rw [heldRegs_get n j (by omega)] at hj
        have hnd : (heldRegs 5).Nodup := by decide
        have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hget).1 hnd).mp (hget.trans hj.symm)
        omega
      rw [ite_eq_right hnot]
      have hk := hl2 i hi5 (by omega)
      rcases hcase with ⟨rfl, rfl⟩ | ⟨h4, hne, j, hj, rfl, hv⟩
      · rw [ite_eq_left rfl, backStep_lt step (by omega), hstep (by omega), hi.top]
        have hk : cf.savedR10 = st.vm.getReg 10 - callFrameBump ver cfg := hk
        show x64HostFrameTop _ _ _ - _ = x64HostFrameTop _ _ cf.savedR10
        have e : st.vm.getReg 10 = cf.savedR10 + callFrameBump ver cfg := by rw [hk, UInt64.sub_add_cancel]
        rw [e, hostFrameTop_add, BitVec.add_sub_cancel]
      · rw [ite_eq_right hne, hv, hk, hr j]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        obtain ⟨j, hjl⟩ := j
        rcases this with rfl | rfl | rfl | rfl <;> (dsimp only at hj; subst hj; rfl)
  have same : ∀ r, r ≠ rsp → r ∉ heldRegs 5 → g'.get r = s0.cpu.gpr.get r := fun r h1 h2 => by
    have hn : r ∉ heldRegs n := fun hm => by
      exact h2 (held_of hm)
    have hb : r ≠ rbp := fun e => h2 (by rw [e]; decide)
    rw [hgr r h1, ite_eq_right hn, ite_eq_right hb]
  refine ⟨⟨⟨⟨he.tf, r11, fun i => ?_⟩, ?_⟩, ?_⟩, hc.rip, he.loaded, e1, e2, ?_, hc.df.trans h.df,
    hw.perm h.codeR, h.rodata⟩
  · rw [hg]
    match i with
    | ⟨0, h0⟩ => exact (same Trjitt.Emit.X64Encoder.rbx (by decide) (by decide)).trans <| (hr ⟨0, h0⟩).trans (congrArg UInt64.toBitVec (rg 0 (by decide)).symm)
    | ⟨1, h0⟩ => exact (same Trjitt.Emit.X64Encoder.rdi (by decide) (by decide)).trans <| (hr ⟨1, h0⟩).trans (congrArg UInt64.toBitVec (rg 1 (by decide)).symm)
    | ⟨2, h0⟩ => exact (same Trjitt.Emit.X64Encoder.rsi (by decide) (by decide)).trans <| (hr ⟨2, h0⟩).trans (congrArg UInt64.toBitVec (rg 2 (by decide)).symm)
    | ⟨3, h0⟩ => exact (same Trjitt.Emit.X64Encoder.r8 (by decide) (by decide)).trans <| (hr ⟨3, h0⟩).trans (congrArg UInt64.toBitVec (rg 3 (by decide)).symm)
    | ⟨4, h0⟩ => exact (same Trjitt.Emit.X64Encoder.r9 (by decide) (by decide)).trans <| (hr ⟨4, h0⟩).trans (congrArg UInt64.toBitVec (rg 4 (by decide)).symm)
    | ⟨5, h0⟩ => exact (same Trjitt.Emit.X64Encoder.r10 (by decide) (by decide)).trans <| (hr ⟨5, h0⟩).trans (congrArg UInt64.toBitVec (rg 5 (by decide)).symm)
    | ⟨6, h0⟩ => exact (back Trjitt.Emit.X64Encoder.r11 (by decide) (by decide)).trans (congrArg UInt64.toBitVec (rg 6 (by decide)).symm)
    | ⟨7, h0⟩ => exact (back Trjitt.Emit.X64Encoder.r12 (by decide) (by decide)).trans (congrArg UInt64.toBitVec (rg 7 (by decide)).symm)
    | ⟨8, h0⟩ => exact (back Trjitt.Emit.X64Encoder.r13 (by decide) (by decide)).trans (congrArg UInt64.toBitVec (rg 8 (by decide)).symm)
    | ⟨9, h0⟩ => exact (back Trjitt.Emit.X64Encoder.r14 (by decide) (by decide)).trans (congrArg UInt64.toBitVec (rg 9 (by decide)).symm)
  · rw [hg]
    refine (same x64Cu (by decide) (by decide)).trans ?_
    show s0.cpu.gpr.get x64Cu = (st.vm.cu - 1).toBitVec - BitVec.ofInt 64 0
    rw [h.rel.1.2]
    simp
  · show X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames.pop
      ((returnedVm st cf).getReg 10) s
    rw [r10']
    refine ⟨by rw [hg]; exact back rbp (by decide) (by decide), ?_, p1, p2, p3, he.ac, he.shstk, he.noAlias⟩
    have hrsp : s.cpu.gpr.get rsp = p' := by rw [hg, hp]; exact hgsp
    rw [hrsp]
    refine hcaller.congr (show 112 * st.vm.frames.pop.size ≤ a.frameBase.toNat by
      rw [Array.size_pop, X64Abi.frameBase_toNat hwf]; omega)
      (show a.frameBase.toNat + 56 ≤ 2 ^ 64 by rw [X64Abi.frameBase_toNat hwf]; omega)
      fun x _ _ => hw.frame.read x ?_
    rintro (hx | hx)
    · omega
    · exact absurd hx.1 (by decide)
  · show st.vm.frames.pop.size ≤ _
    rw [Array.size_pop]; omega

/-- **`exit` where the call stack is not empty**: refund the block's debit, take the frame off and return. -/
theorem exitInner_returns {off : UInt32 → Nat} {n kX : Nat} {refund : Int} {step : Int32} {s0 : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hrefund : refund.natAbs < 2 ^ 31)
    (hsites : RetSites a img off ret thunk)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st (refund + 1) s0)
    (hfr : st.vm.frames.size > 0) (hstep : n < 5 → step.toBitVec.signExtend 64 = (callFrameBump ver cfg).toBitVec)
    (hleft : LeftAlone thunk (callFrameBump ver cfg) st.vm n) (hcode : ItemsAt img off kX (exitInnerItems n step refund)) :
    ExecReach prof s0 (fun s => ∃ kR, Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
      Between prof a img ver cfg vmE bias ret thunk kR
        { vm := returnedVm st st.vm.frames.back! } 0 s ∧
      Wrote (Zone a 0 0 false) s0 s) := by
  have z : RunIn prof a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
  obtain ⟨c4, c5⟩ := itemsAt_append.mp hcode
  have h2 := CS.start (lo := 0) (c := false) (F := []) z h.rip (fun _ hf => nomatch hf)
  refine ExecReach.trans (h2.optAdd z _ x64Cu _ (optRefund_zero refund) c4) fun s3 h3 => ?_
  rw [sext_ofInt refund hrefund] at h3
  have hB := h.moved (m := 1) hwf hroom hpl himg h3 (fun r _ _ _ h15 => gprs_get_set_ne _ (Ne.symm h15) _) (by
      rw [show (Gprs.get _ x64Cu) = _ from gprs_get_set_self _ _ _]
      rw [h.rel.1.2, BitVec.ofInt_add, BitVec.add_comm (BitVec.ofInt 64 refund), ← BitVec.sub_sub, BitVec.sub_add_cancel])
  exact (ret_returns hwf hroom hpl himg hsites hB hfr hstep hleft c5).mono fun s ⟨kR, r1, r2, r3⟩ =>
    ⟨kR, r1, r2, h3.wrote.trans r3⟩

/-- **`exit` at depth > 0** where it may be the last one: the test of the call depth goes on. -/
theorem exit_returns {off : UInt32 → Nat} {n kX : Nat} {refund : Int} {step : Int32} {exitTop : UInt32} {s0 : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hrefund : refund.natAbs < 2 ^ 31)
    (hsites : RetSites a img off ret thunk)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st (refund + 1) s0)
    (hfr : st.vm.frames.size > 0) (hstep : n < 5 → step.toBitVec.signExtend 64 = (callFrameBump ver cfg).toBitVec)
    (hleft : LeftAlone thunk (callFrameBump ver cfg) st.vm n)
    (hcode : ItemsAt img off kX (exitNestedItems n step refund exitTop)) (htop : off exitTop < img.size) :
    ExecReach prof s0 (fun s => ∃ kR, Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
      Between prof a img ver cfg vmE bias ret thunk kR
        { vm := returnedVm st st.vm.frames.back! } 0 s ∧
      Wrote (Zone a 0 0 false) s0 s) := by
  obtain ⟨q, hsp, hq1, hq2, hH⟩ := h.sp hwf hroom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hD := hwf.stack_lt
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
  have z : RunIn prof a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
  have hd : ¬ BitVec.ofNat 64 st.vm.frames.size = 0#64 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have h0 : (0#64).toNat = 0 := rfl
    omega
  obtain ⟨c1, c4⟩ := itemsAt_append.mp hcode
  simp only [exitTest, ItemsAt] at c1
  obtain ⟨c1, c2, c3, -⟩ := c1
  have h0 := CS.start (lo := 0) (c := false) z h.rip hH
  krun h0.load z rax rsp 40 (.stk (q + 40)) (BitVec.ofNat 64 st.vm.frames.size) (by unfold callerHeader; kmem)
    (ea_stk (d := 40) hsp (by decide +kernel) (by omega)) c1 => s1 h1
  kruns ExecReach.of_steps (h1.testJe_f z rax (off exitTop) htop c2 c3 hd) => s2 h2
  replace h2 := h2.cast (k' := kX + itemsLen (exitTest exitTop)) (by unfold exitTest; klen) rfl (fun _ hf => hf)
  have hB := h.moved (m := refund + 1) hwf hroom hpl himg h2 (fun r h1 _ _ _ => gprs_get_set_ne _ (Ne.symm h1) _) h.rel.1.2
  exact (exitInner_returns hwf hroom hpl himg hrefund hsites hB hfr hstep hleft c4).mono fun s ⟨kR, r1, r2, r3⟩ =>
    ⟨kR, r1, r2, h2.wrote.trans r3⟩

/-- The call site takes its block's outstanding debit again and goes on at the next slot. -/
theorem Between.debit {off : UInt32 → Nat} {kR : Nat} {refund : Int} (hwf : AbiWf a)
    (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31)
    (h : Between prof a img ver cfg vmE bias ret thunk kR st 0 s)
    (hcode : ItemsAt img off kR (callBackItems refund)) :
    ExecReach prof s (fun s' =>
      Between prof a img ver cfg vmE bias ret thunk (kR + itemsLen (callBackItems refund)) st
        refund s' ∧ Wrote (Zone a 0 0 false) s s') := by
  have z : RunIn prof a img 0 s := ⟨hwf, h.env himg, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z h.rip (fun _ hf => nomatch hf)
  refine ExecReach.mono (h0.optSub z _ x64Cu _ (optRefund_zero refund) hcode) fun s' hc => ?_
  rw [sext_ofInt refund hrefund] at hc
  refine ⟨h.moved hwf hroom hpl himg hc (fun r _ _ _ h15 => gprs_get_set_ne _ (Ne.symm h15) _) ?_,
    hc.wrote⟩
  rw [gprs_get_set_self, h.rel.1.2]
  simp

end

#trjitt_verify_axioms guest_exit_nested
#trjitt_verify_axioms returnedVm_getReg
#trjitt_verify_axioms ret_run
#trjitt_verify_axioms ret_returns
#trjitt_verify_axioms exit_returns
#trjitt_verify_axioms Between.below
#trjitt_verify_axioms Between.moved
#trjitt_verify_axioms Between.debit

end Trjitt.Backend.X64OpSimCall
