import Trjitt.Backend.X64CallDirect
import Trjitt.Backend.CalleeSavesRun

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
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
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

/-- `exit` in a program with internal calls: test the call depth, refund, return. -/
def exitNestedItems (refund : Nat) (exitTop : UInt32) : List Item :=
  [.ins (mov64rm rax rsp 40), .ins (test64rr rax rax), .rel [0x0F#8, 0x84#8] exitTop] ++
    (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++
      [.ins Trjitt.Emit.X64Encoder.ret])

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
  {k n : Nat} {st : PackedIrState} {s : State}

/-- The words a return reads. -/
def recordFacts (a : X64Abi) (kd : CallKind) (q kT kR : Nat) (v : X64Reg → BitVec 64) : List Fact :=
  .w64 (.stk q) (a.codeBase.add kT) :: savedFacts v (q + kd.top) kd.saves ++
    (match kd with | .direct .. => [.w64 (.stk (q + 104)) (a.codeBase.add kR)] | _ => [])

theorem reverse_get {α : Type} {l : List α} {i : Nat} {r : α} (h : l.reverse[i]? = some r) : i < l.length ∧ l[l.length - 1 - i]? = some r := by
  have h1 : i < l.length := by have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  exact ⟨h1, by rw [← h, List.getElem?_reverse h1]⟩

/-- **The `ret` out of a callee, host side**, for each kind of call record: the pop tail restores what the call saved and leaves
    everything else, and `rsp` is above the record. -/
theorem ret_run {off : UInt32 → Nat} {q kX kT kR : Nat} {kd : CallKind} {s0 : State} {v : X64Reg → BitVec 64}
    (z : RunIn prof a img 0 s0) (hrip : s0.cpu.rip = a.codeBase.add kX)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add q)
    (hF : Held a s0.proc.mm.mem (recordFacts a kd q kT kR v))
    (hret : CodeBuf.SliceAt img kX (Trjitt.Emit.X64Encoder.ret.map byteToU8))
    (htail : ItemsAt img off kT (popItems kd)) (hkT : kT < img.size) (hkR : (∃ s p, kd = .direct s p) → kR < img.size)
    (hres : (∀ s p, kd ≠ .direct s p) → kR = kT + (popTail kd).flatten.length) :
    ExecReach prof s0 (fun s => ∃ g', CS a 0 0 false s0 kR g' [] s ∧ g'.get rsp = a.stackBase.add (q + kd.bytes) ∧
      ∀ r, r ≠ rsp → g'.get r = if r ∈ kd.saves then v r else s0.cpu.gpr.get r) := by
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add q := hsp
  have h3 := CS.start (lo := 0) (c := false) z hrip hF
  have hl := kd.saves_length
  have ht := kd.top_eq.1
  -- the tail pops the saved registers from the lowest one up
  have pops : ∀ i r, kd.saves.reverse[i]? = some r →
      Fact.w64 (.stk (q + kd.top - 8 * kd.saves.length + 8 * i)) (v r) ∈ recordFacts a kd q kT kR v := fun i r h => by
    obtain ⟨h1, h2⟩ := reverse_get h
    have := savedFacts_mem v kd.saves (q + kd.top) _ r h2
    rw [show q + kd.top - 8 * (kd.saves.length - 1 - i + 1) = q + kd.top - 8 * kd.saves.length + 8 * i by omega] at this
    exact List.mem_append_left _ (List.mem_cons_of_mem _ this)
  have hns : rsp ∉ kd.saves.reverse := by
    rw [List.mem_reverse]
    cases kd with
    | direct m p => exact (savedRegs_spec m).2
    | _ => decide
  have h0 : Fact.w64 (.stk q) (a.codeBase.add kT) ∈ recordFacts a kd q kT kR v := List.mem_append_left _ List.mem_cons_self
  krun h3.ret z q kT h0 hsp' hkT hret => s4 h4
  cases kd with
  | direct m p =>
    have h1 : Fact.w64 (.stk (q + 104)) (a.codeBase.add kR) ∈ recordFacts a (.direct m p) q kT kR v := List.mem_append_right _ List.mem_cons_self
    simp only [CallKind.saves, CallKind.top] at pops hns hl
    simp only [popItems, popTail, List.map_cons, List.map_append, List.map_nil, List.map_map] at htail
    obtain ⟨d1, d2⟩ := htail
    obtain ⟨d2, d3, -⟩ := itemsAt_append.mp d2
    krun h4.addri z rsp (saveGap m) d1 => s5 h5
    rw [saveGap_sext, show a.stackBase.add (q + 8) + BitVec.ofNat 64 (96 - 8 * (savedRegs m).length) = a.stackBase.add (q + 104 - 8 * (savedRegs m).length) by
      refine (addr_add_add a.stackBase (q + 8) _).trans (congrArg _ ?_); omega] at h5
    refine ExecReach.trans (pops_run z v _ _ _ _ _ h5 hns rfl pops d2) fun s6 ⟨g6, h6, e1, e2⟩ => ?_
    rw [List.length_reverse, show q + 104 - 8 * (savedRegs m).length + 8 * (savedRegs m).length = q + 104 by omega] at e1
    refine ExecReach.step (h6.ret z (q + 104) kR h1 e1 (hkR ⟨m, p, rfl⟩) d3) fun s7 h7 => ExecReach.refl ⟨_, h7.cast rfl rfl (fun _ hf => nomatch hf), ?_, fun r hr => ?_⟩
    · rw [gprs_get_set_self]; rfl
    · rw [gprs_get_set_ne _ (Ne.symm hr), e2 r hr]
      simp only [List.mem_reverse, CallKind.saves]
      exact ite_congr rfl (fun _ => rfl) fun _ => (gprs_get_set_ne _ (Ne.symm hr) _).trans (gprs_get_set_ne _ (Ne.symm hr) _)
  | indirect | mid =>
    obtain rfl := hres (fun _ _ h => nomatch h)
    have e48 : (48 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 48 := by decide +kernel
    simp only [popItems, popTail, List.map_cons, List.map_nil] at htail
    obtain ⟨d1, d2⟩ := htail
    krun h4.addri z rsp 48 d1 => s5 h5
    rw [e48, show a.stackBase.add (q + 8) + BitVec.ofNat 64 48 = a.stackBase.add (q + 56) from addr_add_add _ _ _] at h5
    refine ExecReach.trans (pops_run z v [rbp, r14, r13, r12, r11] _ _ _ _ h5 hns rfl pops d2) fun s6 ⟨g6, h6, e1, e2⟩ =>
      ExecReach.refl ⟨g6, h6.cast ?_ rfl (fun _ hf => nomatch hf), e1, fun r hr => ?_⟩
    · simp only [popTail, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil, itemsLen, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Item.len]
      omega
    · rw [e2 r hr]
      show (if r ∈ [r11, r12, r13, r14, rbp].reverse then _ else _) = if r ∈ [r11, r12, r13, r14, rbp] then _ else _
      simp only [List.mem_reverse]
      exact ite_congr rfl (fun _ => rfl) fun _ => (gprs_get_set_ne _ (Ne.symm hr) _).trans (gprs_get_set_ne _ (Ne.symm hr) _)

/-- **Where a return leaves the host**: at a return address of the record's return pc, or, when the call came out of the middle of
    a block, behind the stepper's own pop tail with the return pc in the caller's frame. -/
def Back (a : X64Abi) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (pc kR : Nat) (s : State) : Prop :=
  ret pc (a.codeBase.add kR) ∨
  ∃ kT, thunk .mid (a.codeBase.add kT) ∧ kR = kT + (popTail .mid).flatten.length ∧
    load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 pc

/-- A run that wrote only below the frame and moved only scratch registers and the meter stands between the
    same slots, at its own offset and with its own debit. -/
theorem Between.below {k' m p u : Nat} {s' : State} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (hp : s.cpu.gpr.get rsp = a.stackBase.add p) (hpD : p + 264 ≤ a.stackDepth) (hu : u ≤ p) (hc : CS a 0 u false s k' g F s')
    (hg : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ r15 → g.get r = s.cpu.gpr.get r)
    (hcu : g.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 m) :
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
  obtain ⟨e1, e2⟩ := entryFrame_of_wrote (ver := ver) (cfg := cfg) (vmE := vmE) hwf (by omega) hw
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
theorem Between.moved {k' m : Nat} {s' : State} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    (hc : CS a 0 0 false s k' g F s')
    (hg : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ r15 → g.get r = s.cpu.gpr.get r)
    (hcu : g.get x64Cu = st.vm.cu.toBitVec - BitVec.ofNat 64 m) :
    Between prof a img ver cfg vmE bias ret thunk k' st m s' :=
  have ⟨_, hp, hpD, _⟩ := h.sp hwf hroom
  h.below hwf hroom hpl himg hp hpD (Nat.zero_le _) hc hg hcu

/-- **What a direct call did not save, its callee left alone.** `m` is what the thunk at a return address of the innermost call saved.
    `CalleeSaves.kept_of_runs` proves it of the thunks the driver writes. -/
def LeftAlone (thunk : CallKind → Addr → Prop) (vm : VmState) : Prop :=
  ∀ m x, thunk (.direct m vm.frames.back!.returnPc) x → ∀ k, k < 5 → CalleeSaves.hit m k = false →
    CalleeSaves.savedOf vm.frames.back! k = CalleeSaves.regsOf vm k

/-- **The `ret` of a callee.** From between slots at a `ret`, with the unit of the `exit` paid and the guest call stack not empty,
    the host returns into the pop tail its call left, restores the caller's `r6..r9` and pinned frame pointer, and stands where
    the caller goes on, one guest frame shallower, with nothing of a block debit outstanding. Nothing is written. -/
theorem ret_returns {off : UInt32 → Nat} {kX : Nat} {s0 : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hsites : RetSites a img off ret thunk)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st 1 s0) (hfr : st.vm.frames.size > 0)
    (hleft : LeftAlone thunk st.vm)
    (hcode : CodeBuf.SliceAt img kX (Trjitt.Emit.X64Encoder.ret.map byteToU8)) :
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
  have hp : p' = a.stackBase.add (q + kd.bytes) := by
    have e : a.stackBase.add (q + kd.bytes) = a.stackBase.add q + BitVec.ofNat 64 kd.bytes :=
      (addr_add_add _ _ _).symm
    rw [e, hp', BitVec.sub_add_cancel]
  have hkb := kd.le_bytes
  have htb := kd.top_eq
  -- the caller's `rsp` is still below the entry frame
  have hq' : q + kd.bytes + 264 ≤ a.stackDepth := by
    have hc := hcaller.offset_nat (show 112 * st.vm.frames.pop.size ≤ a.frameBase.toNat by
      rw [Array.size_pop, X64Abi.frameBase_toNat hwf]; omega)
    have h1 : p'.toNat ≤ a.frameBase.toNat := hc.1
    have := kd.bytes_le
    rw [hp, addr_add_toNat _ _ (by omega), X64Abi.frameBase_toNat hwf] at h1
    omega
  unfold LeftAlone at hleft
  generalize st.vm.frames.back! = cf at hcaller hrec hleft ⊢
  obtain ⟨kT, hT, hTlt, htail⟩ := hsites.tail kd _ hrec.thunk
  obtain ⟨kR, hR, hRlt, hres⟩ : ∃ kR, kd.resume s0.proc.mm.mem (a.stackBase.add q) = a.codeBase.add kR ∧
      ((∃ s p, kd = .direct s p) → kR < img.size) ∧ ((∀ s p, kd ≠ .direct s p) → kR = kT + (popTail kd).flatten.length) := by
    cases kd with
    | direct =>
      obtain ⟨kR, h1, h2⟩ := hsites.site _ _ (hrec.site (fun h => nomatch h))
      exact ⟨kR, h1, fun _ => h2, fun hx => absurd rfl (hx _ _)⟩
    | indirect | mid =>
      refine ⟨_, ?_, fun ⟨_, _, hx⟩ => (by cases hx), fun _ => rfl⟩
      show (load64 s0.proc.mm.mem (a.stackBase.add q)).add _ = _
      rw [hT]; exact addr_add_add _ _ _
  have z : RunIn prof a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
  have w : ∀ d v, q + d + 8 ≤ a.stackDepth + 8 →
      load64 s0.proc.mm.mem ((a.stackBase.add q).add d) = v →
      (Fact.w64 (.stk (q + d)) v).loc.Fits a 8 ∧
        (Fact.w64 (.stk (q + d)) v).Holds a s0.proc.mm.mem := by
    intro d v hd' hv
    rw [addr_add_add] at hv
    exact ⟨hd', hv⟩
  have hF : Held a s0.proc.mm.mem (recordFacts a kd q kT kR (savedVal (a.site vmE bias ret thunk) cf)) := by
    have words : ∀ (l : List X64Reg) (o : Nat), o ≤ q + kd.top →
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
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨show q + 8 ≤ _ by omega, hT⟩
      · refine words _ _ (Nat.le_refl _) (fun i r hi => ?_) f hf
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        have h2 := kd.saves_length
        have h3 := htb.1
        have := hrec.regs i r hi
        rwa [addr_add_add, show q + (kd.top - 8 * (i + 1)) = q + kd.top - 8 * (i + 1) by omega] at this
    · cases kd with
      | direct m p =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        exact w 104 _ (by show q + 104 + 8 ≤ _; have : q + 112 + 264 ≤ a.stackDepth := hq'; omega) hR
      | indirect | mid => exact nomatch hf
  refine ExecReach.mono (ret_run z h.rip hsp hF hcode htail hTlt hRlt hres)
    fun s ⟨g', hc, hgsp, hgr⟩ => ⟨kR, ?_, ?_, hc.wrote⟩
  · by_cases hk : kd = .mid
    · subst hk
      refine .inr ⟨kT, hT ▸ hrec.thunk, hres (fun _ _ h => nomatch h), ?_⟩
      have e : s.cpu.gpr.get rsp = a.stackBase.add (q + 96) := by rw [hc.gpr]; exact hgsp
      rw [e, addr_add_add, show q + 96 + 16 = q + 112 by omega, zone_load hwf hc.wrote (Nat.zero_le _) (by
        have : CallKind.bytes .mid = 96 := rfl
        omega)]
      have := hrec.mid rfl
      rwa [addr_add_add] at this
    · exact .inl (hR ▸ hrec.site hk)
  have hw := hc.wrote
  have he := hc.env z
  have hg := hc.gpr
  obtain ⟨p1, p2, p3⟩ := hostParts_of_wrote hwf hpl (by omega) hi hw
  obtain ⟨e1, e2⟩ := entryFrame_of_wrote (ver := ver) (cfg := cfg) (vmE := vmE) hwf (by omega) hw
    h.saved h.tables
  have h11 := h.rel.1.1.2.1
  have r11 := returnedVm_size st cf h11
  have rg := returnedVm_getReg st cf h11
  have r10' : (returnedVm st cf).getReg 10 = cf.savedR10 := rg 10 (by decide)
  have hr := h.rel.1.1.2.2
  -- a register is popped, or the callee left it alone
  have back : ∀ (k : Nat) (r : X64Reg) (hk : (k, r) ∈ [(0, Trjitt.Emit.X64Encoder.r11), (1, r12), (2, r13), (3, r14), (4, rbp)]) (x : BitVec 64),
      savedVal (a.site vmE bias ret thunk) cf r = x →
      (CalleeSaves.savedOf cf k = CalleeSaves.regsOf st.vm k → s0.cpu.gpr.get r = x) → g'.get r = x := by
    intro k r hk x hx hy
    have hne : r ≠ rsp := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
      rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    rw [hgr r hne]
    split
    · exact hx
    · rename_i hn
      cases kd with
      | direct m p =>
        have hp := hrec.back m p rfl
        subst hp
        refine hy (hleft m _ hrec.thunk k ?_ ?_)
        · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
          omega
        · cases hh : CalleeSaves.hit m k with
          | false => rfl
          | true => exact absurd (show r ∈ savedRegs m from List.mem_filterMap.mpr ⟨(k, r), hk, by
              show (if CalleeSaves.hit m k then some r else none) = some r
              rw [hh]; rfl⟩) hn
      | indirect | mid =>
        refine absurd ?_ hn
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
        rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have same : ∀ r, r ≠ rsp → r ∉ [Trjitt.Emit.X64Encoder.r11, r12, r13, r14, rbp] → g'.get r = s0.cpu.gpr.get r := fun r h1 h2 => by
    rw [hgr r h1, ite_eq_right fun hm => h2 ?_]
    cases kd with
    | direct m p =>
      obtain ⟨x, hx, hy⟩ := List.mem_filterMap.mp hm
      split at hy
      · injection hy with hy; subst hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
      · cases hy
    | indirect | mid => exact hm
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
    | ⟨6, h0⟩ => exact (back 0 Trjitt.Emit.X64Encoder.r11 (by decide) cf.savedR6.toBitVec rfl fun e => (hr ⟨6, h0⟩).trans (congrArg UInt64.toBitVec e.symm)).trans (congrArg UInt64.toBitVec (rg 6 (by decide)).symm)
    | ⟨7, h0⟩ => exact (back 1 Trjitt.Emit.X64Encoder.r12 (by decide) cf.savedR7.toBitVec rfl fun e => (hr ⟨7, h0⟩).trans (congrArg UInt64.toBitVec e.symm)).trans (congrArg UInt64.toBitVec (rg 7 (by decide)).symm)
    | ⟨8, h0⟩ => exact (back 2 Trjitt.Emit.X64Encoder.r13 (by decide) cf.savedR8.toBitVec rfl fun e => (hr ⟨8, h0⟩).trans (congrArg UInt64.toBitVec e.symm)).trans (congrArg UInt64.toBitVec (rg 8 (by decide)).symm)
    | ⟨9, h0⟩ => exact (back 3 Trjitt.Emit.X64Encoder.r14 (by decide) cf.savedR9.toBitVec rfl fun e => (hr ⟨9, h0⟩).trans (congrArg UInt64.toBitVec e.symm)).trans (congrArg UInt64.toBitVec (rg 9 (by decide)).symm)
  · rw [hg]
    refine (same x64Cu (by decide) (by decide)).trans ?_
    show s0.cpu.gpr.get x64Cu = (st.vm.cu - 1).toBitVec - BitVec.ofNat 64 0
    rw [h.rel.1.2]
    simp
  · show X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames.pop
      ((returnedVm st cf).getReg 10) s
    rw [r10']
    refine ⟨by rw [hg]; exact back 4 rbp (by decide) _ rfl fun e => hi.top.trans (congrArg _ (show st.vm.getReg 10 = cf.savedR10 from e.symm)), ?_, p1, p2, p3, he.ac, he.shstk, he.noAlias⟩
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

/-- **`exit` at depth > 0**: test the call depth, refund the block's debit, return. -/
theorem exit_returns {off : UInt32 → Nat} {kX refund : Nat} {exitTop : UInt32} {s0 : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hrefund : refund < 2 ^ 31)
    (hsites : RetSites a img off ret thunk)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st (refund + 1) s0)
    (hfr : st.vm.frames.size > 0)
    (hleft : LeftAlone thunk st.vm)
    (hcode : ItemsAt img off kX (exitNestedItems refund exitTop)) (htop : off exitTop < img.size) :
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
  obtain ⟨c4, c5⟩ := itemsAt_append.mp c4
  simp only [ItemsAt] at c1
  obtain ⟨c1, c2, c3, -⟩ := c1
  obtain ⟨c5, -⟩ := c5
  have h0 := CS.start (lo := 0) (c := false) z h.rip hH
  krun h0.load z rax rsp 40 (.stk (q + 40)) (BitVec.ofNat 64 st.vm.frames.size) (by unfold callerHeader; kmem)
    (ea_stk (d := 40) hsp (by decide +kernel) (by omega)) c1 => s1 h1
  kruns ExecReach.of_steps (h1.testJe_f z rax (off exitTop) htop c2 c3 hd) => s2 h2
  replace h2 := h2.cast (k' := kX + itemsLen
    [.ins (mov64rm rax rsp 40), .ins (test64rr rax rax), .rel [0x0F#8, 0x84#8] exitTop])
    (by klen) rfl (fun _ hf => hf)
  kruns h2.optAdd z _ x64Cu _ (optRefund_zero refund) c4 => s3 h3
  rw [sext_ofInt_nat refund hrefund] at h3
  have hB := h.moved (m := 1) hwf hroom hpl himg h3
    (fun r h1 _ _ h15 => (gprs_get_set_ne _ (Ne.symm h15) _).trans (gprs_get_set_ne _ (Ne.symm h1) _)) (by
      show s0.cpu.gpr.get x64Cu + BitVec.ofNat 64 refund = _
      rw [h.rel.1.2, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 refund), ← BitVec.sub_sub, BitVec.sub_add_cancel])
  exact (ret_returns hwf hroom hpl himg hsites hB hfr hleft c5).mono fun s ⟨kR, r1, r2, r3⟩ =>
    ⟨kR, r1, r2, h3.wrote.trans r3⟩

/-- The call site takes its block's outstanding debit again and goes on at the next slot. -/
theorem Between.debit {off : UInt32 → Nat} {kR refund : Nat} (hwf : AbiWf a)
    (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31)
    (h : Between prof a img ver cfg vmE bias ret thunk kR st 0 s)
    (hcode : ItemsAt img off kR (callBackItems refund)) :
    ExecReach prof s (fun s' =>
      Between prof a img ver cfg vmE bias ret thunk (kR + itemsLen (callBackItems refund)) st
        refund s' ∧ Wrote (Zone a 0 0 false) s s') := by
  have z : RunIn prof a img 0 s := ⟨hwf, h.env himg, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z h.rip (fun _ hf => nomatch hf)
  refine ExecReach.mono (h0.optSub z _ x64Cu _ (optRefund_zero refund) hcode) fun s' hc => ?_
  rw [sext_ofInt_nat refund hrefund] at hc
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
