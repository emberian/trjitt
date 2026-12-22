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
def recordFacts (a : X64Abi) (kd : CallKind) (q kT kR : Nat) (top r6 r7 r8 r9 : BitVec 64) : List Fact :=
  [.w64 (.stk q) (a.codeBase.add kT), .w64 (.stk (q + kd.save)) top,
   .w64 (.stk (q + (kd.save + 8))) r9, .w64 (.stk (q + (kd.save + 16))) r8,
   .w64 (.stk (q + (kd.save + 24))) r7, .w64 (.stk (q + (kd.save + 32))) r6] ++
    (match kd with | .direct => [.w64 (.stk (q + 104)) (a.codeBase.add kR)] | _ => [])

/-- **The `ret` out of a callee, host side**, for each kind of call record: the pop tail restores the caller's `r6..r9` and
    `rbp`, and leaves `rsp` above the record. -/
theorem ret_run {off : UInt32 → Nat} {q kX kT kR : Nat} {kd : CallKind} {s0 : State} {top r6 r7 r8 r9 : BitVec 64}
    (z : RunIn prof a img 0 s0) (hrip : s0.cpu.rip = a.codeBase.add kX)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add q)
    (hF : Held a s0.proc.mm.mem (recordFacts a kd q kT kR top r6 r7 r8 r9))
    (hret : CodeBuf.SliceAt img kX (Trjitt.Emit.X64Encoder.ret.map byteToU8))
    (htail : ItemsAt img off kT (popItems kd)) (hkT : kT < img.size) (hkR : kd = .direct → kR < img.size)
    (hres : kd ≠ .direct → kR = kT + (popTail kd).flatten.length) :
    ExecReach prof s0 (CS a 0 0 false s0 kR
      { s0.cpu.gpr with rbp := top, r14 := r9, r13 := r8, r12 := r7, r11 := r6, rsp := a.stackBase.add (q + kd.bytes) }
      []) := by
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add q := hsp
  have e56 : (56 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 56 := by decide +kernel
  have e48 : (48 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 48 := by decide +kernel
  have h3 := CS.start (lo := 0) (c := false) z hrip hF
  unfold recordFacts at h3
  cases kd with
  | direct =>
    simp only [CallKind.save, List.cons_append, List.nil_append] at h3
    simp only [popItems, popTail, List.map_cons, List.map_nil, ItemsAt] at htail
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, -⟩ := htail
    krun h3.ret z q kT (by kmem) hsp' hkT hret => s4 h4
    krun h4.addri z rsp 56 d1 => s5 h5
    have esp : a.stackBase.add (q + 8) + (56 : Int32).toBitVec.signExtend 64 =
        a.stackBase.add (q + 64) := by
      rw [e56]; exact addr_add_add _ _ _
    rw [esp] at h5
    krun h5.pop z rbp (q + 64) top (by kmem) rfl d2 => s6 h6
    krun h6.pop z r14 (q + (64 + 8)) r9 (by kmem) rfl d3 => s7 h7
    krun h7.pop z r13 (q + (64 + 16)) r8 (by kmem) rfl d4 => s8 h8
    krun h8.pop z r12 (q + (64 + 24)) r7 (by kmem) rfl d5 => s9 h9
    krun h9.pop z r11 (q + (64 + 32)) r6 (by kmem) rfl d6 => s10 h10
    krun h10.ret z (q + 104) kR (by kmem) rfl (hkR rfl) d7 => s11 h11
    exact ExecReach.refl (h11.cast rfl rfl (fun _ hf => nomatch hf))
  | indirect | mid =>
    obtain rfl := hres (by decide)
    simp only [CallKind.save, List.cons_append, List.nil_append] at h3
    simp only [popItems, popTail, List.map_cons, List.map_nil, ItemsAt] at htail
    obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := htail
    krun h3.ret z q kT (by kmem) hsp' hkT hret => s4 h4
    krun h4.addri z rsp 48 d1 => s5 h5
    have esp : a.stackBase.add (q + 8) + (48 : Int32).toBitVec.signExtend 64 =
        a.stackBase.add (q + 56) := by
      rw [e48]; exact addr_add_add _ _ _
    rw [esp] at h5
    krun h5.pop z rbp (q + 56) top (by kmem) rfl d2 => s6 h6
    krun h6.pop z r14 (q + (56 + 8)) r9 (by kmem) rfl d3 => s7 h7
    krun h7.pop z r13 (q + (56 + 16)) r8 (by kmem) rfl d4 => s8 h8
    krun h8.pop z r12 (q + (56 + 24)) r7 (by kmem) rfl d5 => s9 h9
    krun h9.pop z r11 (q + (56 + 32)) r6 (by kmem) rfl d6 => s10 h10
    refine ExecReach.refl (h10.cast ?_ rfl (fun _ hf => nomatch hf))
    simp only [popTail, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil]
    omega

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

/-- **The `ret` of a callee.** From between slots at a `ret`, with the unit of the `exit` paid and the guest call stack not empty,
    the host returns into the pop tail its call left, restores the caller's `r6..r9` and pinned frame pointer, and stands where
    the caller goes on, one guest frame shallower, with nothing of a block debit outstanding. Nothing is written. -/
theorem ret_returns {off : UInt32 → Nat} {kX : Nat} {s0 : State}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hsites : RetSites a img off ret thunk)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st 1 s0) (hfr : st.vm.frames.size > 0)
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
  have hkb : 96 ≤ kd.bytes ∧ kd.save + 40 ≤ kd.bytes := by cases kd <;> decide
  -- the caller's `rsp` is still below the entry frame
  have hq' : q + kd.bytes + 264 ≤ a.stackDepth := by
    have hc := hcaller.offset_nat (show 112 * st.vm.frames.pop.size ≤ a.frameBase.toNat by
      rw [Array.size_pop, X64Abi.frameBase_toNat hwf]; omega)
    have h1 : p'.toNat ≤ a.frameBase.toNat := hc.1
    have := kd.bytes_le
    rw [hp, addr_add_toNat _ _ (by omega), X64Abi.frameBase_toNat hwf] at h1
    omega
  generalize st.vm.frames.back! = cf at hcaller hrec ⊢
  obtain ⟨kT, hT, hTlt, htail⟩ := hsites.tail kd _ hrec.thunk
  obtain ⟨kR, hR, hRlt, hres⟩ : ∃ kR, kd.resume s0.proc.mm.mem (a.stackBase.add q) = a.codeBase.add kR ∧
      (kd = .direct → kR < img.size) ∧ (kd ≠ .direct → kR = kT + (popTail kd).flatten.length) := by
    cases kd with
    | direct =>
      obtain ⟨kR, h1, h2⟩ := hsites.site _ _ (hrec.site (by decide))
      exact ⟨kR, h1, fun _ => h2, fun hx => absurd rfl hx⟩
    | indirect | mid =>
      refine ⟨_, ?_, fun hx => (by cases hx), fun _ => rfl⟩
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
  have hF : Held a s0.proc.mm.mem (recordFacts a kd q kT kR
      (x64HostFrameTop (a.arena vmE.mem) bias cf.savedR10) cf.savedR6.toBitVec
      cf.savedR7.toBitVec cf.savedR8.toBitVec cf.savedR9.toBitVec) := by
    intro f hf
    unfold recordFacts at hf
    rcases List.mem_append.mp hf with hf | hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨show q + 8 ≤ _ by omega, hT⟩
      · exact w _ _ (by omega) hrec.top
      · exact w _ _ (by omega) hrec.r9
      · exact w _ _ (by omega) hrec.r8
      · exact w _ _ (by omega) hrec.r7
      · exact w _ _ (by omega) hrec.r6
    · cases kd with
      | direct =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        exact w 104 _ (by omega) hR
      | indirect | mid => exact nomatch hf
  refine ExecReach.mono (ret_run z h.rip hsp hF hcode htail hTlt hRlt hres)
    fun s hc => ⟨kR, ?_, ?_, hc.wrote⟩
  · by_cases hk : kd = .mid
    · subst hk
      refine .inr ⟨kT, hT ▸ hrec.thunk, hres (by decide), ?_⟩
      have e : s.cpu.gpr.get rsp = a.stackBase.add (q + 96) := by rw [hc.gpr]; rfl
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
  refine ⟨⟨⟨⟨he.tf, r11, fun i => ?_⟩, ?_⟩, ?_⟩, hc.rip, he.loaded, e1, e2, ?_, hc.df.trans h.df,
    hw.perm h.codeR, h.rodata⟩
  · rw [hg]
    match i with
    | ⟨0, h0⟩ => exact (hr ⟨0, h0⟩).trans (congrArg UInt64.toBitVec (rg 0 (by decide)).symm)
    | ⟨1, h0⟩ => exact (hr ⟨1, h0⟩).trans (congrArg UInt64.toBitVec (rg 1 (by decide)).symm)
    | ⟨2, h0⟩ => exact (hr ⟨2, h0⟩).trans (congrArg UInt64.toBitVec (rg 2 (by decide)).symm)
    | ⟨3, h0⟩ => exact (hr ⟨3, h0⟩).trans (congrArg UInt64.toBitVec (rg 3 (by decide)).symm)
    | ⟨4, h0⟩ => exact (hr ⟨4, h0⟩).trans (congrArg UInt64.toBitVec (rg 4 (by decide)).symm)
    | ⟨5, h0⟩ => exact (hr ⟨5, h0⟩).trans (congrArg UInt64.toBitVec (rg 5 (by decide)).symm)
    | ⟨6, _⟩ => exact congrArg UInt64.toBitVec (rg 6 (by decide)).symm
    | ⟨7, _⟩ => exact congrArg UInt64.toBitVec (rg 7 (by decide)).symm
    | ⟨8, _⟩ => exact congrArg UInt64.toBitVec (rg 8 (by decide)).symm
    | ⟨9, _⟩ => exact congrArg UInt64.toBitVec (rg 9 (by decide)).symm
  · rw [hg]
    show s0.cpu.gpr.get x64Cu = (st.vm.cu - 1).toBitVec - BitVec.ofNat 64 0
    rw [h.rel.1.2]
    simp
  · show X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames.pop
      ((returnedVm st cf).getReg 10) s
    rw [r10']
    refine ⟨by rw [hg]; rfl, ?_, p1, p2, p3, he.ac, he.shstk, he.noAlias⟩
    have hrsp : s.cpu.gpr.get rsp = p' := by rw [hg, hp]; rfl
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
  exact (ret_returns hwf hroom hpl himg hsites hB hfr c5).mono fun s ⟨kR, r1, r2, r3⟩ =>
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
