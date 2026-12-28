import Trjitt.Backend.X64ColdStep
import Trjitt.Backend.X64SyscallOut

/-!
# Leaving the cold stepper

`reload_run` puts the guest registers back in their host registers, `r10` in the frame header and the
pinned frame pointer in `rbp`. `leave_run` does so with an exit code and a halt pc and goes to the
epilogue; `cold_haltRel` is the C caller's view of that. `trap_run` reaches it from a trap label, with the
refund of a deopt run returned.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn
open Trjitt.Backend.X64RunKit (FlagInsn)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact} {off : UInt32 → Nat}

/-- The facts that do not speak of the stack word at `o`. -/
def OffS (o : Nat) (F : List Fact) : List Fact := F.filter fun f => match f.loc with
  | .stk o' => decide (o' + f.len ≤ o ∨ o + 8 ≤ o')
  | .ctx _ => true

theorem clear_offS (o : Nat) (F : List Fact) : Clear 8 (.stk o) (OffS o F) := by
  intro f hf
  have h := (List.mem_filter.mp hf).2
  unfold Loc.Apart
  cases hl : f.loc with
  | ctx o => trivial
  | stk o => rw [hl] at h; simpa using h

/-- The pinned frame pointer for guest `r10`. -/
def topOf (sp : BitVec 64) (bias : Nat) (r10 : UInt64) : BitVec 64 :=
  sp + (r10.toBitVec - 0x200000000#64) - BitVec.ofNat 64 bias

/-- Host registers with the guest registers `R` in place. -/
def reloaded (g : Gprs) (R : Nat → UInt64) (sp : BitVec 64) (bias : Nat) : Gprs :=
  { g with
    rbx := (R 0).toBitVec, rdi := (R 1).toBitVec, rsi := (R 2).toBitVec, r8 := (R 3).toBitVec,
    r9 := (R 4).toBitVec, r10 := (R 5).toBitVec, r11 := (R 6).toBitVec, r12 := (R 7).toBitVec,
    r13 := (R 8).toBitVec, r14 := (R 9).toBitVec, rdx := (R 10).toBitVec - 0x200000000#64, rbp := topOf sp bias (R 10) }

theorem pin_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {bias : Nat} (hb : bias < 2 ^ 31)
    (hc : CodeBuf.SliceAt img k ((pinInsn rdx bias).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (pinInsn rdx bias).length)
      (g.set rbp (g.get rbp + g.get rdx - BitVec.ofNat 64 bias)) F) := by
  by_cases h0 : bias = 0
  · have hi' : pinInsn rdx bias = alu64rr .add rbp rdx := by simp [pinInsn, h0]
    rw [hi'] at hc ⊢
    refine (h.addrr z rbp rdx hc).mono fun s' h' => h'.cast rfl ?_ fun _ hf => hf
    rw [h0]; simp
  · have hi' : pinInsn rdx bias = lea64Sib rbp rbp rdx 0 (Int32.ofInt (-(bias : Int))) := by simp [pinInsn, h0]
    rw [hi'] at hc ⊢
    refine (h.leaSib z rbp rbp rdx 0 _ (by decide) hc).mono fun s' h' => h'.cast rfl ?_ fun _ hf => hf
    rw [sext_neg_bias bias hb]; simp [BitVec.sub_eq_add_neg]

/-- **Reload.** -/
theorem reload_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {bias q : Nat} {R : Nat → UInt64}
    {sp : BitVec 64} (hb : bias < 2 ^ 31) (hF : RegFacts R F) (hsp : Fact.w64 (.ctx 0x78) sp ∈ F)
    (hrbx : g.rbx = a.ctx) (hrsp : g.rsp = a.stackBase.add q) (hlo : lo ≤ q + 40) (hhi : q + 48 ≤ hi)
    (hc : ItemsAt img off k (reloadItems bias)) :
    ExecReach prof s (CS a lo hi c s0 (k + itemsLen (reloadItems bias)) (reloaded g R sp bias)
      (.w64 (.stk (q + 40)) (R 10).toBitVec :: OffS (q + 40) F)) := by
  unfold reloadItems at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, -⟩ := hc
  have ek : ∀ (d : Nat) (i : Int32), i.toBitVec.signExtend 64 = BitVec.ofNat 64 d → ∀ b : BitVec 64, b = a.ctx →
      b + i.toBitVec.signExtend 64 = (Loc.ctx d).addr a := fun d i hd b hb' => by rw [hb', hd]; rfl
  have F2 : ∀ f ∈ Fact.w64 (.stk (q + 40)) (R 10).toBitVec :: OffS (q + 40) F,
      f ∈ Fact.w64 (.stk (q + 40)) (R 10).toBitVec :: OffS (q + 40) F := fun _ hf => hf
  have reg : ∀ i, i < 11 → Fact.w64 (.ctx (8 * i)) (R i).toBitVec ∈
      Fact.w64 (.stk (q + 40)) (R 10).toBitVec :: OffS (q + 40) F := fun i hi' =>
    List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hF i hi', rfl⟩)
  krun h.load z rdx rbx 80 (.ctx 80) _ (hF 10 (by decide)) (ek 80 _ (by decide) _ hrbx) c1 => s1 h1
  have h1' := h1.cast (F' := OffS (q + 40) F) rfl rfl fun f hf => (List.mem_filter.mp hf).1
  have hz := z.hi
  krun h1'.store z rsp (frameOffGuestR10 + 8) rdx (.stk (q + 40)) (by show _ ≤ a.stackDepth + 8; omega) ⟨hlo, by omega⟩
    (clear_offS _ _) (by
      show g.rsp + _ = a.stackBase.add (q + 40)
      rw [hrsp, show (frameOffGuestR10 + 8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 40 by decide]
      exact addr_add_add _ _ _) c2 => s2 h2
  krun h2.reg fun _ _ _ _ is => (KX.mov64ri is r12 0x200000000 _ (h2.code z c3) rfl).mono
    fun _ h' => ⟨_, _, _, h'⟩ => s3 h3
  krun h3.insn z (iAlu64rr prof .sub (by decide) rdx r12) trivial c4 => s4 h4
  krun h4.load z rbp rbx ctxOffStackPtr (.ctx 0x78) sp (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hsp, rfl⟩))
    (ek 0x78 _ (by decide) _ hrbx) c5 => s5 h5
  krun pin_run z h5 hb c6 => s6 h6
  krun h6.load z rdi rbx 8 (.ctx (8 * 1)) _ (reg 1 (by decide)) (ek 8 _ (by decide) _ hrbx) c7 => s7 h7
  krun h7.load z rsi rbx 16 (.ctx (8 * 2)) _ (reg 2 (by decide)) (ek 16 _ (by decide) _ hrbx) c8 => s8 h8
  krun h8.load z r8 rbx 24 (.ctx (8 * 3)) _ (reg 3 (by decide)) (ek 24 _ (by decide) _ hrbx) c9 => s9 h9
  krun h9.load z r9 rbx 32 (.ctx (8 * 4)) _ (reg 4 (by decide)) (ek 32 _ (by decide) _ hrbx) c10 => s10 h10
  krun h10.load z r10 rbx 40 (.ctx (8 * 5)) _ (reg 5 (by decide)) (ek 40 _ (by decide) _ hrbx) c11 => s11 h11
  krun h11.load z r11 rbx 48 (.ctx (8 * 6)) _ (reg 6 (by decide)) (ek 48 _ (by decide) _ hrbx) c12 => s12 h12
  krun h12.load z r12 rbx 56 (.ctx (8 * 7)) _ (reg 7 (by decide)) (ek 56 _ (by decide) _ hrbx) c13 => s13 h13
  krun h13.load z r13 rbx 64 (.ctx (8 * 8)) _ (reg 8 (by decide)) (ek 64 _ (by decide) _ hrbx) c14 => s14 h14
  krun h14.load z r14 rbx 72 (.ctx (8 * 9)) _ (reg 9 (by decide)) (ek 72 _ (by decide) _ hrbx) c15 => s15 h15
  krun h15.load z rbx rbx 0 (.ctx (8 * 0)) _ (reg 0 (by decide)) (ek 0 _ (by decide) _ hrbx) c16 => s16 h16
  have el : (iAlu64rr prof .sub (by decide) rdx r12).bs.length = (alu64rr .sub rdx r12).length := rfl
  exact ExecReach.refl (h16.cast (by unfold reloadItems; klen) rfl fun _ hf => hf)

/-- **Leave.** At the epilogue with the exit code, the halt pc and the guest registers. -/
theorem leave_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {bias q : Nat} {R : Nat → UInt64}
    {sp : BitVec 64} {epi ec : UInt32} (hb : bias < 2 ^ 31) (hF : RegFacts R F) (hsp : Fact.w64 (.ctx 0x78) sp ∈ F)
    (hrbx : g.rbx = a.ctx) (hrsp : g.rsp = a.stackBase.add q) (hlo : lo ≤ q + 40) (hhi : q + 48 ≤ hi)
    (hc : ItemsAt img off k (leaveItems bias epi ec)) (he : off epi < img.size) :
    ExecReach prof s (CS a lo hi c s0 (off epi)
      { reloaded g R sp bias with rax := ec.toBitVec.setWidth 64, rcx := g.rsi, rsp := a.stackBase.add (q + 8) }
      (.w64 (.stk (q + 40)) (R 10).toBitVec :: OffS (q + 40) F)) := by
  unfold leaveItems at hc
  obtain ⟨hc, c5⟩ := itemsAt_append.mp hc
  obtain ⟨c12, c3⟩ := itemsAt_append.mp hc
  obtain ⟨c1, c2, -⟩ := c12
  krun h.mov64rr z rcx rsi c1 => s1 h1
  krun h1.mov32ri z rax ec c2 => s2 h2
  have e : itemsLen [Item.ins (mov64rr rcx rsi), .ins (Trjitt.Emit.X64Encoder.mov32ri rax ec)] =
      (mov64rr rcx rsi).length + (Trjitt.Emit.X64Encoder.mov32ri rax ec).length := by simp [itemsLen, Item.len]
  rw [e, ← Nat.add_assoc] at c3
  refine ExecReach.trans (reload_run z h2 hb hF hsp hrbx hrsp hlo hhi c3) fun s3 h3 => ?_
  rw [itemsLen_append, e, ← Nat.add_assoc, ← Nat.add_assoc] at c5
  obtain ⟨d1, d2⟩ := c5
  unfold reloaded at h3 ⊢
  krun h3.addri z rsp 8 d1 => s4 h4
  rw [hrsp, show (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 by decide] at h4
  have ea : a.stackBase.add q + BitVec.ofNat 64 8 = a.stackBase.add (q + 8) := addr_add_add _ _ _
  rw [ea] at h4
  exact ExecReach.of_steps (h4.goto z he d2)

#trjitt_verify_axioms reload_run
#trjitt_verify_axioms leave_run

/-! ## The C caller's view -/

/-- What a run of the stepper relies on of the activation at `rsp = stackBase + p`, apart from guest
    memory: the frame's own words and the words the prologue saved. -/
structure Base (prof : Profile) (a : X64Abi) (img : ByteArray) (p : Nat) (s : State) : Prop where
  env    : HostEnv prof a img s
  codeR  : X86SpanPerm prof.feat s a.codeSpan .read
  fits   : p + 56 ≤ a.stackDepth - 48
  saved  : SavedFrame a s.proc.mm.mem

/-- The words of the frame at `p` that the stepper reads, and the mode word below it. -/
def frameFacts (a : X64Abi) (p : Nat) (m sp : BitVec 64) : List Fact :=
  [.w64 (.stk (p - 8)) m, .w64 (.stk (p + 8)) a.ctx, .w64 (.ctx 0x78) sp]

theorem exitWord_of {ec : ExitCode} (h : ec ≠ .syscallAbort) : ExitWord ec ec.toUInt32.toBitVec :=
  ⟨fun _ => rfl, fun e => absurd e h⟩

/-- What the C caller is told at a halt of a guest that has `β` units more than the meter: the halt itself if the guest paid without them, and
    that it ran out if not. -/
def Told (a : X64Abi) (β : Int) (ec : ExitCode) (vm : VmState) (s : State) : Prop :=
  if 0 ≤ vm.cu.toInt - β then HaltRel a ec { vm with cu := Int64.ofInt (vm.cu.toInt - β) } s
  else HaltRel a .outOfCompute { vm with cu := 0, pc := 0 } s

theorem told_zero {ec : ExitCode} {vm : VmState} (h : Told a 0 ec vm s) (hcu : 0 ≤ vm.cu.toInt) : HaltRel a ec vm s := by
  unfold Told at h
  rw [Int.sub_zero, ite_eq_left hcu, Int64.ofInt_toInt] at h
  exact h

/-- The C caller is told that the guest ran out, whatever it was doing; `v` is what it had left. -/
def Dead (a : X64Abi) (v : Int) (s : State) : Prop := v < 0 ∧ ∃ vm : VmState, HaltRel a .outOfCompute { vm with cu := 0, pc := 0 } s

/-- **From the meter test in front of the epilogue to the caller.** -/
theorem cold_haltRel (hwf : AbiWf a) {p : Nat} (B : Base prof a img p s0) (h : CS a lo hi c s0 k g F s)
    (hhi : hi ≤ p + 40) {vm : VmState} {ec : ExitCode} {R : Nat → UInt64} {bE : CodeBuf} {tested ooc epi : UInt32} {β : Int}
    (hT : TestedEpiAt img off tested ooc epi bE) (hk : k = off tested) (hrng : -2 ^ 63 ≤ vm.cu.toInt - β ∧ vm.cu.toInt - β < 2 ^ 63) (hec : ec ≠ .syscallAbort)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = (R i.val).toBitVec) (hvm : ∀ i, i < 11 → vm.getReg i.toUInt8 = R i)
    (hcu : g.r15 = BitVec.ofInt 64 (vm.cu.toInt - β)) (hrax : g.rax = ec.toUInt32.toBitVec.setWidth 64) (hrcx : g.rcx = BitVec.ofNat 64 vm.pc)
    (hrsp : g.rsp = a.stackBase.add p) (hctx : Fact.w64 (.stk (p + 8)) a.ctx ∈ F)
    (hr10 : Fact.w64 (.stk (p + 32)) (R 10).toBitVec ∈ F)
    (hentry : load64 s0.proc.mm.mem (a.stackBase.add (p + 48)) = a.frameBase) :
    ExecReach prof s (Told a β ec vm) := by
  have hfit := B.fits
  have hD := hwf.stackRoom
  have z : RunIn prof a img hi s0 := ⟨hwf, B.env, by omega⟩
  have hg := h.gpr
  have w : ∀ o, p + 40 ≤ o → o + 8 ≤ a.stackDepth + 8 → _ := fun o h1 h2 =>
    zone_stack (o := o) hwf h.wrote (by omega) h2
  have hs := B.saved
  have x : ExitSite prof a img vm (vm.cu.toInt - (s.cpu.gpr.get x64Cu).toInt) p s := {
    env := h.env z
    regs := fun i => by rw [hg, hregs i, ← hvm i.val (by omega)]
    cu := meter_any _ _
    sp := by rw [hg]; exact hrsp
    spFits := by omega
    slotCtx := (h.held _ hctx).2
    slotR10 := by
      have := (h.held _ hr10).2
      rw [show vm.getReg 10 = R 10 from hvm 10 (by decide)]
      exact this
    slotEntry := (w _ (by omega) (by omega)).trans hentry
    saved := ⟨(w _ (by omega) (by omega)).trans hs.r15, (w _ (by omega) (by omega)).trans hs.r14,
      (w _ (by omega) (by omega)).trans hs.r13, (w _ (by omega) (by omega)).trans hs.r12,
      (w _ (by omega) (by omega)).trans hs.rbp, (w _ (by omega) (by omega)).trans hs.rbx,
      (w _ (by omega) (by omega)).trans hs.ret⟩ }
  have z' : RunIn prof a img p s := ⟨hwf, x.env, by omega⟩
  have hs0 := CS.start (lo := p) (c := true) (F := []) z' (h.rip.trans (by rw [hk])) (fun _ hf => nomatch hf)
  refine (epilogueTested_haltRel (ec := ec) hwf x (Nat.le_refl _) hs0 (fun _ => rfl) rfl (by rw [hg]; exact hcu) hrng (by
    rw [hg, hrax, X64ColdOoc.setWidth_round]; exact exitWord_of hec) (by rw [hg]; exact hrcx) hT).mono fun t ht => ?_
  unfold Told
  split at ht <;> rename_i h0
  · rw [ite_eq_left h0]; exact ht
  · rw [ite_eq_right h0]; exact ht

#trjitt_verify_axioms cold_haltRel

end

end Trjitt.Backend.X64ColdSim
