import Trjitt.Backend.X64MemCycle
import Trjitt.Backend.X64MemFrontEmit
import Trjitt.Backend.X64OpSimSyscall

/-!
# A system call through the memory routine

A syscall site calls the gate in front of the trampoline. `front_run`: from the gate's first
instruction the call ends as the handler `sys` answers it, whether the image answers a memory call
itself, the routine refuses it, or the host never gave its leave.
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64MemRoutine
open Trjitt.SvmSyscalls (SyscallCfg solanaBuiltinSyscallHandler)

/-- Where the built-in handler goes on after a memory system call, this one goes on in the same way. What it does where the built-in one
    stops is its own affair: a host may make an account longer when a call writes past its end. -/
def AnswersMem (sys : SyscallHandler) (cfg : AgaveConfig) : Prop :=
  ∃ c : SyscallCfg, c.vm = cfg ∧ ∀ hash ∈ memHashes, ∀ vm vm', solanaBuiltinSyscallHandler c hash vm = .cont vm' → sys hash vm = .cont vm'

/-- The built-in handler is one. -/
theorem builtin_answers (c : SyscallCfg) : AnswersMem (solanaBuiltinSyscallHandler c) c.vm := ⟨c, rfl, fun _ _ _ _ h => h⟩

/-! ## The routine in the image -/

/-- The call of another routine at offset `o`. -/
def relAt : List Item → Nat → Option (List Byte × UInt32)
  | [], _ => none
  | .ins bs :: is, o => if o < bs.length then none else relAt is (o - bs.length)
  | .rel opc t :: is, o =>
    if o = 0 then some (opc, t) else if o < opc.length + 4 then none else relAt is (o - (opc.length + 4))

theorem relAt_sound {img : ByteArray} {off : UInt32 → Nat} {is : List Item} {K o : Nat} {opc : List Byte} {t : UInt32}
    (h : ItemsAt img off K is) (hi : relAt is o = some (opc, t)) :
    CodeBuf.SliceAt img (K + o) ((opc ++ le32i (rel32Disp (K + o + opc.length + 4) (off t))).map byteToU8) := by
  induction is generalizing K o with
  | nil => cases hi
  | cons i is ih =>
    cases i with
    | ins b =>
      unfold relAt at hi
      split at hi
      · cases hi
      · have := ih h.2 hi
        rwa [show K + b.length + (o - b.length) = K + o by omega] at this
    | rel p x =>
      unfold relAt at hi
      split at hi
      · rename_i h0; cases hi; subst h0; exact h.1
      · split at hi
        · cases hi
        · have := ih h.2 hi
          rwa [show K + p.length + 4 + (o - (p.length + 4)) = K + o by omega] at this

theorem relAt_aim (l s : UInt32) (is : List Item) (o : Nat) :
    relAt (is.map (aimItem l s)) o = (relAt is o).map fun p => (p.1, aim l s p.2) := by
  induction is generalizing o with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | ins b =>
      simp only [List.map_cons, aimItem, relAt, ih]
      split <;> rfl
    | rel p x =>
      simp only [List.map_cons, aimItem, relAt, ih]
      split
      · rfl
      · split <;> rfl

theorem itemsLen_aim (l s : UInt32) (is : List Item) : itemsLen (is.map (aimItem l s)) = itemsLen is := by
  unfold itemsLen
  rw [List.map_map]
  congr 2
  funext i
  cases i <;> rfl

theorem memItems_len (l s : UInt32) : itemsLen (memItems l s) = 1225 := by
  rw [← memItems_aim, itemsLen_aim]
  decide +kernel

theorem gateItems_len : itemsLen (gateItems 1225) = 22 := by decide +kernel

theorem frontItems_len (l s : UInt32) : itemsLen (frontItems l s) = 1247 := by
  unfold frontItems
  rw [show itemsLen (gateItems 1225 ++ memItems l s) = itemsLen (gateItems 1225) + itemsLen (memItems l s) by simp [itemsLen],
    gateItems_len, memItems_len]

/-- What a syscall site calls: the gate, the routine and the trampoline from offset `F` on, and the two resolvers the routine calls. -/
structure FrontAt (prof : Profile) (ver : Version) (env : HostEnv) (img : ByteArray) (off : UInt32 → Nat) (F bias : Nat)
    (refresh epi l s : UInt32) : Prop where
  items   : ItemsAt img off F (frontItems l s)
  tramp   : TrampAt img off (F + 1247) bias refresh epi
  inside  : ∀ w, off (if w = true then s else l) < img.size
  answers : ∀ w, ResolvesAt prof ver env img (off (if w = true then s else l)) w

section

variable {prof : Profile} {ver : Version} {env : HostEnv} {img : ByteArray} {off : UInt32 → Nat} {F bias : Nat}
  {refresh epi l s : UInt32}

theorem FrontAt.lt (h : FrontAt prof ver env img off F bias refresh epi l s) : F + 1247 < img.size := by
  have := h.tramp.entry.1.1
  have hp : 0 < (Trjitt.Emit.X64Encoder.push64 rcx).length := by decide
  rw [List.length_map] at this
  omega

theorem FrontAt.placed (h : FrontAt prof ver env img off F bias refresh epi l s) {s0 : State} (hfit : img.size ≤ env.code.len)
    (hreach : env.code.len < 2 ^ 31) (hload : CodeBuf.LoadedX64 prof.feat s0 env.code.base img) :
    Placed prof ver env img (F + 22) (fun w => off (if w = true then s else l)) s0 := by
  have hi := (itemsAt_append.mp h.items).2
  rw [gateItems_len] at hi
  have hl := h.lt
  refine ⟨hfit, hreach, hload, fun {o bs} ho => insAt_sound hi (by rw [memItems_blank]; exact ho), h.inside, by omega, h.answers, ?_⟩
  intro o w ho
  have key : relAt (memItems l s) o = some ([0xE8#8], if w = true then s else l) := by
    rw [← memItems_aim, relAt_aim]
    have k : ∀ p ∈ [(1055, true), (1088, false), (1121, false), (1154, false), (1187, true)],
        relAt (memItems 0 1) p.1 = some ([0xE8#8], if p.2 = true then 1 else 0) := by decide +kernel
    have k' : relAt (memItems 0 1) o = some ([0xE8#8], if w = true then 1 else 0) := k (o, w) ho
    rw [k']
    cases w <;> rfl
  exact relAt_sound hi key

end

/-! ## The gate -/

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {off : UInt32 → Nat}

/-- **The gate**: behind it if the host gave its leave, at the trampoline otherwise. -/
theorem gate_run {q F : Nat} {s0 s : State} {g : Gprs} {FF : List Fact} {w : BitVec 64} (z : RunIn prof a img (q + 24) s0)
    (h : CS a q (q + 24) true s0 F g FF s) (hsp : g.get rsp = a.stackBase.add (q + 16))
    (h1 : Fact.w64 (.stk (q + 32)) a.ctx ∈ FF) (h2 : Fact.w64 (.ctx 0xC0) w ∈ FF)
    (hg : ItemsAt img off F (gateItems 1225)) (hF : F + 1247 < img.size) :
    ExecReach prof s (CS a q (q + 24) true s0 (if w = memLeaveWord then F + 22 else F + 1247) (g.set rdx w) FF) := by
  obtain ⟨c1, c2, c3, c4, -⟩ := hg
  have l1 : (mov64rm rdx rsp 16).length = 5 := by decide +kernel
  have l2 : (mov64rm rdx rdx memLeave).length = 7 := by decide +kernel
  have l3 : (alu64ri32 .cmp rdx (-2)).length = 4 := by decide +kernel
  refine ExecReach.trans (ExecReach.of_steps (h.load z rdx rsp 16 (.stk (q + 32)) a.ctx h1 (by
    rw [hsp]; exact addr_up (c := 16) (by decide +kernel) (by omega)) c1)) fun s1 t1 => ?_
  refine ExecReach.trans (ExecReach.of_steps (t1.load z rdx rdx memLeave (.ctx 0xC0) w h2 (by
    rw [gprs_get_set_self]; exact congrArg (a.ctx + ·) (by decide +kernel)) c2)) fun s2 t2 => ?_
  rw [l1] at t2 c3 c4
  rw [l2] at t2 c3 c4
  rw [l3] at c4
  have e : Int32.ofInt ((1225 : Nat) : Int) = rel32Disp (F + 5 + 7 + 4 + 6) (F + 1247) :=
    congrArg Int32.ofInt (by omega)
  rw [e] at c4
  have t3 := t2.flagJcc z (alu64ri32 .cmp rdx (-2)) .ne (F + 1247) _ _ rfl hF
    (fun _ _ _ _ is => K.cmp64ri is rdx (-2) _ (t2.code z c3) rfl) (by rw [l3]; exact c4)
  refine ExecReach.of_steps (t3.mono fun s3 t => ?_)
  rw [gprs_get_set_self, show (-2 : Int32).toBitVec.signExtend 64 = memLeaveWord by decide +kernel, l3] at t
  refine t.cast ?_ rfl fun _ hf => hf
  by_cases hw : w = memLeaveWord
  · subst hw; simp [ccVal]
  · simp [ccVal, hw]

end

/-! ## The whole call -/

section

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- The registers at the gate. -/
def arrivedGprs (a : X64Abi) (g : Gprs) (q refund : Nat) (hash pc32 : UInt32) : Gprs :=
  { g with
    rax := hash.toBitVec.setWidth 64, rcx := pc32.toBitVec.setWidth 64
    r15 := g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64
    rsp := a.stackBase.add (q + 16) }

theorem arrived_get {g : Gprs} {q refund : Nat} {hash pc32 : UInt32} {r : X64Reg} (h1 : ¬ r = rax) (h2 : ¬ r = rcx) (h3 : ¬ r = rsp)
    (h4 : ¬ r = r15) : (arrivedGprs a g q refund hash pc32).get r = g.get r := by
  have e : arrivedGprs a g q refund hash pc32 = (((g.set rax (hash.toBitVec.setWidth 64)).set rcx (pc32.toBitVec.setWidth 64)).set r15
      (g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64)).set rsp (a.stackBase.add (q + 16)) := rfl
  rw [e, gprs_get_set_ne _ (Ne.symm h3), gprs_get_set_ne _ (Ne.symm h4), gprs_get_set_ne _ (Ne.symm h2), gprs_get_set_ne _ (Ne.symm h1)]

theorem fastW_sysW {q : Nat} {x : Addr} (h : FastW (oracleEnv a) (q + 16) x) : SysW a q x := by
  unfold FastW StackBelow at h
  have h' : (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (q + 16)) ∨
      (a.ctx.toNat + 0x118 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x918) := h
  unfold SysW Zone
  omega

/-- The callback's facts name guest registers only. -/
theorem callbackFacts_congr {g g' : Gprs} {q kH kR : Nat} {pcv r10v depth entry cu T X : BitVec 64} {hash : UInt32}
    (h : ∀ r : X64Reg, r ∉ [rax, rcx, rdx, rsp, r15] → g'.get r = g.get r) :
    callbackFacts a g' q kH kR pcv r10v depth entry cu T X hash = callbackFacts a g q kH kR pcv r10v depth entry cu T X hash := by
  have e1 : g'.rbx = g.rbx := h rbx (by decide)
  have e2 : g'.rdi = g.rdi := h rdi (by decide)
  have e3 : g'.rsi = g.rsi := h rsi (by decide)
  have e4 : g'.r8 = g.r8 := h r8 (by decide)
  have e5 : g'.r9 = g.r9 := h r9 (by decide)
  have e6 : g'.r10 = g.r10 := h r10 (by decide)
  have e7 : g'.r11 = g.r11 := h r11 (by decide)
  have e8 : g'.r12 = g.r12 := h r12 (by decide)
  have e9 : g'.r13 = g.r13 := h r13 (by decide)
  have e10 : g'.r14 = g.r14 := h r14 (by decide)
  unfold callbackFacts
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-- The words the trampoline reads. -/
abbrev frameWords (a : X64Abi) (q kR : Nat) (st : PackedIrState) (T X : BitVec 64) : List Fact :=
  .w64 (.stk (q + 16)) (a.codeBase.add kR) :: (callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase ++
    [.w64 (.ctx 0xB0) T, .w64 (.ctx 0x108) X])

/-- The lookups of a refused call leave them alone. -/
theorem frameWords_kept {q kR : Nat} {T X : BitVec 64} {m m' : ZellicX86.Memory} (hwf : AbiWf a) (hq : q + 24 + 264 ≤ a.stackDepth)
    (fr : MemFrame (FastW (oracleEnv a) (q + 16)) m m') (h : Held a m (frameWords a q kR st T X)) : Held a m' (frameWords a q kR st T X) := by
  have hct := hwf.ctx_lt
  have hcs := hwf.ctx_stack_nat
  have hst := hwf.stack_lt
  have stk : ∀ (o : Nat) (v : BitVec 64), q + 16 ≤ o → o + 8 ≤ a.stackDepth + 8 → Fact.Holds a m (.w64 (.stk o) v) →
      Fact.Holds a m' (.w64 (.stk o) v) := fun o v h1 h2 hv => by
    refine (fr.rd64 fun i hi hx => ?_).trans hv
    have e : ((a.stackBase.add o).add i).toNat = a.stackBase.toNat + (o + i) := by rw [addr_add_add, addr_add_toNat _ _ (by omega)]
    have hx' : (a.stackBase.toNat ≤ ((a.stackBase.add o).add i).toNat ∧ ((a.stackBase.add o).add i).toNat < a.stackBase.toNat + (q + 16)) ∨
      (a.ctx.toNat + 0x118 ≤ ((a.stackBase.add o).add i).toNat ∧ ((a.stackBase.add o).add i).toNat < a.ctx.toNat + 0x918) := hx
    rw [e] at hx'
    omega
  have ctx : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 0x118 → Fact.Holds a m (.w64 (.ctx o) v) →
      Fact.Holds a m' (.w64 (.ctx o) v) := fun o v h1 hv => by
    refine (fr.rd64 fun i hi hx => ?_).trans hv
    have e : ((a.ctx.add o).add i).toNat = a.ctx.toNat + (o + i) := by rw [addr_add_add, addr_add_toNat _ _ (by omega)]
    have hx' : (a.stackBase.toNat ≤ ((a.ctx.add o).add i).toNat ∧ ((a.ctx.add o).add i).toNat < a.stackBase.toNat + (q + 16)) ∨
      (a.ctx.toNat + 0x118 ≤ ((a.ctx.add o).add i).toNat ∧ ((a.ctx.add o).add i).toNat < a.ctx.toNat + 0x918) := hx
    rw [e] at hx'
    omega
  intro f hf
  obtain ⟨m1, m2⟩ := h f hf
  refine ⟨m1, ?_⟩
  unfold frameWords callerHeader at hf
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stk _ _ (by omega) (by omega) m2
  · exact stk _ _ (by omega) (by omega) m2
  · exact stk _ _ (by omega) (by omega) m2
  · exact stk _ _ (by omega) (by omega) m2
  · exact stk _ _ (by omega) (by omega) m2
  · exact ctx _ _ (by decide) m2
  · exact ctx _ _ (by decide) m2

theorem frameWords_sub {q kR : Nat} {T X w : BitVec 64} : ∀ f ∈ frameWords a q kR st T X,
    f ∈ (Fact.w64 (.stk (q + 16)) (a.codeBase.add kR) :: (callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase ++
      [.w64 (.ctx 0xB0) T, .w64 (.ctx 0x108) X, .w64 (.ctx 0xC0) w])) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact List.mem_cons_self
  refine List.mem_cons_of_mem _ ?_
  rcases List.mem_append.mp hf with hf | hf
  · exact List.mem_append_left _ hf
  · refine List.mem_append_right _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with h | h
    · exact .inl h
    · exact .inr (.inl h)

set_option maxHeartbeats 1000000 in
/-- **A system call from the gate on.** `s0` is the call site and `s3` the gate's first instruction. -/
theorem front_run {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {q F kS kR refund : Nat} {s0 s3 : State} {T X w : BitVec 64} {hash pc32 refresh epi l s : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (hcu : ¬ st.vm.cu ≤ 0)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hp1 : q + 24 + 264 ≤ a.stackDepth)
    (hT : T = load64 s0.proc.mm.mem (a.ctx.add 0xB0)) (hw : w = load64 s0.proc.mm.mem (a.ctx.add 0xC0))
    (hX : X ≠ BitVec.allOnes 64)
    (h3 : CS a q (q + 24) true s0 F (arrivedGprs a s0.cpu.gpr q refund hash pc32)
      (.w64 (.stk (q + 16)) (a.codeBase.add kR) :: (callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase ++
        [.w64 (.ctx 0xB0) T, .w64 (.ctx 0x108) X, .w64 (.ctx 0xC0) w])) s3)
    (FR : FrontAt arch.profile ver (oracleEnv a) img off F bias refresh epi l s)
    (hkR : kR < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s3 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st kR (sys hash (syscallVm st)) s0) := by
  have henv := h.env himg
  have z : RunIn arch.profile a img (q + 24) s0 := ⟨hwf, henv, by omega⟩
  have hT1 : (oracleEnv a).tramp s0.proc.mm.mem = T := hT.symm
  have hne : ¬ T = 0#64 := by rw [← hT1]; exact htr.ne
  have hcan : Addr.canonical arch.profile.feat.la57 T = true := by rw [← hT1]; exact htr.canon
  have hstk := hwf.stack_lt
  -- the trampoline from any state that has the frame's words, and the host behind it
  have go : ∀ {sM : State} {gM : Gprs}, HostEnv arch.profile a img sM → Wrote (SysW a q) s0 sM →
      sM.cpu.rflags.df = s0.cpu.rflags.df → sM.cpu.gpr = gM → sM.cpu.rip = a.codeBase.add (F + 1247) →
      (∀ r : X64Reg, r ∉ [rdx] → gM.get r = (arrivedGprs a s0.cpu.gpr q refund hash pc32).get r) →
      Held a sM.proc.mm.mem (frameWords a q kR st T X) →
      arch.OReachSide H sM (.of st.vm) (SyscallDone arch a img ver cfg bias ret thunk HL st kR (sys hash (syscallVm st)) s0) := by
    intro sM gM hE hW hdf hgM hrip hkeep hheld
    have zM : RunIn arch.profile a img (q + 24) sM := ⟨hwf, hE, by omega⟩
    have c := CS.start (lo := q) (c := true) zM hrip hheld
    rw [hgM] at c
    refine X64Arch.OReachSide.trans ((oreach_of_execReach H (tramp_run (hash := hash) (pcv := pc32.toBitVec.setWidth 64) zM c
      (hkeep rax (by decide)) (hkeep rcx (by decide)) (hkeep rsp (by decide)) FR.tramp hne hcan hX)) _) ?_
    rintro s1 _ ⟨t, rfl⟩
    have S := SysAt.of_cs zM t
    refine syscall_host (X := X) (gC := _) hwf hroom himg hrefund hbias hpc hkeeps h hHL hgm hsv htr hsp hp1 hT
      ⟨S.env, hW.trans S.wrote, S.gpr, S.rip, S.df.trans hdf, ?_⟩ rfl rfl FR.tramp hkR hrf hepi hemR hemE
    have e : gM.r15 = s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 := hkeep r15 (by decide)
    have k := S.held
    rw [e, callbackFacts_congr (g := s0.cpu.gpr) (g' := gM) fun r hr => ?_] at k
    · exact k
    · rw [hkeep r (fun hm => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; simp [hm]))]
      simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hr
      obtain ⟨r1, r2, -, r4, r5⟩ := hr
      exact arrived_get r1 r2 r4 r5
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (gate_run (w := w) z h3 rfl (by unfold callerHeader; kmem) (by unfold callerHeader; kmem)
    (itemsAt_append.mp FR.items).1 FR.lt)) _) ?_
  rintro s4 _ ⟨h4, rfl⟩
  have facts4 := h4.held
  have g4 : ∀ r : X64Reg, r ∉ [rdx] → s4.cpu.gpr.get r = (arrivedGprs a s0.cpu.gpr q refund hash pc32).get r := fun r hr => by
    rw [h4.gpr, gprs_get_set_ne _ (fun e => hr (by rw [e]; exact List.mem_cons_self))]
  by_cases hon : w = memLeaveWord
  · rw [ite_eq_left hon] at h4
    have hans : a.answers = true := hgm.leave (hw.symm.trans hon)
    obtain ⟨c, hcv, hsys⟩ := hmem hans
    have A : Arrived a hash st q (F + 22) kR s0 s4 := {
      cs := ⟨_, h4.cast rfl rfl fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hf)⟩
      keep := fun r hr => by
        rw [g4 r (fun hm => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; simp [hm]))]
        simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hr
        exact arrived_get hr.1 hr.2.1 hr.2.2.2.1 hr.2.2.2.2
      rax := g4 rax (by decide)
      cu := by
        rw [g4 r15 (by decide)]
        show s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 = _
        have hc : s0.cpu.gpr.r15 = st.vm.cu.toBitVec - BitVec.ofNat 64 (refund + 1) := h.rel.1.2
        rw [hc, sext_ofInt_nat refund hrefund, Trjitt.Backend.Arm64OpSim.cu_refund_step st.vm.cu refund, BitVec.sub_add_cancel]
        rfl
      rsp := g4 rsp (by decide) }
    have E := probeEntry_of_arrival hwf hroom himg hkR h hHL hgm hsp A
    have hE4 := h4.env z
    have P := FR.placed (s0 := s4) himg hwf.codeReach hE4.loaded
    have hreg : ∀ i : Fin 10, s4.cpu.gpr.get (hostReg i) = (st.vm.getReg i.val.toUInt8).toBitVec := fun i => by
      rw [A.keep _ (by revert i; decide)]
      exact h.rel.1.1.2.2 i
    have hcu0 : 0 ≤ (syscallVm st).cu.toInt := by
      show 0 ≤ (st.vm.cu - 1).toInt
      have h1 : 0 < st.vm.cu.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp hcu)
      have h2 := st.vm.cu.toInt_lt
      have e1 : (1 : Int64).toInt = 1 := by decide
      rw [Int64.toInt_sub, e1, Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    refine X64Arch.OReachSide.trans ((oreach_of_execReach H (mem_run (c := c) (vm := syscallVm st) (hash := hash) hcv hgap P E
      (by rw [h4.rip]; rfl) A.rax (hreg ⟨1, by decide⟩) (hreg ⟨2, by decide⟩) (hreg ⟨3, by decide⟩) (hreg ⟨4, by decide⟩) A.cu hcu0)) _) ?_
    rintro s5 _ ⟨h5 | h5, rfl⟩
    · obtain ⟨g', mem, vec, cf, zf, is, kg, fr⟩ := h5
      have hok4 := envOk_of_hostEnv hwf hE4
      have fr5 : MemFrame (FastW (oracleEnv a) (q + 16)) s4.proc.mm.mem s5.proc.mm.mem := by rw [is.mem]; exact fr
      have w45 : Wrote (SysW a q) s4 s5 := ⟨is.pkru, fr5.mono fun _ => fastW_sysW⟩
      have w04 : Wrote (SysW a q) s0 s4 := h4.wrote.mono fun _ => zone_sysW
      have hs : q + 16 ≤ (oracleEnv a).stack.len := by show q + 16 ≤ a.stackDepth + 8; omega
      have E5 := envOk_of_frame hok4 is.pkru fr5
      refine go (gM := g') {
        imgFits := himg
        loaded := loaded_of_frame (hi := q + 16) hok4 hs himg is.pkru fr5 hE4.loaded
        noAlias := fr5.noalias
        ctxR := w45.perm hE4.ctxR, ctxW := w45.perm hE4.ctxW, stackR := w45.perm hE4.stackR, stackW := w45.perm hE4.stackW
        tf := is.tf, ac := is.ac, shstk := is.shstk } (w04.trans w45) (is.df.trans h4.df) is.gpr
        (is.rip.trans (congrArg a.codeBase.add (by omega))) (fun r hr => (kg r hr).trans (g4 r hr))
        (frameWords_kept hwf hp1 fr5 fun f hf => facts4 f (frameWords_sub f hf))
    · exact X64Arch.OReachSide.refl (served_done hwf hroom himg hkeeps h hHL hgm htr hsp hp1 A (hsys hash h5.1 _) h5)
  · rw [ite_eq_right hon] at h4
    refine go (h4.env z) (h4.wrote.mono fun _ => zone_sysW) h4.df h4.gpr h4.rip (fun r hr => by rw [← h4.gpr]; exact g4 r hr)
      fun f hf => facts4 f (frameWords_sub f hf)

/-- The frame and the context at a syscall site. -/
theorem site_words {HL : HostLayout} {kS n : Nat} {s0 : State} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st n s0)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0) :
    ∃ q, s0.cpu.gpr.get rsp = a.stackBase.add (q + 24) ∧ q + 24 + 264 ≤ a.stackDepth ∧
      load64 s0.proc.mm.mem (a.ctx.add 0x108) ≠ BitVec.allOnes 64 ∧
      Held a s0.proc.mm.mem (callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase ++
        [.w64 (.ctx 0xB0) (load64 s0.proc.mm.mem (a.ctx.add 0xB0)), .w64 (.ctx 0x108) (load64 s0.proc.mm.mem (a.ctx.add 0x108)),
         .w64 (.ctx 0xC0) (load64 s0.proc.mm.mem (a.ctx.add 0xC0))]) := by
  obtain ⟨P, hsp, hp1, hp2, hH⟩ := h.sp hwf hroom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
  obtain ⟨q, rfl⟩ : ∃ q, P = q + 24 := ⟨P - 24, by omega⟩
  refine ⟨q, hsp, hp1, fun hx => ?_, fun f hf => ?_⟩
  · -- the table pointer is a canonical address
    have hp : load64 s0.proc.mm.mem (a.ctx.add 0x108) = HL.extPtr := hgm.ext_ptr
    have hc := hgm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    rw [← hp, hx] at hc
    have : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  · rcases List.mem_append.mp hf with hf | hf
    · exact hH f hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨show 0xB0 + 8 ≤ 2328 by decide, rfl⟩
      · exact ⟨show 0x108 + 8 ≤ 2328 by decide, rfl⟩
      · exact ⟨show 0xC0 + 8 ≤ 2328 by decide, rfl⟩

/-- **A system call from any site that has the hash in `eax` and its pc in `rcx`**, `s0` being the state the site's
    code starts from and `s2` the `call` itself. -/
theorem syscall_from {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {kS k3 refund : Nat} {s0 : State} {hash pc32 tramp refresh epi l s : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (hcu : ¬ st.vm.cu ≤ 0)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hin : ∀ {q : Nat} {FF : List Fact}, RunIn arch.profile a img (q + 24) s0 → Held a s0.proc.mm.mem FF →
      ExecReach arch.profile s0 (CS a q (q + 24) true s0 k3 { s0.cpu.gpr with
        rax := hash.toBitVec.setWidth 64, rcx := pc32.toBitVec.setWidth 64
        r15 := s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 } FF))
    (hcall : CodeBuf.SliceAt img k3 ((callRel32 (rel32Disp (k3 + 5) (off tramp))).map byteToU8))
    (FR : FrontAt arch.profile ver (oracleEnv a) img off (off tramp) bias refresh epi l s)
    (hkR : k3 + 5 < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s0 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st (k3 + 5) (sys hash (syscallVm st)) s0) := by
  obtain ⟨q, hsp, hp1, hX, hH⟩ := site_words hwf hroom h hgm
  have z : RunIn arch.profile a img (q + 24) s0 := ⟨hwf, h.env himg, by omega⟩
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (hin z hH)) _) ?_
  rintro s2 _ ⟨h2, rfl⟩
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (sysCall_arrive z h2 (by kclear) hsp rfl
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) FR.lt) hcall)) _) ?_
  rintro s3 _ ⟨h3, rfl⟩
  exact front_run hwf hroom himg hrefund hbias hpc hkeeps hgap hmem hcu h hHL hgm hsv htr hsp hp1 rfl rfl hX h3 FR hkR hrf hepi hemR hemE

/-- **`callSyscall`, the whole call over the oracle machine.** From between slots at a syscall
    site the call ends as the handler `sys` answers it: a memory call may be answered by the image itself, if the host gave its
    leave; every other one reaches the callback, and one contract step answers. The run
    returns to the call site, between slots again, or unwinds to the C caller with the
    handler's exit code. -/
theorem callSyscall_done {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {kS refund : Nat} {s0 : State} {hash pc32 tramp refresh epi l s : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (hcu : ¬ st.vm.cu ≤ 0)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    (FR : FrontAt arch.profile ver (oracleEnv a) img off (off tramp) bias refresh epi l s)
    (hkR : kS + itemsLen (sysSiteItems hash pc32 refund tramp) < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s0 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st
        (kS + itemsLen (sysSiteItems hash pc32 refund tramp)) (sys hash (syscallVm st)) s0) := by
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hsite
  obtain ⟨c2, c3, c4, -⟩ := c2
  have e5 : kS + itemsLen (sysSiteItems hash pc32 refund tramp) =
      kS + itemsLen (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund))) + (mov32ri rax hash).length +
        (mov32ri rcx pc32).length + 5 := by unfold sysSiteItems; klen
  rw [e5] at hkR ⊢
  refine syscall_from hwf hroom himg hrefund hbias hpc hkeeps hgap hmem hcu h hHL hgm hsv htr (fun {q FF} z hH => ?_) c4 FR hkR hrf hepi hemR hemE
  have h0 := CS.start (lo := q) (c := true) z h.rip hH
  kruns h0.optAdd z _ x64Cu _ (optRefund_zero refund) c1 => s1 h1
  krun h1.mov32ri z rax hash c2 => s2 h2
  krun h2.mov32ri z rcx pc32 c3 => s3 h3
  exact ExecReach.refl h3

end

#trjitt_verify_axioms gate_run
#trjitt_verify_axioms front_run
#trjitt_verify_axioms syscall_from
#trjitt_verify_axioms callSyscall_done

end Trjitt.Backend.X64OpSimCall
